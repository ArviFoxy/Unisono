/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightDevSharp

/-!
# Sharpened Device Bias Window `L²` Bounds (`UnifiedTightDevBiasSharp`)

Uses the weighted random-time `switchedCox` bounds and layer-cake `min B Z ^ 2` lemma from
`UnifiedTightDevSharp` to prove tight, zero-algorithm-change full-prior `L²` window envelopes
for both device bias disturbances:

1. `devPBiasBlWinSq` & `unified_devPBiasBlWinSq_le` — window-uniform squared envelope for
   `(pBias * backlog (hostPaused h))^2` via `backlog_step_le` + layer-cake `min B Z ^ 2`
   + `fpTanhSqBound` + `u`-pointwise `hostGP` averaging (shrinking capture from `7.73 ms`
   to `1.95 ms` and playback from `3.54 ms` to `0.72 ms`).
2. `devBiasStepWinSq` & `unified_devBiasStepWinSq_le` — window-uniform squared envelope for
   `devBiasStep^2` via `W_0`-lookback (`{0 < backlog τ_lo ∨ X τ_lo < X τ_hi} ⊆ {W_0 < backlog
   (τ_lo - W_0)} ∪ {X (τ_lo - W_0) < X τ_hi}`), eliminating `capBadBias` / `outBadBias` jumping
   to `2 * capBufDur` / `outBadCap` (shrinking capture from `10.1 ms` to `0.72 ms` and playback
   from `4.03 ms` to `0.70 ms`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld
open Unisono.Solutions.Adaptive.Unified (
  fpDevBiasLoad fpDevBiasRate fpDevBiasLoad_nonneg fpDevBiasRate_nonneg
  lintegral_exp_of_hasLaw_gaussian hasLaw_hyperCoord_fp hasLaw_dynCoord_fp
  indepFun_hyper_of_disjoint lintegral_unified_fst lintegral_unified_regimeExp_eq
  hasLaw_unified_hyperCoord hasLaw_unified_dynCoord
  indepFun_unified_hyperCoord indepFun_unified_dynCoord
  fp_measurable_hostRegime switchedCox_backlog_gt_dyadic_le tsum_dyadic_chebyshev_le
  switchedCoxRaw_sub_eq_sum_tail isHostPauseHyperCoord isHostPauseDynCoord
  gaussianReal_Ioi_le_komatsuTail komatsuTail
  sigmoid_le_exp softmaxLoad_le_exp hostBlockLoad_lt_quarter
  measurable_switchedCoxRaw_all)

variable {H : Type} {R : ℕ}

private theorem lintegral_mul_of_indepFun_sh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hind : IndepFun f g μ) :
    ∫⁻ ω, f ω * g ω ∂μ = (∫⁻ ω, f ω ∂μ) * (∫⁻ ω, g ω ∂μ) := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hf hg).mp hind
  have h1 := lintegral_map' (μ := μ) (measurable_fst.mul measurable_snd).aemeasurable (hf.prodMk hg)
  rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
  dsimp only [Pi.mul_apply] at h1
  rw [← h1]
  have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(μ.map g)
      = x * ∫⁻ y : ℝ≥0∞, y ∂(μ.map g) := fun x => lintegral_const_mul x measurable_id
  simp_rw [hpull]
  rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
    lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hf,
    lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hg]

private theorem stationaryPath_eval_map_eq (t : ℝ) :
    (stationaryLaw 1 1).map (fun y : ℝ≥0 → ℝ => stationaryPath 1 1 y t) = gaussianReal 0 1 := by
  have hG := (isGaussianProcess_stationaryPath (1 : ℝ) zero_lt_one).hasGaussianLaw_eval t
  have hL2 := hG.memLp_two
  have hmean := integral_stationaryPath (1 : ℝ) zero_lt_one t
  have hvar : variance (fun y => stationaryPath 1 1 y t) (stationaryLaw 1 1) = 1 := by
    have h2 := covariance_stationaryPath (1 : ℝ) zero_lt_one t t
    rw [covariance_self hL2.aemeasurable] at h2; simpa using h2
  rw [hG.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_one]

private theorem continuousWithinAt_finset_sum_sh {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {A : Set ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, ContinuousWithinAt (f i) A t) :
    ContinuousWithinAt (fun u => ∑ i ∈ s, f i u) A t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert a s ha ih =>
    have heq : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u :=
      funext fun u => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem switchedCoxRaw_rightContinuous_sh {sw : Time → ℝ}
    (hsw0 : sw 0 = 0) (hswm : Monotone sw) (hswr : ∀ u, ContinuousWithinAt sw (Set.Ici u) u)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    (hp₁r : ∀ m u, ContinuousWithinAt (path₁ m) (Set.Ici u) u)
    (hp₂r : ∀ m u, ContinuousWithinAt (path₂ m) (Set.Ici u) u) (t : Time) :
    ContinuousWithinAt (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂)
      (Set.Ici t) t := by
  let m₀ : ℤ := regimeIdx sw lamSw t
  have hmul_t : Tendsto (fun u => lamSw * u) (𝓝[Set.Ici t] t)
      (𝓝[Set.Ici (lamSw * t)] (lamSw * t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun u hu => mul_le_mul_of_nonneg_left hu hlam)
  have hev_lt : ∀ᶠ u in 𝓝[Set.Ici t] t, sw (lamSw * u) < (m₀ : ℝ) + 1 :=
    hmul_t.eventually
      ((hswr (lamSw * t)).tendsto.eventually (Iio_mem_nhds (Int.lt_floor_add_one _)))
  have hev_eq : ∀ᶠ u in 𝓝[Set.Ici t] t, regimeIdx sw lamSw u = m₀ := by
    filter_upwards [hev_lt, self_mem_nhdsWithin] with u hlt hu
    have hge : (m₀ : ℝ) ≤ sw (lamSw * u) :=
      (Int.floor_le (sw (lamSw * t))).trans (hswm (mul_le_mul_of_nonneg_left hu hlam))
    exact Int.floor_eq_iff.mpr ⟨hge, hlt⟩
  let S : Finset ℤ := Finset.Icc (min 0 m₀) (max 0 m₀)
  have hev_sum : switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂
      =ᶠ[𝓝[Set.Ici t] t] fun u => ∑ m ∈ S,
        (mean₁ m * path₁ m (regimeCumIntensity sw lamSw rate₁ m u)
          + mean₂ m * path₂ m (regimeCumIntensity sw lamSw rate₂ m u)) :=
    hev_eq.mono fun u hu => switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂
      hp₁0 hp₂0 (by rw [hu])
  have hsum_rc : ContinuousWithinAt (fun u => ∑ m ∈ S,
        (mean₁ m * path₁ m (regimeCumIntensity sw lamSw rate₁ m u)
          + mean₂ m * path₂ m (regimeCumIntensity sw lamSw rate₂ m u))) (Set.Ici t) t := by
    refine continuousWithinAt_finset_sum_sh S fun m _ => ContinuousWithinAt.add ?_ ?_
    · have hrc₁ : Continuous (regimeCumIntensity sw lamSw rate₁ m) :=
        intervalIntegral.continuous_primitive
          (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)) 0
      have hmrc₁ : Monotone (regimeCumIntensity sw lamSw rate₁ m) :=
        regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
      exact continuousWithinAt_const.mul
        ((hp₁r m _).comp hrc₁.continuousWithinAt fun u hu => hmrc₁ hu)
    · have hrc₂ : Continuous (regimeCumIntensity sw lamSw rate₂ m) :=
        intervalIntegral.continuous_primitive
          (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)) 0
      have hmrc₂ : Monotone (regimeCumIntensity sw lamSw rate₂ m) :=
        regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
      exact continuousWithinAt_const.mul
        ((hp₂r m _).comp hrc₂.continuousWithinAt fun u hu => hmrc₂ hu)
  exact hsum_rc.congr_of_eventuallyEq hev_sum
    (switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 Finset.Subset.rfl)


private theorem hyper_exp2_lintegral {c1 c2 : HyperCoord H R}
    (ev1 : c1.Val → ℝ) (ev2 : c2.Val → ℝ)
    (hm1 : Measurable ev1) (hm2 : Measurable ev2)
    (hl1 : HasLaw (fun θ : HyperSpace H R => ev1 (θ c1)) (gaussianReal 0 1) hyperMeasure)
    (hl2 : HasLaw (fun θ : HyperSpace H R => ev2 (θ c2)) (gaussianReal 0 1) hyperMeasure)
    (hne : c1 ≠ c2) {k0 a0 a1 a2 : ℝ} (hk0 : 0 ≤ k0) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (k0 * Real.exp (a0 + a1 * ev1 (θ c1) + a2 * ev2 (θ c2)))
        ∂hyperMeasure
      = ENNReal.ofReal (k0 * Real.exp (a0 + a1 ^ 2 / 2 + a2 ^ 2 / 2)) := by
  have h1m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm1.comp (measurable_pi_apply c1))))
  have h2m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm2.comp (measurable_pi_apply c2))))
  have hind : IndepFun (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))))
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2)))) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {c1}) (T := {c2}) (Set.disjoint_singleton.mpr hne)
      (f' := fun u => ENNReal.ofReal (Real.exp (a1 * ev1 (u ⟨c1, rfl⟩))))
      (g' := fun v => ENNReal.ofReal (Real.exp (a2 * ev2 (v ⟨c2, rfl⟩))))
      (fun _ => rfl) (fun _ => rfl)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm1.comp (measurable_pi_apply _)))))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm2.comp (measurable_pi_apply _)))))
  have hpt : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (k0 * Real.exp (a0 + a1 * ev1 (θ c1) + a2 * ev2 (θ c2)))
        = ENNReal.ofReal (k0 * Real.exp a0)
          * (ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1)))
            * ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2)))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg hk0 (Real.exp_pos _).le),
      mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 3; ring
  simp_rw [hpt]
  rw [lintegral_const_mul' (ENNReal.ofReal (k0 * Real.exp a0)) _ ENNReal.ofReal_ne_top,
    lintegral_mul_of_indepFun_sh h1m.aemeasurable h2m.aemeasurable hind,
    lintegral_exp_of_hasLaw_gaussian hl1 a1, lintegral_exp_of_hasLaw_gaussian hl2 a2,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg hk0 (Real.exp_pos _).le)]
  congr 1; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

private theorem hyper_exp3_lintegral {c1 c2 c3 : HyperCoord H R}
    (ev1 : c1.Val → ℝ) (ev2 : c2.Val → ℝ) (ev3 : c3.Val → ℝ)
    (hm1 : Measurable ev1) (hm2 : Measurable ev2) (hm3 : Measurable ev3)
    (hl1 : HasLaw (fun θ : HyperSpace H R => ev1 (θ c1)) (gaussianReal 0 1) hyperMeasure)
    (hl2 : HasLaw (fun θ : HyperSpace H R => ev2 (θ c2)) (gaussianReal 0 1) hyperMeasure)
    (hl3 : HasLaw (fun θ : HyperSpace H R => ev3 (θ c3)) (gaussianReal 0 1) hyperMeasure)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) {k0 a0 a1 a2 a3 : ℝ} (hk0 : 0 ≤ k0) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (k0 * Real.exp (a0 + a1 * ev1 (θ c1) + a2 * ev2 (θ c2) + a3 * ev3 (θ c3)))
        ∂hyperMeasure
      = ENNReal.ofReal (k0 * Real.exp (a0 + a1 ^ 2 / 2 + a2 ^ 2 / 2 + a3 ^ 2 / 2)) := by
  have h1m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm1.comp (measurable_pi_apply c1))))
  have h2m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm2.comp (measurable_pi_apply c2))))
  have h3m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a3 * ev3 (θ c3))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm3.comp (measurable_pi_apply c3))))
  have hind1 : IndepFun (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))))
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2)))) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {c1}) (T := {c2}) (Set.disjoint_singleton.mpr h12)
      (f' := fun u => ENNReal.ofReal (Real.exp (a1 * ev1 (u ⟨c1, rfl⟩))))
      (g' := fun v => ENNReal.ofReal (Real.exp (a2 * ev2 (v ⟨c2, rfl⟩))))
      (fun _ => rfl) (fun _ => rfl)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm1.comp (measurable_pi_apply _)))))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm2.comp (measurable_pi_apply _)))))
  have hind2 : IndepFun (fun θ : HyperSpace H R =>
        ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))) * ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))))
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a3 * ev3 (θ c3)))) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {c1, c2}) (T := {c3})
      (by rw [Set.disjoint_singleton_right]; simp [h13.symm, h23.symm])
      (f' := fun u => ENNReal.ofReal (Real.exp (a1 * ev1 (u ⟨c1, Or.inl rfl⟩)))
        * ENNReal.ofReal (Real.exp (a2 * ev2 (u ⟨c2, Or.inr rfl⟩))))
      (g' := fun v => ENNReal.ofReal (Real.exp (a3 * ev3 (v ⟨c3, rfl⟩))))
      (fun _ => rfl) (fun _ => rfl)
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (hm1.comp
            (measurable_pi_apply (⟨c1, Or.inl rfl⟩ : {c // c ∈ ({c1, c2} : Set (HyperCoord H R))})))))).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (hm2.comp
            (measurable_pi_apply (⟨c2, Or.inr rfl⟩ : {c // c ∈ ({c1, c2} : Set (HyperCoord H R))})))))))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm3.comp
          (measurable_pi_apply (⟨c3, rfl⟩ : {c // c ∈ ({c3} : Set (HyperCoord H R))}))))))
  have hpt : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (k0 * Real.exp (a0 + a1 * ev1 (θ c1) + a2 * ev2 (θ c2) + a3 * ev3 (θ c3)))
        = ENNReal.ofReal (k0 * Real.exp a0)
          * ((ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1)))
              * ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))))
            * ENNReal.ofReal (Real.exp (a3 * ev3 (θ c3)))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hk0 (Real.exp_pos _).le),
      mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 3; ring
  simp_rw [hpt]
  have h12m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))) * ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))) :=
    h1m.mul h2m
  rw [lintegral_const_mul' (ENNReal.ofReal (k0 * Real.exp a0)) _ ENNReal.ofReal_ne_top,
    lintegral_mul_of_indepFun_sh h12m.aemeasurable h3m.aemeasurable hind2,
    lintegral_mul_of_indepFun_sh h1m.aemeasurable h2m.aemeasurable hind1,
    lintegral_exp_of_hasLaw_gaussian hl1 a1, lintegral_exp_of_hasLaw_gaussian hl2 a2,
    lintegral_exp_of_hasLaw_gaussian hl3 a3,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg hk0 (Real.exp_pos _).le)]
  congr 1; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring


private theorem hostGP_exp_tanh_lintegral_le (h : H) (m : ℤ) (u_t : Time) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (Real.exp (sigmoid ((1 / 2 : ℝ) * θ (.hostRegimeParam h 1 m))
          * Real.tanh (stationaryPath 1 1 (θ (.hostModGP h 0))
            (u_t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * θ (.hostModTimeG h 0)))))) ∂hyperMeasure
      ≤ ENNReal.ofReal ((Real.cosh (1 / 2) + Real.cosh 1) / 2) := by
  have hsig_m : Measurable sigmoid := by
    unfold sigmoid; exact (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv
  have htanh_m : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  let Z1 : HyperSpace H R → ℝ × ℝ := fun θ =>
    (sigmoid ((1 / 2 : ℝ) * θ (.hostRegimeParam h 1 m)),
     u_t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * θ (.hostModTimeG h 0)))
  have hZ1_m : Measurable Z1 :=
    (hsig_m.comp (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 1 m : HyperCoord H R)))).prodMk
      (measurable_const.div (Real.measurable_exp.comp (measurable_const.add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.hostModTimeG h 0 : HyperCoord H R))))))
  have hmgp : Measurable fun θ : HyperSpace H R => θ (.hostModGP h 0) :=
    measurable_pi_apply (HyperCoord.hostModGP h 0 : HyperCoord H R)
  let S_gp : Set (HyperCoord H R) := {.hostRegimeParam h 1 m, .hostModTimeG h 0}
  let T_gp : Set (HyperCoord H R) := {.hostModGP h 0}
  have hind_gp : IndepFun Z1 (fun θ : HyperSpace H R => θ (.hostModGP h 0)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := S_gp) (T := T_gp)
      (by dsimp only [S_gp, T_gp]; rw [Set.disjoint_singleton_right]; simp)
      (f' := fun u => (sigmoid ((1 / 2 : ℝ) * u ⟨.hostRegimeParam h 1 m, Or.inl rfl⟩),
        u_t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * u ⟨.hostModTimeG h 0, Or.inr rfl⟩)))
      (g' := fun v => v ⟨.hostModGP h 0, rfl⟩) (fun _ => rfl) (fun _ => rfl)
      ((hsig_m.comp (measurable_const.mul (measurable_pi_apply
          (⟨.hostRegimeParam h 1 m, Or.inl rfl⟩ : {c // c ∈ S_gp})))).prodMk
        (measurable_const.div (Real.measurable_exp.comp (measurable_const.add
          (measurable_const.mul (measurable_pi_apply (⟨.hostModTimeG h 0, Or.inr rfl⟩ : {c // c ∈ S_gp})))))))
      (measurable_pi_apply (⟨.hostModGP h 0, rfl⟩ : {c // c ∈ T_gp}))
  have hmap_gp := (indepFun_iff_map_prod_eq_prod_map_map hZ1_m.aemeasurable hmgp.aemeasurable).mp hind_gp
  rw [(hasLaw_hyperCoord_fp (.hostModGP h 0)).map_eq] at hmap_gp
  change hyperMeasure.map (fun θ => (Z1 θ, θ (.hostModGP h 0)))
    = (hyperMeasure.map Z1).prod (stationaryLaw 1 1) at hmap_gp
  let Fg : (ℝ × ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (q.1.1 * Real.tanh (stationaryPath 1 1 q.2 q.1.2)))
  have hFg_m : Measurable Fg :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_fst.comp measurable_fst).mul (htanh_m.comp
        ((measurable_stationaryPath_uncurry 1 1).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))))
  have h1 := lintegral_map (μ := hyperMeasure) hFg_m (hZ1_m.prodMk hmgp)
  rw [hmap_gp, lintegral_prod _ hFg_m.aemeasurable] at h1
  change ∫⁻ θ, Fg (Z1 θ, θ (.hostModGP h 0)) ∂hyperMeasure ≤ _
  rw [← h1]
  have hae : ∀ᵐ q ∂(hyperMeasure.map Z1), 0 ≤ q.1 := by
    rw [ae_map_iff hZ1_m.aemeasurable (measurableSet_le measurable_const measurable_fst)]
    exact Eventually.of_forall fun θ => (sigmoid_pos _).le
  have h2 : ∫⁻ q : ℝ × ℝ, (∫⁻ y : ℝ≥0 → ℝ, Fg (q, y) ∂(stationaryLaw 1 1)) ∂(hyperMeasure.map Z1)
      ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (Real.cosh q.1) ∂(hyperMeasure.map Z1) := by
    refine lintegral_mono_ae (hae.mono fun ⟨a, t⟩ ha => ?_)
    dsimp only [Fg]
    have hm_sp : Measurable fun y : ℝ≥0 → ℝ => stationaryPath 1 1 y t :=
      (measurable_stationaryPath_uncurry 1 1).comp (measurable_id.prodMk measurable_const)
    have hm_e : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (a * Real.tanh z)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul htanh_m))
    rw [← lintegral_map hm_e hm_sp, stationaryPath_eval_map_eq t]
    exact lintegral_exp_mul_tanh_gaussian_le ha
  refine h2.trans ?_
  rw [lintegral_map (f := fun q : ℝ × ℝ => ENNReal.ofReal (Real.cosh q.1))
    (ENNReal.measurable_ofReal.comp (Real.continuous_cosh.measurable.comp measurable_fst)) hZ1_m]
  have hlaw_g1 := hasLaw_hyperCoord_fp (H := H) (R := R) (.hostRegimeParam h 1 m)
  have hm_c1 : Measurable fun z : ℝ => ENNReal.ofReal (Real.cosh (sigmoid ((1 / 2 : ℝ) * z))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_cosh.measurable.comp
      (hsig_m.comp (measurable_const.mul measurable_id)))
  change ∫⁻ θ, (fun z => ENNReal.ofReal (Real.cosh (sigmoid ((1 / 2 : ℝ) * z))))
      (θ (.hostRegimeParam h 1 m)) ∂hyperMeasure ≤ _
  rw [← lintegral_map hm_c1 (measurable_pi_apply _), hlaw_g1.map_eq]
  change ∫⁻ z : ℝ, ENNReal.ofReal (Real.cosh (sigmoid ((1 / 2 : ℝ) * z))) ∂(gaussianReal 0 1) ≤ _
  have hpt_c : ∀ z : ℝ, ENNReal.ofReal (Real.cosh (sigmoid ((1 / 2 : ℝ) * z)))
      ≤ ENNReal.ofReal (Real.cosh (1 / 2))
        + (Set.Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (Real.cosh 1 - Real.cosh (1 / 2))) z := by
    intro z
    have hc12 : Real.cosh (1 / 2) ≤ Real.cosh 1 := cosh_le_cosh_of_nonneg (by norm_num) (by norm_num)
    by_cases hz : 0 < z
    · rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_add (Real.cosh_pos _).le (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := cosh_le_cosh_of_nonneg (sigmoid_pos ((1 / 2 : ℝ) * z)).le
        (sigmoid_lt_one ((1 / 2 : ℝ) * z)).le
      linarith
    · rw [Set.indicator_of_notMem hz, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hs : sigmoid ((1 / 2 : ℝ) * z) ≤ 1 / 2 := by
        have h1 := sigmoid_mono_sharp (show (1 / 2 : ℝ) * z ≤ 0 by linarith)
        have h0 : sigmoid 0 = 1 / 2 := by unfold sigmoid; norm_num
        rwa [h0] at h1
      exact cosh_le_cosh_of_nonneg (sigmoid_pos _).le hs
  refine (lintegral_mono hpt_c).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const measurableSet_Ioi]
  have h12 := mul_le_mul_of_nonneg_left gaussianReal_Ioi_zero_le_half zero_le
    (a := ENNReal.ofReal (Real.cosh 1 - Real.cosh (1 / 2)))
  have hc12 : Real.cosh (1 / 2) ≤ Real.cosh 1 := cosh_le_cosh_of_nonneg (by norm_num) (by norm_num)
  refine (add_le_add le_rfl h12).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (Real.cosh_pos _).le (by linarith)]
  congr 1; ring


private theorem continuous_hostBlockLoad_sh (θ : HyperSpace H R) (h : H) (m : ℤ) :
    Continuous (fun t => PathSample.hostBlockLoad (extractHyper θ) h m t 0) := by
  have hcont_tanh : Continuous Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.div Real.continuous_cosh fun z => (Real.cosh_pos z).ne'
  have hcont_gp : ∀ k : Fin 4, Continuous (PathSample.hostGP (extractHyper θ) h k) := fun k => by
    unfold PathSample.hostGP extractHyper extractHyperCoord; dsimp only
    exact (continuous_stationaryPath 1 1 (θ (.hostModGP h k))).comp (continuous_id.div_const _)
  unfold PathSample.hostBlockLoad softmaxLoad
  have h1 : Continuous fun t => (-7 + 3 / 2 * PathSample.xiOs (extractHyper θ) h
      + 2 / 5 * θ (.hostRegimeParam h 0 m))
      + sigmoid (1 / 2 * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 t) :=
    continuous_const.add (continuous_const.mul (hcont_tanh.comp (hcont_gp 0)))
  have h2 : Continuous fun t => (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h
      + 2 / 5 * θ (.hostRegimeParam h 2 m))
      + sigmoid (1 / 2 * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 t) :=
    continuous_const.add (continuous_const.mul (hcont_tanh.comp (hcont_gp 1)))
  have hsum_eq : (fun t => ∑ j : Fin 2, Real.exp (if j = 0 then
        (-7 + 3 / 2 * PathSample.xiOs (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 0 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 t)
      else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 2 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 t)))
      = fun t => Real.exp ((-7 + 3 / 2 * PathSample.xiOs (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 0 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 t))
        + Real.exp ((-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 2 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 t)) :=
    funext fun t => by simp [Fin.sum_univ_two]
  have hsum_c : Continuous fun t => ∑ j : Fin 2, Real.exp (if j = 0 then
        (-7 + 3 / 2 * PathSample.xiOs (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 0 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 t)
      else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 2 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 t)) := by
    rw [hsum_eq]; exact (Real.continuous_exp.comp h1).add (Real.continuous_exp.comp h2)
  have hden_c : Continuous fun t => 1 + ∑ j : Fin 2, Real.exp (if j = 0 then
        (-7 + 3 / 2 * PathSample.xiOs (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 0 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 t)
      else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 2 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 t)) :=
    continuous_const.add hsum_c
  have hden_ne : ∀ t, 1 + ∑ j : Fin 2, Real.exp (if j = 0 then
        (-7 + 3 / 2 * PathSample.xiOs (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 0 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 t)
      else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h + 2 / 5 * θ (.hostRegimeParam h 2 m))
          + sigmoid (1 / 2 * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 t)) ≠ 0 :=
    fun t => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
  exact continuous_const.mul ((Real.continuous_exp.comp h1).div hden_c hden_ne)

private theorem hostPauseDenom_pos_sh (θ : HyperSpace H R) (h : H) (m : ℤ) :
    0 < PathSample.hostPauseWeight (extractHyper θ) h m * PathSample.hostPauseMean₁ (extractHyper θ) h m
      + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * PathSample.hostPauseMean₂ (extractHyper θ) h m := by
  have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
  have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
  have hm1 : 0 < PathSample.hostPauseMean₁ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
  have hm2 : 0 < PathSample.hostPauseMean₂ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
  nlinarith

private theorem devBiasEp_eq_switchedCox_sh (dep : Deployment H R) (x : Option (Fin R))
    (p : UnifiedSpace H R) :
    PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
      = switchedCox (pausedPath (p.1 (.swHostCells (PathSample.devHost dep x))))
          (PathSample.hostSwRate (extractHyper p.1) (PathSample.devHost dep x))
          (fun m _ => PathSample.devBiasLoad (extractHyper p.1) dep x m
            / (2 * PathSample.devBiasMean (extractHyper p.1) x m))
          (fun m _ => PathSample.devBiasLoad (extractHyper p.1) dep x m
            / (2 * PathSample.devBiasMean (extractHyper p.1) x m))
          (PathSample.devBiasMean (extractHyper p.1) x)
          (PathSample.devBiasMean (extractHyper p.1) x)
          (fun m => pausedPath (p.2 (.devBiasCells x 0 m)))
          (fun m => pausedPath (p.2 (.devBiasCells x 1 m))) := by
  unfold PathSample.devBiasEp
  have hsw : (extractHyper p.1) (.swHostCells (PathSample.devHost dep x))
      = pausedPath (p.1 (.swHostCells (PathSample.devHost dep x))) := rfl
  have hc0 : (fun m => (extractDyn p.2) (.devBiasCells x 0 m))
      = fun m => pausedPath (p.2 (.devBiasCells x 0 m)) := rfl
  have hc1 : (fun m => (extractDyn p.2) (.devBiasCells x 1 m))
      = fun m => pausedPath (p.2 (.devBiasCells x 1 m)) := rfl
  dsimp only; rw [hsw, hc0, hc1]


private theorem hostPaused_eq_switchedCox_sh (h : H) (p : UnifiedSpace H R) :
    PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
      = switchedCox (pausedPath (p.1 (.swHostCells h)))
          (PathSample.hostSwRate (extractHyper p.1) h)
          (fun m t =>
            let w := PathSample.hostPauseWeight (extractHyper p.1) h m
            w * PathSample.hostBlockLoad (extractHyper p.1) h m t 0
              / (w * PathSample.hostPauseMean₁ (extractHyper p.1) h m
                + (1 - w) * PathSample.hostPauseMean₂ (extractHyper p.1) h m))
          (fun m t =>
            let w := PathSample.hostPauseWeight (extractHyper p.1) h m
            (1 - w) * PathSample.hostBlockLoad (extractHyper p.1) h m t 0
              / (w * PathSample.hostPauseMean₁ (extractHyper p.1) h m
                + (1 - w) * PathSample.hostPauseMean₂ (extractHyper p.1) h m))
          (PathSample.hostPauseMean₁ (extractHyper p.1) h)
          (PathSample.hostPauseMean₂ (extractHyper p.1) h)
          (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) := by
  unfold PathSample.hostPaused
  have hsw : (extractHyper p.1) (.swHostCells h) = pausedPath (p.1 (.swHostCells h)) := rfl
  have hc0 : (fun m => (extractDyn p.2) (.hostPauseCells h 0 m))
      = fun m => pausedPath (p.2 (.hostPauseCells h 0 m)) := rfl
  have hc1 : (fun m => (extractDyn p.2) (.hostPauseCells h 1 m))
      = fun m => pausedPath (p.2 (.hostPauseCells h 1 m)) := rfl
  dsimp only; rw [hsw, hc0, hc1]

private theorem hostPaused_monotone_sh (h : H) (p : UnifiedSpace H R) :
    Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) := by
  rw [hostPaused_eq_switchedCox_sh h p]
  exact switchedCox_monotone _ _ _ _ _ _ _ _

private theorem hostPaused_eq_of_hyper_eq_sh {h : H} {θ₁ θ₂ : HyperSpace H R} {ω : DynSpace H R}
    (hsw : θ₁ (.swHostCells h) = θ₂ (.swHostCells h))
    (hsr : θ₁ (.swHostRateG h) = θ₂ (.swHostRateG h))
    (hxi : θ₁ (.xiHostOs h) = θ₂ (.xiHostOs h))
    (hxn : θ₁ (.xiHostNet h) = θ₂ (.xiHostNet h))
    (hxg : θ₁ .xiGlobalNet = θ₂ .xiGlobalNet)
    (hgp0 : θ₁ (.hostModGP h 0) = θ₂ (.hostModGP h 0))
    (hgt0 : θ₁ (.hostModTimeG h 0) = θ₂ (.hostModTimeG h 0))
    (hgp1 : θ₁ (.hostModGP h 1) = θ₂ (.hostModGP h 1))
    (hgt1 : θ₁ (.hostModTimeG h 1) = θ₂ (.hostModTimeG h 1))
    (hpar : ∀ (idx : Fin 18) (k : ℤ), θ₁ (.hostRegimeParam h idx k) = θ₂ (.hostRegimeParam h idx k)) :
    PathSample.hostPaused (extractHyper θ₁) (extractDyn ω) h
      = PathSample.hostPaused (extractHyper θ₂) (extractDyn ω) h := by
  have hg0 : ∀ t, PathSample.hostGP (extractHyper θ₁) h 0 t
      = PathSample.hostGP (extractHyper θ₂) h 0 t := fun t => by
    unfold PathSample.hostGP PathSample.logNorm
    change stationaryPath 1 1 (θ₁ (.hostModGP h 0)) (t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * θ₁ (.hostModTimeG h 0))) = _
    rw [hgp0, hgt0]; rfl
  have hg1 : ∀ t, PathSample.hostGP (extractHyper θ₁) h 1 t
      = PathSample.hostGP (extractHyper θ₂) h 1 t := fun t => by
    unfold PathSample.hostGP PathSample.logNorm
    change stationaryPath 1 1 (θ₁ (.hostModGP h 1)) (t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * θ₁ (.hostModTimeG h 1))) = _
    rw [hgp1, hgt1]; rfl
  have hbl : ∀ m t k, PathSample.hostBlockLoad (extractHyper θ₁) h m t k
      = PathSample.hostBlockLoad (extractHyper θ₂) h m t k := fun m t k => by
    unfold PathSample.hostBlockLoad PathSample.xiOs PathSample.xiNet
    refine congrArg ((1 / 4 : ℝ) * ·) (congrFun (congrArg softmaxLoad (funext fun j => ?_)) k)
    fin_cases j
    · change (-7 + (3 / 2 : ℝ) * θ₁ (.xiHostOs h) + (2 / 5 : ℝ) * θ₁ (.hostRegimeParam h 0 m))
          + sigmoid ((1 / 2 : ℝ) * θ₁ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP (extractHyper θ₁) h 0 t) = _
      rw [hxi, hpar 0 m, hpar 1 m, hg0 t]; rfl
    · change (-65 / 10 + 2 * ((4 / 5 : ℝ) * θ₁ .xiGlobalNet + (3 / 5 : ℝ) * θ₁ (.xiHostNet h))
            + (2 / 5 : ℝ) * θ₁ (.hostRegimeParam h 2 m))
          + sigmoid ((1 / 2 : ℝ) * θ₁ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP (extractHyper θ₁) h 1 t) = _
      rw [hxg, hxn, hpar 2 m, hpar 3 m, hg1 t]; rfl
  have hm1 : PathSample.hostPauseMean₁ (extractHyper θ₁) h
      = PathSample.hostPauseMean₁ (extractHyper θ₂) h := funext fun m => by
    unfold PathSample.hostPauseMean₁ PathSample.xiOs
    change PathSample.logNorm (Real.log (2 / 1000) + 3 / 5 * θ₁ (.xiHostOs h)) (2 / 5) (θ₁ (.hostRegimeParam h 4 m)) = _
    rw [hxi, hpar 4 m]; rfl
  have hm2 : PathSample.hostPauseMean₂ (extractHyper θ₁) h
      = PathSample.hostPauseMean₂ (extractHyper θ₂) h := funext fun m => by
    unfold PathSample.hostPauseMean₂ PathSample.xiOs
    change PathSample.logNorm (Real.log (12 / 1000) + 3 / 5 * θ₁ (.xiHostOs h)) (2 / 5) (θ₁ (.hostRegimeParam h 5 m)) = _
    rw [hxi, hpar 5 m]; rfl
  have hw : PathSample.hostPauseWeight (extractHyper θ₁) h
      = PathSample.hostPauseWeight (extractHyper θ₂) h := funext fun m => by
    unfold PathSample.hostPauseWeight
    change sigmoid (3 / 2 + 1 / 2 * θ₁ (.hostRegimeParam h 6 m)) = _
    rw [hpar 6 m]; rfl
  have hsr' : PathSample.hostSwRate (extractHyper θ₁) h
      = PathSample.hostSwRate (extractHyper θ₂) h := by
    unfold PathSample.hostSwRate
    change PathSample.logNorm (Real.log (1 / 300)) 1 (θ₁ (.swHostRateG h)) = _
    rw [hsr]; rfl
  have hsw' : (extractHyper θ₁) (.swHostCells h) = (extractHyper θ₂) (.swHostCells h) := by
    change pausedPath (θ₁ (.swHostCells h)) = pausedPath (θ₂ (.swHostCells h))
    rw [hsw]
  have hbl' : PathSample.hostBlockLoad (extractHyper θ₁) h
      = PathSample.hostBlockLoad (extractHyper θ₂) h := funext fun m => funext fun t => funext fun k => hbl m t k
  unfold PathSample.hostPaused
  rw [hsw', hsr', hm1, hm2, hw, hbl']

private theorem tendsto_dyadic_ceil_right (t : ℝ) :
    Tendsto (fun n : ℕ => ((Int.ceil (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n))
      atTop (𝓝[Set.Ici t] t) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have hhi_t : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
      have h1 : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ) ^ n) atTop (𝓝 (t + 0)) :=
        tendsto_const_nhds.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      rwa [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_t
      (fun n => by rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]; exact Int.le_ceil _)
      (fun n => by
        have h1 : (Int.ceil (t * (2 : ℝ) ^ n) : ℝ) ≤ t * (2 : ℝ) ^ n + 1 :=
          (Int.ceil_lt_add_one _).le
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        calc (Int.ceil (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
            ≤ (t * (2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right h1 hpos.le
          _ = t + (1 / 2 : ℝ) ^ n := by rw [one_div_pow]; field_simp [hpos.ne'])
  · change t ≤ (Int.ceil (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]; exact Int.le_ceil _

private theorem measurable_of_rightContinuous_at
    {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ → ℝ)
    (hf_m : ∀ t : ℝ, Measurable fun ω => f ω t)
    (hf_rc : ∀ ω t, ContinuousWithinAt (f ω) (Set.Ici t) t)
    {τ : Ω → ℝ} (hτ : Measurable τ) :
    Measurable fun ω => f ω (τ ω) := by
  let approx : ℕ → Ω → ℝ := fun n ω => f ω ((Int.ceil (τ ω * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)
  have hm_app : ∀ n, Measurable (approx n) := fun n => by
    have hidx : Measurable fun ω => Int.ceil (τ ω * (2 : ℝ) ^ n) :=
      Int.measurable_ceil.comp (hτ.mul_const _)
    have hcur : Measurable fun q : ℤ × Ω => f q.2 ((q.1 : ℝ) / (2 : ℝ) ^ n) :=
      measurable_from_prod_countable_right fun k : ℤ => hf_m ((k : ℝ) / (2 : ℝ) ^ n)
    exact hcur.comp (hidx.prodMk measurable_id)
  refine measurable_of_tendsto_metrizable hm_app (tendsto_pi_nhds.mpr fun ω => ?_)
  exact (hf_rc ω (τ ω)).tendsto.comp (tendsto_dyadic_ceil_right (τ ω))

private theorem measurable_regime_apply {Ω : Type*} [MeasurableSpace Ω] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : ℤ → α → β) (hf : ∀ m, Measurable (f m))
    {M : Ω → ℤ} {g : Ω → α} (hM : Measurable M) (hg : Measurable g) :
    Measurable fun ω => f (M ω) (g ω) :=
  (measurable_from_prod_countable_right (f := fun q : ℤ × α => f q.1 q.2) hf).comp (hM.prodMk hg)

/-! ## Section 1: Sharpened Window `pBias * backlog (hostPaused)` `L²` Bound -/

section SharpPBiasBacklogWindowL2

/-- Effective `pBias` scale-squared factor after integrating out `tanh(G7)^2` and `exp((4/5)*G6)`. -/
def fpPBiasTanhSq : ℝ :=
  fpTanhSqBound * (1 / 200 : ℝ) ^ 2 * Real.exp (8 / 25)

/-- Coupled `exp((6/5)*xiOs) * hostPausedLoad` uniform bound (`≈ 0.0257`). -/
def fpPBiasHostLoad : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-6 + (27 / 10 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Coupled `exp((6/5)*xiOs) * hostPausedLoad` `u`-pointwise bound with exact `hostGP` averaging
(`≈ 0.0126`, `2.04×` smaller than `fpPBiasHostLoad`). -/
def fpPBiasHostLoadInc : ℝ :=
  (1 / 4 : ℝ) * ((Real.cosh (1 / 2) + Real.cosh 1) / 2)
    * Real.exp (-7 + (27 / 10 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Coupled `exp((6/5)*xiOs) * hostPausedCvar` bound (`≈ 0.00236 s`). -/
def fpPBiasHostCvar : ℝ :=
  (1 / 4 : ℝ) * (1 / 500 + 3 / 250)
    * Real.exp (-6 + (33 / 10 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Closed-form full-prior `L²` bound on `devPBiasBlWinSq` over a window of backlog cap `B`,
regime-switch span `W_reg`, and increment span `W_inc` (`≈ (1.95 ms)²` capture, `≈ (0.72 ms)²`
playback at default knobs — `4.0×` to `4.9×` smaller in RMS than deterministic `B^2 * fpDevPBiasSq`). -/
def fpPBiasBacklogSq (B W_reg W_inc : ℝ) : ℝ :=
  fpPBiasTanhSq * (1 + fpHostSwRateMean * W_reg)
    * (B ^ 2 * fpPBiasHostLoad + (172 / 9 : ℝ) * B * fpPBiasHostCvar
      + 2 * B * W_inc * fpPBiasHostLoadInc)

theorem fpPBiasBacklogSq_nonneg {B W_reg W_inc : ℝ} (hB : 0 ≤ B) (hWr : 0 ≤ W_reg) (hWi : 0 ≤ W_inc) :
    0 ≤ fpPBiasBacklogSq B W_reg W_inc := by
  unfold fpPBiasBacklogSq fpPBiasTanhSq fpPBiasHostLoad fpPBiasHostLoadInc fpPBiasHostCvar
  have h1 := fpTanhSqBound_pos.le
  have h2 := fpHostSwRateMean_nonneg
  have hc1 := (Real.cosh_pos (1 / 2)).le
  have hc2 := (Real.cosh_pos 1).le
  positivity

/-- Window-uniform squared envelope for `(pBias(m) * backlog (hostPaused h) q)^2` over
`q ∈ [τ_lo p, τ_hi p]` (with `backlog ≤ B`) and `m ∈ [mLo, mHi]`. -/
def devPBiasBlWinSq (dep : Deployment H R) (x : Option (Fin R)) (B : ℝ)
    (τ_lo τ_hi_reg τ_hi : UnifiedSpace H R → Time) (p : UnifiedSpace H R) : ℝ :=
  let h := PathSample.devHost dep x
  let mLo := PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi := PathSample.hostRegime (extractHyper p.1) h (τ_hi_reg p)
  let X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))
    * (∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
        Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo + (k : ℤ))))
          * Real.tanh (p.1 (.devRegimeParam x 7 (mLo + (k : ℤ)))) ^ 2)
    * (min B (backlog X (τ_lo p)) ^ 2 + 2 * B * (X (τ_hi p) - X (τ_lo p)))

theorem devPBiasBlWinSq_nonneg (dep : Deployment H R) (x : Option (Fin R)) {B : ℝ} (hB : 0 ≤ B)
    {τ_lo τ_hi_reg τ_hi : UnifiedSpace H R → Time} (hle : ∀ p, τ_lo p ≤ τ_hi p) (p : UnifiedSpace H R) :
    0 ≤ devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi p := by
  unfold devPBiasBlWinSq
  have hmono : Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x)) :=
    switchedCox_monotone _ _ _ _ _ _ _ _
  have hinc : 0 ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x) (τ_hi p)
      - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x) (τ_lo p) :=
    sub_nonneg.mpr (hmono (hle p))
  have hsum : 0 ≤ ∑ k ∈ Finset.range ((PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ_hi_reg p)
      - PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ_lo p)).toNat + 1),
      Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6
        (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ_lo p) + (k : ℤ))))
        * Real.tanh (p.1 (.devRegimeParam x 7
        (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ_lo p) + (k : ℤ)))) ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have h2 : 0 ≤ min B (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep x)) (τ_lo p)) ^ 2 + 2 * B *
      (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x) (τ_hi p)
        - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x) (τ_lo p)) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hB) hinc)
  exact mul_nonneg (mul_nonneg (by positivity) hsum) h2

/-- Deterministic pointwise domination of `|pBias(m) * backlog (hostPaused h) q|` by
`Real.sqrt (devPBiasBlWinSq ...)`. -/
theorem abs_devPBias_mul_backlog_le_sqrt (dep : Deployment H R) (x : Option (Fin R)) {B : ℝ}
    (hB : 0 ≤ B) {τ_lo τ_hi_reg τ_hi : UnifiedSpace H R → Time} (p : UnifiedSpace H R)
    {t_r q : Time} (ht1 : τ_lo p ≤ t_r) (ht2 : t_r ≤ τ_hi_reg p)
    (hq1 : τ_lo p ≤ q) (hq2 : q ≤ τ_hi p)
    (hbl_le : backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep x)) q ≤ B) :
    let h := PathSample.devHost dep x
    let m := PathSample.hostRegime (extractHyper p.1) h t_r
    |PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs (extractHyper p.1) h)
          (2 / 5) ((extractHyper p.1) (.devRegimeParam x 6 m))
        * Real.tanh ((extractHyper p.1) (.devRegimeParam x 7 m))
        * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) q|
      ≤ Real.sqrt (devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi p) := by
  intro h m
  rw [← Real.sqrt_sq (abs_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_abs]
  set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  set mLo := PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  set mHi := PathSample.hostRegime (extractHyper p.1) h (τ_hi_reg p)
  have hmLo : mLo ≤ m := by
    unfold mLo m PathSample.hostRegime regimeIdx
    exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left ht1 (PathSample.logNorm_pos _ _ _).le))
  have hmHi : m ≤ mHi := by
    unfold m mHi PathSample.hostRegime regimeIdx
    exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left ht2 (PathSample.logNorm_pos _ _ _).le))
  have hX_tame : Tame X := switchedCox_tame _ _ _ _ _ _ _ _
  have hX_mono : Monotone X := switchedCox_monotone _ _ _ _ _ _ _ _
  have hbl_step : backlog X q ≤ backlog X (τ_lo p) + (X (τ_hi p) - X (τ_lo p)) := by
    have h1 := backlog_step_le hX_tame hX_mono hq1
    have h2 : max 0 (backlog X (τ_lo p) - (q - τ_lo p)) ≤ backlog X (τ_lo p) :=
      max_le (backlog_nonneg _ _) (by linarith)
    have h3 : X q ≤ X (τ_hi p) := hX_mono hq2
    linarith
  have hbl_sq : backlog X q ^ 2
      ≤ min B (backlog X (τ_lo p)) ^ 2 + 2 * B * (X (τ_hi p) - X (τ_lo p)) := by
    have hbl_nn : 0 ≤ backlog X q := backlog_nonneg _ _
    have hbl_eq : backlog X q = min B (backlog X q) := (min_eq_right hbl_le).symm
    have hle1 : min B (backlog X q) ≤ min B (backlog X (τ_lo p)) + (X (τ_hi p) - X (τ_lo p)) := by
      have hinc_nn : 0 ≤ X (τ_hi p) - X (τ_lo p) := sub_nonneg.mpr (hX_mono (hq1.trans hq2))
      rcases le_total B (backlog X (τ_lo p)) with hBm | hBm
      · rw [min_eq_left hBm]; linarith [min_le_left B (backlog X q)]
      · rw [min_eq_right hBm]; exact (min_le_right B (backlog X q)).trans hbl_step
    have hsum2 : min B (backlog X q) + min B (backlog X (τ_lo p)) ≤ 2 * B := by
      linarith [min_le_left B (backlog X q), min_le_left B (backlog X (τ_lo p))]
    have hdiff_le : min B (backlog X q) - min B (backlog X (τ_lo p)) ≤ X (τ_hi p) - X (τ_lo p) := by
      linarith
    have hnn_sum : 0 ≤ min B (backlog X q) + min B (backlog X (τ_lo p)) :=
      add_nonneg (le_min hB hbl_nn) (le_min hB (backlog_nonneg _ _))
    have hprod : (min B (backlog X q) - min B (backlog X (τ_lo p)))
          * (min B (backlog X q) + min B (backlog X (τ_lo p)))
        ≤ (X (τ_hi p) - X (τ_lo p)) * (2 * B) := by
      rcases le_total (min B (backlog X (τ_lo p))) (min B (backlog X q)) with hd | hd
      · exact mul_le_mul hdiff_le hsum2 hnn_sum (sub_nonneg.mpr (hX_mono (hq1.trans hq2)))
      · have hneg : (min B (backlog X q) - min B (backlog X (τ_lo p)))
            * (min B (backlog X q) + min B (backlog X (τ_lo p))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) hnn_sum
        exact hneg.trans (mul_nonneg (sub_nonneg.mpr (hX_mono (hq1.trans hq2))) (by linarith))
    rw [hbl_eq]; nlinarith
  have hp_sq : (PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs (extractHyper p.1) h)
        (2 / 5) ((extractHyper p.1) (.devRegimeParam x 6 m))
      * Real.tanh ((extractHyper p.1) (.devRegimeParam x 7 m))) ^ 2
      ≤ (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))
        * ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
            Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo + (k : ℤ))))
              * Real.tanh (p.1 (.devRegimeParam x 7 (mLo + (k : ℤ)))) ^ 2 := by
    rw [mul_pow]; unfold PathSample.logNorm
    change (Real.exp (Real.log (1 / 200) + 3 / 5 * p.1 (.xiHostOs h)
        + 2 / 5 * p.1 (.devRegimeParam x 6 m))) ^ 2
      * Real.tanh (p.1 (.devRegimeParam x 7 m)) ^ 2 ≤ _
    have hsq_eq : (Real.exp (Real.log (1 / 200) + 3 / 5 * p.1 (.xiHostOs h)
            + 2 / 5 * p.1 (.devRegimeParam x 6 m))) ^ 2
          * Real.tanh (p.1 (.devRegimeParam x 7 m)) ^ 2
        = (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))
          * (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 m))
            * Real.tanh (p.1 (.devRegimeParam x 7 m)) ^ 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_pow, mul_pow,
        ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      push_cast; ring
    rw [hsq_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hk_mem : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by
      rw [Finset.mem_range]; omega
    have hm_eq : m = mLo + ((m - mLo).toNat : ℤ) := by omega
    rw [hm_eq]
    exact Finset.single_le_sum
      (f := fun k : ℕ => Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo + (k : ℤ))))
        * Real.tanh (p.1 (.devRegimeParam x 7 (mLo + (k : ℤ)))) ^ 2)
      (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hk_mem
  rw [mul_pow]
  exact mul_le_mul hp_sq hbl_sq (sq_nonneg _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))

/-- Measurability of `hostPaused h` at a random measurable time `τ`. -/
theorem measurable_hostPaused_at (h : H) {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ p) := by
  classical
  -- Follow `measurable_devBiasEp_at` via dyadic-rational right-continuous limit!
  let sw : HyperSpace H R → Time → ℝ := fun θ => pausedPath (θ (.swHostCells h))
  let lamSw : HyperSpace H R → ℝ := fun θ => PathSample.hostSwRate (extractHyper θ) h
  let mean₁ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₁ (extractHyper θ) h m
  let mean₂ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₂ (extractHyper θ) h m
  let rate₁ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    w * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let rate₂ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    (1 - w) * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let raw : UnifiedSpace H R → Time → ℝ := fun p =>
    switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
      (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
      (fun m => pausedPath (p.2 (.hostPauseCells h 1 m)))
  have hsig_m : Measurable sigmoid := by
    unfold sigmoid; exact (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv
  have htanh_m : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hgp_m : ∀ k : Fin 4, Measurable fun q : HyperSpace H R × Time =>
      PathSample.hostGP (extractHyper q.1) h k q.2 := fun k => by
    unfold PathSample.hostGP PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    have hm1 : Measurable fun q : HyperSpace H R × Time => q.1 (.hostModGP h k) :=
      (measurable_pi_apply (HyperCoord.hostModGP h k : HyperCoord H R)).comp measurable_fst
    have hm2 : Measurable fun q : HyperSpace H R × Time =>
        q.2 / Real.exp (Real.log 120 + (3 / 5 : ℝ) * q.1 (.hostModTimeG h k)) :=
      measurable_snd.div (Real.measurable_exp.comp (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostModTimeG h k : HyperCoord H R)).comp measurable_fst))))
    exact (measurable_stationaryPath_uncurry 1 1).comp (hm1.prodMk hm2)
  have hbl_m : ∀ m, Measurable fun q : HyperSpace H R × Time =>
      PathSample.hostBlockLoad (extractHyper q.1) h m q.2 0 := fun m => by
    unfold PathSample.hostBlockLoad softmaxLoad PathSample.xiOs PathSample.xiNet
      extractHyper extractHyperCoord; dsimp only
    have ha0 : Measurable fun q : HyperSpace H R × Time =>
        (-7 + 3 / 2 * q.1 (.xiHostOs h) + 2 / 5 * q.1 (.hostRegimeParam h 0 m))
          + sigmoid (1 / 2 * q.1 (.hostRegimeParam h 1 m))
            * Real.tanh (PathSample.hostGP (extractHyper q.1) h 0 q.2) :=
      (((measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst))).add
        (measurable_const.mul ((measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R)).comp
          measurable_fst)))).add ((hsig_m.comp (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 1 m : HyperCoord H R)).comp measurable_fst))).mul
        (htanh_m.comp (hgp_m 0)))
    have ha1 : Measurable fun q : HyperSpace H R × Time =>
        (-65 / 10 + 2 * (4 / 5 * q.1 .xiGlobalNet + 3 / 5 * q.1 (.xiHostNet h))
            + 2 / 5 * q.1 (.hostRegimeParam h 2 m))
          + sigmoid (1 / 2 * q.1 (.hostRegimeParam h 3 m))
            * Real.tanh (PathSample.hostGP (extractHyper q.1) h 1 q.2) :=
      (((measurable_const.add (measurable_const.mul ((measurable_const.mul
        ((measurable_pi_apply (HyperCoord.xiGlobalNet : HyperCoord H R)).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply (HyperCoord.xiHostNet h : HyperCoord H R)).comp
          measurable_fst))))).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 2 m : HyperCoord H R)).comp
          measurable_fst)))).add ((hsig_m.comp (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 3 m : HyperCoord H R)).comp measurable_fst))).mul
        (htanh_m.comp (hgp_m 1)))
    have hsum_m : Measurable fun q : HyperSpace H R × Time =>
        ∑ j : Fin 2, Real.exp (if j = 0 then
            (-7 + 3 / 2 * q.1 (.xiHostOs h) + 2 / 5 * q.1 (.hostRegimeParam h 0 m))
              + sigmoid (1 / 2 * q.1 (.hostRegimeParam h 1 m))
                * Real.tanh (PathSample.hostGP (extractHyper q.1) h 0 q.2)
          else (-65 / 10 + 2 * (4 / 5 * q.1 .xiGlobalNet + 3 / 5 * q.1 (.xiHostNet h))
              + 2 / 5 * q.1 (.hostRegimeParam h 2 m))
            + sigmoid (1 / 2 * q.1 (.hostRegimeParam h 3 m))
              * Real.tanh (PathSample.hostGP (extractHyper q.1) h 1 q.2)) :=
      Finset.measurable_sum _ fun j _ => by
        fin_cases j
        · exact Real.measurable_exp.comp ha0
        · exact Real.measurable_exp.comp ha1
    exact measurable_const.mul ((Real.measurable_exp.comp ha0).div (measurable_const.add hsum_m))
  have hm1_m : ∀ m, Measurable fun θ : HyperSpace H R => mean₁ θ m := fun m => by
    unfold mean₁ PathSample.hostPauseMean₁ PathSample.xiOs PathSample.logNorm
      extractHyper extractHyperCoord; dsimp only
    exact Real.measurable_exp.comp
      ((measurable_const.add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
        (measurable_const.mul
          (measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m : HyperCoord H R))))
  have hm2_m : ∀ m, Measurable fun θ : HyperSpace H R => mean₂ θ m := fun m => by
    unfold mean₂ PathSample.hostPauseMean₂ PathSample.xiOs PathSample.logNorm
      extractHyper extractHyperCoord; dsimp only
    exact Real.measurable_exp.comp
      ((measurable_const.add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
        (measurable_const.mul
          (measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m : HyperCoord H R))))
  have hw_m : ∀ m, Measurable fun θ : HyperSpace H R => PathSample.hostPauseWeight (extractHyper θ) h m := fun m => by
    unfold PathSample.hostPauseWeight extractHyper extractHyperCoord; dsimp only
    exact hsig_m.comp (measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 6 m : HyperCoord H R))))
  have hr1_m : ∀ m, Measurable fun q : HyperSpace H R × Time => rate₁ q.1 m q.2 := fun m =>
    (((hw_m m).comp measurable_fst).mul (hbl_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul ((hm2_m m).comp measurable_fst)))
  have hr2_m : ∀ m, Measurable fun q : HyperSpace H R × Time => rate₂ q.1 m q.2 := fun m =>
    ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul (hbl_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul ((hm2_m m).comp measurable_fst)))
  have hlam_m : Measurable lamSw := by
    unfold lamSw PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    exact Real.measurable_exp.comp (measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.swHostRateG h : HyperCoord H R))))
  have hraw_at : ∀ u : Time, Measurable fun p : UnifiedSpace H R => raw p u := fun u =>
    @measurable_switchedCoxRaw_all (HyperSpace H R) (DynSpace H R) _ _
      sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun ω m => ω (.hostPauseCells h 0 m)) (fun ω m => ω (.hostPauseCells h 1 m))
      (fun s => (measurable_pausedPath s).comp
        (measurable_pi_apply (HyperCoord.swHostCells h : HyperCoord H R)))
      (fun θ s => pausedPath_rightContinuous (θ (.swHostCells h)) s)
      hlam_m hr1_m hr2_m hm1_m hm2_m
      (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 0 m : DynCoord H R))
      (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 1 m : DynCoord H R)) u
  have hcont_bl : ∀ (θ : HyperSpace H R) (m : ℤ),
      Continuous (fun t => PathSample.hostBlockLoad (extractHyper θ) h m t 0) :=
    fun θ m => continuous_hostBlockLoad_sh θ h m
  have hden_pos : ∀ (θ : HyperSpace H R) (m : ℤ), 0 < PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
      + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m :=
    fun θ m => hostPauseDenom_pos_sh θ h m
  have hraw_mono : ∀ p, Monotone (raw p) := fun p =>
    switchedCoxRaw_monotone (pausedPath_zero _) (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le
      (fun m => (continuous_const.mul (hcont_bl p.1 m)).div_const _)
      (fun m => (continuous_const.mul (hcont_bl p.1 m)).div_const _)
      (fun m u => div_nonneg (mul_nonneg (sigmoid_pos _).le (mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le))
        (hden_pos p.1 m).le)
      (fun m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (sigmoid_lt_one _).le)
        (mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le)) (hden_pos p.1 m).le)
      (M₁ := fun m => PathSample.hostPauseWeight (extractHyper p.1) h m * (1 / 4)
        / (PathSample.hostPauseWeight (extractHyper p.1) h m * mean₁ p.1 m
          + (1 - PathSample.hostPauseWeight (extractHyper p.1) h m) * mean₂ p.1 m))
      (M₂ := fun m => (1 - PathSample.hostPauseWeight (extractHyper p.1) h m) * (1 / 4)
        / (PathSample.hostPauseWeight (extractHyper p.1) h m * mean₁ p.1 m
          + (1 - PathSample.hostPauseWeight (extractHyper p.1) h m) * mean₂ p.1 m))
      (fun m u => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hostBlockLoad_lt_quarter _ h m u 0).le (sigmoid_pos _).le) (hden_pos p.1 m).le)
      (fun m u => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hostBlockLoad_lt_quarter _ h m u 0).le (sub_nonneg.mpr (sigmoid_lt_one _).le))
        (hden_pos p.1 m).le)
      (fun m => (PathSample.logNorm_pos _ _ _).le) (fun m => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have htame_m : MeasurableSet {p : UnifiedSpace H R | Tame (raw p)} := by
    have heq : {p : UnifiedSpace H R | Tame (raw p)}
        = ⋃ B : ℕ, ⋂ n : ℕ, {p : UnifiedSpace H R | raw p 0 - raw p (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} := by
      ext p; simp only [Set.mem_ofPred_eq, Tame, Set.mem_iUnion, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
      measurableSet_le (((hraw_at 0).sub (hraw_at (-(n : ℝ)))).sub measurable_const) measurable_const
  have hhp_at : ∀ u : Time, Measurable fun p : UnifiedSpace H R =>
      PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h u := fun u => by
    have hpt : ∀ p, PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h u
        = if Tame (raw p) then raw p u else 0 := fun p => by
      rw [hostPaused_eq_switchedCox_sh h p]
      by_cases ht : Tame (raw p)
      · rw [switchedCox_eq_raw (sw := sw p.1) (lamSw := lamSw p.1) (rate₁ := rate₁ p.1) (rate₂ := rate₂ p.1)
          (mean₁ := mean₁ p.1) (mean₂ := mean₂ p.1)
          (path₁ := fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (path₂ := fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) ht (hraw_mono p), ite_eq_left ht]
      · have h0 : switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
            (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
            (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = fun _ => 0 := by
          unfold switchedCox; exact ite_eq_right fun h => ht h.1
        rw [h0, ite_eq_right ht]
    simpa only [hpt] using Measurable.ite htame_m (hraw_at u) measurable_const
  have hrc : ∀ (p : UnifiedSpace H R) (t : Time), ContinuousWithinAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
      (Set.Ici t) t := fun p t => by
    rw [hostPaused_eq_switchedCox_sh h p]
    by_cases ht : Tame (raw p)
    · rw [switchedCox_eq_raw (sw := sw p.1) (lamSw := lamSw p.1) (rate₁ := rate₁ p.1) (rate₂ := rate₂ p.1)
        (mean₁ := mean₁ p.1) (mean₂ := mean₂ p.1)
        (path₁ := fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
        (path₂ := fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) ht (hraw_mono p)]
      -- Right-continuity of `switchedCoxRaw`
      exact switchedCoxRaw_rightContinuous_sh
        (pausedPath_zero _) (pausedPath_monotone _) (pausedPath_rightContinuous _)
        (PathSample.logNorm_pos _ _ _).le
        (fun m => (continuous_const.mul (hcont_bl p.1 m)).div_const _)
        (fun m => (continuous_const.mul (hcont_bl p.1 m)).div_const _)
        (fun m u => div_nonneg (mul_nonneg (sigmoid_pos _).le (mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le))
          (hden_pos p.1 m).le)
        (fun m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (sigmoid_lt_one _).le)
          (mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le)) (hden_pos p.1 m).le)
        (fun m u => div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hostBlockLoad_lt_quarter _ h m u 0).le (sigmoid_pos _).le) (hden_pos p.1 m).le)
        (fun m u => div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hostBlockLoad_lt_quarter _ h m u 0).le (sub_nonneg.mpr (sigmoid_lt_one _).le))
          (hden_pos p.1 m).le)
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _) t
    · have h0 : switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
          (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = fun _ => 0 := by
        unfold switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0]; exact continuousWithinAt_const
  let f : UnifiedSpace H R → ℝ → ℝ := fun p =>
    PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  exact @measurable_of_rightContinuous_at (UnifiedSpace H R) _ f hhp_at hrc τ hτ_m

/-- Measurability of `backlog (hostPaused h) (τ p)` at a random measurable time `τ`. -/
theorem measurable_backlog_hostPaused (h : H) {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ) :
    Measurable fun p : UnifiedSpace H R =>
      backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (τ p) := by
  have h1 : ∀ p : UnifiedSpace H R,
      backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (τ p)
        = ⨆ q : {q : ℚ // (q : ℝ) ≤ 0},
            (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ p)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ p + (q : ℝ))
              + (q : ℝ)) := fun p => by
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
    have hXt : Tame X := switchedCox_tame _ _ _ _ _ _ _ _
    have hXm : Monotone X := switchedCox_monotone _ _ _ _ _ _ _ _
    have hbg := isBacklog_backlog hXt hXm (τ p)
    have : Nonempty {q : ℚ // (q : ℝ) ≤ 0} := ⟨⟨0, by norm_num⟩⟩
    have hbdd : BddAbove (Set.range fun q : {q : ℚ // (q : ℝ) ≤ 0} =>
        X (τ p) - X (τ p + (q : ℝ)) + (q : ℝ)) := by
      refine ⟨backlog X (τ p), ?_⟩
      rintro _ ⟨⟨q, hq⟩, rfl⟩
      have hmem : X (τ p) - X (τ p + (q : ℝ)) + (q : ℝ)
          ∈ {x | ∃ s ≤ τ p, x = X (τ p) - X s - (τ p - s)} :=
        ⟨τ p + (q : ℝ), by linarith, by ring⟩
      exact hbg.1 hmem
    apply le_antisymm
    · refine hbg.2 ?_
      rintro _ ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs with rfl | hlt
      · have hle := le_ciSup (f := fun q : {q : ℚ // (q : ℝ) ≤ 0} =>
          X (τ p) - X (τ p + (q : ℝ)) + (q : ℝ)) hbdd ⟨0, by norm_num⟩
        simpa using hle
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - τ p - ε < s - τ p by linarith)
        have hq0 : (q : ℝ) ≤ 0 := by linarith
        have hle := le_ciSup (f := fun q : {q : ℚ // (q : ℝ) ≤ 0} =>
          X (τ p) - X (τ p + (q : ℝ)) + (q : ℝ)) hbdd ⟨q, hq0⟩
        have hXm_le : X (τ p + (q : ℝ)) ≤ X s := hXm (by linarith)
        linarith
    · refine ciSup_le fun ⟨q, hq⟩ => ?_
      have hmem : X (τ p) - X (τ p + (q : ℝ)) + (q : ℝ)
          ∈ {x | ∃ s ≤ τ p, x = X (τ p) - X s - (τ p - s)} :=
        ⟨τ p + (q : ℝ), by linarith, by ring⟩
      exact hbg.1 hmem
  have hfun : (fun p : UnifiedSpace H R =>
        backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (τ p))
      = fun p => ⨆ q : {q : ℚ // (q : ℝ) ≤ 0},
          (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ p)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ p + (q : ℝ))
            + (q : ℝ)) := funext h1
  rw [hfun]
  exact Measurable.iSup fun q =>
    ((measurable_hostPaused_at h hτ_m).sub (measurable_hostPaused_at h (hτ_m.add measurable_const))).add
      measurable_const

private theorem hostPaused_cells_indep_sh (h : H)
    [DecidablePred (isHostPauseDynCoord (R := R) h)]
    (v_d : (c : {c : DynCoord H R // ¬ isHostPauseDynCoord (R := R) h c}) → c.1.Val) :
    let Pd := isHostPauseDynCoord (R := R) h
    let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
    let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
    iIndepFun (fun (k : Fin 2 × ℤ) u_d =>
      if k.1 = 0 then ed.symm (u_d, v_d) (.hostPauseCells h 0 k.2)
      else ed.symm (u_d, v_d) (.hostPauseCells h 1 k.2)) μ_d := by
  let Pd := isHostPauseDynCoord (R := R) h
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
  have hcoord_Pd : ∀ (ph : Fin 2) (m : ℤ) u,
      ed.symm (u, v_d) (.hostPauseCells h ph m) = u ⟨.hostPauseCells h ph m, rfl⟩ := fun ph m u =>
    dite_eq_left (show Pd (.hostPauseCells h ph m) from rfl)
  have hind_pi : iIndepFun (fun (c : {c : DynCoord H R // Pd c})
      (u_d : (k : {c : DynCoord H R // Pd c}) → k.1.Val) => u_d c) μ_d :=
    iIndepFun_infinitePi (P := fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1)
      (X := fun _ x => x) (fun _ => measurable_id)
  let g : Fin 2 × ℤ → {c : DynCoord H R // Pd c} := fun k => ⟨.hostPauseCells h k.1 k.2, rfl⟩
  have hg_inj : Function.Injective g := fun ⟨p1, m1⟩ ⟨p2, m2⟩ heq => by
    have := congrArg Subtype.val heq
    simp only [g, DynCoord.hostPauseCells.injEq] at this
    exact Prod.ext this.2.1 this.2.2
  have heq : (fun (k : Fin 2 × ℤ) (u_d : (c : {c : DynCoord H R // Pd c}) → c.1.Val) =>
        if k.1 = 0 then ed.symm (u_d, v_d) (.hostPauseCells h 0 k.2)
        else ed.symm (u_d, v_d) (.hostPauseCells h 1 k.2)) = fun k u_d => u_d (g k) := by
    funext ⟨ph, m⟩ u_d; fin_cases ph
    · change (if (0 : Fin 2) = 0 then _ else _) = _; rw [ite_eq_left rfl, hcoord_Pd]; rfl
    · change (if (1 : Fin 2) = 0 then _ else _) = _
      rw [ite_eq_right (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)), hcoord_Pd]; rfl
  change iIndepFun (fun (k : Fin 2 × ℤ) u_d => _) μ_d; rw [heq]; exact hind_pi.precomp hg_inj

private theorem hostPaused_cells_law_sh (h : H) (ph : Fin 2) (m : ℤ)
    [DecidablePred (isHostPauseDynCoord (R := R) h)]
    (v_d : (c : {c : DynCoord H R // ¬ isHostPauseDynCoord (R := R) h c}) → c.1.Val) :
    let Pd := isHostPauseDynCoord (R := R) h
    let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
    let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
    HasLaw (fun u_d => ed.symm (u_d, v_d) (.hostPauseCells h ph m)) (cellsLaw 1 unitExp) μ_d := by
  let Pd := isHostPauseDynCoord (R := R) h
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  let c₀ : {c : DynCoord H R // Pd c} := ⟨.hostPauseCells h ph m, rfl⟩
  have heq : (fun u_d => ed.symm (u_d, v_d) (.hostPauseCells h ph m)) = fun u_d => u_d c₀ :=
    funext fun u_d => dite_eq_left (show Pd (.hostPauseCells h ph m) from rfl)
  change HasLaw _ (cellsLaw 1 unitExp) _; rw [heq]
  exact ⟨(measurable_pi_apply c₀).aemeasurable, Measure.infinitePi_map_eval _ c₀⟩

private theorem pbias_termA_le (h : H) {B : ℝ} (hB : 0 ≤ B)
    {τ_lo : UnifiedSpace H R → Time} (hlo_m : Measurable τ_lo)
    {W_out : UnifiedSpace H R → ℝ≥0∞} (hWo_m : Measurable W_out)
    [DecidablePred (isHostPauseHyperCoord (R := R) h)]
    [DecidablePred (isHostPauseDynCoord (R := R) h)]
    (hWo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = W_out ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hlo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d))) :
    ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (min B (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (τ_lo p)) ^ 2)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (B ^ 2 * fpPBiasHostLoad + (172 / 9 : ℝ) * B * fpPBiasHostCvar)
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
  let Ph := isHostPauseHyperCoord (R := R) h
  let Pd := isHostPauseDynCoord (R := R) h
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  have hbl_m : Measurable fun p => backlog (X p) (τ_lo p) := measurable_backlog_hostPaused h hlo_m
  have hxi_m : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
  have hcoord_Ph : ∀ {c : HyperCoord H R} (hc : Ph c) u v₁ v₂, eh.symm (u, v₁) c = eh.symm (u, v₂) c :=
    fun {c} hc u v₁ v₂ => by
      have h1 : eh.symm (u, v₁) c = u ⟨c, hc⟩ := dite_eq_left hc
      have h2 : eh.symm (u, v₂) c = u ⟨c, hc⟩ := dite_eq_left hc
      exact h1.trans h2.symm
  have hcoord_nPh : ∀ {c : HyperCoord H R} (hc : ¬ Ph c) u₁ u₂ v, eh.symm (u₁, v) c = eh.symm (u₂, v) c :=
    fun {c} hc u₁ u₂ v => by
      have h1 : eh.symm (u₁, v) c = v ⟨c, hc⟩ := dite_eq_right hc
      have h2 : eh.symm (u₂, v) c = v ⟨c, hc⟩ := dite_eq_right hc
      exact h1.trans h2.symm
  let sw : HyperSpace H R → Time → ℝ := fun θ => pausedPath (θ (.swHostCells h))
  let lamSw : HyperSpace H R → ℝ := fun θ => PathSample.hostSwRate (extractHyper θ) h
  let mean₁ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₁ (extractHyper θ) h m
  let mean₂ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₂ (extractHyper θ) h m
  let rate₁ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    w * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let rate₂ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    (1 - w) * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let W_in : HyperSpace H R → ℝ := fun θ => Real.exp ((6 / 5 : ℝ) * θ (.xiHostOs h))
  have hcont_bl : ∀ (θ : HyperSpace H R) (m : ℤ),
      Continuous (fun t => PathSample.hostBlockLoad (extractHyper θ) h m t 0) :=
    fun θ m => continuous_hostBlockLoad_sh θ h m
  have hden_pos : ∀ (θ : HyperSpace H R) (m : ℤ), 0 < PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
      + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m :=
    fun θ m => hostPauseDenom_pos_sh θ h m
  have hload_id : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u
      = PathSample.hostBlockLoad (extractHyper θ) h m u 0 := fun θ m u => by
    dsimp only [rate₁, rate₂]
    set w := PathSample.hostPauseWeight (extractHyper θ) h m
    set ld := PathSample.hostBlockLoad (extractHyper θ) h m u 0
    have hdp : w * mean₁ θ m + (1 - w) * mean₂ θ m ≠ 0 := (hden_pos θ m).ne'
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    rw [show mean₁ θ m * (w * ld) + mean₂ θ m * ((1 - w) * ld)
        = ld * (w * mean₁ θ m + (1 - w) * mean₂ θ m) by ring]
    exact mul_div_cancel_right₀ ld hdp
  have hvar_id : ∀ θ m u, 2 * (mean₁ θ m ^ 2 * rate₁ θ m u + mean₂ θ m ^ 2 * rate₂ θ m u)
      ≤ 2 * PathSample.hostBlockLoad (extractHyper θ) h m u 0 * (mean₁ θ m + mean₂ θ m) := fun θ m u => by
    dsimp only [rate₁, rate₂]
    have hdp := hden_pos θ m
    have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
    have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
    have hm1 : 0 < mean₁ θ m := PathSample.logNorm_pos _ _ _
    have hm2 : 0 < mean₂ θ m := PathSample.logNorm_pos _ _ _
    have hld : 0 ≤ PathSample.hostBlockLoad (extractHyper θ) h m u 0 :=
      mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le
    rw [show 2 * (mean₁ θ m ^ 2 * (PathSample.hostPauseWeight (extractHyper θ) h m
          * PathSample.hostBlockLoad (extractHyper θ) h m u 0
          / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
            + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
        + mean₂ θ m ^ 2 * ((1 - PathSample.hostPauseWeight (extractHyper θ) h m)
          * PathSample.hostBlockLoad (extractHyper θ) h m u 0
          / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
            + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m)))
        = (2 * PathSample.hostBlockLoad (extractHyper θ) h m u 0
          * (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m ^ 2
            + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m ^ 2))
          / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
            + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m) by ring]
    rw [div_le_iff₀ hdp]
    have hinner : PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m ^ 2
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m ^ 2
      ≤ (mean₁ θ m + mean₂ θ m) * (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m) := by nlinarith
    nlinarith
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4 : ℝ) * Real.exp (-6 + (27 / 10 : ℝ) * θ (.xiHostOs h) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m))
  let V_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    2 * ((1 / 4 : ℝ) * (1 / 500 : ℝ) * Real.exp (-6 + (33 / 10 : ℝ) * θ (.xiHostOs h)
      + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 4 m))
    + (1 / 4 : ℝ) * (3 / 250 : ℝ) * Real.exp (-6 + (33 / 10 : ℝ) * θ (.xiHostOs h)
      + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 5 m)))
  have hL_le : ∀ θ m u, W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) ≤ L_cap θ m := by
    intro θ m u; rw [hload_id]
    have hsm := softmaxLoad_le_exp (fun j : Fin 2 =>
      if j = 0 then (-7 + (3 / 2) * PathSample.xiOs (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 1 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u)
      else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 3 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 u)) 0
    have hst1 := Unisono.Solutions.Adaptive.Unified.sigmoid_mul_tanh_le_one
      ((1 / 2) * θ (.hostRegimeParam h 1 m)) (PathSample.hostGP (extractHyper θ) h 0 u)
    dsimp only [W_in, L_cap]; unfold PathSample.hostBlockLoad
    calc Real.exp ((6 / 5 : ℝ) * θ (.xiHostOs h)) * ((1 / 4 : ℝ) * softmaxLoad _ (0 : Fin 2))
        ≤ Real.exp ((6 / 5 : ℝ) * θ (.xiHostOs h))
            * ((1 / 4 : ℝ) * Real.exp (-6 + (3 / 2 : ℝ) * θ (.xiHostOs h)
              + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m))) := by
          gcongr; refine hsm.trans (Real.exp_le_exp.mpr ?_)
          simp only [↓reduceIte, PathSample.xiOs, extractHyper, extractHyperCoord, id_eq]; linarith
      _ = (1 / 4 : ℝ) * Real.exp (-6 + (27 / 10 : ℝ) * θ (.xiHostOs h)
            + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hV_le : ∀ θ m u, W_in θ * (2 * (mean₁ θ m ^ 2 * rate₁ θ m u + mean₂ θ m ^ 2 * rate₂ θ m u))
      ≤ V_cap θ m := by
    intro θ m u
    have hv1 := mul_le_mul_of_nonneg_left (hvar_id θ m u) (Real.exp_pos ((6 / 5 : ℝ) * θ (.xiHostOs h))).le
    have hbl_le : W_in θ * PathSample.hostBlockLoad (extractHyper θ) h m u 0 ≤ L_cap θ m := by
      rw [← hload_id]; exact hL_le θ m u
    have hm1_e : L_cap θ m * mean₁ θ m
        = (1 / 4 : ℝ) * (1 / 500 : ℝ) * Real.exp (-6 + (33 / 10 : ℝ) * θ (.xiHostOs h)
          + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 4 m)) := by
      dsimp only [L_cap, mean₁]; unfold PathSample.hostPauseMean₁ PathSample.logNorm PathSample.xiOs
        extractHyper extractHyperCoord; dsimp only [id]
      rw [mul_assoc, ← Real.exp_add, show -6 + 27 / 10 * θ (.xiHostOs h) + 2 / 5 * θ (.hostRegimeParam h 0 m)
          + (Real.log (2 / 1000) + 3 / 5 * θ (.xiHostOs h) + 2 / 5 * θ (.hostRegimeParam h 4 m))
        = Real.log (1 / 500) + (-6 + 33 / 10 * θ (.xiHostOs h) + 2 / 5 * θ (.hostRegimeParam h 0 m)
          + 2 / 5 * θ (.hostRegimeParam h 4 m)) by norm_num; ring,
        Real.exp_add, Real.exp_log (by norm_num)]; ring
    have hm2_e : L_cap θ m * mean₂ θ m
        = (1 / 4 : ℝ) * (3 / 250 : ℝ) * Real.exp (-6 + (33 / 10 : ℝ) * θ (.xiHostOs h)
          + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 5 m)) := by
      dsimp only [L_cap, mean₂]; unfold PathSample.hostPauseMean₂ PathSample.logNorm PathSample.xiOs
        extractHyper extractHyperCoord; dsimp only [id]
      rw [mul_assoc, ← Real.exp_add, show -6 + 27 / 10 * θ (.xiHostOs h) + 2 / 5 * θ (.hostRegimeParam h 0 m)
          + (Real.log (12 / 1000) + 3 / 5 * θ (.xiHostOs h) + 2 / 5 * θ (.hostRegimeParam h 5 m))
        = Real.log (3 / 250) + (-6 + 33 / 10 * θ (.xiHostOs h) + 2 / 5 * θ (.hostRegimeParam h 0 m)
          + 2 / 5 * θ (.hostRegimeParam h 5 m)) by norm_num; ring,
        Real.exp_add, Real.exp_log (by norm_num)]; ring
    have hpos_m : 0 ≤ mean₁ θ m + mean₂ θ m :=
      add_nonneg (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _).le
    dsimp only [V_cap]
    calc W_in θ * (2 * (mean₁ θ m ^ 2 * rate₁ θ m u + mean₂ θ m ^ 2 * rate₂ θ m u))
        ≤ W_in θ * (2 * PathSample.hostBlockLoad (extractHyper θ) h m u 0 * (mean₁ θ m + mean₂ θ m)) := hv1
      _ = 2 * ((W_in θ * PathSample.hostBlockLoad (extractHyper θ) h m u 0) * (mean₁ θ m + mean₂ θ m)) := by ring
      _ ≤ 2 * (L_cap θ m * (mean₁ θ m + mean₂ θ m)) := by gcongr
      _ = 2 * (L_cap θ m * mean₁ θ m + L_cap θ m * mean₂ θ m) := by ring
      _ = _ := by rw [hm1_e, hm2_e]
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal fpPBiasHostLoad := fun m => by
    exact le_of_eq (hyper_exp2_lintegral (c1 := .xiHostOs h) (c2 := .hostRegimeParam h 0 m)
      (fun y => y) (fun y => y) measurable_id measurable_id
      (hasLaw_hyperCoord_fp (.xiHostOs h)) (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m))
      (by simp) (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hV_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpPBiasHostCvar) := fun m => by
    have h3e : ∀ (idx : Fin 18) (c₀ : ℝ), idx ≠ 0 → 0 ≤ c₀ →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (c₀ * Real.exp (-6 + (33 / 10 : ℝ) * θ (.xiHostOs h)
          + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m) + (2 / 5 : ℝ) * θ (.hostRegimeParam h idx m)))
          ∂hyperMeasure
        = ENNReal.ofReal (c₀ * Real.exp (-6 + (33 / 10 : ℝ) ^ 2 / 2
          + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := fun idx c₀ hne hc₀ =>
      hyper_exp3_lintegral (c1 := .xiHostOs h) (c2 := .hostRegimeParam h 0 m)
        (c3 := .hostRegimeParam h idx m) (fun y => y) (fun y => y) (fun y => y) measurable_id measurable_id measurable_id
        (hasLaw_hyperCoord_fp (.xiHostOs h)) (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m))
        (hasLaw_hyperCoord_fp (.hostRegimeParam h idx m))
        (by simp) (by simp) (by simp [hne.symm]) hc₀
    have hrew : ∀ θ, ENNReal.ofReal (V_cap θ m)
        = ENNReal.ofReal (2 * ((1 / 4 : ℝ) * (1 / 500 : ℝ)) * Real.exp (-6 + (33 / 10 : ℝ) * θ (.xiHostOs h)
            + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 4 m)))
          + ENNReal.ofReal (2 * ((1 / 4 : ℝ) * (3 / 250 : ℝ)) * Real.exp (-6 + (33 / 10 : ℝ) * θ (.xiHostOs h)
            + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 5 m))) := fun θ => by
      dsimp only [V_cap]; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    simp_rw [hrew]
    have hm4 : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (2 * ((1 / 4 : ℝ) * (1 / 500 : ℝ)) * Real.exp (-6 + (33 / 10 : ℝ) * θ (.xiHostOs h)
          + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 4 m))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m : HyperCoord H R))))))
    rw [lintegral_add_left hm4, h3e 4 _ (by decide) (by norm_num),
      h3e 5 _ (by decide) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    unfold fpPBiasHostCvar; ring
  refine lintegral_min_sq_of_tail_le
    (hWp_m := hWo_m.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul hxi_m))))
    (hZ_m := hbl_m) (hZ_nn := fun p => backlog_nonneg _ _) hB
    (by unfold fpPBiasHostLoad; positivity) (by unfold fpPBiasHostCvar; positivity)
    fun t ht _ => ?_
  have hraw := switchedCox_unified_weighted_backlog_gt_le Ph Pd
    (sw := sw) (lamSw := lamSw) (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun u₁ u₂ v => by dsimp only [sw]; rw [hcoord_nPh (by simp [Ph, isHostPauseHyperCoord]) u₁ u₂ v])
    (fun u₁ u₂ v => by
      dsimp only [lamSw]; unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hcoord_nPh (by simp [Ph, isHostPauseHyperCoord]) u₁ u₂ v])
    (rate₁ := rate₁) (rate₂ := rate₂) (mean₁ := mean₁) (mean₂ := mean₂)
    (M₁ := fun θ m => PathSample.hostPauseWeight (extractHyper θ) h m * (1 / 4)
      / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
    (M₂ := fun θ m => (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * (1 / 4)
      / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
    (fun θ m => (continuous_const.mul (hcont_bl θ m)).div_const _)
    (fun θ m => (continuous_const.mul (hcont_bl θ m)).div_const _)
    (fun θ m u => div_nonneg (mul_nonneg (sigmoid_pos _).le (mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le))
      (hden_pos θ m).le)
    (fun θ m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (sigmoid_lt_one _).le)
      (mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le)) (hden_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hostBlockLoad_lt_quarter _ h m u 0).le (sigmoid_pos _).le) (hden_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hostBlockLoad_lt_quarter _ h m u 0).le (sub_nonneg.mpr (sigmoid_lt_one _).le))
      (hden_pos θ m).le)
    (fun θ m => (PathSample.logNorm_pos _ _ _).le) (fun θ m => (PathSample.logNorm_pos _ _ _).le)
    (fun θ m u => by rw [hload_id]; exact (hostBlockLoad_lt_quarter _ h m u 0).le)
    (cell₁ := fun ω m => ω (.hostPauseCells h 0 m)) (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
    (hostPaused_cells_indep_sh h)
    (fun v_d m => hostPaused_cells_law_sh h 0 m v_d)
    (fun v_d m => hostPaused_cells_law_sh h 1 m v_d)
    hWo_m hWo_ind (fun _ => (Real.exp_pos _).le)
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))))
    (L_cap := L_cap) (V_cap := V_cap) (E_load := fpPBiasHostLoad) (C_var := fpPBiasHostCvar)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [V_cap]; positivity)
    (by unfold fpPBiasHostLoad; positivity) (by unfold fpPBiasHostCvar; positivity)
    hL_le hV_le
    (fun m u v₁ v₂ => by
      dsimp only [L_cap]
      rw [hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h 0 m) from ⟨rfl, by decide⟩) u v₁ v₂])
    (fun m u v₁ v₂ => by
      dsimp only [V_cap]
      rw [hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h 0 m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h 4 m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h 5 m) from ⟨rfl, by decide⟩) u v₁ v₂])
    (fun m => measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R))))))
    (fun m => measurable_const.mul
      ((measurable_const.mul (Real.measurable_exp.comp
        (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m : HyperCoord H R)))))).add
       (measurable_const.mul (Real.measurable_exp.comp
        (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m : HyperCoord H R))))))))
    hL_int hV_int hlo_ind ht (by
      have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
          (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
        fun p => (hostPaused_eq_switchedCox_sh h p).symm
      simp_rw [hX_sc]; exact measurableSet_lt measurable_const hbl_m)
  have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
      (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
      (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
    fun p => (hostPaused_eq_switchedCox_sh h p).symm
  simp_rw [hX_sc] at hraw; exact hraw

private theorem pbias_termB_le (h : H) {B W_inc : ℝ} (hB : 0 ≤ B)
    {τ_lo τ_hi : UnifiedSpace H R → Time} (hlo_m : Measurable τ_lo) (hhi_m : Measurable τ_hi)
    (hle2 : ∀ p, τ_lo p ≤ τ_hi p) (hwid_i : ∀ p, τ_hi p - τ_lo p ≤ W_inc)
    {W_out : UnifiedSpace H R → ℝ≥0∞} (hWo_m : Measurable W_out)
    [DecidablePred (isHostPauseHyperCoord (R := R) h)]
    [DecidablePred (isHostPauseDynCoord (R := R) h)]
    (hWo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = W_out ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hlo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hhi_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_hi ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d))) :
    ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (2 * B * (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ_hi p)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ_lo p)))
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (2 * B * W_inc * fpPBiasHostLoadInc)
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
  let Ph := isHostPauseHyperCoord (R := R) h
  let Pd := isHostPauseDynCoord (R := R) h
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  have hX_lo_m : Measurable fun p => X p (τ_lo p) := measurable_hostPaused_at h hlo_m
  have hX_hi_m : Measurable fun p => X p (τ_hi p) := measurable_hostPaused_at h hhi_m
  have hcoord_Ph : ∀ {c : HyperCoord H R} (hc : Ph c) u v₁ v₂, eh.symm (u, v₁) c = eh.symm (u, v₂) c :=
    fun {c} hc u v₁ v₂ => by
      have h1 : eh.symm (u, v₁) c = u ⟨c, hc⟩ := dite_eq_left hc
      have h2 : eh.symm (u, v₂) c = u ⟨c, hc⟩ := dite_eq_left hc
      exact h1.trans h2.symm
  have hcoord_nPh : ∀ {c : HyperCoord H R} (hc : ¬ Ph c) u₁ u₂ v, eh.symm (u₁, v) c = eh.symm (u₂, v) c :=
    fun {c} hc u₁ u₂ v => by
      have h1 : eh.symm (u₁, v) c = v ⟨c, hc⟩ := dite_eq_right hc
      have h2 : eh.symm (u₂, v) c = v ⟨c, hc⟩ := dite_eq_right hc
      exact h1.trans h2.symm
  let sw : HyperSpace H R → Time → ℝ := fun θ => pausedPath (θ (.swHostCells h))
  let lamSw : HyperSpace H R → ℝ := fun θ => PathSample.hostSwRate (extractHyper θ) h
  let mean₁ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₁ (extractHyper θ) h m
  let mean₂ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₂ (extractHyper θ) h m
  let rate₁ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    w * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let rate₂ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    (1 - w) * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let W_in : HyperSpace H R → ℝ := fun θ => Real.exp ((6 / 5 : ℝ) * θ (.xiHostOs h))
  have hcont_bl : ∀ (θ : HyperSpace H R) (m : ℤ),
      Continuous (fun t => PathSample.hostBlockLoad (extractHyper θ) h m t 0) :=
    fun θ m => continuous_hostBlockLoad_sh θ h m
  have hden_pos : ∀ (θ : HyperSpace H R) (m : ℤ), 0 < PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
      + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m :=
    fun θ m => hostPauseDenom_pos_sh θ h m
  have hload_id : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u
      = PathSample.hostBlockLoad (extractHyper θ) h m u 0 := fun θ m u => by
    dsimp only [rate₁, rate₂]
    set w := PathSample.hostPauseWeight (extractHyper θ) h m
    set ld := PathSample.hostBlockLoad (extractHyper θ) h m u 0
    have hdp : w * mean₁ θ m + (1 - w) * mean₂ θ m ≠ 0 := (hden_pos θ m).ne'
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    rw [show mean₁ θ m * (w * ld) + mean₂ θ m * ((1 - w) * ld)
        = ld * (w * mean₁ θ m + (1 - w) * mean₂ θ m) by ring]
    exact mul_div_cancel_right₀ ld hdp
  let L_u : HyperSpace H R → ℤ → Time → ℝ := fun θ m u =>
    (1 / 4 : ℝ) * Real.exp (-7 + (27 / 10 : ℝ) * θ (.xiHostOs h) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m))
      * Real.exp (sigmoid ((1 / 2 : ℝ) * θ (.hostRegimeParam h 1 m))
        * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u))
  have hsig_m : Measurable sigmoid := by
    unfold sigmoid; exact (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv
  have htanh_m : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hLu_m : ∀ m, Measurable fun q : HyperSpace H R × Time => L_u q.1 m q.2 := fun m => by
    dsimp only [L_u]; unfold PathSample.hostGP PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    have hgp1 : Measurable fun q : HyperSpace H R × Time => q.1 (.hostModGP h 0) :=
      (measurable_pi_apply (HyperCoord.hostModGP h 0 : HyperCoord H R)).comp measurable_fst
    have hgp2 : Measurable fun q : HyperSpace H R × Time =>
        q.2 / Real.exp (Real.log 120 + (3 / 5 : ℝ) * q.1 (.hostModTimeG h 0)) :=
      measurable_snd.div (Real.measurable_exp.comp (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostModTimeG h 0 : HyperCoord H R)).comp measurable_fst))))
    have hgp : Measurable fun q : HyperSpace H R × Time =>
        stationaryPath 1 1 (q.1 (.hostModGP h 0))
          (q.2 / Real.exp (Real.log 120 + (3 / 5 : ℝ) * q.1 (.hostModTimeG h 0))) :=
      (measurable_stationaryPath_uncurry 1 1).comp (hgp1.prodMk hgp2)
    have hpre_q : Measurable fun q : HyperSpace H R × Time =>
        (1 / 4 : ℝ) * Real.exp (-7 + (27 / 10 : ℝ) * q.1 (.xiHostOs h)
          + (2 / 5 : ℝ) * q.1 (.hostRegimeParam h 0 m)) :=
      measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.add (measurable_const.mul
          ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst))).add
          (measurable_const.mul ((measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R)).comp
            measurable_fst))))
    exact hpre_q.mul
      (Real.measurable_exp.comp ((hsig_m.comp (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 1 m : HyperCoord H R)).comp measurable_fst))).mul
        (htanh_m.comp hgp)))
  have hLu_le : ∀ θ m u, W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) ≤ L_u θ m u := by
    intro θ m u; rw [hload_id]
    have hsm := softmaxLoad_le_exp (fun j : Fin 2 =>
      if j = 0 then (-7 + (3 / 2) * PathSample.xiOs (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 1 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u)
      else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 3 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 u)) 0
    dsimp only [W_in, L_u]; unfold PathSample.hostBlockLoad
    calc Real.exp ((6 / 5 : ℝ) * θ (.xiHostOs h)) * ((1 / 4 : ℝ) * softmaxLoad _ (0 : Fin 2))
        ≤ Real.exp ((6 / 5 : ℝ) * θ (.xiHostOs h)) * ((1 / 4 : ℝ) * Real.exp
            ((-7 + (3 / 2 : ℝ) * θ (.xiHostOs h) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m))
              + sigmoid ((1 / 2 : ℝ) * θ (.hostRegimeParam h 1 m))
                * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u))) := by
          gcongr; simpa only [↓reduceIte, PathSample.xiOs, extractHyper, extractHyperCoord, id_eq] using hsm
      _ = _ := by
          rw [Real.exp_add]
          rw [show Real.exp ((6 / 5 : ℝ) * θ (.xiHostOs h)) * ((1 / 4 : ℝ)
                * (Real.exp (-7 + (3 / 2 : ℝ) * θ (.xiHostOs h) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m))
                  * Real.exp (sigmoid ((1 / 2 : ℝ) * θ (.hostRegimeParam h 1 m))
                    * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u))))
              = (1 / 4 : ℝ)
                * (Real.exp ((6 / 5 : ℝ) * θ (.xiHostOs h))
                  * Real.exp (-7 + (3 / 2 : ℝ) * θ (.xiHostOs h) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m)))
                * Real.exp (sigmoid ((1 / 2 : ℝ) * θ (.hostRegimeParam h 1 m))
                  * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u)) by ring,
            ← Real.exp_add]
          congr 3; ring
  have hLu_int : ∀ m u_t, ∫⁻ θ, ENNReal.ofReal (L_u θ m u_t) ∂hyperMeasure
      ≤ ENNReal.ofReal fpPBiasHostLoadInc := fun m u_t => by
    let pre : HyperSpace H R → ℝ := fun θ =>
      (1 / 4 : ℝ) * Real.exp (-7 + (27 / 10 : ℝ) * θ (.xiHostOs h) + (2 / 5 : ℝ) * θ (.hostRegimeParam h 0 m))
    let gpf : HyperSpace H R → ℝ := fun θ =>
      Real.exp (sigmoid ((1 / 2 : ℝ) * θ (.hostRegimeParam h 1 m))
        * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u_t))
    have hpre_m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (pre θ) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R))))))
    have hgpf_m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (gpf θ) := by
      unfold gpf PathSample.hostGP PathSample.logNorm extractHyper extractHyperCoord; dsimp only [id]
      have hgp1 : Measurable fun θ : HyperSpace H R => θ (.hostModGP h 0) :=
        measurable_pi_apply (HyperCoord.hostModGP h 0 : HyperCoord H R)
      have hgp2 : Measurable fun θ : HyperSpace H R =>
          u_t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * θ (.hostModTimeG h 0)) :=
        measurable_const.div (Real.measurable_exp.comp (measurable_const.add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostModTimeG h 0 : HyperCoord H R)))))
      have hgp_u : Measurable fun θ : HyperSpace H R =>
          stationaryPath 1 1 (θ (.hostModGP h 0))
            (u_t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * θ (.hostModTimeG h 0))) :=
        (measurable_stationaryPath_uncurry 1 1).comp (hgp1.prodMk hgp2)
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((hsig_m.comp (measurable_const.mul (measurable_pi_apply
          (HyperCoord.hostRegimeParam h 1 m : HyperCoord H R)))).mul (htanh_m.comp hgp_u)))
    let S_pg : Set (HyperCoord H R) := {.xiHostOs h, .hostRegimeParam h 0 m}
    let T_pg : Set (HyperCoord H R) := {.hostRegimeParam h 1 m, .hostModGP h 0, .hostModTimeG h 0}
    have hmf_pg : Measurable fun u : (c : {c // c ∈ S_pg}) → c.1.Val =>
        ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-7
          + (27 / 10 : ℝ) * u ⟨.xiHostOs h, Or.inl rfl⟩
          + (2 / 5 : ℝ) * u ⟨.hostRegimeParam h 0 m, Or.inr rfl⟩)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.add (measurable_const.mul
          (measurable_pi_apply (⟨.xiHostOs h, Or.inl rfl⟩ : {c // c ∈ S_pg})))).add
          (measurable_const.mul (measurable_pi_apply (⟨.hostRegimeParam h 0 m, Or.inr rfl⟩ : {c // c ∈ S_pg}))))))
    have hmg_pg : Measurable fun v : (c : {c // c ∈ T_pg}) → c.1.Val =>
        ENNReal.ofReal (Real.exp (sigmoid ((1 / 2 : ℝ) * v ⟨.hostRegimeParam h 1 m, Or.inl rfl⟩)
          * Real.tanh (stationaryPath 1 1 (v ⟨.hostModGP h 0, Or.inr (Or.inl rfl)⟩)
            (u_t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * v ⟨.hostModTimeG h 0, Or.inr (Or.inr rfl)⟩))))) := by
      have hv1 : Measurable fun v : (c : {c // c ∈ T_pg}) → c.1.Val =>
          v ⟨.hostModGP h 0, Or.inr (Or.inl rfl)⟩ :=
        measurable_pi_apply (⟨.hostModGP h 0, Or.inr (Or.inl rfl)⟩ : {c // c ∈ T_pg})
      have hv2 : Measurable fun v : (c : {c // c ∈ T_pg}) → c.1.Val =>
          u_t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * v ⟨.hostModTimeG h 0, Or.inr (Or.inr rfl)⟩) :=
        measurable_const.div (Real.measurable_exp.comp (measurable_const.add (measurable_const.mul
          (measurable_pi_apply (⟨.hostModTimeG h 0, Or.inr (Or.inr rfl)⟩ : {c // c ∈ T_pg})))))
      have hgp_v : Measurable fun v : (c : {c // c ∈ T_pg}) → c.1.Val =>
          stationaryPath 1 1 (v ⟨.hostModGP h 0, Or.inr (Or.inl rfl)⟩)
            (u_t / Real.exp (Real.log 120 + (3 / 5 : ℝ) * v ⟨.hostModTimeG h 0, Or.inr (Or.inr rfl)⟩)) :=
        (measurable_stationaryPath_uncurry 1 1).comp (hv1.prodMk hv2)
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((hsig_m.comp (measurable_const.mul
          (measurable_pi_apply (⟨.hostRegimeParam h 1 m, Or.inl rfl⟩ : {c // c ∈ T_pg})))).mul
          (htanh_m.comp hgp_v)))
    have hind_pg : IndepFun (fun θ => ENNReal.ofReal (pre θ)) (fun θ => ENNReal.ofReal (gpf θ))
        hyperMeasure :=
      indepFun_hyper_of_disjoint (S := S_pg) (T := T_pg)
        (by rw [Set.disjoint_iff]; rintro c ⟨hc1, hc2⟩
            simp only [S_pg, T_pg, Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
            rcases hc1 with rfl | rfl <;> rcases hc2 with h' | h' | h' <;> cases h')
        (fun _ => rfl) (fun _ => rfl) hmf_pg hmg_pg
    have hsplit : ∀ θ, ENNReal.ofReal (L_u θ m u_t) = ENNReal.ofReal (pre θ) * ENNReal.ofReal (gpf θ) :=
      fun θ => ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    simp_rw [hsplit]
    rw [lintegral_mul_of_indepFun_sh hpre_m.aemeasurable hgpf_m.aemeasurable hind_pg]
    have hpre_int : ∫⁻ θ, ENNReal.ofReal (pre θ) ∂hyperMeasure
        = ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-7 + (27 / 10 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) :=
      hyper_exp2_lintegral (c1 := .xiHostOs h) (c2 := .hostRegimeParam h 0 m)
        (fun y => y) (fun y => y) measurable_id measurable_id
        (hasLaw_hyperCoord_fp (.xiHostOs h)) (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m))
        (by simp) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hgpf_int : ∫⁻ θ, ENNReal.ofReal (gpf θ) ∂hyperMeasure
        ≤ ENNReal.ofReal ((Real.cosh (1 / 2) + Real.cosh 1) / 2) :=
      hostGP_exp_tanh_lintegral_le h m u_t
    rw [hpre_int]
    refine (mul_le_mul_of_nonneg_left hgpf_int zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold fpPBiasHostLoadInc; ring
  have hinc_raw := switchedCox_unified_weighted_inc_le Ph Pd
    (sw := sw) (lamSw := lamSw) (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun u₁ u₂ v => by dsimp only [sw]; rw [hcoord_nPh (by simp [Ph, isHostPauseHyperCoord]) u₁ u₂ v])
    (fun u₁ u₂ v => by
      dsimp only [lamSw]; unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hcoord_nPh (by simp [Ph, isHostPauseHyperCoord]) u₁ u₂ v])
    (rate₁ := rate₁) (rate₂ := rate₂) (mean₁ := mean₁) (mean₂ := mean₂)
    (M₁ := fun θ m => PathSample.hostPauseWeight (extractHyper θ) h m * (1 / 4)
      / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
    (M₂ := fun θ m => (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * (1 / 4)
      / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
    (fun θ m => (continuous_const.mul (hcont_bl θ m)).div_const _)
    (fun θ m => (continuous_const.mul (hcont_bl θ m)).div_const _)
    (fun θ m u => div_nonneg (mul_nonneg (sigmoid_pos _).le (mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le))
      (hden_pos θ m).le)
    (fun θ m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (sigmoid_lt_one _).le)
      (mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le)) (hden_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hostBlockLoad_lt_quarter _ h m u 0).le (sigmoid_pos _).le) (hden_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hostBlockLoad_lt_quarter _ h m u 0).le (sub_nonneg.mpr (sigmoid_lt_one _).le))
      (hden_pos θ m).le)
    (fun θ m => (PathSample.logNorm_pos _ _ _).le) (fun θ m => (PathSample.logNorm_pos _ _ _).le)
    (cell₁ := fun ω m => ω (.hostPauseCells h 0 m)) (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
    (fun v_d m => hostPaused_cells_law_sh h 0 m v_d)
    (fun v_d m => hostPaused_cells_law_sh h 1 m v_d)
    hWo_m hWo_ind (fun _ => (Real.exp_pos _).le)
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))))
    (L_u := L_u) (E_load := fpPBiasHostLoadInc) (W := W_inc)
    (by unfold fpPBiasHostLoadInc; have := Real.cosh_pos (1 / 2); have := Real.cosh_pos 1; positivity)
    hLu_le
    (fun m u_t u v₁ v₂ => by
      dsimp only [L_u]; unfold PathSample.hostGP PathSample.logNorm extractHyper extractHyperCoord; dsimp only
      rw [hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h 0 m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h 1 m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostModGP h 0) from ⟨rfl, rfl⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostModTimeG h 0) from ⟨rfl, rfl⟩) u v₁ v₂])
    hLu_m hLu_int hle2 hwid_i hlo_ind hhi_ind
    (by have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
          (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
          fun p => (hostPaused_eq_switchedCox_sh h p).symm
        simp_rw [hX_sc]; exact hX_lo_m)
    (by have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
          (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
          fun p => (hostPaused_eq_switchedCox_sh h p).symm
        simp_rw [hX_sc]; exact hX_hi_m)
  have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
      (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
      (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
    fun p => (hostPaused_eq_switchedCox_sh h p).symm
  simp_rw [hX_sc] at hinc_raw
  have hpull2B : ∀ p, W_out p * ENNReal.ofReal (W_in p.1) * ENNReal.ofReal (2 * B * (X p (τ_hi p) - X p (τ_lo p)))
      = ENNReal.ofReal (2 * B)
        * (W_out p * ENNReal.ofReal (W_in p.1 * (X p (τ_hi p) - X p (τ_lo p)))) := fun p => by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * B),
      ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
  change ∫⁻ p : UnifiedSpace H R, W_out p * ENNReal.ofReal (W_in p.1)
      * ENNReal.ofReal (2 * B * (X p (τ_hi p) - X p (τ_lo p))) ∂unifiedMeasure ≤ _
  simp_rw [hpull2B]
  rw [lintegral_const_mul' (ENNReal.ofReal (2 * B)) _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left hinc_raw zero_le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * B)]
  congr 2; ring

private theorem pbias_step1_le (dep : Deployment H R) (x : Option (Fin R))
    {τ_lo τ_hi_reg : UnifiedSpace H R → Time}
    (hlo_m : Measurable τ_lo) (hhr_m : Measurable τ_hi_reg)
    {blFac : UnifiedSpace H R → ℝ}
    (hblFac_nn : ∀ p, 0 ≤ blFac p) (hblFac_m : Measurable blFac)
    (hlo_noG6 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 6 m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noG6 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 6 m, θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hbl_noG6 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 6 m, θ₁ c = θ₂ c) →
      blFac (θ₁, ω) = blFac (θ₂, ω))
    (hlo_noG7 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 7 m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noG7 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 7 m, θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hbl_noG7 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 7 m, θ₁ c = θ₂ c) →
      blFac (θ₁, ω) = blFac (θ₂, ω)) :
    let h := PathSample.devHost dep x
    let mLo : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
    let mHi : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_hi_reg p)
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))
          * (∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
              Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))
                * Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2) * blFac p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal fpPBiasTanhSq
        * ∫⁻ p : UnifiedSpace H R,
            (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
              * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
              * ENNReal.ofReal (blFac p) ∂unifiedMeasure := by
  intro h mLo mHi
  have hmLo_m : Measurable mLo := fp_measurable_hostRegime h hlo_m
  have hmHi_m : Measurable mHi := fp_measurable_hostRegime h hhr_m
  have htsum_eq : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))
          * (∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
              Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))
                * Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2) * blFac p)
        = ∑' k : ℕ,
            ((if k < (mHi p - mLo p).toNat + 1 then
                ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)) * blFac p)
              else 0)
              * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))))
            * ENNReal.ofReal (Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2) := fun p => by
    have hreord : (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))
          * (∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
              Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))
                * Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2) * blFac p
        = ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)) * blFac p)
          * ∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
              Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))
                * Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2 := by ring
    rw [hreord, ENNReal.ofReal_mul (mul_nonneg (by positivity) (hblFac_nn p)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      Finset.mul_sum, tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left (Finset.mem_range.mp hk), ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
    · intro k hk
      rw [ite_eq_right (by simpa [Finset.mem_range] using hk), zero_mul, zero_mul]
  have hxi_m : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
  have hcnt_m : Measurable fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi_m.sub hmLo_m)).add measurable_const
  have hW_m : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      if k < (mHi p - mLo p).toNat + 1 then
        ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)) * blFac p)
      else 0 := fun k =>
    Measurable.ite (measurableSet_lt measurable_const hcnt_m)
      (ENNReal.measurable_ofReal.comp
        (((Real.measurable_exp.comp (measurable_const.mul hxi_m)).const_mul _).mul hblFac_m))
      measurable_const
  have hG6_m : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))) := fun k => by
    let f : ℤ → HyperSpace H R → ℝ≥0∞ := fun m θ =>
      ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * θ (.devRegimeParam x 6 m)))
    exact @measurable_regime_apply (UnifiedSpace H R) _ (HyperSpace H R) ℝ≥0∞ _ _ f
      (fun m => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_pi_apply (HyperCoord.devRegimeParam x 6 m : HyperCoord H R)))))
      (fun p => mLo p + (k : ℤ)) Prod.fst (hmLo_m.add measurable_const) measurable_fst
  have htanh_m : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hG7_m : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2) := fun k => by
    let f : ℤ → HyperSpace H R → ℝ≥0∞ := fun m θ =>
      ENNReal.ofReal (Real.tanh (θ (.devRegimeParam x 7 m)) ^ 2)
    exact @measurable_regime_apply (UnifiedSpace H R) _ (HyperSpace H R) ℝ≥0∞ _ _ f
      (fun m => ENNReal.measurable_ofReal.comp ((htanh_m.comp
        (measurable_pi_apply (HyperCoord.devRegimeParam x 7 m : HyperCoord H R))).pow_const 2))
      (fun p => mLo p + (k : ℤ)) Prod.fst (hmLo_m.add measurable_const) measurable_fst
  simp_rw [htsum_eq]
  have hm_k : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ((if k < (mHi p - mLo p).toNat + 1 then
          ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)) * blFac p)
        else 0)
        * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))))
      * ENNReal.ofReal (Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2) := fun k =>
    ((hW_m k).mul (hG6_m k)).mul (hG7_m k)
  rw [lintegral_tsum fun k => (hm_k k).aemeasurable]
  have hper_k : ∀ k : ℕ,
      ∫⁻ p : UnifiedSpace H R,
          ((if k < (mHi p - mLo p).toNat + 1 then
              ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)) * blFac p)
            else 0)
            * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))))
          * ENNReal.ofReal (Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2) ∂unifiedMeasure
        ≤ ENNReal.ofReal (fpTanhSqBound * Real.exp (8 / 25))
          * ∫⁻ p : UnifiedSpace H R,
              (if k < (mHi p - mLo p).toNat + 1 then
                ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)) * blFac p)
              else 0) ∂unifiedMeasure := fun k => by
    have h7 := lintegral_unified_regime_apply_le (c := fun m => .devRegimeParam x 7 m)
      (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (W := fun p : UnifiedSpace H R => (if k < (mHi p - mLo p).toNat + 1 then
          ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)) * blFac p)
        else 0) * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))))
      (M := fun p : UnifiedSpace H R => mLo p + (k : ℤ))
      ((hW_m k).mul (hG6_m k)) (hmLo_m.add measurable_const)
      (fun m θ₁ θ₂ ω hne' => by
        have hlo := hlo_noG7 m θ₁ θ₂ ω hne'
        have hhr := hhr_noG7 m θ₁ θ₂ ω hne'
        have hbl := hbl_noG7 m θ₁ θ₂ ω hne'
        have hm1 : mLo (θ₁, ω) = mLo (θ₂, ω) := by
          unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hlo]
        have hm2 : mHi (θ₁, ω) = mHi (θ₂, ω) := by
          unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hhr]
        exact Prod.ext (by
          dsimp only
          rw [hm1, hm2, hbl, hne' (.xiHostOs h) (by simp), hne' (.devRegimeParam x 6 _) (by simp)])
          (by dsimp only; rw [hm1]))
      (f := fun z => ENNReal.ofReal (Real.tanh z ^ 2))
      (ENNReal.measurable_ofReal.comp (htanh_m.pow_const 2)) lintegral_tanh_sq_gaussian_le
    have h6 := lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 6 m)
      (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (M := fun p : UnifiedSpace H R => mLo p + (k : ℤ))
      (hW_m k) (hmLo_m.add measurable_const)
      (fun m θ₁ θ₂ ω hne' => by
        have hlo := hlo_noG6 m θ₁ θ₂ ω hne'
        have hhr := hhr_noG6 m θ₁ θ₂ ω hne'
        have hbl := hbl_noG6 m θ₁ θ₂ ω hne'
        have hm1 : mLo (θ₁, ω) = mLo (θ₂, ω) := by
          unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hlo]
        have hm2 : mHi (θ₁, ω) = mHi (θ₂, ω) := by
          unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hhr]
        exact Prod.ext (by dsimp only; rw [hm1, hm2, hbl, hne' (.xiHostOs h) (by simp)])
          (by dsimp only; rw [hm1])) (4 / 5)
    refine h7.trans (le_of_eq ?_)
    rw [h6, show (4 / 5 : ℝ) ^ 2 / 2 = 8 / 25 by norm_num,
      ← mul_assoc, mul_right_comm, ← ENNReal.ofReal_mul fpTanhSqBound_pos.le]
  refine (tsum_le_tsum hper_k).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun k => (hW_m k).aemeasurable]
  have hsum_nat : ∀ p : UnifiedSpace H R,
      (∑' k : ℕ, if k < (mHi p - mLo p).toNat + 1 then
          ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)) * blFac p)
        else 0)
      = ENNReal.ofReal ((1 / 200 : ℝ) ^ 2)
        * ((((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
          * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (blFac p)) := fun p => by
    rw [tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1))
      (fun k hk => ite_eq_right (by simpa [Finset.mem_range] using hk))]
    rw [Finset.sum_congr rfl (fun k hk => ite_eq_left (Finset.mem_range.mp hk)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  simp_rw [hsum_nat]
  rw [lintegral_const_mul' (ENNReal.ofReal ((1 / 200 : ℝ) ^ 2)) _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul (by have := fpTanhSqBound_pos; positivity)]
  refine le_of_eq (congrArg (· * _) (congrArg ENNReal.ofReal ?_))
  unfold fpPBiasTanhSq; ring

/-- **Sharpened full-prior `L²` bound on `devPBiasBlWinSq` (`unified_devPBiasBlWinSq_le`):**
holds for ANY random window `τ_lo ≤ τ_hi_reg ≤ τ_hi` (`τ_hi_reg - τ_lo ≤ W_reg`,
`τ_hi - τ_lo ≤ W_inc`) independent of `(isHostPauseHyperCoord h, isHostPauseDynCoord h, swHostCells h,
devRegimeParam x 6 _, devRegimeParam x 7 _)`, with ZERO deterministic `B^2 * fpDevPBiasSq` blowup! -/
theorem unified_devPBiasBlWinSq_le (dep : Deployment H R) (x : Option (Fin R))
    {B W_reg W_inc : ℝ} (hB : 0 ≤ B) (hWr : 0 ≤ W_reg) (hWi : 0 ≤ W_inc)
    {τ_lo τ_hi_reg τ_hi : UnifiedSpace H R → Time}
    (hlo_m : Measurable τ_lo) (hhr_m : Measurable τ_hi_reg) (hhi_m : Measurable τ_hi)
    (hle1 : ∀ p, τ_lo p ≤ τ_hi_reg p) (hle2 : ∀ p, τ_lo p ≤ τ_hi p)
    (hwid_r : ∀ p, τ_hi_reg p - τ_lo p ≤ W_reg) (hwid_i : ∀ p, τ_hi p - τ_lo p ≤ W_inc)
    [DecidablePred (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))]
    [DecidablePred (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))]
    (hlo_noSw : ∀ θ₁ θ₂ ω, (∀ c ≠ .swHostCells (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noSw : ∀ θ₁ θ₂ ω, (∀ c ≠ .swHostCells (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hlo_noG6 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 6 m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noG6 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 6 m, θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hhi_noG6 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 6 m, θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noG7 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 7 m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noG7 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 7 m, θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hhi_noG7 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 7 m, θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hhr_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi_reg ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_hi_reg ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hhi_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_hi ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d))) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpPBiasBacklogSq B W_reg W_inc) := by
  let h := PathSample.devHost dep x
  let Ph := isHostPauseHyperCoord (R := R) h
  let Pd := isHostPauseDynCoord (R := R) h
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  let mLo : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_hi_reg p)
  have hmLo_m : Measurable mLo := fp_measurable_hostRegime h hlo_m
  have hmHi_m : Measurable mHi := fp_measurable_hostRegime h hhr_m
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  have hX_lo_m : Measurable fun p => X p (τ_lo p) := measurable_hostPaused_at h hlo_m
  have hX_hi_m : Measurable fun p => X p (τ_hi p) := measurable_hostPaused_at h hhi_m
  have hbl_m : Measurable fun p => backlog (X p) (τ_lo p) := measurable_backlog_hostPaused h hlo_m
  have hxi_m : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
  have hcnt_m : Measurable fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi_m.sub hmLo_m)).add measurable_const
  let blFac : UnifiedSpace H R → ℝ := fun p =>
    min B (backlog (X p) (τ_lo p)) ^ 2 + 2 * B * (X p (τ_hi p) - X p (τ_lo p))
  have hblFac_nn : ∀ p, 0 ≤ blFac p := fun p =>
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hB)
      (sub_nonneg.mpr (hostPaused_monotone_sh h p (hle2 p))))
  have hblFac_m : Measurable blFac :=
    ((measurable_const.min hbl_m).pow_const 2).add (measurable_const.mul (hX_hi_m.sub hX_lo_m))
  have hhp_noDev : ∀ (j : Fin 8) (m : ℤ) θ₁ θ₂ ω,
      (∀ c ≠ .devRegimeParam x j m, θ₁ c = θ₂ c) → X (θ₁, ω) = X (θ₂, ω) := fun j m θ₁ θ₂ ω hne' =>
    hostPaused_eq_of_hyper_eq_sh (h := h) (ω := ω)
      (hne' (.swHostCells h) (by simp)) (hne' (.swHostRateG h) (by simp))
      (hne' (.xiHostOs h) (by simp)) (hne' (.xiHostNet h) (by simp))
      (hne' .xiGlobalNet (by simp))
      (hne' (.hostModGP h 0) (by simp)) (hne' (.hostModTimeG h 0) (by simp))
      (hne' (.hostModGP h 1) (by simp)) (hne' (.hostModTimeG h 1) (by simp))
      (fun idx k => hne' (.hostRegimeParam h idx k) (by simp))
  have hstep1 : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal fpPBiasTanhSq
        * ∫⁻ p : UnifiedSpace H R,
            (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
              * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
              * ENNReal.ofReal (blFac p) ∂unifiedMeasure :=
    pbias_step1_le dep x hlo_m hhr_m hblFac_nn hblFac_m hlo_noG6 hhr_noG6
      (fun m θ₁ θ₂ ω hne' => by
        change min B (backlog (X (θ₁, ω)) (τ_lo (θ₁, ω))) ^ 2
            + 2 * B * (X (θ₁, ω) (τ_hi (θ₁, ω)) - X (θ₁, ω) (τ_lo (θ₁, ω)))
          = min B (backlog (X (θ₂, ω)) (τ_lo (θ₂, ω))) ^ 2
            + 2 * B * (X (θ₂, ω) (τ_hi (θ₂, ω)) - X (θ₂, ω) (τ_lo (θ₂, ω)))
        rw [hhp_noDev 6 m θ₁ θ₂ ω hne', hlo_noG6 m θ₁ θ₂ ω hne', hhi_noG6 m θ₁ θ₂ ω hne'])
      hlo_noG7 hhr_noG7
      (fun m θ₁ θ₂ ω hne' => by
        change min B (backlog (X (θ₁, ω)) (τ_lo (θ₁, ω))) ^ 2
            + 2 * B * (X (θ₁, ω) (τ_hi (θ₁, ω)) - X (θ₁, ω) (τ_lo (θ₁, ω)))
          = min B (backlog (X (θ₂, ω)) (τ_lo (θ₂, ω))) ^ 2
            + 2 * B * (X (θ₂, ω) (τ_hi (θ₂, ω)) - X (θ₂, ω) (τ_lo (θ₂, ω)))
        rw [hhp_noDev 7 m θ₁ θ₂ ω hne', hlo_noG7 m θ₁ θ₂ ω hne', hhi_noG7 m θ₁ θ₂ ω hne'])
  let W_out : UnifiedSpace H R → ℝ≥0∞ := fun p => (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
  have hWo_m : Measurable W_out := (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp hcnt_m
  have hWo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = W_out (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d => by
    have hsw : eh.symm (u_h₁, v_h) (.swHostCells h) = eh.symm (u_h₂, v_h) (.swHostCells h) := by
      have hnp : ¬ Ph (.swHostCells h) := by simp [Ph, isHostPauseHyperCoord]
      change dite (Ph (.swHostCells h)) _ _ = dite (Ph (.swHostCells h)) _ _
      rw [dite_eq_right hnp, dite_eq_right hnp]
    have hsr : eh.symm (u_h₁, v_h) (.swHostRateG h) = eh.symm (u_h₂, v_h) (.swHostRateG h) := by
      have hnp : ¬ Ph (.swHostRateG h) := by simp [Ph, isHostPauseHyperCoord]
      change dite (Ph (.swHostRateG h)) _ _ = dite (Ph (.swHostRateG h)) _ _
      rw [dite_eq_right hnp, dite_eq_right hnp]
    have hlo_e : τ_lo (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_lo (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := hlo_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d
    have hhr_e : τ_hi_reg (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_hi_reg (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := hhr_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d
    have hm1 : mLo (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = mLo (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := by
      unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hsw, hsr, hlo_e]
    have hm2 : mHi (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = mHi (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := by
      unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hsw, hsr, hhr_e]
    dsimp only [W_out]; rw [hm1, hm2]
  have hWo_int : ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 + fpHostSwRateMean * W_reg) := by
    have hrew : ∀ p, W_out p = ENNReal.ofReal 1 + ENNReal.ofReal ((mHi p - mLo p : ℤ) : ℝ) := fun p => by
      have hle_m : mLo p ≤ mHi p := by
        unfold mLo mHi PathSample.hostRegime regimeIdx
        exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left (hle1 p)
          (PathSample.logNorm_pos _ _ _).le))
      dsimp only [W_out]
      rw [Nat.cast_add, Nat.cast_one, add_comm, ENNReal.ofReal_one, ← ENNReal.ofReal_natCast]
      congr 2; exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hle_m))
    simp_rw [hrew]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hreg_bd := unified_hostRegime_sub_lintegral_le h hlo_m hhr_m hWr hle1 hwid_r hlo_noSw hhr_noSw
    refine (add_le_add le_rfl hreg_bd).trans_eq ?_
    rw [← ENNReal.ofReal_add zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hWr)]
  have hTermA : ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (min B (backlog (X p) (τ_lo p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (B ^ 2 * fpPBiasHostLoad + (172 / 9 : ℝ) * B * fpPBiasHostCvar)
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure :=
    pbias_termA_le h hB hlo_m hWo_m hWo_ind hlo_ind
  have hTermB : ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (2 * B * (X p (τ_hi p) - X p (τ_lo p))) ∂unifiedMeasure
      ≤ ENNReal.ofReal (2 * B * W_inc * fpPBiasHostLoadInc)
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure :=
    pbias_termB_le h hB hlo_m hhi_m hle2 hwid_i hWo_m hWo_ind hlo_ind hhi_ind
  have hsplit_bl : ∀ p, W_out p * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))) * ENNReal.ofReal (blFac p)
      = W_out p * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))) * ENNReal.ofReal (min B (backlog (X p) (τ_lo p)) ^ 2)
        + W_out p * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))) * ENNReal.ofReal (2 * B * (X p (τ_hi p) - X p (τ_lo p))) := fun p => by
    dsimp only [blFac]
    rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hB)
      (sub_nonneg.mpr (hostPaused_monotone_sh h p (hle2 p)))), mul_add]
  refine hstep1.trans ?_
  change ENNReal.ofReal fpPBiasTanhSq
      * ∫⁻ p, W_out p * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))) * ENNReal.ofReal (blFac p) ∂unifiedMeasure ≤ _
  simp_rw [hsplit_bl]
  have hm_tA : Measurable fun p : UnifiedSpace H R =>
      W_out p * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
        * ENNReal.ofReal (min B (backlog (X p) (τ_lo p)) ^ 2) :=
    (hWo_m.mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul hxi_m)))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_const.min hbl_m).pow_const 2))
  rw [lintegral_add_left hm_tA]
  have hsum_ab := add_le_add hTermA hTermB
  rw [← add_mul, ← ENNReal.ofReal_add (by unfold fpPBiasHostLoad fpPBiasHostCvar; positivity)
    (by unfold fpPBiasHostLoadInc; have := Real.cosh_pos (1 / 2); have := Real.cosh_pos 1; positivity)] at hsum_ab
  refine (mul_le_mul_of_nonneg_left (hsum_ab.trans (mul_le_mul_of_nonneg_left hWo_int zero_le)) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by unfold fpPBiasHostLoad fpPBiasHostCvar fpPBiasHostLoadInc; have := Real.cosh_pos (1 / 2); have := Real.cosh_pos 1; positivity),
    ← ENNReal.ofReal_mul (by unfold fpPBiasTanhSq; have := fpTanhSqBound_pos; positivity)]
  congr 1; unfold fpPBiasBacklogSq; ring

end SharpPBiasBacklogWindowL2

/-! ## Section 2: Sharpened Window `devBiasStep` `L²` Bound (`W_0`-Lookback) -/

section SharpDevBiasStepWindowL2

/-- Exact full-prior variance-rate cap `C_var` for `devBiasEp` (`≈ 3.15e-5 s`). -/
def fpDevBiasCvarSharp : ℝ :=
  (1 / 4 : ℝ) * 2
    * Real.exp (-11 + (3 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (1 / 2 : ℝ) ^ 2 / 2)

theorem fpDevBiasCvarSharp_pos : 0 < fpDevBiasCvarSharp := by
  unfold fpDevBiasCvarSharp; positivity

/-- Optimal `W_0`-lookback full-prior activity probability for `devBiasEp` over a window of
width `W` (`≈ 1.18e-4` at `W = 0.9 s`), eliminating `capBadBias`/`outBadBias` jumps completely. -/
def fpDevBiasWinProb (W : ℝ) : ℝ :=
  fpDevBiasLoad + 2 * Real.sqrt ((86 / 9 : ℝ) * fpDevBiasCvarSharp * fpDevBiasRate)
    + fpDevBiasRate * W

theorem fpDevBiasWinProb_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpDevBiasWinProb W := by
  unfold fpDevBiasWinProb
  have h1 := fpDevBiasLoad_nonneg
  have h2 := fpDevBiasRate_nonneg
  have h3 := Real.sqrt_nonneg ((86 / 9 : ℝ) * fpDevBiasCvarSharp * fpDevBiasRate)
  positivity

/-- Hyperparameter coordinates belonging to the `devBiasEp` Cox process (excluding amplitude
`devBiasParam x 2 _` and host regime switching `.swHostCells`/`.swHostRateG`). -/
def isDevBiasHyperCoord (h : H) (x : Option (Fin R)) : HyperCoord H R → Prop
  | .xiHostOs h' => h' = h
  | .devBiasParam x' k _ => x' = x ∧ (k = 0 ∨ k = 1)
  | _ => False

/-- Dynamic coordinates belonging to the `devBiasEp` Cox process. -/
def isDevBiasDynCoord (x : Option (Fin R)) : DynCoord H R → Prop
  | .devBiasCells x' _ _ => x' = x
  | _ => False

/-- Window-uniform squared envelope for `devBiasStep dep x t ^ 2` over `t ∈ [τ_lo p, τ_hi p]`. -/
def devBiasStepWinSq (dep : Deployment H R) (x : Option (Fin R))
    (τ_lo τ_hi : UnifiedSpace H R → Time) (p : UnifiedSpace H R) : ℝ :=
  let h := PathSample.devHost dep x
  let mLo := PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi := PathSample.hostRegime (extractHyper p.1) h (τ_hi p)
  let X := PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
  if 0 < backlog X (τ_lo p) ∨ X (τ_lo p) < X (τ_hi p) then
    (1 / 20 : ℝ) ^ 2 * ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
      Real.exp (p.1 (.devBiasParam x 2 (mLo + (k : ℤ))))
  else 0

theorem devBiasStepWinSq_nonneg (dep : Deployment H R) (x : Option (Fin R))
    (τ_lo τ_hi : UnifiedSpace H R → Time) (p : UnifiedSpace H R) :
    0 ≤ devBiasStepWinSq dep x τ_lo τ_hi p := by
  unfold devBiasStepWinSq; dsimp only
  split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact le_rfl

/-- Deterministic pointwise domination of `|devBiasStep dep x t|` by
`Real.sqrt (devBiasStepWinSq dep x τ_lo τ_hi p)` for every `t ∈ [τ_lo p, τ_hi p]`. -/
theorem abs_devBiasStep_le_sqrt_winSq (dep : Deployment H R) (x : Option (Fin R))
    {τ_lo τ_hi : UnifiedSpace H R → Time} (p : UnifiedSpace H R)
    {t : Time} (ht1 : τ_lo p ≤ t) (ht2 : t ≤ τ_hi p) :
    |PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep x t|
      ≤ Real.sqrt (devBiasStepWinSq dep x τ_lo τ_hi p) := by
  unfold PathSample.devBiasStep
  set h := PathSample.devHost dep x
  set X := PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
  set m := PathSample.hostRegime (extractHyper p.1) h t
  set mLo := PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  set mHi := PathSample.hostRegime (extractHyper p.1) h (τ_hi p)
  by_cases hpos : 0 < backlog X t
  · rw [ite_eq_left hpos]
    have hact : 0 < backlog X (τ_lo p) ∨ X (τ_lo p) < X (τ_hi p) := by
      by_contra hno
      push Not at hno
      have hXt : Tame X := switchedCox_tame _ _ _ _ _ _ _ _
      have hXm : Monotone X := switchedCox_monotone _ _ _ _ _ _ _ _
      have hbl := backlog_step_le hXt hXm ht1
      have hle_max : max 0 (backlog X (τ_lo p) - (t - τ_lo p)) ≤ 0 := max_le le_rfl (by linarith)
      have hX_le : X t ≤ X (τ_hi p) := hXm ht2
      linarith
    have hmLo : mLo ≤ m := by
      unfold mLo m PathSample.hostRegime regimeIdx
      exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left ht1
        (PathSample.logNorm_pos _ _ _).le))
    have hmHi : m ≤ mHi := by
      unfold m mHi PathSample.hostRegime regimeIdx
      exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left ht2
        (PathSample.logNorm_pos _ _ _).le))
    rw [← Real.sqrt_sq (abs_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]
    unfold devBiasStepWinSq
    dsimp only
    rw [ite_eq_left hact]
    have hsgn : (if 0 ≤ (extractHyper p.1) (.devBiasParam x 3 m) then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    have hamp : (PathSample.logNorm (Real.log (1 / 20)) (1 / 2)
          ((extractHyper p.1) (.devBiasParam x 2 m))) ^ 2
        = (1 / 20 : ℝ) ^ 2 * Real.exp (p.1 (.devBiasParam x 2 m)) := by
      unfold PathSample.logNorm extractHyper extractHyperCoord; dsimp only [id]
      rw [← Real.exp_natCast_mul]; push_cast
      rw [mul_add, Real.exp_add, show (2 : ℝ) * Real.log (1 / 20) = Real.log ((1 / 20 : ℝ) ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by norm_num)]
      congr 2; ring
    rw [mul_pow, hsgn, one_mul, hamp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmem : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by
      rw [Finset.mem_range]; omega
    have hle := Finset.single_le_sum (f := fun k : ℕ =>
      Real.exp (p.1 (.devBiasParam x 2 (mLo + (k : ℤ)))))
      (fun _ _ => (Real.exp_pos _).le) hmem
    have hidx : mLo + ((m - mLo).toNat : ℤ) = m := by omega
    rwa [hidx] at hle
  · rw [ite_eq_right hpos, abs_zero]
    exact Real.sqrt_nonneg _

/-- Measurability of `devBiasEp dep x (τ p)` at a random measurable time `τ`. -/
theorem measurable_devBiasEp_random (dep : Deployment H R) (x : Option (Fin R))
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (τ p) := by
  let h := PathSample.devHost dep x
  have hrc : ∀ (p : UnifiedSpace H R) (t : Time),
      ContinuousWithinAt (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x)
        (Set.Ici t) t := fun p t => by
    let sw := pausedPath (p.1 (.swHostCells h))
    let lamSw := PathSample.hostSwRate (extractHyper p.1) h
    let rate : ℤ → Time → ℝ := fun m _ =>
      PathSample.devBiasLoad (extractHyper p.1) dep x m / (2 * PathSample.devBiasMean (extractHyper p.1) x m)
    let mean : ℤ → ℝ := PathSample.devBiasMean (extractHyper p.1) x
    let path₁ : ℤ → Time → ℝ := fun m => pausedPath (p.2 (.devBiasCells x 0 m))
    let path₂ : ℤ → Time → ℝ := fun m => pausedPath (p.2 (.devBiasCells x 1 m))
    rw [devBiasEp_eq_switchedCox_sh dep x p]
    let rawp := switchedCoxRaw sw lamSw rate rate mean mean path₁ path₂
    by_cases htm : Tame rawp ∧ Monotone rawp
    · rw [switchedCox_eq_raw (sw := sw) (lamSw := lamSw) (rate₁ := rate) (rate₂ := rate)
        (mean₁ := mean) (mean₂ := mean) (path₁ := path₁) (path₂ := path₂) htm.1 htm.2]
      exact switchedCoxRaw_rightContinuous_sh (sw := sw) (lamSw := lamSw) (rate₁ := rate) (rate₂ := rate)
        (mean₁ := mean) (mean₂ := mean) (M₁ := fun m => rate m 0) (M₂ := fun m => rate m 0)
        (path₁ := path₁) (path₂ := path₂)
        (pausedPath_zero _) (pausedPath_monotone _) (pausedPath_rightContinuous _)
        (PathSample.logNorm_pos _ _ _).le (fun _ => continuous_const) (fun _ => continuous_const)
        (fun m _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
          (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
        (fun m _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
          (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
        (fun _ _ => le_rfl) (fun _ _ => le_rfl)
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _) t
    · have h0 : switchedCox sw lamSw rate rate mean mean path₁ path₂ = fun _ => 0 := by
        unfold switchedCox; exact ite_eq_right htm
      rw [h0]; exact continuousWithinAt_const
  let f : UnifiedSpace H R → ℝ → ℝ := fun p =>
    PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
  exact @measurable_of_rightContinuous_at (UnifiedSpace H R) _ f (measurable_devBiasEp_at dep x) hrc τ hτ_m

/-- **Sharpened full-prior `L²` bound on `devBiasStepWinSq`** via `W_0`-lookback (`≈ (0.72 ms)²`
capture, `≈ (0.70 ms)²` playback, eliminating `capBadBias`/`outBadBias` jumps to `O(1 s)`). -/
theorem unified_devBiasStepWinSq_le [DecidableEq H] (dep : Deployment H R) (x : Option (Fin R))
    {τ_lo τ_hi : UnifiedSpace H R → Time}
    (hlo_m : Measurable τ_lo) (hhi_m : Measurable τ_hi)
    {W : ℝ} (hW : 0 ≤ W) (hle : ∀ p, τ_lo p ≤ τ_hi p) (hwid : ∀ p, τ_hi p - τ_lo p ≤ W)
    (hlo_noSw : ∀ θ₁ θ₂ ω, (∀ c, c ≠ .swHostCells (PathSample.devHost dep x) →
        c ≠ .swHostRateG (PathSample.devHost dep x) → θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noSw : ∀ θ₁ θ₂ ω, (∀ c, c ≠ .swHostCells (PathSample.devHost dep x) →
        c ≠ .swHostRateG (PathSample.devHost dep x) → θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devBiasParam x 2 m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devBiasParam x 2 m, θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noBH : ∀ θ₁ θ₂ ω, (∀ c, ¬ isDevBiasHyperCoord (PathSample.devHost dep x) x c → θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noBH : ∀ θ₁ θ₂ ω, (∀ c, ¬ isDevBiasHyperCoord (PathSample.devHost dep x) x c → θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noBD : ∀ θ ω₁ ω₂, (∀ d, ¬ isDevBiasDynCoord x d → ω₁ d = ω₂ d) →
      τ_lo (θ, ω₁) = τ_lo (θ, ω₂))
    (hhi_noBD : ∀ θ ω₁ ω₂, (∀ d, ¬ isDevBiasDynCoord x d → ω₁ d = ω₂ d) →
      τ_hi (θ, ω₁) = τ_hi (θ, ω₂)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (devBiasStepWinSq dep x τ_lo τ_hi p) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasAmpSq * fpDevBiasWinProb W * (1 + fpHostSwRateMean * W)) := by
  set h := PathSample.devHost dep x
  let mLo : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_hi p)
  let X : UnifiedSpace H R → Time → ℝ := fun p => PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
  have hmLo_m : Measurable mLo := fp_measurable_hostRegime h hlo_m
  have hmHi_m : Measurable mHi := fp_measurable_hostRegime h hhi_m
  have hbl_lo_m : Measurable fun p => backlog (X p) (τ_lo p) := measurable_backlog_devBiasEp dep x hlo_m
  have hX_lo_m : Measurable fun p => X p (τ_lo p) := measurable_devBiasEp_random dep x hlo_m
  have hX_hi_m : Measurable fun p => X p (τ_hi p) := measurable_devBiasEp_random dep x hhi_m
  let Ev : Set (UnifiedSpace H R) := {p | 0 < backlog (X p) (τ_lo p) ∨ X p (τ_lo p) < X p (τ_hi p)}
  have hEv_m : MeasurableSet Ev := by
    change MeasurableSet ({p | 0 < backlog (X p) (τ_lo p)} ∪ {p | X p (τ_lo p) < X p (τ_hi p)})
    exact (measurableSet_lt measurable_const hbl_lo_m).union (measurableSet_lt hX_lo_m hX_hi_m)
  let W_out : UnifiedSpace H R → ℝ≥0∞ := fun p => (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
  have hcnt_m : Measurable fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi_m.sub hmLo_m)).add measurable_const
  have hWo_m : Measurable W_out :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp hcnt_m
  have hWo_int : ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 + fpHostSwRateMean * W) := by
    have hnat : ∀ p, W_out p = ENNReal.ofReal ((mHi p - mLo p).toNat + 1 : ℝ) := fun p => by
      dsimp only [W_out]
      rw [Nat.cast_add, Nat.cast_one, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    simp_rw [hnat]
    have hpt : ∀ p, ENNReal.ofReal ((mHi p - mLo p).toNat + 1 : ℝ)
        = ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal ((mHi p - mLo p : ℤ) : ℝ) := fun p => by
      have hmle : mLo p ≤ mHi p := by
        unfold mLo mHi PathSample.hostRegime regimeIdx
        exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left (hle p)
          (PathSample.logNorm_pos _ _ _).le))
      have hcast : ((mHi p - mLo p).toNat : ℝ) = ((mHi p - mLo p : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hmle)
      rw [hcast, add_comm, ENNReal.ofReal_add zero_le_one (by exact_mod_cast sub_nonneg.mpr hmle)]
    simp_rw [hpt]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hW)]
    exact add_le_add le_rfl (unified_hostRegime_sub_lintegral_le h hlo_m hhi_m hW hle hwid
      (fun θ₁ θ₂ ω hc => hlo_noSw θ₁ θ₂ ω fun c h1 _ => hc c h1)
      (fun θ₁ θ₂ ω hc => hhi_noSw θ₁ θ₂ ω fun c h1 _ => hc c h1))
  -- Step 1: integrate out amplitude `devBiasParam x 2 _` via `lintegral_unified_regimeExp_eq`
  have hstep1 : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (devBiasStepWinSq dep x τ_lo τ_hi p) ∂unifiedMeasure
      = ENNReal.ofReal fpDevBiasAmpSq
        * ∫⁻ p : UnifiedSpace H R, W_out p * Ev.indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure := by
    have htsum : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal (devBiasStepWinSq dep x τ_lo τ_hi p)
          = ∑' k : ℕ,
              (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal ((1 / 20 : ℝ) ^ 2) else 0)
                * ENNReal.ofReal (Real.exp (p.1 (.devBiasParam x 2 (mLo p + (k : ℤ))))) := fun p => by
      unfold devBiasStepWinSq
      dsimp only
      by_cases hp : 0 < backlog (X p) (τ_lo p) ∨ X p (τ_lo p) < X p (τ_hi p)
      · have hpEv : p ∈ Ev := hp
        rw [ite_eq_left hp, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, Finset.mul_sum]
        rw [tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1)) fun k hk => by
          rw [Finset.mem_range] at hk
          rw [ite_eq_right (fun h' => hk h'.2), zero_mul]]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ite_eq_left ⟨hpEv, hk⟩]
      · have hpEv : p ∉ Ev := hp
        rw [ite_eq_right hp, ENNReal.ofReal_zero]
        symm; refine tsum_eq_zero_iff.mpr fun k => by
          rw [ite_eq_right (fun h' => hpEv h'.1), zero_mul]
    simp_rw [htsum]
    have hms_k : ∀ k : ℕ, MeasurableSet {p : UnifiedSpace H R | p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1} :=
      fun k => hEv_m.inter (measurableSet_lt measurable_const hcnt_m)
    have hm_t : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
        (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal ((1 / 20 : ℝ) ^ 2) else 0)
          * ENNReal.ofReal (Real.exp (p.1 (.devBiasParam x 2 (mLo p + (k : ℤ))))) := fun k => by
      have hm_g2 : Measurable fun p : UnifiedSpace H R => p.1 (.devBiasParam x 2 (mLo p + (k : ℤ))) := by
        have hcur : Measurable fun q : ℤ × HyperSpace H R => q.2 (.devBiasParam x 2 q.1) :=
          measurable_from_prod_countable_right fun m =>
            measurable_pi_apply (HyperCoord.devBiasParam x 2 m : HyperCoord H R)
        exact hcur.comp ((hmLo_m.add measurable_const).prodMk measurable_fst)
      exact (Measurable.ite (hms_k k) measurable_const measurable_const).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hm_g2))
    rw [lintegral_tsum fun k => (hm_t k).aemeasurable]
    have hper : ∀ k : ℕ,
        ∫⁻ p : UnifiedSpace H R,
            (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal ((1 / 20 : ℝ) ^ 2) else 0)
              * ENNReal.ofReal (Real.exp (p.1 (.devBiasParam x 2 (mLo p + (k : ℤ))))) ∂unifiedMeasure
          = ENNReal.ofReal fpDevBiasAmpSq
            * ∫⁻ p : UnifiedSpace H R,
                (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then (1 : ℝ≥0∞) else 0) ∂unifiedMeasure := fun k => by
      have h1 : ∀ (p : UnifiedSpace H R), ENNReal.ofReal (Real.exp (p.1 (.devBiasParam x 2 (mLo p + (k : ℤ)))))
          = ENNReal.ofReal (Real.exp (1 * p.1 (.devBiasParam x 2 (mLo p + (k : ℤ))))) :=
        fun p => by rw [one_mul]
      simp_rw [h1]
      rw [lintegral_unified_regimeExp_eq (c := fun m => .devBiasParam x 2 m)
        (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
        (A := fun p => if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal ((1 / 20 : ℝ) ^ 2) else 0)
        (M := fun p => mLo p + (k : ℤ))
        (Measurable.ite (hms_k k) measurable_const measurable_const)
        (hmLo_m.add measurable_const)
        (fun m θ₁ θ₂ ω hne => by
          have hlo_e := hlo_noG2 m θ₁ θ₂ ω hne
          have hhi_e := hhi_noG2 m θ₁ θ₂ ω hne
          have hmLo_e : mLo (θ₁, ω) = mLo (θ₂, ω) := by
            unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
            dsimp only; rw [hne (.swHostCells h) (by simp), hne (.swHostRateG h) (by simp), hlo_e]
          have hmHi_e : mHi (θ₁, ω) = mHi (θ₂, ω) := by
            unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
            dsimp only; rw [hne (.swHostCells h) (by simp), hne (.swHostRateG h) (by simp), hhi_e]
          have hX_e : X (θ₁, ω) = X (θ₂, ω) := by
            have hld_eq : PathSample.devBiasLoad (extractHyper θ₁) dep x
                = PathSample.devBiasLoad (extractHyper θ₂) dep x := by
              funext m'
              unfold PathSample.devBiasLoad PathSample.xiOs extractHyper extractHyperCoord; dsimp only [id]
              rw [hne (.xiHostOs h) (by simp), hne (.devBiasParam x 0 m') (by simp)]
            have hmn_eq : PathSample.devBiasMean (extractHyper θ₁) x
                = PathSample.devBiasMean (extractHyper θ₂) x := by
              funext m'
              unfold PathSample.devBiasMean extractHyper extractHyperCoord; dsimp only [id]
              rw [hne (.devBiasParam x 1 m') (by simp)]
            have hsr_eq : PathSample.hostSwRate (extractHyper θ₁) h
                = PathSample.hostSwRate (extractHyper θ₂) h := by
              unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only [id]
              rw [hne (.swHostRateG h) (by simp)]
            have hsc_eq : θ₁ (.swHostCells h) = θ₂ (.swHostCells h) := hne (.swHostCells h) (by simp)
            dsimp only [X]
            rw [devBiasEp_eq_switchedCox_sh dep x (θ₁, ω), devBiasEp_eq_switchedCox_sh dep x (θ₂, ω)]
            change switchedCox (pausedPath (θ₁ (.swHostCells h))) (PathSample.hostSwRate (extractHyper θ₁) h) _ _ _ _ _ _
              = switchedCox (pausedPath (θ₂ (.swHostCells h))) (PathSample.hostSwRate (extractHyper θ₂) h) _ _ _ _ _ _
            rw [hsc_eq, hsr_eq, hld_eq, hmn_eq]
          have hEv_e : ((θ₁, ω) ∈ Ev) ↔ ((θ₂, ω) ∈ Ev) := by
            dsimp only [Ev, Set.mem_ofPred_eq]; rw [hX_e, hlo_e, hhi_e]
          refine Prod.ext ?_ (by rw [hmLo_e])
          by_cases hc : (θ₁, ω) ∈ Ev ∧ k < (mHi (θ₁, ω) - mLo (θ₁, ω)).toNat + 1
          · rw [ite_eq_left hc, ite_eq_left ⟨hEv_e.mp hc.1, by rw [← hmHi_e, ← hmLo_e]; exact hc.2⟩]
          · rw [ite_eq_right hc, ite_eq_right (fun hc' => hc ⟨hEv_e.mpr hc'.1, by rw [hmHi_e, hmLo_e]; exact hc'.2⟩)])
        (1 : ℝ)]
      have hpull : ∀ p, (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal ((1 / 20 : ℝ) ^ 2) else 0)
          = ENNReal.ofReal ((1 / 20 : ℝ) ^ 2)
            * (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then (1 : ℝ≥0∞) else 0) := fun p => by
        split_ifs <;> simp
      simp_rw [hpull]
      rw [lintegral_const_mul _ (Measurable.ite (hms_k k) measurable_const measurable_const),
        mul_comm _ (ENNReal.ofReal (Real.exp ((1 : ℝ) ^ 2 / 2))), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 2; unfold fpDevBiasAmpSq; ring
    simp_rw [hper]
    rw [ENNReal.tsum_mul_left,
      ← lintegral_tsum fun k => (Measurable.ite (hms_k k) measurable_const measurable_const).aemeasurable]
    congr 1; refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ Ev
    · rw [Set.indicator_of_mem hp, mul_one]
      rw [tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1)) fun k hk => by
        rw [Finset.mem_range] at hk; exact ite_eq_right fun h' => hk h'.2]
      have hsum1 : (∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
          if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then (1 : ℝ≥0∞) else 0)
          = ∑ _k ∈ Finset.range ((mHi p - mLo p).toNat + 1), (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun k hk => ite_eq_left ⟨hp, Finset.mem_range.mp hk⟩
      rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem hp, mul_zero]
      exact tsum_eq_zero_iff.mpr fun k => ite_eq_right fun h' => hp h'.1
  -- Step 2: `W_0`-lookback split
  set W_0 : ℝ := Real.sqrt ((86 / 9 : ℝ) * fpDevBiasCvarSharp / fpDevBiasRate)
  have hW0_pos : 0 < W_0 := by
    dsimp only [W_0]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) fpDevBiasCvarSharp_pos)
      (by unfold fpDevBiasRate; positivity))
  let τ_s : UnifiedSpace H R → Time := fun p => τ_lo p - W_0
  have hs_m : Measurable τ_s := hlo_m.sub measurable_const
  have hbl_s_m : Measurable fun p => backlog (X p) (τ_s p) := measurable_backlog_devBiasEp dep x hs_m
  have hX_s_m : Measurable fun p => X p (τ_s p) := measurable_devBiasEp_random dep x hs_m
  let EvA : Set (UnifiedSpace H R) := {p | W_0 < backlog (X p) (τ_s p)}
  let EvB : Set (UnifiedSpace H R) := {p | X p (τ_s p) < X p (τ_hi p)}
  have hEvA_m : MeasurableSet EvA := measurableSet_lt measurable_const hbl_s_m
  have hEvB_m : MeasurableSet EvB := measurableSet_lt hX_s_m hX_hi_m
  have hEv_sub : ∀ p, Ev.indicator (fun _ => (1 : ℝ≥0∞)) p
      ≤ EvA.indicator (fun _ => (1 : ℝ≥0∞)) p + EvB.indicator (fun _ => (1 : ℝ≥0∞)) p := fun p => by
    by_cases hp : p ∈ Ev
    · rw [Set.indicator_of_mem hp]
      have hor : p ∈ EvA ∨ p ∈ EvB := by
        by_contra hno; push Not at hno
        have hA : backlog (X p) (τ_s p) ≤ W_0 := not_lt.mp hno.1
        have hB : X p (τ_hi p) ≤ X p (τ_s p) := not_lt.mp hno.2
        have hXt : Tame (X p) := switchedCox_tame _ _ _ _ _ _ _ _
        have hXm : Monotone (X p) := switchedCox_monotone _ _ _ _ _ _ _ _
        have hs_lo : τ_s p ≤ τ_lo p := by dsimp only [τ_s]; linarith
        have hbl := backlog_step_le hXt hXm hs_lo
        have hX_lo : X p (τ_lo p) ≤ X p (τ_hi p) := hXm (hle p)
        have hX_s : X p (τ_s p) ≤ X p (τ_lo p) := hXm hs_lo
        have hmax0 : max 0 (backlog (X p) (τ_s p) - (τ_lo p - τ_s p)) ≤ 0 :=
          max_le le_rfl (by dsimp only [τ_s]; linarith)
        dsimp only [Ev, Set.mem_ofPred_eq] at hp
        rcases hp with h1 | h2 <;> linarith
      rcases hor with hA | hB
      · rw [Set.indicator_of_mem hA]; exact le_self_add
      · rw [Set.indicator_of_mem hB]; exact le_add_self
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  -- Step 3: apply `switchedCox_unified_weighted_backlog_gt_le` and `switchedCox_unified_weighted_jump_le`
  let Ph : HyperCoord H R → Prop := isDevBiasHyperCoord h x
  let Pd : DynCoord H R → Prop := isDevBiasDynCoord x
  classical
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  have hcoord_Ph : ∀ {c : HyperCoord H R} (_hc : Ph c) (u : (i : {i // Ph i}) → i.1.Val)
      (v₁ v₂ : (i : {i // ¬ Ph i}) → i.1.Val), eh.symm (u, v₁) c = eh.symm (u, v₂) c := by
    intro c hc u v₁ v₂; unfold eh splitPiEquiv
    simp [MeasurableEquiv.coe_mk, dite_eq_left hc]
  have hcoord_nPh : ∀ {c : HyperCoord H R} (_hc : ¬ Ph c) (u₁ u₂ : (i : {i // Ph i}) → i.1.Val)
      (v : (i : {i // ¬ Ph i}) → i.1.Val), eh.symm (u₁, v) c = eh.symm (u₂, v) c := by
    intro c hc u₁ u₂ v; unfold eh splitPiEquiv
    simp [MeasurableEquiv.coe_mk, dite_eq_right hc]
  have hcoord_nPd : ∀ {d : DynCoord H R} (_hd : ¬ Pd d) (u₁ u₂ : (i : {i // Pd i}) → i.1.Val)
      (v : (i : {i // ¬ Pd i}) → i.1.Val), ed.symm (u₁, v) d = ed.symm (u₂, v) d := by
    intro d hd u₁ u₂ v; unfold ed splitPiEquiv
    simp [MeasurableEquiv.coe_mk, dite_eq_right hd]
  have hlo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_lo (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d =>
    (hlo_noBH _ _ _ fun c hc => hcoord_nPh hc u_h₁ u_h₂ v_h).trans
      (hlo_noBD _ _ _ fun d hd => hcoord_nPd hd u_d₁ u_d₂ v_d)
  have hhi_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_hi (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d =>
    (hhi_noBH _ _ _ fun c hc => hcoord_nPh hc u_h₁ u_h₂ v_h).trans
      (hhi_noBD _ _ _ fun d hd => hcoord_nPd hd u_d₁ u_d₂ v_d)
  have hs_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_s (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_s (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d => by
    dsimp only [τ_s]; rw [hlo_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d]
  have hWo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = W_out (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d => by
    dsimp only [W_out, mHi, mLo]
    unfold PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
    rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u_h₁ u_h₂ v_h,
      hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u_h₁ u_h₂ v_h,
      hlo_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d, hhi_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d]
  let sw : HyperSpace H R → Time → ℝ := fun θ => pausedPath (θ (.swHostCells h))
  let lamSw : HyperSpace H R → ℝ := fun θ => PathSample.hostSwRate (extractHyper θ) h
  let mean : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.devBiasMean (extractHyper θ) x m
  let rate : HyperSpace H R → ℤ → Time → ℝ := fun θ m _ =>
    PathSample.devBiasLoad (extractHyper θ) dep x m / (2 * mean θ m)
  have hcoord_Pd : ∀ (ph : Fin 2) (m : ℤ) u_d v_d,
      ed.symm (u_d, v_d) (.devBiasCells x ph m) = u_d ⟨.devBiasCells x ph m, rfl⟩ := by
    intro ph m u_d v_d; unfold ed splitPiEquiv
    simp [MeasurableEquiv.coe_mk, dite_eq_left (show Pd (.devBiasCells x ph m) from rfl)]
  have hcell_ind : ∀ v_d,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
      iIndepFun (fun (k : Fin 2 × ℤ) u_d =>
        if k.1 = 0 then ed.symm (u_d, v_d) (.devBiasCells x 0 k.2)
        else ed.symm (u_d, v_d) (.devBiasCells x 1 k.2)) μ_d := fun v_d => by
    let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
    have hind_pi : iIndepFun (fun (c : {c : DynCoord H R // Pd c})
        (u_d : (i : {i : DynCoord H R // Pd i}) → i.1.Val) => u_d c) μ_d :=
      iIndepFun_infinitePi fun c => measurable_id
    let g : Fin 2 × ℤ → {c : DynCoord H R // Pd c} := fun k => ⟨.devBiasCells x k.1 k.2, rfl⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨p1, m1⟩ ⟨p2, m2⟩ hEq
      have hval := congrArg Subtype.val hEq
      injection hval with _ hp hm; exact Prod.ext hp hm
    have heq : (fun (k : Fin 2 × ℤ) u_d =>
          if k.1 = 0 then ed.symm (u_d, v_d) (.devBiasCells x 0 k.2)
          else ed.symm (u_d, v_d) (.devBiasCells x 1 k.2)) = fun k u_d => u_d (g k) := by
      funext ⟨ph, m⟩ u_d; fin_cases ph
      · change (if (0 : Fin 2) = 0 then _ else _) = _; rw [ite_eq_left rfl, hcoord_Pd]; rfl
      · change (if (1 : Fin 2) = 0 then _ else _) = _
        rw [ite_eq_right (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)), hcoord_Pd]; rfl
    change iIndepFun (fun (k : Fin 2 × ℤ) u_d => _) μ_d; rw [heq]; exact hind_pi.precomp hg_inj
  have hcell_law : ∀ (idx : Fin 2) v_d m,
      HasLaw (fun u_d => (ed.symm (u_d, v_d)) (.devBiasCells x idx m))
        (cellsLaw 1 unitExp) (Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1) :=
    fun idx v_d m => by
      let c₀ : {c : DynCoord H R // Pd c} := ⟨.devBiasCells x idx m, rfl⟩
      have heq : (fun u_d => ed.symm (u_d, v_d) (.devBiasCells x idx m)) = fun u_d => u_d c₀ :=
        funext fun u_d => hcoord_Pd idx m u_d v_d
      change HasLaw _ (cellsLaw 1 unitExp) _; rw [heq]
      exact ⟨(measurable_pi_apply c₀).aemeasurable, Measure.infinitePi_map_eval _ c₀⟩
  -- Term A: `W_0 < backlog (X p) (τ_s p)`
  have hTermA : ∫⁻ p : UnifiedSpace H R, W_out p * EvA.indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasLoad + (86 / 9 : ℝ) * fpDevBiasCvarSharp / W_0)
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
    let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
      (1 / 4 : ℝ) * Real.exp (-11 + (3 / 2 : ℝ) * θ (.xiHostOs h) + (2 / 5 : ℝ) * θ (.devBiasParam x 0 m))
    let V_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
      2 * ((1 / 4 : ℝ) * 2 * Real.exp (-11 + (3 / 2 : ℝ) * θ (.xiHostOs h)
        + (2 / 5 : ℝ) * θ (.devBiasParam x 0 m) + (1 / 2 : ℝ) * θ (.devBiasParam x 1 m)))
    have hL_le : ∀ θ m u, (1 : ℝ) * (mean θ m * rate θ m u + mean θ m * rate θ m u) ≤ L_cap θ m := by
      intro θ m u
      have hm_pos : 0 < mean θ m := PathSample.logNorm_pos _ _ _
      have heq : (1 : ℝ) * (mean θ m * rate θ m u + mean θ m * rate θ m u)
          = PathSample.devBiasLoad (extractHyper θ) dep x m := by
        dsimp only [rate]; field_simp [hm_pos.ne']; ring
      rw [heq]; unfold PathSample.devBiasLoad PathSample.xiOs extractHyper extractHyperCoord
      dsimp only [L_cap]; exact mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by norm_num)
    have hV_le : ∀ θ m u, (1 : ℝ) * (2 * (mean θ m ^ 2 * rate θ m u + mean θ m ^ 2 * rate θ m u))
        ≤ V_cap θ m := by
      intro θ m u
      have hm_pos : 0 < mean θ m := PathSample.logNorm_pos _ _ _
      have heq : (1 : ℝ) * (2 * (mean θ m ^ 2 * rate θ m u + mean θ m ^ 2 * rate θ m u))
          = 2 * (PathSample.devBiasLoad (extractHyper θ) dep x m * mean θ m) := by
        dsimp only [rate]; field_simp [hm_pos.ne']; ring
      rw [heq]; dsimp only [V_cap]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h1 : PathSample.devBiasLoad (extractHyper θ) dep x m ≤ L_cap θ m := by
        unfold PathSample.devBiasLoad PathSample.xiOs extractHyper extractHyperCoord
        dsimp only [L_cap]; exact mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by norm_num)
      have h2 : mean θ m = 2 * Real.exp ((1 / 2 : ℝ) * θ (.devBiasParam x 1 m)) := by
        unfold mean PathSample.devBiasMean PathSample.logNorm extractHyper extractHyperCoord
        dsimp only [id]; rw [Real.exp_add, Real.exp_log (by norm_num)]
      refine (mul_le_mul_of_nonneg_right h1 hm_pos.le).trans_eq ?_
      rw [h2]; dsimp only [L_cap]
      rw [show (1 / 4 : ℝ) * Real.exp (-11 + (3 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devBiasParam x 0 m))
          * (2 * Real.exp ((1 / 2) * θ (.devBiasParam x 1 m)))
        = (1 / 4 : ℝ) * 2 * (Real.exp (-11 + (3 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devBiasParam x 0 m))
          * Real.exp ((1 / 2) * θ (.devBiasParam x 1 m))) by ring, ← Real.exp_add]
    have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal fpDevBiasLoad := fun m =>
      le_of_eq (hyper_exp2_lintegral (c1 := .xiHostOs h) (c2 := .devBiasParam x 0 m)
        (fun y => y) (fun y => y) measurable_id measurable_id
        (hasLaw_hyperCoord_fp (.xiHostOs h)) (hasLaw_hyperCoord_fp (.devBiasParam x 0 m))
        (by simp) (by norm_num : (0 : ℝ) ≤ 1 / 4))
    have hV_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure
        ≤ ENNReal.ofReal (2 * fpDevBiasCvarSharp) := fun m => by
      have hrew : ∀ θ, V_cap θ m = (2 * ((1 / 4 : ℝ) * 2)) * Real.exp (-11 + (3 / 2 : ℝ) * θ (.xiHostOs h)
          + (2 / 5 : ℝ) * θ (.devBiasParam x 0 m) + (1 / 2 : ℝ) * θ (.devBiasParam x 1 m)) :=
        fun θ => by dsimp only [V_cap]; ring
      simp_rw [hrew]
      rw [hyper_exp3_lintegral (c1 := .xiHostOs h) (c2 := .devBiasParam x 0 m)
        (c3 := .devBiasParam x 1 m) (fun y => y) (fun y => y) (fun y => y) measurable_id measurable_id measurable_id
        (hasLaw_hyperCoord_fp (.xiHostOs h)) (hasLaw_hyperCoord_fp (.devBiasParam x 0 m))
        (hasLaw_hyperCoord_fp (.devBiasParam x 1 m)) (by simp) (by simp) (by simp)
        (by norm_num : (0 : ℝ) ≤ 2 * ((1 / 4 : ℝ) * 2))]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      unfold fpDevBiasCvarSharp; ring
    have hraw := switchedCox_unified_weighted_backlog_gt_le Ph Pd
      (sw := sw) (lamSw := lamSw) (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun u₁ u₂ v => by dsimp only [sw]; rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u₁ u₂ v])
      (fun u₁ u₂ v => by
        dsimp only [lamSw]; unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
        rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u₁ u₂ v])
      (rate₁ := rate) (rate₂ := rate) (mean₁ := mean) (mean₂ := mean)
      (M₁ := fun θ m => rate θ m 0) (M₂ := fun θ m => rate θ m 0)
      (fun _ _ => continuous_const) (fun _ _ => continuous_const)
      (fun θ m _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
      (fun θ m _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ _ => (PathSample.logNorm_pos _ _ _).le) (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
      (fun θ m u => by
        have hm_pos : 0 < mean θ m := PathSample.logNorm_pos _ _ _
        have heq : mean θ m * rate θ m u + mean θ m * rate θ m u
            = PathSample.devBiasLoad (extractHyper θ) dep x m := by
          dsimp only [rate]; field_simp [hm_pos.ne']; ring
        rw [heq]; unfold PathSample.devBiasLoad; dsimp only
        exact mul_le_of_le_one_right (by norm_num) (sigmoid_lt_one _).le)
      (cell₁ := fun ω m => ω (.devBiasCells x 0 m)) (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
      hcell_ind (hcell_law 0) (hcell_law 1) hWo_m hWo_ind (fun _ => zero_le_one) measurable_const
      (L_cap := L_cap) (V_cap := V_cap) (E_load := fpDevBiasLoad) (C_var := fpDevBiasCvarSharp)
      (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [V_cap]; positivity)
      fpDevBiasLoad_nonneg fpDevBiasCvarSharp_pos.le hL_le hV_le
      (fun m u v₁ v₂ => by
        dsimp only [L_cap]
        rw [hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
          hcoord_Ph (show Ph (.devBiasParam x 0 m) from ⟨rfl, Or.inl rfl⟩) u v₁ v₂])
      (fun m u v₁ v₂ => by
        dsimp only [V_cap]
        rw [hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
          hcoord_Ph (show Ph (.devBiasParam x 0 m) from ⟨rfl, Or.inl rfl⟩) u v₁ v₂,
          hcoord_Ph (show Ph (.devBiasParam x 1 m) from ⟨rfl, Or.inr rfl⟩) u v₁ v₂])
      (fun m => measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.devBiasParam x 0 m : HyperCoord H R))))))
      (fun m => measurable_const.mul (measurable_const.mul (Real.measurable_exp.comp
        (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.devBiasParam x 0 m : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.devBiasParam x 1 m : HyperCoord H R)))))))
      hL_int hV_int hs_ind hW0_pos hEvA_m
    have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate p.1) (rate p.1)
        (mean p.1) (mean p.1) (fun m => pausedPath (p.2 (.devBiasCells x 0 m)))
        (fun m => pausedPath (p.2 (.devBiasCells x 1 m))) = X p :=
      fun p => (devBiasEp_eq_switchedCox_sh dep x p).symm
    simp_rw [hX_sc] at hraw
    simpa only [ENNReal.ofReal_one, mul_one] using hraw
  -- Term B: `X p (τ_s p) < X p (τ_hi p)` on `[τ_s p, τ_hi p]` of width `≤ W + W_0`
  have hTermB : ∫⁻ p : UnifiedSpace H R, W_out p * EvB.indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasRate * (W + W_0))
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
    let R_u : HyperSpace H R → ℤ → Time → ℝ := fun θ m _ =>
      (1 / 4 : ℝ) * (1 / 2 : ℝ) * Real.exp (-11 + (3 / 2 : ℝ) * θ (.xiHostOs h)
        + (2 / 5 : ℝ) * θ (.devBiasParam x 0 m) - (1 / 2 : ℝ) * θ (.devBiasParam x 1 m))
    have hR_le : ∀ θ m u, (1 : ℝ) * (rate θ m u + rate θ m u) ≤ R_u θ m u := by
      intro θ m u
      have hm_pos : 0 < mean θ m := PathSample.logNorm_pos _ _ _
      have heq : (1 : ℝ) * (rate θ m u + rate θ m u)
          = PathSample.devBiasLoad (extractHyper θ) dep x m * (mean θ m)⁻¹ := by
        dsimp only [rate]; field_simp [hm_pos.ne']; ring
      rw [heq]; dsimp only [R_u]
      have h1 : PathSample.devBiasLoad (extractHyper θ) dep x m
          ≤ (1 / 4 : ℝ) * Real.exp (-11 + (3 / 2 : ℝ) * θ (.xiHostOs h) + (2 / 5 : ℝ) * θ (.devBiasParam x 0 m)) := by
        unfold PathSample.devBiasLoad PathSample.xiOs extractHyper extractHyperCoord
        exact mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by norm_num)
      have h2 : (mean θ m)⁻¹ = (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * θ (.devBiasParam x 1 m)) := by
        unfold mean PathSample.devBiasMean PathSample.logNorm extractHyper extractHyperCoord
        dsimp only [id]; rw [Real.exp_add, Real.exp_log (by norm_num), mul_inv, ← Real.exp_neg, one_div]
        congr 2; ring
      refine (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hm_pos.le)).trans_eq ?_
      rw [h2]
      rw [show (1 / 4 : ℝ) * Real.exp (-11 + (3 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devBiasParam x 0 m))
          * ((1 / 2 : ℝ) * Real.exp (-(1 / 2) * θ (.devBiasParam x 1 m)))
        = (1 / 4 : ℝ) * (1 / 2 : ℝ)
          * (Real.exp (-11 + (3 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devBiasParam x 0 m))
            * Real.exp (-(1 / 2) * θ (.devBiasParam x 1 m))) by ring, ← Real.exp_add]
      congr 2; ring
    have hR_int : ∀ m u_t, ∫⁻ θ, ENNReal.ofReal (R_u θ m u_t) ∂hyperMeasure
        ≤ ENNReal.ofReal fpDevBiasRate := fun m _ => by
      have hrew : ∀ θ, R_u θ m 0 = ((1 / 4 : ℝ) * (1 / 2 : ℝ))
          * Real.exp (-11 + (3 / 2 : ℝ) * θ (.xiHostOs h)
            + (2 / 5 : ℝ) * θ (.devBiasParam x 0 m) + (-(1 / 2) : ℝ) * θ (.devBiasParam x 1 m)) :=
        fun θ => by dsimp only [R_u]; congr 1; congr 1; ring
      have hrew' : ∀ θ u_t, R_u θ m u_t = R_u θ m 0 := fun _ _ => rfl
      simp_rw [hrew', hrew]
      rw [hyper_exp3_lintegral (c1 := .xiHostOs h) (c2 := .devBiasParam x 0 m)
        (c3 := .devBiasParam x 1 m) (fun y => y) (fun y => y) (fun y => y) measurable_id measurable_id measurable_id
        (hasLaw_hyperCoord_fp (.xiHostOs h)) (hasLaw_hyperCoord_fp (.devBiasParam x 0 m))
        (hasLaw_hyperCoord_fp (.devBiasParam x 1 m)) (by simp) (by simp) (by simp)
        (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ))]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      unfold fpDevBiasRate; congr 1; congr 1; ring
    have hraw := switchedCox_unified_weighted_jump_le Ph Pd
      (sw := sw) (lamSw := lamSw) (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun u₁ u₂ v => by dsimp only [sw]; rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u₁ u₂ v])
      (fun u₁ u₂ v => by
        dsimp only [lamSw]; unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
        rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u₁ u₂ v])
      (rate₁ := rate) (rate₂ := rate) (mean₁ := mean) (mean₂ := mean)
      (M₁ := fun θ m => rate θ m 0) (M₂ := fun θ m => rate θ m 0)
      (fun _ _ => continuous_const) (fun _ _ => continuous_const)
      (fun θ m _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
      (fun θ m _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ _ => (PathSample.logNorm_pos _ _ _).le) (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
      (cell₁ := fun ω m => ω (.devBiasCells x 0 m)) (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
      (hcell_law 0) (hcell_law 1) hWo_m hWo_ind (fun _ => zero_le_one) measurable_const
      (R_u := R_u) (E_rate := fpDevBiasRate) (W := W + W_0)
      fpDevBiasRate_nonneg hR_le
      (fun m _ u v₁ v₂ => by
        dsimp only [R_u]
        rw [hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
          hcoord_Ph (show Ph (.devBiasParam x 0 m) from ⟨rfl, Or.inl rfl⟩) u v₁ v₂,
          hcoord_Ph (show Ph (.devBiasParam x 1 m) from ⟨rfl, Or.inr rfl⟩) u v₁ v₂])
      (fun m => measurable_const.mul (Real.measurable_exp.comp
        (((measurable_const.add (measurable_const.mul
            ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst))).add
          (measurable_const.mul
            ((measurable_pi_apply (HyperCoord.devBiasParam x 0 m : HyperCoord H R)).comp measurable_fst))).sub
          (measurable_const.mul
            ((measurable_pi_apply (HyperCoord.devBiasParam x 1 m : HyperCoord H R)).comp measurable_fst)))))
      hR_int
      (fun p => by dsimp only [τ_s]; linarith [hle p])
      (fun p => by dsimp only [τ_s]; linarith [hwid p])
      hs_ind hhi_ind hX_s_m hX_hi_m
    have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate p.1) (rate p.1)
        (mean p.1) (mean p.1) (fun m => pausedPath (p.2 (.devBiasCells x 0 m)))
        (fun m => pausedPath (p.2 (.devBiasCells x 1 m))) = X p :=
      fun p => (devBiasEp_eq_switchedCox_sh dep x p).symm
    simp_rw [hX_sc] at hraw
    simpa only [ENNReal.ofReal_one, mul_one] using hraw
  -- Combine Step 1 + Term A + Term B
  rw [hstep1]
  have hsum : ∫⁻ p : UnifiedSpace H R, W_out p * Ev.indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasWinProb W) * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
    have hpt_le : ∀ p, W_out p * Ev.indicator (fun _ => (1 : ℝ≥0∞)) p
        ≤ W_out p * EvA.indicator (fun _ => (1 : ℝ≥0∞)) p
          + W_out p * EvB.indicator (fun _ => (1 : ℝ≥0∞)) p := fun p => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hEv_sub p) zero_le
    refine (lintegral_mono hpt_le).trans ?_
    have hma : Measurable fun p : UnifiedSpace H R => W_out p * EvA.indicator (fun _ => (1 : ℝ≥0∞)) p :=
      hWo_m.mul (measurable_const.indicator hEvA_m)
    rw [lintegral_add_left hma]
    refine (add_le_add hTermA hTermB).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by have := fpDevBiasLoad_nonneg; have := fpDevBiasCvarSharp_pos; positivity)
      (mul_nonneg fpDevBiasRate_nonneg (by linarith))]
    congr 2
    have hrate_pos : 0 < fpDevBiasRate := by unfold fpDevBiasRate; positivity
    have ha_pos : 0 < (86 / 9 : ℝ) * fpDevBiasCvarSharp := mul_pos (by norm_num) fpDevBiasCvarSharp_pos
    have hid : (86 / 9 : ℝ) * fpDevBiasCvarSharp / W_0 + fpDevBiasRate * W_0
        = 2 * Real.sqrt ((86 / 9 : ℝ) * fpDevBiasCvarSharp * fpDevBiasRate) := by
      set a := (86 / 9 : ℝ) * fpDevBiasCvarSharp
      set b := fpDevBiasRate
      have hW0_eq : W_0 = Real.sqrt a / Real.sqrt b := Real.sqrt_div ha_pos.le b
      rw [hW0_eq, Real.sqrt_mul ha_pos.le]
      have hs1 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hs2 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hrate_pos
      have hsq1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
      have hsq2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hrate_pos.le
      field_simp [hs1.ne', hs2.ne']
      rw [hsq1, hsq2]; ring
    unfold fpDevBiasWinProb; linarith
  refine (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hWo_int zero_le)) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (fpDevBiasWinProb_nonneg hW),
    ← ENNReal.ofReal_mul (by unfold fpDevBiasAmpSq; positivity)]
  congr 1; ring

end SharpDevBiasStepWindowL2

end Unisono.Solutions.Tight
