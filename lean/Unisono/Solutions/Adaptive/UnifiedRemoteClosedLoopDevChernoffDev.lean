/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevChernoff

/-!
# Macro-Frozen Device Disturbance Chernoff Bounds (`UnifiedRemoteClosedLoopDevChernoffDev`)

Provides fixed-`ξ_os ≤ z_os` (under generic macro-hyperparameter freezing `hyperFreeze Ph v`)
exponential Chernoff, Bernoulli, Gaussian, and Cox tail bounds for all audio-device disturbances
in `UnifiedWorld`:
1. **Regime & static parameter tails:** `unified_devRegimeParam_exists_gt_prob_le` (covering
   `devRegimeParam x 0/2/4/6`) and `unified_devQuantStepG_gt_prob_le`.
2. **Callback jitter (`devCbJitter`):** fixed-`ξ_os ≤ z_os` 4th-moment `devCbJitterPow4MeanAt`,
   FIFO spill-in tail `unified_fifoMax_spill_prob_at_xiOs_le`, single-block tail
   `unified_fifoMax_gt_prob_at_xiOs_le`, and cover-sum Chernoff `unified_devCb_chernoff_at_xiOs_le`.
3. **Outlier indicator (`devOutU`):** Bernoulli Chernoff `unified_devOut_set_chernoff_le` on ANY
   `devOutU`-independent bounded random Finset `S p` of size `≤ N` (covering both `Finset.Ico` and
   `devSlowAllPushes`).
4. **Report GP (`devReportGP`):** expected exceedance count `unified_devReportGP_set_lintegral_le`
   and union/Markov tails on ANY `devReportGP`-independent random Finset `S p` of size `≤ N`.
5. **Persistent bias episodes (`devBiasEp`):** fixed-`ξ_os ≤ z_os` coordinate-frozen backlog
   positivity `unified_devBiasEp_backlog_pos_at_xiOs_le`, chunk bound
   `unified_devBiasEp_chunk_at_xiOs_le`, and strided-grid bound
   `unified_devBiasEp_strided_at_xiOs_le` for arbitrary `devBias`-independent measurable grids.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one fifoMax fifoMax_mono le_fifoMax)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Private Measurability & Elementary Helpers -/

section PrivateHelpers

private theorem sigmoid_mono_dev {a b : ℝ} (h : a ≤ b) : sigmoid a ≤ sigmoid b := by
  unfold sigmoid
  have h1 : 0 < 1 + Real.exp (-b) := by positivity
  have h2 : 1 + Real.exp (-b) ≤ 1 + Real.exp (-a) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg h)]
  exact inv_anti₀ h1 h2

private theorem measurable_hyperRegimeEval_dev {Z : ℤ → HyperSpace H R → ℝ}
    (hZ : ∀ m, Measurable (Z m)) {M : UnifiedSpace H R → ℤ} (hM : Measurable M) :
    Measurable fun p : UnifiedSpace H R => Z (M p) p.1 := by
  refine measurable_of_Ioi fun a => ?_
  have heq : (fun p : UnifiedSpace H R => Z (M p) p.1) ⁻¹' Set.Ioi a
      = ⋃ m : ℤ, ({p : UnifiedSpace H R | M p = m}
          ∩ {p : UnifiedSpace H R | a < Z m p.1}) := by
    ext p; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨M p, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun m =>
    (hM (measurableSet_singleton m)).inter
      (measurableSet_lt measurable_const ((hZ m).comp measurable_fst))

private theorem sum_inv_pow4_le_dev {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (n : ℕ) :
    ∑ d ∈ Finset.range n, (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4) ≤ 1 / (3 * s * δ ^ 3) := by
  have hstep : ∀ d : ℕ, 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4
      ≤ (1 / (3 * s)) * (1 / (δ + (d : ℝ) * s) ^ 3 - 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 3) := by
    intro d
    set a := δ + (d : ℝ) * s
    have ha : 0 < a := by dsimp only [a]; positivity
    have has : δ + ((d + 1 : ℕ) : ℝ) * s = a + s := by dsimp only [a]; push_cast; ring
    rw [has]
    have hpos1 : 0 < (a + s) ^ 4 := by positivity
    have hpos2 : 0 < a ^ 3 := by positivity
    rw [div_sub_div _ _ hpos2.ne' (by positivity), one_mul, mul_one,
      div_mul_div_comm, one_mul, div_le_div_iff₀ hpos1 (by positivity)]
    have hL : 1 * (3 * s * (a ^ 3 * (a + s) ^ 3)) = (a + s) ^ 3 * (3 * s * a ^ 3) := by ring
    have hR : ((a + s) ^ 3 - a ^ 3) * (a + s) ^ 4
        = (a + s) ^ 3 * (3 * s * a ^ 3 + 6 * a ^ 2 * s ^ 2 + 4 * a * s ^ 3 + s ^ 4) := by ring
    rw [hL, hR]
    have hge : 3 * s * a ^ 3 ≤ 3 * s * a ^ 3 + 6 * a ^ 2 * s ^ 2 + 4 * a * s ^ 3 + s ^ 4 := by
      have : 0 ≤ 6 * a ^ 2 * s ^ 2 + 4 * a * s ^ 3 + s ^ 4 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left hge (by positivity)
  calc ∑ d ∈ Finset.range n, (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)
      ≤ ∑ d ∈ Finset.range n,
          ((1 / (3 * s)) * (1 / (δ + (d : ℝ) * s) ^ 3
            - 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 3)) :=
        Finset.sum_le_sum fun d _ => hstep d
    _ = (1 / (3 * s)) * ∑ d ∈ Finset.range n,
          (1 / (δ + (d : ℝ) * s) ^ 3 - 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 3) := by
        rw [← Finset.mul_sum]
    _ = (1 / (3 * s)) * (1 / δ ^ 3 - 1 / (δ + (n : ℝ) * s) ^ 3) := by
        congr 1
        have htel := Finset.sum_range_sub' (fun d : ℕ => 1 / (δ + (d : ℝ) * s) ^ 3) n
        simpa using htel
    _ ≤ (1 / (3 * s)) * (1 / δ ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ 1 / (δ + (n : ℝ) * s) ^ 3 := by positivity
        linarith
    _ = 1 / (3 * s * δ ^ 3) := by ring

/-- Pointwise right-limit measurability: if `X p` is right-continuous and `p ↦ X p s` is
measurable for every constant `s`, then `p ↦ X p (τ p)` is measurable for every measurable `τ`. -/
private theorem measurable_rightCont_comp {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Time → ℝ} (hrc : ∀ ω t, ContinuousWithinAt (X ω) (Set.Ici t) t)
    (hXm : ∀ s : Time, Measurable fun ω => X ω s) {τ : Ω → Time} (hτ : Measurable τ) :
    Measurable fun ω => X ω (τ ω) := by
  let approx : ℕ → Ω → ℝ := fun n ω =>
    X ω ((((⌊(2 : ℝ) ^ n * τ ω⌋ + 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n)
  have hap_m : ∀ n, Measurable (approx n) := fun n => by
    let idx : Ω → ℤ := fun ω => ⌊(2 : ℝ) ^ n * τ ω⌋ + 1
    have hidx_m : Measurable idx :=
      (Int.measurable_floor.comp (measurable_const.mul hτ)).add measurable_const
    refine measurable_of_Ioi fun a => ?_
    have heq : approx n ⁻¹' Set.Ioi a
        = ⋃ k : ℤ, ({ω | idx ω = k} ∩ {ω | a < X ω ((k : ℝ) / (2 : ℝ) ^ n)}) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, approx, idx]
      exact ⟨fun h => ⟨⌊(2 : ℝ) ^ n * τ ω⌋ + 1, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      (hidx_m (measurableSet_singleton k)).inter
        (measurableSet_lt measurable_const (hXm _))
  have htend : ∀ ω, Tendsto (fun n => approx n ω) atTop (𝓝 (X ω (τ ω))) := fun ω => by
    have harg : Tendsto (fun n : ℕ => (((⌊(2 : ℝ) ^ n * τ ω⌋ + 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n)
        atTop (𝓝[≥] (τ ω)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (show Tendsto (fun n : ℕ => τ ω + (1 / 2 : ℝ) ^ n) atTop (𝓝 (τ ω)) by
              simpa only [add_zero] using
                tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one
                  (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)))
            (fun n => ?_) (fun n => ?_)
        · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [le_div_iff₀ h2]; push_cast
          linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * τ ω)]
        · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hfl : ((⌊(2 : ℝ) ^ n * τ ω⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * τ ω := Int.floor_le _
          rw [div_le_iff₀ h2]; push_cast
          have hpow : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          nlinarith
      · show τ ω ≤ (((⌊(2 : ℝ) ^ n * τ ω⌋ + 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n
        have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [le_div_iff₀ h2]; push_cast
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * τ ω)]
    exact (hrc ω (τ ω)).tendsto.comp harg
  exact measurable_of_tendsto_metrizable hap_m (tendsto_pi_nhds.mpr htend)

/-- Measurability of `{ω | W < backlog (X ω) (τ ω)}` for any monotone, right-continuous, tame `X`
that is measurable at every constant time `s`, any measurable `τ`, and any `W > 0`. -/
private theorem measurableSet_backlog_gt_random {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Time → ℝ} (hmono : ∀ ω, Monotone (X ω)) (htame : ∀ ω, Tame (X ω))
    (hrc : ∀ ω t, ContinuousWithinAt (X ω) (Set.Ici t) t)
    (hXm : ∀ s : Time, Measurable fun ω => X ω s)
    {τ : Ω → Time} (hτ : Measurable τ) {W : ℝ} (hW : 0 < W) :
    MeasurableSet {ω | W < backlog (X ω) (τ ω)} := by
  have hXτ : Measurable fun ω => X ω (τ ω) := measurable_rightCont_comp hrc hXm hτ
  have heq : {ω | W < backlog (X ω) (τ ω)}
      = ⋃ q : ℚ, {ω | (q : ℝ) ≤ τ ω ∧ W < X ω (τ ω) - X ω (q : ℝ) - (τ ω - (q : ℝ))} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    have hbl := isBacklog_backlog (htame ω) (hmono ω) (τ ω)
    constructor
    · intro hgt
      have hex : ∃ s ≤ τ ω, W < X ω (τ ω) - X ω s - (τ ω - s) := by
        by_contra hall; push Not at hall
        have hle : backlog (X ω) (τ ω) ≤ W := hbl.2 fun y ⟨s, hst, hy⟩ => hy ▸ hall s hst
        linarith
      obtain ⟨s, hst, hsgt⟩ := hex
      have hne : s ≠ τ ω := by
        intro h; subst h; linarith
      have hslt : s < τ ω := lt_of_le_of_ne hst hne
      set ε := (X ω (τ ω) - X ω s - (τ ω - s) - W) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hnh := (Metric.continuousWithinAt_iff.mp (hrc ω s)) ε hε
      obtain ⟨δ, hδ, hδ_ball⟩ := hnh
      set r := min (τ ω) (s + min δ ε / 2)
      have hsr : s < r := lt_min hslt (by linarith [lt_min hδ hε])
      obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hsr
      have hq_le : (q : ℝ) ≤ τ ω := le_trans hqr.le (min_le_left _ _)
      have hq_dist : dist (q : ℝ) s < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : (q : ℝ) < s + min δ ε / 2 := lt_of_lt_of_le hqr (min_le_right _ _)
        linarith [min_le_left δ ε]
      have hXq : |X ω (q : ℝ) - X ω s| < ε := by
        have hb := hδ_ball hsq.le hq_dist
        rwa [Real.dist_eq] at hb
      have hXq_le : X ω (q : ℝ) - X ω s < ε := (abs_lt.mp hXq).2
      have hε_def : ε = (X ω (τ ω) - X ω s - (τ ω - s) - W) / 2 := rfl
      refine ⟨q, hq_le, ?_⟩
      linarith
    · rintro ⟨q, hq_le, hq_gt⟩
      exact lt_of_lt_of_le hq_gt (hbl.1 ⟨(q : ℝ), hq_le, rfl⟩)
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_le measurable_const hτ).inter
      (measurableSet_lt measurable_const ((hXτ.sub (hXm (q : ℝ))).sub (hτ.sub measurable_const)))

/-- Measurability of `{ω | 0 < backlog (X ω) (τ ω)}` for monotone right-continuous tame `X`. -/
private theorem measurableSet_backlog_pos_random {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Time → ℝ} (hmono : ∀ ω, Monotone (X ω)) (htame : ∀ ω, Tame (X ω))
    (hrc : ∀ ω t, ContinuousWithinAt (X ω) (Set.Ici t) t)
    (hXm : ∀ s : Time, Measurable fun ω => X ω s)
    {τ : Ω → Time} (hτ : Measurable τ) :
    MeasurableSet {ω | 0 < backlog (X ω) (τ ω)} := by
  have heq : {ω | 0 < backlog (X ω) (τ ω)}
      = ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) < backlog (X ω) (τ ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hp => exists_nat_one_div_lt hp, fun ⟨_, hn⟩ => lt_trans (by positivity) hn⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_backlog_gt_random hmono htame hrc hXm hτ (by positivity)

/-- Measurability of `{ω | Tame (raw ω)}` for any `raw` measurable at every constant time. -/
private theorem measurableSet_tame {Ω : Type*} [MeasurableSpace Ω]
    {raw : Ω → Time → ℝ} (hrm : ∀ s : Time, Measurable fun ω => raw ω s) :
    MeasurableSet {ω | Tame (raw ω)} := by
  have heq : {ω | Tame (raw ω)}
      = ⋃ B : ℕ, ⋂ n : ℕ, {ω | raw ω 0 - raw ω (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Tame]
  rw [heq]
  exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
    measurableSet_le (((hrm 0).sub (hrm (-(n : ℝ)))).sub measurable_const) measurable_const

end PrivateHelpers

/-! ## Section 1: Device regime-parameter & static quantization tails -/

section DevParamTails

/-- **Single-Gaussian device regime-parameter exceedance over a clockDev-only window `[t₀, t₁]`**
of span `≤ L`:
`P(∃ m ∈ Icc (hostRegime h (t₀ p)) (hostRegime h (t₁ p)), z < devRegimeParam x idx m)`
`≤ ofReal (komatsuTail z * (1 + fpHostSwRateMean * L))`. -/
theorem unified_devRegimeParam_exists_gt_prob_le (dep : Deployment H R) (x : Option (Fin R))
    (idx : Fin 8) {t₀ t₁ : UnifiedSpace H R → Time} {L z : ℝ} (hL : 0 ≤ L)
    (ht_le : ∀ p, t₀ p ≤ t₁ p) (ht_span : ∀ p, t₁ p - t₀ p ≤ L)
    (ht₀_m : Measurable t₀) (ht₁_m : Measurable t₁)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂) :
    let h := PathSample.devHost dep x
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
          (PathSample.hostRegime (extractHyper p.1) h (t₁ p)),
          z < p.1 (.devRegimeParam x idx m)}
      ≤ ENNReal.ofReal (komatsuTail z * (1 + fpHostSwRateMean * L)) := by
  classical
  intro h
  let P : ℤ → HyperSpace H R → Prop := fun m θ => z < θ (.devRegimeParam x idx m)
  have hP_m : ∀ m, MeasurableSet {θ : HyperSpace H R | P m θ} := fun m =>
    measurableSet_lt measurable_const
      (measurable_pi_apply (HyperCoord.devRegimeParam x idx m : HyperCoord H R))
  have hm0 : Measurable fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) h (t₀ p) := fp_measurable_hostRegime h ht₀_m
  have hm1 : Measurable fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) h (t₁ p) := fp_measurable_hostRegime h ht₁_m
  have hms : MeasurableSet {p : UnifiedSpace H R |
      ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
        (PathSample.hostRegime (extractHyper p.1) h (t₁ p)), P m p.1} := by
    have heq : {p : UnifiedSpace H R |
        ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
          (PathSample.hostRegime (extractHyper p.1) h (t₁ p)), P m p.1}
        = ⋃ m : ℤ, {p | PathSample.hostRegime (extractHyper p.1) h (t₀ p) ≤ m
            ∧ m ≤ PathSample.hostRegime (extractHyper p.1) h (t₁ p) ∧ P m p.1} := by
      ext p; simp [Finset.mem_Icc]
    rw [heq]
    exact MeasurableSet.iUnion fun m => (measurableSet_le hm0 measurable_const).inter
      ((measurableSet_le measurable_const hm1).inter ((hP_m m).preimage measurable_fst))
  have hlint := unified_hostRegime_badPred_lintegral_le h P (komatsuTail_nonneg z) hP_m
    (fun m s L' => indepFun_hyper_of_disjoint
      (S := {.swHostCells h, .swHostRateG h}) (T := {.devRegimeParam x idx m})
      (Set.disjoint_left.mpr fun c hc1 hc2 => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
        rcases hc1 with rfl | rfl <;> cases hc2)
      (f' := fun u =>
        (regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) s,
         regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) (s + L')))
      (g' := fun w => Set.indicator {w' | z < w' ⟨.devRegimeParam x idx m, rfl⟩} 1 w)
      (fun _ => rfl)
      (fun θ => by
        by_cases hlt : z < θ (.devRegimeParam x idx m)
        · rw [Set.indicator_of_mem (show θ ∈ {θ' | P m θ'} from hlt), Set.indicator_of_mem hlt]
          rfl
        · rw [Set.indicator_of_notMem (show θ ∉ {θ' | P m θ'} from hlt),
            Set.indicator_of_notMem hlt])
      (Measurable.prodMk
        ((measurable_regimeIdx_uncurry
          (sw := fun u : (c : ({HyperCoord.swHostCells h, HyperCoord.swHostRateG h} :
              Set (HyperCoord H R))) → c.1.Val => pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (lamSw := fun u => PathSample.logNorm (Real.log (1 / 300)) 1
            (u ⟨.swHostRateG h, Or.inr rfl⟩))
          (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
          (fun _ u => pausedPath_rightContinuous _ u)
          (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))).comp
          (measurable_id.prodMk (measurable_const (a := s))))
        ((measurable_regimeIdx_uncurry
          (sw := fun u : (c : ({HyperCoord.swHostCells h, HyperCoord.swHostRateG h} :
              Set (HyperCoord H R))) → c.1.Val => pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (lamSw := fun u => PathSample.logNorm (Real.log (1 / 300)) 1
            (u ⟨.swHostRateG h, Or.inr rfl⟩))
          (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
          (fun _ u => pausedPath_rightContinuous _ u)
          (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))).comp
          (measurable_id.prodMk (measurable_const (a := s + L')))))
      (measurable_const.indicator
        (measurableSet_lt measurable_const (measurable_pi_apply _))))
    (fun m θ₁ θ₂ heq => by
      have h1 := heq (.devRegimeParam x idx m) (by simp [isClockDevHyperCoord])
      simp only [P, h1])
    (fun m => by
      have hlaw := hasLaw_hyperCoord_fp (H := H) (R := R) (.devRegimeParam x idx m)
      have hpre : {θ : HyperSpace H R | z < θ (.devRegimeParam x idx m)}
          = (fun θ : HyperSpace H R => θ (.devRegimeParam x idx m)) ⁻¹' Set.Ioi z := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioi, hlaw.map_eq]
      exact gaussianReal_Ioi_le_komatsuTail z)
    hL ht_le ht_span ht₀_cd
  rw [← lintegral_indicator_one hms]
  refine (lintegral_mono fun p => ?_).trans hlint
  by_cases hp : ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
      (PathSample.hostRegime (extractHyper p.1) h (t₁ p)), P m p.1
  · rw [Set.indicator_of_mem hp, Pi.one_apply]
    obtain ⟨m, hm, hPm⟩ := hp
    have hpos : 1 ≤ ((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
        (PathSample.hostRegime (extractHyper p.1) h (t₁ p))).filter fun m' => P m' p.1).card :=
      Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hPm⟩⟩
    exact_mod_cast hpos
  · rw [Set.indicator_of_notMem hp]; exact zero_le

/-- **Static device quantization step Gaussian tail:**
`P(z < devQuantStepG x) ≤ ofReal (komatsuTail z)`. -/
theorem unified_devQuantStepG_gt_prob_le (x : Option (Fin R)) (z : ℝ) :
    unifiedMeasure {p : UnifiedSpace H R | z < p.1 (.devQuantStepG x)}
      ≤ ENNReal.ofReal (komatsuTail z) := by
  have hpre : {p : UnifiedSpace H R | z < p.1 (.devQuantStepG x)}
      = {θ : HyperSpace H R | z < θ (.devQuantStepG x)} ×ˢ Set.univ := by
    ext p; simp
  unfold unifiedMeasure
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hlaw := hasLaw_hyperCoord_fp (H := H) (R := R) (.devQuantStepG x)
  have hpre' : {θ : HyperSpace H R | z < θ (.devQuantStepG x)}
      = (fun θ : HyperSpace H R => θ (.devQuantStepG x)) ⁻¹' Set.Ioi z := rfl
  rw [hpre', ← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioi, hlaw.map_eq]
  exact gaussianReal_Ioi_le_komatsuTail z

end DevParamTails

/-! ## Section 2: Fixed-`ξ_os ≤ z_os` callback-jitter (`devCbJitter`) bounds -/

section DevCbAtXiOs

/-- Fixed-`ξ_os ≤ z_os` 4th-moment upper bound for `devCbJitter`:
`24 * (1 / 10000)^4 * exp (4 + 2 * z_os + 32 / 25)`. -/
def devCbJitterPow4MeanAt (z_os : ℝ) : ℝ :=
  24 * (1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * z_os + 32 / 25)

theorem devCbJitterPow4MeanAt_pos (z_os : ℝ) : 0 < devCbJitterPow4MeanAt z_os := by
  unfold devCbJitterPow4MeanAt; positivity

/-- Fixed-`ξ_os ≤ z_os` callback-jitter scale cap under `devRegimeParam x 0 m ≤ z_cb`. -/
def devCbScaleAt (z_os z_cb : ℝ) : ℝ :=
  (1 / 10000 : ℝ) * Real.exp (1 + (1 / 2) * z_os + (2 / 5) * z_cb)

theorem devCbScaleAt_pos (z_os z_cb : ℝ) : 0 < devCbScaleAt z_os z_cb := by
  unfold devCbScaleAt; positivity

/-- Fixed-`ξ_os ≤ z_os` sub-window callback-jitter failure bound (spill-in + cover-sum Chernoff). -/
def devCbSubWinFailProbAt (z_os z_cb D δ : ℝ) (s_skip L : ℕ) (t θ : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  devCbJitterPow4MeanAt z_os / (3 * D_eff * (δ + (s_skip : ℝ) * D_eff) ^ 3)
    + Real.exp (((L + s_skip : ℕ) : ℝ) * Real.log (devCoverMgf (devCbScaleAt z_os z_cb) δ D_eff t)
        - t * θ)

theorem devCbSubWinFailProbAt_nonneg (z_os z_cb : ℝ) {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (s_skip L : ℕ) (t θ : ℝ) : 0 ≤ devCbSubWinFailProbAt z_os z_cb D δ s_skip L t θ := by
  unfold devCbSubWinFailProbAt
  have h1 := devCbJitterPow4MeanAt_pos z_os
  have hDeff : 0 < D * Real.exp (-maxClockLogRate) := mul_pos hD (Real.exp_pos _)
  have hden : 0 < 3 * (D * Real.exp (-maxClockLogRate))
      * (δ + (s_skip : ℝ) * (D * Real.exp (-maxClockLogRate))) ^ 3 := by positivity
  exact add_nonneg (div_nonneg h1.le hden.le) (Real.exp_pos _).le

/-- Pointwise upper bound on macro-frozen `devCbJitter` in terms of `z_os` and
`devRegimeParam x 0 (hostRegime h t)`. -/
private theorem devCbJitter_freeze_le {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    (θ : HyperSpace H R) (ω : DynSpace H R) (b : ℕ) (t : Time) :
    PathSample.devCbJitter (extractHyper (hyperFreeze Ph v θ)) (extractDyn ω) dep x b t
      ≤ (1 / 10000 : ℝ) * Real.exp (1 + (1 / 2) * z_os
          + (2 / 5) * θ (.devRegimeParam x 0
              (PathSample.hostRegime (extractHyper θ) (PathSample.devHost dep x) t)))
        * max 0 (ω (.devCbExp x b)) := by
  set h := PathSample.devHost dep x
  set θ' := hyperFreeze Ph v θ
  have hreg : PathSample.hostRegime (extractHyper θ') h t
      = PathSample.hostRegime (extractHyper θ) h t := hyperFreeze_hostRegime_eq hPh v θ h t
  set m := PathSample.hostRegime (extractHyper θ) h t
  have hos : θ' (.xiHostOs h) ≤ z_os := by
    dsimp only [θ']; rw [hyperFreeze_pos hPh_os]; exact hv_os
  have hp0 : θ' (.devRegimeParam x 0 m) = θ (.devRegimeParam x 0 m) :=
    hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
  unfold PathSample.devCbJitter PathSample.logNorm PathSample.xiOs
  change Real.exp (Real.log (1 / 10000) + (1 / 2) * θ' (.xiHostOs h)
      + (2 / 5) * θ' (.devRegimeParam x 0 (PathSample.hostRegime (extractHyper θ') h t)))
    * Real.exp (sigmoid (-1 / 2 + (1 / 2) * θ' (.devRegimeParam x 1
        (PathSample.hostRegime (extractHyper θ') h t)))
      * Real.tanh (PathSample.devGP (extractHyper θ') x 0 t))
    * max 0 (ω (.devCbExp x b)) ≤ _
  rw [hreg, hp0]
  have hst := sigmoid_mul_tanh_le_one
    (-1 / 2 + (1 / 2) * θ' (.devRegimeParam x 1 m))
    (PathSample.devGP (extractHyper θ') x 0 t)
  refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
  rw [← Real.exp_add, show (1 / 10000 : ℝ)
        * Real.exp (1 + (1 / 2) * z_os + (2 / 5) * θ (.devRegimeParam x 0 m))
      = Real.exp (Real.log (1 / 10000)
        + (1 + (1 / 2) * z_os + (2 / 5) * θ (.devRegimeParam x 0 m))) by
    rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Fixed-`ξ_os ≤ z_os` 4th-moment bound for `devCbJitter`** at any measurable random time `τ`
independent of `devRegimeParam x 0 _` and `devCbExp x b`. -/
theorem unified_devCbJitter_pow4_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    (b : ℕ) {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noExp : ∀ θ ω₁ ω₂, (∀ d ≠ .devCbExp x b, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
          dep x b (τ p) ^ 4) ∂unifiedMeasure
      ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os) := by
  set h := PathSample.devHost dep x
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let A : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000 : ℝ) * Real.exp (1 + (1 / 2) * z_os + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
  have hA_nn : ∀ p, 0 ≤ A p := fun p => by dsimp only [A]; positivity
  have hpt : ∀ p, PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
        dep x b (τ p) ^ 4 ≤ A p ^ 4 * (max 0 (p.2 (.devCbExp x b))) ^ 4 := fun p => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (PathSample.devCbJitter_nonneg ..)
      (devCbJitter_freeze_le hPh v dep x hPh_os hv_os p.1 p.2 b (τ p)) 4
  have hA4_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p ^ 4) := by
    have hg := measurable_hyperRegimeEval_dev (Z := fun m θ => θ (.devRegimeParam x 0 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)) hM_m
    exact ENNReal.measurable_ofReal.comp
      ((((hg.const_mul (2 / 5 : ℝ)).const_add (1 + (1 / 2) * z_os)).exp.const_mul
        (1 / 10000 : ℝ)).pow_const 4)
  have hE4_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4) :=
    (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4)).comp
      ((measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd)
  have hindE : IndepFun (fun p => ENNReal.ofReal (A p ^ 4))
      (fun p : UnifiedSpace H R => ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4))
      unifiedMeasure :=
    (indepFun_unified_dynCoord (.devCbExp x b) ⟨0⟩ hA4_m fun θ ω₁ ω₂ hne' => by
      dsimp only [A, M]; rw [hτ_noExp θ ω₁ ω₂ hne']).comp
      measurable_id (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4))
  calc ∫⁻ p, ENNReal.ofReal (PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1))
          (extractDyn p.2) dep x b (τ p) ^ 4) ∂unifiedMeasure
      ≤ ∫⁻ p, ENNReal.ofReal (A p ^ 4) * ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4)
          ∂unifiedMeasure := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg (hA_nn p) 4)]
        exact ENNReal.ofReal_le_ofReal (hpt p)
    _ = (∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂unifiedMeasure) * ENNReal.ofReal 24 := by
        rw [lintegral_mul_of_indepFun hA4_m hE4_m hindE]
        have hlaw := hasLaw_unified_dynCoord (H := H) (R := R) (.devCbExp x b)
        have hmD : Measurable fun p : UnifiedSpace H R => p.2 (.devCbExp x b) :=
          (measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd
        rw [← lintegral_map
          (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4)) hmD, hlaw.map_eq]
        change (∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂unifiedMeasure)
          * (∫⁻ z : ℝ, ENNReal.ofReal ((max 0 z) ^ 4) ∂unitExp) = _
        rw [unitExp_lintegral_pow 4]; norm_num [Nat.factorial]
    _ = (ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * z_os))
          * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) ^ 2 / 2))) * ENNReal.ofReal 24 := by
        congr 1
        have hsep : ∀ p, ENNReal.ofReal (A p ^ 4)
            = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * z_os))
              * ENNReal.ofReal (Real.exp ((8 / 5) * p.1 (.devRegimeParam x 0 (M p)))) := fun p => by
          dsimp only [A]
          rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← Real.exp_natCast_mul, mul_assoc,
            ← Real.exp_add]
          congr 2; congr 1; push_cast; ring
        simp_rw [hsep]
        have hreg := lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 0 m)
          (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
          (A := fun _ => ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * z_os)))
          measurable_const hM_m
          (fun m θ₁ θ₂ ω hne' => Prod.ext rfl (by
            dsimp only [M]; unfold PathSample.hostRegime PathSample.hostSwRate extractHyper
              extractHyperCoord
            dsimp only
            rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp),
              hτ_noG m θ₁ θ₂ ω hne'])) (8 / 5)
        rw [hreg, lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (devCbJitterPow4MeanAt z_os) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold devCbJitterPow4MeanAt
        rw [mul_assoc ((1 / 10000 : ℝ) ^ 4), ← Real.exp_add]; ring_nf

/-- Fixed-`ξ_os ≤ z_os` Markov 4th-moment tail for `devCbJitter`. -/
theorem unified_devCbJitter_pow4_prob_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    (b : ℕ) {τ : UnifiedSpace H R → Time} {thr : ℝ} (hthr : 0 < thr)
    (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noExp : ∀ θ ω₁ ω₂, (∀ d ≠ .devCbExp x b, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂)) :
    unifiedMeasure {p : UnifiedSpace H R |
        thr ≤ PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
          dep x b (τ p) ^ 4}
      ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os / thr) := by
  set h := PathSample.devHost dep x
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let A : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000 : ℝ) * Real.exp (1 + (1 / 2) * z_os + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
  let U : UnifiedSpace H R → ℝ := fun p => A p ^ 4 * (max 0 (p.2 (.devCbExp x b))) ^ 4
  have hpt : ∀ p, PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
        dep x b (τ p) ^ 4 ≤ U p := fun p => by
    dsimp only [U]; rw [← mul_pow]
    exact pow_le_pow_left₀ (PathSample.devCbJitter_nonneg ..)
      (devCbJitter_freeze_le hPh v dep x hPh_os hv_os p.1 p.2 b (τ p)) 4
  have hA4_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p ^ 4) := by
    have hg := measurable_hyperRegimeEval_dev (Z := fun m θ => θ (.devRegimeParam x 0 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)) hM_m
    exact ENNReal.measurable_ofReal.comp
      ((((hg.const_mul (2 / 5 : ℝ)).const_add (1 + (1 / 2) * z_os)).exp.const_mul
        (1 / 10000 : ℝ)).pow_const 4)
  have hE4_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4) :=
    (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4)).comp
      ((measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd)
  have hU_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (U p) := by
    have heq : (fun p : UnifiedSpace H R => ENNReal.ofReal (U p))
        = fun p => ENNReal.ofReal (A p ^ 4) * ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4) :=
      funext fun p => ENNReal.ofReal_mul (pow_nonneg (by dsimp only [A]; positivity) 4)
    rw [heq]; exact hA4_m.mul hE4_m
  have hU_int : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (U p) ∂unifiedMeasure
      ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os) := by
    have hindE : IndepFun (fun p => ENNReal.ofReal (A p ^ 4))
        (fun p : UnifiedSpace H R => ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4))
        unifiedMeasure :=
      (indepFun_unified_dynCoord (.devCbExp x b) ⟨0⟩ hA4_m fun θ ω₁ ω₂ hne' => by
        dsimp only [A, M]; rw [hτ_noExp θ ω₁ ω₂ hne']).comp
        measurable_id (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4))
    have heq : ∀ p, ENNReal.ofReal (U p)
        = ENNReal.ofReal (A p ^ 4) * ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4) :=
      fun p => ENNReal.ofReal_mul (pow_nonneg (by dsimp only [A]; positivity) 4)
    simp_rw [heq]
    rw [lintegral_mul_of_indepFun hA4_m hE4_m hindE]
    have hlaw := hasLaw_unified_dynCoord (H := H) (R := R) (.devCbExp x b)
    have hmD : Measurable fun p : UnifiedSpace H R => p.2 (.devCbExp x b) :=
      (measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd
    rw [← lintegral_map
      (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4)) hmD, hlaw.map_eq]
    change (∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂unifiedMeasure)
      * (∫⁻ z : ℝ, ENNReal.ofReal ((max 0 z) ^ 4) ∂unitExp) ≤ _
    rw [unitExp_lintegral_pow 4]
    have hsep : ∀ p, ENNReal.ofReal (A p ^ 4)
        = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * z_os))
          * ENNReal.ofReal (Real.exp ((8 / 5) * p.1 (.devRegimeParam x 0 (M p)))) := fun p => by
      dsimp only [A]
      rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← Real.exp_natCast_mul, mul_assoc,
        ← Real.exp_add]
      congr 2; congr 1; push_cast; ring
    simp_rw [hsep]
    have hreg := lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 0 m)
      (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (A := fun _ => ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * z_os)))
      measurable_const hM_m
      (fun m θ₁ θ₂ ω hne' => Prod.ext rfl (by
        dsimp only [M]; unfold PathSample.hostRegime PathSample.hostSwRate extractHyper
          extractHyperCoord
        dsimp only
        rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp),
          hτ_noG m θ₁ θ₂ ω hne'])) (8 / 5)
    rw [hreg, lintegral_const, measure_univ, mul_one]
    have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    unfold devCbJitterPow4MeanAt; rw [mul_assoc ((1 / 10000 : ℝ) ^ 4), ← Real.exp_add]; ring_nf
  have hsub : {p : UnifiedSpace H R |
        thr ≤ PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
          dep x b (τ p) ^ 4}
      ⊆ {p : UnifiedSpace H R | ENNReal.ofReal thr ≤ ENNReal.ofReal (U p)} := fun p hp =>
    ENNReal.ofReal_le_ofReal (le_trans hp (hpt p))
  have hmk := mul_meas_ge_le_lintegral₀ (μ := (unifiedMeasure : Measure (UnifiedSpace H R)))
    hU_m.aemeasurable (ENNReal.ofReal thr)
  have hdiv : unifiedMeasure {p | ENNReal.ofReal thr ≤ ENNReal.ofReal (U p)}
      ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os) / ENNReal.ofReal thr := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hthr).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmk.trans hU_int
  rw [ENNReal.ofReal_div_of_pos hthr]
  exact (measure_mono hsub).trans hdiv

/-- **Fixed-`ξ_os ≤ z_os` telescoping FIFO spill-in probability bound.** -/
theorem unified_fifoMax_spill_prob_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    {tBase : UnifiedSpace H R → ℕ → Time} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b)
    (htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b)
    (b₀ : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ b' < b₀, tBase p b₀ + δ
          < tBase p b' + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) dep x b' (tBase p b')}
      ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os
          / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3)) := by
  set s := D * Real.exp (-maxClockLogRate)
  have hs : 0 < s := mul_pos hD (Real.exp_pos _)
  have hcov : {p : UnifiedSpace H R | ∃ b' < b₀, tBase p b₀ + δ
        < tBase p b' + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) dep x b' (tBase p b')}
      ⊆ ⋃ d ∈ Finset.range b₀, {p : UnifiedSpace H R |
          (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4
            ≤ PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                dep x (b₀ - 1 - d) (tBase p (b₀ - 1 - d)) ^ 4} := by
    intro p ⟨b', hb', hgt⟩
    rw [Set.mem_iUnion₂]; refine ⟨b₀ - 1 - b', Finset.mem_range.mpr (by omega), ?_⟩
    have hbe : b₀ - 1 - (b₀ - 1 - b') = b' := by omega
    rw [hbe]
    have hst := htBase_step p (le_of_lt hb')
    have hdiff : ((b₀ : ℝ) - (b' : ℝ)) = ((b₀ - 1 - b' + 1 : ℕ) : ℝ) := by
      have : b' + (b₀ - 1 - b' + 1) = b₀ := by omega
      have hr : (b' : ℝ) + ((b₀ - 1 - b' + 1 : ℕ) : ℝ) = (b₀ : ℝ) := by exact_mod_cast this
      linarith
    have hge : δ + ((b₀ - 1 - b' + 1 : ℕ) : ℝ) * s
        ≤ PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            dep x b' (tBase p b') := by
      rw [hdiff] at hst; dsimp only [s]; nlinarith
    exact pow_le_pow_left₀ (by positivity) hge 4
  have hterm : ∀ d ∈ Finset.range b₀,
      unifiedMeasure {p : UnifiedSpace H R | (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4
          ≤ PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
              dep x (b₀ - 1 - d) (tBase p (b₀ - 1 - d)) ^ 4}
        ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os * (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)) := by
    intro d _
    have hthr : 0 < (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4 := by positivity
    rw [mul_one_div]
    exact unified_devCbJitter_pow4_prob_at_xiOs_le hPh v dep x hPh_os hv_os (b₀ - 1 - d) hthr
      (htBase_m (b₀ - 1 - d)) (htBase_noG (b₀ - 1 - d)) (htBase_noExp (b₀ - 1 - d) (b₀ - 1 - d))
  have h4nn := (devCbJitterPow4MeanAt_pos z_os).le
  calc unifiedMeasure _
      ≤ ∑ d ∈ Finset.range b₀, unifiedMeasure {p | (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4 ≤ _} :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ d ∈ Finset.range b₀,
          ENNReal.ofReal (devCbJitterPow4MeanAt z_os * (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (devCbJitterPow4MeanAt z_os
          * ∑ d ∈ Finset.range b₀, (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => mul_nonneg h4nn (by positivity)),
          ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os / (3 * s * δ ^ 3)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc devCbJitterPow4MeanAt z_os * ∑ d ∈ Finset.range b₀, _
            ≤ devCbJitterPow4MeanAt z_os * (1 / (3 * s * δ ^ 3)) :=
              mul_le_mul_of_nonneg_left (sum_inv_pow4_le_dev hδ hs b₀) h4nn
          _ = devCbJitterPow4MeanAt z_os / (3 * s * δ ^ 3) := by ring

/-- **Fixed-`ξ_os ≤ z_os` single-block FIFO callback-jitter exceedance bound.** -/
theorem unified_fifoMax_gt_prob_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    {tBase : UnifiedSpace H R → ℕ → Time} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b)
    (htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b)
    (b₀ : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R |
        tBase p b₀ + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
          + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
              dep x b' (tBase p b')) b₀}
      ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os
          * (1 / δ ^ 4 + 1 / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3))) := by
  have hcov : {p : UnifiedSpace H R |
        tBase p b₀ + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
          + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
              dep x b' (tBase p b')) b₀}
      ⊆ {p : UnifiedSpace H R | δ ^ 4 ≤ PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) dep x b₀ (tBase p b₀) ^ 4}
        ∪ {p : UnifiedSpace H R | ∃ b' < b₀, tBase p b₀ + δ
            < tBase p b' + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) dep x b' (tBase p b')} := by
    intro p hgt
    have hex : ∃ b' ≤ b₀, tBase p b₀ + δ
        < tBase p b' + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            dep x b' (tBase p b') := by
      by_contra hall; push Not at hall
      have hle : StreamingWorld.fifoMax (fun b' => tBase p b'
            + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                dep x b' (tBase p b')) b₀ ≤ tBase p b₀ + δ :=
        Finset.sup'_le _ _ fun b' hb' => hall b' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'))
      exact not_lt_of_ge hle hgt
    obtain ⟨b', hb', hlt⟩ := hex
    rcases eq_or_lt_of_le hb' with rfl | hlt'
    · left; exact pow_le_pow_left₀ hδ.le (by linarith) 4
    · right; exact ⟨b', hlt', hlt⟩
  have h1 := unified_devCbJitter_pow4_prob_at_xiOs_le hPh v dep x hPh_os hv_os b₀
    (pow_pos hδ 4) (htBase_m b₀) (htBase_noG b₀) (htBase_noExp b₀ b₀)
  have h2 := unified_fifoMax_spill_prob_at_xiOs_le hPh v dep x hPh_os hv_os hD hδ
    htBase_m htBase_step htBase_noG htBase_noExp b₀
  have h4nn := (devCbJitterPow4MeanAt_pos z_os).le
  have hDeff : 0 < D * Real.exp (-maxClockLogRate) := mul_pos hD (Real.exp_pos _)
  calc unifiedMeasure _
      ≤ unifiedMeasure _ + unifiedMeasure _ := (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os / δ ^ 4)
        + ENNReal.ofReal (devCbJitterPow4MeanAt z_os
            / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3)) := add_le_add h1 h2
    _ = ENNReal.ofReal (devCbJitterPow4MeanAt z_os
          * (1 / δ ^ 4 + 1 / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3))) := by
        rw [← ENNReal.ofReal_add (div_nonneg h4nn (by positivity))
          (div_nonneg h4nn (by positivity))]
        congr 1; ring

/-- **Fixed-`ξ_os ≤ z_os` sub-window callback-jitter Chernoff bound (under regime guard).** -/
theorem unified_devCb_subWin_fail_prob_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os z_cb : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    {tBase : UnifiedSpace H R → ℕ → Time} {D δ t θ : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (ht : 0 < t)
    (htc : t * devCbScaleAt z_os z_cb < D * Real.exp (-maxClockLogRate))
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b)
    (htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b)
    {a L s_skip : ℕ} (hs_le : s_skip ≤ a) :
    let h := PathSample.devHost dep x
    unifiedMeasure {p : UnifiedSpace H R |
        (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a - s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a + L - 1))),
          p.1 (.devRegimeParam x 0 m) ≤ z_cb)
        ∧ θ ≤ (((Finset.Ico a (a + L)).filter fun j =>
            tBase p j + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
              + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                  dep x b' (tBase p b')) j).card : ℝ)}
      ≤ ENNReal.ofReal (devCbSubWinFailProbAt z_os z_cb D δ s_skip L t θ) := by
  intro h
  set D_eff := D * Real.exp (-maxClockLogRate)
  set c_cap := devCbScaleAt z_os z_cb
  have hDeff : 0 < D_eff := mul_pos hD (Real.exp_pos _)
  have hcov : {p : UnifiedSpace H R |
        (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a - s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a + L - 1))),
          p.1 (.devRegimeParam x 0 m) ≤ z_cb)
        ∧ θ ≤ (((Finset.Ico a (a + L)).filter fun j =>
            tBase p j + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
              + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                  dep x b' (tBase p b')) j).card : ℝ)}
      ⊆ {p : UnifiedSpace H R | ∃ b' < a - s_skip,
          tBase p (a - s_skip) + (δ + (s_skip : ℝ) * D_eff)
            < tBase p b' + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) dep x b' (tBase p b')}
        ∪ {p : UnifiedSpace H R |
          θ ≤ ∑ b' ∈ Finset.Ico (a - s_skip) (a - s_skip + (L + s_skip)),
            devCoverFun c_cap δ D_eff (p.2 (.devCbExp x b'))} := by
    intro p ⟨hreg_ok, hθ⟩
    by_cases hsp : ∃ b' < a - s_skip,
        tBase p (a - s_skip) + (δ + (s_skip : ℝ) * D_eff)
          < tBase p b' + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) dep x b' (tBase p b')
    · exact Or.inl hsp
    · right
      push Not at hsp
      have hno_spill : ∀ b' < a - s_skip,
          tBase p b' + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            dep x b' (tBase p b') ≤ tBase p a + δ := fun b' hb' => by
        have hst := htBase_step p (Nat.sub_le a s_skip)
        have hdiff : ((a : ℝ) - ((a - s_skip : ℕ) : ℝ)) = (s_skip : ℝ) := by
          have : (a - s_skip) + s_skip = a := Nat.sub_add_cancel hs_le
          have hr : ((a - s_skip : ℕ) : ℝ) + (s_skip : ℝ) = (a : ℝ) := by exact_mod_cast this
          linarith
        rw [hdiff] at hst
        have hst' : (s_skip : ℝ) * D_eff ≤ tBase p a - tBase p (a - s_skip) := by
          dsimp only [D_eff]; linarith
        linarith [hsp b' hb']
      have hJ_le : ∀ b' ∈ Finset.Ico (a - s_skip) (a + L),
          PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            dep x b' (tBase p b') ≤ c_cap * max 0 (p.2 (.devCbExp x b')) := fun b' hb' => by
        obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hb'
        have hle_hi : b' ≤ a + L - 1 := by omega
        have ht1 : tBase p (a - s_skip) ≤ tBase p b' := by
          have hst := htBase_step p hb1
          have hnn : 0 ≤ ((b' : ℝ) - ((a - s_skip : ℕ) : ℝ)) * D :=
            mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hb1)) hD.le
          have hnn' := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le hnn
          linarith
        have ht2 : tBase p b' ≤ tBase p (a + L - 1) := by
          have hst := htBase_step p hle_hi
          have hnn : 0 ≤ (((a + L - 1 : ℕ) : ℝ) - (b' : ℝ)) * D :=
            mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hle_hi)) hD.le
          have hnn' := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le hnn
          linarith
        have hm_mem : PathSample.hostRegime (extractHyper p.1) h (tBase p b')
            ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tBase p (a - s_skip)))
              (PathSample.hostRegime (extractHyper p.1) h (tBase p (a + L - 1))) :=
          Finset.mem_Icc.mpr ⟨regimeIdx_mono (pausedPath_monotone _)
              (PathSample.logNorm_pos _ _ _).le ht1,
            regimeIdx_mono (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le ht2⟩
        have hzb := hreg_ok _ hm_mem
        have hfr := devCbJitter_freeze_le hPh v dep x hPh_os hv_os p.1 p.2 b' (tBase p b')
        refine hfr.trans (mul_le_mul_of_nonneg_right ?_ (le_max_left _ _))
        unfold c_cap devCbScaleAt
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hcard := fifoMax_bad_card_le_cover_sum (e := fun b' => p.2 (.devCbExp x b'))
        hDeff (fun {i k} hik => by
          have hst := htBase_step p hik; dsimp only [D_eff]; linarith)
        hJ_le hno_spill
      have hhi : a - s_skip + (L + s_skip) = a + L := by omega
      change θ ≤ ∑ b' ∈ Finset.Ico (a - s_skip) (a - s_skip + (L + s_skip)), _
      rw [hhi]; exact hθ.trans hcard
  have hsp_prob := unified_fifoMax_spill_prob_at_xiOs_le hPh v dep x hPh_os hv_os hD
    (show 0 < δ + (s_skip : ℝ) * D_eff by positivity)
    htBase_m htBase_step htBase_noG htBase_noExp (a - s_skip)
  have hch_prob := unified_devCb_cover_sum_prob_le (H := H) (R := R) x (a - s_skip) (L + s_skip)
    (θ := θ) (devCbScaleAt_pos z_os z_cb) hδ.le hDeff ht htc
  have h1nn : 0 ≤ devCbJitterPow4MeanAt z_os / (3 * D_eff * (δ + (s_skip : ℝ) * D_eff) ^ 3) :=
    div_nonneg (devCbJitterPow4MeanAt_pos z_os).le (by positivity)
  calc unifiedMeasure _
      ≤ unifiedMeasure _ + unifiedMeasure _ := (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (devCbJitterPow4MeanAt z_os / (3 * D_eff * (δ + (s_skip : ℝ) * D_eff) ^ 3))
        + ENNReal.ofReal (Real.exp (((L + s_skip : ℕ) : ℝ)
            * Real.log (devCoverMgf c_cap δ D_eff t) - t * θ)) :=
        add_le_add hsp_prob hch_prob
    _ = ENNReal.ofReal (devCbSubWinFailProbAt z_os z_cb D δ s_skip L t θ) := by
        rw [← ENNReal.ofReal_add h1nn (Real.exp_pos _).le]; rfl

/-- **Unconditional (fixed-`ξ_os ≤ z_os`) callback-jitter Chernoff bound** dropping the regime
guard via `unified_devRegimeParam_exists_gt_prob_le`. -/
theorem unified_devCb_chernoff_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os z_cb : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    {tBase : UnifiedSpace H R → ℕ → Time} {D δ t θ L_reg : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (ht : 0 < t) (hL_reg : 0 ≤ L_reg)
    (htc : t * devCbScaleAt z_os z_cb < D * Real.exp (-maxClockLogRate))
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    {a L s_skip : ℕ} (hs_le : s_skip ≤ a) (hL_pos : 0 < L)
    (hspan : ∀ p, tBase p (a + L - 1) - tBase p (a - s_skip) ≤ L_reg) :
    unifiedMeasure {p : UnifiedSpace H R |
        θ ≤ (((Finset.Ico a (a + L)).filter fun j =>
            tBase p j + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
              + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                  dep x b' (tBase p b')) j).card : ℝ)}
      ≤ ENNReal.ofReal (komatsuTail z_cb * (1 + fpHostSwRateMean * L_reg)
          + devCbSubWinFailProbAt z_os z_cb D δ s_skip L t θ) := by
  set h := PathSample.devHost dep x
  have hle_end : a - s_skip ≤ a + L - 1 := by omega
  have ht_le : ∀ p, tBase p (a - s_skip) ≤ tBase p (a + L - 1) := fun p => by
    have hst := htBase_step p hle_end
    have hnn : 0 ≤ (((a + L - 1 : ℕ) : ℝ) - ((a - s_skip : ℕ) : ℝ)) * D :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hle_end)) hD.le
    have hnn' := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le hnn
    linarith
  have hcov : {p : UnifiedSpace H R |
        θ ≤ (((Finset.Ico a (a + L)).filter fun j =>
            tBase p j + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
              + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                  dep x b' (tBase p b')) j).card : ℝ)}
      ⊆ {p : UnifiedSpace H R | ∃ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a - s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a + L - 1))),
          z_cb < p.1 (.devRegimeParam x 0 m)}
        ∪ {p : UnifiedSpace H R |
          (∀ m ∈ Finset.Icc
              (PathSample.hostRegime (extractHyper p.1) h (tBase p (a - s_skip)))
              (PathSample.hostRegime (extractHyper p.1) h (tBase p (a + L - 1))),
            p.1 (.devRegimeParam x 0 m) ≤ z_cb)
          ∧ θ ≤ (((Finset.Ico a (a + L)).filter fun j =>
              tBase p j + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
                + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                    dep x b' (tBase p b')) j).card : ℝ)} := by
    intro p hθ
    by_cases hbad : ∃ m ∈ Finset.Icc
        (PathSample.hostRegime (extractHyper p.1) h (tBase p (a - s_skip)))
        (PathSample.hostRegime (extractHyper p.1) h (tBase p (a + L - 1))),
        z_cb < p.1 (.devRegimeParam x 0 m)
    · exact Or.inl hbad
    · right; push Not at hbad; exact ⟨hbad, hθ⟩
  have hreg := unified_devRegimeParam_exists_gt_prob_le dep x 0 (z := z_cb) hL_reg ht_le hspan
    (htBase_m (a - s_skip)) (htBase_m (a + L - 1)) (htBase_cd (a - s_skip))
  have hsub := unified_devCb_subWin_fail_prob_at_xiOs_le hPh v dep x hPh_os hv_os
    (L := L) (θ := θ) hD hδ ht htc
    htBase_m htBase_step
    (fun b m θ₁ θ₂ ω hne => htBase_cd b (θ₁, ω) (θ₂, ω)
      (fun c hc => hne c (by intro heq; subst heq; simp [isClockDevHyperCoord] at hc))
      (fun _ _ => rfl))
    (fun b b' θ ω₁ ω₂ hne => htBase_cd b (θ, ω₁) (θ, ω₂) (fun _ _ => rfl)
      (fun d hd => hne d (by intro heq; subst heq; simp [isClockDevDynCoord] at hd)))
    hs_le
  have h1nn : 0 ≤ komatsuTail z_cb * (1 + fpHostSwRateMean * L_reg) :=
    mul_nonneg (komatsuTail_nonneg z_cb)
      (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hL_reg))
  calc unifiedMeasure _
      ≤ unifiedMeasure _ + unifiedMeasure _ := (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (komatsuTail z_cb * (1 + fpHostSwRateMean * L_reg))
        + ENNReal.ofReal (devCbSubWinFailProbAt z_os z_cb D δ s_skip L t θ) :=
        add_le_add hreg hsub
    _ = ENNReal.ofReal (komatsuTail z_cb * (1 + fpHostSwRateMean * L_reg)
          + devCbSubWinFailProbAt z_os z_cb D δ s_skip L t θ) :=
        (ENNReal.ofReal_add h1nn (devCbSubWinFailProbAt_nonneg z_os z_cb hD hδ s_skip L t θ)).symm

end DevCbAtXiOs

/-! ## Section 3: Outlier (`devOutU`) & Report GP (`devReportGP`) on arbitrary random sets -/

section DevOutAndReportGP

/-- Fixed-`ξ_os ≤ z_os` outlier probability cap under `devRegimeParam x 4 m ≤ z_o`. -/
def devOutProbAtThreshold (z_os z_o : ℝ) : ℝ :=
  (1 / 2) * sigmoid (-9 / 2 + (2 / 5) * z_os + (3 / 10) * z_o)

theorem devOutProbAt_pos (z_os z_o : ℝ) : 0 < devOutProbAtThreshold z_os z_o :=
  mul_pos (by norm_num) (sigmoid_pos _)

/-- Pointwise bound of the `UnifiedWorld` outlier probability under `hyperFreeze Ph v`. -/
theorem devOutProb_freeze_le {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os z_o : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    (θ : HyperSpace H R) (t : Time)
    (hz_o : θ (.devRegimeParam x 4
      (PathSample.hostRegime (extractHyper θ) (PathSample.devHost dep x) t)) ≤ z_o) :
    let θ' := hyperFreeze Ph v θ
    let h := PathSample.devHost dep x
    let m := PathSample.hostRegime (extractHyper θ') h t
    (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper θ') h
        + (3 / 10) * (extractHyper θ') (.devRegimeParam x 4 m))
        + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper θ') x 2 t))
      ≤ devOutProbAtThreshold z_os z_o := by
  intro θ' h m
  have hm_eq : m = PathSample.hostRegime (extractHyper θ) h t :=
    hyperFreeze_hostRegime_eq hPh v θ h t
  have hos : PathSample.xiOs (extractHyper θ') h ≤ z_os := by
    unfold PathSample.xiOs extractHyper extractHyperCoord; dsimp only [θ']
    rw [hyperFreeze_pos hPh_os]; exact hv_os
  have hp4 : (extractHyper θ') (.devRegimeParam x 4 m) = θ (.devRegimeParam x 4 m) :=
    hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
  have htanh : Real.tanh (PathSample.devGP (extractHyper θ') x 2 t) ≤ 1 :=
    (abs_le.mp (abs_tanh_le_one _)).2
  unfold devOutProbAtThreshold
  refine mul_le_mul_of_nonneg_left (sigmoid_mono_dev ?_) (by norm_num)
  rw [hp4, hm_eq]; linarith

/-- **Bernoulli Chernoff bound for `devOutU` on ANY `devOutU`-independent bounded measurable
random Finset `S p` of cardinality `≤ N`** (covering both `Finset.Ico` and `devSlowAllPushes`). -/
theorem unified_devOut_set_chernoff_le (x : Option (Fin R)) (N M : ℕ)
    {S : UnifiedSpace H R → Finset ℕ} (hS_card : ∀ p, (S p).card ≤ N)
    (hS_sub : ∀ p, S p ⊆ Finset.range M)
    (hS_m : ∀ j, MeasurableSet {p : UnifiedSpace H R | j ∈ S p})
    (hS_indep : ∀ p₁ p₂, p₁.1 = p₂.1 →
      (∀ d, (∀ j, d ≠ .devOutU x j) → p₁.2 d = p₂.2 d) → S p₁ = S p₂)
    {q t k_out : ℝ} (hq : 0 ≤ q) (ht : 0 < t) :
    unifiedMeasure {p : UnifiedSpace H R |
        k_out ≤ (((S p).filter fun j => p.2 (.devOutU x j) < q).card : ℝ)}
      ≤ ENNReal.ofReal (Real.exp ((N : ℝ) * Real.log (1 + q * (Real.exp t - 1)) - t * k_out)) := by
  classical
  let Ph : HyperCoord H R → Prop := fun _ => True
  let Pd : DynCoord H R → Prop := fun d => ∀ j, d ≠ .devOutU x j
  let τ : UnifiedSpace H R → {A : Finset ℕ // A.card ≤ N} := fun p => ⟨S p, hS_card p⟩
  let F : UnifiedSpace H R → {A : Finset ℕ // A.card ≤ N} → ℝ≥0∞ := fun p A =>
    Set.indicator {p' : UnifiedSpace H R |
      k_out ≤ ((A.1.filter fun j => p'.2 (.devOutU x j) < q).card : ℝ)} 1 p
  have hE_m : MeasurableSet {p : UnifiedSpace H R |
      k_out ≤ (((S p).filter fun j => p.2 (.devOutU x j) < q).card : ℝ)} := by
    have hcnt : Measurable fun p : UnifiedSpace H R =>
        (((S p).filter fun j => p.2 (.devOutU x j) < q).card : ℝ) := by
      have heq : (fun p : UnifiedSpace H R =>
            (((S p).filter fun j => p.2 (.devOutU x j) < q).card : ℝ))
          = fun p => ∑ j ∈ Finset.range M,
              if j ∈ S p ∧ p.2 (.devOutU x j) < q then (1 : ℝ) else 0 := by
        funext p
        have hfilt : (S p).filter (fun j => p.2 (.devOutU x j) < q)
            = (Finset.range M).filter (fun j => j ∈ S p ∧ p.2 (.devOutU x j) < q) := by
          ext j; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hj, hq'⟩ => ⟨hS_sub p hj, hj, hq'⟩, fun ⟨_, hj, hq'⟩ => ⟨hj, hq'⟩⟩
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp
      rw [heq]
      exact Finset.measurable_sum (Finset.range M) fun j _ =>
        measurable_const.ite
          ((hS_m j).inter
            (measurableSet_lt ((measurable_pi_apply (DynCoord.devOutU x j)).comp measurable_snd)
              measurable_const))
          measurable_const
    exact measurableSet_le measurable_const hcnt
  have hmeas_eq : unifiedMeasure {p : UnifiedSpace H R |
        k_out ≤ (((S p).filter fun j => p.2 (.devOutU x j) < q).card : ℝ)}
      = ∫⁻ p : UnifiedSpace H R, F p (τ p) ∂unifiedMeasure := by
    rw [← lintegral_indicator_one hE_m]
    refine lintegral_congr fun p => ?_
    dsimp only [F, τ]
    by_cases h : k_out ≤ (((S p).filter fun j => p.2 (.devOutU x j) < q).card : ℝ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  rw [hmeas_eq]
  refine lintegral_unified_split_frozen_le Ph Pd (τ := τ) (F := F)
    (fun p₁ p₂ hH hD => Subtype.ext (hS_indep p₁ p₂ (funext fun c => hH c trivial) hD))
    (fun p₁ p₂ A _ hD => by
      have hU : ∀ j, p₁.2 (.devOutU x j) = p₂.2 (.devOutU x j) := fun j =>
        hD (.devOutU x j) (by intro h; exact h j rfl)
      dsimp only [F]
      have hiff : (k_out ≤ ((A.1.filter fun j => p₁.2 (.devOutU x j) < q).card : ℝ))
          ↔ (k_out ≤ ((A.1.filter fun j => p₂.2 (.devOutU x j) < q).card : ℝ)) := by
        simp_rw [hU]
      by_cases h1 : k_out ≤ ((A.1.filter fun j => p₁.2 (.devOutU x j) < q).card : ℝ)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]; rfl
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)])
    (fun A => ?_)
  have hset_m : MeasurableSet {p' : UnifiedSpace H R |
      k_out ≤ ((A.1.filter fun j => p'.2 (.devOutU x j) < q).card : ℝ)} := by
    have hcnt : Measurable fun p' : UnifiedSpace H R =>
        ((A.1.filter fun j => p'.2 (.devOutU x j) < q).card : ℝ) := by
      have heq : (fun p' : UnifiedSpace H R =>
            ((A.1.filter fun j => p'.2 (.devOutU x j) < q).card : ℝ))
          = fun p' => ∑ j ∈ A.1, if p'.2 (.devOutU x j) < q then (1 : ℝ) else 0 := by
        funext p'; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp
      rw [heq]
      exact Finset.measurable_sum A.1 fun j _ =>
        measurable_const.ite
          (measurableSet_lt ((measurable_pi_apply (DynCoord.devOutU x j)).comp measurable_snd)
            measurable_const)
          measurable_const
    exact measurableSet_le measurable_const hcnt
  rw [lintegral_indicator_one hset_m]
  have hA_eq : {p' : UnifiedSpace H R |
        k_out ≤ ((A.1.filter fun j => p'.2 (.devOutU x j) < q).card : ℝ)}
      = {p' : UnifiedSpace H R |
        k_out ≤ ∑ j ∈ A.1, ({p'' : UnifiedSpace H R | p''.2 (.devOutU x j) < q}).indicator
          (fun _ => (1 : ℝ)) p'} := by
    ext p'; simp only [Set.mem_ofPred_eq, Finset.card_filter, Nat.cast_sum]
    have hsum : (∑ j ∈ A.1, ((if p'.2 (.devOutU x j) < q then 1 else 0 : ℕ) : ℝ))
        = ∑ j ∈ A.1, ({p'' : UnifiedSpace H R | p''.2 (.devOutU x j) < q}).indicator
            (fun _ => (1 : ℝ)) p' := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : p'.2 (.devOutU x j) < q
      · rw [ite_eq_left hlt, Set.indicator_of_mem hlt]; simp
      · rw [ite_eq_right hlt, Set.indicator_of_notMem hlt]; simp
    rw [hsum]
  rw [hA_eq]
  have hind : iIndepFun (fun (j : ℕ) (p' : UnifiedSpace H R) =>
      ({p'' : UnifiedSpace H R | p''.2 (.devOutU x j) < q}).indicator (fun _ => (1 : ℝ)) p')
      unifiedMeasure := by
    have hinj : Function.Injective (fun j : ℕ => (DynCoord.devOutU x j : DynCoord H R)) :=
      fun _ _ h => by injection h
    have hdyn := ((iIndepFun_dynCoords_fp (H := H) (R := R)).precomp hinj).comp
      (fun _ (z : ℝ) => if z < q then (1 : ℝ) else 0)
      (fun _ => measurable_const.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const)
    have hmp : MeasurePreserving (Prod.snd : UnifiedSpace H R → DynSpace H R)
        unifiedMeasure dynMeasure := MeasureTheory.measurePreserving_snd
    have hind' : iIndepFun (fun (j : ℕ) (p' : UnifiedSpace H R) =>
        if p'.2 (.devOutU x j) < q then (1 : ℝ) else 0) unifiedMeasure := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hdyn ⊢
      intro s sets hsets
      have hpre_eq : ∀ i, (fun p' : UnifiedSpace H R =>
            if p'.2 (.devOutU x i) < q then (1 : ℝ) else 0) ⁻¹' sets i
          = Prod.snd ⁻¹' ((fun ω : DynSpace H R =>
              if ω (.devOutU x i) < q then (1 : ℝ) else 0) ⁻¹' sets i) := fun _ => rfl
      simp_rw [hpre_eq, ← Set.preimage_iInter₂]
      have hm_i : ∀ i ∈ s, MeasurableSet ((fun ω : DynSpace H R =>
          if ω (.devOutU x i) < q then (1 : ℝ) else 0) ⁻¹' sets i) := fun i hi =>
        (measurable_const.ite
          (measurableSet_lt (measurable_pi_apply (DynCoord.devOutU x i)) measurable_const)
          measurable_const) (hsets i hi)
      have hm_inter : MeasurableSet (⋂ i ∈ s, ((fun ω : DynSpace H R =>
          if ω (.devOutU x i) < q then (1 : ℝ) else 0) ⁻¹' sets i)) :=
        MeasurableSet.biInter s.countable_toSet hm_i
      rw [hmp.measure_preimage hm_inter.nullMeasurableSet]
      have hr : ∀ i ∈ s, unifiedMeasure (Prod.snd ⁻¹' ((fun ω : DynSpace H R =>
            if ω (.devOutU x i) < q then (1 : ℝ) else 0) ⁻¹' sets i))
          = dynMeasure ((fun ω : DynSpace H R =>
            if ω (.devOutU x i) < q then (1 : ℝ) else 0) ⁻¹' sets i) := fun i hi =>
        hmp.measure_preimage (hm_i i hi).nullMeasurableSet
      rw [Finset.prod_congr rfl hr]
      exact hdyn s hsets
    refine hind'.congr fun j => Eventually.of_forall fun p' => ?_
    dsimp only
    by_cases hlt : p'.2 (.devOutU x j) < q
    · rw [ite_eq_left hlt,
        Set.indicator_of_mem (show p' ∈ {p'' | p''.2 (.devOutU x j) < q} from hlt)]
    · rw [ite_eq_right hlt, Set.indicator_of_notMem
        (show p' ∉ {p'' | p''.2 (.devOutU x j) < q} from hlt)]
  have hch := finset_bernoulli_chernoff_le (P := (unifiedMeasure : Measure (UnifiedSpace H R)))
    A.1 (fun j => {p' : UnifiedSpace H R | p'.2 (.devOutU x j) < q})
    (fun j => measurableSet_lt ((measurable_pi_apply (DynCoord.devOutU x j)).comp measurable_snd)
      measurable_const)
    hind (k := k_out) hq ht (fun j _ => by
      have hlaw := hasLaw_unified_dynCoord (H := H) (R := R) (.devOutU x j)
      have hpre : {p' : UnifiedSpace H R | p'.2 (.devOutU x j) < q}
          = (fun p' : UnifiedSpace H R => p'.2 (.devOutU x j)) ⁻¹' Set.Iio q := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
        hlaw.map_eq]
      exact unitUniform_Iio_le_fp q)
  refine hch.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hlog_nn : 0 ≤ Real.log (1 + q * (Real.exp t - 1)) :=
    Real.log_nonneg (by nlinarith [Real.one_le_exp ht.le])
  have hcard_le : (A.1.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast A.2
  nlinarith

/-- **Measurability-free expected exceedance count for `devReportGP` on ANY
`devReportGP`-independent random Finset `S p` of size `≤ N` and timestamp function `t0 p`.** -/
theorem unified_devReportGP_set_lintegral_le (x : Option (Fin R)) (N : ℕ)
    {S : UnifiedSpace H R → Finset ℕ} {t0 : UnifiedSpace H R → ℕ → Time}
    (hS_card : ∀ p, (S p).card ≤ N)
    (hS_indep : ∀ p₁ p₂, p₁.1 = p₂.1 →
      (∀ d, d ≠ .devReportGP x → p₁.2 d = p₂.2 d) → S p₁ = S p₂)
    (ht0_indep : ∀ p₁ p₂, p₁.1 = p₂.1 →
      (∀ d, d ≠ .devReportGP x → p₁.2 d = p₂.2 d) → t0 p₁ = t0 p₂)
    (z_g : ℝ) :
    open Classical in
    ∫⁻ p : UnifiedSpace H R,
        (((S p).filter fun j =>
          z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
            (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card :
          ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((N : ℝ) * (2 * komatsuTail z_g)) := by
  classical
  let Ph : HyperCoord H R → Prop := fun _ => True
  let Pd : DynCoord H R → Prop := fun d => d ≠ .devReportGP x
  let α := {A : Finset ℕ // A.card ≤ N} × (ℕ → ℝ)
  let τ : UnifiedSpace H R → α := fun p =>
    (⟨S p, hS_card p⟩, fun j =>
      t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))
  let F : UnifiedSpace H R → α → ℝ≥0∞ := fun p a =>
    ((a.1.1.filter fun j => z_g < |stationaryPath 1 1 (p.2 (.devReportGP x)) (a.2 j)|).card : ℝ≥0∞)
  change ∫⁻ p : UnifiedSpace H R, F p (τ p) ∂unifiedMeasure ≤ _
  refine lintegral_unified_split_frozen_le Ph Pd (τ := τ) (F := F)
    (fun p₁ p₂ hH hD => by
      have h1 : p₁.1 = p₂.1 := funext fun c => hH c trivial
      refine Prod.ext (Subtype.ext (hS_indep p₁ p₂ h1 hD)) ?_
      funext j; dsimp only [τ]; rw [ht0_indep p₁ p₂ h1 hD, h1])
    (fun p₁ p₂ a _ hD => by
      have hgp : p₁.2 (.devReportGP x) = p₂.2 (.devReportGP x) :=
        hD (.devReportGP x) (by intro h; exact h rfl)
      dsimp only [F]; rw [hgp])
    (fun a => ?_)
  have hsum_eq : ∀ p : UnifiedSpace H R, F p a
      = ∑ j ∈ a.1.1, Set.indicator {p' : UnifiedSpace H R |
          z_g < |stationaryPath 1 1 (p'.2 (.devReportGP x)) (a.2 j)|} 1 p := fun p => by
    dsimp only [F]; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : z_g < |stationaryPath 1 1 (p.2 (.devReportGP x)) (a.2 j)|
    · rw [ite_eq_left hlt, Set.indicator_of_mem hlt]; simp
    · rw [ite_eq_right hlt, Set.indicator_of_notMem hlt]; simp
  simp_rw [hsum_eq]
  have hm_ind : ∀ j : ℕ, Measurable fun p : UnifiedSpace H R =>
      Set.indicator {p' : UnifiedSpace H R |
        z_g < |stationaryPath 1 1 (p'.2 (.devReportGP x)) (a.2 j)|}
        (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    fun j => measurable_const.indicator
      (measurableSet_lt measurable_const
        ((measurable_stationaryPath_apply 1 1 (a.2 j)).comp
          ((measurable_pi_apply (DynCoord.devReportGP x)).comp measurable_snd)).abs)
  rw [lintegral_finset_sum_tail _ _ _ fun j _ => hm_ind j]
  have hterm : ∀ j ∈ a.1.1,
      ∫⁻ p : UnifiedSpace H R, Set.indicator {p' : UnifiedSpace H R |
          z_g < |stationaryPath 1 1 (p'.2 (.devReportGP x)) (a.2 j)|} 1 p ∂unifiedMeasure
        ≤ ENNReal.ofReal (2 * komatsuTail z_g) := fun j _ => by
    have hms : MeasurableSet {p' : UnifiedSpace H R |
        z_g < |stationaryPath 1 1 (p'.2 (.devReportGP x)) (a.2 j)|} :=
      measurableSet_lt measurable_const
        ((measurable_stationaryPath_apply 1 1 (a.2 j)).comp
          ((measurable_pi_apply (DynCoord.devReportGP x)).comp measurable_snd)).abs
    rw [lintegral_indicator_one hms]
    have hlaw_gp := hasLaw_unified_dynCoord (H := H) (R := R) (.devReportGP x)
    have hpre : {p' : UnifiedSpace H R |
          z_g < |stationaryPath 1 1 (p'.2 (.devReportGP x)) (a.2 j)|}
        = (fun p' : UnifiedSpace H R => p'.2 (.devReportGP x)) ⁻¹'
          {y : ℝ≥0 → ℝ | z_g < |stationaryPath 1 1 y (a.2 j)|} := rfl
    have hms_y : MeasurableSet {y : ℝ≥0 → ℝ | z_g < |stationaryPath 1 1 y (a.2 j)|} :=
      measurableSet_lt measurable_const (measurable_stationaryPath_apply 1 1 (a.2 j)).abs
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw_gp.aemeasurable hms_y, hlaw_gp.map_eq]
    have hG := (isGaussianProcess_stationaryPath 1 zero_lt_one).hasGaussianLaw_eval (a.2 j)
    have hvar : Var[fun y => stationaryPath 1 1 y (a.2 j); stationaryLaw 1 1] = 1 := by
      have h1 := covariance_stationaryPath 1 zero_lt_one (a.2 j) (a.2 j)
      rw [covariance_self hG.memLp_two.aemeasurable] at h1; simp at h1; exact h1
    have hlaw_pos : HasLaw (fun y => stationaryPath 1 1 y (a.2 j)) (gaussianReal 0 1)
        (stationaryLaw 1 1) := by
      refine ⟨(measurable_stationaryPath_apply 1 1 (a.2 j)).aemeasurable, ?_⟩
      rw [hG.map_eq_gaussianReal, integral_stationaryPath 1 zero_lt_one (a.2 j), hvar,
        Real.toNNReal_one]
    have hlaw_neg : HasLaw (fun y => -stationaryPath 1 1 y (a.2 j)) (gaussianReal 0 1)
        (stationaryLaw 1 1) := by
      refine ⟨hlaw_pos.aemeasurable.neg, ?_⟩
      have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
      rw [mul_zero] at h1
      have hv1 : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = 1 := by
        apply NNReal.eq; norm_num
      rw [hv1] at h1
      have hc : (fun y : ℝ≥0 → ℝ => -stationaryPath 1 1 y (a.2 j))
          = (fun z : ℝ => (-1 : ℝ) * z) ∘ (fun y => stationaryPath 1 1 y (a.2 j)) := by
        funext y; simp only [Function.comp_apply, neg_mul, one_mul]
      rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (-1 : ℝ)).aemeasurable
        hlaw_pos.aemeasurable, hlaw_pos.map_eq, h1]
    have hcov : {y : ℝ≥0 → ℝ | z_g < |stationaryPath 1 1 y (a.2 j)|}
        = {y : ℝ≥0 → ℝ | z_g < stationaryPath 1 1 y (a.2 j)}
          ∪ {y : ℝ≥0 → ℝ | z_g < -stationaryPath 1 1 y (a.2 j)} := by
      ext y; simp [lt_abs]
    rw [hcov]
    have hp1 : stationaryLaw 1 1 {y : ℝ≥0 → ℝ | z_g < stationaryPath 1 1 y (a.2 j)}
        ≤ ENNReal.ofReal (komatsuTail z_g) := by
      have hpr : {y : ℝ≥0 → ℝ | z_g < stationaryPath 1 1 y (a.2 j)}
          = (fun y => stationaryPath 1 1 y (a.2 j)) ⁻¹' Set.Ioi z_g := rfl
      rw [hpr, ← Measure.map_apply_of_aemeasurable hlaw_pos.aemeasurable measurableSet_Ioi,
        hlaw_pos.map_eq]
      exact gaussianReal_Ioi_le_komatsuTail z_g
    have hp2 : stationaryLaw 1 1 {y : ℝ≥0 → ℝ | z_g < -stationaryPath 1 1 y (a.2 j)}
        ≤ ENNReal.ofReal (komatsuTail z_g) := by
      have hpr : {y : ℝ≥0 → ℝ | z_g < -stationaryPath 1 1 y (a.2 j)}
          = (fun y => -stationaryPath 1 1 y (a.2 j)) ⁻¹' Set.Ioi z_g := rfl
      rw [hpr, ← Measure.map_apply_of_aemeasurable hlaw_neg.aemeasurable measurableSet_Ioi,
        hlaw_neg.map_eq]
      exact gaussianReal_Ioi_le_komatsuTail z_g
    calc stationaryLaw 1 1 (_ ∪ _)
        ≤ stationaryLaw 1 1 _ + stationaryLaw 1 1 _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (komatsuTail z_g) + ENNReal.ofReal (komatsuTail z_g) := add_le_add hp1 hp2
      _ = ENNReal.ofReal (2 * komatsuTail z_g) := by
          rw [← ENNReal.ofReal_add (komatsuTail_nonneg z_g) (komatsuTail_nonneg z_g)]; congr 1; ring
  calc ∑ j ∈ a.1.1, _
      ≤ ∑ _j ∈ a.1.1, ENNReal.ofReal (2 * komatsuTail z_g) := Finset.sum_le_sum hterm
    _ = (a.1.1.card : ℝ≥0∞) * ENNReal.ofReal (2 * komatsuTail z_g) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (N : ℝ) * ENNReal.ofReal (2 * komatsuTail z_g) := by
        refine mul_le_mul' ?_ le_rfl
        rw [ENNReal.ofReal_natCast]; exact_mod_cast a.1.2
    _ = ENNReal.ofReal ((N : ℝ) * (2 * komatsuTail z_g)) :=
        (ENNReal.ofReal_mul (Nat.cast_nonneg N)).symm

/-- **Union bound for `devReportGP` on ANY `devReportGP`-independent bounded measurable Finset
`S p` of size `≤ N`:** `P(∃ j ∈ S p, z_g < |devReportGP x ...|) ≤ ofReal (N * 2 * komatsuTail z_g)`.
-/
theorem unified_devReportGP_set_exists_prob_le (x : Option (Fin R)) (N M : ℕ)
    {S : UnifiedSpace H R → Finset ℕ} {t0 : UnifiedSpace H R → ℕ → Time}
    (hS_card : ∀ p, (S p).card ≤ N) (hS_sub : ∀ p, S p ⊆ Finset.range M)
    (hS_m : ∀ j, MeasurableSet {p : UnifiedSpace H R | j ∈ S p})
    (ht0_m : ∀ j, Measurable fun p => t0 p j)
    (hS_indep : ∀ p₁ p₂, p₁.1 = p₂.1 →
      (∀ d, d ≠ .devReportGP x → p₁.2 d = p₂.2 d) → S p₁ = S p₂)
    (ht0_indep : ∀ p₁ p₂, p₁.1 = p₂.1 →
      (∀ d, d ≠ .devReportGP x → p₁.2 d = p₂.2 d) → t0 p₁ = t0 p₂)
    (z_g : ℝ) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ j ∈ S p, z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
          (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|}
      ≤ ENNReal.ofReal ((N : ℝ) * (2 * komatsuTail z_g)) := by
  classical
  have hms : MeasurableSet {p : UnifiedSpace H R |
      ∃ j ∈ S p, z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
        (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|} := by
    have heq : {p : UnifiedSpace H R |
          ∃ j ∈ S p, z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
            (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|}
        = ⋃ j ∈ Finset.range M, ({p | j ∈ S p} ∩ {p | z_g < |stationaryPath 1 1
            (p.2 (.devReportGP x))
            (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|}) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨j, hj, hlt⟩ => ⟨j, hS_sub p hj, hj, hlt⟩, fun ⟨j, _, hj, hlt⟩ => ⟨j, hj, hlt⟩⟩
    rw [heq]
    refine MeasurableSet.biUnion (Finset.range M).countable_toSet fun j _ =>
      (hS_m j).inter (measurableSet_lt measurable_const ?_)
    have harg : Measurable fun p : UnifiedSpace H R =>
        t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)) := by
      unfold PathSample.logNorm
      have h1 : Measurable fun p : UnifiedSpace H R => p.1 (.devReportTimeG x) :=
        (measurable_pi_apply (HyperCoord.devReportTimeG x : HyperCoord H R)).comp measurable_fst
      have h0 := ht0_m j
      fun_prop
    exact ((measurable_stationaryPath_uncurry 1 1).comp
      (((measurable_pi_apply (DynCoord.devReportGP x)).comp measurable_snd).prodMk harg)).abs
  have h1 : unifiedMeasure {p : UnifiedSpace H R |
        ∃ j ∈ S p, z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
          (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|}
      ≤ ∫⁻ p : UnifiedSpace H R, (((S p).filter fun j =>
          z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
            (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card :
          ℝ≥0∞) ∂unifiedMeasure := by
    rw [← lintegral_indicator_one hms]
    refine lintegral_mono fun p => ?_
    by_cases h : ∃ j ∈ S p, z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
        (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|
    · rw [Set.indicator_of_mem h]; simp only [Pi.one_apply]
      obtain ⟨j, hj, hlt⟩ := h
      have hpos : 1 ≤ ((S p).filter fun j => z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
          (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hlt⟩⟩
      exact_mod_cast hpos
    · rw [Set.indicator_of_notMem h]; exact zero_le
  exact h1.trans (unified_devReportGP_set_lintegral_le x N hS_card hS_indep ht0_indep z_g)

/-- **Markov count tail for `devReportGP` on ANY `devReportGP`-independent bounded measurable
Finset `S p` of size `≤ N`:** `P(k_g ≤ card) ≤ ofReal (N * (2 * komatsuTail z_g) / k_g)`. -/
theorem unified_devReportGP_set_card_prob_le (x : Option (Fin R)) (N M : ℕ)
    {S : UnifiedSpace H R → Finset ℕ} {t0 : UnifiedSpace H R → ℕ → Time}
    (hS_card : ∀ p, (S p).card ≤ N) (hS_sub : ∀ p, S p ⊆ Finset.range M)
    (hS_m : ∀ j, MeasurableSet {p : UnifiedSpace H R | j ∈ S p})
    (ht0_m : ∀ j, Measurable fun p => t0 p j)
    (hS_indep : ∀ p₁ p₂, p₁.1 = p₂.1 →
      (∀ d, d ≠ .devReportGP x → p₁.2 d = p₂.2 d) → S p₁ = S p₂)
    (ht0_indep : ∀ p₁ p₂, p₁.1 = p₂.1 →
      (∀ d, d ≠ .devReportGP x → p₁.2 d = p₂.2 d) → t0 p₁ = t0 p₂)
    (z_g : ℝ) {k_g : ℝ} (hk : 0 < k_g) :
    open Classical in
    unifiedMeasure {p : UnifiedSpace H R |
        k_g ≤ (((S p).filter fun j =>
          z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
            (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card :
          ℝ)}
      ≤ ENNReal.ofReal ((N : ℝ) * (2 * komatsuTail z_g) / k_g) := by
  classical
  have hcnt_m : Measurable fun p : UnifiedSpace H R =>
      (((S p).filter fun j =>
        z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
          (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card :
        ℝ) := by
    have heq : (fun p : UnifiedSpace H R => (((S p).filter fun j =>
            z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
              (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card :
            ℝ))
        = fun p => ∑ j ∈ Finset.range M,
            if j ∈ S p ∧ z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
              (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|
            then (1 : ℝ) else 0 := by
      funext p
      have hfilt : (S p).filter (fun j => z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
            (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|)
          = (Finset.range M).filter (fun j => j ∈ S p ∧ z_g < |stationaryPath 1 1
              (p.2 (.devReportGP x))
              (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|) := by
        ext j; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hj, hlt⟩ => ⟨hS_sub p hj, hj, hlt⟩, fun ⟨_, hj, hlt⟩ => ⟨hj, hlt⟩⟩
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp
    rw [heq]
    refine Finset.measurable_sum (Finset.range M) fun j _ => ?_
    have harg : Measurable fun p : UnifiedSpace H R =>
        t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)) := by
      unfold PathSample.logNorm
      have h1 : Measurable fun p : UnifiedSpace H R => p.1 (.devReportTimeG x) :=
        (measurable_pi_apply (HyperCoord.devReportTimeG x : HyperCoord H R)).comp measurable_fst
      have h0 := ht0_m j
      fun_prop
    exact measurable_const.ite ((hS_m j).inter (measurableSet_lt measurable_const
      ((measurable_stationaryPath_uncurry 1 1).comp
        (((measurable_pi_apply (DynCoord.devReportGP x)).comp measurable_snd).prodMk harg)).abs))
      measurable_const
  have hms : MeasurableSet {p : UnifiedSpace H R |
      k_g ≤ (((S p).filter fun j =>
        z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
          (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card :
        ℝ)} := measurableSet_le measurable_const hcnt_m
  have hmk : ENNReal.ofReal k_g * unifiedMeasure {p : UnifiedSpace H R |
        k_g ≤ (((S p).filter fun j =>
          z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
            (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card :
          ℝ)}
      ≤ ∫⁻ p : UnifiedSpace H R, (((S p).filter fun j =>
          z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
            (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card :
          ℝ≥0∞) ∂unifiedMeasure := by
    calc ENNReal.ofReal k_g * unifiedMeasure _
        = ENNReal.ofReal k_g * ∫⁻ p, Set.indicator {p' : UnifiedSpace H R |
            k_g ≤ (((S p').filter fun j =>
              z_g < |stationaryPath 1 1 (p'.2 (.devReportGP x))
                (t0 p' j / PathSample.logNorm (Real.log 2) (3 / 5)
                  (p'.1 (.devReportTimeG x)))|).card : ℝ)} 1 p ∂unifiedMeasure := by
          rw [lintegral_indicator_one hms]
      _ = ∫⁻ p, ENNReal.ofReal k_g * Set.indicator _ 1 p ∂unifiedMeasure :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ p, _ ∂unifiedMeasure := lintegral_mono fun p => by
          by_cases h : k_g ≤ (((S p).filter fun j =>
              z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
                (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5)
                  (p.1 (.devReportTimeG x)))|).card : ℝ)
          · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal h
          · rw [Set.indicator_of_notMem h, mul_zero]; exact zero_le
  have hle := hmk.trans (unified_devReportGP_set_lintegral_le x N hS_card hS_indep ht0_indep z_g)
  rw [ENNReal.ofReal_div_of_pos hk,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hk).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hle

end DevOutAndReportGP

/-! ## Section 4: Fixed-`ξ_os ≤ z_os` persistent driver bias episodes (`devBiasEp`) -/

section DevBiasAtXiOs

/-- Fixed-`ξ_os ≤ z_os` mean load of `devBiasEp`. -/
def devBiasLoadAt (z_os : ℝ) : ℝ :=
  (1 / 4) * Real.exp (-11 + (3 / 2) * z_os + 2 / 25)

/-- Fixed-`ξ_os ≤ z_os` mean total jump rate (`2 * r`) of `devBiasEp`. -/
def devBiasRateAt (z_os : ℝ) : ℝ :=
  (1 / 8) * Real.exp (-11 + (3 / 2) * z_os + 2 / 25 + 1 / 8)

/-- Fixed-`ξ_os ≤ z_os` mean variance parameter (`C_var`, with `Ivar = 2 * C_var * Δt`) of
`devBiasEp`. -/
def devBiasCvarAt (z_os : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-11 + (3 / 2) * z_os + 2 / 25 + 1 / 8)

/-- Fixed-`ξ_os ≤ z_os` single-point positivity bound for `backlog (devBiasEp dep x) τ > 0`
with symbolic lookback `W_bias > 0`. -/
def devBiasPosProbAt (z_os W_bias : ℝ) : ℝ :=
  devBiasRateAt z_os * W_bias + (118 / 9) * devBiasCvarAt z_os / W_bias

theorem devBiasLoadAt_pos (z_os : ℝ) : 0 < devBiasLoadAt z_os := by
  unfold devBiasLoadAt; positivity

theorem devBiasRateAt_pos (z_os : ℝ) : 0 < devBiasRateAt z_os := by
  unfold devBiasRateAt; positivity

theorem devBiasCvarAt_pos (z_os : ℝ) : 0 < devBiasCvarAt z_os := by
  unfold devBiasCvarAt; positivity

theorem devBiasPosProbAt_pos (z_os : ℝ) {W_bias : ℝ} (hW : 0 < W_bias) :
    0 < devBiasPosProbAt z_os W_bias := by
  unfold devBiasPosProbAt
  have h1 := devBiasRateAt_pos z_os
  have h2 := devBiasCvarAt_pos z_os
  positivity

/-- Helper: `devBiasEp` built from fixed `(sw, lamSw, xos)` and random `(devBiasParam, cells)`. -/
private def devBiasLoadFixed (x : Option (Fin R)) (xos : ℝ) (θ : HyperSpace H R) (m : ℤ) : ℝ :=
  (1 / 4) * sigmoid (-11 + (3 / 2) * xos + (2 / 5) * θ (.devBiasParam x 0 m))

private def devBiasMeanFixed (x : Option (Fin R)) (θ : HyperSpace H R) (m : ℤ) : ℝ :=
  PathSample.logNorm (Real.log 2) (1 / 2) (θ (.devBiasParam x 1 m))

private def devBiasRateFixed (x : Option (Fin R)) (xos : ℝ) (θ : HyperSpace H R)
    (m : ℤ) (_ : Time) : ℝ :=
  devBiasLoadFixed x xos θ m / (2 * devBiasMeanFixed x θ m)

private def devBiasRawFixed (x : Option (Fin R)) (sw : Time → ℝ) (lamSw xos : ℝ)
    (θ : HyperSpace H R) (ω : DynSpace H R) : Time → ℝ :=
  switchedCoxRaw sw lamSw (devBiasRateFixed x xos θ) (devBiasRateFixed x xos θ)
    (devBiasMeanFixed x θ) (devBiasMeanFixed x θ)
    (fun m => pausedPath (ω (.devBiasCells x 0 m)))
    (fun m => pausedPath (ω (.devBiasCells x 1 m)))

private def devBiasEpFixed (x : Option (Fin R)) (sw : Time → ℝ) (lamSw xos : ℝ)
    (θ : HyperSpace H R) (ω : DynSpace H R) : Time → ℝ :=
  switchedCox sw lamSw (devBiasRateFixed x xos θ) (devBiasRateFixed x xos θ)
    (devBiasMeanFixed x θ) (devBiasMeanFixed x θ)
    (fun m => pausedPath (ω (.devBiasCells x 0 m)))
    (fun m => pausedPath (ω (.devBiasCells x 1 m)))

private theorem devBiasEp_freeze_eq_fixed {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R)) (θ : HyperSpace H R) (ω : DynSpace H R) :
    let h := PathSample.devHost dep x
    PathSample.devBiasEp (extractHyper (hyperFreeze Ph v θ)) (extractDyn ω) dep x
      = devBiasEpFixed x (pausedPath (θ (.swHostCells h)))
          (PathSample.hostSwRate (extractHyper θ) h)
          (hyperFreeze Ph v θ (.xiHostOs h)) θ ω := by
  intro h
  have hsw : (extractHyper (hyperFreeze Ph v θ)) (.swHostCells h)
      = pausedPath (θ (.swHostCells h)) := by
    unfold extractHyper extractHyperCoord; dsimp only
    rw [hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])]
  have hlam : PathSample.hostSwRate (extractHyper (hyperFreeze Ph v θ)) h
      = PathSample.hostSwRate (extractHyper θ) h := hyperFreeze_hostSwRate_eq hPh v θ h
  have hload : PathSample.devBiasLoad (extractHyper (hyperFreeze Ph v θ)) dep x
      = devBiasLoadFixed x (hyperFreeze Ph v θ (.xiHostOs h)) θ := by
    funext m
    unfold PathSample.devBiasLoad devBiasLoadFixed PathSample.xiOs extractHyper extractHyperCoord
    dsimp only [h]
    change (1 / 4) * sigmoid (-11 + (3 / 2) * hyperFreeze Ph v θ (.xiHostOs h)
        + (2 / 5) * hyperFreeze Ph v θ (.devBiasParam x 0 m)) = _
    rw [hyperFreeze_of_not_macro hPh v θ (c := .devBiasParam x 0 m) (by simp [isMacroHyperCoord])]
  have hmean : PathSample.devBiasMean (extractHyper (hyperFreeze Ph v θ)) x
      = devBiasMeanFixed x θ := by
    funext m
    unfold PathSample.devBiasMean devBiasMeanFixed extractHyper extractHyperCoord
    change PathSample.logNorm (Real.log 2) (1 / 2) (hyperFreeze Ph v θ (.devBiasParam x 1 m)) = _
    rw [hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])]
  unfold PathSample.devBiasEp devBiasEpFixed devBiasRateFixed
  dsimp only [h]
  rw [hsw, hlam, hload, hmean]; rfl

private theorem regimeCumIntensity_const_sub {sw : Time → ℝ} (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) (phaseRate : ℤ → Time → ℝ) (m : ℤ) (c : ℝ)
    (hconst : ∀ u, phaseRate m u = c) (hc : 0 ≤ c) {s t : Time} :
    regimeCumIntensity sw lamSw phaseRate m t - regimeCumIntensity sw lamSw phaseRate m s
      = c * (∫ u in s..t, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) := by
  have hcont : Continuous (phaseRate m) := by
    have : phaseRate m = fun _ => c := funext hconst
    rw [this]; exact continuous_const
  rw [regimeCumIntensity_sub (sw := sw) (lamSw := lamSw) (phaseRate := phaseRate) hswm hlam m
    hcont (fun u => by rw [hconst u]; exact hc) (fun u => by rw [hconst u]) s t,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [hconst u]; split_ifs <;> ring

private theorem intervalIntegrable_finset_sum_dev {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ → ℝ) {s t : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume s t) :
    IntervalIntegrable (fun u => ∑ i ∈ S, f i u) volume s t := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_dev {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ → ℝ) {s t : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume s t) :
    ∫ u in s..t, ∑ i ∈ S, f i u = ∑ i ∈ S, ∫ u in s..t, f i u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 := hf a (Finset.mem_insert_self a S)
      have h2 := intervalIntegrable_finset_sum_dev S f
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem sum_regimeDur_eq_sub {sw : Time → ℝ} (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) {s t : Time} (hst : s ≤ t) :
    ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
        (∫ u in s..t, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0)
      = t - s := by
  have hint : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      IntervalIntegrable (fun u => if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) volume s t :=
    fun m _ => intervalIntegrable_regimeRate hswm hlam m continuous_const
      (fun _ => zero_le_one) (fun _ => le_rfl) s t
  rw [← intervalIntegral_finset_sum_dev _ _ hint]
  have h1 : ∀ u ∈ Set.uIcc s t,
      (∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
        if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) = 1 := fun u hu => by
    rw [Set.uIcc_of_le hst] at hu
    have hmem : regimeIdx sw lamSw u ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t) :=
      Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
    rw [Finset.sum_ite_eq _ (regimeIdx sw lamSw u), ite_eq_left hmem]
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]

private theorem devBiasRawFixed_measurable (x : Option (Fin R)) {sw : Time → ℝ}
    (_hsw0 : sw 0 = 0) (_hswm : Monotone sw) (hswrc : ∀ u, ContinuousWithinAt sw (Set.Ici u) u)
    {lamSw : ℝ} (_hlam : 0 ≤ lamSw) (xos : ℝ) (t : Time) :
    Measurable fun p : UnifiedSpace H R => devBiasRawFixed x sw lamSw xos p.1 p.2 t := by
  have hrate_m : ∀ m, Measurable fun q : HyperSpace H R × Time =>
      devBiasRateFixed x xos q.1 m q.2 := fun m => by
    unfold devBiasRateFixed devBiasLoadFixed devBiasMeanFixed PathSample.logNorm sigmoid
    have h0 : Measurable fun q : HyperSpace H R × Time => q.1 (.devBiasParam x 0 m) :=
      (measurable_pi_apply (HyperCoord.devBiasParam x 0 m : HyperCoord H R)).comp measurable_fst
    have h1 : Measurable fun q : HyperSpace H R × Time => q.1 (.devBiasParam x 1 m) :=
      (measurable_pi_apply (HyperCoord.devBiasParam x 1 m : HyperCoord H R)).comp measurable_fst
    fun_prop
  have hmean_m : ∀ m, Measurable fun θ : HyperSpace H R => devBiasMeanFixed x θ m := fun m => by
    unfold devBiasMeanFixed PathSample.logNorm
    have h1 : Measurable fun θ : HyperSpace H R => θ (.devBiasParam x 1 m) :=
      measurable_pi_apply (HyperCoord.devBiasParam x 1 m : HyperCoord H R)
    fun_prop
  exact measurable_switchedCoxRaw_all (Θ := HyperSpace H R) (Ω := DynSpace H R)
    (sw := fun _ => sw) (lamSw := fun _ => lamSw)
    (rate₁ := fun θ => devBiasRateFixed x xos θ)
    (rate₂ := fun θ => devBiasRateFixed x xos θ)
    (mean₁ := fun θ => devBiasMeanFixed x θ)
    (mean₂ := fun θ => devBiasMeanFixed x θ)
    (cell₁ := fun ω m => ω (.devBiasCells x 0 m))
    (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
    (fun _ => measurable_const) (fun _ => hswrc) measurable_const
    hrate_m hrate_m hmean_m hmean_m
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 1 m : DynCoord H R))
    t

/-- Measurability of the macro-frozen `devBiasEp` raw path at any fixed time `t`. -/
private theorem devBiasRawFreeze_measurable {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (_hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R)) (t : Time) :
    Measurable fun p : UnifiedSpace H R =>
      devBiasRawFixed x (pausedPath (p.1 (.swHostCells (PathSample.devHost dep x))))
        (PathSample.hostSwRate (extractHyper p.1) (PathSample.devHost dep x))
        (hyperFreeze Ph v p.1 (.xiHostOs (PathSample.devHost dep x))) p.1 p.2 t := by
  set h := PathSample.devHost dep x
  have hf : Measurable (hyperFreeze Ph v) := measurable_hyperFreeze Ph v
  have hrate_m : ∀ m, Measurable fun q : HyperSpace H R × Time =>
      devBiasRateFixed x (hyperFreeze Ph v q.1 (.xiHostOs h)) q.1 m q.2 := fun m => by
    unfold devBiasRateFixed devBiasLoadFixed devBiasMeanFixed PathSample.logNorm sigmoid
    have hos : Measurable fun q : HyperSpace H R × Time => hyperFreeze Ph v q.1 (.xiHostOs h) :=
      ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp hf).comp measurable_fst
    have h0 : Measurable fun q : HyperSpace H R × Time => q.1 (.devBiasParam x 0 m) :=
      (measurable_pi_apply (HyperCoord.devBiasParam x 0 m : HyperCoord H R)).comp measurable_fst
    have h1 : Measurable fun q : HyperSpace H R × Time => q.1 (.devBiasParam x 1 m) :=
      (measurable_pi_apply (HyperCoord.devBiasParam x 1 m : HyperCoord H R)).comp measurable_fst
    fun_prop
  have hmean_m : ∀ m, Measurable fun θ : HyperSpace H R => devBiasMeanFixed x θ m := fun m => by
    unfold devBiasMeanFixed PathSample.logNorm
    have h1 : Measurable fun θ : HyperSpace H R => θ (.devBiasParam x 1 m) :=
      measurable_pi_apply (HyperCoord.devBiasParam x 1 m : HyperCoord H R)
    fun_prop
  have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h := by
    unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord
    have hg : Measurable fun θ : HyperSpace H R => θ (.swHostRateG h) := measurable_pi_apply _
    exact Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul hg))
  exact measurable_switchedCoxRaw_all (Θ := HyperSpace H R) (Ω := DynSpace H R)
    (sw := fun θ => pausedPath (θ (.swHostCells h)))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (rate₁ := fun θ => devBiasRateFixed x (hyperFreeze Ph v θ (.xiHostOs h)) θ)
    (rate₂ := fun θ => devBiasRateFixed x (hyperFreeze Ph v θ (.xiHostOs h)) θ)
    (mean₁ := fun θ => devBiasMeanFixed x θ)
    (mean₂ := fun θ => devBiasMeanFixed x θ)
    (cell₁ := fun ω m => ω (.devBiasCells x 0 m))
    (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
    (fun θ u => pausedPath_rightContinuous (θ (.swHostCells h)) u) hlam_m
    hrate_m hrate_m hmean_m hmean_m
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 1 m : DynCoord H R))
    t

/-- Right-continuity of `devBiasRawFixed` for every `(sw, lamSw, xos, θ, ω)`. -/
private theorem devBiasRawFixed_rightContinuous (x : Option (Fin R)) {sw : Time → ℝ}
    (hsw0 : sw 0 = 0) (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    (xos : ℝ) (θ : HyperSpace H R) (ω : DynSpace H R) (t : Time) :
    ContinuousWithinAt (devBiasRawFixed x sw lamSw xos θ ω) (Set.Ici t) t :=
  switchedCoxRaw_rightContinuous hsw0 hswm hlam (fun _ => continuous_const)
    (fun _ => continuous_const)
    (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
      (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
    (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
      (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (cell₁ := fun m => ω (.devBiasCells x 0 m)) (cell₂ := fun m => ω (.devBiasCells x 1 m)) t

/-- Measurability of `devBiasEpFixed` at any fixed time `s`. -/
private theorem devBiasEpFixed_measurable (x : Option (Fin R)) {sw : Time → ℝ}
    (hsw0 : sw 0 = 0) (hswm : Monotone sw) (hswrc : ∀ u, ContinuousWithinAt sw (Set.Ici u) u)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) (xos : ℝ) (s : Time) :
    Measurable fun p : UnifiedSpace H R => devBiasEpFixed x sw lamSw xos p.1 p.2 s := by
  classical
  let raw : UnifiedSpace H R → Time → ℝ := fun p => devBiasRawFixed x sw lamSw xos p.1 p.2
  have hraw_mono : ∀ p, Monotone (raw p) := fun p =>
    switchedCoxRaw_monotone hsw0 hswm hlam (fun _ => continuous_const) (fun _ => continuous_const)
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have heq : (fun p : UnifiedSpace H R => devBiasEpFixed x sw lamSw xos p.1 p.2 s)
      = fun p => if Tame (raw p) then raw p s else 0 := funext fun p => by
    unfold devBiasEpFixed switchedCox
    by_cases ht : Tame (raw p)
    · rw [ite_eq_left ⟨ht, hraw_mono p⟩, ite_eq_left ht]; rfl
    · rw [ite_eq_right (fun h' => ht h'.1), ite_eq_right ht]
  rw [heq]
  exact (devBiasRawFixed_measurable x hsw0 hswm hswrc hlam xos s).ite
    (measurableSet_tame fun u => devBiasRawFixed_measurable x hsw0 hswm hswrc hlam xos u)
    measurable_const

/-- Measurability of `{p | W < backlog (devBiasEpFixed ...) t}` for fixed `(sw, lamSw, xos, t)`. -/
private theorem measurableSet_devBiasEpFixed_backlog_gt (x : Option (Fin R)) {sw : Time → ℝ}
    (hsw0 : sw 0 = 0) (hswm : Monotone sw) (hswrc : ∀ u, ContinuousWithinAt sw (Set.Ici u) u)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) (xos : ℝ) (t : Time) {W : ℝ} (hW : 0 < W) :
    MeasurableSet {p : UnifiedSpace H R |
      W < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t} := by
  classical
  let raw : UnifiedSpace H R → Time → ℝ := fun p => devBiasRawFixed x sw lamSw xos p.1 p.2
  have hraw_mono : ∀ p, Monotone (raw p) := fun p =>
    switchedCoxRaw_monotone hsw0 hswm hlam (fun _ => continuous_const) (fun _ => continuous_const)
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_rc : ∀ (p : UnifiedSpace H R) u,
      ContinuousWithinAt (devBiasEpFixed x sw lamSw xos p.1 p.2) (Set.Ici u) u := fun p u => by
    unfold devBiasEpFixed switchedCox
    by_cases ht : Tame (raw p)
    · rw [ite_eq_left ⟨ht, hraw_mono p⟩]
      exact devBiasRawFixed_rightContinuous x hsw0 hswm hlam xos p.1 p.2 u
    · rw [ite_eq_right (fun h' => ht h'.1)]
      exact continuousWithinAt_const
  exact measurableSet_backlog_gt_random (fun _ => switchedCox_monotone ..)
    (fun _ => switchedCox_tame ..) hX_rc
    (fun s => devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos s) measurable_const hW

/-- Measurability of `{p | 0 < backlog (devBiasEpFixed ...) t}` for fixed `(sw, lamSw, xos, t)`. -/
private theorem measurableSet_devBiasEpFixed_backlog_pos (x : Option (Fin R)) {sw : Time → ℝ}
    (hsw0 : sw 0 = 0) (hswm : Monotone sw) (hswrc : ∀ u, ContinuousWithinAt sw (Set.Ici u) u)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) (xos : ℝ) (t : Time) :
    MeasurableSet {p : UnifiedSpace H R |
      0 < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t} := by
  have heq : {p : UnifiedSpace H R | 0 < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t}
      = ⋃ n : ℕ, {p : UnifiedSpace H R |
          1 / ((n : ℝ) + 1) < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hp => exists_nat_one_div_lt hp, fun ⟨_, hn⟩ => lt_trans (by positivity) hn⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_devBiasEpFixed_backlog_gt x hsw0 hswm hswrc hlam xos t (by positivity)

/-- Measurability of `{p | 0 < backlog (devBiasEp (hyperFreeze Ph v p.1) p.2 dep x) (τ p)}`
for ANY measurable random time `τ`. -/
private theorem measurableSet_devBiasEp_freeze_backlog_pos
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ) :
    MeasurableSet {p : UnifiedSpace H R |
      0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1))
        (extractDyn p.2) dep x) (τ p)} := by
  classical
  set h := PathSample.devHost dep x
  let raw : UnifiedSpace H R → Time → ℝ := fun p =>
    devBiasRawFixed x (pausedPath (p.1 (.swHostCells h)))
      (PathSample.hostSwRate (extractHyper p.1) h)
      (hyperFreeze Ph v p.1 (.xiHostOs h)) p.1 p.2
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) dep x
  have hraw_mono : ∀ p, Monotone (raw p) := fun p =>
    switchedCoxRaw_monotone (pausedPath_zero _) (pausedPath_monotone _)
      (PathSample.logNorm_pos _ _ _).le (fun _ => continuous_const) (fun _ => continuous_const)
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_eq : ∀ p, X p = if Tame (raw p) then raw p else fun _ => 0 := fun p => by
    dsimp only [X, raw]; rw [devBiasEp_freeze_eq_fixed hPh v dep x p.1 p.2]
    unfold devBiasEpFixed switchedCox
    by_cases ht : Tame (raw p)
    · rw [ite_eq_left ⟨ht, hraw_mono p⟩, ite_eq_left ht]; rfl
    · rw [ite_eq_right (fun h' => ht h'.1), ite_eq_right ht]
  have hX_rc : ∀ p t, ContinuousWithinAt (X p) (Set.Ici t) t := fun p t => by
    rw [hX_eq p]; split_ifs
    · exact devBiasRawFixed_rightContinuous x (pausedPath_zero _) (pausedPath_monotone _)
        (PathSample.logNorm_pos _ _ _).le _ p.1 p.2 t
    · exact continuousWithinAt_const
  have hX_m : ∀ s : Time, Measurable fun p : UnifiedSpace H R => X p s := fun s => by
    have heq : (fun p : UnifiedSpace H R => X p s)
        = fun p => if Tame (raw p) then raw p s else 0 := funext fun p => by
      rw [hX_eq p]; split_ifs <;> rfl
    rw [heq]
    exact (devBiasRawFreeze_measurable hPh v dep x s).ite
      (measurableSet_tame fun u => devBiasRawFreeze_measurable hPh v dep x u) measurable_const
  exact measurableSet_backlog_pos_random
    (fun p => switchedCox_monotone ..) (fun p => switchedCox_tame ..) hX_rc hX_m hτ_m

private theorem devBias_hyper_moments (x : Option (Fin R)) {xos z_os : ℝ} (hxos : xos ≤ z_os)
    (m : ℤ) :
    (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (devBiasLoadFixed x xos θ m) ∂hyperMeasure
        ≤ ENNReal.ofReal (devBiasLoadAt z_os))
      ∧ (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (2 * devBiasRateFixed x xos θ m 0) ∂hyperMeasure
        ≤ ENNReal.ofReal (devBiasRateAt z_os))
      ∧ (∫⁻ θ : HyperSpace H R, ENNReal.ofReal
          (2 * devBiasMeanFixed x θ m * devBiasLoadFixed x xos θ m) ∂hyperMeasure
        ≤ ENNReal.ofReal (2 * devBiasCvarAt z_os)) := by
  have hind : IndepFun (fun θ : HyperSpace H R => θ (.devBiasParam x 0 m))
      (fun θ : HyperSpace H R => θ (.devBiasParam x 1 m)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.devBiasParam x 0 m}) (T := {.devBiasParam x 1 m})
      (Set.disjoint_singleton.mpr fun h => by cases h)
      (f' := fun u => u ⟨.devBiasParam x 0 m, rfl⟩)
      (g' := fun w => w ⟨.devBiasParam x 1 m, rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
  have hload_le : ∀ θ : HyperSpace H R, devBiasLoadFixed x xos θ m
      ≤ (1 / 4) * Real.exp (-11 + (3 / 2) * z_os)
        * Real.exp ((2 / 5) * θ (.devBiasParam x 0 m)) := fun θ => by
    unfold devBiasLoadFixed
    calc (1 / 4) * sigmoid (-11 + (3 / 2) * xos + (2 / 5) * θ (.devBiasParam x 0 m))
        ≤ (1 / 4) * Real.exp (-11 + (3 / 2) * xos + (2 / 5) * θ (.devBiasParam x 0 m)) :=
          mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by norm_num)
      _ ≤ (1 / 4) * Real.exp (-11 + (3 / 2) * z_os + (2 / 5) * θ (.devBiasParam x 0 m)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = (1 / 4) * Real.exp (-11 + (3 / 2) * z_os)
          * Real.exp ((2 / 5) * θ (.devBiasParam x 0 m)) := by
          rw [mul_assoc, ← Real.exp_add]
  have hmean_eq : ∀ θ : HyperSpace H R, devBiasMeanFixed x θ m
      = 2 * Real.exp ((1 / 2) * θ (.devBiasParam x 1 m)) := fun θ => by
    unfold devBiasMeanFixed PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · calc ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (devBiasLoadFixed x xos θ m) ∂hyperMeasure
        ≤ ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 4) * Real.exp (-11 + (3 / 2) * z_os))
            * ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))) ∂hyperMeasure :=
          lintegral_mono fun θ => by
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hload_le θ)
      _ = ENNReal.ofReal ((1 / 4) * Real.exp (-11 + (3 / 2) * z_os))
            * ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devBiasParam x 0 m)) (2 / 5)]
      _ = ENNReal.ofReal (devBiasLoadAt z_os) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          unfold devBiasLoadAt; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have hpt : ∀ θ : HyperSpace H R, 2 * devBiasRateFixed x xos θ m 0
        ≤ (1 / 8) * Real.exp (-11 + (3 / 2) * z_os)
          * (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))
            * Real.exp ((-(1 / 2)) * θ (.devBiasParam x 1 m))) := fun θ => by
      unfold devBiasRateFixed
      rw [hmean_eq θ]
      have hpos : 0 < 2 * Real.exp ((1 / 2) * θ (.devBiasParam x 1 m)) := by positivity
      calc 2 * (devBiasLoadFixed x xos θ m
              / (2 * (2 * Real.exp ((1 / 2) * θ (.devBiasParam x 1 m)))))
          = devBiasLoadFixed x xos θ m
              * ((1 / 2) * Real.exp ((-(1 / 2)) * θ (.devBiasParam x 1 m))) := by
            rw [neg_mul, Real.exp_neg]; field_simp [hpos.ne']
        _ ≤ ((1 / 4) * Real.exp (-11 + (3 / 2) * z_os)
              * Real.exp ((2 / 5) * θ (.devBiasParam x 0 m)))
            * ((1 / 2) * Real.exp ((-(1 / 2)) * θ (.devBiasParam x 1 m))) :=
            mul_le_mul_of_nonneg_right (hload_le θ) (by positivity)
        _ = _ := by ring
    have hind_e : IndepFun
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))))
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((-(1 / 2)) * θ (.devBiasParam x 1 m))))
        hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.devBiasParam x 0 m}) (T := {.devBiasParam x 1 m})
        (Set.disjoint_singleton.mpr fun h => by cases h)
        (f' := fun u => ENNReal.ofReal (Real.exp ((2 / 5) * u ⟨.devBiasParam x 0 m, rfl⟩)))
        (g' := fun w => ENNReal.ofReal (Real.exp ((-(1 / 2)) * w ⟨.devBiasParam x 1 m, rfl⟩)))
        (fun _ => rfl) (fun _ => rfl)
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_pi_apply _))))
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_pi_apply _))))
    calc ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (2 * devBiasRateFixed x xos θ m 0) ∂hyperMeasure
        ≤ ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 8) * Real.exp (-11 + (3 / 2) * z_os))
            * (ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m)))
              * ENNReal.ofReal (Real.exp ((-(1 / 2)) * θ (.devBiasParam x 1 m)))) ∂hyperMeasure :=
          lintegral_mono fun θ => by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hpt θ)
      _ = ENNReal.ofReal ((1 / 8) * Real.exp (-11 + (3 / 2) * z_os))
            * (ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) ^ 2 / 2))
              * ENNReal.ofReal (Real.exp ((-(1 / 2) : ℝ) ^ 2 / 2))) := by
          have hm0 : Measurable fun θ : HyperSpace H R =>
              ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_pi_apply _)))
          have hm1 : Measurable fun θ : HyperSpace H R =>
              ENNReal.ofReal (Real.exp ((-(1 / 2)) * θ (.devBiasParam x 1 m))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_pi_apply _)))
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_of_indepFun hm0 hm1 hind_e,
            lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devBiasParam x 0 m)) (2 / 5),
            lintegral_exp_of_hasLaw_gaussian
              (hasLaw_hyperCoord_fp (.devBiasParam x 1 m)) (-(1 / 2))]
      _ = ENNReal.ofReal (devBiasRateAt z_os) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; unfold devBiasRateAt
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  · have hpt : ∀ θ : HyperSpace H R, 2 * devBiasMeanFixed x θ m * devBiasLoadFixed x xos θ m
        ≤ Real.exp (-11 + (3 / 2) * z_os)
          * (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))
            * Real.exp ((1 / 2) * θ (.devBiasParam x 1 m))) := fun θ => by
      rw [hmean_eq θ]
      calc 2 * (2 * Real.exp ((1 / 2) * θ (.devBiasParam x 1 m))) * devBiasLoadFixed x xos θ m
          ≤ 2 * (2 * Real.exp ((1 / 2) * θ (.devBiasParam x 1 m)))
            * ((1 / 4) * Real.exp (-11 + (3 / 2) * z_os)
              * Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))) :=
            mul_le_mul_of_nonneg_left (hload_le θ) (by positivity)
        _ = _ := by ring
    have hind_e : IndepFun
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))))
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((1 / 2) * θ (.devBiasParam x 1 m))))
        hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.devBiasParam x 0 m}) (T := {.devBiasParam x 1 m})
        (Set.disjoint_singleton.mpr fun h => by cases h)
        (f' := fun u => ENNReal.ofReal (Real.exp ((2 / 5) * u ⟨.devBiasParam x 0 m, rfl⟩)))
        (g' := fun w => ENNReal.ofReal (Real.exp ((1 / 2) * w ⟨.devBiasParam x 1 m, rfl⟩)))
        (fun _ => rfl) (fun _ => rfl)
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_pi_apply _))))
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_pi_apply _))))
    calc ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
            (2 * devBiasMeanFixed x θ m * devBiasLoadFixed x xos θ m) ∂hyperMeasure
        ≤ ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (-11 + (3 / 2) * z_os))
            * (ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m)))
              * ENNReal.ofReal (Real.exp ((1 / 2) * θ (.devBiasParam x 1 m)))) ∂hyperMeasure :=
          lintegral_mono fun θ => by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hpt θ)
      _ = ENNReal.ofReal (Real.exp (-11 + (3 / 2) * z_os))
            * (ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) ^ 2 / 2))
              * ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) ^ 2 / 2))) := by
          have hm0 : Measurable fun θ : HyperSpace H R =>
              ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_pi_apply _)))
          have hm1 : Measurable fun θ : HyperSpace H R =>
              ENNReal.ofReal (Real.exp ((1 / 2) * θ (.devBiasParam x 1 m))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_pi_apply _)))
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_of_indepFun hm0 hm1 hind_e,
            lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devBiasParam x 0 m)) (2 / 5),
            lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devBiasParam x 1 m)) (1 / 2)]
      _ = ENNReal.ofReal (2 * devBiasCvarAt z_os) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; unfold devBiasCvarAt
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- Measurability & right-continuity of macro-frozen `devBiasEp` at any fixed time. -/
private theorem devBiasEpFreeze_rc_and_meas {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R)) :
    (∀ (p : UnifiedSpace H R) (t : Time),
        ContinuousWithinAt (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1))
          (extractDyn p.2) dep x) (Set.Ici t) t)
      ∧ (∀ s : Time, Measurable fun p : UnifiedSpace H R =>
          PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) dep x s) := by
  classical
  set h := PathSample.devHost dep x
  let raw : UnifiedSpace H R → Time → ℝ := fun p =>
    devBiasRawFixed x (pausedPath (p.1 (.swHostCells h)))
      (PathSample.hostSwRate (extractHyper p.1) h)
      (hyperFreeze Ph v p.1 (.xiHostOs h)) p.1 p.2
  have hraw_mono : ∀ p, Monotone (raw p) := fun p =>
    switchedCoxRaw_monotone (pausedPath_zero _) (pausedPath_monotone _)
      (PathSample.logNorm_pos _ _ _).le (fun _ => continuous_const) (fun _ => continuous_const)
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_eq : ∀ p : UnifiedSpace H R,
      PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) dep x
        = if Tame (raw p) then raw p else fun _ => 0 := fun p => by
    rw [devBiasEp_freeze_eq_fixed hPh v dep x p.1 p.2]
    unfold devBiasEpFixed switchedCox
    by_cases ht : Tame (raw p)
    · rw [ite_eq_left ⟨ht, hraw_mono p⟩, ite_eq_left ht]; rfl
    · rw [ite_eq_right (fun h' => ht h'.1), ite_eq_right ht]
  refine ⟨fun p t => ?_, fun s => ?_⟩
  · rw [hX_eq p]; split_ifs
    · exact devBiasRawFixed_rightContinuous x (pausedPath_zero _) (pausedPath_monotone _)
        (PathSample.logNorm_pos _ _ _).le _ p.1 p.2 t
    · exact continuousWithinAt_const
  · have heq : (fun p : UnifiedSpace H R =>
          PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) dep x s)
        = fun p => if Tame (raw p) then raw p s else 0 := funext fun p => by
      rw [hX_eq p]; split_ifs <;> rfl
    rw [heq]
    exact (devBiasRawFreeze_measurable hPh v dep x s).ite
      (measurableSet_tame fun u => devBiasRawFreeze_measurable hPh v dep x u) measurable_const

/-- Core deterministic `(sw, lamSw, xos)` bounds for `devBiasEpFixed`:
increment mean, jump probability, no-load backlog tail, and positivity probability. -/
private theorem devBiasEpFixed_det_bounds (x : Option (Fin R)) {sw : Time → ℝ}
    (hsw0 : sw 0 = 0) (hswm : Monotone sw) (hswrc : ∀ u, ContinuousWithinAt sw (Set.Ici u) u)
    {lamSw xos z_os : ℝ} (hlam : 0 ≤ lamSw) (hxos : xos ≤ z_os) :
    (∀ {s t : Time}, s ≤ t →
        ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
            (devBiasEpFixed x sw lamSw xos p.1 p.2 t - devBiasEpFixed x sw lamSw xos p.1 p.2 s)
            ∂unifiedMeasure
          ≤ ENNReal.ofReal (devBiasLoadAt z_os * (t - s)))
      ∧ (∀ {s t : Time}, s ≤ t →
          unifiedMeasure {p : UnifiedSpace H R |
              devBiasEpFixed x sw lamSw xos p.1 p.2 s < devBiasEpFixed x sw lamSw xos p.1 p.2 t}
            ≤ ENNReal.ofReal (devBiasRateAt z_os * (t - s)))
      ∧ (∀ (t : Time) {W : ℝ}, 0 < W →
          unifiedMeasure {p : UnifiedSpace H R |
              W < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t}
            ≤ ENNReal.ofReal ((118 / 9) * devBiasCvarAt z_os / W))
      ∧ (∀ (t : Time) {W : ℝ}, 0 < W →
          unifiedMeasure {p : UnifiedSpace H R |
              0 < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t}
            ≤ ENNReal.ofReal (devBiasPosProbAt z_os W)) := by
  have hlaw0 : ∀ m : ℤ, HasLaw (fun ω : DynSpace H R => ω (.devBiasCells x 0 m))
      (cellsLaw 1 unitExp) dynMeasure := fun m => hasLaw_dynCoord_fp (.devBiasCells x 0 m)
  have hlaw1 : ∀ m : ℤ, HasLaw (fun ω : DynSpace H R => ω (.devBiasCells x 1 m))
      (cellsLaw 1 unitExp) dynMeasure := fun m => hasLaw_dynCoord_fp (.devBiasCells x 1 m)
  have hind_cells : iIndepFun (fun (k : Fin 2 × ℤ) (ω : DynSpace H R) =>
      if k.1 = 0 then ω (.devBiasCells x 0 k.2) else ω (.devBiasCells x 1 k.2)) dynMeasure := by
    let g : Fin 2 × ℤ → DynCoord H R := fun k => .devBiasCells x k.1 k.2
    have hg_inj : Function.Injective g := by
      rintro ⟨a₁, m₁⟩ ⟨a₂, m₂⟩ h; cases h; rfl
    have hpre := (iIndepFun_dynCoords_fp (H := H) (R := R)).precomp hg_inj
    have heq : (fun (k : Fin 2 × ℤ) (ω : DynSpace H R) =>
          if k.1 = 0 then ω (.devBiasCells x 0 k.2) else ω (.devBiasCells x 1 k.2))
        = fun k ω => ω (g k) := by
      funext ⟨ph, m⟩ ω; fin_cases ph
      · simp only [Fin.zero_eta, ↓reduceIte, g]
      · change (if (1 : Fin 2) = 0 then _ else _) = _; rw [ite_eq_right (by decide)]; rfl
    rw [heq]; exact hpre
  have hrate_nn : ∀ (θ : HyperSpace H R) (m : ℤ) (u : Time), 0 ≤ devBiasRateFixed x xos θ m u :=
    fun θ m _ => by
      unfold devBiasRateFixed devBiasLoadFixed devBiasMeanFixed
      exact div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le)
  have hmean_nn : ∀ (θ : HyperSpace H R) (m : ℤ), 0 ≤ devBiasMeanFixed x θ m := fun θ m =>
    (PathSample.logNorm_pos _ _ _).le
  have hload_nn : ∀ (θ : HyperSpace H R) (m : ℤ), 0 ≤ devBiasLoadFixed x xos θ m := fun θ m =>
    mul_nonneg (by norm_num) (sigmoid_pos _).le
  have hload4 : ∀ (θ : HyperSpace H R) (m : ℤ) (u : Time),
      devBiasMeanFixed x θ m * devBiasRateFixed x xos θ m u
      + devBiasMeanFixed x θ m * devBiasRateFixed x xos θ m u ≤ 1 / 4 := fun θ m _ => by
    unfold devBiasRateFixed
    have hmp : 0 < devBiasMeanFixed x θ m := PathSample.logNorm_pos _ _ _
    have heq : devBiasMeanFixed x θ m * (devBiasLoadFixed x xos θ m / (2 * devBiasMeanFixed x θ m))
        + devBiasMeanFixed x θ m * (devBiasLoadFixed x xos θ m / (2 * devBiasMeanFixed x θ m))
        = devBiasLoadFixed x xos θ m := by field_simp [hmp.ne']; ring
    rw [heq]; unfold devBiasLoadFixed
    have hsig : sigmoid (-11 + (3 / 2) * xos + (2 / 5) * θ (.devBiasParam x 0 m)) < 1 :=
      sigmoid_lt_one _
    linarith
  have hpart1 : ∀ {s t : Time}, s ≤ t →
      ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
          (devBiasEpFixed x sw lamSw xos p.1 p.2 t - devBiasEpFixed x sw lamSw xos p.1 p.2 s)
          ∂unifiedMeasure
        ≤ ENNReal.ofReal (devBiasLoadAt z_os * (t - s)) := fun {s t} hst => by
    have hm_sub : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal
        (devBiasEpFixed x sw lamSw xos p.1 p.2 t - devBiasEpFixed x sw lamSw xos p.1 p.2 s) :=
      ENNReal.measurable_ofReal.comp
        ((devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos t).sub
          (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos s))
    unfold unifiedMeasure
    rw [lintegral_prod _ hm_sub.aemeasurable]
    let S := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
    let dur : ℤ → ℝ := fun m => ∫ u in s..t, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0
    have hdur_nn : ∀ m, 0 ≤ dur m := fun m =>
      intervalIntegral.integral_nonneg hst fun u _ => by split_ifs <;> norm_num
    have hinner : ∀ θ : HyperSpace H R,
        ∫⁻ ω : DynSpace H R, ENNReal.ofReal
            (devBiasEpFixed x sw lamSw xos θ ω t - devBiasEpFixed x sw lamSw xos θ ω s)
            ∂dynMeasure
          ≤ ∑ m ∈ S, ENNReal.ofReal (dur m) * ENNReal.ofReal (devBiasLoadFixed x xos θ m) :=
      fun θ => by
        have hs := switchedCox_sub_lintegral_le (μΩ := dynMeasure (H := H) (R := R))
          (rate₁ := devBiasRateFixed x xos θ) (rate₂ := devBiasRateFixed x xos θ)
          hsw0 hswm hlam (fun _ => continuous_const) (fun _ => continuous_const)
          (hrate_nn θ) (hrate_nn θ) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
          (hmean_nn θ) (hmean_nn θ)
          (cell₁ := fun ω m => ω (.devBiasCells x 0 m))
          (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
          hlaw0 hlaw1 hst
        refine hs.trans_eq ?_
        have hsum_eq : (∑ m ∈ S, (devBiasMeanFixed x θ m
              * (regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m t
                - regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m s)
            + devBiasMeanFixed x θ m
              * (regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m t
                - regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m s)))
            = ∑ m ∈ S, dur m * devBiasLoadFixed x xos θ m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [regimeCumIntensity_const_sub hswm hlam (devBiasRateFixed x xos θ) m
            (devBiasRateFixed x xos θ m 0) (fun _ => rfl) (hrate_nn θ m 0)]
          unfold devBiasRateFixed
          have hmp : 0 < devBiasMeanFixed x θ m := PathSample.logNorm_pos _ _ _
          dsimp only [dur]; field_simp [hmp.ne']; ring
        rw [hsum_eq,
          ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (hdur_nn m) (hload_nn θ m))]
        exact Finset.sum_congr rfl fun m _ => ENNReal.ofReal_mul (hdur_nn m)
    have hm_load : ∀ m, Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (dur m) * ENNReal.ofReal (devBiasLoadFixed x xos θ m) := fun m => by
      unfold devBiasLoadFixed sigmoid
      have h0 : Measurable fun θ : HyperSpace H R => θ (.devBiasParam x 0 m) :=
        measurable_pi_apply _
      exact measurable_const.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
    calc ∫⁻ θ : HyperSpace H R, _ ∂hyperMeasure
        ≤ ∫⁻ θ : HyperSpace H R, ∑ m ∈ S,
            ENNReal.ofReal (dur m) * ENNReal.ofReal (devBiasLoadFixed x xos θ m) ∂hyperMeasure :=
          lintegral_mono hinner
      _ = ∑ m ∈ S, ENNReal.ofReal (dur m)
            * ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (devBiasLoadFixed x xos θ m) ∂hyperMeasure := by
          rw [lintegral_finset_sum_tail _ _ _ fun m _ => hm_load m]
          refine Finset.sum_congr rfl fun m _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑ m ∈ S, ENNReal.ofReal (dur m) * ENNReal.ofReal (devBiasLoadAt z_os) :=
          Finset.sum_le_sum fun m _ => mul_le_mul' le_rfl (devBias_hyper_moments x hxos m).1
      _ = ENNReal.ofReal (devBiasLoadAt z_os * (t - s)) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun m _ => hdur_nn m),
            sum_regimeDur_eq_sub hswm hlam hst, ← ENNReal.ofReal_mul (sub_nonneg.mpr hst), mul_comm]
  have hpart2 : ∀ {s t : Time}, s ≤ t →
      unifiedMeasure {p : UnifiedSpace H R |
          devBiasEpFixed x sw lamSw xos p.1 p.2 s < devBiasEpFixed x sw lamSw xos p.1 p.2 t}
        ≤ ENNReal.ofReal (devBiasRateAt z_os * (t - s)) := fun {s t} hst => by
    have hms : MeasurableSet {p : UnifiedSpace H R |
        devBiasEpFixed x sw lamSw xos p.1 p.2 s < devBiasEpFixed x sw lamSw xos p.1 p.2 t} :=
      measurableSet_lt (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos s)
        (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos t)
    unfold unifiedMeasure
    rw [Measure.prod_apply hms]
    let S := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
    let dur : ℤ → ℝ := fun m => ∫ u in s..t, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0
    have hdur_nn : ∀ m, 0 ≤ dur m := fun m =>
      intervalIntegral.integral_nonneg hst fun u _ => by split_ifs <;> norm_num
    have hinner : ∀ θ : HyperSpace H R,
        dynMeasure (Prod.mk θ ⁻¹' {p : UnifiedSpace H R |
            devBiasEpFixed x sw lamSw xos p.1 p.2 s < devBiasEpFixed x sw lamSw xos p.1 p.2 t})
          ≤ ∑ m ∈ S, ENNReal.ofReal (dur m)
            * ENNReal.ofReal (2 * devBiasRateFixed x xos θ m 0) := fun θ => by
      have hj := switchedCox_jump_prob_le (μΩ := dynMeasure (H := H) (R := R))
        (rate₁ := devBiasRateFixed x xos θ) (rate₂ := devBiasRateFixed x xos θ)
        hsw0 hswm hlam (fun _ => continuous_const) (fun _ => continuous_const)
        (hrate_nn θ) (hrate_nn θ) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
        (hmean_nn θ) (hmean_nn θ)
        (cell₁ := fun ω m => ω (.devBiasCells x 0 m))
        (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
        hlaw0 hlaw1 hst
      refine hj.trans_eq ?_
      have hsum_eq : (∑ m ∈ S,
            ((regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m t
              - regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m s)
            + (regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m t
              - regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m s)))
          = ∑ m ∈ S, dur m * (2 * devBiasRateFixed x xos θ m 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [regimeCumIntensity_const_sub hswm hlam (devBiasRateFixed x xos θ) m
          (devBiasRateFixed x xos θ m 0) (fun _ => rfl) (hrate_nn θ m 0)]
        dsimp only [dur]; ring
      rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg (fun m _ =>
        mul_nonneg (hdur_nn m) (mul_nonneg zero_le_two (hrate_nn θ m 0)))]
      exact Finset.sum_congr rfl fun m _ => ENNReal.ofReal_mul (hdur_nn m)
    have hm_rt : ∀ m, Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (dur m) * ENNReal.ofReal (2 * devBiasRateFixed x xos θ m 0) := fun m => by
      unfold devBiasRateFixed devBiasLoadFixed devBiasMeanFixed PathSample.logNorm sigmoid
      have h0 : Measurable fun θ : HyperSpace H R => θ (.devBiasParam x 0 m) :=
        measurable_pi_apply _
      have h1 : Measurable fun θ : HyperSpace H R => θ (.devBiasParam x 1 m) :=
        measurable_pi_apply _
      exact measurable_const.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
    calc ∫⁻ θ : HyperSpace H R, _ ∂hyperMeasure
        ≤ ∫⁻ θ : HyperSpace H R, ∑ m ∈ S,
            ENNReal.ofReal (dur m) * ENNReal.ofReal (2 * devBiasRateFixed x xos θ m 0)
            ∂hyperMeasure := lintegral_mono hinner
      _ = ∑ m ∈ S, ENNReal.ofReal (dur m) * ∫⁻ θ : HyperSpace H R,
            ENNReal.ofReal (2 * devBiasRateFixed x xos θ m 0) ∂hyperMeasure := by
          rw [lintegral_finset_sum_tail _ _ _ fun m _ => hm_rt m]
          refine Finset.sum_congr rfl fun m _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑ m ∈ S, ENNReal.ofReal (dur m) * ENNReal.ofReal (devBiasRateAt z_os) :=
          Finset.sum_le_sum fun m _ => mul_le_mul' le_rfl (devBias_hyper_moments x hxos m).2.1
      _ = ENNReal.ofReal (devBiasRateAt z_os * (t - s)) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun m _ => hdur_nn m),
            sum_regimeDur_eq_sub hswm hlam hst, ← ENNReal.ofReal_mul (sub_nonneg.mpr hst), mul_comm]
  have hpart3 : ∀ (t : Time) {W : ℝ}, 0 < W →
      unifiedMeasure {p : UnifiedSpace H R |
          W < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t}
        ≤ ENNReal.ofReal ((118 / 9) * devBiasCvarAt z_os / W) := fun t {W} hW => by
    have hms : MeasurableSet {p : UnifiedSpace H R |
        W < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t} :=
      measurableSet_devBiasEpFixed_backlog_gt x hsw0 hswm hswrc hlam xos t hW
    unfold unifiedMeasure
    rw [Measure.prod_apply hms]
    let Ivar : HyperSpace H R → Time → Time → ℝ := fun θ a b =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (2 * devBiasMeanFixed x θ m * devBiasLoadFixed x xos θ m)
          * (∫ u in a..b, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0)
    have hIvar_m : ∀ {a b : Time}, a ≤ b →
        Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Ivar θ a b) := fun {a b} hab => by
      have hm_t : ∀ m, Measurable fun θ : HyperSpace H R =>
          (2 * devBiasMeanFixed x θ m * devBiasLoadFixed x xos θ m)
            * (∫ u in a..b, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) := fun m => by
        unfold devBiasMeanFixed devBiasLoadFixed PathSample.logNorm sigmoid
        have h0 : Measurable fun θ : HyperSpace H R => θ (.devBiasParam x 0 m) :=
          measurable_pi_apply _
        have h1 : Measurable fun θ : HyperSpace H R => θ (.devBiasParam x 1 m) :=
          measurable_pi_apply _
        fun_prop
      exact ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun m _ => hm_t m)
    have hIvar_int : ∀ {a b : Time}, a ≤ b →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Ivar θ a b) ∂hyperMeasure
          ≤ ENNReal.ofReal (2 * devBiasCvarAt z_os * (b - a)) := fun {a b} hab => by
      let S := Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b)
      let dur : ℤ → ℝ := fun m => ∫ u in a..b, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0
      have hdur_nn : ∀ m, 0 ≤ dur m := fun m =>
        intervalIntegral.integral_nonneg hab fun u _ => by split_ifs <;> norm_num
      have hpt : ∀ θ : HyperSpace H R, ENNReal.ofReal (Ivar θ a b)
          = ∑ m ∈ S, ENNReal.ofReal (dur m)
            * ENNReal.ofReal (2 * devBiasMeanFixed x θ m * devBiasLoadFixed x xos θ m) :=
        fun θ => by
          dsimp only [Ivar]
          have hnn : ∀ m ∈ S, 0 ≤ (2 * devBiasMeanFixed x θ m * devBiasLoadFixed x xos θ m)
              * dur m := fun m _ =>
            mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hmean_nn θ m)) (hload_nn θ m))
              (hdur_nn m)
          rw [ENNReal.ofReal_sum_of_nonneg hnn]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← ENNReal.ofReal_mul (hdur_nn m)]; congr 1; ring
      simp_rw [hpt]
      have hm_s : ∀ m, Measurable fun θ : HyperSpace H R => ENNReal.ofReal (dur m)
          * ENNReal.ofReal (2 * devBiasMeanFixed x θ m * devBiasLoadFixed x xos θ m) := fun m => by
        unfold devBiasMeanFixed devBiasLoadFixed PathSample.logNorm sigmoid
        have h0 : Measurable fun θ : HyperSpace H R => θ (.devBiasParam x 0 m) :=
          measurable_pi_apply _
        have h1 : Measurable fun θ : HyperSpace H R => θ (.devBiasParam x 1 m) :=
          measurable_pi_apply _
        exact measurable_const.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
      rw [lintegral_finset_sum_tail _ _ _ fun m _ => hm_s m]
      calc ∑ m ∈ S, ∫⁻ θ : HyperSpace H R, _ ∂hyperMeasure
          = ∑ m ∈ S, ENNReal.ofReal (dur m) * ∫⁻ θ : HyperSpace H R,
              ENNReal.ofReal (2 * devBiasMeanFixed x θ m * devBiasLoadFixed x xos θ m)
              ∂hyperMeasure :=
            Finset.sum_congr rfl fun m _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∑ m ∈ S, ENNReal.ofReal (dur m) * ENNReal.ofReal (2 * devBiasCvarAt z_os) :=
            Finset.sum_le_sum fun m _ => mul_le_mul' le_rfl (devBias_hyper_moments x hxos m).2.2
        _ = ENNReal.ofReal (2 * devBiasCvarAt z_os * (b - a)) := by
            rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun m _ => hdur_nn m),
              sum_regimeDur_eq_sub hswm hlam hab, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
              mul_comm]
    have hinner : ∀ θ : HyperSpace H R,
        dynMeasure (Prod.mk θ ⁻¹' {p : UnifiedSpace H R |
            W < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t})
          ≤ ENNReal.ofReal ((16 / 9) / W ^ 2) * ENNReal.ofReal (Ivar θ (t - W) t)
            + ∑' k : ℕ, ENNReal.ofReal (1 / (((2 : ℝ) ^ k / 2 + 1) * W) ^ 2)
              * ENNReal.ofReal (Ivar θ (t - 2 ^ (k + 1) * W) t) := fun θ => by
      have hd := switchedCox_backlog_gt_dyadic_noLoad_le (μΩ := dynMeasure (H := H) (R := R))
        (rate₁ := devBiasRateFixed x xos θ) (rate₂ := devBiasRateFixed x xos θ)
        hsw0 hswm hlam (fun _ => continuous_const) (fun _ => continuous_const)
        (hrate_nn θ) (hrate_nn θ) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
        (hmean_nn θ) (hmean_nn θ)
        (cell₁ := fun ω m => ω (.devBiasCells x 0 m))
        (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
        hind_cells hlaw0 hlaw1 (hload4 θ) (t := t) hW
      have hIv_eq : ∀ a b : Time,
          (∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
            (2 * devBiasMeanFixed x θ m ^ 2
                * (regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m b
                  - regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m a)
              + 2 * devBiasMeanFixed x θ m ^ 2
                * (regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m b
                  - regimeCumIntensity sw lamSw (devBiasRateFixed x xos θ) m a)))
          = Ivar θ a b := fun a b => by
        dsimp only [Ivar]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [regimeCumIntensity_const_sub hswm hlam (devBiasRateFixed x xos θ) m
          (devBiasRateFixed x xos θ m 0) (fun _ => rfl) (hrate_nn θ m 0)]
        unfold devBiasRateFixed
        have hmp : 0 < devBiasMeanFixed x θ m := PathSample.logNorm_pos _ _ _
        field_simp [hmp.ne']; ring
      refine hd.trans_eq ?_
      dsimp only
      rw [hIv_eq (t - W) t]
      congr 1
      · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      · refine tsum_congr fun k => ?_
        rw [hIv_eq (t - 2 ^ (k + 1) * W) t, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    have hm1 : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal ((16 / 9) / W ^ 2) * ENNReal.ofReal (Ivar θ (t - W) t) :=
      measurable_const.mul (hIvar_m (sub_le_self t hW.le))
    have hm2 : ∀ k : ℕ, Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (1 / (((2 : ℝ) ^ k / 2 + 1) * W) ^ 2)
          * ENNReal.ofReal (Ivar θ (t - 2 ^ (k + 1) * W) t) := fun k =>
      measurable_const.mul (hIvar_m (sub_le_self t
        (mul_nonneg (pow_nonneg zero_le_two (k + 1)) hW.le)))
    calc ∫⁻ θ : HyperSpace H R, _ ∂hyperMeasure
        ≤ ∫⁻ θ : HyperSpace H R,
            (ENNReal.ofReal ((16 / 9) / W ^ 2) * ENNReal.ofReal (Ivar θ (t - W) t)
              + ∑' k : ℕ, ENNReal.ofReal (1 / (((2 : ℝ) ^ k / 2 + 1) * W) ^ 2)
                * ENNReal.ofReal (Ivar θ (t - 2 ^ (k + 1) * W) t)) ∂hyperMeasure :=
          lintegral_mono hinner
      _ = ENNReal.ofReal ((16 / 9) / W ^ 2)
            * (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Ivar θ (t - W) t) ∂hyperMeasure)
          + ∑' k : ℕ, ENNReal.ofReal (1 / (((2 : ℝ) ^ k / 2 + 1) * W) ^ 2)
            * (∫⁻ θ : HyperSpace H R,
                ENNReal.ofReal (Ivar θ (t - 2 ^ (k + 1) * W) t) ∂hyperMeasure) := by
          rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_tsum fun k => (hm2 k).aemeasurable]
          congr 1; refine tsum_congr fun k => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((32 / 9) * devBiasCvarAt z_os / W)
          + ENNReal.ofReal ((86 / 9) * devBiasCvarAt z_os / W) := by
          refine add_le_add ?_ ?_
          · calc ENNReal.ofReal ((16 / 9) / W ^ 2) * _
                ≤ ENNReal.ofReal ((16 / 9) / W ^ 2)
                  * ENNReal.ofReal (2 * devBiasCvarAt z_os * (t - (t - W))) :=
                  mul_le_mul' le_rfl (hIvar_int (sub_le_self t hW.le))
              _ = ENNReal.ofReal ((32 / 9) * devBiasCvarAt z_os / W) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hW.ne']; ring
          · have htk : ∀ k : ℕ, ENNReal.ofReal (1 / (((2 : ℝ) ^ k / 2 + 1) * W) ^ 2)
                * (∫⁻ θ : HyperSpace H R,
                    ENNReal.ofReal (Ivar θ (t - 2 ^ (k + 1) * W) t) ∂hyperMeasure)
                ≤ ENNReal.ofReal (2 * devBiasCvarAt z_os / W)
                  * ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2) := fun k => by
              have hle_t : t - 2 ^ (k + 1) * W ≤ t :=
                sub_le_self t (mul_nonneg (pow_nonneg zero_le_two (k + 1)) hW.le)
              calc _ ≤ ENNReal.ofReal (1 / (((2 : ℝ) ^ k / 2 + 1) * W) ^ 2)
                    * ENNReal.ofReal (2 * devBiasCvarAt z_os * (t - (t - 2 ^ (k + 1) * W))) :=
                    mul_le_mul' le_rfl (hIvar_int hle_t)
                _ = ENNReal.ofReal (2 * devBiasCvarAt z_os / W)
                    * ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2) := by
                    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
                      (div_nonneg (mul_nonneg zero_le_two (devBiasCvarAt_pos z_os).le) hW.le)]
                    congr 1; field_simp [hW.ne']; ring
            calc ∑' k : ℕ, _
                ≤ ENNReal.ofReal (2 * devBiasCvarAt z_os / W)
                    * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2) := by
                  rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum htk
              _ ≤ ENNReal.ofReal (2 * devBiasCvarAt z_os / W) * ENNReal.ofReal (43 / 9) :=
                  mul_le_mul' le_rfl tsum_dyadic_chebyshev_le
              _ = ENNReal.ofReal ((86 / 9) * devBiasCvarAt z_os / W) := by
                  rw [← ENNReal.ofReal_mul
                    (div_nonneg (mul_nonneg zero_le_two (devBiasCvarAt_pos z_os).le) hW.le)]
                  congr 1; ring
      _ = ENNReal.ofReal ((118 / 9) * devBiasCvarAt z_os / W) := by
          rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (by norm_num)
                (devBiasCvarAt_pos z_os).le) hW.le)
              (div_nonneg (mul_nonneg (by norm_num) (devBiasCvarAt_pos z_os).le) hW.le)]
          congr 1; ring
  have hpart4 : ∀ (t : Time) {W : ℝ}, 0 < W →
      unifiedMeasure {p : UnifiedSpace H R |
          0 < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t}
        ≤ ENNReal.ofReal (devBiasPosProbAt z_os W) := fun t {W} hW => by
    have hcov : {p : UnifiedSpace H R | 0 < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) t}
        ⊆ {p : UnifiedSpace H R |
            devBiasEpFixed x sw lamSw xos p.1 p.2 (t - W)
              < devBiasEpFixed x sw lamSw xos p.1 p.2 t}
          ∪ {p : UnifiedSpace H R |
            W < backlog (devBiasEpFixed x sw lamSw xos p.1 p.2) (t - W)} := by
      intro p hpos
      rcases backlog_pos_imp_work_or_past (switchedCox_tame ..) (switchedCox_monotone ..)
          t W hpos with hw | hp
      · left
        change 0 < devBiasEpFixed x sw lamSw xos p.1 p.2 t
          - devBiasEpFixed x sw lamSw xos p.1 p.2 (t - W) at hw
        change _ < _; linarith
      · exact Or.inr hp
    calc unifiedMeasure _
        ≤ unifiedMeasure _ + unifiedMeasure _ := (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (devBiasRateAt z_os * (t - (t - W)))
          + ENNReal.ofReal ((118 / 9) * devBiasCvarAt z_os / W) :=
          add_le_add (hpart2 (sub_le_self t hW.le)) (hpart3 (t - W) hW)
      _ = ENNReal.ofReal (devBiasPosProbAt z_os W) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (devBiasRateAt_pos z_os).le (by linarith))
            (div_nonneg (mul_nonneg (by norm_num) (devBiasCvarAt_pos z_os).le) hW.le)]
          unfold devBiasPosProbAt; congr 1; ring
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- Predicate identifying coordinates NOT belonging to `devBiasParam x _ _` (frozen in `devBiasEp`).
-/
def isNonDevBiasHyperCoord (x : Option (Fin R)) : HyperCoord H R → Prop
  | .devBiasParam x' _ _ => x' ≠ x
  | _ => True

/-- Predicate identifying coordinates NOT belonging to `devBiasCells x _ _` (frozen in `devBiasEp`).
-/
def isNonDevBiasDynCoord (x : Option (Fin R)) : DynCoord H R → Prop
  | .devBiasCells x' _ _ => x' ≠ x
  | _ => True

/-- **Fixed-`ξ_os ≤ z_os` single-point positivity bound for `devBiasEp`** at ANY
`devBias`-independent measurable random time `τ p`. -/
theorem unified_devBiasEp_backlog_pos_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os W_bias : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    (hW : 0 < W_bias)
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_indep : ∀ p₁ p₂, (∀ c, isNonDevBiasHyperCoord x c → p₁.1 c = p₂.1 c) →
      (∀ d, isNonDevBiasDynCoord x d → p₁.2 d = p₂.2 d) → τ p₁ = τ p₂) :
    unifiedMeasure {p : UnifiedSpace H R |
        0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
          dep x) (τ p)}
      ≤ ENNReal.ofReal (devBiasPosProbAt z_os W_bias) := by
  classical
  set h := PathSample.devHost dep x
  let α := {q : (Time → ℝ) × ℝ × ℝ × Time //
    q.1 0 = 0 ∧ Monotone q.1 ∧ (∀ u, ContinuousWithinAt q.1 (Set.Ici u) u)
      ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≤ z_os}
  let τ' : UnifiedSpace H R → α := fun p =>
    ⟨(pausedPath (p.1 (.swHostCells h)), PathSample.hostSwRate (extractHyper p.1) h,
      hyperFreeze Ph v p.1 (.xiHostOs h), τ p),
      pausedPath_zero _, pausedPath_monotone _, pausedPath_rightContinuous _,
      (PathSample.logNorm_pos _ _ _).le, by rw [hyperFreeze_pos hPh_os]; exact hv_os⟩
  let F : UnifiedSpace H R → α → ℝ≥0∞ := fun p a =>
    Set.indicator {p' : UnifiedSpace H R |
      0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2) a.1.2.2.2} 1 p
  have hE_m : MeasurableSet {p : UnifiedSpace H R |
      0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
        dep x) (τ p)} := measurableSet_devBiasEp_freeze_backlog_pos hPh v dep x hτ_m
  have hmeas_eq : unifiedMeasure {p : UnifiedSpace H R |
        0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
          dep x) (τ p)}
      = ∫⁻ p : UnifiedSpace H R, F p (τ' p) ∂unifiedMeasure := by
    rw [← lintegral_indicator_one hE_m]
    refine lintegral_congr fun p => ?_
    have heq := devBiasEp_freeze_eq_fixed hPh v dep x p.1 p.2
    dsimp only [F, τ']
    by_cases hp : 0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1))
        (extractDyn p.2) dep x) (τ p)
    · have hp' : 0 < backlog (devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
          (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
          p.1 p.2) (τ p) := by simpa only [heq] using hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
    · have hp' : ¬ 0 < backlog (devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
          (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
          p.1 p.2) (τ p) := by simpa only [heq] using hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
  rw [hmeas_eq]
  refine lintegral_unified_split_frozen_le (isNonDevBiasHyperCoord x) (isNonDevBiasDynCoord x)
    (τ := τ') (F := F)
    (fun p₁ p₂ hH hD => Subtype.ext <| by
      have hsw : p₁.1 (.swHostCells h) = p₂.1 (.swHostCells h) := hH _ trivial
      have hrt : p₁.1 (.swHostRateG h) = p₂.1 (.swHostRateG h) := hH _ trivial
      have hlam : PathSample.hostSwRate (extractHyper p₁.1) h
          = PathSample.hostSwRate (extractHyper p₂.1) h := by
        unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only; rw [hrt]
      have hxos : hyperFreeze Ph v p₁.1 (.xiHostOs h) = hyperFreeze Ph v p₂.1 (.xiHostOs h) := by
        rw [hyperFreeze_pos hPh_os, hyperFreeze_pos hPh_os]
      dsimp only [τ']; rw [hsw, hlam, hxos, hτ_indep p₁ p₂ hH hD])
    (fun p₁ p₂ a hH hD => by
      have hp : ∀ k m, p₁.1 (.devBiasParam x k m) = p₂.1 (.devBiasParam x k m) := fun k m =>
        hH (.devBiasParam x k m) (by intro h'; exact h' rfl)
      have hc : ∀ idx m, p₁.2 (.devBiasCells x idx m) = p₂.2 (.devBiasCells x idx m) := fun idx m =>
        hD (.devBiasCells x idx m) (by intro h'; exact h' rfl)
      have hdb : devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2
          = devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2 := by
        unfold devBiasEpFixed devBiasRateFixed devBiasLoadFixed devBiasMeanFixed
        simp_rw [hp, hc]
      dsimp only [F]
      have hiff : (0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2) a.1.2.2.2)
          ↔ (0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2) a.1.2.2.2) := by
        rw [hdb]
      by_cases h1 : 0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2) a.1.2.2.2
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]; rfl
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)])
    (fun a => ?_)
  obtain ⟨⟨sw, lamSw, xos, t⟩, hsw0, hswm, hswrc, hlam, hxos⟩ := a
  have hms : MeasurableSet {p' : UnifiedSpace H R |
      0 < backlog (devBiasEpFixed x sw lamSw xos p'.1 p'.2) t} :=
    measurableSet_devBiasEpFixed_backlog_pos x hsw0 hswm hswrc hlam xos t
  dsimp only [F]
  rw [lintegral_indicator_one hms]
  exact (devBiasEpFixed_det_bounds (H := H) x hsw0 hswm hswrc hlam hxos).2.2.2 t hW

/-- **Fixed-`ξ_os ≤ z_os` chunk positivity bound for `devBiasEp`** on ANY `devBias`-independent
measurable interval `[T_lo p, T_hi p]` of span `≤ L` (using `backlog_pos_on_Icc_imp`). -/
theorem unified_devBiasEp_chunk_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os W_bias L : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    (hW : 0 < W_bias) (hL : 0 ≤ L)
    {T_lo T_hi : UnifiedSpace H R → Time} (hlo_m : Measurable T_lo) (hhi_m : Measurable T_hi)
    (hlo_indep : ∀ p₁ p₂, (∀ c, isNonDevBiasHyperCoord x c → p₁.1 c = p₂.1 c) →
      (∀ d, isNonDevBiasDynCoord x d → p₁.2 d = p₂.2 d) → T_lo p₁ = T_lo p₂)
    (hhi_indep : ∀ p₁ p₂, (∀ c, isNonDevBiasHyperCoord x c → p₁.1 c = p₂.1 c) →
      (∀ d, isNonDevBiasDynCoord x d → p₁.2 d = p₂.2 d) → T_hi p₁ = T_hi p₂) :
    unifiedMeasure {p : UnifiedSpace H R |
        T_lo p ≤ T_hi p ∧ T_hi p - T_lo p ≤ L
        ∧ ∃ t ∈ Set.Icc (T_lo p) (T_hi p),
            0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) dep x) t}
      ≤ ENNReal.ofReal (devBiasPosProbAt z_os W_bias + devBiasRateAt z_os * L) := by
  classical
  set h := PathSample.devHost dep x
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) dep x
  let T_hi' : UnifiedSpace H R → Time := fun p => min (max (T_lo p) (T_hi p)) (T_lo p + L)
  have hhi'_m : Measurable T_hi' := (hlo_m.max hhi_m).min (hlo_m.add measurable_const)
  let E_cov : Set (UnifiedSpace H R) :=
    {p | 0 < backlog (X p) (T_lo p)} ∪ {p | X p (T_lo p) < X p (T_hi' p)}
  have hsub : {p : UnifiedSpace H R |
        T_lo p ≤ T_hi p ∧ T_hi p - T_lo p ≤ L
        ∧ ∃ t ∈ Set.Icc (T_lo p) (T_hi p), 0 < backlog (X p) t} ⊆ E_cov := by
    intro p ⟨hlo_hi, hspan, t, ⟨ht1, ht2⟩, hpos⟩
    have hhi_eq : T_hi' p = T_hi p := by
      dsimp only [T_hi']; rw [max_eq_right hlo_hi, min_eq_left (by linarith)]
    rcases backlog_pos_on_Icc_imp (switchedCox_monotone ..)
        (fun s => isBacklog_backlog (switchedCox_tame ..) (switchedCox_monotone ..) s)
        ht1 ht2 hpos with h0 | hinc
    · exact Or.inl h0
    · right
      change 0 < X p (T_hi p) - X p (T_lo p) at hinc
      change X p (T_lo p) < X p (T_hi' p); rw [hhi_eq]; linarith
  have hE_m : MeasurableSet E_cov := by
    obtain ⟨hrc, hxm⟩ := devBiasEpFreeze_rc_and_meas hPh v dep x
    exact (measurableSet_devBiasEp_freeze_backlog_pos hPh v dep x hlo_m).union
      (measurableSet_lt (measurable_rightCont_comp hrc hxm hlo_m)
        (measurable_rightCont_comp hrc hxm hhi'_m))
  let α := {q : (Time → ℝ) × ℝ × ℝ × Time × Time //
    q.1 0 = 0 ∧ Monotone q.1 ∧ (∀ u, ContinuousWithinAt q.1 (Set.Ici u) u)
      ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≤ z_os ∧ q.2.2.2.1 ≤ q.2.2.2.2 ∧ q.2.2.2.2 - q.2.2.2.1 ≤ L}
  let τ' : UnifiedSpace H R → α := fun p =>
    ⟨(pausedPath (p.1 (.swHostCells h)), PathSample.hostSwRate (extractHyper p.1) h,
      hyperFreeze Ph v p.1 (.xiHostOs h), T_lo p, T_hi' p),
      pausedPath_zero _, pausedPath_monotone _, pausedPath_rightContinuous _,
      (PathSample.logNorm_pos _ _ _).le, by rw [hyperFreeze_pos hPh_os]; exact hv_os,
      le_min (le_max_left _ _) (by linarith),
      by linarith [min_le_right (max (T_lo p) (T_hi p)) (T_lo p + L)]⟩
  let F : UnifiedSpace H R → α → ℝ≥0∞ := fun p a =>
    Set.indicator ({p' : UnifiedSpace H R |
        0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2) a.1.2.2.2.1}
      ∪ {p' : UnifiedSpace H R |
        devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2 a.1.2.2.2.1
          < devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2 a.1.2.2.2.2}) 1 p
  refine (measure_mono hsub).trans ?_
  rw [← lintegral_indicator_one hE_m]
  have hcongr : (∫⁻ p : UnifiedSpace H R, E_cov.indicator 1 p ∂unifiedMeasure)
      = ∫⁻ p : UnifiedSpace H R, F p (τ' p) ∂unifiedMeasure := by
    refine lintegral_congr fun p => ?_
    have heq : X p = devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
        (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
        p.1 p.2 := devBiasEp_freeze_eq_fixed hPh v dep x p.1 p.2
    dsimp only [E_cov, F, τ']
    have hiff : (0 < backlog (X p) (T_lo p) ∨ X p (T_lo p) < X p (T_hi' p))
        ↔ (0 < backlog (devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
              (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
              p.1 p.2) (T_lo p)
          ∨ devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
              (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
              p.1 p.2 (T_lo p)
            < devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
              (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
              p.1 p.2 (T_hi' p)) := by rw [heq]
    by_cases hp : p ∈ ({p' : UnifiedSpace H R | 0 < backlog (X p') (T_lo p')}
        ∪ {p' : UnifiedSpace H R | X p' (T_lo p') < X p' (T_hi' p')})
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hiff.mp hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hiff.mpr hp)]
  rw [hcongr]
  refine lintegral_unified_split_frozen_le (isNonDevBiasHyperCoord x) (isNonDevBiasDynCoord x)
    (τ := τ') (F := F)
    (fun p₁ p₂ hH hD => Subtype.ext <| by
      have hsw : p₁.1 (.swHostCells h) = p₂.1 (.swHostCells h) := hH _ trivial
      have hrt : p₁.1 (.swHostRateG h) = p₂.1 (.swHostRateG h) := hH _ trivial
      have hlam : PathSample.hostSwRate (extractHyper p₁.1) h
          = PathSample.hostSwRate (extractHyper p₂.1) h := by
        unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only; rw [hrt]
      have hxos : hyperFreeze Ph v p₁.1 (.xiHostOs h) = hyperFreeze Ph v p₂.1 (.xiHostOs h) := by
        rw [hyperFreeze_pos hPh_os, hyperFreeze_pos hPh_os]
      have hhi' : T_hi' p₁ = T_hi' p₂ := by
        dsimp only [T_hi']; rw [hlo_indep p₁ p₂ hH hD, hhi_indep p₁ p₂ hH hD]
      dsimp only [τ']; rw [hsw, hlam, hxos, hlo_indep p₁ p₂ hH hD, hhi'])
    (fun p₁ p₂ a hH hD => by
      have hp : ∀ k m, p₁.1 (.devBiasParam x k m) = p₂.1 (.devBiasParam x k m) := fun k m =>
        hH (.devBiasParam x k m) (by intro h'; exact h' rfl)
      have hc : ∀ idx m, p₁.2 (.devBiasCells x idx m) = p₂.2 (.devBiasCells x idx m) := fun idx m =>
        hD (.devBiasCells x idx m) (by intro h'; exact h' rfl)
      have hdb : devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2
          = devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2 := by
        unfold devBiasEpFixed devBiasRateFixed devBiasLoadFixed devBiasMeanFixed; simp_rw [hp, hc]
      dsimp only [F]
      have hiff : (0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2) a.1.2.2.2.1
            ∨ devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2 a.1.2.2.2.1
              < devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2 a.1.2.2.2.2)
          ↔ (0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2) a.1.2.2.2.1
            ∨ devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2 a.1.2.2.2.1
              < devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2 a.1.2.2.2.2) := by
        rw [hdb]
      by_cases h1 : p₁ ∈ {p' : UnifiedSpace H R |
            0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2) a.1.2.2.2.1}
          ∪ {p' : UnifiedSpace H R |
            devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2 a.1.2.2.2.1
              < devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2 a.1.2.2.2.2}
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]; rfl
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)])
    (fun a => ?_)
  obtain ⟨⟨sw, lamSw, xos, t₀, t₁⟩, hsw0, hswm, hswrc, hlam, hxos, ht01, hsp⟩ := a
  have hdet := devBiasEpFixed_det_bounds (H := H) x hsw0 hswm hswrc hlam hxos
  have hms1 : MeasurableSet {p' : UnifiedSpace H R |
      0 < backlog (devBiasEpFixed x sw lamSw xos p'.1 p'.2) t₀} :=
    measurableSet_devBiasEpFixed_backlog_pos x hsw0 hswm hswrc hlam xos t₀
  have hms2 : MeasurableSet {p' : UnifiedSpace H R |
      devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₀
        < devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₁} :=
    measurableSet_lt (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos t₀)
      (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos t₁)
  dsimp only [F]
  rw [lintegral_indicator_one (hms1.union hms2)]
  calc unifiedMeasure (_ ∪ _)
      ≤ unifiedMeasure _ + unifiedMeasure _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (devBiasPosProbAt z_os W_bias)
        + ENNReal.ofReal (devBiasRateAt z_os * (t₁ - t₀)) :=
        add_le_add (hdet.2.2.2 t₀ hW) (hdet.2.1 ht01)
    _ ≤ ENNReal.ofReal (devBiasPosProbAt z_os W_bias)
        + ENNReal.ofReal (devBiasRateAt z_os * L) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hsp (devBiasRateAt_pos z_os).le))
    _ = ENNReal.ofReal (devBiasPosProbAt z_os W_bias + devBiasRateAt z_os * L) :=
        (ENNReal.ofReal_add (devBiasPosProbAt_pos z_os hW).le
          (mul_nonneg (devBiasRateAt_pos z_os).le hL)).symm

/-- **Fixed-`ξ_os ≤ z_os` strided-grid positivity-count bound for `devBiasEp`** on ANY
`devBias`-independent measurable strided grid `ts p : List Time` in `[T_lo p, T_hi p]` with spacing
`≥ gap > 0` and span `≤ L` (using `strided_backlog_pos_card_le`). -/
theorem unified_devBiasEp_strided_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os W_bias L gap k_bias : ℝ}
    (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    (hW : 0 < W_bias) (hL : 0 ≤ L) (hgap : 0 < gap) (hk : 0 < k_bias)
    {T_lo T_hi : UnifiedSpace H R → Time} {ts : UnifiedSpace H R → List Time}
    (hlo_m : Measurable T_lo) (hhi_m : Measurable T_hi)
    (hlen_m : Measurable fun p => (ts p).length)
    (hts_m : ∀ k : ℕ, Measurable fun p => (ts p).getD k 0)
    (hlo_indep : ∀ p₁ p₂, (∀ c, isNonDevBiasHyperCoord x c → p₁.1 c = p₂.1 c) →
      (∀ d, isNonDevBiasDynCoord x d → p₁.2 d = p₂.2 d) → T_lo p₁ = T_lo p₂)
    (hhi_indep : ∀ p₁ p₂, (∀ c, isNonDevBiasHyperCoord x c → p₁.1 c = p₂.1 c) →
      (∀ d, isNonDevBiasDynCoord x d → p₁.2 d = p₂.2 d) → T_hi p₁ = T_hi p₂)
    (hts_indep : ∀ p₁ p₂, (∀ c, isNonDevBiasHyperCoord x c → p₁.1 c = p₂.1 c) →
      (∀ d, isNonDevBiasDynCoord x d → p₁.2 d = p₂.2 d) → ts p₁ = ts p₂) :
    open Classical in
    unifiedMeasure {p : UnifiedSpace H R |
        T_lo p ≤ T_hi p ∧ T_hi p - T_lo p ≤ L
        ∧ (∀ i : Fin (ts p).length, T_lo p ≤ (ts p)[i] ∧ (ts p)[i] ≤ T_hi p)
        ∧ (∀ (j : ℕ) (hj : j + 1 < (ts p).length), gap ≤ (ts p)[j + 1] - (ts p)[j])
        ∧ k_bias ≤ ((Finset.univ.filter fun i : Fin (ts p).length =>
            0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) dep x) (ts p)[i]).card : ℝ)}
      ≤ ENNReal.ofReal (devBiasPosProbAt z_os W_bias
          + (devBiasRateAt z_os * L + devBiasLoadAt z_os * L / gap) / k_bias) := by
  classical
  set h := PathSample.devHost dep x
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) dep x
  let goodGrid : UnifiedSpace H R → Prop := fun p =>
    T_lo p ≤ T_hi p ∧ T_hi p - T_lo p ≤ L
      ∧ (∀ i : Fin (ts p).length, T_lo p ≤ (ts p)[i] ∧ (ts p)[i] ≤ T_hi p)
      ∧ (∀ (j : ℕ) (hj : j + 1 < (ts p).length), gap ≤ (ts p)[j + 1] - (ts p)[j])
  let prevOf (t₀ : Time) (l : List Time) (i : Fin l.length) : Time :=
    if i.val = 0 then t₀ else l[(⟨i.val - 1, by omega⟩ : Fin l.length)]
  let E_cov : Set (UnifiedSpace H R) :=
    {p | goodGrid p ∧ (0 < backlog (X p) (T_lo p)
        ∨ k_bias ≤ ((Finset.univ.filter fun i : Fin (ts p).length =>
              X p (prevOf (T_lo p) (ts p) i) < X p (ts p)[i]).card : ℝ)
            + (X p (T_hi p) - X p (T_lo p)) / gap)}
  have hsub : {p : UnifiedSpace H R |
        T_lo p ≤ T_hi p ∧ T_hi p - T_lo p ≤ L
        ∧ (∀ i : Fin (ts p).length, T_lo p ≤ (ts p)[i] ∧ (ts p)[i] ≤ T_hi p)
        ∧ (∀ (j : ℕ) (hj : j + 1 < (ts p).length), gap ≤ (ts p)[j + 1] - (ts p)[j])
        ∧ k_bias ≤ ((Finset.univ.filter fun i : Fin (ts p).length =>
            0 < backlog (X p) (ts p)[i]).card : ℝ)} ⊆ E_cov := by
    intro p ⟨h1, h2, h3, h4, hcard⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    by_cases h0 : 0 < backlog (X p) (T_lo p)
    · exact Or.inl h0
    · right
      push Not at h0
      have hstr := strided_backlog_pos_card_le (X := X p)
        (switchedCox_monotone ..)
        (fun s => isBacklog_backlog (switchedCox_tame ..) (switchedCox_monotone ..) s)
        hgap h1 h0 (fun i : Fin (ts p).length => (ts p)[i]) h3 h4
      exact hcard.trans hstr
  have hE_m : MeasurableSet E_cov := by
    obtain ⟨hrc, hxm⟩ := devBiasEpFreeze_rc_and_meas hPh v dep x
    have hgg_m : MeasurableSet {p : UnifiedSpace H R | goodGrid p} := by
      have heq : {p : UnifiedSpace H R | goodGrid p}
          = {p | T_lo p ≤ T_hi p} ∩ {p | T_hi p - T_lo p ≤ L}
            ∩ ⋃ m : ℕ, ({p | (ts p).length = m}
              ∩ (⋂ i : Fin m, {p | T_lo p ≤ (ts p).getD i.val 0 ∧ (ts p).getD i.val 0 ≤ T_hi p})
              ∩ (⋂ j : Fin (m - 1),
                  {p | gap ≤ (ts p).getD (j.val + 1) 0 - (ts p).getD j.val 0})) := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
          goodGrid]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨⟨h1, h2⟩, (ts p).length, ⟨rfl, fun i => ?_⟩, fun j => ?_⟩
          · have h3i := h3 i; rw [List.getD_eq_getElem _ _ i.isLt]; exact h3i
          · have hj1 : j.val + 1 < (ts p).length := by omega
            have hj0 : j.val < (ts p).length := by omega
            have h4j := h4 j.val hj1
            rw [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj0]; exact h4j
        · rintro ⟨⟨h1, h2⟩, m, ⟨hm, h3⟩, h4⟩
          refine ⟨h1, h2, fun i => ?_, fun j hj => ?_⟩
          · have hi := h3 ⟨i.val, hm ▸ i.isLt⟩
            rw [List.getD_eq_getElem _ _ i.isLt] at hi; exact hi
          · have hj' := h4 ⟨j, by omega⟩
            have hj0 : j < (ts p).length := by omega
            rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj0] at hj'; exact hj'
      rw [heq]
      refine ((measurableSet_le hlo_m hhi_m).inter
        (measurableSet_le (hhi_m.sub hlo_m) measurable_const)).inter
        (MeasurableSet.iUnion fun m =>
          ((hlen_m (measurableSet_singleton m)).inter
            (MeasurableSet.iInter fun i : Fin m =>
              (measurableSet_le hlo_m (hts_m i.val)).inter
                (measurableSet_le (hts_m i.val) hhi_m))).inter
          (MeasurableSet.iInter fun j : Fin (m - 1) =>
            measurableSet_le measurable_const ((hts_m (j.val + 1)).sub (hts_m j.val))))
    have hZ_m : Measurable fun p : UnifiedSpace H R =>
        ((Finset.univ.filter fun i : Fin (ts p).length =>
            X p (prevOf (T_lo p) (ts p) i) < X p (ts p)[i]).card : ℝ)
          + (X p (T_hi p) - X p (T_lo p)) / gap := by
      have hcnt_m : Measurable fun p : UnifiedSpace H R =>
          ((Finset.univ.filter fun i : Fin (ts p).length =>
            X p (prevOf (T_lo p) (ts p) i) < X p (ts p)[i]).card : ℝ) := by
        refine measurable_of_Ioi fun a => ?_
        let cntAt : ℕ → UnifiedSpace H R → ℝ := fun m p =>
          ∑ i : Fin m, if X p (if i.val = 0 then T_lo p else (ts p).getD (i.val - 1) 0)
            < X p ((ts p).getD i.val 0) then (1 : ℝ) else 0
        have heq : (fun p : UnifiedSpace H R =>
              ((Finset.univ.filter fun i : Fin (ts p).length =>
                X p (prevOf (T_lo p) (ts p) i) < X p (ts p)[i]).card : ℝ)) ⁻¹' Set.Ioi a
            = ⋃ m : ℕ, ({p | (ts p).length = m} ∩ {p | a < cntAt m p}) := by
          ext p; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_inter_iff,
            Set.mem_ofPred_eq]
          have hcm : ((Finset.univ.filter fun i : Fin (ts p).length =>
                X p (prevOf (T_lo p) (ts p) i) < X p (ts p)[i]).card : ℝ)
              = cntAt (ts p).length p := by
            dsimp only [cntAt]; rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hcur : (ts p).getD i.val 0 = (ts p)[i] := List.getD_eq_getElem _ _ i.isLt
            have hpr : (if i.val = 0 then T_lo p else (ts p).getD (i.val - 1) 0)
                = prevOf (T_lo p) (ts p) i := by
              dsimp only [prevOf]
              by_cases h0 : i.val = 0
              · rw [ite_eq_left h0, ite_eq_left h0]
              · rw [ite_eq_right h0, ite_eq_right h0, List.getD_eq_getElem _ _ (by omega)]; rfl
            rw [hcur, hpr]; split_ifs <;> simp
          exact ⟨fun h => ⟨(ts p).length, rfl, hcm ▸ h⟩, fun ⟨m, hm, h⟩ => by subst hm; rwa [hcm]⟩
        rw [heq]
        refine MeasurableSet.iUnion fun m => (hlen_m (measurableSet_singleton m)).inter
          (measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ => ?_))
        refine measurable_const.ite (measurableSet_lt ?_
          (measurable_rightCont_comp hrc hxm (hts_m i.val))) measurable_const
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte]; exact measurable_rightCont_comp hrc hxm hlo_m
        · simp only [h0, ↓reduceIte]; exact measurable_rightCont_comp hrc hxm (hts_m (i.val - 1))
      exact hcnt_m.add (((measurable_rightCont_comp hrc hxm hhi_m).sub
        (measurable_rightCont_comp hrc hxm hlo_m)).div_const gap)
    exact hgg_m.inter ((measurableSet_devBiasEp_freeze_backlog_pos hPh v dep x hlo_m).union
      (measurableSet_le measurable_const hZ_m))
  let α := {q : (Time → ℝ) × ℝ × ℝ × Time × Time × List Time //
    q.1 0 = 0 ∧ Monotone q.1 ∧ (∀ u, ContinuousWithinAt q.1 (Set.Ici u) u)
      ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≤ z_os ∧ q.2.2.2.1 ≤ q.2.2.2.2.1 ∧ q.2.2.2.2.1 - q.2.2.2.1 ≤ L
      ∧ (∀ i : Fin q.2.2.2.2.2.length, q.2.2.2.1 ≤ q.2.2.2.2.2[i] ∧ q.2.2.2.2.2[i] ≤ q.2.2.2.2.1)
      ∧ (∀ (j : ℕ) (hj : j + 1 < q.2.2.2.2.2.length),
          gap ≤ q.2.2.2.2.2[j + 1] - q.2.2.2.2.2[j])}
  let τ' : UnifiedSpace H R → α := fun p =>
    if hg : goodGrid p then
      ⟨(pausedPath (p.1 (.swHostCells h)), PathSample.hostSwRate (extractHyper p.1) h,
        hyperFreeze Ph v p.1 (.xiHostOs h), T_lo p, T_hi p, ts p),
        pausedPath_zero _, pausedPath_monotone _, pausedPath_rightContinuous _,
        (PathSample.logNorm_pos _ _ _).le, by rw [hyperFreeze_pos hPh_os]; exact hv_os,
        hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩
    else
      ⟨(pausedPath (p.1 (.swHostCells h)), PathSample.hostSwRate (extractHyper p.1) h,
        hyperFreeze Ph v p.1 (.xiHostOs h), 0, 0, []),
        pausedPath_zero _, pausedPath_monotone _, pausedPath_rightContinuous _,
        (PathSample.logNorm_pos _ _ _).le, by rw [hyperFreeze_pos hPh_os]; exact hv_os,
        le_rfl, by linarith, fun i => Fin.elim0 i, fun _ hj => by simp at hj⟩
  let F : UnifiedSpace H R → α → ℝ≥0∞ := fun p a =>
    Set.indicator ({p' : UnifiedSpace H R |
        0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2) a.1.2.2.2.1}
      ∪ {p' : UnifiedSpace H R |
        k_bias ≤ ((Finset.univ.filter fun i : Fin a.1.2.2.2.2.2.length =>
            devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2
                (prevOf a.1.2.2.2.1 a.1.2.2.2.2.2 i)
              < devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2 a.1.2.2.2.2.2[i]).card : ℝ)
          + (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2 a.1.2.2.2.2.1
              - devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2 a.1.2.2.2.1) / gap}) 1 p
  refine (measure_mono hsub).trans ?_
  rw [← lintegral_indicator_one hE_m]
  refine (lintegral_mono fun p => ?_).trans
    (lintegral_unified_split_frozen_le (isNonDevBiasHyperCoord x) (isNonDevBiasDynCoord x)
      (τ := τ') (F := F)
      (fun p₁ p₂ hH hD => Subtype.ext <| by
        have hsw : p₁.1 (.swHostCells h) = p₂.1 (.swHostCells h) := hH _ trivial
        have hrt : p₁.1 (.swHostRateG h) = p₂.1 (.swHostRateG h) := hH _ trivial
        have hlam : PathSample.hostSwRate (extractHyper p₁.1) h
            = PathSample.hostSwRate (extractHyper p₂.1) h := by
          unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only; rw [hrt]
        have hxos : hyperFreeze Ph v p₁.1 (.xiHostOs h) = hyperFreeze Ph v p₂.1 (.xiHostOs h) := by
          rw [hyperFreeze_pos hPh_os, hyperFreeze_pos hPh_os]
        have hlo := hlo_indep p₁ p₂ hH hD
        have hhi := hhi_indep p₁ p₂ hH hD
        have hts := hts_indep p₁ p₂ hH hD
        have hgg : goodGrid p₁ ↔ goodGrid p₂ := by
          have hf : ∀ (a₁ a₂ b₁ b₂ : Time) (l₁ l₂ : List Time),
              a₁ = a₂ → b₁ = b₂ → l₁ = l₂ →
              ((a₁ ≤ b₁ ∧ b₁ - a₁ ≤ L
                ∧ (∀ i : Fin l₁.length, a₁ ≤ l₁[i] ∧ l₁[i] ≤ b₁)
                ∧ (∀ (j : ℕ) (hj : j + 1 < l₁.length), gap ≤ l₁[j + 1] - l₁[j]))
              ↔ (a₂ ≤ b₂ ∧ b₂ - a₂ ≤ L
                ∧ (∀ i : Fin l₂.length, a₂ ≤ l₂[i] ∧ l₂[i] ≤ b₂)
                ∧ (∀ (j : ℕ) (hj : j + 1 < l₂.length), gap ≤ l₂[j + 1] - l₂[j]))) := by
            intro a₁ a₂ b₁ b₂ l₁ l₂ h1 h2 h3; subst h1 h2 h3; rfl
          exact hf _ _ _ _ _ _ hlo hhi hts
        dsimp only [τ']
        by_cases hg1 : goodGrid p₁
        · rw [dite_eq_left hg1, dite_eq_left (hgg.mp hg1)]
          dsimp only; rw [hsw, hlam, hxos, hlo, hhi, hts]
        · rw [dite_eq_right hg1, dite_eq_right (mt hgg.mpr hg1)]
          dsimp only; rw [hsw, hlam, hxos])
      (fun p₁ p₂ a hH hD => by
        have hp : ∀ k m, p₁.1 (.devBiasParam x k m) = p₂.1 (.devBiasParam x k m) := fun k m =>
          hH (.devBiasParam x k m) (by intro h'; exact h' rfl)
        have hc : ∀ idx m, p₁.2 (.devBiasCells x idx m) = p₂.2 (.devBiasCells x idx m) :=
          fun idx m => hD (.devBiasCells x idx m) (by intro h'; exact h' rfl)
        have hdb : devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2
            = devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2 := by
          unfold devBiasEpFixed devBiasRateFixed devBiasLoadFixed devBiasMeanFixed; simp_rw [hp, hc]
        dsimp only [F]
        have hiff : (0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2) a.1.2.2.2.1
              ∨ k_bias ≤ ((Finset.univ.filter fun i : Fin a.1.2.2.2.2.2.length =>
                  devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2
                      (prevOf a.1.2.2.2.1 a.1.2.2.2.2.2 i)
                    < devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2
                        a.1.2.2.2.2.2[i]).card : ℝ)
                + (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2 a.1.2.2.2.2.1
                    - devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₁.1 p₁.2 a.1.2.2.2.1) / gap)
            ↔ (0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2) a.1.2.2.2.1
              ∨ k_bias ≤ ((Finset.univ.filter fun i : Fin a.1.2.2.2.2.2.length =>
                  devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2
                      (prevOf a.1.2.2.2.1 a.1.2.2.2.2.2 i)
                    < devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2
                        a.1.2.2.2.2.2[i]).card : ℝ)
                + (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2 a.1.2.2.2.2.1
                    - devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p₂.1 p₂.2 a.1.2.2.2.1) / gap) := by
          rw [hdb]
        by_cases h1 : p₁ ∈ {p' : UnifiedSpace H R |
              0 < backlog (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2) a.1.2.2.2.1}
            ∪ {p' : UnifiedSpace H R |
              k_bias ≤ ((Finset.univ.filter fun i : Fin a.1.2.2.2.2.2.length =>
                  devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2
                      (prevOf a.1.2.2.2.1 a.1.2.2.2.2.2 i)
                    < devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2
                        a.1.2.2.2.2.2[i]).card : ℝ)
                + (devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2 a.1.2.2.2.2.1
                    - devBiasEpFixed x a.1.1 a.1.2.1 a.1.2.2.1 p'.1 p'.2 a.1.2.2.2.1) / gap}
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]; rfl
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)])
      (fun a => ?_))
  · by_cases hp : p ∈ E_cov
    · rw [Set.indicator_of_mem hp]
      obtain ⟨hg, hdisj⟩ := hp
      have heq : X p = devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
          (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
          p.1 p.2 := devBiasEp_freeze_eq_fixed hPh v dep x p.1 p.2
      have hτ_eq : τ' p = ⟨(pausedPath (p.1 (.swHostCells h)),
          PathSample.hostSwRate (extractHyper p.1) h,
          hyperFreeze Ph v p.1 (.xiHostOs h), T_lo p, T_hi p, ts p),
          pausedPath_zero _, pausedPath_monotone _, pausedPath_rightContinuous _,
          (PathSample.logNorm_pos _ _ _).le, by rw [hyperFreeze_pos hPh_os]; exact hv_os,
          hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩ := dite_eq_left hg
      dsimp only [F]; rw [hτ_eq]
      have hmem : p ∈ {p' : UnifiedSpace H R |
            0 < backlog (devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
              (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
              p'.1 p'.2) (T_lo p)}
          ∪ {p' : UnifiedSpace H R |
            k_bias ≤ ((Finset.univ.filter fun i : Fin (ts p).length =>
                devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
                  (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
                  p'.1 p'.2 (prevOf (T_lo p) (ts p) i)
                  < devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
                    (PathSample.hostSwRate (extractHyper p.1) h)
                    (hyperFreeze Ph v p.1 (.xiHostOs h)) p'.1 p'.2 (ts p)[i]).card : ℝ)
              + (devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
                  (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
                  p'.1 p'.2 (T_hi p)
                - devBiasEpFixed x (pausedPath (p.1 (.swHostCells h)))
                  (PathSample.hostSwRate (extractHyper p.1) h) (hyperFreeze Ph v p.1 (.xiHostOs h))
                  p'.1 p'.2 (T_lo p)) / gap} := by
        rcases hdisj with h0 | h1
        · left; show 0 < backlog (devBiasEpFixed x _ _ _ p.1 p.2) (T_lo p); rwa [← heq]
        · right; show k_bias ≤ _; rwa [← heq]
      rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  obtain ⟨⟨sw, lamSw, xos, t₀, t₁, l⟩, hsw0, hswm, hswrc, hlam, hxos, ht01, hsp, hbds, hgps⟩ := a
  dsimp only at hsw0 hswm hswrc hlam hxos ht01 hsp hbds hgps
  have hdet := devBiasEpFixed_det_bounds (H := H) x hsw0 hswm hswrc hlam hxos
  have hms1 : MeasurableSet {p' : UnifiedSpace H R |
      0 < backlog (devBiasEpFixed x sw lamSw xos p'.1 p'.2) t₀} :=
    measurableSet_devBiasEpFixed_backlog_pos x hsw0 hswm hswrc hlam xos t₀
  let Z : UnifiedSpace H R → ℝ := fun p' =>
    ((Finset.univ.filter fun i : Fin l.length =>
        devBiasEpFixed x sw lamSw xos p'.1 p'.2 (prevOf t₀ l i)
          < devBiasEpFixed x sw lamSw xos p'.1 p'.2 l[i]).card : ℝ)
      + (devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₁
          - devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₀) / gap
  have hZ_m : Measurable Z := by
    have hc_m : Measurable fun p' : UnifiedSpace H R =>
        ((Finset.univ.filter fun i : Fin l.length =>
          devBiasEpFixed x sw lamSw xos p'.1 p'.2 (prevOf t₀ l i)
            < devBiasEpFixed x sw lamSw xos p'.1 p'.2 l[i]).card : ℝ) := by
      have heq : (fun p' : UnifiedSpace H R =>
            ((Finset.univ.filter fun i : Fin l.length =>
              devBiasEpFixed x sw lamSw xos p'.1 p'.2 (prevOf t₀ l i)
                < devBiasEpFixed x sw lamSw xos p'.1 p'.2 l[i]).card : ℝ))
          = fun p' => ∑ i : Fin l.length,
              if devBiasEpFixed x sw lamSw xos p'.1 p'.2 (prevOf t₀ l i)
                < devBiasEpFixed x sw lamSw xos p'.1 p'.2 l[i] then (1 : ℝ) else 0 := by
        funext p'; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        measurable_const.ite
          (measurableSet_lt (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos _)
            (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos _))
          measurable_const
    exact hc_m.add (((devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos t₁).sub
      (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos t₀)).div_const gap)
  have hms2 : MeasurableSet {p' : UnifiedSpace H R | k_bias ≤ Z p'} :=
    measurableSet_le measurable_const hZ_m
  have hprev_le : ∀ i : Fin l.length, prevOf t₀ l i ≤ l[i] := fun i => by
    dsimp only [prevOf]
    split_ifs with h0
    · exact (hbds i).1
    · have hgi := hgps (i.val - 1) (by omega)
      have hidx : l[i.val - 1 + 1]'(by omega) = l[i] := by
        change l[i.val - 1 + 1]'(by omega) = l[i.val]'i.isLt; congr 1; omega
      have hidx0 : l[(⟨i.val - 1, by omega⟩ : Fin l.length)] = l[i.val - 1]'(by omega) := rfl
      rw [hidx0]; linarith
  have hsum_diffs : ∑ i : Fin l.length, (l[i] - prevOf t₀ l i) ≤ t₁ - t₀ := by
    by_cases hl0 : l.length = 0
    · have : IsEmpty (Fin l.length) := ⟨fun i => by have := i.isLt; omega⟩
      simp; linarith
    · have htele : ∀ k (hk : k < l.length),
          ∑ i ∈ Finset.univ.filter (fun i : Fin l.length => i.val ≤ k),
              (l[i] - prevOf t₀ l i) = l[k]'hk - t₀ := by
        intro k
        induction k with
        | zero =>
            intro hk
            have hfilt : (Finset.univ.filter fun i : Fin l.length => i.val ≤ 0)
                = {⟨0, hk⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_singleton]; dsimp only [prevOf]; simp
        | succ k ih =>
            intro hk
            have hfilt : (Finset.univ.filter fun i : Fin l.length => i.val ≤ k + 1)
                = insert (⟨k + 1, hk⟩ : Fin l.length)
                    (Finset.univ.filter fun i : Fin l.length => i.val ≤ k) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            have hnot : (⟨k + 1, hk⟩ : Fin l.length)
                ∉ Finset.univ.filter fun i : Fin l.length => i.val ≤ k := by simp
            rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
            have hpr : prevOf t₀ l ⟨k + 1, hk⟩ = l[k]'(by omega) := by
              dsimp only [prevOf]; simp
            have hcur : l[(⟨k + 1, hk⟩ : Fin l.length)] = l[k + 1]'hk := rfl
            rw [hpr, hcur]; ring
      have hall : (Finset.univ.filter fun i : Fin l.length => i.val ≤ l.length - 1)
          = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [← hall, htele (l.length - 1) (by omega)]
      have hle1 : l[l.length - 1]'(by omega) ≤ t₁ := (hbds ⟨l.length - 1, by omega⟩).2
      linarith
  have hZ_int : ∫⁻ p' : UnifiedSpace H R, ENNReal.ofReal (Z p') ∂unifiedMeasure
      ≤ ENNReal.ofReal (devBiasRateAt z_os * L + devBiasLoadAt z_os * L / gap) := by
    have hZ_eq : ∀ p' : UnifiedSpace H R, ENNReal.ofReal (Z p')
        = (∑ i : Fin l.length, Set.indicator {q : UnifiedSpace H R |
              devBiasEpFixed x sw lamSw xos q.1 q.2 (prevOf t₀ l i)
                < devBiasEpFixed x sw lamSw xos q.1 q.2 l[i]} 1 p')
          + ENNReal.ofReal (1 / gap)
            * ENNReal.ofReal (devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₁
                - devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₀) := fun p' => by
      dsimp only [Z]
      have hmono : devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₀
          ≤ devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₁ :=
        switchedCox_monotone _ _ _ _ _ _ _ _ ht01
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _)
        (div_nonneg (sub_nonneg.mpr hmono) hgap.le),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      · rw [Finset.card_filter, Nat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
          split_ifs <;> norm_num)]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : devBiasEpFixed x sw lamSw xos p'.1 p'.2 (prevOf t₀ l i)
            < devBiasEpFixed x sw lamSw xos p'.1 p'.2 l[i]
        · rw [ite_eq_left hlt, Set.indicator_of_mem hlt]; simp
        · rw [ite_eq_right hlt, Set.indicator_of_notMem hlt]; simp
      · congr 1; ring
    simp_rw [hZ_eq]
    let S_i : Fin l.length → Set (UnifiedSpace H R) := fun i =>
      {q : UnifiedSpace H R |
        devBiasEpFixed x sw lamSw xos q.1 q.2 (prevOf t₀ l i)
          < devBiasEpFixed x sw lamSw xos q.1 q.2 l[i]}
    have hm_i : ∀ i : Fin l.length, MeasurableSet (S_i i) := fun i =>
      measurableSet_lt (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos _)
        (devBiasEpFixed_measurable x hsw0 hswm hswrc hlam xos _)
    have hm_sum : Measurable fun p' : UnifiedSpace H R =>
        ∑ i : Fin l.length, Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p' :=
      Finset.measurable_sum Finset.univ fun i _ => measurable_const.indicator (hm_i i)
    have hsum_eq' : ∫⁻ p' : UnifiedSpace H R, (∑ i : Fin l.length,
          Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p') ∂unifiedMeasure
        = ∑ i : Fin l.length, ∫⁻ p' : UnifiedSpace H R,
            Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p' ∂unifiedMeasure :=
      lintegral_finset_sum_tail _ _ _ fun i _ => measurable_const.indicator (hm_i i)
    rw [lintegral_add_left hm_sum, hsum_eq', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsum_jmp : ∑ i : Fin l.length, ∫⁻ p' : UnifiedSpace H R,
          Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p' ∂unifiedMeasure
        ≤ ENNReal.ofReal (devBiasRateAt z_os * L) := by
      calc ∑ i : Fin l.length, ∫⁻ p' : UnifiedSpace H R,
              Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p' ∂unifiedMeasure
          = ∑ i : Fin l.length, unifiedMeasure (S_i i) :=
            Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hm_i i)
        _ ≤ ∑ i : Fin l.length, ENNReal.ofReal (devBiasRateAt z_os * (l[i] - prevOf t₀ l i)) :=
            Finset.sum_le_sum fun i _ => hdet.2.1 (hprev_le i)
        _ = ENNReal.ofReal (devBiasRateAt z_os * ∑ i : Fin l.length, (l[i] - prevOf t₀ l i)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
              mul_nonneg (devBiasRateAt_pos z_os).le (sub_nonneg.mpr (hprev_le i))),
              ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (devBiasRateAt z_os * L) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum_diffs.trans hsp)
              (devBiasRateAt_pos z_os).le)
    have hinc_bd : ENNReal.ofReal (1 / gap) * ∫⁻ p' : UnifiedSpace H R, ENNReal.ofReal
          (devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₁
            - devBiasEpFixed x sw lamSw xos p'.1 p'.2 t₀) ∂unifiedMeasure
        ≤ ENNReal.ofReal (devBiasLoadAt z_os * L / gap) := by
      calc _ ≤ ENNReal.ofReal (1 / gap) * ENNReal.ofReal (devBiasLoadAt z_os * (t₁ - t₀)) :=
            mul_le_mul' le_rfl (hdet.1 ht01)
        _ = ENNReal.ofReal (devBiasLoadAt z_os * (t₁ - t₀) / gap) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (devBiasLoadAt z_os * L / gap) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsp (devBiasLoadAt_pos z_os).le) hgap.le)
    exact (add_le_add hsum_jmp hinc_bd).trans_eq
      (ENNReal.ofReal_add (mul_nonneg (devBiasRateAt_pos z_os).le hL)
        (div_nonneg (mul_nonneg (devBiasLoadAt_pos z_os).le hL) hgap.le)).symm
  have hmk : unifiedMeasure {p' : UnifiedSpace H R | k_bias ≤ Z p'}
      ≤ ENNReal.ofReal ((devBiasRateAt z_os * L + devBiasLoadAt z_os * L / gap) / k_bias) := by
    have hsub' : {p' : UnifiedSpace H R | k_bias ≤ Z p'}
        ⊆ {p' : UnifiedSpace H R | ENNReal.ofReal k_bias ≤ ENNReal.ofReal (Z p')} :=
      fun _ hp => ENNReal.ofReal_le_ofReal hp
    have hm1 := mul_meas_ge_le_lintegral₀ (μ := (unifiedMeasure : Measure (UnifiedSpace H R)))
      (ENNReal.measurable_ofReal.comp hZ_m).aemeasurable (ENNReal.ofReal k_bias)
    rw [ENNReal.ofReal_div_of_pos hk]
    refine (measure_mono hsub').trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hk).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hm1.trans hZ_int
  dsimp only [F]
  rw [lintegral_indicator_one (hms1.union hms2)]
  calc unifiedMeasure ({p' : UnifiedSpace H R |
            0 < backlog (devBiasEpFixed x sw lamSw xos p'.1 p'.2) t₀}
          ∪ {p' : UnifiedSpace H R | k_bias ≤ Z p'})
      ≤ unifiedMeasure {p' : UnifiedSpace H R |
            0 < backlog (devBiasEpFixed x sw lamSw xos p'.1 p'.2) t₀}
          + unifiedMeasure {p' : UnifiedSpace H R | k_bias ≤ Z p'} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (devBiasPosProbAt z_os W_bias)
        + ENNReal.ofReal ((devBiasRateAt z_os * L + devBiasLoadAt z_os * L / gap) / k_bias) :=
        add_le_add (hdet.2.2.2 t₀ hW) hmk
    _ = ENNReal.ofReal (devBiasPosProbAt z_os W_bias
          + (devBiasRateAt z_os * L + devBiasLoadAt z_os * L / gap) / k_bias) :=
        (ENNReal.ofReal_add (devBiasPosProbAt_pos z_os hW).le
          (div_nonneg (add_nonneg (mul_nonneg (devBiasRateAt_pos z_os).le hL)
            (div_nonneg (mul_nonneg (devBiasLoadAt_pos z_os).le hL) hgap.le)) hk.le)).symm

end DevBiasAtXiOs

end Unisono.Solutions.Adaptive.Unified
