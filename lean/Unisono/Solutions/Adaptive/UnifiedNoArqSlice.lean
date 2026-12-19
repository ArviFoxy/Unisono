/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceFloors

/-!
# Closed-Form Static-Slice `NoArq` Outage Lower Bound on `UnifiedWorld`

Establishes an explicit, closed-form positive lower bound on `condNoArqOutageProb` and on
`τ.leastExpectedCost` for every `UnifiedHandoverOnly` (`NoArq`) coded solution on a positive-mass
Wi-Fi burst-outage static slice `wifiArqStaticBox`:

1. **Discrete Skorokhod workload inequality (`Section 1`):**
   - `backlog_min_step_le`: for any monotone tame `X` and `a ≤ b`,
     `min (backlog X a) (b - a) ≤ backlog X a - backlog X b + (X b - X a)`.
   - `backlog_sum_min_le`: telescoping sum over `k = 0, ..., N - 1`, requiring zero derivatives or
     FTC.
2. **Stationary link-pause workload bound (`Section 2`):**
   - `lintegral_linkPausedRaw_sub_le`: pointwise-in-`θ` mean increment `≤ (1 / 4) * T`.
   - `condMeasure_linkPaused_ge_le`: for `staticHyperMeasure`-a.e. `θ_s` and every `h > 0`,
     `condMeasure {q | h ≤ backlog (linkPausedRaw ...) 0} ≤ ENNReal.ofReal (1 / 4)`.
3. **Closed-form `condNoArqOutageProb` lower bound & `wifiArqStaticBox` (`Section 3`):**
   - Factors `condMeasure` across three independent coordinate blocks:
     (i) link-pause & switching-free & load-logit event `E_lp` (probability `≥ 1 / 4`),
     (ii) outage-duration & phase-weight event `E_outParam` (`Z₇, Z₈, Z₉`, probability `≥ 4 / 125`),
     (iii) outage-cell jump event `E_jump` (`outageCells i j 0 0`, via `pauseLaw_unitExp_Ioi_ge`).
   - Proves `wifiArq_noArq_leastExpectedCost_ge`: explicit closed-form numerical lower bound on
     `τ.leastExpectedCost` for every `UnifiedHandoverOnly` coded solution `τ` on
     `sliceMeasure (staticHyperSlice wifiArqStaticBox)`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
  hasIndepIncrements_pausedPath Tame backlog isBacklog_backlog pairOf valueAfter valueAfter_eq
  measurable_valueAfter backlogM measurable_backlogM_comp backlogM_eq backlogM_shift)
open Unisono.Spec.StreamingWorld (backlog_nonneg)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Elementary discrete Skorokhod workload inequality -/

section DiscreteSkorokhod

/-- One-step Lindley / Skorokhod upper bound: for any monotone tame `X` and `a ≤ b`,
`backlog X b ≤ max (backlog X a - (b - a)) 0 + (X b - X a)`. -/
theorem backlog_le_max_sub_add {X : Time → ℝ} (ht : Tame X) (hm : Monotone X) {a b : Time}
    (_hab : a ≤ b) :
    backlog X b ≤ max (backlog X a - (b - a)) 0 + (X b - X a) := by
  refine (isBacklog_backlog ht hm b).2 ?_
  rintro _ ⟨u, hub, rfl⟩
  rcases le_total u a with hua | hau
  · have hba : X a - X u - (a - u) ≤ backlog X a :=
      (isBacklog_backlog ht hm a).1 ⟨u, hua, rfl⟩
    have hmax : backlog X a - (b - a) ≤ max (backlog X a - (b - a)) 0 := le_max_left _ _
    linarith
  · have hXu : X a ≤ X u := hm hau
    have hmax : (0 : ℝ) ≤ max (backlog X a - (b - a)) 0 := le_max_right _ _
    linarith

/-- One-step discrete busy-time inequality: for any monotone tame `X` and `a ≤ b`,
`min (backlog X a) (b - a) ≤ backlog X a - backlog X b + (X b - X a)`. -/
theorem backlog_min_step_le {X : Time → ℝ} (ht : Tame X) (hm : Monotone X) {a b : Time}
    (hab : a ≤ b) :
    min (backlog X a) (b - a) ≤ backlog X a - backlog X b + (X b - X a) := by
  have hstep := backlog_le_max_sub_add ht hm hab
  rcases le_total (b - a) (backlog X a) with hge | hle
  · rw [min_eq_right hge]
    rw [max_eq_left (sub_nonneg.mpr hge)] at hstep
    linarith
  · rw [min_eq_left hle]
    rw [max_eq_right (sub_nonpos.mpr hle)] at hstep
    linarith

/-- Telescoping discrete busy-time inequality over `N` uniform steps of size `h ≥ 0`:
`∑ k < N, min (backlog X (k * h)) h ≤ backlog X 0 + (X (N * h) - X 0)`. -/
theorem backlog_sum_min_le {X : Time → ℝ} (ht : Tame X) (hm : Monotone X) {h : ℝ} (hh : 0 ≤ h)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, min (backlog X ((k : ℝ) * h)) h
      ≤ backlog X 0 + (X ((N : ℝ) * h) - X 0) := by
  have htel : ∑ k ∈ Finset.range N, min (backlog X ((k : ℝ) * h)) h
      ≤ backlog X 0 - backlog X ((N : ℝ) * h) + (X ((N : ℝ) * h) - X 0) := by
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep := backlog_min_step_le ht hm
          (a := (n : ℝ) * h) (b := ((n + 1 : ℕ) : ℝ) * h)
          (by push_cast; nlinarith)
        have hdiff : ((n + 1 : ℕ) : ℝ) * h - (n : ℝ) * h = h := by push_cast; ring
        rw [hdiff] at hstep
        linarith
  linarith [backlog_nonneg X ((N : ℝ) * h)]

end DiscreteSkorokhod

/-! ## Section 2: Stationary link-pause workload bound under `condMeasure` -/

section StationaryLinkPauseBound

private theorem gaussianReal_Ioi_le_exp {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal (Real.exp (-(a ^ 2) / 2)) := by
  have hpt : ∀ x : ℝ, (Set.Ioi a).indicator (fun _ => (1 : ℝ≥0∞)) x
      ≤ ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp (a * x)) := fun x => by
    by_cases hx : x ∈ Set.Ioi a
    · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hx])
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  calc gaussianReal 0 1 (Set.Ioi a)
      = ∫⁻ x, (Set.Ioi a).indicator (fun _ => (1 : ℝ≥0∞)) x ∂(gaussianReal 0 1) := by
          rw [lintegral_indicator measurableSet_Ioi, setLIntegral_one]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp (a * x))
          ∂(gaussianReal 0 1) := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2)))
          * ∫⁻ x, ENNReal.ofReal (Real.exp (a * x)) ∂(gaussianReal 0 1) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
          have hint : Integrable (fun x : ℝ => Real.exp (a * x)) (gaussianReal 0 1) :=
            integrable_exp_mul_gaussianReal _
          rw [← ofReal_integral_eq_lintegral_ofReal hint
              (ae_of_all _ fun _ => (Real.exp_pos _).le),
            integral_exp_mul_gaussianReal]
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2) / 2)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring

private theorem gaussianReal_Iio_neg_le_exp {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 1 (Set.Iio (-a)) ≤ ENNReal.ofReal (Real.exp (-(a ^ 2) / 2)) := by
  have hpt : ∀ x : ℝ, (Set.Iio (-a)).indicator (fun _ => (1 : ℝ≥0∞)) x
      ≤ ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp ((-a) * x)) := fun x => by
    by_cases hx : x ∈ Set.Iio (-a)
    · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_Iio.mp hx])
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  calc gaussianReal 0 1 (Set.Iio (-a))
      = ∫⁻ x, (Set.Iio (-a)).indicator (fun _ => (1 : ℝ≥0∞)) x ∂(gaussianReal 0 1) := by
          rw [lintegral_indicator measurableSet_Iio, setLIntegral_one]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp ((-a) * x))
          ∂(gaussianReal 0 1) := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2)))
          * ∫⁻ x, ENNReal.ofReal (Real.exp ((-a) * x)) ∂(gaussianReal 0 1) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp ((-a) ^ 2 / 2)) := by
          have hint : Integrable (fun x : ℝ => Real.exp ((-a) * x)) (gaussianReal 0 1) :=
            integrable_exp_mul_gaussianReal _
          rw [← ofReal_integral_eq_lintegral_ofReal hint
              (ae_of_all _ fun _ => (Real.exp_pos _).le),
            integral_exp_mul_gaussianReal]
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2) / 2)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring

private theorem gaussianReal_Icc_zero_one_ge :
    ENNReal.ofReal (1 / 6) ≤ gaussianReal 0 1 (Set.Icc (0 : ℝ) 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  have hpdf : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (1 / 6) ≤ gaussianPDF 0 1 x := fun x hx => by
    unfold gaussianPDF gaussianPDFReal
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(x ^ 2) / 2) := by
      have hx2 : -(1 / 2 : ℝ) ≤ -(x ^ 2) / 2 := by nlinarith [hx.1, hx.2]
      calc (1 / 2 : ℝ) = -(1 / 2) + 1 := by norm_num
        _ ≤ Real.exp (-(1 / 2)) := Real.add_one_le_exp _
        _ ≤ Real.exp (-(x ^ 2) / 2) := Real.exp_le_exp.mpr hx2
    have hsqrt : Real.sqrt (2 * Real.pi) ≤ 3 := by
      have hsq : 2 * Real.pi ≤ (3 : ℝ) ^ 2 := by linarith [Real.pi_le_four]
      calc Real.sqrt (2 * Real.pi) ≤ Real.sqrt ((3 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hinv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt
    nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))]
  calc ENNReal.ofReal (1 / 6) = ENNReal.ofReal (1 / 6) * volume (Set.Icc (0 : ℝ) 1) := by
          rw [Real.volume_Icc]; norm_num
    _ = ∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (1 / 6) ∂volume := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, gaussianPDF 0 1 x ∂volume :=
          setLIntegral_mono' measurableSet_Icc hpdf

private theorem gaussianReal_Icc_neg_one_one_ge :
    ENNReal.ofReal (1 / 3) ≤ gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  have hpdf : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ENNReal.ofReal (1 / 6) ≤ gaussianPDF 0 1 x := fun x hx => by
    unfold gaussianPDF gaussianPDFReal
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(x ^ 2) / 2) := by
      have hx2 : -(1 / 2 : ℝ) ≤ -(x ^ 2) / 2 := by nlinarith [hx.1, hx.2]
      calc (1 / 2 : ℝ) = -(1 / 2) + 1 := by norm_num
        _ ≤ Real.exp (-(1 / 2)) := Real.add_one_le_exp _
        _ ≤ Real.exp (-(x ^ 2) / 2) := Real.exp_le_exp.mpr hx2
    have hsqrt : Real.sqrt (2 * Real.pi) ≤ 3 := by
      have hsq : 2 * Real.pi ≤ (3 : ℝ) ^ 2 := by linarith [Real.pi_le_four]
      calc Real.sqrt (2 * Real.pi) ≤ Real.sqrt ((3 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hinv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt
    nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))]
  calc ENNReal.ofReal (1 / 3) = ENNReal.ofReal (1 / 6) * volume (Set.Icc (-1 : ℝ) 1) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
    _ = ∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (1 / 6) ∂volume := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Set.Icc (-1 : ℝ) 1, gaussianPDF 0 1 x ∂volume :=
          setLIntegral_mono' measurableSet_Icc hpdf

private theorem pauseLaw_dirac_one_zero_ge (c : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c (Measure.dirac (1 : ℝ)) {0} := by
  unfold pauseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  refine le_trans ?_ (le_tsum (f := fun n : ℕ =>
    (poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0}) 0)
  rw [smul_apply, smul_eq_mul, sumLaw, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)),
    mul_one, poissonMeasure_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, le_refl]

private theorem pauseLaw_unitExp_Ioi_ge_slice (c : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal ((c : ℝ) * Real.exp (-(c : ℝ) - a)) ≤ pauseLaw c unitExp (Set.Ioi a) := by
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Ioi]
  refine le_trans ?_ (le_tsum (f := fun n : ℕ =>
    (poissonMeasure c {n} • sumLaw unitExp n) (Set.Ioi a)) 1)
  have hsum1 : sumLaw unitExp 1 = unitExp := by simp [sumLaw]
  have hIoi : unitExp (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
    have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := by ext x; simp
    rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic]
    have hIic : unitExp (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
      unfold unitExp expMeasure gammaMeasure
      rw [withDensity_apply _ measurableSet_Iic]
      have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one a
      simp only [ha, ↓reduceIte, one_mul] at h; exact h
    rw [hIic, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    congr 1; ring
  rw [smul_apply, hsum1, smul_eq_mul, poissonMeasure_singleton, hIoi,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [show -(c : ℝ) - a = -(c : ℝ) + (-a) by ring, Real.exp_add]; ring

private theorem unitExp_Iic_zero_slice : unitExp (Set.Iic 0) = 0 := by
  unfold unitExp expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic]
  have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one 0
  simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self,
    ENNReal.ofReal_zero] at h
  exact h

private theorem lintegral_pausedPath_unitExp {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∫⁻ c : Cells, ENNReal.ofReal (pausedPath c Λ) ∂(cellsLaw 1 unitExp)
      = ENNReal.ofReal Λ := by
  have hlaw : HasLaw (fun c : Cells => pausedPath c Λ) (pauseLaw (Real.toNNReal Λ) unitExp)
      (cellsLaw 1 unitExp) := by
    have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero_slice hΛ
    have h0 : (fun c : Cells => pausedPath c Λ - pausedPath c 0) = fun c => pausedPath c Λ :=
      funext fun c => by rw [pausedPath_zero, sub_zero]
    rw [h0] at h
    simpa using h
  have hcomp : ∫⁻ c : Cells, ENNReal.ofReal (pausedPath c Λ) ∂(cellsLaw 1 unitExp)
      = ∫⁻ x : ℝ, ENNReal.ofReal x ∂(pauseLaw (Real.toNNReal Λ) unitExp) := by
    rw [← hlaw.map_eq, lintegral_map ENNReal.measurable_ofReal (measurable_pausedPath Λ)]
  rw [hcomp, pauseLaw_unitExp_lintegral_id]
  simp only [Real.coe_toNNReal Λ hΛ]

private theorem softmaxLoad_pos_s (a : Fin 2 → ℝ) (k : Fin 2) : 0 < softmaxLoad a k := by
  unfold softmaxLoad
  have h1 : (0 : ℝ) < Real.exp (a k) := Real.exp_pos (a k)
  have h2 : (0 : ℝ) ≤ ∑ l : Fin 2, Real.exp (a l) :=
    Finset.sum_nonneg fun l _ => (Real.exp_pos (a l)).le
  positivity

private theorem softmaxLoad_le_one_s (a : Fin 2 → ℝ) (k : Fin 2) : softmaxLoad a k ≤ 1 := by
  unfold softmaxLoad
  have h1 : (0 : ℝ) < Real.exp (a k) := Real.exp_pos (a k)
  have hle : Real.exp (a k) ≤ ∑ l : Fin 2, Real.exp (a l) :=
    Finset.single_le_sum (fun l _ => (Real.exp_pos (a l)).le) (Finset.mem_univ k)
  rw [div_le_one (by linarith)]
  linarith

private theorem linkBlockLoad_pos_s [DecidableEq H] (θ : HyperPaths H R) (i j : H) (m : ℤ)
    (u : Time) (k : Fin 2) : 0 < PathSample.linkBlockLoad θ i j m u k :=
  mul_pos (by norm_num) (softmaxLoad_pos_s _ k)

private theorem linkBlockLoad_le_quarter_s [DecidableEq H] (θ : HyperPaths H R) (i j : H) (m : ℤ)
    (u : Time) (k : Fin 2) : PathSample.linkBlockLoad θ i j m u k ≤ 1 / 4 := by
  unfold PathSample.linkBlockLoad
  have h := softmaxLoad_le_one_s
    (fun l : Fin 2 => if l = 0 then
        (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
            * Real.tanh (PathSample.linkGP θ i j 0 u)
      else
        (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
            * Real.tanh (PathSample.linkGP θ i j 1 u)) k
  linarith

private theorem intervalIntegrable_finset_sum_s {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have heq : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u :=
        funext fun u => Finset.sum_insert hx
      rw [heq]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_s {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
        (intervalIntegrable_finset_sum_s s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem continuousWithinAt_finset_sum_s {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {A : Set ℝ} {t : ℝ} (hf : ∀ i ∈ s, ContinuousWithinAt (f i) A t) :
    ContinuousWithinAt (fun u => ∑ i ∈ s, f i u) A t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert x s hx ih =>
      have heq : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u :=
        funext fun u => Finset.sum_insert hx
      rw [heq]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- For EVERY static hyperparameter `θ_s` and EVERY dynamic hyperparameter `θ_d`, the expected
increment of `linkPausedRaw` over `[0, T]` (`T ≥ 0`) under `dynMeasure` is at most `(1 / 4) * T`.
-/
theorem lintegral_linkPausedRaw_sub_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R) (θ_d : DynHyperSpace H R) {T : Time} (hT : 0 ≤ T) :
    let θ := assembleHyper (extractStaticHyper θ_s) (extractDynHyper θ_d)
    ∫⁻ ω : DynSpace H R,
        ENNReal.ofReal (linkPausedRaw θ (extractDyn ω) i j T
          - linkPausedRaw θ (extractDyn ω) i j 0) ∂dynMeasure
      ≤ ENNReal.ofReal ((1 / 4 : ℝ) * T) := by
  intro θ
  have hne_dyn : (Set.univ : Set (DynSpace H R)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : (dynMeasure (H := H) (R := R)) Set.univ = 1 := measure_univ
    rw [h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀, -⟩ := hne_dyn
  have hmod_cont : ∀ k : Fin 7, Continuous (θ (.linkModGP i j k)) := fun k => by
    have h1 : θ (.linkModGP i j k)
        = extractHyper (assembleRaw θ_s (θ_d, ω₀)).1 (.linkModGP i j k) :=
      (congrFun (congrArg Prod.fst (extractPaths_assembleRaw θ_s (θ_d, ω₀)))
        (.linkModGP i j k)).symm
    rw [h1]
    exact (extractRegular (assembleRaw θ_s (θ_d, ω₀)).1 ω₀).linkMod_cont i j k
  set sw := θ (.swLinkCells i j)
  set lamSw := PathSample.linkSwRate θ i j
  have hsw0 : sw 0 = 0 := pausedPath_zero _
  have hswm : Monotone sw := pausedPath_monotone _
  have hlam : 0 ≤ lamSw := (PathSample.logNorm_pos _ _ _).le
  have hrg0 : regimeIdx sw lamSw 0 = 0 := by
    unfold regimeIdx; rw [mul_zero, hsw0]; norm_num
  have hrgT_nn : 0 ≤ regimeIdx sw lamSw T := by
    rw [← hrg0]; exact regimeIdx_mono hswm hlam hT
  set r₁ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.linkPauseWeight θ i j m
    let μ := w * PathSample.linkPauseMean₁ θ i j m + (1 - w) * PathSample.linkPauseMean₂ θ i j m
    w * PathSample.linkBlockLoad θ i j m t 0 / μ
  set r₂ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.linkPauseWeight θ i j m
    let μ := w * PathSample.linkPauseMean₁ θ i j m + (1 - w) * PathSample.linkPauseMean₂ θ i j m
    (1 - w) * PathSample.linkBlockLoad θ i j m t 0 / μ
  set S : Finset ℤ := Finset.Icc 0 (regimeIdx sw lamSw T)
  have hraw0 : ∀ ω : DynSpace H R, linkPausedRaw θ (extractDyn ω) i j 0 = 0 := fun ω => by
    unfold linkPausedRaw
    exact switchedCoxRaw_zero _ _ _ _ _ (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
  have hrawT : ∀ ω : DynSpace H R,
      linkPausedRaw θ (extractDyn ω) i j T
        = ∑ m ∈ S, (PathSample.linkPauseMean₁ θ i j m
              * pausedPath (ω (.linkPauseCells i j 0 m)) (regimeCumIntensity sw lamSw r₁ m T)
            + PathSample.linkPauseMean₂ θ i j m
              * pausedPath (ω (.linkPauseCells i j 1 m)) (regimeCumIntensity sw lamSw r₂ m T)) :=
    fun ω => by
      unfold linkPausedRaw switchedCoxRaw
      rw [min_eq_left hrgT_nn, max_eq_right hrgT_nn]; rfl
  have hI_nn : ∀ (ph : Fin 2) (m : ℤ),
      0 ≤ regimeCumIntensity sw lamSw (if ph = 0 then r₁ else r₂) m T := fun ph m => by
    unfold regimeCumIntensity
    refine intervalIntegral.integral_nonneg hT fun u _ => ?_
    by_cases hrg : regimeIdx sw lamSw u = m
    · rw [ite_eq_left hrg]
      have hw0 : 0 < PathSample.linkPauseWeight θ i j m := sigmoid_pos _
      have hw1 : 0 < 1 - PathSample.linkPauseWeight θ i j m := sub_pos.mpr (sigmoid_lt_one _)
      have hm1 : 0 < PathSample.linkPauseMean₁ θ i j m := PathSample.logNorm_pos _ _ _
      have hm2 : 0 < PathSample.linkPauseMean₂ θ i j m := PathSample.logNorm_pos _ _ _
      have hld := linkBlockLoad_pos_s θ i j m u 0
      have hden : 0 < PathSample.linkPauseWeight θ i j m * PathSample.linkPauseMean₁ θ i j m
          + (1 - PathSample.linkPauseWeight θ i j m) * PathSample.linkPauseMean₂ θ i j m :=
        add_pos (mul_pos hw0 hm1) (mul_pos hw1 hm2)
      fin_cases ph
      · exact div_nonneg (mul_nonneg hw0.le hld.le) hden.le
      · exact div_nonneg (mul_nonneg hw1.le hld.le) hden.le
    · rw [ite_eq_right hrg]
  have hm_term : ∀ m : ℤ, Measurable fun ω : DynSpace H R =>
      ENNReal.ofReal (PathSample.linkPauseMean₁ θ i j m
          * pausedPath (ω (.linkPauseCells i j 0 m)) (regimeCumIntensity sw lamSw r₁ m T))
        + ENNReal.ofReal (PathSample.linkPauseMean₂ θ i j m
          * pausedPath (ω (.linkPauseCells i j 1 m)) (regimeCumIntensity sw lamSw r₂ m T)) :=
    fun m =>
      (((measurable_pausedPath _).comp
        (measurable_pi_apply (DynCoord.linkPauseCells i j 0 m))).const_mul _).ennreal_ofReal.add
      (((measurable_pausedPath _).comp
        (measurable_pi_apply (DynCoord.linkPauseCells i j 1 m))).const_mul _).ennreal_ofReal
  have heval : ∀ (ph : Fin 2) (m : ℤ) (mean : ℝ) (hmean : 0 ≤ mean) (Λ : ℝ) (hΛ : 0 ≤ Λ),
      ∫⁻ ω : DynSpace H R, ENNReal.ofReal (mean * pausedPath (ω (.linkPauseCells i j ph m)) Λ)
          ∂dynMeasure
        = ENNReal.ofReal (mean * Λ) := fun ph m mean hmean Λ hΛ => by
    have hlaw : Measure.map (fun ω : DynSpace H R => ω (.linkPauseCells i j ph m)) dynMeasure
        = cellsLaw 1 unitExp := by
      unfold dynMeasure
      exact (measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R))
        (.linkPauseCells i j ph m)).map_eq
    have h1 : ∀ ω : DynSpace H R,
        ENNReal.ofReal (mean * pausedPath (ω (.linkPauseCells i j ph m)) Λ)
        = ENNReal.ofReal mean * ENNReal.ofReal (pausedPath (ω (.linkPauseCells i j ph m)) Λ) :=
      fun _ => ENNReal.ofReal_mul hmean
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcomp : ∫⁻ ω : DynSpace H R, ENNReal.ofReal (pausedPath (ω (.linkPauseCells i j ph m)) Λ)
          ∂dynMeasure
        = ∫⁻ c : Cells, ENNReal.ofReal (pausedPath c Λ) ∂(cellsLaw 1 unitExp) := by
      rw [← hlaw, lintegral_map (f := fun c : Cells => ENNReal.ofReal (pausedPath c Λ))
        (ENNReal.measurable_ofReal.comp (measurable_pausedPath Λ))
        (measurable_pi_apply (DynCoord.linkPauseCells i j ph m))]
    rw [hcomp, lintegral_pausedPath_unitExp hΛ, ← ENNReal.ofReal_mul hmean]
  have hsum_load : ∑ m ∈ S,
      (PathSample.linkPauseMean₁ θ i j m * regimeCumIntensity sw lamSw r₁ m T
        + PathSample.linkPauseMean₂ θ i j m * regimeCumIntensity sw lamSw r₂ m T)
      ≤ (1 / 4 : ℝ) * T := by
    have hterm_eq : ∀ m ∈ S,
        PathSample.linkPauseMean₁ θ i j m * regimeCumIntensity sw lamSw r₁ m T
          + PathSample.linkPauseMean₂ θ i j m * regimeCumIntensity sw lamSw r₂ m T
        = ∫ u in (0 : ℝ)..T,
            if regimeIdx sw lamSw u = m then PathSample.linkBlockLoad θ i j m u 0 else 0 :=
      fun m _ => by
        unfold regimeCumIntensity
        have hcont_ld : Continuous fun u => PathSample.linkBlockLoad θ i j m u 0 := by
          unfold PathSample.linkBlockLoad softmaxLoad
          have hgp : ∀ k : Fin 7, Continuous fun u => PathSample.linkGP θ i j k u := fun k => by
            unfold PathSample.linkGP
            exact (hmod_cont k).comp (continuous_id.div_const _)
          have hden : ∀ u, (0 : ℝ) < 1 + ∑ l : Fin 2, Real.exp (if l = 0 then
              (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
                + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
                  * Real.tanh (PathSample.linkGP θ i j 0 u)
              else
              (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
                + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
                  * Real.tanh (PathSample.linkGP θ i j 1 u)) := fun u => by
            have := Finset.sum_nonneg (s := Finset.univ) fun l : Fin 2 => fun _ =>
              (Real.exp_pos (if l = 0 then
                (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
                  + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
                    * Real.tanh (PathSample.linkGP θ i j 0 u)
                else
                (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
                  + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
                    * Real.tanh (PathSample.linkGP θ i j 1 u))).le
            linarith
          refine continuous_const.mul (Continuous.div ?_ ?_ fun u => (hden u).ne')
          · simp only [↓reduceIte]
            exact Real.continuous_exp.comp (continuous_const.add
              (continuous_const.mul (StreamingWorld.continuous_tanh.comp (hgp 0))))
          · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
            refine continuous_const.add ((Real.continuous_exp.comp (continuous_const.add
              (continuous_const.mul (StreamingWorld.continuous_tanh.comp (hgp 0))))).add
              (Real.continuous_exp.comp (continuous_const.add
              (continuous_const.mul (StreamingWorld.continuous_tanh.comp (hgp 1))))))
        have hint_ind : ∀ f : Time → ℝ, Continuous f →
            IntervalIntegrable (fun u => if regimeIdx sw lamSw u = m then f u else 0)
              volume 0 T := fun f hf => by
          have hm_rg : Measurable fun u : ℝ => regimeIdx sw lamSw u :=
            Int.measurable_floor.comp ((hswm.measurable).comp (measurable_const.mul measurable_id))
          have hmeas : Measurable fun u : ℝ => if regimeIdx sw lamSw u = m then f u else 0 :=
            Measurable.ite (hm_rg (measurableSet_singleton m)) hf.measurable measurable_const
          obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
            (f := f) (s := Set.uIcc (0 : ℝ) T) hf.continuousOn
          refine IntervalIntegrable.mono_fun' (g := fun _ => max 0 M)
            intervalIntegrable_const hmeas.aestronglyMeasurable ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with u hu
          split_ifs
          · exact (hM u (Set.uIoc_subset_uIcc hu)).trans (le_max_right _ _)
          · simp
        have hc1 : Continuous (r₁ m) := (hcont_ld.const_mul _).div_const _
        have hc2 : Continuous (r₂ m) := (hcont_ld.const_mul _).div_const _
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hint_ind (r₁ m) hc1).const_mul _)
            ((hint_ind (r₂ m) hc2).const_mul _)]
        refine intervalIntegral.integral_congr fun u _ => ?_
        split_ifs
        · dsimp only [r₁, r₂]
          have hμ_pos : 0 < PathSample.linkPauseWeight θ i j m * PathSample.linkPauseMean₁ θ i j m
              + (1 - PathSample.linkPauseWeight θ i j m) * PathSample.linkPauseMean₂ θ i j m := by
            have hw0 : 0 < PathSample.linkPauseWeight θ i j m := sigmoid_pos _
            have hw1 : 0 < 1 - PathSample.linkPauseWeight θ i j m := sub_pos.mpr (sigmoid_lt_one _)
            have hm1 : 0 < PathSample.linkPauseMean₁ θ i j m := PathSample.logNorm_pos _ _ _
            have hm2 : 0 < PathSample.linkPauseMean₂ θ i j m := PathSample.logNorm_pos _ _ _
            positivity
          field_simp [hμ_pos.ne']
          rw [mul_div_cancel_right₀ _ (by linarith)]
        · ring
    rw [Finset.sum_congr rfl hterm_eq]
    have hint_m : ∀ m ∈ S, IntervalIntegrable (fun u =>
        if regimeIdx sw lamSw u = m then PathSample.linkBlockLoad θ i j m u 0 else 0)
        volume 0 T := fun m _ => by
      have hm_rg : Measurable fun u : ℝ => regimeIdx sw lamSw u :=
        Int.measurable_floor.comp ((hswm.measurable).comp (measurable_const.mul measurable_id))
      have hld_m : Measurable fun u : ℝ => PathSample.linkBlockLoad θ i j m u 0 := by
        unfold PathSample.linkBlockLoad softmaxLoad
        have hgp : ∀ k : Fin 7, Measurable fun u => PathSample.linkGP θ i j k u := fun k => by
          unfold PathSample.linkGP
          exact ((hmod_cont k).comp (continuous_id.div_const _)).measurable
        refine measurable_const.mul (Measurable.div ?_ ?_)
        · simp only [↓reduceIte]
          exact Real.continuous_exp.measurable.comp (measurable_const.add
            (measurable_const.mul (StreamingWorld.continuous_tanh.measurable.comp (hgp 0))))
        · refine measurable_const.add (Finset.measurable_sum Finset.univ fun l _ => ?_)
          by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte]
          · exact Real.continuous_exp.measurable.comp (measurable_const.add
              (measurable_const.mul (StreamingWorld.continuous_tanh.measurable.comp (hgp 0))))
          · exact Real.continuous_exp.measurable.comp (measurable_const.add
              (measurable_const.mul (StreamingWorld.continuous_tanh.measurable.comp (hgp 1))))
      refine IntervalIntegrable.mono_fun' (g := fun _ => (1 / 4 : ℝ))
        intervalIntegrable_const
        (Measurable.ite (hm_rg (measurableSet_singleton m)) hld_m
          measurable_const).aestronglyMeasurable
        ?_
      filter_upwards with u
      split_ifs
      · rw [Real.norm_of_nonneg (linkBlockLoad_pos_s θ i j m u 0).le]
        exact linkBlockLoad_le_quarter_s θ i j m u 0
      · simp
    rw [← intervalIntegral_finset_sum_s S hint_m]
    have hpt_sum : ∀ u ∈ Set.Icc (0 : ℝ) T,
        (∑ m ∈ S, if regimeIdx sw lamSw u = m then PathSample.linkBlockLoad θ i j m u 0 else 0)
        ≤ 1 / 4 := fun u hu => by
      have hm_in : regimeIdx sw lamSw u ∈ S := Finset.mem_Icc.mpr
        ⟨by rw [← hrg0]; exact regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
      rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u)
        (fun m => PathSample.linkBlockLoad θ i j m u 0), ite_eq_left hm_in]
      exact linkBlockLoad_le_quarter_s θ i j _ u 0
    calc ∫ u in (0 : ℝ)..T, ∑ m ∈ S,
            (if regimeIdx sw lamSw u = m then PathSample.linkBlockLoad θ i j m u 0 else 0)
        ≤ ∫ _u in (0 : ℝ)..T, (1 / 4 : ℝ) :=
          intervalIntegral.integral_mono_on hT (intervalIntegrable_finset_sum_s S hint_m)
            intervalIntegrable_const hpt_sum
      _ = (1 / 4 : ℝ) * T := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hpt_ω : ∀ ω : DynSpace H R,
      ENNReal.ofReal (linkPausedRaw θ (extractDyn ω) i j T - linkPausedRaw θ (extractDyn ω) i j 0)
      ≤ ∑ m ∈ S, (ENNReal.ofReal (PathSample.linkPauseMean₁ θ i j m
            * pausedPath (ω (.linkPauseCells i j 0 m)) (regimeCumIntensity sw lamSw r₁ m T))
          + ENNReal.ofReal (PathSample.linkPauseMean₂ θ i j m
            * pausedPath (ω (.linkPauseCells i j 1 m)) (regimeCumIntensity sw lamSw r₂ m T))) :=
    fun ω => by
      rw [hraw0 ω, sub_zero, hrawT ω]
      have hnn_m : ∀ m ∈ S, 0 ≤ PathSample.linkPauseMean₁ θ i j m
            * pausedPath (ω (.linkPauseCells i j 0 m)) (regimeCumIntensity sw lamSw r₁ m T)
          + PathSample.linkPauseMean₂ θ i j m
            * pausedPath (ω (.linkPauseCells i j 1 m)) (regimeCumIntensity sw lamSw r₂ m T) :=
        fun m _ => by
          have hm1 : 0 ≤ PathSample.linkPauseMean₁ θ i j m := (PathSample.logNorm_pos _ _ _).le
          have hm2 : 0 ≤ PathSample.linkPauseMean₂ θ i j m := (PathSample.logNorm_pos _ _ _).le
          have hp1 : 0 ≤ pausedPath (ω (.linkPauseCells i j 0 m))
              (regimeCumIntensity sw lamSw r₁ m T) := by
            rw [← pausedPath_zero (ω (.linkPauseCells i j 0 m))]
            exact pausedPath_monotone _ (by simpa using hI_nn 0 m)
          have hp2 : 0 ≤ pausedPath (ω (.linkPauseCells i j 1 m))
              (regimeCumIntensity sw lamSw r₂ m T) := by
            rw [← pausedPath_zero (ω (.linkPauseCells i j 1 m))]
            exact pausedPath_monotone _ (by simpa using hI_nn 1 m)
          exact add_nonneg (mul_nonneg hm1 hp1) (mul_nonneg hm2 hp2)
      rw [ENNReal.ofReal_sum_of_nonneg hnn_m]
      exact Finset.sum_le_sum fun m _ => ENNReal.ofReal_add_le
  calc ∫⁻ ω : DynSpace H R,
          ENNReal.ofReal (linkPausedRaw θ (extractDyn ω) i j T
            - linkPausedRaw θ (extractDyn ω) i j 0) ∂dynMeasure
      ≤ ∫⁻ ω : DynSpace H R, ∑ m ∈ S,
          (ENNReal.ofReal (PathSample.linkPauseMean₁ θ i j m
              * pausedPath (ω (.linkPauseCells i j 0 m)) (regimeCumIntensity sw lamSw r₁ m T))
            + ENNReal.ofReal (PathSample.linkPauseMean₂ θ i j m
              * pausedPath (ω (.linkPauseCells i j 1 m)) (regimeCumIntensity sw lamSw r₂ m T)))
          ∂dynMeasure := lintegral_mono hpt_ω
    _ = ∑ m ∈ S, ∫⁻ ω : DynSpace H R,
          (ENNReal.ofReal (PathSample.linkPauseMean₁ θ i j m
              * pausedPath (ω (.linkPauseCells i j 0 m)) (regimeCumIntensity sw lamSw r₁ m T))
            + ENNReal.ofReal (PathSample.linkPauseMean₂ θ i j m
              * pausedPath (ω (.linkPauseCells i j 1 m)) (regimeCumIntensity sw lamSw r₂ m T)))
          ∂dynMeasure := lintegral_finsetSum _ fun m _ => hm_term m
    _ = ∑ m ∈ S,
          (ENNReal.ofReal (PathSample.linkPauseMean₁ θ i j m * regimeCumIntensity sw lamSw r₁ m T)
            + ENNReal.ofReal (PathSample.linkPauseMean₂ θ i j m
                * regimeCumIntensity sw lamSw r₂ m T)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have hm2_meas : Measurable fun ω : DynSpace H R =>
              ENNReal.ofReal (PathSample.linkPauseMean₂ θ i j m
                * pausedPath (ω (.linkPauseCells i j 1 m)) (regimeCumIntensity sw lamSw r₂ m T)) :=
            (((measurable_pausedPath _).comp
              (measurable_pi_apply (DynCoord.linkPauseCells i j 1 m))).const_mul _).ennreal_ofReal
          rw [lintegral_add_right _ hm2_meas]
          have hm1 : 0 ≤ PathSample.linkPauseMean₁ θ i j m := (PathSample.logNorm_pos _ _ _).le
          have hm2 : 0 ≤ PathSample.linkPauseMean₂ θ i j m := (PathSample.logNorm_pos _ _ _).le
          rw [heval 0 m _ hm1 _ (by simpa using hI_nn 0 m),
            heval 1 m _ hm2 _ (by simpa using hI_nn 1 m)]
    _ = ENNReal.ofReal (∑ m ∈ S,
          (PathSample.linkPauseMean₁ θ i j m * regimeCumIntensity sw lamSw r₁ m T
            + PathSample.linkPauseMean₂ θ i j m * regimeCumIntensity sw lamSw r₂ m T)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          · refine Finset.sum_congr rfl fun m _ => ?_
            have hm1 : 0 ≤ PathSample.linkPauseMean₁ θ i j m := (PathSample.logNorm_pos _ _ _).le
            have hm2 : 0 ≤ PathSample.linkPauseMean₂ θ i j m := (PathSample.logNorm_pos _ _ _).le
            have hi1 : 0 ≤ regimeCumIntensity sw lamSw r₁ m T := by simpa using hI_nn 0 m
            have hi2 : 0 ≤ regimeCumIntensity sw lamSw r₂ m T := by simpa using hI_nn 1 m
            exact (ENNReal.ofReal_add (mul_nonneg hm1 hi1) (mul_nonneg hm2 hi2)).symm
          · intro m _
            have hm1 : 0 ≤ PathSample.linkPauseMean₁ θ i j m := (PathSample.logNorm_pos _ _ _).le
            have hm2 : 0 ≤ PathSample.linkPauseMean₂ θ i j m := (PathSample.logNorm_pos _ _ _).le
            have hi1 : 0 ≤ regimeCumIntensity sw lamSw r₁ m T := by simpa using hI_nn 0 m
            have hi2 : 0 ≤ regimeCumIntensity sw lamSw r₂ m T := by simpa using hI_nn 1 m
            exact add_nonneg (mul_nonneg hm1 hi1) (mul_nonneg hm2 hi2)
    _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * T) := ENNReal.ofReal_le_ofReal hsum_load

/-- Self-contained right-continuity & monotonicity & time-shift lemmas for `linkPausedRaw`. -/
private theorem linkPauseRate_props_s [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) (ph : Fin 2) (m : ℤ) :
    Continuous (linkPauseRate θ i j ph m)
      ∧ (∀ u, 0 ≤ linkPauseRate θ i j ph m u)
      ∧ ∃ M, ∀ u, linkPauseRate θ i j ph m u ≤ M := by
  have hw0 := sigmoid_pos (3 / 2 + 1 / 2 * θ (.linkRegimeParam i j 6 m))
  have hw1 := sigmoid_lt_one (3 / 2 + 1 / 2 * θ (.linkRegimeParam i j 6 m))
  have hm1 := PathSample.logNorm_pos (Real.log (10 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
    (2 / 5) (θ (.linkRegimeParam i j 4 m))
  have hm2 := PathSample.logNorm_pos (Real.log (50 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
    (2 / 5) (θ (.linkRegimeParam i j 5 m))
  have hμ : 0 < PathSample.linkPauseWeight θ i j m * PathSample.linkPauseMean₁ θ i j m
      + (1 - PathSample.linkPauseWeight θ i j m) * PathSample.linkPauseMean₂ θ i j m := by
    unfold PathSample.linkPauseWeight PathSample.linkPauseMean₁ PathSample.linkPauseMean₂
    positivity
  have hcont_ld : Continuous fun u => PathSample.linkBlockLoad θ i j m u 0 := by
    unfold PathSample.linkBlockLoad softmaxLoad
    have hgp : ∀ k : Fin 7, Continuous fun u => PathSample.linkGP θ i j k u := fun k => by
      unfold PathSample.linkGP
      exact (hreg.linkMod_cont i j k).comp (continuous_id.div_const _)
    have hden : ∀ u, (0 : ℝ) < 1 + ∑ l : Fin 2, Real.exp (if l = 0 then
        (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
            * Real.tanh (PathSample.linkGP θ i j 0 u)
        else
        (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
            * Real.tanh (PathSample.linkGP θ i j 1 u)) := fun u => by
      have := Finset.sum_nonneg (s := Finset.univ) fun l : Fin 2 => fun _ =>
        (Real.exp_pos (if l = 0 then
          (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
            + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP θ i j 0 u)
          else
          (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
            + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP θ i j 1 u))).le
      linarith
    refine continuous_const.mul (Continuous.div ?_ ?_ fun u => (hden u).ne')
    · simp only [↓reduceIte]
      exact Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul (StreamingWorld.continuous_tanh.comp (hgp 0))))
    · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
      refine continuous_const.add ((Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul (StreamingWorld.continuous_tanh.comp (hgp 0))))).add
        (Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul (StreamingWorld.continuous_tanh.comp (hgp 1))))))
  refine ⟨by unfold linkPauseRate; exact (hcont_ld.const_mul _).div_const _, fun u => ?_,
    (if ph = 0 then PathSample.linkPauseWeight θ i j m
      else 1 - PathSample.linkPauseWeight θ i j m) * (1 / 4)
      / (PathSample.linkPauseWeight θ i j m * PathSample.linkPauseMean₁ θ i j m
        + (1 - PathSample.linkPauseWeight θ i j m) * PathSample.linkPauseMean₂ θ i j m),
    fun u => ?_⟩
  · have hld := linkBlockLoad_pos_s θ i j m u 0
    unfold linkPauseRate
    unfold PathSample.linkPauseWeight PathSample.linkPauseMean₁ PathSample.linkPauseMean₂ at *
    fin_cases ph <;> positivity
  · have hld := linkBlockLoad_le_quarter_s θ i j m u 0
    unfold linkPauseRate
    have hc : 0 ≤ if ph = 0 then PathSample.linkPauseWeight θ i j m
        else 1 - PathSample.linkPauseWeight θ i j m := by
      unfold PathSample.linkPauseWeight; split_ifs <;> linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hld hc) hμ.le

private theorem linkPausedRaw_monotone_s [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) : Monotone (linkPausedRaw θ ω i j) := by
  have heq : linkPausedRaw θ ω i j = switchedCoxRaw (θ (.swLinkCells i j))
      (PathSample.linkSwRate θ i j) (linkPauseRate θ i j 0) (linkPauseRate θ i j 1)
      (PathSample.linkPauseMean₁ θ i j) (PathSample.linkPauseMean₂ θ i j)
      (fun m => ω (.linkPauseCells i j 0 m)) (fun m => ω (.linkPauseCells i j 1 m)) := rfl
  rw [heq]
  exact switchedCoxRaw_monotone (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le
    (M₁ := fun m => (linkPauseRate_props_s hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (linkPauseRate_props_s hreg i j 1 m).2.2.choose)
    (fun m => (linkPauseRate_props_s hreg i j 0 m).1)
    (fun m => (linkPauseRate_props_s hreg i j 1 m).1)
    (fun m => (linkPauseRate_props_s hreg i j 0 m).2.1)
    (fun m => (linkPauseRate_props_s hreg i j 1 m).2.1)
    (fun m => (linkPauseRate_props_s hreg i j 0 m).2.2.choose_spec)
    (fun m => (linkPauseRate_props_s hreg i j 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.linkPause_zero i j 0 m) (fun m => hreg.linkPause_zero i j 1 m)
    (fun m => hreg.linkPause_mono i j 0 m) (fun m => hreg.linkPause_mono i j 1 m)

private theorem linkPausedRaw_rightContinuous_s [DecidableEq H] {θ : HyperPaths H R}
    {ω : DynPaths H R} (hreg : PathsRegular θ ω) (hrc : PathsRightCont θ ω) (i j : H) (t : Time) :
    ContinuousWithinAt (linkPausedRaw θ ω i j) (Set.Ici t) t := by
  have heq : linkPausedRaw θ ω i j = switchedCoxRaw (θ (.swLinkCells i j))
      (PathSample.linkSwRate θ i j) (linkPauseRate θ i j 0) (linkPauseRate θ i j 1)
      (PathSample.linkPauseMean₁ θ i j) (PathSample.linkPauseMean₂ θ i j)
      (fun m => ω (.linkPauseCells i j 0 m)) (fun m => ω (.linkPauseCells i j 1 m)) := rfl
  rw [heq]
  set sw := θ (.swLinkCells i j)
  set lamSw := PathSample.linkSwRate θ i j
  have hlam : 0 ≤ lamSw := (PathSample.logNorm_pos _ _ _).le
  let S : Finset ℤ := Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw (t + 1)))
  have hcont_ci : ∀ (ph : Fin 2) (m : ℤ),
      Continuous (regimeCumIntensity sw lamSw (linkPauseRate θ i j ph) m) := fun ph m => by
    obtain ⟨hc, hnn, M, hbdd⟩ := linkPauseRate_props_s hreg i j ph m
    have hMnn : 0 ≤ M := (hnn 0).trans (hbdd 0)
    have hlip : LipschitzWith (Real.toNNReal M)
        (regimeCumIntensity sw lamSw (linkPauseRate θ i j ph) m) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      have hsub := regimeCumIntensity_sub (hreg.swLink_mono i j) hlam m hc hnn hbdd v u
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hMnn, hsub]
      have hbd : ∀ x ∈ Set.uIoc v u,
          ‖if regimeIdx sw lamSw x = m then linkPauseRate θ i j ph m x else 0‖ ≤ M :=
        fun x _ => by
          split_ifs
          · rw [Real.norm_of_nonneg (hnn x)]; exact hbdd x
          · simpa using hMnn
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    exact hlip.continuous
  have hcomp : ∀ (ph : Fin 2) (m : ℤ),
      ContinuousWithinAt (fun u => ω (.linkPauseCells i j ph m)
        (regimeCumIntensity sw lamSw (linkPauseRate θ i j ph) m u)) (Set.Ici t) t := fun ph m => by
    obtain ⟨hc, hnn, M, hbdd⟩ := linkPauseRate_props_s hreg i j ph m
    have hIc := (hcont_ci ph m).continuousWithinAt (s := Set.Ici t) (x := t)
    have hmap : Set.MapsTo (regimeCumIntensity sw lamSw (linkPauseRate θ i j ph) m) (Set.Ici t)
        (Set.Ici (regimeCumIntensity sw lamSw (linkPauseRate θ i j ph) m t)) := fun _ hu =>
      regimeCumIntensity_mono (hreg.swLink_mono i j) hlam m hc hnn hbdd hu
    exact (hrc.linkPause_rc i j ph m _).comp hIc hmap
  have hg_rc : ContinuousWithinAt (fun u => ∑ m ∈ S,
      (PathSample.linkPauseMean₁ θ i j m * ω (.linkPauseCells i j 0 m)
          (regimeCumIntensity sw lamSw (linkPauseRate θ i j 0) m u)
        + PathSample.linkPauseMean₂ θ i j m * ω (.linkPauseCells i j 1 m)
          (regimeCumIntensity sw lamSw (linkPauseRate θ i j 1) m u))) (Set.Ici t) t := by
    refine continuousWithinAt_finset_sum_s S fun m _ => ?_
    exact (continuousWithinAt_const.mul (hcomp 0 m)).add
      (continuousWithinAt_const.mul (hcomp 1 m))
  refine hg_rc.congr_of_eventuallyEq ?_ ?_
  · refine Filter.mem_of_superset (Icc_mem_nhdsGE (by linarith : t < t + 1)) fun u hu => ?_
    exact switchedCoxRaw_eq_sum (hreg.swLink_zero i j) (hreg.swLink_mono i j) hlam
      (linkPauseRate θ i j 0) (linkPauseRate θ i j 1) _ _
      (fun m => hreg.linkPause_zero i j 0 m) (fun m => hreg.linkPause_zero i j 1 m) fun m hm => by
        simp only [Finset.mem_Icc, S] at hm ⊢
        exact ⟨(min_le_min_left 0 (regimeIdx_mono (hreg.swLink_mono i j) hlam hu.1)).trans hm.1,
          hm.2.trans (max_le_max_left 0 (regimeIdx_mono (hreg.swLink_mono i j) hlam hu.2))⟩
  · exact switchedCoxRaw_eq_sum (hreg.swLink_zero i j) (hreg.swLink_mono i j) hlam
      (linkPauseRate θ i j 0) (linkPauseRate θ i j 1) _ _
      (fun m => hreg.linkPause_zero i j 0 m) (fun m => hreg.linkPause_zero i j 1 m) fun m hm => by
        simp only [Finset.mem_Icc, S] at hm ⊢
        exact ⟨hm.1, hm.2.trans (max_le_max_left 0
          (regimeIdx_mono (hreg.swLink_mono i j) hlam (by linarith : t ≤ t + 1)))⟩

private theorem linkPausedRaw_shift_s [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (i j : H) (t : Time)
    {k₀ : ℤ} (hk₀ : θ (.swLinkCells i j) (PathSample.linkSwRate θ i j * t) = (k₀ : ℝ)) (u : Time) :
    linkPausedRaw (shiftHyperPaths dep (fun _ => -t) θ)
        (shiftDynPaths dep (fun _ => -t) θ ω) i j u
      = linkPausedRaw θ ω i j (u + t) - linkPausedRaw θ ω i j t := by
  let Δ : H → ℝ := fun _ => -t
  have hk₀' : θ (.swLinkCells i j) (-(PathSample.linkSwRate θ i j * Δ i)) = (k₀ : ℝ) := by
    simpa [Δ] using hk₀
  have hk_idx : linkSwIdx θ Δ i j = k₀ := by unfold linkSwIdx; rw [hk₀', Int.floor_intCast]
  have h1 := switchedCoxRaw_shift (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le hk₀'
    (rate₁ := linkPauseRate θ i j 0) (rate₂ := linkPauseRate θ i j 1)
    (mean₁ := PathSample.linkPauseMean₁ θ i j) (mean₂ := PathSample.linkPauseMean₂ θ i j)
    (M₁ := fun m => (linkPauseRate_props_s hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (linkPauseRate_props_s hreg i j 1 m).2.2.choose)
    (fun m => (linkPauseRate_props_s hreg i j 0 m).1)
    (fun m => (linkPauseRate_props_s hreg i j 1 m).1)
    (fun m => (linkPauseRate_props_s hreg i j 0 m).2.1)
    (fun m => (linkPauseRate_props_s hreg i j 1 m).2.1)
    (fun m => (linkPauseRate_props_s hreg i j 0 m).2.2.choose_spec)
    (fun m => (linkPauseRate_props_s hreg i j 1 m).2.2.choose_spec)
    (fun m => hreg.linkPause_zero i j 0 m) (fun m => hreg.linkPause_zero i j 1 m) u
  have heq_rate : ∀ (θ' : HyperPaths H R) (ω' : DynPaths H R) (v : Time),
      linkPausedRaw θ' ω' i j v = switchedCoxRaw (θ' (.swLinkCells i j))
      (PathSample.linkSwRate θ' i j) (linkPauseRate θ' i j 0) (linkPauseRate θ' i j 1)
      (PathSample.linkPauseMean₁ θ' i j) (PathSample.linkPauseMean₂ θ' i j)
      (fun m => ω' (.linkPauseCells i j 0 m)) (fun m => ω' (.linkPauseCells i j 1 m)) v :=
    fun _ _ _ => rfl
  rw [heq_rate, heq_rate, heq_rate]
  have hm1 : PathSample.linkPauseMean₁ (shiftHyperPaths dep Δ θ) i j
      = fun m => PathSample.linkPauseMean₁ θ i j (m + k₀) := funext fun m => by rw [← hk_idx]; rfl
  have hm2 : PathSample.linkPauseMean₂ (shiftHyperPaths dep Δ θ) i j
      = fun m => PathSample.linkPauseMean₂ θ i j (m + k₀) := funext fun m => by rw [← hk_idx]; rfl
  have hw : PathSample.linkPauseWeight (shiftHyperPaths dep Δ θ) i j
      = fun m => PathSample.linkPauseWeight θ i j (m + k₀) := funext fun m => by rw [← hk_idx]; rfl
  have hlbl : ∀ m v, PathSample.linkBlockLoad (shiftHyperPaths dep Δ θ) i j m v 0
      = PathSample.linkBlockLoad θ i j (m + k₀) (v - Δ i) 0 := fun m v => by
    rw [← hk_idx]
    have hgp : ∀ idx, PathSample.linkGP (shiftHyperPaths dep Δ θ) i j idx v
        = PathSample.linkGP θ i j idx (v - Δ i) := fun idx => by
      unfold PathSample.linkGP
      have hmt : shiftHyperPaths dep Δ θ (.linkModTimeG i j idx) = θ (.linkModTimeG i j idx) := rfl
      exact congrArg (θ (.linkModGP i j idx)) (by rw [hmt]; ring)
    unfold PathSample.linkBlockLoad PathSample.xiPairNet PathSample.xiNet
    simp only [hgp]; rfl
  have hr : ∀ ph, linkPauseRate (shiftHyperPaths dep Δ θ) i j ph
      = fun m v => linkPauseRate θ i j ph (m + k₀) (v - Δ i) := fun ph => by
    funext m v; unfold linkPauseRate; rw [hw, hm1, hm2, hlbl]
  have hp : ∀ ph, (fun m => shiftDynPaths dep Δ θ ω (.linkPauseCells i j ph m))
      = fun m v => ω (.linkPauseCells i j ph (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (linkPauseRate θ i j ph) (m + k₀) (-Δ i))
        - ω (.linkPauseCells i j ph (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (linkPauseRate θ i j ph) (m + k₀) (-Δ i)) := fun ph =>
    funext fun m => funext fun v => by rw [← hk_idx]; rfl
  have hsw : (shiftHyperPaths dep Δ θ) (.swLinkCells i j)
      = fun v => θ (.swLinkCells i j) (v + -(PathSample.linkSwRate θ i j * Δ i))
        - θ (.swLinkCells i j) (-(PathSample.linkSwRate θ i j * Δ i)) := rfl
  have hlam : PathSample.linkSwRate (shiftHyperPaths dep Δ θ) i j
      = PathSample.linkSwRate θ i j := rfl
  rw [hsw, hlam, hr 0, hr 1, hm1, hm2, hp 0, hp 1]
  have hut : u - Δ i = u + t := by dsimp only [Δ]; ring
  have hnt : -Δ i = t := by dsimp only [Δ]; ring
  rw [← hut, ← hnt]
  exact h1

private theorem meas_swLink_s [DecidableEq H] (i j : H) :
    @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun θ => θ (.swLinkCells i j)) :=
  measurable_pi_apply (HyperCoord.swLinkCells (H := H) (R := R) i j)

private theorem meas_linkPauseCells_s [DecidableEq H] (i j : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.linkPauseCells i j ph m)) :=
  measurable_pi_apply (DynCoord.linkPauseCells (H := H) (R := R) i j ph m)

private theorem meas_linkModGP_s [DecidableEq H] (i j : H) (idx : Fin 7) :
    @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun θ => θ (.linkModGP i j idx)) :=
  measurable_pi_apply (HyperCoord.linkModGP (H := H) (R := R) i j idx)

private theorem measurable_xiPairNet_s [DecidableEq H] (i j : H) :
    Measurable fun θ : HyperPaths H R => PathSample.xiPairNet θ i j := by
  have hxn : ∀ h' : H, Measurable fun θ : HyperPaths H R => PathSample.xiNet θ h' := fun h' => by
    unfold PathSample.xiNet
    exact ((measurable_pi_apply (HyperCoord.xiGlobalNet (H := H) (R := R))).const_mul _).add
      ((measurable_pi_apply (HyperCoord.xiHostNet (H := H) (R := R) h')).const_mul _)
  exact (hxn i).max (hxn j)

private theorem measurable_softmaxLoad_s {α : Type*} [MeasurableSpace α] {a : α → Fin 2 → ℝ}
    (ha : ∀ k : Fin 2, Measurable fun x => a x k) (k : Fin 2) :
    Measurable fun x => softmaxLoad (a x) k := by
  unfold softmaxLoad
  exact (Real.continuous_exp.measurable.comp (ha k)).div
    (measurable_const.add (Finset.measurable_sum Finset.univ fun l _ =>
      Real.continuous_exp.measurable.comp (ha l)))

private theorem measurable_twoPhaseRate_s {α : Type*} [MeasurableSpace α]
    {w m₁ m₂ load : α → ℝ} (hw : Measurable w) (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hload : Measurable load) (ph : Fin 2) :
    Measurable fun x =>
      (if ph = 0 then w x else 1 - w x) * load x / (w x * m₁ x + (1 - w x) * m₂ x) := by
  have hnum : Measurable fun x => if ph = 0 then w x else 1 - w x := by
    by_cases hp : ph = 0 <;> simp only [hp, ↓reduceIte]
    · exact hw
    · exact measurable_const.sub hw
  exact (hnum.mul hload).div ((hw.mul hm₁).add ((measurable_const.sub hw).mul hm₂))

private theorem measurable_valueAfter_of_s {α : Type*} [MeasurableSpace α]
    {X : α → Time → ℝ} {t : α → ℝ}
    (hX : @Measurable α (Time → ℝ) _ MeasurableSpace.pi X) (ht : Measurable t) :
    Measurable fun a => valueAfter (X a) (t a) :=
  measurable_valueAfter.comp (hX.prodMk ht)

private theorem measurable_logNorm_s (μ σ : ℝ) : Measurable (PathSample.logNorm μ σ) := by
  unfold PathSample.logNorm; fun_prop

private theorem measurable_linkGPM_s [DecidableEq H] (i j : H) (idx : Fin 7) :
    Measurable fun p : HyperPaths H R × ℝ => linkGPM p.1 i j idx p.2 := by
  unfold linkGPM
  have hgp : @Measurable (HyperPaths H R × ℝ) (Time → ℝ) _ MeasurableSpace.pi
      (fun p => p.1 (.linkModGP i j idx)) := (meas_linkModGP_s i j idx).comp measurable_fst
  have hτ : Measurable fun p : HyperPaths H R × ℝ =>
      PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.linkModTimeG i j idx)) :=
    (measurable_logNorm_s _ _).comp
      ((measurable_pi_apply (HyperCoord.linkModTimeG i j idx)).comp measurable_fst)
  exact measurable_valueAfter_of_s hgp (measurable_snd.div hτ)

private theorem measurable_linkBlockLoadM_s [DecidableEq H] (i j : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : HyperPaths H R × ℝ => linkBlockLoadM p.1 i j m p.2 k := by
  unfold linkBlockLoadM
  refine measurable_const.mul (measurable_softmaxLoad_s (fun l => ?_) k)
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
    (measurable_xiPairNet_s i j).comp measurable_fst
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte]
    have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.linkRegimeParam i j 0 m) :=
      (measurable_pi_apply _).comp measurable_fst
    have hc : Measurable fun p : HyperPaths H R × ℝ =>
        sigmoid ((1 / 2) * p.1 (.linkRegimeParam i j 1 m)) :=
      measurable_sigmoid.comp (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))
    have hd := StreamingWorld.continuous_tanh.measurable.comp (measurable_linkGPM_s (R := R) i j 0)
    exact ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul hb)).add
      (hc.mul hd)
  · simp only [hl, ↓reduceIte]
    have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.linkRegimeParam i j 2 m) :=
      (measurable_pi_apply _).comp measurable_fst
    have hc : Measurable fun p : HyperPaths H R × ℝ =>
        sigmoid ((1 / 2) * p.1 (.linkRegimeParam i j 3 m)) :=
      measurable_sigmoid.comp (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))
    have hd := StreamingWorld.continuous_tanh.measurable.comp (measurable_linkGPM_s (R := R) i j 1)
    exact ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul hb)).add
      (hc.mul hd)

private theorem measurable_linkPauseRateM_s [DecidableEq H] (i j : H) (ph : Fin 2) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => linkPauseRateM p.1 i j ph m p.2 := by
  unfold linkPauseRateM PathSample.linkPauseWeight PathSample.linkPauseMean₁
    PathSample.linkPauseMean₂
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
    (measurable_xiPairNet_s i j).comp measurable_fst
  refine measurable_twoPhaseRate_s ?_ ?_ ?_ (measurable_linkBlockLoadM_s i j m 0) ph
  · exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 6 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 4 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 5 m)).comp measurable_fst)))

private theorem measurable_intervalIntegral_prod_s {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (a b : ℝ) :
    Measurable fun x => ∫ u in a..b, f x u := by
  rcases le_total a b with hab | hba
  · have hEq : (fun x => ∫ u in a..b, f x u) = fun x => ∫ u in Set.Ioc a b, f x u :=
      funext fun x => intervalIntegral.integral_of_le hab
    rw [hEq]; exact (hf.stronglyMeasurable.integral_prod_right).measurable
  · have hEq : (fun x => ∫ u in a..b, f x u) = fun x => -(∫ u in Set.Ioc b a, f x u) :=
      funext fun x => intervalIntegral.integral_of_ge hba
    rw [hEq]; exact (hf.stronglyMeasurable.integral_prod_right).measurable.neg

private theorem measurable_regimeCumIntensityM_s {α : Type*} [MeasurableSpace α]
    {sw : α → Time → ℝ} {lamSw : α → ℝ} {rate : α → ℤ → Time → ℝ}
    (hsw : @Measurable α (Time → ℝ) _ MeasurableSpace.pi sw) (hlam : Measurable lamSw)
    (hr : ∀ m, Measurable fun p : α × ℝ => rate p.1 m p.2) (m : ℤ) (t : Time) :
    Measurable fun a : α => regimeCumIntensityM (sw a) (lamSw a) (rate a) m t := by
  unfold regimeCumIntensityM
  refine measurable_intervalIntegral_prod_s ?_ 0 t
  have hreg : Measurable fun p : α × ℝ => regimeIdxM (sw p.1) (lamSw p.1) p.2 :=
    Int.measurable_floor.comp <| measurable_valueAfter_of_s
      (hsw.comp (measurable_fst : Measurable fun p : α × ℝ => p.1))
      ((hlam.comp measurable_fst).mul measurable_snd)
  exact Measurable.ite (hreg (measurableSet_singleton m)) (hr m) measurable_const

private theorem measurable_switchedCoxRawM_s {α : Type*} [MeasurableSpace α]
    (sw : α → Time → ℝ) (lamSw : α → ℝ) (rate₁ rate₂ : α → ℤ → Time → ℝ)
    (mean₁ mean₂ : α → ℤ → ℝ) (path₁ path₂ : α → ℤ → Time → ℝ)
    (hsw : @Measurable α (Time → ℝ) _ MeasurableSpace.pi sw) (hlam : Measurable lamSw)
    (hr₁ : ∀ m, Measurable fun p : α × ℝ => rate₁ p.1 m p.2)
    (hr₂ : ∀ m, Measurable fun p : α × ℝ => rate₂ p.1 m p.2)
    (hm₁ : ∀ m, Measurable fun a => mean₁ a m) (hm₂ : ∀ m, Measurable fun a => mean₂ a m)
    (hp₁ : ∀ m, @Measurable α (Time → ℝ) _ MeasurableSpace.pi fun a => path₁ a m)
    (hp₂ : ∀ m, @Measurable α (Time → ℝ) _ MeasurableSpace.pi fun a => path₂ a m) :
    @Measurable α (Time → ℝ) _ MeasurableSpace.pi fun a =>
      noArqSwitchedCoxRawM (sw a) (lamSw a) (rate₁ a) (rate₂ a)
        (mean₁ a) (mean₂ a) (path₁ a) (path₂ a) := by
  refine measurable_pi_iff.mpr fun t => ?_
  unfold noArqSwitchedCoxRawM
  have hterm : ∀ m : ℤ, Measurable fun a : α =>
      mean₁ a m * valueAfter (path₁ a m) (regimeCumIntensityM (sw a) (lamSw a) (rate₁ a) m t)
        + mean₂ a m * valueAfter (path₂ a m)
            (regimeCumIntensityM (sw a) (lamSw a) (rate₂ a) m t) := fun m => by
    have hc₁ := measurable_regimeCumIntensityM_s hsw hlam hr₁ m t
    have hc₂ := measurable_regimeCumIntensityM_s hsw hlam hr₂ m t
    exact ((hm₁ m).mul (measurable_valueAfter_of_s (hp₁ m) hc₁)).add
      ((hm₂ m).mul (measurable_valueAfter_of_s (hp₂ m) hc₂))
  let F : ℤ × α → ℝ := fun p =>
    ∑ m ∈ Finset.Icc (min 0 p.1) (max 0 p.1),
      (mean₁ p.2 m * valueAfter (path₁ p.2 m)
          (regimeCumIntensityM (sw p.2) (lamSw p.2) (rate₁ p.2) m t)
        + mean₂ p.2 m * valueAfter (path₂ p.2 m)
            (regimeCumIntensityM (sw p.2) (lamSw p.2) (rate₂ p.2) m t))
  have hsum : Measurable F :=
    measurable_from_prod_countable_right fun k =>
      Finset.measurable_sum (Finset.Icc (min 0 k) (max 0 k)) fun m _ => hterm m
  have hidx : Measurable fun a : α => regimeIdxM (sw a) (lamSw a) t :=
    Int.measurable_floor.comp (measurable_valueAfter_of_s hsw (hlam.mul measurable_const))
  have heq : (fun a : α =>
        ∑ m ∈ Finset.Icc (min 0 (regimeIdxM (sw a) (lamSw a) t))
            (max 0 (regimeIdxM (sw a) (lamSw a) t)),
          (mean₁ a m * valueAfter (path₁ a m)
              (regimeCumIntensityM (sw a) (lamSw a) (rate₁ a) m t)
            + mean₂ a m * valueAfter (path₂ a m)
                (regimeCumIntensityM (sw a) (lamSw a) (rate₂ a) m t)))
      = F ∘ fun a => (regimeIdxM (sw a) (lamSw a) t, a) := rfl
  rw [heq]
  exact hsum.comp (hidx.prodMk measurable_id)

private theorem measurable_linkPauseMean₁_s [DecidableEq H] (i j : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.linkPauseMean₁ θ i j m := by
  unfold PathSample.linkPauseMean₁ PathSample.logNorm
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul (measurable_xiPairNet_s i j))).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.linkRegimeParam i j 4 m))))

private theorem measurable_linkPauseMean₂_s [DecidableEq H] (i j : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.linkPauseMean₂ θ i j m := by
  unfold PathSample.linkPauseMean₂ PathSample.logNorm
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul (measurable_xiPairNet_s i j))).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.linkRegimeParam i j 5 m))))

private theorem measurable_noArqLinkPausedRawM_s [DecidableEq H] (i j : H) :
    @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => noArqLinkPausedRawM q i j) := by
  have hsw : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.1 (.swLinkCells i j)) := (meas_swLink_s i j).comp measurable_fst
  have hlam₀ : Measurable fun θ : HyperPaths H R => PathSample.linkSwRate θ i j :=
    (measurable_logNorm_s _ _).comp (measurable_pi_apply (HyperCoord.swLinkRateG i j))
  have hlam : Measurable fun q : PathSpace H R => PathSample.linkSwRate q.1 i j :=
    hlam₀.comp measurable_fst
  have hproj : Measurable fun p : PathSpace H R × ℝ => (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hr₀ : ∀ m, Measurable fun p : PathSpace H R × ℝ => linkPauseRateM p.1.1 i j 0 m p.2 :=
    fun m => by have h' := (measurable_linkPauseRateM_s i j 0 m).comp hproj; exact h'
  have hr₁ : ∀ m, Measurable fun p : PathSpace H R × ℝ => linkPauseRateM p.1.1 i j 1 m p.2 :=
    fun m => by have h' := (measurable_linkPauseRateM_s i j 1 m).comp hproj; exact h'
  have hfst : Measurable fun q : PathSpace H R => q.1 := measurable_fst
  have hm₀ : ∀ m, Measurable fun q : PathSpace H R => PathSample.linkPauseMean₁ q.1 i j m :=
    fun m => by have h' := (measurable_linkPauseMean₁_s i j m).comp hfst; exact h'
  have hm₁ : ∀ m, Measurable fun q : PathSpace H R => PathSample.linkPauseMean₂ q.1 i j m :=
    fun m => by have h' := (measurable_linkPauseMean₂_s i j m).comp hfst; exact h'
  have hp₀ : ∀ m, @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.linkPauseCells i j 0 m)) :=
    fun m => (meas_linkPauseCells_s i j 0 m).comp measurable_snd
  have hp₁ : ∀ m, @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.linkPauseCells i j 1 m)) :=
    fun m => (meas_linkPauseCells_s i j 1 m).comp measurable_snd
  have hres := measurable_switchedCoxRawM_s
    (fun q : PathSpace H R => q.1 (.swLinkCells i j))
    (fun q : PathSpace H R => PathSample.linkSwRate q.1 i j)
    (fun q : PathSpace H R => linkPauseRateM q.1 i j 0)
    (fun q : PathSpace H R => linkPauseRateM q.1 i j 1)
    (fun q : PathSpace H R => PathSample.linkPauseMean₁ q.1 i j)
    (fun q : PathSpace H R => PathSample.linkPauseMean₂ q.1 i j)
    (fun q : PathSpace H R => fun m => q.2 (.linkPauseCells i j 0 m))
    (fun q : PathSpace H R => fun m => q.2 (.linkPauseCells i j 1 m))
    hsw hlam hr₀ hr₁ hm₀ hm₁ hp₀ hp₁
  exact hres

private theorem noArqLinkPausedRawM_eq_raw_s [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) (i j : H) :
    noArqLinkPausedRawM (θ, ω) i j = linkPausedRaw θ ω i j := by
  funext t
  have heq : linkPausedRaw θ ω i j t = switchedCoxRaw (θ (.swLinkCells i j))
      (PathSample.linkSwRate θ i j) (linkPauseRate θ i j 0) (linkPauseRate θ i j 1)
      (PathSample.linkPauseMean₁ θ i j) (PathSample.linkPauseMean₂ θ i j)
      (fun m => ω (.linkPauseCells i j 0 m)) (fun m => ω (.linkPauseCells i j 1 m)) t := rfl
  rw [heq]
  unfold noArqLinkPausedRawM noArqSwitchedCoxRawM switchedCoxRaw
  have hrl : ∀ u, regimeIdxM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u
      = regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u := fun u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swLink_rc i j _)]
  have hgpl : ∀ idx u, linkGPM θ i j idx u = PathSample.linkGP θ i j idx u := fun idx u =>
    valueAfter_eq (hrc.linkMod_rc i j idx _)
  have hr : ∀ ph, linkPauseRateM θ i j ph = linkPauseRate θ i j ph := fun ph => by
    funext m u; unfold linkPauseRateM linkPauseRate linkBlockLoadM PathSample.linkBlockLoad
    simp only [hgpl]
  simp only [hrl, regimeCumIntensityM, hr, valueAfter_eq (hrc.linkPause_rc i j _ _ _)]
  rfl

private theorem continuousWithinAt_Ici_add_const_s {f : Time → ℝ} (c : ℝ)
    (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) (t : Time) :
    ContinuousWithinAt (fun u => f (u + c)) (Set.Ici t) t :=
  (hrc (t + c)).comp (f := fun u : ℝ => u + c)
    ((continuous_id.add continuous_const).continuousWithinAt (s := Set.Ici t) (x := t))
    (fun _ hu => by simp only [Set.mem_Ici] at hu ⊢; linarith)

private theorem shiftPaths_rightCont_s [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) (dep : Deployment H R) (Δ : H → ℝ) :
    PathsRightCont (shiftHyperPaths dep Δ θ) (shiftDynPaths dep Δ θ ω) where
  swHost_rc h t := (continuousWithinAt_Ici_add_const_s _ (hrc.swHost_rc h) t).sub
    continuousWithinAt_const
  swLink_rc i j t := (continuousWithinAt_Ici_add_const_s _ (hrc.swLink_rc i j) t).sub
    continuousWithinAt_const
  hostMod_rc h idx t := continuousWithinAt_Ici_add_const_s _ (hrc.hostMod_rc h idx) t
  linkMod_rc i j idx t := continuousWithinAt_Ici_add_const_s _ (hrc.linkMod_rc i j idx) t
  devMod_rc x idx t := continuousWithinAt_Ici_add_const_s _ (hrc.devMod_rc x idx) t
  hostWander_rc h k t := continuousWithinAt_Ici_add_const_s _ (hrc.hostWander_rc h k) t
  devWander_rc x k t := continuousWithinAt_Ici_add_const_s _ (hrc.devWander_rc x k) t
  devReport_rc x t := continuousWithinAt_Ici_add_const_s _ (hrc.devReport_rc x) t
  txJit_rc h t := (continuousWithinAt_Ici_add_const_s _ (hrc.txJit_rc h) t).sub
    continuousWithinAt_const
  rxJit_rc h t := (continuousWithinAt_Ici_add_const_s _ (hrc.rxJit_rc h) t).sub
    continuousWithinAt_const
  ownJit_rc i j t := (continuousWithinAt_Ici_add_const_s _ (hrc.ownJit_rc i j) t).sub
    continuousWithinAt_const
  routeJmp_rc i j t := (continuousWithinAt_Ici_add_const_s _ (hrc.routeJmp_rc i j) t).sub
    continuousWithinAt_const
  hostPause_rc h ph _ t := (continuousWithinAt_Ici_add_const_s _ (hrc.hostPause_rc h ph _) t).sub
    continuousWithinAt_const
  hostStorm_rc h ph _ t := (continuousWithinAt_Ici_add_const_s _ (hrc.hostStorm_rc h ph _) t).sub
    continuousWithinAt_const
  linkPause_rc i j ph _ t :=
    (continuousWithinAt_Ici_add_const_s _ (hrc.linkPause_rc i j ph _) t).sub
      continuousWithinAt_const
  outage_rc i j ph _ t := (continuousWithinAt_Ici_add_const_s _ (hrc.outage_rc i j ph _) t).sub
    continuousWithinAt_const
  stormLoss_rc i j ph _ t :=
    (continuousWithinAt_Ici_add_const_s _ (hrc.stormLoss_rc i j ph _) t).sub
      continuousWithinAt_const
  devBias_rc x ph _ t :=
    (continuousWithinAt_Ici_add_const_s _ (hrc.devBias_rc x ph _) t).sub
      continuousWithinAt_const
  macHol_rc i j ph _ t :=
    (continuousWithinAt_Ici_add_const_s _ (hrc.macHol_rc i j ph _) t).sub
      continuousWithinAt_const

/-- **Stationary sub-`1/4` link-pause backlog probability under `condMeasure`:**
for any `θ_s` at which `linkPausedRaw` is `condMeasure`-a.s. tame and any `h > 0`,
`condMeasure {q | h ≤ backlog (linkPausedRaw ...) 0} ≤ ENNReal.ofReal (1 / 4)`! -/
theorem condMeasure_linkPaused_ge_le [DecidableEq H] (dep : Deployment H R) (i j : H)
    (θ_s : StaticHyperSpace H R)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j))
    {h : ℝ} (hh : 0 < h) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        h ≤ backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j) 0}
      ≤ ENNReal.ofReal (1 / 4) := by
  set θ_sp := extractStaticHyper θ_s
  let bl : Time → PathSpace H R → ℝ := fun t q => backlogM (noArqLinkPausedRawM q i j) t
  have hq_m := measurable_noArqLinkPausedRawM_s (H := H) (R := R) i j
  have hbl_meas : ∀ t : Time, Measurable (bl t) := fun t =>
    measurable_backlogM_comp hq_m measurable_const
  let V : Time → DynHyperSpace H R × DynSpace H R → ℝ := fun t q =>
    bl t (assemblePaths θ_sp (extractCond q))
  have hV_meas : ∀ t : Time, Measurable (V t) := fun t =>
    (hbl_meas t).comp (measurable_assemblePaths.comp
      (measurable_const.prodMk measurable_extractCond))
  have hV_eq_t : ∀ t : Time, ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      V t q = backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j) t :=
    fun t => by
      filter_upwards [htame] with q hq
      set θ := extractHyper (assembleRaw θ_s q).1
      set ω := extractDyn q.2
      have hreg := extractRegular (assembleRaw θ_s q).1 q.2
      have hrc := extractRightCont (assembleRaw θ_s q).1 q.2
      have hpaths : assemblePaths θ_sp (extractCond q) = (θ, ω) := by
        dsimp only [θ, ω, θ_sp]
        exact (extractPaths_assembleRaw θ_s q).symm
      dsimp only [V, bl]
      rw [hpaths, noArqLinkPausedRawM_eq_raw_s hrc i j]
      exact backlogM_eq (linkPausedRaw_monotone_s hreg i j)
        (linkPausedRaw_rightContinuous_s hreg hrc i j)
        (isBacklog_backlog hq (linkPausedRaw_monotone_s hreg i j) t)
  -- Stationarity of `{h ≤ V t q}` under `condMeasure` via `mp_shiftCondPathsM`.
  have hstat : ∀ t : Time,
      condMeasure {q : DynHyperSpace H R × DynSpace H R | h ≤ V t q}
        = condMeasure {q : DynHyperSpace H R × DynSpace H R | h ≤ V 0 q} := fun t => by
    let Δ : H → ℝ := fun _ => -t
    have hmp_sh := mp_shiftCondPathsM dep Δ θ_sp
    have hmp_ex : MeasurePreserving (extractCond (H := H) (R := R)) condMeasure condPathMeasure :=
      ⟨measurable_extractCond, map_extractCond_eq⟩
    let S0 : Set (DynHyperPaths H R × DynPaths H R) := {q | h ≤ bl 0 (assemblePaths θ_sp q)}
    let St : Set (DynHyperPaths H R × DynPaths H R) := {q | h ≤ bl t (assemblePaths θ_sp q)}
    have hS0 : MeasurableSet S0 :=
      measurableSet_Ici.preimage ((hbl_meas 0).comp
        (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id)))
    have hSt : MeasurableSet St :=
      measurableSet_Ici.preimage ((hbl_meas t).comp
        (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id)))
    change condMeasure (extractCond ⁻¹' St) = condMeasure (extractCond ⁻¹' S0)
    rw [hmp_ex.measure_preimage hSt.nullMeasurableSet,
      hmp_ex.measure_preimage hS0.nullMeasurableSet,
      ← hmp_sh.measure_preimage hS0.nullMeasurableSet,
      ← hmp_ex.measure_preimage hSt.nullMeasurableSet,
      ← hmp_ex.measure_preimage (hS0.preimage hmp_sh.measurable).nullMeasurableSet]
    refine measure_congr ?_
    have hmp_sw : MeasurePreserving (fun q : DynHyperSpace H R × DynSpace H R =>
        q.1 ⟨.swLinkCells i j, rfl⟩) condMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) :=
      (measurePreserving_eval_infinitePi
        (fun c : DynHyperCoord H R => hyperCoordLaw c.1) ⟨.swLinkCells i j, rfl⟩).comp
        MeasureTheory.measurePreserving_fst
    let lam := PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swLinkRateG i j, rfl⟩)
    have hae_int : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
        ∃ k₀ : ℤ, pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩)
          (PathSample.linkSwRate (extractHyper (assembleRaw θ_s q).1) i j * t) = (k₀ : ℝ) := by
      have h0d : Measure.dirac (1 : ℝ) (Set.Iic 0) = 0 := by simp
      have hep : StreamingWorld.IsEpisodePath 1 (Measure.dirac 1)
          (fun s (ω : Cells) => pausedPath ω s) (cellsLaw 1 (Measure.dirac 1)) :=
        { zero := pausedPath_zero, monotone := pausedPath_monotone
          rightContinuous := pausedPath_rightContinuous
          increments := hasIndepIncrements_pausedPath 1 _ h0d
          law := fun s v hsv => by simpa using hasLaw_pausedPath_sub 1 _ h0d hsv }
      filter_upwards [hmp_sw.quasiMeasurePreserving.ae (hep.ae_int_at_dirac_one (lam * t))]
        with q hq
      have hrate : PathSample.linkSwRate (extractHyper (assembleRaw θ_s q).1) i j = lam := rfl
      rw [hrate]; exact hq
    filter_upwards [hae_int] with q ⟨k₀, hk₀⟩
    have hreg := extractRegular (assembleRaw θ_s q).1 q.2
    have hrc := extractRightCont (assembleRaw θ_s q).1 q.2
    set θ := extractHyper (assembleRaw θ_s q).1
    set ω := extractDyn q.2
    have hpaths : assemblePaths θ_sp (extractCond q) = (θ, ω) := by
      dsimp only [θ, ω, θ_sp]; exact (extractPaths_assembleRaw θ_s q).symm
    have hsh_eq : assemblePaths θ_sp (shiftCondPathsM dep Δ θ_sp (extractCond q))
        = (shiftHyperPaths dep Δ θ, shiftDynPaths dep Δ θ ω) := by
      have h1 := assemblePaths_shiftCondPathsM dep Δ θ_sp (extractCond q)
      rw [h1, hpaths, shiftPathsM_eq_shiftPaths hrc dep Δ]
    have hrc' := shiftPaths_rightCont_s hrc dep Δ
    have hlp_sh := linkPausedRaw_shift_s hreg dep i j t hk₀
    have hrc_lp := linkPausedRaw_rightContinuous_s hreg hrc i j
    have hrc_lp' : ∀ u, ContinuousWithinAt
        (linkPausedRaw (shiftHyperPaths dep Δ θ) (shiftDynPaths dep Δ θ ω) i j) (Set.Ici u) u :=
      fun u => by
        rw [show linkPausedRaw (shiftHyperPaths dep Δ θ) (shiftDynPaths dep Δ θ ω) i j
          = fun v => linkPausedRaw θ ω i j (v + t) - linkPausedRaw θ ω i j t from funext hlp_sh]
        exact (continuousWithinAt_Ici_add_const_s t hrc_lp u).sub continuousWithinAt_const
    have hbl_eq : bl 0 (assemblePaths θ_sp (shiftCondPathsM dep Δ θ_sp (extractCond q)))
        = bl t (assemblePaths θ_sp (extractCond q)) := by
      dsimp only [bl]
      rw [hsh_eq, hpaths, noArqLinkPausedRawM_eq_raw_s hrc' i j,
        noArqLinkPausedRawM_eq_raw_s hrc i j]
      simpa [zero_add] using backlogM_shift hrc_lp hrc_lp' hlp_sh 0
    simp only [Set.mem_preimage, S0, St, Set.mem_ofPred_eq, hbl_eq]
  -- Transfer target set to `{q | h ≤ V 0 q}`.
  have hmeas_eq : condMeasure {q : DynHyperSpace H R × DynSpace H R |
        h ≤ backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j) 0}
      = condMeasure {q : DynHyperSpace H R × DynSpace H R | h ≤ V 0 q} := by
    refine measure_congr ?_
    filter_upwards [hV_eq_t 0] with q hq
    simp only [hq]
  rw [hmeas_eq]
  -- For every `M : ℕ` and `N ≥ 1`, telescope `backlog_sum_min_le` on `{V 0 q ≤ M}`!
  have hMN : ∀ (M N : ℕ), 0 < N →
      condMeasure {q | h ≤ V 0 q}
        ≤ condMeasure {q | (M : ℝ) < V 0 q}
          + ENNReal.ofReal ((M : ℝ) / ((N : ℝ) * h)) + ENNReal.ofReal (1 / 4) := fun M N hN => by
    have hNh : 0 < (N : ℝ) * h := mul_pos (Nat.cast_pos.mpr hN) hh
    have hA_le : ∀ k : ℕ,
        condMeasure {q | h ≤ V ((k : ℝ) * h) q}
          ≤ condMeasure {q | (M : ℝ) < V 0 q}
            + condMeasure {q | V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q} := fun k => by
      refine (measure_mono fun q hq => ?_).trans (measure_union_le _ _)
      by_cases hM : (M : ℝ) < V 0 q
      · exact Or.inl hM
      · exact Or.inr ⟨not_lt.mp hM, hq⟩
    have hsum_ge : (N : ℝ≥0∞) * ENNReal.ofReal h * condMeasure {q | h ≤ V 0 q}
        ≤ (N : ℝ≥0∞) * ENNReal.ofReal h * condMeasure {q | (M : ℝ) < V 0 q}
          + ∫⁻ q, ENNReal.ofReal (∑ k ∈ Finset.range N,
              if V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q then h else 0) ∂condMeasure := by
      have hterm_ind : ∀ k : ℕ,
          ENNReal.ofReal h * condMeasure {q | V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q}
            = ∫⁻ q, ENNReal.ofReal (if V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q then h else 0)
                ∂condMeasure := fun k => by
        let E : Set (DynHyperSpace H R × DynSpace H R) :=
          {q | V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q}
        have hEm : MeasurableSet E :=
          (measurableSet_Iic.preimage (hV_meas 0)).inter
            (measurableSet_Ici.preimage (hV_meas ((k : ℝ) * h)))
        have hrew : (fun q => ENNReal.ofReal (if q ∈ E then h else 0))
            = E.indicator (fun _ => ENNReal.ofReal h) := funext fun q => by
          by_cases hq : q ∈ E
          · rw [ite_eq_left hq, Set.indicator_of_mem hq]
          · rw [ite_eq_right hq, Set.indicator_of_notMem hq, ENNReal.ofReal_zero]
        change ENNReal.ofReal h * condMeasure E
            = ∫⁻ q, ENNReal.ofReal (if q ∈ E then h else 0) ∂condMeasure
        rw [hrew, lintegral_indicator hEm, setLIntegral_const]
      have hsum_int : ∑ k ∈ Finset.range N,
            ENNReal.ofReal h * condMeasure {q | V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q}
          = ∫⁻ q, ENNReal.ofReal (∑ k ∈ Finset.range N,
              if V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q then h else 0) ∂condMeasure := by
        simp_rw [hterm_ind]
        rw [← lintegral_finsetSum _ fun k _ => by
          let E : Set (DynHyperSpace H R × DynSpace H R) :=
            {q | V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q}
          have hEm : MeasurableSet E :=
            (measurableSet_Iic.preimage (hV_meas 0)).inter
              (measurableSet_Ici.preimage (hV_meas ((k : ℝ) * h)))
          exact (Measurable.ite hEm measurable_const measurable_const).ennreal_ofReal]
        refine lintegral_congr fun q => (ENNReal.ofReal_sum_of_nonneg fun k _ => by
          split_ifs <;> linarith).symm
      calc (N : ℝ≥0∞) * ENNReal.ofReal h * condMeasure {q | h ≤ V 0 q}
          = ∑ k ∈ Finset.range N, ENNReal.ofReal h * condMeasure {q | h ≤ V ((k : ℝ) * h) q} := by
              simp_rw [hstat]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ k ∈ Finset.range N, (ENNReal.ofReal h * condMeasure {q | (M : ℝ) < V 0 q}
              + ENNReal.ofReal h * condMeasure {q | V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q}) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [← mul_add]; exact mul_le_mul_right (hA_le k) _
        _ = (N : ℝ≥0∞) * ENNReal.ofReal h * condMeasure {q | (M : ℝ) < V 0 q}
              + ∑ k ∈ Finset.range N,
                  ENNReal.ofReal h * condMeasure {q | V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q} := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_assoc]
        _ = _ := by rw [hsum_int]
    -- Upper-bound the integral via `backlog_sum_min_le` + `lintegral_linkPausedRaw_sub_le`!
    have hae_all : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
        Tame (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
        ∧ V 0 q = backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1)
            (extractDyn q.2) i j) 0
        ∧ ∀ k ∈ Finset.range N,
          V ((k : ℝ) * h) q
            = backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
                ((k : ℝ) * h) := by
      have hall_k : ∀ᵐ q ∂(condMeasure (H := H) (R := R)), ∀ k ∈ Finset.range N,
          V ((k : ℝ) * h) q
            = backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
                ((k : ℝ) * h) :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ => hV_eq_t ((k : ℝ) * h)
      exact htame.and ((hV_eq_t 0).and hall_k)
    have hint_ub : ∫⁻ q, ENNReal.ofReal (∑ k ∈ Finset.range N,
            if V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q then h else 0) ∂condMeasure
        ≤ ENNReal.ofReal (M : ℝ) + ENNReal.ofReal ((1 / 4 : ℝ) * ((N : ℝ) * h)) := by
      have hae_le : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
          ENNReal.ofReal (∑ k ∈ Finset.range N,
              if V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q then h else 0)
          ≤ ENNReal.ofReal (M : ℝ)
            + ENNReal.ofReal (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
                i j ((N : ℝ) * h)
              - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j 0) := by
        filter_upwards [hae_all] with q ⟨htq, hV0, hVk⟩
        have hreg := extractRegular (assembleRaw θ_s q).1 q.2
        have hX_nn : 0 ≤ linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
            i j ((N : ℝ) * h)
            - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j 0 :=
          sub_nonneg.mpr (linkPausedRaw_monotone_s hreg i j hNh.le)
        rw [← ENNReal.ofReal_add (Nat.cast_nonneg M) hX_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hM : V 0 q ≤ (M : ℝ)
        · have hle_min : ∑ k ∈ Finset.range N,
              (if V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q then h else 0)
              ≤ ∑ k ∈ Finset.range N, min (backlog (linkPausedRaw
                  (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j) ((k : ℝ) * h)) h := by
            refine Finset.sum_le_sum fun k hk => ?_
            split_ifs with hc
            · rw [← hVk k hk]; exact le_min hc.2 le_rfl
            · exact le_min (backlog_nonneg _ _) hh.le
          have htel := backlog_sum_min_le htq (linkPausedRaw_monotone_s hreg i j) hh.le N
          linarith
        · have h0 : ∑ k ∈ Finset.range N,
              (if V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q then h else 0) = 0 :=
            Finset.sum_eq_zero fun k _ => ite_eq_right fun hc => hM hc.1
          rw [h0]; linarith [Nat.cast_nonneg (α := ℝ) M]
      have hint_inc : ∫⁻ q : DynHyperSpace H R × DynSpace H R,
            ENNReal.ofReal (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
              i j ((N : ℝ) * h)
            - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j 0)
            ∂condMeasure
          ≤ ENNReal.ofReal ((1 / 4 : ℝ) * ((N : ℝ) * h)) := by
        have heq_f : (fun q : DynHyperSpace H R × DynSpace H R =>
              ENNReal.ofReal (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
                i j ((N : ℝ) * h)
              - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j 0))
            = fun q => ENNReal.ofReal
                (noArqLinkPausedRawM (assemblePaths θ_sp (extractCond q)) i j ((N : ℝ) * h)
                - noArqLinkPausedRawM (assemblePaths θ_sp (extractCond q)) i j 0) :=
          funext fun q => by
          have hrc := extractRightCont (assembleRaw θ_s q).1 q.2
          have hpaths : assemblePaths θ_sp (extractCond q)
              = (extractHyper (assembleRaw θ_s q).1, extractDyn q.2) :=
            (extractPaths_assembleRaw θ_s q).symm
          rw [hpaths, noArqLinkPausedRawM_eq_raw_s hrc i j]
        have hm_inc : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
            ENNReal.ofReal
              (noArqLinkPausedRawM (assemblePaths θ_sp (extractCond q)) i j ((N : ℝ) * h)
              - noArqLinkPausedRawM (assemblePaths θ_sp (extractCond q)) i j 0) :=
          (((measurable_pi_apply ((N : ℝ) * h)).comp hq_m).sub
            ((measurable_pi_apply (0 : Time)).comp hq_m)).ennreal_ofReal.comp
              (measurable_assemblePaths.comp (measurable_const.prodMk measurable_extractCond))
        rw [heq_f]
        unfold condMeasure
        rw [lintegral_prod _ hm_inc.aemeasurable]
        have hfib : ∀ θ_d : DynHyperSpace H R,
            ∫⁻ ω : DynSpace H R, ENNReal.ofReal
              (noArqLinkPausedRawM (assemblePaths θ_sp (extractCond (θ_d, ω))) i j ((N : ℝ) * h)
              - noArqLinkPausedRawM (assemblePaths θ_sp (extractCond (θ_d, ω))) i j 0) ∂dynMeasure
            ≤ ENNReal.ofReal ((1 / 4 : ℝ) * ((N : ℝ) * h)) := fun θ_d => by
          have heq_d : ∀ ω : DynSpace H R,
              ENNReal.ofReal
                (noArqLinkPausedRawM (assemblePaths θ_sp (extractCond (θ_d, ω))) i j ((N : ℝ) * h)
                - noArqLinkPausedRawM (assemblePaths θ_sp (extractCond (θ_d, ω))) i j 0)
              = ENNReal.ofReal (linkPausedRaw
                  (assembleHyper (extractStaticHyper θ_s) (extractDynHyper θ_d))
                  (extractDyn ω) i j ((N : ℝ) * h)
                - linkPausedRaw (assembleHyper (extractStaticHyper θ_s) (extractDynHyper θ_d))
                  (extractDyn ω) i j 0) := fun ω => by
            have h1 := congrFun heq_f (θ_d, ω)
            have h2 : extractHyper (assembleRaw θ_s (θ_d, ω)).1
                = assembleHyper (extractStaticHyper θ_s) (extractDynHyper θ_d) :=
              congrArg Prod.fst (extractPaths_assembleRaw θ_s (θ_d, ω))
            rw [← h2]; exact h1.symm
          simp_rw [heq_d]
          exact lintegral_linkPausedRaw_sub_le i j θ_s θ_d hNh.le
        calc ∫⁻ θ_d : DynHyperSpace H R, _ ∂dynHyperMeasure
            ≤ ∫⁻ _θ_d : DynHyperSpace H R, ENNReal.ofReal ((1 / 4 : ℝ) * ((N : ℝ) * h))
                ∂dynHyperMeasure := lintegral_mono hfib
          _ = ENNReal.ofReal ((1 / 4 : ℝ) * ((N : ℝ) * h)) := by
                rw [lintegral_const, measure_univ, mul_one]
      calc ∫⁻ q, ENNReal.ofReal (∑ k ∈ Finset.range N,
              if V 0 q ≤ (M : ℝ) ∧ h ≤ V ((k : ℝ) * h) q then h else 0) ∂condMeasure
          ≤ ∫⁻ q, (ENNReal.ofReal (M : ℝ)
              + ENNReal.ofReal (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
                  i j ((N : ℝ) * h)
                - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j 0))
              ∂condMeasure := lintegral_mono_ae hae_le
        _ = ENNReal.ofReal (M : ℝ) + ∫⁻ q,
              ENNReal.ofReal (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
                  i j ((N : ℝ) * h)
                - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j 0)
              ∂condMeasure := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ _ := add_le_add_right hint_inc _
    have htot := hsum_ge.trans (add_le_add_right hint_ub _)
    have hmul_Nh : (N : ℝ≥0∞) * ENNReal.ofReal h = ENNReal.ofReal ((N : ℝ) * h) := by
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    rw [hmul_Nh] at htot
    have hNh_pos : ENNReal.ofReal ((N : ℝ) * h) ≠ 0 := (ENNReal.ofReal_pos.mpr hNh).ne'
    have hNh_top : ENNReal.ofReal ((N : ℝ) * h) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_right hNh_pos hNh_top]
    calc ENNReal.ofReal ((N : ℝ) * h) * condMeasure {q | h ≤ V 0 q}
        ≤ ENNReal.ofReal ((N : ℝ) * h) * condMeasure {q | (M : ℝ) < V 0 q}
            + (ENNReal.ofReal (M : ℝ) + ENNReal.ofReal ((1 / 4 : ℝ) * ((N : ℝ) * h))) := htot
      _ = ENNReal.ofReal ((N : ℝ) * h) * (condMeasure {q | (M : ℝ) < V 0 q}
            + ENNReal.ofReal ((M : ℝ) / ((N : ℝ) * h)) + ENNReal.ofReal (1 / 4)) := by
            rw [mul_add, mul_add, add_assoc]
            congr 1; congr 1
            · rw [← ENNReal.ofReal_mul hNh.le, mul_div_cancel₀ _ hNh.ne']
            · rw [← ENNReal.ofReal_mul hNh.le, mul_comm]
  -- Let `N → ∞` for each fixed `M`, then let `M → ∞`.
  have hM_bound : ∀ M : ℕ,
      condMeasure {q | h ≤ V 0 q}
        ≤ condMeasure {q | (M : ℝ) < V 0 q} + ENNReal.ofReal (1 / 4) := fun M => by
    have htend : Tendsto (fun N : ℕ => condMeasure {q | (M : ℝ) < V 0 q}
          + ENNReal.ofReal ((M : ℝ) / ((N : ℝ) * h)) + ENNReal.ofReal (1 / 4))
        atTop (𝓝 (condMeasure {q | (M : ℝ) < V 0 q} + 0 + ENNReal.ofReal (1 / 4))) := by
      have hdiv : Tendsto (fun N : ℕ => (M : ℝ) / ((N : ℝ) * h)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
      exact ((tendsto_const_nhds.add
        ((ENNReal.continuous_ofReal.tendsto 0).comp hdiv |>.trans (by simp))).add
        tendsto_const_nhds)
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun N hN => hMN M N hN⟩)
  have hM_zero : Tendsto (fun M : ℕ => condMeasure {q | (M : ℝ) < V 0 q}) atTop (𝓝 0) := by
    have hanti : Antitone fun M : ℕ => {q : DynHyperSpace H R × DynSpace H R | (M : ℝ) < V 0 q} :=
      fun a b hab q hq => lt_of_le_of_lt ((Nat.cast_le (α := ℝ)).mpr hab) hq
    have hinter : (⋂ M : ℕ, {q : DynHyperSpace H R × DynSpace H R | (M : ℝ) < V 0 q}) = ∅ := by
      ext q; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]
      exact exists_nat_ge (V 0 q)
    have hlim := MeasureTheory.tendsto_measure_iInter_atTop (μ := condMeasure)
      (s := fun M : ℕ => {q : DynHyperSpace H R × DynSpace H R | (M : ℝ) < V 0 q})
      (fun M => (measurableSet_Ioi.preimage (hV_meas 0)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hinter, measure_empty] at hlim
  have htend_M := hM_zero.add (tendsto_const_nhds (x := ENNReal.ofReal (1 / 4)))
  rw [zero_add] at htend_M
  exact ge_of_tendsto htend_M (Eventually.of_forall hM_bound)

end StationaryLinkPauseBound

/-! ## Section 3: Closed-form `condNoArqOutageProb` lower bound & static-slice `NoArq` floor -/

section NoArqOutageFloor

variable {H : Type} {R : ℕ}

private theorem gaussianReal_Ioi_le_exp_s {z : ℝ} (hz : 0 < z) :
    gaussianReal 0 1 (Set.Ioi z) ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := by
  have hint : Integrable (fun x : ℝ => Real.exp (z * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal _
  have hmgf : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (z * x)) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (Real.exp (z ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_gaussianReal]
  have hsub : Set.Ioi z ⊆ {x : ℝ | ENNReal.ofReal (Real.exp (z ^ 2))
      ≤ ENNReal.ofReal (Real.exp (z * x))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hx]))
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (z * x)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := gaussianReal 0 1) hm.aemeasurable
    (ENNReal.ofReal (Real.exp (z ^ 2)))
  have hmul : ENNReal.ofReal (Real.exp (z ^ 2)) * gaussianReal 0 1 (Set.Ioi z)
      ≤ ENNReal.ofReal (Real.exp (z ^ 2 / 2)) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hmgf.le)
  have hpos : ENNReal.ofReal (Real.exp (z ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top]
  refine hmul.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

private theorem gaussianReal_Iio_neg_le_exp_s {z : ℝ} (hz : 0 < z) :
    gaussianReal 0 1 (Set.Iio (-z)) ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := by
  have hint : Integrable (fun x : ℝ => Real.exp ((-z) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal _
  have hmgf : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((-z) * x)) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (Real.exp (z ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_gaussianReal]
    simp only [neg_sq]
  have hsub : Set.Iio (-z) ⊆ {x : ℝ | ENNReal.ofReal (Real.exp (z ^ 2))
      ≤ ENNReal.ofReal (Real.exp ((-z) * x))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Iio.mp hx]))
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp ((-z) * x)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := gaussianReal 0 1) hm.aemeasurable
    (ENNReal.ofReal (Real.exp (z ^ 2)))
  have hmul : ENNReal.ofReal (Real.exp (z ^ 2)) * gaussianReal 0 1 (Set.Iio (-z))
      ≤ ENNReal.ofReal (Real.exp (z ^ 2 / 2)) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hmgf.le)
  have hpos : ENNReal.ofReal (Real.exp (z ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top]
  refine hmul.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

private theorem exp_neg_25_div_8_le_s : Real.exp (-((5 / 2 : ℝ) ^ 2 / 2)) ≤ 1 / 12 := by
  have h1 : (12 : ℝ) ≤ Real.exp ((5 / 2 : ℝ) ^ 2 / 2) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (5 / 2 : ℝ) ^ 2 / 2) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    norm_num at hs ⊢
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h1

private theorem gaussianReal_Iic_zero_eq_Ici_s :
    gaussianReal 0 1 (Set.Iic (0 : ℝ)) = gaussianReal 0 1 (Set.Ici (0 : ℝ)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Iic,
    withDensity_apply _ measurableSet_Ici]
  have hneg : Measure.map (fun x : ℝ => -x) (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self volume
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
    ext x; simp
  rw [← hneg, setLIntegral_map (measurableSet_Iic (a := (0 : ℝ))) (measurable_gaussianPDF 0 1)
    measurable_neg, hpre, hneg]
  refine setLIntegral_congr_fun (measurableSet_Ici (a := (0 : ℝ))) fun x _ => ?_
  unfold gaussianPDF gaussianPDFReal
  simp

private theorem gaussianReal_Ici_zero_ge_half_s :
    ENNReal.ofReal (1 / 2) ≤ gaussianReal 0 1 (Set.Ici (0 : ℝ)) := by
  have hcov : (Set.univ : Set ℝ) ⊆ Set.Iic 0 ∪ Set.Ici 0 := fun x _ => le_total x 0
  have h1 : (1 : ℝ≥0∞) ≤ gaussianReal 0 1 (Set.Iic 0) + gaussianReal 0 1 (Set.Ici 0) := by
    rw [← measure_univ (μ := gaussianReal 0 1)]
    exact (measure_mono hcov).trans (measure_union_le _ _)
  rw [gaussianReal_Iic_zero_eq_Ici_s, ← two_mul] at h1
  have h2 : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal 2 * gaussianReal 0 1 (Set.Ici 0) := by
    rw [← ENNReal.ofReal_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.ofReal_one, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    exact h1
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top).mp h2

private theorem gaussianReal_Iic_one_ge_two_thirds_s :
    ENNReal.ofReal (2 / 3) ≤ gaussianReal 0 1 (Set.Iic (1 : ℝ)) := by
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx2.1 hx1
  have hsub : Set.Iio (0 : ℝ) ∪ Set.Icc (0 : ℝ) 1 ⊆ Set.Iic (1 : ℝ) := by
    rintro x (hx | hx)
    · exact (le_of_lt hx).trans zero_le_one
    · exact hx.2
  have h0 : gaussianReal 0 1 {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
  have hIio : gaussianReal 0 1 (Set.Iio (0 : ℝ)) = gaussianReal 0 1 (Set.Iic (0 : ℝ)) := by
    have hun : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
      ext x; simp [le_iff_lt_or_eq]
    rw [hun, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl 0))
      (measurableSet_singleton 0), h0, add_zero]
  have hge1 : ENNReal.ofReal (1 / 2) ≤ gaussianReal 0 1 (Set.Iio (0 : ℝ)) := by
    rw [hIio, gaussianReal_Iic_zero_eq_Ici_s]; exact gaussianReal_Ici_zero_ge_half_s
  have hge2 : ENNReal.ofReal (1 / 6) ≤ gaussianReal 0 1 (Set.Icc (0 : ℝ) 1) :=
    gaussianReal_Icc_zero_one_ge
  calc ENNReal.ofReal (2 / 3)
      = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 6) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    _ ≤ gaussianReal 0 1 (Set.Iio (0 : ℝ)) + gaussianReal 0 1 (Set.Icc (0 : ℝ) 1) :=
          add_le_add hge1 hge2
    _ = gaussianReal 0 1 (Set.Iio (0 : ℝ) ∪ Set.Icc (0 : ℝ) 1) :=
          (measure_union hdisj measurableSet_Icc).symm
    _ ≤ gaussianReal 0 1 (Set.Iic (1 : ℝ)) := measure_mono hsub

private theorem pauseLaw_dirac_one_ne_zero_le_s (c : ℝ≥0) :
    pauseLaw c (Measure.dirac (1 : ℝ)) {x : ℝ | x ≠ 0} ≤ ENNReal.ofReal (c : ℝ) := by
  have hzero : ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c (Measure.dirac (1 : ℝ)) {0} := by
    unfold pauseLaw
    rw [Measure.sum_apply _ (measurableSet_singleton 0)]
    refine le_trans ?_ (le_tsum (f := fun n : ℕ =>
      (poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0}) 0)
    simp [poissonMeasure_singleton, sumLaw, Real.exp_neg]
  have hcompl : {x : ℝ | x ≠ 0} = ({0} : Set ℝ)ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton 0)]
  have hexp : 1 - (c : ℝ) ≤ Real.exp (-(c : ℝ)) := by
    linarith [Real.add_one_le_exp (-(c : ℝ))]
  have h1 : ENNReal.ofReal (1 - (c : ℝ)) ≤ pauseLaw c (Measure.dirac (1 : ℝ)) {0} :=
    (ENNReal.ofReal_le_ofReal hexp).trans hzero
  refine (tsub_le_tsub_left h1 1).trans ?_
  by_cases hc : (c : ℝ) ≤ 1
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hc
    exact tsub_le_self.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc.le)

private def prodSwap23_s {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] :
    (α × β) × (γ × δ) ≃ᵐ (β × δ) × (α × γ) where
  toFun p := ((p.1.2, p.2.2), (p.1.1, p.2.1))
  invFun q := ((q.2.1, q.1.1), (q.2.2, q.1.2))
  left_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  measurable_toFun :=
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))

private theorem mp_prodSwap23_s {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μ₃] [SigmaFinite μ₄] :
    MeasurePreserving (prodSwap23_s (α := α) (β := β) (γ := γ) (δ := δ))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₂.prod μ₄).prod (μ₁.prod μ₃)) := by
  refine ⟨prodSwap23_s.measurable, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  rw [Measure.map_apply prodSwap23_s.measurable (hs.prod ht)]
  refine (Measure.prod_apply (prodSwap23_s.measurable (hs.prod ht))).trans ?_
  have hinner : ∀ x : α × β, (μ₃.prod μ₄) (Prod.mk x ⁻¹' (prodSwap23_s ⁻¹' (s ×ˢ t)))
      = μ₃ ((fun c => (x.1, c)) ⁻¹' t) * μ₄ ((fun d => (x.2, d)) ⁻¹' s) := fun x => by
    have hset : Prod.mk x ⁻¹' (prodSwap23_s ⁻¹' (s ×ˢ t))
        = ((fun c => (x.1, c)) ⁻¹' t) ×ˢ ((fun d => (x.2, d)) ⁻¹' s) := by
      ext ⟨c, d⟩; simp [prodSwap23_s, and_comm]
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  have hmeas_f : Measurable fun x : α × β =>
      μ₃ ((fun c => (x.1, c)) ⁻¹' t) * μ₄ ((fun d => (x.2, d)) ⁻¹' s) :=
    ((measurable_measure_prodMk_left ht).comp measurable_fst).mul
      ((measurable_measure_prodMk_left hs).comp measurable_snd)
  rw [MeasureTheory.lintegral_prod _ hmeas_f.aemeasurable]
  simp_rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs),
    lintegral_mul_const _ (measurable_measure_prodMk_left ht), ← Measure.prod_apply ht,
    ← Measure.prod_apply hs]
  ring

private theorem outRateG_props_s [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) (ph : Fin 2) (m : ℤ) :
    Continuous (outRateG θ i j ph m)
      ∧ (∀ u, 0 ≤ outRateG θ i j ph m u)
      ∧ ∃ M, ∀ u, outRateG θ i j ph m u ≤ M := by
  have hw0 := sigmoid_pos (3 / 2 - 1 / 3 * PathSample.xiPairNet θ i j
    + 1 / 2 * θ (.linkRegimeParam i j 9 m))
  have hw1 := sigmoid_lt_one (3 / 2 - 1 / 3 * PathSample.xiPairNet θ i j
    + 1 / 2 * θ (.linkRegimeParam i j 9 m))
  have hm1 := PathSample.logNorm_pos (Real.log (30 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
    (2 / 5) (θ (.linkRegimeParam i j 7 m))
  have hm2 := PathSample.logNorm_pos (Real.log (220 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
    (2 / 5) (θ (.linkRegimeParam i j 8 m))
  have hμ : 0 < PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
      + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m := by
    unfold PathSample.outageWeight PathSample.outageMean₁ PathSample.outageMean₂
    positivity
  have hcont_ld : Continuous fun u => PathSample.linkBlockLoad θ i j m u 1 := by
    unfold PathSample.linkBlockLoad softmaxLoad
    have hgp : ∀ k : Fin 7, Continuous fun u => PathSample.linkGP θ i j k u := fun k => by
      unfold PathSample.linkGP
      exact (hreg.linkMod_cont i j k).comp (continuous_id.div_const _)
    have hden : ∀ u, (0 : ℝ) < 1 + ∑ l : Fin 2, Real.exp (if l = 0 then
        (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
            * Real.tanh (PathSample.linkGP θ i j 0 u)
        else
        (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
            * Real.tanh (PathSample.linkGP θ i j 1 u)) := fun u => by
      have := Finset.sum_nonneg (s := Finset.univ) fun l : Fin 2 => fun _ =>
        (Real.exp_pos (if l = 0 then
          (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
            + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP θ i j 0 u)
          else
          (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
            + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP θ i j 1 u))).le
      linarith
    refine continuous_const.mul (Continuous.div ?_ ?_ fun u => (hden u).ne')
    · simp only [Fin.isValue, Fin.one_eq_zero_iff]
      exact Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul (StreamingWorld.continuous_tanh.comp (hgp 1))))
    · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
      refine continuous_const.add ((Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul (StreamingWorld.continuous_tanh.comp (hgp 0))))).add
        (Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul (StreamingWorld.continuous_tanh.comp (hgp 1))))))
  refine ⟨by unfold outRateG; exact (hcont_ld.const_mul _).div_const _, fun u => ?_,
    (if ph = 0 then PathSample.outageWeight θ i j m
      else 1 - PathSample.outageWeight θ i j m) * (1 / 4)
      / (PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
        + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m),
    fun u => ?_⟩
  · have hld := linkBlockLoad_pos_s θ i j m u 1
    unfold outRateG PathSample.outageWeight PathSample.outageMean₁ PathSample.outageMean₂ at *
    fin_cases ph <;> positivity
  · have hld := linkBlockLoad_le_quarter_s θ i j m u 1
    unfold outRateG
    have hc : 0 ≤ if ph = 0 then PathSample.outageWeight θ i j m
        else 1 - PathSample.outageWeight θ i j m := by
      unfold PathSample.outageWeight; split_ifs <;> linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hld hc) hμ.le

private theorem outageRaw_monotone_s [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) : Monotone (outageRaw θ ω i j) := by
  have heq : outageRaw θ ω i j = switchedCoxRaw (θ (.swLinkCells i j))
      (PathSample.linkSwRate θ i j) (outRateG θ i j 0) (outRateG θ i j 1)
      (PathSample.outageMean₁ θ i j) (PathSample.outageMean₂ θ i j)
      (fun m => ω (.outageCells i j 0 m)) (fun m => ω (.outageCells i j 1 m)) := rfl
  rw [heq]
  exact switchedCoxRaw_monotone (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le
    (M₁ := fun m => (outRateG_props_s hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (outRateG_props_s hreg i j 1 m).2.2.choose)
    (fun m => (outRateG_props_s hreg i j 0 m).1)
    (fun m => (outRateG_props_s hreg i j 1 m).1)
    (fun m => (outRateG_props_s hreg i j 0 m).2.1)
    (fun m => (outRateG_props_s hreg i j 1 m).2.1)
    (fun m => (outRateG_props_s hreg i j 0 m).2.2.choose_spec)
    (fun m => (outRateG_props_s hreg i j 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.outage_zero i j 0 m) (fun m => hreg.outage_zero i j 1 m)
    (fun m => hreg.outage_mono i j 0 m) (fun m => hreg.outage_mono i j 1 m)

private theorem outageRaw_rightContinuous_s [DecidableEq H] {θ : HyperPaths H R}
    {ω : DynPaths H R} (hreg : PathsRegular θ ω) (hrc : PathsRightCont θ ω) (i j : H) (t : Time) :
    ContinuousWithinAt (outageRaw θ ω i j) (Set.Ici t) t := by
  have heq : outageRaw θ ω i j = switchedCoxRaw (θ (.swLinkCells i j))
      (PathSample.linkSwRate θ i j) (outRateG θ i j 0) (outRateG θ i j 1)
      (PathSample.outageMean₁ θ i j) (PathSample.outageMean₂ θ i j)
      (fun m => ω (.outageCells i j 0 m)) (fun m => ω (.outageCells i j 1 m)) := rfl
  rw [heq]
  set sw := θ (.swLinkCells i j)
  set lamSw := PathSample.linkSwRate θ i j
  have hlam : 0 ≤ lamSw := (PathSample.logNorm_pos _ _ _).le
  let S : Finset ℤ := Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw (t + 1)))
  have hcont_ci : ∀ (ph : Fin 2) (m : ℤ),
      Continuous (regimeCumIntensity sw lamSw (outRateG θ i j ph) m) := fun ph m => by
    obtain ⟨hc, hnn, M, hbdd⟩ := outRateG_props_s hreg i j ph m
    have hMnn : 0 ≤ M := (hnn 0).trans (hbdd 0)
    have hlip : LipschitzWith (Real.toNNReal M)
        (regimeCumIntensity sw lamSw (outRateG θ i j ph) m) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      have hsub := regimeCumIntensity_sub (hreg.swLink_mono i j) hlam m hc hnn hbdd v u
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hMnn, hsub]
      have hbd : ∀ x ∈ Set.uIoc v u,
          ‖if regimeIdx sw lamSw x = m then outRateG θ i j ph m x else 0‖ ≤ M :=
        fun x _ => by
          split_ifs
          · rw [Real.norm_of_nonneg (hnn x)]; exact hbdd x
          · simpa using hMnn
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    exact hlip.continuous
  have hcomp : ∀ (ph : Fin 2) (m : ℤ),
      ContinuousWithinAt (fun u => ω (.outageCells i j ph m)
        (regimeCumIntensity sw lamSw (outRateG θ i j ph) m u)) (Set.Ici t) t := fun ph m => by
    obtain ⟨hc, hnn, M, hbdd⟩ := outRateG_props_s hreg i j ph m
    have hIc := (hcont_ci ph m).continuousWithinAt (s := Set.Ici t) (x := t)
    have hmap : Set.MapsTo (regimeCumIntensity sw lamSw (outRateG θ i j ph) m) (Set.Ici t)
        (Set.Ici (regimeCumIntensity sw lamSw (outRateG θ i j ph) m t)) := fun _ hu =>
      regimeCumIntensity_mono (hreg.swLink_mono i j) hlam m hc hnn hbdd hu
    exact (hrc.outage_rc i j ph m _).comp hIc hmap
  have hg_rc : ContinuousWithinAt (fun u => ∑ m ∈ S,
      (PathSample.outageMean₁ θ i j m * ω (.outageCells i j 0 m)
          (regimeCumIntensity sw lamSw (outRateG θ i j 0) m u)
        + PathSample.outageMean₂ θ i j m * ω (.outageCells i j 1 m)
          (regimeCumIntensity sw lamSw (outRateG θ i j 1) m u))) (Set.Ici t) t :=
    continuousWithinAt_finset_sum_s S fun m _ =>
      (continuousWithinAt_const.mul (hcomp 0 m)).add (continuousWithinAt_const.mul (hcomp 1 m))
  refine hg_rc.congr_of_eventuallyEq ?_ ?_
  · refine Filter.mem_of_superset (Icc_mem_nhdsGE (by linarith : t < t + 1)) fun u hu => ?_
    exact switchedCoxRaw_eq_sum (hreg.swLink_zero i j) (hreg.swLink_mono i j) hlam
      (outRateG θ i j 0) (outRateG θ i j 1) _ _
      (fun m => hreg.outage_zero i j 0 m) (fun m => hreg.outage_zero i j 1 m) fun m hm => by
        simp only [Finset.mem_Icc, S] at hm ⊢
        exact ⟨(min_le_min_left 0 (regimeIdx_mono (hreg.swLink_mono i j) hlam hu.1)).trans hm.1,
          hm.2.trans (max_le_max_left 0 (regimeIdx_mono (hreg.swLink_mono i j) hlam hu.2))⟩
  · exact switchedCoxRaw_eq_sum (hreg.swLink_zero i j) (hreg.swLink_mono i j) hlam
      (outRateG θ i j 0) (outRateG θ i j 1) _ _
      (fun m => hreg.outage_zero i j 0 m) (fun m => hreg.outage_zero i j 1 m) fun m hm => by
        simp only [Finset.mem_Icc, S] at hm ⊢
        exact ⟨hm.1, hm.2.trans (max_le_max_left 0
          (regimeIdx_mono (hreg.swLink_mono i j) hlam (by linarith : t ≤ t + 1)))⟩

private theorem noArqOutageRawM_eq_raw_s [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) (i j : H) :
    noArqOutageRawM (θ, ω) i j = outageRaw θ ω i j := by
  funext t
  have heq : outageRaw θ ω i j t = switchedCoxRaw (θ (.swLinkCells i j))
      (PathSample.linkSwRate θ i j) (outRateG θ i j 0) (outRateG θ i j 1)
      (PathSample.outageMean₁ θ i j) (PathSample.outageMean₂ θ i j)
      (fun m => ω (.outageCells i j 0 m)) (fun m => ω (.outageCells i j 1 m)) t := rfl
  rw [heq]
  unfold noArqOutageRawM noArqSwitchedCoxRawM switchedCoxRaw
  have hrl : ∀ u, regimeIdxM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u
      = regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u := fun u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swLink_rc i j _)]
  have hgpl : ∀ idx u, linkGPM θ i j idx u = PathSample.linkGP θ i j idx u := fun idx u =>
    valueAfter_eq (hrc.linkMod_rc i j idx _)
  have hr : ∀ ph, outageRateM θ i j ph = outRateG θ i j ph := fun ph => by
    funext m u; unfold outageRateM outRateG linkBlockLoadM PathSample.linkBlockLoad
    simp only [hgpl]
  simp only [hrl, regimeCumIntensityM, hr, valueAfter_eq (hrc.outage_rc i j _ _ _)]
  rfl

/-- Static wireless exposure `xiPairNet` of directed link `(i, j)` extracted directly from `θ_s`. -/
def staticXiPairNet (θ_s : StaticHyperSpace H R) (i j : H) : ℝ :=
  max ((4 / 5 : ℝ) * θ_s ⟨.xiGlobalNet, rfl⟩ + (3 / 5 : ℝ) * θ_s ⟨.xiHostNet i, rfl⟩)
    ((4 / 5 : ℝ) * θ_s ⟨.xiGlobalNet, rfl⟩ + (3 / 5 : ℝ) * θ_s ⟨.xiHostNet j, rfl⟩)

/-- Static regime switch rate `linkSwRate` of directed link `(i, j)` extracted from `θ_s`. -/
def staticLinkSwRate (θ_s : StaticHyperSpace H R) (i j : H) : ℝ :=
  PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swLinkRateG i j, rfl⟩)

/-- Closed-form lower bound on `condNoArqOutageProb i j θ_s` valid on any static slice where
`staticXiPairNet θ_s i j ∈ [wn_lo, wn_hi]` and `staticLinkSwRate θ_s i j * (h + δ) ≤ 1 / 20`. -/
noncomputable def noArqOutageProbLB (wn_lo wn_hi : ℝ) (δ : ℚ) (h : ℝ) : ℝ :=
  let μ₁_lo := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_lo - 2 / 5)
  let μ₁_hi := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5)
  let μ₂_hi := (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5)
  let w_lo := sigmoid (3 / 2 - (1 / 3 : ℝ) * wn_hi)
  let a0_hi := -4 + (7 / 5 : ℝ) * wn_hi
  let a1_lo := -9 + 2 * wn_lo
  let load_lo := (1 / 4 : ℝ) * (Real.exp a1_lo / (1 + Real.exp a0_hi + Real.exp a1_lo))
  let Λ_lo := (w_lo * load_lo / (μ₁_hi + μ₂_hi)) * (δ : ℝ)
  (1 / 2 : ℝ) * (1 / 9 : ℝ) * (Λ_lo * Real.exp (-Λ_lo - ((δ : ℝ) + h) / μ₁_lo))

theorem noArqOutageProbLB_pos {wn_lo wn_hi : ℝ} {δ : ℚ} (hδ : (0 : ℝ) < (δ : ℝ)) (h : ℝ) :
    0 < noArqOutageProbLB wn_lo wn_hi δ h := by
  unfold noArqOutageProbLB
  have hw := sigmoid_pos (3 / 2 - (1 / 3 : ℝ) * wn_hi)
  have h1 := Real.exp_pos ((2 / 5 : ℝ) * wn_lo - 2 / 5)
  have h2 := Real.exp_pos ((2 / 5 : ℝ) * wn_hi + 2 / 5)
  have h3 := Real.exp_pos (-4 + (7 / 5 : ℝ) * wn_hi)
  have h4 := Real.exp_pos (-9 + 2 * wn_lo)
  have h5 := Real.exp_pos (-((sigmoid (3 / 2 - (1 / 3 : ℝ) * wn_hi) *
    ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * wn_lo) /
      (1 + Real.exp (-4 + (7 / 5 : ℝ) * wn_hi) + Real.exp (-9 + 2 * wn_lo)))) /
    ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5) +
      (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5))) * (δ : ℝ)) -
    ((δ : ℝ) + h) / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_lo - 2 / 5)))
  positivity

/-- Deterministic witness: on `E_base ∩ E_param ∩ E_jump` (plus tameness), the link-`(i, j)`
outage backlog at the FIFO release time `t₀ = backlog (linkPausedRaw ...) 0` is strictly positive,
so `(θ, ω) ∈ linkOutageAtM i j 0`. -/
private theorem mem_linkOutageAtM_of_witness [DecidableEq H]
    {θ_s : StaticHyperSpace H R} {q : DynHyperSpace H R × DynSpace H R}
    {i j : H} {wn_lo wn_hi : ℝ} {δ : ℚ} {h : ℝ}
    (hδ : (0 : ℝ) < (δ : ℝ))
    (hwn_lo : wn_lo ≤ staticXiPairNet θ_s i j) (hwn_hi : staticXiPairNet θ_s i j ≤ wn_hi)
    (htame_lp : Tame (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j))
    (htame_out : Tame (outageRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j))
    (hbl_lt : backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1)
      (extractDyn q.2) i j) 0 < h)
    (hnosw : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
      - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) = 0)
    (hz0 : q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩ ≤ 5 / 2)
    (hz2 : -(5 / 2 : ℝ) ≤ q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩)
    (hz7 : q.1 ⟨.linkRegimeParam i j 7 0, rfl⟩ ∈ Set.Icc (-1 : ℝ) 1)
    (hz8 : q.1 ⟨.linkRegimeParam i j 8 0, rfl⟩ ≤ 1)
    (hz9 : (0 : ℝ) ≤ q.1 ⟨.linkRegimeParam i j 9 0, rfl⟩)
    (hjump :
      let μ₁_lo := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_lo - 2 / 5)
      let μ₁_hi := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5)
      let μ₂_hi := (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5)
      let w_lo := sigmoid (3 / 2 - (1 / 3 : ℝ) * wn_hi)
      let a0_hi := -4 + (7 / 5 : ℝ) * wn_hi
      let a1_lo := -9 + 2 * wn_lo
      let load_lo := (1 / 4 : ℝ) * (Real.exp a1_lo / (1 + Real.exp a0_hi + Real.exp a1_lo))
      let Λ_lo := (w_lo * load_lo / (μ₁_hi + μ₂_hi)) * (δ : ℝ)
      ((δ : ℝ) + h) / μ₁_lo
        < pausedPath (q.2 (.outageCells i j 0 0)) 0
          - pausedPath (q.2 (.outageCells i j 0 0)) (-Λ_lo)) :
    assemblePaths (extractStaticHyper θ_s) (extractCond q) ∈ linkOutageAtM i j 0 := by
  set θ := extractHyper (assembleRaw θ_s q).1
  set ω := extractDyn q.2
  have hreg := extractRegular (assembleRaw θ_s q).1 q.2
  have hrc := extractRightCont (assembleRaw θ_s q).1 q.2
  have hpaths : assemblePaths (extractStaticHyper θ_s) (extractCond q) = (θ, ω) :=
    (extractPaths_assembleRaw θ_s q).symm
  have hwn_eq : PathSample.xiPairNet θ i j = staticXiPairNet θ_s i j := rfl
  have hlam_eq : PathSample.linkSwRate θ i j = staticLinkSwRate θ_s i j := rfl
  have hlam_nn : 0 ≤ staticLinkSwRate θ_s i j := (PathSample.logNorm_pos _ _ _).le
  have hsw_eq : ∀ s, θ (.swLinkCells i j) s = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) s :=
    fun _ => rfl
  -- Step 1: regimeIdx = 0 on [-δ, h].
  have hrg_zero : ∀ u ∈ Set.Icc (-(δ : ℝ)) h,
      regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u = 0 := fun u hu => by
    unfold regimeIdx
    rw [hlam_eq, hsw_eq]
    have hsw0 : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) 0 = 0 := pausedPath_zero _
    have hswm := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
    have hlo : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ)))
        ≤ pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) 0 := hswm (by nlinarith)
    have hhi : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) 0
        ≤ pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h) :=
      hswm (mul_nonneg hlam_nn (by linarith [backlog_nonneg (linkPausedRaw θ ω i j) 0]))
    have hlo0 : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩)
        (-(staticLinkSwRate θ_s i j * (δ : ℝ))) = 0 := by linarith
    have hhi0 : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h) = 0 :=
      by linarith
    have hle1 : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ)))
        ≤ pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * u) :=
      hswm (by nlinarith [hu.1])
    have hle2 : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * u)
        ≤ pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h) :=
      hswm (mul_le_mul_of_nonneg_left hu.2 hlam_nn)
    have heq0 : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * u) = 0 := by
      linarith
    rw [heq0]; norm_num
  -- Step 2: Uniform lower bound on `outRateG θ i j 0 0 u` for all `u`.
  set μ₁_lo := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_lo - 2 / 5)
  set μ₁_hi := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5)
  set μ₂_hi := (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5)
  set w_lo := sigmoid (3 / 2 - (1 / 3 : ℝ) * wn_hi)
  set a0_hi := -4 + (7 / 5 : ℝ) * wn_hi
  set a1_lo := -9 + 2 * wn_lo
  set load_lo := (1 / 4 : ℝ) * (Real.exp a1_lo / (1 + Real.exp a0_hi + Real.exp a1_lo))
  set Λ_lo := (w_lo * load_lo / (μ₁_hi + μ₂_hi)) * (δ : ℝ)
  have hμ1_lo : μ₁_lo ≤ PathSample.outageMean₁ θ i j 0 := by
    unfold PathSample.outageMean₁ PathSample.logNorm
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), hwn_eq, mul_assoc, ← Real.exp_add,
      show (30 / 1000 : ℝ) = 3 / 100 by norm_num]
    have h7 : θ (.linkRegimeParam i j 7 0) = q.1 ⟨.linkRegimeParam i j 7 0, rfl⟩ := rfl
    rw [h7]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hz7.1])) (by norm_num)
  have hμ1_hi : PathSample.outageMean₁ θ i j 0 ≤ μ₁_hi := by
    unfold PathSample.outageMean₁ PathSample.logNorm
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), hwn_eq, mul_assoc, ← Real.exp_add,
      show (30 / 1000 : ℝ) = 3 / 100 by norm_num]
    have h7 : θ (.linkRegimeParam i j 7 0) = q.1 ⟨.linkRegimeParam i j 7 0, rfl⟩ := rfl
    rw [h7]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hz7.2])) (by norm_num)
  have hμ2_hi : PathSample.outageMean₂ θ i j 0 ≤ μ₂_hi := by
    unfold PathSample.outageMean₂ PathSample.logNorm
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), hwn_eq, mul_assoc, ← Real.exp_add,
      show (220 / 1000 : ℝ) = 11 / 50 by norm_num]
    have h8 : θ (.linkRegimeParam i j 8 0) = q.1 ⟨.linkRegimeParam i j 8 0, rfl⟩ := rfl
    rw [h8]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hw_lo : w_lo ≤ PathSample.outageWeight θ i j 0 := by
    dsimp only [w_lo]
    unfold PathSample.outageWeight sigmoid
    have h9 : θ (.linkRegimeParam i j 9 0) = q.1 ⟨.linkRegimeParam i j 9 0, rfl⟩ := rfl
    rw [hwn_eq, h9]
    have hpos_d : 0 < 1 + Real.exp (-(3 / 2 - 1 / 3 * staticXiPairNet θ_s i j
        + 1 / 2 * q.1 ⟨.linkRegimeParam i j 9 0, rfl⟩)) := by positivity
    have hle_e : Real.exp (-(3 / 2 - 1 / 3 * staticXiPairNet θ_s i j
        + 1 / 2 * q.1 ⟨.linkRegimeParam i j 9 0, rfl⟩)) ≤ Real.exp (-(3 / 2 - 1 / 3 * wn_hi)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact inv_anti₀ hpos_d (by linarith)
  have hμ_le : PathSample.outageWeight θ i j 0 * PathSample.outageMean₁ θ i j 0
      + (1 - PathSample.outageWeight θ i j 0) * PathSample.outageMean₂ θ i j 0
      ≤ μ₁_hi + μ₂_hi := by
    have hw0 := sigmoid_pos (3 / 2 - 1 / 3 * PathSample.xiPairNet θ i j
      + 1 / 2 * θ (.linkRegimeParam i j 9 0))
    have hw1 := sigmoid_lt_one (3 / 2 - 1 / 3 * PathSample.xiPairNet θ i j
      + 1 / 2 * θ (.linkRegimeParam i j 9 0))
    have hm1 := PathSample.logNorm_pos (Real.log (30 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
      (2 / 5) (θ (.linkRegimeParam i j 7 0))
    have hm2 := PathSample.logNorm_pos (Real.log (220 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
      (2 / 5) (θ (.linkRegimeParam i j 8 0))
    unfold PathSample.outageWeight PathSample.outageMean₁ PathSample.outageMean₂ at *
    nlinarith
  have hload_ge : ∀ u : Time, load_lo ≤ PathSample.linkBlockLoad θ i j 0 u 1 := fun u => by
    unfold PathSample.linkBlockLoad softmaxLoad
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h10]
    set x0 := (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 0))
      + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 0)) * Real.tanh (PathSample.linkGP θ i j 0 u)
    set x1 := (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 0))
      + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 0)) * Real.tanh (PathSample.linkGP θ i j 1 u)
    have h0_le : x0 ≤ a0_hi := by
      have hz0' : θ (.linkRegimeParam i j 0 0) = q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩ := rfl
      have ht := StreamingWorld.abs_tanh_le_one (PathSample.linkGP θ i j 0 u)
      have hs0 := sigmoid_pos ((1 / 2) * θ (.linkRegimeParam i j 1 0))
      have hs1 := sigmoid_lt_one ((1 / 2) * θ (.linkRegimeParam i j 1 0))
      have hth : Real.tanh (PathSample.linkGP θ i j 0 u) ≤ 1 := (abs_le.mp ht).2
      dsimp only [x0, a0_hi]; rw [hwn_eq, hz0']; nlinarith
    have h1_ge : a1_lo ≤ x1 := by
      have hz2' : θ (.linkRegimeParam i j 2 0) = q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩ := rfl
      have ht := StreamingWorld.abs_tanh_le_one (PathSample.linkGP θ i j 1 u)
      have hs0 := sigmoid_pos ((1 / 2) * θ (.linkRegimeParam i j 3 0))
      have hs1 := sigmoid_lt_one ((1 / 2) * θ (.linkRegimeParam i j 3 0))
      have hth : -1 ≤ Real.tanh (PathSample.linkGP θ i j 1 u) := (abs_le.mp ht).1
      dsimp only [x1, a1_lo]; rw [hwn_eq, hz2']; nlinarith
    have he0 : Real.exp x0 ≤ Real.exp a0_hi := Real.exp_le_exp.mpr h0_le
    have he1 : Real.exp a1_lo ≤ Real.exp x1 := Real.exp_le_exp.mpr h1_ge
    have hpos_d1 : 0 < 1 + Real.exp a0_hi + Real.exp a1_lo := by positivity
    have hpos_d2 : 0 < 1 + (Real.exp x0 + Real.exp x1) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ hpos_d1 hpos_d2]
    nlinarith [Real.exp_pos a1_lo, Real.exp_pos x1, Real.exp_pos x0, Real.exp_pos a0_hi]
  have hrate_ge : ∀ u : Time, w_lo * load_lo / (μ₁_hi + μ₂_hi) ≤ outRateG θ i j 0 0 u := fun u => by
    unfold outRateG
    simp only [↓reduceIte]
    have hμ_pos : 0 < PathSample.outageWeight θ i j 0 * PathSample.outageMean₁ θ i j 0
        + (1 - PathSample.outageWeight θ i j 0) * PathSample.outageMean₂ θ i j 0 := by
      have hw0 := sigmoid_pos (3 / 2 - 1 / 3 * PathSample.xiPairNet θ i j
        + 1 / 2 * θ (.linkRegimeParam i j 9 0))
      have hw1 := sigmoid_lt_one (3 / 2 - 1 / 3 * PathSample.xiPairNet θ i j
        + 1 / 2 * θ (.linkRegimeParam i j 9 0))
      have hm1 := PathSample.logNorm_pos (Real.log (30 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
        (2 / 5) (θ (.linkRegimeParam i j 7 0))
      have hm2 := PathSample.logNorm_pos
        (Real.log (220 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
        (2 / 5) (θ (.linkRegimeParam i j 8 0))
      unfold PathSample.outageWeight PathSample.outageMean₁ PathSample.outageMean₂ at *
      positivity
    have hnum_ge : w_lo * load_lo ≤ PathSample.outageWeight θ i j 0
        * PathSample.linkBlockLoad θ i j 0 u 1 :=
      mul_le_mul hw_lo (hload_ge u) (by unfold load_lo; positivity)
        (sigmoid_pos _).le
    have hden_pos : 0 < μ₁_hi + μ₂_hi := by unfold μ₁_hi μ₂_hi; positivity
    have hwl_nn : 0 ≤ w_lo * load_lo := by
      unfold w_lo load_lo; have := sigmoid_pos (3 / 2 - 1 / 3 * wn_hi); positivity
    exact (div_le_div_of_nonneg_left hwl_nn hμ_pos hμ_le).trans
      (div_le_div_of_nonneg_right hnum_ge hμ_pos.le)
  -- Step 3: Intensity at `-δ` is at most `-Λ_lo`, so `outageRaw 0 - outageRaw (-δ) > δ + h`.
  have hI1_le : regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
      (outRateG θ i j 0) 0 (-(δ : ℝ)) ≤ -Λ_lo := by
    unfold regimeCumIntensity
    rw [intervalIntegral.integral_symm]
    have hcongr : ∫ u in (-(δ : ℝ))..0,
        (if regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u = 0
          then outRateG θ i j 0 0 u else 0)
        = ∫ u in (-(δ : ℝ))..0, outRateG θ i j 0 0 u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      have h0 : regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u = 0 :=
        hrg_zero u ⟨hu.1, hu.2.trans (by linarith [backlog_nonneg (linkPausedRaw θ ω i j) 0])⟩
      rw [ite_eq_left h0]
    rw [hcongr]
    have hmono : ∫ _u in (-(δ : ℝ))..0, (w_lo * load_lo / (μ₁_hi + μ₂_hi))
        ≤ ∫ u in (-(δ : ℝ))..0, outRateG θ i j 0 0 u :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((outRateG_props_s hreg i j 0 0).1.intervalIntegrable _ _) fun u _ => hrate_ge u
    rw [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul, mul_comm] at hmono
    linarith
  have hI2_le : regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
      (outRateG θ i j 1) 0 (-(δ : ℝ)) ≤ 0 := by
    have := regimeCumIntensity_mono (hreg.swLink_mono i j)
      (lamSw := PathSample.linkSwRate θ i j) (PathSample.logNorm_pos _ _ _).le 0
      (outRateG_props_s hreg i j 1 0).1 (outRateG_props_s hreg i j 1 0).2.1
      (outRateG_props_s hreg i j 1 0).2.2.choose_spec (show (-(δ : ℝ)) ≤ 0 by linarith)
    simpa [regimeCumIntensity_zero] using this
  have hout0 : outageRaw θ ω i j 0 = 0 := by
    unfold outageRaw
    exact switchedCoxRaw_zero _ _ _ _ _ (fun m => hreg.outage_zero i j 0 m)
      (fun m => hreg.outage_zero i j 1 m)
  have hout_neg : outageRaw θ ω i j (-(δ : ℝ))
      = PathSample.outageMean₁ θ i j 0 * ω (.outageCells i j 0 0)
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (outRateG θ i j 0) 0 (-(δ : ℝ)))
        + PathSample.outageMean₂ θ i j 0 * ω (.outageCells i j 1 0)
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (outRateG θ i j 1) 0 (-(δ : ℝ))) := by
    have hrg_neg : regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) (-(δ : ℝ)) = 0 :=
      hrg_zero (-(δ : ℝ)) ⟨le_rfl, by linarith [backlog_nonneg (linkPausedRaw θ ω i j) 0]⟩
    have heq : outageRaw θ ω i j (-(δ : ℝ)) = switchedCoxRaw (θ (.swLinkCells i j))
        (PathSample.linkSwRate θ i j) (outRateG θ i j 0) (outRateG θ i j 1)
        (PathSample.outageMean₁ θ i j) (PathSample.outageMean₂ θ i j)
        (fun m => ω (.outageCells i j 0 m)) (fun m => ω (.outageCells i j 1 m)) (-(δ : ℝ)) := rfl
    rw [heq]; unfold switchedCoxRaw; rw [hrg_neg]; simp
  have h2_le0 : ω (.outageCells i j 1 0)
      (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (outRateG θ i j 1) 0 (-(δ : ℝ))) ≤ 0 := by
    rw [← hreg.outage_zero i j 1 0]
    exact hreg.outage_mono i j 1 0 hI2_le
  have h1_le : ω (.outageCells i j 0 0)
      (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (outRateG θ i j 0) 0 (-(δ : ℝ)))
      ≤ ω (.outageCells i j 0 0) (-Λ_lo) :=
    hreg.outage_mono i j 0 0 hI1_le
  have hinc_gt : (δ : ℝ) + h < outageRaw θ ω i j 0 - outageRaw θ ω i j (-(δ : ℝ)) := by
    have hm1_nn : 0 ≤ PathSample.outageMean₁ θ i j 0 := (PathSample.logNorm_pos _ _ _).le
    have hm2_nn : 0 ≤ PathSample.outageMean₂ θ i j 0 := (PathSample.logNorm_pos _ _ _).le
    have hμ1_lo_pos : 0 < μ₁_lo := by unfold μ₁_lo; positivity
    have hjump' : ((δ : ℝ) + h) / μ₁_lo
        < ω (.outageCells i j 0 0) 0 - ω (.outageCells i j 0 0) (-Λ_lo) := hjump
    have hdiff_nn : 0 ≤ ω (.outageCells i j 0 0) 0 - ω (.outageCells i j 0 0) (-Λ_lo) :=
      sub_nonneg.mpr (hreg.outage_mono i j 0 0 (by
        have hΛ_nn : 0 ≤ Λ_lo := by
          unfold Λ_lo w_lo load_lo μ₁_hi μ₂_hi
          have := sigmoid_pos (3 / 2 - 1 / 3 * wn_hi); positivity
        linarith))
    have hterm1 : (δ : ℝ) + h
        < PathSample.outageMean₁ θ i j 0 * (ω (.outageCells i j 0 0) 0
          - ω (.outageCells i j 0 0) (-Λ_lo)) := by
      calc (δ : ℝ) + h = μ₁_lo * (((δ : ℝ) + h) / μ₁_lo) := (mul_div_cancel₀ _ hμ1_lo_pos.ne').symm
        _ < μ₁_lo * (ω (.outageCells i j 0 0) 0 - ω (.outageCells i j 0 0) (-Λ_lo)) :=
            mul_lt_mul_of_pos_left hjump' hμ1_lo_pos
        _ ≤ PathSample.outageMean₁ θ i j 0 * (ω (.outageCells i j 0 0) 0
            - ω (.outageCells i j 0 0) (-Λ_lo)) := mul_le_mul_of_nonneg_right hμ1_lo hdiff_nn
    have h0_eq : ω (.outageCells i j 0 0) 0 = 0 := hreg.outage_zero i j 0 0
    rw [hout0, hout_neg]
    nlinarith
  -- Step 4: Conclude `0 < backlogM (noArqOutageRawM ...) (backlogM (noArqLinkPausedRawM ...) 0)`.
  set t₀ := backlog (linkPausedRaw θ ω i j) 0
  have ht0_nn : 0 ≤ t₀ := backlog_nonneg _ _
  have hlp_bl : backlogM (noArqLinkPausedRawM (θ, ω) i j) 0 = t₀ := by
    rw [noArqLinkPausedRawM_eq_raw_s hrc i j]
    exact backlogM_eq (linkPausedRaw_monotone_s hreg i j)
      (linkPausedRaw_rightContinuous_s hreg hrc i j)
      (isBacklog_backlog htame_lp (linkPausedRaw_monotone_s hreg i j) 0)
  have hout_bl : backlogM (noArqOutageRawM (θ, ω) i j) t₀ = backlog (outageRaw θ ω i j) t₀ := by
    rw [noArqOutageRawM_eq_raw_s hrc i j]
    exact backlogM_eq (outageRaw_monotone_s hreg i j)
      (outageRaw_rightContinuous_s hreg hrc i j)
      (isBacklog_backlog htame_out (outageRaw_monotone_s hreg i j) t₀)
  have hge_inc : outageRaw θ ω i j t₀ - outageRaw θ ω i j (-(δ : ℝ)) - (t₀ - (-(δ : ℝ)))
      ≤ backlog (outageRaw θ ω i j) t₀ :=
    (isBacklog_backlog htame_out (outageRaw_monotone_s hreg i j) t₀).1
      ⟨-(δ : ℝ), by linarith, rfl⟩
  have hmono_t0 : outageRaw θ ω i j 0 ≤ outageRaw θ ω i j t₀ :=
    outageRaw_monotone_s hreg i j ht0_nn
  change 0 < backlogM (noArqOutageRawM (assemblePaths (extractStaticHyper θ_s) (extractCond q)) i j)
    (0 + backlogM (noArqLinkPausedRawM
      (assemblePaths (extractStaticHyper θ_s) (extractCond q)) i j) 0)
  rw [hpaths, hlp_bl, zero_add, hout_bl]
  linarith

private theorem noArqLinkPausedRawM_eq_of_eq_coords [DecidableEq H] (i j : H)
    {q₁ q₂ : PathSpace H R}
    (hsw : q₁.1 (.swLinkCells i j) = q₂.1 (.swLinkCells i j))
    (hlam : PathSample.linkSwRate q₁.1 i j = PathSample.linkSwRate q₂.1 i j)
    (hxi : PathSample.xiPairNet q₁.1 i j = PathSample.xiPairNet q₂.1 i j)
    (hgp : ∀ idx : Fin 7, q₁.1 (.linkModGP i j idx) = q₂.1 (.linkModGP i j idx))
    (hmt : ∀ idx : Fin 7, q₁.1 (.linkModTimeG i j idx) = q₂.1 (.linkModTimeG i j idx))
    (hparam : ∀ (k : Fin 30) (m : ℤ), k ≠ 7 → k ≠ 8 → k ≠ 9 →
      q₁.1 (.linkRegimeParam i j k m) = q₂.1 (.linkRegimeParam i j k m))
    (hcell : ∀ (ph : Fin 2) (m : ℤ),
      q₁.2 (.linkPauseCells i j ph m) = q₂.2 (.linkPauseCells i j ph m)) :
    noArqLinkPausedRawM q₁ i j = noArqLinkPausedRawM q₂ i j := by
  have hgpM : ∀ (idx : Fin 7) (s : Time), linkGPM q₁.1 i j idx s = linkGPM q₂.1 i j idx s :=
    fun idx s => by unfold linkGPM; rw [hgp idx, hmt idx]
  have hrate : ∀ ph, linkPauseRateM q₁.1 i j ph = linkPauseRateM q₂.1 i j ph := fun ph => by
    funext m s
    unfold linkPauseRateM linkBlockLoadM PathSample.linkPauseWeight PathSample.linkPauseMean₁
      PathSample.linkPauseMean₂
    simp only [hxi, hgpM,
      hparam 0 m (by decide) (by decide) (by decide),
      hparam 1 m (by decide) (by decide) (by decide),
      hparam 2 m (by decide) (by decide) (by decide),
      hparam 3 m (by decide) (by decide) (by decide),
      hparam 4 m (by decide) (by decide) (by decide),
      hparam 5 m (by decide) (by decide) (by decide),
      hparam 6 m (by decide) (by decide) (by decide)]
  have hm1 : PathSample.linkPauseMean₁ q₁.1 i j = PathSample.linkPauseMean₁ q₂.1 i j := by
    funext m; unfold PathSample.linkPauseMean₁
    rw [hxi, hparam 4 m (by decide) (by decide) (by decide)]
  have hm2 : PathSample.linkPauseMean₂ q₁.1 i j = PathSample.linkPauseMean₂ q₂.1 i j := by
    funext m; unfold PathSample.linkPauseMean₂
    rw [hxi, hparam 5 m (by decide) (by decide) (by decide)]
  funext t
  unfold noArqLinkPausedRawM noArqSwitchedCoxRawM
  simp only [hsw, hlam, hrate, hm1, hm2, hcell]

private theorem condMeasure_noArqBase_ge [DecidableEq H] (dep : Deployment H R) (i j : H)
    (θ_s : StaticHyperSpace H R) {δ : ℚ} {h : ℝ}
    (hδ : (0 : ℝ) < (δ : ℝ)) (hh : 0 < h)
    (hsw_small : staticLinkSwRate θ_s i j * (h + (δ : ℝ)) ≤ 1 / 20)
    (htame_lp : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)) :
    let bl0 : DynHyperSpace H R × DynSpace H R → ℝ := fun q =>
      backlogM (noArqLinkPausedRawM (assemblePaths (extractStaticHyper θ_s) (extractCond q)) i j) 0
    let E_base : Set (DynHyperSpace H R × DynSpace H R) :=
      {q | bl0 q < h}
      ∩ {q | pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
          - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) = 0}
      ∩ {q | q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩ ≤ 5 / 2}
      ∩ {q | -(5 / 2 : ℝ) ≤ q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩}
    ENNReal.ofReal (1 / 2) ≤ condMeasure E_base := by
  intro bl0 E_base
  have hq_m := measurable_noArqLinkPausedRawM_s (H := H) (R := R) i j
  have hbl0_m : Measurable bl0 :=
    (measurable_backlogM_comp hq_m measurable_const).comp
      (measurable_assemblePaths.comp (measurable_const.prodMk measurable_extractCond))
  have hm_sw : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
      - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) :=
    ((measurable_pausedPath _).comp
      ((measurable_pi_apply (⟨HyperCoord.swLinkCells i j, rfl⟩ : DynHyperCoord H R)).comp
        measurable_fst)).sub
    ((measurable_pausedPath _).comp
      ((measurable_pi_apply (⟨HyperCoord.swLinkCells i j, rfl⟩ : DynHyperCoord H R)).comp
        measurable_fst))
  have hm_z : ∀ k : Fin 30, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      q.1 ⟨.linkRegimeParam i j k 0, rfl⟩ := fun k =>
    (measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j k 0, rfl⟩ : DynHyperCoord H R)).comp
      measurable_fst
  have hE_base_m : MeasurableSet E_base :=
    (((measurableSet_Iio.preimage hbl0_m).inter ((measurableSet_singleton 0).preimage hm_sw)).inter
      (measurableSet_Iic.preimage (hm_z 0))).inter (measurableSet_Ici.preimage (hm_z 2))
  have hcompl_sub : E_baseᶜ ⊆ {q | h ≤ bl0 q}
      ∪ {q | pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
        - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) ≠ 0}
      ∪ {q | 5 / 2 < q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩}
      ∪ {q | q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩ < -(5 / 2 : ℝ)} := by
    intro q hq
    simp only [E_base, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and,
      not_le] at hq
    by_cases h1 : h ≤ bl0 q
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
          - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) ≠ 0
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : 5 / 2 < q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩
        · exact Or.inl (Or.inr h3)
        · exact Or.inr (hq ⟨⟨not_le.mp h1, not_ne_iff.mp h2⟩, not_lt.mp h3⟩)
  have h1_le : condMeasure {q | h ≤ bl0 q} ≤ ENNReal.ofReal (1 / 4) := by
    have heq_m : condMeasure {q | h ≤ bl0 q}
        = condMeasure {q : DynHyperSpace H R × DynSpace H R |
            h ≤ backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1)
              (extractDyn q.2) i j) 0} := by
      refine measure_congr ?_
      filter_upwards [htame_lp] with q hq
      have hreg := extractRegular (assembleRaw θ_s q).1 q.2
      have hrc := extractRightCont (assembleRaw θ_s q).1 q.2
      have hbl_eq : bl0 q = backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1)
          (extractDyn q.2) i j) 0 := by
        dsimp only [bl0]
        rw [← extractPaths_assembleRaw θ_s q]
        change backlogM (noArqLinkPausedRawM
          (extractHyper (assembleRaw θ_s q).1, extractDyn q.2) i j) 0 = _
        rw [noArqLinkPausedRawM_eq_raw_s hrc i j]
        exact backlogM_eq (linkPausedRaw_monotone_s hreg i j)
          (linkPausedRaw_rightContinuous_s hreg hrc i j)
          (isBacklog_backlog hq (linkPausedRaw_monotone_s hreg i j) 0)
      simp only [hbl_eq]
    rw [heq_m]
    exact condMeasure_linkPaused_ge_le dep i j θ_s htame_lp hh
  have h2_le : condMeasure {q : DynHyperSpace H R × DynSpace H R |
        pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
        - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) ≠ 0}
      ≤ ENNReal.ofReal (1 / 20) := by
    have hmp_sw : MeasurePreserving (fun q : DynHyperSpace H R × DynSpace H R =>
        q.1 ⟨.swLinkCells i j, rfl⟩) condMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) :=
      (measurePreserving_eval_infinitePi
        (fun c : DynHyperCoord H R => hyperCoordLaw c.1) ⟨.swLinkCells i j, rfl⟩).comp
        MeasureTheory.measurePreserving_fst
    have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp)
      (s := -(staticLinkSwRate θ_s i j * (δ : ℝ))) (t := staticLinkSwRate θ_s i j * h)
      (by have hnn : 0 ≤ staticLinkSwRate θ_s i j := (PathSample.logNorm_pos _ _ _).le; nlinarith)
    have hmeas_ne : MeasurableSet ({x : ℝ | x ≠ 0} : Set ℝ) :=
      (measurableSet_singleton (0 : ℝ)).compl
    have hdiff_m : Measurable fun c : Cells =>
        pausedPath c (staticLinkSwRate θ_s i j * h)
        - pausedPath c (-(staticLinkSwRate θ_s i j * (δ : ℝ))) :=
      (measurable_pausedPath _).sub (measurable_pausedPath _)
    have hpre_eq : {q : DynHyperSpace H R × DynSpace H R |
        pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
        - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) ≠ 0}
        = (fun q : DynHyperSpace H R × DynSpace H R => q.1 ⟨.swLinkCells i j, rfl⟩) ⁻¹'
          ((fun c : Cells => pausedPath c (staticLinkSwRate θ_s i j * h)
            - pausedPath c (-(staticLinkSwRate θ_s i j * (δ : ℝ)))) ⁻¹' {x : ℝ | x ≠ 0}) := rfl
    rw [hpre_eq, hmp_sw.measure_preimage (hmeas_ne.preimage hdiff_m).nullMeasurableSet,
      ← Measure.map_apply hdiff_m hmeas_ne, hlaw.map_eq]
    have hdiff : staticLinkSwRate θ_s i j * h - -(staticLinkSwRate θ_s i j * (δ : ℝ))
        = staticLinkSwRate θ_s i j * (h + (δ : ℝ)) := by ring
    have hnn : 0 ≤ staticLinkSwRate θ_s i j * (h + (δ : ℝ)) :=
      mul_nonneg (PathSample.logNorm_pos _ _ _).le (by linarith)
    refine (pauseLaw_dirac_one_ne_zero_le_s _).trans ?_
    rw [NNReal.coe_one, one_mul, hdiff, Real.coe_toNNReal _ hnn]
    exact ENNReal.ofReal_le_ofReal hsw_small
  have h3_le : condMeasure {q : DynHyperSpace H R × DynSpace H R |
        5 / 2 < q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩}
      ≤ ENNReal.ofReal (1 / 12) := by
    have hmp : MeasurePreserving (fun q : DynHyperSpace H R × DynSpace H R =>
        q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩) condMeasure (gaussianReal 0 1) :=
      (measurePreserving_eval_infinitePi
        (fun c : DynHyperCoord H R => hyperCoordLaw c.1) ⟨.linkRegimeParam i j 0 0, rfl⟩).comp
        MeasureTheory.measurePreserving_fst
    rw [show {q : DynHyperSpace H R × DynSpace H R | 5 / 2 < q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩}
      = (fun q => q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩) ⁻¹' Set.Ioi (5 / 2 : ℝ) from rfl,
      hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    exact (gaussianReal_Ioi_le_exp_s (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal exp_neg_25_div_8_le_s)
  have h4_le : condMeasure {q : DynHyperSpace H R × DynSpace H R |
        q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩ < -(5 / 2 : ℝ)}
      ≤ ENNReal.ofReal (1 / 12) := by
    have hmp : MeasurePreserving (fun q : DynHyperSpace H R × DynSpace H R =>
        q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩) condMeasure (gaussianReal 0 1) :=
      (measurePreserving_eval_infinitePi
        (fun c : DynHyperCoord H R => hyperCoordLaw c.1) ⟨.linkRegimeParam i j 2 0, rfl⟩).comp
        MeasureTheory.measurePreserving_fst
    rw [show {q : DynHyperSpace H R × DynSpace H R |
        q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩ < -(5 / 2 : ℝ)}
      = (fun q => q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩) ⁻¹' Set.Iio (-(5 / 2 : ℝ)) from rfl,
      hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact (gaussianReal_Iio_neg_le_exp_s (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal exp_neg_25_div_8_le_s)
  have hcompl_le : condMeasure E_baseᶜ ≤ ENNReal.ofReal (1 / 2) := by
    calc condMeasure E_baseᶜ
        ≤ condMeasure {q | h ≤ bl0 q}
            + condMeasure {q |
                pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
                - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩)
                    (-(staticLinkSwRate θ_s i j * (δ : ℝ))) ≠ 0}
            + condMeasure {q | 5 / 2 < q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩}
            + condMeasure {q | q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩ < -(5 / 2 : ℝ)} :=
          (measure_mono hcompl_sub).trans
            ((measure_union_le _ _).trans (add_le_add_left
              ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)) _))
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 20)
            + ENNReal.ofReal (1 / 12) + ENNReal.ofReal (1 / 12) :=
          add_le_add (add_le_add (add_le_add h1_le h2_le) h3_le) h4_le
      _ ≤ ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hsum1 : condMeasure E_base + condMeasure E_baseᶜ = 1 := by
    rw [measure_add_measure_compl hE_base_m, measure_univ]
  have h1eq : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  calc ENNReal.ofReal (1 / 2) = 1 - ENNReal.ofReal (1 / 2) := by
          rw [← h1eq, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    _ ≤ 1 - condMeasure E_baseᶜ := tsub_le_tsub_left hcompl_le 1
    _ = condMeasure E_base := by
          rw [← hsum1, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]

private theorem dynHyperMeasure_noArqParam_ge (i j : H) :
    let c7 : DynHyperCoord H R := ⟨.linkRegimeParam i j 7 0, rfl⟩
    let c8 : DynHyperCoord H R := ⟨.linkRegimeParam i j 8 0, rfl⟩
    let c9 : DynHyperCoord H R := ⟨.linkRegimeParam i j 9 0, rfl⟩
    ENNReal.ofReal (1 / 9)
      ≤ dynHyperMeasure {θ_d : DynHyperSpace H R |
          θ_d c7 ∈ Set.Icc (-1 : ℝ) 1 ∧ θ_d c8 ≤ 1 ∧ 0 ≤ θ_d c9} := by
  classical
  intro c7 c8 c9
  let S : Finset (DynHyperCoord H R) := {c7, c8, c9}
  let f : (c : DynHyperCoord H R) → Set c.1.Val := fun c =>
    if h7 : c = c7 then cast (congrArg (fun x : DynHyperCoord H R => Set x.1.Val) h7.symm)
      (Set.Icc (-1 : ℝ) 1)
    else if h8 : c = c8 then cast (congrArg (fun x : DynHyperCoord H R => Set x.1.Val) h8.symm)
      (Set.Iic (1 : ℝ))
    else if h9 : c = c9 then cast (congrArg (fun x : DynHyperCoord H R => Set x.1.Val) h9.symm)
      (Set.Ici (0 : ℝ))
    else Set.univ
  have h78 : c7 ≠ c8 := fun h => by
    have := congrArg Subtype.val h; simp [c7, c8] at this
  have h79 : c7 ≠ c9 := fun h => by
    have := congrArg Subtype.val h; simp [c7, c9] at this
  have h89 : c8 ≠ c9 := fun h => by
    have := congrArg Subtype.val h; simp [c8, c9] at this
  have hset_eq : {θ_d : DynHyperSpace H R |
        θ_d c7 ∈ Set.Icc (-1 : ℝ) 1 ∧ θ_d c8 ≤ 1 ∧ 0 ≤ θ_d c9}
      = Set.pi (S : Set (DynHyperCoord H R)) f := by
    ext θ_d
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩ c (rfl | rfl | rfl)
      · simp only [f, ↓reduceDIte]; exact h1
      · simp only [f, h78.symm, ↓reduceDIte]; exact h2
      · simp only [f, h79.symm, h89.symm, ↓reduceDIte]; exact h3
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · have h := hall c7 (Or.inl rfl); simpa [f] using h
      · have h := hall c8 (Or.inr (Or.inl rfl)); simpa [f, h78.symm] using h
      · have h := hall c9 (Or.inr (Or.inr rfl)); simpa [f, h79.symm, h89.symm] using h
  have hfm : ∀ c ∈ S, MeasurableSet (f c) := fun c hc => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · simp only [f, ↓reduceDIte]; exact measurableSet_Icc
    · simp only [f, h78.symm, ↓reduceDIte]; exact measurableSet_Iic
    · simp only [f, h79.symm, h89.symm, ↓reduceDIte]; exact measurableSet_Ici
  rw [hset_eq]
  unfold dynHyperMeasure
  rw [Measure.infinitePi_pi _ hfm]
  have hprod3 : ∏ c ∈ S, hyperCoordLaw c.1 (f c)
      = gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)
        * gaussianReal 0 1 (Set.Iic (1 : ℝ))
        * gaussianReal 0 1 (Set.Ici (0 : ℝ)) := by
    simp only [S, Finset.prod_insert (show c7 ∉ ({c8, c9} : Finset _) by simp [h78, h79]),
      Finset.prod_insert (show c8 ∉ ({c9} : Finset _) by simp [h89]), Finset.prod_singleton]
    simp only [f, ↓reduceDIte, h78.symm, h79.symm, h89.symm]
    rw [mul_assoc]; rfl
  rw [hprod3]
  calc ENNReal.ofReal (1 / 9)
      = ENNReal.ofReal (1 / 3) * ENNReal.ofReal (2 / 3) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := mul_le_mul' (mul_le_mul' gaussianReal_Icc_neg_one_one_ge
        gaussianReal_Iic_one_ge_two_thirds_s) gaussianReal_Ici_zero_ge_half_s

private theorem dynMeasure_noArqJump_ge (i j : H) {Λ_lo thr : ℝ}
    (hΛ_nn : 0 ≤ Λ_lo) (hthr_nn : 0 ≤ thr) :
    ENNReal.ofReal (Λ_lo * Real.exp (-Λ_lo - thr))
      ≤ dynMeasure {ω : DynSpace H R |
          thr < pausedPath (ω (.outageCells i j 0 0)) 0
            - pausedPath (ω (.outageCells i j 0 0)) (-Λ_lo)} := by
  let d0 : DynCoord H R := .outageCells i j 0 0
  have hmp_d0 : MeasurePreserving (fun ω : DynSpace H R => ω d0) dynMeasure (cellsLaw 1 unitExp) :=
    measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) d0
  have hlaw := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero_slice
    (s := -Λ_lo) (t := 0) (by linarith)
  have hdiff_m : Measurable fun c : Cells => pausedPath c 0 - pausedPath c (-Λ_lo) :=
    (measurable_pausedPath 0).sub (measurable_pausedPath (-Λ_lo))
  have hpre_eq : {ω : DynSpace H R | thr < pausedPath (ω d0) 0 - pausedPath (ω d0) (-Λ_lo)}
      = (fun ω : DynSpace H R => ω d0) ⁻¹'
        ((fun c : Cells => pausedPath c 0 - pausedPath c (-Λ_lo)) ⁻¹' Set.Ioi thr) := rfl
  rw [hpre_eq, hmp_d0.measure_preimage (measurableSet_Ioi.preimage hdiff_m).nullMeasurableSet,
    ← Measure.map_apply hdiff_m measurableSet_Ioi,
    hlaw.map_eq, NNReal.coe_one, one_mul, sub_neg_eq_add, zero_add]
  have hge := pauseLaw_unitExp_Ioi_ge_slice (Real.toNNReal Λ_lo) hthr_nn
  simpa [Real.coe_toNNReal Λ_lo hΛ_nn] using hge

private theorem condMeasure_noArq_factor [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R) (δ : ℚ) (h Λ_lo thr : ℝ) :
    let c7 : DynHyperCoord H R := ⟨.linkRegimeParam i j 7 0, rfl⟩
    let c8 : DynHyperCoord H R := ⟨.linkRegimeParam i j 8 0, rfl⟩
    let c9 : DynHyperCoord H R := ⟨.linkRegimeParam i j 9 0, rfl⟩
    let d0 : DynCoord H R := .outageCells i j 0 0
    let bl0 : DynHyperSpace H R × DynSpace H R → ℝ := fun q =>
      backlogM (noArqLinkPausedRawM (assemblePaths (extractStaticHyper θ_s) (extractCond q)) i j) 0
    let E_base : Set (DynHyperSpace H R × DynSpace H R) :=
      {q | bl0 q < h}
      ∩ {q | pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
          - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) = 0}
      ∩ {q | q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩ ≤ 5 / 2}
      ∩ {q | -(5 / 2 : ℝ) ≤ q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩}
    let E_param : Set (DynHyperSpace H R × DynSpace H R) :=
      {q | q.1 c7 ∈ Set.Icc (-1 : ℝ) 1 ∧ q.1 c8 ≤ 1 ∧ (0 : ℝ) ≤ q.1 c9}
    let E_jump : Set (DynHyperSpace H R × DynSpace H R) :=
      {q | thr < pausedPath (q.2 d0) 0 - pausedPath (q.2 d0) (-Λ_lo)}
    condMeasure (E_base ∩ (E_param ∩ E_jump))
      = condMeasure E_base
        * dynHyperMeasure {θ_d : DynHyperSpace H R |
            θ_d c7 ∈ Set.Icc (-1 : ℝ) 1 ∧ θ_d c8 ≤ 1 ∧ 0 ≤ θ_d c9}
        * dynMeasure {ω : DynSpace H R |
            thr < pausedPath (ω d0) 0 - pausedPath (ω d0) (-Λ_lo)} := by
  classical
  intro c7 c8 c9 d0 bl0 E_base E_param E_jump
  let P₁ : DynHyperCoord H R → Prop := fun c => c = c7 ∨ c = c8 ∨ c = c9
  let P₂ : DynCoord H R → Prop := fun c => c = d0
  let e₁ := splitPiEquiv P₁ (fun c : DynHyperCoord H R => c.1.Val)
  let e₂ := splitPiEquiv P₂ (DynCoord.Val (H := H) (R := R))
  let φ := (e₁.prodCongr e₂).trans prodSwap23_s
  let μH₁ := Measure.infinitePi fun c : {c : DynHyperCoord H R // P₁ c} => hyperCoordLaw c.1.1
  let μH₂ := Measure.infinitePi fun c : {c : DynHyperCoord H R // ¬ P₁ c} => hyperCoordLaw c.1.1
  let μD₁ := Measure.infinitePi fun c : {c : DynCoord H R // P₂ c} => dynCoordLaw c.1
  let μD₂ := Measure.infinitePi fun c : {c : DynCoord H R // ¬ P₂ c} => dynCoordLaw c.1
  have _ : IsProbabilityMeasure μH₁ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure μH₂ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure μD₁ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure μD₂ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have hmp_φ : MeasurePreserving φ condMeasure ((μH₂.prod μD₂).prod (μH₁.prod μD₁)) :=
    (mp_prodSwap23_s μH₁ μH₂ μD₁ μD₂).comp
      ((measurePreserving_splitPiEquiv P₁ _).prod (measurePreserving_splitPiEquiv P₂ _))
  have hbl0_m : Measurable bl0 :=
    (measurable_backlogM_comp (measurable_noArqLinkPausedRawM_s (H := H) (R := R) i j)
      measurable_const).comp
      (measurable_assemblePaths.comp (measurable_const.prodMk measurable_extractCond))
  have hm_sw : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
      - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) :=
    ((measurable_pausedPath _).comp
      ((measurable_pi_apply (⟨HyperCoord.swLinkCells i j, rfl⟩ : DynHyperCoord H R)).comp
        measurable_fst)).sub
    ((measurable_pausedPath _).comp
      ((measurable_pi_apply (⟨HyperCoord.swLinkCells i j, rfl⟩ : DynHyperCoord H R)).comp
        measurable_fst))
  have hm_z : ∀ k : Fin 30, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      q.1 ⟨.linkRegimeParam i j k 0, rfl⟩ := fun k =>
    (measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j k 0, rfl⟩ : DynHyperCoord H R)).comp
      measurable_fst
  have hm_jump_fn : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      pausedPath (q.2 d0) 0 - pausedPath (q.2 d0) (-Λ_lo) :=
    ((measurable_pausedPath 0).comp ((measurable_pi_apply d0).comp measurable_snd)).sub
      ((measurable_pausedPath (-Λ_lo)).comp ((measurable_pi_apply d0).comp measurable_snd))
  have hE_base_m : MeasurableSet E_base :=
    (((measurableSet_Iio.preimage hbl0_m).inter ((measurableSet_singleton 0).preimage hm_sw)).inter
      (measurableSet_Iic.preimage (hm_z 0))).inter (measurableSet_Ici.preimage (hm_z 2))
  have hE_param_m : MeasurableSet E_param :=
    (measurableSet_Icc.preimage (hm_z 7)).inter
      ((measurableSet_Iic.preimage (hm_z 8)).inter (measurableSet_Ici.preimage (hm_z 9)))
  have hE_jump_m : MeasurableSet E_jump := measurableSet_Ioi.preimage hm_jump_fn
  have hsymm_H_not : ∀ u v (c : DynHyperCoord H R) (hc : ¬ P₁ c),
      (φ.symm (u, v)).1 c = u.1 ⟨c, hc⟩ := fun u v c hc => dite_eq_right hc
  have hsymm_H_yes : ∀ u v (c : DynHyperCoord H R) (hc : P₁ c),
      (φ.symm (u, v)).1 c = v.1 ⟨c, hc⟩ := fun u v c hc => dite_eq_left hc
  have hsymm_D_not : ∀ u v (c : DynCoord H R) (hc : ¬ P₂ c),
      (φ.symm (u, v)).2 c = u.2 ⟨c, hc⟩ := fun u v c hc => dite_eq_right hc
  have hsymm_D_yes : ∀ u v (c : DynCoord H R) (hc : P₂ c),
      (φ.symm (u, v)).2 c = v.2 ⟨c, hc⟩ := fun u v c hc => dite_eq_left hc
  have hbase_indep : ∀ u v₁ v₂, φ.symm (u, v₁) ∈ E_base ↔ φ.symm (u, v₂) ∈ E_base := by
    intro u v₁ v₂
    have hneq_P1 : ∀ {k : Fin 30} {m : ℤ}, k ≠ 7 → k ≠ 8 → k ≠ 9 →
        ¬ P₁ ⟨.linkRegimeParam i j k m, rfl⟩ := by
      intro k m hk7 hk8 hk9 h
      rcases h with h | h | h <;>
        (have := congrArg Subtype.val h
         simp only [c7, c8, c9, HyperCoord.linkRegimeParam.injEq] at this)
      · exact hk7 this.2.2.1
      · exact hk8 this.2.2.1
      · exact hk9 this.2.2.1
    have hsw_not : ¬ P₁ ⟨.swLinkCells i j, rfl⟩ := by
      rintro (h | h | h) <;> exact absurd (congrArg Subtype.val h) (by simp [c7, c8, c9])
    have hgp_not : ∀ idx : Fin 7, ¬ P₁ ⟨.linkModGP i j idx, rfl⟩ := fun idx => by
      rintro (h | h | h) <;> exact absurd (congrArg Subtype.val h) (by simp [c7, c8, c9])
    have hH : ∀ c : HyperCoord H R, (∀ hc : isDynHyper c = true, ¬ P₁ ⟨c, hc⟩) →
        extractHyper (assembleRaw θ_s (φ.symm (u, v₁))).1 c
          = extractHyper (assembleRaw θ_s (φ.symm (u, v₂))).1 c := fun c hc => by
      have h1 : (assembleRaw θ_s (φ.symm (u, v₁))).1 c
          = (assembleRaw θ_s (φ.symm (u, v₂))).1 c := by
        unfold assembleRaw mergePi; dsimp only
        split_ifs with hdyn
        · rw [hsymm_H_not u v₁ ⟨c, hdyn⟩ (hc hdyn), hsymm_H_not u v₂ ⟨c, hdyn⟩ (hc hdyn)]
        · rfl
      unfold extractHyper; rw [h1]
    have hD : ∀ c : DynCoord H R, ¬ P₂ c →
        extractDyn (φ.symm (u, v₁)).2 c = extractDyn (φ.symm (u, v₂)).2 c := fun c hc => by
      unfold extractDyn; rw [hsymm_D_not u v₁ c hc, hsymm_D_not u v₂ c hc]
    have hbl_eq : bl0 (φ.symm (u, v₁)) = bl0 (φ.symm (u, v₂)) := by
      dsimp only [bl0]
      rw [← extractPaths_assembleRaw θ_s (φ.symm (u, v₁)),
        ← extractPaths_assembleRaw θ_s (φ.symm (u, v₂))]
      exact congrArg (fun f : Time → ℝ => backlogM f 0)
        (noArqLinkPausedRawM_eq_of_eq_coords i j
          (hH _ fun _ => hsw_not) rfl rfl
          (fun idx => hH _ fun _ => hgp_not idx) (fun _ => rfl)
          (fun k m hk7 hk8 hk9 => hH _ fun _ => hneq_P1 hk7 hk8 hk9)
          (fun ph m => hD (.linkPauseCells i j ph m) (by simp [P₂, d0])))
    have hsw_c : (φ.symm (u, v₁)).1 ⟨.swLinkCells i j, rfl⟩
        = (φ.symm (u, v₂)).1 ⟨.swLinkCells i j, rfl⟩ := by
      rw [hsymm_H_not u v₁ _ hsw_not, hsymm_H_not u v₂ _ hsw_not]
    have hz0_c : (φ.symm (u, v₁)).1 ⟨.linkRegimeParam i j 0 0, rfl⟩
        = (φ.symm (u, v₂)).1 ⟨.linkRegimeParam i j 0 0, rfl⟩ := by
      have h := hneq_P1 (k := 0) (m := 0) (by decide) (by decide) (by decide)
      rw [hsymm_H_not u v₁ _ h, hsymm_H_not u v₂ _ h]
    have hz2_c : (φ.symm (u, v₁)).1 ⟨.linkRegimeParam i j 2 0, rfl⟩
        = (φ.symm (u, v₂)).1 ⟨.linkRegimeParam i j 2 0, rfl⟩ := by
      have h := hneq_P1 (k := 2) (m := 0) (by decide) (by decide) (by decide)
      rw [hsymm_H_not u v₁ _ h, hsymm_H_not u v₂ _ h]
    simp only [E_base, Set.mem_inter_iff, Set.mem_ofPred_eq, hbl_eq, hsw_c, hz0_c, hz2_c]
  have hpj_indep : ∀ u₁ u₂ v,
      φ.symm (u₁, v) ∈ E_param ∩ E_jump ↔ φ.symm (u₂, v) ∈ E_param ∩ E_jump := fun u₁ u₂ v => by
    have h7 : (φ.symm (u₁, v)).1 c7 = (φ.symm (u₂, v)).1 c7 := by
      rw [hsymm_H_yes u₁ v c7 (Or.inl rfl), hsymm_H_yes u₂ v c7 (Or.inl rfl)]
    have h8 : (φ.symm (u₁, v)).1 c8 = (φ.symm (u₂, v)).1 c8 := by
      rw [hsymm_H_yes u₁ v c8 (Or.inr (Or.inl rfl)), hsymm_H_yes u₂ v c8 (Or.inr (Or.inl rfl))]
    have h9 : (φ.symm (u₁, v)).1 c9 = (φ.symm (u₂, v)).1 c9 := by
      rw [hsymm_H_yes u₁ v c9 (Or.inr (Or.inr rfl)), hsymm_H_yes u₂ v c9 (Or.inr (Or.inr rfl))]
    have hd : (φ.symm (u₁, v)).2 d0 = (φ.symm (u₂, v)).2 d0 := by
      rw [hsymm_D_yes u₁ v d0 rfl, hsymm_D_yes u₂ v d0 rfl]
    simp only [E_param, E_jump, Set.mem_inter_iff, Set.mem_ofPred_eq, h7, h8, h9, hd]
  have hneU : Nonempty (((c : {c : DynHyperCoord H R // ¬ P₁ c}) → c.1.1.Val)
      × ((c : {c : DynCoord H R // ¬ P₂ c}) → c.1.Val)) := by
    by_contra hne
    have h0 : (μH₂.prod μD₂) Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), measure_empty]
    rw [measure_univ] at h0; exact one_ne_zero h0
  have hneV : Nonempty (((c : {c : DynHyperCoord H R // P₁ c}) → c.1.1.Val)
      × ((c : {c : DynCoord H R // P₂ c}) → c.1.Val)) := by
    by_contra hne
    have h0 : (μH₁.prod μD₁) Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), measure_empty]
    rw [measure_univ] at h0; exact one_ne_zero h0
  let u₀ := Classical.choice hneU
  let v₀ := Classical.choice hneV
  let A_u := {u | φ.symm (u, v₀) ∈ E_base}
  let B_v := {v | φ.symm (u₀, v) ∈ E_param ∩ E_jump}
  have hA_m : MeasurableSet A_u :=
    hE_base_m.preimage (φ.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hB_m : MeasurableSet B_v :=
    (hE_param_m.inter hE_jump_m).preimage
      (φ.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hpre_rect : φ ⁻¹' (A_u ×ˢ B_v) = E_base ∩ (E_param ∩ E_jump) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_prod, A_u, B_v, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hq_eq : q = φ.symm (φ q) := (φ.left_inv q).symm
      rw [hq_eq]
      exact ⟨(hbase_indep (φ q).1 v₀ (φ q).2).mp h1, (hpj_indep u₀ (φ q).1 (φ q).2).mp h2⟩
    · rintro ⟨h1, h2⟩
      have hq_eq : φ.symm (φ q) = q := φ.left_inv q
      rw [← hq_eq] at h1 h2
      exact ⟨(hbase_indep (φ q).1 (φ q).2 v₀).mp h1, (hpj_indep (φ q).1 u₀ (φ q).2).mp h2⟩
  have hA_eq : (μH₂.prod μD₂) A_u = condMeasure E_base := by
    have hpreA : φ ⁻¹' (A_u ×ˢ Set.univ) = E_base := by
      ext q
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A_u, Set.mem_ofPred_eq]
      have hq_eq : φ.symm (φ q) = q := φ.left_inv q
      simpa [hq_eq] using hbase_indep (φ q).1 v₀ (φ q).2
    rw [← hpreA, hmp_φ.measure_preimage (hA_m.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one]
  have hB_eq : (μH₁.prod μD₁) B_v = condMeasure (E_param ∩ E_jump) := by
    have hpreB : φ ⁻¹' (Set.univ ×ˢ B_v) = E_param ∩ E_jump := by
      ext q
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, B_v, Set.mem_ofPred_eq]
      have hq_eq : φ.symm (φ q) = q := φ.left_inv q
      simpa [hq_eq] using hpj_indep u₀ (φ q).1 (φ q).2
    rw [← hpreB, hmp_φ.measure_preimage (MeasurableSet.univ.prod hB_m).nullMeasurableSet,
      Measure.prod_prod, measure_univ, one_mul]
  have hfact1 : condMeasure (E_base ∩ (E_param ∩ E_jump))
      = condMeasure E_base * condMeasure (E_param ∩ E_jump) := by
    rw [← hpre_rect, hmp_φ.measure_preimage (hA_m.prod hB_m).nullMeasurableSet,
      Measure.prod_prod, hA_eq, hB_eq]
  have hfact2 : condMeasure (E_param ∩ E_jump)
      = dynHyperMeasure {θ_d : DynHyperSpace H R |
            θ_d c7 ∈ Set.Icc (-1 : ℝ) 1 ∧ θ_d c8 ≤ 1 ∧ 0 ≤ θ_d c9}
        * dynMeasure {ω : DynSpace H R |
            thr < pausedPath (ω d0) 0 - pausedPath (ω d0) (-Λ_lo)} := by
    have hprod : E_param ∩ E_jump
        = {θ_d : DynHyperSpace H R | θ_d c7 ∈ Set.Icc (-1 : ℝ) 1 ∧ θ_d c8 ≤ 1 ∧ 0 ≤ θ_d c9}
          ×ˢ {ω : DynSpace H R | thr < pausedPath (ω d0) 0 - pausedPath (ω d0) (-Λ_lo)} := by
      ext ⟨θ_d, ω⟩; simp [E_param, E_jump]
    rw [hprod]; unfold condMeasure; rw [Measure.prod_prod]
  rw [hfact1, hfact2, mul_assoc]

/-- **Closed-form pointwise lower bound on `condNoArqOutageProb i j θ_s`:**
for any `θ_s` where `linkPausedRaw` and `outageRaw` are `condMeasure`-a.s. tame,
`staticXiPairNet θ_s i j ∈ [wn_lo, wn_hi]`, and `staticLinkSwRate θ_s i j * (h + δ) ≤ 1 / 20`,
we have `ENNReal.ofReal (noArqOutageProbLB wn_lo wn_hi δ h) ≤ condNoArqOutageProb i j θ_s`. -/
theorem condNoArqOutageProb_ge_of_bounds [DecidableEq H] (dep : Deployment H R) (i j : H)
    (θ_s : StaticHyperSpace H R) {wn_lo wn_hi : ℝ} {δ : ℚ} {h : ℝ}
    (hδ : (0 : ℝ) < (δ : ℝ)) (hh : 0 < h)
    (hwn_lo : wn_lo ≤ staticXiPairNet θ_s i j) (hwn_hi : staticXiPairNet θ_s i j ≤ wn_hi)
    (hsw_small : staticLinkSwRate θ_s i j * (h + (δ : ℝ)) ≤ 1 / 20)
    (htame_lp : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j))
    (htame_out : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (outageRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)) :
    ENNReal.ofReal (noArqOutageProbLB wn_lo wn_hi δ h) ≤ condNoArqOutageProb i j θ_s := by
  have hmp_ex : MeasurePreserving (extractCond (H := H) (R := R)) condMeasure condPathMeasure :=
    ⟨measurable_extractCond, map_extractCond_eq⟩
  have htarget_meas : MeasurableSet
      {q : DynHyperPaths H R × DynPaths H R |
        assemblePaths (extractStaticHyper θ_s) q ∈ linkOutageAtM i j 0} :=
    (measurableSet_linkOutageAtM i j 0).preimage
      (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))
  unfold condNoArqOutageProb
  rw [← hmp_ex.measure_preimage htarget_meas.nullMeasurableSet]
  set μ₁_lo := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_lo - 2 / 5)
  set μ₁_hi := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5)
  set μ₂_hi := (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 5)
  set w_lo := sigmoid (3 / 2 - (1 / 3 : ℝ) * wn_hi)
  set a0_hi := -4 + (7 / 5 : ℝ) * wn_hi
  set a1_lo := -9 + 2 * wn_lo
  set load_lo := (1 / 4 : ℝ) * (Real.exp a1_lo / (1 + Real.exp a0_hi + Real.exp a1_lo))
  set Λ_lo := (w_lo * load_lo / (μ₁_hi + μ₂_hi)) * (δ : ℝ)
  have hΛ_nn : 0 ≤ Λ_lo := by
    have := sigmoid_pos (3 / 2 - (1 / 3 : ℝ) * wn_hi); positivity
  have hthr_nn : 0 ≤ ((δ : ℝ) + h) / μ₁_lo := by positivity
  let c7 : DynHyperCoord H R := ⟨.linkRegimeParam i j 7 0, rfl⟩
  let c8 : DynHyperCoord H R := ⟨.linkRegimeParam i j 8 0, rfl⟩
  let c9 : DynHyperCoord H R := ⟨.linkRegimeParam i j 9 0, rfl⟩
  let d0 : DynCoord H R := .outageCells i j 0 0
  let bl0 : DynHyperSpace H R × DynSpace H R → ℝ := fun q =>
    backlogM (noArqLinkPausedRawM (assemblePaths (extractStaticHyper θ_s) (extractCond q)) i j) 0
  let E_base : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | bl0 q < h}
    ∩ {q | pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (staticLinkSwRate θ_s i j * h)
        - pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (-(staticLinkSwRate θ_s i j * (δ : ℝ))) = 0}
    ∩ {q | q.1 ⟨.linkRegimeParam i j 0 0, rfl⟩ ≤ 5 / 2}
    ∩ {q | -(5 / 2 : ℝ) ≤ q.1 ⟨.linkRegimeParam i j 2 0, rfl⟩}
  let E_param : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | q.1 c7 ∈ Set.Icc (-1 : ℝ) 1 ∧ q.1 c8 ≤ 1 ∧ (0 : ℝ) ≤ q.1 c9}
  let E_jump : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | ((δ : ℝ) + h) / μ₁_lo < pausedPath (q.2 d0) 0 - pausedPath (q.2 d0) (-Λ_lo)}
  have hae_sub : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      q ∈ E_base ∩ (E_param ∩ E_jump) →
        extractCond q ∈ {q' | assemblePaths (extractStaticHyper θ_s) q' ∈ linkOutageAtM i j 0} := by
    filter_upwards [htame_lp, htame_out] with q htlp htout hq
    rcases hq with ⟨⟨⟨⟨hbl, hsw⟩, hz0⟩, hz2⟩, ⟨hz7, hz8, hz9⟩, hj⟩
    have hreg := extractRegular (assembleRaw θ_s q).1 q.2
    have hrc := extractRightCont (assembleRaw θ_s q).1 q.2
    have hbl_eq : bl0 q = backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1)
        (extractDyn q.2) i j) 0 := by
      dsimp only [bl0]
      rw [← extractPaths_assembleRaw θ_s q]
      change backlogM (noArqLinkPausedRawM
        (extractHyper (assembleRaw θ_s q).1, extractDyn q.2) i j) 0 = _
      rw [noArqLinkPausedRawM_eq_raw_s hrc i j]
      exact backlogM_eq (linkPausedRaw_monotone_s hreg i j)
        (linkPausedRaw_rightContinuous_s hreg hrc i j)
        (isBacklog_backlog htlp (linkPausedRaw_monotone_s hreg i j) 0)
    simp only [Set.mem_ofPred_eq] at hbl hsw hz0 hz2 hj
    rw [hbl_eq] at hbl
    exact mem_linkOutageAtM_of_witness hδ hwn_lo hwn_hi htlp htout hbl hsw hz0 hz2 hz7 hz8 hz9 hj
  have hle_target : condMeasure (E_base ∩ (E_param ∩ E_jump))
      ≤ condMeasure (extractCond ⁻¹'
          {q' | assemblePaths (extractStaticHyper θ_s) q' ∈ linkOutageAtM i j 0}) :=
    measure_mono_ae hae_sub
  refine le_trans ?_ hle_target
  rw [condMeasure_noArq_factor i j θ_s δ h Λ_lo (((δ : ℝ) + h) / μ₁_lo)]
  unfold noArqOutageProbLB
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul' (mul_le_mul' (condMeasure_noArqBase_ge dep i j θ_s hδ hh hsw_small htame_lp)
    (dynHyperMeasure_noArqParam_ge i j)) (dynMeasure_noArqJump_ge i j hΛ_nn hthr_nn)

/-- **Closed-form static-slice `NoArq` (`UnifiedHandoverOnly`) cost lower bound:**
on ANY positive-mass measurable static slice `E_s : Set (StaticHyperSpace H R)` on which
some remote speaker `r₀` (`dep.host r₀ ≠ dep.sender`) satisfies
`staticXiPairNet θ_s dep.sender (dep.host r₀) ∈ [wn_lo, wn_hi]` and
`staticLinkSwRate θ_s dep.sender (dep.host r₀) * (h + δ) ≤ 1 / 20`, EVERY `UnifiedHandoverOnly`
solution incurs at least
`(R⁻¹ * c.missed * ((1 / 64) * (1 - u) * exp (-κ) * dep.rate) * noArqOutageProbLB wn_lo wn_hi δ h)`
on `sliceMeasure (staticHyperSlice E_s)`! -/
theorem staticSlice_noArq_leastExpectedCost_ge_of_box [DecidableEq H] (dep : Deployment H R)
    {E_s : Set (StaticHyperSpace H R)} (hE_s : MeasurableSet E_s)
    (hpos : 0 < staticHyperMeasure E_s)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice E_s),
      τ.WithinStep (unifiedWorld dep p) lookahead u)
    {r₀ : Fin R} (hrem : dep.host r₀ ≠ dep.sender)
    {wn_lo wn_hi : ℝ} {δ : ℚ} {h : ℝ} (hδ : (0 : ℝ) < (δ : ℝ)) (hh : 0 < h)
    (hwn : ∀ θ_s ∈ E_s,
      wn_lo ≤ staticXiPairNet θ_s dep.sender (dep.host r₀)
        ∧ staticXiPairNet θ_s dep.sender (dep.host r₀) ≤ wn_hi
        ∧ staticLinkSwRate θ_s dep.sender (dep.host r₀) * (h + (δ : ℝ)) ≤ 1 / 20) :
    (R : ℝ≥0∞)⁻¹ * ((c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
        * ENNReal.ofReal (noArqOutageProbLB wn_lo wn_hi δ h))
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice E_s))
          (unifiedWorld dep) lookahead c := by
  have h1 := staticSlice_noArq_leastExpectedCost_ge dep hE_s hpos τ lookahead c hu0 hu1 hho hstep
  refine le_trans ?_ h1
  refine mul_le_mul_right ?_ _
  have hterm : (c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
        * ENNReal.ofReal (noArqOutageProbLB wn_lo wn_hi δ h)
      ≤ (c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
        * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r₀) θ_s
            ∂(staticHyperSliceMeasure E_s) := by
    refine mul_le_mul_right ?_ _
    have hmp_ass : MeasurePreserving (Function.uncurry (assembleRaw (H := H) (R := R)))
        (staticHyperMeasure.prod condMeasure) unifiedMeasure :=
      ⟨measurable_assembleRaw, map_assembleRaw_eq⟩
    have hae_lp := Measure.ae_ae_of_ae_prod
      (hmp_ass.quasiMeasurePreserving.ae (linkPausedRaw_ae_tame (H := H) (R := R)
        dep.sender (dep.host r₀)))
    have hae_out := Measure.ae_ae_of_ae_prod
      (hmp_ass.quasiMeasurePreserving.ae (outageRaw_ae_tame (H := H) (R := R)
        dep.sender (dep.host r₀)))
    unfold staticHyperSliceMeasure
    rw [lintegral_smul_measure, smul_eq_mul]
    calc ENNReal.ofReal (noArqOutageProbLB wn_lo wn_hi δ h)
        = (staticHyperMeasure E_s)⁻¹
            * ∫⁻ _θ_s in E_s, ENNReal.ofReal (noArqOutageProbLB wn_lo wn_hi δ h)
                ∂staticHyperMeasure := by
          rw [setLIntegral_const, mul_comm (ENNReal.ofReal _), ← mul_assoc,
            ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _), one_mul]
      _ ≤ (staticHyperMeasure E_s)⁻¹
            * ∫⁻ θ_s in E_s, condNoArqOutageProb dep.sender (dep.host r₀) θ_s
                ∂staticHyperMeasure := by
          refine mul_le_mul_right (setLIntegral_mono_ae' hE_s ?_) _
          filter_upwards [hae_lp, hae_out] with θ_s hlp hout hθ
          obtain ⟨hl, hu, hs⟩ := hwn θ_s hθ
          exact condNoArqOutageProb_ge_of_bounds dep dep.sender (dep.host r₀) θ_s
            hδ hh hl hu hs hlp hout
  refine hterm.trans ?_
  have hsingle := Finset.single_le_sum
    (f := fun r : Fin R =>
      if dep.host r ≠ dep.sender then
        (c.missed : ℝ≥0∞)
          * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
          * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s
              ∂(staticHyperSliceMeasure E_s)
      else 0)
    (fun _ _ => zero_le) (Finset.mem_univ r₀)
  simpa [ite_eq_left hrem] using hsingle

end NoArqOutageFloor

end Unisono.Solutions.Adaptive.Unified
