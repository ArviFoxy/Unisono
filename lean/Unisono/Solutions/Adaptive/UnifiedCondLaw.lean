/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Conditional Per-Hyperparameter Cost Law on `UnifiedWorld`

Proves the `hyperMeasure`-almost-sure long-run second-moment law `ae_longRun_targetSq_le` for the
regime-switched target latency process `targetLatencyAt`, and upgrades it into the unconditional
per-hyperparameter conditional cost ceiling `unifiedSolution_cond_avgExpectedCost_le_ae` and
`unifiedSolution_unifiedConditionalOptimalWithin` for `unifiedSolution` on `UnifiedWorld`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal MeasureTheory
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-- Helper: `longRun` is subadditive under pointwise addition of non-negative accrued costs. -/
theorem longRun_add_le (f g : Time → ℝ≥0∞) :
    longRun (fun T => f T + g T) ≤ longRun f + longRun g := by
  unfold longRun
  rcases eq_or_ne (limsup (fun T => f T / ENNReal.ofReal T) atTop) ⊤ with hf | hf
  · rw [hf, top_add]; exact le_top
  rcases eq_or_ne (limsup (fun T => g T / ENNReal.ofReal T) atTop) ⊤ with hg | hg
  · rw [hg, add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') (by norm_num)
  have h1 : ∀ᶠ T in atTop, f T / ENNReal.ofReal T <
      limsup (fun T => f T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hf hε2.ne')
  have h2 : ∀ᶠ T in atTop, g T / ENNReal.ofReal T <
      limsup (fun T => g T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hg hε2.ne')
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h1, h2] with T h1T h2T
  rw [ENNReal.add_div]
  calc f T / ENNReal.ofReal T + g T / ENNReal.ofReal T
      ≤ (limsup (fun T => f T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) / 2)
        + (limsup (fun T => g T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) / 2) :=
          add_le_add h1T.le h2T.le
    _ = limsup (fun T => f T / ENNReal.ofReal T) atTop
        + limsup (fun T => g T / ENNReal.ofReal T) atTop
        + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = limsup (fun T => f T / ENNReal.ofReal T) atTop
        + limsup (fun T => g T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) := by
          rw [ENNReal.add_halves]

/-- Helper: `longRun` scales monotonically by any finite constant `a ≠ ⊤`. -/
theorem longRun_const_mul_le {a : ℝ≥0∞} (ha : a ≠ ⊤) (f : Time → ℝ≥0∞) :
    longRun (fun T => a * f T) ≤ a * longRun f := by
  by_cases ha0 : a = 0
  · subst ha0; simp [longRun]
  · unfold longRun
    have hdiv : (fun T : Time => (a * f T) / ENNReal.ofReal T)
        = (fun _ : Time => a) * (fun T : Time => f T / ENNReal.ofReal T) :=
      funext fun T => by simp only [Pi.mul_apply, div_eq_mul_inv, mul_assoc]
    rw [hdiv]
    have h := ENNReal.limsup_mul_le' (u := fun _ : Time => a)
      (v := fun T : Time => f T / ENNReal.ofReal T) (f := atTop)
      (Or.inl (by simp [ha0])) (Or.inl (by simp [ha]))
    simpa only [limsup_const] using h

/-- Helper: `longRun` of a monotone function bounded by `B * N + C` on `N + 1` is `≤ B`. -/
theorem longRun_le_of_nat_bound {f : Time → ℝ≥0∞} (hf : Monotone f) {B C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ N : ℕ, f ((N : ℝ) + 1) ≤ B * (N : ℝ≥0∞) + C) :
    longRun f ≤ B := by
  unfold longRun
  by_cases hB : B = ⊤
  · rw [hB]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  set M : ℝ := max 1 (C.toReal / (ε : ℝ))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop M] with T hT
  have hT_ge1 : (1 : ℝ) ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  set N : ℕ := ⌊T⌋₊
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT_pos.le
  have hT_lt : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hN_le_T : (N : ℝ≥0∞) ≤ ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hNT
  have hT_ne0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT_pos).ne'
  have hC_div : C / ENNReal.ofReal T ≤ (ε : ℝ≥0∞) := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl hT_ne0) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCT : C.toReal / (ε : ℝ) ≤ T := (le_max_right _ _).trans hT
    exact (div_le_iff₀' hε_pos).mp hCT
  calc f T / ENNReal.ofReal T
      ≤ f ((N : ℝ) + 1) / ENNReal.ofReal T := ENNReal.div_le_div_right (hf hT_lt.le) _
    _ ≤ (B * (N : ℝ≥0∞) + C) / ENNReal.ofReal T := ENNReal.div_le_div_right (hb N) _
    _ = B * ((N : ℝ≥0∞) / ENNReal.ofReal T) + C / ENNReal.ofReal T := by
          rw [ENNReal.add_div, mul_div_assoc]
    _ ≤ B * 1 + (ε : ℝ≥0∞) := by
          gcongr
          exact ENNReal.div_le_of_le_mul (by simpa using hN_le_T)
    _ = B + (ε : ℝ≥0∞) := by rw [mul_one]

/-- Conditional-on-`θ` finite cost ceiling on `UnifiedWorld` (valid for `hyperMeasure`-a.e. `θ`),
incorporating the exact long-run target-square moment factor `16 * unifiedTargetSqMoment * (1 +
targetSwRate θ * exp κ / dep.rate)`. -/
def unifiedCondCeiling [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (θ : HyperSpace H R) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  let tgtLim := 16 * unifiedTargetSqMoment
    * (1 + PathSample.targetSwRate (extractHyper θ) * (Real.exp maxClockLogRate / dep.rate))
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞)
        * (ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal tgtLim)
    + (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u * rOut)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) + 3 + u) * rOut)
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal rOut

theorem unifiedCondCeiling_lt_top [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (θ : HyperSpace H R) :
    unifiedCondCeiling dep lookahead c u adaptTime ermWindow θ < ⊤ := by
  unfold unifiedCondCeiling
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

section CondTargetSqLaw

private theorem summable_of_tsum_ofReal_lt_top {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hfin : (∑' k : ℕ, ENNReal.ofReal (a k)) < ⊤) : Summable a := by
  refine summable_of_sum_le (c := (∑' k : ℕ, ENNReal.ofReal (a k)).toReal) (fun k => ha k) ?_
  intro s
  have hle : ENNReal.ofReal (∑ k ∈ s, a k) ≤ ∑' k : ℕ, ENNReal.ofReal (a k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => ha k]
    exact sum_le_tsum s
  have htr := ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin.ne |>.mpr hle
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => ha k)] at htr

private theorem measurable_tsum_ennreal {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) : Measurable fun x => ∑' k : ℕ, f k x := by
  have heq : (fun x => ∑' k : ℕ, f k x) = fun x => ⨆ s : Finset ℕ, ∑ k ∈ s, f k x :=
    funext fun _ => tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ => hf k

private theorem integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [DecidableEq ι] (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [DecidableEq ι] (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha,
        integral_add (hf a (Finset.mem_insert_self _ _))
          (integrable_finset_sum_local s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem dirac_conv_dirac (a b : ℝ) :
    Measure.dirac a ∗ Measure.dirac b = Measure.dirac (a + b) := by
  ext s hs
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (measurable_add hs), lintegral_dirac]
  simp only [Measure.dirac_apply' _ hs, Set.indicator]
  have hpre : Prod.mk a ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s) = (fun y => a + y) ⁻¹' s := rfl
  have hm : Measurable fun y : ℝ => a + y := (continuous_const.add continuous_id).measurable
  rw [hpre, Measure.dirac_apply' _ (hs.preimage hm)]
  by_cases h : a + b ∈ s <;> simp [Set.indicator, h]

private theorem sumLaw_dirac_one :
    ∀ n : ℕ, sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  intro n
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
      unfold sumLaw
      rw [ih, dirac_conv_dirac, Nat.cast_add, Nat.cast_one]

private theorem pauseLaw_dirac_one_Iio_one (r : ℝ≥0) :
    pauseLaw r (Measure.dirac (1 : ℝ)) (Set.Iio 1) = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Iio]
  have hterm : ∀ n : ℕ, (poissonMeasure r {n} • sumLaw (Measure.dirac (1 : ℝ)) n) (Set.Iio 1)
      = if n = 0 then ENNReal.ofReal (Real.exp (-(r : ℝ))) else 0 := fun n => by
    rw [smul_apply, smul_eq_mul, sumLaw_dirac_one, Measure.dirac_apply' _ measurableSet_Iio]
    cases n with
    | zero =>
        simp only [Nat.cast_zero, Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Iio 1 by norm_num),
          Pi.one_apply, mul_one, ↓reduceIte]
        rw [poissonMeasure_singleton]
        simp
    | succ m =>
        have hnot : ¬ ((m + 1 : ℕ) : ℝ) ∈ Set.Iio (1 : ℝ) := by
          simp only [Set.mem_Iio, not_lt]; exact_mod_cast Nat.succ_pos m
        simp only [Set.indicator_of_notMem hnot, mul_zero, Nat.succ_ne_zero, ↓reduceIte]
  simp_rw [hterm]
  rw [tsum_ite_eq]

private theorem lintegral_pauseLaw_dirac_one (r : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂pauseLaw r (Measure.dirac (1 : ℝ))
      = ∑' n : ℕ, poissonMeasure r {n} * f n := by
  unfold pauseLaw
  rw [lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure, smul_eq_mul, sumLaw_dirac_one, lintegral_dirac' _ hf]

private theorem poisson_first_moment (r : ℝ≥0) :
    ∑' n : ℕ, poissonMeasure r {n} * (n : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := by
  have h := Unisono.Spec.GenerativeWorld.lintegral_natCast_poisson r
  rw [lintegral_countable'] at h
  have hcomm : (∑' n : ℕ, poissonMeasure r {n} * (n : ℝ≥0∞))
      = ∑' n : ℕ, (n : ℝ≥0∞) * poissonMeasure r {n} := tsum_congr fun _ => mul_comm _ _
  rw [hcomm, h, ENNReal.ofReal_coe_nnreal]

private theorem poisson_second_moment (r : ℝ≥0) :
    ∑' n : ℕ, poissonMeasure r {n} * ((n : ℝ≥0∞) ^ 2)
      = ENNReal.ofReal ((r : ℝ) ^ 2 + (r : ℝ)) := by
  have h1 : ∀ n : ℕ, poissonMeasure r {n} * ((n : ℝ≥0∞) ^ 2)
      = ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2) :=
    fun n => by
      rw [poissonMeasure_singleton, ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show ((n : ℝ≥0∞) ^ 2) = ENNReal.ofReal ((n : ℝ) ^ 2) by
        rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]]
  simp_rw [h1]
  have hsum_real : HasSum
      (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2)
      ((r : ℝ) ^ 2 + (r : ℝ)) := by
    have hs1 := Unisono.Spec.GenerativeWorld.hasSum_natCast_poisson r
    have hexp : HasSum (fun n : ℕ => (r : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp (r : ℝ)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
    have hshift2 : HasSum
        (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ)
          * (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
        ((r : ℝ) ^ 2) := by
      have hmul := hexp.mul_left (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2)
      have hrhs : Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 * Real.exp (r : ℝ) = (r : ℝ) ^ 2 := by
        calc Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 * Real.exp (r : ℝ)
            = (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) * (r : ℝ) ^ 2 := by ring
          _ = 1 * (r : ℝ) ^ 2 := by rw [← Real.exp_add]; simp
          _ = (r : ℝ) ^ 2 := one_mul _
      rw [hrhs] at hmul
      refine hmul.congr_fun fun n => ?_
      have hfac : (((n + 2).factorial : ℕ) : ℝ)
          = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hne1 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [hfac, pow_add]
      field_simp [hne1, hne2, hne3]
    have hfall : HasSum
        (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
          * ((n : ℝ) * ((n : ℝ) - 1)))
        ((r : ℝ) ^ 2) := by
      have h0 : ∑ i ∈ Finset.range 2,
          Real.exp (-(r : ℝ)) * (r : ℝ) ^ i / (i.factorial : ℝ) * ((i : ℝ) * ((i : ℝ) - 1))
          = 0 := by simp [Finset.sum_range_succ]
      rw [← add_zero ((r : ℝ) ^ 2), ← h0, ← hasSum_nat_add_iff 2]
      refine hshift2.congr_fun fun n => ?_
      push_cast; ring
    exact (hfall.add hs1).congr_fun fun n => by ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real.summable,
    hsum_real.tsum_eq]

private theorem pausedPath_dirac_one_sub_Iio_one {s t : ℝ} (hst : s ≤ t) :
    cellsLaw 1 (Measure.dirac (1 : ℝ)) {c : Cells | pausedPath c t - pausedPath c s < 1}
      = ENNReal.ofReal (Real.exp (-(t - s))) := by
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp) hst
  have hmap : Measure.map (fun c : Cells => pausedPath c t - pausedPath c s)
      (cellsLaw 1 (Measure.dirac (1 : ℝ)))
      = pauseLaw (Real.toNNReal (1 * (t - s))) (Measure.dirac (1 : ℝ)) := hlaw.map_eq
  have hm : Measurable (fun c : Cells => pausedPath c t - pausedPath c s) :=
    (measurable_pausedPath t).sub (measurable_pausedPath s)
  have h1 : cellsLaw 1 (Measure.dirac (1 : ℝ)) {c : Cells | pausedPath c t - pausedPath c s < 1}
      = pauseLaw (Real.toNNReal (1 * (t - s))) (Measure.dirac (1 : ℝ)) (Set.Iio 1) := by
    rw [← hmap, Measure.map_apply hm measurableSet_Iio]; rfl
  rw [h1, pauseLaw_dirac_one_Iio_one]
  congr 1; congr 1
  simp [Real.coe_toNNReal _ (sub_nonneg.mpr hst)]

private theorem pausedPath_dirac_one_sub_sq_lintegral {s t : ℝ} (hst : s ≤ t) :
    ∫⁻ c : Cells, ENNReal.ofReal ((pausedPath c t - pausedPath c s) ^ 2)
        ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      = ENNReal.ofReal ((t - s) ^ 2 + (t - s)) := by
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp) hst
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) :=
    (continuous_pow 2).measurable.ennreal_ofReal
  have hmap := lintegral_map (μ := cellsLaw 1 (Measure.dirac (1 : ℝ)))
    (g := fun c : Cells => pausedPath c t - pausedPath c s) hf
    ((measurable_pausedPath t).sub (measurable_pausedPath s))
  rw [hlaw.map_eq] at hmap
  rw [← hmap, lintegral_pauseLaw_dirac_one _ hf]
  simp_rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [poisson_second_moment]
  simp [Real.coe_toNNReal _ (sub_nonneg.mpr hst)]

private theorem pausedPath_dirac_one_sub_lintegral {s t : ℝ} (hst : s ≤ t) :
    ∫⁻ c : Cells, ENNReal.ofReal (pausedPath c t - pausedPath c s)
        ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      = ENNReal.ofReal (t - s) := by
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp) hst
  have hmap := lintegral_map (μ := cellsLaw 1 (Measure.dirac (1 : ℝ)))
    (g := fun c : Cells => pausedPath c t - pausedPath c s)
    ENNReal.measurable_ofReal ((measurable_pausedPath t).sub (measurable_pausedPath s))
  rw [hlaw.map_eq] at hmap
  rw [← hmap, lintegral_pauseLaw_dirac_one _ ENNReal.measurable_ofReal]
  simp_rw [ENNReal.ofReal_natCast]
  rw [poisson_first_moment]
  simp [Real.coe_toNNReal _ (sub_nonneg.mpr hst)]

private theorem pausedPath_dirac_one_var_le {s t : ℝ} (hst : s ≤ t) :
    ∫⁻ c : Cells, ENNReal.ofReal (((pausedPath c t - pausedPath c s) - (t - s)) ^ 2)
        ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      = ENNReal.ofReal (t - s) := by
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp) hst
  set r : ℝ≥0 := Real.toNNReal (((1 : ℝ≥0) : ℝ) * (t - s))
  have hr : (r : ℝ) = t - s := by simp [r, Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal ((x - (t - s)) ^ 2)) :=
    ((continuous_id.sub continuous_const).pow 2).measurable.ennreal_ofReal
  have hmap := lintegral_map (μ := cellsLaw 1 (Measure.dirac (1 : ℝ)))
    (g := fun c : Cells => pausedPath c t - pausedPath c s) hf
    ((measurable_pausedPath t).sub (measurable_pausedPath s))
  rw [hlaw.map_eq] at hmap
  rw [← hmap, lintegral_pauseLaw_dirac_one _ hf]
  have h1 : ∀ n : ℕ, poissonMeasure r {n} * ENNReal.ofReal (((n : ℝ) - (t - s)) ^ 2)
      = ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
          * (((n : ℝ) - (r : ℝ)) ^ 2)) := fun n => by
    rw [poissonMeasure_singleton, hr, ENNReal.ofReal_mul (by positivity)]
  simp_rw [h1]
  have hs0 : HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) 1 := by
    have hexp : HasSum (fun n : ℕ => (r : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp (r : ℝ)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
    have hmul := hexp.mul_left (Real.exp (-(r : ℝ)))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    exact hmul.congr_fun fun n => by ring
  have hs1 := Unisono.Spec.GenerativeWorld.hasSum_natCast_poisson r
  have hs2 : HasSum
      (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2)
      ((r : ℝ) ^ 2 + (r : ℝ)) := by
    have h2 := poisson_second_moment r
    have hrew : ∀ n : ℕ, poissonMeasure r {n} * ((n : ℝ≥0∞) ^ 2)
        = ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
            * (n : ℝ) ^ 2) := fun n => by
      rw [poissonMeasure_singleton, ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hrew] at h2
    have hsumm : Summable fun n : ℕ =>
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2 :=
      summable_of_tsum_ofReal_lt_top (fun n => by positivity) (h2.trans_lt ENNReal.ofReal_lt_top)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm] at h2
    have heq := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n => by positivity)
      (by positivity)).mp h2
    rw [← heq]
    exact hsumm.hasSum
  have hcomb : HasSum
      (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
        * (((n : ℝ) - (r : ℝ)) ^ 2))
      (r : ℝ) := by
    have h := (hs2.sub (hs1.mul_left (2 * (r : ℝ)))).add (hs0.mul_left ((r : ℝ) ^ 2))
    have hrhs : (r : ℝ) ^ 2 + (r : ℝ) - 2 * (r : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 * 1 = (r : ℝ) := by
      ring
    rw [hrhs] at h
    exact h.congr_fun fun n => by ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hcomb.summable, hcomb.tsum_eq, hr]

/-- Target-square upper envelope in regime `m : ℕ` on `TargetBaseSpace H R`. -/
private def targetSqAtRegime (tb : TargetBaseSpace H R) (m : ℕ) : ℝ :=
  Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
    + (7 / 10) * tb ⟨.targetRegimeParam 0 (m : ℤ), trivial⟩)

private theorem targetSqAtRegime_pos (tb : TargetBaseSpace H R) (m : ℕ) :
    0 < targetSqAtRegime tb m := Real.exp_pos _

private theorem measurable_targetSqAtRegime (m : ℕ) :
    Measurable fun tb : TargetBaseSpace H R => targetSqAtRegime tb m :=
  (Real.continuous_exp.comp (continuous_const.add
    (continuous_const.mul continuous_id))).measurable.comp
    (measurable_pi_apply (⟨.targetRegimeParam 0 (m : ℤ), trivial⟩ :
      {c : HyperCoord H R // isTargetBaseCoord c}))

/-- Exact second moment of `targetSqAtRegime`. -/
private def targetSqSecondMoment : ℝ :=
  Real.exp (4 * (Real.log (1 / 20) + 1 / 2) + 2 * (7 / 10) ^ 2)

private theorem targetSqSecondMoment_pos : 0 < targetSqSecondMoment := Real.exp_pos _

private theorem lintegral_targetSqAtRegime (m : ℕ) :
    ∫⁻ tb : TargetBaseSpace H R, ENNReal.ofReal (targetSqAtRegime tb m) ∂targetBaseMeasure
      = ENNReal.ofReal unifiedTargetSqMoment := by
  set c0 : {c : HyperCoord H R // isTargetBaseCoord c} := ⟨.targetRegimeParam 0 (m : ℤ), trivial⟩
  have hlaw : Measure.map (fun tb : TargetBaseSpace H R => tb c0) targetBaseMeasure
      = gaussianReal 0 1 :=
    (measurePreserving_eval_infinitePi
      (fun c : {c : HyperCoord H R // isTargetBaseCoord c} => hyperCoordLaw c.1) c0).map_eq
  have hmom := logNorm_lintegral_pow_eq (Real.log (1 / 20) + 1 / 2) (7 / 20) 2
  have hmap := lintegral_map (μ := targetBaseMeasure)
    (g := fun tb : TargetBaseSpace H R => tb c0)
    (f := fun g : ℝ => ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2) + (7 / 10) * g)))
    ((Real.continuous_exp.comp (continuous_const.add
      (continuous_const.mul continuous_id))).measurable.ennreal_ofReal)
    (measurable_pi_apply c0)
  rw [hlaw] at hmap
  change ∫⁻ tb, ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
    + (7 / 10) * tb c0)) ∂targetBaseMeasure = _
  rw [← hmap]
  have hrew : (fun g : ℝ => ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
      + (7 / 10) * g)))
      = fun g : ℝ => ENNReal.ofReal (Real.exp ((Real.log (1 / 20) + 1 / 2)
        + (7 / 20) * g) ^ 2) := funext fun g => by
    congr 1; rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [hrew, hmom]
  unfold unifiedTargetSqMoment; congr 2; ring

private theorem integral_targetSqAtRegime (m : ℕ) :
    ∫ tb : TargetBaseSpace H R, targetSqAtRegime tb m ∂targetBaseMeasure
      = unifiedTargetSqMoment := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun tb => (targetSqAtRegime_pos tb m).le)
    (measurable_targetSqAtRegime m).aestronglyMeasurable,
    lintegral_targetSqAtRegime, ENNReal.toReal_ofReal unifiedTargetSqMoment_pos.le]

private theorem lintegral_sq_targetSqAtRegime (m : ℕ) :
    ∫⁻ tb : TargetBaseSpace H R, ENNReal.ofReal ((targetSqAtRegime tb m) ^ 2) ∂targetBaseMeasure
      = ENNReal.ofReal targetSqSecondMoment := by
  set c0 : {c : HyperCoord H R // isTargetBaseCoord c} := ⟨.targetRegimeParam 0 (m : ℤ), trivial⟩
  have hlaw : Measure.map (fun tb : TargetBaseSpace H R => tb c0) targetBaseMeasure
      = gaussianReal 0 1 :=
    (measurePreserving_eval_infinitePi
      (fun c : {c : HyperCoord H R // isTargetBaseCoord c} => hyperCoordLaw c.1) c0).map_eq
  have hmap := lintegral_map (μ := targetBaseMeasure)
    (g := fun tb : TargetBaseSpace H R => tb c0)
    (f := fun g : ℝ => ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
      + (7 / 10) * g) ^ 2))
    (((Real.continuous_exp.comp (continuous_const.add
      (continuous_const.mul continuous_id))).pow 2).measurable.ennreal_ofReal)
    (measurable_pi_apply c0)
  rw [hlaw] at hmap
  change ∫⁻ tb, ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
    + (7 / 10) * tb c0) ^ 2) ∂targetBaseMeasure = _
  rw [← hmap]
  have hmom := logNorm_lintegral_pow_eq (Real.log (1 / 20) + 1 / 2) (7 / 20) 4
  have hrew : (fun g : ℝ => ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
      + (7 / 10) * g) ^ 2))
      = fun g : ℝ => ENNReal.ofReal (Real.exp ((Real.log (1 / 20) + 1 / 2)
        + (7 / 20) * g) ^ 4) := funext fun g => by
    congr 1; rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; ring
  rw [hrew, hmom]
  unfold targetSqSecondMoment; congr 2; ring

private theorem lintegral_weighted_targetSq_var_le (M : ℕ) (w : ℕ → ℝ) :
    ∫⁻ tb : TargetBaseSpace H R,
        ENNReal.ofReal ((∑ m ∈ Finset.range M,
          w m * (targetSqAtRegime tb m - unifiedTargetSqMoment)) ^ 2)
        ∂targetBaseMeasure
      ≤ ENNReal.ofReal (targetSqSecondMoment * ∑ m ∈ Finset.range M, (w m) ^ 2) := by
  let Z : ℕ → TargetBaseSpace H R → ℝ := fun m tb =>
    targetSqAtRegime tb m - unifiedTargetSqMoment
  have hZm : ∀ m, Measurable (Z m) := fun m => (measurable_targetSqAtRegime m).sub measurable_const
  have hX_int : ∀ m, Integrable (fun tb : TargetBaseSpace H R => targetSqAtRegime tb m)
      targetBaseMeasure := fun m => by
    refine ⟨(measurable_targetSqAtRegime m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun tb => (targetSqAtRegime_pos tb m).le),
      lintegral_targetSqAtRegime]
    exact ENNReal.ofReal_lt_top
  have hX_sq_int : ∀ m, Integrable (fun tb : TargetBaseSpace H R => (targetSqAtRegime tb m) ^ 2)
      targetBaseMeasure := fun m => by
      refine ⟨((measurable_targetSqAtRegime m).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
        lintegral_sq_targetSqAtRegime]
      exact ENNReal.ofReal_lt_top
  have hZ_sq_int : ∀ m, Integrable (fun tb => (Z m tb) ^ 2) targetBaseMeasure := fun m => by
    have hexp : (fun tb => (Z m tb) ^ 2)
        = fun tb => (targetSqAtRegime tb m) ^ 2
            - 2 * unifiedTargetSqMoment * targetSqAtRegime tb m
            + unifiedTargetSqMoment ^ 2 := funext fun tb => by dsimp only [Z]; ring
    rw [hexp]
    exact ((hX_sq_int m).sub ((hX_int m).const_mul _)).add (integrable_const _)
  have hZ_mean0 : ∀ m, ∫ tb, Z m tb ∂targetBaseMeasure = 0 := fun m => by
    dsimp only [Z]
    rw [integral_sub (hX_int m) (integrable_const _), integral_targetSqAtRegime, integral_const,
      probReal_univ, one_smul, sub_self]
  have hZ_indep : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → IndepFun (Z m₁) (Z m₂) targetBaseMeasure := by
    intro m₁ m₂ hne
    have hi : iIndepFun (fun (c : {c : HyperCoord H R // isTargetBaseCoord c})
        (tb : TargetBaseSpace H R) => tb c) targetBaseMeasure :=
      iIndepFun_infinitePi (P := fun c : {c : HyperCoord H R // isTargetBaseCoord c} =>
        hyperCoordLaw c.1) (X := fun _ x => x) (fun _ => measurable_id)
    have hne_c : (⟨.targetRegimeParam 0 (m₁ : ℤ), trivial⟩ :
          {c : HyperCoord H R // isTargetBaseCoord c})
        ≠ ⟨.targetRegimeParam 0 (m₂ : ℤ), trivial⟩ := fun h => by
      have h2 := congrArg Subtype.val h
      cases h2; exact hne rfl
    have hind := hi.indepFun hne_c
    have hf : Measurable fun g : ℝ =>
        Real.exp (2 * (Real.log (1 / 20) + 1 / 2) + (7 / 10) * g) - unifiedTargetSqMoment :=
      ((Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul continuous_id))).sub continuous_const).measurable
    exact hind.comp hf hf
  have hZ_prod_int : ∀ m₁ m₂ : ℕ, Integrable (fun tb => Z m₁ tb * Z m₂ tb) targetBaseMeasure := by
    intro m₁ m₂
    have hdom : Integrable (fun tb => (Z m₁ tb) ^ 2 + (Z m₂ tb) ^ 2) targetBaseMeasure :=
      (hZ_sq_int m₁).add (hZ_sq_int m₂)
    refine hdom.mono (((hZm m₁).mul (hZm m₂)).aestronglyMeasurable)
      (Eventually.of_forall fun tb => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ (Z m₁ tb) ^ 2 + (Z m₂ tb) ^ 2 by positivity), abs_mul]
    nlinarith [sq_nonneg (|Z m₁ tb| - |Z m₂ tb|), sq_abs (Z m₁ tb), sq_abs (Z m₂ tb)]
  have hZ_var : ∀ m, ∫ tb, (Z m tb) ^ 2 ∂targetBaseMeasure ≤ targetSqSecondMoment := fun m => by
    have hsub_int : Integrable
        (fun tb : TargetBaseSpace H R =>
          (targetSqAtRegime tb m) ^ 2 - 2 * unifiedTargetSqMoment * targetSqAtRegime tb m)
        targetBaseMeasure := (hX_sq_int m).sub ((hX_int m).const_mul _)
    have hexp : (fun tb => (Z m tb) ^ 2)
        = fun tb => (targetSqAtRegime tb m) ^ 2
            - 2 * unifiedTargetSqMoment * targetSqAtRegime tb m
            + unifiedTargetSqMoment ^ 2 := funext fun tb => by dsimp only [Z]; ring
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub (hX_sq_int m) ((hX_int m).const_mul _), integral_const_mul,
      integral_targetSqAtRegime, integral_const, probReal_univ, one_smul]
    have hsq_eq : ∫ tb : TargetBaseSpace H R, (targetSqAtRegime tb m) ^ 2 ∂targetBaseMeasure
        = targetSqSecondMoment := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        (hX_sq_int m).aestronglyMeasurable, lintegral_sq_targetSqAtRegime,
        ENNReal.toReal_ofReal targetSqSecondMoment_pos.le]
    rw [hsq_eq]
    nlinarith [sq_nonneg unifiedTargetSqMoment]
  have hrew : (fun tb => (∑ m ∈ Finset.range M, w m * Z m tb) ^ 2)
      = fun tb => ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
          (w m₁ * w m₂) * (Z m₁ tb * Z m₂ tb) := funext fun tb => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => by ring
  have hsum_int : Integrable (fun tb => (∑ m ∈ Finset.range M, w m * Z m tb) ^ 2)
      targetBaseMeasure := by
    rw [hrew]
    exact integrable_finset_sum_local _ fun m₁ _ => integrable_finset_sum_local _ fun m₂ _ =>
      (hZ_prod_int m₁ m₂).const_mul _
  have hreal_le : ∫ tb, (∑ m ∈ Finset.range M, w m * Z m tb) ^ 2 ∂targetBaseMeasure
      ≤ targetSqSecondMoment * ∑ m ∈ Finset.range M, (w m) ^ 2 := by
    rw [hrew, integral_finset_sum_local _ fun m₁ _ => integrable_finset_sum_local _ fun m₂ _ =>
        (hZ_prod_int m₁ m₂).const_mul _]
    have hinner : ∀ m₁ ∈ Finset.range M,
        ∫ tb, (∑ m₂ ∈ Finset.range M, (w m₁ * w m₂) * (Z m₁ tb * Z m₂ tb)) ∂targetBaseMeasure
        = (w m₁) ^ 2 * ∫ tb, (Z m₁ tb) ^ 2 ∂targetBaseMeasure := fun m₁ hm₁ => by
      rw [integral_finset_sum_local _ fun m₂ _ => (hZ_prod_int m₁ m₂).const_mul _]
      rw [Finset.sum_eq_single m₁]
      · rw [integral_const_mul]
        have hsq : w m₁ * w m₁ = (w m₁) ^ 2 := by ring
        rw [hsq]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun tb => by ring)
      · intro m₂ _ hne
        have hm := (hZ_indep hne.symm).integral_mul_eq_mul_integral (hZm m₁).aestronglyMeasurable
          (hZm m₂).aestronglyMeasurable
        simp only [Pi.mul_apply] at hm
        rw [integral_const_mul, hm, hZ_mean0 m₁, zero_mul, mul_zero]
      · intro hnot; exact absurd hm₁ hnot
    rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
    refine Finset.sum_le_sum fun m₁ _ => ?_
    rw [mul_comm targetSqSecondMoment]
    exact mul_le_mul_of_nonneg_left (hZ_var m₁) (sq_nonneg _)
  have hof := (ofReal_integral_eq_lintegral_ofReal hsum_int
    (Eventually.of_forall fun _ => sq_nonneg _)).symm
  rw [hof]
  exact ENNReal.ofReal_le_ofReal hreal_le

private def cellRegimeFloor (c : Cells) (j : ℕ) : ℕ :=
  ⌊pausedPath c (j : ℝ)⌋₊

private def cellTargetSum (tb : TargetBaseSpace H R) (c : Cells) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)), targetSqAtRegime tb m

private def cellCount (c : Cells) (k m : ℕ) : ℕ :=
  ((Finset.range (2 ^ k)).filter fun j =>
    cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1)).card

private theorem det_accruedFrames_targetSq_le [DecidableEq H] (dep : Deployment H R)
    (θ : HyperSpace H R) (ω : DynSpace H R) (N : ℕ) :
    let lam := PathSample.targetSwRate (extractHyper θ)
    let c := θ .swTargetCells
    let Δ := Real.exp maxClockLogRate / dep.rate
    (Sample.buildWorld θ ω dep).accruedFrames
        (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) ((N : ℝ) / lam)
      ≤ ENNReal.ofReal ((1 / lam + Δ)
          * ∑ j ∈ Finset.range N, cellTargetSum (fun x => θ x.1) c j) := by
  intro lam c Δ
  set w := Sample.buildWorld θ ω dep
  have hlam_pos : 0 < lam := PathSample.logNorm_pos _ _ _
  have hΔ_pos : 0 < Δ := div_pos (Real.exp_pos _) dep.rate_pos
  have hcell_lt : ∀ n : ℕ, w.source.capture n < (N : ℝ) / lam →
      ⌊lam * w.source.capture n⌋₊ < N := fun n hn => by
    have hmul : lam * w.source.capture n < (N : ℝ) := (lt_div_iff₀' hlam_pos).mp hn
    exact (Nat.floor_lt (mul_nonneg hlam_pos.le
      (unifiedWorld_capture_zero dep (θ, ω) ▸
        w.source.capture_strictMono.monotone (Nat.zero_le n)))).mpr hmul
  have hreg_mem : ∀ n : ℕ, w.source.capture n < (N : ℝ) / lam →
      (PathSample.targetRegime (extractHyper θ) (w.source.capture n)).toNat
        ∈ Finset.Icc (cellRegimeFloor c ⌊lam * w.source.capture n⌋₊)
            (cellRegimeFloor c (⌊lam * w.source.capture n⌋₊ + 1)) := fun n _ => by
    set t := w.source.capture n
    have ht0 : 0 ≤ t :=
      unifiedWorld_capture_zero dep (θ, ω) ▸ w.source.capture_strictMono.monotone (Nat.zero_le n)
    have hlt0 : 0 ≤ lam * t := mul_nonneg hlam_pos.le ht0
    set j := ⌊lam * t⌋₊
    have hj1 : (j : ℝ) ≤ lam * t := Nat.floor_le hlt0
    have hj2 : lam * t ≤ ((j + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one (lam * t)).le
    have hp0 : 0 ≤ pausedPath c (lam * t) := pausedPath_zero c ▸ pausedPath_monotone c hlt0
    have hreg_eq : PathSample.targetRegime (extractHyper θ) t = ⌊pausedPath c (lam * t)⌋ := rfl
    have htoNat : (PathSample.targetRegime (extractHyper θ) t).toNat
        = ⌊pausedPath c (lam * t)⌋₊ := by
      rw [hreg_eq,
        Int.floor_eq_iff.mpr ⟨Nat.floor_le hp0, by exact_mod_cast Nat.lt_floor_add_one _⟩,
        Int.toNat_natCast]
    rw [htoNat, Finset.mem_Icc]
    exact ⟨Nat.floor_mono (pausedPath_monotone c hj1),
      Nat.floor_mono (pausedPath_monotone c hj2)⟩
  have hval_le : ∀ n : ℕ, w.source.capture n < (N : ℝ) / lam →
      (w.target n) ^ 2 ≤ cellTargetSum (fun x => θ x.1) c ⌊lam * w.source.capture n⌋₊ :=
    fun n hn => by
      set t := w.source.capture n
      have ht0 : 0 ≤ t :=
        unifiedWorld_capture_zero dep (θ, ω) ▸ w.source.capture_strictMono.monotone (Nat.zero_le n)
      have hp0 : 0 ≤ pausedPath c (lam * t) :=
        pausedPath_zero c ▸ pausedPath_monotone c (mul_nonneg hlam_pos.le ht0)
      have hreg_nn : (0 : ℤ) ≤ PathSample.targetRegime (extractHyper θ) t :=
        Int.floor_nonneg.mpr hp0
      set m : ℕ := (PathSample.targetRegime (extractHyper θ) t).toNat
      have hm_eq : (m : ℤ) = PathSample.targetRegime (extractHyper θ) t :=
        Int.toNat_of_nonneg hreg_nn
      have hbase : PathSample.targetLatencyAt (extractHyper θ) t
          ≤ Real.exp ((Real.log (1 / 20) + 1 / 2)
            + (7 / 20)
              * θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t))) := by
        unfold PathSample.targetLatencyAt PathSample.logNorm
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hgp : |PathSample.targetGP (extractHyper θ) t| ≤ 1 := by
          unfold PathSample.targetGP
          exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ t
        have hs0 := sigmoid_pos (extractHyper θ (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper θ) t)))
        have hs1 := sigmoid_lt_one (extractHyper θ (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper θ) t)))
        have h1 := (abs_le.mp hgp).2
        have hmul : (1 / 2 : ℝ) * sigmoid (extractHyper θ (.targetRegimeParam 1
              (PathSample.targetRegime (extractHyper θ) t)))
            * PathSample.targetGP (extractHyper θ) t ≤ 1 / 2 := by nlinarith
        change Real.log (1 / 20) + 7 / 20 * θ (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper θ) t)) + _ ≤ _
        linarith
      have hsq : (w.target n) ^ 2 ≤ targetSqAtRegime (fun x => θ x.1) m := by
        have hpos := PathSample.targetLatencyAt_pos (extractHyper θ) t
        have h1 := pow_le_pow_left₀ hpos.le hbase 2
        have hexp2 : Real.exp ((Real.log (1 / 20) + 1 / 2)
              + (7 / 20) * θ (.targetRegimeParam 0
                (PathSample.targetRegime (extractHyper θ) t))) ^ 2
            = targetSqAtRegime (fun x => θ x.1) m := by
          unfold targetSqAtRegime
          rw [← Real.exp_natCast_mul, hm_eq]; congr 1; ring
        exact h1.trans_eq hexp2
      exact hsq.trans (Finset.single_le_sum (f := fun k => targetSqAtRegime (fun x => θ x.1) k)
        (fun k _ => (targetSqAtRegime_pos _ k).le) (hreg_mem n hn))
  set K : ℕ := ⌈dep.rate * Real.exp maxClockLogRate * ((N : ℝ) / lam)⌉₊ + 1
  have hK : ∀ n : ℕ, w.source.capture n < (N : ℝ) / lam → n < K := fun n hn => by
    have hbd := unifiedWorld_capture_lt_bound dep (θ, ω) hn
    have hceil : dep.rate * Real.exp maxClockLogRate * ((N : ℝ) / lam) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast
      linarith [Nat.le_ceil (dep.rate * Real.exp maxClockLogRate * ((N : ℝ) / lam))]
    have hlt : (n : ℝ) < (K : ℝ) := lt_of_lt_of_le hbd hceil
    exact_mod_cast hlt
  have hcell_span : ∀ j : ℕ,
      ∑ n ∈ (Finset.range K).filter (fun n => w.source.capture n < (N : ℝ) / lam
          ∧ ⌊lam * w.source.capture n⌋₊ = j),
        (w.source.capture (n + 1) - w.source.capture n) ≤ 1 / lam + Δ := fun j => by
    set F := (Finset.range K).filter (fun n => w.source.capture n < (N : ℝ) / lam
      ∧ ⌊lam * w.source.capture n⌋₊ = j)
    by_cases hF : F.Nonempty
    · set nMin := F.min' hF
      set nMax := F.max' hF
      have hsub : F ⊆ Finset.Icc nMin nMax := fun n hn =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le F n hn, Finset.le_max' F n hn⟩
      have hle_mm : nMin ≤ nMax := Finset.min'_le F nMax (Finset.max'_mem F hF)
      have htele : ∑ n ∈ Finset.Icc nMin nMax, (w.source.capture (n + 1) - w.source.capture n)
          = w.source.capture (nMax + 1) - w.source.capture nMin := by
        have hIcc : Finset.Icc nMin nMax = Finset.Ico nMin (nMax + 1) := rfl
        rw [hIcc]
        exact Finset.sum_Ico_sub (fun k => w.source.capture k) (Nat.le_succ_of_le hle_mm)
      have hsum_le : ∑ n ∈ F, (w.source.capture (n + 1) - w.source.capture n)
          ≤ w.source.capture (nMax + 1) - w.source.capture nMin := by
        rw [← htele]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le
      have hmin_eq : ⌊lam * w.source.capture nMin⌋₊ = j :=
        (Finset.mem_filter.mp (Finset.min'_mem F hF)).2.2
      have hmax_eq : ⌊lam * w.source.capture nMax⌋₊ = j :=
        (Finset.mem_filter.mp (Finset.max'_mem F hF)).2.2
      have hmin0 : 0 ≤ lam * w.source.capture nMin := mul_nonneg hlam_pos.le
        (unifiedWorld_capture_zero dep (θ, ω) ▸
          w.source.capture_strictMono.monotone (Nat.zero_le _))
      have hmin_lo : (j : ℝ) ≤ lam * w.source.capture nMin := by
        rw [← hmin_eq]; exact Nat.floor_le hmin0
      have hmax_hi : lam * w.source.capture nMax < (j : ℝ) + 1 := by
        rw [← hmax_eq]; exact Nat.lt_floor_add_one _
      have hdiff_cap : w.source.capture nMax - w.source.capture nMin ≤ 1 / lam := by
        have h1 : lam * (w.source.capture nMax - w.source.capture nMin) ≤ 1 := by linarith
        exact (le_div_iff₀' hlam_pos).mpr h1
      have hstep : w.source.capture (nMax + 1) - w.source.capture nMax ≤ Δ := by
        have h1 := (unifiedWorld_capture_sub_bounds dep (θ, ω) (Nat.le_succ nMax)).2
        have h2 : (((nMax + 1 : ℕ) : ℝ) - (nMax : ℝ)) / dep.rate = 1 / dep.rate := by
          push_cast; ring
        rw [h2, mul_one_div] at h1
        exact h1
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
      exact add_nonneg (div_nonneg zero_le_one hlam_pos.le) hΔ_pos.le
  unfold World.accruedFrames
  rw [tsum_eq_sum (s := Finset.range K) (fun n hn => by
    rw [Finset.mem_range] at hn; exact ite_eq_right fun h => hn (hK n h))]
  have hreal_sum : ∑ n ∈ Finset.range K,
        (if w.source.capture n < (N : ℝ) / lam then
          (w.target n) ^ 2 * (w.source.capture (n + 1) - w.source.capture n) else 0)
      ≤ (1 / lam + Δ) * ∑ j ∈ Finset.range N, cellTargetSum (fun x => θ x.1) c j := by
    calc ∑ n ∈ Finset.range K,
            (if w.source.capture n < (N : ℝ) / lam then
              (w.target n) ^ 2 * (w.source.capture (n + 1) - w.source.capture n) else 0)
        = ∑ n ∈ (Finset.range K).filter (fun n => w.source.capture n < (N : ℝ) / lam),
            (w.target n) ^ 2 * (w.source.capture (n + 1) - w.source.capture n) :=
            (Finset.sum_filter _ _).symm
      _ ≤ ∑ n ∈ (Finset.range K).filter (fun n => w.source.capture n < (N : ℝ) / lam),
            cellTargetSum (fun x => θ x.1) c ⌊lam * w.source.capture n⌋₊
              * (w.source.capture (n + 1) - w.source.capture n) := by
            refine Finset.sum_le_sum fun n hn => ?_
            exact mul_le_mul_of_nonneg_right (hval_le n (Finset.mem_filter.mp hn).2)
              (sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le)
      _ = ∑ j ∈ Finset.range N,
            ∑ n ∈ ((Finset.range K).filter (fun n => w.source.capture n < (N : ℝ) / lam)).filter
              (fun n => ⌊lam * w.source.capture n⌋₊ = j),
              cellTargetSum (fun x => θ x.1) c ⌊lam * w.source.capture n⌋₊
                * (w.source.capture (n + 1) - w.source.capture n) :=
            (Finset.sum_fiberwise_of_maps_to
              (fun n hn => Finset.mem_range.mpr (hcell_lt n (Finset.mem_filter.mp hn).2)) _).symm
      _ = ∑ j ∈ Finset.range N,
            cellTargetSum (fun x => θ x.1) c j
              * ∑ n ∈ (Finset.range K).filter (fun n => w.source.capture n < (N : ℝ) / lam
                ∧ ⌊lam * w.source.capture n⌋₊ = j),
                (w.source.capture (n + 1) - w.source.capture n) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.filter_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => by
              rw [(Finset.mem_filter.mp hn).2.2]
      _ ≤ ∑ j ∈ Finset.range N, cellTargetSum (fun x => θ x.1) c j * (1 / lam + Δ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hY_nn : 0 ≤ cellTargetSum (fun x => θ x.1) c j :=
              Finset.sum_nonneg fun m _ => (targetSqAtRegime_pos _ m).le
            exact mul_le_mul_of_nonneg_left (hcell_span j) hY_nn
      _ = (1 / lam + Δ) * ∑ j ∈ Finset.range N, cellTargetSum (fun x => θ x.1) c j := by
            rw [← Finset.sum_mul, mul_comm]
  have hcast : (∑ n ∈ Finset.range K,
        if w.source.capture n < (N : ℝ) / lam then
          ENNReal.ofReal ((w.target n) ^ 2)
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
        else 0)
      = ENNReal.ofReal (∑ n ∈ Finset.range K,
        if w.source.capture n < (N : ℝ) / lam then
          (w.target n) ^ 2 * (w.source.capture (n + 1) - w.source.capture n)
        else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le)
      · exact le_rfl]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · exact (ENNReal.ofReal_mul (sq_nonneg _)).symm
    · simp
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal hreal_sum

private theorem sum_cellTargetSum_eq (tb : TargetBaseSpace H R) (c : Cells) (k : ℕ) :
    ∑ j ∈ Finset.range (2 ^ k), cellTargetSum tb c j
      = ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
          (cellCount c k m : ℝ) * targetSqAtRegime tb m := by
  dsimp only [cellTargetSum, cellCount]
  calc ∑ j ∈ Finset.range (2 ^ k),
          ∑ m ∈ Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)),
            targetSqAtRegime tb m
      = ∑ j ∈ Finset.range (2 ^ k), ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
          if cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1)
          then targetSqAtRegime tb m else 0 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
            exact ⟨fun h => ⟨Nat.lt_succ_of_le (h.2.trans (Nat.floor_mono (pausedPath_monotone c
              (by exact_mod_cast (show j + 1 ≤ 2 ^ k by
                have := Finset.mem_range.mp hj; omega))))), h⟩, fun h => h.2⟩
    _ = ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), ∑ j ∈ Finset.range (2 ^ k),
          if cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1)
          then targetSqAtRegime tb m else 0 := Finset.sum_comm
    _ = ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
          (((Finset.range (2 ^ k)).filter fun j =>
            cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1)).card : ℝ)
            * targetSqAtRegime tb m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem sum_cellCount_eq (c : Cells) (k : ℕ) :
    ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m : ℝ)
      = (2 ^ k : ℝ) + (cellRegimeFloor c (2 ^ k) : ℝ) := by
  have hnat : ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), cellCount c k m
      = 2 ^ k + cellRegimeFloor c (2 ^ k) := by
    dsimp only [cellCount]
    have hswap : ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
          ((Finset.range (2 ^ k)).filter fun j =>
            cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1)).card
        = ∑ j ∈ Finset.range (2 ^ k), (cellRegimeFloor c (j + 1) - cellRegimeFloor c j + 1) := by
      calc ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
              ((Finset.range (2 ^ k)).filter fun j =>
                cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1)).card
          = ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), ∑ j ∈ Finset.range (2 ^ k),
              if cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1) then 1 else 0 :=
                Finset.sum_congr rfl fun m _ => by rw [Finset.card_filter]
        _ = ∑ j ∈ Finset.range (2 ^ k), ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
              if cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1) then 1 else 0 :=
                Finset.sum_comm
        _ = ∑ j ∈ Finset.range (2 ^ k),
              (cellRegimeFloor c (j + 1) - cellRegimeFloor c j + 1) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [← Finset.card_filter]
              have hfeq : (Finset.range (cellRegimeFloor c (2 ^ k) + 1)).filter
                  (fun m => cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1))
                  = Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)) := by
                ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
                exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (h.2.trans (Nat.floor_mono
                  (pausedPath_monotone c (by exact_mod_cast (show j + 1 ≤ 2 ^ k by
                    have := Finset.mem_range.mp hj; omega))))), h⟩⟩
              rw [hfeq, Nat.card_Icc]
              have hmono : cellRegimeFloor c j ≤ cellRegimeFloor c (j + 1) :=
                Nat.floor_mono (pausedPath_monotone c (by exact_mod_cast Nat.le_succ j))
              omega
    rw [hswap, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, (cellRegimeFloor c (j + 1) - cellRegimeFloor c j)
        = cellRegimeFloor c n := fun n => by
      induction n with
      | zero => simp [cellRegimeFloor, pausedPath_zero]
      | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have hmono : cellRegimeFloor c n ≤ cellRegimeFloor c (n + 1) :=
            Nat.floor_mono (pausedPath_monotone c (by exact_mod_cast Nat.le_succ n))
          omega
    rw [htele, add_comm]
  exact_mod_cast hnat

private theorem sum_cellCount_sq_le (c : Cells) (k : ℕ) :
    ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.range (2 ^ k),
          ((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2) ^ 2
        + 2 * ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.Ioo j (2 ^ k),
            if pausedPath c (j' : ℝ) - pausedPath c ((j + 1 : ℕ) : ℝ) < 1
            then (1 : ℝ) else 0 := by
  have hnat_sq : ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m) ^ 2
      = ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.range (2 ^ k),
          ((Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)))
            ∩ (Finset.Icc (cellRegimeFloor c j') (cellRegimeFloor c (j' + 1)))).card := by
    have h1 : ∀ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
        (cellCount c k m) ^ 2 = ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.range (2 ^ k),
          if (cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1))
            ∧ (cellRegimeFloor c j' ≤ m ∧ m ≤ cellRegimeFloor c (j' + 1))
          then 1 else 0 := by
      intro m _
      dsimp only [cellCount]
      rw [sq, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => by split_ifs <;> simp_all
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_inter, Finset.mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (h.1.2.trans (Nat.floor_mono
      (pausedPath_monotone c (by exact_mod_cast (show j + 1 ≤ 2 ^ k by
        have := Finset.mem_range.mp hj; omega))))), h⟩⟩
  have hcast_sq : (∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m : ℝ) ^ 2)
      = ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.range (2 ^ k),
          (((Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)))
            ∩ (Finset.Icc (cellRegimeFloor c j') (cellRegimeFloor c (j' + 1)))).card : ℝ) := by
    have h : ((∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m) ^ 2 : ℕ) : ℝ)
        = ((∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.range (2 ^ k),
            ((Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)))
              ∩ (Finset.Icc (cellRegimeFloor c j') (cellRegimeFloor c (j' + 1)))).card : ℕ) : ℝ) :=
      by exact_mod_cast hnat_sq
    simpa only [Nat.cast_sum, Nat.cast_pow] using h
  rw [hcast_sq]
  have hdiag : ∀ j : ℕ,
      (((Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)))
        ∩ (Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)))).card : ℝ)
      ≤ ((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2) ^ 2 := fun j => by
    rw [Finset.inter_self, Nat.card_Icc]
    have hmono : cellRegimeFloor c j ≤ cellRegimeFloor c (j + 1) :=
      Nat.floor_mono (pausedPath_monotone c (by exact_mod_cast Nat.le_succ j))
    have hpj10 : 0 ≤ pausedPath c ((j + 1 : ℕ) : ℝ) :=
      pausedPath_zero c ▸ pausedPath_monotone c (Nat.cast_nonneg (j + 1))
    have hfl1 : (cellRegimeFloor c (j + 1) : ℝ) ≤ pausedPath c ((j + 1 : ℕ) : ℝ) :=
      Nat.floor_le hpj10
    have hfl0 : pausedPath c (j : ℝ) < (cellRegimeFloor c j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlin : ((cellRegimeFloor c (j + 1) + 1 - cellRegimeFloor c j : ℕ) : ℝ)
        ≤ (pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith
    have hge1 : (1 : ℝ) ≤ (pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2 := by
      have := pausedPath_monotone c (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by
        exact_mod_cast Nat.le_succ j)
      linarith
    nlinarith
  have hoff : ∀ {j j' : ℕ}, j < j' →
      (((Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)))
        ∩ (Finset.Icc (cellRegimeFloor c j') (cellRegimeFloor c (j' + 1)))).card : ℝ)
      ≤ if pausedPath c (j' : ℝ) - pausedPath c ((j + 1 : ℕ) : ℝ) < 1 then (1 : ℝ) else 0 := by
    intro j j' hlt
    have h12 : cellRegimeFloor c (j + 1) ≤ cellRegimeFloor c j' :=
      Nat.floor_mono (pausedPath_monotone c (by exact_mod_cast (show j + 1 ≤ j' by omega)))
    by_cases heq : cellRegimeFloor c (j + 1) = cellRegimeFloor c j'
    · have hcard : ((Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)))
          ∩ (Finset.Icc (cellRegimeFloor c j') (cellRegimeFloor c (j' + 1)))).card ≤ 1 := by
        refine (Finset.card_le_card (show _ ⊆ ({cellRegimeFloor c j'} : Finset ℕ) from
          fun m hm => ?_)).trans (by simp)
        simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton] at hm ⊢; omega
      have hlt1 : pausedPath c (j' : ℝ) - pausedPath c ((j + 1 : ℕ) : ℝ) < 1 := by
        have hp0 : 0 ≤ pausedPath c ((j + 1 : ℕ) : ℝ) :=
          pausedPath_zero c ▸ pausedPath_monotone c (Nat.cast_nonneg _)
        have hlo : (cellRegimeFloor c (j + 1) : ℝ) ≤ pausedPath c ((j + 1 : ℕ) : ℝ) :=
          Nat.floor_le hp0
        have hhi : pausedPath c (j' : ℝ) < (cellRegimeFloor c j' : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [heq] at hlo; linarith
      rw [ite_eq_left hlt1]
      exact_mod_cast hcard
    · have hdisj : (Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)))
          ∩ (Finset.Icc (cellRegimeFloor c j') (cellRegimeFloor c (j' + 1))) = ∅ := by
        ext m; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hdisj, Finset.card_empty, Nat.cast_zero]
      split_ifs <;> norm_num
  let f : ℕ → ℕ → ℝ := fun j j' =>
    (((Finset.Icc (cellRegimeFloor c j) (cellRegimeFloor c (j + 1)))
      ∩ (Finset.Icc (cellRegimeFloor c j') (cellRegimeFloor c (j' + 1)))).card : ℝ)
  have hfsym : ∀ j j', f j j' = f j' j := fun j j' => by dsimp only [f]; rw [Finset.inter_comm]
  have hsplit : ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.range (2 ^ k), f j j'
      = (∑ j ∈ Finset.range (2 ^ k), f j j)
        + 2 * ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.Ioo j (2 ^ k), f j j' := by
    have hper : ∀ j ∈ Finset.range (2 ^ k),
        ∑ j' ∈ Finset.range (2 ^ k), f j j'
          = f j j + (∑ j' ∈ Finset.Ioo j (2 ^ k), f j j')
            + (∑ j' ∈ Finset.range j, f j j') := fun j hj => by
      have hlt : j < 2 ^ k := Finset.mem_range.mp hj
      have hpart : Finset.range (2 ^ k)
          = Finset.range j ∪ ({j} ∪ Finset.Ioo j (2 ^ k)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Ioo]; omega
      have hd1 : Disjoint (Finset.range j) ({j} ∪ Finset.Ioo j (2 ^ k)) := by
        rw [Finset.disjoint_left]; intro x hx
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Ioo] at hx ⊢; omega
      have hd2 : Disjoint ({j} : Finset ℕ) (Finset.Ioo j (2 ^ k)) := by
        rw [Finset.disjoint_left]; intro x hx
        simp only [Finset.mem_singleton, Finset.mem_Ioo] at hx ⊢; omega
      rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]; ring
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hlow : ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.range j, f j j'
        = ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.Ioo j (2 ^ k), f j j' := by
      calc ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.range j, f j j'
          = ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.range (2 ^ k),
              if j' < j then f j j' else 0 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext x; simp only [Finset.mem_filter, Finset.mem_range]
                have := Finset.mem_range.mp hj; omega
        _ = ∑ j' ∈ Finset.range (2 ^ k), ∑ j ∈ Finset.range (2 ^ k),
              if j' < j then f j' j else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => by
                  rw [hfsym j j']
        _ = ∑ j' ∈ Finset.range (2 ^ k), ∑ j ∈ Finset.Ioo j' (2 ^ k), f j' j := by
                refine Finset.sum_congr rfl fun j' _ => ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
    rw [hlow]; ring
  change ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.range (2 ^ k), f j j' ≤ _
  rw [hsplit]
  refine add_le_add (Finset.sum_le_sum fun j _ => hdiag j)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun j' hj' => hoff (Finset.mem_Ioo.mp hj').1) (by norm_num))

private theorem lintegral_sum_cellCount_sq_le (k : ℕ) :
    ∫⁻ c : Cells, ENNReal.ofReal
        (∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m : ℝ) ^ 2)
        ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      ≤ ENNReal.ofReal (15 * (2 ^ k : ℝ)) := by
  have hpt : ∀ c : Cells,
      ENNReal.ofReal
        (∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m : ℝ) ^ 2)
      ≤ (∑ j ∈ Finset.range (2 ^ k),
          ENNReal.ofReal (((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2) ^ 2))
        + ENNReal.ofReal 2 * ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.Ioo j (2 ^ k),
            if pausedPath c (j' : ℝ) - pausedPath c ((j + 1 : ℕ) : ℝ) < 1
            then (1 : ℝ≥0∞) else 0 := fun c => by
    refine (ENNReal.ofReal_le_ofReal (sum_cellCount_sq_le c k)).trans_eq ?_
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> norm_num)),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> norm_num]
    congr 2; refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> norm_num]
    refine Finset.sum_congr rfl fun j' _ => by split_ifs <;> simp
  have hmeas_d : ∀ j : ℕ, Measurable fun c : Cells =>
      ENNReal.ofReal (((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2) ^ 2) :=
    fun j => ((((measurable_pausedPath _).sub (measurable_pausedPath _)).add
      measurable_const).pow_const 2).ennreal_ofReal
  have hmeas_o : ∀ j j' : ℕ, Measurable fun c : Cells =>
      if pausedPath c (j' : ℝ) - pausedPath c ((j + 1 : ℕ) : ℝ) < 1
      then (1 : ℝ≥0∞) else 0 := fun j j' =>
    Measurable.ite (measurableSet_lt ((measurable_pausedPath _).sub (measurable_pausedPath _))
      measurable_const) measurable_const measurable_const
  have hdiag_int : ∀ j : ℕ,
      ∫⁻ c : Cells,
        ENNReal.ofReal (((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2) ^ 2)
        ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      = ENNReal.ofReal 10 := fun j => by
    have h1 : ∀ c : Cells,
        ENNReal.ofReal (((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2) ^ 2)
        = ENNReal.ofReal ((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) ^ 2)
          + ENNReal.ofReal 4
            * ENNReal.ofReal (pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ))
          + ENNReal.ofReal 4 := fun c => by
      have hnn : 0 ≤ pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ) :=
        sub_nonneg.mpr (pausedPath_monotone c (by exact_mod_cast Nat.le_succ j))
      have heq : ((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2) ^ 2
          = (pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) ^ 2
            + 4 * (pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 4 := by ring
      rw [heq, ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (by positivity)) (by norm_num),
        ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp_rw [h1]
    have hm1 : Measurable fun c : Cells =>
        ENNReal.ofReal ((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) ^ 2) :=
      (((measurable_pausedPath _).sub (measurable_pausedPath _)).pow_const 2).ennreal_ofReal
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      pausedPath_dirac_one_sub_sq_lintegral (by exact_mod_cast Nat.le_succ j),
      pausedPath_dirac_one_sub_lintegral (by exact_mod_cast Nat.le_succ j)]
    have hsub : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    rw [hsub, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hoff_int : ∀ j : ℕ,
      ∑ j' ∈ Finset.Ioo j (2 ^ k),
        ∫⁻ c : Cells, (if pausedPath c (j' : ℝ) - pausedPath c ((j + 1 : ℕ) : ℝ) < 1
            then (1 : ℝ≥0∞) else 0) ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      ≤ ENNReal.ofReal 2 := fun j => by
    have hterm : ∀ j' ∈ Finset.Ioo j (2 ^ k),
        ∫⁻ c : Cells, (if pausedPath c (j' : ℝ) - pausedPath c ((j + 1 : ℕ) : ℝ) < 1
            then (1 : ℝ≥0∞) else 0) ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
        = ENNReal.ofReal (Real.exp (-((j' : ℝ) - ((j + 1 : ℕ) : ℝ)))) := fun j' hj' => by
      have hle : ((j + 1 : ℕ) : ℝ) ≤ (j' : ℝ) := by
        have := (Finset.mem_Ioo.mp hj').1; exact_mod_cast (show j + 1 ≤ j' by omega)
      have hms : MeasurableSet {c : Cells | pausedPath c (j' : ℝ)
          - pausedPath c ((j + 1 : ℕ) : ℝ) < 1} :=
        measurableSet_lt ((measurable_pausedPath _).sub (measurable_pausedPath _)) measurable_const
      have hind : (fun c : Cells => if pausedPath c (j' : ℝ)
            - pausedPath c ((j + 1 : ℕ) : ℝ) < 1 then (1 : ℝ≥0∞) else 0)
          = Set.indicator {c : Cells | pausedPath c (j' : ℝ)
            - pausedPath c ((j + 1 : ℕ) : ℝ) < 1} (1 : Cells → ℝ≥0∞) := by
        funext c; by_cases h : pausedPath c (j' : ℝ) - pausedPath c ((j + 1 : ℕ) : ℝ) < 1
        · simp [Set.indicator]
        · simp [Set.indicator]
      rw [hind, lintegral_indicator_one hms]
      exact pausedPath_dirac_one_sub_Iio_one hle
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgeom : ∀ m : ℕ, Real.exp (-(m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := fun m => by
      have he2 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h1
      calc Real.exp (-(m : ℝ)) = Real.exp (-1 : ℝ) ^ m := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le he2 m
    have hsum_le : ∑ j' ∈ Finset.Ioo j (2 ^ k), Real.exp (-((j' : ℝ) - ((j + 1 : ℕ) : ℝ)))
        ≤ ∑ m ∈ Finset.range (2 ^ k), (1 / 2 : ℝ) ^ m := by
      calc ∑ j' ∈ Finset.Ioo j (2 ^ k), Real.exp (-((j' : ℝ) - ((j + 1 : ℕ) : ℝ)))
          ≤ ∑ j' ∈ Finset.Ioo j (2 ^ k), (1 / 2 : ℝ) ^ (j' - (j + 1)) := by
              refine Finset.sum_le_sum fun j' hj' => ?_
              have hle : j + 1 ≤ j' := by have := (Finset.mem_Ioo.mp hj').1; omega
              have hcast : ((j' - (j + 1) : ℕ) : ℝ) = (j' : ℝ) - ((j + 1 : ℕ) : ℝ) :=
                Nat.cast_sub hle
              rw [← hcast]; exact hgeom _
        _ ≤ ∑ m ∈ Finset.range (2 ^ k), (1 / 2 : ℝ) ^ m := by
              have hinj : Set.InjOn (fun j' : ℕ => j' - (j + 1)) (Finset.Ioo j (2 ^ k) : Set ℕ) :=
                by
                  intro a ha b hb hab
                  simp only [Finset.mem_coe, Finset.mem_Ioo] at ha hb
                  dsimp only at hab; omega
              rw [← Finset.sum_image hinj]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
                (fun _ _ _ => by positivity)
              obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hm
              simp only [Finset.mem_Ioo, Finset.mem_range] at hj' ⊢; omega
    have hgeo2 : ∑ m ∈ Finset.range (2 ^ k), (1 / 2 : ℝ) ^ m ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ k) := by positivity
      have hrew : ((1 / 2 : ℝ) ^ (2 ^ k) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (2 ^ k)) := by
        ring
      rw [hrew]; linarith
    exact hsum_le.trans hgeo2
  calc ∫⁻ c, ENNReal.ofReal
          (∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m : ℝ) ^ 2)
          ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      ≤ (∑ j ∈ Finset.range (2 ^ k), ∫⁻ c,
            ENNReal.ofReal (((pausedPath c ((j + 1 : ℕ) : ℝ) - pausedPath c (j : ℝ)) + 2) ^ 2)
            ∂cellsLaw 1 (Measure.dirac (1 : ℝ)))
        + ENNReal.ofReal 2 * ∑ j ∈ Finset.range (2 ^ k), ∑ j' ∈ Finset.Ioo j (2 ^ k),
            ∫⁻ c, (if pausedPath c (j' : ℝ) - pausedPath c ((j + 1 : ℕ) : ℝ) < 1
              then (1 : ℝ≥0∞) else 0) ∂cellsLaw 1 (Measure.dirac (1 : ℝ)) := by
          refine (lintegral_mono hpt).trans_eq ?_
          rw [lintegral_add_left (Finset.measurable_sum _ fun j _ => hmeas_d j),
            lintegral_finsetSum _ fun j _ => hmeas_d j,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun j' _ => hmeas_o j j']
          congr 2; refine Finset.sum_congr rfl fun j _ =>
            lintegral_finsetSum _ fun j' _ => hmeas_o j j'
    _ ≤ (∑ _j ∈ Finset.range (2 ^ k), ENNReal.ofReal 10)
        + ENNReal.ofReal 2 * ∑ _j ∈ Finset.range (2 ^ k), ENNReal.ofReal 2 := by
          gcongr with j _
          · exact (hdiag_int j).le
          · exact hoff_int j
    _ = ENNReal.ofReal (14 * (2 ^ k : ℝ)) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; push_cast; ring
    _ ≤ ENNReal.ofReal (15 * (2 ^ k : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) ≤ (2 ^ k : ℝ) by positivity])

private theorem ae_dyadic_swTargetCells_tendsto :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
      Tendsto (fun k : ℕ => pausedPath (θ .swTargetCells) ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ))
        atTop (nhds 1) := by
  have hfk : ∀ k : ℕ, Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal ((pausedPath (θ .swTargetCells) ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) - 1) ^ 2) :=
    fun k =>
      ((((measurable_pausedPath ((2 ^ k : ℕ) : ℝ)).comp
        (measurable_pi_apply (HyperCoord.swTargetCells (H := H) (R := R)))).div_const _).sub
        measurable_const |>.pow_const 2).ennreal_ofReal
  have hsum_fin : ∫⁻ θ : HyperSpace H R,
      ∑' k : ℕ, ENNReal.ofReal
        ((pausedPath (θ .swTargetCells) ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) - 1) ^ 2)
      ∂hyperMeasure < ⊤ := by
    rw [lintegral_tsum fun k => (hfk k).aemeasurable]
    have hterm : ∀ k : ℕ,
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
          ((pausedPath (θ .swTargetCells) ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) - 1) ^ 2)
          ∂hyperMeasure
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k => by
      have hlaw : Measure.map (fun θ : HyperSpace H R => θ .swTargetCells) hyperMeasure
          = cellsLaw 1 (Measure.dirac (1 : ℝ)) :=
        (measurePreserving_eval_infinitePi hyperCoordLaw .swTargetCells).map_eq
      have hmap := lintegral_map (μ := hyperMeasure)
        (g := fun θ : HyperSpace H R => θ .swTargetCells)
        (f := fun c : Cells => ENNReal.ofReal
          ((pausedPath c ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) - 1) ^ 2))
        ((((measurable_pausedPath _).div_const _).sub measurable_const).pow_const 2).ennreal_ofReal
        (measurable_pi_apply _)
      rw [hlaw] at hmap
      rw [← hmap]
      have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hrew : ∀ c : Cells,
          ENNReal.ofReal ((pausedPath c ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) - 1) ^ 2)
          = ENNReal.ofReal (1 / (2 ^ k : ℝ) ^ 2)
            * ENNReal.ofReal (((pausedPath c ((2 ^ k : ℕ) : ℝ) - pausedPath c 0)
              - (((2 ^ k : ℕ) : ℝ) - 0)) ^ 2) := fun c => by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [pausedPath_zero, sub_zero, sub_zero]; push_cast
        field_simp [h2k_pos.ne']
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        pausedPath_dirac_one_var_le (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; push_cast; rw [sub_zero, one_div_pow]; field_simp [h2k_pos.ne']
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  refine (ae_lt_top (measurable_tsum_ennreal hfk) hsum_fin.ne).mono fun θ hfin => ?_
  have hsumm := summable_of_tsum_ofReal_lt_top (fun _ => sq_nonneg _) hfin
  have hzero := hsumm.tendsto_atTop_zero
  have hlim : Tendsto (fun k : ℕ =>
      pausedPath (θ .swTargetCells) ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) - 1) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hzero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hzero (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero]
    nlinarith [sq_abs (pausedPath (θ .swTargetCells) ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) - 1),
      abs_nonneg (pausedPath (θ .swTargetCells) ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) - 1)]
  simpa only [sub_add_cancel, zero_add] using hlim.add_const (1 : ℝ)

private theorem measurable_sum_cellCount_sq (k : ℕ) :
    Measurable fun c : Cells => ENNReal.ofReal
      (∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m : ℝ) ^ 2) := by
  have hSm : ∀ j : ℕ, Measurable fun c : Cells => cellRegimeFloor c j := fun j =>
    Nat.measurable_floor.comp (measurable_pausedPath (j : ℝ))
  have hcm : ∀ m : ℕ, Measurable fun c : Cells => (cellCount c k m : ℝ) := fun m => by
    have heq : (fun c : Cells => (cellCount c k m : ℝ))
        = fun c => ∑ j ∈ Finset.range (2 ^ k),
            if cellRegimeFloor c j ≤ m ∧ m ≤ cellRegimeFloor c (j + 1) then (1 : ℝ) else 0 :=
      funext fun c => by
        dsimp only [cellCount]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [heq]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le (hSm j) measurable_const).inter
      (measurableSet_le measurable_const (hSm (j + 1)))
  have hpair : Measurable fun c : Cells => (c, cellRegimeFloor c (2 ^ k)) :=
    measurable_id.prodMk (hSm (2 ^ k))
  have h2 : Measurable fun z : Cells × ℕ =>
      ∑ m ∈ Finset.range (z.2 + 1), (cellCount z.1 k m : ℝ) ^ 2 := by
    refine measurable_from_prod_countable_left fun N => ?_
    change Measurable fun c : Cells => ∑ m ∈ Finset.range (N + 1), (cellCount c k m : ℝ) ^ 2
    exact Finset.measurable_sum _ fun m _ => (hcm m).pow_const 2
  exact (h2.comp hpair).ennreal_ofReal

private theorem ae_dyadic_cellTargetSum_tendsto :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
      Tendsto (fun k : ℕ =>
        (∑ j ∈ Finset.range (2 ^ k),
            cellTargetSum (fun c => θ c.1) (θ .swTargetCells) j) / (2 ^ k : ℝ)
          - unifiedTargetSqMoment
              * (1 + (cellRegimeFloor (θ .swTargetCells) (2 ^ k) : ℝ) / (2 ^ k : ℝ)))
        atTop (nhds 0) := by
  let D : ℕ → TargetBaseSpace H R × NonTargetSpace H R → ℝ := fun k q =>
    let c := (splitTargetEquiv.symm q).1 .swTargetCells
    (∑ j ∈ Finset.range (2 ^ k), cellTargetSum q.1 c j) / (2 ^ k : ℝ)
      - unifiedTargetSqMoment * (1 + (cellRegimeFloor c (2 ^ k) : ℝ) / (2 ^ k : ℝ))
  have hnot_sw : ¬ isTargetBaseCoord (HyperCoord.swTargetCells (H := H) (R := R)) := by
    simp [isTargetBaseCoord]
  have hD_meas : ∀ k : ℕ, Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
      ENNReal.ofReal ((D k q) ^ 2) := fun k => by
    have hc_m : Measurable fun rem : NonTargetSpace H R =>
        (splitTargetEquiv.symm (zeroTargetBase, rem)).1 .swTargetCells :=
      (measurable_pi_apply _).comp (measurable_fst.comp
        (splitTargetEquiv.symm.measurable.comp (measurable_const.prodMk measurable_id)))
    have hc_eq : ∀ q : TargetBaseSpace H R × NonTargetSpace H R,
        (splitTargetEquiv.symm q).1 .swTargetCells
          = (splitTargetEquiv.symm (zeroTargetBase, q.2)).1 .swTargetCells := fun q => by
      change (if h : isTargetBaseCoord .swTargetCells then q.1 ⟨_, h⟩ else q.2.1 ⟨_, h⟩)
        = (if h : isTargetBaseCoord .swTargetCells then zeroTargetBase ⟨_, h⟩ else q.2.1 ⟨_, h⟩)
      rw [dite_eq_right hnot_sw, dite_eq_right hnot_sw]
    have hS_m : ∀ j : ℕ, Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
        cellRegimeFloor ((splitTargetEquiv.symm q).1 .swTargetCells) j := fun j => by
      have h1 : (fun q : TargetBaseSpace H R × NonTargetSpace H R =>
            cellRegimeFloor ((splitTargetEquiv.symm q).1 .swTargetCells) j)
          = fun q => ⌊pausedPath ((splitTargetEquiv.symm (zeroTargetBase, q.2)).1
            .swTargetCells) (j : ℝ)⌋₊ := funext fun q => by
        dsimp only [cellRegimeFloor]; rw [hc_eq q]
      rw [h1]
      exact Nat.measurable_floor.comp ((measurable_pausedPath _).comp (hc_m.comp measurable_snd))
    have hY_m : ∀ j : ℕ, Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
        cellTargetSum q.1 ((splitTargetEquiv.symm q).1 .swTargetCells) j := fun j => by
      have hpair : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
          (q.1, (cellRegimeFloor ((splitTargetEquiv.symm q).1 .swTargetCells) j,
            cellRegimeFloor ((splitTargetEquiv.symm q).1 .swTargetCells) (j + 1))) :=
        measurable_fst.prodMk ((hS_m j).prodMk (hS_m (j + 1)))
      refine (measurable_from_prod_countable_left
        (f := fun z : TargetBaseSpace H R × (ℕ × ℕ) =>
          ∑ m ∈ Finset.Icc z.2.1 z.2.2, targetSqAtRegime z.1 m) fun ab => ?_).comp hpair
      change Measurable fun tb : TargetBaseSpace H R =>
        ∑ m ∈ Finset.Icc ab.1 ab.2, targetSqAtRegime tb m
      exact Finset.measurable_sum _ fun m _ => measurable_targetSqAtRegime m
    have hDm : Measurable (D k) :=
      ((Finset.measurable_sum _ fun j _ => hY_m j).div_const _).sub
        (measurable_const.mul (measurable_const.add
          ((measurable_from_top.comp (hS_m (2 ^ k))).div_const _)))
    exact (hDm.pow_const 2).ennreal_ofReal
  have hD_term : ∀ k : ℕ,
      ∫⁻ q : TargetBaseSpace H R × NonTargetSpace H R, ENNReal.ofReal ((D k q) ^ 2)
        ∂(targetBaseMeasure.prod nonTargetMeasure)
      ≤ ENNReal.ofReal (15 * targetSqSecondMoment * (1 / 2 : ℝ) ^ k) := fun k => by
    rw [MeasureTheory.lintegral_prod_symm _ (hD_meas k).aemeasurable]
    have hinner : ∀ rem : NonTargetSpace H R,
        ∫⁻ tb : TargetBaseSpace H R, ENNReal.ofReal ((D k (tb, rem)) ^ 2) ∂targetBaseMeasure
        ≤ ENNReal.ofReal (targetSqSecondMoment / (2 ^ k : ℝ) ^ 2)
            * ENNReal.ofReal (∑ m ∈ Finset.range
              (cellRegimeFloor ((splitTargetEquiv.symm (zeroTargetBase, rem)).1 .swTargetCells)
                (2 ^ k) + 1),
              (cellCount ((splitTargetEquiv.symm (zeroTargetBase, rem)).1 .swTargetCells) k m
                : ℝ) ^ 2) := fun rem => by
      set c := (splitTargetEquiv.symm (zeroTargetBase, rem)).1 .swTargetCells
      have hc_eq : ∀ tb : TargetBaseSpace H R,
          (splitTargetEquiv.symm (tb, rem)).1 .swTargetCells = c := fun tb => by
        change (if h : isTargetBaseCoord .swTargetCells then tb ⟨_, h⟩ else rem.1 ⟨_, h⟩)
          = (if h : isTargetBaseCoord .swTargetCells then zeroTargetBase ⟨_, h⟩ else rem.1 ⟨_, h⟩)
        rw [dite_eq_right hnot_sw, dite_eq_right hnot_sw]
      have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hrew : ∀ tb : TargetBaseSpace H R,
          D k (tb, rem) = ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
            ((cellCount c k m : ℝ) / (2 ^ k : ℝ))
              * (targetSqAtRegime tb m - unifiedTargetSqMoment) := fun tb => by
        dsimp only [D]
        rw [hc_eq tb, sum_cellTargetSum_eq tb c k]
        have h1 : ∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
              ((cellCount c k m : ℝ) / (2 ^ k : ℝ))
                * (targetSqAtRegime tb m - unifiedTargetSqMoment)
            = (∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
                (cellCount c k m : ℝ) * targetSqAtRegime tb m) / (2 ^ k : ℝ)
              - unifiedTargetSqMoment
                * ((∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1),
                    (cellCount c k m : ℝ)) / (2 ^ k : ℝ)) := by
          rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [h1, sum_cellCount_eq c k, add_div, div_self h2k_pos.ne']
      simp_rw [hrew]
      refine (lintegral_weighted_targetSq_var_le (cellRegimeFloor c (2 ^ k) + 1)
        (fun m => (cellCount c k m : ℝ) / (2 ^ k : ℝ))).trans_eq ?_
      rw [← ENNReal.ofReal_mul (div_nonneg targetSqSecondMoment_pos.le (sq_nonneg _))]
      congr 1; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [div_pow]; ring
    calc ∫⁻ rem, (∫⁻ tb, ENNReal.ofReal ((D k (tb, rem)) ^ 2) ∂targetBaseMeasure) ∂nonTargetMeasure
        ≤ ∫⁻ rem, (ENNReal.ofReal (targetSqSecondMoment / (2 ^ k : ℝ) ^ 2)
            * ENNReal.ofReal (∑ m ∈ Finset.range
              (cellRegimeFloor ((splitTargetEquiv.symm (zeroTargetBase, rem)).1 .swTargetCells)
                (2 ^ k) + 1),
              (cellCount ((splitTargetEquiv.symm (zeroTargetBase, rem)).1 .swTargetCells) k m
                : ℝ) ^ 2)) ∂nonTargetMeasure := lintegral_mono hinner
      _ = ENNReal.ofReal (targetSqSecondMoment / (2 ^ k : ℝ) ^ 2)
            * ∫⁻ rem, ENNReal.ofReal (∑ m ∈ Finset.range
              (cellRegimeFloor ((splitTargetEquiv.symm (zeroTargetBase, rem)).1 .swTargetCells)
                (2 ^ k) + 1),
              (cellCount ((splitTargetEquiv.symm (zeroTargetBase, rem)).1 .swTargetCells) k m
                : ℝ) ^ 2) ∂nonTargetMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (targetSqSecondMoment / (2 ^ k : ℝ) ^ 2)
            * ∫⁻ c : Cells, ENNReal.ofReal
              (∑ m ∈ Finset.range (cellRegimeFloor c (2 ^ k) + 1), (cellCount c k m : ℝ) ^ 2)
              ∂cellsLaw 1 (Measure.dirac (1 : ℝ)) := by
            congr 1
            set cSw : {c : HyperCoord H R // ¬ isTargetBaseCoord c} := ⟨.swTargetCells, hnot_sw⟩
            have hlaw : Measure.map (fun rem : NonTargetSpace H R => rem.1 cSw) nonTargetMeasure
                = cellsLaw 1 (Measure.dirac (1 : ℝ)) := by
              have hmp1 := MeasureTheory.measurePreserving_fst
                (μ := Measure.infinitePi fun c : {c : HyperCoord H R // ¬ isTargetBaseCoord c} =>
                  hyperCoordLaw c.1) (ν := dynMeasure (H := H) (R := R))
              have hmp2 := measurePreserving_eval_infinitePi
                (fun c : {c : HyperCoord H R // ¬ isTargetBaseCoord c} => hyperCoordLaw c.1) cSw
              exact (hmp2.comp hmp1).map_eq
            have hfun_eq : ∀ rem : NonTargetSpace H R,
                (splitTargetEquiv.symm (zeroTargetBase, rem)).1 .swTargetCells = rem.1 cSw :=
              fun rem => by
                change (if h : isTargetBaseCoord .swTargetCells
                  then zeroTargetBase ⟨_, h⟩ else rem.1 ⟨_, h⟩) = rem.1 cSw
                rw [dite_eq_right hnot_sw]
            simp_rw [hfun_eq]
            have hmap := lintegral_map (μ := nonTargetMeasure)
              (g := fun rem : NonTargetSpace H R => rem.1 cSw)
              (measurable_sum_cellCount_sq k) ((measurable_pi_apply cSw).comp measurable_fst)
            rw [hlaw] at hmap
            exact hmap.symm
      _ ≤ ENNReal.ofReal (targetSqSecondMoment / (2 ^ k : ℝ) ^ 2)
            * ENNReal.ofReal (15 * (2 ^ k : ℝ)) := by gcongr; exact lintegral_sum_cellCount_sq_le k
      _ = ENNReal.ofReal (15 * targetSqSecondMoment * (1 / 2 : ℝ) ^ k) := by
            rw [← ENNReal.ofReal_mul (div_nonneg targetSqSecondMoment_pos.le (sq_nonneg _))]
            congr 1
            have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
            rw [one_div_pow]; field_simp [h2k_pos.ne']
  have hfk : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((D k (splitTargetEquiv p)) ^ 2) :=
    fun k => (hD_meas k).comp splitTargetEquiv.measurable
  have hsum_fin : ∫⁻ p : UnifiedSpace H R,
      ∑' k : ℕ, ENNReal.ofReal ((D k (splitTargetEquiv p)) ^ 2) ∂unifiedMeasure < ⊤ := by
    rw [lintegral_tsum fun k => (hfk k).aemeasurable]
    calc ∑' k : ℕ, ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((D k (splitTargetEquiv p)) ^ 2)
            ∂unifiedMeasure
        = ∑' k : ℕ, ∫⁻ q : TargetBaseSpace H R × NonTargetSpace H R,
            ENNReal.ofReal ((D k q) ^ 2) ∂(targetBaseMeasure.prod nonTargetMeasure) := by
              refine tsum_congr fun k => ?_
              rw [← measurePreserving_splitTargetEquiv.map_eq,
                lintegral_map (hD_meas k) splitTargetEquiv.measurable]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (15 * targetSqSecondMoment * (1 / 2 : ℝ) ^ k) :=
            tsum_le_tsum hD_term
      _ < ⊤ := by
            have hsumm : Summable fun k : ℕ => 15 * targetSqSecondMoment * (1 / 2 : ℝ) ^ k :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by
              have := targetSqSecondMoment_pos; positivity) hsumm]
            exact ENNReal.ofReal_lt_top
  have hae_prod := ae_lt_top (measurable_tsum_ennreal hfk) hsum_fin.ne
  have hprod_ae : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, ∀ᵐ ω : DynSpace H R ∂dynMeasure,
      (∑' k : ℕ, ENNReal.ofReal ((D k (splitTargetEquiv (θ, ω))) ^ 2)) < ⊤ :=
    Measure.ae_ae_of_ae_prod hae_prod
  refine hprod_ae.mono fun θ hθ => ?_
  obtain ⟨ω₀, hfin⟩ := hθ.exists
  have hsumm := summable_of_tsum_ofReal_lt_top (fun _ => sq_nonneg _) hfin
  have hzero := hsumm.tendsto_atTop_zero
  have hlim : Tendsto (fun k : ℕ => D k (splitTargetEquiv (θ, ω₀))) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hzero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hzero (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero]
    nlinarith [sq_abs (D k (splitTargetEquiv (θ, ω₀))), abs_nonneg (D k (splitTargetEquiv (θ, ω₀)))]
  refine hlim.congr fun k => ?_
  dsimp only [D]
  rw [splitTargetEquiv.symm_apply_apply]
  rfl

/-- **Almost-sure dyadic second-moment law for regime-switched `targetLatencyAt` on
`UnifiedWorld` (`ae_longRun_targetSq_le`):** for `hyperMeasure`-a.e. `θ : HyperSpace H R`, the
long-run expected accrued `(target n)²` under `dynMeasure` is bounded by
`16 * unifiedTargetSqMoment * (1 + targetSwRate θ * exp κ / dep.rate) < ⊤`. -/
theorem ae_longRun_targetSq_le [DecidableEq H] (dep : Deployment H R) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
      longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedFrames
          (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T ∂dynMeasure)
        ≤ ENNReal.ofReal (16 * unifiedTargetSqMoment
            * (1 + PathSample.targetSwRate (extractHyper θ)
              * (Real.exp maxClockLogRate / dep.rate))) := by
  let Δ : ℝ := Real.exp maxClockLogRate / dep.rate
  have hΔ_pos : 0 < Δ := div_pos (Real.exp_pos _) dep.rate_pos
  filter_upwards [ae_dyadic_swTargetCells_tendsto (H := H) (R := R),
    ae_dyadic_cellTargetSum_tendsto (H := H) (R := R)] with θ hsw hY
  set lam := PathSample.targetSwRate (extractHyper θ)
  have hlam_pos : 0 < lam := PathSample.logNorm_pos _ _ _
  have hS_lim_le : ∀ᶠ k in atTop,
      (cellRegimeFloor (θ .swTargetCells) (2 ^ k) : ℝ) / (2 ^ k : ℝ) ≤ 2 := by
    filter_upwards [(tendsto_order.mp hsw).2 2 (by norm_num)] with k hk
    have hp0 : 0 ≤ pausedPath (θ .swTargetCells) ((2 ^ k : ℕ) : ℝ) :=
      pausedPath_zero _ ▸ pausedPath_monotone _ (Nat.cast_nonneg _)
    have hfl : (cellRegimeFloor (θ .swTargetCells) (2 ^ k) : ℝ)
        ≤ pausedPath (θ .swTargetCells) ((2 ^ k : ℕ) : ℝ) := Nat.floor_le hp0
    exact (div_le_div_of_nonneg_right hfl (by positivity)).trans hk.le
  have hY_lim_le : ∀ᶠ k in atTop,
      (∑ j ∈ Finset.range (2 ^ k),
          cellTargetSum (fun c => θ c.1) (θ .swTargetCells) j) / (2 ^ k : ℝ)
        ≤ 4 * unifiedTargetSqMoment := by
    have h1 := (tendsto_order.mp hY).2 unifiedTargetSqMoment unifiedTargetSqMoment_pos
    filter_upwards [h1, hS_lim_le] with k hk hS
    nlinarith [unifiedTargetSqMoment_pos]
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hY_lim_le
  unfold longRun
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop (max ((2 ^ K₀ : ℝ) / lam) 1)] with T hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT)
  have hlamT_ge : (2 ^ K₀ : ℝ) ≤ lam * T :=
    (div_le_iff₀' hlam_pos).mp ((le_max_left _ _).trans hT)
  set N : ℕ := ⌈lam * T⌉₊
  have hN_ge : 2 ^ K₀ ≤ N := by
    have h1 : (2 ^ K₀ : ℝ) ≤ (N : ℝ) := hlamT_ge.trans (Nat.le_ceil _)
    exact_mod_cast h1
  set k : ℕ := Nat.log 2 N + 1
  have hk_ge : K₀ ≤ k := by
    have h1 : K₀ ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) (by
      have : 1 ≤ 2 ^ K₀ := Nat.one_le_pow _ _ (by norm_num); omega)).mpr hN_ge
    omega
  have hN_lt_2k : N < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2k_le_2N : (2 ^ k : ℝ) ≤ 2 * (N : ℝ) := by
    have h1 : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by
      have : 1 ≤ 2 ^ K₀ := Nat.one_le_pow _ _ (by norm_num); omega)
    have h2 : 2 ^ k ≤ 2 * N := by dsimp only [k]; rw [pow_succ']; omega
    exact_mod_cast h2
  have hN_le_2lamT : (N : ℝ) ≤ 2 * (lam * T) := by
    have h1 : (1 : ℝ) ≤ lam * T := by
      have : (1 : ℝ) ≤ (2 ^ K₀ : ℝ) := by exact_mod_cast Nat.one_le_pow K₀ 2 (by norm_num)
      linarith
    linarith [Nat.ceil_lt_add_one (show 0 ≤ lam * T by linarith)]
  have hT_le_2k : T ≤ (2 ^ k : ℝ) / lam := by
    rw [le_div_iff₀' hlam_pos]
    calc lam * T ≤ (N : ℝ) := Nat.le_ceil _
      _ ≤ (2 ^ k : ℝ) := by exact_mod_cast hN_lt_2k.le
  have hint_le : ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedFrames
          (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T ∂dynMeasure
      ≤ ENNReal.ofReal ((1 / lam + Δ)
          * ∑ j ∈ Finset.range (2 ^ k), cellTargetSum (fun c => θ c.1) (θ .swTargetCells) j) := by
    calc ∫⁻ ω, (Sample.buildWorld θ ω dep).accruedFrames
            (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T ∂dynMeasure
        ≤ ∫⁻ ω, (Sample.buildWorld θ ω dep).accruedFrames
            (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2))
            (((2 ^ k : ℕ) : ℝ) / lam) ∂dynMeasure := by
              refine lintegral_mono fun ω => ?_
              unfold World.accruedFrames
              refine tsum_le_tsum fun n => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact False.elim (h2 (lt_of_lt_of_le h1 (by push_cast; exact hT_le_2k)))
              · exact zero_le
              · exact le_rfl
      _ ≤ ∫⁻ _ω, ENNReal.ofReal ((1 / lam + Δ)
            * ∑ j ∈ Finset.range (2 ^ k), cellTargetSum (fun c => θ c.1) (θ .swTargetCells) j)
            ∂dynMeasure := lintegral_mono fun ω => det_accruedFrames_targetSq_le dep θ ω (2 ^ k)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  calc (∫⁻ ω, (Sample.buildWorld θ ω dep).accruedFrames
          (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T ∂dynMeasure)
        / ENNReal.ofReal T
      ≤ ENNReal.ofReal ((1 / lam + Δ)
          * ∑ j ∈ Finset.range (2 ^ k), cellTargetSum (fun c => θ c.1) (θ .swTargetCells) j)
        / ENNReal.ofReal T := ENNReal.div_le_div_right hint_le _
    _ = ENNReal.ofReal (((1 / lam + Δ)
          * ∑ j ∈ Finset.range (2 ^ k), cellTargetSum (fun c => θ c.1) (θ .swTargetCells) j)
          / T) := (ENNReal.ofReal_div_of_pos hT_pos).symm
    _ ≤ ENNReal.ofReal (16 * unifiedTargetSqMoment * (1 + lam * Δ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hYk := hK₀ k hk_ge
          have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
          have hY_bd : ∑ j ∈ Finset.range (2 ^ k),
                cellTargetSum (fun c => θ c.1) (θ .swTargetCells) j
              ≤ 4 * unifiedTargetSqMoment * (2 ^ k : ℝ) := (div_le_iff₀ h2k_pos).mp hYk
          have h2k_4lamT : (2 ^ k : ℝ) ≤ 4 * (lam * T) := by linarith
          have hnum : (1 / lam + Δ)
                * ∑ j ∈ Finset.range (2 ^ k), cellTargetSum (fun c => θ c.1) (θ .swTargetCells) j
              ≤ (1 / lam + Δ) * (4 * unifiedTargetSqMoment * (4 * (lam * T))) := by
            refine mul_le_mul_of_nonneg_left (hY_bd.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left h2k_4lamT (by linarith [unifiedTargetSqMoment_pos])
          have hnum_eq : (1 / lam + Δ) * (4 * unifiedTargetSqMoment * (4 * (lam * T)))
              = (16 * unifiedTargetSqMoment * (1 + lam * Δ)) * T := by
            field_simp [hlam_pos.ne']; ring
          rw [div_le_iff₀ hT_pos, ← hnum_eq]
          exact hnum

end CondTargetSqLaw

section CondCeiling

variable [DecidableEq H]

private theorem measurable_cond_accruedOutputs_one (dep : Deployment H R) (θ : HyperSpace H R)
    (T : Time) :
    Measurable fun ω : DynSpace H R =>
      (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
  have hm_all : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
    unfold World.accruedOutputs
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    exact measurable_tsum_ennreal fun k =>
      Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
        measurable_const) measurable_const measurable_const
  change Measurable ((fun p : UnifiedSpace H R =>
    (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T) ∘ fun ω => (θ, ω))
  exact hm_all.comp (measurable_const.prodMk measurable_id)

private theorem measurable_cond_accruedFrames_targetSq (dep : Deployment H R) (θ : HyperSpace H R)
    (T : Time) :
    Measurable fun ω : DynSpace H R =>
      (Sample.buildWorld θ ω dep).accruedFrames
        (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T := by
  have hm_all : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T := by
    unfold World.accruedFrames
    refine measurable_tsum_ennreal fun n => ?_
    refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).capture n)
      measurable_const) ?_ measurable_const
    exact (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.mul
      ((((unifiedWorld_measurableWorld dep).capture (n + 1)).sub
        ((unifiedWorld_measurableWorld dep).capture n)).ennreal_ofReal)
  change Measurable ((fun p : UnifiedSpace H R =>
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T) ∘ fun ω => (θ, ω))
  exact hm_all.comp (measurable_const.prodMk measurable_id)

private theorem cond_accruedCost_pointwise_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime)
    (ermWindow : ℕ) (θ : HyperSpace H R) (ω : DynSpace H R) {T : Time} (hT_nn : 0 ≤ T) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    let rOut := dep.rate * Real.exp maxClockLogRate
    let fSpan := ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
    let C0 := ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate))
    let B0 := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
      + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
      + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)
    let B1 := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
    let B2 := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
      + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
      + (c.discontinuities : ℝ≥0∞)
    let B4 := (c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)
    (Sample.buildWorld θ ω dep).accruedCost
        (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T
      ≤ B0 * fSpan
        + B1 * (Sample.buildWorld θ ω dep).accruedFrames
            (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T
        + B2 * (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + B4 := by
  intro σ L rOut fSpan C0 B0 B1 B2 B4
  set p : UnifiedSpace H R := (θ, ω)
  set w := unifiedWorld dep p
  set plays := σ.plays w lookahead
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  unfold World.accruedCost
  have hsync : w.accruedFrames (w.syncCost plays) T ≤ ENNReal.ofReal ((2 * L) ^ 2) * fSpan := by
    unfold World.accruedFrames
    calc (∑' n, if w.source.capture n < T then
            w.syncCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        ≤ ∑' n, ENNReal.ofReal ((2 * L) ^ 2)
            * (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
            refine tsum_le_tsum fun n => ?_
            split_ifs
            · gcongr; exact unifiedSolution_syncCost_le dep lookahead c u ha.le ermWindow p n
            · simp
      _ = ENNReal.ofReal ((2 * L) ^ 2) * (∑' n, if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((2 * L) ^ 2) * fSpan := by
            gcongr; exact unifiedWorld_frameSpan_le dep p T
  have hlat : w.accruedFrames (w.latencyCost plays) T ≤ ENNReal.ofReal L * fSpan := by
    unfold World.accruedFrames
    calc (∑' n, if w.source.capture n < T then
            w.latencyCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        ≤ ∑' n, ENNReal.ofReal L * (if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
            refine tsum_le_tsum fun n => ?_
            split_ifs
            · gcongr; exact unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow p n
            · simp
      _ = ENNReal.ofReal L * (∑' n, if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal L * fSpan := by gcongr; exact unifiedWorld_frameSpan_le dep p T
  have htrk : w.accruedFrames (w.trackingCost plays) T
      ≤ ENNReal.ofReal (2 * L ^ 2) * fSpan
        + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T := by
    unfold World.accruedFrames
    calc (∑' n, if w.source.capture n < T then
            w.trackingCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        ≤ ∑' n, (ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal 2 * (if w.source.capture n < T then
              ENNReal.ofReal ((w.target n) ^ 2)
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) := by
            refine tsum_le_tsum fun n => ?_
            split_ifs
            · calc w.trackingCost plays n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                  ≤ (ENNReal.ofReal (2 * L ^ 2)
                      + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2))
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                      gcongr
                      exact unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow p n
                _ = _ := by rw [add_mul, mul_assoc]
            · simp
      _ = ENNReal.ofReal (2 * L ^ 2) * (∑' n, if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal 2 * (∑' n, if w.source.capture n < T then
              ENNReal.ofReal ((w.target n) ^ 2)
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
            rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
  have hrough : w.accruedOutputs (w.roughnessCost plays) T
      ≤ ENNReal.ofReal (unifiedRoughCap dep u) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
    unfold World.accruedOutputs
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (unifiedRoughCap dep u)), mul_assoc]
    gcongr; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k => ?_
    split_ifs
    · rw [mul_one]
      exact unifiedWorld_roughnessCost_le_const dep p hu0 hu1
        (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
        (fun r' k' x' hx' => codedSolution_plays_nonneg σ w lookahead r' k' hx') r k
    · simp
  have hmuted_le_one :
      w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
      ≤ w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
    unfold World.accruedOutputs; gcongr with r _ k; dsimp only; split_ifs <;> simp
  have hmiss : w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
          * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + C0 := by
    refine (unifiedSolution_accruedOutputs_missed_le dep lookahead c hu0 hu1 ha.le ermWindow p
      hT_nn).trans ?_
    have hsum_coeff : ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u) + ENNReal.ofReal 4
        = ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u) := by
      rw [← ENNReal.ofReal_add (by linarith) (by norm_num)]; congr 1; ring
    calc ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          + ENNReal.ofReal 4
            * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + C0
        ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          + ENNReal.ofReal 4 * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + C0 := by gcongr
      _ = (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u) + ENNReal.ofReal 4)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + C0 := by rw [add_mul]
      _ = _ := by rw [hsum_coeff]
  have hdisc : w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
      ≤ w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 1 :=
    (unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 adaptTime ermWindow p
      hT_nn).trans (add_le_add hmuted_le_one le_rfl)
  calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
        + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
        + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        + (c.discontinuities : ℝ≥0∞)
            * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
      ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2) * fSpan)
        + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L * fSpan)
        + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2) * fSpan
            + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T)
        + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
        + (c.missed : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + C0)
        + (c.discontinuities : ℝ≥0∞)
            * (w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 1) := by gcongr
    _ = _ := by
          have hw_eq : w = Sample.buildWorld θ ω dep := rfl
          rw [hw_eq]
          dsimp only [B0, B1, B2, B4]; ring

private theorem cond_longRun_outputs_le (dep : Deployment H R) (θ : HyperSpace H R) :
    longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂dynMeasure)
      ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) := by
  set rOut := dep.rate * Real.exp maxClockLogRate
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hmono : Monotone fun T : Time => ∫⁻ ω : DynSpace H R,
      (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂dynMeasure :=
    fun T₁ T₂ h12 => lintegral_mono fun ω => by
      unfold World.accruedOutputs; gcongr with r _ k
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (lt_of_lt_of_le h1 h12))
      · exact zero_le
      · exact le_rfl
  refine longRun_le_of_nat_bound hmono (C := ENNReal.ofReal (11 * rOut + 1)) ENNReal.ofReal_ne_top
    fun N => ?_
  by_cases hR : R = 0
  · subst hR; simp [World.accruedOutputs]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hT_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    calc ∫⁻ ω, (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) ((N : ℝ) + 1)
            ∂dynMeasure
        ≤ ∫⁻ ω, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
            ∂dynMeasure := lintegral_mono fun ω => by
              unfold World.accruedOutputs; gcongr with r _
              exact unifiedWorld_outCount_le dep (θ, ω) r hT_nn
      _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
            ∂dynMeasure := by
              rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
                lintegral_finsetSum _ fun r _ => by
                  change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                    + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
                  fun_prop]
      _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
            (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
              gcongr with r _
              have hrew : ∀ ω : DynSpace H R,
                  ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                    + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                  = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                    + ENNReal.ofReal rOut * ENNReal.ofReal
                      (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := fun ω =>
                by
                  have h1 : rOut * (((N : ℝ) + 1)
                        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
                      = rOut * (N : ℝ) + (rOut + 1)
                        + rOut
                          * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by
                    ring
                  rw [h1,
                    ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
                    ENNReal.ofReal_add (by positivity) (by linarith),
                    ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn,
                    ENNReal.ofReal_natCast]
              simp_rw [hrew]
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                    + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                      (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
                      ∂dynMeasure
                  ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                    + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                      gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
                _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                      rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                        ← ENNReal.ofReal_add (by linarith) (by linarith)]
                      congr 2; ring
      _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]

/-- **Unconditional per-hyperparameter (`dynMeasure`) finite cost ceiling for `unifiedSolution`
on `UnifiedWorld`:** for `hyperMeasure`-a.e. `θ : HyperSpace H R`, `unifiedSolution`'s conditional
`avgExpectedCost` under `dynMeasure` is at most `unifiedCondCeiling ... θ < ⊤`. -/
theorem unifiedSolution_cond_avgExpectedCost_le_ae (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime)
    (ermWindow : ℕ) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
      (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
          dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
        ≤ unifiedCondCeiling dep lookahead c u adaptTime ermWindow θ := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hmiss_coeff_nn : 0 ≤ Real.exp (2 * maxClockLogRate) + 3 + u := by linarith
  have hrough_nn : 0 ≤ unifiedRoughCap dep u := by
    unfold unifiedRoughCap
    exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le
  set C0 : ℝ≥0∞ := ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate))
  set B0 : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)
  set B1 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set B2 : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
    + (c.discontinuities : ℝ≥0∞)
  set B4 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)
  have hB0_top : B0 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB1_top : B1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB2_top : B2 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩, ENNReal.coe_ne_top⟩
  have hB4_top : B4 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
  set fSpan : Time → ℝ≥0∞ := fun T => ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
  have hspan_lr : longRun fSpan ≤ 1 := by
    refine longRun_le_of_nat_bound (fun _ _ h => ENNReal.ofReal_le_ofReal (by linarith))
      (C := ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate)) ENNReal.ofReal_ne_top
      fun N => ?_
    have h1 : (N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate
        = (N : ℝ) + (1 + Real.exp maxClockLogRate / dep.rate) := by ring
    have h2 : 0 ≤ 1 + Real.exp maxClockLogRate / dep.rate := by
      have : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
        div_nonneg (Real.exp_pos _).le dep.rate_pos.le
      linarith
    rw [h1, ENNReal.ofReal_add (Nat.cast_nonneg _) h2, ENNReal.ofReal_natCast, one_mul]
  have hconst_zero : longRun (fun _ => B4) = 0 :=
    le_antisymm (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) hB4_top fun _ => by simp) zero_le
  filter_upwards [ae_longRun_targetSq_le dep] with θ htgt_lr
  set fOut : Time → ℝ≥0∞ := fun T => ∫⁻ ω : DynSpace H R,
    (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂dynMeasure
  set fTgt : Time → ℝ≥0∞ := fun T => ∫⁻ ω : DynSpace H R,
    (Sample.buildWorld θ ω dep).accruedFrames
      (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T ∂dynMeasure
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedCost
          (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T ∂dynMeasure
      ≤ B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B4 := fun T hT_nn => by
    have hm_tgt := measurable_cond_accruedFrames_targetSq dep θ T
    have hm01 : Measurable fun ω : DynSpace H R =>
        B0 * fSpan T + B1 * (Sample.buildWorld θ ω dep).accruedFrames
          (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T :=
      measurable_const.add (measurable_const.mul hm_tgt)
    calc ∫⁻ ω, (Sample.buildWorld θ ω dep).accruedCost
            (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T ∂dynMeasure
        ≤ ∫⁻ ω, ((B0 * fSpan T + B1 * (Sample.buildWorld θ ω dep).accruedFrames
              (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T)
            + B2 * (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + B4)
            ∂dynMeasure := lintegral_mono fun ω =>
              cond_accruedCost_pointwise_le dep lookahead c hu0 hu1 ha ermWindow θ ω hT_nn
      _ = B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B4 := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_left hm01, lintegral_add_left measurable_const,
              lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ hB1_top, lintegral_const_mul' _ _ hB2_top]
  have havg_le : σ.avgExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B4) := by
    unfold CodedSolution.avgExpectedCost longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  calc σ.avgExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B4) := havg_le
    _ ≤ longRun (fun T => B0 * fSpan T) + longRun (fun T => B1 * fTgt T)
          + longRun (fun T => B2 * fOut T) + longRun (fun _ => B4) := by
          have h1 := longRun_add_le
            (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T) (fun _ => B4)
          have h2 := longRun_add_le (fun T => B0 * fSpan T + B1 * fTgt T) (fun T => B2 * fOut T)
          have h3 := longRun_add_le (fun T => B0 * fSpan T) (fun T => B1 * fTgt T)
          exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
    _ ≤ B0 * longRun fSpan + B1 * longRun fTgt + B2 * longRun fOut + 0 := by
          rw [hconst_zero]
          gcongr
          · exact longRun_const_mul_le hB0_top fSpan
          · exact longRun_const_mul_le hB1_top fTgt
          · exact longRun_const_mul_le hB2_top fOut
    _ ≤ B0 * 1 + B1 * ENNReal.ofReal (16 * unifiedTargetSqMoment
          * (1 + PathSample.targetSwRate (extractHyper θ)
            * (Real.exp maxClockLogRate / dep.rate)))
        + B2 * ENNReal.ofReal rOut + 0 := by
          gcongr
          exact cond_longRun_outputs_le dep θ
    _ = unifiedCondCeiling dep lookahead c u adaptTime ermWindow θ := by
          unfold unifiedCondCeiling
          dsimp only [B0, B1, B2, L, rOut]
          rw [mul_one, add_zero, ENNReal.ofReal_mul hrough_nn, ENNReal.ofReal_mul hmiss_coeff_nn]
          ring

/-- **Unconditional per-hyperparameter conditional optimality (`UnifiedConditionalOptimalWithin`)
of `unifiedSolution` on `UnifiedWorld`:** holds for **every** measurable slice `S : Set (HyperSpace
H R)` (including `Set.univ`, `wiredLanSlice`, `hybridSlice`, `wifiSlice`, and `congestedWifiSlice`),
with explicit finite gap `unifiedCondCeiling ... θ < ⊤` for `hyperMeasure`-a.e. `θ`. -/
theorem unifiedSolution_unifiedConditionalOptimalWithin [Fintype H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 < adaptTime) (ermWindow : ℕ) (S : Set (HyperSpace H R)) :
    UnifiedConditionalOptimalWithin dep lookahead c u S
      (unifiedCondCeiling dep lookahead c u adaptTime ermWindow)
      (unifiedSolution dep lookahead c u adaptTime ermWindow) :=
  unifiedConditionalOptimalWithin_of_bounds dep lookahead c u
    (unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow)
    ((unifiedSolution_cond_avgExpectedCost_le_ae dep lookahead c hu0 hu1 ha ermWindow).mono
      fun _ h _ => h)
    (fun _ _ _ => Eventually.of_forall fun _ _ => zero_le)
    (fun _ _ => by simp)

/-- Sharp conditional-on-`θ` mute-rate-parameterized cost ceiling on `UnifiedWorld`. -/
def unifiedCondSharpCeiling (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (θ : HyperSpace H R) (μ : ℝ) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  let tgtLim := 16 * unifiedTargetSqMoment
    * (1 + PathSample.targetSwRate (extractHyper θ) * (Real.exp maxClockLogRate / dep.rate))
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞)
        * (ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal tgtLim)
    + (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u * rOut)
    + (c.missed : ℝ≥0∞)
        * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut)
          + ENNReal.ofReal 4 * ENNReal.ofReal (μ * rOut))
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal (μ * rOut)

omit [DecidableEq H] in
theorem unifiedCondSharpCeiling_lt_top (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (θ : HyperSpace H R) (μ : ℝ) :
    unifiedCondSharpCeiling dep lookahead c u adaptTime ermWindow θ μ < ⊤ := by
  unfold unifiedCondSharpCeiling
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

private theorem cond_accruedCost_sharp_pointwise_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime)
    (ermWindow : ℕ) (θ : HyperSpace H R) (ω : DynSpace H R) {T : Time} (hT_nn : 0 ≤ T) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    let rOut := dep.rate * Real.exp maxClockLogRate
    let fSpan := ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
    let C0 := ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate))
    let B0 := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
      + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
      + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)
    let B1 := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
    let B2 := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
      + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
    let B3 := (c.missed : ℝ≥0∞) * ENNReal.ofReal 4 + (c.discontinuities : ℝ≥0∞)
    let B4 := (c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)
    (Sample.buildWorld θ ω dep).accruedCost
        (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T
      ≤ B0 * fSpan
        + B1 * (Sample.buildWorld θ ω dep).accruedFrames
            (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T
        + B2 * (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        + B3 * (Sample.buildWorld θ ω dep).accruedOutputs
            (fun r k => if σ.plays (Sample.buildWorld θ ω dep) lookahead r k = none
              then (1 : ℝ≥0∞) else 0) T
        + B4 := by
  intro σ L rOut fSpan C0 B0 B1 B2 B3 B4
  set p : UnifiedSpace H R := (θ, ω)
  set w := unifiedWorld dep p
  set plays := σ.plays w lookahead
  unfold World.accruedCost
  have hsync : w.accruedFrames (w.syncCost plays) T ≤ ENNReal.ofReal ((2 * L) ^ 2) * fSpan := by
    unfold World.accruedFrames
    calc (∑' n, if w.source.capture n < T then
            w.syncCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        ≤ ∑' n, ENNReal.ofReal ((2 * L) ^ 2)
            * (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
            refine tsum_le_tsum fun n => ?_
            split_ifs
            · gcongr; exact unifiedSolution_syncCost_le dep lookahead c u ha.le ermWindow p n
            · simp
      _ = ENNReal.ofReal ((2 * L) ^ 2) * (∑' n, if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((2 * L) ^ 2) * fSpan := by
            gcongr; exact unifiedWorld_frameSpan_le dep p T
  have hlat : w.accruedFrames (w.latencyCost plays) T ≤ ENNReal.ofReal L * fSpan := by
    unfold World.accruedFrames
    calc (∑' n, if w.source.capture n < T then
            w.latencyCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        ≤ ∑' n, ENNReal.ofReal L * (if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
            refine tsum_le_tsum fun n => ?_
            split_ifs
            · gcongr; exact unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow p n
            · simp
      _ = ENNReal.ofReal L * (∑' n, if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal L * fSpan := by gcongr; exact unifiedWorld_frameSpan_le dep p T
  have htrk : w.accruedFrames (w.trackingCost plays) T
      ≤ ENNReal.ofReal (2 * L ^ 2) * fSpan
        + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T := by
    unfold World.accruedFrames
    calc (∑' n, if w.source.capture n < T then
            w.trackingCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        ≤ ∑' n, (ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal 2 * (if w.source.capture n < T then
              ENNReal.ofReal ((w.target n) ^ 2)
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) := by
            refine tsum_le_tsum fun n => ?_
            split_ifs
            · calc w.trackingCost plays n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                  ≤ (ENNReal.ofReal (2 * L ^ 2)
                      + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2))
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                      gcongr
                      exact unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow p n
                _ = _ := by rw [add_mul, mul_assoc]
            · simp
      _ = ENNReal.ofReal (2 * L ^ 2) * (∑' n, if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal 2 * (∑' n, if w.source.capture n < T then
              ENNReal.ofReal ((w.target n) ^ 2)
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
            rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
  have hrough : w.accruedOutputs (w.roughnessCost plays) T
      ≤ ENNReal.ofReal (unifiedRoughCap dep u) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
    unfold World.accruedOutputs
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (unifiedRoughCap dep u)), mul_assoc]
    gcongr; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k => ?_
    split_ifs
    · rw [mul_one]
      exact unifiedWorld_roughnessCost_le_const dep p hu0 hu1
        (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
        (fun r' k' x' hx' => codedSolution_plays_nonneg σ w lookahead r' k' hx') r k
    · simp
  have hmiss := unifiedSolution_accruedOutputs_missed_le dep lookahead c hu0 hu1 ha.le ermWindow p
    hT_nn
  have hdisc := unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 adaptTime ermWindow p
    hT_nn
  calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
        + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
        + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        + (c.discontinuities : ℝ≥0∞)
            * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
      ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2) * fSpan)
        + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L * fSpan)
        + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2) * fSpan
            + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T)
        + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
        + (c.missed : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal 4
              * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + C0)
        + (c.discontinuities : ℝ≥0∞)
            * (w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 1) :=
          by gcongr
    _ = _ := by
          have hw_eq : w = Sample.buildWorld θ ω dep := rfl
          have hpl_eq : plays = σ.plays (Sample.buildWorld θ ω dep) lookahead := rfl
          rw [hw_eq, hpl_eq]
          dsimp only [B0, B1, B2, B3, B4]; ring

/-- **Sharp conditional-on-`θ` mute-rate cost ceiling for `unifiedSolution` on `UnifiedWorld`:**
given any proved conditional mute-rate bound `μ : HyperSpace H R → ℝ` on a slice `S`, upgrades
`ae_longRun_targetSq_le` into `σ.avgExpectedCost dynMeasure ... ≤ unifiedCondSharpCeiling ... θ
(μ θ)` for `hyperMeasure`-a.e. `θ ∈ S`. -/
theorem unifiedSolution_cond_avgExpectedCost_le_of_muteRate_ae (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 < adaptTime) (ermWindow : ℕ) (S : Set (HyperSpace H R)) (μ : HyperSpace H R → ℝ)
    (hmute : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (Sample.buildWorld θ ω dep) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂dynMeasure)
      ≤ ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate))) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
          dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
        ≤ unifiedCondSharpCeiling dep lookahead c u adaptTime ermWindow θ (μ θ) := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hα_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 + u := by linarith
  have hrough_nn : 0 ≤ unifiedRoughCap dep u := by
    unfold unifiedRoughCap
    exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le
  set C0 : ℝ≥0∞ := ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate))
  set B0 : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)
  set B1 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set B2 : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
  set B3 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal 4 + (c.discontinuities : ℝ≥0∞)
  set B4 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)
  have hB0_top : B0 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB1_top : B1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB2_top : B2 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB3_top : B3 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
  have hB4_top : B4 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
  set fSpan : Time → ℝ≥0∞ := fun T => ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
  have hspan_lr : longRun fSpan ≤ 1 := by
    refine longRun_le_of_nat_bound (fun _ _ h => ENNReal.ofReal_le_ofReal (by linarith))
      (C := ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate)) ENNReal.ofReal_ne_top
      fun N => ?_
    have h1 : (N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate
        = (N : ℝ) + (1 + Real.exp maxClockLogRate / dep.rate) := by ring
    have h2 : 0 ≤ 1 + Real.exp maxClockLogRate / dep.rate := by
      have : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
        div_nonneg (Real.exp_pos _).le dep.rate_pos.le
      linarith
    rw [h1, ENNReal.ofReal_add (Nat.cast_nonneg _) h2, ENNReal.ofReal_natCast, one_mul]
  have hconst_zero : longRun (fun _ => B4) = 0 :=
    le_antisymm (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) hB4_top fun _ => by simp) zero_le
  filter_upwards [ae_longRun_targetSq_le dep, hmute] with θ htgt_lr hmute_θ hS
  have hmute_le := hmute_θ hS
  set fOut : Time → ℝ≥0∞ := fun T => ∫⁻ ω : DynSpace H R,
    (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂dynMeasure
  set fTgt : Time → ℝ≥0∞ := fun T => ∫⁻ ω : DynSpace H R,
    (Sample.buildWorld θ ω dep).accruedFrames
      (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T ∂dynMeasure
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ ω : DynSpace H R,
    (Sample.buildWorld θ ω dep).accruedOutputs
      (fun r k => if σ.plays (Sample.buildWorld θ ω dep) lookahead r k = none
        then (1 : ℝ≥0∞) else 0) T ∂dynMeasure
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedCost
          (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T ∂dynMeasure
      ≤ B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4 := fun T hT_nn => by
    have hm_tgt := measurable_cond_accruedFrames_targetSq dep θ T
    have hm_out := measurable_cond_accruedOutputs_one dep θ T
    have hm01 : Measurable fun ω : DynSpace H R =>
        B0 * fSpan T + B1 * (Sample.buildWorld θ ω dep).accruedFrames
          (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T :=
      measurable_const.add (measurable_const.mul hm_tgt)
    have hm012 : Measurable fun ω : DynSpace H R =>
        (B0 * fSpan T + B1 * (Sample.buildWorld θ ω dep).accruedFrames
            (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T)
          + B2 * (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T :=
      hm01.add (measurable_const.mul hm_out)
    calc ∫⁻ ω, (Sample.buildWorld θ ω dep).accruedCost
            (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T ∂dynMeasure
        ≤ ∫⁻ ω, (((B0 * fSpan T + B1 * (Sample.buildWorld θ ω dep).accruedFrames
              (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T)
            + B2 * (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + B3 * (Sample.buildWorld θ ω dep).accruedOutputs
              (fun r k => if σ.plays (Sample.buildWorld θ ω dep) lookahead r k = none
                then (1 : ℝ≥0∞) else 0) T + B4)
            ∂dynMeasure := lintegral_mono fun ω =>
              cond_accruedCost_sharp_pointwise_le dep lookahead c hu0 hu1 ha ermWindow θ ω hT_nn
      _ = B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4 := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_left hm012, lintegral_add_left hm01,
              lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ hB1_top, lintegral_const_mul' _ _ hB2_top,
              lintegral_const_mul' _ _ hB3_top]
  have havg_le : σ.avgExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4) := by
    unfold CodedSolution.avgExpectedCost longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  calc σ.avgExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4) := havg_le
    _ ≤ longRun (fun T => B0 * fSpan T) + longRun (fun T => B1 * fTgt T)
          + longRun (fun T => B2 * fOut T) + longRun (fun T => B3 * fMute T)
          + longRun (fun _ => B4) := by
          have h1 := longRun_add_le
            (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T) (fun _ => B4)
          have h2 := longRun_add_le
            (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T) (fun T => B3 * fMute T)
          have h3 := longRun_add_le (fun T => B0 * fSpan T + B1 * fTgt T) (fun T => B2 * fOut T)
          have h4 := longRun_add_le (fun T => B0 * fSpan T) (fun T => B1 * fTgt T)
          exact h1.trans (add_le_add
            (h2.trans (add_le_add (h3.trans (add_le_add h4 le_rfl)) le_rfl)) le_rfl)
    _ ≤ B0 * longRun fSpan + B1 * longRun fTgt + B2 * longRun fOut + B3 * longRun fMute + 0 := by
          rw [hconst_zero]
          gcongr
          · exact longRun_const_mul_le hB0_top fSpan
          · exact longRun_const_mul_le hB1_top fTgt
          · exact longRun_const_mul_le hB2_top fOut
          · exact longRun_const_mul_le hB3_top fMute
    _ ≤ B0 * 1 + B1 * ENNReal.ofReal (16 * unifiedTargetSqMoment
          * (1 + PathSample.targetSwRate (extractHyper θ)
            * (Real.exp maxClockLogRate / dep.rate)))
        + B2 * ENNReal.ofReal rOut + B3 * ENNReal.ofReal (μ θ * rOut) + 0 := by
          gcongr
          exact cond_longRun_outputs_le dep θ
    _ = unifiedCondSharpCeiling dep lookahead c u adaptTime ermWindow θ (μ θ) := by
          unfold unifiedCondSharpCeiling
          dsimp only [B0, B1, B2, B3, L, rOut]
          rw [mul_one, add_zero, ENNReal.ofReal_mul hrough_nn, ENNReal.ofReal_mul hα_nn]
          ring

/-- **Conditional-on-`θ` lower bound on `CodedSolution.silence.leastExpectedCost`** under
`dynMeasure` for EVERY `θ : HyperSpace H R` (`0 < R`). -/
theorem unified_cond_silence_leastExpectedCost_ge (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (hR : 0 < R) (θ : HyperSpace H R) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost dynMeasure
          (fun ω => Sample.buildWorld θ ω dep) lookahead c := by
  set ρ := dep.rate * Real.exp (-maxClockLogRate)
  have hρpos : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT_pos : ∀ n, 0 < T n := fun n => by positivity
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let M_ω : DynSpace H R → ℝ := fun ω =>
    Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
      fun r => max 0 (PathSample.devStartTime (extractDyn ω) (dep.device r))
  have hM_nn : ∀ ω, 0 ≤ M_ω ω := fun ω =>
    (le_max_left 0 _).trans (Finset.le_sup'
      (f := fun r => max 0 (PathSample.devStartTime (extractDyn ω) (dep.device r)))
      (Finset.mem_univ ⟨0, hR⟩))
  let obs : ℕ → DynSpace H R → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((c.missed : ℝ) * ((ρ * (T n - M_ω ω) - 1) / T n))
  have hobs_bdd : ∀ n ω, obs n ω ≤ ENNReal.ofReal ((c.missed : ℝ) * ρ) := fun n ω => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c.missed.coe_nonneg)
    rw [div_le_iff₀ (hT_pos n)]
    nlinarith [hM_nn ω, hρpos]
  have hpath : ∀ᵐ ω ∂dynMeasure, ∀ n, obs n ω
      ≤ (Sample.buildWorld θ ω dep).accruedCost
          ((CodedSolution.silence : CodedSolution H R Unit).plays
            (Sample.buildWorld θ ω dep) lookahead) c (T n) / ENNReal.ofReal (T n) + 0 := by
    refine Eventually.of_forall fun ω n => ?_
    rw [add_zero]
    have hpeq : (CodedSolution.silence : CodedSolution H R Unit).plays
        (Sample.buildWorld θ ω dep) lookahead = fun _ _ => none :=
      funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
    rw [hpeq, world_accruedCost_none_eq]
    have hacc : ENNReal.ofReal (ρ * (T n - M_ω ω) - 1)
        ≤ (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) (T n) := by
      unfold World.accruedOutputs
      have havg : (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (ρ * (T n - M_ω ω) - 1)
          = ENNReal.ofReal (ρ * (T n - M_ω ω) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R), one_mul]
      rw [← havg]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      change ENNReal.ofReal (ρ * (T n - M_ω ω) - 1)
        ≤ ∑' k : ℕ, if ((unifiedWorld dep (θ, ω)).speaker r).out k < T n then (1 : ℝ≥0∞) else 0
      rw [← speakerSampleCount_eq_tsum (p := (θ, ω)), ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := (speakerSampleCount_bounds dep (θ, ω) r (hT_pos n)).1
      have hsup : max 0 (PathSample.devStartTime (extractDyn ω) (dep.device r)) ≤ M_ω ω :=
        Finset.le_sup' (f := fun r => max 0 (PathSample.devStartTime (extractDyn ω)
          (dep.device r))) (Finset.mem_univ r)
      have : ρ * (T n - M_ω ω) ≤ Real.exp (-maxClockLogRate) * dep.rate
          * (T n - max 0 (PathSample.devStartTime (extractDyn ω) (dep.device r))) := by
        simp only [ρ]; nlinarith
      linarith
    dsimp only [obs]
    rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_div_of_pos (hT_pos n), mul_div_assoc]
    exact mul_le_mul_right (ENNReal.div_le_div_right hacc _) _
  have hobs_meas : ∀ n, Measurable (obs n) := by
    intro n
    let f_r : Fin R → DynSpace H R → ℝ := fun r ω =>
      max 0 (PathSample.devStartTime (extractDyn ω) (dep.device r))
    have hfm : ∀ r, Measurable (f_r r) := fun r =>
      measurable_const.max (measurable_const.mul
        (measurable_pi_apply (DynCoord.devStartG (dep.device r))))
    have hMm : Measurable M_ω := by
      have hfold_eq : ∀ ω, M_ω ω = Finset.univ.fold max 0 (fun r => f_r r ω) := fun ω => by
        have hge : ∀ (s : Finset (Fin R)) (r : Fin R), r ∈ s →
            f_r r ω ≤ s.fold max 0 (fun j => f_r j ω) := fun s => by
          induction s using Finset.induction_on with
          | empty => intro r hr; exact absurd hr (Finset.notMem_empty r)
          | insert a s ha ih =>
            intro r hr; rw [Finset.fold_insert ha]
            rcases Finset.mem_insert.mp hr with rfl | hrs
            · exact le_max_left _ _
            · exact (ih r hrs).trans (le_max_right _ _)
        have hle : ∀ s : Finset (Fin R), s.fold max 0 (fun j => f_r j ω) ≤ M_ω ω := fun s => by
          induction s using Finset.induction_on with
          | empty => simp only [Finset.fold_empty]; exact hM_nn ω
          | insert a s ha ih =>
            rw [Finset.fold_insert ha]
            exact max_le (Finset.le_sup' (f := fun j => f_r j ω) (Finset.mem_univ a)) ih
        exact le_antisymm (Finset.sup'_le _ _ fun r hr => hge Finset.univ r hr) (hle Finset.univ)
      have hfold_m : ∀ s : Finset (Fin R),
          Measurable fun ω : DynSpace H R => s.fold max 0 (fun j => f_r j ω) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.fold_empty]; exact measurable_const
        | insert a s ha ih =>
          have hstep : (fun ω : DynSpace H R => (insert a s).fold max 0 (fun j => f_r j ω))
              = fun ω => max (f_r a ω) (s.fold max 0 (fun j => f_r j ω)) :=
            funext fun _ => Finset.fold_insert ha
          rw [hstep]; exact (hfm a).max ih
      rw [show M_ω = fun ω => Finset.univ.fold max 0 (fun j => f_r j ω) from funext hfold_eq]
      exact hfold_m Finset.univ
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul
      (((measurable_const.mul (measurable_const.sub hMm)).sub measurable_const).div_const _))
  have hlim_pt : ∀ ω, Tendsto (fun n => obs n ω) atTop
      (𝓝 (ENNReal.ofReal ((c.missed : ℝ) * ρ))) := fun ω => by
    have hdiv : Tendsto (fun n : ℕ => (ρ * M_ω ω + 1) / T n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT_top
    have hreal : Tendsto (fun n : ℕ => (c.missed : ℝ) * (ρ - (ρ * M_ω ω + 1) / T n)) atTop
        (𝓝 ((c.missed : ℝ) * ρ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv)
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun n => ?_
    dsimp only [obs, Function.comp_apply]
    congr 2; field_simp [(hT_pos n).ne']; ring
  have hfatou : ENNReal.ofReal ((c.missed : ℝ) * ρ)
      ≤ liminf (fun n => ∫⁻ ω, obs n ω ∂dynMeasure) atTop := by
    calc ENNReal.ofReal ((c.missed : ℝ) * ρ)
        = ∫⁻ _ω : DynSpace H R, ENNReal.ofReal ((c.missed : ℝ) * ρ) ∂dynMeasure := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ ω, liminf (fun n => obs n ω) atTop ∂dynMeasure :=
          lintegral_congr fun ω => (hlim_pt ω).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, obs n ω ∂dynMeasure) atTop := lintegral_liminf_le hobs_meas
  have hls := (CodedSolution.silence : CodedSolution H R Unit).limsup_lintegral_le_leastExpectedCost
    (P := dynMeasure) (world := fun ω => Sample.buildWorld θ ω dep) (lookahead := lookahead)
    (c := c) (obs := obs) (M := ENNReal.ofReal ((c.missed : ℝ) * ρ)) (e := fun _ => 0)
    hT_top ENNReal.ofReal_ne_top hobs_bdd hpath
  rw [limsup_const, add_zero] at hls
  have hle_sup : liminf (fun n => ∫⁻ ω, obs n ω ∂dynMeasure) atTop
      ≤ limsup (fun n => ∫⁻ ω, obs n ω ∂dynMeasure) atTop :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have hrew : (c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate) = (c.missed : ℝ) * ρ := by
    simp only [ρ]; ring
  rw [hrew]
  exact hfatou.trans (hle_sup.trans hls)

/-- **Non-triviality & formal refutation of `CodedSolution.silence` for per-hyperparameter
conditional optimality (`UnifiedConditionalOptimalWithin`) on `UnifiedWorld`:**
on ANY positive-mass hyperparameter slice `S` (`0 < hyperMeasure S`), whenever `unifiedSolution`
achieves conditional sharp ceiling `U θ` satisfying `2 * U θ < silenceFloor` for a.e. `θ ∈ S`,
`unifiedSolution` satisfies `UnifiedConditionalOptimalWithin dep lookahead c u S U` while
**`CodedSolution.silence` PROVABLY FAILS** the exact same conditional optimality certificate! -/
theorem unifiedSolution_cond_nonTrivial_optimal_refutes_silence [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) (hR : 0 < R)
    (S : Set (HyperSpace H R)) (hS_pos : 0 < hyperMeasure S) (μ : HyperSpace H R → ℝ)
    (hmute : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (Sample.buildWorld θ ω dep) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂dynMeasure)
      ≤ ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate)))
    (h2lt : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      2 * unifiedCondSharpCeiling dep lookahead c u adaptTime ermWindow θ (μ θ)
        < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    let U : HyperSpace H R → ℝ≥0∞ :=
      fun θ => unifiedCondSharpCeiling dep lookahead c u adaptTime ermWindow θ (μ θ)
    UnifiedConditionalOptimalWithin dep lookahead c u S U
        (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ∧ ¬ UnifiedConditionalOptimalWithin dep lookahead c u S U
          (CodedSolution.silence : CodedSolution H R Unit) := by
  intro U
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  have hcmp := unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow
  have hU := unifiedSolution_cond_avgExpectedCost_le_of_muteRate_ae dep lookahead c hu0 hu1 ha
    ermWindow S μ hmute
  have hopt : UnifiedConditionalOptimalWithin dep lookahead c u S U σ :=
    unifiedConditionalOptimalWithin_of_bounds dep lookahead c u hcmp hU
      (fun _ _ _ => Eventually.of_forall fun _ _ => zero_le) (fun _ _ => by simp [U])
  refine ⟨hopt, fun hsil => ?_⟩
  have hle_ae := hsil.2 (Msg H R ℝ) σ hcmp
  have hcomb : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∉ S := by
    filter_upwards [hU, h2lt, hle_ae] with θ hU_θ h2lt_θ hle_θ hθS
    have hsf : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
            dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c :=
      (unified_cond_silence_leastExpectedCost_ge dep lookahead c hR θ).trans
        (CodedSolution.leastExpectedCost_le_avgExpectedCost _)
    have hσ_least : σ.leastExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep)
        lookahead c ≤ U θ :=
      (CodedSolution.leastExpectedCost_le_avgExpectedCost _).trans (hU_θ hθS)
    have h2 : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ 2 * U θ :=
      calc ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
          ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
              dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c := hsf
        _ ≤ σ.leastExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep)
              lookahead c + U θ := hle_θ hθS
        _ ≤ U θ + U θ := add_le_add hσ_least le_rfl
        _ = 2 * U θ := (two_mul (U θ)).symm
    exact not_lt_of_ge h2 (h2lt_θ hθS)
  have hS_zero : hyperMeasure S = 0 := by
    have h := ae_iff.mp hcomb
    simpa only [not_not, Set.ofPred_mem_eq] using h
  exact hS_pos.ne' hS_zero

end CondCeiling

end Unisono.Solutions.Adaptive.Unified
