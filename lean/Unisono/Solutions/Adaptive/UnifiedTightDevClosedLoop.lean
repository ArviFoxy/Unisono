-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightDevBiasSharp
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

/-!
# Closed-Loop Device `L²` Bounds (`UnifiedTightDevClosedLoop`)

Assembles the unconditional, 100%-parametric `longRun` device-timestamp `L²` bounds for
`unifiedTightSolution` over arbitrary finite deployments `Deployment H R` on top of
`UnifiedTightDevL2` and `UnifiedTightDevMoments`:

1. **Section 1 (`MinkowskiAndAccruedHelpers`):**
   - Parameter-free `ENNReal` Minkowski inequalities `lintegral_sq_add_le_sqrt_add` and
     `longRun_sq_add_le_sqrt_add` (achieving the exact optimal `(√A + √B)²` with zero magic
     Young weights),
   - Exact `accruedFrames` telescoping helpers (`longRun_accruedFrames_const_le`,
     `accruedFrames_le_sum_capBlocks`, `longRun_accruedFrames_capBlock_unif_le`).
2. **Section 2 (`CapRefKeptInvariant`):**
   - `tightHostStateAt_capRef_kept`: proves via a 3-clause induction over `cache`, `inFlight`,
     and `capRef` that every `capRef = some (b_c * capBlock, refRead, tgtLat)` ever installed on
     any host came from a kept capture block (`w.source.kept b_c = true`).
3. **Section 3 (`CaptureDeviceL2`):**
   - Step-independent, plays-independent domination `capDevErrSup dep knobs p n` of
     `|capTimeX - r_s(capture n)|` for every kept `b_c` and `x` satisfying
     `unifiedTightSolution_playTime_sub_canonical_le`,
   - Unconditional 100%-parametric `longRun` `L²` bound `unified_capDevErrSup_longRun_sq_le`
     (`fpCapDevL2Sq dep knobs`, `≈ (4.17 ms)²` at default knobs).
4. **Section 4 (`PlaybackDeviceL2`):**
   - Playback clock-slip bound `out_clockSlip_abs_le_env`,
   - Playback `devBiasEp` `longRun` bound handling arbitrary Gaussian `devStartTime r ∈ ℝ` via
     `longRun_min_linear_finite_eq_zero`,
   - Unconditional 100%-parametric `longRun` `L²` bound `unifiedTightSolution_outDev_longRun_sq_le`
     (`fpOutDevL2Sq dep knobs r`, `≈ (2.18 ms)²` at default knobs).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming
open Unisono.Spec.Processes
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (longRun_add_le longRun_const_mul_le unifiedWorld_capture_sub_bounds fp_measurable_hostRegime isHostPauseHyperCoord isHostPauseDynCoord)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Parameter-Free Minkowski & `accruedFrames` Telescoping Helpers -/

section MinkowskiAndAccruedHelpers

private theorem longRun_mono_eventually_cl {f g : Time → ℝ≥0∞}
    (h : ∀ᶠ T in atTop, f T ≤ g T) : longRun f ≤ longRun g :=
  Filter.limsup_le_limsup (h.mono fun _ hT => ENNReal.div_le_div_right hT _)

private theorem longRun_ofReal_linear_add_const_le_cl (a b : ℝ) :
    longRun (fun T : Time => ENNReal.ofReal (a * T + b)) ≤ ENNReal.ofReal a := by
  by_cases ha : 0 ≤ a
  · unfold longRun
    have htend : Tendsto (fun T : Time => ENNReal.ofReal (a * T + b) / ENNReal.ofReal T)
        atTop (𝓝 (ENNReal.ofReal a)) := by
      have hreal : Tendsto (fun T : Time => a + b / T) atTop (𝓝 (a + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))
      rw [add_zero] at hreal
      have hcont : Tendsto (fun T : Time => ENNReal.ofReal (a + b / T))
          atTop (𝓝 (ENNReal.ofReal a)) :=
        (ENNReal.continuous_ofReal.tendsto a).comp hreal
      refine hcont.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      rw [← ENNReal.ofReal_div_of_pos hT]
      congr 1; field_simp [hT.ne']
    exact le_of_eq htend.limsup_eq
  · have ha_neg : a < 0 := lt_of_not_ge ha
    have h0 : ∀ᶠ T : Time in atTop, ENNReal.ofReal (a * T + b) = 0 := by
      filter_upwards [Filter.eventually_gt_atTop (max 0 (b / (-a)))] with T hT
      have hpos_na : 0 < -a := neg_pos.mpr ha_neg
      have h1 : b / (-a) < T := lt_of_le_of_lt (le_max_right _ _) hT
      have h2 : b < T * (-a) := (div_lt_iff₀ hpos_na).mp h1
      have h3 : T * (-a) = -(a * T) := by ring
      rw [h3] at h2
      have h4 : a * T + b < 0 := by linarith
      exact ENNReal.ofReal_eq_zero.mpr h4.le
    have hlr0 : longRun (fun T : Time => ENNReal.ofReal (a * T + b)) ≤ 0 := by
      unfold longRun
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [h0] with T hT
      rw [hT, ENNReal.zero_div]
    exact hlr0.trans zero_le

private theorem sq_add_le_weighted_two {x y w : ℝ} (hw : 0 < w) :
    (x + y) ^ 2 ≤ (1 + w) * x ^ 2 + (1 + 1 / w) * y ^ 2 := by
  have h1 : 0 ≤ (Real.sqrt w * x - y / Real.sqrt w) ^ 2 := sq_nonneg _
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have h2 : (Real.sqrt w * x - y / Real.sqrt w) ^ 2
      = w * x ^ 2 - 2 * x * y + (1 / w) * y ^ 2 := by
    have hmul : Real.sqrt w * x * (y / Real.sqrt w) = x * y := by
      field_simp [hsw.ne']
    have hdiv : (y / Real.sqrt w) ^ 2 = (1 / w) * y ^ 2 := by
      rw [div_pow, hsq]; ring
    calc (Real.sqrt w * x - y / Real.sqrt w) ^ 2
        = (Real.sqrt w) ^ 2 * x ^ 2 - 2 * (Real.sqrt w * x * (y / Real.sqrt w))
            + (y / Real.sqrt w) ^ 2 := by ring
      _ = w * x ^ 2 - 2 * (x * y) + (1 / w) * y ^ 2 := by rw [hsq, hmul, hdiv]
      _ = w * x ^ 2 - 2 * x * y + (1 / w) * y ^ 2 := by ring
  linarith

private theorem ofReal_le_of_forall_pos {X : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → X ≤ ENNReal.ofReal (C + ε)) : X ≤ ENNReal.ofReal C := by
  by_contra hlt
  push Not at hlt
  cases X with
  | top =>
      have h1 := h 1 zero_lt_one
      exact (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top).ne rfl
  | coe r =>
      have hC_lt : C < (r : ℝ) := by
        by_contra hle; push Not at hle
        exact hlt.not_ge (ENNReal.ofReal_coe_nnreal.symm ▸ ENNReal.ofReal_le_ofReal hle)
      set ε : ℝ := ((r : ℝ) - C) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hbd := h ε hε
      have hle' : (r : ℝ) ≤ C + ε := by
        rw [← ENNReal.ofReal_coe_nnreal] at hbd
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hbd
      dsimp only [ε] at hle'; linarith

/-- **Parameter-free Minkowski `L²` inequality on `ENNReal` `lintegral`:**
if `∫⁻ ofReal (f^2) ≤ ofReal A` and `∫⁻ ofReal (g^2) ≤ ofReal B` (`A, B ≥ 0`), then
`∫⁻ ofReal ((f + g)^2) ≤ ofReal ((√A + √B)^2)` with zero magic weights. -/
theorem lintegral_sq_add_le_sqrt_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_m : Measurable f) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂μ ≤ ENNReal.ofReal A)
    (hg : ∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ 2) ∂μ
      ≤ ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2) := by
  have hweight : ∀ w : ℝ, 0 < w →
      ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ 2) ∂μ
        ≤ ENNReal.ofReal ((1 + w) * A + (1 + 1 / w) * B) := fun w hw => by
    have hpt : ∀ ω, ENNReal.ofReal ((f ω + g ω) ^ 2)
        ≤ ENNReal.ofReal (1 + w) * ENNReal.ofReal ((f ω) ^ 2)
          + ENNReal.ofReal (1 + 1 / w) * ENNReal.ofReal ((g ω) ^ 2) := fun ω => by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (sq_add_le_weighted_two hw)
    have hmf2 : Measurable fun ω => ENNReal.ofReal (1 + w) * ENNReal.ofReal ((f ω) ^ 2) :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp (hf_m.pow_const 2))
    calc ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ 2) ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal (1 + w) * ENNReal.ofReal ((f ω) ^ 2)
            + ENNReal.ofReal (1 + 1 / w) * ENNReal.ofReal ((g ω) ^ 2)) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (1 + w) * (∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂μ)
            + ENNReal.ofReal (1 + 1 / w) * (∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2) ∂μ) := by
            rw [lintegral_add_left hmf2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (1 + w) * ENNReal.ofReal A
            + ENNReal.ofReal (1 + 1 / w) * ENNReal.ofReal B :=
            add_le_add (mul_le_mul_of_nonneg_left hf zero_le) (mul_le_mul_of_nonneg_left hg zero_le)
      _ = ENNReal.ofReal ((1 + w) * A + (1 + 1 / w) * B) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
  by_cases hA0 : A = 0
  · subst hA0; simp only [Real.sqrt_zero, zero_add, Real.sq_sqrt hB]
    refine ofReal_le_of_forall_pos hB fun ε hε => ?_
    by_cases hB0 : B = 0
    · subst hB0
      have h1 := hweight 1 zero_lt_one
      simpa using h1.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hw : 0 < B / ε := div_pos hB_pos hε
      refine (hweight (B / ε) hw).trans (ENNReal.ofReal_le_ofReal ?_)
      have heq : (1 + B / ε) * 0 + (1 + 1 / (B / ε)) * B = B + ε := by
        field_simp [hB_pos.ne', hε.ne']; ring
      linarith
  · by_cases hB0 : B = 0
    · subst hB0; simp only [Real.sqrt_zero, add_zero, Real.sq_sqrt hA]
      have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      refine ofReal_le_of_forall_pos hA fun ε hε => ?_
      have hw : 0 < ε / A := div_pos hε hA_pos
      refine (hweight (ε / A) hw).trans (ENNReal.ofReal_le_ofReal ?_)
      have heq : (1 + ε / A) * A + (1 + 1 / (ε / A)) * 0 = A + ε := by
        field_simp [hA_pos.ne']; ring
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      set w : ℝ := Real.sqrt B / Real.sqrt A
      have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
      have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
      have hw : 0 < w := div_pos hsqB hsqA
      refine (hweight w hw).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : w * A = Real.sqrt A * Real.sqrt B := by
        dsimp only [w]
        calc (Real.sqrt B / Real.sqrt A) * A
            = (Real.sqrt B / Real.sqrt A) * (Real.sqrt A * Real.sqrt A) := by
                rw [Real.mul_self_sqrt hA]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqA.ne']
      have h2 : (1 / w) * B = Real.sqrt A * Real.sqrt B := by
        dsimp only [w]
        calc (1 / (Real.sqrt B / Real.sqrt A)) * B
            = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B * Real.sqrt B) := by
                rw [one_div_div, Real.mul_self_sqrt hB]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqB.ne']
      have h3 : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
        calc (Real.sqrt A + Real.sqrt B) ^ 2
            = Real.sqrt A ^ 2 + 2 * (Real.sqrt A * Real.sqrt B) + Real.sqrt B ^ 2 := by ring
          _ = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
      linarith

/-- **Parameter-free Minkowski `L²` inequality for `longRun` of `accruedFrames`:**
if `f, g` have `longRun` `L²` bounds `A, B ≥ 0` on `accruedFrames` (with `f` measurable at each
frame), then `f + g` has `longRun` `L²` bound `(√A + √B)²`. -/
theorem longRun_accruedFrames_sq_add_le_sqrt_add [DecidableEq H] (dep : Deployment H R)
    {f g : UnifiedSpace H R → ℕ → ℝ}
    (hf_m : ∀ n, Measurable fun p => f p n)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n) ^ 2)) T
        ∂unifiedMeasure) ≤ ENNReal.ofReal A)
    (hg : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((g p n) ^ 2)) T
        ∂unifiedMeasure) ≤ ENNReal.ofReal B) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n + g p n) ^ 2)) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2) := by
  have hm_acc : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n) ^ 2)) T := fun T => by
    unfold World.accruedFrames
    have hrew : (fun p : UnifiedSpace H R => ∑' n,
          if (unifiedWorld dep p).source.capture n < T then
            ENNReal.ofReal (f p n ^ 2)
              * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                - (unifiedWorld dep p).source.capture n)
          else 0)
        = fun p => ⨆ N : ℕ, ∑ n ∈ Finset.range N,
          if (unifiedWorld dep p).source.capture n < T then
            ENNReal.ofReal (f p n ^ 2)
              * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                - (unifiedWorld dep p).source.capture n)
          else 0 := funext fun p => ENNReal.tsum_eq_iSup_nat
    rw [hrew]
    refine Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => ?_
    have hcap := (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).capture
    exact Measurable.ite (measurableSet_lt (hcap n) measurable_const)
      ((ENNReal.measurable_ofReal.comp ((hf_m n).pow_const 2)).mul
        (ENNReal.measurable_ofReal.comp ((hcap (n + 1)).sub (hcap n))))
      measurable_const
  have hweight : ∀ w : ℝ, 0 < w →
      longRun (fun T => ∫⁻ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n + g p n) ^ 2)) T
          ∂unifiedMeasure)
        ≤ ENNReal.ofReal ((1 + w) * A + (1 + 1 / w) * B) := fun w hw => by
    have hT : ∀ T : Time,
        (∫⁻ p : UnifiedSpace H R,
            (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n + g p n) ^ 2)) T
            ∂unifiedMeasure)
          ≤ ENNReal.ofReal (1 + w) * (∫⁻ p : UnifiedSpace H R,
              (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n) ^ 2)) T
              ∂unifiedMeasure)
            + ENNReal.ofReal (1 + 1 / w) * (∫⁻ p : UnifiedSpace H R,
              (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((g p n) ^ 2)) T
              ∂unifiedMeasure) := fun T => by
      have hpt : ∀ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n + g p n) ^ 2)) T
            ≤ ENNReal.ofReal (1 + w)
                * (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n) ^ 2)) T
              + ENNReal.ofReal (1 + 1 / w)
                * (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((g p n) ^ 2)) T := fun p => by
        unfold World.accruedFrames
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_le_tsum (fun n => ?_)
        by_cases hlt : (unifiedWorld dep p).source.capture n < T
        · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt]
          rw [← mul_assoc, ← mul_assoc, ← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (sq_add_le_weighted_two hw)
        · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hlt]; simp
      refine (lintegral_mono hpt).trans_eq ?_
      have hm1 : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (1 + w)
          * (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n) ^ 2)) T :=
        measurable_const.mul (hm_acc T)
      rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    let f1 : Time → ℝ≥0∞ := fun T => ENNReal.ofReal (1 + w) * ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n) ^ 2)) T ∂unifiedMeasure
    let f2 : Time → ℝ≥0∞ := fun T => ENNReal.ofReal (1 + 1 / w) * ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((g p n) ^ 2)) T ∂unifiedMeasure
    have h1 : longRun f1 ≤ ENNReal.ofReal (1 + w) * ENNReal.ofReal A :=
      (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_of_nonneg_left hf zero_le)
    have h2 : longRun f2 ≤ ENNReal.ofReal (1 + 1 / w) * ENNReal.ofReal B :=
      (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_of_nonneg_left hg zero_le)
    have hstep := (longRun_mono_eventually_cl (Eventually.of_forall hT)).trans
      ((longRun_add_le f1 f2).trans (add_le_add h1 h2))
    refine hstep.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  by_cases hA0 : A = 0
  · subst hA0; simp only [Real.sqrt_zero, zero_add, Real.sq_sqrt hB]
    refine ofReal_le_of_forall_pos hB fun ε hε => ?_
    by_cases hB0 : B = 0
    · subst hB0
      exact (hweight 1 zero_lt_one).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      refine (hweight (B / ε) (div_pos hB_pos hε)).trans (ENNReal.ofReal_le_ofReal ?_)
      have heq : (1 + B / ε) * 0 + (1 + 1 / (B / ε)) * B = B + ε := by
        field_simp [hB_pos.ne', hε.ne']; ring
      linarith
  · by_cases hB0 : B = 0
    · subst hB0; simp only [Real.sqrt_zero, add_zero, Real.sq_sqrt hA]
      have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      refine ofReal_le_of_forall_pos hA fun ε hε => ?_
      refine (hweight (ε / A) (div_pos hε hA_pos)).trans (ENNReal.ofReal_le_ofReal ?_)
      have heq : (1 + ε / A) * A + (1 + 1 / (ε / A)) * 0 = A + ε := by
        field_simp [hA_pos.ne']; ring
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      set w : ℝ := Real.sqrt B / Real.sqrt A
      have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
      have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
      refine (hweight w (div_pos hsqB hsqA)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : w * A = Real.sqrt A * Real.sqrt B := by
        dsimp only [w]
        calc (Real.sqrt B / Real.sqrt A) * A
            = (Real.sqrt B / Real.sqrt A) * (Real.sqrt A * Real.sqrt A) := by
                rw [Real.mul_self_sqrt hA]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqA.ne']
      have h2 : (1 / w) * B = Real.sqrt A * Real.sqrt B := by
        dsimp only [w]
        calc (1 / (Real.sqrt B / Real.sqrt A)) * B
            = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B * Real.sqrt B) := by
                rw [one_div_div, Real.mul_self_sqrt hB]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqB.ne']
      have h3 : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
        calc (Real.sqrt A + Real.sqrt B) ^ 2
            = Real.sqrt A ^ 2 + 2 * (Real.sqrt A * Real.sqrt B) + Real.sqrt B ^ 2 := by ring
          _ = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
      linarith

/-- Total capture-frame duration accrued before `T` is at most `T + exp κ / rate`. -/
theorem accruedFrames_one_le [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    {T : Time} (_hT : 0 ≤ T) :
    (unifiedWorld dep p).accruedFrames (fun _ => (1 : ℝ≥0∞)) T
      ≤ ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
  set w := unifiedWorld dep p
  have hcap0 : w.source.capture 0 = 0 := by
    change PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep 0 = 0
    unfold PathSample.captureAt PathSample.devTimeOf
    simp only [Nat.cast_zero, zero_div, add_zero]
    have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep none
    have hbd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep none
    have hsurj : Function.Surjective (clockAdvance
        (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none)) :=
      clockAdvance_surjective hcont
        (clockAdvance_tendsto_atTop_of_bdd hcont hbd)
        (clockAdvance_tendsto_atBot_of_bdd hcont hbd)
    exact (clockAdvance_strictMono hcont).injective
      (clockAdvance_clockAdvanceTime hsurj _)
  have hN_bound : ∃ N : ℕ, ∀ n : ℕ, w.source.capture n < T → n < N := by
    refine ⟨Nat.ceil (Real.exp maxClockLogRate * T * dep.rate) + 1, fun n hn => ?_⟩
    have h1 := (unifiedWorld_capture_sub_bounds dep p (Nat.zero_le n)).1
    rw [hcap0, sub_zero, Nat.cast_zero, sub_zero] at h1
    have h2 : (n : ℝ) < Real.exp maxClockLogRate * T * dep.rate := by
      have h3 : (n : ℝ) / dep.rate < Real.exp maxClockLogRate * T := by
        have hm := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hn) (Real.exp_pos maxClockLogRate)
        have hcan : Real.exp maxClockLogRate * (Real.exp (-maxClockLogRate) * ((n : ℝ) / dep.rate))
            = (n : ℝ) / dep.rate := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        rwa [hcan] at hm
      rwa [div_lt_iff₀ dep.rate_pos] at h3
    have hceil : (n : ℝ) < (Nat.ceil (Real.exp maxClockLogRate * T * dep.rate) + 1 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (Real.exp maxClockLogRate * T * dep.rate)]
    exact_mod_cast hceil
  obtain ⟨N, hN⟩ := hN_bound
  unfold World.accruedFrames
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn =>
    ite_eq_right fun hlt => hn (Finset.mem_range.mpr (hN n hlt)))]
  by_cases hne : ∃ n ∈ Finset.range N, w.source.capture n < T
  · set S := (Finset.range N).filter fun n => w.source.capture n < T
    have hSne : S.Nonempty := by
      obtain ⟨n, hn, hlt⟩ := hne; exact ⟨n, Finset.mem_filter.mpr ⟨hn, hlt⟩⟩
    set m := S.max' hSne
    have hm_lt : w.source.capture m < T := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hsum_le : ∑ n ∈ Finset.range N,
          (if w.source.capture n < T then
            1 * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        ≤ ∑ n ∈ Finset.range (m + 1),
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
      have hsub : S ⊆ Finset.range (m + 1) := fun n hn =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S n hn))
      have hrew : ∑ n ∈ Finset.range N,
            (if w.source.capture n < T then
              1 * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          = ∑ n ∈ S, ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h : w.source.capture n < T
        · rw [ite_eq_left h, ite_eq_left h, one_mul]
        · rw [ite_eq_right h, ite_eq_right h]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset hsub
    refine hsum_le.trans ?_
    have htele : ∑ n ∈ Finset.range (m + 1),
          ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
        = ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture 0) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ =>
        sub_nonneg.mpr (w.source.capture_strictMono.monotone (Nat.le_succ n)))]
      congr 1; exact Finset.sum_range_sub (fun n => w.source.capture n) (m + 1)
    rw [htele, hcap0, sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have hstep := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ m)).2
    have h1 : (((m + 1 : ℕ) : ℝ) - (m : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    rw [h1, mul_one_div] at hstep
    linarith
  · push Not at hne
    have h0 : ∀ n ∈ Finset.range N,
        (if w.source.capture n < T then
          (1 : ℝ≥0∞) * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) = 0 :=
      fun n hn => ite_eq_right (not_lt.mpr (hne n hn))
    rw [Finset.sum_eq_zero h0]; exact zero_le

/-- **Factor-`1.000` `longRun` bound for frame-constant random costs `Z p`:**
`longRun (fun T => ∫⁻ p, accruedFrames (fun _ => Z p) T) ≤ ∫⁻ p, Z p`. -/
theorem longRun_accruedFrames_const_le [DecidableEq H] (dep : Deployment H R)
    {Z : UnifiedSpace H R → ℝ≥0∞} (hZ_fin : ∫⁻ p, Z p ∂unifiedMeasure ≠ ⊤) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames (fun _ => Z p) T ∂unifiedMeasure)
      ≤ ∫⁻ p : UnifiedSpace H R, Z p ∂unifiedMeasure := by
  have hEv : ∀ᶠ T : Time in atTop,
      (∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedFrames (fun _ => Z p) T ∂unifiedMeasure)
        ≤ (∫⁻ p : UnifiedSpace H R, Z p ∂unifiedMeasure)
          * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames (fun _ => Z p) T
          ≤ Z p * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := fun p => by
      have hmul : (unifiedWorld dep p).accruedFrames (fun _ => Z p) T
          = Z p * (unifiedWorld dep p).accruedFrames (fun _ => (1 : ℝ≥0∞)) T := by
        unfold World.accruedFrames
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n => ?_
        by_cases hlt : (unifiedWorld dep p).source.capture n < T
        · rw [ite_eq_left hlt, ite_eq_left hlt, one_mul]
        · rw [ite_eq_right hlt, ite_eq_right hlt, mul_zero]
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (accruedFrames_one_le dep p hT) zero_le
    refine (lintegral_mono hpt).trans_eq ?_
    simp_rw [mul_comm _ (ENNReal.ofReal _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
  refine (longRun_mono_eventually_cl hEv).trans ?_
  have hrew : (fun T : Time => (∫⁻ p : UnifiedSpace H R, Z p ∂unifiedMeasure)
        * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
      = fun T => (∫⁻ p : UnifiedSpace H R, Z p ∂unifiedMeasure)
          * ENNReal.ofReal (1 * T + Real.exp maxClockLogRate / dep.rate) := by
    funext T; simp
  rw [hrew]
  refine (longRun_const_mul_le hZ_fin _).trans ?_
  exact (mul_le_mul_of_nonneg_left (longRun_ofReal_linear_add_const_le_cl 1 _) zero_le).trans_eq
    (by rw [ENNReal.ofReal_one, mul_one])

/-- Pointwise telescoping bound for capture-block-level costs inside `accruedFrames`. -/
theorem accruedFrames_le_sum_capBlocks [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (g : ℕ → ℝ≥0∞) {T : Time} (_hT : 0 ≤ T) :
    let cfg := AlgConfig.ofDeployment dep
    let M : ℕ := Nat.ceil (Real.exp maxClockLogRate * T / cfg.blockDur) + 1
    (unifiedWorld dep p).accruedFrames (fun n => g (n / cfg.capBlock)) T
      ≤ ∑ b ∈ Finset.range M, g b * ENNReal.ofReal (Real.exp maxClockLogRate * cfg.blockDur) := by
  intro cfg M
  set w := unifiedWorld dep p
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hcb_pos : 0 < cfg.capBlock := hcb_eq ▸ dep.devBlockSize_pos none
  have hbd_pos : 0 < cfg.blockDur := by
    unfold AlgConfig.blockDur; exact div_pos (Nat.cast_pos.mpr hcb_pos) dep.rate_pos
  have hcap0 : w.source.capture 0 = 0 := by
    change PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep 0 = 0
    unfold PathSample.captureAt PathSample.devTimeOf
    simp only [Nat.cast_zero, zero_div, add_zero]
    have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep none
    have hbd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep none
    have hsurj : Function.Surjective (clockAdvance
        (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none)) :=
      clockAdvance_surjective hcont
        (clockAdvance_tendsto_atTop_of_bdd hcont hbd)
        (clockAdvance_tendsto_atBot_of_bdd hcont hbd)
    exact (clockAdvance_strictMono hcont).injective
      (clockAdvance_clockAdvanceTime hsurj _)
  have hn_lt : ∀ n : ℕ, w.source.capture n < T → n < M * cfg.capBlock := fun n hn => by
    set b := n / cfg.capBlock
    have hb_le : b * cfg.capBlock ≤ n := Nat.div_mul_le_self n cfg.capBlock
    have hcap_b : w.source.capture (b * cfg.capBlock) < T :=
      lt_of_le_of_lt (w.source.capture_strictMono.monotone hb_le) hn
    have h1 := (unifiedWorld_capture_sub_bounds dep p (Nat.zero_le (b * cfg.capBlock))).1
    rw [hcap0, sub_zero, Nat.cast_zero, sub_zero] at h1
    have hcast : ((b * cfg.capBlock : ℕ) : ℝ) / dep.rate = (b : ℝ) * cfg.blockDur := by
      unfold AlgConfig.blockDur; push_cast
      change (b : ℝ) * (cfg.capBlock : ℝ) / dep.rate = (b : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
      ring
    rw [hcast] at h1
    have hb_lt : (b : ℝ) < Real.exp maxClockLogRate * T / cfg.blockDur := by
      have hm := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hcap_b) (Real.exp_pos maxClockLogRate)
      have hcan : Real.exp maxClockLogRate * (Real.exp (-maxClockLogRate) * ((b : ℝ) * cfg.blockDur))
          = (b : ℝ) * cfg.blockDur := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      rw [hcan] at hm
      exact (lt_div_iff₀ hbd_pos).mpr hm
    have hb_ltM : b < M := by
      have : (b : ℝ) < (M : ℝ) := by
        dsimp only [M]; push_cast
        linarith [Nat.le_ceil (Real.exp maxClockLogRate * T / cfg.blockDur)]
      exact_mod_cast this
    have hmul : (b + 1) * cfg.capBlock ≤ M * cfg.capBlock := Nat.mul_le_mul_right _ hb_ltM
    have hrem : n < (b + 1) * cfg.capBlock := by
      rw [add_mul, one_mul]
      have h1 : cfg.capBlock * b + n % cfg.capBlock = n := Nat.div_add_mod n cfg.capBlock
      have h2 : n % cfg.capBlock < cfg.capBlock := Nat.mod_lt n hcb_pos
      rw [mul_comm cfg.capBlock b] at h1
      omega
    exact lt_of_lt_of_le hrem hmul
  unfold World.accruedFrames
  rw [tsum_eq_sum (s := Finset.range (M * cfg.capBlock)) (fun n hn =>
    ite_eq_right fun hlt => hn (Finset.mem_range.mpr (hn_lt n hlt)))]
  have hle_drop : ∑ n ∈ Finset.range (M * cfg.capBlock),
        (if w.source.capture n < T then
          g (n / cfg.capBlock) * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
        else 0)
      ≤ ∑ n ∈ Finset.range (M * cfg.capBlock),
          g (n / cfg.capBlock) * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
    Finset.sum_le_sum fun n _ => by split_ifs <;> simp
  refine hle_drop.trans ?_
  have hsum_blk : ∀ (K : ℕ) (f : ℕ → ℝ≥0∞),
      ∑ n ∈ Finset.range (K * cfg.capBlock), f n
        = ∑ b ∈ Finset.range K, ∑ j ∈ Finset.range cfg.capBlock, f (b * cfg.capBlock + j) := fun K f => by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
  have hgroup : ∑ n ∈ Finset.range (M * cfg.capBlock),
        g (n / cfg.capBlock) * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
      = ∑ b ∈ Finset.range M, ∑ j ∈ Finset.range cfg.capBlock,
          g b * ENNReal.ofReal (w.source.capture (b * cfg.capBlock + j + 1)
            - w.source.capture (b * cfg.capBlock + j)) := by
    rw [hsum_blk]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < cfg.capBlock := Finset.mem_range.mp hj
    have hdiv : (b * cfg.capBlock + j) / cfg.capBlock = b := by
      rw [mul_comm b cfg.capBlock, Nat.mul_add_div hcb_pos, Nat.div_eq_of_lt hj_lt, add_zero]
    rw [hdiv]
  rw [hgroup]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have htele : ∑ j ∈ Finset.range cfg.capBlock,
        ENNReal.ofReal (w.source.capture (b * cfg.capBlock + j + 1)
          - w.source.capture (b * cfg.capBlock + j))
      = ENNReal.ofReal (w.source.capture ((b + 1) * cfg.capBlock)
          - w.source.capture (b * cfg.capBlock)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      sub_nonneg.mpr (w.source.capture_strictMono.monotone (Nat.le_succ _)))]
    congr 1
    have h1 := Finset.sum_range_sub (fun j => w.source.capture (b * cfg.capBlock + j)) cfg.capBlock
    rw [add_zero, show b * cfg.capBlock + cfg.capBlock = (b + 1) * cfg.capBlock by ring] at h1
    exact h1
  rw [htele]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub := (unifiedWorld_capture_sub_bounds dep p
    (Nat.mul_le_mul_right cfg.capBlock (Nat.le_succ b))).2
  have hdiff : ((((b + 1) * cfg.capBlock : ℕ) : ℝ) - ((b * cfg.capBlock : ℕ) : ℝ)) / dep.rate
      = cfg.blockDur := by
    unfold AlgConfig.blockDur; push_cast
    change (((b : ℝ) + 1) * (cfg.capBlock : ℝ) - (b : ℝ) * (cfg.capBlock : ℝ)) / dep.rate
      = (cfg.capBlock : ℝ) / dep.rate
    ring
  rwa [hdiff] at hsub

/-- **Uniform capture-block `longRun` bound:** if `g p b` has uniform expectation `≤ C` for all
`b ≥ b₀` and finite bound `C₀` for `b < b₀`, then `longRun (accruedFrames (g (n / capBlock))) ≤
ofReal (exp (2 * κ) * C)`. -/
theorem longRun_accruedFrames_capBlock_unif_le [DecidableEq H] (dep : Deployment H R)
    {g : UnifiedSpace H R → ℕ → ℝ≥0∞} (hg_m : ∀ b, Measurable fun p => g p b)
    (b₀ : ℕ) {C C₀ : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hge : ∀ b, b₀ ≤ b → ∫⁻ p, g p b ∂unifiedMeasure ≤ ENNReal.ofReal C)
    (hlt : ∀ b, b < b₀ → ∫⁻ p, g p b ∂unifiedMeasure ≤ ENNReal.ofReal C₀) :
    let cfg := AlgConfig.ofDeployment dep
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames (fun n => g p (n / cfg.capBlock)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * C) := by
  intro cfg
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hbd_pos : 0 < cfg.blockDur := by
    unfold AlgConfig.blockDur
    exact div_pos (Nat.cast_pos.mpr (hcb_eq ▸ dep.devBlockSize_pos none)) dep.rate_pos
  have hEv : ∀ᶠ T : Time in atTop,
      (∫⁻ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedFrames (fun n => g p (n / cfg.capBlock)) T ∂unifiedMeasure)
        ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * C * T
            + Real.exp maxClockLogRate * cfg.blockDur * (2 * C + (b₀ : ℝ) * C₀)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    set M : ℕ := Nat.ceil (Real.exp maxClockLogRate * T / cfg.blockDur) + 1
    have h1 : ∫⁻ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedFrames (fun n => g p (n / cfg.capBlock)) T ∂unifiedMeasure
        ≤ ∫⁻ p : UnifiedSpace H R,
            ∑ b ∈ Finset.range M,
              g p b * ENNReal.ofReal (Real.exp maxClockLogRate * cfg.blockDur) ∂unifiedMeasure :=
      lintegral_mono fun p => accruedFrames_le_sum_capBlocks dep p (g p) hT
    refine h1.trans ?_
    have hlint_sum : ∀ (S : Finset ℕ) (F : ℕ → UnifiedSpace H R → ℝ≥0∞),
        (∀ b ∈ S, Measurable (F b)) →
        ∫⁻ p, ∑ b ∈ S, F b p ∂unifiedMeasure = ∑ b ∈ S, ∫⁻ p, F b p ∂unifiedMeasure := by
      intro S F hF
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (hF a (Finset.mem_insert_self a s)),
            ih fun b hb => hF b (Finset.mem_insert_of_mem hb)]
    rw [hlint_sum (Finset.range M)
      (fun b p => g p b * ENNReal.ofReal (Real.exp maxClockLogRate * cfg.blockDur))
      fun b _ => (hg_m b).mul measurable_const]
    have hterm : ∀ b ∈ Finset.range M,
        (∫⁻ p, g p b * ENNReal.ofReal (Real.exp maxClockLogRate * cfg.blockDur) ∂unifiedMeasure)
          ≤ (if b < b₀ then ENNReal.ofReal C₀ else ENNReal.ofReal C)
            * ENNReal.ofReal (Real.exp maxClockLogRate * cfg.blockDur) := fun b _ => by
      simp_rw [mul_comm (g _ b) _]
      rw [lintegral_const_mul _ (hg_m b), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      by_cases hb : b < b₀
      · rw [ite_eq_left hb]; exact hlt b hb
      · rw [ite_eq_right hb]; exact hge b (not_lt.mp hb)
    have hsum : ∑ b ∈ Finset.range M,
          (∫⁻ p, g p b * ENNReal.ofReal (Real.exp maxClockLogRate * cfg.blockDur) ∂unifiedMeasure)
        ≤ ((b₀ : ℝ≥0∞) * ENNReal.ofReal C₀ + (M : ℝ≥0∞) * ENNReal.ofReal C)
          * ENNReal.ofReal (Real.exp maxClockLogRate * cfg.blockDur) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      have hsp : ∀ b ∈ Finset.range M,
          (if b < b₀ then ENNReal.ofReal C₀ else ENNReal.ofReal C)
            ≤ (if b < b₀ then ENNReal.ofReal C₀ else 0) + ENNReal.ofReal C := fun b _ => by
        split_ifs <;> simp
      refine (Finset.sum_le_sum hsp).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine add_le_add ?_ le_rfl
      have hfilt : ∑ b ∈ Finset.range M, (if b < b₀ then ENNReal.ofReal C₀ else 0)
          = (((Finset.range M).filter fun b => b < b₀).card : ℝ≥0∞) * ENNReal.ofReal C₀ := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      rw [hfilt]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      have hsub : (Finset.range M).filter (fun b => b < b₀) ⊆ Finset.range b₀ := fun b hb =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range b₀)
    refine hsum.trans ?_
    rw [← ENNReal.ofReal_natCast b₀, ← ENNReal.ofReal_natCast M,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg b₀), ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM_le : (M : ℝ) ≤ Real.exp maxClockLogRate * T / cfg.blockDur + 2 := by
      dsimp only [M]; push_cast
      linarith [Nat.ceil_lt_add_one (a := Real.exp maxClockLogRate * T / cfg.blockDur)
        (div_nonneg (mul_nonneg (Real.exp_pos maxClockLogRate).le hT) hbd_pos.le)]
    have hMC : (M : ℝ) * C * (Real.exp maxClockLogRate * cfg.blockDur)
        ≤ Real.exp (2 * maxClockLogRate) * C * T + 2 * Real.exp maxClockLogRate * cfg.blockDur * C := by
      have hexp2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate = Real.exp (2 * maxClockLogRate) := by
        rw [← Real.exp_add, two_mul]
      have h1 := mul_le_mul_of_nonneg_right hM_le (by positivity : 0 ≤ C * (Real.exp maxClockLogRate * cfg.blockDur))
      have h2 : (Real.exp maxClockLogRate * T / cfg.blockDur + 2)
            * (C * (Real.exp maxClockLogRate * cfg.blockDur))
          = (Real.exp maxClockLogRate * Real.exp maxClockLogRate) * C * T
            + 2 * Real.exp maxClockLogRate * cfg.blockDur * C := by
        field_simp [hbd_pos.ne']
      rw [h2, hexp2] at h1; linarith
    linarith
  exact (longRun_mono_eventually_cl hEv).trans (longRun_ofReal_linear_add_const_le_cl _ _)

end MinkowskiAndAccruedHelpers

/-! ## Section 2: Kept-Block Invariant for `capRef` (`tightHostStateAt_capRef_kept`) -/

section CapRefKeptInvariant

variable [DecidableEq H]

private structure TightCapKeptInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (T : Time) (n : ℕ) : Prop where
  cache_kept :
    ∀ e ∈ (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).cache,
      e.2.1 = e.1 * (AlgConfig.ofDeployment dep).capBlock
      ∧ (unifiedWorld dep p).source.kept e.1 = true
      ∧ (unifiedWorld dep p).source.handed e.1 ≤ T
  inFlight_kept :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      m.origin = dep.sender →
      ∀ seq first capR tgt fr info, m.contents.1 = .audio seq first capR tgt fr info →
        first = seq * (AlgConfig.ofDeployment dep).capBlock
        ∧ (unifiedWorld dep p).source.kept seq = true
        ∧ (unifiedWorld dep p).source.handed seq ≤ T
  capRef_kept :
    ∀ h ref refRead tgt,
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).capRef
        = some (ref, refRead, tgt) →
      ∃ b_c : ℕ, ref = b_c * (AlgConfig.ofDeployment dep).capBlock
        ∧ (unifiedWorld dep p).source.kept b_c = true
        ∧ (unifiedWorld dep p).source.handed b_c ≤ T

private theorem tightCapKeptInv_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (T : Time) :
    ∀ n : ℕ, (unifiedTightSolution dep lookahead c knobs).eventTime (unifiedWorld dep p) la n ≤ T →
      TightCapKeptInv dep lookahead c knobs p la T n := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨fun e he => by
          simp [tightHostStateAt, runTightHost, runHostStep, CodedSolution.states,
            CodedState.start, State.start, AlgState.init] at he,
        fun m hm => by simp [CodedSolution.states, CodedState.start, State.start] at hm,
        fun h ref refRead tgt hcr => by
          simp [tightHostStateAt, runTightHost, runHostStep, CodedSolution.states,
            CodedState.start, State.start, AlgState.init] at hcr⟩
  | succ n ih =>
      intro hT
      have hprev := (σ.eventTime_mono w la (Nat.le_succ n)).trans hT
      specialize ih hprev
      set st := σ.states w la n
      have hring := (tightDevRings_exact_run dep lookahead c knobs p la n).1
      cases he : earliest (st.toState.key w) st.toState.due with
      | none =>
          have hst_eq : σ.states w la (n + 1) = st := by
            change st.step σ w la = st; unfold CodedState.step; rw [he]
          have hst_same : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
              = tightHostStateAt dep lookahead c knobs w la h n := fun h => by
            unfold tightHostStateAt; rw [hst_eq]
          exact ⟨fun e he => ih.cache_kept e (by rwa [hst_same dep.sender] at he),
            fun m hm => ih.inFlight_kept m (by rwa [hst_eq] at hm),
            fun h ref rr tl hcr => ih.capRef_kept h ref rr tl (by rwa [hst_same h] at hcr)⟩
      | some ev =>
          cases ev with
          | handed b =>
              have hbt : w.source.handed b ≤ T := by
                refine le_trans ?_ hprev
                unfold CodedSolution.eventTime
                rw [he]
                exact le_rfl
              have hb_mem := (earliest_spec _ _ _ he).1
              have hb_st : b = st.handedNext := by
                simp only [State.due, List.mem_append, List.mem_cons, or_false, List.mem_map,
                  List.mem_finRange, reduceCtorEq, exists_false, List.mem_range, and_false] at hb_mem
                simpa using hb_mem
              have hst_next : σ.states w la (n + 1)
                  = { st.handle σ w la dep.sender (w.source.handed b)
                        (.handed ((w.source.brings b).map fun f => (f, w.target f)) (w.source.reported b))
                      with handedNext := b + 1 } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              set frames := (w.source.brings b).map fun f => (f, w.target f)
              set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                .handed frames (w.source.reported b)
              set stS0 := tightHostStateAt dep lookahead c knobs w la dep.sender n
              have hb_eq : stS0.capCount = b := hring.trans hb_st.symm
              have hstate : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                  = if h = dep.sender then
                      (stepHost cfg tp dep.sender stS0
                        ⟨(w.clock dep.sender).read (w.source.handed b), toAlgObs obs⟩).1
                    else tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                unfold tightHostStateAt; rw [hst_next]
                exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h
                  (w.source.handed b) obs st rfl
              have hcb_eq : cfg.capBlock = dep.devBlockSize none :=
                Nat.max_eq_right (dep.devBlockSize_pos none)
              have hne_kept : frames.isEmpty = false →
                  (frames.head?.map Prod.fst).getD (b * cfg.capBlock) = b * cfg.capBlock
                  ∧ w.source.kept b = true ∧ w.source.handed b ≤ T := fun hne => by
                have hkept : w.source.kept b = true := by
                  by_contra hk'
                  have hkf : w.source.kept b = false := Bool.eq_false_iff.mpr hk'
                  simp [frames, CaptureDevice.brings, hkf] at hne
                refine ⟨?_, hkept, hbt⟩
                have hbr : w.source.brings b = List.range' (b * dep.devBlockSize none) (dep.devBlockSize none) := by
                  unfold CaptureDevice.brings CaptureDevice.block
                  rw [hkept]
                  have hsub : (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none
                      = dep.devBlockSize none := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
                  change List.range' (b * dep.devBlockSize none)
                    ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none) = _
                  rw [hsub]
                have hpos := dep.devBlockSize_pos none
                cases hsz : dep.devBlockSize none with
                | zero => omega
                | succ k =>
                    rw [hsz] at hbr
                    have hfr : frames = (b * (k + 1), w.target (b * (k + 1)))
                        :: ((List.range' (b * (k + 1) + 1) k).map fun f => (f, w.target f)) := by
                      simp only [frames, hbr, List.range'_succ, List.map_cons]
                    rw [hfr, hcb_eq, hsz]; rfl
              have hhand_st : (stepHost cfg tp dep.sender stS0
                    ⟨(w.clock dep.sender).read (w.source.handed b), toAlgObs obs⟩).1.cache
                    = (stepHanded cfg tp dep.sender stS0 ((w.clock dep.sender).read (w.source.handed b))
                        frames (w.source.reported b)).state.cache
                  ∧ (stepHost cfg tp dep.sender stS0
                    ⟨(w.clock dep.sender).read (w.source.handed b), toAlgObs obs⟩).1.capRef
                    = (stepHanded cfg tp dep.sender stS0 ((w.clock dep.sender).read (w.source.handed b))
                        frames (w.source.reported b)).state.capRef := ⟨rfl, rfl⟩
              refine ⟨?_, ?_, ?_⟩
              · intro e he'
                rw [hstate dep.sender, ite_eq_left rfl, hhand_st.1] at he'
                unfold stepHanded at he'; dsimp only at he'
                by_cases hlost : frames.isEmpty = true
                · rw [ite_eq_left hlost] at he'; exact ih.cache_kept e he'
                · have hne : frames.isEmpty = false := Bool.eq_false_iff.mpr hlost
                  rw [ite_eq_right hlost] at he'
                  rcases pushBounded_mem tp.cacheCap _ stS0.cache he' with hold | rfl
                  · exact ih.cache_kept e hold
                  · obtain ⟨hfirst, hkept⟩ := hne_kept hne
                    rw [hb_eq]
                    exact ⟨hfirst, hkept⟩
              · intro m hm hor seq first capR tgt fr info hmsg
                rw [hst_next] at hm
                rcases mem_sendAll_inFlight_exact' w dep.sender (w.source.handed b) _ _ _ hm with hold | hnew
                · exact ih.inFlight_kept m hold hor seq first capR tgt fr info hmsg
                · obtain ⟨dst, msg, cs, hmem_s, _, _, hcon, _⟩ := hnew
                  have hmsg_eq : msg = .audio seq first capR tgt fr info := by
                    have := congrArg Prod.fst hcon; dsimp only at this; exact this.symm.trans hmsg
                  have hmem_alg : ∃ sym?, (dst, msg, sym?) ∈ (stepHost cfg tp dep.sender stS0
                      ⟨(w.clock dep.sender).read (w.source.handed b), toAlgObs obs⟩).2.sends := by
                    dsimp only [σ] at hmem_s
                    rw [unifiedTightSolution_append] at hmem_s
                    simp only [AlgAction.toCodedAction, List.mem_map] at hmem_s
                    obtain ⟨⟨d', m', s'⟩, hms', heq⟩ := hmem_s
                    injection heq with hd' heq2; injection heq2 with hm' _
                    exact ⟨s', hd' ▸ hm' ▸ hms'⟩
                  obtain ⟨sym?, hsnd⟩ := hmem_alg
                  rcases stepHost_handed_sends cfg tp dep.sender stS0 _ frames (w.source.reported b) hsnd with
                    ⟨_, g, i, _, haudio⟩ | ⟨_, hctrl⟩
                  · unfold stepHanded at haudio; dsimp only at haudio
                    rw [List.mem_flatMap] at haudio
                    obtain ⟨dst', _, hmem'⟩ := haudio
                    by_cases hlost : frames.isEmpty = true
                    · simp only [hlost, ↓reduceIte, List.not_mem_nil] at hmem'
                    · have hne : frames.isEmpty = false := Bool.eq_false_iff.mpr hlost
                      simp only [hlost, Bool.false_eq_true, ↓reduceIte] at hmem'
                      obtain ⟨hfirst, hkept⟩ := hne_kept hne
                      obtain ⟨_, _, _, hsys⟩ := capturePacket hmem'
                      injection hsys with _ h2; injection h2 with h3 _
                      rw [hmsg_eq] at h3; injection h3 with hseq hfi _ _ _ _
                      rw [hseq, hfi, hb_eq]; exact ⟨hfirst, hkept⟩
                  · simp [stepHanded] at hctrl
              · intro h ref refRead tgt hcr
                rw [hstate h] at hcr
                by_cases hEq : h = dep.sender
                · subst hEq
                  rw [ite_eq_left rfl, hhand_st.2] at hcr
                  unfold stepHanded at hcr; dsimp only at hcr
                  by_cases hlost : frames.isEmpty = true
                  · rw [ite_eq_left hlost] at hcr; exact ih.capRef_kept dep.sender ref refRead tgt hcr
                  · have hne : frames.isEmpty = false := Bool.eq_false_iff.mpr hlost
                    rw [ite_eq_right hlost] at hcr
                    injection hcr with hcr'; injection hcr' with href_eq _
                    obtain ⟨hfirst, hkept⟩ := hne_kept hne
                    rw [hb_eq] at href_eq
                    exact ⟨b, href_eq.symm.trans hfirst, hkept⟩
                · rw [ite_eq_right hEq] at hcr; exact ih.capRef_kept h ref refRead tgt hcr
          | asked r b =>
              have hst_next : σ.states w la (n + 1)
                  = { st.handle σ w la (dep.host r) ((w.speaker r).asked b)
                        (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
                      with askedNext := Function.update st.askedNext r (b + 1) } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
              set stH0 := tightHostStateAt dep lookahead c knobs w la (dep.host r) n
              have hstate : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                  = if h = dep.host r then
                      (stepHost cfg tp (dep.host r) stH0
                        ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b), toAlgObs obs⟩).1
                    else tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                unfold tightHostStateAt; rw [hst_next]
                exact tightHostStateAt_handle_eq dep lookahead c knobs w la n (dep.host r) h
                  ((w.speaker r).asked b) obs st rfl
              have hask_st : (stepHost cfg tp (dep.host r) stH0
                    ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b), toAlgObs obs⟩).1.cache = stH0.cache
                  ∧ (stepHost cfg tp (dep.host r) stH0
                    ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b), toAlgObs obs⟩).1.capRef = stH0.capRef :=
                ⟨rfl, rfl⟩
              refine ⟨?_, ?_, ?_⟩
              · intro e he'
                rw [hstate dep.sender] at he'
                by_cases hEq : dep.sender = dep.host r
                · rw [ite_eq_left hEq, hask_st.1] at he'
                  exact ih.cache_kept e (hEq.symm ▸ he')
                · rw [ite_eq_right hEq] at he'; exact ih.cache_kept e he'
              · intro m hm hor seq first capR tgt fr info hmsg
                rw [hst_next] at hm
                rcases mem_sendAll_inFlight_exact' w (dep.host r) ((w.speaker r).asked b) _ _ _ hm with hold | hnew
                · exact ih.inFlight_kept m hold hor seq first capR tgt fr info hmsg
                · obtain ⟨dst, msg, cs, hmem_s, _, _, _, _⟩ := hnew
                  dsimp only [σ] at hmem_s
                  rw [unifiedTightSolution_append] at hmem_s
                  simp only [AlgAction.toCodedAction, List.mem_map] at hmem_s
                  obtain ⟨⟨d', m', s'⟩, hms', _⟩ := hmem_s
                  exact absurd (stepHost_asked_sends cfg tp (dep.host r) stH0 _ r
                    ((w.speaker r).block b) ((w.speaker r).reported b) hms') False.elim
              · intro h ref refRead tgt hcr
                rw [hstate h] at hcr
                by_cases hEq : h = dep.host r
                · rw [ite_eq_left hEq, hask_st.2] at hcr
                  exact ih.capRef_kept (dep.host r) ref refRead tgt hcr
                · rw [ite_eq_right hEq] at hcr; exact ih.capRef_kept h ref refRead tgt hcr
          | arrival idx =>
              cases hidx : st.inFlight[idx]? with
              | none =>
                  have hst_eq : σ.states w la (n + 1) = st := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hidx]
                  have hst_same : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hst_eq]
                  exact ⟨fun e he' => ih.cache_kept e (by rwa [hst_same dep.sender] at he'),
                    fun m hm => ih.inFlight_kept m (by rwa [hst_eq] at hm),
                    fun h ref rr tl hcr => ih.capRef_kept h ref rr tl (by rwa [hst_same h] at hcr)⟩
              | some m0 =>
                  have hm0 : m0 ∈ st.inFlight := List.mem_of_getElem? hidx
                  set st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { st with inFlight := st.inFlight.eraseIdx idx }
                  have hst_next : σ.states w la (n + 1)
                      = st0.handle σ w la m0.destination m0.arrival
                          (.received m0.origin m0.contents (st.brought m0)
                            ((w.clock m0.destination).read m0.reached)) := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hidx, st0]
                  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                    .received m0.origin m0.contents (st.brought m0)
                      ((w.clock m0.destination).read m0.reached)
                  set stD0 := tightHostStateAt dep lookahead c knobs w la m0.destination n
                  have hstate : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = if h = m0.destination then
                          (stepHost cfg tp m0.destination stD0
                            ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩).1
                        else tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hst_next]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n m0.destination h
                      m0.arrival obs st0 rfl
                  have hrec_cache : (stepHost cfg tp m0.destination stD0
                      ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩).1.cache = stD0.cache := by
                    change (stepReceived cfg tp m0.destination stD0
                      ((w.clock m0.destination).read m0.arrival) m0.origin m0.contents.1
                      ((st.brought m0).sort (· ≤ ·)) ((w.clock m0.destination).read m0.reached)).state.cache = _
                    cases m0.contents.1 with
                    | ping _ => simp only [stepReceived]; split_ifs <;> rfl
                    | pong t1 t2 t3 =>
                        simp only [stepReceived]
                        by_cases h1 : m0.destination = cfg.sender
                        · simp only [h1, ↓reduceIte]
                          generalize (updatePeerSync tp.knobs tp.syncSlopeCap
                            ((w.clock cfg.sender).read m0.arrival) t1 t2 t3
                            ((w.clock cfg.sender).read m0.reached)
                            (assocGet stD0.peerSync m0.origin PeerSyncState.empty)) = up
                          cases up.2 <;> rfl
                        · simp only [h1, ↓reduceIte]
                          split_ifs <;> rfl
                    | sync _ =>
                        simp only [stepReceived]
                        by_cases h1 : m0.destination = cfg.sender
                        · simp only [h1, ↓reduceIte]
                        · simp only [h1, ↓reduceIte]; rfl
                    | audio _ _ _ _ _ _ =>
                        simp only [stepReceived]
                        split_ifs
                        · rfl
                        · unfold receiveAudio; dsimp only; rfl
                    | feedback _ _ _ =>
                        simp only [stepReceived]
                        by_cases h1 : m0.destination = cfg.sender
                        · simp only [h1, ↓reduceIte]; rfl
                        · simp only [h1, ↓reduceIte]
                  refine ⟨?_, ?_, ?_⟩
                  · intro e he'
                    rw [hstate dep.sender] at he'
                    by_cases hEq : dep.sender = m0.destination
                    · rw [ite_eq_left hEq, hrec_cache] at he'
                      exact ih.cache_kept e (hEq.symm ▸ he')
                    · rw [ite_eq_right hEq] at he'; exact ih.cache_kept e he'
                  · intro m hm hor seq first capR tgt fr info hmsg
                    rw [hst_next] at hm
                    rcases mem_sendAll_inFlight_exact' w m0.destination m0.arrival _ _ _ hm with hold | hnew
                    · exact ih.inFlight_kept m (List.mem_of_mem_eraseIdx hold) hor seq first capR tgt fr info hmsg
                    · obtain ⟨dst, msg, cs, hmem_s, hm_org, _, hcon, _⟩ := hnew
                      have hDs : m0.destination = dep.sender := hm_org.symm.trans hor
                      have hmsg_eq : msg = .audio seq first capR tgt fr info := by
                        have := congrArg Prod.fst hcon; dsimp only at this; exact this.symm.trans hmsg
                      have hmem_alg : ∃ sym?, (dst, msg, sym?) ∈ (stepHost cfg tp m0.destination stD0
                          ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩).2.sends := by
                        dsimp only [σ] at hmem_s
                        rw [unifiedTightSolution_append] at hmem_s
                        simp only [AlgAction.toCodedAction, List.mem_map] at hmem_s
                        obtain ⟨⟨d', m', s'⟩, hms', heq⟩ := hmem_s
                        injection heq with hd' heq2; injection heq2 with hm' _
                        exact ⟨s', hd' ▸ hm' ▸ hms'⟩
                      obtain ⟨sym?, hsnd⟩ := hmem_alg
                      rcases stepHost_received_sends cfg tp m0.destination stD0 _ m0.origin m0.contents.1
                          ((st.brought m0).sort (· ≤ ·)) ((w.clock m0.destination).read m0.reached) hsnd with
                        ⟨_, g, i, _, haudio⟩ | ⟨_, hctrl⟩
                      · cases hcnt : m0.contents.1 with
                        | ping _ => simp only [stepReceived, hcnt] at haudio; cases haudio
                        | pong t1 t2 t3 =>
                            simp only [stepReceived, hcnt] at haudio
                            by_cases h1 : m0.destination = cfg.sender
                            · simp only [h1, ↓reduceIte] at haudio
                              generalize (updatePeerSync tp.knobs tp.syncSlopeCap
                                ((w.clock cfg.sender).read m0.arrival) t1 t2 t3
                                ((w.clock cfg.sender).read m0.reached)
                                (assocGet stD0.peerSync m0.origin PeerSyncState.empty)) = up at haudio
                              cases hu : up.2 with
                              | none => simp only [hu] at haudio; cases haudio
                              | some _ => simp only [hu] at haudio; cases haudio
                            · simp only [h1, ↓reduceIte] at haudio; cases haudio
                        | sync _ => simp only [stepReceived, hcnt] at haudio; cases haudio
                        | audio _ _ _ _ _ _ =>
                            simp only [stepReceived, hcnt] at haudio
                            split_ifs at haudio <;> cases haudio
                        | feedback fbEp miss stats =>
                            simp only [stepReceived, hcnt] at haudio
                            have hDs_cfg : m0.destination = cfg.sender := hDs
                            simp only [hDs_cfg, ↓reduceIte] at haudio
                            let stD1 : AlgState H R ℝ :=
                              { stD0 with held := addHeldFrames cfg.capBlock tp.cacheCap stD0.held ((st.brought m0).sort (· ≤ ·)) }
                            have haudio' : (dst, msg, g, i) ∈ (receiveFeedback cfg tp m0.origin
                                stD1 ((w.clock cfg.sender).read m0.arrival) fbEp miss stats).2 := haudio
                            obtain ⟨_, e, he_cache, info', he_msg⟩ := receiveFeedback_snd_mem cfg tp m0.origin
                              stD1 ((w.clock cfg.sender).read m0.arrival) fbEp miss stats haudio'
                            dsimp only at he_msg
                            rw [hmsg_eq] at he_msg
                            injection he_msg with hseq hfi _ _ _ _
                            have he_in : e ∈ (tightHostStateAt dep lookahead c knobs w la dep.sender n).cache :=
                              hDs ▸ he_cache
                            obtain ⟨h1, h2⟩ := ih.cache_kept e he_in
                            rw [hseq, hfi]; exact ⟨h1, h2⟩
                      · cases hcnt : m0.contents.1 with
                        | ping _ => simp only [stepReceived, hcnt] at hctrl; cases hctrl
                        | pong t1 t2 t3 =>
                            simp only [stepReceived, hcnt] at hctrl
                            by_cases h1 : m0.destination = cfg.sender
                            · simp only [h1, ↓reduceIte] at hctrl
                              generalize (updatePeerSync tp.knobs tp.syncSlopeCap
                                ((w.clock cfg.sender).read m0.arrival) t1 t2 t3
                                ((w.clock cfg.sender).read m0.reached)
                                (assocGet stD0.peerSync m0.origin PeerSyncState.empty)) = up at hctrl
                              cases hu : up.2 with
                              | none => simp only [hu] at hctrl; cases hctrl
                              | some _ =>
                                  simp only [hu] at hctrl
                                  by_cases hwk : (!(lookupEdge stD0.edges m0.origin).isSome) = true
                                  · simp only [hwk, ↓reduceIte, List.mem_map] at hctrl
                                    obtain ⟨_, _, h2⟩ := hctrl
                                    injection h2 with _ h3; rw [hmsg_eq] at h3; cases h3
                                  · simp only [hwk, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hctrl
                                    injection hctrl with _ h3; rw [hmsg_eq] at h3; cases h3
                            · simp only [h1, ↓reduceIte] at hctrl; cases hctrl
                        | sync _ => simp only [stepReceived, hcnt] at hctrl; cases hctrl
                        | audio _ _ _ _ _ _ =>
                            have hbad : (m0.destination = cfg.sender || m0.origin ≠ cfg.sender) = true := by
                              simp [cfg, AlgConfig.ofDeployment, hDs]
                            simp only [stepReceived, hcnt, hbad, ↓reduceIte] at hctrl; cases hctrl
                        | feedback _ _ _ =>
                            simp only [stepReceived, hcnt] at hctrl
                            split_ifs at hctrl <;> cases hctrl
                  · intro h ref refRead tgt hcr
                    rw [hstate h] at hcr
                    by_cases hEq : h = m0.destination
                    · subst hEq
                      rw [ite_eq_left rfl] at hcr
                      change (stepReceived cfg tp m0.destination stD0
                        ((w.clock m0.destination).read m0.arrival) m0.origin m0.contents.1
                        ((st.brought m0).sort (· ≤ ·)) ((w.clock m0.destination).read m0.reached)).state.capRef
                        = some (ref, refRead, tgt) at hcr
                      cases hcnt : m0.contents.1 with
                      | ping _ =>
                          simp only [stepReceived, hcnt] at hcr
                          split_ifs at hcr <;> exact ih.capRef_kept m0.destination ref refRead tgt hcr
                      | pong t1 t2 t3 =>
                          simp only [stepReceived, hcnt] at hcr
                          by_cases h1 : m0.destination = cfg.sender
                          · simp only [h1, ↓reduceIte] at hcr
                            generalize (updatePeerSync tp.knobs tp.syncSlopeCap
                              ((w.clock cfg.sender).read m0.arrival) t1 t2 t3
                              ((w.clock cfg.sender).read m0.reached)
                              (assocGet stD0.peerSync m0.origin PeerSyncState.empty)) = up at hcr
                            cases hu : up.2 with
                            | none => simp only [hu] at hcr; exact ih.capRef_kept m0.destination ref refRead tgt hcr
                            | some _ => simp only [hu] at hcr; exact ih.capRef_kept m0.destination ref refRead tgt hcr
                          · simp only [h1, ↓reduceIte] at hcr
                            split_ifs at hcr <;> exact ih.capRef_kept m0.destination ref refRead tgt hcr
                      | sync _ =>
                          simp only [stepReceived, hcnt] at hcr
                          by_cases h1 : m0.destination = cfg.sender
                          · simp only [h1, ↓reduceIte] at hcr
                            exact ih.capRef_kept m0.destination ref refRead tgt hcr
                          · simp only [h1, ↓reduceIte] at hcr
                            exact ih.capRef_kept m0.destination ref refRead tgt hcr
                      | feedback _ _ _ =>
                          simp only [stepReceived, hcnt] at hcr
                          split_ifs at hcr
                          · unfold receiveFeedback at hcr; dsimp only at hcr
                            exact ih.capRef_kept m0.destination ref refRead tgt hcr
                          · exact ih.capRef_kept m0.destination ref refRead tgt hcr
                      | audio seq first capR tl fr info =>
                          simp only [stepReceived, hcnt] at hcr
                          by_cases hbad : (m0.destination = cfg.sender || m0.origin ≠ cfg.sender) = true
                          · simp only [hbad, ↓reduceIte] at hcr
                            exact ih.capRef_kept m0.destination ref refRead tgt hcr
                          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hcr
                            have hor : m0.origin = dep.sender := by
                              by_contra hne; apply hbad; simp [cfg, AlgConfig.ofDeployment, hne]
                            unfold receiveAudio at hcr; dsimp only at hcr
                            split_ifs at hcr with hupd
                            · injection hcr with hcr'; injection hcr' with href_eq _
                              obtain ⟨h1, h2⟩ := ih.inFlight_kept m0 hm0 hor seq first capR tl fr info hcnt
                              exact ⟨seq, href_eq.symm.trans h1, h2⟩
                            · exact ih.capRef_kept m0.destination ref refRead tgt hcr
                    · rw [ite_eq_right hEq] at hcr; exact ih.capRef_kept h ref refRead tgt hcr
          | timer idx =>
              cases hidx : st.timers[idx]? with
              | none =>
                  have hst_eq : σ.states w la (n + 1) = st := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hidx]
                  have hst_same : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hst_eq]
                  exact ⟨fun e he' => ih.cache_kept e (by rwa [hst_same dep.sender] at he'),
                    fun m hm => ih.inFlight_kept m (by rwa [hst_eq] at hm),
                    fun h ref rr tl hcr => ih.capRef_kept h ref rr tl (by rwa [hst_same h] at hcr)⟩
              | some u0 =>
                  set st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { st with timers := st.timers.eraseIdx idx }
                  have hst_next : σ.states w la (n + 1)
                      = st0.handle σ w la u0.host u0.time .timer := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hidx, st0]
                  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) := .timer
                  set stU0 := tightHostStateAt dep lookahead c knobs w la u0.host n
                  have hstate : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = if h = u0.host then
                          (stepHost cfg tp u0.host stU0
                            ⟨(w.clock u0.host).read u0.time, toAlgObs obs⟩).1
                        else tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hst_next]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n u0.host h
                      u0.time obs st0 rfl
                  have htim_st : (stepHost cfg tp u0.host stU0
                        ⟨(w.clock u0.host).read u0.time, toAlgObs obs⟩).1.cache = stU0.cache
                      ∧ (stepHost cfg tp u0.host stU0
                        ⟨(w.clock u0.host).read u0.time, toAlgObs obs⟩).1.capRef = stU0.capRef := by
                    change (stepTimer cfg tp u0.host stU0 ((w.clock u0.host).read u0.time)).state.cache = _
                      ∧ (stepTimer cfg tp u0.host stU0 ((w.clock u0.host).read u0.time)).state.capRef = _
                    unfold stepTimer; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
                  refine ⟨?_, ?_, ?_⟩
                  · intro e he'
                    rw [hstate dep.sender] at he'
                    by_cases hEq : dep.sender = u0.host
                    · rw [ite_eq_left hEq, htim_st.1] at he'
                      exact ih.cache_kept e (hEq.symm ▸ he')
                    · rw [ite_eq_right hEq] at he'; exact ih.cache_kept e he'
                  · intro m hm hor seq first capR tgt fr info hmsg
                    rw [hst_next] at hm
                    rcases mem_sendAll_inFlight_exact' w u0.host u0.time _ _ _ hm with hold | hnew
                    · exact ih.inFlight_kept m hold hor seq first capR tgt fr info hmsg
                    · obtain ⟨dst, msg, cs, hmem_s, _, _, hcon, _⟩ := hnew
                      have hmsg_eq : msg = .audio seq first capR tgt fr info := by
                        have := congrArg Prod.fst hcon; dsimp only at this; exact this.symm.trans hmsg
                      have hmem_alg : ∃ sym?, (dst, msg, sym?) ∈ (stepHost cfg tp u0.host stU0
                          ⟨(w.clock u0.host).read u0.time, toAlgObs obs⟩).2.sends := by
                        dsimp only [σ] at hmem_s
                        rw [unifiedTightSolution_append] at hmem_s
                        simp only [AlgAction.toCodedAction, List.mem_map] at hmem_s
                        obtain ⟨⟨d', m', s'⟩, hms', heq⟩ := hmem_s
                        injection heq with hd' heq2; injection heq2 with hm' _
                        exact ⟨s', hd' ▸ hm' ▸ hms'⟩
                      obtain ⟨sym?, hsnd⟩ := hmem_alg
                      have hctrl := (stepHost_timer_sends cfg tp u0.host stU0 _ hsnd).2
                      unfold stepTimer at hctrl; dsimp only at hctrl
                      by_cases h1 : u0.host = cfg.sender
                      · simp only [h1, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filterMap] at hctrl
                        rcases hctrl with (⟨_, _, h2⟩ | ⟨_, _, h2⟩) | ⟨_, _, h2⟩
                        · injection h2 with _ h3; rw [hmsg_eq] at h3; cases h3
                        · injection h2 with _ h3; rw [hmsg_eq] at h3; cases h3
                        · rcases Option.map_eq_some_iff.mp h2 with ⟨_, _, h3⟩
                          injection h3 with _ h4; rw [hmsg_eq] at h4; cases h4
                      · simp only [h1, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filterMap] at hctrl
                        rcases hctrl with (⟨_, _, h2⟩ | hfb) | ⟨_, _, h2⟩
                        · injection h2 with _ h3; rw [hmsg_eq] at h3; cases h3
                        · split_ifs at hfb
                          · cases hfb
                          · simp only [List.mem_singleton] at hfb
                            injection hfb with _ h3; rw [hmsg_eq] at h3; cases h3
                        · rcases Option.map_eq_some_iff.mp h2 with ⟨_, _, h3⟩
                          injection h3 with _ h4; rw [hmsg_eq] at h4; cases h4
                  · intro h ref refRead tgt hcr
                    rw [hstate h] at hcr
                    by_cases hEq : h = u0.host
                    · rw [ite_eq_left hEq, htim_st.2] at hcr
                      exact ih.capRef_kept u0.host ref refRead tgt hcr
                    · rw [ite_eq_right hEq] at hcr; exact ih.capRef_kept h ref refRead tgt hcr

/-- A reference can only come from a kept block already handed over, including on repair. -/
theorem tightHostStateAt_capRef_kept_before (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+)
    (n : ℕ) (h : H) (b_c : ℕ) (refRead tgtLat : ℝ)
    (hcr : (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).capRef
      = some (b_c * (AlgConfig.ofDeployment dep).capBlock, refRead, tgtLat)) :
    (unifiedWorld dep p).source.kept b_c = true ∧
      (unifiedWorld dep p).source.handed b_c ≤
        (unifiedTightSolution dep lookahead c knobs).eventTime (unifiedWorld dep p) la n := by
  obtain ⟨b_c', heq, hkept⟩ := (tightCapKeptInv_run dep lookahead c knobs p la _ n le_rfl).capRef_kept
    h (b_c * (AlgConfig.ofDeployment dep).capBlock) refRead tgtLat hcr
  have hcb_pos : 0 < (AlgConfig.ofDeployment dep).capBlock := by
    have : (AlgConfig.ofDeployment dep).capBlock = dep.devBlockSize none :=
      Nat.max_eq_right (dep.devBlockSize_pos none)
    exact this ▸ dep.devBlockSize_pos none
  have hbeq : b_c = b_c' := Nat.eq_of_mul_eq_mul_right hcb_pos heq
  exact hbeq ▸ hkept

/-- **Kept-block guarantee for every installed `capRef` (`tightHostStateAt_capRef_kept`):**
whenever any host `h` holds `capRef = some (b_c * capBlock, refRead, tgtLat)` at step `n`,
capture block `b_c` was kept (`w.source.kept b_c = true`). -/
theorem tightHostStateAt_capRef_kept (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+)
    (n : ℕ) (h : H) (b_c : ℕ) (refRead tgtLat : ℝ)
    (hcr : (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).capRef
      = some (b_c * (AlgConfig.ofDeployment dep).capBlock, refRead, tgtLat)) :
    (unifiedWorld dep p).source.kept b_c = true :=
  (tightHostStateAt_capRef_kept_before dep lookahead c knobs p la n h b_c refRead tgtLat hcr).1

end CapRefKeptInvariant

/-! ## Section 3: Closed-Loop Capture Device `L²` Bound (`capDevErrSup` & `fpCapDevL2Sq`) -/

section CaptureDeviceL2

/-- Deterministic capture-block search radius `D_cap` around `b_n := n / cfg.capBlock` containing
every `b_c` that passes `stepAsked`'s `|b_c * capBlock - x| ≤ (maxLat + lqrClampDur + capBufDur) * rate`
guard for a frame `n` with `|n - x| < 2`. -/
def capRefRadius (dep : Deployment H R) (knobs : TightKnobs ℝ) : ℕ :=
  let cfg := AlgConfig.ofDeployment dep
  Nat.ceil ((knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) / cfg.blockDur) + 3

set_option linter.concreteInstances false in
private theorem captureAt_eq_of_hyper_eq [WorldPrior ℝ] (dep : Deployment H R) {θ₁ θ₂ : HyperSpace H R}
    {ω : DynSpace H R} (n : ℕ)
    (hcp : θ₁ (.devHostCouplingG none) = θ₂ (.devHostCouplingG none))
    (hhs : θ₁ (.hostSkewScaleG dep.sender) = θ₂ (.hostSkewScaleG dep.sender))
    (hha : ∀ k, θ₁ (.hostWanderAmpG dep.sender k) = θ₂ (.hostWanderAmpG dep.sender k))
    (hht : ∀ k, θ₁ (.hostWanderTimeG dep.sender k) = θ₂ (.hostWanderTimeG dep.sender k))
    (hds : θ₁ (.devSkewScaleG none) = θ₂ (.devSkewScaleG none))
    (hda : ∀ k, θ₁ (.devWanderAmpG none k) = θ₂ (.devWanderAmpG none k))
    (hdt : ∀ k, θ₁ (.devWanderTimeG none k) = θ₂ (.devWanderTimeG none k)) :
    PathSample.captureAt (extractHyper θ₁) (extractDyn ω) dep n
      = PathSample.captureAt (extractHyper θ₂) (extractDyn ω) dep n := by
  have hdl : PathSample.devLogRateAt (extractHyper θ₁) (extractDyn ω) dep none
      = PathSample.devLogRateAt (extractHyper θ₂) (extractDyn ω) dep none := by
    funext t
    unfold PathSample.devLogRateAt PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
      PathSample.hostSkewScale PathSample.hostWanderAmp
      PathSample.hostWanderTime PathSample.devSkewScale PathSample.devWanderAmp
      PathSample.devWanderTime PathSample.devHost PathSample.logNorm
    simp only [extractHyper, extractHyperCoord, hcp, hhs, hha, hht, hds, hda, hdt]
  unfold PathSample.captureAt PathSample.devTimeOf
  rw [hdl]

set_option linter.concreteInstances false in
private theorem captureAt_eq_of_dyn_eq [WorldPrior ℝ] (dep : Deployment H R) {θ : HyperSpace H R}
    {ω₁ ω₂ : DynSpace H R} (n : ℕ)
    (hhl : ω₁ (.hostLogRateG dep.sender) = ω₂ (.hostLogRateG dep.sender))
    (hhw : ∀ k, ω₁ (.hostWanderGP dep.sender k) = ω₂ (.hostWanderGP dep.sender k))
    (hdl : ω₁ (.devLogRateG none) = ω₂ (.devLogRateG none))
    (hdw : ∀ k, ω₁ (.devWanderGP none k) = ω₂ (.devWanderGP none k)) :
    PathSample.captureAt (extractHyper θ) (extractDyn ω₁) dep n
      = PathSample.captureAt (extractHyper θ) (extractDyn ω₂) dep n := by
  have hlr : PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₁) dep none
      = PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₂) dep none := by
    funext t
    unfold PathSample.devLogRateAt PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
      PathSample.devHost
    simp only [extractDyn, extractDynCoord, hhl, hhw, hdl, hdw]
  unfold PathSample.captureAt PathSample.devTimeOf
  rw [hlr]

private theorem cfg_capBufDur_nonneg (dep : Deployment H R) :
    0 ≤ (AlgConfig.ofDeployment dep).capBufDur := by
  have hr := dep.rate_pos
  change 0 ≤ (dep.captureBuffer : ℝ) * (((AlgConfig.ofDeployment dep).capBlock : ℝ) / dep.rate)
  positivity

/-- Window maximum of squared GP timestamp error over capture blocks
`[b_n - (D_cap + 2*h), b_n + D_cap]`. -/
def capGpWinMaxSq (dep : Deployment H R) (knobs : TightKnobs ℝ) (b_n : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let D := capRefRadius dep knobs
  let h := knobs.devWinHalf
  let I := Finset.Icc (b_n - (D + 2 * h)) (b_n + D)
  I.sup' (Finset.nonempty_Icc.mpr (by omega)) fun b' =>
    (devGpErrAt dep none
      (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p) ^ 2

/-- Generic measurability of a regime-indexed coordinate function `(m, θ) ↦ f m θ`
evaluated at `(M p, p.1)`. -/
theorem measurable_regime_apply_cl {Ω : Type*} [MeasurableSpace Ω] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : ℤ → α → β) (hf : ∀ m, Measurable (f m))
    {M : Ω → ℤ} {g : Ω → α} (hM : Measurable M) (hg : Measurable g) :
    Measurable fun ω => f (M ω) (g ω) :=
  (measurable_from_prod_countable_right (f := fun q : ℤ × α => f q.1 q.2) hf).comp (hM.prodMk hg)

/-- Measurability of `devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi` for any measurable random times. -/
theorem measurable_devPBiasBlWinSq (dep : Deployment H R) (x : Option (Fin R)) (B : ℝ)
    {τ_lo τ_hi_reg τ_hi : UnifiedSpace H R → Time}
    (hlo : Measurable τ_lo) (hhr : Measurable τ_hi_reg) (hhi : Measurable τ_hi) :
    Measurable (devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi) := by
  let h := PathSample.devHost dep x
  let mLo : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_hi_reg p)
  have hmLo : Measurable mLo := fp_measurable_hostRegime h hlo
  have hmHi : Measurable mHi := fp_measurable_hostRegime h hhr
  have hm_cnt : Measurable fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi.sub hmLo)).add measurable_const
  have htanh_m : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hm_term : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))
        * Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2 := fun k => by
    let f : ℤ → HyperSpace H R → ℝ := fun m θ =>
      Real.exp ((4 / 5 : ℝ) * θ (.devRegimeParam x 6 m)) * Real.tanh (θ (.devRegimeParam x 7 m)) ^ 2
    exact @measurable_regime_apply_cl (UnifiedSpace H R) _ (HyperSpace H R) ℝ _ _ f
      (fun m => (Real.measurable_exp.comp (measurable_const.mul
        (measurable_pi_apply (HyperCoord.devRegimeParam x 6 m : HyperCoord H R)))).mul
        ((htanh_m.comp (measurable_pi_apply (HyperCoord.devRegimeParam x 7 m : HyperCoord H R))).pow_const 2))
      (fun p => mLo p + (k : ℤ)) Prod.fst (hmLo.add measurable_const) measurable_fst
  have hm_sum_at : ∀ N : ℕ, Measurable fun p : UnifiedSpace H R =>
      ∑ k ∈ Finset.range N,
        Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))
          * Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2 := fun N =>
    Finset.measurable_sum _ fun k _ => hm_term k
  let gSum : ℕ → UnifiedSpace H R → ℝ := fun N p =>
    ∑ k ∈ Finset.range N,
      Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))
        * Real.tanh (p.1 (.devRegimeParam x 7 (mLo p + (k : ℤ)))) ^ 2
  have hm_sum : Measurable fun p : UnifiedSpace H R => gSum ((mHi p - mLo p).toNat + 1) p :=
    (measurable_from_prod_countable_right (f := fun q : ℕ × UnifiedSpace H R => gSum q.1 q.2)
      hm_sum_at).comp (hm_cnt.prodMk measurable_id)
  have hm_xi : Measurable fun p : UnifiedSpace H R =>
      (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst)))
  have hm_bl : Measurable fun p : UnifiedSpace H R =>
      min B (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (τ_lo p)) ^ 2
        + 2 * B * (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ_hi p)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ_lo p)) :=
    ((measurable_const.min (measurable_backlog_hostPaused h hlo)).pow_const 2).add
      (measurable_const.mul ((measurable_hostPaused_at h hhi).sub (measurable_hostPaused_at h hlo)))
  exact (hm_xi.mul hm_sum).mul hm_bl

set_option linter.concreteInstances false in
/-- Measurability of `devBiasStepWinSq dep x τ_lo τ_hi` for any measurable random times. -/
theorem measurable_devBiasStepWinSq [pop : WorldPrior ℝ] [TimingSupport pop]
    (dep : Deployment H R) (x : Option (Fin R))
    {τ_lo τ_hi : UnifiedSpace H R → Time} (hlo : Measurable τ_lo) (hhi : Measurable τ_hi) :
    Measurable (devBiasStepWinSq dep x τ_lo τ_hi) := by
  let h := PathSample.devHost dep x
  let mLo : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_hi p)
  have hmLo : Measurable mLo := fp_measurable_hostRegime h hlo
  have hmHi : Measurable mHi := fp_measurable_hostRegime h hhi
  have hm_cnt : Measurable fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi.sub hmLo)).add measurable_const
  have hm_term : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      Real.exp (2 * pop.biasSize.logSd * p.1 (.devBiasParam x BiasDraw.magnitude (mLo p + (k : ℤ)))) := fun k => by
    let f : ℤ → HyperSpace H R → ℝ := fun m θ => Real.exp (2 * pop.biasSize.logSd * θ (.devBiasParam x BiasDraw.magnitude m))
    exact @measurable_regime_apply_cl (UnifiedSpace H R) _ (HyperSpace H R) ℝ _ _ f
      (fun m => Real.measurable_exp.comp (measurable_const.mul
        (measurable_pi_apply (HyperCoord.devBiasParam x BiasDraw.magnitude m : HyperCoord H R))))
      (fun p => mLo p + (k : ℤ)) Prod.fst (hmLo.add measurable_const) measurable_fst
  have hm_sum_at : ∀ N : ℕ, Measurable fun p : UnifiedSpace H R =>
      ∑ k ∈ Finset.range N, Real.exp (2 * pop.biasSize.logSd * p.1 (.devBiasParam x BiasDraw.magnitude (mLo p + (k : ℤ)))) := fun N =>
    Finset.measurable_sum _ fun k _ => hm_term k
  let gSum : ℕ → UnifiedSpace H R → ℝ := fun N p =>
    ∑ k ∈ Finset.range N, Real.exp (2 * pop.biasSize.logSd * p.1 (.devBiasParam x BiasDraw.magnitude (mLo p + (k : ℤ))))
  have hm_sum : Measurable fun p : UnifiedSpace H R => gSum ((mHi p - mLo p).toNat + 1) p :=
    (measurable_from_prod_countable_right (f := fun q : ℕ × UnifiedSpace H R => gSum q.1 q.2)
      hm_sum_at).comp (hm_cnt.prodMk measurable_id)
  have hm_ev : MeasurableSet {p : UnifiedSpace H R |
      0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) (τ_lo p)
        ∨ PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (τ_lo p)
          < PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (τ_hi p)} :=
    (measurableSet_lt measurable_const (measurable_backlog_devBiasEp dep x hlo)).union
      (measurableSet_lt (measurable_devBiasEp_random dep x hlo)
        (measurable_devBiasEp_random dep x hhi))
  exact Measurable.ite hm_ev (measurable_const.mul hm_sum) measurable_const

/-- Sharpened squared window envelope for `(pBias * backlog (hostPaused dep.sender))^2` over
capture blocks `[b_n - (D_cap + 2*h), b_n + D_cap]` (using `devPBiasBlWinSq`). -/
def capPBiasBlWinSq (dep : Deployment H R) (knobs : TightKnobs ℝ) (b_n : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let D := capRefRadius dep knobs
  let h := knobs.devWinHalf
  devPBiasBlWinSq dep none (Real.exp maxClockLogRate * capClampSpan cfg (2 * h + 1))
    (fun q => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((b_n - (D + 2 * h)) * cfg.capBlock))
    (fun q => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((b_n + D) * cfg.capBlock))
    (fun q => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((b_n + D + dep.captureBuffer) * cfg.capBlock)) p

section CaptureBias

set_option linter.concreteInstances false

private theorem bias_capture_span [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
    (dep : Deployment H R) :
    let cfg := AlgConfig.ofDeployment dep
    ∀ (a b d : ℕ) (p : UnifiedSpace H R), a ≤ b → b - a ≤ d →
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b * cfg.capBlock)
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (a * cfg.capBlock)
      ≤ Real.exp maxClockLogRate * (d : ℝ) * cfg.blockDur := by
    intro cfg a b d p hab hbd
    have hidx : a * cfg.capBlock ≤ b * cfg.capBlock := Nat.mul_le_mul_right _ hab
    have hsub := (Unisono.Solutions.Adaptive.Unified.unifiedWorld_capture_sub_bounds dep p hidx).2
    have hdiff : (((b * cfg.capBlock : ℕ) : ℝ) - ((a * cfg.capBlock : ℕ) : ℝ)) / dep.rate
        ≤ (d : ℝ) * cfg.blockDur := by
      have hnat : b * cfg.capBlock - a * cfg.capBlock ≤ d * cfg.capBlock := by
        rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right _ hbd
      have hcast : (((b * cfg.capBlock : ℕ) : ℝ) - ((a * cfg.capBlock : ℕ) : ℝ))
          ≤ ((d * cfg.capBlock : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hidx]; exact Nat.cast_le.mpr hnat
      refine (div_le_div_of_nonneg_right hcast dep.rate_pos.le).trans_eq ?_
      unfold AlgConfig.blockDur; push_cast
      change ((d : ℝ) * (cfg.capBlock : ℝ)) / dep.rate = (d : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
      ring
    exact (hsub.trans (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le)).trans_eq (by ring)

/-- Persistent bias envelope on the capture blocks inspected for a frame. -/
def capBiasStepWinSq [WorldPrior ℝ] (dep : Deployment H R) (knobs : TightKnobs ℝ) (b_n : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let D := capRefRadius dep knobs
  let h := knobs.devWinHalf
  devBiasStepWinSq dep none
    (fun q => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((b_n - (D + 2 * h)) * cfg.capBlock))
    (fun q => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((b_n + D) * cfg.capBlock)) p

/-- Full-prior timestamp bias over the actual capture search window.
The device clock may wander. Its input coordinates are disjoint from
the host switching process and all timestamp bias draws. -/
theorem biasWindow_capture [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
    (dep : Deployment H R) (knobs : TightKnobs ℝ) (b_n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let D := capRefRadius dep knobs
    let h := knobs.devWinHalf
    let W := Real.exp maxClockLogRate * ((2 * D + 2 * h : ℕ) : ℝ) * cfg.blockDur
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (capBiasStepWinSq dep knobs b_n p) ∂unifiedMeasure
      ≤ ENNReal.ofReal (biasWindow W).2 := by
  intro cfg D h W_cap
  have hm_cap : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).capture (b' * cfg.capBlock)
  have hbd_nn : 0 ≤ cfg.blockDur := div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  have hWcap_nn : 0 ≤ W_cap := by dsimp only [W_cap]; positivity
  rw [biasWindow_real]
  unfold capBiasStepWinSq
  dsimp only
  exact unified_devBiasStepWinSq_le dep none (hm_cap _) (hm_cap _) hWcap_nn
    (fun p => (PathSample.captureAt_strictMono _ _ (extractRegular p.1 p.2) dep).monotone
      (Nat.mul_le_mul_right _ (by omega)))
    (fun p => bias_capture_span dep _ _ (2 * D + 2 * h) p (by omega) (by omega))
    (fun θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _
      (hne' _ (by simp) (by simp)) (hne' _ (by simp) (by simp))
      (fun k => hne' _ (by simp) (by simp)) (fun k => hne' _ (by simp) (by simp))
      (hne' _ (by simp) (by simp)) (fun k => hne' _ (by simp) (by simp))
      (fun k => hne' _ (by simp) (by simp)))
    (fun θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _
      (hne' _ (by simp) (by simp)) (hne' _ (by simp) (by simp))
      (fun k => hne' _ (by simp) (by simp)) (fun k => hne' _ (by simp) (by simp))
      (hne' _ (by simp) (by simp)) (fun k => hne' _ (by simp) (by simp))
      (fun k => hne' _ (by simp) (by simp)))
    (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
    (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
    (fun θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _
      (hne' _ (by simp [isDevBiasHyperCoord])) (hne' _ (by simp [isDevBiasHyperCoord]))
      (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
      (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
      (hne' _ (by simp [isDevBiasHyperCoord]))
      (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
      (fun k => hne' _ (by simp [isDevBiasHyperCoord])))
    (fun θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _
      (hne' _ (by simp [isDevBiasHyperCoord])) (hne' _ (by simp [isDevBiasHyperCoord]))
      (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
      (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
      (hne' _ (by simp [isDevBiasHyperCoord]))
      (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
      (fun k => hne' _ (by simp [isDevBiasHyperCoord])))
    (fun θ ω₁ ω₂ hne' => captureAt_eq_of_dyn_eq dep _
      (hne' _ (by simp [isDevBiasDynCoord])) (fun k => hne' _ (by simp [isDevBiasDynCoord]))
      (hne' _ (by simp [isDevBiasDynCoord])) (fun k => hne' _ (by simp [isDevBiasDynCoord])))
    (fun θ ω₁ ω₂ hne' => captureAt_eq_of_dyn_eq dep _
      (hne' _ (by simp [isDevBiasDynCoord])) (fun k => hne' _ (by simp [isDevBiasDynCoord]))
      (hne' _ (by simp [isDevBiasDynCoord])) (fun k => hne' _ (by simp [isDevBiasDynCoord])))

end CaptureBias

/-- Clean-event capture read error envelope at capture block `b_n` (step-independent). -/
def capCleanEnv (dep : Deployment H R) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R)
    (b_n : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  devQErrEnv p none
    + Real.sqrt (capGpWinMaxSq dep knobs b_n p)
    + Real.sqrt (capPBiasBlWinSq dep knobs b_n p)
    + Real.sqrt (capBiasStepWinSq dep knobs b_n p)
    + Real.exp (2 * maxClockLogRate)
        * (hostClockRateEnv p dep.sender + devClockRateEnv dep p none)
        * ((2 * h : ℕ) : ℝ) * cfg.blockDur

/-- Bad capture-outlier event at capture block `b_n`: some candidate reference block
`b_c ∈ [b_n - D_cap, b_n + D_cap]` has at least `h + 1` outliers in its `(2*h + 1)`-block ring. -/
def capBadOut (dep : Deployment H R) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R)
    (b_n : ℕ) : Prop :=
  let cfg := AlgConfig.ofDeployment dep
  let D := capRefRadius dep knobs
  let h := knobs.devWinHalf
  ∃ b_c ∈ Finset.Icc (b_n - D) (b_n + D),
    h + 1 ≤ (@Finset.filter ℕ (fun b' =>
      devOutEvent dep none b'
        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p)
      (Classical.decPred _) (Finset.Icc (b_c - 2 * h) b_c)).card

/-- Step-independent capture read error bound at capture block `b_n` (outlier bad event adds in
quadrature via deterministic `2 * capBufDur` clamp cap; `devBiasStep` and `pBias * backlog` are
bounded directly in `capCleanEnv`). -/
def capReadErrSup (dep : Deployment H R) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R)
    (b_n : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let D := capRefRadius dep knobs
  let h := knobs.devWinHalf
  @ite ℝ (b_n < D + 2 * h ∨ capBadOut dep knobs p b_n)
    (Classical.propDecidable _) (2 * cfg.capBufDur) (capCleanEnv dep knobs p b_n)

/-- Step-independent clock-slip envelope between `capRef` and frame `n`. -/
def capRefSlipEnv (dep : Deployment H R) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  Real.exp (2 * maxClockLogRate)
    * (hostClockRateEnv p dep.sender + devClockRateEnv dep p none)
    * (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur + 2 / dep.rate)

/-- **Step-independent, plays-independent domination of `|capTimeX - r_s(capture n)|`:**
depends ONLY on `(dep, knobs, p, n)`. -/
def capDevErrSup (dep : Deployment H R) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R)
    (n : ℕ) : ℝ :=
  capReadErrSup dep knobs p (n / (AlgConfig.ofDeployment dep).capBlock)
    + capRefSlipEnv dep knobs p + 2 / dep.rate

/-- **100% parametric full-prior capture device `L²` bound `fpCapDevL2Sq dep knobs`**
(`≈ (5.4 ms)²` at default knobs, sharpened via `fpDevGpErrPow6Sharp`, `fpPBiasBacklogSq`, and
`W_0`-lookback `fpDevBiasWinProb`). Notice `min (h + 1) 18` is the proof-only analytic minimizer
of the world prior's fixed outlier exponent `-(9/2) * m + m^2 / 8` (zero algorithm constants). -/
def fpCapDevL2Sq (dep : Deployment H R) (knobs : TightKnobs ℝ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let D := capRefRadius dep knobs
  let h := knobs.devWinHalf
  let L_win : ℕ := 2 * D + 2 * h + 1
  let W_cap : ℝ := Real.exp maxClockLogRate * ((2 * D + 2 * h : ℕ) : ℝ) * cfg.blockDur
  let W_cap_inc : ℝ := Real.exp maxClockLogRate
    * ((2 * D + 2 * h + dep.captureBuffer : ℕ) : ℝ) * cfg.blockDur
  let B_cap : ℝ := Real.exp maxClockLogRate * capClampSpan cfg (2 * h + 1)
  let cleanRms : ℝ :=
    Real.sqrt fpDevQErrSq
    + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
    + Real.sqrt (fpPBiasBacklogSq B_cap W_cap W_cap_inc)
    + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_cap * (1 + fpHostSwRateMean * W_cap))
    + Real.exp (2 * maxClockLogRate) * ((2 * h : ℕ) : ℝ) * cfg.blockDur
        * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
  let outProb : ℝ := ((2 * D + 1 : ℕ) : ℝ)
    * fpDevOutCountTail (2 * h + 1) (h + 1) (min (h + 1) 18)
  let capReadSq : ℝ :=
    Real.exp (2 * maxClockLogRate) * (cleanRms ^ 2 + (2 * cfg.capBufDur) ^ 2 * outProb)
  let slipRms : ℝ :=
    Real.exp (2 * maxClockLogRate)
    * (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur + 2 / dep.rate)
    * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
  (Real.sqrt capReadSq + slipRms + 2 / dep.rate) ^ 2

theorem fpCapDevL2Sq_nonneg (dep : Deployment H R) (knobs : TightKnobs ℝ) :
    0 ≤ fpCapDevL2Sq dep knobs := sq_nonneg _

private theorem abs_capReadExact_sub_le_capReadErrSup [DecidableEq H] (dep : Deployment H R)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    {b_n b_c : ℕ} (hkept : (unifiedWorld dep p).source.kept b_c = true)
    (hbc_lo : b_n - capRefRadius dep knobs ≤ b_c)
    (hbc_hi : b_c ≤ b_n + capRefRadius dep knobs) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    |capReadExact dep p knobs b_c
        - (w.clock dep.sender).read (w.source.capture (b_c * cfg.capBlock))|
      ≤ capReadErrSup dep knobs p b_n := by
  intro w cfg
  set D := capRefRadius dep knobs
  set h := knobs.devWinHalf
  set t0 : ℕ → Time := fun b => w.source.capture (b * cfg.capBlock)
  set rs := (w.clock dep.sender).read
  set now := rs (w.source.handed b_c)
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hcb_pos : 0 < cfg.capBlock := hcb_eq ▸ dep.devBlockSize_pos none
  have hclamp := capRead_mem_clamp_Icc dep p hkept
  have hcap_bd : |capReadExact dep p knobs b_c - rs (t0 b_c)| ≤ 2 * cfg.capBufDur := by
    unfold capReadExact; dsimp only
    set raw := medianK ((List.range' (b_c + 1 - min (b_c + 1) (2 * h + 1))
        (min (b_c + 1) (2 * h + 1))).map (capDevResid dep p knobs))
      + ((b_c * cfg.capBlock : ℕ) : ℝ) / cfg.rate
    have hlo : now - 2 * cfg.capBufDur ≤ max (now - 2 * cfg.capBufDur) (min now raw) := le_max_left _ _
    have hhi : max (now - 2 * cfg.capBufDur) (min now raw) ≤ now :=
      max_le (by linarith [cfg_capBufDur_nonneg dep]) (min_le_left _ _)
    rw [abs_le]; constructor <;> linarith [hclamp.1, hclamp.2]
  unfold capReadErrSup; dsimp only
  by_cases hbad : b_n < D + 2 * h ∨ capBadOut dep knobs p b_n
  · rw [ite_eq_left hbad]; exact hcap_bd
  · rw [ite_eq_right hbad]
    push Not at hbad
    obtain ⟨hbn_ge, hnoOut⟩ := hbad
    have hbc_ge : 2 * h ≤ b_c := by omega
    have hlen_eq : min (b_c + 1) (2 * h + 1) = 2 * h + 1 := min_eq_right (by omega)
    have hstart_eq : b_c + 1 - (2 * h + 1) = b_c - 2 * h := by omega
    set orig1 := medianK ((List.range' (b_c - 2 * h) (2 * h + 1)).map (capDevResid dep p knobs))
    have h1lip : |capReadExact dep p knobs b_c - rs (t0 b_c)|
        ≤ |orig1 - (rs (t0 b_c) - (b_c : ℝ) * cfg.blockDur)| := by
      unfold capReadExact; dsimp only
      rw [hlen_eq, hstart_eq]
      set raw := orig1 + ((b_c * cfg.capBlock : ℕ) : ℝ) / cfg.rate
      have hraw_eq : raw - rs (t0 b_c) = orig1 - (rs (t0 b_c) - (b_c : ℝ) * cfg.blockDur) := by
        dsimp only [raw]; unfold AlgConfig.blockDur; push_cast
        change orig1 + (b_c : ℝ) * (cfg.capBlock : ℝ) / dep.rate - rs (t0 b_c)
          = orig1 - (rs (t0 b_c) - (b_c : ℝ) * ((cfg.capBlock : ℝ) / dep.rate))
        ring
      rw [← hraw_eq]
      rcases le_total now raw with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith [cfg_capBufDur_nonneg dep])]
        rw [abs_of_nonneg (by linarith [hclamp.2]), abs_of_nonneg (by linarith [hclamp.2])]
        linarith
      · rw [min_eq_right h1]
        rcases le_total (now - 2 * cfg.capBufDur) raw with h2 | h2
        · rw [max_eq_right h2]
        · rw [max_eq_left h2]
          rw [abs_of_nonpos (by linarith [hclamp.1]), abs_of_nonpos (by linarith [hclamp.1])]
          linarith
    refine h1lip.trans ?_
    set center := rs (t0 b_c) - (b_c : ℝ) * cfg.blockDur
    set idxList := List.range' (b_c - 2 * h) (2 * h + 1)
    set xs := idxList.map (capDevResid dep p knobs)
    have hxs_ne : xs ≠ [] := List.ne_nil_of_length_pos (by simp [xs, idxList])
    have hcnt := medianK_count_abs_ge hxs_ne center
    have hlen_xs : (xs.length + 1) / 2 = h + 1 := by simp [xs, idxList]; omega
    rw [hlen_xs] at hcnt
    have hfilt_eq : (xs.filter fun x => decide (|orig1 - center| ≤ |x - center|)).length
        = (idxList.filter fun b' => decide (|orig1 - center| ≤ |capDevResid dep p knobs b' - center|)).length := by
      simp [xs, List.filter_map]; rfl
    rw [hfilt_eq] at hcnt
    have hnd_idx : idxList.Nodup := List.nodup_range'
    have htofin : idxList.toFinset = Finset.Icc (b_c - 2 * h) b_c := by
      ext b'; simp only [idxList, List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega
    have hout_lt : (@Finset.filter ℕ (fun b' => devOutEvent dep none b' (t0 b') p)
        (Classical.decPred _) (Finset.Icc (b_c - 2 * h) b_c)).card < h + 1 :=
      lt_of_not_ge fun hge => hnoOut ⟨b_c, Finset.mem_Icc.mpr ⟨hbc_lo, hbc_hi⟩, hge⟩
    -- Pigeonhole: since `≥ h + 1` indices satisfy `|orig1 - center| ≤ |resid b' - center|`
    -- and `< h + 1` indices are outliers, at least one clean index `b'` exists!
    set S_ge := (Finset.Icc (b_c - 2 * h) b_c).filter fun b' =>
      |orig1 - center| ≤ |capDevResid dep p knobs b' - center|
    set S_out := @Finset.filter ℕ (fun b' => devOutEvent dep none b' (t0 b') p)
      (Classical.decPred _) (Finset.Icc (b_c - 2 * h) b_c)
    have hSge_card : h + 1 ≤ S_ge.card := by
      have hfilt_nd : (idxList.filter fun b' =>
          decide (|orig1 - center| ≤ |capDevResid dep p knobs b' - center|)).Nodup :=
        hnd_idx.filter _
      have hfeq : (idxList.filter fun b' =>
          decide (|orig1 - center| ≤ |capDevResid dep p knobs b' - center|)).toFinset = S_ge := by
        ext b'
        simp only [S_ge, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
          Finset.mem_Icc, idxList, List.mem_range'_1]
        exact and_congr (by omega) Iff.rfl
      rw [← hfeq, List.toFinset_card_of_nodup hfilt_nd]
      exact hcnt
    have hdiff_ne : (S_ge \ S_out).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have := Finset.card_le_card hempty
      omega
    obtain ⟨b', hb'_mem⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hb'_mem
    obtain ⟨hb'_ge, hb'_notOut⟩ := hb'_mem
    obtain ⟨hb'_Icc, hmed_le⟩ := Finset.mem_filter.mp hb'_ge
    have hb'_lo : b_c - 2 * h ≤ b' := (Finset.mem_Icc.mp hb'_Icc).1
    have hb'_le : b' ≤ b_c := (Finset.mem_Icc.mp hb'_Icc).2
    have hb'_gap : b_c + 1 - b' ≤ 2 * h + 1 := by omega
    have hb'_not_out : ¬ devOutEvent dep none b' (t0 b') p := fun ho =>
      hb'_notOut ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hb'_Icc, ho⟩)
    have hb'_in_win : b' ∈ Finset.Icc (b_n - (D + 2 * h)) (b_n + D) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine hmed_le.trans ?_
    -- Split `capDevResid b' - center` into safeReport error + within-window clock slip
    have htri : |capDevResid dep p knobs b' - center|
        ≤ |safeCapReport cfg knobs (rs (w.source.handed b')) (w.source.reported b') - rs (t0 b')|
          + |(rs (t0 b') - rs (t0 b_c)) - (((b' : ℝ) - (b_c : ℝ)) * cfg.blockDur)| := by
      have hrew : capDevResid dep p knobs b' - center
          = (safeCapReport cfg knobs (rs (w.source.handed b')) (w.source.reported b') - rs (t0 b'))
            + ((rs (t0 b') - rs (t0 b_c)) - (((b' : ℝ) - (b_c : ℝ)) * cfg.blockDur)) := by
        unfold capDevResid; dsimp only [center, rs, t0]; ring
      rw [hrew]; exact abs_add_le _ _
    have hsafe := cap_t0_mem_safeCapReport_Icc dep p hk hkept hb'_le hb'_gap
    have hrep_le : |safeCapReport cfg knobs (rs (w.source.handed b')) (w.source.reported b') - rs (t0 b')|
        ≤ |w.source.reported b' - rs (t0 b')| := by
      unfold safeCapReport; dsimp only
      exact abs_safeDevReport_sub_le_of_mem hsafe.1 hsafe.2
    -- Clean report error at `b'` (with sharpened `devPBiasBlWinSq` and `devBiasStepWinSq`)
    have hrep_clean : |w.source.reported b' - rs (t0 b')|
        ≤ devQErrEnv p none
          + Real.sqrt (capGpWinMaxSq dep knobs b_n p)
          + Real.sqrt (capPBiasBlWinSq dep knobs b_n p)
          + Real.sqrt (capBiasStepWinSq dep knobs b_n p) := by
      have hdiff_eq : w.source.reported b' - rs (t0 b')
          = PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep none b'
              (t0 b') (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b') := by
        have ht0_eq : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * dep.devBlockSize none)
            = t0 b' := by dsimp only [t0]; rw [hcb_eq]; rfl
        change (rs (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * dep.devBlockSize none))
            + PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep none b'
                (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * dep.devBlockSize none))
                (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b')) - rs (t0 b') = _
        rw [ht0_eq]; ring
      rw [hdiff_eq]
      unfold PathSample.devTotalReportErr
      dsimp only
      have hout0 : (if (extractDyn p.2) (.devOutU none b')
            < (1 / 2 : ℝ) * sigmoid ((-5 + 2 / 5 * PathSample.xiOs (extractHyper p.1) (PathSample.devHost dep none)
                + 3 / 10 * (extractHyper p.1) (.devRegimeParam none 4
                    (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep none) (t0 b'))))
                + 1 / 2 * Real.tanh (PathSample.devGP (extractHyper p.1) none 2 (t0 b')))
          then PathSample.logNorm (Real.log 1) (3 / 5)
              ((extractHyper p.1) (.devRegimeParam none 5
                (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep none) (t0 b'))))
              * (extractDyn p.2) (.devOutJumpG none b')
          else 0) = 0 := ite_eq_right hb'_not_out
      dsimp +instances only [ProofPrior.law, proofPrior, DeviceDraw.outlierProbability, DeviceDraw.outlierSize]
      rw [hout0, add_zero]
      have hq_le := abs_devQErr_le_env p none (t0 b')
      have hgp_le : |devGpErrAt dep none (t0 b') p| ≤ Real.sqrt (capGpWinMaxSq dep knobs b_n p) := by
        have hsq : (devGpErrAt dep none (t0 b') p) ^ 2 ≤ capGpWinMaxSq dep knobs b_n p :=
          Finset.le_sup' (f := fun j => (devGpErrAt dep none (t0 j) p) ^ 2) hb'_in_win
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      set q := PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b'
      have ht0_le_q : t0 b' ≤ q := by
        have h1 : t0 b' ≤ w.source.capture ((b' + 1) * dep.devBlockSize none - 1) := by
          refine w.source.capture_strictMono.monotone ?_
          rw [hcb_eq, add_mul, one_mul]; omega
        have h2 : w.source.capture ((b' + 1) * dep.devBlockSize none - 1) ≤ q := by
          unfold q PathSample.capturePrePause
          exact (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg _ _ dep none b' _)).trans
            (le_fifoMax (fun j =>
              let lastCap := PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((j + 1) * dep.devBlockSize none - 1)
              lastCap + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none j lastCap) b')
        exact h1.trans h2
      have hhand_eq : w.source.handed b' = q + backlog (PathSample.hostPaused (extractHyper p.1)
          (extractDyn p.2) dep.sender) q := rfl
      have hkept_lt : w.source.handed b_c < w.source.capture ((b_c + dep.captureBuffer) * cfg.capBlock) := by
        have h1 := of_decide_eq_true hkept; rwa [hcb_eq]
      have hhand_le : w.source.handed b' ≤ w.source.handed b_c := w.source.handed_mono hb'_le
      have hbl_le : backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender) q
          ≤ Real.exp maxClockLogRate * capClampSpan cfg (2 * h + 1) := by
        have hidx_le : b' * cfg.capBlock ≤ (b_c + dep.captureBuffer) * cfg.capBlock :=
          Nat.mul_le_mul_right _ (by omega)
        have hdt := (unifiedWorld_capture_sub_bounds dep p hidx_le).2
        have hnum : ((((b_c + dep.captureBuffer) * cfg.capBlock : ℕ) : ℝ) - ((b' * cfg.capBlock : ℕ) : ℝ))
              / dep.rate ≤ capClampSpan cfg (2 * h + 1) := by
          have hnat : (b_c + dep.captureBuffer) * cfg.capBlock - b' * cfg.capBlock
              ≤ (dep.captureBuffer + (2 * h + 1)) * cfg.capBlock := by
            rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right _ (by omega)
          have hcast : ((((b_c + dep.captureBuffer) * cfg.capBlock : ℕ) : ℝ)
                - ((b' * cfg.capBlock : ℕ) : ℝ))
              ≤ (((dep.captureBuffer + (2 * h + 1)) * cfg.capBlock : ℕ) : ℝ) := by
            rw [← Nat.cast_sub hidx_le]; exact Nat.cast_le.mpr hnat
          refine (div_le_div_of_nonneg_right hcast dep.rate_pos.le).trans_eq ?_
          unfold capClampSpan AlgConfig.capBufDur AlgConfig.blockDur
          dsimp only [sAdd, sMul, AlgScalar.ofNat]; push_cast
          change ((dep.captureBuffer : ℝ) + (2 * (h : ℝ) + 1)) * (cfg.capBlock : ℝ) / dep.rate
            = (dep.captureBuffer : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
              + (2 * (h : ℝ) + 1) * ((cfg.capBlock : ℝ) / dep.rate)
          ring
        have hdt2 := hdt.trans (mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le)
        linarith
      have hle_t1 : t0 (b_n - (D + 2 * h)) ≤ t0 b' :=
        w.source.capture_strictMono.monotone (Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hb'_in_win).1)
      have hle_t2 : t0 b' ≤ t0 (b_n + D) :=
        w.source.capture_strictMono.monotone (Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hb'_in_win).2)
      have hq_lo : t0 (b_n - (D + 2 * h)) ≤ q := hle_t1.trans ht0_le_q
      have hq_hi : q ≤ t0 (b_n + D + dep.captureBuffer) := by
        have h1 : q ≤ w.source.capture ((b_c + dep.captureBuffer) * cfg.capBlock) := by
          linarith [backlog_nonneg (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender) q]
        have h2 : w.source.capture ((b_c + dep.captureBuffer) * cfg.capBlock)
            ≤ t0 (b_n + D + dep.captureBuffer) :=
          w.source.capture_strictMono.monotone (Nat.mul_le_mul_right _ (by omega))
        exact h1.trans h2
      have hB_nn : 0 ≤ Real.exp maxClockLogRate * capClampSpan cfg (2 * h + 1) := by
        have hbd_nn : 0 ≤ cfg.blockDur := div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
        have hsp_nn : 0 ≤ capClampSpan cfg (2 * h + 1) := by
          change 0 ≤ cfg.capBufDur + ((2 * h + 1 : ℕ) : ℝ) * cfg.blockDur
          exact add_nonneg (cfg_capBufDur_nonneg dep) (mul_nonneg (Nat.cast_nonneg _) hbd_nn)
        exact mul_nonneg (Real.exp_pos _).le hsp_nn
      have hpB_mul : |PathSample.logNorm (Real.log (1 / 200)
            + 3 / 5 * PathSample.xiOs (extractHyper p.1) dep.sender) (2 / 5)
            ((extractHyper p.1) (.devRegimeParam none 6
              (PathSample.hostRegime (extractHyper p.1) dep.sender (t0 b'))))
            * Real.tanh ((extractHyper p.1) (.devRegimeParam none 7
              (PathSample.hostRegime (extractHyper p.1) dep.sender (t0 b'))))
            * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender) q|
          ≤ Real.sqrt (capPBiasBlWinSq dep knobs b_n p) :=
        abs_devPBias_mul_backlog_le_sqrt dep none hB_nn
          (τ_lo := fun u => PathSample.captureAt (extractHyper u.1) (extractDyn u.2) dep
            ((b_n - (D + 2 * h)) * cfg.capBlock))
          (τ_hi_reg := fun u => PathSample.captureAt (extractHyper u.1) (extractDyn u.2) dep
            ((b_n + D) * cfg.capBlock))
          (τ_hi := fun u => PathSample.captureAt (extractHyper u.1) (extractDyn u.2) dep
            ((b_n + D + dep.captureBuffer) * cfg.capBlock))
          p hle_t1 hle_t2 hq_lo hq_hi hbl_le
      have hdb_le : |PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep none (t0 b')|
          ≤ Real.sqrt (capBiasStepWinSq dep knobs b_n p) :=
        abs_devBiasStep_le_sqrt_winSq dep none
          (τ_lo := fun u => PathSample.captureAt (extractHyper u.1) (extractDyn u.2) dep
            ((b_n - (D + 2 * h)) * cfg.capBlock))
          (τ_hi := fun u => PathSample.captureAt (extractHyper u.1) (extractDyn u.2) dep
            ((b_n + D) * cfg.capBlock))
          p hle_t1 hle_t2
      have htri4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
        (abs_add_le (a + b + c) d).trans
          (add_le_add ((abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)) le_rfl)
      have hsum : |devGpErrAt dep none (t0 b') p
          + PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) ((extractHyper p.1) (.devQuantStepG none))
            * (Int.fract (t0 b' / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
                ((extractHyper p.1) (.devQuantStepG none)) + (extractDyn p.2) (.devQuantU none 0)) - 1 / 2)
          + PathSample.logNorm (Real.log (1 / 200)
              + 3 / 5 * PathSample.xiOs (extractHyper p.1) dep.sender) (2 / 5)
              ((extractHyper p.1) (.devRegimeParam none 6
                (PathSample.hostRegime (extractHyper p.1) dep.sender (t0 b'))))
              * Real.tanh ((extractHyper p.1) (.devRegimeParam none 7
                (PathSample.hostRegime (extractHyper p.1) dep.sender (t0 b'))))
              * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender) q
          + PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep none (t0 b')|
          ≤ |devGpErrAt dep none (t0 b') p|
            + |PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) ((extractHyper p.1) (.devQuantStepG none))
              * (Int.fract (t0 b' / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
                  ((extractHyper p.1) (.devQuantStepG none)) + (extractDyn p.2) (.devQuantU none 0)) - 1 / 2)|
            + |PathSample.logNorm (Real.log (1 / 200)
                + 3 / 5 * PathSample.xiOs (extractHyper p.1) dep.sender) (2 / 5)
                ((extractHyper p.1) (.devRegimeParam none 6
                  (PathSample.hostRegime (extractHyper p.1) dep.sender (t0 b'))))
                * Real.tanh ((extractHyper p.1) (.devRegimeParam none 7
                  (PathSample.hostRegime (extractHyper p.1) dep.sender (t0 b'))))
                * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender) q|
            + |PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep none (t0 b')| :=
        htri4 _ _ _ _
      exact (hsum.trans (add_le_add (add_le_add (add_le_add hgp_le hq_le) hpB_mul) hdb_le)).trans_eq
        (by ring)
    -- Within-window clock slip `b' → b_c` (`|b' - b_c| ≤ 2 * h`)
    have hslip : |(rs (t0 b') - rs (t0 b_c)) - (((b' : ℝ) - (b_c : ℝ)) * cfg.blockDur)|
        ≤ Real.exp (2 * maxClockLogRate)
          * (hostClockRateEnv p dep.sender + devClockRateEnv dep p none)
          * ((2 * h : ℕ) : ℝ) * cfg.blockDur := by
      have h1 := capture_clockSlip_abs_le_env dep p (b_c * cfg.capBlock) (b' * cfg.capBlock)
      have hcast : (((b' * cfg.capBlock : ℕ) : ℝ) - ((b_c * cfg.capBlock : ℕ) : ℝ)) / dep.rate
          = ((b' : ℝ) - (b_c : ℝ)) * cfg.blockDur := by
        unfold AlgConfig.blockDur; push_cast
        change ((b' : ℝ) * (cfg.capBlock : ℝ) - (b_c : ℝ) * (cfg.capBlock : ℝ)) / dep.rate
          = ((b' : ℝ) - (b_c : ℝ)) * ((cfg.capBlock : ℝ) / dep.rate)
        ring
      have habs_cast : |((b' * cfg.capBlock : ℕ) : ℝ) - ((b_c * cfg.capBlock : ℕ) : ℝ)| / dep.rate
          ≤ ((2 * h : ℕ) : ℝ) * cfg.blockDur := by
        have hle_nat : b_c - b' ≤ 2 * h := by omega
        have hsub : |((b' * cfg.capBlock : ℕ) : ℝ) - ((b_c * cfg.capBlock : ℕ) : ℝ)|
            = ((b_c - b' : ℕ) : ℝ) * (cfg.capBlock : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hb'_le))),
            ← Nat.cast_sub (Nat.mul_le_mul_right _ hb'_le), ← Nat.sub_mul, Nat.cast_mul]
        rw [hsub, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_nat)
          (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
      rw [hcast] at h1
      have hη_nn : 0 ≤ Real.exp (2 * maxClockLogRate)
          * (hostClockRateEnv p dep.sender + devClockRateEnv dep p none) :=
        mul_nonneg (Real.exp_pos _).le (add_nonneg (hostClockRateEnv_nonneg p dep.sender)
          ((hostClockRateEnv_nonneg p (PathSample.devHost dep none)).trans (le_max_left _ _)))
      have h2 := h1.trans (mul_le_mul_of_nonneg_left habs_cast hη_nn)
      linarith only [h2]
    unfold capCleanEnv; dsimp only; linarith only [htri, hrep_le, hrep_clean, hslip]

/-- **Deterministic domination of `|capTimeX - r_s(capture n)|` by `capDevErrSup`:**
for every frame `n`, kept capture block `b_c`, and fractional index `x` satisfying the
`unifiedTightSolution_playTime_sub_canonical_le` bounds! -/
theorem abs_capTimeX_sub_capture_le_capDevErrSup [DecidableEq H] (dep : Deployment H R)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    {n b_c : ℕ} {x : ℝ}
    (hkept : (unifiedWorld dep p).source.kept b_c = true)
    (hdist : |(n : ℝ) - x| < 2)
    (hdepth : |((b_c * (AlgConfig.ofDeployment dep).capBlock : ℕ) : ℝ) - x|
      ≤ (knobs.maxLat + knobs.lqrClampDur + (AlgConfig.ofDeployment dep).capBufDur) * dep.rate) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let capTimeX := sAdd (capReadExact dep p knobs b_c)
      (sMul (sSub x (AlgScalar.ofNat (b_c * cfg.capBlock))) (sDiv s1 cfg.rate))
    |capTimeX - (w.clock dep.sender).read (w.source.capture n)|
      ≤ capDevErrSup dep knobs p n := by
  intro w cfg capTimeX
  set b_n := n / cfg.capBlock
  set D := capRefRadius dep knobs
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hcb_pos : 0 < cfg.capBlock := hcb_eq ▸ dep.devBlockSize_pos none
  have hcb_posR : (0 : ℝ) < (cfg.capBlock : ℝ) := Nat.cast_pos.mpr hcb_pos
  have hbd_pos : 0 < cfg.blockDur := by
    unfold AlgConfig.blockDur; exact div_pos hcb_posR dep.rate_pos
  have hbn_diff : |(n : ℝ) - ((b_n * cfg.capBlock : ℕ) : ℝ)| ≤ (cfg.capBlock : ℝ) := by
    have h1 : b_n * cfg.capBlock ≤ n := Nat.div_mul_le_self n cfg.capBlock
    have h2 : n < b_n * cfg.capBlock + cfg.capBlock := by
      have ha := Nat.div_add_mod n cfg.capBlock
      have hm := Nat.mod_lt n hcb_pos
      rw [mul_comm] at ha; dsimp only [b_n]; omega
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h1))]
    have h2R : (n : ℝ) < ((b_n * cfg.capBlock : ℕ) : ℝ) + (cfg.capBlock : ℝ) := by exact_mod_cast h2
    linarith
  have hbc_bn_R : |((b_c : ℝ) - (b_n : ℝ))| ≤ (D : ℝ) := by
    have h1 : |((b_c * cfg.capBlock : ℕ) : ℝ) - ((b_n * cfg.capBlock : ℕ) : ℝ)|
        ≤ (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) * dep.rate + 2 + (cfg.capBlock : ℝ) := by
      have hrew : ((b_c * cfg.capBlock : ℕ) : ℝ) - ((b_n * cfg.capBlock : ℕ) : ℝ)
          = (((b_c * cfg.capBlock : ℕ) : ℝ) - x) + (x - (n : ℝ))
            + ((n : ℝ) - ((b_n * cfg.capBlock : ℕ) : ℝ)) := by ring
      rw [hrew]
      have htri := (abs_add_le ((((b_c * cfg.capBlock : ℕ) : ℝ) - x) + (x - (n : ℝ)))
          ((n : ℝ) - ((b_n * cfg.capBlock : ℕ) : ℝ))).trans
        (add_le_add (abs_add_le (((b_c * cfg.capBlock : ℕ) : ℝ) - x) (x - (n : ℝ))) le_rfl)
      rw [abs_sub_comm x (n : ℝ)] at htri
      linarith
    have hmul : |((b_c : ℝ) - (b_n : ℝ))| * (cfg.capBlock : ℝ)
        = |((b_c * cfg.capBlock : ℕ) : ℝ) - ((b_n * cfg.capBlock : ℕ) : ℝ)| := by
      rw [← abs_of_pos hcb_posR, ← abs_mul]; congr 1; push_cast; ring
    have hdiv : |((b_c : ℝ) - (b_n : ℝ))|
        ≤ (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) / cfg.blockDur + 3 := by
      rw [← mul_le_mul_iff_left₀ hcb_posR, hmul]
      have h2cb : (2 : ℝ) ≤ 2 * (cfg.capBlock : ℝ) := by
        have : (1 : ℝ) ≤ (cfg.capBlock : ℝ) := by exact_mod_cast hcb_pos
        linarith
      have heq : ((knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) / cfg.blockDur + 3) * (cfg.capBlock : ℝ)
          = (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) * dep.rate + 3 * (cfg.capBlock : ℝ) := by
        unfold AlgConfig.blockDur
        change ((knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) / ((cfg.capBlock : ℝ) / dep.rate) + 3)
            * (cfg.capBlock : ℝ) = _
        field_simp [hcb_posR.ne', dep.rate_pos.ne']
      linarith
    have hD_ge : (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) / cfg.blockDur + 3 ≤ (D : ℝ) := by
      dsimp only [D]; unfold capRefRadius; dsimp only; push_cast
      linarith [Nat.le_ceil ((knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) / cfg.blockDur)]
    exact hdiv.trans hD_ge
  have hbc_lo : b_n - D ≤ b_c := by
    have h1 : (b_n : ℝ) - (b_c : ℝ) ≤ (D : ℝ) := by
      have := (abs_le.mp hbc_bn_R).1; linarith
    have h2 : (b_n : ℝ) ≤ ((b_c + D : ℕ) : ℝ) := by push_cast; linarith
    have h3 : b_n ≤ b_c + D := by exact_mod_cast h2
    omega
  have hbc_hi : b_c ≤ b_n + D := by
    have h1 : (b_c : ℝ) ≤ ((b_n + D : ℕ) : ℝ) := by
      have := (abs_le.mp hbc_bn_R).2; push_cast; linarith
    exact_mod_cast h1
  have hread := abs_capReadExact_sub_le_capReadErrSup dep hk p hkept hbc_lo hbc_hi
  have hslip0 := capture_clockSlip_abs_le_env dep p n (b_c * cfg.capBlock)
  have hdist_n_bc : |((b_c * cfg.capBlock : ℕ) : ℝ) - (n : ℝ)| / dep.rate
      ≤ knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur + 2 / dep.rate := by
    have htri : |((b_c * cfg.capBlock : ℕ) : ℝ) - (n : ℝ)|
        ≤ (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) * dep.rate + 2 := by
      have hrew : ((b_c * cfg.capBlock : ℕ) : ℝ) - (n : ℝ)
          = (((b_c * cfg.capBlock : ℕ) : ℝ) - x) + (x - (n : ℝ)) := by ring
      rw [hrew]; have := abs_add_le (((b_c * cfg.capBlock : ℕ) : ℝ) - x) (x - (n : ℝ))
      rw [abs_sub_comm x (n : ℝ)] at this; linarith
    refine (div_le_div_of_nonneg_right htri dep.rate_pos.le).trans_eq ?_
    field_simp [dep.rate_pos.ne']
  have hη_nn : 0 ≤ Real.exp (2 * maxClockLogRate)
      * (hostClockRateEnv p dep.sender + devClockRateEnv dep p none) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (hostClockRateEnv_nonneg p dep.sender)
      ((hostClockRateEnv_nonneg p (PathSample.devHost dep none)).trans (le_max_left _ _)))
  have hslip : |(w.clock dep.sender).read (w.source.capture (b_c * cfg.capBlock))
        - (w.clock dep.sender).read (w.source.capture n)
        - (((b_c * cfg.capBlock : ℕ) : ℝ) - (n : ℝ)) / dep.rate|
      ≤ capRefSlipEnv dep knobs p :=
    hslip0.trans (mul_le_mul_of_nonneg_left hdist_n_bc hη_nn)
  have hxn_div : |(x - (n : ℝ)) / dep.rate| ≤ 2 / dep.rate := by
    rw [abs_div, abs_of_pos dep.rate_pos, abs_sub_comm]
    exact div_le_div_of_nonneg_right hdist.le dep.rate_pos.le
  have hrew : capTimeX - (w.clock dep.sender).read (w.source.capture n)
      = (capReadExact dep p knobs b_c
            - (w.clock dep.sender).read (w.source.capture (b_c * cfg.capBlock)))
        + ((w.clock dep.sender).read (w.source.capture (b_c * cfg.capBlock))
            - (w.clock dep.sender).read (w.source.capture n)
            - (((b_c * cfg.capBlock : ℕ) : ℝ) - (n : ℝ)) / dep.rate)
        + (x - (n : ℝ)) / dep.rate := by
    dsimp only [capTimeX]
    change capReadExact dep p knobs b_c + (x - ((b_c * cfg.capBlock : ℕ) : ℝ)) * (1 / dep.rate)
        - (w.clock dep.sender).read (w.source.capture n) = _
    ring
  rw [hrew]
  have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
    (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  unfold capDevErrSup; linarith [htri3 (capReadExact dep p knobs b_c
      - (w.clock dep.sender).read (w.source.capture (b_c * cfg.capBlock)))
    ((w.clock dep.sender).read (w.source.capture (b_c * cfg.capBlock))
      - (w.clock dep.sender).read (w.source.capture n)
      - (((b_c * cfg.capBlock : ℕ) : ℝ) - (n : ℝ)) / dep.rate)
    ((x - (n : ℝ)) / dep.rate)]

private theorem measurable_capDevRegimeParam [DecidableEq H] (dep : Deployment H R) (idx : Fin 8)
    (b' : ℕ) (off : ℤ) :
    Measurable fun p : UnifiedSpace H R =>
      p.1 (.devRegimeParam none idx (PathSample.hostRegime (extractHyper p.1) dep.sender
        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          (b' * (AlgConfig.ofDeployment dep).capBlock)) + off)) := by
  have hm_cap : Measurable fun p : UnifiedSpace H R =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        (b' * (AlgConfig.ofDeployment dep).capBlock) :=
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).capture _
  have hm_M := (fp_measurable_hostRegime dep.sender hm_cap).add (measurable_const (a := off))
  have hm_prod : Measurable fun q : UnifiedSpace H R × ℤ => q.1.1 (.devRegimeParam none idx q.2) :=
    measurable_from_prod_countable_left (f := fun q : UnifiedSpace H R × ℤ =>
        q.1.1 (.devRegimeParam none idx q.2)) fun k : ℤ =>
      (measurable_pi_apply (HyperCoord.devRegimeParam none idx k : HyperCoord H R)).comp
        measurable_fst
  exact hm_prod.comp (measurable_id.prodMk hm_M)

private theorem measurable_capGpErrAt [DecidableEq H] (dep : Deployment H R) (b' : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      devGpErrAt dep none
        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          (b' * (AlgConfig.ofDeployment dep).capBlock)) p := by
  have hm_cap : Measurable fun p : UnifiedSpace H R =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        (b' * (AlgConfig.ofDeployment dep).capBlock) :=
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).capture _
  unfold devGpErrAt PathSample.logNorm PathSample.devGP PathSample.devHost
    extractHyper extractHyperCoord extractDyn extractDynCoord
  dsimp only
  have hm_reg : ∀ idx : Fin 8, Measurable fun p : UnifiedSpace H R =>
      p.1 (.devRegimeParam none idx (PathSample.hostRegime (extractHyper p.1) dep.sender
        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          (b' * (AlgConfig.ofDeployment dep).capBlock)))) := fun idx => by
    have heq : (fun p : UnifiedSpace H R =>
          p.1 (.devRegimeParam none idx (PathSample.hostRegime (extractHyper p.1) dep.sender
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              (b' * (AlgConfig.ofDeployment dep).capBlock)) + (0 : ℤ))))
        = fun p => p.1 (.devRegimeParam none idx (PathSample.hostRegime (extractHyper p.1) dep.sender
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              (b' * (AlgConfig.ofDeployment dep).capBlock)))) :=
      funext fun p => congrArg (fun z => p.1 (.devRegimeParam none idx z)) (by omega)
    exact heq ▸ measurable_capDevRegimeParam dep idx b' 0
  have hm_sig : Measurable sigmoid := by
    unfold sigmoid; exact (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv
  have hm_dgp : Measurable fun p : UnifiedSpace H R =>
      stationaryPath 1 1 (p.1 (.devModGP none 1))
        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          (b' * (AlgConfig.ofDeployment dep).capBlock)
          / Real.exp (Real.log 120 + 3 / 5 * p.1 (.devModTimeG none 1))) :=
    (measurable_stationaryPath_uncurry 1 1).comp
      (((measurable_pi_apply (HyperCoord.devModGP none 1 : HyperCoord H R)).comp measurable_fst).prodMk
        (hm_cap.div (by fun_prop)))
  have hm_rgp : Measurable fun p : UnifiedSpace H R =>
      stationaryPath 1 1 (p.2 (.devReportGP none))
        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          (b' * (AlgConfig.ofDeployment dep).capBlock)
          / Real.exp (Real.log 2 + 3 / 5 * p.1 (.devReportTimeG none))) :=
    (measurable_stationaryPath_uncurry 1 1).comp
      (((measurable_pi_apply (DynCoord.devReportGP none : DynCoord H R)).comp measurable_snd).prodMk
        (hm_cap.div (by fun_prop)))
  exact ((Real.measurable_exp.comp (measurable_const.add (measurable_const.mul (hm_reg 2)))).mul
    (Real.measurable_exp.comp ((hm_sig.comp (measurable_const.add (measurable_const.mul (hm_reg 3)))).mul
      (continuous_tanh.measurable.comp hm_dgp)))).mul hm_rgp

private theorem measurable_capGpWinMaxSq [DecidableEq H] (dep : Deployment H R) (knobs : TightKnobs ℝ)
    (b_n : ℕ) :
    Measurable fun p : UnifiedSpace H R => capGpWinMaxSq dep knobs b_n p := by
  let D := capRefRadius dep knobs
  let h := knobs.devWinHalf
  let I := Finset.Icc (b_n - (D + 2 * h)) (b_n + D)
  have hne : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let g : ℕ → UnifiedSpace H R → ℝ := fun b' p =>
    (devGpErrAt dep none (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
      (b' * (AlgConfig.ofDeployment dep).capBlock)) p) ^ 2
  have hrew : (fun p : UnifiedSpace H R => capGpWinMaxSq dep knobs b_n p) = I.sup' hne g :=
    funext fun p => (Finset.sup'_apply hne g p).symm
  rw [hrew]
  exact Finset.measurable_sup' hne fun b' _ => (measurable_capGpErrAt dep b').pow_const 2

private theorem measurable_capCleanEnv [DecidableEq H] (dep : Deployment H R) (knobs : TightKnobs ℝ)
    (b_n : ℕ) :
    Measurable fun p : UnifiedSpace H R => capCleanEnv dep knobs p b_n := by
  have hm_cap : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        (b' * (AlgConfig.ofDeployment dep).capBlock) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).capture _
  have hm_q : Measurable fun p : UnifiedSpace H R => devQErrEnv p none := by
    unfold devQErrEnv; fun_prop
  have hm_gp : Measurable fun p : UnifiedSpace H R => capGpWinMaxSq dep knobs b_n p :=
    measurable_capGpWinMaxSq dep knobs b_n
  have hm_pb : Measurable fun p : UnifiedSpace H R => capPBiasBlWinSq dep knobs b_n p :=
    measurable_devPBiasBlWinSq dep none _ (hm_cap _) (hm_cap _) (hm_cap _)
  have hm_db : Measurable fun p : UnifiedSpace H R => capBiasStepWinSq dep knobs b_n p :=
    measurable_devBiasStepWinSq dep none (hm_cap _) (hm_cap _)
  have hm_hce : Measurable fun p : UnifiedSpace H R => hostClockRateEnv p dep.sender := by
    unfold hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.logNorm
      extractHyper extractHyperCoord extractDyn extractDynCoord
    fun_prop
  have hm_dce : Measurable fun p : UnifiedSpace H R => devClockRateEnv dep p none := by
    unfold devClockRateEnv ownDevClockRateEnv PathSample.devHost PathSample.devSkewScale
      PathSample.devWanderAmp PathSample.logNorm extractHyper extractHyperCoord extractDyn extractDynCoord
    exact hm_hce.max (by fun_prop)
  unfold capCleanEnv; dsimp only
  exact (((hm_q.add (Real.continuous_sqrt.measurable.comp hm_gp)).add
    (Real.continuous_sqrt.measurable.comp hm_pb)).add
    (Real.continuous_sqrt.measurable.comp hm_db)).add
    (((measurable_const.mul (hm_hce.add hm_dce)).mul measurable_const).mul measurable_const)

private theorem measurable_capRefSlipEnv (dep : Deployment H R) (knobs : TightKnobs ℝ) :
    Measurable fun p : UnifiedSpace H R => capRefSlipEnv dep knobs p := by
  have hm_hce : Measurable fun p : UnifiedSpace H R => hostClockRateEnv p dep.sender := by
    unfold hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.logNorm
      extractHyper extractHyperCoord extractDyn extractDynCoord
    fun_prop
  have hm_dce : Measurable fun p : UnifiedSpace H R => devClockRateEnv dep p none := by
    unfold devClockRateEnv ownDevClockRateEnv PathSample.devHost PathSample.devSkewScale
      PathSample.devWanderAmp PathSample.logNorm extractHyper extractHyperCoord extractDyn extractDynCoord
    exact hm_hce.max (by fun_prop)
  unfold capRefSlipEnv; dsimp only
  exact (measurable_const.mul (hm_hce.add hm_dce)).mul measurable_const

private theorem unified_capCleanEnv_sq_le [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (b_n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let D := capRefRadius dep knobs
    let h := knobs.devWinHalf
    let L_win : ℕ := 2 * D + 2 * h + 1
    let W_cap : ℝ := Real.exp maxClockLogRate * ((2 * D + 2 * h : ℕ) : ℝ) * cfg.blockDur
    let W_cap_inc : ℝ := Real.exp maxClockLogRate
      * ((2 * D + 2 * h + dep.captureBuffer : ℕ) : ℝ) * cfg.blockDur
    let B_cap : ℝ := Real.exp maxClockLogRate * capClampSpan cfg (2 * h + 1)
    let cleanRms : ℝ :=
      Real.sqrt fpDevQErrSq
      + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
      + Real.sqrt (fpPBiasBacklogSq B_cap W_cap W_cap_inc)
      + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_cap * (1 + fpHostSwRateMean * W_cap))
      + Real.exp (2 * maxClockLogRate) * ((2 * h : ℕ) : ℝ) * cfg.blockDur
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((capCleanEnv dep knobs p b_n) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (cleanRms ^ 2) := by
  intro cfg D h L_win W_cap W_cap_inc B_cap cleanRms
  have hm_cap : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).capture (b' * cfg.capBlock)
  have hbd_nn : 0 ≤ cfg.blockDur := div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  have hsp_nn : 0 ≤ capClampSpan cfg (2 * h + 1) := by
    change 0 ≤ cfg.capBufDur + ((2 * h + 1 : ℕ) : ℝ) * cfg.blockDur
    exact add_nonneg (cfg_capBufDur_nonneg dep) (mul_nonneg (Nat.cast_nonneg _) hbd_nn)
  have hB_nn : 0 ≤ B_cap := mul_nonneg (Real.exp_pos _).le hsp_nn
  have hWcap_nn : 0 ≤ W_cap := by dsimp only [W_cap]; positivity
  have hWinc_nn : 0 ≤ W_cap_inc := by dsimp only [W_cap_inc]; positivity
  -- Component 1: `devQErrEnv`
  have hQ_sq : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((devQErrEnv p none) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevQErrSq := (unified_devQErrEnv_sq_lintegral_eq none).le
  -- Component 2: `√(capGpWinMaxSq)` using sharpened `fpDevGpErrPow6Sharp` (`40.8×` smaller 6th moment!)
  have hGP_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((Real.sqrt (capGpWinMaxSq dep knobs b_n p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ)) := by
    let I := Finset.Icc (b_n - (D + 2 * h)) (b_n + D)
    have hne : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
    have hnn : ∀ p, 0 ≤ capGpWinMaxSq dep knobs b_n p := fun p => by
      obtain ⟨b0, hb0⟩ := hne
      exact (sq_nonneg _).trans (Finset.le_sup' (f := fun b' =>
        (devGpErrAt dep none (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          (b' * cfg.capBlock)) p) ^ 2) hb0)
    have hrew : ∀ p, (Real.sqrt (capGpWinMaxSq dep knobs b_n p)) ^ 2 = capGpWinMaxSq dep knobs b_n p :=
      fun p => Real.sq_sqrt (hnn p)
    simp_rw [hrew]
    have hfp6_pos : 0 < fpDevGpErrPow6Sharp := fpDevGpErrPow6Sharp_pos
    have hcube : ∀ p, (capGpWinMaxSq dep knobs b_n p) ^ 3
        ≤ ∑ b' ∈ I, (devGpErrAt dep none
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p) ^ 6 := fun p => by
      obtain ⟨b0, hb0, hmax⟩ := Finset.exists_mem_eq_sup' hne fun b' =>
        (devGpErrAt dep none (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          (b' * cfg.capBlock)) p) ^ 2
      have h1 : capGpWinMaxSq dep knobs b_n p
          = (devGpErrAt dep none (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              (b0 * cfg.capBlock)) p) ^ 2 := hmax
      rw [h1, show ((devGpErrAt dep none (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
            (b0 * cfg.capBlock)) p) ^ 2) ^ 3
          = (devGpErrAt dep none (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              (b0 * cfg.capBlock)) p) ^ 6 by ring]
      exact Finset.single_le_sum (f := fun b' =>
        (devGpErrAt dep none (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          (b' * cfg.capBlock)) p) ^ 6) (fun b' _ => by positivity) hb0
    have hcard : (I.card : ℝ) ≤ (L_win : ℝ) := by
      have : I.card ≤ L_win := by dsimp only [I, L_win]; rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hm_gp : ∀ b' ∈ I, Measurable fun p : UnifiedSpace H R =>
        devGpErrAt dep none (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          (b' * cfg.capBlock)) p := fun b' _ => measurable_capGpErrAt dep b'
    have h6 : ∀ b' ∈ I, ∫⁻ p, ENNReal.ofReal ((devGpErrAt dep none
          (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p) ^ 6)
        ∂unifiedMeasure ≤ ENNReal.ofReal fpDevGpErrPow6Sharp := fun b' _ =>
      unified_devGpErr_pow6_sharp_le dep none (hm_cap b')
        (fun θ ω₁ ω₂ hne' => captureAt_eq_of_dyn_eq dep _ (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (hne' _ (by simp)) (fun k => hne' _ (by simp)))
        (fun θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
        (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
        (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
    have hmax_bd := lintegral_finset_max_sq_le_pow6 I hm_gp hfp6_pos h6
      (measurable_capGpWinMaxSq dep knobs b_n) hnn hcube
    refine hmax_bd.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hcard hfp6_pos.le) (by norm_num)
  have hcap_span := bias_capture_span dep
  -- Component 3: `√(capPBiasBlWinSq)` via `unified_devPBiasBlWinSq_le`!
  have hPB_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((Real.sqrt (capPBiasBlWinSq dep knobs b_n p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpPBiasBacklogSq B_cap W_cap W_cap_inc) := by
    have hle_inc : ∀ p : UnifiedSpace H R,
        PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b_n - (D + 2 * h)) * cfg.capBlock)
          ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              ((b_n + D + dep.captureBuffer) * cfg.capBlock) := fun p =>
      (PathSample.captureAt_strictMono _ _ (extractRegular p.1 p.2) dep).monotone
        (Nat.mul_le_mul_right _ (by omega))
    have hrew : ∀ p, (Real.sqrt (capPBiasBlWinSq dep knobs b_n p)) ^ 2 = capPBiasBlWinSq dep knobs b_n p :=
      fun p => Real.sq_sqrt (devPBiasBlWinSq_nonneg dep none hB_nn
        (τ_hi_reg := fun q => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
          ((b_n + D) * cfg.capBlock)) hle_inc p)
    simp_rw [hrew]
    let _ : DecidablePred (isHostPauseHyperCoord (R := R) (PathSample.devHost dep none)) := Classical.decPred _
    let _ : DecidablePred (isHostPauseDynCoord (R := R) (PathSample.devHost dep none)) := Classical.decPred _
    have hcap_ind : ∀ (n : ℕ) u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
        PathSample.captureAt
            (extractHyper ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep none))
              (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h)))
            (extractDyn ((splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep none))
              (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))) dep n
          = PathSample.captureAt
            (extractHyper ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep none))
              (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h)))
            (extractDyn ((splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep none))
              (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d))) dep n := by
      intro n u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d
      have hnh : ∀ {c : HyperCoord H R}, ¬ isHostPauseHyperCoord (R := R) (PathSample.devHost dep none) c →
          (splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep none))
              (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h) c
          = (splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep none))
              (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h) c := fun {c} hnc => by
        simp only [splitPiEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_symm_mk, dite_eq_right hnc]
      have hnd : ∀ {d : DynCoord H R}, ¬ isHostPauseDynCoord (R := R) (PathSample.devHost dep none) d →
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep none))
              (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d) d
          = (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep none))
              (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d) d := fun {d} hnd' => by
        simp only [splitPiEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_symm_mk, dite_eq_right hnd']
      calc _ = PathSample.captureAt
              (extractHyper ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep none))
                (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h)))
              (extractDyn ((splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep none))
                (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))) dep n :=
            captureAt_eq_of_hyper_eq dep n
              (hnh (by simp [isHostPauseHyperCoord])) (hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
              (hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
        _ = _ :=
            captureAt_eq_of_dyn_eq dep n
              (hnd (by simp [isHostPauseDynCoord])) (fun k => hnd (by simp [isHostPauseDynCoord]))
              (hnd (by simp [isHostPauseDynCoord])) (fun k => hnd (by simp [isHostPauseDynCoord]))
    exact unified_devPBiasBlWinSq_le dep none hB_nn hWcap_nn hWinc_nn
      (hm_cap _) (hm_cap _) (hm_cap _)
      (fun p => (PathSample.captureAt_strictMono _ _ (extractRegular p.1 p.2) dep).monotone
        (Nat.mul_le_mul_right _ (by omega)))
      hle_inc
      (fun p => hcap_span _ _ (2 * D + 2 * h) p (by omega) (by omega))
      (fun p => hcap_span _ _ (2 * D + 2 * h + dep.captureBuffer) p (by omega) (by omega))
      (fun θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (hcap_ind _) (hcap_ind _) (hcap_ind _)
  -- Component 4: `√(capBiasStepWinSq)` via `unified_devBiasStepWinSq_le` (`W_0`-lookback)!
  have hDB_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((Real.sqrt (capBiasStepWinSq dep knobs b_n p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasAmpSq * fpDevBiasWinProb W_cap * (1 + fpHostSwRateMean * W_cap)) := by
    have hrew : ∀ p, (Real.sqrt (capBiasStepWinSq dep knobs b_n p)) ^ 2 = capBiasStepWinSq dep knobs b_n p :=
      fun p => by
        unfold capBiasStepWinSq
        exact Real.sq_sqrt (devBiasStepWinSq_nonneg dep none _ _ p)
    simp_rw [hrew]
    have hb := biasWindow_capture dep knobs b_n
    dsimp only at hb
    rw [biasWindow_real] at hb
    exact hb
  -- Component 5: clock-slip term
  have hHD_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((hostClockRateEnv p dep.sender + devClockRateEnv dep p none) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp) ^ 2) := by
    have hm_hce : Measurable fun p : UnifiedSpace H R => hostClockRateEnv p dep.sender := by
      unfold hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.logNorm
        extractHyper extractHyperCoord extractDyn extractDynCoord
      fun_prop
    have h1 := lintegral_sq_add_le_sqrt_add hm_hce fpHostLogRateSqSharp_nonneg
      (mul_nonneg (by norm_num) fpHostLogRateSqSharp_nonneg)
      (unified_hostClockRateEnv_sq_sharp_le dep.sender)
      (unified_devClockRateEnv_sq_sharp_le dep none)
    refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [Real.sqrt_mul (by norm_num)]; ring
  have hSl_sq : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((Real.exp (2 * maxClockLogRate)
        * (hostClockRateEnv p dep.sender + devClockRateEnv dep p none)
        * ((2 * h : ℕ) : ℝ) * cfg.blockDur) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) * ((2 * h : ℕ) : ℝ) * cfg.blockDur
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)) ^ 2) := by
    set C_sl := Real.exp (2 * maxClockLogRate) * ((2 * h : ℕ) : ℝ) * cfg.blockDur
    have hrew : ∀ p, ENNReal.ofReal ((Real.exp (2 * maxClockLogRate)
          * (hostClockRateEnv p dep.sender + devClockRateEnv dep p none)
          * ((2 * h : ℕ) : ℝ) * cfg.blockDur) ^ 2)
        = ENNReal.ofReal (C_sl ^ 2)
          * ENNReal.ofReal ((hostClockRateEnv p dep.sender + devClockRateEnv dep p none) ^ 2) := fun p => by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; dsimp only [C_sl]; ring
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_of_nonneg_left hHD_sq zero_le).trans_eq
      (by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; dsimp only [C_sl]; ring)
  -- Combine all 5 components via parameter-free Minkowski `lintegral_sq_add_le_sqrt_add`!
  have hm_q : Measurable fun p : UnifiedSpace H R => devQErrEnv p none := by
    unfold devQErrEnv; fun_prop
  have hm_gp_r : Measurable fun p : UnifiedSpace H R => Real.sqrt (capGpWinMaxSq dep knobs b_n p) :=
    Real.continuous_sqrt.measurable.comp (measurable_capGpWinMaxSq dep knobs b_n)
  have hm_pb_r : Measurable fun p : UnifiedSpace H R => Real.sqrt (capPBiasBlWinSq dep knobs b_n p) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_devPBiasBlWinSq dep none _ (hm_cap _) (hm_cap _) (hm_cap _))
  have hm_db_r : Measurable fun p : UnifiedSpace H R => Real.sqrt (capBiasStepWinSq dep knobs b_n p) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_devBiasStepWinSq dep none (hm_cap _) (hm_cap _))
  have hDB_nn : 0 ≤ fpDevBiasAmpSq * fpDevBiasWinProb W_cap * (1 + fpHostSwRateMean * W_cap) := by
    have := fpDevBiasWinProb_nonneg hWcap_nn
    have := fpHostSwRateMean_nonneg
    have := fpDevBiasAmpSq_pos; positivity
  have h12 := lintegral_sq_add_le_sqrt_add hm_q (by unfold fpDevQErrSq; positivity)
    (by have := fpDevGpErrPow6Sharp_pos; positivity) hQ_sq hGP_sq
  have h123 := lintegral_sq_add_le_sqrt_add (hm_q.add hm_gp_r) (sq_nonneg _)
    (fpPBiasBacklogSq_nonneg hB_nn hWcap_nn hWinc_nn) h12 hPB_sq
  have h1234 := lintegral_sq_add_le_sqrt_add ((hm_q.add hm_gp_r).add hm_pb_r) (sq_nonneg _)
    hDB_nn h123 hDB_sq
  have h12345 := lintegral_sq_add_le_sqrt_add (((hm_q.add hm_gp_r).add hm_pb_r).add hm_db_r)
    (sq_nonneg _) (sq_nonneg _) h1234 hSl_sq
  refine h12345.trans_eq (congrArg ENNReal.ofReal ?_)
  have hsq1 : Real.sqrt ((Real.sqrt fpDevQErrSq + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))) ^ 2)
      = Real.sqrt fpDevQErrSq + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ)) :=
    Real.sqrt_sq (by positivity)
  have hsq2 : Real.sqrt ((Real.sqrt ((Real.sqrt fpDevQErrSq
        + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))) ^ 2)
        + Real.sqrt (fpPBiasBacklogSq B_cap W_cap W_cap_inc)) ^ 2)
      = Real.sqrt fpDevQErrSq + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
        + Real.sqrt (fpPBiasBacklogSq B_cap W_cap W_cap_inc) := by
    rw [hsq1]; exact Real.sqrt_sq (by positivity)
  have hsq3 : Real.sqrt ((Real.sqrt ((Real.sqrt ((Real.sqrt fpDevQErrSq
        + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))) ^ 2)
        + Real.sqrt (fpPBiasBacklogSq B_cap W_cap W_cap_inc)) ^ 2)
        + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_cap * (1 + fpHostSwRateMean * W_cap))) ^ 2)
      = Real.sqrt fpDevQErrSq + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
        + Real.sqrt (fpPBiasBacklogSq B_cap W_cap W_cap_inc)
        + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_cap * (1 + fpHostSwRateMean * W_cap)) := by
    rw [hsq2]; exact Real.sqrt_sq (by positivity)
  have hsq4 : Real.sqrt ((Real.exp (2 * maxClockLogRate) * ((2 * h : ℕ) : ℝ) * cfg.blockDur
        * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)) ^ 2)
      = Real.exp (2 * maxClockLogRate) * ((2 * h : ℕ) : ℝ) * cfg.blockDur
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp) :=
    Real.sqrt_sq (by positivity)
  rw [hsq3, hsq4]

private theorem unified_capBadOut_prob_le [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) {b_n : ℕ} (hbn : capRefRadius dep knobs + 2 * knobs.devWinHalf ≤ b_n) :
    let D := capRefRadius dep knobs
    let h := knobs.devWinHalf
    unifiedMeasure {p : UnifiedSpace H R | capBadOut dep knobs p b_n}
      ≤ ENNReal.ofReal (((2 * D + 1 : ℕ) : ℝ)
          * fpDevOutCountTail (2 * h + 1) (h + 1) (min (h + 1) 18)) := by
  intro D h
  set cfg := AlgConfig.ofDeployment dep
  have hm_cap : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).capture (b' * cfg.capBlock)
  have hsub : {p : UnifiedSpace H R | capBadOut dep knobs p b_n}
      ⊆ ⋃ b_c ∈ Finset.Icc (b_n - D) (b_n + D), {p : UnifiedSpace H R |
          h + 1 ≤ (@Finset.filter ℕ (fun b' =>
            devOutEvent dep none b'
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p)
            (Classical.decPred _) (Finset.Icc (b_c - 2 * h) b_c)).card} := by
    intro p hp
    obtain ⟨b_c, hbc, hcard⟩ := hp
    exact Set.mem_iUnion₂.mpr ⟨b_c, hbc, hcard⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ b_c ∈ Finset.Icc (b_n - D) (b_n + D),
      unifiedMeasure {p : UnifiedSpace H R |
          h + 1 ≤ (@Finset.filter ℕ (fun b' =>
            devOutEvent dep none b'
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p)
            (Classical.decPred _) (Finset.Icc (b_c - 2 * h) b_c)).card}
        ≤ ENNReal.ofReal (fpDevOutCountTail (2 * h + 1) (h + 1) (min (h + 1) 18)) := fun b_c hbc => by
    have hcard : (Finset.Icc (b_c - 2 * h) b_c).card = 2 * h + 1 := by
      have h1 := (Finset.mem_Icc.mp hbc).1
      rw [Nat.card_Icc]; omega
    have hbd := unified_devOut_count_ge_prob_le dep none (Finset.Icc (b_c - 2 * h) b_c)
      (h + 1) (min (h + 1) 18)
      (τ := fun b' p => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock))
      (fun b' _ => hm_cap b')
      (fun b' _ c _ θ ω₁ ω₂ hne' => captureAt_eq_of_dyn_eq dep _ (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun b' _ r θ₁ θ₂ ω hne' => captureAt_eq_of_hyper_eq dep _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
    rwa [hcard] at hbd
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (fpDevOutCountTail_nonneg _ _ _))
  have hcard : (Finset.Icc (b_n - D) (b_n + D)).card ≤ 2 * D + 1 := by rw [Nat.card_Icc]; omega
  exact_mod_cast hcard

/-- **Unconditional 100%-parametric `longRun` `L²` bound on `capDevErrSup`
(`unified_capDevErrSup_longRun_sq_le`):**
`longRun (fun T => ∫⁻ p, accruedFrames (fun n => ofReal ((capDevErrSup n)^2)) T) ≤ ofReal (fpCapDevL2Sq dep knobs)`. -/
theorem unified_capDevErrSup_longRun_sq_le [DecidableEq H] (dep : Deployment H R)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal ((capDevErrSup dep knobs p n) ^ 2)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal (fpCapDevL2Sq dep knobs) := by
  set cfg := AlgConfig.ofDeployment dep
  set D := capRefRadius dep knobs
  set h := knobs.devWinHalf
  set L_win : ℕ := 2 * D + 2 * h + 1
  set W_cap : ℝ := Real.exp maxClockLogRate * ((2 * D + 2 * h : ℕ) : ℝ) * cfg.blockDur
  set W_cap_inc : ℝ := Real.exp maxClockLogRate
    * ((2 * D + 2 * h + dep.captureBuffer : ℕ) : ℝ) * cfg.blockDur
  set B_cap : ℝ := Real.exp maxClockLogRate * capClampSpan cfg (2 * h + 1)
  set cleanRms : ℝ :=
    Real.sqrt fpDevQErrSq
    + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
    + Real.sqrt (fpPBiasBacklogSq B_cap W_cap W_cap_inc)
    + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_cap * (1 + fpHostSwRateMean * W_cap))
    + Real.exp (2 * maxClockLogRate) * ((2 * h : ℕ) : ℝ) * cfg.blockDur
        * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
  set outProb : ℝ := ((2 * D + 1 : ℕ) : ℝ)
    * fpDevOutCountTail (2 * h + 1) (h + 1) (min (h + 1) 18)
  set capReadSq : ℝ :=
    Real.exp (2 * maxClockLogRate) * (cleanRms ^ 2 + (2 * cfg.capBufDur) ^ 2 * outProb)
  set slipRms : ℝ :=
    Real.exp (2 * maxClockLogRate)
    * (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur + 2 / dep.rate)
    * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hbd_nn : 0 ≤ cfg.blockDur := div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  have hbuf_nn : 0 ≤ cfg.capBufDur := cfg_capBufDur_nonneg dep
  have hm_cap : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).capture (b' * cfg.capBlock)
  -- Measurability of `capBadOut` and `capBadBias` for quadrature splitting
  have hm_out : ∀ b_n : ℕ, MeasurableSet {p : UnifiedSpace H R | capBadOut dep knobs p b_n} := fun b_n => by
    have heq : {p : UnifiedSpace H R | capBadOut dep knobs p b_n}
        = ⋃ b_c ∈ Finset.Icc (b_n - D) (b_n + D), {p : UnifiedSpace H R |
            h + 1 ≤ (@Finset.filter ℕ (fun b' =>
              devOutEvent dep none b'
                (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p)
              (Classical.decPred _) (Finset.Icc (b_c - 2 * h) b_c)).card} := by
      ext p; simp only [capBadOut, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]; rfl
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun b_c _ => ?_
    have hm_one : ∀ b' : ℕ, MeasurableSet {p : UnifiedSpace H R |
        devOutEvent dep none b'
          (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p} := fun b' => by
      unfold devOutEvent PathSample.devHost PathSample.xiOs PathSample.devGP PathSample.logNorm
        extractHyper extractHyperCoord extractDyn extractDynCoord
      dsimp only
      have hm_g4 : Measurable fun p : UnifiedSpace H R =>
          p.1 (.devRegimeParam none 4 (PathSample.hostRegime (extractHyper p.1) dep.sender
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)))) := by
        have heq : (fun p : UnifiedSpace H R =>
              p.1 (.devRegimeParam none 4 (PathSample.hostRegime (extractHyper p.1) dep.sender
                (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                  (b' * (AlgConfig.ofDeployment dep).capBlock)) + (0 : ℤ))))
            = fun p => p.1 (.devRegimeParam none 4 (PathSample.hostRegime (extractHyper p.1) dep.sender
                (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)))) :=
          funext fun p => congrArg (fun z => p.1 (.devRegimeParam none 4 z)) (by dsimp only [cfg]; omega)
        exact heq ▸ measurable_capDevRegimeParam dep 4 b' 0
      have hm_sig : Measurable sigmoid := by
        unfold sigmoid; exact (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv
      have hm_gp2 : Measurable fun p : UnifiedSpace H R =>
          stationaryPath 1 1 (p.1 (.devModGP none 2))
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)
              / Real.exp (Real.log 120 + 3 / 5 * p.1 (.devModTimeG none 2))) :=
        (measurable_stationaryPath_uncurry 1 1).comp
          (((measurable_pi_apply (HyperCoord.devModGP none 2 : HyperCoord H R)).comp measurable_fst).prodMk
            ((hm_cap b').div (by fun_prop)))
      have hm_lhs : Measurable fun p : UnifiedSpace H R => p.2 (.devOutU none b') :=
        (measurable_pi_apply (DynCoord.devOutU none b' : DynCoord H R)).comp measurable_snd
      have hm_rhs : Measurable fun p : UnifiedSpace H R =>
          (1 / 2 : ℝ) * sigmoid ((-5 + 2 / 5 * p.1 (.xiHostOs dep.sender) + 3 / 10 *
            p.1 (.devRegimeParam none 4 (PathSample.hostRegime (extractHyper p.1) dep.sender
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)))))
            + 1 / 2 * Real.tanh (stationaryPath 1 1 (p.1 (.devModGP none 2))
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)
                / Real.exp (Real.log 120 + 3 / 5 * p.1 (.devModTimeG none 2))))) :=
        measurable_const.mul (hm_sig.comp (((measurable_const.add (measurable_const.mul
          ((measurable_pi_apply (HyperCoord.xiHostOs dep.sender : HyperCoord H R)).comp measurable_fst))).add
          (measurable_const.mul hm_g4)).add (measurable_const.mul (continuous_tanh.measurable.comp hm_gp2))))
      exact measurableSet_lt hm_lhs hm_rhs
    have hm_card : Measurable fun p : UnifiedSpace H R =>
        (@Finset.filter ℕ (fun b' =>
          devOutEvent dep none b'
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p)
          (Classical.decPred _) (Finset.Icc (b_c - 2 * h) b_c)).card := by
      have hrew : (fun p : UnifiedSpace H R =>
            (@Finset.filter ℕ (fun b' =>
              devOutEvent dep none b'
                (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p)
              (Classical.decPred _) (Finset.Icc (b_c - 2 * h) b_c)).card)
          = fun p => ∑ b' ∈ Finset.Icc (b_c - 2 * h) b_c,
              ({p' : UnifiedSpace H R | devOutEvent dep none b'
                (PathSample.captureAt (extractHyper p'.1) (extractDyn p'.2) dep (b' * cfg.capBlock)) p'}).indicator
                (fun _ => (1 : ℕ)) p := funext fun p => by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun b' _ => ?_
        by_cases h1 : devOutEvent dep none b'
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b' * cfg.capBlock)) p
        · rw [ite_eq_left h1, Set.indicator_of_mem h1]
        · rw [ite_eq_right h1, Set.indicator_of_notMem h1]
      rw [hrew]
      exact Finset.measurable_sum _ fun b' _ => measurable_const.indicator (hm_one b')
    exact measurableSet_le measurable_const hm_card
  -- Step 1: Quadrature bound on `capReadErrSup` (directly via `longRun_accruedFrames_capBlock_unif_le`!)
  have hRead_lr : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal ((capReadErrSup dep knobs p (n / cfg.capBlock)) ^ 2)) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal capReadSq := by
    let g1 : UnifiedSpace H R → ℕ → ℝ≥0∞ := fun p b_n =>
      ENNReal.ofReal ((capCleanEnv dep knobs p b_n) ^ 2)
        + (if b_n < D + 2 * h then ENNReal.ofReal ((2 * cfg.capBufDur) ^ 2) else 0)
        + ({p' : UnifiedSpace H R | capBadOut dep knobs p' b_n}).indicator
            (fun _ => ENNReal.ofReal ((2 * cfg.capBufDur) ^ 2)) p
    have hg1_m : ∀ b_n, Measurable fun p => g1 p b_n := fun b_n =>
      ((ENNReal.measurable_ofReal.comp ((measurable_capCleanEnv dep knobs b_n).pow_const 2)).add
        measurable_const).add (measurable_const.indicator (hm_out b_n))
    have hpt_sq : ∀ p b_n, ENNReal.ofReal ((capReadErrSup dep knobs p b_n) ^ 2)
        ≤ g1 p b_n := fun p b_n => by
      unfold capReadErrSup
      by_cases hbad : b_n < D + 2 * h ∨ capBadOut dep knobs p b_n
      · rw [ite_eq_left hbad]
        rcases hbad with hlt | hout
        · dsimp only [g1]
          rw [ite_eq_left hlt]
          exact le_trans (le_add_left le_rfl) (le_add_right le_rfl)
        · dsimp only [g1]
          rw [Set.indicator_of_mem hout]
          exact le_add_left le_rfl
      · rw [ite_eq_right hbad]; dsimp only [g1]
        exact le_trans (le_add_right le_rfl) (le_add_right le_rfl)
    have hmono : ∀ T : Time,
        (∫⁻ p, (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal ((capReadErrSup dep knobs p (n / cfg.capBlock)) ^ 2)) T ∂unifiedMeasure)
          ≤ (∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => g1 p (n / cfg.capBlock)) T ∂unifiedMeasure) :=
      fun T => lintegral_mono fun p => by
        unfold World.accruedFrames
        refine tsum_le_tsum fun n => ?_
        by_cases hlt : (unifiedWorld dep p).source.capture n < T
        · rw [ite_eq_left hlt, ite_eq_left hlt]
          exact mul_le_mul_of_nonneg_right (hpt_sq p _) zero_le
        · rw [ite_eq_right hlt, ite_eq_right hlt]
    refine (longRun_mono_eventually_cl (Eventually.of_forall hmono)).trans ?_
    refine longRun_accruedFrames_capBlock_unif_le dep hg1_m (D + 2 * h)
      (by have := fpDevOutCountTail_nonneg (2 * h + 1) (h + 1) (min (h + 1) 18); positivity)
      (by positivity : 0 ≤ cleanRms ^ 2 + 2 * (2 * cfg.capBufDur) ^ 2) ?_ ?_
    · intro b_n hge
      have hnotlt : ¬ b_n < D + 2 * h := by omega
      dsimp only [g1]
      simp_rw [ite_eq_right hnotlt, add_zero]
      rw [lintegral_add_left
          (f := fun p => ENNReal.ofReal ((capCleanEnv dep knobs p b_n) ^ 2))
          (ENNReal.measurable_ofReal.comp ((measurable_capCleanEnv dep knobs b_n).pow_const 2)),
        lintegral_indicator_const (hm_out b_n)]
      have h1 := unified_capCleanEnv_sq_le dep knobs b_n
      have h2 := mul_le_mul_of_nonneg_left (unified_capBadOut_prob_le dep knobs hge) zero_le
        (a := ENNReal.ofReal ((2 * cfg.capBufDur) ^ 2))
      refine (add_le_add h1 h2).trans_eq ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (by have := fpDevOutCountTail_nonneg (2 * h + 1) (h + 1) (min (h + 1) 18); positivity))]
    · intro b_n hlt
      dsimp only [g1]
      simp_rw [ite_eq_left hlt]
      rw [lintegral_add_left
          (f := fun p => ENNReal.ofReal ((capCleanEnv dep knobs p b_n) ^ 2)
            + ENNReal.ofReal ((2 * cfg.capBufDur) ^ 2))
          ((ENNReal.measurable_ofReal.comp ((measurable_capCleanEnv dep knobs b_n).pow_const 2)).add
            measurable_const),
        lintegral_add_left
          (f := fun p => ENNReal.ofReal ((capCleanEnv dep knobs p b_n) ^ 2))
          (ENNReal.measurable_ofReal.comp ((measurable_capCleanEnv dep knobs b_n).pow_const 2)),
        lintegral_const, lintegral_indicator_const (hm_out b_n), measure_univ, mul_one]
      have h1 := unified_capCleanEnv_sq_le dep knobs b_n
      have h2 : ENNReal.ofReal ((2 * cfg.capBufDur) ^ 2)
          * unifiedMeasure {p : UnifiedSpace H R | capBadOut dep knobs p b_n}
          ≤ ENNReal.ofReal ((2 * cfg.capBufDur) ^ 2) :=
        (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one _)
      refine (add_le_add (add_le_add h1 le_rfl) h2).trans_eq ?_
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
      congr 1; ring
  -- Step 2: Factor-`1.000` `longRun` bound on `capRefSlipEnv` and `2 / dep.rate`
  have hSlip_lr : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun _ => ENNReal.ofReal ((capRefSlipEnv dep knobs p) ^ 2)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal (slipRms ^ 2) := by
    have hHD_sq : ∫⁻ p : UnifiedSpace H R,
          ENNReal.ofReal ((hostClockRateEnv p dep.sender + devClockRateEnv dep p none) ^ 2) ∂unifiedMeasure
        ≤ ENNReal.ofReal (((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp) ^ 2) := by
      have hm_hce : Measurable fun p : UnifiedSpace H R => hostClockRateEnv p dep.sender := by
        unfold hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.logNorm
          extractHyper extractHyperCoord extractDyn extractDynCoord
        fun_prop
      have h1 := lintegral_sq_add_le_sqrt_add hm_hce fpHostLogRateSqSharp_nonneg
        (mul_nonneg (by norm_num) fpHostLogRateSqSharp_nonneg)
        (unified_hostClockRateEnv_sq_sharp_le dep.sender)
        (unified_devClockRateEnv_sq_sharp_le dep none)
      refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [Real.sqrt_mul (by norm_num)]; ring
    set C_s := Real.exp (2 * maxClockLogRate)
      * (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur + 2 / dep.rate)
    have hInt_le : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((capRefSlipEnv dep knobs p) ^ 2) ∂unifiedMeasure
        ≤ ENNReal.ofReal (slipRms ^ 2) := by
      have hrew : ∀ p, ENNReal.ofReal ((capRefSlipEnv dep knobs p) ^ 2)
          = ENNReal.ofReal (C_s ^ 2)
            * ENNReal.ofReal ((hostClockRateEnv p dep.sender + devClockRateEnv dep p none) ^ 2) := fun p => by
        unfold capRefSlipEnv; rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; dsimp only [C_s]; ring
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul_of_nonneg_left hHD_sq zero_le).trans_eq
        (by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; dsimp only [C_s, slipRms]; ring)
    exact (longRun_accruedFrames_const_le dep (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hInt_le)).trans hInt_le
  have hConst_lr : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun _ => ENNReal.ofReal ((2 / dep.rate) ^ 2)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal ((2 / dep.rate) ^ 2) := by
    have hInt : ∫⁻ _ : UnifiedSpace H R, ENNReal.ofReal ((2 / dep.rate) ^ 2) ∂unifiedMeasure
        = ENNReal.ofReal ((2 / dep.rate) ^ 2) := by rw [lintegral_const, measure_univ, mul_one]
    exact (longRun_accruedFrames_const_le dep (by rw [hInt]; exact ENNReal.ofReal_ne_top)).trans_eq hInt
  -- Step 3: Combine `capReadErrSup`, `capRefSlipEnv`, and `2 / dep.rate` via Minkowski!
  have hm_read : ∀ n : ℕ, Measurable fun p : UnifiedSpace H R =>
      capReadErrSup dep knobs p (n / cfg.capBlock) := fun n => by
    unfold capReadErrSup; dsimp only
    have hms : MeasurableSet {p : UnifiedSpace H R |
        n / cfg.capBlock < D + 2 * h ∨ capBadOut dep knobs p (n / cfg.capBlock)} := by
      by_cases hlt : n / cfg.capBlock < D + 2 * h
      · have : {p : UnifiedSpace H R | n / cfg.capBlock < D + 2 * h
            ∨ capBadOut dep knobs p (n / cfg.capBlock)} = Set.univ := by
          ext p; simp [hlt]
        rw [this]; exact MeasurableSet.univ
      · have : {p : UnifiedSpace H R | n / cfg.capBlock < D + 2 * h
            ∨ capBadOut dep knobs p (n / cfg.capBlock)}
            = {p | capBadOut dep knobs p (n / cfg.capBlock)} := by
          ext p; simp [hlt]
        rw [this]; exact hm_out _
    exact Measurable.ite hms measurable_const (measurable_capCleanEnv dep knobs _)
  have hReadSq_nn : 0 ≤ capReadSq := by
    have := fpDevOutCountTail_nonneg (2 * h + 1) (h + 1) (min (h + 1) 18)
    positivity
  have h12 := longRun_accruedFrames_sq_add_le_sqrt_add dep hm_read hReadSq_nn (sq_nonneg _)
    hRead_lr hSlip_lr
  have h123 := longRun_accruedFrames_sq_add_le_sqrt_add dep
    (fun n => (hm_read n).add (measurable_capRefSlipEnv dep knobs)) (sq_nonneg _) (sq_nonneg _)
    h12 hConst_lr
  refine h123.trans_eq (congrArg ENNReal.ofReal ?_)
  have hslip_nn : 0 ≤ slipRms := by
    dsimp only [slipRms]
    have hlat := hk.maxLat_pos; have hlqr := hk.lqrClampDur_pos; have hr := dep.rate_pos
    positivity
  have hsq1 : Real.sqrt (slipRms ^ 2) = slipRms := Real.sqrt_sq hslip_nn
  have hsq2 : Real.sqrt ((Real.sqrt capReadSq + Real.sqrt (slipRms ^ 2)) ^ 2)
      = Real.sqrt capReadSq + slipRms := by
    rw [hsq1]; exact Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hslip_nn)
  have hsq3 : Real.sqrt ((2 / dep.rate) ^ 2) = 2 / dep.rate :=
    Real.sqrt_sq (div_nonneg (by norm_num) dep.rate_pos.le)
  rw [hsq2, hsq3]; rfl

end CaptureDeviceL2

end Unisono.Solutions.Tight
