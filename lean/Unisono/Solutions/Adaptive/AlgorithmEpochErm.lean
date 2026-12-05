/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Solutions.Adaptive.AlgorithmInvariants
public import Unisono.Solutions.Adaptive.AlgorithmMeasurable
public import Unisono.Solutions.Optimal.PolynomialBufferOpt
public import Unisono.Solutions.Optimal.CostDecompV2
public import Unisono.Spec.Models.StreamingShift

/-!
# Epoch-ERM statistical risk and master cost assembly

Connects `Algorithm.chooseEpochLevels` (which equals `PolynomialBufferOpt.coupledGridOpt` on the
uniform grid `latencyGrid p.maxLat` via `chooseEpochLevels_eq_coupledGridOpt` and
`latencyGrid_eq_uniformGrid`) directly to `PolynomialBufferOpt.measure_oneSided_empTail_gt_le`,
`PolynomialBufferOpt.integral_erm_trueObj_le_of_event`,
`PolynomialBufferOpt.exists_uniformGrid_const_le`,
`PolynomialBufferOpt.coupledObj_coupledGridOpt_uniformGrid_le`,
`CostDecompV2.expectedCost_le_of_epoch_avg`,
`CostDecompV2.alignedRestartExpectedCost_le_of_epoch_avg`, and
`StreamingShift.Prior.lintegral_limsup_shift` — with no hysteresis freeze, no lower rate bands,
and no independence assumption between the epoch levels `L_ep` and the clock-asymmetry shift `δ`.

## Structure

1. **Cauchy-Schwarz & constant-level sync-shift bounds (Section 1):**
   * Exact equalized-level split (`varFin_add_of_const`, `coupledObj_shift_eq_of_const`,
     `coupledObj_shift_le_of_const_bounded`): when `∀ r r', L r = L r'`, the synchronization part
     of `coupledObj(L + δ)` equals `syncCost c δ` identically with zero cross-term.
   * Centered and uncentered Cauchy-Schwarz expectation bounds
     (`expected_coupledObj_add_shift_centered_le`, `expected_coupledObj_add_shift_le_cauchySchwarz`,
     `expected_coupledObj_const_add_shift_le`,
     `expected_coupledObj_const_add_shift_eq_of_lowLatency`,
     `expected_coupledObj_add_shift_le_combined`): for any random `L ≥ 0` and mean-zero `δ`
     without assuming `L ⊥ δ`, bounds `E[coupledObj(L + δ)]` via `√(E[syncCost(L)] E[syncCost(δ)])`
     and `√(E[trackCost(L)] E[trackShiftCost(δ)])`.
2. **Epoch `SpeakerStats` empirical tail & residue-class concentration (Section 2):**
   * Exact algebraic bridge from `SpeakerStats.recordRecovered` / `recordUnrecovered` /
     `lateCount` / `empMissRate` to `PolynomialBufferOpt.empTailAvg`
     (`recordRecovered_lateCount`, `statsOfEpochObs_empMissRate_eq_empTailAvg`), plus
     `chooseEpochLevels_unrecovered_invariant`.
   * Multi-speaker one-sided residue-class Hoeffding concentration modulo a mixing/bad event
     `E_mix` (`measure_oneSided_empMissRate_gt_le`, `measure_empMissRate_sub_true_gt_le`,
     `measure_true_sub_empMissRate_gt_le`) via `measure_oneSided_empTail_gt_le`.
   * Expected excess-risk bounds for `Algorithm.chooseEpochLevels`
     (`expected_chooseEpochLevels_trueObj_le_of_centre`,
     `expected_chooseEpochLevels_trueObj_const_le`, `expected_chooseEpochLevels_trueObj_le`,
     `coupledObj_chooseEpochLevels_le_uniformGrid`), handling constant `L_star` with zero
     `c.sync * Δ²` discretization cost via `exists_uniformGrid_const_le` and general `L_star` via
     `exists_uniformGrid_centre_le` / `coupledObj_coupledGridOpt_uniformGrid_le`.
3. **Master Epoch-ERM cost assembly (Section 3):**
   * `expectedCost_le_of_epoch_erm_package` (via `CostDecompV2.expectedCost_le_of_epoch_avg`),
   * `alignedRestartExpectedCost_le_of_epoch_erm_package` (via
     `CostDecompV2.alignedRestartExpectedCost_le_of_epoch_avg`),
   * `alignedRestartExpectedCost_le_of_epoch_erm_uniform` (via
     `CostDecompV2.alignedRestartExpectedCost_le_of_epoch_bound`), and
   * `expectedCost_le_of_stationary_epoch_erm` (via `StreamingShift.Prior.lintegral_limsup_shift`,
     eliminating any pathwise Cesàro limit requirement).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec (World Weights Time Solution alignedRestartExpectedCost)
open Unisono.Spec.CodedTransport
open Unisono.Spec.StreamingWorld (Told Member Draw Prior)
open Unisono.Solutions.Optimal.V2
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## Section 1: Cauchy-Schwarz & constant-level sync-shift bounds -/

section SyncShiftBounds

variable {R : ℕ}

/-- Synchronization part of `coupledObj`: `c.sync * varFin L`. -/
def syncCost (c : Weights) (L : Fin R → ℝ) : ℝ := (c.sync : ℝ) * varFin L

/-- Tracking part of `coupledObj` relative to `L_tgt`: `R⁻¹ ∑ r, c.tracking * (L r - L_tgt)²`. -/
def trackCost (c : Weights) (L_tgt : ℝ) (L : Fin R → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r, (c.tracking : ℝ) * (L r - L_tgt) ^ 2

/-- Tracking part of `shiftCost`: `R⁻¹ ∑ r, c.tracking * (δ r)²`. -/
def trackShiftCost (c : Weights) (δ : Fin R → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r, (c.tracking : ℝ) * δ r ^ 2

theorem syncCost_nonneg (c : Weights) (L : Fin R → ℝ) : 0 ≤ syncCost c L :=
  mul_nonneg c.sync.coe_nonneg (varFin_nonneg L)

theorem trackCost_nonneg (c : Weights) (L_tgt : ℝ) (L : Fin R → ℝ) : 0 ≤ trackCost c L_tgt L :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg R))
    (Finset.sum_nonneg fun _ _ => mul_nonneg c.tracking.coe_nonneg (sq_nonneg _))

theorem trackShiftCost_nonneg (c : Weights) (δ : Fin R → ℝ) : 0 ≤ trackShiftCost c δ :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg R))
    (Finset.sum_nonneg fun _ _ => mul_nonneg c.tracking.coe_nonneg (sq_nonneg _))

theorem shiftCost_nonneg (c : Weights) (δ : Fin R → ℝ) : 0 ≤ shiftCost c δ :=
  add_nonneg (syncCost_nonneg c δ) (trackShiftCost_nonneg c δ)

theorem shiftCost_eq_sync_add_track (c : Weights) (δ : Fin R → ℝ) :
    shiftCost c δ = syncCost c δ + trackShiftCost c δ := rfl

theorem coupledObj_eq_zero_add_delay (R : ℕ) (c : Weights) (L_tgt : ℝ)
    (D : Fin R → ℝ → ℝ) (L : Fin R → ℝ) :
    coupledObj R c L_tgt D L
      = coupledObj R c L_tgt (fun _ _ => 0) L + (R : ℝ)⁻¹ * ∑ r, D r (L r) := by
  unfold coupledObj; simp only [add_zero, Finset.sum_add_distrib, mul_add]; ring

theorem syncCost_add_trackCost_le_coupledObj (c : Weights) (L_tgt : ℝ) {L : Fin R → ℝ}
    (hL : ∀ r, 0 ≤ L r) :
    syncCost c L + trackCost c L_tgt L ≤ coupledObj R c L_tgt (fun _ _ => 0) L := by
  have hlat : 0 ≤ (R : ℝ)⁻¹ * ∑ r, (c.latency : ℝ) * L r :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg R))
      (Finset.sum_nonneg fun r _ => mul_nonneg c.latency.coe_nonneg (hL r))
  have heq : coupledObj R c L_tgt (fun _ _ => 0) L
      = syncCost c L + trackCost c L_tgt L + (R : ℝ)⁻¹ * ∑ r, (c.latency : ℝ) * L r := by
    unfold coupledObj syncCost trackCost levelPenalty
    simp only [add_zero, Finset.sum_add_distrib, mul_add]; ring
  linarith

/-- Elementary Cauchy-Schwarz from Young's family: if `0 ≤ A`, `0 ≤ B`, and
`∀ α > 0, x ≤ α * A + α⁻¹ * B`, then `x ≤ 2 * Real.sqrt (A * B)`. -/
theorem le_two_sqrt_mul_of_forall_young {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ α : ℝ, 0 < α → x ≤ α * A + α⁻¹ * B) : x ≤ 2 * Real.sqrt (A * B) := by
  rcases hA.eq_or_lt with rfl | hApos
  · simp only [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hlt; push Not at hlt
    have hB1 : (0 : ℝ) < B + 1 := by linarith
    have h1 := h ((B + 1) / x) (div_pos hB1 hlt)
    have h2 : ((B + 1) / x)⁻¹ * B = x * B / (B + 1) := by field_simp [hlt.ne', hB1.ne']
    rw [mul_zero, zero_add, h2, le_div_iff₀ hB1] at h1; nlinarith
  · rcases hB.eq_or_lt with rfl | hBpos
    · simp only [mul_zero, Real.sqrt_zero]
      by_contra hlt; push Not at hlt
      have h1 := h (x / (2 * A)) (by positivity)
      have h2 : x / (2 * A) * A = x / 2 := by field_simp [hApos.ne']
      rw [mul_zero, add_zero, h2] at h1; linarith
    · have h1 := h (Real.sqrt (B / A)) (Real.sqrt_pos.2 (div_pos hBpos hApos))
      have hsqA : Real.sqrt (B / A) * A = Real.sqrt (A * B) := by
        rw [Real.sqrt_div hB, div_mul_eq_mul_div,
          show Real.sqrt B * A = Real.sqrt B * (Real.sqrt A * Real.sqrt A) by
            rw [Real.mul_self_sqrt hA],
          mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hApos).ne',
          mul_comm (Real.sqrt B), ← Real.sqrt_mul hA]
      have hsqB : (Real.sqrt (B / A))⁻¹ * B = Real.sqrt (A * B) := by
        rw [Real.sqrt_div hB, inv_div, div_mul_eq_mul_div,
          show Real.sqrt A * B = Real.sqrt A * (Real.sqrt B * Real.sqrt B) by
            rw [Real.mul_self_sqrt hB],
          mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hBpos).ne', ← Real.sqrt_mul hA]
      linarith

theorem meanFin_eq_of_const (hR : 0 < R) {L : Fin R → ℝ} (hconst : ∀ r r', L r = L r')
    (r₀ : Fin R) : meanFin L = L r₀ := by
  have hR' : (R : ℝ) ≠ 0 := by positivity
  unfold meanFin
  rw [Finset.sum_congr rfl fun r _ => hconst r r₀, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hR']

theorem varFin_eq_zero_of_const {L : Fin R → ℝ} (hconst : ∀ r r', L r = L r') : varFin L = 0 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [varFin]
  · unfold varFin
    simp [fun r => show L r - meanFin L = 0 by rw [meanFin_eq_of_const hR hconst r, sub_self]]

theorem syncCost_eq_zero_of_const (c : Weights) {L : Fin R → ℝ} (hconst : ∀ r r', L r = L r') :
    syncCost c L = 0 := by simp [syncCost, varFin_eq_zero_of_const hconst]

/-- **Exact zero sync cross-term for equalized levels (`varFin_add_of_const`):**
adding any shift `δ` to an equalized level vector `L` produces variance identically `varFin δ`. -/
theorem varFin_add_of_const (hR : 0 < R) {L : Fin R → ℝ} (hconst : ∀ r r', L r = L r')
    (δ : Fin R → ℝ) : varFin (fun r => L r + δ r) = varFin δ := by
  rw [varFin_add hR L δ, varFin_eq_zero_of_const hconst, zero_add]
  simp [fun r => show (L r - meanFin L) * δ r = 0 by
    rw [meanFin_eq_of_const hR hconst r, sub_self, zero_mul]]

/-- **Exact equalized-level shift decomposition (`coupledObj_shift_eq_of_const`):**
when `L` is equalized across speakers, the `c.sync` component of `coupledObj(L + δ)` equals
`syncCost c δ` identically (zero synchronization cross-term). -/
theorem coupledObj_shift_eq_of_const (hR : 0 < R) (c : Weights) (L_tgt : ℝ) {L : Fin R → ℝ}
    (hconst : ∀ r r', L r = L r') (δ : Fin R → ℝ) :
    coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ r)
      = shiftCost c δ + coupledObj R c L_tgt (fun _ _ => 0) L
        + (R : ℝ)⁻¹ * ∑ r, ((c.latency : ℝ) + 2 * (c.tracking : ℝ) * (L r - L_tgt)) * δ r := by
  rw [coupledObj_shift_eq hR c L_tgt L δ]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold shiftSlope; rw [meanFin_eq_of_const hR hconst r, sub_self, mul_zero, zero_add]; ring

/-- **Pointwise bounded-shift bound for equalized levels (`coupledObj_shift_le_of_const_bounded`):**
when `L` is equalized across speakers and `|δ r| ≤ δ_max` for every `r`, the sync cross-term
vanishes identically and the linear latency/tracking cross-terms are bounded cleanly. -/
theorem coupledObj_shift_le_of_const_bounded (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {L : Fin R → ℝ} (hconst : ∀ r r', L r = L r') {δ : Fin R → ℝ} {δ_max : ℝ}
    (hδ : ∀ r, |δ r| ≤ δ_max) :
    coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ r)
      ≤ shiftCost c δ + coupledObj R c L_tgt (fun _ _ => 0) L
        + ((c.latency : ℝ) + 2 * (c.tracking : ℝ) * |meanFin L - L_tgt|) * δ_max := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  rw [coupledObj_shift_eq_of_const hR c L_tgt hconst δ]
  have hcoeff : |(c.latency : ℝ) + 2 * (c.tracking : ℝ) * (meanFin L - L_tgt)|
      ≤ (c.latency : ℝ) + 2 * (c.tracking : ℝ) * |meanFin L - L_tgt| :=
    (abs_add_le _ _).trans_eq (by
      rw [abs_of_nonneg c.latency.coe_nonneg, abs_mul,
        abs_of_nonneg (mul_nonneg zero_le_two c.tracking.coe_nonneg)])
  have hsum : (R : ℝ)⁻¹ * ∑ r : Fin R,
        ((c.latency : ℝ) + 2 * (c.tracking : ℝ) * (L r - L_tgt)) * δ r
      ≤ ((c.latency : ℝ) + 2 * (c.tracking : ℝ) * |meanFin L - L_tgt|) * δ_max := by
    calc _ ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R,
            (((c.latency : ℝ) + 2 * (c.tracking : ℝ) * |meanFin L - L_tgt|) * δ_max) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => by
            rw [← meanFin_eq_of_const hR hconst r]
            exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul hcoeff (hδ r)
              (abs_nonneg _) (add_nonneg c.latency.coe_nonneg
                (mul_nonneg (mul_nonneg zero_le_two c.tracking.coe_nonneg) (abs_nonneg _))))))
            (by positivity)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hRpos.ne']
  linarith

theorem syncCross_eq_centered (hR : 0 < R) (L δ : Fin R → ℝ) :
    ∑ r, (L r - meanFin L) * δ r = ∑ r, (L r - meanFin L) * (δ r - meanFin δ) := by
  have hsub : ∑ r, (L r - meanFin L) * (δ r - meanFin δ)
      = ∑ r, (L r - meanFin L) * δ r - meanFin δ * ∑ r, (L r - meanFin L) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub, sum_sub_meanFin hR L, mul_zero, sub_zero]

private theorem two_abs_sum_mul_le_young {α : ℝ} (hα : 0 < α) (u v : Fin R → ℝ) :
    2 * |∑ r, u r * v r| ≤ α * ∑ r, u r ^ 2 + α⁻¹ * ∑ r, v r ^ 2 := by
  calc 2 * |∑ r, u r * v r|
      ≤ 2 * ∑ r, |u r * v r| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
    _ = ∑ r, 2 * |u r * v r| := by rw [Finset.mul_sum]
    _ ≤ ∑ r, (α * u r ^ 2 + α⁻¹ * v r ^ 2) := Finset.sum_le_sum fun r _ => by
        rw [abs_mul]; have h := two_mul_le_young (a := |u r|) (b := |v r|) hα
        rw [sq_abs, sq_abs] at h; linarith
    _ = α * ∑ r, u r ^ 2 + α⁻¹ * ∑ r, v r ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem abs_syncCross_le_young (hR : 0 < R) (c : Weights) (L δ : Fin R → ℝ) {α : ℝ} (hα : 0 < α) :
    |2 * (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (L r - meanFin L) * δ r)|
      ≤ α * syncCost c L + α⁻¹ * syncCost c δ := by
  rw [syncCross_eq_centered hR L δ]
  have habs : |2 * (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (L r - meanFin L) * (δ r - meanFin δ))|
      = (c.sync : ℝ) * (R : ℝ)⁻¹ * (2 * |∑ r, (L r - meanFin L) * (δ r - meanFin δ)|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg c.sync.coe_nonneg,
      abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg R))]; ring
  rw [habs]
  calc _ ≤ (c.sync : ℝ) * (R : ℝ)⁻¹
          * (α * ∑ r, (L r - meanFin L) ^ 2 + α⁻¹ * ∑ r, (δ r - meanFin δ) ^ 2) :=
        mul_le_mul_of_nonneg_left (two_abs_sum_mul_le_young hα _ _)
          (mul_nonneg c.sync.coe_nonneg (inv_nonneg.2 (Nat.cast_nonneg R)))
    _ = α * syncCost c L + α⁻¹ * syncCost c δ := by unfold syncCost varFin; ring

theorem abs_trackCross_le_young (c : Weights) (u δ : Fin R → ℝ) {β : ℝ} (hβ : 0 < β) :
    |2 * (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r, u r * δ r)|
      ≤ β * trackShiftCost c u + β⁻¹ * trackShiftCost c δ := by
  have habs : |2 * (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r, u r * δ r)|
      = (c.tracking : ℝ) * (R : ℝ)⁻¹ * (2 * |∑ r, u r * δ r|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg c.tracking.coe_nonneg,
      abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg R))]; ring
  rw [habs]
  calc _ ≤ (c.tracking : ℝ) * (R : ℝ)⁻¹ * (β * ∑ r, u r ^ 2 + β⁻¹ * ∑ r, δ r ^ 2) :=
        mul_le_mul_of_nonneg_left (two_abs_sum_mul_le_young hβ u δ)
          (mul_nonneg c.tracking.coe_nonneg (inv_nonneg.2 (Nat.cast_nonneg R)))
    _ = β * trackShiftCost c u + β⁻¹ * trackShiftCost c δ := by
        unfold trackShiftCost; simp only [← Finset.mul_sum]; ring

/-- Exact deterministic-center decomposition of `coupledObj` at `L + δ`. -/
theorem coupledObj_shift_centered_eq (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    (L_det L δ : Fin R → ℝ) :
    coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ r)
      = shiftCost c δ + coupledObj R c L_tgt (fun _ _ => 0) L
        + (∑ r, shiftSlope c L_tgt L_det r * δ r)
        + 2 * (c.sync : ℝ) * ((R : ℝ)⁻¹
            * ∑ r, ((L r - L_det r) - meanFin (fun r' => L r' - L_det r')) * δ r)
        + 2 * (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (L r - L_det r) * δ r) := by
  have hm : meanFin (fun r' => L r' - L_det r') = meanFin L - meanFin L_det := by
    simp only [meanFin, Finset.sum_sub_distrib, mul_sub]
  rw [coupledObj_shift_eq hR c L_tgt L δ]
  have hdiff : ∑ r, shiftSlope c L_tgt L r * δ r
      = (∑ r, shiftSlope c L_tgt L_det r * δ r)
        + 2 * (c.sync : ℝ) * ((R : ℝ)⁻¹
            * ∑ r, ((L r - L_det r) - meanFin (fun r' => L r' - L_det r')) * δ r)
        + 2 * (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (L r - L_det r) * δ r) := by
    rw [hm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by unfold shiftSlope; ring
  linarith

theorem syncCost_sub_le (c : Weights) (L L_det : Fin R → ℝ) :
    syncCost c (fun r => L r - L_det r) ≤ 2 * syncCost c L + 2 * syncCost c L_det := by
  have hm : meanFin (fun r => L r - L_det r) = meanFin L - meanFin L_det := by
    simp only [meanFin, Finset.sum_sub_distrib, mul_sub]
  have hvar : varFin (fun r => L r - L_det r) ≤ 2 * varFin L + 2 * varFin L_det := by
    unfold varFin
    calc _ ≤ (R : ℝ)⁻¹ * ∑ r, (2 * (L r - meanFin L) ^ 2 + 2 * (L_det r - meanFin L_det) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => by
            rw [hm]; nlinarith [sq_add_le_young (a := L r - meanFin L)
              (b := -(L_det r - meanFin L_det)) zero_lt_one]) (by positivity)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]; ring
  unfold syncCost; nlinarith [mul_le_mul_of_nonneg_left hvar c.sync.coe_nonneg]

theorem trackShiftCost_sub_le (c : Weights) (L_tgt : ℝ) (L L_det : Fin R → ℝ) :
    trackShiftCost c (fun r => L r - L_det r)
      ≤ 2 * trackCost c L_tgt L + 2 * trackCost c L_tgt L_det := by
  unfold trackShiftCost trackCost
  calc _ ≤ (R : ℝ)⁻¹ * ∑ r, (2 * ((c.tracking : ℝ) * (L r - L_tgt) ^ 2)
            + 2 * ((c.tracking : ℝ) * (L_det r - L_tgt) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => by
          have h1 : (L r - L_det r) ^ 2 ≤ 2 * (L r - L_tgt) ^ 2 + 2 * (L_det r - L_tgt) ^ 2 := by
            nlinarith [sq_add_le_young (a := L r - L_tgt) (b := -(L_det r - L_tgt)) zero_lt_one]
          nlinarith [mul_le_mul_of_nonneg_left h1 c.tracking.coe_nonneg]) (by positivity)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := 2), ← Finset.mul_sum (a := 2), mul_add]
        ring

section ExpectedSyncShift

variable {Ω : Type} [MeasurableSpace Ω]

private theorem aemeasurable_meanFin {P : Measure Ω} {L : Ω → Fin R → ℝ}
    (hL : ∀ r, AEMeasurable (fun ω => L ω r) P) : AEMeasurable (fun ω => meanFin (L ω)) P :=
  (Finset.aemeasurable_fun_sum Finset.univ fun r _ => hL r).const_mul _

private theorem aemeasurable_syncCost {P : Measure Ω} (c : Weights) {L : Ω → Fin R → ℝ}
    (hL : ∀ r, AEMeasurable (fun ω => L ω r) P) : AEMeasurable (fun ω => syncCost c (L ω)) P :=
  ((Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
    ((hL r).sub (aemeasurable_meanFin hL)).pow_const 2).const_mul _).const_mul _

private theorem aemeasurable_trackShiftCost {P : Measure Ω} (c : Weights) {δ : Ω → Fin R → ℝ}
    (hδ : ∀ r, AEMeasurable (fun ω => δ ω r) P) :
    AEMeasurable (fun ω => trackShiftCost c (δ ω)) P :=
  (Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
    ((hδ r).pow_const 2).const_mul _).const_mul _

theorem integrable_syncCost_of_coupledObj {P : Measure Ω} (c : Weights) (L_tgt : ℝ)
    {L : Ω → Fin R → ℝ} (hL_nn : ∀ ω r, 0 ≤ L ω r)
    (hL_meas : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P) :
    Integrable (fun ω => syncCost c (L ω)) P :=
  hobj.mono' (aemeasurable_syncCost c hL_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (syncCost_nonneg c (L ω))]
      linarith [syncCost_add_trackCost_le_coupledObj c L_tgt (hL_nn ω),
        trackCost_nonneg c L_tgt (L ω)])

theorem integrable_trackCost_of_coupledObj {P : Measure Ω} (c : Weights) (L_tgt : ℝ)
    {L : Ω → Fin R → ℝ} (hL_nn : ∀ ω r, 0 ≤ L ω r)
    (hL_meas : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P) :
    Integrable (fun ω => trackCost c L_tgt (L ω)) P := by
  have hm : AEMeasurable (fun ω => trackCost c L_tgt (L ω)) P :=
    aemeasurable_trackShiftCost c fun r => (hL_meas r).sub aemeasurable_const
  exact hobj.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (trackCost_nonneg c L_tgt (L ω))]
    linarith [syncCost_add_trackCost_le_coupledObj c L_tgt (hL_nn ω), syncCost_nonneg c (L ω)])

theorem integrable_syncCost_of_shiftCost {P : Measure Ω} (c : Weights) {δ : Ω → Fin R → ℝ}
    (hδ_meas : ∀ r, AEMeasurable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) :
    Integrable (fun ω => syncCost c (δ ω)) P :=
  hshift.mono' (aemeasurable_syncCost c hδ_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (syncCost_nonneg c (δ ω))]
      linarith [shiftCost_eq_sync_add_track c (δ ω), trackShiftCost_nonneg c (δ ω)])

theorem integrable_trackShiftCost_of_shiftCost {P : Measure Ω} (c : Weights) {δ : Ω → Fin R → ℝ}
    (hδ_meas : ∀ r, AEMeasurable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) :
    Integrable (fun ω => trackShiftCost c (δ ω)) P :=
  hshift.mono' (aemeasurable_trackShiftCost c hδ_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (trackShiftCost_nonneg c (δ ω))]
      linarith [shiftCost_eq_sync_add_track c (δ ω), syncCost_nonneg c (δ ω)])

private theorem centered_cross_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L_det : Fin R → ℝ) (L δ : Ω → Fin R → ℝ)
    (hL_nn : ∀ ω r, 0 ≤ L ω r) (hL_meas : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) :
    Integrable (fun ω => syncCost c (fun r => L ω r - L_det r)) P
      ∧ Integrable (fun ω => trackShiftCost c (fun r => L ω r - L_det r)) P
      ∧ Integrable (fun ω => 2 * (c.sync : ℝ) * ((R : ℝ)⁻¹
          * ∑ r, ((L ω r - L_det r) - meanFin (fun r' => L ω r' - L_det r')) * δ ω r)) P
      ∧ Integrable (fun ω => 2 * (c.tracking : ℝ)
          * ((R : ℝ)⁻¹ * ∑ r, (L ω r - L_det r) * δ ω r)) P := by
  have hδ_meas : ∀ r, AEMeasurable (fun ω => δ ω r) P := fun r =>
    (hδ_int r).aestronglyMeasurable.aemeasurable
  have hLsub_meas : ∀ r, AEMeasurable (fun ω => L ω r - L_det r) P := fun r =>
    (hL_meas r).sub aemeasurable_const
  have hsyncSub : Integrable (fun ω => syncCost c (fun r => L ω r - L_det r)) P :=
    (show Integrable (fun ω => 2 * syncCost c (L ω) + 2 * syncCost c L_det) P from
      ((integrable_syncCost_of_coupledObj c L_tgt hL_nn hL_meas hobj).const_mul 2).add
        (integrable_const _)).mono' (aemeasurable_syncCost c hLsub_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (syncCost_nonneg c _)]; exact syncCost_sub_le c (L ω) L_det)
  have htrackSub : Integrable (fun ω => trackShiftCost c (fun r => L ω r - L_det r)) P :=
    (show Integrable (fun ω => 2 * trackCost c L_tgt (L ω) + 2 * trackCost c L_tgt L_det) P from
      ((integrable_trackCost_of_coupledObj c L_tgt hL_nn hL_meas hobj).const_mul 2).add
        (integrable_const _)).mono' (aemeasurable_trackShiftCost c hLsub_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (trackShiftCost_nonneg c _)]
        exact trackShiftCost_sub_le c L_tgt (L ω) L_det)
  have hsyncCross : Integrable (fun ω => 2 * (c.sync : ℝ) * ((R : ℝ)⁻¹
      * ∑ r, ((L ω r - L_det r) - meanFin (fun r' => L ω r' - L_det r')) * δ ω r)) P :=
    (show Integrable (fun ω => syncCost c (fun r => L ω r - L_det r) + syncCost c (δ ω)) P from
      hsyncSub.add (integrable_syncCost_of_shiftCost c hδ_meas hshift)).mono'
      (((Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
        ((hLsub_meas r).sub (aemeasurable_meanFin hLsub_meas)).mul (hδ_meas r)).const_mul
          _).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, one_mul, inv_one] using
          abs_syncCross_le_young hR c (fun r => L ω r - L_det r) (δ ω) zero_lt_one)
  have htrackCross : Integrable (fun ω => 2 * (c.tracking : ℝ)
      * ((R : ℝ)⁻¹ * ∑ r, (L ω r - L_det r) * δ ω r)) P :=
    (show Integrable (fun ω =>
        trackShiftCost c (fun r => L ω r - L_det r) + trackShiftCost c (δ ω)) P from
      htrackSub.add (integrable_trackShiftCost_of_shiftCost c hδ_meas hshift)).mono'
      (((Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
        (hLsub_meas r).mul (hδ_meas r)).const_mul _).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, one_mul, inv_one] using
          abs_trackCross_le_young c (fun r => L ω r - L_det r) (δ ω) zero_lt_one)
  exact ⟨hsyncSub, htrackSub, hsyncCross, htrackCross⟩

/-- **Automatic integrability of shifted `coupledObj` (`integrable_coupledObj_add_shift`):**
requires no cross-term integrability assumption and no independence between `L` and `δ`. -/
theorem integrable_coupledObj_add_shift {P : Measure Ω} [IsProbabilityMeasure P]
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L δ : Ω → Fin R → ℝ)
    (hL_nn : ∀ ω r, 0 ≤ L ω r) (hL_meas : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) :
    Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r)) P := by
  obtain ⟨_, _, hsc, htc⟩ := centered_cross_integrable hR c L_tgt (fun _ => L_tgt) L δ
    hL_nn hL_meas hobj hδ_int hshift
  have hlin : Integrable (fun ω => ∑ r, shiftSlope c L_tgt (fun _ => L_tgt) r * δ ω r) P :=
    integrable_finsetSum Finset.univ fun r _ => (hδ_int r).const_mul _
  have heq : (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r))
      = fun ω => shiftCost c (δ ω) + coupledObj R c L_tgt (fun _ _ => 0) (L ω)
          + (∑ r, shiftSlope c L_tgt (fun _ => L_tgt) r * δ ω r)
          + 2 * (c.sync : ℝ) * ((R : ℝ)⁻¹
              * ∑ r, ((L ω r - L_tgt) - meanFin (fun r' => L ω r' - L_tgt)) * δ ω r)
          + 2 * (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (L ω r - L_tgt) * δ ω r) :=
    funext fun ω => coupledObj_shift_centered_eq hR c L_tgt (fun _ => L_tgt) (L ω) (δ ω)
  rw [heq]; exact (((hshift.add hobj).add hlin).add hsc).add htc

/-- **Centered Cauchy-Schwarz sync-shift expectation bound (ZERO `L ⊥ δ` needed)**
(`expected_coupledObj_add_shift_centered_le`): for any random level vector `L ≥ 0`, mean-zero `δ`,
and deterministic center `L_det`, the deterministic linear cross-term vanishes identically and
the fluctuation cross-terms are bounded by Cauchy-Schwarz. -/
theorem expected_coupledObj_add_shift_centered_le (P : Measure Ω) [IsProbabilityMeasure P]
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L_det : Fin R → ℝ) (L δ : Ω → Fin R → ℝ)
    (hL_nn : ∀ ω r, 0 ≤ L ω r) (hL_meas : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r) ∂P
      ≤ ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P
        + ∫ ω, shiftCost c (δ ω) ∂P
        + 2 * Real.sqrt ((∫ ω, syncCost c (fun r => L ω r - L_det r) ∂P)
            * (∫ ω, syncCost c (δ ω) ∂P))
        + 2 * Real.sqrt ((∫ ω, trackShiftCost c (fun r => L ω r - L_det r) ∂P)
            * (∫ ω, trackShiftCost c (δ ω) ∂P)) := by
  have hδ_meas : ∀ r, AEMeasurable (fun ω => δ ω r) P := fun r =>
    (hδ_int r).aestronglyMeasurable.aemeasurable
  have hsyncδ := integrable_syncCost_of_shiftCost c hδ_meas hshift
  have htrackδ := integrable_trackShiftCost_of_shiftCost c hδ_meas hshift
  obtain ⟨hsyncSub, htrackSub, hsyncCross_int, htrackCross_int⟩ :=
    centered_cross_integrable hR c L_tgt L_det L δ hL_nn hL_meas hobj hδ_int hshift
  set syncCross : Ω → ℝ := fun ω => 2 * (c.sync : ℝ) * ((R : ℝ)⁻¹
    * ∑ r, ((L ω r - L_det r) - meanFin (fun r' => L ω r' - L_det r')) * δ ω r)
  set trackCross : Ω → ℝ := fun ω =>
    2 * (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (L ω r - L_det r) * δ ω r)
  have hlin_int : Integrable (fun ω => ∑ r, shiftSlope c L_tgt L_det r * δ ω r) P :=
    integrable_finsetSum Finset.univ fun r _ => (hδ_int r).const_mul _
  have hlin_zero : ∫ ω, (∑ r, shiftSlope c L_tgt L_det r * δ ω r) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun r _ => (hδ_int r).const_mul _]
    simp [integral_const_mul, hmean]
  have hsplit : ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r) ∂P
      = ∫ ω, shiftCost c (δ ω) ∂P + ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P
        + ∫ ω, syncCross ω ∂P + ∫ ω, trackCross ω ∂P := by
    simp_rw [coupledObj_shift_centered_eq hR c L_tgt L_det]
    have h1 : Integrable (fun ω => shiftCost c (δ ω) + coupledObj R c L_tgt (fun _ _ => 0) (L ω))
        P := hshift.add hobj
    have h2 : Integrable (fun ω => shiftCost c (δ ω) + coupledObj R c L_tgt (fun _ _ => 0) (L ω)
        + ∑ r, shiftSlope c L_tgt L_det r * δ ω r) P := h1.add hlin_int
    have h3 : Integrable (fun ω => shiftCost c (δ ω) + coupledObj R c L_tgt (fun _ _ => 0) (L ω)
        + (∑ r, shiftSlope c L_tgt L_det r * δ ω r) + syncCross ω) P := h2.add hsyncCross_int
    rw [integral_add h3 htrackCross_int, integral_add h2 hsyncCross_int,
      integral_add h1 hlin_int, integral_add hshift hobj, hlin_zero, add_zero]
  have hsync_cs : ∫ ω, syncCross ω ∂P
      ≤ 2 * Real.sqrt ((∫ ω, syncCost c (fun r => L ω r - L_det r) ∂P)
          * (∫ ω, syncCost c (δ ω) ∂P)) :=
    le_two_sqrt_mul_of_forall_young (integral_nonneg fun ω => syncCost_nonneg c _)
      (integral_nonneg fun ω => syncCost_nonneg c _) fun α hα => by
        have hrhs : Integrable (fun ω =>
            α * syncCost c (fun r => L ω r - L_det r) + α⁻¹ * syncCost c (δ ω)) P :=
          (hsyncSub.const_mul α).add (hsyncδ.const_mul α⁻¹)
        have hle := integral_mono hsyncCross_int hrhs fun ω => (le_abs_self _).trans
          (abs_syncCross_le_young hR c (fun r => L ω r - L_det r) (δ ω) hα)
        rwa [integral_add (hsyncSub.const_mul α) (hsyncδ.const_mul α⁻¹),
          integral_const_mul (μ := P) α, integral_const_mul (μ := P) α⁻¹] at hle
  have htrack_cs : ∫ ω, trackCross ω ∂P
      ≤ 2 * Real.sqrt ((∫ ω, trackShiftCost c (fun r => L ω r - L_det r) ∂P)
          * (∫ ω, trackShiftCost c (δ ω) ∂P)) :=
    le_two_sqrt_mul_of_forall_young (integral_nonneg fun ω => trackShiftCost_nonneg c _)
      (integral_nonneg fun ω => trackShiftCost_nonneg c _) fun β hβ => by
        have hrhs : Integrable (fun ω =>
            β * trackShiftCost c (fun r => L ω r - L_det r) + β⁻¹ * trackShiftCost c (δ ω)) P :=
          (htrackSub.const_mul β).add (htrackδ.const_mul β⁻¹)
        have hle := integral_mono htrackCross_int hrhs fun ω => (le_abs_self _).trans
          (abs_trackCross_le_young c (fun r => L ω r - L_det r) (δ ω) hβ)
        rwa [integral_add (htrackSub.const_mul β) (htrackδ.const_mul β⁻¹),
          integral_const_mul (μ := P) β, integral_const_mul (μ := P) β⁻¹] at hle
  linarith

/-- **General Cauchy-Schwarz sync-shift expectation bound (ZERO `L ⊥ δ` needed)**
(`expected_coupledObj_add_shift_le_cauchySchwarz`). -/
theorem expected_coupledObj_add_shift_le_cauchySchwarz (P : Measure Ω) [IsProbabilityMeasure P]
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L δ : Ω → Fin R → ℝ)
    (hL_nn : ∀ ω r, 0 ≤ L ω r) (hL_meas : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r) ∂P
      ≤ ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P
        + ∫ ω, shiftCost c (δ ω) ∂P
        + 2 * Real.sqrt ((∫ ω, syncCost c (L ω) ∂P) * (∫ ω, syncCost c (δ ω) ∂P))
        + 2 * Real.sqrt ((∫ ω, trackCost c L_tgt (L ω) ∂P)
            * (∫ ω, trackShiftCost c (δ ω) ∂P)) := by
  have h := expected_coupledObj_add_shift_centered_le P hR c L_tgt (fun _ => L_tgt) L δ
    hL_nn hL_meas hobj hδ_int hshift hmean
  have hsync_eq : ∀ ω, syncCost c (fun r => L ω r - L_tgt) = syncCost c (L ω) := fun ω => by
    unfold syncCost varFin
    have hm : meanFin (fun r => L ω r - L_tgt) = meanFin (L ω) - L_tgt := by
      have hR' : (R : ℝ) ≠ 0 := by positivity
      simp only [meanFin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; field_simp [hR']
    congr 2; exact Finset.sum_congr rfl fun r _ => by rw [hm]; ring
  simpa only [hsync_eq, trackShiftCost, trackCost] using h

/-- **Equalized-level expectation bound (zero sync cross-term, ZERO `L ⊥ δ` needed)**
(`expected_coupledObj_const_add_shift_le`). -/
theorem expected_coupledObj_const_add_shift_le (P : Measure Ω) [IsProbabilityMeasure P]
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L_det : ℝ) (L δ : Ω → Fin R → ℝ)
    (hconst : ∀ ω r r', L ω r = L ω r')
    (hL_nn : ∀ ω r, 0 ≤ L ω r) (hL_meas : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r) ∂P
      ≤ ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P
        + ∫ ω, shiftCost c (δ ω) ∂P
        + 2 * Real.sqrt ((∫ ω, trackShiftCost c (fun r => L ω r - L_det) ∂P)
            * (∫ ω, trackShiftCost c (δ ω) ∂P)) := by
  have h := expected_coupledObj_add_shift_centered_le P hR c L_tgt (fun _ => L_det) L δ
    hL_nn hL_meas hobj hδ_int hshift hmean
  have hsync0 : ∀ ω, syncCost c (fun r => L ω r - L_det) = 0 := fun ω =>
    syncCost_eq_zero_of_const c fun r r' => by rw [hconst ω r r']
  simpa only [hsync0, integral_zero, zero_mul, Real.sqrt_zero, mul_zero, add_zero] using h

/-- **Exact zero-overhead theorem for equalized levels in low-latency mode (`c.tracking = 0`)**:
`E[coupledObj(L + δ)] = E[coupledObj(L)] + E[shiftCost(δ)]` identically without independence. -/
theorem expected_coupledObj_const_add_shift_eq_of_lowLatency (P : Measure Ω)
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (htrk : (c.tracking : ℝ) = 0)
    (L_tgt : ℝ) (L δ : Ω → Fin R → ℝ) (hconst : ∀ ω r r', L ω r = L ω r')
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r) ∂P
      = ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P + ∫ ω, shiftCost c (δ ω) ∂P := by
  have heq : ∀ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r)
      = shiftCost c (δ ω) + coupledObj R c L_tgt (fun _ _ => 0) (L ω)
        + (R : ℝ)⁻¹ * ∑ r, (c.latency : ℝ) * δ ω r := fun ω => by
    simpa only [htrk, mul_zero, zero_mul, add_zero] using
      coupledObj_shift_eq_of_const hR c L_tgt (hconst ω) (δ ω)
  have hlat_int : Integrable (fun ω => (R : ℝ)⁻¹ * ∑ r, (c.latency : ℝ) * δ ω r) P :=
    (integrable_finsetSum Finset.univ fun r _ => (hδ_int r).const_mul _).const_mul _
  have hlat_zero : ∫ ω, ((R : ℝ)⁻¹ * ∑ r, (c.latency : ℝ) * δ ω r) ∂P = 0 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ => (hδ_int r).const_mul _]
    simp [integral_const_mul, hmean]
  have h1 : Integrable (fun ω => shiftCost c (δ ω) + coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P :=
    hshift.add hobj
  simp_rw [heq]
  rw [integral_add h1 hlat_int, integral_add hshift hobj, hlat_zero, add_zero, add_comm]

/-- Combined single-square-root Cauchy-Schwarz bound:
`E[coupledObj(L + δ)] ≤ E[coupledObj(L)] + E[shiftCost(δ)]
  + 2 √(E[coupledObj(L)] * E[shiftCost(δ)])`. -/
theorem expected_coupledObj_add_shift_le_combined (P : Measure Ω) [IsProbabilityMeasure P]
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L δ : Ω → Fin R → ℝ)
    (hL_nn : ∀ ω r, 0 ≤ L ω r) (hL_meas : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r) ∂P
      ≤ ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P
        + ∫ ω, shiftCost c (δ ω) ∂P
        + 2 * Real.sqrt ((∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P)
            * (∫ ω, shiftCost c (δ ω) ∂P)) := by
  have hδ_meas : ∀ r, AEMeasurable (fun ω => δ ω r) P := fun r =>
    (hδ_int r).aestronglyMeasurable.aemeasurable
  have hsyncL := integrable_syncCost_of_coupledObj c L_tgt hL_nn hL_meas hobj
  have htrackL := integrable_trackCost_of_coupledObj c L_tgt hL_nn hL_meas hobj
  have hsyncδ := integrable_syncCost_of_shiftCost c hδ_meas hshift
  have htrackδ := integrable_trackShiftCost_of_shiftCost c hδ_meas hshift
  set sL := ∫ ω, syncCost c (L ω) ∂P; set tL := ∫ ω, trackCost c L_tgt (L ω) ∂P
  set sδ := ∫ ω, syncCost c (δ ω) ∂P; set tδ := ∫ ω, trackShiftCost c (δ ω) ∂P
  set oL := ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P
  set shδ := ∫ ω, shiftCost c (δ ω) ∂P
  have hsL0 : 0 ≤ sL := integral_nonneg fun ω => syncCost_nonneg c (L ω)
  have htL0 : 0 ≤ tL := integral_nonneg fun ω => trackCost_nonneg c L_tgt (L ω)
  have hsδ0 : 0 ≤ sδ := integral_nonneg fun ω => syncCost_nonneg c (δ ω)
  have htδ0 : 0 ≤ tδ := integral_nonneg fun ω => trackShiftCost_nonneg c (δ ω)
  have hstL : sL + tL ≤ oL := by
    rw [← integral_add hsyncL htrackL]
    exact integral_mono (hsyncL.add htrackL) hobj fun ω =>
      syncCost_add_trackCost_le_coupledObj c L_tgt (hL_nn ω)
  have hstδ : sδ + tδ = shδ := (integral_add hsyncδ htrackδ).symm
  have hcs2 : Real.sqrt (sL * sδ) + Real.sqrt (tL * tδ) ≤ Real.sqrt (oL * shδ) := by
    refine le_trans (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm.le
      (Real.sqrt_le_sqrt ?_)
    have h1 : (Real.sqrt (sL * sδ) + Real.sqrt (tL * tδ)) ^ 2
        = sL * sδ + tL * tδ + 2 * (Real.sqrt (sL * tδ) * Real.sqrt (tL * sδ)) := by
      rw [add_sq, Real.sq_sqrt (mul_nonneg hsL0 hsδ0), Real.sq_sqrt (mul_nonneg htL0 htδ0),
        mul_assoc 2,
        show Real.sqrt (sL * sδ) * Real.sqrt (tL * tδ) = Real.sqrt (sL * tδ) * Real.sqrt (tL * sδ)
          by rw [← Real.sqrt_mul (mul_nonneg hsL0 hsδ0), ← Real.sqrt_mul (mul_nonneg hsL0 htδ0)]
             congr 1; ring]
      ring
    have ham := sq_nonneg (Real.sqrt (sL * tδ) - Real.sqrt (tL * sδ))
    rw [sub_sq, Real.sq_sqrt (mul_nonneg hsL0 htδ0), Real.sq_sqrt (mul_nonneg htL0 hsδ0)] at ham
    nlinarith [mul_le_mul_of_nonneg_right hstL (show 0 ≤ sδ + tδ by linarith)]
  linarith [expected_coupledObj_add_shift_le_cauchySchwarz P hR c L_tgt L δ
    hL_nn hL_meas hobj hδ_int hshift hmean]

end ExpectedSyncShift

end SyncShiftBounds

/-! ## Section 2: Epoch `SpeakerStats` empirical tail, concentration, and ERM risk -/

section EpochStatsAndErm

/-! ### Exact algebraic bridge from `SpeakerStats` to `empTailAvg` -/

/-- Per-block late indicator on `latencyGrid maxLat`: an unrecovered block (`none`) is late at
every grid point; a recovered block `some d` is late at `j` iff `latencyGrid maxLat j < d`. -/
def blockLateInd (maxLat : ℝ) (obs : Option ℝ) (j : Fin (gridSteps + 1)) : ℝ :=
  match obs with
  | none => 1
  | some d => if latencyGrid maxLat j < d then 1 else 0

theorem blockLateInd_mem_Icc (maxLat : ℝ) (obs : Option ℝ) (j : Fin (gridSteps + 1)) :
    blockLateInd maxLat obs j ∈ Set.Icc (0 : ℝ) 1 := by
  cases obs with
  | none => simp [blockLateInd]
  | some d => simp only [blockLateInd]; split_ifs <;> simp

theorem blockLateInd_antitone {maxLat : ℝ} (hmax : 0 ≤ maxLat) (obs : Option ℝ) :
    Antitone (blockLateInd maxLat obs) := by
  intro j₁ j₂ hle
  cases obs with
  | none => simp [blockLateInd]
  | some d =>
      simp only [blockLateInd]
      have hg := latencyGrid_mono hmax hle
      split_ifs <;> linarith

def recordBlockObs (maxLat : ℝ) (s : SpeakerStats) : Option ℝ → SpeakerStats
  | some d => s.recordRecovered maxLat d
  | none => s.recordUnrecovered

def statsOfEpochObs (maxLat : ℝ) (obs : List (Option ℝ)) : SpeakerStats :=
  obs.foldl (recordBlockObs maxLat) SpeakerStats.empty

theorem statsOfEpochObs_counts_length (maxLat : ℝ) (obs : List (Option ℝ)) :
    (statsOfEpochObs maxLat obs).counts.length = gridSteps + 1 := by
  have h : ∀ (l : List (Option ℝ)) (s : SpeakerStats), s.counts.length = gridSteps + 1 →
      (l.foldl (recordBlockObs maxLat) s).counts.length = gridSteps + 1 := by
    intro l; induction l with
    | nil => exact fun _ hs => hs
    | cons x xs ih =>
        intro s hs; rw [List.foldl_cons]; apply ih
        cases x with
        | none => rw [recordBlockObs, recordUnrecovered_counts_length, hs]
        | some d => rw [recordBlockObs, recordRecovered_counts_length, hs]
  exact h obs SpeakerStats.empty (by simp [SpeakerStats.empty])

theorem statsOfEpochObs_total (maxLat : ℝ) (obs : List (Option ℝ)) :
    (statsOfEpochObs maxLat obs).total = obs.length := by
  have h : ∀ (l : List (Option ℝ)) (s : SpeakerStats),
      (l.foldl (recordBlockObs maxLat) s).total = s.total + l.length := by
    intro l; induction l with
    | nil => intro s; simp
    | cons x xs ih =>
        intro s; rw [List.foldl_cons, ih]
        cases x with
        | none =>
            simp only [recordBlockObs, SpeakerStats.recordUnrecovered, List.length_cons]; omega
        | some d =>
            simp only [recordBlockObs, SpeakerStats.recordRecovered, List.length_cons]
            cases bucketIdx maxLat d <;> dsimp only <;> omega
  unfold statsOfEpochObs; simpa [SpeakerStats.empty] using h obs SpeakerStats.empty

theorem statsOfEpochObs_lateCount {maxLat : ℝ} (hmax : 0 ≤ maxLat) (obs : List (Option ℝ))
    (j : Fin (gridSteps + 1)) :
    ((statsOfEpochObs maxLat obs).lateCount j : ℝ)
      = (obs.map fun o => blockLateInd maxLat o j).sum := by
  have h : ∀ (l : List (Option ℝ)) (s : SpeakerStats), s.counts.length = gridSteps + 1 →
      ((l.foldl (recordBlockObs maxLat) s).lateCount j : ℝ)
        = (s.lateCount j : ℝ) + (l.map fun o => blockLateInd maxLat o j).sum := by
    intro l; induction l with
    | nil => intro s _; simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    | cons x xs ih =>
        intro s hs; rw [List.foldl_cons, List.map_cons, List.sum_cons]
        cases x with
        | none =>
            dsimp only [recordBlockObs]
            rw [ih _ ((recordUnrecovered_counts_length s).trans hs),
              recordUnrecovered_lateCount s j]
            simp only [blockLateInd, Nat.cast_add, Nat.cast_one]; ring
        | some d =>
            dsimp only [recordBlockObs]
            rw [ih _ ((recordRecovered_counts_length maxLat s d).trans hs),
              recordRecovered_lateCount hmax hs d j]
            simp only [blockLateInd]; split_ifs <;> push_cast <;> ring
  have hempty : (SpeakerStats.empty.lateCount j : ℝ) = 0 := by
    have h0 : SpeakerStats.empty.recoveredAbove j = 0 := by
      unfold SpeakerStats.recoveredAbove SpeakerStats.countAt SpeakerStats.empty
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs
      · simp [List.getD_eq_getElem?_getD, k.isLt]
      · rfl
    rw [SpeakerStats.lateCount, h0]; simp only [SpeakerStats.empty, add_zero, Nat.cast_zero]
  rw [statsOfEpochObs, h obs SpeakerStats.empty (by simp [SpeakerStats.empty]), hempty, zero_add]

/-- **Exact equivalence of `SpeakerStats.empMissRate` and `PolynomialBufferOpt.empTailAvg`**
(`statsOfEpochObs_empMissRate_eq_empTailAvg`). -/
theorem statsOfEpochObs_empMissRate_eq_empTailAvg {Ω : Type*} {N : ℕ} (hN : 0 < N)
    {maxLat : ℝ} (hmax : 0 ≤ maxLat) (obs : Fin N → Ω → Option ℝ) (ω : Ω)
    (j : Fin (gridSteps + 1)) :
    (statsOfEpochObs maxLat (List.ofFn fun k => obs k ω)).empMissRate j
      = empTailAvg (fun k j' ω' => blockLateInd maxLat (obs k ω') j') ω j := by
  have htot : (statsOfEpochObs maxLat (List.ofFn fun k => obs k ω)).total = N := by
    rw [statsOfEpochObs_total, List.length_ofFn]
  unfold SpeakerStats.empMissRate empTailAvg
  rw [htot, ite_eq_right hN.ne', statsOfEpochObs_lateCount hmax, List.map_ofFn, List.sum_ofFn,
    div_eq_inv_mul]; rfl

/-- **Ratchet invariance at `chooseEpochLevels` level** (`chooseEpochLevels_unrecovered_invariant`):
zeroing `unrecovered` in the numerator leaves `chooseEpochLevels` identically unchanged. -/
theorem chooseEpochLevels_unrecovered_invariant {H : Type} {R : ℕ}
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (stats : Fin R → SpeakerStats)
    (hlen : ∀ r, (stats r).counts.length = gridSteps + 1) :
    chooseEpochLevels cfg p stats
      = chooseEpochLevels cfg p (fun r => { stats r with unrecovered := 0 }) := by
  rw [chooseEpochLevels_eq_coupledIdx cfg p stats hlen,
    chooseEpochLevels_eq_coupledIdx cfg p (fun r => { stats r with unrecovered := 0 }) hlen,
    (empMissRate_unrecovered_invariant cfg p stats).2]

private theorem piecewiseGrid_mem_Icc {maxLat : ℝ} (hmax : 0 ≤ maxLat)
    (j : Fin (gridSteps + 1)) : piecewiseGrid maxLat j ∈ Set.Icc 0 maxLat :=
  ⟨piecewiseGrid_nonneg hmax j, piecewiseGrid_le_maxLat hmax j⟩

theorem chooseEpochLevels_mem_Icc {H : Type} {R : ℕ} (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (hmax : 0 ≤ p.maxLat) (stats : Fin R → SpeakerStats) (r : Fin R) :
    0 ≤ chooseEpochLevels cfg p stats r ∧ chooseEpochLevels cfg p stats r ≤ p.maxLat := by
  unfold chooseEpochLevels
  exact piecewiseGrid_mem_Icc hmax _

/-! ### Uniform-grid helpers, `epochDelayWeight`, and `gridObjCap` -/

/-- Total per-second delay weight applied to `empMissRate` in `epochDelayCost`. -/
def epochDelayWeight (p : ProtocolParams ℝ) : ℝ := p.weights.missed + p.weights.discontinuities

theorem epochDelayCost_eq (p : ProtocolParams ℝ) (s : SpeakerStats) (j : Fin (gridSteps + 1)) :
    epochDelayCost p s j = epochDelayWeight p * s.empMissRate j := rfl

theorem epochDelayWeight_paramsOfTold_nonneg {H : Type} {R : ℕ} (m : Told H R)
    (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) :
    0 ≤ epochDelayWeight (paramsOfTold m lookahead c u adaptTime) := by
  have := m.rate_pos.le; have := c.missed.coe_nonneg; have := c.discontinuities.coe_nonneg
  unfold epochDelayWeight paramsOfTold deriveProtocolParams ObjectiveWeights.ofWeights
    ToldConfig.ofTold
  dsimp only; positivity

theorem paramsOfTold_maxLat_pos {H : Type} {R : ℕ} (m : Told H R)
    (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) :
    0 < (paramsOfTold m lookahead c u adaptTime).maxLat :=
  lt_of_lt_of_le (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)

theorem uniformGrid_strictMono {maxLat : ℝ} {M : ℕ} (hmax : 0 < maxLat) (hM : 0 < M) :
    StrictMono (uniformGrid maxLat M) := fun i j hij => by
  unfold uniformGrid
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hij' hM') hmax

def liftGridCurve {R : ℕ} (maxLat : ℝ) (f : Fin R → Fin (gridSteps + 1) → ℝ)
    (r : Fin R) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ j : Fin (gridSteps + 1), piecewiseGrid maxLat j = x
    then f r h.choose else 0

theorem liftGridCurve_piecewiseGrid {R : ℕ} {maxLat : ℝ} (hmax : 0 < maxLat)
    (f : Fin R → Fin (gridSteps + 1) → ℝ) (r : Fin R) (j : Fin (gridSteps + 1)) :
    liftGridCurve maxLat f r (piecewiseGrid maxLat j) = f r j := by
  classical
  have hex : ∃ k : Fin (gridSteps + 1),
      piecewiseGrid maxLat k = piecewiseGrid maxLat j := ⟨j, rfl⟩
  rw [liftGridCurve, dite_eq_left hex]; congr 1
  exact (piecewiseGrid_strictMono hmax).injective hex.choose_spec

/-- Explicit upper cap on `coupledObj R c L_tgt D L` for `L ∈ [0, maxLat]` and `D ≤ D_max`. -/
def gridObjCap (c : Weights) (L_tgt maxLat D_max : ℝ) : ℝ :=
  (c.sync : ℝ) * (maxLat ^ 2 / 4) + (c.latency : ℝ) * maxLat
    + (c.tracking : ℝ) * max (L_tgt ^ 2) ((maxLat - L_tgt) ^ 2) + D_max

theorem gridObjCap_nonneg (c : Weights) (L_tgt : ℝ) {maxLat D_max : ℝ}
    (hmax : 0 ≤ maxLat) (hD : 0 ≤ D_max) : 0 ≤ gridObjCap c L_tgt maxLat D_max := by
  have := c.sync.coe_nonneg; have := c.latency.coe_nonneg; have := c.tracking.coe_nonneg
  have : 0 ≤ max (L_tgt ^ 2) ((maxLat - L_tgt) ^ 2) := le_trans (sq_nonneg _) (le_max_left _ _)
  unfold gridObjCap; positivity

theorem coupledObj_le_gridObjCap {R : ℕ} (c : Weights) (L_tgt : ℝ) {maxLat D_max : ℝ}
    (hmax : 0 ≤ maxLat) (hD_nn : 0 ≤ D_max) {D : Fin R → ℝ → ℝ} {L : Fin R → ℝ}
    (hL : ∀ r, 0 ≤ L r ∧ L r ≤ maxLat) (hD : ∀ r, D r (L r) ≤ D_max) :
    coupledObj R c L_tgt D L ≤ gridObjCap c L_tgt maxLat D_max := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp only [coupledObj, varFin, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact gridObjCap_nonneg c L_tgt hmax hD_nn
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hvar : varFin L ≤ maxLat ^ 2 / 4 := (varFin_le_meanSq L (maxLat / 2)).trans <| by
    calc (R : ℝ)⁻¹ * ∑ r : Fin R, (L r - maxLat / 2) ^ 2
        ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, (maxLat ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => by
            have := (hL r).1; have := (hL r).2; nlinarith) (by positivity)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hRpos.ne']
  have hsum : (R : ℝ)⁻¹ * ∑ r : Fin R, (levelPenalty c L_tgt (L r) + D r (L r))
      ≤ (c.latency : ℝ) * maxLat
        + (c.tracking : ℝ) * max (L_tgt ^ 2) ((maxLat - L_tgt) ^ 2) + D_max := by
    calc _ ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, ((c.latency : ℝ) * maxLat
            + (c.tracking : ℝ) * max (L_tgt ^ 2) ((maxLat - L_tgt) ^ 2) + D_max) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => by
            have h1 := (hL r).1; have h2 := (hL r).2
            have hsq : (L r - L_tgt) ^ 2 ≤ max (L_tgt ^ 2) ((maxLat - L_tgt) ^ 2) := by
              rcases le_total (L r) L_tgt with hlt | hge
              · exact le_trans (by nlinarith) (le_max_left _ _)
              · exact le_trans (by nlinarith) (le_max_right _ _)
            unfold levelPenalty
            linarith [mul_le_mul_of_nonneg_left h2 c.latency.coe_nonneg,
              mul_le_mul_of_nonneg_left hsq c.tracking.coe_nonneg, hD r]) (by positivity)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hRpos.ne']
  unfold coupledObj gridObjCap; linarith [mul_le_mul_of_nonneg_left hvar c.sync.coe_nonneg]

theorem coupledObj_nonneg {R : ℕ} (c : Weights) (L_tgt : ℝ) {D : Fin R → ℝ → ℝ} {L : Fin R → ℝ}
    (hL : ∀ r, 0 ≤ L r) (hD : ∀ r, 0 ≤ D r (L r)) : 0 ≤ coupledObj R c L_tgt D L := by
  rw [coupledObj_eq_zero_add_delay]
  exact add_nonneg (coupledObj_zero_nonneg c L_tgt L hL)
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ => hD r))

/-! ### Residue-class Hoeffding concentration modulo a mixing event `E_mix` -/

/-- Multi-speaker one-sided residue-class Hoeffding failure bound over `R` speakers,
`gridSteps + 1` grid points plus 1 reference point per speaker, `N` blocks, and `mres + 1`
residue classes. -/
def epochErmHoeffdingBound (R N mres : ℕ) (ε : ℝ) : ℝ :=
  (R : ℝ) * ((((gridSteps + 1 : ℕ) : ℝ) + 1) * ((mres : ℝ) + 1)
    * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2))

theorem epochErmHoeffdingBound_nonneg (R N mres : ℕ) (ε : ℝ) :
    0 ≤ epochErmHoeffdingBound R N mres ε := by unfold epochErmHoeffdingBound; positivity

/-- Uniform-grid one-sided upper-tail concentration bound across all `R` speakers and
`gridSteps + 1` grid points, modulo `E_mix`. -/
theorem measure_empMissRate_sub_true_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R N : ℕ} (hN : 0 < N) (mres : ℕ)
    (maxLat : ℝ) (miss : Fin R → Fin N → Fin (gridSteps + 1) → Ω → ℝ)
    (hI : ∀ r k j, AEMeasurable (miss r k j) P)
    (h01 : ∀ r k j ω, miss r k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ r (j : Fin (gridSteps + 1)) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => miss r k j) P)
    (stats : Ω → Fin R → SpeakerStats) (p_true : Fin R → ℝ → ℝ)
    (E_mix : Set Ω) {p_mix ε β_hi : ℝ} (hpmix : 0 ≤ p_mix) (hε : 0 ≤ ε)
    (hEmix : P E_mix ≤ ENNReal.ofReal p_mix)
    (hmean_hi : ∀ r j, meanTailAvg P (miss r) j ≤ p_true r (piecewiseGrid maxLat j) + β_hi)
    (hcouple_hi : ∀ ω, ω ∉ E_mix → ∀ r j, (stats ω r).empMissRate j ≤ empTailAvg (miss r) ω j) :
    P {ω | ∃ r j, ε + β_hi < (stats ω r).empMissRate j
        - p_true r (piecewiseGrid maxLat j)}
      ≤ ENNReal.ofReal (p_mix + (R : ℝ) * (((gridSteps + 1 : ℕ) : ℝ) * ((mres : ℝ) + 1)
          * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2))) := by
  have hsub : {ω | ∃ r j, ε + β_hi < (stats ω r).empMissRate j
          - p_true r (piecewiseGrid maxLat j)}
      ⊆ E_mix ∪ ⋃ r : Fin R, ⋃ j : Fin (gridSteps + 1),
          {ω | ε ≤ empTailAvg (miss r) ω j - meanTailAvg P (miss r) j} := fun ω ⟨r, j, hlt⟩ => by
    by_cases hω : ω ∈ E_mix
    · exact Or.inl hω
    · refine Or.inr (Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨j, ?_⟩⟩)
      change ε ≤ empTailAvg (miss r) ω j - meanTailAvg P (miss r) j
      linarith [hcouple_hi ω hω r j, hmean_hi r j]
  calc P _ ≤ P (E_mix ∪ ⋃ r, ⋃ j, {ω | ε ≤ empTailAvg (miss r) ω j - meanTailAvg P (miss r) j}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal p_mix + ∑ _r : Fin R, ∑ _j : Fin (gridSteps + 1),
            ENNReal.ofReal (((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) :=
        (measure_union_le _ _).trans (add_le_add hEmix ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun r _ => (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun j _ => measure_empTailAvg_sub_mean_ge_le hN mres (miss r) j
              (fun k => hI r k j) (fun k ω => h01 r k j ω) (hind r j) hε))))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast (gridSteps + 1), ← ENNReal.ofReal_natCast R,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add hpmix (by positivity)]; congr 1; ring

/-- Uniform-grid one-sided lower-tail concentration bound across all `R` speakers and
`gridSteps + 1` grid points, modulo `E_mix`. -/
theorem measure_true_sub_empMissRate_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R N : ℕ} (hN : 0 < N) (mres : ℕ)
    (maxLat : ℝ) (miss : Fin R → Fin N → Fin (gridSteps + 1) → Ω → ℝ)
    (hI : ∀ r k j, AEMeasurable (miss r k j) P)
    (h01 : ∀ r k j ω, miss r k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ r (j : Fin (gridSteps + 1)) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => miss r k j) P)
    (stats : Ω → Fin R → SpeakerStats) (p_true : Fin R → ℝ → ℝ)
    (E_mix : Set Ω) {p_mix ε β_lo : ℝ} (hpmix : 0 ≤ p_mix) (hε : 0 ≤ ε)
    (hEmix : P E_mix ≤ ENNReal.ofReal p_mix)
    (hmean_lo : ∀ r j, p_true r (piecewiseGrid maxLat j) ≤ meanTailAvg P (miss r) j + β_lo)
    (hcouple_lo : ∀ ω, ω ∉ E_mix → ∀ r j, empTailAvg (miss r) ω j ≤ (stats ω r).empMissRate j) :
    P {ω | ∃ r j, ε + β_lo < p_true r (piecewiseGrid maxLat j)
        - (stats ω r).empMissRate j}
      ≤ ENNReal.ofReal (p_mix + (R : ℝ) * (((gridSteps + 1 : ℕ) : ℝ) * ((mres : ℝ) + 1)
          * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2))) := by
  have hsub : {ω | ∃ r j, ε + β_lo < p_true r (piecewiseGrid maxLat j)
          - (stats ω r).empMissRate j}
      ⊆ E_mix ∪ ⋃ r : Fin R, ⋃ j : Fin (gridSteps + 1),
          {ω | ε ≤ meanTailAvg P (miss r) j - empTailAvg (miss r) ω j} := fun ω ⟨r, j, hlt⟩ => by
    by_cases hω : ω ∈ E_mix
    · exact Or.inl hω
    · refine Or.inr (Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨j, ?_⟩⟩)
      change ε ≤ meanTailAvg P (miss r) j - empTailAvg (miss r) ω j
      linarith [hcouple_lo ω hω r j, hmean_lo r j]
  calc P _ ≤ P (E_mix ∪ ⋃ r, ⋃ j, {ω | ε ≤ meanTailAvg P (miss r) j - empTailAvg (miss r) ω j}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal p_mix + ∑ _r : Fin R, ∑ _j : Fin (gridSteps + 1),
            ENNReal.ofReal (((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) :=
        (measure_union_le _ _).trans (add_le_add hEmix ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun r _ => (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun j _ => measure_mean_sub_empTailAvg_ge_le hN mres (miss r) j
              (fun k => hI r k j) (fun k ω => h01 r k j ω) (hind r j) hε))))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast (gridSteps + 1), ← ENNReal.ofReal_natCast R,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add hpmix (by positivity)]; congr 1; ring

/-- **Multi-speaker one-sided + reference-point residue-class concentration modulo `E_mix`**
(`measure_oneSided_empMissRate_gt_le`): applies `PolynomialBufferOpt.measure_oneSided_empTail_gt_le`
per speaker, keeping the union factor strictly linear in `R * (gridSteps + 2)`. -/
theorem measure_oneSided_empMissRate_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R N : ℕ} (hN : 0 < N) (mres : ℕ)
    (maxLat : ℝ) (miss : Fin R → Fin N → Fin (gridSteps + 1) → Ω → ℝ)
    (hI : ∀ r k j, AEMeasurable (miss r k j) P)
    (h01 : ∀ r k j ω, miss r k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ r (j : Fin (gridSteps + 1)) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => miss r k j) P)
    (stats : Ω → Fin R → SpeakerStats) (p_true : Fin R → ℝ → ℝ)
    (j_ref : Fin R → Fin (gridSteps + 1)) (E_mix : Set Ω) {p_mix ε β : ℝ}
    (hpmix : 0 ≤ p_mix) (hε : 0 ≤ ε)
    (hEmix : P E_mix ≤ ENNReal.ofReal p_mix)
    (hmean_lo : ∀ r j, p_true r (piecewiseGrid maxLat j) ≤ meanTailAvg P (miss r) j + β)
    (hmean_hi : ∀ r,
      meanTailAvg P (miss r) (j_ref r) ≤ p_true r (piecewiseGrid maxLat (j_ref r)) + β)
    (hcouple_lo : ∀ ω, ω ∉ E_mix → ∀ r j, empTailAvg (miss r) ω j ≤ (stats ω r).empMissRate j)
    (hcouple_hi : ∀ ω, ω ∉ E_mix → ∀ r,
      (stats ω r).empMissRate (j_ref r) ≤ empTailAvg (miss r) ω (j_ref r)) :
    P {ω | (∃ r j, ε + β < p_true r (piecewiseGrid maxLat j)
              - (stats ω r).empMissRate j)
        ∨ (∃ r, ε + β < (stats ω r).empMissRate (j_ref r)
              - p_true r (piecewiseGrid maxLat (j_ref r)))}
      ≤ ENNReal.ofReal (p_mix + epochErmHoeffdingBound R N mres ε) := by
  have hsub : {ω | (∃ r j, ε + β < p_true r (piecewiseGrid maxLat j)
                - (stats ω r).empMissRate j)
          ∨ (∃ r, ε + β < (stats ω r).empMissRate (j_ref r)
                - p_true r (piecewiseGrid maxLat (j_ref r)))}
      ⊆ E_mix ∪ ⋃ r : Fin R,
          {ω | (∃ j : Fin (gridSteps + 1), ε < meanTailAvg P (miss r) j - empTailAvg (miss r) ω j)
              ∨ ε < empTailAvg (miss r) ω (j_ref r) - meanTailAvg P (miss r) (j_ref r)} := by
    intro ω hω; by_cases hm : ω ∈ E_mix
    · exact Or.inl hm
    · refine Or.inr ?_
      rcases hω with ⟨r, j, hlt⟩ | ⟨r, hlt⟩
      · exact Set.mem_iUnion.2 ⟨r, Or.inl ⟨j, by linarith [hmean_lo r j, hcouple_lo ω hm r j]⟩⟩
      · exact Set.mem_iUnion.2 ⟨r, Or.inr (by linarith [hmean_hi r, hcouple_hi ω hm r])⟩
  calc P _ ≤ P (E_mix ∪ ⋃ r : Fin R,
            {ω | (∃ j, ε < meanTailAvg P (miss r) j - empTailAvg (miss r) ω j)
                ∨ ε < empTailAvg (miss r) ω (j_ref r) - meanTailAvg P (miss r) (j_ref r)}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal p_mix + ∑ _r : Fin R,
            ENNReal.ofReal ((((gridSteps + 1 : ℕ) : ℝ) + 1) * ((mres : ℝ) + 1)
              * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) :=
        (measure_union_le _ _).trans (add_le_add hEmix ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun r _ => measure_oneSided_empTail_gt_le hN mres (miss r) (hI r)
            (h01 r) (hind r) (fun _ => rfl) (j_ref r) hε)))
    _ = ENNReal.ofReal (p_mix + epochErmHoeffdingBound R N mres ε) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_mul (Nat.cast_nonneg R),
          ← ENNReal.ofReal_add hpmix (by positivity)]; rfl

/-! ### Uniform-grid discretization witnesses and expected ERM excess-risk bounds -/

/-- Exact uniform-grid centre and index witness for `gridDiscErr`. -/
theorem exists_uniformGrid_centre_le {R M : ℕ} (hR : 0 < R) (hM : 0 < M) (c : Weights)
    (L_tgt : ℝ) {maxLat : ℝ} (hmax : 0 ≤ maxLat) {D : Fin R → ℝ → ℝ}
    (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) (L : Fin R → ℝ)
    (hL : ∀ r, 0 ≤ L r ∧ L r ≤ maxLat) :
    ∃ (m : Fin (M + 1)) (j : Fin R → Fin (M + 1)),
      (R : ℝ)⁻¹ * ∑ r, gridCost c L_tgt (uniformGrid maxLat M) D r m (j r)
        ≤ coupledObj R c L_tgt D L + gridDiscErr c L_tgt maxLat (maxLat / (M : ℝ)) := by
  have hR' : (R : ℝ) ≠ 0 := by positivity
  set Δ := maxLat / (M : ℝ); have hΔ : 0 ≤ Δ := by positivity
  have hG0 := uniformGrid_zero maxLat M; have hG1 := uniformGrid_last (maxLat := maxLat) hM
  have hstep : ∀ i : Fin M, uniformGrid maxLat M i.succ - uniformGrid maxLat M i.castSucc ≤ Δ :=
    fun i => (uniformGrid_step hM i).le
  set u : Fin R → ℝ := fun r => min (L r + Δ) maxLat
  obtain ⟨hlo, hhi⟩ := meanFin_mem_Icc hR (L := u) (a := uniformGrid maxLat M 0)
    (b := uniformGrid maxLat M (Fin.last M)) fun r => by
    rw [hG0, hG1]; exact ⟨le_min (by linarith [(hL r).1]) hmax, min_le_right _ _⟩
  obtain ⟨m, hm⟩ := exists_near hΔ hstep hlo hhi
  choose j hj using fun r =>
    exists_grid_level_le (G := uniformGrid maxLat M) (Dr := D r) (x := L r)
      (uniformGrid_mono hmax M) hΔ hstep c L_tgt
      (by simpa only [hG0, hG1] using hD r) (uniformGrid maxLat M m)
      (by rw [hG0]; exact (hL r).1) (by rw [hG1]; exact (hL r).2)
  refine ⟨m, j, ?_⟩
  set E1 := (c.latency : ℝ) * Δ + 2 * (c.tracking : ℝ) * max (maxLat - L_tgt) 0 * Δ
  have h2 : ∑ r, gridCost c L_tgt (uniformGrid maxLat M) D r m (j r)
      ≤ ∑ r, ((c.sync : ℝ) * ((u r - uniformGrid maxLat M m) ^ 2 + Δ ^ 2 / 4)
        + (levelPenalty c L_tgt (L r) + D r (L r)) + E1) :=
    Finset.sum_le_sum fun r _ => by simpa only [gridCost, hG1, u, E1] using hj r
  have hvar : varFin u ≤ varFin L := varFin_comp_le L (fun y => min (y + Δ) maxLat) fun a b => by
    simpa using abs_min_sub_min_le_max (a + Δ) maxLat (b + Δ) maxLat
  have h3 : (R : ℝ)⁻¹ * ∑ r, (u r - uniformGrid maxLat M m) ^ 2 ≤ varFin L + Δ ^ 2 / 4 := by
    rw [meanSq_eq_varFin_add hR]; linarith
  have hsum : (R : ℝ)⁻¹ * ∑ r, ((c.sync : ℝ) * ((u r - uniformGrid maxLat M m) ^ 2 + Δ ^ 2 / 4)
        + (levelPenalty c L_tgt (L r) + D r (L r)) + E1)
      = (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (u r - uniformGrid maxLat M m) ^ 2)
        + (c.sync : ℝ) * (Δ ^ 2 / 4)
        + (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (L r) + D r (L r)) + E1 := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hR']
  have h4 := mul_le_mul_of_nonneg_left h3 c.sync.coe_nonneg
  have h5 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (Nat.cast_nonneg R))
  unfold coupledObj gridDiscErr
  have h6 : (c.sync : ℝ) * (varFin L + Δ ^ 2 / 4) + (c.sync : ℝ) * (Δ ^ 2 / 4)
      = (c.sync : ℝ) * varFin L + (c.sync : ℝ) * Δ ^ 2 / 2 := by ring
  linarith

/-- On a uniform grid of step `Δ = maxLat / M`, `coupledGridOpt` is within `c.sync * Δ² / 4` of
every grid-valued vector `fun r => uniformGrid maxLat M (j r)`. -/
theorem coupledObj_coupledGridOpt_le_grid_add {R M : ℕ} (hR : 0 < R) (hM : 0 < M) (c : Weights)
    (L_tgt : ℝ) {maxLat : ℝ} (hmax : 0 ≤ maxLat) (D : Fin R → ℝ → ℝ)
    (j : Fin R → Fin (M + 1)) :
    coupledObj R c L_tgt D (coupledGridOpt c L_tgt (uniformGrid maxLat M) D)
      ≤ coupledObj R c L_tgt D (fun r => uniformGrid maxLat M (j r))
        + (c.sync : ℝ) * ((maxLat / (M : ℝ)) ^ 2 / 4) := by
  set G := uniformGrid maxLat M
  obtain ⟨hlo, hhi⟩ := meanFin_mem_Icc hR (L := fun r => G (j r)) fun r =>
    ⟨uniformGrid_mono hmax M (Fin.zero_le _), uniformGrid_mono hmax M (Fin.le_last _)⟩
  obtain ⟨m, hm⟩ := exists_near (by positivity) (fun i => (uniformGrid_step hM i).le) hlo hhi
  have hopt := coupledObj_coupledGridOpt_le_centre c L_tgt G D m j
  have hgrid : (R : ℝ)⁻¹ * ∑ r, gridCost c L_tgt G D r m (j r)
      = coupledObj R c L_tgt D (fun r => G (j r))
        + (c.sync : ℝ) * (meanFin (fun r => G (j r)) - G m) ^ 2 := by
    unfold coupledObj gridCost
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add, ← Finset.mul_sum,
      ← mul_assoc, mul_comm ((R : ℝ)⁻¹) (c.sync : ℝ), mul_assoc,
      meanSq_eq_varFin_add hR (fun r => G (j r)) (G m)]
    simp only [Finset.sum_add_distrib, mul_add]; ring
  linarith [mul_le_mul_of_nonneg_left hm c.sync.coe_nonneg]

/-- Exact piecewise-grid centre and index witness for `gridDiscErr`. -/
theorem exists_piecewiseGrid_centre_le {R : ℕ} (hR : 0 < R) (c : Weights)
    (L_tgt : ℝ) {maxLat : ℝ} (hmax : (8 : ℝ) / 5 ≤ maxLat) {D : Fin R → ℝ → ℝ}
    (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) (L : Fin R → ℝ)
    (hL : ∀ r, 0 ≤ L r ∧ L r ≤ maxLat) :
    ∃ (m : Fin (gridSteps + 1)) (j : Fin R → Fin (gridSteps + 1)),
      (R : ℝ)⁻¹ * ∑ r, gridCost c L_tgt (piecewiseGrid maxLat) D r m (j r)
        ≤ coupledObj R c L_tgt D L
          + gridDiscErr c L_tgt maxLat (max (1 / 40) ((maxLat - 6 / 5) / 40)) := by
  have hR' : (R : ℝ) ≠ 0 := by positivity
  have hmax0 : 0 ≤ maxLat := by linarith
  set Δ : ℝ := max (1 / 40) ((maxLat - 6 / 5) / 40)
  have hΔ : 0 ≤ Δ := le_trans (by norm_num) (le_max_left _ _)
  have hG0 := piecewiseGrid_zero maxLat
  have hG1 := piecewiseGrid_last maxLat
  have hstep : ∀ i : Fin gridSteps,
      piecewiseGrid maxLat i.succ - piecewiseGrid maxLat i.castSucc ≤ Δ :=
    piecewiseGrid_succ_sub_le_global hmax
  set u : Fin R → ℝ := fun r => min (L r + Δ) maxLat
  obtain ⟨hlo, hhi⟩ := meanFin_mem_Icc hR (L := u) (a := piecewiseGrid maxLat 0)
    (b := piecewiseGrid maxLat (Fin.last piecewiseGridSteps)) fun r => by
    rw [hG0, hG1]; exact ⟨le_min (by linarith [(hL r).1]) hmax0, min_le_right _ _⟩
  obtain ⟨m, hm⟩ := exists_near hΔ hstep hlo hhi
  choose j hj using fun r =>
    exists_grid_level_le (G := piecewiseGrid maxLat) (Dr := D r) (x := L r)
      (piecewiseGrid_mono hmax0) hΔ hstep c L_tgt
      (by simpa only [hG0, hG1] using hD r) (piecewiseGrid maxLat m)
      (by rw [hG0]; exact (hL r).1) (by rw [hG1]; exact (hL r).2)
  refine ⟨m, j, ?_⟩
  set E1 := (c.latency : ℝ) * Δ + 2 * (c.tracking : ℝ) * max (maxLat - L_tgt) 0 * Δ
  have h2 : ∑ r, gridCost c L_tgt (piecewiseGrid maxLat) D r m (j r)
      ≤ ∑ r, ((c.sync : ℝ) * ((u r - piecewiseGrid maxLat m) ^ 2 + Δ ^ 2 / 4)
        + (levelPenalty c L_tgt (L r) + D r (L r)) + E1) :=
    Finset.sum_le_sum fun r _ => by simpa only [gridCost, hG1, u, E1] using hj r
  have hvar : varFin u ≤ varFin L := varFin_comp_le L (fun y => min (y + Δ) maxLat) fun a b => by
    simpa using abs_min_sub_min_le_max (a + Δ) maxLat (b + Δ) maxLat
  have h3 : (R : ℝ)⁻¹ * ∑ r, (u r - piecewiseGrid maxLat m) ^ 2 ≤ varFin L + Δ ^ 2 / 4 := by
    rw [meanSq_eq_varFin_add hR]; linarith
  have hsum : (R : ℝ)⁻¹ * ∑ r, ((c.sync : ℝ) * ((u r - piecewiseGrid maxLat m) ^ 2 + Δ ^ 2 / 4)
        + (levelPenalty c L_tgt (L r) + D r (L r)) + E1)
      = (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (u r - piecewiseGrid maxLat m) ^ 2)
        + (c.sync : ℝ) * (Δ ^ 2 / 4)
        + (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (L r) + D r (L r)) + E1 := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hR']
  have h4 := mul_le_mul_of_nonneg_left h3 c.sync.coe_nonneg
  have h5 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (Nat.cast_nonneg R))
  unfold coupledObj gridDiscErr
  have h6 : (c.sync : ℝ) * (varFin L + Δ ^ 2 / 4) + (c.sync : ℝ) * (Δ ^ 2 / 4)
      = (c.sync : ℝ) * varFin L + (c.sync : ℝ) * Δ ^ 2 / 2 := by ring
  linarith

/-- **Core centre-indexed Epoch-ERM excess-risk theorem for `Algorithm.chooseEpochLevels`**
(`expected_chooseEpochLevels_trueObj_le_of_centre`). -/
theorem expected_chooseEpochLevels_trueObj_le_of_centre {H : Type} {R N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hR : 0 < R) (hN : 0 < N) (mres : ℕ)
    (m : Told H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (stats : Ω → Fin R → SpeakerStats) (hlen : ∀ ω r, (stats ω r).counts.length = gridSteps + 1)
    (miss : Fin R → Fin N → Fin (gridSteps + 1) → Ω → ℝ)
    (hI : ∀ r k j, AEMeasurable (miss r k j) P)
    (h01 : ∀ r k j ω, miss r k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ r (j : Fin (gridSteps + 1)) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => miss r k j) P)
    (p_true : Fin R → ℝ → ℝ)
    (hp_nn : ∀ r x, x ∈ Set.Icc 0 (paramsOfTold m lookahead c u adaptTime).maxLat → 0 ≤ p_true r x)
    (m_ref : Fin (gridSteps + 1)) (j_ref : Fin R → Fin (gridSteps + 1))
    (E_mix : Set Ω) {p_mix ε β M_cap : ℝ}
    (hpmix : 0 ≤ p_mix) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hM : 0 ≤ M_cap)
    (hEmix : P E_mix ≤ ENNReal.ofReal p_mix)
    (hmean_lo : ∀ r j,
      p_true r (piecewiseGrid (paramsOfTold m lookahead c u adaptTime).maxLat j)
        ≤ meanTailAvg P (miss r) j + β)
    (hmean_hi : ∀ r,
      meanTailAvg P (miss r) (j_ref r)
        ≤ p_true r (piecewiseGrid (paramsOfTold m lookahead c u adaptTime).maxLat (j_ref r))
          + β)
    (hcouple_lo : ∀ ω, ω ∉ E_mix → ∀ r j, empTailAvg (miss r) ω j ≤ (stats ω r).empMissRate j)
    (hcouple_hi : ∀ ω, ω ∉ E_mix → ∀ r,
      (stats ω r).empMissRate (j_ref r) ≤ empTailAvg (miss r) ω (j_ref r))
    (hcap : ∀ ω, coupledObj R c m.targetLatency
          (fun r x => epochDelayWeight (paramsOfTold m lookahead c u adaptTime) * p_true r x)
          (chooseEpochLevels (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)
            (stats ω)) ≤ M_cap)
    (hghat_int : Integrable (fun ω =>
      coupledObj R c m.targetLatency
        (fun r x => epochDelayWeight (paramsOfTold m lookahead c u adaptTime) * p_true r x)
        (chooseEpochLevels (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)
          (stats ω))) P) :
    let p := paramsOfTold m lookahead c u adaptTime
    let D_true : Fin R → ℝ → ℝ := fun r x => epochDelayWeight p * p_true r x
    ∫ ω, coupledObj R c m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p (stats ω)) ∂P
      ≤ (R : ℝ)⁻¹ * ∑ r, gridCost c m.targetLatency (piecewiseGrid p.maxLat) D_true r
            m_ref (j_ref r)
        + 2 * (epochDelayWeight p * (ε + β))
        + M_cap * (p_mix + epochErmHoeffdingBound R N mres ε) := by
  intro p D_true
  have hmax_pos := paramsOfTold_maxLat_pos m lookahead c u adaptTime
  have hw := epochDelayWeight_paramsOfTold_nonneg m lookahead c u adaptTime
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set G := piecewiseGrid p.maxLat
  set D_emp : Ω → Fin R → ℝ → ℝ := fun ω =>
    liftGridCurve p.maxLat fun r j => epochDelayCost p (stats ω r) j
  have hD_emp : ∀ ω r j, D_emp ω r (G j) = epochDelayCost p (stats ω r) j := fun ω r j =>
    liftGridCurve_piecewiseGrid hmax_pos _ r j
  have hchoose : ∀ ω, chooseEpochLevels (ToldConfig.ofTold m) p (stats ω)
      = coupledGridOpt c m.targetLatency G (D_emp ω) := fun ω =>
    chooseEpochLevels_eq_coupledGridOpt m lookahead c u adaptTime (stats ω) (hlen ω) (D_emp ω)
      (hD_emp ω)
  set E_bad : Set Ω := {ω | (∃ r j, ε + β < p_true r (G j) - (stats ω r).empMissRate j)
      ∨ (∃ r, ε + β < (stats ω r).empMissRate (j_ref r) - p_true r (G (j_ref r)))}
  have hbad : P E_bad ≤ ENNReal.ofReal (p_mix + epochErmHoeffdingBound R N mres ε) :=
    measure_oneSided_empMissRate_gt_le hN mres p.maxLat miss hI h01 hind stats p_true j_ref
      E_mix hpmix hε hEmix hmean_lo hmean_hi hcouple_lo hcouple_hi
  have href_nn : 0 ≤ (R : ℝ)⁻¹ * ∑ r, gridCost c m.targetLatency G D_true r m_ref (j_ref r) :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ => by
      have hmem := piecewiseGrid_mem_Icc hmax_pos.le (j_ref r)
      unfold gridCost levelPenalty
      exact add_nonneg (add_nonneg (mul_nonneg c.sync.coe_nonneg (sq_nonneg _))
        (add_nonneg (mul_nonneg c.latency.coe_nonneg hmem.1)
          (mul_nonneg c.tracking.coe_nonneg (sq_nonneg _))))
        (mul_nonneg hw (hp_nn r _ hmem)))
  have hgood : ∀ ω, ω ∉ E_bad →
      coupledObj R c m.targetLatency D_true (chooseEpochLevels (ToldConfig.ofTold m) p (stats ω))
        ≤ (R : ℝ)⁻¹ * ∑ r, gridCost c m.targetLatency G D_true r m_ref (j_ref r)
          + 0 + 2 * (epochDelayWeight p * (ε + β)) := fun ω hnot => by
    simp only [E_bad, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
    rw [hchoose ω]
    have hstep1 :
        coupledObj R c m.targetLatency D_true (coupledGridOpt c m.targetLatency G (D_emp ω))
          - coupledObj R c m.targetLatency (D_emp ω) (coupledGridOpt c m.targetLatency G (D_emp ω))
          ≤ epochDelayWeight p * (ε + β) :=
      coupledObj_sub_le_of_curve_sub_le c m.targetLatency _
        (mul_nonneg hw (add_nonneg hε hβ)) fun r => by
          set jg : Fin (gridSteps + 1) := coupledGridIdx c m.targetLatency G (D_emp ω) r
          change D_true r (G jg) - D_emp ω r (G jg) ≤ _
          rw [hD_emp ω r jg, epochDelayCost_eq]; dsimp only [D_true]
          linarith [mul_le_mul_of_nonneg_left (hnot.1 r jg) hw]
    have hstep2 := coupledObj_coupledGridOpt_le_centre c m.targetLatency G (D_emp ω) m_ref j_ref
    have hstep3 : (R : ℝ)⁻¹ * ∑ r, gridCost c m.targetLatency G (D_emp ω) r m_ref (j_ref r)
        - (R : ℝ)⁻¹ * ∑ r, gridCost c m.targetLatency G D_true r m_ref (j_ref r)
        ≤ epochDelayWeight p * (ε + β) := by
      have hdiff : (R : ℝ)⁻¹ * ∑ r, gridCost c m.targetLatency G (D_emp ω) r m_ref (j_ref r)
            - (R : ℝ)⁻¹ * ∑ r, gridCost c m.targetLatency G D_true r m_ref (j_ref r)
          = (R : ℝ)⁻¹ * ∑ r, (D_emp ω r (G (j_ref r)) - D_true r (G (j_ref r))) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun r _ => by unfold gridCost; ring)
      rw [hdiff]
      calc _ ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, (epochDelayWeight p * (ε + β)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => by
              rw [hD_emp ω r (j_ref r), epochDelayCost_eq]; dsimp only [D_true]
              linarith [mul_le_mul_of_nonneg_left (hnot.2 r) hw]) (by positivity)
        _ = epochDelayWeight p * (ε + β) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hRpos.ne']
    linarith
  have herm := integral_erm_trueObj_le_of_event
    (J_true := fun (ω : Ω) (b : Bool) =>
      if b then coupledObj R c m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p (stats ω))
      else (R : ℝ)⁻¹ * ∑ r, gridCost c m.targetLatency G D_true r m_ref (j_ref r))
    (g_hat := fun _ => true) (i_ref := fun _ => false) (E_bad := E_bad)
    le_rfl (mul_nonneg hw (add_nonneg hε hβ)) hM
    (add_nonneg hpmix (epochErmHoeffdingBound_nonneg R N mres ε))
    hghat_int (integrable_const _) (fun _ => href_nn) hcap hgood hbad
  simpa only [↓reduceIte, Bool.false_eq_true, integral_const, probReal_univ, one_smul,
    add_zero] using herm

/-- **Expected ERM excess risk of `Algorithm.chooseEpochLevels` at a constant reference level**
(`expected_chooseEpochLevels_trueObj_const_le`): uses `exists_piecewiseGrid_coupledObj_le_slope`
with local step bound `piecewiseStepBound p.maxLat L₀` and **zero** `c.sync * Δ²` penalty. -/
theorem expected_chooseEpochLevels_trueObj_const_le {H : Type} {R N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hR : 0 < R) (hN : 0 < N) (mres : ℕ)
    (m : Told H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (stats : Ω → Fin R → SpeakerStats) (hlen : ∀ ω r, (stats ω r).counts.length = gridSteps + 1)
    (miss : Fin R → Fin N → Fin (gridSteps + 1) → Ω → ℝ)
    (hI : ∀ r k j, AEMeasurable (miss r k j) P)
    (h01 : ∀ r k j ω, miss r k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ r (j : Fin (gridSteps + 1)) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => miss r k j) P)
    (p_true : Fin R → ℝ → ℝ)
    (hp_nn : ∀ r x, x ∈ Set.Icc 0 (paramsOfTold m lookahead c u adaptTime).maxLat → 0 ≤ p_true r x)
    (hp_anti : ∀ r,
      AntitoneOn (p_true r) (Set.Icc 0 (paramsOfTold m lookahead c u adaptTime).maxLat))
    (L₀ : ℝ) (hL0 : 0 ≤ L₀) (hL1 : L₀ ≤ (paramsOfTold m lookahead c u adaptTime).maxLat)
    (E_mix : Set Ω) {p_mix ε β M_cap : ℝ}
    (hpmix : 0 ≤ p_mix) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hM : 0 ≤ M_cap)
    (hEmix : P E_mix ≤ ENNReal.ofReal p_mix)
    (hmean_lo : ∀ r j,
      p_true r (piecewiseGrid (paramsOfTold m lookahead c u adaptTime).maxLat j)
        ≤ meanTailAvg P (miss r) j + β)
    (hmean_hi : ∀ r j,
      meanTailAvg P (miss r) j
        ≤ p_true r (piecewiseGrid (paramsOfTold m lookahead c u adaptTime).maxLat j) + β)
    (hcouple_lo : ∀ ω, ω ∉ E_mix → ∀ r j, empTailAvg (miss r) ω j ≤ (stats ω r).empMissRate j)
    (hcouple_hi : ∀ ω, ω ∉ E_mix → ∀ r j, (stats ω r).empMissRate j ≤ empTailAvg (miss r) ω j)
    (hcap : ∀ ω, coupledObj R c m.targetLatency
          (fun r x => epochDelayWeight (paramsOfTold m lookahead c u adaptTime) * p_true r x)
          (chooseEpochLevels (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)
            (stats ω)) ≤ M_cap)
    (hghat_int : Integrable (fun ω =>
      coupledObj R c m.targetLatency
        (fun r x => epochDelayWeight (paramsOfTold m lookahead c u adaptTime) * p_true r x)
        (chooseEpochLevels (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)
          (stats ω))) P) :
    let p := paramsOfTold m lookahead c u adaptTime
    let D_true : Fin R → ℝ → ℝ := fun r x => epochDelayWeight p * p_true r x
    ∫ ω, coupledObj R c m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p (stats ω)) ∂P
      ≤ coupledObj R c m.targetLatency D_true (fun _ => L₀)
        + levelSlopeBound c m.targetLatency p.maxLat * piecewiseStepBound p.maxLat L₀
        + 2 * (epochDelayWeight p * (ε + β))
        + M_cap * (p_mix + epochErmHoeffdingBound R N mres ε) := by
  intro p D_true
  have hmax_pos := paramsOfTold_maxLat_pos m lookahead c u adaptTime
  have hw := epochDelayWeight_paramsOfTold_nonneg m lookahead c u adaptTime
  obtain ⟨j_ref, -, hj_ref⟩ := exists_piecewiseGrid_coupledObj_le_slope c m.targetLatency
    hmax_pos.le hL0 hL1
    (fun r _ ha _ hb hab => mul_le_mul_of_nonneg_left (hp_anti r ha hb hab) hw)
  have hcore := expected_chooseEpochLevels_trueObj_le_of_centre P hR hN mres m lookahead c u
    adaptTime stats hlen miss hI h01 hind p_true hp_nn j_ref (fun _ => j_ref) E_mix hpmix hε hβ hM
    hEmix hmean_lo (fun r => hmean_hi r j_ref) hcouple_lo (fun ω h r => hcouple_hi ω h r j_ref)
    hcap hghat_int
  have hgrid : (R : ℝ)⁻¹ * ∑ r, gridCost c m.targetLatency (piecewiseGrid p.maxLat)
        D_true r j_ref j_ref
      = coupledObj R c m.targetLatency D_true (fun _ => piecewiseGrid p.maxLat j_ref) := by
    unfold coupledObj gridCost
    rw [varFin_eq_zero_of_const (fun _ _ => rfl), mul_zero, zero_add]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- **Expected ERM excess risk of `Algorithm.chooseEpochLevels` for general speaker-dependent
`L_star`** (`expected_chooseEpochLevels_trueObj_le`). -/
theorem expected_chooseEpochLevels_trueObj_le {H : Type} {R N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hR : 0 < R) (hN : 0 < N) (mres : ℕ)
    (m : Told H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (stats : Ω → Fin R → SpeakerStats) (hlen : ∀ ω r, (stats ω r).counts.length = gridSteps + 1)
    (miss : Fin R → Fin N → Fin (gridSteps + 1) → Ω → ℝ)
    (hI : ∀ r k j, AEMeasurable (miss r k j) P)
    (h01 : ∀ r k j ω, miss r k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ r (j : Fin (gridSteps + 1)) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => miss r k j) P)
    (p_true : Fin R → ℝ → ℝ)
    (hp_nn : ∀ r x, x ∈ Set.Icc 0 (paramsOfTold m lookahead c u adaptTime).maxLat → 0 ≤ p_true r x)
    (hp_anti : ∀ r,
      AntitoneOn (p_true r) (Set.Icc 0 (paramsOfTold m lookahead c u adaptTime).maxLat))
    (L_star : Fin R → ℝ)
    (hL_star : ∀ r, 0 ≤ L_star r ∧ L_star r ≤ (paramsOfTold m lookahead c u adaptTime).maxLat)
    (E_mix : Set Ω) {p_mix ε β M_cap : ℝ}
    (hpmix : 0 ≤ p_mix) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hM : 0 ≤ M_cap)
    (hEmix : P E_mix ≤ ENNReal.ofReal p_mix)
    (hmean_lo : ∀ r j,
      p_true r (piecewiseGrid (paramsOfTold m lookahead c u adaptTime).maxLat j)
        ≤ meanTailAvg P (miss r) j + β)
    (hmean_hi : ∀ r j,
      meanTailAvg P (miss r) j
        ≤ p_true r (piecewiseGrid (paramsOfTold m lookahead c u adaptTime).maxLat j) + β)
    (hcouple_lo : ∀ ω, ω ∉ E_mix → ∀ r j, empTailAvg (miss r) ω j ≤ (stats ω r).empMissRate j)
    (hcouple_hi : ∀ ω, ω ∉ E_mix → ∀ r j, (stats ω r).empMissRate j ≤ empTailAvg (miss r) ω j)
    (hcap : ∀ ω, coupledObj R c m.targetLatency
          (fun r x => epochDelayWeight (paramsOfTold m lookahead c u adaptTime) * p_true r x)
          (chooseEpochLevels (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)
            (stats ω)) ≤ M_cap)
    (hghat_int : Integrable (fun ω =>
      coupledObj R c m.targetLatency
        (fun r x => epochDelayWeight (paramsOfTold m lookahead c u adaptTime) * p_true r x)
        (chooseEpochLevels (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)
          (stats ω))) P) :
    let p := paramsOfTold m lookahead c u adaptTime
    let D_true : Fin R → ℝ → ℝ := fun r x => epochDelayWeight p * p_true r x
    ∫ ω, coupledObj R c m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p (stats ω)) ∂P
      ≤ coupledObj R c m.targetLatency D_true L_star
        + gridDiscErr c m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40))
        + 2 * (epochDelayWeight p * (ε + β))
        + M_cap * (p_mix + epochErmHoeffdingBound R N mres ε) := by
  intro p D_true
  have hmax8 : (8 : ℝ) / 5 ≤ p.maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hw := epochDelayWeight_paramsOfTold_nonneg m lookahead c u adaptTime
  obtain ⟨m_ref, j_ref, hdisc⟩ := exists_piecewiseGrid_centre_le hR c m.targetLatency hmax8
    (fun r _ ha _ hb hab => mul_le_mul_of_nonneg_left (hp_anti r ha hb hab) hw) L_star hL_star
  have hcore := expected_chooseEpochLevels_trueObj_le_of_centre P hR hN mres m lookahead c u
    adaptTime stats hlen miss hI h01 hind p_true hp_nn m_ref j_ref E_mix hpmix hε hβ hM hEmix
    hmean_lo (fun r => hmean_hi r (j_ref r)) hcouple_lo (fun ω h r => hcouple_hi ω h r (j_ref r))
    hcap hghat_int
  linarith

/-- Direct deterministic discretization bound for `Algorithm.chooseEpochLevels` on
`piecewiseGrid`. -/
theorem coupledObj_chooseEpochLevels_le_piecewiseGrid {H : Type} {R : ℕ}
    (m : Told H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (stats : Fin R → SpeakerStats) (hlen : ∀ r, (stats r).counts.length = gridSteps + 1)
    (D : Fin R → ℝ → ℝ)
    (hD_eq : ∀ r j, D r (piecewiseGrid (paramsOfTold m lookahead c u adaptTime).maxLat j)
      = epochDelayCost (paramsOfTold m lookahead c u adaptTime) (stats r) j)
    (hD_anti : ∀ r,
      AntitoneOn (D r) (Set.Icc 0 (paramsOfTold m lookahead c u adaptTime).maxLat))
    (L_star : Fin R → ℝ)
    (hL_star : ∀ r, 0 ≤ L_star r ∧ L_star r ≤ (paramsOfTold m lookahead c u adaptTime).maxLat) :
    let p := paramsOfTold m lookahead c u adaptTime
    coupledObj R c m.targetLatency D (chooseEpochLevels (ToldConfig.ofTold m) p stats)
      ≤ coupledObj R c m.targetLatency D L_star
        + gridDiscErr c m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40)) := by
  intro p
  have hmax8 : (8 : ℝ) / 5 ≤ p.maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  rw [chooseEpochLevels_eq_coupledGridOpt m lookahead c u adaptTime stats hlen D hD_eq]
  exact coupledObj_coupledGridOpt_piecewiseGrid_le c m.targetLatency hmax8 hD_anti L_star hL_star

/-- Any grid-valued level choice with `AEMeasurable` indices yields an integrable `coupledObj`
against ANY real-valued curve `D` (without needing `D` itself to be measurable). -/
theorem integrable_coupledObj_of_grid_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ℕ} (c : Weights) (L_tgt maxLat : ℝ)
    (D : Fin R → ℝ → ℝ) (idx : Ω → Fin R → Fin (gridSteps + 1))
    (hidx : ∀ r, AEMeasurable (fun ω => idx ω r) P) :
    Integrable (fun ω =>
      coupledObj R c L_tgt D (fun r => piecewiseGrid maxLat (idx ω r))) P := by
  set F : (Fin R → Fin (gridSteps + 1)) → ℝ := fun j =>
    coupledObj R c L_tgt D (fun r => piecewiseGrid maxLat (j r))
  have hmeas : AEMeasurable (fun ω => F (idx ω)) P :=
    (measurable_of_finite F).comp_aemeasurable (aemeasurable_pi_iff.2 hidx)
  exact (integrable_const (∑ j : Fin R → Fin (gridSteps + 1), |F j|)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (f := fun j => |F j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ (idx ω)))

end EpochStatsAndErm

/-! ## Section 3: Master Epoch-ERM cost assembly -/

section MasterAssembly

variable {H : Type} {R : ℕ} {Msg : Type} {Ω : Type} [MeasurableSpace Ω]

/-- Single-epoch ERM risk bound around comparator `L_star`. -/
def epochErmRiskBound (R : ℕ) (c : Weights) (L_tgt : ℝ) (D_true : Fin R → ℝ → ℝ)
    (L_star : Fin R → ℝ) (discErr wTail ε β M_cap p_mix : ℝ) (N mres : ℕ) : ℝ :=
  coupledObj R c L_tgt D_true L_star + discErr + 2 * (wTail * (ε + β))
    + M_cap * (p_mix + epochErmHoeffdingBound R N mres ε)

/-- **Single-epoch shifted ERM + output cost bound (ZERO `L_ep ⊥ δ` needed)**
(`expected_shifted_epoch_cost_le_of_erm`). -/
theorem expected_shifted_epoch_cost_le_of_erm (P : Measure Ω) [IsProbabilityMeasure P]
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (D_true : Fin R → ℝ → ℝ)
    (L δ : Ω → Fin R → ℝ) (o : Ω → ℝ) {U_erm S_sync_δ S_track_δ S_L T_L r_out : ℝ}
    (hL_nn : ∀ ω r, 0 ≤ L ω r) (hL_meas : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj0 : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hD_int : Integrable (fun ω => (R : ℝ)⁻¹ * ∑ r, D_true r (L ω r)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0)
    (hS_sync : ∫ ω, syncCost c (δ ω) ∂P ≤ S_sync_δ)
    (hS_track : ∫ ω, trackShiftCost c (δ ω) ∂P ≤ S_track_δ)
    (hSL : ∫ ω, syncCost c (L ω) ∂P ≤ S_L)
    (hTL : ∫ ω, trackCost c L_tgt (L ω) ∂P ≤ T_L)
    (herm : ∫ ω, coupledObj R c L_tgt D_true (L ω) ∂P ≤ U_erm)
    (hout : ∫ ω, o ω ∂P ≤ ∫ ω, ((R : ℝ)⁻¹ * ∑ r, D_true r (L ω r)) ∂P + r_out) :
    ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r) ∂P + ∫ ω, o ω ∂P
      ≤ U_erm + (S_sync_δ + S_track_δ)
        + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ) + r_out := by
  have hδ_meas : ∀ r, AEMeasurable (fun ω => δ ω r) P := fun r =>
    (hδ_int r).aestronglyMeasurable.aemeasurable
  have hcs := expected_coupledObj_add_shift_le_cauchySchwarz P hR c L_tgt L δ
    hL_nn hL_meas hobj0 hδ_int hshift hmean
  have hshift_eq : ∫ ω, shiftCost c (δ ω) ∂P
      = ∫ ω, syncCost c (δ ω) ∂P + ∫ ω, trackShiftCost c (δ ω) ∂P :=
    integral_add (integrable_syncCost_of_shiftCost c hδ_meas hshift)
      (integrable_trackShiftCost_of_shiftCost c hδ_meas hshift)
  have hobj_eq : ∫ ω, coupledObj R c L_tgt D_true (L ω) ∂P
      = ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P
        + ∫ ω, ((R : ℝ)⁻¹ * ∑ r, D_true r (L ω r)) ∂P := by
    have hfn : (fun ω => coupledObj R c L_tgt D_true (L ω))
        = fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)
            + (R : ℝ)⁻¹ * ∑ r, D_true r (L ω r) :=
      funext fun ω => coupledObj_eq_zero_add_delay R c L_tgt D_true (L ω)
    rw [hfn, integral_add hobj0 hD_int]
  have hsq1 : Real.sqrt ((∫ ω, syncCost c (L ω) ∂P) * (∫ ω, syncCost c (δ ω) ∂P))
      ≤ Real.sqrt (S_L * S_sync_δ) :=
    Real.sqrt_le_sqrt (mul_le_mul hSL hS_sync
      (integral_nonneg fun ω => syncCost_nonneg c (δ ω))
      (le_trans (integral_nonneg fun ω => syncCost_nonneg c (L ω)) hSL))
  have hsq2 : Real.sqrt ((∫ ω, trackCost c L_tgt (L ω) ∂P) * (∫ ω, trackShiftCost c (δ ω) ∂P))
      ≤ Real.sqrt (T_L * S_track_δ) :=
    Real.sqrt_le_sqrt (mul_le_mul hTL hS_track
      (integral_nonneg fun ω => trackShiftCost_nonneg c (δ ω))
      (le_trans (integral_nonneg fun ω => trackCost_nonneg c L_tgt (L ω)) hTL))
  linarith

private theorem zero_shiftCost_eq (c : Weights) :
    shiftCost c (fun _ : Fin R => (0 : ℝ)) = 0 := by simp [shiftCost, varFin, meanFin]

private theorem prefix_sum_le_of_tail_bound {f : ℕ → ℝ} {e₀ : ℕ} {B_ss B_init : ℝ}
    (hinit : ∀ e < e₀, f e ≤ B_init) (htail : ∀ e ≥ e₀, f e ≤ B_ss) (M : ℕ) :
    ∑ e ∈ Finset.range (M + 1), f e
      ≤ B_ss * ((M + 1 : ℕ) : ℝ) + (e₀ : ℝ) * max (B_init - B_ss) 0 := by
  have hcard : ((Finset.range (M + 1)).filter (· < e₀)).card ≤ e₀ :=
    (Finset.card_le_card fun e he => Finset.mem_range.2 (Finset.mem_filter.1 he).2).trans_eq
      (Finset.card_range e₀)
  calc ∑ e ∈ Finset.range (M + 1), f e
      ≤ ∑ e ∈ Finset.range (M + 1), (B_ss + if e < e₀ then max (B_init - B_ss) 0 else 0) :=
        Finset.sum_le_sum fun e _ => by
          by_cases he : e < e₀
          · simp only [he, ↓reduceIte]; linarith [hinit e he, le_max_left (B_init - B_ss) 0]
          · simp only [he, ↓reduceIte, add_zero]; exact htail e (not_lt.1 he)
    _ = B_ss * ((M + 1 : ℕ) : ℝ)
          + (((Finset.range (M + 1)).filter (· < e₀)).card : ℝ) * max (B_init - B_ss) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]; ring
    _ ≤ B_ss * ((M + 1 : ℕ) : ℝ) + (e₀ : ℝ) * max (B_init - B_ss) 0 := by gcongr

private theorem cesaro_eventually_le_of_tail_bound {f : ℕ → ℝ} {e₀ : ℕ} {B_ss B_init ε : ℝ}
    (hε : 0 < ε) (hinit : ∀ e < e₀, f e ≤ B_init) (htail : ∀ e ≥ e₀, f e ≤ B_ss) :
    ∀ᶠ M : ℕ in atTop,
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1), f e ≤ B_ss + ε := by
  have hlim : Tendsto (fun M : ℕ => ((e₀ : ℝ) * max (B_init - B_ss) 0) * (1 / ((M : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      ((e₀ : ℝ) * max (B_init - B_ss) 0)
  filter_upwards [hlim.eventually (ge_mem_nhds hε)] with M hM
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  calc ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1), f e
      ≤ ((M + 1 : ℕ) : ℝ)⁻¹ * (B_ss * ((M + 1 : ℕ) : ℝ) + (e₀ : ℝ) * max (B_init - B_ss) 0) :=
        mul_le_mul_of_nonneg_left (prefix_sum_le_of_tail_bound hinit htail M) (by positivity)
    _ = B_ss + ((e₀ : ℝ) * max (B_init - B_ss) 0) * (1 / ((M : ℝ) + 1)) := by
        push_cast; field_simp [hMpos.ne']
    _ ≤ B_ss + ε := by linarith

/-- **Master Epoch-ERM long-run expected cost theorem (`expectedCost_le_of_epoch_erm_package`):**
combines Section 1 (Cauchy-Schwarz sync-shift, **zero `L_ep ⊥ δ` independence**), Section 2
(per-epoch ERM risk `U_erm` for `e ≥ e₀`; warmup epochs `e < e₀` vanish in the long-run limit),
and `CostDecompV2.expectedCost_le_of_epoch_avg`. -/
theorem expectedCost_le_of_epoch_erm_package (P : Measure Ω) [IsProbabilityMeasure P]
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) {W : ℝ} (hW : 0 < W)
    (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) (D_true : Fin R → ℝ → ℝ) (e₀ : ℕ)
    {U_erm S_sync_δ S_track_δ S_L T_L r_out B_init e_rate a_ep : ℝ}
    (he : 0 ≤ e_rate) (ha : 0 ≤ a_ep)
    (hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (tStart ω) ≠ ⊤)
    (hlat : ∀ᵐ ω ∂P, EpochLatencyWithin (world ω) (plays ω) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hL_nn : ∀ ω e r, 0 ≤ L_ep ω e r)
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∀ e : ℕ,
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) W ≤ ENNReal.ofReal (W + a_ep))
    (hpert : ∀ᵐ ω ∂P, ∃ B₁ : ℝ, ∀ M : ℕ,
      alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (e_rate * (((M + 1 : ℕ) : ℝ) * W) + B₁))
    (hout : ∀ᵐ ω ∂P, ∃ B₂ : ℝ, ∀ M : ℕ,
      alignedOutputAccrued (world ω) (plays ω) c (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + B₂))
    (hL_meas : ∀ e r, AEMeasurable (fun ω => L_ep ω e r) P)
    (hobj0 : ∀ e, Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e)) P)
    (hD_int : ∀ e ≥ e₀, Integrable (fun ω => (R : ℝ)⁻¹ * ∑ r, D_true r (L_ep ω e r)) P)
    (ho_int : ∀ e, Integrable (fun ω => o_ep ω e) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0)
    (hS_sync : ∫ ω, syncCost c (δ ω) ∂P ≤ S_sync_δ)
    (hS_track : ∫ ω, trackShiftCost c (δ ω) ∂P ≤ S_track_δ)
    (hSL : ∀ e ≥ e₀, ∫ ω, syncCost c (L_ep ω e) ∂P ≤ S_L)
    (hTL : ∀ e ≥ e₀, ∫ ω, trackCost c L_tgt (L_ep ω e) ∂P ≤ T_L)
    (herm : ∀ e ≥ e₀, ∫ ω, coupledObj R c L_tgt D_true (L_ep ω e) ∂P ≤ U_erm)
    (hout_ep : ∀ e ≥ e₀,
      ∫ ω, o_ep ω e ∂P ≤ ∫ ω, ((R : ℝ)⁻¹ * ∑ r, D_true r (L_ep ω e r)) ∂P + r_out)
    (hinit : ∀ e < e₀,
      ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r) ∂P
        + ∫ ω, o_ep ω e ∂P ≤ B_init)
    (hdom : ∃ D : Ω → ℝ, Integrable D P ∧ ∀ M : ℕ, ∀ᵐ ω ∂P,
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        ((1 + a_ep / W)
          * coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
          + o_ep ω e) ≤ D ω)
    (hconv : ∃ K : Ω → ℝ, ∀ᵐ ω ∂P, Tendsto (fun M : ℕ =>
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        ((1 + a_ep / W)
          * coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
          + o_ep ω e)) atTop (𝓝 (K ω))) :
    let B_ss := U_erm + (S_sync_δ + S_track_δ)
      + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ) + r_out
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W) * B_ss + e_rate) := by
  intro B_ss
  have hbase_int : ∀ e,
      Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)) P :=
    fun e => integrable_coupledObj_add_shift hR c L_tgt (fun ω => L_ep ω e) δ
      (fun ω => hL_nn ω e) (hL_meas e) (hobj0 e) hδ_int hshift
  have htail : ∀ e ≥ e₀,
      ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r) ∂P
        + ∫ ω, o_ep ω e ∂P ≤ B_ss := fun e he0 =>
    expected_shifted_epoch_cost_le_of_erm P hR c L_tgt D_true (fun ω => L_ep ω e) δ
      (fun ω => o_ep ω e) (fun ω => hL_nn ω e) (hL_meas e) (hobj0 e) (hD_int e he0)
      hδ_int hshift hmean hS_sync hS_track (hSL e he0) (hTL e he0) (herm e he0) (hout_ep e he0)
  have hstep : ∀ ε > 0,
      ∫⁻ ω, (world ω).cost (plays ω) c ∂P
        ≤ ENNReal.ofReal ((1 + a_ep / W) * (B_ss + ε) + e_rate) := fun ε hε => by
    simpa only [zero_add] using expectedCost_le_of_epoch_avg P hR c L_tgt hW tStart
      (fun ω e r => L_ep ω e r + δ ω r) (fun _ _ => 0) world plays η o_ep
      (S_asym := 0) (B := B_ss + ε) (e_rate := e_rate) (a_ep := a_ep) he ha
      hfin (by simpa only [add_zero] using hlat) (by simpa only [add_zero] using hlev)
      hη0 ho0 htgt hspan (by simpa only [add_zero] using hpert) hout
      hbase_int ho_int (by simpa only [zero_shiftCost_eq] using integrable_const (0 : ℝ))
      (fun _ _ => by simpa only [mul_zero] using integrable_const (0 : ℝ))
      (fun _ _ => by simp) (by simp [zero_shiftCost_eq])
      (cesaro_eventually_le_of_tail_bound hε hinit htail)
      (by simpa only [add_zero] using hdom) (by simpa only [add_zero] using hconv)
  have hlim : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((1 + a_ep / W) * (B_ss + 1 / ((n : ℝ) + 1)) + e_rate)) atTop
      (𝓝 (ENNReal.ofReal ((1 + a_ep / W) * B_ss + e_rate))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n : ℕ => B_ss + 1 / ((n : ℝ) + 1)) atTop (𝓝 (B_ss + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using (h1.const_mul (1 + a_ep / W)).add tendsto_const_nhds
  exact ge_of_tendsto' hlim fun n => hstep _ (by positivity)

/-- **Master aligned Poisson-restart Epoch-ERM cost theorem
(`alignedRestartExpectedCost_le_of_epoch_erm_package`):**
combines Section 1 (Cauchy-Schwarz sync-shift, **zero `L_ep ⊥ δ` independence**), Section 2
(per-epoch ERM risk `U_erm` for `e ≥ e₀` plus warmup bound `B_init` for `e < e₀`), and
`CostDecompV2.alignedRestartExpectedCost_le_of_epoch_avg` — requiring no ergodic limit. -/
theorem alignedRestartExpectedCost_le_of_epoch_erm_package [DecidableEq H]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {W : ℝ} (hW : 0 < W) (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (σ : Solution H R Msg) (lookahead : ℕ+) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) (D_true : Fin R → ℝ → ℝ) (e₀ : ℕ)
    {lam U_erm S_sync_δ S_track_δ S_L T_L r_out B_init a_ep e_rate e' o' : ℝ}
    (hlam : 0 < lam)
    (hB_ss_nn : 0 ≤ U_erm + (S_sync_δ + S_track_δ)
      + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ) + r_out)
    (ha : 0 ≤ a_ep) (he : 0 ≤ e_rate) (he' : 0 ≤ e') (ho' : 0 ≤ o')
    (hlat : ∀ ω, EpochLatencyWithin (world ω) (σ.plays (world ω) lookahead) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hL_nn : ∀ ω e r, 0 ≤ L_ep ω e r)
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ ω e s, 0 ≤ s → s ≤ W →
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) s ≤ ENNReal.ofReal (s + a_ep))
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    (hpertMeas : ∀ t, AEMeasurable (fun ω => alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) t) P)
    (hpert : ∀ t > 0, ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) t ∂P ≤ ENNReal.ofReal (e_rate * t + e'))
    (hout : ∀ t > 0, ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
      (tStart ω) t ∂P ≤ ENNReal.ofReal
        ((∑ e ∈ Finset.range (⌊t / W⌋₊ + 1), (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o'))
    (hL_meas : ∀ e r, AEMeasurable (fun ω => L_ep ω e r) P)
    (hobj0 : ∀ e, Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e)) P)
    (hD_int : ∀ e ≥ e₀, Integrable (fun ω => (R : ℝ)⁻¹ * ∑ r, D_true r (L_ep ω e r)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0)
    (hS_sync : ∫ ω, syncCost c (δ ω) ∂P ≤ S_sync_δ)
    (hS_track : ∫ ω, trackShiftCost c (δ ω) ∂P ≤ S_track_δ)
    (hSL : ∀ e ≥ e₀, ∫ ω, syncCost c (L_ep ω e) ∂P ≤ S_L)
    (hTL : ∀ e ≥ e₀, ∫ ω, trackCost c L_tgt (L_ep ω e) ∂P ≤ T_L)
    (herm : ∀ e ≥ e₀, ∫ ω, coupledObj R c L_tgt D_true (L_ep ω e) ∂P ≤ U_erm)
    (hout_ep : ∀ e ≥ e₀,
      ∫ ω, o_ep ω e ∂P ≤ ∫ ω, ((R : ℝ)⁻¹ * ∑ r, D_true r (L_ep ω e r)) ∂P + r_out)
    (hinit : ∀ e < e₀,
      ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r) ∂P
        + ∫ ω, o_ep ω e ∂P ≤ B_init) :
    let B_ss := U_erm + (S_sync_δ + S_track_δ)
      + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ) + r_out
    let U_total := (1 + a_ep / W) * B_ss + e_rate
    let B_boot := (W + a_ep) * (B_ss + (e₀ : ℝ) * max (B_init - B_ss) 0) + e' + o'
    alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
      ≤ ENNReal.ofReal (U_total + lam * B_boot) := by
  intro B_ss U_total B_boot
  have hbase_int : ∀ e,
      Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)) P :=
    fun e => integrable_coupledObj_add_shift hR c L_tgt (fun ω => L_ep ω e) δ
      (fun ω => hL_nn ω e) (hL_meas e) (hobj0 e) hδ_int hshift
  have htail : ∀ e ≥ e₀,
      ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r) ∂P
        + ∫ ω, o_ep ω e ∂P ≤ B_ss := fun e he0 =>
    expected_shifted_epoch_cost_le_of_erm P hR c L_tgt D_true (fun ω => L_ep ω e) δ
      (fun ω => o_ep ω e) (fun ω => hL_nn ω e) (hL_meas e) (hobj0 e) (hD_int e he0)
      hδ_int hshift hmean hS_sync hS_track (hSL e he0) (hTL e he0) (herm e he0) (hout_ep e he0)
  simpa only [zero_add, U_total, B_boot] using alignedRestartExpectedCost_le_of_epoch_avg
    P hR c L_tgt hW tStart (fun ω e r => L_ep ω e r + δ ω r) (fun _ _ => 0) world σ lookahead
    η o_ep (S_asym := 0) (B := B_ss) (B_trans := (e₀ : ℝ) * max (B_init - B_ss) 0)
    (a_ep := a_ep) (e_rate := e_rate) (e' := e') (o' := o')
    hlam le_rfl hB_ss_nn (mul_nonneg (Nat.cast_nonneg e₀) (le_max_right _ _)) ha he he' ho'
    (by simpa only [add_zero] using hlat) (by simpa only [add_zero] using hlev)
    hη0 ho0 htgt hspan hmeas
    (by simpa only [add_zero] using hpertMeas) (by simpa only [add_zero] using hpert) hout
    hbase_int (by simpa only [zero_shiftCost_eq] using integrable_const (0 : ℝ))
    (fun _ _ => by simpa only [mul_zero] using integrable_const (0 : ℝ))
    (fun _ _ => by simp) (by simp [zero_shiftCost_eq])
    (prefix_sum_le_of_tail_bound hinit htail)

/-- **Sharp uniform-epoch aligned Poisson-restart Epoch-ERM theorem**
(`alignedRestartExpectedCost_le_of_epoch_erm_uniform`): eliminates the `lam * W` epoch-rounding
transient when every epoch `e ≥ 0` satisfies the ERM bound. -/
theorem alignedRestartExpectedCost_le_of_epoch_erm_uniform [DecidableEq H]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {W : ℝ} (hW : 0 < W) (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (σ : Solution H R Msg) (lookahead : ℕ+) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) (D_true : Fin R → ℝ → ℝ)
    {lam U_erm S_sync_δ S_track_δ S_L T_L r_out a_ep e_rate e' o' : ℝ}
    (hlam : 0 < lam)
    (hB_ss_nn : 0 ≤ U_erm + (S_sync_δ + S_track_δ)
      + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ) + r_out)
    (ha : 0 ≤ a_ep) (he : 0 ≤ e_rate) (he' : 0 ≤ e') (ho' : 0 ≤ o')
    (hlat : ∀ ω, EpochLatencyWithin (world ω) (σ.plays (world ω) lookahead) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hL_nn : ∀ ω e r, 0 ≤ L_ep ω e r)
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ ω e s, 0 ≤ s → s ≤ W →
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) s ≤ ENNReal.ofReal (s + a_ep))
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    (hpertMeas : ∀ t, AEMeasurable (fun ω => alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) t) P)
    (hpert : ∀ t > 0, ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) t ∂P ≤ ENNReal.ofReal (e_rate * t + e'))
    (hout : ∀ t > 0, ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
      (tStart ω) t ∂P ≤ ENNReal.ofReal
        ((∑ e ∈ Finset.range (⌊t / W⌋₊ + 1), (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o'))
    (hL_meas : ∀ e r, AEMeasurable (fun ω => L_ep ω e r) P)
    (hobj0 : ∀ e, Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e)) P)
    (hD_int : ∀ e, Integrable (fun ω => (R : ℝ)⁻¹ * ∑ r, D_true r (L_ep ω e r)) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0)
    (hS_sync : ∫ ω, syncCost c (δ ω) ∂P ≤ S_sync_δ)
    (hS_track : ∫ ω, trackShiftCost c (δ ω) ∂P ≤ S_track_δ)
    (hSL : ∀ e, ∫ ω, syncCost c (L_ep ω e) ∂P ≤ S_L)
    (hTL : ∀ e, ∫ ω, trackCost c L_tgt (L_ep ω e) ∂P ≤ T_L)
    (herm : ∀ e, ∫ ω, coupledObj R c L_tgt D_true (L_ep ω e) ∂P ≤ U_erm)
    (hout_ep : ∀ e,
      ∫ ω, o_ep ω e ∂P ≤ ∫ ω, ((R : ℝ)⁻¹ * ∑ r, D_true r (L_ep ω e r)) ∂P + r_out) :
    let B_ss := U_erm + (S_sync_δ + S_track_δ)
      + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ) + r_out
    let U_total := (1 + a_ep / W) * B_ss + e_rate
    let B_boot := B_ss * a_ep + e' + o'
    alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
      ≤ ENNReal.ofReal (U_total + lam * B_boot) := by
  intro B_ss U_total B_boot
  have hbase_int : ∀ e,
      Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)) P :=
    fun e => integrable_coupledObj_add_shift hR c L_tgt (fun ω => L_ep ω e) δ
      (fun ω => hL_nn ω e) (hL_meas e) (hobj0 e) hδ_int hshift
  simpa only [zero_add, U_total, B_boot] using alignedRestartExpectedCost_le_of_epoch_bound
    P hR c L_tgt hW tStart (fun ω e r => L_ep ω e r + δ ω r) (fun _ _ => 0) world σ lookahead
    η o_ep (S_asym := 0) (B := B_ss) (a_ep := a_ep) (e_rate := e_rate) (e' := e') (o' := o')
    hlam le_rfl hB_ss_nn ha he he' ho'
    (by simpa only [add_zero] using hlat) (by simpa only [add_zero] using hlev)
    hη0 ho0 htgt hspan hmeas
    (by simpa only [add_zero] using hpertMeas) (by simpa only [add_zero] using hpert) hout
    hbase_int (by simpa only [zero_shiftCost_eq] using integrable_const (0 : ℝ))
    (fun _ _ => by simpa only [mul_zero] using integrable_const (0 : ℝ))
    (fun _ _ => by simp) (by simp [zero_shiftCost_eq])
    (fun e => expected_shifted_epoch_cost_le_of_erm P hR c L_tgt D_true (fun ω => L_ep ω e) δ
      (fun ω => o_ep ω e) (fun ω => hL_nn ω e) (hL_meas e) (hobj0 e) (hD_int e)
      hδ_int hshift hmean hS_sync hS_track (hSL e) (hTL e) (herm e) (hout_ep e))

private theorem pathwise_cost_le_limsup_epoch (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {W e_rate a_ep : ℝ} (hW : 0 < W) (he : 0 ≤ e_rate) (ha : 0 ≤ a_ep)
    (w : World H R) (plays : Fin R → ℕ → Option ℝ) (t₀ : Time)
    (L_ep : ℕ → Fin R → ℝ) (δ : Fin R → ℝ) (η : Fin R → ℕ → ℝ) (o_ep : ℕ → ℝ)
    (g : ℕ → ℝ≥0∞) (e₀ : ℕ)
    (hfin : w.accruedCost plays c t₀ ≠ ⊤)
    (hlat : EpochLatencyWithin w plays t₀ W (fun e r => L_ep e r + δ r) η)
    (hlev : ∀ e r, 0 ≤ L_ep e r + δ r) (hη0 : ∀ r n, 0 ≤ η r n) (ho0 : ∀ e, 0 ≤ o_ep e)
    (htgt : ∀ n, t₀ ≤ w.source.capture n → w.target n = L_tgt)
    (hspan : ∀ e : ℕ, alignedFrameSpan w (t₀ + (e : ℝ) * W) W ≤ ENNReal.ofReal (W + a_ep))
    {B₁ B₂ : ℝ}
    (hB₁ : ∀ M : ℕ, alignedFrameAccrued w (fun n => ENNReal.ofReal (framePerturb c
      (fun r => L_ep (epochOf t₀ W (w.source.capture n)) r + δ r) L_tgt η n)) t₀
      (((M + 1 : ℕ) : ℝ) * W) ≤ ENNReal.ofReal (e_rate * (((M + 1 : ℕ) : ℝ) * W) + B₁))
    (hB₂ : ∀ M : ℕ, alignedOutputAccrued w plays c t₀ (((M + 1 : ℕ) : ℝ) * W)
      ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep e) + B₂))
    (hdom : ∀ e ≥ e₀,
      ENNReal.ofReal ((1 + a_ep / W)
        * coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep e r + δ r) + o_ep e) ≤ g e) :
    w.cost plays c ≤ limsup (fun n : ℕ => (∑ i ∈ Finset.range n, g i) / n) atTop
      + ENNReal.ofReal e_rate := by
  set limG := limsup (fun n : ℕ => (∑ i ∈ Finset.range n, g i) / n) atTop
  rcases eq_or_ne limG ⊤ with htop | hne
  · rw [htop, top_add]; exact le_top
  set base : ℕ → ℝ := fun e => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep e r + δ r)
  have hbase0 : ∀ e, 0 ≤ base e := fun e => coupledObj_zero_nonneg c L_tgt _ (hlev e)
  set K : ℝ := limG.toReal
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hKeq : ENNReal.ofReal K = limG := ENNReal.ofReal_toReal hne
  rw [← hKeq, ← ENNReal.ofReal_add hK0 he]
  refine cost_le_of_aligned_epoch_rate w plays c hW (add_nonneg hK0 he) hfin fun ε hε => ?_
  set B₀ : ℝ := W * ∑ e ∈ Finset.range e₀, ((1 + a_ep / W) * base e + o_ep e)
  have hB₀0 : 0 ≤ B₀ := mul_nonneg hW.le (Finset.sum_nonneg fun e _ =>
    add_nonneg (mul_nonneg (by positivity) (hbase0 e)) (ho0 e))
  have hlt_lim : limG < ENNReal.ofReal (K + ε / 4) := by
    rw [← hKeq]
    exact (ENNReal.ofReal_lt_ofReal_iff (show 0 < K + ε / 4 by linarith)).2 (by linarith)
  have hev1 : ∀ᶠ M : ℕ in atTop,
      (∑ i ∈ Finset.range (M + 1), g i) / (M + 1 : ℕ) < ENNReal.ofReal (K + ε / 4) :=
    (tendsto_add_atTop_nat 1).eventually (Filter.eventually_lt_of_limsup_lt hlt_lim)
  have hvan : ∀ C : ℝ, Tendsto (fun M : ℕ => max C 0 / (((M + 1 : ℕ) : ℝ) * W)) atTop (𝓝 0) :=
    fun C => by
      have h1 : Tendsto (fun M : ℕ => (max C 0 / W) * (1 / ((M : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (max C 0 / W)
      exact h1.congr fun M => by push_cast; field_simp [hW.ne']
  filter_upwards [hev1, (hvan B₀).eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 4)),
    (hvan B₁).eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 4)),
    (hvan B₂).eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 4))] with M hM1 hMB0 hMB1 hMB2
  set T_M : ℝ := ((M + 1 : ℕ) : ℝ) * W; have hTM_pos : 0 < T_M := by positivity
  have hepoch := epochAccrued_le hR c hW (le_rfl : T_M ≤ ((M + 1 : ℕ) : ℝ) * W) L_ep δ η
    hlat (fun e _ => hlev e) hη0 htgt
  have hsum_ep : ∑ e ∈ Finset.range (M + 1), ENNReal.ofReal (base e)
        * alignedFrameSpan w (t₀ + (e : ℝ) * W) (min W (T_M - (e : ℝ) * W))
      ≤ ENNReal.ofReal (∑ e ∈ Finset.range (M + 1), base e * (W + a_ep)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (hbase0 e) (by positivity)]
    refine Finset.sum_le_sum fun e he' => ?_
    have heM : ((e + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 he')
    rw [min_eq_left (by dsimp only [T_M]; push_cast at heM ⊢; nlinarith),
      ENNReal.ofReal_mul (hbase0 e)]
    exact mul_le_mul_right (hspan e) _
  have hcomb_ep : ENNReal.ofReal (∑ e ∈ Finset.range (M + 1), base e * (W + a_ep))
        + ENNReal.ofReal (W * ∑ e ∈ Finset.range (M + 1), o_ep e)
      ≤ ENNReal.ofReal B₀ + ENNReal.ofReal W * ∑ e ∈ Finset.range (M + 1), g e := by
    have hrew : (∑ e ∈ Finset.range (M + 1), base e * (W + a_ep))
          + W * ∑ e ∈ Finset.range (M + 1), o_ep e
        = W * ∑ e ∈ Finset.range (M + 1), ((1 + a_ep / W) * base e + o_ep e) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by field_simp [hW.ne']
    have hnn1 : 0 ≤ ∑ e ∈ Finset.range (M + 1), base e * (W + a_ep) :=
      Finset.sum_nonneg fun e _ => mul_nonneg (hbase0 e) (by positivity)
    rw [← ENNReal.ofReal_add hnn1 (mul_nonneg hW.le (Finset.sum_nonneg fun e _ => ho0 e)),
      hrew, ENNReal.ofReal_mul hW.le, ENNReal.ofReal_sum_of_nonneg fun e _ =>
        add_nonneg (mul_nonneg (by positivity) (hbase0 e)) (ho0 e)]
    have hpt_sum : ∑ e ∈ Finset.range (M + 1), ENNReal.ofReal ((1 + a_ep / W) * base e + o_ep e)
        ≤ (∑ e ∈ Finset.range e₀, ENNReal.ofReal ((1 + a_ep / W) * base e + o_ep e))
          + ∑ e ∈ Finset.range (M + 1), g e := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (· < e₀)]
      refine add_le_add (Finset.sum_le_sum_of_subset fun e he' =>
          Finset.mem_range.2 (Finset.mem_filter.1 he').2) ?_
      exact (Finset.sum_le_sum (s := (Finset.range (M + 1)).filter (fun e => ¬ e < e₀))
        fun e he' => hdom e (not_lt.1 (Finset.mem_filter.1 he').2)).trans
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    calc ENNReal.ofReal W * _ ≤ ENNReal.ofReal W * _ := mul_le_mul_right hpt_sum _
      _ = ENNReal.ofReal B₀ + ENNReal.ofReal W * ∑ e ∈ Finset.range (M + 1), g e := by
          rw [mul_add, ← ENNReal.ofReal_sum_of_nonneg fun e _ =>
              add_nonneg (mul_nonneg (by positivity) (hbase0 e)) (ho0 e),
            ← ENNReal.ofReal_mul hW.le]
  have hG_sum : ENNReal.ofReal W * ∑ e ∈ Finset.range (M + 1), g e
      ≤ ENNReal.ofReal ((K + ε / 4) * T_M) := by
    have h1 : ∑ e ∈ Finset.range (M + 1), g e ≤ ENNReal.ofReal (K + ε / 4) * ((M + 1 : ℕ) : ℝ≥0∞) :=
      (ENNReal.div_le_iff_le_mul (Or.inl (by positivity))
        (Or.inl (ENNReal.natCast_ne_top _))).1 hM1.le
    calc ENNReal.ofReal W * _ ≤ ENNReal.ofReal W * _ := mul_le_mul_right h1 _
      _ = ENNReal.ofReal ((K + ε / 4) * T_M) := by
          rw [← ENNReal.ofReal_natCast (M + 1), ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_mul hW.le]; congr 1; dsimp only [T_M]; ring
  have hp : alignedFrameAccrued w (fun n => ENNReal.ofReal (framePerturb c
      (fun r => L_ep (epochOf t₀ W (w.source.capture n)) r + δ r) L_tgt η n)) t₀ T_M
      ≤ ENNReal.ofReal (e_rate * T_M + max B₁ 0) :=
    (hB₁ M).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₁ 0]))
  have ho' : alignedOutputAccrued w plays c t₀ T_M
      ≤ ENNReal.ofReal (W * ∑ e ∈ Finset.range (M + 1), o_ep e) + ENNReal.ofReal (max B₂ 0) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hW.le (Finset.sum_nonneg fun e _ => ho0 e))
      (le_max_right _ _)]
    exact (hB₂ M).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₂ 0]))
  have hB0_le : B₀ ≤ (ε / 4) * T_M := by linarith [(div_le_iff₀ hTM_pos).1 hMB0, le_max_left B₀ 0]
  have hB1_le : max B₁ 0 ≤ (ε / 4) * T_M := (div_le_iff₀ hTM_pos).1 hMB1
  have hB2_le : max B₂ 0 ≤ (ε / 4) * T_M := (div_le_iff₀ hTM_pos).1 hMB2
  have hnn_p : 0 ≤ e_rate * T_M + max B₁ 0 :=
    add_nonneg (mul_nonneg he hTM_pos.le) (le_max_right _ _)
  calc w.alignedAccruedCost plays c t₀ T_M
      ≤ ENNReal.ofReal (∑ e ∈ Finset.range (M + 1), base e * (W + a_ep))
          + ENNReal.ofReal (e_rate * T_M + max B₁ 0)
          + (ENNReal.ofReal (W * ∑ e ∈ Finset.range (M + 1), o_ep e)
              + ENNReal.ofReal (max B₂ 0)) :=
        hepoch.trans (add_le_add (add_le_add hsum_ep hp) ho')
    _ = (ENNReal.ofReal (∑ e ∈ Finset.range (M + 1), base e * (W + a_ep))
            + ENNReal.ofReal (W * ∑ e ∈ Finset.range (M + 1), o_ep e))
          + ENNReal.ofReal (e_rate * T_M + max B₁ 0) + ENNReal.ofReal (max B₂ 0) := by ring
    _ ≤ (ENNReal.ofReal B₀ + ENNReal.ofReal ((K + ε / 4) * T_M))
          + ENNReal.ofReal (e_rate * T_M + max B₁ 0) + ENNReal.ofReal (max B₂ 0) :=
        add_le_add (add_le_add (hcomb_ep.trans (add_le_add le_rfl hG_sum)) le_rfl) le_rfl
    _ = ENNReal.ofReal (B₀ + (K + ε / 4) * T_M + (e_rate * T_M + max B₁ 0) + max B₂ 0) := by
        rw [← ENNReal.ofReal_add hB₀0 (by positivity), ← ENNReal.ofReal_add (by positivity) hnn_p,
          ← ENNReal.ofReal_add (by positivity) (le_max_right _ _)]
    _ ≤ ENNReal.ofReal ((K + e_rate + ε) * T_M) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **Stationary-epoch long-run expected cost via `StreamingShift.Prior.lintegral_limsup_shift`**
(`expectedCost_le_of_stationary_epoch_erm`): requires **zero** pathwise Cesàro limit (`hconv`),
**zero** dominating function (`hdom`), and **zero** `L_ep ⊥ δ` independence. -/
theorem expectedCost_le_of_stationary_epoch_erm [DecidableEq H] [Countable H]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (hR : 0 < R) (c : Weights) (L_tgt : ℝ) {W : ℝ} (hW : 0 < W)
    (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) (Γ : Draw H R → ℝ≥0∞) (e₀ : ℕ) {U_ep e_rate a_ep : ℝ}
    (hU : 0 ≤ U_ep) (he : 0 ≤ e_rate) (ha : 0 ≤ a_ep) (hΓ_meas : Measurable Γ)
    (hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (tStart ω) ≠ ⊤)
    (hlat : ∀ᵐ ω ∂P, EpochLatencyWithin (world ω) (plays ω) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∀ e : ℕ,
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) W ≤ ENNReal.ofReal (W + a_ep))
    (hpert : ∀ᵐ ω ∂P, ∃ B₁ : ℝ, ∀ M : ℕ,
      alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (e_rate * (((M + 1 : ℕ) : ℝ) * W) + B₁))
    (hout : ∀ᵐ ω ∂P, ∃ B₂ : ℝ, ∀ M : ℕ,
      alignedOutputAccrued (world ω) (plays ω) c (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + B₂))
    (hdom_stat : ∀ᵐ ω ∂P, ∀ e ≥ e₀,
      ENNReal.ofReal ((1 + a_ep / W)
          * coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r) + o_ep ω e)
        ≤ Γ ((Draw.shiftTime m W)^[e] (D ω)))
    (hΓ_exp : ∫⁻ ω, Γ (D ω) ∂P ≤ ENNReal.ofReal U_ep) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P ≤ ENNReal.ofReal (U_ep + e_rate) := by
  have _ : IsProbabilityMeasure P := hD.prob
  have hpath : ∀ᵐ ω ∂P, (world ω).cost (plays ω) c
      ≤ limsup (fun n : ℕ =>
          (∑ i ∈ Finset.range n, Γ ((Draw.shiftTime m W)^[i] (D ω))) / n) atTop
        + ENNReal.ofReal e_rate := by
    filter_upwards [hfin, hlat, hspan, hpert, hout, hdom_stat] with
        ω hωfin hωlat hωspan ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ hωstat
    exact pathwise_cost_le_limsup_epoch hR c L_tgt hW he ha (world ω) (plays ω) (tStart ω)
      (L_ep ω) (δ ω) (η ω) (o_ep ω) (fun i => Γ ((Draw.shiftTime m W)^[i] (D ω))) e₀
      hωfin hωlat (hlev ω) (hη0 ω) (ho0 ω) (htgt ω) hωspan hB₁ hB₂ hωstat
  calc ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ∫⁻ ω, (limsup (fun n : ℕ =>
            (∑ i ∈ Finset.range n, Γ ((Draw.shiftTime m W)^[i] (D ω))) / n) atTop
          + ENNReal.ofReal e_rate) ∂P := lintegral_mono_ae hpath
    _ = ∫⁻ ω, limsup (fun n : ℕ =>
            (∑ i ∈ Finset.range n, Γ ((Draw.shiftTime m W)^[i] (D ω))) / n) atTop ∂P
          + ENNReal.ofReal e_rate := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, Γ (D ω) ∂P + ENNReal.ofReal e_rate :=
        add_le_add (hD.lintegral_limsup_shift W hΓ_meas) le_rfl
    _ ≤ ENNReal.ofReal U_ep + ENNReal.ofReal e_rate := add_le_add hΓ_exp le_rfl
    _ = ENNReal.ofReal (U_ep + e_rate) := (ENNReal.ofReal_add hU he).symm

end MasterAssembly

end Unisono.Solutions.Adaptive

end
