/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.CodedCostBridgeV3
public import Unisono.Solutions.Optimal.PingPongClockV2
public import Unisono.Solutions.Optimal.DeviceFilterTailV2
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Unbounded latency tails in the cost bridge, and combined failure tails

Three additions to `CodedCostBridgeV3`, `PingPongClockV2` and `DeviceFilterTailV2` for the
streaming model, whose pauses and delays have unbounded sub-exponential tails: no almost-sure cap
holds on the latency of every bad frame, so bad frames are charged a cap plus an explicit tail.

## Moments of an exponential tail

Let `X` satisfy `P (t < X) ≤ C exp (-α t)` for every `t ≥ A`, with `C ≥ 0` and `α > 0`. By the
layer-cake formula:

* `lintegral_posSub_le_of_expTail`: `E [max 0 (X - A)] ≤ (C / α) exp (-α A)`;
* `lintegral_posSub_sq_le_of_expTail`: `E [max 0 (X - A) ^ 2] ≤ (2 C / α²) exp (-α A)`;
* `lintegral_le_sum_of_expTail`, `lintegral_sq_le_sum_of_expTail`: the same for a quantity `Z`
  below a finite sum over `i ∈ s` of such excesses (for instance one per speaker, or one per
  sub-exponential term of an age), with the factor `|s|` of Cauchy–Schwarz in the second moment.

## Bad frames with unbounded latency

On a bad frame the latency of speaker `r` lies in `[0, L_cap + tail r]` with `tail r ≥ 0`. Here
`c` are the weights of the objective, `L_tgt` the target latency and `R` the number of speakers.

* `frameCost_le_badFrameCap_add_tail`: such a frame costs at most
  `badFrameCap c L_tgt L_cap + badTailCost c L_tgt L_cap tail`, where `badTailCost` is the mean over
  the speakers of `a₁ tail r + a₂ tail r ^ 2`, with `a₁ = badTailLinCoeff c L_tgt L_cap =
  2 c.sync L_cap + c.latency + 2 c.tracking max L_cap L_tgt` and
  `a₂ = badTailQuadCoeff c = 2 c.sync + c.tracking`.
* `coded_accruedCost_le_of_goodEvent_tail`: the accrued cost of a playback with muted, good and
  bad frames, pathwise; `cost_le_of_accrued_le` passes from accrued bounds to the long-run cost.
* `coded_expectedCost_le_of_goodEvent_momentTail`: the bound of
  `coded_expectedCost_le_of_goodEvent_hybrid` with its uniform latency cap replaced by the tails
  `Tail ω r n`, plus the rate `tailRate` at which the bad frames accrue `badTailCost`.
* `coded_restartExpectedCost_le_of_goodEvent_momentTail`: the bound of
  `coded_restartExpectedCost_le_of_goodEvent_mutedWarmup` with the same replacement, when the
  tail costs are dominated by measurable `T_dom n` of expectation at most `q_tail`; the steady
  rate gains `exp (2 m.clockTolerance) q_tail`. Frame accruals are bounded by frame indices
  (`frameIndexSum`, `accruedFrames_le_frameIndexSum`, `lintegral_frameIndexSum_le`).

The moment bounds supply `q_tail`: a tail cost is linear in `E [tail r]` and `E [tail r ^ 2]`.

## Device timestamp filters for every device

* `gaussTail σ E` is `2 exp (-E² / (2 σ²))` for `σ ≠ 0` and `0` for `σ = 0`;
  `gaussianReal_abs_gt_le_gaussTail` bounds the tail of the centered normal law of variance `σ²`
  by it, the point mass at zero included.
* `streaming_capture_deviceFilter_fail_le_gaussTail`,
  `streaming_speaker_deviceFilter_fail_le_gaussTail`: the zero-bias failure bounds of
  `DeviceFilterTailV2` with `gaussTail (reportSize x) E`, so that a device without report error
  pays only for its outliers (`deviceFilterTail`); their `_of_pauseBound` counterparts cover
  arbitrary-sign `pauseReportBias` under a host-pause backlog budget `B`.
* `streaming_allDevices_filter_fail_le`, `streaming_allDevices_filter_fail_le_of_pauseBound`: the
  capture filter and every playback filter at once.

## Ping-pong clocks on every edge, combined by the mesh BLUE

* `streaming_clockMeshBlue_fail_le`: every edge runs the two-window ping-pong estimator on the
  timer of its first host (`edgePingPongEst`), and the mesh BLUE of `DeviceFilterTailV2` combines
  the estimates. If the ping-pong bound of every edge (`edgePingPongBound`) plus the gap between
  its target and its measurement in the mesh BLUE (`edgeAsymGap`) is at most `εp`, the mesh
  estimate misses its target by more than `meshBlueBound` at some host with probability at most
  the sum over the edges of `2 quietTailOn`, which allows jitters that are never redrawn.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
  MeasureTheory ProbabilityTheory Filter Topology
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal

/-! ## Moments of an exponential tail -/

section MomentTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `∫ s in (0, ∞), exp (-α s) = 1 / α` for `α > 0`. -/
theorem integral_exp_neg_mul_Ioi_zero {α : ℝ} (hα : 0 < α) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-α * s) = 1 / α := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hα
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  simpa only [neg_mul] using h

/-- `∫ s in (0, ∞), s exp (-α s) = 1 / α²` for `α > 0`. -/
theorem integral_mul_exp_neg_mul_Ioi_zero {α : ℝ} (hα : 0 < α) :
    ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-α * s) = 1 / α ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hα
  have e : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [e, Real.rpow_one, Real.rpow_two, Real.Gamma_two, mul_one, one_div_pow] at h
  simpa only [neg_mul] using h

/-- `s ↦ s exp (-α s)` is integrable on `(0, ∞)` for `α > 0`. -/
theorem integrableOn_mul_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-α * s)) (Set.Ioi 0) := by
  simpa only [Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := α) (by norm_num) one_pos hα

/-- Under an exponential tail beyond `A`, the excess `max 0 (X - A)` exceeds `s > 0` with
probability at most `C exp (-α A) exp (-α s)`. -/
theorem measure_lt_posSub_le_of_expTail {X : Ω → ℝ} {A C α : ℝ}
    (htail : ∀ t ≥ A, P {ω | t < X ω} ≤ ENNReal.ofReal (C * Real.exp (-α * t)))
    {s : ℝ} (hs : 0 < s) :
    P {ω | s < max 0 (X ω - A)}
      ≤ ENNReal.ofReal (C * Real.exp (-α * A) * Real.exp (-α * s)) := by
  have hsub : {ω | s < max 0 (X ω - A)} ⊆ {ω | A + s < X ω} := fun ω hω => by
    have h : s < max 0 (X ω - A) := hω
    have h' : s < X ω - A := by
      rcases le_total 0 (X ω - A) with h1 | h1
      · rwa [max_eq_right h1] at h
      · rw [max_eq_left h1] at h
        linarith
    show A + s < X ω
    linarith
  refine (measure_mono hsub).trans ((htail (A + s) (by linarith)).trans (le_of_eq ?_))
  congr 1
  rw [show -α * (A + s) = -α * A + -α * s by ring, Real.exp_add]
  ring

/-- **First moment of an exponential tail** (`lintegral_posSub_le_of_expTail`, by the layer-cake
formula): if `P (t < X) ≤ C exp (-α t)` for every `t ≥ A`, with `C ≥ 0` and `α > 0`, then the
expected excess `E [max 0 (X - A)]` is at most `(C / α) exp (-α A)`. -/
theorem lintegral_posSub_le_of_expTail {X : Ω → ℝ} (hX : AEMeasurable X P) {A C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α)
    (htail : ∀ t ≥ A, P {ω | t < X ω} ≤ ENNReal.ofReal (C * Real.exp (-α * t))) :
    ∫⁻ ω, ENNReal.ofReal (max 0 (X ω - A)) ∂P
      ≤ ENNReal.ofReal (C / α * Real.exp (-α * A)) := by
  have hnn : 0 ≤ᵐ[P] fun ω => max 0 (X ω - A) := Eventually.of_forall fun ω => le_max_left _ _
  have hm : AEMeasurable (fun ω => max 0 (X ω - A)) P := aemeasurable_const.max (hX.sub_const A)
  rw [lintegral_eq_lintegral_meas_lt P hnn hm]
  have hc0 : 0 ≤ C * Real.exp (-α * A) := mul_nonneg hC (Real.exp_pos _).le
  have hint : IntegrableOn (fun s => C * Real.exp (-α * A) * Real.exp (-α * s)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hα).const_mul _
  have hnn' : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun s => C * Real.exp (-α * A) * Real.exp (-α * s) :=
    Eventually.of_forall fun s => mul_nonneg hc0 (Real.exp_pos _).le
  calc ∫⁻ s in Set.Ioi 0, P {ω | s < max 0 (X ω - A)}
      ≤ ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (C * Real.exp (-α * A) * Real.exp (-α * s)) :=
        setLIntegral_mono' measurableSet_Ioi fun s hs =>
          measure_lt_posSub_le_of_expTail htail hs
    _ = ENNReal.ofReal (∫ s in Set.Ioi 0, C * Real.exp (-α * A) * Real.exp (-α * s)) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn').symm
    _ = ENNReal.ofReal (C / α * Real.exp (-α * A)) := by
        rw [integral_const_mul, integral_exp_neg_mul_Ioi_zero hα]
        congr 1
        field_simp

/-- **Second moment of an exponential tail** (`lintegral_posSub_sq_le_of_expTail`, by the
layer-cake formula with weight `2 s`): under the hypotheses of `lintegral_posSub_le_of_expTail`,
`E [max 0 (X - A) ^ 2]` is at most `(2 C / α²) exp (-α A)`. -/
theorem lintegral_posSub_sq_le_of_expTail {X : Ω → ℝ} (hX : AEMeasurable X P) {A C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α)
    (htail : ∀ t ≥ A, P {ω | t < X ω} ≤ ENNReal.ofReal (C * Real.exp (-α * t))) :
    ∫⁻ ω, ENNReal.ofReal ((max 0 (X ω - A)) ^ 2) ∂P
      ≤ ENNReal.ofReal (2 * C / α ^ 2 * Real.exp (-α * A)) := by
  have hnn : 0 ≤ᵐ[P] fun ω => max 0 (X ω - A) := Eventually.of_forall fun ω => le_max_left _ _
  have hm : AEMeasurable (fun ω => max 0 (X ω - A)) P := aemeasurable_const.max (hX.sub_const A)
  have hsq : (fun ω => ENNReal.ofReal ((max 0 (X ω - A)) ^ 2))
      = fun ω => ENNReal.ofReal (∫ s in (0 : ℝ)..max 0 (X ω - A), 2 * s) := funext fun ω => by
    rw [intervalIntegral.integral_const_mul, integral_id]
    congr 1
    ring
  rw [hsq]
  rw [lintegral_comp_eq_lintegral_meas_lt_mul (g := fun s => 2 * s) P hnn hm
    (fun t _ => (continuous_const.mul continuous_id' : Continuous fun s : ℝ => 2 * s)
      |>.intervalIntegrable 0 t)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => by
      have hs' : (0 : ℝ) < s := hs
      linarith))]
  have hc0 : 0 ≤ 2 * C * Real.exp (-α * A) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hint : IntegrableOn (fun s => 2 * C * Real.exp (-α * A) * (s * Real.exp (-α * s)))
      (Set.Ioi 0) := (integrableOn_mul_exp_neg_mul_Ioi hα).const_mul _
  have hnn' : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun s => 2 * C * Real.exp (-α * A) * (s * Real.exp (-α * s)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs =>
      mul_nonneg hc0 (mul_nonneg (le_of_lt hs) (Real.exp_pos _).le))
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ), P {ω | s < max 0 (X ω - A)} * ENNReal.ofReal (2 * s)
      ≤ ENNReal.ofReal (2 * C * Real.exp (-α * A) * (s * Real.exp (-α * s))) := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    calc P {ω | s < max 0 (X ω - A)} * ENNReal.ofReal (2 * s)
        ≤ ENNReal.ofReal (C * Real.exp (-α * A) * Real.exp (-α * s)) * ENNReal.ofReal (2 * s) := by
          gcongr
          exact measure_lt_posSub_le_of_expTail htail hs'
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
            (Real.exp_pos _).le)]
          congr 1
          ring
  calc ∫⁻ s in Set.Ioi 0, P {ω | s < max 0 (X ω - A)} * ENNReal.ofReal (2 * s)
      ≤ ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (2 * C * Real.exp (-α * A) * (s * Real.exp (-α * s))) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (∫ s in Set.Ioi 0, 2 * C * Real.exp (-α * A) * (s * Real.exp (-α * s))) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn').symm
    _ = ENNReal.ofReal (2 * C / α ^ 2 * Real.exp (-α * A)) := by
        rw [integral_const_mul, integral_mul_exp_neg_mul_Ioi_zero hα]
        congr 1
        field_simp

/-- **First moment of a sum of exponential tails** (`lintegral_le_sum_of_expTail`): if
`Z ≤ ∑ i ∈ s, max 0 (X i - A i)` almost surely and each `X i` has the tail `C i exp (-α i t)`
beyond `A i`, then `E [Z]` (counted as `0` where `Z < 0`) is at most
`∑ i ∈ s, (C i / α i) exp (-α i A i)`. For instance, `s` ranges over the speakers or over the
sub-exponential terms of an age. -/
theorem lintegral_le_sum_of_expTail {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) {A C α : ι → ℝ} (hC : ∀ i ∈ s, 0 ≤ C i)
    (hα : ∀ i ∈ s, 0 < α i)
    (htail : ∀ i ∈ s, ∀ t ≥ A i, P {ω | t < X i ω} ≤ ENNReal.ofReal (C i * Real.exp (-α i * t)))
    {Z : Ω → ℝ} (hZ : ∀ᵐ ω ∂P, Z ω ≤ ∑ i ∈ s, max 0 (X i ω - A i)) :
    ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P
      ≤ ENNReal.ofReal (∑ i ∈ s, C i / α i * Real.exp (-α i * A i)) := by
  have hm : ∀ i ∈ s, AEMeasurable (fun ω => ENNReal.ofReal (max 0 (X i ω - A i))) P :=
    fun i hi => ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_const.max ((hX i hi).sub_const _))
  calc ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P
      ≤ ∫⁻ ω, ∑ i ∈ s, ENNReal.ofReal (max 0 (X i ω - A i)) ∂P := by
        refine lintegral_mono_ae (hZ.mono fun ω hω => ?_)
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_left _ _]
        exact ENNReal.ofReal_le_ofReal hω
    _ = ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (max 0 (X i ω - A i)) ∂P := lintegral_finsetSum' s hm
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (C i / α i * Real.exp (-α i * A i)) :=
        Finset.sum_le_sum fun i hi =>
          lintegral_posSub_le_of_expTail (hX i hi) (hC i hi) (hα i hi) (htail i hi)
    _ = _ := (ENNReal.ofReal_sum_of_nonneg fun i hi =>
          mul_nonneg (div_nonneg (hC i hi) (hα i hi).le) (Real.exp_pos _).le).symm

/-- **Second moment of a sum of exponential tails** (`lintegral_sq_le_sum_of_expTail`): if
`0 ≤ Z ≤ ∑ i ∈ s, max 0 (X i - A i)` almost surely, under the tails of
`lintegral_le_sum_of_expTail`, then `E [Z²] ≤ |s| ∑ i ∈ s, (2 C i / α i²) exp (-α i A i)`, by
Cauchy–Schwarz on the sum. -/
theorem lintegral_sq_le_sum_of_expTail {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) {A C α : ι → ℝ} (hC : ∀ i ∈ s, 0 ≤ C i)
    (hα : ∀ i ∈ s, 0 < α i)
    (htail : ∀ i ∈ s, ∀ t ≥ A i, P {ω | t < X i ω} ≤ ENNReal.ofReal (C i * Real.exp (-α i * t)))
    {Z : Ω → ℝ} (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    (hZ : ∀ᵐ ω ∂P, Z ω ≤ ∑ i ∈ s, max 0 (X i ω - A i)) :
    ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P
      ≤ ENNReal.ofReal (s.card * ∑ i ∈ s, 2 * C i / α i ^ 2 * Real.exp (-α i * A i)) := by
  have hm : ∀ i ∈ s, AEMeasurable (fun ω => ENNReal.ofReal ((max 0 (X i ω - A i)) ^ 2)) P :=
    fun i hi => ENNReal.measurable_ofReal.comp_aemeasurable
      ((aemeasurable_const.max ((hX i hi).sub_const _)).pow_const 2)
  have hb0 : ∀ i ∈ s, 0 ≤ 2 * C i / α i ^ 2 * Real.exp (-α i * A i) := fun i hi =>
    mul_nonneg (div_nonneg (by linarith [hC i hi]) (sq_nonneg _)) (Real.exp_pos _).le
  calc ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P
      ≤ ∫⁻ ω, (s.card : ℝ≥0∞) * ∑ i ∈ s, ENNReal.ofReal ((max 0 (X i ω - A i)) ^ 2) ∂P := by
        refine lintegral_mono_ae ((hZ0.and hZ).mono fun ω hω => ?_)
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Z ω ^ 2 ≤ (∑ i ∈ s, max 0 (X i ω - A i)) ^ 2 := pow_le_pow_left₀ hω.1 hω.2 2
          _ ≤ s.card * ∑ i ∈ s, (max 0 (X i ω - A i)) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal ((max 0 (X i ω - A i)) ^ 2) ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_finsetSum' s hm]
    _ ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, ENNReal.ofReal (2 * C i / α i ^ 2 * Real.exp (-α i * A i)) := by
        gcongr with i hi
        exact lintegral_posSub_sq_le_of_expTail (hX i hi) (hC i hi) (hα i hi) (htail i hi)
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg hb0, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end MomentTail

/-! ## The cost of a bad frame with a latency tail -/

section BadFrameTail

variable {H : Type} {R : ℕ}

/-- The coefficient of a bad frame's latency tail in its cost (`badTailLinCoeff`):
`2 c.sync L_cap + c.latency + 2 c.tracking max L_cap L_tgt`. -/
def badTailLinCoeff (c : Weights) (L_tgt L_cap : ℝ) : ℝ :=
  2 * (c.sync : ℝ) * L_cap + (c.latency : ℝ) + 2 * (c.tracking : ℝ) * max L_cap L_tgt

/-- The coefficient of the square of a bad frame's latency tail in its cost
(`badTailQuadCoeff`): `2 c.sync + c.tracking`. -/
def badTailQuadCoeff (c : Weights) : ℝ := 2 * (c.sync : ℝ) + (c.tracking : ℝ)

/-- The cost of a bad frame beyond `badFrameCap c L_tgt L_cap` when the latency of speaker `r`
may exceed `L_cap` by `tail r ≥ 0` (`badTailCost`): the mean over the speakers of
`badTailLinCoeff c L_tgt L_cap · tail r + badTailQuadCoeff c · tail r ^ 2`. -/
def badTailCost (c : Weights) (L_tgt L_cap : ℝ) (tail : Fin R → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r, (badTailLinCoeff c L_tgt L_cap * tail r
    + badTailQuadCoeff c * tail r ^ 2))

/-- The linear coefficient is nonnegative. -/
theorem badTailLinCoeff_nonneg (c : Weights) {L_tgt L_cap : ℝ} (hcap : 0 ≤ L_cap) :
    0 ≤ badTailLinCoeff c L_tgt L_cap := by
  unfold badTailLinCoeff
  have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) c.sync.coe_nonneg) hcap
  have h2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) c.tracking.coe_nonneg)
    (hcap.trans (le_max_left L_cap L_tgt))
  linarith [c.latency.coe_nonneg]

/-- The quadratic coefficient is nonnegative. -/
theorem badTailQuadCoeff_nonneg (c : Weights) : 0 ≤ badTailQuadCoeff c := by
  unfold badTailQuadCoeff
  linarith [c.sync.coe_nonneg, c.tracking.coe_nonneg]

/-- The mean over the speakers of nonnegative values, in `ℝ≥0∞`. -/
theorem natCast_inv_mul_sum_ofReal (hR : 0 < R) (a : Fin R → ℝ) (ha : ∀ r, 0 ≤ a r) :
    (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (a r) = ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r, a r) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => ha r,
    ENNReal.ofReal_mul (inv_nonneg.2 hRpos.le), ENNReal.ofReal_inv_of_pos hRpos,
    ENNReal.ofReal_natCast]

/-- Over the ordered pairs of distinct speakers, a nonnegative quantity of either speaker sums to
at most `R` times its sum over the speakers. -/
theorem sum_pairs_le_card_mul_sum (g : Fin R → ℝ) (hg : ∀ r, 0 ≤ g r) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (g p.1 + g p.2)
      ≤ (R : ℝ) * ∑ r : Fin R, g r := by
  set Slt := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)
  set Sgt := Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1)
  have hswap : ∑ p ∈ Slt, g p.2 = ∑ p ∈ Sgt, g p.1 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Slt, Sgt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro _ _
      rfl
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  calc ∑ p ∈ Slt, (g p.1 + g p.2)
      = ∑ p ∈ Slt, g p.1 + ∑ p ∈ Slt, g p.2 := Finset.sum_add_distrib
    _ = ∑ p ∈ Slt, g p.1 + ∑ p ∈ Sgt, g p.1 := by rw [hswap]
    _ = ∑ p ∈ Slt ∪ Sgt, g p.1 := (Finset.sum_union hdisj).symm
    _ ≤ ∑ p : Fin R × Fin R, g p.1 := Finset.sum_le_univ_sum_of_nonneg fun p => hg p.1
    _ = ∑ r : Fin R, ∑ _r' : Fin R, g r := Fintype.sum_prod_type _
    _ = (R : ℝ) * ∑ r : Fin R, g r := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

/-- Synchronization on a frame whose played latencies lie in `[0, L_cap + tail r]`: at most
`L_cap² + R⁻¹ ∑ r, (2 L_cap tail r + 2 tail r ^ 2)`. -/
theorem syncCost_le_of_tail {w : World H R} {plays : Fin R → ℕ → Option ℝ} (hR : 0 < R)
    {L_cap : ℝ} {n : ℕ} (hcap : 0 ≤ L_cap) {tail : Fin R → ℝ} (htail : ∀ r, 0 ≤ tail r)
    (hbad : ∀ r l, w.latency plays r n = some l → 0 ≤ l ∧ l ≤ L_cap + tail r) :
    w.syncCost plays n ≤ ENNReal.ofReal (L_cap ^ 2
      + (R : ℝ)⁻¹ * ∑ r, (2 * L_cap * tail r + 2 * tail r ^ 2)) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set g : Fin R → ℝ := fun r => 2 * L_cap * tail r + 2 * tail r ^ 2 with hg
  have hg0 : ∀ r, 0 ≤ g r := fun r => by
    simp only [hg]
    nlinarith [htail r]
  have hpair : ∀ p : Fin R × Fin R,
      w.pairCost plays p.1 p.2 n ≤ ENNReal.ofReal (L_cap ^ 2 + g p.1 + g p.2) := by
    intro p
    unfold World.pairCost
    rcases ht1 : w.playTime plays p.1 n with _ | t₁
    · exact zero_le
    rcases ht2 : w.playTime plays p.2 n with _ | t₂
    · exact zero_le
    refine ENNReal.ofReal_le_ofReal ?_
    have hb1 := hbad p.1 _ (latency_eq_of_playTime ht1)
    have hb2 := hbad p.2 _ (latency_eq_of_playTime ht2)
    have habs : |t₁ - t₂| ≤ L_cap + tail p.1 + tail p.2 := by
      rw [abs_le]
      constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, htail p.1, htail p.2]
    calc (t₁ - t₂) ^ 2 = |t₁ - t₂| ^ 2 := (sq_abs _).symm
      _ ≤ (L_cap + tail p.1 + tail p.2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ L_cap ^ 2 + g p.1 + g p.2 := by
          simp only [hg]
          nlinarith [sq_nonneg (tail p.1 - tail p.2)]
  unfold World.syncCost
  set S := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2) with hS
  have hcard : (S.card : ℝ) ≤ (R : ℝ) ^ 2 := by
    have hle : S.card ≤ (Finset.univ : Finset (Fin R × Fin R)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have huniv : (Finset.univ : Finset (Fin R × Fin R)).card = R ^ 2 := by simp [sq]
    rw [huniv] at hle
    exact_mod_cast hle
  have hsum : ∑ p ∈ S, (L_cap ^ 2 + g p.1 + g p.2)
      ≤ (R : ℝ) ^ 2 * L_cap ^ 2 + (R : ℝ) * ∑ r, g r := by
    have h1 : ∑ p ∈ S, (L_cap ^ 2 + g p.1 + g p.2)
        = (S.card : ℝ) * L_cap ^ 2 + ∑ p ∈ S, (g p.1 + g p.2) := by
      simp only [add_assoc]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 := sum_pairs_le_card_mul_sum g hg0
    have h3 : (S.card : ℝ) * L_cap ^ 2 ≤ (R : ℝ) ^ 2 * L_cap ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    linarith
  have hRsq : ((R : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((R : ℝ) ^ 2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hR0 : (R : ℝ) ≠ 0 := hRpos.ne'
  calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ S, w.pairCost plays p.1 p.2 n
      ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ S, ENNReal.ofReal (L_cap ^ 2 + g p.1 + g p.2) := by
        gcongr with p
        exact hpair p
    _ = ENNReal.ofReal (((R : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (L_cap ^ 2 + g p.1 + g p.2)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by
          linarith [hg0 p.1, hg0 p.2, sq_nonneg L_cap], hRsq,
          ← ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg _))]
    _ ≤ ENNReal.ofReal (((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) ^ 2 * L_cap ^ 2 + (R : ℝ) * ∑ r, g r)) := by
        gcongr
    _ = ENNReal.ofReal (L_cap ^ 2 + (R : ℝ)⁻¹ * ∑ r, g r) := by
        congr 1
        field_simp

/-- Latency on a frame whose played latencies lie in `[0, L_cap + tail r]`: at most
`L_cap + R⁻¹ ∑ r, tail r`. -/
theorem latencyCost_le_of_tail {w : World H R} {plays : Fin R → ℕ → Option ℝ} (hR : 0 < R)
    {L_cap : ℝ} {n : ℕ} {tail : Fin R → ℝ} (htail : ∀ r, 0 ≤ tail r)
    (hbad : ∀ r l, w.latency plays r n = some l → 0 ≤ l ∧ l ≤ L_cap + tail r) (hcap : 0 ≤ L_cap) :
    w.latencyCost plays n ≤ ENNReal.ofReal (L_cap + (R : ℝ)⁻¹ * ∑ r, tail r) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  unfold World.latencyCost
  calc (R : ℝ≥0∞)⁻¹ * ∑ r, w.latencyAt plays r n
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (L_cap + tail r) := by
        gcongr with r
        unfold World.latencyAt
        rcases hl : w.latency plays r n with _ | l
        · exact zero_le
        · exact ENNReal.ofReal_le_ofReal (hbad r l hl).2
    _ = ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r, (L_cap + tail r)) :=
        natCast_inv_mul_sum_ofReal hR _ fun r => by linarith [htail r]
    _ = ENNReal.ofReal (L_cap + (R : ℝ)⁻¹ * ∑ r, tail r) := by
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp

/-- Tracking on a frame whose played latencies lie in `[0, L_cap + tail r]`, at the target
`L_tgt ≥ 0`: at most `B² + R⁻¹ ∑ r, (2 B tail r + tail r ^ 2)` with `B = max L_cap L_tgt`. -/
theorem trackingCost_le_of_tail {w : World H R} {plays : Fin R → ℕ → Option ℝ} (hR : 0 < R)
    {L_tgt L_cap : ℝ} {n : ℕ} (hL_tgt : 0 ≤ L_tgt) (htgt : w.target n = L_tgt)
    {tail : Fin R → ℝ} (htail : ∀ r, 0 ≤ tail r)
    (hbad : ∀ r l, w.latency plays r n = some l → 0 ≤ l ∧ l ≤ L_cap + tail r) :
    w.trackingCost plays n ≤ ENNReal.ofReal ((max L_cap L_tgt) ^ 2
      + (R : ℝ)⁻¹ * ∑ r, (2 * max L_cap L_tgt * tail r + tail r ^ 2)) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  unfold World.trackingCost
  calc (R : ℝ≥0∞)⁻¹ * ∑ r, w.trackingAt plays r n
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((max L_cap L_tgt + tail r) ^ 2) := by
        gcongr with r
        unfold World.trackingAt
        rcases hl : w.latency plays r n with _ | l
        · exact zero_le
        · refine ENNReal.ofReal_le_ofReal ?_
          have hb := hbad r l hl
          rw [htgt]
          have habs : |l - L_tgt| ≤ max L_cap L_tgt + tail r := by
            rw [abs_le]
            constructor
            · linarith [hb.1, le_max_right L_cap L_tgt, htail r]
            · linarith [hb.2, le_max_left L_cap L_tgt]
          calc (l - L_tgt) ^ 2 = |l - L_tgt| ^ 2 := (sq_abs _).symm
            _ ≤ (max L_cap L_tgt + tail r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r, (max L_cap L_tgt + tail r) ^ 2) :=
        natCast_inv_mul_sum_ofReal hR _ fun r => sq_nonneg _
    _ = ENNReal.ofReal ((max L_cap L_tgt) ^ 2
          + (R : ℝ)⁻¹ * ∑ r, (2 * max L_cap L_tgt * tail r + tail r ^ 2)) := by
        congr 1
        have e : ∀ r, (max L_cap L_tgt + tail r) ^ 2
            = (max L_cap L_tgt) ^ 2 + (2 * max L_cap L_tgt * tail r + tail r ^ 2) :=
          fun r => by ring
        simp only [e]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp

/-- **The cost of a bad frame with latency tails** (`frameCost_le_badFrameCap_add_tail`): on a
frame `n` at which every speaker `r` that plays has latency in `[0, L_cap + tail r]`, with
`tail r ≥ 0`, the three weighted frame costs are at most `badFrameCap c L_tgt L_cap` plus
`badTailCost c L_tgt L_cap tail`. -/
theorem frameCost_le_badFrameCap_add_tail {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    (hR : 0 < R) (c : Weights) {L_tgt L_cap : ℝ} {n : ℕ} (hL_tgt : 0 ≤ L_tgt)
    (hcap : 0 ≤ L_cap) (htgt : w.target n = L_tgt) {tail : Fin R → ℝ}
    (htail : ∀ r, 0 ≤ tail r)
    (hbad : ∀ r l, w.latency plays r n = some l → 0 ≤ l ∧ l ≤ L_cap + tail r) :
    (c.sync : ℝ≥0∞) * w.syncCost plays n
      + c.latency * w.latencyCost plays n
      + c.tracking * w.trackingCost plays n
      ≤ ENNReal.ofReal (badFrameCap c L_tgt L_cap) + badTailCost c L_tgt L_cap tail := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hcoe : ∀ a : ℝ≥0, (a : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := fun a =>
    ENNReal.ofReal_coe_nnreal.symm
  have hRinv0 : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.2 hRpos.le
  have hB0 : 0 ≤ max L_cap L_tgt := hcap.trans (le_max_left _ _)
  have hs0 : 0 ≤ L_cap ^ 2 + (R : ℝ)⁻¹ * ∑ r, (2 * L_cap * tail r + 2 * tail r ^ 2) :=
    add_nonneg (sq_nonneg _) (mul_nonneg hRinv0 (Finset.sum_nonneg fun r _ => by
      nlinarith [htail r]))
  have hl0 : 0 ≤ L_cap + (R : ℝ)⁻¹ * ∑ r, tail r :=
    add_nonneg hcap (mul_nonneg hRinv0 (Finset.sum_nonneg fun r _ => htail r))
  have ht0 : 0 ≤ (max L_cap L_tgt) ^ 2
      + (R : ℝ)⁻¹ * ∑ r, (2 * max L_cap L_tgt * tail r + tail r ^ 2) :=
    add_nonneg (sq_nonneg _) (mul_nonneg hRinv0 (Finset.sum_nonneg fun r _ =>
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) (htail r)) (sq_nonneg _)))
  have htail0 : 0 ≤ (R : ℝ)⁻¹ * ∑ r, (badTailLinCoeff c L_tgt L_cap * tail r
      + badTailQuadCoeff c * tail r ^ 2) :=
    mul_nonneg hRinv0 (Finset.sum_nonneg fun r _ => add_nonneg
      (mul_nonneg (badTailLinCoeff_nonneg c hcap) (htail r))
      (mul_nonneg (badTailQuadCoeff_nonneg c) (sq_nonneg _)))
  have hc1 := mul_nonneg c.sync.coe_nonneg hs0
  have hc2 := mul_nonneg c.latency.coe_nonneg hl0
  have hc3 := mul_nonneg c.tracking.coe_nonneg ht0
  calc (c.sync : ℝ≥0∞) * w.syncCost plays n + c.latency * w.latencyCost plays n
        + c.tracking * w.trackingCost plays n
      ≤ (c.sync : ℝ≥0∞) * ENNReal.ofReal (L_cap ^ 2
          + (R : ℝ)⁻¹ * ∑ r, (2 * L_cap * tail r + 2 * tail r ^ 2))
        + c.latency * ENNReal.ofReal (L_cap + (R : ℝ)⁻¹ * ∑ r, tail r)
        + c.tracking * ENNReal.ofReal ((max L_cap L_tgt) ^ 2
            + (R : ℝ)⁻¹ * ∑ r, (2 * max L_cap L_tgt * tail r + tail r ^ 2)) := by
        gcongr
        · exact syncCost_le_of_tail hR hcap htail hbad
        · exact latencyCost_le_of_tail hR htail hbad hcap
        · exact trackingCost_le_of_tail hR hL_tgt htgt htail hbad
    _ = ENNReal.ofReal ((c.sync : ℝ) * (L_cap ^ 2
          + (R : ℝ)⁻¹ * ∑ r, (2 * L_cap * tail r + 2 * tail r ^ 2))
        + (c.latency : ℝ) * (L_cap + (R : ℝ)⁻¹ * ∑ r, tail r)
        + (c.tracking : ℝ) * ((max L_cap L_tgt) ^ 2
            + (R : ℝ)⁻¹ * ∑ r, (2 * max L_cap L_tgt * tail r + tail r ^ 2))) := by
        rw [hcoe c.sync, hcoe c.latency, hcoe c.tracking,
          ← ENNReal.ofReal_mul c.sync.coe_nonneg, ← ENNReal.ofReal_mul c.latency.coe_nonneg,
          ← ENNReal.ofReal_mul c.tracking.coe_nonneg, ← ENNReal.ofReal_add hc1 hc2,
          ← ENNReal.ofReal_add (add_nonneg hc1 hc2) hc3]
    _ = ENNReal.ofReal (badFrameCap c L_tgt L_cap) + badTailCost c L_tgt L_cap tail := by
        unfold badTailCost
        rw [← ENNReal.ofReal_add (badFrameCap_nonneg c L_tgt hcap) htail0]
        congr 1
        unfold badFrameCap badTailLinCoeff badTailQuadCoeff
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

/-- **Pathwise accrued cost with latency tails** (`coded_accruedCost_le_of_goodEvent_tail`).
Frames are muted (`Mute n`: no speaker plays), good (neither muted nor `Bad n`: every played
latency within `ε_nom` of `L r + δ r`) or bad (`Bad n`, not muted: every played latency of speaker
`r` in `[0, L_cap + tail r n]`). The accrued cost is at most the cost of the levels per second of
frames, plus `badFrameCap` per second of bad frames, plus the accrued `badTailCost` of the bad
frames' tails, plus what the output samples accrue. -/
theorem coded_accruedCost_le_of_goodEvent_tail {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    (hR : 0 < R) (c : Weights) {L_tgt ε_nom L_cap : ℝ} (L δ : Fin R → ℝ)
    (Mute Bad : ℕ → Prop) [DecidablePred Mute] [DecidablePred Bad]
    (hL_tgt : 0 ≤ L_tgt) (hlev : ∀ r, 0 ≤ L r + δ r) (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap)
    (htgt : ∀ n, w.target n = L_tgt)
    (hmute : ∀ n, Mute n → ∀ r, w.latency plays r n = none)
    (hgood : ∀ n, ¬ Mute n → ¬ Bad n →
      ∀ r l, w.latency plays r n = some l → |l - (L r + δ r)| ≤ ε_nom)
    (tail : Fin R → ℕ → ℝ) (htail : ∀ r n, 0 ≤ tail r n)
    (hbad : ∀ n, ¬ Mute n → Bad n →
      ∀ r l, w.latency plays r n = some l → 0 ≤ l ∧ l ≤ L_cap + tail r n)
    (T : Time) :
    w.accruedCost plays c T
      ≤ ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ r)
          + framePerturbConst c (fun r => L r + δ r) L_tgt ε_nom) * frameSpan w T
        + ENNReal.ofReal (badFrameCap c L_tgt L_cap)
            * w.accruedFrames (fun n => if Bad n then 1 else 0) T
        + w.accruedFrames
            (fun n => if Bad n then badTailCost c L_tgt L_cap (fun r => tail r n) else 0) T
        + outputAccrued w plays c T := by
  rw [accruedCost_eq]
  refine add_le_add ?_ le_rfl
  rw [← accruedFrames_const_mul, ← accruedFrames_const_mul, ← accruedFrames_const_mul,
    ← accruedFrames_add, ← accruedFrames_add, frameSpan, ← accruedFrames_const_mul,
    ← accruedFrames_const_mul, ← accruedFrames_add, ← accruedFrames_add]
  refine accruedFrames_mono w (fun n => ?_) T
  by_cases hm : Mute n
  · exact (le_of_eq (frameCost_eq_zero_of_muted c (hmute n hm))).trans zero_le
  by_cases hb : Bad n
  · simp only [hb, ↓reduceIte, mul_one]
    refine (frameCost_le_badFrameCap_add_tail hR c hL_tgt hcap (htgt n) (fun r => htail r n)
      (hbad n hm hb)).trans ?_
    rw [add_assoc]
    exact le_add_self
  · simp only [hb, ↓reduceIte, mul_one, mul_zero, add_zero]
    exact frameCost_le_at hR c hlev hε (htgt n) (hgood n hm hb)

/-- **The long-run cost from accrued bounds** (`cost_le_of_accrued_le`). If at every whole
horizon `N + 1` the accrued cost is at most `b (N + 1 + s)` plus `∑ k ∈ sK, a k · X k (N + 1)`,
with `b ≥ 0` and finite weights `a k`, and the averages `X k (N + 1) / (N + 1)` have limits
superior at most `U k`, then the long-run cost is at most `b + ∑ k ∈ sK, a k · U k`. -/
theorem cost_le_of_accrued_le {w : World H R} {plays : Fin R → ℕ → Option ℝ} {c : Weights}
    {b s : ℝ} (hb : 0 ≤ b) {K : Type*} (sK : Finset K) (a : K → ℝ≥0∞)
    (ha : ∀ k ∈ sK, a k ≠ ⊤) (X : K → ℕ → ℝ≥0∞) (U : K → ℝ≥0∞)
    (hU : ∀ k ∈ sK, limsup (fun N : ℕ => X k (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop ≤ U k)
    (hacc : ∀ N : ℕ, w.accruedCost plays c ((N + 1 : ℕ) : ℝ)
      ≤ ENNReal.ofReal b * ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + s)
        + ∑ k ∈ sK, a k * X k (N + 1)) :
    w.cost plays c ≤ ENNReal.ofReal b + ∑ k ∈ sK, a k * U k := by
  rw [cost_eq_limsup_nat]
  have hNpos : ∀ N : ℕ, (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := fun N => by positivity
  have hZ : ∀ N : ℕ, ENNReal.ofReal ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ≥0∞) := fun N =>
    ENNReal.ofReal_natCast _
  set F1 : ℕ → ℝ≥0∞ := fun N =>
    ENNReal.ofReal (b * ((((N + 1 : ℕ) : ℝ) + s) / ((N + 1 : ℕ) : ℝ))) with hF1
  have hbound : ∀ N : ℕ, w.accruedCost plays c ((N + 1 : ℕ) : ℝ)
        / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)
      ≤ F1 N + ∑ k ∈ sK, a k * (X k (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) := fun N => by
    calc w.accruedCost plays c ((N + 1 : ℕ) : ℝ) / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)
        ≤ (ENNReal.ofReal b * ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + s)
            + ∑ k ∈ sK, a k * X k (N + 1)) / ENNReal.ofReal ((N + 1 : ℕ) : ℝ) :=
          ENNReal.div_le_div_right (hacc N) _
      _ = F1 N + ∑ k ∈ sK, a k * (X k (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) := by
          rw [ENNReal.add_div, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_div_of_pos (hNpos N), mul_div_assoc, hZ]
          congr 1
          simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  have hlim1 : Tendsto F1 atTop (𝓝 (ENNReal.ofReal b)) := by
    refine ENNReal.tendsto_ofReal ?_
    have h0 : Tendsto (fun N : ℕ => s / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have heq : ∀ N : ℕ, (((N + 1 : ℕ) : ℝ) + s) / ((N + 1 : ℕ) : ℝ)
        = 1 + s / ((N + 1 : ℕ) : ℝ) := fun N => by
      field_simp [(hNpos N).ne']
    simp only [heq]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul b
  calc limsup (fun N : ℕ => w.accruedCost plays c ((N + 1 : ℕ) : ℝ)
          / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) atTop
      ≤ limsup (fun N => F1 N + ∑ k ∈ sK, a k * (X k (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞))) atTop :=
        limsup_le_limsup (Eventually.of_forall hbound)
    _ ≤ limsup F1 atTop
        + limsup (fun N => ∑ k ∈ sK, a k * (X k (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞))) atTop :=
        limsup_add_le_nat _ _
    _ ≤ ENNReal.ofReal b + ∑ k ∈ sK, a k * U k := by
        rw [hlim1.limsup_eq]
        refine add_le_add le_rfl ((limsup_finset_sum_le sK _).trans
          (Finset.sum_le_sum fun k hk => ?_))
        rw [ENNReal.limsup_const_mul_of_ne_top (ha k hk)]
        gcongr
        exact hU k hk

end BadFrameTail

/-! ## The ergodic cost with latency tails -/

section ErgodicTail

variable {H : Type} {R : ℕ} {Msg : Type}

/-- The per-second cost of good frames at the levels `L` shifted by the BLUE of the draw `d`
(`blueLevelCost`): `coupledObj` plus `framePerturbConst` at `L + blueShiftNeg`. -/
def blueLevelCost [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (L : Fin R → ℝ) (ε_nom : ℝ) (d : Draw H R) : ℝ :=
  coupledObj R c m.targetLatency (fun _ _ => 0) (fun r => L r + blueShiftNeg m f d r)
    + framePerturbConst c (fun r => L r + blueShiftNeg m f d r) m.targetLatency ε_nom

/-- `blueLevelCost` of the draw is an almost everywhere measurable function of the outcome. -/
theorem aemeasurable_ofReal_blueLevelCost [Fintype H] [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (c : Weights) (L : Fin R → ℝ) (ε_nom : ℝ) :
    AEMeasurable (fun ω => ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω))) P := by
  have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    measurable_edgeSplits.comp_aemeasurable hD.aemeasurable
  have hcont_δ : Continuous fun s : Edge H → ℝ =>
      fun r : Fin R => L r + -blueShift m f s (m.host r) :=
    continuous_pi fun r => continuous_const.add
      (((continuous_apply (m.host r)).comp (continuous_blueShift m f)).neg)
  have hcont_base : Continuous fun x : Fin R → ℝ =>
      coupledObj R c m.targetLatency (fun _ _ => 0) x := by
    unfold coupledObj Optimal.V2.varFin Optimal.V2.meanFin Optimal.V2.levelPenalty
    fun_prop
  have hcont_fp : Continuous fun x : Fin R → ℝ =>
      framePerturbConst c x m.targetLatency ε_nom := by
    unfold framePerturbConst framePerturb syncPerturb
    fun_prop
  exact (ENNReal.measurable_ofReal.comp
    ((hcont_base.add hcont_fp).comp hcont_δ).measurable).comp_aemeasurable hXsm

/-- Reassociation of the accrued terms: the level cost, the bad frames, their tails and the three
output terms. -/
theorem add_accrued_le_of_le {A A' B C O₁ O₂ O₃ : ℝ≥0∞} (h : A ≤ A') :
    A + B + C + (O₁ + O₂ + O₃) ≤ A' + (B + (1 * C + (O₁ + (O₂ + O₃)))) := by
  rw [one_mul]
  calc A + B + C + (O₁ + O₂ + O₃) = A + (B + (C + (O₁ + (O₂ + O₃)))) := by ring
    _ ≤ A' + (B + (C + (O₁ + (O₂ + O₃)))) := add_le_add_left h _

/-- **The ergodic cost bound with latency tails** (`coded_expectedCost_le_of_goodEvent_momentTail`).
The bound of `coded_expectedCost_le_of_goodEvent_hybrid` holds with `hbad` replaced by latencies
in `[0, L_cap + Tail ω r n]` on bad frames, for `Tail ≥ 0`, at the price of the rate `tailRate` of
the accrued `badTailCost` of the bad frames (`htailRate`). The tails need no uniform bound. -/
theorem coded_expectedCost_le_of_goodEvent_momentTail [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} {world : Ω → World H R} (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω))
    (σ : CodedSolution H R Msg) (lookahead : ℕ+) (hR : 0 < R)
    (hk : ∀ z : Edge H, 2 < m.edgeShape z) (c : Weights)
    (L : Fin R → ℝ) {ε_nom L_cap : ℝ} (hL : ∀ r, 0 ≤ L r) (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap)
    (hlev : ∀ᵐ ω ∂P, ∀ r, 0 ≤ L r + blueShiftNeg m f (D ω) r)
    (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)]
    (hgood : ∀ᵐ ω ∂P, ∀ n, Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        |l - (L r + blueShiftNeg m f (D ω) r)| ≤ ε_nom)
    (Tail : Ω → Fin R → ℕ → ℝ) (hTail0 : ∀ᵐ ω ∂P, ∀ r n, 0 ≤ Tail ω r n)
    (hbad_tail : ∀ᵐ ω ∂P, ∀ n, ¬ Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        0 ≤ l ∧ l ≤ L_cap + Tail ω r n)
    {badFrameRateBound tailRate R_lqr missRate discRate : ℝ≥0∞}
    (hbadRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => if Good ω n then 0 else 1) N)
      badFrameRateBound)
    (htailRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => if Good ω n then 0
        else badTailCost c m.targetLatency L_cap (fun r => Tail ω r n)) N) tailRate)
    (hroughRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs
        ((world ω).roughnessCost (σ.plays (world ω) lookahead)) N) R_lqr)
    (hmissRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs
        (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) N) missRate)
    (hdiscRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs
        (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) N) discRate) :
    σ.expectedCost P world lookahead c
      ≤ ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
        + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L)
        + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom)
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * badFrameRateBound
        + tailRate
        + ((c.roughness : ℝ≥0∞) * R_lqr + (c.missed : ℝ≥0∞) * missRate
            + (c.discontinuities : ℝ≥0∞) * discRate) := by
  have _ : IsProbabilityMeasure P := hD.prob
  obtain ⟨U_b, hU_b_m, hU_b_ae, hU_b_int⟩ := hbadRate.exists_ae_rate hD
  obtain ⟨U_t, hU_t_m, hU_t_ae, hU_t_int⟩ := htailRate.exists_ae_rate hD
  obtain ⟨U_r, hU_r_m, hU_r_ae, hU_r_int⟩ := hroughRate.exists_ae_rate hD
  obtain ⟨U_m, hU_m_m, hU_m_ae, hU_m_int⟩ := hmissRate.exists_ae_rate hD
  obtain ⟨U_d, hU_d_m, hU_d_ae, hU_d_int⟩ := hdiscRate.exists_ae_rate hD
  have hbp_m := aemeasurable_ofReal_blueLevelCost hD c L ε_nom
  -- the five accrued processes: bad frames, their tails, roughness, missed samples, jumps
  set a : Fin 5 → ℝ≥0∞ := ![ENNReal.ofReal (badFrameCap c m.targetLatency L_cap), 1,
    (c.roughness : ℝ≥0∞), (c.missed : ℝ≥0∞), (c.discontinuities : ℝ≥0∞)] with ha_def
  set U : Fin 5 → Ω → ℝ≥0∞ := ![U_b, U_t, U_r, U_m, U_d] with hU_def
  set rate : Fin 5 → ℝ≥0∞ := ![badFrameRateBound, tailRate, R_lqr, missRate, discRate]
    with hrate_def
  have ha : ∀ k ∈ (Finset.univ : Finset (Fin 5)), a k ≠ ⊤ := by
    intro k _
    fin_cases k <;> simp [a, ENNReal.ofReal_ne_top]
  have hU : ∀ k, AEMeasurable (U k) P ∧ ∫⁻ ω, U k ω ∂P ≤ rate k := by
    intro k
    fin_cases k
    · exact ⟨hU_b_m, hU_b_int⟩
    · exact ⟨hU_t_m, hU_t_int⟩
    · exact ⟨hU_r_m, hU_r_int⟩
    · exact ⟨hU_m_m, hU_m_int⟩
    · exact ⟨hU_d_m, hU_d_int⟩
  have hpath : ∀ᵐ ω ∂P, σ.cost (world ω) lookahead c
      ≤ ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω)) + ∑ k, a k * U k ω := by
    filter_upwards [streaming_ae_frameSpan_le hD hB, hlev, hgood, hbad_tail, hTail0, hU_b_ae,
      hU_t_ae, hU_r_ae, hU_m_ae, hU_d_ae] with ω hspω hlevω hgoodω hbadω htω hUb hUt hUr hUm hUd
    have hbp0 : 0 ≤ blueLevelCost m f c L ε_nom (D ω) :=
      add_nonneg (coupledObj_zero_nonneg c m.targetLatency _ hlevω)
        (framePerturbConst_nonneg c _ m.targetLatency hε)
    unfold CodedSolution.cost
    refine cost_le_of_accrued_le (s := spanSlack m f) hbp0 Finset.univ a ha
      (![fun N => (world ω).accruedFrames (fun n => if Good ω n then 0 else 1) N,
        fun N => (world ω).accruedFrames (fun n => if Good ω n then 0
          else badTailCost c m.targetLatency L_cap (fun r => Tail ω r n)) N,
        fun N => (world ω).accruedOutputs
          ((world ω).roughnessCost (σ.plays (world ω) lookahead)) N,
        fun N => (world ω).accruedOutputs
          (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) N,
        fun N => (world ω).accruedOutputs
          (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) N] :
        Fin 5 → ℕ → ℝ≥0∞) _ (fun k _ => ?_) (fun N => ?_)
    · fin_cases k
      · exact hUb
      · exact hUt
      · exact hUr
      · exact hUm
      · exact hUd
    · have hacc := coded_accruedCost_le_of_goodEvent_tail hR c L (blueShiftNeg m f (D ω))
        (fun _ => False) (fun n => ¬ Good ω n) m.targetLatency_nonneg hlevω hε hcap
        (hB ω).target_eq (fun _ h => h.elim) (fun n _ hn => hgoodω n (not_not.1 hn))
        (fun r n => Tail ω r n) htω (fun n _ hn => hbadω n hn) ((N + 1 : ℕ) : ℝ)
      simp only [ite_not] at hacc
      refine hacc.trans ?_
      simp only [ha_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      unfold outputAccrued
      exact add_accrued_le_of_le (mul_le_mul' le_rfl (hspω _ (Nat.cast_nonneg _)))
  unfold CodedSolution.expectedCost
  calc ∫⁻ ω, σ.cost (world ω) lookahead c ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω)) + ∑ k, a k * U k ω) ∂P :=
        lintegral_mono_ae hpath
    _ = ∫⁻ ω, ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω)) ∂P
          + ∑ k, a k * ∫⁻ ω, U k ω ∂P := by
        rw [lintegral_add_left' hbp_m, lintegral_finsetSum' _ fun k _ => (hU k).1.const_mul _]
        congr 1
        exact Finset.sum_congr rfl fun k hk => lintegral_const_mul' _ _ (ha k hk)
    _ ≤ (ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
          + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L)
          + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom)) + ∑ k, a k * rate k := by
        refine add_le_add (lintegral_base_add_perturb_blueShiftNeg_le hD hR hk c L hL hε hlev)
          (Finset.sum_le_sum fun k _ => ?_)
        gcongr
        exact (hU k).2
    _ = _ := by
        simp only [ha_def, hrate_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
          Matrix.cons_val_succ, add_zero, one_mul]
        ring

end ErgodicTail

/-! ## The Poisson-restart cost with latency tails -/

section RestartTail

variable {H : Type} {R : ℕ} {Msg : Type}

/-- The bound of a frame accrual up to `t` by frame indices (`frameIndexSum`):
`∑ n < captureIndexCap m f t, (exp m.clockTolerance / m.rate) · Y n`. -/
def frameIndexSum (m : Told H R) (f : Member m) (t : Time) (Y : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (captureIndexCap m f t),
    ENNReal.ofReal (Real.exp m.clockTolerance / m.rate) * Y n

/-- **Frame accrual by frame indices** (`accruedFrames_le_frameIndexSum`): in a world built from a
shaped draw, if the frames captured before `t` have indices below `captureIndexCap m f t` and
their costs `cost n` are at most `Y n`, the frame cost accrued by `t` is at most
`frameIndexSum m f t Y`. -/
theorem accruedFrames_le_frameIndexSum {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hB : Builds m f d w) (hd : d.Shaped f) {t : Time}
    (hcap : ∀ n, w.source.capture n < t → n < captureIndexCap m f t)
    {cost Y : ℕ → ℝ≥0∞} (hY : ∀ n, w.source.capture n < t → cost n ≤ Y n) :
    w.accruedFrames cost t ≤ frameIndexSum m f t Y := by
  unfold World.accruedFrames frameIndexSum
  rw [tsum_eq_sum fun n hn => ite_eq_right fun hlt => hn (Finset.mem_range.mpr (hcap n hlt))]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hlt : w.source.capture n < t
  · rw [ite_eq_left hlt, mul_comm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (streaming_capture_step_le hB hd n)) (hY n hlt)
  · rw [ite_eq_right hlt]
    exact zero_le

/-- `frameIndexSum` of almost everywhere measurable terms is almost everywhere measurable. -/
theorem aemeasurable_frameIndexSum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (m : Told H R) (f : Member m) (t : Time) {Y : ℕ → Ω → ℝ≥0∞}
    (hYm : ∀ n, AEMeasurable (Y n) P) :
    AEMeasurable (fun ω => frameIndexSum m f t (fun n => Y n ω)) P :=
  Finset.aemeasurable_fun_sum _ fun n _ => (hYm n).const_mul _

/-- **Expected frame accrual from per-frame expectations** (`lintegral_frameIndexSum_le`): if
every `Y n` has expectation at most `q`, then `frameIndexSum m f t Y` has expectation at most
`(exp (2 κ₀) t + exp (2 κ₀) captureZeroBound m f + exp κ₀ / m.rate) q`, where
`κ₀ = m.clockTolerance`. -/
theorem lintegral_frameIndexSum_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (m : Told H R) (f : Member m) {Y : ℕ → Ω → ℝ≥0∞} (hYm : ∀ n, AEMeasurable (Y n) P)
    {q : ℝ≥0∞} (hq : ∀ n, ∫⁻ ω, Y n ω ∂P ≤ q) {t : Time} (ht : 0 ≤ t) :
    ∫⁻ ω, frameIndexSum m f t (fun n => Y n ω) ∂P
      ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * t
          + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
            + Real.exp m.clockTolerance / m.rate)) * q := by
  unfold frameIndexSum
  rw [lintegral_finsetSum' _ fun n _ => (hYm n).const_mul _]
  calc ∑ n ∈ Finset.range (captureIndexCap m f t),
        ∫⁻ ω, ENNReal.ofReal (Real.exp m.clockTolerance / m.rate) * Y n ω ∂P
      = ∑ n ∈ Finset.range (captureIndexCap m f t),
          ENNReal.ofReal (Real.exp m.clockTolerance / m.rate) * ∫⁻ ω, Y n ω ∂P :=
        Finset.sum_congr rfl fun n _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑ _n ∈ Finset.range (captureIndexCap m f t),
          ENNReal.ofReal (Real.exp m.clockTolerance / m.rate) * q :=
        Finset.sum_le_sum fun n _ => by
          gcongr
          exact hq n
    _ = ((captureIndexCap m f t : ℝ≥0∞) * ENNReal.ofReal (Real.exp m.clockTolerance / m.rate))
          * q := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (captureIndexCap_mul_step_le m f ht)

/-- The weighted cost of output sample `k` of speaker `r` (`outputSampleCost`): roughness, a missed
sample and a discontinuity, with the weights of `c`. -/
def outputSampleCost [DecidableEq H] (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  (c.roughness : ℝ≥0∞) * w.roughnessCost plays r k
    + (c.missed : ℝ≥0∞) * (missedAt (plays r) k : ℝ≥0∞)
    + (c.discontinuities : ℝ≥0∞) * (discontinuityAt (plays r) k : ℝ≥0∞)

/-- What the output samples accrue, as one accrual of `outputSampleCost`. -/
theorem outputAccrued_eq_accruedOutputs [DecidableEq H] (w : World H R)
    (plays : Fin R → ℕ → Option ℝ) (c : Weights) (t : Time) :
    outputAccrued w plays c t = w.accruedOutputs (outputSampleCost w plays c) t := by
  unfold outputAccrued World.accruedOutputs outputSampleCost
  have hdist : ∀ (a : ℝ≥0∞) (g : Fin R → ℕ → ℝ≥0∞),
      a * ((R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if (w.speaker r).out k < t then g r k else 0)
        = (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if (w.speaker r).out k < t then a * g r k else 0 :=
    fun a g => by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← ENNReal.tsum_mul_left]
      congr 1
      funext k
      split_ifs <;> simp
  rw [hdist, hdist, hdist, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← tsum_add, ← tsum_add]
  congr 1
  funext k
  split_ifs <;> simp

/-- An output sample of a speaker that mutes it costs at most `c.missed + c.discontinuities`. -/
theorem outputSampleCost_le_of_none [DecidableEq H] {w : World H R}
    {plays : Fin R → ℕ → Option ℝ} (c : Weights) {r : Fin R} {k : ℕ} (hnone : plays r k = none) :
    outputSampleCost w plays c r k ≤ (c.missed : ℝ≥0∞) + (c.discontinuities : ℝ≥0∞) := by
  have hrough0 : w.roughnessCost plays r k = 0 := by
    unfold World.roughnessCost World.speed
    simp [hnone]
  have hmiss1 : missedAt (plays r) k = 1 := missedAt_none _ hnone
  have hdisc0 : discontinuityAt (plays r) k = 0 := by
    unfold discontinuityAt
    simp [hnone]
  unfold outputSampleCost
  rw [hrough0, hmiss1, hdisc0]
  simp

/-- **Pathwise cost with latency tails and a muted warmup** (`ae_accruedCost_le_momentTail`):
almost surely, the cost accrued by `t ≥ 0` is at most the BLUE level cost per second of frames,
plus `badFrameCap` times `frameIndexSum` of the indicators of the events `E_bad n` that cover the
bad frames, plus `frameIndexSum` of the dominators `T_dom n` of their tail costs, plus what the
output samples accrue. -/
theorem ae_accruedCost_le_momentTail [Fintype H] [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (σ : CodedSolution H R Msg) (lookahead : ℕ+) (hR : 0 < R) (c : Weights)
    (L : Fin R → ℝ) {ε_nom L_cap T_warm : ℝ} (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap)
    (hlev : ∀ᵐ ω ∂P, ∀ r, 0 ≤ L r + blueShiftNeg m f (D ω) r)
    (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)]
    (hmute_frame : ∀ᵐ ω ∂P, ∀ n, (world ω).source.capture n < T_warm →
      ∀ r, (world ω).latency (σ.plays (world ω) lookahead) r n = none)
    (hgood : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        |l - (L r + blueShiftNeg m f (D ω) r)| ≤ ε_nom)
    (Tail : Ω → Fin R → ℕ → ℝ) (hTail0 : ∀ᵐ ω ∂P, ∀ r n, 0 ≤ Tail ω r n)
    (hbad_tail : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        0 ≤ l ∧ l ≤ L_cap + Tail ω r n)
    (E_bad : ℕ → Set Ω)
    (hE_bad_cov : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n →
      ω ∈ E_bad n)
    (T_dom : ℕ → Ω → ℝ≥0∞)
    (hT_dom : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n →
      badTailCost c m.targetLatency L_cap (fun r => Tail ω r n) ≤ T_dom n ω)
    {t : Time} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, (world ω).accruedCost (σ.plays (world ω) lookahead) c t
      ≤ ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω)) * ENNReal.ofReal (t + spanSlack m f)
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
          * frameIndexSum m f t (fun n => (E_bad n).indicator (fun _ => (1 : ℝ≥0∞)) ω)
        + frameIndexSum m f t (fun n => T_dom n ω)
        + (world ω).accruedOutputs (outputSampleCost (world ω) (σ.plays (world ω) lookahead) c)
          t := by
  filter_upwards [streaming_ae_frameSpan_le hD hB, streaming_ae_capture_lt_imp_lt hD hB, hlev,
    hmute_frame, hgood, hbad_tail, hTail0, hE_bad_cov, hT_dom]
    with ω hspω hcapω hlevω hmω hgoodω hbadω htω hcovω hTω
  have hacc := coded_accruedCost_le_of_goodEvent_tail hR c L (blueShiftNeg m f (D ω))
    (fun n => (world ω).source.capture n < T_warm)
    (fun n => T_warm ≤ (world ω).source.capture n ∧ ¬ Good ω n)
    m.targetLatency_nonneg hlevω hε hcap (hB ω).target_eq hmω
    (fun n hn hnb => hgoodω n (not_lt.1 hn) (by
      by_contra hg
      exact hnb ⟨not_lt.1 hn, hg⟩))
    (fun r n => Tail ω r n) htω (fun n _ hb => hbadω n hb.1 hb.2) t
  rw [outputAccrued_eq_accruedOutputs] at hacc
  refine hacc.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl)
  · exact mul_le_mul' le_rfl (hspω t ht)
  · refine mul_le_mul' le_rfl (accruedFrames_le_frameIndexSum (hB ω) (hD.shaped ω) (hcapω t)
      fun n _ => ?_)
    by_cases hb : T_warm ≤ (world ω).source.capture n ∧ ¬ Good ω n
    · rw [ite_eq_left hb, Set.indicator_of_mem (hcovω n hb.1 hb.2)]
    · rw [ite_eq_right hb]
      exact zero_le
  · refine accruedFrames_le_frameIndexSum (hB ω) (hD.shaped ω) (hcapω t) fun n _ => ?_
    by_cases hb : T_warm ≤ (world ω).source.capture n ∧ ¬ Good ω n
    · rw [ite_eq_left hb]
      exact hTω n hb.1 hb.2
    · rw [ite_eq_right hb]
      exact zero_le

/-- **The Poisson-restart cost with latency tails** (`coded_restartExpectedCost_le_of_goodEvent_
momentTail`). The bound of `coded_restartExpectedCost_le_of_goodEvent_mutedWarmup` holds with its
`hbad` replaced by latencies in `[0, L_cap + Tail ω r n]` on the bad frames after the warmup, for
`Tail ≥ 0`, when the tail costs `badTailCost` of those frames are dominated by almost everywhere
measurable `T_dom n` of expectation at most `q_tail`: the steady rate gains
`exp (2 m.clockTolerance) q_tail` and the transient gains
`(exp (2 m.clockTolerance) captureZeroBound m f + exp m.clockTolerance / m.rate) q_tail`. -/
theorem coded_restartExpectedCost_le_of_goodEvent_momentTail
    [Fintype H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace Msg] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {σ : CodedSolution H R Msg} (hσ : CodedMeasurableSolution σ)
    (lookahead : ℕ+) (hR : 0 < R) (hk : ∀ z : Edge H, 2 < m.edgeShape z)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (c : Weights) {lam : ℝ} (hlam : 0 < lam)
    (L : Fin R → ℝ) {ε_nom L_cap T_warm : ℝ}
    (hL : ∀ r, 0 ≤ L r) (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap)
    (hlev : ∀ᵐ ω ∂P, ∀ r, 0 ≤ L r + blueShiftNeg m f (D ω) r)
    (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)]
    (hmute_frame : ∀ᵐ ω ∂P, ∀ n, (world ω).source.capture n < T_warm →
      ∀ r, (world ω).latency (σ.plays (world ω) lookahead) r n = none)
    (hmute_out : ∀ᵐ ω ∂P, ∀ r k, ((world ω).speaker r).out k < T_warm →
      σ.plays (world ω) lookahead r k = none)
    (hgood : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        |l - (L r + blueShiftNeg m f (D ω) r)| ≤ ε_nom)
    (Tail : Ω → Fin R → ℕ → ℝ) (hTail0 : ∀ᵐ ω ∂P, ∀ r n, 0 ≤ Tail ω r n)
    (hbad_tail : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        0 ≤ l ∧ l ≤ L_cap + Tail ω r n)
    (E_bad : ℕ → Set Ω) (hE_bad_m : ∀ n, MeasurableSet (E_bad n))
    (hE_bad_cov : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n →
      ω ∈ E_bad n)
    {p_bad : ℝ≥0∞} (hE_bad_p : ∀ n, P (E_bad n) ≤ p_bad)
    (T_dom : ℕ → Ω → ℝ≥0∞) (hT_dom_m : ∀ n, AEMeasurable (T_dom n) P)
    (hT_dom : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n →
      badTailCost c m.targetLatency L_cap (fun r => Tail ω r n) ≤ T_dom n ω)
    {q_tail : ℝ≥0∞} (hT_dom_b : ∀ n, ∫⁻ ω, T_dom n ω ∂P ≤ q_tail)
    (S_out : Fin R → ℕ → Ω → ℝ≥0∞) (hSm : ∀ r k, AEMeasurable (S_out r k) P)
    (hSdom : ∀ᵐ ω ∂P, ∀ r k, T_warm ≤ ((world ω).speaker r).out k →
      (c.roughness : ℝ≥0∞) * (world ω).roughnessCost (σ.plays (world ω) lookahead) r k
        + (c.missed : ℝ≥0∞) * (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
        + (c.discontinuities : ℝ≥0∞)
          * (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞) ≤ S_out r k ω)
    {q_steady : ℝ≥0∞} (hSb : ∀ r k, ∫⁻ ω, S_out r k ω ∂P ≤ q_steady) :
    let C_base : ℝ≥0∞ :=
      ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
        + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L)
        + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom)
    let C_steady : ℝ≥0∞ :=
      C_base
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
            * Real.exp (2 * m.clockTolerance)) * p_bad
        + ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * q_tail
        + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q_steady
    let C_trans : ℝ≥0∞ :=
      C_base * ENNReal.ofReal (spanSlack m f)
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
            * (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
              + Real.exp m.clockTolerance / m.rate)) * p_bad
        + ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
              + Real.exp m.clockTolerance / m.rate) * q_tail
        + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞))
            * ((c.missed : ℝ≥0∞) + (c.discontinuities : ℝ≥0∞))
        + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
            (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) * q_steady
    codedRestartExpectedCost lam hlam P world σ lookahead c
        ≤ C_steady + ENNReal.ofReal lam * C_trans
      ∧ ENNReal.ofReal lam
          * ∫⁻ t, (∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P)
              ∂(expSessionMeasure lam)
        ≤ C_steady + ENNReal.ofReal lam * C_trans := by
  intro C_base C_steady C_trans
  have _ : IsProbabilityMeasure P := hD.prob
  suffices hrate : ∀ t > 0, ∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P
      ≤ C_steady * ENNReal.ofReal t + C_trans from
    ⟨coded_restartExpectedCost_le_of_marginal_rate hD hB hσ lookahead c hex hlam hrate,
      lintegral_expSessionMeasure_le_of_marginal_rate hlam hrate⟩
  intro t ht
  have hWdom : ∀ᵐ ω ∂P, ∀ r k, ((world ω).speaker r).out k < T_warm →
      outputSampleCost (world ω) (σ.plays (world ω) lookahead) c r k
        ≤ (c.missed : ℝ≥0∞) + (c.discontinuities : ℝ≥0∞) := by
    filter_upwards [hmute_out] with ω hm r k hkt
    exact outputSampleCost_le_of_none c (hm r k hkt)
  have hpath := ae_accruedCost_le_momentTail hD hB σ lookahead hR c L hε hcap hlev Good
    hmute_frame hgood Tail hTail0 hbad_tail E_bad hE_bad_cov T_dom hT_dom ht.le
  have hind_m : ∀ n, AEMeasurable ((E_bad n).indicator (fun _ => (1 : ℝ≥0∞))) P := fun n =>
    (measurable_const.indicator (hE_bad_m n)).aemeasurable
  have hm1 : AEMeasurable (fun ω => ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω))
      * ENNReal.ofReal (t + spanSlack m f)) P :=
    (aemeasurable_ofReal_blueLevelCost hD c L ε_nom).mul_const _
  have hm2 : AEMeasurable (fun ω => ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω))
      * ENNReal.ofReal (t + spanSlack m f)
      + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
        * frameIndexSum m f t (fun n => (E_bad n).indicator (fun _ => (1 : ℝ≥0∞)) ω)) P :=
    hm1.add ((aemeasurable_frameIndexSum m f t hind_m).const_mul _)
  have hm3 : AEMeasurable (fun ω => ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω))
      * ENNReal.ofReal (t + spanSlack m f)
      + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
        * frameIndexSum m f t (fun n => (E_bad n).indicator (fun _ => (1 : ℝ≥0∞)) ω)
      + frameIndexSum m f t (fun n => T_dom n ω)) P :=
    hm2.add (aemeasurable_frameIndexSum m f t hT_dom_m)
  have hI1 : ∫⁻ ω, ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω))
        * ENNReal.ofReal (t + spanSlack m f) ∂P
      ≤ C_base * ENNReal.ofReal t + C_base * ENNReal.ofReal (spanSlack m f) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_add ht.le (spanSlack_nonneg m f), mul_add]
    have hb := lintegral_base_add_perturb_blueShiftNeg_le hD hR hk c L hL hε hlev
    exact add_le_add (mul_le_mul_left hb _) (mul_le_mul_left hb _)
  have hK0 : 0 ≤ Real.exp (2 * m.clockTolerance) * captureZeroBound m f
      + Real.exp m.clockTolerance / m.rate :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (captureZeroBound_nonneg m f))
      (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
  have hlin : ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * t
        + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
          + Real.exp m.clockTolerance / m.rate))
      = ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal t
        + ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
          + Real.exp m.clockTolerance / m.rate) := by
    rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le ht.le) hK0,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hI2 := lintegral_frameIndexSum_le m f hind_m (q := p_bad)
    (fun n => by rw [lintegral_indicator_const (hE_bad_m n), one_mul]; exact hE_bad_p n) ht.le
  have hI3 := lintegral_frameIndexSum_le m f hT_dom_m hT_dom_b ht.le
  have hI4 := lintegral_accruedOutputs_le_of_marginal hD hB hR
    (fun ω => outputSampleCost (world ω) (σ.plays (world ω) lookahead) c)
    (fun _ _ _ => (c.missed : ℝ≥0∞) + (c.discontinuities : ℝ≥0∞)) S_out
    (fun _ _ => aemeasurable_const) hSm hWdom hSdom
    (fun _ _ => by rw [lintegral_const, measure_univ, mul_one]) hSb ht.le
  rw [hlin] at hI2 hI3
  have hbc0 := badFrameCap_nonneg c m.targetLatency hcap
  calc ∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω))
            * ENNReal.ofReal (t + spanSlack m f)
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
            * frameIndexSum m f t (fun n => (E_bad n).indicator (fun _ => (1 : ℝ≥0∞)) ω)
          + frameIndexSum m f t (fun n => T_dom n ω)
          + (world ω).accruedOutputs
              (outputSampleCost (world ω) (σ.plays (world ω) lookahead) c) t) ∂P :=
        lintegral_mono_ae hpath
    _ = ∫⁻ ω, ENNReal.ofReal (blueLevelCost m f c L ε_nom (D ω))
            * ENNReal.ofReal (t + spanSlack m f) ∂P
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
            * ∫⁻ ω, frameIndexSum m f t
                (fun n => (E_bad n).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P
          + ∫⁻ ω, frameIndexSum m f t (fun n => T_dom n ω) ∂P
          + ∫⁻ ω, (world ω).accruedOutputs
              (outputSampleCost (world ω) (σ.plays (world ω) lookahead) c) t ∂P := by
        rw [lintegral_add_left' hm3, lintegral_add_left' hm2, lintegral_add_left' hm1,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (C_base * ENNReal.ofReal t + C_base * ENNReal.ofReal (spanSlack m f))
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
            * ((ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal t
              + ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
                + Real.exp m.clockTolerance / m.rate)) * p_bad)
          + (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal t
              + ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
                + Real.exp m.clockTolerance / m.rate)) * q_tail
          + (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q_steady * ENNReal.ofReal t
            + (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞))
                * ((c.missed : ℝ≥0∞) + (c.discontinuities : ℝ≥0∞))
              + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
                  (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) * q_steady)) := by
        gcongr
    _ = C_steady * ENNReal.ofReal t + C_trans := by
        simp only [C_steady, C_trans]
        rw [ENNReal.ofReal_mul hbc0, ENNReal.ofReal_mul hbc0]
        ring

end RestartTail

/-! ## Device timestamp filters for every device, with zero report error allowed -/

section DeviceFilters

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The tail of a centered normal law of standard deviation `σ` beyond `E` (`gaussTail`):
`2 exp (-E² / (2 σ²))` for `σ ≠ 0`, and `0` for `σ = 0`, where the law is the point mass at
zero. -/
def gaussTail (σ E : ℝ) : ℝ := if σ = 0 then 0 else 2 * Real.exp (-E ^ 2 / (2 * σ ^ 2))

/-- `gaussTail` is nonnegative. -/
theorem gaussTail_nonneg (σ E : ℝ) : 0 ≤ gaussTail σ E := by
  unfold gaussTail
  split_ifs
  · exact le_rfl
  · positivity

/-- **The tail of a centered normal law, zero variance included**
(`gaussianReal_abs_gt_le_gaussTail`): under the normal law of mean zero and variance `σ²`, the
event `E < |x|` has probability at most `gaussTail σ E`, for every `E ≥ 0`. -/
theorem gaussianReal_abs_gt_le_gaussTail (σ : ℝ) {E : ℝ} (hE : 0 ≤ E) :
    gaussianReal 0 (σ ^ 2).toNNReal {x | E < |x|} ≤ ENNReal.ofReal (gaussTail σ E) := by
  unfold gaussTail
  split_ifs with hσ
  · subst hσ
    have h0 : ((0 : ℝ) ^ 2).toNNReal = 0 := by simp
    rw [h0, gaussianReal_zero_var, Measure.dirac_apply' _
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    have hn : (0 : ℝ) ∉ {x : ℝ | E < |x|} := fun h => by
      have h' : E < |(0 : ℝ)| := h
      rw [abs_zero] at h'
      linarith
    rw [Set.indicator_of_notMem hn, ENNReal.ofReal_zero]
  · have h := gaussianReal_abs_gt_le (σ ^ 2).toNNReal hE
    rwa [Real.coe_toNNReal _ (sq_nonneg _)] at h

/-- **The report error at a time fixed by the clocks, zero size included**
(`measure_reportError_clockTime_gt_le_gaussTail`): the bound of
`measure_reportError_clockTime_gt_le` with `gaussTail (reportSize x) E`, which is `0` for a device
without report error. -/
theorem measure_reportError_clockTime_gt_le_gaussTail [Countable H] (hD : Prior m f P D)
    (x : Option (Fin R)) {τ : Draw H R → ℝ} (hτ : Measurable τ)
    (hτc : ∀ d, τ (clockDraw (drawClocks d)) = τ d) {T : Ω → ℝ}
    (hT : ∀ᵐ ω ∂P, T ω = τ (D ω)) {E : ℝ} (hE : 0 ≤ E) :
    P {ω | E < |(D ω).reportError x (T ω)|}
      ≤ ENNReal.ofReal (gaussTail (f.reportSize x) E) := by
  have hP := hD.prob
  have hDm := hD.aemeasurable
  have hind := indepFun_clockTime_reportError hD hDm.measurable_mk hDm.ae_eq_mk x hτ hτc
  have hcont : ∀ᵐ ω ∂P, Continuous ((hDm.mk D ω).reportError x) :=
    hDm.ae_eq_mk.mono fun ω h => by
      rw [← h]
      exact hD.reportError_continuous ω x
  have htail : ∀ s, P {ω | E < |(hDm.mk D ω).reportError x s|}
      ≤ ENNReal.ofReal (gaussTail (f.reportSize x) E) := fun s => by
    have hlaw := hasLaw_reportError hD x s
    have hs : MeasurableSet {y : ℝ | E < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have h1 : P {ω | E < |(hDm.mk D ω).reportError x s|}
        ≤ P {ω | E < |(D ω).reportError x s|} := by
      refine measure_mono_ae ?_
      filter_upwards [hDm.ae_eq_mk] with ω h hω
      show E < |(D ω).reportError x s|
      rw [h]
      exact hω
    refine h1.trans ?_
    calc P {ω | E < |(D ω).reportError x s|}
        = P ((fun ω => (D ω).reportError x s) ⁻¹' {y | E < |y|}) := rfl
      _ = gaussianReal 0 (f.reportSize x ^ 2).toNNReal {y | E < |y|} := by
          rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hs]
      _ ≤ _ := gaussianReal_abs_gt_le_gaussTail _ hE
  refine (measure_mono_ae ?_).trans
    (measure_lt_abs_eval_le_of_indepFun (hτ.comp hDm.measurable_mk) hind hcont htail)
  filter_upwards [hT, hDm.ae_eq_mk] with ω h1 h2 hω
  show E < |(hDm.mk D ω).reportError x (τ (hDm.mk D ω))|
  rw [← h2, ← h1]
  exact hω

/-- Some block of the capture window has a report error above `E ≥ 0` with probability at most
`M gaussTail (reportSize none) E`. -/
theorem measure_capture_reportError_window_gt_le_gaussTail [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (b₀ M : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    P (⋃ j : Fin M, {ω | E < |(D ω).reportError none
        ((Wd ω).source.capture ((Wd ω).source.first (b₀ + j)))|})
      ≤ M * ENNReal.ofReal (gaussTail (f.reportSize none) E) := by
  refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum (g := fun _ =>
    ENNReal.ofReal (gaussTail (f.reportSize none) E)) fun j _ => ?_).trans_eq ?_)
  · refine measure_reportError_clockTime_gt_le_gaussTail hD none
      (τ := fun d => d.captureAtM f ((b₀ + j) * m.devBlockSize none))
      (measurable_captureAtM f _) (fun d => captureAtM_clockDraw d _) ?_ hE
    filter_upwards [hD.ae_regular] with ω hreg
    rw [(hW ω).capture_first, capture_eq_captureAtM_of_devices (hW ω) hreg]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Some block of the playback window of speaker `r` has a report error above `E ≥ 0` with
probability at most `M gaussTail (reportSize (some (m.device r))) E`. -/
theorem measure_speaker_reportError_window_gt_le_gaussTail [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω)) (r : Fin R)
    (b₀ M : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    P (⋃ j : Fin M, {ω | E < |(D ω).reportError (some (m.device r))
        (((Wd ω).speaker r).out (((Wd ω).speaker r).first (b₀ + j)))|})
      ≤ M * ENNReal.ofReal (gaussTail (f.reportSize (some (m.device r))) E) := by
  refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum (g := fun _ =>
    ENNReal.ofReal (gaussTail (f.reportSize (some (m.device r))) E)) fun j _ => ?_).trans_eq ?_)
  · refine measure_reportError_clockTime_gt_le_gaussTail hD (some (m.device r))
      (τ := fun d => d.outAtM f r ((b₀ + j) * m.devBlockSize (some (m.device r))))
      (measurable_outAtM f r _) (fun d => outAtM_clockDraw d r _) ?_ hE
    filter_upwards [hD.ae_regular] with ω hreg
    rw [(hW ω).speaker_first, out_eq_outAtM_of_devices (hW ω) hreg]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The capture timestamp filter misses (`captureFilterMiss`): the median of the residuals of the
`M` capture blocks from `b₀` lies farther than `E + q / 2 + 2 κ deviceSpan m none M` from the
sender's clock reading at the capture of block `b₀`, where `q` is the quantisation step and
`κ = exp m.clockTolerance - 1`. -/
def captureFilterMiss (m : Told H R) (w : World H R) (b₀ M : ℕ) (E : ℝ) : Prop :=
  E + m.reportQuantum none / 2 + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m none M
    < |medianResidualEst (List.ofFn (captureWindow w b₀ M))
      - (w.clock w.sender).read (w.source.capture (w.source.first b₀))|

/-- The playback timestamp filter of speaker `r` misses (`speakerFilterMiss`): the bound of
`captureFilterMiss` for the speaker's device and its host's clock when block `b₀` leaves. -/
def speakerFilterMiss (m : Told H R) (w : World H R) (r : Fin R) (b₀ M : ℕ) (E : ℝ) : Prop :=
  E + m.reportQuantum (some (m.device r)) / 2
      + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) M
    < |medianResidualEst (List.ofFn (speakerWindow w r b₀ M))
      - (w.clock (w.host r)).read ((w.speaker r).out ((w.speaker r).first b₀))|

/-- The failure bound of the timestamp filter of device `x` over windows of `M` blocks
(`deviceFilterTail`): `M gaussTail (reportSize x) E + C(M, M - M / 2) p ^ (M - M / 2)`, for the
member's outlier rate `p` of the device. -/
def deviceFilterTail (f : Member m) (x : Option (Fin R)) (M : ℕ) (E : ℝ) : ℝ≥0∞ :=
  M * ENNReal.ofReal (gaussTail (f.reportSize x) E)
    + ENNReal.ofReal (M.choose (M - M / 2) * f.reportOutlierRate x ^ (M - M / 2))

/-- **The capture filter fails rarely, for every report-error size**
(`streaming_capture_deviceFilter_fail_le_gaussTail`): when `f.pauseReportBias none = 0` and
`κ = exp m.clockTolerance - 1 < 1`, the capture filter misses with probability at most
`deviceFilterTail f none M E`. -/
theorem streaming_capture_deviceFilter_fail_le_gaussTail [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (hbias : f.pauseReportBias none = 0)
    (b₀ M : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    P {ω | captureFilterMiss m (Wd ω) b₀ M E} ≤ deviceFilterTail f none M E := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (measure_capture_reportError_window_gt_le_gaussTail hD hW b₀ M hE)
    (measure_window_outliers_ge_le_rate hD none b₀ M (M - M / 2))))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have herr : ∀ j : Fin M, |(D ω).reportError none
      ((Wd ω).source.capture ((Wd ω).source.first (b₀ + j)))| ≤ E := fun j => by
    by_contra hj
    exact h1 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hj⟩)
  have hcard : 2 * (Finset.univ.filter fun j : Fin M =>
      (D ω).reportOutlier none (b₀ + j) ≠ 0).card < M := by
    have h2' : ¬ (M - M / 2 ≤ (Finset.univ.filter fun j : Fin M =>
        (D ω).reportOutlier none (b₀ + j) ≠ 0).card) := h2
    omega
  exact absurd (capture_medianResidualEst_error_le_of_bias_zero (hW ω) (hD.shaped ω) b₀ M herr
    (fun j => abs_capture_sub_le_of_devices (hW ω) (hD.shaped ω) hκ b₀ M j) hbias hcard)
    (not_le.2 hω)

/-- **The capture filter with arbitrary pause bias, for every report-error size**
(`streaming_capture_deviceFilter_fail_le_gaussTail_of_pauseBound`): for any
`f.pauseReportBias none` and pause-backlog budget `B`, the event that the capture median misses by
more than `E + q / 2 + 2 κ T + |pauseReportBias none| B` while every clean block has host-pause
backlog at most `B` has probability at most `deviceFilterTail f none M E`. -/
theorem streaming_capture_deviceFilter_fail_le_gaussTail_of_pauseBound [DecidableEq H]
    [Countable H] (hD : Prior m f P D) {Wd : Ω → World H R}
    (hW : ∀ ω, Devices m f (D ω) (Wd ω)) (hκ : Real.exp m.clockTolerance - 1 < 1)
    (b₀ M : ℕ) {E B : ℝ} (hE : 0 ≤ E) :
    P {ω | E + m.reportQuantum none / 2
          + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m none M
          + |f.pauseReportBias none| * B
        < |medianResidualEst (List.ofFn (captureWindow (Wd ω) b₀ M))
          - ((Wd ω).clock (Wd ω).sender).read ((Wd ω).source.capture ((Wd ω).source.first b₀))|
      ∧ ∀ j : Fin M, (D ω).reportOutlier none (b₀ + j) = 0 →
          GenerativeWorld.backlog ((D ω).hostPaused (Wd ω).sender)
            (capturePrePauseTime (Wd ω) (D ω) (b₀ + j)) ≤ B}
      ≤ deviceFilterTail f none M E := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (measure_capture_reportError_window_gt_le_gaussTail hD hW b₀ M hE)
    (measure_window_outliers_ge_le_rate hD none b₀ M (M - M / 2))))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have herr : ∀ j : Fin M, |(D ω).reportError none
      ((Wd ω).source.capture ((Wd ω).source.first (b₀ + j)))| ≤ E := fun j => by
    by_contra hj
    exact h1 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hj⟩)
  have hcard : 2 * (Finset.univ.filter fun j : Fin M =>
      (D ω).reportOutlier none (b₀ + j) ≠ 0).card < M := by
    have h2' : ¬ (M - M / 2 ≤ (Finset.univ.filter fun j : Fin M =>
        (D ω).reportOutlier none (b₀ + j) ≠ 0).card) := h2
    omega
  exact absurd (capture_medianResidualEst_error_le (hW ω) (hD.shaped ω) b₀ M herr
    (fun j => abs_capture_sub_le_of_devices (hW ω) (hD.shaped ω) hκ b₀ M j) hω.2 hcard)
    (not_le.2 hω.1)

/-- **The playback filter fails rarely, for every report-error size**
(`streaming_speaker_deviceFilter_fail_le_gaussTail`): when
`f.pauseReportBias (some (m.device r)) = 0` and `κ = exp m.clockTolerance - 1 < 1`, the playback
filter of speaker `r` misses with probability at most
`deviceFilterTail f (some (m.device r)) M E`. -/
theorem streaming_speaker_deviceFilter_fail_le_gaussTail [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (r : Fin R)
    (hbias : f.pauseReportBias (some (m.device r)) = 0) (b₀ M : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    P {ω | speakerFilterMiss m (Wd ω) r b₀ M E} ≤ deviceFilterTail f (some (m.device r)) M E := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (measure_speaker_reportError_window_gt_le_gaussTail hD hW r b₀ M hE)
    (measure_window_outliers_ge_le_rate hD (some (m.device r)) b₀ M (M - M / 2))))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have herr : ∀ j : Fin M, |(D ω).reportError (some (m.device r))
      (((Wd ω).speaker r).out (((Wd ω).speaker r).first (b₀ + j)))| ≤ E := fun j => by
    by_contra hj
    exact h1 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hj⟩)
  have hcard : 2 * (Finset.univ.filter fun j : Fin M =>
      (D ω).reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card < M := by
    have h2' : ¬ (M - M / 2 ≤ (Finset.univ.filter fun j : Fin M =>
        (D ω).reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card) := h2
    omega
  exact absurd (speaker_medianResidualEst_error_le_of_bias_zero (hW ω) (hD.shaped ω) r b₀ M herr
    (fun j => abs_out_sub_le_of_devices (hW ω) (hD.shaped ω) hκ r b₀ M j) hbias hcard)
    (not_le.2 hω)

/-- **The playback filter with arbitrary pause bias, for every report-error size**
(`streaming_speaker_deviceFilter_fail_le_gaussTail_of_pauseBound`): the playback counterpart of
`streaming_capture_deviceFilter_fail_le_gaussTail_of_pauseBound` for speaker `r`. -/
theorem streaming_speaker_deviceFilter_fail_le_gaussTail_of_pauseBound [DecidableEq H]
    [Countable H] (hD : Prior m f P D) {Wd : Ω → World H R}
    (hW : ∀ ω, Devices m f (D ω) (Wd ω)) (hκ : Real.exp m.clockTolerance - 1 < 1) (r : Fin R)
    (b₀ M : ℕ) {E B : ℝ} (hE : 0 ≤ E) :
    P {ω | E + m.reportQuantum (some (m.device r)) / 2
          + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) M
          + |f.pauseReportBias (some (m.device r))| * B
        < |medianResidualEst (List.ofFn (speakerWindow (Wd ω) r b₀ M))
          - ((Wd ω).clock ((Wd ω).host r)).read
            (((Wd ω).speaker r).out (((Wd ω).speaker r).first b₀))|
      ∧ ∀ j : Fin M, (D ω).reportOutlier (some (m.device r)) (b₀ + j) = 0 →
          GenerativeWorld.backlog ((D ω).hostPaused ((Wd ω).host r))
            (speakerPrePauseTime (hW ω) r (b₀ + j)) ≤ B}
      ≤ deviceFilterTail f (some (m.device r)) M E := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (measure_speaker_reportError_window_gt_le_gaussTail hD hW r b₀ M hE)
    (measure_window_outliers_ge_le_rate hD (some (m.device r)) b₀ M (M - M / 2))))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have herr : ∀ j : Fin M, |(D ω).reportError (some (m.device r))
      (((Wd ω).speaker r).out (((Wd ω).speaker r).first (b₀ + j)))| ≤ E := fun j => by
    by_contra hj
    exact h1 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hj⟩)
  have hcard : 2 * (Finset.univ.filter fun j : Fin M =>
      (D ω).reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card < M := by
    have h2' : ¬ (M - M / 2 ≤ (Finset.univ.filter fun j : Fin M =>
        (D ω).reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card) := h2
    omega
  exact absurd (speaker_medianResidualEst_error_le (hW ω) (hD.shaped ω) r b₀ M herr
    (fun j => abs_out_sub_le_of_devices (hW ω) (hD.shaped ω) hκ r b₀ M j) hω.2 hcard)
    (not_le.2 hω.1)

/-- **Every device filter at once** (`streaming_allDevices_filter_fail_le`): when every device has
zero pause report bias, the capture filter over the window from `bc`, or the playback filter of
some speaker `r` over the window from `bs r`, misses with probability at most the sum of their
`deviceFilterTail` bounds. -/
theorem streaming_allDevices_filter_fail_le [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (hbias : ∀ x, f.pauseReportBias x = 0)
    (bc : ℕ) (bs : Fin R → ℕ) (M : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    P {ω | captureFilterMiss m (Wd ω) bc M E ∨ ∃ r, speakerFilterMiss m (Wd ω) r (bs r) M E}
      ≤ deviceFilterTail f none M E + ∑ r, deviceFilterTail f (some (m.device r)) M E := by
  refine (measure_mono (t := {ω | captureFilterMiss m (Wd ω) bc M E}
      ∪ ⋃ r, {ω | speakerFilterMiss m (Wd ω) r (bs r) M E}) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans (add_le_add
      (streaming_capture_deviceFilter_fail_le_gaussTail hD hW hκ (hbias none) bc M hE)
      ((measure_iUnion_fintype_le P _).trans (Finset.sum_le_sum fun r _ =>
        streaming_speaker_deviceFilter_fail_le_gaussTail hD hW hκ r
          (hbias (some (m.device r))) (bs r) M hE))))
  rcases hω with h | ⟨r, hr⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.2 ⟨r, hr⟩)

/-- **Every device filter at once, with arbitrary pause bias**
(`streaming_allDevices_filter_fail_le_of_pauseBound`): for any `f.pauseReportBias` and pause-backlog
budget `B`, the capture filter over the window from `bc` or the playback filter of some speaker `r`
over the window from `bs r` misses its pause-adjusted bound while clean blocks have host-pause
backlog at most `B`, with probability at most the sum of their `deviceFilterTail` bounds. -/
theorem streaming_allDevices_filter_fail_le_of_pauseBound [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (bc : ℕ) (bs : Fin R → ℕ) (M : ℕ) {E B : ℝ}
    (hE : 0 ≤ E) :
    P {ω | (E + m.reportQuantum none / 2
            + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m none M
            + |f.pauseReportBias none| * B
          < |medianResidualEst (List.ofFn (captureWindow (Wd ω) bc M))
            - ((Wd ω).clock (Wd ω).sender).read ((Wd ω).source.capture ((Wd ω).source.first bc))|
        ∧ ∀ j : Fin M, (D ω).reportOutlier none (bc + j) = 0 →
            GenerativeWorld.backlog ((D ω).hostPaused (Wd ω).sender)
              (capturePrePauseTime (Wd ω) (D ω) (bc + j)) ≤ B)
      ∨ ∃ r, (E + m.reportQuantum (some (m.device r)) / 2
            + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) M
            + |f.pauseReportBias (some (m.device r))| * B
          < |medianResidualEst (List.ofFn (speakerWindow (Wd ω) r (bs r) M))
            - ((Wd ω).clock ((Wd ω).host r)).read
              (((Wd ω).speaker r).out (((Wd ω).speaker r).first (bs r)))|
        ∧ ∀ j : Fin M, (D ω).reportOutlier (some (m.device r)) (bs r + j) = 0 →
            GenerativeWorld.backlog ((D ω).hostPaused ((Wd ω).host r))
              (speakerPrePauseTime (hW ω) r (bs r + j)) ≤ B)}
      ≤ deviceFilterTail f none M E + ∑ r, deviceFilterTail f (some (m.device r)) M E := by
  refine (measure_mono (t := {ω | E + m.reportQuantum none / 2
        + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m none M
        + |f.pauseReportBias none| * B
      < |medianResidualEst (List.ofFn (captureWindow (Wd ω) bc M))
        - ((Wd ω).clock (Wd ω).sender).read ((Wd ω).source.capture ((Wd ω).source.first bc))|
      ∧ ∀ j : Fin M, (D ω).reportOutlier none (bc + j) = 0 →
        GenerativeWorld.backlog ((D ω).hostPaused (Wd ω).sender)
          (capturePrePauseTime (Wd ω) (D ω) (bc + j)) ≤ B}
      ∪ ⋃ r, {ω | E + m.reportQuantum (some (m.device r)) / 2
          + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) M
          + |f.pauseReportBias (some (m.device r))| * B
        < |medianResidualEst (List.ofFn (speakerWindow (Wd ω) r (bs r) M))
          - ((Wd ω).clock ((Wd ω).host r)).read
            (((Wd ω).speaker r).out (((Wd ω).speaker r).first (bs r)))|
        ∧ ∀ j : Fin M, (D ω).reportOutlier (some (m.device r)) (bs r + j) = 0 →
          GenerativeWorld.backlog ((D ω).hostPaused ((Wd ω).host r))
            (speakerPrePauseTime (hW ω) r (bs r + j)) ≤ B}) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans (add_le_add
      (streaming_capture_deviceFilter_fail_le_gaussTail_of_pauseBound hD hW hκ bc M hE)
      ((measure_iUnion_fintype_le P _).trans (Finset.sum_le_sum fun r _ =>
        streaming_speaker_deviceFilter_fail_le_gaussTail_of_pauseBound hD hW hκ r (bs r) M hE))))
  rcases hω with h | ⟨r, hr⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.2 ⟨r, hr⟩)

end DeviceFilters

/-! ## Ping-pong clocks on every edge, combined by the mesh BLUE -/

section ClockMesh

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The two-window ping-pong estimate across edge `z` at true time `t` (`edgePingPongEst`): host
`edgeSrc z` pings `edgeTgt z` whenever its clock `C` reads `c₀ + n Ptick`, numbering ping and pong
`qI z n` and `qJ z n`, and estimates from the delivered exchanges of the ticks with readings in
`[C t - U₁, C t - V₁]` and `[C t - U₂, C t - V₂]`. -/
def edgePingPongEst (d : Draw H R) (f : Member m) (w : World H R) (qI qJ : Edge H → ℤ → ℕ)
    (c₀ Ptick maxLag t U₁ V₁ U₂ V₂ : ℝ) (z : Edge H) : Option ℝ :=
  twoWindowPingPongEst maxLag
    ((Draw.tickWindow d f (w.clock (edgeSrc z)) (edgeSrc z) (edgeTgt z) c₀ Ptick
      ((w.clock (edgeSrc z)).read t - U₁) ((w.clock (edgeSrc z)).read t - V₁) (qI z)
      (qJ z)).map (·.pingPong (w.clock (edgeSrc z)) (w.clock (edgeTgt z))))
    ((Draw.tickWindow d f (w.clock (edgeSrc z)) (edgeSrc z) (edgeTgt z) c₀ Ptick
      ((w.clock (edgeSrc z)).read t - U₂) ((w.clock (edgeSrc z)).read t - V₂) (qI z)
      (qJ z)).map (·.pingPong (w.clock (edgeSrc z)) (w.clock (edgeTgt z))))
    ((w.clock (edgeSrc z)).read t)

/-- The error bound of `edgePingPongEst` from `streaming_twoWindowPingPong_clockSched_fail_le`
(`edgePingPongBound`), with `κ = exp m.clockTolerance - 1` and the rate change bound
`exp m.clockTolerance · m.driftBound`. -/
def edgePingPongBound (d : Draw H R) (f : Member m) (ε maxLag Wn : ℝ) (z : Edge H) : ℝ :=
  3 * pingPongExcess (Real.exp m.clockTolerance - 1) (Draw.leastDelay d f (edgeSrc z) (edgeTgt z))
      (Draw.leastDelay d f (edgeTgt z) (edgeSrc z)) ε maxLag
    + 3 * (Real.exp m.clockTolerance - 1)
      * |Draw.leastDelay d f (edgeSrc z) (edgeTgt z) - Draw.leastDelay d f (edgeTgt z) (edgeSrc z)|
    + 3 * (Real.exp m.clockTolerance * m.driftBound)
      * pingPongSpan (Real.exp m.clockTolerance - 1)
          (Draw.leastDelay d f (edgeSrc z) (edgeTgt z))
          (Draw.leastDelay d f (edgeTgt z) (edgeSrc z)) ε maxLag ^ 2
    + 21 / 5 * (Real.exp m.clockTolerance * m.driftBound) * Wn ^ 2

/-- How far the ping-pong target of edge `z` lies from the edge's measurement in the mesh BLUE
(`edgeAsymGap`): `|asymOffset (leastDelay src tgt) (leastDelay tgt src) + (σ_z - 1/2) R_z|`, for
the split `σ_z` and the round-trip time `R_z`. It is zero when the least delays are the split
parts `σ_z R_z` and `(1 - σ_z) R_z`. -/
def edgeAsymGap (d : Draw H R) (f : Member m) (z : Edge H) : ℝ :=
  |asymOffset (Draw.leastDelay d f (edgeSrc z) (edgeTgt z))
      (Draw.leastDelay d f (edgeTgt z) (edgeSrc z))
    + (d.split (edgeSrc z) (edgeTgt z) - 1 / 2) * f.roundTrip (edgeSrc z) (edgeTgt z)|

/-- **Ping-pong clocks on every edge, combined by the mesh BLUE**
(`streaming_clockMeshBlue_fail_le`). Every edge `z` runs the two-window ping-pong estimator of
`streaming_twoWindowPingPong_clockSched_fail_le` on the clock of `edgeSrc z` (`edgePingPongEst`),
under that theorem's hypotheses for each edge (rate-0 jitters included through `redraw z`). The
mesh BLUE runs `sweeps` Jacobi sweeps on these estimates with weights `w'` as in
`streaming_meshBlue_fail_le`. If every edge's ping-pong bound plus its gap `edgeAsymGap` is at
most `εp`, then the mesh estimate misses `C_h(t) - C_sender(t)` minus the exact BLUE by more than
`meshBlueBound` at some host with probability at most `∑ z, 2 quietTailOn` of the edges. -/
theorem streaming_clockMeshBlue_fail_le [Fintype H] [DecidableEq H] (hD : Prior m f P D)
    {θ M : ℝ} (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 ≤ 1 / 100) (hH : 2 ≤ Fintype.card H)
    {qI qJ : Edge H → ℤ → ℕ} (hqI : ∀ z, Function.Injective (qI z))
    (hqJ : ∀ z, Function.Injective (qJ z)) (c₀ : ℝ) {Ptick : ℝ} (hPtick : 0 < Ptick)
    (a₁ a₂ : ℝ) {Δ ε maxLag Wn t U₁ V₁ U₂ V₂ : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hmax : 0 ≤ maxLag) (hWn : 0 < Wn) (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hfit : ∀ ω z, Draw.leastDelay (D ω) f (edgeSrc z) (edgeTgt z)
        + Draw.leastDelay (D ω) f (edgeTgt z) (edgeSrc z) + ε
      ≤ Δ - Ptick / (1 - (Real.exp m.clockTolerance - 1)))
    (hfitc : ∀ ω z, Draw.leastDelay (D ω) f (edgeSrc z) m.sender
        ≤ Δ - Ptick / (1 - (Real.exp m.clockTolerance - 1))
      ∧ Draw.leastDelay (D ω) f (edgeSrc z) (edgeTgt z) + ε / 2
          + Draw.leastDelay (D ω) f (edgeTgt z) m.sender
        ≤ Δ - Ptick / (1 - (Real.exp m.clockTolerance - 1)))
    (K n r : ℕ) {β S : ℝ} (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ)
    {redraw : Edge H → Fin 6 → Bool}
    (hlev1 : ∀ z c, redraw z c = false →
      pairLevelLaw f (edgeSrc z) (edgeTgt z) c (Set.Iic (ε / 8)) = 1)
    (hin₁ : (1 + (Real.exp m.clockTolerance - 1)) * (t - (a₁ + Δ)) ≤ U₁
      ∧ V₁ + Ptick ≤ (1 - (Real.exp m.clockTolerance - 1)) * (t - (a₁ + 2 * K * Δ - Δ)))
    (hin₂ : (1 + (Real.exp m.clockTolerance - 1)) * (t - (a₂ + Δ)) ≤ U₂
      ∧ V₂ + Ptick ≤ (1 - (Real.exp m.clockTolerance - 1)) * (t - (a₂ + 2 * K * Δ - Δ)))
    (hU₁ : U₁ / (1 - (Real.exp m.clockTolerance - 1)) ≤ 2 * Wn)
    (hU₂ : U₂ / (1 - (Real.exp m.clockTolerance - 1)) ≤ Wn)
    (hsep : ∀ ω z, U₂ / (1 - (Real.exp m.clockTolerance - 1))
      + pingPongSpan (Real.exp m.clockTolerance - 1)
          (Draw.leastDelay (D ω) f (edgeSrc z) (edgeTgt z))
          (Draw.leastDelay (D ω) f (edgeTgt z) (edgeSrc z)) ε maxLag + Wn / 2
      ≤ V₁ / (1 + (Real.exp m.clockTolerance - 1)))
    (hspan : ∀ ω z, pingPongSpan (Real.exp m.clockTolerance - 1)
        (Draw.leastDelay (D ω) f (edgeSrc z) (edgeTgt z))
        (Draw.leastDelay (D ω) f (edgeTgt z) (edgeSrc z)) ε maxLag
      ≤ V₂ / (1 + (Real.exp m.clockTolerance - 1)))
    {wmin wmax η εp : ℝ} (hmin : 0 < wmin) (hminmax : wmin ≤ wmax) (hη0 : 0 ≤ η)
    (hεp0 : 0 ≤ εp) (hw : ∀ z, wmin ≤ edgeWeight m f z ∧ edgeWeight m f z ≤ wmax)
    {w' : Ω → Edge H → ℝ}
    (hw' : ∀ ω z, (wmin ≤ w' ω z ∧ w' ω z ≤ wmax) ∧ |w' ω z - edgeWeight m f z| ≤ η * w' ω z)
    (hεp : ∀ ω z, edgePingPongBound (D ω) f ε maxLag Wn z + edgeAsymGap (D ω) f z ≤ εp)
    (sweeps : ℕ) :
    P {ω | ∃ h : H, meshBlueBound H wmin wmax
          (∑ z, |(edgePingPongEst (D ω) f (Wd ω) qI qJ c₀ Ptick maxLag t U₁ V₁ U₂ V₂ z).getD 0|)
          εp η (edgeMeasBound m f) sweeps
        < |graphBlueShift edgeSrc edgeTgt (w' ω)
            (fun z => (edgePingPongEst (D ω) f (Wd ω) qI qJ c₀ Ptick maxLag t U₁ V₁ U₂ V₂
              z).getD 0) m.sender sweeps h
          - ((((Wd ω).clock h).read t - ((Wd ω).clock m.sender).read t)
            - blueShift m f (D ω).edgeSplits h)|}
      ≤ ∑ z, 2 * quietTailOn f (edgeSrc z) (edgeTgt z) θ M β S Δ ε K n r (redraw z) := by
  have hpm : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P := fun o p =>
    (measurable_part o p).comp_aemeasurable hD.aemeasurable
  refine streaming_meshBlue_fail_le hD hH t hmin hminmax hη0 hεp0 hw
    (good := fun z => {ω | ∃ v,
      edgePingPongEst (D ω) f (Wd ω) qI qJ c₀ Ptick maxLag t U₁ V₁ U₂ V₂ z = some v
      ∧ |v - (((Wd ω).clock (edgeTgt z)).read t - ((Wd ω).clock (edgeSrc z)).read t
          - asymOffset (Draw.leastDelay (D ω) f (edgeSrc z) (edgeTgt z))
            (Draw.leastDelay (D ω) f (edgeTgt z) (edgeSrc z)))|
        ≤ edgePingPongBound (D ω) f ε maxLag Wn z})
    (fun z => ?_) (fun ω z hz => ?_) (fun ω z _ => hw' ω z) sweeps
  · exact streaming_twoWindowPingPong_clockSched_fail_le hD hpm hsub hst hsubS hstS hsubC hstC hW hκ
      (edgeSrc_ne_edgeTgt z) (hqI z) (hqJ z) c₀ hPtick a₁ a₂ hΔ hε hmax hWn hV₁ hV₂
      (fun ω => hfit ω z) (fun ω => hfitc ω z) K n r hβ hnK (hlev1 z) hin₁ hin₂ hU₁ hU₂
      (fun ω => hsep ω z) (fun ω => hspan ω z)
  · obtain ⟨v, hv, herr⟩ := hz
    rw [hv, Option.getD_some]
    have hT : (((Wd ω).clock (edgeTgt z)).read t - ((Wd ω).clock (edgeSrc z)).read t
          - asymOffset (Draw.leastDelay (D ω) f (edgeSrc z) (edgeTgt z))
            (Draw.leastDelay (D ω) f (edgeTgt z) (edgeSrc z)))
        - (((Wd ω).clock (edgeTgt z)).read t - ((Wd ω).clock (edgeSrc z)).read t
          + ((D ω).split (edgeSrc z) (edgeTgt z) - 1 / 2) * f.roundTrip (edgeSrc z) (edgeTgt z))
        = -(asymOffset (Draw.leastDelay (D ω) f (edgeSrc z) (edgeTgt z))
            (Draw.leastDelay (D ω) f (edgeTgt z) (edgeSrc z))
          + ((D ω).split (edgeSrc z) (edgeTgt z) - 1 / 2) * f.roundTrip (edgeSrc z) (edgeTgt z)) :=
      by ring
    refine (abs_sub_le v (((Wd ω).clock (edgeTgt z)).read t - ((Wd ω).clock (edgeSrc z)).read t
      - asymOffset (Draw.leastDelay (D ω) f (edgeSrc z) (edgeTgt z))
        (Draw.leastDelay (D ω) f (edgeTgt z) (edgeSrc z))) _).trans ?_
    rw [hT, abs_neg]
    exact (add_le_add herr le_rfl).trans (hεp ω z)

end ClockMesh

end Unisono.Solutions.Adaptive
