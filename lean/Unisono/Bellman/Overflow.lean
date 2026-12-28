-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Output
import Unisono.Solutions.Adaptive.UnifiedDeviceLaws
import Unisono.Solutions.Adaptive.UnifiedTightCausal
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

/-!
# Removing the clipping remainder

The physical playback bounds control all terms except the unbounded
target. Its fourth moment at each random capture time pays the tracking
tail. This needs neither independence between frames nor a deterministic
upper bound on the target. The threshold can be very large and is only
used to take the limit in the comparison.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel (preCaptureBounds)

set_option linter.concreteInstances false
variable [population : WorldPrior ℝ] [support : TimingSupport population]
variable {H : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R)
  (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (p : UnifiedSpace H R) {z : ℝ} (hz : 0 < z)

local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" => CodedSolution.plays (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la
local notation "C" => EvalWeights.ofWeights c
local notation "P" => Real.exp maxClockLogRate / dep.rate

/-- The capture time depends on both the host and the device clock.
Neither reads the target marks, even after regime switches. -/
theorem targetMoment_capture (i n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((unifiedWorld dep ω).target i ^ n) ∂unifiedMeasure) =
      ENNReal.ofReal (Real.exp ((n : ℝ) * Real.log population.target.median + (n * population.target.logSd) ^ 2 / 2)) := by
  refine targetMoment_at (measurable_captureAt dep i) ?_ n
  intro m θ₁ θ₂ ω h
  refine captureAt_clockDev_only dep i (p₁ := (θ₁,ω)) (p₂ := (θ₂,ω)) ?_ (fun _ _ => rfl)
  intro a ha
  exact h a (by rintro rfl; exact ha)

theorem targetFourth_capture (i : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((unifiedWorld dep ω).target i ^ 4) ∂unifiedMeasure) =
      ENNReal.ofReal targetFourth := by
  rw [targetMoment_capture]
  let σ := population.target.logSd
  let x := Real.exp (Real.log population.target.median + σ * ((1 + 1) * σ))
  change _ = ENNReal.ofReal (x * x * (x * x))
  unfold x σ
  simp only [← Real.exp_add]
  congr 2
  norm_num
  ring

section Tracking
omit [DecidableEq H] population

theorem framePrice_real (D z : ℝ) :
    framePrice dep.rate D C z =
      P * (c.sync * ((D + P) / 2)^2 + c.latency * D +
        c.tracking * max (D^2) ((P + Real.sqrt z)^2)) := by
  let t := Real.exp maxClockLogRateK / dep.rate
  change t * (c.sync * ((D + t) / (1+1) * ((D + t) / (1+1))) + c.latency * D +
    c.tracking * max (D*D) ((t + Real.sqrt z) * (t + Real.sqrt z))) = _
  unfold t
  rw [maxClockLogRateK_eq, one_add_one_eq_two, sq, sq, sq]

theorem fourthPrice_real (z : ℝ) :
    fourthPrice dep.rate C z = P * c.tracking * (1 + P / Real.sqrt z) / (4*z) := by
  let t := Real.exp maxClockLogRateK / dep.rate
  change t * (c.tracking : ℝ) * (1 + t / Real.sqrt z) / ((1+1)*(1+1)*z) = _
  unfold t
  rw [maxClockLogRateK_eq]
  norm_num

private theorem early_tangent (a x s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) :
    (a+x)^2 ≤ (a+s)^2 + (1+a/s)*(x^2-s^2) := by
  rw [← sub_nonneg]
  convert mul_nonneg (div_nonneg ha hs.le) (sq_nonneg (x-s)) using 1
  field_simp
  ring

/-- A target can exceed the budget by an arbitrary amount. The tangent
at √z and the inequality (x² − 2z)² ≥ 0 pay for all such draws. -/
theorem tracking_split {a : ℝ} (ha : 0 ≤ a) (D x : ℝ) (hz : 0 < z) :
    max (D^2) ((a+x)^2) ≤
      max (D^2) ((a + Real.sqrt z)^2) + (1 + a / Real.sqrt z) * (x^4 / (4*z)) := by
  have h := early_tangent a x _ ha (Real.sqrt_pos.mpr hz)
  rw [Real.sq_sqrt hz.le] at h
  have hx : x^2 - z ≤ x^4/(4*z) := by
    rw [le_div_iff₀ (by positivity : 0 < 4*z)]
    nlinarith only [sq_nonneg (x^2 - 2*z)]
  refine max_le ((le_max_left ..).trans (le_add_of_nonneg_right (by positivity))) ?_
  exact h.trans (add_le_add (le_max_right ..) (mul_le_mul_of_nonneg_left hx (by positivity)))

private theorem frame_split (D x : ℝ) (hd : 0 ≤ D) (hz : 0 < z) :
    (c.sync * ENNReal.ofReal (((D+P)/2)^2) + c.latency * ENNReal.ofReal D +
      c.tracking * ENNReal.ofReal (max (D^2) ((P+x)^2))) * ENNReal.ofReal P ≤
    ENNReal.ofReal (framePrice dep.rate D C z) +
      ENNReal.ofReal (fourthPrice dep.rate C z) * ENNReal.ofReal (x^4) := by
  have hp := (div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos).le
  rw [framePrice_real,fourthPrice_real,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have h : (c.sync * ((D+P)/2)^2 + c.latency * D +
      c.tracking * max (D^2) ((P+x)^2)) * P ≤
      P * (c.sync * ((D+P)/2)^2 + c.latency * D + c.tracking * max (D^2) ((P+Real.sqrt z)^2)) +
      P * c.tracking * (1 + P / Real.sqrt z) / (4*z) * x^4 := by
    have ht := mul_le_mul_of_nonneg_left (tracking_split hp D x hz)
      (mul_nonneg hp c.tracking.coe_nonneg)
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]

end Tracking

local notation "D" => frameDrain (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)

include hk in
/-- Latency is at worst one sample early. Since the target is positive,
the late endpoint pays at most the squared drain when playback is late
relative to the target. The early endpoint must include the full target. -/
theorem trackingCost_le_endpoints (i : ℕ) :
    (W).trackingCost F i ≤ ENNReal.ofReal (max (D^2) ((P+(W).target i)^2)) := by
  let a := ENNReal.ofReal (max (D^2) ((P+(W).target i)^2))
  have h (r : Fin R) : (W).trackingAt F r i ≤ a := by
    unfold World.trackingAt World.latency World.playTime
    cases ht : playTime ((W).speaker r).out (F r) i with
    | none => exact bot_le
    | some t =>
      dsimp only [Option.map_some]
      obtain ⟨hl,hu⟩ := unifiedTightSolution_playTime_bounds dep la c hk p r ht
      rw [neg_div] at hl
      have hd := hu.trans ((tightSpeakerHardLatencyCap_le dep r kn).trans
        (tightHardLatencyCap_le_frameDrain dep la c kn))
      have hx : 0 ≤ (W).target i := (PathSample.targetLatencyAt_pos (extractHyper p.1)
        ((W).source.capture i)).le
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total (t - (W).source.capture i) ((W).target i) with he|he
      · rw [← neg_sq, neg_sub]
        exact le_max_of_le_right (pow_le_pow_left₀ (sub_nonneg.mpr he)
          (by linarith only [hl]) 2)
      · exact le_max_of_le_left (pow_le_pow_left₀ (sub_nonneg.mpr he)
          ((sub_le_self _ hx).trans hd) 2)
  unfold World.trackingCost
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  refine (mul_le_mul_right (sum_le_sum (fun r _ => h r)) _).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hR.ne') (ENNReal.natCast_ne_top R),one_mul]

include hk hz in
private theorem frame_le (i : ℕ) :
    (c.sync * (W).syncCost F i + c.latency * (W).latencyCost F i +
      c.tracking * (W).trackingCost F i) *
      ENNReal.ofReal ((W).source.capture (i+1) - (W).source.capture i) ≤
    ENNReal.ofReal (framePrice dep.rate D C z) +
      ENNReal.ofReal (fourthPrice dep.rate C z) * ENNReal.ofReal ((W).target i ^ 4) := by
  have ha := tightHardLatencyCap_le_frameDrain dep la c kn
  have hn := (tightHardLatencyCap_pos dep kn).le
  have hp := (div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos).le
  have hs := pow_le_pow_left₀ (div_nonneg (add_nonneg hn hp) (by positivity : (0 : ℝ) ≤ 2))
    (div_le_div_of_nonneg_right (add_le_add ha (le_refl P)) (by positivity)) 2
  have hper := (unifiedWorld_capture_sub_bounds dep p i.le_succ).2
  rw [Nat.cast_succ,add_sub_cancel_left,mul_one_div] at hper
  refine le_trans ?_ (frame_split dep c D ((W).target i) (hn.trans ha) hz)
  refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal hper)
  refine add_le_add (add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _))
    (mul_le_mul_right ?_ _)
  · exact (unifiedTightSolution_syncCost_le dep la c hk p i).trans (ENNReal.ofReal_le_ofReal hs)
  · exact (unifiedTightSolution_latencyCost_le dep la c hk p i).trans (ENNReal.ofReal_le_ofReal ha)
  · exact trackingCost_le_endpoints dep la c hk p i

def targetSum (T : Time) : ℝ≥0∞ :=
  ∑ i ∈ range (sampleBudget dep T), ENNReal.ofReal ((W).target i ^ 4)

theorem targetSum_mean (T : Time) :
    (∫⁻ ω, targetSum dep ω T ∂unifiedMeasure) =
      (sampleBudget dep T : ℝ≥0∞) * ENNReal.ofReal targetFourth := by
  unfold targetSum
  rw [lintegral_finsetSum _ (fun i _ =>
    ((unifiedWorld_measurableWorld dep).target i |>.pow_const 4).ennreal_ofReal)]
  simp only [targetFourth_capture,sum_const,card_range,nsmul_eq_mul]

include hk hz in
private theorem frames_le (T : Time) :
    c.sync * (W).accruedFrames ((W).syncCost F) T +
      c.latency * (W).accruedFrames ((W).latencyCost F) T +
      c.tracking * (W).accruedFrames ((W).trackingCost F) T ≤
    ENNReal.ofReal (framePrice dep.rate D C z) * sampleBudget dep T +
      ENNReal.ofReal (fourthPrice dep.rate C z) * targetSum dep p T := by
  rw [World.accruedFrames_weighted,← one_mul ((W).accruedFrames _ T),
    World.accruedFrames_weighted]
  unfold World.accruedFrames
  rw [tsum_eq_sum (s := range (sampleBudget dep T))]
  · refine (sum_le_sum (g := fun i => ENNReal.ofReal (framePrice dep.rate D C z) +
        ENNReal.ofReal (fourthPrice dep.rate C z) * ENNReal.ofReal ((W).target i ^ 4))
      fun i _ => ?_).trans ?_
    · simp only [one_mul]
      split
      · exact frame_le dep la c hk p hz i
      · exact zero_le
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm (sampleBudget dep T : ℝ≥0∞),
      ← mul_sum]
    exact le_rfl
  intro i hi
  apply ite_eq_right
  intro hc
  exact hi (mem_range.mpr (Nat.cast_lt.mp
    ((unifiedWorld_capture_lt_bound dep p hc).trans_le (Nat.le_ceil _))))

local notation "X" => prefixPrice dep.rate kn.speedBound D C z
local notation "Y" => fourthPrice dep.rate C z
local notation "β" => playBias (c.missed : ℝ) c.discontinuities (stepPrice dep.rate kn.speedBound C)
local notation "V" => dep.rate * Real.exp maxClockLogRate
local notation "L₀" => comparisonThreshold dep.rate kn.speedBound D C z

omit population in
private theorem frame_nonneg : 0 ≤ framePrice dep.rate D C z := by
  have ha := (tightHardLatencyCap_pos dep kn).le.trans
    (tightHardLatencyCap_le_frameDrain dep la c kn)
  have hp := (div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos).le
  rw [framePrice_real]
  positivity

omit population in
/-- The replay comparison allows both a skipped source and a muted
output at every tick of the fastest clock. -/
theorem twice_missed_le_comparisonThreshold (z : ℝ) :
    (c.missed : ℝ) * V + c.missed * V ≤
      comparisonThreshold dep.rate kn.speedBound D C z := by
  let a := outputPrice dep.rate kn.speedBound C
  have ha : (c.missed : ℝ) ≤ a :=
    missed_le_billedPrice false _ _ (stepPrice dep.rate kn.speedBound C)
  change _ ≤ dep.rate * Real.exp maxClockLogRateK *
    ((c.missed + a) + framePrice dep.rate D C z)
  rw [maxClockLogRateK_eq, ← add_mul, mul_comm (_ + _)]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg (add_le_add le_rfl ha) (frame_nonneg dep la c))
    (mul_pos dep.rate_pos (Real.exp_pos _)).le

include hz hk in
private theorem accrued_le (T : Time) :
    (W).accruedCost F c T ≤
      ENNReal.ofReal X * sampleBudget dep T +
      (preCaptureCost dep (startupWeights dep c kn.speedBound) p +
        (ENNReal.ofReal β + ENNReal.ofReal Y * targetSum dep p T)) := by
  have hx : X = (c.missed + outputPrice dep.rate kn.speedBound C) +
      framePrice dep.rate D C z := rfl
  unfold World.accruedCost
  have regroup (a b e f : ℝ≥0∞) : a+b+e+f = a+(b+e+f) := by ac_rfl
  rw [regroup,hx,
    ENNReal.ofReal_add (add_nonneg c.missed.coe_nonneg (outputPrice_nonneg dep c _))
      (frame_nonneg dep la c (kn := kn) (z := z)),add_mul]
  exact (add_le_add (frames_le dep la c hk p hz T)
    (outputs_le dep la c hk p T)).trans_eq (by ac_rfl)

omit [DecidableEq H] population in
theorem budget_le (n : ℕ) :
    (sampleBudget dep n : ℝ≥0∞) ≤ ENNReal.ofReal V * n + 1 := by
  have hv := mul_pos dep.rate_pos (Real.exp_pos maxClockLogRate)
  have h := ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one
    (mul_nonneg hv.le (Nat.cast_nonneg n))).le
  rwa [ENNReal.ofReal_natCast,ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_mul hv.le,ENNReal.ofReal_natCast,ENNReal.ofReal_one] at h

omit [DecidableEq H] population in
theorem budget_rate {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    longRun (fun T => a + b * (sampleBudget dep T : ℝ≥0∞)) ≤ ENNReal.ofReal V * b := by
  have hv := mul_pos dep.rate_pos (Real.exp_pos maxClockLogRate)
  refine longRun_le_of_nat_bound («C» := a + b * (ENNReal.ofReal V + 1)) ?_
    (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.mul_ne_top hb
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)⟩) ?_
  · intro s t hst
    exact add_le_add le_rfl (mul_le_mul_right (Nat.cast_le.mpr
      (Nat.ceil_mono (mul_le_mul_of_nonneg_left hst hv.le))) _)
  intro n
  have hn := budget_le dep (n+1)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one] at hn
  exact (add_le_add (le_refl a) (mul_le_mul_right hn b)).trans_eq (by ring)

omit [DecidableEq H] population in
/-- At a cap covering the sustained price, only the initial cost and
the one sample of rounding can overflow. -/
theorem excess_le_of_budget (b u x v l : ℝ≥0∞) (n : ℕ) (hn : 0 < n)
    (hb : b ≤ v * n + 1) (hl : v * x ≤ l) :
    (x * b + u) / n - l ≤ (u + x) / n := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by positivity
  rw [tsub_le_iff_left]
  calc
    _ ≤ (x * (v*n + 1) + u) / n := ENNReal.div_le_div_right
      (add_le_add (mul_le_mul_right hb _) le_rfl) _
    _ = (v*x*n + (u+x)) / n := by
      rw [mul_add,mul_one,← mul_assoc,mul_comm x v,add_assoc,add_comm x u]
    _ ≤ _ := by
      rw [ENNReal.add_div,ENNReal.mul_div_cancel_right hn' (ENNReal.natCast_ne_top _)]
      exact add_le_add hl le_rfl

include hk hz in
private theorem rate_excess_le (n : ℕ) (hn : 0 < n) (L : ℝ≥0)
    (hl : ENNReal.ofReal L₀ ≤ cap dep c L) :
    rate dep la c n (S) p - cap dep c L ≤
    (preCaptureCost dep (startupWeights dep c kn.speedBound) p +
      (ENNReal.ofReal β + ENNReal.ofReal Y * targetSum dep p n) + ENNReal.ofReal X) / n := by
  have h : L₀ = V * X := by
    change dep.rate * Real.exp maxClockLogRateK * X = _
    rw [maxClockLogRateK_eq]
  rw [h,ENNReal.ofReal_mul (mul_pos dep.rate_pos (Real.exp_pos _)).le] at hl
  unfold rate
  rw [ENNReal.ofReal_natCast]
  exact (tsub_le_tsub_right (ENNReal.div_le_div_right (accrued_le dep la c hk p hz n) _) _).trans
    (excess_le_of_budget _ _ _ _ _ n hn (budget_le dep n) hl)

local notation "A" => outputPrice dep.rate kn.speedBound C
local notation "Q" => Prod.snd (preCaptureBounds Real.pi dep.rate)
local notation "B" => overflowBoundary dep.rate kn.speedBound D C z Q
local notation "U" => overflowTail dep.rate C z

omit [DecidableEq H] in
private theorem early_nonneg : 0 ≤ Q := by
  have hr := dep.rate_pos
  have hs := support.positive population.startupStd (by simp [WorldPrior.positiveInputs])
  change 0 ≤ dep.rate * Real.exp maxClockLogRateK *
    (population.startupStd *
      (1 / Real.sqrt ((((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) * Real.pi))) + 1
  positivity

private theorem startup_le (u : ℝ) :
    preCaptureMean dep (startupWeights dep c u) ≤
      ENNReal.ofReal (outputPrice dep.rate u C) * ENNReal.ofReal Q := by
  rcases Nat.eq_zero_or_pos R with rfl | h
  · simp [preCaptureMean,preCaptureCost,World.accruedOutputs]
  refine (preCaptureMean_bounds dep (startupWeights dep c u) h).2.trans_eq ?_
  rw [ENNReal.ofReal_eq_coe_nnreal (outputPrice_nonneg dep c u)]
  rfl

omit [DecidableEq H] population in
theorem fourth_nonneg (hz : 0 < z) : 0 ≤ Y := by
  have hr := dep.rate_pos
  rw [fourthPrice_real]
  positivity

include hz in
private theorem boundary_eq :
    ENNReal.ofReal B = ENNReal.ofReal A * ENNReal.ofReal Q + ENNReal.ofReal β +
      ENNReal.ofReal X + ENNReal.ofReal Y * ENNReal.ofReal targetFourth := by
  have ha := outputPrice_nonneg dep c kn.speedBound
  have hb : 0 ≤ β := le_max_left _ _
  have hx : 0 ≤ X := add_nonneg (add_nonneg c.missed.coe_nonneg ha)
    (frame_nonneg dep la c (kn := kn) (z := z))
  have hy := fourth_nonneg dep c hz
  have hq := early_nonneg dep
  have ht : 0 ≤ (targetFourth : ℝ) := mul_self_nonneg _
  change ENNReal.ofReal (A * Q + β + X + Y * targetFourth) = _
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hy ht),
    ENNReal.ofReal_add (by positivity) hx,ENNReal.ofReal_add (mul_nonneg ha hq) hb,
    ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hy]

omit [DecidableEq H] support in
private theorem tail_eq (hz : 0 < z) :
    ENNReal.ofReal U = ENNReal.ofReal V *
      (ENNReal.ofReal Y * ENNReal.ofReal targetFourth) := by
  change ENNReal.ofReal (dep.rate * Real.exp maxClockLogRateK * (Y * targetFourth)) = _
  rw [maxClockLogRateK_eq,ENNReal.ofReal_mul (mul_pos dep.rate_pos (Real.exp_pos _)).le,
    ENNReal.ofReal_mul (fourth_nonneg dep c hz)]

private theorem integrate_boundary (u : ℝ) (x y b : ℝ≥0∞) (hy : y ≠ ⊤) (n : ℕ) (hn : 0 < n) :
    (∫⁻ ω, (preCaptureCost dep (startupWeights dep c u) ω +
        (b + y * targetSum dep ω n) + x) / n ∂unifiedMeasure) =
    (preCaptureMean dep (startupWeights dep c u) + (b +
      y * ((sampleBudget dep n : ℝ≥0∞) * ENNReal.ofReal targetFourth)) + x) / n := by
  have hi : (n : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ hi,lintegral_add_right _ measurable_const,
    lintegral_add_left (measurable_preCaptureCost dep _),lintegral_add_left measurable_const,
    lintegral_const_mul' _ _ hy,targetSum_mean]
  simp only [lintegral_const,measure_univ,mul_one,preCaptureMean]

include hk hz in
/-- Unconditional overflow of the *live* controller for every positive
integer scoring horizon. This uses a coarse comparison cap. It gives no competitive
upper bound on the controller itself. -/
theorem excess_le_boundary (n : ℕ) (hn : 0 < n) (L : ℝ≥0)
    (hl : ENNReal.ofReal L₀ ≤ cap dep c L) :
    excess dep la c L n (S) ≤ ENNReal.ofReal B / n + ENNReal.ofReal U := by
  refine (lintegral_mono (μ := unifiedMeasure) (fun ω =>
    rate_excess_le dep la c hk ω hz n hn L hl)).trans ?_
  rw [integrate_boundary dep c _ _ _ _ ENNReal.ofReal_ne_top _ hn,
    boundary_eq dep la c (kn := kn) hz,tail_eq dep c hz]
  have ha := startup_le dep c kn.speedBound
  have hn' : (n : ℝ≥0∞) ≠ 0 := by positivity
  refine (ENNReal.div_le_div_right (add_le_add (add_le_add ha
    (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_left (budget_le dep n) _) _))) le_rfl)
    (n : ℝ≥0∞)).trans ?_
  generalize ENNReal.ofReal A * ENNReal.ofReal Q = a
  generalize ENNReal.ofReal β = b
  generalize ENNReal.ofReal X = x
  generalize ENNReal.ofReal Y = y
  generalize ENNReal.ofReal V = v
  generalize ENNReal.ofReal targetFourth = t
  rw [show a + (b + y * ((v*n + 1)*t)) + x = (a+b+x+y*t) + v*(y*t)*n by ring,
    ENNReal.add_div, ENNReal.mul_div_cancel_right hn' (ENNReal.natCast_ne_top _)]

include hk hz in
theorem limsup_excess_le (L : ℝ≥0) (hl : ENNReal.ofReal L₀ ≤ cap dep c L) :
    limsup (fun n => excess dep la c L n (S)) atTop ≤ ENNReal.ofReal U := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal B / n) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ≥0∞)) atTop (𝓝 ⊤) := by
      simpa only [Function.comp_def,ENNReal.ofReal_natCast] using
        ENNReal.tendsto_ofReal_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using ENNReal.Tendsto.const_div hn (a := ENNReal.ofReal B)
      (Or.inr ENNReal.ofReal_ne_top)
  refine (limsup_le_limsup ((eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
    excess_le_boundary dep la c hk hz n hn L hl)).trans_eq ?_
  simpa only [zero_add] using (ht.add_const (ENNReal.ofReal U)).limsup_eq

omit [DecidableEq H] support in
private theorem tail_tendsto :
    Tendsto (fun s : ℝ => ENNReal.ofReal (overflowTail dep.rate C s)) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => fourthPrice dep.rate C s) atTop (𝓝 0) := by
    simp_rw [fourthPrice_real]
    have hq : Tendsto (fun s : ℝ => P / Real.sqrt s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    exact ((hq.const_add 1).const_mul (P * c.tracking)).div_atTop
      (tendsto_id.const_mul_atTop (by norm_num))
  have h' := (h.mul_const (targetFourth : ℝ)).const_mul
    (dep.rate * Real.exp maxClockLogRateK)
  rw [zero_mul,mul_zero] at h'
  simpa only [ENNReal.ofReal_zero] using! (ENNReal.continuous_ofReal.tendsto 0).comp h'

include hk in
/-- The cap increases only *after* taking the horizon limsup. The
competitor needs no tail or integrability assumption. -/
theorem excess_tendsto :
    Tendsto (fun L : ℝ≥0 => limsup (fun n => excess dep la c L n (S)) atTop)
      atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨s,hs,ht⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tail_tendsto dep c).eventually_lt_const hε)).exists
  let cut := comparisonThreshold dep.rate kn.speedBound D C s
  filter_upwards [eventually_ge_atTop cut.toNNReal] with L hL
  refine (limsup_excess_le dep la c hk hs L ?_).trans ht.le
  refine le_trans ?_ (le_max_right _ _)
  exact ENNReal.ofReal_le_coe.mpr ((Real.le_coe_toNNReal cut).trans (NNReal.coe_le_coe.mpr hL))

omit population in
private theorem remove_tail {d e : ℝ≥0 → ℝ≥0∞} {a : ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ L, a ≤ d L + e L) :
    a ≤ liminf d atTop := by
  refine (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mpr fun b hb => ?_
  filter_upwards [(he.const_add b).eventually_lt_const (show b + 0 < a by rwa [add_zero])]
    with L hL
  exact lt_of_not_ge fun h' => hL.not_ge ((h L).trans (add_le_add h' le_rfl))

variable [Fintype H]

/-- Recover the full expected long-run cost from bounded, finite
decision problems. There is no terminal or clipping charge in the limit. -/
theorem prefix_tendsto :
    Tendsto (fun L : ℝ≥0 => limsup (fun n => value dep la c L n hk
      (handoversThrough (AlgConfig.ofDeployment dep) n)) atTop) atTop
      (𝓝 ((S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c)) := by
  refine tendsto_order.mpr ⟨(le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mp ?_,fun b hb => ?_⟩
  · refine remove_tail (excess_tendsto dep la c hk) fun L => ?_
    rw [avg_eq_prefix dep la c L hk]
    exact limsup_add_le_of_nat _ _
  · refine Eventually.of_forall fun L => lt_of_le_of_lt ?_ hb
    rw [avg_eq_prefix dep la c L hk]
    exact limsup_le_limsup (Eventually.of_forall fun _ => le_add_right le_rfl)

variable {M : Type} {τ : CodedSolution H R M}

/-- Across the full prior, only the initial restriction, sender
prescriptions and intervening decisions remain. First take the horizon
limsup at fixed cap, so comparison with least expected cost is valid. -/
theorem excess_le_decisions (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun L => limsup (fun n => decisionLosses dep la c L n hk
      (senderLoss dep la c L n hk)) atTop) atTop := by
  refine remove_tail (excess_tendsto dep la c hk) fun L => ?_
  exact (excess_le_prefix dep la c L hk hτ).trans (limsup_add_le_of_nat _ _)

/-- Full-prior counterpart of the evaluator's clipped playback minus
the physical floor. At L = 0 it clips at the physical miss rate.
The finite simulator also charges any unresolved roughness. -/
def arrivalGap (knobs : TightKnobs ℝ) (L : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  price dep la c L n (unifiedTightSolution dep la c knobs) -
    ∫⁻ ω, Arrival.prefixRate dep ω la c n knobs.speedBound ∂unifiedMeasure

/-- Decompose the measurable playback price minus the physical lower
bound. A loose lower bound and the unfixed continuation can both make
this number exceed the price of decisions through the horizon. -/
theorem arrivalGap_balance (L : ℝ≥0) (n : ℕ) :
    arrivalGap dep la c kn L n =
      (root dep la c kn.speedBound L n -
        ∫⁻ ω, Arrival.prefixRate dep ω la c n kn.speedBound ∂unifiedMeasure) +
      decisionLosses dep la c L n hk (senderLoss dep la c L n hk) +
      remainingLoss dep la c L n hk (handoversThrough (AlgConfig.ofDeployment dep) n) := by
  have ha := arrival_le_root dep la c kn.speedBound L n hk.speedBound_nonneg hk.speedBound_lt_one
  have hp := (value_order dep la c L n hk (handoversThrough (AlgConfig.ofDeployment dep) n)).2.2.2
  have hfin := ne_top_of_le_ne_top (cap_ne_top dep c L)
    (ha.trans ((root_le dep la c _ L n (live dep la c hk).property).trans (price_le_cap ..)))
  have decompose (a b d e : ℝ≥0∞) (hab : a ≤ b) (hde : b+d ≤ e) (ha' : a ≠ ⊤) :
      e - a = (b-a) + d + (e-(b+d)) := by
    calc
      _ = a + ((b-a) + d + (e-(b+d))) - a := by
        rw [← add_assoc,← add_assoc,add_tsub_cancel_of_le hab,add_tsub_cancel_of_le hde]
      _ = _ := ENNReal.add_sub_cancel_left ha'
  have hv : root dep la c kn.speedBound L n +
      decisionLosses dep la c L n hk (senderLoss dep la c L n hk) =
      value dep la c L n hk (handoversThrough (AlgConfig.ofDeployment dep) n) := by
    rw [decisionLosses,← add_assoc,telescope]
  unfold arrivalGap remainingLoss
  rw [decompose _ _ _ _ ha (hv.le.trans hp) hfin,hv]

private theorem decisions_le_min (L : ℝ≥0) (n : ℕ)
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      min (arrivalGap dep la c kn L n)
        (decisionLosses dep la c L n hk (fun j => senderCharge dep la c L n hk j (f j))) := by
  refine le_min ?_ (decisionLosses_le_forecasts dep la c L n hk f)
  rw [arrivalGap_balance dep la c hk L n]
  exact (le_add_left le_rfl).trans (le_add_right le_rfl)

/-- An alternative bound on decisions for use under the horizon limit.
Subtract the physical floor only after averaging over the whole prior.
At finite n this needs the startup allowance below. -/
def recurringGap (n : ℕ) : ℝ≥0∞ :=
  (∫⁻ ω, recurringPlaybackPrefix dep la c hk n ω ∂unifiedMeasure) / n -
    ∫⁻ ω, Arrival.prefixRate dep ω la c n kn.speedBound ∂unifiedMeasure

/-- Total weighted startup penalty that suffices on all prefixes. -/
def startupCharge (knobs : TightKnobs ℝ) : ℝ≥0∞ :=
  c.missed * ∫⁻ ω, startupAllowance dep la c knobs ω ∂unifiedMeasure

private theorem arrivalGap_le_recurring (L : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    arrivalGap dep la c kn L n ≤ recurringGap dep la c hk n + startupCharge dep la c kn / n := by
  let a := ∫⁻ ω, Arrival.prefixRate dep ω la c n kn.speedBound ∂unifiedMeasure
  let r := (∫⁻ ω, recurringPlaybackPrefix dep la c hk n ω ∂unifiedMeasure) / (n : ℝ≥0∞)
  let s := startupCharge dep la c kn / (n : ℝ≥0∞)
  have h : price dep la c L n (S) ≤ s + r := by
    refine (lintegral_mono (μ := unifiedMeasure)
      (fun ω => min_le_right (cap dep c L) (rate dep la c n (S) ω))).trans ?_
    have hi : (n : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
    unfold rate s r startupCharge
    simp only [ENNReal.ofReal_natCast,div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ hi,← add_mul]
    refine mul_le_mul_left ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top,← lintegral_add_left
      (f := fun ω => ↑c.missed * startupAllowance dep la c kn ω)
      (measurable_const.mul (measurable_startupAllowance dep la c kn))]
    refine lintegral_mono fun ω => ?_
    rw [accruedCost_eq_startup_add dep la c hk]
    exact add_le_add (mul_le_mul_right (startupOutputs_le dep la c hk n ω) _) le_rfl
  change price dep la c L n (S) - a ≤ r - a + s
  rw [tsub_le_iff_left,← add_assoc,add_comm _ s]
  exact h.trans (add_le_add le_rfl le_add_tsub)

omit [Fintype H] in
private theorem startup_tendsto (knobs : TightKnobs ℝ) :
    Tendsto (fun n : ℕ => startupCharge dep la c knobs / n) atTop (𝓝 0) := by
  have hf : startupCharge dep la c knobs ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (startupAllowance_finite dep la c knobs)
  simpa only [Function.comp_def,ENNReal.ofReal_natCast,ENNReal.div_top] using
    ENNReal.Tendsto.const_div (ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop)
      (Or.inr hf)

/-- Minimum of three bounds after taking full-prior expectations.
The recurring term requires the one-time allowance at finite horizons. -/
def decisionBound (L : ℝ≥0) (n : ℕ)
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) : ℝ≥0∞ :=
  min (recurringGap dep la c hk n) (min (arrivalGap dep la c kn L n)
    (decisionLosses dep la c L n hk (fun j => senderCharge dep la c L n hk j (f j))))

/-- In a short prefix even a large startup penalty must be retained
when using the recurring estimate. -/
theorem decisions_le_bound_add_startup (L : ℝ≥0) (n : ℕ) (hn : 0 < n)
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      decisionBound dep la c hk L n f + startupCharge dep la c kn / n := by
  have h := decisions_le_min dep la c hk L n f
  unfold decisionBound
  rw [← min_add_add_right]
  exact le_min ((h.trans (min_le_left _ _)).trans
    (arrivalGap_le_recurring dep la c hk L n hn)) (le_add_right h)

private theorem limsup_decisions_le (L : ℝ≥0)
    (f : ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) :
    limsup (fun n => decisionLosses dep la c L n hk (senderLoss dep la c L n hk)) atTop ≤
      limsup (fun n => decisionBound dep la c hk L n (f n)) atTop := by
  refine le_trans ?_ ((limsup_add_le_of_nat
    (fun n => decisionBound dep la c hk L n (f n))
    (fun n => startupCharge dep la c kn / n)).trans_eq ?_)
  · refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact decisions_le_bound_add_startup dep la c hk L n hn (f n)
  · rw [(startup_tendsto dep la c kn).limsup_eq,add_zero]

include hz in
/-- At a sufficient finite cap the long-run bound pays the explicit
tail once. Choosing the smallest expected bound does not require any
agent to observe the hidden world. -/
theorem excess_le_forecasts_and_tail (L : ℝ≥0) (hl : ENNReal.ofReal L₀ ≤ cap dep c L)
    (f : ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j)
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    limsup (fun n => decisionBound dep la c hk L n (f n)) atTop + ENNReal.ofReal U := by
  refine (excess_le_prefix dep la c L hk hτ).trans ((limsup_add_le_of_nat _ _).trans ?_)
  exact add_le_add (limsup_decisions_le dep la c hk L f) (limsup_excess_le dep la c hk hz L hl)

/-- Any observable square-integrable forecasts can replace the sender
terms. Their errors are charged against the corresponding action values.
The initial and between-handover losses are still payable. -/
theorem excess_le_decision_forecasts
    (f : ℝ≥0 → ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j)
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun L => limsup (fun n => decisionBound dep la c hk L n (f L n)) atTop) atTop := by
  refine (excess_le_decisions dep la c hk hτ).trans ?_
  exact liminf_le_liminf (Eventually.of_forall fun L => limsup_decisions_le dep la c hk L (f L))

end Unisono.Solutions.Tight.Bellman
