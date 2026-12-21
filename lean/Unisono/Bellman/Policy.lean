-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Solutions.Adaptive.UnifiedArrivalFloor
public import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
public import Unisono.Solutions.Adaptive.UnifiedTightRisk
import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
import Mathlib.Analysis.Convex.Integral

/-!
# Admissible continuations at a sender handover

Take the infimum over complete local policies *outside* the expectation.
Fixing the next prescription restricts the continuation set. Its increase
in value is the decision loss. This keeps signaling, repairs, changes to
future observations and charges settled after the horizon in the objective.

A common finite cap lets the same comparison work for both long-run cost
conventions. Only the comparison is clipped. The playback excess is paid
in full. The values here are variational quantities, not numerical estimates.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (handle_views_eq)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false

section Receiver
open ProbabilityTheory

/-- Shifting a standard normal by h costs h²/2 in the log bound.
Jensen is applied after this exact change of measure. -/
private theorem shifted_survival (m s h : ℝ) :
    ENNReal.ofReal (Real.exp (-Real.exp (m + s^2/2 - s*h) - h^2/2)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-Real.exp (m - s*x))) ∂(gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  let f := fun x : ℝ => -Real.exp (m - s*x) - h*x
  let z := fun x : ℝ => Real.exp (m - s*h) * Real.exp (-s*x)
  let g := fun x : ℝ => -z x - h*x - h^2/2
  have changeLaw : (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂γ) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-Real.exp (m - s*x))) ∂γ := by
    calc
      _ = ENNReal.ofReal (Real.exp (h^2/2)) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (f (x + h))) ∂γ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        dsimp only [f, g, z]
        rw [← Real.exp_add, show m - s*h + -s*x = m - s*(x+h) by ring]
        congr 2
        ring
      _ = _ := by
        rw [← lintegral_normal_shift h (f := fun x => ENNReal.ofReal (Real.exp (f x)))
          (by unfold f; fun_prop)]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        dsimp only [f]
        congr 2
        ring
  have hz : Integrable z γ :=
    (integrable_exp_mul_gaussianReal (-s)).const_mul _
  have hx : Integrable (fun x : ℝ => h*x) γ :=
    ((memLp_id_gaussianReal 1).integrable (by simp)).const_mul h
  have hn : Integrable (fun x => -z x) γ := hz.neg
  have hd : Integrable (fun x => -z x - h*x) γ := hn.sub hx
  have hg : Integrable g γ := hd.sub (integrable_const _)
  have he : Integrable (fun x => Real.exp (g x)) γ := by
    refine (integrable_exp_mul_gaussianReal (-h)).mono' (by unfold g z; fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpos : 0 < z x := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    exact Real.exp_le_exp.mpr (by unfold g; linarith only [hpos, sq_nonneg h])
  have hzmean : ∫ x, z x ∂γ = Real.exp (m + s^2/2 - s*h) := by
    have hmgf : (∫ x, Real.exp (-s*x) ∂γ) = Real.exp (s^2/2) := by
      simpa [mgf, γ] using mgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 1)) (-s)
    unfold z
    rw [integral_const_mul, hmgf, ← Real.exp_add]
    congr 1
    ring
  have hmean : ∫ x, g x ∂γ = -Real.exp (m + s^2/2 - s*h) - h^2/2 := by
    unfold g
    rw [integral_sub hd (integrable_const _), integral_sub hn hx,
      integral_neg, hzmean, integral_const_mul, integral_const]
    simp [γ]
  rw [← hmean, ← changeLaw, ← ofReal_integral_eq_lintegral_ofReal he
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le (f := g) Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _) hg he)

private theorem two_shifts (m a b k : ℝ) :
    ENNReal.ofReal (Real.exp (-Real.exp (m + (a^2 + b^2)*(1/2 - k)) -
      (a^2 + b^2)*k^2/2)) ≤
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.exp (m - a*x - b*y)))
      ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
  let d := m + b^2/2 - b*(k*b)
  let p := -(k*b)^2/2
  have split : ENNReal.ofReal (Real.exp (-Real.exp (m + (a^2 + b^2)*(1/2 - k)) -
      (a^2 + b^2)*k^2/2)) = ENNReal.ofReal (Real.exp p) *
        ENNReal.ofReal (Real.exp (-Real.exp (d + a^2/2 - a*(k*a)) - (k*a)^2/2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show m + (a^2 + b^2)*(1/2 - k) = d + a^2/2 - a*(k*a) by unfold d; ring]
    congr 2
    unfold p
    ring
  rw [split]
  refine le_trans (mul_le_mul_right (shifted_survival d a (k*a)) _) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => le_trans ?_ (shifted_survival (m - a*x) b (k*b))
  apply le_of_eq
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show d - a*x = m - a*x + b^2/2 - b*(k*b) by unfold d; ring]
  congr 2
  unfold p
  ring

variable [pop : WorldPrior ℝ]

/-- Unconditional probability from the least favorable value of the
bounded driver, integrating both the host score and the selected mark. -/
theorem callbackMissLower_le {t : ℝ} (ht : 0 < t) (k : ℝ) :
    ENNReal.ofReal (callbackMissLower t k) ≤
      ∫⁻ x, rxSampleMissProbAt x t ∂(gaussianReal 0 1) := by
  have hv : callbackVariance = pop.callback.slope^2 + pop.callback.logSd^2 := by
    change pop.callback.slope * pop.callback.slope * 1 +
      pop.callback.logSd * pop.callback.logSd = _
    rw [mul_one, sq, sq]
  change ENNReal.ofReal (Real.exp (-Real.exp (callbackLogRatio t + callbackVariance *
    (1 / (1+1) - k)) - callbackVariance * (k*k) / (1+1))) ≤ _
  rw [hv, one_add_one_eq_two, ← sq k]
  refine le_trans (two_shifts (callbackLogRatio t) pop.callback.slope pop.callback.logSd k) ?_
  refine lintegral_mono fun x => lintegral_mono fun y => le_of_eq ?_
  change ENNReal.ofReal (Real.exp (-Real.exp (Real.log t + 1 - Real.log pop.callback.median -
    pop.callback.slope*x - pop.callback.logSd*y))) = _
  unfold rxCbScaleLo PathSample.logNorm
  rw [← Real.exp_add, show Real.log t + 1 - Real.log pop.callback.median -
      pop.callback.slope*x - pop.callback.logSd*y = Real.log t -
    (Real.log pop.callback.median + pop.callback.slope*x + pop.callback.logSd*y + -1) by ring,
    Real.exp_sub, Real.exp_log ht]

omit pop in
private theorem fold_samples (f : ℕ → ℝ) (n : ℕ) :
    (List.range n).foldl (fun acc j => acc + f j) 0 = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; rfl

variable {H : Type} {R : ℕ} (dep : Deployment H R) (c : Weights)

theorem receiverRate_le (r : Fin R) (tilt : ℝ → ℝ) :
    (c.missed : ℝ≥0∞) * ENNReal.ofReal (receiverRate dep.rate (dep.speakerLead r)
      (dep.devBlockSize (some (dep.device r))) tilt) ≤ unifiedRxSpeakerFloor dep c r := by
  have hmp : MeasurePreserving (fun θ : HyperSpace H R => θ (.xiHostOs (dep.host r)))
      hyperMeasure (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi hyperCoordLaw (.xiHostOs (dep.host r))
  have heq : unifiedRxSpeakerFloor dep c r =
      ∫⁻ x, unifiedRxSpeakerFloorAt dep c r x ∂(gaussianReal 0 1) :=
    hmp.lintegral_comp (measurable_unifiedRxSpeakerFloorAt dep c r)
  rw [heq]
  unfold unifiedRxSpeakerFloorAt unifiedRxRateAt
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun _ _ => measurable_rxSampleMissProbAt _)]
  let B := dep.devBlockSize (some (dep.device r))
  let t := fun j : ℕ => Real.exp maxClockLogRate * (dep.speakerLead r + j / dep.rate)
  have ht (j : ℕ) : 0 < t j :=
    mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg (dep.speakerLead_pos r)
      (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le))
  let f := fun j : ℕ => callbackMissLower (t j) (tilt (t j))
  have hf (j : ℕ) : 0 ≤ f j := (Real.exp_pos _).le
  have hr : receiverRate dep.rate (dep.speakerLead r) B tilt =
      dep.rate * Real.exp (-maxClockLogRate) / B * ∑ j ∈ range B, f j := by
    rw [← fold_samples]
    dsimp only [f, t]
    rw [← maxClockLogRateK_eq]
    rfl
  rw [hr, ENNReal.ofReal_mul (div_nonneg (mul_nonneg dep.rate_pos.le
      (Real.exp_pos _).le) (Nat.cast_nonneg _)), ENNReal.ofReal_sum_of_nonneg (fun j _ => hf j)]
  exact mul_le_mul_right (mul_le_mul_right
    (sum_le_sum fun j _ => callbackMissLower_le (ht j) (tilt (t j))) _) _

end Receiver

section Outage
open ProbabilityTheory
open Unisono.Solutions.Adaptive.Unified (gaussianReal_Iic_eq_Ioi_neg)

/-- Use the same central Gaussian calculation as the synchronization
gate. Only a lower bound on the mass of the mark interval is needed. -/
theorem centralMarkMass_le (pairs : ℕ) :
    ENNReal.ofReal (centralMarkMass Real.pi pairs) ≤ gaussianReal 0 1 (Set.Icc (-1) 1) := by
  let γ := gaussianReal 0 1
  have h : Set.Icc (-1 : ℝ) 1 ∪ (Set.Iic (-1) ∪ Set.Ioi 1) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Iic, Set.mem_Ioi,
      Set.mem_univ, iff_true]
    rcases le_total x (-1) with hx|hx
    · exact Or.inr (Or.inl hx)
    rcases le_or_gt x 1 with h'|h'
    · exact Or.inl ⟨hx, h'⟩
    · exact Or.inr (Or.inr h')
  have hprob := (measureReal_union_le (μ := γ) (Set.Icc (-1) 1)
    (Set.Iic (-1) ∪ Set.Ioi 1)).trans (add_le_add le_rfl (measureReal_union_le _ _))
  have hs : γ.real (Set.Ioi 1) = γ.real (Set.Iic (-1)) := by
    unfold Measure.real
    rw [gaussianReal_Iic_eq_Ioi_neg, neg_neg]
  rw [h, probReal_univ, hs] at hprob
  have htail : γ.real (Set.Iic (-1)) ≤ centralCdfUpper Real.pi (-1) pairs :=
    (centralCdfUpper_bounds _ _).1
  refine ENNReal.ofReal_le_of_le_toReal ?_
  change max 0 (1 - (1+1) * centralCdfUpper Real.pi (-1) pairs) ≤ γ.real (Set.Icc (-1) 1)
  exact max_le measureReal_nonneg (by linarith only [htail, hprob])

theorem outageSlots_eq {u : ℝ} (hu : u < 1) : outageSlots u = remWinSize u := by
  rw [outageSlots, ceilSlots_eq, remWinSize, ite_eq_left hu]
  rfl

variable [pop : WorldPrior ℝ]

theorem outageExposure_eq (net : ℝ) : outageExposure net = outageMassLo net := by
  unfold outageExposure
  dsimp only
  rw [sigmoidK_eq]
  rfl

variable {H : Type} {R : ℕ} (dep : Deployment H R) (c : Weights) (u : ℝ)

theorem outagePrice_eq (hu : u < 1) :
    outagePrice dep.rate u c.missed c.latency =
      remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate) / (remWinSize u : ℝ) := by
  unfold outagePrice remoteUnitCost
  dsimp only
  rw [outageSlots_eq hu, ← maxClockLogRateK_eq, ← one_add_one_eq_two]
  rfl

theorem outageProbability_le (hu : u < 1) (pairs : ℕ) (net : ℝ) :
    ENNReal.ofReal (outageProbability dep.rate u (centralMarkMass Real.pi pairs) net) ≤
      outageWinProbAt dep u net := by
  let q := centralMarkMass Real.pi pairs
  have hq : 0 ≤ q := le_max_left ..
  have he : outageProbability dep.rate u q net = q^6 * Real.exp (-switchMassHi) *
      (outageMassLo net * Real.exp (-outageMassLo net -
        (remoteBlockDur dep u + remoteLatencyThreshold) / outageD1Lo net)) := by
    unfold outageProbability remoteBlockDur remoteLookback
    dsimp only
    rw [outageSlots_eq hu, outageExposure_eq, ← maxClockLogRateK_eq,
      show q^6 = q*q*q*(q*q*q) by ring]
    rfl
  rw [he, ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.exp_pos _).le),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq]
  exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' (centralMarkMass_le pairs) 6) _) _

end Outage

section Comparison
variable [pop : WorldPrior ℝ] [TimingSupport pop]

variable {H : Type} {R : ℕ} {M : Type} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (u : ℝ) (L : ℝ≥0) (n : ℕ)

/-- Raising the truncation above the physical miss cap is allowed even
when the missed-sample price is zero. -/
def cap : ℝ≥0∞ :=
  max (ENNReal.ofReal (playbackRateCap c.missed dep.rate)) L

omit [DecidableEq H] pop in
theorem cap_ne_top : cap dep c L ≠ ⊤ :=
  (max_lt ENNReal.ofReal_lt_top ENNReal.coe_lt_top).ne

def rate (τ : CodedSolution H R M) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  w.accruedCost (τ.plays w la) c n / ENNReal.ofReal (n : ℝ)

def clipped (τ : CodedSolution H R M) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  min (cap dep c L) (rate dep la c n τ p)

def price (τ : CodedSolution H R M) : ℝ≥0∞ :=
  ∫⁻ p, clipped dep la c L n τ p ∂unifiedMeasure

def excess (τ : CodedSolution H R M) : ℝ≥0∞ :=
  ∫⁻ p, rate dep la c n τ p - cap dep c L ∂unifiedMeasure

theorem measurable_clipped {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c u M τ) :
    Measurable (clipped dep la c L n τ) :=
  measurable_const.min ((hτ.measurableAccrued n).div_const _)

theorem price_le_cap (τ : CodedSolution H R M) :
    price dep la c L n τ ≤ cap dep c L := by
  refine (lintegral_mono fun _ => min_le_left ..).trans ?_
  rw [lintegral_const,measure_univ,mul_one]

/-- The terminal price and overflow recover the original average
expected cost, including the full unbounded tail. -/
theorem avg_eq {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c u M τ) :
    τ.avgExpectedCost unifiedMeasure (unifiedWorld dep) la c =
      limsup (fun k => price dep la c L k τ + excess dep la c L k τ) atTop := by
  unfold CodedSolution.avgExpectedCost
  have hm : Monotone (fun T => ∫⁻ p, (unifiedWorld dep p).accruedCost
      (τ.plays (unifiedWorld dep p) la) c T ∂unifiedMeasure) :=
    fun _ _ h => lintegral_mono fun _ => World.accruedCost_monotone _ _ _ h
  rw [Streaming.longRun_eq_nat hm]
  apply limsup_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have ht : (ENNReal.ofReal (k : ℝ))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by exact_mod_cast hk)).ne'
  unfold price excess
  rw [← lintegral_add_left (measurable_clipped dep la c u L k hτ),
    div_eq_mul_inv, ← lintegral_mul_const' _ _ ht]
  refine lintegral_congr fun p => ?_
  change rate dep la c k τ p = min _ _ + _
  rcases le_total (cap dep c L) (rate dep la c k τ p) with h|h
  · rw [min_eq_left h,add_tsub_cancel_of_le h]
  · rw [min_eq_right h,tsub_eq_zero_of_le h,add_zero]

/-- Leave the message type unrestricted, as in `UnifiedCompared`. -/
def root : ℝ≥0∞ :=
  ⨅ (A : Type) (τ : CodedSolution H R A) (_ : UnifiedCompared dep la c u A τ),
    price dep la c L n τ

theorem root_le {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c u M τ) :
    root dep la c u L n ≤ price dep la c L n τ :=
  iInf_le_of_le M (iInf_le_of_le τ (iInf_le_of_le hτ le_rfl))

theorem arrival_le_root (hu : 0 ≤ u) (hu' : u < 1) :
    (∫⁻ p, Arrival.prefixRate dep p la c n u ∂unifiedMeasure) ≤ root dep la c u L n := by
  refine le_iInf fun A => le_iInf fun τ => le_iInf fun hτ => lintegral_mono_ae ?_
  have hcap : ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate) ≤
      cap dep c L := by
    unfold cap
    rw [← maxClockLogRateK_eq]
    exact le_max_left ..
  filter_upwards [hτ.withinStep] with p hp
  exact min_le_min hcap (ENNReal.div_le_div_right
    (Arrival.prefixCharge_le dep p la τ hτ.carriesFrames c n hu hu' hp) _)

/-- Optimize the clipped prefix over all admissible policies before
taking the horizon limit. This requires no closed-form analytic floor. -/
def rootLimit : ℝ≥0∞ := limsup (root dep la c u L) atTop

theorem arrivalLimit_le_rootLimit (hu : 0 ≤ u) (hu' : u < 1) :
    Arrival.arrivalLimit dep la c u ≤ rootLimit dep la c u L := by
  unfold Arrival.arrivalLimit rootLimit
  have h : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  refine le_trans ?_ (h.limsup_comp_le_limsup (u := root dep la c u L))
  refine limsup_le_limsup ?_
  filter_upwards with k
  have hk := arrival_le_root dep la c u L (k+1) hu hu'
  rw [Nat.cast_add,Nat.cast_one] at hk
  exact hk

/-- A callback that arrives too late forces a miss no matter which
policy is chosen. Its charge fits below the comparison cap, so even
optimizing separately at each horizon cannot avoid the receiver floor. -/
theorem receiver_le_rootLimit : unifiedRxXrunFloor dep c ≤ rootLimit dep la c u L := by
  refine unifiedRxXrunFloor_le_of_prefix dep la c _ ?_
  intro obs hb hp
  have h : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  refine le_trans ?_ (h.limsup_comp_le_limsup (u := root dep la c u L))
  refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
  change _ ≤ root dep la c u L (k + 1)
  refine le_iInf fun _ => le_iInf fun τ => le_iInf fun _ => lintegral_mono fun p => ?_
  refine le_min ((hb k p).trans ?_) ?_
  · have hcap : ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate) ≤
        cap dep c L := by
      rw [← maxClockLogRateK_eq]
      exact le_max_left ..
    refine le_trans ?_ hcap
    rw [mul_assoc, ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_self maxClockLogRate_pos.le)) dep.rate_pos.le)) _
  · unfold rate
    rw [Nat.cast_add, Nat.cast_one]
    refine (hp τ k p).trans (ENNReal.div_le_div_right ?_ _)
    unfold World.accruedCost
    exact le_add_right le_add_self

theorem rootLimit_pos (hR : 0 < R) (hm : 0 < c.missed) : 0 < rootLimit dep la c u L :=
  (unifiedRxXrunFloor_pos dep hR hm).trans_le (receiver_le_rootLimit dep la c u L)

/-- An evaluable floor on the policy comparison. Each receiver may
choose its shift as a function of the slack at each sample. -/
theorem receiverRate_le_rootLimit (tilt : Fin R → ℝ → ℝ) :
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) *
        ENNReal.ofReal (receiverRate dep.rate (dep.speakerLead r)
          (dep.devBlockSize (some (dep.device r))) (tilt r)) ≤ rootLimit dep la c u L := by
  refine le_trans ?_ (receiver_le_rootLimit dep la c u L)
  rw [unifiedRxXrunFloor_eq_avg]
  exact mul_le_mul_right (sum_le_sum fun r _ => receiverRate_le dep c r (tilt r)) _

theorem rootLimit_le_leastExpectedCost {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c u M τ) :
    rootLimit dep la c u L ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
  unfold rootLimit
  refine (limsup_le_limsup (Eventually.of_forall fun k => root_le dep la c u L k hτ)).trans ?_
  exact τ.limsup_lintegral_le_leastExpectedCost_of_part tendsto_natCast_atTop_atTop
    (cap_ne_top dep c L) (fun _ _ => min_le_left ..) (fun _ _ => le_rfl)
    (Eventually.of_forall fun _ _ => min_le_right ..)

/-! ## One local prescription at a time -/

section Decisions
variable [Fintype H] {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

/-- Use the controller's message type only after the initial restriction.
The initial loss includes the price of that restriction. -/
abbrev Policy (kn : TightKnobs ℝ) :=
  {τ : CodedSolution H R (AlgMsg H R ℝ) // UnifiedCompared dep la c kn.speedBound _ τ}

def live : Policy dep la c kn :=
  ⟨unifiedTightSolution dep la c kn, unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg⟩

/-- A prescription is a function of a local history, fixed in advance.
Two prescriptions agree if they act alike on every input at this handover. -/
def agrees (b : ℕ) (τ π : Policy dep la c kn) : Prop :=
  ∀ p, τ.val dep.sender (handoverView dep la c hk b p) =
    π.val dep.sender (handoverView dep la c hk b p)

/-- All candidates share the actual run up to, but excluding, the next
handover. Requiring earlier prescriptions too records any action fields
ignored by the transition. This is a constraint on whole policies, never
an additional input to a node. -/
def before (b : ℕ) (τ : Policy dep la c kn) : Prop :=
  (∀ p j, j ≤ handoverStep dep la c hk p b →
    τ.val.states (unifiedWorld dep p) la j =
      (unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la j) ∧
  ∀ k < b, agrees dep la c hk k τ (live dep la c hk)

theorem live_before (b : ℕ) : before dep la c hk b (live dep la c hk) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

/-- The filter's input is actually common to all these continuations.
The event is appended before any outgoing action can affect the view. -/
theorem common_view (b : ℕ) {τ : Policy dep la c kn} (h : before dep la c hk b τ)
    (p : UnifiedSpace H R) :
    (τ.val.states (unifiedWorld dep p) la (handoverStep dep la c hk p b + 1)).views dep.sender =
      handoverView dep la c hk b p := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let j := handoverStep dep la c hk p b
  have he : earliest ((σ.states w la j).toState.key w) (σ.states w la j).toState.due =
      some (.handed b) :=
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).2
  change (τ.val.states w la (j+1)).views dep.sender = (σ.states w la (j+1)).views dep.sender
  rw [CodedSolution.states, h.1 p j le_rfl, CodedSolution.states]
  change ((σ.states w la j).step τ.val w la).views _ = _
  simp only [CodedState.step, he, handle_views_eq]

def afterAction (b : ℕ) (π τ : Policy dep la c kn) : Prop :=
  before dep la c hk b τ ∧ agrees dep la c hk b τ π

private theorem handover_strict (p : UnifiedSpace H R) :
    StrictMono (handoverStep dep la c hk p) := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  have mono : Monotone fun m => (σ.states w la m).handedNext := by
    refine monotone_nat_of_le_succ fun m => ?_
    rcases handedNext_succ σ w la m with he | ⟨_,he⟩
    · exact he.ge
    · exact (Nat.le_succ _).trans he.ge
  have eq (k) : (σ.states w la (handoverStep dep la c hk p k)).handedNext = k :=
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la k)).1
  exact fun _ _ hij => lt_of_not_ge fun h =>
    hij.not_ge ((eq _).ge.trans ((mono h).trans (eq _).le))

private theorem next_after (b : ℕ) {τ : Policy dep la c kn}
    (h : before dep la c hk (b+1) τ) :
    afterAction dep la c hk b (live dep la c hk) τ := by
  exact ⟨⟨fun p j hj => h.1 p j
    (hj.trans ((handover_strict dep la c hk p).monotone (Nat.le_succ b))),
    fun k hk' => h.2 k (Nat.lt_succ_of_lt hk')⟩,h.2 _ (Nat.lt_succ_self b)⟩

def value (b : ℕ) : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : before dep la c hk b τ, price dep la c L n τ.val

def actionValue (b : ℕ) (π : Policy dep la c kn) : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : afterAction dep la c hk b π τ, price dep la c L n τ.val

/-- Bellman minimization over feasible prescriptions with a new
continuation search for each. No measurable optimizer or pasting of
distributed policies on a hidden event is required. -/
theorem value_eq_iInf (b : ℕ) :
    value dep la c L n hk b =
      ⨅ π, ⨅ _ : before dep la c hk b π, actionValue dep la c L n hk b π := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le h.1 le_rfl)
  · exact le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h
      (iInf_le_of_le τ (iInf_le_of_le (show afterAction dep la c hk b τ τ from
        ⟨h,fun _ => rfl⟩) le_rfl)))

def chosenValue (b : ℕ) : ℝ≥0∞ :=
  actionValue dep la c L n hk b (live dep la c hk)

theorem value_order (b : ℕ) :
    root dep la c kn.speedBound L n ≤ value dep la c L n hk b ∧
    value dep la c L n hk b ≤ chosenValue dep la c L n hk b ∧
    chosenValue dep la c L n hk b ≤ value dep la c L n hk (b+1) ∧
    value dep la c L n hk b ≤ price dep la c L n (unifiedTightSolution dep la c kn) := by
  refine ⟨le_iInf fun τ => le_iInf fun _ => root_le dep la c _ L n τ.property,?_,?_,?_⟩
  · rw [value_eq_iInf]
    exact iInf_le_of_le (live dep la c hk) (iInf_le_of_le (live_before dep la c hk b) le_rfl)
  · exact le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le (next_after dep la c hk b h) le_rfl)
  · exact iInf_le_of_le (live dep la c hk) (iInf_le_of_le (live_before dep la c hk b) le_rfl)

/-- Loss from fixing the sender's rule with all subsequent choices
reoptimized. The next term fixes the rest of the block's history. -/
def senderLoss (b : ℕ) : ℝ≥0∞ :=
  chosenValue dep la c L n hk b - value dep la c L n hk b

def betweenLoss (b : ℕ) : ℝ≥0∞ :=
  value dep la c L n hk (b+1) - chosenValue dep la c L n hk b

def initialLoss : ℝ≥0∞ :=
  value dep la c L n hk 0 - root dep la c kn.speedBound L n

def remainingLoss (B : ℕ) : ℝ≥0∞ :=
  price dep la c L n (unifiedTightSolution dep la c kn) - value dep la c L n hk B

/-- Any replacement for the sender terms must still pay for the
unexamined earlier and later decisions. No terminal convergence is assumed. -/
def losses (B : ℕ) (sender : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    (∑ b ∈ range B, (sender b + betweenLoss dep la c L n hk b)) +
    remainingLoss dep la c L n hk B + excess dep la c L n (unifiedTightSolution dep la c kn)

theorem telescope (B : ℕ) :
    root dep la c kn.speedBound L n + initialLoss dep la c L n hk +
      (∑ b ∈ range B, (senderLoss dep la c L n hk b + betweenLoss dep la c L n hk b)) =
        value dep la c L n hk B := by
  induction B with
  | zero =>
    rw [range_zero,sum_empty,add_zero,initialLoss,
      add_tsub_cancel_of_le (value_order dep la c L n hk 0).1]
  | succ b ih =>
    obtain ⟨_,h,h',_⟩ := value_order dep la c L n hk b
    rw [sum_range_succ,← add_assoc,ih,senderLoss,betweenLoss,← add_assoc,
      add_tsub_cancel_of_le h,add_tsub_cancel_of_le h']

/-- Exact finite-horizon accounting. The horizon determines which
frames and outputs accrue, never a truncation of the controller's run. -/
theorem price_balance (B : ℕ) :
    let σ := unifiedTightSolution dep la c kn
    price dep la c L n σ + excess dep la c L n σ =
      root dep la c kn.speedBound L n +
        losses dep la c L n hk B (senderLoss dep la c L n hk) := by
  dsimp only [losses]
  rw [← add_assoc,← add_assoc,← add_assoc,telescope,remainingLoss,
    add_tsub_cancel_of_le (value_order dep la c L n hk B).2.2.2]

/-- A bound against every admissible networked competitor and both
cost conventions. The cutoff may grow with the time horizon. -/
theorem excess_le_losses (B : ℕ → ℕ) {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    limsup (fun k => losses dep la c L k hk (B k) (senderLoss dep la c L k hk)) atTop := by
  rw [tsub_le_iff_left,avg_eq dep la c kn.speedBound L
    (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg)]
  have h := rootLimit_le_leastExpectedCost dep la c kn.speedBound L hτ
  refine le_trans ?_ ((limsup_add_le_of_nat _ _).trans (add_le_add h le_rfl))
  exact (limsup_congr (Eventually.of_forall fun k => price_balance dep la c L k hk (B k))).le

end Decisions

/-- The remote and receiver charges overlap with each other and
with arrivals. The analytic comparison and the clipped policy
comparison are both lower bounds on the same unconditional cost. -/
def floor : ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u) (rootLimit dep la c u L)

theorem floor_pos (hR : 0 < R) (hm : 0 < c.missed) : 0 < floor dep la c u L :=
  (rootLimit_pos dep la c u L hR hm).trans_le (le_max_right ..)

/-- Average the evaluable outage contribution over the full joint
network field. The policy does not observe this field. The evaluator
uses the same pair scores as the propagation draws. -/
theorem outage_le_floor (hu : u < 1) (pairs : ℕ) :
    (∫⁻ mc : MacroSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if dep.host r ≠ dep.sender then
        ENNReal.ofReal (outagePrice dep.rate u c.missed c.latency) *
          ENNReal.ofReal (outageProbability dep.rate u (centralMarkMass Real.pi pairs)
            (xiPairNetMc mc dep.sender (dep.host r)))
      else 0 ∂macroMeasure) ≤ floor dep la c u L := by
  refine le_trans ?_ (le_max_left ..)
  refine lintegral_mono fun mc => mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  refine le_trans ?_ (le_max_right ..)
  unfold unifiedRemoteSpeakerFloorAt
  split
  · rename_i h
    rw [ite_eq_left ⟨h, hu⟩, outagePrice_eq dep c u hu]
    exact mul_le_mul_right (outageProbability_le dep u hu pairs _) _
  · exact zero_le

theorem arrivalFloor_le_floor (hu : 0 ≤ u) (hu' : u < 1) :
    Arrival.arrivalFloor dep la c u ≤ floor dep la c u L :=
  max_le_max le_rfl (arrivalLimit_le_rootLimit dep la c u L hu hu')

theorem floor_le_leastExpectedCost {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c u M τ) :
    floor dep la c u L ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c :=
  max_le hτ.nonGaugeFloor_le_leastExpectedCost (rootLimit_le_leastExpectedCost dep la c u L hτ)

end Comparison
end Unisono.Solutions.Tight.Bellman
