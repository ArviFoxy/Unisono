-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.RunEstimate

/-!
# Savings from played samples

Each covered output earns one miss price against silence. Compare
the issued commands with the actual device outcomes before taking
the expectation and the long-run margin.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.CleanWindows

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

def covered (a : ℕ → Bool) (n : ℕ) : ℝ :=
  Gap.occurrences n fun k => !a k

theorem optimum_eq (m : ℝ) (a : ℕ → Bool) (n : ℕ) :
    Gap.optimum m a n = m * n - m * covered a n := by
  have h : Gap.occurrences n a + covered a n = n := by
    rw [covered,Gap.occurrences,Gap.occurrences,← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => (1 : ℝ)) fun k _ => ?_).trans (by simp)
    cases a k <;> simp
  rw [Gap.optimum,eq_sub_iff_add_eq,← mul_add,h]

theorem union_le {m : ℝ} (hm : 0 ≤ m) (a b : ℕ → Bool) (n : ℕ) :
    Gap.optimum m (fun k => a k || b k) n ≤ Gap.optimum m a n + Gap.optimum m b n := by
  simp only [Gap.optimum,← mul_add,Gap.occurrences,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) hm
  by_cases ha : a k <;> by_cases hb : b k <;> norm_num [ha,hb]

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn
local notation "M" => (c.missed : ℝ)

/-- Read the command before the device deadline check or the actual
playback after that check. Both come from the implemented receiver. -/
def mask (issued : Bool) (p : UnifiedSpace H R) (r : Fin R) : ℕ → Bool :=
  if issued then fun k => !commandState dep la c hk p r (k+1) else receiverClosed dep la c hk p r

theorem mask_eq (p : UnifiedSpace H R) (r : Fin R) :
    mask dep la c hk false p r =
      fun k => mask dep la c hk true p r k || callbackClosed ((W p).speaker r) k := by
  funext k
  have hx : ((S).plays (W p) la r k).isSome =
      (commandState dep la c hk p r (k+1) && !callbackClosed ((W p).speaker r) k) :=
    congrFun (commandState_played dep la c hk p r) (k+1)
  apply Bool.eq_iff_iff.mpr
  change receiverClosed dep la c hk p r k ↔
    (!commandState dep la c hk p r (k+1) || callbackClosed ((W p).speaker r) k)
  rw [receiverClosed_iff]
  revert hx
  cases commandState dep la c hk p r (k+1) <;>
    cases callbackClosed ((W p).speaker r) k <;>
    cases (S).plays (W p) la r k <;> simp

variable (issued : Bool)

section Forecast

variable (T : Time) (r : Fin R) (k : ℕ)
local notation "U" => UnifiedSpace H R
local notation "K" => fun p => speakerSampleCount dep p r T
local notation "a" => fun p => mask dep la c hk issued p r
local notation "F" => Decision.history dep la c hk r k

/-- One future bit, clipped to the slots actually scored. Include
the event that the current slot precedes T inside the prediction. -/
def outcome (p : U) : ℝ :=
  if k < (K) p ∧ !((a) p k) then 1 else 0

private theorem open_set :
    MeasurableSet {p : U | !((a) p k)} := by
  cases issued
  case true =>
    simp only [mask,↓reduceIte,Bool.not_not]
    exact measurableSet_eq_fun (commandState_measurable dep la c hk r (k+1)) measurable_const
  simp only [mask,Bool.false_eq_true,↓reduceIte]
  convert state_true dep la c (kn := kn) r (k+1) using 1
  ext p
  simp only [Set.mem_ofPred_eq,Bool.not_eq_true',Gap.state,Option.isSome_iff_ne_none]
  exact Bool.eq_false_iff.trans (not_congr (receiverClosed_iff dep la c hk p r k))

private theorem measurable_outcome : Measurable (outcome dep la c hk issued T r k) := by
  let event (n : ℕ) (p : U) : ℝ := if k < n ∧ !((a) p k) then 1 else 0
  have hm (n : ℕ) : Measurable (event n) :=
    Measurable.ite ((MeasurableSet.const _).inter (open_set dep la c hk issued r k))
      measurable_const measurable_const
  exact Measurable.find (f := event) (p := fun n p => T ≤ ((W p).speaker r).out n)
    hm (fun n => measurableSet_le measurable_const
      ((Adaptive.Unified.unifiedWorld_measurableWorld dep).out r n))
    (fun p => exists_out_ge dep p r T)

local notation "Y" => outcome dep la c hk issued T r k

theorem outcome_mem : MemLp (Y) 2 unifiedMeasure := by
  refine MemLp.of_bound (measurable_outcome dep la c hk issued T r k).aestronglyMeasurable 1
    (Eventually.of_forall fun p => ?_)
  unfold outcome
  split <;> norm_num

/-- Receiver information at the current request, with neither the
next failure nor the number of outputs before T available as inputs. -/
def posterior : U → ℝ := unifiedMeasure[(Y) | (F)]

theorem prediction_mse {f : U → ℝ}
    (ho : StronglyMeasurable[(F)] f) (hf : MemLp f 2 unifiedMeasure) :
    let q := posterior dep la c hk issued T r k
    mse (Y) f = mse (Y) q + mse q f :=
  projection_mse (Decision.history_le dep la c hk r k)
    (outcome_mem dep la c hk issued T r k) ho hf

private theorem slots (p : U) :
    ENNReal.ofReal (covered ((a) p) ((K) p)) =
      ∑' i, ENNReal.ofReal (outcome dep la c hk issued T r i p) := by
  rw [tsum_eq_sum (s := range ((K) p)) (fun i hi => by
    simp only [mem_range] at hi
    simp only [outcome,hi,false_and,↓reduceIte,ENNReal.ofReal_zero]), covered, Gap.occurrences,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> norm_num)]
  refine sum_congr rfl fun i hi => ?_
  simp only [outcome,mem_range.mp hi,true_and]

/-- Expected covered slots, obtained by predicting a bit at each actual
request. The sum has a fixed index set even with random clock offsets. -/
def forecast : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (∫ p, posterior dep la c hk issued T r k p ∂unifiedMeasure)

theorem forecast_eq :
    forecast dep la c hk issued T r =
      ∫⁻ p, ENNReal.ofReal (covered ((a) p) ((K) p)) ∂unifiedMeasure := by
  simp_rw [slots dep la c hk issued T r]
  rw [lintegral_tsum (f := fun i p => ENNReal.ofReal (outcome dep la c hk issued T r i p))
    (fun i => (measurable_outcome dep la c hk issued T r i).ennreal_ofReal.aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [posterior,integral_condExp (Decision.history_le dep la c hk r i)]
  exact ofReal_integral_eq_lintegral_ofReal
    ((outcome_mem dep la c hk issued T r i).integrable (by norm_num))
    (Eventually.of_forall fun p => by change 0 ≤ _; unfold outcome; split <;> norm_num)

end Forecast

section Savings
variable (T : Time)
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "U" => UnifiedSpace H R
local notation "playsOf" => fun (p : U) => CodedSolution.plays (S) (W p) la
local notation "K" => fun (p : U) r => speakerSampleCount dep p r T
local notation "rejected" => fun p r => mask dep la c hk issued p r

/-- Gross savings on played outputs. -/
def earnedAt (p : U) (r : Fin R) : ℝ :=
  (M) * covered ((rejected) p r) ((K) p r)

private theorem earnedAt_bounds (p : U) (r : Fin R) :
    earnedAt dep la c hk issued T p r ∈ Set.Icc (0 : ℝ) ((M)*((K) p r)) := by
  refine ⟨mul_nonneg c.missed.coe_nonneg ?_, ?_⟩
  · unfold covered Gap.occurrences
    exact sum_nonneg fun _ _ => by split <;> norm_num
  · have h := Gap.optimum_nonneg ((rejected) p r) ((K) p r) c.missed.coe_nonneg
    rw [optimum_eq] at h
    exact sub_nonneg.mp h

def revenue (p : U) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (earnedAt dep la c hk issued T p r)

/-- Expected credit from the conditional probability of playing each slot.
The random horizon stays inside the events. -/
def expected : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, (c.missed : ℝ≥0∞) * forecast dep la c hk issued T r

theorem expected_eq :
    expected dep la c hk issued T = ∫⁻ p, revenue dep la c hk issued T p ∂unifiedMeasure := by
  let z := fun (r : Fin R) (p : U) => ENNReal.ofReal (covered ((rejected) p r) ((K) p r))
  have hm (r) : Measurable (z r) := by
    unfold z
    simp_rw [slots dep la c hk issued T r]
    exact Measurable.tsum (fun k => (measurable_outcome dep la c hk issued T r k).ennreal_ofReal)
  have he (r : Fin R) (p : U) : ENNReal.ofReal (earnedAt dep la c hk issued T p r) =
      (c.missed : ℝ≥0∞) * z r p := by
    rw [earnedAt,ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal]
  have hs (r) : Measurable fun p => ENNReal.ofReal (earnedAt dep la c hk issued T p r) := by
    simp_rw [he]
    exact measurable_const.mul (hm r)
  unfold expected revenue
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun r _ => hs r),
    lintegral_finsetSum _ (fun r _ => hs r)]
  refine congrArg _ (sum_congr rfl fun r _ => ?_)
  simp_rw [he]
  rw [lintegral_const_mul _ (hm r),forecast_eq]

/-- A covered output may still skip source samples. -/
def extra (p : U) (r : Fin R) : ℝ :=
  let N := speakerSampleCount dep p r T
  let x := (playsOf) p r
  (M) * Gap.skips N x

omit [Fintype H] in
private theorem extra_nonneg (p : U) (r : Fin R) : 0 ≤ extra dep la c (kn := kn) T p r :=
  mul_nonneg c.missed.coe_nonneg (sum_nonneg fun _ _ => by split <;> positivity)

theorem balance (p : U) (r : Fin R) :
    Gap.bill ((K) p r) (M) ((playsOf) p r) + earnedAt dep la c hk false T p r =
      (M)*((K) p r) + extra dep la c (kn := kn) T p r := by
  rw [receiver_service_eq dep la c hk]
  unfold opportunityLoss
  rw [optimum_eq (M) (receiverClosed dep la c hk p r)]
  simp only [extra,earnedAt,mask,Bool.false_eq_true,↓reduceIte]
  ring

omit [Fintype H] in
theorem silence_by_speaker (p : U) :
    (W p).accruedCost ((Z).plays (W p) la) c T =
      (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((M)*((K) p r)) := by
  rw [silence_eq,World.accruedOutputs,mul_left_comm,mul_sum]
  simp_rw [← speakerSampleCount_eq_tsum, ENNReal.ofReal_mul c.missed.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]

theorem expected_le :
    expected dep la c hk issued T ≤ silencePrefix dep la c T := by
  rw [expected_eq]
  refine lintegral_mono fun p => ?_
  rw [silence_by_speaker]
  exact mul_le_mul_right (sum_le_sum fun r _ =>
    ENNReal.ofReal_le_ofReal (earnedAt_bounds dep la c hk issued T p r).2) _

/-- Timing, changes of speed and the price of actual skipped frames.
The missed-sample term already counts each silent output once. -/
def debit (p : U) : ℝ≥0∞ :=
  let w := W p
  let x := (playsOf) p
  c.sync * w.accruedFrames (w.syncCost x) T +
    c.latency * w.accruedFrames (w.latencyCost x) T +
    c.tracking * w.accruedFrames (w.trackingCost x) T +
    c.roughness * w.accruedOutputs (w.roughnessCost x) T +
    (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (extra dep la c (kn := kn) T p r)

theorem cost_identity (p : U) :
    (W p).accruedCost ((playsOf) p) c T + revenue dep la c hk false T p =
      (W p).accruedCost ((Z).plays (W p) la) c T + debit dep la c (kn := kn) T p := by
  rw [silence_by_speaker, World.accruedCost]
  change _ + serviceCost c (W p) ((playsOf) p) T + _ = _
  rw [add_assoc, serviceCost_eq, revenue, ← mul_add, ← sum_add_distrib]
  unfold debit
  dsimp only
  rw [add_left_comm ((R : ℝ≥0∞)⁻¹ * _), ← mul_add, ← sum_add_distrib]
  refine congrArg (_ + ·) (congrArg _ (sum_congr rfl fun r _ => ?_))
  rw [← ENNReal.ofReal_add (by unfold Gap.bill; positivity)
        (earnedAt_bounds dep la c hk false T p r).1, balance,
      ENNReal.ofReal_add (by positivity) (extra_nonneg dep la c (kn := kn) T p r)]

def debitMean : ℝ≥0∞ :=
  ∫⁻ p, debit dep la c (kn := kn) T p ∂unifiedMeasure

def spent : ℝ≥0∞ :=
  ∫⁻ p, (W p).accruedCost ((playsOf) p) c T ∂unifiedMeasure

theorem spent_add :
    spent dep la c (kn := kn) T + expected dep la c hk false T =
      silencePrefix dep la c T + debitMean dep la c (kn := kn) T := by
  rw [expected_eq]
  unfold spent silencePrefix debitMean
  rw [← lintegral_add_left ((unifiedTightSolution_unifiedCompared dep la c
    hk.speedBound_nonneg).measurableAccrued T),
    ← lintegral_add_left ((unified_silence_unifiedCompared dep la c
      kn.speedBound).measurableAccrued T)]
  exact lintegral_congr (cost_identity dep la c hk T)

/-- Keep actual skips and all five objectives together until the
horizon limit. This identity alone gives no sign for net savings. -/
theorem cost_eq :
    (S).avgExpectedCost unifiedMeasure (W) la c =
      longRun fun t => silencePrefix dep la c t + debitMean dep la c (kn := kn) t -
        expected dep la c hk false t := by
  have h (t) : silencePrefix dep la c t + debitMean dep la c (kn := kn) t -
      expected dep la c hk false t = spent dep la c (kn := kn) t := by
    rw [← spent_add dep la c hk, ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top
      (silencePrefix_finite dep la c t) (expected_le dep la c hk false t))]
  simp_rw [h]
  rfl

/-- Only compare totals formed at the same horizon and under the same law.
This margin uses actual skips even if the upper bound on skips is loose. -/
def margin : ℝ≥0∞ :=
  liminf (fun t => (expected dep la c hk false t - debitMean dep la c (kn := kn) t) /
    ENNReal.ofReal t) atTop

theorem net_eq :
    expected dep la c hk false T - debitMean dep la c (kn := kn) T =
      silencePrefix dep la c T - spent dep la c (kn := kn) T := by
  have h := spent_add dep la c hk T
  have hs := silencePrefix_finite dep la c T
  have he := ne_top_of_le_ne_top hs (expected_le dep la c hk false T)
  by_cases ht : spent dep la c (kn := kn) T = ⊤
  · rw [ht,top_add,eq_comm,ENNReal.add_eq_top] at h
    rw [h.resolve_left hs, ht, tsub_eq_zero_of_le le_top, tsub_eq_zero_of_le le_top]
  have hd := (ENNReal.add_ne_top.mp (h ▸ ENNReal.add_ne_top.mpr ⟨ht,he⟩)).2
  calc
    _ = spent dep la c (kn := kn) T + expected dep la c hk false T -
        spent dep la c (kn := kn) T - debitMean dep la c (kn := kn) T := by
      rw [ENNReal.add_sub_cancel_left ht]
    _ = _ := by rw [h,tsub_right_comm,ENNReal.add_sub_cancel_right hd]

/-- The exact sustained savings include at least the previous margin
even if the path skips no source frames. -/
theorem savingsMargin_le : savingsMargin dep la c hk ≤ margin dep la c hk := by
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  rw [net_eq]
  suffices h : spent dep la c (kn := kn) t + earned dep la c hk t ≤
      silencePrefix dep la c t + charged dep la c kn t by
    by_cases ha : charged dep la c kn t ≤ earned dep la c hk t
    · have hd := ne_top_of_le_ne_top (silencePrefix_finite dep la c t)
        (ha.trans (earned_le dep la c hk t))
      have hv := (ENNReal.add_le_add_iff_right hd).mp
        (show (earned dep la c hk t - charged dep la c kn t) +
            spent dep la c (kn := kn) t + charged dep la c kn t ≤
            silencePrefix dep la c t + charged dep la c kn t by
          rw [add_right_comm,tsub_add_cancel_of_le ha,add_comm (earned ..)]
          exact h)
      exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top
        (silencePrefix_finite dep la c t) ((le_add_left le_rfl).trans hv)) hv
    rw [tsub_eq_zero_of_le (le_of_not_ge ha)]
    exact zero_le
  unfold spent earned silencePrefix charged
  rw [← lintegral_add_left ((unifiedTightSolution_unifiedCompared dep la c
    hk.speedBound_nonneg).measurableAccrued t),
    ← lintegral_add_left ((unified_silence_unifiedCompared dep la c
      kn.speedBound).measurableAccrued t)]
  exact lintegral_mono (cost_add_credit_le dep la c hk t)

theorem add_le_silence {q : ℝ≥0∞} (hq : q < margin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c + q ≤
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  unfold CodedSolution.avgExpectedCost longRun
  rw [← limsup_add_const atTop _ _ (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))]
  have he : ∀ᶠ t in atTop,
      q < (expected dep la c hk false t - debitMean dep la c (kn := kn) t) / ENNReal.ofReal t :=
    (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mp le_rfl q hq
  refine limsup_le_limsup ?_
  filter_upwards [he] with t ht
  rw [net_eq] at ht
  have hd : spent dep la c (kn := kn) t ≤ silencePrefix dep la c t := by
    by_contra! h
    rw [tsub_eq_zero_of_le h.le, ENNReal.zero_div] at ht
    exact (not_lt_of_ge zero_le) ht
  refine (add_le_add le_rfl ht.le).trans ?_
  rw [← ENNReal.add_div]
  exact (ENNReal.div_le_div_right (add_tsub_cancel_of_le hd).le _)

/-- This is an acceptance condition. Its strict premise is open. -/
theorem below_silence (h : 0 < margin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  obtain ⟨q,hq,hq'⟩ := exists_between h
  have hle := add_le_silence dep la c hk hq'
  have hf := ne_top_of_le_ne_top (unified_silence_avgExpectedCost_lt_top dep la c).ne
    (((le_add_right le_rfl).trans hle).trans (min_le_right ..))
  exact lt_of_lt_of_le (ENNReal.lt_add_right hf hq.ne') hle

local notation "gate" => fun (p : U) (r : Fin R) => callbackClosed (World.speaker (W p) r)

/-- The cost of the issued commands before erasing late callbacks.
One causal forward pass over the receiver's own decisions suffices. -/
def issuedBill (p : U) (r : Fin R) (n : ℕ) : ℝ :=
  receiptScan (M) (mask dep la c hk true p r) n

theorem issuedBill_eq (p : U) (r : Fin R) (n : ℕ) :
    issuedBill dep la c hk p r n =
      Gap.optimum (M) (mask dep la c hk true p r) n := by
  rw [issuedBill,Timer.Receipts.scan_eq]

/-- Removing deadline information increases the estimated excess over
the compulsory device cost by at most that same compulsory cost.
Late device calls and command failures can be arbitrarily correlated. -/
theorem issuedBill_bounds (p : U) (r : Fin R) (n : ℕ) :
    issuedBill dep la c hk p r n - opportunityLoss dep la c hk p r n ∈
      Set.Icc (0 : ℝ) (Gap.optimum (M) ((gate) p r) n) := by
  rw [issuedBill_eq,opportunityLoss]
  change _ - (Gap.optimum (M) (mask dep la c hk false p r) n - _) ∈ _
  rw [mask_eq]
  have hm := c.missed.coe_nonneg
  let x := mask dep la c hk true p r
  have ht := union_le hm x ((gate) p r) n
  have hu := Gap.optimum_mono n hm (a := x) (b := fun k => x k || (gate) p r k)
    (fun _ hx => Bool.or_eq_true_iff.mpr (.inl hx))
  exact ⟨sub_nonneg.mpr (sub_le_iff_le_add.mpr ht),sub_le_comm.mp (sub_le_sub_right hu _)⟩

theorem credit_bounds (p : U) (r : Fin R) :
    earnedAt dep la c hk true T p r - earnedAt dep la c hk false T p r ∈
      Set.Icc (0 : ℝ) (Gap.optimum (M) ((gate) p r) ((K) p r)) := by
  have h := issuedBill_bounds dep la c hk p r ((K) p r)
  rw [issuedBill_eq,opportunityLoss] at h
  have he : earnedAt dep la c hk true T p r - earnedAt dep la c hk false T p r =
      Gap.optimum (M) (receiverClosed dep la c hk p r) ((K) p r) -
      Gap.optimum (M) (mask dep la c hk true p r) ((K) p r) := by
    rw [optimum_eq,optimum_eq,sub_sub_sub_cancel_left]
    rfl
  rw [he]
  exact ⟨sub_nonneg.mpr (by linarith only [h.2]),by linarith only [h.1]⟩

def callbackMean : ℝ≥0∞ := ∫⁻ p, callbackValue dep c T p ∂unifiedMeasure

theorem expected_bounds :
    expected dep la c hk true T ∈ Set.Icc (expected dep la c hk false T)
      (expected dep la c hk false T + callbackMean dep c T) := by
  rw [expected_eq,expected_eq,callbackMean,
    ← lintegral_add_right _ (measurable_callbackValue dep c T)]
  constructor
  · exact lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
      ENNReal.ofReal_le_ofReal (sub_nonneg.mp (credit_bounds dep la c hk T p r).1)) _
  refine lintegral_mono fun p => ?_
  rw [revenue,revenue,callbackValue,← mul_add,← sum_add_distrib]
  exact mul_le_mul_right (sum_le_sum fun r _ =>
    (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (credit_bounds dep la c hk T p r).2)).trans
      ENNReal.ofReal_add_le) _

/-- A command-level estimate of net savings. The remaining debits refer
to the actual path, including any skipped source samples. -/
def issuedMargin : ℝ≥0∞ :=
  liminf (fun t => (expected dep la c hk true t - debitMean dep la c (kn := kn) t) /
    ENNReal.ofReal t) atTop

variable (hR : 0 < R) {pause : Fin R → ℝ}
  (hp : ∀ i, pause i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))

omit pop in
/-- Transfer a sustained margin through a prefix error with bounded
long-run rate. The two margins need no common limiting subsequence. -/
theorem transfer_margin {f g e : Time → ℝ≥0∞} {δ : ℝ≥0∞} (hd : δ ≠ ⊤)
    (he : longRun e ≤ δ) (h : ∀ t, f t ≤ g t + e t) :
    liminf (fun t => f t / ENNReal.ofReal t) atTop ≤
      liminf (fun t => g t / ENNReal.ofReal t) atTop + δ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : ∀ᶠ t in atTop, e t / ENNReal.ofReal t < δ + ε :=
    eventually_lt_of_limsup_lt (he.trans_lt
      (ENNReal.lt_add_right hd (ENNReal.coe_ne_zero.mpr hε.ne')))
  rw [add_assoc,← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [hε'] with t ht
  refine le_trans ?_ (add_le_add le_rfl ht.le)
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (h t) _

include hR hp in
/-- Replace the unknown rate of credit lost on late callbacks with an
explicit prior bound. Keep the sign inside each expectation. -/
theorem margin_mem :
    margin dep la c hk ∈ Set.Icc
      (issuedMargin dep la c hk - ENNReal.ofReal (Callback.creditLimit dep c pause))
      (issuedMargin dep la c hk) := by
  refine ⟨tsub_le_iff_right.mpr ?_, liminf_le_liminf
    (Eventually.of_forall fun t => ENNReal.div_le_div_right
      (tsub_le_tsub_right (expected_bounds dep la c hk t).1 _) _)⟩
  unfold margin issuedMargin
  refine transfer_margin ENNReal.ofReal_ne_top (Callback.callbackValue_rate dep c hR hp) ?_
  intro t
  refine tsub_le_iff_right.mpr ?_
  rw [add_right_comm]
  exact (expected_bounds dep la c hk t).2.trans (add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl)

include hR hp in
/-- The full-prior issued margin is still unknown. The only extra
allowance here is the priced rate of late device blocks. -/
theorem below_silence_of_issued
    (hs : ENNReal.ofReal (Callback.creditLimit dep c pause) < issuedMargin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  below_silence dep la c hk ((tsub_pos_of_lt hs).trans_le (margin_mem dep la c hk hR hp).1)

local notation "B" => ENNReal.ofReal (erasedSkipPrice kn.speedBound (M))

/-- Keep the four physical costs on the actual trace, but evaluate
the entire missed-sample debit from the commands, before erasures. -/
def positionDebitMean : ℝ≥0∞ :=
  ∫⁻ p, nonMissPrefix dep la c T p kn + Restart.advancePrefix dep la c hk T p ∂unifiedMeasure

def positionMargin : ℝ≥0∞ :=
  liminf (fun t => (expected dep la c hk true t - positionDebitMean dep la c hk t) /
    ENNReal.ofReal t) atTop

private theorem debitMean_le_correction (charge : U → ℝ≥0∞)
    (h : ∀ p, skipPrefix dep la c (kn := kn) T p ≤ Restart.advancePrefix dep la c hk T p +
      charge p) :
    debitMean dep la c (kn := kn) T ≤ positionDebitMean dep la c hk T +
      ∫⁻ p, charge p ∂unifiedMeasure := by
  have hm : Measurable fun p => nonMissPrefix dep la c T p kn + Restart.advancePrefix dep la c hk T p :=
    (measurable_nonMissPrefix dep la c T kn).add (Restart.measurable_advancePrefix dep la c hk T)
  rw [positionDebitMean,← lintegral_add_left hm]
  refine lintegral_mono fun p => ?_
  rw [add_assoc]
  exact add_le_add le_rfl (h p)

private theorem revenue_erased (p : U) :
    revenue dep la c hk true T p = revenue dep la c hk false T p +
      Callback.lostCredit dep la c hk T p := by
  rw [revenue,revenue,Callback.lostCredit,Callback.erasures,World.accruedOutputs_eq_sum _ _
    (unifiedWorld_output_exists dep p T),mul_left_comm (c.missed : ℝ≥0∞),← mul_add,
    mul_sum _ _ (c.missed : ℝ≥0∞),← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  simp only [speakerSampleCount,earnedAt,mask_eq dep la c hk,covered,Gap.occurrences,
    ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> norm_num),
    ← mul_add,← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun k _ => ?_)
  simp only [mask,↓reduceIte,Callback.erased]
  by_cases ha : commandState dep la c hk p i (k+1) = true <;>
    by_cases hb : callbackClosed ((W p).speaker i) k = true <;> simp [ha,hb]

/-- The difference of the two integrated local posterior forecasts
counts erased commands exactly. Their common random cutoff stays
inside both outcomes. -/
theorem expected_erased :
    expected dep la c hk true T - expected dep la c hk false T =
      (c.missed : ℝ≥0∞) * ∫⁻ p, Callback.erasures dep la c hk T p ∂unifiedMeasure := by
  have hf := ne_top_of_le_ne_top (silencePrefix_finite dep la c T)
    (expected_le dep la c hk false T)
  rw [expected_eq] at hf
  rw [expected_eq,expected_eq,lintegral_congr (revenue_erased dep la c hk T),
    lintegral_add_right _ (Callback.measurable_lostCredit dep la c hk T),
    ENNReal.add_sub_cancel_left hf,← lintegral_const_mul _ (Callback.measurable_erasures dep la c hk T)]
  rfl

local notation "η" => ENNReal.ofReal (kn.speedBound + kn.speedBound)

/-- Margin with the device correction inferred from expected play
counts. Both inputs are aggregate credits in units of missed samples. -/
def forecastMargin (rendered requested : Time → ℝ≥0∞) : ℝ≥0∞ :=
  liminf (fun t => (rendered t - (positionDebitMean dep la c hk t +
    η * (requested t - rendered t))) / ENNReal.ofReal t) atTop

theorem forecastMargin_le :
    forecastMargin dep la c hk (expected dep la c hk false) (expected dep la c hk true) ≤
      margin dep la c hk := by
  refine liminf_le_liminf (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (tsub_le_tsub_left ?_ _) _)
  have he : B = η * c.missed := by
    change ENNReal.ofReal ((M) * (kn.speedBound + kn.speedBound)) = _
    rw [ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal,mul_comm]
  rw [expected_erased,← mul_assoc,← he]
  rw [← lintegral_const_mul _ (Callback.measurable_erasures dep la c hk t)]
  exact debitMean_le_correction dep la c hk t _ (Restart.skipPrefix_le_advances dep la c hk t)

/-- Optimism in rendered credit and pessimism in requested credit
can both understate the device correction. Only the former can also
inflate the direct reward. Inputs are aggregate credit forecasts. -/
def forecastError (rendered requested : Time → ℝ≥0∞) (t : Time) : ℝ≥0∞ :=
  let a := rendered t - expected dep la c hk false t
  let b := expected dep la c hk true t - requested t
  a + η * (a + b)

omit pop in
private theorem forecast_error (r i x y d w : ℝ≥0∞) :
    x - (d + w * (y - x)) ≤
      r - (d + w * (i - r)) + ((x - r) + w * ((x - r) + (i - y))) := by
  have hi : i - r ≤ y - x + ((x - r) + (i - y)) := by
    refine tsub_le_iff_right.mpr ?_
    calc
      i ≤ y + (i - y) := le_add_tsub ..
      _ ≤ (x + (y - x)) + (i - y) := add_le_add (le_add_tsub ..) le_rfl
      _ ≤ (r + (x - r) + (y - x)) + (i - y) :=
        add_le_add (add_le_add (le_add_tsub ..) le_rfl) le_rfl
      _ = _ := by ac_rfl
  have h := mul_le_mul_right hi w
  rw [mul_add] at h
  refine tsub_le_iff_right.mpr ?_
  calc
    x ≤ r + (x - r) := le_add_tsub ..
    _ ≤ (d + w * (i - r) + (r - (d + w * (i - r)))) + (x - r) :=
      add_le_add (le_add_tsub ..) le_rfl
    _ ≤ (d + (w * (y - x) + w * ((x - r) + (i - y))) +
          (r - (d + w * (i - r)))) + (x - r) :=
      add_le_add (add_le_add (add_le_add le_rfl h) le_rfl) le_rfl
    _ = _ := by ac_rfl

/-- The forecasts can be biased, and need not have limiting rates.
Only their one-sided errors per second survive the comparison. -/
theorem forecastMargin_error (rendered requested : Time → ℝ≥0∞) :
    forecastMargin dep la c hk rendered requested ≤
      margin dep la c hk + longRun (forecastError dep la c hk rendered requested) := by
  by_cases h : longRun (forecastError dep la c hk rendered requested) = ⊤
  · rw [h,add_top]
    exact le_top
  refine le_trans ?_ (add_le_add (forecastMargin_le dep la c hk) le_rfl)
  unfold forecastMargin
  exact transfer_margin h le_rfl (fun t => forecast_error _ _ _ _ _ _)

theorem below_silence_of_forecast (rendered requested : Time → ℝ≥0∞)
    (h : longRun (forecastError dep la c hk rendered requested) <
      forecastMargin dep la c hk rendered requested) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  below_silence dep la c hk ((tsub_pos_of_lt h).trans_le
    (tsub_le_iff_right.mpr (forecastMargin_error dep la c hk rendered requested)))

include hR hp in
/-- Count joined advances inside each callback together. The erased
output itself is still priced once by the callback credit limit. -/
theorem positionMargin_le :
    positionMargin dep la c hk ≤ margin dep la c hk +
      (ENNReal.ofReal (Callback.creditLimit dep c pause) +
        Restart.edgeBudget dep c (kn := kn) pause) := by
  rw [← add_assoc]
  refine le_trans ?_ (add_le_add (tsub_le_iff_right.mp (margin_mem dep la c hk hR hp).1) le_rfl)
  unfold positionMargin issuedMargin
  refine transfer_margin ENNReal.ofReal_ne_top (Restart.edge_rate dep c hk hR hp) ?_
  intro t
  refine tsub_le_iff_right.mpr ?_
  rw [add_assoc,add_comm (∫⁻ p, Restart.edgePrefix dep c (kn := kn) t p ∂unifiedMeasure)]
  exact (tsub_le_iff_right.mp le_rfl).trans (add_le_add le_rfl
    (debitMean_le_correction dep la c hk t _ (Restart.skipPrefix_le_blocks dep la c hk t)))

include hR hp in
/-- A sufficient test on a full-prior expectation. Its sign remains
to be proved for the implemented controller. -/
theorem below_silence_of_positions
    (hs : ENNReal.ofReal (Callback.creditLimit dep c pause) +
        Restart.edgeBudget dep c (kn := kn) pause < positionMargin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  below_silence dep la c hk ((tsub_pos_of_lt hs).trans_le
    (tsub_le_iff_right.mpr (positionMargin_le dep la c hk hR hp)))

/-- Add the observed price of skipped source samples to the cost of
issuing silence. -/
def issuedService (p : U) (r : Fin R) (n : ℕ) : ℝ :=
  let x := (playsOf) p r
  issuedBill dep la c hk p r n +
    (M)*Gap.skips n x

private theorem issuedService_bounds (p : U) (r : Fin R) (n : ℕ) :
    issuedService dep la c hk p r n - receiverLossAt dep la c hk p r n ∈
      Set.Icc (0 : ℝ) (Gap.optimum (M) ((gate) p r) n) := by
  unfold issuedService receiverLossAt
  dsimp only
  rw [add_sub_add_right_eq_sub]
  exact issuedBill_bounds dep la c hk p r n

def issuedRate : ℝ≥0∞ := servicePriceRate dep (issuedService dep la c hk)

theorem serviceExcessRate_le_issued : serviceExcessRate dep la c (kn := kn) ≤ issuedRate dep la c hk := by
  rw [serviceExcessRate_eq dep la c hk]
  refine limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun p => mul_le_mul_right
      (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal ?_) _) _)
  exact sub_nonneg.mp (issuedService_bounds dep la c hk p r _).1

include hR hp in
/-- The same device price bounds the overestimate in the Bellman
service term. Overlapping failures incur a single charge. -/
theorem issuedRate_le :
    issuedRate dep la c hk ≤ serviceExcessRate dep la c (kn := kn) +
      ENNReal.ofReal (Callback.creditLimit dep c pause) := by
  rw [serviceExcessRate_eq dep la c hk]
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le _ _).trans
    (add_le_add le_rfl (Callback.callbackValue_rate dep c hR hp)))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_right _ (measurable_callbackValue dep c t)]
  refine lintegral_mono fun p => ?_
  rw [receiverLossPrefix,callbackValue,← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp
    (issuedService_bounds dep la c hk p r _).2)).trans ENNReal.ofReal_add_le

/-- In the comparison with all causal competitors the callback floor
already pays for compulsory closures. No second late-block price is
added to the command service rate. -/
theorem excess_le_issued {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          issuedRate dep la c hk))) atTop :=
  excess_of_settled_rates dep la c hk hτ (Readout.timing_bounds dep la c hk hR)
    (serviceExcessRate_le_issued dep la c hk)

/-- Each commanded mute costs exactly one miss before device erasures. -/
private theorem issuedBill_paid (p : U) (r : Fin R) (n : ℕ) :
    issuedBill dep la c hk p r n =
      (M) * Gap.paid 1 n (commandState dep la c hk p r) := by
  rw [issuedBill_eq,← Gap.paid_eq _ _ _ (x := commandState dep la c hk p r)
    (fun k => by simp [mask]),Gap.paid,Gap.paid,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  cases commandState dep la c hk p r (k+1) <;> simp [Gap.charge]

private theorem measurable_withheld : Measurable (Restart.withheld dep la c hk T) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Measurable.ennreal_ofReal ?_)
  refine Measurable.find (f := fun n p => Gap.paid 1 n (commandState dep la c hk p i))
    (p := fun n p => T ≤ ((W p).speaker i).out n) ?_
    (fun n => measurableSet_le measurable_const
      ((Adaptive.Unified.unifiedWorld_measurableWorld dep).out i n))
    (fun p => exists_out_ge dep p i T)
  exact fun n => Finset.measurable_sum _ fun k _ =>
    (measurable_of_countable (Gap.charge 1)).comp (commandState_measurable dep la c hk i (k+1))

/-- Expected credit from predicting each command before it is made.
The device horizon selects which predictions to evaluate. -/
def predictedCredit : ℝ≥0∞ :=
  silencePrefix dep la c T -
    (c.missed : ℝ≥0∞) * ∫⁻ p, Restart.predicted dep la c hk T p ∂unifiedMeasure

private theorem issued_add_withheld :
    expected dep la c hk true T +
      (c.missed : ℝ≥0∞) * ∫⁻ p, Restart.withheld dep la c hk T p ∂unifiedMeasure =
    silencePrefix dep la c T := by
  have hm : Measurable fun p => (c.missed : ℝ≥0∞) * Restart.withheld dep la c hk T p :=
    measurable_const.mul (measurable_withheld dep la c hk T)
  rw [expected_eq,← lintegral_const_mul _ (measurable_withheld dep la c hk T),
    ← lintegral_add_right _ hm]
  refine lintegral_congr fun p => ?_
  rw [silence_by_speaker,revenue,Restart.withheld,mul_left_comm (c.missed : ℝ≥0∞),
    ← mul_add,mul_sum _ _ (c.missed : ℝ≥0∞),← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have hi := issuedBill_paid dep la c hk p i ((K) p i)
  rw [issuedBill_eq] at hi
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul c.missed.coe_nonneg,← hi,
    ← ENNReal.ofReal_add (earnedAt_bounds dep la c hk true T p i).1
      (Gap.optimum_nonneg _ _ c.missed.coe_nonneg),optimum_eq,earnedAt,add_sub_cancel]

local notation "reserve" => (c.missed : ℝ≥0∞) * ENNReal.ofReal ((commandMass dep kn : ℝ) + 1)

/-- Only underestimating the issued credit can hide an erasure.
This reserve is charged once across the whole prefix. -/
theorem predictedCredit_error :
    expected dep la c hk true T - predictedCredit dep la c hk T ≤ reserve := by
  let a := (c.missed : ℝ≥0∞) * ∫⁻ p, Restart.withheld dep la c hk T p ∂unifiedMeasure
  let b := (c.missed : ℝ≥0∞) * ∫⁻ p, Restart.predicted dep la c hk T p ∂unifiedMeasure
  let s := silencePrefix dep la c T
  have ha : expected dep la c hk true T + a = s := issued_add_withheld dep la c hk T
  have hf : a ≠ ⊤ := ne_top_of_le_ne_top (silencePrefix_finite dep la c T)
    ((le_add_left le_rfl).trans_eq ha)
  have hb : b ≤ a + reserve := by
    unfold a b
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    refine (lintegral_mono (fun p => (Restart.prediction_prefix dep la c hk T p).2)).trans_eq ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  rw [tsub_le_iff_right,← ENNReal.add_sub_cancel_right hf (a := expected dep la c hk true T),ha]
  refine tsub_le_iff_right.mpr ?_
  calc
    s ≤ s - b + b := tsub_le_iff_right.mp le_rfl
    _ ≤ s - b + (a + reserve) := add_le_add le_rfl hb
    _ = reserve + predictedCredit dep la c hk T + a := by
      change s - b + (a + reserve) = reserve + (s - b) + a
      ac_rfl

/-- For the actual two-state predictor the entire requested-credit
error vanishes per second. The rendered-credit estimator still has
to cover the effect of late callbacks. -/
theorem forecastMargin_prediction (rendered : Time → ℝ≥0∞) :
    forecastMargin dep la c hk rendered (predictedCredit dep la c hk) ≤
      margin dep la c hk + longRun (fun t =>
        (1 + η) * (rendered t - expected dep la c hk false t)) := by
  refine (forecastMargin_error dep la c hk rendered _).trans (add_le_add le_rfl ?_)
  have hzero : longRun (fun _ => η * reserve) = 0 := by
    have hf : η * reserve ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    simpa only [longRun,ENNReal.div_top] using (ENNReal.Tendsto.const_div
      ENNReal.tendsto_ofReal_atTop (Or.inr hf)).limsup_eq
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le
    (fun t => (1 + η) * (rendered t - expected dep la c hk false t))
    (fun _ => η * reserve)).trans_eq (by rw [hzero,add_zero]))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only [forecastError]
  rw [add_mul,one_mul,mul_add,add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right (predictedCredit_error dep la c hk t) _))

private theorem issuedService_split (p : U) :
    (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (issuedService dep la c hk p r ((K) p r)) ≤
      c.missed * Restart.withheld dep la c hk T p + skipPrefix dep la c (kn := kn) T p := by
  rw [Restart.withheld,skipPrefix,mul_left_comm (c.missed : ℝ≥0∞),← mul_add,
    mul_sum _ _ (c.missed : ℝ≥0∞),← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  simp only [issuedService,issuedBill_paid dep la c hk]
  exact ENNReal.ofReal_add_le.trans (add_le_add (by
    rw [ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal]) le_rfl)

/-- Keep service and the clock errors of the same prefix together.
A device closure is already in the compulsory part of the price. -/
theorem serviceExcess_le_withheld (p : U) :
    serviceExcess dep la c (kn := kn) T p ≤
      c.missed * Restart.withheld dep la c hk T p + skipPrefix dep la c (kn := kn) T p := by
  rw [serviceExcess_eq dep la c hk]
  refine le_trans ?_ (issuedService_split dep la c hk T p)
  exact mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (sub_nonneg.mp (issuedService_bounds dep la c hk p r _).1)) _

/-- The asymptotic forecast charge accounts for withheld commands.
Actual skips enter separately, including after device erasures. -/
theorem issuedRate_split :
    issuedRate dep la c hk ≤ c.missed * Restart.predictionRate dep la c hk +
      longRun (fun t => ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure) := by
  have hw := Adaptive.Unified.longRun_const_mul_le (ENNReal.coe_ne_top (r := c.missed))
    (fun t => ∫⁻ p, Restart.withheld dep la c hk t p ∂unifiedMeasure)
  rw [Restart.withheld_rate] at hw
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le _ _).trans (add_le_add hw le_rfl))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  have hm : Measurable fun p => (c.missed : ℝ≥0∞) * Restart.withheld dep la c hk t p :=
    measurable_const.mul (measurable_withheld dep la c hk t)
  rw [← lintegral_const_mul _ (measurable_withheld dep la c hk t),
    ← lintegral_add_left hm]
  refine lintegral_mono fun p => ?_
  exact issuedService_split dep la c hk t p

section Refill

local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "terms" => refillTerms kn.speedBound (Playout.jumpRefill (DerivedParams.playout tp)) (M)
local notation "share" => ENNReal.ofReal (Prod.fst terms)
local notation "fee" => ENNReal.ofReal (Prod.snd terms)
local notation "stock" => (M) * max 0 (Playout.jumpCap (DerivedParams.playout tp)) / (1 - kn.speedBound)
local notation "full" => ENNReal.ofReal ((M) * dep.rate * Real.exp maxClockLogRate)

omit pop [TimingSupport pop] in
/-- A skip can itself consume the speed allowance. Solve for this
feedback before pricing a silent slot, retaining the initial reserve. -/
private theorem solve_refill {u m cap refill k n s : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) (hm : 0 ≤ m)
    (hs : s ≤ skipLimit u cap refill k (n+s)) :
    m*s ≤ (refillTerms u refill m).1 * (m*k) + (refillTerms u refill m).2 * n +
      m * max 0 cap / (1-u) := by
  change s ≤ max 0 cap + max 0 refill * k + u * min k (n+s) at hs
  have h := hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right ..) hu))
  change m*s ≤ max 0 refill / (1-u) * (m*k) + m*u/(1-u)*n + m * max 0 cap / (1-u)
  have hd := sub_pos.mpr hu'
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hm]

include hk in
private theorem refill_speaker (p : U) (r : Fin R) :
    ENNReal.ofReal ((M) * Gap.skips ((K) p r) ((playsOf) p r)) ≤
      share * ENNReal.ofReal ((M) * ((K) p r)) +
      fee * ENNReal.ofReal (Gap.mutes ((K) p r) ((playsOf) p r)) + ENNReal.ofReal (stock) := by
  have hs := Pace.skips_le_limit dep la c hk p r ((K) p r)
  rw [Gap.missed_eq] at hs
  have h := solve_refill hk.speedBound_nonneg hk.speedBound_lt_one c.missed.coe_nonneg hs
  have hd := (sub_pos.mpr hk.speedBound_lt_one).le
  have hf : 0 ≤ (terms).1 := div_nonneg (le_max_left ..) hd
  have hg : 0 ≤ (terms).2 := div_nonneg (mul_nonneg c.missed.coe_nonneg hk.speedBound_nonneg) hd
  refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans ?_) le_rfl))
  exact add_le_add (ENNReal.ofReal_mul hf).le (ENNReal.ofReal_mul hg).le

include hk in
/-- Only the initial jump balance enters as a constant. The rate
part uses the same physical outputs and silent slots as the score. -/
theorem skipPrefix_le_refill (p : U) :
    skipPrefix dep la c (kn := kn) T p ≤
      share * (W p).accruedCost ((Z).plays (W p) la) c T +
      fee * Restart.mutes dep la c kn T p + ENNReal.ofReal (stock) := by
  rw [silence_by_speaker,Restart.mutes_eq]
  refine (mul_le_mul_right (sum_le_sum (fun r _ => refill_speaker dep la c hk T p r))
    ((R : ℝ≥0∞)⁻¹)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,← mul_sum,mul_add,mul_add,← mul_assoc _ (R : ℝ≥0∞)]
  refine add_le_add (le_of_eq ?_) ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans
    (one_mul _).le)
  rw [mul_left_comm _ share, mul_left_comm _ fee]

/-- Miss-weighted skip cost as a function of the silent output rate,
without requiring an estimate of the receiver's individual jumps. -/
def refillBudget (muted : ℝ≥0∞) : ℝ≥0∞ := share * full + fee * muted

include hk in
theorem skipRate_le_refill :
    longRun (fun t => ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure) ≤
      refillBudget dep la c (kn := kn) (Restart.muteRate dep la c kn) := by
  let charges (t : Time) := share * silencePrefix dep la c t +
    fee * ∫⁻ p, Restart.mutes dep la c kn t p ∂unifiedMeasure
  refine le_trans (b := longRun charges) ?_ ?_
  · refine Callback.drop_constant (ENNReal.ofReal_ne_top (r := stock)) fun t =>
      (lintegral_mono (skipPrefix_le_refill dep la c hk t)).trans_eq ?_
    have hm := Restart.measurable_mutes dep la c (kn := kn) t
    have hf : Measurable fun p => fee * Restart.mutes dep la c kn t p := measurable_const.mul hm
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_add_right _ hf,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul _ hm]
    rfl
  · have h : longRun (silencePrefix dep la c) ≤ full := unified_silence_avgExpectedCost_le dep la c
    exact (Adaptive.Unified.longRun_add_le _ _).trans (add_le_add
      ((Adaptive.Unified.longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_right h _))
      (Adaptive.Unified.longRun_const_mul_le ENNReal.ofReal_ne_top _))

end Refill

local notation "paceCost" => ENNReal.ofReal (Pace.roughRate dep la c kn)
local notation "P" => Restart.predictionRate dep la c hk
local notation "E" a:max => ENNReal.ofReal (Callback.erasureLimit dep a)
local notation "C" a:max => ENNReal.ofReal (Callback.creditLimit dep c a)
local notation "q" => ENNReal.ofReal (skipPerMute kn.speedBound (M))
local notation "base" => ENNReal.ofReal (restartSkipRate dep.rate kn.speedBound (M))

/-- Four bounds on the same skipped frames. The clock and refill
bounds depend on the silent output rate. The position and jump
bounds do not. Choose after integrating over the full prior. -/
def skipAllowance (a : Fin R → ℝ) (muted : ℝ≥0∞) : ℝ≥0∞ :=
  min (min (base + q * muted) (Restart.positionBudget dep la c hk a))
    (min (Pace.jumpRate dep la c kn) (refillBudget dep la c (kn := kn) muted))

include hR hp in
private theorem skipRate_le_allowance :
    longRun (fun t => ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure) ≤
      skipAllowance dep la c hk pause (Restart.muteRate dep la c kn) :=
  le_min (le_min (Restart.skipRate_le dep la c hk)
    (Restart.skipRate_le_positions dep la c hk hR hp))
    (le_min (Pace.skipRate_le dep la c hk) (skipRate_le_refill dep la c hk))

def serviceBudget (a : Fin R → ℝ) : ℝ≥0∞ :=
  c.missed * P + skipAllowance dep la c hk a (Restart.muteRate dep la c kn)

include hR hp in
theorem serviceExcessRate_le_budget :
    serviceExcessRate dep la c (kn := kn) ≤ serviceBudget dep la c hk pause :=
  (serviceExcessRate_le_issued dep la c hk).trans
    ((issuedRate_split dep la c hk).trans
      (add_le_add le_rfl (skipRate_le_allowance dep la c hk hR hp)))

include hR hp in
/-- Replace the settled missed-sample component of the Bellman
comparison with local predictions, source advances and a device limit.
Speed changes include those across gaps. Timing and the other decisions
retain their prices. -/
theorem excess_le_budget (pairs : ℕ) {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (settledTiming dep la c hk pairs +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          serviceBudget dep la c hk pause))) atTop :=
  excess_of_settled_rates dep la c hk hτ (settledTiming_bounds dep la c hk pairs hR)
    (serviceExcessRate_le_budget dep la c hk hR hp)

/-- Predicted mutes and device erasures together cover all silent outputs. -/
def predictedSkips (a : Fin R → ℝ) : ℝ≥0∞ :=
  skipAllowance dep la c hk a (P + E a)

include hR hp in
private theorem allowance_le_predictions :
    skipAllowance dep la c hk pause (Restart.muteRate dep la c kn) ≤
      predictedSkips dep la c hk pause := by
  have hm := (Restart.muteRate_bounds dep la c hk hR hp).2
  exact min_le_min
    (min_le_min (add_le_add le_rfl (mul_le_mul_right hm _)) le_rfl)
    (min_le_min le_rfl (add_le_add le_rfl (mul_le_mul_right hm _)))

theorem predictedSkips_le_jump (a : Fin R → ℝ) :
    predictedSkips dep la c hk a ≤ Pace.jumpRate dep la c kn :=
  (min_le_right ..).trans (min_le_left ..)

include hR hp in
theorem missedRate_le_predictions :
    Pace.missedRate dep la c kn ≤
      (c.missed * P + predictedSkips dep la c hk pause) + C pause := by
  have h₂ := (serviceExcessRate_le_budget dep la c hk hR hp).trans
    (add_le_add le_rfl (allowance_le_predictions dep la c hk hR hp))
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le _ _).trans
    (add_le_add h₂ (Callback.callbackValue_rate dep c hR hp)))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_right _ (measurable_callbackValue dep c t)]
  exact lintegral_mono fun p => (tsub_add_cancel_of_le (callbackValue_le dep la c (S) t p)).ge

/-- Absolute cost adds the callback price once. The comparison of
settled decision losses above has already removed that common floor. -/
def receiverBudget (a : Fin R → ℝ) : ℝ≥0∞ :=
  c.roughness * paceCost + (c.missed * P + predictedSkips dep la c hk a + C a)

include hR hp in
private theorem controller_le_timed_predictions {t : ℝ≥0∞} (ht : TimingBound dep la c kn t) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ t + receiverBudget dep la c hk pause :=
  (Pace.controller_le dep la c hk ht).trans
    (add_le_add le_rfl (add_le_add le_rfl (missedRate_le_predictions dep la c hk hR hp)))

include hR hp in
theorem controller_le_predictions (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤
      settledTiming dep la c hk pairs + receiverBudget dep la c hk pause :=
  controller_le_timed_predictions dep la c hk hR hp (settledTiming_bounds dep la c hk pairs hR)

private theorem settledTiming_le_admitted (pairs : ℕ) :
    settledTiming dep la c hk pairs ≤ admittedTimingRate dep la c kn pairs :=
  (min_le_left ..).trans (probeTimingRate_le dep la c kn pairs)

include hR hp in
/-- This is the estimate using the receiver's first-cover readings
with a clock error allowance. Its inputs are full-prior moments. -/
theorem controller_le_receiver_estimates :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤
      Readout.probeRate dep la c hk + receiverBudget dep la c hk pause :=
  (controller_le_timed_predictions dep la c hk hR hp (Readout.timing_bounds dep la c hk hR)).trans
    (add_le_add (Readout.timingRate_le_probe dep la c hk hR) le_rfl)

include hR hp in
/-- Use the analytic timing cap and any one of the four skip estimates. -/
private theorem controller_le_skip_bound (pairs : ℕ) {skips : ℝ≥0∞}
    (hs : predictedSkips dep la c hk pause ≤ skips) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤
      admittedTimingRate dep la c kn pairs + (c.roughness * paceCost +
        (c.missed * P + skips + C pause)) :=
  (controller_le_predictions dep la c hk hR hp pairs).trans
    (add_le_add (settledTiming_le_admitted dep la c hk pairs)
      (add_le_add le_rfl (add_le_add (add_le_add le_rfl hs) le_rfl)))

/-- An analytic timing and device allowance independent of the unknown
command frequency. The coefficient of that frequency is M + M(1-u). -/
def fixedAllowance (pairs : ℕ) (a : Fin R → ℝ) : ℝ≥0∞ :=
  admittedTimingRate dep la c kn pairs + c.roughness * paceCost + base + (q * E a + C a)

include hR hp in
theorem controller_le_carried_forecast (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤
      fixedAllowance dep la c (kn := kn) pairs pause + ((c.missed : ℝ≥0∞) + q) * P := by
  refine (controller_le_skip_bound dep la c hk hR hp pairs
    (skips := base + q * (P + E pause))
    ((min_le_left ..).trans (min_le_left ..))).trans_eq ?_
  rw [fixedAllowance,mul_add q,add_mul]
  ac_rfl

include hR hp in
/-- A sufficient condition on the one outstanding prediction rate.
No assumption on a successful delivery or a particular trajectory
enters the comparison. The strict inequality remains to be proved. -/
theorem below_silence_of_carried_forecast (pairs : ℕ)
    (h : fixedAllowance dep la c (kn := kn) pairs pause + ((c.missed : ℝ≥0∞) + q) * P <
      ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  (controller_le_carried_forecast dep la c hk hR hp pairs).trans_lt
    (h.trans_le (unified_silence_leastExpectedCost_ge dep la c hR))

/-- The maximum expense independent of command coverage. The actual
receiver limits forward jumps even if a very long silence precedes a
catch-up, so a predicted mute now costs just the missed sample. -/
def jumpAllowance (pairs : ℕ) (a : Fin R → ℝ) : ℝ≥0∞ :=
  admittedTimingRate dep la c kn pairs + c.roughness * paceCost + Pace.jumpRate dep la c kn + C a

include hR hp in
theorem controller_le_jump_forecast (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤
      jumpAllowance dep la c (kn := kn) pairs pause + c.missed * P := by
  refine (controller_le_skip_bound dep la c hk hR hp pairs
    (predictedSkips_le_jump dep la c hk pause)).trans_eq ?_
  unfold jumpAllowance
  ac_rfl

include hR hp in
/-- A sufficient condition, still open on the full prior. -/
theorem below_silence_of_jump_forecast (pairs : ℕ)
    (h : jumpAllowance dep la c (kn := kn) pairs pause + c.missed * P <
      ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  (controller_le_jump_forecast dep la c hk hR hp pairs).trans_lt
    (h.trans_le (unified_silence_leastExpectedCost_ge dep la c hR))

/-- Fixed cost for the refill test. The late-slot limit enters
both the missed-output account and the skip bound. -/
def refillAllowance (pairs : ℕ) (a : Fin R → ℝ) : ℝ≥0∞ :=
  admittedTimingRate dep la c kn pairs + c.roughness * paceCost +
    refillBudget dep la c (kn := kn) (E a) + C a

/-- One silent output plus its part of the skip allowance. -/
def refillMutePrice : ℝ≥0∞ :=
  c.missed + ENNReal.ofReal
    (refillTerms kn.speedBound (tightParamsOfDeployment dep la c kn).playout.jumpRefill (M)).2

include hR hp in
theorem controller_le_refill_forecast (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤
      refillAllowance dep la c (kn := kn) pairs pause +
        refillMutePrice dep la c (kn := kn) * P := by
  refine (controller_le_skip_bound dep la c hk hR hp pairs
    (skips := refillBudget dep la c (kn := kn) (P + E pause))
    ((min_le_right ..).trans (min_le_right ..))).trans_eq ?_
  unfold refillAllowance refillBudget refillMutePrice
  rw [add_mul,mul_add]
  ac_rfl

include hR hp in
/-- The long-run command prediction rate remains open. This test
requires no estimate of individual restart positions. -/
theorem below_silence_of_refill_forecast (pairs : ℕ)
    (h : refillAllowance dep la c (kn := kn) pairs pause +
        refillMutePrice dep la c (kn := kn) * P <
      ENNReal.ofReal ((M) * dep.rate * Real.exp (-maxClockLogRate))) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  (controller_le_refill_forecast dep la c hk hR hp pairs).trans_lt
    (h.trans_le (unified_silence_leastExpectedCost_ge dep la c hR))

/-- The liminf of issued play credit. Each issued sample earns its
miss price before the device erasure check. The conditional means in
`expected` refer to actual receiver commands at the physical cutoff. -/
def issuedCreditRate : ℝ≥0∞ :=
  liminf (fun t => expected dep la c hk true t / ENNReal.ofReal t) atTop

/-- Replace the ideal conditional means in the savings comparison by
the bounded-memory command predictions used in the evaluator. Only
the total credit agrees in the limit. This does not bound the error
of a prediction at a particular slot. -/
theorem issuedCreditRate_eq_predicted :
    issuedCreditRate dep la c hk =
      liminf (fun t => predictedCredit dep la c hk t / ENNReal.ofReal t) atTop := by
  have hzero : longRun (fun _ => reserve) ≤ 0 := by
    have hf : reserve ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    exact le_of_eq (by simpa only [longRun,ENNReal.div_top] using
      (ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop (Or.inr hf)).limsup_eq)
  unfold issuedCreditRate
  apply le_antisymm
  · refine le_trans (transfer_margin ENNReal.zero_ne_top hzero ?_) (add_zero _).le
    intro t
    exact tsub_le_iff_left.mp (predictedCredit_error dep la c hk t)
  · refine le_trans (transfer_margin ENNReal.zero_ne_top hzero ?_) (add_zero _).le
    intro t
    unfold predictedCredit
    rw [tsub_le_iff_right,← issued_add_withheld dep la c hk t,add_assoc,add_comm reserve,← mul_add]
    refine add_le_add le_rfl (mul_le_mul_right ?_ _)
    refine (lintegral_mono (fun p => (Restart.prediction_prefix dep la c hk t p).1)).trans_eq ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]

/-- A credit threshold that can use actual first-cover timing and
issued positions. Both are expectations on the same full prior. -/
def issuedAllowance (pairs : ℕ) (a : Fin R → ℝ) : ℝ≥0∞ :=
  settledTiming dep la c hk pairs +
    c.roughness * paceCost + predictedSkips dep la c hk a + C a

theorem issuedAllowance_le_jump (pairs : ℕ) (a : Fin R → ℝ) :
    issuedAllowance dep la c hk pairs a ≤ jumpAllowance dep la c (kn := kn) pairs a :=
  add_le_add (add_le_add (add_le_add (settledTiming_le_admitted dep la c hk pairs) le_rfl)
    (predictedSkips_le_jump dep la c hk a)) le_rfl

include hR hp in
/-- No upper bound on the forecast error or the commanded jumps is
assumed. Taking the smaller of the timing bounds after integration
does not require the events responsible for skips to be independent. -/
theorem margin_of_predictions (pairs : ℕ) :
    issuedCreditRate dep la c hk - issuedAllowance dep la c hk pairs pause ≤
      margin dep la c hk := by
  let D := settledTiming dep la c hk pairs +
    c.roughness * paceCost + predictedSkips dep la c hk pause
  have hd : D ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := jumpAllowance dep la c (kn := kn) pairs pause)
      ?_ (le_trans le_self_add (issuedAllowance_le_jump dep la c hk pairs pause))
    unfold jumpAllowance admittedTimingRate Pace.jumpRate
    finiteness
  have hs := (skipRate_le_allowance dep la c hk hR hp).trans
    (allowance_le_predictions dep la c hk hR hp)
  have hdebit : longRun (debitMean dep la c (kn := kn)) ≤ D := by
    unfold D
    rw [add_assoc]
    exact (Pace.physical_add_le dep la c hk (settledTiming_bounds dep la c hk pairs hR)
      (skipPrefix dep la c (kn := kn))).trans (add_le_add le_rfl (add_le_add le_rfl hs))
  have hcredit : issuedCreditRate dep la c hk ≤ issuedMargin dep la c hk + D :=
    transfer_margin hd hdebit (fun _ => tsub_le_iff_right.mp le_rfl)
  have hcallback := tsub_le_iff_right.mp (margin_mem dep la c hk hR hp).1
  rw [tsub_le_iff_right,issuedAllowance,add_comm _ (C pause),← add_assoc]
  exact hcredit.trans (add_le_add hcallback le_rfl)

include hR hp in
/-- The analytic test needs only a lower bound on issued play credit. -/
theorem margin_of_issued_credit (pairs : ℕ) :
    issuedCreditRate dep la c hk - jumpAllowance dep la c (kn := kn) pairs pause ≤
      margin dep la c hk :=
  (tsub_le_tsub_left (issuedAllowance_le_jump dep la c hk pairs pause) _).trans
    (margin_of_predictions dep la c hk hR hp pairs)

include hR hp in
/-- The coverage comparison is open. Positive savings would follow
from a lower bound on issued play credit alone. -/
theorem below_silence_of_issued_credit (pairs : ℕ)
    (h : jumpAllowance dep la c (kn := kn) pairs pause < issuedCreditRate dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  below_silence dep la c hk
    ((tsub_pos_of_lt h).trans_le (margin_of_issued_credit dep la c hk hR hp pairs))

end Savings

end Unisono.Solutions.Tight.Bellman.CleanWindows
