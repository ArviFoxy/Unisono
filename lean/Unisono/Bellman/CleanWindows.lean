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
private theorem silence_by_speaker (p : U) :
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

/-- The four remaining physical costs and the actual service excess.
The restart charge uses the integer skip observed on this path. -/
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

/-- No worst-case restart cap and no split into limits of five separate
objective rates. This identity alone gives no sign for net savings. -/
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
This margin uses actual skips even if they cost less than the restart cap. -/
def margin : ℝ≥0∞ :=
  liminf (fun t => (expected dep la c hk false t - debitMean dep la c (kn := kn) t) /
    ENNReal.ofReal t) atTop

private theorem net_eq :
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
even if the skip bound is loose or the path has no chargeable restarts. -/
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
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let δ := ENNReal.ofReal (Callback.creditLimit dep c pause)
  have he : ∀ᶠ t in atTop, callbackMean dep c t / ENNReal.ofReal t < δ + ε :=
    eventually_lt_of_limsup_lt ((Callback.callbackValue_rate dep c hR hp).trans_lt
      (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.coe_ne_zero.mpr hε.ne')))
  unfold margin issuedMargin
  rw [add_assoc,← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [he] with t ht
  refine le_trans ?_ (add_le_add le_rfl ht.le)
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right (tsub_le_iff_right.mpr ?_) _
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
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          issuedRate dep la c hk))) atTop :=
  excess_of_settled_rates dep la c hk hτ (Readout.timing_bounds dep la c hk hR)
    (serviceExcessRate_le_issued dep la c hk)

end Savings

end Unisono.Solutions.Tight.Bellman.CleanWindows
