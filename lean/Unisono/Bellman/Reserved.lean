-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Readout
public import Unisono.Solutions.Adaptive.UnifiedTightProbCore
import Unisono.Solutions.Adaptive.LongRunBounds
import Unisono.Solutions.Adaptive.MeasurableOutputCost
import Unisono.Solutions.Adaptive.UnifiedTightMoments

/-!
# The contribution of reserved repairs to receiver service

A complete group exposes a potential symbol at every reserved ordinal.
Integrate the erasure count over those opportunities, including rows
withheld by the sender. On the event with enough surviving symbols, a
miss requires late or withheld packets. This comparison never modifies
the history or credits a packet just because it could have been sent.

Pay back all recoveries outside the mask. Inside it, ignoring retries
and copies only overcharges targets that they actually rescue after
a shortfall. Take the long-run rate jointly with interruptions.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Reserved
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (physicalDelay)
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (EvalWeights)
open Erasure

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [support : TimingSupport pop]
variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (T : Time)

local notation "P" => tightParamsOfDeployment dep la c kn
local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn

section Deadline

/-- Test the indicated packet at its physical handover against the
target's deadline. On a complete group the following lemmas identify
the ordinal and prove authorization whenever the sender enables the row. -/
def onTime (a b : ℕ) (p : UnifiedSpace H R) : Prop :=
  let cfg := AlgConfig.ofDeployment dep
  ∃ q, originalIndex dep la c hk p r b = some q ∧
    ∃ t, (W p).network.deliver dep.sender (dep.host r) ((W p).source.handed b)
      (q + rowOffset (P).fecK a b) = some t ∧
      physicalDelay cfg (P) r ((W p).source.capture (a * cfg.capBlock)) t ≤
        physicalPrice dep la c hk p r a

private theorem arrived_of_onTime (a b q i : ℕ) (p : UnifiedSpace H R)
    (hi : originalIndex dep la c hk p r b = some q)
    (ho : offered dep la c r a (q + rowOffset (P).fecK a b) kn p i)
    (hs : sentInHandover dep la c hk r b (q + rowOffset (P).fecK a b) p)
    (ht : onTime dep la c hk r a b p) : arrived dep la c hk r a p i := by
  obtain ⟨q',hq',t,hd,ht⟩ := ht
  cases Option.some.inj (hi.symm.trans hq')
  apply decide_eq_true
  apply (through_iff dep la c hk r a p i).mp
  refine ⟨_,(through_succ dep la c hk r a _ p i).mpr (.inr ⟨ho,t,?_,ht⟩)⟩
  rw [sendInstant_of_handover dep la c hk r p hs]
  exact hd

omit pop support [DecidableEq H] [Fintype H] in
private theorem data_mem (k a n m : ℕ) (hm : m < k) :
    a / k * k + m ∈ protectedGroup k n a := by
  rw [protectedGroup,List.mem_reverse,List.mem_range'_1]
  omega

private theorem data_arrived (a m : ℕ) (p : UnifiedSpace H R)
    (hc : complete dep la c r T kn (members dep la c kn (P).fecParities a) p)
    (hm : m < (P).fecK)
    (ht : onTime dep la c hk r a (a / (P).fecK * (P).fecK + m) p) :
    arrived dep la c hk r a p m := by
  let k := (P).fecK
  let j := a / k * k + m
  have hkeep := (hc.2.2 j (data_mem k a _ m hm)).2
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
    (originalIndex_of_budget dep la c hk p r j hc.1 hc.2.1 hkeep)
  obtain ⟨ho,hs⟩ := originalIndex_offer dep la c hk r p hkeep hq
  have hk' : 0 < k := le_max_left 1 _
  have hd : j / k = a / k := by
    unfold j
    rw [mul_comm _ k,Nat.mul_add_div hk',Nat.div_eq_of_lt hm,add_zero]
  have hmod : j % k = m := by
    have h := Nat.div_add_mod' j k
    rw [hd] at h
    exact Nat.add_left_cancel h
  have hoff : rowOffset k a j = 0 := by
    unfold rowOffset j
    rw [Nat.succ_mul,ite_eq_left (Nat.add_lt_add_left hm _)]
  apply arrived_of_onTime dep la c hk r a j q m p hq _ _ ht
  · rw [hoff,Nat.add_zero]
    have he : (DerivedParams.fecKPos (P) : ℕ) = k := max_eq_right hk'
    unfold offered at ho ⊢
    dsimp only at ho ⊢
    rw [he,hd,hmod] at ho
    rw [he]
    exact ho
  · rw [hoff,Nat.add_zero]
    exact hs

/-- The actual authorized row in this handover. A copy, an unused
ordinal or a later repair cannot satisfy this test. -/
def issued (a t : ℕ) (p : UnifiedSpace H R) : Prop :=
  let k := (P).fecK
  let b := parityHandover k a t
  ∃ q, originalIndex dep la c hk p r b = some q ∧
    sentInHandover dep la c hk r b (q+1) p ∧ offered dep la c r a (q+1) kn p (k+t)

theorem issued_of_paced (a t : ℕ) (p : UnifiedSpace H R)
    (hr : dep.host r ≠ dep.sender) (hrow : t ∈ pacedRows dep la c hk r p a) :
    issued dep la c hk r a t p := by
  obtain ⟨q,hq,_,he,ho⟩ := pacedRows_offer dep la c hk r p a t hr hrow
  exact ⟨q,hq,he,ho⟩

private theorem parity_arrived (a t : ℕ) (p : UnifiedSpace H R)
    (hi : issued dep la c hk r a t p)
    (hs : onTime dep la c hk r a (parityHandover (P).fecK a t) p) :
    arrived dep la c hk r a p ((P).fecK+t) := by
  let k := (P).fecK
  let b := parityHandover k a t
  obtain ⟨q,hq,he,ho⟩ := hi
  have hoff : rowOffset k a b = 1 := ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))
  apply arrived_of_onTime dep la c hk r a b q _ p hq _ _ hs
  · rw [hoff]; exact ho
  · rw [hoff]; exact he

/-- The target can use any k distinct timely symbols. Each shortfall
below counts a single ordinal, regardless of subsequent copies. -/
def unavailable (requireSent : Bool) (a : ℕ) (p : UnifiedSpace H R) : ℕ :=
  let k := (P).fecK
  (∑ m ∈ range k, if onTime dep la c hk r a (a / k * k + m) p then 0 else 1) +
    ∑ t ∈ range (P).fecParities,
      if (requireSent = true → issued dep la c hk r a t p) ∧
        onTime dep la c hk r a (parityHandover k a t) p then 0 else 1

/-- The masked physical event and its price use the same K + P draws.
No delivery or playback hypothesis enters the mask. -/
def capable (a : ℕ) (p : UnifiedSpace H R) : Prop :=
  eligible dep la c hk r T (P).fecParities a (P).fecParities p

def unserved (a : ℕ) (p : UnifiedSpace H R) : Prop :=
  capable dep la c hk r T a p ∧ ¬repaired dep la c hk r a p

def short (a : ℕ) (p : UnifiedSpace H R) : Prop :=
  capable dep la c hk r T a p ∧ (P).fecParities < unavailable dep la c hk r true a p

/-- Time loss has priority. Charge withheld rows only if activating all
of them at these same physical ordinals would have met the deadline. -/
def delayed (a : ℕ) (p : UnifiedSpace H R) : Prop :=
  capable dep la c hk r T a p ∧ (P).fecParities < unavailable dep la c hk r false a p

def withheld (a : ℕ) (p : UnifiedSpace H R) : Prop :=
  short dep la c hk r T a p ∧ unavailable dep la c hk r false a p ≤ (P).fecParities

/-- Even ignoring every copy and retransmission, enough on-time
reserved symbols force recovery. Reordering cannot reduce the count. -/
theorem short_of_unserved (a : ℕ) (p : UnifiedSpace H R)
    (h : unserved dep la c hk r T a p) : short dep la c hk r T a p := by
  have hdef := ((rank_deficit dep la c hk r a p).mp h.2).2
  let k := (P).fecK
  let n := (P).fecParities
  have hdata : missing dep la c hk r a p ≤
      ∑ m ∈ range k, if onTime dep la c hk r a (a / k * k + m) p then 0 else 1 := by
    refine sum_le_sum fun m hm => ?_
    split
    next ht =>
      rw [data_arrived dep la c hk r T a m p h.1.1 (mem_range.mp hm) ht]
      exact le_rfl
    exact Bool.toNat_le _
  have hrows : n ≤ rows dep la c hk r a p + ∑ t ∈ range n,
      if (Bool.true = true → issued dep la c hk r a t p) ∧
        onTime dep la c hk r a (parityHandover k a t) p then 0 else 1 := by
    rw [rows]
    dsimp only
    rw [← sum_add_distrib]
    have he : n = ∑ _t ∈ range n, 1 := by simp
    refine he.le.trans (sum_le_sum fun t ht => ?_)
    split
    next hs =>
      rw [parity_arrived dep la c hk r a t p (hs.1 rfl) hs.2]
      exact le_rfl
    exact Nat.le_add_left _ _
  exact ⟨h.1,hrows.trans_lt (Nat.add_lt_add_right (hdef.trans_le hdata) _)⟩

/-- Withholding can be charged only when the feedback scheduler
left an actual timely opportunity unused. A successful but late row
can never be such a witness. -/
theorem withheld_row (a : ℕ) (p : UnifiedSpace H R)
    (h : withheld dep la c hk r T a p) :
    ∃ t < (P).fecParities, t ∉ pacedRows dep la c hk r p a ∧
      onTime dep la c hk r a (parityHandover (P).fecK a t) p := by
  by_contra! hn
  refine (not_le.mpr h.1.2) (le_trans ?_ h.2)
  unfold unavailable
  refine add_le_add le_rfl (sum_le_sum fun t ht => ?_)
  split
  · exact Nat.zero_le _
  next hno =>
    split
    next ho =>
      have hs := Classical.byContradiction fun hx => hn t (mem_range.mp ht) hx ho.2
      exact (hno ⟨fun _ => issued_of_paced dep la c hk r a t p h.1.1.1.2.1 hs,ho.2⟩).elim
    exact le_rfl

private theorem unavailable_mono (a : ℕ) (p : UnifiedSpace H R) :
    unavailable dep la c hk r false a p ≤ unavailable dep la c hk r true a p := by
  refine add_le_add le_rfl (sum_le_sum fun t _ => ?_)
  split
  · exact Nat.zero_le _
  next hno =>
    split
    next h => exact (hno ⟨fun _ => h.1 rfl,h.2⟩).elim
    exact le_rfl

private theorem measurable_onTime (a b : ℕ) : MeasurableSet {p | onTime dep la c hk r a b p} := by
  have hw := unifiedWorld_measurableWorld dep
  simp only [onTime,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun q => (measurableSet_eq_fun
    (measurable_originalIndex dep la c hk r b) (measurable_const (a := some q))).inter
      (measurable_deadline dep la c hk r a ((hw.deliver dep.sender (dep.host r)).comp
        ((measurable_id.prodMk (hw.handed b)).prodMk
          (measurable_const (a := q + rowOffset (P).fecK a b)))))

private theorem measurable_issued (a t : ℕ) : MeasurableSet {p | issued dep la c hk r a t p} := by
  let b := parityHandover (P).fecK a t
  simp only [issued,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_eq_fun (measurable_originalIndex dep la c hk r b) measurable_const).inter
      ((measurable_sentInHandover dep la c hk r b (q+1)).inter
        (measurable_offered dep la c r a (q+1) kn _))

private theorem measurable_unavailable (requireSent : Bool) (a : ℕ) :
    Measurable (unavailable dep la c hk r requireSent a) := by
  unfold unavailable
  refine (Finset.measurable_sum _ fun m _ => Measurable.ite
    (measurable_onTime dep la c hk r a _) measurable_const measurable_const).add
      (Finset.measurable_sum _ fun t _ => Measurable.ite ?_ measurable_const measurable_const)
  have hs : MeasurableSet {p | requireSent = true → issued dep la c hk r a t p} := by
    cases requireSent
    · simp
    · simpa using measurable_issued dep la c hk r a t
  exact hs.inter (measurable_onTime dep la c hk r a _)

private theorem delayed_meas (a : ℕ) : MeasurableSet {p | delayed dep la c hk r T a p} :=
  (eligible_meas dep la c hk r T _ a _).inter
    (measurableSet_lt measurable_const (measurable_unavailable dep la c hk r false a))

private theorem split_short (p : UnifiedSpace H R) :
    frames dep T (short dep la c hk r T) p =
      frames dep T (delayed dep la c hk r T) p + frames dep T (withheld dep la c hk r T) p := by
  rw [frames,frames,frames,← Nat.mul_add,← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  by_cases hc : capable dep la c hk r T a p
  · have hm := unavailable_mono dep la c hk r a p
    simp only [short,delayed,withheld,hc,true_and]
    split_ifs <;> omega
  simp only [short,delayed,withheld,hc,false_and,↓reduceIte,add_zero]

end Deadline

section Cost

/-- Expected lost originals beyond the capability of the reservation,
including incomplete groups. The expectation prices both kinds of packet
before averaging over common disturbances. -/
def tail : ℝ≥0∞ :=
  exposure dep la c hk T - Erasure.potential dep la c T kn (P).fecParities (P).fecParities

/-- Charge an unsuccessful target whose reservation survived on the
wire. Other successful repairs beyond that group are ignored. -/
def wire : ℝ≥0∞ :=
  tail dep la c hk T + correction dep T (fun r => unserved dep la c hk r T)

/-- Remove the receiver recovery test as well. This upper bound only
needs the selected ordinals, pacing decisions and target deadline. -/
def beforeRetries : ℝ≥0∞ :=
  tail dep la c hk T + correction dep T (fun r => short dep la c hk r T)

/-- Refund all actual successes outside the group calculation, even
when there are too many erasures or the group straddles T. -/
def outsideCredit : ℝ≥0∞ :=
  correction dep T (fun r => outside dep la c hk r T (P).fecParities (P).fecParities)

/-- Insufficient timely symbols from the indicated sends, but some
other delivery makes the receiver whole by the same deadline. -/
def rescued (a : ℕ) (p : UnifiedSpace H R) : Prop :=
  short dep la c hk r T a p ∧ repaired dep la c hk r a p

def rescueCredit : ℝ≥0∞ :=
  correction dep T (fun r => rescued dep la c hk r T)

def price : ℝ≥0∞ :=
  beforeRetries dep la c hk T - outsideCredit dep la c hk T

private theorem balance (p : UnifiedSpace H R) :
    repairedLossFrames dep la c hk r T p + frames dep T (unserved dep la c hk r T) p =
      observedFrames dep la c hk r T (P).fecParities (P).fecParities p +
        frames dep T (outside dep la c hk r T (P).fecParities (P).fecParities) p := by
  simp only [observedFrames,frames,repairedLossFrames,← Nat.mul_add,← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  change (originalLost dep la c hk r a p && repaired dep la c hk r a p).toNat + _ = _
  unfold unserved capable outside
  by_cases h : eligible dep la c hk r T (P).fecParities a (P).fecParities p
  · cases hr : repaired dep la c hk r a p <;> simp [h,h.2.1]
  · cases hr : repaired dep la c hk r a p <;> simp [h]
    cases originalLost dep la c hk r a p <;> rfl

private theorem unserved_meas (a : ℕ) : MeasurableSet {p | unserved dep la c hk r T a p} := by
  have hr : MeasurableSet {p | repaired dep la c hk r a p} := by
    simp only [repaired,← exists_recoveredThrough dep la c hk r a,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun q => measurable_recoveredThrough dep la c hk r a q
  exact (eligible_meas dep la c hk r T _ a _).inter hr.compl

private theorem split_rescues (p : UnifiedSpace H R) :
    frames dep T (unserved dep la c hk r T) p + frames dep T (rescued dep la c hk r T) p =
      frames dep T (short dep la c hk r T) p := by
  rw [frames,frames,frames,← Nat.mul_add,← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  by_cases h : unserved dep la c hk r T a p
  · simp [rescued,h,short_of_unserved dep la c hk r T a p h,h.2]
  by_cases hs : short dep la c hk r T a p
  · have hr : repaired dep la c hk r a p := by
      by_contra hn
      exact h ⟨hs.1,hn⟩
    simp [rescued,h,hs,hr]
  simp [rescued,h,hs]

/-- Disjoint charges for physical timing and the sender decision,
including opportunities later recovered by a different packet. -/
theorem beforeRetries_eq :
    beforeRetries dep la c hk T = tail dep la c hk T +
      (correction dep T (fun r => delayed dep la c hk r T) +
        correction dep T (fun r => withheld dep la c hk r T)) := by
  unfold beforeRetries correction
  rw [← expected_add (fun r => frames_meas dep T _ (delayed_meas dep la c hk r T))]
  exact congrArg (_ + ·) (congrArg expectedCount (funext fun r => funext (split_short dep la c hk r T)))

theorem tail_le_physical :
    tail dep la c hk T ≤ physicalTail dep la c T kn (P).fecParities (P).fecParities :=
  tailRisk_le_physical dep la c hk T _ _

theorem tail_eq_physical (hb : tightFreshAudioBudgetOk dep la c kn) :
    tail dep la c hk T = physicalTail dep la c T kn (P).fecParities (P).fecParities :=
  tailRisk_eq_physical dep la c hk T _ _ hb

/-- The ceiling used by the simulator discards exactly the recoveries
outside the mask. This identity is in expectation over the full law. -/
theorem wire_eq :
    wire dep la c hk T = residual dep la c hk T 0 + outsideCredit dep la c hk T := by
  unfold Erasure.residual
  rw [← expected_repaired_eq dep la c hk T 0 (Nat.zero_le _)]
  refine ceiling_algebra (exposure_finite dep la c hk T)
    (potential_le dep la c hk T _ _ le_rfl) (repair_le dep la c hk T) ?_
  rw [← expected_observed_eq dep la c hk T _ _ le_rfl]
  unfold outsideCredit correction
  rw [← expected_add (fun r => measurable_repairedLossFrames dep la c hk r T),
    ← expected_add (fun r => measurable_observedFrames dep la c hk r T _ _)]
  simp_rw [balance]

/-- After the refund, the only overcharge is a rescue inside the mask.
In particular each charged shortfall can cost at most one recovery. -/
theorem price_eq :
    price dep la c hk T = residual dep la c hk T 0 + rescueCredit dep la c hk T := by
  have h : wire dep la c hk T + rescueCredit dep la c hk T = beforeRetries dep la c hk T := by
    unfold wire rescueCredit beforeRetries correction
    rw [add_assoc,← expected_add (fun r => frames_meas dep T _ (unserved_meas dep la c hk r T))]
    simp_rw [split_rescues]
  symm
  have hf : outsideCredit dep la c hk T ≠ ⊤ := correction_finite dep T _
  apply ENNReal.eq_sub_of_add_eq hf
  rw [add_right_comm,← wire_eq]
  exact h

/-- Evaluate the charge without testing for recovery inside the mask.
The purely physical tail is exact when the fresh audio budget fits. -/
theorem price_le_split :
    price dep la c hk T ≤
      physicalTail dep la c T kn (P).fecParities (P).fecParities +
        (correction dep T (fun r => delayed dep la c hk r T) +
         correction dep T (fun r => withheld dep la c hk r T)) - outsideCredit dep la c hk T := by
  rw [price,beforeRetries_eq]
  exact tsub_le_tsub (add_le_add (tail_le_physical dep la c hk T) le_rfl) le_rfl

theorem rescueCredit_le :
    rescueCredit dep la c hk T ≤ Erasure.potential dep la c T kn (P).fecParities (P).fecParities := by
  rw [← expected_observed_eq dep la c hk T _ _ le_rfl]
  apply count_mono
  intro r p
  refine Nat.mul_le_mul_left _ (sum_le_sum fun a _ => ?_)
  split
  next h => exact (ite_eq_left h.1.1).symm.le
  exact Nat.zero_le _

/-- Convert charged blocks to the requests made by the real callback,
retaining late non-loss events and partial block corrections once. -/
def requested (wireCost : ℝ≥0∞) : ℝ≥0∞ :=
  wireCost + expectedCount (fun r p => Tight.playbackDebit dep la c hk r T p) -
    expectedCount (fun r p => lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p)

theorem requested_bounds :
    averagedPacketCharge dep la c hk T ≤ requested dep la c hk T (price dep la c hk T) ∧
    requested dep la c hk T (price dep la c hk T) ≤
      averagedPacketCharge dep la c hk T + rescueCredit dep la c hk T := by
  rw [← charge_eq dep la c hk T 0 (Nat.zero_le _)]
  rw [price_eq]
  unfold requested charge
  refine ⟨tsub_le_tsub (add_le_add le_self_add le_rfl) le_rfl,tsub_le_iff_right.mpr ?_⟩
  rw [add_right_comm _ (rescueCredit dep la c hk T),add_right_comm _ (rescueCredit dep la c hk T)]
  exact add_le_add le_tsub_add le_rfl

end Cost

section Rate

variable (kn) in
def interruptions (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (W p).accruedOutputs (fun r k =>
    (discontinuityAt ((S).plays (W p) la r) k : ℝ≥0∞)) T

variable (kn) in
private theorem measurable_interruptions :
    Measurable (interruptions dep la c kn T) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  unfold interruptions
  simpa only [World.accruedCost,ENNReal.coe_zero,ENNReal.coe_one,
    zero_mul,zero_add,one_mul] using
    (measurable_accruedCost_of_world (unifiedWorld_measurableWorld dep)
      (unifiedTightSolution_codedMeasurable dep la c kn) la
      {sync := 0, latency := 0, tracking := 0, roughness := 0, missed := 0, discontinuities := 1} T)

/-- Use exactly the same interruption sequence and callback floor as
the receiver Bellman comparison. The controller still sees all six prices. -/
def servicePrefix (kn : TightKnobs ℝ) (misses : ℝ≥0∞) : ℝ≥0∞ :=
  c.missed * misses + (∫⁻ p, c.discontinuities * (W p).accruedOutputs
    (fun r k => (discontinuityAt ((unifiedTightSolution dep la c kn).plays (W p) la r) k : ℝ≥0∞)) T ∂unifiedMeasure) -
      (∫⁻ p, callbackValue dep c T p ∂unifiedMeasure)

omit [Fintype H] in
private theorem prefix_mono (kn : TightKnobs ℝ) {u v : ℝ≥0∞} (h : u ≤ v) :
    servicePrefix dep la c T kn u ≤ servicePrefix dep la c T kn v :=
  tsub_le_tsub (add_le_add (mul_le_mul_right h _) le_rfl) le_rfl

private theorem service_le_prefix :
    (∫⁻ p, serviceExcess dep la c (kn := kn) T p ∂unifiedMeasure) ≤
      servicePrefix dep la c T kn (averagedPacketCharge dep la c hk T) := by
  have hf : (∫⁻ p, callbackValue dep c T p ∂unifiedMeasure) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (silencePrefix_finite dep la c T) (lintegral_mono fun p => ?_)
    refine (callbackValue_le dep la c (CodedSolution.silence : CodedSolution H R Unit) T p).trans ?_
    exact add_le_add le_add_self le_rfl
  apply ENNReal.le_sub_of_add_le_right hf
  rw [← lintegral_add_right _ (measurable_callbackValue dep c T)]
  have he (p : UnifiedSpace H R) :
      serviceExcess dep la c (kn := kn) T p + callbackValue dep c T p =
        serviceCost c (W p) ((S).plays (W p) la) T :=
    tsub_add_cancel_of_le (callbackValue_le dep la c (S) T p)
  have hd : Measurable fun p => c.discontinuities * (W p).accruedOutputs
      (fun r k => (discontinuityAt ((S).plays (W p) la r) k : ℝ≥0∞)) T :=
    measurable_const.mul (measurable_interruptions dep la c kn T)
  simp_rw [he,serviceCost]
  rw [lintegral_add_right _ hd,lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact add_le_add (mul_le_mul_right (expected_missed_le_packetCharge dep la c hk T) _) le_rfl

def rate : ℝ≥0∞ :=
  longRun fun t => servicePrefix dep la c t kn (requested dep la c hk t (price dep la c hk t))

/-- All terms are integrated on the same prefix. This is the service
term removed from betweenLoss, with its common callback value deducted. -/
theorem serviceExcessRate_le :
    serviceExcessRate dep la c (kn := kn) ≤ rate dep la c hk := by
  unfold serviceExcessRate rate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    ((service_le_prefix dep la c hk t).trans
      (prefix_mono dep la c t kn (requested_bounds dep la c hk t).1)) _)

/-- Separate the cost of physical losses, the deadline and sender
admission. Copy and retry successes outside the mask retain their credit. -/
theorem rate_le_split :
    rate dep la c hk ≤ longRun fun t =>
      servicePrefix dep la c t kn (requested dep la c hk t
        (physicalTail dep la c t kn (P).fecParities (P).fecParities +
          (correction dep t (fun r => delayed dep la c hk r t) +
           correction dep t (fun r => withheld dep la c hk r t)) - outsideCredit dep la c hk t)) := by
  unfold rate longRun
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  exact prefix_mono dep la c t kn (tsub_le_tsub
    (add_le_add (price_le_split dep la c hk t) le_rfl) le_rfl)

/-- The error of omitting further sends inside the mask costs at most
one missed-frame price per rescued frame, at the common long-run rate. -/
theorem rate_le :
    rate dep la c hk ≤
      (longRun fun t => servicePrefix dep la c t kn (averagedPacketCharge dep la c hk t)) +
        c.missed * longRun (rescueCredit dep la c hk) := by
  refine le_trans ?_ (le_trans (longRun_add_le
    (fun t => servicePrefix dep la c t kn (averagedPacketCharge dep la c hk t))
    (fun t => c.missed * rescueCredit dep la c hk t))
    (add_le_add le_rfl (longRun_const_mul_le ENNReal.coe_ne_top _)))
  unfold rate longRun
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  refine (prefix_mono dep la c t kn (requested_bounds dep la c hk t).2).trans ?_
  unfold servicePrefix
  rw [mul_add,add_right_comm _ (_ * rescueCredit dep la c hk t)]
  apply tsub_le_iff_right.mpr
  rw [add_right_comm _ (_ * rescueCredit dep la c hk t)]
  exact add_le_add le_tsub_add le_rfl

/-- A finite price per second even for arbitrarily long outages.
A tighter bound retains the joint probabilities in rescueCredit_le. -/
theorem rescueCredit_rate_le :
    longRun (rescueCredit dep la c hk) ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) := by
  refine le_trans ?_ (longRun_ofReal_linear_add_const_le _ 1)
  unfold longRun
  refine limsup_le_limsup (eventually_atTop.2 ⟨0,fun t ht => ENNReal.div_le_div_right ?_ _⟩)
  refine (rescueCredit_le dep la c hk t).trans ((potential_le dep la c hk t _ _ le_rfl).trans
    ((exposure_le_capture dep la c hk t).trans ?_))
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one
    (mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le) ht)).le

end Rate

section Savings

local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)

private theorem accepted_meas : Measurable (acceptedCredit dep la c hk T) := by
  have h (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
      ((1 - (outputCheck dep la c hk p r k).minimum : ℕ) : ℝ≥0∞) =
        if Gap.state ((S).plays (W p) la r) (k+1) then 1 else 0 := by
    rw [InputCheck.mute_eq (outputCheck_agrees dep la c hk p r k),Gap.state]
    cases (S).plays (W p) la r k <;> simp
  unfold acceptedCredit
  simp_rw [h]
  exact measurable_const.mul (measurable_accruedOutputs_indicator dep
    (fun p r k => Gap.state ((S).plays (W p) la r) (k+1) = true)
    (fun r k => state_true dep la c (kn := kn) r (k+1)) T)

/-- The service envelope already includes the whole-frame restart
allowance. There is no second restart charge in the comparison to silence. -/
private theorem slot_le (p : UnifiedSpace H R) (k : ℕ) :
    1 + extraCapAt dep (W p) r ((S).plays (W p) la r) k ≤
      blockMaximum dep la c hk p r k + (1 - (outputCheck dep la c hk p r k).minimum) := by
  have hs := (outputService_delivery_bounds dep la c hk p r k).2
  dsimp only [blockMaximum,InputCheck.maximum] at *
  omega

private theorem debit_le (p : UnifiedSpace H R) :
    (W p).accruedCost ((Z).plays (W p) la) c T + Bellman.playbackDebit dep la c kn T p ≤
      nonMissPrefix dep la c T p kn + c.missed *
        roomMean (fun r p => (playbackMaximum dep la c hk r T p : ℝ≥0∞)) p +
          acceptedCredit dep la c hk T p := by
  rw [silence_eq,Bellman.playbackDebit,acceptedCredit,add_left_comm,add_assoc,
    ← mul_add,← mul_add]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  have ho := unifiedWorld_output_exists dep p T
  simp only [World.accruedOutputs_eq_sum _ _ ho,roomMean,← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  refine le_trans ?_ (add_le_add (Nat.cast_le.mpr (block_le_playback dep la c hk r T p)) le_rfl)
  rw [Nat.cast_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  exact_mod_cast slot_le dep la c hk r p k

/-- All six prices use the same trajectory and horizon. The only
additional allowance over the packet charge is the rescue credit. -/
def payment : ℝ≥0∞ :=
  (∫⁻ p, nonMissPrefix dep la c T p kn ∂unifiedMeasure) +
    c.missed * requested dep la c hk T (price dep la c hk T)

theorem payment_bounds :
    silencePrefix dep la c T + charged dep la c kn T ≤ payment dep la c hk T + earned dep la c hk T ∧
    payment dep la c hk T ≤ weightedErasurePrefix dep la c hk T 0 + c.missed * rescueCredit dep la c hk T := by
  obtain ⟨hl,hu⟩ := requested_bounds dep la c hk T
  unfold payment
  constructor
  · refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_right
      ((playback_le_averagedPacketCharge dep la c hk T).trans hl) _)) le_rfl)
    unfold silencePrefix charged earned
    rw [← lintegral_add_left ((unified_silence_unifiedCompared dep la c
        kn.speedBound).measurableAccrued T),← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← lintegral_add_left (measurable_nonMissPrefix dep la c T kn),
      ← lintegral_add_right _ (accepted_meas dep la c hk T)]
    exact lintegral_mono (debit_le dep la c hk T)
  · rw [weightedErasurePrefix,Erasure.charge_eq dep la c hk T 0 (Nat.zero_le _),add_assoc,← mul_add]
    exact add_le_add le_rfl (mul_le_mul_right hu _)

/-- Lower bound on the existing sustained net credit, before the
infinite-horizon comparison to silence. A zero bound is inconclusive. -/
theorem margin_le :
    liminf (fun t => (silencePrefix dep la c t - payment dep la c hk t) /
      ENNReal.ofReal t) atTop ≤ savingsMargin dep la c hk := by
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  by_cases h : silencePrefix dep la c t ≤ payment dep la c hk t
  · rw [tsub_eq_zero_of_le h]
    exact zero_le
  have hp := ne_top_of_le_ne_top (silencePrefix_finite dep la c t) (not_le.mp h).le
  have he := ne_top_of_le_ne_top (silencePrefix_finite dep la c t) (earned_le dep la c hk t)
  have hb := (payment_bounds dep la c hk t).1
  have hd := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp,he⟩) (le_add_left le_rfl |>.trans hb)
  apply ENNReal.le_sub_of_add_le_right hd
  apply (ENNReal.add_le_add_iff_left hp).mp
  rw [← add_assoc,add_tsub_cancel_of_le (not_le.mp h).le]
  exact hb

end Savings

section Comparison

local notation "J" => stepPrice dep.rate kn.speedBound (EvalWeights.ofWeights c)
local notation "fee" => ENNReal.ofReal (J / 3)
local notation "smooth" t:max p:max => World.accruedOutputs (W p)
  (smoothRoughness (W p) (CodedSolution.plays (S) (W p) la)) t

include hk in
omit [Fintype H] in
/-- For the same interrupted playback, one cross-gap speed change per
break and one boundary step suffice. This holds even when the last
continuous step after a break lies beyond the accounting horizon. -/
theorem rough_le_breaks (p : UnifiedSpace H R) :
    c.roughness * (W p).accruedOutputs (billedRoughness true (W p) ((S).plays (W p) la)) T ≤
      fee + fee * interruptions dep la c kn T p := by
  unfold interruptions
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T),
    World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T),
    mul_left_comm,mul_sum _ _ (c.roughness : ℝ≥0∞)]
  refine (mul_le_mul_right (sum_le_sum fun i _ => rough_breaks_le dep la c hk p i _) _).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,
    ← mul_assoc,← mul_sum]
  exact add_le_add ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le)
    (mul_left_comm _ _ _).le

/-- Breaks already counted by the objective pay for the possible
speed change across a gap. Misses already include the restart skips. -/
def servicePayment : ℝ≥0∞ :=
  c.missed * requested dep la c hk T (price dep la c hk T) +
    (c.discontinuities + fee) * ∫⁻ p, interruptions dep la c kn T p ∂unifiedMeasure

private theorem payment_le (f : UnifiedSpace H R → ℝ≥0∞) (hm : Measurable f)
    (ht : ∀ p, let w := W p
      let x := (S).plays w la
      c.sync * w.accruedFrames (w.syncCost x) T +
        c.latency * w.accruedFrames (w.latencyCost x) T +
        c.tracking * w.accruedFrames (w.trackingCost x) T ≤ f p) :
    payment dep la c hk T ≤
      ((∫⁻ p, f p ∂unifiedMeasure) + (fee + c.roughness *
        ∫⁻ p, smooth T p ∂unifiedMeasure)) + servicePayment dep la c hk T := by
  let d : ℝ≥0∞ := c.discontinuities + fee
  have hd : d ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.ofReal_ne_top⟩
  have hb : (∫⁻ p, nonMissPrefix dep la c T p kn ∂unifiedMeasure) ≤
      ∫⁻ p, f p + ((fee + c.roughness * smooth T p) +
        d * interruptions dep la c kn T p) ∂unifiedMeasure := by
    refine lintegral_mono fun p => ?_
    simp only [nonMissPrefix,accrued_roughness_eq true,↓reduceIte,mul_add]
    rw [add_assoc]
    refine add_le_add (ht p) ?_
    refine (add_le_add (add_le_add (rough_le_breaks dep la c hk T p) le_rfl) le_rfl).trans_eq ?_
    unfold d interruptions
    rw [add_mul]
    ac_rfl
  have hi : Measurable fun p => d * interruptions dep la c kn T p :=
    measurable_const.mul (measurable_interruptions dep la c kn T)
  rw [lintegral_add_left hm,lintegral_add_right _ hi,
    lintegral_const_mul' _ _ hd,lintegral_add_left measurable_const,lintegral_const,
    measure_univ,mul_one,lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hb
  unfold payment servicePayment
  refine (add_le_add hb le_rfl).trans_eq ?_
  unfold d
  ac_rfl

/-- Use the covered clock moment instead of the worst-case network
radius. Neither the clock term nor the joint service rate is assumed
small. They are expectations under the implemented policy. -/
def probeBill (pairs : ℕ) : ℝ≥0∞ :=
  probeTimingRate dep la c kn pairs + c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
    longRun (servicePayment dep la c hk)

/-- Price the three frame objectives at the receiver's request histories.
All six weights enter both this charge and the decisions it evaluates. -/
def readoutBill : ℝ≥0∞ :=
  Readout.timingRate dep la c hk + c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
    longRun (servicePayment dep la c hk)

private theorem payment_of_timing {x : ℝ≥0∞} (hx : TimingBound dep la c kn x) :
    longRun (payment dep la c hk) ≤
      x + c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        longRun (servicePayment dep la c hk) := by
  obtain ⟨f,hm,ht,hf⟩ := hx
  have hzero : longRun (fun _ => fee) ≤ 0 := by
    simpa only [zero_mul,zero_add,ENNReal.ofReal_zero] using
      (longRun_ofReal_linear_add_const_le 0 (J / 3))
  have hs := (longRun_const_mul_le (ENNReal.coe_ne_top (r := c.roughness))
    (fun t => ∫⁻ p, smooth t p ∂unifiedMeasure)).trans
      (mul_le_mul_right (unifiedTightSolution_longRun_smooth_le dep la c hk) _)
  have hstep := (longRun_add_le _ _).trans (add_le_add hzero hs)
  rw [zero_add] at hstep
  have hfixed := (longRun_add_le _ _).trans (add_le_add hf hstep)
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add hfixed le_rfl))
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (payment_le dep la c hk t (f t) (hm t) (fun p => ht p t)) _)

theorem payment_rate_le (pairs : ℕ) (hR : 0 < R) :
    longRun (payment dep la c hk) ≤ probeBill dep la c hk pairs :=
  payment_of_timing dep la c hk (probeTiming_bounds dep la c hk pairs hR)

theorem payment_rate_le_readout (hR : 0 < R) :
    longRun (payment dep la c hk) ≤ readoutBill dep la c hk :=
  payment_of_timing dep la c hk (Readout.timing_bounds dep la c hk hR)

private theorem controller_le_payment :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ longRun (payment dep la c hk) := by
  refine (controller_le_jointRate dep la c hk).trans ?_
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (tsub_le_iff_right.mpr (payment_bounds dep la c hk t).1) _)

/-- A networked upper bound for all six prices. The sign of the
difference from silence is an open expectation problem. -/
theorem controller_le_probeBill (pairs : ℕ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ probeBill dep la c hk pairs :=
  (controller_le_payment dep la c hk).trans (payment_rate_le dep la c hk pairs hR)

theorem controller_le_readoutBill (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ readoutBill dep la c hk :=
  (controller_le_payment dep la c hk).trans (payment_rate_le_readout dep la c hk hR)

/-- A lower bound on sustained net playback credit. It is informative
only if the *prior* price is strictly less than the silence floor.
The two prefix rates need not have a common limiting subsequence. -/
theorem readout_savings_le (hR : 0 < R) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) -
      readoutBill dep la c hk ≤ savingsMargin dep la c hk := by
  let u (t : Time) := payment dep la c hk t / ENNReal.ofReal t
  let v (t : Time) := (silencePrefix dep la c t - payment dep la c hk t) / ENNReal.ofReal t
  refine tsub_le_iff_left.mpr ((unified_silence_liminf_ge dep la c hR).trans ?_)
  obtain ⟨t,ht,h⟩ := exists_seq_tendsto_liminf (u := v) (f := atTop)
  have hsum : liminf (u + v) atTop ≤ limsup u atTop + liminf v atTop :=
    (h.liminf_le_liminf_comp (u := u + v)).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
        ((limsup_add_le_of_nat (u ∘ t) (v ∘ t)).trans
          (add_le_add h.limsup_comp_le_limsup ht.limsup_eq.le)))
  refine le_trans ?_ (hsum.trans
    (add_le_add (payment_rate_le_readout dep la c hk hR) (margin_le dep la c hk)))
  refine liminf_le_liminf (Eventually.of_forall fun t => ?_)
  change silencePrefix dep la c t / ENNReal.ofReal t ≤ u t + v t
  unfold u v
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right le_add_tsub _

/-- Subtract the clipped Bellman floor at any threshold. The floor
is positive for a nonempty room with positive miss price by rootLimit_pos.
No estimate of the clock or service moments is used in this comparison. -/
theorem excess_le_probeBill (pairs : ℕ) (L : ℝ≥0) (hR : 0 < R)
    {M : Type} {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
      probeBill dep la c hk pairs - rootLimit dep la c kn.speedBound L :=
  tsub_le_tsub (controller_le_probeBill dep la c hk pairs hR)
    (rootLimit_le_leastExpectedCost dep la c kn.speedBound L hτ)

/-- Direct comparison, independent of the remaining Bellman decisions.
Both the readout moments and service still require numerical bounds. -/
theorem excess_le_readoutBill (L : ℝ≥0) (hR : 0 < R)
    {M : Type} {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
      readoutBill dep la c hk - rootLimit dep la c kn.speedBound L :=
  tsub_le_tsub (controller_le_readoutBill dep la c hk hR)
    (rootLimit_le_leastExpectedCost dep la c kn.speedBound L hτ)

end Comparison
end Unisono.Solutions.Tight.Bellman.Reserved
