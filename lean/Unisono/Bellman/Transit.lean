-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.PathBalance
public import Unisono.Bellman.CrossingBalance
public import Unisono.Bellman.ProbePlayback
public import Unisono.Bellman.SenderClock
public import Unisono.Bellman.ProbePrice
public import Unisono.Bellman.TransitDirection
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Delivery and playback credit at finite deadlines

The original's fixed-ordinal debit is covered by queues, stalls, loss
and transit time. Every expectation is for the joint prior. The only
cutoffs are free analysis parameters. The controller does not see them.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Transit
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorld.PathSample Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}
local notation "U" => UnifiedSpace H R

open Finset Filter
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Supply Supply.Deadline CleanWindows
open Exposure.Queue (clearWire allowance deadlineQueues)
open Unisono.Spec.Processes (backlog)

private theorem Gates.Valid.longest_pos [WorldPrior ℝ] {g : Gates ℝ} {τ : ℝ} (h : g.Valid τ) :
    0 < g.longest := h.1.1.trans_le g.le_longest.1

variable [pop : WorldPrior ℝ] [DecidableEq H] [TimingSupport pop]
  (dep : Deployment H R)
section PlaybackClock

variable (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

variable (kn) in
/-- Fixed charge in the service comparison. An empty list keeps the
admission estimate, including when no deadline passes the reserve test. -/
def clockFixed (pairs : ℕ) (a : ℝ) : List (ProbeGrid.PlaybackPlan dep la c kn) → ℝ≥0∞
  | [] => splitTimingRate dep la c kn pairs a
  | q :: qs => splitPlaybackRate dep la c kn pairs a
      (ProbeGrid.playbackPriceAt dep la c q pairs qs)

include hk in
theorem playback_clock_split [Fintype H] (pairs : ℕ) (hR : 0 < R) {a : ℝ} (ha : 0 < a)
    (plans : List (ProbeGrid.PlaybackPlan dep la c kn)) :
    Balance.TimingSplit dep la c kn (ProbeBand.clockPrefix dep la c kn a)
      (clockFixed dep la c kn pairs a plans) := by
  cases plans with
  | nil => exact splitTiming_bounds dep la c hk pairs hR ha
  | cons q qs =>
    exact splitPlayback_bounds dep la c hk pairs hR ha
      (ProbeGrid.playback_width_bound dep la c hk q pairs qs)

end PlaybackClock

local notation "W" => unifiedWorld dep
local notation "slow" => (dep.rate / Real.exp maxClockLogRate)

section Packet
variable (r : Fin R) (b : ℕ)
local notation "i" => dep.sender
local notation "j" => dep.host r

/-- Actual wire loss at the deterministic ordinal used by Direct.failure,
outside the queue allowance. -/
private def wire (p : U) :=
  clearWire dep r b p * (if (lossAtSend dep p i j ((W p).source.handed b) b).isSome then 1 else 0)

private theorem wire_meas : Measurable (wire dep r b) :=
  (Exposure.Queue.measurable_clearWire dep r b).mul
    (Measurable.ite (measurable_lost_at_handover dep r b b) measurable_const measurable_const)

private theorem refreshed_wire (p : U) (u v : ℝ) :
    wire dep r b (redrawPacket p i j b u v) = clearWire dep r b p *
      (if ((Exposure.packet dep r b p).sample u v).isSome then 1 else 0) := by
  let z := redrawPacket p i j b u v
  have he := redraw_off p i j b u v le_rfl
  have hs : (W p).source = (W z).source :=
    (unifiedWorld_eq_off_pktGe dep p.1 i j b he).2.1
  have hx : lossInputsAt dep z i j ((W z).source.handed b) = Exposure.packet dep r b p := by
    rw [← hs]
    exact (inputs_unaffected dep i j b p.1 he _).symm
  have hu : z.2 (.pktMacU i j b) = u := by
    simp only [z, redrawPacket, redrawCoordinate, Function.update_of_ne
      (show DynCoord.pktMacU (R := R) i j b ≠ .pktDropU i j b by nofun), Function.update_self]
  have hv : z.2 (.pktDropU i j b) = v := Function.update_self ..
  unfold wire
  rw [Exposure.Queue.clearWire_fixed dep r b p b u v]
  change clearWire dep r b p * (if (lossAtSend dep z i j ((W z).source.handed b) b).isSome then 1 else 0) = _
  rw [lossAtSend, hx, hu, hv]

private theorem wire_mean :
    (∫⁻ p, wire dep r b p ∂unifiedMeasure) ≤ Exposure.background := by
  have hm := wire_meas dep r b
  rw [← lintegral_avg (.pktDropU i j b) hm,
    ← lintegral_avg (.pktMacU i j b) (measurable_avg _ hm)]
  obtain ⟨f,_,hf,hx⟩ := Exposure.block_envelope dep r b
  refine le_trans (lintegral_mono fun p => ?_) hf
  change (∫⁻ u, ∫⁻ v, wire dep r b (redrawPacket p i j b u v) ∂unitUniform ∂unitUniform) ≤ f p
  simp_rw [refreshed_wire]
  unfold clearWire
  split
  · next ha =>
    simp only [one_mul]
    have h := hx p
    rw [Exposure.Queue.disruption_eq_zero dep r p b ha, ENNReal.ofReal_zero, add_zero] at h
    have hv := inputs_valid dep p i j ((W p).source.handed b)
    exact (sample_avg (Exposure.packet dep r b p) hv.1 hv.2).le.trans h
  simp only [zero_mul, lintegral_zero, zero_le]

/-- For a free sender, link, medium and MAC, the wire clock runs
from the callback. The receive-side jitter uses the actual arrival. -/
private theorem free_reach (p : U) (hr : j ≠ i) (hq : allowance dep r b p < 1)
    (hs : Exposure.Queue.stall dep r b p < 1) :
    reaches (extractHyper p.1) (extractDyn p.2) dep i j ((W p).source.handed b) b =
      ((W p).source.handed b) + (baseSplit (extractHyper p.1) (extractDyn p.2) i j *
        baseRtt (extractHyper p.1) i j + extra dep b j p) := by
  let X := extractHyper p.1
  let Y := extractDyn p.2
  let u := start dep b p
  obtain ⟨_,hh,hl,_,hm,hc⟩ := Exposure.Queue.clear_parts dep r p b hq
  have hu : ((W p).source.handed b) = u := by
    change u + backlog (hostPaused X Y i) u = u
    rw [show backlog (hostPaused X Y i) u = 0 from hh, add_zero]
  have lv : leaves X Y i u = u := by
    rw [leaves, show backlog (hostPaused X Y i) u = 0 from hh, add_zero]
  have rel : released X Y i j u = u := by
    rw [released, lv, show backlog (linkPaused X Y i j) u = 0 from hl, add_zero]
  have hol : backlog (macHolPaused X Y i j) u = 0 := by
    rw [Exposure.Queue.stall_at_release dep r p b hr hq] at hs
    rw [hu, rel] at hs
    refine le_antisymm (le_of_not_gt fun h => ?_) (Streaming.backlog_nonneg _ _)
    rw [ite_eq_left h] at hs
    exact lt_irrefl _ hs
  rw [hu]
  change arrivesAtRx X Y dep i j u b + rxNicBase X Y j + rxJitter X Y j (inbound dep j b p) = _
  rw [arrivesAtRx]
  dsimp only
  rw [channelTime_sender, lv, rel, hol, add_zero,
    show backlog (mediumStorm X Y i) u = 0 from hm, show backlog (channelStorm X Y) u = 0 from hc]
  simp only [lt_self_iff_false, ite_false, mul_zero, add_zero, one_mul, extra, extraAt, id_eq]
  unfold X Y u
  ring

end Packet


variable (τs : Fin R → ℝ) (cuts : Fin R → Gates ℝ)

private def residual (r : Fin R) (b : ℕ) (p : U) :=
  if dep.host r = dep.sender then 0 else
    wire dep r b p + useAt dep b (dep.host r) (cuts r).longest (τs r) p

private theorem residual_meas (pairs : ℕ) (r : Fin R) (b : ℕ) :
    Measurable (residual dep τs cuts r b) := by
  unfold residual
  by_cases h : dep.host r = dep.sender
  · simp only [ite_eq_left h, measurable_const]
  simp only [ite_eq_right h]
  exact (wire_meas ..).add (measurable_useAt dep (Ne.symm h) b (cuts r).longest (τs r) pairs)

/-- The proof can use a different list of directional cutoffs
for every remote. Local handovers have no wire. -/
def share (pairs : ℕ) (r : Fin R) :=
  if dep.host r = dep.sender then 0 else
    Exposure.background + ENNReal.ofReal (directedLate Real.pi (τs r) (cuts r) pairs)

omit [TimingSupport pop] in
private theorem share_finite (hR : 0 < R) (pairs : ℕ) :
    (R : ℝ≥0∞)⁻¹ * ∑ r, share dep τs cuts pairs r ≠ ⊤ := by
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
    (ENNReal.sum_ne_top.mpr fun r _ => ?_)
  unfold share Exposure.background
  split
  · exact ENNReal.zero_ne_top
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩

variable (hcut : ∀ r, (cuts r).Valid (τs r))
include hcut

private theorem residual_mean (pairs : ℕ) (r : Fin R) (b : ℕ) :
    (∫⁻ p, residual dep τs cuts r b p ∂unifiedMeasure) ≤ share dep τs cuts pairs r := by
  unfold residual share
  by_cases h : dep.host r = dep.sender
  · simp only [ite_eq_left h, lintegral_zero, le_refl]
  simp only [ite_eq_right h]
  rw [lintegral_add_left (wire_meas ..)]
  exact add_le_add (wire_mean ..)
    (use_mean dep (Ne.symm h) b (hcut r) pairs).1

variable (hc : 1 < dep.captureBuffer)
include hc

private theorem failure_zero (r : Fin R) (b : ℕ) (p : U)
    (hq : deadlineQueues dep r (τs r) b p < 1) (hs : Exposure.Queue.stall dep r b p < 1)
    (he : residual dep τs cuts r b p < 1) :
    Direct.failure dep r (τs r) b b p = 0 := by
  have hh := Exposure.Queue.hostGuard_clear dep r
    (lt_of_le_of_lt (Exposure.Queue.hostGuard_le_deadlineQueues dep r _ _ _) hq)
  have hd : cutoff dep (τs r) p b =
      Exposure.Queue.stamp dep p b + Exposure.Queue.gap dep + τs r := by
    rw [cutoff, supplyDeadline, maxClockLogRateK_eq]
    rfl
  have ht := (hcut r).1.1.trans (hcut r).1.2
  have hu := hh.1.trans (le_add_of_nonneg_right ht.le)
  have hk := kept_of_clear dep τs hc hq
  unfold Direct.failure
  apply ite_eq_left
  rw [Direct.direct_iff, hd]
  refine ⟨hk, hu, ?_⟩
  unfold Direct.arrival
  by_cases hr : dep.host r = dep.sender
  · simp only [ite_eq_left hr, Option.isSome_some, Option.getD_some, true_and, hu]
  have ha : allowance dep r b p < 1 := by
    rw [deadlineQueues, ite_eq_right hr] at hq
    exact lt_of_le_of_lt le_self_add hq
  rw [residual, ite_eq_right hr] at he
  have hl : lossAtSend dep p dep.sender (dep.host r) ((W p).source.handed b) b = none := by
    have hw := lt_of_le_of_lt le_self_add he
    rw [wire, clearWire, ite_eq_left ha, one_mul] at hw
    split at hw
    · exact (lt_irrefl _ hw).elim
    next hn => exact not_not.mp (mt Option.isSome_iff_ne_none.mpr hn)
  have hdv := (lossAtSend_none ..).mp hl
  dsimp only
  rw [ite_eq_right hr]
  change (delivery _ _ dep _ _ _ _).isSome ∧ (delivery _ _ dep _ _ _ _).getD _ ≤ _
  rw [delivery, ite_eq_right hdv]
  refine ⟨rfl, hh.2 _ ?_⟩
  rw [free_reach dep r b p hr ha hs]
  refine add_le_add hh.1 (le_of_not_gt fun ht' => ?_)
  have hlate := overrun_le dep b (dep.host r) (cuts r).longest (τs r) p
  rw [overrun, ite_eq_left ht'] at hlate
  exact he.not_ge (hlate.trans le_add_self)

/-- Outside the queue, stall and loss charges, the kernel arrival
gives exactly the wire fraction bounded at the directional cutoffs. -/
private theorem wireCharge_bound (r : Fin R) (b : ℕ) (p : U) :
    Direct.wireCharge dep r (τs r) b (cuts r).longest b p ≤ deadlineQueues dep r (τs r) b p +
      (Exposure.Queue.stall dep r b p + residual dep τs cuts r b p) := by
  by_cases h : deadlineQueues dep r (τs r) b p +
      (Exposure.Queue.stall dep r b p + residual dep τs cuts r b p) < 1
  · have hq := lt_of_le_of_lt le_self_add h
    have hs := lt_of_le_of_lt (le_self_add.trans le_add_self) h
    have hz := failure_zero dep τs cuts hcut hc r b p hq hs
      (lt_of_le_of_lt (le_add_self.trans le_add_self) h)
    rw [Direct.wireCharge]
    dsimp only
    rw [hz, max_eq_right zero_le]
    split
    · exact zero_le
    next hr =>
      have ha : allowance dep r b p < 1 := by
        rw [deadlineQueues,ite_eq_right hr] at hq
        exact lt_of_le_of_lt le_self_add hq
      have hu : (W p).network.reach dep.sender (dep.host r) ((W p).source.handed b) b -
          (W p).source.handed b - forwardDelay dep p (dep.host r) = extra dep b (dep.host r) p := by
        change reaches _ _ dep _ _ _ _ - _ - _ = _
        rw [free_reach dep r b p hr ha hs,add_sub_cancel_left,forwardDelay,add_sub_cancel_left]
      rw [hu, residual,ite_eq_right hr]
      exact (le_add_self.trans le_add_self).trans le_add_self
  exact (Direct.wireCharge_le_one ..).trans (le_of_not_gt h)

/-- Missing frame capacity per second. Only the remote part of the
speaker average pays for drops, MAC stalls and wire delays. -/
def debit (pairs : ℕ) :=
  (R : ℝ≥0∞)⁻¹ * (∑ r, ENNReal.ofReal
    (supplyQueueRate dep.rate (dep.devBlockSize none) (decide (dep.host r = dep.sender)))) +
    (stallAllowance dep + ((R : ℝ≥0∞)⁻¹ * ∑ r, share dep τs cuts pairs r) * ENNReal.ofReal slow)

variable (hR : 0 < R)
include hR

omit hcut hc [TimingSupport pop] in
theorem debit_ne_top (pairs : ℕ) : debit dep τs cuts pairs ≠ ⊤ := by
  have hr : (R : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hr (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top),
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top hr (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top),
          ENNReal.mul_ne_top (share_finite dep τs cuts hR pairs) ENNReal.ofReal_ne_top⟩⟩

/-- The same full-prior debit covers both failed original deadlines
and the spent fraction of each on-time remote block. -/
theorem wireDebit_le (pairs : ℕ) :
    Direct.wireDebit dep τs cuts ≤ debit dep τs cuts pairs := by
  let q := fun r => deadlineQueues dep r (τs r)
  have hq : ∀ r b, Measurable (q r b) :=
    fun r => Exposure.Queue.measurable_deadlineQueues dep r ((hcut r).1.1.trans (hcut r).1.2).le
  have h := price_mono dep (wireCharge_bound dep τs cuts hcut hc)
  rw [price_add dep hq, price_add dep (fun r b => Exposure.Queue.measurable_stall dep r b)] at h
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (h t) _)) ?_
  refine (longRun_add_le _ _).trans (add_le_add (price_le dep hR hq _ ?_)
    ((longRun_add_le _ _).trans (add_le_add (stall_price_le dep hR) ?_)))
  · intro r
    rw [← deadlineQueueRate_eq]
    exact Exposure.Queue.deadlineQueues_rate dep r ((hcut r).1.1.trans (hcut r).1.2).le
  exact price_per_block dep (pay := fun _ => residual dep τs cuts)
    (fun _ => residual_meas dep τs cuts pairs) _ (share_finite dep τs cuts hR pairs)
    (fun _ => residual_mean dep τs cuts hcut pairs)

/-- The physical delivery bound still counts only actual failures. -/
theorem fixedDebit_le (pairs : ℕ) :
    Direct.fixedDebit dep τs ≤ debit dep τs cuts pairs :=
  (Direct.fixedDebit_le_wire dep τs cuts).trans (wireDebit_le dep τs cuts hcut hc hR pairs)

variable [Fintype H] (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (hb : tightFreshAudioBudgetOk dep la c kn)
include hb

/-- Transport service by a finite deadline. The first line is an
application delivery guarantee, before the playout checks. The second
line bounds the loss between credited receiver windows and commands. -/
theorem service (pairs : ℕ) :
    ENNReal.ofReal slow - debit dep τs cuts pairs ≤ frameRate (authorized dep la c τs kn) ∧
    frameRate (WindowService.offers dep la c hk τs) ≤
      frameRate (commands dep la c hk) + debit dep τs cuts pairs := by
  have hd := fixedDebit_le dep τs cuts hcut hc hR pairs
  have hs := Direct.service dep la c hk τs hb hR
  exact ⟨(tsub_le_tsub le_rfl hd).trans hs.1, hs.2.trans (add_le_add le_rfl hd)⟩

/-- Issued playback credit after paying all transmission deadlines.
A lower bound for the receiver's window rate is still needed. -/
def credit (pairs : ℕ) :=
  (c.missed : ℝ≥0∞) * (frameRate (WindowService.offers dep la c hk τs) - debit dep τs cuts pairs)

omit hb in
theorem credit_le (pairs : ℕ) :
    credit dep τs cuts la c hk pairs ≤ Direct.earned dep la c hk τs :=
  mul_le_mul_right (tsub_le_tsub le_rfl (fixedDebit_le dep τs cuts hcut hc hR pairs)) _

local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "P" => unifiedTightSolution dep la c kn

/-- Replace the network debit in the Bellman comparison, keeping the
same horizon limit and all five prices. -/
theorem settledBetween_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop +
        credit dep τs cuts la c hk pairs ≤
      settledTiming dep la c hk pairs +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          ((Z).avgExpectedCost unifiedMeasure (W) la c + Pace.jumpRate dep la c kn)) :=
  (add_le_add le_rfl (credit_le dep τs cuts hcut hc hR la c hk pairs)).trans
    (Direct.settledBetween_le dep la c hk τs hb hR pairs clip n)

variable {a : Fin R → ℝ}
  (hp : ∀ r, a r ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r))
include hp

/-- Full-prior rate of withheld commands, before device erasures. The
only unknown count is the joint excess and outside rate. -/
def muteAllowance (pairs : ℕ) :=
  debit dep τs cuts pairs + WindowService.residualRate dep la c hk τs

omit hp in
theorem prediction_le (pairs : ℕ) :
    Restart.predictionRate dep la c hk ≤ muteAllowance dep τs cuts la c hk pairs :=
  (Direct.prediction dep la c hk τs hb).2.trans
    (add_le_add (fixedDebit_le dep τs cuts hcut hc hR pairs) le_rfl)

local notation "withheld" => muteAllowance dep τs cuts la c hk
local notation "jump" => Pace.jumpRate dep la c kn
local notation "rough" => c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn)
local notation "late" => ENNReal.ofReal (Callback.creditLimit dep c a)

omit hp in
/-- Replace the actual missed-sample component of settled betweenLoss.
The comparator already pays for compulsory device closures. -/
theorem serviceExcess_le (pairs : ℕ) :
    serviceExcessRate dep la c (kn := kn) ≤ c.missed * withheld pairs + jump :=
  (serviceExcessRate_le_issued dep la c hk).trans
    ((issuedRate_split dep la c hk).trans
      (add_le_add (mul_le_mul_right (prediction_le dep τs cuts hcut hc hR la c hk hb pairs) _)
        (Pace.skipRate_le dep la c hk)))

omit hp in
/-- Apply the replacement to any admissible competitor. The sender
and continuation decisions are still in remainingDecisions. -/
theorem excess_le_windows (pairs : ℕ) {Msg : Type} {σ : CodedSolution H R Msg}
    (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (settledTiming dep la c hk pairs + (rough + (c.missed * withheld pairs + jump)))) atTop :=
  excess_of_settled_rates dep la c hk hσ (settledTiming_bounds dep la c hk pairs hR)
    (serviceExcess_le dep τs cuts hcut hc hR la c hk hb pairs)

/-- Actual weighted misses include additional skips and the device
erasures. Neither contribution is charged per gap. -/
theorem missed_le (pairs : ℕ) :
    Pace.missedRate dep la c kn ≤ c.missed * withheld pairs + jump + late :=
  (missedRate_le_predictions dep la c hk hR hp).trans
    (add_le_add (add_le_add
      (mul_le_mul_right (prediction_le dep τs cuts hcut hc hR la c hk hb pairs) _)
      (predictedSkips_le_jump dep la c hk a)) le_rfl)

omit hcut hc hb in
private theorem controller_le_withheld (pairs : ℕ) {q : ℝ≥0∞}
    (hq : c.missed * Restart.predictionRate dep la c hk ≤ q) :
    (P).avgExpectedCost unifiedMeasure (W) la c ≤
      networkAllowance dep la c hk pairs a + q := by
  have hm : Pace.missedRate dep la c kn ≤ q + jump + late :=
    (missedRate_le_predictions dep la c hk hR hp).trans
      (add_le_add (add_le_add hq (predictedSkips_le_jump dep la c hk a)) le_rfl)
  refine (Pace.controller_le dep la c hk (settledTiming_bounds dep la c hk pairs hR)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl hm)).trans_eq ?_
  unfold networkAllowance
  ac_rfl

/-- Price missed samples directly. There is no gap between slow and
fast clock envelopes from subtracting separate output rates. -/
theorem controller_le_windows (pairs : ℕ) :
    (P).avgExpectedCost unifiedMeasure (W) la c ≤
      networkAllowance dep la c hk pairs a + c.missed * withheld pairs :=
  controller_le_withheld dep hR la c hk hp pairs (mul_le_mul_right
    (prediction_le dep τs cuts hcut hc hR la c hk hb pairs) _)

/-- Using the analytic timing allowance leaves just one full-prior
count to estimate. This comparison may still exceed silence. -/
theorem controller_le_residual (pairs : ℕ) :
    (P).avgExpectedCost unifiedMeasure (W) la c ≤
      jumpAllowance dep la c (kn := kn) pairs a + c.missed * withheld pairs :=
  (controller_le_jump_forecast dep la c hk hR hp pairs).trans
    (add_le_add le_rfl (mul_le_mul_right
      (prediction_le dep τs cuts hcut hc hR la c hk hb pairs) _))

section Rises
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (switchRate)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn

/-- A weighted command bound with the buffer increases taken out of
the remaining count. The exclusion width h is a proof parameter. -/
def riseAllowance (pairs : ℕ) (h : ℝ) :=
  c.missed * debit dep τs cuts pairs +
    (WindowService.afterRate dep la c hk τs h + ENNReal.ofReal (switchRate cfg tp h))

local notation "bill" => riseAllowance dep τs cuts la c hk

omit hcut hc hR hb hp in
/-- Both the controller and the Bellman budget use this same allowance.
Earlier assignments, network prices and the charge for delay increases
are unchanged. Only unused capacity on the actual late blocks can help. -/
theorem riseAllowance_add_pending (pairs : ℕ) (h : ℝ) :
    bill pairs h + WindowService.pendingRate dep la c hk τs h ≤
      c.missed * debit dep τs cuts pairs +
        (WindowService.handedRate dep la c hk τs h + ENNReal.ofReal (switchRate cfg tp h)) := by
  rw [riseAllowance,add_assoc,add_right_comm (WindowService.afterRate dep la c hk τs h)]
  exact add_le_add le_rfl
    (add_le_add (WindowService.afterRate_add_pending dep la c hk τs h) le_rfl)

omit hcut hc hb hp in
theorem reprice_windows (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    c.missed * withheld pairs ≤ bill pairs h := by
  rw [muteAllowance,mul_add]
  exact add_le_add le_rfl (WindowService.residualRate_mem dep la c hk τs hR hh).2

omit hp in
/-- Replace the withheld-command term inside the very same comparison
with arbitrary admissible competitors. Device closures cancel as before. -/
theorem excess_le_rises (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) {Msg : Type} {σ : CodedSolution H R Msg}
    (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (settledTiming dep la c hk pairs + (rough + (bill pairs h + jump)))) atTop :=
  excess_of_settled_rates dep la c hk hσ (settledTiming_bounds dep la c hk pairs hR)
    ((serviceExcess_le dep τs cuts hcut hc hR la c hk hb pairs).trans
      (add_le_add (reprice_windows dep τs cuts hR la c hk pairs hh) le_rfl))

/-- Only the remaining requests outside the paid rise intervals
require a full-prior estimate. The fixed timing allowance can be coarse. -/
theorem controller_le_rises (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (P).avgExpectedCost unifiedMeasure (W) la c ≤
      jumpAllowance dep la c (kn := kn) pairs a + bill pairs h :=
  (controller_le_residual dep τs cuts hcut hc hR la c hk hb hp pairs).trans
    (add_le_add le_rfl (reprice_windows dep τs cuts hR la c hk pairs hh))

private theorem controller_le_rise_clock (pairs : ℕ) {h m : ℝ} (hh : 0 ≤ h)
    (hm : (ProbeGrid.moment dep la c kn).toReal ≤ m) :
    (P).avgExpectedCost unifiedMeasure (W) la c ≤
      clockAllowance dep la c kn pairs a m + bill pairs h := by
  refine (controller_le_windows dep τs cuts hcut hc hR la c hk hb hp pairs).trans ?_
  exact add_le_add ((networkAllowance_le_probe dep la c hk pairs a).trans
    (probeAllowance_le_clock dep la c pairs hm))
    (reprice_windows dep τs cuts hR la c hk pairs hh)

/-- The clock and audio deadlines are independent analysis parameters.
Only the remaining requests and the duration-weighted probe outages
need rates. Neither is supplied as a performance hypothesis. -/
theorem controller_le_rise_probes (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) {δ : Fin R → ℝ}
    (hf : ∀ r, ProbeGrid.Fits tp (δ r)) :
    (P).avgExpectedCost unifiedMeasure (W) la c ≤
      deliveryAllowance dep la c kn pairs a δ + bill pairs h :=
  controller_le_rise_clock dep τs cuts hcut hc hR la c hk hb hp pairs hh
    (ProbeGrid.moment_le_delivery dep la c hk hR hf)

/-- With the same capture cap for every policy, the floor and the
accumulated decision losses share the joint budget, including the
sender decisions left open in the settled comparison. -/
theorem allLosses_le_rise_probes (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) {δ : Fin R → ℝ}
    (hf : ∀ r, ProbeGrid.Fits tp (δ r)) (clip : ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound x pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop ≤
      deliveryAllowance dep la c kn pairs a δ + bill pairs h :=
  (deviceFloor_add_allLosses_le dep la c hk clip hR hx pairs).trans
    (controller_le_rise_probes dep τs cuts hcut hc hR la c hk hb hp pairs hh hf)

variable {ds : Fin R → List ℝ}

/-- Price the sender clock at successive feasible deadlines. The two
open rates count remaining probe failures and receiver requests. -/
theorem controller_le_deadlines (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r)) :
    (P).avgExpectedCost unifiedMeasure (W) la c ≤
      clockAllowance dep la c kn pairs a
        (ProbeGrid.deadlineMoment dep la c kn ds pairs) + bill pairs h :=
  controller_le_rise_clock dep τs cuts hcut hc hR la c hk hb hp pairs hh
    (ProbeGrid.moment_le_deadlines dep la c hk hR hf pairs)

/-- The same deadline prices bound the floor plus accumulated Bellman
losses, including sender actions, over the full network prior. -/
theorem allLosses_le_deadlines (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r)) (clip : ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound x pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop ≤
      clockAllowance dep la c kn pairs a
        (ProbeGrid.deadlineMoment dep la c kn ds pairs) + bill pairs h :=
  (deviceFloor_add_allLosses_le dep la c hk clip hR hx pairs).trans
    (controller_le_deadlines dep τs cuts hcut hc hR la c hk hb hp pairs hh hf)

variable {threshold : Fin R → ℝ → ℝ}

/-- Charge streaks of extreme private draws at the actual adaptive
sends. All other packet failures retain their full joint law. -/
theorem controller_le_attempts (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) :
    (P).avgExpectedCost unifiedMeasure (W) la c ≤
      clockAllowance dep la c kn pairs a
        (ProbeGrid.attemptMoment dep la c kn ds threshold pairs) + bill pairs h :=
  controller_le_rise_clock dep τs cuts hcut hc hR la c hk hb hp pairs hh
    (ProbeGrid.moment_le_attempts dep la c kn hk ds threshold hR hf hz pairs)

/-- The same charge enters the bound on the floor plus accumulated
Bellman losses. Receiver requests and filtered outages remain open. -/
theorem allLosses_le_attempts (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) (clip : ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound x pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop ≤
      clockAllowance dep la c kn pairs a
        (ProbeGrid.attemptMoment dep la c kn ds threshold pairs) + bill pairs h :=
  (deviceFloor_add_allLosses_le dep la c hk clip hR hx pairs).trans
    (controller_le_attempts dep τs cuts hcut hc hR la c hk hb hp pairs hh hf hz)

/-- Count the full charge on late originals and the wire fraction on
timely originals. Take the positive part only after totalling the room. -/
def balanceAllowance (target : Time → UnifiedSpace H R → ℕ) (pairs : ℕ) (h : ℝ) :=
  c.missed * debit dep τs cuts pairs +
    (Balance.rate dep la c hk τs cuts target h + ENNReal.ofReal (switchRate cfg tp h))

local notation "outputs" => balanceAllowance dep τs cuts la c hk (Balance.slots dep)
local notation "supply" => balanceAllowance dep τs cuts la c hk (Balance.source dep)
local notation "gross" => (c.missed : ℝ≥0∞) * ENNReal.ofReal slow

omit hcut hc hp in
/-- Both balances are bounded by the previous allowance. Startup can
affect their ordering on a short prefix, but has zero asymptotic cost. -/
theorem balance_le_rises (pairs : ℕ) (h : ℝ) :
    supply pairs h ≤ outputs pairs h ∧ outputs pairs h ≤ bill pairs h :=
  ⟨add_le_add le_rfl (add_le_add (Balance.source_rate_le dep la c hk τs cuts hR h) le_rfl),
    add_le_add le_rfl (add_le_add (Balance.rate_le dep la c hk τs cuts hR hb h) le_rfl)⟩

omit hp in
theorem prediction_le_balance (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    c.missed * Restart.predictionRate dep la c hk ≤ outputs pairs h :=
  (Balance.prediction_le dep la c hk τs cuts hR hb hh).trans
    (add_le_add (mul_le_mul_right (wireDebit_le dep τs cuts hcut hc hR pairs) _) le_rfl)

omit hp in
/-- The source prefix earns the price of the slow-clock supply,
less the wire price, delay increases and the supply shortfall. -/
theorem source_le_issued_add (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    gross ≤ issuedCreditRate dep la c hk + supply pairs h :=
  (Balance.source_le_issued_add dep la c hk τs cuts hR hb hh).trans
    (add_le_add le_rfl
      (add_le_add (mul_le_mul_right (wireDebit_le dep τs cuts hcut hc hR pairs) _) le_rfl))

omit hp in
/-- Apply the output balance to the service part of the loss between
sender decisions. Device closures are also paid by the comparator. -/
theorem serviceExcess_le_balance (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    serviceExcessRate dep la c (kn := kn) ≤ outputs pairs h + jump :=
  (serviceExcessRate_le_issued dep la c hk).trans
    ((issuedRate_split dep la c hk).trans
      (add_le_add (prediction_le_balance dep τs cuts hcut hc hR la c hk hb pairs hh)
        (Pace.skipRate_le dep la c hk)))

omit hp in
theorem excess_le_balance (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) {Msg : Type} {σ : CodedSolution H R Msg}
    (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (settledTiming dep la c hk pairs + (rough + (outputs pairs h + jump)))) atTop :=
  excess_of_settled_rates dep la c hk hσ (settledTiming_bounds dep la c hk pairs hR)
    (serviceExcess_le_balance dep τs cuts hcut hc hR la c hk hb pairs hh)

omit hp in
/-- Keep the supply debit and the costs of skips and speed changes
beside the same silence comparator in the settled loss. -/
theorem settledBetween_add_source_le (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + gross ≤
      settledTiming dep la c hk pairs + (rough +
        ((Z).avgExpectedCost unifiedMeasure (W) la c + jump)) + supply pairs h := by
  refine (add_le_add le_rfl (source_le_issued_add dep τs cuts hcut hc hR la c hk hb pairs hh)).trans ?_
  rw [← add_assoc]
  exact add_le_add (Service.settledBetween_le dep la c hk pairs clip hR n) le_rfl

variable (kn ds threshold) in
/-- Both estimates pool costs within each frame. The second includes
the synchronization guard in the path allowance before pooling. -/
def scheduledTimingRate (pairs : ℕ) :=
  min (senderTimingRate dep la c kn pairs (ProbeGrid.overlapMoment dep la c kn ds threshold pairs))
    (guardedTimingRate dep la c kn pairs (ProbeGrid.guardMoment dep la c kn ds threshold pairs))

local notation "scheduled" => scheduledTimingRate dep la c kn ds threshold

omit hcut hc hb hp in
include hk in
theorem probeTimingRate_le_schedule (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r)) (hz : ProbeGrid.Thresholds ds threshold) :
    probeTimingRate dep la c kn pairs ≤ scheduled pairs :=
  le_min (probeTimingRate_le_sender dep la c pairs
    (ProbeGrid.moment_le_overlap dep la c kn hk ds threshold hR hf hz pairs))
    (probeTimingRate_le_guarded dep la c pairs
      (ProbeGrid.guardedWidthMoment_le_pool dep la c kn hk ds threshold hR hf hz pairs))

local notation "scheduledCost" x:max => (scheduled x + (rough + jump) + late)

omit hcut hc hb hp in
include hk in
private theorem probeAllowance_le_schedule (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r)) (hz : ProbeGrid.Thresholds ds threshold) :
    probeAllowance dep la c kn pairs a ≤ scheduledCost pairs :=
  add_le_add (add_le_add (probeTimingRate_le_schedule dep hR la c hk pairs hf hz) le_rfl) le_rfl

local notation "certified" => Service.rate dep la c hk

omit hcut hc hb hp in
/-- Credit the input histories that force the implemented regulator to
issue commands. This directly reduces the settled part of `betweenLoss`
before pricing the remaining sender and receiver decisions. -/
theorem settledBetween_add_feedback_le (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop + certified ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        (scheduled pairs + (rough + jump)) := by
  have ht : settledTiming dep la c hk pairs ≤ scheduled pairs :=
    (min_le_left ..).trans (probeTimingRate_le_schedule dep hR la c hk pairs hf hz)
  refine (add_le_add le_rfl (Service.rate_le dep la c hk)).trans
    ((Service.settledBetween_le dep la c hk pairs clip hR n).trans ?_)
  exact (add_le_add ht le_rfl).trans_eq (by ac_rfl)

omit hcut hc hb hp in
/-- Keep the smaller of the original settled rate and the rate after
subtracting the regulator's guaranteed command credit. -/
theorem excess_le_feedback (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) {Msg : Type} {σ : CodedSolution H R Msg}
    (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (scheduled pairs + (rough + jump)) - certified)) atTop := by
  refine (excess_le_decisions dep la c hk hσ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_remaining dep la c l j hk true)).trans ?_
  refine (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (le_min (settledBetween_rate dep la c l hk _ hR pairs) ?_))
  exact ENNReal.le_sub_of_add_le_right (Service.rate_ne_top dep la c hk)
    (settledBetween_add_feedback_le dep hR la c hk pairs hf hz l _)

omit hcut hc hb in
/-- Compare the controller with silence under the joint law. Service
forced by offers and the two estimates of clock excess remain open.
Restore the device erasure allowance once outside the settled loss. -/
theorem controller_add_feedback_le (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) :
    (P).avgExpectedCost unifiedMeasure (W) la c + certified ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + scheduledCost pairs := by
  refine (add_le_add le_rfl (Service.rate_le dep la c hk)).trans
    ((Service.controller_add_issued_with dep la c hk hp hR
      (probeTiming_bounds dep la c hk pairs hR)).trans ?_)
  exact add_le_add le_rfl (probeAllowance_le_schedule dep hR la c hk (a := a) pairs hf hz)

local notation "coneCredit" => Service.coneRate dep la c hk

omit hcut hc hb hp in
/-- Replace the command history by the comparisons in `Service.Cone.clear`.
They give a lower credit at the same physical cutoff, before callback loss. -/
theorem settledBetween_add_cone_le (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop + coneCredit ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        (scheduled pairs + (rough + jump)) :=
  (add_le_add le_rfl (Service.coneRate_le dep la c hk)).trans
    (settledBetween_add_feedback_le dep hR la c hk pairs hf hz clip n)

omit hcut hc hb hp in
/-- Use the offer credit only where it helps the bound on the settled
part of `betweenLoss`. All subsequent decisions still have to be priced. -/
theorem excess_le_cone (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) {Msg : Type} {σ : CodedSolution H R Msg}
    (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (scheduled pairs + (rough + jump)) - coneCredit)) atTop :=
  (excess_le_feedback dep hR la c hk pairs hf hz hσ).trans (liminf_le_liminf
    (Eventually.of_forall fun _ => add_le_add le_rfl
      (min_le_min le_rfl (tsub_le_tsub_left (Service.coneRate_le dep la c hk) _))))

omit hcut hc hb in
/-- Restore the device allowance once. The unresolved quantities are
now the clear-offer rate and the moment of the probe overlap. -/
theorem controller_add_cone_le (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) :
    (P).avgExpectedCost unifiedMeasure (W) la c + coneCredit ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + scheduledCost pairs :=
  (add_le_add le_rfl (Service.coneRate_le dep la c hk)).trans
    (controller_add_feedback_le dep hR la c hk hp pairs hf hz)

omit hcut hc hb in
/-- A direct comparison with silence for any sequence of reference
intervals. Only the guard tests and the total movement determine this
lower credit. The prior expectation of that credit is still open. -/
theorem controller_add_motion_le (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r)) (hz : ProbeGrid.Thresholds ds threshold)
    {step : ℝ} (hs : 0 < step) (guide : U → Fin R → ℕ → Option (ℝ × ℝ)) :
    (P).avgExpectedCost unifiedMeasure (W) la c + Service.motionRate dep la c hk step guide ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + scheduledCost pairs :=
  (add_le_add le_rfl (Service.motionRate_le dep la c hk step guide hs)).trans
    (controller_add_cone_le dep hR la c hk hp pairs hf hz)

omit hcut hc hb in
/-- Compare directly with silence using the joint expected command
credit. A positive saving still needs a lower estimate of this credit
that exceeds the timing, motion, skip and device allowances. -/
theorem controller_add_recovery_le (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r)) (hz : ProbeGrid.Thresholds ds threshold)
    {step : ℝ} (hs : 0 < step) (guide : U → Fin R → ℕ → Option (ℝ × ℝ)) :
    (P).avgExpectedCost unifiedMeasure (W) la c + Service.combinedRate dep la c hk step guide ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + scheduledCost pairs := by
  refine (add_le_add le_rfl (Service.combinedRate_le dep la c hk step guide hs)).trans
    ((Service.controller_add_issued_with dep la c hk hp hR
      (probeTiming_bounds dep la c hk pairs hR)).trans ?_)
  exact add_le_add le_rfl (probeAllowance_le_schedule dep hR la c hk (a := a) pairs hf hz)

omit hcut hc hb in
theorem allLosses_add_feedback_le (pairs : ℕ)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) (clip : ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound x pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        certified ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + scheduledCost pairs :=
  (add_le_add (deviceFloor_add_allLosses_le dep la c hk clip hR hx pairs) le_rfl).trans
    (controller_add_feedback_le dep hR la c hk hp pairs hf hz)

omit hp in
/-- Cap the price of the settled part of `betweenLoss` using both
histories. The comparison of future decisions is left explicit. -/
theorem excess_le_probe_balance (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) {Msg : Type} {σ : CodedSolution H R Msg}
    (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (scheduled pairs + (rough + (outputs pairs h + jump)))) atTop := by
  have ht : settledTiming dep la c hk pairs ≤ scheduled pairs :=
    (min_le_left ..).trans (probeTimingRate_le_schedule dep hR la c hk pairs hf hz)
  exact (excess_le_balance dep τs cuts hcut hc hR la c hk hb pairs hh hσ).trans
    (liminf_le_liminf (Eventually.of_forall fun _ => add_le_add le_rfl (add_le_add ht le_rfl)))

/-- Full joint law including the adaptive probe schedule. No analytic
estimate of the remaining rates is assumed here. -/
theorem controller_le_balance (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) :
    (P).avgExpectedCost unifiedMeasure (W) la c ≤
      scheduledCost pairs + outputs pairs h := by
  refine (controller_le_withheld dep hR la c hk hp pairs
    (prediction_le_balance dep τs cuts hcut hc hR la c hk hb pairs hh)).trans ?_
  exact add_le_add ((networkAllowance_le_probe dep la c hk pairs a).trans
    (probeAllowance_le_schedule dep hR la c hk (a := a) pairs hf hz)) le_rfl

theorem allLosses_le_balance (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) (clip : ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound x pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop ≤
      scheduledCost pairs + outputs pairs h :=
  (deviceFloor_add_allLosses_le dep la c hk clip hR hx pairs).trans
    (controller_le_balance dep τs cuts hcut hc hR la c hk hb hp pairs hh hf hz)

/-- Comparison to silence with the slow clock used only for source
credit. The service debit uses the supply shortfall on the same law. -/
theorem controller_add_source_le (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold) :
    (P).avgExpectedCost unifiedMeasure (W) la c + gross ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        (scheduledCost pairs + supply pairs h) := by
  refine (add_le_add le_rfl (source_le_issued_add dep τs cuts hcut hc hR la c hk hb pairs hh)).trans ?_
  rw [← add_assoc,← add_assoc]
  refine add_le_add ?_ le_rfl
  refine (Service.controller_add_issued_with dep la c hk hp hR
    (probeTiming_bounds dep la c hk pairs hR)).trans ?_
  exact add_le_add le_rfl (probeAllowance_le_schedule dep hR la c hk (a := a) pairs hf hz)

/-- Sufficient test only. The full-prior supply and joint clock
shortfalls still need quantitative bounds to certify a region. -/
theorem below_silence_of_balance (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ r, ProbeGrid.FitsAll tp (ds r))
    (hz : ProbeGrid.Thresholds ds threshold)
    (hs : scheduledCost pairs + supply pairs h < gross) :
    (P).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  by_contra! hle
  exact (ENNReal.add_lt_add_of_le_of_lt
    (unified_silence_avgExpectedCost_lt_top dep la c).ne hle hs).not_ge
      (controller_add_source_le dep τs cuts hcut hc hR la c hk hb hp pairs hh hf hz)

/-- The only unevaluated quantity in this comparison is the joint
shortfall. The coefficient of clock uncertainty is an analysis
parameter and never enters the receiver. -/
def jointAllowance (target : Time → U → ℕ) (pairs : ℕ) (ratio h : ℝ) :=
  Balance.fixedCost dep la c kn pairs ratio +
    (c.missed * debit dep τs cuts pairs +
      (Balance.jointRate dep la c hk τs cuts target (ProbeBand.clockPrefix dep la c kn ratio) h +
        ENNReal.ofReal (switchRate cfg tp h)))

local notation "jointOutput" => jointAllowance dep τs cuts la c hk (Balance.slots dep)
local notation "jointSupply" => jointAllowance dep τs cuts la c hk (Balance.source dep)

omit hp in
/-- Charge the part actually withdrawn from betweenLoss using
coincident clock and service errors, or the earlier separate bounds
when cheaper. All sender and continuation decisions stay visible. -/
theorem excess_le_joint (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) (jointOutput pairs ratio h)) atTop := by
  have ht : receiverPrefixRate dep la c (kn := kn) ≤ jointOutput pairs ratio h :=
    (Balance.receiver_le dep la c hk τs cuts hR hb ratio pairs hr hh).trans
      (add_le_add le_rfl (add_le_add (mul_le_mul_right (wireDebit_le dep τs cuts hcut hc hR pairs) _)
        le_rfl))
  refine (excess_le_decisions dep la c hk hσ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_remaining dep la c l j hk true)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (le_min (settledBetween_rate dep la c l hk _ hR pairs)
      ((settledBetween_le_receiver dep la c l hk _).trans ht)))

/-- Compare to silence under the complete prior. The only common
callback cost to restore is the one lost on late device requests. -/
theorem controller_add_source_le_joint (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    (P).avgExpectedCost unifiedMeasure (W) la c + gross ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + (jointSupply pairs ratio h + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  refine add_le_add ((Balance.receiver_add_source_le dep la c hk τs cuts hR hb ratio
    pairs hr hh).trans ?_) le_rfl
  exact add_le_add le_rfl (add_le_add le_rfl
    (add_le_add (mul_le_mul_right (wireDebit_le dep τs cuts hcut hc hR pairs) _) le_rfl))

/-- One sufficient inequality on the network prior. A positive
margin with the residual set to zero is insufficient on its own. -/
theorem below_silence_of_joint (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    (hs : jointSupply pairs ratio h + late < gross) :
    (P).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  by_contra! hle
  exact (ENNReal.add_lt_add_of_le_of_lt
    (unified_silence_avgExpectedCost_lt_top dep la c).ne hle hs).not_ge
      (controller_add_source_le_joint dep τs cuts hcut hc hR la c hk hb hp pairs hr hh)

section Buffer

variable (hfit : ∀ r, RequestBuffer.fits (AlgConfig.ofDeployment dep)
  (tightParamsOfDeployment dep la c kn) r (τs r))
include hfit

local notation "frac" => ENNReal.ofReal (RequestBuffer.fraction dep.rate (dep.devBlockSize none))
local notation "bufferCost" => jointAllowance dep τs cuts la c hk (RequestBuffer.target dep la c hk τs)

/-- Full-prior rate of open slots with a complete interpolation interval
in the actual cache. This requires neither command nor timing success.
The quota is paid per source block and is uniform in the weights. -/
theorem available_buffer_rate (pairs : ℕ) :
    frac * ENNReal.ofReal slow -
      (debit dep τs cuts pairs + ENNReal.ofReal (Callback.erasureLimit dep a)) ≤
    frameRate (RequestBuffer.available dep la c hk τs) := by
  rw [tsub_le_iff_right,add_comm (debit dep τs cuts pairs)]
  refine (RequestBuffer.available_rate dep la c hk τs (fun r =>
    ((hcut r).1.1.trans (hcut r).1.2).le) hfit hR hb hp).trans ?_
  exact add_le_add le_rfl (add_le_add le_rfl (fixedDebit_le dep τs cuts hcut hc hR pairs))

/-- A lower bound on the rate of simultaneously fresh and cached
windows. The remaining admission debit is a function of sent headers
and delivery alone, with no assumption on the receiver's success. -/
theorem fresh_buffer_rate (pairs : ℕ) :
    frac * ENNReal.ofReal slow -
      (RequestBuffer.unconfirmedRate dep la c hk τs +
        (debit dep τs cuts pairs + ENNReal.ofReal (Callback.erasureLimit dep a))) ≤
    frameRate (RequestBuffer.freshAvailable dep la c hk τs) := by
  rw [tsub_le_iff_right,← add_assoc,add_comm (debit dep τs cuts pairs)]
  refine (RequestBuffer.selected_rate dep la c hk τs (fun r =>
    ((hcut r).1.1.trans (hcut r).1.2).le) hfit hR hb hp).trans ?_
  exact add_le_add (RequestBuffer.selected_rate_le_fresh dep la c hk τs)
    (add_le_add le_rfl (fixedDebit_le dep τs cuts hcut hc hR pairs))

omit hp in
private theorem receiver_add_buffer_le (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    receiverPrefixRate dep la c (kn := kn) + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + bufferCost pairs ratio h := by
  refine (RequestBuffer.receiver_add_buffer_le dep la c hk τs (fun r =>
    ((hcut r).1.1.trans (hcut r).1.2).le) hfit hR hb cuts pairs hr hh).trans ?_
  exact add_le_add le_rfl (add_le_add le_rfl
    (add_le_add (mul_le_mul_right (wireDebit_le dep τs cuts hcut hc hR pairs) _) le_rfl))

omit hp in
/-- The settled component of betweenLoss now has a bound using only
unused buffer opportunities and clock loss as the unknown joint rate. -/
theorem settledBetween_add_buffer_le (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + bufferCost pairs ratio h :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiver_add_buffer_le dep τs cuts hcut hc hR la c hk hb hfit pairs hr hh)

/-- Device closures are added once. The cache calculation already
excludes closed slots from the count of unused opportunities. -/
theorem controller_add_buffer_le (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    (P).avgExpectedCost unifiedMeasure (W) la c + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (bufferCost pairs ratio h + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiver_add_buffer_le dep τs cuts hcut hc hR la c hk hb hfit pairs hr hh) le_rfl

variable (start : ℕ) (δ : Fin R → ℝ)

local notation "probeCost" => jointAllowance dep τs cuts la c hk
  (RequestBuffer.freshTarget dep la c hk τs cuts)
local notation "probeBill" => (c.missed : ℝ≥0∞) * RequestBuffer.exposedDebit dep la c τs δ cuts kn

/-- Each unconfirmed opportunity is charged to a distinct capture
frame. The remaining probe outage rate involves only the paths of the
two packets and the schedule of attempts. -/
theorem probe_buffer_rate
    (hcells : ∀ j, RequestBuffer.ProbeContract dep la c kn j (τs j) start (δ j))
    (hδ : ∀ j, ProbeGrid.Fits tp (δ j)) (pairs : ℕ) :
    frac * ENNReal.ofReal slow -
      (RequestBuffer.probeDebit dep la c τs δ kn +
        (debit dep τs cuts pairs + ENNReal.ofReal (Callback.erasureLimit dep a))) ≤
    frameRate (RequestBuffer.freshAvailable dep la c hk τs) :=
  (tsub_le_tsub_left (add_le_add (RequestBuffer.unconfirmedRate_le dep la c hk τs start δ
    hcells hR hδ) le_rfl) _).trans
      (fresh_buffer_rate dep τs cuts hcut hc hR la c hk hb hp hfit pairs)

omit hcut hc hp hfit in
private theorem bufferCost_le_probes
    (hcells : ∀ j, RequestBuffer.ProbeContract dep la c kn j (τs j) start (δ j))
    (hδ : ∀ j, ProbeGrid.Fits tp (δ j)) (pairs : ℕ) (ratio h : ℝ) :
    bufferCost pairs ratio h ≤ probeCost pairs ratio h + probeBill := by
  have hj := (RequestBuffer.joint_le_fresh dep la c hk τs hb cuts
    (ProbeBand.clockPrefix dep la c kn ratio) h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (RequestBuffer.exposedRate_le dep la c hk τs start δ hcells cuts hR hδ) zero_le))
  unfold jointAllowance
  rw [add_assoc,add_assoc,add_right_comm _ (ENNReal.ofReal (switchRate cfg tp h))]
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add hj le_rfl))

omit hp in
/-- The settled part of betweenLoss charges stale requests to the
probe bill only on routes below or at the wire cutoff. -/
theorem settledBetween_add_probes_le
    (hcells : ∀ j, RequestBuffer.ProbeContract dep la c kn j (τs j) start (δ j))
    (hδ : ∀ j, ProbeGrid.Fits tp (δ j)) (pairs : ℕ) {ratio h : ℝ}
    (hr : 0 < ratio) (hh : 0 ≤ h)
    (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (probeCost pairs ratio h + probeBill) :=
  (settledBetween_add_buffer_le dep τs cuts hcut hc hR la c hk hb hfit pairs hr hh clip n).trans
    (add_le_add le_rfl
      (bufferCost_le_probes dep τs cuts hR la c hk hb start δ hcells hδ pairs ratio h))

/-- Apply the same charge to the implemented controller. Closed
callbacks are excluded from both classes of unused opportunities. -/
theorem controller_add_probes_le
    (hcells : ∀ j, RequestBuffer.ProbeContract dep la c kn j (τs j) start (δ j))
    (hδ : ∀ j, ProbeGrid.Fits tp (δ j)) (pairs : ℕ) {ratio h : ℝ}
    (hr : 0 < ratio) (hh : 0 ≤ h) :
    (P).avgExpectedCost unifiedMeasure (W) la c + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (probeCost pairs ratio h + probeBill + late) :=
  (controller_add_buffer_le dep τs cuts hcut hc hR la c hk hb hp hfit pairs hr hh).trans
    (add_le_add le_rfl (add_le_add
      (bufferCost_le_probes dep τs cuts hR la c hk hb start δ hcells hδ pairs ratio h) le_rfl))

variable (z : Fin R → ProbeGrid.MarkBudget ℝ)

local notation "attemptBill" pairs:max => (c.missed : ℝ≥0∞) *
  (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) *
    ProbeGrid.attemptShare dep la c kn δ (fun j => Gates.longest (cuts j)) z pairs)

omit hcut hc hb hp hfit in
include hk in
private theorem probeBill_le (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ (z j).limit) (pairs : ℕ) :
    probeBill ≤ attemptBill pairs := by
  refine mul_le_mul_right (mul_le_mul_right (le_trans ?_ (ProbeGrid.admissionOutage_le dep la c kn hk δ
    (fun j => (cuts j).longest) z hR hd hz pairs)) _) _
  refine ProbeGrid.frameRate_mono dep fun j ω n => ?_
  split
  · exact zero_le
  exact ProbeGrid.handoverOutage_le dep la c kn j (δ j) (τs j) ω n

omit hp in
/-- In the settled part of betweenLoss only short routes with a failed
attempt under bounded private draws still require a packet estimate. -/
theorem settledBetween_add_attempts_le
    (hcells : ∀ j, RequestBuffer.ProbeContract dep la c kn j (τs j) start (δ j))
    (hδ : ∀ j, ProbeGrid.Fits tp (δ j)) (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ (z j).limit)
    (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (probeCost pairs ratio h + attemptBill pairs) :=
  (settledBetween_add_probes_le dep τs cuts hcut hc hR la c hk hb hfit start δ hcells hδ
    pairs hr hh clip n).trans (add_le_add le_rfl (add_le_add le_rfl
      (probeBill_le dep τs cuts hR la c hk δ z hd hz pairs)))

/-- Charge the same propagation band, private draws and remaining
failed attempts to the full long-run cost of the implemented controller. -/
theorem controller_add_attempts_le
    (hcells : ∀ j, RequestBuffer.ProbeContract dep la c kn j (τs j) start (δ j))
    (hδ : ∀ j, ProbeGrid.Fits tp (δ j)) (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ (z j).limit)
    (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    (P).avgExpectedCost unifiedMeasure (W) la c + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (probeCost pairs ratio h + attemptBill pairs + late) :=
  (controller_add_probes_le dep τs cuts hcut hc hR la c hk hb hp hfit start δ hcells hδ
    pairs hr hh).trans (add_le_add le_rfl (add_le_add (add_le_add le_rfl
      (probeBill_le dep τs cuts hR la c hk δ z hd hz pairs)) le_rfl))

variable (limit β screen α : Fin R → ℝ) (maxQuiet width : Fin R → ℕ)
local notation "physicalBill" pairs:max => (c.missed : ℝ≥0∞) *
  (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) *
    ProbeGrid.physicalShare dep la c kn δ (fun j => Gates.longest (cuts j)) limit β screen α maxQuiet width pairs)

variable (steps : Fin R → ℕ)
local notation "sustainedBill" pairs:max => (c.missed : ℝ≥0∞) *
  (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) *
    ProbeGrid.sustainedEstimate dep la c kn δ (fun j => Gates.longest (cuts j))
      limit β screen α maxQuiet width steps pairs)

omit [Fintype H] hcut hc hb hp hfit in
include hk in
private theorem physicalBill_le_sustained (pairs : ℕ) :
    physicalBill pairs ≤ sustainedBill pairs :=
  mul_le_mul_right (mul_le_mul_right (ProbeGrid.physicalShare_le_sustained dep la c kn hk δ
    (fun j => (cuts j).longest) limit β screen α maxQuiet width steps hR pairs) _) _

omit hcut hc hb hp hfit in
include hk in
private theorem attempts_le_physical (hd : ∀ j, 0 < δ j) (hβ : ∀ j, 0 ≤ β j)
    (hy : ∀ j, 0 ≤ screen j) (hα : ∀ j, 0 ≤ α j) (pairs : ℕ) :
    (c.missed : ℝ≥0∞) * (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) *
      ProbeGrid.attemptShare dep la c kn δ (fun j => Gates.longest (cuts j))
        (fun j => .repeated (limit j) (maxQuiet j) (width j)) pairs) ≤ physicalBill pairs :=
  mul_le_mul_right (mul_le_mul_right (ProbeGrid.attemptShare_le_physical dep la c kn hk δ
    (fun j => (cuts j).longest) limit β screen α maxQuiet width hR hd hβ hy hα pairs) _) _

omit hp in
/-- Weight the stricter private test by the probability of exposure
to ordinary drops in the settled part of betweenLoss. For a timely
original, the remaining failures must exceed the count threshold and
span the specified number of attempt lengths within one probe interval. -/
theorem settledBetween_add_drops_le
    (hcells : ∀ j, RequestBuffer.ProbeContract dep la c kn j (τs j) start (δ j))
    (hδ : ∀ j, ProbeGrid.Fits tp (δ j)) (hd : ∀ j, 0 < δ j)
    (hz : ∀ j, 0 ≤ limit j) (hβ : ∀ j, 0 ≤ β j)
    (hy : ∀ j, 0 ≤ screen j) (hα : ∀ j, 0 ≤ α j)
    (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (probeCost pairs ratio h + physicalBill pairs) :=
  (settledBetween_add_attempts_le dep τs cuts hcut hc hR la c hk hb hfit start δ
    (fun j => .repeated (limit j) (maxQuiet j) (width j)) hcells hδ hd hz pairs hr hh clip n).trans
    (add_le_add le_rfl (add_le_add le_rfl
      (attempts_le_physical dep cuts hR la c hk δ limit β screen α maxQuiet width hd hβ hy hα pairs)))

/-- The same allowance applies to the actual controller, with the
additional cost of late playback already present in the comparison. -/
theorem controller_add_drops_le
    (hcells : ∀ j, RequestBuffer.ProbeContract dep la c kn j (τs j) start (δ j))
    (hδ : ∀ j, ProbeGrid.Fits tp (δ j)) (hd : ∀ j, 0 < δ j)
    (hz : ∀ j, 0 ≤ limit j) (hβ : ∀ j, 0 ≤ β j)
    (hy : ∀ j, 0 ≤ screen j) (hα : ∀ j, 0 ≤ α j)
    (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    (P).avgExpectedCost unifiedMeasure (W) la c + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (probeCost pairs ratio h + physicalBill pairs + late) :=
  (controller_add_attempts_le dep τs cuts hcut hc hR la c hk hb hp hfit start δ
    (fun j => .repeated (limit j) (maxQuiet j) (width j)) hcells hδ hd hz pairs hr hh).trans
    (add_le_add le_rfl (add_le_add (add_le_add le_rfl
      (attempts_le_physical dep cuts hR la c hk δ limit β screen α maxQuiet width hd hβ hy hα pairs)) le_rfl))

/-- Price paired frames with the shared probe moment. Retain delivery
credit inside the service deficit and leave buffer increases in the
actual service count. No separate price for their frequency is needed. -/
def separateAllowance (pairs : ℕ) :=
  (scheduled pairs + (rough + jump)) +
    (c.missed * debit dep τs cuts pairs + Balance.beforeRate dep la c hk τs cuts
      (RequestBuffer.freshTarget dep la c hk τs cuts))

local notation "separateCost" => separateAllowance dep τs cuts la c hk
  (ds := ds) (threshold := threshold)
local notation "bufferMin" pairs:max ratio:max h:max =>
  min (probeCost pairs ratio h) (separateCost pairs)

omit hcut hc hb hp hfit in
/-- Retaining the service rate cannot cost more than deducting
released slots and then paying the whole switch allowance. -/
theorem separateAllowance_le_switches (pairs : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    separateCost pairs ≤
      (scheduled pairs + (rough + jump)) +
        balanceAllowance dep τs cuts la c hk (RequestBuffer.freshTarget dep la c hk τs cuts) pairs h :=
  add_le_add le_rfl (add_le_add le_rfl (Balance.before_rate dep la c hk τs cuts _ hR hh))

variable (hcells : ∀ j, RequestBuffer.ProbeContract dep la c kn j (τs j) start (δ j))
  (hδ : ∀ j, ProbeGrid.Fits (tightParamsOfDeployment dep la c kn) (δ j))
  (hf : ∀ r, ProbeGrid.FitsAll (tightParamsOfDeployment dep la c kn) (ds r))
  (ht : ProbeGrid.Thresholds ds threshold)
include hcells hδ hf ht

omit hp in
private theorem receiver_add_separate (pairs : ℕ) :
    receiverPrefixRate dep la c (kn := kn) + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (separateCost pairs + probeBill) := by
  have hm := probeTimingRate_le_schedule dep hR la c hk pairs hf ht
  have hj := (RequestBuffer.before_le_fresh dep la c hk τs hb cuts).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (RequestBuffer.exposedRate_le dep la c hk τs start δ hcells cuts hR hδ) zero_le))
  refine (RequestBuffer.receiver_add_buffer_separate dep la c hk τs (fun r =>
    ((hcut r).1.1.trans (hcut r).1.2).le) hfit hR hb cuts pairs).trans (add_le_add le_rfl ?_)
  unfold separateAllowance
  rw [add_assoc _ _ (probeBill),add_assoc _ _ (probeBill)]
  exact add_le_add (add_le_add hm le_rfl)
    (add_le_add (mul_le_mul_right (wireDebit_le dep τs cuts hcut hc hR pairs) _) hj)

omit hp in
private theorem receiver_add_priced (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    {price : ℝ≥0∞} (hb' : probeBill ≤ price) :
    receiverPrefixRate dep la c (kn := kn) + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (bufferMin pairs ratio h + price) := by
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl hb'))
  rw [← min_add_add_right, ← min_add_add_left]
  refine le_min ?_
    (receiver_add_separate dep τs cuts hcut hc hR la c hk hb hfit start δ hcells hδ hf ht pairs)
  exact (receiver_add_buffer_le dep τs cuts hcut hc hR la c hk hb hfit pairs hr hh).trans
    (add_le_add le_rfl (bufferCost_le_probes dep τs cuts hR la c hk hb start δ hcells hδ pairs ratio h))

omit hcut hc hb hp hfit hcells hδ hf ht in
private theorem excess_le_priced (pairs : ℕ) {price earned : ℝ≥0∞}
    (he : earned ≠ ⊤)
    (hpaid : receiverPrefixRate dep la c (kn := kn) + earned ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + price)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c + price - earned)) atTop := by
  refine (excess_le_decisions dep la c hk hσ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_remaining dep la c l j hk true)).trans ?_
  refine (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (le_min (settledBetween_rate dep la c l hk _ hR pairs) ?_))
  exact ENNReal.le_sub_of_add_le_right he
    ((add_le_add (settledBetween_le_receiver dep la c l hk _) le_rfl).trans hpaid)

section Exposure

variable (selected : Fin R → ℕ)
  (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ limit j) (hβ : ∀ j, 0 ≤ β j)
include hd hz hβ

local notation "exposureBill" pairs:max => (c.missed : ℝ≥0∞) *
  (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) *
    ProbeGrid.exposureShare dep la c kn τs δ (fun j => Gates.longest (cuts j))
      limit β selected maxQuiet pairs)

omit hcut hc hb hp hfit hcells hf ht in
include hk in
private theorem probe_le_exposure (pairs : ℕ) : probeBill ≤ exposureBill pairs :=
  mul_le_mul_right (mul_le_mul_right (ProbeGrid.admissionOutage_le_exposure dep la c kn hk τs δ
      (fun j => (cuts j).longest) limit β selected maxQuiet hR hδ hd hz hβ pairs) _) _

omit hp in
private theorem receiver_add_exposure (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    receiverPrefixRate dep la c (kn := kn) + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (bufferMin pairs ratio h + exposureBill pairs) :=
  receiver_add_priced dep τs cuts hcut hc hR la c hk hb hfit start δ hcells hδ hf ht pairs hr hh
    (probe_le_exposure dep τs cuts hR la c hk δ limit β maxQuiet hδ selected hd hz hβ pairs)

omit hp in
private theorem receiver_add_service_price (pairs : ℕ) {price : ℝ≥0∞}
    (hprice : Balance.beforeRate dep la c hk τs cuts
      (RequestBuffer.freshTarget dep la c hk τs cuts) ≤ price) :
    receiverPrefixRate dep la c (kn := kn) + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      ((scheduled pairs + (rough + jump)) +
        (c.missed * debit dep τs cuts pairs + price) + exposureBill pairs) :=
  (receiver_add_separate dep τs cuts hcut hc hR la c hk hb hfit start δ hcells hδ hf ht pairs).trans
    (add_le_add le_rfl (add_le_add (add_le_add le_rfl (add_le_add le_rfl hprice))
      (probe_le_exposure dep τs cuts hR la c hk δ limit β maxQuiet hδ selected hd hz hβ pairs)))

/-- Use the better fresh-slot bound on each draw, retaining timing,
roughness, skipped frames and the wire debit. -/
def recoveryAllowance (pairs : ℕ) (step : ℝ) (guide : U → Fin R → ℕ → Option (ℝ × ℝ)) :=
  (scheduled pairs + (rough + jump)) +
    (c.missed * debit dep τs cuts pairs + RequestBuffer.jointServiceRate dep la c hk τs cuts step guide)

local notation "recoveredPrice" => recoveryAllowance dep τs cuts la c hk
  (ds := ds) (threshold := threshold)

omit hp in
private theorem receiver_add_fresh_recovery (pairs : ℕ) {step : ℝ} (hs : 0 < step)
    (guide : U → Fin R → ℕ → Option (ℝ × ℝ)) :
    receiverPrefixRate dep la c (kn := kn) + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (recoveredPrice pairs step guide + exposureBill pairs) :=
  receiver_add_service_price dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
    hcells hδ hf ht selected hd hz hβ pairs
    (RequestBuffer.jointServiceRate_mem dep la c hk τs hR hb cuts step guide hs).1

/-- Probe exposure pays for stale slots. The late callback charge
applies once to the implemented playback. -/
theorem controller_add_fresh_recovery_le (pairs : ℕ) {step : ℝ} (hs : 0 < step)
    (guide : U → Fin R → ℕ → Option (ℝ × ℝ)) :
    (P).avgExpectedCost unifiedMeasure (W) la c + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (recoveredPrice pairs step guide + exposureBill pairs + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiver_add_fresh_recovery dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β maxQuiet hcells hδ hf ht selected hd hz hβ pairs hs guide) le_rfl

omit hp in
/-- Apply the joint service price to the settled between-decision
component. Future decision errors remain explicit. -/
theorem excess_le_fresh_recovery (pairs : ℕ) {step : ℝ} (hs : 0 < step)
    (guide : U → Fin R → ℕ → Option (ℝ × ℝ))
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (recoveredPrice pairs step guide + exposureBill pairs) - frac * gross)) atTop :=
  excess_le_priced dep hR la c hk pairs
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
    (receiver_add_fresh_recovery dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ pairs hs guide) hσ

/-- Price the fresh service component using receiver offers alone.
The sender and the probe moments still use the full network law. -/
def offerAllowance (pairs : ℕ) :=
  (scheduled pairs + (rough + jump)) +
    (c.missed * debit dep τs cuts pairs + RequestBuffer.offerRate dep la c hk τs cuts
      (Service.forcedAt dep la c hk))

local notation "inputPrice" => offerAllowance dep τs cuts la c hk
  (ds := ds) (threshold := threshold)

omit hp in
private theorem receiver_add_offers (pairs : ℕ) :
    receiverPrefixRate dep la c (kn := kn) + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (inputPrice pairs + exposureBill pairs) :=
  receiver_add_service_price dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
    hcells hδ hf ht selected hd hz hβ pairs (RequestBuffer.beforeRate_mem dep la c hk τs hR cuts).2

omit hp in
/-- Replace the actual service count in settled between-decision loss
by the pessimistic offer cost. The pointwise approximation error is
bounded by RequestBuffer.offerCost_width. -/
theorem settledBetween_add_offers_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (inputPrice pairs + exposureBill pairs) :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiver_add_offers dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ pairs)

/-- Same comparison for playback, with the additional device debit. -/
theorem controller_add_offers_le (pairs : ℕ) :
    (P).avgExpectedCost unifiedMeasure (W) la c + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (inputPrice pairs + exposureBill pairs + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiver_add_offers dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β maxQuiet hcells hδ hf ht selected hd hz hβ pairs) le_rfl

/-- Use the full deterministic prefix in place of the whole-slot
quota. Only its unpaid part enters the price. -/
def sourceAllowance (pairs : ℕ) :=
  (scheduled pairs + (rough + jump)) +
    (c.missed * debit dep τs cuts pairs + RequestBuffer.sourceCost dep la c hk τs cuts)

local notation "fullPrice" => sourceAllowance dep τs cuts la c hk
  (ds := ds) (threshold := threshold)
local notation "earned" => (gross + RequestBuffer.sourceCredit dep la c hk τs cuts)

omit hcut hc hb hp hfit hcells hδ hf ht hd hz hβ in
/-- Even without the spare credit, the increased source rate covers
the extra charge on the right for the same probe and wire choices. -/
theorem sourceAllowance_le_offers (pairs : ℕ) :
    fullPrice pairs + frac * gross ≤ inputPrice pairs + gross := by
  unfold sourceAllowance offerAllowance
  rw [add_assoc _ _ (frac * gross),add_assoc _ _ (frac * gross),
    add_assoc _ _ (gross),add_assoc _ _ (gross)]
  exact add_le_add le_rfl (add_le_add le_rfl
    (RequestBuffer.sourceCost_le_offers dep la c hk τs hR cuts))

omit hp hd hz hβ in
private theorem receiver_add_mask (pairs : ℕ)
    {price : ℝ≥0∞} (hb' : probeBill ≤ price) (x : U → Fin R → ℕ → Bool)
    (hx : ∀ w j k, x w j k → RequestBuffer.actualAt dep la c hk w j k) :
    receiverPrefixRate dep la c (kn := kn) +
      (gross + RequestBuffer.sourceCreditFor dep la c hk τs cuts x) ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      ((scheduled pairs + (rough + jump)) +
        (c.missed * debit dep τs cuts pairs + RequestBuffer.sourceCostFor dep la c hk τs cuts x) +
        price) := by
  have hm := probeTimingRate_le_schedule dep hR la c hk pairs hf ht
  have hj := (mul_le_mul_of_nonneg_left
    (RequestBuffer.exposedRate_le dep la c hk τs start δ hcells cuts hR hδ)
    (zero_le (a := (c.missed : ℝ≥0∞)))).trans hb'
  refine (RequestBuffer.receiver_add_sourceBalanceFor dep la c hk τs (fun r =>
    ((hcut r).1.1.trans (hcut r).1.2).le) hfit hR hb cuts pairs x hx).trans (add_le_add le_rfl ?_)
  rw [add_assoc _ _ price,add_assoc _ _ price]
  exact add_le_add (add_le_add hm le_rfl)
    (add_le_add (mul_le_mul_right (wireDebit_le dep τs cuts hcut hc hR pairs) _) (add_le_add le_rfl hj))

omit hp in
private theorem receiver_add_sourceBalance (pairs : ℕ) :
    receiverPrefixRate dep la c (kn := kn) + earned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (fullPrice pairs + exposureBill pairs) :=
  receiver_add_mask dep τs cuts hcut hc hR la c hk hb hfit start δ hcells hδ hf ht pairs
    (probe_le_exposure dep τs cuts hR la c hk δ limit β maxQuiet hδ selected hd hz hβ pairs)
    _ (Service.forcedAt_command dep la c hk)

omit hp in
/-- Replace the settled part of betweenLoss by the signed source
balance, with the same probe and sender bounds as for offers. -/
theorem settledBetween_add_sourceBalance_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + earned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (fullPrice pairs + exposureBill pairs) :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiver_add_sourceBalance dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ pairs)

omit hp in
/-- Subtract the sustained spare credit in the comparison with every
admissible policy. The unresolved decision losses remain explicit. -/
theorem excess_le_sourceBalance (pairs : ℕ)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (fullPrice pairs + exposureBill pairs) - earned)) atTop :=
  excess_le_priced dep hR la c hk pairs (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      RequestBuffer.sourceCredit_ne_top dep la c hk τs hR cuts⟩)
    (receiver_add_sourceBalance dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ pairs) hσ

/-- Restore late callback costs once to cover actual playback. -/
theorem controller_add_sourceBalance_le (pairs : ℕ) :
    (P).avgExpectedCost unifiedMeasure (W) la c + earned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (fullPrice pairs + exposureBill pairs + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiver_add_sourceBalance dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β maxQuiet hcells hδ hf ht selected hd hz hβ pairs) le_rfl

section Interfaces

variable (b : ∀ j, ProbeGrid.InterfaceBudget (δ j))
local notation "interfaceBill" pairs:max => (c.missed : ℝ≥0∞) *
  (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) *
    ProbeGrid.interfaceShare dep la c kn (fun j => ProbeGrid.ProbeHistory.handover (τs j)) δ
      (fun j => Gates.longest (cuts j)) limit β selected maxQuiet pairs b)

omit [Fintype H] hcut hc hb hp hfit hcells hδ hf ht hd hβ in
private theorem exposureBill_le_interface (pairs : ℕ) : exposureBill pairs ≤ interfaceBill pairs :=
  mul_le_mul_right (mul_le_mul_right (ProbeGrid.exposureShare_le_interface dep la c kn τs δ
    (fun j => (cuts j).longest) limit β selected maxQuiet hR hz pairs b) _) _

omit hp in
/-- In the settled part of betweenLoss, separate the static interface
payment from the remaining time-varying probe delays. -/
theorem settledBetween_add_interface_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + earned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (fullPrice pairs + interfaceBill pairs) :=
  (settledBetween_add_sourceBalance_le dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β maxQuiet hcells hδ hf ht selected hd hz hβ pairs clip n).trans
    (add_le_add le_rfl (add_le_add le_rfl
      (exposureBill_le_interface dep τs cuts hR la c δ limit β maxQuiet selected hz b pairs)))

/-- The same split in the full-prior comparison of the implemented
controller with silence. Unpaid service, varying delays and excess
clock error still require bounds before inferring positive savings. -/
theorem controller_add_interface_le (pairs : ℕ) :
    (P).avgExpectedCost unifiedMeasure (W) la c + earned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (fullPrice pairs + interfaceBill pairs + late) :=
  (controller_add_sourceBalance_le dep τs cuts hcut hc hR la c hk hb hp hfit start δ
    limit β maxQuiet hcells hδ hf ht selected hd hz hβ pairs).trans
    (add_le_add le_rfl (add_le_add (add_le_add le_rfl
      (exposureBill_le_interface dep τs cuts hR la c δ limit β maxQuiet selected hz b pairs)) le_rfl))

end Interfaces

section Beacons

variable (b : ∀ j, ProbeGrid.BeaconBudget (δ j)) (x : Fin R → ℝ) (hx : ∀ j, 0 ≤ x j)
include hx
local notation "beaconDebit" pairs:max => ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) *
    ProbeGrid.evaluatedShare dep la c kn τs δ (fun j => Gates.longest (cuts j))
      limit β x selected maxQuiet pairs b
local notation "beaconBill" pairs:max => (c.missed : ℝ≥0∞) * (beaconDebit pairs)

omit hcut hc hb hp hfit hcells hf ht in
include hk in
private theorem exposed_le_beacons (pairs : ℕ) :
    RequestBuffer.exposedDebit dep la c τs δ cuts kn ≤ beaconDebit pairs :=
  mul_le_mul_right (ProbeGrid.admissionOutage_le_evaluated dep la c kn hk τs δ
    (fun j => (cuts j).longest) limit β x selected maxQuiet hR hδ hd hx hz hβ pairs b) _

local notation "eligible" pairs:max => (frac * ENNReal.ofReal slow -
  (ENNReal.ofReal (Callback.erasureLimit dep a) + (debit dep τs cuts pairs + beaconDebit pairs)))

omit hf ht in
/-- The wire and beacon bound already applies inside the disjoint
quotas, on exactly the fresh slots checked by the feedback proof. -/
theorem beacon_selected_rate (pairs : ℕ) :
    eligible pairs ≤ frameRate (RequestBuffer.selectedFresh dep la c hk τs) := by
  rw [tsub_le_iff_right]
  refine (RequestBuffer.selectedFresh_rate dep la c hk τs (fun r =>
    ((hcut r).1.1.trans (hcut r).1.2).le) hfit hR hb cuts hp).trans ?_
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add
    (wireDebit_le dep τs cuts hcut hc hR pairs)
    ((RequestBuffer.exposedRate_le dep la c hk τs start δ hcells cuts hR hδ).trans
      (exposed_le_beacons dep τs cuts hR la c hk δ limit β maxQuiet hδ selected hd hz hβ b x hx pairs))))

omit hf ht in
theorem beacon_buffer_rate (pairs : ℕ) :
    eligible pairs ≤ frameRate (RequestBuffer.freshAvailable dep la c hk τs) :=
  (beacon_selected_rate dep τs cuts hcut hc hR la c hk hb hp hfit start δ limit β maxQuiet
    hcells hδ selected hd hz hβ b x hx pairs).trans
      (RequestBuffer.selectedFresh_rate_le dep la c hk τs)

section Reserve

variable {u v : ℝ} {s : ℝ≥0∞}
local notation "reserve" pairs:max => s * (c.missed : ℝ≥0∞) * eligible pairs
local notation "charge" => (CrossingBalance.fixed dep la c kn u v +
  CrossingBalance.reserveRate dep la c hk u v τs s)
local notation "silent" => CodedSolution.avgExpectedCost unifiedMeasure (W) (Z) la c

omit hf ht in
/-- Credit delivery only after the cache, deadline and fresh-clock
tests. The rate on the left is explicit. The remaining rate on the
right counts timing overruns and slots not guaranteed by feedback. -/
theorem controller_add_reserve_le (pairs : ℕ) (hu : 0 < u) (hv : 0 < v) (hs : s ≤ 1) :
    (P).avgExpectedCost unifiedMeasure (W) la c + reserve pairs ≤ silent + charge :=
  (add_le_add le_rfl (mul_le_mul_right (beacon_selected_rate dep τs cuts hcut hc hR la c hk hb
    hp hfit start δ limit β maxQuiet hcells hδ selected hd hz hβ b x hx pairs) _)).trans
      (CrossingBalance.controller_add_selected_le dep la c hk τs hR hu hv hs)

omit hf ht in
/-- Closed callbacks are outside the receiver decision loss. Delivery
has already paid for them, so retain that common cost on the left. -/
theorem settledBetween_add_reserve_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ)
    (hu : 0 < u) (hv : 0 < v) (hs : s ≤ 1) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop +
      CrossingBalance.closedRate dep c + reserve pairs ≤ silent + charge :=
  (add_le_add (CrossingBalance.settledBetween_add_closed_le dep la c hk clip n) le_rfl).trans
    (controller_add_reserve_le dep τs cuts hcut hc hR la c hk hb hp hfit start δ limit β maxQuiet
      hcells hδ selected hd hz hβ b x hx pairs hu hv hs)

omit hf ht in
theorem allLosses_add_reserve_le (pairs : ℕ) (clip : ℝ≥0)
    (hu : 0 < u) (hv : 0 < v) (hs : s ≤ 1) {z : ℝ}
    (hcap : z ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound z pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
      reserve pairs ≤ silent + charge :=
  (add_le_add (deviceFloor_add_allLosses_le dep la c hk clip hR hcap pairs) le_rfl).trans
    (controller_add_reserve_le dep τs cuts hcut hc hR la c hk hb hp hfit start δ limit β maxQuiet
      hcells hδ selected hd hz hβ b x hx pairs hu hv hs)

omit hf ht in
/-- Sufficient budget test. Finiteness alone does not discharge it. -/
theorem below_silence_of_reserve (pairs : ℕ) (hu : 0 < u) (hv : 0 < v) (hs : s ≤ 1)
    (h : charge < reserve pairs) :
    (P).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  by_contra! hle
  exact (ENNReal.add_lt_add_of_le_of_lt
    (unified_silence_avgExpectedCost_lt_top dep la c).ne hle h).not_ge
      (controller_add_reserve_le dep τs cuts hcut hc hR la c hk hb hp hfit start δ limit β maxQuiet
        hcells hδ selected hd hz hβ b x hx pairs hu hv hs)

end Reserve

omit hcut hc hb hp hfit hcells hf ht in
include hk in
private theorem probe_le_beacons (pairs : ℕ) : probeBill ≤ beaconBill pairs :=
  mul_le_mul_right
    (exposed_le_beacons dep τs cuts hR la c hk δ limit β maxQuiet hδ selected hd hz hβ b x hx pairs) _

omit hp in
private theorem receiver_add_beacons (pairs : ℕ) :
    receiverPrefixRate dep la c (kn := kn) + earned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (fullPrice pairs + beaconBill pairs) :=
  receiver_add_mask dep τs cuts hcut hc hR la c hk hb hfit start δ hcells hδ hf ht pairs
    (probe_le_beacons dep τs cuts hR la c hk δ limit β maxQuiet hδ selected hd hz hβ b x hx pairs)
    _ (Service.forcedAt_command dep la c hk)

omit hp in
/-- Charge the route, interfaces, beacon waits and the selected retry
test in the settled part of betweenLoss. -/
theorem settledBetween_add_beacons_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + earned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (fullPrice pairs + beaconBill pairs) :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiver_add_beacons dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ b x hx pairs)

omit hp in
/-- Compare with every admissible policy using the same network
charges. Unsettled decisions and the residual rates remain explicit. -/
theorem excess_le_beacons (pairs : ℕ)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (fullPrice pairs + beaconBill pairs) - earned)) atTop :=
  excess_le_priced dep hR la c hk pairs (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      RequestBuffer.sourceCredit_ne_top dep la c hk τs hR cuts⟩)
    (receiver_add_beacons dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ b x hx pairs) hσ

/-- Full-prior comparison with silence. All probe charges use the
population moments. Service and clock excess still require bounds. -/
theorem controller_add_beacons_le (pairs : ℕ) :
    (P).avgExpectedCost unifiedMeasure (W) la c + earned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (fullPrice pairs + beaconBill pairs + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiver_add_beacons dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β maxQuiet hcells hδ hf ht selected hd hz hβ b x hx pairs) le_rfl

local notation "timingEarned" residue:max =>
  (gross + RequestBuffer.clockCredit dep la c hk τs cuts residue)
local notation "timingPrice" pairs:max fixed:max residue:max =>
  ((fixed + (rough + jump)) +
    (c.missed * debit dep τs cuts pairs + RequestBuffer.clockCost dep la c hk τs cuts residue) +
    beaconBill pairs)

omit hp hf ht in
private theorem receiver_add_timing (pairs : ℕ) {residual : Time → U → ℝ≥0∞} {budget : ℝ≥0∞}
    (split : Balance.TimingSplit dep la c kn residual budget) :
    receiverPrefixRate dep la c (kn := kn) + timingEarned residual ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + timingPrice pairs budget residual := by
  have hj := (mul_le_mul_of_nonneg_left
    (RequestBuffer.exposedRate_le dep la c hk τs start δ hcells cuts hR hδ)
    (zero_le (a := (c.missed : ℝ≥0∞)))).trans
      (probe_le_beacons dep τs cuts hR la c hk δ limit β maxQuiet hδ selected hd hz hβ b x hx pairs)
  refine (RequestBuffer.receiver_add_clockBalance dep la c hk τs (fun r =>
    ((hcut r).1.1.trans (hcut r).1.2).le) hfit hR hb cuts residual split).trans (add_le_add le_rfl ?_)
  rw [add_assoc _ _ (beaconBill pairs),add_assoc _ _ (beaconBill pairs)]
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_right (wireDebit_le dep τs cuts hcut hc hR pairs) _) (add_le_add le_rfl hj))

local notation "receiverWith" => receiver_add_timing dep τs cuts hcut hc hR la c hk hb hfit
    start δ limit β maxQuiet hcells hδ selected hd hz hβ b x hx

omit hp hf ht in
private theorem excess_le_timing (pairs : ℕ) {residual : Time → U → ℝ≥0∞} {budget : ℝ≥0∞}
    (split : Balance.TimingSplit dep la c kn residual budget)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        timingPrice pairs budget residual - timingEarned residual)) atTop :=
  excess_le_priced dep hR la c hk pairs (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      RequestBuffer.clockCredit_ne_top dep la c hk τs hR cuts residual⟩)
    (receiverWith pairs split) hσ

omit hf ht in
private theorem controller_add_timing (pairs : ℕ) {residual : Time → U → ℝ≥0∞} {budget : ℝ≥0∞}
    (split : Balance.TimingSplit dep la c kn residual budget) :
    (P).avgExpectedCost unifiedMeasure (W) la c + timingEarned residual ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (timingPrice pairs budget residual + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiverWith pairs split) le_rfl

local notation "excessWith" => excess_le_timing dep τs cuts hcut hc hR la c hk hb hfit
    start δ limit β maxQuiet hcells hδ selected hd hz hβ b x hx
local notation "controllerWith" => controller_add_timing dep τs cuts hcut hc hR la c hk hb hp hfit
    start δ limit β maxQuiet hcells hδ selected hd hz hβ b x hx

local notation "probePrefix" a:max => ProbeBand.clockPrefix dep la c kn a
local notation "clockPrice" pairs:max a:max plans:max =>
  timingPrice pairs (clockFixed dep la c kn pairs a plans) (probePrefix a)
local notation "clockEarned" a:max => timingEarned (probePrefix a)

omit hp hf ht in
/-- The settled part of betweenLoss can pay clock error out of the
same receiver credit as service, at any positive timing split. -/
theorem settledBetween_add_clock_le (pairs : ℕ) {a : ℝ} (ha : 0 < a)
    (clip : ℝ≥0) (n : ℕ → ℕ)
    (plans : List (ProbeGrid.PlaybackPlan dep la c kn) := []) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + clockEarned a ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + clockPrice pairs a plans :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiverWith pairs (playback_clock_split dep la c hk pairs hR ha plans))

omit hp hf ht in
/-- On each short route the remaining service term now uses failed
local guard tests and movement of the proposed intervals. The charge
for probe error still shares credit with actual first crossings. -/
theorem settledBetween_add_motion_le (pairs : ℕ) {a step : ℝ} (ha : 0 < a) (hs : 0 < step)
    (guide : U → Fin R → ℕ → Option (ℝ × ℝ)) (clip : ℝ≥0) (n : ℕ → ℕ)
    (plans : List (ProbeGrid.PlaybackPlan dep la c kn) := []) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      ((clockFixed dep la c kn pairs a plans + (rough + jump)) +
        (c.missed * debit dep τs cuts pairs +
          RequestBuffer.motionCost dep la c hk τs cuts (probePrefix a) step guide) +
        beaconBill pairs) := by
  refine (add_le_add le_rfl (le_add_right le_rfl)).trans
    ((settledBetween_add_clock_le dep τs cuts hcut hc hR la c hk hb hfit start δ limit β
      maxQuiet hcells hδ selected hd hz hβ b x hx pairs ha clip n plans).trans ?_)
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl (add_le_add le_rfl
    (RequestBuffer.clockCost_le_motion dep la c hk τs hb cuts (probePrefix a) step guide hs))) le_rfl)

omit hp hf ht in
/-- Compare to all admissible policies. The outstanding decisions and
the joint service and clock rate remain in the bound. -/
theorem excess_le_clock (pairs : ℕ) {a : ℝ} (ha : 0 < a)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ)
    (plans : List (ProbeGrid.PlaybackPlan dep la c kn) := []) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        clockPrice pairs a plans - clockEarned a)) atTop :=
  excessWith pairs (playback_clock_split dep la c hk pairs hR ha plans) hσ

omit hf ht in
/-- A comparison to silence under the full prior. Counting only the
first crossing of each source frame avoids crediting any replay twice.
A positive saving still requires control of the residual rates. -/
theorem controller_add_clock_le (pairs : ℕ) {a : ℝ} (ha : 0 < a)
    (plans : List (ProbeGrid.PlaybackPlan dep la c kn) := []) :
    (P).avgExpectedCost unifiedMeasure (W) la c + clockEarned a ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (clockPrice pairs a plans + late) :=
  controllerWith pairs (playback_clock_split dep la c hk pairs hR ha plans)

local notation "pathSplit" pairs:max ha:max plans:max =>
  PathBalance.split dep la c hk cuts _ ha (fun j => Gates.Valid.longest_pos (hcut j)) hR pairs
    (playback_clock_split dep la c hk pairs hR ha plans)
local notation "pathPrefix" a:max => PathBalance.residual dep la c kn cuts a
local notation "pathPrice" pairs:max a:max plans:max =>
  timingPrice pairs (clockFixed dep la c kn pairs a plans +
    PathBalance.allowance dep la c kn cuts a pairs) (pathPrefix a)
local notation "pathEarned" a:max => timingEarned (pathPrefix a)

omit hp hf ht in
/-- The propagation moment replaces part of the estimated clock error in
the settled cost. Only actual first covers can trigger the transfer. -/
theorem settledBetween_add_paths_le (pairs : ℕ) {a : ℝ} (ha : 0 < a)
    (clip : ℝ≥0) (n : ℕ → ℕ)
    (plans : List (ProbeGrid.PlaybackPlan dep la c kn) := []) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + pathEarned a ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + pathPrice pairs a plans :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiverWith pairs (pathSplit pairs ha plans))

omit hp hf ht in
/-- Compare with any admissible policy, retaining the unsettled decisions
and the service and excess clock cost after first-crossing credit. -/
theorem excess_le_paths (pairs : ℕ) {a : ℝ} (ha : 0 < a)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ)
    (plans : List (ProbeGrid.PlaybackPlan dep la c kn) := []) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        pathPrice pairs a plans - pathEarned a)) atTop :=
  excessWith pairs (pathSplit pairs ha plans) hσ

omit hf ht in
/-- Full-prior comparison with silence. The fixed price includes the
net propagation allowance. The two rates of the balance remain open. -/
theorem controller_add_paths_le (pairs : ℕ) {a : ℝ} (ha : 0 < a)
    (plans : List (ProbeGrid.PlaybackPlan dep la c kn) := []) :
    (P).avgExpectedCost unifiedMeasure (W) la c + pathEarned a ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (pathPrice pairs a plans + late) :=
  controllerWith pairs (pathSplit pairs ha plans)

local notation "readPrefix" u:max v:max => Readout.readingPrefix dep la c hk u v
local notation "readPrice" pairs:max u:max v:max =>
  timingPrice pairs (Readout.deviceRate dep c kn u v) (readPrefix u v)
local notation "readEarned" u:max v:max => timingEarned (readPrefix u v)

omit hp hf ht in
/-- Charge the settled part of betweenLoss using the actual first
covering estimates for sync, delay and target tracking together. -/
theorem settledBetween_add_reading_le (pairs : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + readEarned u v ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + readPrice pairs u v :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiverWith pairs (Readout.reading_split dep la c hk hR hu hv))

omit hp hf ht in
/-- The same balance enters the comparison with any admissible policy.
The remaining decisions are still charged separately. -/
theorem excess_le_reading (pairs : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        readPrice pairs u v - readEarned u v)) atTop :=
  excessWith pairs (Readout.reading_split dep la c hk hR hu hv) hσ

omit hf ht in
/-- Full-prior comparison with silence. The device moment is paid
separately. Savings depend on the two rates of the joint balance. -/
theorem controller_add_reading_le (pairs : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (P).avgExpectedCost unifiedMeasure (W) la c + readEarned u v ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (readPrice pairs u v + late) :=
  controllerWith pairs (Readout.reading_split dep la c hk hR hu hv)

end Beacons

section Windows

variable (span : ℕ) (step : ℝ) (reset : UnifiedSpace H R → Fin R → ℕ → Option ℝ) (hstep : 0 < step)

/-- Keep timing, roughness, skips and transit fixed. Only the service
term changes when the proof drops earlier receiver offers. -/
def windowAllowance (pairs : ℕ) :=
  (scheduled pairs + (rough + jump)) +
    (c.missed * debit dep τs cuts pairs + RequestBuffer.windowCost dep la c hk τs cuts span step reset)

local notation "windowPrice" => windowAllowance dep τs cuts la c hk
  (ds := ds) (threshold := threshold) span step reset
local notation "windowEarned" => (gross + RequestBuffer.windowCredit dep la c hk τs cuts span step reset)

local notation "certified" =>
  (fun w => RequestBuffer.confirmedWindow dep la c hk w span step reset)
local notation "confirmedPrice" pairs:max =>
  ((scheduled pairs + (rough + jump)) +
    (c.missed * debit dep τs cuts pairs + RequestBuffer.sourceCostFor dep la c hk τs cuts certified))
local notation "confirmedEarned" =>
  (gross + RequestBuffer.sourceCreditFor dep la c hk τs cuts certified)

include hstep

omit hp in
private theorem receiver_add_confirmedWindow (pairs : ℕ) :
    receiverPrefixRate dep la c (kn := kn) + confirmedEarned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (confirmedPrice pairs + exposureBill pairs) :=
  receiver_add_mask dep τs cuts hcut hc hR la c hk hb hfit start δ hcells hδ hf ht pairs
    (probe_le_exposure dep τs cuts hR la c hk δ limit β maxQuiet hδ selected hd hz hβ pairs)
    certified
    (fun w => RequestBuffer.confirmedWindow_command dep la c hk w span step reset hstep)

omit hp in
/-- Use the two earlier offer extrema to retain the service of
independently confirmed commands in the settled part of betweenLoss. -/
theorem settledBetween_add_confirmedWindow_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + confirmedEarned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (confirmedPrice pairs + exposureBill pairs) :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiver_add_confirmedWindow dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ span step reset hstep pairs)

omit hp in
/-- The service comparison still leaves the other decisions to price. -/
theorem excess_le_confirmedWindow (pairs : ℕ)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (confirmedPrice pairs + exposureBill pairs) - confirmedEarned)) atTop :=
  excess_le_priced dep hR la c hk pairs (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      RequestBuffer.sourceCreditFor_ne_top dep la c hk τs hR cuts certified⟩)
    (receiver_add_confirmedWindow dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ span step reset hstep pairs) hσ

/-- Include callback lateness once for the implemented receiver. -/
theorem controller_add_confirmedWindow_le (pairs : ℕ) :
    (P).avgExpectedCost unifiedMeasure (W) la c + confirmedEarned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (confirmedPrice pairs + exposureBill pairs + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiver_add_confirmedWindow dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β maxQuiet hcells hδ hf ht selected hd hz hβ span step reset hstep pairs) le_rfl

omit hp in
private theorem receiver_add_window (pairs : ℕ) :
    receiverPrefixRate dep la c (kn := kn) + windowEarned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (windowPrice pairs + exposureBill pairs) := by
  have h := RequestBuffer.window_rates dep la c hk τs hR cuts span step reset hstep
  exact (add_le_add le_rfl (add_le_add le_rfl h.2)).trans
    ((receiver_add_confirmedWindow dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ span step reset hstep pairs).trans
      (add_le_add le_rfl (add_le_add (add_le_add le_rfl (add_le_add le_rfl h.1)) le_rfl)))

omit hp in
/-- The settled part of the Bellman comparison can use adjacent
windows of offers with the explicit price of discarding older ones. -/
theorem settledBetween_add_window_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + windowEarned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (windowPrice pairs + exposureBill pairs) :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiver_add_window dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ span step reset hstep pairs)

omit hp in
/-- Retain the same unresolved decisions against every competitor.
The history correction enters only through service and spare credit. -/
theorem excess_le_window (pairs : ℕ)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (windowPrice pairs + exposureBill pairs) - windowEarned)) atTop :=
  excess_le_priced dep hR la c hk pairs (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ne_top_of_le_ne_top (RequestBuffer.sourceCreditFor_ne_top dep la c hk τs hR cuts certified)
        (RequestBuffer.window_rates dep la c hk τs hR cuts span step reset hstep).2⟩)
    (receiver_add_window dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ span step reset hstep pairs) hσ

/-- The full-prior controller bound includes late callbacks once. -/
theorem controller_add_window_le (pairs : ℕ) :
    (P).avgExpectedCost unifiedMeasure (W) la c + windowEarned ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c + (windowPrice pairs + exposureBill pairs + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiver_add_window dep τs cuts hcut hc hR la c hk hb hfit start δ limit β
    maxQuiet hcells hδ hf ht selected hd hz hβ span step reset hstep pairs) le_rfl

end Windows

omit hp in
/-- Price link outages and private draws jointly. Compare the full
admission history with the one ending at the supply deadline. Each
remaining charge needs at least maxQuiet+1 failed attempts away from
both link queues. The actual outage count can raise this threshold. -/
theorem settledBetween_add_exposure_le (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (bufferMin pairs ratio h + exposureBill pairs) :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiver_add_exposure dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ pairs hr hh)

omit hp in
/-- The selected slots are proof witnesses. The comparison still uses
the receiver with only its own observations. -/
theorem excess_le_exposure (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (bufferMin pairs ratio h + exposureBill pairs) - frac * gross)) atTop :=
  excess_le_priced dep hR la c hk pairs
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
    (receiver_add_exposure dep τs cuts hcut hc hR la c hk hb hfit start δ limit β maxQuiet
      hcells hδ hf ht selected hd hz hβ pairs hr hh) hσ

/-- The implemented receiver pays once for late callbacks and once
for stale admissions on routes still requiring a clock probe. -/
theorem controller_add_exposure_le (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    (P).avgExpectedCost unifiedMeasure (W) la c + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (bufferMin pairs ratio h + exposureBill pairs + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiver_add_exposure dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β maxQuiet hcells hδ hf ht selected hd hz hβ pairs hr hh) le_rfl

end Exposure

variable (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ limit j) (hβ : ∀ j, 0 ≤ β j)
    (hy : ∀ j, 0 ≤ screen j) (hα : ∀ j, 0 ≤ α j)
include hd hz hβ hy hα

omit hp in
private theorem receiver_add_buffer_min (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    receiverPrefixRate dep la c (kn := kn) + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (bufferMin pairs ratio h + physicalBill pairs) := by
  have hb' : probeBill ≤ physicalBill pairs :=
    (probeBill_le dep τs cuts hR la c hk δ (fun j => .repeated (limit j) (maxQuiet j) (width j))
      hd hz pairs).trans (attempts_le_physical dep cuts hR la c hk δ limit β screen α maxQuiet width hd hβ hy hα pairs)
  exact receiver_add_priced dep τs cuts hcut hc hR la c hk hb hfit start δ
    hcells hδ hf ht pairs hr hh hb'

omit hp in
/-- The settled part of betweenLoss admits both prices. The minimum
is over two prior bounds on the same decisions and charges stale
opportunities once. It needs no choice of policy from hidden data. -/
theorem settledBetween_add_buffer_min_le (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (bufferMin pairs ratio h + physicalBill pairs) :=
  (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans
    (receiver_add_buffer_min dep τs cuts hcut hc hR la c hk hb hfit start δ limit β screen α maxQuiet width
      hcells hδ hf ht hd hz hβ hy hα pairs hr hh)

omit hp in
/-- Retain the unresolved decisions against each admissible comparator.
Only the settled charge is capped using the cache and probe credits. -/
theorem excess_le_buffer_min (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (bufferMin pairs ratio h + physicalBill pairs) - frac * gross)) atTop :=
  excess_le_priced dep hR la c hk pairs
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
    (receiver_add_buffer_min dep τs cuts hcut hc hR la c hk hb hfit start δ
      limit β screen α maxQuiet width hcells hδ hf ht hd hz hβ hy hα pairs hr hh) hσ

/-- Both prices also bound the complete controller on the full prior.
Restore device callback loss once, outside the shared comparison. -/
theorem controller_add_buffer_min_le (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    (P).avgExpectedCost unifiedMeasure (W) la c + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (bufferMin pairs ratio h + physicalBill pairs + late) := by
  refine (add_le_add (controller_le_receiver dep la c hR hp) le_rfl).trans ?_
  rw [add_right_comm,← add_assoc ((Z).avgExpectedCost unifiedMeasure (W) la c)]
  exact add_le_add (receiver_add_buffer_min dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β screen α maxQuiet width hcells hδ hf ht hd hz hβ hy hα pairs hr hh) le_rfl

omit hp in
/-- In the settled Bellman term, price sustained link outages by the
work of both directed queues over the actual capture histories.
The proof can trade the duration it pays against the number of
disruptions that the remaining failures require. -/
theorem settledBetween_add_sustained_le (pairs : ℕ) {ratio h : ℝ}
    (hr : 0 < ratio) (hh : 0 ≤ h) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun k => settledBetween dep la c clip k hk true (n k)) atTop + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (bufferMin pairs ratio h + sustainedBill pairs) :=
  (settledBetween_add_buffer_min_le dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β screen α maxQuiet width hcells hδ hf ht hd hz hβ hy hα pairs hr hh clip n).trans
    (add_le_add le_rfl (add_le_add le_rfl
      (physicalBill_le_sustained dep cuts hR la c hk δ limit β screen α maxQuiet width steps pairs)))

omit hp in
/-- Retain the same sender and continuation costs against an admissible
competitor. Only intermittent failures remain in the probe residual. -/
theorem excess_le_sustained (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h)
    {Msg : Type} {σ : CodedSolution H R Msg} (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) :
    (P).avgExpectedCost unifiedMeasure (W) la c -
      σ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      min (settledRate dep la c hk pairs) ((Z).avgExpectedCost unifiedMeasure (W) la c +
        (bufferMin pairs ratio h + sustainedBill pairs) - frac * gross)) atTop := by
  refine (excess_le_buffer_min dep τs cuts hcut hc hR la c hk hb hfit start δ
    limit β screen α maxQuiet width hcells hδ hf ht hd hz hβ hy hα pairs hr hh hσ).trans
    (liminf_le_liminf (Eventually.of_forall fun _ => ?_))
  exact add_le_add le_rfl (min_le_min le_rfl (tsub_le_tsub_right
    (add_le_add le_rfl (add_le_add le_rfl
      (physicalBill_le_sustained dep cuts hR la c hk δ limit β screen α maxQuiet width steps pairs))) _))

/-- The same work charge bounds the implemented controller under the
full prior after including late device callbacks. -/
theorem controller_add_sustained_le (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    (P).avgExpectedCost unifiedMeasure (W) la c + frac * gross ≤
    (Z).avgExpectedCost unifiedMeasure (W) la c +
      (bufferMin pairs ratio h + sustainedBill pairs + late) :=
  (controller_add_buffer_min_le dep τs cuts hcut hc hR la c hk hb hp hfit start δ
    limit β screen α maxQuiet width hcells hδ hf ht hd hz hβ hy hα pairs hr hh).trans
    (add_le_add le_rfl (add_le_add (add_le_add le_rfl
      (physicalBill_le_sustained dep cuts hR la c hk δ limit β screen α maxQuiet width steps pairs)) le_rfl))

end Buffer

end Rises

theorem controller_le (pairs : ℕ) :
    (P).avgExpectedCost unifiedMeasure (W) la c + credit dep τs cuts la c hk pairs ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + networkAllowance dep la c hk pairs a :=
  (add_le_add le_rfl (credit_le dep τs cuts hcut hc hR la c hk pairs)).trans
    (Direct.controller_le dep la c hk τs hb hR hp pairs)

theorem allLosses_le (pairs : ℕ) (clip : ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound x pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        credit dep τs cuts la c hk pairs ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + networkAllowance dep la c hk pairs a :=
  (add_le_add le_rfl (credit_le dep τs cuts hcut hc hR la c hk pairs)).trans
    (Direct.allLosses_le dep la c hk τs hb hR hp pairs clip hx)

end Unisono.Solutions.Tight.Bellman.Transit
