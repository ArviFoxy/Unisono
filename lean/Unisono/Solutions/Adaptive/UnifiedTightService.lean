/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightRisk
public import Unisono.Solutions.Adaptive.UnifiedTightStartup
public import Unisono.Solutions.Adaptive.UnifiedArrivalFloor
import Unisono.Solutions.Adaptive.SenderHolds

/-!
# Delivery by the sender's deadline

For every issued remote original, integrate the first timely copy or
rank completion, whether the original was lost, late or on time. Only
the two fresh packet uniforms are integrated at a send. Earlier sends,
including any recovery before the original was selected, stay fixed.

For the realized deadline misses, separate those already forced by the
physical path from lost originals and other delays. Charge the signed
request correction once across all three terms.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight
open MeasureTheory Finset Filter
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R)

section Send
variable (b : ℕ) (T : Time) (j q : ℕ)

def serviceEvent (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if originalSelected dep la c hk r b j T p ∧ firstRepair dep la c hk r b p q then 1 else 0

private theorem measurable_serviceEvent :
    Measurable (serviceEvent dep la c hk r b T j q) :=
  Measurable.ite ((measurable_originalSelected dep la c hk r b j T).inter
    (measurable_firstRepair dep la c hk r b q)) measurable_const measurable_const

/-- Scalar credit at an individual send, shared with the native audit. -/
def packetCredit (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ENNReal.ofReal (serviceCredit j q (decide (pivotal dep la c hk r b q p))
    (decide (packetTimely dep la c hk r b q p)) (fun _ => timelyMass dep la c hk r b q p))

def serviceMass (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if originalSelected dep la c hk r b j T p then packetCredit dep la c hk r b j q p else 0

private theorem refreshed_service (hj : j ≤ q) (p : UnifiedSpace H R) (u v : ℝ) :
    let s := sendInstant dep la c r q kn p
    let x := lossInputsAt dep p dep.sender (dep.host r) s
    serviceEvent dep la c hk r b T j q (redrawPacket p dep.sender (dep.host r) q u v) =
      if originalSelected dep la c hk r b j T p ∧ pivotal dep la c hk r b q p then
        if (x.sample u v).isSome then 0
        else if retryOnTime dep la c hk r b q p s u then 1 else 0
      else 0 := by
  intro s x
  obtain ⟨hsel,hp⟩ := refreshed_selection dep la c hk r b T j q p hj u v
  rw [serviceEvent, ← hsel]
  by_cases h : originalSelected dep la c hk r b j T p
  · have he := refreshed_first dep la c hk r b q p u v (hp h)
    dsimp only at he
    simp only [h,true_and,he]
    change (if pivotal dep la c hk r b q p ∧ ¬(x.sample u v).isSome ∧
      retryOnTime dep la c hk r b q p s u then 1 else 0) = _
    by_cases hpv : pivotal dep la c hk r b q p <;> cases (x.sample u v).isSome <;> simp [hpv]
  simp [h]

private theorem serviceMass_eq :
    serviceMass dep la c hk r b T j q =
    let f := serviceEvent dep la c hk r b T j q
    if q < j then f else averageCoordinate (.pktMacU dep.sender (dep.host r) q)
      (averageCoordinate (.pktDropU dep.sender (dep.host r) q) f) := by
  funext p
  by_cases hj : q < j
  · simp only [hj,↓reduceIte,serviceEvent,firstRepair_iff,serviceMass,packetCredit,
      serviceCredit,decide_eq_true_eq,show (s0 : ℝ) = 0 from rfl,show (s1 : ℝ) = 1 from rfl]
    split_ifs <;> simp_all
  simp only [hj,↓reduceIte]
  change _ = ∫⁻ u, ∫⁻ v, serviceEvent dep la c hk r b T j q
    (redrawPacket p dep.sender (dep.host r) q u v) ∂unitUniform ∂unitUniform
  have he := refreshed_service dep la c hk r b T j q (le_of_not_gt hj) p
  dsimp only at he
  simp_rw [he]
  by_cases hs : originalSelected dep la c hk r b j T p
  · by_cases hp : pivotal dep la c hk r b q p
    · simp only [serviceMass,hs,hp,true_and,↓reduceIte,packetCredit,serviceCredit,
        decide_eq_true_eq,hj]
      exact (timelyMass_eq dep la c hk r b q p).symm
    simp [serviceMass,hs,hp,packetCredit,serviceCredit,show (s0 : ℝ) = 0 from rfl]
  simp [serviceMass,hs]

private theorem measurable_serviceMass :
    Measurable (serviceMass dep la c hk r b T j q) := by
  rw [serviceMass_eq]
  dsimp only
  split
  · exact measurable_serviceEvent ..
  exact measurable_avg _ (measurable_avg _ (measurable_serviceEvent ..))

private theorem lintegral_serviceEvent :
    ∫⁻ p, serviceEvent dep la c hk r b T j q p ∂unifiedMeasure =
      ∫⁻ p, serviceMass dep la c hk r b T j q p ∂unifiedMeasure := by
  rw [serviceMass_eq]
  dsimp only
  split
  · rfl
  rw [lintegral_avg _ (measurable_avg _ (measurable_serviceEvent ..)),
    lintegral_avg _ (measurable_serviceEvent ..)]

/-- Partition by send order and the offered symbol. This test is independent
of whether the channel delivers that symbol. -/
def servicePart (kn : TightKnobs ℝ) (kind : ServiceKind)
    (f : UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let own := b % (tightParamsOfDeployment dep la c kn).fecK
  if serviceKind j q (decide (offered dep la c r b q kn p own)) = kind then f p else 0

private theorem measurable_servicePart (kn : TightKnobs ℝ) (kind : ServiceKind)
    {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f) :
    Measurable (servicePart dep la c r b j q kn kind f) := by
  let own := b % (tightParamsOfDeployment dep la c kn).fecK
  have hm : Measurable fun p => decide (offered dep la c r b q kn p own) := by
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using
      measurable_offered dep la c r b q kn own
  exact Measurable.ite (hm ((Set.to_countable {a | serviceKind j q a = kind}).measurableSet))
    hf measurable_const

/-- The expectation identity holds for each mechanism separately, even
though later feedback and repair decisions can depend on this outcome. -/
private theorem lintegral_servicePart (kind : ServiceKind) :
    let part := servicePart dep la c r b j q kn kind
    let event := serviceEvent dep la c hk r b T j q
    let mass := serviceMass dep la c hk r b T j q
    ∫⁻ p, part event p ∂unifiedMeasure = ∫⁻ p, part mass p ∂unifiedMeasure := by
  intro part event mass
  have hm : Measurable (part event) :=
    measurable_servicePart dep la c r b j q kn kind (measurable_serviceEvent ..)
  unfold mass
  rw [serviceMass_eq]
  dsimp only
  split
  · rfl
  rw [← lintegral_avg (.pktDropU dep.sender (dep.host r) q) hm,
    ← lintegral_avg (.pktMacU dep.sender (dep.host r) q) (measurable_avg _ hm)]
  refine lintegral_congr fun p => ?_
  change (∫⁻ u, ∫⁻ v, part event (redrawPacket p dep.sender (dep.host r) q u v)
    ∂unitUniform ∂unitUniform) = _
  simp only [part,servicePart,refreshed_offer]
  split <;> first | rfl | simp

end Send

variable (T : Time)

section Feedback

open Unisono.Solutions.Adaptive (sendsAt numberAt codedSendOf fecGroup
  handed_frames_held codedSolution_held_mono)

omit [Fintype H] in
include hk in
/-- At a sender feedback event, every selected retry is an authorized
systematic symbol at its actual packet ordinal. There is no assumption on
cache retention, free wire capacity, delivery, or the receiver's state. -/
theorem feedback_retry_offered (p : UnifiedSpace H R) (n l : ℕ)
    (ev : Event H R (AlgMsg H R ℝ × CodedSend)) (now : ℝ) (ep : ℕ)
    (missing : List ℕ) (stats : List (Fin R × AlgSpeakerStats ℝ)) (br : List ℕ) (stamp : ℝ)
    (x : H × AlgMsg H R ℝ × ℕ × ℕ) :
    let σ := unifiedTightSolution dep la c kn
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let st := tightHostStateAt dep la c kn w la dep.sender n
    let q := numberAt σ w la dep.sender (dep.host r) n l
    (σ.states w la (n+1)).views dep.sender = (σ.states w la n).views dep.sender ++ [ev] →
    toAlgEvent ev = ⟨now,.received (dep.host r) (.feedback ep missing stats) br stamp⟩ →
    (receiveFeedback cfg tp (dep.host r) st now ep missing stats).2[l]? = some x →
    ∃ b, x.2.2 = (b / tp.fecK,b % tp.fecK) ∧
      offered dep la c r b q kn p (b % tp.fecK) := by
  intro σ w cfg tp st q hv he hx
  let k := DerivedParams.fecKPos tp
  have hk' : (k : ℕ) = tp.fecK := max_eq_right (show 1 ≤ tp.fecK from le_max_left _ _)
  obtain ⟨hd,e,hcache,_,hsym⟩ := (receiveFeedback_batch cfg tp (dep.host r) st now ep missing stats).2
    x (List.mem_of_getElem? hx)
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  obtain ⟨hb,_,_,hkept⟩ := (tightEpochInv_run dep la c hk p la hR n).cache_capRead e hcache
  let sym := (e.1 / tp.fecK,e.1 % tp.fecK)
  refine ⟨e.1,hsym,n,l,x.2.1,codedSendOf k cfg.capBlock (some sym),rfl,?_,?_⟩
  · unfold sendsAt
    rw [hv, List.length_append, List.length_singleton, ite_eq_right (Nat.succ_ne_self _)]
    unfold σ
    rw [unifiedTightSolution_append, he]
    change (List.map (fun s => (s.1,s.2.1,codedSendOf k cfg.capBlock s.2.2))
      (stepHost cfg tp cfg.sender st
        ⟨now,.received (dep.host r) (.feedback ep missing stats) br stamp⟩).2.sends)[l]? = _
    rw [stepHost_feedback_sends, List.getElem?_map, List.getElem?_map, hx, Option.map_some,
      Option.map_some, hd, hsym]
  · have hh := handed_frames_held σ w la (bs := cfg.capBlock)
      (fun j => by unfold cfg; rw [capBlock_eq]; rfl) n e.1 hb hkept
    have hs : (fecGroup k cfg.capBlock (e.1 / k)).needs (e.1 % k) ⊆
        (σ.states w la (n+1)).held dep.sender := by
      simp only [FecGroup.needs, fecGroup, Nat.mod_lt e.1 k.pos, ↓reduceDIte]
      rw [Nat.div_add_mod' e.1 k]
      exact hh.trans (codedSolution_held_mono σ w la dep.sender (Nat.le_succ n))
    unfold sym
    rw [← hk']
    exact ite_eq_left hs

/-- Once an authorized retry offers the missing systematic symbol,
the overlap test reduces to whether earlier traffic already supplied
the block. Only the first opportunity that succeeds earns credit. -/
theorem packetCredit_of_own_symbol (p : UnifiedSpace H R) (b j q : ℕ) (hj : j ≤ q)
    (ho : offered dep la c r b q kn p (b % (tightParamsOfDeployment dep la c kn).fecK)) :
    packetCredit dep la c hk r b j q p =
      if recoveredBefore dep la c hk r b q p then 0
      else ENNReal.ofReal (timelyMass dep la c hk r b q p) := by
  let tp := tightParamsOfDeployment dep la c kn
  have he : ((DerivedParams.fecKPos tp : ℕ+) : ℕ) = tp.fecK :=
    max_eq_right (show 1 ≤ tp.fecK from le_max_left _ _)
  have hp : pivotal dep la c hk r b q p ↔ ¬recoveredBefore dep la c hk r b q p := by
    refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
    unfold tp at he
    simp only [repair, he, ho, or_true, decide_true, ↓reduceIte, Option.isSome_some]
  by_cases hr : recoveredBefore dep la c hk r b q p
  · simp only [packetCredit, serviceCredit, hp, hr, not_true, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact ENNReal.ofReal_zero
  · simp only [packetCredit, serviceCredit, hp, hr, not_false_eq_true, decide_true, ↓reduceIte,
      Nat.not_lt.mpr hj]

end Feedback

section Block

/-- Remote blocks with a systematic send in the actual handover batch. -/
def remoteIssued (p : UnifiedSpace H R) (b : ℕ) : Bool :=
  decide (dep.host r ≠ dep.sender) && (originalIndex dep la c hk p r b).isSome

/-- For a lane satisfying the hardware headroom test, a remote original is
issued exactly when the source kept the block. No history condition is needed. -/
theorem remoteIssued_of_slots (p : UnifiedSpace H R) (b : ℕ)
    (headroom : freshSpan (AlgConfig.ofDeployment dep) + 2 ≤
      audioSlots (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)) :
    remoteIssued dep la c hk r p b =
      (decide (dep.host r ≠ dep.sender) && (unifiedWorld dep p).source.kept b) := by
  have hb := ((tightFreshAudioBudgetOk_iff_slots dep la c kn 0).mpr
    ⟨Nat.zero_le _,by simpa only [freshReserve,zero_mul,add_zero] using headroom⟩).1
  unfold remoteIssued
  by_cases hr : dep.host r = dep.sender
  · simp [hr]
  cases h : (unifiedWorld dep p).source.kept b
  · simp [originalIndex_none dep la c hk r b p h]
  · rw [originalIndex_of_budget dep la c hk p r b hb hr h]

def servedFrames (p : UnifiedSpace H R) : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑ b ∈ handoversBefore dep p T,
    (remoteIssued dep la c hk r p b &&
      (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat

/-- Sum of the credits in a single run. There is no pointwise cap
of one per block, since a failed attempt can have positive mass. -/
def averagedServiceFrames (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑ b ∈ handoversBefore dep p T,
    if dep.host r = dep.sender then 0 else
      (originalIndex dep la c hk p r b).elim 0 fun j => ∑' q, packetCredit dep la c hk r b j q p

private theorem servedFrames_eq (p : UnifiedSpace H R) :
    (servedFrames dep la c hk r T p : ℝ≥0∞) =
    (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' j, ∑' q, serviceEvent dep la c hk r b T j q p := by
  simp only [servedFrames, Nat.cast_mul, Nat.cast_sum]
  rw [sum_handed dep T (fun b p => ((remoteIssued dep la c hk r p b &&
    (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat : ℝ≥0∞))]
  refine congrArg (_ * ·) (tsum_congr fun b => ?_)
  by_cases hr : dep.host r = dep.sender
  · simp [serviceEvent,originalSelected,remoteIssued,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [serviceEvent,originalSelected,remoteIssued,h]
  | some j =>
    rw [tsum_eq_single j (fun l hl => by simp [serviceEvent,originalSelected,h,Ne.symm hl])]
    by_cases hb : (unifiedWorld dep p).source.handed b < T
    · have hs : originalSelected dep la c hk r b j T p := ⟨hr,hb,h⟩
      rw [ite_eq_left ((mem_handoversBefore dep p T b).mpr hb)]
      simp only [serviceEvent,hs,true_and,first_sum]
      cases (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome <;>
        simp [remoteIssued,hr,h]
    rw [ite_eq_right (mt (mem_handoversBefore dep p T b).mp hb)]
    simp [serviceEvent,originalSelected,hb]

private theorem averagedServiceFrames_eq (p : UnifiedSpace H R) :
    averagedServiceFrames dep la c hk r T p =
    (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' j, ∑' q, serviceMass dep la c hk r b T j q p := by
  unfold averagedServiceFrames
  rw [sum_handed dep T (fun b p => if dep.host r = dep.sender then 0 else
    (originalIndex dep la c hk p r b).elim 0 fun j => ∑' q, packetCredit dep la c hk r b j q p)]
  refine congrArg (_ * ·) (tsum_congr fun b => ?_)
  by_cases hr : dep.host r = dep.sender
  · simp [serviceMass,originalSelected,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [serviceMass,originalSelected,h]
  | some j =>
    rw [tsum_eq_single j (fun l hl => by simp [serviceMass,originalSelected,h,Ne.symm hl])]
    by_cases hb : (unifiedWorld dep p).source.handed b < T
    · have hs : originalSelected dep la c hk r b j T p := ⟨hr,hb,h⟩
      rw [ite_eq_left ((mem_handoversBefore dep p T b).mpr hb)]
      simp [serviceMass,hs,hr]
    rw [ite_eq_right (mt (mem_handoversBefore dep p T b).mp hb)]
    simp [serviceMass,originalSelected,hb]

theorem measurable_servedFrames :
    Measurable fun p => (servedFrames dep la c hk r T p : ℝ≥0∞) := by
  simp_rw [servedFrames_eq]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ =>
    .tsum fun _ => measurable_serviceEvent ..)

theorem measurable_averagedServiceFrames :
    Measurable (averagedServiceFrames dep la c hk r T) := by
  rw [show averagedServiceFrames dep la c hk r T = _ from
    funext (averagedServiceFrames_eq dep la c hk r T)]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ =>
    .tsum fun _ => measurable_serviceMass ..)

/-- The full-prior mean of the shared scalar calculation is exactly
the number of issued frames whose block is recoverable by its deadline,
in expectation. This includes the original packet at ordinal zero. -/
theorem lintegral_servedFrames :
    ∫⁻ p, (servedFrames dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure =
      ∫⁻ p, averagedServiceFrames dep la c hk r T p ∂unifiedMeasure := by
  simp only [servedFrames_eq, averagedServiceFrames_eq]
  exact frame_integrals _ (fun b => measurable_serviceEvent dep la c hk r b T)
    (fun b => measurable_serviceMass dep la c hk r b T)
    (fun b => lintegral_serviceEvent dep la c hk r b T)

/-- Timely frames credited to a single delivery mechanism, with each
packet averaged only after the sender has selected its symbol. -/
def serviceFramesBy (kind : ServiceKind) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑' b, ∑' j, ∑' q,
    servicePart dep la c r b j q kn kind (serviceMass dep la c hk r b T j q) p

/-- Count realized first successes using the very same partition. -/
def firstFramesBy (kind : ServiceKind) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑' b, ∑' j, ∑' q,
    servicePart dep la c r b j q kn kind (serviceEvent dep la c hk r b T j q) p

theorem lintegral_firstFramesBy (kind : ServiceKind) :
    ∫⁻ p, firstFramesBy dep la c hk r T kind p ∂unifiedMeasure =
      ∫⁻ p, serviceFramesBy dep la c hk r T kind p ∂unifiedMeasure :=
  frame_integrals _ (fun b j q => measurable_servicePart dep la c r b j q kn kind
      (measurable_serviceEvent dep la c hk r b T j q))
    (fun b j q => measurable_servicePart dep la c r b j q kn kind
      (measurable_serviceMass dep la c hk r b T j q))
    (fun b j q => lintegral_servicePart dep la c hk r b T j q kind)

private theorem measurable_serviceFramesBy (kind : ServiceKind) :
    Measurable (serviceFramesBy dep la c hk r T kind) :=
  measurable_const.mul (.tsum fun b => .tsum fun j => .tsum fun q =>
    measurable_servicePart dep la c r b j q kn kind (measurable_serviceMass dep la c hk r b T j q))

private theorem splitService (p : UnifiedSpace H R) :
    let byKind := serviceFramesBy dep la c hk r T
    averagedServiceFrames dep la c hk r T p =
      byKind .initial p + byKind .copy p + byKind .decode p := by
  intro byKind
  rw [averagedServiceFrames_eq]
  simp only [byKind,serviceFramesBy,← mul_add,← tsum_add]
  refine congrArg (_ * ·) (tsum_congr fun b => tsum_congr fun j => tsum_congr fun q => ?_)
  simp only [servicePart]
  cases serviceKind j q (decide (offered dep la c r b q kn p
    (b % (tightParamsOfDeployment dep la c kn).fecK))) <;> simp

end Block

section Deadlines
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (physicalDelay)
variable (p : UnifiedSpace H R)

/-- Minimum possible delivery-grid delay, including the hardware and
lookahead allowances used to set the sender deadline. This is not a
lower bound on the playback latency of a particular output sample. -/
def minimumGridDelay (kn : TightKnobs ℝ) (b : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  physicalDelay cfg (tightParamsOfDeployment dep la c kn) r (w.source.capture (b * cfg.capBlock))
    (Arrival.readyAt dep p r (w.source.handed b))

omit [Fintype H] in
theorem minimumGridDelay_le {b : ℕ} {level : ℝ}
    (h : receiptReady dep la c kn p r b level) :
    minimumGridDelay dep la c r p kn b ≤ level := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let k := b * (AlgConfig.ofDeployment dep).capBlock
  have hb : k ∈ w.source.block b := by
    unfold k
    rw [capBlock_eq, CaptureDevice.block, List.mem_range'_1]
    let B := dep.devBlockSize none
    change b * B ≤ b * B ∧ b * B < b * B + ((b+1)*B - b*B)
    rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right (dep.devBlockSize_pos none)⟩
  dsimp only [receiptReady, meetsGrid, blockReceipt] at h
  split at h
  · next hex =>
      rw [Option.any_some] at h
      have ha := (Arrival.held_after_ready dep p la r σ
        (unifiedTightSolution_carriesFrames dep la c kn) hb le_rfl (Nat.find_spec hex)).2
      have he : physicalDelay (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
          r (w.source.capture k) (σ.eventTime w la (Nat.find hex)) ≤ level :=
        of_decide_eq_true h
      exact le_trans (add_le_add_left (add_le_add_left
        (add_le_add_left (sub_le_sub_right ha _) _) _) _) he
  · contradiction

/-- Use the actual post-handover price even on blocks where it changes. -/
def deadlineBlocks (b : ℕ) : DeadlineCounts :=
  let level := physicalPrice dep la c hk p r b
  deadlineCounts (minimumGridDelay dep la c r p kn b) level
    (originalPath dep la c hk p r b) (receiptReady dep la c kn p r b level)

private theorem deadlineCounts_total (x level : ℝ) (packet : Original ℝ) (met : Bool)
    (h : met → x ≤ level) :
    let d := deadlineCounts x level packet met
    d.impossible + d.openLoss + d.openDelay = (!met).toNat := by
  cases met with
  | true =>
    have hlt : AlgScalar.lt level x = false := decide_eq_false (not_lt.mpr (h rfl))
    simp [deadlineCounts, hlt]
  | false =>
    cases packet <;> simp only [deadlineCounts] <;> split <;> rfl

private theorem deadlineBlocks_eq (B : Finset ℕ) {b : ℕ} (hb : b ∈ B) :
    let d := deadlineBlocks dep la c hk r p b
    d.impossible + d.openLoss + d.openDelay =
      (senderLate (handoverPrice dep la c hk p r B) (receiptReady dep la c kn p r) b).toNat := by
  let level := physicalPrice dep la c hk p r b
  have he : handoverPrice dep la c hk p r B b = some level := ite_eq_left hb
  dsimp only [deadlineBlocks, senderLate]
  rw [he, Option.any_some]
  exact deadlineCounts_total _ _ _ _ (minimumGridDelay_le dep la c r p)

/-- Signed request corrections convert nominal deadline misses back to
the schedule charge. A forced grid miss need not cost a playback sample. -/
def deadlineCharge : ℝ :=
  let B := handoversBefore dep p T
  let d := deadlineBlocks dep la c hk r p
  ((AlgConfig.ofDeployment dep).capBlock : ℝ) * (↑((∑ b ∈ B, (d b).impossible) +
    (∑ b ∈ B, (d b).openLoss) + (∑ b ∈ B, (d b).openDelay) : ℕ) : ℝ) +
    speakerAdjustment dep la c hk p r B (range (Nat.find (unifiedWorld_output_exists dep p T r)))

theorem deadlineCharge_eq :
    deadlineCharge dep la c hk r T p =
      ((∑ k ∈ range (Nat.find (unifiedWorld_output_exists dep p T r)),
        scheduledMaximum dep la c hk p r k : ℕ) : ℝ) := by
  rw [scheduled_sum dep la c hk p r (handoversBefore dep p T)]
  dsimp only [deadlineCharge]
  rw [← sum_add_distrib, ← sum_add_distrib, sum_congr rfl
    (fun _ hb => deadlineBlocks_eq dep la c hk r p (handoversBefore dep p T) hb)]

private theorem accrued_scheduled_eq_deadlines :
    (unifiedWorld dep p).accruedOutputs (fun r k => scheduledMaximum dep la c hk p r k) T =
      (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (deadlineCharge dep la c hk r T p) := by
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T)]
  simp only [deadlineCharge_eq, ENNReal.ofReal_natCast]
  simp only [Nat.cast_sum]

/-- Full-prior bound with the deadline misses split by physical feasibility.
The two remaining terms depend on the realized packet and repair history. -/
theorem unifiedTightSolution_longRun_missed_deadlines :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      longRun fun t => ∫⁻ p : UnifiedSpace H R,
        (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (deadlineCharge dep la c hk r t p) ∂unifiedMeasure := by
  refine (unifiedTightSolution_longRun_missed_scheduled dep la c hk).trans_eq ?_
  unfold inputRate
  exact congrArg longRun (funext fun t => lintegral_congr
    (accrued_scheduled_eq_deadlines dep la c hk t))

/-- The other five charges on the actual closed-loop playback. The
controller still makes every decision with all six weights. -/
def nonMissPrefix (kn : TightKnobs ℝ) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la
  c.sync * w.accruedFrames (w.syncCost f) T
    + c.latency * w.accruedFrames (w.latencyCost f) T
    + c.tracking * w.accruedFrames (w.trackingCost f) T
    + c.roughness * w.accruedOutputs (w.roughnessCost f) T
    + c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (f r) k : ℝ≥0∞)) T

open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld
  measurable_accruedCost_of_world) in
private theorem measurable_nonMissPrefix (kn : TightKnobs ℝ) :
    Measurable (nonMissPrefix dep la c T · kn) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  simpa only [World.accruedCost, ENNReal.coe_zero, zero_mul, add_zero, nonMissPrefix] using
    (measurable_accruedCost_of_world (unifiedWorld_measurableWorld dep)
      (unifiedTightSolution_codedMeasurable dep la c kn) la {c with missed := 0} T)

/-- Joint prefix charge in the six original units. Keep the deadline
split and signed correction on the same path as all five other costs. -/
def schedulePrefix : ℝ≥0∞ :=
  nonMissPrefix dep la c T p kn +
    c.missed * ((R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (deadlineCharge dep la c hk r T p))

private theorem missed_le_scheduled :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T ≤
      w.accruedOutputs (fun r k => scheduledMaximum dep la c hk p r k) T := by
  intro w f
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T),
    World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T)]
  refine mul_le_mul_right (sum_le_sum fun r _ => sum_le_sum fun k _ => Nat.cast_le.mpr ?_) _
  refine (missedAt_block_bounds dep la c hk p r k).2.trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (outputService_le_scheduled dep la c hk p r k) _) _

theorem accruedCost_le_schedulePrefix :
    let w := unifiedWorld dep p
    w.accruedCost ((unifiedTightSolution dep la c kn).plays w la) c T ≤
      schedulePrefix dep la c hk T p := by
  intro w
  have hm := missed_le_scheduled dep la c hk T p
  dsimp only [World.accruedCost, schedulePrefix, nonMissPrefix]
  rw [← accrued_scheduled_eq_deadlines dep la c hk T p, add_right_comm]
  exact add_le_add le_rfl (mul_le_mul_right hm _)

/-- One expectation and one limsup, without summing worst-case rates
from different horizons. -/
def scheduleRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, schedulePrefix dep la c hk t p ∂unifiedMeasure

theorem unifiedTightSolution_avgExpectedCost_le_schedule :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      scheduleRate dep la c hk := by
  unfold CodedSolution.avgExpectedCost scheduleRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono (accruedCost_le_schedulePrefix dep la c hk t)) _)

/-- Unconditional comparison to any admissible transport at the same
speed and budget. The two bounds are still prior integrals. This does
not certify a finite numerical ratio or exclude silence. -/
theorem unifiedTightSolution_excess_le_schedule_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    scheduleRate dep la c hk - Arrival.arrivalFloor dep la c kn.speedBound :=
  tsub_le_tsub (unifiedTightSolution_avgExpectedCost_le_schedule dep la c hk)
    (Arrival.arrivalFloor_le_leastExpectedCost dep la τ c
      hk.speedBound_nonneg hk.speedBound_lt_one hτ)

/-- Charge the sender's delivery forecast, including the credit for retained
buffer, together with the other five costs on the same playback path. -/
def commitmentPrefix (lo hi N : ℕ) (j : ℕ → Fin R → ℕ) : ℝ≥0∞ :=
  nonMissPrefix dep la c T p kn +
    c.missed * commitmentOutputs dep la c hk T p lo hi N j

theorem schedulePrefix_le_commitmentPrefix (lo hi N : ℕ) (j : ℕ → Fin R → ℕ) :
    schedulePrefix dep la c hk T p ≤ commitmentPrefix dep la c hk T p lo hi N j := by
  unfold schedulePrefix commitmentPrefix
  rw [← accrued_scheduled_eq_deadlines dep la c hk T p]
  exact add_le_add le_rfl (mul_le_mul_right
    (scheduled_le_commitmentOutputs dep la c hk T p lo hi N j) _)

/-- Compare all six objectives in one prior integral. The cutoffs and grid
comparator can depend on the path. Forecast drift, actual requests and
non-miss costs still have to be integrated to obtain numerical bounds. -/
theorem unifiedTightSolution_excess_le_commitments_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (lo hi N : Time → UnifiedSpace H R → ℕ)
    (j : Time → UnifiedSpace H R → ℕ → Fin R → ℕ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => ∫⁻ q, commitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) (j t q) ∂unifiedMeasure) -
        Arrival.arrivalFloor dep la c kn.speedBound := by
  refine (unifiedTightSolution_excess_le_schedule_sub_arrival dep la c hk τ hτ).trans
    (tsub_le_tsub ?_ le_rfl)
  unfold scheduleRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun q =>
      schedulePrefix_le_commitmentPrefix dep la c hk t q (lo t q) (hi t q) (N t q) (j t q)) _)

/-- Remove only the negative initial targets. Stale synchronization, missing
references, and every other reason for silence remain charged. -/
def recurringCommitmentPrefix (lo hi N : ℕ) (j : ℕ → Fin R → ℕ) : ℝ≥0∞ :=
  nonMissPrefix dep la c T p kn + c.missed *
    (commitmentOutputs dep la c hk T p lo hi N j - startupOutputs dep la c hk T p)

/-- The same removal on the actual playback path. This is a decomposition
of the cost after running the controller, with its original weights. -/
def recurringPlaybackPrefix : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la
  nonMissPrefix dep la c T p kn + c.missed *
    (w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T - startupOutputs dep la c hk T p)

private theorem startup_le_missed :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    startupOutputs dep la c hk T p ≤ w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T := by
  intro w f
  unfold startupOutputs World.accruedOutputs
  refine mul_le_mul_right (sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split
  · refine Nat.cast_le.mpr ?_
    have hm := (missedAt_input_bounds dep la c hk p r k).1
    unfold startupAt
    split
    · rename_i hs
      rw [hs] at hm
      exact hm
    · exact Nat.zero_le _
  · exact le_rfl

theorem accruedCost_eq_startup_add :
    let w := unifiedWorld dep p
    w.accruedCost ((unifiedTightSolution dep la c kn).plays w la) c T =
      c.missed * startupOutputs dep la c hk T p + recurringPlaybackPrefix dep la c hk T p := by
  intro w
  dsimp only [World.accruedCost, recurringPlaybackPrefix, nonMissPrefix]
  rw [add_right_comm, add_left_comm (↑c.missed * startupOutputs dep la c hk T p),
    ← mul_add, add_tsub_cancel_of_le (startup_le_missed dep la c hk T p)]

theorem recurringPlayback_le_commitment (lo hi N : ℕ) (j : ℕ → Fin R → ℕ) :
    recurringPlaybackPrefix dep la c hk T p ≤
      recurringCommitmentPrefix dep la c hk T p lo hi N j := by
  exact add_le_add le_rfl (mul_le_mul_right (tsub_le_tsub
    ((missed_le_scheduled dep la c hk T p).trans
      (scheduled_le_commitmentOutputs dep la c hk T p lo hi N j)) le_rfl) _)

/-- Every startup debit was included, even for an arbitrary grid comparator. -/
theorem commitmentPrefix_eq_startup_add (lo hi N : ℕ) (j : ℕ → Fin R → ℕ) :
    commitmentPrefix dep la c hk T p lo hi N j =
      c.missed * startupOutputs dep la c hk T p +
        recurringCommitmentPrefix dep la c hk T p lo hi N j := by
  have h := (startup_le_missed dep la c hk T p).trans ((missed_le_scheduled dep la c hk T p).trans
    (scheduled_le_commitmentOutputs dep la c hk T p lo hi N j))
  unfold recurringCommitmentPrefix commitmentPrefix
  rw [add_left_comm, ← mul_add, add_tsub_cancel_of_le h]

private theorem drop_startup {A B : Time → UnifiedSpace H R → ℝ≥0∞}
    (he : ∀ t q, A t q = c.missed * startupOutputs dep la c hk t q + B t q) :
    (longRun fun t => ∫⁻ q, A t q ∂unifiedMeasure) =
      longRun fun t => ∫⁻ q, B t q ∂unifiedMeasure := by
  refine le_antisymm ?_ ?_
  · have hfin := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := c.missed))
      (startupAllowance_finite dep la c kn)
    have h := longRun_le_mul_add (A := fun t => ∫⁻ q, A t q ∂unifiedMeasure)
      (B := fun t => ∫⁻ q, B t q ∂unifiedMeasure) hfin 1 (fun t => by
        rw [ENNReal.coe_one, one_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          ← lintegral_add_left (f := fun q => ↑c.missed * startupAllowance dep la c kn q)
            (measurable_const.mul (measurable_startupAllowance dep la c kn))]
        refine lintegral_mono fun q => ?_
        rw [he]
        exact add_le_add (mul_le_mul_right (startupOutputs_le dep la c hk t q) _) le_rfl)
    rwa [ENNReal.coe_one, one_mul] at h
  · unfold longRun
    refine limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (lintegral_mono fun q => ?_) _)
    change B t q ≤ A t q
    rw [he]
    exact le_add_self

/-- Removing startup leaves the actual unconditional six-objective cost unchanged. -/
theorem unifiedTightSolution_avgExpectedCost_eq_recurring :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c =
      longRun fun t => ∫⁻ q, recurringPlaybackPrefix dep la c hk t q ∂unifiedMeasure :=
  drop_startup dep la c hk (accruedCost_eq_startup_add dep la c hk)

/-- The full-prior long-run charge is unchanged by dropping startup, including
when the other terms are infinite. Only the dominating count needs measurability. -/
theorem commitmentRate_eq_recurring
    (lo hi N : Time → UnifiedSpace H R → ℕ)
    (j : Time → UnifiedSpace H R → ℕ → Fin R → ℕ) :
    (longRun fun t => ∫⁻ q, commitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) (j t q) ∂unifiedMeasure) =
    (longRun fun t => ∫⁻ q, recurringCommitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) (j t q) ∂unifiedMeasure) := by
  exact drop_startup dep la c hk fun t q =>
    commitmentPrefix_eq_startup_add dep la c hk t q (lo t q) (hi t q) (N t q) (j t q)

/-- The unconditional six-cost comparison with the transient startup debit
removed. Its remaining rate and the arrival floor still require evaluation. -/
theorem unifiedTightSolution_excess_le_recurring_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (lo hi N : Time → UnifiedSpace H R → ℕ)
    (j : Time → UnifiedSpace H R → ℕ → Fin R → ℕ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => ∫⁻ q, recurringCommitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) (j t q) ∂unifiedMeasure) -
        Arrival.arrivalFloor dep la c kn.speedBound := by
  rw [unifiedTightSolution_avgExpectedCost_eq_recurring dep la c hk]
  refine tsub_le_tsub ?_ (Arrival.arrivalFloor_le_leastExpectedCost dep la τ c
    hk.speedBound_nonneg hk.speedBound_lt_one hτ)
  unfold longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun q =>
      recurringPlayback_le_commitment dep la c hk t q (lo t q) (hi t q) (N t q) (j t q)) _)

end Deadlines

section Playback
variable (p : UnifiedSpace H R)

/-- Debit every issued remote original. Local and unissued blocks
are charged only on a late receipt. Keep the signed difference between
the actual requests and one block per late handover. -/
def serviceDebit : ℝ :=
  let B := handoversBefore dep p T
  let price := handoverPrice dep la c hk p r B
  let ready := receiptReady dep la c kn p r
  ((AlgConfig.ofDeployment dep).capBlock : ℝ) * ((∑ b ∈ B,
    (remoteIssued dep la c hk r p b || senderLate price ready b).toNat : ℕ) : ℝ) +
    speakerAdjustment dep la c hk p r B (range (Nat.find (unifiedWorld_output_exists dep p T r)))

private theorem late_add_served_le (B : Finset ℕ) :
    let late := senderLate (handoverPrice dep la c hk p r B) (receiptReady dep la c kn p r)
    let sent := remoteIssued dep la c hk r p
    (∑ b ∈ B, (late b).toNat) + (∑ b ∈ B, (sent b &&
      (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat) ≤
      ∑ b ∈ B, (sent b || late b).toNat := by
  intro late sent
  rw [← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  cases hs : sent b
  · simp
  cases hw : (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome
  · simpa using Bool.toNat_le (late b)
  have he : handoverPrice dep la c hk p r B b = some (physicalPrice dep la c hk p r b) :=
    ite_eq_left hb
  have h := wireRepair_ready dep la c p r hk hw
  simp [late,senderLate,he,h]

/-- The signed adjustment cannot make the debit negative. A realized
credit is subtracted only when the receiver really has the block. -/
theorem scheduled_add_served_le :
    ((∑ k ∈ range (Nat.find (unifiedWorld_output_exists dep p T r)),
      scheduledMaximum dep la c hk p r k : ℕ) : ℝ) + (servedFrames dep la c hk r T p : ℝ) ≤
        serviceDebit dep la c hk r T p := by
  let B := handoversBefore dep p T
  rw [scheduled_sum dep la c hk p r B,add_right_comm,servedFrames,Nat.cast_mul,← mul_add,
    ← Nat.cast_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (late_add_served_le dep la c hk r p B)) (Nat.cast_nonneg _)) _

private theorem served_le :
    servedFrames dep la c hk r T p ≤
      (AlgConfig.ofDeployment dep).capBlock * ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ := by
  refine Nat.mul_le_mul_left _ (le_trans ?_ (handovers_card_le dep T p))
  simpa only [sum_const, smul_eq_mul, mul_one] using
    (sum_le_sum fun b (_ : b ∈ handoversBefore dep p T) =>
      Bool.toNat_le (remoteIssued dep la c hk r p b &&
        (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome))

end Playback

section Prior

/-- Subtract the expected timely service from the expected debit.
The first integral retains endpoint counts and other playback causes. -/
def serviceCharge : ℝ≥0∞ :=
  (∫⁻ p, roomMean (fun r p => ENNReal.ofReal (serviceDebit dep la c hk r T p)) p ∂unifiedMeasure) -
  (∫⁻ p, roomMean (fun r p => averagedServiceFrames dep la c hk r T p) p ∂unifiedMeasure)

/-- Full-prior recovery credit in frames per speaker up to time T. -/
def expectedServiceBy (kind : ServiceKind) : ℝ≥0∞ :=
  ∫⁻ p, roomMean (fun r => serviceFramesBy dep la c hk r T kind) p ∂unifiedMeasure

/-- Each credit reduces the same unconditional charge. Take the expectations
before subtracting. A failed transmission can still have positive mass. -/
theorem serviceCharge_eq :
    let credit := expectedServiceBy dep la c hk T
    serviceCharge dep la c hk T =
      (∫⁻ p, roomMean (fun r p => ENNReal.ofReal (serviceDebit dep la c hk r T p)) p
        ∂unifiedMeasure) - credit .initial - credit .copy - credit .decode := by
  intro credit
  have hm (k : ServiceKind) := fun r => measurable_serviceFramesBy dep la c hk r T k
  unfold serviceCharge
  rw [← tsub_add_eq_tsub_tsub,← tsub_add_eq_tsub_tsub]
  apply congrArg (_ - ·)
  simp only [credit,expectedServiceBy]
  rw [lintegral_mean (fun r => measurable_averagedServiceFrames dep la c hk r T),
    lintegral_mean (hm .initial),lintegral_mean (hm .copy),lintegral_mean (hm .decode),
    ← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun r _ => ?_)
  simp_rw [splitService dep la c hk r T]
  rw [lintegral_add_right _ (hm .decode r),lintegral_add_left (hm .initial r),add_assoc]

theorem playback_le_serviceCharge :
    (∫⁻ p, (unifiedWorld dep p).accruedOutputs
      (fun r k => scheduledMaximum dep la c hk p r k) T ∂unifiedMeasure) ≤
    serviceCharge dep la c hk T := by
  have he : (∫⁻ p, roomMean (fun r p => ↑(servedFrames dep la c hk r T p)) p ∂unifiedMeasure) =
      ∫⁻ p, roomMean (fun r p => averagedServiceFrames dep la c hk r T p) p ∂unifiedMeasure := by
    rw [lintegral_mean (fun r => measurable_servedFrames dep la c hk r T),
        lintegral_mean (fun r => measurable_averagedServiceFrames dep la c hk r T)]
    simp_rw [lintegral_servedFrames]
  rw [serviceCharge, ← he]
  apply ENNReal.le_sub_of_add_le_right (roomMean_finite (fun r p => served_le dep la c hk r T p))
  refine (le_lintegral_add _ _).trans (lintegral_mono fun p => ?_)
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T),
    roomMean, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (scheduled_add_served_le dep la c hk r T p))
  rw [← Nat.cast_add, ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_sum]

/-- Missed frames per speaker per second under the full UnifiedWorld
law. No performance or independence hypotheses. The right side still
depends on the controller's prices, prefix rank and request process. -/
theorem unifiedTightSolution_longRun_missed_service :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤ longRun (serviceCharge dep la c hk) := by
  refine (unifiedTightSolution_longRun_missed_scheduled dep la c hk).trans ?_
  unfold inputRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (playback_le_serviceCharge dep la c hk t) _)

/-- Price originals, copies and rank completions at their own send
times. Subtract their expectations before taking the common limsup
with the other five objectives. The debit includes the signed playback
adjustment, including local and unissued blocks. -/
def weightedServicePrefix : ℝ≥0∞ :=
  let credit := expectedServiceBy dep la c hk T
  let debit := ∫⁻ p, roomMean (fun r p => ENNReal.ofReal (serviceDebit dep la c hk r T p)) p
    ∂unifiedMeasure
  (∫⁻ p, nonMissPrefix dep la c T p kn ∂unifiedMeasure) +
    c.missed * (debit - credit .initial - credit .copy - credit .decode)

theorem schedulePrefix_le_weightedService :
    (∫⁻ p, schedulePrefix dep la c hk T p ∂unifiedMeasure) ≤
      weightedServicePrefix dep la c hk T := by
  unfold schedulePrefix weightedServicePrefix
  dsimp only
  rw [lintegral_add_left (measurable_nonMissPrefix dep la c T kn),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← serviceCharge_eq]
  simp_rw [← accrued_scheduled_eq_deadlines dep la c hk T]
  exact add_le_add le_rfl (mul_le_mul_right (playback_le_serviceCharge dep la c hk T) _)

/-- Full-prior comparison with separate expected delivery credits.
The expectations still depend on the adaptive send and playback histories. -/
theorem unifiedTightSolution_excess_le_service_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    longRun (weightedServicePrefix dep la c hk) - Arrival.arrivalFloor dep la c kn.speedBound := by
  refine (unifiedTightSolution_excess_le_schedule_sub_arrival dep la c hk τ hτ).trans
    (tsub_le_tsub ?_ le_rfl)
  unfold scheduleRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (schedulePrefix_le_weightedService dep la c hk t) _)

end Prior
end Unisono.Solutions.Tight
