-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.RequestBuffer

/-!
# From failed probe exchanges to missed output samples

A valid pong advances the sender's estimate timestamp even when
completed windows rotate. A timely reply in every open probe interval
controls the sender's actual RTT gate, and hence the header on a
timely audio packet. Charge an unconfirmed request to its own capture
frame. This avoids multiplying the probe failure probability by the
number of requests which reuse a clock record.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.RequestBuffer

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (states_succ_cases arrival_step)
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Supply Supply.Deadline

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [support : TimingSupport pop]
  [DecidableEq H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

section Steps

omit pop support [DecidableEq H] in
private theorem update_time (slope now a b d z : ℝ) (ps : PeerSyncState ℝ)
    {e : AlgEdgeEst ℝ} (he : (updatePeerSync kn slope now a b d z ps).2 = some e) :
    e.refTime = now := by
  unfold updatePeerSync at he
  dsimp only at he
  split at he
  · contradiction
  exact congrArg AlgEdgeEst.refTime (Option.some.inj he.symm)

omit pop support [DecidableEq H] in
private theorem update_valid (slope now a b d z : ℝ) (ps : PeerSyncState ℝ)
    (hl : 0 ≤ d-b) (hu : d-b ≤ kn.maxReplyLag) (ha : a ≤ z) (hz : z ≤ now)
    (hw : now-a ≤ 1/4 * kn.syncWin) (hn : minPongRtt (d-b) ≤ (b-a)+(z-d))
    (hc : (b-a)+(z-d) ≤ 2 * kn.maxLat) :
    ∃ e, (updatePeerSync kn slope now a b d z ps).2 = some e ∧ e.refTime = now := by
  unfold updatePeerSync
  dsimp only
  rw [ite_eq_right]
  · exact ⟨_,rfl,rfl⟩
  apply Bool.eq_false_iff.mp
  simp only [Bool.or_eq_false_iff]
  refine ⟨⟨⟨⟨⟨⟨decide_eq_false hl.not_gt,decide_eq_false hu.not_gt⟩,decide_eq_false ha.not_gt⟩,
    decide_eq_false hz.not_gt⟩,?_⟩,decide_eq_false hn.not_gt⟩,?_⟩
  · apply decide_eq_false
    apply not_lt.mpr
    change now-a ≤ ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) * kn.syncWin
    norm_num
    exact sub_le_iff_le_add.mp hw
  apply decide_eq_false
  apply not_lt.mpr
  change (b-a)+(z-d) ≤ ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * kn.maxLat
  norm_num
  exact hc

omit support in
private theorem pong_edges (q : AlgConfig H R ℝ) (params : DerivedParams ℝ)
    (x : AlgState H R ℝ) (peer : H) (now a b d z : ℝ) (frames : List ℕ) :
    (stepHost q params q.sender x ⟨now,.received peer (.pong a b d) frames z⟩).1.edges =
      match (updatePeerSync params.knobs params.syncSlopeCap now a b d z
        (assocGet x.peerSync peer PeerSyncState.empty)).2 with
      | none => x.edges
      | some e => setEdgeEst x.edges peer e := by
  dsimp only [stepHost,stepReceived]
  simp only [↓reduceIte]
  cases (updatePeerSync params.knobs params.syncSlopeCap now a b d z
    (assocGet x.peerSync peer PeerSyncState.empty)).2 <;> rfl

omit support in
private theorem edge_step (q : AlgConfig H R ℝ) (params : DerivedParams ℝ)
    (x : AlgState H R ℝ) (peer : H) (now : ℝ) (obs : AlgObs H R ℝ) :
    let y := (stepHost q params q.sender x ⟨now,obs⟩).1
    lookupEdge y.edges peer = lookupEdge x.edges peer ∨
      ∃ e, lookupEdge y.edges peer = some e ∧ e.refTime = now := by
  dsimp only
  cases obs with
  | handed | asked => exact .inl rfl
  | timer => simp only [stepHost,stepTimer,↓reduceIte,true_or]
  | received h msg frames stamp =>
    cases msg with
    | ping => dsimp only [stepHost,stepReceived]; split <;> exact .inl rfl
    | feedback =>
      left
      simp only [stepHost,stepReceived,↓reduceIte]
      rfl
    | audio | sync =>
      left
      simp only [stepHost,stepReceived,↓reduceIte,decide_true,Bool.true_or]
    | pong a b d =>
      rw [pong_edges]
      cases he : (updatePeerSync params.knobs params.syncSlopeCap now a b d stamp
          (assocGet x.peerSync h PeerSyncState.empty)).2 with
      | none => exact .inl rfl
      | some e =>
        by_cases hh : h = peer
        · subst h
          exact .inr ⟨e,lookupEdge_setEdgeEst_self ..,update_time _ _ _ _ _ _ _ he⟩
        exact .inl (lookupEdge_setEdgeEst_ne _ hh _)

end Steps

variable (p : UnifiedSpace H R) (r : Fin R)
local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "rs" => Clock.read (World.clock (W) dep.sender)
local notation "rh" => Clock.read (World.clock (W) (dep.host r))
local notation "ev" => CodedSolution.eventTime (S) (W) la
local notation "send" => senderAt dep la c kn (W)
local notation "edgeAt" n:max => lookupEdge (AlgState.edges (send n)) (dep.host r)

private theorem valid_edge {k : ℕ} {t a b d z : Time}
    (h : ValidPongAt dep la c kn p la (dep.host r) k t a b d z) :
    ∃ e, edgeAt (k+1) = some e ∧ e.refTime = rs t := by
  obtain ⟨i,m,he,hm,ho,hd,ht,hz,hc,_,_,_,_,hl,hu,ha,htz,hw,hn,hcap⟩ := h
  have hv := (arrival_step (S) (W) la he hm).2.1
  let x := send k
  obtain ⟨e,hu',hr⟩ := update_valid (kn := kn) (tp).syncSlopeCap (rs t) (rs a) (rh b)
    (rh d) (rs z) (assocGet x.peerSync (dep.host r) PeerSyncState.empty) hl hu ha htz hw hn hcap
  refine ⟨e,?_,hr⟩
  unfold senderAt tightHostStateAt
  rw [hv,hd,Function.update_self,List.map_append,List.map_singleton,runTightHost_concat]
  simp only [toAlgEvent,toAlgObs,ho,hc,hz,ht]
  change lookupEdge (stepHost cfg tp (cfg).sender x ⟨rs t,.received (dep.host r)
    (.pong (rs a) (rh b) (rh d)) _ (rs z)⟩).1.edges _ = _
  rw [pong_edges,show (tp).knobs = kn from rfl,hu']
  exact lookupEdge_setEdgeEst_self ..

private theorem edge_moves (n : ℕ) :
    edgeAt (n+1) = edgeAt n ∨ ∃ e, edgeAt (n+1) = some e ∧ e.refTime = rs (ev n) := by
  obtain ⟨h,obs,hv,_⟩ := states_succ_cases (S) (W) la n
  unfold senderAt tightHostStateAt
  rw [hv]
  by_cases hh : dep.sender = h
  · subst h
    rw [Function.update_self,List.map_append,List.map_singleton,runTightHost_concat]
    exact edge_step cfg tp (send n) (dep.host r) _ (toAlgObs obs)
  rw [Function.update_of_ne hh]
  exact .inl rfl

/-- Reordering can change the edge in use but cannot backdate its
reference time to before the arrival of a valid pong. -/
private theorem latest {k n : ℕ} {t a b d z : Time}
    (h : ValidPongAt dep la c kn p la (dep.host r) k t a b d z) (hkn : k < n) :
    ∃ e, edgeAt n = some e ∧ rs t ≤ e.refTime ∧ e.refTime ≤ rs (ev n) := by
  have hm : Monotone fun j => rs (ev j) :=
    ((W).clock dep.sender).strictMono.monotone.comp ((S).eventTime_mono (W) la)
  induction n, hkn using Nat.le_induction with
  | base =>
    obtain ⟨e,he,ht⟩ := valid_edge dep la c p r h
    exact ⟨e,he,ht.ge,ht.le.trans (h.eventTime_eq ▸ hm (Nat.le_succ k))⟩
  | succ n hn ih =>
    obtain ⟨e,he,hl,hu⟩ := ih
    have ht : rs (ev n) ≤ rs (ev (n+1)) := hm (Nat.le_succ n)
    rcases edge_moves dep la c p r n with hsame | ⟨e',he',ht'⟩
    · exact ⟨e,hsame.trans he,hl,hu.trans ht⟩
    exact ⟨e',he',(hl.trans hu).trans ht'.ge,ht'.le.trans ht⟩

section Admission

variable [Fintype H]
local notation "bStep" => handoverStep dep la c hk p
local notation "hand" b:max => CaptureDevice.handed (World.source (W)) b
local notation "now" b:max => rs (hand b)
local notation "SWin" => kn.syncWin

omit support [Fintype H] in
private theorem levels_after (q : AlgConfig H R ℝ) (params : DerivedParams ℝ)
    (x : AlgState H R ℝ) (hR : 0 < R) (t report : ℝ) (frames : List (ℕ × ℝ))
    (h : min params.knobs.maxReplyLag params.knobs.maxLat ≤ x.capCount * q.blockDur) :
    (stepHost q params q.sender x ⟨t,.handed frames report⟩).1.levels.isEmpty = false := by
  have hr : (R == 0) = false := beq_eq_false_iff_ne.mpr hR.ne'
  have hm (target : ℝ) : x.levels.isEmpty = true → handoverDecision q params x target = true := by
    intro he
    simp only [handoverDecision,he,↓reduceIte]
    exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true h))
  dsimp only [stepHost,stepHanded]
  simp only [decide_true,Bool.true_and]
  split
  · dsimp only [updateSenderLevels]
    split_ifs <;> first | rw [computeLevelList_isEmpty,hr] | exact Bool.eq_false_iff.mpr (by assumption)
  · next he => exact Bool.eq_false_iff.mpr (mt (hm _) he)

private theorem header_state (hR : 0 < R) (b : ℕ) (h : min kn.maxReplyLag kn.maxLat ≤ b * (cfg).blockDur) :
    (send (bStep b+1)).levels.isEmpty = false ∧
    (send (bStep b+1)).edges = (send (bStep b)).edges := by
  have hc : (send (bStep b)).capCount = b := (freshAudioLogInv_run dep la c kn p la (bStep b)).1.trans
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).1
  unfold senderAt tightHostStateAt
  rw [handover_views dep la c hk p b,List.map_append,List.map_singleton,runTightHost_concat]
  refine ⟨levels_after cfg tp (send (bStep b)) hR _ _ _ ?_,rfl⟩
  rw [hc]
  exact h

/-- After an older reply, one window plus the recent probe interval
suffices for admission. Both admission tests use the same edge,
even if it was replaced after the last timely observation. -/
theorem ready_of_recent (b : ℕ) {d : ℝ} (had : ProbeGrid.admits cfg tp b d)
    (hold : ∃ x, ProbeGrid.observed dep la c kn p r x ∧ x.1 < now b - 3/2*SWin)
    (hs : ∀ l, now b - ProbeGrid.headerLookback tp ≤ l → l + ProbeGrid.probeWindow tp ≤ now b →
      (∀ x, ProbeGrid.observed dep la c kn p r x → x.1 < now b → x.1 ≤ l + ProbeGrid.replyLookback tp) →
      ProbeGrid.timely dep la c kn p r d l) :
    (header dep la c hk p r b).ready = true := by
  simp only [ProbeGrid.admits,Bool.and_eq_true] at had
  obtain ⟨⟨⟨hc,hw⟩,hf⟩,hd⟩ := had
  have hw' : ProbeGrid.probeWindow tp ≤ (tp).fenceAge := of_decide_eq_true hw
  have hl : now b - ProbeGrid.headerLookback tp ≤ now b - ProbeGrid.probeWindow tp := by
    change now b - (SWin + ProbeGrid.probeWindow tp) ≤ _
    linarith only [hk.syncWin_pos]
  have hwide : ProbeGrid.probeWindow tp ≤ 1/2 * kn.syncWin :=
    ProbeGrid.probeWindow_le_half tp hk.syncWin_pos
  have hlook : ProbeGrid.replyLookback tp = 1/2 * kn.syncWin + ProbeGrid.probeWindow tp := rfl
  obtain ⟨k,t,a,x,y,z,hv,h₁,h₂,_⟩ := ProbeGrid.witness dep la c p r
    (start := now b - ProbeGrid.probeWindow tp) le_rfl
    (b := now b) (sub_add_cancel _ _).le le_rfl
    (fun l hl' hu => hs l (hl.trans hl') hu
      (fun _ _ ht => by linarith only [ht,hl',hlook,hk.syncWin_pos]))
  have htime := (handover_facts dep la c hk p b).1
  have hlt : k < bStep b := hv.step_lt_of_read_lt (by rw [htime]; exact h₂)
  obtain ⟨e,he,he₁,he₂⟩ := latest dep la c p r hv hlt
  rw [htime] at he₂
  have hlast : now b - e.refTime ≤ ProbeGrid.probeWindow tp := by linarith only [h₁,he₁]
  have hage := hlast.trans hw'
  have hstart : now b - ProbeGrid.headerLookback tp ≤ e.refTime - ProbeGrid.replyLookback tp := by
    change now b - (SWin + ProbeGrid.probeWindow tp) ≤ _
    linarith only [hlast,hwide,hlook]
  obtain ⟨u,hu,hu'⟩ := hold
  have hhalf : now b - e.refTime ≤ 1/2 * SWin :=
    hlast.trans (ProbeGrid.probeWindow_le_half tp hk.syncWin_pos)
  have hcov := (tightSyncWinInv_run dep la c hk p la (bStep b)).edges_cov _ _ he
  have hr := ProbeGrid.edgeRadius_le_of_timely dep la c hk p r hcov he₂ hage
    (le_of_lt (of_decide_eq_true hd)) (of_decide_eq_true hf) le_rfl
    ⟨u,hu,by linarith only [hu',hhalf]⟩ (by
      intro l hl' hu''
      refine hs l (hstart.trans hl') hu'' ?_
      rintro v ⟨k',t',_,_,_,_,hv',hx,_⟩ ht
      rw [hx] at ht ⊢
      have hlt' : k' < bStep b := hv'.step_lt_of_read_lt (by rw [htime]; exact ht)
      obtain ⟨e',he',hle,_⟩ := latest dep la c p r hv' hlt'
      rw [he] at he'
      cases Option.some.inj he'
      linarith only [hle,hl'])
  obtain ⟨hs₁,hs₂⟩ := header_state dep la c hk p (Nat.zero_lt_of_lt r.isLt) b (of_decide_eq_true hc)
  unfold header syncInfoFor
  dsimp only
  rw [hs₂,he]
  simp only [Bool.and_eq_true,hs₁,Bool.not_false, and_true]
  exact ⟨decide_eq_true hage,decide_eq_true hr⟩

/-- The replay includes a probe interval before the startup cutoff
because the fence covers that interval at admission. -/
theorem ready_of_timely (b : ℕ) {d : ℝ} (had : ProbeGrid.admits cfg tp b d)
    (hs : ProbeGrid.timelyThroughout dep la c kn p r (now b) d) :
    (header dep la c hk p r b).ready = true := by
  have hw : ProbeGrid.probeWindow tp ≤ (tp).fenceAge := by
    simp only [ProbeGrid.admits,Bool.and_eq_true] at had
    exact of_decide_eq_true had.1.1.2
  refine ready_of_recent dep la c hk p r b had ?_ ?_
  · have h : now b - ProbeGrid.span tp + ProbeGrid.probeWindow tp ≤ now b - 3/2*SWin := by
      rw [ProbeGrid.span_eq]
      change now b - (3/2 * SWin + (tp).fenceAge) + _ ≤ _
      linarith only [hw]
    obtain ⟨x,hx,_,hu,_⟩ := hs _ le_rfl (h.trans (by linarith only [hk.syncWin_pos]))
    exact ⟨x,hx,hu.trans_le h⟩
  · intro l hl hu _
    have h : ProbeGrid.headerLookback tp ≤ ProbeGrid.span tp :=
      ProbeGrid.headerLookback_le_span tp hk.syncWin_pos hw
    exact hs l ((sub_le_sub_left h _).trans hl) hu

/-- Native replay uses precisely this price on the recorded finite
list. Dropping a valid observation can only lose the certificate. -/
theorem ready_of_replay (b : ℕ) (xs : List (ℝ × ℝ))
    (hv : ∀ x ∈ xs, ProbeGrid.observed dep la c kn p r x)
    (h : ProbeGrid.admits cfg tp b (ProbeGrid.allowance tp (now b) xs)) :
    (header dep la c hk p r b).ready = true :=
  ready_of_timely dep la c hk p r b h (ProbeGrid.timely_of_cells dep la c hk p r
    (ProbeGrid.short_of_allowance dep la c p r (now b) xs hv
      (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)))

end Admission

section Transfer
variable [Fintype H] (τ : ℝ) (start : ℕ) (δ : ℝ)
local notation "B" => dep.devBlockSize none
local notation "E" => Real.exp maxClockLogRate
local notation "A" => tightSyncAgeCap dep la c r kn
local notation "hard" => tightSpeakerHardLatencyCap dep r kn
local notation "hand" b:max => CaptureDevice.handed (World.source (W)) b
local notation "cap" n:max => CaptureDevice.capture (World.source (W)) n
local notation "dev" => World.speaker (W) r
local notation "K" => speakerSampleCount dep p r
local notation "atB" => boundary dep p r τ
local notation "price" => ProbeGrid.exchangePrice tp δ
local notation "fault" => ProbeGrid.admissionFault dep la c kn r start δ τ p

variable (kn) in
/-- Sizing checks only. The last check embeds all possible handover
times for a timely original into the same probe search as the timing
bound. No assertion here concerns the success of a probe or a command. -/
def ProbeContract : Prop :=
  dep.host r ≠ dep.sender →
    ProbeGrid.admits cfg tp start price ∧ syncAge cfg tp r τ 0 ≤ kn.syncWin ∧
      ProbeGrid.handoverDelay cfg τ ≤ E * hard + A

omit pop support [Fintype H] [DecidableEq H] in
private theorem admits_later {b : ℕ} (hb : start ≤ b)
    (ha : ProbeGrid.admits cfg tp start price) : ProbeGrid.admits cfg tp b price := by
  simp only [ProbeGrid.admits,Bool.and_eq_true] at ha ⊢
  obtain ⟨⟨⟨hc,hw⟩,hf⟩,hd⟩ := ha
  have hm : (start : ℝ) * (cfg).blockDur ≤ b * (cfg).blockDur :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
  exact ⟨⟨⟨decide_eq_true ((of_decide_eq_true hc).trans hm),hw⟩,hf⟩,hd⟩

private theorem hand_span {b n : ℕ} (hl : b*B ≤ n) (hu : n < (b+1)*B)
    (ht : originalBy dep la c hk r τ p b) :
    cap n ≤ hand b ∧ hand b - cap n ≤ E * (cfg).blockDur + supplyDeadline dep.rate B 0 τ := by
  let i := (b+1)*B-1
  have hi : n ≤ i := Nat.le_sub_one_of_lt hu
  have hs := (Tight.unifiedWorld_capture_sub_bounds dep p hi).2
  have he : (i : ℝ) - n ≤ B := by
    rw [sub_le_iff_le_add]
    have h : i ≤ B + n := by unfold i; rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast h
  have htime := hs.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right he dep.rate_pos.le) (Real.exp_pos _).le)
  refine ⟨((W).source.capture_strictMono.monotone hi).trans ((W).source.handed_after b),?_⟩
  have ht' := ht.2.1
  rw [cutoff,supplyDeadline,maxClockLogRateK_eq] at ht'
  rw [AlgConfig.blockDur,capBlock_eq,supplyDeadline,maxClockLogRateK_eq]
  let gap := Real.exp (-maxClockLogRate) * ((B : ℝ) / dep.rate)
  change hand b ≤ cap i + gap + τ at ht'
  change hand b - cap n ≤ E * ((B : ℝ) / dep.rate) + (0 + gap + τ)
  linarith only [htime,ht']

omit pop support [Fintype H] [DecidableEq H] in
include hk in
/-- The age test already pays for the entire delay to handover,
including the wait to the end of the capture block. -/
private theorem handover_le_age :
    ProbeGrid.handoverDelay cfg τ ≤ syncAge cfg tp r τ 0 := by
  rw [ProbeGrid.handoverDelay,syncAge,lag,AlgConfig.blockDur,capBlock_eq,maxClockLogRateK_eq]
  change E * (E * ((B : ℝ) / dep.rate) + supplyDeadline dep.rate B 0 τ) ≤
    E * (supplyDeadline dep.rate B 0 τ + E * (dep.speakerLead r + (cfg).outBlockDur r) +
      E * (((((0+1)*B+1 : ℕ) : ℝ) / dep.rate) + kn.syncUpdatePeriod))
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [add_comm (E * _)]
  refine add_le_add (le_add_of_nonneg_right ?_) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  · exact mul_nonneg (Real.exp_pos _).le (add_nonneg (dep.speakerLead_pos r).le
      (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le))
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) dep.rate_pos.le).trans
      (le_add_of_nonneg_right hk.syncUpdatePeriod_pos.le)

/-- Every frame in an unconfirmed timely block lies in the probe
failure set. We will use a different such frame for every selected slot. -/
private theorem fault_of_unconfirmed (hc : ProbeContract dep la c kn r τ start δ)
    {b n : ℕ} (hl : b*B ≤ n) (hu : n < (b+1)*B)
    (ht : originalBy dep la c hk r τ p b) (hn : ¬ confirmed dep la c hk p r τ b) :
    fault n = 1 := by
  have hr : dep.host r ≠ dep.sender := fun h => hn (Or.inl h)
  obtain ⟨ha,hw,hm⟩ := hc hr
  unfold ProbeGrid.admissionFault
  refine ite_eq_left ⟨hr,or_iff_not_imp_left.mpr fun hstart => ?_⟩
  by_contra hs
  have hb : start ≤ b := le_of_not_gt fun h =>
    hstart (hu.trans_le (Nat.mul_le_mul_right B h))
  have hready := admits_later dep la c start δ hb ha
  obtain ⟨hc₁,hc₂⟩ := hand_span dep la c hk p r τ hl hu ht
  have hlo := ((W).clock dep.sender).strictMono.monotone hc₁
  have hhand : ((W).clock dep.sender).read (hand b) - ((W).clock dep.sender).read (cap n) ≤
      ProbeGrid.handoverDelay cfg τ := by
    rw [ProbeGrid.handoverDelay,maxClockLogRateK_eq,capBlock_eq]
    exact (unifiedWorld_clock_sub_bounds dep p dep.sender hc₁).2.trans
      (mul_le_mul_of_nonneg_left hc₂ (Real.exp_pos _).le)
  have hhi := hhand.trans hm
  have hwin := hhand.trans ((handover_le_age dep la c hk r τ).trans hw)
  have hnA : 0 ≤ A := by
    have hf := tightParams_fenceAge_pos dep la c hk
    have hrt := tightParams_pongRttCap_pos dep la c hk
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le
      (add_nonneg (add_nonneg (add_nonneg (dep.speakerLead_pos r).le
        (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)) hf.le) hrt.le)) hf.le
  have hnE := mul_nonneg (Real.exp_pos maxClockLogRate).le
    (div_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le)
  have hist : ∀ l, rs (hand b) - ProbeGrid.headerLookback tp ≤ l →
      l + ProbeGrid.probeWindow tp ≤ rs (hand b) →
      (∀ x, ProbeGrid.observed dep la c kn p r x → x.1 < rs (hand b) → x.1 ≤ l + ProbeGrid.replyLookback tp) →
      ProbeGrid.timely dep la c kn p r price l := by
    intro l hl' hu' last
    simp only [ProbeGrid.admits,Bool.and_eq_true] at hready
    have hq : ProbeGrid.headerLookback tp ≤ ProbeGrid.span tp :=
      ProbeGrid.headerLookback_le_span tp hk.syncWin_pos (of_decide_eq_true hready.1.1.2)
    have hleft := (sub_le_sub hlo hq).trans hl'
    by_contra hfail
    have hh : rs (hand b) ≤ ProbeGrid.searchRight dep la c kn r (.handover τ) (rs (cap n)) :=
      le_min (by linarith only [hhi]) (sub_le_iff_le_add'.mp (le_min hwin hhand))
    refine hs (.inr ⟨l,max_le (max_le ?_ hleft) ((sub_le_sub_right hlo _).trans hl'),
      hu'.trans hh,hfail,hlo.trans hh,fun x hx ht => last x hx (ht.trans_le hlo)⟩)
    linarith only [hleft,hnA,hnE]
  refine hn (.inr ⟨b,le_rfl,ht,ready_of_recent dep la c hk p r b hready ?_ hist,
    by simpa only [Nat.sub_self] using hw⟩)
  by_contra hnew
  have hq : ProbeGrid.probeWindow tp ≤ ProbeGrid.headerLookback tp :=
    le_add_of_nonneg_left hk.syncWin_pos.le
  have hlook : ProbeGrid.replyLookback tp = 1/2 * kn.syncWin + ProbeGrid.probeWindow tp := rfl
  obtain ⟨x,hx,_,hu',_⟩ := hist _ (sub_le_sub_left hq _) (sub_add_cancel ..).le
    (fun x _ h => by linarith only [h,hlook,hk.syncWin_pos])
  rw [sub_add_cancel] at hu'
  refine hs (.inl ⟨⟨x,hx,hu'.trans_le (sub_le_iff_le_add'.mp hwin)⟩,?_⟩)
  rintro ⟨y,hy,hy'⟩
  exact hnew ⟨y,hy,hy'.trans_le (sub_le_sub_right hlo _)⟩

omit [Fintype H] in
private theorem frame_duration (i : ℕ) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (dep.rate * E) * ENNReal.ofReal (cap (i+1) - cap i) := by
  have h := (Tight.unifiedWorld_capture_sub_bounds dep p (Nat.le_succ i)).1
  rw [Nat.cast_add_one,add_sub_cancel_left] at h
  have hd := dep.rate_pos
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Real.exp_neg]
  field_simp
  exact le_rfl

/-- Map slot k to the frame at the same offset inside the capture
block. The block and offset recover k, including when the output
clock creates more than a block of requests in the interval. -/
private theorem witness_frame (hc : ProbeContract dep la c kn r τ start δ)
    {k : ℕ} {t : Time} (hk' : k < K t) (ho : ¬ callbackClosed (dev) k)
    (hs : selected dep la c hk p r τ k)
    (hn : ¬ confirmedAt dep la c hk p r τ k) :
    ∃ i, k = K (atB (i / B)) + i % B ∧ cap i < t ∧ fault i = 1 := by
  obtain ⟨b,hl,hu,hq,ht⟩ := hs
  have hb : K (atB b) ≤ k := Nat.find_min' (exists_out_ge dep p r _) hl
  have hj : k < K (atB b) + quota dep.rate B := of_decide_eq_true hq
  have hqB : quota dep.rate B ≤ B := Nat.min_le_left ..
  let j := k - K (atB b)
  have hj' : j < B := by unfold j; omega
  let i := B * b + j
  have hi : b*B ≤ i := by rw [Nat.mul_comm b]; exact Nat.le_add_right ..
  have hi' : i < (b+1)*B := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm b]
    exact Nat.add_lt_add_left hj' _
  refine ⟨i,?_,?_,fault_of_unconfirmed dep la c hk p r τ start δ hc hi hi' ht
    (fun h => hn ⟨b,hl,hu,h⟩)⟩
  · unfold i
    rw [Nat.mul_add_div (dep.devBlockSize_pos _),Nat.div_eq_of_lt hj',Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hj']
    exact (Nat.add_sub_of_le hb).symm
  have htime : (dev).out k < t := lt_of_not_ge (Nat.find_min (exists_out_ge dep p r _) hk')
  have hhand := (hand_span dep la c hk p r τ hi hi' ht).1
  have hcut := cutoff_before dep p r τ hl
  have hle : cutoff dep τ p b < t := hcut.trans
    ((lt_of_not_ge (fun h => ho (decide_eq_true h))).trans htime)
  exact (hhand.trans ht.2.1).trans_lt hle

local notation "fast" => ENNReal.ofReal (dep.rate * E)
local notation "U" => UnifiedSpace H R

private theorem unconfirmed_prefix (hc : ProbeContract dep la c kn r τ start δ) (t : Time) :
    (unconfirmed dep la c hk (fun _ => τ) t r p : ℝ≥0∞) ≤
      fast * (W).accruedFrames fault t := by
  let slots := (range (K t)).filter fun k => ¬ callbackClosed (dev) k ∧
    selected dep la c hk p r τ k ∧ ¬ confirmedAt dep la c hk p r τ k
  have hw (k : ℕ) (h : k ∈ slots) : ∃ i, k = K (atB (i / B)) + i % B ∧ cap i < t ∧ fault i = 1 :=
    witness_frame dep la c hk p r τ start δ hc (mem_range.mp (mem_filter.mp h).1)
      (mem_filter.mp h).2.1 (mem_filter.mp h).2.2.1 (mem_filter.mp h).2.2.2
  choose! f hf using hw
  have hi : Set.InjOn f (slots : Set ℕ) := by
    intro k hk' j hj he
    exact (hf k hk').1.trans (by rw [he]; exact (hf j hj).1.symm)
  rw [World.accruedFrames,← ENNReal.tsum_mul_left]
  refine le_trans ?_ (sum_le_tsum (slots.image f))
  rw [sum_image hi,unconfirmed,← sum_filter,Nat.cast_sum]
  refine sum_le_sum fun k h => ?_
  rw [ite_eq_left (hf k h).2.1,(hf k h).2.2,one_mul,Nat.cast_one]
  exact frame_duration dep p _

end Transfer

section Rates
variable [Fintype H] (τs : Fin R → ℝ) (start : ℕ) (δ : Fin R → ℝ)
local notation "U" => UnifiedSpace H R
local notation "fast" => ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
local notation "faults" => (fun j => ProbeGrid.admissionFault dep la c kn j start (δ j) (τs j))
local notation "noHeader" => unconfirmed dep la c hk τs
local notation "avg" => (R : ℝ≥0∞)⁻¹

omit pop support [DecidableEq H] [Fintype H] in
private theorem accrue_mean (w : World H R) (g : Fin R → ℕ → ℝ≥0∞) (t : Time) :
    avg * ∑ j, w.accruedFrames (g j) t =
      w.accruedFrames (fun n => avg * ∑ j, g j n) t := by
  have hs (s : Finset (Fin R)) :
      ∑ j ∈ s, w.accruedFrames (g j) t = w.accruedFrames (fun n => ∑ j ∈ s, g j n) t := by
    induction s using Finset.induction_on with
    | empty => simp [World.accruedFrames]
    | @insert j s hj ih =>
      simp only [sum_insert hj,ih]
      simpa only [one_mul] using
        w.accruedFrames_weighted 1 1 (g j) (fun n => ∑ j ∈ s, g j n) t
  rw [hs]
  simpa only [zero_mul,add_zero] using
    w.accruedFrames_weighted avg 0 (fun n => ∑ j, g j n) (fun _ => 0) t

variable (hc : ∀ j, ProbeContract dep la c kn j (τs j) start (δ j))
include hc

private theorem room_fault (skip : Fin R → U → Prop) (t : Time) (ω : U) :
    roomMean (fun j ω => ((if skip j ω then 0 else noHeader t j ω : ℕ) : ℝ≥0∞)) ω ≤
      fast * (unifiedWorld dep ω).accruedFrames
        (fun n => avg * ∑ j, if skip j ω then 0 else faults j ω n) t := by
  change avg * ∑ j, ((if skip j ω then 0 else noHeader t j ω : ℕ) : ℝ≥0∞) ≤ _
  rw [← accrue_mean (unifiedWorld dep ω) (fun j n => if skip j ω then 0 else faults j ω n),
    mul_left_comm fast,mul_sum _ _ fast]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) zero_le
  by_cases h : skip j ω
  · rw [ite_eq_left h,Nat.cast_zero]
    exact zero_le
  simp only [ite_eq_right h]
  exact unconfirmed_prefix dep la c hk ω j (τs j) start (δ j) (hc j) t

private theorem unconfirmed_le_outage (hR : 0 < R) (hf : ∀ j, ProbeGrid.Fits tp (δ j))
    (skip : Fin R → U → Prop) :
    longRun (fun t => Erasure.expectedCount
      (fun j ω => if skip j ω then 0 else noHeader t j ω)) ≤
    fast * ProbeGrid.frameRate dep
      (fun j ω n => if skip j ω then 0 else
        ProbeGrid.admissionOutage dep la c kn j (δ j) ω n (.handover (τs j))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ProbeGrid.admissionFault_rate dep la c hk hR start τs hf skip) zero_le)
  unfold ProbeGrid.frameRate ProbeGrid.totalRate
  refine le_trans ?_ (longRun_const_mul_le ENNReal.ofReal_ne_top _)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (room_fault dep la c hk τs start δ hc skip t)

/-- The unresolved rate concerns delivery of probes only. No estimate,
header bit or playback success appears in the charge. -/
def probeDebit (kn : TightKnobs ℝ) :=
  fast * ProbeGrid.frameRate dep (fun j ω n =>
    ProbeGrid.admissionOutage dep la c kn j (δ j) ω n (.handover (τs j)))

/-- Bound the cost of a missing clock over the complete prior by the
rate of probe outages. -/
theorem unconfirmedRate_le (hR : 0 < R) (hf : ∀ j, ProbeGrid.Fits tp (δ j)) :
    unconfirmedRate dep la c hk τs ≤ probeDebit dep la c τs δ kn := by
  simpa only [ite_false,unconfirmedRate,probeDebit] using
    unconfirmed_le_outage dep la c hk τs start δ hc hR hf (fun _ _ => False)

variable (cuts : Fin R → Transit.Gates ℝ)

/-- Charge stale requests only on paths where the wire bound has
not already paid the full quota. -/
def exposedDebit (kn : TightKnobs ℝ) :=
  fast * ProbeGrid.frameRate dep (fun j ω n => if ProbeGrid.covered dep j (cuts j).longest ω
    then 0 else ProbeGrid.admissionOutage dep la c kn j (δ j) ω n (.handover (τs j)))

theorem exposedRate_le (hR : 0 < R) (hf : ∀ j, ProbeGrid.Fits tp (δ j)) :
    longRun (fun t => Erasure.expectedCount (exposed dep la c hk τs cuts t)) ≤
      exposedDebit dep la c τs δ cuts kn := by
  refine le_trans ?_ (unconfirmed_le_outage dep la c hk τs start δ hc hR hf
    (fun j ω => ProbeGrid.covered dep j (cuts j).longest ω))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  refine Erasure.count_mono fun j ω => ?_
  unfold exposed
  split
  · exact le_rfl
  exact stale_le_unconfirmed dep la c hk τs t j ω

end Rates

end Unisono.Solutions.Tight.Bellman.RequestBuffer
