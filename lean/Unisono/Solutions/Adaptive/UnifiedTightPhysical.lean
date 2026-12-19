/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightDemand
public import Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
public import Unisono.Solutions.Adaptive.CodedRunMessages
import Unisono.Solutions.Adaptive.SenderHolds
import Unisono.Solutions.Adaptive.UnifiedTightSyncLive

/-!
# Physical packet failures and recovery at sender deadlines

Calculate the original packet's ordinal before consulting the channel.
Credit another copy of the block or a full group of distinct symbols
using their own send times, channel draws and receiver pauses. No
assumption of independent losses or successful decoding is needed.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory Filter Finset
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (sendsAt numberAt message_arrives block_held_of_arrivals
  codedState_blockFrames_subset_held_of_arrival fecGroup codedSendOf countTo countTo_eq_countP
  handed_frames_held handle_views_eq)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel

variable {H : Type} {R : ℕ} [DecidableEq H]

section Symbols
variable (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (p : UnifiedSpace H R) (r : Fin R)

/-- A sender-side witness. All indices refer to actual sends, and the
transport must authorize the symbol from frames the sender owns. -/
def timelySymbol (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R)
    (b : ℕ) (level : ℝ) (i : ℕ) : Prop :=
  let w := unifiedWorld dep p
  let σ := unifiedTightSolution dep la c kn
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let k := DerivedParams.fecKPos tp
  ∃ n l msg cs t,
    (sendsAt σ w la n dep.sender)[l]? = some (dep.host r,msg,cs) ∧
    CodedSend.authorize ((σ.states w la (n+1)).held dep.sender) cs =
      .fec (fecGroup k cfg.capBlock (b / k)) i ∧
    w.network.deliver dep.sender (dep.host r) (σ.eventTime w la n)
      (numberAt σ w la dep.sender (dep.host r) n l) = some t ∧
    physicalDelay cfg tp r (w.source.capture (b * cfg.capBlock)) t ≤ level

def wireRepair (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R)
    (b : ℕ) (level : ℝ) : Option Repair :=
  let tp := tightParamsOfDeployment dep la c kn
  repair (DerivedParams.fecKPos tp) tp.fecParities b
    (fun i => decide (timelySymbol dep la c kn p r b level i))

private theorem receipt_of_held {b n : ℕ} {level : ℝ}
    (hh : b * (AlgConfig.ofDeployment dep).capBlock ∈
      ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la (n+1)).held (dep.host r))
    (ht : physicalDelay (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
      ((unifiedWorld dep p).source.capture (b * (AlgConfig.ofDeployment dep).capBlock))
      ((unifiedTightSolution dep la c kn).eventTime (unifiedWorld dep p) la n) ≤ level) :
    receiptReady dep la c kn p r b level := by
  let w := unifiedWorld dep p
  let σ := unifiedTightSolution dep la c kn
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  have he : ∃ m, b * cfg.capBlock ∈ (σ.states w la (m+1)).held (dep.host r) := ⟨n,hh⟩
  have hle := σ.eventTime_mono w la (Nat.find_min' he hh)
  let x := w.source.capture (b * cfg.capBlock)
  have hm (a d : ℝ) (h : a ≤ d) : physicalDelay cfg tp r x a ≤ physicalDelay cfg tp r x d :=
    add_le_add_left (add_le_add_left (add_le_add_left (sub_le_sub_right h _) _) _) _
  dsimp only [receiptReady, meetsGrid, blockReceipt]
  rw [dite_eq_left he, Option.any_some]
  exact decide_eq_true ((hm _ _ hle).trans ht)

variable [Fintype H] (hk : TightKnobsValid kn)

include hk in
private theorem symbol_event {b i : ℕ} {level : ℝ}
    (hi : timelySymbol dep la c kn p r b level i) :
    let w := unifiedWorld dep p
    let σ := unifiedTightSolution dep la c kn
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let k := DerivedParams.fecKPos tp
    ∃ n q m, earliest ((σ.states w la n).toState.key w)
        (σ.states w la n).toState.due = some (.arrival q) ∧
      (σ.states w la n).inFlight[q]? = some m ∧ m.destination = dep.host r ∧
      m.contents.2 = .fec (fecGroup k cfg.capBlock (b / k)) i ∧
      physicalDelay cfg tp r (w.source.capture (b * cfg.capBlock)) (σ.eventTime w la n) ≤ level := by
  intro w σ cfg tp k
  obtain ⟨n,l,msg,cs,t,hs,ha,hd,ht⟩ := hi
  obtain ⟨j,q,m,_,he,hq,hj,_,hm,hc⟩ := message_arrives σ w la
    (unifiedTightSolution_nonZeno dep la c hk.syncUpdatePeriod_pos p la) hs hd
  exact ⟨j,q,m,he,hq,hm,by rw [hc]; exact ha,by rw [hj]; exact ht⟩

include hk in
private theorem copy_ready {b : ℕ} {level : ℝ}
    (hi : timelySymbol dep la c kn p r b level
      (b % (DerivedParams.fecKPos (tightParamsOfDeployment dep la c kn) : ℕ))) :
    receiptReady dep la c kn p r b level := by
  obtain ⟨n,q,m,he,hq,hd,hc,ht⟩ := symbol_event dep la c p r hk hi
  have h := codedState_blockFrames_subset_held_of_arrival (unifiedTightSolution dep la c kn)
    (unifiedWorld dep p) la (DerivedParams.fecKPos (tightParamsOfDeployment dep la c kn))
    (AlgConfig.ofDeployment dep).capBlock b n q m _ he hq hc (.inl rfl) le_rfl
  rw [hd] at h
  refine receipt_of_held dep la c p r (h (mem_Ico.mpr ⟨le_rfl,?_⟩)) ht
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by rw [capBlock_eq]; exact dep.devBlockSize_pos none)

include hk in
private theorem decode_ready {b : ℕ} {level : ℝ} (S : Finset ℕ)
    (hS : (DerivedParams.fecKPos (tightParamsOfDeployment dep la c kn) : ℕ) ≤ S.card)
    (hs : ∀ i ∈ S, timelySymbol dep la c kn p r b level i) :
    receiptReady dep la c kn p r b level := by
  have ha := fun i hi => symbol_event dep la c p r hk (hs i hi)
  have : Nonempty (InFlight H (AlgMsg H R ℝ × CodedSend)) := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (PNat.pos _) hS)
    obtain ⟨_,_,m,_⟩ := ha i hi
    exact ⟨m⟩
  choose! n q m he hq hd hc ht using ha
  obtain ⟨i,hi,hh⟩ := block_held_of_arrivals (unifiedTightSolution dep la c kn)
    (unifiedWorld dep p) la (DerivedParams.fecKPos (tightParamsOfDeployment dep la c kn))
    (AlgConfig.ofDeployment dep).capBlock b hS he hq hd hc
  refine receipt_of_held dep la c p r (hh (mem_Ico.mpr ⟨le_rfl,?_⟩)) (ht i hi)
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by rw [capBlock_eq]; exact dep.devBlockSize_pos none)

include hk in
/-- A timely systematic copy or sufficiently many distinct group symbols
force a timely receipt, including when several arrivals tie. -/
theorem wireRepair_ready {b : ℕ} {level : ℝ}
    (h : (wireRepair dep la c kn p r b level).isSome) :
    receiptReady dep la c kn p r b level := by
  unfold wireRepair repair at h
  dsimp only at h
  split at h
  · exact copy_ready dep la c p r hk (of_decide_eq_true (by assumption))
  split at h
  next hd =>
    let tp := tightParamsOfDeployment dep la c kn
    let ids := (List.range ((DerivedParams.fecKPos tp : ℕ) + tp.fecParities)).filter
      (fun i => decide (timelySymbol dep la c kn p r b level i))
    apply decode_ready dep la c p r hk ids.toFinset
    · rwa [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    · intro i hi
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  · contradiction

end Symbols

section Link

open Unisono.Spec.GenerativeWorld (backlog)
open PathSample

/-- All four competing loss tests on the same packet draw. The channel
time uses the source's link to the deployment sender, as in UnifiedWorld. -/
def lossInputsAt (dep : Deployment H R) (p : UnifiedSpace H R) (i j : H)
    (s : Time) : LossInputs ℝ :=
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let lv := leaves θ ω i s
  let rel := released θ ω i j s
  let ct := channelTime θ ω dep i s
  let sb := backlog (mediumStorm θ ω i) lv
  let cb := backlog (channelStorm θ ω) ct
  ⟨decide (0 < backlog (outage θ ω i j) rel),
    decide ((0 < sb ∨ 0 < cb) ∧ 0 < backlog (stormLoss θ ω i j) lv),
    macFailProb θ i j rel ct sb cb ^ 5, dropProbAt θ i j rel, macFailProb θ i j rel ct 0 0 ^ 5⟩

def lossAtSend (dep : Deployment H R) (p : UnifiedSpace H R) (i j : H)
    (s : Time) (q : ℕ) : Option Loss :=
  (lossInputsAt dep p i j s).sample (p.2 (.pktMacU i j q)) (p.2 (.pktDropU i j q))

omit [DecidableEq H] in
private theorem packetLoss_none (a b c d : Bool) :
    packetLoss a b c d = none ↔ ¬(a ∨ c ∨ d ∨ b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem lossAtSend_none (dep : Deployment H R) (p : UnifiedSpace H R) (i j : H)
    (s : Time) (q : ℕ) :
    lossAtSend dep p i j s q = none ↔ ¬lost (extractHyper p.1) (extractDyn p.2) dep i j s q := by
  rw [lossAtSend, LossInputs.sample, packetLoss_none]
  have he (a b : ℝ) : AlgScalar.lt a b = true ↔ a < b := decide_eq_true_iff
  simp only [he, lossInputsAt, decide_eq_true_eq, lost]
  rfl

def channelPacket (dep : Deployment H R) (p : UnifiedSpace H R) (i j : H)
    (s : Time) (q : ℕ) : Original ℝ :=
  match lossAtSend dep p i j s q with
  | some why => .lost why
  | none => .delivered (reaches (extractHyper p.1) (extractDyn p.2) dep i j s q)
      (observed (extractHyper p.1) (extractDyn p.2) dep i j s q)

theorem channelPacket_delivered (dep : Deployment H R) (p : UnifiedSpace H R) (i j : H)
    (s : Time) (q : ℕ) {x t : Time} (h : channelPacket dep p i j s q = .delivered x t) :
    (unifiedWorld dep p).network.deliver i j s q = some t := by
  unfold channelPacket at h
  split at h
  · contradiction
  next he =>
    cases h
    change delivery (extractHyper p.1) (extractDyn p.2) dep i j s q = _
    exact ite_eq_right ((lossAtSend_none dep p i j s q).mp he)

end Link

section Handover

theorem systematicIndex_spec {Msg : Type} (dst : H) (sym : ℕ × ℕ) (start : ℕ)
    (sends : List (H × Msg × Option (ℕ × ℕ))) (code : Option (ℕ × ℕ) → CodedSend)
    {q : ℕ} (hq : systematicIndex dst sym start sends = some q) :
    let batch := sends.map fun s => (s.1,s.2.1,code s.2.2)
    ∃ l msg, batch[l]? = some (dst,msg,code (some sym)) ∧ start + countTo batch l dst = q := by
  induction sends generalizing start with
  | nil => contradiction
  | cons hd rest ih =>
    rcases hd with ⟨d,m,o⟩
    rw [systematicIndex] at hq
    by_cases hd : d = dst
    · subst d
      rw [ite_eq_left rfl] at hq
      by_cases ho : o = some sym
      · rw [ite_eq_left ho] at hq
        refine ⟨0,m,by simp [ho],by simpa [countTo] using hq⟩
      · rw [ite_eq_right ho] at hq
        obtain ⟨l,msg,hget,hq'⟩ := ih _ hq
        refine ⟨l+1,msg,hget,?_⟩
        simp only [List.map_cons, countTo_eq_countP, List.take_succ_cons, List.countP_cons,
          decide_true, ↓reduceIte] at hq' ⊢
        omega
    · rw [ite_eq_right hd] at hq
      obtain ⟨l,msg,hget,hq'⟩ := ih _ hq
      refine ⟨l+1,msg,hget,?_⟩
      simpa [countTo_eq_countP, List.countP_cons, hd] using hq'

private theorem index_some {Msg : Type} (dst : H) (sym : ℕ × ℕ) (start : ℕ)
    (sends : List (H × Msg × Option (ℕ × ℕ))) (msg : Msg)
    (h : (dst,msg,some sym) ∈ sends) : (systematicIndex dst sym start sends).isSome := by
  induction sends generalizing start with
  | nil => contradiction
  | cons hd rest ih =>
    rcases hd with ⟨d,m,o⟩
    rw [systematicIndex]
    rcases List.mem_cons.mp h with he | hr
    · cases he
      simp
    · split
      · split
        · rfl
        · exact ih _ hr
      · exact ih _ hr

variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)

def handoverStep (b : ℕ) :=
  Classical.choose (unifiedTightSolution_exists_handed_step dep la c hk p la b)

def handoverBatch (b : ℕ) :=
  let w := unifiedWorld dep p
  let st := senderAt dep la c kn w (handoverStep dep la c hk p b)
  let frames := (w.source.brings b).map fun m => (m,w.target m)
  let now := (w.clock dep.sender).read (w.source.handed b)
  (stepHost (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) dep.sender st
    ⟨now,.handed frames (w.source.reported b)⟩).2.sends

def originalIndex (b : ℕ) : Option ℕ :=
  let σ := unifiedTightSolution dep la c kn
  let n := handoverStep dep la c hk p b
  let start := (σ.states (unifiedWorld dep p) la n).sentCount dep.sender (dep.host r)
  let k := (tightParamsOfDeployment dep la c kn).fecK
  systematicIndex (dep.host r) (b / k,b % k) start (handoverBatch dep la c hk p b)

/-- At sufficient bandwidth, the fresh-audio gate charge is impossible.
The general bound below also covers deployments outside this region. -/
theorem originalIndex_of_budget (b : ℕ) (hb : tightFreshAudioBudgetOk dep la c kn)
    (hr : dep.host r ≠ dep.sender) (hkept : (unifiedWorld dep p).source.kept b) :
    (originalIndex dep la c hk p r b).isSome := by
  have hm : dep.host r ∈ (AlgConfig.ofDeployment dep).remotes :=
    List.mem_filter.mpr ⟨host_mem_algConfig_hosts dep r,decide_eq_true hr⟩
  have hn := Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)
  obtain ⟨_,_,_,hs⟩ := unifiedTightSolution_handed_audio_noDrop dep la c kn p la hb hn.1 hkept hm
  exact index_some _ _ _ _ _ hs

theorem handover_views (b : ℕ) :
    let σ := unifiedTightSolution dep la c kn
    let w := unifiedWorld dep p
    let n := handoverStep dep la c hk p b
    let obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
      .handed ((w.source.brings b).map fun m => (m,w.target m)) (w.source.reported b)
    (σ.states w la (n+1)).views dep.sender = (σ.states w la n).views dep.sender ++
        [⟨(w.clock dep.sender).read (w.source.handed b),obs⟩] := by
  intro σ w n obs
  have he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due =
      some (.handed b) :=
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).2
  rw [CodedSolution.states, CodedState.step, he]
  change ((σ.states w la n).handle σ w la dep.sender (w.source.handed b) obs).views _ = _
  rw [handle_views_eq, Function.update_self]

theorem handover_facts (b : ℕ) :
    let σ := unifiedTightSolution dep la c kn
    let w := unifiedWorld dep p
    let n := handoverStep dep la c hk p b
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    σ.eventTime w la n = w.source.handed b ∧
    (σ.states w la (n+1)).handedNext = b + 1 ∧
    sendsAt σ w la n dep.sender = (handoverBatch dep la c hk p b).map
      (fun s => (s.1,s.2.1,codedSendOf (DerivedParams.fecKPos tp) cfg.capBlock s.2.2)) := by
  intro σ w n cfg tp
  have he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due =
      some (.handed b) :=
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).2
  refine ⟨by rw [CodedSolution.eventTime,he]; rfl,?_,?_⟩
  · rw [CodedSolution.states, CodedState.step, he]
  · have hv := handover_views dep la c hk p b
    unfold sendsAt
    rw [hv, List.length_append, List.length_singleton, ite_eq_right (Nat.succ_ne_self _)]
    unfold σ
    rw [unifiedTightSolution_append]
    rfl

private theorem capture_held (b : ℕ) (hkept : (unifiedWorld dep p).source.kept b) :
    let bs := (AlgConfig.ofDeployment dep).capBlock
    let n := handoverStep dep la c hk p b
    Ico (b * bs) ((b+1) * bs) ⊆
      ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la (n+1)).held dep.sender := by
  intro bs n
  exact handed_frames_held (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la (bs := bs)
    (fun j => by unfold bs; rw [capBlock_eq]; rfl) (n+1) b
    (by rw [(handover_facts dep la c hk p b).2.1]; exact Nat.lt_succ_self _) hkept

private theorem original_timely (b q : ℕ) {t level : ℝ}
    (hkept : (unifiedWorld dep p).source.kept b)
    (hi : originalIndex dep la c hk p r b = some q)
    (ha : (unifiedWorld dep p).network.deliver dep.sender (dep.host r)
      ((unifiedWorld dep p).source.handed b) q = some t)
    (ht : physicalDelay (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
      ((unifiedWorld dep p).source.capture (b * (AlgConfig.ofDeployment dep).capBlock)) t ≤ level) :
    receiptReady dep la c kn p r b level := by
  let w := unifiedWorld dep p
  let σ := unifiedTightSolution dep la c kn
  let n := handoverStep dep la c hk p b
  let bs := (AlgConfig.ofDeployment dep).capBlock
  let tp := tightParamsOfDeployment dep la c kn
  let k := DerivedParams.fecKPos tp
  have hk' : (k : ℕ) = tp.fecK := max_eq_right (show 1 ≤ tp.fecK from le_max_left _ _)
  let sym := (b / (k : ℕ),b % (k : ℕ))
  have hi' : systematicIndex (dep.host r) sym ((σ.states w la n).sentCount dep.sender (dep.host r))
      (handoverBatch dep la c hk p b) = some q := by
    unfold sym
    rw [hk']
    exact hi
  obtain ⟨l,msg,hget,hnum⟩ := systematicIndex_spec _ _ _ _ (codedSendOf k bs) hi'
  obtain ⟨he,_,hs⟩ := handover_facts dep la c hk p b
  apply copy_ready dep la c p r hk
  refine ⟨n,l,msg,codedSendOf k bs (some sym),t,?_,?_,?_,ht⟩
  · rw [hs]
    exact hget
  · have hx : (fecGroup k bs (b / k)).needs (b % k) ⊆ (σ.states w la (n+1)).held dep.sender := by
      simp only [FecGroup.needs, fecGroup, Nat.mod_lt b k.pos, ↓reduceDIte]
      rw [Nat.div_add_mod' b k]
      exact capture_held dep la c hk p b hkept
    exact ite_eq_left hx
  · unfold numberAt
    rw [he, hs, hnum]
    exact ha

/-- The direct path of the original packet, including local capture and a
possible failure to emit under a constrained deployment budget. -/
def originalPath (b : ℕ) : Original ℝ :=
  let s := (unifiedWorld dep p).source.handed b
  if dep.host r = dep.sender then .delivered s s
  else match originalIndex dep la c hk p r b with
    | none => .unsent
    | some q => channelPacket dep p dep.sender (dep.host r) s q

def originalFailure (b : ℕ) (level : ℝ) : Option Failure :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  failure cfg (tightParamsOfDeployment dep la c kn) r (w.source.capture (b * cfg.capBlock))
    (w.source.handed b) level (w.source.kept b) (originalPath dep la c hk p r b)

private theorem original_ready (b : ℕ) (level : ℝ)
    (h : originalFailure dep la c hk p r b level = none) :
    receiptReady dep la c kn p r b level := by
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let timely (t : ℝ) := physicalDelay cfg tp r (w.source.capture (b * cfg.capBlock)) t ≤ level
  dsimp only [originalFailure, Adaptive.UnifiedTightPhysicalKernel.failure] at h
  split at h
  · contradiction
  next hc =>
    have hkept : w.source.kept b := by simpa using hc
    split at h
    · contradiction
    next hh =>
      simp at hh
      by_cases hr : dep.host r = dep.sender
      · have ht : timely (w.source.handed b) := of_decide_eq_true hh
        have hf := capture_held dep la c hk p b hkept
        have hx := hf (mem_Ico.mpr ⟨le_refl _, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
          (by rw [capBlock_eq]; exact dep.devBlockSize_pos none)⟩)
        apply receipt_of_held dep la c p r (n := handoverStep dep la c hk p b)
        · rw [hr]
          exact hx
        · rw [(handover_facts dep la c hk p b).1]
          exact ht
      simp only [originalPath, hr, ↓reduceIte] at h
      cases hi : originalIndex dep la c hk p r b with
      | none => simp [hi] at h
      | some q =>
        cases hp : channelPacket dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b) q with
        | lost why => simp only [hi,hp] at h; contradiction
        | unsent => simp only [hi,hp] at h; contradiction
        | delivered x t =>
          simp only [hi,hp] at h
          split at h
          next htime =>
            exact original_timely dep la c hk p r b q hkept hi
              (channelPacket_delivered dep p _ _ _ _ hp) (of_decide_eq_true htime)
          split at h <;> contradiction

end Handover

section Rank

/-- The only possible residual block loss occurs when no copy of its
symbol meets the deadline and missing data symbols outnumber the timely
parity symbols. Count indices, regardless of the number of attempts. -/
theorem repair_shortfall (k parity b : ℕ) (arrived : ℕ → Bool) :
    (repair k parity b arrived).isSome = false ↔
      ¬arrived (b % k) ∧ (∑ i ∈ range parity, (arrived (k+i)).toNat) <
        ∑ i ∈ range k, (!(arrived i)).toNat := by
  have hc (n : ℕ) : ((List.range n).filter arrived).length =
      ∑ i ∈ range n, (arrived i).toNat := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, sum_range_succ]
      cases he : arrived n <;> simp [he]
  have ht : (∑ i ∈ range k, (arrived i).toNat) +
      (∑ i ∈ range k, (!(arrived i)).toNat) = k := by
    rw [← sum_add_distrib]
    have he (i : ℕ) : (arrived i).toNat + (!(arrived i)).toNat = 1 := by
      cases arrived i <;> rfl
    simp only [he, sum_const, card_range, smul_eq_mul, mul_one]
  rw [repair, hc, sum_range_add]
  by_cases h : arrived (b % k)
  · simp [h]
  rw [ite_eq_right h, and_iff_right h]
  split
  · simp only [Option.isSome_some, Bool.true_eq_false, false_iff]
    omega
  · exact iff_of_true rfl (by omega)

end Rank

section Charges

variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)

/-- Test actual sends and channel outcomes directly. Receiver feedback
can influence later sends. Credit a repair only for a failed original. -/
def physicalLate (b : ℕ) (level : ℝ) : Bool :=
  (originalFailure dep la c hk p r b level).isSome &&
    !(wireRepair dep la c kn p r b level).isSome

theorem physicalLate_iff (b : ℕ) (level : ℝ) :
    let tp := tightParamsOfDeployment dep la c kn
    let k := (DerivedParams.fecKPos tp : ℕ)
    let timely := fun i => decide (timelySymbol dep la c kn p r b level i)
    physicalLate dep la c hk p r b level ↔
      (originalFailure dep la c hk p r b level).isSome ∧
      ¬timely (b % k) ∧ (∑ i ∈ range tp.fecParities, (timely (k+i)).toNat) <
        ∑ i ∈ range k, (!(timely i)).toNat := by
  intro tp k timely
  rw [physicalLate, Bool.and_eq_true, Bool.not_eq_true', ← repair_shortfall]
  rfl

theorem receipt_failure_le_physical (b : ℕ) (level : ℝ)
    (hm : ¬receiptReady dep la c kn p r b level) :
    physicalLate dep la c hk p r b level := by
  have ho := mt (original_ready dep la c hk p r b level) hm
  have hw := mt (wireRepair_ready dep la c p r hk (b := b) (level := level)) hm
  simp [physicalLate, Bool.eq_false_iff.mpr hw]
  cases he : originalFailure dep la c hk p r b level with
  | none => exact absurd he ho
  | some _ => rfl

/-- For an actual handover the price used in all three terms is the
command after that step, including any switch at that block. -/
def physicalPrice (b : ℕ) : ℝ :=
  let n := handoverStep dep la c hk p b
  storedGrid (tightParamsOfDeployment dep la c kn)
    (senderAt dep la c kn (unifiedWorld dep p) (n+1)) r

/-- Source block counts. An arriving copy takes precedence over an
also-decodable group. Losses and recoveries may be arbitrarily correlated. -/
theorem physical_count_balance (B : Finset ℕ) :
    let level := physicalPrice dep la c hk p r
    let failed := fun b => (originalFailure dep la c hk p r b (level b)).isSome
    let credit := fun b => if failed b then wireRepair dep la c kn p r b (level b) else none
    (∑ b ∈ B, (physicalLate dep la c hk p r b (level b)).toNat) +
      (∑ b ∈ B, (credit b == some .copy).toNat) +
      (∑ b ∈ B, (credit b == some .decode).toNat) =
      ∑ b ∈ B, (failed b).toNat := by
  intro level failed credit
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold credit
  change ((failed b) && !(wireRepair dep la c kn p r b (level b)).isSome).toNat + _ + _ = _
  cases failed b <;> cases wireRepair dep la c kn p r b (level b) with
    | none => rfl
    | some why => cases why <;> rfl

/-- Bound the nominal sender table directly by physical packet events. -/
theorem pricedTable_le_physical (B : Finset ℕ) :
    (∑ j ∈ range (max 1 kn.latGrid + 1), windowBadBlocks (pricedTable dep la c hk p r B j) j) ≤
      ∑ b ∈ B, (physicalLate dep la c hk p r b (physicalPrice dep la c hk p r b)).toNat := by
  rw [← senderLate_eq_badBlocks]
  refine sum_le_sum fun b hb => ?_
  have he : handoverPrice dep la c hk p r B b = some (physicalPrice dep la c hk p r b) :=
    ite_eq_left hb
  simp only [senderLate, he, Option.any_some]
  by_cases hm : receiptReady dep la c kn p r b (physicalPrice dep la c hk p r b)
  · rw [hm]; exact Nat.zero_le _
  · rw [receipt_failure_le_physical dep la c hk p r _ _ hm]
    exact Bool.toNat_le _

/-- Each charge for late supply now uses only the physical original and
the distinct symbols sent by the controller. Retain the causal request
counts, deadline corrections and other mute causes from the same trace. -/
def physicalMaximum (B I : Finset ℕ) : ℕ :=
  let price := handoverPrice dep la c hk p r B
  let ready := receiptReady dep la c kn p r
  let q := outputRequests dep la c hk p r
  let s := scheduledService dep la c hk p r
  let size := (AlgConfig.ofDeployment dep).capBlock
  (∑ b ∈ B, if physicalLate dep la c hk p r b (physicalPrice dep la c hk p r b)
    then blockCharge size (endpointUses I q b) else 0) +
    (∑ k ∈ I, (correction price ready (q k) (s k).grid).isSome.toNat) +
    (∑ k ∈ I, (s k).early) + (∑ k ∈ I, nonDeliveryCharge dep la c hk p r k) -
    ((∑ k ∈ I, saved price ready (q k) (s k).grid) + ∑ k ∈ I, (s k).slack)

theorem demandMaximum_le_physical (B I : Finset ℕ) :
    demandMaximum dep la c hk p r B I ≤ physicalMaximum dep la c hk p r B I := by
  dsimp only [demandMaximum, demandCharge, lateCapacity, physicalMaximum]
  refine Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (sum_le_sum fun b hb => ?_) _) _) _) _
  have he : handoverPrice dep la c hk p r B b = some (physicalPrice dep la c hk p r b) :=
    ite_eq_left hb
  simp only [senderLate, he, Option.any_some]
  split
  next hm =>
    rw [ite_eq_left (receipt_failure_le_physical dep la c hk p r b _
      (fun h => by rw [h] at hm; contradiction))]
  · exact Nat.zero_le _

end Charges

section Prior
variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

def physicalRate : ℝ≥0∞ :=
  longRun fun T => ∫⁻ p : UnifiedSpace H R,
    (R : ℝ≥0∞)⁻¹ * ∑ r, (physicalMaximum dep la c hk p r (handoversBefore dep p T)
      (range (Nat.find (unifiedWorld_output_exists dep p T r))) : ℝ≥0∞) ∂unifiedMeasure

/-- Unconditional bound over all UnifiedWorld draws and all speakers,
including arbitrary network failures and budget-limited deployments.
The send schedule and request history are still those of the actual run. -/
theorem unifiedTightSolution_longRun_missed_physical :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤ physicalRate dep la c hk := by
  refine (unifiedTightSolution_longRun_missed_demand dep la c hk).trans ?_
  unfold demandRate physicalRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  exact mul_le_mul_right (sum_le_sum fun r _ => Nat.cast_le.mpr
    (demandMaximum_le_physical dep la c hk p r _ _)) _

end Prior

end Unisono.Solutions.Tight
