/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.CodedRunMessages

/-!
# What the adaptive algorithm sends at its events

The conditions under which the adaptive algorithm sends the symbols of a block, requests a missing
block and answers a request, and what the hosts know on its run.

* `handed_symbols_sent`: at a handover that brings frames, with room in the audio lane,
  the sender sends the systematic symbol, and the parity symbols when the block completes its group.
* `timer_feedback_sent`, `gap_feedback_sent`: a timer event sends feedback that lists the missing
  blocks, and so does an audio message that shows a block to be missing for the first time, with
  room in the control lane. Other audio messages send no feedback.
* `feedback_retransmission_sent`: feedback that lists a block is answered at once by the block's
  systematic symbol, when the block is in the cache and not stale, fewer than `arqBatchCap` blocks
  come before it in the queue, and the audio lane has room for a batch.
* `mem_missing_of_not_held`: a receiver that keeps asking for at least `G` blocks (`GraceAtLeast`)
  lists as missing a block that it does not hold and that is less than `G` blocks older than the
  newest block that it knows of.
* `hostAt_sender`, `handover_step`: the sender counts the blocks that the capture device has
  handed over, and every block is handed over at a step.
* `timer_on_grid`: a host handles a timer event whenever its clock reads a multiple of `tick`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Optimal.V2

/-! ## What the algorithm sends at its events -/

section Emission

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **Room in a lane** (`HasRoom`): at the reading `now`, the recent entries of the send log `log`
of the lane `l` to the host `d`, with `msgs` more messages and `frames` more frames, fit the
budget of the lane. -/
def HasRoom (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (log : Lane → H → List (ℝ × ℕ))
    (now : ℝ) (l : Lane) (d : H) (msgs frames : ℕ) : Prop :=
  ((log l d).filter fun e => decide (now - e.1 ≤ cfg.rateBound)).length + msgs
      ≤ (laneBudget cfg p l).1
    ∧ (((log l d).filter fun e => decide (now - e.1 ≤ cfg.rateBound)).map Prod.snd).sum + frames
      ≤ (laneBudget cfg p l).2

/-- The budgets keep the candidates that have passed. -/
theorem foldl_gateStep_mem {budget : Lane → ℕ × ℕ} {cost : Option (ℕ × ℕ) → ℕ} {W now : ℝ}
    {c : H × Msg H R ℝ × Option (ℕ × ℕ)} :
    ∀ (cands : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ))), c ∈ acc.2 →
      c ∈ (cands.foldl (gateStep budget cost W now) acc).2
  | [], _, h => h
  | x :: cands, acc, h => by
    refine foldl_gateStep_mem cands _ ?_
    rcases gateStep_snd budget cost W now acc x with h1 | h1 <;> rw [h1]
    · exact List.mem_append_left _ h
    · exact h

/-- **A candidate passes when its lane has room** (`foldl_gateStep_mem_of_room`): when the recent
entries of the log of its lane and destination, with all candidates of that lane and destination,
fit the budget. -/
theorem foldl_gateStep_mem_of_room {budget : Lane → ℕ × ℕ} {cost : Option (ℕ × ℕ) → ℕ} {W now : ℝ}
    {c : H × Msg H R ℝ × Option (ℕ × ℕ)} :
    ∀ (cands : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ))), c ∈ cands →
      ((acc.1 c.2.1.lane c.1).filter fun e => decide (now - e.1 ≤ W)).length
          + (cands.filter fun x => decide (x.2.1.lane = c.2.1.lane ∧ x.1 = c.1)).length
        ≤ (budget c.2.1.lane).1 →
      (((acc.1 c.2.1.lane c.1).filter fun e => decide (now - e.1 ≤ W)).map Prod.snd).sum
          + ((cands.filter fun x => decide (x.2.1.lane = c.2.1.lane ∧ x.1 = c.1)).map
            fun x => cost x.2.2).sum
        ≤ (budget c.2.1.lane).2 →
      c ∈ (cands.foldl (gateStep budget cost W now) acc).2
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | x :: cands, acc, h, h₁, h₂ => by
    rw [List.foldl_cons]
    by_cases hx : x.2.1.lane = c.2.1.lane ∧ x.1 = c.1
    · rw [List.filter_cons_of_pos (by simpa using hx), List.length_cons] at h₁
      rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.sum_cons] at h₂
      obtain ⟨d', msg, o⟩ := x
      obtain ⟨pass, heq, -⟩ := gateStep_eq budget cost W now acc d' msg o
      obtain ⟨hx₁, hx₂⟩ := hx
      dsimp only at hx₁ hx₂ h₁ h₂
      rcases List.mem_cons.1 h with rfl | hc
      · dsimp only at h₁ h₂
        refine foldl_gateStep_mem cands _ ?_
        have hpass : (gateStep budget cost W now acc (d', msg, o)).2 = acc.2 ++ [(d', msg, o)] := by
          simp only [gateStep]
          rw [ite_eq_left ⟨by omega, by omega⟩]
        rw [hpass]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · have hlog : (gateStep budget cost W now acc (d', msg, o)).1 c.2.1.lane c.1
            = (acc.1 c.2.1.lane c.1).filter (fun e => decide (now - e.1 ≤ W))
              ++ if pass then [(now, cost o)] else [] := by
          rw [heq, ← hx₁, ← hx₂]
          simp only [Function.update_self]
        refine foldl_gateStep_mem_of_room cands _ hc ?_ ?_
        · rw [hlog]
          have := List.length_filter_le (fun e : ℝ × ℕ => decide (now - e.1 ≤ W))
            ((acc.1 c.2.1.lane c.1).filter (fun e => decide (now - e.1 ≤ W))
              ++ if pass then [(now, cost o)] else [])
          rw [List.length_append] at this
          have hp : (if pass then [(now, cost o)] else []).length ≤ 1 := by split <;> simp
          omega
        · rw [hlog]
          have := (List.filter_sublist (l := (acc.1 c.2.1.lane c.1).filter
            (fun e => decide (now - e.1 ≤ W)) ++ if pass then [(now, cost o)] else [])
            (p := fun e : ℝ × ℕ => decide (now - e.1 ≤ W))).map Prod.snd
          have hs := this.sum_le_sum fun _ _ => Nat.zero_le _
          rw [List.map_append, List.sum_append] at hs
          have hp : ((if pass then [(now, cost o)] else []).map Prod.snd).sum ≤ cost o := by
            split <;> simp
          omega
    · rw [List.filter_cons_of_neg (by simpa using hx)] at h₁ h₂
      have hc : c ∈ cands := by
        rcases List.mem_cons.1 h with rfl | hc
        · exact absurd ⟨rfl, rfl⟩ hx
        · exact hc
      obtain ⟨d', msg, o⟩ := x
      obtain ⟨pass, heq, -⟩ := gateStep_eq budget cost W now acc d' msg o
      have hlog : (gateStep budget cost W now acc (d', msg, o)).1 c.2.1.lane c.1
          = acc.1 c.2.1.lane c.1 := by
        rw [heq]
        dsimp only
        by_cases hl : c.2.1.lane = msg.lane
        · rw [hl, Function.update_self, Function.update_of_ne fun hd => hx ⟨hl.symm, hd.symm⟩]
        · rw [Function.update_of_ne hl]
      refine foldl_gateStep_mem_of_room cands _ hc ?_ ?_
      · rw [hlog]
        exact h₁
      · rw [hlog]
        exact h₂

/-- The outcome of the handler of an event, before the budgets. -/
def handlerOutcome (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H) (st : HostState H R ℝ)
    (e : HostEvent H R ℝ) : Outcome H R ℝ :=
  let stInit := if st.ticking then st else { st with epochStart := e.reading }
  match e.obs with
  | .handed frames reported => stepHanded cfg p h stInit e.reading frames reported
  | .asked r outputs reported => stepAsked Nat.floor cfg p h stInit e.reading r outputs reported
  | .received origin contents brought stamp =>
      stepReceived Nat.floor cfg p h stInit e.reading origin contents brought stamp
  | .timer => stepTimer cfg p h stInit e.reading

/-- The candidates of an event for the budgets: the audio symbols of the sender, then the control
and probe messages. -/
def handlerCands (cfg : ToldConfig H R ℝ) (h : H) (o : Outcome H R ℝ) :
    List (H × Msg H R ℝ × Option (ℕ × ℕ)) :=
  (if h = cfg.sender then o.audio else []).map (fun a => (a.1, a.2.1, some a.2.2))
    ++ o.ctrl.map fun c => (c.1, c.2, none)

/-- The handler of an event keeps the send logs. -/
theorem handlerOutcome_log (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (handlerOutcome cfg p h st e).state.log = st.log := by
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome
  dsimp only
  have h0 : (if st.ticking then st else { st with epochStart := now }).log = st.log := by
    split_ifs <;> rfl
  cases obs with
  | handed frames rep => exact (stepHanded_keeps cfg p h _ now frames rep).2.1.trans h0
  | asked r outs rep => exact h0
  | received origin contents brought stamp =>
    exact (stepReceived_keeps Nat.floor cfg p h _ now origin contents brought stamp).2.1.trans h0
  | timer => exact (stepTimer_keeps cfg p h _ now).2.1.trans h0

/-- **A message of the handler of an event is sent when its lane has room**
(`mem_stepHost_sends`): room for all candidates of its lane and destination. -/
theorem mem_stepHost_sends {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {h : H}
    {st : HostState H R ℝ} {e : HostEvent H R ℝ} {c : H × Msg H R ℝ × Option (ℕ × ℕ)}
    (hc : c ∈ handlerCands cfg h (handlerOutcome cfg p h st e)) {msgs frames : ℕ}
    (hmsgs : ((handlerCands cfg h (handlerOutcome cfg p h st e)).filter
      fun x => decide (x.2.1.lane = c.2.1.lane ∧ x.1 = c.1)).length ≤ msgs)
    (hframes : (((handlerCands cfg h (handlerOutcome cfg p h st e)).filter
      fun x => decide (x.2.1.lane = c.2.1.lane ∧ x.1 = c.1)).map
        fun x => sendCost cfg x.2.2).sum ≤ frames)
    (hroom : HasRoom cfg p st.log e.reading c.2.1.lane c.1 msgs frames) :
    c ∈ (stepHost Nat.floor Int.floor cfg p h st e).2.sends := by
  have heq : (stepHost Nat.floor Int.floor cfg p h st e).2.sends
      = ((handlerCands cfg h (handlerOutcome cfg p h st e)).foldl
        (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
        ((handlerOutcome cfg p h st e).state.log, [])).2 := by
    rcases e with ⟨now, obs⟩
    cases obs <;> rfl
  rw [heq]
  refine foldl_gateStep_mem_of_room _ _ hc ?_ ?_
  · rw [handlerOutcome_log]
    exact (Nat.add_le_add_left hmsgs _).trans hroom.1
  · rw [handlerOutcome_log]
    exact (Nat.add_le_add_left hframes _).trans hroom.2

/-- **An audio symbol of the sender is sent when its audio lane has room** (`mem_sends_of_audio`):
room for the `n` audio symbols of the event to its destination on lane `l`. -/
theorem mem_sends_of_audio {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {st : HostState H R ℝ}
    {e : HostEvent H R ℝ} {a : H × Msg H R ℝ × ℕ × ℕ} {l : Lane}
    (ha : a ∈ (handlerOutcome cfg p cfg.sender st e).audio)
    (haudio : ∀ a ∈ (handlerOutcome cfg p cfg.sender st e).audio, a.2.1.lane = l)
    (hctrl : ∀ c ∈ (handlerOutcome cfg p cfg.sender st e).ctrl, c.2.lane ≠ l) {n : ℕ}
    (hn : ((handlerOutcome cfg p cfg.sender st e).audio.filter fun x => decide (x.1 = a.1)).length
      ≤ n) (hroom : HasRoom cfg p st.log e.reading l a.1 n (n * cfg.capBlock)) :
    (a.1, a.2.1, some a.2.2) ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).2.sends := by
  set o := handlerOutcome cfg p cfg.sender st e with ho
  have hcands : (handlerCands cfg cfg.sender o).filter
      (fun x => decide (x.2.1.lane = a.2.1.lane ∧ x.1 = a.1))
      = (o.audio.filter fun x => decide (x.1 = a.1)).map fun a => (a.1, a.2.1, some a.2.2) := by
    simp only [handlerCands, ↓reduceIte, List.filter_append, List.filter_map]
    have h2 : o.ctrl.filter ((fun x : H × Msg H R ℝ × Option (ℕ × ℕ) =>
        decide (x.2.1.lane = a.2.1.lane ∧ x.1 = a.1)) ∘ fun c => (c.1, c.2, none)) = [] := by
      refine List.filter_eq_nil_iff.2 fun c hc => ?_
      simp only [Function.comp_apply, haudio a ha, decide_eq_true_eq, not_and]
      exact fun h => absurd h (hctrl c hc)
    rw [h2, List.map_nil, List.append_nil]
    congr 1
    refine List.filter_congr fun x hx => ?_
    simp only [Function.comp_apply, haudio a ha, haudio x hx, true_and]
  have hlane : a.2.1.lane = l := haudio a ha
  refine mem_stepHost_sends (c := (a.1, a.2.1, some a.2.2)) (msgs := n)
    (frames := n * cfg.capBlock) ?_ ?_ ?_ ?_
  · simp only [handlerCands, ↓reduceIte]
    exact List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  · rw [hcands, List.length_map]
    exact hn
  · rw [hcands, List.map_map]
    have hsum : ((o.audio.filter fun x => decide (x.1 = a.1)).map
        ((fun x : H × Msg H R ℝ × Option (ℕ × ℕ) => sendCost cfg x.2.2)
          ∘ fun a : H × Msg H R ℝ × ℕ × ℕ => (a.1, a.2.1, some a.2.2))).sum
        = (o.audio.filter fun x => decide (x.1 = a.1)).length * cfg.capBlock := by
      rw [List.map_congr_left (g := fun _ => cfg.capBlock) fun x _ => by simp [sendCost],
        List.map_const', List.sum_replicate, smul_eq_mul]
    rw [hsum]
    exact Nat.mul_le_mul_right _ hn
  · rw [hlane]
    exact hroom

/-- **A control message of a host other than the sender is sent when its lane has room**
(`mem_sends_of_ctrl`): room for the `n` control messages on lane `l` to its destination. -/
theorem mem_sends_of_ctrl {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {h : H}
    (hh : h ≠ cfg.sender) {st : HostState H R ℝ} {e : HostEvent H R ℝ} {c : H × Msg H R ℝ}
    {l : Lane} (hc : c ∈ (handlerOutcome cfg p h st e).ctrl) (hlane : c.2.lane = l) {n : ℕ}
    (hn : ((handlerOutcome cfg p h st e).ctrl.filter
      fun x => decide (x.2.lane = l ∧ x.1 = c.1)).length ≤ n)
    (hroom : HasRoom cfg p st.log e.reading l c.1 n 0) :
    (c.1, c.2, none) ∈ (stepHost Nat.floor Int.floor cfg p h st e).2.sends := by
  set o := handlerOutcome cfg p h st e with ho
  have hcands : (handlerCands cfg h o).filter
      (fun x => decide (x.2.1.lane = c.2.lane ∧ x.1 = c.1))
      = (o.ctrl.filter fun x => decide (x.2.lane = l ∧ x.1 = c.1)).map
        fun c => (c.1, c.2, none) := by
    simp only [handlerCands, hh, ↓reduceIte, List.map_nil, List.nil_append, List.filter_map, hlane]
    rfl
  refine mem_stepHost_sends (c := (c.1, c.2, none)) (msgs := n) (frames := 0) ?_ ?_ ?_ ?_
  · simp only [handlerCands, hh, ↓reduceIte, List.map_nil, List.nil_append]
    exact List.mem_map.2 ⟨c, hc, rfl⟩
  · rw [hcands, List.length_map]
    exact hn
  · rw [hcands, List.map_map, List.map_congr_left (g := fun _ => 0) fun x _ => by simp [sendCost],
      List.map_const', List.sum_replicate, smul_zero]
  · rw [hlane]
    exact hroom

/-- Of the entries of a concatenation over different keys, at most those of one key have it. -/
theorem length_filter_flatMap_le {α β : Type*} [DecidableEq α] {F : α → List β} {key : β → α}
    (hkey : ∀ a, ∀ y ∈ F a, key y = a) (a : α) :
    ∀ {L : List α}, L.Nodup →
      ((L.flatMap F).filter fun y => decide (key y = a)).length ≤ (F a).length
  | [], _ => by simp
  | x :: xs, hL => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.1 hL
    rw [List.flatMap_cons, List.filter_append, List.length_append]
    by_cases hxa : x = a
    · subst hxa
      have hnil : (xs.flatMap F).filter (fun y => decide (key y = x)) = [] := by
        refine List.filter_eq_nil_iff.2 fun y hy => ?_
        obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.1 hy
        rw [decide_eq_true_eq, hkey z y hyz]
        exact fun h => hx (h ▸ hz)
      rw [hnil, List.length_nil, Nat.add_zero]
      exact List.length_filter_le _ _
    · have hnil : (F x).filter (fun y => decide (key y = a)) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by
          rw [decide_eq_true_eq, hkey x y hy]
          exact hxa
      rw [hnil, List.length_nil, Nat.zero_add]
      exact length_filter_flatMap_le hkey a hxs

/-- The estimated capture reading of the block that the capture device hands over, as `stepHanded`
computes it. -/
def capReadAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ) (now : ℝ)
    (frames : List (ℕ × ℝ)) (reported : ℝ) : ℝ :=
  let first := (frames.head?.map Prod.fst).getD (st.capCount * cfg.capBlock)
  let ring := pushBounded (2 * p.devWin) (st.capCount, now,
    reported - ((first : ℝ) - ((st.capCount * cfg.capBlock : ℕ) : ℝ)) / cfg.rate) st.capRing
  ((deviceOrigin? p.devWin (gateTol cfg.rateBound p.devWin cfg.blockDur) cfg.blockDur ring).or
    st.lastCapOrigin).getD 0 + (first : ℝ) / cfg.rate

/-- The symbols that `stepHanded` sends to the host `dst`: the systematic symbol of the block and,
when the block completes its group and the cache holds the earlier blocks of the group, the parity
symbols of the group; none when the handover brings no frames. -/
def handedSymbols (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ) (now : ℝ)
    (frames : List (ℕ × ℝ)) (reported : ℝ) (dst : H) : List (H × Msg H R ℝ × ℕ × ℕ) :=
  let b := st.capCount
  let first := (frames.head?.map Prod.fst).getD (b * cfg.capBlock)
  let tgtLat := (frames.head?.map Prod.snd).getD cfg.targetLatency
  let capRead := capReadAt cfg p st now frames reported
  let k : ℕ := p.fecK
  let info := syncFor cfg p st dst
  if frames.isEmpty then []
  else (dst, Msg.audio b first capRead tgtLat true info, b / k, b % k)
    :: (if (b + 1) % k = 0 ∧ groupCached (st.cache.map Prod.fst) b (k - 1) = true then
        (List.range p.fecParities).map fun j =>
          (dst, Msg.audio b first capRead tgtLat true info, b / k, k + j) else [])

/-- The audio symbols of a handover. -/
theorem stepHanded_audio (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (reported : ℝ) :
    (stepHanded cfg p h st now frames reported).audio
      = cfg.remotes.flatMap (handedSymbols cfg p st now frames reported) := rfl

/-- The symbols of a handover to one host: at most `fecParities + 1`, all on `.audioFresh`. -/
theorem handedSymbols_spec (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (now : ℝ) (frames : List (ℕ × ℝ)) (reported : ℝ) (dst : H) :
    (handedSymbols cfg p st now frames reported dst).length ≤ p.fecParities + 1
      ∧ ∀ y ∈ handedSymbols cfg p st now frames reported dst,
        y.1 = dst ∧ y.2.1.lane = .audioFresh := by
  unfold handedSymbols
  dsimp only
  refine ⟨?_, fun y hy => ?_⟩
  · split_ifs <;> simp
  · split_ifs at hy
    · exact absurd hy List.not_mem_nil
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨rfl, rfl⟩
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        exact ⟨rfl, rfl⟩
    · rw [List.mem_singleton.1 hy]
      exact ⟨rfl, rfl⟩

/-- The symbols of a handover that brings frames contain the block's systematic symbol, and the
parity symbols of its group when it completes it and the cache holds the earlier blocks of the
group. -/
theorem handedSymbols_mem (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (now : ℝ) (frames : List (ℕ × ℝ)) (reported : ℝ) (dst : H)
    (hne : frames ≠ []) :
    (∃ msg, (dst, msg, st.capCount / (p.fecK : ℕ), st.capCount % (p.fecK : ℕ))
        ∈ handedSymbols cfg p st now frames reported dst)
      ∧ ((st.capCount + 1) % (p.fecK : ℕ) = 0 →
        groupCached (st.cache.map Prod.fst) st.capCount ((p.fecK : ℕ) - 1) = true →
        ∀ j < p.fecParities,
        ∃ msg, (dst, msg, st.capCount / (p.fecK : ℕ), (p.fecK : ℕ) + j)
          ∈ handedSymbols cfg p st now frames reported dst) := by
  have hdec : frames.isEmpty = false := by
    cases frames with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  unfold handedSymbols
  dsimp only
  rw [hdec]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, List.mem_cons_self⟩, fun hgrp hcached j hj => ?_⟩
  refine ⟨Msg.audio st.capCount ((frames.head?.map Prod.fst).getD (st.capCount * cfg.capBlock))
    (capReadAt cfg p st now frames reported) ((frames.head?.map Prod.snd).getD cfg.targetLatency)
    true (syncFor cfg p st dst), List.mem_cons_of_mem _ ?_⟩
  rw [ite_eq_left ⟨hgrp, hcached⟩]
  exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

/-- **The symbols of a handover are sent** (`handed_symbols_sent`): when the sender handles a
handover that brings frames, and the `.audioFresh` lane to `dst` has room for `fecParities + 1`
symbols, it sends the block's systematic symbol to `dst`, and all parity symbols of the block's
group when the block completes it and the cache holds the earlier blocks of the group. -/
theorem handed_symbols_sent {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {st : HostState H R ℝ} {now : ℝ} {frames : List (ℕ × ℝ)} {reported : ℝ} {dst : H}
    (hdst : dst ∈ cfg.remotes) (hne : frames ≠ [])
    (hroom : HasRoom cfg p st.log now .audioFresh dst (p.fecParities + 1)
      ((p.fecParities + 1) * cfg.capBlock)) :
    (∃ msg, (dst, msg, some (st.capCount / (p.fecK : ℕ), st.capCount % (p.fecK : ℕ)))
        ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
          ⟨now, .handed frames reported⟩).2.sends)
      ∧ ((st.capCount + 1) % (p.fecK : ℕ) = 0 →
        groupCached (st.cache.map Prod.fst) st.capCount ((p.fecK : ℕ) - 1) = true →
        ∀ j < p.fecParities,
        ∃ msg, (dst, msg, some (st.capCount / (p.fecK : ℕ), (p.fecK : ℕ) + j))
          ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
            ⟨now, .handed frames reported⟩).2.sends) := by
  set e : HostEvent H R ℝ := ⟨now, .handed frames reported⟩ with he
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hcap : st0.capCount = st.capCount := by rw [hst0]; split_ifs <;> rfl
  have haudio : (handlerOutcome cfg p cfg.sender st e).audio
      = cfg.remotes.flatMap (handedSymbols cfg p st0 now frames reported) := rfl
  have hspec := handedSymbols_spec cfg p st0 now frames reported
  have hnodup : cfg.remotes.Nodup := (List.nodup_dedup _).filter _
  have hsend : ∀ {msg : Msg H R ℝ} {gi : ℕ × ℕ},
      (dst, msg, gi) ∈ handedSymbols cfg p st0 now frames reported dst →
      (dst, msg, some gi) ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).2.sends := by
    intro msg gi hmem
    refine mem_sends_of_audio (a := (dst, msg, gi)) (l := .audioFresh) (n := p.fecParities + 1)
      ?_ ?_ ?_ ?_ hroom
    · rw [haudio]
      exact List.mem_flatMap.2 ⟨dst, hdst, hmem⟩
    · rw [haudio]
      intro a ha
      obtain ⟨d, -, had⟩ := List.mem_flatMap.1 ha
      exact ((hspec d).2 a had).2
    · intro c hc
      exact absurd hc List.not_mem_nil
    · rw [haudio]
      exact (length_filter_flatMap_le (fun d y hy => ((hspec d).2 y hy).1) dst hnodup).trans
        (hspec dst).1
  have hcache0 : st0.cache = st.cache := by rw [hst0]; split_ifs <;> rfl
  have hmem := handedSymbols_mem cfg p st0 now frames reported dst hne
  rw [hcap, hcache0] at hmem
  refine ⟨?_, fun hgrp hcached j hj => ?_⟩
  · obtain ⟨msg, hmsg⟩ := hmem.1
    exact ⟨msg, hsend hmsg⟩
  · obtain ⟨msg, hmsg⟩ := hmem.2 hgrp hcached j hj
    exact ⟨msg, hsend hmsg⟩

/-- The number of peers of `h` other than the sender, of which `h` reports its estimates of the
links at each timer event. -/
def reportCount (cfg : ToldConfig H R ℝ) (h : H) : ℕ :=
  ((cfg.peers h).filter fun d => decide (d ≠ cfg.sender)).length

/-- **A timer event requests missing blocks** (`timer_feedback_sent`): when a host other than the
sender handles a timer event with block `b` missing, and its dedicated `.timerFeedback` lane to
the sender has room for one message, it sends feedback that lists `b`. -/
theorem timer_feedback_sent {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {h : H}
    (hh : h ≠ cfg.sender) {st : HostState H R ℝ} {now : ℝ} {b : ℕ} (hb : b ∈ st.missing)
    (hroom : HasRoom cfg p st.log now .timerFeedback cfg.sender 1 0) :
    ∃ epoch stats, (cfg.sender, Msg.feedback epoch st.missing stats, none)
      ∈ (stepHost Nat.floor Int.floor cfg p h st ⟨now, .timer⟩).2.sends := by
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hmiss : st0.missing = st.missing := by rw [hst0]; split_ifs <;> rfl
  set rep := if st0.ready then
      (cfg.peers h).filterMap fun d =>
        if d = cfg.sender then none else (peerEdge p now (st0.probes d)).map fun e =>
          (cfg.sender, Msg.edgeReport d e)
    else ([] : List (H × Msg H R ℝ)) with hrep
  set stats := (cfg.speakersOn h).map fun r => (r, st0.epochStats r) with hstats
  set pg : List (H × Msg H R ℝ) := (cfg.peers h).filterMap fun d =>
    (st0.pend d).map fun x => (d, Msg.pong x.1 x.2 now) with hpg
  have hctrl : (handlerOutcome cfg p h st ⟨now, .timer⟩).ctrl
      = (cfg.peers h).map (fun d => (d, Msg.ping now)) ++ rep
        ++ [(cfg.sender, Msg.feedback st0.epochId st0.missing stats)] ++ pg := by
    have hne : st0.missing.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      rw [hmiss]
      exact List.ne_nil_of_mem hb
    have hfb : (if (!(cfg.speakersOn h).any fun r => decide (0 < (st0.epochStats r).total)) = true
          ∧ st0.missing.isEmpty = true then ([] : List (H × Msg H R ℝ))
        else [(cfg.sender, Msg.feedback st0.epochId st0.missing stats)])
        = [(cfg.sender, Msg.feedback st0.epochId st0.missing stats)] :=
      ite_eq_right fun hcon => Bool.false_ne_true (hne.symm.trans hcon.2)
    rw [← hfb]
    unfold handlerOutcome
    dsimp only
    rw [← hst0]
    unfold stepTimer
    simp only [hh, ↓reduceIte]
    rfl
  refine ⟨st0.epochId, stats, ?_⟩
  rw [← hmiss]
  refine mem_sends_of_ctrl hh (c := (cfg.sender, Msg.feedback st0.epochId st0.missing stats))
    (l := .timerFeedback) ?_ rfl (n := 1) ?_ hroom
  · rw [hctrl]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · rw [hctrl, List.filter_append, List.filter_append, List.filter_append, List.length_append,
      List.length_append, List.length_append]
    have h4 : (pg.filter fun x => decide (x.2.lane = .timerFeedback ∧ x.1 = cfg.sender)) = [] := by
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hx
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hd
      simp [Msg.lane]
    have h1 : ((cfg.peers h).map fun d => (d, Msg.ping (H := H) (R := R) now)).filter
        (fun x => decide (x.2.lane = .timerFeedback ∧ x.1 = cfg.sender)) = [] := by
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
      simp [Msg.lane]
    have h2 : (rep.filter fun x => decide (x.2.lane = .timerFeedback ∧ x.1 = cfg.sender)) = [] := by
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      rw [hrep] at hx
      split_ifs at hx
      · rw [List.mem_filterMap] at hx
        obtain ⟨d, -, hd⟩ := hx
        split_ifs at hd
        simp only [Option.map_eq_some_iff] at hd
        obtain ⟨e, -, rfl⟩ := hd
        simp [Msg.lane]
      · exact absurd hx List.not_mem_nil
    have h3 : ([(cfg.sender, Msg.feedback (H := H) (K := ℝ) st0.epochId st0.missing stats)].filter
        fun x => decide (x.2.lane = .timerFeedback ∧ x.1 = cfg.sender)).length ≤ 1 :=
      List.length_filter_le _ _
    rw [h1, h2, h4, List.length_nil, Nat.zero_add, Nat.add_zero]
    exact h3

/-- Inserting a number into a list keeps its other numbers. -/
theorem mem_insertSortedNat {n a : ℕ} : ∀ {l : List ℕ}, a ∈ insertSortedNat n l ↔ a = n ∨ a ∈ l
  | [] => by simp [insertSortedNat]
  | x :: l => by
    unfold insertSortedNat
    split_ifs
    · simp
    · rw [List.mem_cons, mem_insertSortedNat, List.mem_cons]
      tauto

/-- Sorting keeps the numbers of a list. -/
theorem mem_sortNat {a : ℕ} : ∀ {l : List ℕ}, a ∈ sortNat l ↔ a ∈ l
  | [] => Iff.rfl
  | x :: l => by
    rw [sortNat, mem_insertSortedNat, mem_sortNat, List.mem_cons]

/-- The newest block that a host knows of after an audio message of block `seq` brings the frames
`brought`. -/
def topAfter (cfg : ToldConfig H R ℝ) (st : HostState H R ℝ) (seq : ℕ) (brought : List ℕ) : ℕ :=
  let maxBrought := ((brought.map fun n => n / cfg.capBlock).dedup).foldl max seq
  max maxBrought (st.rxMax.getD maxBrought)

/-- The number of blocks for which a missing block is requested: fixed at `cacheCap - 1`,
decoupled from the playout levels. -/
def effGrace (_cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (_h : H) (_st : HostState H R ℝ) :
    ℕ :=
  p.cacheCap - 1

/-- The blocks that a host has seen after an audio message brings the frames `brought`. -/
def seenAfter (cfg : ToldConfig H R ℝ) (st : HostState H R ℝ) (brought : List ℕ) : List ℕ :=
  (st.rxSeen ++ (brought.map fun n => n / cfg.capBlock).dedup).dedup

/-- The blocks that an audio message shows to be missing: those after the newest block known of
before, up to the newest after it, that the host has not seen. -/
def gapBlocks (cfg : ToldConfig H R ℝ) (st : HostState H R ℝ) (seq : ℕ) (brought : List ℕ) :
    List ℕ :=
  (List.range' ((st.rxMax.map (· + 1)).getD 0)
    (topAfter cfg st seq brought + 1 - (st.rxMax.map (· + 1)).getD 0)).filter
      fun s => decide (s ∉ seenAfter cfg st brought)

/-- What a host knows of the blocks after an audio message, and what it answers (always `[]`,
since feedback is timer-only). -/
theorem receiveAudio_fields (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ) :
    let res := receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought
    res.1.rxMax = some (topAfter cfg st seq brought)
      ∧ res.1.rxSeen = ((seenAfter cfg st brought).filter
        fun s => decide (topAfter cfg st seq brought < s + p.cacheCap))
      ∧ res.1.missing = ((sortNat ((st.missing ++ gapBlocks cfg st seq brought).filter
          fun s => decide (s ∉ seenAfter cfg st brought))).filter
        fun s => decide (topAfter cfg st seq brought < s + effGrace cfg p h st))
      ∧ res.2 = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The missing blocks after an audio message: those that were missing or that the message shows to
be missing, that the host has not seen, and that are not too old. -/
theorem mem_receiveAudio_missing {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {h : H}
    {st : HostState H R ℝ} {now : ℝ} {seq first : ℕ} {capRead tgtLat : ℝ} {brought : List ℕ}
    {b : ℕ} :
    b ∈ (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.missing
      ↔ (b ∈ st.missing ∨ (st.rxMax.map (· + 1)).getD 0 ≤ b ∧ b ≤ topAfter cfg st seq brought)
        ∧ b ∉ seenAfter cfg st brought
        ∧ topAfter cfg st seq brought < b + effGrace cfg p h st := by
  rw [(receiveAudio_fields cfg p h st now seq first capRead tgtLat brought).2.2.1]
  simp only [gapBlocks, List.mem_filter, mem_sortNat, List.mem_append, List.mem_range'_1,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1 | ⟨h1, -⟩, h2⟩, h3⟩
    · exact ⟨Or.inl h1, h2, h3⟩
    · exact ⟨Or.inr ⟨h1.1, by omega⟩, h2, h3⟩
  · rintro ⟨h1 | h1, h2, h3⟩
    · exact ⟨⟨Or.inl h1, h2⟩, h3⟩
    · exact ⟨⟨Or.inr ⟨⟨h1.1, by omega⟩, h2⟩, h2⟩, h3⟩

/-- The blocks that `receiveFeedback` considers for retransmission to `origin`, in order. -/
def retransmissionQueue (_st : HostState H R ℝ) (_origin : H) (missing : List ℕ) : List ℕ :=
  sortNat missing.dedup

/-- Recording a retransmission of block `s ≠ b` never puts block `b` onto cooldown. -/
theorem onRetxCooldown_recordRetx_of_ne (cap : ℕ) (cd : ℝ) (l : List (ℕ × ℝ)) (now : ℝ)
    {s b : ℕ} (hne : s ≠ b) (hcool : onRetxCooldown cd l now b = false) :
    onRetxCooldown cd (recordRetx cap l s now) now b = false := by
  by_contra h
  have htrue : onRetxCooldown cd (recordRetx cap l s now) now b = true := by
    cases hb : onRetxCooldown cd (recordRetx cap l s now) now b <;> simp_all
  rw [onRetxCooldown, List.any_eq_true] at htrue
  obtain ⟨e, he, hdec⟩ := htrue
  have ⟨heb, hle⟩ : e.1 = b ∧ now - e.2 ≤ cd := of_decide_eq_true hdec
  have he' : e ∈ (l.filter fun x => !decide (x.1 = s)) ++ [(s, now)] :=
    List.mem_of_mem_drop he
  rcases List.mem_append.1 he' with hfilt | hsing
  · have hm := (List.mem_filter.1 hfilt).1
    have h1 : onRetxCooldown cd l now b = true :=
      List.any_eq_true.2 ⟨e, hm, decide_eq_true ⟨heb, hle⟩⟩
    exact absurd (hcool.symm.trans h1) (by decide)
  · rw [List.mem_singleton.1 hsing] at heb
    exact hne heb

/-- One step of the retransmission loop of `receiveFeedback`, threading the emitted audio list and
the per-block cooldown log `lastRetx`. -/
def retransmissionStep (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (origin : H) (now : ℝ)
    (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) (s : ℕ) :
    List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) :=
  if acc.1.length < p.arqBatchCap ∧ !(onRetxCooldown p.retxCooldown acc.2 now s) then
    match st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
    | some e =>
      (acc.1 ++ [(origin, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false
          (syncFor cfg p st origin), e.1 / (p.fecK : ℕ), e.1 % (p.fecK : ℕ))],
       recordRetx p.cacheCap acc.2 s now)
    | none => acc
  else acc

/-- Whether `.audioRetx` to `origin` is off sender pacing (`9 * tick / 10` since last retx). -/
def arqPaced (p : ProtocolParams ℝ) (st : HostState H R ℝ) (origin : H) (now : ℝ) : Bool :=
  (st.log .audioRetx origin).all fun x => decide (3 * p.tick / 4 ≤ now - x.1)

/-- What `receiveFeedback` sends: the retransmissions of the queue when sender-paced, else `[]`. -/
theorem receiveFeedback_audio (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (origin : H)
    (st : HostState H R ℝ) (now : ℝ) (epoch : ℕ) (missing : List ℕ)
    (stats : List (Fin R × SpeakerStats)) :
    (receiveFeedback cfg p origin st now epoch missing stats).2
      = if arqPaced p st origin now then
          ((retransmissionQueue st origin missing).foldl
            (retransmissionStep cfg p st origin now) ([], st.lastRetx origin)).1
        else [] := by
  unfold receiveFeedback retransmissionQueue arqPaced
  dsimp only
  by_cases hp :
      ((st.log .audioRetx origin).all fun x => decide (3 * p.tick / 4 ≤ now - x.1)) = true
  · simp only [hp, ↓reduceIte]
    refine congrArg (fun step => (List.foldl step ([], st.lastRetx origin) _).1) ?_
    funext acc s
    unfold retransmissionStep
    by_cases hlen : acc.1.length < p.arqBatchCap ∧ !(onRetxCooldown p.retxCooldown acc.2 now s)
    · rw [ite_eq_left hlen, ite_eq_left hlen]
      cases st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
      | none => rfl
      | some e => rfl
    · rw [ite_eq_right hlen, ite_eq_right hlen]
  · simp only [Bool.eq_false_iff.2 hp, Bool.false_eq_true, ↓reduceIte]

/-- The retransmissions of a list of blocks: at most `arqBatchCap`, all on `.audioRetx` and to
`origin`, those before kept. -/
theorem foldl_retransmissionStep_spec (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      acc.1.length ≤ p.arqBatchCap → (∀ y ∈ acc.1, y.1 = origin ∧ y.2.1.lane = .audioRetx) →
      (q.foldl (retransmissionStep cfg p st origin now) acc).1.length ≤ p.arqBatchCap
        ∧ (∀ y ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1,
          y.1 = origin ∧ y.2.1.lane = .audioRetx)
        ∧ (q.foldl (retransmissionStep cfg p st origin now) acc).1.length
          ≤ acc.1.length + q.length
        ∧ ∀ y ∈ acc.1, y ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1
  | [], acc, h₁, h₂ => ⟨h₁, h₂, Nat.le_add_right _ _, fun _ h => h⟩
  | s :: q, acc, h₁, h₂ => by
    have hstep : (retransmissionStep cfg p st origin now acc s).1.length ≤ p.arqBatchCap
        ∧ (∀ y ∈ (retransmissionStep cfg p st origin now acc s).1,
          y.1 = origin ∧ y.2.1.lane = .audioRetx)
        ∧ (retransmissionStep cfg p st origin now acc s).1.length ≤ acc.1.length + 1
        ∧ ∀ y ∈ acc.1, y ∈ (retransmissionStep cfg p st origin now acc s).1 := by
      unfold retransmissionStep
      split_ifs with hlen
      · split
        · refine ⟨by rw [List.length_append, List.length_singleton]; omega, fun y hy => ?_,
            by rw [List.length_append, List.length_singleton], fun y hy =>
              List.mem_append_left _ hy⟩
          rcases List.mem_append.1 hy with hy | hy
          · exact h₂ y hy
          · rw [List.mem_singleton.1 hy]
            exact ⟨rfl, rfl⟩
        · exact ⟨h₁, h₂, Nat.le_succ _, fun _ h => h⟩
      · exact ⟨h₁, h₂, Nat.le_succ _, fun _ h => h⟩
    obtain ⟨r₁, r₂, r₃, r₄⟩ := foldl_retransmissionStep_spec cfg p st origin now q _ hstep.1
      hstep.2.1
    rw [List.foldl_cons]
    exact ⟨r₁, r₂, by rw [List.length_cons]; have := hstep.2.2.1; omega,
      fun y hy => r₄ y (hstep.2.2.2 y hy)⟩

/-- Processing any block `s ≠ b` never puts `b` onto cooldown in `retransmissionStep`. -/
theorem onRetxCooldown_retransmissionStep_of_ne (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ)
    (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) {s b : ℕ} (hne : s ≠ b)
    (hcool : onRetxCooldown p.retxCooldown acc.2 now b = false) :
    onRetxCooldown p.retxCooldown (retransmissionStep cfg p st origin now acc s).2 now b
      = false := by
  unfold retransmissionStep
  split_ifs
  · split
    · exact onRetxCooldown_recordRetx_of_ne p.cacheCap p.retxCooldown acc.2 now hne hcool
    · exact hcool
  · exact hcool

/-- **A requested block that is in the cache, not stale, not on cooldown, and early enough in the
queue is retransmitted** by the fold of `receiveFeedback`. -/
theorem mem_foldl_retransmissionStep (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) {b : ℕ}
    (hcache : ∃ e ∈ st.cache, e.1 = b ∧ now - e.2.2.1 ≤ p.maxLat) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)), b ∈ q →
      acc.1.length + q.idxOf b < p.arqBatchCap →
      (∀ y ∈ acc.1, y.1 = origin ∧ y.2.1.lane = .audioRetx) →
      onRetxCooldown p.retxCooldown acc.2 now b = false →
      ∃ msg, (origin, msg, b / (p.fecK : ℕ), b % (p.fecK : ℕ))
        ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1
  | [], _, h, _, _, _ => absurd h List.not_mem_nil
  | s :: q, acc, h, hidx, hacc, hcool => by
    rw [List.foldl_cons]
    by_cases hs : s = b
    · subst hs
      rw [List.idxOf_cons_self, Nat.add_zero] at hidx
      obtain ⟨e, he, hes, hel⟩ := hcache
      have hsome : (st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat)).isSome
          = true := List.find?_isSome.2 ⟨e, he, decide_eq_true ⟨hes, hel⟩⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
      have hx1 : x.1 = s := by
        have hfind := List.find?_some hx
        simp only [decide_eq_true_eq] at hfind
        exact hfind.1
      have hcond : acc.1.length < p.arqBatchCap ∧
          (!onRetxCooldown p.retxCooldown acc.2 now s) = true := ⟨hidx, by simp [hcool]⟩
      have hstep : retransmissionStep cfg p st origin now acc s
          = (acc.1 ++ [(origin, Msg.audio x.1 x.2.1 x.2.2.1 x.2.2.2 false (syncFor cfg p st origin),
              x.1 / (p.fecK : ℕ), x.1 % (p.fecK : ℕ))],
             recordRetx p.cacheCap acc.2 s now) := by
        unfold retransmissionStep
        rw [ite_eq_left hcond, hx]
      rw [hstep]
      refine ⟨Msg.audio x.1 x.2.1 x.2.2.1 x.2.2.2 false (syncFor cfg p st origin), ?_⟩
      refine (foldl_retransmissionStep_spec cfg p st origin now q _ ?_ ?_).2.2.2 _ ?_
      · rw [List.length_append, List.length_singleton]
        exact hidx
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact hacc y hy
        · rw [List.mem_singleton.1 hy]
          exact ⟨rfl, rfl⟩
      · rw [hx1]
        exact List.mem_append_right _ (List.mem_singleton_self _)
    · have hb : b ∈ q := (List.mem_cons.1 h).resolve_left fun h => hs h.symm
      rw [List.idxOf_cons_ne _ hs] at hidx
      obtain ⟨r₁, r₂, r₃, -⟩ := foldl_retransmissionStep_spec cfg p st origin now [s] acc (by omega)
        hacc
      simp only [List.foldl_cons, List.foldl_nil, List.length_singleton] at r₁ r₂ r₃
      exact mem_foldl_retransmissionStep cfg p st origin now hcache q _ hb (by omega) r₂
        (onRetxCooldown_retransmissionStep_of_ne cfg p st origin now acc hs hcool)

/-- **A request is answered at once** (`feedback_retransmission_sent`): when the sender handles
feedback of host `origin` that lists block `b`, the block is in the cache, not stale, not on
cooldown, fewer than `arqBatchCap` blocks come before it in the queue, and the `.audioRetx` lane to
`origin` has room for a batch, the sender sends the block's systematic symbol to `origin`. -/
theorem feedback_retransmission_sent {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {st : HostState H R ℝ} {now : ℝ} {origin : H} {epoch : ℕ} {missing : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {brought : List ℕ} {stamp : ℝ} {b : ℕ}
    (hb : b ∈ missing) (hcache : ∃ e ∈ st.cache, e.1 = b ∧ now - e.2.2.1 ≤ p.maxLat)
    (hcool : onRetxCooldown p.retxCooldown (st.lastRetx origin) now b = false)
    (hpaced : arqPaced p st origin now = true)
    (hidx : (retransmissionQueue st origin missing).idxOf b < p.arqBatchCap)
    (hroom : HasRoom cfg p st.log now .audioRetx origin p.arqBatchCap
      (p.arqBatchCap * cfg.capBlock)) :
    ∃ msg, (origin, msg, some (b / (p.fecK : ℕ), b % (p.fecK : ℕ)))
      ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
        ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).2.sends := by
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  set st1 : HostState H R ℝ := { st0 with held := addHeld p.cacheCap st0.held brought } with hst1
  have h0 : st0.cache = st.cache := by rw [hst0]; split_ifs <;> rfl
  have hlr0 : st0.lastRetx = st.lastRetx := by rw [hst0]; split_ifs <;> rfl
  have hlog0 : st0.log = st.log := by rw [hst0]; split_ifs <;> rfl
  have hcache1 : ∃ e ∈ st1.cache, e.1 = b ∧ now - e.2.2.1 ≤ p.maxLat := by
    rw [show st1.cache = st.cache from h0]
    exact hcache
  have hcool1 : onRetxCooldown p.retxCooldown (st1.lastRetx origin) now b = false := by
    rw [show st1.lastRetx = st.lastRetx from hlr0]
    exact hcool
  have haudio : (handlerOutcome cfg p cfg.sender st
      ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
      = ((retransmissionQueue st1 origin missing).foldl
          (retransmissionStep cfg p st1 origin now) ([], st1.lastRetx origin)).1 := by
    unfold handlerOutcome
    dsimp only
    rw [← hst0]
    unfold stepReceived
    dsimp only
    rw [ite_eq_left rfl, receiveFeedback_audio cfg p origin st1 now epoch missing stats]
    have hp1 : arqPaced p st1 origin now = true := by
      unfold arqPaced at hpaced ⊢; rw [show st1.log = st.log from hlog0]; exact hpaced
    simp only [hp1, ↓reduceIte]
  have hctrl : (handlerOutcome cfg p cfg.sender st
      ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).ctrl = [] := by
    unfold handlerOutcome
    dsimp only
    rw [← hst0]
    unfold stepReceived
    simp only [↓reduceIte]
  have hbq : b ∈ retransmissionQueue st1 origin missing := by
    rw [retransmissionQueue, mem_sortNat, List.mem_dedup]
    exact hb
  obtain ⟨msg, hmsg⟩ := mem_foldl_retransmissionStep cfg p st1 origin now hcache1
    (retransmissionQueue st1 origin missing) ([], st1.lastRetx origin) hbq
    (by simpa [retransmissionQueue] using hidx) (by simp) hcool1
  have hspec := foldl_retransmissionStep_spec cfg p st1 origin now
    (retransmissionQueue st1 origin missing) ([], st1.lastRetx origin) (Nat.zero_le _) (by simp)
  refine ⟨msg, mem_sends_of_audio (a := (origin, msg, b / (p.fecK : ℕ), b % (p.fecK : ℕ)))
    (l := .audioRetx) (n := p.arqBatchCap) ?_ ?_ ?_ ?_ hroom⟩
  · rw [haudio]
    exact hmsg
  · rw [haudio]
    exact fun a ha => (hspec.2.1 a ha).2
  · rw [hctrl]
    exact fun c hc => absurd hc List.not_mem_nil
  · rw [haudio]
    exact (List.length_filter_le _ _).trans hspec.1

end Emission

/-! ## What a receiver knows of the blocks -/

section Receiver

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- The state of host `h` before step `n` of the run of the adaptive algorithm. -/
def hostAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+) (n : ℕ)
    (h : H) : HostState H R ℝ :=
  runHost Nat.floor Int.floor cfg p h
    ((((adaptiveCodedSolution cfg p).states w la n).views h).map toHostEvent)

/-- The newest block that a host knows of, the blocks it has seen, and its missing blocks. -/
def blockFields (st : HostState H R ℝ) : Option ℕ × List ℕ × List ℕ :=
  (st.rxMax, st.rxSeen, st.missing)

/-- A pong keeps what a host knows of the blocks. -/
theorem receivePong_blockFields (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h origin : H)
    (st : HostState H R ℝ) (now : ℝ) (x) :
    blockFields (receivePong cfg p h origin st now x).1 = blockFields st := by
  by_cases hh : h = cfg.sender
  · simp only [receivePong, hh, ↓reduceIte]
    cases peerEdge p now _ <;> rfl
  · simp only [receivePong, hh, ↓reduceIte]
    rfl

omit [DecidableEq H] in
/-- Sync information keeps what a host knows of the blocks. -/
theorem applySync_blockFields (st : HostState H R ℝ) (info : SyncInfo R ℝ) :
    blockFields (applySync st info) = blockFields st := by
  unfold applySync
  dsimp only
  split_ifs <;> rfl

/-- A message other than audio at a receiver keeps what the host knows of the blocks. -/
theorem stepReceived_blockFields (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (origin : H) (contents : Msg H R ℝ) (brought : List ℕ)
    (stamp : ℝ) (hc : h = cfg.sender ∨ ∀ seq first capRead tgt fresh info,
      contents ≠ .audio seq first capRead tgt fresh info) :
    blockFields (stepReceived Nat.floor cfg p h st now origin contents brought stamp).state
      = blockFields st := by
  unfold stepReceived
  cases contents with
  | ping t1 => dsimp only; split_ifs <;> rfl
  | pong t1 t2 t3 => exact receivePong_blockFields cfg p h origin _ now _
  | edgeReport peer e => dsimp only; split_ifs <;> rfl
  | sync info =>
    dsimp only
    split_ifs
    · rfl
    · exact applySync_blockFields _ info
  | audio seq first capRead tgt fresh info =>
    rcases hc with rfl | hc
    · dsimp only
      rw [ite_eq_left rfl]
      rfl
    · exact absurd rfl (hc seq first capRead tgt fresh info)
  | feedback fbEpoch missing stats => dsimp only; split_ifs <;> rfl

/-- An event other than an audio message at a receiver keeps what the host knows of the blocks. -/
theorem stepHost_blockFields (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ)
    (he : h = cfg.sender ∨ ∀ origin seq first capRead tgt fresh info brought stamp,
      e.obs ≠ .received origin (.audio seq first capRead tgt fresh info) brought stamp) :
    blockFields (stepHost Nat.floor Int.floor cfg p h st e).1 = blockFields st := by
  have hstep : blockFields (stepHost Nat.floor Int.floor cfg p h st e).1
      = blockFields (handlerOutcome cfg p h st e).state := by
    rcases e with ⟨now, obs⟩
    cases obs <;> rfl
  rw [hstep]
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome
  dsimp only
  have h0 : blockFields (if st.ticking then st else { st with epochStart := now })
      = blockFields st := by
    split_ifs <;> rfl
  cases obs with
  | handed frames rep => exact h0
  | asked r outs rep => exact h0
  | received origin contents brought stamp =>
    refine (stepReceived_blockFields cfg p h _ now origin contents brought stamp ?_).trans h0
    refine he.imp_right fun he seq first capRead tgt fresh info hc => ?_
    exact he origin seq first capRead tgt fresh info brought stamp (by rw [hc])
  | timer =>
    refine Eq.trans ?_ h0
    unfold stepTimer
    split_ifs <;> rfl

/-- An audio message at a receiver: what the host knows of the blocks is as after `receiveAudio` on
a state with the same knowledge, and with the levels after the sync information of the message. -/
theorem stepHost_audio_blockFields (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {h : H}
    (hh : h ≠ cfg.sender) (st : HostState H R ℝ) (now : ℝ) (origin : H) (seq first : ℕ)
    (capRead tgt : ℝ) (fresh : Bool) (info : SyncInfo R ℝ) (brought : List ℕ) (stamp : ℝ) :
    ∃ st1 : HostState H R ℝ, blockFields st1 = blockFields st
      ∧ st1.levels = (applySync st info).levels
      ∧ blockFields (stepHost Nat.floor Int.floor cfg p h st
          ⟨now, .received origin (.audio seq first capRead tgt fresh info) brought stamp⟩).1
        = blockFields (receiveAudio Nat.floor cfg p h st1 now seq first capRead tgt brought).1 := by
  refine ⟨applySync { (if st.ticking then st else { st with epochStart := now }) with
    held := addHeld p.cacheCap
      (if st.ticking then st else { st with epochStart := now }).held brought } info, ?_, ?_, ?_⟩
  · have h0 : blockFields (if st.ticking then st else { st with epochStart := now })
        = blockFields st := by
      split_ifs <;> rfl
    exact (applySync_blockFields _ info).trans h0
  · unfold applySync
    dsimp only
    split_ifs <;> rfl
  · have hstep : ∀ e : HostEvent H R ℝ, blockFields (stepHost Nat.floor Int.floor cfg p h st e).1
        = blockFields (handlerOutcome cfg p h st e).state := fun e => by
      rcases e with ⟨now, obs⟩
      cases obs <;> rfl
    rw [hstep]
    unfold handlerOutcome stepReceived
    dsimp only
    rw [ite_eq_right hh]

/-- **What a receiver has seen** (`runHost_seen`): after any events of a host other than the sender,
every block that it has seen has a frame among those that a message of its view brought. -/
theorem runHost_seen (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {h : H} (hh : h ≠ cfg.sender)
    (view : List (HostEvent H R ℝ)) :
    ∀ s ∈ (runHost Nat.floor Int.floor cfg p h view).rxSeen, ∃ e ∈ view,
      ∃ origin contents brought stamp, e.obs = .received origin contents brought stamp
        ∧ ∃ n ∈ brought, n / cfg.capBlock = s := by
  induction view using List.reverseRecOn with
  | nil =>
    refine fun s hs => ?_
    exact absurd hs (by simp [runHost, runHostStep, HostState.init])
  | append_singleton v e ih =>
    rw [runHost_concat]
    set st := runHost Nat.floor Int.floor cfg p h v with hst
    have hkeep : blockFields (stepHost Nat.floor Int.floor cfg p h st e).1 = blockFields st →
        ∀ s ∈ (stepHost Nat.floor Int.floor cfg p h st e).1.rxSeen, ∃ e' ∈ v ++ [e],
          ∃ origin contents brought stamp, e'.obs = .received origin contents brought stamp
            ∧ ∃ n ∈ brought, n / cfg.capBlock = s := fun hb s hs => by
      rw [(Prod.mk.inj (Prod.mk.inj hb).2).1] at hs
      obtain ⟨e', he', hrest⟩ := ih s hs
      exact ⟨e', List.mem_append_left _ he', hrest⟩
    rcases e with ⟨now, obs⟩
    by_cases haud : ∃ origin seq first capRead tgt fresh info brought stamp,
        obs = .received origin (.audio seq first capRead tgt fresh info) brought stamp
    · obtain ⟨origin, seq, first, capRead, tgt, fresh, info, brought, stamp, rfl⟩ := haud
      obtain ⟨st1, hb1, -, hb2⟩ := stepHost_audio_blockFields cfg p hh st now origin seq first
        capRead tgt fresh info brought stamp
      have k2 := (Prod.mk.inj (Prod.mk.inj hb1).2).1
      have f2 := (Prod.mk.inj (Prod.mk.inj hb2).2).1
      obtain ⟨-, g2, -, -⟩ := receiveAudio_fields cfg p h st1 now seq first capRead tgt brought
      rw [f2]
      intro s hs
      rw [g2] at hs
      have hs' := (List.mem_filter.1 hs).1
      rw [seenAfter, List.mem_dedup, List.mem_append, k2, List.mem_dedup, List.mem_map] at hs'
      rcases hs' with h1 | ⟨n, hn, hns⟩
      · obtain ⟨e', he', hrest⟩ := ih s h1
        exact ⟨e', List.mem_append_left _ he', hrest⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), origin, _, brought, stamp,
          rfl, n, hn, hns⟩
    · exact hkeep (stepHost_blockFields cfg p h st ⟨now, obs⟩ (Or.inr fun origin seq first capRead
        tgt fresh info brought stamp hobs => haud ⟨origin, seq, first, capRead, tgt, fresh, info,
          brought, stamp, hobs⟩))

/-- A set of frames that contains with a frame the whole block of `bs` frames that it lies in. -/
def BlockClosed (bs : ℕ) (F : Finset ℕ) : Prop :=
  ∀ n ∈ F, Finset.Ico (n / bs * bs) ((n / bs + 1) * bs) ⊆ F

omit [DecidableEq H] in
/-- What a receiver gets back from symbols of a group of the algorithm are whole blocks. -/
theorem blockClosed_recovered (k : ℕ+) (bs g : ℕ) (S : Finset ℕ) :
    BlockClosed bs ((fecGroup k bs g).recovered S) := by
  have hblock : ∀ i n, n ∈ Finset.Ico ((g * (k : ℕ) + i) * bs) ((g * (k : ℕ) + i + 1) * bs) →
      n / bs = g * (k : ℕ) + i := fun i n hn => by
    rw [Finset.mem_Ico] at hn
    exact Nat.div_eq_of_lt_le hn.1 hn.2
  intro n hn
  unfold FecGroup.recovered at hn ⊢
  split_ifs at hn ⊢ with hk
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hn
    rw [hblock i n hi]
    exact Finset.subset_biUnion_of_mem (fecGroup k bs g).blockFrames (Finset.mem_univ i)
  · obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.1 hn
    have hik := (Finset.mem_filter.1 hi).2
    have hneeds : (fecGroup k bs g).needs i
        = Finset.Ico ((g * (k : ℕ) + i) * bs) ((g * (k : ℕ) + i + 1) * bs) := by
      unfold FecGroup.needs
      exact dite_eq_left hik
    rw [hneeds] at hni
    rw [hblock i n hni, ← hneeds]
    exact Finset.subset_biUnion_of_mem (fecGroup k bs g).needs hi

/-- The messages of the algorithm in transit carry nothing or symbols of its groups. -/
theorem inFlight_symbols (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (n : ℕ) : ∀ msg ∈ ((adaptiveCodedSolution cfg p).states w la n).inFlight,
      msg.contents.2 = .raw ∅
        ∨ ∃ g i, msg.contents.2 = .fec (fecGroup p.fecK cfg.capBlock g) i := by
  induction n with
  | zero => exact fun msg hmsg => absurd hmsg List.not_mem_nil
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, hh, -, -, -, -, -, -, hf, -, -, hsub, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    intro msg hmsg
    rw [hf] at hmsg
    rcases mem_coded_sendAll_inFlight w h _ _ _ _ hmsg with h1 | ⟨s, hs, hc⟩
    · exact ih msg (hsub msg h1)
    · rw [adaptiveCodedSolution_append] at hs
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
      rw [hc]
      rcases x.2.2 with _ | ⟨g, i⟩
      · left
        simp [codedSendOf, CodedSend.authorize]
      · simp only [codedSendOf, CodedSend.authorize]
        split_ifs
        · exact Or.inr ⟨g, i, rfl⟩
        · exact Or.inl rfl

/-- The frames that a message of a view brings are whole blocks. -/
theorem views_blockClosed (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (n : ℕ) (h : H) : ∀ e ∈ ((adaptiveCodedSolution cfg p).states w la n).views h,
      ∀ o c fr s, e.observation = .received o c fr s → BlockClosed cfg.capBlock fr := by
  induction n with
  | zero => exact fun e he => absurd he List.not_mem_nil
  | succ n ih =>
    obtain ⟨h', obs, st', hv, -, -, -, -, hv', -, -, -, -, -, -, -, hrec⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    intro e he o c fr s hobs
    rw [hv', handle_views_eq, hv] at he
    by_cases hhh : h = h'
    · subst hhh
      rw [Function.update_self] at he
      rcases List.mem_append.1 he with he | he
      · exact ih e he o c fr s hobs
      · rw [List.mem_singleton.1 he] at hobs
        obtain ⟨msg, hmsg, rfl⟩ := hrec o c fr s hobs
        rcases inFlight_symbols cfg p w la n msg hmsg with h1 | ⟨g, i, h1⟩
        · simp only [CodedState.brought, h1]
          exact fun k hk => absurd hk (Finset.notMem_empty k)
        · simp only [CodedState.brought, h1]
          exact blockClosed_recovered p.fecK cfg.capBlock g _
    · rw [Function.update_of_ne hhh] at he
      exact ih e he o c fr s hobs

/-- **A receiver holds the blocks that it has seen** (`block_subset_held_of_seen`). -/
theorem block_subset_held_of_seen (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (n : ℕ) {h : H} (hh : h ≠ cfg.sender) {s : ℕ}
    (hs : s ∈ (hostAt cfg p w la n h).rxSeen) :
    Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
      ⊆ ((adaptiveCodedSolution cfg p).states w la n).held h := by
  obtain ⟨e', he', origin, contents, brought, stamp, hobs, k, hk, hks⟩ :=
    runHost_seen cfg p hh _ s hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  rcases e with ⟨ρ, obs⟩
  cases obs with
  | handed _ _ => simp [toHostEvent, toObs] at hobs
  | asked _ _ _ => simp [toHostEvent, toObs] at hobs
  | timer => simp [toHostEvent, toObs] at hobs
  | received o c fr st =>
    simp only [toHostEvent, toObs, Obs.received.injEq] at hobs
    obtain ⟨-, -, rfl, -⟩ := hobs
    rw [Finset.mem_sort] at hk
    have hclosed := views_blockClosed cfg p w la n h _ he o c fr st rfl k hk
    rw [hks] at hclosed
    exact hclosed.trans (views_frames_subset_held _ w la n h _ he)

end Receiver

/-! ## What the sender has handed over and holds -/

section Sender

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- What a host that handles an event of the run of the adaptive algorithm sends. -/
theorem sendsAt_adaptive (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    {n : ℕ} {h : H} {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hh : HandlesAt (adaptiveCodedSolution cfg p) w la n h obs) :
    sendsAt (adaptiveCodedSolution cfg p) w la n h
      = (stepHost Nat.floor Int.floor cfg p h (hostAt cfg p w la n h)
        ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n),
          toObs obs⟩).2.sends.map
        fun s => (s.1, s.2.1, codedSendOf p.fecK cfg.capBlock s.2.2) := by
  unfold sendsAt
  rw [hh, ite_eq_right (by simp), adaptiveCodedSolution_append]
  rfl

/-- **The number of blocks for which a host keeps asking is at least `G`** (`GraceAtLeast`), at
every audio message that the host `h` handles before step `n`. -/
def GraceAtLeast (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+) (h : H)
    (G n : ℕ) : Prop :=
  ∀ n' < n, ∀ origin seq first capRead tgtLat fresh info cs brought stamp,
    HandlesAt (adaptiveCodedSolution cfg p) w la n' h
      (.received origin (.audio seq first capRead tgtLat fresh info, cs) brought stamp) →
    G ≤ effGrace cfg p h (applySync (hostAt cfg p w la n' h) info)

omit [DecidableEq H] in
/-- The number of blocks for which a host keeps asking is constant (`p.cacheCap - 1`). -/
theorem effGrace_congr (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    {st st' : HostState H R ℝ} (_hl : st.levels = st'.levels) :
    effGrace cfg p h st = effGrace cfg p h st' := rfl

/-- The least number of blocks for which a host keeps asking. -/
theorem graceAtLeast_grace (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hg : p.grace ≤ p.cacheCap - 1) (w : World H R) (la : ℕ+) (h : H) (n : ℕ) :
    GraceAtLeast cfg p w la h p.grace n :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => hg

/-- The state of a host that does not handle the event of a step does not change. -/
theorem hostAt_succ_of_not (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (n : ℕ) (h : H)
    (hnot : ¬ ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n h obs) :
    hostAt cfg p w la (n + 1) h = hostAt cfg p w la n h := by
  obtain ⟨h', obs, hviews, -⟩ := states_succ_cases (adaptiveCodedSolution cfg p) w la n
  by_cases hh : h = h'
  · subst hh
    exact absurd ⟨obs, by rw [HandlesAt, hviews, Function.update_self]⟩ hnot
  · unfold hostAt
    rw [hviews, Function.update_of_ne hh]

/-- The number of blocks handed over to a host and its cache of blocks. -/
def senderFields (st : HostState H R ℝ) : ℕ × List (ℕ × ℕ × ℝ × ℝ) := (st.capCount, st.cache)

/-- An event other than a handover keeps the number of blocks handed over and the cache. -/
theorem stepHost_senderFields (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (he : ∀ frames rep, e.obs ≠ .handed frames rep) :
    senderFields (stepHost Nat.floor Int.floor cfg p h st e).1 = senderFields st := by
  have hstep : senderFields (stepHost Nat.floor Int.floor cfg p h st e).1
      = senderFields (handlerOutcome cfg p h st e).state := by
    rcases e with ⟨now, obs⟩
    cases obs <;> rfl
  rw [hstep]
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome
  dsimp only
  have h0 : senderFields (if st.ticking then st else { st with epochStart := now })
      = senderFields st := by
    split_ifs <;> rfl
  cases obs with
  | handed frames rep => exact absurd rfl (he frames rep)
  | asked r outs rep => exact h0
  | received origin contents brought stamp =>
    refine Eq.trans ?_ h0
    have hsync : ∀ (s : HostState H R ℝ) (info : SyncInfo R ℝ),
        senderFields (applySync s info) = senderFields s := fun s info => by
      unfold applySync
      dsimp only
      split_ifs <;> rfl
    unfold stepReceived
    cases contents with
    | ping t1 => dsimp only; split_ifs <;> rfl
    | pong t1 t2 t3 =>
      by_cases hh : h = cfg.sender
      · simp only [receivePong, hh, ↓reduceIte]
        cases peerEdge p now _ <;> rfl
      · simp only [receivePong, hh, ↓reduceIte]
        rfl
    | edgeReport peer e => dsimp only; split_ifs <;> rfl
    | sync info =>
      dsimp only
      by_cases hh : h = cfg.sender
      · rw [ite_eq_left hh]
        rfl
      · rw [ite_eq_right hh]
        exact hsync _ info
    | audio seq first capRead tgt fresh info =>
      dsimp only
      by_cases hh : h = cfg.sender
      · rw [ite_eq_left hh]
        rfl
      · rw [ite_eq_right hh]
        exact Eq.trans (b := senderFields (applySync _ info)) rfl (hsync _ info)
    | feedback fbEpoch missing stats => dsimp only; split_ifs <;> rfl
  | timer =>
    refine Eq.trans ?_ h0
    unfold stepTimer
    split_ifs <;> rfl

/-- A handover adds one to the number of blocks handed over, and the block to the cache. -/
theorem stepHost_handed_senderFields (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st ⟨now, .handed frames rep⟩).1.capCount
        = st.capCount + 1
      ∧ ∀ e ∈ (stepHost Nat.floor Int.floor cfg p h st ⟨now, .handed frames rep⟩).1.cache,
        e ∈ st.cache ∨ e.1 = st.capCount := by
  have hcap : (if st.ticking then st else { st with epochStart := now }).capCount
      = st.capCount := by
    split_ifs <;> rfl
  have hcache : (if st.ticking then st else { st with epochStart := now }).cache = st.cache := by
    split_ifs <;> rfl
  refine ⟨congrArg (· + 1) hcap, fun e he => ?_⟩
  have key : ∀ (c : Bool) (x : ℕ × ℕ × ℝ × ℝ) (l : List (ℕ × ℕ × ℝ × ℝ)),
      e ∈ (if c then l else pushBounded p.cacheCap x l) → e ∈ l ∨ e = x := by
    intro c x l h
    cases c
    · rcases List.mem_append.1 (List.mem_of_mem_drop h) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_singleton.1 h1)
    · exact Or.inl h
  rcases key _ _ _ he with h1 | h1
  · exact Or.inl (hcache ▸ h1)
  · rw [h1]
    exact Or.inr hcap

/-- The state of a host after it handles an event of the run. -/
theorem hostAt_succ (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    {n : ℕ} {h : H} {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hh : HandlesAt (adaptiveCodedSolution cfg p) w la n h obs) :
    hostAt cfg p w la (n + 1) h
      = (stepHost Nat.floor Int.floor cfg p h (hostAt cfg p w la n h)
        ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩).1 := by
  unfold hostAt
  rw [hh, List.map_append, List.map_singleton, runHost_concat]
  rfl

/-- **What a receiver knows of the blocks** (`known_of_grace`): when a host other than the sender
keeps asking for at least `G` blocks, then every block up to the newest that it knows of has been
seen, is missing, or is at least `G` blocks older than the newest. -/
theorem known_of_grace (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    {h : H} (hh : h ≠ cfg.sender) {G : ℕ} (hG : G ≤ p.cacheCap) (n : ℕ)
    (hgr : GraceAtLeast cfg p w la h G n) :
    ∀ M, (hostAt cfg p w la n h).rxMax = some M → ∀ s ≤ M, s ∈ (hostAt cfg p w la n h).rxSeen
      ∨ s ∈ (hostAt cfg p w la n h).missing ∨ s + G ≤ M := by
  induction n with
  | zero => exact fun M hM => absurd hM (by simp [hostAt, CodedSolution.states, CodedState.start,
      State.start, runHost, runHostStep, HostState.init])
  | succ n ih =>
    have ih' := ih fun n' hn' => hgr n' (hn'.trans (Nat.lt_succ_self n))
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n h obs
    · obtain ⟨obs, hat⟩ := hat
      rw [hostAt_succ cfg p w la hat]
      set now := (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n) with hnow
      set st := hostAt cfg p w la n h with hst
      by_cases haud : ∃ origin seq first capRead tgt fresh info cs brought stamp,
          obs = .received origin (.audio seq first capRead tgt fresh info, cs) brought stamp
      · obtain ⟨origin, seq, first, capRead, tgt, fresh, info, cs, brought, stamp, rfl⟩ := haud
        have hgrace := hgr n (Nat.lt_succ_self n) origin seq first capRead tgt fresh info cs brought
          stamp hat
        rw [← hst] at hgrace
        obtain ⟨st1, hb1, hlev, hb2⟩ := stepHost_audio_blockFields cfg p hh st now origin seq first
          capRead tgt fresh info (brought.sort (· ≤ ·)) stamp
        rw [← effGrace_congr cfg p h hlev] at hgrace
        obtain ⟨k1, k2⟩ := Prod.mk.inj hb1
        obtain ⟨k2, k3⟩ := Prod.mk.inj k2
        obtain ⟨f1, f2⟩ := Prod.mk.inj hb2
        obtain ⟨f2, f3⟩ := Prod.mk.inj f2
        obtain ⟨g1, g2, -, -⟩ := receiveAudio_fields cfg p h st1 now seq first capRead tgt
          (brought.sort (· ≤ ·))
        simp only [toObs]
        rw [f1, f2, f3, g1]
        intro M hM s hs
        obtain rfl := Option.some.inj hM
        by_cases hseen : s ∈ seenAfter cfg st1 (brought.sort (· ≤ ·))
        · by_cases hcap : topAfter cfg st1 seq (brought.sort (· ≤ ·)) < s + p.cacheCap
          · left
            rw [g2]
            exact List.mem_filter.2 ⟨hseen, decide_eq_true hcap⟩
          · right; right
            omega
        · by_cases hage : topAfter cfg st1 seq (brought.sort (· ≤ ·)) < s + effGrace cfg p h st1
          · have hmiss : s ∈ st1.missing ∨ (st1.rxMax.map (· + 1)).getD 0 ≤ s
                ∧ s ≤ topAfter cfg st1 seq (brought.sort (· ≤ ·)) →
                s ∈ (receiveAudio Nat.floor cfg p h st1 now seq first capRead tgt
                  (brought.sort (· ≤ ·))).1.missing := fun hor =>
              mem_receiveAudio_missing.2 ⟨hor, hseen, hage⟩
            by_cases hstart : (st1.rxMax.map (· + 1)).getD 0 ≤ s
            · exact Or.inr (Or.inl (hmiss (Or.inr ⟨hstart, hs⟩)))
            · cases hmax : st1.rxMax with
              | none => simp [hmax] at hstart
              | some M' =>
                simp only [hmax, Option.map_some, Option.getD_some, not_le] at hstart
                have htop : M' ≤ topAfter cfg st1 seq (brought.sort (· ≤ ·)) := by
                  simp only [topAfter, hmax, Option.getD_some]
                  exact le_max_right _ _
                rcases ih' M' (k1 ▸ hmax) s (by omega) with h1 | h1 | h1
                · refine absurd ?_ hseen
                  rw [seenAfter, List.mem_dedup, k2]
                  exact List.mem_append_left _ h1
                · exact Or.inr (Or.inl (hmiss (Or.inl (k3.symm ▸ h1))))
                · exact Or.inr (Or.inr (by omega))
          · right; right
            omega
      · have hkeep := stepHost_blockFields cfg p h st ⟨now, toObs obs⟩
          (Or.inr fun origin seq first capRead tgt fresh info brought stamp hobs => by
            cases obs with
            | received o ct fr stp =>
              obtain ⟨c, cs⟩ := ct
              simp only [toObs, Obs.received.injEq] at hobs
              exact haud ⟨o, seq, first, capRead, tgt, fresh, info, cs, fr, stp, by rw [hobs.2.1]⟩
            | handed _ _ => exact absurd hobs nofun
            | asked _ _ _ => exact absurd hobs nofun
            | timer => exact absurd hobs nofun)
        obtain ⟨h1, h2⟩ := Prod.mk.inj hkeep
        obtain ⟨h2, h3⟩ := Prod.mk.inj h2
        rw [h1, h2, h3]
        exact ih'
    · rw [hostAt_succ_of_not cfg p w la n h hat]
      exact ih'

/-- **A block that a receiver does not hold is missing** (`mem_missing_of_not_held`): when the
receiver keeps asking for at least `G` blocks, knows of a block `M ≥ b` and of none that is `G`
blocks or more newer than `b`, and does not hold block `b`, then `b` is among its missing blocks. -/
theorem mem_missing_of_not_held (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (n : ℕ) {h : H} (hh : h ≠ cfg.sender) {G : ℕ} (hG : G ≤ p.cacheCap)
    (hgr : GraceAtLeast cfg p w la h G n) {b M : ℕ}
    (hM : (hostAt cfg p w la n h).rxMax = some M) (hb : b ≤ M) (hage : M < b + G)
    (hheld : ¬ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
      ⊆ ((adaptiveCodedSolution cfg p).states w la n).held h) :
    b ∈ (hostAt cfg p w la n h).missing := by
  rcases known_of_grace cfg p w la hh hG n hgr M hM b hb with h1 | h1 | h1
  · exact absurd (block_subset_held_of_seen cfg p w la n hh h1) hheld
  · exact h1
  · omega

/-- **The blocks that the sender knows** (`hostAt_sender`): it has counted the blocks that the
capture device has handed over, and its cache has only such blocks. -/
theorem hostAt_sender (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (hs : w.sender = cfg.sender) (n : ℕ) :
    (hostAt cfg p w la n cfg.sender).capCount
        = ((adaptiveCodedSolution cfg p).states w la n).handedNext
      ∧ ∀ e ∈ (hostAt cfg p w la n cfg.sender).cache,
        e.1 < ((adaptiveCodedSolution cfg p).states w la n).handedNext := by
  induction n with
  | zero => exact ⟨rfl, fun e he => absurd he List.not_mem_nil⟩
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
          (((adaptiveCodedSolution cfg p).states w la n).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
        unfold HandlesAt
        rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      rcases hnext with ⟨b, hb, hb1, hb0⟩ | ⟨hb, hobs⟩
      · obtain ⟨-, rfl, -⟩ := hhand b hb
        obtain ⟨h1, h2⟩ := stepHost_handed_senderFields cfg p cfg.sender
          (hostAt cfg p w la n cfg.sender)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n))
          ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)
        refine ⟨h1.trans (by rw [ih.1, hb1, hb0]), fun e he => ?_⟩
        rw [hb1]
        rcases h2 e he with h3 | h3
        · have := ih.2 e h3
          omega
        · rw [h3, ih.1, hb0]
          exact Nat.lt_succ_self b
      · have hkeep := stepHost_senderFields cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
          ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩
          (fun fr rep hcon => by
            cases obs with
            | handed fr' rep' => exact hobs fr' rep' rfl
            | asked _ _ _ => exact absurd hcon nofun
            | received _ _ _ _ => exact absurd hcon nofun
            | timer => exact absurd hcon nofun)
        obtain ⟨h1, h2⟩ := Prod.mk.inj hkeep
        rw [h1, h2, hb]
        exact ih
    · have hsame : hostAt cfg p w la (n + 1) cfg.sender = hostAt cfg p w la n cfg.sender := by
        unfold hostAt
        rw [hviews, Function.update_of_ne (Ne.symm hh)]
      have hn : ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext
          = ((adaptiveCodedSolution cfg p).states w la n).handedNext := by
        rcases hnext with ⟨b, hb, -, -⟩ | ⟨hb, -⟩
        · exact absurd ((hhand b hb).1.trans hs) hh
        · exact hb
      rw [hsame, hn]
      exact ih

/-- The candidates that the budgets let pass are candidates. -/
theorem foldl_gateStep_subset {budget : Lane → ℕ × ℕ} {cost : Option (ℕ × ℕ) → ℕ} {W now : ℝ}
    {c : H × Msg H R ℝ × Option (ℕ × ℕ)} :
    ∀ (cands : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ))),
      c ∈ (cands.foldl (gateStep budget cost W now) acc).2 → c ∈ acc.2 ∨ c ∈ cands
  | [], _, h => Or.inl h
  | x :: cands, acc, h => by
    rcases foldl_gateStep_subset cands _ h with h1 | h1
    · rcases gateStep_snd budget cost W now acc x with h2 | h2 <;> rw [h2] at h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact Or.inl h1
        · rw [List.mem_singleton.1 h1]
          exact Or.inr List.mem_cons_self
      · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- The messages that a host sends at an event are candidates of the event. -/
theorem mem_handlerCands_of_mem_sends {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {h : H}
    {st : HostState H R ℝ} {e : HostEvent H R ℝ} {c : H × Msg H R ℝ × Option (ℕ × ℕ)}
    (hc : c ∈ (stepHost Nat.floor Int.floor cfg p h st e).2.sends) :
    c ∈ handlerCands cfg h (handlerOutcome cfg p h st e) := by
  have heq : (stepHost Nat.floor Int.floor cfg p h st e).2.sends
      = ((handlerCands cfg h (handlerOutcome cfg p h st e)).foldl
        (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
        ((handlerOutcome cfg p h st e).state.log, [])).2 := by
    rcases e with ⟨now, obs⟩
    cases obs <;> rfl
  rw [heq] at hc
  exact (foldl_gateStep_subset _ _ hc).resolve_left List.not_mem_nil

/-- Symbol `i` of group `g` is computed from blocks before block `c`. -/
def SymbolBefore (p : ProtocolParams ℝ) (c g i : ℕ) : Prop :=
  (i < (p.fecK : ℕ) ∧ g * (p.fecK : ℕ) + i < c) ∨ (g + 1) * (p.fecK : ℕ) ≤ c

/-- The systematic symbol of a block before `c`. -/
theorem symbolBefore_systematic (p : ProtocolParams ℝ) {c s : ℕ} (hs : s < c) :
    SymbolBefore p c (s / (p.fecK : ℕ)) (s % (p.fecK : ℕ)) := by
  refine Or.inl ⟨Nat.mod_lt _ p.fecK.pos, ?_⟩
  rw [Nat.div_add_mod']
  exact hs

/-- The symbols of a handover are of blocks up to the one handed over. -/
theorem handedSymbols_symbolBefore (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) (dst : H) :
    ∀ a ∈ handedSymbols cfg p st now frames rep dst,
      SymbolBefore p (st.capCount + 1) a.2.2.1 a.2.2.2 := by
  intro a ha
  unfold handedSymbols at ha
  dsimp only at ha
  split_ifs at ha with hst hgrp
  · exact absurd ha List.not_mem_nil
  · rcases List.mem_cons.1 ha with rfl | h1
    · exact symbolBefore_systematic p (Nat.lt_succ_self _)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h1
      refine Or.inr ?_
      dsimp only
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hgrp.1
      have hk := p.fecK.pos
      have hq0 : q ≠ 0 := fun h0 => by rw [h0] at hq; omega
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      have hdiv : st.capCount / (p.fecK : ℕ) = q' := by
        have h2 : st.capCount = (p.fecK : ℕ) * q' + ((p.fecK : ℕ) - 1) := by
          rw [Nat.mul_succ] at hq
          omega
        rw [h2, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hdiv, hq, Nat.mul_comm]
  · rw [List.mem_singleton.1 ha]
    exact symbolBefore_systematic p (Nat.lt_succ_self _)

/-- The retransmissions of a list of blocks are of blocks in the cache. -/
theorem foldl_retransmissionStep_symbolBefore (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) {c : ℕ} (hcache : ∀ x ∈ st.cache, x.1 < c) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      (∀ y ∈ acc.1, SymbolBefore p c y.2.2.1 y.2.2.2) →
      ∀ y ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1,
        SymbolBefore p c y.2.2.1 y.2.2.2
  | [], _, h => h
  | s :: q, acc, h => by
    rw [List.foldl_cons]
    refine foldl_retransmissionStep_symbolBefore cfg p st origin now hcache q _ fun y hy => ?_
    unfold retransmissionStep at hy
    split_ifs at hy
    · split at hy
      · rename_i x hx
        rcases List.mem_append.1 hy with hy | hy
        · exact h y hy
        · rw [List.mem_singleton.1 hy]
          exact symbolBefore_systematic p (hcache x (List.mem_of_find?_eq_some hx))
      · exact h y hy
    · exact h y hy

/-- **The symbols that the sender sends at an event are of blocks handed over by then**
(`audio_symbolBefore`). -/
theorem audio_symbolBefore (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (e : HostEvent H R ℝ) (hcache : ∀ x ∈ st.cache, x.1 < st.capCount) :
    ∀ a ∈ (handlerOutcome cfg p cfg.sender st e).audio,
      SymbolBefore p (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.capCount a.2.2.1
        a.2.2.2 := by
  rcases e with ⟨now, obs⟩
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hcap : st0.capCount = st.capCount := by rw [hst0]; split_ifs <;> rfl
  have hca : st0.cache = st.cache := by rw [hst0]; split_ifs <;> rfl
  cases obs with
  | handed frames rep =>
    intro a ha
    rw [(stepHost_handed_senderFields cfg p cfg.sender st now frames rep).1]
    have ha' : a ∈ cfg.remotes.flatMap (handedSymbols cfg p st0 now frames rep) := ha
    obtain ⟨dst, -, ha'⟩ := List.mem_flatMap.1 ha'
    rw [← hcap]
    exact handedSymbols_symbolBefore cfg p st0 now frames rep dst a ha'
  | asked r outs rep => exact fun a ha => absurd ha List.not_mem_nil
  | received origin contents brought stamp =>
    intro a ha
    have hkeep := stepHost_senderFields cfg p cfg.sender st
      ⟨now, .received origin contents brought stamp⟩ (fun _ _ => nofun)
    rw [(Prod.mk.inj hkeep).1]
    cases contents with
    | feedback epoch missing stats =>
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held brought } with hst1
      have haudio : (handlerOutcome cfg p cfg.sender st
          ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
          = if arqPaced p st1 origin now then
              ((retransmissionQueue st1 origin missing).foldl
                (retransmissionStep cfg p st1 origin now) ([], st1.lastRetx origin)).1
            else [] := by
        unfold handlerOutcome
        dsimp only
        rw [← hst0]
        unfold stepReceived
        dsimp only
        rw [ite_eq_left rfl]
        exact receiveFeedback_audio cfg p origin st1 now epoch missing stats
      rw [haudio] at ha
      split_ifs at ha with hp
      · have hcache1 : ∀ x ∈ st1.cache, x.1 < st.capCount := by
          rw [show st1.cache = st.cache from hca]
          exact hcache
        exact foldl_retransmissionStep_symbolBefore cfg p st1 origin now hcache1 _
          ([], st1.lastRetx origin) (fun y hy => absurd hy List.not_mem_nil) a ha
      · exact absurd ha List.not_mem_nil
    | ping t1 => exact absurd ha List.not_mem_nil
    | pong t1 t2 t3 => exact absurd ha List.not_mem_nil
    | edgeReport peer e =>
      have hnil : (handlerOutcome cfg p cfg.sender st
          ⟨now, .received origin (.edgeReport peer e) brought stamp⟩).audio = [] := by
        unfold handlerOutcome stepReceived
        dsimp only
        split_ifs <;> rfl
      rw [hnil] at ha
      exact absurd ha List.not_mem_nil
    | sync info => exact absurd ha List.not_mem_nil
    | audio seq first capRead tgt fresh info =>
      have hnil : (handlerOutcome cfg p cfg.sender st
          ⟨now, .received origin (.audio seq first capRead tgt fresh info) brought stamp⟩).audio
          = [] := by
        unfold handlerOutcome stepReceived
        dsimp only
        rw [ite_eq_left rfl]
      rw [hnil] at ha
      exact absurd ha List.not_mem_nil
  | timer =>
    intro a ha
    have hnil : (handlerOutcome cfg p cfg.sender st ⟨now, .timer⟩).audio = [] := by
      unfold handlerOutcome stepTimer
      dsimp only
      rw [ite_eq_left rfl]
    rw [hnil] at ha
    exact absurd ha List.not_mem_nil

/-- Two groups of the algorithm with the same symbols are the same group. -/
theorem fecGroup_injective (k : ℕ+) (bs : ℕ) : Function.Injective (fecGroup k bs) :=
  fun _ _ h => congrArg FecGroup.groupId h

/-- **A symbol that the sender sends is of blocks that the capture device has handed over**
(`symbolBefore_of_sendsAt`). -/
theorem symbolBefore_of_sendsAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (hs : w.sender = cfg.sender) (n : ℕ) {s : H × Msg H R ℝ × CodedSend}
    (hsend : s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) :
    s.2.2 = .raw ∅ ∨ ∃ g i, s.2.2 = .fec (fecGroup p.fecK cfg.capBlock g) i
      ∧ SymbolBefore p ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext g i := by
  obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ := coded_step (adaptiveCodedSolution cfg p) w la n
  have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
      = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
        (((adaptiveCodedSolution cfg p).states w la n).views h
          ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
    rw [hv', handle_views_eq, hv]
  by_cases hh : h = cfg.sender
  · subst hh
    have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
      unfold HandlesAt
      rw [hviews, Function.update_self]
    rw [sendsAt_adaptive cfg p w la hat] at hsend
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hsend
    dsimp only
    rcases hcs : c.2.2 with _ | ⟨g, i⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨g, i, rfl, ?_⟩
      have hcand := mem_handlerCands_of_mem_sends hc
      rw [handlerCands, ite_eq_left rfl] at hcand
      rcases List.mem_append.1 hcand with h1 | h1
      · obtain ⟨a, ha, hac⟩ := List.mem_map.1 h1
        have hgi : a.2.2 = (g, i) := by
          have h2 := congrArg (fun x => x.2.2) hac
          dsimp only at h2
          rw [hcs] at h2
          exact Option.some.inj h2
        have h3 := audio_symbolBefore cfg p (hostAt cfg p w la n cfg.sender) _
          (fun x hx => by
            rw [(hostAt_sender cfg p w la hs n).1]
            exact (hostAt_sender cfg p w la hs n).2 x hx) a ha
        rw [← hostAt_succ cfg p w la hat, (hostAt_sender cfg p w la hs (n + 1)).1, hgi] at h3
        exact h3
      · obtain ⟨a, -, hac⟩ := List.mem_map.1 h1
        rw [← hac] at hcs
        exact absurd hcs nofun
  · have hnil : sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender = [] := by
      simp only [sendsAt, hviews, Function.update_of_ne (Ne.symm hh), ↓reduceIte]
    rw [hnil] at hsend
    exact absurd hsend List.not_mem_nil

/-- The number of blocks handed over does not decrease along the run. -/
theorem handedNext_mono {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) :
    Monotone fun n => (σ.states w la n).handedNext := by
  refine monotone_nat_of_le_succ fun n => ?_
  obtain ⟨h, obs, st', -, -, -, -, -, -, -, -, -, -, -, hnext, -⟩ := coded_step σ w la n
  rcases hnext with ⟨b, -, hb1, hb0⟩ | ⟨hb, -⟩
  · rw [hb1, hb0]
    exact Nat.le_succ b
  · exact hb.ge

/-- **Every block is handed over at a step of the run** (`handover_step`), in a run that passes
every true time: at that step the sender handles the handover, at its true time, and has counted
the blocks before it. -/
theorem handover_step (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (hs : w.sender = cfg.sender)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n) (b : ℕ) :
    ∃ n, HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
        (.handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b))
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n = w.source.handed b
      ∧ (hostAt cfg p w la n cfg.sender).capCount = b := by
  obtain ⟨N, hN⟩ := hpass (w.source.handed b)
  have hlt : b < ((adaptiveCodedSolution cfg p).states w la N).handedNext := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := ((adaptiveCodedSolution cfg p).eventTime_dueFrom w la N).1
    have h2 := w.source.handed_mono hle
    linarith
  have hex : ∃ n, ((adaptiveCodedSolution cfg p).states w la n).handedNext = b
      ∧ ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext ≠ b := by
    by_contra hnone
    simp only [not_exists, not_and, not_not] at hnone
    have hle : ∀ n, ((adaptiveCodedSolution cfg p).states w la n).handedNext ≤ b := by
      intro n
      induction n with
      | zero => exact Nat.zero_le b
      | succ n ih =>
        rcases Nat.lt_or_ge ((adaptiveCodedSolution cfg p).states w la n).handedNext b with h1 | h1
        · obtain ⟨h, obs, st', -, -, -, -, -, -, -, -, -, -, -, hnext, -⟩ :=
            coded_step (adaptiveCodedSolution cfg p) w la n
          rcases hnext with ⟨b', -, hb1, hb0⟩ | ⟨hb, -⟩
          · omega
          · omega
        · exact (hnone n (le_antisymm ih h1)).le
    exact absurd hlt (not_lt.2 (hle N))
  obtain ⟨n, hn, hn'⟩ := hex
  obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
    coded_step (adaptiveCodedSolution cfg p) w la n
  rcases hnext with ⟨b', hb', hb1, hb0⟩ | ⟨hb, -⟩
  · obtain rfl : b' = b := hb0.symm.trans hn
    obtain ⟨h1, h2, h3⟩ := hhand b' hb'
    refine ⟨n, ?_, h3, (hostAt_sender cfg p w la hs n).1.trans hn⟩
    unfold HandlesAt
    rw [hv', handle_views_eq, hv, h1, hs, Function.update_self, h2]
  · exact absurd (hb.trans hn) hn'

end Sender

/-! ## The timer events of a host -/

section TimerGrid

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **The timer that the algorithm sets at a timer event or at the first event of a host.** -/
theorem adaptiveCodedSolution_sets_timer (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (view : List (Event H R (Msg H R ℝ × CodedSend))) (e : Event H R (Msg H R ℝ × CodedSend))
    (he : isTimerEvent e = true ∨ view = []) :
    (adaptiveCodedSolution cfg p h (view ++ [e])).timers
      = [nextTimer Int.floor p.tick e.reading] := by
  rw [adaptiveCodedSolution_append]
  simp only [HostAction.toCodedAction, stepHost_timers_eq]
  rcases he with he | rfl
  · rcases e with ⟨ρ, obs⟩
    cases obs with
    | timer => simp [toHostEvent, toObs]
    | handed _ _ => exact absurd he Bool.false_ne_true
    | asked _ _ _ => exact absurd he Bool.false_ne_true
    | received _ _ _ _ => exact absurd he Bool.false_ne_true
  · simp [runHost, runHostStep, HostState.init, toHostEvent]

/-- The views and the timers after a step: the timers that stay, then those that the host sets. A
timer event fires a pending timer, which does not stay. -/
private theorem step_timers {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (n : ℕ) : ∃ (h : H) (obs : Observation H R (Msg × CodedSend)) (T : List (Timer H)),
      HandlesAt σ w la n h obs
      ∧ (∀ h', h' ≠ h → (σ.states w la (n + 1)).views h' = (σ.states w la n).views h')
      ∧ (σ.states w la (n + 1)).timers = T
        ++ (σ h ((σ.states w la n).views h
          ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).timers.filterMap (fun c =>
            if (w.clock h).read (σ.eventTime w la n) < c
            then ((w.clock h).timeAt c).map fun u => (⟨u, h⟩ : Timer H) else none)
      ∧ ((T = (σ.states w la n).timers ∧ isTimerEvent (⟨(w.clock h).read (σ.eventTime w la n),
          obs⟩ : Event H R (Msg × CodedSend)) = false)
        ∨ ∃ (q : ℕ) (u : Timer H), T = (σ.states w la n).timers.eraseIdx q
          ∧ (σ.states w la n).timers[q]? = some u ∧ u.host = h ∧ u.time = σ.eventTime w la n
          ∧ obs = .timer) := by
  obtain ⟨h, obs, hcase⟩ := step_eq_cases σ w la n
  have hmk : ∀ (T : List (Timer H)), (σ.states w la (n + 1)).views
        = Function.update (σ.states w la n).views h ((σ.states w la n).views h
          ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩]) →
      HandlesAt σ w la n h obs
        ∧ ∀ h', h' ≠ h → (σ.states w la (n + 1)).views h' = (σ.states w la n).views h' :=
    fun T hv => ⟨by rw [HandlesAt, hv, Function.update_self], fun h' hne => by
      rw [hv, Function.update_of_ne hne]⟩
  rcases hcase with ⟨-, hev, -, hs⟩ | ⟨r, -, hev, -, -, -, hs⟩ | ⟨q, -, hev, -, hs⟩
    | ⟨q, u, hu, huh, hut, rfl, hs⟩
  · obtain ⟨h1, h2⟩ := hmk [] (by rw [hs]; exact handle_views_eq σ w la _ _ _ _)
    exact ⟨h, obs, _, h1, h2, by rw [hs]; exact handle_timers_eq σ w la _ _ _ _,
      Or.inl ⟨rfl, hev⟩⟩
  · obtain ⟨h1, h2⟩ := hmk [] (by rw [hs]; exact handle_views_eq σ w la _ _ _ _)
    exact ⟨h, obs, _, h1, h2, by rw [hs]; exact handle_timers_eq σ w la _ _ _ _,
      Or.inl ⟨rfl, hev⟩⟩
  · obtain ⟨h1, h2⟩ := hmk [] (by rw [hs]; exact handle_views_eq σ w la _ _ _ _)
    exact ⟨h, obs, _, h1, h2, by rw [hs]; exact handle_timers_eq σ w la _ _ _ _,
      Or.inl ⟨rfl, hev⟩⟩
  · obtain ⟨h1, h2⟩ := hmk [] (by rw [hs]; exact handle_views_eq σ w la _ _ _ _)
    exact ⟨h, .timer, _, h1, h2, by rw [hs]; exact handle_timers_eq σ w la _ _ _ _,
      Or.inr ⟨q, u, rfl, hu, huh, hut, rfl⟩⟩

/-- Two entries of a list that satisfy a condition are the same when at most one entry does. -/
private theorem eq_of_countP_le_one {h : H} {T : List (Timer H)}
    (hone : T.countP (fun v => decide (v.host = h)) ≤ 1) {q : ℕ} {u' u : Timer H}
    (hq : T[q]? = some u') (hu' : u'.host = h) (hu : u ∈ T) (huh : u.host = h) : u = u' := by
  have hcount := countP_eraseIdx (fun v : Timer H => decide (v.host = h)) hq
  rw [ite_eq_left (by simpa using hu')] at hcount
  have hzero : (T.eraseIdx q).countP (fun v => decide (v.host = h)) = 0 := by omega
  obtain ⟨q', hq', rfl⟩ := List.getElem_of_mem hu
  by_cases hqq : q' = q
  · subst hqq
    rw [List.getElem?_eq_getElem hq'] at hq
    exact Option.some.inj hq
  · have hmem : T[q'] ∈ T.eraseIdx q := List.mem_eraseIdx_iff_getElem.mpr ⟨q', hq', hqq, rfl⟩
    exact absurd (by simpa using huh) (List.countP_eq_zero.1 hzero _ hmem)

/-- The timer that is set at a timer event or at the first event of a host is pending after the
step. -/
private theorem timer_set (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (htick : 0 < p.tick)
    (w : World H R) {h : H} (hreach : ∀ c : ℝ, ∃ t, (w.clock h).read t = c)
    (view : List (Event H R (Msg H R ℝ × CodedSend)))
    {e : Event H R (Msg H R ℝ × CodedSend)} (he : isTimerEvent e = true ∨ view = []) :
    ∃ u ∈ (adaptiveCodedSolution cfg p h (view ++ [e])).timers.filterMap (fun c =>
        if e.reading < c then ((w.clock h).timeAt c).map fun u => (⟨u, h⟩ : Timer H) else none),
      u.host = h ∧ (w.clock h).read u.time = nextTimer Int.floor p.tick e.reading := by
  have h1 := adaptiveCodedSolution_sets_timer cfg p h view e he
  have h2 := nextTimer_gt (now := e.reading) htick
  rcases hu : (w.clock h).timeAt (nextTimer Int.floor p.tick e.reading) with _ | t
  · obtain ⟨t, ht⟩ := hreach (nextTimer Int.floor p.tick e.reading)
    unfold Clock.timeAt at hu
    rw [dite_eq_left ⟨t, ht⟩] at hu
    exact absurd hu nofun
  · refine ⟨⟨t, h⟩, ?_, rfl, Clock.read_timeAt hu⟩
    rw [h1]
    simp only [List.filterMap_cons, List.filterMap_nil]
    rw [ite_eq_left h2, hu]
    exact List.mem_singleton_self _

/-- Along the run, a host with a view that is not empty has a pending timer, at a multiple of `tick`
of its clock, and has handled a timer event at all earlier multiples after one of its events. -/
private theorem pending_timer (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (htick : 0 < p.tick)
    (w : World H R) (la : ℕ+) {h : H} (hreach : ∀ c : ℝ, ∃ t, (w.clock h).read t = c) (n : ℕ)
    (hv : ((adaptiveCodedSolution cfg p).states w la n).views h ≠ []) :
    ∃ u ∈ ((adaptiveCodedSolution cfg p).states w la n).timers, u.host = h
      ∧ ∃ z₁ : ℤ, (w.clock h).read u.time = z₁ * p.tick ∧ ∀ z : ℤ, z < z₁ →
        (∃ n' < n, ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n' h obs
          ∧ (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n') < z * p.tick) →
        ∃ n' < n, HandlesAt (adaptiveCodedSolution cfg p) w la n' h .timer
          ∧ (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n') = z * p.tick := by
  set σ := adaptiveCodedSolution cfg p with hσ
  induction n with
  | zero => exact absurd rfl hv
  | succ n ih =>
    obtain ⟨h', obs, T, hat, hother, htimers, hT⟩ := step_timers σ w la n
    by_cases hh : h = h'
    · subst hh
      -- a timer set at this step
      have hset : (isTimerEvent (⟨(w.clock h).read (σ.eventTime w la n), obs⟩ :
            Event H R (Msg H R ℝ × CodedSend)) = true ∨ (σ.states w la n).views h = []) →
          ∃ u ∈ (σ.states w la (n + 1)).timers, u.host = h ∧ (w.clock h).read u.time
            = nextTimer Int.floor p.tick ((w.clock h).read (σ.eventTime w la n)) := by
        intro hcond
        obtain ⟨u, hu, hur⟩ := timer_set cfg p htick w hreach ((σ.states w la n).views h) hcond
        exact ⟨u, by rw [htimers]; exact List.mem_append_right _ hu, hur⟩
      -- a timer event at an earlier multiple, when another event of the host came before it
      have hearlier : ∀ {z₁ z : ℤ}, (σ.states w la n).views h ≠ [] → (∀ z : ℤ, z < z₁ →
          (∃ n' < n, ∃ obs, HandlesAt σ w la n' h obs
            ∧ (w.clock h).read (σ.eventTime w la n') < z * p.tick) →
          ∃ n' < n, HandlesAt σ w la n' h .timer
            ∧ (w.clock h).read (σ.eventTime w la n') = z * p.tick) → z < z₁ →
          (∃ n' < n + 1, ∃ obs, HandlesAt σ w la n' h obs
            ∧ (w.clock h).read (σ.eventTime w la n') < z * p.tick) →
          ∃ n' < n + 1, HandlesAt σ w la n' h .timer
            ∧ (w.clock h).read (σ.eventTime w la n') = z * p.tick := by
        rintro z₁ z hnil hall hz ⟨n', hn', obs', hat', hlt⟩
        obtain ⟨n₁, hn₁, obs₁, hat₁⟩ := exists_handlesAt σ w la n h hnil
        have hlt₁ : (w.clock h).read (σ.eventTime w la n₁) < z * p.tick ∨ n' < n := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn') with h1 | rfl
          · exact Or.inr h1
          · exact Or.inl (lt_of_le_of_lt ((w.clock h).strictMono.monotone
              (CodedSolution.eventTime_mono σ w la hn₁.le)) hlt)
        obtain ⟨n₂, hn₂, h2, h3⟩ := hall z hz (hlt₁.elim (fun h1 => ⟨n₁, hn₁, obs₁, hat₁, h1⟩)
          fun h1 => ⟨n', h1, obs', hat', hlt⟩)
        exact ⟨n₂, hn₂.trans (Nat.lt_succ_self n), h2, h3⟩
      rcases hT with ⟨rfl, hev⟩ | ⟨q, u', rfl, hq, hu'h, hu't, rfl⟩
      · by_cases hnil : (σ.states w la n).views h = []
        · -- the first event of the host
          obtain ⟨u, hu, huh, hur⟩ := hset (Or.inr hnil)
          refine ⟨u, hu, huh, _, hur, fun z hz ⟨n', hn', obs', hat', hlt⟩ => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn') with h1 | rfl
          · exact absurd hnil (views_ne_nil_of_handlesAt hat' h1)
          · have h2 : (z : ℝ) ≤ (w.clock h).read (σ.eventTime w la n') / p.tick :=
              Int.le_floor.1 (Int.lt_add_one_iff.1 hz)
            rw [le_div_iff₀ htick] at h2
            exact absurd hlt (not_lt.2 h2)
        · -- another event than a timer event
          obtain ⟨u, hu, huh, z₁, hz₁, hall⟩ := ih hnil
          exact ⟨u, by rw [htimers]; exact List.mem_append_left _ hu, huh, z₁, hz₁,
            fun z hz => hearlier hnil hall hz⟩
      · -- a timer event of the host
        have hnil : (σ.states w la n).views h ≠ [] :=
          ((timerSpacing_run cfg p htick w la h n).1 u' (List.mem_of_getElem? hq) hu'h).1
        obtain ⟨u, hu, huh, z₁, hz₁, hall⟩ := ih hnil
        have hone : (σ.states w la n).timers.countP (fun v => decide (v.host = h)) ≤ 1 :=
          (timerSpacing_run cfg p htick w la h n).2
        obtain rfl := eq_of_countP_le_one hone hq hu'h hu huh
        have hnowz : (w.clock h).read (σ.eventTime w la n) = z₁ * p.tick := by
          rw [← hz₁, hu't]
        obtain ⟨u₂, hu₂, hu₂h, hu₂r⟩ := hset (Or.inl rfl)
        rw [hnowz, nextTimer_grid htick] at hu₂r
        refine ⟨u₂, hu₂, hu₂h, z₁ + 1, hu₂r, fun z hz hex => ?_⟩
        rcases Int.lt_or_eq_of_le (Int.lt_add_one_iff.1 hz) with h1 | rfl
        · exact hearlier hnil hall h1 hex
        · exact ⟨n, Nat.lt_succ_self n, hat, hnowz⟩
    · rw [hother h hh] at hv
      obtain ⟨u, hu, huh, z₁, hz₁, hall⟩ := ih hv
      refine ⟨u, ?_, huh, z₁, hz₁, fun z hz ⟨n', hn', obs', hat', hlt⟩ => ?_⟩
      · rw [htimers]
        refine List.mem_append_left _ ?_
        rcases hT with ⟨rfl, -⟩ | ⟨q, u', rfl, hq, hu'h, -, -⟩
        · exact hu
        · obtain ⟨q', hq', rfl⟩ := List.getElem_of_mem hu
          refine List.mem_eraseIdx_iff_getElem.mpr ⟨q', hq', fun hqq => hh ?_, rfl⟩
          subst hqq
          rw [List.getElem?_eq_getElem hq'] at hq
          rw [← huh, Option.some.inj hq, hu'h]
      · have hn'' : n' < n := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn') with h1 | rfl
          · exact h1
          · have hlen := congrArg List.length (hat'.symm.trans (hother h hh))
            rw [List.length_append, List.length_singleton] at hlen
            omega
        obtain ⟨n₂, hn₂, h2, h3⟩ := hall z hz ⟨n', hn'', obs', hat', hlt⟩
        exact ⟨n₂, hn₂.trans (Nat.lt_succ_self n), h2, h3⟩

/-- **A host handles a timer event whenever its clock reads a multiple of `tick`**
(`timer_on_grid`), after its first event, in a run that passes every true time: the times of these
events are times of the host's clock and do not depend on the messages. -/
theorem timer_on_grid (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (htick : 0 < p.tick)
    (w : World H R) (la : ℕ+) {h : H} (hreach : ∀ c : ℝ, ∃ t, (w.clock h).read t = c)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n) {n₀ : ℕ}
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n₀ h obs) {z : ℤ}
    (hz : (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n₀) < z * p.tick) :
    ∃ n, HandlesAt (adaptiveCodedSolution cfg p) w la n h .timer
      ∧ (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n) = z * p.tick := by
  obtain ⟨t, ht⟩ := hreach (z * p.tick)
  obtain ⟨N, hN⟩ := hpass t
  have hNn : n₀ < max N (n₀ + 1) := lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right _ _)
  obtain ⟨u, hu, huh, z₁, hz₁, hall⟩ := pending_timer cfg p htick w la hreach (max N (n₀ + 1))
    (views_ne_nil_of_handlesAt hat hNn)
  have h1 := ((adaptiveCodedSolution cfg p).eventTime_dueFrom w la (max N (n₀ + 1))).2.2.2 u hu
  have h2 : (adaptiveCodedSolution cfg p).eventTime w la N
      ≤ (adaptiveCodedSolution cfg p).eventTime w la (max N (n₀ + 1)) :=
    CodedSolution.eventTime_mono _ w la (le_max_left _ _)
  have h3 : (z : ℝ) * p.tick < z₁ * p.tick := by
    rw [← ht, ← hz₁]
    exact (w.clock h).strictMono (by linarith)
  have h4 : z < z₁ := by
    have := lt_of_mul_lt_mul_right h3 htick.le
    exact_mod_cast this
  obtain ⟨n, -, hn⟩ := hall z h4 ⟨n₀, hNn, obs, hat, hz⟩
  exact ⟨n, hn⟩

end TimerGrid

end Unisono.Solutions.Adaptive

end
