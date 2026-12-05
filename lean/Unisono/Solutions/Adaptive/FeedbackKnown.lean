/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunInFlight
public import Unisono.Solutions.Adaptive.LaneRoom
public import Unisono.Solutions.Adaptive.RunArqDeliveryBound

/-!
# What the sender knows after a feedback message

A host other than the sender reports the outcomes that it has recorded in feedback messages, which
it sends at its timer events. This file shows, in every run of the adaptive algorithm, what one
window of time gives the sender.

* `foldl_keepLarger_ge`, `sender_total_of_feedback`: after the sender handles a feedback message,
  it holds at least as many outcomes of a speaker as the message reports.
* `timer_stats_sent`: at a timer event, a host other than the sender that has recorded an outcome
  sends a feedback message, when its lane to the sender has room.
* `nextBlock_mono`: the newest block that a host other than the sender knows of never decreases.
* `feedback_window_known`: when the clock of the host of a speaker reads a multiple of the timer
  period in a window, and the first feedback message of the host in the window is neither dropped
  nor late, then from the end of the window plus the bound of the delay on, the sender holds every
  outcome that the host had recorded at some step `ν`; and at step `ν` the host knows of every
  block that it knew of before the window.

What this file does not show: how often such a window occurs. That depends on the world.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport

/-! ## One event -/

section OneEvent

variable {H : Type} {R : ℕ}

/-- **After the reports of a list, the statistics of a speaker have recorded at least as many
outcomes as each of its reports** (`foldl_keepLarger_ge`). -/
theorem foldl_keepLarger_ge (stats : List (Fin R × SpeakerStats)) (acc : Fin R → SpeakerStats)
    {x : Fin R × SpeakerStats} (hx : x ∈ stats) :
    x.2.total ≤ (stats.foldl keepLarger acc x.1).total := by
  induction stats generalizing acc with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · refine le_trans ?_ (foldl_keepLarger ys (keepLarger acc x) x.1).2
      unfold keepLarger
      split_ifs with hle
      · rw [Function.update_self]
      · exact (not_le.1 hle).le
    · exact ih _ hx'

variable [DecidableEq H]

/-- A report at the sender: the statistics of a speaker have recorded at least as many outcomes
as each of its entries. -/
theorem stepReceived_feedback_ge (toNat : ℝ → ℕ) (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (now : ℝ) (origin : H) (ep : ℕ)
    (miss : List ℕ) (stats : List (Fin R × SpeakerStats)) (brought : List ℕ) (stamp : ℝ)
    {x : Fin R × SpeakerStats} (hx : x ∈ stats) :
    x.2.total ≤ ((stepReceived toNat cfg p cfg.sender st now origin (.feedback ep miss stats)
      brought stamp).state.epochStats x.1).total := by
  unfold stepReceived
  dsimp only
  split_ifs with hh
  · rw [receiveFeedback_epochStats]
    exact foldl_keepLarger_ge stats _ hx
  · exact absurd rfl hh

/-- **A report at the sender** (`stepHost_feedback_ge`): the statistics of a speaker have
recorded at least as many outcomes as each of its entries. -/
theorem stepHost_feedback_ge (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (now : ℝ) (origin : H) (ep : ℕ) (miss : List ℕ)
    (stats : List (Fin R × SpeakerStats)) (brought : List ℕ) (stamp : ℝ)
    {x : Fin R × SpeakerStats} (hx : x ∈ stats) :
    x.2.total ≤ ((stepHost Nat.floor Int.floor cfg p cfg.sender st
      ⟨now, .received origin (.feedback ep miss stats) brought stamp⟩).1.epochStats x.1).total :=
  stepReceived_feedback_ge Nat.floor cfg p
    (if st.ticking then st else { st with epochStart := now }) now origin ep miss stats brought
    stamp hx

/-- **A timer event reports the outcomes recorded** (`timer_stats_sent`): when a host other than
the sender handles a timer event, has recorded an outcome of one of its speakers, and its
dedicated `.timerFeedback` lane to the sender has room for one message, it sends feedback. -/
theorem timer_stats_sent {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {h : H}
    (hh : h ≠ cfg.sender) {st : HostState H R ℝ} {now : ℝ} {r : Fin R} (hr : cfg.host r = h)
    (hpos : 0 < (st.epochStats r).total)
    (hroom : HasRoom cfg p st.log now .timerFeedback cfg.sender 1 0) :
    ∃ epoch miss stats, (cfg.sender, Msg.feedback epoch miss stats, none)
      ∈ (stepHost Nat.floor Int.floor cfg p h st ⟨now, .timer⟩).2.sends := by
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hstats0 : st0.epochStats = st.epochStats := by rw [hst0]; split_ifs <;> rfl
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
    have hany : ((cfg.speakersOn h).any fun r => decide (0 < (st0.epochStats r).total))
        = true := by
      rw [List.any_eq_true]
      exact ⟨r, (mem_speakersOn cfg).2 hr, by rw [hstats0]; exact decide_eq_true hpos⟩
    have hfb : (if (!(cfg.speakersOn h).any fun r => decide (0 < (st0.epochStats r).total)) = true
          ∧ st0.missing.isEmpty = true then ([] : List (H × Msg H R ℝ))
        else [(cfg.sender, Msg.feedback st0.epochId st0.missing stats)])
        = [(cfg.sender, Msg.feedback st0.epochId st0.missing stats)] :=
      ite_eq_right fun hcon => by
        rw [hany] at hcon
        exact Bool.false_ne_true hcon.1
    rw [← hfb]
    unfold handlerOutcome
    dsimp only
    rw [← hst0]
    unfold stepTimer
    simp only [hh, ↓reduceIte]
    rfl
  refine ⟨st0.epochId, st0.missing, stats, ?_⟩
  refine mem_sends_of_ctrl hh (c := (cfg.sender, Msg.feedback st0.epochId st0.missing stats))
    (l := .timerFeedback) ?_ rfl (n := 1) ?_ hroom
  · rw [hctrl]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · rw [hctrl, List.filter_append, List.filter_append, List.filter_append, List.length_append,
      List.length_append, List.length_append]
    have h4 : (pg.filter fun x => decide (x.2.lane = .timerFeedback ∧ x.1 = cfg.sender)) = [] := by
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      rw [hpg, List.mem_filterMap] at hx
      obtain ⟨d, -, hd⟩ := hx
      simp only [Option.map_eq_some_iff] at hd
      obtain ⟨e, -, rfl⟩ := hd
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

end OneEvent

/-! ## The run -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- **After the sender handles a feedback message, it holds at least as many outcomes of a
speaker as the message reports** (`sender_total_of_feedback`). -/
theorem sender_total_of_feedback {n : ℕ} {origin : H} {ep : ℕ} {miss : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {cs : CodedSend} {fr : Finset ℕ} {stamp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.received origin (.feedback ep miss stats, cs) fr stamp))
    {x : Fin R × SpeakerStats} (hx : x ∈ stats) {n' : ℕ} (hn : n < n') :
    x.2.total ≤ ((hostAt cfg p w la n' cfg.sender).epochStats x.1).total := by
  have h1 : x.2.total ≤ ((hostAt cfg p w la (n + 1) cfg.sender).epochStats x.1).total := by
    rw [hostAt_succ cfg p w la hat]
    exact stepHost_feedback_ge cfg p _ _ origin ep miss stats _ stamp hx
  exact h1.trans (sender_total_mono cfg p w la x.1 (Nat.succ_le_of_lt hn))

/-- **The newest block that a host other than the sender knows of never decreases**
(`nextBlock_mono`). -/
theorem nextBlock_mono {j : H} (hj : j ≠ cfg.sender) :
    Monotone fun n => nextBlock (hostAt cfg p w la n j) :=
  monotone_nat_of_le_succ fun n => by
    change nextBlock (hostAt cfg p w la n j) ≤ nextBlock (hostAt cfg p w la (n + 1) j)
    unfold nextBlock
    rcases rxMax_succ_cases (cfg := cfg) (p := p) (w := w) (la := la) hj n with
      ⟨_, seq, _, _, _, _, _, _, fr, _, -, hmax⟩ | hmax
    · rw [hmax]
      cases hM : (hostAt cfg p w la n j).rxMax with
      | none => exact Nat.zero_le _
      | some M =>
        simp only [Option.map_some, Option.getD_some, topAfter, hM]
        exact Nat.succ_le_succ (le_max_right _ _)
    · rw [hmax]

/-- The state of a host that has handled no event is the first one. -/
theorem hostAt_eq_zero_of_not {h : H} {n : ℕ}
    (hnot : ∀ n' < n, ¬ ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n' h obs) :
    hostAt cfg p w la n h = hostAt cfg p w la 0 h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hostAt_succ_of_not cfg p w la n h (hnot n (Nat.lt_succ_self n))]
    exact ih fun n' hn' => hnot n' (hn'.trans (Nat.lt_succ_self n))

variable {cfg p w la} {m : Told H R} {f : Member m} {d : Draw H R}

/-- **What one window of time gives the sender** (`feedback_window_known`). Suppose that the
clock of the host of speaker `r`, which is not the sender, reads a multiple of the timer period
at a time from `T` to before `T + σ`, that the first feedback message that the host sends to the
sender in this window is neither dropped nor has a jitter above `J`, and that a message sent in
the window with such a draw is not lost and is observed at most `Δ` after it is sent. Then there
is a step `ν` before every step from `T + σ` on such that every step before time `T` at which the
host handles an event is before `ν`, and the sender holds every outcome that the host had recorded
at `ν` at every step after `T + σ + Δ`. -/
theorem feedback_window_known (hR : RunOfDraw f cfg p w la d) (htick : 0 < p.tick) {r : Fin R}
    (hh : cfg.host r ≠ cfg.sender) (hroom : ⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.fbMsgs)
    (hmax : 0 ≤ p.maxLat) {T σ Δ J : ℝ} {z : ℤ}
    (hz₀ : (w.clock (cfg.host r)).read T ≤ z * p.tick)
    (hz₁ : z * p.tick < (w.clock (cfg.host r)).read (T + σ))
    (hbad : ¬ FirstBad cfg p w la d J (cfg.host r) cfg.sender feedbackContent T (T + σ))
    (hdel : ∀ t q, T ≤ t → t ≤ T + σ → d.dropped (cfg.host r) cfg.sender q = false →
      d.pktJitter (cfg.host r) cfg.sender q ≤ J →
      ¬ d.lost f (cfg.host r) cfg.sender t q
        ∧ d.observed f (cfg.host r) cfg.sender t q ≤ t + Δ) :
    ∃ ν, (∀ n, T + σ ≤ (adaptiveCodedSolution cfg p).eventTime w la n → ν ≤ n)
      ∧ (∀ n' obs, HandlesAt (adaptiveCodedSolution cfg p) w la n' (cfg.host r) obs →
        (adaptiveCodedSolution cfg p).eventTime w la n' < T → n' < ν)
      ∧ ∀ n, T + σ + Δ < (adaptiveCodedSolution cfg p).eventTime w la n →
        (netList cfg p w la ν r).length
          ≤ ((hostAt cfg p w la n cfg.sender).epochStats r).total := by
  set sol := adaptiveCodedSolution cfg p with hsol
  have hmono : ∀ {a b : ℕ}, a ≤ b → sol.eventTime w la a ≤ sol.eventTime w la b :=
    fun hab => CodedSolution.eventTime_mono sol w la hab
  have hread : ∀ (h : H) (c : ℝ), ∃ t, (w.clock h).read t = c := fun h c =>
    ⟨d.timeOf f h c, by rw [hR.clock]; exact hR.regular.reading_timeOf h c⟩
  have hlen : ∀ n, (netList cfg p w la n r).length = (ownStats cfg p w la n r).total :=
    fun n => by rw [ownStats_eq, epochStatsOfList_total hmax, obsList, List.length_map]
  have hsm := (w.clock (cfg.host r)).strictMono
  by_cases hev : ∃ n₀ obs, HandlesAt sol w la n₀ (cfg.host r) obs
      ∧ (w.clock (cfg.host r)).read (sol.eventTime w la n₀) < z * p.tick
  swap
  · refine ⟨0, fun n _ => Nat.zero_le n, fun n' obs hat hn' => ?_, fun n _ => ?_⟩
    · exact absurd ⟨n', obs, hat, lt_of_lt_of_le (hsm hn') hz₀⟩ hev
    · have h1 : netList cfg p w la 0 r = [] := rfl
      rw [h1]
      exact Nat.zero_le _
  obtain ⟨n₀, obs, hat₀, hlt₀⟩ := hev
  obtain ⟨n₁, hat₁, hrd₁⟩ := timer_on_grid cfg p htick w la (hread _) hR.passes hat₀ hlt₀
  have hT₁ : T ≤ sol.eventTime w la n₁ := hsm.le_iff_le.1 (by rw [hrd₁]; exact hz₀)
  have hT₂ : sol.eventTime w la n₁ < T + σ := hsm.lt_iff_lt.1 (by rw [hrd₁]; exact hz₁)
  by_cases hpos : 0 < (ownStats cfg p w la n₁ r).total
  swap
  · refine ⟨n₁, fun n hn => ?_, fun n' _ _ hn' => ?_, fun n _ => ?_⟩
    · by_contra hc
      linarith [hmono (not_le.1 hc).le]
    · by_contra hc
      linarith [hmono (not_lt.1 hc)]
    · rw [hlen, Nat.eq_zero_of_not_pos hpos]
      exact Nat.zero_le _
  have hrm := always_hasRoom_timerFeedback hread htick hh hroom hat₁
  obtain ⟨ep, miss, stats, hmem⟩ := timer_stats_sent hh rfl hpos hrm
  have hsend : (cfg.sender, Msg.feedback ep miss stats, codedSendOf p.fecK cfg.capBlock none)
      ∈ sendsAt sol w la n₁ (cfg.host r) := by
    rw [sendsAt_adaptive cfg p w la hat₁]
    exact List.mem_map.2 ⟨_, hmem, rfl⟩
  obtain ⟨l, hl⟩ := List.getElem?_of_mem hsend
  have hsent : SentIn sol w la (cfg.host r) cfg.sender feedbackContent T (T + σ) n₁ l :=
    ⟨⟨_, hl, rfl, ⟨ep, miss, stats, rfl⟩⟩, hT₁, hT₂⟩
  obtain ⟨n₂, l₂, s, hs, hsd, ⟨ep₂, miss₂, stats₂, hs2⟩, hn₂, hT₂', hdrop, hjit⟩ :=
    first_of_sentIn hsent hbad
  have hs' := List.mem_of_getElem? hs
  obtain ⟨obs₂, hat₂⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hs')
  rw [sendsAt_adaptive cfg p w la hat₂, List.mem_map] at hs'
  obtain ⟨x, hx, hxs⟩ := hs'
  have hx1 : x.2.1 = Msg.feedback ep₂ miss₂ stats₂ := by rw [← hs2, ← hxs]
  obtain ⟨-, hst⟩ := stepHost_sends_feedback cfg p _ _ _ hx hx1
  have hmem₂ : (r, ownStats cfg p w la n₂ r) ∈ stats₂ := by
    rw [hst]
    exact List.mem_map.2 ⟨r, (mem_speakersOn cfg).2 rfl, rfl⟩
  have hle₂ : sol.eventTime w la n₂ ≤ sol.eventTime w la n₁ := hmono hn₂
  obtain ⟨hnl, hobs⟩ := hdel _ _ hT₂' (hle₂.trans hT₂.le) hdrop hjit
  obtain ⟨n₃, cs, fr, stamp, -, hat₃, ht₃⟩ := handled_of_not_lost hR hs hsd hnl
  rw [hs2] at hat₃
  refine ⟨n₂, fun n hn => ?_, fun n' _ _ hn' => ?_, fun n hn => ?_⟩
  · by_contra hc
    linarith [hmono (not_le.1 hc).le]
  · by_contra hc
    linarith [hmono (not_lt.1 hc)]
  · rw [hlen]
    have hlt : n₃ < n := by
      by_contra hc
      linarith [hmono (not_lt.1 hc)]
    exact sender_total_of_feedback cfg p w la hat₃ hmem₂ hlt

end Run

end Unisono.Solutions.Adaptive
