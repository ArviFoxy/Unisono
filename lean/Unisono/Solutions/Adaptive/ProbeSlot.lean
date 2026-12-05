/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunClockTail
public import Unisono.Solutions.Adaptive.SlotDelivery
public import Unisono.Solutions.Adaptive.RunTimerBlocks

/-!
# A clean exchange of probes in a quiet slot

A host `i` pings every peer at every timer event, and a peer `j` answers the newest ping that it
holds at every one of its own timer events. This file shows what one quiet slot of time gives the
run of the algorithm: an exchange whose two messages are delayed by little more than the least
delays of their directions.

* `Draw.QuietWindow.calm`, `Draw.clean_message`, `Draw.QuietWindow.clean_fwd`,
  `Draw.QuietWindow.clean_bwd`: on the second half of a quiet window, a message between the two
  hosts whose own jitter is at most `ε / 8` and that is not dropped is not lost, is handled when it
  reaches the kernel of its receiver, and takes at most the least delay plus `ε / 2`.
* `handlesAt_timer_fires`, `timer_reading_grid`, `sendsAt_probe_spec`, `timer_sends_ping`,
  `timer_sends_pong`: the pings and the pongs of the run are sent at timer events, whose readings
  are multiples of the timer period, and every timer event sends them.
* `hostAt_pend_mono`, `hostAt_pend_of_ping`, `hostAt_pend_sound`: the newest ping that a host
  holds of a peer stays or is replaced by a strictly newer one, and it is a ping of the draw.
* `quiet_slot_exchange`: in a quiet window, if the first ping that `i` sends to `j` from a time
  `s₁` of its timer grid on and the first pong that `j` sends to `i` from `s₁` plus the least
  forward delay plus `ε` on are neither dropped nor have a jitter above `ε / 8`, then `i` handles
  a pong of an exchange whose ping was sent at `s₁` or later, with a forward delay of at most the
  least one plus `ε + (e^κ - e^(-κ)) tick` and a backward delay of at most the least one plus
  `ε / 2`, where `κ` is the clock tolerance.

What this file does not show: how often such a slot occurs, and that the host keeps the
observation of the exchange until it uses it.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open Unisono.Solutions.Optimal.ExactLaplacian hiding abs_grounded_le lapApply_sub_add_eq

/-! ## Messages on the second half of a quiet window -/

section Quiet

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-- **A quiet window is calm on its second half** (`Draw.QuietWindow.calm`): at every time of the
second half of the slot, the nine pause, outage and storm processes between the two hosts have no
backlog and the six shared jitters are at most `ε / 8`. -/
theorem _root_.Unisono.Solutions.Optimal.V2.Draw.QuietWindow.calm
    (hd : d.Shaped f) {i j : H} {a Δ ε : ℝ} {redraw : Fin 6 → Bool}
    (hΔ : 0 ≤ Δ) (h : Draw.QuietWindow d i j a Δ ε redraw) {u : ℝ} (hu₁ : a + Δ ≤ u)
    (hu₂ : u ≤ a + 2 * Δ) :
    (GenerativeWorld.backlog (d.hostPaused i) u = 0
      ∧ GenerativeWorld.backlog (d.hostPaused j) u = 0
      ∧ GenerativeWorld.backlog (d.linkPaused i j) u = 0
      ∧ GenerativeWorld.backlog (d.linkPaused j i) u = 0
      ∧ GenerativeWorld.backlog (d.outage i j) u = 0
      ∧ GenerativeWorld.backlog (d.outage j i) u = 0
      ∧ GenerativeWorld.backlog (d.mediumStorm i) u = 0
      ∧ GenerativeWorld.backlog (d.mediumStorm j) u = 0
      ∧ GenerativeWorld.backlog d.channelStorm u = 0)
    ∧ (d.txJitter i u ≤ ε / 8 ∧ d.txJitter j u ≤ ε / 8 ∧ d.jitter i j u ≤ ε / 8
      ∧ d.jitter j i u ≤ ε / 8 ∧ d.rxJitter i u ≤ ε / 8 ∧ d.rxJitter j u ≤ ε / 8) := by
  have hzero : ∀ p, GenerativeWorld.backlog (pairEpisodePath i j p d) u = 0 := fun p =>
    backlog_eq_zero_of_slot (pairEpisodePath_monotone hd i j p) hΔ (h.backlog p) (h.flat p) hu₁
      hu₂
  have hjit : ∀ c, pairLevel i j c d ⌊pairCount i j c d u⌋ ≤ ε / 8 := by
    intro c
    cases hr : redraw c
    · exact h.levelAll c hr _
    · have hmono := pairCount_monotone hd i j c
      have e : pairCount i j c d u = pairCount i j c d (a + Δ) :=
        le_antisymm ((h.still c hr) ▸ hmono hu₂) (hmono hu₁)
      rw [e]
      exact h.level c hr
  exact ⟨⟨hzero 0, hzero 1, hzero 2, hzero 3, hzero 4, hzero 5, hzero 6, hzero 7, hzero 8⟩,
    hjit 0, hjit 1, hjit 2, hjit 3, hjit 4, hjit 5⟩

/-- **A good message over a calm stretch** (`Draw.clean_message`). In a shaped draw, let the
pauses of the two hosts, the pauses and outages of the link from `x` to `y`, the shared-medium
storm of `x` and the channel storm have no backlog from `s` to `s + T`, and let the transmit
jitter of `x`, the jitter of the link and the receive jitter of `y` be at most `ε / 8` there. Let
`T` hold the least delay plus `ε / 2` and the time until the message accesses the channel. Then a
message sent at `s` that is not dropped and has own jitter at most `ε / 8` is not lost, is
observed when it reaches the kernel of `y`, and reaches it at most the least delay plus `ε / 2`
after `s`. -/
theorem Draw.clean_message (hd : d.Shaped f) {x y : H} {s T ε : ℝ} {q : ℕ} (hε : 0 ≤ ε)
    (hT : Draw.leastDelay d f x y + ε / 2 ≤ T) (hTc : Draw.leastDelay d f x m.sender ≤ T)
    (hz : ∀ u, s ≤ u → u ≤ s + T →
      GenerativeWorld.backlog (d.hostPaused x) u = 0
        ∧ GenerativeWorld.backlog (d.linkPaused x y) u = 0
        ∧ GenerativeWorld.backlog (d.outage x y) u = 0
        ∧ GenerativeWorld.backlog (d.mediumStorm x) u = 0
        ∧ GenerativeWorld.backlog d.channelStorm u = 0
        ∧ GenerativeWorld.backlog (d.hostPaused y) u = 0)
    (hj : ∀ u, s ≤ u → u ≤ s + T →
      d.txJitter x u ≤ ε / 8 ∧ d.jitter x y u ≤ ε / 8 ∧ d.rxJitter y u ≤ ε / 8)
    (hpkt : d.pktJitter x y q ≤ ε / 8) (hdrop : d.dropped x y q = false) :
    ¬ d.lost f x y s q ∧ d.observed f x y s q = d.reaches f x y s q
      ∧ d.reaches f x y s q ≤ s + Draw.leastDelay d f x y + ε / 2 := by
  have hF0 := Draw.leastDelay_nonneg hd x y
  have hc0 := Draw.leastDelay_nonneg hd x m.sender
  obtain ⟨hhx, hlxy, hoxy, hsx, -, -⟩ := hz s le_rfl (by linarith)
  obtain ⟨htx, hjxy, -⟩ := hj s le_rfl (by linarith)
  have hleave : d.leaves x s = s := by rw [Draw.leaves, hhx, add_zero]
  have hrel : d.released x y s = s := by rw [Draw.released, hleave, hlxy, add_zero]
  have hci : GenerativeWorld.backlog d.channelStorm (d.channelTime f x s) = 0 := by
    have hct : d.channelTime f x s = s + Draw.leastDelay d f x m.sender := by
      rw [Draw.channelTime, hleave, Draw.leastDelay]
    rw [hct]
    exact (hz _ (by linarith) (by linarith)).2.2.2.2.1
  have harr : d.arrivesAtRx f x y s q = s + Draw.leastDelay d f x y + d.txJitter x s
      + d.jitter x y s + d.pktJitter x y q := by
    unfold Draw.arrivesAtRx Draw.leastDelay
    dsimp only
    rw [hrel, hleave, hsx, hci]
    simp only [lt_irrefl, ite_false]
    ring
  have htx0 := Draw.txJitter_nonneg hd x s
  have hj0 := Draw.jitter_nonneg hd x y s
  have hp0 := hd.pktJitter_nonneg x y q
  have harr_ge : s ≤ d.arrivesAtRx f x y s q := by linarith
  have harr_le : d.arrivesAtRx f x y s q ≤ s + T := by linarith
  obtain ⟨-, -, hrxy⟩ := hj _ harr_ge harr_le
  have hrx0 := Draw.rxJitter_nonneg hd y (d.arrivesAtRx f x y s q)
  have hreach : d.reaches f x y s q
      = d.arrivesAtRx f x y s q + d.rxJitter y (d.arrivesAtRx f x y s q) := rfl
  have ha_ge : s ≤ d.reaches f x y s q := by linarith
  have ha_le : d.reaches f x y s q ≤ s + Draw.leastDelay d f x y + ε / 2 := by linarith
  have hhy := (hz _ ha_ge (by linarith)).2.2.2.2.2
  refine ⟨?_, by rw [Draw.observed, hhy, add_zero], ha_le⟩
  unfold Draw.lost
  rintro (h | h | ⟨h | h, -⟩)
  · rw [hrel, hoxy] at h
    exact lt_irrefl _ h
  · rw [hdrop] at h
    exact Bool.false_ne_true h
  · rw [hleave, hsx] at h
    exact lt_irrefl _ h
  · rw [hci] at h
    exact lt_irrefl _ h

/-- **A good message from `i` to `j` on the second half of a quiet window**
(`Draw.QuietWindow.clean_fwd`). -/
theorem _root_.Unisono.Solutions.Optimal.V2.Draw.QuietWindow.clean_fwd
    (hd : d.Shaped f) {i j : H} {a Δ ε : ℝ}
    {redraw : Fin 6 → Bool} (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) (h : Draw.QuietWindow d i j a Δ ε redraw)
    {s T : ℝ} {q : ℕ} (hs₁ : a + Δ ≤ s) (hs₂ : s + T ≤ a + 2 * Δ)
    (hT : Draw.leastDelay d f i j + ε / 2 ≤ T) (hTc : Draw.leastDelay d f i m.sender ≤ T)
    (hpkt : d.pktJitter i j q ≤ ε / 8) (hdrop : d.dropped i j q = false) :
    ¬ d.lost f i j s q ∧ d.observed f i j s q = d.reaches f i j s q
      ∧ d.reaches f i j s q ≤ s + Draw.leastDelay d f i j + ε / 2 :=
  Draw.clean_message hd hε hT hTc (fun u hu₁ hu₂ => by
    obtain ⟨⟨h1, h2, h3, -, h5, -, h7, -, h9⟩, -⟩ :=
      h.calm hd hΔ (by linarith : a + Δ ≤ u) (by linarith)
    exact ⟨h1, h3, h5, h7, h9, h2⟩) (fun u hu₁ hu₂ => by
    obtain ⟨-, k1, -, k3, -, -, k6⟩ := h.calm hd hΔ (by linarith : a + Δ ≤ u) (by linarith)
    exact ⟨k1, k3, k6⟩) hpkt hdrop

/-- **A good message from `j` to `i` on the second half of a quiet window**
(`Draw.QuietWindow.clean_bwd`). -/
theorem _root_.Unisono.Solutions.Optimal.V2.Draw.QuietWindow.clean_bwd
    (hd : d.Shaped f) {i j : H} {a Δ ε : ℝ}
    {redraw : Fin 6 → Bool} (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) (h : Draw.QuietWindow d i j a Δ ε redraw)
    {s T : ℝ} {q : ℕ} (hs₁ : a + Δ ≤ s) (hs₂ : s + T ≤ a + 2 * Δ)
    (hT : Draw.leastDelay d f j i + ε / 2 ≤ T) (hTc : Draw.leastDelay d f j m.sender ≤ T)
    (hpkt : d.pktJitter j i q ≤ ε / 8) (hdrop : d.dropped j i q = false) :
    ¬ d.lost f j i s q ∧ d.observed f j i s q = d.reaches f j i s q
      ∧ d.reaches f j i s q ≤ s + Draw.leastDelay d f j i + ε / 2 :=
  Draw.clean_message hd hε hT hTc (fun u hu₁ hu₂ => by
    obtain ⟨⟨h1, h2, -, h4, -, h6, -, h8, h9⟩, -⟩ :=
      h.calm hd hΔ (by linarith : a + Δ ≤ u) (by linarith)
    exact ⟨h2, h4, h6, h8, h9, h1⟩) (fun u hu₁ hu₂ => by
    obtain ⟨-, -, k2, -, k4, k5, -⟩ := h.calm hd hΔ (by linarith : a + Δ ≤ u) (by linarith)
    exact ⟨k2, k4, k5⟩) hpkt hdrop

end Quiet

/-! ## The pings and the pongs of the run -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **A timer event is a timer that fires** (`handlesAt_timer_fires`): when a host handles a timer
event at a step, one of its pending timers is due at the time of the step. -/
theorem handlesAt_timer_fires {Msg' : Type} (σ : CodedSolution H R Msg') (w : World H R)
    (la : ℕ+) {n : ℕ} {h : H} (hat : HandlesAt σ w la n h .timer) :
    ∃ u ∈ (σ.states w la n).timers, u.host = h ∧ u.time = σ.eventTime w la n := by
  obtain ⟨h', obs, hcase⟩ := step_eq_cases σ w la n
  have key : ∀ st' : CodedState H R Msg', st'.views = (σ.states w la n).views →
      (σ.states w la (n + 1)).views = (st'.handle σ w la h' (σ.eventTime w la n) obs).views →
      h = h' ∧ obs = .timer := by
    intro st' hst' hs
    have hview : (σ.states w la (n + 1)).views h
        = (σ.states w la n).views h ++ [⟨(w.clock h).read (σ.eventTime w la n), .timer⟩] := hat
    rw [hs, handle_views_eq, hst'] at hview
    by_cases hj : h = h'
    · subst hj
      rw [Function.update_self] at hview
      have := List.append_inj_right' hview rfl
      simp only [List.cons.injEq, and_true] at this
      exact ⟨rfl, congrArg Event.observation this⟩
    · rw [Function.update_of_ne hj] at hview
      have hlen := congrArg List.length hview
      simp at hlen
  rcases hcase with ⟨_, hev, _, hs⟩ | ⟨_, _, hev, _, _, _, hs⟩ | ⟨_, _, hev, _, hs⟩
    | ⟨q, u, hu, huh, hut, hobs, hs⟩
  · obtain ⟨-, rfl⟩ := key (σ.states w la n) rfl (by rw [hs])
    simp [isTimerEvent] at hev
  · obtain ⟨-, rfl⟩ := key (σ.states w la n) rfl (by rw [hs])
    simp [isTimerEvent] at hev
  · obtain ⟨-, rfl⟩ := key { σ.states w la n with
      inFlight := (σ.states w la n).inFlight.eraseIdx _ } rfl (by rw [hs])
    simp [isTimerEvent] at hev
  · obtain ⟨rfl, -⟩ := key { σ.states w la n with
      timers := (σ.states w la n).timers.eraseIdx q } rfl (by rw [hs])
    exact ⟨u, List.mem_of_getElem? hu, huh, hut⟩

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R} {cfg : ToldConfig H R ℝ}
  {p : ProtocolParams ℝ} {la : ℕ+}

/-- **Every timer event reads a multiple of the timer period** (`timer_reading_grid`). -/
theorem timer_reading_grid (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c) (htick : 0 < p.tick)
    {n : ℕ} {h : H} (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h .timer) :
    ∃ z : ℤ, (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n) = z * p.tick := by
  obtain ⟨u, hu, huh, hut⟩ := handlesAt_timer_fires _ w la hat
  have hmem : u ∈ ((adaptiveCodedSolution cfg p).states w la n).timers.filter
      fun v => decide (v.host = h) := List.mem_filter.2 ⟨hu, by simpa using huh⟩
  rcases algo_timer_grid (cfg := cfg) (lookahead := la) hsurj htick n h with
    ⟨-, hf⟩ | ⟨e, rest, u', N, -, -, hf, -, hread⟩
  · rw [hf] at hmem
    exact absurd hmem List.not_mem_nil
  · rw [hf] at hmem
    obtain rfl := List.mem_singleton.1 hmem
    exact ⟨⌊e.reading / p.tick⌋ + 1 + (N : ℤ), by rw [← hut, hread]⟩

/-- **The pings and the pongs of the run are sent at timer events** (`sendsAt_probe_spec`): a
ping carries the reading of the event; a pong carries the reading of the event and the newest ping
that the host holds of its destination. -/
theorem sendsAt_probe_spec (hB : Builds m f d w) {n : ℕ} {h : H}
    {s : H × Msg H R ℝ × CodedSend} (hs : s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n h) :
    (∀ t1, s.2.1 = .ping t1 → HandlesAt (adaptiveCodedSolution cfg p) w la n h .timer
        ∧ t1 = (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n))
      ∧ ∀ t1 t2 t3, s.2.1 = .pong t1 t2 t3 →
        HandlesAt (adaptiveCodedSolution cfg p) w la n h .timer
          ∧ t3 = (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          ∧ (hostAt cfg p w la n h).pend s.1 = some (t1, t2) := by
  obtain ⟨obs, hat⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hs)
  rw [sendsAt_adaptive cfg p w la hat, List.mem_map] at hs
  obtain ⟨c, hc, rfl⟩ := hs
  have hmem : (⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩ :
      Event H R (Msg H R ℝ × CodedSend))
      ∈ ((adaptiveCodedSolution cfg p).states w la (n + 1)).views h := by
    rw [show ((adaptiveCodedSolution cfg p).states w la (n + 1)).views h = _ from hat]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hsound := algo_pong_sound hB cfg p la (n + 1) h hmem
  have hne : ∀ o msg b st, toObs obs = .received o msg b st → o ≠ h := by
    intro o msg b st ho
    cases obs with
    | handed frames reported => simp [toObs] at ho
    | asked r outputs reported => simp [toObs] at ho
    | timer => simp [toObs] at ho
    | received o' c' fr stamp =>
      simp only [toObs, Obs.received.injEq] at ho
      rw [← ho.1]
      exact (hsound o' c' fr stamp rfl).1
  have hspec := stepHost_send_spec Nat.floor Int.floor cfg p h (hostAt cfg p w la n h)
    ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩ hne hc
  have htimer : toObs obs = .timer → obs = .timer := by
    intro ho
    cases obs with
    | timer => rfl
    | handed frames reported => simp [toObs] at ho
    | asked r outputs reported => simp [toObs] at ho
    | received o' c' fr stamp => simp [toObs] at ho
  refine ⟨fun t1 h1 => ?_, fun t1 t2 t3 h1 => ?_⟩
  · obtain ⟨ho, ht⟩ := hspec.2.1 t1 h1
    obtain rfl := htimer ho
    exact ⟨hat, ht⟩
  · obtain ⟨ho, ht, hp⟩ := hspec.2.2 t1 t2 t3 h1
    obtain rfl := htimer ho
    exact ⟨hat, ht, hp⟩

/-- **A timer event pings every peer** (`timer_sends_ping`), when the lane of the pings has room
for one ping per timer event. -/
theorem timer_sends_ping (hB : Builds m f d w) (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c)
    (htick : 0 < p.tick) {n : ℕ} {h : H}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h .timer) {j : H}
    (hj : j ∈ cfg.peers h) (hroom : ⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pingMsgs) :
    ∃ s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n h, s.1 = j
      ∧ s.2.1 = .ping ((w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n)) := by
  obtain ⟨u, hu, huh, hut⟩ := handlesAt_timer_fires _ w la hat
  obtain ⟨s, hs, h1, h2⟩ := algo_ping_schedule hB hsurj htick n hu huh hj hroom
  rw [hut] at hs h2
  refine ⟨s, ?_, h1, h2⟩
  unfold sendsAt
  rw [show ((adaptiveCodedSolution cfg p).states w la (n + 1)).views h = _ from hat,
    ite_eq_right (by simp)]
  exact hs

/-- **A timer event answers the newest ping of every peer** (`timer_sends_pong`), when the lane
of the pongs has room for one pong per timer event. -/
theorem timer_sends_pong (hB : Builds m f d w) (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c)
    (htick : 0 < p.tick) {n : ℕ} {h : H}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h .timer) {j : H}
    (hj : j ∈ cfg.peers h) {t1 t2 : ℝ} (hpend : (hostAt cfg p w la n h).pend j = some (t1, t2))
    (hroom : ⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pongMsgs) :
    ∃ s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n h, s.1 = j
      ∧ s.2.1 = .pong t1 t2
        ((w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n)) := by
  obtain ⟨u, hu, huh, hut⟩ := handlesAt_timer_fires _ w la hat
  obtain ⟨s, hs, h1, h2⟩ := algo_pong_schedule hB hsurj htick n hu huh hj hpend hroom
  rw [hut] at hs h2
  refine ⟨s, ?_, h1, h2⟩
  unfold sendsAt
  rw [show ((adaptiveCodedSolution cfg p).states w la (n + 1)).views h = _ from hat,
    ite_eq_right (by simp)]
  exact hs

/-- **The newest ping that a host holds of a peer stays or is replaced by a strictly newer one**
(`hostAt_pend_mono`), along the run. -/
theorem hostAt_pend_mono (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (h j : H) {n n' : ℕ} (hn : n ≤ n') {x : ℝ × ℝ}
    (hx : (hostAt cfg p w la n h).pend j = some x) :
    (hostAt cfg p w la n' h).pend j = some x
      ∨ ∃ y, (hostAt cfg p w la n' h).pend j = some y ∧ x.1 < y.1 := by
  have hstep : ∀ k y, (hostAt cfg p w la k h).pend j = some y →
      (hostAt cfg p w la (k + 1) h).pend j = some y
        ∨ ∃ y', (hostAt cfg p w la (k + 1) h).pend j = some y' ∧ y.1 < y'.1 := by
    intro k y hy
    by_cases hh : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la k h obs
    · obtain ⟨obs, hat⟩ := hh
      rw [hostAt_succ cfg p w la hat]
      exact stepHost_pend_mono Nat.floor Int.floor cfg p h _ _ hy
    · rw [hostAt_succ_of_not cfg p w la k h hh]
      exact Or.inl hy
  induction n', hn using Nat.le_induction with
  | base => exact Or.inl hx
  | succ k hk ih =>
    rcases ih with h1 | ⟨y, hy, hxy⟩
    · exact hstep k x h1
    · rcases hstep k y hy with h2 | ⟨y', hy', hyy⟩
      · exact Or.inr ⟨y, h2, hxy⟩
      · exact Or.inr ⟨y', hy', hxy.trans hyy⟩

/-- **After a host handles a ping of a peer, it holds a ping of the peer that is at least as
new** (`hostAt_pend_of_ping`). -/
theorem hostAt_pend_of_ping {n : ℕ} {h j : H} {t1 : ℝ} {cs : CodedSend} {fr : Finset ℕ}
    {stamp : ℝ} (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h
      (.received j (.ping t1, cs) fr stamp)) :
    ∃ y, (hostAt cfg p w la (n + 1) h).pend j = some y ∧ t1 ≤ y.1 := by
  rw [hostAt_succ cfg p w la hat]
  exact stepHost_pend_of_ping Nat.floor Int.floor cfg p h _ _ rfl

/-- **The newest ping that a host holds of a peer is a ping of the draw** (`hostAt_pend_sound`):
its first stamp is a multiple of the timer period and the reading of the peer when the ping was
sent, its second stamp is the reading of the host when the ping reached its kernel, and the host
handled the ping at an earlier step, at the time at which the draw says that it observes it. -/
theorem hostAt_pend_sound (hB : Builds m f d w) (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c)
    (htick : 0 < p.tick) {n : ℕ} {h j : H} {t1 t2 : ℝ}
    (hx : (hostAt cfg p w la n h).pend j = some (t1, t2)) :
    (∃ z : ℤ, t1 = z * p.tick)
      ∧ ∃ s q, ∃ k < n, t1 = (w.clock j).read s
        ∧ t2 = (w.clock h).read (d.reaches f j h s q)
        ∧ d.observed f j h s q = (adaptiveCodedSolution cfg p).eventTime w la k := by
  obtain ⟨e, he, br, hobs⟩ := mem_runHost_pend Nat.floor Int.floor cfg p h _ hx
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  obtain ⟨k, hk, hrd, hat⟩ := exists_handlesAt_of_mem_views _ w la he'
  have hs := algo_pong_sound hB cfg p la n h he'
  cases hob : e'.observation with
  | handed frames reported => simp [toHostEvent, toObs, hob] at hobs
  | asked r outputs reported => simp [toHostEvent, toObs, hob] at hobs
  | timer => simp [toHostEvent, toObs, hob] at hobs
  | received o c fr st =>
    simp only [toHostEvent, toObs, hob, Obs.received.injEq] at hobs
    obtain ⟨rfl, hc, -, rfl⟩ := hobs
    obtain ⟨-, hp, -⟩ := hs o c fr st hob
    obtain ⟨s, q, e1, e2, e3⟩ := hp t1 hc
    refine ⟨?_, s, q, k, hk, e1, e2, (w.clock h).strictMono.injective (e3.symm.trans hrd)⟩
    rw [hob] at hat
    obtain ⟨msg, hmsg, hcont⟩ := inFlight_of_handlesAt hat
    obtain ⟨n', -, h', s', hs', hsc⟩ := sent_of_inFlight _ w la k msg hmsg
    have h1 : s'.2.1 = .ping t1 := by rw [hsc, hcont]; exact hc
    obtain ⟨hat', ht1⟩ := (sendsAt_probe_spec hB hs').1 t1 h1
    obtain ⟨z, hz⟩ := timer_reading_grid hsurj htick hat'
    exact ⟨z, ht1.trans hz⟩

/-- **What a quiet slot gives the run** (`quiet_slot_exchange`). Let the slot `(a, a + 2 Δ]` be
quiet on its second half for the hosts `i` and `j`, and let `s₁` be a time of that half at which
the clock of `i` reads a multiple of the timer period. Suppose that the first ping that `i` sends
to `j` from `s₁` on, and the first pong that `j` sends to `i` from `t₀ = s₁ + bF + ε` on, are
neither dropped nor have a jitter above `ε / 8`, where `bF` is the least delay from `i` to `j`;
that both hosts have handled an event before; and that the slot holds the two messages. Then `i`
handles a pong of an exchange of the draw whose ping was sent at `s₁` or later and whose pong was
sent between `t₀` and `t₀ + e^κ tick`, with a forward delay of at most
`bF + ε + (e^κ - e^(-κ)) tick` and a backward delay of at most the least one plus `ε / 2`. -/
theorem quiet_slot_exchange (hB : Builds m f d w) (hR : RunOfDraw f cfg p w la d)
    (htick : 0 < p.tick) {i j : H} (hji : j ∈ cfg.peers i) (hij : i ∈ cfg.peers j)
    (hping : ⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pingMsgs)
    (hpong : ⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pongMsgs)
    {a Δ ε : ℝ} {redraw : Fin 6 → Bool} (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hq : Draw.QuietWindow d i j a Δ ε redraw) {s₁ δ σ₁ TF TB : ℝ} {z : ℤ}
    (hs₁ : (w.clock i).read s₁ = z * p.tick) (has₁ : a + Δ ≤ s₁) (hδ : 0 < δ)
    (hσ₁ : Real.exp m.clockTolerance * p.tick ≤ σ₁)
    (hi₀ : ∃ n₀ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n₀ i obs
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n₀ < s₁)
    (hj₀ : ∃ n₀ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n₀ j obs
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n₀ < s₁ + Draw.leastDelay d f i j + ε)
    (hTF : Draw.leastDelay d f i j + ε / 2 ≤ TF) (hTFc : Draw.leastDelay d f i m.sender ≤ TF)
    (hfitF : s₁ + TF ≤ a + 2 * Δ)
    (hTB : Draw.leastDelay d f j i + ε / 2 ≤ TB) (hTBc : Draw.leastDelay d f j m.sender ≤ TB)
    (hfitB : s₁ + Draw.leastDelay d f i j + ε + σ₁ + TB ≤ a + 2 * Δ)
    (hbadP : ¬ FirstBad cfg p w la d (ε / 8) i j pingContent s₁ (s₁ + δ))
    (hbadQ : ¬ FirstBad cfg p w la d (ε / 8) j i pongContent
      (s₁ + Draw.leastDelay d f i j + ε) (s₁ + Draw.leastDelay d f i j + ε + σ₁)) :
    ∃ (n₆ : ℕ) (t1 t2 t3 : ℝ) (cs : CodedSend) (fr : Finset ℕ) (stamp s : ℝ) (q : ℕ) (u : ℝ)
      (q' : ℕ),
      HandlesAt (adaptiveCodedSolution cfg p) w la n₆ i (.received j (.pong t1 t2 t3, cs) fr stamp)
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n₆ ≤ a + 2 * Δ
      ∧ probeToEdgeObs (w.clock i) (w.clock j) (Draw.replyExchange d f i j s q u q')
        = ⟨t1, t2, t3, stamp⟩
      ∧ s₁ ≤ s ∧ d.observed f i j s q ≤ u
      ∧ s₁ + Draw.leastDelay d f i j + ε ≤ u
      ∧ u < s₁ + Draw.leastDelay d f i j + ε + Real.exp m.clockTolerance * p.tick
      ∧ (Draw.replyExchange d f i j s q u q').fwd ≤ Draw.leastDelay d f i j + ε
          + (Real.exp m.clockTolerance - Real.exp (-m.clockTolerance)) * p.tick
      ∧ (Draw.replyExchange d f i j s q u q').bwd ≤ Draw.leastDelay d f j i + ε / 2 := by
  set sol := adaptiveCodedSolution cfg p with hsol
  set bF := Draw.leastDelay d f i j with hbF
  set bB := Draw.leastDelay d f j i with hbB
  set κ := m.clockTolerance with hκ
  have hκ0 : 0 ≤ κ := m.clockTolerance_nonneg
  have hmono : ∀ {a b : ℕ}, a ≤ b → sol.eventTime w la a ≤ sol.eventTime w la b :=
    fun hab => CodedSolution.eventTime_mono sol w la hab
  have hlt_of : ∀ {a b : ℕ}, sol.eventTime w la a < sol.eventTime w la b → a < b :=
    fun h => by
      by_contra hc
      exact absurd (hmono (not_lt.1 hc)) (not_le.2 h)
  have hread : ∀ (h : H) (c : ℝ), ∃ t, (w.clock h).read t = c := fun h c =>
    ⟨d.timeOf f h c, by rw [hR.clock]; exact hR.regular.reading_timeOf h c⟩
  have hsmi := (w.clock i).strictMono
  have hsmj := (w.clock j).strictMono
  have hbF0 : 0 ≤ bF := Draw.leastDelay_nonneg hR.shaped i j
  have hbB0 : 0 ≤ bB := Draw.leastDelay_nonneg hR.shaped j i
  have hobs_ge : ∀ (x y : H) (s : ℝ) (q : ℕ), d.reaches f x y s q ≤ d.observed f x y s q :=
    fun x y s q => le_add_of_nonneg_right (backlog_nonneg _ _)
  -- the timer event of `i` at `s₁`
  obtain ⟨n₀, obs₀, hat₀, hlt₀⟩ := hi₀
  obtain ⟨n₁, hat₁, hrd₁⟩ := timer_on_grid cfg p htick w la (hread i) hR.passes hat₀ (z := z)
    (by rw [← hs₁]; exact hsmi hlt₀)
  have hT₁ : sol.eventTime w la n₁ = s₁ := hsmi.injective (hrd₁.trans hs₁.symm)
  -- it pings `j`
  obtain ⟨sP₁, hsP₁, hd₁, hc₁⟩ := timer_sends_ping hB hread htick hat₁ hji hping
  obtain ⟨l₁, hl₁⟩ := List.getElem?_of_mem hsP₁
  have hsent₁ : SentIn sol w la i j pingContent s₁ (s₁ + δ) n₁ l₁ :=
    ⟨⟨sP₁, hl₁, hd₁, ⟨_, hc₁⟩⟩, hT₁.ge, by rw [hT₁]; linarith⟩
  -- the first ping of the window is sent at `s₁` and is clean
  obtain ⟨n₂, l₂, sP, hsP, hdP, ⟨t1P, hcP⟩, hn₂, hT₂', hdropP, hjitP⟩ :=
    first_of_sentIn hsent₁ hbadP
  have hT₂ : sol.eventTime w la n₂ = s₁ := le_antisymm (hT₁ ▸ hmono hn₂) hT₂'
  have ht1P : t1P = z * p.tick := by
    obtain ⟨-, h1⟩ := (sendsAt_probe_spec hB (List.mem_of_getElem? hsP)).1 t1P hcP
    rw [h1, hT₂, hs₁]
  obtain ⟨hnlP, hobsP, hreachP⟩ := hq.clean_fwd hR.shaped hΔ hε.le
    (s := sol.eventTime w la n₂) (T := TF) (by rw [hT₂]; exact has₁) (by rw [hT₂]; exact hfitF)
    hTF hTFc hjitP hdropP
  -- `j` handles it before `t₀`
  obtain ⟨n₃, csP, frP, stampP, -, hat₃, hT₃⟩ := handled_of_not_lost hR hsP hdP hnlP
  rw [hcP] at hat₃
  have hT₃le : sol.eventTime w la n₃ ≤ s₁ + bF + ε / 2 := by
    rw [hT₃, hobsP]
    linarith
  obtain ⟨y₃, hy₃, hy₃le⟩ := hostAt_pend_of_ping hat₃
  -- the first timer event of `j` from `t₀` on
  obtain ⟨n₀', obs₀', hat₀', hlt₀'⟩ := hj₀
  set z' : ℤ := ⌈(w.clock j).read (s₁ + bF + ε) / p.tick⌉ with hz'
  have hz'₀ : (w.clock j).read (s₁ + bF + ε) ≤ z' * p.tick :=
    (div_le_iff₀ htick).1 (Int.le_ceil _)
  have hz'₁ : (z' : ℝ) * p.tick < (w.clock j).read (s₁ + bF + ε) + p.tick := by
    have h1 := Int.ceil_lt_add_one ((w.clock j).read (s₁ + bF + ε) / p.tick)
    have h2 := mul_lt_mul_of_pos_right h1 htick
    have h3 : ((w.clock j).read (s₁ + bF + ε) / p.tick + 1) * p.tick
        = (w.clock j).read (s₁ + bF + ε) + p.tick := by field_simp
    linarith
  obtain ⟨n₄, hat₄, hrd₄⟩ := timer_on_grid cfg p htick w la (hread j) hR.passes hat₀' (z := z')
    (lt_of_lt_of_le (hsmj hlt₀') hz'₀)
  have hT₄₀ : s₁ + bF + ε ≤ sol.eventTime w la n₄ :=
    hsmj.le_iff_le.1 (by rw [hrd₄]; exact hz'₀)
  have hT₄₁ : sol.eventTime w la n₄ < s₁ + bF + ε + Real.exp κ * p.tick := by
    have hb := (reading_sub_bounds hR.regular j hT₄₀).1
    rw [← hR.clock, ← hR.clock, hrd₄] at hb
    have h4 : Real.exp (-κ) * (sol.eventTime w la n₄ - (s₁ + bF + ε)) < p.tick := by linarith
    have h5 := mul_lt_mul_of_pos_left h4 (Real.exp_pos κ)
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h5
    linarith
  have hn₃₄ : n₃ < n₄ := hlt_of (by linarith)
  obtain ⟨y₄, hy₄⟩ : ∃ y, (hostAt cfg p w la n₄ j).pend i = some y := by
    rcases hostAt_pend_mono cfg p w la j i (Nat.succ_le_of_lt hn₃₄) hy₃ with h1 | ⟨y, hy, -⟩
    exacts [⟨y₃, h1⟩, ⟨y, hy⟩]
  obtain ⟨sQ₁, hsQ₁, hdQ₁, hcQ₁⟩ := timer_sends_pong hB hread htick hat₄ hij
    (t1 := y₄.1) (t2 := y₄.2) hy₄ hpong
  obtain ⟨l₄, hl₄⟩ := List.getElem?_of_mem hsQ₁
  have hsent₄ : SentIn sol w la j i pongContent (s₁ + bF + ε) (s₁ + bF + ε + σ₁) n₄ l₄ :=
    ⟨⟨sQ₁, hl₄, hdQ₁, ⟨_, _, _, hcQ₁⟩⟩, hT₄₀, by linarith⟩
  -- the first pong of the window
  obtain ⟨n₅, l₅, sQ, hsQ, hdQ, ⟨t1, t2, t3, hcQ⟩, hn₅, hT₅₀, hdropQ, hjitQ⟩ :=
    first_of_sentIn hsent₄ hbadQ
  have hT₅₁ : sol.eventTime w la n₅ < s₁ + bF + ε + Real.exp κ * p.tick :=
    lt_of_le_of_lt (hmono hn₅) hT₄₁
  obtain ⟨-, ht3, hpend₅⟩ := (sendsAt_probe_spec hB (List.mem_of_getElem? hsQ)).2 t1 t2 t3 hcQ
  rw [hdQ] at hpend₅
  have hn₃₅ : n₃ < n₅ := hlt_of (by linarith)
  -- the ping that it answers
  obtain ⟨⟨z₁, hz₁⟩, sE, qE, k, hk, e1, e2, e3⟩ := hostAt_pend_sound hB hread htick hpend₅
  have hcase := hostAt_pend_mono cfg p w la j i (Nat.succ_le_of_lt hn₃₅) hy₃
  rw [hpend₅] at hcase
  have ht1ge : t1P ≤ t1 := by
    rcases hcase with h1 | ⟨y, hy, hlt⟩
    · have e := Option.some.inj h1
      rw [show t1 = y₃.1 from congrArg Prod.fst e]
      exact hy₃le
    · have e := Option.some.inj hy
      have hlt' : y₃.1 < t1 := by rw [show t1 = y.1 from congrArg Prod.fst e]; exact hlt
      exact hy₃le.trans hlt'.le
  have hsE : s₁ ≤ sE := hsmi.le_iff_le.1 (by rw [hs₁, ← e1, ← ht1P]; exact ht1ge)
  have hnn : 0 ≤ (Real.exp κ - Real.exp (-κ)) * p.tick :=
    mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) htick.le
  have hclaim : ∀ ρ, t2 = (w.clock j).read ρ →
      ρ - sE ≤ bF + ε + (Real.exp κ - Real.exp (-κ)) * p.tick := by
    intro ρ hρ
    by_cases hzz : z₁ = z
    · have ht1eq : t1 = t1P := by rw [hz₁, ht1P, hzz]
      have hy₃eq : y₃ = (t1, t2) := by
        rcases hcase with h1 | ⟨y, hy, hlt⟩
        · exact (Option.some.inj h1).symm
        · exfalso
          have e := Option.some.inj hy
          have hlt' : y₃.1 < t1 := by rw [show t1 = y.1 from congrArg Prod.fst e]; exact hlt
          linarith
      rw [hy₃eq] at hy₃
      obtain ⟨-, s'', q'', k'', hk'', -, f2, f3⟩ := hostAt_pend_sound hB hread htick hy₃
      have hsEeq : sE = s₁ := hsmi.injective (by rw [← e1, ht1eq, ht1P, hs₁])
      have hρ' : ρ = d.reaches f i j s'' q'' := hsmj.injective (by rw [← hρ, f2])
      have hk3 : sol.eventTime w la k'' ≤ sol.eventTime w la n₃ :=
        hmono (Nat.lt_succ_iff.1 hk'')
      have := hobs_ge i j s'' q''
      rw [hρ', hsEeq]
      linarith
    · have hzlt : z + 1 ≤ z₁ := by
        have h1 : (z : ℝ) * p.tick ≤ z₁ * p.tick := by rw [← ht1P, ← hz₁]; exact ht1ge
        have h2 : (z : ℝ) ≤ z₁ := le_of_mul_le_mul_right h1 htick
        have h3 : z ≤ z₁ := by exact_mod_cast h2
        omega
      have hgap : p.tick ≤ (w.clock i).read sE - (w.clock i).read s₁ := by
        rw [← e1, hz₁, hs₁]
        have h1 : ((z : ℝ) + 1) ≤ z₁ := by exact_mod_cast hzlt
        nlinarith
      have hb := (reading_sub_bounds hR.regular i hsE).2
      rw [← hR.clock, ← hR.clock] at hb
      have hsgap : Real.exp (-κ) * p.tick ≤ sE - s₁ := by
        have h1 : p.tick ≤ Real.exp κ * (sE - s₁) := hgap.trans hb
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-κ)).le
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
      have hρ' : ρ = d.reaches f i j sE qE := hsmj.injective (by rw [← hρ, e2])
      have hk5 : sol.eventTime w la k ≤ sol.eventTime w la n₅ := hmono hk.le
      have := hobs_ge i j sE qE
      have hring : (Real.exp κ - Real.exp (-κ)) * p.tick
          = Real.exp κ * p.tick - Real.exp (-κ) * p.tick := by ring
      rw [hρ']
      linarith
  -- the pong is clean, and `i` handles it
  obtain ⟨hnlQ, hobsQ, hreachQ⟩ := hq.clean_bwd hR.shaped hΔ hε.le
    (s := sol.eventTime w la n₅) (T := TB) (by linarith) (by linarith) hTB hTBc hjitQ hdropQ
  obtain ⟨n₆, csQ, frQ, stampQ, -, hat₆, hT₆⟩ := handled_of_not_lost hR hsQ hdQ hnlQ
  rw [hcQ] at hat₆
  have hmem₆ : (⟨(w.clock i).read (sol.eventTime w la n₆),
      .received j (.pong t1 t2 t3, csQ) frQ stampQ⟩ : Event H R (Msg H R ℝ × CodedSend))
      ∈ (sol.states w la (n₆ + 1)).views i := by
    rw [show (sol.states w la (n₆ + 1)).views i = _ from hat₆]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨-, -, hpo⟩ := algo_pong_sound hB cfg p la (n₆ + 1) i hmem₆ j (.pong t1 t2 t3, csQ)
    frQ stampQ rfl
  obtain ⟨s, q, u, q', g1, g2, g3, g4, g5, g6⟩ := hpo t1 t2 t3 rfl
  obtain rfl : u = sol.eventTime w la n₅ := hsmj.injective (by rw [← g4, ht3])
  obtain rfl : s = sE := hsmi.injective (by rw [← g1, e1])
  have hobs6 : d.observed f j i (sol.eventTime w la n₅) q' = sol.eventTime w la n₆ :=
    hsmi.injective g6.symm
  have hreach' : d.reaches f j i (sol.eventTime w la n₅) q'
      ≤ sol.eventTime w la n₅ + bB + ε / 2 := by
    have h1 := hobs_ge j i (sol.eventTime w la n₅) q'
    rw [hobs6, hT₆, hobsQ] at h1
    exact h1.trans hreachQ
  refine ⟨n₆, t1, t2, t3, csQ, frQ, stampQ, s, q, sol.eventTime w la n₅, q', hat₆, ?_, ?_, hsE,
    g3, hT₅₀, hT₅₁, hclaim _ g2, ?_⟩
  · rw [hT₆, hobsQ]
    linarith
  · have ha : s + (d.reaches f i j s q - s) = d.reaches f i j s q := by ring
    have hb : sol.eventTime w la n₅ + (d.reaches f j i (sol.eventTime w la n₅) q'
        - sol.eventTime w la n₅) = d.reaches f j i (sol.eventTime w la n₅) q' := by ring
    simp only [probeToEdgeObs, Draw.replyExchange, ha, hb, g1, g2, g4, g5]
  · show d.reaches f j i (sol.eventTime w la n₅) q' - sol.eventTime w la n₅ ≤ bB + ε / 2
    linarith

end Run

end Unisono.Solutions.Adaptive
