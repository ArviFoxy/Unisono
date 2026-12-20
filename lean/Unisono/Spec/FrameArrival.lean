/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Held

@[expose] public noncomputable section

namespace Unisono.Spec

/-- A frame belongs to one block of the capture device only. -/
theorem CaptureDevice.block_unique (d : CaptureDevice) {n b b' : ℕ} (h : n ∈ d.block b)
    (h' : n ∈ d.block b') : b = b' := by
  unfold CaptureDevice.block at h h'
  rw [List.mem_range'_1] at h h'
  have hm := d.first_strictMono
  rcases lt_trichotomy b b' with hlt | heq | hgt
  · have h1 : d.first (b + 1) ≤ d.first b' := hm.monotone hlt
    have h2 : d.first b ≤ d.first (b + 1) := (hm (Nat.lt_succ_self b)).le
    omega
  · exact heq
  · have h1 : d.first (b' + 1) ≤ d.first b := hm.monotone hgt
    have h2 : d.first b' ≤ d.first (b' + 1) := (hm (Nat.lt_succ_self b')).le
    omega

variable {H : Type} {R : ℕ} {Msg : Type} [DecidableEq H]

/-- **A solution carries frames of the source only on the links of the graph
`adj`**: every message in which host `h` sends frames to host `dst`
satisfies `adj h dst`. Messages without frames may go anywhere. -/
def Solution.CarriesFramesOn (σ : Solution H R Msg) (adj : H → H → Prop) : Prop :=
  ∀ h view dst msg frames, (dst, msg, frames) ∈ (σ h view).sends → frames.Nonempty → adj h dst

/-- **The invariant: a frame is nowhere before the network can have brought
it.** Consider a world in which every message that the sender sends to a
host `h` at or after a true time `T`, and that is not lost, is handled at
`E h T` or later, with `T ≤ E h T`; a solution that carries frames only on
links from the sender or to the sender; and a frame `n` of capture block
`b`. Up to every step of the run: an event that brings the frame to the
sender's host occurs at or after the handover of `b`; an event that brings
it to another host `h` occurs at or after `E h (handed b)`; and every
message in transit that carries the frame arrives at or after the
corresponding time of its destination. -/
theorem Solution.frame_times_of_earliest (σ : Solution H R Msg) (w : World H R)
    (lookahead : ℕ+) {E : H → Time → Time}
    (hE : ∀ h s q a, w.network.deliver w.sender h s q = some a → ∀ T ≤ s, E h T ≤ a)
    (hle : ∀ h T, T ≤ E h T)
    (hframes : σ.CarriesFramesOn fun h dst => h = w.sender ∨ dst = w.sender) {n b : ℕ}
    (hb : n ∈ w.source.block b) (k : ℕ) :
    (∀ i < k, ∀ h t obs, σ.handled w lookahead i = some (h, t, obs) → n ∈ obs.frames →
        (if h = w.sender then w.source.handed b else E h (w.source.handed b)) ≤ t)
    ∧ ∀ m ∈ (σ.states w lookahead k).inFlight, n ∈ m.frames →
        (if m.destination = w.sender then w.source.handed b
          else E m.destination (w.source.handed b)) ≤ m.arrival := by
  induction k with
  | zero =>
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    simp [Solution.states, State.start]
  | succ k ih =>
    obtain ⟨hP, hJ⟩ := ih
    -- The event of step `k`.
    have hPk : ∀ h t obs, σ.handled w lookahead k = some (h, t, obs) → n ∈ obs.frames →
        (if h = w.sender then w.source.handed b else E h (w.source.handed b)) ≤ t := by
      intro h t obs hk hn
      cases obs with
      | handed frames stamp =>
        obtain ⟨b', hh, ht, hfr, -⟩ := σ.handled_handed w lookahead hk
        have hnb : n ∈ w.source.block b' := by
          rw [hfr] at hn
          exact (CaptureDevice.mem_brings.1 (by simpa [Observation.frames] using hn)).2
        have hbb : b = b' := w.source.block_unique hb hnb
        rw [ite_eq_left hh, hbb, ht]
      | asked r outputs stamp => simp [Observation.frames] at hn
      | received j c F _ =>
        obtain ⟨m, hm, hdest, harr, -, -, hF, -⟩ := σ.handled_received w lookahead hk
        have h1 := hJ m hm (by rw [hF]; exact hn)
        rw [hdest, harr] at h1
        exact h1
      | timer => simp [Observation.frames] at hn
    have hP' : ∀ i < k + 1, ∀ h t obs, σ.handled w lookahead i = some (h, t, obs) →
        n ∈ obs.frames →
        (if h = w.sender then w.source.handed b else E h (w.source.handed b)) ≤ t := by
      intro i hi h t obs hih hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hP i hlt h t obs hih hn
      · exact hPk h t obs hih hn
    refine ⟨hP', fun m hm hn => ?_⟩
    rcases σ.mem_inFlight_succ w lookahead k hm with hold
      | ⟨h, t, obs, hk, s, hs, -, hdest, -, hfr, q, hq, -⟩
    · exact hJ m hold hn
    · -- The host that sends the message holds the frame at the time of sending.
      have hmem : n ∈ s.2.2 ∧ n ∈ (σ.states w lookahead k).held h ∪ obs.frames := by
        rw [hfr] at hn
        exact Finset.mem_filter.mp hn
      have hEh : (if h = w.sender then w.source.handed b
          else E h (w.source.handed b)) ≤ t := by
        rcases Finset.mem_union.mp hmem.2 with h1 | h1
        · obtain ⟨e, he, hne⟩ := (σ.mem_held_iff w lookahead k h n).mp h1
          obtain ⟨i, hi, t', obs', hi', rfl⟩ := σ.handled_of_mem_views w lookahead he
          have h2 := hP i hi h t' obs' hi' hne
          have h3 : t' ≤ t := by
            rw [← σ.handled_time w lookahead hi', ← σ.handled_time w lookahead hk]
            exact σ.eventTime_mono w lookahead hi.le
          exact h2.trans h3
        · exact hPk h t obs hk h1
      have hafter : t < m.arrival := w.network.after _ _ _ _ _ hq
      have hadj := hframes h _ s.1 s.2.1 s.2.2 hs ⟨n, hmem.1⟩
      rw [hdest]
      rcases hadj with hS | hS
      · rw [ite_eq_left hS] at hEh
        by_cases hd : s.1 = w.sender
        · rw [ite_eq_left hd]
          exact hEh.trans hafter.le
        · rw [ite_eq_right hd]
          rw [hS] at hq
          exact hE s.1 t q m.arrival hq _ hEh
      · rw [ite_eq_left hS]
        by_cases hh : h = w.sender
        · rw [ite_eq_left hh] at hEh
          exact hEh.trans hafter.le
        · rw [ite_eq_right hh] at hEh
          exact ((hle _ _).trans hEh).trans hafter.le

/-- **A host holds a frame only after the network can have brought it.**
Under the conditions of `Solution.frame_times_of_earliest`, if a host `h`
other than the sender's holds frame `n` of capture block `b` at step `k`,
then at an earlier step it handled the arrival of a message that carries the
frame, at a true time of at least `E h (handed b)`. -/
theorem Solution.earliest_le_of_held (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    {E : H → Time → Time}
    (hE : ∀ h s q a, w.network.deliver w.sender h s q = some a → ∀ T ≤ s, E h T ≤ a)
    (hle : ∀ h T, T ≤ E h T)
    (hframes : σ.CarriesFramesOn fun h dst => h = w.sender ∨ dst = w.sender) {k : ℕ} {h : H}
    (hh : h ≠ w.sender) {n b : ℕ} (hb : n ∈ w.source.block b)
    (hn : n ∈ (σ.states w lookahead k).held h) :
    ∃ i < k, ∃ t j c F ks, σ.handled w lookahead i = some (h, t, .received j c F ks) ∧ n ∈ F
      ∧ E h (w.source.handed b) ≤ t := by
  obtain ⟨e, he, hne⟩ := (σ.mem_held_iff w lookahead k h n).mp hn
  obtain ⟨i, hi, t, obs, hi', rfl⟩ := σ.handled_of_mem_views w lookahead he
  have h2 := (σ.frame_times_of_earliest w lookahead hE hle hframes hb k).1 i hi h t obs hi' hne
  rw [ite_eq_right hh] at h2
  cases obs with
  | handed frames stamp =>
    obtain ⟨-, hsender, -⟩ := σ.handled_handed w lookahead hi'
    exact absurd hsender hh
  | asked r outputs stamp => simp [Observation.frames] at hne
  | received j c F ks => exact ⟨i, hi, t, j, c, F, ks, hi', hne, h2⟩
  | timer => simp [Observation.frames] at hne

/-- **No solution plays a position before the network can have brought its
frames.** Under the conditions of `Solution.frame_times_of_earliest`,
consider a speaker `r` whose host is not the sender's. If output sample `k`
of the speaker plays the position `x`, then `x` is not negative, and `k`
belongs to a playback block `b` such that, for every frame `n` less than
`lookahead` frames away from `x`, in capture block `c`, the time
`E (host r) (handed c)` is strictly before the request of `b`. -/
theorem Solution.earliest_lt_asked_of_plays (σ : Solution H R Msg) (w : World H R)
    (lookahead : ℕ+) {E : H → Time → Time}
    (hE : ∀ h s q a, w.network.deliver w.sender h s q = some a → ∀ T ≤ s, E h T ≤ a)
    (hle : ∀ h T, T ≤ E h T)
    (hframes : σ.CarriesFramesOn fun h dst => h = w.sender ∨ dst = w.sender) {r : Fin R}
    (hr : w.host r ≠ w.sender) {k : ℕ} {x : ℝ} (hplay : σ.plays w lookahead r k = some x) :
    0 ≤ x ∧ ∃ b, k ∈ (w.speaker r).block b ∧ ∀ n c : ℕ, |(n : ℝ) - x| < (lookahead : ℕ) →
      n ∈ w.source.block c → E (w.host r) (w.source.handed c) < (w.speaker r).asked b := by
  obtain ⟨b, i, hkb, hnb, hearly, hact⟩ := exists_asked_of_plays_some σ w lookahead hplay
  have hp := σ.plays_of_asked_step_of_lt w lookahead hnb hearly hkb
    (σ.asked_lt_out_of_plays w lookahead hkb hplay)
  rw [hplay, hact] at hp
  simp only [playable] at hp
  split_ifs at hp with hc
  refine ⟨hc.1, b, hkb, fun n c hn hcn => ?_⟩
  obtain ⟨j, hj, t, o, m, F, ks, hj', -, hjt⟩ :=
    σ.earliest_le_of_held w lookahead hE hle hframes hr hcn (hc.2 n hn)
  have hlt := σ.received_lt_asked w lookahead hj.le hj' r
  rw [hnb] at hlt
  exact lt_of_le_of_lt hjt hlt

end Unisono.Spec
