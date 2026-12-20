/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Topologies
public import Unisono.Spec.Checks

@[expose] public noncomputable section

namespace Unisono.Spec

variable {H : Type} {R : ℕ} {Msg : Type} [DecidableEq H]

/-- **A host's frames grow by those of the event it handles.** At each step
of the run, the host that handles the event adds the frames that the event
brings to the frames it holds, and every other host holds what it held. -/
theorem Solution.held_succ (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+) (n : ℕ)
    (h : H) :
    (σ.states w lookahead (n + 1)).held h = (σ.states w lookahead n).held h ∪
      match σ.handled w lookahead n with
      | some (h', _, obs) => if h = h' then obs.frames else ∅
      | none => ∅ := by
  show ((σ.states w lookahead n).step σ w lookahead).held h = _
  unfold State.step Solution.handled
  split
  · rename_i b hb
    simp only [hb, State.handle_held]
    by_cases hh : h = w.sender
    · subst hh
      simp
    · simp [hh]
  · rename_i r b hb
    simp only [hb, State.handle_held]
    by_cases hh : h = w.host r
    · subst hh
      simp
    · simp [hh]
  · rename_i p hp
    simp only [hp]
    split
    · rename_i m hm
      simp only [hm, Option.map_some, State.handle_held]
      by_cases hh : h = m.destination
      · subst hh
        simp
      · simp [hh]
    · rename_i hm
      simp [hm]
  · rename_i p hp
    simp only [hp]
    split
    · rename_i u hu
      simp only [hu, Option.map_some, State.handle_held]
      by_cases hh : h = u.host
      · subst hh
        simp
      · simp [hh]
    · rename_i hu
      simp [hu]
  · rename_i hnone
    simp [hnone]

/-- **A host holds exactly the frames that its events brought.** At every
step of the run, a host holds frame `n` if and only if an event in its view
brought the frame: a block that the capture device handed over, or a message
that arrived. -/
theorem Solution.mem_held_iff (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+) (k : ℕ)
    (h : H) (n : ℕ) :
    n ∈ (σ.states w lookahead k).held h
      ↔ ∃ e ∈ (σ.states w lookahead k).views h, n ∈ e.observation.frames := by
  induction k with
  | zero => simp [Solution.states, State.start]
  | succ k ih =>
    rw [σ.held_succ w lookahead k h, σ.views_succ w lookahead k h, Finset.mem_union, ih]
    cases hh : σ.handled w lookahead k with
    | none => simp
    | some x =>
      obtain ⟨h', t, obs⟩ := x
      by_cases hc : h = h'
      · simp only [hc, ite_true, List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨e, he, hn⟩ | hn)
          · exact ⟨e, Or.inl he, hn⟩
          · exact ⟨_, Or.inr rfl, hn⟩
        · rintro ⟨e, he | rfl, hn⟩
          · exact Or.inl ⟨e, he, hn⟩
          · exact Or.inr hn
      · simp [hc]

/-- **A device request is handled before a message that arrives at the same
true time.** If step `i` handles the arrival of a message at true time `t`,
then `t` is before the next request of every speaker at every step from `i`
on. So the message arrived strictly before every request that a later step
handles. -/
theorem Solution.received_lt_asked (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    {i k : ℕ} (hik : i ≤ k) {h : H} {t : Time} {j : H} {c : Msg} {F : Finset ℕ} {stamp : ℝ}
    (hi : σ.handled w lookahead i = some (h, t, .received j c F stamp)) (r : Fin R) :
    t < (w.speaker r).asked ((σ.states w lookahead k).askedNext r) := by
  refine lt_of_lt_of_le ?_
    ((w.speaker r).asked_mono (Solution.askedNext_mono w σ lookahead r hik))
  unfold Solution.handled at hi
  split at hi
  · simp at hi
  · simp at hi
  · rename_i p hp
    obtain ⟨msg, hmsg, heq⟩ := Option.map_eq_some_iff.mp hi
    simp only [Prod.mk.injEq] at heq
    obtain ⟨-, harr, -⟩ := heq
    obtain ⟨-, hlex⟩ := earliest_spec_lex ((σ.states w lookahead i).key w)
      (σ.states w lookahead i).due _ hp
    have hkey : ((σ.states w lookahead i).key w (.arrival p)).1 = t := by
      simp [State.key, hmsg, harr]
    rcases hlex (.asked r ((σ.states w lookahead i).askedNext r))
      ((σ.states w lookahead i).asked_mem_due r) with h1 | ⟨-, h2⟩
    · rw [hkey] at h1
      exact h1
    · simp only [State.key] at h2
      have := r.isLt
      omega
  · obtain ⟨u, -, heq⟩ := Option.map_eq_some_iff.mp hi
    simp at heq
  · simp at hi

/-- Extracting the block request step from `σ.plays w lookahead r k = some x`. -/
theorem exists_asked_of_plays_some (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    {r : Fin R} {k : ℕ} {x : ℝ} (hplay : σ.plays w lookahead r k = some x) :
    ∃ (b n : ℕ),
      k ∈ (w.speaker r).block b ∧
      (σ.states w lookahead n).askedNext r = b ∧
      earliest ((σ.states w lookahead n).key w) (σ.states w lookahead n).due = some (.asked r b) ∧
      (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
        ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k = some x := by
  have hplay0 := hplay
  unfold Solution.plays at hplay
  split_ifs at hplay with hex
  set m := Nat.find hex
  have hm_gt : k < (w.speaker r).first ((σ.states w lookahead m).askedNext r) := Nat.find_spec hex
  have hex_b : ∃ b, k < (w.speaker r).first (b + 1) := by
    refine ⟨k, ?_⟩
    have := (w.speaker r).first_strictMono.id_le (k + 1)
    simp only [id_eq] at this
    omega
  let b := Nat.find hex_b
  have hb_hi : k < (w.speaker r).first (b + 1) := Nat.find_spec hex_b
  have hb_lo : (w.speaker r).first b ≤ k := by
    cases hb0 : b with
    | zero => rw [(w.speaker r).first_zero]; exact Nat.zero_le k
    | succ b' =>
      have := Nat.find_min hex_b (show b' < b by omega)
      omega
  have hk_mem : k ∈ (w.speaker r).block b := by
    unfold PlaybackDevice.block
    rw [List.mem_range'_1]
    have := (w.speaker r).first_strictMono (Nat.lt_succ_self b)
    omega
  have hb_lt : b < (σ.states w lookahead m).askedNext r := by
    by_contra hle
    push Not at hle
    have := (w.speaker r).first_strictMono.monotone hle
    omega
  obtain ⟨n, -, hnb, hnearly⟩ := σ.exists_asked_step w lookahead hb_lt
  have hp := σ.plays_of_asked_step_of_lt w lookahead hnb hnearly hk_mem
    (σ.asked_lt_out_of_plays w lookahead hk_mem hplay0)
  rw [hplay0] at hp
  unfold playable at hp
  cases hopt : (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
      ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k with
  | none => simp [hopt] at hp
  | some y =>
    simp only [hopt] at hp
    split_ifs at hp
    injection hp with hxy
    exact ⟨b, n, hk_mem, hnb, hnearly, by rw [hopt, hxy]⟩

end Unisono.Spec
