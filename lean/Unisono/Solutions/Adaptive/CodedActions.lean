-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.CodedTransport

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport

/-- The position played at output sample `k`, if any. -/
def playAt {K : Type} (plays : List (ℕ × K)) (k : ℕ) : Option K :=
  (plays.find? fun e => decide (e.1 = k)).map Prod.snd

end Unisono.Solutions.Adaptive

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport

variable {H : Type} {R : ℕ}

/-- FEC group `g` of `k` blocks of `bs` frames. -/
def fecGroup (k : ℕ+) (bs g : ℕ) : FecGroup where
  groupId := g
  k := k
  blockFrames i := Finset.Ico ((g * k + i) * bs) ((g * k + i + 1) * bs)

/-- What a send carries of the source: symbol `i` of group `g`, or nothing. -/
def codedSendOf (k : ℕ+) (bs : ℕ) : Option (ℕ × ℕ) → CodedSend
  | none => .raw ∅
  | some (g, i) => .fec (fecGroup k bs g) i

variable {K : Type}

section Run

variable [DecidableEq H]

/-- The position looked up at a sample is one of the plays. -/
theorem playAt_mem {K : Type} {l : List (ℕ × K)} {k : ℕ} {x : K} (h : playAt l k = some x) :
    (k, x) ∈ l := by
  unfold playAt at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨a, b⟩, he, hx⟩ := h
  have hk : a = k := by simpa using List.find?_some he
  simp only at hx; subst hk hx
  exact List.mem_of_find?_eq_some he

section Generic

variable {Msg : Type}

private theorem coded_handle_askedNext (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w lookahead h t obs).askedNext = st.askedNext := by
  show ((st.observe w h t obs).sendAll w h t _ _).askedNext = st.askedNext
  exact (CodedState.sendAll_fields w h t _ _ _).2.2.2.1

private theorem coded_handle_plays_eq (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) (r' : Fin R) (k : ℕ) :
    (st.handle σ w lookahead h t obs).plays r' k =
      match obs with
      | .asked r outputs _ =>
          if r' = r ∧ k ∈ outputs then
            if t < (w.speaker r).out k then
              playable lookahead (st.held h ∪ obs.frames)
                ((σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).plays k)
            else none
          else st.plays r' k
      | _ => st.plays r' k := by
  have hsend : ∀ (sends : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).plays = s.plays := by
    intro sends; induction sends with
    | nil => intro s; rfl
    | cons a l ih => intro s; exact ih _
  unfold CodedState.handle
  cases obs <;> simp [hsend, CodedState.observe]

private theorem coded_askedNext_step (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (n : ℕ) (r : Fin R) :
    (σ.states w lookahead (n + 1)).askedNext r = (σ.states w lookahead n).askedNext r
      ∨ (earliest ((σ.states w lookahead n).toState.key w) (σ.states w lookahead n).toState.due
          = some (.asked r ((σ.states w lookahead n).askedNext r))
        ∧ (σ.states w lookahead (n + 1)).askedNext r
            = (σ.states w lookahead n).askedNext r + 1) := by
  set st := σ.states w lookahead n
  show (st.step σ w lookahead).askedNext r = _ ∨ _
  unfold CodedState.step
  cases he : earliest (st.toState.key w) st.toState.due with
    | none => left; rfl
    | some e =>
        cases e with
        | handed b => left; exact coded_handle_askedNext σ w lookahead st _ _ _ ▸ rfl
        | asked r' b =>
            by_cases hrr : r' = r
            · subst hrr
              have hb : b = st.askedNext r' := by
                have hm := (earliest_spec _ _ _ he).1
                rcases st.toState.mem_due hm with h1 | ⟨r0, h2⟩ | ⟨p, _, h3⟩ | ⟨p, _, h4⟩
                · cases h1
                · injection h2 with hr0 hb0; subst hr0; exact hb0
                · cases h3
                · cases h4
              subst hb; right; refine ⟨rfl, ?_⟩
              change (st.step σ w lookahead).askedNext r' = st.askedNext r' + 1
              unfold CodedState.step; rw [he]; simp [Function.update_self]
            · left; dsimp only; simp [Function.update_of_ne (Ne.symm hrr)]
        | arrival p =>
            dsimp only; cases st.inFlight[p]? with
            | none => left; rfl
            | some m => left; exact congrFun (coded_handle_askedNext σ w lookahead _ _ _ _) r
        | timer p =>
            dsimp only; cases st.timers[p]? with
            | none => left; rfl
            | some u => left; exact congrFun (coded_handle_askedNext σ w lookahead _ _ _ _) r

/-- The request which authorized playback and the frames held then,
before any later delivery can change the available positions. -/
theorem asked_and_held_of_plays (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) {r : Fin R} {k : ℕ} {x : ℝ} (hx : σ.plays w lookahead r k = some x) :
    ∃ b n, k ∈ (w.speaker r).block b
      ∧ (σ.states w lookahead n).askedNext r = b
      ∧ earliest ((σ.states w lookahead n).toState.key w)
          (σ.states w lookahead n).toState.due = some (.asked r b)
      ∧ (σ (w.host r) ((σ.states w lookahead n).views (w.host r) ++
          [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
            .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k = some x
      ∧ ∀ f : ℕ, |(f : ℝ) - x| < (lookahead : ℕ) →
          f ∈ (σ.states w lookahead n).held (w.host r) := by
  unfold CodedSolution.plays at hx
  split_ifs at hx with hex
  set m := Nat.find hex
  have hm : k < (w.speaker r).first ((σ.states w lookahead m).askedNext r) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm
    simp [CodedSolution.states, CodedState.start, State.start, (w.speaker r).first_zero] at hm
  set n := m - 1
  have hmn : m = n + 1 := by omega
  have hprev : ¬ k < (w.speaker r).first ((σ.states w lookahead n).askedNext r) :=
    Nat.find_min hex (by omega)
  rcases coded_askedNext_step σ w lookahead n r with heq | ⟨he, hinc⟩
  · rw [hmn, heq] at hm; exact absurd hm hprev
  · set b := (σ.states w lookahead n).askedNext r
    have hmem : k ∈ (w.speaker r).block b := by
      unfold PlaybackDevice.block; rw [List.mem_range'_1]; rw [hmn, hinc] at hm
      have hlt := (w.speaker r).first_strictMono (Nat.lt_add_one b); omega
    refine ⟨b, n, hmem, rfl, he, ?_⟩
    rw [hmn] at hx
    change ((σ.states w lookahead n).step σ w lookahead).plays r k = some x at hx
    unfold CodedState.step at hx; rw [he, coded_handle_plays_eq] at hx
    simp only [true_and, hmem, ite_true] at hx
    split_ifs at hx with hlt
    unfold playable at hx
    cases hp : (σ (w.host r) ((σ.states w lookahead n).views (w.host r) ++
        [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k with
    | none => simp [hp] at hx
    | some y =>
      simp only [hp] at hx
      split_ifs at hx with h
      obtain rfl := Option.some.inj hx
      refine ⟨rfl, fun f hf => ?_⟩
      simpa only [Observation.frames, Finset.union_empty] using h.2 f hf

/-- **Where a played sample comes from** (`exists_asked_step_of_plays`). -/
theorem exists_asked_step_of_plays (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) {r : Fin R} {k : ℕ} {x : ℝ} (hx : σ.plays w lookahead r k = some x) :
    ∃ b n, k ∈ (w.speaker r).block b
      ∧ (σ.states w lookahead n).askedNext r = b
      ∧ earliest ((σ.states w lookahead n).toState.key w)
          (σ.states w lookahead n).toState.due = some (.asked r b)
      ∧ (σ (w.host r) ((σ.states w lookahead n).views (w.host r) ++
          [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
            .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k = some x := by
  obtain ⟨b,n,hk,hb,he,ha,_⟩ := asked_and_held_of_plays σ w lookahead hx
  exact ⟨b,n,hk,hb,he,ha⟩

end Generic

end Run

end Unisono.Solutions.Adaptive
