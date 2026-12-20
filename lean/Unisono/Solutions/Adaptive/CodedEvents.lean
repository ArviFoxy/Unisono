/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.CodedTransport

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport

/-- Whether an event is a timer firing. -/
def isTimerEvent {H : Type} {R : ℕ} {Msg : Type} (e : Event H R Msg) : Bool :=
  match e.observation with
  | .timer => true
  | _ => false

section CodedRun

variable {H : Type} {R : ℕ} {Msg : Type} [DecidableEq H]

/-- The views after `handle`: the event joins the view of the host that handles it. -/
theorem handle_views_eq (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (st : CodedState H R Msg) (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).views
      = Function.update st.views h (st.views h ++ [⟨(w.clock h).read t, obs⟩]) := by
  have hsend : ∀ (sends : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).views = s.views := by
    intro sends
    induction sends with
    | nil => intro s; rfl
    | cons a l ih => intro s; exact ih _
  show ((st.observe w h t obs).sendAll w h t _ _).views = _
  rw [hsend]
  rfl

/-- The messages sent after `handle`: those before, then the sends of the host's action, at
the event's true time, each counting what the host can make of it. -/
theorem handle_sent_eq (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (st : CodedState H R Msg) (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).sent = st.sent
      ++ (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).sends.map
        fun s => (⟨t, h, s.1, (s.2.2.authorize (st.held h ∪ obs.frames)).cost⟩ : Sent H) := by
  have key : ∀ (sends : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).sent = s.sent ++ sends.map
        fun x => (⟨t, h, x.1, (x.2.2.authorize (st.held h ∪ obs.frames)).cost⟩ : Sent H) := by
    intro sends
    induction sends with
    | nil => intro s; simp [CodedState.sendAll]
    | cons a l ih =>
        intro s
        rw [show s.sendAll w h t (st.held h ∪ obs.frames) (a :: l)
          = (s.send w h t a.1 a.2.1 (a.2.2.authorize (st.held h ∪ obs.frames))).sendAll w h t
            (st.held h ∪ obs.frames) l from rfl, ih]
        simp [CodedState.send]
  show ((st.observe w h t obs).sendAll w h t _ _).sent = _
  rw [key]
  rfl

/-- `handle` keeps the next blocks, and sends at least as many messages as it puts in
transit. -/
theorem handle_counts (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (st : CodedState H R Msg) (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).handedNext = st.handedNext
      ∧ (st.handle σ w la h t obs).askedNext = st.askedNext
      ∧ (st.handle σ w la h t obs).inFlight.length + st.sent.length
        ≤ st.inFlight.length + (st.handle σ w la h t obs).sent.length := by
  have key : ∀ (sends : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).inFlight.length + s.sent.length
        ≤ s.inFlight.length + (s.sendAll w h t (st.held h ∪ obs.frames) sends).sent.length := by
    intro sends
    induction sends with
    | nil => exact fun s => le_rfl
    | cons a l ih =>
        intro s
        set s' := s.send w h t a.1 a.2.1 (a.2.2.authorize (st.held h ∪ obs.frames))
        have h1 := ih s'
        have h2 : s'.inFlight.length ≤ s.inFlight.length + 1 := by
          simp only [s', CodedState.send]
          split <;> simp
        have h3 : s'.sent.length = s.sent.length + 1 := by simp [s', CodedState.send]
        change (s'.sendAll w h t (st.held h ∪ obs.frames) l).inFlight.length + s.sent.length
          ≤ s.inFlight.length + (s'.sendAll w h t (st.held h ∪ obs.frames) l).sent.length
        omega
  have hf := CodedState.sendAll_fields w h t (st.held h ∪ obs.frames)
    (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).sends (st.observe w h t obs)
  exact ⟨hf.2.2.1, hf.2.2.2.1, key _ _⟩

/-- **One step of a coded run** (`step_eq_cases`): host `h` handles the earliest pending event,
an observation `obs` at the step's true time: the next capture handover, the next request of a
speaker, the arrival of a message in transit at index `q`, or the pending timer at index `q`. -/
theorem step_eq_cases (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) :
    ∃ (h : H) (obs : Observation H R (Msg × CodedSend)),
      let st := σ.states w la n
      let ev : Event H R (Msg × CodedSend) := ⟨(w.clock h).read (σ.eventTime w la n), obs⟩
      (σ.eventTime w la n = w.source.handed st.handedNext ∧ isTimerEvent ev = false
        ∧ (∀ r outs rep, obs ≠ .asked r outs rep)
        ∧ σ.states w la (n + 1) = { st.handle σ w la h (σ.eventTime w la n) obs with
          handedNext := st.handedNext + 1 })
      ∨ (∃ r, σ.eventTime w la n = (w.speaker r).asked (st.askedNext r) ∧ isTimerEvent ev = false
        ∧ h = w.host r
        ∧ earliest (st.toState.key w) st.toState.due = some (.asked r (st.askedNext r))
        ∧ obs = .asked r ((w.speaker r).block (st.askedNext r))
          ((w.speaker r).reported (st.askedNext r))
        ∧ σ.states w la (n + 1) = { st.handle σ w la h (σ.eventTime w la n) obs with
          askedNext := Function.update st.askedNext r (st.askedNext r + 1) })
      ∨ (∃ q < st.inFlight.length, isTimerEvent ev = false ∧ (∀ r outs rep, obs ≠ .asked r outs rep)
        ∧ σ.states w la (n + 1) = ({ st with inFlight := st.inFlight.eraseIdx q }).handle σ w la h
          (σ.eventTime w la n) obs)
      ∨ (∃ (q : ℕ) (u : Timer H), st.timers[q]? = some u ∧ u.host = h
        ∧ u.time = σ.eventTime w la n ∧ obs = .timer
        ∧ σ.states w la (n + 1) = ({ st with timers := st.timers.eraseIdx q }).handle σ w la h
          (σ.eventTime w la n) obs) := by
  set st := σ.states w la n with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have ht : σ.eventTime w la n = (st.toState.key w e).1 := by
    unfold CodedSolution.eventTime
    rw [← hst, he]
  have hs : σ.states w la (n + 1) = st.step σ w la := rfl
  rcases st.toState.mem_due (earliest_spec _ _ _ he).1 with rfl | ⟨r, rfl⟩ | ⟨q, hq, rfl⟩
    | ⟨q, hq, rfl⟩
  · refine ⟨w.sender, .handed ((w.source.brings st.handedNext).map fun k => (k, w.target k))
      (w.source.reported st.handedNext), Or.inl ⟨ht, rfl, fun _ _ _ => nofun, ?_⟩⟩
    rw [hs, show σ.eventTime w la n = w.source.handed st.handedNext from ht]
    unfold CodedState.step; rw [he]
  · refine ⟨w.host r, .asked r ((w.speaker r).block (st.askedNext r))
      ((w.speaker r).reported (st.askedNext r)), Or.inr (Or.inl ⟨r, ht, rfl, rfl, he, rfl, ?_⟩)⟩
    rw [hs, show σ.eventTime w la n = (w.speaker r).asked (st.askedNext r) from ht]
    unfold CodedState.step; rw [he]
  · have hm := List.getElem?_eq_getElem hq
    have ht' : σ.eventTime w la n = st.inFlight[q].arrival := by
      rw [ht]; simp only [State.key, hm, Option.map_some, Option.getD_some]
    refine ⟨st.inFlight[q].destination, .received st.inFlight[q].origin st.inFlight[q].contents
      (st.brought st.inFlight[q]) ((w.clock st.inFlight[q].destination).read
        st.inFlight[q].reached), Or.inr (Or.inr (Or.inl ⟨q, hq, rfl, fun _ _ _ => nofun, ?_⟩))⟩
    rw [hs, ht']; unfold CodedState.step; rw [he]; simp only [hm]
  · have hm := List.getElem?_eq_getElem hq
    have ht' : σ.eventTime w la n = st.timers[q].time := by
      rw [ht]; simp only [State.key, hm, Option.map_some, Option.getD_some]
    refine ⟨st.timers[q].host, .timer,
      Or.inr (Or.inr (Or.inr ⟨q, _, hm, rfl, ht'.symm, rfl, ?_⟩))⟩
    rw [hs, ht']; unfold CodedState.step; rw [he]; simp only [hm]

/-- **One step of a coded run, by views and messages sent** (`states_succ_cases`): a host `h`
handles an event `obs` at the step's true time `eventTime n`: the event joins `h`'s view, and the
sends of `h`'s action join the messages sent. A request of speaker `r` is handled only at `r`'s
host, when it is the earliest pending event. -/
theorem states_succ_cases (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) :
    ∃ (h : H) (obs : Observation H R (Msg × CodedSend)),
      (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views h
          ((σ.states w la n).views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])
      ∧ (σ.states w la (n + 1)).sent = (σ.states w la n).sent
          ++ (σ h ((σ.states w la n).views h
            ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).sends.map
            (fun s => (⟨σ.eventTime w la n, h, s.1,
              (s.2.2.authorize ((σ.states w la n).held h ∪ obs.frames)).cost⟩ : Sent H))
      ∧ ∀ r outs rep, obs = .asked r outs rep → h = w.host r
          ∧ earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
            = some (.asked r ((σ.states w la n).askedNext r)) := by
  obtain ⟨h, obs, hcase⟩ := step_eq_cases σ w la n
  refine ⟨h, obs, ?_⟩
  rcases hcase with ⟨-, -, hna, hs⟩ | ⟨r, -, -, hh, he, rfl, hs⟩ | ⟨q, -, -, hna, hs⟩
    | ⟨q, u, -, -, -, rfl, hs⟩ <;> rw [hs] <;>
    refine ⟨handle_views_eq σ w la _ _ _ _, handle_sent_eq σ w la _ _ _ _, ?_⟩
  · exact fun r outs rep hobs => absurd hobs (hna r outs rep)
  · intro r' outs rep hobs
    injection hobs with hr
    subst hr
    exact ⟨hh, he⟩
  · exact fun r outs rep hobs => absurd hobs (hna r outs rep)
  · exact fun _ _ _ => nofun

/-- `askedNext r` stays, or the step handles the request of block `askedNext r` and moves on. -/
theorem askedNext_succ (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ)
    (r : Fin R) :
    (σ.states w la (n + 1)).askedNext r = (σ.states w la n).askedNext r
      ∨ (earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
          = some (.asked r ((σ.states w la n).askedNext r))
        ∧ (σ.states w la (n + 1)).askedNext r = (σ.states w la n).askedNext r + 1) := by
  obtain ⟨h, obs, hcase⟩ := step_eq_cases σ w la n
  rcases hcase with ⟨-, -, -, hs⟩ | ⟨r', -, -, -, he, -, hs⟩ | ⟨q, -, -, -, hs⟩
    | ⟨q, u, -, -, -, -, hs⟩ <;> rw [hs]
  · exact Or.inl (congrFun (handle_counts σ w la _ _ _ _).2.1 r)
  · by_cases hr : r' = r
    · subst hr
      exact Or.inr ⟨he, Function.update_self ..⟩
    · exact Or.inl (Function.update_of_ne (Ne.symm hr) _ _)
  all_goals exact Or.inl (congrFun (handle_counts σ w la _ _ _ _).2.1 r)

/-- `askedNext r` does not decrease along the run. -/
theorem askedNext_monotone (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (r : Fin R) :
    Monotone fun n => (σ.states w la n).askedNext r := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases askedNext_succ σ w la n r with h | ⟨_, h⟩
  · rw [h]
  · rw [h]; omega

/-- At the step that handles the request of block `b` of `r`, `askedNext r` moves to `b + 1`. -/
theorem askedNext_succ_of_asked (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    {r : Fin R} {b n : ℕ}
    (he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
      = some (.asked r b)) : (σ.states w la (n + 1)).askedNext r = b + 1 := by
  show ((σ.states w la n).step σ w la).askedNext r = b + 1
  unfold CodedState.step
  rw [he]
  simp [Function.update_self]

/-- **The request of a block is handled at one step** (`asked_step_eq`). -/
theorem asked_step_eq (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) {r : Fin R}
    {b n₁ n₂ : ℕ} (hb₁ : (σ.states w la n₁).askedNext r = b)
    (he₁ : earliest ((σ.states w la n₁).toState.key w) (σ.states w la n₁).toState.due
      = some (.asked r b))
    (hb₂ : (σ.states w la n₂).askedNext r = b)
    (he₂ : earliest ((σ.states w la n₂).toState.key w) (σ.states w la n₂).toState.due
      = some (.asked r b)) : n₁ = n₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := askedNext_succ_of_asked σ w la he₁
    have h2 := askedNext_monotone σ w la r (show n₁ + 1 ≤ n₂ by omega)
    simp only at h2
    omega
  · have h1 := askedNext_succ_of_asked σ w la he₂
    have h2 := askedNext_monotone σ w la r (show n₂ + 1 ≤ n₁ by omega)
    simp only at h2
    omega

/-- The views after the step that handles the request of block `b` of speaker `r`. -/
theorem asked_step_views (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) {r : Fin R}
    {b n : ℕ}
    (he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
      = some (.asked r b)) :
    (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views (w.host r)
      ((σ.states w la n).views (w.host r) ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩]) := by
  show ((σ.states w la n).step σ w la).views = _
  unfold CodedState.step
  rw [he]
  exact handle_views_eq σ w la _ _ _ _

end CodedRun

section Playout

variable {H : Type} {R : ℕ}

/-- A sample of block `b` lies in `[first b, first (b + 1))`. -/
theorem mem_block_iff (d : PlaybackDevice) (b k : ℕ) :
    k ∈ d.block b ↔ d.first b ≤ k ∧ k < d.first (b + 1) := by
  unfold PlaybackDevice.block
  rw [List.mem_range'_1]
  have := d.first_strictMono (Nat.lt_succ_self b)
  omega

variable [DecidableEq H]

/-- A sample in a later or the same block lies in a block no earlier. -/
theorem block_le {d : PlaybackDevice} {b₁ b₂ k₁ k₂ : ℕ} (h₁ : k₁ ∈ d.block b₁)
    (h₂ : k₂ ∈ d.block b₂) (hk : k₁ ≤ k₂) : b₁ ≤ b₂ := by
  rw [mem_block_iff] at h₁ h₂
  by_contra hb
  have := d.first_strictMono.monotone (show b₂ + 1 ≤ b₁ by omega)
  omega

/-- The next sample lies in the same block or starts the next one. -/
theorem block_succ {d : PlaybackDevice} {b₁ b₂ k : ℕ} (h₁ : k ∈ d.block b₁)
    (h₂ : k + 1 ∈ d.block b₂) : b₂ = b₁ ∨ (b₂ = b₁ + 1 ∧ d.first b₂ = k + 1) := by
  have hle := block_le h₁ h₂ (Nat.le_succ k)
  rw [mem_block_iff] at h₁ h₂
  rcases Nat.lt_or_ge b₁ b₂ with hlt | hge
  · right
    have hb : b₂ = b₁ + 1 := by
      by_contra hne
      have h4 := d.first_strictMono (show b₁ + 1 < b₂ by omega)
      omega
    subst hb
    exact ⟨rfl, by omega⟩
  · left
    omega

end Playout

variable {H : Type} {R : ℕ} [DecidableEq H]

variable {H : Type} {R : ℕ}

variable [DecidableEq H]

section BudgetRun

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **Readings along a view do not decrease** (`views_reading_sorted`), and none is past the
host's reading at the event of the current step. -/
theorem views_reading_sorted {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (i : H) (n : ℕ) :
    ((σ.states w la n).views i).Pairwise (fun a b => a.reading ≤ b.reading)
      ∧ ∀ e ∈ (σ.states w la n).views i, e.reading ≤ (w.clock i).read (σ.eventTime w la n) := by
  induction n with
  | zero => exact ⟨List.Pairwise.nil, fun e he => absurd he List.not_mem_nil⟩
  | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hmono : (w.clock i).read (σ.eventTime w la n)
          ≤ (w.clock i).read (σ.eventTime w la (n + 1)) :=
        (w.clock i).strictMono.monotone (CodedSolution.eventTime_mono σ w la (Nat.le_succ n))
      obtain ⟨h, obs, hv, -, -⟩ := states_succ_cases σ w la n
      rw [hv]
      by_cases hh : h = i
      · subst hh
        rw [Function.update_self]
        refine ⟨List.pairwise_append.2 ⟨ih1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩,
          fun e he => ?_⟩
        · rw [List.mem_singleton.1 hb]
          exact ih2 a ha
        · rcases List.mem_append.1 he with he | he
          · exact (ih2 e he).trans hmono
          · rw [List.mem_singleton.1 he]
            exact hmono
      · rw [Function.update_of_ne (Ne.symm hh)]
        exact ⟨ih1, fun e he => (ih2 e he).trans hmono⟩

/-- Sums along lists related elementwise by `f a ≤ g b`. -/
theorem forall₂_sum_le {α β : Type} {Rel : α → β → Prop} {f : α → ℕ} {g : β → ℕ}
    (hR : ∀ a b, Rel a b → f a ≤ g b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → (l₁.map f).sum ≤ (l₂.map g).sum
  | _, _, .nil => le_rfl
  | _, _, .cons h hs => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hR _ _ h) (forall₂_sum_le hR hs)

end BudgetRun

section Progress

variable {H : Type} {R : ℕ} {Msg : Type}

/-- Lowering one term of a sum of differences by one. -/
theorem sum_sub_succ {ι : Type} [Fintype ι] [DecidableEq ι] (f g g' : ι → ℕ) (i : ι)
    (hi : g i < f i) (hgi : g' i = g i + 1) (hg : ∀ j, j ≠ i → g' j = g j) :
    ∑ j, (f j - g' j) + 1 = ∑ j, (f j - g j) := by
  rw [← Finset.add_sum_erase _ (fun j => f j - g' j) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => f j - g j) (Finset.mem_univ i),
    Finset.sum_congr rfl (g := fun j => f j - g j) fun j hj => by
      rw [hg j (Finset.ne_of_mem_erase hj)], hgi]
  omega

/-- Counting a list by the fibers of a map into a finite set that holds its values. -/
theorem length_le_sum_fibers {α β : Type} [DecidableEq β] (key : α → β) (S : Finset β) :
    ∀ L : List α, (∀ x ∈ L, key x ∈ S) →
      L.length ≤ ∑ b ∈ S, (L.filter fun x => key x = b).length
  | [], _ => Nat.zero_le _
  | x :: L, hL => by
      have ih := length_le_sum_fibers key S L fun y hy => hL y (List.mem_cons_of_mem _ hy)
      have h1 : ∀ b, ((x :: L).filter fun y => key y = b).length
          = (L.filter fun y => key y = b).length + if key x = b then 1 else 0 := fun b => by
        by_cases hb : key x = b <;> simp [hb]
      rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_add_distrib,
        Finset.sum_ite_eq S (key x) fun _ => 1, ite_eq_left (hL x List.mem_cons_self),
        List.length_cons]
      omega

/-- Erasing the entry at index `p` of a list removes it from the count. -/
theorem countP_eraseIdx {α : Type} (q : α → Bool) {l : List α} {p : ℕ} {a : α}
    (hp : l[p]? = some a) : (l.eraseIdx p).countP q + (if q a then 1 else 0) = l.countP q := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  conv_rhs => rw [← List.take_append_drop p l]
  rw [List.eraseIdx_eq_take_drop_succ, List.drop_eq_getElem_cons hlt]
  simp only [List.countP_append, List.countP_cons]
  omega

variable [DecidableEq H]

/-- The timer events of a view after one more event. -/
theorem countP_update (views : H → List (Event H R Msg)) (h' : H) (ev : Event H R Msg)
    (h : H) : (Function.update views h' (views h' ++ [ev]) h).countP isTimerEvent
      = (views h).countP isTimerEvent + if h = h' ∧ isTimerEvent ev = true then 1 else 0 := by
  by_cases hh : h = h'
  · subst hh
    simp [List.countP_append]
  · simp [hh]

/-- The messages of a run are sent at the true times of its steps. -/
theorem sent_time (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) :
    ∀ s ∈ (σ.states w la n).sent, ∃ m < n, s.time = σ.eventTime w la m := by
  induction n with
  | zero => exact fun s hs => absurd hs List.not_mem_nil
  | succ n ih =>
      intro s hs
      obtain ⟨h, obs, -, hsent, -⟩ := states_succ_cases σ w la n
      rw [hsent, List.mem_append] at hs
      rcases hs with hs | hs
      · obtain ⟨m, hm, hmt⟩ := ih s hs
        exact ⟨m, by omega, hmt⟩
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
        exact ⟨n, Nat.lt_succ_self n, rfl⟩

/-- What remains to happen by a true time (`remaining`): blocks to hand over out of `Bh` and to
request out of `Ba`, messages to send out of `S` and to deliver, and timer events out of `C`. -/
def remaining [Fintype H] (Bh S : ℕ) (Ba : Fin R → ℕ) (C : H → ℕ) (st : CodedState H R Msg) :
    ℕ :=
  (Bh - st.handedNext) + ∑ r, (Ba r - st.askedNext r) + (S - st.sent.length)
    + st.inFlight.length + ∑ h, (C h - (st.views h).countP isTimerEvent)

/-- **Each step by `T` lowers what remains** (`remaining_step`): when `Bh` blocks are handed over
and `Ba r` blocks requested after `T`, at most `S` messages are sent, and a timer that fires by
`T` finds fewer than `C` timer events at its host, a step by `T` lowers `remaining` by one. -/
theorem remaining_step [Fintype H] (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    {T : Time} {Bh S : ℕ} {Ba : Fin R → ℕ} {C : H → ℕ} (hBh : T < w.source.handed Bh)
    (hBa : ∀ r, T < (w.speaker r).asked (Ba r)) (n : ℕ) (hn : σ.eventTime w la n ≤ T)
    (hS : (σ.states w la (n + 1)).sent.length ≤ S)
    (hC : ∀ (q : ℕ) (u : Timer H), (σ.states w la n).timers[q]? = some u → u.time ≤ T →
      ((σ.states w la n).views u.host).countP isTimerEvent < C u.host) :
    remaining Bh S Ba C (σ.states w la (n + 1)) + 1 ≤ remaining Bh S Ba C (σ.states w la n) := by
  have hsame : ∀ (views : H → List (Event H R (Msg × CodedSend))) h' ev,
      isTimerEvent ev = false → ∑ h, (C h - (Function.update views h' (views h' ++ [ev]) h).countP
        isTimerEvent) = ∑ h, (C h - (views h).countP isTimerEvent) :=
    fun views h' ev hev => Finset.sum_congr rfl fun h _ => by rw [countP_update]; simp [hev]
  obtain ⟨h, obs, hcase⟩ := step_eq_cases σ w la n
  set st := σ.states w la n
  rcases hcase with ⟨ht, hev, -, hs⟩ | ⟨r, ht, hev, -, -, -, hs⟩ | ⟨q, hq, hev, -, hs⟩
    | ⟨q, u, hu, huh, hut, rfl, hs⟩
  · have hb : st.handedNext < Bh := lt_of_not_ge fun hge =>
      absurd (hn.trans_lt hBh) (not_lt.2 (ht ▸ w.source.handed_mono hge))
    obtain ⟨-, h2, h3⟩ := handle_counts σ w la st h (σ.eventTime w la n) obs
    rw [hs] at hS ⊢
    dsimp only [remaining] at hS ⊢
    rw [h2, handle_views_eq, hsame _ _ _ hev]
    omega
  · have hb : st.askedNext r < Ba r := lt_of_not_ge fun hge =>
      absurd (hn.trans_lt (hBa r)) (not_lt.2 (ht ▸ (w.speaker r).asked_mono hge))
    obtain ⟨h1, -, h3⟩ := handle_counts σ w la st h (σ.eventTime w la n) obs
    have hsum := sum_sub_succ Ba st.askedNext
      (Function.update st.askedNext r (st.askedNext r + 1)) r hb (Function.update_self ..)
      fun j hj => Function.update_of_ne hj _ _
    rw [hs] at hS ⊢
    dsimp only [remaining] at hS ⊢
    rw [h1, handle_views_eq, hsame _ _ _ hev]
    omega
  · obtain ⟨h1, h2, h3⟩ := handle_counts σ w la { st with inFlight := st.inFlight.eraseIdx q } h
      (σ.eventTime w la n) obs
    rw [hs] at hS ⊢
    dsimp only [remaining]
    rw [h1, h2, handle_views_eq, hsame _ _ _ hev]
    dsimp only at h3 ⊢
    rw [List.length_eraseIdx_of_lt hq] at h3
    omega
  · subst huh
    obtain ⟨h1, h2, h3⟩ := handle_counts σ w la { st with timers := st.timers.eraseIdx q } u.host
      (σ.eventTime w la n) .timer
    have hsum := sum_sub_succ C (fun h => (st.views h).countP isTimerEvent)
      (fun h => (Function.update st.views u.host (st.views u.host
        ++ [⟨(w.clock u.host).read (σ.eventTime w la n), .timer⟩]) h).countP isTimerEvent) u.host
      (hC q u hu (by rw [hut]; exact hn)) (by simp [isTimerEvent])
      fun j hj => by simp [hj]
    rw [hs] at hS ⊢
    dsimp only [remaining]
    rw [h1, h2, handle_views_eq]
    dsimp only at h3 hsum ⊢
    omega

end Progress

end Unisono.Solutions.Adaptive
