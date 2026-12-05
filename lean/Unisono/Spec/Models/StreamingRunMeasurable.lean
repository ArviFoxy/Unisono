/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingDisturbanceLower
public import Unisono.Spec.Follower

/-!
# Automatic measurability of solution runs in `StreamingWorld`

Equips `Option`, `List`, `Observation`, `Event`, `Action`, `InFlight`, `Timer`,
`Sent`, and `State` with standard Borel measurable structures (scoped in
`Unisono.Spec.StreamingWorld.RunMeasurable`), using the injective encoding
`List α ↪ ℕ × (ℕ → Option α)` so all list combinators (`cons`, `append`,
`map`, `eraseIdx`, `getElem?`, `foldl`, `filterMap`, `earliest`) preserve
measurability without dependent-type casts.

Main results:
* `MeasurableSolution`: a solution `σ` whose per-host action map `σ h` is
  measurable from `List (Event H R Msg)` to `Action H Msg`.
* `MeasurableSolution.measurablePlays`: every measurable solution automatically
  satisfies `StreamingWorld.measurablePlays` in every member `f : Member m`.
* `MeasurableSolution.measurableCost`: every measurable solution automatically
  satisfies `StreamingWorld.measurableCost` in every member `f : Member m`
  and for every objective weight vector `c`.
* `MeasurableSolution.followed`: wrapping a measurable solution in
  `Spec.Solution.followed u J` preserves `MeasurableSolution`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (backlog backlogM measurable_backlogM measurable_backlogM_comp backlogM_eq
  backlogM_eq_iSup isBacklog_backlog Tame handledAt valueAfter valueAfter_eq measurable_valueAfter
  ratAfter measurable_ratAfter tendsto_ratAfter)

namespace RunMeasurable

/-! ## 1. Standard Borel measurable spaces on `Option`, `List`, and run types -/

/-- Embedding `Option α ↪ Unit ⊕ α`. -/
def optionEmbed {α : Type*} : Option α → Unit ⊕ α
  | none => Sum.inl ()
  | some a => Sum.inr a

/-- Embedding `List α ↪ ℕ × (ℕ → Option α)`. -/
def listEmbed {α : Type*} (l : List α) : ℕ × (ℕ → Option α) :=
  (l.length, fun k => l[k]?)

scoped instance instMeasurableSpaceOption {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Option α) :=
  MeasurableSpace.comap optionEmbed inferInstance

scoped instance instDiscreteMeasurableSpaceOption {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] : DiscreteMeasurableSpace (Option α) := by
  refine ⟨fun s => ?_⟩
  refine ⟨optionEmbed '' s, ?_, ?_⟩
  · change MeasurableSet (Sum.inl ⁻¹' (optionEmbed '' s)) ∧ MeasurableSet (Sum.inr ⁻¹' (optionEmbed '' s))
    exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩
  · ext o
    simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨o', ho', heq⟩ => ?_, fun ho => ⟨o, ho, rfl⟩⟩
    have hinj : o' = o := by cases o' <;> cases o <;> simp_all [optionEmbed]
    exact hinj ▸ ho'

scoped instance instMeasurableSpaceList {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (List α) :=
  MeasurableSpace.comap listEmbed inferInstance

scoped instance instMeasurableSpaceFinsetNat : MeasurableSpace (Finset ℕ) := ⊤

scoped instance instDiscreteMeasurableSpaceFinsetNat :
    DiscreteMeasurableSpace (Finset ℕ) := ⟨fun _ => trivial⟩

/-- Measurable embedding of `Observation H R Msg`. -/
def obsEmbed {H : Type} {R : ℕ} {Msg : Type} :
    Observation H R Msg →
      (List (ℕ × ℝ) × ℝ) ⊕ (Fin R × List ℕ × ℝ) ⊕ (H × Msg × Finset ℕ × ℝ) ⊕ Unit
  | .handed frames rep => Sum.inl (frames, rep)
  | .asked r outs rep => Sum.inr (Sum.inl (r, outs, rep))
  | .received i c fs st => Sum.inr (Sum.inr (Sum.inl (i, c, fs, st)))
  | .timer => Sum.inr (Sum.inr (Sum.inr ()))

scoped instance instMeasurableSpaceObservation {H : Type} {R : ℕ} {Msg : Type}
    [MeasurableSpace H] [MeasurableSpace Msg] :
    MeasurableSpace (Observation H R Msg) :=
  MeasurableSpace.comap obsEmbed inferInstance

scoped instance instMeasurableSpaceEvent {H : Type} {R : ℕ} {Msg : Type}
    [MeasurableSpace H] [MeasurableSpace Msg] :
    MeasurableSpace (Event H R Msg) :=
  MeasurableSpace.comap (fun e : Event H R Msg => (e.reading, e.observation)) inferInstance

scoped instance instMeasurableSpaceAction {H : Type} {Msg : Type}
    [MeasurableSpace H] [MeasurableSpace Msg] :
    MeasurableSpace (Action H Msg) :=
  MeasurableSpace.comap (fun a : Action H Msg => (a.sends, a.timers, a.plays)) inferInstance

scoped instance instMeasurableSpaceInFlight {H : Type} {Msg : Type}
    [MeasurableSpace H] [MeasurableSpace Msg] :
    MeasurableSpace (InFlight H Msg) :=
  MeasurableSpace.comap
    (fun m : InFlight H Msg => (m.arrival, m.reached, m.origin, m.destination, m.contents, m.frames))
    inferInstance

scoped instance instMeasurableSpaceTimer {H : Type} [MeasurableSpace H] :
    MeasurableSpace (Timer H) :=
  MeasurableSpace.comap (fun t : Timer H => (t.time, t.host)) inferInstance

scoped instance instMeasurableSpaceSent {H : Type} [MeasurableSpace H] :
    MeasurableSpace (Sent H) :=
  MeasurableSpace.comap (fun s : Sent H => (s.time, s.origin, s.destination, s.frames)) inferInstance

scoped instance instMeasurableSpaceState {H : Type} {R : ℕ} {Msg : Type}
    [MeasurableSpace H] [MeasurableSpace Msg] :
    MeasurableSpace (State H R Msg) :=
  MeasurableSpace.comap
    (fun st : State H R Msg =>
      (st.views, st.handedNext, st.askedNext, st.inFlight, st.timers,
        st.sentCount, st.held, st.plays, st.sent))
    inferInstance

scoped instance instMeasurableSpaceDue {R : ℕ} : MeasurableSpace (Due R) := ⊤

scoped instance instDiscreteMeasurableSpaceDue {R : ℕ} : DiscreteMeasurableSpace (Due R) :=
  ⟨fun _ => trivial⟩

scoped instance instCountableDue {R : ℕ} : Countable (Due R) := by
  refine Function.Injective.countable (β := ℕ ⊕ (Fin R × ℕ) ⊕ ℕ ⊕ ℕ) (f := fun e =>
    match e with
    | .handed b => Sum.inl b
    | .asked r b => Sum.inr (Sum.inl (r, b))
    | .arrival p => Sum.inr (Sum.inr (Sum.inl p))
    | .timer p => Sum.inr (Sum.inr (Sum.inr p))) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-! ### Option measurability combinators -/

section OptionComb

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem measurable_optionEmbed : Measurable (optionEmbed (α := α)) :=
  comap_measurable _

theorem measurable_option_iff {f : β → Option α} :
    Measurable f ↔ Measurable (fun x => optionEmbed (f x)) := by
  rw [measurable_iff_comap_le, instMeasurableSpaceOption, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
  rfl

theorem measurable_some : Measurable (Option.some (α := α)) :=
  measurable_option_iff.mpr measurable_inr

theorem measurable_option_elim {g : β → γ} {h : β → α → γ} {f : β → Option α}
    (hg : Measurable g) (hh : Measurable (Function.uncurry h)) (hf : Measurable f) :
    Measurable fun x => (f x).elim (g x) (h x) := by
  have hsum : Measurable fun p : β × (Unit ⊕ α) => Sum.elim (fun _ => g p.1) (h p.1) p.2 := by
    have heq : (fun p : β × (Unit ⊕ α) => Sum.elim (fun _ => g p.1) (h p.1) p.2)
        = (Sum.elim (fun p : β × Unit => g p.1) (fun p : β × α => h p.1 p.2))
          ∘ (MeasurableEquiv.prodSumDistrib β Unit α) := by
      funext ⟨x, s⟩; cases s <;> rfl
    rw [heq]
    exact (Measurable.sumElim (hg.comp measurable_fst) hh).comp
      (MeasurableEquiv.prodSumDistrib β Unit α).measurable
  have hcomp : (fun x => (f x).elim (g x) (h x))
      = (fun p : β × (Unit ⊕ α) => Sum.elim (fun _ => g p.1) (h p.1) p.2)
        ∘ (fun x => (x, optionEmbed (f x))) := by
    funext x; cases hfx : f x <;> simp [optionEmbed, hfx]
  rw [hcomp]
  exact hsum.comp (measurable_id.prodMk (measurable_optionEmbed.comp hf))

theorem measurable_option_map {h : β → α → γ} {f : β → Option α}
    (hh : Measurable (Function.uncurry h)) (hf : Measurable f) :
    Measurable fun x => (f x).map (h x) := by
  have heq : (fun x => (f x).map (h x)) = fun x => (f x).elim none (fun a => some (h x a)) := by
    funext x; cases f x <;> rfl
  rw [heq]
  exact measurable_option_elim measurable_const (measurable_some.comp hh) hf

theorem measurable_option_getD {g : β → α} {f : β → Option α}
    (hg : Measurable g) (hf : Measurable f) :
    Measurable fun x => (f x).getD (g x) := by
  have heq : (fun x => (f x).getD (g x)) = fun x => (f x).elim (g x) (fun a => a) := by
    funext x; cases f x <;> rfl
  rw [heq]
  exact measurable_option_elim hg measurable_snd hf

theorem measurable_option_isSome {f : β → Option α} (hf : Measurable f) :
    Measurable fun x => (f x).isSome := by
  have heq : (fun x => (f x).isSome) = fun x => (f x).elim false (fun _ => true) := by
    funext x; cases f x <;> rfl
  rw [heq]
  exact measurable_option_elim measurable_const measurable_const hf

theorem measurableSet_option_isSome {f : β → Option α} (hf : Measurable f) :
    MeasurableSet {x | (f x).isSome} :=
  (measurableSet_singleton true).preimage (measurable_option_isSome hf)

end OptionComb

/-! ### List measurability combinators -/

section ListComb

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem measurable_listEmbed : Measurable (listEmbed (α := α)) :=
  comap_measurable _

theorem measurable_list_iff {f : β → List α} :
    Measurable f ↔
      Measurable (fun x => (f x).length) ∧ ∀ k : ℕ, Measurable (fun x => (f x)[k]?) := by
  have h1 : Measurable f ↔ Measurable (fun x => listEmbed (f x)) := by
    rw [measurable_iff_comap_le, instMeasurableSpaceList, MeasurableSpace.comap_comp,
      ← measurable_iff_comap_le]
    rfl
  rw [h1]
  unfold listEmbed
  constructor
  · intro hf
    exact ⟨hf.fst, fun k => (measurable_pi_apply k).comp hf.snd⟩
  · rintro ⟨hlen, hget⟩
    exact hlen.prodMk (measurable_pi_iff.mpr hget)

theorem measurable_list_length {f : β → List α} (hf : Measurable f) :
    Measurable fun x => (f x).length :=
  (measurable_list_iff.mp hf).1

theorem measurable_list_getElem?_const {f : β → List α} (hf : Measurable f) (k : ℕ) :
    Measurable fun x => (f x)[k]? :=
  (measurable_list_iff.mp hf).2 k

theorem measurable_list_getElem? {f : β → List α} {p : β → ℕ}
    (hf : Measurable f) (hp : Measurable p) :
    Measurable fun x => (f x)[p x]? := by
  have heval : Measurable fun q : List α × ℕ => q.1[q.2]? :=
    measurable_from_prod_countable_left fun k => measurable_list_getElem?_const measurable_id k
  exact heval.comp (hf.prodMk hp)

theorem measurable_list_cons {a : β → α} {l : β → List α}
    (ha : Measurable a) (hl : Measurable l) :
    Measurable fun x => a x :: l x := by
  rw [measurable_list_iff]
  refine ⟨(measurable_list_length hl).add measurable_const, fun k => ?_⟩
  cases k with
  | zero => exact measurable_some.comp ha
  | succ k => exact measurable_list_getElem?_const hl k

theorem measurable_list_append {l₁ l₂ : β → List α}
    (hl₁ : Measurable l₁) (hl₂ : Measurable l₂) :
    Measurable fun x => l₁ x ++ l₂ x := by
  rw [measurable_list_iff]
  have hlen : (fun x => (l₁ x ++ l₂ x).length) = fun x => (l₁ x).length + (l₂ x).length :=
    funext fun x => List.length_append
  refine ⟨hlen ▸ (measurable_list_length hl₁).add (measurable_list_length hl₂), fun k => ?_⟩
  have heq : (fun x => (l₁ x ++ l₂ x)[k]?)
      = fun x => if k < (l₁ x).length then (l₁ x)[k]? else (l₂ x)[k - (l₁ x).length]? := by
    funext x
    by_cases hk : k < (l₁ x).length
    · rw [ite_eq_left hk, List.getElem?_append_left hk]
    · rw [ite_eq_right hk, List.getElem?_append_right (not_lt.mp hk)]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_list_length hl₁))
    (measurable_list_getElem?_const hl₁ k)
    (measurable_list_getElem? hl₂ (measurable_const.sub (measurable_list_length hl₁)))

theorem measurable_list_map {g : β → α → γ} {l : β → List α}
    (hg : Measurable (Function.uncurry g)) (hl : Measurable l) :
    Measurable fun x => (l x).map (g x) := by
  rw [measurable_list_iff]
  refine ⟨by simpa using measurable_list_length hl, fun k => ?_⟩
  have heq : (fun x => ((l x).map (g x))[k]?) = fun x => ((l x)[k]?).map (g x) := by
    funext x; exact List.getElem?_map
  rw [heq]
  exact measurable_option_map hg (measurable_list_getElem?_const hl k)

theorem measurable_list_eraseIdx {l : β → List α} {p : β → ℕ}
    (hl : Measurable l) (hp : Measurable p) :
    Measurable fun x => (l x).eraseIdx (p x) := by
  rw [measurable_list_iff]
  refine ⟨?_, fun k => ?_⟩
  · have heq : (fun x => ((l x).eraseIdx (p x)).length)
        = fun x => if p x < (l x).length then (l x).length - 1 else (l x).length := by
      funext x
      by_cases h : p x < (l x).length
      · rw [ite_eq_left h, List.length_eraseIdx_of_lt h]
      · rw [ite_eq_right h, List.eraseIdx_of_length_le (not_lt.mp h)]
    rw [heq]
    exact Measurable.ite (measurableSet_lt hp (measurable_list_length hl))
      ((measurable_list_length hl).sub measurable_const) (measurable_list_length hl)
  · have heq : (fun x => ((l x).eraseIdx (p x))[k]?)
        = fun x => if k < p x then (l x)[k]? else (l x)[k + 1]? := by
      funext x
      by_cases h : k < p x
      · rw [ite_eq_left h, List.getElem?_eraseIdx_of_lt h]
      · rw [ite_eq_right h, List.getElem?_eraseIdx_of_ge (not_lt.mp h)]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const hp)
      (measurable_list_getElem?_const hl k) (measurable_list_getElem?_const hl (k + 1))

/-- Measurable `foldl` by decomposing on the countable list length `n = (l x).length`. -/
theorem measurable_list_foldl {step : β → γ → α → γ} {init : β → γ} {l : β → List α}
    (hstep : Measurable fun p : (β × γ) × α => step p.1.1 p.1.2 p.2)
    (hinit : Measurable init) (hl : Measurable l) :
    Measurable fun x => (l x).foldl (step x) (init x) := by
  -- Define the `n`-step partial fold from index `0` to `n - 1` using `[k]?`.
  let foldN : ℕ → β → γ := fun n =>
    Nat.rec init (fun k prev x =>
      ((l x)[k]?).elim (prev x) (fun a => step x (prev x) a)) n
  have hfoldN_meas : ∀ n, Measurable (foldN n) := fun n => by
    induction n with
    | zero => exact hinit
    | succ k ih =>
      have hsc : Measurable (Function.uncurry fun x a => step x (foldN k x) a) :=
        hstep.comp ((measurable_fst.prodMk (ih.comp measurable_fst)).prodMk measurable_snd)
      exact measurable_option_elim ih hsc (measurable_list_getElem?_const hl k)
  have hfoldN_eq : ∀ (x : β) (m : ℕ) (acc : γ) (xs : List α),
      (∀ (k : ℕ) (hk : k < xs.length), (l x)[m + k]? = some (xs[k]'hk)) →
      xs.foldl (step x) acc =
        (Nat.rec (motive := fun _ => γ) acc
          (fun k prev => ((l x)[m + k]?).elim prev (fun a => step x prev a)) xs.length) := by
    intro x m acc xs
    induction xs generalizing m acc with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hxs
      have h0 : (l x)[m]? = some a := by
        simpa using hxs 0 (Nat.zero_lt_succ _)
      have htail : ∀ (k : ℕ) (hk : k < as.length), (l x)[m + 1 + k]? = some (as[k]'hk) := fun k hk => by
        have := hxs (k + 1) (Nat.succ_lt_succ hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      rw [List.foldl_cons, ih (m + 1) (step x acc a) htail]
      have hshift : ∀ (n : ℕ) (m : ℕ) (c : γ),
          (Nat.rec (motive := fun _ => γ) c
            (fun k prev => ((l x)[m + k]?).elim prev (fun b => step x prev b)) (n + 1))
            = (Nat.rec (motive := fun _ => γ)
                (((l x)[m]?).elim c (fun b => step x c b))
                (fun k prev => ((l x)[m + 1 + k]?).elim prev (fun b => step x prev b)) n) := by
        intro n
        induction n with
        | zero => intro m c; simp
        | succ n ihn =>
          intro m c
          change ((l x)[m + (n + 1)]?).elim
              (Nat.rec (motive := fun _ => γ) c
                (fun k prev => ((l x)[m + k]?).elim prev (fun b => step x prev b)) (n + 1))
              (fun b => step x _ b) = _
          rw [ihn m c, show m + (n + 1) = m + 1 + n by omega]
      rw [List.length_cons, hshift as.length m acc, h0]
      rfl
  have heq : (fun x => (l x).foldl (step x) (init x)) = fun x => foldN (l x).length x := by
    funext x
    have h0 := hfoldN_eq x 0 (init x) (l x) (fun k hk => by simp [List.getElem?_eq_getElem hk])
    have hrec_eq : ∀ n, foldN n x = Nat.rec (motive := fun _ => γ) (init x)
        (fun k prev => ((l x)[0 + k]?).elim prev (fun a => step x prev a)) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        change ((l x)[n]?).elim (foldN n x) (fun a => step x (foldN n x) a)
          = ((l x)[0 + n]?).elim
              (Nat.rec (motive := fun _ => γ) (init x)
                (fun k prev => ((l x)[0 + k]?).elim prev (fun a => step x prev a)) n)
              (fun a => step x _ a)
        rw [ihn, Nat.zero_add]
    rw [h0, ← hrec_eq]
  rw [heq]
  have heval : Measurable fun p : β × ℕ => foldN p.2 p.1 :=
    measurable_from_prod_countable_left fun n => hfoldN_meas n
  exact heval.comp (measurable_id.prodMk (measurable_list_length hl))

theorem measurable_list_filterMap {g : β → α → Option γ} {l : β → List α}
    (hg : Measurable (Function.uncurry g)) (hl : Measurable l) :
    Measurable fun x => (l x).filterMap (g x) := by
  have heq : (fun x => (l x).filterMap (g x))
      = fun x => (l x).foldl (fun acc a => (g x a).elim acc (fun c => acc ++ [c])) [] := by
    funext x
    have haux : ∀ (xs : List α) (acc : List γ),
        xs.foldl (fun acc a => (g x a).elim acc (fun c => acc ++ [c])) acc
          = acc ++ xs.filterMap (g x) := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc
        rw [List.foldl_cons, List.filterMap_cons]
        cases hga : g x a with
        | none => exact ih acc
        | some c =>
          simp only [Option.elim_some, ih (acc ++ [c]), List.append_assoc, List.singleton_append]
    simpa using (haux (l x) []).symm
  rw [heq]
  have hstep : Measurable fun p : (β × List γ) × α =>
      (g p.1.1 p.2).elim p.1.2 (fun c => p.1.2 ++ [c]) :=
    measurable_option_elim (measurable_snd.comp measurable_fst)
      (measurable_list_append (measurable_snd.comp (measurable_fst.comp measurable_fst))
        (measurable_list_cons measurable_snd measurable_const))
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact measurable_list_foldl hstep measurable_const hl

/-- Measurability of `Spec.earliest` on any measurable list and measurable key. -/
theorem measurable_earliest {α : Type} [MeasurableSpace α] {β : Type*} [MeasurableSpace β]
    {key : β → α → Time × ℕ} {l : β → List α}
    (hkey : Measurable (Function.uncurry key)) (hl : Measurable l) :
    Measurable fun x => earliest (key x) (l x) := by
  -- Express `earliest key l` as a right fold, i.e. `foldl` on `l.reverse`!
  -- First show `l.reverse` is measurable via `foldl`.
  have hrev : Measurable fun x => (l x).reverse := by
    have hre : (fun x => (l x).reverse) = fun x => (l x).foldl (fun acc a => a :: acc) [] := by
      funext x
      have haux : ∀ (xs acc : List α), xs.foldl (fun acc a => a :: acc) acc = xs.reverse ++ acc := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons a as ih => intro acc; rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc]; rfl
      rw [← List.append_nil (l x).reverse]
      exact (haux (l x) []).symm
    rw [hre]
    exact measurable_list_foldl (measurable_list_cons measurable_snd (measurable_snd.comp measurable_fst))
      measurable_const hl
  let pick : β → Option α → α → Option α := fun x acc a =>
    acc.elim (some a) fun b =>
      if (key x a).1 < (key x b).1 ∨ ((key x a).1 = (key x b).1 ∧ (key x a).2 ≤ (key x b).2)
      then some a else some b
  have heq : (fun x => earliest (key x) (l x))
      = fun x => (l x).reverse.foldl (pick x) none := by
    funext x
    have haux : ∀ (xs : List α), earliest (key x) xs = xs.reverse.foldl (pick x) none := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih =>
        rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
        dsimp only [pick]
        conv_lhs => unfold earliest
        cases h : earliest (key x) as <;> simp
    exact haux (l x)
  rw [heq]
  have hpick : Measurable fun p : (β × Option α) × α => pick p.1.1 p.1.2 p.2 := by
    unfold pick
    refine measurable_option_elim (measurable_some.comp measurable_snd) ?_ (measurable_snd.comp measurable_fst)
    have hka : Measurable fun q : ((β × Option α) × α) × α => key q.1.1.1 q.1.2 :=
      hkey.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
    have hkb : Measurable fun q : ((β × Option α) × α) × α => key q.1.1.1 q.2 :=
      hkey.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    have hcond : MeasurableSet {q : ((β × Option α) × α) × α |
        (key q.1.1.1 q.1.2).1 < (key q.1.1.1 q.2).1
          ∨ ((key q.1.1.1 q.1.2).1 = (key q.1.1.1 q.2).1
            ∧ (key q.1.1.1 q.1.2).2 ≤ (key q.1.1.1 q.2).2)} :=
      (measurableSet_lt hka.fst hkb.fst).union
        ((measurableSet_eq_fun hka.fst hkb.fst).inter (measurableSet_le hka.snd hkb.snd))
    exact Measurable.ite hcond (measurable_some.comp (measurable_snd.comp measurable_fst))
      (measurable_some.comp measurable_snd)
  exact measurable_list_foldl hpick measurable_const hrev

theorem measurable_playable {β : Type*} [MeasurableSpace β] (lookahead : ℕ+)
    {held : β → Finset ℕ} {o : β → Option ℝ}
    (hheld : Measurable held) (ho : Measurable o) :
    Measurable fun x => playable lookahead (held x) (o x) := by
  classical
  have heq : (fun x => playable lookahead (held x) (o x))
      = fun x => (o x).elim none fun y =>
          if 0 ≤ y ∧ ∀ n : ℕ, |(n : ℝ) - y| < (lookahead : ℕ) → n ∈ held x then some y else none := by
    funext x; cases o x <;> rfl
  rw [heq]
  refine measurable_option_elim measurable_const ?_ ho
  have hcond : MeasurableSet {p : β × ℝ |
      0 ≤ p.2 ∧ ∀ n : ℕ, |(n : ℝ) - p.2| < (lookahead : ℕ) → n ∈ held p.1} := by
    have h1 : MeasurableSet {p : β × ℝ | 0 ≤ p.2} := measurableSet_le measurable_const measurable_snd
    have h2 : MeasurableSet {p : β × ℝ | ∀ n : ℕ, |(n : ℝ) - p.2| < (lookahead : ℕ) → n ∈ held p.1} := by
      have heq2 : {p : β × ℝ | ∀ n : ℕ, |(n : ℝ) - p.2| < (lookahead : ℕ) → n ∈ held p.1}
          = ⋂ n : ℕ, ({p : β × ℝ | |(n : ℝ) - p.2| < (lookahead : ℕ)}ᶜ ∪ {p : β × ℝ | n ∈ held p.1}) := by
        ext p; simp [imp_iff_not_or]
      rw [heq2]
      refine MeasurableSet.iInter fun n => MeasurableSet.union ?_ ?_
      · exact (measurableSet_lt (continuous_abs.measurable.comp (measurable_const.sub measurable_snd))
          measurable_const).compl
      · exact (hheld.comp measurable_fst) (show MeasurableSet ({s : Finset ℕ | n ∈ s}) from trivial)
    exact h1.inter h2
  exact Measurable.ite hcond (measurable_some.comp measurable_snd) measurable_const

theorem measurable_function_update {ι α β : Type*} [DecidableEq ι] [MeasurableSpace α]
    [MeasurableSpace β] {f : β → ι → α} {i : β → ι} {v : β → α}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (hf : Measurable f) (hi : Measurable i) (hv : Measurable v) :
    Measurable fun x => Function.update (f x) (i x) (v x) := by
  refine measurable_pi_iff.mpr fun j => ?_
  have heq : (fun x => Function.update (f x) (i x) (v x) j)
      = fun x => if j = i x then v x else f x j := by
    funext x
    by_cases h : j = i x
    · subst h; simp
    · simp [Function.update, h]
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_const hi) hv
    ((measurable_pi_apply j).comp hf)

end ListComb

end RunMeasurable

open scoped RunMeasurable

/-! ## 2. Measurable world primitives on `Draw H R` -/

section WorldPrimitives

variable {H : Type} {R : ℕ}

/-- Measurable evaluation of host `h`'s clock reading at a random time `t`. -/
def Draw.readingAtM {m : Told H R} (f : Member m) (d : Draw H R) (h : H) (t : Time) : ℝ :=
  d.offset h + limsup (fun n : ℕ => d.clockAdvanceM f h (ratAfter n t : ℝ)) atTop

theorem Draw.readingAtM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (h : H) (t : Time) : d.readingAtM f h t = d.reading f h t := by
  unfold Draw.readingAtM Draw.reading
  congr 1
  have hfun : (fun n : ℕ => d.clockAdvanceM f h (ratAfter n t : ℝ))
      = fun n : ℕ => clockAdvance (d.logRateAt f h) (ratAfter n t : ℝ) :=
    funext fun n => Draw.clockAdvanceM_eq hd h _
  rw [hfun]
  have hcont : Continuous (clockAdvance (d.logRateAt f h)) :=
    intervalIntegral.continuous_primitive
      (fun a b => (Real.continuous_exp.comp (hd.clock_continuous h)).intervalIntegrable a b) 0
  exact ((hcont.continuousWithinAt (s := Set.Ici t)).tendsto.comp (tendsto_ratAfter t)).limsup_eq

theorem measurable_readingAtM_comp {β : Type*} [MeasurableSpace β] {m : Told H R} (f : Member m) (h : H)
    {D : β → Draw H R} {t : β → Time} (hD : Measurable D) (ht : Measurable t) :
    Measurable fun x : β => (D x).readingAtM f h (t x) := by
  refine ((measurable_pi_apply h).comp (measurable_draw_offset.comp hD)).add ?_
  refine Measurable.limsup fun n => ?_
  have heval : Measurable fun p : Draw H R × ℚ => p.1.clockAdvanceM f h (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_clockAdvanceM f h (q : ℝ)
  exact heval.comp (hD.prodMk ((measurable_ratAfter n).comp ht))

theorem measurable_readingAtM {m : Told H R} (f : Member m) (h : H)
    {t : Draw H R → Time} (ht : Measurable t) :
    Measurable fun d : Draw H R => d.readingAtM f h (t d) :=
  measurable_readingAtM_comp f h measurable_id ht

/-- Measurable capture-device block handover time `w.source.handed b`. -/
def Draw.handedAtM {m : Told H R} (f : Member m) (d : Draw H R) (b : ℕ) : Time :=
  let q := fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1) + d.deviceJitter none b') b
  q + backlogM (d.hostPaused m.sender) q

theorem Draw.handedAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (b : ℕ) :
    d.handedAtM f b
      = handledAt (d.hostPaused m.sender)
          (fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
            + d.deviceJitter none b') b) := by
  unfold Draw.handedAtM handledAt
  dsimp only
  have hq : fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1) + d.deviceJitter none b') b
      = fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1) + d.deviceJitter none b') b := by
    congr 1; funext b'; rw [Draw.captureAtM_eq hd]
  rw [hq]
  congr 1
  exact backlogM_eq (hs.hostPaused_monotone m.sender) (hs.hostPaused_right m.sender)
    (isBacklog_backlog (hd.hostPaused_tame m.sender) (hd.hostPaused_monotone m.sender) _)

private theorem measurable_fifoMax {α : Type*} [MeasurableSpace α]
    {g : ℕ → α → ℝ} (hg : ∀ b', Measurable (g b')) (b : ℕ) :
    Measurable fun ω => fifoMax (fun b' => g b' ω) b := by
  unfold fifoMax
  induction b with
  | zero => simpa using hg 0
  | succ b ih =>
    have hsplit : (fun ω => (Finset.range (b + 2)).sup'
          (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (fun b' => g b' ω))
        = fun ω => max (g (b + 1) ω)
            ((Finset.range (b + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
              (fun b' => g b' ω)) := by
      funext ω
      have hne1 : (Finset.range (b + 1)).Nonempty :=
        Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
      have hne2 : (insert (b + 1) (Finset.range (b + 1))).Nonempty :=
        Finset.insert_nonempty _ _
      calc (Finset.range (b + 2)).sup' _ (fun b' => g b' ω)
          = (insert (b + 1) (Finset.range (b + 1))).sup' hne2 (fun b' => g b' ω) := by
              congr 1; exact Finset.range_add_one
        _ = max (g (b + 1) ω) ((Finset.range (b + 1)).sup' hne1 (fun b' => g b' ω)) := by
              rw [Finset.sup'_insert (H := hne1)]
    rw [hsplit]
    exact (hg (b + 1)).max ih

theorem measurable_handedAtM {m : Told H R} (f : Member m) (b : ℕ) :
    Measurable fun d : Draw H R => d.handedAtM f b := by
  have hq : Measurable fun d : Draw H R =>
      fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1) + d.deviceJitter none b') b :=
    measurable_fifoMax (fun b' => (measurable_captureAtM f _).add
      ((measurable_pi_apply b').comp ((measurable_pi_apply none).comp measurable_draw_deviceJitter))) b
  exact hq.add (measurable_backlogM_comp
    ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused) hq)

/-- Measurable version of the frames that the handover of capture block `b` brings, each with
its target latency: the frames of the block when the device still has it, and none when the
device has overwritten it. -/
def Draw.bringsAtM {m : Told H R} (f : Member m) (d : Draw H R) (b : ℕ) : List (ℕ × ℝ) :=
  if d.handedAtM f b < d.captureAtM f ((b + m.captureBuffer) * m.devBlockSize none) then
    (List.range' (b * m.devBlockSize none) (m.devBlockSize none)).map fun n => (n, m.targetLatency)
  else []

theorem Draw.bringsAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (hs : d.Shaped f) (b : ℕ) :
    d.bringsAtM f b
      = ((drawWorld m f hex d hd).source.brings b).map
          fun n => (n, (drawWorld m f hex d hd).target n) := by
  have hblk : (drawWorld m f hex d hd).source.block b
      = List.range' (b * m.devBlockSize none) (m.devBlockSize none) := by
    unfold CaptureDevice.block drawWorld
    simp only [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hhan : d.handedAtM f b = (drawWorld m f hex d hd).source.handed b :=
    Draw.handedAtM_eq hd hs b
  have hcap : d.captureAtM f ((b + m.captureBuffer) * m.devBlockSize none)
      = (drawWorld m f hex d hd).source.capture
          ((drawWorld m f hex d hd).source.first (b + m.captureBuffer)) := by
    rw [Draw.captureAtM_eq hd]
    rfl
  have hk := (drawWorld_builds m f hex d hd).capture_kept b
  unfold Draw.bringsAtM CaptureDevice.brings
  rw [hhan, hcap]
  by_cases hkb : (drawWorld m f hex d hd).source.kept b = true
  · rw [ite_eq_left (hk.1 hkb), ite_eq_left hkb, hblk]
    rfl
  · rw [ite_eq_right (fun h => hkb (hk.2 h)), ite_eq_right hkb]
    rfl

theorem measurable_bringsAtM {m : Told H R} (f : Member m) (b : ℕ) :
    Measurable fun d : Draw H R => d.bringsAtM f b :=
  Measurable.ite (measurableSet_lt (measurable_handedAtM f b) (measurable_captureAtM f _))
    measurable_const measurable_const

/-- Measurable playback-device block request time `(w.speaker r).asked b`. -/
def Draw.askedAtM {m : Told H R} (f : Member m) (d : Draw H R) (r : Fin R) (b : ℕ) : Time :=
  let ρ : ℕ → Time := fun b' =>
    invMonoM (d.deviceReadingM f (some (m.device r)))
      (d.deviceReadingAtM f (some (m.device r))
        (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
        + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
  let q := fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
  q + backlogM (d.hostPaused (m.host r)) q

theorem Draw.askedAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (r : Fin R) (b : ℕ) :
    d.askedAtM f r b
      = handledAt (d.hostPaused (m.host r))
          (fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b) := by
  unfold Draw.askedAtM handledAt Draw.requestAt Draw.deviceTime
  have hρ : ∀ b',
      invMonoM (d.deviceReadingM f (some (m.device r)))
        (d.deviceReadingAtM f (some (m.device r))
          (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
          + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
      = clockAdvanceTime (d.deviceLogRateAt f (some (m.device r)))
          (clockAdvance (d.deviceLogRateAt f (some (m.device r)))
            (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
            + (((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)) := fun b' => by
    have hF : d.deviceReadingM f (some (m.device r))
        = clockAdvance (d.deviceLogRateAt f (some (m.device r))) :=
      funext fun t => Draw.deviceReadingM_eq hd (some (m.device r)) t
    rw [hF, Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd, Draw.deviceReading_eq, add_sub_assoc]
    exact invMonoM_eq (clockAdvance_strictMono (hd.device_continuous _))
      (clockAdvance_clockAdvanceTime
        (clockAdvance_surjective (hd.device_continuous _) (hd.device_top _) (hd.device_bot _)) _)
  have hq : fifoMax (fun b' => invMonoM (d.deviceReadingM f (some (m.device r)))
        (d.deviceReadingAtM f (some (m.device r))
          (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
          + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
        + d.deviceJitter (some (m.device r)) b') b
      = fifoMax (fun b' => clockAdvanceTime (d.deviceLogRateAt f (some (m.device r)))
          (clockAdvance (d.deviceLogRateAt f (some (m.device r)))
            (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
            + (((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r))
        + d.deviceJitter (some (m.device r)) b') b := by
    congr 1; funext b'; rw [hρ b']
  dsimp only
  rw [hq]
  congr 1
  exact backlogM_eq (hs.hostPaused_monotone (m.host r)) (hs.hostPaused_right (m.host r))
    (isBacklog_backlog (hd.hostPaused_tame (m.host r)) (hd.hostPaused_monotone (m.host r)) _)

theorem measurable_askedAtM {m : Told H R} (f : Member m) (r : Fin R) (b : ℕ) :
    Measurable fun d : Draw H R => d.askedAtM f r b := by
  have hρ : ∀ b', Measurable fun d : Draw H R =>
      invMonoM (d.deviceReadingM f (some (m.device r)))
        (d.deviceReadingAtM f (some (m.device r))
          (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
          + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r) := fun b' =>
    measurable_invMonoM (fun q => measurable_deviceReadingM f (some (m.device r)) q)
      (((measurable_deviceReadingAtM f (some (m.device r))
        (measurable_timeOfM f (m.host r) measurable_const)).add measurable_const).sub measurable_const)
  have hq : Measurable fun d : Draw H R =>
      fifoMax (fun b' => invMonoM (d.deviceReadingM f (some (m.device r)))
        (d.deviceReadingAtM f (some (m.device r))
          (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
          + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
        + d.deviceJitter (some (m.device r)) b') b :=
    measurable_fifoMax (fun b' => (hρ b').add
      ((measurable_pi_apply b').comp
        ((measurable_pi_apply (some (m.device r))).comp measurable_draw_deviceJitter))) b
  exact hq.add (measurable_backlogM_comp
    ((measurable_pi_apply (m.host r)).comp measurable_draw_hostPaused) hq)

private theorem backlogM_eq_backlog {X : Time → ℝ} (hX : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t : Time) :
    backlogM X t = backlog X t := by
  by_cases hb : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
  · exact backlogM_eq hX hright (isLUB_csSup ⟨0, t, le_rfl, by ring⟩ hb)
  · have h0 : backlog X t = 0 := Real.sSup_of_not_bddAbove hb
    rw [h0, backlogM_eq_iSup hright]
    refine Real.iSup_of_not_bddAbove fun ⟨B, hB⟩ => hb ⟨B + 1, ?_⟩
    rintro x ⟨s, hs, rfl⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + 1 by linarith)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.2 hs).trans hq1.le
    have hqB : X t - X (t - (q : ℝ)) - (q : ℝ) ≤ B := hB ⟨⟨q, hq0⟩, rfl⟩
    have hmono : X (t - (q : ℝ)) ≤ X s := hX (by linarith)
    linarith

/-- Measurable capture device timestamp report for block `b`. -/
def Draw.captureReportedAtM {m : Told H R} (f : Member m) (d : Draw H R) (b : ℕ) : ℝ :=
  let q := fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1)
    + d.deviceJitter none b') b
  d.readingAtM f m.sender (d.captureAtM f (b * m.devBlockSize none))
    + (valueAfter (d.reportError none) (d.captureAtM f (b * m.devBlockSize none))
        + d.reportQuant none b + d.reportOutlier none b)
    + f.pauseReportBias none * backlogM (d.hostPaused m.sender) q

theorem Draw.captureReportedAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (b : ℕ) :
    d.captureReportedAtM f b
      = let q := fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
          + d.deviceJitter none b') b
        d.reading f m.sender (d.captureAt f (b * m.devBlockSize none))
          + d.totalReportError none b (d.captureAt f (b * m.devBlockSize none))
          + f.pauseReportBias none * backlog (d.hostPaused m.sender) q := by
  unfold Draw.captureReportedAtM Draw.totalReportError
  dsimp only
  have hq : fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1)
        + d.deviceJitter none b') b
      = fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
        + d.deviceJitter none b') b := by
    congr 1; funext b'; rw [Draw.captureAtM_eq hd]
  rw [hq, Draw.captureAtM_eq hd, Draw.readingAtM_eq hd,
    valueAfter_eq (hs.reportError_continuous none).continuousWithinAt,
    backlogM_eq_backlog (hs.hostPaused_monotone m.sender) (hs.hostPaused_right m.sender)]

theorem measurable_captureReportedAtM {m : Told H R} (f : Member m) (b : ℕ) :
    Measurable fun d : Draw H R => d.captureReportedAtM f b := by
  have hq : Measurable fun d : Draw H R =>
      fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1)
        + d.deviceJitter none b') b :=
    measurable_fifoMax (fun b' => (measurable_captureAtM f _).add
      ((measurable_pi_apply b').comp
        ((measurable_pi_apply none).comp measurable_draw_deviceJitter))) b
  have hbase : Measurable fun d : Draw H R =>
      d.readingAtM f m.sender (d.captureAtM f (b * m.devBlockSize none))
        + (valueAfter (d.reportError none) (d.captureAtM f (b * m.devBlockSize none))
            + d.reportQuant none b + d.reportOutlier none b) :=
    (measurable_readingAtM f m.sender (measurable_captureAtM f _)).add
      (((measurable_valueAfter.comp
          (((measurable_pi_apply none).comp measurable_draw_reportError).prodMk
            (measurable_captureAtM f _))).add
        ((measurable_pi_apply b).comp
          ((measurable_pi_apply none).comp measurable_draw_reportQuant))).add
        ((measurable_pi_apply b).comp
          ((measurable_pi_apply none).comp measurable_draw_reportOutlier)))
  have hbias : Measurable fun d : Draw H R =>
      f.pauseReportBias none * backlogM (d.hostPaused m.sender)
        (fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1)
          + d.deviceJitter none b') b) :=
    measurable_const.mul (measurable_backlogM_comp
      ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused) hq)
  exact hbase.add hbias

/-- Measurable playback device timestamp report for speaker `r`, block `b`. -/
def Draw.speakerReportedAtM {m : Told H R} (f : Member m) (d : Draw H R) (r : Fin R) (b : ℕ) :
    ℝ :=
  let ρ : ℕ → Time := fun b' =>
    invMonoM (d.deviceReadingM f (some (m.device r)))
      (d.deviceReadingAtM f (some (m.device r))
        (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
        + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
  let q := fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
  d.readingAtM f (m.host r) (d.outAtM f r (b * m.devBlockSize (some (m.device r))))
    + (valueAfter (d.reportError (some (m.device r)))
          (d.outAtM f r (b * m.devBlockSize (some (m.device r))))
        + d.reportQuant (some (m.device r)) b
        + d.reportOutlier (some (m.device r)) b)
    + f.pauseReportBias (some (m.device r)) * backlogM (d.hostPaused (m.host r)) q

theorem Draw.speakerReportedAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (r : Fin R) (b : ℕ) :
    d.speakerReportedAtM f r b
      = let q := fifoMax (fun b' => d.requestAt f r b'
          + d.deviceJitter (some (m.device r)) b') b
        d.reading f (m.host r) (d.outAt f r (b * m.devBlockSize (some (m.device r))))
          + d.totalReportError (some (m.device r)) b
              (d.outAt f r (b * m.devBlockSize (some (m.device r))))
          + f.pauseReportBias (some (m.device r)) * backlog (d.hostPaused (m.host r)) q := by
  unfold Draw.speakerReportedAtM Draw.totalReportError Draw.requestAt Draw.deviceTime
  have hρ : ∀ b',
      invMonoM (d.deviceReadingM f (some (m.device r)))
        (d.deviceReadingAtM f (some (m.device r))
          (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
          + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
      = clockAdvanceTime (d.deviceLogRateAt f (some (m.device r)))
          (clockAdvance (d.deviceLogRateAt f (some (m.device r)))
            (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
            + (((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate
                - m.speakerLead r)) := fun b' => by
    have hF : d.deviceReadingM f (some (m.device r))
        = clockAdvance (d.deviceLogRateAt f (some (m.device r))) :=
      funext fun t => Draw.deviceReadingM_eq hd (some (m.device r)) t
    rw [hF, Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd, Draw.deviceReading_eq, add_sub_assoc]
    exact invMonoM_eq (clockAdvance_strictMono (hd.device_continuous _))
      (clockAdvance_clockAdvanceTime
        (clockAdvance_surjective (hd.device_continuous _) (hd.device_top _) (hd.device_bot _)) _)
  have hq : fifoMax (fun b' => invMonoM (d.deviceReadingM f (some (m.device r)))
        (d.deviceReadingAtM f (some (m.device r))
          (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
          + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
        + d.deviceJitter (some (m.device r)) b') b
      = fifoMax (fun b' => clockAdvanceTime (d.deviceLogRateAt f (some (m.device r)))
          (clockAdvance (d.deviceLogRateAt f (some (m.device r)))
            (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
            + (((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate
                - m.speakerLead r))
        + d.deviceJitter (some (m.device r)) b') b := by
    congr 1; funext b'; rw [hρ b']
  dsimp only
  rw [hq, Draw.outAtM_eq hd, Draw.readingAtM_eq hd,
    valueAfter_eq (hs.reportError_continuous (some (m.device r))).continuousWithinAt,
    backlogM_eq_backlog (hs.hostPaused_monotone (m.host r)) (hs.hostPaused_right (m.host r))]

theorem measurable_speakerReportedAtM {m : Told H R} (f : Member m) (r : Fin R) (b : ℕ) :
    Measurable fun d : Draw H R => d.speakerReportedAtM f r b := by
  have hρ : ∀ b', Measurable fun d : Draw H R =>
      invMonoM (d.deviceReadingM f (some (m.device r)))
        (d.deviceReadingAtM f (some (m.device r))
          (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
          + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r) :=
    fun b' =>
      measurable_invMonoM (fun q => measurable_deviceReadingM f (some (m.device r)) q)
        (((measurable_deviceReadingAtM f (some (m.device r))
          (measurable_timeOfM f (m.host r) measurable_const)).add measurable_const).sub
          measurable_const)
  have hq : Measurable fun d : Draw H R =>
      fifoMax (fun b' => invMonoM (d.deviceReadingM f (some (m.device r)))
        (d.deviceReadingAtM f (some (m.device r))
          (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
          + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
        + d.deviceJitter (some (m.device r)) b') b :=
    measurable_fifoMax (fun b' => (hρ b').add
      ((measurable_pi_apply b').comp
        ((measurable_pi_apply (some (m.device r))).comp measurable_draw_deviceJitter))) b
  have hbase : Measurable fun d : Draw H R =>
      d.readingAtM f (m.host r) (d.outAtM f r (b * m.devBlockSize (some (m.device r))))
        + (valueAfter (d.reportError (some (m.device r)))
              (d.outAtM f r (b * m.devBlockSize (some (m.device r))))
            + d.reportQuant (some (m.device r)) b
            + d.reportOutlier (some (m.device r)) b) :=
    (measurable_readingAtM f (m.host r) (measurable_outAtM f r _)).add
      (((measurable_valueAfter.comp
          (((measurable_pi_apply (some (m.device r))).comp measurable_draw_reportError).prodMk
            (measurable_outAtM f r _))).add
        ((measurable_pi_apply b).comp
          ((measurable_pi_apply (some (m.device r))).comp measurable_draw_reportQuant))).add
        ((measurable_pi_apply b).comp
          ((measurable_pi_apply (some (m.device r))).comp measurable_draw_reportOutlier)))
  have hbias : Measurable fun d : Draw H R =>
      f.pauseReportBias (some (m.device r)) * backlogM (d.hostPaused (m.host r))
        (fifoMax (fun b' => invMonoM (d.deviceReadingM f (some (m.device r)))
          (d.deviceReadingAtM f (some (m.device r))
            (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
            + ((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
          + d.deviceJitter (some (m.device r)) b') b) :=
    measurable_const.mul (measurable_backlogM_comp
      ((measurable_pi_apply (m.host r)).comp measurable_draw_hostPaused) hq)
  exact hbase.add hbias

/-- Measurable network timing primitives on `Draw H R`. -/
def Draw.leavesAtM (d : Draw H R) (i : H) (s : Time) : Time :=
  s + backlogM (d.hostPaused i) s

def Draw.releasedAtM (d : Draw H R) (i j : H) (s : Time) : Time :=
  d.leavesAtM i s + backlogM (d.linkPaused i j) (d.leavesAtM i s)

def Draw.channelTimeAtM {m : Told H R} (f : Member m) (d : Draw H R) (i : H) (s : Time) : Time :=
  d.leavesAtM i s + d.split i m.sender * f.roundTrip i m.sender

def Draw.arrivesAtRxAtM {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time)
    (q : ℕ) : Time :=
  let lv := d.leavesAtM i s
  let rel := d.releasedAtM i j s
  let sb := backlogM (d.mediumStorm i) lv
  let chb := backlogM d.channelStorm (d.channelTimeAtM f i s)
  let jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
    + (if 0 < chb then f.channelJitterFactor i j else 0)
  rel + f.stormCoupling i j * sb + f.channelCoupling i j * chb
    + d.txJitterLevel i ⌊valueAfter (d.txJitterCount i) lv⌋
    + d.split i j * f.roundTrip i j
    + jScale * d.jitterLevel i j ⌊valueAfter (d.jitterCount i j) rel⌋
    + d.pktJitter i j q

def Draw.reachesAtM {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time)
    (q : ℕ) : Time :=
  let arr := d.arrivesAtRxAtM f i j s q
  arr + d.rxJitterLevel j ⌊valueAfter (d.rxJitterCount j) arr⌋

def Draw.observedAtM {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time)
    (q : ℕ) : Time :=
  let rch := d.reachesAtM f i j s q
  rch + backlogM (d.hostPaused j) rch

def Draw.deliveryAtM {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time) (q : ℕ) :
    Option Time :=
  if 0 < backlogM (d.outage i j) (d.releasedAtM i j s)
      ∨ (d.dropped i j q = true
        ∨ ((0 < backlogM (d.mediumStorm i) (d.leavesAtM i s)
            ∨ 0 < backlogM d.channelStorm (d.channelTimeAtM f i s))
          ∧ 0 < backlogM (d.stormLoss i j) (d.leavesAtM i s))) then none
  else some (d.observedAtM f i j s q)

theorem Draw.leavesAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (i : H) (s : Time) :
    d.leavesAtM i s = d.leaves i s := by
  unfold Draw.leavesAtM Draw.leaves
  congr 1
  exact backlogM_eq (hs.hostPaused_monotone i) (hs.hostPaused_right i)
    (isBacklog_backlog (hd.hostPaused_tame i) (hd.hostPaused_monotone i) s)

theorem Draw.releasedAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (i j : H) (s : Time) :
    d.releasedAtM i j s = d.released i j s := by
  unfold Draw.releasedAtM Draw.released
  rw [Draw.leavesAtM_eq hd hs]
  congr 1
  exact backlogM_eq (hs.linkPaused_monotone i j) (hs.linkPaused_right i j)
    (isBacklog_backlog (hd.linkPaused_tame i j) (hd.linkPaused_monotone i j) _)

theorem Draw.channelTimeAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (i : H) (s : Time) :
    d.channelTimeAtM f i s = d.channelTime f i s := by
  unfold Draw.channelTimeAtM Draw.channelTime
  rw [Draw.leavesAtM_eq hd hs]

theorem Draw.arrivesAtRxAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (i j : H) (s : Time) (q : ℕ) :
    d.arrivesAtRxAtM f i j s q = d.arrivesAtRx f i j s q := by
  unfold Draw.arrivesAtRxAtM Draw.arrivesAtRx Draw.txJitter Draw.jitter redrawn
  dsimp only
  rw [Draw.leavesAtM_eq hd hs, Draw.releasedAtM_eq hd hs, Draw.channelTimeAtM_eq hd hs,
    backlogM_eq_backlog (hs.mediumStorm_monotone i) (hs.mediumStorm_right i),
    backlogM_eq_backlog hs.channelStorm_monotone hs.channelStorm_right,
    valueAfter_eq (hs.txJitterCount_right i _), valueAfter_eq (hs.jitterCount_right i j _)]

theorem Draw.reachesAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (i j : H) (s : Time) (q : ℕ) :
    d.reachesAtM f i j s q = d.reaches f i j s q := by
  unfold Draw.reachesAtM Draw.reaches Draw.rxJitter redrawn
  dsimp only
  rw [Draw.arrivesAtRxAtM_eq hd hs, valueAfter_eq (hs.rxJitterCount_right j _)]

theorem Draw.observedAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (i j : H) (s : Time) (q : ℕ) :
    d.observedAtM f i j s q = d.observed f i j s q := by
  unfold Draw.observedAtM Draw.observed
  dsimp only
  rw [Draw.reachesAtM_eq hd hs]
  congr 1
  exact backlogM_eq (hs.hostPaused_monotone j) (hs.hostPaused_right j)
    (isBacklog_backlog (hd.hostPaused_tame j) (hd.hostPaused_monotone j) _)

theorem Draw.deliveryAtM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (i j : H) (_ho : Tame (d.outage i j)) (s : Time)
    (q : ℕ) :
    d.deliveryAtM f i j s q = d.delivery f i j s q := by
  classical
  unfold Draw.deliveryAtM Draw.delivery Draw.lost
  rw [Draw.leavesAtM_eq hd hs, Draw.releasedAtM_eq hd hs, Draw.channelTimeAtM_eq hd hs,
    Draw.observedAtM_eq hd hs,
    backlogM_eq_backlog (hs.outage_monotone i j) (hs.outage_right i j),
    backlogM_eq_backlog (hs.mediumStorm_monotone i) (hs.mediumStorm_right i),
    backlogM_eq_backlog hs.channelStorm_monotone hs.channelStorm_right,
    backlogM_eq_backlog (hs.stormLoss_monotone i j) (hs.stormLoss_right i j)]
  convert rfl

theorem measurable_leavesAtM_comp {β : Type*} [MeasurableSpace β] (i : H)
    {D : β → Draw H R} {s : β → Time} (hD : Measurable D) (hs : Measurable s) :
    Measurable fun x : β => (D x).leavesAtM i (s x) :=
  hs.add (measurable_backlogM_comp ((measurable_pi_apply i).comp (measurable_draw_hostPaused.comp hD)) hs)

theorem measurable_releasedAtM_comp {β : Type*} [MeasurableSpace β] (i j : H)
    {D : β → Draw H R} {s : β → Time} (hD : Measurable D) (hs : Measurable s) :
    Measurable fun x : β => (D x).releasedAtM i j (s x) :=
  (measurable_leavesAtM_comp i hD hs).add
    (measurable_backlogM_comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_draw_linkPaused.comp hD)))
      (measurable_leavesAtM_comp i hD hs))

theorem measurable_channelTimeAtM_comp {β : Type*} [MeasurableSpace β] {m : Told H R}
    (f : Member m) (i : H) {D : β → Draw H R} {s : β → Time}
    (hD : Measurable D) (hs : Measurable s) :
    Measurable fun x : β => (D x).channelTimeAtM f i (s x) :=
  (measurable_leavesAtM_comp i hD hs).add
    (((measurable_pi_apply m.sender).comp
      ((measurable_pi_apply i).comp (measurable_draw_split.comp hD))).mul_const _)

private theorem measurable_eval_int : Measurable fun p : (ℤ → ℝ) × ℤ => p.1 p.2 :=
  measurable_from_prod_countable_left fun k => measurable_pi_apply k

private theorem measurable_eval_nat : Measurable fun p : (ℕ → ℝ) × ℕ => p.1 p.2 :=
  measurable_from_prod_countable_left fun k => measurable_pi_apply k

private theorem measurable_txJitterAtM_comp {β : Type*} [MeasurableSpace β] (i : H)
    {D : β → Draw H R} {t : β → Time} (hD : Measurable D) (ht : Measurable t) :
    Measurable fun x : β => (D x).txJitterLevel i ⌊valueAfter ((D x).txJitterCount i) (t x)⌋ := by
  have hcnt : Measurable fun x : β => (D x).txJitterCount i :=
    (measurable_pi_apply i).comp (measurable_draw_txJitterCount.comp hD)
  have hidx : Measurable fun x : β => ⌊valueAfter ((D x).txJitterCount i) (t x)⌋ :=
    Int.measurable_floor.comp (measurable_valueAfter.comp (hcnt.prodMk ht))
  have hlvl : Measurable fun x : β => (D x).txJitterLevel i :=
    (measurable_pi_apply i).comp (measurable_draw_txJitterLevel.comp hD)
  exact measurable_eval_int.comp (hlvl.prodMk hidx)

private theorem measurable_jitterAtM_comp {β : Type*} [MeasurableSpace β] (i j : H)
    {D : β → Draw H R} {t : β → Time} (hD : Measurable D) (ht : Measurable t) :
    Measurable fun x : β => (D x).jitterLevel i j ⌊valueAfter ((D x).jitterCount i j) (t x)⌋ := by
  have hcnt : Measurable fun x : β => (D x).jitterCount i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_draw_jitterCount.comp hD))
  have hidx : Measurable fun x : β => ⌊valueAfter ((D x).jitterCount i j) (t x)⌋ :=
    Int.measurable_floor.comp (measurable_valueAfter.comp (hcnt.prodMk ht))
  have hlvl : Measurable fun x : β => (D x).jitterLevel i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_draw_jitterLevel.comp hD))
  exact measurable_eval_int.comp (hlvl.prodMk hidx)

private theorem measurable_rxJitterAtM_comp {β : Type*} [MeasurableSpace β] (j : H)
    {D : β → Draw H R} {t : β → Time} (hD : Measurable D) (ht : Measurable t) :
    Measurable fun x : β => (D x).rxJitterLevel j ⌊valueAfter ((D x).rxJitterCount j) (t x)⌋ := by
  have hcnt : Measurable fun x : β => (D x).rxJitterCount j :=
    (measurable_pi_apply j).comp (measurable_draw_rxJitterCount.comp hD)
  have hidx : Measurable fun x : β => ⌊valueAfter ((D x).rxJitterCount j) (t x)⌋ :=
    Int.measurable_floor.comp (measurable_valueAfter.comp (hcnt.prodMk ht))
  have hlvl : Measurable fun x : β => (D x).rxJitterLevel j :=
    (measurable_pi_apply j).comp (measurable_draw_rxJitterLevel.comp hD)
  exact measurable_eval_int.comp (hlvl.prodMk hidx)

theorem measurable_arrivesAtRxAtM_comp {β : Type*} [MeasurableSpace β] {m : Told H R}
    (f : Member m) (i j : H)
    {D : β → Draw H R} {s : β → Time} {q : β → ℕ}
    (hD : Measurable D) (hs : Measurable s) (hq : Measurable q) :
    Measurable fun x : β => (D x).arrivesAtRxAtM f i j (s x) (q x) := by
  unfold Draw.arrivesAtRxAtM
  dsimp only
  have hlv := measurable_leavesAtM_comp i hD hs
  have hrel := measurable_releasedAtM_comp i j hD hs
  have hct := measurable_channelTimeAtM_comp f i hD hs
  have hsb : Measurable fun x : β =>
      backlogM ((D x).mediumStorm i) ((D x).leavesAtM i (s x)) :=
    measurable_backlogM_comp
      ((measurable_pi_apply i).comp (measurable_draw_mediumStorm.comp hD)) hlv
  have hchb : Measurable fun x : β =>
      backlogM (D x).channelStorm ((D x).channelTimeAtM f i (s x)) :=
    measurable_backlogM_comp (measurable_draw_channelStorm.comp hD) hct
  have hsc : Measurable fun x : β =>
      f.stormCoupling i j * backlogM ((D x).mediumStorm i) ((D x).leavesAtM i (s x)) :=
    measurable_const.mul hsb
  have hchc : Measurable fun x : β =>
      f.channelCoupling i j * backlogM (D x).channelStorm ((D x).channelTimeAtM f i (s x)) :=
    measurable_const.mul hchb
  have hsf : Measurable fun x : β =>
      if 0 < backlogM ((D x).mediumStorm i) ((D x).leavesAtM i (s x))
      then f.stormJitterFactor i j else 0 :=
    Measurable.ite (measurableSet_lt measurable_const hsb) measurable_const measurable_const
  have hcf : Measurable fun x : β =>
      if 0 < backlogM (D x).channelStorm ((D x).channelTimeAtM f i (s x))
      then f.channelJitterFactor i j else 0 :=
    Measurable.ite (measurableSet_lt measurable_const hchb) measurable_const measurable_const
  have hjs : Measurable fun x : β =>
      1 + (if 0 < backlogM ((D x).mediumStorm i) ((D x).leavesAtM i (s x))
          then f.stormJitterFactor i j else 0)
        + (if 0 < backlogM (D x).channelStorm ((D x).channelTimeAtM f i (s x))
          then f.channelJitterFactor i j else 0) :=
    (measurable_const.add hsf).add hcf
  have htx := measurable_txJitterAtM_comp i hD hlv
  have hsp : Measurable fun x : β => (D x).split i j * f.roundTrip i j :=
    ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (measurable_draw_split.comp hD))).mul_const _
  have hjit := hjs.mul (measurable_jitterAtM_comp i j hD hrel)
  have hpkt : Measurable fun x : β => (D x).pktJitter i j (q x) :=
    measurable_eval_nat.comp
      (((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (measurable_draw_pktJitter.comp hD))).prodMk hq)
  refine Measurable.add ?_ hpkt
  refine Measurable.add ?_ hjit
  refine Measurable.add ?_ hsp
  refine Measurable.add ?_ htx
  exact (hrel.add hsc).add hchc

theorem measurable_reachesAtM_comp {β : Type*} [MeasurableSpace β] {m : Told H R}
    (f : Member m) (i j : H)
    {D : β → Draw H R} {s : β → Time} {q : β → ℕ}
    (hD : Measurable D) (hs : Measurable s) (hq : Measurable q) :
    Measurable fun x : β => (D x).reachesAtM f i j (s x) (q x) := by
  unfold Draw.reachesAtM
  dsimp only
  have harr := measurable_arrivesAtRxAtM_comp f i j hD hs hq
  exact harr.add (measurable_rxJitterAtM_comp j hD harr)

theorem measurable_observedAtM_comp {β : Type*} [MeasurableSpace β] {m : Told H R}
    (f : Member m) (i j : H)
    {D : β → Draw H R} {s : β → Time} {q : β → ℕ}
    (hD : Measurable D) (hs : Measurable s) (hq : Measurable q) :
    Measurable fun x : β => (D x).observedAtM f i j (s x) (q x) :=
  (measurable_reachesAtM_comp f i j hD hs hq).add
    (measurable_backlogM_comp ((measurable_pi_apply j).comp (measurable_draw_hostPaused.comp hD))
      (measurable_reachesAtM_comp f i j hD hs hq))

theorem measurable_deliveryAtM_comp {β : Type*} [MeasurableSpace β] {m : Told H R}
    (f : Member m) (i j : H)
    {D : β → Draw H R} {s : β → Time} {q : β → ℕ}
    (hD : Measurable D) (hs : Measurable s) (hq : Measurable q) :
    Measurable fun x : β => (D x).deliveryAtM f i j (s x) (q x) := by
  have hlv := measurable_leavesAtM_comp i hD hs
  have hrel := measurable_releasedAtM_comp i j hD hs
  have hct := measurable_channelTimeAtM_comp f i hD hs
  have hout : Measurable fun x : β =>
      backlogM ((D x).outage i j) ((D x).releasedAtM i j (s x)) :=
    measurable_backlogM_comp
      ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (measurable_draw_outage.comp hD))) hrel
  have hsb : Measurable fun x : β =>
      backlogM ((D x).mediumStorm i) ((D x).leavesAtM i (s x)) :=
    measurable_backlogM_comp
      ((measurable_pi_apply i).comp (measurable_draw_mediumStorm.comp hD)) hlv
  have hchb : Measurable fun x : β =>
      backlogM (D x).channelStorm ((D x).channelTimeAtM f i (s x)) :=
    measurable_backlogM_comp (measurable_draw_channelStorm.comp hD) hct
  have hsl : Measurable fun x : β =>
      backlogM ((D x).stormLoss i j) ((D x).leavesAtM i (s x)) :=
    measurable_backlogM_comp
      ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (measurable_draw_stormLoss.comp hD))) hlv
  have hdrop_eval : Measurable fun p : Draw H R × ℕ => p.1.dropped i j p.2 :=
    measurable_from_prod_countable_left fun k =>
      (measurable_pi_apply k).comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_dropped))
  have hdrop : Measurable fun x : β => (D x).dropped i j (q x) :=
    hdrop_eval.comp (hD.prodMk hq)
  have hcond : MeasurableSet {x : β |
      0 < backlogM ((D x).outage i j) ((D x).releasedAtM i j (s x))
        ∨ ((D x).dropped i j (q x) = true
          ∨ ((0 < backlogM ((D x).mediumStorm i) ((D x).leavesAtM i (s x))
              ∨ 0 < backlogM (D x).channelStorm ((D x).channelTimeAtM f i (s x)))
            ∧ 0 < backlogM ((D x).stormLoss i j) ((D x).leavesAtM i (s x))))} :=
    (measurableSet_lt measurable_const hout).union
      (((measurableSet_singleton true).preimage hdrop).union
        (((measurableSet_lt measurable_const hsb).union
            (measurableSet_lt measurable_const hchb)).inter
          (measurableSet_lt measurable_const hsl)))
  exact Measurable.ite hcond measurable_const
    (RunMeasurable.measurable_some.comp (measurable_observedAtM_comp f i j hD hs hq))

end WorldPrimitives

/-! ## 3. Measurable solutions, step, and states in `StreamingWorld` -/

section MeasurableRun

variable {H : Type} {R : ℕ} {Msg : Type}

/-- Host index computed purely from `m : Told H R` (matches `World.hostIndex`). -/
def hostIndexM [DecidableEq H] (m : Told H R) (h : H) : ℕ :=
  if h = m.sender then 0
  else ((List.finRange R).find? fun r => decide (m.host r = h)).elim (R + 1) fun r => 1 + r

theorem hostIndexM_eq [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (h : H) :
    hostIndexM m h = (drawWorld m f hex d hd).hostIndex h := rfl

/-- **A measurable solution:** with discrete measurable space on `H` (`⊤`) and
a measurable space on `Msg`, each host's action map `σ h` is measurable from
its view `List (Event H R Msg)` to `Action H Msg`. -/
def MeasurableSolution [MeasurableSpace H] [MeasurableSpace Msg]
    (σ : Solution H R Msg) : Prop :=
  ∀ h : H, Measurable (σ h)

/-- Measurable version of `State.key` on `Draw H R`. -/
def keyM [DecidableEq H] (m : Told H R) (f : Member m) (d : Draw H R)
    (st : State H R Msg) : Due R → Time × ℕ
  | .handed b => (d.handedAtM f b, 0)
  | .asked r b => (d.askedAtM f r b, 1 + r)
  | .arrival p => ((st.inFlight[p]?.map InFlight.arrival).getD 0,
      1 + R + (st.inFlight[p]?.map fun msg => hostIndexM m msg.origin).getD 0)
  | .timer p => ((st.timers[p]?.map Timer.time).getD 0, 1 + R + (R + 2) + p)

theorem keyM_eq [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (hs : d.Shaped f)
    (st : State H R Msg) (e : Due R) :
    keyM m f d st e = st.key (drawWorld m f hex d hd) e := by
  cases e with
  | handed b =>
    unfold keyM State.key drawWorld
    dsimp only
    rw [Draw.handedAtM_eq hd hs]
  | asked r b =>
    unfold keyM State.key drawWorld
    dsimp only
    rw [Draw.askedAtM_eq hd hs]
  | arrival p =>
    simp only [keyM, State.key, hostIndexM_eq hex hd]
  | timer p => rfl

/-- Measurable version of `State.send` on `Draw H R`. -/
def sendM [DecidableEq H] (m : Told H R) (f : Member m) (d : Draw H R)
    (st : State H R Msg) (h : H) (t : Time) (j : H) (contents : Msg) (frames : Finset ℕ) :
    State H R Msg :=
  { st with
    sentCount := Function.update st.sentCount h
      (Function.update (st.sentCount h) j (st.sentCount h j + 1))
    inFlight := match d.deliveryAtM f h j t (st.sentCount h j) with
      | some a => st.inFlight ++ [⟨a, d.reachesAtM f h j t (st.sentCount h j), h, j, contents, frames⟩]
      | none => st.inFlight
    sent := st.sent ++ [⟨t, h, j, frames.card⟩] }

theorem sendM_eq [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (hs : d.Shaped f)
    (ho : ∀ i j, Tame (d.outage i j))
    (st : State H R Msg) (h : H) (t : Time) (j : H) (contents : Msg) (frames : Finset ℕ) :
    sendM m f d st h t j contents frames
      = st.send (drawWorld m f hex d hd) h t j contents frames := by
  unfold sendM State.send
  have hdel : d.deliveryAtM f h j t (st.sentCount h j)
      = (drawWorld m f hex d hd).network.deliver h j t (st.sentCount h j) :=
    Draw.deliveryAtM_eq hd hs h j (ho h j) t _
  have hrch : d.reachesAtM f h j t (st.sentCount h j)
      = (drawWorld m f hex d hd).network.reach h j t (st.sentCount h j) :=
    Draw.reachesAtM_eq hd hs h j t _
  rw [hdel, hrch]
  cases (drawWorld m f hex d hd).network.deliver h j t (st.sentCount h j) <;> rfl

/-- Measurable version of `State.sendAll` on `Draw H R`. -/
def sendAllM [DecidableEq H] (m : Told H R) (f : Member m) (d : Draw H R)
    (st : State H R Msg) (h : H) (t : Time) (held : Finset ℕ)
    (sends : List (H × Msg × Finset ℕ)) : State H R Msg :=
  sends.foldl (fun s msg => sendM m f d s h t msg.1 msg.2.1 (msg.2.2.filter (· ∈ held))) st

theorem sendAllM_eq [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (hs : d.Shaped f)
    (ho : ∀ i j, Tame (d.outage i j))
    (st : State H R Msg) (h : H) (t : Time) (held : Finset ℕ)
    (sends : List (H × Msg × Finset ℕ)) :
    sendAllM m f d st h t held sends
      = st.sendAll (drawWorld m f hex d hd) h t held sends := by
  unfold sendAllM State.sendAll
  induction sends generalizing st with
  | nil => rfl
  | cons msg l ih =>
    simp only [List.foldl_cons]
    rw [sendM_eq hex hd hs ho, ih]

/-- Measurable version of `State.handle` on `Draw H R`. -/
def handleM [DecidableEq H] (σ : Solution H R Msg) (m : Told H R) (f : Member m)
    (lookahead : ℕ+) (d : Draw H R) (st : State H R Msg) (h : H) (t : Time)
    (obs : Observation H R Msg) : State H R Msg :=
  let view := st.views h ++ [⟨d.readingAtM f h t, obs⟩]
  let act := σ h view
  let held := st.held h ∪ obs.frames
  let afterSends := sendAllM m f d ({ st with
    views := Function.update st.views h view
    held := Function.update st.held h held } : State H R Msg) h t held act.sends
  { afterSends with
    timers := afterSends.timers ++ act.timers.filterMap fun c =>
      if d.readingAtM f h t < c then some ⟨d.timeOfM f h c, h⟩ else none
    plays := match obs with
      | .asked r outputs _ => fun r' k =>
          if r' = r ∧ k ∈ outputs then
            if t < d.outAtM f r k then playable lookahead held (act.plays k) else none
          else afterSends.plays r' k
      | _ => afterSends.plays }

theorem handleM_eq [DecidableEq H] {σ : Solution H R Msg} {m : Told H R} {f : Member m}
    {lookahead : ℕ+} {d : Draw H R} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hd : d.Regular f) (hs : d.Shaped f) (ho : ∀ i j, Tame (d.outage i j))
    (st : State H R Msg) (h : H) (t : Time) (obs : Observation H R Msg) :
    handleM σ m f lookahead d st h t obs
      = st.handle σ (drawWorld m f hex d hd) lookahead h t obs := by
  unfold handleM State.handle
  have hread : d.readingAtM f h t = ((drawWorld m f hex d hd).clock h).read t :=
    Draw.readingAtM_eq hd h t
  have htimeAt : ∀ c : ℝ, ((drawWorld m f hex d hd).clock h).timeAt c = some (d.timeOfM f h c) := by
    intro c
    unfold Clock.timeAt
    have hex_t : ∃ u, ((drawWorld m f hex d hd).clock h).read u = c := by
      refine ⟨d.timeOf f h c, ?_⟩
      change d.reading f h (d.timeOf f h c) = c
      exact hd.reading_timeOf h c
    rw [dite_eq_left hex_t, Option.some.injEq]
    have huniq : ((drawWorld m f hex d hd).clock h).read (Classical.choose hex_t)
        = ((drawWorld m f hex d hd).clock h).read (d.timeOf f h c) := by
      rw [Classical.choose_spec hex_t]
      exact (hd.reading_timeOf h c).symm
    exact (((drawWorld m f hex d hd).clock h).strictMono.injective huniq).trans
      (Draw.timeOfM_eq hd h c).symm
  dsimp only
  rw [hread, sendAllM_eq hex hd hs ho]
  congr 1
  · congr 1
    congr 1
    funext c
    split_ifs <;> simp [htimeAt]
  · cases obs with
    | handed _ _ => rfl
    | asked r outputs rep =>
      funext r' k
      have hout : d.outAtM f r k = ((drawWorld m f hex d hd).speaker r).out k :=
        Draw.outAtM_eq hd r k
      simp only [hout]
    | received _ _ _ _ => rfl
    | timer => rfl

/-- Dispatching one decoded `Option (Due R)` event for `stepM`. -/
def stepDispatch [DecidableEq H] (σ : Solution H R Msg) (m : Told H R) (f : Member m)
    (lookahead : ℕ+) (d : Draw H R) (st : State H R Msg) : Option (Due R) → State H R Msg
  | some (.handed b) =>
      { handleM σ m f lookahead d st m.sender (d.handedAtM f b)
          (.handed (d.bringsAtM f b) (d.captureReportedAtM f b)) with
        handedNext := b + 1 }
  | some (.asked r b) =>
      { handleM σ m f lookahead d st (m.host r) (d.askedAtM f r b)
          (.asked r (List.range' (b * m.devBlockSize (some (m.device r)))
              (m.devBlockSize (some (m.device r))))
            (d.speakerReportedAtM f r b)) with
        askedNext := Function.update st.askedNext r (b + 1) }
  | some (.arrival p) =>
      match st.inFlight[p]? with
      | some msg =>
          handleM σ m f lookahead d ({ st with inFlight := st.inFlight.eraseIdx p })
            msg.destination msg.arrival
            (.received msg.origin msg.contents msg.frames (d.readingAtM f msg.destination msg.reached))
      | none => st
  | some (.timer p) =>
      match st.timers[p]? with
      | some u =>
          handleM σ m f lookahead d ({ st with timers := st.timers.eraseIdx p }) u.host u.time .timer
      | none => st
  | none => st

/-- Measurable version of `State.step` on `Draw H R`. -/
def stepM [DecidableEq H] (σ : Solution H R Msg) (m : Told H R) (f : Member m)
    (lookahead : ℕ+) (d : Draw H R) (st : State H R Msg) : State H R Msg :=
  stepDispatch σ m f lookahead d st (earliest (keyM m f d st) st.due)

theorem stepM_eq [DecidableEq H] {σ : Solution H R Msg} {m : Told H R} {f : Member m}
    {lookahead : ℕ+} {d : Draw H R} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hd : d.Regular f) (hs : d.Shaped f) (ho : ∀ i j, Tame (d.outage i j)) (st : State H R Msg) :
    stepM σ m f lookahead d st = st.step σ (drawWorld m f hex d hd) lookahead := by
  unfold stepM stepDispatch State.step
  have hkey : keyM m f d st = st.key (drawWorld m f hex d hd) :=
    funext fun e => keyM_eq hex hd hs st e
  rw [hkey]
  cases earliest (st.key (drawWorld m f hex d hd)) st.due with
  | none => rfl
  | some e =>
    cases e with
    | handed b =>
      dsimp only
      have hrep : d.captureReportedAtM f b = (drawWorld m f hex d hd).source.reported b :=
        Draw.captureReportedAtM_eq hd hs b
      have hhan : d.handedAtM f b = (drawWorld m f hex d hd).source.handed b :=
        Draw.handedAtM_eq hd hs b
      have htar : d.bringsAtM f b
          = ((drawWorld m f hex d hd).source.brings b).map
              (fun n => (n, (drawWorld m f hex d hd).target n)) :=
        Draw.bringsAtM_eq hex hd hs b
      have hsnd : m.sender = (drawWorld m f hex d hd).sender := rfl
      have hhe := handleM_eq (σ := σ) (lookahead := lookahead) hex hd hs ho st (drawWorld m f hex d hd).sender
        ((drawWorld m f hex d hd).source.handed b)
        (.handed (((drawWorld m f hex d hd).source.brings b).map fun n => (n, (drawWorld m f hex d hd).target n))
          ((drawWorld m f hex d hd).source.reported b))
      rw [hhan, hrep, htar, hsnd, hhe]
    | asked r b =>
      dsimp only
      have hblk : ((drawWorld m f hex d hd).speaker r).block b
          = List.range' (b * m.devBlockSize (some (m.device r))) (m.devBlockSize (some (m.device r))) := by
        unfold PlaybackDevice.block drawWorld
        simp only [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      have hrep : d.speakerReportedAtM f r b = ((drawWorld m f hex d hd).speaker r).reported b :=
        Draw.speakerReportedAtM_eq hd hs r b
      have hask : d.askedAtM f r b = ((drawWorld m f hex d hd).speaker r).asked b :=
        Draw.askedAtM_eq hd hs r b
      have hhost : m.host r = (drawWorld m f hex d hd).host r := rfl
      have hhe := handleM_eq (σ := σ) (lookahead := lookahead) hex hd hs ho st ((drawWorld m f hex d hd).host r)
        (((drawWorld m f hex d hd).speaker r).asked b)
        (.asked r (((drawWorld m f hex d hd).speaker r).block b) (((drawWorld m f hex d hd).speaker r).reported b))
      rw [hask, hrep, ← hblk, hhost, hhe]
    | arrival p =>
      dsimp only
      cases st.inFlight[p]? with
      | none => rfl
      | some msg =>
        dsimp only
        have hst : d.readingAtM f msg.destination msg.reached
            = ((drawWorld m f hex d hd).clock msg.destination).read msg.reached :=
          Draw.readingAtM_eq hd msg.destination msg.reached
        rw [hst, handleM_eq hex hd hs ho]
    | timer p =>
      dsimp only
      cases st.timers[p]? with
      | none => rfl
      | some u =>
        dsimp only
        rw [handleM_eq hex hd hs ho]

/-- Measurable `n`-th state of the run on `Draw H R`. -/
def statesM [DecidableEq H] (σ : Solution H R Msg) (m : Told H R) (f : Member m)
    (lookahead : ℕ+) : ℕ → Draw H R → State H R Msg
  | 0, _ => State.start
  | n + 1, d => stepM σ m f lookahead d (statesM σ m f lookahead n d)

theorem statesM_eq_states [DecidableEq H] {σ : Solution H R Msg} {m : Told H R} {f : Member m}
    {lookahead : ℕ+} {d : Draw H R} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hd : d.Regular f) (hs : d.Shaped f) (ho : ∀ i j, Tame (d.outage i j)) (n : ℕ) :
    statesM σ m f lookahead n d = σ.states (drawWorld m f hex d hd) lookahead n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [statesM, Solution.states, ih]
    exact stepM_eq hex hd hs ho _

/-! ### Measurability of `stepM` and `statesM` -/

section StructAccessors

variable [MeasurableSpace H] [MeasurableSpace Msg]

private theorem measurable_state_mk {β : Type*} [MeasurableSpace β]
    {views : β → H → List (Event H R Msg)} {handedNext : β → ℕ}
    {askedNext : β → Fin R → ℕ} {inFlight : β → List (InFlight H Msg)}
    {timers : β → List (Timer H)} {sentCount : β → H → H → ℕ}
    {held : β → H → Finset ℕ} {plays : β → Fin R → ℕ → Option ℝ}
    {sent : β → List (Sent H)}
    (h1 : Measurable views) (h2 : Measurable handedNext) (h3 : Measurable askedNext)
    (h4 : Measurable inFlight) (h5 : Measurable timers) (h6 : Measurable sentCount)
    (h7 : Measurable held) (h8 : Measurable plays) (h9 : Measurable sent) :
    Measurable fun x => State.mk (views x) (handedNext x) (askedNext x) (inFlight x)
      (timers x) (sentCount x) (held x) (plays x) (sent x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceState, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk (h6.prodMk (h7.prodMk (h8.prodMk h9))))))))

private theorem measurable_state_views : Measurable (State.views (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).fst
private theorem measurable_state_handedNext : Measurable (State.handedNext (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd.fst
private theorem measurable_state_askedNext : Measurable (State.askedNext (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.fst
private theorem measurable_state_inFlight : Measurable (State.inFlight (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.snd.fst
private theorem measurable_state_timers : Measurable (State.timers (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.snd.snd.fst
private theorem measurable_state_sentCount : Measurable (State.sentCount (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.snd.snd.snd.fst
private theorem measurable_state_held : Measurable (State.held (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.snd.snd.snd.snd.fst
private theorem measurable_state_plays : Measurable (State.plays (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.snd.snd.snd.snd.snd.fst
private theorem measurable_state_sent : Measurable (State.sent (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.snd.snd.snd.snd.snd.snd

private theorem measurable_inFlight_arrival : Measurable (InFlight.arrival (H := H) (Msg := Msg)) :=
  (comap_measurable _).fst
private theorem measurable_inFlight_reached : Measurable (InFlight.reached (H := H) (Msg := Msg)) :=
  (comap_measurable _).snd.fst
private theorem measurable_inFlight_origin : Measurable (InFlight.origin (H := H) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.fst
private theorem measurable_inFlight_destination : Measurable (InFlight.destination (H := H) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.snd.fst
private theorem measurable_inFlight_contents : Measurable (InFlight.contents (H := H) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.snd.snd.fst
private theorem measurable_inFlight_frames : Measurable (InFlight.frames (H := H) (Msg := Msg)) :=
  (comap_measurable _).snd.snd.snd.snd.snd

private theorem measurable_inFlight_mk {β : Type*} [MeasurableSpace β]
    {a r : β → Time} {o d : β → H} {c : β → Msg} {fs : β → Finset ℕ}
    (ha : Measurable a) (hr : Measurable r) (ho : Measurable o) (hd : Measurable d)
    (hc : Measurable c) (hfs : Measurable fs) :
    Measurable fun x => InFlight.mk (a x) (r x) (o x) (d x) (c x) (fs x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceInFlight, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (ha.prodMk (hr.prodMk (ho.prodMk (hd.prodMk (hc.prodMk hfs)))))

private theorem measurable_timer_time : Measurable (Timer.time (H := H)) :=
  (comap_measurable _).fst
private theorem measurable_timer_host : Measurable (Timer.host (H := H)) :=
  (comap_measurable _).snd

private theorem measurable_timer_mk {β : Type*} [MeasurableSpace β]
    {t : β → Time} {h : β → H} (ht : Measurable t) (hh : Measurable h) :
    Measurable fun x => Timer.mk (t x) (h x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceTimer, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (ht.prodMk hh)

private theorem measurable_sent_mk {β : Type*} [MeasurableSpace β]
    {t : β → Time} {o d : β → H} {fs : β → ℕ}
    (ht : Measurable t) (ho : Measurable o) (hd : Measurable d) (hfs : Measurable fs) :
    Measurable fun x => Sent.mk (t x) (o x) (d x) (fs x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceSent, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (ht.prodMk (ho.prodMk (hd.prodMk hfs)))

private theorem measurable_event_mk {β : Type*} [MeasurableSpace β]
    {r : β → ℝ} {obs : β → Observation H R Msg} (hr : Measurable r) (hobs : Measurable obs) :
    Measurable fun x => Event.mk (r x) (obs x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceEvent, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (hr.prodMk hobs)

private theorem measurable_action_sends : Measurable (Action.sends (H := H) (Msg := Msg)) :=
  (comap_measurable _).fst
private theorem measurable_action_timers : Measurable (Action.timers (H := H) (Msg := Msg)) :=
  (comap_measurable _).snd.fst
private theorem measurable_action_plays : Measurable (Action.plays (H := H) (Msg := Msg)) :=
  (comap_measurable _).snd.snd

private theorem measurable_obs_handed {β : Type*} [MeasurableSpace β]
    {fs : β → List (ℕ × ℝ)} {rep : β → ℝ} (hfs : Measurable fs) (hrep : Measurable rep) :
    Measurable fun x => (Observation.handed (fs x) (rep x) : Observation H R Msg) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceObservation, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_inl.comp (hfs.prodMk hrep))

private theorem measurable_obs_asked {β : Type*} [MeasurableSpace β]
    {r : β → Fin R} {outs : β → List ℕ} {rep : β → ℝ}
    (hr : Measurable r) (houts : Measurable outs) (hrep : Measurable rep) :
    Measurable fun x => (Observation.asked (r x) (outs x) (rep x) : Observation H R Msg) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceObservation, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_inr.comp (measurable_inl.comp (hr.prodMk (houts.prodMk hrep))))

private theorem measurable_obs_received {β : Type*} [MeasurableSpace β]
    {i : β → H} {c : β → Msg} {fs : β → Finset ℕ} {st : β → ℝ}
    (hi : Measurable i) (hc : Measurable c) (hfs : Measurable fs) (hst : Measurable st) :
    Measurable fun x => (Observation.received (i x) (c x) (fs x) (st x) : Observation H R Msg) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceObservation, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (measurable_inr.comp (measurable_inr.comp (measurable_inl.comp (hi.prodMk (hc.prodMk (hfs.prodMk hst))))))

private theorem measurable_obs_frames :
    Measurable (Observation.frames (H := H) (R := R) (Msg := Msg)) := by
  have heq : Observation.frames (H := H) (R := R) (Msg := Msg)
      = (Sum.elim (fun p : List (ℕ × ℝ) × ℝ => (p.1.map Prod.fst).toFinset)
          (Sum.elim (fun _ : Fin R × List ℕ × ℝ => (∅ : Finset ℕ))
            (Sum.elim (fun p : H × Msg × Finset ℕ × ℝ => p.2.2.1)
              (fun _ : Unit => (∅ : Finset ℕ))))) ∘ RunMeasurable.obsEmbed := by
    funext o; cases o <;> rfl
  rw [heq]
  have h1 : Measurable fun p : List (ℕ × ℝ) × ℝ => (p.1.map Prod.fst).toFinset := by
    have hmap : Measurable fun p : List (ℕ × ℝ) × ℝ => p.1.map Prod.fst :=
      RunMeasurable.measurable_list_map (measurable_fst.comp measurable_snd) measurable_fst
    -- `List ℕ` has discrete measurable space since `ℕ` is discrete!
    have hdisc : ∀ s : Set (Finset ℕ), MeasurableSet ((fun l : List ℕ => l.toFinset) ⁻¹' s) := by
      intro s
      have heq_pre : (fun l : List ℕ => l.toFinset) ⁻¹' s
          = ⋃ l ∈ {l : List ℕ | l.toFinset ∈ s}, ({l} : Set (List ℕ)) := by
        ext l; simp
      rw [heq_pre]
      refine MeasurableSet.biUnion (Set.to_countable _) fun l _ => ?_
      have hsing : ({l} : Set (List ℕ))
          = {x : List ℕ | x.length = l.length} ∩ ⋂ k : ℕ, {x : List ℕ | x[k]? = l[k]?} := by
        ext x
        simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun h => h ▸ ⟨rfl, fun _ => rfl⟩,
          fun ⟨_, hget⟩ => List.ext_getElem? hget⟩
      rw [hsing]
      refine ((measurableSet_singleton l.length).preimage
        (RunMeasurable.measurable_list_length measurable_id)).inter
        (MeasurableSet.iInter fun k => ?_)
      have hopt : MeasurableSet ({l[k]?} : Set (Option ℕ)) := by
        cases hlk : l[k]? with
        | none =>
          exact (RunMeasurable.measurableSet_option_isSome measurable_id).compl.congr
            (by ext o; cases o <;> simp)
        | some n =>
          have hpre : ({some n} : Set (Option ℕ))
              = {o : Option ℕ | o.isSome} ∩ (fun o : Option ℕ => o.getD 0) ⁻¹' {n} := by
            ext o; cases o <;> simp
          rw [hpre]
          exact (RunMeasurable.measurableSet_option_isSome measurable_id).inter
            ((measurableSet_singleton n).preimage
              (RunMeasurable.measurable_option_getD measurable_const measurable_id))
      exact hopt.preimage (RunMeasurable.measurable_list_getElem?_const measurable_id k)
    exact (Measurable.comp (g := fun l : List ℕ => l.toFinset) (fun _ _ => hdisc _) hmap)
  have h3 : Measurable fun p : H × Msg × Finset ℕ × ℝ => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact (Measurable.sumElim h1 (Measurable.sumElim measurable_const
    (Measurable.sumElim h3 measurable_const))).comp (comap_measurable _)

end StructAccessors

section StepMeasurable

variable [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
  [MeasurableSpace Msg]

private theorem measurable_sendAllM_comp {β : Type*} [MeasurableSpace β]
    (m : Told H R) (f : Member m) (h : H)
    {D : β → Draw H R} {st : β → State H R Msg} {t : β → Time}
    {held : β → Finset ℕ} {sends : β → List (H × Msg × Finset ℕ)}
    (hD : Measurable D) (hst : Measurable st) (ht : Measurable t)
    (hheld : Measurable held) (hsends : Measurable sends) :
    Measurable fun x : β => sendAllM m f (D x) (st x) h (t x) (held x) (sends x) := by
  unfold sendAllM
  have hstep : Measurable fun p : (β × State H R Msg) × (H × Msg × Finset ℕ) =>
      sendM m f (D p.1.1) p.1.2 h (t p.1.1) p.2.1 p.2.2.1 (p.2.2.2.filter (· ∈ held p.1.1)) := by
    have hper_j : ∀ j₀ : H, Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) =>
        sendM m f (D q.1.1) q.1.2 h (t q.1.1) j₀ q.2.1 (q.2.2.filter (· ∈ held q.1.1)) := fun j₀ => by
      unfold sendM
      have hx_m : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) => q.1.1 :=
        measurable_fst.comp measurable_fst
      have hD_m : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) => D q.1.1 :=
        hD.comp hx_m
      have hst_m : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) => q.1.2 :=
        measurable_snd.comp measurable_fst
      have ht_m : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) => t q.1.1 :=
        ht.comp hx_m
      have hc_m : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) => q.2.1 :=
        measurable_fst.comp measurable_snd
      have hfs_m : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) =>
          q.2.2.filter (· ∈ held q.1.1) := by
        have hpair : Measurable fun p : Finset ℕ × Finset ℕ => p.1.filter (· ∈ p.2) :=
          Measurable.of_discrete
        exact hpair.comp ((measurable_snd.comp measurable_snd).prodMk (hheld.comp hx_m))
      have hcnt : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) => q.1.2.sentCount h j₀ :=
        (measurable_pi_apply j₀).comp ((measurable_pi_apply h).comp (measurable_state_sentCount.comp hst_m))
      have hsc : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) =>
          Function.update q.1.2.sentCount h (Function.update (q.1.2.sentCount h) j₀ (q.1.2.sentCount h j₀ + 1)) :=
        RunMeasurable.measurable_function_update (measurable_state_sentCount.comp hst_m) measurable_const
          (RunMeasurable.measurable_function_update ((measurable_pi_apply h).comp (measurable_state_sentCount.comp hst_m))
            measurable_const (hcnt.add measurable_const))
      have hdel : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) =>
          (D q.1.1).deliveryAtM f h j₀ (t q.1.1) (q.1.2.sentCount h j₀) :=
        measurable_deliveryAtM_comp f h j₀ hD_m ht_m hcnt
      have hrch : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) =>
          (D q.1.1).reachesAtM f h j₀ (t q.1.1) (q.1.2.sentCount h j₀) :=
        measurable_reachesAtM_comp f h j₀ hD_m ht_m hcnt
      have hinf : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) =>
          match (D q.1.1).deliveryAtM f h j₀ (t q.1.1) (q.1.2.sentCount h j₀) with
          | some a => q.1.2.inFlight ++ [InFlight.mk a ((D q.1.1).reachesAtM f h j₀ (t q.1.1) (q.1.2.sentCount h j₀)) h j₀ q.2.1
              (q.2.2.filter (· ∈ held q.1.1))]
          | none => q.1.2.inFlight := by
        have heq : (fun q : (β × State H R Msg) × (Msg × Finset ℕ) =>
              match (D q.1.1).deliveryAtM f h j₀ (t q.1.1) (q.1.2.sentCount h j₀) with
              | some a => q.1.2.inFlight ++ [InFlight.mk a ((D q.1.1).reachesAtM f h j₀ (t q.1.1) (q.1.2.sentCount h j₀)) h j₀ q.2.1
                  (q.2.2.filter (· ∈ held q.1.1))]
              | none => q.1.2.inFlight)
            = fun q => ((D q.1.1).deliveryAtM f h j₀ (t q.1.1) (q.1.2.sentCount h j₀)).elim
                q.1.2.inFlight (fun a => q.1.2.inFlight
                  ++ [InFlight.mk a ((D q.1.1).reachesAtM f h j₀ (t q.1.1) (q.1.2.sentCount h j₀)) h j₀ q.2.1
                    (q.2.2.filter (· ∈ held q.1.1))]) := by
          funext q; cases (D q.1.1).deliveryAtM f h j₀ (t q.1.1) (q.1.2.sentCount h j₀) <;> rfl
        rw [heq]
        refine RunMeasurable.measurable_option_elim (measurable_state_inFlight.comp hst_m) ?_ hdel
        exact RunMeasurable.measurable_list_append (measurable_state_inFlight.comp (hst_m.comp measurable_fst))
          (RunMeasurable.measurable_list_cons
            (measurable_inFlight_mk measurable_snd (hrch.comp measurable_fst) measurable_const measurable_const
              (hc_m.comp measurable_fst) (hfs_m.comp measurable_fst))
            measurable_const)
      have hsent : Measurable fun q : (β × State H R Msg) × (Msg × Finset ℕ) =>
          q.1.2.sent ++ [Sent.mk (t q.1.1) h j₀ (q.2.2.filter (· ∈ held q.1.1)).card] :=
        RunMeasurable.measurable_list_append (measurable_state_sent.comp hst_m)
          (RunMeasurable.measurable_list_cons
            (measurable_sent_mk ht_m measurable_const measurable_const
              ((Measurable.of_discrete (f := Finset.card)).comp hfs_m))
            measurable_const)
      exact measurable_state_mk (measurable_state_views.comp hst_m) (measurable_state_handedNext.comp hst_m)
        (measurable_state_askedNext.comp hst_m) hinf (measurable_state_timers.comp hst_m) hsc
        (measurable_state_held.comp hst_m) (measurable_state_plays.comp hst_m) hsent
    have heval : Measurable fun r : ((β × State H R Msg) × (Msg × Finset ℕ)) × H =>
        sendM m f (D r.1.1.1) r.1.1.2 h (t r.1.1.1) r.2 r.1.2.1 (r.1.2.2.filter (· ∈ held r.1.1.1)) :=
      measurable_from_prod_countable_left hper_j
    exact heval.comp (((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)))
  exact RunMeasurable.measurable_list_foldl hstep hst hsends

private theorem measurable_handleM_comp {β : Type*} [MeasurableSpace β]
    {σ : Solution H R Msg} (hσ : MeasurableSolution σ)
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (h : H)
    {D : β → Draw H R} {st : β → State H R Msg} {t : β → Time}
    {obs : β → Observation H R Msg}
    (hD : Measurable D) (hst : Measurable st) (ht : Measurable t) (hobs : Measurable obs) :
    Measurable fun x : β => handleM σ m f lookahead (D x) (st x) h (t x) (obs x) := by
  unfold handleM
  have hread := measurable_readingAtM_comp f h hD ht
  have hview : Measurable fun x : β => (st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)] :=
    RunMeasurable.measurable_list_append ((measurable_pi_apply h).comp (measurable_state_views.comp hst))
      (RunMeasurable.measurable_list_cons (measurable_event_mk hread hobs) measurable_const)
  have hact : Measurable fun x : β => σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)]) :=
    (hσ h).comp hview
  have hheld : Measurable fun x : β => (st x).held h ∪ (obs x).frames := by
    have hunion : Measurable fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2 := Measurable.of_discrete
    exact hunion.comp (((measurable_pi_apply h).comp (measurable_state_held.comp hst)).prodMk
      (measurable_obs_frames.comp hobs))
  have hpre : Measurable fun x : β =>
      ({ st x with
        views := Function.update (st x).views h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])
        held := Function.update (st x).held h ((st x).held h ∪ (obs x).frames) } : State H R Msg) :=
    measurable_state_mk
      (RunMeasurable.measurable_function_update (measurable_state_views.comp hst) measurable_const hview)
      (measurable_state_handedNext.comp hst) (measurable_state_askedNext.comp hst)
      (measurable_state_inFlight.comp hst) (measurable_state_timers.comp hst)
      (measurable_state_sentCount.comp hst)
      (RunMeasurable.measurable_function_update (measurable_state_held.comp hst) measurable_const hheld)
      (measurable_state_plays.comp hst) (measurable_state_sent.comp hst)
  have hafter := measurable_sendAllM_comp m f h hD hpre ht hheld (measurable_action_sends.comp hact)
  have htimers : Measurable fun x : β =>
      (sendAllM m f (D x) ({ st x with
        views := Function.update (st x).views h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])
        held := Function.update (st x).held h ((st x).held h ∪ (obs x).frames) } : State H R Msg)
        h (t x) ((st x).held h ∪ (obs x).frames)
        (σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).sends).timers
        ++ (σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).timers.filterMap fun c =>
            if (D x).readingAtM f h (t x) < c then some (Timer.mk ((D x).timeOfM f h c) h) else none := by
    refine RunMeasurable.measurable_list_append (measurable_state_timers.comp hafter) ?_
    refine RunMeasurable.measurable_list_filterMap ?_ (measurable_action_timers.comp hact)
    have htime : Measurable fun p : β × ℝ => (D p.1).timeOfM f h p.2 :=
      measurable_invMonoM (fun q => (measurable_clockAdvanceM f h q).comp (hD.comp measurable_fst))
        (measurable_snd.sub (((measurable_pi_apply h).comp measurable_draw_offset).comp (hD.comp measurable_fst)))
    exact Measurable.ite (measurableSet_lt (hread.comp measurable_fst) measurable_snd)
      (RunMeasurable.measurable_some.comp (measurable_timer_mk htime measurable_const))
      measurable_const
  have hplays : Measurable fun x : β =>
      match obs x with
      | .asked r outputs _ => fun r' k =>
          if r' = r ∧ k ∈ outputs then
            if t x < (D x).outAtM f r k then
              playable lookahead ((st x).held h ∪ (obs x).frames)
                ((σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).plays k)
            else none
          else (sendAllM m f (D x) ({ st x with
            views := Function.update (st x).views h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])
            held := Function.update (st x).held h ((st x).held h ∪ (obs x).frames) } : State H R Msg)
            h (t x) ((st x).held h ∪ (obs x).frames)
            (σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).sends).plays r' k
      | _ => (sendAllM m f (D x) ({ st x with
            views := Function.update (st x).views h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])
            held := Function.update (st x).held h ((st x).held h ∪ (obs x).frames) } : State H R Msg)
            h (t x) ((st x).held h ∪ (obs x).frames)
            (σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).sends).plays := by
    classical
    refine measurable_pi_iff.mpr fun r' => measurable_pi_iff.mpr fun k => ?_
    let tag : Observation H R Msg → Option (Fin R × List ℕ)
      | .asked r outs _ => some (r, outs)
      | _ => none
    have htag : Measurable fun x : β => tag (obs x) := by
      have heq : tag = (Sum.elim (fun _ => none)
          (Sum.elim (fun p : Fin R × List ℕ × ℝ => some (p.1, p.2.1))
            (fun _ => none))) ∘ RunMeasurable.obsEmbed := by
        funext o; cases o <;> rfl
      rw [heq]
      refine (Measurable.sumElim measurable_const (Measurable.sumElim ?_ measurable_const)).comp
        ((comap_measurable _).comp hobs)
      exact RunMeasurable.measurable_some.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hdisc_tag : ∀ v : Option (Fin R × List ℕ), MeasurableSet ((fun x : β => tag (obs x)) ⁻¹' {v}) := by
      intro v
      cases v with
      | none =>
        exact (RunMeasurable.measurableSet_option_isSome htag).compl.congr (by ext x; cases tag (obs x) <;> simp)
      | some ro =>
        rcases ro with ⟨r0, outs0⟩
        have hsing_list : MeasurableSet ({outs0} : Set (List ℕ)) := by
          have hs : ({outs0} : Set (List ℕ))
              = {x : List ℕ | x.length = outs0.length} ∩ ⋂ j : ℕ, {x : List ℕ | x[j]? = outs0[j]?} := by
            ext x; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
            exact ⟨fun e => e ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨_, hg⟩ => List.ext_getElem? hg⟩
          rw [hs]
          refine ((measurableSet_singleton outs0.length).preimage
            (RunMeasurable.measurable_list_length measurable_id)).inter (MeasurableSet.iInter fun j => ?_)
          have hopt : MeasurableSet ({outs0[j]?} : Set (Option ℕ)) := by
            cases hj : outs0[j]? with
            | none =>
                exact (RunMeasurable.measurableSet_option_isSome measurable_id).compl.congr
                  (by ext o; cases o <;> simp)
            | some n =>
              have hp : ({some n} : Set (Option ℕ))
                  = {o : Option ℕ | o.isSome} ∩ (fun o : Option ℕ => o.getD 0) ⁻¹' {n} := by
                ext o; cases o <;> simp
              rw [hp]
              exact (RunMeasurable.measurableSet_option_isSome measurable_id).inter
                ((measurableSet_singleton n).preimage
                  (RunMeasurable.measurable_option_getD measurable_const measurable_id))
          exact hopt.preimage (RunMeasurable.measurable_list_getElem?_const measurable_id j)
        have hsing_pair : MeasurableSet ({(r0, outs0)} : Set (Fin R × List ℕ)) := by
          rw [← Set.singleton_prod_singleton]
          exact (measurableSet_singleton r0).prod hsing_list
        have hsing_opt : MeasurableSet ({some (r0, outs0)} : Set (Option (Fin R × List ℕ))) := by
          have hp : ({some (r0, outs0)} : Set (Option (Fin R × List ℕ)))
              = {o : Option (Fin R × List ℕ) | o.isSome}
                ∩ (fun o : Option (Fin R × List ℕ) => o.getD (r0, outs0)) ⁻¹' {(r0, outs0)} := by
            ext o; cases o <;> simp
          rw [hp]
          exact (RunMeasurable.measurableSet_option_isSome measurable_id).inter
            (hsing_pair.preimage (RunMeasurable.measurable_option_getD measurable_const measurable_id))
        exact htag hsing_opt
    have hcond_asked : MeasurableSet {x : β | ∃ r outs, tag (obs x) = some (r, outs) ∧ r' = r ∧ k ∈ outs} := by
      have heq : {x : β | ∃ r outs, tag (obs x) = some (r, outs) ∧ r' = r ∧ k ∈ outs}
          = ⋃ outs ∈ {outs : List ℕ | k ∈ outs}, ((fun x : β => tag (obs x)) ⁻¹' {some (r', outs)}) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun ⟨r, outs, h1, h2, h3⟩ => ⟨outs, h3, h2 ▸ h1⟩,
          fun ⟨outs, h3, h1⟩ => ⟨r', outs, h1, rfl, h3⟩⟩
      rw [heq]
      exact MeasurableSet.biUnion (Set.to_countable _) fun outs _ => hdisc_tag (some (r', outs))
    have hrew : (fun x : β =>
          (match obs x with
          | .asked r outputs _ => fun r'' k'' =>
              if r'' = r ∧ k'' ∈ outputs then
                if t x < (D x).outAtM f r k'' then
                  playable lookahead ((st x).held h ∪ (obs x).frames)
                    ((σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).plays k'')
                else none
              else (sendAllM m f (D x) ({ st x with
                views := Function.update (st x).views h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])
                held := Function.update (st x).held h ((st x).held h ∪ (obs x).frames) } : State H R Msg)
                h (t x) ((st x).held h ∪ (obs x).frames)
                (σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).sends).plays r'' k''
          | _ => (sendAllM m f (D x) ({ st x with
                views := Function.update (st x).views h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])
                held := Function.update (st x).held h ((st x).held h ∪ (obs x).frames) } : State H R Msg)
                h (t x) ((st x).held h ∪ (obs x).frames)
                (σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).sends).plays) r' k)
        = fun x =>
            if ∃ r outs, tag (obs x) = some (r, outs) ∧ r' = r ∧ k ∈ outs then
              if t x < (D x).outAtM f r' k then
                playable lookahead ((st x).held h ∪ (obs x).frames)
                  ((σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).plays k)
              else none
            else (sendAllM m f (D x) ({ st x with
              views := Function.update (st x).views h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])
              held := Function.update (st x).held h ((st x).held h ∪ (obs x).frames) } : State H R Msg)
              h (t x) ((st x).held h ∪ (obs x).frames)
              (σ h ((st x).views h ++ [Event.mk ((D x).readingAtM f h (t x)) (obs x)])).sends).plays r' k := by
      funext x
      cases ho : obs x with
      | handed _ _ => simp only [tag, reduceCtorEq, false_and, exists_false, ↓reduceIte]
      | asked r outs rep =>
        dsimp only
        by_cases hmem : r' = r ∧ k ∈ outs
        · rcases hmem with ⟨hr', hk⟩
          subst hr'
          have hpos : ∃ r₁ outs₁, tag (.asked r' outs rep) = some (r₁, outs₁) ∧ r' = r₁ ∧ k ∈ outs₁ :=
            ⟨r', outs, rfl, rfl, hk⟩
          rw [ite_eq_left (⟨rfl, hk⟩ : r' = r' ∧ k ∈ outs), ite_eq_left hpos]
        · have hneg : ¬∃ r₁ outs₁, tag (.asked r outs rep) = some (r₁, outs₁) ∧ r' = r₁ ∧ k ∈ outs₁ := by
            rintro ⟨r₁, outs₁, htag1, hr1, hk1⟩
            simp only [tag, Option.some.injEq, Prod.mk.injEq] at htag1
            exact hmem ⟨htag1.1 ▸ hr1, htag1.2 ▸ hk1⟩
          rw [ite_eq_right hmem, ite_eq_right hneg]
      | received _ _ _ _ => simp only [tag, reduceCtorEq, false_and, exists_false, ↓reduceIte]
      | timer => simp only [tag, reduceCtorEq, false_and, exists_false, ↓reduceIte]
    rw [hrew]
    refine Measurable.ite hcond_asked ?_
      ((measurable_pi_apply k).comp ((measurable_pi_apply r').comp (measurable_state_plays.comp hafter)))
    exact Measurable.ite (measurableSet_lt ht ((measurable_outAtM f r' k).comp hD))
      (RunMeasurable.measurable_playable lookahead hheld
        ((measurable_pi_apply k).comp (measurable_action_plays.comp hact)))
      measurable_const
  exact measurable_state_mk (measurable_state_views.comp hafter) (measurable_state_handedNext.comp hafter)
    (measurable_state_askedNext.comp hafter) (measurable_state_inFlight.comp hafter)
    htimers (measurable_state_sentCount.comp hafter) (measurable_state_held.comp hafter)
    hplays (measurable_state_sent.comp hafter)

/-- `stepM` preserves measurability on `Draw H R` for every measurable solution `σ`. -/
theorem measurable_stepM {σ : Solution H R Msg} (hσ : MeasurableSolution σ)
    (m : Told H R) (f : Member m) (lookahead : ℕ+)
    {st : Draw H R → State H R Msg} (hst : Measurable st) :
    Measurable fun d : Draw H R => stepM σ m f lookahead d (st d) := by
  have hdue : Measurable fun d : Draw H R => (st d).due := by
    unfold State.due
    have h1 : Measurable fun d : Draw H R => Due.handed (R := R) (st d).handedNext :=
      Measurable.of_discrete.comp (measurable_state_handedNext.comp hst)
    have h2 : Measurable fun d : Draw H R => (List.finRange R).map (fun r => Due.asked r ((st d).askedNext r)) := by
      have hdisc : Measurable (fun a : Fin R → ℕ => (List.finRange R).map (fun r => Due.asked r (a r))) := by
        rw [RunMeasurable.measurable_list_iff]
        have hlen : (fun a : Fin R → ℕ => ((List.finRange R).map (fun r => Due.asked r (a r))).length) = fun _ => R := by
          funext a; simp
        refine ⟨hlen ▸ measurable_const, fun k => ?_⟩
        exact Measurable.of_discrete
      exact hdisc.comp (measurable_state_askedNext.comp hst)
    have h3 : Measurable fun d : Draw H R => (List.range (st d).inFlight.length).map (Due.arrival (R := R)) :=
      (Measurable.of_discrete (f := fun n : ℕ => (List.range n).map (Due.arrival (R := R)))).comp
        (RunMeasurable.measurable_list_length (measurable_state_inFlight.comp hst))
    have h4 : Measurable fun d : Draw H R => (List.range (st d).timers.length).map (Due.timer (R := R)) :=
      (Measurable.of_discrete (f := fun n : ℕ => (List.range n).map (Due.timer (R := R)))).comp
        (RunMeasurable.measurable_list_length (measurable_state_timers.comp hst))
    exact RunMeasurable.measurable_list_append
      (RunMeasurable.measurable_list_append (RunMeasurable.measurable_list_cons h1 h2) h3) h4
  have hkey : Measurable fun p : Draw H R × Due R => keyM m f p.1 (st p.1) p.2 := by
    refine measurable_from_prod_countable_left fun e => ?_
    cases e with
    | handed b => exact (measurable_handedAtM f b).prodMk measurable_const
    | asked r b => exact (measurable_askedAtM f r b).prodMk measurable_const
    | arrival p =>
      have hget := RunMeasurable.measurable_list_getElem?_const (measurable_state_inFlight.comp hst) p
      have ht := RunMeasurable.measurable_option_getD (g := fun _ => (0 : Time)) measurable_const
        (RunMeasurable.measurable_option_map (h := fun (_ : Draw H R) (fl : InFlight H Msg) => fl.arrival)
          (measurable_inFlight_arrival.comp measurable_snd) hget)
      have hrk := (measurable_const (a := (1 + R : ℕ))).add
        (RunMeasurable.measurable_option_getD (g := fun _ => (0 : ℕ)) measurable_const
          (RunMeasurable.measurable_option_map
            (h := fun (_ : Draw H R) (fl : InFlight H Msg) => hostIndexM m fl.origin)
            ((Measurable.of_discrete (f := hostIndexM m)).comp (measurable_inFlight_origin.comp measurable_snd))
            hget))
      exact ht.prodMk hrk
    | timer p =>
      have hget := RunMeasurable.measurable_list_getElem?_const (measurable_state_timers.comp hst) p
      have ht := RunMeasurable.measurable_option_getD (g := fun _ => (0 : Time)) measurable_const
        (RunMeasurable.measurable_option_map (h := fun (_ : Draw H R) (u : Timer H) => u.time)
          (measurable_timer_time.comp measurable_snd) hget)
      exact ht.prodMk (measurable_const (a := (1 + R + (R + 2) + p : ℕ)))
  have hearl : Measurable fun d : Draw H R => earliest (keyM m f d (st d)) (st d).due :=
    RunMeasurable.measurable_earliest hkey hdue
  have hbranch : ∀ e : Option (Due R), Measurable fun d : Draw H R =>
      stepDispatch σ m f lookahead d (st d) e := by
    intro e
    cases e with
    | none => exact hst
    | some e =>
      cases e with
      | handed b =>
        dsimp only [stepDispatch]
        have hh := measurable_handleM_comp hσ m f lookahead m.sender measurable_id hst
          (measurable_handedAtM f b)
          (measurable_obs_handed (measurable_bringsAtM f b) (measurable_captureReportedAtM f b))
        exact measurable_state_mk (measurable_state_views.comp hh) (measurable_const (a := b + 1))
          (measurable_state_askedNext.comp hh) (measurable_state_inFlight.comp hh)
          (measurable_state_timers.comp hh) (measurable_state_sentCount.comp hh)
          (measurable_state_held.comp hh) (measurable_state_plays.comp hh) (measurable_state_sent.comp hh)
      | asked r b =>
        dsimp only [stepDispatch]
        have hh := measurable_handleM_comp hσ m f lookahead (m.host r) measurable_id hst
          (measurable_askedAtM f r b)
          (measurable_obs_asked (measurable_const (a := r))
            (measurable_const (a := List.range' (b * m.devBlockSize (some (m.device r)))
              (m.devBlockSize (some (m.device r)))))
            (measurable_speakerReportedAtM f r b))
        exact measurable_state_mk (measurable_state_views.comp hh) (measurable_state_handedNext.comp hh)
          (RunMeasurable.measurable_function_update (measurable_state_askedNext.comp hst)
            (measurable_const (a := r)) (measurable_const (a := b + 1)))
          (measurable_state_inFlight.comp hh) (measurable_state_timers.comp hh)
          (measurable_state_sentCount.comp hh) (measurable_state_held.comp hh)
          (measurable_state_plays.comp hh) (measurable_state_sent.comp hh)
      | arrival p =>
        dsimp only [stepDispatch]
        have hget := RunMeasurable.measurable_list_getElem?_const (measurable_state_inFlight.comp hst) p
        let st' : Draw H R → State H R Msg := fun d => { st d with inFlight := (st d).inFlight.eraseIdx p }
        have herase : Measurable st' :=
          measurable_state_mk (measurable_state_views.comp hst) (measurable_state_handedNext.comp hst)
            (measurable_state_askedNext.comp hst)
            (RunMeasurable.measurable_list_eraseIdx (measurable_state_inFlight.comp hst) measurable_const)
            (measurable_state_timers.comp hst) (measurable_state_sentCount.comp hst)
            (measurable_state_held.comp hst) (measurable_state_plays.comp hst) (measurable_state_sent.comp hst)
        let fArr : Draw H R → InFlight H Msg → State H R Msg := fun d msg =>
          handleM σ m f lookahead d (st' d) msg.destination msg.arrival
            (.received msg.origin msg.contents msg.frames (d.readingAtM f msg.destination msg.reached))
        have hfArr : Measurable (Function.uncurry fArr) := by
          have hper_h : ∀ h₀ : H, Measurable fun q : Draw H R × InFlight H Msg =>
              handleM σ m f lookahead q.1 (st' q.1) h₀ q.2.arrival
                (.received q.2.origin q.2.contents q.2.frames (q.1.readingAtM f h₀ q.2.reached)) := fun h₀ =>
            measurable_handleM_comp hσ m f lookahead h₀ measurable_fst (herase.comp measurable_fst)
              (measurable_inFlight_arrival.comp measurable_snd)
              (measurable_obs_received
                (measurable_inFlight_origin.comp measurable_snd)
                (measurable_inFlight_contents.comp measurable_snd)
                (measurable_inFlight_frames.comp measurable_snd)
                (measurable_readingAtM_comp f h₀ measurable_fst
                  (measurable_inFlight_reached.comp measurable_snd)))
          have heval : Measurable fun q : (Draw H R × InFlight H Msg) × H =>
              handleM σ m f lookahead q.1.1 (st' q.1.1) q.2 q.1.2.arrival
                (.received q.1.2.origin q.1.2.contents q.1.2.frames (q.1.1.readingAtM f q.2 q.1.2.reached)) :=
            measurable_from_prod_countable_left hper_h
          have hcomp : Function.uncurry fArr =
              (fun q : (Draw H R × InFlight H Msg) × H =>
                handleM σ m f lookahead q.1.1 (st' q.1.1) q.2 q.1.2.arrival
                  (.received q.1.2.origin q.1.2.contents q.1.2.frames (q.1.1.readingAtM f q.2 q.1.2.reached)))
                ∘ (fun q : Draw H R × InFlight H Msg => (q, q.2.destination)) :=
            funext fun ⟨_, _⟩ => rfl
          rw [hcomp]
          exact heval.comp (measurable_id.prodMk (measurable_inFlight_destination.comp measurable_snd))
        have heq : (fun d : Draw H R =>
              match (st d).inFlight[p]? with
              | some msg =>
                  handleM σ m f lookahead d ({ st d with inFlight := (st d).inFlight.eraseIdx p })
                    msg.destination msg.arrival
                    (.received msg.origin msg.contents msg.frames (d.readingAtM f msg.destination msg.reached))
              | none => st d)
            = fun d => ((st d).inFlight[p]?).elim (st d) (fArr d) := by
          funext d; cases (st d).inFlight[p]? <;> rfl
        rw [heq]
        exact RunMeasurable.measurable_option_elim hst hfArr hget
      | timer p =>
        dsimp only [stepDispatch]
        have hget := RunMeasurable.measurable_list_getElem?_const (measurable_state_timers.comp hst) p
        let st' : Draw H R → State H R Msg := fun d => { st d with timers := (st d).timers.eraseIdx p }
        have herase : Measurable st' :=
          measurable_state_mk (measurable_state_views.comp hst) (measurable_state_handedNext.comp hst)
            (measurable_state_askedNext.comp hst) (measurable_state_inFlight.comp hst)
            (RunMeasurable.measurable_list_eraseIdx (measurable_state_timers.comp hst) measurable_const)
            (measurable_state_sentCount.comp hst) (measurable_state_held.comp hst)
            (measurable_state_plays.comp hst) (measurable_state_sent.comp hst)
        let fTim : Draw H R → Timer H → State H R Msg := fun d u =>
          handleM σ m f lookahead d (st' d) u.host u.time .timer
        have hfTim : Measurable (Function.uncurry fTim) := by
          have hper_h : ∀ h₀ : H, Measurable fun q : Draw H R × Timer H =>
              handleM σ m f lookahead q.1 (st' q.1) h₀ q.2.time .timer := fun h₀ =>
            measurable_handleM_comp hσ m f lookahead h₀ measurable_fst (herase.comp measurable_fst)
              (measurable_timer_time.comp measurable_snd) measurable_const
          have heval : Measurable fun q : (Draw H R × Timer H) × H =>
              handleM σ m f lookahead q.1.1 (st' q.1.1) q.2 q.1.2.time .timer :=
            measurable_from_prod_countable_left hper_h
          have hcomp : Function.uncurry fTim =
              (fun q : (Draw H R × Timer H) × H =>
                handleM σ m f lookahead q.1.1 (st' q.1.1) q.2 q.1.2.time .timer)
                ∘ (fun q : Draw H R × Timer H => (q, q.2.host)) :=
            funext fun ⟨_, _⟩ => rfl
          rw [hcomp]
          exact heval.comp (measurable_id.prodMk (measurable_timer_host.comp measurable_snd))
        have heq : (fun d : Draw H R =>
              match (st d).timers[p]? with
              | some u =>
                  handleM σ m f lookahead d ({ st d with timers := (st d).timers.eraseIdx p }) u.host u.time .timer
              | none => st d)
            = fun d => ((st d).timers[p]?).elim (st d) (fTim d) := by
          funext d; cases (st d).timers[p]? <;> rfl
        rw [heq]
        exact RunMeasurable.measurable_option_elim hst hfTim hget
  have heval : Measurable fun p : Draw H R × Option (Due R) =>
      stepDispatch σ m f lookahead p.1 (st p.1) p.2 :=
    measurable_from_prod_countable_left hbranch
  exact heval.comp (measurable_id.prodMk hearl)

/-- Every state `statesM σ m f lookahead n` is measurable on `Draw H R`. -/
theorem measurable_statesM {σ : Solution H R Msg} (hσ : MeasurableSolution σ)
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (n : ℕ) :
    Measurable (statesM σ m f lookahead n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_stepM hσ m f lookahead ih

/-! ## 4. Automatic `measurablePlays` and `measurableCost` from `MeasurableSolution` -/

/-- **Automatic playback measurability:** every measurable solution `σ`
automatically satisfies `StreamingWorld.measurablePlays` in every member `f`. -/
theorem MeasurableSolution.measurablePlays {σ : Solution H R Msg} (hσ : MeasurableSolution σ)
    (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    StreamingWorld.measurablePlays m f lookahead Msg σ := by
  classical
  -- At step `n`, `askedEvent r k n` holds when `k < (statesM n d).askedNext r * m.devBlockSize (some (m.device r))`.
  let askedEvent : Fin R → ℕ → ℕ → Set (Draw H R) := fun r k n =>
    {d | k < (statesM σ m f lookahead n d).askedNext r * m.devBlockSize (some (m.device r))}
  have hasked_m : ∀ r k n, MeasurableSet (askedEvent r k n) := fun r k n =>
    measurableSet_lt measurable_const
      (((measurable_pi_apply r).comp (measurable_state_askedNext.comp (measurable_statesM hσ m f lookahead n))).mul_const _)
  let firstStep : Fin R → ℕ → ℕ → Set (Draw H R) := fun r k n =>
    askedEvent r k n ∩ ⋂ j < n, (askedEvent r k j)ᶜ
  have hfirst_m : ∀ r k n, MeasurableSet (firstStep r k n) := fun r k n =>
    (hasked_m r k n).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hasked_m r k j).compl)
  let playsAt : Fin R → ℕ → ℕ → Draw H R → Option ℝ := fun r k n d =>
    (statesM σ m f lookahead n d).plays r k
  have hplaysAt_m : ∀ r k n, Measurable (playsAt r k n) := fun r k n =>
    (measurable_pi_apply k).comp ((measurable_pi_apply r).comp
      (measurable_state_plays.comp (measurable_statesM hσ m f lookahead n)))
  let S : Fin R → ℕ → Set (Draw H R) := fun r k =>
    ⋃ n : ℕ, firstStep r k n ∩ {d | (playsAt r k n d).isSome}
  let G : Fin R → ℕ → Draw H R → ℝ := fun r k d =>
    limsup (fun N : ℕ => ∑ n ∈ Finset.range N,
      if d ∈ firstStep r k n then (playsAt r k n d).getD 0 else 0) atTop
  have hSm : ∀ r k, MeasurableSet (S r k) := fun r k =>
    MeasurableSet.iUnion fun n => (hfirst_m r k n).inter (RunMeasurable.measurableSet_option_isSome (hplaysAt_m r k n))
  have hGm : ∀ r k, Measurable (G r k) := fun r k =>
    Measurable.limsup fun N => Finset.measurable_sum (Finset.range N) fun n _ =>
      Measurable.ite (hfirst_m r k n)
        (RunMeasurable.measurable_option_getD measurable_const (hplaysAt_m r k n))
        measurable_const
  refine ⟨S, G, hSm, hGm, fun Ω' _ P D world hD hB r k => ?_⟩
  have hae_out : ∀ᵐ ω ∂P, ∀ i j : H, Tame ((D ω).outage i j) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact hD.ae_outage_tame i j
  filter_upwards [hD.ae_regular, hae_out] with ω hd ho
  have hs := hD.shaped ω
  have hw := (hB ω).eq_drawWorld hex hd
  rw [hw]
  intro x
  set d := D ω
  have hfirst_eq : ∀ n, ((drawWorld m f hex d hd).speaker r).first
        ((σ.states (drawWorld m f hex d hd) lookahead n).askedNext r)
      = (statesM σ m f lookahead n d).askedNext r * m.devBlockSize (some (m.device r)) := fun n => by
    rw [statesM_eq_states hex hd hs ho n]; rfl
  unfold Solution.plays
  by_cases hex_n : ∃ n, k < ((drawWorld m f hex d hd).speaker r).first
      ((σ.states (drawWorld m f hex d hd) lookahead n).askedNext r)
  · rw [dite_eq_left hex_n]
    set n₀ := Nat.find hex_n
    have hn₀_mem : d ∈ firstStep r k n₀ := by
      refine ⟨?_, Set.mem_iInter₂.mpr fun j hj hja => ?_⟩
      · change k < (statesM σ m f lookahead n₀ d).askedNext r * m.devBlockSize (some (m.device r))
        rw [← hfirst_eq n₀]; exact Nat.find_spec hex_n
      · have hlt : k < ((drawWorld m f hex d hd).speaker r).first
            ((σ.states (drawWorld m f hex d hd) lookahead j).askedNext r) := by
          rw [hfirst_eq j]; exact hja
        exact Nat.find_min hex_n hj hlt
    have hn₀_uniq : ∀ n, d ∈ firstStep r k n ↔ n = n₀ := fun n => by
      constructor
      · intro hn
        rcases lt_trichotomy n n₀ with hlt | rfl | hgt
        · exact absurd hn.1 (Set.mem_iInter₂.mp hn₀_mem.2 n hlt)
        · rfl
        · exact absurd hn₀_mem.1 (Set.mem_iInter₂.mp hn.2 n₀ hgt)
      · rintro rfl; exact hn₀_mem
    have hG_eq : G r k d = (playsAt r k n₀ d).getD 0 := by
      have hev : ∀ᶠ N : ℕ in atTop,
          (∑ n ∈ Finset.range N, if d ∈ firstStep r k n then (playsAt r k n d).getD 0 else 0)
            = (playsAt r k n₀ d).getD 0 := by
        filter_upwards [eventually_ge_atTop (n₀ + 1)] with N hN
        rw [Finset.sum_eq_single n₀]
        · rw [ite_eq_left hn₀_mem]
        · intro b _ hne; exact ite_eq_right (fun hb => hne ((hn₀_uniq b).mp hb))
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq
    have hS_iff : d ∈ S r k ↔ (playsAt r k n₀ d).isSome := by
      simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨n, hn, hsome⟩ => (hn₀_uniq n).mp hn ▸ hsome, fun hsome => ⟨n₀, hn₀_mem, hsome⟩⟩
    have hst_eq : (σ.states (drawWorld m f hex d hd) lookahead n₀).plays r k = playsAt r k n₀ d := by
      dsimp only [playsAt]; rw [statesM_eq_states hex hd hs ho n₀]
    rw [hst_eq, hS_iff, hG_eq]
    cases playsAt r k n₀ d with
    | none => simp
    | some y => simp [eq_comm]
  · rw [dite_eq_right hex_n]
    have hnotS : d ∉ S r k := by
      simp only [S, Set.mem_iUnion, Set.mem_inter_iff, not_exists, not_and]
      intro n hn _
      exact hex_n ⟨n, by rw [hfirst_eq n]; exact hn.1⟩
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun h => absurd h hnotS

/-- **Automatic cost measurability:** every measurable solution `σ`
automatically satisfies `StreamingWorld.measurableCost` in every member `f`
and for every weight vector `c`. -/
theorem MeasurableSolution.measurableCost {σ : Solution H R Msg} (hσ : MeasurableSolution σ)
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    StreamingWorld.measurableCost m f lookahead c Msg σ :=
  measurableCost_of_measurablePlays (hσ.measurablePlays m f lookahead hex)

end StepMeasurable

section SteppedMeasurable

variable [MeasurableSpace H] [MeasurableSpace Msg]

/-! ## 5. Preservation of `MeasurableSolution` under `Spec.Solution.followed` -/

private theorem measurable_stepAt {β : Type*} [MeasurableSpace β]
    {g : Option ℝ → Option ℝ → Option ℝ} (hg : Measurable (Function.uncurry g))
    {f : β → ℕ → Option ℝ} {prev : β → Option ℝ} {outs : β → List ℕ}
    (hf : Measurable f) (hprev : Measurable prev) (houts : Measurable outs) (k : ℕ) :
    Measurable fun x : β => stepAt g (f x) (prev x) (outs x) k := by
  -- Express `stepAt g (f x) (prev x) (outs x) k` via a single `foldl` over `outs x`!
  let accStep : β → Option ℝ × Option ℝ → ℕ → Option ℝ × Option ℝ := fun x acc j =>
    let nxt := g acc.1 (f x j)
    (nxt, if k = j then nxt else acc.2)
  -- Actually `stepAt` stops at the FIRST occurrence of `k`; track `(found : Bool, cur : Option ℝ, res : Option ℝ)`.
  let stStep : β → (Bool × Option ℝ × Option ℝ) → ℕ → (Bool × Option ℝ × Option ℝ) := fun x acc j =>
    if acc.1 then acc
    else
      let nxt := g acc.2.1 (f x j)
      if k = j then (true, nxt, nxt) else (false, nxt, acc.2.2)
  have hfold_eq : ∀ (x : β) (xs : List ℕ) (p : Option ℝ),
      (xs.foldl (stStep x) (false, p, none)).2.2 = stepAt g (f x) p xs k := by
    intro x xs
    induction xs with
    | nil => intro p; rfl
    | cons j js ih =>
      intro p
      rw [List.foldl_cons]
      simp only [stStep, Bool.false_eq_true, ↓reduceIte, stepAt]
      by_cases hkj : k = j
      · rw [ite_eq_left hkj, ite_eq_left hkj]
        have hkeep : ∀ (ys : List ℕ) (q : Option ℝ × Option ℝ),
            (ys.foldl (stStep x) (true, q)).2.2 = q.2 := by
          intro ys; induction ys with
          | nil => intro q; rfl
          | cons y ys' ihy =>
            intro q; rw [List.foldl_cons]; simp only [stStep, ↓reduceIte]; exact ihy q
        exact hkeep js (g p (f x j), g p (f x j))
      · rw [ite_eq_right hkj, ite_eq_right hkj]
        exact ih (g p (f x j))
  have heq : (fun x => stepAt g (f x) (prev x) (outs x) k)
      = fun x => ((outs x).foldl (stStep x) (false, prev x, none)).2.2 :=
    funext fun x => (hfold_eq x (outs x) (prev x)).symm
  rw [heq]
  have hstStep_m : Measurable fun p : (β × (Bool × Option ℝ × Option ℝ)) × ℕ => stStep p.1.1 p.1.2 p.2 := by
    have hper_j : ∀ j : ℕ, Measurable fun q : β × (Bool × Option ℝ × Option ℝ) => stStep q.1 q.2 j := fun j => by
      unfold stStep
      have hnxt : Measurable fun q : β × (Bool × Option ℝ × Option ℝ) => g q.2.2.1 (f q.1 j) :=
        hg.comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (((measurable_pi_apply j).comp hf).comp measurable_fst))
      refine Measurable.ite ((measurableSet_singleton true).preimage (measurable_fst.comp measurable_snd))
        measurable_snd ?_
      by_cases hkj : k = j
      · simp only [hkj, ↓reduceIte]
        exact measurable_const.prodMk (hnxt.prodMk hnxt)
      · simp only [hkj, ↓reduceIte]
        exact measurable_const.prodMk (hnxt.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact measurable_from_prod_countable_left hper_j
  exact (measurable_snd.comp measurable_snd).comp
    (RunMeasurable.measurable_list_foldl hstStep_m
      (measurable_const.prodMk (hprev.prodMk measurable_const)) houts)

private theorem measurable_stepLast {β : Type*} [MeasurableSpace β]
    {g : Option ℝ → Option ℝ → Option ℝ} (hg : Measurable (Function.uncurry g))
    {f : β → ℕ → Option ℝ} {prev : β → Option ℝ} {outs : β → List ℕ}
    (hf : Measurable f) (hprev : Measurable prev) (houts : Measurable outs) :
    Measurable fun x : β => stepLast g (f x) (prev x) (outs x) := by
  have heq : (fun x => stepLast g (f x) (prev x) (outs x))
      = fun x => (outs x).foldl (fun p j => g p (f x j)) (prev x) := by
    funext x
    have haux : ∀ (xs : List ℕ) (p : Option ℝ), stepLast g (f x) p xs = xs.foldl (fun p j => g p (f x j)) p := by
      intro xs; induction xs with
      | nil => intro p; rfl
      | cons j js ih => intro p; rw [stepLast, List.foldl_cons, ih]
    exact haux (outs x) (prev x)
  rw [heq]
  have hstep : Measurable fun p : (β × Option ℝ) × ℕ => g p.1.2 (f p.1.1 p.2) :=
    measurable_from_prod_countable_left fun j =>
      hg.comp (measurable_snd.prodMk (((measurable_pi_apply j).comp hf).comp measurable_fst))
  exact RunMeasurable.measurable_list_foldl hstep hprev houts

/-- Wrapping a measurable solution with any measurable stepping rule `g`
preserves `MeasurableSolution`. -/
theorem MeasurableSolution.stepped {σ : Solution H R Msg} (hσ : MeasurableSolution σ)
    {g : Option ℝ → Option ℝ → Option ℝ} (hg : Measurable (Function.uncurry g)) :
    MeasurableSolution (σ.stepped g) := by
  intro h
  have hcarry : Measurable fun l : List (Event H R Msg) => carried σ g h l := by
    unfold carried
    have hstep : Measurable fun p : (List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ)))
        × Event H R Msg => carryStep σ g h p.1.2 p.2 := by
      unfold carryStep
      have hv_new : Measurable fun p : (List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ)))
          × Event H R Msg => p.1.2.1 ++ [p.2] :=
        RunMeasurable.measurable_list_append (measurable_fst.comp (measurable_snd.comp measurable_fst))
          (RunMeasurable.measurable_list_cons measurable_snd measurable_const)
      have hacc2 : Measurable fun p : (List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ)))
          × Event H R Msg => p.1.2.2 :=
        measurable_snd.comp (measurable_snd.comp measurable_fst)
      have hobs : Measurable fun p : (List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ)))
          × Event H R Msg => p.2.observation :=
        measurable_snd.comp ((comap_measurable _).comp measurable_snd)
      have hplays : Measurable fun p : (List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ)))
          × Event H R Msg => (σ h (p.1.2.1 ++ [p.2])).plays :=
        measurable_action_plays.comp ((hσ h).comp hv_new)
      have hupd : Measurable fun p : (List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ)))
          × Event H R Msg =>
          match p.2.observation with
          | .asked r outputs _ =>
              Function.update p.1.2.2 r (stepLast g (σ h (p.1.2.1 ++ [p.2])).plays (p.1.2.2 r) outputs)
          | _ => p.1.2.2 := by
        -- Use `obsEmbed` to branch cleanly on `.asked r outputs _`!
        let askedPart : Observation H R Msg → Option (Fin R × List ℕ)
          | .asked r outs _ => some (r, outs)
          | _ => none
        have hasked_m : Measurable fun p : (List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ)))
            × Event H R Msg => askedPart p.2.observation := by
          have heq : askedPart = (Sum.elim (fun _ => none)
              (Sum.elim (fun q : Fin R × List ℕ × ℝ => some (q.1, q.2.1))
                (fun _ => none))) ∘ RunMeasurable.obsEmbed := by
            funext o; cases o <;> rfl
          rw [heq]
          exact (Measurable.sumElim measurable_const (Measurable.sumElim
            (RunMeasurable.measurable_some.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
            measurable_const)).comp ((comap_measurable _).comp hobs)
        have heq_m : (fun p : (List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ)))
              × Event H R Msg =>
              match p.2.observation with
              | .asked r outputs _ =>
                  Function.update p.1.2.2 r (stepLast g (σ h (p.1.2.1 ++ [p.2])).plays (p.1.2.2 r) outputs)
              | _ => p.1.2.2)
            = fun p => (askedPart p.2.observation).elim p.1.2.2 fun ro =>
                Function.update p.1.2.2 ro.1
                  (stepLast g (σ h (p.1.2.1 ++ [p.2])).plays (p.1.2.2 ro.1) ro.2) := by
          funext p; cases p.2.observation <;> rfl
        rw [heq_m]
        refine RunMeasurable.measurable_option_elim hacc2 ?_ hasked_m
        have hper_r : ∀ r : Fin R, Measurable fun q :
            ((List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ))) × Event H R Msg) × List ℕ =>
            Function.update q.1.1.2.2 r
              (stepLast g (σ h (q.1.1.2.1 ++ [q.1.2])).plays (q.1.1.2.2 r) q.2) := fun r =>
          RunMeasurable.measurable_function_update (hacc2.comp measurable_fst) measurable_const
            (measurable_stepLast hg (hplays.comp measurable_fst)
              ((measurable_pi_apply r).comp (hacc2.comp measurable_fst)) measurable_snd)
        have heval : Measurable fun q :
            (((List (Event H R Msg) × (List (Event H R Msg) × (Fin R → Option ℝ))) × Event H R Msg) × List ℕ) × Fin R =>
            Function.update q.1.1.1.2.2 q.2
              (stepLast g (σ h (q.1.1.1.2.1 ++ [q.1.1.2])).plays (q.1.1.1.2.2 q.2) q.1.2) :=
          measurable_from_prod_countable_left hper_r
        exact heval.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
          (measurable_fst.comp measurable_snd))
      exact hv_new.prodMk hupd
    exact measurable_snd.comp (RunMeasurable.measurable_list_foldl hstep measurable_const measurable_id)
  -- Now prove `Measurable (σ.stepped g h)`.
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceAction, MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.mp ?_
  have hsends : Measurable fun l : List (Event H R Msg) => (σ.stepped g h l).sends := by
    have heq : (fun l : List (Event H R Msg) => (σ.stepped g h l).sends) = fun l => (σ h l).sends := by
      funext l; unfold Solution.stepped; cases l.getLast? with
      | none => rfl
      | some e => cases e with | mk _ obs => cases obs <;> rfl
    rw [heq]
    exact measurable_action_sends.comp (hσ h)
  have htimers : Measurable fun l : List (Event H R Msg) => (σ.stepped g h l).timers := by
    have heq : (fun l : List (Event H R Msg) => (σ.stepped g h l).timers) = fun l => (σ h l).timers := by
      funext l; unfold Solution.stepped; cases l.getLast? with
      | none => rfl
      | some e => cases e with | mk _ obs => cases obs <;> rfl
    rw [heq]
    exact measurable_action_timers.comp (hσ h)
  have hplays : Measurable fun l : List (Event H R Msg) => (σ.stepped g h l).plays := by
    refine measurable_pi_iff.mpr fun k => ?_
    -- `σ.stepped g h l` inspects `l.getLast?` and `l.dropLast`!
    have hgetLast : Measurable fun l : List (Event H R Msg) => l.getLast? := by
      have heq : (fun l : List (Event H R Msg) => l.getLast?)
          = fun l => if l.length = 0 then none else l[l.length - 1]? := by
        funext l
        cases l with
        | nil => simp
        | cons a as =>
          simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            List.getLast?_eq_getElem?]
      rw [heq]
      exact Measurable.ite
        ((measurableSet_singleton 0).preimage (RunMeasurable.measurable_list_length measurable_id))
        measurable_const
        (RunMeasurable.measurable_list_getElem? measurable_id
          ((RunMeasurable.measurable_list_length measurable_id).sub measurable_const))
    have hdropLast : Measurable fun l : List (Event H R Msg) => l.dropLast := by
      rw [RunMeasurable.measurable_list_iff]
      refine ⟨?_, fun j => ?_⟩
      · have heq : (fun l : List (Event H R Msg) => l.dropLast.length) = fun l => l.length - 1 :=
          funext fun l => List.length_dropLast
        rw [heq]
        exact (RunMeasurable.measurable_list_length measurable_id).sub measurable_const
      · have heq : (fun l : List (Event H R Msg) => l.dropLast[j]?)
            = fun l => if j < l.length - 1 then l[j]? else none := by
          funext l
          by_cases hj : j < l.length - 1
          · rw [ite_eq_left hj, List.getElem?_eq_getElem (by rw [List.length_dropLast]; exact hj),
              List.getElem?_eq_getElem (by omega), List.getElem_dropLast]
          · rw [ite_eq_right hj, List.getElem?_eq_none (by rw [List.length_dropLast]; omega)]
        rw [heq]
        exact Measurable.ite
          (measurableSet_lt measurable_const ((RunMeasurable.measurable_list_length measurable_id).sub measurable_const))
          (RunMeasurable.measurable_list_getElem?_const measurable_id j) measurable_const
    let lastAsked : List (Event H R Msg) → Option (Fin R × List ℕ) := fun l =>
      match l.getLast? with
      | some ⟨_, .asked r outs _⟩ => some (r, outs)
      | _ => none
    have hlastAsked : Measurable lastAsked := by
      have heq : lastAsked = fun l => (l.getLast?).elim none fun e =>
          (Sum.elim (fun _ => none)
            (Sum.elim (fun q : Fin R × List ℕ × ℝ => some (q.1, q.2.1))
              (fun _ => none))) (RunMeasurable.obsEmbed e.observation) := by
        funext l
        cases hgl : l.getLast? with
        | none => simp [lastAsked, hgl]
        | some e => cases e with | mk _ obs => cases obs <;> simp [lastAsked, hgl, RunMeasurable.obsEmbed]
      rw [heq]
      refine RunMeasurable.measurable_option_elim measurable_const ?_ hgetLast
      exact (Measurable.sumElim measurable_const (Measurable.sumElim
        (RunMeasurable.measurable_some.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
        measurable_const)).comp ((comap_measurable _).comp (measurable_snd.comp ((comap_measurable _).comp measurable_snd)))
    have heq_p : (fun l : List (Event H R Msg) => (σ.stepped g h l).plays k)
        = fun l => (lastAsked l).elim ((σ h l).plays k) fun ro =>
            stepAt g (σ h l).plays (carried σ g h l.dropLast ro.1) ro.2 k := by
      funext l
      unfold Solution.stepped lastAsked
      cases l.getLast? with
      | none => rfl
      | some e =>
        cases e with
        | mk c obs =>
          cases obs <;> rfl
    rw [heq_p]
    refine RunMeasurable.measurable_option_elim
      ((measurable_pi_apply k).comp (measurable_action_plays.comp (hσ h))) ?_ hlastAsked
    have hper_r : ∀ r : Fin R, Measurable fun q : List (Event H R Msg) × List ℕ =>
        stepAt g (σ h q.1).plays (carried σ g h q.1.dropLast r) q.2 k := fun r =>
      measurable_stepAt hg (measurable_action_plays.comp ((hσ h).comp measurable_fst))
        ((measurable_pi_apply r).comp (hcarry.comp (hdropLast.comp measurable_fst))) measurable_snd k
    have heval : Measurable fun q : (List (Event H R Msg) × List ℕ) × Fin R =>
        stepAt g (σ h q.1.1).plays (carried σ g h q.1.1.dropLast q.2) q.1.2 k :=
      measurable_from_prod_countable_left hper_r
    exact heval.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd))
  exact hsends.prodMk (htimers.prodMk hplays)

/-- `Spec.followStep u J` is measurable on `Option ℝ × Option ℝ`. -/
theorem measurable_followStep (u J : ℝ) :
    Measurable (Function.uncurry (followStep u J)) := by
  have heq : Function.uncurry (followStep u J)
      = fun p : Option ℝ × Option ℝ =>
          p.2.elim none fun x =>
            p.1.elim (some x) fun y =>
              if |x - y - 1| ≤ u then some x
              else if |x - y - 1| ≤ J then some (y + 1 + if y + 1 < x then u else -u)
              else some x := by
    funext ⟨o1, o2⟩
    cases o1 <;> cases o2 <;> rfl
  rw [heq]
  refine RunMeasurable.measurable_option_elim measurable_const ?_ measurable_snd
  refine RunMeasurable.measurable_option_elim (RunMeasurable.measurable_some.comp measurable_snd) ?_
    (measurable_fst.comp measurable_fst)
  have hx : Measurable fun q : ((Option ℝ × Option ℝ) × ℝ) × ℝ => q.1.2 :=
    measurable_snd.comp measurable_fst
  have hy : Measurable fun q : ((Option ℝ × Option ℝ) × ℝ) × ℝ => q.2 :=
    measurable_snd
  have hdiff : Measurable fun q : ((Option ℝ × Option ℝ) × ℝ) × ℝ => q.1.2 - q.2 - 1 :=
    (hx.sub hy).sub measurable_const
  exact Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hdiff) measurable_const)
    (RunMeasurable.measurable_some.comp hx)
    (Measurable.ite
      (measurableSet_le (continuous_abs.measurable.comp hdiff) measurable_const)
      (RunMeasurable.measurable_some.comp
        ((hy.add measurable_const).add
          (Measurable.ite (measurableSet_lt (hy.add measurable_const) hx)
            measurable_const measurable_const)))
      (RunMeasurable.measurable_some.comp hx))

/-- Wrapping any measurable solution in `Spec.Solution.followed u J` preserves
`MeasurableSolution`. -/
theorem MeasurableSolution.followed {σ : Solution H R Msg} (hσ : MeasurableSolution σ) (u J : ℝ) :
    MeasurableSolution (σ.followed u J) :=
  hσ.stepped (measurable_followStep u J)

end SteppedMeasurable

end MeasurableRun

end Unisono.Spec.StreamingWorld

