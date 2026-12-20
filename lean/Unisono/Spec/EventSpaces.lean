/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Solution
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public noncomputable section

namespace Unisono.Spec.Streaming

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace RunMeasurable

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

section ListComb

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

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

end Unisono.Spec.Streaming
