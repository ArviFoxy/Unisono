/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Solutions.Adaptive.AlgorithmInvariants
public import Unisono.Spec.Models.StreamingCodedMeasurable

/-!
# Measurability and `CodedCompared` membership of the adaptive streaming algorithm

Equips the message, event, action, and state types of `Unisono.Solutions.Adaptive.Algorithm` over
`ℝ` with standard Borel `MeasurableSpace` instances, proves Borel measurability of every component
of `stepHost` and `adaptiveCodedSolution`, and proves `CodedCompared` directly for
`adaptiveCodedSolutionOfTold`.

## Main results

* **Measurable spaces:** Borel `MeasurableSpace` instances on `Lane`, `EdgeEst ℝ`, `SyncInfo R ℝ`,
  `SpeakerStats` (countable & discrete), `Msg H R ℝ` (`Msg.embed`, `Msg.embed_injective`),
  `EdgeObs ℝ`, `Obs H R ℝ`, `HostEvent H R ℝ`, `HostAction H R ℝ`, `HostState H R ℝ`, and
  `Outcome H R ℝ`.
* **Component measurability:** Borel measurability of `sortList`, `medianOf`, `deviceOrigin`,
  `deviceOrigin?`, `selectMinRtt`, `edgeEstOf`, `peerEdge`, `freshEdges`, `edgeLookup`, `setEdge`,
  `exactGraphBlue`, `blueSolve`, `bucketIdx`, `SpeakerStats.recordRecovered`, `chooseEpochLevels`,
  `syncFor`, `applySync`, `offsetFromSender`, `nextTimer`, `candPlayable`, `ageBounded`,
  `playSample`, `playBlock`, `gateSends`, `stepHanded`, `stepAsked`, `receivePong`, `receiveAudio`,
  `receiveFeedback`, `stepReceived`, `stepTimer`, and `stepHost`.
* **Coded solution measurability & comparison class:** `adaptiveCodedSolution_codedMeasurable` and
  `adaptiveCodedSolutionOfTold_codedMeasurable` establish `CodedMeasurableSolution`, yielding cost,
  playback, and joint finite-horizon accrued-cost measurability
  (`adaptiveCodedSolutionOfTold_accruedCost_measurable_joint`), and
  `adaptiveCodedSolutionOfTold_codedCompared` establishes `CodedCompared`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 Unisono.Solutions.Optimal.ExactLaplacian
open MeasureTheory
open scoped Unisono.Spec.StreamingWorld.RunMeasurable ENNReal

/-! ## Section 1 — Standard Borel measurable spaces -/

/-- `Lane` is countable (six constructors). -/
instance instCountableLane : Countable Lane := by
  refine Function.Injective.countable (β := Fin 6)
    (f := fun l => match l with
      | .ping => 0 | .pong => 1 | .report => 2
      | .timerFeedback => 3 | .audioFresh => 4 | .audioRetx => 5) ?_
  intro a b h; cases a <;> cases b <;> simp_all

/-- Discrete `MeasurableSpace` on `Lane`. -/
instance instMeasurableSpaceLane : MeasurableSpace Lane := ⊤

/-- Every subset of `Lane` is measurable. -/
instance instDiscreteMeasurableSpaceLane : DiscreteMeasurableSpace Lane := ⟨fun _ => trivial⟩

/-- Product embedding of `EdgeEst ℝ`. -/
def edgeEstEmbed (e : EdgeEst ℝ) : ℝ × ℝ × ℝ × ℝ := (e.off, e.slope, e.refTime, e.minRtt)

/-- Standard Borel `MeasurableSpace` on `EdgeEst ℝ`. -/
instance instMeasurableSpaceEdgeEst : MeasurableSpace (EdgeEst ℝ) :=
  MeasurableSpace.comap edgeEstEmbed inferInstance

/-- Product embedding of `SyncInfo R ℝ`. -/
def syncInfoEmbed {R : ℕ} (s : SyncInfo R ℝ) : ℝ × ℝ × ℝ × List (Fin R × ℝ) × ℕ × Bool :=
  (s.off, s.slope, s.refTime, s.levels, s.epochId, s.ready)

/-- Standard Borel `MeasurableSpace` on `SyncInfo R ℝ`. -/
instance instMeasurableSpaceSyncInfo {R : ℕ} : MeasurableSpace (SyncInfo R ℝ) :=
  MeasurableSpace.comap syncInfoEmbed inferInstance

/-- `SpeakerStats` is countable (integer bucket counts, unrecovered count, and total). -/
instance instCountableSpeakerStats : Countable SpeakerStats := by
  refine Function.Injective.countable (β := List ℕ × ℕ × ℕ)
    (f := fun s => (s.counts, s.unrecovered, s.total)) ?_
  intro ⟨c1, u1, t1⟩ ⟨c2, u2, t2⟩ h; simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- Discrete `MeasurableSpace` on `SpeakerStats`. -/
instance instMeasurableSpaceSpeakerStats : MeasurableSpace SpeakerStats := ⊤

/-- Every subset of `SpeakerStats` is measurable. -/
instance instDiscreteMeasurableSpaceSpeakerStats : DiscreteMeasurableSpace SpeakerStats :=
  ⟨fun _ => trivial⟩

/-- Sum-of-products code type for `Msg H R K`. -/
abbrev MsgCode (H : Type) (R : ℕ) (K : Type) : Type :=
  K ⊕ (K × K × K) ⊕ (H × EdgeEst K) ⊕ SyncInfo R K
    ⊕ (ℕ × ℕ × K × K × Bool × SyncInfo R K) ⊕ (ℕ × List ℕ × List (Fin R × SpeakerStats))

/-- Injective encoding of `Msg H R K` into `MsgCode H R K`. -/
def Msg.embed {H : Type} {R : ℕ} {K : Type} : Msg H R K → MsgCode H R K
  | .ping t1 => Sum.inl t1
  | .pong t1 t2 t3 => Sum.inr (Sum.inl (t1, t2, t3))
  | .edgeReport peer est => Sum.inr (Sum.inr (Sum.inl (peer, est)))
  | .sync info => Sum.inr (Sum.inr (Sum.inr (Sum.inl info)))
  | .audio seq first capRead targetLat fresh info =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (seq, first, capRead, targetLat, fresh, info)))))
  | .feedback epochId missing stats =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (epochId, missing, stats)))))

/-- `Msg.embed` is injective. -/
theorem Msg.embed_injective {H : Type} {R : ℕ} {K : Type} :
    Function.Injective (Msg.embed (H := H) (R := R) (K := K)) := by
  intro a b h; cases a <;> cases b <;> simp_all [Msg.embed]

/-- Standard Borel `MeasurableSpace` on `Msg H R ℝ`. -/
instance instMeasurableSpaceMsg {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (Msg H R ℝ) :=
  MeasurableSpace.comap Msg.embed inferInstance

/-- Product embedding of `EdgeObs ℝ`. -/
def edgeObsEmbed (x : EdgeObs ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x.sendTime, x.replyRecvTime, x.replySendTime, x.recvTime)

/-- Scoped Borel `MeasurableSpace` on `EdgeObs ℝ`. -/
scoped instance instMeasurableSpaceEdgeObs : MeasurableSpace (EdgeObs ℝ) :=
  MeasurableSpace.comap edgeObsEmbed inferInstance

/-- Sum-of-products code type for `Obs H R K`. -/
abbrev ObsCode (H : Type) (R : ℕ) (K : Type) : Type :=
  (List (ℕ × K) × K) ⊕ (Fin R × List ℕ × K) ⊕ (H × Msg H R K × List ℕ × K) ⊕ Unit

/-- Injective encoding of `Obs H R K` into `ObsCode H R K`. -/
def obsEmbed {H : Type} {R : ℕ} {K : Type} : Obs H R K → ObsCode H R K
  | .handed frames reported => Sum.inl (frames, reported)
  | .asked r outputs reported => Sum.inr (Sum.inl (r, outputs, reported))
  | .received origin contents brought stamp =>
      Sum.inr (Sum.inr (Sum.inl (origin, contents, brought, stamp)))
  | .timer => Sum.inr (Sum.inr (Sum.inr ()))

/-- Standard Borel `MeasurableSpace` on `Obs H R ℝ`. -/
instance instMeasurableSpaceObs {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (Obs H R ℝ) :=
  MeasurableSpace.comap obsEmbed inferInstance

/-- Standard Borel `MeasurableSpace` on `HostEvent H R ℝ`. -/
instance instMeasurableSpaceHostEvent {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (HostEvent H R ℝ) :=
  MeasurableSpace.comap (fun e : HostEvent H R ℝ => (e.reading, e.obs)) inferInstance

/-- Standard Borel `MeasurableSpace` on `HostAction H R ℝ`. -/
instance instMeasurableSpaceHostAction {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (HostAction H R ℝ) :=
  MeasurableSpace.comap (fun a : HostAction H R ℝ => (a.sends, a.timers, a.plays)) inferInstance

/-- Product Borel `MeasurableSpace` on `HostState H R ℝ`, generated by its ten field groups. -/
instance instMeasurableSpaceHostState {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (HostState H R ℝ) :=
  MeasurableSpace.comap (fun s : HostState H R ℝ => (s.log, s.ticking, s.probes, s.edges))
      inferInstance
  ⊔ MeasurableSpace.comap (fun s : HostState H R ℝ => (s.blue, s.blueRef, s.sync, s.ready))
      inferInstance
  ⊔ MeasurableSpace.comap
      (fun s : HostState H R ℝ =>
        (s.capRing, s.capCount, s.lastCapOrigin, s.outRing, s.outCount, s.lastSpkOrigin))
      inferInstance
  ⊔ MeasurableSpace.comap (fun s : HostState H R ℝ => (s.cache, s.held))
      inferInstance
  ⊔ MeasurableSpace.comap
      (fun s : HostState H R ℝ => (s.capRef, s.rxMax, s.rxSeen, s.missing)) inferInstance
  ⊔ MeasurableSpace.comap
      (fun s : HostState H R ℝ => (s.epochId, s.epochStart, s.epochStats)) inferInstance
  ⊔ MeasurableSpace.comap (fun s : HostState H R ℝ => (s.levels, s.lastPlayed, s.lqr))
      inferInstance
  ⊔ MeasurableSpace.comap (fun s : HostState H R ℝ => s.lastRetx) inferInstance
  ⊔ MeasurableSpace.comap (fun s : HostState H R ℝ => s.needTop) inferInstance
  ⊔ MeasurableSpace.comap (fun s : HostState H R ℝ => s.epochCap) inferInstance
  ⊔ MeasurableSpace.comap (fun s : HostState H R ℝ => s.pend) inferInstance

/-- Standard Borel `MeasurableSpace` on `Outcome H R ℝ`. -/
instance instMeasurableSpaceOutcome {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (Outcome H R ℝ) :=
  MeasurableSpace.comap (fun o : Outcome H R ℝ => (o.state, o.ctrl, o.audio, o.plays))
    inferInstance

/-! ## Section 2 — Private measurability combinators & projections -/

section Combinators

open Unisono.Spec.StreamingWorld.RunMeasurable

private local instance instDiscreteMeasurableSpaceListOfCountable {α : Type*} [Countable α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] : DiscreteMeasurableSpace (List α) := by
  refine ⟨fun s => ?_⟩
  have hsing : ∀ l : List α, MeasurableSet ({l} : Set (List α)) := fun l => by
    rw [show ({l} : Set (List α)) = ⋂ k : ℕ, (fun l' : List α => l'[k]?) ⁻¹' {l[k]?} by
      ext l'; simp [List.ext_getElem?_iff]]
    exact MeasurableSet.iInter fun k =>
      (measurableSet_singleton (l[k]?)).preimage (measurable_list_getElem?_const measurable_id k)
  rw [show s = ⋃ l ∈ s, ({l} : Set (List α)) by ext l; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun l _ => hsing l

section GenericComb

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private theorem measurable_of_comap {α' γ' : Type*} {e : α' → γ'} [mγ : MeasurableSpace γ']
    {f : β → α'} (hf : Measurable fun x => e (f x)) :
    @Measurable β α' _ (MeasurableSpace.comap e mγ) f := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]; exact hf

private theorem measurable_prod_sumElim {α₁ α₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] {g₁ : β → α₁ → γ} {g₂ : β → α₂ → γ}
    (h₁ : Measurable (Function.uncurry g₁)) (h₂ : Measurable (Function.uncurry g₂)) :
    Measurable (Function.uncurry fun x : β => fun s : α₁ ⊕ α₂ => Sum.elim (g₁ x) (g₂ x) s) := by
  rw [show (Function.uncurry fun x : β => fun s : α₁ ⊕ α₂ => Sum.elim (g₁ x) (g₂ x) s)
      = (Sum.elim (Function.uncurry g₁) (Function.uncurry g₂))
        ∘ (MeasurableEquiv.prodSumDistrib β α₁ α₂) by funext ⟨x, s⟩; cases s <;> rfl]
  exact (h₁.sumElim h₂).comp (MeasurableEquiv.prodSumDistrib β α₁ α₂).measurable

private theorem measurableSet_eq_countable [Countable α] [DiscreteMeasurableSpace α]
    {f g : β → α} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have hdiag : MeasurableSet {p : α × α | p.1 = p.2} := by
    rw [show {p : α × α | p.1 = p.2} = ⋃ a : α, ({a} : Set α) ×ˢ ({a} : Set α) by
      ext ⟨x, y⟩; simp [eq_comm]]
    exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (measurableSet_singleton a)
  exact hdiag.preimage (hf.prodMk hg)

private theorem measurable_decide {p : β → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : Measurable fun x => decide (p x) := by
  rw [show (fun x => decide (p x)) = fun x => if p x then true else false by
    funext x; by_cases hx : p x <;> simp [hx]]
  exact Measurable.ite hp measurable_const measurable_const
private theorem measurable_cond {p : β → Bool} {f g : β → α}
    (hp : Measurable p) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => if p x then f x else g x :=
  Measurable.ite ((measurableSet_singleton true).preimage hp) hf hg
private theorem measurable_natCast {f : β → ℕ} (hf : Measurable f) :
    Measurable fun x => (f x : ℝ) :=
  (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hf
private theorem measurable_pi_eval {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {f : β → ι → α} {i : β → ι}
    (hf : Measurable f) (hi : Measurable i) : Measurable fun x => f x (i x) :=
  (measurable_from_prod_countable_left (f := fun p : (ι → α) × ι => p.1 p.2)
    fun j => measurable_pi_apply j).comp (hf.prodMk hi)

private theorem measurable_option_bind {g : β → α → Option γ} {f : β → Option α}
    (hg : Measurable (Function.uncurry g)) (hf : Measurable f) :
    Measurable fun x => (f x).bind (g x) := by
  rw [show (fun x => (f x).bind (g x)) = fun x => (f x).elim none (g x) by
    funext x; cases f x <;> rfl]
  exact measurable_option_elim measurable_const hg hf
private theorem measurable_option_all {q : β → α → Bool} {f : β → Option α}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable f) :
    Measurable fun x => (f x).all (q x) := by
  rw [show (fun x => (f x).all (q x)) = fun x => (f x).elim true (q x) by
    funext x; cases f x <;> rfl]
  exact measurable_option_elim measurable_const hq hf
private theorem measurable_option_toList {f : β → Option α} (hf : Measurable f) :
    Measurable fun x => (f x).toList := by
  rw [show (fun x => (f x).toList) = fun x => (f x).elim [] (fun a => [a]) by
    funext x; cases f x <;> rfl]
  exact measurable_option_elim measurable_const
    (measurable_list_cons measurable_snd measurable_const) hf
private theorem measurable_option_or {f g : β → Option α}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => (f x).or (g x) := by
  rw [show (fun x => (f x).or (g x)) = fun x => (f x).elim (g x) some by
    funext x; cases f x <;> rfl]
  exact measurable_option_elim hg (measurable_some.comp measurable_snd) hf

private theorem measurable_list_drop {l : β → List α} {n : β → ℕ}
    (hl : Measurable l) (hn : Measurable n) : Measurable fun x => (l x).drop (n x) := by
  rw [measurable_list_iff]
  refine ⟨?_, fun k => ?_⟩
  · rw [show (fun x => ((l x).drop (n x)).length) = fun x => (l x).length - n x from
      funext fun _ => List.length_drop]; exact (measurable_list_length hl).sub hn
  · rw [show (fun x => ((l x).drop (n x))[k]?) = fun x => (l x)[n x + k]? from
      funext fun _ => List.getElem?_drop]
    exact measurable_list_getElem? hl (hn.add measurable_const)
private theorem measurable_list_head? {l : β → List α} (hl : Measurable l) :
    Measurable fun x => (l x).head? := by
  rw [show (fun x => (l x).head?) = fun x => (l x)[0]? from funext fun _ => List.head?_eq_getElem?]
  exact measurable_list_getElem?_const hl 0
private theorem measurable_list_isEmpty {l : β → List α} (hl : Measurable l) :
    Measurable fun x => (l x).isEmpty := by
  rw [show (fun x => (l x).isEmpty) = fun x => decide ((l x).length = 0) by
    funext x; cases l x <;> simp]
  exact (Measurable.of_discrete (f := fun n : ℕ => decide (n = 0))).comp (measurable_list_length hl)
private theorem measurable_list_getD {l : β → List α} {i : β → ℕ} {d : β → α}
    (hl : Measurable l) (hi : Measurable i) (hd : Measurable d) :
    Measurable fun x => (l x).getD (i x) (d x) := by
  rw [show (fun x => (l x).getD (i x) (d x)) = fun x => ((l x)[i x]?).getD (d x) from
    funext fun _ => List.getD_eq_getElem?_getD]
  exact measurable_option_getD hd (measurable_list_getElem? hl hi)

private theorem measurable_list_reverse {l : β → List α} (hl : Measurable l) :
    Measurable fun x => (l x).reverse := by
  rw [show (fun x => (l x).reverse) = fun x => (l x).foldl (fun acc a => a :: acc) [] by
    funext x
    have haux : ∀ (xs acc : List α), xs.foldl (fun acc a => a :: acc) acc = xs.reverse ++ acc := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons a tl ih =>
          intro acc; rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc]; rfl
    simp [haux (l x) []]]
  exact measurable_list_foldl
    (measurable_list_cons measurable_snd (measurable_snd.comp measurable_fst)) measurable_const hl

private theorem measurable_list_filter {q : β → α → Bool} {l : β → List α}
    (hq : Measurable (Function.uncurry q)) (hl : Measurable l) :
    Measurable fun x => (l x).filter (q x) := by
  rw [show (fun x => (l x).filter (q x))
      = fun x => (l x).filterMap (fun a => if q x a then some a else none) by
    funext x; induction l x with
    | nil => rfl
    | cons a tl ih => simp only [List.filter_cons, List.filterMap_cons]; cases q x a <;> simp [ih]]
  exact measurable_list_filterMap (measurable_cond hq (measurable_some.comp measurable_snd)
    measurable_const) hl

private theorem measurable_list_find? {q : β → α → Bool} {l : β → List α}
    (hq : Measurable (Function.uncurry q)) (hl : Measurable l) :
    Measurable fun x => (l x).find? (q x) := by
  rw [show (fun x => (l x).find? (q x))
      = fun x => (l x).foldl (fun acc a => acc.elim (if q x a then some a else none) some) none by
    funext x
    have hsome : ∀ (xs : List α) (y : α),
        xs.foldl (fun acc a => acc.elim (if q x a then some a else none) some) (some y) = some y :=
      fun xs => by induction xs with
        | nil => intro _; rfl
        | cons a tl ih => intro y; rw [List.foldl_cons]; exact ih y
    induction l x with
    | nil => rfl
    | cons a tl ih =>
        rw [List.find?_cons, List.foldl_cons]
        cases hqa : q x a with | true => simp [hsome] | false => simpa using ih]
  refine measurable_list_foldl ?_ measurable_const hl
  exact measurable_option_elim
    (measurable_cond (hq.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurable_some.comp measurable_snd) measurable_const)
    (measurable_some.comp measurable_snd) (measurable_snd.comp measurable_fst)

private theorem measurable_list_any {q : β → α → Bool} {l : β → List α}
    (hq : Measurable (Function.uncurry q)) (hl : Measurable l) :
    Measurable fun x => (l x).any (q x) := by
  rw [show (fun x => (l x).any (q x)) = fun x => ((l x).find? (q x)).isSome by
    funext x; induction l x with
    | nil => rfl
    | cons a tl ih => rw [List.any_cons, List.find?_cons]; cases q x a <;> simp [ih]]
  exact measurable_option_isSome (measurable_list_find? hq hl)

private theorem measurable_map_of {g : α → γ} {l : β → List α}
    (hg : Measurable g) (hl : Measurable l) : Measurable fun x => (l x).map g :=
  measurable_list_map (g := fun _ => g) (hg.comp measurable_snd) hl
private theorem measurable_filter_of {q : α → Bool} {l : β → List α}
    (hq : Measurable q) (hl : Measurable l) : Measurable fun x => (l x).filter q :=
  measurable_list_filter (q := fun _ => q) (hq.comp measurable_snd) hl
private theorem measurable_find?_of {q : α → Bool} {l : β → List α}
    (hq : Measurable q) (hl : Measurable l) : Measurable fun x => (l x).find? q :=
  measurable_list_find? (q := fun _ => q) (hq.comp measurable_snd) hl

private theorem measurable_const_list_map {ι : Type*} (l : List ι) {g : β → ι → γ}
    (hg : ∀ a, Measurable fun x => g x a) : Measurable fun x => l.map (g x) := by
  induction l with
  | nil => exact measurable_const
  | cons a tl ih => simpa only [List.map_cons] using measurable_list_cons (hg a) ih
private theorem measurable_const_list_filterMap {ι : Type*} (l : List ι) {g : β → ι → Option γ}
    (hg : ∀ a, Measurable fun x => g x a) : Measurable fun x => l.filterMap (g x) := by
  induction l with
  | nil => exact measurable_const
  | cons a tl ih =>
      rw [show (fun x => (a :: tl).filterMap (g x))
          = fun x => (g x a).elim (tl.filterMap (g x)) (fun c => c :: tl.filterMap (g x)) by
        funext x; cases h : g x a <;> simp [h]]
      exact measurable_option_elim ih
        (measurable_list_cons measurable_snd (ih.comp measurable_fst)) (hg a)
private theorem measurable_const_list_flatMap {ι : Type*} (l : List ι) {g : β → ι → List γ}
    (hg : ∀ a, Measurable fun x => g x a) : Measurable fun x => l.flatMap (g x) := by
  induction l with
  | nil => exact measurable_const
  | cons a tl ih => simpa only [List.flatMap_cons] using measurable_list_append (hg a) ih
private theorem measurable_const_list_foldl {ι : Type*} (l : List ι)
    {step : β → γ → ι → γ} {init : β → γ}
    (hstep : ∀ a, Measurable fun p : β × γ => step p.1 p.2 a) (hinit : Measurable init) :
    Measurable fun x => l.foldl (step x) (init x) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
      have h1 : Measurable fun x => step x (init x) a :=
        (hstep a).comp (measurable_id.prodMk hinit)
      simpa only [List.foldl_cons] using ih h1

private theorem measurable_list_argmin {f : α → ℝ} (hf : Measurable f)
    {l : β → List α} (hl : Measurable l) : Measurable fun x => (l x).argmin f := by
  unfold List.argmin
  refine measurable_list_foldl ?_ measurable_const hl
  rw [show (fun p : (β × Option α) × α => List.argAux (fun b c => f b < f c) p.1.2 p.2)
      = fun p => p.1.2.elim (some p.2) fun c => if f p.2 < f c then some p.2 else some c by
    funext ⟨⟨_, a⟩, b⟩; cases a <;> rfl]
  refine measurable_option_elim (measurable_some.comp measurable_snd) ?_
    (measurable_snd.comp measurable_fst)
  exact Measurable.ite (measurableSet_lt (hf.comp (measurable_snd.comp measurable_fst))
    (hf.comp measurable_snd)) (measurable_some.comp (measurable_snd.comp measurable_fst))
    (measurable_some.comp measurable_snd)

private theorem measurable_argminFin {n : ℕ} {f : β → Fin (n + 1) → ℝ}
    (hf : ∀ j, Measurable fun x => f x j) : Measurable fun x => argminFin (f x) := by
  unfold argminFin
  refine measurable_const_list_foldl (List.finRange (n + 1)) (fun j => ?_) measurable_const
  unfold minStep
  have hfi : Measurable fun p : β × Fin (n + 1) => f p.1 p.2 :=
    measurable_pi_eval ((measurable_pi_iff.mpr hf).comp measurable_fst) measurable_snd
  exact Measurable.ite (measurableSet_lt ((hf j).comp measurable_fst) hfi)
    measurable_const measurable_snd

private theorem measurable_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {g : β → ι → ℝ} (hg : ∀ j ∈ s, Measurable fun x => g x j) :
    Measurable fun x => s.inf' hs (g x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
      rw [show (fun x => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (g x))
          = fun x => min (g x a) (t.inf' ht (g x)) from funext fun x => Finset.inf'_cons ht (g x)]
      exact (hg a (Finset.mem_cons_self a t)).min
        (ih fun j hj => hg j (Finset.mem_cons.mpr (Or.inr hj)))

private theorem measurable_pushBounded {α' : Type} [MeasurableSpace α'] (cap : ℕ)
    {a : β → α'} {l : β → List α'} (ha : Measurable a) (hl : Measurable l) :
    Measurable fun x => pushBounded cap (a x) (l x) :=
  measurable_list_drop (measurable_list_append hl (measurable_list_cons ha measurable_const))
    (((measurable_list_length hl).add measurable_const).sub measurable_const)

end GenericComb

/-! ### Structure constructors, projections, and case eliminators -/

section StructProj

variable {H : Type} {R : ℕ} {β γ : Type*} [MeasurableSpace H] [MeasurableSpace β]
  [MeasurableSpace γ]

private theorem ee_mk {o s r m : β → ℝ} (ho : Measurable o) (hs : Measurable s)
    (hr : Measurable r) (hm : Measurable m) :
    Measurable fun x => (⟨o x, s x, r x, m x⟩ : EdgeEst ℝ) :=
  measurable_of_comap (ho.prodMk (hs.prodMk (hr.prodMk hm)))
private theorem ee_off : Measurable (EdgeEst.off (K := ℝ)) := (comap_measurable _).fst
private theorem ee_slope : Measurable (EdgeEst.slope (K := ℝ)) := (comap_measurable _).snd.fst
private theorem ee_ref : Measurable (EdgeEst.refTime (K := ℝ)) := (comap_measurable _).snd.snd.fst
private theorem ee_rtt : Measurable (EdgeEst.minRtt (K := ℝ)) := (comap_measurable _).snd.snd.snd
private theorem ee_offsetAt : Measurable (Function.uncurry (EdgeEst.offsetAt (K := ℝ))) :=
  (ee_off.comp measurable_fst).add
    ((ee_slope.comp measurable_fst).mul (measurable_snd.sub (ee_ref.comp measurable_fst)))
private theorem ee_reverse : Measurable (EdgeEst.reverse (K := ℝ)) :=
  ee_mk ee_off.neg ee_slope.neg ee_ref ee_rtt

private theorem si_mk {o s r : β → ℝ} {ls : β → List (Fin R × ℝ)} {ep : β → ℕ} {rd : β → Bool}
    (ho : Measurable o) (hs : Measurable s) (hr : Measurable r)
    (hls : Measurable ls) (hep : Measurable ep) (hrd : Measurable rd) :
    Measurable fun x => (⟨o x, s x, r x, ls x, ep x, rd x⟩ : SyncInfo R ℝ) :=
  measurable_of_comap (ho.prodMk (hs.prodMk (hr.prodMk (hls.prodMk (hep.prodMk hrd)))))
private theorem si_off : Measurable (SyncInfo.off (R := R) (K := ℝ)) := (comap_measurable _).fst
private theorem si_slope : Measurable (SyncInfo.slope (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.fst
private theorem si_ref : Measurable (SyncInfo.refTime (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.fst
private theorem si_levels : Measurable (SyncInfo.levels (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd.fst
private theorem si_epochId : Measurable (SyncInfo.epochId (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd.snd.fst
private theorem si_ready : Measurable (SyncInfo.ready (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd.snd.snd

private theorem msg_ping {t1 : β → ℝ} (ht1 : Measurable t1) :
    Measurable fun x => (Msg.ping (t1 x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inl.comp ht1)
private theorem msg_pong {t1 t2 t3 : β → ℝ}
    (h1 : Measurable t1) (h2 : Measurable t2) (h3 : Measurable t3) :
    Measurable fun x => (Msg.pong (t1 x) (t2 x) (t3 x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inr.comp (measurable_inl.comp (h1.prodMk (h2.prodMk h3))))
private theorem msg_edgeReport {peer : β → H} {e : β → EdgeEst ℝ}
    (hp : Measurable peer) (he : Measurable e) :
    Measurable fun x => (Msg.edgeReport (peer x) (e x) : Msg H R ℝ) :=
  measurable_of_comap
    (measurable_inr.comp (measurable_inr.comp (measurable_inl.comp (hp.prodMk he))))
private theorem msg_sync {info : β → SyncInfo R ℝ} (hi : Measurable info) :
    Measurable fun x => (Msg.sync (info x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
    (measurable_inl.comp hi))))
private theorem msg_audio {seq first : β → ℕ} {cap tgt : β → ℝ}
    {fresh : β → Bool} {info : β → SyncInfo R ℝ}
    (h1 : Measurable seq) (h2 : Measurable first) (h3 : Measurable cap)
    (h4 : Measurable tgt) (h5 : Measurable fresh) (h6 : Measurable info) :
    Measurable fun x =>
      (Msg.audio (seq x) (first x) (cap x) (tgt x) (fresh x) (info x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
    (measurable_inr.comp (measurable_inl.comp
      (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk h6))))))))))
private theorem msg_feedback {ep : β → ℕ} {miss : β → List ℕ}
    {stats : β → List (Fin R × SpeakerStats)}
    (hep : Measurable ep) (hm : Measurable miss) (hs : Measurable stats) :
    Measurable fun x => (Msg.feedback (ep x) (miss x) (stats x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
    (measurable_inr.comp (measurable_inr.comp (hep.prodMk (hm.prodMk hs)))))))

private def msgCase (gPing : ℝ → γ) (gPong : ℝ × ℝ × ℝ → γ) (gEdge : H × EdgeEst ℝ → γ)
    (gSync : SyncInfo R ℝ → γ) (gAudio : ℕ × ℕ × ℝ × ℝ × Bool × SyncInfo R ℝ → γ)
    (gFb : ℕ × List ℕ × List (Fin R × SpeakerStats) → γ) : Msg H R ℝ → γ
  | .ping t1 => gPing t1
  | .pong t1 t2 t3 => gPong (t1, t2, t3)
  | .edgeReport peer e => gEdge (peer, e)
  | .sync info => gSync info
  | .audio seq first cap tgt fresh info => gAudio (seq, first, cap, tgt, fresh, info)
  | .feedback ep miss stats => gFb (ep, miss, stats)

private theorem measurable_msgCase {f : β → Msg H R ℝ} (hf : Measurable f)
    {gPing : β → ℝ → γ} {gPong : β → ℝ × ℝ × ℝ → γ} {gEdge : β → H × EdgeEst ℝ → γ}
    {gSync : β → SyncInfo R ℝ → γ} {gAudio : β → ℕ × ℕ × ℝ × ℝ × Bool × SyncInfo R ℝ → γ}
    {gFb : β → ℕ × List ℕ × List (Fin R × SpeakerStats) → γ}
    (hPing : Measurable (Function.uncurry gPing)) (hPong : Measurable (Function.uncurry gPong))
    (hEdge : Measurable (Function.uncurry gEdge)) (hSync : Measurable (Function.uncurry gSync))
    (hAudio : Measurable (Function.uncurry gAudio)) (hFb : Measurable (Function.uncurry gFb)) :
    Measurable fun x =>
      msgCase (gPing x) (gPong x) (gEdge x) (gSync x) (gAudio x) (gFb x) (f x) := by
  have h1 := measurable_prod_sumElim hPing (measurable_prod_sumElim hPong
    (measurable_prod_sumElim hEdge (measurable_prod_sumElim hSync
      (measurable_prod_sumElim hAudio hFb))))
  rw [show (fun x => msgCase (gPing x) (gPong x) (gEdge x) (gSync x) (gAudio x) (gFb x) (f x))
      = (fun p : β × MsgCode H R ℝ =>
          Sum.elim (gPing p.1) (Sum.elim (gPong p.1) (Sum.elim (gEdge p.1)
            (Sum.elim (gSync p.1) (Sum.elim (gAudio p.1) (gFb p.1))))) p.2)
        ∘ fun x => (x, Msg.embed (f x)) by
    funext x; cases hfx : f x <;> simp [hfx, msgCase, Msg.embed]]
  exact h1.comp (measurable_id.prodMk ((comap_measurable Msg.embed).comp hf))

private theorem msg_lane : Measurable (Msg.lane (H := H) (R := R) (K := ℝ)) := by
  rw [show Msg.lane (H := H) (R := R) (K := ℝ)
      = msgCase (fun _ => .ping) (fun _ => .pong) (fun _ => .report) (fun _ => .report)
          (fun a => if a.2.2.2.2.1 then .audioFresh else .audioRetx) (fun _ => .timerFeedback) by
    funext m; cases m with | audio _ _ _ _ fr _ => cases fr <;> rfl | _ => rfl]
  exact measurable_msgCase (f := id) measurable_id measurable_const measurable_const
    measurable_const measurable_const
    (measurable_cond measurable_snd.snd.snd.snd.snd.fst measurable_const measurable_const)
    measurable_const

private theorem msg_isFeedback : Measurable (Msg.isFeedback (H := H) (R := R) (K := ℝ)) := by
  rw [show Msg.isFeedback (H := H) (R := R) (K := ℝ)
      = msgCase (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
          (fun _ => false) (fun _ => true) by funext m; cases m <;> rfl]
  exact measurable_msgCase (f := id) measurable_id measurable_const measurable_const
    measurable_const measurable_const measurable_const measurable_const

private theorem eo_mk {t1 t2 t3 t4 : β → ℝ} (h1 : Measurable t1) (h2 : Measurable t2)
    (h3 : Measurable t3) (h4 : Measurable t4) :
    Measurable fun x => (⟨t1 x, t2 x, t3 x, t4 x⟩ : EdgeObs ℝ) :=
  measurable_of_comap (h1.prodMk (h2.prodMk (h3.prodMk h4)))
private theorem eo_send : Measurable (EdgeObs.sendTime (K := ℝ)) := (comap_measurable _).fst
private theorem eo_replyRecv : Measurable (EdgeObs.replyRecvTime (K := ℝ)) :=
  (comap_measurable _).snd.fst
private theorem eo_replySend : Measurable (EdgeObs.replySendTime (K := ℝ)) :=
  (comap_measurable _).snd.snd.fst
private theorem eo_recv : Measurable (EdgeObs.recvTime (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd
private theorem eo_replyLag : Measurable (EdgeObs.replyLag (K := ℝ)) :=
  eo_replySend.sub eo_replyRecv
private theorem eo_rtt : Measurable (EdgeObs.rtt (K := ℝ)) :=
  (eo_recv.sub eo_send).sub (eo_replySend.sub eo_replyRecv)
private theorem eo_offsetEst : Measurable (EdgeObs.offsetEst (K := ℝ)) :=
  ((eo_replyRecv.sub eo_send).add (eo_replySend.sub eo_recv)).div_const 2
private theorem eo_midTime : Measurable (EdgeObs.midTime (K := ℝ)) :=
  (eo_send.add eo_recv).div_const 2

private def obsCase (gH : List (ℕ × ℝ) × ℝ → γ) (gA : Fin R × List ℕ × ℝ → γ)
    (gR : H × Msg H R ℝ × List ℕ × ℝ → γ) (gT : Unit → γ) : Obs H R ℝ → γ
  | .handed frames rep => gH (frames, rep)
  | .asked r outs rep => gA (r, outs, rep)
  | .received o c b st => gR (o, c, b, st)
  | .timer => gT ()

private theorem measurable_obsCase {f : β → Obs H R ℝ} (hf : Measurable f)
    {gH : β → List (ℕ × ℝ) × ℝ → γ} {gA : β → Fin R × List ℕ × ℝ → γ}
    {gR : β → H × Msg H R ℝ × List ℕ × ℝ → γ} {gT : β → Unit → γ}
    (hH : Measurable (Function.uncurry gH)) (hA : Measurable (Function.uncurry gA))
    (hR : Measurable (Function.uncurry gR)) (hT : Measurable (Function.uncurry gT)) :
    Measurable fun x => obsCase (gH x) (gA x) (gR x) (gT x) (f x) := by
  have h1 := measurable_prod_sumElim hH
    (measurable_prod_sumElim hA (measurable_prod_sumElim hR hT))
  rw [show (fun x => obsCase (gH x) (gA x) (gR x) (gT x) (f x))
      = (fun p : β × ObsCode H R ℝ =>
          Sum.elim (gH p.1) (Sum.elim (gA p.1) (Sum.elim (gR p.1) (gT p.1))) p.2)
        ∘ fun x => (x, obsEmbed (f x)) by
    funext x; cases hfx : f x <;> simp [hfx, obsCase, obsEmbed]]
  exact h1.comp (measurable_id.prodMk ((comap_measurable obsEmbed).comp hf))

private theorem he_mk {rd : β → ℝ} {obs : β → Obs H R ℝ}
    (hrd : Measurable rd) (hobs : Measurable obs) :
    Measurable fun x => (⟨rd x, obs x⟩ : HostEvent H R ℝ) :=
  measurable_of_comap (hrd.prodMk hobs)
private theorem he_reading : Measurable (HostEvent.reading (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).fst
private theorem he_obs : Measurable (HostEvent.obs (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd

private theorem ha_mk {s : β → List (H × Msg H R ℝ × Option (ℕ × ℕ))}
    {t : β → List ℝ} {p : β → List (ℕ × ℝ)}
    (hs : Measurable s) (ht : Measurable t) (hp : Measurable p) :
    Measurable fun x => (⟨s x, t x, p x⟩ : HostAction H R ℝ) :=
  measurable_of_comap (hs.prodMk (ht.prodMk hp))
private theorem ha_sends : Measurable (HostAction.sends (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).fst
private theorem ha_timers : Measurable (HostAction.timers (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.fst
private theorem ha_plays : Measurable (HostAction.plays (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd

private theorem out_mk {st : β → HostState H R ℝ} {c : β → List (H × Msg H R ℝ)}
    {a : β → List (H × Msg H R ℝ × ℕ × ℕ)} {p : β → List (ℕ × ℝ)}
    (hst : Measurable st) (hc : Measurable c) (ha : Measurable a) (hp : Measurable p) :
    Measurable fun x => (⟨st x, c x, a x, p x⟩ : Outcome H R ℝ) :=
  measurable_of_comap (hst.prodMk (hc.prodMk (ha.prodMk hp)))
private theorem out_state : Measurable (Outcome.state (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).fst
private theorem out_ctrl : Measurable (Outcome.ctrl (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.fst
private theorem out_audio : Measurable (Outcome.audio (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.fst
private theorem out_plays : Measurable (Outcome.plays (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd

/-! ### `HostState` ten-group constructor and projections -/

private theorem hs_g1a :
    Measurable fun s : HostState H R ℝ => (s.log, s.ticking, s.probes, s.edges) :=
  measurable_iff_comap_le.mpr (by repeat first | exact le_rfl | apply le_sup_of_le_left)
private theorem hs_g1b :
    Measurable fun s : HostState H R ℝ => (s.blue, s.blueRef, s.sync, s.ready) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem hs_g2 :
    Measurable fun s : HostState H R ℝ =>
      (s.capRing, s.capCount, s.lastCapOrigin, s.outRing, s.outCount, s.lastSpkOrigin) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem hs_g3a :
    Measurable fun s : HostState H R ℝ => (s.cache, s.held) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem hs_g3b :
    Measurable fun s : HostState H R ℝ => (s.capRef, s.rxMax, s.rxSeen, s.missing) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem hs_g4a :
    Measurable fun s : HostState H R ℝ => (s.epochId, s.epochStart, s.epochStats) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem hs_g4b : Measurable fun s : HostState H R ℝ => (s.levels, s.lastPlayed, s.lqr) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem hs_g5 : Measurable fun s : HostState H R ℝ => s.lastRetx :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem hs_g6 : Measurable fun s : HostState H R ℝ => s.needTop :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem hs_g7 : Measurable fun s : HostState H R ℝ => s.epochCap :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem hs_g8 : Measurable fun s : HostState H R ℝ => s.pend :=
  measurable_iff_comap_le.mpr (le_sup_of_le_right le_rfl)

private theorem hs_with {f : β → HostState H R ℝ}
    (h1a : Measurable fun x => ((f x).log, (f x).ticking, (f x).probes, (f x).edges) := by
      dsimp only; exact hs_g1a.comp (by assumption))
    (h1b : Measurable fun x => ((f x).blue, (f x).blueRef, (f x).sync, (f x).ready) := by
      dsimp only; exact hs_g1b.comp (by assumption))
    (h2 : Measurable fun x =>
      ((f x).capRing, (f x).capCount, (f x).lastCapOrigin,
        (f x).outRing, (f x).outCount, (f x).lastSpkOrigin) := by
      dsimp only; exact hs_g2.comp (by assumption))
    (h3a : Measurable fun x => ((f x).cache, (f x).held) := by
      dsimp only; exact hs_g3a.comp (by assumption))
    (h3b : Measurable fun x => ((f x).capRef, (f x).rxMax, (f x).rxSeen, (f x).missing) := by
      dsimp only; exact hs_g3b.comp (by assumption))
    (h4a : Measurable fun x => ((f x).epochId, (f x).epochStart, (f x).epochStats) := by
      dsimp only; exact hs_g4a.comp (by assumption))
    (h4b : Measurable fun x => ((f x).levels, (f x).lastPlayed, (f x).lqr) := by
      dsimp only; exact hs_g4b.comp (by assumption))
    (h5 : Measurable fun x => (f x).lastRetx := by
      dsimp only; exact hs_g5.comp (by assumption))
    (h6 : Measurable fun x => (f x).needTop := by
      dsimp only; exact hs_g6.comp (by assumption))
    (h7 : Measurable fun x => (f x).epochCap := by
      dsimp only; exact hs_g7.comp (by assumption))
    (h8 : Measurable fun x => (f x).pend := by
      dsimp only; exact hs_g8.comp (by assumption)) :
    Measurable f := by
  rw [measurable_iff_comap_le, instMeasurableSpaceHostState]
  simp only [MeasurableSpace.comap_sup, sup_le_iff, MeasurableSpace.comap_comp]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨measurable_iff_comap_le.mp h1a, measurable_iff_comap_le.mp h1b⟩,
    measurable_iff_comap_le.mp h2⟩, measurable_iff_comap_le.mp h3a⟩,
    measurable_iff_comap_le.mp h3b⟩, measurable_iff_comap_le.mp h4a⟩,
    measurable_iff_comap_le.mp h4b⟩, measurable_iff_comap_le.mp h5⟩,
    measurable_iff_comap_le.mp h6⟩, measurable_iff_comap_le.mp h7⟩,
    measurable_iff_comap_le.mp h8⟩

private theorem hs_log : Measurable fun s : HostState H R ℝ => s.log := hs_g1a.fst
private theorem hs_ticking : Measurable fun s : HostState H R ℝ => s.ticking := hs_g1a.snd.fst
private theorem hs_probes : Measurable fun s : HostState H R ℝ => s.probes := hs_g1a.snd.snd.fst
private theorem hs_edges : Measurable fun s : HostState H R ℝ => s.edges := hs_g1a.snd.snd.snd
private theorem hs_blue : Measurable fun s : HostState H R ℝ => s.blue := hs_g1b.fst
private theorem hs_blueRef : Measurable fun s : HostState H R ℝ => s.blueRef := hs_g1b.snd.fst
private theorem hs_sync : Measurable fun s : HostState H R ℝ => s.sync := hs_g1b.snd.snd.fst
private theorem hs_ready : Measurable fun s : HostState H R ℝ => s.ready := hs_g1b.snd.snd.snd
private theorem hs_capRing : Measurable fun s : HostState H R ℝ => s.capRing := hs_g2.fst
private theorem hs_capCount : Measurable fun s : HostState H R ℝ => s.capCount := hs_g2.snd.fst
private theorem hs_lastCapOrigin : Measurable fun s : HostState H R ℝ => s.lastCapOrigin :=
  hs_g2.snd.snd.fst
private theorem hs_outRing : Measurable fun s : HostState H R ℝ => s.outRing :=
  hs_g2.snd.snd.snd.fst
private theorem hs_outCount : Measurable fun s : HostState H R ℝ => s.outCount :=
  hs_g2.snd.snd.snd.snd.fst
private theorem hs_lastSpkOrigin : Measurable fun s : HostState H R ℝ => s.lastSpkOrigin :=
  hs_g2.snd.snd.snd.snd.snd
private theorem hs_cache : Measurable fun s : HostState H R ℝ => s.cache := hs_g3a.fst
private theorem hs_held : Measurable fun s : HostState H R ℝ => s.held := hs_g3a.snd
private theorem hs_capRef : Measurable fun s : HostState H R ℝ => s.capRef := hs_g3b.fst
private theorem hs_rxMax : Measurable fun s : HostState H R ℝ => s.rxMax := hs_g3b.snd.fst
private theorem hs_rxSeen : Measurable fun s : HostState H R ℝ => s.rxSeen := hs_g3b.snd.snd.fst
private theorem hs_missing : Measurable fun s : HostState H R ℝ => s.missing := hs_g3b.snd.snd.snd
private theorem hs_epochId : Measurable fun s : HostState H R ℝ => s.epochId := hs_g4a.fst
private theorem hs_epochStart : Measurable fun s : HostState H R ℝ => s.epochStart := hs_g4a.snd.fst
private theorem hs_epochStats : Measurable fun s : HostState H R ℝ => s.epochStats := hs_g4a.snd.snd
private theorem hs_levels : Measurable fun s : HostState H R ℝ => s.levels := hs_g4b.fst
private theorem hs_lastPlayed : Measurable fun s : HostState H R ℝ => s.lastPlayed := hs_g4b.snd.fst
private theorem hs_needTop : Measurable fun s : HostState H R ℝ => s.needTop := hs_g6
private theorem hs_epochCap : Measurable fun s : HostState H R ℝ => s.epochCap := hs_g7
private theorem hs_pend : Measurable fun s : HostState H R ℝ => s.pend := hs_g8
private theorem hs_lqr : Measurable fun s : HostState H R ℝ => s.lqr := hs_g4b.snd.snd
private theorem hs_lastRetx : Measurable fun s : HostState H R ℝ => s.lastRetx := hs_g5

end StructProj

/-! ## Section 3 — Component measurability lemmas -/

/-! ### 3.1 Sorting and pause-gated device filter -/

private def insertStep (a : ℝ) (acc : Bool × List ℝ) (b : ℝ) : Bool × List ℝ :=
  if acc.1 then (true, acc.2 ++ [b])
  else if a ≤ b then (true, acc.2 ++ [a, b])
  else (false, acc.2 ++ [b])

/-- Borel measurability of `insertSorted` over `ℝ`. -/
theorem measurable_insertSorted {β : Type*} [MeasurableSpace β]
    {a : β → ℝ} {l : β → List ℝ} (ha : Measurable a) (hl : Measurable l) :
    Measurable fun x => insertSorted (a x) (l x) := by
  have hdone : ∀ (v : ℝ) (xs pref : List ℝ),
      xs.foldl (insertStep v) (true, pref) = (true, pref ++ xs) := fun v xs => by
    induction xs with
    | nil => intro pref; simp
    | cons b bs ih =>
        intro pref; rw [List.foldl_cons]
        simp only [insertStep, ite_true, ih, List.append_assoc, List.singleton_append]
  have hmain : ∀ (v : ℝ) (xs pref : List ℝ),
      let res := xs.foldl (insertStep v) (false, pref)
      (if res.1 then res.2 else res.2 ++ [v]) = pref ++ insertSorted v xs := fun v xs => by
    induction xs with
    | nil => intro pref; simp only [List.foldl_nil, Bool.false_eq_true, ite_false, insertSorted]
    | cons b bs ih =>
        intro pref
        simp only [List.foldl_cons, insertStep, Bool.false_eq_true, ite_false, insertSorted]
        by_cases hvb : v ≤ b
        · rw [ite_eq_left hvb, ite_eq_left hvb, hdone v bs (pref ++ [v, b])]; simp
        · rw [ite_eq_right hvb, ite_eq_right hvb]; simpa [List.append_assoc] using ih (pref ++ [b])
  rw [show (fun x => insertSorted (a x) (l x))
      = fun x => let res := (l x).foldl (insertStep (a x)) (false, [])
                 if res.1 then res.2 else res.2 ++ [a x] by
    funext x; simpa using (hmain (a x) (l x) []).symm]
  have hstep : Measurable fun p : (β × (Bool × List ℝ)) × ℝ => insertStep (a p.1.1) p.1.2 p.2 := by
    unfold insertStep
    have ha' : Measurable fun p : (β × (Bool × List ℝ)) × ℝ => a p.1.1 :=
      ha.comp (measurable_fst.comp measurable_fst)
    have hacc1 : Measurable fun p : (β × (Bool × List ℝ)) × ℝ => p.1.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hacc2 : Measurable fun p : (β × (Bool × List ℝ)) × ℝ => p.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have happB := measurable_list_append hacc2
      (measurable_list_cons measurable_snd (measurable_const (a := ([] : List ℝ))))
    have happAB := measurable_list_append hacc2 (measurable_list_cons ha'
      (measurable_list_cons measurable_snd (measurable_const (a := ([] : List ℝ)))))
    exact measurable_cond hacc1 ((measurable_const (a := true)).prodMk happB)
      (Measurable.ite (measurableSet_le ha' measurable_snd)
        ((measurable_const (a := true)).prodMk happAB)
        ((measurable_const (a := false)).prodMk happB))
  have hfold : Measurable fun x => (l x).foldl (insertStep (a x)) (false, []) :=
    measurable_list_foldl hstep measurable_const hl
  exact measurable_cond hfold.fst hfold.snd
    (measurable_list_append hfold.snd (measurable_list_cons ha measurable_const))

/-- Borel measurability of `sortList` over `ℝ`. -/
theorem measurable_sortList {β : Type*} [MeasurableSpace β]
    {l : β → List ℝ} (hl : Measurable l) : Measurable fun x => sortList (l x) := by
  rw [show (fun x => sortList (l x))
      = fun x => (l x).reverse.foldl (fun acc a => insertSorted a acc) [] by
    funext x; induction l x with
    | nil => rfl
    | cons a tl ih =>
        rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih, sortList]]
  exact measurable_list_foldl
    (measurable_insertSorted measurable_snd (measurable_snd.comp measurable_fst))
    measurable_const (measurable_list_reverse hl)

/-- Borel measurability of `medianOf` over `ℝ`. -/
theorem measurable_medianOf {β : Type*} [MeasurableSpace β]
    {l : β → List ℝ} (hl : Measurable l) : Measurable fun x => medianOf (l x) :=
  measurable_list_getD (measurable_sortList hl)
    ((Measurable.of_discrete (f := fun n : ℕ => n / 2)).comp (measurable_list_length hl))
    measurable_const

/-- Joint Borel measurability of `ringValue` in the callback ring and block index. -/
theorem measurable_ringValue {β : Type*} [MeasurableSpace β] (D : ℝ) {pick : ℝ × ℝ → ℝ}
    (hpick : Measurable pick) {ring : β → List (ℕ × ℝ × ℝ)} (hring : Measurable ring) :
    Measurable fun p : β × ℕ => ringValue D pick (ring p.1) p.2 := by
  refine measurable_from_prod_countable_left fun j => ?_
  dsimp only
  rw [show (fun x => ringValue D pick (ring x) j)
      = fun x => ((ring x).find? fun e => decide (e.1 = j)).elim
          ((ring x).head?.elim ((j : ℝ) * D) fun e => pick e.2 + ((j : ℝ) - (e.1 : ℝ)) * D)
          (fun e => pick e.2) by
    funext x; unfold ringValue
    cases (ring x).find? fun e => decide (e.1 = j) with
    | some e => rfl
    | none => cases (ring x).head? <;> rfl]
  refine measurable_option_elim ?_ (hpick.comp (measurable_snd.comp measurable_snd)) ?_
  · refine measurable_option_elim measurable_const ?_ (measurable_list_head? hring)
    exact (hpick.comp (measurable_snd.comp measurable_snd)).add
      ((measurable_const.sub (measurable_natCast (measurable_fst.comp measurable_snd))).mul
        measurable_const)
  · exact measurable_find?_of
      (measurable_decide (measurableSet_eq_fun measurable_fst measurable_const)) hring

/-- Joint Borel measurability of `pauseGateAccepts` on a measurable callback sequence. -/
theorem measurable_pauseGateAccepts {β : Type*} [MeasurableSpace β] (win : ℕ) (tol D : ℝ)
    {tcb : β → ℕ → ℝ} (htcb : ∀ j, Measurable fun x => tcb x j) :
    Measurable fun p : β × ℕ => pauseGateAccepts win tol D (tcb p.1) p.2 := by
  refine measurable_from_prod_countable_left fun b => ?_
  dsimp only; unfold pauseGateAccepts slidingMinEnv
  have hmin := measurable_finset_inf' (Finset.Icc (b - win) b)
    ⟨b, Finset.mem_Icc.2 ⟨Nat.sub_le b win, le_rfl⟩⟩
    (g := fun x j => tcb x j - (j : ℝ) * D) fun j _ => (htcb j).sub measurable_const
  exact measurable_decide (measurableSet_le (((htcb b).sub measurable_const).sub hmin)
    measurable_const)

/-- Borel measurability of the pause-gated device filter `deviceOrigin`. -/
theorem measurable_deviceOrigin {β : Type*} [MeasurableSpace β] (win : ℕ) (tol D : ℝ)
    {ring : β → List (ℕ × ℝ × ℝ)} (hring : Measurable ring) :
    Measurable fun x => deviceOrigin win tol D (ring x) := by
  unfold deviceOrigin
  have hblocks : Measurable fun x => ((ring x).drop ((ring x).length - win)).map Prod.fst :=
    measurable_map_of measurable_fst
      (measurable_list_drop hring ((measurable_list_length hring).sub measurable_const))
  have htcb : ∀ j, Measurable fun x => ringValue D Prod.fst (ring x) j := fun j =>
    (measurable_ringValue D measurable_fst hring).comp (measurable_id.prodMk measurable_const)
  have hfilt : Measurable fun x =>
      (((ring x).drop ((ring x).length - win)).map Prod.fst).filter
        (pauseGateAccepts win tol D (ringValue D Prod.fst (ring x))) :=
    measurable_list_filter (measurable_pauseGateAccepts win tol D htcb) hblocks
  have hres : Measurable fun p : β × ℕ => ringValue D Prod.snd (ring p.1) p.2 - (p.2 : ℝ) * D :=
    (measurable_ringValue D measurable_snd hring).sub
      ((measurable_natCast measurable_snd).mul measurable_const)
  exact measurable_medianOf (measurable_list_map hres hfilt)

/-- Borel measurability of the empty-window-detecting device filter `deviceOrigin?`. -/
theorem measurable_deviceOrigin? {β : Type*} [MeasurableSpace β] (win : ℕ) (tol D : ℝ)
    {ring : β → List (ℕ × ℝ × ℝ)} (hring : Measurable ring) :
    Measurable fun x => deviceOrigin? win tol D (ring x) := by
  unfold deviceOrigin?
  have hblocks : Measurable fun x => ((ring x).drop ((ring x).length - win)).map Prod.fst :=
    measurable_map_of measurable_fst
      (measurable_list_drop hring ((measurable_list_length hring).sub measurable_const))
  have htcb : ∀ j, Measurable fun x => ringValue D Prod.fst (ring x) j := fun j =>
    (measurable_ringValue D measurable_fst hring).comp (measurable_id.prodMk measurable_const)
  have hfilt : Measurable fun x =>
      (((ring x).drop ((ring x).length - win)).map Prod.fst).filter
        (pauseGateAccepts win tol D (ringValue D Prod.fst (ring x))) :=
    measurable_list_filter (measurable_pauseGateAccepts win tol D htcb) hblocks
  have hres : Measurable fun p : β × ℕ => ringValue D Prod.snd (ring p.1) p.2 - (p.2 : ℝ) * D :=
    (measurable_ringValue D measurable_snd hring).sub
      ((measurable_natCast measurable_snd).mul measurable_const)
  exact measurable_cond (measurable_list_isEmpty hfilt) measurable_const
    (measurable_some.comp (measurable_medianOf (measurable_list_map hres hfilt)))

/-! ### 3.2 Clock estimation and exact graph BLUE -/

/-- Borel measurability of `replyLagValid` on `EdgeObs ℝ`. -/
theorem measurable_replyLagValid (maxReplyLag : ℝ) : Measurable (replyLagValid maxReplyLag) :=
  measurable_decide ((measurableSet_le measurable_const eo_replyLag).inter
    (measurableSet_le eo_replyLag measurable_const))

/-- Borel measurability of `selectMinRtt`. -/
theorem measurable_selectMinRtt {β : Type*} [MeasurableSpace β] (maxReplyLag : ℝ)
    {xs : β → List (EdgeObs ℝ)} (hxs : Measurable xs) :
    Measurable fun x => selectMinRtt maxReplyLag (xs x) :=
  measurable_list_argmin eo_rtt (measurable_filter_of (measurable_replyLagValid maxReplyLag) hxs)

/-- Borel measurability of `oneWayMinEst`. -/
theorem measurable_oneWayMinEst {β : Type*} [MeasurableSpace β] (maxReplyLag rttFloor : ℝ)
    {now tCut : β → ℝ} {xs : β → List (EdgeObs ℝ)}
    (hnow : Measurable now) (hCut : Measurable tCut) (hxs : Measurable xs) :
    Measurable fun x => oneWayMinEst maxReplyLag rttFloor (now x) (tCut x) (xs x) := by
  have eo_fwd : Measurable (edgeFwdDelay (K := ℝ)) := eo_replyRecv.sub eo_send
  have eo_bwd : Measurable (edgeBwdDelay (K := ℝ)) := eo_recv.sub eo_replySend
  let valid : β → List (EdgeObs ℝ) := fun x => validExchanges maxReplyLag (xs x)
  have hvalid : Measurable valid :=
    measurable_filter_of (measurable_decide
      ((measurableSet_le measurable_const eo_replyLag).inter
        ((measurableSet_le eo_replyLag measurable_const).inter
          (measurableSet_lt measurable_const eo_rtt)))) hxs
  let recent : β → List (EdgeObs ℝ) := fun x =>
    (valid x).filter fun y => decide (tCut x ≤ y.sendTime)
  have hrec : Measurable recent :=
    measurable_list_filter (measurable_decide (measurableSet_le (hCut.comp measurable_fst)
      (eo_send.comp measurable_snd))) hvalid
  have harg : Measurable fun x => (valid x).argmin EdgeObs.rtt :=
    measurable_list_argmin eo_rtt hvalid
  have hargFN : Measurable fun x => (recent x).argmin edgeFwdDelay :=
    measurable_list_argmin eo_fwd hrec
  have hargBN : Measurable fun x => (recent x).argmin edgeBwdDelay :=
    measurable_list_argmin eo_bwd hrec
  let fallback : EdgeObs ℝ → Option (EdgeEst ℝ) := fun best =>
    some ⟨best.offsetEst, 0, best.midTime, best.rtt⟩
  have hfb : Measurable fallback :=
    measurable_some.comp (ee_mk eo_offsetEst measurable_const eo_midTime eo_rtt)
  rw [show (fun x => oneWayMinEst maxReplyLag rttFloor (now x) (tCut x) (xs x))
      = fun x => ((valid x).argmin EdgeObs.rtt).elim none fun best =>
          ((recent x).argmin edgeFwdDelay).elim (fallback best) fun fN =>
          ((recent x).argmin edgeBwdDelay).elim (fallback best) fun bN =>
          if fN.sendTime ≤ now x ∧ bN.recvTime ≤ now x then
            let f := edgeFwdDelay fN
            let b := edgeBwdDelay bN
            some ⟨(f - b) / 2, 0, now x, max rttFloor (f + b)⟩
          else fallback best by
    funext x; unfold oneWayMinEst; dsimp only [fallback]
    cases (valid x).argmin EdgeObs.rtt with
    | none => rfl
    | some best =>
      cases (recent x).argmin edgeFwdDelay <;> cases (recent x).argmin edgeBwdDelay <;> rfl]
  refine measurable_option_elim measurable_const ?_ harg
  refine measurable_option_elim (hfb.comp measurable_snd) ?_ (hargFN.comp measurable_fst)
  refine measurable_option_elim (hfb.comp (measurable_snd.comp measurable_fst)) ?_
    (hargBN.comp (measurable_fst.comp measurable_fst))
  let pX : ((β × EdgeObs ℝ) × EdgeObs ℝ) × EdgeObs ℝ → β := fun q => q.1.1.1
  let pBest : ((β × EdgeObs ℝ) × EdgeObs ℝ) × EdgeObs ℝ → EdgeObs ℝ := fun q => q.1.1.2
  let pFN : ((β × EdgeObs ℝ) × EdgeObs ℝ) × EdgeObs ℝ → EdgeObs ℝ := fun q => q.1.2
  let pBN : ((β × EdgeObs ℝ) × EdgeObs ℝ) × EdgeObs ℝ → EdgeObs ℝ := fun q => q.2
  have hpX : Measurable pX := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hpBest : Measurable pBest := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hpFN : Measurable pFN := measurable_snd.comp measurable_fst
  have hpBN : Measurable pBN := measurable_snd
  have hnow' : Measurable fun q => now (pX q) := hnow.comp hpX
  have hf : Measurable fun q => edgeFwdDelay (pFN q) := eo_fwd.comp hpFN
  have hb : Measurable fun q => edgeBwdDelay (pBN q) := eo_bwd.comp hpBN
  exact Measurable.ite
    ((measurableSet_le (eo_send.comp hpFN) hnow').inter
      (measurableSet_le (eo_recv.comp hpBN) hnow'))
    (measurable_some.comp (ee_mk ((hf.sub hb).div_const 2) measurable_const
      hnow' (measurable_const.max (hf.add hb))))
    (hfb.comp hpBest)

/-- Borel measurability of `peerEdge`. -/
theorem measurable_peerEdge {β : Type*} [MeasurableSpace β] (p : ProtocolParams ℝ)
    {now : β → ℝ} {xs : β → List (EdgeObs ℝ)}
    (hnow : Measurable now) (hxs : Measurable xs) :
    Measurable fun x => peerEdge p (now x) (xs x) :=
  measurable_oneWayMinEst p.maxReplyLag p.rttFloor hnow (hnow.sub measurable_const) hxs

/-- Borel measurability of `edgeLookup` for a fixed pair of hosts `(u, v)`. -/
theorem measurable_edgeLookup {H : Type} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] {edges : β → List (H × H × EdgeEst ℝ)} (hedges : Measurable edges)
    (u v : H) : Measurable fun x => edgeLookup (edges x) u v := by
  rw [show (fun x => edgeLookup (edges x) u v)
      = fun x => ((edges x).find? fun e => decide (e.1 = u ∧ e.2.1 = v)).elim
          (((edges x).find? fun e => decide (e.1 = v ∧ e.2.1 = u)).map fun e => e.2.2.reverse)
          (fun e => some e.2.2) by
    funext x; unfold edgeLookup
    cases (edges x).find? fun e => decide (e.1 = u ∧ e.2.1 = v) <;> rfl]
  have hfind : ∀ a b : H,
      Measurable fun x => (edges x).find? fun e => decide (e.1 = a ∧ e.2.1 = b) := fun a b =>
    measurable_find?_of (measurable_decide
      ((measurableSet_eq_countable measurable_fst measurable_const).inter
        (measurableSet_eq_countable (measurable_fst.comp measurable_snd) measurable_const))) hedges
  exact measurable_option_elim
    (measurable_option_map (ee_reverse.comp (measurable_snd.comp (measurable_snd.comp
      measurable_snd))) (hfind v u))
    (measurable_some.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) (hfind u v)

/-- Borel measurability of `setEdge`. -/
theorem measurable_setEdge {H : Type} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β]
    {edges : β → List (H × H × EdgeEst ℝ)} {u v : β → H} {e : β → EdgeEst ℝ}
    (hedges : Measurable edges) (hu : Measurable u) (hv : Measurable v) (he : Measurable e) :
    Measurable fun x => setEdge (edges x) (u x) (v x) (e x) := by
  unfold setEdge
  have hpred : Measurable fun p : β × (H × H × EdgeEst ℝ) =>
      !decide ((p.2.1 = u p.1 ∧ p.2.2.1 = v p.1) ∨ (p.2.1 = v p.1 ∧ p.2.2.1 = u p.1)) :=
    (Measurable.of_discrete (f := Bool.not)).comp (measurable_decide
      (((measurableSet_eq_countable measurable_snd.fst (hu.comp measurable_fst)).inter
          (measurableSet_eq_countable measurable_snd.snd.fst (hv.comp measurable_fst))).union
        ((measurableSet_eq_countable measurable_snd.fst (hv.comp measurable_fst)).inter
          (measurableSet_eq_countable measurable_snd.snd.fst (hu.comp measurable_fst)))))
  exact measurable_list_append (measurable_list_filter hpred hedges)
    (measurable_list_cons (hu.prodMk (hv.prodMk he)) measurable_const)

/-- Borel measurability of `freshEdges`. -/
theorem measurable_freshEdges {H : Type} {β : Type*} [MeasurableSpace H] [MeasurableSpace β]
    (adaptTime : ℝ) {now : β → ℝ} {edges : β → List (H × H × EdgeEst ℝ)}
    (hnow : Measurable now) (hedges : Measurable edges) :
    Measurable fun x => freshEdges adaptTime (now x) (edges x) :=
  measurable_list_filter (measurable_decide (measurableSet_le
    ((hnow.comp measurable_fst).sub (ee_ref.comp measurable_snd.snd.snd)) measurable_const))
    hedges

private theorem measurable_const_list_sum {ι β : Type*} [MeasurableSpace β] (l : List ι)
    {g : β → ι → ℝ} (hg : ∀ a, Measurable fun x => g x a) :
    Measurable fun x => (l.map (g x)).sum := by
  induction l with
  | nil => exact measurable_const
  | cons a tl ih =>
      rw [show (fun x => ((a :: tl).map (g x)).sum)
          = (fun x => g x a) + (fun x => (tl.map (g x)).sum) from funext fun _ => List.sum_cons]
      exact (hg a).add ih

private theorem measurable_absK {β : Type*} [MeasurableSpace β] {f : β → ℝ} (hf : Measurable f) :
    Measurable fun x => absK (f x) :=
  Measurable.ite (measurableSet_lt hf measurable_const) hf.neg hf

private theorem measurable_selectPivot {n : ℕ} {β : Type*} [MeasurableSpace β]
    {M : β → Fin n → Fin n → ℝ} (hM : ∀ i j, Measurable fun x => M x i j) (k : Fin n) :
    Measurable fun x => selectPivot (M x) k := by
  unfold selectPivot
  refine measurable_const_list_foldl (List.finRange n) (fun i => ?_) measurable_const
  have hbest : Measurable fun p : β × Fin n => M p.1 p.2 k :=
    measurable_from_prod_countable_left fun j => hM j k
  exact Measurable.ite
    ((MeasurableSet.const (k ≤ i)).inter
      (measurableSet_lt (measurable_absK hbest) (measurable_absK ((hM i k).comp measurable_fst))))
    measurable_const measurable_snd

private theorem measurable_elimCol {n : ℕ} {β : Type*} [MeasurableSpace β] (k : Fin n)
    {M : β → Fin n → Fin n → ℝ} {rhs : β → Fin n → ℝ}
    (hM : ∀ i j, Measurable fun x => M x i j) (hrhs : ∀ i, Measurable fun x => rhs x i) :
    Measurable fun x => elimCol k (M x) (rhs x) := by
  unfold elimCol
  refine Measurable.ite (measurableSet_eq_fun (hM k k) measurable_const)
    ((measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hM i j).prodMk
      (measurable_pi_iff.mpr hrhs)) ?_
  refine (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_).prodMk
    (measurable_pi_iff.mpr fun i => ?_)
  · by_cases hki : k < i
    · simp only [hki, ↓reduceIte]; exact (hM i j).sub (((hM i k).div (hM k k)).mul (hM k j))
    · simp only [hki, ↓reduceIte]; exact hM i j
  · by_cases hki : k < i
    · simp only [hki, ↓reduceIte]; exact (hrhs i).sub (((hM i k).div (hM k k)).mul (hrhs k))
    · simp only [hki, ↓reduceIte]; exact hrhs i

private theorem measurable_elimStep {n : ℕ} {β : Type*} [MeasurableSpace β] (k : Fin n)
    {M : β → Fin n → Fin n → ℝ} {rhs : β → Fin n → ℝ}
    (hM : ∀ i j, Measurable fun x => M x i j) (hrhs : ∀ i, Measurable fun x => rhs x i) :
    Measurable fun x => elimStep k (M x) (rhs x) := by
  have hfixed : ∀ p : Fin n, Measurable fun x =>
      elimCol k (swapRows k p (M x)) (swapRows k p (rhs x)) := fun p =>
    measurable_elimCol k
      (fun i j => by unfold swapRows; split_ifs <;> exact hM _ j)
      (fun i => by unfold swapRows; split_ifs <;> exact hrhs _)
  exact (measurable_from_prod_countable_left
    (f := fun q : β × Fin n => elimCol k (swapRows k q.2 (M q.1)) (swapRows k q.2 (rhs q.1)))
    hfixed).comp (measurable_id.prodMk (measurable_selectPivot hM k))

private theorem measurable_fwdElimAux {n : ℕ} {β : Type*} [MeasurableSpace β]
    {M : β → Fin n → Fin n → ℝ} {rhs : β → Fin n → ℝ}
    (hM : ∀ i j, Measurable fun x => M x i j) (hrhs : ∀ i, Measurable fun x => rhs x i) :
    ∀ m : ℕ, Measurable fun x => fwdElimAux m (M x) (rhs x)
  | 0 => (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hM i j).prodMk
      (measurable_pi_iff.mpr hrhs)
  | m + 1 => by
      have ih := measurable_fwdElimAux hM hrhs m
      unfold fwdElimAux
      by_cases hm : m < n
      · simp only [hm, ↓reduceDIte]
        exact measurable_elimStep ⟨m, hm⟩
          (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ih.fst))
          (fun i => (measurable_pi_apply i).comp ih.snd)
      · simp only [hm, ↓reduceDIte]; exact ih

private theorem measurable_backSubStep {n : ℕ} {β : Type*} [MeasurableSpace β]
    {U : β → Fin n → Fin n → ℝ} {c x : β → Fin n → ℝ}
    (hU : ∀ i j, Measurable fun z => U z i j) (hc : ∀ i, Measurable fun z => c z i)
    (hx : ∀ i, Measurable fun z => x z i) (k : Fin n) :
    ∀ i, Measurable fun z => backSubStep (U z) (c z) k (x z) i := by
  intro i; unfold backSubStep
  by_cases hik : i = k
  · simp only [hik, ↓reduceIte]
    refine Measurable.ite (measurableSet_eq_fun (hU k k) measurable_const) measurable_const ?_
    refine ((hc k).sub (Finset.measurable_sum Finset.univ fun j _ => ?_)).div (hU k k)
    by_cases hkj : k < j
    · simp only [hkj, ↓reduceIte]; exact (hU k j).mul (hx j)
    · simp only [hkj, ↓reduceIte]; exact measurable_const
  · simp only [hik, ↓reduceIte]; exact hx i

private theorem measurable_backSubAux {n : ℕ} {β : Type*} [MeasurableSpace β]
    {U : β → Fin n → Fin n → ℝ} {c : β → Fin n → ℝ}
    (hU : ∀ i j, Measurable fun z => U z i j) (hc : ∀ i, Measurable fun z => c z i) :
    ∀ (m : ℕ) {x : β → Fin n → ℝ}, (∀ i, Measurable fun z => x z i) →
      Measurable fun z => backSubAux (U z) (c z) m (x z)
  | 0, _, hx => measurable_pi_iff.mpr hx
  | m + 1, _, hx => by
      unfold backSubAux
      by_cases hm : m < n
      · simp only [hm, ↓reduceDIte]
        exact measurable_backSubAux hU hc m (measurable_backSubStep hU hc hx ⟨m, hm⟩)
      · simp only [hm, ↓reduceDIte]; exact measurable_backSubAux hU hc m hx

private theorem measurable_exactGraphBlue_of_entries {H : Type} {β : Type*}
    [DecidableEq H] [MeasurableSpace β] (nonSender : List H) (sender : H)
    {w a : β → H → H → ℝ}
    (hw : ∀ u v, Measurable fun x => w x u v) (ha : ∀ u v, Measurable fun x => a x u v) :
    Measurable fun x => exactGraphBlue nonSender sender (w x) (a x) := by
  have hM : ∀ i j : Fin nonSender.length,
      Measurable fun x => groundedLapMatrix nonSender sender (w x) i j := fun i j => by
    unfold groundedLapMatrix
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      refine measurable_const_list_sum (sender :: nonSender) fun u => ?_
      by_cases hu : u = nonSender[j]
      · simp only [hu, ↓reduceIte]; exact measurable_const
      · simp only [hu, ↓reduceIte]; exact (hw u nonSender[j]).add (hw nonSender[j] u)
    · simp only [hij, ↓reduceIte]
      exact ((hw nonSender[j] nonSender[i]).add (hw nonSender[i] nonSender[j])).neg
  have hrhs : ∀ i : Fin nonSender.length,
      Measurable fun x => groundedLapRhs nonSender sender (w x) (a x) i := fun i =>
    measurable_const_list_sum (sender :: nonSender) fun u =>
      ((hw u nonSender[i]).mul (ha u nonSender[i])).sub
        ((hw nonSender[i] u).mul (ha nonSender[i] u))
  have hfwd := measurable_fwdElimAux hM hrhs nonSender.length
  have hsol : Measurable fun x =>
      gaussSolve (groundedLapMatrix nonSender sender (w x))
        (groundedLapRhs nonSender sender (w x) (a x)) :=
    measurable_backSubAux
      (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hfwd.fst))
      (fun i => (measurable_pi_apply i).comp hfwd.snd) nonSender.length fun _ => measurable_const
  refine measurable_pi_iff.mpr fun h => ?_
  unfold exactGraphBlue liftVec
  by_cases hh : h = sender
  · simp only [hh, ↓reduceIte]; exact measurable_const
  · simp only [hh, ↓reduceIte]
    cases (List.finRange nonSender.length).find? fun i => decide (nonSender[i] = h) with
    | none => exact measurable_const
    | some i => exact (measurable_pi_apply i).comp hsol

/-- Borel measurability of the exact grounded graph-Laplacian clock solver `blueSolve`. -/
theorem measurable_blueSolve {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {edges : β → List (H × H × EdgeEst ℝ)} {now : β → ℝ}
    (hedges : Measurable edges) (hnow : Measurable now) :
    Measurable fun x => blueSolve cfg p (edges x) (now x) := by
  unfold blueSolve
  have hactive := measurable_freshEdges p.adaptTime hnow hedges
  have hw : ∀ u v : H, Measurable fun x =>
      if u = v then (0 : ℝ)
      else ((edgeLookup (freshEdges p.adaptTime (now x) (edges x)) u v).map fun e =>
        (2 * cfg.pairShape u v + 1) * measuredEdgeWeight p.rttFloor e.minRtt).getD 0 := by
    intro u v; by_cases huv : u = v
    · simp only [huv, ↓reduceIte]; exact measurable_const
    · simp only [huv, ↓reduceIte]
      refine measurable_option_getD measurable_const
        (measurable_option_map ?_ (measurable_edgeLookup hactive u v))
      unfold measuredEdgeWeight
      have hr : Measurable fun q : β × EdgeEst ℝ => max p.rttFloor q.2.minRtt :=
        measurable_const.max (ee_rtt.comp measurable_snd)
      exact measurable_const.mul (measurable_const.div (hr.mul hr))
  have haOff : ∀ u v : H, Measurable fun x =>
      ((edgeLookup (freshEdges p.adaptTime (now x) (edges x)) u v).map
        fun e => e.offsetAt (now x)).getD 0 := fun u v =>
    measurable_option_getD measurable_const (measurable_option_map
      (ee_offsetAt.comp (measurable_snd.prodMk (hnow.comp measurable_fst)))
      (measurable_edgeLookup hactive u v))
  have haSlope : ∀ u v : H, Measurable fun x =>
      ((edgeLookup (freshEdges p.adaptTime (now x) (edges x)) u v).map
        EdgeEst.slope).getD 0 := fun u v =>
    measurable_option_getD measurable_const
      (measurable_option_map (ee_slope.comp measurable_snd) (measurable_edgeLookup hactive u v))
  have hoff := measurable_exactGraphBlue_of_entries cfg.remotes cfg.sender hw haOff
  have hslope := measurable_exactGraphBlue_of_entries cfg.remotes cfg.sender hw haSlope
  exact measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h).comp hoff).prodMk ((measurable_pi_apply h).comp hslope)

/-! ### 3.3 Non-censoring delay statistics, forgetting Epoch ERM, sync, and timer grid -/

/-- Borel measurability of `bucketIdx`. -/
theorem measurable_bucketIdx {β : Type*} [MeasurableSpace β] (maxLat : ℝ)
    {d : β → ℝ} (hd : Measurable d) : Measurable fun x => bucketIdx maxLat (d x) := by
  unfold bucketIdx
  exact measurable_list_find?
    (measurable_decide (measurableSet_le (hd.comp measurable_fst)
      ((Measurable.of_discrete (f := latencyGrid maxLat)).comp measurable_snd)))
    measurable_const

/-- Borel measurability of `SpeakerStats.recordRecovered`. -/
theorem measurable_speakerStats_recordRecovered {β : Type*} [MeasurableSpace β] (maxLat : ℝ)
    {s : β → SpeakerStats} {d : β → ℝ} (hs : Measurable s) (hd : Measurable d) :
    Measurable fun x => (s x).recordRecovered maxLat (d x) := by
  rw [show (fun x => (s x).recordRecovered maxLat (d x))
      = fun x => (bucketIdx maxLat (d x)).elim (s x).recordUnrecovered fun j =>
          { s x with
            counts := (s x).counts.set j.val ((s x).counts.getD j.val 0 + 1)
            total := (s x).total + 1 } by
    funext x; unfold SpeakerStats.recordRecovered SpeakerStats.recordUnrecovered
    cases bucketIdx maxLat (d x) <;> rfl]
  refine measurable_option_elim ((Measurable.of_discrete (f := SpeakerStats.recordUnrecovered)).comp
    hs) ?_ (measurable_bucketIdx maxLat hd)
  exact (Measurable.of_discrete (f := fun p : SpeakerStats × Fin (gridSteps + 1) =>
    ({ p.1 with
        counts := p.1.counts.set p.2.val (p.1.counts.getD p.2.val 0 + 1)
        total := p.1.total + 1 } : SpeakerStats))).comp ((hs.comp measurable_fst).prodMk
      measurable_snd)

private local instance instDiscreteMeasurableSpaceFinSpeakerStats {R : ℕ} :
    DiscreteMeasurableSpace (Fin R → SpeakerStats) := by
  refine ⟨fun S => ?_⟩
  have hsing : ∀ f : Fin R → SpeakerStats, MeasurableSet ({f} : Set (Fin R → SpeakerStats)) :=
    fun f => by
      rw [show ({f} : Set (Fin R → SpeakerStats)) = ⋂ r : Fin R, (fun g => g r) ⁻¹' {f r} by
        ext g; simp [funext_iff]]
      exact MeasurableSet.iInter fun r =>
        (measurableSet_singleton (f r)).preimage (measurable_pi_apply r)
  rw [show S = ⋃ f ∈ S, ({f} : Set (Fin R → SpeakerStats)) by ext f; simp]
  exact MeasurableSet.biUnion (Set.to_countable S) fun f _ => hsing f

/-- Borel measurability of the exact forgetting Epoch ERM level solver `chooseEpochLevels`. -/
theorem measurable_chooseEpochLevels {H : Type} {R : ℕ} {β : Type*} [MeasurableSpace β]
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {stats : β → Fin R → SpeakerStats} (hstats : Measurable stats) :
    Measurable fun x => chooseEpochLevels cfg p (stats x) :=
  (Measurable.of_discrete (f := chooseEpochLevels cfg p)).comp hstats

/-- `chooseCumLevels` is measurable in the statistics, for a fixed number of blocks. -/
private theorem measurable_chooseCumLevels_stats {H : Type} {R : ℕ}
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (n : ℕ) :
    Measurable fun s : Fin R → SpeakerStats => chooseCumLevels cfg p n s :=
  Measurable.of_discrete

/-- `chooseCumLevels` is measurable in the statistics and the number of blocks together. -/
private theorem measurable_chooseCumLevels_joint {H : Type} {R : ℕ}
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) :
    Measurable fun q : (Fin R → SpeakerStats) × ℕ => chooseCumLevels cfg p q.2 q.1 :=
  measurable_from_prod_countable_left fun n => measurable_chooseCumLevels_stats cfg p n

/-- Borel measurability of `chooseCumLevels`. -/
theorem measurable_chooseCumLevels {H : Type} {R : ℕ} {β : Type*} [MeasurableSpace β]
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {blocks : β → ℕ}
    {stats : β → Fin R → SpeakerStats} (hblocks : Measurable blocks) (hstats : Measurable stats) :
    Measurable fun x => chooseCumLevels cfg p (blocks x) (stats x) := by
  have h := (measurable_chooseCumLevels_joint cfg p).comp (hstats.prodMk hblocks)
  exact h

/-- Borel measurability of `syncFor` for a fixed destination host `dst`. -/
theorem measurable_syncFor {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {st : β → HostState H R ℝ} (hst : Measurable st) (dst : H) :
    Measurable fun x => syncFor cfg p (st x) dst := by
  unfold syncFor
  have hbd := (measurable_pi_apply dst).comp (hs_blue.comp hst)
  have hfresh := measurable_freshEdges p.adaptTime (hs_blueRef.comp hst) (hs_edges.comp hst)
  exact si_mk hbd.fst hbd.snd (hs_blueRef.comp hst)
    (measurable_const_list_map (List.finRange R) fun r =>
      measurable_const.prodMk ((measurable_pi_apply r).comp (hs_levels.comp hst)))
    (hs_epochId.comp hst)
    (measurable_option_isSome (measurable_edgeLookup hfresh cfg.sender dst))

/-- Borel measurability of `applySync`. -/
theorem measurable_applySync {H : Type} {R : ℕ} {β : Type*}
    [MeasurableSpace H] [MeasurableSpace β]
    {st : β → HostState H R ℝ} {info : β → SyncInfo R ℝ}
    (hst : Measurable st) (hinfo : Measurable info) :
    Measurable fun x => applySync (st x) (info x) := by
  let accept : β → Bool := fun x =>
    ((st x).sync).elim true fun prev =>
      !prev.ready || ((info x).ready && decide (prev.refTime ≤ (info x).refTime))
  have haccept : Measurable accept := by
    refine measurable_option_elim measurable_const ?_ (hs_sync.comp hst)
    have hnot : Measurable fun q : β × SyncInfo R ℝ => !q.2.ready :=
      (Measurable.of_discrete (f := Bool.not)).comp (si_ready.comp measurable_snd)
    have hle : Measurable fun q : β × SyncInfo R ℝ => decide (q.2.refTime ≤ (info q.1).refTime) :=
      measurable_decide (measurableSet_le (si_ref.comp measurable_snd)
        (si_ref.comp (hinfo.comp measurable_fst)))
    have hand : Measurable fun q : β × SyncInfo R ℝ =>
        (info q.1).ready && decide (q.2.refTime ≤ (info q.1).refTime) :=
      (Measurable.of_discrete (f := fun ab : Bool × Bool => ab.1 && ab.2)).comp
        ((si_ready.comp (hinfo.comp measurable_fst)).prodMk hle)
    exact (Measurable.of_discrete (f := fun ab : Bool × Bool => ab.1 || ab.2)).comp
      (hnot.prodMk hand)
  have hrot : MeasurableSet {x | (st x).epochId < (info x).epochId} :=
    measurableSet_lt (hs_epochId.comp hst) (si_epochId.comp hinfo)
  have hlvls : Measurable fun x =>
      (info x).levels.foldl (fun f y => Function.update f y.1 y.2) (st x).levels :=
    measurable_list_foldl (measurable_function_update (measurable_snd.comp measurable_fst)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
      (hs_levels.comp hst) (si_levels.comp hinfo)
  have hready := (Measurable.of_discrete (f := fun ab : Bool × Bool => ab.1 || ab.2)).comp
    ((hs_ready.comp hst).prodMk (si_ready.comp hinfo))
  have hupd : Measurable fun x =>
      ({ st x with
          sync := some (info x)
          ready := (st x).ready || (info x).ready
          epochId := if (st x).epochId < (info x).epochId then (info x).epochId else (st x).epochId
          levels := if (st x).epochId < (info x).epochId
            then (info x).levels.foldl (fun f y => Function.update f y.1 y.2) (st x).levels
            else (st x).levels } :
        HostState H R ℝ) := by
    refine hs_with (h1b := ?_) (h4a := ?_) (h4b := ?_) <;> dsimp only
    · exact (hs_blue.comp hst).prodMk ((hs_blueRef.comp hst).prodMk
        ((measurable_some.comp hinfo).prodMk hready))
    · exact (Measurable.ite hrot (si_epochId.comp hinfo) (hs_epochId.comp hst)).prodMk
        ((hs_epochStart.comp hst).prodMk (hs_epochStats.comp hst))
    · exact (Measurable.ite hrot hlvls (hs_levels.comp hst)).prodMk
        ((hs_lastPlayed.comp hst).prodMk (hs_lqr.comp hst))
  have hkeep : Measurable fun x =>
      ({ st x with
          epochId := if (st x).epochId < (info x).epochId then (info x).epochId else (st x).epochId
          levels := if (st x).epochId < (info x).epochId
            then (info x).levels.foldl (fun f y => Function.update f y.1 y.2) (st x).levels
            else (st x).levels } :
        HostState H R ℝ) := by
    refine hs_with (h4a := ?_) (h4b := ?_) <;> dsimp only
    · exact (Measurable.ite hrot (si_epochId.comp hinfo) (hs_epochId.comp hst)).prodMk
        ((hs_epochStart.comp hst).prodMk (hs_epochStats.comp hst))
    · exact (Measurable.ite hrot hlvls (hs_levels.comp hst)).prodMk
        ((hs_lastPlayed.comp hst).prodMk (hs_lqr.comp hst))
  rw [show (fun x => applySync (st x) (info x))
      = fun x => if accept x then
          { st x with
            sync := some (info x)
            ready := (st x).ready || (info x).ready
            epochId := if (st x).epochId < (info x).epochId then (info x).epochId
              else (st x).epochId
            levels := if (st x).epochId < (info x).epochId
              then (info x).levels.foldl (fun f y => Function.update f y.1 y.2) (st x).levels
              else (st x).levels }
        else
          { st x with
            epochId := if (st x).epochId < (info x).epochId then (info x).epochId
              else (st x).epochId
            levels := if (st x).epochId < (info x).epochId
              then (info x).levels.foldl (fun f y => Function.update f y.1 y.2) (st x).levels
              else (st x).levels } by
    funext x; unfold applySync; cases h : (st x).sync <;> simp [h, accept]]
  exact measurable_cond haccept hupd hkeep

/-- Borel measurability of `offsetFromSender`. -/
theorem measurable_offsetFromSender {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [MeasurableSpace H] [MeasurableSpace β]
    (cfg : ToldConfig H R ℝ) (h : H) {st : β → HostState H R ℝ} {t : β → ℝ}
    (hst : Measurable st) (ht : Measurable t) :
    Measurable fun x => offsetFromSender cfg h (st x) (t x) := by
  rw [show (fun x => offsetFromSender cfg h (st x) (t x))
      = fun x => if h = cfg.sender then 0
          else ((st x).sync).elim 0 fun s => s.off + s.slope * ((t x - s.off) - s.refTime) by
    funext x; unfold offsetFromSender
    by_cases hh : h = cfg.sender
    · simp only [hh, ↓reduceIte]
    · simp only [hh, ↓reduceIte]; cases (st x).sync <;> rfl]
  by_cases hh : h = cfg.sender
  · simp only [hh, ↓reduceIte]; exact measurable_const
  · simp only [hh, ↓reduceIte]
    refine measurable_option_elim measurable_const ?_ (hs_sync.comp hst)
    exact (si_off.comp measurable_snd).add ((si_slope.comp measurable_snd).mul
      (((ht.comp measurable_fst).sub (si_off.comp measurable_snd)).sub
        (si_ref.comp measurable_snd)))

/-- Borel measurability of `nextTimer Int.floor`. -/
theorem measurable_nextTimer {β : Type*} [MeasurableSpace β] (tick : ℝ)
    {now : β → ℝ} (hnow : Measurable now) :
    Measurable fun x => nextTimer Int.floor tick (now x) := by
  unfold nextTimer
  exact ((Measurable.of_discrete (f := fun z : ℤ => ((z + 1 : ℤ) : ℝ))).comp
    (Int.measurable_floor.comp (hnow.div_const tick))).mul_const tick

/-! ### 3.4 Playability, regulator playout, and per-lane egress gate -/

/-- Borel measurability of `candPlayable Nat.floor`. -/
theorem measurable_candPlayable {β : Type*} [MeasurableSpace β] (lookahead : ℕ+)
    {ranges : β → List (ℕ × ℕ)} {cand : β → ℝ}
    (hranges : Measurable ranges) (hcand : Measurable cand) :
    Measurable fun x => candPlayable Nat.floor lookahead (ranges x) (cand x) := by
  unfold candPlayable
  have hfl : Measurable fun x => Nat.floor (cand x) := Nat.measurable_floor.comp hcand
  have hcl : Measurable fun x =>
      if ((Nat.floor (cand x) : ℕ) : ℝ) = cand x then Nat.floor (cand x)
      else Nat.floor (cand x) + 1 :=
    Measurable.ite (measurableSet_eq_fun (measurable_natCast hfl) hcand)
      hfl (hfl.add measurable_const)
  have hlo : Measurable fun x => Nat.floor (cand x) + 1 - (lookahead : ℕ) :=
    (hfl.add measurable_const).sub measurable_const
  have hhi : Measurable fun x =>
      (if ((Nat.floor (cand x) : ℕ) : ℝ) = cand x then Nat.floor (cand x)
        else Nat.floor (cand x) + 1) + (lookahead : ℕ) - 1 :=
    (hcl.add measurable_const).sub measurable_const
  exact Measurable.ite (measurableSet_lt hcand measurable_const) measurable_const
    ((Measurable.of_discrete (f := fun t : List (ℕ × ℕ) × ℕ × ℕ => heldAll t.1 t.2.1 t.2.2)).comp
      (hranges.prodMk (hlo.prodMk hhi)))

/-- Borel measurability of `ageBounded`. -/
theorem measurable_ageBounded {β : Type*} [MeasurableSpace β]
    (rate : ℝ) (capBlock lookahead : ℕ) (maxLat : ℝ)
    {capRef : β → Option (ℕ × ℝ × ℝ)} {cand : β → ℝ}
    (hcap : Measurable capRef) (hcand : Measurable cand) :
    Measurable fun x => ageBounded rate capBlock lookahead maxLat (capRef x) (cand x) := by
  rw [show (fun x => ageBounded rate capBlock lookahead maxLat (capRef x) (cand x))
      = fun x => (capRef x).elim false fun c =>
          decide ((c.1 : ℝ) ≤ cand x + (maxLat + 1) * rate
            ∧ cand x ≤ (c.1 : ℝ) + capBlock + lookahead) by
    funext x; unfold ageBounded; cases capRef x <;> rfl]
  refine measurable_option_elim measurable_const ?_ hcap
  have href : Measurable fun p : β × (ℕ × ℝ × ℝ) => (p.2.1 : ℝ) :=
    measurable_natCast (measurable_fst.comp measurable_snd)
  have hx : Measurable fun p : β × (ℕ × ℝ × ℝ) => cand p.1 := hcand.comp measurable_fst
  exact measurable_decide ((measurableSet_le href (hx.add measurable_const)).inter
    (measurableSet_le hx ((href.add measurable_const).add measurable_const)))

private theorem measurable_playStep {β : Type*} [MeasurableSpace β] (gE g u : ℝ)
    {y : β → ℝ} {s : β → ℝ × ℝ} (hy : Measurable y) (hs : Measurable s) :
    Measurable fun x => playStep gE g u (y x) (s x) := by
  unfold playStep clampPace
  have hcl : Measurable fun x =>
      max (-u) (min u ((s x).2 + (gE * (y x - (s x).1) - g * (s x).2))) :=
    measurable_const.max (measurable_const.min
      (hs.snd.add ((measurable_const.mul (hy.sub hs.fst)).sub (measurable_const.mul hs.snd))))
  exact ((hs.fst.add measurable_const).add hcl).prodMk hcl

/-- Borel measurability of one sample playout step `playSample`. -/
theorem measurable_playSample {β : Type*} [MeasurableSpace β] (p : ProtocolParams ℝ)
    {guard : β → ℝ → Bool} {target : β → ℝ} {k : β → ℕ}
    {acc : β → Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)}
    (hguard : Measurable (Function.uncurry guard))
    (htarget : Measurable target) (hk : Measurable k) (hacc : Measurable acc) :
    Measurable fun x => playSample p (guard x) (target x) (k x) (acc x) := by
  let cand : β → ℝ × ℝ := fun x =>
    (acc x).1.elim (max 0 (target x), (0 : ℝ)) fun kx =>
      if k x = kx.1 + 1 then
        playStep p.gainE p.gain p.speedBound (target x) (kx.2, (acc x).2.1.2)
      else (max (kx.2 + 1 + p.speedBound) (max 0 (target x)), 0)
  rw [show (fun x => playSample p (guard x) (target x) (k x) (acc x))
      = fun x => if guard x (cand x).1
          then (some (k x, (cand x).1), cand x, (acc x).2.2 ++ [(k x, (cand x).1)])
          else acc x by
    funext x; unfold playSample; cases h1 : (acc x).1 with
    | none => simp [h1, cand]
    | some kx => rcases kx with ⟨k', y⟩; simp [h1, cand]]
  have hcand : Measurable cand := by
    refine measurable_option_elim ((measurable_const.max htarget).prodMk measurable_const) ?_
      hacc.fst
    exact Measurable.ite
      (measurableSet_eq_fun (hk.comp measurable_fst)
        (measurable_snd.fst.add (measurable_const (a := (1 : ℕ)))))
      (measurable_playStep p.gainE p.gain p.speedBound (htarget.comp measurable_fst)
        (measurable_snd.snd.prodMk (hacc.comp measurable_fst).snd.fst.snd))
      ((((measurable_snd.snd.add measurable_const).add measurable_const).max
        (measurable_const.max (htarget.comp measurable_fst))).prodMk
        measurable_const)
  exact measurable_cond (hguard.comp (measurable_id.prodMk hcand.fst))
    ((measurable_some.comp (hk.prodMk hcand.fst)).prodMk (hcand.prodMk
      (measurable_list_append hacc.snd.snd (measurable_list_cons (hk.prodMk hcand.fst)
        measurable_const)))) hacc

/-- Borel measurability of block playout `playBlock`. -/
theorem measurable_playBlock {β : Type*} [MeasurableSpace β] (p : ProtocolParams ℝ)
    {guard : β → ℝ → Bool} {target : β → ℕ → ℝ}
    {last : β → Option (ℕ × ℝ)} {lqr : β → ℝ × ℝ} {outputs : β → List ℕ}
    (hguard : Measurable (Function.uncurry guard))
    (htarget : Measurable (Function.uncurry target))
    (hlast : Measurable last) (hlqr : Measurable lqr) (houts : Measurable outputs) :
    Measurable fun x => playBlock p (guard x) (target x) (last x) (lqr x) (outputs x) :=
  measurable_list_foldl
    (measurable_playSample p (hguard.comp (measurable_fst.fst.fst.prodMk measurable_snd))
      (htarget.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd measurable_fst.snd)
    (hlast.prodMk (hlqr.prodMk measurable_const)) houts

private theorem measurable_playCandPos {β : Type*} [MeasurableSpace β] (p : ProtocolParams ℝ)
    {target : β → ℝ} {k : β → ℕ} {acc : β → Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)}
    (htarget : Measurable target) (hk : Measurable k) (hacc : Measurable acc) :
    Measurable fun x => playCandPos p (target x) (k x) (acc x) := by
  rw [show (fun x => playCandPos p (target x) (k x) (acc x))
      = fun x => (acc x).1.elim (max 0 (target x)) fun kx =>
          if k x = kx.1 + 1 then
            (playStep p.gainE p.gain p.speedBound (target x) (kx.2, (acc x).2.1.2)).1
          else max (kx.2 + 1 + p.speedBound) (max 0 (target x)) by
    funext x; unfold playCandPos; cases h1 : (acc x).1 with
    | none => simp
    | some kx => rcases kx with ⟨k', y⟩; simp]
  refine measurable_option_elim (measurable_const.max htarget) ?_ hacc.fst
  exact Measurable.ite
    (measurableSet_eq_fun (hk.comp measurable_fst)
      (measurable_snd.fst.add (measurable_const (a := (1 : ℕ)))))
    (measurable_playStep p.gainE p.gain p.speedBound (htarget.comp measurable_fst)
      (measurable_snd.snd.prodMk (hacc.comp measurable_fst).snd.fst.snd)).fst
    (((measurable_snd.snd.add measurable_const).add measurable_const).max
      (measurable_const.max (htarget.comp measurable_fst)))

/-- Borel measurability of the largest position asked for, `playTop`. -/
theorem measurable_playTop {β : Type*} [MeasurableSpace β] (p : ProtocolParams ℝ)
    {guard aged : β → ℝ → Bool} {target : β → ℕ → ℝ}
    {last : β → Option (ℕ × ℝ)} {lqr : β → ℝ × ℝ} {outputs : β → List ℕ} {top : β → ℝ}
    (hguard : Measurable (Function.uncurry guard)) (haged : Measurable (Function.uncurry aged))
    (htarget : Measurable (Function.uncurry target))
    (hlast : Measurable last) (hlqr : Measurable lqr) (houts : Measurable outputs)
    (htop : Measurable top) :
    Measurable fun x =>
      playTop p (guard x) (aged x) (target x) (last x) (lqr x) (outputs x) (top x) := by
  have hc : Measurable fun q : (β × (Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) × ℝ) × ℕ =>
      playCandPos p (target q.1.1 q.2) q.2 q.1.2.1 :=
    measurable_playCandPos p (htarget.comp (measurable_fst.fst.prodMk measurable_snd))
      measurable_snd measurable_fst.snd.fst
  have hs1 : Measurable fun q : (β × (Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) × ℝ) × ℕ =>
      playSample p (guard q.1.1) (target q.1.1 q.2) q.2 q.1.2.1 :=
    measurable_playSample p
      (guard := fun q : (β × (Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) × ℝ) × ℕ => guard q.1.1)
      (hguard.comp (measurable_fst.fst.fst.prodMk measurable_snd))
      (htarget.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd
      measurable_fst.snd.fst
  have ha : Measurable fun q : (β × (Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) × ℝ) × ℕ =>
      aged q.1.1 (playCandPos p (target q.1.1 q.2) q.2 q.1.2.1) :=
    haged.comp (measurable_fst.fst.prodMk hc)
  have hs2 : Measurable fun q : (β × (Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) × ℝ) × ℕ =>
      if aged q.1.1 (playCandPos p (target q.1.1 q.2) q.2 q.1.2.1)
      then max q.1.2.2 (playCandPos p (target q.1.1 q.2) q.2 q.1.2.1) else q.1.2.2 :=
    measurable_cond ha (measurable_fst.snd.snd.max hc) measurable_fst.snd.snd
  exact (measurable_list_foldl (hs1.prodMk hs2)
    ((hlast.prodMk (hlqr.prodMk measurable_const)).prodMk htop) houts).snd

/-- Borel measurability of `neededDelay`. -/
theorem measurable_neededDelay {H : Type} {R : ℕ} {β : Type*} [MeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {st : β → HostState H R ℝ} (hst : Measurable st) (r : Fin R) {s : β → ℕ}
    (hs : Measurable s) : Measurable fun x => neededDelay cfg p (st x) r (s x) := by
  unfold neededDelay
  exact Measurable.ite
    (measurableSet_lt
      ((Measurable.of_discrete (f := fun n : ℕ => ((n * cfg.capBlock : ℕ) : ℝ))).comp hs)
      (((measurable_pi_apply r).comp (hs_needTop.comp hst)).add measurable_const))
    (((measurable_pi_apply r).comp (hs_levels.comp hst)).add measurable_const) measurable_const

/-- Borel measurability of one egress-gate step `gateStep`. -/
theorem measurable_gateStep {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ) (window : ℝ)
    {now : β → ℝ}
    {acc : β → (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ))}
    {c : β → H × Msg H R ℝ × Option (ℕ × ℕ)}
    (hnow : Measurable now) (hacc : Measurable acc) (hc : Measurable c) :
    Measurable fun x => gateStep budget cost window (now x) (acc x) (c x) := by
  unfold gateStep
  have hl : Measurable fun x => (c x).2.1.lane := msg_lane.comp hc.snd.fst
  have hlogL : Measurable fun x => (acc x).1 (c x).2.1.lane := measurable_pi_eval hacc.fst hl
  have hrecent : Measurable fun x =>
      ((acc x).1 (c x).2.1.lane (c x).1).filter fun e => decide (now x - e.1 ≤ window) :=
    measurable_list_filter (measurable_decide (measurableSet_le
      ((hnow.comp measurable_fst).sub (measurable_fst.comp measurable_snd)) measurable_const))
      (measurable_pi_eval hlogL hc.fst)
  have hcost : Measurable fun x => cost (c x).2.2 :=
    (Measurable.of_discrete (f := cost)).comp hc.snd.snd
  have hsum : Measurable fun x =>
      ((((acc x).1 (c x).2.1.lane (c x).1).filter fun e =>
        decide (now x - e.1 ≤ window)).map Prod.snd).sum :=
    (Measurable.of_discrete (f := List.sum)).comp (measurable_map_of measurable_snd hrecent)
  have hcond :=
    (measurableSet_le ((measurable_list_length hrecent).add (measurable_const (a := 1)))
      ((Measurable.of_discrete (f := fun l => (budget l).1)).comp hl)).inter
    (measurableSet_le (hsum.add hcost)
      ((Measurable.of_discrete (f := fun l => (budget l).2)).comp hl))
  have hupdPass := measurable_function_update hacc.fst hl
    (measurable_function_update hlogL hc.fst (measurable_list_append hrecent
      (measurable_list_cons (hnow.prodMk hcost) (measurable_const (a := ([] : List (ℝ × ℕ)))))))
  have hupdDrop := measurable_function_update hacc.fst hl
    (measurable_function_update hlogL hc.fst hrecent)
  exact Measurable.ite hcond
    (hupdPass.prodMk (measurable_list_append hacc.snd (measurable_list_cons hc measurable_const)))
    (hupdDrop.prodMk hacc.snd)

/-- Borel measurability of the per-lane egress gate `gateSends`. -/
theorem measurable_gateSends {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ) (window : ℝ)
    {now : β → ℝ} {log : β → Lane → H → List (ℝ × ℕ)}
    {cands : β → List (H × Msg H R ℝ × Option (ℕ × ℕ))}
    (hnow : Measurable now) (hlog : Measurable log) (hcands : Measurable cands) :
    Measurable fun x => gateSends budget cost window (now x) (log x) (cands x) :=
  measurable_list_foldl
    (measurable_gateStep budget cost window (hnow.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst) measurable_snd)
    (hlog.prodMk measurable_const) hcands

/-! ### 3.5 Event handlers and full single-event transition `stepHost` -/

private theorem measurable_stepHanded_audio {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {st : β → HostState H R ℝ} {lost : β → Bool} {b first : β → ℕ} {capRead tgtLat : β → ℝ}
    (hst : Measurable st) (hlost : Measurable lost)
    (hb : Measurable b) (hfirst : Measurable first) (hcapRead : Measurable capRead)
    (htgt : Measurable tgtLat) :
    Measurable fun x =>
      cfg.remotes.flatMap fun dst =>
        let k : ℕ := p.fecK
        let info := syncFor cfg p (st x) dst
        if lost x then []
        else
          let sys := (dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true info :
            Msg H R ℝ), b x / k, b x % k)
          let parities :=
            if (b x + 1) % k = 0 ∧ groupCached ((st x).cache.map Prod.fst) (b x) (k - 1) = true then
              (List.range p.fecParities).map fun j =>
                (dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true info :
                  Msg H R ℝ), b x / k, k + j)
            else []
          sys :: parities := by
  refine measurable_const_list_flatMap cfg.remotes fun dst => ?_
  have hinfo := measurable_syncFor cfg p hst dst
  have hdiv : Measurable fun n : ℕ => n / (p.fecK : ℕ) := Measurable.of_discrete
  have hmod : Measurable fun n : ℕ => n % (p.fecK : ℕ) := Measurable.of_discrete
  have hhead : Measurable fun x =>
      (dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true (syncFor cfg p (st x) dst) :
        Msg H R ℝ), b x / (p.fecK : ℕ), b x % (p.fecK : ℕ)) :=
    measurable_const.prodMk ((msg_audio hb hfirst hcapRead htgt measurable_const hinfo).prodMk
      ((hdiv.comp hb).prodMk (hmod.comp hb)))
  have hparList : Measurable fun x =>
      (List.range p.fecParities).map fun j =>
        (dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true (syncFor cfg p (st x) dst) :
          Msg H R ℝ), b x / (p.fecK : ℕ), (p.fecK : ℕ) + j) :=
    measurable_const_list_map (List.range p.fecParities) fun j =>
      measurable_const.prodMk ((msg_audio hb hfirst hcapRead htgt measurable_const hinfo).prodMk
        ((hdiv.comp hb).prodMk measurable_const))
  have hpar : Measurable fun x =>
      if (b x + 1) % (p.fecK : ℕ) = 0
          ∧ groupCached ((st x).cache.map Prod.fst) (b x) ((p.fecK : ℕ) - 1) = true then
        (List.range p.fecParities).map fun j =>
          (dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true (syncFor cfg p (st x) dst) :
            Msg H R ℝ), b x / (p.fecK : ℕ), (p.fecK : ℕ) + j)
      else [] := by
    have hc : Measurable fun x => decide ((b x + 1) % (p.fecK : ℕ) = 0
        ∧ groupCached ((st x).cache.map Prod.fst) (b x) ((p.fecK : ℕ) - 1) = true) :=
      (Measurable.of_discrete (f := fun q : ℕ × List ℕ => decide ((q.1 + 1) % (p.fecK : ℕ) = 0
        ∧ groupCached q.2 q.1 ((p.fecK : ℕ) - 1) = true))).comp
          (hb.prodMk (measurable_map_of measurable_fst (hs_cache.comp hst)))
    have hset : MeasurableSet {x | (b x + 1) % (p.fecK : ℕ) = 0
        ∧ groupCached ((st x).cache.map Prod.fst) (b x) ((p.fecK : ℕ) - 1) = true} := by
      have h := (measurableSet_singleton true).preimage hc
      have he : {x | (b x + 1) % (p.fecK : ℕ) = 0
          ∧ groupCached ((st x).cache.map Prod.fst) (b x) ((p.fecK : ℕ) - 1) = true}
          = (fun x => decide ((b x + 1) % (p.fecK : ℕ) = 0
            ∧ groupCached ((st x).cache.map Prod.fst) (b x) ((p.fecK : ℕ) - 1) = true))
              ⁻¹' {true} := by
        ext x
        simp
      rw [he]
      exact h
    exact Measurable.ite hset hparList measurable_const
  exact measurable_cond hlost measurable_const (measurable_list_cons hhead hpar)

/-- Borel measurability of `stepHanded`. -/
theorem measurable_stepHanded {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    {st : β → HostState H R ℝ} {now : β → ℝ} {frames : β → List (ℕ × ℝ)} {rep : β → ℝ}
    (hst : Measurable st) (hnow : Measurable now)
    (hframes : Measurable frames) (hrep : Measurable rep) :
    Measurable fun x => stepHanded cfg p h (st x) (now x) (frames x) (rep x) := by
  let b : β → ℕ := fun x => (st x).capCount
  let first : β → ℕ := fun x => ((frames x).head?.map Prod.fst).getD (b x * cfg.capBlock)
  let tgtLat : β → ℝ := fun x => ((frames x).head?.map Prod.snd).getD cfg.targetLatency
  let ring : β → List (ℕ × ℝ × ℝ) := fun x =>
    pushBounded (2 * p.devWin)
      (b x, now x, rep x - ((first x : ℝ) - ((b x * cfg.capBlock : ℕ) : ℝ)) / cfg.rate)
      (st x).capRing
  let nextCapOrig : β → Option ℝ := fun x =>
    (deviceOrigin? p.devWin (gateTol cfg.rateBound p.devWin cfg.blockDur) cfg.blockDur
      (ring x)).or (st x).lastCapOrigin
  let capRead : β → ℝ := fun x => (nextCapOrig x).getD 0 + (first x : ℝ) / cfg.rate
  let lost : β → Bool := fun x => (frames x).isEmpty
  let cache : β → List (ℕ × ℕ × ℝ × ℝ) := fun x =>
    if lost x then (st x).cache
    else pushBounded p.cacheCap (b x, first x, capRead x, tgtLat x) (st x).cache
  let stats1 : β → Fin R → SpeakerStats := fun x =>
    (cfg.speakersOn h).foldl (fun acc r =>
      let d := max (max 0 (now x - capRead x + cfg.speakerLead r + cfg.outBlockDur r
        + ((p.lookahead : ℕ) : ℝ) / cfg.rate + estDelayPad cfg)) (neededDelay cfg p (st x) r (b x))
      Function.update acc r
        (if lost x then (acc r).recordUnrecovered else (acc r).recordRecovered p.maxLat d))
      (st x).epochStats
  have hb : Measurable b := hs_capCount.comp hst
  have hlost : Measurable lost := measurable_list_isEmpty hframes
  have hfirst : Measurable first := measurable_option_getD
    ((Measurable.of_discrete (f := fun n : ℕ => n * cfg.capBlock)).comp hb)
    (measurable_option_map (measurable_fst.comp measurable_snd) (measurable_list_head? hframes))
  have htgt : Measurable tgtLat := measurable_option_getD measurable_const
    (measurable_option_map (measurable_snd.comp measurable_snd) (measurable_list_head? hframes))
  have hring : Measurable ring := measurable_pushBounded (2 * p.devWin)
    (hb.prodMk (hnow.prodMk (hrep.sub (((measurable_natCast hfirst).sub
      ((Measurable.of_discrete (f := fun n : ℕ => ((n * cfg.capBlock : ℕ) : ℝ))).comp hb)).div
        measurable_const)))) (hs_capRing.comp hst)
  have hnextCap : Measurable nextCapOrig := measurable_option_or
    (measurable_deviceOrigin? p.devWin _ _ hring) (hs_lastCapOrigin.comp hst)
  have hcapRead : Measurable capRead :=
    (measurable_option_getD measurable_const hnextCap).add
      ((measurable_natCast hfirst).div measurable_const)
  have hcache : Measurable cache := measurable_cond hlost (hs_cache.comp hst)
    (measurable_pushBounded p.cacheCap
      (hb.prodMk (hfirst.prodMk (hcapRead.prodMk htgt))) (hs_cache.comp hst))
  have hstats1 : Measurable stats1 := measurable_const_list_foldl (cfg.speakersOn h) (fun r => by
    have hd : Measurable fun q : β × (Fin R → SpeakerStats) =>
        max (max 0 (now q.1 - capRead q.1 + cfg.speakerLead r + cfg.outBlockDur r
          + ((p.lookahead : ℕ) : ℝ) / cfg.rate + estDelayPad cfg))
          (neededDelay cfg p (st q.1) r (b q.1)) :=
      (measurable_const.max
        ((((((hnow.comp measurable_fst).sub (hcapRead.comp measurable_fst)).add
          measurable_const).add measurable_const).add measurable_const).add measurable_const)).max
        (measurable_neededDelay cfg p (hst.comp measurable_fst) r (hb.comp measurable_fst))
    exact measurable_function_update measurable_snd measurable_const
      (measurable_cond (hlost.comp measurable_fst)
        ((Measurable.of_discrete (f := SpeakerStats.recordUnrecovered)).comp
          ((measurable_pi_apply r).comp measurable_snd))
        (measurable_speakerStats_recordRecovered p.maxLat
          ((measurable_pi_apply r).comp measurable_snd) hd))) (hs_epochStats.comp hst)
  have hheld := (Measurable.of_discrete (f := fun q : List (ℕ × ℕ) × List ℕ =>
    addHeld p.cacheCap q.1 q.2)).comp
      ((hs_held.comp hst).prodMk (measurable_map_of measurable_fst hframes))
  refine out_mk ?_ measurable_const
    (measurable_stepHanded_audio cfg p hst hlost hb hfirst hcapRead htgt) measurable_const
  refine hs_with (h2 := ?_) (h3a := ?_) (h3b := ?_) (h4a := ?_) <;> dsimp only
  · exact hring.prodMk ((hb.add measurable_const).prodMk (hnextCap.prodMk
      ((hs_outRing.comp hst).prodMk ((hs_outCount.comp hst).prodMk (hs_lastSpkOrigin.comp hst)))))
  · exact hcache.prodMk hheld
  · exact (measurable_some.comp (hfirst.prodMk (hcapRead.prodMk htgt))).prodMk
      ((hs_rxMax.comp hst).prodMk ((hs_rxSeen.comp hst).prodMk (hs_missing.comp hst)))
  · exact (hs_epochId.comp hst).prodMk ((hs_epochStart.comp hst).prodMk hstats1)

private theorem measurable_stepAsked_fixed {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [MeasurableSpace H] [MeasurableSpace β]
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H) (r0 : Fin R)
    {st : β → HostState H R ℝ} {now : β → ℝ} {outputs : β → List ℕ} {rep : β → ℝ}
    (hst : Measurable st) (hnow : Measurable now)
    (houts : Measurable outputs) (hrep : Measurable rep) :
    Measurable fun x => stepAsked Nat.floor cfg p h (st x) (now x) r0 (outputs x) (rep x) := by
  let b : β → ℕ := fun x => (st x).outCount r0
  let first : β → ℕ := fun x => (outputs x).head?.getD 0
  let ring : β → List (ℕ × ℝ × ℝ) := fun x => pushBounded (2 * p.devWin)
    (b x, now x, rep x - ((first x : ℝ) - ((b x * cfg.outBlock r0 : ℕ) : ℝ)) / cfg.rate)
    ((st x).outRing r0)
  let nextSpkOrig : β → Option ℝ := fun x =>
    (deviceOrigin? p.devWin (gateTol cfg.rateBound p.devWin (cfg.outBlockDur r0))
      (cfg.outBlockDur r0) (ring x)).or ((st x).lastSpkOrigin r0)
  let origin : β → ℝ := fun x => (nextSpkOrig x).getD 0
  let guard : β → ℝ → Bool := fun x y =>
    (decide (h = cfg.sender) || (st x).ready) && candPlayable Nat.floor p.lookahead (st x).held y
      && ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat (st x).capRef y
  let target : β → ℕ → ℝ := fun x j => ((st x).capRef).elim (0 : ℝ) fun c =>
    let outRead := origin x + (j : ℝ) / cfg.rate
    (c.1 : ℝ) + (outRead - offsetFromSender cfg h (st x) outRead - c.2.1
      - (st x).levels r0) * cfg.rate
  let aged : β → ℝ → Bool := fun x y =>
    ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat (st x).capRef y
  rw [show (fun x => stepAsked Nat.floor cfg p h (st x) (now x) r0 (outputs x) (rep x))
      = fun x =>
          let pb := playBlock p (guard x) (target x) ((st x).lastPlayed r0) ((st x).lqr r0)
            (outputs x)
          ⟨{ st x with outRing := Function.update (st x).outRing r0 (ring x)
                       outCount := Function.update (st x).outCount r0 (b x + 1)
                       lastSpkOrigin := Function.update (st x).lastSpkOrigin r0 (nextSpkOrig x)
                       lastPlayed := Function.update (st x).lastPlayed r0 pb.1
                       lqr := Function.update (st x).lqr r0 pb.2.1
                       needTop := Function.update (st x).needTop r0
                         (playTop p (guard x) (aged x) (target x) ((st x).lastPlayed r0)
                           ((st x).lqr r0) (outputs x) ((st x).needTop r0)) },
            [], [], pb.2.2⟩ by
    funext x; unfold stepAsked; cases hcr : (st x).capRef with
    | none => simp [hcr, b, first, ring, nextSpkOrig, origin, guard, aged, target]
    | some c =>
        rcases c with ⟨ref, refRead, tgt⟩
        simp [hcr, b, first, ring, nextSpkOrig, origin, guard, aged, target]]
  have hb : Measurable b := (measurable_pi_apply r0).comp (hs_outCount.comp hst)
  have hfirst : Measurable first := measurable_option_getD measurable_const
    (measurable_list_head? houts)
  have hring : Measurable ring := measurable_pushBounded (2 * p.devWin)
    (hb.prodMk (hnow.prodMk (hrep.sub (((measurable_natCast hfirst).sub
      ((Measurable.of_discrete (f := fun n : ℕ => ((n * cfg.outBlock r0 : ℕ) : ℝ))).comp hb)).div
        measurable_const)))) ((measurable_pi_apply r0).comp (hs_outRing.comp hst))
  have hnextSpk : Measurable nextSpkOrig := measurable_option_or
    (measurable_deviceOrigin? p.devWin _ _ hring)
    ((measurable_pi_apply r0).comp (hs_lastSpkOrigin.comp hst))
  have horig : Measurable origin := measurable_option_getD measurable_const hnextSpk
  have hguard : Measurable (Function.uncurry guard) :=
    (Measurable.of_discrete (f := fun ab : (Bool × Bool) × Bool =>
      (decide (h = cfg.sender) || ab.1.1) && ab.1.2 && ab.2)).comp
      (((hs_ready.comp (hst.comp measurable_fst)).prodMk (measurable_candPlayable p.lookahead
        (hs_held.comp (hst.comp measurable_fst)) measurable_snd)).prodMk
        (measurable_ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
          (hs_capRef.comp (hst.comp measurable_fst)) measurable_snd))
  have htarget : Measurable (Function.uncurry target) := by
    refine measurable_option_elim measurable_const ?_ (hs_capRef.comp (hst.comp measurable_fst))
    have houtRead : Measurable fun u : (β × ℕ) × (ℕ × ℝ × ℝ) =>
        origin u.1.1 + (u.1.2 : ℝ) / cfg.rate :=
      (horig.comp measurable_fst.fst).add
        ((measurable_natCast measurable_fst.snd).div measurable_const)
    exact (measurable_natCast measurable_snd.fst).add
      ((((houtRead.sub
            (measurable_offsetFromSender cfg h (hst.comp measurable_fst.fst) houtRead)).sub
          measurable_snd.snd.fst).sub
        ((measurable_pi_apply r0).comp (hs_levels.comp (hst.comp measurable_fst.fst)))).mul
          measurable_const)
  have hpb := measurable_playBlock p hguard htarget
    ((measurable_pi_apply r0).comp (hs_lastPlayed.comp hst))
    ((measurable_pi_apply r0).comp (hs_lqr.comp hst)) houts
  have haged : Measurable (Function.uncurry aged) :=
    measurable_ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
      (hs_capRef.comp (hst.comp measurable_fst)) measurable_snd
  have htop := measurable_playTop p hguard haged htarget
    ((measurable_pi_apply r0).comp (hs_lastPlayed.comp hst))
    ((measurable_pi_apply r0).comp (hs_lqr.comp hst)) houts
    ((measurable_pi_apply r0).comp (hs_needTop.comp hst))
  refine out_mk ?_ measurable_const measurable_const hpb.snd.snd
  refine hs_with (h2 := ?_) (h4b := ?_) (h6 := ?_) <;> dsimp only
  · exact (hs_capRing.comp hst).prodMk ((hs_capCount.comp hst).prodMk
      ((hs_lastCapOrigin.comp hst).prodMk
        ((measurable_function_update (hs_outRing.comp hst) measurable_const hring).prodMk
          ((measurable_function_update (hs_outCount.comp hst) measurable_const
              (hb.add measurable_const)).prodMk
            (measurable_function_update (hs_lastSpkOrigin.comp hst) measurable_const hnextSpk)))))
  · exact (hs_levels.comp hst).prodMk
      ((measurable_function_update (hs_lastPlayed.comp hst) measurable_const hpb.fst).prodMk
        (measurable_function_update (hs_lqr.comp hst) measurable_const hpb.snd.fst))
  · exact measurable_function_update (hs_needTop.comp hst) measurable_const htop

/-- Borel measurability of `stepAsked`. -/
theorem measurable_stepAsked {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [MeasurableSpace H] [MeasurableSpace β]
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    {st : β → HostState H R ℝ} {now : β → ℝ} {r : β → Fin R}
    {outputs : β → List ℕ} {rep : β → ℝ}
    (hst : Measurable st) (hnow : Measurable now) (hr : Measurable r)
    (houts : Measurable outputs) (hrep : Measurable rep) :
    Measurable fun x => stepAsked Nat.floor cfg p h (st x) (now x) (r x) (outputs x) (rep x) :=
  (measurable_from_prod_countable_left
    (f := fun q : β × Fin R =>
      stepAsked Nat.floor cfg p h (st q.1) (now q.1) q.2 (outputs q.1) (rep q.1))
    fun r0 => measurable_stepAsked_fixed cfg p h r0 hst hnow houts hrep).comp
      (measurable_id.prodMk hr)

private theorem hs_setBlue {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {st : β → HostState H R ℝ} {now : β → ℝ} {u v : β → H} {e : β → EdgeEst ℝ}
    (hst : Measurable st) (hnow : Measurable now)
    (hu : Measurable u) (hv : Measurable v) (he : Measurable e) :
    Measurable fun x =>
      let edges := setEdge (st x).edges (u x) (v x) (e x)
      ({ st x with edges := edges, blue := blueSolve cfg p edges (now x),
                   blueRef := now x } : HostState H R ℝ) := by
  have hedges := measurable_setEdge (hs_edges.comp hst) hu hv he
  refine hs_with (h1a := ?_) (h1b := ?_) <;> dsimp only
  · exact (hs_log.comp hst).prodMk ((hs_ticking.comp hst).prodMk
      ((hs_probes.comp hst).prodMk hedges))
  · exact (measurable_blueSolve cfg p hedges hnow).prodMk
      (hnow.prodMk ((hs_sync.comp hst).prodMk (hs_ready.comp hst)))

private theorem measurable_edgeLookup_right {H : Type} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] {edges : β → List (H × H × EdgeEst ℝ)} (hedges : Measurable edges)
    (u : H) {v : β → H} (hv : Measurable v) :
    Measurable fun x => edgeLookup (edges x) u (v x) :=
  (measurable_from_prod_countable_left
    (f := fun q : β × H => edgeLookup (edges q.1) u q.2)
    fun v0 => measurable_edgeLookup hedges u v0).comp (measurable_id.prodMk hv)

private theorem measurable_syncFor_var {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {st : β → HostState H R ℝ} {dst : β → H} (hst : Measurable st) (hdst : Measurable dst) :
    Measurable fun x => syncFor cfg p (st x) (dst x) :=
  (measurable_from_prod_countable_left
    (f := fun q : β × H => syncFor cfg p (st q.1) q.2)
    fun d0 => measurable_syncFor cfg p hst d0).comp (measurable_id.prodMk hdst)

/-- Borel measurability of `receivePong`. -/
theorem measurable_receivePong {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    {origin : β → H} {st : β → HostState H R ℝ} {now : β → ℝ} {sample : β → EdgeObs ℝ}
    (horigin : Measurable origin) (hst : Measurable st)
    (hnow : Measurable now) (hsample : Measurable sample) :
    Measurable fun x => receivePong cfg p h (origin x) (st x) (now x) (sample x) := by
  let kept : β → List (EdgeObs ℝ) := fun x =>
    ((st x).probes (origin x) ++ [sample x]).filter fun y =>
      decide (now x - p.adaptTime ≤ y.sendTime)
  let st1 : β → HostState H R ℝ := fun x =>
    { st x with
      probes := Function.update (st x).probes (origin x)
        ((kept x).drop ((kept x).length - p.probeCap)) }
  have hkept : Measurable kept := measurable_list_filter
    (measurable_decide (measurableSet_le ((hnow.comp measurable_fst).sub measurable_const)
      (eo_send.comp measurable_snd)))
    (measurable_list_append (measurable_pi_eval (hs_probes.comp hst) horigin)
      (measurable_list_cons hsample measurable_const))
  have hprobesNew := measurable_function_update (hs_probes.comp hst) horigin
    (measurable_list_drop hkept ((measurable_list_length hkept).sub
      (measurable_const (a := p.probeCap))))
  have hst1 : Measurable st1 := by
    dsimp only [st1]; refine hs_with (h1a := ?_); dsimp only
    exact (hs_log.comp hst).prodMk ((hs_ticking.comp hst).prodMk
      (hprobesNew.prodMk (hs_edges.comp hst)))
  let wasReady : β → Bool := fun x =>
    (edgeLookup (freshEdges p.adaptTime (st x).blueRef (st x).edges) cfg.sender (origin x)).isSome
  have hwasReady : Measurable wasReady := measurable_option_isSome
    (measurable_edgeLookup_right
      (measurable_freshEdges p.adaptTime (hs_blueRef.comp hst) (hs_edges.comp hst))
      cfg.sender horigin)
  rw [show (fun x => receivePong cfg p h (origin x) (st x) (now x) (sample x))
      = fun x => if h = cfg.sender then
          (peerEdge p (now x) ((st1 x).probes (origin x))).elim (st1 x, []) fun e =>
            let edges := setEdge (st1 x).edges h (origin x) e
            let st2 := { st1 x with edges, blue := blueSolve cfg p edges (now x), blueRef := now x }
            (st2, if !wasReady x then [(origin x, Msg.sync (syncFor cfg p st2 (origin x)))] else [])
        else (st1 x, []) by
    funext x; unfold receivePong
    by_cases hh : h = cfg.sender
    · simp only [hh, ↓reduceIte]; dsimp only [st1, kept, wasReady]
      cases peerEdge p (now x) _ <;> rfl
    · simp only [hh, ↓reduceIte]; rfl]
  by_cases hh : h = cfg.sender
  · subst hh; simp only [↓reduceIte]
    refine measurable_option_elim (hst1.prodMk measurable_const) ?_
      (measurable_peerEdge p hnow (measurable_pi_eval (hs_probes.comp hst1) horigin))
    have hst2 := hs_setBlue cfg p (hst1.comp measurable_fst) (hnow.comp measurable_fst)
      (measurable_const (a := cfg.sender)) (horigin.comp measurable_fst) measurable_snd
    exact hst2.prodMk (measurable_cond
      ((Measurable.of_discrete (f := Bool.not)).comp (hwasReady.comp measurable_fst))
      (measurable_list_cons ((horigin.comp measurable_fst).prodMk
        (msg_sync (measurable_syncFor_var cfg p hst2 (horigin.comp measurable_fst))))
        measurable_const)
      measurable_const)
  · simp only [hh, ↓reduceIte]; exact hst1.prodMk measurable_const

/-- Borel measurability of `receiveAudio`. -/
theorem measurable_receiveAudio {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [MeasurableSpace H] [MeasurableSpace β]
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    {st : β → HostState H R ℝ} {now : β → ℝ} {seq first : β → ℕ}
    {capRead tgtLat : β → ℝ} {brought : β → List ℕ}
    (hst : Measurable st) (hnow : Measurable now)
    (hseq : Measurable seq) (hfirst : Measurable first)
    (hcapRead : Measurable capRead) (htgtLat : Measurable tgtLat)
    (hbrought : Measurable brought) :
    Measurable fun x =>
      receiveAudio Nat.floor cfg p h (st x) (now x) (seq x) (first x) (capRead x) (tgtLat x)
        (brought x) := by
  let spks := cfg.speakersOn h
  let effGrace : ℕ := p.cacheCap - 1
  let D := List ℕ × Option ℕ × List ℕ × ℕ × List ℕ
  let disc : β → D := fun x =>
    ((st x).rxSeen, (st x).rxMax, (st x).missing, seq x, brought x)
  let broughtF : D → List ℕ := fun t => (t.2.2.2.2.map fun n => n / cfg.capBlock).dedup
  let startF : D → ℕ := fun t => (t.2.1.map (· + 1)).getD 0
  let topF : D → ℕ := fun t =>
    let mb := (broughtF t).foldl max t.2.2.2.1
    max mb (t.2.1.getD mb)
  let newlyF : D → List ℕ := fun t =>
    (broughtF t).filter fun s => decide (s ∉ t.1 ∧ (startF t ≤ s ∨ s ∈ t.2.2.1))
  let seenF : D → List ℕ := fun t => (t.1 ++ broughtF t).dedup
  let gapF : D → List ℕ := fun t =>
    (List.range' (startF t) (topF t + 1 - startF t)).filter fun s => decide (s ∉ seenF t)
  let openF : D → List ℕ := fun t =>
    sortNat ((t.2.2.1 ++ gapF t).filter fun s => decide (s ∉ seenF t))
  let expiredF : D → List ℕ := fun t =>
    (openF t).filter fun s => decide (s + effGrace ≤ topF t)
  have hdisc : Measurable disc := (hs_rxSeen.comp hst).prodMk
    ((hs_rxMax.comp hst).prodMk ((hs_missing.comp hst).prodMk (hseq.prodMk hbrought)))
  have hnewly : Measurable fun x => newlyF (disc x) :=
    (Measurable.of_discrete (f := newlyF)).comp hdisc
  have hexpired : Measurable fun x => expiredF (disc x) :=
    (Measurable.of_discrete (f := expiredF)).comp hdisc
  have hsAfterArr : Measurable fun x =>
      (newlyF (disc x)).foldl (fun acc (s : ℕ) =>
        let capReadS := capRead x - ((seq x : ℝ) - (s : ℝ)) * cfg.blockDur
        let netDelay := now x - offsetFromSender cfg h (st x) (now x) - capReadS
        spks.foldl (fun acc2 r =>
          let d := max (max 0 (netDelay + cfg.speakerLead r + cfg.outBlockDur r
            + ((p.lookahead : ℕ) : ℝ) / cfg.rate + estDelayPad cfg)) (neededDelay cfg p (st x) r s)
          Function.update acc2 r ((acc2 r).recordRecovered p.maxLat d)) acc) (st x).epochStats := by
    refine measurable_list_foldl ?_ (hs_epochStats.comp hst) hnewly
    refine measurable_const_list_foldl spks (fun r => ?_) measurable_fst.snd
    have hcapS : Measurable fun q : ((β × (Fin R → SpeakerStats)) × ℕ) × (Fin R → SpeakerStats)
        => capRead q.1.1.1 - ((seq q.1.1.1 : ℝ) - (q.1.2 : ℝ)) * cfg.blockDur :=
      (hcapRead.comp measurable_fst.fst.fst).sub
        (((measurable_natCast (hseq.comp measurable_fst.fst.fst)).sub
          (measurable_natCast measurable_fst.snd)).mul measurable_const)
    have hnet : Measurable fun q : ((β × (Fin R → SpeakerStats)) × ℕ) × (Fin R → SpeakerStats)
        => now q.1.1.1 - offsetFromSender cfg h (st q.1.1.1) (now q.1.1.1)
          - (capRead q.1.1.1 - ((seq q.1.1.1 : ℝ) - (q.1.2 : ℝ)) * cfg.blockDur) :=
      ((hnow.comp measurable_fst.fst.fst).sub
        (measurable_offsetFromSender cfg h (hst.comp measurable_fst.fst.fst)
          (hnow.comp measurable_fst.fst.fst))).sub hcapS
    have hd : Measurable fun q : ((β × (Fin R → SpeakerStats)) × ℕ) × (Fin R → SpeakerStats) =>
        max (max 0 (now q.1.1.1 - offsetFromSender cfg h (st q.1.1.1) (now q.1.1.1)
          - (capRead q.1.1.1 - ((seq q.1.1.1 : ℝ) - (q.1.2 : ℝ)) * cfg.blockDur)
          + cfg.speakerLead r + cfg.outBlockDur r + ((p.lookahead : ℕ) : ℝ) / cfg.rate
          + estDelayPad cfg)) (neededDelay cfg p (st q.1.1.1) r q.1.2) :=
      (measurable_const.max
        ((((hnet.add measurable_const).add measurable_const).add measurable_const).add
          measurable_const)).max
        (measurable_neededDelay cfg p (hst.comp measurable_fst.fst.fst) r measurable_fst.snd)
    exact measurable_function_update measurable_snd measurable_const
      (measurable_speakerStats_recordRecovered p.maxLat
        ((measurable_pi_apply r).comp measurable_snd) hd)
  have hsAfterExp : Measurable fun x =>
      (expiredF (disc x)).foldl (fun acc (_ : ℕ) =>
        spks.foldl (fun acc2 r =>
          Function.update acc2 r (acc2 r).recordUnrecovered) acc)
        ((newlyF (disc x)).foldl (fun acc (s : ℕ) =>
          let capReadS := capRead x - ((seq x : ℝ) - (s : ℝ)) * cfg.blockDur
          let netDelay := now x - offsetFromSender cfg h (st x) (now x) - capReadS
          spks.foldl (fun acc2 r =>
            let d := max (max 0 (netDelay + cfg.speakerLead r + cfg.outBlockDur r
              + ((p.lookahead : ℕ) : ℝ) / cfg.rate + estDelayPad cfg))
              (neededDelay cfg p (st x) r s)
            Function.update acc2 r ((acc2 r).recordRecovered p.maxLat d)) acc)
          (st x).epochStats) := by
    refine measurable_list_foldl ?_ hsAfterArr hexpired
    refine measurable_const_list_foldl spks (fun r => ?_) measurable_fst.snd
    exact measurable_function_update measurable_snd measurable_const
      ((Measurable.of_discrete (f := SpeakerStats.recordUnrecovered)).comp
        ((measurable_pi_apply r).comp measurable_snd))
  have hstats1 := measurable_cond (hs_ready.comp hst) hsAfterExp (hs_epochStats.comp hst)
  have hrxSeen := (Measurable.of_discrete (f := fun t : D =>
    (seenF t).filter fun s => decide (topF t < s + p.cacheCap))).comp hdisc
  have hrxMax := (Measurable.of_discrete (f := fun t : D => some (topF t))).comp hdisc
  have hmiss := (Measurable.of_discrete (f := fun t : D =>
    (openF t).filter fun s => decide (topF t < s + effGrace))).comp hdisc
  have hcapRef := measurable_cond
    ((Measurable.of_discrete (f := fun t : D => t.2.1.all (· ≤ t.2.2.2.1))).comp hdisc)
    (measurable_some.comp (hfirst.prodMk (hcapRead.prodMk htgtLat))) (hs_capRef.comp hst)
  unfold receiveAudio
  have hst1 : Measurable fun x =>
      ({ st x with
          rxSeen := (seenF (disc x)).filter fun s => decide (topF (disc x) < s + p.cacheCap)
          rxMax := some (topF (disc x))
          missing := (openF (disc x)).filter fun s =>
            decide (topF (disc x) < s + effGrace)
          epochStats := if (st x).ready then
              (expiredF (disc x)).foldl (fun acc (_ : ℕ) =>
                spks.foldl (fun acc2 r =>
                  Function.update acc2 r (acc2 r).recordUnrecovered) acc)
                ((newlyF (disc x)).foldl (fun acc (s : ℕ) =>
                  let capReadS := capRead x - ((seq x : ℝ) - (s : ℝ)) * cfg.blockDur
                  let netDelay := now x - offsetFromSender cfg h (st x) (now x) - capReadS
                  spks.foldl (fun acc2 r =>
                    let d := max (max 0 (netDelay + cfg.speakerLead r + cfg.outBlockDur r
                      + ((p.lookahead : ℕ) : ℝ) / cfg.rate + estDelayPad cfg))
                      (neededDelay cfg p (st x) r s)
                    Function.update acc2 r ((acc2 r).recordRecovered p.maxLat d)) acc)
                  (st x).epochStats)
            else (st x).epochStats
          capRef := if (disc x).2.1.all (· ≤ (disc x).2.2.2.1)
            then some (first x, capRead x, tgtLat x) else (st x).capRef } : HostState H R ℝ) := by
    refine hs_with (h3b := ?_) (h4a := ?_) <;> dsimp only
    · exact hcapRef.prodMk (hrxMax.prodMk (hrxSeen.prodMk hmiss))
    · exact (hs_epochId.comp hst).prodMk ((hs_epochStart.comp hst).prodMk hstats1)
  exact hst1.prodMk measurable_const

/-- Borel measurability of `receiveFeedback`. -/
theorem measurable_receiveFeedback {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {origin : β → H} {st : β → HostState H R ℝ} {now : β → ℝ} {fbEpoch : β → ℕ}
    {missing : β → List ℕ} {stats : β → List (Fin R × SpeakerStats)}
    (horigin : Measurable origin) (hst : Measurable st) (hnow : Measurable now)
    (hmiss : Measurable missing) (hstats : Measurable stats) :
    Measurable fun x =>
      receiveFeedback cfg p (origin x) (st x) (now x) (fbEpoch x) (missing x) (stats x) := by
  let mergedStats : β → Fin R → SpeakerStats := fun x =>
    (stats x).foldl (fun acc y =>
      if (acc y.1).total ≤ y.2.total then Function.update acc y.1 y.2 else acc) (st x).epochStats
  have hmerged : Measurable mergedStats :=
    (Measurable.of_discrete
      (f := fun q : List (Fin R × SpeakerStats) × (Fin R → SpeakerStats) =>
        q.1.foldl (fun (acc : Fin R → SpeakerStats) (y : Fin R × SpeakerStats) =>
          if (acc y.1).total ≤ y.2.total then Function.update acc y.1 y.2 else acc) q.2)).comp
      (hstats.prodMk (hs_epochStats.comp hst))
  let st1 : β → HostState H R ℝ := fun x => { st x with epochStats := mergedStats x }
  have hst1 : Measurable st1 := by
    dsimp only [st1]; refine hs_with (h4a := ?_); dsimp only
    exact (hs_epochId.comp hst).prodMk ((hs_epochStart.comp hst).prodMk hmerged)
  have hinfo := measurable_syncFor_var cfg p hst1 horigin
  let qAll : β → List ℕ := fun x => sortNat (missing x).dedup
  have hqAll : Measurable qAll :=
    (Measurable.of_discrete (f := fun l : List ℕ => sortNat l.dedup)).comp hmiss
  let A := List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)
  let stepF : β → A → ℕ → A := fun x acc s =>
    if acc.1.length < p.arqBatchCap ∧ !(onRetxCooldown p.retxCooldown acc.2 (now x) s) then
      ((st x).cache.find? fun e => decide (e.1 = s ∧ now x - e.2.2.1 ≤ p.maxLat)).elim acc fun e =>
        (acc.1 ++ [(origin x, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false
          (syncFor cfg p (st1 x) (origin x)), e.1 / (p.fecK : ℕ), e.1 % (p.fecK : ℕ))],
         recordRetx p.cacheCap acc.2 s (now x))
    else acc
  have hdiv : Measurable fun n : ℕ => n / (p.fecK : ℕ) := Measurable.of_discrete
  have hmod : Measurable fun n : ℕ => n % (p.fecK : ℕ) := Measurable.of_discrete
  have hstep : Measurable fun q : (β × A) × ℕ => stepF q.1.1 q.1.2 q.2 := by
    dsimp only [stepF]
    have hcool : Measurable fun q : (β × A) × ℕ =>
        onRetxCooldown p.retxCooldown q.1.2.2 (now q.1.1) q.2 := by
      unfold onRetxCooldown
      exact measurable_list_any
        (measurable_decide
          ((measurableSet_eq_countable (measurable_fst.comp measurable_snd)
              (measurable_snd.comp measurable_fst)).inter
            (measurableSet_le
              ((hnow.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).sub
                (measurable_snd.comp measurable_snd))
              measurable_const)))
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have hcond : MeasurableSet {q : (β × A) × ℕ |
        q.1.2.1.length < p.arqBatchCap
          ∧ (!(onRetxCooldown p.retxCooldown q.1.2.2 (now q.1.1) q.2)) = true} :=
      (measurableSet_lt (measurable_list_length (measurable_fst.comp (measurable_snd.comp
          measurable_fst))) measurable_const).inter
        ((measurableSet_singleton true).preimage
          ((Measurable.of_discrete (f := Bool.not)).comp hcool))
    have hfind : Measurable fun q : (β × A) × ℕ =>
        (st q.1.1).cache.find? fun e => decide (e.1 = q.2 ∧ now q.1.1 - e.2.2.1 ≤ p.maxLat) :=
      measurable_list_find?
        (measurable_decide
          ((measurableSet_eq_fun (measurable_fst.comp measurable_snd)
              (measurable_snd.comp measurable_fst)).inter
            (measurableSet_le
              ((hnow.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).sub
                measurable_snd.snd.snd.fst)
              measurable_const)))
        (hs_cache.comp (hst.comp (measurable_fst.comp measurable_fst)))
    have hrec : Measurable fun r : ((β × A) × ℕ) × (ℕ × ℕ × ℝ × ℝ) =>
        recordRetx p.cacheCap r.1.1.2.2 r.1.2 (now r.1.1.1) := by
      unfold recordRetx pushBounded
      have hfilt : Measurable fun r : ((β × A) × ℕ) × (ℕ × ℕ × ℝ × ℝ) =>
          r.1.1.2.2.filter fun e => !decide (e.1 = r.1.2) :=
        measurable_list_filter
          ((Measurable.of_discrete (f := Bool.not)).comp
            (measurable_decide (measurableSet_eq_countable (measurable_fst.comp measurable_snd)
              (measurable_snd.comp (measurable_fst.comp measurable_fst)))))
          (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      have happ : Measurable fun r : ((β × A) × ℕ) × (ℕ × ℕ × ℝ × ℝ) =>
          (r.1.1.2.2.filter fun e => !decide (e.1 = r.1.2)) ++ [(r.1.2, now r.1.1.1)] :=
        measurable_list_append hfilt
          (measurable_list_cons
            ((measurable_snd.comp measurable_fst).prodMk
              (hnow.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))))
            (measurable_const (a := ([] : List (ℕ × ℝ)))))
      exact measurable_list_drop happ
        (((measurable_list_length hfilt).add measurable_const).sub measurable_const)
    have hsome : Measurable fun r : ((β × A) × ℕ) × (ℕ × ℕ × ℝ × ℝ) =>
        (r.1.1.2.1 ++ [(origin r.1.1.1, (Msg.audio r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 false
            (syncFor cfg p (st1 r.1.1.1) (origin r.1.1.1)) : Msg H R ℝ),
            r.2.1 / (p.fecK : ℕ), r.2.1 % (p.fecK : ℕ))],
         recordRetx p.cacheCap r.1.1.2.2 r.1.2 (now r.1.1.1)) :=
      (measurable_list_append
        (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
        (measurable_list_cons ((horigin.comp (measurable_fst.comp (measurable_fst.comp
            measurable_fst))).prodMk
          ((msg_audio measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd.fst
              measurable_snd.snd.snd.snd measurable_const
              (hinfo.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))).prodMk
            ((hdiv.comp measurable_snd.fst).prodMk (hmod.comp measurable_snd.fst))))
          (measurable_const (a := [])))).prodMk hrec
    exact Measurable.ite hcond
      (measurable_option_elim (measurable_snd.comp measurable_fst) hsome hfind)
      (measurable_snd.comp measurable_fst)
  have hinit : Measurable fun x =>
      (([] : List (H × Msg H R ℝ × ℕ × ℕ)), (st x).lastRetx (origin x)) :=
    measurable_const.prodMk (measurable_pi_eval (hs_lastRetx.comp hst) horigin)
  have hres0 : Measurable fun x => (qAll x).foldl (stepF x) ([], (st x).lastRetx (origin x)) :=
    measurable_list_foldl hstep hinit hqAll
  let paced : β → Bool := fun x =>
    ((st x).log .audioRetx (origin x)).all fun e => decide (3 * p.tick / 4 ≤ now x - e.1)
  have hpaced : Measurable paced := by
    have hlog : Measurable fun x => (st x).log .audioRetx (origin x) :=
      measurable_pi_eval (measurable_pi_eval (hs_log.comp hst) measurable_const) horigin
    have hq : Measurable fun q : β × (ℝ × ℕ) => !decide (3 * p.tick / 4 ≤ now q.1 - q.2.1) :=
      (measurable_of_countable Bool.not).comp (measurable_decide (measurableSet_le measurable_const
        ((hnow.comp measurable_fst).sub measurable_snd.fst)))
    have heq : paced = fun x =>
        !((st x).log .audioRetx (origin x)).any
          fun e => !decide (3 * p.tick / 4 ≤ now x - e.1) := by
      funext x; dsimp only [paced]
      induction ((st x).log .audioRetx (origin x)) with
      | nil => rfl
      | cons a l ih => simp [List.all_cons, List.any_cons, ih]
    rw [heq]
    exact (measurable_of_countable Bool.not).comp (measurable_list_any hq hlog)
  let res : β → A := fun x =>
    if paced x then (qAll x).foldl (stepF x) ([], (st x).lastRetx (origin x))
    else ([], (st x).lastRetx (origin x))
  have hres : Measurable res :=
    Measurable.ite ((measurableSet_singleton true).preimage hpaced) hres0 hinit
  have hst2 : Measurable fun x =>
      ({ st1 x with lastRetx := Function.update (st1 x).lastRetx (origin x) (res x).2 } :
        HostState H R ℝ) := by
    refine hs_with (h5 := ?_); dsimp only
    exact measurable_function_update (hs_lastRetx.comp hst1) horigin hres.snd
  suffices h : (fun x => receiveFeedback cfg p (origin x) (st x) (now x) (fbEpoch x) (missing x)
      (stats x))
      = fun x =>
          ({ st1 x with lastRetx := Function.update (st1 x).lastRetx (origin x) (res x).2 },
           (res x).1) by
    rw [h]; exact hst2.prodMk hres.fst
  funext x
  unfold receiveFeedback
  dsimp only [res, st1, mergedStats, qAll, paced]
  by_cases hp : ((st x).log .audioRetx (origin x)).all
      (fun e => decide (3 * p.tick / 4 ≤ now x - e.1)) = true
  · simp only [hp, ↓reduceIte]
    have hfold_eq : ∀ g : A → ℕ → A, (∀ acc s, g acc s = stepF x acc s) →
        ∀ f : A → HostState H R ℝ × List (H × Msg H R ℝ × ℕ × ℕ),
          f ((sortNat (missing x).dedup).foldl g ([], (st x).lastRetx (origin x))) =
          f ((sortNat (missing x).dedup).foldl (stepF x) ([], (st x).lastRetx (origin x))) := by
      intro g hg f
      congr 2; exact funext fun acc => funext (hg acc)
    refine hfold_eq _ (fun acc s => ?_) (fun r =>
      ({ st1 x with lastRetx := Function.update (st1 x).lastRetx (origin x) r.2 }, r.1))
    dsimp only [stepF, st1, mergedStats]
    by_cases hc : acc.1.length < p.arqBatchCap ∧
        (!onRetxCooldown p.retxCooldown acc.2 (now x) s) = true
    · simp only [hc]
      cases (st x).cache.find? (fun e => decide (e.1 = s ∧ now x - e.2.2.1 ≤ p.maxLat)) <;> rfl
    · simp only [hc, ite_false]
  · simp only [Bool.eq_false_iff.2 hp, Bool.false_eq_true, ↓reduceIte]

private theorem measurable_edgeLookup_var {H : Type} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] {edges : β → List (H × H × EdgeEst ℝ)} (hedges : Measurable edges)
    {u v : β → H} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun x => edgeLookup (edges x) (u x) (v x) :=
  (measurable_from_prod_countable_left
    (f := fun q : β × H => edgeLookup (edges q.1) q.2 (v q.1))
    fun u0 => measurable_edgeLookup_right hedges u0 hv).comp (measurable_id.prodMk hu)

private theorem measurable_stepReceived_edge {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    {st0 : β → HostState H R ℝ} {now : β → ℝ} {origin : β → H}
    (hst0 : Measurable st0) (hnow : Measurable now) (horigin : Measurable origin) :
    Measurable fun q : β × (H × EdgeEst ℝ) =>
      let ref := min (now q.1) (q.2.2.refTime
        - ((edgeLookup (st0 q.1).edges cfg.sender (origin q.1)).map
            fun eo => eo.offsetAt (now q.1)).getD 0)
      if h = cfg.sender ∧ origin q.1 ≠ q.2.1 ∧ q.2.1 ≠ cfg.sender ∧ 0 < q.2.2.minRtt
          ∧ (edgeLookup (st0 q.1).edges cfg.sender (origin q.1)).isSome
          ∧ ((edgeLookup (st0 q.1).edges (origin q.1) q.2.1).all
              fun old => decide (old.refTime ≤ ref)) then
        let edges := setEdge (st0 q.1).edges (origin q.1) q.2.1
          ⟨q.2.2.off, q.2.2.slope, ref, q.2.2.minRtt⟩
        (⟨{ st0 q.1 with edges, blue := blueSolve cfg p edges (now q.1),
                         blueRef := now q.1 }, [], [], []⟩ : Outcome H R ℝ)
      else ⟨st0 q.1, [], [], []⟩ := by
  have hedges : Measurable fun q : β × (H × EdgeEst ℝ) => (st0 q.1).edges :=
    (hs_edges.comp hst0).comp measurable_fst
  have hlookS : Measurable fun q : β × (H × EdgeEst ℝ) =>
      edgeLookup (st0 q.1).edges cfg.sender (origin q.1) :=
    measurable_edgeLookup_right hedges cfg.sender (horigin.comp measurable_fst)
  have href : Measurable fun q : β × (H × EdgeEst ℝ) =>
      min (now q.1) (q.2.2.refTime
        - ((edgeLookup (st0 q.1).edges cfg.sender (origin q.1)).map
            fun eo => eo.offsetAt (now q.1)).getD 0) :=
    (hnow.comp measurable_fst).min ((ee_ref.comp measurable_snd.snd).sub
      (measurable_option_getD measurable_const (measurable_option_map
        (ee_offsetAt.comp (measurable_snd.prodMk
          (hnow.comp (measurable_fst.comp measurable_fst)))) hlookS)))
  have hall : Measurable fun q : β × (H × EdgeEst ℝ) =>
      (edgeLookup (st0 q.1).edges (origin q.1) q.2.1).all fun old =>
        decide (old.refTime ≤ min (now q.1) (q.2.2.refTime
          - ((edgeLookup (st0 q.1).edges cfg.sender (origin q.1)).map
              fun eo => eo.offsetAt (now q.1)).getD 0)) := by
    rw [show (fun q : β × (H × EdgeEst ℝ) =>
        (edgeLookup (st0 q.1).edges (origin q.1) q.2.1).all fun old =>
          decide (old.refTime ≤ min (now q.1) (q.2.2.refTime
            - ((edgeLookup (st0 q.1).edges cfg.sender (origin q.1)).map
                fun eo => eo.offsetAt (now q.1)).getD 0)))
      = fun q => (edgeLookup (st0 q.1).edges (origin q.1) q.2.1).elim true fun old =>
          decide (old.refTime ≤ min (now q.1) (q.2.2.refTime
            - ((edgeLookup (st0 q.1).edges cfg.sender (origin q.1)).map
                fun eo => eo.offsetAt (now q.1)).getD 0)) by
      funext q; cases edgeLookup (st0 q.1).edges (origin q.1) q.2.1 <;> rfl]
    exact measurable_option_elim measurable_const
      (measurable_decide (measurableSet_le (ee_ref.comp measurable_snd)
        (href.comp measurable_fst)))
      (measurable_edgeLookup_var hedges (horigin.comp measurable_fst) measurable_snd.fst)
  exact Measurable.ite
    ((MeasurableSet.const _).inter
      (((measurableSet_eq_countable (horigin.comp measurable_fst) measurable_snd.fst).compl).inter
        (((measurableSet_eq_countable measurable_snd.fst measurable_const).compl).inter
          ((measurableSet_lt measurable_const (ee_rtt.comp measurable_snd.snd)).inter
            (((measurableSet_singleton true).preimage (measurable_option_isSome hlookS)).inter
              ((measurableSet_singleton true).preimage hall))))))
    (out_mk (hs_setBlue cfg p (hst0.comp measurable_fst) (hnow.comp measurable_fst)
        (horigin.comp measurable_fst) measurable_snd.fst
        (ee_mk (ee_off.comp measurable_snd.snd) (ee_slope.comp measurable_snd.snd) href
          (ee_rtt.comp measurable_snd.snd)))
      measurable_const measurable_const measurable_const)
    (out_mk (hst0.comp measurable_fst) measurable_const measurable_const measurable_const)

/-- Borel measurability of `stepReceived`. -/
theorem measurable_stepReceived {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    {st : β → HostState H R ℝ} {now : β → ℝ} {origin : β → H}
    {contents : β → Msg H R ℝ} {brought : β → List ℕ} {stamp : β → ℝ}
    (hst : Measurable st) (hnow : Measurable now) (horigin : Measurable origin)
    (hcontents : Measurable contents) (hbrought : Measurable brought) (hstamp : Measurable stamp) :
    Measurable fun x =>
      stepReceived Nat.floor cfg p h (st x) (now x) (origin x) (contents x) (brought x)
        (stamp x) := by
  let st0 : β → HostState H R ℝ := fun x =>
    { st x with held := addHeld p.cacheCap (st x).held (brought x) }
  have hst0 : Measurable st0 := by
    dsimp only [st0]; refine hs_with (h3a := ?_); dsimp only
    exact (hs_cache.comp hst).prodMk
      ((Measurable.of_discrete (f := fun q : List (ℕ × ℕ) × List ℕ =>
        addHeld p.cacheCap q.1 q.2)).comp ((hs_held.comp hst).prodMk hbrought))
  rw [show (fun x =>
        stepReceived Nat.floor cfg p h (st x) (now x) (origin x) (contents x) (brought x)
          (stamp x))
      = fun x =>
        msgCase
          (fun t1 => ⟨if ((st0 x).pend (origin x)).all fun y => decide (y.1 < t1)
              then { st0 x with
                pend := Function.update (st0 x).pend (origin x) (some (t1, stamp x)) }
              else st0 x, [], [], []⟩)
          (fun t =>
            let res := receivePong cfg p h (origin x) (st0 x) (now x) ⟨t.1, t.2.1, t.2.2, stamp x⟩
            ⟨res.1, res.2, [], []⟩)
          (fun pe =>
            let ref := min (now x) (pe.2.refTime
              - ((edgeLookup (st0 x).edges cfg.sender (origin x)).map
                  fun eo => eo.offsetAt (now x)).getD 0)
            if h = cfg.sender ∧ origin x ≠ pe.1 ∧ pe.1 ≠ cfg.sender ∧ 0 < pe.2.minRtt
                ∧ (edgeLookup (st0 x).edges cfg.sender (origin x)).isSome
                ∧ ((edgeLookup (st0 x).edges (origin x) pe.1).all
                    fun old => decide (old.refTime ≤ ref)) then
              let edges := setEdge (st0 x).edges (origin x) pe.1
                ⟨pe.2.off, pe.2.slope, ref, pe.2.minRtt⟩
              ⟨{ st0 x with edges, blue := blueSolve cfg p edges (now x),
                            blueRef := now x }, [], [], []⟩
            else ⟨st0 x, [], [], []⟩)
          (fun info => ⟨if h = cfg.sender then st0 x else applySync (st0 x) info, [], [], []⟩)
          (fun a => if h = cfg.sender then ⟨st0 x, [], [], []⟩ else
              let res := receiveAudio Nat.floor cfg p h (applySync (st0 x) a.2.2.2.2.2) (now x)
                a.1 a.2.1 a.2.2.1 a.2.2.2.1 (brought x)
              ⟨res.1, res.2, [], []⟩)
          (fun fb => if h = cfg.sender then
              let res := receiveFeedback cfg p (origin x) (st0 x) (now x) fb.1 fb.2.1 fb.2.2
              ⟨res.1, [], res.2, []⟩
            else ⟨st0 x, [], [], []⟩)
          (contents x) by funext x; unfold stepReceived; cases contents x <;> rfl]
  refine measurable_msgCase hcontents ?_ ?_ (measurable_stepReceived_edge cfg p h hst0 hnow horigin)
    ?_ ?_ ?_
  · have hst0' : Measurable fun q : β × ℝ => st0 q.1 := hst0.comp measurable_fst
    have hpd : Measurable fun q : β × ℝ => (st0 q.1).pend (origin q.1) :=
      measurable_pi_eval (hs_pend.comp hst0') (horigin.comp measurable_fst)
    have hcond : Measurable fun q : β × ℝ =>
        ((st0 q.1).pend (origin q.1)).all fun y => decide (y.1 < q.2) :=
      measurable_option_all (q := fun (q : β × ℝ) (y : ℝ × ℝ) => decide (y.1 < q.2))
        (measurable_decide (measurableSet_lt measurable_snd.fst measurable_fst.snd)) hpd
    have hupd : Measurable fun q : β × ℝ =>
        ({ st0 q.1 with
          pend := Function.update (st0 q.1).pend (origin q.1) (some (q.2, stamp q.1)) } :
          HostState H R ℝ) := by
      refine hs_with (h8 := ?_); dsimp only
      exact measurable_function_update (hs_pend.comp hst0') (horigin.comp measurable_fst)
        (measurable_some.comp (measurable_snd.prodMk (hstamp.comp measurable_fst)))
    exact out_mk (measurable_cond hcond hupd hst0') measurable_const measurable_const
      measurable_const
  · have hres := measurable_receivePong cfg p h (horigin.comp measurable_fst)
      (hst0.comp measurable_fst) (hnow.comp measurable_fst)
      (eo_mk measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd
        (hstamp.comp measurable_fst))
    exact out_mk hres.fst hres.snd measurable_const measurable_const
  · exact out_mk (Measurable.ite (MeasurableSet.const _) (hst0.comp measurable_fst)
      (measurable_applySync (hst0.comp measurable_fst) measurable_snd))
      measurable_const measurable_const measurable_const
  · refine Measurable.ite (MeasurableSet.const _)
      (out_mk (hst0.comp measurable_fst) measurable_const measurable_const measurable_const) ?_
    have hres := measurable_receiveAudio cfg p h
      (measurable_applySync (hst0.comp measurable_fst)
        (measurable_snd (α := β) (β := ℕ × ℕ × ℝ × ℝ × Bool × SyncInfo R ℝ)).snd.snd.snd.snd.snd)
      (hnow.comp measurable_fst) measurable_snd.fst measurable_snd.snd.fst
      measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd.fst (hbrought.comp measurable_fst)
    exact out_mk hres.fst hres.snd measurable_const measurable_const
  · refine Measurable.ite (MeasurableSet.const _) ?_
      (out_mk (hst0.comp measurable_fst) measurable_const measurable_const measurable_const)
    have hres := measurable_receiveFeedback cfg p (horigin.comp measurable_fst)
      (hst0.comp measurable_fst) (hnow.comp measurable_fst) (fbEpoch := fun q => q.2.1)
      measurable_snd.snd.fst measurable_snd.snd.snd
    exact out_mk hres.fst measurable_const hres.snd measurable_const

/-- Borel measurability of `stepTimer`. -/
theorem measurable_stepTimer {H : Type} {R : ℕ} {β : Type*}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace β] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    {st : β → HostState H R ℝ} {now : β → ℝ} (hst : Measurable st) (hnow : Measurable now) :
    Measurable fun x => stepTimer cfg p h (st x) (now x) := by
  unfold stepTimer
  have hpongs : Measurable fun x =>
      (cfg.peers h).filterMap fun d =>
        ((st x).pend d).map fun y => (d, (Msg.pong y.1 y.2 (now x) : Msg H R ℝ)) :=
    measurable_const_list_filterMap (cfg.peers h) fun d =>
      measurable_option_map
        (h := fun x (y : ℝ × ℝ) => (d, (Msg.pong y.1 y.2 (now x) : Msg H R ℝ)))
        (measurable_const.prodMk
          (msg_pong measurable_snd.fst measurable_snd.snd (hnow.comp measurable_fst)))
        ((measurable_pi_apply d).comp (hs_pend.comp hst))
  by_cases hh : h = cfg.sender
  · subst hh; simp only [↓reduceIte]
    have hpings : Measurable fun x =>
        (cfg.peers cfg.sender).map fun d => (d, (Msg.ping (now x) : Msg H R ℝ)) :=
      measurable_const_list_map (cfg.peers cfg.sender) fun _ =>
        measurable_const.prodMk (msg_ping hnow)
    have hactive := measurable_freshEdges p.adaptTime hnow (hs_edges.comp hst)
    have hEpDone : MeasurableSet {x | decide (0 < (st x).capCount
        ∧ (((st x).epochId + 1 : ℕ) : ℝ) * p.adaptTime
          ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur) = true} :=
      (measurableSet_singleton true).preimage (measurable_decide
        ((measurableSet_lt measurable_const (hs_capCount.comp hst)).inter (measurableSet_le
          (((measurable_of_countable (fun n : ℕ => ((n + 1 : ℕ) : ℝ))).comp
            (hs_epochId.comp hst)).mul measurable_const)
          (((measurable_of_countable (fun q : ℕ × ℕ => ((q.1 - q.2 : ℕ) : ℝ))).comp
            ((hs_capCount.comp hst).prodMk (hs_epochCap.comp hst))).mul measurable_const))))
    have hNewLvls : Measurable fun x =>
        if decide (0 < (st x).capCount
            ∧ (((st x).epochId + 1 : ℕ) : ℝ) * p.adaptTime
              ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur) = true
        then chooseCumLevels cfg p (st x).capCount (st x).epochStats else (st x).levels :=
      Measurable.ite hEpDone
        (measurable_chooseCumLevels cfg p (hs_capCount.comp hst) (hs_epochStats.comp hst))
        (hs_levels.comp hst)
    have hst1 : Measurable fun x =>
        ({ st x with
            edges := freshEdges p.adaptTime (now x) (st x).edges
            blue := blueSolve cfg p (freshEdges p.adaptTime (now x) (st x).edges) (now x)
            blueRef := now x
            epochId := if decide (0 < (st x).capCount
                ∧ (((st x).epochId + 1 : ℕ) : ℝ) * p.adaptTime
                  ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur) = true
              then (st x).epochId + 1 else (st x).epochId
            epochStart := if decide (0 < (st x).capCount
                ∧ (((st x).epochId + 1 : ℕ) : ℝ) * p.adaptTime
                  ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur) = true
              then now x else (st x).epochStart
            epochCap := if decide (0 < (st x).capCount
                ∧ (((st x).epochId + 1 : ℕ) : ℝ) * p.adaptTime
                  ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur) = true
              then (st x).capCount else (st x).epochCap
            levels := if decide (0 < (st x).capCount
                ∧ (((st x).epochId + 1 : ℕ) : ℝ) * p.adaptTime
                  ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur) = true
              then chooseCumLevels cfg p (st x).capCount (st x).epochStats else (st x).levels } :
          HostState H R ℝ) := by
      refine hs_with (h1a := ?_) (h1b := ?_) (h4a := ?_) (h4b := ?_) (h7 := ?_) <;> dsimp only
      · exact (hs_log.comp hst).prodMk ((hs_ticking.comp hst).prodMk
          ((hs_probes.comp hst).prodMk hactive))
      · exact (measurable_blueSolve cfg p hactive hnow).prodMk
          (hnow.prodMk ((hs_sync.comp hst).prodMk (hs_ready.comp hst)))
      · exact (Measurable.ite hEpDone ((hs_epochId.comp hst).add measurable_const)
            (hs_epochId.comp hst)).prodMk
          ((Measurable.ite hEpDone hnow (hs_epochStart.comp hst)).prodMk
            (hs_epochStats.comp hst))
      · exact hNewLvls.prodMk ((hs_lastPlayed.comp hst).prodMk (hs_lqr.comp hst))
      · exact Measurable.ite hEpDone (hs_capCount.comp hst) (hs_epochCap.comp hst)
    exact out_mk hst1 (measurable_list_append (measurable_list_append hpings
      (measurable_const_list_map cfg.remotes fun d =>
        measurable_const.prodMk (msg_sync (measurable_syncFor cfg p hst1 d)))) hpongs)
      measurable_const measurable_const
  · simp only [hh, ↓reduceIte]
    have hpings : Measurable fun x =>
        (cfg.peers h).map fun d => (d, (Msg.ping (now x) : Msg H R ℝ)) :=
      measurable_const_list_map (cfg.peers h) fun _ => measurable_const.prodMk (msg_ping hnow)
    have hreps : Measurable fun x =>
        if (st x).ready then
          (cfg.peers h).filterMap fun d =>
            if d = cfg.sender then none
            else (peerEdge p (now x) ((st x).probes d)).map fun e =>
              (cfg.sender, (Msg.edgeReport d e : Msg H R ℝ))
        else [] := by
      refine measurable_cond (hs_ready.comp hst) ?_ measurable_const
      refine measurable_const_list_filterMap (cfg.peers h) fun d => ?_
      by_cases hd : d = cfg.sender
      · simp only [hd, ↓reduceIte]; exact measurable_const
      · simp only [hd, ↓reduceIte]
        exact measurable_option_map
          (measurable_const.prodMk (msg_edgeReport measurable_const measurable_snd))
          (measurable_peerEdge p hnow ((measurable_pi_apply d).comp (hs_probes.comp hst)))
    let spks := cfg.speakersOn h
    have hhasStats : Measurable fun x =>
        spks.any fun r => decide (0 < ((st x).epochStats r).total) :=
      (Measurable.of_discrete (f := fun f : Fin R → SpeakerStats =>
        spks.any fun r => decide (0 < (f r).total))).comp (hs_epochStats.comp hst)
    have hfbStats : Measurable fun x => spks.map fun r => (r, (st x).epochStats r) :=
      measurable_const_list_map spks fun r =>
        measurable_const.prodMk ((measurable_pi_apply r).comp (hs_epochStats.comp hst))
    have hfb : Measurable fun x =>
        if !(spks.any fun r => decide (0 < ((st x).epochStats r).total))
            ∧ (st x).missing.isEmpty then
          ([] : List (H × Msg H R ℝ))
        else [(cfg.sender, Msg.feedback (st x).epochId (st x).missing
          (spks.map fun r => (r, (st x).epochStats r)))] :=
      Measurable.ite
        (((measurableSet_singleton true).preimage
            ((Measurable.of_discrete (f := Bool.not)).comp hhasStats)).inter
          ((measurableSet_singleton true).preimage (measurable_list_isEmpty (hs_missing.comp hst))))
        measurable_const (measurable_list_cons (measurable_const.prodMk
          (msg_feedback (hs_epochId.comp hst) (hs_missing.comp hst) hfbStats)) measurable_const)
    exact out_mk hst (measurable_list_append
      (measurable_list_append (measurable_list_append hpings hreps) hfb) hpongs)
      measurable_const measurable_const

private theorem measurable_stepHost_out {H : Type} {R : ℕ}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H) :
    Measurable fun q : HostState H R ℝ × HostEvent H R ℝ =>
      obsCase (fun a => stepHanded cfg p h q.1 q.2.reading a.1 a.2)
        (fun a => stepAsked Nat.floor cfg p h q.1 q.2.reading a.1 a.2.1 a.2.2)
        (fun a => stepReceived Nat.floor cfg p h q.1 q.2.reading a.1 a.2.1 a.2.2.1 a.2.2.2)
        (fun _ => stepTimer cfg p h q.1 q.2.reading) q.2.obs := by
  refine measurable_obsCase (he_obs.comp measurable_snd) ?_ ?_ ?_ ?_
  · exact measurable_stepHanded cfg p h measurable_fst.fst (he_reading.comp measurable_fst.snd)
      measurable_snd.fst measurable_snd.snd
  · exact measurable_stepAsked cfg p h measurable_fst.fst (he_reading.comp measurable_fst.snd)
      measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd
  · exact measurable_stepReceived cfg p h measurable_fst.fst (he_reading.comp measurable_fst.snd)
      measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd.fst
      measurable_snd.snd.snd.snd
  · exact measurable_stepTimer cfg p h measurable_fst.fst (he_reading.comp measurable_fst.snd)

/-- **Borel measurability of `stepHost`:** `(st, e) ↦ stepHost Nat.floor Int.floor cfg p h st e`
is Borel measurable on `HostState H R ℝ × HostEvent H R ℝ`. -/
theorem measurable_stepHost {H : Type} {R : ℕ}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H) :
    Measurable fun q : HostState H R ℝ × HostEvent H R ℝ =>
      stepHost Nat.floor Int.floor cfg p h q.1 q.2 := by
  let stInit : HostState H R ℝ × HostEvent H R ℝ → HostState H R ℝ := fun q =>
    if q.1.ticking then q.1 else { q.1 with epochStart := q.2.reading }
  let out : HostState H R ℝ × HostEvent H R ℝ → Outcome H R ℝ := fun q =>
    let s := stInit q
    obsCase (fun a => stepHanded cfg p h s q.2.reading a.1 a.2)
      (fun a => stepAsked Nat.floor cfg p h s q.2.reading a.1 a.2.1 a.2.2)
      (fun a => stepReceived Nat.floor cfg p h s q.2.reading a.1 a.2.1 a.2.2.1 a.2.2.2)
      (fun _ => stepTimer cfg p h s q.2.reading) q.2.obs
  let isTmr : HostState H R ℝ × HostEvent H R ℝ → Bool := fun q =>
    obsCase (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => true) q.2.obs
  rw [show (fun q : HostState H R ℝ × HostEvent H R ℝ =>
        stepHost Nat.floor Int.floor cfg p h q.1 q.2)
      = fun q =>
        let o := out q
        let audio := if h = cfg.sender then o.audio else []
        let cands := audio.map (fun a => (a.1, a.2.1, some a.2.2))
          ++ o.ctrl.map fun c => (c.1, c.2, none)
        let gated := gateSends (laneBudget cfg p) (fun s => if s.isSome then cfg.capBlock else 0)
          cfg.rateBound q.2.reading o.state.log cands
        let tick := isTmr q || !o.state.ticking
        ({ o.state with log := gated.1, ticking := true },
          ⟨gated.2, if tick then [nextTimer Int.floor p.tick q.2.reading] else [], o.plays⟩) by
    funext ⟨st, ⟨rd, obs⟩⟩; unfold stepHost; cases obs <;> rfl]
  have hstInit : Measurable stInit := by
    have hfst : Measurable (Prod.fst : HostState H R ℝ × HostEvent H R ℝ → HostState H R ℝ) :=
      measurable_fst
    refine measurable_cond (hs_ticking.comp hfst) hfst ?_
    refine hs_with (h4a := ?_); dsimp only
    exact (hs_epochId.comp hfst).prodMk
        ((he_reading.comp measurable_snd).prodMk (hs_epochStats.comp hfst))
  have hout : Measurable out :=
    (measurable_stepHost_out cfg p h).comp (hstInit.prodMk measurable_snd)
  have hostSt := out_state.comp hout
  have haudio : Measurable fun q : HostState H R ℝ × HostEvent H R ℝ =>
      if h = cfg.sender then (out q).audio else [] := by
    by_cases hh : h = cfg.sender
    · simp only [hh, ↓reduceIte]; exact out_audio.comp hout
    · simp only [hh, ↓reduceIte]; exact measurable_const
  have hcands := measurable_list_append
    (measurable_map_of (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_some.comp (measurable_snd.comp measurable_snd)))) haudio)
    (measurable_map_of (measurable_fst.prodMk (measurable_snd.prodMk
      (measurable_const (a := (none : Option (ℕ × ℕ)))))) (out_ctrl.comp hout))
  have hgated := measurable_gateSends (laneBudget cfg p)
    (fun s => if s.isSome then cfg.capBlock else 0) cfg.rateBound
    (he_reading.comp measurable_snd) (hs_log.comp hostSt) hcands
  have hisTmr : Measurable isTmr := measurable_obsCase (he_obs.comp measurable_snd)
    measurable_const measurable_const measurable_const measurable_const
  have htick := (Measurable.of_discrete (f := fun ab : Bool × Bool => ab.1 || !ab.2)).comp
    (hisTmr.prodMk (hs_ticking.comp hostSt))
  have htimers := measurable_cond htick
    (measurable_list_cons (measurable_nextTimer p.tick (he_reading.comp measurable_snd))
      (measurable_const (a := ([] : List ℝ)))) (measurable_const (a := ([] : List ℝ)))
  refine Measurable.prodMk ?_ (ha_mk hgated.snd htimers (out_plays.comp hout))
  refine hs_with (h1a := ?_); dsimp only
  exact hgated.fst.prodMk (measurable_const.prodMk
    ((hs_probes.comp hostSt).prodMk (hs_edges.comp hostSt)))

end Combinators

/-! ## Section 4 — Coded solution and joint accrued-cost measurability -/

/-- Borel measurability of `toObs` from `Observation H R (Msg H R ℝ × CodedSend)` to
`Obs H R ℝ`. -/
theorem measurable_toObs {H : Type} {R : ℕ} [MeasurableSpace H] :
    Measurable (toObs (H := H) (R := R)) := by
  rw [show (toObs (H := H) (R := R))
      = (Sum.elim (fun p : List (ℕ × ℝ) × ℝ => Obs.handed p.1 p.2)
          (Sum.elim (fun p : Fin R × List ℕ × ℝ => Obs.asked p.1 p.2.1 p.2.2)
            (Sum.elim (fun p : H × (Msg H R ℝ × CodedSend) × Finset ℕ × ℝ =>
                Obs.received p.1 p.2.1.1 (p.2.2.1.sort (· ≤ ·)) p.2.2.2)
              (fun _ : Unit => Obs.timer)))) ∘ RunMeasurable.obsEmbed by
    funext o; cases o <;> rfl]
  refine (Measurable.sumElim ?_ (Measurable.sumElim ?_ (Measurable.sumElim ?_
    measurable_const))).comp (comap_measurable RunMeasurable.obsEmbed)
  · exact measurable_of_comap (e := obsEmbed)
      (measurable_inl.comp (measurable_fst.prodMk measurable_snd))
  · exact measurable_of_comap (e := obsEmbed) (measurable_inr.comp (measurable_inl.comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))))
  · exact measurable_of_comap (e := obsEmbed) (measurable_inr.comp (measurable_inr.comp
      (measurable_inl.comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk
        (((Measurable.of_discrete (f := fun b : Finset ℕ => b.sort (· ≤ ·))).comp
            measurable_snd.snd.fst).prodMk measurable_snd.snd.snd))))))

/-- Borel measurability of `toHostEvent`. -/
theorem measurable_toHostEvent {H : Type} {R : ℕ} [MeasurableSpace H] :
    Measurable (toHostEvent (H := H) (R := R)) :=
  he_mk (comap_measurable _).fst (measurable_toObs.comp (comap_measurable _).snd)

/-- Borel measurability of `playAt` at each output sample `k`. -/
theorem measurable_playAt {β : Type*} [MeasurableSpace β]
    {plays : β → List (ℕ × ℝ)} (hplays : Measurable plays) (k : ℕ) :
    Measurable fun x => playAt (plays x) k :=
  RunMeasurable.measurable_option_map (measurable_snd.comp measurable_snd)
    (measurable_find?_of (measurable_decide (measurableSet_eq_fun measurable_fst measurable_const))
      hplays)

/-- Borel measurability of `HostAction.toCodedAction`. -/
theorem measurable_toCodedAction {H : Type} {R : ℕ} [MeasurableSpace H] (k : ℕ+) (bs : ℕ) :
    Measurable (HostAction.toCodedAction (H := H) (R := R) k bs) := by
  unfold HostAction.toCodedAction
  refine RunMeasurable.measurable_codedAction_mk ?_ ha_timers
    (measurable_pi_iff.mpr fun j => measurable_playAt ha_plays j)
  exact measurable_map_of (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((Measurable.of_discrete (f := codedSendOf k bs)).comp (measurable_snd.comp measurable_snd))))
    ha_sends

/-- Borel measurability of `runHostStep` over a host's event history. -/
theorem measurable_runHostStep {H : Type} {R : ℕ}
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H) :
    Measurable (runHostStep Nat.floor Int.floor cfg p h) :=
  RunMeasurable.measurable_list_foldl
    ((measurable_stepHost cfg p h).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    measurable_const measurable_id

/-- **`CodedMeasurableSolution` for `adaptiveCodedSolution`:** every host's action map is Borel
measurable from its coded event history to `CodedAction H (Msg H R ℝ)`. -/
theorem adaptiveCodedSolution_codedMeasurable {H : Type} {R : ℕ}
    [Countable H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) :
    CodedMeasurableSolution (adaptiveCodedSolution cfg p) := fun h =>
  (measurable_toCodedAction p.fecK cfg.capBlock).comp
    (measurable_snd.comp ((measurable_runHostStep cfg p h).comp
      (measurable_map_of measurable_toHostEvent measurable_id)))

/-- **`CodedMeasurableSolution` for `adaptiveCodedSolutionOfTold`.** -/
theorem adaptiveCodedSolutionOfTold_codedMeasurable {H : Type} {R : ℕ}
    [Countable H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (m : Told H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) :
    CodedMeasurableSolution (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) :=
  adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m)
    (paramsOfTold m lookahead c u adaptTime)

/-- Long-run cost measurability for `adaptiveCodedSolution`. -/
theorem adaptiveCodedSolution_cost_measurable {H : Type} {R : ℕ}
    [Countable H] [DecidableEq H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights)
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ F : Draw H R → ℝ≥0∞, Measurable F ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P, (adaptiveCodedSolution cfg p).cost (world ω) lookahead c = F (D ω) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (adaptiveCodedSolution_codedMeasurable cfg p).cost_measurable m f lookahead c hex

/-- Playback measurability for `adaptiveCodedSolution`. -/
theorem adaptiveCodedSolution_plays_measurable {H : Type} {R : ℕ}
    [Countable H] [DecidableEq H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ),
      (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ r k, ∀ᵐ ω ∂P, ∀ x : ℝ,
            (adaptiveCodedSolution cfg p).plays (world ω) lookahead r k = some x
              ↔ D ω ∈ S r k ∧ G r k (D ω) = x := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (adaptiveCodedSolution_codedMeasurable cfg p).plays_measurable m f lookahead hex

/-- Long-run cost measurability for `adaptiveCodedSolutionOfTold`. -/
theorem adaptiveCodedSolutionOfTold_cost_measurable {H : Type} {R : ℕ}
    [Countable H] [DecidableEq H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ F : Draw H R → ℝ≥0∞, Measurable F ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P,
            (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).cost (world ω) lookahead c
              = F (D ω) :=
  adaptiveCodedSolution_cost_measurable m f lookahead c
    (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) hex

/-- Playback measurability for `adaptiveCodedSolutionOfTold`. -/
theorem adaptiveCodedSolutionOfTold_plays_measurable {H : Type} {R : ℕ}
    [Countable H] [DecidableEq H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ),
      (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ r k, ∀ᵐ ω ∂P, ∀ x : ℝ,
            (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).plays (world ω) lookahead r k
              = some x ↔ D ω ∈ S r k ∧ G r k (D ω) = x :=
  adaptiveCodedSolution_plays_measurable m f lookahead
    (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) hex

/-- Joint finite-horizon accrued-cost measurability on `Time × Draw H R` for
`adaptiveCodedSolution`. -/
theorem adaptiveCodedSolution_accruedCost_measurable_joint {H : Type} {R : ℕ}
    [Countable H] [DecidableEq H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights)
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    let σ := adaptiveCodedSolution cfg p
    ∃ A : Time × Draw H R → ℝ≥0∞, Measurable A ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P, ∀ t : Time,
            c.sync * (world ω).accruedFrames ((world ω).syncCost (σ.plays (world ω) lookahead)) t
            + c.latency * (world ω).accruedFrames
                ((world ω).latencyCost (σ.plays (world ω) lookahead)) t
            + c.tracking * (world ω).accruedFrames
                ((world ω).trackingCost (σ.plays (world ω) lookahead)) t
            + c.roughness * (world ω).accruedOutputs
                ((world ω).roughnessCost (σ.plays (world ω) lookahead)) t
            + c.missed * (world ω).accruedOutputs
                (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
            + c.discontinuities * (world ω).accruedOutputs
                (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
              = A (t, D ω) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (adaptiveCodedSolution_codedMeasurable cfg p).accruedCost_measurable_joint m f lookahead
    c hex

/-- **Joint finite-horizon accrued-cost measurability** on `Time × Draw H R` for
`adaptiveCodedSolutionOfTold`, ready for steady-state `expectedCost` and restart cost
evaluations. -/
theorem adaptiveCodedSolutionOfTold_accruedCost_measurable_joint {H : Type} {R : ℕ}
    [Countable H] [DecidableEq H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    let σ := adaptiveCodedSolutionOfTold m lookahead c u adaptTime
    ∃ A : Time × Draw H R → ℝ≥0∞, Measurable A ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P, ∀ t : Time,
            c.sync * (world ω).accruedFrames ((world ω).syncCost (σ.plays (world ω) lookahead)) t
            + c.latency * (world ω).accruedFrames
                ((world ω).latencyCost (σ.plays (world ω) lookahead)) t
            + c.tracking * (world ω).accruedFrames
                ((world ω).trackingCost (σ.plays (world ω) lookahead)) t
            + c.roughness * (world ω).accruedOutputs
                ((world ω).roughnessCost (σ.plays (world ω) lookahead)) t
            + c.missed * (world ω).accruedOutputs
                (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
            + c.discontinuities * (world ω).accruedOutputs
                (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
              = A (t, D ω) :=
  adaptiveCodedSolution_accruedCost_measurable_joint m f lookahead c
    (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) hex

/-- **`CodedCompared` membership for `adaptiveCodedSolutionOfTold`:** for any speed bound
`0 ≤ u` and any model `m` whose hosts are covered by `m.sender` and its speakers,
`adaptiveCodedSolutionOfTold` belongs to `CodedCompared m f lookahead c u` for every
member `f : Member m`. -/
theorem adaptiveCodedSolutionOfTold_codedCompared {H : Type} {R : ℕ}
    [Countable H] [DecidableEq H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu : 0 ≤ u) (adaptTime : ℝ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    CodedCompared m f lookahead c u (Msg H R ℝ)
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) :=
  { measurable := adaptiveCodedSolutionOfTold_cost_measurable m f lookahead c u adaptTime hex
    playsMeasurable := adaptiveCodedSolutionOfTold_plays_measurable m f lookahead c u adaptTime hex
    withinStep := fun _ _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ =>
      adaptiveCodedSolutionOfTold_withinStep m lookahead c hu adaptTime _ lookahead
    withinBudget := adaptiveCodedSolutionOfTold_withinBudget m f lookahead c u adaptTime
    carriesFrames := adaptiveCodedSolutionOfTold_carriesFramesOn_def m lookahead c u adaptTime }

end Unisono.Solutions.Adaptive
