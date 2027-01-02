-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedMeasurable
public import Unisono.Solutions.Adaptive.UnifiedTightAlgorithm
public import Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

/-!
# Borel Measurability and Complete `UnifiedCompared` Membership of `unifiedTightSolution`

Equips the flat, zero-closure data structures of `UnifiedAlgKernel` (`AlgLane`, `HalfSyncWin ℝ`,
`PeerSyncState ℝ`, `AlgEdgeEst ℝ`, `AlgSyncInfo R ℝ`, `AlgSpeakerStats ℝ`, `AlgMsg H R ℝ`,
`AlgObs H R ℝ`, `AlgEvent H R ℝ`, `AlgAction H R ℝ`, `AlgState H R ℝ`, `AlgOutcome H R ℝ`) with
standard Borel `MeasurableSpace` instances, proves `unifiedTightSolution_codedMeasurable`, and
applies `UnifiedMeasurable.unifiedWorld_measurableWorld` to discharge **`UnifiedCompared`**
(`measurableCost`, `measurableAccrued`, `withinStep`, `withinBudget`, `carriesFrames`) for
`unifiedTightSolution` unconditionally across arbitrary finite topologies `Deployment H R`,
all five symbolic weights `c : Weights`, and all valid `knobs : TightKnobs ℝ`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming (CodedMeasurableSolution)
open Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive (codedSendOf playAt)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld
  measurable_accruedCost_joint_of_world measurable_accruedCost_of_world measurable_cost_of_world)

/-! ## Section 1: Standard Borel `MeasurableSpace` instances for `UnifiedAlgKernel` types -/

section AlgMeasurableSpaces

/-- Discrete Borel σ-algebra on the 6-constructor finite type `AlgLane`. -/
instance instMeasurableSpaceAlgLane : MeasurableSpace AlgLane := ⊤

instance instDiscreteMeasurableSpaceAlgLane : DiscreteMeasurableSpace AlgLane := ⟨fun _ => trivial⟩

instance instCountableAlgLane : Countable AlgLane :=
  ⟨⟨fun
      | .ping => 0 | .pong => 1 | .sync => 2
      | .feedback => 3 | .audioFresh => 4 | .audioRetx => 5,
    fun a b h => by cases a <;> cases b <;> simp_all⟩⟩

def halfSyncWinEmbed (w : HalfSyncWin ℝ) : Bool × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (w.hasObs, w.winStart, w.minF, w.tMinF, w.minB, w.tMinB, w.minRtt)

instance instMeasurableSpaceHalfSyncWin : MeasurableSpace (HalfSyncWin ℝ) :=
  MeasurableSpace.comap halfSyncWinEmbed inferInstance

def peerSyncStateEmbed (ps : PeerSyncState ℝ) :
    HalfSyncWin ℝ × HalfSyncWin ℝ × HalfSyncWin ℝ :=
  (ps.prev2, ps.prev1, ps.cur)

instance instMeasurableSpacePeerSyncState : MeasurableSpace (PeerSyncState ℝ) :=
  MeasurableSpace.comap peerSyncStateEmbed inferInstance

def algEdgeEstEmbed (e : AlgEdgeEst ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (e.off, e.slope, e.refTime, e.minRtt)

instance instMeasurableSpaceAlgEdgeEst : MeasurableSpace (AlgEdgeEst ℝ) :=
  MeasurableSpace.comap algEdgeEstEmbed inferInstance

def algSyncInfoEmbed {R : ℕ} (i : AlgSyncInfo R ℝ) :
    ℝ × ℝ × ℝ × List (Fin R × ℝ) × ℕ × Bool :=
  (i.off, i.slope, i.refTime, i.levels, i.epochId, i.ready)

def algSyncInfoLevelEmbed {R : ℕ} (i : AlgSyncInfo R ℝ) :
    List (Fin R × ℝ) × ℕ :=
  (i.prevLevels, i.switchFrame)

instance instMeasurableSpaceAlgSyncInfo {R : ℕ} : MeasurableSpace (AlgSyncInfo R ℝ) :=
  MeasurableSpace.comap algSyncInfoEmbed inferInstance
  ⊔ MeasurableSpace.comap algSyncInfoLevelEmbed inferInstance

def algSpeakerStatsEmbed (s : AlgSpeakerStats ℝ) :
    List ℕ × ℕ × ℕ × Bool × ℝ × ℝ × ℕ × Option (ℝ × ℝ × ℝ) :=
  (s.counts, s.unrecovered, s.total, s.hasPrev, s.prevDelay, s.jitSum, s.jitCnt, s.stock)

instance instMeasurableSpaceAlgSpeakerStats : MeasurableSpace (AlgSpeakerStats ℝ) :=
  MeasurableSpace.comap algSpeakerStatsEmbed inferInstance

def algMsgEmbed {H : Type} {R : ℕ} :
    AlgMsg H R ℝ →
      ℝ ⊕ (ℝ × ℝ × ℝ) ⊕ AlgSyncInfo R ℝ
        ⊕ (ℕ × ℕ × ℝ × ℝ × Bool × AlgSyncInfo R ℝ)
        ⊕ (ℕ × List ℕ × List (Fin R × AlgSpeakerStats ℝ))
  | .ping t1 => Sum.inl t1
  | .pong t1 t2 t3 => Sum.inr (Sum.inl (t1, t2, t3))
  | .sync info => Sum.inr (Sum.inr (Sum.inl info))
  | .audio seq first capRead tgtLat fresh info =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (seq, first, capRead, tgtLat, fresh, info))))
  | .feedback ep missing stats =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (ep, missing, stats))))

instance instMeasurableSpaceAlgMsg {H : Type} {R : ℕ} : MeasurableSpace (AlgMsg H R ℝ) :=
  MeasurableSpace.comap algMsgEmbed inferInstance

def algObsEmbed {H : Type} {R : ℕ} :
    AlgObs H R ℝ →
      (List (ℕ × ℝ) × ℝ) ⊕ (Fin R × List ℕ × ℝ) ⊕ (H × AlgMsg H R ℝ × List ℕ × ℝ) ⊕ Unit
  | .handed frames rep => Sum.inl (frames, rep)
  | .asked r outs rep => Sum.inr (Sum.inl (r, outs, rep))
  | .received o c b st => Sum.inr (Sum.inr (Sum.inl (o, c, b, st)))
  | .timer => Sum.inr (Sum.inr (Sum.inr ()))

instance instMeasurableSpaceAlgObs {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (AlgObs H R ℝ) :=
  MeasurableSpace.comap algObsEmbed inferInstance

def algEventEmbed {H : Type} {R : ℕ} (e : AlgEvent H R ℝ) : ℝ × AlgObs H R ℝ :=
  (e.reading, e.obs)

instance instMeasurableSpaceAlgEvent {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (AlgEvent H R ℝ) :=
  MeasurableSpace.comap algEventEmbed inferInstance

def algActionEmbed {H : Type} {R : ℕ} (a : AlgAction H R ℝ) :
    List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) × List ℝ × List (ℕ × ℝ) :=
  (a.sends, a.timers, a.plays)

instance instMeasurableSpaceAlgAction {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (AlgAction H R ℝ) :=
  MeasurableSpace.comap algActionEmbed inferInstance

instance instMeasurableSpaceAlgState {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (AlgState H R ℝ) :=
  MeasurableSpace.comap (fun s : AlgState H R ℝ =>
      (s.log, s.ticking, s.peerSync, s.edges, s.sync, s.syncRxTime)) inferInstance
  ⊔ MeasurableSpace.comap (fun s : AlgState H R ℝ =>
      (s.capRing, s.capCount, s.capOrigin, s.hasCapOrigin, s.lastTarget)) inferInstance
  ⊔ MeasurableSpace.comap (fun s : AlgState H R ℝ =>
      (s.outRing, s.outCount, s.outOrigin, s.cache, s.lastRetx, s.held)) inferInstance
  ⊔ MeasurableSpace.comap (fun s : AlgState H R ℝ =>
      (s.capRef, s.pongFence, s.rxMax, s.missing, s.epochId, s.epochCap)) inferInstance
  ⊔ MeasurableSpace.comap (fun s : AlgState H R ℝ =>
      (s.curRoundStats, s.roundHist, s.levels, s.lastPlayed, s.pend, s.fecPar, s.dstNacks))
      inferInstance
  ⊔ MeasurableSpace.comap (fun s : AlgState H R ℝ =>
      (s.prevLevels, s.switchFrame)) inferInstance

def algOutcomeEmbed {H : Type} {R : ℕ} (o : AlgOutcome H R ℝ) :
    AlgState H R ℝ × List (H × AlgMsg H R ℝ) × List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) :=
  (o.state, o.ctrl, o.audio, o.plays)

instance instMeasurableSpaceAlgOutcome {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (AlgOutcome H R ℝ) :=
  MeasurableSpace.comap algOutcomeEmbed inferInstance

end AlgMeasurableSpaces

/-! ## Section 2: Compact generic list, option, association-list & merge-sort combinators -/

section GenericCombinators

variable {α : Type} {β : Type*} {γ : Type} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

private theorem measurable_opt_elim {g : β → γ} {h : β → α → γ} {f : β → Option α}
    (hg : Measurable g) (hh : Measurable fun p : β × α => h p.1 p.2) (hf : Measurable f) :
    Measurable fun x => (f x).elim (g x) (h x) :=
  measurable_option_elim hg (show Measurable (Function.uncurry h) from hh) hf

private theorem measurable_opt_bind {f : β → Option α} {h : β → α → Option γ}
    (hf : Measurable f) (hh : Measurable fun p : β × α => h p.1 p.2) :
    Measurable fun x => (f x).bind (h x) := by
  convert measurable_opt_elim (measurable_const (a := none)) hh hf using 1
  funext x
  cases f x <;> rfl

private theorem measurable_opt_match {g : β → γ} {h : β → α → γ} {f : β → Option α}
    (hg : Measurable g) (hh : Measurable fun p : β × α => h p.1 p.2) (hf : Measurable f) :
    Measurable fun x => match f x with | none => g x | some a => h x a := by
  convert measurable_opt_elim hg hh hf using 1
  funext x; cases f x <;> rfl

private theorem measurable_decide' {p : β → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : Measurable fun x => decide (p x) := by
  rw [show (fun x => decide (p x)) = fun x => if p x then true else false by
    funext x; by_cases hx : p x <;> simp [hx]]
  exact Measurable.ite hp measurable_const measurable_const

private theorem measurable_cond' {p : β → Bool} {f g : β → α}
    (hp : Measurable p) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => if p x then f x else g x :=
  Measurable.ite ((measurableSet_singleton true).preimage hp) hf hg

private theorem measurable_natCast' {f : β → ℕ} (hf : Measurable f) :
    Measurable fun x => (f x : ℝ) :=
  (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hf

private theorem measurable_floorNat' {f : β → ℝ} (hf : Measurable f) :
    Measurable fun x => AlgScalar.floorNat (f x) :=
  Nat.measurable_floor.comp hf

private theorem measurable_sLe {f g : β → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => AlgScalar.le (f x) (g x) :=
  measurable_decide' (measurableSet_le hf hg)

private theorem measurable_sLt {f g : β → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => AlgScalar.lt (f x) (g x) :=
  measurable_decide' (measurableSet_lt hf hg)

private theorem measurable_bool_and {f g : β → Bool} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x && g x :=
  (Measurable.of_discrete (f := fun p : Bool × Bool => p.1 && p.2)).comp (hf.prodMk hg)

private theorem measurable_bool_or {f g : β → Bool} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x || g x :=
  (Measurable.of_discrete (f := fun p : Bool × Bool => p.1 || p.2)).comp (hf.prodMk hg)

private theorem measurable_bool_not {f : β → Bool} (hf : Measurable f) :
    Measurable fun x => !f x :=
  (Measurable.of_discrete (f := fun b : Bool => !b)).comp hf

private theorem measurable_list_map' {f : β → α → γ} {l : β → List α}
    (hf : Measurable fun q : β × α => f q.1 q.2) (hl : Measurable l) :
    Measurable fun x => (l x).map (f x) :=
  measurable_list_map (show Measurable (Function.uncurry f) from hf) hl

private theorem measurable_comp_nat {f : β → ℕ → γ} {g : β → ℕ}
    (hf : ∀ n, Measurable fun x => f x n) (hg : Measurable g) :
    Measurable fun x => f x (g x) :=
  (measurable_from_prod_countable_left (f := fun q : β × ℕ => f q.1 q.2) hf).comp
    (measurable_id.prodMk hg)

private theorem measurable_comp_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} {g : α → β} {h : α → γ}
    (hf : Measurable f) (hg : Measurable g) (heq : ∀ x, h x = f (g x)) :
    Measurable h := by
  have : h = f ∘ g := funext heq
  rw [this]
  exact hf.comp hg

private theorem measurable_list_foldl_id {step : γ → α → γ} (init : γ)
    (hstep : Measurable fun p : γ × α => step p.1 p.2) :
    Measurable fun l : List α => l.foldl step init :=
  measurable_list_foldl (step := fun (_ : List α) acc a => step acc a)
    (init := fun _ => init) (l := id)
    (hstep.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    measurable_const measurable_id

omit [MeasurableSpace α] in
theorem measurable_list_foldl_const {step : β → γ → α → γ} {init : β → γ} (l : List α)
    (hstep : ∀ a, Measurable fun p : β × γ => step p.1 p.2 a) (hinit : Measurable init) :
    Measurable fun x => l.foldl (fun acc a => step x acc a) (init x) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
      exact ih ((hstep a).comp (measurable_id.prodMk hinit))

private theorem measurable_list_filter' {p : β → α → Bool} {l : β → List α}
    (hp : Measurable fun q : β × α => p q.1 q.2) (hl : Measurable l) :
    Measurable fun x => (l x).filter (p x) := by
  have heq : (fun x => (l x).filter (p x))
      = fun x => (l x).filterMap fun a => if p x a then some a else none := by
    funext x
    induction l x with
    | nil => rfl
    | cons a as ih => simp only [List.filter_cons, List.filterMap_cons, ih]; cases p x a <;> rfl
  rw [heq]
  exact measurable_list_filterMap
    (measurable_cond' hp (measurable_some.comp measurable_snd) measurable_const) hl

private theorem measurable_list_find?' {p : β → α → Bool} {l : β → List α}
    (hp : Measurable fun q : β × α => p q.1 q.2) (hl : Measurable l) :
    Measurable fun x => (l x).find? (p x) := by
  have heq : (fun x => (l x).find? (p x))
      = fun x => (l x).foldl (fun acc a =>
          acc.elim (if p x a then some a else none) some) none := by
    funext x
    have hgen : ∀ (xs : List α) (init : Option α),
        xs.foldl (fun acc a => acc.elim (if p x a then some a else none) some) init
        = init.or (xs.find? (p x)) := by
      intro xs
      induction xs with
      | nil => intro init; cases init <;> rfl
      | cons a as ih =>
          intro init
          cases init with
          | some y => simpa using ih (some y)
          | none =>
              simp only [List.foldl_cons, List.find?_cons, Option.elim_none]
              cases hpa : p x a with
              | true => simpa using ih (some a)
              | false => simpa using ih none
    simpa using (hgen (l x) none).symm
  rw [heq]
  refine measurable_list_foldl ?_ measurable_const hl
  refine measurable_opt_elim ?_ (measurable_some.comp measurable_snd)
    (measurable_snd.comp measurable_fst)
  exact measurable_cond' (hp.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (measurable_some.comp measurable_snd) measurable_const

private theorem measurable_list_any' {p : β → α → Bool} {l : β → List α}
    (hp : Measurable fun q : β × α => p q.1 q.2) (hl : Measurable l) :
    Measurable fun x => (l x).any (p x) := by
  have heq : (fun x => (l x).any (p x))
      = fun x => ((l x).find? (p x)).isSome := by
    funext x
    induction l x with
    | nil => rfl
    | cons a as ih =>
        simp only [List.any_cons, List.find?_cons]
        cases p x a <;> simp [ih]
  rw [heq]
  exact measurable_option_isSome (measurable_list_find?' hp hl)

private theorem measurable_list_all' {p : β → α → Bool} {l : β → List α}
    (hp : Measurable fun q : β × α => p q.1 q.2) (hl : Measurable l) :
    Measurable fun x => (l x).all (p x) := by
  have heq : (fun x => (l x).all (p x))
      = fun x => !((l x).any fun a => !(p x a)) := by
    funext x
    induction l x with
    | nil => rfl
    | cons a as ih => simp only [List.all_cons, List.any_cons, Bool.not_or, Bool.not_not, ih]
  rw [heq]
  exact measurable_bool_not (measurable_list_any' (measurable_bool_not hp) hl)

private theorem measurable_list_head?' {l : β → List α} (hl : Measurable l) :
    Measurable fun x => (l x).head? := by
  rw [show (fun x => (l x).head?) = fun x => (l x)[0]? by funext x; cases l x <;> rfl]
  exact measurable_list_getElem?_const hl 0

private theorem measurable_list_getD' {l : β → List α} {i : β → ℕ} {d : β → α}
    (hl : Measurable l) (hi : Measurable i) (hd : Measurable d) :
    Measurable fun x => (l x).getD (i x) (d x) := by
  rw [show (fun x => (l x).getD (i x) (d x)) = fun x => ((l x)[i x]?).getD (d x) by
    funext x; rfl]
  exact measurable_option_getD hd (measurable_list_getElem? hl hi)

private theorem measurable_list_drop' {l : β → List α} {n : β → ℕ}
    (hl : Measurable l) (hn : Measurable n) :
    Measurable fun x => (l x).drop (n x) := by
  rw [measurable_list_iff]
  refine ⟨?_, fun k => ?_⟩
  · simp only [List.length_drop]
    exact (Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 - p.2)).comp
      ((measurable_list_length hl).prodMk hn)
  · simp only [List.getElem?_drop]
    exact measurable_list_getElem? hl
      ((Measurable.of_discrete (f := fun m : ℕ => m + k)).comp hn)

private theorem measurable_list_take' {l : β → List α} {n : β → ℕ}
    (hl : Measurable l) (hn : Measurable n) :
    Measurable fun x => (l x).take (n x) := by
  rw [measurable_list_iff]
  refine ⟨?_, fun k => ?_⟩
  · simp only [List.length_take]
    exact (Measurable.of_discrete (f := fun p : ℕ × ℕ => min p.1 p.2)).comp
      (hn.prodMk (measurable_list_length hl))
  · rw [show (fun x => ((l x).take (n x))[k]?)
        = fun x => if k < n x then (l x)[k]? else none by
      funext x; by_cases h : k < n x <;> simp [h]]
    exact Measurable.ite (measurableSet_lt measurable_const hn)
      (measurable_list_getElem?_const hl k) measurable_const

private theorem measurable_list_reverse' {l : β → List α} (hl : Measurable l) :
    Measurable fun x => (l x).reverse := by
  have heq : (fun x => (l x).reverse)
      = fun x => (l x).foldl (fun acc a => a :: acc) [] := by
    funext x
    have hgen : ∀ (xs acc : List α), xs.foldl (fun a y => y :: a) acc = xs.reverse ++ acc := by
      intro xs; induction xs with
      | nil => intro acc; rfl
      | cons a as ih => intro acc; simp [ih]
    have h0 := (hgen (l x) []).symm
    simp only [List.append_nil] at h0
    exact h0
  rw [heq]
  exact measurable_list_foldl
    (measurable_list_cons measurable_snd (measurable_snd.comp measurable_fst)) measurable_const hl

private theorem measurable_list_flatMap' {f : β → α → List γ} {l : β → List α}
    (hf : Measurable fun q : β × α => f q.1 q.2) (hl : Measurable l) :
    Measurable fun x => (l x).flatMap (f x) := by
  have heq : (fun x => (l x).flatMap (f x))
      = fun x => (l x).foldl (fun acc a => acc ++ f x a) [] := by
    funext x
    have hgen : ∀ (xs acc : List α),
        xs.foldl (fun a y => a ++ f x y) (acc.flatMap (f x)) = (acc ++ xs).flatMap (f x) := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons a as ih =>
          intro acc
          simpa [List.append_assoc] using ih (acc ++ [a])
    simpa using (hgen (l x) []).symm
  rw [heq]
  exact measurable_list_foldl
    (measurable_list_append (measurable_snd.comp measurable_fst)
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    measurable_const hl

private theorem measurable_list_set' {l : β → List α} {i : β → ℕ} {v : β → α}
    (hl : Measurable l) (hi : Measurable i) (hv : Measurable v) :
    Measurable fun x => (l x).set (i x) (v x) := by
  rw [measurable_list_iff]
  refine ⟨by simpa only [List.length_set] using measurable_list_length hl, fun k => ?_⟩
  rw [show (fun x => ((l x).set (i x) (v x))[k]?)
      = fun x => if i x = k ∧ k < (l x).length then some (v x) else (l x)[k]? by
    funext x
    by_cases h1 : i x = k
    · subst h1
      by_cases h2 : i x < (l x).length
      · simp [h2]
      · simp [h2]
    · simp [h1]]
  refine Measurable.ite ?_ (measurable_some.comp hv) (measurable_list_getElem?_const hl k)
  exact ((measurableSet_singleton k).preimage hi).inter
    (measurableSet_lt measurable_const (measurable_list_length hl))

private theorem measurable_pushBounded {cap : ℕ} {x : β → α} {xs : β → List α}
    (hx : Measurable x) (hxs : Measurable xs) :
    Measurable fun b => pushBounded cap (x b) (xs b) := by
  unfold pushBounded
  have hys : Measurable fun b => xs b ++ [x b] :=
    measurable_list_append hxs (measurable_list_cons hx (measurable_const (a := [])))
  exact measurable_list_drop' hys
    ((Measurable.of_discrete (f := fun n : ℕ => n - cap)).comp (measurable_list_length hys))

theorem measurable_assocGet {κ : Type} [DecidableEq κ] [Countable κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {m : β → List (κ × α)} {k : β → κ} {d : β → α}
    (hm : Measurable m) (hk : Measurable k) (hd : Measurable d) :
    Measurable fun x => assocGet (m x) (k x) (d x) := by
  have heq : (fun x => assocGet (m x) (k x) (d x))
      = fun x => ((m x).find? fun e => decide (e.1 = k x)).elim (d x) Prod.snd := by
    funext x; unfold assocGet; cases (m x).find? (fun e => decide (e.1 = k x)) <;> rfl
  rw [heq]
  refine measurable_opt_elim hd (measurable_snd.comp measurable_snd) ?_
  refine measurable_list_find?' ?_ hm
  exact (Measurable.of_discrete (f := fun p : κ × κ => decide (p.2 = p.1))).comp
    ((hk.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

omit [MeasurableSpace α] in
private theorem assocSet_eq_foldl {κ : Type} [DecidableEq κ] (m : List (κ × α)) (k : κ) (v : α) :
    assocSet m k v
      = let res := m.foldl (fun (acc : List (κ × α) × Bool) (e : κ × α) =>
          if !acc.2 && decide (e.1 = k) then (acc.1 ++ [(k, v)], true)
          else (acc.1 ++ [e], acc.2)) ([], false)
        if res.2 then res.1 else res.1 ++ [(k, v)] := by
  have hgen : ∀ (xs pre : List (κ × α)) (found : Bool),
      (let res := xs.foldl (fun (acc : List (κ × α) × Bool) (e : κ × α) =>
          if !acc.2 && decide (e.1 = k) then (acc.1 ++ [(k, v)], true)
          else (acc.1 ++ [e], acc.2)) (pre, found)
        if res.2 then res.1 else res.1 ++ [(k, v)])
      = if found then pre ++ xs else pre ++ assocSet xs k v := by
    intro xs
    induction xs with
    | nil =>
        intro pre found
        cases found <;> simp [assocSet]
    | cons hd tl ih =>
        intro pre found
        rcases hd with ⟨k', v'⟩
        cases found with
        | true =>
            simpa [List.append_assoc] using ih (pre ++ [(k', v')]) true
        | false =>
            by_cases h : k' = k
            · subst h
              simpa [assocSet, List.append_assoc] using ih (pre ++ [(k', v)]) true
            · simp only [List.foldl_cons, Bool.not_false, Bool.true_and,
                Bool.false_eq_true, ↓reduceIte, assocSet, h]
              simpa [List.append_assoc] using ih (pre ++ [(k', v')]) false
  simpa using (hgen m [] false).symm

private theorem measurable_assocSet {κ : Type} [DecidableEq κ] [Countable κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {m : β → List (κ × α)} {k : β → κ} {v : β → α}
    (hm : Measurable m) (hk : Measurable k) (hv : Measurable v) :
    Measurable fun x => assocSet (m x) (k x) (v x) := by
  have heq : (fun x => assocSet (m x) (k x) (v x))
      = fun x =>
          let res := (m x).foldl (fun (acc : List (κ × α) × Bool) (e : κ × α) =>
            if !acc.2 && decide (e.1 = k x) then (acc.1 ++ [(k x, v x)], true)
            else (acc.1 ++ [e], acc.2)) ([], false)
          if res.2 then res.1 else res.1 ++ [(k x, v x)] :=
    funext fun x => assocSet_eq_foldl (m x) (k x) (v x)
  rw [heq]
  have hres : Measurable fun x => (m x).foldl (fun (acc : List (κ × α) × Bool) (e : κ × α) =>
      if !acc.2 && decide (e.1 = k x) then (acc.1 ++ [(k x, v x)], true)
      else (acc.1 ++ [e], acc.2)) ([], false) := by
    refine measurable_list_foldl ?_ measurable_const hm
    have hcond : Measurable fun q : (β × (List (κ × α) × Bool)) × (κ × α) =>
        !q.1.2.2 && decide (q.2.1 = k q.1.1) :=
      measurable_bool_and (measurable_bool_not (measurable_snd.comp (measurable_snd.comp measurable_fst)))
        ((Measurable.of_discrete (f := fun p : κ × κ => decide (p.1 = p.2))).comp
          ((measurable_fst.comp measurable_snd).prodMk (hk.comp (measurable_fst.comp measurable_fst))))
    refine measurable_cond' hcond ?_ ?_
    · exact (measurable_list_append (measurable_fst.comp (measurable_snd.comp measurable_fst))
        (measurable_list_cons
          ((hk.comp (measurable_fst.comp measurable_fst)).prodMk
            (hv.comp (measurable_fst.comp measurable_fst)))
          measurable_const)).prodMk measurable_const
    · exact (measurable_list_append (measurable_fst.comp (measurable_snd.comp measurable_fst))
        (measurable_list_cons measurable_snd measurable_const)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact measurable_cond' (measurable_snd.comp hres) (measurable_fst.comp hres)
    (measurable_list_append (measurable_fst.comp hres)
      (measurable_list_cons (hk.prodMk hv) measurable_const))

private def mergeFuel : ℕ → List ℝ → List ℝ → List ℝ
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
      if AlgScalar.le x y then x :: mergeFuel n xs (y :: ys)
      else y :: mergeFuel n (x :: xs) ys

private theorem mergeFuel_eq (xs ys : List ℝ) :
    ∀ n, xs.length + ys.length < n → mergeFuel n xs ys = mergeSortedK xs ys := by
  induction xs generalizing ys with
  | nil =>
      intro n hn
      cases n with
      | zero => omega
      | succ n' => simp [mergeFuel, mergeSortedK]
  | cons x xs ihx =>
      induction ys with
      | nil =>
          intro n hn
          cases n with
          | zero => omega
          | succ n' => simp [mergeFuel, mergeSortedK]
      | cons y ys ihy =>
          intro n hn
          cases n with
          | zero => omega
          | succ n' =>
              simp only [mergeFuel, mergeSortedK]
              split_ifs with h
              · congr 1; exact ihx (y :: ys) n' (by simp only [List.length_cons] at hn ⊢; omega)
              · congr 1; exact ihy n' (by simp only [List.length_cons] at hn ⊢; omega)

private theorem measurable_mergeFuel (n : ℕ) :
    Measurable fun p : List ℝ × List ℝ => mergeFuel n p.1 p.2 := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have heq : (fun p : List ℝ × List ℝ => mergeFuel (n + 1) p.1 p.2)
          = fun p => p.1.head?.elim p.2 fun x =>
              p.2.head?.elim p.1 fun y =>
                if AlgScalar.le x y then x :: mergeFuel n (p.1.drop 1) p.2
                else y :: mergeFuel n p.1 (p.2.drop 1) := by
        funext ⟨xs, ys⟩
        cases xs with
        | nil => rfl
        | cons x xs =>
            cases ys with
            | nil => rfl
            | cons y ys => rfl
      rw [heq]
      refine measurable_opt_elim measurable_snd ?_ (measurable_list_head?' measurable_fst)
      refine measurable_opt_elim (measurable_fst.comp measurable_fst) ?_
        (measurable_list_head?' (measurable_snd.comp measurable_fst))
      have hcond : Measurable fun z : ((List ℝ × List ℝ) × ℝ) × ℝ => AlgScalar.le z.1.2 z.2 :=
        measurable_sLe (measurable_snd.comp measurable_fst) measurable_snd
      refine measurable_cond' hcond ?_ ?_
      · exact measurable_list_cons (measurable_snd.comp measurable_fst)
          (ih.comp ((measurable_list_drop'
            (measurable_fst.comp (measurable_fst.comp measurable_fst))
            measurable_const).prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))))
      · exact measurable_list_cons measurable_snd
          (ih.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_list_drop' (measurable_snd.comp (measurable_fst.comp measurable_fst))
              measurable_const)))

private theorem measurable_mergeSortedK {a b : β → List ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => mergeSortedK (a x) (b x) := by
  have heq : (fun x => mergeSortedK (a x) (b x))
      = fun x => mergeFuel ((a x).length + (b x).length + 1) (a x) (b x) :=
    funext fun x => (mergeFuel_eq (a x) (b x) _ (Nat.lt_succ_self _)).symm
  rw [heq]
  have hcomp := (measurable_from_prod_countable_left (f := fun p : (List ℝ × List ℝ) × ℕ =>
      mergeFuel p.2 p.1.1 p.1.2) fun n => measurable_mergeFuel n).comp
    ((ha.prodMk hb).prodMk
      ((Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 + p.2 + 1)).comp
        ((measurable_list_length ha).prodMk (measurable_list_length hb))))
  exact hcomp

private theorem measurable_mergeSortK_const (fuel : ℕ) :
    Measurable (mergeSortK (K := ℝ) fuel) := by
  induction fuel with
  | zero => exact measurable_id
  | succ fuel ih =>
      have hlen := measurable_list_length (measurable_id (α := List ℝ))
      refine Measurable.ite (measurableSet_le hlen measurable_const) measurable_id ?_
      have hmid : Measurable fun xs : List ℝ => xs.length / 2 :=
        (Measurable.of_discrete (f := fun n : ℕ => n / 2)).comp hlen
      exact measurable_mergeSortedK (ih.comp (measurable_list_take' measurable_id hmid))
        (ih.comp (measurable_list_drop' measurable_id hmid))

private theorem measurable_medianK {xs : β → List ℝ} (hxs : Measurable xs) :
    Measurable fun x => medianK (xs x) := by
  unfold medianK
  have hs : Measurable fun x => mergeSortK (xs x).length (xs x) :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × List ℝ => mergeSortK p.1 p.2)
      measurable_mergeSortK_const).comp ((measurable_list_length hxs).prodMk hxs)
  have hemp0 : Measurable fun x => decide ((mergeSortK (xs x).length (xs x)).length = 0) :=
    (Measurable.of_discrete (f := fun n : ℕ => decide (n = 0))).comp (measurable_list_length hs)
  have hemp_eq : (fun x => (mergeSortK (xs x).length (xs x)).isEmpty)
      = fun x => decide ((mergeSortK (xs x).length (xs x)).length = 0) :=
    funext fun x => by cases mergeSortK (xs x).length (xs x) <;> rfl
  refine measurable_cond' (hemp_eq.symm ▸ hemp0) measurable_const ?_
  exact measurable_list_getD' hs
    ((Measurable.of_discrete (f := fun n : ℕ => n / 2)).comp (measurable_list_length hs))
    measurable_const

private theorem measurable_list_discrete {α : Type} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] : DiscreteMeasurableSpace (List α) := by
  refine ⟨fun s => ?_⟩
  have hsing_opt : ∀ o : Option α, MeasurableSet ({o} : Set (Option α)) := fun o => by
    have hpre : ({o} : Set (Option α)) = optionEmbed ⁻¹' {optionEmbed o} := by
      ext o'; simp only [Set.mem_singleton_iff, Set.mem_preimage]
      cases o <;> cases o' <;> simp [optionEmbed]
    rw [hpre]
    refine MeasurableSet.preimage ?_ measurable_optionEmbed
    cases o with
    | none =>
        have : ({Sum.inl ()} : Set (Unit ⊕ α)) = Sum.inl '' Set.univ := by ext x; cases x <;> simp
        dsimp only [optionEmbed]; rw [this]; exact MeasurableSet.inl_image MeasurableSet.univ
    | some a =>
        have : ({Sum.inr a} : Set (Unit ⊕ α)) = Sum.inr '' {a} := by ext x; cases x <;> simp
        dsimp only [optionEmbed]; rw [this]; exact MeasurableSet.inr_image (MeasurableSet.of_discrete)
  have hsing : ∀ l : List α, MeasurableSet ({l} : Set (List α)) := fun l => by
    have heq : ({l} : Set (List α))
        = (fun xs : List α => xs.length) ⁻¹' {l.length}
          ∩ ⋂ k : ℕ, (fun xs : List α => xs[k]?) ⁻¹' {l[k]?} := by
      ext xs
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
      exact ⟨fun h => by subst h; exact ⟨rfl, fun _ => rfl⟩,
        fun ⟨_, hk⟩ => List.ext_getElem? hk⟩
    rw [heq]
    refine ((measurableSet_singleton _).preimage (measurable_list_length measurable_id)).inter ?_
    exact MeasurableSet.iInter fun k =>
      (hsing_opt l[k]?).preimage (measurable_list_getElem?_const measurable_id k)
  rw [show s = ⋃ l ∈ s, ({l} : Set (List α)) by ext l; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun l _ => hsing l

end GenericCombinators

/-! ## Section 3: Constructor/projection measurability & `UnifiedAlgKernel` handlers -/

section AlgConstructors

variable {H : Type} {R : ℕ} [MeasurableSpace H] {β : Type*} [MeasurableSpace β]

private theorem measurable_halfSyncWin_mk {ho : β → Bool} {ws mf tmf mb tmb mr : β → ℝ}
    (h1 : Measurable ho) (h2 : Measurable ws) (h3 : Measurable mf) (h4 : Measurable tmf)
    (h5 : Measurable mb) (h6 : Measurable tmb) (h7 : Measurable mr) :
    Measurable fun x => HalfSyncWin.mk (ho x) (ws x) (mf x) (tmf x) (mb x) (tmb x) (mr x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceHalfSyncWin, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk (h6.prodMk h7))))))

private theorem measurable_halfSyncWin_combine {p q : β → HalfSyncWin ℝ}
    (hp : Measurable p) (hq : Measurable q) :
    Measurable fun x => (p x).combine (q x) := by
  have f : Measurable (fun w : HalfSyncWin ℝ => w.minF) :=
    (comap_measurable halfSyncWinEmbed).snd.snd.fst
  have tf : Measurable (fun w : HalfSyncWin ℝ => w.tMinF) :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.fst
  have b : Measurable (fun w : HalfSyncWin ℝ => w.minB) :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.fst
  have tb : Measurable (fun w : HalfSyncWin ℝ => w.tMinB) :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.snd.fst
  have r : Measurable (fun w : HalfSyncWin ℝ => w.minRtt) :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.snd.snd
  exact measurable_halfSyncWin_mk measurable_const
    ((comap_measurable halfSyncWinEmbed).snd.fst.comp hp)
    ((f.comp hp).min (f.comp hq))
    (measurable_cond' (measurable_sLt (f.comp hq) (f.comp hp)) (tf.comp hq) (tf.comp hp))
    ((b.comp hp).min (b.comp hq))
    (measurable_cond' (measurable_sLt (b.comp hq) (b.comp hp)) (tb.comp hq) (tb.comp hp))
    ((r.comp hp).min (r.comp hq))

private theorem measurable_peerSyncState_mk {a b c : β → HalfSyncWin ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun x => PeerSyncState.mk (a x) (b x) (c x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpacePeerSyncState, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (ha.prodMk (hb.prodMk hc))

private theorem measurable_algEdgeEst_mk {a b c d : β → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d) :
    Measurable fun x => AlgEdgeEst.mk (a x) (b x) (c x) (d x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgEdgeEst, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (ha.prodMk (hb.prodMk (hc.prodMk hd)))

private theorem measurable_algSyncInfoEmbed :
    Measurable (algSyncInfoEmbed (R := R)) :=
  Measurable.mono (comap_measurable _) le_sup_left le_rfl

private theorem measurable_algSyncInfoLevelEmbed :
    Measurable (algSyncInfoLevelEmbed (R := R)) :=
  Measurable.mono (comap_measurable _) le_sup_right le_rfl

private theorem measurable_algSyncInfo_mk {a b c : β → ℝ} {pl l : β → List (Fin R × ℝ)}
    {sw ep : β → ℕ} {rd : β → Bool} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hpl : Measurable pl) (hl : Measurable l) (hsw : Measurable sw) (hep : Measurable ep)
    (hrd : Measurable rd) :
    Measurable fun x => AlgSyncInfo.mk (a x) (b x) (c x) (pl x) (l x) (sw x) (ep x) (rd x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgSyncInfo, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_comp]
  refine sup_le ?_ ?_
  · exact measurable_iff_comap_le.mp (ha.prodMk (hb.prodMk (hc.prodMk (hl.prodMk (hep.prodMk hrd)))))
  · exact measurable_iff_comap_le.mp (hpl.prodMk hsw)

private theorem measurable_algSpeakerStats_mk {cnt : β → List ℕ} {u t : β → ℕ} {hp : β → Bool}
    {pd js : β → ℝ} {jc : β → ℕ} (h1 : Measurable cnt) (h2 : Measurable u) (h3 : Measurable t)
    (h4 : Measurable hp) (h5 : Measurable pd) (h6 : Measurable js) (h7 : Measurable jc)
    {stock : β → Option (ℝ × ℝ × ℝ)} (h8 : Measurable stock) :
    Measurable fun x => AlgSpeakerStats.mk (cnt x) (u x) (t x) (hp x) (pd x) (js x) (jc x) (stock x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgSpeakerStats, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk (h6.prodMk (h7.prodMk h8)))))))

private theorem measurable_algAction_mk {s : β → List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))}
    {t : β → List ℝ} {pl : β → List (ℕ × ℝ)}
    (hs : Measurable s) (ht : Measurable t) (hpl : Measurable pl) :
    Measurable fun x => AlgAction.mk (s x) (t x) (pl x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgAction, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (hs.prodMk (ht.prodMk hpl))

private theorem measurable_algOutcome_mk {st : β → AlgState H R ℝ}
    {ct : β → List (H × AlgMsg H R ℝ)} {au : β → List (H × AlgMsg H R ℝ × ℕ × ℕ)}
    {pl : β → List (ℕ × ℝ)} (h1 : Measurable st) (h2 : Measurable ct) (h3 : Measurable au)
    (h4 : Measurable pl) :
    Measurable fun x => AlgOutcome.mk (st x) (ct x) (au x) (pl x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgOutcome, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (h1.prodMk (h2.prodMk (h3.prodMk h4)))

private theorem measurable_algState_of_groups {f : β → AlgState H R ℝ}
    (g1 : Measurable fun x => ((f x).log, (f x).ticking, (f x).peerSync, (f x).edges,
      (f x).sync, (f x).syncRxTime))
    (g2 : Measurable fun x => ((f x).capRing, (f x).capCount, (f x).capOrigin,
      (f x).hasCapOrigin, (f x).lastTarget))
    (g3 : Measurable fun x => ((f x).outRing, (f x).outCount, (f x).outOrigin, (f x).cache,
      (f x).lastRetx, (f x).held))
    (g4 : Measurable fun x => ((f x).capRef, (f x).pongFence, (f x).rxMax, (f x).missing,
      (f x).epochId, (f x).epochCap))
    (g5 : Measurable fun x => ((f x).curRoundStats, (f x).roundHist, (f x).levels,
      (f x).lastPlayed, (f x).pend, (f x).fecPar, (f x).dstNacks))
    (g6 : Measurable fun x => ((f x).prevLevels, (f x).switchFrame)) :
    Measurable f := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgState]
  simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
  refine sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_
  · exact measurable_iff_comap_le.mp g1
  · exact measurable_iff_comap_le.mp g2
  · exact measurable_iff_comap_le.mp g3
  · exact measurable_iff_comap_le.mp g4
  · exact measurable_iff_comap_le.mp g5
  · exact measurable_iff_comap_le.mp g6

theorem measurable_algState_g1 :
    Measurable fun s : AlgState H R ℝ =>
      (s.log, s.ticking, s.peerSync, s.edges, s.sync, s.syncRxTime) :=
  Measurable.mono (comap_measurable _) (le_trans (le_trans (le_trans (le_trans (le_trans
    le_sup_left le_sup_left) le_sup_left) le_sup_left) le_sup_left) le_rfl) le_rfl

theorem measurable_algState_g2 :
    Measurable fun s : AlgState H R ℝ =>
      (s.capRing, s.capCount, s.capOrigin, s.hasCapOrigin, s.lastTarget) :=
  Measurable.mono (comap_measurable _) (le_trans (le_trans (le_trans (le_trans
    le_sup_right le_sup_left) le_sup_left) le_sup_left) le_sup_left) le_rfl

theorem measurable_algState_g3 :
    Measurable fun s : AlgState H R ℝ =>
      (s.outRing, s.outCount, s.outOrigin, s.cache, s.lastRetx, s.held) :=
  Measurable.mono (comap_measurable _) (le_trans (le_trans (le_trans
    le_sup_right le_sup_left) le_sup_left) le_sup_left) le_rfl

private theorem measurable_algState_g4 :
    Measurable fun s : AlgState H R ℝ =>
      (s.capRef, s.pongFence, s.rxMax, s.missing, s.epochId, s.epochCap) :=
  Measurable.mono (comap_measurable _) (le_trans (le_trans le_sup_right le_sup_left) le_sup_left)
    le_rfl

/-- Identifies a requested replay epoch from the sender's own state. -/
theorem measurable_epochId :
    Measurable fun s : AlgState H R ℝ => s.epochId :=
  measurable_algState_g4.snd.snd.snd.snd.fst

theorem measurable_algState_g5 :
    Measurable fun s : AlgState H R ℝ =>
      (s.curRoundStats, s.roundHist, s.levels, s.lastPlayed, s.pend, s.fecPar, s.dstNacks) :=
  Measurable.mono (comap_measurable _) (le_trans le_sup_right le_sup_left) le_rfl

private theorem measurable_algState_g6 :
    Measurable fun s : AlgState H R ℝ => (s.prevLevels, s.switchFrame) :=
  Measurable.mono (comap_measurable _) le_sup_right le_rfl

omit [MeasurableSpace H] in
private theorem measurable_algMsg_ping {t1 : β → ℝ} (h1 : Measurable t1) :
    Measurable fun x => (AlgMsg.ping (t1 x) : AlgMsg H R ℝ) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgMsg, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_inl.comp h1)

omit [MeasurableSpace H] in
private theorem measurable_algMsg_pong {t1 t2 t3 : β → ℝ}
    (h1 : Measurable t1) (h2 : Measurable t2) (h3 : Measurable t3) :
    Measurable fun x => (AlgMsg.pong (t1 x) (t2 x) (t3 x) : AlgMsg H R ℝ) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgMsg, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (measurable_inr.comp (measurable_inl.comp (h1.prodMk (h2.prodMk h3))))

omit [MeasurableSpace H] in
private theorem measurable_algMsg_sync {info : β → AlgSyncInfo R ℝ} (hi : Measurable info) :
    Measurable fun x => (AlgMsg.sync (info x) : AlgMsg H R ℝ) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgMsg, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_inr.comp (measurable_inr.comp (measurable_inl.comp hi)))

omit [MeasurableSpace H] in
private theorem measurable_algMsg_audio {sq fi : β → ℕ} {cr tl : β → ℝ} {fr : β → Bool}
    {info : β → AlgSyncInfo R ℝ} (h1 : Measurable sq) (h2 : Measurable fi) (h3 : Measurable cr)
    (h4 : Measurable tl) (h5 : Measurable fr) (h6 : Measurable info) :
    Measurable fun x => (AlgMsg.audio (sq x) (fi x) (cr x) (tl x) (fr x) (info x) : AlgMsg H R ℝ) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgMsg, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp (measurable_inl.comp
      (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk h6)))))))))

omit [MeasurableSpace H] in
private theorem measurable_algMsg_feedback {ep : β → ℕ} {ms : β → List ℕ}
    {st : β → List (Fin R × AlgSpeakerStats ℝ)}
    (h1 : Measurable ep) (h2 : Measurable ms) (h3 : Measurable st) :
    Measurable fun x => (AlgMsg.feedback (ep x) (ms x) (st x) : AlgMsg H R ℝ) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgMsg, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
      (h1.prodMk (h2.prodMk h3))))))

omit [MeasurableSpace H] in
private theorem measurable_prod_sumElim {α₁ α₂ γ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace γ] {g₁ : β × α₁ → γ} {g₂ : β × α₂ → γ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable fun p : β × (α₁ ⊕ α₂) =>
      Sum.elim (fun a => g₁ (p.1, a)) (fun b => g₂ (p.1, b)) p.2 := by
  have heq : (fun p : β × (α₁ ⊕ α₂) =>
        Sum.elim (fun a => g₁ (p.1, a)) (fun b => g₂ (p.1, b)) p.2)
      = (Sum.elim g₁ g₂) ∘ (MeasurableEquiv.prodSumDistrib β α₁ α₂) := by
    funext ⟨x, s⟩; cases s <;> rfl
  rw [heq]
  exact (Measurable.sumElim hg₁ hg₂).comp (MeasurableEquiv.prodSumDistrib β α₁ α₂).measurable

omit [MeasurableSpace H] in
private theorem measurable_algMsg_elim {γ : Type*} [MeasurableSpace γ]
    {m : β → AlgMsg H R ℝ}
    {f1 : β → ℝ → γ}
    {f2 : β → ℝ × ℝ × ℝ → γ}
    {f3 : β → AlgSyncInfo R ℝ → γ}
    {f4 : β → ℕ × ℕ × ℝ × ℝ × Bool × AlgSyncInfo R ℝ → γ}
    {f5 : β → ℕ × List ℕ × List (Fin R × AlgSpeakerStats ℝ) → γ}
    (hm : Measurable m)
    (h1 : Measurable fun p : β × ℝ => f1 p.1 p.2)
    (h2 : Measurable fun p : β × (ℝ × ℝ × ℝ) => f2 p.1 p.2)
    (h3 : Measurable fun p : β × AlgSyncInfo R ℝ => f3 p.1 p.2)
    (h4 : Measurable fun p : β × (ℕ × ℕ × ℝ × ℝ × Bool × AlgSyncInfo R ℝ) => f4 p.1 p.2)
    (h5 : Measurable fun p : β × (ℕ × List ℕ × List (Fin R × AlgSpeakerStats ℝ)) => f5 p.1 p.2) :
    Measurable fun x => match m x with
      | .ping t1 => f1 x t1
      | .pong t1 t2 t3 => f2 x (t1, t2, t3)
      | .sync info => f3 x info
      | .audio sq fi cr tl fr info => f4 x (sq, fi, cr, tl, fr, info)
      | .feedback ep ms st => f5 x (ep, ms, st) := by
  have hemb : Measurable fun x => algMsgEmbed (m x) := (comap_measurable algMsgEmbed).comp hm
  have h45 := measurable_prod_sumElim h4 h5
  have h345 := measurable_prod_sumElim h3 h45
  have h2345 := measurable_prod_sumElim h2 h345
  have h12345 := measurable_prod_sumElim h1 h2345
  convert h12345.comp (measurable_id.prodMk hemb) using 1
  funext x; cases hmx : m x <;> simp [hmx, algMsgEmbed, Sum.elim]

private theorem measurable_algObs_elim {γ : Type*} [MeasurableSpace γ]
    {o : β → AlgObs H R ℝ}
    {f1 : β → List (ℕ × ℝ) × ℝ → γ}
    {f2 : β → Fin R × List ℕ × ℝ → γ}
    {f3 : β → H × AlgMsg H R ℝ × List ℕ × ℝ → γ}
    {f4 : β → γ}
    (ho : Measurable o)
    (h1 : Measurable fun p : β × (List (ℕ × ℝ) × ℝ) => f1 p.1 p.2)
    (h2 : Measurable fun p : β × (Fin R × List ℕ × ℝ) => f2 p.1 p.2)
    (h3 : Measurable fun p : β × (H × AlgMsg H R ℝ × List ℕ × ℝ) => f3 p.1 p.2)
    (h4 : Measurable f4) :
    Measurable fun x => match o x with
      | .handed fs rep => f1 x (fs, rep)
      | .asked r outs rep => f2 x (r, outs, rep)
      | .received org c b st => f3 x (org, c, b, st)
      | .timer => f4 x := by
  have hemb : Measurable fun x => algObsEmbed (o x) := (comap_measurable algObsEmbed).comp ho
  have h4' : Measurable fun p : β × Unit => f4 p.1 := h4.comp measurable_fst
  have h34 := measurable_prod_sumElim h3 h4'
  have h234 := measurable_prod_sumElim h2 h34
  have h1234 := measurable_prod_sumElim h1 h234
  convert h1234.comp (measurable_id.prodMk hemb) using 1
  funext x; cases hox : o x <;> simp [hox, algObsEmbed, Sum.elim]

end AlgConstructors

set_option linter.concreteInstances false

section KernelHandlersMeasurable

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] [MeasurableSpace H]
  [DiscreteMeasurableSpace H]
variable {β : Type*} [MeasurableSpace β]

private theorem measurable_clampSkewK {s : β → ℝ} (hs : Measurable s) :
    Measurable fun x => clampSkewK (s x) :=
  measurable_const.max (measurable_const.min hs)

private theorem measurable_clampSymK (cap : ℝ) {s : β → ℝ} (hs : Measurable s) :
    Measurable fun x => clampSymK cap (s x) :=
  measurable_const.max (measurable_const.min hs)

private theorem measurable_updatePeerSync (kn : TightKnobs ℝ) (slopeCap : ℝ)
    {now t1 t2 t3 t4 : β → ℝ} {ps : β → PeerSyncState ℝ}
    (hn : Measurable now) (h1 : Measurable t1) (h2 : Measurable t2) (h3 : Measurable t3)
    (h4 : Measurable t4) (hps : Measurable ps) :
    Measurable fun x => updatePeerSync kn slopeCap (now x) (t1 x) (t2 x) (t3 x) (t4 x) (ps x) := by
  unfold updatePeerSync
  let rep : β → ℝ := fun x => sSub (t3 x) (t2 x)
  let fwd : β → ℝ := fun x => sSub (t2 x) (t1 x)
  let bwd : β → ℝ := fun x => sSub (t4 x) (t3 x)
  let rtt : β → ℝ := fun x => sAdd (fwd x) (bwd x)
  have hrep : Measurable rep := h3.sub h2
  have hfwd : Measurable fwd := h2.sub h1
  have hbwd : Measurable bwd := h4.sub h3
  have hrtt : Measurable rtt := hfwd.add hbwd
  have hmin : Measurable fun x => minPongRtt (rep x) := measurable_const.mul hrep
  have hbad : Measurable fun x =>
      AlgScalar.lt (rep x) s0 || AlgScalar.lt kn.maxReplyLag (rep x)
        || AlgScalar.lt (t4 x) (t1 x) || AlgScalar.lt (now x) (t4 x)
        || AlgScalar.lt (sMul (sQ 1 4) kn.syncWin) (sSub (now x) (t1 x))
        || AlgScalar.lt (rtt x) (minPongRtt (rep x)) || AlgScalar.lt (sMul (sQ 2 1) kn.maxLat) (rtt x) :=
    measurable_bool_or
      (measurable_bool_or
        (measurable_bool_or
          (measurable_bool_or
            (measurable_bool_or
              (measurable_bool_or (measurable_sLt hrep measurable_const)
                (measurable_sLt measurable_const hrep))
              (measurable_sLt h4 h1))
            (measurable_sLt hn h4))
          (measurable_sLt measurable_const (hn.sub h1)))
        (measurable_sLt hrtt hmin))
      (measurable_sLt measurable_const hrtt)
  refine measurable_cond' hbad (hps.prodMk measurable_const) ?_
  have hprev2 : Measurable fun x => (ps x).prev2 :=
    (comap_measurable peerSyncStateEmbed).fst.comp hps
  have hprev1 : Measurable fun x => (ps x).prev1 :=
    (comap_measurable peerSyncStateEmbed).snd.fst.comp hps
  have hcur : Measurable fun x => (ps x).cur :=
    (comap_measurable peerSyncStateEmbed).snd.snd.comp hps
  have hc_ho : Measurable fun x => (ps x).cur.hasObs :=
    (comap_measurable halfSyncWinEmbed).fst.comp hcur
  have hc_ws : Measurable fun x => (ps x).cur.winStart :=
    (comap_measurable halfSyncWinEmbed).snd.fst.comp hcur
  have hc_mf : Measurable fun x => (ps x).cur.minF :=
    (comap_measurable halfSyncWinEmbed).snd.snd.fst.comp hcur
  have hc_tmf : Measurable fun x => (ps x).cur.tMinF :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.fst.comp hcur
  have hc_mb : Measurable fun x => (ps x).cur.minB :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.fst.comp hcur
  have hc_tmb : Measurable fun x => (ps x).cur.tMinB :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.snd.fst.comp hcur
  have hc_mr : Measurable fun x => (ps x).cur.minRtt :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.snd.snd.comp hcur
  have hrot : Measurable fun x =>
      !((ps x).cur.hasObs)
        || AlgScalar.le (sAdd (ps x).cur.winStart (sMul (sQ 1 2) kn.syncWin)) (now x) :=
    measurable_bool_or (measurable_bool_not hc_ho)
      (measurable_sLe (hc_ws.add_const (sMul (sQ 1 2) kn.syncWin)) hn)
  have hnf1 : Measurable fun x =>
      (if AlgScalar.lt (fwd x) (ps x).cur.minF then (fwd x, t1 x)
        else ((ps x).cur.minF, (ps x).cur.tMinF)).1 :=
    measurable_fst.comp
      (measurable_cond' (measurable_sLt hfwd hc_mf) (hfwd.prodMk h1) (hc_mf.prodMk hc_tmf))
  have hnf2 : Measurable fun x =>
      (if AlgScalar.lt (fwd x) (ps x).cur.minF then (fwd x, t1 x)
        else ((ps x).cur.minF, (ps x).cur.tMinF)).2 :=
    measurable_snd.comp
      (measurable_cond' (measurable_sLt hfwd hc_mf) (hfwd.prodMk h1) (hc_mf.prodMk hc_tmf))
  have hnb1 : Measurable fun x =>
      (if AlgScalar.lt (bwd x) (ps x).cur.minB then (bwd x, t4 x)
        else ((ps x).cur.minB, (ps x).cur.tMinB)).1 :=
    measurable_fst.comp
      (measurable_cond' (measurable_sLt hbwd hc_mb) (hbwd.prodMk h4) (hc_mb.prodMk hc_tmb))
  have hnb2 : Measurable fun x =>
      (if AlgScalar.lt (bwd x) (ps x).cur.minB then (bwd x, t4 x)
        else ((ps x).cur.minB, (ps x).cur.tMinB)).2 :=
    measurable_snd.comp
      (measurable_cond' (measurable_sLt hbwd hc_mb) (hbwd.prodMk h4) (hc_mb.prodMk hc_tmb))
  let triFn : β → HalfSyncWin ℝ × HalfSyncWin ℝ × HalfSyncWin ℝ := fun x =>
    if (!((ps x).cur.hasObs)
        || AlgScalar.le (sAdd (ps x).cur.winStart (sMul (sQ 1 2) kn.syncWin)) (now x)) then
      ((ps x).prev1, (ps x).cur, HalfSyncWin.mk true (now x) (fwd x) (t1 x) (bwd x) (t4 x) (rtt x))
    else
      ((ps x).prev2, (ps x).prev1, HalfSyncWin.mk (ps x).cur.hasObs (ps x).cur.winStart
        (if AlgScalar.lt (fwd x) (ps x).cur.minF then (fwd x, t1 x)
          else ((ps x).cur.minF, (ps x).cur.tMinF)).1
        (if AlgScalar.lt (fwd x) (ps x).cur.minF then (fwd x, t1 x)
          else ((ps x).cur.minF, (ps x).cur.tMinF)).2
        (if AlgScalar.lt (bwd x) (ps x).cur.minB then (bwd x, t4 x)
          else ((ps x).cur.minB, (ps x).cur.tMinB)).1
        (if AlgScalar.lt (bwd x) (ps x).cur.minB then (bwd x, t4 x)
          else ((ps x).cur.minB, (ps x).cur.tMinB)).2
        (sMin (ps x).cur.minRtt (rtt x)))
  have htri : Measurable triFn :=
    measurable_cond' hrot
      (hprev1.prodMk
        (hcur.prodMk (measurable_halfSyncWin_mk measurable_const hn hfwd h1 hbwd h4 hrtt)))
      (hprev2.prodMk
        (hprev1.prodMk (measurable_halfSyncWin_mk hc_ho hc_ws hnf1 hnf2 hnb1 hnb2 (hc_mr.min hrtt))))
  let p2 : β → HalfSyncWin ℝ := fun x => (triFn x).1
  let p1 : β → HalfSyncWin ℝ := fun x => (triFn x).2.1
  let c1 : β → HalfSyncWin ℝ := fun x => (triFn x).2.2
  have hp2 : Measurable p2 := measurable_fst.comp htri
  have hp1 : Measurable p1 := measurable_fst.comp (measurable_snd.comp htri)
  have hc1 : Measurable c1 := measurable_snd.comp (measurable_snd.comp htri)
  have hp1_ho : Measurable fun x => (p1 x).hasObs := (comap_measurable halfSyncWinEmbed).fst.comp hp1
  have hp1_tmf : Measurable fun x => (p1 x).tMinF :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.fst.comp hp1
  have hp1_tmb : Measurable fun x => (p1 x).tMinB :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.snd.fst.comp hp1
  let p1FreshFn : β → Bool := fun x =>
    (p1 x).hasObs
      && AlgScalar.le (p1 x).tMinF (now x)
      && AlgScalar.le (sSub (now x) (p1 x).tMinF) (sMul (sQ 3 2) kn.syncWin)
      && AlgScalar.le (p1 x).tMinB (now x)
      && AlgScalar.le (sSub (now x) (p1 x).tMinB) (sMul (sQ 3 2) kn.syncWin)
  have hp1Fresh : Measurable p1FreshFn :=
    measurable_bool_and
      (measurable_bool_and
        (measurable_bool_and
          (measurable_bool_and hp1_ho (measurable_sLe hp1_tmf hn))
          (measurable_sLe (hn.sub hp1_tmf) measurable_const))
        (measurable_sLe hp1_tmb hn))
      (measurable_sLe (hn.sub hp1_tmb) measurable_const)
  let useP12Fn : β → Bool := fun x => p1FreshFn x && (p2 x).hasObs
  have huseP12 : Measurable useP12Fn :=
    measurable_bool_and hp1Fresh ((comap_measurable halfSyncWinEmbed).fst.comp hp2)
  have hc1_ho : Measurable fun x => (c1 x).hasObs := (comap_measurable halfSyncWinEmbed).fst.comp hc1
  have hc1_tmf : Measurable fun x => (c1 x).tMinF :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.fst.comp hc1
  have hc1_tmb : Measurable fun x => (c1 x).tMinB :=
    (comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.snd.fst.comp hc1
  let c1FreshFn : β → Bool := fun x =>
    (c1 x).hasObs
      && AlgScalar.le (c1 x).tMinF (now x)
      && AlgScalar.le (sSub (now x) (c1 x).tMinF) (sMul (sQ 3 2) kn.syncWin)
      && AlgScalar.le (c1 x).tMinB (now x)
      && AlgScalar.le (sSub (now x) (c1 x).tMinB) (sMul (sQ 3 2) kn.syncWin)
  have hc1Fresh : Measurable c1FreshFn :=
    measurable_bool_and
      (measurable_bool_and
        (measurable_bool_and
          (measurable_bool_and hc1_ho (measurable_sLe hc1_tmf hn))
          (measurable_sLe (hn.sub hc1_tmf) measurable_const))
        (measurable_sLe hc1_tmb hn))
      (measurable_sLe (hn.sub hc1_tmb) measurable_const)
  let freshWFn : β → HalfSyncWin ℝ := fun x =>
    { hasObs := true, winStart := now x
      minF := fwd x, tMinF := t1 x, minB := bwd x, tMinB := t4 x, minRtt := rtt x }
  have hfreshW : Measurable freshWFn :=
    measurable_halfSyncWin_mk measurable_const hn hfwd h1 hbwd h4 hrtt
  let actFn : β → HalfSyncWin ℝ := fun x =>
    if p1FreshFn x = true then
      (if c1FreshFn x = true then (p1 x).combine (c1 x) else p1 x)
    else if c1FreshFn x = true then c1 x else freshWFn x
  let oldFn : β → HalfSyncWin ℝ := fun x =>
    if useP12Fn x = true then p2 x
    else if p1FreshFn x = true then p1 x else HalfSyncWin.empty
  have hact : Measurable actFn :=
    measurable_cond' hp1Fresh
      (measurable_cond' hc1Fresh (measurable_halfSyncWin_combine hp1 hc1) hp1)
      (measurable_cond' hc1Fresh hc1 hfreshW)
  have hold : Measurable oldFn :=
    measurable_cond' huseP12 hp2 (measurable_cond' hp1Fresh hp1 measurable_const)
  let offCur : β → ℝ := fun x => sMul (sQ 1 2) (sSub (actFn x).minF (actFn x).minB)
  let tCur : β → ℝ := fun x => sMul (sQ 1 2) (sAdd (actFn x).tMinF (actFn x).tMinB)
  let offPrev : β → ℝ := fun x => sMul (sQ 1 2) (sSub (oldFn x).minF (oldFn x).minB)
  let tPrev : β → ℝ := fun x => sMul (sQ 1 2) (sAdd (oldFn x).tMinF (oldFn x).tMinB)
  have h_offCur : Measurable offCur :=
    (((comap_measurable halfSyncWinEmbed).snd.snd.fst.comp hact).sub
      ((comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.fst.comp hact)).const_mul _
  have h_tCur : Measurable tCur :=
    (((comap_measurable halfSyncWinEmbed).snd.snd.snd.fst.comp hact).add
      ((comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.snd.fst.comp hact)).const_mul _
  have h_offPrev : Measurable offPrev :=
    (((comap_measurable halfSyncWinEmbed).snd.snd.fst.comp hold).sub
      ((comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.fst.comp hold)).const_mul _
  have h_tPrev : Measurable tPrev :=
    (((comap_measurable halfSyncWinEmbed).snd.snd.snd.fst.comp hold).add
      ((comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.snd.fst.comp hold)).const_mul _
  let dt : β → ℝ := fun x => sSub (tCur x) (tPrev x)
  have hdt : Measurable dt := h_tCur.sub h_tPrev
  let slFn : β → ℝ := fun x =>
    if (oldFn x).hasObs = true then
      if AlgScalar.le (sMul (sQ 1 4) kn.syncWin) (dt x) then
        clampSymK slopeCap (sDiv (sSub (offCur x) (offPrev x)) (dt x))
      else s0
    else s0
  have hslope : Measurable slFn :=
    measurable_cond' ((comap_measurable halfSyncWinEmbed).fst.comp hold)
      (measurable_cond' (measurable_sLe measurable_const hdt)
        (measurable_clampSymK slopeCap ((h_offCur.sub h_offPrev).div hdt)) measurable_const)
      measurable_const
  have hoffNow : Measurable fun x => sAdd (offCur x) (sMul (slFn x) (sSub (now x) (tCur x))) :=
    h_offCur.add (hslope.mul (hn.sub h_tCur))
  have hrttEst : Measurable fun x => sMax kn.rttFloor (actFn x).minRtt :=
    (measurable_const (a := kn.rttFloor)).max
      ((comap_measurable halfSyncWinEmbed).snd.snd.snd.snd.snd.snd.comp hact)
  exact (measurable_peerSyncState_mk hp2 hp1 hc1).prodMk
    (measurable_some.comp (measurable_algEdgeEst_mk hoffNow hslope hn hrttEst))

private theorem measurable_lookupEdge {edges : β → List (H × AlgEdgeEst ℝ)} {dst : β → H}
    (he : Measurable edges) (hd : Measurable dst) :
    Measurable fun x => lookupEdge (edges x) (dst x) := by
  unfold lookupEdge
  refine measurable_option_map (measurable_snd.comp measurable_snd) ?_
  refine measurable_list_find?' ?_ he
  exact (Measurable.of_discrete (f := fun p : H × H => decide (p.2 = p.1))).comp
    ((hd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

private theorem measurable_setEdgeEst {edges : β → List (H × AlgEdgeEst ℝ)} {dst : β → H}
    {e : β → AlgEdgeEst ℝ} (hed : Measurable edges) (hd : Measurable dst) (he : Measurable e) :
    Measurable fun x => setEdgeEst (edges x) (dst x) (e x) := by
  unfold setEdgeEst
  refine measurable_list_cons (hd.prodMk he) (measurable_list_filter' ?_ hed)
  exact (Measurable.of_discrete (f := fun p : H × H => decide (p.2 ≠ p.1))).comp
    ((hd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

omit [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_offsetFromSender (cfg : AlgConfig H R ℝ) (h : H)
    {st : β → AlgState H R ℝ} {t : β → ℝ} (hst : Measurable st) (ht : Measurable t) :
    Measurable fun x => offsetFromSender cfg h (st x) (t x) := by
  unfold offsetFromSender
  by_cases hh : h = cfg.sender
  · simp only [hh, ↓reduceIte]; exact measurable_const
  · simp only [hh, ↓reduceIte]
    have hsync : Measurable fun x => (st x).sync :=
      (measurable_algState_g1.comp hst).snd.snd.snd.snd.fst
    have h0 : Measurable fun x => (st x).sync.elim (s0 : ℝ) fun info =>
        let s := clampSkewK info.slope
        let dt := sSub (sSub (t x) info.off) info.refTime
        sAdd info.off (sDiv (sMul s dt) (sAdd s1 s)) := by
      refine measurable_opt_elim (measurable_const (a := (0 : ℝ))) ?_ hsync
      have hoff : Measurable fun p : β × AlgSyncInfo R ℝ => p.2.off :=
        measurable_algSyncInfoEmbed.fst.comp measurable_snd
      have hsl : Measurable fun p : β × AlgSyncInfo R ℝ => clampSkewK p.2.slope :=
        measurable_clampSkewK (measurable_algSyncInfoEmbed.snd.fst.comp measurable_snd)
      have href : Measurable fun p : β × AlgSyncInfo R ℝ => p.2.refTime :=
        measurable_algSyncInfoEmbed.snd.snd.fst.comp measurable_snd
      have hdt := ((ht.comp measurable_fst).sub hoff).sub href
      exact hoff.add ((hsl.mul hdt).div ((measurable_const (a := (1 : ℝ))).add hsl))
    convert h0 using 1
    funext x; cases (st x).sync <;> rfl

omit [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_syncIsFresh (cfg : AlgConfig H R ℝ) (kn : TightKnobs ℝ) (h : H)
    {st : β → AlgState H R ℝ} {now : β → ℝ} (hst : Measurable st) (hn : Measurable now) :
    Measurable fun x => syncIsFresh cfg kn h (st x) (now x) := by
  unfold syncIsFresh
  by_cases hh : h = cfg.sender
  · simp only [hh, ↓reduceIte]; exact measurable_const
  · simp only [hh, ↓reduceIte]
    have hsync : Measurable fun x => (st x).sync :=
      (measurable_algState_g1.comp hst).snd.snd.snd.snd.fst
    have hrx : Measurable fun x => (st x).syncRxTime :=
      (measurable_algState_g1.comp hst).snd.snd.snd.snd.snd
    have h0 : Measurable fun x => (st x).sync.elim false fun info =>
        info.ready && AlgScalar.le (st x).syncRxTime (now x)
          && AlgScalar.le (sSub (now x) (st x).syncRxTime) kn.syncWin := by
      refine measurable_opt_elim (measurable_const (a := false)) ?_ hsync
      exact measurable_bool_and
        (measurable_bool_and
          (measurable_algSyncInfoEmbed.snd.snd.snd.snd.snd.comp measurable_snd)
          (measurable_sLe (hrx.comp measurable_fst) (hn.comp measurable_fst)))
        (measurable_sLe ((hn.comp measurable_fst).sub (hrx.comp measurable_fst)) measurable_const)
    convert h0 using 1
    funext x; cases (st x).sync <;> rfl

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_applySync (kn : TightKnobs ℝ) {now : β → ℝ} {st : β → AlgState H R ℝ}
    {info : β → AlgSyncInfo R ℝ} (hn : Measurable now) (hst : Measurable st)
    (hi : Measurable info) :
    Measurable fun x => applySync kn (now x) (st x) (info x) := by
  have hg1 := measurable_algState_g1.comp hst
  have hg2 := measurable_algState_g2.comp hst
  have hg3 := measurable_algState_g3.comp hst
  have hg4 := measurable_algState_g4.comp hst
  have hg5 := measurable_algState_g5.comp hst
  have hg6 := measurable_algState_g6.comp hst
  have hsync : Measurable fun x => (st x).sync := hg1.snd.snd.snd.snd.fst
  have hrx : Measurable fun x => (st x).syncRxTime := hg1.snd.snd.snd.snd.snd
  have hep : Measurable fun x => (st x).epochId := hg4.snd.snd.snd.snd.fst
  have hcur : Measurable fun x => (st x).curRoundStats := hg5.fst
  have hlv : Measurable fun x => (st x).levels := hg5.snd.snd.fst
  have hlp : Measurable fun x => (st x).lastPlayed := hg5.snd.snd.snd.fst
  have hplv : Measurable fun x => (st x).prevLevels := hg6.fst
  have hsw : Measurable fun x => (st x).switchFrame := hg6.snd
  have hi_ref : Measurable fun x => (info x).refTime :=
    measurable_algSyncInfoEmbed.snd.snd.fst.comp hi
  have hi_lv : Measurable fun x => (info x).levels :=
    measurable_algSyncInfoEmbed.snd.snd.snd.fst.comp hi
  have hi_ep : Measurable fun x => (info x).epochId :=
    measurable_algSyncInfoEmbed.snd.snd.snd.snd.fst.comp hi
  have hi_rd : Measurable fun x => (info x).ready :=
    measurable_algSyncInfoEmbed.snd.snd.snd.snd.snd.comp hi
  have hi_plv : Measurable fun x => (info x).prevLevels :=
    measurable_algSyncInfoLevelEmbed.fst.comp hi
  have hi_sw : Measurable fun x => (info x).switchFrame :=
    measurable_algSyncInfoLevelEmbed.snd.comp hi
  have hplayed : Measurable fun x => (st x).lastPlayed.any fun e => e.2.isSome :=
    measurable_list_any' (measurable_option_isSome (measurable_snd.comp measurable_snd)) hlp
  let accFn : β → Bool := fun x => (st x).sync.elim (info x).ready fun prev =>
    !prev.ready || ((info x).ready && (!((st x).lastPlayed.any fun e => e.2.isSome)
      || decide (prev.epochId < (info x).epochId)
      || AlgScalar.le (sAdd prev.refTime kn.syncUpdatePeriod) (info x).refTime))
  have hacc : Measurable accFn := by
    refine measurable_opt_elim hi_rd ?_ hsync
    have hp_rd : Measurable fun p : β × AlgSyncInfo R ℝ => p.2.ready :=
      measurable_algSyncInfoEmbed.snd.snd.snd.snd.snd.comp measurable_snd
    have hp_ep : Measurable fun p : β × AlgSyncInfo R ℝ => p.2.epochId :=
      measurable_algSyncInfoEmbed.snd.snd.snd.snd.fst.comp measurable_snd
    have hp_ref : Measurable fun p : β × AlgSyncInfo R ℝ => p.2.refTime :=
      measurable_algSyncInfoEmbed.snd.snd.fst.comp measurable_snd
    refine measurable_bool_or (measurable_bool_not hp_rd)
      (measurable_bool_and (hi_rd.comp measurable_fst) ?_)
    refine measurable_bool_or (measurable_bool_or (measurable_bool_not (hplayed.comp measurable_fst))
      (measurable_decide' (measurableSet_lt hp_ep (hi_ep.comp measurable_fst))))
      (measurable_sLe (hp_ref.add_const kn.syncUpdatePeriod) (hi_ref.comp measurable_fst))
  have hrotSet : MeasurableSet {x | (st x).epochId < (info x).epochId} :=
    measurableSet_lt hep hi_ep
  have hrot : Measurable fun x => decide ((st x).epochId < (info x).epochId) :=
    measurable_decide' hrotSet
  have hi_lvEmp : Measurable fun x => (info x).levels.isEmpty := by
    have h1 : Measurable fun x => (info x).levels.length == 0 :=
      (Measurable.of_discrete (f := fun n : ℕ => n == 0)).comp (measurable_list_length hi_lv)
    convert h1 using 1; funext x; cases (info x).levels <;> rfl
  have hlvEmp : Measurable fun x => (st x).levels.isEmpty := by
    have h1 : Measurable fun x => (st x).levels.length == 0 :=
      (Measurable.of_discrete (f := fun n : ℕ => n == 0)).comp (measurable_list_length hlv)
    convert h1 using 1; funext x; cases (st x).levels <;> rfl
  let updLvFn : β → Bool := fun x =>
    !(info x).levels.isEmpty && ((st x).levels.isEmpty || decide ((st x).switchFrame < (info x).switchFrame))
  have hupdLv : Measurable updLvFn :=
    measurable_bool_and (measurable_bool_not hi_lvEmp)
      (measurable_bool_or hlvEmp (measurable_decide' (measurableSet_lt hsw hi_sw)))
  have hplv1 := measurable_cond' hupdLv hi_plv hplv
  have hlv1 := measurable_cond' hupdLv hi_lv hlv
  have hsw1 := measurable_cond' hupdLv hi_sw hsw
  have hsync1 := measurable_cond' hacc (measurable_some.comp hi) hsync
  have hrx1 := measurable_cond' hacc hn hrx
  have hep1 := measurable_cond' hrot hi_ep hep
  have hcur1 := measurable_cond' hrot (measurable_const (a := [])) hcur
  have hres : Measurable fun x =>
      { st x with
        sync := if accFn x = true then some (info x) else (st x).sync
        syncRxTime := if accFn x = true then now x else (st x).syncRxTime
        prevLevels := if updLvFn x = true then (info x).prevLevels else (st x).prevLevels
        levels := if updLvFn x = true then (info x).levels else (st x).levels
        switchFrame := if updLvFn x = true then (info x).switchFrame else (st x).switchFrame
        curRoundStats := if decide ((st x).epochId < (info x).epochId) = true then []
          else (st x).curRoundStats
        epochId := if decide ((st x).epochId < (info x).epochId) = true then (info x).epochId
          else (st x).epochId } :=
    measurable_algState_of_groups
      (hg1.fst.prodMk (hg1.snd.fst.prodMk (hg1.snd.snd.fst.prodMk
        (hg1.snd.snd.snd.fst.prodMk (hsync1.prodMk hrx1)))))
      hg2 hg3
      (hg4.fst.prodMk (hg4.snd.fst.prodMk (hg4.snd.snd.fst.prodMk
        (hg4.snd.snd.snd.fst.prodMk (hep1.prodMk hg4.snd.snd.snd.snd.snd)))))
      (hcur1.prodMk (hg5.snd.fst.prodMk (hlv1.prodMk hg5.snd.snd.snd)))
      (hplv1.prodMk hsw1)
  convert hres using 1
  funext x
  dsimp only [applySync, accFn, updLvFn]
  rcases Option.eq_none_or_eq_some (st x).sync with hs | ⟨prev, hs⟩ <;>
    simp only [hs, Option.elim, decide_eq_true_eq]

omit [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem measurable_levelEmpty {levels : β → List (Fin R × ℝ)}
    (hl : Measurable levels) : Measurable fun x => (levels x).isEmpty := by
  have hm : Measurable fun x => (levels x).length == 0 :=
    (Measurable.of_discrete (f := fun n : ℕ => n == 0)).comp (measurable_list_length hl)
  convert hm using 1; funext x; cases levels x <;> rfl

/-- The sender can price the radius of a fresh probe from its local
state and clock, including the case with no estimate for this host. -/
theorem measurable_clockEstimate (p : DerivedParams ℝ) (dst : H)
    {st : β → AlgState H R ℝ} {now : β → ℝ} (hs : Measurable st) (hn : Measurable now) :
    Measurable fun x => (lookupEdge (st x).edges dst).map fun e =>
      (!(st x).levels.isEmpty && AlgScalar.le (sSub (now x) e.refTime) p.fenceAge,
        edgeRadius p e (now x)) := by
  have hl := measurable_levelEmpty (measurable_algState_g5.snd.snd.fst.comp hs)
  have he : Measurable fun z : β × AlgEdgeEst ℝ => z.2 := measurable_snd
  have hf := (comap_measurable algEdgeEstEmbed).comp he
  have ha : Measurable fun z : β × AlgEdgeEst ℝ => (now z.1) - z.2.refTime :=
    (hn.comp measurable_fst).sub hf.snd.snd.fst
  have hm := (measurable_clampSymK p.syncSlopeCap hf.snd.fst).mul ha
  have hx := ((measurable_const (a := (sQ 1 2 : ℝ))).mul hf.snd.snd.snd).add hm.abs
  exact measurable_option_map ((measurable_bool_and (measurable_bool_not (hl.comp measurable_fst))
    (measurable_sLe ha (measurable_const (a := p.fenceAge)))).prodMk hx)
      (measurable_lookupEdge (measurable_algState_g1.snd.snd.snd.fst.comp hs)
        (measurable_const (a := dst)))

private theorem measurable_syncInfoFor (p : DerivedParams ℝ)
    {st : β → AlgState H R ℝ} {dst : β → H} {now : β → ℝ}
    (hst : Measurable st) (hd : Measurable dst) (hn : Measurable now) :
    Measurable fun x => syncInfoFor p (st x) (dst x) (now x) := by
  unfold syncInfoFor
  have hg1 := measurable_algState_g1.comp hst
  have hg4 := measurable_algState_g4.comp hst
  have hg5 := measurable_algState_g5.comp hst
  have hg6 := measurable_algState_g6.comp hst
  have hplvEmp := measurable_levelEmpty hg6.fst
  have hlvEmp := measurable_levelEmpty hg5.snd.snd.fst
  let prevLvlsFn : β → List (Fin R × ℝ) := fun x =>
    if (st x).prevLevels.isEmpty then []
    else (List.finRange R).map fun r => (r, assocGet (st x).prevLevels r s0)
  have hprevLvls : Measurable prevLvlsFn :=
    measurable_cond' hplvEmp (measurable_const (a := []))
      (measurable_list_map
        (measurable_snd.prodMk
          (measurable_assocGet (hg6.fst.comp measurable_fst) measurable_snd measurable_const))
        measurable_const)
  let lvlsFn : β → List (Fin R × ℝ) := fun x =>
    if (st x).levels.isEmpty then []
    else (List.finRange R).map fun r => (r, assocGet (st x).levels r s0)
  have hlvls : Measurable lvlsFn :=
    measurable_cond' hlvEmp (measurable_const (a := []))
      (measurable_list_map
        (measurable_snd.prodMk
          (measurable_assocGet (hg5.snd.snd.fst.comp measurable_fst) measurable_snd measurable_const))
        measurable_const)
  have hres : Measurable fun x => (lookupEdge (st x).edges (dst x)).elim
      (AlgSyncInfo.mk s0 s0 (now x) (prevLvlsFn x) (lvlsFn x) (st x).switchFrame (st x).epochId false)
      fun e =>
      AlgSyncInfo.mk
        (sAdd e.off (sMul (clampSymK p.syncSlopeCap e.slope) (sSub (now x) e.refTime)))
        (clampSymK p.syncSlopeCap e.slope) (now x) (prevLvlsFn x) (lvlsFn x) (st x).switchFrame (st x).epochId
        (AlgScalar.le (sSub (now x) e.refTime) p.fenceAge
          && AlgScalar.le (sAdd (sMul (sQ 1 2) e.minRtt)
            (AlgScalar.abs (sMul (clampSymK p.syncSlopeCap e.slope)
              (sSub (now x) e.refTime)))) p.syncBudget &&
        !(st x).levels.isEmpty) := by
    refine measurable_opt_elim
      (measurable_algSyncInfo_mk (measurable_const (a := (0 : ℝ))) (measurable_const (a := (0 : ℝ)))
        hn hprevLvls hlvls hg6.snd hg4.snd.snd.snd.snd.fst (measurable_const (a := false))) ?_
      (measurable_lookupEdge hg1.snd.snd.snd.fst hd)
    have he_off : Measurable fun p : β × AlgEdgeEst ℝ => p.2.off :=
      (comap_measurable algEdgeEstEmbed).fst.comp measurable_snd
    have he_sl : Measurable fun q : β × AlgEdgeEst ℝ => clampSymK p.syncSlopeCap q.2.slope :=
      measurable_clampSymK p.syncSlopeCap ((comap_measurable algEdgeEstEmbed).snd.fst.comp measurable_snd)
    have he_ref : Measurable fun p : β × AlgEdgeEst ℝ => p.2.refTime :=
      (comap_measurable algEdgeEstEmbed).snd.snd.fst.comp measurable_snd
    have he_rtt : Measurable fun p : β × AlgEdgeEst ℝ => p.2.minRtt :=
      (comap_measurable algEdgeEstEmbed).snd.snd.snd.comp measurable_snd
    have hfr := measurable_bool_and
      (measurable_sLe ((hn.comp measurable_fst).sub he_ref)
        (measurable_const (a := p.fenceAge)))
      (measurable_sLe (((measurable_const (a := (sQ 1 2 : ℝ))).mul he_rtt).add
        (he_sl.mul ((hn.comp measurable_fst).sub he_ref)).abs)
        (measurable_const (a := p.syncBudget)))
    have hoff := he_off.add (he_sl.mul ((hn.comp measurable_fst).sub he_ref))
    exact measurable_algSyncInfo_mk hoff he_sl (hn.comp measurable_fst)
      (hprevLvls.comp measurable_fst) (hlvls.comp measurable_fst) (hg6.snd.comp measurable_fst)
      (hg4.snd.snd.snd.snd.fst.comp measurable_fst)
      (measurable_bool_and hfr (measurable_bool_not (hlvEmp.comp measurable_fst)))
  convert hres using 1
  funext x; cases lookupEdge (st x).edges (dst x) <;> rfl

private theorem measurable_safeDevReport (tol refOff : ℝ) {now rep : β → ℝ}
    (hn : Measurable now) (hr : Measurable rep) :
    Measurable fun x => safeDevReport tol refOff (now x) (rep x) :=
  ((hn.add_const refOff).sub_const tol).max (((hn.add_const refOff).add_const tol).min hr)

private theorem measurable_updateDevOrigin (devWin : ℕ) (D : ℝ)
    {b : β → ℕ} {sr : β → ℝ} {ring : β → List (ℕ × ℝ)}
    (hb : Measurable b) (hsr : Measurable sr) (hr : Measurable ring) :
    Measurable fun x => updateDevOrigin devWin D (b x) (sr x) (ring x) := by
  unfold updateDevOrigin
  have hres := hsr.sub ((measurable_natCast' hb).mul_const D)
  have hr1 := measurable_pushBounded (cap := devWin) (hb.prodMk hres) hr
  exact hr1.prodMk (measurable_medianK (measurable_list_map (measurable_snd.comp measurable_snd) hr1))

private theorem measurable_gridBucket (latGrid : ℕ) (maxLat : ℝ) {d : β → ℝ} (hd : Measurable d) :
    Measurable fun x => gridBucket latGrid maxLat (d x) := by
  unfold gridBucket
  refine measurable_cond' (measurable_sLe hd measurable_const) measurable_const ?_
  refine measurable_cond' (measurable_sLt measurable_const hd) measurable_const ?_
  have hraw : Measurable fun x =>
      AlgScalar.floorNat (Real.sqrt (d x / maxLat) * ((max 1 latGrid : ℕ) : ℝ)) :=
    measurable_floorNat' ((Real.continuous_sqrt.measurable.comp (hd.div_const maxLat)).mul_const _)
  have hpt : Measurable fun x => gridPoint (max 1 latGrid) maxLat (AlgScalar.floorNat
      (Real.sqrt (d x / maxLat) * ((max 1 latGrid : ℕ) : ℝ))) :=
    (Measurable.of_discrete (f := gridPoint (max 1 latGrid) maxLat)).comp hraw
  have hidx := measurable_cond' (measurable_sLe hd hpt) hraw
    ((Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp hraw)
  exact (Measurable.of_discrete (f := fun n : ℕ => min (max 1 latGrid) n)).comp hidx

private theorem measurable_recordDelay (kn : TightKnobs ℝ)
    {s : β → AlgSpeakerStats ℝ} {d : β → ℝ}
    (hs : Measurable s) (hd : Measurable d) :
    Measurable fun x => recordDelay kn (s x) (d x) := by
  have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
  unfold recordDelay
  have hcnt := (comap_measurable algSpeakerStatsEmbed).fst.comp hs
  have hunr := (comap_measurable algSpeakerStatsEmbed).snd.fst.comp hs
  have htot := (comap_measurable algSpeakerStatsEmbed).snd.snd.fst.comp hs
  have hhp := (comap_measurable algSpeakerStatsEmbed).snd.snd.snd.fst.comp hs
  have hpd := (comap_measurable algSpeakerStatsEmbed).snd.snd.snd.snd.fst.comp hs
  have hjs := (comap_measurable algSpeakerStatsEmbed).snd.snd.snd.snd.snd.fst.comp hs
  have he := (comap_measurable algSpeakerStatsEmbed).snd.snd.snd.snd.snd.snd.comp hs
  have hjc := he.fst
  have hb := measurable_gridBucket (max 1 kn.latGrid) kn.maxLat hd
  have hdiff : Measurable fun x => |d x - (s x).prevDelay| := (hd.sub hpd).abs
  have hjit := measurable_cond'
    (measurable_bool_and hhp (measurable_sLt hdiff (measurable_const (a := kn.jitCap))))
    ((hjs.add hdiff).prodMk ((Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp hjc))
    (hjs.prodMk hjc)
  have htot1 := (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp htot
  have hunr1 := (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp hunr
  have hcnt1 := measurable_list_set' hcnt hb
    ((Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp
      (measurable_list_getD' hcnt hb (measurable_const (a := 0))))
  refine Measurable.ite (measurableSet_le hb measurable_const) ?_ ?_
  · exact measurable_algSpeakerStats_mk hcnt1 hunr htot1 measurable_const hd
      (measurable_fst.comp hjit) (measurable_snd.comp hjit) he.snd
  · exact measurable_algSpeakerStats_mk hcnt hunr1 htot1 measurable_const hd
      (measurable_fst.comp hjit) (measurable_snd.comp hjit) he.snd

private theorem measurable_recordLosses {s : β → AlgSpeakerStats ℝ} {n : β → ℕ}
    (hs : Measurable s) (hn : Measurable n) : Measurable fun x => recordLosses (s x) (n x) := by
  unfold recordLosses
  have hemb := (comap_measurable algSpeakerStatsEmbed).comp hs
  exact measurable_algSpeakerStats_mk hemb.fst
    (hemb.snd.fst.add hn) (hemb.snd.snd.fst.add hn)
    hemb.snd.snd.snd.fst hemb.snd.snd.snd.snd.fst hemb.snd.snd.snd.snd.snd.fst
    hemb.snd.snd.snd.snd.snd.snd.fst hemb.snd.snd.snd.snd.snd.snd.snd

private theorem measurable_recordLost {s : β → AlgSpeakerStats ℝ} (hs : Measurable s) :
    Measurable fun x => recordLost (s x) := measurable_recordLosses hs (measurable_const (a := 1))

omit [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_reportStock (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    {st : β → AlgState H R ℝ} {r : β → Fin R} {first : β → ℕ} {stamp : β → ℝ}
    {a : β → AlgSpeakerStats ℝ} (hst : Measurable st) (hr : Measurable r)
    (hf : Measurable first) (hs : Measurable stamp) (ha : Measurable a) :
    Measurable fun x => reportStock cfg p h (st x) (r x) (first x) (stamp x) (a x) := by
  have g3 := measurable_algState_g3.comp hst
  have g5 := measurable_algState_g5.comp hst
  have he := (comap_measurable algSpeakerStatsEmbed).comp ha
  have hl := measurable_assocGet g5.snd.snd.fst hr (measurable_const (a := (0:ℝ)))
  have hp := measurable_assocGet g5.snd.snd.snd.fst hr
    (measurable_const (a := (none : Option (PlayMemory ℝ))))
  have hk := (measurable_assocGet g3.snd.fst hr (measurable_const (a := 0))).mul
    ((Measurable.of_discrete (f := cfg.outBlock)).comp hr)
  have hout := (measurable_assocGet g3.snd.snd.fst hr (measurable_const (a := (0:ℝ)))).add
    ((measurable_natCast' hk).div_const cfg.rate)
  have ht := hout.sub (measurable_offsetFromSender cfg h hst hout)
  have hsw := measurable_natCast' (measurable_algState_g6.comp hst).snd
  unfold reportStock
  refine measurable_algSpeakerStats_mk he.fst he.snd.fst he.snd.snd.fst he.snd.snd.snd.fst
    he.snd.snd.snd.snd.fst he.snd.snd.snd.snd.snd.fst he.snd.snd.snd.snd.snd.snd.fst ?_
  refine measurable_opt_bind hp ?_
  have hx : Measurable fun q : β × PlayMemory ℝ => q.2.2.1 := measurable_snd.snd.fst
  have hd := hx.add_const (1 - p.knobs.speedBound)
  have hc := (hs.comp measurable_fst).add
    ((hd.sub ((measurable_natCast' hf).comp measurable_fst)).div_const cfg.rate)
  exact measurable_cond' (measurable_sLt hx (hsw.comp measurable_fst)) measurable_const
    (measurable_some.comp ((hl.comp measurable_fst).prodMk
      ((measurable_const.max (measurable_const.min ((ht.comp measurable_fst).sub hc))).prodMk
        measurable_snd.snd.snd.fst)))

private theorem measurable_mergeStats (latGrid : ℕ)
    {a b : β → AlgSpeakerStats ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => mergeStats latGrid (a x) (b x) := by
  unfold mergeStats
  have ea := (comap_measurable algSpeakerStatsEmbed).comp ha
  have eb := (comap_measurable algSpeakerStatsEmbed).comp hb
  have hcnt : Measurable fun x => (List.range (max 1 latGrid + 1)).map fun i =>
      (a x).counts.getD i 0 + (b x).counts.getD i 0 :=
    measurable_list_map
      ((Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 + p.2)).comp
        ((measurable_list_getD' (ea.fst.comp measurable_fst) measurable_snd measurable_const).prodMk
          (measurable_list_getD' (eb.fst.comp measurable_fst) measurable_snd measurable_const)))
      measurable_const
  have hpr : Measurable fun x =>
      if (b x).hasPrev = true then (true, (b x).prevDelay)
      else ((a x).hasPrev, (a x).prevDelay) :=
    measurable_cond' eb.snd.snd.snd.fst
      ((measurable_const (a := true)).prodMk eb.snd.snd.snd.snd.fst)
      (ea.snd.snd.snd.fst.prodMk ea.snd.snd.snd.snd.fst)
  exact measurable_algSpeakerStats_mk hcnt
    ((Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 + p.2)).comp (ea.snd.fst.prodMk eb.snd.fst))
    ((Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 + p.2)).comp
      (ea.snd.snd.fst.prodMk eb.snd.snd.fst))
    (measurable_fst.comp hpr) (measurable_snd.comp hpr)
    (ea.snd.snd.snd.snd.snd.fst.add eb.snd.snd.snd.snd.snd.fst)
    ((Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 + p.2)).comp
      (ea.snd.snd.snd.snd.snd.snd.fst.prodMk eb.snd.snd.snd.snd.snd.snd.fst)) measurable_const

private theorem measurable_sumWindowStats (latGrid : ℕ)
    {xs : β → List (AlgSpeakerStats ℝ)} (hxs : Measurable xs) :
    Measurable fun x => sumWindowStats latGrid (xs x) :=
  measurable_list_foldl (measurable_mergeStats latGrid (measurable_snd.comp measurable_fst)
    measurable_snd) measurable_const hxs

private theorem measurable_sigmoidK {f : β → ℝ} (hf : Measurable f) :
    Measurable fun x => sigmoidK (f x) := by
  unfold sigmoidK
  exact measurable_const.div (measurable_const.add (Real.measurable_exp.comp hf.neg))

private theorem measurable_logNormK {μ σ g : β → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) (hg : Measurable g) :
    Measurable fun x => logNormK (μ x) (σ x) (g x) :=
  Real.measurable_exp.comp (hμ.add (hσ.mul hg))

private theorem measurable_mh2Tail {rho m1 m2 h : β → ℝ}
    (hr : Measurable rho) (hm1 : Measurable m1) (hm2 : Measurable m2) (hh : Measurable h) :
    Measurable fun x => mh2Tail (rho x) (m1 x) (m2 x) (h x) := by
  unfold mh2Tail
  have hhPos := (measurable_const (a := (0 : ℝ))).max hh
  have hmMax := hm1.max hm2
  have hrate := ((measurable_const (a := (1 : ℝ))).sub hr).div hmMax
  exact (measurable_const (a := (1 : ℝ))).min
    (hr.mul (Real.measurable_exp.comp (hrate.mul hhPos).neg))

private theorem measurable_retrySeries {p x : β → ℝ} (hp : Measurable p) (hx : Measurable x)
    (n : ℕ) : (Measurable fun q => (retrySeries (p q) (x q) n).1) ∧
      (Measurable fun q => (retrySeries (p q) (x q) n).2) := by
  induction n with
  | zero => exact ⟨hx,hx⟩
  | succ n ih =>
    have h := ih.1.mul ih.1
    exact ⟨h,h.add (hp.mul ih.2)⟩

private theorem measurable_retryDelayMass [pop : WorldPrior ℝ] {p slot h : β → ℝ} (hp : Measurable p)
    (hs : Measurable slot) (hh : Measurable h) :
    Measurable fun q => retryDelayMass (p q) (slot q) (h q) := by
  unfold retryDelayMass
  cases pop.retryLimit with
  | zero => exact measurable_const
  | succ n =>
    have hx := Real.measurable_exp.comp (hh.div (hs.const_mul (sQ (2 ^ n) 1))).neg
    exact (hp.mul ((measurable_const (a := (1 : ℝ))).sub hp)).mul (measurable_retrySeries hp hx n).2

private theorem measurable_repairRisk [WorldPrior ℝ] (copy : Bool) {base rate slot scale lag h : β → ℝ}
    (hb : Measurable base) (hr : Measurable rate) (hs : Measurable slot) (hj : Measurable scale)
    (hl : Measurable lag) (hh : Measurable h) :
    Measurable fun x => repairRisk copy (base x) (rate x) (slot x) (scale x) (lag x) (h x) := by
  have attempt (c : Bool) {t : β → ℝ} (ht : Measurable t) :
      Measurable fun x => attemptRisk c (base x) (rate x) (slot x) (scale x) (t x) := by
    have jitter := Real.measurable_exp.comp (ht.div hj).neg
    have shared := (measurable_const (a := (1 : ℝ))).min jitter
    have single := (measurable_const (a := (1 : ℝ))).min (hb.add
      (jitter.add (measurable_retryDelayMass hr hs ht)))
    cases c
    · exact single
    · exact shared.add ((single.sub shared).mul single)
  have he := (measurable_const (a := (0 : ℝ))).max hl
  exact measurable_cond' (measurable_sLt he hh)
    ((attempt copy hh).mul (attempt false (hh.sub he))) (attempt copy hh)

private theorem measurable_queueWindow (span : Option ℝ) {rho w m1 m2 h : β → ℝ} (hr : Measurable rho)
    (hw : Measurable w) (hm1 : Measurable m1) (hm2 : Measurable m2) (hh : Measurable h) :
    Measurable fun x => queueWindow span (rho x) (w x) (m1 x) (m2 x) (h x) := by
  have h0 : Measurable fun _ : β => (0 : ℝ) := measurable_const
  have h1 : Measurable fun _ : β => (1 : ℝ) := measurable_const
  have hi := hm1.max hm2
  have lo := hm1.min hm2
  have ha : Measurable fun x => shortWorkShare (rho x) (w x) (m1 x) (m2 x) := by
    have w1 := hw.mul hm1
    have w2 := (h1.sub hw).mul hm2
    have num := (h1.sub hr).mul ((w1.mul (hi.sub hm1)).add (w2.mul (hi.sub hm2)))
    have den := (w1.add w2).mul ((hi.sub lo).add (hr.mul lo))
    exact measurable_cond' (measurable_sLt h0 den) (h0.max (h1.min (num.div den))) h0
  cases span with
  | none =>
    exact (ha.mul (measurable_mh2Tail hr lo lo hh)).add
      ((h1.sub ha).mul (measurable_mh2Tail hr hm1 hm2 hh))
  | some dt =>
    have release {m : β → ℝ} (hm : Measurable m) :=
      (measurable_mh2Tail hr hm hm hh).mul
        (h0.max (h1.sub (Real.measurable_exp.comp (((h1.sub hr).mul_const dt).div hm).neg)))
    exact (ha.mul (release lo)).add ((h1.sub ha).mul (release hi))

private theorem measurable_softmaxLoad2K {a0 a1 : β → ℝ} (ha0 : Measurable a0)
    (ha1 : Measurable a1) (isSecond : Bool) :
    Measurable fun x => softmaxLoad2K (a0 x) (a1 x) isSecond := by
  unfold softmaxLoad2K
  have he0 := Real.measurable_exp.comp ha0
  have he1 := Real.measurable_exp.comp ha1
  cases isSecond <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact he0.div ((measurable_const (a := (s1 : ℝ))).add (he0.add he1))
  · exact he1.div ((measurable_const (a := (s1 : ℝ))).add (he0.add he1))

private theorem measurable_predLateAt [WorldPrior ℝ] (span : Option ℝ)
    (evalDep : EvalDep ℝ) (evalKn : EvalKnobs ℝ) (L queue jitter : ℝ) :
    Measurable fun q : ℝ × ℝ =>
      let rc := { linkForecast q.1 with baseRtt := q.2 }
      deliveryAt span evalDep evalKn rc L (syncRmsUpper evalKn rc) queue jitter := by
  let wn : ℝ × ℝ → ℝ := Prod.fst
  have hw : Measurable fun q : ℝ × ℝ => q.1 := measurable_fst
  have hwn : Measurable wn := hw
  have hbrtt : Measurable fun q : ℝ × ℝ => q.2 := measurable_snd
  have hsp : Measurable fun q : ℝ × ℝ => splitSpreadK (wn q) s0 s0 := by
    unfold splitSpreadK
    exact measurable_const.mul (measurable_sigmoidK
      ((measurable_const.add (measurable_const.mul (hwn.add measurable_const))).add
        measurable_const))
  have hnic : Measurable fun q : ℝ × ℝ => hostNicScaleK q.1 s0 := by
    unfold hostNicScaleK
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hw)) measurable_const
      measurable_const
  have htx : Measurable fun q : ℝ × ℝ => txNicBaseK (hostNicScaleK q.1 s0) s0 := by
    unfold txNicBaseK; exact (measurable_const.mul hnic).mul measurable_const
  have hrx : Measurable fun q : ℝ × ℝ => rxNicBaseK (hostNicScaleK q.1 s0) s0 := by
    unfold rxNicBaseK; exact (measurable_const.mul hnic).mul measurable_const
  have hHLoad : ∀ isSt : Bool,
      Measurable fun q : ℝ × ℝ => forecastHostLoad q.1 isSt := by
    intro isSt
    exact measurable_const.mul (measurable_softmaxLoad2K measurable_const
      (measurable_const.add (measurable_const.mul hw)) isSt)
  have hLLoad : ∀ isOut : Bool,
      Measurable fun q : ℝ × ℝ => linkBlockLoadK (wn q) s0 s0 s0 s0 s0 s0 isOut := by
    intro isOut
    unfold linkBlockLoadK
    exact measurable_const.mul (measurable_softmaxLoad2K
      (((measurable_const.add (measurable_const.mul hwn)).add measurable_const).add
        measurable_const)
      (((measurable_const.add (measurable_const.mul hwn)).add measurable_const).add
        measurable_const) isOut)
  have hChLoad : Measurable fun q : ℝ × ℝ => channelStormLoadK q.1 s0 s0 s0 := by
    unfold channelStormLoadK
    exact measurable_const.mul (measurable_sigmoidK
      (((measurable_const.add (measurable_const.mul hw)).add measurable_const).add measurable_const))
  have hSL : Measurable fun q : ℝ × ℝ => stormLossLoadK (wn q) s0 s0 s0 := by
    unfold stormLossLoadK
    exact measurable_const.mul (measurable_sigmoidK
      (((measurable_const.add (measurable_const.mul hwn)).add measurable_const).add measurable_const))
  have hHol : Measurable fun q : ℝ × ℝ => macHolLoadK (wn q) s0 := by
    unfold macHolLoadK
    exact measurable_const.mul (measurable_sigmoidK
      ((measurable_const.add (measurable_const.mul hwn)).add measurable_const))
  have hStM1 : Measurable fun q : ℝ × ℝ => hostStormMean1K q.1 s0 := by
    unfold hostStormMean1K
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hw)) measurable_const
      measurable_const
  have hStM2 : Measurable fun q : ℝ × ℝ => hostStormMean2K q.1 s0 := by
    unfold hostStormMean2K
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hw)) measurable_const
      measurable_const
  have hStC : Measurable fun q : ℝ × ℝ => stormCouplingK q.1 s0 s0 := by
    unfold stormCouplingK
    exact (measurable_sigmoidK
      ((measurable_const.add (measurable_const.mul hw)).add measurable_const)).mul measurable_const
  have hLPM1 : Measurable fun q : ℝ × ℝ => linkPauseMean1K (wn q) s0 := by
    unfold linkPauseMean1K
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hLPM2 : Measurable fun q : ℝ × ℝ => linkPauseMean2K (wn q) s0 := by
    unfold linkPauseMean2K
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hOM1 : Measurable fun q : ℝ × ℝ => outageMean1K (wn q) s0 := by
    unfold outageMean1K
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hOM2 : Measurable fun q : ℝ × ℝ => outageMean2K (wn q) s0 := by
    unfold outageMean2K
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hCM1 : Measurable fun q : ℝ × ℝ => channelStormMean1K q.1 s0 := by
    unfold channelStormMean1K
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hw)) measurable_const
      measurable_const
  have hCM2 : Measurable fun q : ℝ × ℝ => channelStormMean2K q.1 s0 := by
    unfold channelStormMean2K
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hw)) measurable_const
      measurable_const
  have hChC : Measurable fun q : ℝ × ℝ => channelCouplingK (wn q) s0 s0 := by
    unfold channelCouplingK
    exact (measurable_sigmoidK
      ((measurable_const.add (measurable_const.mul hwn)).add measurable_const)).mul measurable_const
  have hBcnA : Measurable fun q : ℝ × ℝ => beaconAmpK (wn q) s0 := by
    unfold beaconAmpK
    exact measurable_const.mul (measurable_sigmoidK
      ((measurable_const.add (measurable_const.mul hwn)).add measurable_const))
  have hDP : Measurable fun q : ℝ × ℝ => dynBasePairAmpK (wn q) s0 := by
    unfold dynBasePairAmpK
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hDD : Measurable fun q : ℝ × ℝ => dynBaseDirAmpK (wn q) s0 s0 := by
    unfold dynBaseDirAmpK
    exact measurable_logNormK
      (measurable_const.add (measurable_const.mul (hwn.add measurable_const)))
      measurable_const measurable_const
  have hDJ : Measurable fun q : ℝ × ℝ => dynBaseJmpScaleK (wn q) s0 := by
    unfold dynBaseJmpScaleK
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hTxJ : Measurable fun q : ℝ × ℝ => txJitScaleK q.1 s0 := by
    unfold txJitScaleK
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hw)) measurable_const
      measurable_const
  have hOwnJ : Measurable fun q : ℝ × ℝ => ownJitScaleK (wn q) s0 := by
    unfold ownJitScaleK
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hPktJ : Measurable fun q : ℝ × ℝ => pktJitScaleK (wn q) s0 := by
    unfold pktJitScaleK
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hTxR : Measurable fun q : ℝ × ℝ => txJitRateK q.1 s0 := by
    unfold txJitRateK
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hw)) measurable_const
      measurable_const
  have hOwnR : Measurable fun q : ℝ × ℝ => ownJitRateK (wn q) s0 := by
    unfold ownJitRateK
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hMacF : Measurable fun q : ℝ × ℝ => macFailProbK (wn q) s0 s0 s0 s0 := by
    unfold macFailProbK
    exact measurable_const.mul (measurable_sigmoidK
      (((((measurable_const.add (measurable_const.mul hwn)).add measurable_const).add
        measurable_const).add measurable_const).add measurable_const))
  have hMacR : Measurable fun q : ℝ × ℝ => macRetrySlotK (wn q) s0 := by
    unfold macRetrySlotK
    exact measurable_logNormK (measurable_const.add (measurable_const.mul hwn)) measurable_const
      measurable_const
  have hDrop : Measurable fun q : ℝ × ℝ => dropProbK (wn q) s0 s0 s0 := by
    unfold dropProbK
    exact measurable_sigmoidK
      (((measurable_const.add (measurable_const.mul hwn)).add measurable_const).add measurable_const)
  have heSync : Measurable fun q : ℝ × ℝ =>
      syncRmsUpper evalKn { linkForecast q.1 with baseRtt := q.2 } := by
    unfold syncRmsUpper gaugeAsymRms linkForecast
    dsimp only
    have hbusy := ((((hHLoad false).add (hHLoad false)).add (hLLoad false)).add
        (hLLoad true)).add ((hHLoad true).add hChLoad)
    have hquiet := (measurable_const (a := (s0 : ℝ))).max
      ((measurable_const (a := (s1 : ℝ))).sub hbusy)
    have hnEff := (measurable_const (a := (s1 : ℝ))).max
      (hquiet.mul_const (sMax s1 (sDiv evalKn.syncWin evalKn.syncTick)))
    have hnOwn := (measurable_const (a := (s1 : ℝ))).max
      (hquiet.mul (hOwnR.mul_const evalKn.syncWin))
    have hnTx := (measurable_const (a := (s1 : ℝ))).max
      (hquiet.mul (hTxR.mul_const evalKn.syncWin))
    have heMin := ((hPktJ.div hnEff).add (hOwnJ.div hnOwn)).add
      (((hTxJ.add hTxJ).div hnTx).add ((hBcnA.mul_const (beaconPeriodK s0)).div hnEff))
    have heDyn := hDD.add hDJ
    have heExt := (((heMin.const_mul (sQ 4 1)).div_const evalKn.syncWin).add_const
      (forecastWander (wanderAmpK s0) evalKn.syncWin)).mul_const
      evalKn.syncUpdatePeriod
    have hga := ((hsp.div_const (sQ 4 1)).mul hbrtt).add
      ((hnic.add hnic).const_mul (sDiv (WorldPrior.nicShare (K := ℝ)) (sQ 4 1)))
    exact (hga.add (heMin.add heDyn)).add (heExt.add_const
      (sAdd (sDiv (devQuantStepK s0) (AlgScalar.sqrt (AlgScalar.ofNat (max 1 evalKn.devWin))))
        (devRepStdK s0)))
  have hdBase : Measurable fun q : ℝ × ℝ =>
      deliveryBaseDelay evalDep { linkForecast q.1 with baseRtt := q.2 } := by
    unfold deliveryBaseDelay linkForecast
    dsimp only
    exact (measurable_const.add ((hbrtt.const_mul (sigmoidK s0)).add (htx.add hrx))).add
      (((hDP.add hDD).add hDJ).add (hBcnA.mul_const (beaconPeriodK s0)))
  unfold deliveryAt packetMissForecast linkForecast
  dsimp only
  have hh := ((measurable_const (a := L)).sub hdBase).sub heSync
  refine measurable_cond' (measurable_sLe hh (measurable_const (a := (s0 : ℝ))))
    (measurable_const (a := (s1 : ℝ))) ?_
  have hhQ := hh.const_mul queue
  have hhJ := hh.const_mul jitter
  have hphase {z : ℝ × ℝ → ℝ} (hz : Measurable z) :
      Measurable fun q => outageWeightK (z q) s0 :=
    measurable_sigmoidK ((measurable_const.sub (measurable_const.mul hz)).add measurable_const)
  have hp1 := measurable_queueWindow span (hHLoad false)
    (measurable_const (a := hostPauseWeightK s0)) (measurable_const (a := pausePhaseMean (WorldPrior.osPause (K := ℝ)).first))
    (measurable_const (a := pausePhaseMean (WorldPrior.osPause (K := ℝ)).second)) hhQ
  have hp2 := measurable_queueWindow span (hLLoad false)
    (measurable_const (a := linkPauseWeightK s0)) hLPM1 hLPM2 hhQ
  have hp3 := measurable_queueWindow span (hLLoad true) (hphase hwn) hOM1 hOM2 hhQ
  have hp4 := measurable_queueWindow span (hHLoad true) (hphase hw) hStM1 hStM2
    (hhQ.div hStC)
  have hp5 := measurable_queueWindow span hChLoad (hphase hw) hCM1 hCM2
    (hhQ.div hChC)
  have hp6 := measurable_mh2Tail hHol (measurable_const (a := macHolMeanK s0))
    (measurable_const (a := macHolMeanK s0)) hhQ
  have hjS := (hTxJ.add hTxJ).add (hOwnJ.add hPktJ)
  have hExhaustion : Measurable fun q : ℝ × ℝ => macExhaustionK (macFailProbK (wn q) s0 s0 s0 s0) := by
    simp_rw [macExhaustionK_eq]
    exact hMacF.pow_const _
  have hLag := (hbrtt.const_mul evalKn.retxRttMult).add_const
    (sDiv (AlgScalar.ofNat evalDep.capBlock) evalDep.rate)
  have hpLoss := measurable_repairRisk evalKn.immediateCopy (hDrop.add hExhaustion)
    hMacF hMacR hjS hLag hhJ
  have hpSG := ((measurable_const (a := (s1 : ℝ))).min ((hHLoad true).add hChLoad)).mul
    (measurable_queueWindow none hSL (measurable_const (a := stormLossWeightK s0))
      (measurable_const (a := stormLossMean1K s0))
      (measurable_const (a := stormLossMean2K s0)) hhQ)
  exact (measurable_const (a := (s1 : ℝ))).min (((hp1.add hp1).add (hp2.add hp3)).add
    ((hp4.add hp5).add ((hp6.add hpSG).add hpLoss)))

private theorem measurable_scoreFromLog {f : β → ℝ} (hf : Measurable f) (slope : ℝ) :
    Measurable fun x => scoreFromLog (f x) slope := by
  unfold scoreFromLog
  by_cases h : informative slope = true
  · simp only [h, ↓reduceIte]
    exact hf.div_const _
  · simp only [h]
    exact measurable_const

private theorem measurable_combineScores {f g : β → ℝ} (hf : Measurable f)
    (hg : Measurable g) (a b w : ℝ) :
    Measurable fun x => combineScores a b w (f x) (g x) := by
  unfold combineScores
  by_cases ha : informative a = true
  · by_cases hb : informative b = true
    · simp only [ha, hb, ↓reduceIte]
      exact hf.max ((hf.const_mul _).add (hg.const_mul _))
    · simp only [ha, hb, ↓reduceIte]
      exact hf
  · simp only [ha]
    exact hg

private theorem measurable_forecastRtt_edges [law : WorldPrior ℝ] (kn : TightKnobs ℝ)
    {edges : β → List (H × AlgEdgeEst ℝ)} (hed : Measurable edges) (dst : H) :
    Measurable fun x => forecastRtt kn (edges x) dst := by
  have h0 : Measurable fun x => (lookupEdge (edges x) dst).elim
      law.rtt.median fun e => sMax kn.rttFloor e.minRtt :=
    measurable_opt_elim (measurable_const (a := law.rtt.median))
      ((measurable_const (a := kn.rttFloor)).max
        ((comap_measurable algEdgeEstEmbed).snd.snd.snd.comp measurable_snd))
      (measurable_lookupEdge hed measurable_const)
  convert h0 using 1
  funext x
  unfold forecastRtt
  cases lookupEdge (edges x) dst <;> rfl

theorem measurable_forecastRtt [WorldPrior ℝ] (kn : TightKnobs ℝ)
    {st : β → AlgState H R ℝ} (hs : Measurable st) (dst : H) :
    Measurable fun x => forecastRtt kn (st x).edges dst :=
  measurable_forecastRtt_edges kn (measurable_algState_g1.snd.snd.snd.fst.comp hs) dst

private theorem measurable_projectedDelivery [WorldPrior ℝ] (span : Option ℝ)
    (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) {edges : β → List (H × AlgEdgeEst ℝ)}
    {st : β → AlgSpeakerStats ℝ} (hed : Measurable edges)
    (hst : Measurable st) (j : ℕ) :
    Measurable fun x => projectedDelivery span cfg p (edges x) r (st x) j := by
  let law := (inferInstance : WorldPrior ℝ)
  let rttObs : β → ℝ := fun x => forecastRtt p.knobs (edges x) (cfg.host r)
  have hrttObs : Measurable rttObs := measurable_forecastRtt_edges _ hed _
  let rttSlope := law.rtt.slope
  let jitMed0 : ℝ := jitterSignal.1
  let jitSlope : ℝ := jitterSignal.2
  let wnRtt : β → ℝ := fun x => rttNetworkScore (rttObs x)
  have hwnRtt : Measurable wnRtt :=
    measurable_const.mul ((Real.measurable_log.comp hrttObs).sub_const _)
  have hstEmb := (comap_measurable algSpeakerStatsEmbed).comp hst
  have hcnt := hstEmb.fst
  have htot := hstEmb.snd.snd.fst
  have hjs := hstEmb.snd.snd.snd.snd.snd.fst
  have hjc := hstEmb.snd.snd.snd.snd.snd.snd.fst
  let wnRaw : β → ℝ := fun x =>
    if (st x).jitCnt > 0 then
      let jitObs := sMax p.knobs.rttFloor (sDiv (st x).jitSum (AlgScalar.ofNat (st x).jitCnt))
      let wnJit := scoreFromLog (sLog (sDiv jitObs jitMed0)) jitSlope
      combineScores rttSlope jitSlope p.knobs.bayesRttWeight (wnRtt x) wnJit
    else wnRtt x
  have hwnRaw : Measurable wnRaw := by
    refine Measurable.ite (measurableSet_lt measurable_const hjc) ?_ hwnRtt
    have hjitObs := (measurable_const (a := p.knobs.rttFloor)).max
      (hjs.div (measurable_natCast' hjc))
    have hwnJit := measurable_scoreFromLog (Real.measurable_log.comp (hjitObs.div_const jitMed0)) jitSlope
    exact measurable_combineScores hwnRtt hwnJit _ _ _
  let wnHat : β → ℝ := fun x =>
    sMax p.knobs.bayesMinZ (sMin p.knobs.bayesMaxZ
      (sAdd (sMul p.knobs.bayesShrink (wnRaw x)) p.knobs.bayesMargin))
  have hwnHat : Measurable wnHat :=
    (measurable_const (a := p.knobs.bayesMinZ)).max
      ((measurable_const (a := p.knobs.bayesMaxZ)).min
        ((hwnRaw.const_mul p.knobs.bayesShrink).add_const p.knobs.bayesMargin))
  let isLocal := decide (cfg.host r = cfg.sender)
  let evalDep : EvalDep ℝ :=
    { rate := cfg.rate
      capBlock := cfg.capBlock, outBlock := cfg.outBlock r, capBuffer := cfg.capBuffer
      speakerLead := cfg.speakerLead r, lookahead := p.lookahead }
  let evalKn := p.toEvalKnobs cfg
  let gN := max 1 p.knobs.latGrid
  let start := fun x => startupDelay evalDep p.knobs isLocal (rttObs x)
  have hstart : Measurable start := by
    unfold start startupDelay
    split
    · exact measurable_const
    · exact measurable_const.add (hrttObs.const_mul _)
  have ht : Measurable fun x => (st x).total :=
    ((comap_measurable algSpeakerStatsEmbed).comp hst).snd.snd.fst
  have hc : Measurable fun x => (st x).total == 0 := (Measurable.of_discrete (f := fun n : ℕ => n == 0)).comp ht
  let L := gridPoint gN p.knobs.maxLat j
  let pred (kn : EvalKnobs ℝ) (x : β) :=
    let rc := { linkForecast (wnHat x) with baseRtt := rttObs x }
    let d := forecastJitterShare kn
    if isLocal then s0 else deliveryAt span evalDep kn rc L (syncRmsUpper kn rc) (sSub s1 d) d
  have hp (kn : EvalKnobs ℝ) : Measurable (pred kn) := by
    unfold pred
    dsimp only
    split
    · exact measurable_const
    · exact measurable_comp_eq (measurable_predLateAt span evalDep kn L
        (sSub s1 (forecastJitterShare kn)) (forecastJitterShare kn))
        (hwnHat.prodMk hrttObs) (fun _ => rfl)
  have hp' : Measurable fun x => pred (forecastWithReports evalKn (st x).total) x := by
    convert measurable_cond' hc (hp evalKn) (hp {evalKn with immediateCopy := false}) using 1
    funext x
    unfold forecastWithReports
    split <;> rfl
  have hk := measurable_natCast' ((Measurable.of_discrete
    (f := fun n : ℕ => max 1 (forecastBlocks cfg p r n))).comp ht)
  have hd := measurable_natCast' ((Measurable.of_discrete
    (f := fun n : ℕ => n + max 1 (forecastBlocks cfg p r n))).comp ht)
  have hf : Measurable fun x => forecastContribution (forecastBlocks cfg p r (st x).total)
      (st x).total (start x) L (pred (forecastWithReports evalKn (st x).total) x) := by
    unfold forecastContribution
    exact measurable_cond' hc
      ((measurable_cond' (measurable_sLt measurable_const hstart) measurable_const measurable_const).max hp')
      ((hk.div hd).mul hp')
  convert hf using 1
  funext x
  unfold projectedDelivery projectForecast pred start
  by_cases hloc : cfg.host r = cfg.sender
  · simp only [isLocal, decide_eq_true_eq, hloc, ↓reduceIte]
    rfl
  · simp only [isLocal, decide_eq_true_eq, hloc, ↓reduceIte]
    rfl

private theorem measurable_speakerDeliveryForecast [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) {edges : β → List (H × AlgEdgeEst ℝ)}
    {st : β → AlgSpeakerStats ℝ} (hed : Measurable edges)
    (hst : Measurable st) :
    Measurable fun x => speakerDeliveryForecast cfg p (edges x) r (st x) := by
  let gN := max 1 p.knobs.latGrid
  let step (x : β) (acc : ℕ × List ℝ) (j : ℕ) :=
    let c := acc.1 + (st x).counts.getD j 0
    let n := (st x).total
    let emp := ((n - min n c : ℕ) : ℝ) / ((n + max 1 (forecastBlocks cfg p r n) : ℕ) : ℝ)
    (c, (emp + projectedDelivery none cfg p (edges x) r (st x) j) :: acc.2)
  have hs (j : ℕ) : Measurable fun q : β × (ℕ × List ℝ) => step q.1 q.2 j := by
    have hem := ((comap_measurable algSpeakerStatsEmbed).comp hst).comp
      (show Measurable (fun q : β × (ℕ × List ℝ) => q.1) from measurable_fst)
    have ht := hem.snd.snd.fst
    have hc := (Measurable.of_discrete (f := fun u : ℕ × ℕ => u.1 + u.2)).comp
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_list_getD' hem.fst (measurable_const (a := j)) (measurable_const (a := 0))))
    have hd := measurable_natCast' ((Measurable.of_discrete
      (f := fun n : ℕ => n + max 1 (forecastBlocks cfg p r n))).comp ht)
    have he := (measurable_natCast' ((Measurable.of_discrete (f := fun u : ℕ × ℕ =>
      u.1 - min u.1 u.2)).comp (ht.prodMk hc))).div hd
    exact hc.prodMk (measurable_list_cons
      (he.add ((measurable_projectedDelivery none cfg p r hed hst j).comp measurable_fst))
      (measurable_snd.comp measurable_snd))
  have hfold := measurable_list_foldl_const (step := step) (List.range (gN+1)) hs
    (measurable_const (a := (0, ([] : List ℝ))))
  convert measurable_list_reverse' (measurable_snd.comp hfold) using 1
  funext x
  unfold speakerDeliveryForecast
  dsimp only
  change (match (List.range (gN+1)).foldl (step x) (0,[]) with | (_,l) => l.reverse) =
    ((List.range (gN+1)).foldl (step x) (0,[])).2.reverse
  cases (List.range (gN+1)).foldl (step x) (0,[]); rfl

private theorem measurable_coldSyncBlocked (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) {edges : β → List (H × AlgEdgeEst ℝ)} {st : β → AlgSpeakerStats ℝ}
    (hed : Measurable edges) (hst : Measurable st) :
    Measurable fun x => coldSyncBlocked cfg p (edges x) r (st x) := by
  have htot := ((comap_measurable algSpeakerStatsEmbed).comp hst).snd.snd.fst
  unfold coldSyncBlocked
  refine measurable_bool_and (measurable_bool_and
    ((Measurable.of_discrete (f := fun n : ℕ => n == 0)).comp htot) measurable_const) ?_
  exact measurable_opt_elim measurable_const
    (measurable_sLt (measurable_const (a := p.syncBudget)) (measurable_const.mul
      ((comap_measurable algEdgeEstEmbed).snd.snd.snd.comp measurable_snd)))
    (measurable_lookupEdge hed measurable_const)

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_missShare (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {L tgt : β → ℝ} (hl : Measurable L) (ht : Measurable tgt) :
    Measurable fun x => missPriceShare cfg p (tgt x) (L x) := by
  have hlate : Measurable fun x : β => max 0 (L x - tgt x) :=
    measurable_const.max (hl.sub ht)
  unfold missPriceShare
  dsimp only
  split
  · exact measurable_const.max (measurable_const.sub (((measurable_const.mul
      (measurable_const.max hl)).add (measurable_const.mul (hlate.mul hlate))).div measurable_const))
  · exact measurable_const

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_priceMisses (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {tgt : β → ℝ} {row : β → List ℝ}
    (ht : Measurable tgt) (hr : Measurable row) :
    Measurable fun x => priceMisses cfg p (tgt x) (row x) := by
  unfold priceMisses
  rw [measurable_list_iff]
  refine ⟨by simpa only [List.length_mapIdx] using measurable_list_length hr, fun j => ?_⟩
  simp only [List.getElem?_mapIdx]
  refine measurable_option_map ?_ (measurable_list_getElem?_const hr j)
  let L := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j
  have hb : Measurable fun x : β × ℝ => missPriceShare cfg p (tgt x.1) L :=
    measurable_missShare cfg p measurable_const (ht.comp measurable_fst)
  exact measurable_snd.mul hb

private theorem measurable_coldMissRisk (p : DerivedParams ℝ) : Measurable (coldMissRisk p) := by
  unfold coldMissRisk
  by_cases h : AlgScalar.lt p.syncBudget (sMul (sQ 1 2) p.knobs.rttFloor) = true
  · simp only [h, ↓reduceIte]
    exact measurable_const
  simp only [h]
  exact (measurable_const.add measurable_id).div measurable_const

private theorem measurable_speakerMissRisk [WorldPrior ℝ] (cfg : AlgConfig H R ℝ)
    (p : DerivedParams ℝ) (r : Fin R) {edges : β → List (H × AlgEdgeEst ℝ)}
    {st : β → AlgSpeakerStats ℝ} (hed : Measurable edges) (hst : Measurable st) :
    Measurable fun x => speakerMissRisk cfg p (edges x) r (st x) := by
  have hr := measurable_speakerDeliveryForecast cfg p r hed hst
  exact measurable_cond' (measurable_coldSyncBlocked cfg p r hed hst)
    (measurable_list_map' ((measurable_coldMissRisk p).comp measurable_snd) hr) hr

private theorem measurable_speakerMissFactor [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) {edges : β → List (H × AlgEdgeEst ℝ)} {tgt : β → ℝ}
    {st : β → AlgSpeakerStats ℝ} (hed : Measurable edges) (ht : Measurable tgt)
    (hst : Measurable st) :
    Measurable fun x => speakerMissFactor cfg p (edges x) (tgt x) r (st x) := by
  have hr := measurable_speakerMissRisk cfg p r hed hst
  exact measurable_priceMisses cfg p ht hr

open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (retainedFactors retainedRisk)

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem measurable_retainedRow [WorldPrior ℝ] (cfg : AlgConfig H R ℝ)
    (p : DerivedParams ℝ) (r : Fin R) {st : β → AlgSpeakerStats ℝ}
    {row : β → List ℝ} (hst : Measurable st) (hr : Measurable row) :
    Measurable fun x => (row x).mapIdx fun j q =>
      retainedRisk (st x).total (max 1 p.knobs.priorBlocks)
        (max 1 (forecastBlocks cfg p r (st x).total))
        ((st x).total - ((st x).counts.take (j+1)).sum) q := by
  have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
  have h := (comap_measurable algSpeakerStatsEmbed).comp hst
  let k := max 1 p.knobs.priorBlocks
  rw [measurable_list_iff]
  refine ⟨by simpa only [List.length_mapIdx] using measurable_list_length hr, fun j => ?_⟩
  simp only [List.getElem?_mapIdx]
  refine measurable_option_map ?_ (measurable_list_getElem?_const hr j)
  let f := fun u : ℝ × ℕ × List ℕ =>
    retainedRisk u.2.1 k (max 1 (forecastBlocks cfg p r u.2.1))
      (u.2.1 - (u.2.2.take (j+1)).sum) u.1
  have hf : Measurable f := by
    refine measurable_from_prod_countable_left fun a => ?_
    let m := max 1 (forecastBlocks cfg p r a.1)
    let b := (k : ℝ) / m
    let count := a.1 - (a.2.take (j+1)).sum
    change Measurable fun q : ℝ =>
      ((1-b)*count + b*((↑(a.1+m : ℕ) : ℝ)*q))/(↑(a.1+k : ℕ) : ℝ)
    exact (measurable_const.add (measurable_const.mul (measurable_const.mul measurable_id))).div
      measurable_const
  change Measurable (f ∘ fun z : β × ℝ => (z.2,(st z.1).total,(st z.1).counts))
  exact hf.comp (measurable_snd.prodMk ((h.snd.snd.fst.prodMk h.fst).comp measurable_fst))

private theorem measurable_retainedFactors [WorldPrior ℝ] (cfg : AlgConfig H R ℝ)
    (p : DerivedParams ℝ) (r : Fin R) {edges : β → List (H × AlgEdgeEst ℝ)}
    {tgt : β → ℝ} {st : β → AlgSpeakerStats ℝ}
    (hed : Measurable edges) (ht : Measurable tgt) (hst : Measurable st) :
    Measurable fun x => retainedFactors cfg p r (tgt x) (st x)
      (speakerMissRisk cfg p (edges x) r (st x)) := by
  have hr := measurable_speakerMissRisk cfg p r hed hst
  exact measurable_priceMisses cfg p ht (measurable_retainedRow cfg p r hst hr)

private def spkCostAux (gN : ℕ) (maxLat missPen : ℝ) (w : EvalWeights ℝ)
    (tgt : ℝ) (probTab : Fin R → List ℝ) (r' : Fin R) (Lm : ℝ) (j : ℕ) : ℝ :=
  let L := gridPoint gN maxLat j
  let dSync := sSub L Lm
  let dTrk := sSub L tgt
  let pMiss := (probTab r').getD j s1
  sAdd (sAdd (sMul w.sync (sMul dSync dSync))
    (sAdd (sMul w.latency L) (sMul w.tracking (sMul dTrk dTrk))))
    (sMul missPen pMiss)

private def bestForAux (gN : ℕ) (maxLat missPen : ℝ) (w : EvalWeights ℝ)
    (tgt : ℝ) (probTab : Fin R → List ℝ) (r' : Fin R) (Lm : ℝ) : ℕ × ℝ :=
  (List.range (gN + 1)).foldl (fun best j =>
    let v := spkCostAux gN maxLat missPen w tgt probTab r' Lm j
    if AlgScalar.lt v best.2 then (j, v) else best)
    (0, spkCostAux gN maxLat missPen w tgt probTab r' Lm 0)

private def anchorScoreAux (gN : ℕ) (maxLat missPen : ℝ) (w : EvalWeights ℝ)
    (tgt : ℝ) (probTab : Fin R → List ℝ) (m : ℕ) : ℝ :=
  let Lm := gridPoint gN maxLat m
  (List.finRange R).foldl (fun acc r' =>
    sAdd acc (bestForAux gN maxLat missPen w tgt probTab r' Lm).2) s0

private def bestAnchorAux (gN : ℕ) (maxLat missPen : ℝ) (w : EvalWeights ℝ)
    (tgt : ℝ) (probTab : Fin R → List ℝ) : ℕ × ℝ :=
  (List.range (gN + 1)).foldl (fun best m =>
    let v := anchorScoreAux gN maxLat missPen w tgt probTab m
    if AlgScalar.lt v best.2 then (m, v) else best)
    (0, anchorScoreAux gN maxLat missPen w tgt probTab 0)

private theorem measurable_chooseBayesErm_core (gN : ℕ) (maxLat missPen : ℝ) (w : EvalWeights ℝ)
    {tgt : β → ℝ} {probTab : β → Fin R → List ℝ} (ht : Measurable tgt)
    (hprob : ∀ r : Fin R, Measurable fun x => probTab x r) (r : Fin R) :
    Measurable fun x =>
      if AlgScalar.le w.sync s0 then
        gridPoint gN maxLat (bestForAux gN maxLat missPen w (tgt x) (probTab x) r s0).1
      else
        gridPoint gN maxLat (bestForAux gN maxLat missPen w (tgt x) (probTab x) r
          (gridPoint gN maxLat (bestAnchorAux gN maxLat missPen w (tgt x) (probTab x)).1)).1 := by
  have hcost : ∀ (r' : Fin R) (Lm : ℝ) (j : ℕ),
      Measurable fun x => spkCostAux gN maxLat missPen w (tgt x) (probTab x) r' Lm j := by
    intro r' Lm j
    unfold spkCostAux
    have hL : Measurable fun _ : β => gridPoint gN maxLat j := measurable_const
    have hpM : Measurable fun x => (probTab x r').getD j s1 :=
      measurable_list_getD' (hprob r') (measurable_const (a := j)) (measurable_const (a := (s1 : ℝ)))
    exact ((((hL.sub_const Lm).mul (hL.sub_const Lm)).const_mul w.sync).add
      ((hL.const_mul w.latency).add
        (((hL.sub ht).mul (hL.sub ht)).const_mul w.tracking))).add
      (hpM.const_mul missPen)
  have hbest : ∀ (r' : Fin R) (Lm : ℝ),
      Measurable fun x => bestForAux gN maxLat missPen w (tgt x) (probTab x) r' Lm := by
    intro r' Lm
    unfold bestForAux
    refine measurable_list_foldl_const (List.range (gN + 1)) (fun j => ?_)
      ((measurable_const (a := (0 : ℕ))).prodMk (hcost r' Lm 0))
    have hv : Measurable fun p : β × (ℕ × ℝ) =>
        spkCostAux gN maxLat missPen w (tgt p.1) (probTab p.1) r' Lm j :=
      (hcost r' Lm j).comp measurable_fst
    exact measurable_cond' (measurable_sLt hv (measurable_snd.comp measurable_snd))
      ((measurable_const (a := j)).prodMk hv) measurable_snd
  by_cases hsy : AlgScalar.le w.sync s0 = true
  · simp only [hsy, ↓reduceIte]
    exact (Measurable.of_discrete (f := gridPoint gN maxLat)).comp
      (measurable_fst.comp (hbest r s0))
  · simp only [hsy, Bool.false_eq_true, ↓reduceIte]
    have hscore : ∀ m : ℕ,
        Measurable fun x => anchorScoreAux gN maxLat missPen w (tgt x) (probTab x) m := by
      intro m; unfold anchorScoreAux
      exact measurable_list_foldl_const (List.finRange R) (fun r' =>
        measurable_snd.add ((measurable_snd.comp (hbest r' (gridPoint gN maxLat m))).comp
          measurable_fst))
        (measurable_const (a := (s0 : ℝ)))
    have hbestM : Measurable fun x => bestAnchorAux gN maxLat missPen w (tgt x) (probTab x) := by
      unfold bestAnchorAux
      refine measurable_list_foldl_const (List.range (gN + 1)) (fun m => ?_)
        ((measurable_const (a := (0 : ℕ))).prodMk (hscore 0))
      have hv : Measurable fun p : β × (ℕ × ℝ) =>
          anchorScoreAux gN maxLat missPen w (tgt p.1) (probTab p.1) m :=
        (hscore m).comp measurable_fst
      exact measurable_cond' (measurable_sLt hv (measurable_snd.comp measurable_snd))
        ((measurable_const (a := m)).prodMk hv) measurable_snd
    have hsel : Measurable fun x =>
        bestForAux gN maxLat missPen w (tgt x) (probTab x) r
          (gridPoint gN maxLat (bestAnchorAux gN maxLat missPen w (tgt x) (probTab x)).1) :=
      measurable_comp_nat
        (f := fun x m => bestForAux gN maxLat missPen w (tgt x) (probTab x) r (gridPoint gN maxLat m))
        (fun m => hbest r (gridPoint gN maxLat m)) (measurable_fst.comp hbestM)
    exact (Measurable.of_discrete (f := gridPoint gN maxLat)).comp (measurable_fst.comp hsel)

theorem measurable_gridFloorIdx (latGrid : ℕ) (maxLat : ℝ) {L : β → ℝ}
    (hL : Measurable L) :
    Measurable fun x => gridFloorIdx latGrid maxLat (L x) := by
  unfold gridFloorIdx
  let gN := max 1 latGrid
  have hj : Measurable fun x => min gN (gridBucket gN maxLat (L x)) :=
    (Measurable.of_discrete (f := fun n : ℕ => min gN n)).comp (measurable_gridBucket gN maxLat hL)
  exact measurable_cond'
    (measurable_sLe ((Measurable.of_discrete (f := gridPoint gN maxLat)).comp hj) hL)
    hj ((Measurable.of_discrete (f := fun n : ℕ => n - 1)).comp hj)

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem measurable_evalBayesErmScore (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {probTab : β → Fin R → List ℝ} {tgt : β → ℝ} {lv : β → Fin R → ℝ}
    (hprob : ∀ r, Measurable fun x => probTab x r) (ht : Measurable tgt)
    (hlv : ∀ r, Measurable fun x => lv x r) :
    Measurable fun x => evalBayesErmScore cfg p (probTab x) (tgt x) (lv x) := by
  unfold evalBayesErmScore
  let gN := max 1 p.knobs.latGrid
  let missPen := forecastMissPrice cfg p
  have hevalAt : ∀ Lm : ℝ, Measurable fun x =>
      (List.finRange R).foldl (fun acc r =>
        let L := lv x r
        let jLo := gridFloorIdx gN p.knobs.maxLat L
        let dSync := sSub L Lm
        let dTrk := sSub L (tgt x)
        let pMiss := (probTab x r).getD jLo s1
        let c := sAdd (sAdd (sMul p.weights.sync (sMul dSync dSync))
          (sAdd (sMul p.weights.latency L) (sMul p.weights.tracking (sMul dTrk dTrk))))
          (sMul missPen pMiss)
        sAdd acc c) s0 := fun Lm => by
    refine measurable_list_foldl_const (List.finRange R) (fun r => ?_) measurable_const
    have hL : Measurable fun q : β × ℝ => lv q.1 r := (hlv r).comp measurable_fst
    have hjLo : Measurable fun q : β × ℝ => gridFloorIdx gN p.knobs.maxLat (lv q.1 r) :=
      measurable_gridFloorIdx gN p.knobs.maxLat hL
    have hdSync : Measurable fun q : β × ℝ => sSub (lv q.1 r) Lm := hL.sub_const Lm
    have hdTrk : Measurable fun q : β × ℝ => sSub (lv q.1 r) (tgt q.1) :=
      hL.sub (ht.comp measurable_fst)
    have hpMiss : Measurable fun q : β × ℝ =>
        (probTab q.1 r).getD (gridFloorIdx gN p.knobs.maxLat (lv q.1 r)) s1 :=
      measurable_list_getD' ((hprob r).comp measurable_fst) hjLo measurable_const
    exact measurable_snd.add
      (((measurable_const.mul (hdSync.mul hdSync)).add
        ((measurable_const.mul hL).add (measurable_const.mul (hdTrk.mul hdTrk)))).add
        (measurable_const.mul hpMiss))
  by_cases hsy : AlgScalar.le p.weights.sync s0 = true
  · simp only [hsy, ↓reduceIte]; exact hevalAt s0
  · simp only [hsy, Bool.false_eq_true, ↓reduceIte]
    exact measurable_list_foldl_const (List.range (gN + 1))
      (fun m => measurable_snd.min ((hevalAt (gridPoint gN p.knobs.maxLat m)).comp measurable_fst))
      (hevalAt (gridPoint gN p.knobs.maxLat 0))

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_bufferCost (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev : β → List (Fin R × ℝ)} {lv : β → Fin R → ℝ}
    (hpl : Measurable prev) (hlv : ∀ r, Measurable fun x => lv x r) :
    Measurable fun x => bufferCost cfg p (prev x) (lv x) := by
  unfold bufferCost
  refine measurable_const.mul (Measurable.div_const ?_ _)
  refine measurable_list_foldl_const (List.finRange R) (fun r => ?_) measurable_const
  exact measurable_snd.add (measurable_const.max
    (((hlv r).sub (measurable_assocGet hpl (measurable_const (a := r))
      measurable_const)).comp measurable_fst))

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_drainBill (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {f : β → ℝ} (hr : Measurable f) : Measurable fun x => drainBill cfg p (f x) := by
  have hc : Measurable fun x : β =>
      (List.range (max 1 p.knobs.ermWindow)).foldl (fun acc i =>
        let z := retainedRise p (f x) (i+1)
        acc + z * (max 0 p.weights.latency + max 0 p.weights.tracking * z)) 0 := by
    refine measurable_list_foldl_const (List.range (max 1 p.knobs.ermWindow))
      (fun i => ?_) measurable_const
    have hx : Measurable fun x : β => retainedRise p (f x) (i+1) :=
      measurable_const.max (hr.sub measurable_const)
    exact measurable_snd.add ((hx.mul (measurable_const.add (measurable_const.mul hx))).comp
      measurable_fst)
  have ht := (beyondWindow_mono cfg p).measurable.comp hr
  exact hc.add ht

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_drainEnabled [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev : β → List (Fin R × ℝ)} {lv : β → Fin R → ℝ}
    (hpl : Measurable prev) (hlv : ∀ r, Measurable fun x => lv x r) :
    Measurable fun x => drainEnabled cfg p (prev x) (lv x) :=
  measurable_bool_not (measurable_bool_or measurable_const
    (measurable_bool_not (measurable_sLt measurable_const (measurable_bufferCost cfg p hpl hlv))))

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_retentionPrice [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev : β → List (Fin R × ℝ)} {lv : β → Fin R → ℝ}
    (hpl : Measurable prev) (hlv : ∀ r, Measurable fun x => lv x r) :
    Measurable fun x => retentionPrice cfg p (prev x) (lv x) := by
  change Measurable fun x => retentionShare p * retentionReserve cfg p (prev x) (lv x)
  refine measurable_const.mul ?_
  unfold retentionReserve retentionCenter
  refine measurable_cond' (measurable_drainEnabled cfg p hpl hlv) ?_ measurable_const
  refine Measurable.div_const ?_ (1 + 1 : ℝ)
  refine measurable_list_foldl_const (List.finRange R) (fun r => ?_) measurable_const
  have hr := (hlv r).sub (measurable_assocGet hpl (measurable_const (a := r))
    (measurable_const (a := (0 : ℝ))))
  exact measurable_snd.add ((measurable_drainBill cfg p hr).comp measurable_fst)

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_transitionPrice [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev : β → List (Fin R × ℝ)} {lv : β → Fin R → ℝ}
    (hpl : Measurable prev) (hlv : ∀ r, Measurable fun x => lv x r) :
    Measurable fun x => transitionPrice cfg p (prev x) (lv x) := by
  have hx := measurable_bufferCost cfg p hpl
    (lv := fun x r => lv x r - discountRoom p) (fun r => (hlv r).sub measurable_const)
  have hb := measurable_bufferCost cfg p hpl hlv
  exact hx.add (measurable_const.mul (hb.sub hx))

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_jumpPriceAt [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev : β → List (Fin R × ℝ)} {lv : β → Fin R → ℝ}
    (hpl : Measurable prev) (hlv : ∀ r, Measurable fun x => lv x r)
    {fill : β → ℝ} (hf : Measurable fill) :
    Measurable fun x => jumpPriceAt cfg p (prev x) (lv x) (fill x) := by
  have hb := measurable_bufferCost cfg p hpl hlv
  unfold jumpPriceAt
  dsimp only
  refine Measurable.add ?_ (measurable_retentionPrice cfg p hpl hlv)
  refine Measurable.max ?_ hf
  by_cases h : allowDownwardJump cfg p = true
  · simp only [h, ↓reduceIte]
    exact measurable_const
  · simp only [ite_eq_right h]
    exact measurable_const.min hb

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
theorem measurable_motionPrice [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev : β → List (Fin R × ℝ)} {lv : β → Fin R → ℝ}
    (hpl : Measurable prev) (hlv : ∀ r, Measurable fun x => lv x r) :
    Measurable fun x => motionPrice cfg p (prev x) (lv x) :=
  measurable_jumpPriceAt cfg p hpl hlv (measurable_transitionPrice cfg p hpl hlv)

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_jumpThreshold [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev : β → List (Fin R × ℝ)} {lv : β → Fin R → ℝ}
    (hpl : Measurable prev) (hlv : ∀ r, Measurable fun x => lv x r) :
    Measurable fun x => jumpThreshold cfg p (prev x) (lv x) :=
  measurable_motionPrice cfg p hpl hlv

private theorem measurable_prevEmpty {prev : β → List (Fin R × ℝ)} (hpl : Measurable prev) :
    Measurable fun x => (prev x).isEmpty := by
  have h1 : Measurable fun x => (prev x).length == 0 :=
    (Measurable.of_discrete (f := fun n : ℕ => n == 0)).comp (measurable_list_length hpl)
  convert h1 using 1
  funext x; cases prev x <;> rfl

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem measurable_refineLevels [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {renewal : β → ℝ} (hr : Measurable renewal)
    {prev : β → List (Fin R × ℝ)} {probTab : β → Fin R → List ℝ} {tgt : β → ℝ}
    {best base : β → Fin R → ℝ} (hpl : Measurable prev)
    (hprob : ∀ r, Measurable fun x => probTab x r) (ht : Measurable tgt)
    (hb : ∀ r, Measurable fun x => best x r) (ha : ∀ r, Measurable fun x => base x r)
    (ho : ∀ r, Measurable fun x => previousGrid p (prev x) r) (r : Fin R) :
    Measurable fun x => (refineLevels cfg p (renewal x) (prev x) (best x) (base x)
      (evalBayesErmScore cfg p (probTab x) (tgt x))).1 r := by
  let score x := evalBayesErmScore cfg p (probTab x) (tgt x)
  let cost x := capCost cfg p (renewal x) (prev x) (best x) (score x)
  let offer x := cheapestCap (max 1 p.knobs.latGrid) (cost x)
  have hemp := measurable_prevEmpty hpl
  have hinit (lv : β → Fin R → ℝ) (hl : ∀ q, Measurable fun x => lv x q) :
      Measurable fun x => initialPrice cfg p (renewal x) (prev x) (lv x) :=
    measurable_cond' hemp ((measurable_const.max (measurable_const.min hr)).mul
      (measurable_const.max (measurable_bufferCost cfg p hpl hl))) measurable_const
  let incumbent x := sAdd (score x (base x))
    (proposalPrice cfg p (renewal x) (prev x) (best x) (base x) (score x))
  have hc (j : ℕ) (q : Fin R) : Measurable fun x =>
      cappedLevels p (prev x) (best x) j q :=
    (hb q).min ((ho q).max measurable_const)
  have hold := measurable_evalBayesErmScore cfg p hprob ht ho
  have hg := hold.sub (measurable_evalBayesErmScore cfg p hprob ht hb)
  have funded {lv : β → Fin R → ℝ} (hl : ∀ q, Measurable fun x => lv x q)
      {stalled : β → Bool} (hs : Measurable stalled) :
      Measurable fun x => fundedFee cfg p (prev x) (stalled x) (lv x) := by
    have ht' := measurable_transitionPrice cfg p hpl hl
    have hm : Measurable fun x => recoveryMotion cfg p (prev x) (lv x) :=
      measurable_const.max (measurable_jumpPriceAt cfg p hpl hl (measurable_const.mul ht'))
    exact measurable_cond' hs hm (ht'.max hm)
  have htest : Measurable fun x => recoveryOffer cfg p (prev x) (best x) (score x) := by
    simp only [recoveryOffer, recoveryPlan, apply_ite Prod.fst]
    exact measurable_cond' hemp measurable_const (measurable_bool_and
      (measurable_cond' (measurable_sLe measurable_const hold)
        (measurable_sLe hg (measurable_jumpThreshold cfg p hpl hb))
        (measurable_bool_and measurable_const
          (measurable_sLt (funded hb (measurable_const (a := false))) hg)))
      (measurable_sLt measurable_const hg))
  have hstalled : Measurable fun x => (recoveryPlan cfg p (prev x) (best x) (score x)).2 := by
    simp only [recoveryPlan, apply_ite Prod.snd]
    exact measurable_cond' hemp measurable_const (measurable_sLe measurable_const hold)
  have hcost (j : ℕ) : Measurable fun x => cost x j := by
    refine (measurable_evalBayesErmScore cfg p hprob ht (hc j)).add ?_
    have hfee : Measurable fun x =>
        offerPrice cfg p (renewal x) (prev x) (best x) (score x)
          (cappedLevels p (prev x) (best x) j) := by
      have hdis := funded (hc j) hstalled
      have hscore := measurable_evalBayesErmScore cfg p hprob ht (hc j)
      exact measurable_cond' (measurable_bool_and htest
        (measurable_sLt (hscore.add hdis) measurable_const)) hdis
        (measurable_cond' hemp (hinit _ (hc j))
          (measurable_const.max (measurable_jumpThreshold cfg p hpl (hc j))))
    exact hfee
  have hchoice : Measurable offer := by
    unfold offer cheapestCap
    refine measurable_list_foldl_const (List.range (max 1 p.knobs.latGrid + 1)) (fun j => ?_)
      ((measurable_const (a := (0 : ℕ))).prodMk (hcost 0))
    have hv : Measurable fun q : β × (ℕ × ℝ) => cost q.1 j := (hcost j).comp measurable_fst
    exact measurable_cond' (measurable_sLt hv (measurable_snd.comp measurable_snd))
      ((measurable_const (a := j)).prodMk hv) measurable_snd
  have heq : (fun x => (refineLevels cfg p (renewal x) (prev x) (best x) (base x) (score x)).1 r)
      = fun x => if (prev x).isEmpty || AlgScalar.lt (score x (best x)) (incumbent x) then
          if AlgScalar.lt (offer x).2 (incumbent x) then
            cappedLevels p (prev x) (best x) (offer x).1 r
          else base x r
        else base x r := by
    funext x
    unfold refineLevels offer cost capCost incumbent
    dsimp only
    split_ifs <;> rfl
  change Measurable (fun x => (refineLevels cfg p (renewal x) (prev x) (best x) (base x) (score x)).1 r)
  rw [heq]
  have hth := measurable_jumpThreshold cfg p hpl hb
  have hgain := (measurable_evalBayesErmScore cfg p hprob ht ho).sub
    (measurable_evalBayesErmScore cfg p hprob ht hb)
  have hbase : Measurable incumbent :=
    (measurable_evalBayesErmScore cfg p hprob ht ha).add
      (measurable_cond' hemp (hinit base ha)
        (measurable_cond' (measurable_sLt hth hgain) (measurable_const.max hth) measurable_const))
  exact measurable_cond' (measurable_bool_or hemp
    (measurable_sLt (measurable_evalBayesErmScore cfg p hprob ht hb) hbase))
    (measurable_cond' (measurable_sLt (measurable_snd.comp hchoice) hbase)
      (measurable_comp_nat (f := fun x j => cappedLevels p (prev x) (best x) j r)
        (fun j => hc j r) (measurable_fst.comp hchoice)) (ha r)) (ha r)

private theorem measurable_speakerEdgesKnown (cfg : AlgConfig H R ℝ)
    {edges : β → List (H × AlgEdgeEst ℝ)} (he : Measurable edges) :
    Measurable fun x => speakerEdgesKnown cfg (edges x) := by
  unfold speakerEdgesKnown
  refine measurable_list_all' ?_ measurable_const
  exact measurable_bool_or
    ((Measurable.of_discrete (f := fun r : Fin R => decide (cfg.host r = cfg.sender))).comp
      measurable_snd)
    (measurable_option_isSome (measurable_lookupEdge (he.comp measurable_fst)
      ((Measurable.of_discrete (f := cfg.host)).comp measurable_snd)))

private theorem measurable_windowForecast [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {edges : β → List (H × AlgEdgeEst ℝ)} {tgt : β → ℝ}
    {rounds : β → List (List (Fin R × AlgSpeakerStats ℝ))}
    (hed : Measurable edges) (ht : Measurable tgt) (hr : Measurable rounds) :
  let winS : β → Fin R → AlgSpeakerStats ℝ := fun x r =>
    sumWindowStats p.knobs.latGrid
      ((rounds x).map fun rnd => assocGet rnd r (AlgSpeakerStats.empty p.knobs.latGrid))
  (∀ r, Measurable fun x => speakerMissFactor cfg p (edges x) (tgt x) r (winS x r)) ∧
    (∀ r, Measurable fun x => chooseBayesErm cfg p (edges x) (tgt x) (winS x) r) := by
  intro winS
  have hprob : ∀ r : Fin R, Measurable fun x =>
      speakerMissFactor cfg p (edges x) (tgt x) r (winS x r) := fun r =>
    measurable_speakerMissFactor cfg p r hed ht
      (measurable_sumWindowStats p.knobs.latGrid
        (measurable_list_map' (measurable_assocGet measurable_snd (measurable_const (a := r))
          (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid))) hr))
  have hLnew : ∀ r : Fin R, Measurable fun x =>
      chooseBayesErm cfg p (edges x) (tgt x) (winS x) r := by
    intro r
    have hcore := measurable_chooseBayesErm_core (max 1 p.knobs.latGrid) p.knobs.maxLat
      (forecastMissPrice cfg p) p.weights ht hprob r
    convert hcore using 1
    funext x
    unfold chooseBayesErm chooseTableLevels chooseIndexedLevels bestForAux bestAnchorAux anchorScoreAux spkCostAux
    by_cases hsy : AlgScalar.le p.weights.sync s0 = true
    · simp only [hsy, ↓reduceIte]
    · simp only [hsy]; rfl
  exact ⟨hprob,hLnew⟩

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_drainFloor (p : DerivedParams ℝ) {prevLevels : β → List (Fin R × ℝ)}
    (hpl : Measurable prevLevels) (r : Fin R) : Measurable fun x => drainFloor p (prevLevels x) r := by
  unfold drainFloor
  refine measurable_const.max (measurable_const.min (Measurable.sub ?_ measurable_const))
  exact (measurable_assocGet hpl (measurable_const (a := r)) measurable_const).min measurable_const

theorem measurable_computeLevelList [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {edges : β → List (H × AlgEdgeEst ℝ)} {tgt : β → ℝ}
    {rounds : β → List (List (Fin R × AlgSpeakerStats ℝ))}
    {prevLevels : β → List (Fin R × ℝ)}
    (hed : Measurable edges) (ht : Measurable tgt) (hr : Measurable rounds)
    (hpl : Measurable prevLevels) :
    Measurable fun x =>
      computeLevelList cfg p (edges x) (tgt x) (rounds x) (prevLevels x) := by
  simp_rw [computeLevelList_eq_chooseLevelsHyst]
  let winS : β → Fin R → AlgSpeakerStats ℝ := fun x r =>
    sumWindowStats p.knobs.latGrid
      ((rounds x).map fun rnd => assocGet rnd r (AlgSpeakerStats.empty p.knobs.latGrid))
  have hrenew : Measurable fun x => probeRenewal cfg p (edges x) := by
    let step (a : ℝ) (e : H × AlgEdgeEst ℝ) := max a e.2.minRtt
    have hstep : Measurable fun y : ℝ × H × AlgEdgeEst ℝ => step y.1 y.2 :=
      measurable_fst.max ((comap_measurable algEdgeEstEmbed).snd.snd.snd.comp
        (measurable_snd.comp measurable_snd))
    have hslow := (measurable_list_foldl_id (step := step) (probeReference cfg p) hstep).comp hed
    simp only [probeRenewal, probeRenewalAt, Bool.cond_eq_ite]
    exact measurable_cond' (measurable_speakerEdgesKnown cfg hed)
      (measurable_const.mul (measurable_const.div hslow)) measurable_const
  obtain ⟨hprob,hLnew⟩ := measurable_windowForecast cfg p hed ht hr
  let gN := max 1 p.knobs.latGrid
  let LoldOf : β → Fin R → ℝ := fun x => previousGrid p (prevLevels x)
  have hLold : ∀ r : Fin R, Measurable fun x => LoldOf x r := fun r =>
    (Measurable.of_discrete (f := gridPoint gN p.knobs.maxLat)).comp
      (measurable_gridFloorIdx gN p.knobs.maxLat
        (measurable_const.max
          ((measurable_assocGet hpl (measurable_const (a := r)) measurable_const).min measurable_const)))
  have hmaxD : Measurable fun x =>
      (List.finRange R).foldl (fun acc r =>
        sMax acc (AlgScalar.abs (sSub (chooseBayesErm cfg p (edges x) (tgt x) (winS x) r)
          (LoldOf x r)))) s0 :=
    measurable_list_foldl_const (List.finRange R) (fun r =>
      measurable_snd.max (((hLnew r).comp measurable_fst).sub
        ((hLold r).comp measurable_fst)).abs) measurable_const
  let smoothGate := smoothRoom p
  let maxStep := sMin smoothGate (sMul (sMul (sQ 1 2) p.knobs.speedBound) p.knobs.ermRoundDur)
  let LstepOf : β → Fin R → ℝ := fun x r =>
    let d := sSub (chooseBayesErm cfg p (edges x) (tgt x) (winS x) r) (LoldOf x r)
    if AlgScalar.lt maxStep (AlgScalar.abs d) then
      if AlgScalar.le s0 d then
        gridPoint gN p.knobs.maxLat (gridFloorIdx gN p.knobs.maxLat (sAdd (LoldOf x r) maxStep))
      else
        gridPoint gN p.knobs.maxLat (min gN (gridBucket gN p.knobs.maxLat (sSub (LoldOf x r) maxStep)))
    else chooseBayesErm cfg p (edges x) (tgt x) (winS x) r
  have hLstep : ∀ r : Fin R, Measurable fun x => LstepOf x r := fun r => by
    have hd : Measurable fun x =>
        sSub (chooseBayesErm cfg p (edges x) (tgt x) (winS x) r) (LoldOf x r) :=
      (hLnew r).sub (hLold r)
    exact measurable_cond' (measurable_sLt measurable_const hd.abs)
      (measurable_cond' (measurable_sLe measurable_const hd)
        ((Measurable.of_discrete (f := gridPoint gN p.knobs.maxLat)).comp
          (measurable_gridFloorIdx gN p.knobs.maxLat ((hLold r).add measurable_const)))
        ((Measurable.of_discrete (f := fun j => gridPoint gN p.knobs.maxLat (min gN j))).comp
          (measurable_gridBucket gN p.knobs.maxLat ((hLold r).sub measurable_const))))
      (hLnew r)
  have hscOld := measurable_evalBayesErmScore cfg p hprob ht hLold
  have hscNew := measurable_evalBayesErmScore cfg p hprob ht hLnew
  have hscStep := measurable_evalBayesErmScore cfg p hprob ht hLstep
  have hjump := measurable_jumpThreshold cfg p hpl hLnew
  have hfnBase : ∀ r : Fin R, Measurable fun x =>
      chooseLevelsHystBase cfg p (edges x) (tgt x) (winS x) (prevLevels x) r := fun r => by
    have heq : (fun x => chooseLevelsHystBase cfg p (edges x) (tgt x) (winS x) (prevLevels x) r)
        = fun x =>
          if (prevLevels x).isEmpty then chooseBayesErm cfg p (edges x) (tgt x) (winS x) r
          else if AlgScalar.le
              ((List.finRange R).foldl (fun acc r' =>
                sMax acc (AlgScalar.abs (sSub (chooseBayesErm cfg p (edges x) (tgt x) (winS x) r')
                  (LoldOf x r')))) s0)
              smoothGate then
            chooseBayesErm cfg p (edges x) (tgt x) (winS x) r
          else if AlgScalar.lt
              (jumpThreshold cfg p (prevLevels x) (chooseBayesErm cfg p (edges x) (tgt x) (winS x)))
              (sSub (evalBayesErmScore cfg p (fun r' => speakerMissFactor cfg p (edges x) (tgt x) r' (winS x r'))
                  (tgt x) (LoldOf x))
                (evalBayesErmScore cfg p (fun r' => speakerMissFactor cfg p (edges x) (tgt x) r' (winS x r'))
                  (tgt x) (chooseBayesErm cfg p (edges x) (tgt x) (winS x)))) then
            chooseBayesErm cfg p (edges x) (tgt x) (winS x) r
          else if AlgScalar.le
              (evalBayesErmScore cfg p (fun r' => speakerMissFactor cfg p (edges x) (tgt x) r' (winS x r'))
                (tgt x) (LstepOf x))
              (evalBayesErmScore cfg p (fun r' => speakerMissFactor cfg p (edges x) (tgt x) r' (winS x r'))
                (tgt x) (LoldOf x)) then
            LstepOf x r
          else LoldOf x r := by
      funext x; unfold chooseLevelsHystBase; dsimp only [smoothGate, maxStep, LoldOf, LstepOf, gN]
      split_ifs <;> simp_all
    rw [heq]
    exact measurable_cond' (measurable_prevEmpty hpl) (hLnew r)
      (measurable_cond' (measurable_sLe hmaxD measurable_const) (hLnew r)
        (measurable_cond' (measurable_sLt hjump (hscOld.sub hscNew)) (hLnew r)
          (measurable_cond' (measurable_sLe hscStep hscOld) (hLstep r) (hLold r))))
  have hfnRaw : ∀ r : Fin R, Measurable fun x =>
      chooseLevelsHystRaw cfg p (edges x) (tgt x) (winS x) (prevLevels x) r :=
    measurable_refineLevels cfg p hrenew hpl hprob ht hLnew hfnBase hLold
  have hdownFloor := measurable_drainFloor p hpl
  have hfn : ∀ r : Fin R, Measurable fun x =>
      chooseLevelsHyst cfg p (edges x) (tgt x) (winS x) (prevLevels x) r := fun r => by
    have heq : (fun x => chooseLevelsHyst cfg p (edges x) (tgt x) (winS x) (prevLevels x) r)
        = fun x =>
          if (prevLevels x).isEmpty || allowDownwardJump cfg p then
            chooseLevelsHystRaw cfg p (edges x) (tgt x) (winS x) (prevLevels x) r
          else
            sMax (chooseLevelsHystRaw cfg p (edges x) (tgt x) (winS x) (prevLevels x) r)
              (drainFloor p (prevLevels x) r) := by
      funext x; unfold chooseLevelsHyst
      split_ifs <;> rfl
    rw [heq]
    exact measurable_cond' (measurable_bool_or (measurable_prevEmpty hpl) measurable_const) (hfnRaw r)
      ((hfnRaw r).max (hdownFloor r))
  refine measurable_list_map' ?_ measurable_const
  exact measurable_snd.prodMk
    (measurable_from_prod_countable_left
      (f := fun q : β × Fin R =>
        chooseLevelsHyst cfg p (edges q.1) (tgt q.1) (winS q.1) (prevLevels q.1) q.2) hfn)

open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
  (decisionHistory decisionStats timerProposal timerGain timerCarryRadius timerRows riseCell risePrice riseParts holdPrice timerRise RisePrice
   pacedFill refillCredit paceCredit bufferMove bufferReview BufferReview holdRounds)

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_decisionHistory :
    Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => decisionHistory x.1 x.2 := by
  have hi := measurable_epochId (H := H) (R := R)
  have h₁ := measurable_algState_g5 (H := H) (R := R)
  exact measurable_cond' ((Measurable.of_discrete (f := fun i : ℕ × ℕ => i.1 != i.2)).comp
    ((hi.comp measurable_fst).prodMk (hi.comp measurable_snd))) (h₁.snd.fst.comp measurable_snd)
    (measurable_list_cons (h₁.fst.comp measurable_fst) (h₁.snd.fst.comp measurable_fst))

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
theorem measurable_decisionStats (p : DerivedParams ℝ) (r : Fin R) :
    Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => decisionStats p x.1 x.2 r :=
  measurable_sumWindowStats p.knobs.latGrid
    (measurable_list_map' (measurable_assocGet measurable_snd (measurable_const (a := r))
      (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid))) measurable_decisionHistory)

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_riseCell (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {old level target : β → ℝ} {row : β → List ℝ}
    (ho : Measurable old) (hl : Measurable level) (ht : Measurable target)
    (hr : Measurable row) :
    Measurable fun x => riseCell cfg p (old x) (level x) (target x) (row x) := by
  let g := max 1 p.knobs.latGrid
  have hj := measurable_gridFloorIdx g p.knobs.maxLat hl
  have hlo := (Measurable.of_discrete (f := gridPoint g p.knobs.maxLat)).comp hj
  have hi := (Measurable.of_discrete (f := fun i => gridPoint g p.knobs.maxLat (min g (i+1)))).comp hj
  have h₀ := measurable_list_getD' hr hj (measurable_const (a := (s1 : ℝ)))
  have h₁ := measurable_list_getD' hr (hj.add_const 1) (measurable_const (a := (s1 : ℝ)))
  have hd := measurable_cond' (measurable_sLt hlo hi) ((h₁.sub h₀).div (hi.sub hlo))
    (measurable_const (a := (s0 : ℝ)))
  exact (measurable_cond' (measurable_sLt measurable_const (ho.sub hl).abs) measurable_const
    (measurable_const.max (hi.sub hl))).prodMk
    (((measurable_const.add (measurable_const.mul hd)).div measurable_const).add
      (measurable_const.mul (hl.sub ht)))

/-- The room, price coefficients and proposed displacement are all
read from the two sender states, including the hold test. -/
theorem measurable_timerRise [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    let q := fun x : AlgState H R ℝ × AlgState H R ℝ => timerRise cfg p x.1 x.2
    Measurable (fun x => (q x).room) ∧ Measurable (fun x => (q x).linear) ∧
      Measurable (fun x => (q x).quadratic) ∧ Measurable (fun x => (q x).step) := by
  intro q
  have he : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.edges :=
    measurable_algState_g1.snd.snd.snd.fst.comp measurable_snd
  have ht : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.lastTarget :=
    measurable_algState_g2.snd.snd.snd.snd.comp measurable_snd
  have hrows := (measurable_windowForecast cfg p he ht measurable_decisionHistory).1
  have hl : Measurable fun x : AlgState H R ℝ => x.levels := measurable_algState_g5.snd.snd.fst
  have hc (r : Fin R) := measurable_riseCell cfg p
    (measurable_assocGet (hl.comp measurable_fst) (measurable_const (a := r))
      (measurable_const (a := (s0 : ℝ))))
    (measurable_assocGet (hl.comp measurable_snd) (measurable_const (a := r))
      (measurable_const (a := (s0 : ℝ)))) ht (hrows r)
  have hd (r : Fin R) : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ =>
      decisionStats p x.1 x.2 r := measurable_decisionStats p r
  have hh (r : Fin R) := measurable_riseCell cfg p
    (measurable_assocGet (hl.comp measurable_fst) (measurable_const (a := r))
      (measurable_const (a := (s0 : ℝ))))
    (measurable_assocGet (hl.comp measurable_snd) (measurable_const (a := r))
      (measurable_const (a := (s0 : ℝ)))) ht (measurable_retainedFactors cfg p r he ht (hd r))
  have hr : Measurable fun x => (q x).room := by
    simp only [q, timerRise, RisePrice.extend, riseParts, risePrice, List.foldl_map]
    exact measurable_list_foldl_const (List.finRange R)
      (fun r => measurable_snd.min ((hc r).fst.comp measurable_fst)) measurable_const
  have ha : Measurable fun x => (q x).linear := by
    simp only [q, timerRise, RisePrice.extend, riseParts, holdPrice, risePrice, List.foldl_map,
      List.length_map]
    refine Measurable.add ?_ (measurable_const.mul (Measurable.add ?_ ?_))
    · exact (measurable_list_foldl_const (List.finRange R)
        (fun r => measurable_snd.add ((hc r).snd.comp measurable_fst)) measurable_const).div
          measurable_const
    all_goals
      exact (measurable_list_foldl_const (List.finRange R)
        (fun r => measurable_snd.add ((hh r).snd.comp measurable_fst)) measurable_const).div
          measurable_const
  have hq : Measurable fun x => (q x).quadratic := by
    simp only [q, timerRise, RisePrice.extend, riseParts, holdPrice, risePrice]
    exact measurable_const
  exact ⟨hr,ha,hq,measurable_cond' (measurable_sLt ha measurable_const)
    (measurable_cond' (measurable_sLt measurable_const hq)
      (hr.min (ha.neg.div (hq.add hq))) hr) measurable_const⟩

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_refillCredit [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {z : β → ℝ} (hz : Measurable z) : Measurable fun x => refillCredit cfg p (z x) := by
  let q := fun x => pacedFill cfg p (z x)
  have hr : Measurable fun x => (q x).room :=
    measurable_cond' measurable_const measurable_const (measurable_const.max
      (hz.min measurable_const))
  have ha : Measurable fun x => (q x).linear := by
    simp only [q,pacedFill]
    exact measurable_const
  have hq : Measurable fun x => (q x).quadratic := by
    simp only [q,pacedFill]
    exact measurable_const
  have hs : Measurable fun x => (q x).step :=
    measurable_cond' (measurable_sLt ha measurable_const)
      (measurable_cond' (measurable_sLt measurable_const hq)
        (hr.min (ha.neg.div (hq.add hq))) hr) measurable_const
  exact (hs.mul (ha.add (hs.mul hq))).neg

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_bufferMove [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {src dst : β → List (Fin R × ℝ)} (hs : Measurable src) (hd : Measurable dst) :
    Measurable fun x => bufferMove cfg p (src x) (dst x) := by
  have hy (r : Fin R) : Measurable fun x => assocGet (dst x) r (0 : ℝ) :=
    measurable_assocGet hd measurable_const measurable_const
  have hx (r : Fin R) : Measurable fun x =>
      |assocGet (dst x) r (0 : ℝ) - assocGet (src x) r 0| :=
    ((hy r).sub (measurable_assocGet hs measurable_const measurable_const)).abs
  unfold bufferMove
  refine Measurable.prodMk (measurable_bool_or measurable_const ?_) ?_
  · exact measurable_list_all' (measurable_from_prod_countable_left fun r =>
      measurable_sLe (measurable_drainFloor p hs r) (hy r)) measurable_const
  refine Measurable.div_const (measurable_list_foldl_const (List.finRange R)
    (fun r => measurable_snd.add ?_) measurable_const) _
  exact ((measurable_const.mul (hx r)).sub
    (measurable_refillCredit cfg p (hx r))).comp measurable_fst

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_paceCredit [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {old lv : β → List (Fin R × ℝ)} (ho : Measurable old) (hl : Measurable lv) :
    Measurable fun x => paceCredit cfg p (old x) (lv x) := by
  have hy (r : Fin R) : Measurable fun x => assocGet (lv x) r (0 : ℝ) :=
    measurable_assocGet hl measurable_const measurable_const
  have hx (r : Fin R) : Measurable fun x =>
      assocGet (lv x) r (0 : ℝ) - assocGet (old x) r 0 :=
    (hy r).sub (measurable_assocGet ho measurable_const measurable_const)
  have hc (r : Fin R) : Measurable fun x =>
      refillCredit cfg p (assocGet (lv x) r 0 - assocGet (old x) r 0) := by
    exact measurable_refillCredit cfg p (hx r)
  unfold paceCredit
  refine measurable_cond' (measurable_prevEmpty ho) measurable_const ?_
  have paid := (measurable_motionPrice cfg p ho hy).sub (measurable_retentionPrice cfg p ho hy)
  have discount := (measurable_const (a := (0 : ℝ))).max ((measurable_bufferCost cfg p ho hy).sub paid)
  refine (measurable_const.max (Measurable.sub ?_ discount)).div_const _
  exact measurable_list_foldl_const (List.finRange R)
    (fun r => measurable_snd.add ((hc r).comp measurable_fst)) measurable_const

private theorem measurable_timerCommands [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    let proposed := fun x : AlgState H R ℝ × AlgState H R ℝ => timerProposal cfg p x.1 x.2
    Measurable proposed ∧ Measurable (fun x => timerGain cfg p x.1 x.2 (proposed x)) ∧
      Measurable (fun x : AlgState H R ℝ × AlgState H R ℝ => paceCredit cfg p x.1.levels x.2.levels) ∧
      Measurable (fun x => paceCredit cfg p x.1.levels (proposed x)) := by
  intro proposed
  have hfst : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.1 := measurable_fst
  have hsnd : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2 := measurable_snd
  have h₁ := measurable_algState_g5.comp hfst
  have h₂ := measurable_algState_g5.comp hsnd
  have he : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.edges :=
    measurable_algState_g1.snd.snd.snd.fst.comp measurable_snd
  have ht : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.lastTarget :=
    measurable_algState_g2.snd.snd.snd.snd.comp measurable_snd
  obtain ⟨hprob,hbest⟩ := measurable_windowForecast cfg p he ht measurable_decisionHistory
  have hl : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.1.levels := h₁.snd.snd.fst
  have hp : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => timerProposal cfg p x.1 x.2 := by
    simp only [timerProposal, timerRows, chooseBayesErmList_getD_eq]
    refine measurable_list_map' (measurable_snd.prodMk ?_) measurable_const
    refine measurable_from_prod_countable_left fun r => ?_
    exact measurable_cond' (measurable_bool_or (measurable_prevEmpty hl) measurable_const)
      (hbest r) ((hbest r).max (measurable_drainFloor p hl r))
  let score := fun x : AlgState H R ℝ × AlgState H R ℝ => fun l : List (Fin R × ℝ) =>
    let y := fun r => assocGet l r (0 : ℝ)
    evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p x.2.edges x.2.lastTarget r
      (decisionStats p x.1 x.2 r)) x.2.lastTarget y + motionPrice cfg p x.1.levels y
  have hs {l : AlgState H R ℝ × AlgState H R ℝ → List (Fin R × ℝ)} (hm : Measurable l) :
      Measurable fun x => score x (l x) := by
    have hy (r : Fin R) : Measurable fun x => assocGet (l x) r (0 : ℝ) :=
      measurable_assocGet hm measurable_const measurable_const
    exact (measurable_evalBayesErmScore cfg p hprob ht hy).add (measurable_motionPrice cfg p hl hy)
  refine ⟨hp,?_,measurable_paceCredit cfg p hl h₂.snd.snd.fst,measurable_paceCredit cfg p hl hp⟩
  simp only [proposed,timerGain, timerRows, evalBayesErmScoreList_eq]
  exact ((hs h₂.snd.snd.fst).sub (hs hp)).div_const _

open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (timerBin forecastLate forecastShare)

/-- The deadlines and the model probabilities used to assess a timer
decision depend only on the two retained states. No receipts from the
next handover are included. -/
theorem measurable_timerTests [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) :
    let d := fun x : AlgState H R ℝ × AlgState H R ℝ => decisionStats p x.1 x.2 r
    Measurable (fun x : AlgState H R ℝ × AlgState H R ℝ => timerBin p r x.2.levels) ∧
    Measurable (fun x : AlgState H R ℝ × AlgState H R ℝ =>
      timerBin p r (timerProposal cfg p x.1 x.2)) ∧
    Measurable (fun x => forecastShare cfg p r (d x)) ∧
    ∀ j, Measurable (fun x => forecastLate cfg p x.2.edges r (d x) j) := by
  intro d
  have hd : Measurable d := measurable_decisionStats p r
  have he : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.edges :=
    measurable_algState_g1.snd.snd.snd.fst.comp measurable_snd
  have hs : Measurable fun x => forecastShare cfg p r (d x) := by
    have hn := ((comap_measurable algSpeakerStatsEmbed).comp hd).snd.snd.fst
    let k := fun n => max 1 (forecastBlocks cfg p r n)
    exact (Measurable.of_discrete (f := fun n => (k n : ℝ) / ((n + k n : ℕ) : ℝ))).comp hn
  have bin {l : AlgState H R ℝ × AlgState H R ℝ → List (Fin R × ℝ)} (hl : Measurable l) :
      Measurable fun x => timerBin p r (l x) :=
    measurable_gridFloorIdx _ _ (measurable_assocGet hl measurable_const measurable_const)
  refine ⟨bin (measurable_algState_g5.snd.snd.fst.comp measurable_snd),
    bin (measurable_timerCommands cfg p).1, hs, fun j => ?_⟩
  have hq := measurable_projectedDelivery none cfg p r he hd j
  exact (measurable_cond' (measurable_coldSyncBlocked cfg p r he hd)
    ((measurable_coldMissRisk p).comp hq) hq).div hs

/-- The sender knows both the forecast charge and the value of a missed
block at each tested deadline before observing any new receipts. -/
theorem measurable_timerEntry [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) (j : ℕ) :
    Measurable (fun x : AlgState H R ℝ × AlgState H R ℝ =>
      (speakerMissFactor cfg p x.2.edges x.2.lastTarget r (decisionStats p x.1 x.2 r)).getD j s1) ∧
    Measurable (fun x : AlgState H R ℝ × AlgState H R ℝ =>
      missPriceShare cfg p x.2.lastTarget (gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j)) := by
  have he : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.edges :=
    measurable_algState_g1.snd.snd.snd.fst.comp measurable_snd
  have ht : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.lastTarget :=
    measurable_algState_g2.snd.snd.snd.snd.comp measurable_snd
  have hrows := (measurable_windowForecast cfg p he ht measurable_decisionHistory).1
  exact ⟨measurable_list_getD' (hrows r) measurable_const measurable_const,
    measurable_missShare cfg p measurable_const ht⟩

/-- All three values can be computed from the same two retained
states. Neither side has advance notice of delivery or a switch. -/
theorem measurable_timerPrices [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    let proposed := fun x : AlgState H R ℝ × AlgState H R ℝ => timerProposal cfg p x.1 x.2
    Measurable (fun x => timerGain cfg p x.1 x.2 (proposed x)) ∧
      Measurable (fun x : AlgState H R ℝ × AlgState H R ℝ => paceCredit cfg p x.1.levels x.2.levels) ∧
      Measurable (fun x => paceCredit cfg p x.1.levels (proposed x)) := by
  exact (measurable_timerCommands cfg p).2

theorem measurable_timerGain [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    Measurable fun x : AlgState H R ℝ × AlgState H R ℝ =>
      timerGain cfg p x.1 x.2 (timerProposal cfg p x.1 x.2) :=
  (measurable_timerPrices cfg p).1

theorem measurable_timerCarryRadius [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    Measurable fun x : AlgState H R ℝ × AlgState H R ℝ =>
      timerCarryRadius cfg p x.1 x.2 (timerProposal cfg p x.1 x.2) := by
  have hl : Measurable fun x : AlgState H R ℝ => x.levels := measurable_algState_g5.snd.snd.fst
  have ho : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.1.levels :=
    hl.comp measurable_fst
  have cost {l : AlgState H R ℝ × AlgState H R ℝ → List (Fin R × ℝ)} (hm : Measurable l)
      (r : Fin R) : Measurable fun x =>
        if drainEnabled cfg p x.1.levels (fun i => assocGet (l x) i 0) then
          drainBill cfg p (assocGet (l x) r 0 - assocGet x.1.levels r 0) else (0:ℝ) := by
    have hy (i : Fin R) : Measurable fun x => assocGet (l x) i (0 : ℝ) :=
      measurable_assocGet hm measurable_const measurable_const
    exact measurable_cond' (measurable_drainEnabled cfg p ho hy)
      (measurable_drainBill cfg p ((hy r).sub
        (measurable_assocGet ho measurable_const measurable_const))) measurable_const
  refine Measurable.div_const (measurable_const.mul (Measurable.div_const ?_ _)) _
  refine measurable_list_foldl_const (List.finRange R) (fun r => ?_) measurable_const
  have hi : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.levels :=
    hl.comp measurable_snd
  exact measurable_snd.add (((cost hi r).sub
    (cost (measurable_timerCommands cfg p).1 r)).abs.comp measurable_fst)

/-- The sender can price a later move to the same proposed levels
from its two retained states, including the descent constraint. -/
theorem measurable_reviewMove [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    let alt := fun x : AlgState H R ℝ × AlgState H R ℝ => timerProposal cfg p x.1 x.2
    Measurable fun x => (bufferReview cfg p x.1 x.2 (alt x)).toProposal := by
  have hl : Measurable fun x : AlgState H R ℝ => x.levels := measurable_algState_g5.snd.snd.fst
  exact measurable_bufferMove cfg p (hl.comp measurable_snd) (measurable_timerCommands cfg p).1

/-- Observing only the states immediately before and after the sender timer suffices
to evaluate the continuation forecast, including both directed feasibility tests. -/
theorem measurable_bufferReview_prices [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    let alt := fun x : AlgState H R ℝ × AlgState H R ℝ => timerProposal cfg p x.1 x.2
    (Measurable fun x => (bufferReview cfg p x.1 x.2 (alt x)).gain
      (timerGain cfg p x.1 x.2 (alt x))) ∧
      Measurable fun x => (bufferReview cfg p x.1 x.2 (alt x)).flow := by
  intro alt
  have he : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.edges :=
    measurable_algState_g1.snd.snd.snd.fst.comp measurable_snd
  have ht : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.lastTarget :=
    measurable_algState_g2.snd.snd.snd.snd.comp measurable_snd
  have hl : Measurable fun x : AlgState H R ℝ => x.levels := measurable_algState_g5.snd.snd.fst
  have hd (r : Fin R) : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ =>
      decisionStats p x.1 x.2 r := measurable_decisionStats p r
  let rows := fun x : AlgState H R ℝ × AlgState H R ℝ => fun r =>
    let d := decisionStats p x.1 x.2 r
    retainedFactors cfg p r x.2.lastTarget d (speakerMissRisk cfg p x.2.edges r d)
  have hr (r : Fin R) : Measurable fun x => rows x r :=
    measurable_retainedFactors cfg p r he ht (hd r)
  have price {l : AlgState H R ℝ × AlgState H R ℝ → List (Fin R × ℝ)} (hm : Measurable l) :
      let y := fun x r => assocGet (l x) r (0 : ℝ)
      Measurable (fun x => evalBayesErmScore cfg p (rows x) x.2.lastTarget (y x)) ∧
      Measurable (fun x => retentionPrice cfg p x.1.levels (y x)) := by
    intro y
    have hy (r : Fin R) : Measurable fun x => y x r :=
      measurable_assocGet hm measurable_const measurable_const
    exact ⟨measurable_evalBayesErmScore cfg p hr ht hy,
      measurable_retentionPrice cfg p (hl.comp measurable_fst) hy⟩
  have ha : Measurable alt := (measurable_timerCommands cfg p).1
  have hi : Measurable fun x : AlgState H R ℝ × AlgState H R ℝ => x.2.levels :=
    hl.comp measurable_snd
  have hf := measurable_bufferMove cfg p hi ha
  have hb := measurable_bufferMove cfg p ha hi
  have gi := price hi
  have ga := price ha
  let v := fun x => bufferReview cfg p x.1 x.2 (alt x)
  have hflow : Measurable fun x => (v x).flow := by
    simp only [v, BufferReview.flow, bufferReview, evalBayesErmScoreList_eq]
    exact ((gi.1.sub ga.1).div_const _).add ((gi.2.sub ga.2).div_const _)
  have hz := (measurable_const (a := 1 + holdRounds p)).mul hflow
  have hp : Measurable (fun _ : AlgState H R ℝ × AlgState H R ℝ => (0 : ℝ)) := measurable_const
  have hu := measurable_cond' hf.fst (hz.min (hp.max hf.snd)) hz
  have hv : Measurable fun x => (v x).value :=
    measurable_cond' hb.fst (hu.max (hp.max hb.snd).neg) hu
  have hs : Measurable fun x => (v x).survive :=
    measurable_const (a := holdRounds p / (1 + holdRounds p))
  exact ⟨(measurable_timerGain cfg p).add (hs.mul hv), hflow⟩

theorem measurable_bufferReview [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    let alt := fun x : AlgState H R ℝ × AlgState H R ℝ => timerProposal cfg p x.1 x.2
    Measurable fun x => (bufferReview cfg p x.1 x.2 (alt x)).gain
      (timerGain cfg p x.1 x.2 (alt x)) :=
  (measurable_bufferReview_prices cfg p).1

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_deadlineBand (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {row : β → List ℝ} {target level : β → ℝ} (hr : Measurable row)
    (ht : Measurable target) (hl : Measurable level) :
    Measurable fun x => deadlineBand cfg p (row x) (target x) (level x) := by
  let g := max 1 p.knobs.latGrid
  have hj := measurable_gridFloorIdx g p.knobs.maxLat hl
  have hlo := (Measurable.of_discrete (f := gridPoint g p.knobs.maxLat)).comp hj
  have hi := (Measurable.of_discrete (f := fun j : ℕ => min g (j+1))).comp hj
  have ha := measurable_list_getD' hr hj (measurable_const (a := (s1 : ℝ)))
  have hb := measurable_cond' (measurable_sLt hlo hl)
    (measurable_list_getD' hr hi (measurable_const (a := (s1 : ℝ)))) ha
  have hp := (measurable_const (a := forecastMissPrice cfg p)).mul
    (measurable_missShare cfg p hl ht)
  exact ((hp.mul ha).min (hp.mul hb)).prodMk ((hp.mul ha).max (hp.mul hb))

private theorem measurable_levelSpread (p : DerivedParams ℝ) {lv : β → Fin R → ℝ}
    (hl : ∀ r, Measurable fun x => lv x r) :
    Measurable fun x => levelSpread p (lv x) := by
  have hm : Measurable fun x => levelMean (lv x) := by
    unfold levelMean
    split
    · exact measurable_const
    exact Measurable.div_const (measurable_list_foldl_const (List.finRange R)
      (fun r => measurable_snd.add ((hl r).comp measurable_fst)) measurable_const) _
  unfold levelSpread syncAt
  refine measurable_list_foldl_const (List.finRange R) (fun r => ?_) measurable_const
  have hd := (hl r).sub hm
  exact measurable_snd.add (measurable_const.mul ((hd.mul hd).comp measurable_fst))

private theorem measurable_reviewNeeded (p : DerivedParams ℝ)
    {prev next : β → List (Fin R × ℝ)} (ho : Measurable prev) (hn : Measurable next) :
    Measurable fun x => reviewNeeded p (prev x) (next x) := by
  unfold reviewNeeded
  refine measurable_list_foldl_const (List.finRange R) (fun r => ?_) measurable_const
  let g := max 1 p.knobs.latGrid
  have hx := measurable_assocGet ho (measurable_const (a := r)) (measurable_const (a := (0:ℝ)))
  have hy := measurable_assocGet hn (measurable_const (a := r)) (measurable_const (a := (0:ℝ)))
  have hs := (Measurable.of_discrete (f := gridPoint g p.knobs.maxLat)).comp
    (measurable_gridFloorIdx g p.knobs.maxLat hx)
  exact measurable_bool_or measurable_snd
    ((measurable_bool_and (measurable_sLt hs hx) (measurable_sLt hx hy)).comp measurable_fst)

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
theorem measurable_stockValue (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {lag v level : β → ℝ} (hl : Measurable lag) (hv : Measurable v) (hx : Measurable level) :
    Measurable fun x => stockValue cfg p (lag x) (v x) (level x) := by
  let T := p.knobs.ermRoundDur
  let M := forecastMissPrice cfg p
  let ρ := p.weights.roughness
  let a := fun x => stockPace T p.knobs.speedBound M ρ (v x) (level x - lag x)
  have hz := hx.sub hl
  have ha : Measurable a := by
    have hc := hv.div_const (sQ 2 1)
    have hi := (hc.add ((hz.add hz).div_const T)).neg
    unfold a stockPace
    refine measurable_const.max (measurable_const.min ?_)
    refine measurable_cond' measurable_const ?_ hi
    exact (hc.sub measurable_const).max ((hc.add measurable_const).min hi)
  have hd := ha.sub hv
  have hs : Measurable fun x => pacedStock T (v x) (a x) :=
    (measurable_const.mul ((hv.add (ha.add ha)).div_const (sQ 4 1))).neg
  exact ((measurable_const.mul (hz.sub hs).abs).div_const T).add
    ((measurable_const.mul ((hd.mul hd).add (ha.mul ha))).div_const (T*T))

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
theorem measurable_stockChange (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev next : β → List (Fin R × ℝ)} {recent : β → List (Fin R × AlgSpeakerStats ℝ)}
    (hr : Measurable recent) (ho : Measurable prev) (hn : Measurable next) :
    Measurable fun x => stockChange cfg p (recent x) (prev x) (next x) := by
  unfold stockChange
  refine measurable_list_foldl_const (List.finRange R) (fun r => ?_) measurable_const
  have hx := measurable_assocGet ho (measurable_const (a := r)) (measurable_const (a := (0:ℝ)))
  have hy := measurable_assocGet hn (measurable_const (a := r)) (measurable_const (a := (0:ℝ)))
  have hd := (comap_measurable algSpeakerStatsEmbed).snd.snd.snd.snd.snd.snd.snd.comp
    (measurable_assocGet hr (measurable_const (a := r))
      (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid)))
  refine measurable_cond' ((measurable_bool_or (measurable_sLt hx hy)
    (measurable_sLt hy hx)).comp measurable_fst) ?_ measurable_snd
  refine measurable_opt_bind measurable_snd ?_
  refine measurable_opt_bind (hd.comp measurable_fst.fst) ?_
  let Z := ((β × Option ℝ) × ℝ) × (ℝ × ℝ × ℝ)
  have hq : Measurable fun z : Z => z.1.1.1 := measurable_fst.fst.fst
  have hl : Measurable fun z : Z => z.2.1 := measurable_snd.fst
  refine measurable_cond' (measurable_bool_or (measurable_sLt hl (hx.comp hq))
    (measurable_sLt (hx.comp hq) hl)) measurable_const ?_
  exact measurable_some.comp (measurable_fst.snd.add
    ((measurable_stockValue cfg p measurable_snd.snd.fst measurable_snd.snd.snd (hy.comp hq)).sub
      (measurable_stockValue cfg p measurable_snd.snd.fst measurable_snd.snd.snd (hx.comp hq))))

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [DecidableEq H] in
private theorem measurable_reviewMotion [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev next : β → List (Fin R × ℝ)} {recent : β → List (Fin R × AlgSpeakerStats ℝ)}
    (hr : Measurable recent) (ho : Measurable prev) (hn : Measurable next) :
    Measurable fun x => reviewMotion cfg p (recent x) (prev x) (next x) := by
  have hy (r : Fin R) : Measurable fun x => assocGet (next x) r (0:ℝ) :=
    measurable_assocGet hn measurable_const measurable_const
  have hx (r : Fin R) : Measurable fun x => assocGet (prev x) r (0:ℝ) :=
    measurable_assocGet ho measurable_const measurable_const
  have hs : Measurable fun x => stockReference cfg p (prev x) (next x) := by
    refine measurable_list_foldl_const (List.finRange R) (fun r => ?_) measurable_const
    exact measurable_snd.add (((measurable_stockValue cfg p (hx r) measurable_const (hy r)).sub
      (measurable_stockValue cfg p (hx r) measurable_const (hx r))).comp measurable_fst)
  have hm := measurable_motionPrice cfg p ho hy
  exact measurable_opt_elim hm
    ((hm.comp measurable_fst).add (measurable_snd.sub (hs.comp measurable_fst)))
    (measurable_stockChange cfg p hr ho hn)

theorem measurable_reviewBand [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {prev next : β → List (Fin R × ℝ)} {edges : β → List (H × AlgEdgeEst ℝ)} {tgt : β → ℝ}
    {rounds : β → List (List (Fin R × AlgSpeakerStats ℝ))}
    {recent : β → List (Fin R × AlgSpeakerStats ℝ)} (hed : Measurable edges) (ht : Measurable tgt) (hr : Measurable rounds)
    (hf : Measurable recent) (ho : Measurable prev) (hn : Measurable next) :
    Measurable fun x => reviewBand cfg p (edges x) (tgt x) (rounds x) (recent x) (prev x) (next x) := by
  have hx (r : Fin R) : Measurable fun x => assocGet (prev x) r (0:ℝ) :=
    measurable_assocGet ho measurable_const measurable_const
  have hy (r : Fin R) : Measurable fun x => assocGet (next x) r (0:ℝ) :=
    measurable_assocGet hn measurable_const measurable_const
  have hb := ((measurable_levelSpread p hx).sub (measurable_levelSpread p hy)).sub
    (measurable_reviewMotion cfg p hf ho hn)
  unfold reviewBand
  dsimp only
  refine measurable_list_foldl_const (List.finRange R) (fun r => ?_) (hb.prodMk hb)
  have hm := measurable_bool_or (measurable_sLt (hx r) (hy r)) (measurable_sLt (hy r) (hx r))
  have hrow : Measurable fun x => speakerMissRisk cfg p (edges x) r
      (sumWindowStats p.knobs.latGrid ((rounds x).map fun rnd =>
        assocGet rnd r (AlgSpeakerStats.empty p.knobs.latGrid))) :=
    measurable_speakerMissRisk cfg p r hed (measurable_sumWindowStats p.knobs.latGrid
      (measurable_list_map' (measurable_assocGet measurable_snd (measurable_const (a := r))
        (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid))) hr))
  have ha := measurable_deadlineBand cfg p hrow ht (hx r)
  have hz := measurable_deadlineBand cfg p hrow ht (hy r)
  have he : Measurable fun x => floorPrice p (tgt x) (assocGet (prev x) r 0)
      (assocGet (next x) r 0) :=
    ((hy r).sub (hx r)).mul (measurable_const.add
      (measurable_const.mul (((hy r).add (hx r)).sub (ht.add ht))))
  exact measurable_cond' (hm.comp measurable_fst)
    ((measurable_snd.fst.add (((ha.fst.sub hz.snd).sub he).comp measurable_fst)).prodMk
      (measurable_snd.snd.add (((ha.snd.sub hz.fst).sub he).comp measurable_fst))) measurable_snd

/-- The sender can recover both the review trigger and its prices from
the timer input and the refreshed, bounded report history. -/
theorem measurable_reviewInputs [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    Measurable fun u : AlgState H R ℝ × AlgState H R ℝ =>
      let s := u.1
      let rounds := u.2.roundHist
      let offer := computeLevelList cfg p s.edges s.lastTarget rounds s.levels
      (reviewNeeded p s.levels offer,
        reviewBand cfg p s.edges s.lastTarget rounds s.curRoundStats s.levels offer) := by
  have he : Measurable fun u : AlgState H R ℝ × AlgState H R ℝ => u.1.edges :=
    measurable_algState_g1.snd.snd.snd.fst.comp measurable_fst
  have ht : Measurable fun u : AlgState H R ℝ × AlgState H R ℝ => u.1.lastTarget :=
    measurable_algState_g2.snd.snd.snd.snd.comp measurable_fst
  have ho : Measurable fun u : AlgState H R ℝ × AlgState H R ℝ => u.1.levels :=
    measurable_algState_g5.snd.snd.fst.comp measurable_fst
  have hr : Measurable fun u : AlgState H R ℝ × AlgState H R ℝ => u.2.roundHist :=
    measurable_algState_g5.snd.fst.comp measurable_snd
  have hf : Measurable fun u : AlgState H R ℝ × AlgState H R ℝ => u.1.curRoundStats :=
    measurable_algState_g5.fst.comp measurable_fst
  have hn := measurable_computeLevelList cfg p he ht hr ho
  exact (measurable_reviewNeeded p ho hn).prodMk
      (measurable_reviewBand cfg p he ht hr hf ho hn)

private theorem measurable_updateSenderLevels [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {st : β → AlgState H R ℝ} {edges : β → List (H × AlgEdgeEst ℝ)} {tgt : β → ℝ}
    {rounds : β → List (List (Fin R × AlgSpeakerStats ℝ))}
    (hst : Measurable st) (hed : Measurable edges) (ht : Measurable tgt) (hr : Measurable rounds) :
    Measurable fun x => updateSenderLevels cfg p (st x) (edges x) (tgt x) (rounds x) := by
  unfold updateSenderLevels
  have hg2 := measurable_algState_g2.comp hst
  have hg5 := measurable_algState_g5.comp hst
  have hg6 := measurable_algState_g6.comp hst
  have hlv : Measurable fun x => (st x).levels := hg5.snd.snd.fst
  have hplv : Measurable fun x => (st x).prevLevels := hg6.fst
  have hsw : Measurable fun x => (st x).switchFrame := hg6.snd
  have hnf : Measurable fun x => (st x).capCount * cfg.capBlock :=
    (Measurable.of_discrete (f := fun n : ℕ => n * cfg.capBlock)).comp hg2.snd.fst
  have hemp : Measurable fun x => (st x).levels.isEmpty := by
    have h1 : Measurable fun x => (st x).levels.length == 0 :=
      (Measurable.of_discrete (f := fun n : ℕ => n == 0)).comp (measurable_list_length hlv)
    convert h1 using 1; funext x; cases (st x).levels <;> rfl
  have hcomp := measurable_computeLevelList cfg p hed ht hr hlv
  have hcool : MeasurableSet {x | (st x).switchFrame + levelSwitchCooldown cfg p.knobs
      ≤ (st x).capCount * cfg.capBlock} :=
    measurableSet_le
      ((Measurable.of_discrete (f := fun n : ℕ => n + levelSwitchCooldown cfg p.knobs)).comp hsw)
      hnf
  refine measurable_cond' hemp (hcomp.prodMk (hcomp.prodMk (measurable_const (a := 0)))) ?_
  have hold := hplv.prodMk (hlv.prodMk hsw)
  have hb := measurable_reviewBand cfg p hed ht hr hg5.fst hlv hcomp
  have ha := measurable_bool_or (measurable_bool_not (measurable_reviewNeeded p hlv hcomp))
    (measurable_sLt ((measurable_const (a := (0:ℝ))).max hb.fst.neg)
      ((measurable_const (a := (0:ℝ))).max hb.snd))
  exact Measurable.ite hcool (measurable_cond' ha (hlv.prodMk (hcomp.prodMk hnf)) hold) hold

private theorem measurable_candPlayableK (la : ℕ)
    {held : β → List (ℕ × ℕ)} {x : β → ℝ} (hh : Measurable held) (hx : Measurable x) :
    Measurable fun b => candPlayableK la (held b) (x b) := by
  have : DiscreteMeasurableSpace (List (ℕ × ℕ)) := measurable_list_discrete
  unfold candPlayableK
  refine measurable_cond' (measurable_sLt hx measurable_const) measurable_const ?_
  have hbase := measurable_floorNat' hx
  have hfrac := measurable_sLt ((Measurable.of_discrete
    (f := fun n : ℕ => (AlgScalar.ofNat n : ℝ))).comp hbase) hx
  exact (Measurable.of_discrete (f := fun q : List (ℕ × ℕ) × ℕ × Bool =>
    candWindow la q.2.1 q.2.2 q.1)).comp (hh.prodMk (hbase.prodMk hfrac))

private theorem measurable_playSampleStep (u : ℝ) (ctrl : Playout ℝ)
    {guard : β → ℝ → Bool} {tgt : β → ℝ} {last : β → Option (PlayMemory ℝ)} {k : β → ℕ}
    (hg : Measurable fun p : β × ℝ => guard p.1 p.2) (ht : Measurable tgt)
    (hl : Measurable last) (hk : Measurable k) :
    Measurable fun b => playSampleStep u ctrl (guard b) (tgt b) (last b) (k b) := by
  have heq : (fun b => playSampleStep u ctrl (guard b) (tgt b) (last b) (k b))
      = fun b => (last b).elim
          (if AlgScalar.lt (tgt b) s0 then (none, none)
            else if guard b (tgt b) then (some (k b, tgt b, s0, sMax s0 ctrl.jumpCap), some (tgt b)) else (none, none))
          (fun q =>
            let balance := jumpBalance ctrl u q.2.1 q.2.2.2 (k b - q.1)
            if (k b == q.1 + 1) = true then
              let pred := sAdd q.2.1 s1
              let cand := sAdd pred (regulatedPace u ctrl.gain q.2.2.1 (sSub (tgt b) pred))
              if guard b cand then (some (k b, cand, sSub cand pred, balance cand), some cand) else (some q, none)
            else
              let gapF := AlgScalar.ofNat (k b - q.1)
              let minMono := sAdd q.2.1 (sAdd s1 u)
              let lockHi := sAdd q.2.1 (sMul gapF (sAdd s1 u))
              let lockCand := sMax minMono (sMin lockHi (tgt b))
              if guard b lockCand then (some (k b, lockCand, q.2.2.1, balance lockCand), some lockCand)
              else
                let fresh := resumeFallback ctrl.lagFrames minMono lockHi (tgt b)
                  (jumpRoom ctrl q.2.2.2 (k b - q.1))
                if guard b fresh then (some (k b, fresh, q.2.2.1, balance fresh), some fresh) else (some q, none)) := by
    funext b; cases last b <;> rfl
  rw [heq]
  refine measurable_opt_elim ?_ ?_ hl
  · refine measurable_cond' (measurable_sLt ht measurable_const) measurable_const ?_
    exact measurable_cond' (hg.comp (measurable_id.prodMk ht))
      ((measurable_some.comp (hk.prodMk (ht.prodMk (measurable_const (a := ((0 : ℝ), max 0 ctrl.jumpCap)))))).prodMk (measurable_some.comp ht)) measurable_const
  · have hb : Measurable fun p : β × PlayMemory ℝ => p.1 := measurable_fst
    have hk' := hk.comp hb
    have hkl : Measurable fun p : β × PlayMemory ℝ => p.2.1 := measurable_fst.comp measurable_snd
    have hxl : Measurable fun p : β × PlayMemory ℝ => p.2.2.1 := measurable_snd.snd.fst
    have hv : Measurable fun p : β × PlayMemory ℝ => p.2.2.2.1 := measurable_snd.snd.snd.fst
    have hs : Measurable fun p : β × PlayMemory ℝ => p.2.2.2.2 := measurable_snd.snd.snd.snd
    have hgap := measurable_natCast'
      ((Measurable.of_discrete (f := fun q : ℕ × ℕ => q.1 - q.2)).comp (hk'.prodMk hkl))
    have hhi := hxl.add (hgap.mul_const (1 + u))
    have hzero : Measurable (fun _ : β × PlayMemory ℝ => (0 : ℝ)) := measurable_const
    have hroom := (hzero.max hs).add (hgap.const_mul (max 0 ctrl.jumpRefill))
    have bal {y : β × PlayMemory ℝ → ℝ} (hy : Measurable y) :
        Measurable fun p => jumpBalance ctrl u p.2.2.1 p.2.2.2.2 (k p.1 - p.2.1) (y p) :=
      (measurable_const (a := max 0 ctrl.jumpCap)).min
        (hzero.max (hroom.sub (hzero.max (hy.sub hhi))))
    have ht' := ht.comp hb
    refine measurable_cond'
      ((Measurable.of_discrete (f := fun q : ℕ × ℕ => q.1 == q.2 + 1)).comp (hk'.prodMk hkl))
      ?_ ?_
    · have hpred := hxl.add_const (1 : ℝ)
      let radius := ctrl.gain * (u + u)
      have hchange := ((ht'.sub hpred).const_mul (ctrl.gain * ctrl.gain /
        ((sQ 2 1 : ℝ) - ctrl.gain))).sub (hv.const_mul ctrl.gain)
      have hlimited := (measurable_const (a := -radius)).max
        ((measurable_const (a := radius)).min hchange)
      have hcand := hpred.add ((measurable_const (a := -u)).max
        ((measurable_const (a := u)).min (hv.add hlimited)))
      exact measurable_cond' (hg.comp (hb.prodMk hcand))
        ((measurable_some.comp (hk'.prodMk (hcand.prodMk ((hcand.sub hpred).prodMk (bal hcand))))).prodMk (measurable_some.comp hcand))
        ((measurable_some.comp measurable_snd).prodMk measurable_const)
    · have hminM := hxl.add_const (1 + u)
      have hlc := hminM.max (hhi.min ht')
      have halt := measurable_cond' (measurable_sLt hhi ht') (ht'.min (hhi.add hroom))
        (ht'.sub_const (ctrl.lagFrames : ℝ))
      have hfr := hminM.max ((measurable_const (a := (0 : ℝ))).max halt)
      refine measurable_cond' (hg.comp (hb.prodMk hlc))
        ((measurable_some.comp (hk'.prodMk (hlc.prodMk (hv.prodMk (bal hlc))))).prodMk (measurable_some.comp hlc)) ?_
      exact measurable_cond' (hg.comp (hb.prodMk hfr))
        ((measurable_some.comp (hk'.prodMk (hfr.prodMk (hv.prodMk (bal hfr))))).prodMk (measurable_some.comp hfr))
        ((measurable_some.comp measurable_snd).prodMk measurable_const)

private theorem measurable_repairSlots {Host : Type} (cfg : AlgConfig Host R ℝ) (p : DerivedParams ℝ)
    {now : β → ℝ} {log : β → List (ℝ × ℕ)} (hn : Measurable now) (hl : Measurable log) :
    Measurable fun q => repairSlots cfg p (now q) (log q) := by
  let recent : β → List (ℝ × ℕ) := fun q =>
    (log q).filter fun x => AlgScalar.lt (sSub (now q) physRateBoundK) x.1
  have hrec : Measurable recent :=
    measurable_list_filter'
      (measurable_sLt ((hn.comp measurable_fst).sub_const physRateBoundK)
        (measurable_fst.comp measurable_snd)) hl
  let used : β → ℕ := fun q => (recent q).foldl (fun n x => n + x.2) 0
  have hused : Measurable used := by
    refine measurable_list_foldl ?_ (measurable_const (a := 0)) hrec
    exact (Measurable.of_discrete (f := fun u : ℕ × ℕ => u.1 + u.2)).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  let limit := fun u : ℕ × ℕ =>
    min (p.retxMsgs - u.1) ((p.retxFrames - u.2) / cfg.capBlock)
  change Measurable (limit ∘ fun q => ((recent q).length,used q))
  exact (Measurable.of_discrete (f := limit)).comp ((measurable_list_length hrec).prodMk hused)

private theorem measurable_copyLag [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {st : β → AlgState H R ℝ} (hs : Measurable st) (dst : H) :
    Measurable fun x => copyLag cfg p (st x) dst := by
  unfold copyLag
  dsimp only
  split
  · exact measurable_const
  refine measurable_list_foldl_const (cfg.speakersOn dst) (fun r => ?_) measurable_const
  have hl := measurable_assocGet (measurable_algState_g5.snd.snd.fst.comp hs)
    (measurable_const (a := r)) (measurable_const (a := (0 : ℝ)))
  have hr := measurable_forecastRtt p.knobs hs dst
  refine Measurable.min measurable_snd (measurable_floorNat' ?_)
  exact (measurable_const.max ((hl.comp measurable_fst).sub
    (measurable_const.add ((hr.comp measurable_fst).const_mul _)))).div_const _

private theorem measurable_copyBlocks [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {st : β → AlgState H R ℝ} {now : β → ℝ}
    (hs : Measurable st) (hn : Measurable now) (dst : H) :
    Measurable fun x => copyBlocks cfg p (st x) dst (now x) := by
  have hlog := measurable_assocGet (measurable_algState_g1.fst.comp hs)
    (measurable_const (a := (AlgLane.audioRetx,dst))) (measurable_const (a := []))
  have hslots := measurable_repairSlots cfg p hn hlog
  have hb := measurable_algState_g2.snd.fst.comp hs
  have hlag := measurable_copyLag cfg p hs dst
  have hpair := hlag.prodMk hb
  have ht := (Measurable.of_discrete (f := fun x : ℕ × ℕ => x.2 - x.1)).comp hpair
  unfold copyBlocks
  refine Measurable.ite (measurableSet_lt measurable_const hslots)
    (measurable_list_cons hb ?_) measurable_const
  refine Measurable.ite (measurableSet_lt measurable_const hslots) ?_ measurable_const
  refine measurable_cond' (measurable_bool_and ?_ ?_)
    (measurable_list_cons ht measurable_const) measurable_const
  · exact (Measurable.of_discrete (f := fun x : ℕ × ℕ => 0 < x.1 && x.1 ≤ x.2)).comp hpair
  · refine measurable_list_any' ?_ (measurable_algState_g3.snd.snd.snd.fst.comp hs)
    exact (Measurable.of_discrete (f := fun x : ℕ × ℕ => x.1 == x.2)).comp
      ((measurable_fst.comp measurable_snd).prodMk (ht.comp measurable_fst))

private theorem measurable_stepHanded [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) :
    Measurable fun q : AlgState H R ℝ × ℝ × List (ℕ × ℝ) × ℝ =>
      stepHanded cfg p h q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have : DiscreteMeasurableSpace (List (ℕ × ℕ)) := measurable_list_discrete
  have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
  let Q := AlgState H R ℝ × ℝ × List (ℕ × ℝ) × ℝ
  have hst : Measurable fun q : Q => q.1 := measurable_fst
  have hnow : Measurable fun q : Q => q.2.1 := measurable_fst.comp measurable_snd
  have hfs : Measurable fun q : Q => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hrep : Measurable fun q : Q => q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hg1 := measurable_algState_g1.comp hst
  have hg2 := measurable_algState_g2.comp hst
  have hg3 := measurable_algState_g3.comp hst
  have hg4 := measurable_algState_g4.comp hst
  have hg5 := measurable_algState_g5.comp hst
  have hg6 := measurable_algState_g6.comp hst
  have hb : Measurable fun q : Q => q.1.capCount := hg2.snd.fst
  let firstFn : Q → ℕ := fun q => (q.2.2.1.head?.map Prod.fst).getD (q.1.capCount * cfg.capBlock)
  have hfirst : Measurable firstFn :=
    measurable_option_getD
      ((Measurable.of_discrete (f := fun n : ℕ => n * cfg.capBlock)).comp hb)
      (measurable_option_map (measurable_fst.comp measurable_snd) (measurable_list_head?' hfs))
  let tgtFn : Q → ℝ := fun q => (q.2.2.1.head?.map Prod.snd).getD q.1.lastTarget
  have htgt : Measurable tgtFn :=
    measurable_option_getD hg2.snd.snd.snd.snd
      (measurable_option_map (measurable_snd.comp measurable_snd) (measurable_list_head?' hfs))
  let srFn : Q → ℝ := fun q =>
    sSub (safeCapReport cfg p.knobs q.2.1 q.2.2.2)
      (sDiv (sSub (AlgScalar.ofNat (firstFn q)) (AlgScalar.ofNat (q.1.capCount * cfg.capBlock)))
        cfg.rate)
  have hsr : Measurable srFn :=
    (measurable_safeDevReport (sAdd (capClampSpan cfg (2 * p.knobs.devWinHalf + 1)) p.knobs.devClampTol)
        (sNeg (capClampSpan cfg (2 * p.knobs.devWinHalf + 1))) hnow hrep).sub
      (((measurable_natCast' hfirst).sub
        (measurable_natCast' ((Measurable.of_discrete (f := fun n : ℕ => n * cfg.capBlock)).comp
          hb))).div_const cfg.rate)
  let updFn : Q → List (ℕ × ℝ) × ℝ := fun q =>
    updateDevOrigin p.devWin cfg.blockDur q.1.capCount (srFn q) q.1.capRing
  have hupd : Measurable updFn :=
    measurable_updateDevOrigin p.devWin cfg.blockDur hb hsr hg2.fst
  let ring1Fn : Q → List (ℕ × ℝ) := fun q => (updFn q).1
  let orig1Fn : Q → ℝ := fun q => (updFn q).2
  have hring1 : Measurable ring1Fn := measurable_fst.comp hupd
  have horig1 : Measurable orig1Fn := measurable_snd.comp hupd
  let capRFn : Q → ℝ := fun q =>
    let rawCap := sAdd (orig1Fn q) (sDiv (AlgScalar.ofNat (firstFn q)) cfg.rate)
    sMax (sSub q.2.1 (sMul (AlgScalar.ofNat 2) cfg.capBufDur)) (sMin q.2.1 rawCap)
  have hcapR : Measurable capRFn :=
    (hnow.sub_const (sMul (AlgScalar.ofNat 2) cfg.capBufDur)).max
      (hnow.min (horig1.add ((measurable_natCast' hfirst).div_const cfg.rate)))
  let lostFn : Q → Bool := fun q => q.2.2.1.isEmpty
  have hlost : Measurable lostFn := by
    rw [show lostFn = fun q => decide (q.2.2.1.length = 0) by
      funext q; dsimp only [lostFn]; cases q.2.2.1 <;> rfl]
    exact (Measurable.of_discrete (f := fun n : ℕ => decide (n = 0))).comp (measurable_list_length hfs)
  let cache1Fn : Q → List (ℕ × ℕ × ℝ × ℝ) := fun q =>
    if lostFn q then q.1.cache
    else pushBounded p.cacheCap (q.1.capCount, firstFn q, capRFn q, tgtFn q) q.1.cache
  have hcache1 : Measurable cache1Fn := measurable_cond' hlost hg3.snd.snd.snd.fst
    (measurable_pushBounded (cap := p.cacheCap)
      (hb.prodMk (hfirst.prodMk (hcapR.prodMk htgt))) hg3.snd.snd.snd.fst)
  have hallKnown := measurable_speakerEdgesKnown cfg hg1.snd.snd.snd.fst
  have hreview : Measurable fun q : Q => firstReview cfg p q.1 := by
    have hstats : Measurable fun q : Q => q.1.curRoundStats.isEmpty := by
      have hl : Measurable fun q : Q => q.1.curRoundStats.length == 0 :=
        (Measurable.of_discrete (f := fun n : ℕ => n == 0)).comp (measurable_list_length hg5.fst)
      convert hl using 1; funext q; cases q.1.curRoundStats <;> rfl
    let cool := levelSwitchCooldown cfg p.knobs
    exact measurable_bool_and (measurable_bool_and
      (measurable_bool_and (measurable_bool_and measurable_const
        ((Measurable.of_discrete (f := fun n : ℕ => n == 0)).comp hg4.snd.snd.snd.snd.snd))
        (measurable_bool_not hstats))
      ((Measurable.of_discrete (f := fun b : ℕ =>
        decide ((b - 1) * cfg.capBlock < cool ∧ cool ≤ b * cfg.capBlock))).comp hb))
      ((Measurable.of_discrete (f := fun b : ℕ =>
        AlgScalar.le (sMul (AlgScalar.ofNat (b + b)) cfg.blockDur) p.knobs.ermRoundDur)).comp hb)
  let tgtChgFn : Q → Bool := fun q => handoverDecision cfg p q.1 (tgtFn q)
  have htgtChg : Measurable tgtChgFn :=
    measurable_cond' (measurable_levelEmpty hg5.snd.snd.fst)
      (measurable_bool_or hallKnown
        ((Measurable.of_discrete (f := fun b : ℕ =>
          AlgScalar.le (sMin p.knobs.maxReplyLag p.knobs.maxLat)
            (sMul (AlgScalar.ofNat b) cfg.blockDur))).comp hb))
      (measurable_bool_and hallKnown
        (measurable_bool_or hreview
          (measurable_sLt (measurable_const (a := gridPoint p.knobs.latGrid p.knobs.maxLat 1))
            (htgt.sub hg2.snd.snd.snd.snd).abs)))
  let updLvFn : Q → List (Fin R × ℝ) × List (Fin R × ℝ) × ℕ := fun q =>
    if (decide (h = cfg.sender) && tgtChgFn q) = true then
      updateSenderLevels cfg p q.1 q.1.edges (tgtFn q) (q.1.curRoundStats :: q.1.roundHist)
    else (q.1.prevLevels, q.1.levels, q.1.switchFrame)
  have hupdLv : Measurable updLvFn := by
    dsimp only [updLvFn]
    by_cases hs : h = cfg.sender
    · simp only [decide_eq_true hs, Bool.true_and]
      exact measurable_cond' htgtChg
        (measurable_updateSenderLevels cfg p hst hg1.snd.snd.snd.fst htgt
          (measurable_list_cons hg5.fst hg5.snd.fst))
        (hg6.fst.prodMk (hg5.snd.snd.fst.prodMk hg6.snd))
    · simp only [decide_eq_false hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hg6.fst.prodMk (hg5.snd.snd.fst.prodMk hg6.snd)
  have hplv1 : Measurable fun q : Q => (updLvFn q).1 := measurable_fst.comp hupdLv
  have hlvls1 : Measurable fun q : Q => (updLvFn q).2.1 :=
    measurable_fst.comp (measurable_snd.comp hupdLv)
  have hsw1 : Measurable fun q : Q => (updLvFn q).2.2 :=
    measurable_snd.comp (measurable_snd.comp hupdLv)
  let stTmpFn : Q → AlgState H R ℝ := fun q =>
    { q.1 with prevLevels := (updLvFn q).1, levels := (updLvFn q).2.1
               switchFrame := (updLvFn q).2.2, lastTarget := tgtFn q }
  have hstTmp : Measurable stTmpFn :=
    measurable_algState_of_groups hg1
      (hg2.fst.prodMk (hg2.snd.fst.prodMk (hg2.snd.snd.fst.prodMk (hg2.snd.snd.snd.fst.prodMk htgt))))
      hg3 hg4
      (hg5.fst.prodMk (hg5.snd.fst.prodMk (hlvls1.prodMk hg5.snd.snd.snd)))
      (hplv1.prodMk hsw1)
  let audioFn : Q → List (H × AlgMsg H R ℝ × ℕ × ℕ) := fun q =>
    cfg.remotes.flatMap fun dst =>
      if lostFn q then []
      else
        let info := syncInfoFor p (stTmpFn q) dst q.2.1
        let sys := (dst, AlgMsg.audio q.1.capCount (firstFn q) (capRFn q) (tgtFn q) true info,
          q.1.capCount / p.fecK, q.1.capCount % p.fecK)
        let effPar := min p.fecParities (assocGet q.1.fecPar dst 0)
        let par := (pacedParitySlot p.fecK effPar q.1.capCount).elim [] fun j =>
          let prevG := q.1.capCount / p.fecK - 1
          let ok := (List.range p.fecK).all fun m =>
            q.1.cache.any fun e => e.1 == prevG * p.fecK + m
          if ok then [(dst, AlgMsg.audio q.1.capCount (firstFn q) (capRFn q) (tgtFn q) true info,
            prevG, p.fecK + j)] else []
        let copy := (copyBlocks cfg p q.1 dst q.2.1).map fun m =>
          (dst, AlgMsg.audio q.1.capCount (firstFn q) (capRFn q) (tgtFn q) false info,
            m / p.fecK, m % p.fecK)
        sys :: (par ++ copy)
  have haudio : Measurable audioFn := by
    refine measurable_list_flatMap' ?_ measurable_const
    refine measurable_cond' (hlost.comp measurable_fst) (measurable_const (a := [])) ?_
    have hinfo := measurable_syncInfoFor p (hstTmp.comp measurable_fst) measurable_snd
      (hnow.comp measurable_fst)
    have hmsg := measurable_algMsg_audio (H := H) (hb.comp measurable_fst)
      (hfirst.comp measurable_fst) (hcapR.comp measurable_fst) (htgt.comp measurable_fst)
      (measurable_const (a := true)) hinfo
    have hsys := measurable_snd.prodMk (hmsg.prodMk
      (((Measurable.of_discrete (f := fun n : ℕ => n / p.fecK)).comp (hb.comp measurable_fst)).prodMk
        ((Measurable.of_discrete (f := fun n : ℕ => n % p.fecK)).comp (hb.comp measurable_fst))))
    let effFn : Q × H → ℕ := fun p' => min p.fecParities (assocGet p'.1.1.fecPar p'.2 0)
    have heff : Measurable effFn :=
      (Measurable.of_discrete (f := fun n : ℕ => min p.fecParities n)).comp
        (measurable_assocGet (hg5.snd.snd.snd.snd.snd.fst.comp measurable_fst) measurable_snd
          (measurable_const (a := 0)))
    let slotFn : Q × H → Option ℕ := fun p' => pacedParitySlot p.fecK (effFn p') p'.1.1.capCount
    have hslot : Measurable slotFn :=
      (Measurable.of_discrete (f := fun q : ℕ × ℕ => pacedParitySlot p.fecK q.1 q.2)).comp
        (heff.prodMk (hb.comp measurable_fst))
    have hpar : Measurable fun p' : Q × H =>
        (slotFn p').elim ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) fun j =>
          let prevG := p'.1.1.capCount / p.fecK - 1
          let ok := (List.range p.fecK).all fun m =>
            p'.1.1.cache.any fun e => e.1 == prevG * p.fecK + m
          if ok then [(p'.2, AlgMsg.audio (H := H) p'.1.1.capCount (firstFn p'.1) (capRFn p'.1)
            (tgtFn p'.1) true (syncInfoFor p (stTmpFn p'.1) p'.2 p'.1.2.1), prevG, p.fecK + j)]
          else [] := by
      refine measurable_opt_elim (measurable_const (a := [])) ?_ hslot
      have hok : Measurable fun z : (Q × H) × ℕ =>
          (List.range p.fecK).all fun m =>
            z.1.1.1.cache.any fun e => e.1 == (z.1.1.1.capCount / p.fecK - 1) * p.fecK + m := by
        refine measurable_list_all' ?_ measurable_const
        refine measurable_list_any' ?_
          (hg3.snd.snd.snd.fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        exact (Measurable.of_discrete (f := fun u : (ℕ × ℕ) × ℕ =>
          u.2 == (u.1.1 / p.fecK - 1) * p.fecK + u.1.2)).comp
          ((((hb.comp (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp
              measurable_fst)))).prodMk
            (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)))
      refine measurable_cond' hok ?_ (measurable_const (a := []))
      refine measurable_list_cons ?_ (measurable_const (a := []))
      exact (measurable_snd.comp measurable_fst).prodMk ((hmsg.comp measurable_fst).prodMk
        (((Measurable.of_discrete (f := fun n : ℕ => n / p.fecK - 1)).comp
          (hb.comp (measurable_fst.comp measurable_fst))).prodMk
          ((Measurable.of_discrete (f := fun j : ℕ => p.fecK + j)).comp measurable_snd)))
    have hc : Measurable fun x : Q × H => copyBlocks cfg p x.1.1 x.2 x.1.2.1 :=
      measurable_from_prod_countable_left fun d => measurable_copyBlocks cfg p hst hnow d
    have hretry := measurable_algMsg_audio (H := H) (hb.comp measurable_fst)
      (hfirst.comp measurable_fst) (hcapR.comp measurable_fst) (htgt.comp measurable_fst)
      (measurable_const (a := false)) hinfo
    refine measurable_list_cons hsys (measurable_list_append hpar (measurable_list_map' ?_ hc))
    exact (measurable_snd.comp measurable_fst).prodMk ((hretry.comp measurable_fst).prodMk
      ((Measurable.of_discrete (f := fun m : ℕ => (m / p.fecK, m % p.fecK))).comp measurable_snd))
  let stats1Fn : Q → List (Fin R × AlgSpeakerStats ℝ) := fun q =>
    (cfg.speakersOn h).foldl (fun acc r =>
      let rawD := sAdd (sAdd (sAdd (sSub q.2.1 (capRFn q)) (cfg.speakerLead r)) (cfg.outBlockDur r))
        (sAdd (sDiv (AlgScalar.ofNat p.lookahead) cfg.rate) p.knobs.delayPad)
      let cur := assocGet acc r (AlgSpeakerStats.empty p.knobs.latGrid)
      assocSet acc r (if lostFn q then recordLost cur else
        reportStock cfg p h q.1 r (firstFn q) (capRFn q) (recordDelay p.knobs cur rawD)))
      q.1.curRoundStats
  have hstats1 : Measurable stats1Fn := by
    refine measurable_list_foldl ?_ hg5.fst measurable_const
    let Z := (Q × List (Fin R × AlgSpeakerStats ℝ)) × Fin R
    have hacc : Measurable fun z : Z => z.1.2 := measurable_snd.comp measurable_fst
    have hr' : Measurable fun z : Z => z.2 := measurable_snd
    have hcur := measurable_assocGet hacc hr'
      (measurable_const (a := (AlgSpeakerStats.empty p.knobs.latGrid : AlgSpeakerStats ℝ)))
    have hrawD : Measurable fun z : Z =>
        sAdd (sAdd (sAdd (sSub z.1.1.2.1 (capRFn z.1.1)) (cfg.speakerLead z.2))
          (cfg.outBlockDur z.2))
          (sAdd (sDiv (AlgScalar.ofNat p.lookahead) cfg.rate) p.knobs.delayPad) :=
      (((((hnow.comp (measurable_fst.comp measurable_fst)).sub
          (hcapR.comp (measurable_fst.comp measurable_fst))).add
          ((Measurable.of_discrete (f := cfg.speakerLead)).comp hr')).add
          ((Measurable.of_discrete (f := cfg.outBlockDur)).comp hr')).add
        measurable_const)
    exact measurable_assocSet hacc hr'
      (measurable_cond' (hlost.comp (measurable_fst.comp measurable_fst))
        (measurable_recordLost hcur)
        (measurable_reportStock cfg p h (hst.comp (measurable_fst.comp measurable_fst)) hr'
          (hfirst.comp (measurable_fst.comp measurable_fst))
          (hcapR.comp (measurable_fst.comp measurable_fst)) (measurable_recordDelay p.knobs hcur hrawD)))
  let held1Fn : Q → List (ℕ × ℕ) := fun q =>
    addHeldFrames cfg.capBlock p.cacheCap q.1.held (q.2.2.1.map Prod.fst)
  have hheld1 : Measurable held1Fn :=
    (Measurable.of_discrete (f := fun u : List (ℕ × ℕ) × List ℕ =>
      addHeldFrames cfg.capBlock p.cacheCap u.1 u.2)).comp
      (hg3.snd.snd.snd.snd.snd.prodMk (measurable_list_map' (measurable_fst.comp measurable_snd) hfs))
  let capRef1Fn : Q → Option (ℕ × ℝ × ℝ) := fun q =>
    if lostFn q then q.1.capRef else some (firstFn q, capRFn q, tgtFn q)
  have hcapRef1 : Measurable capRef1Fn := measurable_cond' hlost hg4.fst
    (measurable_some.comp (hfirst.prodMk (hcapR.prodMk htgt)))
  have hstOut : Measurable fun q : Q =>
      { stTmpFn q with
        capRing := ring1Fn q, capCount := q.1.capCount + 1, capOrigin := orig1Fn q,
        hasCapOrigin := true, cache := cache1Fn q, held := held1Fn q,
        capRef := capRef1Fn q, curRoundStats := stats1Fn q } :=
    measurable_algState_of_groups hg1
      (hring1.prodMk (((Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp hb).prodMk
        (horig1.prodMk ((measurable_const (a := true)).prodMk htgt))))
      (hg3.fst.prodMk (hg3.snd.fst.prodMk (hg3.snd.snd.fst.prodMk
        (hcache1.prodMk (hg3.snd.snd.snd.snd.fst.prodMk hheld1)))))
      (hcapRef1.prodMk hg4.snd)
      (hstats1.prodMk (hg5.snd.fst.prodMk (hlvls1.prodMk hg5.snd.snd.snd)))
      (hplv1.prodMk hsw1)
  convert measurable_algOutcome_mk hstOut (measurable_const (a := [])) haudio
    (measurable_const (a := [])) using 1
  funext ⟨st, now, fs, rep⟩
  dsimp only [stepHanded, audioFn, stTmpFn, updLvFn, tgtChgFn, capRFn, orig1Fn, updFn, srFn,
    firstFn, tgtFn, lostFn]
  generalize (if (decide (h = cfg.sender) &&
      handoverDecision cfg p st ((fs.head?.map Prod.snd).getD st.lastTarget)) = true then
      updateSenderLevels cfg p st st.edges ((fs.head?.map Prod.snd).getD st.lastTarget)
        (st.curRoundStats :: st.roundHist)
    else (st.prevLevels, st.levels, st.switchFrame)) = uLv
  rcases uLv with ⟨pl1, lv1, sw1⟩
  congr 1; congr 1; funext dst
  by_cases h1 : fs.isEmpty = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases pacedParitySlot p.fecK (min p.fecParities (assocGet st.fecPar dst 0)) st.capCount <;> rfl

private def stepAskedPlayGuard (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (held : List (ℕ × ℕ)) (ref : ℕ) (refRead lvlOld lvlNew swF syncedOut x : ℝ) : Bool :=
  candPlayableK p.lookahead held x &&
  let capTimeX := sAdd refRead (sMul (sSub x (AlgScalar.ofNat ref)) (sDiv s1 cfg.rate))
  let latX := sSub syncedOut capTimeX
  let lvlX := if AlgScalar.lt x swF then lvlOld else lvlNew
  AlgScalar.le s0 latX && AlgScalar.le latX (sAdd p.knobs.maxLat p.knobs.lqrClampDur)
    && AlgScalar.le (AlgScalar.abs (sSub latX lvlX))
      (sMul p.knobs.lqrGateFrac p.syncErrGate)
    && AlgScalar.le (AlgScalar.abs (sSub (AlgScalar.ofNat ref) x))
      (sMul (sAdd (sAdd p.knobs.maxLat p.knobs.lqrClampDur) cfg.capBufDur) cfg.rate)
    && AlgScalar.le swF (sAdd x (AlgScalar.ofNat (levelSwitchCooldown cfg p.knobs)))

private def stepAskedPlayStep (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (ctx : (List (ℕ × ℕ) × ℕ) × ℕ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    (acc : Option (PlayMemory ℝ) × List (ℕ × ℝ)) (k : ℕ) :
    Option (PlayMemory ℝ) × List (ℕ × ℝ) :=
  let ((held, _block), ref, refRead, lvlOld, lvlNew, swF, syncBase, syncSlope) := ctx
  let syncedOut := sAdd syncBase (sMul syncSlope (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate)))
  let tgtOld := sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
  let target := if AlgScalar.lt tgtOld swF then tgtOld
    else sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)
  let res := playSampleStep p.knobs.speedBound p.playout
    (stepAskedPlayGuard cfg p held ref refRead lvlOld lvlNew swF syncedOut)
    target acc.1 k
  res.2.elim (res.1, acc.2) fun x => (res.1, (k, x) :: acc.2)

private def stepAskedPlayLoop (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (ctx : (List (ℕ × ℕ) × ℕ) × ℕ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    (init : Option (PlayMemory ℝ)) (outs : List ℕ) : Option (PlayMemory ℝ) × List (ℕ × ℝ) :=
  outs.foldl (stepAskedPlayStep cfg p ctx) (init, [])

omit [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem measurable_stepAskedPlayStep (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    Measurable fun u : (((List (ℕ × ℕ) × ℕ) × ℕ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
        (Option (PlayMemory ℝ) × List (ℕ × ℝ))) × ℕ =>
      stepAskedPlayStep cfg p u.1.1 u.1.2 u.2 := by
  have : DiscreteMeasurableSpace (List (ℕ × ℕ)) := measurable_list_discrete
  let C := (List (ℕ × ℕ) × ℕ) × ℕ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  let U := (C × (Option (PlayMemory ℝ) × List (ℕ × ℝ))) × ℕ
  have hc : Measurable fun u : U => u.1.1 := measurable_fst.comp measurable_fst
  have hacc : Measurable fun u : U => u.1.2 := measurable_snd.comp measurable_fst
  have hk : Measurable fun u : U => u.2 := measurable_snd
  have hheld : Measurable fun u : U => u.1.1.1.1 := hc.fst.fst
  have href : Measurable fun u : U => u.1.1.2.1 := measurable_fst.comp (measurable_snd.comp hc)
  have hrefF : Measurable fun u : U => (u.1.1.2.1 : ℝ) := measurable_natCast' href
  have hrefR : Measurable fun u : U => u.1.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hc))
  have hlvlOld : Measurable fun u : U => u.1.1.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))
  have hlvlNew : Measurable fun u : U => u.1.1.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp hc))))
  have hswF : Measurable fun u : U => u.1.1.2.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))))
  have hsb : Measurable fun u : U => u.1.1.2.2.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc))))))
  have hss : Measurable fun u : U => u.1.1.2.2.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc))))))
  let soFn : U → ℝ := fun u =>
    sAdd u.1.1.2.2.2.2.2.2.1 (sMul u.1.1.2.2.2.2.2.2.2 (sMul (AlgScalar.ofNat u.2) (sDiv s1 cfg.rate)))
  have hso : Measurable soFn :=
    hsb.add (hss.mul ((measurable_natCast' hk).mul_const (sDiv s1 cfg.rate)))
  let tgtOldFn : U → ℝ := fun u =>
    sAdd (AlgScalar.ofNat u.1.1.2.1) (sMul (sSub (sSub (soFn u) u.1.1.2.2.1) u.1.1.2.2.2.1) cfg.rate)
  have htgtOld : Measurable tgtOldFn :=
    hrefF.add (((hso.sub hrefR).sub hlvlOld).mul_const cfg.rate)
  let tgtNewFn : U → ℝ := fun u =>
    sAdd (AlgScalar.ofNat u.1.1.2.1)
      (sMul (sSub (sSub (soFn u) u.1.1.2.2.1) u.1.1.2.2.2.2.1) cfg.rate)
  have htgtNew : Measurable tgtNewFn :=
    hrefF.add (((hso.sub hrefR).sub hlvlNew).mul_const cfg.rate)
  let tgtFn : U → ℝ := fun u =>
    if AlgScalar.lt (tgtOldFn u) u.1.1.2.2.2.2.2.1 then tgtOldFn u else tgtNewFn u
  have htgt : Measurable tgtFn := measurable_cond' (measurable_sLt htgtOld hswF) htgtOld htgtNew
  let base := fun u : U => stepAskedPlayGuard cfg p u.1.1.1.1 u.1.1.2.1 u.1.1.2.2.1
    u.1.1.2.2.2.1 u.1.1.2.2.2.2.1 u.1.1.2.2.2.2.2.1 (soFn u)
  have hguard : Measurable fun w : U × ℝ => base w.1 w.2 := by
    unfold base stepAskedPlayGuard
    have hcapT : Measurable fun w : U × ℝ =>
        sAdd w.1.1.1.2.2.1 (sMul (sSub w.2 (AlgScalar.ofNat w.1.1.1.2.1)) (sDiv s1 cfg.rate)) :=
      (hrefR.comp measurable_fst).add
        ((measurable_snd.sub (hrefF.comp measurable_fst)).mul_const (sDiv s1 cfg.rate))
    have hlatX : Measurable fun w : U × ℝ =>
        sSub (soFn w.1)
          (sAdd w.1.1.1.2.2.1 (sMul (sSub w.2 (AlgScalar.ofNat w.1.1.1.2.1)) (sDiv s1 cfg.rate))) :=
      (hso.comp measurable_fst).sub hcapT
    have hswFw : Measurable fun w : U × ℝ => w.1.1.1.2.2.2.2.2.1 :=
      hswF.comp measurable_fst
    have hlvlX : Measurable fun w : U × ℝ =>
        if AlgScalar.lt w.2 w.1.1.1.2.2.2.2.2.1 then w.1.1.1.2.2.2.1 else w.1.1.1.2.2.2.2.1 :=
      measurable_cond' (measurable_sLt measurable_snd hswFw)
        (hlvlOld.comp measurable_fst) (hlvlNew.comp measurable_fst)
    exact measurable_bool_and
      (measurable_candPlayableK p.lookahead (hheld.comp measurable_fst) measurable_snd)
      (measurable_bool_and
        (measurable_bool_and
          (measurable_bool_and
            (measurable_bool_and (measurable_sLe (measurable_const (a := s0)) hlatX)
              (measurable_sLe hlatX (measurable_const (a := sAdd p.knobs.maxLat p.knobs.lqrClampDur))))
            (measurable_sLe (hlatX.sub hlvlX).abs
              (measurable_const (a := sMul p.knobs.lqrGateFrac p.syncErrGate))))
          (measurable_sLe ((hrefF.comp measurable_fst).sub measurable_snd).abs
            (measurable_const (a := sMul (sAdd (sAdd p.knobs.maxLat p.knobs.lqrClampDur)
              cfg.capBufDur) cfg.rate))))
        (measurable_sLe hswFw
          (measurable_snd.add_const (AlgScalar.ofNat (levelSwitchCooldown cfg p.knobs)))))
  have hres := measurable_playSampleStep p.knobs.speedBound p.playout
    (guard := base) hguard htgt (measurable_fst.comp hacc) hk
  refine measurable_opt_elim
    ((measurable_fst.comp hres).prodMk (measurable_snd.comp hacc)) ?_ (measurable_snd.comp hres)
  exact (measurable_fst.comp (hres.comp measurable_fst)).prodMk
    (measurable_list_cons ((hk.comp measurable_fst).prodMk measurable_snd)
      (measurable_snd.comp (hacc.comp measurable_fst)))

omit [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem measurable_stepAskedPlayLoop (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    Measurable fun z : ((List (ℕ × ℕ) × ℕ) × ℕ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
        Option (PlayMemory ℝ) × List ℕ =>
      stepAskedPlayLoop cfg p z.1 z.2.1 z.2.2 := by
  have : DiscreteMeasurableSpace (List (ℕ × ℕ)) := measurable_list_discrete
  have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
  let C := (List (ℕ × ℕ) × ℕ) × ℕ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  let Z := C × Option (PlayMemory ℝ) × List ℕ
  let V := (Z × (Option (PlayMemory ℝ) × List (ℕ × ℝ))) × ℕ
  unfold stepAskedPlayLoop
  refine measurable_list_foldl ?_
    ((measurable_fst.comp measurable_snd).prodMk (measurable_const (a := [])))
    (measurable_snd.comp measurable_snd)
  have hmap : Measurable fun v : V => ((v.1.1.1, v.1.2), v.2) :=
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  exact measurable_comp_eq (measurable_stepAskedPlayStep cfg p) hmap fun _ => rfl

omit [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_syncPair (cfg : AlgConfig H R ℝ) (h : H)
    {s : β → AlgState H R ℝ} {orig : β → ℝ} (hs : Measurable s) (ho : Measurable orig) :
    Measurable fun x => stepAskedSyncPair cfg h (s x) (orig x) := by
  unfold stepAskedSyncPair
  by_cases he : h = cfg.sender
  · simp only [he, ↓reduceIte]
    exact ho.prodMk (measurable_const (a := (s1 : ℝ)))
  simp only [he, ↓reduceIte]
  convert measurable_opt_elim (h := fun x (info : AlgSyncInfo R ℝ) =>
    let i := sDiv s1 (sAdd s1 (clampSkewK info.slope))
    (sAdd info.refTime (sMul i (sSub (sSub (orig x) info.off) info.refTime)),i))
    (ho.prodMk (measurable_const (a := (s1 : ℝ)))) ?_
    ((measurable_algState_g1.comp hs).snd.snd.snd.snd.fst) using 1
  · funext x
    change _ = (s x).sync.elim _ _
    cases (s x).sync <;> rfl
  have hoff : Measurable fun q : β × AlgSyncInfo R ℝ => q.2.off :=
    measurable_algSyncInfoEmbed.fst.comp measurable_snd
  have hsl : Measurable fun q : β × AlgSyncInfo R ℝ => clampSkewK q.2.slope :=
    measurable_clampSkewK (measurable_algSyncInfoEmbed.snd.fst.comp measurable_snd)
  have href : Measurable fun q : β × AlgSyncInfo R ℝ => q.2.refTime :=
    measurable_algSyncInfoEmbed.snd.snd.fst.comp measurable_snd
  have hi := (measurable_const (a := (s1 : ℝ))).div ((measurable_const (a := s1)).add hsl)
  exact (href.add (hi.mul (((ho.comp measurable_fst).sub hoff).sub href))).prodMk hi

omit [Countable H] [DiscreteMeasurableSpace H] in
/-- The updated receiver state retains both the origin used in this
callback and the same affine clock correction and capture reference. -/
theorem measurable_delayFields (cfg : AlgConfig H R ℝ) (h : H) (r : Fin R) :
    Measurable fun s : AlgState H R ℝ =>
      (stepAskedSyncPair cfg h s (assocGet s.outOrigin r 0), s.capRef) :=
  (measurable_syncPair cfg h measurable_id
    (measurable_assocGet measurable_algState_g3.snd.snd.fst measurable_const measurable_const)).prodMk
      measurable_algState_g4.fst

omit [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_stepAskedFenceOk (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    {st : β → AlgState H R ℝ} {now : β → ℝ} (hst : Measurable st) (hnow : Measurable now) :
    Measurable fun x => stepAskedFenceOk cfg p h (st x) (now x) := by
  have hg1 := measurable_algState_g1.comp hst
  have hg4 := measurable_algState_g4.comp hst
  let fenFn : β → Bool := fun q =>
    if h = cfg.sender then true
    else (st q).pongFence.elim false fun pf => (st q).capRef.elim false fun cr =>
      (st q).sync.elim false fun info =>
        AlgScalar.le pf.2.2 (now q)
          && AlgScalar.le (sSub (now q) pf.2.2) p.fenceAge
          && AlgScalar.le (sSub pf.2.1 cr.2.1) (sAdd p.knobs.maxLat p.knobs.syncWin)
          && AlgScalar.le (sSub pf.2.1 info.refTime) p.fenceAge
          && AlgScalar.le (sSub info.refTime pf.2.1) p.fenceAge
  have hfen : Measurable fenFn := by
    dsimp only [fenFn]
    by_cases hs : h = cfg.sender
    · simp only [hs, ↓reduceIte]; exact measurable_const
    · simp only [hs, ↓reduceIte]
      refine measurable_opt_elim (measurable_const (a := false)) ?_ hg4.snd.fst
      refine measurable_opt_elim (measurable_const (a := false)) ?_ (hg4.fst.comp measurable_fst)
      refine measurable_opt_elim (measurable_const (a := false)) ?_
        (hg1.snd.snd.snd.snd.fst.comp (measurable_fst.comp measurable_fst))
      have hnow3 : Measurable fun z : ((β × (ℝ × ℝ × ℝ)) × (ℕ × ℝ × ℝ)) × AlgSyncInfo R ℝ =>
          now z.1.1.1 := hnow.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
      have ht4_3 : Measurable fun z : ((β × (ℝ × ℝ × ℝ)) × (ℕ × ℝ × ℝ)) × AlgSyncInfo R ℝ =>
          z.1.1.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_fst.comp measurable_fst)))
      have ht3_3 : Measurable fun z : ((β × (ℝ × ℝ × ℝ)) × (ℕ × ℝ × ℝ)) × AlgSyncInfo R ℝ =>
          z.1.1.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_fst.comp measurable_fst)))
      have href3 : Measurable fun z : ((β × (ℝ × ℝ × ℝ)) × (ℕ × ℝ × ℝ)) × AlgSyncInfo R ℝ =>
          z.1.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
      have hirt3 : Measurable fun z : ((β × (ℝ × ℝ × ℝ)) × (ℕ × ℝ × ℝ)) × AlgSyncInfo R ℝ =>
          z.2.refTime :=
        measurable_algSyncInfoEmbed.snd.snd.fst.comp measurable_snd
      exact measurable_bool_and
        (measurable_bool_and
          (measurable_bool_and
            (measurable_bool_and
              (measurable_sLe ht4_3 hnow3)
              (measurable_sLe (hnow3.sub ht4_3) (measurable_const (a := p.fenceAge))))
            (measurable_sLe (ht3_3.sub href3)
              (measurable_const (a := sAdd p.knobs.maxLat p.knobs.syncWin))))
          (measurable_sLe (ht3_3.sub hirt3)
            (measurable_const (a := p.fenceAge))))
        (measurable_sLe (hirt3.sub ht3_3)
          (measurable_const (a := p.fenceAge)))
  convert hfen using 1
  funext x
  unfold stepAskedFenceOk
  by_cases hh : h = cfg.sender
  · simp only [fenFn,hh,↓reduceIte]
  simp only [fenFn,hh,↓reduceIte]
  cases (st x).pongFence <;> cases (st x).capRef <;> cases (st x).sync <;> rfl

omit [Countable H] [DiscreteMeasurableSpace H] in
/-- Receiver inputs shared by callback eligibility and the actual playback loop. -/
theorem measurable_requestInputs (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    {st : β → AlgState H R ℝ} {now : β → ℝ} (hst : Measurable st) (hnow : Measurable now) :
    Measurable fun x => (syncIsFresh cfg p.knobs h (st x) (now x),
      stepAskedFenceOk cfg p h (st x) (now x), (st x).capRef.isSome, (st x).held) :=
  (measurable_syncIsFresh cfg p.knobs h hst hnow).prodMk
    ((measurable_stepAskedFenceOk cfg p h hst hnow).prodMk
      ((measurable_option_isSome (measurable_algState_g4.comp hst).fst).prodMk
        (measurable_algState_g3.comp hst).snd.snd.snd.snd.snd))

omit [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_stepAsked (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) :
    Measurable fun q : AlgState H R ℝ × ℝ × Fin R × List ℕ × ℝ =>
      stepAsked cfg p h q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have : DiscreteMeasurableSpace (List (ℕ × ℕ)) := measurable_list_discrete
  have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
  let Q := AlgState H R ℝ × ℝ × Fin R × List ℕ × ℝ
  have hst : Measurable fun q : Q => q.1 := measurable_fst
  have hnow : Measurable fun q : Q => q.2.1 := measurable_fst.comp measurable_snd
  have hr : Measurable fun q : Q => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have houts : Measurable fun q : Q => q.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hrep : Measurable fun q : Q => q.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hg1 := measurable_algState_g1.comp hst
  have hg2 := measurable_algState_g2.comp hst
  have hg3 := measurable_algState_g3.comp hst
  have hg4 := measurable_algState_g4.comp hst
  have hg5 := measurable_algState_g5.comp hst
  have hg6 := measurable_algState_g6.comp hst
  let bFn : Q → ℕ := fun q => assocGet q.1.outCount q.2.2.1 0
  have hb : Measurable bFn := measurable_assocGet hg3.snd.fst hr (measurable_const (a := 0))
  let firstFn : Q → ℕ := fun q => q.2.2.2.1.head?.getD 0
  have hfirst : Measurable firstFn :=
    measurable_option_getD (measurable_const (a := 0)) (measurable_list_head?' houts)
  have hlead : Measurable fun q : Q => cfg.speakerLead q.2.2.1 :=
    (Measurable.of_discrete (f := cfg.speakerLead)).comp hr
  have houtD : Measurable fun q : Q => cfg.outBlockDur q.2.2.1 :=
    (Measurable.of_discrete (f := cfg.outBlockDur)).comp hr
  have houtB : Measurable fun q : Q => cfg.outBlock q.2.2.1 :=
    (Measurable.of_discrete (f := cfg.outBlock)).comp hr
  have hsr0 : Measurable fun q : Q =>
      safeOutReport cfg p.knobs q.2.2.1 q.2.1 q.2.2.2.2 := by
    have hsp : Measurable fun q : Q => outClampSpan cfg (2 * p.knobs.devWinHalf + 1) q.2.2.1 :=
      (Measurable.of_discrete (f := fun r => outClampSpan cfg (2 * p.knobs.devWinHalf + 1) r)).comp hr
    have hhi : Measurable fun q : Q =>
        sMul (sMul (physRateBoundK : ℝ) (physRateBoundK : ℝ)) (cfg.speakerLead q.2.2.1) :=
      measurable_const.mul hlead
    have hanc : Measurable fun q : Q =>
        q.2.1 + (sMul (sMul (physRateBoundK : ℝ) (physRateBoundK : ℝ)) (cfg.speakerLead q.2.2.1)
        - outClampSpan cfg (2 * p.knobs.devWinHalf + 1) q.2.2.1) := hnow.add (hhi.sub hsp)
    have htol : Measurable fun q : Q => outClampSpan cfg (2 * p.knobs.devWinHalf + 1) q.2.2.1
        + p.knobs.devClampTol := hsp.add measurable_const
    exact (hanc.sub htol).max ((hanc.add htol).min hrep)
  let srFn : Q → ℝ := fun q =>
    sSub (safeOutReport cfg p.knobs q.2.2.1 q.2.1 q.2.2.2.2)
      (sDiv (sSub (AlgScalar.ofNat (firstFn q)) (AlgScalar.ofNat (bFn q * cfg.outBlock q.2.2.1)))
        cfg.rate)
  have hsr : Measurable srFn :=
    hsr0.sub (((measurable_natCast' hfirst).sub
      (measurable_natCast' ((Measurable.of_discrete (f := fun u : ℕ × ℕ => u.1 * u.2)).comp
        (hb.prodMk houtB)))).div_const cfg.rate)
  let ring0Fn : Q → List (ℕ × ℝ) := fun q => assocGet q.1.outRing q.2.2.1 []
  have hring0 : Measurable ring0Fn := measurable_assocGet hg3.fst hr (measurable_const (a := []))
  let updFn : Q → List (ℕ × ℝ) × ℝ := fun q =>
    updateDevOrigin p.devWin (cfg.outBlockDur q.2.2.1) (bFn q) (srFn q) (ring0Fn q)
  have hupd : Measurable updFn := by
    dsimp only [updFn]; unfold updateDevOrigin
    have hres := hsr.sub ((measurable_natCast' hb).mul houtD)
    have hr1 := measurable_pushBounded (cap := p.devWin) (hb.prodMk hres) hring0
    exact hr1.prodMk (measurable_medianK (measurable_list_map (measurable_snd.comp measurable_snd) hr1))
  let ring1Fn : Q → List (ℕ × ℝ) := fun q => (updFn q).1
  let orig1Fn : Q → ℝ := fun q => (updFn q).2
  have hring1 : Measurable ring1Fn := measurable_fst.comp hupd
  have horig1 : Measurable orig1Fn := measurable_snd.comp hupd
  let frFn : Q → Bool := fun q => syncIsFresh cfg p.knobs h q.1 q.2.1
  have hfr : Measurable frFn := measurable_syncIsFresh cfg p.knobs h hst hnow
  let fenFn : Q → Bool := fun q => stepAskedFenceOk cfg p h q.1 q.2.1
  have hfen : Measurable fenFn := measurable_stepAskedFenceOk cfg p h hst hnow
  let initLFn : Q → Option (PlayMemory ℝ) := fun q => assocGet q.1.lastPlayed q.2.2.1 none
  have hinitL : Measurable initLFn :=
    measurable_assocGet hg5.snd.snd.snd.fst hr (measurable_const (a := none))
  let lvlOldFn : Q → ℝ := fun q =>
    sMax s0 (sMin (assocGet q.1.prevLevels q.2.2.1 s0) p.knobs.maxLat)
  have hlvlOld : Measurable lvlOldFn :=
    (measurable_const (a := (s0 : ℝ))).max
      ((measurable_assocGet hg6.fst hr (measurable_const (a := (s0 : ℝ)))).min
        (measurable_const (a := p.knobs.maxLat)))
  let lvlNewFn : Q → ℝ := fun q =>
    sMax s0 (sMin (assocGet q.1.levels q.2.2.1 s0) p.knobs.maxLat)
  have hlvlNew : Measurable lvlNewFn :=
    (measurable_const (a := (s0 : ℝ))).max
      ((measurable_assocGet hg5.snd.snd.fst hr (measurable_const (a := (s0 : ℝ)))).min
        (measurable_const (a := p.knobs.maxLat)))
  let swFFn : Q → ℝ := fun q => AlgScalar.ofNat q.1.switchFrame
  have hswF : Measurable swFFn := measurable_natCast' hg6.snd
  let spFn : Q → ℝ × ℝ := fun q =>
    if h = cfg.sender then (orig1Fn q, s1)
    else q.1.sync.elim (orig1Fn q, s1) fun info =>
      let s := clampSkewK info.slope
      let inv1s := sDiv s1 (sAdd s1 s)
      (sAdd info.refTime (sMul inv1s (sSub (sSub (orig1Fn q) info.off) info.refTime)), inv1s)
  have hsp : Measurable spFn := by
    convert measurable_syncPair cfg h hst horig1 using 1
    funext q
    dsimp only [spFn, stepAskedSyncPair]
    cases q.1.sync <;> rfl
  let playPairFn : Q → Option (PlayMemory ℝ) × List (ℕ × ℝ) := fun q =>
    if !frFn q || !fenFn q then (initLFn q, ([] : List (ℕ × ℝ)))
    else q.1.capRef.elim (initLFn q, []) fun cr =>
      stepAskedPlayLoop cfg p
        ((q.1.held, cfg.outBlock q.2.2.1), cr.1, cr.2.1, lvlOldFn q, lvlNewFn q, swFFn q, (spFn q).1, (spFn q).2)
        (initLFn q) q.2.2.2.1
  have hplayPair : Measurable playPairFn := by
    refine measurable_cond' (measurable_bool_or (measurable_bool_not hfr) (measurable_bool_not hfen))
      (hinitL.prodMk (measurable_const (a := ([] : List (ℕ × ℝ))))) ?_
    refine measurable_opt_elim (hinitL.prodMk (measurable_const (a := ([] : List (ℕ × ℝ))))) ?_ hg4.fst
    have hq : Measurable fun z : Q × (ℕ × ℝ × ℝ) => z.1 := measurable_fst
    have hcr : Measurable fun z : Q × (ℕ × ℝ × ℝ) => z.2 := measurable_snd
    have hctx : Measurable fun z : Q × (ℕ × ℝ × ℝ) =>
        ((z.1.1.held, cfg.outBlock z.1.2.2.1), z.2.1, z.2.2.1, lvlOldFn z.1, lvlNewFn z.1, swFFn z.1,
          (spFn z.1).1, (spFn z.1).2) :=
      ((hg3.snd.snd.snd.snd.snd.comp hq).prodMk (houtB.comp hq)).prodMk
        ((measurable_fst.comp hcr).prodMk
          ((measurable_fst.comp (measurable_snd.comp hcr)).prodMk
            ((hlvlOld.comp hq).prodMk
              ((hlvlNew.comp hq).prodMk
                ((hswF.comp hq).prodMk (hsp.comp hq))))))
    exact measurable_comp_eq (measurable_stepAskedPlayLoop cfg p)
      (hctx.prodMk ((hinitL.comp hq).prodMk (houts.comp hq))) fun _ => rfl
  have hstOut : Measurable fun q : Q =>
      { q.1 with
        outRing := assocSet q.1.outRing q.2.2.1 (ring1Fn q)
        outCount := assocSet q.1.outCount q.2.2.1 (bFn q + 1)
        outOrigin := assocSet q.1.outOrigin q.2.2.1 (orig1Fn q)
        lastPlayed := assocSet q.1.lastPlayed q.2.2.1 (playPairFn q).1 } :=
    measurable_algState_of_groups hg1 hg2
      ((measurable_assocSet hg3.fst hr hring1).prodMk
        ((measurable_assocSet hg3.snd.fst hr
          ((Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp hb)).prodMk
          ((measurable_assocSet hg3.snd.snd.fst hr horig1).prodMk hg3.snd.snd.snd)))
      hg4
      (hg5.fst.prodMk (hg5.snd.fst.prodMk (hg5.snd.snd.fst.prodMk
        ((measurable_assocSet hg5.snd.snd.snd.fst hr (measurable_fst.comp hplayPair)).prodMk
          hg5.snd.snd.snd.snd))))
      hg6
  convert measurable_algOutcome_mk hstOut (measurable_const (a := [])) (measurable_const (a := []))
    (measurable_list_reverse' (measurable_snd.comp hplayPair)) using 1
  funext ⟨st, now, r, outs, rep⟩
  dsimp only [stepAsked, playPairFn, frFn, fenFn, stepAskedFenceOk, initLFn, lvlOldFn, lvlNewFn, swFFn, spFn,
    ring1Fn, orig1Fn, updFn, srFn, firstFn, bFn, ring0Fn, Function.comp_apply]
  generalize updateDevOrigin p.devWin (cfg.outBlockDur r) (assocGet st.outCount r 0)
      (sSub (safeOutReport cfg p.knobs r now rep)
        (sDiv (sSub (AlgScalar.ofNat (outs.head?.getD 0))
          (AlgScalar.ofNat (assocGet st.outCount r 0 * cfg.outBlock r))) cfg.rate))
      (assocGet st.outRing r []) = uDev
  rcases uDev with ⟨ring1, orig1⟩
  have hOutEq : ∀ a b : Option (PlayMemory ℝ) × List (ℕ × ℝ), a = b →
      (match a with
        | (last1, playsRev) =>
            AlgOutcome.mk
              { st with
                outRing := assocSet st.outRing r ring1
                outCount := assocSet st.outCount r (assocGet st.outCount r 0 + 1)
                outOrigin := assocSet st.outOrigin r orig1
                lastPlayed := assocSet st.lastPlayed r last1 }
              [] [] playsRev.reverse)
      = AlgOutcome.mk
          { st with
            outRing := assocSet st.outRing r ring1
            outCount := assocSet st.outCount r (assocGet st.outCount r 0 + 1)
            outOrigin := assocSet st.outOrigin r orig1
            lastPlayed := assocSet st.lastPlayed r b.1 }
          [] [] b.2.reverse := by
    rintro ⟨_, _⟩ _ rfl; rfl
  refine hOutEq _ _ ?_
  by_cases hs : h = cfg.sender
  · simp only [hs, ↓reduceIte]
    have hfr : syncIsFresh cfg p.knobs cfg.sender st now = true := by
      unfold syncIsFresh; simp
    simp only [hfr, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases st.capRef with
    | none => rfl
    | some cr =>
        rcases cr with ⟨ref, refRead, tgtLat⟩
        unfold stepAskedPlayLoop
        refine congrArg (fun f => outs.foldl f _) ?_
        funext acc k
        unfold stepAskedPlayStep stepAskedPlayGuard
        dsimp only
        generalize playSampleStep p.knobs.speedBound p.playout _ _ acc.1 k = pr
        rcases pr with ⟨nl, p?⟩
        cases p? <;> rfl
  · simp only [hs, ↓reduceIte]
    cases st.pongFence with
    | none => simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
    | some pf =>
        rcases pf with ⟨t1, t3, t4⟩
        cases st.capRef with
        | none => simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
        | some cr =>
            rcases cr with ⟨ref, refRead, tgtLat⟩
            cases hsy : st.sync with
            | none => simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
            | some info =>
                dsimp only [Option.elim]
                refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
                unfold stepAskedPlayLoop
                refine congrArg (fun f => outs.foldl f _) ?_
                funext acc k
                unfold stepAskedPlayStep stepAskedPlayGuard
                dsimp only
                generalize playSampleStep p.knobs.speedBound p.playout _ _ acc.1 k = pr
                rcases pr with ⟨nl, p?⟩
                cases p? <;> rfl

omit [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_receiveAudio (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) :
    Measurable fun q : AlgState H R ℝ × ℝ × ℕ × ℕ × ℝ × ℝ × List ℕ =>
      receiveAudio cfg p h q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
  have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
  let Q := AlgState H R ℝ × ℝ × ℕ × ℕ × ℝ × ℝ × List ℕ
  have hst : Measurable fun q : Q => q.1 := measurable_fst
  have hnow : Measurable fun q : Q => q.2.1 := measurable_fst.comp measurable_snd
  have hseq : Measurable fun q : Q => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hfirst : Measurable fun q : Q => q.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hcapR : Measurable fun q : Q => q.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have htgt : Measurable fun q : Q => q.2.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hbr : Measurable fun q : Q => q.2.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hg1 := measurable_algState_g1.comp hst
  have hg2 := measurable_algState_g2.comp hst
  have hg3 := measurable_algState_g3.comp hst
  have hg4 := measurable_algState_g4.comp hst
  have hg5 := measurable_algState_g5.comp hst
  have hg6 := measurable_algState_g6.comp hst
  let bbFn : Q → List ℕ := fun q => extractBroughtBlocks cfg.capBlock q.2.2.2.2.2.2
  have hbb : Measurable bbFn :=
    (Measurable.of_discrete (f := extractBroughtBlocks cfg.capBlock)).comp hbr
  have hrxMax : Measurable fun q : Q => q.1.rxMax := hg4.snd.snd.fst
  have hmiss : Measurable fun q : Q => q.1.missing := hg4.snd.snd.snd.fst
  let startFn : Q → ℕ := fun q => (q.1.rxMax.map (· + 1)).getD 0
  have hstart : Measurable startFn :=
    (Measurable.of_discrete (f := fun o : Option ℕ => (o.map (· + 1)).getD 0)).comp hrxMax
  let topFn : Q → ℕ := fun q =>
    let mb := (bbFn q).foldl max q.2.2.1
    max mb (q.1.rxMax.getD mb)
  have htop : Measurable topFn :=
    (Measurable.of_discrete (f := fun u : List ℕ × ℕ × Option ℕ =>
      let mb := u.1.foldl max u.2.1; max mb (u.2.2.getD mb))).comp
      (hbb.prodMk (hseq.prodMk hrxMax))
  let newArrFn : Q → List ℕ := fun q =>
    (bbFn q).filter fun s => startFn q ≤ s || q.1.missing.contains s
  have hnewArr : Measurable newArrFn :=
    (Measurable.of_discrete (f := fun u : List ℕ × ℕ × List ℕ =>
      u.1.filter fun s => u.2.1 ≤ s || u.2.2.contains s)).comp
      (hbb.prodMk (hstart.prodMk hmiss))
  let gapsFn : Q → Bool × ℕ × List ℕ := fun q =>
    receiveGaps p.grace (startFn q) (topFn q) q.1.missing (bbFn q)
  have hgaps : Measurable gapsFn :=
    (Measurable.of_discrete (f := fun u : ℕ × ℕ × List ℕ × List ℕ =>
      receiveGaps p.grace u.1 u.2.1 u.2.2.1 u.2.2.2)).comp
      (hstart.prodMk (htop.prodMk (hmiss.prodMk hbb)))
  let expFn : Q → ℕ := fun q => (gapsFn q).2.1
  have hexp : Measurable expFn := hgaps.snd.fst
  let frFn : Q → Bool := fun q => syncIsFresh cfg p.knobs h q.1 q.2.1
  let offFn : Q → ℝ := fun q => offsetFromSender cfg h q.1 q.2.1
  have hfr : Measurable frFn := measurable_syncIsFresh cfg p.knobs h hst hnow
  have hoff : Measurable offFn := measurable_offsetFromSender cfg h hst hnow
  let stats1Fn : Q → List (Fin R × AlgSpeakerStats ℝ) := fun q =>
    if frFn q then
      let sArr := (newArrFn q).foldl (fun acc s =>
        let capReadS := sSub q.2.2.2.2.1
          (sMul (sSub (AlgScalar.ofNat q.2.2.1) (AlgScalar.ofNat s)) cfg.blockDur)
        let netD := sSub (sSub q.2.1 (offFn q)) capReadS
        (cfg.speakersOn h).foldl (fun acc2 r =>
          let rawD := sAdd (sAdd (sAdd netD (cfg.speakerLead r)) (cfg.outBlockDur r))
            (sAdd (sDiv (AlgScalar.ofNat p.lookahead) cfg.rate) p.knobs.delayPad)
          assocSet acc2 r (reportStock cfg p h q.1 r q.2.2.2.1 q.2.2.2.2.1
              (recordDelay p.knobs (assocGet acc2 r (AlgSpeakerStats.empty p.knobs.latGrid)) rawD))) acc)
        q.1.curRoundStats
      if 0 < expFn q then
        (cfg.speakersOn h).foldl (fun acc r =>
          assocSet acc r (recordLosses (assocGet acc r (AlgSpeakerStats.empty p.knobs.latGrid)) (expFn q))) sArr
      else sArr
    else q.1.curRoundStats
  have hstats1 : Measurable stats1Fn := by
    refine measurable_cond' hfr ?_ hg5.fst
    have hsArr : Measurable fun q : Q =>
        (newArrFn q).foldl (fun acc s =>
          let capReadS := sSub q.2.2.2.2.1
            (sMul (sSub (AlgScalar.ofNat q.2.2.1) (AlgScalar.ofNat s)) cfg.blockDur)
          let netD := sSub (sSub q.2.1 (offFn q)) capReadS
          (cfg.speakersOn h).foldl (fun acc2 r =>
            let rawD := sAdd (sAdd (sAdd netD (cfg.speakerLead r)) (cfg.outBlockDur r))
              (sAdd (sDiv (AlgScalar.ofNat p.lookahead) cfg.rate) p.knobs.delayPad)
            assocSet acc2 r (reportStock cfg p h q.1 r q.2.2.2.1 q.2.2.2.2.1
              (recordDelay p.knobs (assocGet acc2 r (AlgSpeakerStats.empty p.knobs.latGrid)) rawD))) acc)
          q.1.curRoundStats := by
      refine measurable_list_foldl ?_ hg5.fst hnewArr
      refine measurable_list_foldl ?_ (measurable_snd.comp measurable_fst) measurable_const
      let Z := (((Q × List (Fin R × AlgSpeakerStats ℝ)) × ℕ) × List (Fin R × AlgSpeakerStats ℝ)) × Fin R
      have hq : Measurable fun z : Z => z.1.1.1.1 :=
        measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
      have hs : Measurable fun z : Z => z.1.1.2 :=
        measurable_snd.comp (measurable_fst.comp measurable_fst)
      have hacc2 : Measurable fun z : Z => z.1.2 := measurable_snd.comp measurable_fst
      have hcur := measurable_assocGet hacc2 measurable_snd
        (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid))
      have hcapRS := (hcapR.comp hq).sub
        (((measurable_natCast' (hseq.comp hq)).sub (measurable_natCast' hs)).mul_const cfg.blockDur)
      have hnetD := ((hnow.comp hq).sub (hoff.comp hq)).sub hcapRS
      have hrawD := ((hnetD.add ((Measurable.of_discrete (f := cfg.speakerLead)).comp measurable_snd)).add
        ((Measurable.of_discrete (f := cfg.outBlockDur)).comp measurable_snd)).add_const
        (sAdd (sDiv (AlgScalar.ofNat p.lookahead) cfg.rate) p.knobs.delayPad)
      exact measurable_assocSet hacc2 measurable_snd (measurable_reportStock cfg p h
        (hst.comp hq) measurable_snd (hfirst.comp hq) (hcapR.comp hq)
        (measurable_recordDelay p.knobs hcur hrawD))
    refine Measurable.ite (measurableSet_lt measurable_const hexp) ?_ hsArr
    refine measurable_list_foldl ?_ hsArr measurable_const
    exact measurable_assocSet (measurable_snd.comp measurable_fst) measurable_snd
      (measurable_recordLosses (measurable_assocGet (measurable_snd.comp measurable_fst)
        measurable_snd (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid)))
        (hexp.comp (measurable_fst.comp measurable_fst)))
  let fencedFn : Q → Bool := fun q =>
    q.1.pongFence.elim false fun pf =>
      AlgScalar.le (sSub q.2.1 pf.2.2) p.knobs.syncWin
        && AlgScalar.le (sSub pf.2.1 q.2.2.2.2.1) (sAdd p.knobs.maxLat p.knobs.syncWin)
  have hfenced : Measurable fencedFn := by
    refine measurable_opt_elim (measurable_const (a := false)) ?_ hg4.snd.fst
    exact measurable_bool_and
      (measurable_sLe ((hnow.comp measurable_fst).sub
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (measurable_const (a := p.knobs.syncWin)))
      (measurable_sLe ((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub
        (hcapR.comp measurable_fst)) (measurable_const (a := sAdd p.knobs.maxLat p.knobs.syncWin)))
  let updRefFn : Q → Bool := fun q => q.1.rxMax.all (· ≤ q.2.2.1) && fencedFn q
  have hupdRef : Measurable updRefFn :=
    measurable_bool_and
      ((Measurable.of_discrete (f := fun u : Option ℕ × ℕ => u.1.all (· ≤ u.2))).comp
        (hrxMax.prodMk hseq))
      hfenced
  let miss1Fn : Q → List ℕ := fun q => (gapsFn q).2.2
  have hmiss1 : Measurable miss1Fn := hgaps.snd.snd
  have hst1 : Measurable fun q : Q =>
      { q.1 with
        rxMax := some (topFn q), missing := miss1Fn q, curRoundStats := stats1Fn q,
        capRef := if updRefFn q then some (q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1) else q.1.capRef } :=
    measurable_algState_of_groups hg1 hg2 hg3
      ((measurable_cond' hupdRef (measurable_some.comp (hfirst.prodMk (hcapR.prodMk htgt))) hg4.fst).prodMk
        (hg4.snd.fst.prodMk ((measurable_some.comp htop).prodMk
          (hmiss1.prodMk hg4.snd.snd.snd.snd))))
      (hstats1.prodMk hg5.snd)
      hg6
  have hnack : Measurable fun q : Q =>
      if (gapsFn q).1 && !(miss1Fn q).isEmpty then
        [(cfg.sender, AlgMsg.feedback (H := H) q.1.epochId (miss1Fn q)
          ((cfg.speakersOn h).map fun r =>
            (r, assocGet (stats1Fn q) r (AlgSpeakerStats.empty p.knobs.latGrid))))]
      else ([] : List (H × AlgMsg H R ℝ)) := by
    refine measurable_cond'
      ((Measurable.of_discrete (f := fun u : Bool × List ℕ => u.1 && !u.2.isEmpty)).comp
        (hgaps.fst.prodMk hmiss1))
      ?_ (measurable_const (a := []))
    refine measurable_list_cons ((measurable_const (a := cfg.sender)).prodMk
      (measurable_algMsg_feedback (H := H) hg4.snd.snd.snd.snd.fst hmiss1
        (measurable_list_map' (measurable_snd.prodMk
          (measurable_assocGet (hstats1.comp measurable_fst) measurable_snd
            (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid))))
          measurable_const))) (measurable_const (a := []))
  convert hst1.prodMk hnack using 1
  funext ⟨st, now, seq, first, capR, tgt, br⟩
  dsimp only [receiveAudio, updRefFn, fencedFn]
  rcases Option.eq_none_or_eq_some st.pongFence with hpf | ⟨⟨t1, t3, t4⟩, hpf⟩ <;>
    simp only [hpf, Option.elim] <;> rfl

private theorem measurable_receiveFeedback (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    Measurable fun q : H × AlgState H R ℝ × ℝ × ℕ × List ℕ × List (Fin R × AlgSpeakerStats ℝ) =>
      receiveFeedback cfg p q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
  let Q := H × AlgState H R ℝ × ℝ × ℕ × List ℕ × List (Fin R × AlgSpeakerStats ℝ)
  have horg : Measurable fun q : Q => q.1 := measurable_fst
  have hst : Measurable fun q : Q => q.2.1 := measurable_fst.comp measurable_snd
  have hnow : Measurable fun q : Q => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hfbEp : Measurable fun q : Q => q.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hmiss : Measurable fun q : Q => q.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hstats : Measurable fun q : Q => q.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hg1 := measurable_algState_g1.comp hst
  have hg2 := measurable_algState_g2.comp hst
  have hg3 := measurable_algState_g3.comp hst
  have hg4 := measurable_algState_g4.comp hst
  have hg5 := measurable_algState_g5.comp hst
  have hg6 := measurable_algState_g6.comp hst
  let nextStatsFn : Q → List (Fin R × AlgSpeakerStats ℝ) := fun q =>
    if (q.2.2.2.1 == q.2.1.epochId) = true then
      q.2.2.2.2.2.foldl (fun acc x =>
        if (assocGet acc x.1 (AlgSpeakerStats.empty p.knobs.latGrid)).total ≤ x.2.total
        then assocSet acc x.1 x.2 else acc) q.2.1.curRoundStats
    else q.2.1.curRoundStats
  have hnextStats : Measurable nextStatsFn := by
    refine measurable_cond'
      ((Measurable.of_discrete (f := fun u : ℕ × ℕ => u.1 == u.2)).comp
        (hfbEp.prodMk hg4.snd.snd.snd.snd.fst))
      ?_ hg5.fst
    refine measurable_list_foldl ?_ hg5.fst hstats
    have hacc : Measurable fun z :
        (Q × List (Fin R × AlgSpeakerStats ℝ)) × (Fin R × AlgSpeakerStats ℝ) => z.1.2 :=
      measurable_snd.comp measurable_fst
    have hcur := measurable_assocGet hacc (measurable_fst.comp measurable_snd)
      (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid))
    have hle := measurableSet_le
      ((comap_measurable algSpeakerStatsEmbed).snd.snd.fst.comp hcur)
      ((comap_measurable algSpeakerStatsEmbed).snd.snd.fst.comp (measurable_snd.comp measurable_snd))
    exact Measurable.ite hle
      (measurable_assocSet hacc (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
      hacc
  let qAllFn : Q → List ℕ := fun q => sortDedupNat q.2.2.2.2.1
  have hqAll : Measurable qAllFn := (Measurable.of_discrete (f := sortDedupNat)).comp hmiss
  let newNacksFn : Q → ℕ := fun q => assocGet q.2.1.dstNacks q.1 0 + (qAllFn q).length
  have hnewNacks : Measurable newNacksFn :=
    (Measurable.of_discrete (f := fun u : ℕ × ℕ => u.1 + u.2)).comp
      ((measurable_assocGet hg5.snd.snd.snd.snd.snd.snd horg (measurable_const (a := 0))).prodMk
        (measurable_list_length hqAll))
  let qEmpFn : Q → Bool := fun q => (qAllFn q).isEmpty
  have hqEmp : Measurable qEmpFn :=
    (Measurable.of_discrete (f := fun l : List ℕ => l.isEmpty)).comp hqAll
  let nextNacksFn : Q → List (H × ℕ) := fun q =>
    if qEmpFn q then q.2.1.dstNacks else assocSet q.2.1.dstNacks q.1 (newNacksFn q)
  have hnextNacks : Measurable nextNacksFn := measurable_cond' hqEmp hg5.snd.snd.snd.snd.snd.snd
    (measurable_assocSet hg5.snd.snd.snd.snd.snd.snd horg hnewNacks)
  let nextFecFn : Q → List (H × ℕ) := fun q =>
    if qEmpFn q then q.2.1.fecPar
    else assocSet q.2.1.fecPar q.1 (max (assocGet q.2.1.fecPar q.1 0)
      (feedbackParity p (newNacksFn q) (qAllFn q)))
  have hnextFec : Measurable nextFecFn := measurable_cond' hqEmp hg5.snd.snd.snd.snd.snd.fst
    (measurable_assocSet hg5.snd.snd.snd.snd.snd.fst horg
      ((Measurable.of_discrete (f := fun u : ℕ × ℕ × List ℕ =>
        max u.1 (feedbackParity p u.2.1 u.2.2))).comp
        ((measurable_assocGet hg5.snd.snd.snd.snd.snd.fst horg (measurable_const (a := 0))).prodMk
          (hnewNacks.prodMk hqAll))))
  let st1Fn : Q → AlgState H R ℝ := fun q =>
    { q.2.1 with curRoundStats := nextStatsFn q, dstNacks := nextNacksFn q, fecPar := nextFecFn q }
  have hst1 : Measurable st1Fn :=
    measurable_algState_of_groups hg1 hg2 hg3 hg4
      (hnextStats.prodMk (hg5.snd.fst.prodMk (hg5.snd.snd.fst.prodMk (hg5.snd.snd.snd.fst.prodMk
        (hg5.snd.snd.snd.snd.fst.prodMk (hnextFec.prodMk hnextNacks))))))
      hg6
  let infoFn : Q → AlgSyncInfo R ℝ := fun q => syncInfoFor p (st1Fn q) q.1 q.2.2.1
  have hinfo : Measurable infoFn := measurable_syncInfoFor p hst1 horg hnow
  let retxLogFn : Q → List (ℝ × ℕ) := fun q => assocGet q.2.1.log (AlgLane.audioRetx, q.1) []
  have hretxLog : Measurable retxLogFn := measurable_assocGet hg1.fst
    ((measurable_const (a := AlgLane.audioRetx)).prodMk horg) (measurable_const (a := []))
  let limit : Q → ℕ := fun q => repairQuota p (repairSlots cfg p q.2.2.1 (retxLogFn q))
  have hlimit : Measurable limit :=
    (Measurable.of_discrete (f := repairQuota p)).comp (measurable_repairSlots cfg p hnow hretxLog)
  let initRFn : Q → List (ℕ × ℝ) := fun q => assocGet q.2.1.lastRetx q.1 []
  have hinitR : Measurable initRFn :=
    measurable_assocGet hg3.snd.snd.snd.snd.fst horg (measurable_const (a := []))
  let pacedFn : Q → Bool := fun q =>
    (initRFn q).all fun x => AlgScalar.le p.knobs.retxPace (sSub q.2.2.1 x.2)
  have hpaced : Measurable pacedFn :=
    measurable_list_all'
      (measurable_sLe (measurable_const (a := p.knobs.retxPace))
        ((hnow.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
      hinitR
  let pairFn : Q → List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) := fun q =>
    if pacedFn q then
      (qAllFn q).foldl (fun (acc : List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) s =>
        if decide (acc.1.length < limit q)
            && !(acc.2.any fun e => e.1 == s && AlgScalar.lt (sSub q.2.2.1 e.2) p.knobs.retxCooldown) then
          (q.2.1.cache.find? fun e =>
              e.1 == s && AlgScalar.le (sSub q.2.2.1 e.2.2.1) p.knobs.maxLat).elim acc fun e =>
            (acc.1 ++ [(q.1, AlgMsg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false (infoFn q),
              e.1 / p.fecK, e.1 % p.fecK)], pushBounded p.cacheCap (s, q.2.2.1) acc.2)
        else acc) ([], initRFn q)
    else ([], initRFn q)
  have hpair : Measurable pairFn := by
    refine measurable_cond' hpaced ?_ ((measurable_const (a := [])).prodMk hinitR)
    refine measurable_list_foldl ?_ ((measurable_const (a := [])).prodMk hinitR) hqAll
    let Z := (Q × (List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ
    have hq : Measurable fun z : Z => z.1.1 := measurable_fst.comp measurable_fst
    have hacc : Measurable fun z : Z => z.1.2 := measurable_snd.comp measurable_fst
    have hs : Measurable fun z : Z => z.2 := measurable_snd
    let coolFn : Z → Bool := fun z =>
      z.1.2.2.any fun e => e.1 == z.2 && AlgScalar.lt (sSub z.1.1.2.2.1 e.2) p.knobs.retxCooldown
    have hcool : Measurable coolFn :=
      measurable_list_any'
        (measurable_bool_and
          ((Measurable.of_discrete (f := fun u : ℕ × ℕ => u.1 == u.2)).comp
            ((measurable_fst.comp measurable_snd).prodMk (hs.comp measurable_fst)))
          (measurable_sLt ((hnow.comp (hq.comp measurable_fst)).sub (measurable_snd.comp measurable_snd))
            (measurable_const (a := p.knobs.retxCooldown))))
        (measurable_snd.comp hacc)
    have hcond : Measurable fun z : Z => decide (z.1.2.1.length < limit z.1.1) && !coolFn z :=
      measurable_bool_and
        ((Measurable.of_discrete (f := fun u : ℕ × ℕ => decide (u.1 < u.2))).comp
          ((measurable_list_length (measurable_fst.comp hacc)).prodMk (hlimit.comp hq)))
        (measurable_bool_not hcool)
    refine measurable_cond' hcond ?_ hacc
    have hfind : Measurable fun z : Z =>
        z.1.1.2.1.cache.find? fun e =>
          e.1 == z.2 && AlgScalar.le (sSub z.1.1.2.2.1 e.2.2.1) p.knobs.maxLat :=
      measurable_list_find?'
        (measurable_bool_and
          ((Measurable.of_discrete (f := fun u : ℕ × ℕ => u.1 == u.2)).comp
            ((measurable_fst.comp measurable_snd).prodMk (hs.comp measurable_fst)))
          (measurable_sLe ((hnow.comp (hq.comp measurable_fst)).sub
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
            (measurable_const (a := p.knobs.maxLat))))
        (hg3.snd.snd.snd.fst.comp hq)
    refine measurable_opt_elim hacc ?_ hfind
    have he1 : Measurable fun u : Z × (ℕ × ℕ × ℝ × ℝ) => u.2.1 := measurable_fst.comp measurable_snd
    have he21 : Measurable fun u : Z × (ℕ × ℕ × ℝ × ℝ) => u.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have he221 : Measurable fun u : Z × (ℕ × ℕ × ℝ × ℝ) => u.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have he222 : Measurable fun u : Z × (ℕ × ℕ × ℝ × ℝ) => u.2.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hmsg := measurable_algMsg_audio (H := H) he1 he21 he221 he222 (measurable_const (a := false))
      (hinfo.comp (hq.comp measurable_fst))
    have hitem := (horg.comp (hq.comp measurable_fst)).prodMk (hmsg.prodMk
      (((Measurable.of_discrete (f := fun n : ℕ => n / p.fecK)).comp he1).prodMk
        ((Measurable.of_discrete (f := fun n : ℕ => n % p.fecK)).comp he1)))
    exact (measurable_list_append (measurable_fst.comp (hacc.comp measurable_fst))
      (measurable_list_cons hitem (measurable_const (a := [])))).prodMk
      (measurable_pushBounded (cap := p.cacheCap)
        ((hs.comp measurable_fst).prodMk (hnow.comp (hq.comp measurable_fst)))
        (measurable_snd.comp (hacc.comp measurable_fst)))
  have hstOut : Measurable fun q : Q =>
      { st1Fn q with lastRetx := assocSet q.2.1.lastRetx q.1 (pairFn q).2 } :=
    measurable_algState_of_groups hg1 hg2
      (hg3.fst.prodMk (hg3.snd.fst.prodMk (hg3.snd.snd.fst.prodMk (hg3.snd.snd.snd.fst.prodMk
        ((measurable_assocSet hg3.snd.snd.snd.snd.fst horg (measurable_snd.comp hpair)).prodMk
          hg3.snd.snd.snd.snd.snd)))))
      hg4
      (hnextStats.prodMk (hg5.snd.fst.prodMk (hg5.snd.snd.fst.prodMk (hg5.snd.snd.snd.fst.prodMk
        (hg5.snd.snd.snd.snd.fst.prodMk (hnextFec.prodMk hnextNacks))))))
      hg6
  convert hstOut.prodMk (measurable_fst.comp hpair) using 1
  funext ⟨org, st, now, ep, ms, stats⟩
  dsimp only [receiveFeedback, pairFn, pacedFn, qAllFn, initRFn, retxLogFn, infoFn, st1Fn,
    nextStatsFn, nextNacksFn, nextFecFn, qEmpFn, newNacksFn, Function.comp_apply]
  have hPairOut' : ∀ (a b : List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)), a = b →
      (match a with
        | (retxList, retxHist) =>
            ({ st1Fn (org, st, now, ep, ms, stats) with
                lastRetx := assocSet st.lastRetx org retxHist }, retxList))
      = ({ st1Fn (org, st, now, ep, ms, stats) with
            lastRetx := assocSet st.lastRetx org b.2 }, b.1) := by
    rintro ⟨_, _⟩ _ rfl; rfl
  dsimp only [st1Fn, nextStatsFn, nextNacksFn, nextFecFn, qEmpFn, qAllFn, newNacksFn] at hPairOut'
  refine hPairOut' _ _ ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  refine congrArg (fun f => (sortDedupNat ms).foldl f _) ?_
  funext acc s
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  cases st.cache.find? _ <;> rfl

private theorem measurable_stepReceived [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) :
    Measurable fun q : AlgState H R ℝ × ℝ × H × AlgMsg H R ℝ × List ℕ × ℝ =>
      stepReceived cfg p h q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  have : DiscreteMeasurableSpace (List (ℕ × ℕ)) := measurable_list_discrete
  have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
  let Q := AlgState H R ℝ × ℝ × H × AlgMsg H R ℝ × List ℕ × ℝ
  unfold stepReceived
  have hst : Measurable fun q : Q => q.1 := measurable_fst
  have hnow : Measurable fun q : Q => q.2.1 := measurable_fst.comp measurable_snd
  have horg : Measurable fun q : Q => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hmsg : Measurable fun q : Q => q.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hbr : Measurable fun q : Q => q.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hstamp : Measurable fun q : Q => q.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hg1 := measurable_algState_g1.comp hst
  have hg2 := measurable_algState_g2.comp hst
  have hg3 := measurable_algState_g3.comp hst
  have hg4 := measurable_algState_g4.comp hst
  have hg5 := measurable_algState_g5.comp hst
  have hg6 := measurable_algState_g6.comp hst
  let st0Fn : Q → AlgState H R ℝ := fun q =>
    { q.1 with held := addHeldFrames cfg.capBlock p.cacheCap q.1.held q.2.2.2.2.1 }
  have hst0 : Measurable st0Fn :=
    measurable_algState_of_groups hg1 hg2
      (hg3.fst.prodMk (hg3.snd.fst.prodMk (hg3.snd.snd.fst.prodMk (hg3.snd.snd.snd.fst.prodMk
        (hg3.snd.snd.snd.snd.fst.prodMk
          ((Measurable.of_discrete (f := fun u : List (ℕ × ℕ) × List ℕ =>
            addHeldFrames cfg.capBlock p.cacheCap u.1 u.2)).comp (hg3.snd.snd.snd.snd.snd.prodMk hbr)))))))
      hg4 hg5 hg6
  have hbr1 : Measurable fun z : Q × ℝ =>
      let pend0 := assocGet z.1.1.pend z.1.2.2.1 none
      let acc := pend0.all fun (x : ℝ × ℝ) => AlgScalar.lt x.1 z.2
      let st1 := if acc then
          { st0Fn z.1 with pend := assocSet (st0Fn z.1).pend z.1.2.2.1 (some (z.2, z.1.2.2.2.2.2)) }
        else st0Fn z.1
      AlgOutcome.mk st1 [] [] [] := by
    have hq : Measurable fun z : Q × ℝ => z.1 := measurable_fst
    have ht1 : Measurable fun z : Q × ℝ => z.2 := measurable_snd
    let pend0Fn : Q × ℝ → Option (ℝ × ℝ) := fun z => assocGet z.1.1.pend z.1.2.2.1 none
    have hpend0 : Measurable pend0Fn :=
      measurable_assocGet (hg5.snd.snd.snd.snd.fst.comp hq) (horg.comp hq)
        (measurable_const (a := none))
    have hacc : Measurable fun z : Q × ℝ => (pend0Fn z).all fun x => AlgScalar.lt x.1 z.2 := by
      rw [show (fun z : Q × ℝ => (pend0Fn z).all fun x => AlgScalar.lt x.1 z.2)
        = fun z => (pend0Fn z).elim true fun x => AlgScalar.lt x.1 z.2 by
          funext z; cases pend0Fn z <;> rfl]
      exact measurable_opt_elim (measurable_const (a := true))
        (measurable_sLt (measurable_fst.comp measurable_snd) (ht1.comp measurable_fst)) hpend0
    have hg1' := measurable_algState_g1.comp (hst0.comp hq)
    have hg2' := measurable_algState_g2.comp (hst0.comp hq)
    have hg3' := measurable_algState_g3.comp (hst0.comp hq)
    have hg4' := measurable_algState_g4.comp (hst0.comp hq)
    have hg5' := measurable_algState_g5.comp (hst0.comp hq)
    have hg6' := measurable_algState_g6.comp (hst0.comp hq)
    have hst1 : Measurable fun z : Q × ℝ =>
        if (pend0Fn z).all fun x => AlgScalar.lt x.1 z.2 then
          { st0Fn z.1 with pend := assocSet (st0Fn z.1).pend z.1.2.2.1 (some (z.2, z.1.2.2.2.2.2)) }
        else st0Fn z.1 :=
      measurable_cond' hacc
        (measurable_algState_of_groups
          (f := fun z : Q × ℝ =>
            { st0Fn z.1 with pend := assocSet (st0Fn z.1).pend z.1.2.2.1 (some (z.2, z.1.2.2.2.2.2)) })
          hg1' hg2' hg3' hg4'
          (hg5'.fst.prodMk (hg5'.snd.fst.prodMk (hg5'.snd.snd.fst.prodMk
            (hg5'.snd.snd.snd.fst.prodMk
              ((measurable_assocSet hg5'.snd.snd.snd.snd.fst (horg.comp hq)
                (measurable_some.comp (ht1.prodMk (hstamp.comp hq)))).prodMk
                hg5'.snd.snd.snd.snd.snd)))))
          hg6')
        (hst0.comp hq)
    exact measurable_algOutcome_mk hst1 (measurable_const (a := [])) (measurable_const (a := []))
      (measurable_const (a := []))
  have hbr2 : Measurable fun z : Q × (ℝ × ℝ × ℝ) =>
      let (ps1, est?) := updatePeerSync p.knobs p.syncSlopeCap z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 z.1.2.2.2.2.2
        (assocGet (st0Fn z.1).peerSync z.1.2.2.1 PeerSyncState.empty)
      let st1 := { st0Fn z.1 with peerSync := assocSet (st0Fn z.1).peerSync z.1.2.2.1 ps1 }
      if h = cfg.sender then
        match est? with
        | some e =>
            let wasKnown := (lookupEdge st1.edges z.1.2.2.1).isSome
            let edges1 := setEdgeEst st1.edges z.1.2.2.1 e
            let updLv := if probeDecision cfg st1.capCount st1.levels edges1 wasKnown then
                updateSenderLevels cfg p st1 edges1 st1.lastTarget
                  (st1.curRoundStats :: st1.roundHist)
              else (st1.prevLevels, st1.levels, st1.switchFrame)
            let st2 := { st1 with edges := edges1, prevLevels := updLv.1
                                  levels := updLv.2.1, switchFrame := updLv.2.2 }
            let syncs := if !wasKnown then
                cfg.remotes.map fun d => (d, AlgMsg.sync (syncInfoFor p st2 d z.1.2.1))
              else [(z.1.2.2.1, AlgMsg.sync (syncInfoFor p st2 z.1.2.2.1 z.1.2.1))]
            AlgOutcome.mk st2 syncs [] []
        | none => AlgOutcome.mk st1 [] [] []
      else
        let st2 := if z.1.2.2.1 = cfg.sender && AlgScalar.le (sSub z.1.2.1 z.2.1)
            p.pongRttCap then
            { st1 with pongFence := some (z.2.1, z.2.2.2, z.1.2.1) }
          else st1
        AlgOutcome.mk st2 [] [] [] := by
    let Z := Q × (ℝ × ℝ × ℝ)
    have hq : Measurable fun z : Z => z.1 := measurable_fst
    have ht1 : Measurable fun z : Z => z.2.1 := measurable_fst.comp measurable_snd
    have ht2 : Measurable fun z : Z => z.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have ht3 : Measurable fun z : Z => z.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hps0 := measurable_assocGet ((measurable_algState_g1.comp (hst0.comp hq)).snd.snd.fst)
      (horg.comp hq) (measurable_const (a := PeerSyncState.empty))
    let updFn : Z → PeerSyncState ℝ × Option (AlgEdgeEst ℝ) := fun z =>
      updatePeerSync p.knobs p.syncSlopeCap z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 z.1.2.2.2.2.2
        (assocGet (st0Fn z.1).peerSync z.1.2.2.1 PeerSyncState.empty)
    have hupd : Measurable updFn :=
      measurable_updatePeerSync p.knobs p.syncSlopeCap (hnow.comp hq) ht1 ht2 ht3 (hstamp.comp hq) hps0
    let st1Fn : Z → AlgState H R ℝ := fun z =>
      { st0Fn z.1 with peerSync := assocSet (st0Fn z.1).peerSync z.1.2.2.1 (updFn z).1 }
    have hg1_0 := measurable_algState_g1.comp (hst0.comp hq)
    have hg2_0 := measurable_algState_g2.comp (hst0.comp hq)
    have hg3_0 := measurable_algState_g3.comp (hst0.comp hq)
    have hg4_0 := measurable_algState_g4.comp (hst0.comp hq)
    have hg5_0 := measurable_algState_g5.comp (hst0.comp hq)
    have hg6_0 := measurable_algState_g6.comp (hst0.comp hq)
    have hst1 : Measurable st1Fn :=
      measurable_algState_of_groups (f := st1Fn)
        (hg1_0.fst.prodMk (hg1_0.snd.fst.prodMk
          ((measurable_assocSet hg1_0.snd.snd.fst (horg.comp hq) (measurable_fst.comp hupd)).prodMk
            hg1_0.snd.snd.snd)))
        hg2_0 hg3_0 hg4_0 hg5_0 hg6_0
    by_cases hs : h = cfg.sender
    · simp only [hs, ↓reduceIte]
      have heq : (fun z : Z =>
          match (updFn z).2 with
          | some e =>
              let wasKnown := (lookupEdge (st1Fn z).edges z.1.2.2.1).isSome
              let edges1 := setEdgeEst (st1Fn z).edges z.1.2.2.1 e
              let updLv := if probeDecision cfg (st1Fn z).capCount (st1Fn z).levels edges1 wasKnown then
                  updateSenderLevels cfg p (st1Fn z) edges1 (st1Fn z).lastTarget
                    ((st1Fn z).curRoundStats :: (st1Fn z).roundHist)
                else ((st1Fn z).prevLevels, (st1Fn z).levels, (st1Fn z).switchFrame)
              let st2 := { st1Fn z with edges := edges1, prevLevels := updLv.1
                                        levels := updLv.2.1, switchFrame := updLv.2.2 }
              let syncs := if !wasKnown then
                  cfg.remotes.map fun d => (d, AlgMsg.sync (syncInfoFor p st2 d z.1.2.1))
                else [(z.1.2.2.1, AlgMsg.sync (syncInfoFor p st2 z.1.2.2.1 z.1.2.1))]
              AlgOutcome.mk st2 syncs [] []
          | none => AlgOutcome.mk (st1Fn z) [] [] [])
        = fun z => (updFn z).2.elim (AlgOutcome.mk (st1Fn z) [] [] []) fun e =>
            let wasKnown := (lookupEdge (st1Fn z).edges z.1.2.2.1).isSome
            let edges1 := setEdgeEst (st1Fn z).edges z.1.2.2.1 e
            let updLv := if probeDecision cfg (st1Fn z).capCount (st1Fn z).levels edges1 wasKnown then
                updateSenderLevels cfg p (st1Fn z) edges1 (st1Fn z).lastTarget
                  ((st1Fn z).curRoundStats :: (st1Fn z).roundHist)
              else ((st1Fn z).prevLevels, (st1Fn z).levels, (st1Fn z).switchFrame)
            let st2 := { st1Fn z with edges := edges1, prevLevels := updLv.1
                                      levels := updLv.2.1, switchFrame := updLv.2.2 }
            let syncs := if !wasKnown then
                cfg.remotes.map fun d => (d, AlgMsg.sync (syncInfoFor p st2 d z.1.2.1))
              else [(z.1.2.2.1, AlgMsg.sync (syncInfoFor p st2 z.1.2.2.1 z.1.2.1))]
            AlgOutcome.mk st2 syncs [] [] := by
        funext z; cases (updFn z).2 <;> rfl
      rw [heq]
      refine measurable_opt_elim
        (measurable_algOutcome_mk hst1 (measurable_const (a := [])) (measurable_const (a := []))
          (measurable_const (a := []))) ?_
        (measurable_snd.comp hupd)
      have hz : Measurable fun u : Z × AlgEdgeEst ℝ => u.1 := measurable_fst
      have he : Measurable fun u : Z × AlgEdgeEst ℝ => u.2 := measurable_snd
      have hg1' := measurable_algState_g1.comp (hst1.comp hz)
      have hg2' := measurable_algState_g2.comp (hst1.comp hz)
      have hg3' := measurable_algState_g3.comp (hst1.comp hz)
      have hg4' := measurable_algState_g4.comp (hst1.comp hz)
      have hg5' := measurable_algState_g5.comp (hst1.comp hz)
      have hg6' := measurable_algState_g6.comp (hst1.comp hz)
      let wkFn : Z × AlgEdgeEst ℝ → Bool := fun u => (lookupEdge (st1Fn u.1).edges u.1.1.2.2.1).isSome
      have hwk : Measurable wkFn :=
        measurable_option_isSome (measurable_lookupEdge hg1'.snd.snd.snd.fst (horg.comp (hq.comp hz)))
      let ed1Fn : Z × AlgEdgeEst ℝ → List (H × AlgEdgeEst ℝ) := fun u =>
        setEdgeEst (st1Fn u.1).edges u.1.1.2.2.1 u.2
      have hed1 : Measurable ed1Fn :=
        measurable_setEdgeEst hg1'.snd.snd.snd.fst (horg.comp (hq.comp hz)) he
      let updLvFn : Z × AlgEdgeEst ℝ → List (Fin R × ℝ) × List (Fin R × ℝ) × ℕ := fun u =>
        if probeDecision cfg (st1Fn u.1).capCount (st1Fn u.1).levels (ed1Fn u) (wkFn u) then
          updateSenderLevels cfg p (st1Fn u.1) (ed1Fn u) (st1Fn u.1).lastTarget
            ((st1Fn u.1).curRoundStats :: (st1Fn u.1).roundHist)
        else ((st1Fn u.1).prevLevels, (st1Fn u.1).levels, (st1Fn u.1).switchFrame)
      have hupdLv : Measurable updLvFn := measurable_cond'
        (measurable_bool_and (measurable_bool_not hwk)
          (measurable_bool_and
            ((Measurable.of_discrete (f := fun n : ℕ => decide (0 < n))).comp hg2'.snd.fst)
            (measurable_bool_and (measurable_levelEmpty hg5'.snd.snd.fst)
              (measurable_speakerEdgesKnown cfg hed1))))
        (measurable_updateSenderLevels cfg p (hst1.comp hz) hed1 hg2'.snd.snd.snd.snd
          (measurable_list_cons hg5'.fst hg5'.snd.fst))
        (hg6'.fst.prodMk (hg5'.snd.snd.fst.prodMk hg6'.snd))
      have hplv1 : Measurable fun u => (updLvFn u).1 := measurable_fst.comp hupdLv
      have hlv1 : Measurable fun u => (updLvFn u).2.1 :=
        measurable_fst.comp (measurable_snd.comp hupdLv)
      have hsw1 : Measurable fun u => (updLvFn u).2.2 :=
        measurable_snd.comp (measurable_snd.comp hupdLv)
      let st2Fn : Z × AlgEdgeEst ℝ → AlgState H R ℝ := fun u =>
        { st1Fn u.1 with edges := ed1Fn u, prevLevels := (updLvFn u).1
                         levels := (updLvFn u).2.1, switchFrame := (updLvFn u).2.2 }
      have hst2 : Measurable st2Fn := measurable_algState_of_groups
        (hg1'.fst.prodMk (hg1'.snd.fst.prodMk (hg1'.snd.snd.fst.prodMk
          (hed1.prodMk hg1'.snd.snd.snd.snd))))
        hg2' hg3' hg4' (hg5'.fst.prodMk (hg5'.snd.fst.prodMk (hlv1.prodMk hg5'.snd.snd.snd)))
        (hplv1.prodMk hsw1)
      have hsyncMap : Measurable fun u : Z × AlgEdgeEst ℝ =>
          cfg.remotes.map fun d => (d, AlgMsg.sync (H := H) (syncInfoFor p (st2Fn u) d u.1.1.2.1)) := by
        refine measurable_list_map' ?_ measurable_const
        exact measurable_snd.prodMk (measurable_algMsg_sync (H := H)
          (measurable_syncInfoFor p (hst2.comp measurable_fst) measurable_snd
            (hnow.comp (hq.comp (hz.comp measurable_fst)))))
      have hsyncs := measurable_cond' (measurable_bool_not hwk) hsyncMap
        (measurable_list_cons ((horg.comp (hq.comp hz)).prodMk
          (measurable_algMsg_sync (H := H) (measurable_syncInfoFor p hst2 (horg.comp (hq.comp hz))
            (hnow.comp (hq.comp hz))))) (measurable_const (a := [])))
      exact measurable_algOutcome_mk hst2 hsyncs (measurable_const (a := []))
        (measurable_const (a := []))
    · simp only [hs, ↓reduceIte]
      have hcond := measurable_bool_and
        ((Measurable.of_discrete (f := fun o : H => decide (o = cfg.sender))).comp (horg.comp hq))
        (measurable_sLe ((hnow.comp hq).sub ht1)
          (measurable_const (a := p.pongRttCap)))
      have hg1' := measurable_algState_g1.comp hst1
      have hg2' := measurable_algState_g2.comp hst1
      have hg3' := measurable_algState_g3.comp hst1
      have hg4' := measurable_algState_g4.comp hst1
      have hg5' := measurable_algState_g5.comp hst1
      have hg6' := measurable_algState_g6.comp hst1
      have hst2 : Measurable fun z : Z =>
          if (decide (z.1.2.2.1 = cfg.sender) &&
              AlgScalar.le (sSub z.1.2.1 z.2.1) p.pongRttCap) = true then
            { st1Fn z with pongFence := some (z.2.1, z.2.2.2, z.1.2.1) }
          else st1Fn z :=
        measurable_cond' hcond
          (measurable_algState_of_groups
            (f := fun z : Z => { st1Fn z with pongFence := some (z.2.1, z.2.2.2, z.1.2.1) })
            hg1' hg2' hg3'
            (hg4'.fst.prodMk ((measurable_some.comp (ht1.prodMk (ht3.prodMk (hnow.comp hq)))).prodMk
              hg4'.snd.snd))
            hg5' hg6')
          hst1
      exact measurable_algOutcome_mk hst2 (measurable_const (a := [])) (measurable_const (a := []))
        (measurable_const (a := []))
  have hbr3 : Measurable fun z : Q × AlgSyncInfo R ℝ =>
      if h = cfg.sender then AlgOutcome.mk (st0Fn z.1) [] [] []
      else AlgOutcome.mk (applySync p.knobs z.1.2.1 (st0Fn z.1) z.2) [] [] [] := by
    by_cases hs : h = cfg.sender
    · simp only [hs, ↓reduceIte]
      exact measurable_algOutcome_mk (hst0.comp measurable_fst) (measurable_const (a := []))
        (measurable_const (a := [])) (measurable_const (a := []))
    · simp only [hs, ↓reduceIte]
      exact measurable_algOutcome_mk
        (measurable_applySync p.knobs (hnow.comp measurable_fst) (hst0.comp measurable_fst)
          measurable_snd)
        (measurable_const (a := [])) (measurable_const (a := [])) (measurable_const (a := []))
  have hbr4 : Measurable fun z : Q × (ℕ × ℕ × ℝ × ℝ × Bool × AlgSyncInfo R ℝ) =>
      if h = cfg.sender || z.1.2.2.1 ≠ cfg.sender then AlgOutcome.mk (st0Fn z.1) [] [] []
      else
        let stS := applySync p.knobs z.1.2.1 (st0Fn z.1) z.2.2.2.2.2.2
        let (st1, nack) := receiveAudio cfg p h stS z.1.2.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
          z.1.2.2.2.2.1
        AlgOutcome.mk st1 nack [] [] := by
    let Z := Q × (ℕ × ℕ × ℝ × ℝ × Bool × AlgSyncInfo R ℝ)
    have hq : Measurable fun z : Z => z.1 := measurable_fst
    have hcond : Measurable fun z : Z =>
        decide (h = cfg.sender) || decide (z.1.2.2.1 ≠ cfg.sender) :=
      measurable_bool_or (measurable_const (a := decide (h = cfg.sender)))
        ((Measurable.of_discrete (f := fun o : H => decide (o ≠ cfg.sender))).comp (horg.comp hq))
    refine measurable_cond' hcond
      (measurable_algOutcome_mk (hst0.comp hq) (measurable_const (a := []))
        (measurable_const (a := [])) (measurable_const (a := []))) ?_
    have hstS := measurable_applySync p.knobs (hnow.comp hq) (hst0.comp hq)
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))))
    have hrx := (measurable_receiveAudio cfg p h).comp
      (hstS.prodMk ((hnow.comp hq).prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
            ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
              measurable_snd)))).prodMk (hbr.comp hq)))))))
    exact measurable_algOutcome_mk (measurable_fst.comp hrx) (measurable_snd.comp hrx)
      (measurable_const (a := [])) (measurable_const (a := []))
  have hbr5 : Measurable fun z : Q × (ℕ × List ℕ × List (Fin R × AlgSpeakerStats ℝ)) =>
      if h = cfg.sender then
        let (st1, retx) := receiveFeedback cfg p z.1.2.2.1 (st0Fn z.1) z.1.2.1 z.2.1 z.2.2.1 z.2.2.2
        AlgOutcome.mk st1 [] retx []
      else AlgOutcome.mk (st0Fn z.1) [] [] [] := by
    by_cases hs : h = cfg.sender
    · simp only [hs, ↓reduceIte]
      have hq : Measurable fun z : Q × (ℕ × List ℕ × List (Fin R × AlgSpeakerStats ℝ)) => z.1 :=
        measurable_fst
      have hfb := (measurable_receiveFeedback cfg p).comp
        ((horg.comp hq).prodMk ((hst0.comp hq).prodMk ((hnow.comp hq).prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
      exact measurable_algOutcome_mk (measurable_fst.comp hfb) (measurable_const (a := []))
        (measurable_snd.comp hfb) (measurable_const (a := []))
    · simp only [hs, ↓reduceIte]
      exact measurable_algOutcome_mk (hst0.comp measurable_fst) (measurable_const (a := []))
        (measurable_const (a := [])) (measurable_const (a := []))
  have hres := measurable_algMsg_elim (γ := AlgOutcome H R ℝ)
    (f1 := fun (q : Q) t1 =>
      let pend0 := assocGet q.1.pend q.2.2.1 none
      let acc := pend0.all fun (x : ℝ × ℝ) => AlgScalar.lt x.1 t1
      let st1 := if acc then
          { st0Fn q with pend := assocSet (st0Fn q).pend q.2.2.1 (some (t1, q.2.2.2.2.2)) }
        else st0Fn q
      AlgOutcome.mk st1 [] [] [])
    (f2 := fun (q : Q) t =>
      let (ps1, est?) := updatePeerSync p.knobs p.syncSlopeCap q.2.1 t.1 t.2.1 t.2.2 q.2.2.2.2.2
        (assocGet (st0Fn q).peerSync q.2.2.1 PeerSyncState.empty)
      let st1 := { st0Fn q with peerSync := assocSet (st0Fn q).peerSync q.2.2.1 ps1 }
      if h = cfg.sender then
        match est? with
        | some e =>
            let wasKnown := (lookupEdge st1.edges q.2.2.1).isSome
            let edges1 := setEdgeEst st1.edges q.2.2.1 e
            let updLv := if probeDecision cfg st1.capCount st1.levels edges1 wasKnown then
                updateSenderLevels cfg p st1 edges1 st1.lastTarget
                  (st1.curRoundStats :: st1.roundHist)
              else (st1.prevLevels, st1.levels, st1.switchFrame)
            let st2 := { st1 with edges := edges1, prevLevels := updLv.1
                                  levels := updLv.2.1, switchFrame := updLv.2.2 }
            let syncs := if !wasKnown then
                cfg.remotes.map fun d => (d, AlgMsg.sync (syncInfoFor p st2 d q.2.1))
              else [(q.2.2.1, AlgMsg.sync (syncInfoFor p st2 q.2.2.1 q.2.1))]
            AlgOutcome.mk st2 syncs [] []
        | none => AlgOutcome.mk st1 [] [] []
      else
        let st2 := if q.2.2.1 = cfg.sender && AlgScalar.le (sSub q.2.1 t.1)
            p.pongRttCap then
            { st1 with pongFence := some (t.1, t.2.2, q.2.1) }
          else st1
        AlgOutcome.mk st2 [] [] [])
    (f3 := fun (q : Q) info =>
      if h = cfg.sender then AlgOutcome.mk (st0Fn q) [] [] []
      else AlgOutcome.mk (applySync p.knobs q.2.1 (st0Fn q) info) [] [] [])
    (f4 := fun (q : Q) x =>
      if h = cfg.sender || q.2.2.1 ≠ cfg.sender then AlgOutcome.mk (st0Fn q) [] [] []
      else
        let stS := applySync p.knobs q.2.1 (st0Fn q) x.2.2.2.2.2
        let (st1, nack) := receiveAudio cfg p h stS q.2.1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 q.2.2.2.2.1
        AlgOutcome.mk st1 nack [] [])
    (f5 := fun (q : Q) x =>
      if h = cfg.sender then
        let (st1, retx) := receiveFeedback cfg p q.2.2.1 (st0Fn q) q.2.1 x.1 x.2.1 x.2.2
        AlgOutcome.mk st1 [] retx []
      else AlgOutcome.mk (st0Fn q) [] [] [])
    hmsg hbr1 hbr2 hbr3 hbr4 hbr5
  convert hres using 1
  funext ⟨st, now, org, msg, br, stamp⟩
  dsimp only [st0Fn]
  cases msg with
  | ping t1 => rfl
  | pong t1 t2 t3 =>
      dsimp only [stepReceived]
      rcases updatePeerSync p.knobs p.syncSlopeCap now t1 t2 t3 stamp
          (assocGet st.peerSync org PeerSyncState.empty) with ⟨ps1, est?⟩
      by_cases hs : h = cfg.sender
      · simp only [hs, ↓reduceIte]; cases est? <;> rfl
      · simp only [hs, ↓reduceIte]
  | sync info => by_cases hs : h = cfg.sender <;> simp only [hs, ↓reduceIte]
  | audio sq fi cr tl fr info => rfl
  | feedback ep ms st_1 => rfl

private theorem measurable_stepTimer [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) :
    Measurable fun q : AlgState H R ℝ × ℝ => stepTimer cfg p h q.1 q.2 := by
  unfold stepTimer
  have hst : Measurable fun q : AlgState H R ℝ × ℝ => q.1 := measurable_fst
  have hnow : Measurable fun q : AlgState H R ℝ × ℝ => q.2 := measurable_snd
  have hg1 := measurable_algState_g1.comp hst
  have hg2 := measurable_algState_g2.comp hst
  have hg3 := measurable_algState_g3.comp hst
  have hg4 := measurable_algState_g4.comp hst
  have hg5 := measurable_algState_g5.comp hst
  have hg6 := measurable_algState_g6.comp hst
  have hpings : Measurable fun q : AlgState H R ℝ × ℝ =>
      (cfg.peers h).map fun d => (d, AlgMsg.ping (H := H) (R := R) q.2) :=
    measurable_list_map' (measurable_snd.prodMk
      (measurable_algMsg_ping (H := H) (R := R) (hnow.comp measurable_fst)))
      measurable_const
  have hpongs : Measurable fun q : AlgState H R ℝ × ℝ =>
      (cfg.peers h).filterMap fun d =>
        (assocGet q.1.pend d none).map fun x => (d, AlgMsg.pong (H := H) (R := R) x.1 x.2 q.2) :=
    measurable_list_filterMap
      (measurable_option_map
        ((measurable_snd.comp measurable_fst).prodMk
          (measurable_algMsg_pong (H := H) (R := R) (measurable_fst.comp measurable_snd)
            (measurable_snd.comp measurable_snd) (hnow.comp (measurable_fst.comp measurable_fst))))
        (measurable_assocGet (hg5.snd.snd.snd.snd.fst.comp measurable_fst) measurable_snd
          (measurable_const (a := none))))
      measurable_const
  by_cases hs : h = cfg.sender
  · simp only [ite_eq_left hs]
    have hrb : Measurable fun q : AlgState H R ℝ × ℝ => q.1.capCount - q.1.epochCap :=
      (Measurable.of_discrete (f := fun u : ℕ × ℕ => u.1 - u.2)).comp
        (hg2.snd.fst.prodMk hg4.snd.snd.snd.snd.snd)
    let rdFn : AlgState H R ℝ × ℝ → Bool := fun q =>
      decide (0 < q.1.capCount - q.1.epochCap)
        && AlgScalar.le p.knobs.ermRoundDur (sMul (AlgScalar.ofNat (q.1.capCount - q.1.epochCap)) cfg.blockDur)
    have hrd : Measurable rdFn := measurable_bool_and
      ((Measurable.of_discrete (f := fun n : ℕ => decide (0 < n))).comp hrb)
      (measurable_sLe (measurable_const (a := p.knobs.ermRoundDur))
        ((measurable_natCast' hrb).mul_const cfg.blockDur))
    let histFn : AlgState H R ℝ × ℝ → List (List (Fin R × AlgSpeakerStats ℝ)) := fun q =>
      if rdFn q then pushBounded (max 1 p.knobs.ermWindow) q.1.curRoundStats q.1.roundHist
      else q.1.roundHist
    have hhist : Measurable histFn := measurable_cond' hrd
      (measurable_pushBounded (cap := max 1 p.knobs.ermWindow) hg5.fst hg5.snd.fst) hg5.snd.fst
    let updLvFn : AlgState H R ℝ × ℝ → List (Fin R × ℝ) × List (Fin R × ℝ) × ℕ := fun q =>
      if rdFn q then updateSenderLevels cfg p q.1 q.1.edges q.1.lastTarget (histFn q)
      else (q.1.prevLevels, q.1.levels, q.1.switchFrame)
    have hupdLv : Measurable updLvFn := measurable_cond' hrd
      (measurable_updateSenderLevels cfg p hst hg1.snd.snd.snd.fst hg2.snd.snd.snd.snd hhist)
      (hg6.fst.prodMk (hg5.snd.snd.fst.prodMk hg6.snd))
    have hplv : Measurable fun q => (updLvFn q).1 := measurable_fst.comp hupdLv
    have hlvls : Measurable fun q => (updLvFn q).2.1 :=
      measurable_fst.comp (measurable_snd.comp hupdLv)
    have hsw : Measurable fun q => (updLvFn q).2.2 :=
      measurable_snd.comp (measurable_snd.comp hupdLv)
    let fecFn : AlgState H R ℝ × ℝ → List (H × ℕ) := fun q =>
      if rdFn q then
        cfg.remotes.map fun d =>
          let n := assocGet q.1.dstNacks d 0
          let cur := assocGet q.1.fecPar d 0
          (d, nextRoundParity p n cur (q.1.capCount - q.1.epochCap))
      else q.1.fecPar
    have hfecMap : Measurable fun q : AlgState H R ℝ × ℝ =>
        cfg.remotes.map fun d =>
          let n := assocGet q.1.dstNacks d 0
          let cur := assocGet q.1.fecPar d 0
          (d, nextRoundParity p n cur (q.1.capCount - q.1.epochCap)) := by
      refine measurable_list_map' ?_ measurable_const
      exact measurable_snd.prodMk
        ((Measurable.of_discrete (f := fun u : (ℕ × ℕ) × ℕ =>
          nextRoundParity p u.1.1 u.1.2 u.2)).comp
          (((measurable_assocGet (hg5.snd.snd.snd.snd.snd.snd.comp measurable_fst) measurable_snd
              (measurable_const (a := 0))).prodMk
            (measurable_assocGet (hg5.snd.snd.snd.snd.snd.fst.comp measurable_fst) measurable_snd
              (measurable_const (a := 0)))).prodMk (hrb.comp measurable_fst)))
    have hfec : Measurable fecFn := measurable_cond' hrd hfecMap hg5.snd.snd.snd.snd.snd.fst
    let st1Fn : AlgState H R ℝ × ℝ → AlgState H R ℝ := fun q =>
      { q.1 with
        epochId := if rdFn q then q.1.epochId + 1 else q.1.epochId
        epochCap := if rdFn q then q.1.capCount else q.1.epochCap
        roundHist := histFn q
        curRoundStats := if rdFn q then [] else q.1.curRoundStats
        prevLevels := (updLvFn q).1
        levels := (updLvFn q).2.1
        switchFrame := (updLvFn q).2.2
        fecPar := fecFn q
        dstNacks := if rdFn q then [] else q.1.dstNacks }
    have hst1 : Measurable st1Fn := measurable_algState_of_groups hg1 hg2 hg3
      (hg4.fst.prodMk (hg4.snd.fst.prodMk (hg4.snd.snd.fst.prodMk (hg4.snd.snd.snd.fst.prodMk
        ((measurable_cond' hrd
            ((Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp hg4.snd.snd.snd.snd.fst)
            hg4.snd.snd.snd.snd.fst).prodMk
          (measurable_cond' hrd hg2.snd.fst hg4.snd.snd.snd.snd.snd))))))
      ((measurable_cond' hrd (measurable_const (a := [])) hg5.fst).prodMk (hhist.prodMk (hlvls.prodMk
        (hg5.snd.snd.snd.fst.prodMk (hg5.snd.snd.snd.snd.fst.prodMk
          (hfec.prodMk (measurable_cond' hrd (measurable_const (a := []))
            hg5.snd.snd.snd.snd.snd.snd)))))))
      (hplv.prodMk hsw)
    have hsyncs : Measurable fun q : AlgState H R ℝ × ℝ =>
        cfg.remotes.map fun d =>
          (d, AlgMsg.sync (H := H) (syncInfoFor p (st1Fn q) d q.2)) := by
      refine measurable_list_map' ?_ measurable_const
      exact measurable_snd.prodMk (measurable_algMsg_sync (H := H)
        (measurable_syncInfoFor p (hst1.comp measurable_fst) measurable_snd
          (hnow.comp measurable_fst)))
    exact measurable_algOutcome_mk hst1
      (measurable_list_append (measurable_list_append hpings hsyncs) hpongs)
      (measurable_const (a := [])) (measurable_const (a := []))
  · simp only [hs, ↓reduceIte]
    have hhas : Measurable fun q : AlgState H R ℝ × ℝ =>
        (cfg.speakersOn h).any fun r =>
          0 < (assocGet q.1.curRoundStats r (AlgSpeakerStats.empty p.knobs.latGrid)).total :=
      measurable_list_any'
        ((Measurable.of_discrete (f := fun n : ℕ => decide (0 < n))).comp
          ((comap_measurable algSpeakerStatsEmbed).snd.snd.fst.comp
            (measurable_assocGet (hg5.fst.comp measurable_fst) measurable_snd
              (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid)))))
        measurable_const
    have hmissEmp : Measurable fun q : AlgState H R ℝ × ℝ => q.1.missing.isEmpty := by
      have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
      exact (Measurable.of_discrete (f := fun l : List ℕ => l.isEmpty)).comp hg4.snd.snd.snd.fst
    have hfbStats : Measurable fun q : AlgState H R ℝ × ℝ =>
        (cfg.speakersOn h).map fun r =>
          (r, assocGet q.1.curRoundStats r (AlgSpeakerStats.empty p.knobs.latGrid)) := by
      refine measurable_list_map' ?_ measurable_const
      exact measurable_snd.prodMk
        (measurable_assocGet (hg5.fst.comp measurable_fst) measurable_snd
          (measurable_const (a := AlgSpeakerStats.empty p.knobs.latGrid)))
    have hfb := measurable_cond' (measurable_bool_and (measurable_bool_not hhas) hmissEmp)
      (measurable_const (a := []))
      (measurable_list_cons ((measurable_const (a := cfg.sender)).prodMk
        (measurable_algMsg_feedback (H := H) hg4.snd.snd.snd.snd.fst hg4.snd.snd.snd.fst
          hfbStats)) (measurable_const (a := [])))
    exact measurable_algOutcome_mk hst (measurable_list_append (measurable_list_append hpings hfb) hpongs)
      (measurable_const (a := [])) (measurable_const (a := []))

omit [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem measurable_laneOfMsg :
    Measurable fun q : AlgMsg H R ℝ × Option (ℕ × ℕ) => laneOfMsg q.1 q.2 := by
  have h0 := measurable_algMsg_elim (γ := AlgLane)
    (m := fun q : AlgMsg H R ℝ × Option (ℕ × ℕ) => q.1)
    (f1 := fun _ _ => AlgLane.ping)
    (f2 := fun _ _ => AlgLane.pong)
    (f3 := fun _ _ => AlgLane.sync)
    (f4 := fun _ x => if x.2.2.2.2.1 then AlgLane.audioFresh else AlgLane.audioRetx)
    (f5 := fun _ _ => AlgLane.feedback)
    measurable_fst
    measurable_const measurable_const measurable_const
    ((Measurable.of_discrete (f := fun b : Bool =>
      if b then AlgLane.audioFresh else AlgLane.audioRetx)).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd))))))
    measurable_const
  convert h0 using 1
  funext ⟨m, c⟩
  cases m with
  | audio _ _ _ _ fr _ => cases fr <;> rfl
  | _ => rfl

private theorem measurable_gateOutbound (p : DerivedParams ℝ) (capBlock : ℕ) :
    Measurable fun q : ℝ × List ((AlgLane × H) × List (ℝ × ℕ))
        × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) =>
      gateOutbound p capBlock q.1 q.2.1 q.2.2 := by
  unfold gateOutbound
  have hnow : Measurable fun q : ℝ × List ((AlgLane × H) × List (ℝ × ℕ))
      × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) => q.1 := measurable_fst
  have hlog : Measurable fun q : ℝ × List ((AlgLane × H) × List (ℝ × ℕ))
      × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) => q.2.1 := measurable_fst.comp measurable_snd
  have hcands : Measurable fun q : ℝ × List ((AlgLane × H) × List (ℝ × ℕ))
      × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) => q.2.2 := measurable_snd.comp measurable_snd
  have hfold : Measurable fun q : ℝ × List ((AlgLane × H) × List (ℝ × ℕ))
      × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) =>
      q.2.2.foldl (fun (acc : List ((AlgLane × H) × List (ℝ × ℕ)) ×
          List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))) c =>
        let ln := laneOfMsg c.2.1 c.2.2
        let (mCap, fCap) := laneBudget p ln
        let fCost := if c.2.2.isSome then capBlock else 0
        let recent := (assocGet acc.1 (ln, c.1) []).filter fun x =>
          AlgScalar.lt (sSub q.1 physRateBoundK) x.1
        let usedF := recent.foldl (fun s x => s + x.2) 0
        if recent.length + 1 ≤ mCap && usedF + fCost ≤ fCap then
          (assocSet acc.1 (ln, c.1) (recent ++ [(q.1, fCost)]), c :: acc.2)
        else acc) (q.2.1, []) := by
    refine measurable_list_foldl ?_ (hlog.prodMk measurable_const) hcands
    let Z := ((ℝ × List ((AlgLane × H) × List (ℝ × ℕ))
        × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
        × (List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))))
        × (H × AlgMsg H R ℝ × Option (ℕ × ℕ))
    have hq : Measurable fun z : Z => z.1.1 := measurable_fst.comp measurable_fst
    have hacc : Measurable fun z : Z => z.1.2 := measurable_snd.comp measurable_fst
    have hc : Measurable fun z : Z => z.2 := measurable_snd
    let lnFn : Z → AlgLane := fun z => laneOfMsg z.2.2.1 z.2.2.2
    have hln : Measurable lnFn := measurable_laneOfMsg.comp (measurable_snd.comp hc)
    have hkey := hln.prodMk (measurable_fst.comp hc)
    have hmCap : Measurable fun z : Z => (laneBudget p (lnFn z)).1 :=
      (Measurable.of_discrete (f := fun l : AlgLane => (laneBudget p l).1)).comp hln
    have hfCap : Measurable fun z : Z => (laneBudget p (lnFn z)).2 :=
      (Measurable.of_discrete (f := fun l : AlgLane => (laneBudget p l).2)).comp hln
    have hfCost : Measurable fun z : Z => if z.2.2.2.isSome then capBlock else 0 :=
      (Measurable.of_discrete (f := fun o : Option (ℕ × ℕ) => if o.isSome then capBlock else 0)).comp
        (measurable_snd.comp (measurable_snd.comp hc))
    have hrec : Measurable fun z : Z =>
        (assocGet z.1.2.1 (lnFn z, z.2.1) []).filter fun x =>
          AlgScalar.lt (sSub z.1.1.1 physRateBoundK) x.1 :=
      measurable_list_filter'
        (measurable_sLt ((hnow.comp (hq.comp measurable_fst)).sub_const physRateBoundK)
          (measurable_fst.comp measurable_snd))
        (measurable_assocGet (measurable_fst.comp hacc) hkey (measurable_const (a := [])))
    have hused : Measurable fun z : Z =>
        ((assocGet z.1.2.1 (lnFn z, z.2.1) []).filter fun x =>
          AlgScalar.lt (sSub z.1.1.1 physRateBoundK) x.1).foldl (fun s x => s + x.2) 0 := by
      refine measurable_list_foldl ?_ (measurable_const (a := 0)) hrec
      exact (Measurable.of_discrete (f := fun u : ℕ × ℕ => u.1 + u.2)).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have hok := measurable_bool_and
      ((Measurable.of_discrete (f := fun u : ℕ × ℕ => decide (u.1 + 1 ≤ u.2))).comp
        ((measurable_list_length hrec).prodMk hmCap))
      ((Measurable.of_discrete (f := fun u : (ℕ × ℕ) × ℕ => decide (u.1.1 + u.1.2 ≤ u.2))).comp
        ((hused.prodMk hfCost).prodMk hfCap))
    exact measurable_cond' hok
      ((measurable_assocSet (measurable_fst.comp hacc) hkey
        (measurable_list_append hrec
          (measurable_list_cons ((hnow.comp hq).prodMk hfCost) (measurable_const (a := []))))).prodMk
        (measurable_list_cons hc (measurable_snd.comp hacc)))
      hacc
  exact (measurable_fst.comp hfold).prodMk (measurable_list_reverse' (measurable_snd.comp hfold))

private def stepHostCombine (tick first : ℝ) (reading : ℝ) (isTimer : Bool) (o : AlgOutcome H R ℝ)
    (g : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))) :
    AlgState H R ℝ × AlgAction H R ℝ :=
  ({ o.state with log := g.1, ticking := true },
    ⟨g.2, if isTimer || !o.state.ticking then [nextTickReading (if isTimer then tick else first) reading] else [], o.plays⟩)

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_stepHostCombine (tick first : ℝ) :
    Measurable fun q : ℝ × Bool × AlgOutcome H R ℝ ×
        (List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))) =>
      stepHostCombine tick first q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := ℝ × Bool × AlgOutcome H R ℝ ×
    (List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
  have hread : Measurable fun q : Q => q.1 := measurable_fst
  have hisT : Measurable fun q : Q => q.2.1 := measurable_fst.comp measurable_snd
  have ho : Measurable fun q : Q => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hg : Measurable fun q : Q => q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have host : Measurable fun q : Q => q.2.2.1.state := (comap_measurable algOutcomeEmbed).fst.comp ho
  have hopl : Measurable fun q : Q => q.2.2.1.plays :=
    (comap_measurable algOutcomeEmbed).snd.snd.snd.comp ho
  have hg1 := measurable_algState_g1.comp host
  have hg2 := measurable_algState_g2.comp host
  have hg3 := measurable_algState_g3.comp host
  have hg4 := measurable_algState_g4.comp host
  have hg5 := measurable_algState_g5.comp host
  have hg6 := measurable_algState_g6.comp host
  have hneed := measurable_bool_or hisT (measurable_bool_not hg1.snd.fst)
  have hstOut : Measurable fun q : Q =>
      { q.2.2.1.state with log := q.2.2.2.1, ticking := true } :=
    measurable_algState_of_groups
      (f := fun q : Q => { q.2.2.1.state with log := q.2.2.2.1, ticking := true })
      ((measurable_fst.comp hg).prodMk ((measurable_const (a := true)).prodMk hg1.snd.snd))
      hg2 hg3 hg4 hg5 hg6
  have hactOut := measurable_algAction_mk (measurable_snd.comp hg)
    (measurable_cond' hneed
      (measurable_list_cons (hread.add (measurable_cond' hisT
        (measurable_const (a := tick)) (measurable_const (a := first)))) (measurable_const (a := [])))
      (measurable_const (a := [])))
    hopl
  exact hstOut.prodMk hactOut

private def stepHostPost (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (reading : ℝ) (isTimer : Bool) (o : AlgOutcome H R ℝ) : AlgState H R ℝ × AlgAction H R ℝ :=
  let audio := if h = cfg.sender then o.audio else []
  let cands : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :=
    audio.map (fun a => (a.1, a.2.1, some a.2.2))
      ++ o.ctrl.map fun c => (c.1, c.2, none)
  stepHostCombine p.tick (initialTick cfg p) reading isTimer o (gateOutbound p cfg.capBlock reading o.state.log cands)

private theorem measurable_stepHostPost (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) :
    Measurable fun q : ℝ × Bool × AlgOutcome H R ℝ => stepHostPost cfg p h q.1 q.2.1 q.2.2 := by
  let Q := ℝ × Bool × AlgOutcome H R ℝ
  have hread : Measurable fun q : Q => q.1 := measurable_fst
  have hisT : Measurable fun q : Q => q.2.1 := measurable_fst.comp measurable_snd
  have ho : Measurable fun q : Q => q.2.2 := measurable_snd.comp measurable_snd
  have host : Measurable fun q : Q => q.2.2.state := (comap_measurable algOutcomeEmbed).fst.comp ho
  have hoct : Measurable fun q : Q => q.2.2.ctrl :=
    (comap_measurable algOutcomeEmbed).snd.fst.comp ho
  have hoau : Measurable fun q : Q => q.2.2.audio :=
    (comap_measurable algOutcomeEmbed).snd.snd.fst.comp ho
  have hlog : Measurable fun q : Q => q.2.2.state.log := (measurable_algState_g1.comp host).fst
  let audioFn : Q → List (H × AlgMsg H R ℝ × ℕ × ℕ) := fun q =>
    if h = cfg.sender then q.2.2.audio else []
  have haudio : Measurable audioFn := by
    dsimp only [audioFn]
    by_cases hs : h = cfg.sender
    · simp only [hs, ↓reduceIte]; exact hoau
    · simp only [hs, ↓reduceIte]; exact measurable_const
  have haudioC : Measurable fun q : Q =>
      (audioFn q).map fun a => (a.1, a.2.1, some a.2.2) := by
    refine measurable_list_map' ?_ haudio
    exact (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_some.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hctrlC : Measurable fun q : Q =>
      q.2.2.ctrl.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ))) := by
    refine measurable_list_map' ?_ hoct
    exact (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk
        (measurable_const (a := (none : Option (ℕ × ℕ)))))
  have hcands : Measurable fun q : Q =>
      (audioFn q).map (fun a => (a.1, a.2.1, some a.2.2))
        ++ q.2.2.ctrl.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ))) :=
    measurable_list_append haudioC hctrlC
  have hgate : Measurable fun q : Q =>
      gateOutbound p cfg.capBlock q.1 q.2.2.state.log
        ((audioFn q).map (fun a => (a.1, a.2.1, some a.2.2))
          ++ q.2.2.ctrl.map fun c => (c.1, c.2, none)) :=
    measurable_comp_eq (measurable_gateOutbound p cfg.capBlock)
      (hread.prodMk (hlog.prodMk hcands)) fun _ => rfl
  exact measurable_comp_eq (measurable_stepHostCombine p.tick (initialTick cfg p))
    (hread.prodMk (hisT.prodMk (ho.prodMk hgate))) fun q => by
      unfold stepHostPost; rfl

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem stepHost_eq_post [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (e : AlgEvent H R ℝ) :
    stepHost cfg p h st e = stepHostPost cfg p h e.reading
      (match e.obs with | .timer => true | _ => false)
      (match e.obs with
        | .handed fs rep => stepHanded cfg p h st e.reading fs rep
        | .asked r outs rep => stepAsked cfg p h st e.reading r outs rep
        | .received o c b st' => stepReceived cfg p h st e.reading o c b st'
        | .timer => stepTimer cfg p h st e.reading) := by
  rcases e with ⟨read, obs⟩
  cases obs <;> (unfold stepHost stepHostPost stepHostCombine; dsimp only)

private theorem measurable_stepHost [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) :
    Measurable fun q : AlgState H R ℝ × AlgEvent H R ℝ => stepHost cfg p h q.1 q.2 := by
  let Q := AlgState H R ℝ × AlgEvent H R ℝ
  have hst : Measurable fun q : Q => q.1 := measurable_fst
  have hev : Measurable fun q : Q => q.2 := measurable_snd
  have hread : Measurable fun q : Q => q.2.reading := (comap_measurable algEventEmbed).fst.comp hev
  have hobs : Measurable fun q : Q => q.2.obs := (comap_measurable algEventEmbed).snd.comp hev
  let oFn : Q → AlgOutcome H R ℝ := fun q =>
    match q.2.obs with
    | .handed fs rep => stepHanded cfg p h q.1 q.2.reading fs rep
    | .asked r outs rep => stepAsked cfg p h q.1 q.2.reading r outs rep
    | .received o c b st => stepReceived cfg p h q.1 q.2.reading o c b st
    | .timer => stepTimer cfg p h q.1 q.2.reading
  have ho : Measurable oFn := by
    have h0 := measurable_algObs_elim (γ := AlgOutcome H R ℝ)
      (f1 := fun (q : Q) x => stepHanded cfg p h q.1 q.2.reading x.1 x.2)
      (f2 := fun (q : Q) x => stepAsked cfg p h q.1 q.2.reading x.1 x.2.1 x.2.2)
      (f3 := fun (q : Q) x => stepReceived cfg p h q.1 q.2.reading x.1 x.2.1 x.2.2.1 x.2.2.2)
      (f4 := fun (q : Q) => stepTimer cfg p h q.1 q.2.reading)
      hobs
      ((measurable_stepHanded cfg p h).comp
        ((hst.comp measurable_fst).prodMk ((hread.comp measurable_fst).prodMk measurable_snd)))
      ((measurable_stepAsked cfg p h).comp
        ((hst.comp measurable_fst).prodMk ((hread.comp measurable_fst).prodMk measurable_snd)))
      ((measurable_stepReceived cfg p h).comp
        ((hst.comp measurable_fst).prodMk ((hread.comp measurable_fst).prodMk measurable_snd)))
      ((measurable_stepTimer cfg p h).comp (hst.prodMk hread))
    convert h0 using 1
  have hisT : Measurable fun q : Q => match q.2.obs with | .timer => true | _ => false := by
    have h0 := measurable_algObs_elim (γ := Bool)
      (f1 := fun (_ : Q) _ => false) (f2 := fun _ _ => false)
      (f3 := fun _ _ => false) (f4 := fun _ => true)
      hobs measurable_const measurable_const measurable_const measurable_const
    convert h0 using 1
    funext q; cases q.2.obs <;> rfl
  exact measurable_comp_eq (measurable_stepHostPost cfg p h) (hread.prodMk (hisT.prodMk ho))
    fun q => stepHost_eq_post cfg p h q.1 q.2

private theorem measurable_runHostStep [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) :
    Measurable (runHostStep cfg p h) := by
  let Z := (AlgState H R ℝ × AlgAction H R ℝ) × AlgEvent H R ℝ
  have hz1 : Measurable fun z : Z => z.1.1 := measurable_fst.comp measurable_fst
  have hz2 : Measurable fun z : Z => z.2 := measurable_snd
  have hstep : Measurable fun z : Z => stepHost cfg p h z.1.1 z.2 :=
    measurable_comp_eq (measurable_stepHost cfg p h) (hz1.prodMk hz2) fun _ => rfl
  exact measurable_comp_eq
    (measurable_list_foldl_id (AlgState.init p.knobs.latGrid, (⟨[], [], []⟩ : AlgAction H R ℝ))
      hstep)
    measurable_id fun _ => rfl

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_toAlgEvent :
    Measurable (toAlgEvent (H := H) (R := R)) := by
  have : DiscreteMeasurableSpace (List ℕ) := measurable_list_discrete
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgEvent, MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.mp ((comap_measurable _).fst.prodMk ?_)
  have hobs : Measurable fun e : Event H R (AlgMsg H R ℝ × CodedSend) => e.observation :=
    (comap_measurable _).snd
  have hemb : Measurable fun e : Event H R (AlgMsg H R ℝ × CodedSend) => obsEmbed e.observation :=
    (comap_measurable obsEmbed).comp hobs
  have hf : Measurable fun u :
      (List (ℕ × ℝ) × ℝ) ⊕ (Fin R × List ℕ × ℝ)
        ⊕ (H × (AlgMsg H R ℝ × CodedSend) × Finset ℕ × ℝ) ⊕ Unit =>
      (Sum.elim (fun a => (Sum.inl a :
          (List (ℕ × ℝ) × ℝ) ⊕ (Fin R × List ℕ × ℝ) ⊕ (H × AlgMsg H R ℝ × List ℕ × ℝ) ⊕ Unit))
        (Sum.elim (fun a => Sum.inr (Sum.inl a))
          (Sum.elim (fun a : H × (AlgMsg H R ℝ × CodedSend) × Finset ℕ × ℝ =>
              Sum.inr (Sum.inr (Sum.inl (a.1, a.2.1.1, a.2.2.1.sort (· ≤ ·), a.2.2.2))))
            (fun _ => Sum.inr (Sum.inr (Sum.inr ()))))) u) :=
    Measurable.sumElim measurable_inl
      (Measurable.sumElim (measurable_inr.comp measurable_inl)
        (Measurable.sumElim
          (measurable_inr.comp (measurable_inr.comp (measurable_inl.comp
            (measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
              (((Measurable.of_discrete (f := fun s : Finset ℕ => s.sort (· ≤ ·))).comp
                (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
                (measurable_snd.comp (measurable_snd.comp measurable_snd))))))))
          measurable_const))
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceAlgObs, MeasurableSpace.comap_comp]
  have hcomp : algObsEmbed ∘ (fun e : Event H R (AlgMsg H R ℝ × CodedSend) => toAlgObs e.observation)
      = (fun u => Sum.elim (fun a => Sum.inl a) (Sum.elim (fun a => Sum.inr (Sum.inl a))
          (Sum.elim (fun a : H × (AlgMsg H R ℝ × CodedSend) × Finset ℕ × ℝ =>
              Sum.inr (Sum.inr (Sum.inl (a.1, a.2.1.1, a.2.2.1.sort (· ≤ ·), a.2.2.2))))
            (fun _ => Sum.inr (Sum.inr (Sum.inr ()))))) u) ∘ (fun e => obsEmbed e.observation) := by
    funext e; cases hobs : e.observation <;> simp [hobs, obsEmbed, algObsEmbed, toAlgObs, Sum.elim]
  exact measurable_iff_comap_le.mp (hcomp ▸ hf.comp hemb)

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_toCodedAction (k : ℕ+) (bs : ℕ) :
    Measurable (AlgAction.toCodedAction (H := H) (R := R) k bs) := by
  rw [measurable_codedAction_iff]
  have hemb : Measurable (algActionEmbed (H := H) (R := R)) := comap_measurable algActionEmbed
  have hs := hemb.fst
  have ht := hemb.snd.fst
  have hpl := hemb.snd.snd
  refine ⟨?_, ht, ?_⟩
  · refine measurable_list_map' ?_ hs
    exact (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((Measurable.of_discrete (f := codedSendOf k bs)).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  · rw [measurable_pi_iff]
    intro idx
    dsimp only [AlgAction.toCodedAction]
    have heq : (fun a : AlgAction H R ℝ => playAt a.plays idx)
        = fun a => (a.plays.find? fun q => decide (q.1 = idx)).map Prod.snd := by
      funext a; unfold playAt; rfl
    rw [heq]
    refine measurable_option_map (measurable_snd.comp measurable_snd) ?_
    exact measurable_list_find?'
      ((Measurable.of_discrete (f := fun n : ℕ => decide (n = idx))).comp
        (measurable_fst.comp measurable_snd)) hpl

end KernelHandlersMeasurable

/-! ## Section 4: Complete `UnifiedCompared` membership theorem for `unifiedTightSolution` -/

section UnifiedTightCompared

variable {H : Type} {R : ℕ}

/-- The host's raw send batch is measurable before transport authorization.
This retains the symbol identifiers used to select a packet ordinal. -/
theorem measurable_tightBatch [WorldPrior ℝ] [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H) :
    Measurable fun v : List (Event H R (AlgMsg H R ℝ × CodedSend)) =>
      (runHostStep cfg tp h (v.map toAlgEvent)).2.sends :=
  (comap_measurable algActionEmbed).fst.comp (measurable_snd.comp
    ((measurable_runHostStep cfg tp h).comp
      (measurable_list_map' (measurable_toAlgEvent.comp measurable_snd) measurable_id)))

/-- Memory retained by the shared host update after processing a local view. -/
theorem measurable_tightState [WorldPrior ℝ] [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H) :
    Measurable fun v : List (Event H R (AlgMsg H R ℝ × CodedSend)) =>
      runTightHost cfg tp h (v.map toAlgEvent) :=
  measurable_fst.comp ((measurable_runHostStep cfg tp h).comp
    (measurable_list_map' (measurable_toAlgEvent.comp measurable_snd) measurable_id))

/-- The transmitted delays and the stored delay of one speaker,
before any receiver has observed this command. -/
theorem measurable_delayCommand [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (r : Fin R) :
    Measurable fun s : AlgState H R ℝ => (s.levels, assocGet s.levels r 0) := by
  have hl : Measurable fun s : AlgState H R ℝ => s.levels :=
    measurable_algState_g5.snd.snd.fst
  exact hl.prodMk (measurable_assocGet hl measurable_const measurable_const)

/-- The three discrete fields that identify a noninitial timer
commitment. No assumptions on the law of the local view are needed. -/
theorem measurable_roundFields [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] :
    Measurable fun s : AlgState H R ℝ => (s.epochCap, s.levels.length, s.switchFrame) :=
  measurable_algState_g4.snd.snd.snd.snd.snd.prodMk
    ((measurable_list_length measurable_algState_g5.snd.snd.fst).prodMk measurable_algState_g6.snd)

/-- The actual command used to price arrivals, including a possible
command change at the current event. -/
theorem measurable_tightGrid [WorldPrior ℝ] [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H) (r : Fin R) :
    Measurable fun v : List (Event H R (AlgMsg H R ℝ × CodedSend)) =>
      gridSnap tp (assocGet (runTightHost cfg tp h (v.map toAlgEvent)).levels r 0) := by
  have hs := measurable_tightState cfg tp h
  have hl := measurable_assocGet (measurable_algState_g5.comp hs).snd.snd.fst
    (measurable_const (a := r)) (measurable_const (a := (0 : ℝ)))
  let g := max 1 tp.knobs.latGrid
  exact (Measurable.of_discrete (f := gridPoint g tp.knobs.maxLat)).comp
    (measurable_gridFloorIdx g tp.knobs.maxLat hl)

/-- **Borel measurability of `unifiedTightSolution`** (`CodedMeasurableSolution`). -/
theorem unifiedTightSolution_codedMeasurable [WorldPrior ℝ] [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) :
    CodedMeasurableSolution (unifiedTightSolution dep lookahead c knobs) := fun h => by
  unfold unifiedTightSolution
  exact (measurable_toCodedAction (DerivedParams.fecKPos
      (tightParamsOfDeployment dep lookahead c knobs))
      (AlgConfig.ofDeployment dep).capBlock).comp
    (measurable_snd.comp ((measurable_runHostStep (AlgConfig.ofDeployment dep)
      (tightParamsOfDeployment dep lookahead c knobs) h).comp
      (measurable_list_map' (measurable_toAlgEvent.comp measurable_snd) measurable_id)))

variable [pop : WorldPrior ℝ] [TimingSupport pop]

/-- **Joint finite-horizon accrued-cost measurability** of `unifiedTightSolution`. -/
theorem unifiedTightSolution_accruedCost_measurable_joint [DecidableEq H] [Countable H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ) :
    Measurable fun q : Time × UnifiedSpace H R =>
      (unifiedWorld dep q.2).accruedCost
        ((unifiedTightSolution dep lookahead c knobs).plays
          (unifiedWorld dep q.2) lookahead) c q.1 := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact measurable_accruedCost_joint_of_world (unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep lookahead c knobs) lookahead c

/-- **Fixed-horizon accrued-cost measurability** of `unifiedTightSolution`. -/
theorem unifiedTightSolution_accruedCost_measurable [DecidableEq H] [Countable H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost
        ((unifiedTightSolution dep lookahead c knobs).plays
          (unifiedWorld dep p) lookahead) c T := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact measurable_accruedCost_of_world (unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep lookahead c knobs) lookahead c T

/-- **Long-run cost measurability** of `unifiedTightSolution` on `UnifiedSpace H R`. -/
theorem unifiedTightSolution_cost_measurable [DecidableEq H] [Countable H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedTightSolution dep lookahead c knobs).cost
        (unifiedWorld dep p) lookahead c := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact measurable_cost_of_world (unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep lookahead c knobs) lookahead c

/-- **Complete unconditional `UnifiedCompared` membership theorem for `unifiedTightSolution`:**
discharges ALL five fields (`measurableCost`, `measurableAccrued`, `withinStep`, `withinBudget`,
`carriesFrames`) polymorphically for arbitrary finite topologies `Deployment H R`, arbitrary
`lookahead`, all five symbolic weights `c : Weights`, and all `knobs : TightKnobs ℝ` with
`0 ≤ knobs.speedBound`! -/
theorem unifiedTightSolution_unifiedCompared [DecidableEq H] [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ}
    (hu0 : 0 ≤ knobs.speedBound) :
    UnifiedCompared dep lookahead c knobs.speedBound (AlgMsg H R ℝ)
      (unifiedTightSolution dep lookahead c knobs) :=
  { measurableCost := unifiedTightSolution_cost_measurable dep lookahead c knobs
    measurableAccrued := fun T =>
      unifiedTightSolution_accruedCost_measurable dep lookahead c knobs T
    withinStep := Filter.Eventually.of_forall fun p =>
      unifiedTightSolution_withinStep dep lookahead c knobs hu0 (unifiedWorld dep p) lookahead
    withinBudget := Filter.Eventually.of_forall fun p =>
      unifiedTightSolution_withinBudget dep lookahead c knobs p lookahead
    carriesFrames := unifiedTightSolution_carriesFrames dep lookahead c knobs }

end UnifiedTightCompared

end Unisono.Solutions.Tight
