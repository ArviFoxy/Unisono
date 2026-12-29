-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Admission
public import Unisono.Bellman.Buffer
public import Unisono.Solutions.Adaptive.UnifiedTightWindowScore
import Unisono.Solutions.Adaptive.UnifiedTightWindowRun

/-!
# Sender delay commitments between capture handovers

Locate the timer in the live run. Price its effective transmitted action
among admissible policies with the same past. Predictions see only the
sender view at that timer. Capture spacing limits their total exposure.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer
open MeasureTheory Filter Finset
open Selection
export Selection (opportunity prefer best_selection wrongSign selection_error)
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive (states_succ_cases handle_views_eq)
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld measurable_codedStates_of_world)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

variable [pop : WorldPrior ℝ] [TimingSupport pop] {H : Type} {R : ℕ}
  [DecidableEq H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "W" => unifiedWorld dep
local notation "Handover" => handoverStep dep la c hk
local notation "sender" => fun p => senderAt dep la c kn ((W) p)

section Counting

omit [TimingSupport pop] in
/-- Only the sender timer can advance epochCap. A positive change
uses at least one handover even for very short configured rounds. -/
private theorem step_epoch (g : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (s : AlgState H R ℝ) (e : AlgEvent H R ℝ) :
    let t := (stepHost g tp g.sender s e).1
    (t.epochCap = s.epochCap ∧ t.epochId = s.epochId) ∨
      e.obs = .timer ∧ s.epochCap < s.capCount ∧ t.epochCap = s.capCount ∧
      tp.knobs.ermRoundDur ≤ ((s.capCount - s.epochCap : ℕ) : ℝ) * g.blockDur ∧
      t.epochId = s.epochId + 1 := by
  obtain ⟨now,ev⟩ := e
  cases ev with
  | asked | handed => exact Or.inl ⟨rfl,rfl⟩
  | received h msg frames stamp =>
    left
    cases msg with
    | ping => dsimp only [stepHost,stepReceived]; split_ifs <;> exact ⟨rfl,rfl⟩
    | pong =>
      dsimp only [stepHost,stepReceived]
      simp only [↓reduceIte]
      split <;> exact ⟨rfl,rfl⟩
    | audio | sync =>
      simp only [stepHost,stepReceived, ↓reduceIte, decide_true, Bool.true_or, and_self]
    | feedback =>
      simp only [stepHost,stepReceived, ↓reduceIte]
      exact ⟨rfl,rfl⟩
  | timer =>
    dsimp only [stepHost,stepTimer]
    simp only [↓reduceIte]
    split_ifs with h
    · right
      obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp h
      have hp : 0 < s.capCount - s.epochCap := of_decide_eq_true hc
      exact ⟨trivial, by omega, rfl, of_decide_eq_true hd,rfl⟩
    · left
      exact ⟨rfl,rfl⟩

private theorem epoch (p : UnifiedSpace H R) (i : ℕ) :
    let s := (sender) p i
    let t := (sender) p (i+1)
    let v := fun j => ((S).states ((W) p) la j).views dep.sender
    (t.epochCap = s.epochCap ∧ t.epochId = s.epochId) ∨
      (∃ x, v (i+1) = v i ++ [⟨x,.timer⟩]) ∧
      s.epochCap < s.capCount ∧ t.epochCap = s.capCount ∧
      kn.ermRoundDur ≤ ((s.capCount - s.epochCap : ℕ) : ℝ) * (cfg).blockDur ∧
      t.epochId = s.epochId + 1 := by
  dsimp only
  obtain ⟨h,obs,hv,_⟩ := states_succ_cases (S) ((W) p) la i
  unfold senderAt tightHostStateAt
  rw [hv]
  by_cases hh : dep.sender = h
  · subst h
    rw [Function.update_self, List.map_append, List.map_singleton, runTightHost_concat]
    let now := (((W) p).clock dep.sender).read ((S).eventTime ((W) p) la i)
    have hs := step_epoch (cfg) (params) ((sender) p i) (toAlgEvent ⟨now,obs⟩)
    rcases hs with hs | ⟨he,hs⟩
    · exact Or.inl hs
    right
    refine ⟨⟨now,?_⟩,hs⟩
    cases obs <;> first | rfl | cases he
  rw [Function.update_of_ne hh]
  exact Or.inl ⟨rfl,rfl⟩

private theorem epoch_mono (p : UnifiedSpace H R) :
    Monotone fun i => ((sender) p i).epochCap := by
  refine monotone_nat_of_le_succ fun i => ?_
  rcases epoch dep la c (kn := kn) p i with ⟨he,_⟩ | ⟨_,hl,he,_⟩
  · exact he.ge
  · exact hl.le.trans he.ge

private theorem capture_mono (p : UnifiedSpace H R) :
    Monotone fun i => ((sender) p i).capCount := by
  refine monotone_nat_of_le_succ fun i => ?_
  dsimp only
  unfold senderAt
  rw [(freshAudioLogInv_run dep la c kn p la i).1,
    (freshAudioLogInv_run dep la c kn p la (i+1)).1]
  rcases handedNext_succ (S) ((W) p) la i with h | ⟨_,h⟩
  · exact h.ge
  · exact (Nat.le_succ _).trans h.ge

variable [Fintype H]

private theorem capture_at (p : UnifiedSpace H R) (b : ℕ) :
    ((sender) p ((Handover) p b)).capCount = b :=
  (freshAudioLogInv_run dep la c kn p la _).1.trans
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).1

/-- The next handover is a sentinel. It produces no timer observation. -/
def atCut (b : ℕ) (p : UnifiedSpace H R) (i : ℕ) : Prop :=
  i = (Handover) p (b+1) ∨
    (Handover) p b < i ∧ i < (Handover) p (b+1) ∧
    timerCommitted ((sender) p i) ((sender) p (i+1))

theorem exists_cut (b : ℕ) (p : UnifiedSpace H R) : ∃ i, atCut dep la c hk b p i :=
  ⟨_,Or.inl rfl⟩

def cut (b : ℕ) (p : UnifiedSpace H R) := Nat.find (exists_cut dep la c hk b p)

def active (b : ℕ) (p : UnifiedSpace H R) : Prop :=
  cut dep la c hk b p < (Handover) p (b+1)

local notation "J" => cut dep la c hk

theorem cut_mem (b : ℕ) (p : UnifiedSpace H R) :
    (Handover) p b < (J) b p ∧ (J) b p ≤ (Handover) p (b+1) := by
  rcases Nat.find_spec (exists_cut dep la c hk b p) with he | ⟨h₁,h₂,_⟩
  · exact ⟨(handover_strict dep la c hk p (Nat.lt_succ_self b)).trans_eq he.symm, he.le⟩
  · exact ⟨h₁,h₂.le⟩

theorem cut_committed {b : ℕ} {p : UnifiedSpace H R} (ha : active dep la c hk b p) :
    timerCommitted ((sender) p ((J) b p)) ((sender) p ((J) b p + 1)) := by
  rcases Nat.find_spec (exists_cut dep la c hk b p) with he | ⟨_,_,hc⟩
  · exact (ne_of_lt ha he).elim
  · exact hc

omit [Fintype H] [DecidableEq H] pop in
private theorem cap_rise {s t : AlgState H R ℝ} (h : timerCommitted s t) :
    s.epochCap < t.epochCap :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- In the open interval between two handovers the capture counter
is fixed. The first rollover uses all of it. No second one can occur. -/
theorem cut_unique {b i : ℕ} {p : UnifiedSpace H R}
    (hl : (Handover) p b < i) (hu : i < (Handover) p (b+1))
    (hc : timerCommitted ((sender) p i) ((sender) p (i+1))) :
    (J) b p = i := by
  have hle : (J) b p ≤ i := Nat.find_min' (exists_cut dep la c hk b p) (Or.inr ⟨hl,hu,hc⟩)
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  have hr := cap_rise (cut_committed dep la c hk (b := b) (p := p) (hlt.trans hu))
  rcases epoch dep la c (kn := kn) p ((J) b p) with ⟨h,_⟩ | ⟨_,_,he,_⟩
  · exact hr.ne h.symm
  have hcap : ((sender) p ((Handover) p b + 1)).capCount = b+1 :=
    (freshAudioLogInv_run dep la c kn p la _).1.trans (handover_facts dep la c hk p b).2.1
  have lo := (capture_mono dep la c (kn := kn) p (cut_mem dep la c hk b p).1).trans
    (he.ge.trans (epoch_mono dep la c (kn := kn) p hlt))
  have hi := (capture_mono dep la c (kn := kn) p hu.le).trans
    (capture_at dep la c hk p (b+1)).le
  rcases epoch dep la c (kn := kn) p i with ⟨h,_⟩ | ⟨_,hh,_⟩
  · exact (cap_rise hc).ne h.symm
  exact hh.not_ge (hi.trans (hcap.ge.trans lo))

private def elapsed (s : AlgState H R ℝ) : ℝ :=
  (min s.epochCap s.capCount : ℕ) * (cfg).blockDur

omit [Fintype H] [DecidableEq H] pop in
private theorem block_nonneg : 0 ≤ (cfg).blockDur :=
  div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le

omit [Fintype H] in
private theorem elapsed_mono (p : UnifiedSpace H R) :
    Monotone fun i => elapsed dep ((sender) p i) := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (min_le_min (epoch_mono dep la c (kn := kn) p h)
      (capture_mono dep la c (kn := kn) p h))) (block_nonneg dep)

private theorem elapsed_step (b : ℕ) (p : UnifiedSpace H R) :
    let f := fun j => elapsed dep ((sender) p ((Handover) p j))
    (if active dep la c hk b p then kn.ermRoundDur else 0) ≤ f (b+1) - f b := by
  intro f
  have hm := elapsed_mono dep la c (kn := kn) p
  split
  next ha =>
    have hc := cap_rise (cut_committed dep la c hk ha)
    have hj : (J) b p + 1 ≤ (Handover) p (b+1) := ha
    refine le_trans ?_ (sub_le_sub (hm hj) (hm (cut_mem dep la c hk b p).1.le))
    rcases epoch dep la c (kn := kn) p ((J) b p) with ⟨he,_⟩ | ⟨_,hl,he,hd,_⟩
    · exact (hc.ne he.symm).elim
    refine le_trans hd (le_of_eq ?_)
    dsimp only [elapsed]
    rw [he, min_eq_left (capture_mono dep la c (kn := kn) p (Nat.le_succ _)),
      min_eq_left hl.le, Nat.cast_sub hl.le, sub_mul]
  exact sub_nonneg.mpr (hm (handover_strict dep la c hk p (Nat.lt_succ_self b)).le)

/-- Total exposure across the first B handovers is limited by actual
captured audio. A dropped block still consumes one capture interval. -/
theorem active_time (p : UnifiedSpace H R) (B : ℕ) :
    (∑ b ∈ range B, if active dep la c hk b p then kn.ermRoundDur else 0) ≤
      B * (cfg).blockDur := by
  let f := fun j => elapsed dep ((sender) p ((Handover) p j))
  refine (sum_le_sum (s := range B) fun b _ => elapsed_step dep la c hk b p).trans ?_
  change ∑ b ∈ range B, (f (b+1) - f b) ≤ _
  rw [sum_range_sub]
  refine (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (block_nonneg dep))).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((min_le_right ..).trans (capture_at dep la c hk p B).le)) (block_nonneg dep)

/-- A numbered epoch can be selected at most once, even though the
corresponding handover depends on the realized trajectory. -/
theorem epochId_strict (p : UnifiedSpace H R) {b d : ℕ} (h : b < d)
    (hd : active dep la c hk d p) :
    ((sender) p ((J) b p + 1)).epochId < ((sender) p ((J) d p + 1)).epochId := by
  have mono : Monotone fun i => ((sender) p i).epochId := by
    refine monotone_nat_of_le_succ fun i => ?_
    rcases epoch dep la c (kn := kn) p i with ⟨_,he⟩ | ⟨_,_,_,_,he⟩
    · exact he.ge
    exact (Nat.le_succ _).trans he.ge
  have hj : (J) b p < (J) d p :=
    lt_of_le_of_lt (((cut_mem dep la c hk b p).2).trans
      ((handover_strict dep la c hk p).monotone h)) (cut_mem dep la c hk d p).1
  refine lt_of_le_of_lt (mono (Nat.succ_le_of_lt hj)) ?_
  rcases epoch dep la c (kn := kn) p ((J) d p) with ⟨he,_⟩ | ⟨_,_,_,_,he⟩
  · exact ((cap_rise (cut_committed dep la c hk hd)).ne he.symm).elim
  exact (Nat.lt_succ_self _).trans_eq he.symm

end Counting

variable [Fintype H]
local notation "J" => cut dep la c hk
def senderViews (p : UnifiedSpace H R) (j : ℕ) := ((S).states ((W) p) la j).views dep.sender
local notation "sviews" => senderViews dep la c (kn := kn)

section Observation

private theorem measurable_views [MeasurableSpace H] [DiscreteMeasurableSpace H] (i : ℕ) :
    Measurable fun p => (sviews) p i :=
  (measurable_pi_apply _).comp ((comap_measurable _).fst.comp
    (measurable_codedState_toState.comp
      (measurable_codedStates_of_world (unifiedWorld_measurableWorld dep)
        (unifiedTightSolution_codedMeasurable dep la c kn) la i)))

private theorem measurable_committed (i : ℕ) :
    MeasurableSet {p | timerCommitted ((sender) p i) ((sender) p (i+1))} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let fields := fun s : AlgState H R ℝ => (s.epochCap,s.levels.length,s.switchFrame)
  have hf (j : ℕ) : Measurable fun p => fields ((sender) p j) :=
    measurable_roundFields.comp ((measurable_tightState (cfg) (params) dep.sender).comp
      (measurable_views dep la c (kn := kn) j))
  let ok := fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
    q.1.1 < q.2.1 ∧ q.1.2.1 ≠ 0 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ q.1.2.2
  have he (s t : AlgState H R ℝ) : timerCommitted s t ↔ ok (fields s, fields t) := by
    cases hs : s.levels <;> cases ht : t.levels <;>
      simp [timerCommitted, committed, hs, ht, ok, fields]
  simp_rw [he]
  exact ((hf i).prodMk (hf (i+1))) (Set.to_countable {q | ok q}).measurableSet

theorem measurable_cut (b : ℕ) : Measurable ((J) b) := by
  refine measurable_find (p := fun p i => atCut dep la c hk b p i) (exists_cut dep la c hk b) ?_
  intro i
  have h := measurable_handoverStep dep la c hk
  exact (measurableSet_eq_fun measurable_const (h (b+1))).union
    ((measurableSet_lt (h b) measurable_const).inter
      ((measurableSet_lt measurable_const (h (b+1))).inter
        (measurable_committed dep la c (kn := kn) i)))

theorem measurable_active (b : ℕ) :
    MeasurableSet {p | active dep la c hk b p} :=
  measurableSet_lt (measurable_cut dep la c hk b) (measurable_handoverStep dep la c hk (b+1))

/-- The common local observation stops with the incoming timer.
An empty pair stands for no commitment. The observation omits the
interval number, event ordinal and true time. -/
def view (b : ℕ) (p : UnifiedSpace H R) :=
  if active dep la c hk b p then ((sviews) p ((J) b p), (sviews) p ((J) b p + 1))
  else ([],[])

omit [Fintype H] [DecidableEq H] pop in
private theorem measurable_sample {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℕ → β} {j : α → ℕ} (hf : ∀ i, Measurable fun x => f x i)
    (hj : Measurable j) :
    Measurable fun x => (f x (j x), f x (j x + 1)) := by
  have hv : Measurable (Function.uncurry f) := measurable_from_prod_countable_left hf
  exact (hv.comp (measurable_id.prodMk hj)).prodMk
    (hv.comp (measurable_id.prodMk (hj.add_const 1)))

theorem measurable_view [MeasurableSpace H] [DiscreteMeasurableSpace H] (b : ℕ) :
    Measurable (view dep la c hk b) :=
  Measurable.ite (measurable_active dep la c hk b)
    (measurable_sample (f := sviews) (measurable_views dep la c (kn := kn))
      (measurable_cut dep la c hk b)) measurable_const

theorem view_timer {b : ℕ} {p : UnifiedSpace H R} (h : active dep la c hk b p) :
    let v := view dep la c hk b p
    ∃ x, v.2 = v.1 ++ [⟨x,.timer⟩] := by
  dsimp only [view,senderViews]
  rw [ite_eq_left h]
  rcases epoch dep la c (kn := kn) p ((J) b p) with ⟨he,_⟩ | ⟨hv,_⟩
  · exact ((cap_rise (cut_committed dep la c hk h)).ne he.symm).elim
  exact hv

end Observation

section Prescriptions

local notation "livePolicy" => live dep la c hk
local notation "timerView" => view dep la c hk
local notation "hostView" => List (Event H R (AlgMsg H R ℝ × CodedSend))

/-- The second command sent by the native one-decision replay. It
keeps the fractional drain limit and the gated packet schedule. -/
def alternative (v : (hostView) × (hostView)) : CodedAction H (AlgMsg H R ℝ) :=
  let s := runTightHost (cfg) (params) dep.sender (v.1.map toAlgEvent)
  let (t,a) := runHostStep (cfg) (params) dep.sender (v.2.map toAlgEvent)
  let proposed := timerProposal (cfg) (params) s t
  AlgAction.toCodedAction (DerivedParams.fecKPos (params)) (cfg).capBlock
    (useTimerProposal proposed t a).2

def retained (v : (hostView) × (hostView)) :=
  let read := fun w : (hostView) => runTightHost (cfg) (params) dep.sender (w.map toAlgEvent)
  (read v.1, read v.2)

def prediction (u : AlgState H R ℝ × AlgState H R ℝ) : ℝ :=
  timerGain (cfg) (params) u.1 u.2 (timerProposal (cfg) (params) u.1 u.2)

/-- All prior decisions in the interval are fixed. In the absence
of a commitment this reaches the next handover. -/
def prior (b : ℕ) (τ : Policy dep la c kn) : Prop :=
  afterAction dep la c hk b (livePolicy) τ ∧
    ∀ p j, j ≤ (J) b p → τ.val.states ((W) p) la j = (S).states ((W) p) la j

def sameStep (b : ℕ) (τ : Policy dep la c kn) (p : UnifiedSpace H R) : Prop :=
  τ.val.states ((W) p) la ((J) b p + 1) = (S).states ((W) p) la ((J) b p + 1)

/-- Compare effective actions. A change to a field ignored by the
transport cannot rule out an otherwise identical continuation. -/
def fixed (b : ℕ) (τ : Policy dep la c kn) : Prop :=
  prior dep la c hk b τ ∧ ∀ p, active dep la c hk b p → sameStep dep la c hk b τ p

/-- No pasting of distributed solutions on a hidden event. Each
candidate remains an admissible policy on all inputs. -/
def menu (b : ℕ) (τ : Policy dep la c kn) : Prop :=
  prior dep la c hk b τ ∧ ∀ p, active dep la c hk b p →
    sameStep dep la c hk b τ p ∨
      τ.val dep.sender ((timerView) b p).2 =
        alternative dep la c (kn := kn) ((timerView) b p)

theorem before_fixed (b : ℕ) {τ : Policy dep la c kn}
    (h : before dep la c hk (b+1) τ) : fixed dep la c hk b τ :=
  ⟨⟨next_after dep la c hk b h, fun p _ hj =>
    h.1 p _ (hj.trans (cut_mem dep la c hk b p).2)⟩, fun p ha => h.1 p _ ha⟩

theorem fixed_menu (b : ℕ) {τ : Policy dep la c kn}
    (h : fixed dep la c hk b τ) : menu dep la c hk b τ :=
  ⟨h.1, fun p ha => Or.inl (h.2 p ha)⟩

omit [Fintype H] pop in
private theorem views_step (σ τ : CodedSolution H R (AlgMsg H R ℝ))
    (s : CodedState H R (AlgMsg H R ℝ)) (w : World H R) :
    (s.step σ w la).views = (s.step τ w la).views := by
  unfold CodedState.step
  cases he : earliest (s.toState.key w) s.toState.due with
  | none => rfl
  | some e =>
    cases e with
    | handed | asked => simp only [handle_views_eq]
    | arrival i | timer i =>
      dsimp only
      split
      · simp only [handle_views_eq]
      · rfl

/-- The common local observation is not a counterfactual clock or
a later handover. The event joins the view before the policy acts. -/
theorem common (b : ℕ) {τ : Policy dep la c kn} (h : prior dep la c hk b τ)
    {p : UnifiedSpace H R} (ha : active dep la c hk b p) :
    let v := fun j => (τ.val.states ((W) p) la j).views dep.sender
    (v ((J) b p), v ((J) b p + 1)) = (timerView) b p := by
  dsimp only [view,senderViews]
  rw [ite_eq_left ha, CodedSolution.states, h.2 p _ le_rfl, CodedSolution.states,
    views_step _ (S)]

theorem retained_eq (b : ℕ) {p : UnifiedSpace H R} (h : active dep la c hk b p) :
    retained dep la c (kn := kn) ((timerView) b p) =
      ((sender) p ((J) b p), (sender) p ((J) b p + 1)) := by
  rw [view,ite_eq_left h]
  rfl

/-- The actual step and the proposal use the same pre-state, clock
reading, feedback, and gate. The comparator may reoptimize later. -/
theorem actions (b : ℕ) {p : UnifiedSpace H R} (h : active dep la c hk b p) :
    let v := (timerView) b p
    let s := (sender) p ((J) b p)
    let enc := AlgAction.toCodedAction (DerivedParams.fecKPos (params)) (cfg).capBlock
    ∃ x, let a := stepHost (cfg) (params) dep.sender s ⟨x,.timer⟩
         let y := timerProposal (cfg) (params) s a.1
         (S) dep.sender v.2 = enc a.2 ∧
         alternative dep la c (kn := kn) v = enc (useTimerProposal y a.1 a.2).2 ∧
         prediction dep la c (kn := kn) (retained dep la c (kn := kn) v) =
            timerGain (cfg) (params) s a.1 y := by
  obtain ⟨x,hx⟩ := view_timer dep la c hk h
  refine ⟨x,?_⟩
  simp only [view,h,↓reduceIte,senderViews] at hx ⊢
  simp only [alternative, prediction, retained, hx, unifiedTightSolution_append, List.map_append,
    List.map_singleton, runTightHost_concat, runHostStep, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  exact ⟨rfl,rfl,rfl⟩

end Prescriptions

section Filtering
variable (b : ℕ) (L : ℝ≥0) (n : ℕ)

/-- The information just before issuance, including the local clock
reading at the timer, without future reports. -/
@[instance_reducible] def history : MeasurableSpace (UnifiedSpace H R) :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (view dep la c hk b) inferInstance

theorem history_le :
    history dep la c hk b ≤ inferInstanceAs (MeasurableSpace (UnifiedSpace H R)) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (measurable_view dep la c hk b).comap_le

/-- The two bounded states used in the forecast. Both are computed
at this event, before any effects of the outgoing packets are known. -/
@[instance_reducible] def memory : MeasurableSpace (UnifiedSpace H R) :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (retained dep la c (kn := kn) ∘ view dep la c hk b) inferInstance

theorem memory_le : memory dep la c hk b ≤ history dep la c hk b := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hr := measurable_tightState (cfg) (params) dep.sender
  have he : Measurable (retained dep la c (kn := kn)) :=
    (hr.comp measurable_fst).prodMk (hr.comp measurable_snd)
  have hh := MeasurableSpace.comap_mono (g := view dep la c hk b) he.comap_le
  rw [MeasurableSpace.comap_comp] at hh
  exact hh

/-- For a fixed pair the full and compressed conditional means have
the same unconditional mean. The extra prediction risk of compression
is exactly the squared distance between those filters. -/
theorem posterior_error (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let z := unifiedMeasure[d | history dep la c hk b]
    let r := unifiedMeasure[d | memory dep la c hk b]
    mse d r = mse d z + mse z r := by
  have hd := difference_memLp dep la c L n π τ
  exact projection_mse (history_le dep la c hk b) hd
    (stronglyMeasurable_condExp.mono (memory_le dep la c hk b)) (hd.condExp (by norm_num))


/-- The two Bayes decisions for a fixed pair. The compression loss
is zero when both filters take the same side even if the predicted
magnitudes disagree. A selector of whole continuations here is a
relaxation and need not itself be a distributed policy. -/
theorem compression (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let z := unifiedMeasure[d | history dep la c hk b]
    let r := unifiedMeasure[d | memory dep la c hk b]
    opportunity z - opportunity r = (∫ p, wrongSign z r p ∂unifiedMeasure) ∧
    opportunity z - opportunity r ∈ Set.Icc 0 (Real.sqrt (mse z r) / 2) ∧
    opportunity z ≤ opportunity d := by
  intro d z r
  have hh := history_le dep la c hk b
  have hm := memory_le dep la c hk b
  have h₂ : MemLp d 2 unifiedMeasure := difference_memLp dep la c L n π τ
  have hi := h₂.integrable (by norm_num)
  have hr : StronglyMeasurable[memory dep la c hk b] r := stronglyMeasurable_condExp
  have he := (best_selection (hm.trans hh) hi).1
  have hv : opportunity z - opportunity r = ∫ p, wrongSign z r p ∂unifiedMeasure := by
    rw [← he]
    exact selection_error hh hi (hr.mono hm)
  have hn : 0 ≤ opportunity z - opportunity r := by
    rw [hv]
    apply integral_nonneg
    intro p
    unfold wrongSign
    split
    · exact le_rfl
    · exact abs_nonneg _
  exact ⟨hv,⟨hn, half_rms (h₂.condExp (by norm_num)) (h₂.condExp (by norm_num))
    ((integral_condExp hh).trans (integral_condExp (hm.trans hh)).symm)⟩,opportunity_le hh hi⟩

/-- The signed forecast printed by the native one-decision replay,
extended by zero on the handover sentinel. -/
def readout (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    prediction dep la c (kn := kn) (retained dep la c (kn := kn) (view dep la c hk b p))
  else 0

/-- Use exactly the same commands and data as the sender, with a
fractional effective prior count. This comparison does not give the
sender access to the latent switch process. -/
def fractionalReadout (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := retained dep la c (kn := kn) (view dep la c hk b p)
    fractionalTimerGain (cfg) (params) u.1 u.2 (timerProposal (cfg) (params) u.1 u.2)
  else 0

/-- Computable from the same two states as the issued forecast. -/
def countError (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := retained dep la c (kn := kn) (view dep la c hk b p)
    timerRounding (cfg) (params) u.1 u.2 (timerProposal (cfg) (params) u.1 u.2)
  else 0

omit [Fintype H] [DecidableEq H] pop in
private theorem penalty_nonneg : 0 ≤ gridPenalty (cfg) (params) :=
  add_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))

/-- Both bounds hold before taking an expectation, including at
adaptively chosen sender epochs. No concentration of reports is needed. -/
theorem readout_rounding (p : UnifiedSpace H R) :
    |readout dep la c hk b p - fractionalReadout dep la c hk b p| ≤
      countError dep la c hk b p ∧
    countError dep la c hk b p ≤
      if active dep la c hk b p then timerRoundingCap (cfg) (params) else 0 := by
  by_cases ha : active dep la c hk b p
  · simp only [readout,fractionalReadout,countError,ha,↓reduceIte,prediction]
    have hp := penalty_nonneg dep la c (kn := kn)
    exact ⟨timerGain_rounding _ _ _ _ _ hk.ermRoundDur_pos c.sync.coe_nonneg hp,
      timerRounding_le _ _ _ _ _ hp⟩
  simp only [readout,fractionalReadout,countError,ha,↓reduceIte,sub_self,abs_zero,le_refl,and_self]

/-- Hypothetical missing bucket lists, priced on the two commands
actually compared. They need not be available at decision time. -/
abbrev RestoredPairs (A : Type) (N : ℕ) := ℕ → UnifiedSpace A N → Fin N → List ℕ

def completedReadout (w : RestoredPairs H R) (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let v := retained dep la c (kn := kn) (view dep la c hk b p)
    let a := timerProposal (cfg) (params) v.1 v.2
    let rows := fun r => completedRow (cfg) (params) v.2.edges v.2.lastTarget r
      (decisionStats (params) v.1 v.2 r) (w b p r)
    gainAtRows (cfg) (params) v.1 v.2 a rows
  else 0

/-- Computable from the sender's own memory, independently of which
pairs were actually omitted. The sign chooses the adverse endpoint. -/
def pairLimit (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let v := retained dep la c (kn := kn) (view dep la c hk b p)
    let a := timerProposal (cfg) (params) v.1 v.2
    timerPairSide (cfg) (params) v.1 v.2 a (decide (0 < prediction dep la c (kn := kn) v))
  else 0

def breakRate : ℝ := c.discontinuities * (dep.rate / ((cfg).capBlock : ℝ))

theorem readout_pairs (w : RestoredPairs H R) (p : UnifiedSpace H R) :
    let y := readout dep la c hk b p
    let x := completedReadout dep la c hk b w p
    (if 0 < y then y - x else -(y - x)) ≤ pairLimit dep la c hk b p := by
  by_cases ha : active dep la c hk b p
  · let v := retained dep la c (kn := kn) (view dep la c hk b p)
    have h := timerGain_pairs (cfg) (params) v.1 v.2 (timerProposal (cfg) (params) v.1 v.2)
      (w b p) (decide (0 < prediction dep la c (kn := kn) v)) c.sync.coe_nonneg
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
    simp only [completedReadout, readout, pairLimit, ha, ↓reduceIte, decide_eq_true_eq] at h ⊢
    exact h
  simp [completedReadout,readout,pairLimit,ha]

/-- Certify the same choice against all completions, including at
ties. Only a strictly positive score selects the alternative. -/
theorem sameChoice_of_pairLimit (w : RestoredPairs H R) (p : UnifiedSpace H R) :
    let y := readout dep la c hk b p
    let δ := pairLimit dep la c hk b p
    (if 0 < y then δ < y else δ ≤ -y) →
      (0 < completedReadout dep la c hk b w p ↔ 0 < y) := by
  intro y δ h
  let x := completedReadout dep la c hk b w p
  have hu : (if 0 < y then y - x else -(y - x)) ≤ δ := readout_pairs dep la c hk b w p
  change 0 < x ↔ 0 < y
  split at h
  next hy =>
    rw [ite_eq_left hy] at hu
    exact iff_of_true (by linarith only [h,hu]) hy
  next hy =>
    rw [ite_eq_right hy] at hu
    exact iff_of_false (by linarith only [h,hu]) hy

theorem pairLimit_bounds (p : UnifiedSpace H R) :
    pairLimit dep la c hk b p ∈ Set.Icc (0 : ℝ)
      (if active dep la c hk b p then breakRate dep c else 0) := by
  by_cases ha : active dep la c hk b p
  · simp only [pairLimit,ha,↓reduceIte]
    exact timerPairSide_bounds _ _ _ _ _ _ (mul_nonneg c.discontinuities.coe_nonneg
      (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  simp [pairLimit,ha]

omit [Fintype H] [DecidableEq H] pop in
private theorem prediction_regret (z y : UnifiedSpace H R → ℝ) (e : ℝ≥0) (p : UnifiedSpace H R)
    {x δ : ℝ} (h : (if 0 < y p then y p - x else -(y p - x)) ≤ δ) :
    wrongSign z y p ≤ |z p - e * x| + e * timerDecisionRounding (y p) δ := by
  have he := e.coe_nonneg
  change wrongSign z y p ≤ |z p - e * x| + e * max 0 (δ - |y p|)
  unfold wrongSign
  split
  · exact add_nonneg (abs_nonneg _) (mul_nonneg he (le_max_left ..))
  next disagree =>
    have rem := le_max_right (0 : ℝ) (δ - |y p|)
    by_cases hz : 0 < z p
    · have hy : ¬ 0 < y p := fun a => disagree (iff_of_true hz a)
      rw [ite_eq_right hy] at h
      rw [abs_of_nonpos (le_of_not_gt hy)] at rem
      have hu : x ≤ max 0 (δ - |y p|) := by
        rw [abs_of_nonpos (le_of_not_gt hy)]
        linarith only [h,rem]
      rw [abs_of_pos hz]
      linarith only [mul_le_mul_of_nonneg_left hu he,le_abs_self (z p - e*x)]
    have hy : 0 < y p := of_not_not fun a => disagree (iff_of_false hz a)
    rw [ite_eq_left hy] at h
    have hu : -x ≤ max 0 (δ - |y p|) := by
      rw [abs_of_pos hy] at rem ⊢
      linarith only [h,rem]
    rw [abs_of_nonpos (le_of_not_gt hz)]
    linarith only [mul_le_mul_of_nonneg_left hu he,neg_le_abs (z p - e*x)]

/-- Apply directly to the memory-posterior error in `selection_split`.
A wrong sign already pays the magnitude of the issued forecast in the
absolute error. Only rounding beyond that magnitude can add regret. -/
theorem wrongSign_le_fractional (z : UnifiedSpace H R → ℝ) (e : ℝ≥0) (p : UnifiedSpace H R) :
    let y := readout dep la c hk b
    wrongSign z y p ≤ |z p - e * fractionalReadout dep la c hk b p| +
      e * timerDecisionRounding (y p) (countError dep la c hk b p) := by
  apply prediction_regret
  refine le_trans ?_ (readout_rounding dep la c hk b p).1
  split
  · exact le_abs_self _
  · exact neg_le_abs _

/-- A correction to pair counts can reverse the decision only to
the extent its adverse price exceeds the observed margin. -/
theorem wrongSign_le_pairs (z : UnifiedSpace H R → ℝ) (e : ℝ≥0) (p : UnifiedSpace H R)
    (w : RestoredPairs H R) :
    let y := readout dep la c hk b
    wrongSign z y p ≤ |z p - e * completedReadout dep la c hk b w p| +
      e * timerDecisionRounding (y p) (pairLimit dep la c hk b p) :=
  prediction_regret z _ e p (readout_pairs dep la c hk b w p)

theorem active_observable :
    MeasurableSet[memory dep la c hk b] {p | active dep la c hk b p} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let state := retained dep la c (kn := kn) ∘ view dep la c hk b
  have hm : Measurable[memory dep la c hk b] state := comap_measurable _
  have he : {p | active dep la c hk b p} =
      {p | (state p).1.epochCap < (state p).2.epochCap} := by
    ext p
    change active dep la c hk b p ↔ _
    by_cases ha : active dep la c hk b p
    · have hs : state p = ((sender) p ((J) b p), (sender) p ((J) b p + 1)) :=
        retained_eq dep la c hk b ha
      simp only [Set.mem_ofPred_eq,hs]
      exact iff_of_true ha (cap_rise (cut_committed dep la c hk ha))
    · simp [state,view,ha,retained]
  rw [he]
  exact measurableSet_lt (measurable_roundFields.fst.comp hm.fst)
    (measurable_roundFields.fst.comp hm.snd)

theorem readout_observable :
    StronglyMeasurable[memory dep la c hk b] (readout dep la c hk b) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let state := retained dep la c (kn := kn) ∘ view dep la c hk b
  have hm : Measurable[memory dep la c hk b] state := comap_measurable _
  have h : Measurable[memory dep la c hk b] (readout dep la c hk b) := by
    have ha := active_observable dep la c hk b
    exact Measurable.ite ha ((measurable_timerGain (cfg) (params)).comp hm) measurable_const
  exact h.stronglyMeasurable

/-- Separate the loss of discarded observations from the loss of the
implemented scoring rule on the retained state. The latter can change
the selection even when compression is lossless. -/
theorem selection_split (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let z := unifiedMeasure[d | history dep la c hk b]
    let r := unifiedMeasure[d | memory dep la c hk b]
    let y := readout dep la c hk b
    opportunity z - (∫ p in prefer y, d p ∂unifiedMeasure) =
      (∫ p, wrongSign z r p ∂unifiedMeasure) + ∫ p, wrongSign r y p ∂unifiedMeasure := by
  intro d z r y
  have h := selection_error ((memory_le dep la c hk b).trans (history_le dep la c hk b))
    ((difference_memLp dep la c L n π τ).integrable (by norm_num))
    (readout_observable dep la c hk b)
  rw [← (compression dep la c hk b L n π τ).1, ← h, sub_add_sub_cancel]

/-- Exposure converts a per-second margin into a contribution to the
scored average. It is a parameter of the bound, never an input to
stepHost. No forecast is charged on the fallback handover. -/
def allowance (exposure : ℝ≥0) (p : UnifiedSpace H R) : ℝ :=
  exposure * timerMargin (c.missed * dep.rate) (readout dep la c hk b p)

def margin (exposure : ℝ≥0) (τ : Policy dep la c kn) (p : UnifiedSpace H R) : ℝ :=
  let v := view dep la c hk b p
  if active dep la c hk b p ∧ τ.val dep.sender v.2 ≠ (S) dep.sender v.2 then
    allowance dep la c hk b exposure p
  else 0

/-- Keep only evidence in favor of the issued command. On a handover
without a timer, the readout is zero. The full miss price is still a
uniform ceiling for every prior, deployment and history. -/
theorem allowance_bounds (e : ℝ≥0) (p : UnifiedSpace H R) :
    allowance dep la c hk b e p ∈ Set.Icc 0
      (if active dep la c hk b p then e * ((c.missed : ℝ) * dep.rate) else 0) := by
  have hp := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  refine ⟨mul_nonneg e.coe_nonneg (le_max_left ..), ?_⟩
  split
  · exact mul_le_mul_of_nonneg_left (max_le hp (min_le_left ..)) e.coe_nonneg
  next ha =>
    unfold allowance readout
    rw [ite_eq_right ha]
    change (e : ℝ) * max 0 (min ((c.missed : ℝ) * dep.rate) (-0)) ≤ 0
    rw [neg_zero, min_eq_right hp, max_self, mul_zero]

theorem margin_mem (exposure : ℝ≥0) (τ : Policy dep la c kn) (p : UnifiedSpace H R) :
    margin dep la c hk b exposure τ p ∈ Set.Icc 0 (allowance dep la c hk b exposure p) := by
  have h := (allowance_bounds dep la c hk b exposure p).1
  unfold margin
  dsimp only
  split
  · exact ⟨h,le_rfl⟩
  · exact ⟨le_rfl,h⟩

def risk (exposure : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (allowance dep la c hk b exposure p) ∂unifiedMeasure

/-- The signed posterior is used for all histories, including those
without a decision. Distinct continuation policies may still differ on
these histories. Only the margin vanishes there. The best selection
from memory caps both error charges. In addition, the alternative
pays for interruptions forced by its own incoming state and arrivals. -/
def pairCharge (exposure : ℝ≥0) (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let d := difference dep la c L n π τ
  let m := margin dep la c hk b exposure τ
  let r := unifiedMeasure[d | memory dep la c hk b]
  min (price dep la c L n π.val - Buffer.floorPrice dep la c kn.speedBound τ.val L n)
    (min (ENNReal.ofReal (opportunity r))
      (min (switchCharge m (unifiedMeasure[d | history dep la c hk b])) (switchCharge m r)))

theorem pair_bounds (exposure : ℝ≥0) (π τ : Policy dep la c kn) :
    let gain := price dep la c L n π.val - price dep la c L n τ.val
    pairCharge dep la c hk b L n exposure π τ ∈
      Set.Icc gain (gain + risk dep la c hk b exposure) := by
  intro gain
  let d := difference dep la c L n π τ
  let m := margin dep la c hk b exposure τ
  let w := allowance dep la c hk b exposure
  have hm (p) : 0 ≤ m p := (margin_mem dep la c hk b exposure τ p).1
  have hw (p) : m p ≤ w p := (margin_mem dep la c hk b exposure τ p).2
  have bounds (u : MeasurableSpace (UnifiedSpace H R)) (hu : u ≤ Prod.instMeasurableSpace) :
      switchCharge m (unifiedMeasure[d | u]) ∈ Set.Icc gain
        (gain + risk dep la c hk b exposure) := by
    have hi := integrable_condExp (μ := unifiedMeasure) (m := u) (f := d)
    unfold gain
    rw [price_sub, ← integral_condExp hu]
    exact ⟨(switchCharge_bounds m _ hm hi).1,
      switchCharge_le_expected m _ hm hi (fun p => (hm p).trans (hw p)) hw⟩
  have h := bounds _ (history_le dep la c hk b)
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hf := Buffer.floorPrice_le dep la c kn.speedBound τ.val L n τ.property
  refine ⟨le_min (tsub_le_tsub le_rfl hf) (le_min ?_ (le_min h.1 (bounds _ hu).1)),
    (min_le_right ..).trans ((min_le_right ..).trans ((min_le_left ..).trans h.2))⟩
  unfold gain
  rw [price_sub, ← integral_condExp hu]
  exact ENNReal.ofReal_le_ofReal (mean_le integrable_condExp)

/-- The positive part of each realized paired gain bounds the charge
in expectation. This applies before the two policy optimizations. -/
theorem pair_le_opportunity (exposure : ℝ≥0) (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let r := unifiedMeasure[d | memory dep la c hk b]
    pairCharge dep la c hk b L n exposure π τ ≤ ENNReal.ofReal (opportunity r) ∧
    opportunity r ≤ opportunity d :=
  ⟨(min_le_right ..).trans (min_le_left ..), opportunity_le ((memory_le dep la c hk b).trans
    (history_le dep la c hk b)) ((difference_memLp dep la c L n π τ).integrable (by norm_num))⟩

/-- Bound the charge by the value of selecting on the printed score
plus the penalty for its wrong decisions against the memory posterior.
For the same fixed pair, scoring mistakes against realized outcomes
also cover compression. This comparison is before optimization. -/
theorem pair_selection (exposure : ℝ≥0) (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let z := unifiedMeasure[d | history dep la c hk b]
    let r := unifiedMeasure[d | memory dep la c hk b]
    let y := readout dep la c hk b
    pairCharge dep la c hk b L n exposure π τ ≤
      ENNReal.ofReal ((∫ p in prefer y, d p ∂unifiedMeasure) +
        ∫ p, wrongSign r y p ∂unifiedMeasure) ∧
    (∫ p, wrongSign z r p ∂unifiedMeasure) + (∫ p, wrongSign r y p ∂unifiedMeasure) ≤
      ∫ p, wrongSign d y p ∂unifiedMeasure := by
  intro d z r y
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi : Integrable d unifiedMeasure := (difference_memLp dep la c L n π τ).integrable (by norm_num)
  have hy : StronglyMeasurable[memory dep la c hk b] y := readout_observable dep la c hk b
  constructor
  · rw [← selection_error hu hi hy, add_sub_cancel]
    exact (pair_le_opportunity dep la c hk b L n exposure π τ).1
  have hm := hu _ (prefer_measurable hy)
  rw [← (selection_split dep la c hk b L n π τ)]
  have he : (∫ p, wrongSign d y p ∂unifiedMeasure) = opportunity d -
      ∫ p in prefer y, d p ∂unifiedMeasure := by
    simp_rw [error_eq]
    rw [integral_sub (opportunity_integrable hi) (hi.indicator hm), integral_indicator hm]
    rfl
  rw [he]
  exact sub_le_sub (compression dep la c hk b L n π τ).2.2 le_rfl

end Filtering

section Pricing

variable (b : ℕ) (L : ℝ≥0) (n : ℕ)

def fullValue (eligible : Policy dep la c kn → Prop) : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : eligible τ, price dep la c L n τ.val

local notation "V" => fullValue dep la c (kn := kn) L n
local notation "F" => fixed dep la c hk b
local notation "M" => menu dep la c hk b

/-- The exact price of retaining the live action among the two
effective prescriptions. All later decisions are reoptimized. -/
def loss : ℝ≥0∞ := (V) (F) - (V) (M)

theorem loss_le_between : loss dep la c hk b L n ≤ betweenLoss dep la c L n hk b := by
  exact tsub_le_tsub
    (le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le (before_fixed dep la c hk b h) le_rfl))
    (le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h.1.1 le_rfl))

theorem loss_sum_le (B : ℕ) :
    ∑ j ∈ range B, loss dep la c hk j L n ≤ cap dep c L := by
  refine le_trans ?_ ((value_order dep la c L n hk B).2.2.2.trans (price_le_cap ..))
  rw [← telescope dep la c L n hk B]
  exact le_add_left (sum_le_sum fun j _ => le_add_left (loss_le_between dep la c hk j L n))

/-- A single causal alternative must work on every path. Optimize
over continuations after taking each pair's expected signed charge. -/
def charge (exposure : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (M) τ, ⨅ π, ⨅ _ : (F) π, pairCharge dep la c hk b L n exposure π τ

theorem charge_le_opportunity (exposure : ℝ≥0) :
    charge dep la c hk b L n exposure ≤
      ⨆ τ, ⨆ _ : (M) τ, ⨅ π, ⨅ _ : (F) π,
        ENNReal.ofReal (opportunity (difference dep la c L n π τ)) := by
  refine iSup_mono fun τ => iSup_mono fun _ => iInf_mono fun π => iInf_mono fun _ => ?_
  have h := pair_le_opportunity dep la c hk b L n exposure π τ
  exact h.1.trans (ENNReal.ofReal_le_ofReal h.2)

private theorem reserve_bound (off : Policy dep la c kn → Prop)
    (bill : Policy dep la c kn → Policy dep la c kn → ℝ≥0∞)
    (h : ∀ π τ, off τ → bill π τ ≤
      price dep la c L n π.val - Buffer.floorPrice dep la c kn.speedBound τ.val L n) :
    (⨆ τ, ⨆ _ : off τ, ⨅ π, ⨅ _ : (F) π, bill π τ) ≤
      (V) (F) - ⨅ τ, ⨅ _ : off τ, Buffer.floorPrice dep la c kn.speedBound τ.val L n := by
  simp only [ENNReal.sub_iInf]
  refine iSup_mono fun τ => iSup_mono fun ha => ?_
  have ht : Buffer.floorPrice dep la c kn.speedBound τ.val L n ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L)
      ((Buffer.floorPrice_le dep la c kn.speedBound τ.val L n τ.property).trans (price_le_cap ..))
  unfold fullValue
  simp_rw [← iInf_sub_finite _ ht]
  exact iInf_mono fun π => iInf_mono fun _ => h π τ ha

/-- Optimize the buffer lower bound over the alternatives themselves.
The incoming position can change when the sender changes its command. -/
theorem charge_le_reserve (exposure : ℝ≥0) :
    charge dep la c hk b L n exposure ≤
      (V) (F) - ⨅ τ, ⨅ _ : (M) τ, Buffer.floorPrice dep la c kn.speedBound τ.val L n := by
  exact reserve_bound dep la c hk b L n (M) (pairCharge dep la c hk b L n exposure)
    (fun _ _ _ => min_le_left ..)

/-- A pairwise lower price and its uniform allowance survive the
optimization over both sets of continuations. Optimize after averaging. -/
theorem menu_envelope (bill : Policy dep la c kn → Policy dep la c kn → ℝ≥0∞)
    (slack : ℝ≥0∞)
    (h : ∀ π τ, price dep la c L n π.val - price dep la c L n τ.val ∈
      Set.Icc (bill π τ) (bill π τ + slack)) :
    let t := ⨆ τ, ⨆ _ : (M) τ, ⨅ π, ⨅ _ : (F) π, bill π τ
    loss dep la c hk b L n ∈ Set.Icc t (t + slack) := by
  dsimp only [loss,fullValue]
  rw [Set.mem_Icc]
  simp only [ENNReal.sub_iInf]
  have ht (τ : Policy dep la c kn) : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  constructor
  · refine iSup_mono fun τ => iSup_mono fun _ => ?_
    simp_rw [← iInf_sub_finite _ (ht τ)]
    exact iInf_mono fun π => iInf_mono fun _ => (h π τ).1
  refine iSup_le fun τ => iSup_le fun ha => ?_
  refine le_trans ?_ (add_le_add (le_iSup_of_le τ (le_iSup_of_le ha le_rfl)) le_rfl)
  simp_rw [← iInf_sub_finite _ (ht τ),ENNReal.iInf_add]
  exact iInf_mono fun π => iInf_mono fun _ => (h π τ).2

private theorem optimize (off : Policy dep la c kn → Prop)
    (bill : Policy dep la c kn → Policy dep la c kn → ℝ≥0∞) (slack : ℝ≥0∞)
    (bounds : ∀ π τ, off τ → bill π τ ∈ Set.Icc
      (price dep la c L n π.val - price dep la c L n τ.val)
      (price dep la c L n π.val - price dep la c L n τ.val + slack)) :
    (⨆ τ, ⨆ _ : off τ, ⨅ π, ⨅ _ : (F) π, bill π τ) ∈
      Set.Icc ((V) (F) - (V) off) ((V) (F) - (V) off + slack) := by
  unfold fullValue
  simp only [ENNReal.sub_iInf, Set.mem_Icc]
  constructor
  · refine iSup_mono fun τ => iSup_mono fun ha => le_iInf fun π => le_iInf fun hπ => ?_
    have hc : (V) (F) ≤ price dep la c L n π.val :=
      iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
    exact (tsub_le_tsub hc le_rfl).trans (bounds π τ ha).1
  refine iSup_le fun τ => iSup_le fun ha => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  refine le_trans (b := (V) (F) - price dep la c L n τ.val + slack)
    ?_ (add_le_add (le_iSup_of_le τ (le_iSup_of_le ha le_rfl)) le_rfl)
  unfold fullValue
  simp_rw [← iInf_sub_finite _ ht, ENNReal.iInf_add]
  exact le_iInf fun π => le_iInf fun hπ => iInf_le_of_le π (iInf_le_of_le hπ
    (bounds π τ ha).2)

theorem charge_bounds (exposure : ℝ≥0) :
    charge dep la c hk b L n exposure ∈ Set.Icc (loss dep la c hk b L n)
      (loss dep la c hk b L n + risk dep la c hk b exposure) := by
  exact optimize dep la c hk b L n (M) (pairCharge dep la c hk b L n exposure)
    (risk dep la c hk b exposure) (fun π τ _ => pair_bounds dep la c hk b L n exposure π τ)


def unpaidValue (timing : Bool) (eligible : Policy dep la c kn → Prop) : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : eligible τ, remainingPrice dep la c L n timing b τ

local notation "U" => unpaidValue dep la c (kn := kn) b L n
local notation "E" => before dep la c hk (b+1)
local notation "A" => afterAction dep la c hk b (live dep la c hk)

/-- The debit already paid on the receiver side can change both the
value and the optimizing continuation. Recompute the two optima. -/
def settled (timing : Bool) (eligible : Policy dep la c kn → Prop) := (V) eligible - (U) timing eligible

/-- Substitute a charge for the full cost of the timer choice.
Subtract the settled part for the fixed decision and restore that
of the menu. The two outside differences retain every other decision. -/
def components (timing : Bool) (off : Policy dep la c kn → Prop) (x : ℝ≥0∞) : ℝ≥0∞ :=
  (U) timing (E) - (U) timing (F) +
    (x + settled dep la c b L n timing off - settled dep la c b L n timing (F)) +
    ((U) timing off - (U) timing (A))

def settledParts (timing : Bool) (x : ℝ≥0∞) : ℝ≥0∞ :=
  components dep la c hk b L n timing (M) x

def parts (x : ℝ≥0∞) : ℝ≥0∞ := settledParts dep la c hk b L n false x

omit [Fintype H] [DecidableEq H] pop in
private theorem restore {a d u v : ℝ≥0∞} (ha : a ≠ ⊤) (hd : d ≤ a) (hu : u ≤ a)
    (hv : v ≤ d) (ho : v ≤ u) :
    a - d + (d - v) - (a - u) = u - v := by
  rw [tsub_add_tsub_cancel hd hv, ← tsub_add_tsub_cancel hu ho,
    ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ha tsub_le_self)]

omit [Fintype H] in
private theorem unpaid_le (timing : Bool) (eligible : Policy dep la c kn → Prop) :
    (U) timing eligible ≤ (V) eligible :=
  iInf_mono fun _ => iInf_mono fun _ => tsub_le_self

private theorem components_eq (timing : Bool) (off : Policy dep la c kn → Prop)
    (lo : ∀ τ, (F) τ → off τ) (hi : ∀ τ, off τ → (A) τ) :
    components dep la c hk b L n timing off ((V) (F) - (V) off) =
      remainingBetween dep la c L n hk timing b := by
  have hf : (V) (F) ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (iInf_le_of_le (live dep la c hk)
      (iInf_le_of_le (before_fixed dep la c hk b (live_before dep la c hk (b+1)))
        (price_le_cap ..)))
  have hm : (V) off ≤ (V) (F) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (lo τ h) le_rfl)
  have he : (U) timing (F) ≤ (U) timing (E) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (before_fixed dep la c hk b h) le_rfl)
  have ho : (U) timing off ≤ (U) timing (F) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (lo τ h) le_rfl)
  have ha : (U) timing (A) ≤ (U) timing off :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le (hi τ h) le_rfl)
  unfold components settled
  rw [restore hf hm (unpaid_le ..) (unpaid_le ..) ho,
    tsub_add_tsub_cancel he ho, tsub_add_tsub_cancel (ho.trans he) ha]
  rfl

/-- The signed correction recovers the original receiver decomposition
exactly, without requiring any Bellman minimum to be attained. -/
theorem settledParts_loss (timing : Bool) :
    settledParts dep la c hk b L n timing (loss dep la c hk b L n) =
      remainingBetween dep la c L n hk timing b :=
  components_eq dep la c hk b L n timing (M) (fun _ => fixed_menu dep la c hk b) (fun _ h => h.1.1)

theorem parts_loss : parts dep la c hk b L n (loss dep la c hk b L n) =
    residualBetween dep la c L n hk b :=
  settledParts_loss dep la c hk b L n false

omit [Fintype H] [DecidableEq H] pop in
theorem parts_ineq {x y r : ℝ≥0∞} (h : x ∈ Set.Icc y (y+r)) (a d f e : ℝ≥0∞) :
    a + (x + d - f) + e ∈ Set.Icc (a + (y + d - f) + e) (a + (y + d - f) + e + r) := by
  refine ⟨add_le_add (add_le_add le_rfl (tsub_le_tsub (add_le_add h.1 le_rfl) le_rfl)) le_rfl,?_⟩
  rw [add_right_comm _ e r, add_assoc a _ r]
  refine add_le_add (add_le_add le_rfl (tsub_le_iff_right.mpr ?_)) le_rfl
  rw [add_right_comm _ r f]
  exact (add_le_add h.2 le_rfl).trans (by
    rw [add_right_comm y r d]
    exact add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl)

theorem parts_bounds (exposure : ℝ≥0) :
    parts dep la c hk b L n (charge dep la c hk b L n exposure) ∈
      Set.Icc (residualBetween dep la c L n hk b)
        (residualBetween dep la c L n hk b + risk dep la c hk b exposure) := by
  rw [← parts_loss]
  exact parts_ineq (charge_bounds dep la c hk b L n exposure) _ _ _ _

end Pricing

section Accumulation

/-- Upper bound on the number of live commitments. -/
def rounds (kn : TightKnobs ℝ) (B : ℕ) : ℝ := B * (cfg).blockDur / kn.ermRoundDur

omit [Fintype H] [DecidableEq H] pop in
include hk in
private theorem rounds_nonneg (B : ℕ) : 0 ≤ rounds dep kn B :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (block_nonneg dep)) hk.ermRoundDur_pos.le

private theorem sum_bounded (p : UnifiedSpace H R) (B : ℕ) (e : ℝ≥0)
    {price : ℝ} (hp : 0 ≤ price) (w : ℕ → ℝ)
    (hw : ∀ j, w j ≤ if active dep la c hk j p then e * price else 0) :
    ∑ j ∈ range B, w j ≤ rounds dep kn B * (e * price) := by
  let d := kn.ermRoundDur
  let x := (e : ℝ) * price
  have hx := mul_nonneg e.coe_nonneg hp
  have hd : 0 < d := hk.ermRoundDur_pos
  have h := mul_le_mul_of_nonneg_right (active_time dep la c hk p B)
    (div_nonneg hx hd.le)
  have eq (y : ℝ) : y * (x / d) = (y / d) * x := by ring
  rw [sum_mul, eq] at h
  refine le_trans ?_ h
  refine sum_le_sum fun j _ => ?_
  refine (hw j).trans ?_
  split
  · rw [mul_div_cancel₀ _ hd.ne']
  · rw [zero_mul]

private theorem allowance_sum (p : UnifiedSpace H R) (B : ℕ) (e : ℝ≥0) :
    ∑ j ∈ range B, allowance dep la c hk j e p ≤
      rounds dep kn B * (e * ((c.missed : ℝ) * dep.rate)) := by
  exact sum_bounded dep la c hk p B e (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    _ (fun j => (allowance_bounds dep la c hk j e p).2)

/-- Exact price of the forecast allowance from the same sequence
of sender margins available in the native replay. Take the expectation
after summing the clipped margins, including every zero. -/
theorem risk_sum_eq (B : ℕ) (e : ℝ≥0) :
    ∑ j ∈ range B, risk dep la c hk j e =
      ∫⁻ p, ENNReal.ofReal (∑ j ∈ range B, allowance dep la c hk j e p) ∂unifiedMeasure := by
  let f := fun j p => ENNReal.ofReal (allowance dep la c hk j e p)
  have hm (j) : Measurable (f j) := by
    have h := ((readout_observable dep la c hk j).mono
      ((memory_le dep la c hk j).trans (history_le dep la c hk j))).measurable
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul
      (measurable_const.max (measurable_const.min h.neg)))
  unfold risk
  rw [← lintegral_finsetSum (f := f) _ (fun j _ => hm j)]
  exact lintegral_congr fun p => (ENNReal.ofReal_sum_of_nonneg
    (fun j _ => (allowance_bounds dep la c hk j e p).1)).symm

theorem risk_sum_le (B : ℕ) (e : ℝ≥0) :
    ∑ j ∈ range B, risk dep la c hk j e ≤ ENNReal.ofReal
      (rounds dep kn B * (e * ((c.missed : ℝ) * dep.rate))) := by
  rw [risk_sum_eq]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal
    (rounds dep kn B * (e * ((c.missed : ℝ) * dep.rate)))) ?_).trans
      (by rw [lintegral_const, measure_univ, mul_one])
  exact fun p => ENNReal.ofReal_le_ofReal (allowance_sum dep la c hk p B e)

/-- Allocate a symbolic total exposure across possible commitments.
This is an analysis weight. No horizon is sent to the algorithm. -/
def exposure (kn : TightKnobs ℝ) (B : ℕ) (α : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (α / rounds dep kn B)

omit [DecidableEq H] [Fintype H] pop in
include hk in
private theorem normalize (B : ℕ) (α : ℝ≥0) :
    ENNReal.ofReal (rounds dep kn B * (exposure dep kn B α * ((c.missed : ℝ) * dep.rate))) ≤
      α * c.missed * ENNReal.ofReal dep.rate := by
  have h := rounds_nonneg dep hk B
  rw [exposure, Real.coe_toNNReal _ (div_nonneg α.coe_nonneg h), ← mul_assoc]
  rcases h.eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul, ENNReal.ofReal_zero]
    exact zero_le
  rw [mul_div_cancel₀ _ hp.ne', ENNReal.ofReal_mul α.coe_nonneg,
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, mul_assoc]


theorem risk_uniform (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, risk dep la c hk j (exposure dep kn B α) ≤
      α * c.missed * ENNReal.ofReal dep.rate := by
  refine (risk_sum_le dep la c hk B _).trans ?_
  exact normalize dep c hk B α

theorem exposed_sum (p : UnifiedSpace H R) (B : ℕ) (α : ℝ≥0)
    {price : ℝ} {err : ℕ → ℝ} (hu : 0 ≤ price)
    (hw : ∀ j, err j ≤ if active dep la c hk j p then
      (exposure dep kn B α : ℝ) * price else 0) :
    ∑ j ∈ range B, err j ≤ α * price := by
  let e := exposure dep kn B α
  refine (sum_bounded dep la c hk p B e hu _ hw).trans ?_
  have h := rounds_nonneg dep hk B
  rw [← mul_assoc, show e = Real.toNNReal (α / rounds dep kn B) from rfl,
    Real.coe_toNNReal _ (div_nonneg α.coe_nonneg h)]
  rcases h.eq_or_lt with he | hp
  · rw [← he,zero_mul,zero_mul]
    exact mul_nonneg α.coe_nonneg hu
  rw [mul_div_cancel₀ _ hp.ne']

theorem exposure_sum (p : UnifiedSpace H R) (B : ℕ) (α : ℝ≥0)
    {price : ℝ} {err : ℕ → ℝ} (hu : 0 ≤ price)
    (hw : ∀ j, err j ≤ if active dep la c hk j p then price else 0) :
    ∑ j ∈ range B, (exposure dep kn B α : ℝ) * err j ≤ α * price := by
  let e := exposure dep kn B α
  refine exposed_sum dep la c hk p B α hu fun j => ?_
  refine (mul_le_mul_of_nonneg_left (hw j) e.coe_nonneg).trans ?_
  rw [mul_ite, mul_zero]

/-- This bound holds on every trajectory. Exposure normalization
prevents the count error from growing with the number of timers. -/
theorem countError_sum (p : UnifiedSpace H R) (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, (exposure dep kn B α : ℝ) * countError dep la c hk j p ≤
      α * timerRoundingCap (cfg) (params) := by
  exact exposure_sum dep la c hk p B α (timerRoundingCap_nonneg _ _
    (penalty_nonneg dep la c (kn := kn))) fun j => (readout_rounding dep la c hk j p).2

/-- Uniform in the number of commitments. This is a ceiling for
the report-order contribution alone. The per-decision charge can
be zero even with evictions, for instance at identical bins. -/
theorem missingPair_sum (p : UnifiedSpace H R)
    (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, (exposure dep kn B α : ℝ) * pairLimit dep la c hk j p ≤
      α * breakRate dep c := by
  apply exposure_sum dep la c hk p B α
    (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  exact fun j => (pairLimit_bounds dep la c hk j p).2

/-- Cumulative price of wrong decisions for any sequence of paired
posterior advantages. The residual compares those advantages with
the fractional forecasts on precisely the same issued commands. -/
theorem wrongSign_sum (z : ℕ → UnifiedSpace H R → ℝ) (p : UnifiedSpace H R) (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, wrongSign (z j) (readout dep la c hk j) p ≤
      (∑ j ∈ range B, |z j p - exposure dep kn B α * fractionalReadout dep la c hk j p|) +
        α * timerRoundingCap (cfg) (params) := by
  refine le_trans (sum_le_sum fun j _ =>
    wrongSign_le_fractional dep la c hk j (z j) (exposure dep kn B α) p) ?_
  rw [sum_add_distrib]
  refine add_le_add le_rfl (le_trans ?_ (countError_sum dep la c hk p B α))
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (exposure dep kn B α).coe_nonneg
  exact max_le ((abs_nonneg _).trans (readout_rounding dep la c hk j p).1)
    (sub_le_self _ (abs_nonneg _))

/-- The exact same clipping as the implemented margin. -/
def fractionalAllowance (j : ℕ) (e : ℝ≥0) (p : UnifiedSpace H R) : ℝ :=
  e * timerMargin (c.missed * dep.rate) (fractionalReadout dep la c hk j p)

omit [Fintype H] [DecidableEq H] pop in
private theorem margin_stability (m : ℝ) {x y δ : ℝ} (hd : 0 ≤ δ)
    (h : (if 0 < y then y - x else -(y-x)) ≤ δ) :
    timerMargin m y ≤ timerMargin m x + δ := by
  change max 0 (min m (-y)) ≤ max 0 (min m (-x)) + δ
  split at h
  next hy =>
    exact (max_le le_rfl ((min_le_right ..).trans (neg_nonpos.mpr hy.le))).trans
      (add_nonneg (le_max_left ..) hd)
  rw [← max_add_add_right,← min_add_add_right]
  exact max_le_max (le_add_of_nonneg_right hd)
    (min_le_min (le_add_of_nonneg_right hd) (by linarith only [h]))

private theorem allowance_rounding (j : ℕ) (e : ℝ≥0) (p : UnifiedSpace H R) :
    allowance dep la c hk j e p ≤
      fractionalAllowance dep la c hk j e p + e * countError dep la c hk j p := by
  unfold allowance fractionalAllowance
  rw [← mul_add]
  have h := (readout_rounding dep la c hk j p).1
  refine mul_le_mul_of_nonneg_left (margin_stability _ ((abs_nonneg _).trans h) ?_) e.coe_nonneg
  refine le_trans ?_ h
  split
  · exact le_abs_self _
  · exact neg_le_abs _

omit [Fintype H] [DecidableEq H] pop in
private theorem integrate_slack (f g : UnifiedSpace H R → ℝ) (s : ℝ)
    (h : ∀ p, f p ≤ g p + s) :
    (∫⁻ p, ENNReal.ofReal (f p) ∂unifiedMeasure) ≤
      (∫⁻ p, ENNReal.ofReal (g p) ∂unifiedMeasure) + ENNReal.ofReal s := by
  refine le_trans (b := ∫⁻ p, ENNReal.ofReal (g p) + ENNReal.ofReal s ∂unifiedMeasure) ?_ ?_
  · exact lintegral_mono fun p => (ENNReal.ofReal_le_ofReal (h p)).trans ENNReal.ofReal_add_le
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]

private theorem selection_cost (L : ℝ≥0) (n B : ℕ) (π τ : ℕ → Policy dep la c kn) :
    let d := fun j => difference dep la c L n (π j) (τ j)
    let z := fun j => unifiedMeasure[d j | memory dep la c hk j]
    let y := fun j => readout dep la c hk j
    ENNReal.ofReal (∑ j ∈ range B, (opportunity (z j) - ∫ p in prefer (y j), d j p ∂unifiedMeasure)) =
      ∫⁻ p, ENNReal.ofReal (∑ j ∈ range B, wrongSign (z j) (y j) p) ∂unifiedMeasure := by
  intro d z y
  have hm (j) := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have hy (j) : StronglyMeasurable[memory dep la c hk j] (y j) := readout_observable dep la c hk j
  have he (j) : opportunity (z j) - (∫ p in prefer (y j), d j p ∂unifiedMeasure) =
      ∫ p, wrongSign (z j) (y j) p ∂unifiedMeasure :=
    selection_error (hm j) ((difference_memLp dep la c L n (π j) (τ j)).integrable (by norm_num)) (hy j)
  have hi (j) (_ : j ∈ range B) : Integrable (wrongSign (z j) (y j)) unifiedMeasure := by
    have hz : Integrable (z j) unifiedMeasure := integrable_condExp
    have a := (opportunity_integrable hz).sub (hz.indicator (hm j _ (prefer_measurable (hy j))))
    exact a.congr (Eventually.of_forall fun p => (error_eq p).symm)
  have hn (p) : 0 ≤ ∑ j ∈ range B, wrongSign (z j) (y j) p :=
    sum_nonneg fun _ _ => by unfold wrongSign; split <;> simp only [le_refl,abs_nonneg]
  simp_rw [he]
  rw [← integral_finsetSum _ hi, ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ hi) (Eventually.of_forall hn)]

/-- Same local posterior and same continuation policies for every
possible restoration of pair evidence. Price only the adverse change
beyond the observed margin. The remaining forecast error is open. -/
theorem selection_pairs (L : ℝ≥0) (n B : ℕ) (α : ℝ≥0) (w : RestoredPairs H R)
    (π τ : ℕ → Policy dep la c kn) :
    let d := fun j => difference dep la c L n (π j) (τ j)
    let z := fun j => unifiedMeasure[d j | memory dep la c hk j]
    let y := fun j => readout dep la c hk j
    ENNReal.ofReal (∑ j ∈ range B, (opportunity (z j) - ∫ p in prefer (y j), d j p ∂unifiedMeasure)) ≤
      ∫⁻ p, ENNReal.ofReal (∑ j ∈ range B, (|z j p -
        exposure dep kn B α * completedReadout dep la c hk j w p| +
          exposure dep kn B α * timerDecisionRounding (y j p)
            (pairLimit dep la c hk j p))) ∂unifiedMeasure := by
  intro d z y
  rw [selection_cost dep la c hk L n B π τ]
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ =>
    wrongSign_le_pairs dep la c hk j (z j) (exposure dep kn B α) p w)

/-- For each pair of continuations in the sender comparison, price the
advantage of the memory posterior over the actual score sign. This is
the second regret term in `selection_split`, before optimizing the
continuations. Forecast bias includes the actual effect of the actions
on all future observations and all six playback costs. -/
theorem selection_fractional (L : ℝ≥0) (n B : ℕ) (α : ℝ≥0) (π τ : ℕ → Policy dep la c kn) :
    let d := fun j => difference dep la c L n (π j) (τ j)
    let z := fun j => unifiedMeasure[d j | memory dep la c hk j]
    let y := fun j => readout dep la c hk j
    ENNReal.ofReal (∑ j ∈ range B, (opportunity (z j) - ∫ p in prefer (y j), d j p ∂unifiedMeasure)) ≤
      (∫⁻ p, ENNReal.ofReal (∑ j ∈ range B, |z j p -
        exposure dep kn B α * fractionalReadout dep la c hk j p|) ∂unifiedMeasure) +
        ENNReal.ofReal (α * timerRoundingCap (cfg) (params)) := by
  intro d z y
  rw [selection_cost dep la c hk L n B π τ]
  exact integrate_slack _ _ _ fun p => wrongSign_sum dep la c hk z p B α

/-- Integrate the fractional margins under the unconditioned prior.
The additive term prices only rounding, uniformly in the horizon. -/
theorem risk_fractional (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, risk dep la c hk j (exposure dep kn B α) ≤
      (∫⁻ p, ENNReal.ofReal (∑ j ∈ range B,
        fractionalAllowance dep la c hk j (exposure dep kn B α) p) ∂unifiedMeasure) +
        ENNReal.ofReal (α * timerRoundingCap (cfg) (params)) := by
  rw [risk_sum_eq]
  refine integrate_slack _ _ _ fun p => ?_
  refine le_trans (sum_le_sum fun j _ =>
    allowance_rounding dep la c hk j (exposure dep kn B α) p) ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (countError_sum dep la c hk p B α)

variable (L : ℝ≥0) (n : ℕ)
local notation "B" => handoversThrough (cfg) n

/-- The same horizon and clipping as the original Bellman comparison.
Only the effective timer choices use the new price. -/
def residual (α : ℝ≥0) : ℝ≥0∞ :=
  initialLoss dep la c L n hk + ∑ j ∈ range (B),
    (senderLoss dep la c L n hk j +
      parts dep la c hk j L n (charge dep la c hk j L n (exposure dep kn (B) α)))

/-- Bound the extra charge for replacing the timer part of betweenLoss.
If the proposal ties or beats the issued command in the forecast,
the pricing formula adds zero even if keeping that command was costly. -/
theorem residual_bounds_margins (α : ℝ≥0) :
    residual dep la c hk L n α ∈ Set.Icc (residualDecisions dep la c L n hk)
      (residualDecisions dep la c L n hk +
        ∑ j ∈ range (B), risk dep la c hk j (exposure dep kn (B) α)) := by
  unfold residual residualDecisions
  constructor
  · exact add_le_add le_rfl (sum_le_sum fun j _ => add_le_add le_rfl
      (parts_bounds dep la c hk j L n _).1)
  rw [add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (parts_bounds dep la c hk j L n _).2

/-- The report count correction inside the actual timer component
of `betweenLoss`. Fractional forecast margins and the continuation
losses still have to be controlled independently. -/
theorem residual_fractional (α : ℝ≥0) :
    residual dep la c hk L n α ≤ residualDecisions dep la c L n hk +
      ((∫⁻ p, ENNReal.ofReal (∑ j ∈ range (B),
        fractionalAllowance dep la c hk j (exposure dep kn (B) α) p) ∂unifiedMeasure) +
        ENNReal.ofReal (α * timerRoundingCap (cfg) (params))) :=
  (residual_bounds_margins dep la c hk L n α).2.trans
    (add_le_add le_rfl (risk_fractional dep la c hk (B) α))

/-- The margin in the actual timer part of the Bellman bound,
repriced with any supplied missing witnesses. The second summand
inside the integral has the uniform bound in missingPair_sum.
The first still depends on the two chosen commands. -/
theorem residual_pairs (α : ℝ≥0) (w : RestoredPairs H R) :
    residual dep la c hk L n α ≤ residualDecisions dep la c L n hk +
      ∫⁻ p, ENNReal.ofReal (∑ j ∈ range (B),
        exposure dep kn (B) α * (timerMargin (c.missed * dep.rate)
          (completedReadout dep la c hk j w p) + pairLimit dep la c hk j p)) ∂unifiedMeasure := by
  refine (residual_bounds_margins dep la c hk L n α).2.trans (add_le_add le_rfl ?_)
  rw [risk_sum_eq]
  refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ => ?_)
  exact mul_le_mul_of_nonneg_left (margin_stability (c.missed * dep.rate)
    (pairLimit_bounds dep la c hk j p).1 (readout_pairs dep la c hk j w p)) (exposure dep kn (B) α).coe_nonneg

/-- Uniform in the clip and horizon. The cost of using the estimated
margin is at most α missed streams. This does not bound the cost of
the underlying decisions by α. -/
theorem residual_bounds (α : ℝ≥0) :
    residual dep la c hk L n α ∈ Set.Icc (residualDecisions dep la c L n hk)
      (residualDecisions dep la c L n hk + α * c.missed * ENNReal.ofReal dep.rate) := by
  have h := residual_bounds_margins dep la c hk L n α
  exact ⟨h.1,h.2.trans (add_le_add le_rfl (risk_uniform dep la c hk (B) α))⟩

theorem residual_zero :
    residual dep la c hk L n 0 = residualDecisions dep la c L n hk := by
  simpa only [ENNReal.coe_zero, zero_mul, add_zero, Set.mem_Icc,
    le_antisymm_iff, and_comm] using residual_bounds dep la c hk L n 0

/-- All six prices under the full prior. This still requires bounding
the posterior advantages and the remaining causal continuation searches. -/
theorem excess_le_timer {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (α : ℝ≥0 → ℕ → ℝ≥0) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => residual dep la c hk l j (α l j)) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        commandServiceRate dep la c hk)) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_
      (add_le_add le_rfl (commandServiceRate_eq dep la c hk).ge)))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    (residual_bounds dep la c hk l j (α l j)).1)

end Accumulation

namespace Rise

/-! A sender command is not a playback trajectory. First find the
best common displacement for the forecast. Then compare its price
with the complete causal continuation, including the receivers. -/

section Quadratic
omit [Fintype H] [DecidableEq H] pop

open Unisono.Model.Regulation

/-- The two successive changes in pace in cycle units return the
relative pace to zero. Both endpoints have translated by the same
amount, leaving the nominal differential mode unchanged. -/
theorem common_move (a b x : ℝ) :
    let move := fun d => next (d,0) (-x) (0,0)
    next (move a) x (0,0) = (a+x,0) ∧ (move a).1 - (move b).1 = a-b := by
  simp only [next, Prod.mk.injEq]
  constructor
  · constructor <;> ring
  · ring

/-- One speaker's change in mean cost over the two cycles. The
delivery secant already includes the prices of misses and breaks.
Roughness is charged on each change in pace, including the return. -/
theorem cycle_cost (l t x h latency tracking rough delivery : ℝ) :
    (latency*x + tracking*((l+x-t)^2-(l-t)^2) + delivery*x +
      rough*((-x/h/h)^2 + (x/h/h)^2)) / 2 =
    x * ((latency+delivery)/2 + tracking*(l-t) +
      x * (tracking/2 + rough/(h*h)/(h*h))) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable {q : RisePrice ℝ}

private theorem step_eq :
    q.step = if q.linear < 0 then
      if 0 < q.quadratic then min q.room (-q.linear / (q.quadratic + q.quadratic))
      else q.room else 0 := by
  unfold RisePrice.step
  change (if decide (q.linear < 0) = true then
    if decide (0 < q.quadratic) = true then _ else _ else _) = _
  simp only [decide_eq_true_eq]
  rfl

theorem step_mem (hr : 0 ≤ q.room) :
    q.step ∈ Set.Icc 0 q.room := by
  rw [step_eq]
  split
  next ha =>
    split
    next hb => exact ⟨le_min hr (div_nonneg (neg_nonneg.mpr ha.le) (add_nonneg hb.le hb.le)),
      min_le_left ..⟩
    exact ⟨hr,le_rfl⟩
  exact ⟨le_rfl,hr⟩

private theorem slope (hq : 0 ≤ q.quadratic) {x : ℝ} (hx : x ∈ Set.Icc 0 q.room) :
    0 ≤ (q.linear + (q.quadratic + q.quadratic)*q.step)*(x-q.step) := by
  rw [step_eq]
  split
  next ha =>
    split
    next hb =>
      have hd := add_pos hb hb
      rcases le_total q.room (-q.linear / (q.quadratic+q.quadratic)) with h|h
      · rw [min_eq_left h]
        exact mul_nonneg_of_nonpos_of_nonpos
          (by linarith only [(le_div_iff₀ hd).mp h]) (sub_nonpos.mpr hx.2)
      rw [min_eq_right h, mul_div_cancel₀ _ hd.ne', add_neg_cancel, zero_mul]
    next hb =>
      rw [le_antisymm (le_of_not_gt hb) hq, add_zero, zero_mul, add_zero]
      exact mul_nonneg_of_nonpos_of_nonpos ha.le (sub_nonpos.mpr hx.2)
  next ha =>
    rw [mul_zero,add_zero,sub_zero]
    exact mul_nonneg (le_of_not_gt ha) hx.1

/-- Price the loss of any other feasible common displacement. This
includes zero curvature and optima on either physical constraint. -/
theorem best (hq : 0 ≤ q.quadratic) {x : ℝ} (hx : x ∈ Set.Icc 0 q.room) :
    q.gain x + q.quadratic*(x-q.step)^2 ≤ q.gain q.step := by
  change -(x*(q.linear+x*q.quadratic)) + _ ≤ -(q.step*(q.linear+q.step*q.quadratic))
  linarith only [slope hq hx]

/-- An error in the marginal delivery price has a quadratic regret
bound until the radius of the feasible interval is more restrictive. -/
theorem slope_error (hr : 0 ≤ q.room) (hq : 0 ≤ q.quadratic)
    {x : ℝ} (hx : x ∈ Set.Icc 0 q.room) (δ : ℝ) :
    q.gain x + δ*x - (q.gain q.step + δ*q.step) ≤
      if 0 < q.quadratic then min (|δ| * q.room) (δ^2/(4*q.quadratic)) else |δ| * q.room := by
  have h := best hq hx
  have hm := step_mem hr
  have he : δ*(x-q.step) ≤ |δ| * q.room := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith only [hx.1,hm.2],by linarith only [hx.2,hm.1]⟩) (abs_nonneg _)
  have hl : q.gain x + δ*x - (q.gain q.step + δ*q.step) ≤ |δ| * q.room := by
    linarith only [he,h,mul_nonneg hq (sq_nonneg (x-q.step))]
  split
  next hp =>
    refine le_min hl ((le_div_iff₀ (by positivity : 0 < 4*q.quadratic)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left h hp.le, sq_nonneg (δ-2*q.quadratic*(x-q.step))]
  exact hl

/-- The effective block count has already mixed in the risk of renewal.
Undo only that extra weight, leaving the base pseudocount intact.
The model input can be any real number, including a censored estimate. -/
theorem retainedRisk_eq {n k m : ℕ} (hk : 0 < k) (hm : 0 < m) (c : ℕ) (model : ℝ) :
    retainedRisk n k m c ((c + (m : ℝ)*model) / (n+m : ℕ)) =
      (c + (k : ℝ)*model) / (n+k : ℕ) := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ : ((n+m : ℕ) : ℝ) ≠ 0 := by positivity
  have h₂ : ((n+k : ℕ) : ℝ) ≠ 0 := by positivity
  change ((1 - (k : ℝ)/m)*c + (k : ℝ)/m * (↑(n+m : ℕ) *
    ((c + (m : ℝ)*model) / (n+m : ℕ)))) / (n+k : ℕ) = _
  field_simp
  ring

theorem extend_gain (move hold : RisePrice ℝ) (d x : ℝ) :
    (move.extend hold d).gain x = move.gain x + d * hold.gain x := by
  change -(x * (move.linear + d*hold.linear + x*(move.quadratic + d*hold.quadratic))) =
    -(x * (move.linear + x*move.quadratic)) + d * -(x * (hold.linear + x*hold.quadratic))
  ring

private theorem held_cost (l t x latency tracking delivery : ℝ) :
    latency*x + tracking*((l+x-t)^2-(l-t)^2) + delivery*x =
      let a := (latency+delivery)/2 + tracking*(l-t)
      x * (a+a + x*tracking) := by
  dsimp only
  ring

end Quadratic

section Physical
omit [Fintype H] [TimingSupport pop]

local notation "states" => AlgState H R ℝ × AlgState H R ℝ

omit [DecidableEq H] in
/-- The small-hazard denominator used by the kernel is exact over ℝ.
The intensity is the public mean. The actual residual lifetime at a
data-dependent commitment need not have this geometric distribution. -/
theorem duration (p : DerivedParams ℝ) (hd : 0 < p.knobs.ermRoundDur) :
    let s := Real.exp (-(decisionRenewalRate * p.knobs.ermRoundDur))
    s ∈ Set.Ioo (0:ℝ) 1 ∧ holdRounds p = s / (1-s) := by
  let x : ℝ := decisionRenewalRate * p.knobs.ermRoundDur
  have hrate : 0 < (decisionRenewalRate : ℝ) :=
    add_pos (add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))) (Real.exp_pos _)
  have hx : 0 < x := mul_pos hrate hd
  have hs := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  refine ⟨⟨Real.exp_pos _,hs⟩,?_⟩
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,add_mul,one_mul] at he
  let s := Real.exp (-x)
  let d := max (1-s) (x*s)
  have hd' : d = 1-s := max_eq_left (le_sub_iff_add_le.mpr he)
  change (if decide (0 < d) = true then s/d else 0) = s/(1-s)
  rw [hd', ite_eq_left (decide_eq_true (sub_pos.mpr hs))]

omit [DecidableEq H] in
/-- After N complete future rounds, the exact unpaid nominal gain
is the same continuation multiplied by the N-round survival factor.
It vanishes for either sign of the held gain. -/
theorem continuation (p : DerivedParams ℝ) (hd : 0 < p.knobs.ermRoundDur)
    (move hold : RisePrice ℝ) (x : ℝ) :
    let s := Real.exp (-(decisionRenewalRate * p.knobs.ermRoundDur))
    let rest := holdRounds p * hold.gain x
    (∀ N : ℕ, (move.extend hold (holdRounds p)).gain x =
      move.gain x + (∑ i ∈ range N, s^(i+1) * hold.gain x) + s^N * rest) ∧
      Tendsto (fun N : ℕ => s^N * rest) atTop (nhds 0) := by
  intro s rest
  obtain ⟨hs,h⟩ := duration p hd
  have hd' : 0 < 1-s := sub_pos.mpr hs.2
  have hrec : rest = s * hold.gain x + s * rest := by
    dsimp only [rest]
    rw [h]
    change s/(1-s)*_ = s*_ + s*(s/(1-s)*_)
    field_simp
    ring
  constructor
  · intro N
    induction N with
    | zero => simp only [range_zero, sum_empty, add_zero, pow_zero, one_mul, extend_gain, rest]
    | succ N ih =>
      rw [ih, sum_range_succ, pow_succ]
      linear_combination s^N * hrec
  · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ s from hs.1.le) hs.2).mul_const rest

private def cell (u : states) (r : Fin R) :=
  riseCell (cfg) (params) (assocGet u.1.levels r s0) (assocGet u.2.levels r s0) u.2.lastTarget
    (speakerMissFactor (cfg) (params) u.2.edges u.2.lastTarget r (decisionStats (params) u.1 u.2 r))

def surviving (u : states) (r : Fin R) : List ℝ :=
  let stats := decisionStats (params) u.1 u.2 r
  retainedFactors (cfg) (params) r u.2.lastTarget stats
    (speakerMissRisk (cfg) (params) u.2.edges r stats)

private def heldCell (u : states) (r : Fin R) :=
  riseCell (cfg) (params) (assocGet u.1.levels r s0) (assocGet u.2.levels r s0) u.2.lastTarget
    (surviving dep la c (kn := kn) u r)

private theorem parts_eq (u : states) :
    timerRise (cfg) (params) u.1 u.2 =
      (risePrice (params) ((List.finRange R).map (cell dep la c (kn := kn) u))).extend
        (holdPrice (params) ((List.finRange R).map (heldCell dep la c (kn := kn) u)))
        (holdRounds (params)) := by
  simp only [timerRise,riseParts,List.map_map,Function.comp_def]
  rfl

omit [DecidableEq H] pop in
private theorem min_fold (l : List (ℝ × ℝ)) {d : ℝ} (hd : 0 ≤ d)
    (hl : ∀ v ∈ l, 0 ≤ v.1) :
    let z := l.foldl (fun a v => min a v.1) d
    z ∈ Set.Icc 0 d ∧ ∀ v ∈ l, z ≤ v.1 := by
  induction l generalizing d with
  | nil => exact ⟨⟨hd,le_rfl⟩,fun _ h => (List.not_mem_nil h).elim⟩
  | cons v l ih =>
    obtain ⟨⟨h₀,h₁⟩,hs⟩ := ih (le_min hd (hl v List.mem_cons_self))
      (fun t ht => hl _ (List.mem_cons_of_mem _ ht))
    refine ⟨⟨h₀,h₁.trans (min_le_left ..)⟩, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | h
    · exact h₁.trans (min_le_right ..)
    exact hs _ h

private theorem room (u : states) :
    let q := timerRise (cfg) (params) u.1 u.2
    q.room ∈ Set.Icc 0 (max 0 (drainStep (params))) ∧
      ∀ r, q.room ≤ (cell dep la c (kn := kn) u r).1 := by
  let f := cell dep la c (kn := kn) u
  have hm := min_fold ((List.finRange R).map f) (le_max_left 0 (drainStep (params))) (by
    intro v hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    unfold f cell riseCell
    dsimp only
    split
    · exact le_rfl
    exact le_max_left ..)
  rw [parts_eq]
  exact ⟨hm.1, fun r => hm.2 (f r) (List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩)⟩

private theorem curvature (u : states) :
    0 ≤ (timerRise (cfg) (params) u.1 u.2).quadratic := by
  let h := kn.ermRoundDur / (1+1)
  have hn : 0 ≤ holdRounds (params) := by
    unfold holdRounds
    dsimp only
    split
    · next h => exact div_nonneg (Real.exp_pos _).le (of_decide_eq_true h).le
    · exact le_rfl
  rw [parts_eq]
  refine add_nonneg ?_ (mul_nonneg hn c.tracking.coe_nonneg)
  change 0 ≤ (c.tracking : ℝ)/(1+1) + (if _ then
    (c.roughness : ℝ)/(h*h)/(h*h) else 0)
  have hh := mul_self_nonneg h
  refine add_nonneg (div_nonneg c.tracking.coe_nonneg (by norm_num)) ?_
  split
  · exact div_nonneg (div_nonneg c.roughness.coe_nonneg hh) hh
  · exact le_rfl

include hk in
/-- The proposed displacement respects the timing and speed budgets.
A strictly positive change requires every command to have been held
and ends at or below the next grid point for each speaker. -/
theorem feasible (u : states) :
    let q := timerRise (cfg) (params) u.1 u.2
    let g := max 1 kn.latGrid
    q.step ∈ Set.Icc 0 (drainStep (params)) ∧
    q.step ≤ kn.speedBound * (kn.ermRoundDur / 2) ∧
    (0 < q.step → ∀ r : Fin R,
      let l := assocGet u.2.levels r (0 : ℝ)
      assocGet u.1.levels r 0 = l ∧
      l + q.step ≤ gridPoint g kn.maxLat (min g (gridFloorIdx g kn.maxLat l + 1))) := by
  intro q g
  have h := room dep la c (kn := kn) u
  have hm := step_mem h.1.1
  have hd : q.step ≤ drainStep (params) :=
    (hm.2.trans h.1.2).trans_eq (max_eq_right (drain_nonneg dep la c hk))
  refine ⟨⟨hm.1,hd⟩,hd.trans ((min_le_right _ _).trans ?_),?_⟩
  · change ((↑(1 : ℤ) : ℝ) / ↑(2 : ℕ)) * kn.speedBound * kn.ermRoundDur ≤ _
    norm_num
    linarith
  intro hp r l
  let hi := gridPoint g kn.maxLat (min g (gridFloorIdx g kn.maxLat l + 1))
  have hu := hm.2.trans (h.2 r)
  change q.step ≤ if decide (0 < |assocGet u.1.levels r 0 - l|) = true then 0 else max 0 (hi-l) at hu
  split at hu
  · exact (hp.not_ge hu).elim
  next hne =>
    have h₀ := le_of_not_gt (mt decide_eq_true hne)
    refine ⟨sub_eq_zero.mp (abs_nonpos_iff.mp h₀),?_⟩
    exact (add_comm ..).trans_le (le_sub_iff_add_le.mp ((le_max_iff.mp hu).resolve_left hp.not_ge))

/-- Secant of the very same capped delivery row used for the held
deadline. This is the nominal price of misses and interruptions,
not an assertion about the true arrival distribution. -/
def secant (u : states) (r : Fin R) (row : List ℝ) : ℝ :=
  let g := max 1 kn.latGrid
  let l := assocGet u.2.levels r (0 : ℝ)
  let j := gridFloorIdx g kn.maxLat l
  let lo := gridPoint g kn.maxLat j
  let hi := gridPoint g kn.maxLat (min g (j+1))
  ((c.missed : ℝ) * dep.rate + c.discontinuities * (dep.rate / (cfg).capBlock)) *
    (if lo < hi then (row.getD (j+1) 1 - row.getD j 1)/(hi-lo) else 0)

def deliverySlope (u : states) (r : Fin R) : ℝ :=
  secant dep c (kn := kn) u r (speakerMissFactor (cfg) (params) u.2.edges u.2.lastTarget r
    (decisionStats (params) u.1 u.2 r))

/-- Change from a held command over the nominal move and return
to zero relative pace. Common displacement preserves the nominal
sync term. No such cancellation is used in the real replay. -/
def nominal (u : states) (x : ℝ) (r : Fin R) : ℝ :=
  let l := assocGet u.2.levels r (0 : ℝ)
  let t := u.2.lastTarget
  let h := kn.ermRoundDur / 2
  (c.latency*x + c.tracking*((l+x-t)^2-(l-t)^2) + deliverySlope dep la c (kn := kn) u r*x +
    c.roughness*((-x/h/h)^2 + (x/h/h)^2)) / 2

include hk in
private theorem move_gain (u : states) (x : ℝ) (hR : 0 < R) :
    (risePrice (params) ((List.finRange R).map (cell dep la c (kn := kn) u))).gain x =
      -(∑ r, nominal dep la c (kn := kn) u x r) / R := by
  let q := risePrice (params) ((List.finRange R).map (cell dep la c (kn := kn) u))
  let f := fun r => (cell dep la c (kn := kn) u r).2
  let h := kn.ermRoundDur / 2
  have hh : 0 < h := half_pos hk.ermRoundDur_pos
  have hq : q.quadratic = (c.tracking : ℝ)/2 + c.roughness/(h*h)/(h*h) := by
    have he : (1:ℝ)+1 = 2 := one_add_one_eq_two
    change (c.tracking : ℝ)/(1+1) + (if decide (0 < (kn.ermRoundDur/(1+1)) *
      (kn.ermRoundDur/(1+1))) = true then (c.roughness : ℝ) /
      ((kn.ermRoundDur/(1+1))*(kn.ermRoundDur/(1+1))) /
      ((kn.ermRoundDur/(1+1))*(kn.ermRoundDur/(1+1))) else 0) = _
    rw [he, ite_eq_left (decide_eq_true (mul_pos hh hh))]
  have hf : q.linear = (∑ r, f r)/R := by
    simp only [q,risePrice,List.foldl_map,List.length_map,List.length_finRange,
      max_eq_right (show 1 ≤ R from hR),foldl_sum_finRange]
    rfl
  have hn (r : Fin R) : nominal dep la c (kn := kn) u x r =
      x*(f r + x*q.quadratic) := by
    rw [hq,nominal,cycle_cost]
    have he (a b : ℝ) : (AlgScalar.lt a b = true) = (a < b) := decide_eq_true_eq
    have ht : sAdd s1 s1 = (2:ℝ) := one_add_one_eq_two
    simp only [f,cell,riseCell,deliverySlope,secant,he,ht]
    rfl
  change -(x*(q.linear+x*q.quadratic)) = _
  simp_rw [hn]
  rw [hf,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hp : (R : ℝ) ≠ 0 := by positivity
  field_simp

/-- Same delivery cell and same pair differences, with no additional
change of speed. This term is paid only for surviving rounds. -/
def continuing (u : states) (x : ℝ) (r : Fin R) : ℝ :=
  let l := assocGet u.2.levels r (0 : ℝ)
  let t := u.2.lastTarget
  c.latency*x + c.tracking*((l+x-t)^2-(l-t)^2) +
    secant dep c (kn := kn) u r (surviving dep la c (kn := kn) u r)*x

private theorem hold_gain (u : states) (x : ℝ) (hR : 0 < R) :
    (holdPrice (params) ((List.finRange R).map (heldCell dep la c (kn := kn) u))).gain x =
      -(∑ r, continuing dep la c (kn := kn) u x r) / R := by
  let a := risePrice (params) ((List.finRange R).map (heldCell dep la c (kn := kn) u))
  let f := fun r => (heldCell dep la c (kn := kn) u r).2
  have hf : a.linear = (∑ r, f r)/R := by
    simp only [a,risePrice,List.foldl_map,List.length_map,List.length_finRange,
      max_eq_right (show 1 ≤ R from hR),foldl_sum_finRange]
    rfl
  have hn (r : Fin R) : continuing dep la c (kn := kn) u x r =
      x*(f r + f r + x*(c.tracking : ℝ)) := by
    rw [continuing,held_cost]
    have he (a b : ℝ) : (AlgScalar.lt a b = true) = (a < b) := decide_eq_true_eq
    have ht : sAdd s1 s1 = (2:ℝ) := one_add_one_eq_two
    simp only [f,heldCell,riseCell,secant,he,ht]
    rfl
  change -(x*(a.linear+a.linear+x*(c.tracking : ℝ))) = _
  simp_rw [hn]
  rw [hf,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp : (R : ℝ) ≠ 0 := by positivity
  field_simp

include hk in
/-- Value used in the actual common-rise comparison. Both components
are determined before sending. The residual compares this forecast
with six-objective gains after all subsequent actions and deliveries. -/
theorem gain_eq (u : states) (x : ℝ) (hR : 0 < R) :
    (timerRise (cfg) (params) u.1 u.2).gain x =
      -(∑ r, (nominal dep la c (kn := kn) u x r +
        holdRounds (params) * continuing dep la c (kn := kn) u x r)) / R := by
  rw [parts_eq,extend_gain,move_gain dep la c hk u x hR,hold_gain dep la c (kn := kn) u x hR,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end Physical

variable (b : ℕ) (L : ℝ≥0) (n : ℕ)

local notation "HostLog" => List (Event H R (AlgMsg H R ℝ × CodedSend))

def posted (p : UnifiedSpace H R) : RisePrice ℝ :=
  let u := retained dep la c (kn := kn) (view dep la c hk b p)
  timerRise (cfg) (params) u.1 u.2

local notation "Q" => posted dep la c hk b
local notation "Hist" => history dep la c hk b
local notation "Mem" => memory dep la c hk b

/-- Preserve the original packets and transmissions. The sender can
change the level fields of an existing schedule only. -/
def shifted (v : HostLog) (x : ℝ) : CodedAction H (AlgMsg H R ℝ) :=
  let (t,a) := runHostStep (cfg) (params) dep.sender (v.map toAlgEvent)
  AlgAction.toCodedAction (DerivedParams.fecKPos (params)) (cfg).capBlock
    (useTimerProposal (raisedLevels t.levels x) t a).2

/-- The price and amended packet come from the actual timer event.
The replay substitutes this command once, using the live clock, state
and gated action. Future choices remain free in the comparison. -/
theorem actions {p : UnifiedSpace H R} (h : active dep la c hk b p) :
    let v := (view dep la c hk b p).2
    let s := (sender) p ((J) b p)
    let enc := AlgAction.toCodedAction (DerivedParams.fecKPos (params)) (cfg).capBlock
    ∃ now, let a := stepHost (cfg) (params) dep.sender s ⟨now,.timer⟩
           (S) dep.sender v = enc a.2 ∧ (Q) p = timerRise (cfg) (params) s a.1 ∧
             ∀ x, shifted dep la c (kn := kn) v x =
               enc (useTimerProposal (raisedLevels a.1.levels x) a.1 a.2).2 := by
  obtain ⟨now,hnow⟩ := view_timer dep la c hk h
  refine ⟨now,?_⟩
  simp only [posted,view,h,↓reduceIte,senderViews] at hnow ⊢
  simp only [shifted, retained, hnow, unifiedTightSolution_append, List.map_append,
    List.map_singleton, runTightHost_concat, runHostStep, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  exact ⟨rfl,rfl,fun _ => rfl⟩

/-- The displacement must be observable at the timer. As in the
two-command comparison, a single admissible distributed continuation
has to realize the prescription on the full prior. -/
def realizes (τ : Policy dep la c kn) (x : UnifiedSpace H R → ℝ) : Prop :=
  prior dep la c hk b τ ∧ Measurable[Hist] x ∧
    ∀ p, active dep la c hk b p → x p ∈ Set.Icc 0 ((Q) p).room ∧
      ((x p = 0 ∧ sameStep dep la c hk b τ p) ∨
        (0 < x p ∧ τ.val dep.sender (view dep la c hk b p).2 =
          shifted dep la c (kn := kn) (view dep la c hk b p).2 (x p)))

def offers (τ : Policy dep la c kn) := ∃ x, realizes dep la c hk b τ x

private theorem fixed_offers (τ : Policy dep la c kn) (h : fixed dep la c hk b τ) :
    offers dep la c hk b τ := by
  refine ⟨fun _ => 0,h.1,measurable_const,fun p ha => ⟨⟨le_rfl,?_⟩,Or.inl ⟨rfl,h.2 p ha⟩⟩⟩
  exact (room dep la c (kn := kn) (retained dep la c (kn := kn) (view dep la c hk b p))).1.1

private theorem offers_after (τ : Policy dep la c kn) (h : offers dep la c hk b τ) :
    afterAction dep la c hk b (live dep la c hk) τ :=
  h.choose_spec.1.1

/-- A capped positive forecast for a proposed rise. The cap does
not restrict the realized benefit. Excess goes into the shortfall. -/
def forecast (e : ℝ≥0) (x : UnifiedSpace H R → ℝ) (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    e * max 0 (min ((c.missed : ℝ)*dep.rate) (((Q) p).gain (x p)))
  else 0

def peak (e : ℝ≥0) := forecast dep la c hk b e (fun p => ((Q) p).step)

private theorem fields :
    Measurable[Mem] (fun p => ((Q) p).linear) ∧
    Measurable[Mem] (fun p => ((Q) p).quadratic) ∧
    Measurable[Mem] (fun p => ((Q) p).step) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hs : Measurable[Mem] (retained dep la c (kn := kn) ∘ view dep la c hk b) :=
    comap_measurable _
  obtain ⟨_,ha,hq,hx⟩ := measurable_timerRise (cfg) (params)
  exact ⟨ha.comp hs,hq.comp hs,hx.comp hs⟩

private theorem forecast_observable (e : ℝ≥0) {x : UnifiedSpace H R → ℝ}
    {m : MeasurableSpace (UnifiedSpace H R)} (hm : (Mem) ≤ m) (hx : Measurable[m] x) :
    Measurable[m] (forecast dep la c hk b e x) := by
  obtain ⟨ha,hq,_⟩ := fields dep la c hk b
  have hg : Measurable[m] fun p => ((Q) p).gain (x p) :=
    (hx.mul ((ha.mono hm le_rfl).add (hx.mul (hq.mono hm le_rfl)))).neg
  exact Measurable.ite (hm _ (active_observable dep la c hk b))
    (measurable_const.mul (measurable_const.max (measurable_const.min hg))) measurable_const

theorem observable (e : ℝ≥0) :
    Measurable[Mem] (fun p => ((Q) p).step) ∧ Measurable[Mem] (peak dep la c hk b e) :=
  ⟨(fields dep la c hk b).2.2, forecast_observable dep la c hk b e le_rfl
    (fields dep la c hk b).2.2⟩

private theorem forecast_mem (e : ℝ≥0) (x : UnifiedSpace H R → ℝ) (p : UnifiedSpace H R) :
    forecast dep la c hk b e x p ∈ Set.Icc 0
      (if active dep la c hk b p then e * ((c.missed : ℝ)*dep.rate) else 0) := by
  unfold forecast
  split
  · exact ⟨mul_nonneg e.coe_nonneg (le_max_left ..),mul_le_mul_of_nonneg_left
      (max_le (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (min_le_left ..)) e.coe_nonneg⟩
  exact ⟨le_rfl,le_rfl⟩

private theorem forecast_integrable (e : ℝ≥0) {x : UnifiedSpace H R → ℝ}
    (hx : Measurable[Hist] x) : Integrable (forecast dep la c hk b e x) unifiedMeasure := by
  have h := forecast_observable dep la c hk b e (memory_le dep la c hk b) hx
  refine (integrable_const ((e : ℝ) * ((c.missed : ℝ)*dep.rate))).mono'
    (h.mono (history_le dep la c hk b) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hm := forecast_mem dep la c hk b e x p
  rw [Real.norm_eq_abs,abs_of_nonneg hm.1]
  refine hm.2.trans ?_
  split
  · exact le_rfl
  exact mul_nonneg e.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)

private theorem peak_integrable (e : ℝ≥0) :
    Integrable (peak dep la c hk b e) unifiedMeasure :=
  forecast_integrable dep la c hk b e
    ((observable dep la c hk b e).1.mono (memory_le dep la c hk b) le_rfl)

/-- The single local calculation bounds every feasible forecast,
including history-dependent and non-grid commands. -/
theorem forecast_le_peak (e : ℝ≥0) {τ : Policy dep la c kn} {x : UnifiedSpace H R → ℝ}
    (h : realizes dep la c hk b τ x) (p : UnifiedSpace H R) :
    forecast dep la c hk b e x p ≤ peak dep la c hk b e p := by
  unfold peak forecast
  split
  next ha =>
    have hq : 0 ≤ ((Q) p).quadratic := curvature dep la c (kn := kn)
      (retained dep la c (kn := kn) (view dep la c hk b p))
    refine mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl ?_)) e.coe_nonneg
    exact (le_add_of_nonneg_right (mul_nonneg hq (sq_nonneg _))).trans (best hq (h.2.2 p ha).1)
  exact le_rfl

section Posterior
omit [Fintype H] [DecidableEq H] pop

/-- A positive predicted saving is paid once. Add only the positive
shortfall. Subtract harmful switches before taking the positive part
of the expectation, with both signs from the same posterior. -/
def adjusted (y z : UnifiedSpace H R → ℝ) : ℝ :=
  (∫ p, y p ∂unifiedMeasure) + opportunity (z-y) - opportunity (-z)

/-- Exact inflation before the positive part. Overstating a harmful
change costs at most the forecast itself, irrespective of how much
harm the replay reports. Underpredictions add no inflation. -/
theorem adjusted_eq {y z : UnifiedSpace H R → ℝ}
    (hi : Integrable z unifiedMeasure) (hy : Integrable y unifiedMeasure) (h : ∀ p, 0 ≤ y p) :
    adjusted y z = (∫ p, z p ∂unifiedMeasure) +
      opportunity (y - fun p => max 0 (z p)) := by
  have ha := opportunity_integrable (hi.sub hy)
  have hb := opportunity_integrable hi.neg
  have hc := opportunity_integrable (hy.sub (opportunity_integrable hi))
  have hi' : Integrable (fun p => y p + max 0 ((z-y) p)) unifiedMeasure := hy.add ha
  unfold adjusted opportunity
  rw [← integral_add hy ha, ← integral_sub hi' hb, ← integral_add hi hc]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change y p + max 0 (z p - y p) - max 0 (-z p) = z p + max 0 (y p - max 0 (z p))
  rcases le_total 0 (z p) with hz|hz
  · rw [max_eq_left (neg_nonpos.mpr hz), max_eq_right hz]
    rcases le_total (z p) (y p) with he|he
    · rw [max_eq_left (sub_nonpos.mpr he),max_eq_right (sub_nonneg.mpr he)]
      ring
    rw [max_eq_right (sub_nonneg.mpr he),max_eq_left (sub_nonpos.mpr he)]
    ring
  rw [max_eq_right (neg_nonneg.mpr hz),max_eq_left hz,sub_zero,max_eq_right (h p),
    max_eq_left (sub_nonpos.mpr (hz.trans (h p)))]
  ring

theorem adjusted_bounds {y z : UnifiedSpace H R → ℝ}
    (hi : Integrable z unifiedMeasure) (hy : Integrable y unifiedMeasure) (h : ∀ p, 0 ≤ y p) :
    adjusted y z ∈ Set.Icc (∫ p, z p ∂unifiedMeasure)
      ((∫ p, z p ∂unifiedMeasure) + ∫ p, y p ∂unifiedMeasure) := by
  rw [adjusted_eq hi hy h]
  refine ⟨le_add_of_nonneg_right (integral_nonneg fun _ => le_max_left ..), add_le_add le_rfl ?_⟩
  exact integral_mono (opportunity_integrable (hy.sub (opportunity_integrable hi))) hy
    fun p => max_le (h p) (sub_le_self _ (le_max_left ..))

theorem paired_shortfall {u : MeasurableSpace (UnifiedSpace H R)}
    {d y : UnifiedSpace H R → ℝ} (hu : u ≤ Prod.instMeasurableSpace)
    (hd : Integrable d unifiedMeasure) (hy : Integrable y unifiedMeasure)
    (hm : Measurable[u] y) :
    opportunity (unifiedMeasure[d | u] - y) ≤ opportunity (d-y) := by
  have he := condExp_sub hd hy u
  rw [condExp_of_stronglyMeasurable hu hm.stronglyMeasurable hy] at he
  refine le_trans (le_of_eq ?_) (opportunity_le hu (hd.sub hy))
  apply integral_congr_ae
  filter_upwards [he] with p hp
  simp only [hp]

end Posterior

/-- The worst forecast at this timer is computed before optimizing
over continuations. The benefit cap enters this budget only. -/
def budget (e : ℝ≥0) := ENNReal.ofReal (∫ p, peak dep la c hk b e p ∂unifiedMeasure)

def paired (e : ℝ≥0) (π τ : Policy dep la c kn) (x : UnifiedSpace H R → ℝ) : ℝ≥0∞ :=
  let d := difference dep la c L n π τ
  min (price dep la c L n π.val - Buffer.floorPrice dep la c kn.speedBound τ.val L n)
    (ENNReal.ofReal (adjusted (forecast dep la c hk b e x) (unifiedMeasure[d | (Hist)])))

/-- Observable correction with no conditional expectations in the bill.
The first branch retains the signed mean gain, even for a harmful
alternative. The second charges only underprediction on paired paths.
Both use the forecast for this action, not the best action in the cell. -/
def replay (e : ℝ≥0) (π τ : Policy dep la c kn) (x : UnifiedSpace H R → ℝ) : ℝ≥0∞ :=
  let d := difference dep la c L n π τ
  let y := forecast dep la c hk b e x
  ENNReal.ofReal ((∫ p, y p ∂unifiedMeasure) +
    min (∫ p, d p ∂unifiedMeasure) (opportunity (d-y)))

/-- The posterior charge is bounded by full-prior paired rollouts.
In particular a negative mean larger in magnitude than the expected
forecast rules out any charge for this pair. -/
theorem paired_le_signed_replay (e : ℝ≥0) (π τ : Policy dep la c kn)
    {x : UnifiedSpace H R → ℝ} (h : realizes dep la c hk b τ x) :
    paired dep la c hk b L n e π τ x ≤ replay dep la c hk b L n e π τ x := by
  let d := difference dep la c L n π τ
  have hu := history_le dep la c hk b
  have hd := (difference_memLp dep la c L n π τ).integrable (by norm_num)
  have hi : Integrable (unifiedMeasure[d | (Hist)]) unifiedMeasure := integrable_condExp
  have hy := forecast_integrable dep la c hk b e h.2.1
  have hm := forecast_observable dep la c hk b e (memory_le dep la c hk b) h.2.1
  refine (min_le_right ..).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← min_add_add_left]
  refine le_min ?_ ?_
  · have he := (adjusted_bounds hi hy (fun p => (forecast_mem dep la c hk b e x p).1)).2
    rw [integral_condExp hu, add_comm] at he
    exact he
  have hn (z : UnifiedSpace H R → ℝ) : 0 ≤ opportunity z :=
    integral_nonneg fun _ => le_max_left ..
  exact (sub_le_self _ (hn _)).trans (add_le_add le_rfl (paired_shortfall hu hd hy hm))

/-- A paired rollout bounds the one-sided posterior error in
expectation. This works with any admissible continuation, including
late switches, lost control messages and receiver restarts. -/
theorem paired_le_replay (e : ℝ≥0) (π τ : Policy dep la c kn)
    {x : UnifiedSpace H R → ℝ} (h : realizes dep la c hk b τ x) :
    paired dep la c hk b L n e π τ x ≤ budget dep la c hk b e +
      ENNReal.ofReal (opportunity (difference dep la c L n π τ - forecast dep la c hk b e x)) := by
  have hle := integral_mono (forecast_integrable dep la c hk b e h.2.1)
    (peak_integrable dep la c hk b e) (forecast_le_peak dep la c hk b e h)
  refine (paired_le_signed_replay dep la c hk b L n e π τ h).trans ?_
  exact (ENNReal.ofReal_le_ofReal (add_le_add hle (min_le_right ..))).trans ENNReal.ofReal_add_le

theorem paired_bounds (e : ℝ≥0) (π τ : Policy dep la c kn)
    {x : UnifiedSpace H R → ℝ} (h : realizes dep la c hk b τ x) :
    let g := price dep la c L n π.val - price dep la c L n τ.val
    paired dep la c hk b L n e π τ x ∈ Set.Icc g (g + budget dep la c hk b e) := by
  let d := difference dep la c L n π τ
  have hi : Integrable (unifiedMeasure[d | (Hist)]) unifiedMeasure := integrable_condExp
  have hy := forecast_integrable dep la c hk b e h.2.1
  have hle := integral_mono hy (peak_integrable dep la c hk b e) (forecast_le_peak dep la c hk b e h)
  have he := adjusted_bounds hi hy (fun p => (forecast_mem dep la c hk b e x p).1)
  have hf := Buffer.floorPrice_le dep la c kn.speedBound τ.val L n τ.property
  intro g
  refine ⟨le_min (tsub_le_tsub le_rfl hf) ?_,(min_le_right ..).trans ?_⟩
  · unfold g
    rw [price_sub, ← integral_condExp (history_le dep la c hk b)]
    exact ENNReal.ofReal_le_ofReal he.1
  unfold g
  rw [price_sub, ← integral_condExp (history_le dep la c hk b)]
  exact (ENNReal.ofReal_le_ofReal (he.2.trans (add_le_add le_rfl hle))).trans ENNReal.ofReal_add_le

local notation "Off" => offers dep la c hk b
local notation "Fix" => fixed dep la c hk b
local notation "Val" => fullValue dep la c (kn := kn) L n

/-- Reoptimize the remaining decisions on each side. Multiple
descriptions of one effective action use the least charge. -/
def charge (e : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (Off) τ, ⨅ π, ⨅ _ : (Fix) π, ⨅ x, ⨅ _ : realizes dep la c hk b τ x,
    paired dep la c hk b L n e π τ x

def loss : ℝ≥0∞ := (Val) (Fix) - (Val) (Off)

theorem loss_le_between :
    loss dep la c hk b L n ≤ betweenLoss dep la c L n hk b := by
  exact tsub_le_tsub
    (le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le (before_fixed dep la c hk b h) le_rfl))
    (le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le (offers_after dep la c hk b τ h) le_rfl))

theorem charge_bounds (e : ℝ≥0) :
    charge dep la c hk b L n e ∈ Set.Icc (loss dep la c hk b L n)
      (loss dep la c hk b L n + budget dep la c hk b e) := by
  unfold charge loss
  refine optimize dep la c hk b L n (Off) (fun π τ => ⨅ x, ⨅ _ : realizes dep la c hk b τ x,
    paired dep la c hk b L n e π τ x) _ ?_
  rintro π τ ⟨x,h⟩
  exact ⟨le_iInf fun _ => le_iInf fun hx => (paired_bounds dep la c hk b L n e π τ hx).1,
    iInf_le_of_le x (iInf_le_of_le h (paired_bounds dep la c hk b L n e π τ h).2)⟩

/-- Reoptimize after the signed expectation, before taking the
infinite-horizon limit. This replaces the posterior in the rise term
of betweenLoss by differences of ordinary rollout costs. The extra
charge obeys the same uniform forecast budget as the posterior. -/
def replayCharge (e : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (Off) τ, ⨅ π, ⨅ _ : (Fix) π, ⨅ x, ⨅ _ : realizes dep la c hk b τ x,
    replay dep la c hk b L n e π τ x

theorem replayCharge_bounds (e : ℝ≥0) :
    replayCharge dep la c hk b L n e ∈ Set.Icc (charge dep la c hk b L n e)
      (loss dep la c hk b L n + budget dep la c hk b e) := by
  constructor
  · refine iSup_mono fun τ => iSup_mono fun _ => iInf_mono fun π => iInf_mono fun _ =>
      iInf_mono fun x => iInf_mono fun h => ?_
    exact paired_le_signed_replay dep la c hk b L n e π τ h
  refine (optimize dep la c hk b L n (Off) (fun π τ => ⨅ x, ⨅ _ : realizes dep la c hk b τ x,
    replay dep la c hk b L n e π τ x) _ ?_).2
  rintro π τ ⟨x,h⟩
  refine ⟨le_iInf fun _ => le_iInf fun hx => (paired_bounds dep la c hk b L n e π τ hx).1.trans
    (paired_le_signed_replay dep la c hk b L n e π τ hx), iInf_le_of_le x (iInf_le_of_le h ?_)⟩
  have hle := integral_mono (forecast_integrable dep la c hk b e h.2.1)
    (peak_integrable dep la c hk b e) (forecast_le_peak dep la c hk b e h)
  rw [price_sub,add_comm]
  exact (ENNReal.ofReal_le_ofReal (add_le_add hle (min_le_left ..))).trans ENNReal.ofReal_add_le

/-- The incoming cache and the output position can both change.
The alternative must pay for its own forced interruptions. -/
theorem charge_le_reserve (e : ℝ≥0) :
    charge dep la c hk b L n e ≤
      (Val) (Fix) - ⨅ τ, ⨅ _ : (Off) τ, Buffer.floorPrice dep la c kn.speedBound τ.val L n := by
  refine reserve_bound dep la c hk b L n (Off) (fun π τ => ⨅ x, ⨅ _ : realizes dep la c hk b τ x,
    paired dep la c hk b L n e π τ x) ?_
  rintro π τ ⟨x,h⟩
  exact iInf_le_of_le x (iInf_le_of_le h (min_le_left ..))

def remainder (e : ℝ≥0) :=
  components dep la c hk b L n false (Off) (charge dep la c hk b L n e)

theorem remainder_bounds (e : ℝ≥0) :
    remainder dep la c hk b L n e ∈ Set.Icc (residualBetween dep la c L n hk b)
      (residualBetween dep la c L n hk b + budget dep la c hk b e) := by
  rw [residualBetween, ← components_eq dep la c hk b L n false (Off) (fixed_offers dep la c hk b)
    (offers_after dep la c hk b)]
  exact parts_ineq (charge_bounds dep la c hk b L n e) _ _ _ _

/-- A timer consumes a full round of sender progress. Even with
arbitrarily many handovers and arbitrary clipping levels, the sum of
all expected forecast peaks stays within this analysis budget. -/
theorem budget_uniform (B : ℕ) (β : ℝ≥0) :
    ∑ j ∈ range B, budget dep la c hk j (exposure dep kn B β) ≤
      β * c.missed * ENNReal.ofReal dep.rate := by
  let e := exposure dep kn B β
  let f := fun j => peak dep la c hk j e
  have hi (j) (_ : j ∈ range B) : Integrable (f j) unifiedMeasure :=
    peak_integrable dep la c hk j e
  have h0 (j) (_ : j ∈ range B) : 0 ≤ ∫ p, f j p ∂unifiedMeasure :=
    integral_nonneg fun p => (forecast_mem dep la c hk j e _ p).1
  unfold budget
  rw [← ENNReal.ofReal_sum_of_nonneg h0, ← integral_finsetSum _ hi]
  refine le_trans ?_ (normalize dep c hk B β)
  refine ENNReal.ofReal_le_ofReal ?_
  have h := integral_mono (integrable_finsetSum _ hi)
    (integrable_const (rounds dep kn B * (e * ((c.missed : ℝ) * dep.rate))))
    (fun p => sum_bounded dep la c hk p B e (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (fun j => f j p)
      (fun j => (forecast_mem dep la c hk j e _ p).2))
  rwa [integral_const,probReal_univ,one_smul] at h

local notation "B" => handoversThrough (cfg) n

def residual (pick : ℕ → Fin R) (α β : ℝ≥0) : ℝ≥0∞ :=
  outsideWith dep la c hk L n pick α
    (fun j => remainder dep la c hk j L n (exposure dep kn (B) β))

/-- Keep the receiver credit and the admission decision in the same
comparison. Only the common-rise component of the unpaid continuation
changes. The upper endpoint controls the extra charge, not the gap. -/
theorem residual_bounds (pick : ℕ → Fin R) (α β : ℝ≥0) :
    residual dep la c hk L n pick α β ∈ Set.Icc (outsideResidual dep la c hk L n pick α)
      (outsideResidual dep la c hk L n pick α + β*c.missed*ENNReal.ofReal dep.rate) := by
  unfold residual outsideResidual outsideWith
  dsimp only
  constructor
  · exact add_le_add le_rfl (add_le_add le_rfl (sum_le_sum fun j _ =>
      add_le_add le_rfl (remainder_bounds dep la c hk j L n _).1))
  refine le_trans ?_ (add_le_add le_rfl (budget_uniform dep la c hk (B) β))
  rw [add_assoc, add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (add_le_add le_rfl (sum_le_sum fun j _ => ?_))
  rw [add_assoc]
  exact add_le_add le_rfl (remainder_bounds dep la c hk j L n _).2

private theorem transfer (hm : 0 < c.missed) (pick : ℕ → ℕ → Fin R)
    (α β : ℝ≥0) (receiver : ℝ≥0∞) :
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop + receiver) atTop ≤
      liminf (fun l => limsup (fun j => residual dep la c hk l j (pick j) α β) atTop +
        receiver) atTop + α * ENNReal.ofReal (admissionPeak dep la c kn) := by
  exact (residual_rate_le_outside dep la c hk hm pick α receiver).trans (add_le_add
    (liminf_le_liminf (Eventually.of_forall fun l => add_le_add (limsup_le_limsup
      (Eventually.of_forall fun j => (residual_bounds dep la c hk l j (pick j) α β).1))
      le_rfl)) le_rfl)

/-- All six objectives over the full prior, including the implemented
receiver's conditional mute and interruption costs. The posterior
shortfalls and the other continuation decisions still need bounds. -/
theorem excess_le_rise {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hm : 0 < c.missed)
    (pick : ℕ → ℕ → Fin R) (α β : ℝ≥0) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => residual dep la c hk l j (pick j) α β) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Playback.posteriorExcessRate dep la c kn)) atTop +
        α * ENNReal.ofReal (admissionPeak dep la c kn) := by
  rw [← Playback.serviceExcessRate_eq_posterior dep la c hk]
  exact (excess_le_receiver dep la c hk hτ).trans (transfer dep la c hk hm pick α β _)

/-- Combine the sender comparison with the receiver's actual command
stops, the separate late-entry rate and the common callback credit.
The reserve splits the positive physical lead. It makes no assumption
on successful playback. The remaining choices and coverage are open. -/
theorem excess_le_rise_devices {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hm : 0 < c.missed)
    (pick : ℕ → ℕ → Fin R) (α β : ℝ≥0) {reserve : Fin R → ℝ}
    (hp : ∀ i, reserve i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => residual dep la c hk l j (pick j) α β) atTop +
      min (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        (Callback.remainingExcess dep la c hk + Callback.latePrice dep c reserve))
        (receiverRunDebit dep c kn reserve)) atTop +
        α * ENNReal.ofReal (admissionPeak dep la c kn) := by
  have hR : 0 < R := Nat.zero_lt_of_lt (pick 0 0).isLt
  exact (excess_le_receiver_devices dep la c hk hτ hR hp).trans (transfer dep la c hk hm pick α β _)

end Rise

end Unisono.Solutions.Tight.Bellman.Timer
