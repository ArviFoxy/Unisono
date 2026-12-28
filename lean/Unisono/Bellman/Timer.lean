-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Admission
public import Unisono.Bellman.Buffer
public import Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

/-!
# Sender delay commitments between capture handovers

Locate the timer in the live run. Price its effective transmitted action
among admissible policies with the same past. Predictions see only the
sender view at that timer. Capture spacing limits their total exposure.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer
open MeasureTheory Filter Finset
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
    t.epochCap = s.epochCap ∨
      e.obs = .timer ∧ s.epochCap < s.capCount ∧ t.epochCap = s.capCount ∧
      tp.knobs.ermRoundDur ≤ ((s.capCount - s.epochCap : ℕ) : ℝ) * g.blockDur := by
  obtain ⟨now,ev⟩ := e
  cases ev with
  | asked | handed => exact Or.inl rfl
  | received h msg frames stamp =>
    left
    cases msg with
    | ping => dsimp only [stepHost,stepReceived]; split_ifs <;> rfl
    | pong =>
      dsimp only [stepHost,stepReceived]
      simp only [↓reduceIte]
      split <;> rfl
    | audio | sync =>
      simp only [stepHost,stepReceived, ↓reduceIte, decide_true, Bool.true_or]
    | feedback =>
      simp only [stepHost,stepReceived, ↓reduceIte]
      rfl
  | timer =>
    dsimp only [stepHost,stepTimer]
    simp only [↓reduceIte]
    split_ifs with h
    · right
      obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp h
      have hp : 0 < s.capCount - s.epochCap := of_decide_eq_true hc
      exact ⟨trivial, by omega, rfl, of_decide_eq_true hd⟩
    · left
      rfl

private theorem epoch (p : UnifiedSpace H R) (i : ℕ) :
    let s := (sender) p i
    let t := (sender) p (i+1)
    let v := fun j => ((S).states ((W) p) la j).views dep.sender
    t.epochCap = s.epochCap ∨
      (∃ x, v (i+1) = v i ++ [⟨x,.timer⟩]) ∧
      s.epochCap < s.capCount ∧ t.epochCap = s.capCount ∧
      kn.ermRoundDur ≤ ((s.capCount - s.epochCap : ℕ) : ℝ) * (cfg).blockDur := by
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
  exact Or.inl rfl

private theorem epoch_mono (p : UnifiedSpace H R) :
    Monotone fun i => ((sender) p i).epochCap := by
  refine monotone_nat_of_le_succ fun i => ?_
  rcases epoch dep la c (kn := kn) p i with he | ⟨_,hl,he,_⟩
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
  rcases epoch dep la c (kn := kn) p ((J) b p) with h | ⟨_,_,he,_⟩
  · exact hr.ne h.symm
  have hcap : ((sender) p ((Handover) p b + 1)).capCount = b+1 :=
    (freshAudioLogInv_run dep la c kn p la _).1.trans (handover_facts dep la c hk p b).2.1
  have lo := (capture_mono dep la c (kn := kn) p (cut_mem dep la c hk b p).1).trans
    (he.ge.trans (epoch_mono dep la c (kn := kn) p hlt))
  have hi := (capture_mono dep la c (kn := kn) p hu.le).trans
    (capture_at dep la c hk p (b+1)).le
  rcases epoch dep la c (kn := kn) p i with h | ⟨_,hh,_⟩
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
    rcases epoch dep la c (kn := kn) p ((J) b p) with he | ⟨_,hl,he,hd⟩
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
  rcases epoch dep la c (kn := kn) p ((J) b p) with he | ⟨hv,_⟩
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

section Opportunity
omit [Fintype H] [DecidableEq H] pop

/-- The mean saving if one could take the positive part of this signal.
Applying this to a conditional mean prices the best binary selection
from that information for one fixed pair of continuations. -/
def opportunity (z : UnifiedSpace H R → ℝ) : ℝ :=
  ∫ p, max 0 (z p) ∂unifiedMeasure

def prefer (z : UnifiedSpace H R → ℝ) := {p | 0 < z p}

variable {d z r : UnifiedSpace H R → ℝ} {u : MeasurableSpace (UnifiedSpace H R)}
    (hu : u ≤ Prod.instMeasurableSpace) (hd : Integrable d unifiedMeasure)

private theorem opportunity_integrable (hz : Integrable z unifiedMeasure) :
    Integrable (fun p => max 0 (z p)) unifiedMeasure :=
  (integrable_const (0 : ℝ)).sup hz

private theorem prefer_measurable (h : StronglyMeasurable[u] z) : MeasurableSet[u] (prefer z) :=
  measurableSet_lt measurable_const h.measurable

private theorem mean_le (hz : Integrable z unifiedMeasure) :
    (∫ p, z p ∂unifiedMeasure) ≤ opportunity z :=
  integral_mono hz (opportunity_integrable hz) (fun _ => le_max_right ..)

include hu hd in
theorem best_selection :
    let q := unifiedMeasure[d | u]
    (∫ p in prefer q, d p ∂unifiedMeasure) = opportunity q ∧
      ∀ A, MeasurableSet[u] A → (∫ p in A, d p ∂unifiedMeasure) ≤ opportunity q := by
  intro q
  have hi : Integrable q unifiedMeasure := integrable_condExp
  have he (A) (ha : MeasurableSet[u] A) :
      (∫ p in A, d p ∂unifiedMeasure) = ∫ p, A.indicator q p ∂unifiedMeasure := by
    rw [integral_indicator (hu A ha), setIntegral_condExp hu hd ha]
  constructor
  · rw [he _ (prefer_measurable stronglyMeasurable_condExp)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases h : 0 < q p
    · exact (Set.indicator_of_mem (show p ∈ prefer q from h) q).trans (max_eq_right h.le).symm
    · exact (Set.indicator_of_notMem (show p ∉ prefer q from h) q).trans
        (max_eq_left (not_lt.mp h)).symm
  intro A ha
  rw [he A ha]
  refine integral_mono (hi.indicator (hu A ha)) (opportunity_integrable hi) fun p => ?_
  simp only [Set.indicator]
  split
  · exact le_max_right ..
  · exact le_max_left ..

/-- Regret in the full posterior from using a decision based on r.
A tie in r keeps the incumbent. -/
def wrongSign (z r : UnifiedSpace H R → ℝ) (p : UnifiedSpace H R) : ℝ :=
  if (0 < z p ↔ 0 < r p) then 0 else |z p|

private theorem error_eq (p : UnifiedSpace H R) :
    wrongSign z r p = max 0 (z p) - (prefer r).indicator z p := by
  by_cases hz : 0 < z p <;> by_cases hr : 0 < r p <;>
    simp [wrongSign, prefer, Set.indicator,
      abs_of_pos, abs_of_nonpos, le_of_not_gt, le_of_lt, *]

private theorem half_rms (hz : MemLp z 2 unifiedMeasure) (hr : MemLp r 2 unifiedMeasure)
    (he : (∫ p, z p ∂unifiedMeasure) = ∫ p, r p ∂unifiedMeasure) :
    opportunity z - opportunity r ≤ Real.sqrt (mse z r) / 2 := by
  have hi := hz.integrable (by norm_num)
  have hj := hr.integrable (by norm_num)
  have h := mean_le_rms (fun p => |z p - r p|) (hz.sub hr).abs
  simp only [sq_abs] at h
  have hp : (∫ p, 2 * (max 0 (z p) - max 0 (r p)) ∂unifiedMeasure) ≤
      ∫ p, |z p - r p| + (z p - r p) ∂unifiedMeasure := by
    refine integral_mono (((opportunity_integrable hi).sub
      (opportunity_integrable hj)).const_mul _) ((hi.sub hj).abs.add (hi.sub hj)) fun p => ?_
    change 2 * (max 0 (z p) - max 0 (r p)) ≤ |z p - r p| + (z p - r p)
    cases max_choice (0 : ℝ) (z p) with
    | inl h0 => rw [h0]; linarith only [le_max_left 0 (r p), neg_le_abs (z p - r p)]
    | inr h1 => rw [h1]; linarith only [le_max_right 0 (r p), le_abs_self (z p - r p)]
  have hdiff : Integrable (fun p => z p - r p) unifiedMeasure := hi.sub hj
  rw [integral_const_mul, integral_sub (opportunity_integrable hi) (opportunity_integrable hj),
    integral_add hdiff.abs hdiff, integral_sub hi hj, he, sub_self, add_zero] at hp
  unfold opportunity mse
  linarith only [hp,h]

include hu hd in
/-- Against any observable predictor, the exact price of a mistaken
decision is the magnitude of the posterior advantage on disagreements. -/
theorem selection_error (hr : StronglyMeasurable[u] r) :
    let q := unifiedMeasure[d | u]
    opportunity q - (∫ p in prefer r, d p ∂unifiedMeasure) =
      ∫ p, wrongSign q r p ∂unifiedMeasure := by
  intro q
  have ha := prefer_measurable hr
  have hi : Integrable q unifiedMeasure := integrable_condExp
  simp_rw [error_eq]
  rw [integral_sub (opportunity_integrable hi) (hi.indicator (hu _ ha)),
    integral_indicator (hu _ ha), setIntegral_condExp hu hd ha]
  rfl

include hu hd in
private theorem opportunity_le :
    opportunity (unifiedMeasure[d | u]) ≤ opportunity d := by
  rw [← (best_selection hu hd).1, ← integral_indicator
    (hu _ (prefer_measurable stronglyMeasurable_condExp))]
  refine integral_mono (hd.indicator (hu _ (prefer_measurable stronglyMeasurable_condExp)))
    (opportunity_integrable hd) fun p => ?_
  simp only [Set.indicator]
  split
  · exact le_max_right ..
  · exact le_max_left ..

end Opportunity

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

theorem readout_observable :
    StronglyMeasurable[memory dep la c hk b] (readout dep la c hk b) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let state := retained dep la c (kn := kn) ∘ view dep la c hk b
  have hm : Measurable[memory dep la c hk b] state := comap_measurable _
  have h : Measurable[memory dep la c hk b] (readout dep la c hk b) := by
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
    have ha : MeasurableSet[memory dep la c hk b] {p | active dep la c hk b p} := by
      rw [he]
      exact measurableSet_lt (measurable_roundFields.fst.comp hm.fst)
        (measurable_roundFields.fst.comp hm.snd)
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

/-- Optimize the buffer lower bound over the alternatives themselves.
The incoming position can change when the sender changes its command. -/
theorem charge_le_reserve (exposure : ℝ≥0) :
    charge dep la c hk b L n exposure ≤
      (V) (F) - ⨅ τ, ⨅ _ : (M) τ, Buffer.floorPrice dep la c kn.speedBound τ.val L n := by
  simp only [ENNReal.sub_iInf]
  refine iSup_mono fun τ => iSup_mono fun _ => ?_
  have ht : Buffer.floorPrice dep la c kn.speedBound τ.val L n ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L)
      ((Buffer.floorPrice_le dep la c kn.speedBound τ.val L n τ.property).trans (price_le_cap ..))
  unfold fullValue
  simp_rw [← iInf_sub_finite _ ht]
  exact iInf_mono fun π => iInf_mono fun _ => min_le_left ..

theorem charge_bounds (exposure : ℝ≥0) :
    charge dep la c hk b L n exposure ∈ Set.Icc (loss dep la c hk b L n)
      (loss dep la c hk b L n + risk dep la c hk b exposure) := by
  unfold loss fullValue charge
  simp only [ENNReal.sub_iInf, Set.mem_Icc]
  constructor
  · refine iSup_mono fun τ => iSup_mono fun _ => le_iInf fun π => le_iInf fun hπ => ?_
    have hc : (V) (F) ≤ price dep la c L n π.val :=
      iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
    exact (tsub_le_tsub hc le_rfl).trans (pair_bounds dep la c hk b L n exposure π τ).1
  refine iSup_le fun τ => iSup_le fun ha => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  refine le_trans (b := (V) (F) - price dep la c L n τ.val + risk dep la c hk b exposure)
    ?_ (add_le_add (le_iSup_of_le τ (le_iSup_of_le ha le_rfl)) le_rfl)
  unfold fullValue
  simp_rw [← iInf_sub_finite _ ht, ENNReal.iInf_add]
  exact le_iInf fun π => le_iInf fun hπ => iInf_le_of_le π (iInf_le_of_le hπ
    (pair_bounds dep la c hk b L n exposure π τ).2)


def unpaidValue (eligible : Policy dep la c kn → Prop) : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : eligible τ, residualPrice dep la c L n b τ

local notation "U" => unpaidValue dep la c (kn := kn) b L n
local notation "E" => before dep la c hk (b+1)
local notation "A" => afterAction dep la c hk b (live dep la c hk)

/-- The debit already paid on the receiver side can change both the
value and the optimizing continuation. Recompute the two optima. -/
def settled (eligible : Policy dep la c kn → Prop) := (V) eligible - (U) eligible

/-- Substitute a charge for the full cost of the timer choice.
Subtract the settled part for the fixed decision and restore that
of the menu. The two outside differences retain every other decision. -/
def parts (x : ℝ≥0∞) : ℝ≥0∞ :=
  (U) (E) - (U) (F) +
    (x + settled dep la c b L n (M) - settled dep la c b L n (F)) +
    ((U) (M) - (U) (A))

omit [Fintype H] [DecidableEq H] pop in
private theorem restore {a d u v : ℝ≥0∞} (ha : a ≠ ⊤) (hd : d ≤ a) (hu : u ≤ a)
    (hv : v ≤ d) (ho : v ≤ u) :
    a - d + (d - v) - (a - u) = u - v := by
  rw [tsub_add_tsub_cancel hd hv, ← tsub_add_tsub_cancel hu ho,
    ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ha tsub_le_self)]

omit [Fintype H] in
private theorem unpaid_le (eligible : Policy dep la c kn → Prop) :
    (U) eligible ≤ (V) eligible :=
  iInf_mono fun _ => iInf_mono fun _ => tsub_le_self

/-- The signed correction recovers the original receiver decomposition
exactly, without requiring any Bellman minimum to be attained. -/
theorem parts_loss : parts dep la c hk b L n (loss dep la c hk b L n) =
    residualBetween dep la c L n hk b := by
  have hf : (V) (F) ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (iInf_le_of_le (live dep la c hk)
      (iInf_le_of_le (before_fixed dep la c hk b (live_before dep la c hk (b+1)))
        (price_le_cap ..)))
  have hm : (V) (M) ≤ (V) (F) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (fixed_menu dep la c hk b h) le_rfl)
  have he : (U) (F) ≤ (U) (E) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (before_fixed dep la c hk b h) le_rfl)
  have ho : (U) (M) ≤ (U) (F) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (fixed_menu dep la c hk b h) le_rfl)
  have ha : (U) (A) ≤ (U) (M) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h.1.1 le_rfl)
  unfold parts loss settled
  rw [restore hf hm (unpaid_le ..) (unpaid_le ..) ho,
    tsub_add_tsub_cancel he ho, tsub_add_tsub_cancel (ho.trans he) ha]
  rfl

omit [Fintype H] [DecidableEq H] pop in
private theorem parts_ineq {x y r : ℝ≥0∞} (h : x ∈ Set.Icc y (y+r)) (a d f e : ℝ≥0∞) :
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

private theorem allowance_sum (p : UnifiedSpace H R) (B : ℕ) (e : ℝ≥0) :
    ∑ j ∈ range B, allowance dep la c hk j e p ≤
      rounds dep kn B * (e * ((c.missed : ℝ) * dep.rate)) := by
  let d := kn.ermRoundDur
  let x := (e : ℝ) * (c.missed * dep.rate)
  have hx := mul_nonneg e.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  have hd : 0 < d := hk.ermRoundDur_pos
  have h := mul_le_mul_of_nonneg_right (active_time dep la c hk p B)
    (div_nonneg hx hd.le)
  have eq (y : ℝ) : y * (x / d) = (y / d) * x := by ring
  rw [sum_mul, eq] at h
  refine le_trans ?_ h
  refine sum_le_sum fun j _ => ?_
  refine (allowance_bounds dep la c hk j e p).2.trans ?_
  split
  · rw [mul_div_cancel₀ _ hd.ne']
  · rw [zero_mul]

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

theorem risk_uniform (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, risk dep la c hk j (exposure dep kn B α) ≤
      α * c.missed * ENNReal.ofReal dep.rate := by
  refine (risk_sum_le dep la c hk B _).trans ?_
  have h := rounds_nonneg dep hk B
  rw [exposure, Real.coe_toNNReal _ (div_nonneg α.coe_nonneg h), ← mul_assoc]
  rcases h.eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul, ENNReal.ofReal_zero]
    exact zero_le
  rw [mul_div_cancel₀ _ hp.ne', ENNReal.ofReal_mul α.coe_nonneg,
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, mul_assoc]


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
        min (commandServiceRate dep la c hk) (serviceUpper dep la c hk))) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_
      (add_le_add le_rfl (le_min (commandServiceRate_bounds dep la c hk).1
        (serviceUpper_bounds dep la c hk).1))))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    (residual_bounds dep la c hk l j (α l j)).1)

end Accumulation

end Unisono.Solutions.Tight.Bellman.Timer
