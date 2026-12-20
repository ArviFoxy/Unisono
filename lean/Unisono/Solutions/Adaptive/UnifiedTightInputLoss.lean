/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightMutes
public import Unisono.Solutions.Adaptive.UnifiedTightResume
public import Unisono.Spec.FollowerSteps

/-!
Bound missed samples using the inputs to each playback decision.
Both guarded attempts are checked at a gap. The mute indicator is
exact. The upper estimate also covers skipped frames upon resumption.
The lower bound is specific to this controller and is not an oracle floor.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory Filter
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (playAt playAt_mem)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : ℕ}

/-- Check the deadline, synchronization and guarded positions in order.
A fresh check returns no problem exactly when the receiver plays. -/
inductive InputCheck where
  | late
  | stale
  | fresh (problem : Option FreshMute)
  deriving DecidableEq

/-- A play is present exactly when the input checks report no problem. -/
def InputCheck.agrees (check : InputCheck) (y : Option ℝ) : Prop :=
  check = .fresh none ↔ y.isSome

theorem availablePosition_spec (u gain target : ℝ) (last : Option (ℕ × ℝ)) (k : ℕ)
    (cache guard : ℝ → Bool) (hs : ∀ x, guard x → cache x) :
    let a := availablePosition u gain target last k cache
    let b := (playSampleStep u gain guard target last k).2
    (b.isSome → a.isSome) ∧ (∀ x, a = some x → guard x → b.isSome) := by
  cases last with
  | none =>
    simp only [availablePosition, playSampleStep]
    split_ifs <;> simp_all
  | some last =>
    rcases last with ⟨i,x⟩
    simp only [availablePosition, playSampleStep]
    split_ifs <;> simp_all

/-- At a gap the original clipped and full target remain available.
The only new way to pass the guard is to resume from the earliest
monotone position when the clipped target was already the full one.
This compares attempts at one state, not the costs of two trajectories. -/
theorem playSampleStep_resume_iff (u gain target : ℝ) (guard : ℝ → Bool)
    (i k : ℕ) (z : ℝ) (h : k ≠ i + 1) :
    let lo := z + (1 + u)
    let hi := z + ((k - i : ℕ) : ℝ) * (1 + u)
    (playSampleStep u gain guard target (some (i,z)) k).2.isSome ↔
      guard (max lo (min hi target)) ∨ guard (max lo (max 0 target)) ∨
        target ≤ hi ∧ guard (max lo 0) := by
  intro lo hi
  simp only [playSampleStep, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
  let a := max lo (min hi target)
  let b := resumeFallback lo hi target
  have eq : (if guard a then (some (k,a), some a) else
        if guard b then (some (k,b), some b) else (some (i,z), none)).2.isSome ↔
      guard a ∨ guard b := by
    split_ifs <;> simp_all
  refine eq.trans ?_
  change guard a ∨ guard (max lo (if AlgScalar.lt hi target then max 0 target else 0)) ↔ _
  rcases lt_or_ge hi target with ht | ht
  · rw [ite_eq_left (show AlgScalar.lt hi target = true from decide_eq_true ht)]
    simp only [not_le.mpr ht, false_and, or_false, a]
  rw [ite_eq_right (show AlgScalar.lt hi target ≠ true from
    fun hx => (not_lt.mpr ht) (of_decide_eq_true hx))]
  simp only [a, min_eq_right ht, ht, true_and]
  rcases le_total target 0 with hn | hn
  · rw [max_eq_left hn, or_self]
  · rw [max_eq_right hn, ← or_assoc, or_self]

private theorem candidateFailure_agrees (u gain target : ℝ) (last : Option (ℕ × ℝ)) (k : ℕ)
    (cache delivered guard : ℝ → Bool) (hs : ∀ x, guard x → cache x) :
    InputCheck.agrees (.fresh (candidateFailure u gain target last k cache delivered guard))
      (playSampleStep u gain guard target last k).2 := by
  obtain ⟨h₁,h₂⟩ := availablePosition_spec u gain target last k cache guard hs
  unfold candidateFailure InputCheck.agrees
  cases hx : availablePosition u gain target last k cache with
  | none =>
    have hn : ¬ (playSampleStep u gain guard target last k).2.isSome :=
      fun h => by have := h₁ h; simp [hx] at this
    split_ifs <;> simp [hn]
  | some x =>
    have he : (availablePosition u gain target last k guard).isSome =
        (playSampleStep u gain guard target last k).2.isSome := rfl
    simp only [he, InputCheck.fresh.injEq]
    split
    · rename_i hp
      exact iff_of_true rfl ((Bool.or_eq_true_iff.mp hp).elim (h₂ x hx) id)
    · rename_i hn
      exact iff_of_false (by simp) (fun h => hn (Bool.or_eq_true_iff.mpr (Or.inr h)))

variable [DecidableEq H]

/-- The state just before sample k includes proposals earlier in its own
block, even for callbacks that arrived after some device deadlines. -/
def previousProposal (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (start k : ℕ) : Option (ℕ × ℝ) :=
  let init := assocGet st.lastPlayed r none
  match st.capRef with
  | none => init
  | some (ref, read, _) =>
    runPlayStep tp.knobs.speedBound tp.lqrGain
      (stepAskedGuard cfg tp h st r orig ref read)
      (stepAskedTarget cfg tp h st r orig ref read) start init (k - start)

def checkBlock (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (start len : ℕ) (report : ℝ)
    (delivered : ℝ → Bool) (k : ℕ) : InputCheck :=
  if syncIsFresh cfg tp.knobs h st now then
    let orig := stepAskedOrig1 cfg tp st now r (List.range' start len) report
    let last := previousProposal cfg tp h st r orig start k
    .fresh (freshMuteAt cfg tp h st now r orig delivered last k)
  else .stale

private theorem checkBlock_ready (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (ref : ℕ) (read : ℝ)
    (delivered : ℝ → Bool) (start len j : ℕ) (hj : j < len) :
    let g := stepAskedGuard cfg tp h st r orig ref read
    let t := stepAskedTarget cfg tp h st r orig ref read
    let u := tp.knobs.speedBound
    let gain := tp.lqrGain
    let init := assocGet st.lastPlayed r none
    let last := runPlayStep u gain g t start init j
    let k := start + j
    let why := candidateFailure u gain (t k) last k (candPlayableK tp.lookahead st.held)
      delivered (g k)
    let res := foldPlayStep u gain g t (init, []) (List.range' start len)
    InputCheck.agrees (.fresh why) (playAt res.2.reverse k) := by
  intro g t u gain init last k why res
  obtain ⟨_,emitted,he,_,hplay⟩ := foldPlayStep_range' u gain g t start len init []
  change res.2.reverse = _ at he
  rw [he, List.reverse_nil, List.nil_append, hplay j hj]
  refine candidateFailure_agrees u gain (t k) last k _ delivered (g k) ?_
  intro x hx
  unfold g stepAskedGuard at hx
  rw [Bool.and_eq_true] at hx
  exact hx.1

theorem checkBlock_agrees (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (start len : ℕ) (report : ℝ)
    (delivered : ℝ → Bool) (k : ℕ) (hk : k ∈ List.range' start len) :
    (checkBlock cfg tp h st now r start len report delivered k).agrees
      (playAt (stepAsked cfg tp h st now r (List.range' start len) report).plays k) := by
  obtain ⟨hlo,hhi⟩ := List.mem_range'_1.mp hk
  let j := k - start
  have hj : j < len := by omega
  have he := stepAsked_eq_foldPlayStep cfg tp h st now r (List.range' start len) report
  dsimp only at he
  unfold checkBlock previousProposal
  cases hf : syncIsFresh cfg tp.knobs h st now
  · rw [hf] at he
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [he.2]
    simp [InputCheck.agrees, playAt]
  rw [hf] at he
  simp only [↓reduceIte, freshMuteAt]
  cases hb : stepAskedFenceOk cfg tp h st now
  · rw [hb] at he
    rw [he.2]
    simp [InputCheck.agrees, playAt]
  rw [hb] at he
  cases hc : st.capRef with
  | none =>
    rw [hc] at he
    rw [he.2]
    simp [InputCheck.agrees, playAt]
  | some q =>
    rcases q with ⟨ref,read,lat⟩
    rw [hc] at he
    rw [he.2]
    have hi := checkBlock_ready cfg tp h st r
      (stepAskedOrig1 cfg tp st now r (List.range' start len) report) ref read delivered
      start len j hj
    dsimp only at hi
    rw [show start+j = k by omega] at hi
    exact hi

/-- Input check at the event that requests the block containing k. Look
up the host's state *before* the event. The transport history is used to
distinguish a delivery failure from a cache miss only. -/
def checkRequested (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (p : UnifiedSpace H R) (r : Fin R) (k b n : ℕ) : InputCheck :=
  let w := unifiedWorld dep p
  let d := w.speaker r
  let h := dep.host r
  let held := ((unifiedTightSolution dep la c kn).states w la n).held h
  if d.asked b < d.out k then
    checkBlock (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) h
      (tightHostStateAt dep la c kn w la h n) ((w.clock h).read (d.asked b)) r (d.first b)
      (d.first (b+1) - d.first b) (d.reported b)
      (fun x => (playable la held (some x)).isSome) k
  else .late

private theorem checkRequested_agrees (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)
    (k b n : ℕ) (hmem : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hbn : ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la n).askedNext r = b)
    (he : earliest
      (((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la n).toState.due
        = some (.asked r b)) :
    (checkRequested dep la c kn p r k b n).agrees
      ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r k) := by
  let w := unifiedWorld dep p
  let d := w.speaker r
  let h := dep.host r
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let st := tightHostStateAt dep la c kn w la h n
  let now := (w.clock h).read (d.asked b)
  let held := ((unifiedTightSolution dep la c kn).states w la n).held h
  let ls := (stepAsked cfg tp h st now r (d.block b) (d.reported b)).plays
  have ha : playable la held (playAt ls k) = playAt ls k := by
    cases hy : playAt ls k with
    | none => rfl
    | some x =>
      exact stepAsked_proposed_playable dep la c hk p r n now (d.block b) (d.reported b)
        (playAt_mem hy)
  have hp := unifiedTightSolution_plays_at_asked_step dep la c kn p la r hmem hbn he
  change _ = if d.asked b < d.out k then playable la held (playAt ls k) else none at hp
  rw [hp, ha]
  dsimp only [checkRequested]
  by_cases ht : d.asked b < d.out k
  · rw [ite_eq_left ht, ite_eq_left ht]
    exact checkBlock_agrees cfg tp h st now r (d.first b) (d.first (b+1) - d.first b)
      (d.reported b) (fun x => (playable la held (some x)).isSome) k hmem
  · rw [ite_eq_right ht, ite_eq_right ht]
    simp [InputCheck.agrees]

variable [Fintype H]

def outputCheck (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
    (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : InputCheck :=
  let b := ((unifiedWorld dep p).speaker r).blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  checkRequested dep la c kn p r k b n

theorem outputCheck_agrees (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    (outputCheck dep la c hk p r k).agrees
      ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r k) := by
  let d := (unifiedWorld dep p).speaker r
  have h := Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r
    (d.blockOf k))
  exact checkRequested_agrees dep la c hk p r k _ _ (d.mem_blockOf k) h.1 h.2

/-- A failed timing check is now definitive even after a gap. -/
def InputCheck.minimum : InputCheck → ℕ
  | .fresh none => 0
  | _ => 1

def InputCheck.maximum (s : InputCheck) : ℕ := s.minimum

theorem InputCheck.mute_eq {s : InputCheck} {y : Option ℝ} (h : s.agrees y) :
    s.minimum = if y = none then 1 else 0 := by
  cases s with
  | late | stale => cases y <;> simp_all [agrees, minimum]
  | fresh q => cases q <;> cases y <;> simp_all [agrees, minimum]

theorem InputCheck.mute_bounds {s : InputCheck} {y : Option ℝ} (h : s.agrees y) :
    s.minimum ≤ (if y = none then 1 else 0) ∧
      (if y = none then 1 else 0) ≤ s.maximum :=
  ⟨(mute_eq h).le, (mute_eq h).ge⟩

/-- Pointwise bounds from the decision inputs, including the whole-frame
resume correction only on the upper side. -/
theorem missedAt_input_bounds (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la r
    let s := outputCheck dep la c hk p r k
    s.minimum ≤ missedAt f k ∧ missedAt f k ≤ s.maximum + extraCapAt dep w r f k := by
  intro w f s
  have hb := InputCheck.mute_bounds (outputCheck_agrees dep la c hk p r k)
  refine ⟨hb.1.trans ?_, (unifiedTightSolution_missedAt_le_resume dep la c hk p r k).trans
    (Nat.add_le_add_right hb.2 _)⟩
  change (if f k = none then 1 else 0) ≤ missedAt f k
  split
  · rename_i hy
    rw [missedAt_of_none hy]
  · exact Nat.zero_le _

/-- Per-second input charges averaged over speakers and the original
unconditional prior. -/
def inputRate (dep : Deployment H R) (charge : UnifiedSpace H R → Fin R → ℕ → ℕ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs (fun r k => charge p r k) T ∂unifiedMeasure

omit [Fintype H] in
theorem inputRate_mono (dep : Deployment H R)
    {a b : UnifiedSpace H R → Fin R → ℕ → ℕ}
    (h : ∀ p r k, a p r k ≤ b p r k) : inputRate dep a ≤ inputRate dep b := by
  unfold inputRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  unfold World.accruedOutputs
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split
  · exact Nat.cast_le.mpr (h p r k)
  · exact le_rfl

/-- Two-sided bounds for the controller's actual missed samples per second
without assumed mute, delivery, cache or synchronization rates. The checks
still depend on the causal state, including the previous proposal. -/
theorem unifiedTightSolution_longRun_missed_input_bounds (dep : Deployment H R)
    (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) :
    let missed := tightOutputRate dep la c kn (fun _ _ f k => missedAt f k)
    inputRate dep (fun p r k => (outputCheck dep la c hk p r k).minimum) ≤ missed ∧
    missed ≤ inputRate dep (fun p r k =>
      let w := unifiedWorld dep p
      let f := (unifiedTightSolution dep la c kn).plays w la r
      (outputCheck dep la c hk p r k).maximum + extraCapAt dep w r f k) := by
  let m := fun (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) =>
    missedAt ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r) k
  exact ⟨inputRate_mono dep (b := m) fun p r k => (missedAt_input_bounds dep la c hk p r k).1,
    inputRate_mono dep (a := m) fun p r k => (missedAt_input_bounds dep la c hk p r k).2⟩

end Unisono.Solutions.Tight
