-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightMutes
public import Unisono.Solutions.Adaptive.UnifiedTightResume
public import Unisono.Spec.PlaybackBlocks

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

set_option linter.concreteInstances false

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

theorem availablePosition_spec (u : ℝ) (ctrl : Playout ℝ) (target : ℝ) (last : Option (PlayMemory ℝ)) (k : ℕ)
    (cache guard : ℝ → Bool) (hs : ∀ x, guard x → cache x) :
    let a := availablePosition u ctrl target last k cache
    let b := (playSampleStep u ctrl guard target last k).2
    (b.isSome → a.isSome) ∧ (∀ x, a = some x → guard x → b.isSome) := by
  cases last with
  | none =>
    simp only [availablePosition, playSampleStep]
    split_ifs <;> simp_all
  | some last =>
    rcases last with ⟨i,x,v⟩
    simp only [availablePosition, playSampleStep]
    split_ifs <;> simp_all

open Unisono.Solutions.Adaptive.UnifiedBoundKernel (staticPrice)

/-- Squaring the rationalized root gives the marginal price test.
The sign check on the right is essential for the reverse implication. -/
private theorem lagPrice_iff {x l q b : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l)
    (hq : 0 ≤ q) (hb : 0 < b) :
    let s := Real.sqrt (l * l + (q + q) * (b + b))
    x * (l + s) ≤ b + b ↔ x * (l + q * x) ≤ b := by
  intro s
  have hs : 0 ≤ x * s := mul_nonneg hx (Real.sqrt_nonneg _)
  have he : (b + b - x * l)^2 - (x * s)^2 = 4 * b * (b - x * (l + q * x)) := by
    rw [mul_pow x s, show s^2 = l*l + (q+q)*(b+b) from Real.sq_sqrt (by positivity)]
    ring
  have hp : 0 < 4 * b := by positivity
  rw [mul_add, ← le_sub_iff_add_le']
  constructor
  · intro h
    have hpos := sub_nonneg.mpr (pow_le_pow_left₀ hs h 2)
    rw [he] at hpos
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos hp)
  · intro h
    have hpos := mul_nonneg hp.le (sub_nonneg.mpr h)
    rw [← he] at hpos
    have hxl : x * l ≤ b :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hq hx)) hx).trans h
    exact (sq_le_sq₀ hs (sub_nonneg.mpr (hxl.trans (le_add_of_nonneg_right hb.le)))).mp
      (sub_nonneg.mp hpos)

/-- Zero budget disables a paid lag. Otherwise use the entire gate when
both delay prices vanish. No division by a zero price is necessary. -/
theorem restartLag_iff {x g l q b : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (hq : 0 ≤ q) (hb : 0 ≤ b) :
    x ≤ restartLag g l q b ↔ x ≤ g ∧ x * (l + q * x) ≤ b ∧ (b = 0 → x = 0) := by
  rcases hb.eq_or_lt with he | hp
  · subst b
    have hz : restartLag g l q 0 = 0 := by
      have h : AlgScalar.lt (0 : ℝ) 0 ≠ true := fun e => (lt_irrefl _) (of_decide_eq_true e)
      unfold restartLag
      exact ite_eq_right h
    rw [hz]
    refine ⟨fun h => ?_, fun h => (h.2.2 rfl).le⟩
    rw [le_antisymm h hx]
    exact ⟨hg, by rw [zero_mul], fun _ => rfl⟩
  let s := Real.sqrt (l*l + (q+q)*(b+b))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hform : restartLag g l q b =
      if AlgScalar.lt 0 (l+s) then min g ((b+b)/(l+s)) else g := by
    unfold restartLag
    rw [ite_eq_left (show AlgScalar.lt (s0 : ℝ) b = true from decide_eq_true hp)]
    rfl
  have hh : x * (l+s) ≤ b+b ↔ x * (l + q*x) ≤ b := lagPrice_iff hx hl hq hp
  rw [hform, ← hh]
  simp only [ne_of_gt hp, false_implies, and_true]
  rcases (add_nonneg hl hs).eq_or_lt with he | hd
  · have hn : AlgScalar.lt 0 (l+s) ≠ true :=
      fun h => (not_lt.mpr he.ge) (of_decide_eq_true h)
    rw [ite_eq_right hn, ← he, mul_zero, and_iff_left (add_nonneg hb hb)]
  rw [ite_eq_left (show AlgScalar.lt 0 (l+s) = true from decide_eq_true hd), le_min_iff,
    le_div_iff₀ hd]

private theorem lagQuadratic_nonneg (R : ℕ) (c : Weights) :
    0 ≤ staticPrice R (EvalWeights.ofWeights c) := by
  change 0 ≤ (c.tracking : ℝ) + (c.sync : ℝ) * (((R-1 : ℕ) : ℝ) / (max 1 R : ℕ))
  positivity

/-- Characterize every integer lag inside the receiver's retry limit.
This is a price test on the proposed lag. The guard still decides
whether the cached audio can be played at that position. -/
theorem tightParams_lagFrames_iff (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (n : ℕ) :
    let p := tightParamsOfDeployment dep la c kn
    let g := kn.lqrGateFrac * p.syncErrGate
    let b := kn.speedBound * (c.missed * dep.rate)
    let q := staticPrice R (EvalWeights.ofWeights c)
    let x := n / dep.rate
    n ≤ p.playout.lagFrames ↔ x ≤ g ∧ x * (c.latency + q*x) ≤ b ∧ (b = 0 → x = 0) := by
  intro p g b q x
  have hg : 0 ≤ g := mul_nonneg hk.lqrGateFrac_pos.le (tightParams_syncErrGate_nonneg dep la c hk)
  have hl : 0 ≤ (c.latency : ℝ) := c.latency.coe_nonneg
  have hq : 0 ≤ q := lagQuadratic_nonneg R c
  have hb : 0 ≤ b := mul_nonneg hk.speedBound_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  let d := restartLag g (c.latency : ℝ) q b
  have hd : 0 ≤ d := (restartLag_iff le_rfl hg hl hq hb).mpr
    ⟨hg, by rw [zero_mul]; exact hb, fun _ => rfl⟩
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  change n ≤ ⌊dep.rate * d⌋₊ ↔ _
  rw [Nat.le_floor_iff (mul_nonneg dep.rate_pos.le hd), mul_comm dep.rate,
    ← div_le_iff₀ dep.rate_pos]
  exact restartLag_iff hx hg hl hq hb

/-- Bound the extra lag relative to the first, speed-clipped proposal.
If neither attempt plays, there is no position change to charge here.
The missed frame is counted separately by the input check. -/
theorem playSampleStep_retry_lag (u : ℝ) (ctrl : Playout ℝ) (target : ℝ) (guard : ℝ → Bool)
    (i k : ℕ) (z v : ℝ) (h : k ≠ i + 1) :
    let lo := z + (1 + u)
    let hi := z + ((k - i : ℕ) : ℝ) * (1 + u)
    let a := max lo (min hi target)
    let y := (playSampleStep u ctrl guard target (some (i,z,v)) k).2.getD a
    max 0 (a - y) ≤ (ctrl.lagFrames : ℝ) := by
  intro lo hi a y
  have hn : (0 : ℝ) ≤ ctrl.lagFrames := Nat.cast_nonneg _
  let b := resumeFallback ctrl.lagFrames lo hi target
  have hab : a - b ≤ (ctrl.lagFrames : ℝ) := by
    have hb : lo ≤ b := le_max_left _ _
    have ht : target - ctrl.lagFrames ≤ b := by
      change target - ctrl.lagFrames ≤ max lo (max 0
        (if AlgScalar.lt hi target then target else target - ctrl.lagFrames))
      refine le_max_of_le_right (le_max_of_le_right ?_)
      split
      · exact sub_le_self target hn
      · exact le_rfl
    exact sub_le_iff_le_add'.mpr (max_le (hb.trans (le_add_of_nonneg_right hn))
      ((min_le_right hi target).trans (sub_le_iff_le_add.mp ht)))
  refine max_le hn ?_
  unfold y
  simp only [playSampleStep, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
  change a - (if guard a then (some (k,a,(0 : ℝ)), some a) else
    if guard b then (some (k,b,(0 : ℝ)), some b) else (some (i,z,v), none)).2.getD a ≤ _
  split_ifs
  · exact (sub_self a).le.trans hn
  · exact hab
  · exact (sub_self a).le.trans hn

/-- At any gap the additional nominal delay incurred by a retry is
inside both the timing gate and the marginal price budget. This bounds
the immediate command, without predicting how long the delay will last. -/
theorem tightParams_retry_price (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
    (target : ℝ) (guard : ℝ → Bool) (i k : ℕ) (z v : ℝ) (h : k ≠ i + 1) :
    let p := tightParamsOfDeployment dep la c kn
    let a := max (z + (1 + kn.speedBound))
      (min (z + ((k - i : ℕ) : ℝ) * (1 + kn.speedBound)) target)
    let y := (playSampleStep kn.speedBound p.playout guard target (some (i,z,v)) k).2.getD a
    let d := max 0 (a - y) / dep.rate
    let q := staticPrice R (EvalWeights.ofWeights c)
    d ≤ kn.lqrGateFrac * p.syncErrGate ∧
      d * (c.latency + q*d) ≤ kn.speedBound * (c.missed * dep.rate) := by
  intro p a y d q
  let x := (p.playout.lagFrames : ℝ) / dep.rate
  have hx := (tightParams_lagFrames_iff dep la c hk p.playout.lagFrames).mp le_rfl
  have hd : 0 ≤ d := div_nonneg (le_max_left _ _) dep.rate_pos.le
  have hdx : d ≤ x := div_le_div_of_nonneg_right
    (playSampleStep_retry_lag kn.speedBound p.playout target guard i k z v h) dep.rate_pos.le
  have hq : 0 ≤ q := lagQuadratic_nonneg R c
  exact ⟨hdx.trans hx.1, (mul_le_mul hdx
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdx hq))
    (add_nonneg c.latency.coe_nonneg (mul_nonneg hq hd)) (hd.trans hdx)).trans hx.2.1⟩

/-- At a gap, the clipped and full target are still possible. When
the target is within the ceiling, a retry can also use the priced lag,
subject to monotonicity, nonnegativity and the same guard. -/
theorem playSampleStep_resume_iff (u : ℝ) (ctrl : Playout ℝ) (target : ℝ) (guard : ℝ → Bool)
    (i k : ℕ) (z v : ℝ) (h : k ≠ i + 1) :
    let lo := z + (1 + u)
    let hi := z + ((k - i : ℕ) : ℝ) * (1 + u)
    (playSampleStep u ctrl guard target (some (i,z,v)) k).2.isSome ↔
      guard (max lo (min hi target)) ∨ guard (max lo (max 0 target)) ∨
        target ≤ hi ∧ guard (max lo (max 0 (target - ctrl.lagFrames))) := by
  intro lo hi
  simp only [playSampleStep, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
  let a := max lo (min hi target)
  let b := resumeFallback ctrl.lagFrames lo hi target
  have eq : (if guard a then (some (k,a,(0 : ℝ)), some a) else
        if guard b then (some (k,b,(0 : ℝ)), some b) else (some (i,z,v), none)).2.isSome ↔
      guard a ∨ guard b := by
    split_ifs <;> simp_all
  refine eq.trans ?_
  change guard a ∨ guard (max lo (max 0
    (if AlgScalar.lt hi target then target else target - ctrl.lagFrames))) ↔ _
  rcases lt_or_ge hi target with ht | ht
  · rw [ite_eq_left (show AlgScalar.lt hi target = true from decide_eq_true ht)]
    simp only [not_le.mpr ht, false_and, or_false, a]
  rw [ite_eq_right (show AlgScalar.lt hi target ≠ true from
    fun hx => (not_lt.mpr ht) (of_decide_eq_true hx))]
  simp only [a, min_eq_right ht, ht, true_and]
  rcases le_total target 0 with hn | hn
  · have he : target - ctrl.lagFrames ≤ 0 :=
      (sub_le_self target (Nat.cast_nonneg _)).trans hn
    rw [max_eq_left he, max_eq_left hn, or_self]
  · rw [max_eq_right hn, ← or_assoc, or_self]

private theorem candidateFailure_agrees (u : ℝ) (ctrl : Playout ℝ) (target : ℝ) (last : Option (PlayMemory ℝ)) (k : ℕ)
    (cache delivered guard beforePrice : ℝ → Bool) (hs : ∀ x, guard x → cache x) :
    InputCheck.agrees (.fresh (candidateFailure u ctrl target last k cache delivered guard beforePrice))
      (playSampleStep u ctrl guard target last k).2 := by
  obtain ⟨h₁,h₂⟩ := availablePosition_spec u ctrl target last k cache guard hs
  unfold candidateFailure InputCheck.agrees
  cases hx : availablePosition u ctrl target last k cache with
  | none =>
    have hn : ¬ (playSampleStep u ctrl guard target last k).2.isSome :=
      fun h => by have := h₁ h; simp [hx] at this
    split_ifs <;> simp [hn]
  | some x =>
    have he : (availablePosition u ctrl target last k guard).isSome =
        (playSampleStep u ctrl guard target last k).2.isSome := rfl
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
    (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (start k : ℕ) : Option (PlayMemory ℝ) :=
  let init := assocGet st.lastPlayed r none
  match st.capRef with
  | none => init
  | some (ref, read, _) =>
    runPlayStep tp.knobs.speedBound tp.playout
      (guardedAt cfg tp h st r orig ref read)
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
    let g := guardedAt cfg tp h st r orig ref read
    let t := stepAskedTarget cfg tp h st r orig ref read
    let u := tp.knobs.speedBound
    let ctrl := tp.playout
    let init := assocGet st.lastPlayed r none
    let last := runPlayStep u ctrl g t start init j
    let k := start + j
    let why := candidateFailure u ctrl (t k) last k (candPlayableK tp.lookahead st.held)
      delivered (g k last) (stepAskedGuard cfg tp h st r orig ref read k)
    let res := foldPlayStep u ctrl g t (init, []) (List.range' start len)
    InputCheck.agrees (.fresh why) (playAt res.2.reverse k) := by
  intro g t u ctrl init last k why res
  obtain ⟨_,emitted,he,_,hplay⟩ := foldPlayStep_range' u ctrl g t start len init []
  change res.2.reverse = _ at he
  rw [he, List.reverse_nil, List.nil_append, hplay j hj]
  refine candidateFailure_agrees u ctrl (t k) last k _ delivered (g k last) (stepAskedGuard cfg tp h st r orig ref read k) ?_
  intro x hx
  unfold g guardedAt entryGuard stepAskedGuard at hx
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx).1).1

theorem checkBlock_agrees [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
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
def checkRequested [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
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

private theorem checkRequested_agrees [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (la : ℕ+) (c : Weights)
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

def outputCheck [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
    (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : InputCheck :=
  let b := ((unifiedWorld dep p).speaker r).blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  checkRequested dep la c kn p r k b n

theorem outputCheck_agrees [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (la : ℕ+) (c : Weights)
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
theorem missedAt_input_bounds [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (la : ℕ+) (c : Weights)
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
def inputRate [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (charge : UnifiedSpace H R → Fin R → ℕ → ℕ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs (fun r k => charge p r k) T ∂unifiedMeasure

omit [Fintype H] in
theorem inputRate_mono [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R)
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
theorem unifiedTightSolution_longRun_missed_input_bounds [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R)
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
