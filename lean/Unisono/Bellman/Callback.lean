-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Commands
public import Unisono.Bellman.Refresh
import Unisono.Solutions.Adaptive.UnifiedTightDecomp

/-!
# Playback credit at a callback

Use the first decision and the cache at the request. A positive check
covers the velocity range of every subsequent regulated sample. Charge
all unverified slots. An internal interruption requires a commanded
stop. At entry, separate a missing command from a late request.
The former can be forecast from the local command history with a
single bounded state and a constant cumulative undercharge.
The actual device deadline is applied outside the receiver.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Callback
open MeasureTheory Filter Finset
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.TraceObjectives
open Unisono.Solutions.Adaptive (playAt block_le)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

theorem cache {la : ℕ} {held : List (ℕ × ℕ)} {x y z : ℝ}
    (ha : 0 < la) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : cachedSpan la held x z) : candPlayableK la held y := by
  obtain ⟨iv,hiv,h⟩ := List.any_eq_true.mp h
  have hlim : iv.1 ≤ ⌊x⌋₊ - (la-1) ∧ ceilSlots z + la ≤ iv.2 := of_decide_eq_true h
  rw [ceilSlots_eq] at hlim
  have hy := hx.trans hxy
  have hlo := Nat.floor_mono hxy
  have hhi : ⌊y⌋₊ ≤ ⌈z⌉₊ :=
    Nat.cast_le.mp ((Nat.floor_le hy).trans (hyz.trans (Nat.le_ceil z)))
  have hneg : AlgScalar.lt y s0 ≠ true := fun ht => hy.not_gt (of_decide_eq_true ht)
  rw [candPlayableK,ite_eq_right hneg,candWindow,candPlayableLoop_eq_true_iff]
  intro i hi
  refine List.any_eq_true.mpr ⟨iv,hiv,decide_eq_true ?_⟩
  change iv.1 ≤ ⌊y⌋₊ - (la-1) + i ∧ ⌊y⌋₊ - (la-1) + i < iv.2
  change i ≤ ⌊y⌋₊ - (⌊y⌋₊ - (la-1)) + (if AlgScalar.lt (AlgScalar.ofNat ⌊y⌋₊) y then la else la-1) at hi
  split at hi
  next hf =>
    have hlt : ⌊y⌋₊ < ⌈z⌉₊ := Nat.cast_lt.mp
      ((show (⌊y⌋₊ : ℝ) < y from of_decide_eq_true hf).trans_le (hyz.trans (Nat.le_ceil z)))
    omega
  · omega

/-- The delay calculated by this callback, measured at a fractional
source position. Both clocks are affine inside the calculation. -/
def age (base slope dt ref read : ℝ) (k : ℕ) (x : ℝ) :=
  base + slope * (k * dt) - (read + (x - ref) * dt)

private theorem along {base slope dt ref read x a b v : ℝ} {k j n : ℕ}
    (hj : j ≤ n) (ha : age base slope dt ref read k x ∈ Set.Icc a b)
    (hb : age base slope dt ref read (k+n) (x+n*v) ∈ Set.Icc a b) :
    age base slope dt ref read (k+j) (x+j*v) ∈ Set.Icc a b := by
  let f := age base slope dt ref read
  let m := (slope-v)*dt
  have line (i : ℕ) : f (k+i) (x+i*v) = f k x + i*m := by
    unfold f age m
    rw [Nat.cast_add]
    ring
  change f (k+j) (x+j*v) ∈ Set.Icc a b
  change f (k+n) (x+n*v) ∈ Set.Icc a b at hb
  change f k x ∈ Set.Icc a b at ha
  rw [line] at hb ⊢
  have h : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
  rcases le_total 0 m with hp | hp
  · exact ⟨ha.1.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp)),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hp)).trans hb.2⟩
  · exact ⟨hb.1.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right h hp)),
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hp)).trans ha.2⟩

private theorem inside {base slope dt ref read x a b u y : ℝ} {k j n : ℕ}
    (hd : 0 ≤ dt) (hj : j ≤ n) (hy : y ∈ Set.Icc (x+j*(1-u)) (x+j*(1+u)))
    (ha : age base slope dt ref read k x ∈ Set.Icc a b)
    (hl : age base slope dt ref read (k+n) (x+n*(1-u)) ∈ Set.Icc a b)
    (hr : age base slope dt ref read (k+n) (x+n*(1+u)) ∈ Set.Icc a b) :
    age base slope dt ref read (k+j) y ∈ Set.Icc a b := by
  have hanti : Antitone (age base slope dt ref read (k+j)) :=
    fun _ _ h => sub_le_sub_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (sub_le_sub h le_rfl) hd)) _
  exact ⟨(along hj ha hr).1.trans (hanti hy.2), (hanti hy.1).trans (along hj ha hl).2⟩

variable {H : Type} {R : ℕ} [DecidableEq H]

section Guard
variable (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) (st : AlgState H R ℝ)
  (r : Fin R) (orig : ℝ) (ref : ℕ) (read : ℝ)

local notation "raw" => stepAskedGuard cfg p h st r orig ref read
local notation "sp" => stepAskedSyncPair cfg h st orig
def selected (x : ℝ) : ℝ :=
  if AlgScalar.lt x (AlgScalar.ofNat st.switchFrame)
  then sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
  else sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
local notation "level" => selected p st r
local notation "limit" => p.knobs.maxLat + p.knobs.lqrClampDur
local notation "gate" => p.knobs.lqrGateFrac * p.syncErrGate
local notation "delay" => age (sp).1 (sp).2 (1 / cfg.rate) ref read

theorem guard_iff (k : ℕ) (x : ℝ) :
    raw k x ↔ candPlayableK p.lookahead st.held x ∧
    delay k x ∈ Set.Icc (max 0 (level x - gate)) (min (limit) (level x + gate)) ∧
    |(ref : ℝ) - x| ≤ ((limit) + cfg.capBufDur) * cfg.rate ∧
    (st.switchFrame : ℝ) ≤ x + levelSwitchCooldown cfg p.knobs := by
  simp only [stepAskedGuard,Bool.and_eq_true]
  constructor
  · rintro ⟨hc,⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
    have ht : |delay k x - level x| ≤ gate := of_decide_eq_true h2
    have hl := abs_le.mp ht
    refine ⟨hc,⟨max_le (of_decide_eq_true h0) ?_,le_min (of_decide_eq_true h1) ?_⟩,
      of_decide_eq_true h3,of_decide_eq_true h4⟩ <;> linarith only [hl.1,hl.2]
  · rintro ⟨hc,⟨hlo,hhi⟩,h3,h4⟩
    have lo := max_le_iff.mp hlo
    have hi := le_min_iff.mp hhi
    have ht : |delay k x - level x| ≤ gate := abs_le.mpr
      ⟨by linarith only [lo.2],by linarith only [hi.2]⟩
    exact ⟨hc,⟨⟨⟨decide_eq_true lo.1,decide_eq_true hi.1⟩,decide_eq_true ht⟩,
      decide_eq_true h3⟩,decide_eq_true h4⟩

/-- A single held interval fills the interior. On that interval the
old/new delay selector is constant and the timing tests are convex. -/
theorem sweep {u x : ℝ} {k j n : ℕ} {y : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hr : 0 < cfg.rate) (hla : 0 < p.lookahead)
    {sw : ℕ} (hsw : sw = st.switchFrame ∨ st.prevLevels = st.levels)
    (ok : sweepCheck u p.lookahead sw st.held raw k n x = .ready)
    (hj : j ≤ n) (hy : y ∈ Set.Icc (x+j*(1-u)) (x+j*(1+u))) : raw (k+j) y := by
  let z := x+n*(1+u)
  have hz : y ≤ z := hy.2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by linarith only [hu])))
  have hx : x ≤ y :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hu'.le))).trans hy.1
  have hw : x ≤ x+n*(1-u) ∧ x+n*(1-u) ≤ z :=
    ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hu'.le)),
     add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hu]) (Nat.cast_nonneg n))⟩
  unfold sweepCheck at ok
  dsimp only at ok
  split at ok
  · contradiction
  next hcache =>
  have hspan : cachedSpan p.lookahead st.held x z := by
    simp at hcache
    exact hcache
  split at ok
  · contradiction
  next hswitch =>
  have same (w : ℝ) (hwx : x ≤ w) (hwz : w ≤ z) : level w = level x := by
    rcases hsw with rfl | heq
    · have iff : AlgScalar.lt w (AlgScalar.ofNat st.switchFrame) = true ↔
          AlgScalar.lt x (AlgScalar.ofNat st.switchFrame) = true := by
        refine ⟨fun ht => decide_eq_true (hwx.trans_lt (of_decide_eq_true ht)),fun ht => ?_⟩
        apply decide_eq_true
        exact lt_of_not_ge fun he => hswitch
          (Bool.and_eq_true_iff.mpr ⟨ht,decide_eq_true (he.trans hwz)⟩)
      unfold selected
      simp only [iff]
    · simp only [selected,heq,ite_self]
  split at ok
  next hg =>
    have test := (guard_iff cfg p h st r orig ref read)
    simp only [Bool.and_eq_true] at hg
    have g₀ := (test k x).mp hg.1.1
    have g₁ := (test (k+n) (x+n*(1-u))).mp hg.1.2
    have g₂ := (test (k+n) z).mp hg.2
    rw [same _ hw.1 hw.2] at g₁
    rw [same z (hx.trans hz) le_rfl] at g₂
    apply (test _ _).mpr
    rw [same y hx hz]
    refine ⟨cache hla (candPlayableK_window hla g₀.1).1 hx hz hspan,
      inside (one_div_nonneg.mpr hr.le) hj hy g₀.2.1 g₁.2.1 g₂.2.1,?_,
      g₀.2.2.2.trans (add_le_add hx le_rfl)⟩
    exact abs_le.mpr ⟨(abs_le.mp g₂.2.2.1).1.trans (sub_le_sub_left hz _),
      (sub_le_sub_left hx _).trans (abs_le.mp g₀.2.2.1).2⟩
  · contradiction

/-- When the swept interval crosses a change of deadline, the two
constant-deadline proofs cover either side, including the switch itself. -/
private theorem region {x y : ℝ} {k j n : ℕ}
    (hu : 0 ≤ p.knobs.speedBound) (hu' : p.knobs.speedBound < 1)
    (hr : 0 < cfg.rate) (hla : 0 < p.lookahead)
    (ok : callbackSweep cfg p h st r orig ref read k n x = .ready)
    (hj : j ≤ n) (hy : y ∈ Set.Icc (x+j*(1-p.knobs.speedBound)) (x+j*(1+p.knobs.speedBound))) :
    raw (k+j) y := by
  unfold callbackSweep at ok
  dsimp only at ok
  split at ok
  · split at ok
    next both =>
      by_cases ht : AlgScalar.lt y (AlgScalar.ofNat st.switchFrame) = true
      · have g := sweep cfg p h {st with levels := st.prevLevels} r orig ref read hu hu' hr hla
          (sw := 0) (Or.inr rfl) both.1 hj hy
        simpa only [stepAskedGuard,stepAskedSyncPair,ht,↓reduceIte] using g
      · have g := sweep cfg p h {st with prevLevels := st.levels} r orig ref read hu hu' hr hla
          (sw := 0) (Or.inr rfl) both.2 hj hy
        simpa only [stepAskedGuard,stepAskedSyncPair,ht,Bool.false_eq_true,↓reduceIte] using g
    · contradiction
  · exact sweep cfg p h st r orig ref read hu hu' hr hla (Or.inl rfl) ok hj hy

end Guard

/-- The next sample is chosen by the actual regulator with the incoming
pace. Use only its speed projection to keep the induction invariant. -/
private theorem run {u x : ℝ} (hu : 0 ≤ u) (ctrl : Playout ℝ)
    (g : ℕ → Option (PlayMemory ℝ) → ℝ → Bool) (t : ℕ → ℝ) (init : Option (PlayMemory ℝ))
    (k n : ℕ) (first : (playSampleStep u ctrl (g k init) (t k) init k).2 = some x)
    (accept : ∀ i < n, ∀ y v z, z ∈ Set.Icc (x+↑(i+1)*(1-u)) (x+↑(i+1)*(1+u)) →
      g (k+(i+1)) (some (k+i,y,v)) z)
    (j : ℕ) (hj : j ≤ n) :
    let last := runPlayStep u ctrl g t k init j
    let step := playSampleStep u ctrl (g (k+j) last) (t (k+j)) last (k+j)
    ∃ y v, step.2 = some y ∧ step.1 = some (k+j,y,v) ∧
      y ∈ Set.Icc (x+j*(1-u)) (x+j*(1+u)) := by
  induction j with
  | zero =>
    have h := (playSampleStep_props (ctrl := ctrl) hu (g k init) (t k) init k).1
    rw [first] at h
    obtain ⟨v,hv⟩ := h
    exact ⟨x,v,first,hv,by simp⟩
  | succ i ih =>
    obtain ⟨y,v,_,hl,hy⟩ := ih (by omega)
    have he : runPlayStep u ctrl g t k init (i+1) = some (k+i,y,v) := hl
    let a := regulatedPace u ctrl.gain v.1 (t (k+(i+1)) - (y+1))
    let z := y+1+a
    have low : -u ≤ a := le_max_left _ _
    have high : a ≤ u := max_le (neg_le_self hu) (min_le_left _ _)
    have hz : z ∈ Set.Icc (x+↑(i+1)*(1-u)) (x+↑(i+1)*(1+u)) := by
      unfold z
      rw [Nat.cast_add,Nat.cast_one]
      constructor <;> linarith only [hy.1,hy.2,low,high]
    have ok := accept i hj y v z hz
    dsimp only
    rw [he,playSampleStep,ite_eq_left (beq_iff_eq.mpr (Nat.add_assoc k i 1).symm)]
    dsimp only
    split
    · exact ⟨z,_,rfl,rfl,hz⟩
    next hno => exact False.elim (hno ok)

private theorem searchSweep_spec (test : ℕ → RunCheck) (fuel lo hi : ℕ) (hl : lo ≤ hi)
    (ok : lo = 0 ∨ test lo = .ready) :
    let n := searchSweep test lo hi fuel
    n ≤ hi ∧ (n = 0 ∨ test n = .ready) := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨hl,ok⟩
  | succ fuel ih =>
    rw [searchSweep]
    split
    · exact ⟨hl,ok⟩
    dsimp only
    split
    next h => exact ih _ _ (by omega) (Or.inr h)
    · obtain ⟨hb,ho⟩ := ih lo ((lo+hi)/2) (by omega) ok
      exact ⟨hb.trans (by omega),ho⟩

theorem sweptSteps_spec (test : ℕ → RunCheck) (n : ℕ) :
    sweptSteps test n ≤ n ∧ (sweptSteps test n = 0 ∨ test (sweptSteps test n) = .ready) := by
  unfold sweptSteps
  split
  next h => exact ⟨le_rfl,Or.inr h⟩
  · exact searchSweep_spec test _ _ _ (Nat.zero_le _) (Or.inl rfl)

private theorem run_add (u : ℝ) (ctrl : Playout ℝ)
    (g : ℕ → Option (PlayMemory ℝ) → ℝ → Bool) (t : ℕ → ℝ) (k : ℕ)
    (init : Option (PlayMemory ℝ)) (i j : ℕ) :
    runPlayStep u ctrl g t k init (i+j) =
      runPlayStep u ctrl g t (k+i) (runPlayStep u ctrl g t k init i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,runPlayStep,runPlayStep,ih,Nat.add_assoc k]

private theorem swept_run (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (ref : ℕ) (read : ℝ)
    (hu : 0 ≤ p.knobs.speedBound) (hu' : p.knobs.speedBound < 1)
    (hr : 0 < cfg.rate) (hla : 0 < p.lookahead)
    (init : Option (PlayMemory ℝ)) {k n : ℕ} {x : ℝ}
    (first : (playSampleStep p.knobs.speedBound p.playout
      (guardedAt cfg p h st r orig ref read k init)
      (stepAskedTarget cfg p h st r orig ref read k) init k).2 = some x)
    (ok : callbackSweep cfg p h st r orig ref read k n x = .ready)
    (j : ℕ) (hj : j ≤ n) :
    let g := guardedAt cfg p h st r orig ref read
    let t := stepAskedTarget cfg p h st r orig ref read
    let last := runPlayStep p.knobs.speedBound p.playout g t k init j
    (playSampleStep p.knobs.speedBound p.playout (g (k+j) last) (t (k+j)) last (k+j)).2.isSome := by
  intro g t last
  let u := p.knobs.speedBound
  have hg (i : ℕ) (hi : i < n) (y : ℝ) (v : ℝ × ℕ) (z : ℝ)
      (hz : z ∈ Set.Icc (x+↑(i+1)*(1-u)) (x+↑(i+1)*(1+u))) :
      g (k+(i+1)) (some (k+i,y,v)) z := by
    have hz' := region cfg p h st r orig ref read hu hu' hr hla ok (j := i+1) hi hz
    simp only [g,guardedAt,entryGuard,hz',Option.any_some,Nat.add_assoc,beq_self_eq_true,
      Bool.true_or,Bool.true_and]
  obtain ⟨y,_,hy,_⟩ := run hu p.playout g t init k n first hg j hj
  exact Option.isSome_iff_exists.mpr ⟨y,hy⟩

/-- A run can start in the middle of the callback, after a mute or a
late prefix. Keep the actual incoming velocity and entry decision at i. -/
theorem proposed_reach [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (k len : ℕ) (rep : ℝ)
    (hu : 0 ≤ p.knobs.speedBound) (hu' : p.knobs.speedBound < 1)
    (hr : 0 < cfg.rate) (hla : 0 < p.lookahead) {i : ℕ} (hi : i < len) {x : ℝ}
    (first : playAt (stepAsked cfg p h st now r (List.range' k len) rep).plays (k+i) = some x)
    (j : ℕ) (hj : j < callbackReach cfg p h st r
      (stepAskedOrig1 cfg p st now r (List.range' k len) rep) (k+i) (k+len) x) :
    i+j < len ∧
    (playAt (stepAsked cfg p h st now r (List.range' k len) rep).plays (k+i+j)).isSome := by
  by_cases hj0 : j = 0
  · subst j
    exact ⟨hi,Option.isSome_iff_exists.mpr ⟨x,first⟩⟩
  let orig := stepAskedOrig1 cfg p st now r (List.range' k len) rep
  let init := assocGet st.lastPlayed r none
  have eq := stepAsked_eq_foldPlayStep cfg p h st now r (List.range' k len) rep
  dsimp only at eq
  split at eq
  next ref read _ _ _ hc =>
    let g := guardedAt cfg p h st r orig ref read
    let t := stepAskedTarget cfg p h st r orig ref read
    let test := fun n => callbackSweep cfg p h st r orig ref read (k+i) n x
    let count := k+len-(k+i+1)
    rw [callbackReach,hc] at hj
    change j < sweptSteps test count + 1 at hj
    obtain ⟨hle,hok⟩ := sweptSteps_spec test count
    have hj' : i+j < len := by unfold count at *; omega
    have ok := hok.resolve_left (by omega)
    obtain ⟨emitted,hs,_,hp⟩ :=
      (foldPlayStep_range' p.knobs.speedBound p.playout g t k len init []).2
    rw [eq.2,hs,List.reverse_nil,List.nil_append,hp i hi] at first
    refine ⟨hj',?_⟩
    rw [eq.2,hs,List.reverse_nil,List.nil_append,Nat.add_assoc,hp _ hj',run_add,← Nat.add_assoc]
    exact swept_run cfg p h st r orig ref read hu hu' hr hla _ first ok j (by omega)
  · rw [eq.2] at first
    contradiction

/-- This is a statement about the actual list of proposals, including
entry rejection and the carried velocity. No readiness premise remains
on any sample after the first decision. -/
theorem proposed [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (k len : ℕ) (rep : ℝ)
    (hu : 0 ≤ p.knobs.speedBound) (hu' : p.knobs.speedBound < 1)
    (hr : 0 < cfg.rate) (hla : 0 < p.lookahead)
    (ok : callbackCheck cfg p h st now r
      (stepAskedOrig1 cfg p st now r (List.range' k len) rep) k len = .ready)
    (j : ℕ) (hj : j < len) :
    (playAt (stepAsked cfg p h st now r (List.range' k len) rep).plays (k+j)).isSome := by
  let orig := stepAskedOrig1 cfg p st now r (List.range' k len) rep
  let init := assocGet st.lastPlayed r none
  let u := p.knobs.speedBound
  have eq := stepAsked_eq_foldPlayStep cfg p h st now r (List.range' k len) rep
  dsimp only at eq
  unfold callbackCheck at ok
  split at ok
  next hh =>
    obtain ⟨hf,hb⟩ := Bool.and_eq_true_iff.mp hh
    cases hc : st.capRef with
    | none => simp only [hc] at ok; contradiction
    | some a =>
      obtain ⟨ref,read,lat⟩ := a
      rw [hf,hb,hc] at eq
      rw [hc] at ok
      let g := guardedAt cfg p h st r orig ref read
      let t := stepAskedTarget cfg p h st r orig ref read
      have he := (foldPlayStep_range' u p.playout g t k len init []).2
      obtain ⟨emitted,hs,_,hp⟩ := he
      rw [eq.2,hs,List.reverse_nil,List.nil_append,hp j hj]
      dsimp only at ok
      split at ok
      · contradiction
      next x hfirst =>
        exact swept_run cfg p h st r orig ref read hu hu' hr hla init hfirst ok j (by omega)
  · contradiction

/-- Up to the first accepted sample the live state equals the incoming
state. Consequently the fixed-state test detects exactly the blocks
that issue at least one command. -/
private theorem no_offer {u : ℝ} (hu : 0 ≤ u) (ctrl : Playout ℝ)
    (g : ℕ → Option (PlayMemory ℝ) → ℝ → Bool) (t : ℕ → ℝ)
    (start len : ℕ) (init : Option (PlayMemory ℝ)) :
    ((List.range' start len).any fun k =>
      (playSampleStep u ctrl (g k init) (t k) init k).2.isSome) = false ↔
    ∀ j < len, playAt (foldPlayStep u ctrl g t (init,[]) (List.range' start len)).2.reverse
      (start+j) = none := by
  let last := runPlayStep u ctrl g t start init
  let out (j : ℕ) (q : Option (PlayMemory ℝ)) :=
    (playSampleStep u ctrl (g (start+j) q) (t (start+j)) q (start+j)).2
  have same (j : ℕ) (h : ∀ i < j, out i init = none ∨ out i (last i) = none) :
      last j = init := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have he := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
      have hn := h j (Nat.lt_succ_self _)
      rw [he,or_self] at hn
      have hp := (playSampleStep_props (ctrl := ctrl) hu (g (start+j) init)
        (t (start+j)) init (start+j)).1
      unfold out at hn
      rw [hn] at hp
      change (playSampleStep u ctrl (g (start+j) (last j)) (t (start+j)) (last j) (start+j)).1 = _
      rw [he]
      exact hp
  have first : ((List.range' start len).any fun k =>
      (playSampleStep u ctrl (g k init) (t k) init k).2.isSome) = false ↔
      ∀ j < len, out j init = none := by
    rw [Bool.eq_false_iff,ne_eq,List.any_eq_true]
    constructor
    · intro hn j hj
      cases he : out j init with
      | none => rfl
      | some x => exact False.elim (hn ⟨start+j,List.mem_range'_1.mpr (by omega),
          Option.isSome_iff_exists.mpr ⟨x,he⟩⟩)
    · rintro h ⟨k,hk,hs⟩
      obtain ⟨hlo,hhi⟩ := List.mem_range'_1.mp hk
      have hm := h (k-start) (by omega)
      unfold out at hm
      rw [Nat.add_sub_cancel' hlo] at hm
      rw [hm] at hs
      contradiction
  obtain ⟨_,ls,he,_,hp⟩ := foldPlayStep_range' u ctrl g t start len init []
  rw [first,he,List.reverse_nil,List.nil_append]
  constructor
  · intro h j hj
    rw [hp j hj]
    change out j (last j) = none
    rw [same j (fun i hi => Or.inl (h i (hi.trans hj)))]
    exact h j hj
  · intro h j hj
    have hn (i : ℕ) (hi : i < len) : out i (last i) = none := (hp i hi).symm.trans (h i hi)
    rw [← same j (fun i hi => Or.inr (hn i (hi.trans hj)))]
    exact hn j hj

theorem callbackOffer_false_iff [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (k len : ℕ) (rep : ℝ)
    (hu : 0 ≤ p.knobs.speedBound) :
    callbackOffer cfg p h st now r (stepAskedOrig1 cfg p st now r (List.range' k len) rep) k len =
      false ↔ ∀ j < len, playAt (stepAsked cfg p h st now r (List.range' k len) rep).plays
        (k+j) = none := by
  have eq := stepAsked_eq_foldPlayStep cfg p h st now r (List.range' k len) rep
  dsimp only at eq
  cases hs : syncIsFresh cfg p.knobs h st now <;> cases hf : stepAskedFenceOk cfg p h st now <;>
    cases hc : st.capRef <;>
    simp only [callbackOffer,hs,hf,hc,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte] at eq ⊢
  all_goals first
    | rw [eq.2]; exact no_offer hu _ _ _ _ _ _
    | rw [eq.2]; exact iff_of_true trivial fun _ _ => rfl

variable [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (p : UnifiedSpace H R) (r : Fin R)

local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" => CodedSolution.plays (S) (W) la r
local notation "B" => AlgConfig.outBlock (AlgConfig.ofDeployment dep) r
local notation "D" => World.speaker (W) r

/-- The request is timely at the first slot. This physical fact is used
only to value the proposal. It is not an input to the controller. -/
def ready (b : ℕ) : Bool :=
  let h := dep.host r
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  let st := tightHostStateAt dep la c kn (W) la h n
  let now := ((W).clock h).read ((D).asked b)
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let start := (D).first b
  let orig := stepAskedOrig1 cfg tp st now r ((D).block b) ((D).reported b)
  decide ((D).asked b < (D).out start) &&
    decide (callbackCheck cfg tp h st now r orig start ((D).first (b+1)-start) = .ready)

private theorem accepted {b k : ℕ} (h : ready dep la c hk p r b) (hm : k ∈ (D).block b) :
    outputCheck dep la c hk p r k = .fresh none := by
  let d := D
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let host := dep.host r
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  let st := tightHostStateAt dep la c kn (W) la host n
  let now := ((W).clock host).read (d.asked b)
  let len := d.first (b+1) - d.first b
  let ls := List.range' (d.first b) len
  let held := ((S).states (W) la n).held host
  have hmem : k ∈ ls := hm
  obtain ⟨hlo,hhi⟩ := List.mem_range'_1.mp hmem
  have hb : d.blockOf k = b :=
    le_antisymm (block_le (d.mem_blockOf k) hm le_rfl) (block_le hm (d.mem_blockOf k) le_rfl)
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht : d.asked b < d.out k := h.1.trans_le (d.out_strictMono.monotone hlo)
  rw [outputCheck]
  dsimp only
  rw [hb,checkRequested]
  dsimp only
  rw [ite_eq_left ht]
  refine (checkBlock_agrees cfg tp host st now r (d.first b) len (d.reported b)
    (fun x => (playable la held (some x)).isSome) k hmem).mpr ?_
  have hplay := proposed cfg tp host st now r (d.first b) len (d.reported b)
    hk.speedBound_nonneg hk.speedBound_lt_one dep.rate_pos
    (lt_of_lt_of_le la.pos (le_max_right 1 la.val)) h.2 (k-d.first b) (by omega)
  rwa [Nat.add_sub_cancel' hlo] at hplay

/-- Every output in a certified network callback actually plays. -/
theorem played {b k : ℕ} (h : ready dep la c hk p r b) (hm : k ∈ (D).block b) :
    (F k).isSome :=
  (outputCheck_agrees dep la c hk p r k).mp (accepted dep la c hk p r h hm)

/-- Evaluate the cache test on the position issued for k, even if the
device later erases it. There is no credit for an absent proposal. -/
def reach (k : ℕ) : ℕ :=
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let b := (D).blockOf k
  let h := dep.host r
  let st := tightHostStateAt dep la c kn (W) la h (requestStep dep la c hk p r b)
  let now := ((W).clock h).read ((D).asked b)
  let orig := stepAskedOrig1 cfg tp st now r ((D).block b) ((D).reported b)
  match playAt (stepAsked cfg tp h st now r ((D).block b) ((D).reported b)).plays k with
  | none => 0
  | some x => callbackReach cfg tp h st r orig k ((D).first (b+1)) x

/-- The receiver commands the entire certified interval. The certificate
uses no information about whether the current request was timely. -/
theorem reach_issued (k : ℕ) (h : commandState dep la c hk p r (k+1)) :
    0 < reach dep la c hk p r k ∧ ∀ j < reach dep la c hk p r k,
      (D).blockOf (k+j) = (D).blockOf k ∧ commandState dep la c hk p r (k+j+1) := by
  let d := D
  let b := d.blockOf k
  let start := d.first b
  let len := d.first (b+1) - start
  let host := dep.host r
  let st := tightHostStateAt dep la c kn (W) la host (requestStep dep la c hk p r b)
  let now := ((W).clock host).read (d.asked b)
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let orig := stepAskedOrig1 cfg tp st now r (d.block b) (d.reported b)
  have hm : k ∈ List.range' start len := d.mem_blockOf k
  obtain ⟨hlo,hhi⟩ := List.mem_range'_1.mp hm
  rw [commandState_at_request dep la c hk p r (d.mem_blockOf k)] at h
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  rw [reach]
  dsimp only
  rw [hx]
  change 0 < callbackReach cfg tp host st r orig k (d.first (b+1)) x ∧
    ∀ j < callbackReach cfg tp host st r orig k (d.first (b+1)) x, _
  constructor
  · unfold callbackReach
    split <;> omega
  intro j hj
  have he : d.first (b+1) = start + len := by unfold len; omega
  have hi : start + (k-start) = k := Nat.add_sub_cancel' hlo
  have first : playAt (stepAsked cfg tp host st now r (List.range' start len)
      (d.reported b)).plays (start+(k-start)) = some x := by rw [hi]; exact hx
  have test := proposed_reach cfg tp host st now r start len (d.reported b)
    hk.speedBound_nonneg hk.speedBound_lt_one dep.rate_pos
    (la.pos.trans_le (le_max_right 1 la.val)) (i := k-start) (by omega) first j
  rw [hi,← he] at test
  obtain ⟨hlt,hp⟩ := test hj
  have hb : k+j ∈ d.block b := List.mem_range'_1.mpr (by change start ≤ _ ∧ _ < start+len; omega)
  refine ⟨le_antisymm (block_le (d.mem_blockOf _) hb le_rfl)
    (block_le hb (d.mem_blockOf _) le_rfl),?_⟩
  rw [commandState_at_request dep la c hk p r hb]
  exact hp

/-- Once the first sample reaches the device, every later deadline in
that callback is satisfied. Transport authorization follows from the
actual bounded receiver cache. -/
theorem reach_played (k : ℕ) (h : (F k).isSome) :
    0 < reach dep la c hk p r k ∧ ∀ j < reach dep la c hk p r k, (F (k+j)).isSome := by
  have e (i : ℕ) : (F i).isSome = (commandState dep la c hk p r (i+1) &&
      timelyState (D) (i+1)) := congrFun (commandState_played dep la c hk p r) (i+1)
  rw [e,Bool.and_eq_true] at h
  obtain ⟨hpos,hr⟩ := reach_issued dep la c hk p r k h.1
  refine ⟨hpos,fun j hj => ?_⟩
  obtain ⟨hb,hc⟩ := hr j hj
  rw [e,hc,Bool.true_and]
  have ht := h.2
  simp only [timelyState,Gap.previous,callbackClosed,hb,Bool.not_eq_true',
    decide_eq_false_iff_not,not_le] at ht ⊢
  exact ht.trans_le ((D).out_strictMono.monotone (Nat.le_add_right k j))

/-- Verified part of the joint playback credit. Even the final partial
block earns only the slots strictly before T. -/
def credit (T : Time) : ℝ≥0∞ :=
  c.missed * (W).accruedOutputs
    (fun i k => if ready dep la c hk p i (((W).speaker i).blockOf k) then 1 else 0) T

/-- The sign still requires a lower bound on accepted callback inputs
net of the joint debit. This comparison assumes no independence. -/
def margin : ℝ≥0∞ :=
  liminf (fun T => ((∫⁻ q, credit dep la c hk q T ∂unifiedMeasure) -
    charged dep la c kn T) / ENNReal.ofReal T) atTop

/-- Count a slot once, including a partial first or last callback.
A run witness is either the first command of a block or a new physical
start. Only its initiating command needs a device test. -/
def covered (k : ℕ) : Prop :=
  ready dep la c hk p r ((D).blockOf k) ∨
  ∃ i ≤ k, (i = (D).first ((D).blockOf i) ∨
      (commandState dep la c hk p r i && timelyState (D) i) = false) ∧
    commandState dep la c hk p r (i+1) ∧ timelyState (D) (i+1) ∧
    k-i < reach dep la c hk p r i

theorem covered_played {k : ℕ} (h : covered dep la c hk p r k) : (F k).isSome := by
  rcases h with hr | ⟨i,hi,_,hc,ht,hj⟩
  · exact played dep la c hk p r hr ((D).mem_blockOf k)
  have hp : Gap.state (F) (i+1) := by
    rw [commandState_played dep la c hk p r]
    exact Bool.and_eq_true_iff.mpr ⟨hc,ht⟩
  have hy := (reach_played dep la c hk p r i hp).2 (k-i) hj
  rwa [Nat.add_sub_cancel' hi] at hy

def runCredit (T : Time) : ℝ≥0∞ :=
  c.missed * (W).accruedOutputs
    (fun i k => if covered dep la c hk p i k then 1 else 0) T

theorem runCredit_bounds (T : Time) :
    runCredit dep la c hk p T ∈ Set.Icc (credit dep la c hk p T)
      (acceptedCredit dep la c hk T p) := by
  have ho := unifiedWorld_output_exists dep p T
  simp only [Set.mem_Icc,credit,runCredit,acceptedCredit,World.accruedOutputs_eq_sum _ _ ho]
  constructor <;> refine mul_le_mul_right
    (mul_le_mul_right (sum_le_sum fun i _ => sum_le_sum fun k _ => ?_) _) _
  · split
    next h => rw [ite_eq_left (show covered dep la c hk p i k from Or.inl h)]
    · exact zero_le
  · split
    next h =>
      rw [(outputCheck_agrees dep la c hk p i k).mpr (covered_played dep la c hk p i h)]
      simp only [InputCheck.minimum,Nat.sub_zero,Nat.cast_one,le_refl]
    · exact zero_le

/-- The same five non-miss charges and restart skips are debited on
every horizon, before the long-run comparison to silence. -/
def runMargin : ℝ≥0∞ :=
  liminf (fun T => ((∫⁻ q, runCredit dep la c hk q T ∂unifiedMeasure) -
    charged dep la c kn T) / ENNReal.ofReal T) atTop

theorem runMargin_bounds :
    runMargin dep la c hk ∈ Set.Icc (margin dep la c hk) (savingsMargin dep la c hk) :=
  ⟨liminf_le_liminf (Eventually.of_forall fun T => ENNReal.div_le_div_right
    (tsub_le_tsub_right (lintegral_mono fun q => (runCredit_bounds dep la c hk q T).1) _) _),
   liminf_le_liminf (Eventually.of_forall fun T => ENNReal.div_le_div_right
    (tsub_le_tsub_right (lintegral_mono fun q => (runCredit_bounds dep la c hk q T).2) _) _)⟩

theorem credit_le (T : Time) :
    credit dep la c hk p T ≤ acceptedCredit dep la c hk T p :=
  let h := runCredit_bounds dep la c hk p T
  h.1.trans h.2

theorem margin_le : margin dep la c hk ≤ savingsMargin dep la c hk :=
  let h := runMargin_bounds dep la c hk
  h.1.trans h.2

section Counts

/-- Uncredited slots and blocks are different units. The former
control mutes and the latter control the number of interruptions. -/
def uncovered (K : ℕ) : ℕ :=
  ((range K).filter fun k => ready dep la c hk p r ((D).blockOf k) = false).card

def blockCount (bs K : ℕ) : ℕ := if K = 0 then 0 else (K-1)/bs + 1

theorem mutes_le (K : ℕ) :
    ((range K).filter fun k => F k = none).card ≤ uncovered dep la c hk p r K := by
  apply card_le_card
  intro k h
  obtain ⟨hk',hm⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hk',Bool.eq_false_iff.mpr fun ha => ?_⟩
  have hplay := played dep la c hk p r ha ((D).mem_blockOf k)
  simp only [hm,Option.isSome_none,Bool.false_eq_true] at hplay

/-- Shift an interruption to the first silent output, so adjacent
callbacks cannot charge an internal interruption twice. -/
private def entering (f : ℕ → Option ℝ) : ℕ → ℕ
  | 0 => 0
  | k+1 => discontinuityAt f k

omit pop in
private theorem entering_le (f : ℕ → Option ℝ) (k : ℕ) : entering f k ≤ 1 := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => rw [entering,discontinuityAt]; split <;> omega

omit [Fintype H] in
theorem block_mem (b j : ℕ) (hj : j < B) : b*B+j ∈ (D).block b := by
  rw [Adaptive.mem_block_iff]
  rw [outBlock_eq] at hj ⊢
  change b * dep.devBlockSize (some (dep.device r)) ≤ _ ∧
    _ < (b+1)*dep.devBlockSize (some (dep.device r))
  rw [Nat.add_mul,one_mul]
  omega

/-- A receiver input test. The memory used in every probe is the one
at the start of the request. A late callback may still have offers. -/
def offered (b : ℕ) : Bool :=
  let host := dep.host r
  let n := requestStep dep la c hk p r b
  let st := tightHostStateAt dep la c kn (W) la host n
  let now := ((W).clock host).read ((D).asked b)
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let orig := stepAskedOrig1 cfg tp st now r ((D).block b) ((D).reported b)
  callbackOffer cfg tp host st now r orig (b*B) B

/-- This event is identifiable from the receiver's local command bits,
without observing physical callback deadlines. -/
theorem offered_false_iff (b : ℕ) :
    offered dep la c hk p r b = false ↔
      ∀ j < B, commandState dep la c hk p r (b*B+j+1) = false := by
  have hblk : (D).block b = List.range' (b*B) B := by
    rw [outBlock_eq]
    change List.range' (b*_) ((b+1)*dep.devBlockSize (some (dep.device r)) - b*_) = _
    rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
  unfold offered
  dsimp only
  rw [hblk,callbackOffer_false_iff _ _ _ _ _ _ _ _ _ hk.speedBound_nonneg]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [commandState_at_request dep la c hk p r (block_mem dep p r b j hj)]
  rw [hblk,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none]

/-- A command followed immediately by no command. Boundary handling
is separate, so the shared kernel only tests the two command bits. -/
def falls (x : ℕ → Bool) (k : ℕ) : Prop :=
  boundaryCut (x k) (x (k+1)) true = true

omit pop [Fintype H] [DecidableEq H] in
theorem falls_iff (x : ℕ → Bool) (k : ℕ) :
    falls x k ↔ x k = true ∧ x (k+1) = false := by
  simp only [falls,boundaryCut,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true']

/-- Within one callback the device deadline can only erase a prefix.
Once we play, a later mute in the same block must be commanded by
the receiver. This also uses the cache guarantee of commandState_played. -/
theorem internal_stop {b j : ℕ} (hj : j < B-1)
    (ha : (F (b*B+j)).isSome) (hz : F (b*B+j+1) = none) :
    falls (commandState dep la c hk p r) (b*B+j+1) := by
  let k := b*B+j
  have hb (i : ℕ) (hi : i ∈ (D).block b) : (D).blockOf i = b :=
    le_antisymm (block_le ((D).mem_blockOf i) hi le_rfl) (block_le hi ((D).mem_blockOf i) le_rfl)
  have h₀ : (D).blockOf k = b := hb _ (block_mem dep p r b j (by omega))
  have h₁ : (D).blockOf (k+1) = b := hb _ (block_mem dep p r b (j+1) (by omega))
  have h := congrFun (commandState_played dep la c hk p r) (k+1)
  rw [Gap.state] at h
  obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp (h.symm.trans ha)
  have ht' : timelyState (D) (k+1+1) = true := by
    simp only [timelyState,Gap.previous,callbackClosed,h₀,h₁,Bool.not_eq_true',
      decide_eq_false_iff_not,not_le] at ht ⊢
    exact ht.trans ((D).out_strictMono (Nat.lt_succ_self _))
  have he := congrFun (commandState_played dep la c hk p r) (k+1+1)
  rw [Gap.state,ht',Bool.and_true] at he
  exact (falls_iff ..).mpr ⟨hc,he.symm.trans (by rw [show F (k+1) = none from hz]; rfl)⟩

/-- Each uncertified callback has three separately priced risks.
Its unverified slots can be silent. An internal interruption needs a
commanded stop on this block. A boundary interruption needs a final
command on the preceding block and no timely first command here. -/
inductive Exposure where
  | slots
  | inside
  | entry
  deriving DecidableEq

instance : Fintype Exposure :=
  ⟨{.slots,.inside,.entry},by intro e; cases e <;> simp⟩

def exposed (e : Exposure) (b : ℕ) : Prop :=
  ready dep la c hk p r b = false ∧ match e with
    | .slots => True
    | .inside => ∃ j < B-1, falls (commandState dep la c hk p r) (b*B+j+1)
    | .entry => boundaryCut (commandState dep la c hk p r (b*B))
        (commandState dep la c hk p r (b*B+1)) (timelyState (D) (b*B+1)) = true

/-- The risk of an internal interruption now depends on local
commands alone. A command drop already rules out full coverage. -/
theorem inside_iff (b : ℕ) :
    exposed dep la c hk p r .inside b ↔
      ∃ j < B-1, falls (commandState dep la c hk p r) (b*B+j+1) := by
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  obtain ⟨j,hj,hc⟩ := h
  apply Bool.eq_false_iff.mpr
  intro hr
  have hy := played dep la c hk p r hr (block_mem dep p r b (j+1) (by omega))
  have he := congrFun (commandState_played dep la c hk p r) (b*B+j+1+1)
  rw [Gap.state] at he
  have ht := (Bool.and_eq_true_iff.mp (he.symm.trans hy)).1
  exact Bool.false_ne_true (((falls_iff ..).mp hc).2.symm.trans ht)

/-- Every newly charged block also passed the earlier offer test. -/
theorem inside_requires_offer (b : ℕ) (h : exposed dep la c hk p r .inside b) :
    offered dep la c hk p r b = true := by
  obtain ⟨j,hj,hc⟩ := (inside_iff dep la c hk p r b).mp h
  apply Bool.eq_true_of_not_eq_false
  intro ho
  exact Bool.false_ne_true (((offered_false_iff dep la c hk p r b).mp ho j (by omega)).symm.trans
    ((falls_iff ..).mp hc).1)

/-- Only the preceding command is used. If it arrived late we may
still overcharge. The current callback must actually start muted. -/
theorem entry_iff (b : ℕ) :
    exposed dep la c hk p r .entry b ↔
      commandState dep la c hk p r (b*B) = true ∧ (F (b*B)).isSome = false := by
  have hm := congrFun (commandState_played dep la c hk p r) (b*B+1)
  rw [Gap.state] at hm
  simp only [exposed,boundaryCut,← hm,Bool.and_eq_true,Bool.not_eq_true']
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have hB : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  exact Bool.eq_false_iff.mpr fun hr => Bool.false_ne_true
    (h.2.symm.trans (played dep la c hk p r hr (block_mem dep p r b 0 hB)))

/-- The last command test refines the previous whole-block offer test. -/
theorem entry_requires_offer (b : ℕ) (h : exposed dep la c hk p r .entry (b+1)) :
    offered dep la c hk p r b = true := by
  have hB : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  have hp := ((entry_iff dep la c hk p r _).mp h).1
  rw [Nat.succ_mul,show b*B+B = b*B+(B-1)+1 by omega] at hp
  apply Bool.eq_true_of_not_eq_false
  intro he
  exact Bool.false_ne_true (((offered_false_iff dep la c hk p r b).mp he (B-1)
    (by omega)).symm.trans hp)

def count (e : Exposure) (K : ℕ) : ℕ :=
  ((range (blockCount B K)).filter (exposed dep la c hk p r e)).card

def failed (K : ℕ) : ℕ := count dep la c hk p r .slots K

local notation "cap" => refreshCapacity (c.missed : ℝ) c.discontinuities B

private theorem entering_block (b : ℕ) :
    ∑ j ∈ range B, entering (F) (b*B+j) ≤
      (if exposed dep la c hk p r .inside b then cap else 0) +
      (if exposed dep la c hk p r .entry b then 1 else 0) := by
  have hB : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  cases hr : ready dep la c hk p r b with
  | true =>
    have hz : ∑ j ∈ range B, entering (F) (b*B+j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hp := played dep la c hk p r hr (block_mem dep p r b j (mem_range.mp hj))
      generalize b*B+j = k at hp ⊢
      cases k with
      | zero => rfl
      | succ k =>
        rw [entering,unifiedTightSolution_discontinuityAt_eq_some_none dep la c hk]
        exact ite_eq_right fun h => by simp [h.2] at hp
    rw [hz]
    exact Nat.zero_le _
  | false =>
    have eq : ∑ j ∈ range B, entering (F) (b*B+j) =
        (∑ j ∈ range (B-1), discontinuityAt (F) (b*B+j)) + entering (F) (b*B) := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hB]
      rw [sum_range_succ']
      rfl
    rw [eq]
    apply Nat.add_le_add
    · split
      · exact (sum_le_sum_of_subset (range_mono (Nat.sub_le B 1))).trans
          (breaks_per_callback dep la c hk p r b)
      next hn =>
        apply le_of_eq
        refine sum_eq_zero fun j hj => ?_
        rw [unifiedTightSolution_discontinuityAt_eq_some_none dep la c hk]
        exact ite_eq_right fun h => hn ⟨hr,j,mem_range.mp hj,
          internal_stop dep la c hk p r (mem_range.mp hj) h.1 h.2⟩
    · split
      · exact entering_le _ _
      next hn =>
        rw [entry_iff] at hn
        have hm := congrFun (commandState_played dep la c hk p r) (b*B)
        generalize b*B = k at hn hm ⊢
        cases k with
        | zero => exact le_rfl
        | succ k =>
          rw [Gap.state] at hm
          rw [entering,unifiedTightSolution_discontinuityAt_eq_some_none dep la c hk]
          refine le_of_eq (ite_eq_right fun hc => hn ⟨?_,?_⟩)
          · exact (Bool.and_eq_true_iff.mp (hm.symm.trans hc.1)).1
          · rw [hc.2]
            rfl

omit pop in
theorem count_cover {bs : ℕ} (hbs : 0 < bs) (K : ℕ) :
    K ≤ blockCount bs K * bs := by
  cases K with
  | zero => exact Nat.zero_le _
  | succ K =>
    simp only [blockCount,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.succ_mul]
    have := Nat.mod_add_div K bs
    rw [Nat.mul_comm (K/bs)]
    have := Nat.mod_lt K hbs
    omega

/-- An uncertified callback can cut the preceding run on entry and
stop up to the proved refresh capacity inside it. Only the final exit
is outside all counted blocks. -/
theorem interruptions_le (K : ℕ) :
    ∑ k ∈ range K, discontinuityAt (F) k ≤
      count dep la c hk p r .inside K * cap + count dep la c hk p r .entry K + 1 := by
  have aux (n : ℕ) : ∑ k ∈ range (n*B), entering (F) k ≤
      ∑ b ∈ range n, ((if exposed dep la c hk p r .inside b then cap else 0) +
        (if exposed dep la c hk p r .entry b then 1 else 0)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,sum_range_add,sum_range_succ]
      exact Nat.add_le_add ih (entering_block dep la c hk p r n)
  have hB : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  have h := (sum_le_sum_of_subset (f := entering (F)) (range_mono (count_cover hB K))).trans
    (aux (blockCount B K))
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one] at h
  have he : ∑ k ∈ range K, discontinuityAt (F) k = ∑ k ∈ range (K+1), entering (F) k := by
    rw [sum_range_succ',entering,add_zero]
    rfl
  rw [he,sum_range_succ]
  exact Nat.add_le_add h (entering_le _ _)

end Counts

section Cost

open Unisono.Solutions.Adaptive.Unified (codedSolution_plays_capture_lt_out)

/-- Upper charge for this speaker. Neither the number of resumes nor
the number of silent samples in a failed callback enters this price. -/
def price (K : ℕ) : ℝ :=
  callbackRisk (c.missed : ℝ) c.discontinuities kn.speedBound B K
    (uncovered dep la c hk p r K) (count dep la c hk p r .inside K)
    (count dep la c hk p r .entry K)

/-- Initial lag, integer rounding and the exit break. This is paid
once per entire prefix, independently of callback count. -/
def boundary (kn : TightKnobs ℝ) : ℝ :=
  (c.missed : ℝ) * (Real.exp maxClockLogRate * dep.rate * tightHardLatencyCap dep kn + 2) +
    ((c.missed : ℝ) + c.discontinuities)

include hk in
private theorem progress (K : ℕ) :
    ∑ k ∈ range K, (missedAt (F) k : ℝ) ≤
      2 * (uncovered dep la c hk p r K : ℝ) +
        ∑ k ∈ range K, (discontinuityAt (F) k : ℝ) +
        (clockExcess + kn.speedBound) * K +
        Real.exp maxClockLogRate * dep.rate * tightHardLatencyCap dep kn + 2 := by
  have hu := hk.speedBound_nonneg
  have hv := hk.speedBound_lt_one
  have lag (k : ℕ) (x : ℝ) (hx : F k = some x) :
      (D).out k - (W).source.capture (⌊x⌋.toNat+1) ≤ tightHardLatencyCap dep kn := by
    have he : x ≤ ((⌊x⌋.toNat+1 : ℕ) : ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      exact (Int.lt_floor_add_one x).le.trans
        (add_le_add (by exact_mod_cast (show ⌊x⌋ ≤ (⌊x⌋.toNat : ℤ) by omega)) le_rfl)
    exact ((unifiedTightSolution_played_sample_lag_le dep la c hk p r hx he).trans
      (sub_le_self _ (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))).trans
      (tightSpeakerHardLatencyCap_le dep r kn)
  rw [clockExcess_real]
  refine (sum_missedAt_telescoping_le dep p r (plays := F) hu hv
    (tightHardLatencyCap_pos dep kn).le
    (fun _ _ _ hx hy => unifiedTightSolution_adj_step dep la c kn hu (W) la r hx hy)
    (fun _ _ _ _ h hx hy => unifiedTightSolution_plays_strictMono dep la c kn hu hv (W) la r h hx hy)
    (fun k _ hx => codedSolution_plays_capture_lt_out (S) (W) la r k hx) lag K).trans ?_
  have hm := mutes_le dep la c hk p r K
  gcongr

theorem bill_le (K : ℕ) :
    Gap.bill K c.missed c.discontinuities (F) ≤
      price dep la c hk p r K + boundary dep c kn := by
  let m : ℝ := c.missed
  let d : ℝ := c.discontinuities
  let a : ℝ := Real.exp maxClockLogRate * dep.rate * tightHardLatencyCap dep kn
  let z := count dep la c hk p r .inside K * refreshCapacity m d B +
    count dep la c hk p r .entry K
  let q : ℝ := uncovered dep la c hk p r K
  let drift := (clockExcess + kn.speedBound) * K
  let stops := ∑ k ∈ range K, (discontinuityAt (F) k : ℝ)
  have he : stops ≤ (z : ℝ)+1 := by
    unfold stops
    rw [← Nat.cast_sum]
    exact_mod_cast interruptions_le dep la c hk p r K
  have h := mul_le_mul_of_nonneg_left (progress dep la c hk p r K) c.missed.coe_nonneg
  have ht := mul_le_mul_of_nonneg_left he (add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg)
  change m * _ ≤ m * (2*q + stops + drift + a + 2) at h
  change (m+d)*stops ≤ (m+d)*(↑z+1) at ht
  change m * (∑ k ∈ range K, (missedAt (F) k : ℝ)) + d*stops ≤
    m*((↑(2 * uncovered dep la c hk p r K) : ℝ) + drift) + (m+d)*↑z + (m*(a+2)+(m+d))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  change _ ≤ m*(2*q + drift) + (m+d)*↑z + (m*(a+2)+(m+d))
  linarith only [h,ht]

/-- Aggregate over the actual number of device slots accrued by T.
The one-off boundary does not depend on startup time or a device count. -/
def service (T : Time) (q : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (price dep la c hk q i (speakerSampleCount dep q i T))

theorem service_le (T : Time) :
    serviceCost c (W) ((S).plays (W) la) T ≤
      service dep la c hk T p + ENNReal.ofReal (boundary dep c kn) := by
  rw [serviceCost_eq]
  have h := sum_le_sum (s := univ) fun i =>
    fun _ => (ENNReal.ofReal_le_ofReal (bill_le dep la c hk p i
      (speakerSampleCount dep p i T))).trans ENNReal.ofReal_add_le
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  refine (mul_le_mul_right h ((R : ℝ≥0∞)⁻¹)).trans ?_
  rw [mul_add,← mul_assoc _ (R : ℝ≥0∞)]
  exact add_le_add le_rfl ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans_eq (one_mul _))

/-- Sync, tracking, latency and roughness are charged on the same
trajectory and prefix as the block price. -/
def joint (T : Time) (q : UnifiedSpace H R) : ℝ≥0∞ :=
  let w := unifiedWorld dep q
  w.accruedCost ((S).plays w la) {c with missed := 0, discontinuities := 0} T +
    service dep la c hk T q

def rate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ q, joint dep la c hk t q ∂unifiedMeasure

/-- Full-prior rate for arbitrary topology, weights and valid knobs.
Bounding the frequency of failed callbacks and the four other costs
under the prior is still necessary for a numerical guarantee. -/
theorem controller_le :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ rate dep la c hk := by
  refine rate_le_of_prefix (e := ENNReal.ofReal (boundary dep c kn)) ENNReal.ofReal_ne_top ?_
  intro t q
  have h := service_le dep la c hk q t
  unfold joint
  simp only [World.accruedCost,serviceCost,ENNReal.coe_zero,zero_mul,add_zero,add_assoc] at h ⊢
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl h)))

end Cost

section Probability

open Unisono.Solutions.Adaptive.Unified (longRun_const_mul_le longRun_add_le)

local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "cap" => refreshCapacity (c.missed : ℝ) c.discontinuities B

/-- The contribution of one unchecked block. Charging all B outputs
overcounts only the final partial block. -/
def failurePrice : ℝ :=
  callbackRisk (c.missed : ℝ) c.discontinuities 0 B 0 B 1 1

omit pop [Fintype H] [DecidableEq H] in
theorem failurePrice_eq :
    failurePrice dep c r = (c.missed : ℝ)*(2*B) +
      ((c.missed : ℝ)+c.discontinuities)*((cap : ℝ)+1) := by
  change (c.missed : ℝ)*((↑(2*B) : ℝ) + ((clockExcess : ℝ)+0)*(↑(0 : ℕ) : ℝ)) +
    ((c.missed : ℝ)+c.discontinuities)*(↑(1*cap+1) : ℝ) = _
  simp only [one_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_zero,
    mul_zero,add_zero]

/-- Prices on the three input events. The unit added to the break
price pays for rounding when a run resumes. -/
def exposurePrice : Exposure → ℝ
  | .slots => (c.missed : ℝ) * (2 * B)
  | .inside => ((c.missed : ℝ) + c.discontinuities) * cap
  | .entry => (c.missed : ℝ) + c.discontinuities

omit pop [Fintype H] [DecidableEq H] in
private theorem exposure_nonneg (e : Exposure) : 0 ≤ exposurePrice dep c r e := by
  cases e <;> simp only [exposurePrice] <;> positivity

omit pop in
private theorem sum_exposures (f : Exposure → ℝ) :
    ∑ e, f e = f .slots + (f .inside + f .entry) := by
  rw [show (univ : Finset Exposure) = {.slots,.inside,.entry} from rfl]
  simp

omit pop [Fintype H] [DecidableEq H] in
theorem sum_exposurePrice :
    ∑ e, ENNReal.ofReal (exposurePrice dep c r e) = ENNReal.ofReal (failurePrice dep c r) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => exposure_nonneg dep c r e),sum_exposures,
    failurePrice_eq]
  simp only [exposurePrice,mul_add,mul_one]

theorem uncovered_le (K : ℕ) :
    uncovered dep la c hk p r K ≤ failed dep la c hk p r K * B := by
  let f : ℕ → ℕ := fun k => if ready dep la c hk p r ((D).blockOf k) = false then 1 else 0
  have aux (n : ℕ) : ∑ k ∈ range (n*B), f k =
      ∑ b ∈ range n, if ready dep la c hk p r b = false then B else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]
      congr 1
      have he (j : ℕ) (hj : j ∈ range B) : (D).blockOf (n*B+j) = n := by
        have h := block_mem dep p r n j (mem_range.mp hj)
        exact le_antisymm (block_le ((D).mem_blockOf _) h le_rfl)
          (block_le h ((D).mem_blockOf _) le_rfl)
      rw [sum_congr rfl (fun j hj => show f (n*B+j) =
        if ready dep la c hk p r n = false then 1 else 0 by simp only [f,he j hj])]
      rw [sum_const,card_range,smul_eq_mul]
      split <;> simp only [mul_one,mul_zero]
  have hB : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  have h := (sum_le_sum_of_subset (f := f) (range_mono (count_cover hB K))).trans_eq
    (aux (blockCount B K))
  have he : exposed dep la c hk p r .slots = (fun b => ready dep la c hk p r b = false) := by
    funext b
    simp only [exposed,and_true]
  simpa only [uncovered,failed,count,he,f,← sum_filter,sum_const,smul_eq_mul,mul_one] using h

omit pop in
private theorem blockCount_step {bs : ℕ} (hb : 0 < bs) (K : ℕ) :
    blockCount bs (K+1) ≤ blockCount bs K + 1 := by
  cases K with
  | zero => simp [blockCount]
  | succ n =>
    simp only [blockCount,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    have h := Nat.div_le_div_right (c := bs) (Nat.add_le_add_left hb n)
    rw [Nat.add_div_right _ hb] at h
    exact Nat.succ_le_succ h

omit pop in
private theorem count_le {bs : ℕ} (hb : 0 < bs) {K A N : ℕ} (h : K ≤ A+N) :
    blockCount bs K ≤ blockCount bs N + A := by
  have mono : Monotone (blockCount bs) := by
    intro i j hij
    unfold blockCount
    split
    · exact Nat.zero_le _
    split
    · omega
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right hij _)) _
  refine (mono h).trans ?_
  clear h
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_add]
    exact (blockCount_step hb _).trans (Nat.succ_le_succ ih)

private theorem count_bound (e : Exposure) {K A N : ℕ} (h : K ≤ A+N) :
    count dep la c hk p r e K ≤ count dep la c hk p r e N + A := by
  have hb : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  let f : ℕ → ℕ := fun b => if exposed dep la c hk p r e b then 1 else 0
  have he (M : ℕ) : count dep la c hk p r e M = ∑ b ∈ range (blockCount B M), f b := by
    simp only [f,← sum_filter,sum_const,smul_eq_mul,mul_one,count]
  rw [he,he]
  refine (sum_le_sum_of_subset (f := f) (range_mono (count_le hb h))).trans ?_
  rw [sum_range_add]
  refine Nat.add_le_add le_rfl ?_
  simpa only [sum_const,card_range,smul_eq_mul,mul_one] using
    (sum_le_sum (s := range A) (g := fun _ => 1)
      (f := fun j => f (blockCount B N+j)) fun j _ => by unfold f; split <;> omega)

def drift (kn : TightKnobs ℝ) : ℝ≥0∞ := ENNReal.ofReal (clockExcess + kn.speedBound)

private theorem raw_le (t : Time) :
    let K := speakerSampleCount dep p r t
    let A := speakerSampleCount dep p r 0
    ENNReal.ofReal (price dep la c hk p r K) ≤
      drift kn * (c.missed : ℝ≥0∞) * K + ENNReal.ofReal (failurePrice dep c r) * A +
      ∑ e, ENNReal.ofReal (exposurePrice dep c r e) *
        count dep la c hk p r e (sampleBudget dep t) := by
  intro K A
  let m : ℝ := c.missed
  let d : ℝ := c.discontinuities
  let g : ℝ := clockExcess + kn.speedBound
  have hg : 0 ≤ g := add_nonneg (by
    rw [clockExcess_real]
    exact sub_nonneg.mpr (Real.one_le_exp (by norm_num [maxClockLogRate]))) hk.speedBound_nonneg
  have hm := c.missed.coe_nonneg
  have hu : (uncovered dep la c hk p r K : ℝ) ≤ (failed dep la c hk p r K : ℝ) * B := by
    exact_mod_cast uncovered_le dep la c hk p r K
  have h₁ : price dep la c hk p r K ≤ g*m*K +
      ∑ e, exposurePrice dep c r e * count dep la c hk p r e K := by
    rw [sum_exposures]
    change m*((↑(2*uncovered dep la c hk p r K) : ℝ) + g*K) +
      (m+d)*(↑(count dep la c hk p r .inside K*cap + count dep la c hk p r .entry K) : ℝ) ≤ _
    simp only [exposurePrice,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
    unfold failed at hu
    dsimp only [m,d]
    linarith only [mul_le_mul_of_nonneg_left hu hm]
  have hn (e : Exposure) : 0 ≤ exposurePrice dep c r e * count dep la c hk p r e K :=
    mul_nonneg (exposure_nonneg dep c r e) (Nat.cast_nonneg _)
  refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (sum_nonneg fun e _ => hn e),
    ENNReal.ofReal_sum_of_nonneg (fun e _ => hn e), ENNReal.ofReal_mul (mul_nonneg hg hm),
    ENNReal.ofReal_mul hg,ENNReal.ofReal_natCast,add_assoc,← sum_exposurePrice,
    sum_mul,← sum_add_distrib]
  refine add_le_add (by simp only [drift,g,ENNReal.ofReal_coe_nnreal,le_refl]) ?_
  refine sum_le_sum fun e _ => ?_
  rw [ENNReal.ofReal_mul (exposure_nonneg dep c r e),ENNReal.ofReal_natCast,← mul_add,add_comm (A : ℝ≥0∞)]
  refine mul_le_mul_right ?_ _
  exact_mod_cast count_bound dep la c hk p r e (speaker_count_le_budget dep p r t)

/-- Joint events under the full law, including late requests. The
boundary event uses adjacent requests without assuming independence. -/
def failureEvent (e : Exposure) (b : ℕ) : Set (UnifiedSpace H R) :=
  {q | exposed dep la c hk q r e b}

section Prediction

local notation "issued" q:max => commandState dep la c hk q r
local notation "mass" => kn.priorBlocks

/-- Before testing the next command, the current slot is commanded
and this block has not yet been charged for an internal stop. -/
def atRisk (b j : ℕ) : Set (UnifiedSpace H R) :=
  {q | (issued q) (b*B+j+1) = true ∧
    ∀ i < j, ¬falls (issued q) (b*B+i+1)}

theorem atRisk_observable (b j : ℕ) :
    MeasurableSet[commandInformation dep la c hk r (b*B+j+1)]
      (atRisk dep la c hk r b j) := by
  let k := b*B+j+1
  let s : Set (Fin (k+1) → Bool) := {v | v ⟨k,Nat.lt_succ_self _⟩ = true ∧
    ∀ i, ∀ h : i < j, ¬boundaryCut (v ⟨b*B+i+1,by dsimp only [k]; omega⟩)
      (v ⟨b*B+i+1+1,by dsimp only [k]; omega⟩) true = true}
  exact ⟨s,(Set.to_countable s).measurableSet,rfl⟩

private def firstStop (b j : ℕ) : Set (UnifiedSpace H R) :=
  atRisk dep la c hk r b j ∩ {q | (issued q) (b*B+j+1+1) = false}

private theorem firstStop_measurable (b j : ℕ) : MeasurableSet (firstStop dep la c hk r b j) :=
  (commandInformation_le dep la c hk r _ _ (atRisk_observable dep la c hk r b j)).inter
    (measurableSet_eq_fun (commandState_measurable dep la c hk r _) measurable_const)

private theorem firstStop_disjoint (b : ℕ) :
    (↑(range (B-1)) : Set ℕ).PairwiseDisjoint (firstStop dep la c hk r b) := by
  have h {i j : ℕ} (hij : i < j) {q : UnifiedSpace H R}
      (hi : q ∈ firstStop dep la c hk r b i) (hj : q ∈ firstStop dep la c hk r b j) : False :=
    hj.1.2 i hij ((falls_iff ..).mpr ⟨hi.1.1,hi.2⟩)
  intro i _ j _ hne
  refine Set.disjoint_left.mpr fun q hi hj => ?_
  exact (lt_or_gt_of_ne hne).elim (fun a => h a hi hj) (fun a => h a hj hi)

private theorem inside_union (b : ℕ) :
    failureEvent dep la c hk r .inside b =
      ⋃ j ∈ range (B-1), firstStop dep la c hk r b j := by
  ext q
  rw [failureEvent,Set.mem_ofPred_eq,inside_iff,Set.mem_iUnion₂]
  constructor
  · intro h
    obtain ⟨hj,hc⟩ := Nat.find_spec h
    obtain ⟨ha,hz⟩ := (falls_iff ..).mp hc
    exact ⟨Nat.find h,mem_range.mpr hj,⟨ha,
      fun i hi ht => Nat.find_min h hi ⟨hi.trans hj,ht⟩⟩,hz⟩
  rintro ⟨j,hj,⟨ha,_⟩,hz⟩
  exact ⟨j,mem_range.mp hj,(falls_iff ..).mpr ⟨ha,hz⟩⟩

/-- Price the internal exposure from the existing next-command
Bayesian filter. Only charge the first stop in a block. The eligibility
test uses earlier bits only, so there is no union-bound slack, no
device independence assumption and no error per callback. -/
theorem inside_probability (b : ℕ) :
    unifiedMeasure (failureEvent dep la c hk r .inside b) =
      ∑ j ∈ range (B-1), ENNReal.ofReal (∫ q in atRisk dep la c hk r b j,
        commandPosterior dep la c hk r (b*B+j+1) q ∂unifiedMeasure) := by
  rw [inside_union,measure_biUnion_finset (firstStop_disjoint dep la c hk r b)
    (fun j _ => firstStop_measurable dep la c hk r b j)]
  refine sum_congr rfl fun j _ => ?_
  let k := b*B+j+1
  let missing := {q | (issued q) (k+1) = false}
  have hm : MeasurableSet missing :=
    measurableSet_eq_fun (commandState_measurable dep la c hk r _) measurable_const
  have he : commandOutcome dep la c hk r k = missing.indicator (fun _ => (1 : ℝ)) := by
    funext q
    simp only [commandOutcome,CommandRisk.outcome,Set.indicator,missing,
      Set.mem_ofPred_eq,Bool.not_eq_true']
  rw [commandPosterior,setIntegral_condExp (commandInformation_le dep la c hk r k)
    ((commandOutcome_memLp dep la c hk r k).integrable (by norm_num))
    (atRisk_observable dep la c hk r b j),he,setIntegral_indicator hm,
    setIntegral_one_eq_measureReal,ofReal_measureReal]
  rfl

/-- An eligible missing command is observable just after issuing it.
A late command is a separate physical event. -/
def absent (b : ℕ) : Set (UnifiedSpace H R) :=
  {q | (issued q) (b*B) = true ∧ (issued q) (b*B+1) = false}

def lateFirst (b : ℕ) : Set (UnifiedSpace H R) :=
  {q | (issued q) (b*B) = true ∧ (issued q) (b*B+1) = true ∧
    timelyState ((unifiedWorld dep q).speaker r) (b*B+1) = false}

private theorem measurable_absent (b : ℕ) : MeasurableSet (absent dep la c hk r b) :=
  (measurableSet_eq_fun (commandState_measurable dep la c hk r (b*B)) measurable_const).inter
    (measurableSet_eq_fun (commandState_measurable dep la c hk r (b*B+1)) measurable_const)

private theorem entry_split (b : ℕ) :
    unifiedMeasure (failureEvent dep la c hk r .entry b) =
      unifiedMeasure (absent dep la c hk r b) + unifiedMeasure (lateFirst dep la c hk r b) := by
  let E := failureEvent dep la c hk r .entry b
  let A := absent dep la c hk r b
  have h (q : UnifiedSpace H R) : q ∈ E ↔ q ∈ A ∨ q ∈ lateFirst dep la c hk r b := by
    have hm := congrFun (commandState_played dep la c hk q r) (b*B+1)
    rw [Gap.state] at hm
    change exposed dep la c hk q r .entry b ↔ _
    rw [entry_iff,hm]
    cases hx : (issued q) (b*B+1) <;> simp only [A,absent,lateFirst,Set.mem_ofPred_eq,
      hx,Bool.false_and,Bool.true_and,Bool.false_eq_true,Bool.true_eq_false,and_false,and_true,
      false_and,true_and,or_false,false_or]
  have he : E ∩ A = A := Set.inter_eq_right.mpr fun q hq => (h q).mpr (.inl hq)
  have hd : E \ A = lateFirst dep la c hk r b := by
    ext q
    rw [Set.mem_sdiff,h]
    exact ⟨fun w => w.1.resolve_left w.2,fun w =>
      ⟨.inr w,fun ha => Bool.false_ne_true (ha.2.symm.trans w.2.1)⟩⟩
  rw [← measure_inter_add_sdiff E (measurable_absent dep la c hk r b),he,hd]

def boundaryOutcome (b : ℕ) : UnifiedSpace H R → ℝ :=
  (absent dep la c hk r b).indicator (fun _ => 1)

private theorem outcome_memLp (b : ℕ) : MemLp (boundaryOutcome dep la c hk r b) 2 unifiedMeasure :=
  (memLp_const (1 : ℝ)).indicator (measurable_absent dep la c hk r b).nullMeasurableSet

/-- Bayes forecast using the same information as the local command
predictor. This does not condition on the hidden callback deadline. -/
def boundaryPosterior (b : ℕ) : UnifiedSpace H R → ℝ :=
  unifiedMeasure[boundaryOutcome dep la c hk r b | commandInformation dep la c hk r (b*B)]

private theorem event_mean (b : ℕ) :
    (∫ q, boundaryOutcome dep la c hk r b q ∂unifiedMeasure) =
      unifiedMeasure.real (absent dep la c hk r b) :=
  integral_indicator_one (measurable_absent dep la c hk r b)

/-- Only a late first command remains outside the posterior term. -/
theorem entry_probability (b : ℕ) :
    unifiedMeasure (failureEvent dep la c hk r .entry b) =
      ENNReal.ofReal (∫ q, boundaryPosterior dep la c hk r b q ∂unifiedMeasure) +
        unifiedMeasure (lateFirst dep la c hk r b) := by
  rw [entry_split,boundaryPosterior,integral_condExp (commandInformation_le dep la c hk r (b*B)),
    event_mean,ofReal_measureReal]

/-- Use one probability across all callbacks, even across restarts.
Update it only when a cut would have been possible. -/
def boundaryHistory (n bs : ℕ) (x : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | b+1 => boundaryUpdate n (boundaryHistory n bs x b) (x (b*bs)) (x (b*bs+1))

def boundaryForecast (b : ℕ) (q : UnifiedSpace H R) : ℝ :=
  boundaryRead (boundaryHistory mass B (issued q) b) ((issued q) (b*B))

omit pop [Fintype H] [DecidableEq H] in
private theorem history_congr (n bs : ℕ) (hp : 0 < bs) {x y : ℕ → Bool} (b : ℕ)
    (h : ∀ i ≤ b*bs, x i = y i) :
    boundaryHistory n bs x b = boundaryHistory n bs y b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.succ_mul] at h
    rw [boundaryHistory,boundaryHistory,ih (fun i hi => h i (by omega)),
      h (b*bs) (by omega),h (b*bs+1) (by omega)]

theorem boundaryForecast_observable (b : ℕ) :
    StronglyMeasurable[commandInformation dep la c hk r (b*B)]
      (boundaryForecast dep la c hk r b) := by
  have hB : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  let past := pastCommands dep la c hk r (b*B)
  let ext := fun (v : Fin (b*B+1) → Bool) (i : ℕ) => if h : i < b*B+1 then v ⟨i,h⟩ else false
  let calcRisk v := boundaryRead (boundaryHistory mass B (ext v) b) (ext v (b*B))
  have he : boundaryForecast dep la c hk r b = calcRisk ∘ past := by
    funext q
    have hx (i : ℕ) (hi : i ≤ b*B) : (issued q) i = ext (past q) i := by
      unfold ext
      rw [dite_eq_left (Nat.lt_succ_of_le hi)]
      rfl
    rw [boundaryForecast,history_congr mass B hB b hx,hx (b*B) le_rfl]
    rfl
  rw [he]
  exact ((measurable_of_countable calcRisk).comp (comap_measurable past)).stronglyMeasurable

omit pop [Fintype H] [DecidableEq H] in
private theorem history_mem (n bs : ℕ) (x : ℕ → Bool) (b : ℕ) :
    boundaryHistory n bs x b ∈ Set.Icc (0 : ℝ) 1 := by
  induction b with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ b ih =>
    rw [boundaryHistory]
    cases x (b*bs)
    · exact ih
    · change _ + _ / (↑(n+1 : ℕ) : ℝ) ∈ _
      rw [Nat.cast_add,Nat.cast_one]
      refine CommandRisk.update_mem n ih ?_
      change (if !x (b*bs+1) then (1 : ℝ) else 0) ∈ _
      split <;> exact ⟨by norm_num,by norm_num⟩

private theorem forecast_mem (b : ℕ) : boundaryForecast dep la c hk r b p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold boundaryForecast boundaryRead
  split
  · exact history_mem _ _ _ _
  · exact ⟨le_rfl,zero_le_one⟩

private theorem forecast_memLp (b : ℕ) : MemLp (boundaryForecast dep la c hk r b) 2 unifiedMeasure := by
  have hm := (boundaryForecast_observable dep la c hk r b).mono
    (commandInformation_le dep la c hk r (b*B))
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
  have hv := forecast_mem dep la c hk q r b
  rw [Real.norm_eq_abs,abs_of_nonneg hv.1]
  exact hv.2

theorem boundaryForecast_mse (b : ℕ) :
    let y := boundaryOutcome dep la c hk r b
    let z := boundaryPosterior dep la c hk r b
    let f := boundaryForecast dep la c hk r b
    mse y f = mse y z + mse z f :=
  projection_mse (commandInformation_le dep la c hk r (b*B)) (outcome_memLp dep la c hk r b)
    (boundaryForecast_observable dep la c hk r b) (forecast_memLp dep la c hk r b)

local notation "y" b:max => boundaryOutcome dep la c hk r b
local notation "f" b:max => boundaryForecast dep la c hk r b
local notation "q" b:max => boundaryHistory mass B (issued p) b

private theorem step (b : ℕ) :
    (y b) p - (f b) p = (mass+1 : ℝ) * (q (b+1) - q b) := by
  have hn : (mass+1 : ℝ) ≠ 0 := by positivity
  rw [boundaryHistory]
  cases hprev : (issued p) (b*B)
  · simp only [boundaryOutcome,absent,Set.indicator,Set.mem_ofPred_eq,boundaryForecast,hprev,
      Bool.false_eq_true,false_and,↓reduceIte]
    change (0 : ℝ) - 0 = _ * (q b - q b)
    simp
  · simp only [boundaryOutcome,absent,Set.indicator,Set.mem_ofPred_eq,boundaryForecast,hprev,
      true_and]
    change (if (issued p) (b*B+1) = false then (1 : ℝ) else 0) - q b =
      _ * (q b + ((if !(issued p) (b*B+1) then 1 else 0) - q b) / (↑(mass+1 : ℕ) : ℝ) - q b)
    simp only [Nat.cast_add,Nat.cast_one,Bool.not_eq_true',add_sub_cancel_left]
    exact (mul_div_cancel₀ _ hn).symm

/-- This is an identity on each trace, including during long outages.
Every prefix undercharges by at most one prior mass plus one visit. -/
theorem boundaryForecast_balance (N : ℕ) :
    (∑ b ∈ range N, (y b) p) - (∑ b ∈ range N, (f b) p) = (mass+1 : ℝ) * q N := by
  rw [← sum_sub_distrib,sum_congr rfl (fun b _ => step dep la c hk p r b),
    ← mul_sum,sum_range_sub,boundaryHistory,sub_zero]

/-- The estimate of the number of missing commands can replace the
count for any horizon. The error does not grow with the number of cuts. -/
theorem boundaryForecast_bounds (N : ℕ) :
    (∑ b ∈ range N, (y b) p) - (∑ b ∈ range N, (f b) p) ∈ Set.Icc (0 : ℝ) (mass+1) := by
  rw [boundaryForecast_balance]
  have h := history_mem mass B (issued p) N
  exact ⟨mul_nonneg (by positivity) h.1,mul_le_of_le_one_right (by positivity) h.2⟩

private theorem score_step (b : ℕ) :
    let l := (mass+1 : ℝ)
    (2*l-1) * ((y b) p - (f b) p)^2 + l^2 * ((q (b+1))^2 - (q b)^2) ≤ 2*l * (y b) p := by
  intro l
  have hu : 0 ≤ l := by unfold l; positivity
  have he : (y b) p - (f b) p = l * (q (b+1) - q b) := step dep la c hk p r b
  have hd : l * q (b+1) = (y b) p - (f b) p + l * q b := by rw [he]; ring
  have h : ((y b) p)^2 = (y b) p ∧ 0 ≤ (y b) p := by
    unfold boundaryOutcome Set.indicator
    split <;> simp
  have ha : ((f b) p = 0 ∧ (y b) p = 0 ∧ q (b+1) = q b) ∨ (f b) p = q b := by
    cases hprev : (issued p) (b*B)
    · left
      simp only [boundaryForecast,boundaryRead,hprev,Bool.false_eq_true,↓reduceIte,boundaryOutcome,
        Set.indicator,absent,Set.mem_ofPred_eq,false_and,boundaryHistory]
      exact ⟨rfl,trivial,rfl⟩
    · right
      rw [boundaryForecast,boundaryRead,ite_eq_left hprev]
  rcases ha with ⟨ha,hb,hc⟩ | ha
  · rw [ha,hb,hc]
    simp
  rw [mul_sub,← mul_pow,hd,ha]
  nlinarith only [congrArg (fun x => 2*l*x) h.1,
    mul_nonneg (mul_nonneg hu h.2) (history_mem mass B (issued p) b).1]

private theorem score (N : ℕ) :
    (∑ b ∈ range N, ((y b) p - (f b) p)^2) ≤ commandScoreFactor mass * ∑ b ∈ range N, (y b) p := by
  let l := (mass+1 : ℝ)
  have hp : 0 < 2*l-1 := by unfold l; linarith only [Nat.cast_nonneg (α := ℝ) mass]
  have h := sum_le_sum (s := range N) fun b _ => score_step dep la c hk p r b
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_range_sub (fun b => (q b)^2),boundaryHistory,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  rw [CommandRisk.factor_eq,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg l) (sq_nonneg (q N)))).trans h

/-- Compare on callback starts only. Squared error against the posterior
plus irreducible noise costs at most 2(mass+1)/(2mass+1) per eligible
missing command in expectation. No stationarity assumption is needed. -/
theorem boundaryForecast_score (N : ℕ) :
    let z := boundaryPosterior dep la c hk r
    (∑ b ∈ range N, (mse (y b) (z b) + mse (z b) (f b))) ≤
      commandScoreFactor mass * ∑ b ∈ range N, unifiedMeasure.real (absent dep la c hk r b) := by
  intro z
  have h₁ : ∀ b ∈ range N, Integrable (fun w => ((y b) w - (f b) w)^2) unifiedMeasure :=
    fun b _ => ((outcome_memLp dep la c hk r b).sub (forecast_memLp dep la c hk r b)).integrable_sq
  have h₂ : ∀ b ∈ range N, Integrable (y b) unifiedMeasure :=
    fun b _ => (outcome_memLp dep la c hk r b).integrable (by norm_num)
  rw [sum_congr rfl (fun b _ => (boundaryForecast_mse dep la c hk r b).symm),
    sum_congr (s₁ := range N) rfl (fun b _ => (event_mean dep la c hk r b).symm)]
  unfold mse
  rw [← integral_finsetSum _ h₁,← integral_finsetSum _ h₂,← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ h₁) ((integrable_finsetSum _ h₂).const_mul _)
    fun w => score dep la c hk w r N

/-- Only the first summand is computed from local forecasts.
The second is the separate cost of physically late first commands. -/
def forecastEntries (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ b ∈ range N, ∫ w, (f b) w ∂unifiedMeasure) +
    ∑ b ∈ range N, unifiedMeasure (lateFirst dep la c hk r b)

theorem entry_forecast_bounds (N : ℕ) :
    let actual := ∑ b ∈ range N, unifiedMeasure (failureEvent dep la c hk r .entry b)
    let estimate := forecastEntries dep la c hk r N
    estimate ≤ actual ∧ actual ≤ estimate + ENNReal.ofReal (mass+1 : ℝ) := by
  let A w := ∑ b ∈ range N, (y b) w
  let P w := ∑ b ∈ range N, (f b) w
  have hA : ∀ b ∈ range N, Integrable (y b) unifiedMeasure :=
    fun b _ => (outcome_memLp dep la c hk r b).integrable (by norm_num)
  have hP : ∀ b ∈ range N, Integrable (f b) unifiedMeasure :=
    fun b _ => (forecast_memLp dep la c hk r b).integrable (by norm_num)
  have ha : Integrable A unifiedMeasure := integrable_finsetSum _ hA
  have hp : Integrable P unifiedMeasure := integrable_finsetSum _ hP
  have hl : (∫ w, P w ∂unifiedMeasure) ≤ ∫ w, A w ∂unifiedMeasure :=
    integral_mono hp ha fun w => sub_nonneg.mp (boundaryForecast_bounds dep la c hk w r N).1
  have hu : (∫ w, A w ∂unifiedMeasure) ≤ (∫ w, P w ∂unifiedMeasure) + (mass+1 : ℝ) := by
    have hb := integral_mono ha (hp.add (integrable_const (mass+1 : ℝ)))
      fun w => sub_le_iff_le_add'.mp (boundaryForecast_bounds dep la c hk w r N).2
    simpa only [Pi.add_apply,integral_add hp (integrable_const _),integral_const,probReal_univ,one_smul] using hb
  have he : (∑ b ∈ range N, unifiedMeasure (absent dep la c hk r b)) =
      ENNReal.ofReal (∫ w, A w ∂unifiedMeasure) := by
    unfold A
    rw [integral_finsetSum _ hA,ENNReal.ofReal_sum_of_nonneg (fun b _ => by
      rw [event_mean]; exact measureReal_nonneg)]
    exact sum_congr rfl fun b _ => by rw [event_mean,ofReal_measureReal]
  dsimp only [forecastEntries]
  rw [sum_congr rfl (fun b _ => entry_split dep la c hk r b),sum_add_distrib,he,
    ← integral_finsetSum _ hP,add_right_comm _ _ (ENNReal.ofReal (mass+1 : ℝ))]
  exact ⟨add_le_add (ENNReal.ofReal_le_ofReal hl) le_rfl,
    add_le_add ((ENNReal.ofReal_le_ofReal hu).trans ENNReal.ofReal_add_le) le_rfl⟩

end Prediction

private def cover (e : Exposure) (b : ℕ) : UnifiedSpace H R → ℝ≥0∞ :=
  (toMeasurable unifiedMeasure (failureEvent dep la c hk r e b)).indicator 1

private theorem measurable_cover (e : Exposure) (b : ℕ) : Measurable (cover dep la c hk r e b) :=
  measurable_const.indicator (measurableSet_toMeasurable _ _)

private theorem count_le_cover (e : Exposure) (K : ℕ) :
    (count dep la c hk p r e K : ℝ≥0∞) ≤
      ∑ b ∈ range (blockCount B K), cover dep la c hk r e b p := by
  rw [count,← sum_boole]
  refine sum_le_sum fun b _ => ?_
  split
  next h =>
    have hb : p ∈ failureEvent dep la c hk r e b := h
    rw [cover,Set.indicator_of_mem (subset_toMeasurable unifiedMeasure _ hb)]
    rfl
  · exact zero_le

local notation "speakerInv" => (R : ℝ≥0∞)⁻¹
local notation "fee" i:max => ENNReal.ofReal (failurePrice dep c i)
local notation "unitFee" i:max e:max => ENNReal.ofReal (exposurePrice dep c i e)
local notation "lengthAt" i:max t:max =>
  blockCount (AlgConfig.outBlock (AlgConfig.ofDeployment dep) i) (sampleBudget dep t)

/-- A fixed number of input events for each speaker and horizon.
Outer probabilities suffice even without measurability of readiness. -/
def failureBudget (t : Time) : ℝ≥0∞ :=
  speakerInv * ∑ i, ∑ e, unitFee i e * ∑ b ∈ range (lengthAt i t),
    unifiedMeasure (failureEvent dep la c hk i e b)

/-- The refinement only removes charges. It works at every horizon,
for every choice of the six weights, with no assumptions on playback. -/
theorem failureBudget_le (t : Time) :
    failureBudget dep la c hk t ≤
      speakerInv * ∑ i, fee i * ∑ b ∈ range (lengthAt i t),
        unifiedMeasure {q | ready dep la c hk q i b = false} := by
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  rw [← sum_exposurePrice, sum_mul]
  refine sum_le_sum fun e _ => mul_le_mul_right (sum_le_sum fun b _ => ?_) _
  apply measure_mono
  intro q h
  exact h.1

/-- Replace just the entry count by the forecast and the late
residual. Slot coverage and internal breaks are still priced jointly
with those events, under the same world law. -/
def forecastCount (e : Exposure) (N : ℕ) : ℝ≥0∞ :=
  if e = .entry then forecastEntries dep la c hk r N
  else ∑ b ∈ range N, unifiedMeasure (failureEvent dep la c hk r e b)

def forecastBudget (t : Time) : ℝ≥0∞ :=
  speakerInv * ∑ i, ∑ e, unitFee i e * forecastCount dep la c hk i e (lengthAt i t)

def forecastReserve (kn : TightKnobs ℝ) : ℝ≥0∞ :=
  speakerInv * ∑ i, unitFee i .entry * ENNReal.ofReal (kn.priorBlocks+1 : ℝ)

omit pop [Fintype H] [DecidableEq H] in
private theorem reserve_finite : forecastReserve dep c kn ≠ ⊤ := by
  cases R with
  | zero => simp [forecastReserve]
  | succ n =>
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp))
      (ENNReal.sum_ne_top.mpr fun _ _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

/-- A single reserve for the entire run, irrespective of switching,
the number of callbacks or the probability of outages. -/
theorem forecastBudget_bounds (t : Time) :
    forecastBudget dep la c hk t ≤ failureBudget dep la c hk t ∧
    failureBudget dep la c hk t ≤ forecastBudget dep la c hk t + forecastReserve dep c kn := by
  unfold forecastBudget failureBudget forecastReserve
  constructor
  · refine mul_le_mul_right (sum_le_sum fun i _ => sum_le_sum fun e _ => mul_le_mul_right ?_ _) _
    rw [forecastCount]
    split
    next he =>
      subst e
      exact (entry_forecast_bounds dep la c hk i _).1
    · exact le_rfl
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  let a := ENNReal.ofReal (kn.priorBlocks+1 : ℝ)
  have he : unitFee i .entry * a = ∑ e, unitFee i e * (if e = .entry then a else 0) := by
    simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_add,forecastCount]
  refine mul_le_mul_right ?_ _
  by_cases ht : e = .entry
  · subst e
    simp only [↓reduceIte]
    exact (entry_forecast_bounds dep la c hk i _).2
  · simp only [ht,↓reduceIte,add_zero,le_refl]

private def envelope (t : Time) (q : UnifiedSpace H R) : ℝ≥0∞ :=
  speakerInv * ∑ i, ∑ e, unitFee i e * ∑ b ∈ range (lengthAt i t), cover dep la c hk i e b q

private theorem measurable_envelope (t : Time) :
    Measurable (envelope dep la c hk t) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun e _ =>
    measurable_const.mul (Finset.measurable_sum _ fun b _ => measurable_cover dep la c hk i e b))

private theorem integral_envelope (t : Time) :
    (∫⁻ q, envelope dep la c hk t q ∂unifiedMeasure) = failureBudget dep la c hk t := by
  have hm (i : Fin R) (e : Exposure) := Finset.measurable_sum (range (lengthAt i t))
    (fun b _ => measurable_cover dep la c hk i e b)
  have hp (i : Fin R) (e : Exposure) : Measurable fun q =>
      unitFee i e * ∑ b ∈ range (lengthAt i t), cover dep la c hk i e b q :=
    measurable_const.mul (hm i e)
  have hs (i : Fin R) := Finset.measurable_sum univ (fun e _ => hp i e)
  unfold envelope failureBudget
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hs i),
    lintegral_finsetSum _ fun i _ => hs i]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun e _ => hp i e]
  refine sum_congr rfl fun e _ => ?_
  rw [lintegral_const_mul _ (hm i e),lintegral_finsetSum _ fun b _ => measurable_cover dep la c hk i e b]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  unfold cover
  rw [lintegral_indicator_one (measurableSet_toMeasurable _ _),measure_toMeasurable]

local notation "sil" q:max t:max =>
  World.accruedCost (unifiedWorld dep q) (CodedSolution.plays (Z) (unifiedWorld dep q) la) c t

private theorem service_le_envelope (t : Time) :
    service dep la c hk t p ≤ (drift kn * sil p t + envelope dep la c hk t p) +
      (∑ i, fee i) * preCaptureCost dep {c with missed := 1} p := by
  have hs : (Z).plays (W) la = fun _ _ => none :=
    funext fun i => funext fun k => CodedSolution.silence_plays_eq_none _ _ i k
  have ho := exists_out_ge dep p
  rw [hs,world_accruedCost_none_eq,add_right_comm,service,envelope,preCaptureCost]
  simp only [World.accruedOutputs_eq_sum _ _ (fun i => ho i t),
    World.accruedOutputs_eq_sum _ _ (fun i => ho i 0),sum_const,card_range,nsmul_eq_mul,
    mul_one,ENNReal.coe_one,one_mul]
  rw [← mul_assoc (drift kn),mul_left_comm (drift kn * _),mul_left_comm (∑ i, fee i),
    ← mul_add,← mul_add,mul_sum _ _ (drift kn * _),mul_sum _ _ (∑ i, fee i),
    ← sum_add_distrib,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => (raw_le dep la c hk p i t).trans ?_) _
  exact add_le_add (add_le_add le_rfl (mul_le_mul_left (single_le_sum
    (f := fun j => fee j) (fun _ _ => zero_le) (mem_univ i)) _))
    (sum_le_sum fun e _ => mul_le_mul_right (count_le_cover dep la c hk p i e _) _)

/-- Keep the four other charges on the same horizon as the failures.
There is no presumption of their independence or separate convergence. -/
def other (t : Time) (q : UnifiedSpace H R) : ℝ≥0∞ :=
  (unifiedWorld dep q).accruedCost ((S).plays (unifiedWorld dep q) la)
    {c with missed := 0, discontinuities := 0} t

def risk : ℝ≥0∞ :=
  longRun fun t => (∫⁻ q, other dep la c (kn := kn) t q ∂unifiedMeasure) + forecastBudget dep la c hk t

private def initialFee : ℝ≥0∞ :=
  (∑ i, fee i) * preCaptureMean dep {c with missed := 1}

omit [Fintype H] in
private theorem initialFee_ne_top : initialFee dep c ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
    (preCaptureMean_ne_top dep _)

/-- Same failure budget for the total cost and the receiver part of
the comparison. The additional bill need not be independent of any input. -/
private theorem average (t : Time) (f : UnifiedSpace H R → ℝ≥0∞) :
    (∫⁻ q, f q + service dep la c hk t q ∂unifiedMeasure) ≤
      drift kn * silencePrefix dep la c t +
        ((∫⁻ q, f q ∂unifiedMeasure) + failureBudget dep la c hk t) + initialFee dep c := by
  let A := ∑ i, fee i
  let start := preCaptureCost dep {c with missed := 1}
  have h (q : UnifiedSpace H R) : f q + service dep la c hk t q ≤
      drift kn * sil q t + (f q + envelope dep la c hk t q) + A * start q := by
    have he := add_le_add (le_refl (f q)) (service_le_envelope dep la c hk q t)
    rw [← add_assoc,add_left_comm _ (drift kn * _)] at he
    exact he
  have hm := (unified_silence_unifiedCompared dep la c kn.speedBound).measurableAccrued t
  have hz : Measurable fun q => drift kn * sil q t := measurable_const.mul hm
  have hs : Measurable fun q => A * start q :=
    measurable_const.mul (measurable_preCaptureCost dep {c with missed := 1})
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_right _ hs,lintegral_const_mul _ (measurable_preCaptureCost dep _),
    lintegral_add_left hz,lintegral_const_mul _ hm,
    lintegral_add_right _ (measurable_envelope dep la c hk t),integral_envelope]
  rfl

omit pop in
theorem drop_constant {a b : Time → ℝ≥0∞} {e : ℝ≥0∞} (he : e ≠ ⊤)
    (h : ∀ t, a t ≤ b t + e) : longRun a ≤ longRun b := by
  have h0 : longRun (fun _ => e) = 0 := by
    unfold longRun
    simpa only [ENNReal.div_top] using (ENNReal.Tendsto.const_div
      ENNReal.tendsto_ofReal_atTop (Or.inr he)).limsup_eq
  refine le_trans ?_ ((longRun_add_le b (fun _ => e)).trans_eq (by rw [h0,add_zero]))
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (h t) _)

/-- Replacing the boundary probabilities by the online forecast and
the separate lateness residual has zero long-run cost. This also
holds after deducting the compulsory cost at each horizon. -/
theorem longRun_forecast (base debit : Time → ℝ≥0∞) :
    longRun (fun t => base t + forecastBudget dep la c hk t - debit t) =
      longRun (fun t => base t + failureBudget dep la c hk t - debit t) := by
  apply le_antisymm
  · refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
    exact tsub_le_tsub_right (add_le_add le_rfl (forecastBudget_bounds dep la c hk t).1) _
  refine drop_constant (reserve_finite dep c (kn := kn)) fun t => tsub_le_iff_right.mpr ?_
  rw [add_right_comm]
  refine (add_le_add le_rfl (forecastBudget_bounds dep la c hk t).2).trans ?_
  rw [← add_assoc]
  exact add_le_add le_tsub_add le_rfl

/-- Eliminate all realized service counts. The startup debit remains
finite even when a device starts before source time zero. -/
theorem rate_le_risk :
    rate dep la c hk ≤ drift kn * (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      risk dep la c hk := by
  have he := longRun_forecast dep la c hk
    (fun t => ∫⁻ q, other dep la c (kn := kn) t q ∂unifiedMeasure) (fun _ => 0)
  simp only [tsub_zero] at he
  rw [risk,he]
  refine le_trans ?_ ((longRun_add_le
    (fun t => drift kn * silencePrefix dep la c t)
    (fun t => (∫⁻ q, other dep la c (kn := kn) t q ∂unifiedMeasure) + failureBudget dep la c hk t)).trans
      (add_le_add (longRun_const_mul_le ENNReal.ofReal_ne_top _) le_rfl))
  exact drop_constant (initialFee_ne_top dep c) fun t =>
    average dep la c hk t (other dep la c (kn := kn) t)

/-- Debit against a competitor after removing the compulsory binary
play/mute cost. Subtract at the same horizon, before the limsup. -/
def excessRate : ℝ≥0∞ :=
  longRun fun t => drift kn * silencePrefix dep la c t + forecastBudget dep la c hk t -
    ∫⁻ q, callbackValue dep c t q ∂unifiedMeasure

theorem serviceExcessRate_le :
    serviceExcessRate dep la c (kn := kn) ≤ excessRate dep la c hk := by
  rw [excessRate,longRun_forecast]
  let E := ENNReal.ofReal (boundary dep c kn)
  refine drop_constant (ENNReal.add_ne_top.mpr ⟨initialFee_ne_top dep c,
    (show E ≠ ⊤ from ENNReal.ofReal_ne_top)⟩) ?_
  intro t
  let v := ∫⁻ q, callbackValue dep c t q ∂unifiedMeasure
  have hv : v ≤ silencePrefix dep la c t := by
    refine lintegral_mono fun q => (callbackValue_le dep la c (Z) t q).trans ?_
    rw [World.accruedCost,add_assoc,serviceCost]
    exact le_add_self
  have hf := ne_top_of_le_ne_top (silencePrefix_finite dep la c t) hv
  have h (q : UnifiedSpace H R) :
      serviceExcess dep la c (kn := kn) t q + callbackValue dep c t q ≤
        service dep la c hk t q + E := by
    rw [serviceExcess,tsub_add_cancel_of_le (callbackValue_le dep la c (S) t q)]
    exact service_le dep la c hk q t
  have h1 := lintegral_mono (μ := unifiedMeasure) h
  rw [lintegral_add_left (serviceExcess_measurable dep la c (kn := kn) t),
    lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at h1
  have h2 := average dep la c hk t (fun _ => 0)
  simp only [zero_add,lintegral_zero] at h2
  apply ENNReal.le_of_add_le_add_right hf
  rw [add_right_comm _ (initialFee dep c + E)]
  refine (h1.trans (add_le_add h2 le_rfl)).trans ?_
  rw [add_assoc _ (initialFee dep c)]
  exact add_le_add le_tsub_add le_rfl

/-- For the complete prior and every topology. The open numerical task
is to bound the input-event probabilities and the joint nonservice bill. -/
theorem controller_le_risk :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      drift kn * (Z).leastExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      risk dep la c hk := by
  rw [silence_least_eq_avg]
  exact (controller_le dep la c hk).trans (rate_le_risk dep la c hk)

end Probability
end Unisono.Solutions.Tight.Bellman.Callback
