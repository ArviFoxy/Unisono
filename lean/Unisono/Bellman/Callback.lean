-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Commands
import Unisono.Solutions.Adaptive.UnifiedTightDecomp

/-!
# Playback credit at a callback

Use the first decision and the cache at the request. A positive check
covers the velocity range of every subsequent regulated sample. Charge
all unverified slots. The actual device deadline is applied outside the receiver.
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
    exact hz'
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

/-- The same four non-miss charges and restart skips are debited on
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

/-- Slots for which the full-block check does not certify playback. -/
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

omit [Fintype H] in
theorem block_mem (b j : ℕ) (hj : j < B) : b*B+j ∈ (D).block b := by
  rw [Adaptive.mem_block_iff]
  rw [outBlock_eq] at hj ⊢
  change b * dep.devBlockSize (some (dep.device r)) ≤ _ ∧
    _ < (b+1)*dep.devBlockSize (some (dep.device r))
  rw [Nat.add_mul,one_mul]
  omega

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

omit pop in
theorem drop_constant {a b : Time → ℝ≥0∞} {e : ℝ≥0∞} (he : e ≠ ⊤)
    (h : ∀ t, a t ≤ b t + e) : longRun a ≤ longRun b := by
  have h0 : longRun (fun _ => e) = 0 := by
    unfold longRun
    simpa only [ENNReal.div_top] using (ENNReal.Tendsto.const_div
      ENNReal.tendsto_ofReal_atTop (Or.inr he)).limsup_eq
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le b (fun _ => e)).trans_eq (by rw [h0,add_zero]))
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (h t) _)

end Counts
end Unisono.Solutions.Tight.Bellman.Callback
