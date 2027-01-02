-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.FirstLate
public import Unisono.Bellman.Capture
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
import Unisono.Solutions.Adaptive.MeasurableOutputCost

/-!
# Bounding skipped frames from source advance and issued positions

A later play consumes at least 1 − u frames even after a device erasure.
Subtract this progress before pricing skipped frames. A silent output
can release at most that much progress. This estimate needs no restriction
on jump length, synchronization or packet delivery.

Alternatively, price the jumps in the receiver's actual commands.
Reserve one fractional advance per late slot and one per affected callback.
This removes the clock and per-mute allowances at the cost of an
expectation over local position changes.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Restart
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

section Advance
variable {u : ℝ} {f : ℕ → Option ℝ}

private theorem move (hu : 0 ≤ u) (hu' : u < 1) {k : ℕ} {x y : ℝ}
    (hx : lastPlayed f k = some x) (hy : f k = some y) (ha : x + (1-u) ≤ y) :
    (missedAt f k : ℝ) + (1-u) ≤ y-x := by
  have hz : ⌊1 - (y-x)⌋.toNat = 0 := by
    have hlt : ⌊1 - (y-x)⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith only [ha,hu'])
    omega
  rw [missedAt_of_lastPlayed hy hx,hz,add_zero]
  let m := (⌊y-x-1⌋ - (trailing f k : ℤ)).toNat
  by_cases h : m = 0
  · rw [show (⌊y-x-1⌋ - (trailing f k : ℤ)).toNat = 0 from h,Nat.cast_zero]
    linarith only [ha]
  have he : (m : ℤ) ≤ ⌊y-x-1⌋ := by unfold m at *; omega
  have hb : (m : ℝ) ≤ y-x-1 := le_trans (by exact_mod_cast he) (Int.floor_le _)
  change (m : ℝ) + _ ≤ _
  linarith only [hb,hu]

private theorem advance (hu : 0 ≤ u) (hu' : u < 1)
    (hn : ∀ k y, f k = some y → 0 ≤ y)
    (hm : ∀ ⦃i k x y⦄, i < k → f i = some x → f k = some y → x + (1-u) ≤ y)
    (K : ℕ) :
    Gap.skips K f + (1-u) * (K - Gap.mutes K f - 1) ≤ (lastPlayed f K).getD 0 := by
  induction K with
  | zero =>
    simp only [Gap.skips,Gap.mutes,range_zero,sum_empty,Nat.cast_zero,lastPlayed,Option.getD_none]
    linarith only [hu']
  | succ k ih =>
    simp only [Gap.skips,Gap.mutes,Gap.mute,sum_range_succ,Nat.cast_succ] at ih ⊢
    cases hy : f k with
    | none =>
      rw [lastPlayed_succ_none hy]
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      linarith only [ih]
    | some y =>
      rw [lastPlayed_succ_some hy]
      simp only [Option.getD_some,Option.isSome_some,↓reduceIte,add_zero]
      cases hx : lastPlayed f k with
      | some x =>
        obtain ⟨ht,h⟩ := lastPlayed_some hx
        have he := move hu hu' hx hy (hm (by omega) h hy)
        rw [hx,Option.getD_some] at ih
        linarith only [ih,he]
      | none =>
        have he : ¬ ∃ i < k, (f i).isSome := by
          rintro ⟨i,hi,hs⟩
          simp [eq_none_of_lastPlayed_none hx i hi] at hs
        have h (i : ℕ) (hi : i ∈ range k) : (f i).isSome ≠ true :=
          fun hs => he ⟨i,mem_range.mp hi,hs⟩
        rw [sum_eq_zero (fun i hi => ite_eq_right (h i hi)),
          sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => ite_eq_right (h i hi))]
        simpa [missedAt,hy,he] using hn k y hy

end Advance

section Issued

variable {f g : ℕ → Option ℝ} {u : ℝ}

/-- Forward advance beyond the slots already counted as silent. Unlike
the delivered trace, the command stream includes late requests. -/
def advanceAt (u : ℝ) (g : ℕ → Option ℝ) (k : ℕ) : ℝ :=
  match lastPlayed g k, g k with
  | some x, some y => commandSkip u x y (trailing g k)
  | _, _ => 0

def advances (u : ℝ) (g : ℕ → Option ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, advanceAt u g k

theorem commandSkip_eq (u x y : ℝ) (d : ℕ) :
    commandSkip u x y d =
      max ((⌊y-x-1⌋ - (d : ℤ)).toNat : ℝ) (y-x-1-d-u) := rfl

/-- On an edge with both endpoints intact the only overestimate
is a fraction of a frame. The next lemma removes it on normal steps. -/
theorem commandSkip_rounding (x y : ℝ) (d : ℕ) (hu : u < 1) :
    commandSkip u x y d - ((⌊y-x-1⌋ - (d : ℤ)).toNat : ℝ) ∈ Set.Ico 0 (1-u) := by
  have hi : (⌊y-x-1⌋ : ℝ) - (d : ℝ) ≤ ((⌊y-x-1⌋ - (d : ℤ)).toNat : ℝ) := by
    exact_mod_cast (show ⌊y-x-1⌋ - (d : ℤ) ≤ ((⌊y-x-1⌋ - (d : ℤ)).toNat : ℤ) by omega)
  rw [commandSkip_eq]
  exact ⟨sub_nonneg.mpr (le_max_left ..), sub_lt_iff_lt_add.mpr
    (max_lt (by linarith only [hu]) (by linarith only [hi,Int.lt_floor_add_one (y-x-1)]))⟩

/-- The command price is zero on every ordinary regulated step. -/
theorem commandSkip_zero (u x y : ℝ) (hu : u < 1) (h : y ≤ x + (1+u)) :
    commandSkip u x y 0 = 0 := by
  have hi : ⌊y-x-1⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith only [h,hu])
  rw [commandSkip_eq,Nat.cast_zero,sub_zero,show ⌊y-x-1⌋.toNat = 0 by omega,
    Nat.cast_zero,max_eq_left (by linarith only [h])]

private theorem advance_nonneg (u : ℝ) (g : ℕ → Option ℝ) (k : ℕ) :
    0 ≤ advanceAt u g k := by
  unfold advanceAt
  split
  · rw [commandSkip_eq]
    exact le_trans (Nat.cast_nonneg _) (le_max_left ..)
  · exact le_rfl

/-- After a late slot, keep the allowance for the closing edge even
if both traces were silent. This pays for that edge only once. Outside
a late prefix the two histories can instead agree exactly. -/
private def balance (u : ℝ) (f g : ℕ → Option ℝ) (k : ℕ) (b : ℝ) (openSlot : Prop) : Prop :=
  0 ≤ b ∧ ∀ x, lastPlayed f k = some x → ∃ z, lastPlayed g k = some z ∧
    ((openSlot ∧ z = x ∧ trailing g k = trailing f k) ∨
      z - x - trailing f k + trailing g k + u ≤ b)

private theorem balance_mute {k : ℕ} {b d : ℝ} {before after : Prop}
    (h : balance u f g k b before) (hf : f k = none) (hg : g k = none)
    (hd : 0 ≤ d) (keep : before → after ∨ u ≤ d) :
    balance u f g (k+1) (b+d) after := by
  refine ⟨add_nonneg h.1 hd, fun x hx => ?_⟩
  rw [lastPlayed_succ_none hf] at hx
  obtain ⟨z,hz,hz'⟩ := h.2 x hx
  rw [lastPlayed_succ_none hg,trailing_succ_none hf,trailing_succ_none hg]
  refine ⟨z,hz,?_⟩
  rcases hz' with ⟨ho,rfl,he⟩ | he
  · rcases keep ho with ha | ha
    · exact .inl ⟨ha,rfl,by rw [he]⟩
    · right
      rw [he]
      linarith only [h.1,ha]
  · right
    push_cast
    linarith only [he,hd]

private theorem balance_erase {k : ℕ} {b y d : ℝ} {before after : Prop}
    (h : balance u f g k b before) (hf : f k = none) (hg : g k = some y)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (first : before → u ≤ d) :
    balance u f g (k+1) (b + advanceAt u g k + (u+d)) after := by
  refine ⟨add_nonneg (add_nonneg h.1 (advance_nonneg ..)) (add_nonneg hu hd), fun x hx => ?_⟩
  rw [lastPlayed_succ_none hf] at hx
  obtain ⟨z,hz,hz'⟩ := h.2 x hx
  refine ⟨y,lastPlayed_succ_some hg,.inr ?_⟩
  have ha : y-z-1-trailing g k-u ≤ advanceAt u g k := by
    rw [advanceAt,hz,hg]
    exact le_max_right _ _
  rw [trailing_succ_none hf,trailing_succ_some hg,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  rcases hz' with ⟨ho,rfl,he⟩ | he
  · rw [he] at ha
    linarith only [h.1,ha,first ho]
  · linarith only [hd,he,ha]

private theorem whole_le {v a : ℝ} (d : ℕ) (ha : 0 ≤ a) (hv : v-d ≤ a) :
    ((⌊v⌋ - (d : ℤ)).toNat : ℝ) ≤ a := by
  by_cases hz : (⌊v⌋ - (d : ℤ)).toNat = 0
  · rwa [hz,Nat.cast_zero]
  have hi : (((⌊v⌋ - (d : ℤ)).toNat : ℤ) : ℝ) ≤ (⌊v⌋ : ℝ) - (d : ℝ) := by
    exact_mod_cast (show ((⌊v⌋ - (d : ℤ)).toNat : ℤ) ≤ ⌊v⌋ - (d : ℤ) by omega)
  rw [Int.cast_natCast] at hi
  exact hi.trans ((sub_le_sub (Int.floor_le v) le_rfl).trans hv)

private theorem balance_play {k : ℕ} {b y : ℝ} {before : Prop}
    (h : balance u f g k b before)
    (hf : f k = some y) (hg : g k = some y)
    (hm : ∀ x, lastPlayed f k = some x → x < y) :
    balance u f g (k+1) (b + advanceAt u g k - missedAt f k) True := by
  refine ⟨sub_nonneg.mpr ?_, fun x hx => ?_⟩
  · have hp := add_nonneg h.1 (advance_nonneg u g k)
    cases hx : lastPlayed f k with
    | none =>
      have he : ¬ ∃ i < k, (f i).isSome := by
        rintro ⟨i,hi,hs⟩
        simp [eq_none_of_lastPlayed_none hx i hi] at hs
      simpa only [missedAt,hf,he,↓reduceIte,Nat.cast_zero] using hp
    | some x =>
      have ht : ⌊1-(y-x)⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith only [hm x hx])
      rw [missedAt_of_lastPlayed hf hx,show ⌊1-(y-x)⌋.toNat = 0 by omega,add_zero]
      obtain ⟨z,hz,hz'⟩ := h.2 x hx
      have ha : advanceAt u g k = commandSkip u z y (trailing g k) := by rw [advanceAt,hz,hg]
      rw [ha,commandSkip_eq] at hp ⊢
      rcases hz' with ⟨_,rfl,he⟩ | he
      · rw [he]
        exact (le_max_left ..).trans (le_add_of_nonneg_left h.1)
      · have hq := le_max_right ((⌊y-z-1⌋ - (trailing g k : ℤ)).toNat : ℝ)
          (y-z-1-trailing g k-u)
        exact whole_le _ hp (by linarith only [he,hq])
  · rw [lastPlayed_succ_some hf] at hx
    exact ⟨y,lastPlayed_succ_some hg,.inl ⟨trivial,Option.some.inj hx,
      (trailing_succ_some hg).trans (trailing_succ_some hf).symm⟩⟩

/-- A late run of length n joins at most n+1 edges. The supplied
markers may overcount starts, including across callback boundaries.
The inequality holds even if some late slots had no command. -/
theorem skips_le_edges (hu : 0 ≤ u) (late first : ℕ → Bool)
    (hs : ∀ k, late k → (k = 0 ∨ late (k-1) ≠ true) → first k)
    (hf : ∀ k, f k = if late k then none else g k)
    (hm : ∀ ⦃i k x y⦄, i < k → f i = some x → f k = some y → x < y) (n : ℕ) :
    Gap.skips n f ≤ advances u g n + u *
      (Gap.occurrences n late + Gap.occurrences n (fun k => late k && first k)) := by
  let credit (k : ℕ) := advances u g k + u *
    (Gap.occurrences k late + Gap.occurrences k (fun i => late i && first i)) - Gap.skips k f
  suffices balance u f g n (credit n) (n = 0 ∨ late (n-1) ≠ true) from sub_nonneg.mp this.1
  induction n with
  | zero =>
    simp only [credit,advances,Gap.occurrences,Gap.skips,range_zero,sum_empty,
      mul_zero,add_zero,sub_zero,balance,lastPlayed]
    exact ⟨le_rfl,fun _ h => by cases h⟩
  | succ k ih =>
    have he : credit (k+1) = credit k + advanceAt u g k +
        (if late k then u + (if first k then u else 0) else 0) -
        (if (f k).isSome then (missedAt f k : ℝ) else 0) := by
      simp only [credit,advances,Gap.occurrences,Gap.skips,sum_range_succ]
      by_cases hl : late k = true
      · by_cases hb : first k = true <;> simp [hl,hb] <;> ring
      · simp [hl]; ring
    rw [he]
    have hz (hg : g k = none) : advanceAt u g k = 0 := by
      unfold advanceAt; rw [hg]; cases lastPlayed g k <;> rfl
    cases hl : late k with
    | true =>
      have ha : f k = none := by simp [hf k,hl]
      have hd : 0 ≤ (if first k then u else 0) := ite_nonneg hu le_rfl
      simp only [ha,Option.isSome_none,Bool.false_eq_true,↓reduceIte,sub_zero]
      cases hg : g k with
      | none =>
        rw [hz hg,add_zero]
        exact balance_mute ih ha hg (add_nonneg hu hd) (fun _ => .inr (le_add_of_nonneg_right hd))
      | some y =>
        exact balance_erase ih ha hg hu hd (fun h => by rw [ite_eq_left (hs k hl h)])
    | false =>
      have ha : f k = g k := by simp [hf k,hl]
      simp only [Nat.succ_ne_zero,Nat.add_sub_cancel,hl,Bool.false_eq_true,↓reduceIte,add_zero]
      cases hg : g k with
      | none =>
        have hn := ha.trans hg
        simpa [hn,hz hg] using (balance_mute (after := True) ih hn hg
          (le_refl (0:ℝ)) (fun _ => .inl trivial))
      | some y =>
        have hp := ha.trans hg
        have hh (x : ℝ) (hx : lastPlayed f k = some x) : x < y := by
          obtain ⟨ht,hx'⟩ := lastPlayed_some hx
          exact hm (by omega) hx' hp
        simpa [hp] using balance_play ih hp hg hh

/-- Any pattern of late callbacks, including partial blocks. Charging
both ends of each erased command is useful on an observed trace. -/
theorem skips_le_advances (hu : 0 ≤ u) (late : ℕ → Bool)
    (hf : ∀ k, f k = if late k then none else g k)
    (hm : ∀ ⦃i k x y⦄, i < k → f i = some x → f k = some y → x < y) (n : ℕ) :
    Gap.skips n f ≤ advances u g n + (u+u) *
      Gap.occurrences n (fun k => (g k).isSome && late k) := by
  let erased k := (g k).isSome && late k
  have he (k) : f k = if erased k then none else g k := by
    rw [hf k]; cases h : g k <;> simp [erased,h]
  simpa only [Bool.and_self,mul_add,add_mul,erased] using
    skips_le_edges hu erased erased (fun _ h _ => h) he hm n

end Issued

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "u" => kn.speedBound
local notation "S" => unifiedTightSolution dep la c kn
local notation "W" p:max => unifiedWorld dep p
local notation "F" p:max r:max => CodedSolution.plays (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la r
local notation "K" p:max r:max t:max => speakerSampleCount dep p r t
local notation "slow" => Real.exp (-maxClockLogRate) * dep.rate
local notation "fast" => Real.exp maxClockLogRate * dep.rate
local notation "M" => (c.missed : ℝ)

include hk in
/-- The whole-prefix check in the evaluator includes every physical
play, even before warm-up. It excludes slots after the scoring cutoff. -/
theorem advance_le (p : UnifiedSpace H R) (r : Fin R) (n : ℕ) :
    Gap.skips n (F p r) + (1-u) * (n - Gap.mutes n (F p r) - 1) ≤
      (lastPlayed (F p r) n).getD 0 :=
  advance hk.speedBound_nonneg hk.speedBound_lt_one
    (fun _ _ h => (S).nonneg_of_plays (W p) la h)
    (fun {_ _ _ _} => unifiedTightSolution_plays_advance dep la c kn
      hk.speedBound_nonneg hk.speedBound_lt_one (W p) la r) n

private theorem last_le (p : UnifiedSpace H R) (r : Fin R) {t : Time} (ht : 0 < t) :
    (lastPlayed (F p r) (K p r t)).getD 0 ≤ fast * t + 1 := by
  cases hx : lastPlayed (F p r) (K p r t) with
  | none =>
    have := dep.rate_pos
    simp only [Option.getD_none]
    positivity
  | some x =>
    obtain ⟨h,hx'⟩ := lastPlayed_some hx
    have hc := (codedSolution_plays_capture_lt_out (S) (W p) la r _ hx').2
    have ho := not_le.mp (Nat.find_min (exists_out_ge dep p r t)
      (show (K p r t) - 1 - trailing (F p r) (K p r t) < (K p r t) by omega))
    rw [Int.floor_toNat] at hc
    have hn := unifiedWorld_capture_lt_bound dep p (hc.trans ho)
    rw [mul_comm dep.rate] at hn
    exact (Nat.lt_floor_add_one x).le.trans (add_le_add hn.le le_rfl)

def initial (bound : ℝ) (p : UnifiedSpace H R) : ℝ :=
  1 + (1-bound) * (Real.exp (-maxClockLogRate) * dep.rate * lateStart dep p + 2)

include hk in
/-- Source advance and output counts refer to the same physical horizon. -/
theorem skips_le (p : UnifiedSpace H R) (r : Fin R) {t : Time} (ht : 0 < t) :
    Gap.skips (K p r t) (F p r) ≤ captureDeficit dep.rate u * t +
      initial dep u p + (1-u) * Gap.mutes (K p r t) (F p r) := by
  have hK : slow * (t - lateStart dep p) - 1 ≤ ((K p r t) : ℝ) := by
    refine le_trans ?_ (speakerSampleCount_bounds dep p r ht).1
    refine sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_)
      (mul_pos (Real.exp_pos _) dep.rate_pos).le) le_rfl
    exact single_le_sum (f := fun j => max 0 (PathSample.devStartTime (extractDyn p.2)
      (dep.device j))) (fun _ _ => le_max_left ..) (mem_univ r)
  have he := (advance_le dep la c hk p r (K p r t)).trans (last_le dep la c (kn := kn) p r ht)
  rw [deficit_eq,initial]
  linarith only [he,mul_le_mul_of_nonneg_left hK (sub_pos.mpr hk.speedBound_lt_one).le]

section Requests

variable [Fintype H]
open Unisono.Spec.Streaming.RunMeasurable
local notation "G" p:max i:max => commandPosition dep la c hk p i
local notation "B" => ENNReal.ofReal (erasedSkipPrice u M)

/-- Only issued positions are inspected. The random output count
chooses a prefix for evaluation and is never passed to the receiver. -/
def advancePrefix (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (M * advances u (G p i) (K p i t))

def advanceRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, advancePrefix dep la c hk t p ∂unifiedMeasure

private theorem measurable_history (i : Fin R) (k : ℕ) :
    (Measurable fun p => lastPlayed (G p i) k) ∧
    (Measurable fun p => trailing (G p i) k) := by
  induction k with
  | zero => exact ⟨measurable_const,measurable_const⟩
  | succ k ih =>
    have hg := commandPosition_measurable dep la c hk i k
    have hs := measurableSet_eq_fun (measurable_option_isSome hg) (measurable_const (a := true))
    constructor
    · convert Measurable.ite hs hg ih.1 using 1
      funext p
      rcases Option.eq_none_or_eq_some ((G p i) k) with h | ⟨y,h⟩ <;> simp [lastPlayed,h]
      exact fun _ => inferInstance
    · convert Measurable.ite hs (measurable_const (a := (0:ℕ))) (ih.2.add_const 1) using 1
      funext p
      rcases Option.eq_none_or_eq_some ((G p i) k) with h | ⟨y,h⟩ <;> simp [trailing,h]
      exact fun _ => inferInstance

theorem measurable_advanceAt (i : Fin R) (k : ℕ) :
    Measurable fun p => advanceAt u (G p i) k := by
  obtain ⟨hx,hd⟩ := measurable_history dep la c hk i k
  have hy := commandPosition_measurable dep la c hk i k
  have ha := ((measurable_option_getD (g := fun _ => 0) measurable_const hy).sub
    (measurable_option_getD (g := fun _ => 0) measurable_const hx)).sub_const 1
  have hw := (measurable_of_countable (fun z : ℤ => (z.toNat : ℝ))).comp
    (ha.floor.sub ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp hd))
  have hb := hw.max ((ha.sub ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hd)).sub_const u)
  have hs := (measurableSet_eq_fun (measurable_option_isSome hx) (measurable_const (a := true))).inter
    (measurableSet_eq_fun (measurable_option_isSome hy) (measurable_const (a := true)))
  convert Measurable.ite hs hb (measurable_const (a := 0)) using 1
  funext p
  cases hx' : lastPlayed (G p i) k <;> cases hy' : (G p i) k <;>
    simp [Function.comp_def,advanceAt,hx',hy',commandSkip_eq]
  exact fun _ => inferInstance

theorem measurable_advancePrefix (t : Time) : Measurable (advancePrefix dep la c hk t) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Measurable.ennreal_ofReal
    (measurable_const.mul ?_))
  refine Measurable.find (f := fun n p => advances u (G p i) n)
    (p := fun n p => t ≤ ((W p).speaker i).out n) ?_
    (fun n => measurableSet_le measurable_const ((unifiedWorld_measurableWorld dep).out i n))
    (fun p => exists_out_ge dep p i t)
  exact fun n => Finset.measurable_sum _ fun k _ => measurable_advanceAt dep la c hk i k

/-- Use the *actual* receiver, including the fallback jump. No independence between callbacks and commands is required. -/
theorem skipPrefix_le_advances (t : Time) (p : UnifiedSpace H R) :
    skipPrefix dep la c (kn := kn) t p ≤
      advancePrefix dep la c hk t p + B * Callback.erasures dep la c hk t p := by
  rw [skipPrefix,advancePrefix,Callback.erasures,World.accruedOutputs_eq_sum _ _
    (unifiedWorld_output_exists dep p t),mul_left_comm B,← mul_add,mul_sum _ _ B,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  let late := callbackClosed ((W p).speaker i)
  have hb := skips_le_advances hk.speedBound_nonneg late
    (commandPosition_played dep la c hk p i)
    (fun {_ _ _ _} => unifiedTightSolution_plays_strictMono dep la c kn
      hk.speedBound_nonneg hk.speedBound_lt_one (W p) la i) (K p i t)
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb c.missed.coe_nonneg)).trans ?_
  rw [mul_add,← mul_assoc]
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  rw [ENNReal.ofReal_mul (mul_nonneg c.missed.coe_nonneg
    (add_nonneg hk.speedBound_nonneg hk.speedBound_nonneg)),Gap.occurrences,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> norm_num)]
  refine mul_le_mul_right (sum_le_sum fun k _ => ?_) _
  simp only [Callback.erased,commandState,Bool.and_eq_true,late]
  split <;> simp [*]

local notation "edge" => ENNReal.ofReal (M * u)

/-- Correction for joining advances at the device. The counts
come from the output clock and are independent of the choice of
accounting horizon for command predictions. -/
def edgePrefix (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  edge * (callbackValue dep {c with missed := 1} t p + Callback.lateBlocks dep t p)

def edgeBudget (a : Fin R → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (blockSkipPrice u M (Callback.erasureLimit dep a) (Callback.blockLimit dep a))

/-- Per prefix, count each late output and each affected callback
once, even for partial blocks. The input commands still determine
all the advances on the right hand side. -/
theorem skipPrefix_le_blocks (t : Time) (p : UnifiedSpace H R) :
    skipPrefix dep la c (kn := kn) t p ≤ advancePrefix dep la c hk t p +
      edgePrefix dep c (kn := kn) t p := by
  rw [skipPrefix,advancePrefix,edgePrefix,callbackValue,Callback.lateBlocks,← mul_add,
    mul_left_comm edge,← mul_add,← sum_add_distrib,mul_sum _ _ edge,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  let late := callbackClosed ((W p).speaker i)
  let first (k : ℕ) := k % (AlgConfig.ofDeployment dep).outBlock i == 0
  have hb := skips_le_edges hk.speedBound_nonneg late first (Callback.closed_start dep i p)
    (commandPosition_played dep la c hk p i)
    (fun {_ _ _ _} => unifiedTightSolution_plays_strictMono dep la c kn
      hk.speedBound_nonneg hk.speedBound_lt_one (W p) la i) (K p i t)
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb c.missed.coe_nonneg)).trans ?_
  rw [mul_add,← mul_assoc,Gap.optimum,NNReal.coe_one,one_mul]
  exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl (by
    rw [ENNReal.ofReal_mul (mul_nonneg c.missed.coe_nonneg hk.speedBound_nonneg)]
    exact mul_le_mul_right ENNReal.ofReal_add_le _))

include hk in
omit [Fintype H] in
theorem edge_rate (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    longRun (fun t => ∫⁻ p, edgePrefix dep c (kn := kn) t p ∂unifiedMeasure) ≤
      edgeBudget dep c (kn := kn) a := by
  unfold edgePrefix
  obtain ⟨hf,hle⟩ := Callback.blockLimit_bounds dep ha
  change _ ≤ ENNReal.ofReal ((M * u) * (Callback.erasureLimit dep a + Callback.blockLimit dep a))
  rw [ENNReal.ofReal_mul (mul_nonneg c.missed.coe_nonneg hk.speedBound_nonneg),
    ENNReal.ofReal_add (hf.trans hle) hf]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (measurable_callbackValue dep {c with missed := 1} _)]
  refine (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_right
    ((longRun_add_le _ _).trans (add_le_add ?_ (Callback.lateBlocks_rate dep c hR ha))) _)
  exact Callback.callbackValue_rate dep {c with missed := 1} hR ha

/-- Price device erasures after grouping the edges in each callback.
The advance rate is still the expectation of the issued commands. -/
def positionBudget (a : Fin R → ℝ) : ℝ≥0∞ :=
  advanceRate dep la c hk + edgeBudget dep c (kn := kn) a

/-- The grouped allowance never exceeds the separate per-command
erasure bound. Both estimates use the same forecast of advances. -/
theorem positionBudget_le {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    positionBudget dep la c hk a ≤
      advanceRate dep la c hk + B * ENNReal.ofReal (Callback.erasureLimit dep a) := by
  refine add_le_add le_rfl ?_
  rw [← ENNReal.ofReal_mul (show 0 ≤ erasedSkipPrice u M from
    mul_nonneg c.missed.coe_nonneg (add_nonneg hk.speedBound_nonneg hk.speedBound_nonneg))]
  unfold edgeBudget
  refine ENNReal.ofReal_le_ofReal ?_
  let e := Callback.erasureLimit dep a
  change M * u * (e + Callback.blockLimit dep a) ≤ M * (u+u) * e
  rw [mul_add M,add_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Callback.blockLimit_bounds dep ha).2)
    (mul_nonneg c.missed.coe_nonneg hk.speedBound_nonneg)

theorem skipRate_le_positions (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    longRun (fun t => ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure) ≤
      positionBudget dep la c hk a := by
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add le_rfl (edge_rate dep c hk hR ha)))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    ((lintegral_mono (skipPrefix_le_blocks dep la c hk t)).trans_eq ?_) _)
  rw [lintegral_add_left (measurable_advancePrefix dep la c hk t)]

end Requests

local notation "q" => skipPerMute u M
local notation "D" => restartSkipRate dep.rate u M

variable (kn) in
/-- Muted device samples, averaged across speakers, including both
a missing command and commands that fail to reach the device. -/
def mutes (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (W p).accruedOutputs (fun r k => if ¬Gap.state (F p r) (k+1) then 1 else 0) t

variable (kn) in
def muteRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, mutes dep la c kn t p ∂unifiedMeasure

variable (kn) in
def skipBudget : ℝ≥0∞ :=
  ENNReal.ofReal D + ENNReal.ofReal q * muteRate dep la c kn

theorem mutes_eq (t : Time) (p : UnifiedSpace H R) :
    mutes dep la c kn t p =
    (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (Gap.mutes (K p r t) (F p r)) := by
  rw [mutes,World.accruedOutputs_eq_sum _ _ (fun r => exists_out_ge dep p r t)]
  refine congrArg _ (sum_congr rfl fun r _ => ?_)
  rw [Gap.mutes,ENNReal.ofReal_sum_of_nonneg
    (fun k _ => by unfold Gap.mute; split <;> norm_num)]
  refine sum_congr rfl fun k _ => ?_
  cases hx : (F p r) k <;> simp [Gap.mute,Gap.state,hx]

variable (kn) in
def debit (price : ℝ) (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ENNReal.ofReal (D * t) + ENNReal.ofReal (M * initial dep u p) +
    ENNReal.ofReal price * mutes dep la c kn t p

omit [TimingSupport pop] [DecidableEq H] in
private theorem integrable_initial :
    Integrable (fun p => M * initial dep u p) unifiedMeasure := by
  have := lateStart_integrable dep
  unfold initial
  fun_prop

theorem measurable_mutes [Fintype H] (t : Time) : Measurable (mutes dep la c kn t) :=
  measurable_accruedOutputs_indicator dep _ (fun i k =>
    (state_true dep la c (kn := kn) i (k+1)).compl) t

theorem debit_aemeasurable [Fintype H] (price : ℝ) (t : Time) :
    AEMeasurable (debit dep la c kn price t) unifiedMeasure := by
  have hm := measurable_mutes dep la c (kn := kn) t
  have hi := (integrable_initial dep c (kn := kn)).aestronglyMeasurable.aemeasurable
  exact (aemeasurable_const.add (ENNReal.measurable_ofReal.comp_aemeasurable hi)).add
    (measurable_const.mul hm).aemeasurable

theorem debit_rate (price : ℝ) :
    longRun (fun t => ∫⁻ p, debit dep la c kn price t p ∂unifiedMeasure) ≤
      ENNReal.ofReal D + ENNReal.ofReal price * muteRate dep la c kn := by
  have hi := integrable_initial dep c (kn := kn)
  have hm : AEMeasurable (fun p => ENNReal.ofReal (M * initial dep u p)) unifiedMeasure := ENNReal.measurable_ofReal.comp_aemeasurable hi.aestronglyMeasurable.aemeasurable
  simp only [debit,add_assoc,lintegral_add_left measurable_const,lintegral_const,
    measure_univ,mul_one,lintegral_add_left' hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [← add_assoc]
  refine (longRun_add_le _ _).trans (add_le_add ?_ (longRun_const_mul_le ENNReal.ofReal_ne_top _))
  refine (Callback.drop_constant (b := fun t => ENNReal.ofReal (D * t))
    hi.lintegral_lt_top.ne (fun _ => le_rfl)).trans ?_
  simpa only [add_zero] using longRun_ofReal_linear_add_const_le D 0

private theorem early (p : UnifiedSpace H R) (r : Fin R) {t : Time} (ht : ¬0 < t) :
    Gap.skips (K p r t) (F p r) = 0 := by
  refine sum_eq_zero fun i hi => ite_eq_right ?_
  intro he
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp he
  have hc := (codedSolution_plays_capture_lt_out (S) (W p) la r _ hx).2
  have ho := not_le.mp (Nat.find_min (exists_out_ge dep p r t) (mem_range.mp hi))
  apply ht
  refine lt_of_le_of_lt ?_ (hc.trans ho)
  exact (unifiedWorld_capture_zero dep p).symm.le.trans
    ((W p).source.capture_strictMono.monotone (Nat.zero_le _))

local notation "base" t:max p:max =>
  ENNReal.ofReal (D * t) + ENNReal.ofReal (M * initial dep u p)
local notation "count" t:max p:max r:max => Gap.mutes (K p r t) (F p r)

include hk in
private theorem skip_charge (p : UnifiedSpace H R) (r : Fin R) (t : Time) :
    ENNReal.ofReal (M * Gap.skips (K p r t) (F p r)) ≤
      base t p + ENNReal.ofReal q * ENNReal.ofReal (count t p r) := by
  by_cases ht : 0 < t
  · refine (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (skips_le dep la c hk p r ht) c.missed.coe_nonneg)).trans ?_
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc M (1-u)]
    refine ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le ?_)
    exact (ENNReal.ofReal_mul (mul_nonneg c.missed.coe_nonneg
      (sub_pos.mpr hk.speedBound_lt_one).le)).le
  · rw [early dep la c p r ht,mul_zero,ENNReal.ofReal_zero]
    exact bot_le

private theorem average (p : UnifiedSpace H R) (t : Time)
    (fixed price : ℝ≥0∞) {b : Fin R → ℝ≥0∞}
    (h : ∀ r, b r ≤ fixed + price * ENNReal.ofReal (count t p r)) :
    (R : ℝ≥0∞)⁻¹ * ∑ r, b r ≤ fixed + price * mutes dep la c kn t p := by
  refine (mul_le_mul_right (sum_le_sum fun i _ => h i) _).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,
    ← mul_assoc,← mul_sum,mutes_eq]
  exact add_le_add ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le)
    (mul_left_comm _ _ _).le

include hk in
theorem skipPrefix_le (t : Time) (p : UnifiedSpace H R) :
    skipPrefix dep la c (kn := kn) t p ≤ debit dep la c kn q t p :=
  average dep la c (kn := kn) p t (base t p) (ENNReal.ofReal q)
    (fun r => skip_charge dep la c hk p r t)

include hk in
/-- This estimate also holds independently of the jump allowance. -/
theorem skipRate_le :
    longRun (fun t => ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure) ≤
      skipBudget dep la c kn := by
  refine le_trans ?_ (debit_rate dep la c (kn := kn) q)
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono (skipPrefix_le dep la c hk t)) _)

local notation "step" => stepPrice dep.rate u (EvalWeights.ofWeights c) / 3

include hk in
theorem rough_le (t : Time) (p : UnifiedSpace H R) :
    c.roughness * (W p).accruedOutputs (billedRoughness true (W p) ((S).plays (W p) la)) t ≤
    ENNReal.ofReal step + ENNReal.ofReal step * mutes dep la c kn t p := by
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),
    mul_left_comm,mul_sum _ _ (c.roughness : ℝ≥0∞)]
  exact average dep la c (kn := kn) p t _ _ fun i => rough_mutes_le dep la c hk p i (K p i t)

/-- Exactly one charge per muted device output. The only other
misses are the extra source frames skipped on played outputs. -/
theorem serviceCost_eq_mutes_add_skips (t : Time) (p : UnifiedSpace H R) :
    serviceCost c (W p) ((S).plays (W p) la) t =
    c.missed * mutes dep la c kn t p + skipPrefix dep la c (kn := kn) t p := by
  rw [serviceCost_eq,mutes_eq,skipPrefix,mul_left_comm (c.missed : ℝ≥0∞),← mul_add,
    mul_sum _ _ (c.missed : ℝ≥0∞),← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun r _ => ?_)
  have hm : 0 ≤ count t p r := sum_nonneg fun _ _ => by unfold Gap.mute; split <;> norm_num
  have hs : 0 ≤ Gap.skips (K p r t) (F p r) := sum_nonneg fun _ _ => by split <;> positivity
  rw [Gap.bill,Gap.missed_eq,mul_add,
    ENNReal.ofReal_add (mul_nonneg c.missed.coe_nonneg hm) (mul_nonneg c.missed.coe_nonneg hs),
    ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal]

local notation "P" => mutePrice dep.rate u (EvalWeights.ofWeights c)

include hk in
/-- The only allowance at the cutoff is for one change of speed.
All misses are counted inside the prefix. -/
theorem outputs_le (t : Time) (p : UnifiedSpace H R) :
    c.roughness * (W p).accruedOutputs (billedRoughness true (W p) ((S).plays (W p) la)) t +
      serviceCost c (W p) ((S).plays (W p) la) t ≤
    ENNReal.ofReal step + debit dep la c kn P t p := by
  have hj := div_nonneg (step_nonneg dep c u) (by norm_num : (0:ℝ) ≤ 3)
  have hq : 0 ≤ q := mul_nonneg c.missed.coe_nonneg (sub_pos.mpr hk.speedBound_lt_one).le
  have hp : P = M + step + q := by
    change M + stepPrice dep.rate u (EvalWeights.ofWeights c) / (1+1+1) + q = _
    norm_num
  rw [serviceCost_eq_mutes_add_skips]
  refine (add_le_add (rough_le dep la c hk t p)
    (add_le_add le_rfl (skipPrefix_le dep la c hk t p))).trans_eq ?_
  rw [debit,debit,hp,ENNReal.ofReal_add (add_nonneg c.missed.coe_nonneg hj) hq,
    ENNReal.ofReal_add c.missed.coe_nonneg hj,ENNReal.ofReal_coe_nnreal,add_mul,add_mul]
  ac_rfl

section Prediction

variable [Fintype H]
local notation "x" p:max i:max => commandState dep la c hk p i
local notation "mass" => commandMass dep kn
local notation "invR" => (R : ℝ≥0∞)⁻¹

/-- Count commanded mutes before late requests erase any positions.
The unit charge only counts slots. The commands still use all five weights. -/
def withheld (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  invR * ∑ i, ENNReal.ofReal (Gap.paid 1 (K p i t) (x p i))

/-- Each term is computed before the corresponding command. The
physical prefix selects which terms are scored, never the prediction. -/
def predicted (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  invR * ∑ i, ENNReal.ofReal (∑ k ∈ range (K p i t), commandPrediction dep la c hk i k p)

def predictionRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, predicted dep la c hk t p ∂unifiedMeasure

private theorem forecast_eq (p : UnifiedSpace H R) (i : Fin R) (n : ℕ) :
    CommandRisk.forecast mass (x p i) 1 n =
      ∑ k ∈ range n, commandPrediction dep la c hk i k p := by
  refine sum_congr rfl fun k _ => ?_
  let qk := CommandRisk.history mass (x p i) k
  change (1:ℝ) * qk.read ((x p i) k) = qk.read ((x p i) k)
  rw [one_mul]

/-- The prefix error for predicting commanded mutes does not grow
with the number of callbacks or the number of silent runs. -/
theorem prediction_prefix (t : Time) (p : UnifiedSpace H R) :
    let e := ENNReal.ofReal ((mass : ℝ) + 1)
    withheld dep la c hk t p ≤ predicted dep la c hk t p + e ∧
    predicted dep la c hk t p ≤ withheld dep la c hk t p + e := by
  have h (i : Fin R) := CommandRisk.bounds mass (x p i) zero_le_one (K p i t)
  have he : commandReserve (1:ℝ) mass = (mass : ℝ) + 1 := by
    change (↑(mass + 1 : ℕ) : ℝ) * 1 = _
    rw [Nat.cast_add,Nat.cast_one,mul_one]
  simp only [forecast_eq dep la c hk,he,mul_one,Set.mem_Icc] at h
  constructor
  · exact command_average_le (fun i => sub_le_iff_le_add'.mp (h i).2)
  · exact command_average_le (fun i =>
      sub_le_iff_le_add'.mp ((neg_sub _ _).symm.le.trans (neg_le.mp (h i).1)))

/-- The two bounded prefix errors disappear before any comparison
with the physical stream. -/
theorem withheld_rate :
    (longRun fun t => ∫⁻ p, withheld dep la c hk t p ∂unifiedMeasure) =
      predictionRate dep la c hk := by
  let e := ENNReal.ofReal ((mass : ℝ) + 1)
  exact le_antisymm
    (rate_le_of_prefix (e := e) ENNReal.ofReal_ne_top
      fun t p => (prediction_prefix dep la c hk t p).1)
    (rate_le_of_prefix (e := e) ENNReal.ofReal_ne_top
      fun t p => (prediction_prefix dep la c hk t p).2)

theorem mutes_eq_withheld (t : Time) (p : UnifiedSpace H R) :
    mutes dep la c kn t p =
      withheld dep la c hk t p + Callback.erasures dep la c hk t p := by
  simp only [mutes,withheld,Callback.erasures,
    World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),← mul_add,
    ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have hn (k : ℕ) : 0 ≤ Gap.charge 1 ((x p i) (k+1)) := by
    unfold Gap.charge
    split_ifs <;> norm_num
  rw [Gap.paid,ENNReal.ofReal_sum_of_nonneg (fun k _ => hn k),speakerSampleCount,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [commandState_played dep la c hk p i]
  simp only [Callback.erased,Gap.charge,timelyState,Gap.previous]
  by_cases hx : (x p i) (k+1) = true <;>
    by_cases hy : callbackClosed ((W p).speaker i) k = true <;> simp [hx,hy]

/-- The two-state predictor misses only the device erasures in the
long-run rate, even when its one-step errors are correlated with them. -/
theorem muteRate_bounds (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    muteRate dep la c kn ∈ Set.Icc (predictionRate dep la c hk)
      (predictionRate dep la c hk + ENNReal.ofReal (Callback.erasureLimit dep a)) := by
  let e := ENNReal.ofReal ((mass : ℝ) + 1)
  constructor
  · refine rate_le_of_prefix (e := e) ENNReal.ofReal_ne_top fun t p => ?_
    rw [mutes_eq_withheld dep la c hk t p]
    exact (prediction_prefix dep la c hk t p).2.trans (add_le_add (le_add_right le_rfl) le_rfl)
  have h := rate_le_of_prefix (f := mutes dep la c kn)
    (g := fun t p => predicted dep la c hk t p + Callback.erasures dep la c hk t p)
    (e := e) ENNReal.ofReal_ne_top (fun t p => by
      rw [mutes_eq_withheld dep la c hk t p,add_right_comm _ (Callback.erasures dep la c hk t p)]
      exact add_le_add (prediction_prefix dep la c hk t p).1 le_rfl)
  simp only [lintegral_add_right _ (Callback.measurable_erasures dep la c hk _)] at h
  exact h.trans ((longRun_add_le _ _).trans (add_le_add le_rfl
    (Callback.erasure_rate dep la c hk ha hR)))

end Prediction

end Unisono.Solutions.Tight.Bellman.Restart
