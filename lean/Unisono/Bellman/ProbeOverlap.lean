-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeNoise

/-!
# Overlapping intervals of clock probes

A failed interval contains n consecutive attempt slots. Group possible
starts and use only slots common to the group. With a affected slots
in the entire history, two groups that each see t hits share at least
2t-a of them. This limits the number of groups that can incur each
increment of the private packet tail. When a single quiet slot suffices,
we can also scan the full intervals and account for the overlap one
slot at a time. Neither method assumes independence between intervals
or queue occupancies.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

/-- Common slots of the windows beginning at indices from i(b+1)
through i(b+1)+b. A final partial group can use the same length. -/
def commonSlots (w b i : ℕ) : Finset ℕ :=
  let x := i*(b+1) + b
  Ico x (x+w)

private theorem common_card (w b i : ℕ) : (commonSlots w b i).card = w := by
  unfold commonSlots
  rw [Nat.card_Ico,Nat.add_sub_cancel_left]

private theorem common_subset {n S j b : ℕ} (hb : b ≤ n) (hj : j+n ≤ S) :
    ∃ i ∈ range (startGroups S n b), commonSlots (n-b) b i ⊆ Ico j (j+n) := by
  let i := j/(b+1)
  have hi : i*(b+1) ≤ j := Nat.div_mul_le_self ..
  have hu : j ≤ i*(b+1) + b := by
    have he := Nat.mod_add_div j (b+1)
    rw [Nat.mul_comm] at he
    have hm : j % (b+1) < b+1 := Nat.mod_lt _ (Nat.succ_pos b)
    unfold i
    omega
  refine ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : j ≤ S-n))),?_⟩
  intro l hl
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hl
  exact mem_Ico.mpr ⟨hu.trans h₁,by omega⟩

private theorem common_distance {w b a t i j : ℕ} {A : Finset ℕ} (ha : A.card ≤ a)
    (ht : a < t+t) (hi : t ≤ (commonSlots w b i ∩ A).card)
    (hj : t ≤ (commonSlots w b j ∩ A).card) :
    j-i ≤ (w+a-(t+t))/(b+1) := by
  let X := commonSlots w b i ∩ A
  let Y := commonSlots w b j ∩ A
  have hu : (X ∪ Y).card ≤ a :=
    (card_le_card (union_subset (inter_subset_right ..) (inter_subset_right ..))).trans ha
  have hd : X ∩ Y ⊆ Ico (j*(b+1)+b) (i*(b+1)+b+w) := by
    intro l hl
    obtain ⟨hl₁,hl₂⟩ := mem_inter.mp hl
    exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_inter.mp hl₂).1).1,(mem_Ico.mp (mem_inter.mp hl₁).1).2⟩
  have he := card_le_card hd
  rw [Nat.card_Ico] at he
  have h := card_union_add_card_inter X Y
  change t ≤ X.card at hi
  change t ≤ Y.card at hj
  rw [Nat.le_div_iff_mul_le (by omega : 0 < b+1),Nat.sub_mul]
  omega

/-- A large number of hits in one group restricts the locations of
all other groups with the same number of hits or more. -/
theorem crowdedGroups_bound (g w b a t : ℕ) (A : Finset ℕ) (ha : A.card ≤ a) :
    ((range g).filter fun i => t ≤ (commonSlots w b i ∩ A).card).card ≤
      crowdedGroups g w b a t := by
  let F := (range g).filter fun i => t ≤ (commonSlots w b i ∩ A).card
  have h : F.card ≤ g := (card_le_card (filter_subset ..)).trans (card_range _).le
  unfold crowdedGroups
  split
  · next ht =>
    refine le_min h ?_
    rcases F.eq_empty_or_nonempty with he|hn
    · change F.card ≤ _
      rw [he,card_empty]
      exact Nat.zero_le _
    let i := F.min' hn
    have hf : F ⊆ Ico i (i + ((w+a-(t+t))/(b+1)+1)) := by
      intro j hj
      have h₁ : i ≤ j := min'_le F j hj
      have h₂ := common_distance ha ht (mem_filter.mp (F.min'_mem hn)).2 (mem_filter.mp hj).2
      change j-i ≤ (w+a-(t+t))/(b+1) at h₂
      exact mem_Ico.mpr ⟨h₁,by omega⟩
    exact (card_le_card hf).trans (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])
  exact h

private theorem layerPrice_sum (g : ℕ) (load count : ℕ → ℕ) (f : ℕ → ℝ)
    (hc : ∀ t, ((range g).filter fun i => t ≤ load i).card ≤ count t)
    (hf : Monotone f) (hn : 0 ≤ f 0) (a : ℕ) :
    ∑ i ∈ range g, f (min (load i) a) ≤ layerPrice count f a := by
  induction a with
  | zero =>
    have h : g ≤ count 0 := by
      simpa only [Nat.zero_le,filter_true,card_range] using hc 0
    simp only [Nat.min_zero,sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hn
  | succ t ih =>
    have split_tail (i : ℕ) : f (min (load i) (t+1)) =
        f (min (load i) t) + if t+1 ≤ load i then f (t+1) - f t else 0 := by
      split
      · next h =>
        rw [min_eq_right h,min_eq_right (Nat.le_of_succ_le h),add_sub_cancel]
      next h =>
        have h' := Nat.le_of_not_lt h
        rw [min_eq_left h',min_eq_left (h'.trans (Nat.le_succ _)),add_zero]
    simp_rw [split_tail]
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    exact add_le_add ih (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc _))
      (sub_nonneg.mpr (hf (Nat.le_succ t))))

private theorem layerPrice_last (g w b a : ℕ) (hg : 0 < g) {f : ℕ → ℝ}
    (hf : Monotone f) (hn : 0 ≤ f 0) (s : ℕ) :
    f s ≤ layerPrice (crowdedGroups g w b a) f s := by
  have one (t) : 1 ≤ (crowdedGroups g w b a t : ℝ) := by
    have h : 1 ≤ crowdedGroups g w b a t := by
      unfold crowdedGroups
      split
      · exact le_min hg (Nat.succ_pos _)
      exact hg
    exact_mod_cast h
  induction s with
  | zero => exact le_mul_of_one_le_left hn (one 0)
  | succ t ih =>
    have h := le_mul_of_one_le_left (sub_nonneg.mpr (hf (Nat.le_succ t))) (one (t+1))
    exact (show f (t+1) ≤ f t + (f (t+1) - f t) by rw [add_sub_cancel]).trans (add_le_add ih h)

private theorem tail_nonneg (z : MarkBudget ℝ) (k n : ℕ) :
    0 ≤ quietTail (trialRisk z) n k :=
  quietTail_nonneg { z with maxQuiet := k } n

private theorem tail_mono (z : MarkBudget ℝ) (w k : ℕ) :
    Monotone fun t => quietTail (trialRisk z) (w-t) k :=
  fun _ _ h => quietTail_antitone z k (Nat.sub_le_sub_left h _)

private theorem overlap_last (z : MarkBudget ℝ) (S n a k t : ℕ) :
    min 1 (quietTail (trialRisk z) (n - min t n - a) k) ≤ overlapRisk S n (trialRisk z) a k t :=
  min_le_min le_rfl (layerPrice_last _ _ _ _ (Nat.succ_pos _)
    (tail_mono z (n - min t n) k) (tail_nonneg _ _ _) _)

private theorem scan_last (z : MarkBudget ℝ) (S n a : ℕ) :
    min 1 (quietTail (trialRisk z) (n-a) 0) ≤ scanRisk S n (trialRisk z) a := by
  let q := trialRisk z
  let t := fun j => quietTail q (n-j) 0
  have hl := layerPrice_last (S-n+1) n 0 a (Nat.succ_pos _)
    (tail_mono z n 0) (tail_nonneg z 0 n) a
  change min 1 (t a) ≤ min 1 ((1-q) * layerPrice (crowdedGroups (S-n+1) n 0 a) t a + q * t a)
  exact min_le_min le_rfl ((show t a = (1-q) * t a + q * t a by ring).le.trans
    (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (trial_mem z).2)) le_rfl))

variable [pop : WorldPrior ℝ]

theorem intervalRisk_nonneg (slots n : ℕ) (z : ℝ) (a k : ℕ) (mac : Option ℝ) (trim : Option ℕ) :
    0 ≤ intervalRisk slots n z a k mac trim := by
  have h : 0 ≤ selectedRisk slots z (n-a) k mac :=
    le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg (.screen z mac) k _))
  cases trim with
  | none => exact h
  | some t =>
    have hg := (le_min zero_le_one (tail_nonneg _ _ _)).trans
      (overlap_last (.screen z mac) slots n a k t)
    have hs := (le_min zero_le_one (tail_nonneg _ _ _)).trans
      (scan_last (.screen z mac) slots n a)
    unfold intervalRisk
    dsimp only
    split
    · exact le_min h (le_min hg hs)
    exact le_min h hg

omit pop in
private theorem overlap_sum (z : MarkBudget ℝ) (g w b a k : ℕ)
    (A : Finset ℕ) (ha : A.card ≤ a) :
    ∑ i ∈ range g, quietTail (trialRisk z) (commonSlots w b i \ A).card k ≤
      layerPrice (crowdedGroups g w b a) (fun t => quietTail (trialRisk z) (w-t) k) a := by
  let load (i : ℕ) := (commonSlots w b i ∩ A).card
  refine le_trans ?_ (layerPrice_sum g load (crowdedGroups g w b a) _
    (fun t => crowdedGroups_bound g w b a t A ha) (tail_mono z w k) (tail_nonneg _ _ _) a)
  refine sum_le_sum fun i _ => ?_
  have hi : load i ≤ a := (card_le_card (inter_subset_right ..)).trans ha
  have eq : (commonSlots w b i \ A).card + load i = w :=
    (card_sdiff_add_card_inter _ _).trans (common_card ..)
  rw [min_eq_left hi,← Nat.eq_sub_of_add_eq eq]

variable {H : Type} {R : ℕ} [DecidableEq H] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
  (hk : TightKnobsValid kn) (r : Fin R) (frame : ℕ) (x L : ℝ)
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)

/-- At least one complete interval has too few non-extreme attempts
after excluding all affected slots. A is fixed before reading any
private packet draw. -/
def scarceIn (z : MarkBudget ℝ) (S n k : ℕ) (A : Finset ℕ) (p : U) : Prop :=
  ∃ j ∈ range S, j+n ≤ S ∧
    (quietIn dep la c kn p r frame x L z (Ico j (j+n) \ A)).card ≤ k

variable [Fintype H] (z : MarkBudget ℝ) (B : Set (UnifiedSpace H R))

theorem scarceIn_meas (S n k : ℕ) (A : Finset ℕ) :
    MeasurableSet {p | scarceIn dep la c kn r frame x L z S n k A p} := by
  simp only [scarceIn,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun _ => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_le (measurable_quietIn dep la c kn r frame x L z _) measurable_const))

variable (hb : MeasurableSet B)
  (hp : ∀ (p p' : UnifiedSpace H R) (i j : H) (Q : ℕ), p.1 = p'.1 →
    (∀ v, ¬isLinkPktCoordGe i j Q v → p.2 v = p'.2 v) → p ∈ B → p' ∈ B)
  (hl : (tightParamsOfDeployment dep la c kn).tick ≤ L)

include hk hb hp hl in
/-- Cover the full windows by any collection of contained subintervals.
The bound on private marks uses only disjointness inside each test. -/
private theorem cover_bound (hz : 0 ≤ z.limit) (S n k : ℕ) (A : Finset ℕ)
    (g : ℕ) (sets : ℕ → Finset ℕ) {q : ℝ}
    (hsub : ∀ j ∈ range S, j+n ≤ S → ∃ i ∈ range g, sets i ⊆ Ico j (j+n))
    (hq : ∑ i ∈ range g, quietTail (trialRisk z) (sets i \ A).card k ≤ q) :
    μ (B ∩ {p | scarceIn dep la c kn r frame x L z S n k A p}) ≤
      μ B * ENNReal.ofReal (min 1 q) := by
  let F (i : ℕ) := B ∩ {p | (quietIn dep la c kn p r frame x L z (sets i \ A)).card ≤ k}
  let cost (i : ℕ) := quietTail (trialRisk z) (sets i \ A).card k
  rw [ENNReal.ofReal_min,ENNReal.ofReal_one,mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min (measure_mono Set.inter_subset_left) ?_
  calc
    _ ≤ μ (⋃ i ∈ range g, F i) := by
      apply measure_mono
      rintro p ⟨h,j,hj,hw,hk'⟩
      obtain ⟨i,hi,hs⟩ := hsub j hj hw
      have sub : quietIn dep la c kn p r frame x L z (sets i \ A) ⊆
          quietIn dep la c kn p r frame x L z (Ico j (j+n) \ A) := by
        intro u hu
        obtain ⟨hslot,hquiet⟩ := mem_filter.mp hu
        obtain ⟨hu₁,hu₂⟩ := mem_sdiff.mp hslot
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs hu₁,hu₂⟩,hquiet⟩
      exact Set.mem_iUnion₂.mpr ⟨i,hi,h,(card_le_card sub).trans hk'⟩
    _ ≤ ∑ i ∈ range g, μ (F i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range g, μ B * ENNReal.ofReal (cost i) :=
      sum_le_sum fun i _ => quietIn_bound dep la c kn hk r frame x L z B hb hp hl hz _ k
    _ ≤ _ := by
      rw [← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => tail_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hq) zero_le

include hk hb hp hl in
private theorem simple_bound {S n k a : ℕ} (A : Finset ℕ)
    (ha : min n A.card ≤ a) (hz : 0 ≤ z.limit) :
    μ (B ∩ {p | scarceIn dep la c kn r frame x L z S n k A p}) ≤
      μ B * ENNReal.ofReal (min 1 (S * quietTail (trialRisk z) (n-a) k)) := by
  refine cover_bound dep la c kn hk r frame x L z B hb hp hl hz S n k A S
    (fun j => Ico j (j+n)) (fun j hj _ => ⟨j,hj,Subset.rfl⟩) ?_
  calc
    _ ≤ ∑ _j ∈ range S, quietTail (trialRisk z) (n-a) k := by
      refine sum_le_sum fun j _ => quietTail_antitone z k ?_
      have he := card_sdiff_add_card_inter (Ico j (j+n)) A
      rw [Nat.card_Ico,Nat.add_sub_cancel_left] at he
      have ht := card_le_card (show Ico j (j+n) ∩ A ⊆ A from inter_subset_right ..)
      omega
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

include hk hb hp hl in
private theorem grouped_bound {S n k a : ℕ} (A : Finset ℕ) (t : ℕ)
    (ha : min n A.card ≤ a) (hz : 0 ≤ z.limit) :
    μ (B ∩ {p | scarceIn dep la c kn r frame x L z S n k A p}) ≤
      μ B * ENNReal.ofReal (overlapRisk S n (trialRisk z) a k t) := by
  by_cases h : A.card ≤ a
  · let b := min t n
    let g := startGroups S n b
    exact cover_bound dep la c kn hk r frame x L z B hb hp hl hz S n k A g
      (commonSlots (n-b) b) (fun _ _ hj => common_subset (min_le_right ..) hj)
      (overlap_sum z g (n-b) b a k A h)
  have hw : n - min t n - a = 0 := by omega
  have one := overlap_last z S n a k t
  rw [hw,quietTail,ite_eq_left (Nat.zero_le k),show (s1 : ℝ) = 1 from rfl,min_self] at one
  exact (measure_mono Set.inter_subset_left).trans
    (le_mul_of_one_le_right zero_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal one))

section Scan

variable (A : Finset ℕ) (n : ℕ)

/-- Before advancing the right endpoint i+n, one of the starts
strictly before i has already failed, or start j ≥ i has no quiet
slot yet. Taking j = i includes every complete window through i. -/
private def scanEvent (i j : ℕ) (p : U) : Prop :=
  (∃ l < i, (quietIn dep la c kn p r frame x L z (Ico l (l+n) \ A)).card ≤ 0) ∨
    (quietIn dep la c kn p r frame x L z (Ico j (i+n) \ A)).card ≤ 0

local notation "E" => scanEvent dep la c kn r frame x L z A n
private def scanSet (i j : ℕ) : Set U := B ∩ {p | E i j p}
local notation "F" => scanSet dep la c kn r frame x L z B A n
local notation "q" => trialRisk z
local notation "T" i:max j:max => q ^ Finset.card (Ico j (i+n) \ A)

include hb in
private theorem scan_meas (i j : ℕ) : MeasurableSet (F i j) := by
  have h (s : Finset ℕ) := measurableSet_le
    (measurable_quietIn dep la c kn r frame x L z s)
    (measurable_const (a := (0 : ℕ)))
  simp only [scanSet,scanEvent,Set.ofPred_or,Set.ofPred_exists,Set.ofPred_and]
  exact hb.inter ((MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter (h _)).union (h _))

omit [Fintype H] in
private theorem scan_congr {i : ℕ} {p p' : U}
    (he : ∀ s : Finset ℕ, (∀ m ∈ s, m < i+n) →
      (quietIn dep la c kn p r frame x L z s).card =
        (quietIn dep la c kn p' r frame x L z s).card) (j : ℕ) :
    E i j p ↔ E i j p' := by
  have hs (l b : ℕ) (h : b ≤ i) :
      (quietIn dep la c kn p r frame x L z (Ico l (b+n) \ A)).card =
        (quietIn dep la c kn p' r frame x L z (Ico l (b+n) \ A)).card :=
    he _ fun _ hm => (mem_Ico.mp (mem_sdiff.mp hm).1).2.trans_le (Nat.add_le_add_right h _)
  unfold scanEvent
  refine or_congr (exists_congr fun l => and_congr_right fun hl => ?_) ?_
  · rw [hs l l hl.le]
  rw [hs j i le_rfl]

omit [Fintype H] in
private theorem scan_mono {i j : ℕ} (hj : i ≤ j) : F i i ⊆ F i j := by
  rintro p ⟨hb',h|h⟩
  · exact ⟨hb',.inl h⟩
  refine ⟨hb',.inr ((card_le_card ?_).trans h)⟩
  intro v hv
  obtain ⟨hm,hn⟩ := mem_filter.mp hv
  obtain ⟨hi,ha⟩ := mem_sdiff.mp hm
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hj.trans hl,hu⟩,ha⟩,hn⟩

omit [Fintype H] in
private theorem scan_next {i j : ℕ} {p : U}
    (h : p ∈ F (i+1) j) (hd : p ∉ F i i) :
    p ∈ F i j ∧
    (i+n ∈ Ico j (i+1+n) \ A → noisy dep la c kn p r frame (x+(i+n : ℕ)*L) L z) := by
  obtain ⟨hb',h|h⟩ := h
  · obtain ⟨l,hl,he⟩ := h
    exact (hd ⟨hb',if e : l = i then .inr (e ▸ he) else .inl ⟨l,by omega,he⟩⟩).elim
  constructor
  · refine ⟨hb',.inr ((card_le_card ?_).trans h)⟩
    intro v hv
    obtain ⟨hm,hn⟩ := mem_filter.mp hv
    obtain ⟨hi,ha⟩ := mem_sdiff.mp hm
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,ha⟩,hn⟩
  intro hm
  by_contra hno
  have hn : i+n ∈ quietIn dep la c kn p r frame x L z (Ico j (i+1+n) \ A) :=
    mem_filter.mpr ⟨hm,hno⟩
  exact (Nat.not_lt_of_le h) (card_pos.mpr ⟨_,hn⟩)

include hk hb hp hl in
private theorem scan_advance (hz : 0 ≤ z.limit) {i j : ℕ} (hj : i+1 ≤ j)
    (hN : i+n ∈ Ico j (i+1+n) \ A) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hpending : μ (F i j) ≤ μ B * ENNReal.ofReal v)
    (hdone : μ (F i i) ≤ μ B * ENNReal.ofReal w) :
    μ (F (i+1) j) ≤ μ B * ENNReal.ofReal (q * v + (1-q) * w) := by
  have hm := scan_meas dep la c kn r frame x L z B hb A n
  refine le_trans (measure_mono ?_) (advance_quiet_history dep la c kn hk r frame x L z
    (F i j) (i+n) (F i i) (hm i j) (hm i i)
    (scan_mono dep la c kn r frame x L z B A n (Nat.le_of_succ_le hj)) ?_
    hl hz hv hw hpending hdone)
  · intro p h
    by_cases hd : p ∈ F i i
    · exact .inl hd
    have h' := scan_next dep la c kn r frame x L z B A n h hd
    exact .inr ⟨⟨h'.1,hd⟩,h'.2 hN⟩
  intro p p' a b Q he hu hc h
  have hh := scan_congr dep la c kn r frame x L z A n (i := i) hc
  exact ⟨⟨hp p p' a b Q he hu h.1.1,(hh j).mp h.1.2⟩,
    fun hd => h.2 ⟨h.1.1,(hh i).mpr hd.2⟩⟩

include hk hb hp hl in
/-- Each slide contributes only 1-q times the completed window's
tail. A new slot outside the prefix or hit by a queue costs no
additional packet draw. -/
private theorem scan_induction (hz : 0 ≤ z.limit) (i j : ℕ) (hj : i ≤ j) :
    μ (F i j) ≤ μ B * ENNReal.ofReal
      ((1-q) * (∑ l ∈ range i, T l l) + T i j) := by
  induction i generalizing j with
  | zero =>
    rw [sum_range_zero,mul_zero,zero_add]
    have h := quietIn_bound dep la c kn hk r frame x L z B hb hp hl hz (Ico j (0+n) \ A) 0
    rw [quietTail_zero] at h
    refine le_trans (measure_mono ?_) h
    rintro p ⟨hp',h'|h'⟩
    · exact (Nat.not_lt_zero _ h'.choose_spec.1).elim
    exact ⟨hp',h'⟩
  | succ i ih =>
    have hq := trial_mem z
    have h₀ := sub_nonneg.mpr hq.2
    have ht (a b : ℕ) : 0 ≤ T a b := pow_nonneg hq.1 _
    let g := (1-q) * ∑ l ∈ range i, T l l
    have hg : 0 ≤ g := mul_nonneg h₀ (sum_nonneg fun _ _ => ht _ _)
    have hv := ih j (Nat.le_of_succ_le hj)
    rw [sum_range_succ,mul_add]
    by_cases hN : i+n ∈ Ico j (i+1+n) \ A
    · have he : Ico j (i+1+n) \ A = insert (i+n) (Ico j (i+n) \ A) := by
        simp only [mem_sdiff,mem_Ico] at hN
        ext m
        simp only [mem_sdiff,mem_insert,mem_Ico]
        by_cases hm : m = i+n
        · subst m; simp only [hN.1.1,hN.1.2,hN.2,not_false_eq_true,and_self,eq_self,true_or]
        simp only [hm,false_or,show m < i+1+n ↔ m < i+n by omega]
      have hn : i+n ∉ Ico j (i+n) \ A := fun h => (mem_Ico.mp (mem_sdiff.mp h).1).2.false
      refine (scan_advance dep la c kn hk r frame x L z B hb hp hl A n hz hj hN
        (add_nonneg hg (ht i j)) (add_nonneg hg (ht i i)) hv (ih i le_rfl)).trans_eq ?_
      rw [he,card_insert_of_notMem hn,pow_succ]
      unfold g
      congr 2
      ring
    have he : Ico j (i+1+n) \ A = Ico j (i+n) \ A := by
      ext m
      by_cases hm : m = i+n
      · subst m
        exact iff_of_false hN fun h => (mem_Ico.mp (mem_sdiff.mp h).1).2.false
      simp only [mem_sdiff,mem_Ico,show m < i+1+n ↔ m < i+n by omega]
    rw [he]
    refine le_trans (measure_mono ?_) (hv.trans (mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (add_le_add (le_add_of_nonneg_right
        (mul_nonneg h₀ (ht i i))) le_rfl)) zero_le))
    intro p h
    by_cases hd : p ∈ F i i
    · exact scan_mono dep la c kn r frame x L z B A n (Nat.le_of_succ_le hj) hd
    exact (scan_next dep la c kn r frame x L z B A n h hd).1

omit [Fintype H] support pop [DecidableEq H] in
private theorem scan_sum {a : ℕ} (ha : A.card ≤ a) (b : ℕ) :
    (1-q) * (∑ l ∈ range b, T l l) + T b b ≤
      (1-q) * layerPrice (crowdedGroups (b+1) n 0 a) (fun t => quietTail q (n-t) 0) a +
        q * quietTail q (n-a) 0 := by
  have hsum := overlap_sum z (b+1) n 0 a 0 A ha
  simp only [commonSlots,Nat.zero_add,Nat.add_zero,Nat.mul_one] at hsum
  have last : quietTail q (Ico b (b+n) \ A).card 0 ≤ quietTail q (n-a) 0 := by
    refine quietTail_antitone z 0 ?_
    have ht := (card_le_card (show Ico b (b+n) ∩ A ⊆ A from inter_subset_right ..)).trans ha
    have he := card_sdiff_add_card_inter (Ico b (b+n)) A
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at he
    omega
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr (trial_mem z).2))
    (mul_le_mul_of_nonneg_left last (trial_nonneg z)))
  simp only [sum_range_succ,quietTail_zero]
  exact le_of_eq (by ring)

include hk hb hp hl in
/-- Bound the probability of any full window with no quiet slot.
The hit set may cover the entire window. In that case the unit
price applies, including for a zero-length probe test. -/
theorem scan_bound {S a : ℕ} (ha : min n A.card ≤ a) (hz : 0 ≤ z.limit) :
    μ (B ∩ {p | scarceIn dep la c kn r frame x L z S n 0 A p}) ≤
      μ B * ENNReal.ofReal (scanRisk S n q a) := by
  by_cases h : A.card ≤ a
  · have hsum := scan_sum z A n h (S-n)
    change _ ≤ μ B * ENNReal.ofReal (min 1 ((1-q) *
      layerPrice (crowdedGroups (S-n+1) n 0 a) (fun t => quietTail q (n-t) 0) a +
      q * quietTail q (n-a) 0))
    rw [ENNReal.ofReal_min,ENNReal.ofReal_one,mul_min_of_nonneg _ _ zero_le,mul_one]
    refine le_min (measure_mono Set.inter_subset_left) ?_
    refine le_trans (measure_mono ?_) ((scan_induction dep la c kn hk r frame x L z B hb hp hl
      A n hz (S-n) (S-n) le_rfl).trans
        (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsum) zero_le))
    rintro p ⟨hb',i,_,hi,he⟩
    refine ⟨hb',?_⟩
    by_cases hm : i = S-n
    · exact .inr (hm ▸ he)
    exact .inl ⟨i,by omega,he⟩
  have one := scan_last z S n a
  rw [show n-a = 0 by omega,quietTail_zero,pow_zero,min_self] at one
  exact (measure_mono Set.inter_subset_left).trans
    (le_mul_of_one_le_right zero_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal one))

end Scan

include hk hb hp hl in
/-- The original price and the charge based on overlap both hold for
the same event on any fixed queue mask. A cap at n hits is sufficient.
No condition on private draws appears in the mask or in the choice of
the common intervals. -/
theorem scarceIn_bound {S n k a : ℕ} (A : Finset ℕ)
    (ha : min n A.card ≤ a) {y : ℝ} (hy : 0 ≤ y) (mac : Option ℝ) (trim : Option ℕ) :
    μ (B ∩ {p | scarceIn dep la c kn r frame x L (.screen y mac) S n k A p}) ≤
      μ B * ENNReal.ofReal (intervalRisk S n y a k mac trim) := by
  have h := simple_bound dep la c kn hk r frame x L (.screen y mac) B hb hp hl
    (S := S) (k := k) A ha hy
  cases trim with
  | none => exact h
  | some t =>
    let v := trialRisk (.screen y mac)
    let risk := overlapRisk S n v a k t
    change _ ≤ μ B * ENNReal.ofReal (min (selectedRisk S y (n-a) k mac)
      (if k = 0 then min risk (scanRisk S n v a) else risk))
    rw [ENNReal.ofReal_min,mul_min_of_nonneg _ _ zero_le]
    refine le_min h ?_
    have hg := grouped_bound dep la c kn hk r frame x L (.screen y mac) B hb hp hl A t ha hy
      (S := S) (k := k)
    split
    · next he =>
      subst k
      rw [ENNReal.ofReal_min,mul_min_of_nonneg _ _ zero_le]
      exact le_min hg (scan_bound dep la c kn hk r frame x L (.screen y mac) B hb hp hl A n ha hy)
    exact hg

end Unisono.Solutions.Tight.Bellman.ProbeGrid
