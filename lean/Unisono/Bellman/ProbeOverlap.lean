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

theorem layerPrice_sum (g : ℕ) (load count : ℕ → ℕ) (f : ℕ → ℝ)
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

/-- Sum the individual prices, removing each adjacent intersection
once. A run of consecutive failed tests then costs one. Multiple
separate runs can still cost more than one. -/
private def scanCharge (W : ℕ → Finset ℕ) (b : ℕ) (f : Finset ℕ → ℝ) :=
  (∑ j ∈ range b, (f (W j) - f (W j ∪ W (j+1)))) + f (W b)

/-- The slots below N remain to be exposed. K records the later slots
forced to be quiet in this branch of the probability calculation. -/
private def scanTail (q : ℝ) (N : ℕ) (K s : Finset ℕ) :=
  if Disjoint s K then q ^ (s ∩ range N).card else 0

omit pop in
private theorem scanTail_anti {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) (K : Finset ℕ) :
    Antitone (scanTail q N K) := by
  intro s t h
  unfold scanTail
  by_cases ht : Disjoint t K
  · rw [ite_eq_left ht,ite_eq_left (Finset.disjoint_of_subset_left h ht)]
    exact pow_le_pow_of_le_one hq.1 hq.2 (card_le_card (inter_subset_inter_right h))
  rw [ite_eq_right ht]
  split
  · exact pow_nonneg hq.1 _
  exact le_rfl

omit pop in
private theorem scanCharge_ge (W : ℕ → Finset ℕ) {f : Finset ℕ → ℝ} (hf : Antitone f)
    {i b : ℕ} (hi : i ≤ b) : f (W i) ≤ scanCharge W b f := by
  unfold scanCharge
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero hi,sum_range_zero,zero_add]
  | succ b ih =>
    rcases hi.eq_or_lt with h|h
    · rw [h]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ =>
        sub_nonneg.mpr (hf subset_union_left))
    rw [sum_range_succ]
    have ht : f (W b ∪ W (b+1)) ≤ f (W (b+1)) := hf subset_union_right
    linarith only [ht,ih (Nat.le_of_lt_succ h)]

omit pop in
private theorem scanTail_step (q : ℝ) (N : ℕ) (K s : Finset ℕ) :
    scanTail q (N+1) K s = q * scanTail q N K s +
      (1-q) * scanTail q N (insert N K) s := by
  unfold scanTail
  rw [range_add_one]
  by_cases h : N ∈ s
  · have hn : N ∉ s ∩ range N := fun hm => (mem_range.mp (mem_inter.mp hm).2).false
    rw [inter_insert_of_mem h,card_insert_of_notMem hn,pow_succ,
      ite_eq_right (show ¬ Disjoint s (insert N K) from fun hh => (disjoint_insert_right.mp hh).1 h)]
    split <;> ring
  simp only [inter_insert_of_notMem h,disjoint_insert_right,and_iff_right h]
  ring

omit pop in
private theorem scanCharge_step (W : ℕ → Finset ℕ) (b : ℕ) (q : ℝ) (N : ℕ) (K : Finset ℕ) :
    scanCharge W b (scanTail q (N+1) K) = q * scanCharge W b (scanTail q N K) +
      (1-q) * scanCharge W b (scanTail q N (insert N K)) := by
  unfold scanCharge
  simp only [scanTail_step q N,add_sub_add_comm,← mul_sub,sum_add_distrib,← mul_sum]
  ring

variable (W : ℕ → Finset ℕ) (b : ℕ)

private def scanSet (N : ℕ) (K : Finset ℕ) : Set U :=
  B ∩ {p | ∃ j ∈ range (b+1), Disjoint (W j) K ∧
    (quietIn dep la c kn p r frame x L z (W j ∩ range N)).card ≤ 0}

local notation "F" => scanSet dep la c kn r frame x L z B W b
local notation "q" => trialRisk z

include hb in
private theorem scan_meas (N : ℕ) (K : Finset ℕ) : MeasurableSet (F N K) := by
  simp only [scanSet,Set.ofPred_exists,Set.ofPred_and]
  exact hb.inter (.iUnion fun _ => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_le (measurable_quietIn dep la c kn r frame x L z _) measurable_const)))

omit [Fintype H] in
private theorem scan_next (N : ℕ) (K : Finset ℕ) :
    F (N+1) K ⊆ F N (insert N K) ∪ ((F N K \ F N (insert N K)) ∩
      {p | noisy dep la c kn p r frame (x+N*L) L z}) := by
  rintro p ⟨hp',j,hj,hd,h⟩
  by_cases done : p ∈ F N (insert N K)
  · exact .inl done
  have h' : (quietIn dep la c kn p r frame x L z (W j ∩ range N)).card ≤ 0 := by
    refine le_trans (card_le_card ?_) h
    intro i hi
    obtain ⟨hu,hn⟩ := mem_filter.mp hi
    obtain ⟨hs,hl⟩ := mem_inter.mp hu
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hs,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hl))⟩,hn⟩
  refine .inr ⟨⟨⟨hp',j,hj,hd,h'⟩,done⟩,?_⟩
  have hN : N ∈ W j := by
    by_contra hm
    exact done ⟨hp',j,hj,disjoint_insert_right.mpr ⟨hm,hd⟩,h'⟩
  by_contra hn
  exact (Nat.not_lt_of_le h) (card_pos.mpr ⟨N,mem_filter.mpr
    ⟨mem_inter.mpr ⟨hN,mem_range.mpr (Nat.lt_succ_self _)⟩,hn⟩⟩)

include hk hb hp hl in
/-- Expose slots in time order, even when the order of the tests
differs. On each branch the event if slot N is quiet is contained in
the event if it is noisy. Only their difference needs a private draw. -/
private theorem scan_induction (hz : 0 ≤ z.limit) (N : ℕ) (K : Finset ℕ) :
    μ (F N K) ≤ μ B * ENNReal.ofReal (scanCharge W b (scanTail q N K)) := by
  induction N generalizing K with
  | zero =>
    rcases (F 0 K).eq_empty_or_nonempty with h|⟨_,_,j,hj,hd,_⟩
    · rw [h,measure_empty]; exact zero_le
    have ht := scanCharge_ge W (scanTail_anti (trial_mem z) 0 K)
      (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [scanTail,ite_eq_left hd,range_zero,inter_empty,card_empty,pow_zero] at ht
    exact (measure_mono Set.inter_subset_left).trans (le_mul_of_one_le_right zero_le
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ht))
  | succ N ih =>
    have hn (A) : 0 ≤ scanCharge W b (scanTail q N A) := by
      refine le_trans ?_ (scanCharge_ge W (scanTail_anti (trial_mem z) N A) (le_refl b))
      unfold scanTail
      split
      · exact pow_nonneg (trial_nonneg z) _
      exact le_rfl
    have hsub : F N (insert N K) ⊆ F N K := by
      rintro p ⟨h,j,hj,hd,hq⟩
      exact ⟨h,j,hj,(disjoint_insert_right.mp hd).2,hq⟩
    have hm := scan_meas dep la c kn r frame x L z B hb W b N
    rw [scanCharge_step]
    refine le_trans (measure_mono (scan_next dep la c kn r frame x L z B W b N K))
      (advance_quiet_history dep la c kn hk r frame x L z (F N K) N (F N (insert N K))
        (hm _) (hm _) hsub ?_ hl hz (hn K) (hn _) (ih K) (ih _))
    rintro p p' i j Q he hu hc ⟨⟨h,l,hl',hd,hq⟩,hn'⟩
    have eq (s : Finset ℕ) := hc (s ∩ range N) fun _ hi => mem_range.mp (mem_inter.mp hi).2
    rw [eq] at hq
    refine ⟨⟨hp p p' i j Q he hu h,l,hl',hd,hq⟩,?_⟩
    rintro ⟨_,l',hl'',hd',hq'⟩
    rw [← eq] at hq'
    exact hn' ⟨h,l',hl'',hd',hq'⟩

omit pop in
private theorem scan_sum {N n a : ℕ} (count : ℕ → ℕ)
    (hN : ∀ j ∈ range (b+1), W j ⊆ range N)
    (hs : ∀ j < b, ∃ u, W (j+1) ⊆ insert u (W j)) (hlast : n-a ≤ (W b).card)
    (hsum : ∑ j ∈ range (b+1), quietTail q (W j).card 0 ≤
      layerPrice count (fun t => quietTail q (n-t) 0) a) :
    scanCharge W b (scanTail q N ∅) ≤
      (1-q) * layerPrice count (fun t => quietTail q (n-t) 0) a + q * quietTail q (n-a) 0 := by
  have hq := trial_mem z
  have ht (s : Finset ℕ) (h : s ⊆ range N) : scanTail q N ∅ s = q ^ s.card := by
    rw [scanTail,ite_eq_left (disjoint_empty_right _),inter_eq_left.mpr h]
  have last := pow_le_pow_of_le_one hq.1 hq.2 hlast
  simp only [quietTail_zero] at hsum ⊢
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq.2))
    (mul_le_mul_of_nonneg_left last hq.1))
  rw [scanCharge,ht _ (hN b (mem_range.mpr b.lt_succ_self)),sum_range_succ,mul_add,
    add_assoc _ ((1-q)*_),show (1-q)*q^(W b).card + q*q^(W b).card =
      q^(W b).card by ring,mul_sum]
  refine add_le_add (sum_le_sum fun j hj => ?_) le_rfl
  have hj' := mem_range.mp hj
  obtain ⟨u,hu⟩ := hs j hj'
  have h : W j ∪ W (j+1) ⊆ insert u (W j) := union_subset (subset_insert ..) hu
  have hc := pow_le_pow_of_le_one hq.1 hq.2 ((card_le_card h).trans (card_insert_le ..))
  rw [ht _ (hN j (mem_range.mpr (by omega))),
    ht _ (union_subset (hN j (mem_range.mpr (by omega))) (hN (j+1) (mem_range.mpr (by omega))))]
  rw [pow_succ] at hc
  linarith only [hc]

include hk hb hp hl in
/-- A scan may reorder or reuse slots. Only the sets of distinct
clear trials within each window enter the tail. Neighboring sets
add at most one trial, including across the shift in header history. -/
theorem scanWindows_bound (hz : 0 ≤ z.limit) {n a : ℕ} (count : ℕ → ℕ)
    (hs : ∀ j < b, ∃ u, W (j+1) ⊆ insert u (W j)) (hlast : n-a ≤ (W b).card)
    (hsum : ∑ j ∈ range (b+1), quietTail q (W j).card 0 ≤
      layerPrice count (fun t => quietTail q (n-t) 0) a) :
    μ (B ∩ {p | ∃ j ∈ range (b+1), (quietIn dep la c kn p r frame x L z (W j)).card ≤ 0}) ≤
      μ B * ENNReal.ofReal (scanPrice count q n a) := by
  let slots := (range (b+1)).biUnion W
  let N := slots.sup id + 1
  have hN : ∀ j ∈ range (b+1), W j ⊆ range N := by
    intro j hj i hi
    have hm : i ∈ slots := mem_biUnion.mpr ⟨j,hj,hi⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  change _ ≤ μ B * ENNReal.ofReal (min 1 ((1-q) *
    layerPrice count (fun t => quietTail q (n-t) 0) a + q * quietTail q (n-a) 0))
  rw [ENNReal.ofReal_min,ENNReal.ofReal_one,mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min (measure_mono Set.inter_subset_left) ?_
  refine le_trans (measure_mono ?_) ((scan_induction dep la c kn hk r frame x L z B hb hp hl
    W b hz N ∅).trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (scan_sum z W b count hN hs hlast hsum)) zero_le))
  rintro p ⟨h,j,hj,he⟩
  exact ⟨h,j,hj,disjoint_empty_right _,by rwa [inter_eq_left.mpr (hN j hj)]⟩

variable (A : Finset ℕ) (n : ℕ)

include hk hb hp hl in
/-- Ordinary unshifted windows on a fixed set of queue hits. -/
theorem scan_bound {S a : ℕ} (ha : min n A.card ≤ a) (hz : 0 ≤ z.limit) :
    μ (B ∩ {p | scarceIn dep la c kn r frame x L z S n 0 A p}) ≤
      μ B * ENNReal.ofReal (scanRisk S n q a) := by
  by_cases h : A.card ≤ a
  · have hsum := overlap_sum z (S-n+1) n 0 a 0 A h
    simp only [commonSlots,Nat.zero_add,Nat.add_zero,Nat.mul_one] at hsum
    let slots j := Ico j (j+n) \ A
    refine le_trans (measure_mono ?_) (scanWindows_bound dep la c kn hk r frame x L z B hb hp hl
      slots (S-n) hz (n := n) (a := a) (crowdedGroups (S-n+1) n 0 a) ?_ ?_ hsum)
    · rintro p ⟨hb',j,_,hj,he⟩
      exact ⟨hb',j,mem_range.mpr (by omega),he⟩
    · intro j _
      refine ⟨j+n,?_⟩
      simp only [slots,Finset.subset_iff,mem_sdiff,mem_Ico,mem_insert]
      intro i hi
      by_cases he : i = j+n
      · exact .inl he
      exact .inr ⟨⟨by omega,by omega⟩,hi.2⟩
    have ht := card_le_card (show Ico (S-n) (S-n+n) ∩ A ⊆ A from inter_subset_right ..)
    have he := card_sdiff_add_card_inter (Ico (S-n) (S-n+n)) A
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at he
    unfold slots
    omega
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
