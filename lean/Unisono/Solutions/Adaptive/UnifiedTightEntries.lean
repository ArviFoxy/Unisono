-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedAlgKernel
public import Unisono.Spec.Models.UnifiedWorldKernelBridge

/-!
# Entry prices from pairs of adjacent late blocks

The sender can withhold part of the interruption allowance when the
reports certify that a late block follows another late block. The same
allowance enters the receiver charge in Bellman.Availability. No claim
about future receipt times is needed to compare the two prices.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight
open Finset Unisono.Spec Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

private theorem drop_le (xs : List ℕ) (i : ℕ) :
    (xs.drop i).foldr max 0 ≤ xs.foldr max 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact le_rfl
    | succ i => exact (ih i).trans (le_max_right _ _)

theorem entryCeiling_antitone (xs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    entryCeiling xs j ≤ entryCeiling xs i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [entryCeiling,← List.drop_drop]
  exact drop_le _ _

/-- The amount reserved at each deadline is the smallest antitone
majorant. A single long gap can split at a later deadline. -/
theorem entryCeiling_le_iff (xs : List ℕ) (i n : ℕ) :
    entryCeiling xs i ≤ n ↔ ∀ j ≥ i, xs.getD j 0 ≤ n := by
  unfold entryCeiling
  induction xs generalizing i with
  | nil => simp [List.getD_eq_getElem?_getD]
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [List.drop_zero,List.foldr_cons,max_le_iff,← List.drop_zero (l := xs),ih]
      constructor
      · rintro ⟨hx,hxs⟩ (_|j) _
        · exact hx
        · exact hxs j (Nat.zero_le _)
      · exact fun h => ⟨h 0 le_rfl,fun j _ => h (j+1) (Nat.zero_le _)⟩
    | succ i =>
      rw [List.drop_succ_cons,ih]
      constructor
      · rintro h (_|j) hj
        · exact False.elim (Nat.not_succ_le_zero _ hj)
        · exact h j (Nat.le_of_succ_le_succ hj)
      · exact fun h j hj => h (j+1) (Nat.succ_le_succ hj)

theorem reportPrefix_eq (counts : List ℕ) (j : ℕ) :
    (counts.take j).sum = ∑ i ∈ range j, counts.getD i 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.take_add_one,List.sum_append,ih,Finset.sum_range_succ]
    simp only [List.getD_eq_getElem?_getD]
    cases counts[j]? <;> simp

/-- Subtract only evidence that survives the monotonicity constraint.
Expired blocks can contribute misses but never create a new pair. -/
theorem linkedBlocks_le (g n : ℕ) (counts pairs : List ℕ) {j : ℕ} (hj : j ≤ max 1 g) :
    linkedBlocks n counts (entryCounts g n counts pairs) j ≤
      min (n - (counts.take (j+1)).sum) (pairs.drop (j+1)).sum := by
  let row := entryCounts g n counts pairs
  have h := (entryCeiling_le_iff row j _).mp le_rfl j le_rfl
  have he : row.getD j 0 = n - (counts.take (j+1)).sum - (pairs.drop (j+1)).sum := by
    simp only [row,entryCounts,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,
      Nat.lt_succ_of_le hj,Option.map_some,Option.getD_some]
  rw [he] at h
  change n - (counts.take (j+1)).sum - entryCeiling row j ≤ _
  omega

/-- An entry in a larger report can have extra evidence at the
same deadline. D bounds the number of extra pairs in each remaining
tail of the histogram, including the requested deadline j. -/
def PairEvidence (j D : ℕ) (a b : List ℕ) : Prop :=
  ∀ i ≥ j, (b.drop (i+1)).sum ∈ Set.Icc (a.drop (i+1)).sum ((a.drop (i+1)).sum + D)

namespace Receipts

private theorem bump (xs : List ℕ) (k j : ℕ) :
    ((xs.set k (xs.getD k 0 + 1)).drop j).sum =
      (xs.drop j).sum + if j ≤ k ∧ k < xs.length then 1 else 0 := by
  induction xs generalizing k j with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero =>
      cases j <;> simp [List.getD_eq_getElem?_getD]
      omega
    | succ k =>
      cases j with
      | zero =>
        have h := ih k 0
        simp only [List.drop_zero,Nat.zero_le,true_and] at h
        simp only [List.set_cons_succ,List.drop_zero,List.sum_cons,List.length_cons,
          Nat.zero_le,true_and,Nat.succ_lt_succ_iff,List.getD_cons_succ,h,add_assoc]
      | succ j =>
        simpa only [List.set_cons_succ,List.drop_succ_cons,List.length_cons,
          Nat.succ_lt_succ_iff,Nat.succ_le_succ_iff,List.getD_cons_succ] using ih k j

/-- Hypothetically restore any list of omitted pair buckets. Each
is the smaller delay bucket of the two neighboring source blocks.
This prices a correction to the reported counts only. No assumption
on the number, order or probability of those omissions is needed. -/
def restore (a : List ℕ) : List ℕ → List ℕ
  | [] => a
  | k :: ks =>
    let row := restore a ks
    row.set k (row.getD k 0 + 1)

theorem evidence (a ks : List ℕ) (j : ℕ) :
    PairEvidence j ks.length a (restore a ks) := by
  induction ks with
  | nil => intro i _; simp [restore]
  | cons k ks ih =>
    intro i hi
    have ⟨hl,hu⟩ := ih i hi
    rw [restore,bump,List.length_cons,Set.mem_Icc]
    split <;> omega

end Receipts

/-- A suffix maximum cannot amplify the effect of missing pairs.
In particular, the charge for a split at a later deadline is covered
by the same budget as the charge for the deadline being priced. -/
theorem linkedBlocks_change {j D : ℕ} {a b : List ℕ} (h : PairEvidence j D a b)
    (g n : ℕ) (counts : List ℕ) :
    let f := fun pairs => linkedBlocks n counts (entryCounts g n counts pairs) j
    f b ∈ Set.Icc (f a) (f a + D) := by
  let row := entryCounts g n counts
  have compare (i : ℕ) (hi : j ≤ i) :
      (row a).getD i 0 ∈ Set.Icc ((row b).getD i 0) ((row b).getD i 0 + D) := by
    have ⟨hl,hu⟩ := h i hi
    simp only [row,entryCounts,List.getD_eq_getElem?_getD,List.getElem?_map,
      Set.mem_Icc]
    by_cases hi' : i < max 1 g + 1
    · rw [List.getElem?_range hi']
      simp only [Option.map_some,Option.getD_some]
      omega
    rw [List.getElem?_eq_none (by simpa only [List.length_range] using le_of_not_gt hi')]
    simp
  have ub (xs : List ℕ) := (entryCeiling_le_iff xs j _).mp le_rfl
  have h₁ : entryCeiling (row b) j ≤ entryCeiling (row a) j :=
    (entryCeiling_le_iff ..).mpr fun i hi => (compare i hi).1.trans (ub _ i hi)
  have h₂ : entryCeiling (row a) j ≤ entryCeiling (row b) j + D :=
    (entryCeiling_le_iff ..).mpr fun i hi =>
      (compare i hi).2.trans (Nat.add_le_add_right (ub _ i hi) D)
  change n - (counts.take (j+1)).sum - entryCeiling (row b) j ∈
    Set.Icc (n - (counts.take (j+1)).sum - entryCeiling (row a) j)
      (n - (counts.take (j+1)).sum - entryCeiling (row a) j + D)
  constructor <;> omega

section
set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [DecidableEq H] [WorldPrior ℝ]
  (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ)

theorem linkedShare_nonneg (j : ℕ) : 0 ≤ linkedShare cfg p r st j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The model mass is left alone. The remainder of the empirical
risk after paying for pairs is the lesser of two decreasing counts. -/
theorem linkedShare_residual (j : ℕ) :
    let k := max 1 (forecastBlocks cfg p r st.total)
    let m := st.total - min st.total (∑ i ∈ range (j+1),st.counts.getD i 0)
    let u := entryCounts p.knobs.latGrid st.total st.counts st.neighbors.1
    (m : ℝ) / ((st.total + k : ℕ) : ℝ) - linkedShare cfg p r st j =
      ((min m (entryCeiling u j) : ℕ) : ℝ) / ((st.total + k : ℕ) : ℝ) := by
  intro k m u
  have he : m = st.total - (st.counts.take (j+1)).sum := by
    rw [reportPrefix_eq]
    unfold m
    omega
  change _ - ((st.total - (st.counts.take (j+1)).sum - entryCeiling u j : ℕ) : ℝ) /
    ((st.total + k : ℕ) : ℝ) = _
  rw [← he,← sub_div,← Nat.cast_sub (Nat.sub_le ..)]
  congr 2
  omega

/-- Fixed history, changing only which source neighbors were
recognized. Use the actual rounded report weight of this receiver. -/
theorem linkedShare_change {j D : ℕ} {pairs : List ℕ}
    (h : PairEvidence j D st.neighbors.1 pairs) :
    let f := linkedShare cfg p r st j
    let g := linkedShare cfg p r {st with neighbors := (pairs, none)} j
    let n := st.total + max 1 (forecastBlocks cfg p r st.total)
    g ∈ Set.Icc f (f + D / (n : ℝ)) := by
  have ⟨hl,hu⟩ := linkedBlocks_change h p.knobs.latGrid st.total st.counts
  let l := fun xs => linkedBlocks st.total st.counts
    (entryCounts p.knobs.latGrid st.total st.counts xs) j
  let den := ((st.total + max 1 (forecastBlocks cfg p r st.total) : ℕ) : ℝ)
  have hd : 0 ≤ den := Nat.cast_nonneg _
  change (l pairs : ℝ) / den ∈ Set.Icc ((l st.neighbors.1 : ℝ) / den)
    ((l st.neighbors.1 : ℝ) / den + D / den)
  rw [← add_div]
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) hd,
    div_le_div_of_nonneg_right (by rw [← Nat.cast_add]; exact Nat.cast_le.mpr hu) hd⟩

end

theorem entryShare_eq {b d q a : ℝ} (hd : 0 ≤ d) (hq : q ≤ 1) :
    entryShare b d q a = min ((1-q)*b) (entryMass q a * d) := by
  change min (max 0 (q-a)*d) ((1-q)*min b d) =
    min ((1-q)*b) (min (max 0 (q-a)) (1-q) * d)
  rw [min_mul_of_nonneg _ _ hd,mul_min_of_nonneg _ _ (sub_nonneg.mpr hq)]
  exact min_left_comm ..

/-- Additional evidence changes only the interruption component.
The cap by playable mass can only reduce the change. This also applies
to the service forecast when both estimates use the same model credit. -/
theorem entryShare_change {b d q a z e : ℝ} (hd : 0 ≤ d) (hz : z ∈ Set.Icc a (a+e)) :
    entryShare b d q a - entryShare b d q z ∈ Set.Icc (0 : ℝ) (d*e) := by
  have h := hz.1
  have he : 0 ≤ e := by linarith only [h,hz.2]
  change min (max 0 (q-a) * d) ((1-q)*min b d) -
    min (max 0 (q-z) * d) ((1-q)*min b d) ∈ _
  refine ⟨sub_nonneg.mpr (min_le_min (mul_le_mul_of_nonneg_right
    (max_le_max le_rfl (sub_le_sub le_rfl h)) hd) le_rfl),?_⟩
  have hmax : max 0 (q-a) ≤ max 0 (q-z) + e := by
    refine max_le (add_nonneg (le_max_left ..) he) ?_
    linarith only [hz.2,le_max_right (0 : ℝ) (q-z)]
  rw [sub_le_iff_le_add',← min_add_add_right]
  exact min_le_min (by simpa only [add_mul,mul_comm e d] using
    mul_le_mul_of_nonneg_right hmax hd) (le_add_of_nonneg_right (mul_nonneg hd he))

theorem entryFactor_real (b d q a : ℝ) :
    entryFactor b d q a = q*b + min (max 0 (q-a)*d) ((1-q)*min b d) := rfl

theorem entryFactor_bounds {b d q a : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : entryFactor b d q a ∈ Set.Icc (0 : ℝ) b := by
  rw [entryFactor_real]
  have hc := sub_nonneg.mpr hq.2
  refine ⟨add_nonneg (mul_nonneg hq.1 hb) (le_min (mul_nonneg (le_max_left ..) hd)
    (mul_nonneg hc (le_min hb hd))),?_⟩
  exact (add_le_add le_rfl ((min_le_right ..).trans
    (mul_le_mul_of_nonneg_left (min_le_left ..) hc))).trans (by
      change q*b + (1-q)*b ≤ b
      linarith)

theorem entryFactor_mono {b c d q x a z : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hx : q ≤ x) (hy : x ≤ 1) (ha : q-a ≤ x-z) :
    entryFactor b d q a ≤ entryFactor c d x z := by
  rw [entryFactor_real,entryFactor_real,add_min,add_min]
  have hh := mul_le_mul hx hbc hb (hq.trans hx)
  refine min_le_min (add_le_add hh (mul_le_mul_of_nonneg_right (max_le_max le_rfl ha) hd)) ?_
  calc
    _ ≤ x*b + (1-x)*min b d := by
      linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (min_le_left b d))]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hbc (hq.trans hx))
      (mul_le_mul_of_nonneg_left (min_le_min_right _ hbc) (sub_nonneg.mpr hy))

/-- Deadline risk and the possible entry mass incur the larger of
their two perturbations, in units of the joint miss and break price. -/
theorem entryFactor_sub_bound {b d q x a z e : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : b+d ≤ 1) (he : 0 ≤ e)
    (hq : q-x ≤ e) (ha : (q-a)-(x-z) ≤ e) :
    entryFactor b d q a - entryFactor b d x z ≤ e := by
  rw [entryFactor_real,entryFactor_real,sub_le_iff_le_add,add_min,add_min,add_min]
  have h₁ := mul_le_mul_of_nonneg_right hq hb
  have h₂ : max 0 (q-a) ≤ e + max 0 (x-z) :=
    max_le (add_nonneg he (le_max_left ..)) ((sub_le_iff_le_add.mp ha).trans
      (add_le_add le_rfl (le_max_right ..)))
  refine min_le_min ?_ ?_
  · linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hd,mul_le_mul_of_nonneg_left hs he]
  · have hm := le_min hb hd
    linarith only [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr (min_le_left b d)),
      mul_le_mul_of_nonneg_left hm he, mul_le_mul_of_nonneg_left
        (show b ≤ 1 by linarith only [hs,hd]) he]

end Unisono.Solutions.Tight
