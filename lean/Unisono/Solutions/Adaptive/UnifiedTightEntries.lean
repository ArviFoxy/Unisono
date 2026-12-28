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

end

theorem entryShare_eq {b d q a : ℝ} (hd : 0 ≤ d) (hq : q ≤ 1) :
    entryShare b d q a = min ((1-q)*b) (entryMass q a * d) := by
  change min (max 0 (q-a)*d) ((1-q)*min b d) =
    min ((1-q)*b) (min (max 0 (q-a)) (1-q) * d)
  rw [min_mul_of_nonneg _ _ hd,mul_min_of_nonneg _ _ (sub_nonneg.mpr hq)]
  exact min_left_comm ..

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
