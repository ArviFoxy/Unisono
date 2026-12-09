/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.ClockBlueRbs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Exact Grounded Graph-Laplacian Solver, Measured-RTT Weights, and 1-RTT Clock Bootstrap

Standalone, zero-measure-theory clock-estimation primitives over any `[Field K] [LinearOrder K]`
(identical on `ℚ` and `ℝ`), depending only on `Unisono.Solutions.Optimal.ClockBlueRbs`:

1. **Pivoted Gaussian elimination (`gaussSolve`, `gaussSolve_spec`, `gaussSolve_unique`).**
2. **Exact grounded Graph-Laplacian solver (`exactSolveGrounded`, `exactGraphBlue`):**
   zero-residual equivalence to `ClockBlueRbs` normal equations (`exactSolveGrounded_spec`,
   `exactGraphBlue_spec`, `exactGraphBlue_graph_spec`, `exactGraphBlue_eq_unique_graph`,
   `exactGraphBlue_dist_eq_zero`), scale invariance (`exactGraphBlue_scale_invariant`), and
   zero-residual perturbation/weight-mismatch bound (`exactGraphBlue_error_le`).
3. **Pure measured-RTT inverse-variance weights (`measuredEdgeWeight`):**
   `1 / (max rttFloor rtt)²`, positivity, symmetry, antitonicity, general-graph misspecified
   Graph-BLUE variance ratio bound (`linVariance_misspecified_le`,
   `linVariance_misspecified_le_sq`), `splitWeight` ratio
   (`measuredEdgeWeight_ratio_of_splitWeight`), and 3-node triangle bounds
   (`triangle_measuredEdgeWeight_var_le`, `triangle_measuredEdgeWeight_eq_blue`).
4. **Pure algebraic 1-RTT instant clock bootstrap (`EdgeObs`, `BootstrapEdgeEst`,
   `bootstrapEdgeEst`):** instant 1-RTT bootstrap (`slope = 0`) upgrading seamlessly to two-window
   frequency tracking, with exact error bounds for both branches (`bootstrap_offsetEst_error_le`,
   `bootstrap_offsetEst_error_le_zeroLag`, `bootstrap_offsetEst_error_le_linear`,
   `bootstrap_offsetEst_error_le_of_rateBounds`, `bootstrapEdgeEst_single_error_le`,
   `bootstrapEdgeEst_twoWindow_error_le`, `bootstrapEdgeEst_twoWindow_error_le_general`,
   `bootstrapEdgeEst_twoWindow_slope_error_le`).
5. **Computable `ℚ` kernel verification (`decide +kernel`).**
-/

@[expose] public section

namespace Unisono.Solutions.Optimal.ExactLaplacian

open Unisono.Spec Unisono.Solutions.Optimal.V2

/-! ## Section 1 — Computable Pivoted Gaussian Elimination -/

section GaussDefs

/-- Computable absolute value requiring only `[Neg K] [LinearOrder K] [Zero K]`. -/
def absK {K : Type} [Neg K] [LinearOrder K] [Zero K] (x : K) : K :=
  if x < 0 then -x else x

/-- Matrix-vector product `(A x) i = ∑ j, A i j * x j` on `Fin n`. -/
def matMulVec {n : ℕ} {K : Type} [CommRing K] (A : Fin n → Fin n → K) (x : Fin n → K) :
    Fin n → K :=
  fun i => ∑ j : Fin n, A i j * x j

/-- Swap entries `p` and `q` of a `Fin n`-indexed family. -/
def swapRows {n : ℕ} {α : Type*} (p q : Fin n) (f : Fin n → α) : Fin n → α :=
  fun i => if i = p then f q else if i = q then f p else f i

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K]

/-- Partial-pivoting row selector returning `p ≥ k` maximizing `absK (M p k)`. -/
def selectPivot (M : Fin n → Fin n → K) (k : Fin n) : Fin n :=
  (List.finRange n).foldl
    (fun best i => if k ≤ i ∧ absK (M best k) < absK (M i k) then i else best) k

/-- Eliminate column `k` below row `k` in `(M, rhs)`; no-op when `M k k = 0`. -/
def elimCol (k : Fin n) (M : Fin n → Fin n → K) (rhs : Fin n → K) :
    (Fin n → Fin n → K) × (Fin n → K) :=
  if M k k = 0 then (M, rhs)
  else (fun i j => if k < i then M i j - (M i k / M k k) * M k j else M i j,
        fun i => if k < i then rhs i - (M i k / M k k) * rhs k else rhs i)

/-- One forward-elimination step: select pivot, swap into row `k`, eliminate below. -/
def elimStep (k : Fin n) (M : Fin n → Fin n → K) (rhs : Fin n → K) :
    (Fin n → Fin n → K) × (Fin n → K) :=
  let p := selectPivot M k
  elimCol k (swapRows k p M) (swapRows k p rhs)

/-- Forward elimination of the first `m` columns `0, ..., m - 1`. -/
def fwdElimAux :
    ℕ → (Fin n → Fin n → K) → (Fin n → K) → (Fin n → Fin n → K) × (Fin n → K)
  | 0, M, rhs => (M, rhs)
  | m + 1, M, rhs =>
    let res := fwdElimAux m M rhs
    if h : m < n then elimStep ⟨m, h⟩ res.1 res.2 else res

/-- One back-substitution update at row `k`; sets `0` at `k` if `U k k = 0`. -/
def backSubStep (U : Fin n → Fin n → K) (c : Fin n → K) (k : Fin n) (x : Fin n → K) :
    Fin n → K :=
  fun i => if i = k then
    if U k k = 0 then 0 else (c k - ∑ j : Fin n, if k < j then U k j * x j else 0) / U k k
  else x i

/-- Back-substitution over rows `m - 1, ..., 0`. -/
def backSubAux (U : Fin n → Fin n → K) (c : Fin n → K) : ℕ → (Fin n → K) → (Fin n → K)
  | 0, x => x
  | m + 1, x =>
    if h : m < n then backSubAux U c m (backSubStep U c ⟨m, h⟩ x) else backSubAux U c m x

/-- Full back-substitution for an upper-triangular system `U x = c`. -/
def backSub (U : Fin n → Fin n → K) (c : Fin n → K) : Fin n → K :=
  backSubAux U c n (fun _ => 0)

/-- Total, computable Gaussian elimination with partial pivoting solving `A x = b`. -/
def gaussSolve (A : Fin n → Fin n → K) (b : Fin n → K) : Fin n → K :=
  let res := fwdElimAux n A b
  backSub res.1 res.2

end GaussDefs

section GaussProofs

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K]

private theorem selectPivot_foldl_inv (M : Fin n → Fin n → K) (k : Fin n) (l : List (Fin n))
    (init : Fin n) (hinit : k ≤ init) :
    let res := l.foldl
      (fun best i => if k ≤ i ∧ absK (M best k) < absK (M i k) then i else best) init
    k ≤ res ∧ absK (M init k) ≤ absK (M res k)
      ∧ ∀ i ∈ l, k ≤ i → absK (M i k) ≤ absK (M res k) := by
  induction l generalizing init with
  | nil => exact ⟨hinit, le_rfl, fun _ hi => nomatch hi⟩
  | cons a tl ih =>
    simp only [List.foldl_cons]
    let init' : Fin n := if k ≤ a ∧ absK (M init k) < absK (M a k) then a else init
    have hinit' : k ≤ init' := by dsimp only [init']; split_ifs with h; exact h.1; exact hinit
    have hgi : absK (M init k) ≤ absK (M init' k) := by
      dsimp only [init']; split_ifs with h; exact h.2.le; exact le_rfl
    have hga : k ≤ a → absK (M a k) ≤ absK (M init' k) := fun ha => by
      dsimp only [init']; split_ifs with h; exact le_rfl; exact not_lt.mp fun hlt => h ⟨ha, hlt⟩
    obtain ⟨h1, h2, h3⟩ := ih init' hinit'
    refine ⟨h1, hgi.trans h2, fun i hi hki => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hm; exact (hga hki).trans h2; exact h3 i hm hki

omit [LinearOrder K] in
private theorem matMulVec_swapRows_iff (p q : Fin n) (M : Fin n → Fin n → K) (rhs x : Fin n → K) :
    matMulVec (swapRows p q M) x = swapRows p q rhs ↔ matMulVec M x = rhs := by
  have hinvol : ∀ v : Fin n → K, swapRows p q (swapRows p q v) = v := fun v => by
    funext i; unfold swapRows
    by_cases hip : i = p
    · subst hip; by_cases hpq : i = q <;> simp [hpq, Ne.symm]
    · by_cases hiq : i = q; subst hiq; simp [hip]; simp [hip, hiq]
  have heq : matMulVec (swapRows p q M) x = swapRows p q (matMulVec M x) := by
    funext i; unfold matMulVec swapRows; split_ifs <;> rfl
  rw [heq]
  exact ⟨fun h => by have := congrArg (swapRows p q) h; simpa only [hinvol] using this,
    fun h => by rw [h]⟩

private theorem matMulVec_elimCol_iff (k : Fin n) (M : Fin n → Fin n → K) (rhs x : Fin n → K) :
    matMulVec (elimCol k M rhs).1 x = (elimCol k M rhs).2 ↔ matMulVec M x = rhs := by
  by_cases hpiv : M k k = 0
  · simp only [elimCol, hpiv, ↓reduceIte]
  · have hrow : ∀ i : Fin n, matMulVec (elimCol k M rhs).1 x i =
        if k < i then matMulVec M x i - (M i k / M k k) * matMulVec M x k
        else matMulVec M x i :=
      fun i => by
        unfold elimCol matMulVec; simp only [hpiv, ↓reduceIte]
        split_ifs; simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]; rfl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hk : matMulVec M x k = rhs k := by
        have h' := congrFun h k; rw [hrow k] at h'
        simpa only [elimCol, hpiv, ↓reduceIte, lt_irrefl] using h'
      funext i; have h' := congrFun h i; rw [hrow i] at h'
      simp only [elimCol, hpiv, ↓reduceIte] at h'
      split_ifs at h'; rw [hk] at h'; exact sub_left_inj.mp h'; exact h'
    · funext i; rw [hrow i]; simp only [elimCol, hpiv, ↓reduceIte]
      split_ifs; rw [congrFun h i, congrFun h k]; exact congrFun h i

private theorem backSubAux_eq_of_ge (U : Fin n → Fin n → K) (c : Fin n → K) :
    ∀ (m : ℕ) (x : Fin n → K) (i : Fin n), m ≤ i.val → backSubAux U c m x i = x i
  | 0, _, _, _ => rfl
  | m + 1, x, i, hi => by
    unfold backSubAux; split_ifs with hm
    · rw [backSubAux_eq_of_ge U c m _ i (Nat.le_of_succ_le hi)]
      have hne : i ≠ ⟨m, hm⟩ := fun h => by
        subst h; exact Nat.not_lt_of_ge hi (Nat.lt_succ_self m)
      simp only [backSubStep, hne, ↓reduceIte]
    · exact backSubAux_eq_of_ge U c m x i (Nat.le_of_succ_le hi)

private theorem backSubAux_solves_lt (U : Fin n → Fin n → K) (c : Fin n → K) :
    ∀ (m : ℕ) (_hm : m ≤ n) (_hut : ∀ i j : Fin n, i.val < m → j < i → U i j = 0)
      (_hdiag : ∀ i : Fin n, i.val < m → U i i ≠ 0) (x : Fin n → K) (i : Fin n) (_hi : i.val < m),
      matMulVec U (backSubAux U c m x) i = c i
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, hut, hdiag, x, i, hi => by
    have hmn : m < n := Nat.lt_of_succ_le hm
    simp only [backSubAux, hmn, ↓reduceDIte]
    let k : Fin n := ⟨m, hmn⟩; let x₁ := backSubStep U c k x
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hilt | hieq
    · exact backSubAux_solves_lt U c m (Nat.le_of_succ_le hm)
        (fun i' j' hi' hj' => hut i' j' (Nat.lt_succ_of_lt hi') hj')
        (fun i' hi' => hdiag i' (Nat.lt_succ_of_lt hi')) x₁ i hilt
    · have hik : i = k := Fin.ext hieq; subst hik
      have hkk : U k k ≠ 0 := hdiag k (Nat.lt_succ_self m)
      have hx'k : backSubAux U c m x₁ k =
          (c k - ∑ j : Fin n, if k < j then U k j * x j else 0) / U k k := by
        rw [backSubAux_eq_of_ge U c m x₁ k le_rfl]; simp only [x₁, backSubStep, ↓reduceIte, hkk]
      have hterm : ∀ j : Fin n, U k j * backSubAux U c m x₁ j =
          (if j = k then U k k * backSubAux U c m x₁ k else 0)
            + (if k < j then U k j * x j else 0) := fun j => by
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · rw [hut k j (Nat.lt_succ_self m) hlt, zero_mul,
            ite_eq_right (ne_of_lt hlt), ite_eq_right (not_lt.mpr hlt.le), add_zero]
        · simp only [↓reduceIte, lt_irrefl, add_zero]
        · rw [ite_eq_right (ne_of_gt hgt), ite_eq_left hgt, zero_add,
            backSubAux_eq_of_ge U c m x₁ j (Nat.le_of_lt hgt)]
          simp only [x₁, backSubStep, ne_of_gt hgt, ↓reduceIte]
      unfold matMulVec
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ k (fun _ => U k k * backSubAux U c m x₁ k)]
      simp only [Finset.mem_univ, ↓reduceIte, hx'k]; rw [mul_div_cancel₀ _ hkk, sub_add_cancel]

private theorem exists_nonzero_pivot_of_inj {M : Fin n → Fin n → K}
    (hinj : ∀ x : Fin n → K, matMulVec M x = 0 → x = 0) (k : Fin n)
    (hut : ∀ i j : Fin n, j.val < k.val → j < i → M i j = 0)
    (hdiag : ∀ j : Fin n, j.val < k.val → M j j ≠ 0) : ∃ i : Fin n, k ≤ i ∧ M i k ≠ 0 := by
  by_contra hnone
  let x₀ : Fin n → K := fun j => if j = k then 1 else 0
  have hMx : matMulVec M (backSubAux M 0 k.val x₀) = 0 := by
    funext i
    by_cases hik : i.val < k.val
    · exact backSubAux_solves_lt M 0 k.val (Nat.le_of_lt k.isLt)
        (fun i' j' hi' hj' => hut i' j' (lt_trans hj' hi') hj') hdiag x₀ i hik
    · have hki : k ≤ i := not_lt.mp hik
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [hut i j hjk (lt_of_lt_of_le hjk hki), zero_mul]
      · have h0 : M i j = 0 := by by_contra hne; exact hnone ⟨i, hki, hne⟩
        rw [h0, zero_mul]
      · rw [backSubAux_eq_of_ge M 0 k.val x₀ j (Nat.le_of_lt hkj)]
        simp only [x₀, ne_of_gt hkj, ↓reduceIte, mul_zero]
  have hx0 := congrFun (hinj _ hMx) k
  rw [backSubAux_eq_of_ge M 0 k.val x₀ k le_rfl] at hx0
  simp only [x₀, ↓reduceIte, Pi.zero_apply] at hx0; exact one_ne_zero hx0

private theorem elimStep_inv [IsStrictOrderedRing K]
    {A M : Fin n → Fin n → K} {b rhs : Fin n → K} (k : Fin n)
    (hinjA : ∀ x : Fin n → K, matMulVec A x = 0 → x = 0)
    (hsys : ∀ x, matMulVec M x = rhs ↔ matMulVec A x = b)
    (hzero : ∀ x, matMulVec M x = 0 ↔ matMulVec A x = 0)
    (hut : ∀ i j : Fin n, j.val < k.val → j < i → M i j = 0)
    (hdiag : ∀ j : Fin n, j.val < k.val → M j j ≠ 0) :
    let res := elimStep k M rhs
    (∀ x, matMulVec res.1 x = res.2 ↔ matMulVec A x = b)
      ∧ (∀ x, matMulVec res.1 x = 0 ↔ matMulVec A x = 0)
      ∧ (∀ i j : Fin n, j.val < k.val + 1 → j < i → res.1 i j = 0)
      ∧ (∀ j : Fin n, j.val < k.val + 1 → res.1 j j ≠ 0) := by
  obtain ⟨i₀, hi₀, hne₀⟩ := exists_nonzero_pivot_of_inj (fun x hx => hinjA x ((hzero x).mp hx))
    k hut hdiag
  let p := selectPivot M k
  have hinv := selectPivot_foldl_inv M k (List.finRange n) k le_rfl
  have hkp : k ≤ p := hinv.1
  have hpne : M p k ≠ 0 := fun h0 => by
    have hpos0 : 0 < absK (M i₀ k) := by
      unfold absK; split_ifs with h; exact neg_pos.mpr h
      exact lt_of_le_of_ne (not_lt.mp h) hne₀.symm
    have hlt := hpos0.trans_le (hinv.2.2 i₀ (List.mem_finRange i₀) hi₀)
    simp only [p, selectPivot] at h0; rw [h0] at hlt
    simp only [absK, lt_self_iff_false, ↓reduceIte] at hlt
  let M₁ := swapRows k p M; let rhs₁ := swapRows k p rhs
  have hM₁_kk : M₁ k k ≠ 0 := by simpa only [M₁, swapRows, ↓reduceIte] using hpne
  have hM₁_ut : ∀ i j : Fin n, j.val < k.val → j < i → M₁ i j = 0 := fun i j hjk hji => by
    dsimp only [M₁]; unfold swapRows; split_ifs
    · exact hut p j hjk (lt_of_lt_of_le hjk hkp)
    · exact hut k j hjk hjk
    · exact hut i j hjk hji
  refine ⟨fun x => (matMulVec_elimCol_iff k M₁ rhs₁ x).trans
      ((matMulVec_swapRows_iff k p M rhs x).trans (hsys x)), fun x => ?_, ?_, ?_⟩
  · have h1 : (elimCol k M₁ rhs₁).1 = (elimCol k M₁ 0).1 := by
      unfold elimCol; split_ifs <;> rfl
    have h2 : (elimCol k M₁ 0).2 = 0 := by funext i; unfold elimCol; split_ifs <;> simp
    have h3 : swapRows k p (0 : Fin n → K) = 0 := by
      funext i; unfold swapRows; split_ifs <;> rfl
    have he := matMulVec_elimCol_iff k M₁ 0 x; rw [h2, ← h1] at he
    have hs := matMulVec_swapRows_iff k p M 0 x; rw [h3] at hs
    exact he.trans (hs.trans (hzero x))
  · intro i j hj hji; change (elimCol k M₁ rhs₁).1 i j = 0
    simp only [elimCol, hM₁_kk, ↓reduceIte]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | hjeq
    · split_ifs; rw [hM₁_ut i j hjk hji, hM₁_ut k j hjk hjk, mul_zero, sub_zero]
      exact hM₁_ut i j hjk hji
    · have hjk : j = k := Fin.ext hjeq; subst hjk
      rw [ite_eq_left hji, div_mul_cancel₀ _ hM₁_kk, sub_self]
  · intro j hj; change (elimCol k M₁ rhs₁).1 j j ≠ 0
    have hnot : ¬ (k < j) := not_lt.mpr (show j ≤ k from Nat.le_of_lt_succ hj)
    simp only [elimCol, hM₁_kk, ↓reduceIte, ite_eq_right hnot]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | hjeq
    · have hjk' : j < k := hjk; dsimp only [M₁]; unfold swapRows
      simp only [ne_of_lt hjk', ne_of_lt (lt_of_lt_of_le hjk' hkp), ↓reduceIte]
      exact hdiag j hjk
    · have hjk : j = k := Fin.ext hjeq; subst hjk; exact hM₁_kk

private theorem fwdElimAux_inv [IsStrictOrderedRing K] (A : Fin n → Fin n → K) (b : Fin n → K)
    (hinj : ∀ x : Fin n → K, matMulVec A x = 0 → x = 0) :
    ∀ (m : ℕ) (_hm : m ≤ n),
      let res := fwdElimAux m A b
      (∀ x, matMulVec res.1 x = res.2 ↔ matMulVec A x = b)
        ∧ (∀ x, matMulVec res.1 x = 0 ↔ matMulVec A x = 0)
        ∧ (∀ i j : Fin n, j.val < m → j < i → res.1 i j = 0)
        ∧ (∀ j : Fin n, j.val < m → res.1 j j ≠ 0)
  | 0, _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
    have hmn : m < n := Nat.lt_of_succ_le hm
    obtain ⟨hsys, hzero, hut, hdiag⟩ := fwdElimAux_inv A b hinj m (Nat.le_of_succ_le hm)
    simp only [fwdElimAux, hmn, ↓reduceDIte]
    exact elimStep_inv ⟨m, hmn⟩ hinj hsys hzero hut hdiag

/-- **Exactness of pivoted Gaussian elimination (`gaussSolve_spec`):**
whenever `matMulVec A` is injective, `matMulVec A (gaussSolve A b) = b`. -/
theorem gaussSolve_spec [IsStrictOrderedRing K] {A : Fin n → Fin n → K}
    (hinj : ∀ x : Fin n → K, matMulVec A x = 0 → x = 0) (b : Fin n → K) :
    matMulVec A (gaussSolve A b) = b := by
  obtain ⟨hsys, -, hut, hdiag⟩ := fwdElimAux_inv A b hinj n le_rfl
  unfold gaussSolve backSub; rw [← hsys]; funext i
  exact backSubAux_solves_lt _ _ n le_rfl
    (fun i' j' _ hji' => hut i' j' j'.isLt hji') (fun i' _ => hdiag i' i'.isLt) _ i i.isLt

/-- **Uniqueness of `gaussSolve`:** whenever `matMulVec A` is injective, any solution `x`
of `matMulVec A x = b` equals `gaussSolve A b`. -/
theorem gaussSolve_unique [IsStrictOrderedRing K] {A : Fin n → Fin n → K}
    (hinj : ∀ x : Fin n → K, matMulVec A x = 0 → x = 0) {b x : Fin n → K}
    (hx : matMulVec A x = b) : gaussSolve A b = x := by
  have hdiff : matMulVec A (fun i => gaussSolve A b i - x i) = 0 := by
    funext i; have h1 := congrFun (gaussSolve_spec hinj b) i; have h2 := congrFun hx i
    unfold matMulVec at h1 h2 ⊢
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self, Pi.zero_apply]
  funext i; exact sub_eq_zero.mp (congrFun (hinj _ hdiff) i)

end GaussProofs

/-! ## Section 2 — Exact Grounded Graph Laplacian (`exactSolveGrounded`, `exactGraphBlue`) -/

section GroundedDefs

/-- Grounded Laplacian matrix on `nonSender` hosts (`sender` pinned to `0`). -/
def groundedLapMatrix {H K : Type} [DecidableEq H] [Field K]
    (nonSender : List H) (sender : H) (w : H → H → K) :
    Fin nonSender.length → Fin nonSender.length → K :=
  fun i j =>
    if i = j then
      ((sender :: nonSender).map fun u =>
        if u = nonSender[i] then 0 else w u nonSender[i] + w nonSender[i] u).sum
    else -(w nonSender[j] nonSender[i] + w nonSender[i] nonSender[j])

/-- Grounded normal-equation RHS on `nonSender` hosts, matching `lapRhs`. -/
def groundedLapRhs {H K : Type} [Field K]
    (nonSender : List H) (sender : H) (w a : H → H → K) : Fin nonSender.length → K :=
  fun i => ((sender :: nonSender).map fun u =>
    w u nonSender[i] * a u nonSender[i] - w nonSender[i] u * a nonSender[i] u).sum

/-- Lift a `Fin nonSender.length → K` vector back to `H → K` with `sender ↦ 0`. -/
def liftVec {H K : Type} [DecidableEq H] [Zero K]
    (nonSender : List H) (sender : H) (x : Fin nonSender.length → K) (h : H) : K :=
  if h = sender then 0
  else match (List.finRange nonSender.length).find? fun i => decide (nonSender[i] = h) with
    | some i => x i
    | none => 0

/-- **Exact computable grounded Laplacian solver (`exactSolveGrounded`):** solves `L_g θ = rhs`
with `θ sender = 0` for any `rhs : H → K` via `O(|H|³)` pivoted Gaussian elimination. -/
def exactSolveGrounded {H K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    (nonSender : List H) (sender : H) (w : H → H → K) (rhs : H → K) : H → K :=
  liftVec nonSender sender
    (gaussSolve (groundedLapMatrix nonSender sender w) (fun i => rhs nonSender[i]))

/-- **Exact computable Graph-BLUE solver (`exactGraphBlue`):** solves the grounded Laplacian
normal equations on `nonSender` (`sender ↦ 0`) directly with **zero iteration error**. -/
def exactGraphBlue {H K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    (nonSender : List H) (sender : H) (w : H → H → K) (a : H → H → K) : H → K :=
  liftVec nonSender sender
    (gaussSolve (groundedLapMatrix nonSender sender w) (groundedLapRhs nonSender sender w a))

/-- `nonSender` lists every host other than `sender` without duplicates. -/
structure CoversNonSender {H : Type} (nonSender : List H) (sender : H) : Prop where
  /-- No duplicate entries in `nonSender`. -/
  nodup : nonSender.Nodup
  /-- The grounded reference host `sender` is excluded. -/
  sender_not_mem : sender ∉ nonSender
  /-- Every host other than `sender` appears in `nonSender`. -/
  mem_of_ne : ∀ h : H, h ≠ sender → h ∈ nonSender

/-- Deduplicated speaker hosts excluding `sender` satisfy `CoversNonSender` whenever every
non-sender host drives a speaker. -/
theorem coversNonSender_of_surj {H : Type} {R : ℕ} [DecidableEq H]
    (sender : H) (host : Fin R → H) (hex : ∀ h, h = sender ∨ ∃ r, host r = h) :
    CoversNonSender
      (((List.finRange R).map host).eraseDups.filter fun h => decide (h ≠ sender)) sender := by
  have hloop : ∀ (xs ys : List H), ys.Nodup → (List.eraseDupsBy.loop (· == ·) xs ys).Nodup := by
    intro xs; induction xs with
    | nil => intro ys hys; simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hys
    | cons a xs ih =>
      intro ys hys; simp only [List.eraseDupsBy.loop]
      cases h : ys.any (fun x2 => a == x2) with
      | true => exact ih ys hys
      | false =>
        refine ih (a :: ys) (List.nodup_cons.mpr ⟨fun ha => ?_, hys⟩)
        have ht : ys.any (fun x2 => a == x2) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
        rw [ht] at h; cases h
  exact ⟨(hloop ((List.finRange R).map host) [] List.nodup_nil).filter _,
    fun hm => by
      have := (List.mem_filter.mp hm).2
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true] at this,
    fun h hne => List.mem_filter.mpr ⟨by
      rw [List.mem_eraseDups]
      rcases hex h with rfl | ⟨r, rfl⟩; exact absurd rfl hne
      exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, by simp [hne]⟩⟩

end GroundedDefs

section GroundedTheory

private theorem liftVec_get {H K : Type} [DecidableEq H] [Zero K]
    {nonSender : List H} {sender : H} (hc : CoversNonSender nonSender sender)
    (x : Fin nonSender.length → K) (i : Fin nonSender.length) :
    liftVec nonSender sender x nonSender[i] = x i := by
  have hne : nonSender[i] ≠ sender := fun h => hc.sender_not_mem (h ▸ List.getElem_mem i.isLt)
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨i, List.mem_finRange i, by simp⟩ :
      ((List.finRange nonSender.length).find?
        fun j => decide (nonSender[j] = nonSender[i])).isSome = true)
  have hmem := List.find?_some hj
  have hij : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hc.nodup).mp (of_decide_eq_true hmem))
  simp only [liftVec, hne, ↓reduceIte, hj, hij]

private theorem allNodes_sum_eq_univ {H K : Type} [Fintype H] [DecidableEq H] [AddCommMonoid K]
    {nonSender : List H} {sender : H} (hc : CoversNonSender nonSender sender) (f : H → K) :
    ((sender :: nonSender).map f).sum = ∑ u : H, f u := by
  have hnd : (sender :: nonSender).Nodup := List.nodup_cons.mpr ⟨hc.sender_not_mem, hc.nodup⟩
  have huniv : (sender :: nonSender).toFinset = Finset.univ := by
    ext u; simp only [List.mem_toFinset, List.mem_cons, Finset.mem_univ, iff_true]
    by_cases hu : u = sender; exact Or.inl hu; exact Or.inr (hc.mem_of_ne u hu)
  rw [← huniv, List.sum_toFinset f hnd]

private theorem sum_fin_eq_sum_nonSender {H K : Type} [Fintype H] [DecidableEq H]
    [AddCommMonoid K] {nonSender : List H} {sender : H} (hc : CoversNonSender nonSender sender)
    (f : H → K) (h0 : f sender = 0) :
    (∑ i : Fin nonSender.length, f nonSender[i]) = ∑ u : H, f u := by
  have hlist : List.ofFn (fun i : Fin nonSender.length => f nonSender[i]) = nonSender.map f :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [← List.sum_ofFn, hlist, ← zero_add (nonSender.map f).sum, ← h0, ← List.sum_cons,
    ← List.map_cons]
  exact allNodes_sum_eq_univ hc f

/-- `groundedLapMatrix` matches `lapApply Prod.fst Prod.snd` on lifted vectors. -/
theorem groundedLapMatrix_mulVec_eq_lapApply {H K : Type} [Fintype H] [DecidableEq H] [Field K]
    {nonSender : List H} {sender : H} (hc : CoversNonSender nonSender sender)
    (w : H → H → K) (x : Fin nonSender.length → K) (i : Fin nonSender.length) :
    matMulVec (groundedLapMatrix nonSender sender w) x i =
      lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
        (liftVec nonSender sender x) nonSender[i] := by
  have hlap : lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
        (liftVec nonSender sender x) nonSender[i] =
      ∑ u : H, (w u nonSender[i] + w nonSender[i] u)
        * (liftVec nonSender sender x nonSender[i] - liftVec nonSender sender x u) := by
    unfold lapApply; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm (f := fun a b => if a = nonSender[i] then
      w a b * (liftVec nonSender sender x b - liftVec nonSender sender x a) else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsplit : matMulVec (groundedLapMatrix nonSender sender w) x i =
      (∑ u : H, if u = nonSender[i] then 0 else w u nonSender[i] + w nonSender[i] u) * x i
        - ∑ j : Fin nonSender.length,
          if nonSender[j] = nonSender[i] then 0
          else (w nonSender[j] nonSender[i] + w nonSender[i] nonSender[j])
            * liftVec nonSender sender x nonSender[j] := by
    have hdiag : groundedLapMatrix nonSender sender w i i =
        ∑ u : H, if u = nonSender[i] then 0 else w u nonSender[i] + w nonSender[i] u := by
      simp only [groundedLapMatrix, ↓reduceIte]; exact allNodes_sum_eq_univ hc _
    rw [← hdiag, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      show groundedLapMatrix nonSender sender w i i * x i = ∑ j : Fin nonSender.length,
        if j = i then groundedLapMatrix nonSender sender w i i * x i else 0 by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte],
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinj : nonSender[j] = nonSender[i] ↔ j = i :=
      (List.Nodup.getElem_inj_iff hc.nodup (i := j.val) (j := i.val)).trans Fin.ext_iff.symm
    rw [liftVec_get hc x j]; simp only [hinj]
    by_cases hji : j = i; subst hji; simp
    simp only [groundedLapMatrix, Ne.symm hji, hji, ↓reduceIte]; ring
  rw [hlap, hsplit, Finset.sum_mul,
    sum_fin_eq_sum_nonSender hc
      (fun u => if u = nonSender[i] then 0
        else (w u nonSender[i] + w nonSender[i] u) * liftVec nonSender sender x u)
      (by simp only [liftVec, ↓reduceIte, mul_zero, ite_self]),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases huv : u = nonSender[i]; subst huv; simp
  simp only [huv, ↓reduceIte, liftVec_get hc x i]; ring

/-- `groundedLapRhs` matches `lapRhs Prod.fst Prod.snd` at every non-sender host. -/
theorem groundedLapRhs_eq_lapRhs {H K : Type} [Fintype H] [DecidableEq H] [Field K]
    {nonSender : List H} {sender : H} (hc : CoversNonSender nonSender sender)
    (w a : H → H → K) (i : Fin nonSender.length) :
    groundedLapRhs nonSender sender w a i =
      lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
        (fun e : H × H => a e.1 e.2) nonSender[i] := by
  have hrhs : lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
        (fun e : H × H => a e.1 e.2) nonSender[i] =
      ∑ u : H, (w u nonSender[i] * a u nonSender[i] - w nonSender[i] u * a nonSender[i] u) := by
    unfold lapRhs; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm (f := fun a' b => if a' = nonSender[i] then w a' b * a a' b else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_sub_distrib]
  rw [hrhs]; exact allNodes_sum_eq_univ hc _

/-- `exactGraphBlue` coincides with `exactSolveGrounded` applied to `lapRhs`. -/
theorem exactGraphBlue_eq_exactSolveGrounded {H K : Type} [Fintype H] [DecidableEq H]
    [Field K] [LinearOrder K] {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) (w a : H → H → K) :
    exactGraphBlue nonSender sender w a =
      exactSolveGrounded nonSender sender w
        (lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) (fun e : H × H => a e.1 e.2)) := by
  unfold exactGraphBlue exactSolveGrounded; congr 2; funext i
  exact groundedLapRhs_eq_lapRhs hc w a i

/-- Generic summation-by-parts Laplacian quadratic form over any `[CommRing K]`. -/
theorem sum_mul_lapApply_commRing {H E K : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    [CommRing K] (src tgt : E → H) (w : E → K) (φ θ : H → K) :
    ∑ v, φ v * lapApply src tgt w θ v =
      ∑ e, w e * (θ (tgt e) - θ (src e)) * (φ (tgt e) - φ (src e)) := by
  unfold lapApply
  have hinc : ∀ X : E → K,
      ∑ v, φ v * (∑ e, (if tgt e = v then X e else 0) - ∑ e, (if src e = v then X e else 0)) =
      ∑ e, X e * (φ (tgt e) - φ (src e)) := fun X => by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun v e => φ v * if tgt e = v then X e else 0),
      Finset.sum_comm (f := fun v e => φ v * if src e = v then X e else 0)]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact hinc _

/-- Quadratic form `xᵀ L_g x = ∑ (u, v), w u v * (θ v - θ u)²`. -/
theorem groundedLaplacian_quadForm {H K : Type} [Fintype H] [DecidableEq H] [Field K]
    {nonSender : List H} {sender : H} (hc : CoversNonSender nonSender sender)
    (w : H → H → K) (x : Fin nonSender.length → K) :
    (∑ i : Fin nonSender.length, x i * matMulVec (groundedLapMatrix nonSender sender w) x i) =
      ∑ e : H × H,
        w e.1 e.2 * (liftVec nonSender sender x e.2 - liftVec nonSender sender x e.1) ^ 2 := by
  have hcongr : ∀ i : Fin nonSender.length,
      x i * matMulVec (groundedLapMatrix nonSender sender w) x i =
        liftVec nonSender sender x nonSender[i]
          * lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
              (liftVec nonSender sender x) nonSender[i] := fun i => by
    rw [liftVec_get hc x i, groundedLapMatrix_mulVec_eq_lapApply hc w x i]
  rw [Finset.sum_congr rfl fun i _ => hcongr i,
    sum_fin_eq_sum_nonSender hc
      (fun v => liftVec nonSender sender x v
        * lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) (liftVec nonSender sender x) v)
      (by simp only [liftVec, ↓reduceIte, zero_mul]),
    sum_mul_lapApply_commRing]
  exact Finset.sum_congr rfl fun _ _ => by ring

end GroundedTheory

section GroundedSPD

variable {H K : Type} [Fintype H] [DecidableEq H] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strict positive definiteness for every connected nonnegative-weight graph:**
`xᵀ L_g x > 0` for `x ≠ 0` whenever `w ≥ 0` off-diagonal and every host is reachable
from `sender` along positive-weight edges. -/
theorem groundedLaplacian_pos_def_connected {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w : H → H → K} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    {x : Fin nonSender.length → K} (hx : x ≠ 0) :
    0 < ∑ i : Fin nonSender.length, x i * matMulVec (groundedLapMatrix nonSender sender w) x i := by
  rw [groundedLaplacian_quadForm hc w x]
  let θ := liftVec nonSender sender x
  have ht0 : ∀ e ∈ (Finset.univ : Finset (H × H)), 0 ≤ w e.1 e.2 * (θ e.2 - θ e.1) ^ 2 :=
    fun e _ => by
      by_cases he : e.1 = e.2
      · rw [he, sub_self, sq, mul_zero, mul_zero]
      · exact mul_nonneg (hw0 e.1 e.2 he) (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg ht0) fun heq => ?_
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg ht0).mp heq.symm
  have hedge : ∀ u v : H, (0 < w u v ∨ 0 < w v u) → θ u = θ v := fun u v huv => by
    rcases huv with hp | hp
    · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (hall0 (u, v) (Finset.mem_univ _))).resolve_left hp.ne'))).symm
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (hall0 (v, u) (Finset.mem_univ _))).resolve_left hp.ne'))
  have hθ0 : ∀ v : H, θ v = 0 := fun v => by
    have hp : θ sender = θ v :=
      (hconn v).head_induction_on rfl fun hs _ ih => (hedge _ _ hs).trans ih
    rw [← hp]; simp only [θ, liftVec, ↓reduceIte]
  apply hx; funext i
  have hi := hθ0 nonSender[i]; dsimp only [θ] at hi; rwa [liftVec_get hc x i] at hi

/-- **Injectivity of the grounded Laplacian (`groundedLaplacian_inj`).** -/
theorem groundedLaplacian_inj {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w : H → H → K} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (x : Fin nonSender.length → K)
    (hx : matMulVec (groundedLapMatrix nonSender sender w) x = 0) : x = 0 := by
  by_contra hne
  have hz : (∑ i : Fin nonSender.length,
      x i * matMulVec (groundedLapMatrix nonSender sender w) x i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [congrFun hx i, Pi.zero_apply, mul_zero]
  exact lt_irrefl _ (hz ▸ groundedLaplacian_pos_def_connected hc hw0 hconn hne)

/-- **Exactness of `exactSolveGrounded`:** pins `sender` to `0` and solves
`lapApply Prod.fst Prod.snd w x v = rhs v` at every `v ≠ sender`. -/
theorem exactSolveGrounded_spec {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w : H → H → K} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (rhs : H → K) :
    let x := exactSolveGrounded nonSender sender w rhs
    x sender = 0 ∧ ∀ v : H, v ≠ sender →
      lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) x v = rhs v := by
  refine ⟨by simp only [exactSolveGrounded, liftVec, ↓reduceIte], fun v hv => ?_⟩
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hc.mem_of_ne v hv)
  have hsol := congrFun
    (gaussSolve_spec (groundedLaplacian_inj hc hw0 hconn) (fun i => rhs nonSender[i])) ⟨k, hk⟩
  rw [groundedLapMatrix_mulVec_eq_lapApply hc w _ ⟨k, hk⟩] at hsol
  unfold exactSolveGrounded; simpa only [Fin.getElem_fin, hkv] using hsol

/-- **Uniqueness of `exactSolveGrounded`:** any grounded solution equals `exactSolveGrounded`. -/
theorem exactSolveGrounded_unique {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w : H → H → K} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    {rhs θ : H → K} (hθ0 : θ sender = 0)
    (hθ : ∀ v : H, v ≠ sender →
      lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) θ v = rhs v) :
    exactSolveGrounded nonSender sender w rhs = θ := by
  have hlift : liftVec nonSender sender (fun i => θ nonSender[i]) = θ := by
    funext v
    by_cases hv : v = sender
    · rw [hv, hθ0]; simp only [liftVec, ↓reduceIte]
    · obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hc.mem_of_ne v hv)
      simpa only [Fin.getElem_fin, hkv] using liftVec_get hc (fun i => θ nonSender[i]) ⟨k, hk⟩
  have hsol : matMulVec (groundedLapMatrix nonSender sender w) (fun i => θ nonSender[i]) =
      fun i => rhs nonSender[i] := by
    funext i; rw [groundedLapMatrix_mulVec_eq_lapApply hc w _ i, hlift]
    exact hθ nonSender[i] fun h => hc.sender_not_mem (h ▸ List.getElem_mem i.isLt)
  unfold exactSolveGrounded
  rw [gaussSolve_unique (groundedLaplacian_inj hc hw0 hconn) hsol, hlift]

/-- **Exactness of `exactGraphBlue`:** pins `sender` to `0` and solves `lapApply = lapRhs`. -/
theorem exactGraphBlue_spec {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w : H → H → K} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (a : H → H → K) :
    let x := exactGraphBlue nonSender sender w a
    x sender = 0 ∧ ∀ v : H, v ≠ sender →
      lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) x v =
        lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) (fun e : H × H => a e.1 e.2) v := by
  rw [exactGraphBlue_eq_exactSolveGrounded hc w a]
  exact exactSolveGrounded_spec hc hw0 hconn _

/-- **Uniqueness of `exactGraphBlue` on pairwise graphs.** -/
theorem exactGraphBlue_eq_unique {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w : H → H → K} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (a : H → H → K) {θ : H → K} (hθ0 : θ sender = 0)
    (hθ : ∀ v : H, v ≠ sender →
      lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) θ v =
        lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) (fun e : H × H => a e.1 e.2) v) :
    exactGraphBlue nonSender sender w a = θ := by
  rw [exactGraphBlue_eq_exactSolveGrounded hc w a]
  exact exactSolveGrounded_unique hc hw0 hconn hθ0 hθ

/-- **Scale invariance of `exactGraphBlue`:** multiplying all weights by any `s > 0` leaves
`exactGraphBlue` unchanged. -/
theorem exactGraphBlue_scale_invariant {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w : H → H → K} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (a : H → H → K) {s : K} (hs : 0 < s) :
    exactGraphBlue nonSender sender (fun u v => s * w u v) a =
      exactGraphBlue nonSender sender w a := by
  have hw0' : ∀ u v, u ≠ v → 0 ≤ s * w u v := fun u v h => mul_nonneg hs.le (hw0 u v h)
  have hconn' : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < s * w u v ∨ 0 < s * w v u)
      sender v := fun v =>
    (hconn v).head_induction_on Relation.ReflTransGen.refl fun h _ ih =>
      Relation.ReflTransGen.head (h.imp (mul_pos hs) (mul_pos hs)) ih
  obtain ⟨hx0, hx⟩ := exactGraphBlue_spec hc hw0 hconn a
  refine exactGraphBlue_eq_unique hc hw0' hconn' a hx0 fun v hv => ?_
  have hL : lapApply Prod.fst Prod.snd (fun e : H × H => s * w e.1 e.2)
        (exactGraphBlue nonSender sender w a) v =
      s * lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
        (exactGraphBlue nonSender sender w a) v := by
    unfold lapApply; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hR : lapRhs Prod.fst Prod.snd (fun e : H × H => s * w e.1 e.2)
        (fun e : H × H => a e.1 e.2) v =
      s * lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
        (fun e : H × H => a e.1 e.2) v := by
    unfold lapRhs; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  rw [hL, hR, hx v hv]

/-- **Exact Graph-BLUE on any `(E, src, tgt)` graph (`exactGraphBlue_graph_spec`):**
whenever the pairwise Laplacian and RHS equal `c ≠ 0` times those of `(E, src, tgt, wE, yE)`,
`exactGraphBlue` solves the `ClockBlueRbs` normal equations on `(E, src, tgt)` exactly. -/
theorem exactGraphBlue_graph_spec {E : Type*} [Fintype E] {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {src tgt : E → H} {wE yE : E → K}
    {w a : H → H → K} {c : K} (hc0 : c ≠ 0) (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (hL : ∀ θ v, lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) θ v =
      c * lapApply src tgt wE θ v)
    (hR : ∀ v, lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
      (fun e : H × H => a e.1 e.2) v = c * lapRhs src tgt wE yE v) :
    let x := exactGraphBlue nonSender sender w a
    x sender = 0 ∧ ∀ v : H, v ≠ sender →
      lapApply src tgt wE x v = lapRhs src tgt wE yE v := by
  obtain ⟨hx0, hx⟩ := exactGraphBlue_spec hc hw0 hconn a
  refine ⟨hx0, fun v hv => ?_⟩
  have h := hx v hv; rw [hL _ v, hR v] at h; exact mul_left_cancel₀ hc0 h

/-- **Uniqueness on any `(E, src, tgt)` graph (`exactGraphBlue_eq_unique_graph`).** -/
theorem exactGraphBlue_eq_unique_graph {E : Type*} [Fintype E] {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {src tgt : E → H} {wE yE : E → K}
    {w a : H → H → K} {c : K} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (hL : ∀ θ v, lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) θ v =
      c * lapApply src tgt wE θ v)
    (hR : ∀ v, lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
      (fun e : H × H => a e.1 e.2) v = c * lapRhs src tgt wE yE v)
    {θ : H → K} (hθ0 : θ sender = 0)
    (hθ : ∀ v : H, v ≠ sender → lapApply src tgt wE θ v = lapRhs src tgt wE yE v) :
    exactGraphBlue nonSender sender w a = θ :=
  exactGraphBlue_eq_unique hc hw0 hconn a hθ0 fun v hv => by rw [hL θ v, hR v, hθ v hv]

end GroundedSPD

/-! ### Zero-residual `ClockBlueRbs` equivalence and perturbation bounds -/

section ZeroResidualBounds

variable {H E : Type} [Fintype H] [DecidableEq H] [Fintype E]

omit [Fintype H] in
private theorem lapRhs_eq_sum (src tgt : E → H) (w y : E → ℝ) (v : H) :
    lapRhs src tgt w y v =
      ∑ e, ((if tgt e = v then 1 else 0) - (if src e = v then 1 else 0)) * (w e * y e) := by
  unfold lapRhs; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring

private theorem dist_zero_jacobiStep_le (src tgt : E → H) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (r : H) (hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v) (e : E → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ z, |e z| ≤ ε) :
    dist (0 : H → ℝ) (jacobiStep src tgt w r (lapRhs src tgt w e) 0) ≤ ε := by
  rw [dist_pi_le_iff hε]; intro v
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  by_cases hv : v = r
  · simp [jacobiStep, hv, hε]
  · have hd := hdeg v hv
    have h0 : (∑ z : E, if tgt z = v then w z * pinRef r (0 : H → ℝ) (src z) else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [pinRef]
    have h1 : (∑ z : E, if src z = v then w z * pinRef r (0 : H → ℝ) (tgt z) else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [pinRef]
    simp only [jacobiStep, hv, ite_false, h0, h1, add_zero]
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have hterm : ∀ (p : Prop) [Decidable p] (z : E),
        |if p then w z * e z else 0| ≤ if p then ε * w z else 0 := fun p _ z => by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hw z), mul_comm ε]
        exact mul_le_mul_of_nonneg_left (he z) (hw z)
      · simp
    unfold lapRhs wdeg
    calc |∑ z, (if tgt z = v then w z * e z else 0) - ∑ z, (if src z = v then w z * e z else 0)|
        ≤ (∑ z, |if tgt z = v then w z * e z else 0|)
            + (∑ z, |if src z = v then w z * e z else 0|) :=
          (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
            (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (∑ z, if tgt z = v then ε * w z else 0) + (∑ z, if src z = v then ε * w z else 0) :=
          add_le_add (Finset.sum_le_sum fun z _ => hterm _ z)
            (Finset.sum_le_sum fun z _ => hterm _ z)
      _ = ε * ((∑ z, if tgt z = v then w z else 0) + ∑ z, if src z = v then w z else 0) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring

/-- **Grounded system stability (`abs_grounded_le`):** under the `ClockBlueRbs` contraction
hypothesis with rate `ρ < 1`, any grounded solution `χ` (`χ r = 0`, `L χ = Bᵀ W e`) with
`|e z| ≤ ε` satisfies `|χ u| ≤ ε / (1 - ρ)` at every host `u`. -/
theorem abs_grounded_le (src tgt : E → H) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (r : H)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v)
    (hρ : ∀ v, v ≠ r → wdeg src tgt w v - refWeight src tgt w r v ≤ ρ * wdeg src tgt w v)
    (e : E → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ z, |e z| ≤ ε) {χ : H → ℝ} (hχr : χ r = 0)
    (hχ : ∀ v, v ≠ r → lapApply src tgt w χ v = lapRhs src tgt w e v) (u : H) :
    |χ u| ≤ ε / (1 - ρ) := by
  have h := graphBlueShift_dist_le src tgt w r hw hρ0 hρ1 hdeg hρ e hχr hχ 0
  have hJ := dist_zero_jacobiStep_le src tgt w hw r hdeg e hε he
  have h0 : graphBlueShift src tgt w e r 0 = 0 := rfl
  rw [h0, pow_zero, mul_one] at h
  have hu := dist_le_pi_dist (0 : H → ℝ) χ u
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hu
  exact hu.trans (h.trans (div_le_div_of_nonneg_right hJ (by linarith)))

omit [Fintype H] in
/-- **Weight-mismatch residual identity (`lapApply_sub_add_eq`):** if `φ` solves `(w', y)` and
`ψ` solves `(w, x)`, then `φ - θ + ψ` solves `w'` for
`(y - (Δθ - x)) + ((w' - w) / w') (Δψ - x)`. -/
theorem lapApply_sub_add_eq (src tgt : E → H) {w w' : E → ℝ} (hw' : ∀ e, w' e ≠ 0)
    {φ θ ψ : H → ℝ} {x y : E → ℝ} {v : H}
    (hφ : lapApply src tgt w' φ v = lapRhs src tgt w' y v)
    (hψ : lapApply src tgt w ψ v = lapRhs src tgt w x v) :
    lapApply src tgt w' (fun u => φ u - θ u + ψ u) v =
      lapRhs src tgt w' (fun e => (y e - (θ (tgt e) - θ (src e) - x e))
        + (w' e - w e) / w' e * (ψ (tgt e) - ψ (src e) - x e)) v := by
  have h1 : lapRhs src tgt w' (fun e => φ (tgt e) - φ (src e)) v = lapRhs src tgt w' y v := hφ
  have h2 : lapRhs src tgt w (fun e => ψ (tgt e) - ψ (src e)) v = lapRhs src tgt w x v := hψ
  have key : lapRhs src tgt w'
        (fun e => (φ (tgt e) - θ (tgt e) + ψ (tgt e)) - (φ (src e) - θ (src e) + ψ (src e))) v
      - lapRhs src tgt w' (fun e => (y e - (θ (tgt e) - θ (src e) - x e))
        + (w' e - w e) / w' e * (ψ (tgt e) - ψ (src e) - x e)) v
      = (lapRhs src tgt w' (fun e => φ (tgt e) - φ (src e)) v - lapRhs src tgt w' y v)
        + (lapRhs src tgt w (fun e => ψ (tgt e) - ψ (src e)) v - lapRhs src tgt w x v) := by
    simp only [lapRhs_eq_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne := hw' e; field_simp; ring
  show lapRhs src tgt w'
      (fun e => (φ (tgt e) - θ (tgt e) + ψ (tgt e)) - (φ (src e) - θ (src e) + ψ (src e))) v = _
  linarith

/-- **Zero-iteration-residual equivalence (`exactGraphBlue_dist_eq_zero`):** `exactGraphBlue`
has distance `0` to the unique grounded BLUE solution of `ClockBlueRbs`. -/
theorem exactGraphBlue_dist_eq_zero {nonSender : List H} {r : H}
    (hc : CoversNonSender nonSender r) (src tgt : E → H) {wE yE : E → ℝ} {w a : H → H → ℝ}
    {c : ℝ} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) r v)
    (hL : ∀ θ v, lapApply Prod.fst Prod.snd (fun p : H × H => w p.1 p.2) θ v =
      c * lapApply src tgt wE θ v)
    (hR : ∀ v, lapRhs Prod.fst Prod.snd (fun p : H × H => w p.1 p.2)
      (fun p : H × H => a p.1 p.2) v = c * lapRhs src tgt wE yE v)
    {θ : H → ℝ} (hθr : θ r = 0)
    (hθ : ∀ v, v ≠ r → lapApply src tgt wE θ v = lapRhs src tgt wE yE v) :
    dist (exactGraphBlue nonSender r w a) θ = 0 := by
  rw [exactGraphBlue_eq_unique_graph hc hw0 hconn hL hR hθr hθ, dist_self]

/-- **Zero-residual Graph-BLUE error bound (`exactGraphBlue_error_le`):**
with weights `w'` within relative error `η` of true weights `w`, measurement error `≤ εp`,
and asymmetry terms `|x e| ≤ X`, `exactGraphBlue` is within
`(εp + η * (X * (3 - ρ) / (1 - ρ))) / (1 - ρ)` of `θ - ψ` (zero iteration residual). -/
theorem exactGraphBlue_error_le {nonSender : List H} {r : H}
    (hc : CoversNonSender nonSender r) (src tgt : E → H) {w w' : E → ℝ}
    {wPair' yPair : H → H → ℝ} {c ρ η εp X : ℝ} (hc0 : c ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hw : ∀ e, 0 ≤ w e) (hw'pos : ∀ e, 0 < w' e)
    (hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v)
    (hρ : ∀ v, v ≠ r → wdeg src tgt w v - refWeight src tgt w r v ≤ ρ * wdeg src tgt w v)
    (hdeg' : ∀ v, v ≠ r → 0 < wdeg src tgt w' v)
    (hρ' : ∀ v, v ≠ r → wdeg src tgt w' v - refWeight src tgt w' r v ≤ ρ * wdeg src tgt w' v)
    (hwP0 : ∀ u v, u ≠ v → 0 ≤ wPair' u v)
    (hconn' : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < wPair' u v ∨ 0 < wPair' v u) r v)
    (hL' : ∀ θ v, lapApply Prod.fst Prod.snd (fun p : H × H => wPair' p.1 p.2) θ v =
      c * lapApply src tgt w' θ v)
    {x y : E → ℝ}
    (hR' : ∀ v, lapRhs Prod.fst Prod.snd (fun p : H × H => wPair' p.1 p.2)
      (fun p : H × H => yPair p.1 p.2) v = c * lapRhs src tgt w' y v)
    (hη0 : 0 ≤ η) (hη : ∀ e, |w' e - w e| ≤ η * w' e) (hεp : 0 ≤ εp) (hX0 : 0 ≤ X)
    {θ ψ : H → ℝ} (hX : ∀ e, |x e| ≤ X) (hθr : θ r = 0) (hψr : ψ r = 0)
    (hψ : ∀ v, v ≠ r → lapApply src tgt w ψ v = lapRhs src tgt w x v)
    (hy : ∀ e, |y e - (θ (tgt e) - θ (src e) - x e)| ≤ εp) (u : H) :
    |exactGraphBlue nonSender r wPair' yPair u - (θ u - ψ u)|
      ≤ (εp + η * (X * (3 - ρ) / (1 - ρ))) / (1 - ρ) := by
  have hu : 0 < 1 - ρ := by linarith
  obtain ⟨hφr, hφ⟩ := exactGraphBlue_graph_spec hc hc0 hwP0 hconn' hL' hR'
  have hψb : ∀ v, |ψ v| ≤ X / (1 - ρ) := fun v =>
    abs_grounded_le src tgt w hw r hρ0 hρ1 hdeg hρ x hX0 hX hψr hψ v
  have hB0 : 0 ≤ εp + η * (X * (3 - ρ) / (1 - ρ)) :=
    add_nonneg hεp (mul_nonneg hη0 (div_nonneg (mul_nonneg hX0 (by linarith)) hu.le))
  have hχb := abs_grounded_le src tgt w' (fun e => (hw'pos e).le) r hρ0 hρ1 hdeg' hρ'
    (fun e => (y e - (θ (tgt e) - θ (src e) - x e))
      + (w' e - w e) / w' e * (ψ (tgt e) - ψ (src e) - x e)) hB0
    (fun e => by
      have h1 : |(w' e - w e) / w' e| ≤ η := by
        rw [abs_div, abs_of_pos (hw'pos e), div_le_iff₀ (hw'pos e)]; exact hη e
      have h2 : |ψ (tgt e) - ψ (src e) - x e| ≤ X * (3 - ρ) / (1 - ρ) := by
        rw [show X * (3 - ρ) / (1 - ρ) = X / (1 - ρ) + X / (1 - ρ) + X by
          field_simp [hu.ne']; ring]
        linarith only [abs_sub (ψ (tgt e) - ψ (src e)) (x e),
          abs_sub (ψ (tgt e)) (ψ (src e)), hψb (tgt e), hψb (src e), hX e]
      exact ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans
        (add_le_add (hy e) (mul_le_mul h1 h2 (abs_nonneg _) hη0)))
    (χ := fun v => exactGraphBlue nonSender r wPair' yPair v - θ v + ψ v)
    (by rw [hφr, hθr, hψr]; ring)
    (fun v hv => lapApply_sub_add_eq src tgt (fun e => (hw'pos e).ne') (hφ v hv) (hψ v hv)) u
  simpa only [show exactGraphBlue nonSender r wPair' yPair u - (θ u - ψ u)
    = exactGraphBlue nonSender r wPair' yPair u - θ u + ψ u by ring] using hχb

end ZeroResidualBounds

/-! ## Section 3 — Pure Measured-RTT Inverse-Variance Edge Weights -/

section MeasuredWeights

/-- **Pure measured-RTT inverse-variance edge weight (`measuredEdgeWeight`):**
`1 / (max rttFloor rtt)²`, depending solely on measured RTTs and a positive floor (never on
unobserved link asymmetry shape parameters). -/
def measuredEdgeWeight {K : Type} [Field K] [LinearOrder K] (rttFloor rtt : K) : K :=
  let r := max rttFloor rtt
  1 / (r * r)

/-- `measuredEdgeWeight` is strictly positive whenever `0 < rttFloor`. -/
theorem measuredEdgeWeight_pos {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {rttFloor : K} (hf : 0 < rttFloor) (rtt : K) : 0 < measuredEdgeWeight rttFloor rtt := by
  unfold measuredEdgeWeight
  have hr : 0 < max rttFloor rtt := lt_of_lt_of_le hf (le_max_left _ _)
  exact one_div_pos.mpr (mul_pos hr hr)

/-- `measuredEdgeWeight` is symmetric whenever the underlying measured RTT table is symmetric. -/
theorem measuredEdgeWeight_symm {H K : Type} [Field K] [LinearOrder K]
    (rttFloor : K) {rtt : H → H → K} {u v : H} (hsym : rtt u v = rtt v u) :
    measuredEdgeWeight rttFloor (rtt u v) = measuredEdgeWeight rttFloor (rtt v u) := by
  rw [hsym]

/-- Above the floor (`rttFloor ≤ rtt`), `measuredEdgeWeight` equals `1 / rtt²`. -/
theorem measuredEdgeWeight_eq_inv_sq {K : Type} [Field K] [LinearOrder K]
    {rttFloor rtt : K} (hle : rttFloor ≤ rtt) :
    measuredEdgeWeight rttFloor rtt = 1 / rtt ^ 2 := by
  simp only [measuredEdgeWeight, max_eq_right hle, sq]

/-- `measuredEdgeWeight` is antitone in `rtt` for `0 < rttFloor`. -/
theorem measuredEdgeWeight_antitone {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {rttFloor rtt₁ rtt₂ : K} (hf : 0 < rttFloor) (hle : rtt₁ ≤ rtt₂) :
    measuredEdgeWeight rttFloor rtt₂ ≤ measuredEdgeWeight rttFloor rtt₁ := by
  unfold measuredEdgeWeight
  have h1 : 0 < max rttFloor rtt₁ := lt_of_lt_of_le hf (le_max_left _ _)
  have h12 : max rttFloor rtt₁ ≤ max rttFloor rtt₂ := max_le_max_left rttFloor hle
  exact one_div_le_one_div_of_le (mul_pos h1 h1) (mul_le_mul h12 h12 h1.le (h1.le.trans h12))

/-- `measuredEdgeWeight` is bounded above by `1 / rttFloor²`. -/
theorem measuredEdgeWeight_le_floor {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {rttFloor : K} (hf : 0 < rttFloor) (rtt : K) :
    measuredEdgeWeight rttFloor rtt ≤ 1 / (rttFloor * rttFloor) := by
  unfold measuredEdgeWeight
  have hge : rttFloor ≤ max rttFloor rtt := le_max_left _ _
  exact one_div_le_one_div_of_le (mul_pos hf hf) (mul_le_mul hge hge hf.le (hf.le.trans hge))

/-- Above the floor, `splitWeight k R = 4 (2 k + 1) * measuredEdgeWeight rttFloor R`. -/
theorem splitWeight_eq_mul_measuredEdgeWeight {K : Type} [Field K] [LinearOrder K]
    {rttFloor R : K} (k : K) (hle : rttFloor ≤ R) :
    splitWeight k R = 4 * (2 * k + 1) * measuredEdgeWeight rttFloor R := by
  rw [measuredEdgeWeight_eq_inv_sq hle, splitWeight, mul_one_div]

/-- **General-graph misspecified-weight Graph-BLUE variance bound (`linVariance_misspecified_le`):**
if `c_lo * w e ≤ w' e ≤ c_hi * w e` (`0 < c_lo`) relative to true inverse-variance weights `w`,
then the `w'`-weighted BLUE has true variance at most `(c_hi / c_lo)` times the optimal `w`-BLUE
variance. Any global constant rescaling (`c_lo = c_hi`) incurs zero variance penalty. -/
theorem linVariance_misspecified_le {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (src tgt : E → H) (r : H) {w w' : E → ℝ} (hw : ∀ e, 0 < w e)
    {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hbounds : ∀ e, c_lo * w e ≤ w' e ∧ w' e ≤ c_hi * w e)
    {c ψ ψ' : H → ℝ} (hψ'r : ψ' r = 0)
    (hψ : ∀ v, v ≠ r → lapApply src tgt w ψ v = c v)
    (hψ' : ∀ v, v ≠ r → lapApply src tgt w' ψ' v = c v) :
    linVariance w (blueCoeff src tgt w' ψ')
      ≤ (c_hi / c_lo) * linVariance w (blueCoeff src tgt w ψ) := by
  by_cases hE : Nonempty E
  · obtain ⟨e₀⟩ := hE
    have hhi : 0 < c_hi :=
      hlo.trans_le (le_of_mul_le_mul_right ((hbounds e₀).1.trans (hbounds e₀).2) (hw e₀))
    have hw' : ∀ e, 0 < w' e := fun e => (mul_pos hlo (hw e)).trans_le (hbounds e).1
    have step1 : linVariance w (blueCoeff src tgt w' ψ')
        ≤ c_hi * linVariance w' (blueCoeff src tgt w' ψ') := by
      unfold linVariance; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [mul_div_assoc', div_le_div_iff₀ (hw e) (hw' e)]
      nlinarith [(hbounds e).2, sq_nonneg (blueCoeff src tgt w' ψ' e)]
    have step2 : linVariance w' (blueCoeff src tgt w' ψ')
        ≤ linVariance w' (blueCoeff src tgt w ψ) :=
      graphBlue_variance_le src tgt w' r hw' hψ'r hψ' (blueCoeff_unbiased src tgt w r hψ)
    have step3 : linVariance w' (blueCoeff src tgt w ψ)
        ≤ c_lo⁻¹ * linVariance w (blueCoeff src tgt w ψ) := by
      unfold linVariance; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg (blueCoeff src tgt w ψ e))
        (mul_pos hlo (hw e)) (hbounds e).1
      simpa only [div_eq_inv_mul, mul_inv, mul_assoc, mul_left_comm] using hdiv
    calc linVariance w (blueCoeff src tgt w' ψ')
        ≤ c_hi * linVariance w' (blueCoeff src tgt w' ψ') := step1
      _ ≤ c_hi * linVariance w' (blueCoeff src tgt w ψ) :=
          mul_le_mul_of_nonneg_left step2 hhi.le
      _ ≤ c_hi * (c_lo⁻¹ * linVariance w (blueCoeff src tgt w ψ)) :=
          mul_le_mul_of_nonneg_left step3 hhi.le
      _ = (c_hi / c_lo) * linVariance w (blueCoeff src tgt w ψ) := by ring
  · have h0 : ∀ a, linVariance w a = 0 := fun a =>
      Finset.sum_eq_zero fun e _ => (hE ⟨e⟩).elim
    simp [h0]

/-- Symmetric factor-`α` corollary: `α⁻¹ * w e ≤ w' e ≤ α * w e` (`0 < α`) increases true
Graph-BLUE variance by at most `α²`. -/
theorem linVariance_misspecified_le_sq {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (src tgt : E → H) (r : H) {w w' : E → ℝ} (hw : ∀ e, 0 < w e)
    {α : ℝ} (hα : 0 < α) (hbounds : ∀ e, α⁻¹ * w e ≤ w' e ∧ w' e ≤ α * w e)
    {c ψ ψ' : H → ℝ} (hψ'r : ψ' r = 0)
    (hψ : ∀ v, v ≠ r → lapApply src tgt w ψ v = c v)
    (hψ' : ∀ v, v ≠ r → lapApply src tgt w' ψ' v = c v) :
    linVariance w (blueCoeff src tgt w' ψ') ≤ α ^ 2 * linVariance w (blueCoeff src tgt w ψ) := by
  simpa only [div_inv_eq_mul, sq] using
    linVariance_misspecified_le src tgt r hw (inv_pos.mpr hα) hbounds hψ'r hψ hψ'

/-- **Measured-RTT weight ratio against unobserved `splitWeight`:**
for shapes `k ∈ [k_min, k_max]` (`0 ≤ k_min`) and measured RTT `r' ∈ [γ_lo * R, γ_hi * R]`
above `rttFloor`, `measuredEdgeWeight rttFloor r'` lies in `[c_lo * splitWeight k R,
c_hi * splitWeight k R]` with `c_hi / c_lo = ((2 k_max + 1) / (2 k_min + 1)) * (γ_hi / γ_lo)²`. -/
theorem measuredEdgeWeight_ratio_of_splitWeight {rttFloor R r' k k_min k_max γ_lo γ_hi : ℝ}
    (hR : 0 < R) (hfl : rttFloor ≤ r') (hγlo : 0 < γ_lo)
    (hr_lo : γ_lo * R ≤ r') (hr_hi : r' ≤ γ_hi * R)
    (hk0 : 0 ≤ k_min) (hk_lo : k_min ≤ k) (hk_hi : k ≤ k_max) :
    (1 / (4 * (2 * k_max + 1) * γ_hi ^ 2)) * splitWeight k R
        ≤ measuredEdgeWeight rttFloor r'
      ∧ measuredEdgeWeight rttFloor r'
        ≤ (1 / (4 * (2 * k_min + 1) * γ_lo ^ 2)) * splitWeight k R := by
  have hr' : 0 < r' := (mul_pos hγlo hR).trans_le hr_lo
  have hγhi : 0 < γ_hi := hγlo.trans_le (le_of_mul_le_mul_right (hr_lo.trans hr_hi) hR)
  have hk_pos : 0 < 2 * k + 1 := by linarith
  have hkmin_pos : 0 < 2 * k_min + 1 := by linarith
  have hkmax_pos : 0 < 2 * k_max + 1 := by linarith
  rw [measuredEdgeWeight_eq_inv_sq hfl, splitWeight]
  constructor
  · rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hr')]
    have hsq : r' ^ 2 ≤ γ_hi ^ 2 * R ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hr'.le hr_hi 2
    have h1 := mul_le_mul (show 4 * (2 * k + 1) ≤ 4 * (2 * k_max + 1) by linarith) hsq
      (sq_nonneg r') (by positivity)
    linarith
  · rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (sq_pos_of_pos hr') (by positivity)]
    have hsq : γ_lo ^ 2 * R ^ 2 ≤ r' ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (mul_pos hγlo hR).le hr_lo 2
    have h1 := mul_le_mul (show 4 * (2 * k_min + 1) ≤ 4 * (2 * k + 1) by linarith) hsq
      (by positivity) (by positivity)
    linarith

/-- **3-node triangle variance bound under measured-RTT weights.** -/
theorem triangle_measuredEdgeWeight_var_le {w₀₁ w₀₂ w₁₂ w'₀₁ w'₀₂ w'₁₂ c_lo c_hi : ℝ}
    (h01 : 0 < w₀₁) (h02 : 0 < w₀₂) (h12 : 0 < w₁₂) (hlo : 0 < c_lo)
    (hb01 : c_lo * w₀₁ ≤ w'₀₁ ∧ w'₀₁ ≤ c_hi * w₀₁)
    (hb02 : c_lo * w₀₂ ≤ w'₀₂ ∧ w'₀₂ ≤ c_hi * w₀₂)
    (hb12 : c_lo * w₁₂ ≤ w'₁₂ ∧ w'₁₂ ≤ c_hi * w₁₂) :
    linVariance (triWeights w₀₁ w₀₂ w₁₂)
        (blueCoeff triSrc triTgt (triWeights w'₀₁ w'₀₂ w'₁₂) (triPotential w'₀₁ w'₀₂ w'₁₂))
      ≤ (c_hi / c_lo) * ((w₀₁ + w₀₂) / (w₀₁ * w₀₂ + w₀₁ * w₁₂ + w₀₂ * w₁₂)) := by
  have h01' : 0 < w'₀₁ := (mul_pos hlo h01).trans_le hb01.1
  have h02' : 0 < w'₀₂ := (mul_pos hlo h02).trans_le hb02.1
  have h12' : 0 < w'₁₂ := (mul_pos hlo h12).trans_le hb12.1
  rw [← triangleBlue_var_eq h01 h02 h12]
  exact linVariance_misspecified_le triSrc triTgt 0
    (fun e => by fin_cases e <;> simp [triWeights, h01, h02, h12]) hlo
    (fun e => by fin_cases e <;> simp [triWeights, hb01, hb02, hb12])
    (by simp [triPotential])
    (lapApply_triPotential h01 h02 h12.le) (lapApply_triPotential h01' h02' h12'.le)

/-- **Exact triangle BLUE equivalence for equal-shape links:** when all three links share an
unknown shape `k ≥ 0` and min-RTTs equal `R₀₁, R₀₂, R₁₂ ≥ rttFloor`, `measuredEdgeWeight` attains
exact `splitWeight` BLUE variance and strictly beats the star estimator `1 / w₀₁ + 1 / w₀₂`. -/
theorem triangle_measuredEdgeWeight_eq_blue {rttFloor k R₀₁ R₀₂ R₁₂ : ℝ}
    (hk : 0 ≤ k) (hfl : 0 < rttFloor)
    (h01 : rttFloor ≤ R₀₁) (h02 : rttFloor ≤ R₀₂) (h12 : rttFloor ≤ R₁₂) :
    let w₀₁ := splitWeight k R₀₁
    let w₀₂ := splitWeight k R₀₂
    let w₁₂ := splitWeight k R₁₂
    let w'₀₁ := measuredEdgeWeight rttFloor R₀₁
    let w'₀₂ := measuredEdgeWeight rttFloor R₀₂
    let w'₁₂ := measuredEdgeWeight rttFloor R₁₂
    linVariance (triWeights w₀₁ w₀₂ w₁₂)
        (blueCoeff triSrc triTgt (triWeights w'₀₁ w'₀₂ w'₁₂) (triPotential w'₀₁ w'₀₂ w'₁₂))
      = (w₀₁ + w₀₂) / (w₀₁ * w₀₂ + w₀₁ * w₁₂ + w₀₂ * w₁₂)
    ∧ linVariance (triWeights w₀₁ w₀₂ w₁₂)
        (blueCoeff triSrc triTgt (triWeights w'₀₁ w'₀₂ w'₁₂) (triPotential w'₀₁ w'₀₂ w'₁₂))
      < 1 / w₀₁ + 1 / w₀₂ := by
  intro w₀₁ w₀₂ w₁₂ w'₀₁ w'₀₂ w'₁₂
  have hw01 : 0 < w₀₁ := splitWeight_pos hk (hfl.trans_le h01).ne'
  have hw02 : 0 < w₀₂ := splitWeight_pos hk (hfl.trans_le h02).ne'
  have hw12 : 0 < w₁₂ := splitWeight_pos hk (hfl.trans_le h12).ne'
  have hc : 0 < 4 * (2 * k + 1) := by linarith
  have heq01 : w'₀₁ = (4 * (2 * k + 1))⁻¹ * w₀₁ := by
    dsimp only [w₀₁, w'₀₁]; rw [splitWeight_eq_mul_measuredEdgeWeight k h01]; field_simp [hc.ne']
  have heq02 : w'₀₂ = (4 * (2 * k + 1))⁻¹ * w₀₂ := by
    dsimp only [w₀₂, w'₀₂]; rw [splitWeight_eq_mul_measuredEdgeWeight k h02]; field_simp [hc.ne']
  have heq12 : w'₁₂ = (4 * (2 * k + 1))⁻¹ * w₁₂ := by
    dsimp only [w₁₂, w'₁₂]; rw [splitWeight_eq_mul_measuredEdgeWeight k h12]; field_simp [hc.ne']
  have hle := triangle_measuredEdgeWeight_var_le hw01 hw02 hw12 (inv_pos.mpr hc)
    ⟨heq01.ge, heq01.le⟩ ⟨heq02.ge, heq02.le⟩ ⟨heq12.ge, heq12.le⟩
  rw [div_self (inv_ne_zero hc.ne'), one_mul] at hle
  have hge := triangleBlue_var_le hw01 hw02 hw12
    (blueCoeff_unbiased triSrc triTgt (triWeights w'₀₁ w'₀₂ w'₁₂) 0
      (lapApply_triPotential (measuredEdgeWeight_pos hfl R₀₁) (measuredEdgeWeight_pos hfl R₀₂)
        (measuredEdgeWeight_pos hfl R₁₂).le))
  have heq := le_antisymm hle hge
  exact ⟨heq, heq.symm ▸ triangleBlue_lt_star hw01 hw02 hw12⟩

end MeasuredWeights

/-! ## Section 4 — Pure Algebraic 1-RTT Instant Clock Bootstrap -/

section BootstrapDefs

/-- Four-stamp ping-pong edge observation between host `i` and peer `j`. -/
structure EdgeObs (K : Type*) where
  /-- Ping send timestamp on `i`'s clock (`t₁`). -/
  sendTime : K
  /-- Ping kernel arrival timestamp on `j`'s clock (`t₂`). -/
  replyRecvTime : K
  /-- Pong send timestamp on `j`'s clock (`t₃`). -/
  replySendTime : K
  /-- Pong kernel arrival timestamp on `i`'s clock (`t₄`). -/
  recvTime : K
  deriving DecidableEq

namespace EdgeObs

variable {K : Type*} [Field K]

/-- Reply hold time on `j`'s clock: `replySendTime - replyRecvTime`. -/
def replyLag (x : EdgeObs K) : K := x.replySendTime - x.replyRecvTime

/-- Measured round-trip time: `(recvTime - sendTime) - (replySendTime - replyRecvTime)`. -/
def rtt (x : EdgeObs K) : K := (x.recvTime - x.sendTime) - (x.replySendTime - x.replyRecvTime)

/-- Midpoint offset estimate of `C_j - C_i`:
`((replyRecvTime - sendTime) + (replySendTime - recvTime)) / 2`. -/
def offsetEst (x : EdgeObs K) : K :=
  ((x.replyRecvTime - x.sendTime) + (x.replySendTime - x.recvTime)) / 2

/-- Midpoint time tag on `i`'s clock: `(sendTime + recvTime) / 2`. -/
def midTime (x : EdgeObs K) : K := (x.sendTime + x.recvTime) / 2

/-- Conversion to `ClockBlueRbs.ExchangeStamps`. -/
def toExchangeStamps (x : EdgeObs K) : ExchangeStamps K :=
  ⟨x.sendTime, x.replyRecvTime, x.replySendTime, x.recvTime⟩

/-- Conversion from `ClockBlueRbs.ExchangeStamps`. -/
def ofExchangeStamps (s : ExchangeStamps K) : EdgeObs K := ⟨s.s₁, s.a₁, s.s₂, s.a₂⟩

end EdgeObs

/-- Clock edge estimate supporting 1-RTT instant bootstrap (`hasSlope = false`, `slope = 0`)
and two-window frequency tracking (`hasSlope = true`). -/
structure BootstrapEdgeEst (K : Type*) where
  /-- Offset estimate of `C_j - C_i` at clock reading `ref` on `i`'s clock. -/
  offset : K
  /-- Estimated relative clock-rate skew; `0` in 1-RTT bootstrap mode. -/
  slope : K
  /-- Reference reading on `i`'s clock (`best.midTime`). -/
  ref : K
  /-- Measured minimum round-trip time of the selected sample (for `measuredEdgeWeight`). -/
  minRtt : K
  /-- `true` in two-window frequency-tracking mode; `false` in 1-RTT bootstrap mode. -/
  hasSlope : Bool
  deriving DecidableEq

/-- Evaluate a `BootstrapEdgeEst` at reading `now` on `i`'s clock. -/
def BootstrapEdgeEst.evalAt {K : Type*} [Ring K] (e : BootstrapEdgeEst K) (now : K) : K :=
  e.offset + e.slope * (now - e.ref)

section SelectBootstrap

variable {K : Type*} [Field K] [LinearOrder K]

/-- Whether an edge observation has reply lag in `[0, maxReplyLag]`. -/
def replyLagValid (maxReplyLag : K) (x : EdgeObs K) : Bool :=
  decide (0 ≤ x.replyLag ∧ x.replyLag ≤ maxReplyLag)

/-- Select a valid observation of minimum measured RTT, or `none` when none is valid. -/
def selectMinRtt (maxReplyLag : K) (xs : List (EdgeObs K)) : Option (EdgeObs K) :=
  (xs.filter (replyLagValid maxReplyLag)).argmin EdgeObs.rtt

/-- Specification of `selectMinRtt`: returns a valid member of least measured RTT. -/
theorem selectMinRtt_spec {maxReplyLag : K} {xs : List (EdgeObs K)} {x : EdgeObs K}
    (h : x ∈ selectMinRtt maxReplyLag xs) :
    x ∈ xs ∧ replyLagValid maxReplyLag x = true
      ∧ ∀ y ∈ xs, replyLagValid maxReplyLag y = true → x.rtt ≤ y.rtt := by
  have hmem := List.argmin_mem h
  refine ⟨List.mem_of_mem_filter hmem, (List.mem_filter.1 hmem).2, fun y hy hok => ?_⟩
  exact not_lt.1 (List.not_lt_of_mem_argmin (List.mem_filter.2 ⟨hy, hok⟩) h)

/-- Any list holding at least one valid observation produces `some` under `selectMinRtt`. -/
theorem selectMinRtt_isSome {maxReplyLag : K} {xs : List (EdgeObs K)} {c : EdgeObs K}
    (hc : c ∈ xs) (hok : replyLagValid maxReplyLag c = true) :
    ∃ x, selectMinRtt maxReplyLag xs = some x := by
  unfold selectMinRtt
  cases h : (xs.filter (replyLagValid maxReplyLag)).argmin EdgeObs.rtt with
  | none =>
    exact absurd (List.argmin_eq_none.1 h) (List.ne_nil_of_mem (List.mem_filter.2 ⟨hc, hok⟩))
  | some x => exact ⟨x, rfl⟩

/-- **1-RTT instant bootstrap + two-window frequency-tracking edge estimator
(`bootstrapEdgeEst`):** uses two-window slope + offset when both windows have valid samples
with `0 < new.midTime - old.midTime`; otherwise immediately bootstraps (`slope = 0`) from a
single valid sample in `newWindow` (or `oldWindow`); returns `none` only if both lack samples. -/
def bootstrapEdgeEst (maxReplyLag : K) (oldWindow newWindow : List (EdgeObs K)) :
    Option (BootstrapEdgeEst K) :=
  match selectMinRtt maxReplyLag oldWindow, selectMinRtt maxReplyLag newWindow with
  | some o, some n =>
      if 0 < n.midTime - o.midTime then
        some ⟨n.offsetEst, (n.offsetEst - o.offsetEst) / (n.midTime - o.midTime),
          n.midTime, n.rtt, true⟩
      else
        some ⟨n.offsetEst, 0, n.midTime, n.rtt, false⟩
  | none, some n => some ⟨n.offsetEst, 0, n.midTime, n.rtt, false⟩
  | some o, none => some ⟨o.offsetEst, 0, o.midTime, o.rtt, false⟩
  | none, none => none

/-- A single valid observation in `newWindow` suffices for `bootstrapEdgeEst` to return `some`. -/
theorem bootstrapEdgeEst_isSome_of_new {maxReplyLag : K}
    {oldWindow newWindow : List (EdgeObs K)} {c : EdgeObs K}
    (hc : c ∈ newWindow) (hok : replyLagValid maxReplyLag c = true) :
    ∃ e, bootstrapEdgeEst maxReplyLag oldWindow newWindow = some e := by
  obtain ⟨n, hn⟩ := selectMinRtt_isSome hc hok
  unfold bootstrapEdgeEst; rw [hn]
  cases selectMinRtt maxReplyLag oldWindow with
  | none => exact ⟨_, rfl⟩
  | some o => dsimp only; split_ifs <;> exact ⟨_, rfl⟩

/-- A single valid observation in `oldWindow` suffices for `bootstrapEdgeEst` to return `some`. -/
theorem bootstrapEdgeEst_isSome_of_old {maxReplyLag : K}
    {oldWindow newWindow : List (EdgeObs K)} {c : EdgeObs K}
    (hc : c ∈ oldWindow) (hok : replyLagValid maxReplyLag c = true) :
    ∃ e, bootstrapEdgeEst maxReplyLag oldWindow newWindow = some e := by
  obtain ⟨o, ho⟩ := selectMinRtt_isSome hc hok
  unfold bootstrapEdgeEst; rw [ho]
  cases selectMinRtt maxReplyLag newWindow with
  | none => exact ⟨_, rfl⟩
  | some n => dsimp only; split_ifs <;> exact ⟨_, rfl⟩

/-- In the two-window branch, `evalAt` matches `ClockBlueRbs.twoWindowOffsetEst` identically. -/
theorem bootstrapEdgeEst_twoWindow_evalAt {maxReplyLag : K}
    {oldWindow newWindow : List (EdgeObs K)} {o n : EdgeObs K}
    (ho : selectMinRtt maxReplyLag oldWindow = some o)
    (hn : selectMinRtt maxReplyLag newWindow = some n)
    (hsep : 0 < n.midTime - o.midTime) (now : K) :
    ∃ e, bootstrapEdgeEst maxReplyLag oldWindow newWindow = some e
      ∧ e.hasSlope = true
      ∧ e.slope = twoWindowRateEst o.toExchangeStamps n.toExchangeStamps
      ∧ e.evalAt now = twoWindowOffsetEst o.toExchangeStamps n.toExchangeStamps now := by
  refine ⟨⟨n.offsetEst, (n.offsetEst - o.offsetEst) / (n.midTime - o.midTime),
      n.midTime, n.rtt, true⟩, ?_, rfl, rfl, rfl⟩
  unfold bootstrapEdgeEst; rw [ho, hn]; dsimp only; rw [ite_eq_left hsep]

/-- In the 1-RTT bootstrap branch (`oldWindow` empty/invalid), `evalAt` returns `n.offsetEst`. -/
theorem bootstrapEdgeEst_single_new_evalAt {maxReplyLag : K}
    {oldWindow newWindow : List (EdgeObs K)} {n : EdgeObs K}
    (ho : selectMinRtt maxReplyLag oldWindow = none)
    (hn : selectMinRtt maxReplyLag newWindow = some n) (now : K) :
    ∃ e, bootstrapEdgeEst maxReplyLag oldWindow newWindow = some e
      ∧ e.hasSlope = false ∧ e.slope = 0 ∧ e.ref = n.midTime ∧ e.minRtt = n.rtt
      ∧ e.evalAt now = n.offsetEst := by
  refine ⟨⟨n.offsetEst, 0, n.midTime, n.rtt, false⟩, ?_, rfl, rfl, rfl, rfl, by
    simp [BootstrapEdgeEst.evalAt]⟩
  unfold bootstrapEdgeEst; rw [ho, hn]

end SelectBootstrap

end BootstrapDefs

/-! ### Exact Error Bounds for Both 1-RTT Bootstrap and Two-Window Branches -/

section BootstrapBounds

/-- The four stamps of a true-time `ProbeExchange` on clocks `Ci`, `Cj`, as an `EdgeObs ℝ`. -/
def probeToEdgeObs (Ci Cj : Clock) (x : ProbeExchange) : EdgeObs ℝ :=
  ⟨Ci.read x.sendI, Cj.read (x.sendI + x.fwd), Cj.read x.sendJ, Ci.read (x.sendJ + x.bwd)⟩

/-- **Relative clock-rate Lipschitz bound (`abs_offset_sub_le_of_relRate`):**
if `|ρj(z) - ρi(z)| ≤ s_max * ρi(z)` everywhere, then
`|(C_j(a) - C_i(a)) - (C_j(b) - C_i(b))| ≤ s_max * |C_i(a) - C_i(b)|`. -/
theorem abs_offset_sub_le_of_relRate {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {s_max : ℝ}
    (hi : ∀ z, HasDerivAt Ci.read (ρi z) z) (hj : ∀ z, HasDerivAt Cj.read (ρj z) z)
    (hs : ∀ z, |ρj z - ρi z| ≤ s_max * ρi z) (a b : ℝ) :
    |(Cj.read a - Ci.read a) - (Cj.read b - Ci.read b)| ≤ s_max * |Ci.read a - Ci.read b| := by
  have hlt : ∀ x y : ℝ, y < x →
      |(Cj.read x - Ci.read x) - (Cj.read y - Ci.read y)| ≤ s_max * (Ci.read x - Ci.read y) := by
    intro x y hyx
    have hm : ∀ (g g' : ℝ → ℝ), (∀ z, HasDerivAt g (g' z) z) → (∀ z, 0 ≤ g' z) → g y ≤ g x :=
      fun g g' hg hnn => by
        obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g g' hyx
          (fun z _ => (hg z).continuousAt.continuousWithinAt) (fun z _ => hg z)
        have hdiv : 0 ≤ (g x - g y) / (x - y) := hc ▸ hnn c
        have := (div_nonneg_iff.mp hdiv).resolve_right (fun h => by linarith)
        linarith
    have h1 := hm (fun z => s_max * Ci.read z - (Cj.read z - Ci.read z))
      (fun z => s_max * ρi z - (ρj z - ρi z))
      (fun z => ((hi z).const_mul s_max).sub ((hj z).sub (hi z)))
      (fun z => by linarith [(abs_le.mp (hs z)).2])
    have h2 := hm (fun z => s_max * Ci.read z + (Cj.read z - Ci.read z))
      (fun z => s_max * ρi z + (ρj z - ρi z))
      (fun z => ((hi z).const_mul s_max).add ((hj z).sub (hi z)))
      (fun z => by linarith [(abs_le.mp (hs z)).1])
    rw [abs_le]; constructor <;> linarith
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Ci.strictMono.monotone hba.le))]; exact hlt a b hba
  · simp
  · rw [abs_sub_comm (Cj.read a - Ci.read a), abs_sub_comm (Ci.read a),
      abs_of_nonneg (sub_nonneg.mpr (Ci.strictMono.monotone hab.le))]
    exact hlt b a hab

/-- **Log-rate relative skew bound (`relRate_of_logRate`):** if `|ℓi z|, |ℓj z| ≤ κ₀`, then
`|exp (ℓj z) - exp (ℓi z)| ≤ (exp (2 * κ₀) - 1) * exp (ℓi z)`. -/
theorem relRate_of_logRate {ℓi ℓj : ℝ → ℝ} {κ₀ : ℝ}
    (hi : ∀ z, |ℓi z| ≤ κ₀) (hj : ∀ z, |ℓj z| ≤ κ₀) (z : ℝ) :
    |Real.exp (ℓj z) - Real.exp (ℓi z)| ≤ (Real.exp (2 * κ₀) - 1) * Real.exp (ℓi z) := by
  have hpi : 0 < Real.exp (ℓi z) := Real.exp_pos _
  have hdiff : |ℓj z - ℓi z| ≤ 2 * κ₀ :=
    (abs_sub (ℓj z) (ℓi z)).trans (by linarith [hi z, hj z])
  have hbd := abs_le.mp hdiff
  have hup : Real.exp (ℓj z - ℓi z) ≤ Real.exp (2 * κ₀) := Real.exp_le_exp.mpr hbd.2
  have hlo : Real.exp (-(2 * κ₀)) ≤ Real.exp (ℓj z - ℓi z) := Real.exp_le_exp.mpr hbd.1
  have hrec : 2 ≤ Real.exp (2 * κ₀) + Real.exp (-(2 * κ₀)) := by
    have hmul : Real.exp (2 * κ₀) * Real.exp (-(2 * κ₀)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp (2 * κ₀) - 1), Real.exp_pos (2 * κ₀)]
  have hsub : Real.exp (ℓj z) - Real.exp (ℓi z) =
      (Real.exp (ℓj z - ℓi z) - 1) * Real.exp (ℓi z) := by
    rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel]
  rw [hsub, abs_mul, abs_of_pos hpi]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hpi.le

/-- **Relative skew bound from `RateBounds` (`relRate_of_rateBounds`):**
`|ρj z - ρi z| ≤ (2 * κ / (1 - κ)) * ρi z`. -/
theorem relRate_of_rateBounds {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1) (z : ℝ) :
    |ρj z - ρi z| ≤ (2 * κ / (1 - κ)) * ρi z := by
  have h1κ : 0 < 1 - κ := by linarith
  have hκ0 := hi.kappa_nonneg
  have hρi_lo : 1 - κ ≤ ρi z := by linarith [(abs_le.mp (hi.abs_rate_sub_one_le z)).1]
  have hdiff : |ρj z - ρi z| ≤ 2 * κ := by
    calc |ρj z - ρi z| = |(ρj z - 1) - (ρi z - 1)| := by congr 1; ring
      _ ≤ |ρj z - 1| + |ρi z - 1| := abs_sub _ _
      _ ≤ 2 * κ := by linarith [hj.abs_rate_sub_one_le z, hi.abs_rate_sub_one_le z]
  calc |ρj z - ρi z| ≤ 2 * κ := hdiff
    _ = (2 * κ / (1 - κ)) * (1 - κ) := by field_simp [h1κ.ne']
    _ ≤ (2 * κ / (1 - κ)) * ρi z := mul_le_mul_of_nonneg_left hρi_lo (by positivity)

private theorem half_diff_le_of_slack {f b bF bB δ : ℝ} (hf : bF ≤ f) (hb : bB ≤ b)
    (hslack : (f - bF) + (b - bB) ≤ δ) :
    |(f - b) / 2| ≤ |(bF - bB) / 2| + δ / 2 := by
  have hd : |(f - b) - (bF - bB)| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |((f - b) - (bF - bB)) / 2| ≤ δ / 2 := by rw [abs_div, abs_two]; linarith
  calc |(f - b) / 2| = |(bF - bB) / 2 + ((f - b) - (bF - bB)) / 2| := by congr 1; ring
    _ ≤ |(bF - bB) / 2| + |((f - b) - (bF - bB)) / 2| := abs_add_le _ _
    _ ≤ |(bF - bB) / 2| + δ / 2 := by linarith

/-- **1-RTT algebraic bootstrap error bound (`bootstrap_offsetEst_error_le`):**
for any clocks satisfying `|(C_j(a) - C_i(a)) - (C_j(b) - C_i(b))| ≤ s_max * |C_i(a) - C_i(b)|`
and any causal exchange `x` with least-delay asymmetry `(bF_i - bB_i) / 2` and round-trip slack
`≤ δ_rtt` on `i`'s clock, at `now = C_i(t)` with `|now - obs.midTime| ≤ Δt`, the offset error is
at most `|(bF_i - bB_i) / 2| + δ_rtt / 2 + s_max * (Δt + (obs.rtt + obs.replyLag) / 2)`. -/
theorem bootstrap_offsetEst_error_le {Ci Cj : Clock} {s_max : ℝ} (hs0 : 0 ≤ s_max)
    (hrel : ∀ a b, |(Cj.read a - Ci.read a) - (Cj.read b - Ci.read b)|
      ≤ s_max * |Ci.read a - Ci.read b|)
    {x : ProbeExchange} (hf : 0 ≤ x.fwd) (hb : 0 ≤ x.bwd) (hhold : x.sendI + x.fwd ≤ x.sendJ)
    {bF_i bB_i δ_rtt Δt t : ℝ}
    (hf_ge : bF_i ≤ Ci.read (x.sendI + x.fwd) - Ci.read x.sendI)
    (hb_ge : bB_i ≤ Ci.read (x.sendJ + x.bwd) - Ci.read x.sendJ)
    (hslack : (Ci.read (x.sendI + x.fwd) - Ci.read x.sendI - bF_i)
      + (Ci.read (x.sendJ + x.bwd) - Ci.read x.sendJ - bB_i) ≤ δ_rtt)
    (hΔt : |Ci.read t - (probeToEdgeObs Ci Cj x).midTime| ≤ Δt) :
    let obs := probeToEdgeObs Ci Cj x
    |obs.offsetEst - (Cj.read t - Ci.read t)|
      ≤ |(bF_i - bB_i) / 2| + δ_rtt / 2 + s_max * (Δt + (obs.rtt + obs.replyLag) / 2) := by
  intro obs
  set f_i := Ci.read (x.sendI + x.fwd) - Ci.read x.sendI
  set b_i := Ci.read (x.sendJ + x.bwd) - Ci.read x.sendJ
  set D := fun z => Cj.read z - Ci.read z
  have hid : obs.offsetEst - D t =
      (f_i - b_i) / 2 + ((D (x.sendI + x.fwd) - D t) + (D x.sendJ - D t)) / 2 := by
    simp only [obs, probeToEdgeObs, EdgeObs.offsetEst, f_i, b_i, D]; ring
  have hspan : obs.recvTime - obs.sendTime = obs.rtt + obs.replyLag := by
    simp only [obs, EdgeObs.rtt, EdgeObs.replyLag]; ring
  have hmid_le : ∀ z, x.sendI ≤ z → z ≤ x.sendJ + x.bwd →
      |D z - D t| ≤ s_max * (Δt + (obs.rtt + obs.replyLag) / 2) := fun z hlo hhi => by
    have hm : |Ci.read z - obs.midTime| ≤ (obs.rtt + obs.replyLag) / 2 := by
      have c1 := Ci.strictMono.monotone hlo; have c2 := Ci.strictMono.monotone hhi
      rw [← hspan]; simp only [obs, probeToEdgeObs, EdgeObs.midTime]
      rw [abs_le]; constructor <;> linarith
    refine (hrel z t).trans (mul_le_mul_of_nonneg_left ?_ hs0)
    calc |Ci.read z - Ci.read t|
        = |(Ci.read z - obs.midTime) - (Ci.read t - obs.midTime)| := by congr 1; ring
      _ ≤ |Ci.read z - obs.midTime| + |Ci.read t - obs.midTime| := abs_sub _ _
      _ ≤ Δt + (obs.rtt + obs.replyLag) / 2 := by linarith
  have hD1 := hmid_le (x.sendI + x.fwd) (by linarith) (by linarith)
  have hD2 := hmid_le x.sendJ (by linarith) (by linarith)
  have hDavg : |((D (x.sendI + x.fwd) - D t) + (D x.sendJ - D t)) / 2|
      ≤ s_max * (Δt + (obs.rtt + obs.replyLag) / 2) := by
    rw [abs_div, abs_two]
    linarith [abs_add_le (D (x.sendI + x.fwd) - D t) (D x.sendJ - D t)]
  rw [hid]
  linarith [abs_add_le ((f_i - b_i) / 2) (((D (x.sendI + x.fwd) - D t) + (D x.sendJ - D t)) / 2),
    half_diff_le_of_slack hf_ge hb_ge hslack]

/-- **Zero-reply-lag 1-RTT bootstrap error bound (`bootstrap_offsetEst_error_le_zeroLag`):**
when `obs.replyLag = 0`, the 1-RTT offset error is at most
`|(bF_i - bB_i) / 2| + δ_rtt / 2 + s_max * (Δt + obs.rtt / 2)`. -/
theorem bootstrap_offsetEst_error_le_zeroLag {Ci Cj : Clock} {s_max : ℝ} (hs0 : 0 ≤ s_max)
    (hrel : ∀ a b, |(Cj.read a - Ci.read a) - (Cj.read b - Ci.read b)|
      ≤ s_max * |Ci.read a - Ci.read b|)
    {x : ProbeExchange} (hf : 0 ≤ x.fwd) (hb : 0 ≤ x.bwd) (hhold : x.sendI + x.fwd ≤ x.sendJ)
    (hlag0 : (probeToEdgeObs Ci Cj x).replyLag = 0)
    {bF_i bB_i δ_rtt Δt t : ℝ}
    (hf_ge : bF_i ≤ Ci.read (x.sendI + x.fwd) - Ci.read x.sendI)
    (hb_ge : bB_i ≤ Ci.read (x.sendJ + x.bwd) - Ci.read x.sendJ)
    (hslack : (Ci.read (x.sendI + x.fwd) - Ci.read x.sendI - bF_i)
      + (Ci.read (x.sendJ + x.bwd) - Ci.read x.sendJ - bB_i) ≤ δ_rtt)
    (hΔt : |Ci.read t - (probeToEdgeObs Ci Cj x).midTime| ≤ Δt) :
    let obs := probeToEdgeObs Ci Cj x
    |obs.offsetEst - (Cj.read t - Ci.read t)|
      ≤ |(bF_i - bB_i) / 2| + δ_rtt / 2 + s_max * (Δt + obs.rtt / 2) := by
  simpa only [hlag0, add_zero] using
    bootstrap_offsetEst_error_le hs0 hrel hf hb hhold hf_ge hb_ge hslack hΔt

/-- **Constant-rate 1-RTT bootstrap error bound (`bootstrap_offsetEst_error_le_linear`):**
for affine clocks `C_i(τ) = c_i + r_i τ` and `C_j(τ) = c_j + r_j τ` (`0 < r_i`,
`|r_j / r_i - 1| ≤ s_max`), reply hold cancels identically for arbitrary hold times. -/
theorem bootstrap_offsetEst_error_le_linear {c_i c_j r_i r_j s_max : ℝ}
    (hri : 0 < r_i) (hs : |r_j / r_i - 1| ≤ s_max)
    {sendI fwd sendJ bwd bF_i bB_i δ_rtt Δt t : ℝ} (hf : 0 ≤ fwd) (hb : 0 ≤ bwd)
    (hf_ge : bF_i ≤ r_i * fwd) (hb_ge : bB_i ≤ r_i * bwd)
    (hslack : (r_i * fwd - bF_i) + (r_i * bwd - bB_i) ≤ δ_rtt)
    (hΔt : |(c_i + r_i * t) - ((c_i + r_i * sendI) + (c_i + r_i * (sendJ + bwd))) / 2| ≤ Δt) :
    let obs : EdgeObs ℝ := ⟨c_i + r_i * sendI, c_j + r_j * (sendI + fwd),
      c_j + r_j * sendJ, c_i + r_i * (sendJ + bwd)⟩
    |obs.offsetEst - ((c_j + r_j * t) - (c_i + r_i * t))|
      ≤ |(bF_i - bB_i) / 2| + δ_rtt / 2 + s_max * (Δt + (r_i * fwd + r_i * bwd) / 2) := by
  intro obs
  have hs0 : 0 ≤ s_max := (abs_nonneg _).trans hs
  set s := r_j / r_i - 1
  have hrj : r_j = (1 + s) * r_i := by simp only [s]; field_simp [hri.ne']; ring
  have hid : obs.offsetEst - ((c_j + r_j * t) - (c_i + r_i * t)) =
      (r_i * fwd - r_i * bwd) / 2 + s * (obs.midTime - (c_i + r_i * t))
        + s * ((r_i * fwd - r_i * bwd) / 2) := by
    simp only [obs, EdgeObs.offsetEst, EdgeObs.midTime, hrj]; ring
  have hdiff_le : |(r_i * fwd - r_i * bwd) / 2| ≤ (r_i * fwd + r_i * bwd) / 2 := by
    rw [abs_div, abs_two]
    have : |r_i * fwd - r_i * bwd| ≤ r_i * fwd + r_i * bwd :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    linarith
  have hm1 : |s * (obs.midTime - (c_i + r_i * t))| ≤ s_max * Δt := by
    rw [abs_mul, abs_sub_comm obs.midTime]
    exact mul_le_mul hs hΔt (abs_nonneg _) hs0
  have hm2 : |s * ((r_i * fwd - r_i * bwd) / 2)| ≤ s_max * ((r_i * fwd + r_i * bwd) / 2) := by
    rw [abs_mul]; exact mul_le_mul hs hdiff_le (abs_nonneg _) hs0
  rw [hid]
  have htri := abs_add_three ((r_i * fwd - r_i * bwd) / 2) (s * (obs.midTime - (c_i + r_i * t)))
    (s * ((r_i * fwd - r_i * bwd) / 2))
  linarith [half_diff_le_of_slack hf_ge hb_ge hslack]

private theorem offset_error_of_decomp {Ci Cj : Clock} {κ L δ bF bB exc τ : ℝ}
    (hκ0 : 0 ≤ κ) {x : ProbeExchange} (hex : |(x.fwd - x.bwd) - (bF - bB)| ≤ exc)
    (hdec : |(x.stamps Ci Cj).offset - (Cj.read τ - Ci.read τ) - (x.fwd - x.bwd) / 2|
      ≤ κ * |x.fwd - x.bwd| / 2 + L * δ ^ 2 / (2 * (1 - κ))) :
    |(x.stamps Ci Cj).offset - (Cj.read τ - Ci.read τ - asymOffset bF bB)|
      ≤ exc / 2 + κ * (|bF - bB| + exc) / 2 + L * δ ^ 2 / (2 * (1 - κ)) := by
  have hd : |x.fwd - x.bwd| ≤ |bF - bB| + exc := by
    calc |x.fwd - x.bwd| = |((x.fwd - x.bwd) - (bF - bB)) + (bF - bB)| := by congr 1; ring
      _ ≤ |(x.fwd - x.bwd) - (bF - bB)| + |bF - bB| := abs_add_le _ _
      _ ≤ |bF - bB| + exc := by linarith
  have hsplit : (x.stamps Ci Cj).offset - (Cj.read τ - Ci.read τ - asymOffset bF bB) =
      ((x.stamps Ci Cj).offset - (Cj.read τ - Ci.read τ) - (x.fwd - x.bwd) / 2)
        + ((x.fwd - x.bwd) - (bF - bB)) / 2 := by unfold asymOffset; ring
  rw [hsplit]
  have h1 := abs_add_le ((x.stamps Ci Cj).offset - (Cj.read τ - Ci.read τ) - (x.fwd - x.bwd) / 2)
    (((x.fwd - x.bwd) - (bF - bB)) / 2)
  have h2 : |((x.fwd - x.bwd) - (bF - bB)) / 2| ≤ exc / 2 := by
    rw [abs_div, abs_two]; linarith
  have h3 : κ * |x.fwd - x.bwd| ≤ κ * (|bF - bB| + exc) := mul_le_mul_of_nonneg_left hd hκ0
  linarith

/-- **1-RTT bootstrap error bound under `ClockBlueRbs.RateBounds`:** against the asymmetric
target `C_j(t) - C_i(t) - asymOffset bF bB`, error is at most
`δ_rtt / 2 + κ (|bF - bB| + δ_rtt) / 2 + L δ² / (2 (1 - κ)) + s_max * Δt`. -/
theorem bootstrap_offsetEst_error_le_of_rateBounds {Ci Cj : Clock} {ρi ρj : ℝ → ℝ}
    {κ L δ bF bB δ_rtt s_max Δt t : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    (hs0 : 0 ≤ s_max) (hs : ∀ z, |ρj z - ρi z| ≤ s_max * ρi z)
    {x : ProbeExchange} (hx : x.WellFormed δ) (he : |(x.fwd - x.bwd) - (bF - bB)| ≤ δ_rtt)
    (hΔt : |Ci.read t - (probeToEdgeObs Ci Cj x).midTime| ≤ Δt) :
    |(probeToEdgeObs Ci Cj x).offsetEst - (Cj.read t - Ci.read t - asymOffset bF bB)|
      ≤ δ_rtt / 2 + κ * (|bF - bB| + δ_rtt) / 2 + L * δ ^ 2 / (2 * (1 - κ)) + s_max * Δt := by
  obtain ⟨τ, -, hCτ, hdecomp⟩ := ProbeExchange.exists_offset_decomp hi hj hκ hx
  have h1 := offset_error_of_decomp hi.kappa_nonneg he hdecomp
  have h2 : |(Cj.read τ - Ci.read τ) - (Cj.read t - Ci.read t)| ≤ s_max * Δt := by
    have hrel := abs_offset_sub_le_of_relRate hi.hasDerivAt hj.hasDerivAt hs τ t
    have htag : Ci.read τ = (probeToEdgeObs Ci Cj x).midTime := hCτ
    have hdist : |Ci.read τ - Ci.read t| ≤ Δt := by
      rw [htag, abs_sub_comm]; exact hΔt
    exact hrel.trans (mul_le_mul_of_nonneg_left hdist hs0)
  have hsplit : (probeToEdgeObs Ci Cj x).offsetEst - (Cj.read t - Ci.read t - asymOffset bF bB) =
      ((x.stamps Ci Cj).offset - (Cj.read τ - Ci.read τ - asymOffset bF bB))
        + ((Cj.read τ - Ci.read τ) - (Cj.read t - Ci.read t)) := by
    simp only [probeToEdgeObs, EdgeObs.offsetEst, ProbeExchange.stamps, ExchangeStamps.offset]; ring
  rw [hsplit]
  linarith [abs_add_le ((x.stamps Ci Cj).offset - (Cj.read τ - Ci.read τ - asymOffset bF bB))
    ((Cj.read τ - Ci.read τ) - (Cj.read t - Ci.read t))]

/-! ### Selected-sample bounds for `bootstrapEdgeEst` (both 1-RTT and two-window branches) -/

/-- Excess-delay bound for the min-RTT selected observation with reply lag in `[0, maxLag]`. -/
noncomputable def bootstrapExcess (κ bF bB ε maxLag : ℝ) : ℝ :=
  ((1 + κ) * ε + 2 * κ * (bF + bB) + 4 * κ * maxLag / (1 - κ)) / (1 - κ)

/-- Exchange-span bound for the min-RTT selected observation with reply lag in `[0, maxLag]`. -/
noncomputable def bootstrapSpan (κ bF bB ε maxLag : ℝ) : ℝ :=
  bF + bB + bootstrapExcess κ bF bB ε maxLag + maxLag / (1 - κ)

private theorem read_sub_bounds {C : Clock} {ρ : ℝ → ℝ} {κ L : ℝ} (h : RateBounds C ρ κ L)
    {x y : ℝ} (hxy : y ≤ x) :
    (1 - κ) * (x - y) ≤ C.read x - C.read y ∧ C.read x - C.read y ≤ (1 + κ) * (x - y) := by
  have h1 := h.abs_read_sub_sub_le x y
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h1
  have h2 := abs_le.mp h1; constructor <;> nlinarith [h2.1, h2.2]

/-- **Selected min-RTT observation is short and nearly clean (`selectMinRtt_good`).** -/
theorem selectMinRtt_good {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    {w : List ProbeExchange} {bF bB ε maxLag : ℝ}
    (hleast : ∀ x ∈ w, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean : ∃ c ∈ w, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    {xs : EdgeObs ℝ}
    (hsel : selectMinRtt maxLag (w.map (probeToEdgeObs Ci Cj)) = some xs) :
    ∃ y ∈ w, probeToEdgeObs Ci Cj y = xs ∧ y.WellFormed (bootstrapSpan κ bF bB ε maxLag)
      ∧ |(y.fwd - y.bwd) - (bF - bB)| ≤ bootstrapExcess κ bF bB ε maxLag := by
  have hκ0 := hi.kappa_nonneg; have hu : 0 < 1 - κ := by linarith
  obtain ⟨hxs, hok, hmin⟩ := selectMinRtt_spec (Option.mem_def.2 hsel)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxs
  obtain ⟨c, hc, hcε, hcok⟩ := hclean
  have hle := hmin _ (List.mem_map.2 ⟨c, hc, rfl⟩) hcok
  have hok' : 0 ≤ Cj.read y.sendJ - Cj.read (y.sendI + y.fwd)
      ∧ Cj.read y.sendJ - Cj.read (y.sendI + y.fwd) ≤ maxLag := by
    simpa [replyLagValid, probeToEdgeObs, EdgeObs.replyLag] using hok
  have hcok' : 0 ≤ Cj.read c.sendJ - Cj.read (c.sendI + c.fwd)
      ∧ Cj.read c.sendJ - Cj.read (c.sendI + c.fwd) ≤ maxLag := by
    simpa [replyLagValid, probeToEdgeObs, EdgeObs.replyLag] using hcok
  have hyl := hleast y hy; have hcl := hleast c hc
  have hholdy : y.sendI + y.fwd ≤ y.sendJ := Cj.strictMono.le_iff_le.1 (by linarith [hok'.1])
  have hholdc : c.sendI + c.fwd ≤ c.sendJ := Cj.strictMono.le_iff_le.1 (by linarith [hcok'.1])
  have hHy : y.sendJ - (y.sendI + y.fwd) ≤ maxLag / (1 - κ) := by
    rw [le_div_iff₀ hu]; nlinarith [(read_sub_bounds hj hholdy).1, hok'.2]
  have hHc : c.sendJ - (c.sendI + c.fwd) ≤ maxLag / (1 - κ) := by
    rw [le_div_iff₀ hu]; nlinarith [(read_sub_bounds hj hholdc).1, hcok'.2]
  have hIy := read_sub_bounds hi (x := y.sendJ + y.bwd) (y := y.sendI) (by linarith [hyl.1, hyl.2])
  have hJy := read_sub_bounds hj hholdy
  have hIc := read_sub_bounds hi (x := c.sendJ + c.bwd) (y := c.sendI) (by linarith [hcl.1, hcl.2])
  have hJc := read_sub_bounds hj hholdc
  have hmy : (1 - κ) * (y.fwd + y.bwd) - 2 * κ * (y.sendJ - (y.sendI + y.fwd))
      ≤ (probeToEdgeObs Ci Cj y).rtt := by
    simp only [probeToEdgeObs, EdgeObs.rtt]; nlinarith [hIy.1, hJy.2]
  have hmc : (probeToEdgeObs Ci Cj c).rtt
      ≤ (1 + κ) * (c.fwd + c.bwd) + 2 * κ * (c.sendJ - (c.sendI + c.fwd)) := by
    simp only [probeToEdgeObs, EdgeObs.rtt]; nlinarith [hIc.2, hJc.1]
  have hsum : (1 - κ) * (y.fwd + y.bwd)
      ≤ (1 + κ) * (bF + bB + ε) + 4 * κ * (maxLag / (1 - κ)) := by
    have h1 := mul_le_mul_of_nonneg_left hHy hκ0
    have h2 := mul_le_mul_of_nonneg_left hHc hκ0
    have h3 : (1 + κ) * (c.fwd + c.bwd) ≤ (1 + κ) * (bF + bB + ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hexc : y.fwd + y.bwd - (bF + bB) ≤ bootstrapExcess κ bF bB ε maxLag := by
    unfold bootstrapExcess; rw [le_div_iff₀ hu]
    rw [show 4 * κ * maxLag / (1 - κ) = 4 * κ * (maxLag / (1 - κ)) by ring]; nlinarith [hsum]
  refine ⟨y, hy, rfl, ⟨by linarith [hyl.1], by linarith [hyl.2], hholdy, ?_⟩, ?_⟩
  · unfold bootstrapSpan; linarith
  · rw [abs_le]; constructor <;> linarith [hyl.1, hyl.2]

/-- **1-RTT bootstrap error bound for `bootstrapEdgeEst` (`bootstrapEdgeEst_single_error_le`).** -/
theorem bootstrapEdgeEst_single_error_le {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    {s_max : ℝ} (hs0 : 0 ≤ s_max) (hs : ∀ z, |ρj z - ρi z| ≤ s_max * ρi z)
    {oldObs : List (EdgeObs ℝ)} {w : List ProbeExchange} {bF bB ε maxLag Δt t : ℝ}
    (hold : selectMinRtt maxLag oldObs = none)
    (hleast : ∀ x ∈ w, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean : ∃ c ∈ w, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    {e : BootstrapEdgeEst ℝ}
    (he : bootstrapEdgeEst maxLag oldObs (w.map (probeToEdgeObs Ci Cj)) = some e)
    (hΔt : |Ci.read t - e.ref| ≤ Δt) :
    e.hasSlope = false
      ∧ |e.evalAt (Ci.read t) - (Cj.read t - Ci.read t - asymOffset bF bB)|
        ≤ bootstrapExcess κ bF bB ε maxLag / 2
          + κ * (|bF - bB| + bootstrapExcess κ bF bB ε maxLag) / 2
          + L * bootstrapSpan κ bF bB ε maxLag ^ 2 / (2 * (1 - κ))
          + s_max * Δt := by
  unfold bootstrapEdgeEst at he; rw [hold] at he
  cases hsel : selectMinRtt maxLag (w.map (probeToEdgeObs Ci Cj)) with
  | none => rw [hsel] at he; exact absurd he (by simp)
  | some n =>
    rw [hsel] at he; have heq := (Option.some.inj he).symm; subst heq
    obtain ⟨y, -, hyobs, hwf, hasym⟩ := selectMinRtt_good hi hj hκ hleast hbF hbB hclean hsel
    subst hyobs
    exact ⟨rfl, by
      simpa only [BootstrapEdgeEst.evalAt, zero_mul, add_zero] using
        bootstrap_offsetEst_error_le_of_rateBounds hi hj hκ hs0 hs hwf hasym hΔt⟩

private theorem bootstrapEdgeEst_twoWindow_spec {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    {w₁ w₂ : List ProbeExchange} {bF bB ε maxLag : ℝ}
    (hleast : ∀ x ∈ w₁ ++ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean₁ : ∃ c ∈ w₁, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    (hclean₂ : ∃ c ∈ w₂, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂, x.sendI + bootstrapSpan κ bF bB ε maxLag < y.sendI)
    {e : BootstrapEdgeEst ℝ}
    (he : bootstrapEdgeEst maxLag (w₁.map (probeToEdgeObs Ci Cj))
      (w₂.map (probeToEdgeObs Ci Cj)) = some e) :
    ∃ y₁ ∈ w₁, ∃ y₂ ∈ w₂, y₁.WellFormed (bootstrapSpan κ bF bB ε maxLag)
      ∧ y₂.WellFormed (bootstrapSpan κ bF bB ε maxLag)
      ∧ |(y₁.fwd - y₁.bwd) - (bF - bB)| ≤ bootstrapExcess κ bF bB ε maxLag
      ∧ |(y₂.fwd - y₂.bwd) - (bF - bB)| ≤ bootstrapExcess κ bF bB ε maxLag
      ∧ e.hasSlope = true
      ∧ e.slope = twoWindowRateEst (y₁.stamps Ci Cj) (y₂.stamps Ci Cj)
      ∧ ∀ now, e.evalAt now = twoWindowOffsetEst (y₁.stamps Ci Cj) (y₂.stamps Ci Cj) now := by
  have hl₁ : ∀ x ∈ w₁, bF ≤ x.fwd ∧ bB ≤ x.bwd := fun x hx => hleast x (List.mem_append_left _ hx)
  have hl₂ : ∀ x ∈ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd := fun x hx => hleast x (List.mem_append_right _ hx)
  unfold bootstrapEdgeEst at he
  cases hs₁ : selectMinRtt maxLag (w₁.map (probeToEdgeObs Ci Cj)) with
  | none =>
    obtain ⟨c₁, hc₁, -, hok₁⟩ := hclean₁
    obtain ⟨x, hx⟩ := selectMinRtt_isSome (List.mem_map_of_mem hc₁) hok₁; rw [hx] at hs₁; cases hs₁
  | some o =>
    cases hs₂ : selectMinRtt maxLag (w₂.map (probeToEdgeObs Ci Cj)) with
    | none =>
      obtain ⟨c₂, hc₂, -, hok₂⟩ := hclean₂
      obtain ⟨x, hx⟩ := selectMinRtt_isSome (List.mem_map_of_mem hc₂) hok₂
      rw [hx] at hs₂; cases hs₂
    | some n =>
      obtain ⟨y₁, hy₁, rfl, hwf₁, he₁⟩ := selectMinRtt_good hi hj hκ hl₁ hbF hbB hclean₁ hs₁
      obtain ⟨y₂, hy₂, rfl, hwf₂, he₂⟩ := selectMinRtt_good hi hj hκ hl₂ hbF hbB hclean₂ hs₂
      have hpos : 0 < (probeToEdgeObs Ci Cj y₂).midTime - (probeToEdgeObs Ci Cj y₁).midTime := by
        have hm1 := Ci.strictMono.monotone
          (show y₁.sendI ≤ y₁.sendJ + y₁.bwd by
            linarith [hwf₁.fwd_nonneg, hwf₁.bwd_nonneg, hwf₁.reply_after])
        have hm2 := Ci.strictMono
          (show y₁.sendJ + y₁.bwd < y₂.sendI by linarith [hwf₁.span_le, hsep y₁ hy₁ y₂ hy₂])
        have hm3 := Ci.strictMono.monotone
          (show y₂.sendI ≤ y₂.sendJ + y₂.bwd by
            linarith [hwf₂.fwd_nonneg, hwf₂.bwd_nonneg, hwf₂.reply_after])
        simp only [probeToEdgeObs, EdgeObs.midTime]; linarith
      rw [hs₁, hs₂] at he; dsimp only at he; rw [ite_eq_left hpos] at he
      have heq := (Option.some.inj he).symm; subst heq
      exact ⟨y₁, hy₁, y₂, hy₂, hwf₁, hwf₂, he₁, he₂, rfl, rfl, fun _ => rfl⟩

/-- **Two-window branch offset error bound (`bootstrapEdgeEst_twoWindow_error_le`).** -/
theorem bootstrapEdgeEst_twoWindow_error_le {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ ≤ 1 / 100)
    {w₁ w₂ : List ProbeExchange} {bF bB ε maxLag W t : ℝ}
    (hleast : ∀ x ∈ w₁ ++ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean₁ : ∃ c ∈ w₁, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    (hclean₂ : ∃ c ∈ w₂, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    (hW : 0 < W) (h₁ : ∀ x ∈ w₁, t - 2 * W ≤ x.sendI)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂, x.sendI + bootstrapSpan κ bF bB ε maxLag + W / 2 ≤ y.sendI)
    (h₂ : ∀ y ∈ w₂, t - W ≤ y.sendI ∧ y.sendI + bootstrapSpan κ bF bB ε maxLag ≤ t)
    {e : BootstrapEdgeEst ℝ}
    (he : bootstrapEdgeEst maxLag (w₁.map (probeToEdgeObs Ci Cj))
      (w₂.map (probeToEdgeObs Ci Cj)) = some e) :
    e.hasSlope = true
      ∧ |e.evalAt (Ci.read t) - (Cj.read t - Ci.read t - asymOffset bF bB)|
        ≤ 3 * bootstrapExcess κ bF bB ε maxLag + 3 * κ * |bF - bB|
          + 3 * L * bootstrapSpan κ bF bB ε maxLag ^ 2 + 21 / 5 * L * W ^ 2 := by
  obtain ⟨y₁, hy₁, y₂, hy₂, hwf₁, hwf₂, he₁, he₂, hhas, -, heval⟩ :=
    bootstrapEdgeEst_twoWindow_spec hi hj (by linarith) hleast hbF hbB hclean₁ hclean₂
      (fun x hx y hy => by linarith [hsep x hx y hy]) he
  refine ⟨hhas, ?_⟩; rw [heval (Ci.read t)]
  exact twoWindowOffsetEst_error_le_of_gap hi hj hκ hwf₁ hwf₂ he₁ he₂ hW (h₁ y₁ hy₁)
    (by linarith [hwf₁.span_le, hsep y₁ hy₁ y₂ hy₂]) (h₂ y₂ hy₂).1
    (by linarith [hwf₂.span_le, (h₂ y₂ hy₂).2])

/-- **Two-window branch general-geometry offset error bound
(`bootstrapEdgeEst_twoWindow_error_le_general`).** -/
theorem bootstrapEdgeEst_twoWindow_error_le_general {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    {w₁ w₂ : List ProbeExchange} {bF bB ε maxLag Wwin Wsep Told t : ℝ}
    (hleast : ∀ x ∈ w₁ ++ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean₁ : ∃ c ∈ w₁, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    (hclean₂ : ∃ c ∈ w₂, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    (hWsep : 0 < Wsep) (h₁ : ∀ x ∈ w₁, t - Told ≤ x.sendI)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂, x.sendI + bootstrapSpan κ bF bB ε maxLag + Wsep ≤ y.sendI)
    (h₂ : ∀ y ∈ w₂, t - Wwin ≤ y.sendI ∧ y.sendI + bootstrapSpan κ bF bB ε maxLag ≤ t)
    {e : BootstrapEdgeEst ℝ}
    (he : bootstrapEdgeEst maxLag (w₁.map (probeToEdgeObs Ci Cj))
      (w₂.map (probeToEdgeObs Ci Cj)) = some e) :
    e.hasSlope = true
      ∧ |e.evalAt (Ci.read t) - (Cj.read t - Ci.read t - asymOffset bF bB)|
        ≤ (1 + 2 * ((1 + κ) * Wwin / ((1 - κ) * Wsep)))
            * (bootstrapExcess κ bF bB ε maxLag / 2
              + κ * (|bF - bB| + bootstrapExcess κ bF bB ε maxLag) / 2
              + L * bootstrapSpan κ bF bB ε maxLag ^ 2 / (2 * (1 - κ)))
          + 2 * L * Wwin * Told * (1 + 2 * κ) / (1 - κ) := by
  have hL := hi.drift_nonneg; have hκ0 := hi.kappa_nonneg; have h1κ : 0 < 1 - κ := by linarith
  obtain ⟨y₁, hy₁, y₂, hy₂, hwf₁, hwf₂, he₁, he₂, hhas, -, heval⟩ :=
    bootstrapEdgeEst_twoWindow_spec hi hj hκ hleast hbF hbB hclean₁ hclean₂
      (fun x hx y hy => by linarith [hsep x hx y hy]) he
  refine ⟨hhas, ?_⟩; rw [heval (Ci.read t)]
  have hgap : Wsep ≤ y₂.sendI - (y₁.sendJ + y₁.bwd) := by
    linarith [hwf₁.span_le, hsep y₁ hy₁ y₂ hy₂]
  have hend : y₂.sendJ + y₂.bwd ≤ t := by linarith [hwf₂.span_le, (h₂ y₂ hy₂).2]
  have hgen := twoWindowOffsetEst_error_le_general hi hj hκ hwf₁ hwf₂ he₁ he₂
    (by linarith) hend
  have hA0 : 0 ≤ t - y₂.sendI := by linarith [hwf₂.fwd_nonneg, hwf₂.bwd_nonneg, hwf₂.reply_after]
  have hA : t - y₂.sendI ≤ Wwin := by linarith [(h₂ y₂ hy₂).1]
  have hB0 : 0 ≤ t - y₁.sendI := by linarith [hwf₁.fwd_nonneg, hwf₁.bwd_nonneg, hwf₁.reply_after]
  have hB : t - y₁.sendI ≤ Told := by linarith [h₁ y₁ hy₁]
  have hWwin : 0 ≤ Wwin := hA0.trans hA
  have hε0 : 0 ≤ bootstrapExcess κ bF bB ε maxLag := (abs_nonneg _).trans he₁
  have hη : 0 ≤ bootstrapExcess κ bF bB ε maxLag / 2
      + κ * (|bF - bB| + bootstrapExcess κ bF bB ε maxLag) / 2
      + L * bootstrapSpan κ bF bB ε maxLag ^ 2 / (2 * (1 - κ)) := by positivity
  have hfac : (1 + κ) * (t - y₂.sendI) / ((1 - κ) * (y₂.sendI - (y₁.sendJ + y₁.bwd)))
      ≤ (1 + κ) * Wwin / ((1 - κ) * Wsep) :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  have hlast : 2 * L * (t - y₂.sendI) * (t - y₁.sendI) * (1 + 2 * κ) / (1 - κ)
      ≤ 2 * L * Wwin * Told * (1 + 2 * κ) / (1 - κ) := by
    apply div_le_div_of_nonneg_right _ h1κ.le
    have h3 : (t - y₂.sendI) * (t - y₁.sendI) ≤ Wwin * Told :=
      mul_le_mul hA hB hB0 (hA0.trans hA)
    calc 2 * L * (t - y₂.sendI) * (t - y₁.sendI) * (1 + 2 * κ)
        = (2 * L * (1 + 2 * κ)) * ((t - y₂.sendI) * (t - y₁.sendI)) := by ring
      _ ≤ (2 * L * (1 + 2 * κ)) * (Wwin * Told) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * L * Wwin * Told * (1 + 2 * κ) := by ring
  exact hgen.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hη) hlast)

/-- **Two-window branch slope error bound (`bootstrapEdgeEst_twoWindow_slope_error_le`).** -/
theorem bootstrapEdgeEst_twoWindow_slope_error_le {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    {w₁ w₂ : List ProbeExchange} {bF bB ε maxLag Wsep : ℝ}
    (hleast : ∀ x ∈ w₁ ++ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean₁ : ∃ c ∈ w₁, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    (hclean₂ : ∃ c ∈ w₂, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    (hWsep : 0 < Wsep)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂, x.sendI + bootstrapSpan κ bF bB ε maxLag + Wsep ≤ y.sendI)
    {e : BootstrapEdgeEst ℝ}
    (he : bootstrapEdgeEst maxLag (w₁.map (probeToEdgeObs Ci Cj))
      (w₂.map (probeToEdgeObs Ci Cj)) = some e) :
    ∃ τ₁ τ₂ : ℝ, τ₁ < τ₂ ∧
      |e.slope - ((Cj.read τ₂ - Ci.read τ₂) - (Cj.read τ₁ - Ci.read τ₁))
          / (Ci.read τ₂ - Ci.read τ₁)|
        ≤ 2 * (bootstrapExcess κ bF bB ε maxLag / 2
            + κ * (|bF - bB| + bootstrapExcess κ bF bB ε maxLag) / 2
            + L * bootstrapSpan κ bF bB ε maxLag ^ 2 / (2 * (1 - κ)))
          / ((1 - κ) * Wsep) := by
  have h1κ : 0 < 1 - κ := by linarith
  obtain ⟨y₁, hy₁, y₂, hy₂, hwf₁, hwf₂, he₁, he₂, -, hslope, -⟩ :=
    bootstrapEdgeEst_twoWindow_spec hi hj hκ hleast hbF hbB hclean₁ hclean₂
      (fun x hx y hy => by linarith [hsep x hx y hy]) he
  obtain ⟨τ₁, hτ₁, hC₁, hη₁⟩ := ProbeExchange.exists_offset_decomp hi hj hκ hwf₁
  obtain ⟨τ₂, hτ₂, hC₂, hη₂⟩ := ProbeExchange.exists_offset_decomp hi hj hκ hwf₂
  have hgap : Wsep ≤ τ₂ - τ₁ := by linarith [hτ₁.2, hτ₂.1, hwf₁.span_le, hsep y₁ hy₁ y₂ hy₂]
  have h12 : τ₁ < τ₂ := by linarith
  have hQlo : (1 - κ) * Wsep ≤ Ci.read τ₂ - Ci.read τ₁ := by
    linarith [(read_sub_bounds hi h12.le).1, mul_le_mul_of_nonneg_left hgap h1κ.le]
  have hQpos : 0 < Ci.read τ₂ - Ci.read τ₁ := (mul_pos h1κ hWsep).trans_le hQlo
  have h1 := offset_error_of_decomp hi.kappa_nonneg he₁ hη₁
  have h2 := offset_error_of_decomp hi.kappa_nonneg he₂ hη₂
  have hη0 : 0 ≤ bootstrapExcess κ bF bB ε maxLag / 2
      + κ * (|bF - bB| + bootstrapExcess κ bF bB ε maxLag) / 2
      + L * bootstrapSpan κ bF bB ε maxLag ^ 2 / (2 * (1 - κ)) := (abs_nonneg _).trans h1
  refine ⟨τ₁, τ₂, h12, ?_⟩
  rw [hslope, twoWindowRateEst, ← hC₁, ← hC₂, ← sub_div, abs_div, abs_of_pos hQpos]
  have hre : ((y₂.stamps Ci Cj).offset - (y₁.stamps Ci Cj).offset)
        - ((Cj.read τ₂ - Ci.read τ₂) - (Cj.read τ₁ - Ci.read τ₁)) =
      ((y₂.stamps Ci Cj).offset - (Cj.read τ₂ - Ci.read τ₂ - asymOffset bF bB))
        - ((y₁.stamps Ci Cj).offset - (Cj.read τ₁ - Ci.read τ₁ - asymOffset bF bB)) := by ring
  have hnum : |((y₂.stamps Ci Cj).offset - (y₁.stamps Ci Cj).offset)
      - ((Cj.read τ₂ - Ci.read τ₂) - (Cj.read τ₁ - Ci.read τ₁))| ≤ 2 * (
        bootstrapExcess κ bF bB ε maxLag / 2
        + κ * (|bF - bB| + bootstrapExcess κ bF bB ε maxLag) / 2
        + L * bootstrapSpan κ bF bB ε maxLag ^ 2 / (2 * (1 - κ))) := by
    rw [hre]
    linarith [abs_sub ((y₂.stamps Ci Cj).offset - (Cj.read τ₂ - Ci.read τ₂ - asymOffset bF bB))
      ((y₁.stamps Ci Cj).offset - (Cj.read τ₁ - Ci.read τ₁ - asymOffset bF bB))]
  exact div_le_div₀ (by linarith) hnum (mul_pos h1κ hWsep) hQlo

end BootstrapBounds

/-! ## Section 5 — Computable `ℚ` Kernel Verification -/

section RatTests

/-- High-condition-number (`wmax / wmin = 625`) exact `ℚ` Graph-BLUE solve via `exactGraphBlue`
using `measuredEdgeWeight` (`r₀₁ = 1`, `r₀₂ = 1`, `r₁₂ = 1/25`). -/
private theorem exactGraphBlue_rat_triangle_smoke :
    let w : Fin 3 → Fin 3 → ℚ := fun u v =>
      if u = v then 0
      else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then measuredEdgeWeight (1 / 1000) (1 / 25)
      else measuredEdgeWeight (1 / 1000) 1
    let a : Fin 3 → Fin 3 → ℚ := fun u v =>
      if u = 0 ∧ v = 1 then 10
      else if u = 1 ∧ v = 0 then -10
      else if u = 0 ∧ v = 2 then 20
      else if u = 2 ∧ v = 0 then -20
      else if u = 1 ∧ v = 2 then 8
      else if u = 2 ∧ v = 1 then -8
      else 0
    let x := exactGraphBlue ([1, 2] : List (Fin 3)) (0 : Fin 3) w a
    x 0 = 0 ∧ x 1 = 13760 / 1251 ∧ x 2 = 23770 / 1251 := by
  decide +kernel

/-- Exact `ℚ` 1-RTT instant bootstrap (`old = []`, single sample in `new`) immediately yields
`hasSlope = false`, `slope = 0`, exact `offset`, `ref`, and `minRtt`. -/
private theorem bootstrapEdgeEst_rat_single_smoke :
    let s : EdgeObs ℚ := ⟨10, 15, 16, 13⟩
    bootstrapEdgeEst (5 : ℚ) [] [s] = some ⟨4, 0, 23 / 2, 2, false⟩ := by
  decide +kernel

/-- Exact `ℚ` two-window upgrade yields `hasSlope = true` and exact slope + extrapolated offset. -/
private theorem bootstrapEdgeEst_rat_twoWindow_smoke :
    let s₁ : EdgeObs ℚ := ⟨0, 11, 11, 2⟩
    let s₂ : EdgeObs ℚ := ⟨10, 22, 22, 12⟩
    (bootstrapEdgeEst (5 : ℚ) [s₁] [s₂]).map (fun e => (e.hasSlope, e.slope, e.evalAt 21))
      = some (true, 1 / 10, 12) := by
  decide +kernel

end RatTests

end Unisono.Solutions.Optimal.ExactLaplacian

end
