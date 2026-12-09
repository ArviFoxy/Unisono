/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.MeanTail

/-!
# Exponential tails with a factor that grows linearly in the index

The time by which a run has handled everything that belongs to its first `N` seconds exceeds
`N` by lags of the devices and of the links, taken at indices that depend on the outcome. The
largest of the first `N` lags exceeds `x` with probability at most `N` times the tail of one
lag. This file collects the families `V N` of variables with such a tail,
`P (V N > x) ≤ C (N + 1) e^(-α x)` (`LinTail`).

* `LinTail.mono_ae`, `LinTail.add`, `LinTail.sum`, `LinTail.const`, `LinTail.const_mul`,
  `LinTail.of_expTail`: the families are closed under the operations that the lags need.
* `LinTail.runMax_index`: the largest of the variables of a family with one exponential tail,
  up to an index that exceeds a linear bound by more than `i` with a probability of the same
  form, is such a family.
* `LinTail.index_tail`: an index that is at most a linear bound plus a multiple of such a
  family exceeds the bound by more than `i` with a probability of the same form.
* `LinTail.meanRateLe_pow`, `LinTail.meanRateLe`: every power of the positive part of such a
  family has mean rate `0`: its mean is at most a constant times `√(N + 1)`.

What this file does not show: any tail probability.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **A family with exponential tails whose factor grows linearly in the index** (`LinTail`):
`P (V N > x) ≤ C (N + 1) e^(-α x)` for every index `N` and every `x ≥ 0`, with constants `C`
and `α > 0`. -/
def LinTail (P : Measure Ω) (V : ℕ → Ω → ℝ) : Prop :=
  ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ (N : ℕ) (x : ℝ), 0 ≤ x →
    P {ω | x < V N ω} ≤ ENNReal.ofReal (C * ((N : ℝ) + 1) * Real.exp (-α * x))

namespace LinTail

variable {V W : ℕ → Ω → ℝ}

/-- A family that is almost surely below a family with such tails has such tails. -/
theorem mono_ae (h : LinTail P V) (hle : ∀ N, ∀ᵐ ω ∂P, W N ω ≤ V N ω) : LinTail P W := by
  obtain ⟨C, α, hC, hα, hV⟩ := h
  refine ⟨C, α, hC, hα, fun N x hx => (measure_mono_ae ?_).trans (hV N x hx)⟩
  filter_upwards [hle N] with ω hω hlt
  exact lt_of_lt_of_le hlt hω

/-- The sum of two families with such tails has such tails. -/
theorem add (hV : LinTail P V) (hW : LinTail P W) :
    LinTail P (fun N ω => V N ω + W N ω) := by
  obtain ⟨C₁, α₁, hC₁, hα₁, h₁⟩ := hV
  obtain ⟨C₂, α₂, hC₂, hα₂, h₂⟩ := hW
  refine ⟨C₁ + C₂, min α₁ α₂ / 2, add_nonneg hC₁ hC₂, half_pos (lt_min hα₁ hα₂),
    fun N x hx => ?_⟩
  have hsub : {ω | x < V N ω + W N ω} ⊆ {ω | x / 2 < V N ω} ∪ {ω | x / 2 < W N ω} :=
    fun ω hω => by
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      have h1 : V N ω ≤ x / 2 := not_lt.1 hc.1
      have h2 : W N ω ≤ x / 2 := not_lt.1 hc.2
      have h3 : x < V N ω + W N ω := hω
      linarith
  have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have e₁ : Real.exp (-α₁ * (x / 2)) ≤ Real.exp (-(min α₁ α₂ / 2) * x) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (min_le_left α₁ α₂) hx
    linarith
  have e₂ : Real.exp (-α₂ * (x / 2)) ≤ Real.exp (-(min α₁ α₂ / 2) * x) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (min_le_right α₁ α₂) hx
    linarith
  have a1 := mul_le_mul_of_nonneg_left e₁ (mul_nonneg hC₁ hN)
  have a2 := mul_le_mul_of_nonneg_left e₂ (mul_nonneg hC₂ hN)
  calc P {ω | x < V N ω + W N ω}
      ≤ P {ω | x / 2 < V N ω} + P {ω | x / 2 < W N ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 1) * Real.exp (-α₁ * (x / 2)))
        + ENNReal.ofReal (C₂ * ((N : ℝ) + 1) * Real.exp (-α₂ * (x / 2))) :=
        add_le_add (h₁ N _ (by linarith)) (h₂ N _ (by linarith))
    _ = ENNReal.ofReal (C₁ * ((N : ℝ) + 1) * Real.exp (-α₁ * (x / 2))
        + C₂ * ((N : ℝ) + 1) * Real.exp (-α₂ * (x / 2))) :=
        (ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC₁ hN) (Real.exp_pos _).le)
          (mul_nonneg (mul_nonneg hC₂ hN) (Real.exp_pos _).le)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- A constant family has such tails, under a probability measure. -/
theorem const [IsProbabilityMeasure P] (c : ℝ) : LinTail P (fun _ _ => c) := by
  refine ⟨Real.exp (max c 0), 1, (Real.exp_pos _).le, one_pos, fun N x hx => ?_⟩
  by_cases hxc : x < c
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : 1 ≤ Real.exp (max c 0) * Real.exp (-1 * x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [le_max_left c 0])
    have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ Real.exp (max c 0) * Real.exp (-1 * x) * ((N : ℝ) + 1) :=
          mul_le_mul h1 hN zero_le_one (zero_le_one.trans h1)
      _ = _ := by ring
  · have e : {ω : Ω | x < c} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hxc hω
    rw [e, measure_empty]
    exact bot_le

/-- The sum of finitely many families with such tails has such tails. -/
theorem sum [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) {V : ι → ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, LinTail P (V i)) : LinTail P (fun N ω => ∑ i ∈ s, V i N ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact LinTail.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A multiple of a family with such tails has such tails. -/
theorem const_mul [IsProbabilityMeasure P] {a : ℝ} (ha : 0 ≤ a) (h : LinTail P V) :
    LinTail P (fun N ω => a * V N ω) := by
  rcases ha.eq_or_lt with rfl | ha'
  · have e : (fun (N : ℕ) (ω : Ω) => (0 : ℝ) * V N ω) = fun _ _ => 0 := by
      funext N ω
      exact zero_mul _
    rw [e]
    exact LinTail.const 0
  · obtain ⟨C, α, hC, hα, hV⟩ := h
    refine ⟨C, α / a, hC, div_pos hα ha', fun N x hx => ?_⟩
    have e : {ω | x < a * V N ω} = {ω | x / a < V N ω} := Set.ext fun ω => by
      simp only [Set.mem_ofPred_eq]
      rw [div_lt_iff₀ ha', mul_comm]
    rw [e]
    refine (hV N (x / a) (div_nonneg hx ha'.le)).trans (le_of_eq ?_)
    rw [show -α * (x / a) = -(α / a) * x by ring]

/-- A family with one exponential tail for all its variables has such tails, at any choice of
the indices. -/
theorem of_expTail {W : ℕ → Ω → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hW : ∀ k (x : ℝ), 0 ≤ x → P {ω | x < W k ω} ≤ ENNReal.ofReal (C * Real.exp (-α * x)))
    (e : ℕ → ℕ) : LinTail P (fun N ω => W (e N) ω) :=
  ⟨C, α, hC, hα, fun N x hx => (hW (e N) x hx).trans (ENNReal.ofReal_le_ofReal (by
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h2 := mul_nonneg hC (Real.exp_pos (-α * x)).le
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith))⟩

/-- **The largest variable up to an index that depends on the outcome** (`LinTail.runMax_index`):
when every `W k` has the tail `C e^(-α x)`, the bound `n N` grows at most linearly, and the index
`J N` exceeds `n N` by more than `i` with probability at most `C' (N + 1) e^(-α' i)`, the largest
of `W 0, …, W (J N)` has tails with a factor that grows linearly. -/
theorem runMax_index {W : ℕ → Ω → ℝ} {J : ℕ → Ω → ℕ} {n : ℕ → ℕ} {C α c C' α' : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (hc : 0 ≤ c) (hC' : 0 ≤ C') (hα' : 0 < α')
    (hW : ∀ k (x : ℝ), 0 ≤ x → P {ω | x < W k ω} ≤ ENNReal.ofReal (C * Real.exp (-α * x)))
    (hn : ∀ N, (n N : ℝ) ≤ c * ((N : ℝ) + 1))
    (hJ : ∀ N (i : ℕ), P {ω | n N + i < J N ω}
      ≤ ENNReal.ofReal (C' * ((N : ℝ) + 1) * Real.exp (-α' * i))) :
    LinTail P (fun N ω => runMax (fun k => W k ω) (J N ω)) := by
  set M : ℝ := max 1 (2 / α) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hMα : 1 ≤ M * (α / 2) := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 (2 / α)) (half_pos hα).le
    have e : 2 / α * (α / 2) = 1 := by
      have := hα.ne'
      field_simp
    linarith
  refine ⟨C' + (c + 2) * C * M, min α' (α / 2),
    add_nonneg hC' (mul_nonneg (mul_nonneg (by linarith) hC) hM0),
    lt_min hα' (half_pos hα), fun N x hx => ?_⟩
  set i : ℕ := ⌈x⌉₊ with hi
  have hxi : x ≤ (i : ℝ) := Nat.le_ceil x
  have hix : (i : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have hNn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  set E : ℝ := Real.exp (-(min α' (α / 2)) * x) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : Real.exp (-α' * i) ≤ E := by
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hxi hα'.le
    have h2 := mul_le_mul_of_nonneg_right (min_le_left α' (α / 2)) hx
    linarith
  have hE2 : (1 + x) * Real.exp (-α * x) ≤ M * E := by
    have h1 : 1 + x ≤ M * (1 + α * x / 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hMα) hx]
    have h2 : 1 + α * x / 2 ≤ Real.exp (α * x / 2) := by
      linarith [Real.add_one_le_exp (α * x / 2)]
    have h3 : Real.exp (α * x / 2) * Real.exp (-α * x) = Real.exp (-(α / 2) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : Real.exp (-(α / 2) * x) ≤ E := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right (min_le_right α' (α / 2)) hx
      linarith
    calc (1 + x) * Real.exp (-α * x)
        ≤ M * (1 + α * x / 2) * Real.exp (-α * x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ M * Real.exp (α * x / 2) * Real.exp (-α * x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hM0) (Real.exp_pos _).le
      _ = M * Real.exp (-(α / 2) * x) := by rw [mul_assoc, h3]
      _ ≤ M * E := mul_le_mul_of_nonneg_left h4 hM0
  have hcount : ((n N + i + 1 : ℕ) : ℝ) ≤ (c + 2) * ((N : ℝ) + 1) * (1 + x) := by
    have hA : (1 : ℝ) ≤ (c + 2) * ((N : ℝ) + 1) := by nlinarith [mul_nonneg hc hNn]
    have hB := mul_le_mul_of_nonneg_right hA hx
    have hR : (c + 2) * ((N : ℝ) + 1) * (1 + x)
        = c * ((N : ℝ) + 1) + 2 * (N : ℝ) + 2 + (c + 2) * ((N : ℝ) + 1) * x := by ring
    push_cast
    linarith [hn N]
  have hsub : {ω | x < runMax (fun k => W k ω) (J N ω)}
      ⊆ {ω | n N + i < J N ω} ∪ ⋃ k ∈ Finset.range (n N + i + 1), {ω | x < W k ω} :=
    fun ω hω => by
      by_cases hJ' : n N + i < J N ω
      · exact Or.inl hJ'
      · refine Or.inr ?_
        have hlt : x < runMax (fun k => W k ω) (J N ω) := hω
        unfold runMax at hlt
        obtain ⟨k, hk, hkx⟩ := (Finset.lt_sup'_iff _).1 hlt
        have hk' := Finset.mem_range.1 hk
        exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), hkx⟩
  have hT2 : ((n N + i + 1 : ℕ) : ℝ) * (C * Real.exp (-α * x))
      ≤ (c + 2) * C * M * ((N : ℝ) + 1) * E := by
    have h1 := mul_le_mul_of_nonneg_right hcount (mul_nonneg hC (Real.exp_pos (-α * x)).le)
    have h2 := mul_le_mul_of_nonneg_left hE2
      (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c + 2) hN) hC)
    calc ((n N + i + 1 : ℕ) : ℝ) * (C * Real.exp (-α * x))
        ≤ (c + 2) * ((N : ℝ) + 1) * (1 + x) * (C * Real.exp (-α * x)) := h1
      _ = (c + 2) * ((N : ℝ) + 1) * C * ((1 + x) * Real.exp (-α * x)) := by ring
      _ ≤ (c + 2) * ((N : ℝ) + 1) * C * (M * E) := h2
      _ = _ := by ring
  have hT1 := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hC' hN)
  calc P {ω | x < runMax (fun k => W k ω) (J N ω)}
      ≤ P {ω | n N + i < J N ω}
        + P (⋃ k ∈ Finset.range (n N + i + 1), {ω | x < W k ω}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C' * ((N : ℝ) + 1) * Real.exp (-α' * i))
        + ∑ k ∈ Finset.range (n N + i + 1), ENNReal.ofReal (C * Real.exp (-α * x)) :=
        add_le_add (hJ N i) ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun k _ => hW k x hx))
    _ = ENNReal.ofReal (C' * ((N : ℝ) + 1) * Real.exp (-α' * i)
        + ((n N + i + 1 : ℕ) : ℝ) * (C * Real.exp (-α * x))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC' hN) (Real.exp_pos _).le)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have e : (C' + (c + 2) * C * M) * ((N : ℝ) + 1) * E
            = C' * ((N : ℝ) + 1) * E + (c + 2) * C * M * ((N : ℝ) + 1) * E := by ring
        rw [e]
        linarith)

/-- **The excess of an index over a linear bound** (`LinTail.index_tail`): an index that is at
most `n N` plus `a` times the positive part of a family with such tails exceeds `n N` by more
than `i` with a probability of the same form. -/
theorem index_tail {T : ℕ → Ω → ℝ} (hT : LinTail P T) {J : ℕ → Ω → ℕ} {n : ℕ → ℕ} {a : ℝ}
    (ha : 0 < a) (hJ : ∀ N, ∀ᵐ ω ∂P, (J N ω : ℝ) ≤ (n N : ℝ) + a * max 0 (T N ω)) :
    ∃ C' α' : ℝ, 0 ≤ C' ∧ 0 < α' ∧ ∀ N (i : ℕ), P {ω | n N + i < J N ω}
      ≤ ENNReal.ofReal (C' * ((N : ℝ) + 1) * Real.exp (-α' * i)) := by
  obtain ⟨C, α, hC, hα, h⟩ := hT
  refine ⟨C, α / a, hC, div_pos hα ha, fun N i => ?_⟩
  have hi : (0 : ℝ) ≤ (i : ℝ) / a := div_nonneg (Nat.cast_nonneg i) ha.le
  refine (measure_mono_ae ?_).trans ((h N _ hi).trans (le_of_eq ?_))
  · filter_upwards [hJ N] with ω hω hlt
    have h1 : ((n N + i : ℕ) : ℝ) < (J N ω : ℝ) := by exact_mod_cast hlt
    push_cast at h1
    have h2 : (i : ℝ) < a * max 0 (T N ω) := by linarith
    have h3 : (i : ℝ) / a < max 0 (T N ω) := by
      rw [div_lt_iff₀ ha, mul_comm]
      exact h2
    rcases lt_max_iff.1 h3 with h4 | h4
    · exact absurd h4 (not_lt.2 hi)
    · exact h4
  · rw [show -α * ((i : ℝ) / a) = -(α / a) * i by ring]

/-! ## Means -/

/-- The square root of a number is at most `η` times the number plus `1 / (4 η)`. -/
theorem _root_.Unisono.Solutions.Adaptive.sqrt_le_mul_add {y η : ℝ} (hy : 0 ≤ y)
    (hη : 0 < η) : Real.sqrt y ≤ η * y + 1 / (4 * η) := by
  have hs := Real.sq_sqrt hy
  have h1 : η * y + 1 / (4 * η) - Real.sqrt y = (2 * η * Real.sqrt y - 1) ^ 2 / (4 * η) := by
    have := hη.ne'
    field_simp
    nlinarith
  have h2 : 0 ≤ (2 * η * Real.sqrt y - 1) ^ 2 / (4 * η) := by positivity
  linarith

/-- **The mean of a power of the positive part from a tail with a large factor**: if
`P (V > j) ≤ A e^(-α j)` at the natural numbers, the mean of the `p`-th power of the positive
part of `V` is at most `√A` times a constant of `α` and `p`. -/
theorem _root_.Unisono.Solutions.Adaptive.meanPos_pow_le_sqrt_mul [IsProbabilityMeasure P]
    (V : Ω → ℝ) {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α) {p : ℕ} (hp : p ≠ 0)
    (hV : ∀ j : ℕ, P {ω | (j : ℝ) < V ω} ≤ ENNReal.ofReal (A * Real.exp (-α * j))) :
    meanPos P (fun ω => max 0 (V ω) ^ p)
      ≤ ENNReal.ofReal (Real.sqrt A
          * ∑' j : ℕ, ((j : ℝ) + 1) ^ p * Real.exp (-(α / 2) * j)) := by
  have hnn : ∀ j : ℕ, 0 ≤ ((j : ℝ) + 1) ^ p * Real.exp (-(α / 2) * j) := fun j =>
    mul_nonneg (by positivity) (Real.exp_pos _).le
  have hs : Summable fun j : ℕ => ((j : ℝ) + 1) ^ p * Real.exp (-(α / 2) * j) := by
    have h1 := (summable_nat_add_iff 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul p (half_pos hα))
    refine (h1.mul_left (Real.exp (α / 2))).congr fun j => ?_
    have hE : Real.exp (α / 2) * Real.exp (-(α / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show -(α / 2) * ((j + 1 : ℕ) : ℝ) = -(α / 2) * j + -(α / 2) by push_cast; ring,
      Real.exp_add]
    push_cast
    linear_combination (((j : ℝ) + 1) ^ p * Real.exp (-(α / 2) * j)) * hE
  have hterm : ∀ j : ℕ, P {ω | (j : ℝ) < V ω}
      ≤ ENNReal.ofReal (Real.sqrt A * Real.exp (-(α / 2) * j)) := fun j => by
    set y : ℝ := A * Real.exp (-α * j) with hy
    have hy0 : 0 ≤ y := mul_nonneg hA (Real.exp_pos _).le
    have hsq : Real.sqrt y = Real.sqrt A * Real.exp (-(α / 2) * j) := by
      rw [hy, Real.sqrt_mul hA, show -(α / 2) * (j : ℝ) = -α * j / 2 by ring, Real.exp_half]
    rw [← hsq]
    rcases le_total 1 y with h1 | h1
    · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (Real.one_le_sqrt.2 h1))
    · refine (hV j).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 := Real.sq_sqrt hy0
      have h3 : Real.sqrt y ≤ 1 := Real.sqrt_le_one.2 h1
      nlinarith [Real.sqrt_nonneg y]
  refine (upperLintegral_pow_le_tsum_tail V hp).trans ?_
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (Real.sqrt_nonneg A) (hnn j)) (hs.mul_left _)]
  refine tsum_le_tsum fun j => ?_
  rw [show Real.sqrt A * (((j : ℝ) + 1) ^ p * Real.exp (-(α / 2) * j))
      = ((j : ℝ) + 1) ^ p * (Real.sqrt A * Real.exp (-(α / 2) * j)) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg j) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]
  exact mul_le_mul' le_rfl (hterm j)

/-- **Every power of the positive part has mean rate `0`** (`LinTail.meanRateLe_pow`). -/
theorem meanRateLe_pow [IsProbabilityMeasure P] (h : LinTail P V) {p : ℕ} (hp : p ≠ 0) :
    MeanRateLe P (fun N ω => max 0 (V N ω) ^ p) 0 := by
  obtain ⟨C, α, hC, hα, hV⟩ := h
  set S : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ p * Real.exp (-(α / 2) * j) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun j => mul_nonneg (by positivity) (Real.exp_pos _).le
  have hmean : ∀ N : ℕ, meanPos P (fun ω => max 0 (V N ω) ^ p)
      ≤ ENNReal.ofReal (Real.sqrt (C * ((N : ℝ) + 1)) * S) := fun N =>
    meanPos_pow_le_sqrt_mul (V N) (mul_nonneg hC (by positivity)) hα hp
      fun j => hV N j (Nat.cast_nonneg j)
  refine MeanRateLe.of_meanPos_le le_rfl (fun η hη => ?_) hmean
  have hd : 0 < S * C + 1 := by nlinarith [mul_nonneg hS0 hC]
  set η' : ℝ := η / (S * C + 1) with hη'd
  have hη' : 0 < η' := div_pos hη hd
  have hle : S * (η' * C) ≤ η := by
    calc S * (η' * C) = η * (S * C / (S * C + 1)) := by rw [hη'd]; ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hd).2 (by linarith)) hη.le
      _ = η := mul_one η
  refine ⟨S * (η' * C + 1 / (4 * η')), fun N => ?_⟩
  have hy : 0 ≤ C * ((N : ℝ) + 1) := mul_nonneg hC (by positivity)
  have h1 := mul_le_mul_of_nonneg_right (sqrt_le_mul_add hy hη') hS0
  have h2 := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) N)
  have e : (η' * (C * ((N : ℝ) + 1)) + 1 / (4 * η')) * S
      = S * (η' * C) * (N : ℝ) + S * (η' * C + 1 / (4 * η')) := by ring
  rw [e] at h1
  linarith

/-- A family with such tails has mean rate `0`. -/
theorem meanRateLe [IsProbabilityMeasure P] (h : LinTail P V) : MeanRateLe P V 0 :=
  (h.meanRateLe_pow one_ne_zero).mono_fun fun N => ae_of_all _ fun ω => by
    rw [pow_one]
    exact le_max_right _ _

end LinTail

end Unisono.Solutions.Adaptive

end
