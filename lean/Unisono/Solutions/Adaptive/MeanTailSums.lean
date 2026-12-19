/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.MeanTail

/-!
# Mean rates of sums over the large values of variables with exponential tails

The cost bound of the adaptive algorithm sums a function of the age of the capture reference
over the output samples at which the age exceeds a threshold `Λ`, up to a number of samples
that depends on the outcome. This file gives the mean rate of such a sum from an exponential
tail of the variables that is uniform in the index.

* `meanPos_le_of_le_mul_add_indicator`: the mean of a variable below a multiple of another plus
  a constant on a set.
* `meanPos_tail_term_le`, `meanPos_sq_le_of_le_sq`: the first and second moments of a variable
  that is at most `q (1 + V) ^ 2` and vanishes unless `V > Λ`. The first moment decays like
  `e^(-α Λ / 2)` when `V` has the tail `C e^(-α t)`.
* `measure_exists_scaled_lt_le`: the probability that some variable of index `j ≥ i` exceeds a
  bound that grows linearly in `j` decays exponentially in `i`.
* `exists_meanRateLe_sum_tail`: the mean rate of the sum up to an index whose excess over a
  sequence of rate `ν` has an exponential tail is at most `q (K + C) / 2 e^(-α Λ / 2) ν`, with
  `K` a constant of the tail.

What this file does not show: any tail probability.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The mean of a variable that is at most `a Y` plus `b` on the set `S`. -/
theorem meanPos_le_of_le_mul_add_indicator {X Y : Ω → ℝ} {S : Set Ω} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hY : ∀ ω, 0 ≤ Y ω)
    (h : ∀ ω, X ω ≤ a * Y ω + S.indicator (fun _ => b) ω) :
    meanPos P X ≤ ENNReal.ofReal a * meanPos P Y + ENNReal.ofReal b * P S := by
  refine (upperLintegral_mono (f₂ := fun ω => ENNReal.ofReal a * ENNReal.ofReal (Y ω)
    + S.indicator (fun _ => ENNReal.ofReal b) ω) fun ω => ?_).trans
    ((upperLintegral_add_le _ _).trans (add_le_add
      (upperLintegral_const_mul_le ENNReal.ofReal_ne_top _) (upperLintegral_indicator_le _ _)))
  show ENNReal.ofReal (X ω) ≤ _
  refine (ENNReal.ofReal_le_ofReal (h ω)).trans (le_of_eq ?_)
  show _ = ENNReal.ofReal a * ENNReal.ofReal (Y ω) + S.indicator (fun _ => ENNReal.ofReal b) ω
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
      ENNReal.ofReal_add (mul_nonneg ha (hY ω)) hb, ENNReal.ofReal_mul ha]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, add_zero, add_zero,
      ENNReal.ofReal_mul ha]

/-- **The mean of a term that is counted beyond a threshold** (`meanPos_tail_term_le`): a
variable that is at most `q (1 + V) ^ 2` and is not positive unless `V > Λ` has mean at most
`q (K + C) / 2 e^(-α Λ / 2)`, when the fourth moment of `1 + V` is at most `K` and `V` exceeds
`Λ` with probability at most `C e^(-α Λ)`. -/
theorem meanPos_tail_term_le {V X : Ω → ℝ} {C α K q Λ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hq : 0 ≤ q)
    (hK4 : meanPos P (fun ω => (1 + V ω) ^ 4) ≤ ENNReal.ofReal K)
    (hΛ : P {ω | Λ < V ω} ≤ ENNReal.ofReal (C * Real.exp (-α * Λ)))
    (hX1 : ∀ ω, X ω ≤ q * (1 + V ω) ^ 2) (hX2 : ∀ ω, V ω ≤ Λ → X ω ≤ 0) :
    meanPos P X ≤ ENNReal.ofReal (q * ((K + C) / 2) * Real.exp (-α * Λ / 2)) := by
  set t : ℝ := Real.exp (-α * Λ / 2) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht2 : Real.exp (-α * Λ) = t ^ 2 := by
    rw [ht, sq, ← Real.exp_add]
    congr 1
    ring
  have ha : 0 ≤ q * (t / 2) := mul_nonneg hq (half_pos ht0).le
  have hb : 0 ≤ q * (1 / (2 * t)) := mul_nonneg hq (one_div_pos.2 (mul_pos two_pos ht0)).le
  have hpt : ∀ ω, X ω ≤ q * (t / 2) * (1 + V ω) ^ 4
      + ({ω | Λ < V ω}).indicator (fun _ => q * (1 / (2 * t))) ω := fun ω => by
    have h4 : 0 ≤ q * (t / 2) * (1 + V ω) ^ 4 := mul_nonneg ha (by positivity)
    by_cases hω : Λ < V ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | Λ < V ω} from hω)]
      set y : ℝ := (1 + V ω) ^ 2 with hy
      have hy4 : (1 + V ω) ^ 4 = y ^ 2 := by rw [hy]; ring
      have h1 : t / 2 * y ^ 2 + 1 / (2 * t) - y = (t * y - 1) ^ 2 / (2 * t) := by
        have := ht0.ne'
        field_simp
        ring
      have h2 : 0 ≤ (t * y - 1) ^ 2 / (2 * t) :=
        div_nonneg (sq_nonneg _) (mul_pos two_pos ht0).le
      have h3 : q * y ≤ q * (t / 2 * y ^ 2 + 1 / (2 * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) hq
      rw [hy4]
      linarith [hX1 ω]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Λ < V ω} from hω), add_zero]
      exact (hX2 ω (not_lt.1 hω)).trans h4
  refine (meanPos_le_of_le_mul_add_indicator ha hb (fun ω => by positivity) hpt).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl hK4) (mul_le_mul' le_rfl hΛ)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha hK) (mul_nonneg hb (mul_nonneg hC (Real.exp_pos _).le)),
    ht2]
  congr 1
  have := ht0.ne'
  field_simp

/-- The second moment of a variable between `0` and `q (1 + V) ^ 2`. -/
theorem meanPos_sq_le_of_le_sq {V X : Ω → ℝ} {K q : ℝ} (hX0 : ∀ ω, 0 ≤ X ω)
    (hK4 : meanPos P (fun ω => (1 + V ω) ^ 4) ≤ ENNReal.ofReal K)
    (hX1 : ∀ ω, X ω ≤ q * (1 + V ω) ^ 2) :
    meanPos P (fun ω => X ω ^ 2) ≤ ENNReal.ofReal (q ^ 2 * K) := by
  have h1 : ∀ ω, X ω ^ 2 ≤ q ^ 2 * (1 + V ω) ^ 4 := fun ω => by
    have h := pow_le_pow_left₀ (hX0 ω) (hX1 ω) 2
    calc X ω ^ 2 ≤ (q * (1 + V ω) ^ 2) ^ 2 := h
      _ = q ^ 2 * (1 + V ω) ^ 4 := by ring
  refine (meanPos_mono_ae (ae_of_all _ h1)).trans
    ((meanPos_const_mul_le (sq_nonneg q) _).trans ?_)
  rw [ENNReal.ofReal_mul (sq_nonneg q)]
  exact mul_le_mul' le_rfl hK4

/-- **Some later variable exceeds a bound that grows linearly** (`measure_exists_scaled_lt_le`):
when every `V k` has the tail `C e^(-α t)`, the probability that `V (e j) > δ j - a` for some
`j ≥ i` is at most `C e^(α a) / (1 - e^(-α δ)) e^(-α δ i)`. -/
theorem measure_exists_scaled_lt_le {V : ℕ → Ω → ℝ} {C α a δ : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hδ : 0 < δ)
    (hV : ∀ k (t : ℝ), P {ω | t < V k ω} ≤ ENNReal.ofReal (C * Real.exp (-α * t)))
    (e : ℕ → ℕ) (i : ℕ) :
    P {ω | ∃ j, i ≤ j ∧ δ * (j : ℝ) - a < V (e j) ω}
      ≤ ENNReal.ofReal (C * Real.exp (α * a) * (1 - Real.exp (-(α * δ)))⁻¹
          * Real.exp (-(α * δ) * i)) := by
  set r : ℝ := Real.exp (-(α * δ)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have h : r < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    rwa [Real.exp_zero] at h
  set A : ℝ := C * Real.exp (α * a) * Real.exp (-(α * δ) * i) with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le
  have hsub : {ω | ∃ j, i ≤ j ∧ δ * (j : ℝ) - a < V (e j) ω}
      ⊆ ⋃ j : ℕ, {ω | δ * ((i + j : ℕ) : ℝ) - a < V (e (i + j)) ω} := fun ω hω => by
    obtain ⟨j, hij, hj⟩ := hω
    refine Set.mem_iUnion.2 ⟨j - i, ?_⟩
    show δ * ((i + (j - i) : ℕ) : ℝ) - a < V (e (i + (j - i))) ω
    rw [Nat.add_sub_cancel' hij]
    exact hj
  have hterm : ∀ j : ℕ, P {ω | δ * ((i + j : ℕ) : ℝ) - a < V (e (i + j)) ω}
      ≤ ENNReal.ofReal (A * r ^ j) := fun j => by
    refine (hV (e (i + j)) _).trans (le_of_eq ?_)
    congr 1
    rw [hA, hr, ← Real.exp_natCast_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    push_cast
    ring
  calc P {ω | ∃ j, i ≤ j ∧ δ * (j : ℝ) - a < V (e j) ω}
      ≤ P (⋃ j : ℕ, {ω | δ * ((i + j : ℕ) : ℝ) - a < V (e (i + j)) ω}) := measure_mono hsub
    _ ≤ ∑' j : ℕ, P {ω | δ * ((i + j : ℕ) : ℝ) - a < V (e (i + j)) ω} := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (A * r ^ j) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (A * (1 - r)⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hA0 (pow_pos hr0 j).le)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hr0.le hr1]
    _ = _ := by
        congr 1
        rw [hA]
        ring

/-- **The mean rate of a sum over the large values of variables with an exponential tail, up to
an index that depends on the outcome** (`exists_meanRateLe_sum_tail`). There is a constant `K`
that depends on the tail `C e^(-α t)` only, such that for every family `V` with that tail, every
family `X` between `0` and `q (1 + V) ^ 2` that vanishes unless `V > Λ`, and every index `J N`
whose excess over `n N` has an exponential tail, the sum of the `X k` with `k < J N` has mean
rate at most `q (K + C) / 2 e^(-α Λ / 2) ν`, where `ν` is the rate of `n`. -/
theorem exists_meanRateLe_sum_tail {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V X : ℕ → Ω → ℝ) (J : ℕ → Ω → ℕ) (n : ℕ → ℕ) (q Λ ν C' α' : ℝ),
      0 ≤ q → 0 ≤ ν → 0 ≤ C' → 0 < α' → (∀ k ω, 0 ≤ V k ω) →
      (∀ k (t : ℝ), P {ω | t < V k ω} ≤ ENNReal.ofReal (C * Real.exp (-α * t))) →
      (∀ k ω, 0 ≤ X k ω) → (∀ k ω, X k ω ≤ q * (1 + V k ω) ^ 2) →
      (∀ k ω, V k ω ≤ Λ → X k ω ≤ 0) → GrowthRateLe (fun N => (n N : ℝ)) ν →
      (∀ N (i : ℕ), P {ω | n N + i < J N ω} ≤ ENNReal.ofReal (C' * Real.exp (-α' * i))) →
      MeanRateLe P (fun N ω => ∑ k ∈ Finset.range (J N ω), X k ω)
        (q * ((K + C) / 2) * Real.exp (-α * Λ / 2) * ν) := by
  obtain ⟨K, hK0, hK⟩ := exists_moment_of_expTail (Ω := Ω) (C := C * Real.exp α)
    (mul_nonneg hC (Real.exp_pos _).le) hα (p := 4) (by norm_num)
  refine ⟨K, hK0, fun V X J n q Λ ν C' α' hq hν hC' hα' hV0 hV hX0 hX1 hX2 hn hJ => ?_⟩
  have hK4 : ∀ k, meanPos P (fun ω => (1 + V k ω) ^ 4) ≤ ENNReal.ofReal K := fun k => by
    have h := hK P (fun ω => 1 + V k ω) fun j => by
      refine (measure_mono (show {ω | (j : ℝ) < 1 + V k ω} ⊆ {ω | (j : ℝ) - 1 < V k ω} from
        fun ω hω => by have : (j : ℝ) < 1 + V k ω := hω; show (j : ℝ) - 1 < V k ω; linarith)).trans
        ((hV k _).trans (le_of_eq ?_))
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have e : (fun ω => max 0 (1 + V k ω) ^ 4) = fun ω => (1 + V k ω) ^ 4 :=
      funext fun ω => by rw [max_eq_right (by linarith [hV0 k ω])]
    rwa [e] at h
  set a : ℝ := q * ((K + C) / 2) * Real.exp (-α * Λ / 2) with ha
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hq (by linarith)) (Real.exp_pos _).le
  have hm1 : ∀ k, meanPos P (X k) ≤ ENNReal.ofReal a := fun k =>
    meanPos_tail_term_le hC hK0 hq (hK4 k) (hV k Λ) (hX1 k) (hX2 k)
  have hm2 : ∀ k, meanPos P (fun ω => X k ω ^ 2) ≤ ENNReal.ofReal (q ^ 2 * K) := fun k =>
    meanPos_sq_le_of_le_sq (hX0 k) (hK4 k) (hX1 k)
  have hr1 : Real.exp (-α' / 2) < 1 := by
    have h : Real.exp (-α' / 2) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at h
  set c₂ : ℝ := (q ^ 2 * K + C') / 2 * (1 - Real.exp (-α' / 2))⁻¹ with hc₂
  have hqK : 0 ≤ q ^ 2 * K := mul_nonneg (sq_nonneg q) hK0
  have hc₂0 : 0 ≤ c₂ := mul_nonneg (by linarith) (inv_nonneg.2 (by linarith))
  have hmean : ∀ N, meanPos P (fun ω => ∑ k ∈ Finset.range (J N ω), X k ω)
      ≤ ENNReal.ofReal (a * (n N : ℝ) + c₂) := fun N => by
    have hpt : ∀ ω, ∑ k ∈ Finset.range (J N ω), X k ω
        ≤ ∑ k ∈ Finset.range (n N), X k ω + ∑ k ∈ Finset.Ico (n N) (J N ω), X k ω := fun ω => by
      rcases le_total (n N) (J N ω) with h | h
      · rw [Finset.sum_range_add_sum_Ico _ h]
      · rw [Finset.Ico_eq_empty (not_lt.2 h), Finset.sum_empty, add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
          fun k _ _ => hX0 k ω
    refine (meanPos_mono_ae (ae_of_all _ hpt)).trans ((meanPos_add_le _ _).trans ?_)
    have h1 : meanPos P (fun ω => ∑ k ∈ Finset.range (n N), X k ω)
        ≤ ENNReal.ofReal (a * (n N : ℝ)) := by
      refine (meanPos_sum_range_le hX0 (n N)).trans
        ((Finset.sum_le_sum fun k _ => hm1 k).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm a,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h2 := meanPos_sum_Ico_le hX0 hqK hC' hα' hm2 (hJ N)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg ha0 (Nat.cast_nonneg _)) hc₂0]
  exact MeanRateLe.of_meanPos_le (mul_nonneg ha0 hν)
    (((hn.const_mul ha0).add (GrowthRateLe.const c₂)).mono (le_of_eq (add_zero _))) hmean

end Unisono.Solutions.Adaptive

end
