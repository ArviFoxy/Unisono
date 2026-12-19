/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.MeanRate
public import Unisono.Solutions.Adaptive.RunTimerBlocks

/-!
# Means from tail probabilities

The disturbances of the streaming model enter the counts of a run through lags whose tail
probabilities decay exponentially, uniformly in the index of the lag. This file turns such
tails into the means that `Unisono.Solutions.Adaptive.MeanRate` asks for.

* `upperLintegral_tsum_le`: the upper integral is countably subadditive.
* `upperLintegral_pow_le_tsum_tail`, `exists_moment_of_expTail`: the mean of a power of the
  positive part of a variable is at most a sum over its tail probabilities at the natural
  numbers; with an exponential tail it is at most a constant that depends on the tail only.
* `MeanRateLe.runMax_of_sq`: the largest of the first `n N` variables of a family with bounded
  second moments has mean rate `0`, if `n` grows at most linearly.
* `meanPos_natCast_sub_le_tsum`: the mean of the excess of an index over a number is at most
  the sum of the probabilities that the index exceeds the number by more than `j`.
* `meanPos_sum_Ico_le`: the mean of a sum of variables with bounded second moments, over the
  indices from a number to an index that depends on the outcome, is at most a constant when the
  excess of the index has an exponential tail.
* `MeanRateLe.count_le_index_of_le`: `MeanRateLe.count_le_index` with a bound of the
  probabilities that holds from an index on.

What this file does not show: any tail probability.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Countable subadditivity -/

/-- The upper integral is attained from above by a measurable function. -/
theorem exists_measurable_ge_lintegral_le (f : Ω → ℝ≥0∞) :
    ∃ g : Ω → ℝ≥0∞, Measurable g ∧ f ≤ g ∧ ∫⁻ ω, g ω ∂P ≤ upperLintegral P f := by
  by_cases htop : upperLintegral P f = ⊤
  · exact ⟨fun _ => ⊤, measurable_const, fun _ => le_top, by rw [htop]; exact le_top⟩
  have hk : ∀ k : ℕ, ∃ g : {g : Ω → ℝ≥0∞ // Measurable g ∧ f ≤ g},
      ∫⁻ ω, g.1 ω ∂P < upperLintegral P f + ((k : ℝ≥0∞) + 1)⁻¹ := fun k =>
    iInf_lt_iff.1 (show (⨅ g : {g : Ω → ℝ≥0∞ // Measurable g ∧ f ≤ g}, ∫⁻ ω, g.1 ω ∂P)
      < upperLintegral P f + ((k : ℝ≥0∞) + 1)⁻¹ from ENNReal.lt_add_right htop (by simp))
  choose g hg using hk
  refine ⟨fun ω => ⨅ k, (g k).1 ω, .iInf fun k => (g k).2.1,
    fun ω => le_iInf fun k => (g k).2.2 ω, ?_⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt (ENNReal.coe_pos.2 hε))
  have h1 : ((k : ℝ≥0∞) + 1)⁻¹ ≤ (ε : ℝ≥0∞) :=
    (ENNReal.inv_le_inv.2 le_self_add).trans hk.le
  calc ∫⁻ ω, ⨅ k, (g k).1 ω ∂P ≤ ∫⁻ ω, (g k).1 ω ∂P := lintegral_mono fun ω => iInf_le _ k
    _ ≤ upperLintegral P f + ((k : ℝ≥0∞) + 1)⁻¹ := (hg k).le
    _ ≤ upperLintegral P f + ε := add_le_add le_rfl h1

/-- **The upper integral is countably subadditive** (`upperLintegral_tsum_le`). -/
theorem upperLintegral_tsum_le (f : ℕ → Ω → ℝ≥0∞) :
    upperLintegral P (fun ω => ∑' i, f i ω) ≤ ∑' i, upperLintegral P (f i) := by
  choose g hgm hfg hle using fun i => exists_measurable_ge_lintegral_le (P := P) (f i)
  calc upperLintegral P (fun ω => ∑' i, f i ω)
      ≤ ∫⁻ ω, ∑' i, g i ω ∂P :=
        upperLintegral_le_lintegral (Measurable.tsum hgm) fun ω =>
          tsum_le_tsum fun i => hfg i ω
    _ = ∑' i, ∫⁻ ω, g i ω ∂P := lintegral_tsum fun i => (hgm i).aemeasurable
    _ ≤ ∑' i, upperLintegral P (f i) := tsum_le_tsum hle

/-! ## Moments from tails -/

/-- **The mean of a power of the positive part from the tail at the natural numbers**
(`upperLintegral_pow_le_tsum_tail`). -/
theorem upperLintegral_pow_le_tsum_tail (V : Ω → ℝ) {p : ℕ} (hp : p ≠ 0) :
    upperLintegral P (fun ω => ENNReal.ofReal (max 0 (V ω) ^ p))
      ≤ ∑' j : ℕ, ((j : ℝ≥0∞) + 1) ^ p * P {ω | (j : ℝ) < V ω} := by
  refine (upperLintegral_mono (f₂ := fun ω => ∑' j : ℕ,
    ({ω | (j : ℝ) < V ω}).indicator (fun _ => ((j : ℝ≥0∞) + 1) ^ p) ω) fun ω => ?_).trans
    ((upperLintegral_tsum_le _).trans
      (tsum_le_tsum fun j => upperLintegral_indicator_le _ _))
  show ENNReal.ofReal (max 0 (V ω) ^ p) ≤ ∑' j : ℕ,
    ({ω | (j : ℝ) < V ω}).indicator (fun _ => ((j : ℝ≥0∞) + 1) ^ p) ω
  rcases le_or_gt (V ω) 0 with h | h
  · rw [max_eq_left h, zero_pow hp, ENNReal.ofReal_zero]
    exact bot_le
  · obtain ⟨j, hj⟩ : ∃ j, ⌈V ω⌉₊ = j + 1 :=
      ⟨⌈V ω⌉₊ - 1, by have := Nat.ceil_pos.2 h; omega⟩
    have hc : (⌈V ω⌉₊ : ℝ) = (j : ℝ) + 1 := by rw [hj, Nat.cast_add, Nat.cast_one]
    have hlt : (j : ℝ) < V ω := by
      have := Nat.ceil_lt_add_one h.le
      linarith
    have hle : V ω ≤ (j : ℝ) + 1 := by
      have := Nat.le_ceil (V ω)
      linarith
    have hmem : ω ∈ {ω' | (j : ℝ) < V ω'} := hlt
    refine le_trans ?_ (le_tsum _ j)
    rw [Set.indicator_of_mem hmem, max_eq_right h.le]
    calc ENNReal.ofReal (V ω ^ p) ≤ ENNReal.ofReal (((j : ℝ) + 1) ^ p) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h.le hle p)
      _ = ((j : ℝ≥0∞) + 1) ^ p := by
          rw [ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_add (Nat.cast_nonneg j) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]

/-- **A power of the positive part of a variable with an exponential tail has a bounded mean**
(`exists_moment_of_expTail`): the bound depends on the tail and on the power only. -/
theorem exists_moment_of_expTail {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) {p : ℕ} (hp : p ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Measure Ω) (V : Ω → ℝ),
      (∀ j : ℕ, P {ω | (j : ℝ) < V ω} ≤ ENNReal.ofReal (C * Real.exp (-α * j))) →
      meanPos P (fun ω => max 0 (V ω) ^ p) ≤ ENNReal.ofReal K := by
  have hnn : ∀ j : ℕ, 0 ≤ ((j : ℝ) + 1) ^ p * (C * Real.exp (-α * j)) := fun j =>
    mul_nonneg (by positivity) (mul_nonneg hC (Real.exp_pos _).le)
  have hs : Summable fun j : ℕ => ((j : ℝ) + 1) ^ p * (C * Real.exp (-α * j)) := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul p hα)
    refine (h1.mul_left (C * Real.exp α)).congr fun j => ?_
    have hE : Real.exp α * Real.exp (-α) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show -α * ((j + 1 : ℕ) : ℝ) = -α * j + -α by push_cast; ring, Real.exp_add]
    push_cast
    linear_combination (((j : ℝ) + 1) ^ p * C * Real.exp (-α * j)) * hE
  refine ⟨∑' j : ℕ, ((j : ℝ) + 1) ^ p * (C * Real.exp (-α * j)), tsum_nonneg hnn,
    fun P V hV => ?_⟩
  refine (upperLintegral_pow_le_tsum_tail V hp).trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
  refine tsum_le_tsum fun j => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg j) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]
  exact mul_le_mul' le_rfl (hV j)

/-! ## The largest of the first variables -/

/-- The mean of a finite sum of variables that are not negative is at most the sum of the
means. -/
theorem meanPos_sum_range_le {X : ℕ → Ω → ℝ} (hX : ∀ k ω, 0 ≤ X k ω) (n : ℕ) :
    meanPos P (fun ω => ∑ k ∈ Finset.range n, X k ω)
      ≤ ∑ k ∈ Finset.range n, meanPos P (X k) := by
  unfold meanPos
  have h : (fun ω => ENNReal.ofReal (∑ k ∈ Finset.range n, X k ω))
      = fun ω => ∑ k ∈ Finset.range n, ENNReal.ofReal (X k ω) :=
    funext fun ω => ENNReal.ofReal_sum_of_nonneg fun k _ => hX k ω
  rw [h]
  exact upperLintegral_finset_sum_le _ _

/-- **The largest of the first variables of a family with bounded second moments has mean rate
`0`** (`MeanRateLe.runMax_of_sq`), when the number of variables grows at most linearly: the
largest is at most `1 / (4 η) + η` times the sum of the squares, for every `η > 0`. -/
theorem MeanRateLe.runMax_of_sq [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} {n : ℕ → ℕ}
    {K ν : ℝ} (hK : 0 ≤ K) (hν : 0 ≤ ν)
    (hW : ∀ k, meanPos P (fun ω => W k ω ^ 2) ≤ ENNReal.ofReal K)
    (hn : GrowthRateLe (fun N => (n N : ℝ)) ν) :
    MeanRateLe P (fun N ω => runMax (fun k => W k ω) (n N)) 0 := by
  refine MeanRateLe.of_forall_pos fun η hη => ?_
  have hd : 0 < K * ν + 1 := by nlinarith [mul_nonneg hK hν]
  set η' : ℝ := η / (K * ν + 1) with hη'd
  have hη' : 0 < η' := div_pos hη hd
  have hrate : 0 + η' * K * (ν + 0) ≤ η := by
    calc 0 + η' * K * (ν + 0) = η * (K * ν / (K * ν + 1)) := by rw [hη'd]; ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one hd).2 (by linarith)) hη.le
      _ = η := mul_one η
  have hG : GrowthRateLe (fun N => 1 / (4 * η') + η' * (((n N + 1 : ℕ) : ℝ) * K))
      (0 + η' * K * (ν + 0)) :=
    ((GrowthRateLe.const (1 / (4 * η'))).add ((hn.add (GrowthRateLe.const 1)).const_mul
      (mul_nonneg hη'.le hK))).mono_fun fun N => le_of_eq (by push_cast; ring)
  refine (MeanRateLe.of_meanPos_le (by positivity) hG fun N => ?_).mono hrate
  calc meanPos P (fun ω => runMax (fun k => W k ω) (n N))
      ≤ meanPos P (fun ω => 1 / (4 * η')
          + η' * ∑ k ∈ Finset.range (n N + 1), W k ω ^ 2) :=
        meanPos_mono_ae (ae_of_all _ fun ω => Finset.sup'_le _ _ fun j hj => by
          have h1 : 1 / (4 * η') + η' * W j ω ^ 2 - W j ω
              = (2 * η' * W j ω - 1) ^ 2 / (4 * η') := by
            field_simp
            ring
          have h2 : 0 ≤ (2 * η' * W j ω - 1) ^ 2 / (4 * η') := by positivity
          have h3 : W j ω ^ 2 ≤ ∑ k ∈ Finset.range (n N + 1), W k ω ^ 2 :=
            Finset.single_le_sum (f := fun k => W k ω ^ 2) (fun k _ => sq_nonneg _) hj
          nlinarith [mul_le_mul_of_nonneg_left h3 hη'.le])
    _ ≤ meanPos P (fun _ => 1 / (4 * η'))
        + meanPos P (fun ω => η' * ∑ k ∈ Finset.range (n N + 1), W k ω ^ 2) :=
        meanPos_add_le _ _
    _ ≤ ENNReal.ofReal (1 / (4 * η')) + ENNReal.ofReal η'
          * ∑ k ∈ Finset.range (n N + 1), meanPos P (fun ω => W k ω ^ 2) :=
        add_le_add (meanPos_const_le _) ((meanPos_const_mul_le hη'.le _).trans
          (mul_le_mul' le_rfl (meanPos_sum_range_le (fun k ω => sq_nonneg _) _)))
    _ ≤ ENNReal.ofReal (1 / (4 * η')) + ENNReal.ofReal η'
          * (((n N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K) :=
        add_le_add le_rfl (mul_le_mul' le_rfl ((Finset.sum_le_sum fun k _ => hW k).trans
          (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))))
    _ = ENNReal.ofReal (1 / (4 * η') + η' * (((n N + 1 : ℕ) : ℝ) * K)) := by
        rw [ENNReal.ofReal_add (by positivity)
          (mul_nonneg hη'.le (mul_nonneg (Nat.cast_nonneg _) hK)),
          ENNReal.ofReal_mul hη'.le, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-! ## The excess of an index -/

/-- **The mean of the excess of an index over a number** (`meanPos_natCast_sub_le_tsum`) is at
most the sum over `j` of the probabilities that the index exceeds the number by more than
`j`. -/
theorem meanPos_natCast_sub_le_tsum (J : Ω → ℕ) (n : ℕ) :
    meanPos P (fun ω => (J ω : ℝ) - n) ≤ ∑' j : ℕ, P {ω | n + j < J ω} := by
  refine (upperLintegral_mono (f₂ := fun ω => ∑' j : ℕ,
    ({ω | n + j < J ω}).indicator (fun _ => (1 : ℝ≥0∞)) ω) fun ω => ?_).trans
    ((upperLintegral_tsum_le _).trans (tsum_le_tsum fun j =>
      (upperLintegral_indicator_le _ _).trans (le_of_eq (one_mul _))))
  show ENNReal.ofReal ((J ω : ℝ) - n) ≤ ∑' j : ℕ,
    ({ω | n + j < J ω}).indicator (fun _ => (1 : ℝ≥0∞)) ω
  have h1 : (J ω : ℝ) - n ≤ ((J ω - n : ℕ) : ℝ) := by
    have h : J ω ≤ (J ω - n) + n := by omega
    have h' : (J ω : ℝ) ≤ ((J ω - n : ℕ) : ℝ) + n := by exact_mod_cast h
    linarith
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_natCast]
  refine le_trans (le_of_eq ?_) (sum_le_tsum (Finset.range (J ω - n)))
  rw [Finset.sum_congr rfl fun j hj => Set.indicator_of_mem
    (show ω ∈ {ω' | n + j < J ω'} from by have := Finset.mem_range.1 hj; show n + j < J ω; omega)
    (fun _ => (1 : ℝ≥0∞)), Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-! ## Sums and counts up to an index that depends on the outcome -/

/-- **The mean of a sum over the indices from a number to an index that depends on the outcome**
(`meanPos_sum_Ico_le`) is at most a constant, when the terms have bounded second moments and the
index exceeds the number by more than `i` with a probability that decays exponentially in `i`:
each term is at most `t / 2` times its square plus `1 / (2 t)` on the event that it is summed,
for every `t > 0`, and `t` is taken to decay at half the rate of the probability. -/
theorem meanPos_sum_Ico_le {X : ℕ → Ω → ℝ} (hX : ∀ k ω, 0 ≤ X k ω) {J : Ω → ℕ} {n : ℕ}
    {K C α : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hα : 0 < α)
    (hX2 : ∀ k, meanPos P (fun ω => X k ω ^ 2) ≤ ENNReal.ofReal K)
    (hJ : ∀ i : ℕ, P {ω | n + i < J ω} ≤ ENNReal.ofReal (C * Real.exp (-α * i))) :
    meanPos P (fun ω => ∑ k ∈ Finset.Ico n (J ω), X k ω)
      ≤ ENNReal.ofReal ((K + C) / 2 * (1 - Real.exp (-α / 2))⁻¹) := by
  set r : ℝ := Real.exp (-α / 2) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have h : r < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at h
  have hr2 : ∀ i : ℕ, Real.exp (-α * i) = (r ^ i) ^ 2 := fun i => by
    rw [hr, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hri : ∀ i : ℕ, 0 < r ^ i := fun i => pow_pos hr0 i
  have ha : ∀ i : ℕ, 0 ≤ r ^ i / 2 := fun i => (div_pos (hri i) two_pos).le
  have hb : ∀ i : ℕ, 0 ≤ 1 / (2 * r ^ i) := fun i =>
    (one_div_pos.2 (mul_pos two_pos (hri i))).le
  let g : ℕ → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (r ^ i / 2 * X (n + i) ω ^ 2)
    + ({ω | n + i < J ω}).indicator (fun _ => ENNReal.ofReal (1 / (2 * r ^ i))) ω
  have hpt : ∀ ω, ENNReal.ofReal (∑ k ∈ Finset.Ico n (J ω), X k ω) ≤ ∑' i, g i ω :=
    fun ω => by
      rw [Finset.sum_Ico_eq_sum_range, ENNReal.ofReal_sum_of_nonneg fun i _ => hX _ ω]
      refine le_trans (Finset.sum_le_sum fun i hi => ?_)
        (sum_le_tsum (Finset.range (J ω - n)))
      have hmem : ω ∈ {ω' | n + i < J ω'} := by
        have := Finset.mem_range.1 hi
        show n + i < J ω
        omega
      show ENNReal.ofReal (X (n + i) ω) ≤ ENNReal.ofReal (r ^ i / 2 * X (n + i) ω ^ 2)
        + ({ω | n + i < J ω}).indicator (fun _ => ENNReal.ofReal (1 / (2 * r ^ i))) ω
      rw [Set.indicator_of_mem hmem,
        ← ENNReal.ofReal_add (mul_nonneg (ha i) (sq_nonneg _)) (hb i)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : r ^ i / 2 * X (n + i) ω ^ 2 + 1 / (2 * r ^ i) - X (n + i) ω
          = (r ^ i * X (n + i) ω - 1) ^ 2 / (2 * r ^ i) := by
        have := (hri i).ne'
        field_simp
        ring
      have h2 : 0 ≤ (r ^ i * X (n + i) ω - 1) ^ 2 / (2 * r ^ i) :=
        div_nonneg (sq_nonneg _) (mul_pos two_pos (hri i)).le
      linarith
  have hterm : ∀ i, upperLintegral P (g i) ≤ ENNReal.ofReal ((K + C) / 2 * r ^ i) :=
    fun i => by
      refine (upperLintegral_add_le _ _).trans ?_
      have h1 : upperLintegral P (fun ω => ENNReal.ofReal (r ^ i / 2 * X (n + i) ω ^ 2))
          ≤ ENNReal.ofReal (r ^ i / 2) * ENNReal.ofReal K :=
        (meanPos_const_mul_le (ha i) _).trans (mul_le_mul' le_rfl (hX2 _))
      have h2 : upperLintegral P
          (({ω | n + i < J ω}).indicator fun _ => ENNReal.ofReal (1 / (2 * r ^ i)))
          ≤ ENNReal.ofReal (1 / (2 * r ^ i)) * ENNReal.ofReal (C * (r ^ i) ^ 2) :=
        (upperLintegral_indicator_le _ _).trans
          (mul_le_mul' le_rfl ((hJ i).trans (le_of_eq (by rw [hr2]))))
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (ha i), ← ENNReal.ofReal_mul (hb i),
        ← ENNReal.ofReal_add (mul_nonneg (ha i) hK)
          (mul_nonneg (hb i) (mul_nonneg hC (sq_nonneg _)))]
      congr 1
      have := (hri i).ne'
      field_simp
  calc meanPos P (fun ω => ∑ k ∈ Finset.Ico n (J ω), X k ω)
      ≤ upperLintegral P (fun ω => ∑' i, g i ω) := upperLintegral_mono hpt
    _ ≤ ∑' i, upperLintegral P (g i) := upperLintegral_tsum_le g
    _ ≤ ∑' i, ENNReal.ofReal ((K + C) / 2 * r ^ i) := tsum_le_tsum hterm
    _ = ENNReal.ofReal ((K + C) / 2 * (1 - r)⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun i => mul_nonneg (by linarith) (hri i).le)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hr0.le hr1]

open Classical in
/-- **The mean rate of a count of events up to an index that depends on the outcome, with a
bound of the probabilities from an index on** (`MeanRateLe.count_le_index_of_le`):
`MeanRateLe.count_le_index` when the bound `p` of the probabilities holds for the events of
index at least `k₀` only. The events before `k₀` add at most `k₀`. -/
theorem MeanRateLe.count_le_index_of_le [IsProbabilityMeasure P] {A : ℕ → ℕ → Set Ω}
    {J : ℕ → Ω → ℕ} {n : ℕ → ℕ} {p ν : ℝ} (k₀ : ℕ) (hp0 : 0 ≤ p) (hν : 0 ≤ ν)
    (hp : ∀ N k, k₀ ≤ k → P (A N k) ≤ ENNReal.ofReal p)
    (hn : GrowthRateLe (fun N => (n N : ℝ)) ν)
    (hJ : MeanRateLe P (fun N ω => (J N ω : ℝ) - n N) 0) :
    MeanRateLe P (fun N ω =>
      (((Finset.range (J N ω)).filter fun k => ω ∈ A N k).card : ℝ)) (p * ν) := by
  have hp' : ∀ N k, P {ω | k₀ ≤ k ∧ ω ∈ A N k} ≤ ENNReal.ofReal p := fun N k => by
    by_cases hk : k₀ ≤ k
    · exact (measure_mono (show {ω | k₀ ≤ k ∧ ω ∈ A N k} ⊆ A N k from
        fun ω hω => hω.2)).trans (hp N k hk)
    · have he : {ω | k₀ ≤ k ∧ ω ∈ A N k} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => hk hω.1
      rw [he, measure_empty]
      exact bot_le
  have h := MeanRateLe.count_le_index (A := fun N k => {ω | k₀ ≤ k ∧ ω ∈ A N k}) hp0 hν hp'
    hn hJ
  refine (((MeanRateLe.const (P := P) (k₀ : ℝ)).add h).mono
    (le_of_eq (zero_add _))).mono_fun fun N => ae_of_all _ fun ω => ?_
  have hsub : (Finset.range (J N ω)).filter (fun k => ω ∈ A N k)
      ⊆ Finset.range k₀
        ∪ (Finset.range (J N ω)).filter (fun k => ω ∈ {ω | k₀ ≤ k ∧ ω ∈ A N k}) :=
    fun k hk => by
      rw [Finset.mem_filter] at hk
      rcases lt_or_ge k k₀ with h | h
      · exact Finset.mem_union_left _ (Finset.mem_range.2 h)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk.1, h, hk.2⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  rw [Nat.cast_add] at hc'
  convert hc'

end Unisono.Solutions.Adaptive
