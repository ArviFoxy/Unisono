/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmEpochErm

/-!
# Where the fields of a run package come from

Lemmas that give fields of `RunPackage` and `LongRunWitness` of
`Unisono.Solutions.Adaptive.AlgorithmEstClosure`.

* `cost_le_of_erm`: the cost of the levels and the outputs of a cell from the risk of the level
  choice, for `RunPackage.cost`.
* `ae_tendsto_average_zero_of_sq` and `limsup_le_liminf_of_average`: the convergence of the averages
  of the costs of the cells from a bound of the variance of their sums, for
  `LongRunWitness.converges`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Solutions.Optimal.V2
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

section ErmCost

variable {R : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **The cost of levels and outputs from the risk of the level choice** (`cost_le_of_erm`). If the
levels `L` have expected cost at most `U` with the delay costs `G ω r` (a miss curve that may depend
on the outcome, such as the one at the realized splits), and the outputs cost at most the expected
delay cost at the levels plus `e`, then levels and outputs together cost at most `U + e`. To this
`RunPackage.cost` adds the weighted fluctuation of the levels, and what the shift exceeds them by.
-/
theorem cost_le_of_erm {P : Measure Ω} (c : Weights) (L_tgt : ℝ) (G : Ω → Fin R → ℝ → ℝ)
    (L : Ω → Fin R → ℝ) {U o e : ℝ}
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hG : Integrable (fun ω => (R : ℝ)⁻¹ * ∑ r, G ω r (L ω r)) P)
    (herm : ∫ ω, coupledObj R c L_tgt (G ω) (L ω) ∂P ≤ U)
    (hout : o ≤ ∫ ω, (R : ℝ)⁻¹ * ∑ r, G ω r (L ω r) ∂P + e) :
    ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P + o ≤ U + e := by
  have h1 : ∫ ω, coupledObj R c L_tgt (G ω) (L ω) ∂P
      = ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P
        + ∫ ω, (R : ℝ)⁻¹ * ∑ r, G ω r (L ω r) ∂P := by
    simp_rw [fun ω => coupledObj_eq_zero_add_delay R c L_tgt (G ω) (L ω)]
    exact integral_add hobj hG
  linarith

end ErmCost

section Averages

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Averages of deviations with variance linear in their number tend to zero**
(`ae_tendsto_average_zero_of_sq`). For deviations of size at most `C` whose sum of the first `M` has
second moment at most `K M`, the average of the first `M` tends to zero almost surely. -/
theorem ae_tendsto_average_zero_of_sq {P : Measure Ω} {Z : ℕ → Ω → ℝ} {C K : ℝ}
    (hZm : ∀ e, AEMeasurable (Z e) P) (hZ : ∀ e ω, |Z e ω| ≤ C)
    (hsq : ∀ M : ℕ, ∫⁻ ω, ENNReal.ofReal ((∑ e ∈ Finset.range M, Z e ω) ^ 2) ∂P
      ≤ ENNReal.ofReal (K * M)) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ => (∑ e ∈ Finset.range M, Z e ω) / M) atTop (𝓝 0) := by
  set S : ℕ → Ω → ℝ := fun M ω => ∑ e ∈ Finset.range M, Z e ω with hS
  have hSm : ∀ M, AEMeasurable (S M) P := fun M =>
    Finset.aemeasurable_fun_sum _ fun e _ => hZm e
  -- along the squares, the squares of the averages are summable
  have hsum : ∑' n : ℕ, ENNReal.ofReal (|K| * (1 / ((n : ℝ) + 1) ^ 2)) ≠ ⊤ := by
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), 1 / ((n : ℝ) + 1) ^ 2
        ≤ 2 - 1 / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => norm_num
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have h1 : 1 / (((N + 1 : ℕ) : ℝ) + 1) ^ 2
            ≤ 1 / ((N : ℝ) + 1) - 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        linarith
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := |K| * 2))
      (ENNReal.tsum_le_of_sum_range_le fun N => ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K))
    have h2 := hpart N
    rw [Finset.sum_range_succ] at h2
    have h3 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) ^ 2 := by positivity
    have h4 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith
  have hint : ∀ᵐ ω ∂P,
      ∑' n : ℕ, ENNReal.ofReal ((S ((n + 1) ^ 2) ω / ((n : ℝ) + 1) ^ 2) ^ 2) < ⊤ := by
    refine ae_lt_top' (AEMeasurable.tsum fun n =>
      (((hSm _).div_const _).pow_const 2).ennreal_ofReal) ?_
    rw [lintegral_tsum fun n => (((hSm _).div_const _).pow_const 2).ennreal_ofReal]
    refine ne_top_of_le_ne_top hsum (tsum_le_tsum fun n => ?_)
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    calc ∫⁻ ω, ENNReal.ofReal ((S ((n + 1) ^ 2) ω / ((n : ℝ) + 1) ^ 2) ^ 2) ∂P
        = ∫⁻ ω, ENNReal.ofReal (1 / (((n : ℝ) + 1) ^ 2) ^ 2)
            * ENNReal.ofReal (S ((n + 1) ^ 2) ω ^ 2) ∂P := lintegral_congr fun ω => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ = ENNReal.ofReal (1 / (((n : ℝ) + 1) ^ 2) ^ 2)
            * ∫⁻ ω, ENNReal.ofReal (S ((n + 1) ^ 2) ω ^ 2) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 / (((n : ℝ) + 1) ^ 2) ^ 2)
            * ENNReal.ofReal (K * ((n + 1) ^ 2 : ℕ)) := mul_le_mul_right (hsq _) _
      _ ≤ ENNReal.ofReal (|K| * (1 / ((n : ℝ) + 1) ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : 1 / (((n : ℝ) + 1) ^ 2) ^ 2 * (K * ((n + 1) ^ 2 : ℕ))
              = K * (1 / ((n : ℝ) + 1) ^ 2) := by
            push_cast
            field_simp
          rw [e]
          exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  filter_upwards [hint] with ω hω
  -- the averages along the squares
  have h1 : Tendsto (fun n : ℕ => (S ((n + 1) ^ 2) ω / ((n : ℝ) + 1) ^ 2) ^ 2) atTop (𝓝 0) := by
    have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    refine h3.congr fun n => ?_
    simp only [Function.comp]
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h2 : Tendsto (fun n : ℕ => |S ((n + 1) ^ 2) ω / ((n : ℝ) + 1) ^ 2|) atTop (𝓝 0) := by
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h3
    exact h3.congr fun n => Real.sqrt_sq_eq_abs _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hZ 0 ω)
  -- between the squares
  have hroot : Tendsto (fun M : ℕ => Nat.sqrt M - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (tendsto_atTop_atTop.2 fun b =>
      ⟨b * b, fun M hM => Nat.le_sqrt.2 hM⟩)
  have h4 : Tendsto (fun n : ℕ => |S ((n + 1) ^ 2) ω / ((n : ℝ) + 1) ^ 2|
      + 2 * C * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using h2.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * C))
  refine squeeze_zero_norm' ?_ (h4.comp hroot)
  filter_upwards [eventually_ge_atTop 1] with M hM
  set n := Nat.sqrt M - 1 with hn
  have hs1 : 1 ≤ Nat.sqrt M := Nat.le_sqrt.2 (by omega)
  have hn1 : n + 1 = Nat.sqrt M := by omega
  have hlo : (n + 1) ^ 2 ≤ M := by rw [hn1]; exact Nat.sqrt_le' M
  have hhi : M ≤ (n + 1) ^ 2 + 2 * (n + 1) := by
    have h := Nat.sqrt_le_add M
    rw [← hn1] at h
    nlinarith
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hnR : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have hloR : ((n : ℝ) + 1) ^ 2 ≤ M := by exact_mod_cast hlo
  have hhiR : (M : ℝ) - ((n : ℝ) + 1) ^ 2 ≤ 2 * ((n : ℝ) + 1) := by
    have : (M : ℝ) ≤ ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) := by exact_mod_cast hhi
    linarith
  have hdiff : |S M ω - S ((n + 1) ^ 2) ω| ≤ C * (M - ((n : ℝ) + 1) ^ 2) := by
    have e : S M ω - S ((n + 1) ^ 2) ω = ∑ e ∈ Finset.Ico ((n + 1) ^ 2) M, Z e ω := by
      rw [Finset.sum_Ico_eq_sub _ hlo]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => hZ e ω).trans ?_)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hlo, mul_comm]
    push_cast
    exact le_rfl
  rw [Real.norm_eq_abs]
  show |S M ω / M| ≤ |S ((n + 1) ^ 2) ω / ((n : ℝ) + 1) ^ 2| + 2 * C * (1 / ((n : ℝ) + 1))
  rw [abs_div, abs_of_pos hMR, abs_div, abs_of_pos hnR]
  have hstep : |S M ω| ≤ |S ((n + 1) ^ 2) ω| + C * (2 * ((n : ℝ) + 1)) := by
    have h5 := abs_sub_abs_le_abs_sub (S M ω) (S ((n + 1) ^ 2) ω)
    have h6 := mul_le_mul_of_nonneg_left hhiR hC0
    linarith
  calc |S M ω| / M ≤ (|S ((n + 1) ^ 2) ω| + C * (2 * ((n : ℝ) + 1))) / ((n : ℝ) + 1) ^ 2 :=
        div_le_div₀ (by positivity) hstep hnR hloR
    _ = |S ((n + 1) ^ 2) ω| / ((n : ℝ) + 1) ^ 2 + 2 * C * (1 / ((n : ℝ) + 1)) := by
        field_simp

/-- Averages of nonnegative numbers `x e` converge when those of `y e` do and the deviations average
out: the form in which `ae_tendsto_average_zero_of_sq` gives `LongRunWitness.converges`. -/
theorem limsup_le_liminf_of_average {x y : ℕ → ℝ} (hx : ∀ e, 0 ≤ x e) {ℓ : ℝ}
    (hdev : Tendsto (fun M : ℕ => (∑ e ∈ Finset.range M, (x e - y e)) / M) atTop (𝓝 0))
    (hy : Tendsto (fun M : ℕ => (∑ e ∈ Finset.range M, y e) / M) atTop (𝓝 ℓ)) :
    limsup (fun M : ℕ => (∑ e ∈ Finset.range M, ENNReal.ofReal (x e)) / M) atTop
      ≤ liminf (fun M : ℕ => (∑ e ∈ Finset.range M, ENNReal.ofReal (x e)) / M) atTop := by
  have h1 : Tendsto (fun M : ℕ => (∑ e ∈ Finset.range M, x e) / M) atTop (𝓝 ℓ) := by
    have h2 := hdev.add hy
    rw [zero_add] at h2
    refine h2.congr fun M => ?_
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  have h3 : Tendsto (fun M : ℕ => (∑ e ∈ Finset.range M, ENNReal.ofReal (x e)) / M) atTop
      (𝓝 (ENNReal.ofReal ℓ)) := by
    refine (ENNReal.tendsto_ofReal h1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hM), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun e _ => hx e]
  rw [h3.limsup_eq, h3.liminf_eq]

end Averages

end Unisono.Solutions.Adaptive
