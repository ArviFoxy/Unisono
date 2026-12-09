/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.QueueErgodicRate

/-!
# Long-run averages up to a horizon that runs ahead by a sublinear amount

What accrues in the first `N` seconds of a run is bounded by costs of events up to a later
time: a frame captured before second `N` is played later, and a late block is recorded later.
If the later time `K N` exceeds `N` by an amount that is sublinear in `N`, the long-run average
is the same.

* `limsup_avg_le_of_horizon`: if `X N` is at most the sum of the first `K N` costs `Y n`, the
  costs have long-run average at most `C < ∞`, and for every `η > 0` the horizon `K N` is at
  most `(ρ + η) N` plus a constant, then `X N / N` has limit superior at most `ρ C`. The
  horizon counts samples, blocks or records, of which `ρ` come up per second.
* `ae_sublinear_of_expTail`: variables `V n` whose tails are below one exponential are almost
  surely sublinear in `n`: for every `η > 0`, `V n ≤ η n` plus a constant.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Filter Finset MeasureTheory
open scoped ENNReal Topology

/-- **Long-run averages up to a horizon of a given rate** (`limsup_avg_le_of_horizon`). If
`X N` is at most the sum of the first `K N` costs `Y n`, the costs have long-run average at most
`C < ∞`, and for every `η > 0` the horizon `K N` is at most `(ρ + η) N` plus a constant, then
`X N / N` has limit superior at most `ρ C`. -/
theorem limsup_avg_le_of_horizon {X Y : ℕ → ℝ≥0∞} {K : ℕ → ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hX : ∀ N, X N ≤ ∑ n ∈ range (K N), Y n)
    (hK : ∀ η : ℝ, 0 < η → ∃ b : ℝ, ∀ N, (K N : ℝ) ≤ (ρ + η) * N + b) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hY : limsup (fun N : ℕ => (∑ n ∈ range N, Y n) / (N : ℝ≥0∞)) atTop ≤ C) :
    limsup (fun N : ℕ => X N / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal ρ * C := by
  have hstep : ∀ η : ℝ, 0 < η →
      limsup (fun N : ℕ => X N / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (ρ + 2 * η) * C := by
    intro η hη
    obtain ⟨b, hb⟩ := hK η hη
    -- a horizon that tends to infinity: add `⌈η N⌉`
    have hKt : Tendsto (fun N => K N + ⌈η * (N : ℝ)⌉₊) atTop atTop := by
      refine tendsto_atTop_mono (fun N => le_add_self) ?_
      refine tendsto_atTop_atTop.2 fun M => ⟨⌈(M : ℝ) / η⌉₊, fun N hN => ?_⟩
      have h1 : (M : ℝ) / η ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
      have h2 : (M : ℝ) ≤ η * N := by
        rw [div_le_iff₀ hη] at h1
        linarith
      exact_mod_cast h2.trans (Nat.le_ceil _)
    have hK' : ∀ N, ((K N + ⌈η * (N : ℝ)⌉₊ : ℕ) : ℝ) ≤ (ρ + 2 * η) * N + (b + 1) := fun N => by
      have hN : (0 : ℝ) ≤ η * N := mul_nonneg hη.le (Nat.cast_nonneg N)
      have h1 := Nat.ceil_lt_add_one hN
      push_cast
      nlinarith [hb N]
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun N => ?_))
      (limsup_sum_index_le hKt hK' hC hY)
    exact ENNReal.div_le_div_right ((hX N).trans
      (sum_le_sum_of_subset (range_mono (Nat.le_add_right _ _)))) _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hCr : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  have hη : 0 < (ε : ℝ) / (2 * (C.toReal + 1)) := div_pos (by exact_mod_cast hε) (by linarith)
  refine (hstep _ hη).trans ?_
  rw [ENNReal.ofReal_add hρ (by linarith), add_mul]
  refine add_le_add le_rfl ?_
  calc ENNReal.ofReal (2 * ((ε : ℝ) / (2 * (C.toReal + 1)))) * C
      = ENNReal.ofReal (2 * ((ε : ℝ) / (2 * (C.toReal + 1)))) * ENNReal.ofReal C.toReal := by
        rw [ENNReal.ofReal_toReal hC]
    _ = ENNReal.ofReal (2 * ((ε : ℝ) / (2 * (C.toReal + 1))) * C.toReal) :=
        (ENNReal.ofReal_mul (by linarith)).symm
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (by
        have h1 : 2 * ((ε : ℝ) / (2 * (C.toReal + 1))) = (ε : ℝ) / (C.toReal + 1) := by
          field_simp
        rw [h1, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        have : (0 : ℝ) ≤ ε := ε.coe_nonneg
        nlinarith)
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- **Variables with one exponential tail are almost surely sublinear**
(`ae_sublinear_of_expTail`). If `P (V n > x) ≤ C exp (-α x)` for every `n` and `x ≥ 0`, with
`α > 0`, then almost surely, for every `η > 0`, there is a constant `b` with `V n ≤ η n + b` for
all `n`. This is the first Borel–Cantelli lemma: the probabilities of `V n > η n` are summable. -/
theorem ae_sublinear_of_expTail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {V : ℕ → Ω → ℝ}
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hV : ∀ n (x : ℝ), 0 ≤ x → P {ω | x < V n ω} ≤ ENNReal.ofReal (C * Real.exp (-α * x))) :
    ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η → ∃ b : ℝ, ∀ n : ℕ, V n ω ≤ η * n + b := by
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ω ∉ {ω | (1 / ((j : ℝ) + 1)) * n < V n ω} := fun j => by
    have hη : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    set r := Real.exp (-α * (1 / ((j : ℝ) + 1))) with hr
    have hr1 : r < 1 :=
      (Real.exp_lt_exp.2 (show -α * (1 / ((j : ℝ) + 1)) < 0 by nlinarith)).trans_eq
        Real.exp_zero
    have hsum : Summable fun n : ℕ => C * r ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left C
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_
      (tsum_le_tsum fun n => hV n (1 / ((j : ℝ) + 1) * n) (by positivity)))
    have heq : ∀ n : ℕ, ENNReal.ofReal (C * Real.exp (-α * (1 / ((j : ℝ) + 1) * n)))
        = ENNReal.ofReal (C * r ^ n) := fun n => by
      rw [hr, ← Real.exp_natCast_mul]
      congr 3
      ring
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg hC (pow_nonneg (Real.exp_pos _).le n)) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.2 hj] with ω hω η hη
  obtain ⟨j, hjη⟩ := exists_nat_one_div_lt hη
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hω j)
  refine ⟨∑ i ∈ range n₀, |V i ω|, fun n => ?_⟩
  have hb : 0 ≤ ∑ i ∈ range n₀, |V i ω| := sum_nonneg fun i _ => abs_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases lt_or_ge n n₀ with h | h
  · have h1 : |V n ω| ≤ ∑ i ∈ range n₀, |V i ω| :=
      single_le_sum (f := fun i => |V i ω|) (fun i _ => abs_nonneg _) (mem_range.2 h)
    nlinarith [le_abs_self (V n ω)]
  · have h1 : V n ω ≤ 1 / ((j : ℝ) + 1) * n := not_lt.1 (hn₀ n h)
    have h2 : 1 / ((j : ℝ) + 1) * n ≤ η * n := mul_le_mul_of_nonneg_right hjη.le hn
    linarith

end Unisono.Solutions.Adaptive
