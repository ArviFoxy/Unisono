/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.CodedOptimalAssembly
public import Unisono.Solutions.Adaptive.FullCellsWitness
public import Unisono.Solutions.NoArqLowerBound
public import Unisono.Solutions.StarLowerBound

/-!
# Numerical Evaluation Toolkit for Adaptive Streaming Cost Bounds

`norm_num`-friendly rational evaluators and direct-on-`expectedCost` wrappers connecting the
adaptive coded solution (`adaptiveCodedSolutionOfTold`) to concrete regime evaluations across
arbitrary cost-weight profiles:

1. **Section 1 — Rational-friendly exponential and `FullCellsWitness` tail evaluators:**
   Padé `[1/1]` and Taylor upper/lower bounds on `Real.exp` (both single-step and power-split),
   purely rational bounds for `quietCellProb`, `mergedCellMgfProd`, `busyGainBound`,
   `idleGainBound`, and `quadTailConst α 1 a b K / (1 - ρ)`.
2. **Section 2 — Direct-on-`expectedCost` ratio and strict-separation evaluators:**
   one-call multiplicative `(1 + δ)` optimality directly on
   `(adaptiveCodedSolutionOfTold …).expectedCost` against both `CodedCompared` and uncoded
   `Compared` competitors, plus direct strict `<` separation against any silent or
   eventually-silent solution, any handover-only (`NoArq`) solution, any `IsStar` solution, and
   any baseline with a proved real lower bound (`FixedDelay`, `Controller.combined`, etc.).
3. **Section 3 — Exact `Beta(a, a)`, `expMeasure`, Dirac/bounded, and mixture `SubExpLaw`
   constructors:** closed-form means, variances, survival tails, Padé rational `SubExpLaw`
   witnesses, and two-component / finite convex mixture and hyper-exponential combinators.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
  MeasureTheory ProbabilityTheory Filter Finset
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal

/-! ## Section 1 — Rational-Friendly Elementary Exponential & Tail Evaluators -/

section ExponentialBounds

/-- **Padé `[1/1]` upper bound on `Real.exp`:** for `0 ≤ x < 2`,
`Real.exp x ≤ (2 + x) / (2 - x)` (accurate to `O(x ^ 3 / 12)`). -/
theorem exp_le_pade11 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    Real.exp x ≤ (2 + x) / (2 - x) := by
  have h2x : 0 < 2 - x := sub_pos.mpr hx2
  rw [le_div_iff₀ h2x]
  let g : ℝ → ℝ := fun t => (2 - t) * Real.exp t - (2 + t)
  let g' : ℝ → ℝ := fun t => (1 - t) * Real.exp t - 1
  have hg'_deriv : ∀ t, HasDerivAt g' (-t * Real.exp t) t := fun t => by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul (Real.hasDerivAt_exp t)
    convert h1.sub (hasDerivAt_const t (1 : ℝ)) using 1
    simp only [Pi.sub_apply]; ring
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have h1 := ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)).mul (Real.hasDerivAt_exp t)
    convert h1.sub ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id' t)) using 1
    show (1 - t) * Real.exp t - 1 = _; simp only [Pi.sub_apply]; ring
  have hg'_anti : AntitoneOn g' (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg'_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [(hg'_deriv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        nlinarith [Real.exp_pos t]
  have hg'_nonpos : ∀ t ∈ Set.Ici (0 : ℝ), g' t ≤ 0 := fun t ht => by
    have h := hg'_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    simpa [g'] using h
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [(hg_deriv t).deriv]
        exact hg'_nonpos t (interior_subset ht)
  have hle : g x ≤ g 0 := hg_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx0 hx0
  simp only [g, sub_zero, Real.exp_zero, mul_one, add_zero, sub_self] at hle
  linarith

/-- One-line Padé `[1/1]` upper bound `Real.exp x ≤ q` for `0 ≤ x < 2`. -/
theorem exp_le_of_pade11 {x q : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2)
    (hq : (2 + x) / (2 - x) ≤ q) : Real.exp x ≤ q :=
  (exp_le_pade11 hx0 hx2).trans hq

/-- **Padé `[1/1]` lower bound on `Real.exp (-x)`:** for `0 ≤ x < 2`,
`(2 - x) / (2 + x) ≤ Real.exp (-x)`. -/
theorem exp_neg_ge_pade11 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    (2 - x) / (2 + x) ≤ Real.exp (-x) := by
  have h1 := exp_le_pade11 hx0 hx2
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have h2 : ((2 + x) / (2 - x))⁻¹ ≤ (Real.exp x)⁻¹ := inv_anti₀ hpos h1
  rwa [inv_div, ← Real.exp_neg] at h2

/-- One-line Padé `[1/1]` lower bound `q ≤ Real.exp (-x)` for `0 ≤ x < 2`. -/
theorem le_exp_neg_of_pade11 {x q : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2)
    (hq : q ≤ (2 - x) / (2 + x)) : q ≤ Real.exp (-x) :=
  hq.trans (exp_neg_ge_pade11 hx0 hx2)

/-- First-order lower bound `1 - x ≤ Real.exp (-x)` valid for every `x : ℝ`. -/
theorem exp_neg_ge_one_sub (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

/-- Degree-3 Taylor lower bound on `Real.exp (-x)` for `0 ≤ x`:
`1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x)`. -/
theorem exp_neg_ge_taylor3 {x : ℝ} (hx0 : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let h : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  let h' : ℝ → ℝ := fun t => -Real.exp (-t) + (1 - t + t ^ 2 / 2)
  have hh'_deriv : ∀ t, HasDerivAt h' (Real.exp (-t) - (1 - t)) t := fun t => by
    have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id' t).neg.exp
    have hp : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + t) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      norm_num
    convert he.neg.add hp using 1
    ring
  have hh_deriv : ∀ t, HasDerivAt h (h' t) t := fun t => by
    have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id' t).neg.exp
    have hp : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        (((hasDerivAt_id' t).pow 2).div_const 2)).sub
        (((hasDerivAt_id' t).pow 3).div_const 6) using 1
      norm_num; ring
    convert he.sub hp using 1
    show -Real.exp (-t) + (1 - t + t ^ 2 / 2) = _; ring
  have hh'_mono : MonotoneOn h' (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hh'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh'_deriv t).differentiableAt.differentiableWithinAt)
      fun t _ => by rw [(hh'_deriv t).deriv]; linarith [exp_neg_ge_one_sub t]
  have hh_mono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [(hh_deriv t).deriv]
        have h0 := hh'_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
          (interior_subset ht) (interior_subset ht)
        simpa [h'] using h0
  have h0 := hh_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx0 hx0
  simp only [h, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h0
  linarith

/-- Power-split Padé `[1/1]` upper bound for arbitrary `0 ≤ x < 2 * m` (`m ≥ 1`):
`Real.exp x ≤ ((2 + x / m) / (2 - x / m)) ^ m`. -/
theorem exp_le_pow_pade11 {x : ℝ} (hx0 : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (hxm : x < 2 * (m : ℝ)) :
    Real.exp x ≤ ((2 + x / (m : ℝ)) / (2 - x / (m : ℝ))) ^ m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsplit : Real.exp x = Real.exp (x / (m : ℝ)) ^ m := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp [hm0.ne']
  rw [hsplit]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (exp_le_pade11 (div_nonneg hx0 hm0.le) ((div_lt_iff₀ hm0).mpr hxm)) m

/-- Power-split Padé `[1/1]` lower bound for arbitrary `0 ≤ x < 2 * m` (`m ≥ 1`):
`((2 - x / m) / (2 + x / m)) ^ m ≤ Real.exp (-x)`. -/
theorem exp_neg_ge_pow_pade11 {x : ℝ} (hx0 : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (hxm : x < 2 * (m : ℝ)) :
    ((2 - x / (m : ℝ)) / (2 + x / (m : ℝ))) ^ m ≤ Real.exp (-x) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsplit : Real.exp (-x) = Real.exp (-(x / (m : ℝ))) ^ m := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp [hm0.ne']
  have hlt : x / (m : ℝ) < 2 := (div_lt_iff₀ hm0).mpr hxm
  have hnn : 0 ≤ (2 - x / (m : ℝ)) / (2 + x / (m : ℝ)) :=
    div_nonneg (by linarith) (by positivity)
  rw [hsplit]
  exact pow_le_pow_left₀ hnn (exp_neg_ge_pade11 (div_nonneg hx0 hm0.le) hlt) m

/-- One-line power-split Padé `[1/1]` upper bound `Real.exp x ≤ q` for `0 ≤ x < 2 * m`. -/
theorem exp_le_of_pow_pade11 {x q : ℝ} (hx0 : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (hxm : x < 2 * (m : ℝ)) (hq : ((2 + x / (m : ℝ)) / (2 - x / (m : ℝ))) ^ m ≤ q) :
    Real.exp x ≤ q :=
  (exp_le_pow_pade11 hx0 hm hxm).trans hq

/-- One-line power-split Padé `[1/1]` lower bound `q ≤ Real.exp (-x)` for `0 ≤ x < 2 * m`. -/
theorem le_exp_neg_of_pow_pade11 {x q : ℝ} (hx0 : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (hxm : x < 2 * (m : ℝ)) (hq : q ≤ ((2 - x / (m : ℝ)) / (2 + x / (m : ℝ))) ^ m) :
    q ≤ Real.exp (-x) :=
  hq.trans (exp_neg_ge_pow_pade11 hx0 hm hxm)

/-- One-line degree-3 reciprocal upper bound `Real.exp (-x) ≤ q` for `0 ≤ x`. -/
theorem exp_neg_le_of_poly3 {x q : ℝ} (hx0 : 0 ≤ x)
    (hq : 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6) ≤ q) : Real.exp (-x) ≤ q :=
  (exp_neg_le_inv_poly3 hx0).trans hq

/-- One-line power-split degree-2 reciprocal upper bound `Real.exp (-x) ≤ q`. -/
theorem exp_neg_le_of_pow_poly2 {x q : ℝ} (hx0 : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (hq : (1 / (1 + x / (m : ℝ) + (x / (m : ℝ)) ^ 2 / 2)) ^ m ≤ q) :
    Real.exp (-x) ≤ q :=
  (exp_neg_le_pow_inv_poly2 hx0 hm).trans hq

/-- Rational upper bound `Real.exp 1 ≤ 3` (via Padé `[1/1]` at `x = 1`). -/
theorem exp_one_le_three : Real.exp 1 ≤ 3 :=
  exp_le_of_pade11 zero_le_one (by norm_num) (by norm_num)

/-- Rational lower bound `163 / 60 ≤ Real.exp 1` (`≈ 2.7167`, from degree-5 Taylor sum). -/
theorem exp_one_ge_163_div_60 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

end ExponentialBounds

section FullCellsEvaluators

/-- **Rational lower bound on `quietCellProb`:** if `∑ j, rate j * W ≤ R_sum`,
`q₀_lo ≤ Real.exp (-R_sum)`, and `pBad ≤ 1`, then
`q₀_lo * (1 - pBad) ≤ quietCellProb rate W pBad`. -/
theorem quietCellProb_ge_of_bounds {m : ℕ} {rate : Fin m → ℝ} {W pBad R_sum q₀_lo : ℝ}
    (hR : ∑ j : Fin m, rate j * W ≤ R_sum) (hq₀ : q₀_lo ≤ Real.exp (-R_sum))
    (hp1 : pBad ≤ 1) :
    q₀_lo * (1 - pBad) ≤ quietCellProb rate W pBad := by
  unfold quietCellProb
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  exact mul_le_mul_of_nonneg_right (hq₀.trans (Real.exp_le_exp.mpr (neg_le_neg hR)))
    (sub_nonneg.mpr hp1)

/-- Purely rational Padé `[1/1]` lower bound on `quietCellProb` (no `Real.exp` in hypotheses). -/
theorem quietCellProb_ge_of_pade {m : ℕ} {rate : Fin m → ℝ} {W pBad R_sum q_lo : ℝ}
    (hR0 : 0 ≤ R_sum) (hR2 : R_sum < 2) (hR : ∑ j : Fin m, rate j * W ≤ R_sum)
    (hp1 : pBad ≤ 1) (hq : q_lo ≤ (2 - R_sum) / (2 + R_sum) * (1 - pBad)) :
    q_lo ≤ quietCellProb rate W pBad :=
  hq.trans (quietCellProb_ge_of_bounds hR (exp_neg_ge_pade11 hR0 hR2) hp1)

/-- **Rational upper bound on `mergedCellMgfProd`:** reduces `mergedCellMgfProd rate M W ≤ M_hi`
to a sum bound `∑ j, rate j * W * (M j - 1) ≤ S_hi` and `Real.exp S_hi ≤ M_hi`. -/
theorem mergedCellMgfProd_le_of_bounds {m : ℕ} {rate M : Fin m → ℝ} {W S_hi M_hi : ℝ}
    (hS : ∑ j : Fin m, rate j * W * (M j - 1) ≤ S_hi) (hE : Real.exp S_hi ≤ M_hi) :
    mergedCellMgfProd rate M W ≤ M_hi := by
  unfold mergedCellMgfProd
  rw [← Real.exp_sum]
  exact (Real.exp_le_exp.mpr hS).trans hE

/-- **Small-tilt upper bound on `mergedCellMgfProd` (`mergedCellMgfProd_small_tilt_le_of_bounds`):**
reduces the small-tilt MGF product of `FullCellsWitness.mergedCellMgfProd_small_tilt` to bounds
`L_hi` on the mean pause load, `C₁_hi` on the curvature sum, and
`Real.exp (θ * L_hi + θ ^ 2 * C₁_hi) ≤ M_hi`. -/
theorem mergedCellMgfProd_small_tilt_le_of_bounds {m : ℕ} {rate : Fin m → ℝ}
    {law : Fin m → Measure ℝ} {W : ℝ} (hW : 0 < W) {θ₀ M₀ : Fin m → ℝ}
    (hθ₀ : ∀ j, θ₀ j ≠ 0) {θ L_hi C₁_hi M_hi : ℝ} (hθ : 0 ≤ θ)
    (hL : ∑ j : Fin m, rate j * (∫ x, x ∂law j) ≤ L_hi)
    (hC₁ : ∑ j : Fin m, rate j * M₀ j / (W * θ₀ j ^ 2) ≤ C₁_hi)
    (hE : Real.exp (θ * L_hi + θ ^ 2 * C₁_hi) ≤ M_hi) :
    mergedCellMgfProd rate
        (fun j => 1 + θ / W * (∫ x, x ∂law j) + M₀ j / θ₀ j ^ 2 * (θ / W) ^ 2) W ≤ M_hi := by
  rw [mergedCellMgfProd_small_tilt hW.ne' hθ₀ θ]
  refine (Real.exp_le_exp.mpr ?_).trans hE
  exact add_le_add (mul_le_mul_of_nonneg_left hL hθ) (mul_le_mul_of_nonneg_left hC₁ (sq_nonneg θ))

/-- Purely rational Padé `[1/1]` version of `mergedCellMgfProd_small_tilt_le_of_bounds`. -/
theorem mergedCellMgfProd_small_tilt_le_of_pade {m : ℕ} {rate : Fin m → ℝ}
    {law : Fin m → Measure ℝ} {W : ℝ} (hW : 0 < W) {θ₀ M₀ : Fin m → ℝ}
    (hθ₀ : ∀ j, θ₀ j ≠ 0) {θ L_hi C₁_hi M_hi : ℝ} (hθ : 0 ≤ θ)
    (hL : ∑ j : Fin m, rate j * (∫ x, x ∂law j) ≤ L_hi)
    (hC₁ : ∑ j : Fin m, rate j * M₀ j / (W * θ₀ j ^ 2) ≤ C₁_hi)
    (hS0 : 0 ≤ θ * L_hi + θ ^ 2 * C₁_hi) (hS2 : θ * L_hi + θ ^ 2 * C₁_hi < 2)
    (hM : (2 + (θ * L_hi + θ ^ 2 * C₁_hi)) / (2 - (θ * L_hi + θ ^ 2 * C₁_hi)) ≤ M_hi) :
    mergedCellMgfProd rate
        (fun j => 1 + θ / W * (∫ x, x ∂law j) + M₀ j / θ₀ j ^ 2 * (θ / W) ^ 2) W ≤ M_hi :=
  mergedCellMgfProd_small_tilt_le_of_bounds hW hθ₀ hθ hL hC₁ (exp_le_of_pade11 hS0 hS2 hM)

/-- **Rational upper bound on `busyGainBound` (`busyGainBound_le_of_bounds`):**
uses monotonicity in `Mprod` and antitonicity in `q₀` (since `exp (α c (1 + b)) ≥ 1`) to reduce
`busyGainBound strict α c q₀ Mprod ≤ ρ` to pure arithmetic inequalities. -/
theorem busyGainBound_le_of_bounds (strict : Bool) {α c q₀ Mprod q₀_lo M_hi e₁ e₂ ρ : ℝ}
    (hα : 0 ≤ α) (hc : 0 ≤ c) (hq₀ : q₀_lo ≤ q₀) (hM : Mprod ≤ M_hi) (hqM : q₀_lo ≤ M_hi)
    (he₁ : Real.exp (α * (1 - c)) ≤ e₁)
    (he₂ : Real.exp (α * c * (1 + bumpSize strict)) ≤ e₂)
    (hnn : 0 ≤ q₀_lo + e₂ * (M_hi - q₀_lo))
    (hρ : e₁ * (q₀_lo + e₂ * (M_hi - q₀_lo)) ≤ ρ) :
    busyGainBound strict α c q₀ Mprod ≤ ρ := by
  unfold busyGainBound
  set E := Real.exp (α * c * (1 + bumpSize strict))
  have hb0 : 0 ≤ bumpSize strict := by unfold bumpSize; split_ifs <;> norm_num
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hinner : q₀ + E * (Mprod - q₀) ≤ q₀_lo + e₂ * (M_hi - q₀_lo) := by
    have h1 : q₀ + E * (Mprod - q₀) = E * Mprod - (E - 1) * q₀ := by ring
    have h2 : q₀_lo + E * (M_hi - q₀_lo) = E * M_hi - (E - 1) * q₀_lo := by ring
    have h3 : E * Mprod ≤ E * M_hi := mul_le_mul_of_nonneg_left hM (by linarith)
    have h4 : (E - 1) * q₀_lo ≤ (E - 1) * q₀ := mul_le_mul_of_nonneg_left hq₀ (by linarith)
    have h5 : E * (M_hi - q₀_lo) ≤ e₂ * (M_hi - q₀_lo) :=
      mul_le_mul_of_nonneg_right he₂ (sub_nonneg.mpr hqM)
    linarith
  calc Real.exp (α * (1 - c)) * (q₀ + E * (Mprod - q₀))
      ≤ Real.exp (α * (1 - c)) * (q₀_lo + e₂ * (M_hi - q₀_lo)) :=
        mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
    _ ≤ e₁ * (q₀_lo + e₂ * (M_hi - q₀_lo)) := mul_le_mul_of_nonneg_right he₁ hnn
    _ ≤ ρ := hρ

/-- **Rational upper bound on `idleGainBound` (`idleGainBound_le_of_bounds`):**
reduces `idleGainBound strict α c q Mprod ≤ ρ` to pure arithmetic inequalities. -/
theorem idleGainBound_le_of_bounds (strict : Bool) {α c q Mprod q_lo M_hi e_idle ρ : ℝ}
    (hq : q_lo ≤ q) (hM : Mprod ≤ M_hi) (hqM : q_lo ≤ M_hi)
    (he : Real.exp (α * (1 + c * bumpSize strict)) ≤ e_idle)
    (hρ : e_idle * (M_hi - q_lo) ≤ ρ) :
    idleGainBound strict α c q Mprod ≤ ρ := by
  unfold idleGainBound
  calc Real.exp (α * (1 + c * bumpSize strict)) * (Mprod - q)
      ≤ Real.exp (α * (1 + c * bumpSize strict)) * (M_hi - q_lo) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ e_idle * (M_hi - q_lo) := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hqM)
    _ ≤ ρ := hρ

/-- **Rational upper bound on `quadTailConst α 1 a b K`:** replaces `Real.exp 1` by any lower
bound `0 < e_lo ≤ Real.exp 1` (e.g. `8 / 3` or `163 / 60`) and `Real.exp (-(α / 2) * K)` by
any rational upper bound `e_tail`. -/
theorem quadTailConst_le_of_bounds {α a b K e_lo e_tail : ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (he_pos : 0 < e_lo) (he_le : e_lo ≤ Real.exp 1)
    (htail : Real.exp (-(α / 2) * K) ≤ e_tail) :
    quadTailConst α 1 a b K
      ≤ (2 * a / (e_lo * α) + 16 * b / (e_lo ^ 2 * α ^ 2)) * e_tail := by
  unfold quadTailConst
  have h1 : a / (Real.exp 1 * (α * 1 / 2)) ≤ 2 * a / (e_lo * α) := by
    have heq1 : a / (Real.exp 1 * (α * 1 / 2)) = 2 * a / (Real.exp 1 * α) := by
      field_simp [(Real.exp_pos 1).ne', hα.ne']
    rw [heq1]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos he_pos hα)
      (mul_le_mul_of_nonneg_right he_le hα.le)
  have h2 : 4 * b / (Real.exp 1 ^ 2 * (α * 1 / 2) ^ 2) ≤ 16 * b / (e_lo ^ 2 * α ^ 2) := by
    have heq2 : 4 * b / (Real.exp 1 ^ 2 * (α * 1 / 2) ^ 2)
        = 16 * b / (Real.exp 1 ^ 2 * α ^ 2) := by
      field_simp [(Real.exp_pos 1).ne', hα.ne']; ring
    rw [heq2]
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos (sq_pos_of_pos he_pos) (sq_pos_of_pos hα))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he_pos.le he_le 2) (sq_nonneg α))
  have h3 : Real.exp (-(α * 1 / 2) * K) ≤ e_tail := by simpa only [mul_one] using htail
  have hsum : 0 ≤ a / (Real.exp 1 * (α * 1 / 2)) + 4 * b / (Real.exp 1 ^ 2 * (α * 1 / 2) ^ 2) := by
    positivity
  exact mul_le_mul (add_le_add h1 h2) h3 (Real.exp_pos _).le (hsum.trans (add_le_add h1 h2))

/-- **Explicit rational upper bound on `a₀ * quadTailConst α 1 a b K / (1 - ρ)`** using
`8 / 3 ≤ Real.exp 1` (`eight_thirds_le_exp_one`), ready for `norm_num`. -/
theorem quadTailConst_div_le_of_bounds {a₀ α a b K ρ e_tail R_hi : ℝ}
    (ha₀ : 0 ≤ a₀) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : ρ < 1)
    (htail : Real.exp (-(α / 2) * K) ≤ e_tail)
    (hR : a₀ * ((3 * a / (4 * α) + 9 * b / (4 * α ^ 2)) * e_tail) / (1 - ρ) ≤ R_hi) :
    a₀ * quadTailConst α 1 a b K / (1 - ρ) ≤ R_hi := by
  have hq := quadTailConst_le_of_bounds hα ha hb (e_lo := 8 / 3) (by norm_num)
    eight_thirds_le_exp_one htail
  have hsimp : 2 * a / ((8 / 3 : ℝ) * α) + 16 * b / ((8 / 3 : ℝ) ^ 2 * α ^ 2)
      = 3 * a / (4 * α) + 9 * b / (4 * α ^ 2) := by
    field_simp [hα.ne']; ring
  rw [hsimp] at hq
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq ha₀) h1ρ.le).trans hR

/-- `ℝ≥0∞` wrapper matching the exact rate expression of
`pauseProcess_hasHybridRate_forwardWait_quad_tail`. -/
theorem quadTailConst_div_ennreal_le_of_bounds {a₀ α a b K ρ e_tail R_hi : ℝ}
    (ha₀ : 0 ≤ a₀) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : ρ < 1)
    (htail : Real.exp (-(α / 2) * K) ≤ e_tail)
    (hR : a₀ * ((3 * a / (4 * α) + 9 * b / (4 * α ^ 2)) * e_tail) / (1 - ρ) ≤ R_hi) :
    ENNReal.ofReal a₀ * (ENNReal.ofReal (quadTailConst α 1 a b K) * ENNReal.ofReal (1 / (1 - ρ)))
      ≤ ENNReal.ofReal R_hi := by
  have hqc : 0 ≤ quadTailConst α 1 a b K := by unfold quadTailConst; positivity
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  rw [← ENNReal.ofReal_mul hqc, ← ENNReal.ofReal_mul ha₀]
  refine ENNReal.ofReal_le_ofReal ?_
  have heq : a₀ * (quadTailConst α 1 a b K * (1 / (1 - ρ)))
      = a₀ * quadTailConst α 1 a b K / (1 - ρ) := by ring
  rw [heq]
  exact quadTailConst_div_le_of_bounds ha₀ hα ha hb hρ htail hR

end FullCellsEvaluators

/-! ## Section 2 — Direct-on-`expectedCost` Lower-Bound & Ratio Evaluators -/

section ExpectedCostEvaluators

variable {H : Type} {R : ℕ}

private theorem holds_hosts_cover_eval {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    {f : Member m} {P : Measure Ω} {world : Ω → World H R} (hW : Holds m f P world) :
    ∀ h : H, h = m.sender ∨ ∃ r : Fin R, m.host r = h := by
  obtain ⟨_, hD, hB⟩ := hW
  have : IsProbabilityMeasure P := hD.prob
  have hω0 : Nonempty Ω := by
    by_contra hne
    have : IsEmpty Ω := not_nonempty_iff.mp hne
    have h1 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    exact one_ne_zero (by rwa [measure_univ] at h1)
  exact hω0.elim fun ω h => (world ω).hosts h |>.elim
    (fun hs => Or.inl (hs.trans (hB ω).sender_eq))
    (fun ⟨r, hr⟩ => Or.inr ⟨r, by rw [← (hB ω).host_eq]; exact hr⟩)

/-- **Universal silence floor on `expectedCost` (`eventually_silent_expectedCost_ge`):**
any solution `τ` whose playback is almost surely eventually `none` on every speaker pays at least
`c.missed * m.rate * exp (-m.clockTolerance)` in `τ.expectedCost`. -/
theorem eventually_silent_expectedCost_ge [DecidableEq H] [Countable H] {Msg Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    (hW : Holds m f P world) (hR : 0 < R) (τ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    (hsil : ∀ᵐ ω ∂P, ∀ r, ∃ K₀, ∀ k, K₀ ≤ k → τ.plays (world ω) lookahead r k = none) :
    ENNReal.ofReal ((c.missed : ℝ) * m.rate * Real.exp (-m.clockTolerance))
      ≤ τ.expectedCost P world lookahead c := by
  have hex := holds_hosts_cover_eval hW
  obtain ⟨D, hD, hB⟩ := hW
  have : IsProbabilityMeasure P := hD.prob
  have hρ : 0 < m.rate * Real.exp (-m.clockTolerance) := mul_pos m.rate_pos (Real.exp_pos _)
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal ((c.missed : ℝ) * (m.rate * Real.exp (-m.clockTolerance)))
      ≤ τ.cost (world ω) lookahead c := by
    filter_upwards [hD.ae_regular, hsil] with ω hd hnone
    have hw_eq : world ω = drawWorld m f hex (D ω) hd := (hB ω).eq_drawWorld hex hd
    refine World.cost_ge_of_eventually_none_rates (world ω) (τ.plays (world ω) lookahead) c hR
      hρ (fun r => (D ω).outAt f r 0) (fun r k => ?_) (fun r T => ?_) hnone
    · rw [hw_eq]; exact (hd.outAt_bounds r k).2
    · rw [hw_eq]; exact hd.out_unbounded r T
  have hlin := lintegral_mono_ae hae
  rw [lintegral_const, measure_univ, mul_one] at hlin
  simpa only [Solution.expectedCost, mul_assoc] using hlin

/-- **One-call multiplicative `(1 + δ)` optimality evaluator (`adaptive_multiplicative_eval`):**
turns explicit real bounds `F_real ≤ universalCodedFloor` and `F_real ≤ universalUncodedFloor`
plus `U ≤ (1 + δ) * F_real` directly into additive-margin and `(1 + δ)` multiplicative optimality
on `(adaptiveCodedSolutionOfTold …).expectedCost` against EVERY `CodedCompared` and EVERY uncoded
`Compared` solution. -/
theorem adaptive_multiplicative_eval [Fintype H] [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+}
    {c : Weights} {u C_lvl U F_real δ : ℝ} (adaptTime : ℝ) (hW : Holds m f P world)
    (hδ : 0 ≤ δ) (hF0 : 0 ≤ F_real)
    (hfloor_c : ENNReal.ofReal F_real ≤ universalCodedFloor m f c u C_lvl)
    (hfloor_u : ENNReal.ofReal F_real ≤ universalUncodedFloor m f c u C_lvl)
    (hU : U ≤ (1 + δ) * F_real)
    (hσ : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - universalCodedFloor m f c u C_lvl ≤ ENNReal.ofReal (δ * F_real))
      ∧ (∀ (Msg' : Type) (σ' : CodedSolution H R Msg'), CodedCompared m f lookahead c u Msg' σ' →
          (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * σ'.expectedCost P world lookahead c)
      ∧ (∀ (Msg' : Type) (τ : Solution H R Msg'), Compared m f lookahead c u Msg' τ →
          (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * τ.expectedCost P world lookahead c) := by
  have hc := adaptiveCodedSolutionOfTold_multiplicative_of_upper_le adaptTime hW hδ hF0 hfloor_c
    hU hσ
  have hu := adaptiveCodedSolutionOfTold_vs_uncoded_multiplicative_of_upper_le adaptTime hW hδ hF0
    hfloor_u hU hσ
  exact ⟨hc.1, hc.2, hu.2⟩

/-- **Coupled end-to-end multiplicative `(1 + δ)` optimality evaluator** from explicit real lower
bounds on `coupledCodedE2ECombinedFloor` and `coupledE2ECombinedFloor`. -/
theorem adaptive_multiplicative_eval_of_coupled [Fintype H] [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    {lookahead : ℕ+} {c : Weights} {u C_lvl U F_real δ : ℝ} (adaptTime : ℝ)
    (hW : Holds m f P world) (hcc : CodedCoupledCond m f c u C_lvl)
    (hcu : UncodedCoupledCond m f c u C_lvl) (hδ : 0 ≤ δ) (hF0 : 0 ≤ F_real)
    (hfloor_c : ENNReal.ofReal F_real ≤ coupledCodedE2ECombinedFloor m f c u C_lvl)
    (hfloor_u : ENNReal.ofReal F_real ≤ coupledE2ECombinedFloor m f c u C_lvl)
    (hU : U ≤ (1 + δ) * F_real)
    (hσ : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - coupledCodedE2ECombinedFloor m f c u C_lvl ≤ ENNReal.ofReal (δ * F_real))
      ∧ (∀ (Msg' : Type) (σ' : CodedSolution H R Msg'), CodedCompared m f lookahead c u Msg' σ' →
          (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * σ'.expectedCost P world lookahead c)
      ∧ (∀ (Msg' : Type) (τ : Solution H R Msg'), Compared m f lookahead c u Msg' τ →
          (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * τ.expectedCost P world lookahead c) := by
  have hc := adaptiveCodedSolutionOfTold_multiplicative_of_coupledE2E adaptTime hW hcc hδ hF0
    hfloor_c hU hσ
  have hu := adaptiveCodedSolutionOfTold_vs_uncoded_multiplicative_of_coupledE2E adaptTime hW hcu
    hδ hF0 hfloor_u hU hσ
  exact ⟨hc.1, hc.2, hu.2⟩

/-- **Direct strict `<` separation against any baseline `τ`** with a proved real lower bound
`ENNReal.ofReal L_base ≤ τ.expectedCost` (covers `FixedDelay`, `Controller.combined`, etc.). -/
theorem adaptive_lt_baseline_of_eval [DecidableEq H] {Msg' Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+} {c : Weights}
    {u U L_base : ℝ} (adaptTime : ℝ) {τ : Solution H R Msg'} (hU0 : 0 ≤ U) (hlt : U < L_base)
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U)
    (hlo : ENNReal.ofReal L_base ≤ τ.expectedCost P world lookahead c) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < τ.expectedCost P world lookahead c :=
  adaptiveCodedSolutionOfTold_lt_uncoded_of_upper_lt_lower adaptTime hU0 hlt hup hlo

/-- **Quantitative multiplicative separation against any baseline `τ`:** if `U < r * L_base`
with `0 < r` and `0 ≤ U`, then
`(adaptiveCodedSolutionOfTold …).expectedCost < ofReal r * τ.expectedCost`
(for `10×`, `100×`, `1000×` strict-factor separations). -/
theorem adaptive_ratio_lt_baseline_of_eval [DecidableEq H] {Msg' Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+} {c : Weights}
    {u U L_base r : ℝ} (adaptTime : ℝ) {τ : Solution H R Msg'} (hU0 : 0 ≤ U) (hr : 0 < r)
    (hlt : U < r * L_base)
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U)
    (hlo : ENNReal.ofReal L_base ≤ τ.expectedCost P world lookahead c) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < ENNReal.ofReal r * τ.expectedCost P world lookahead c := by
  have h1 : ENNReal.ofReal U < ENNReal.ofReal (r * L_base) :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hU0 hlt)).mpr hlt
  have hL0 : 0 ≤ L_base := by nlinarith
  rw [ENNReal.ofReal_mul hr.le] at h1
  exact lt_of_le_of_lt hup (h1.trans_le (mul_le_mul_right hlo _))

/-- **Direct strict `<` separation against any eventually-silent solution `τ`.** -/
theorem adaptive_lt_eventually_silent_of_eval [DecidableEq H] [Countable H] {Msg' Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    {lookahead : ℕ+} {c : Weights} {u U q_clk : ℝ} (adaptTime : ℝ) {τ : Solution H R Msg'}
    (hW : Holds m f P world) (hR : 0 < R) (hU0 : 0 ≤ U) (hq : q_clk ≤ Real.exp (-m.clockTolerance))
    (hlt : U < (c.missed : ℝ) * m.rate * q_clk)
    (hsil : ∀ᵐ ω ∂P, ∀ r, ∃ K₀, ∀ k, K₀ ≤ k → τ.plays (world ω) lookahead r k = none)
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < τ.expectedCost P world lookahead c := by
  have hlo : ENNReal.ofReal ((c.missed : ℝ) * m.rate * q_clk)
      ≤ τ.expectedCost P world lookahead c := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (eventually_silent_expectedCost_ge hW hR τ lookahead c hsil)
    exact mul_le_mul_of_nonneg_left hq (mul_nonneg c.missed.coe_nonneg m.rate_pos.le)
  exact adaptive_lt_baseline_of_eval adaptTime hU0 hlt hup hlo

/-- **Direct strict `<` separation against any all-silent solution `τ`** (such as
`SilenceBaseline.silenceSolution` via `silenceSolution_plays_eq_none`): given a rational lower
bound `q_clk ≤ Real.exp (-m.clockTolerance)` and `U < c.missed * m.rate * q_clk`, proves
`(adaptiveCodedSolutionOfTold …).expectedCost < τ.expectedCost`. -/
theorem adaptive_lt_silence_of_eval [DecidableEq H] [Countable H] {Msg' Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    {lookahead : ℕ+} {c : Weights} {u U q_clk : ℝ} (adaptTime : ℝ) {τ : Solution H R Msg'}
    (hW : Holds m f P world) (hR : 0 < R) (hU0 : 0 ≤ U) (hq : q_clk ≤ Real.exp (-m.clockTolerance))
    (hlt : U < (c.missed : ℝ) * m.rate * q_clk)
    (hnone : ∀ w r k, τ.plays w lookahead r k = none)
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < τ.expectedCost P world lookahead c :=
  adaptive_lt_eventually_silent_of_eval adaptTime hW hR hU0 hq hlt
    (ae_of_all _ fun ω r => ⟨0, fun k _ => hnone (world ω) r k⟩) hup

/-- **Rational lower bound on `NoArq.noArqOutageFloor` (`noArqOutageFloor_ge_of_bounds`):**
reduces `ENNReal.ofReal L_noArq ≤ noArqOutageFloor m f c u` to pure real lower bounds `q_clk` on
`Real.exp (-m.clockTolerance)` and per-speaker `p_r` on
`exp (-λ_r s_r) * (λ_r s_r) * outageLength (Ioi (s_r))`. -/
theorem noArqOutageFloor_ge_of_bounds [DecidableEq H] {m : Told H R} {f : Member m}
    (hR : 0 < R) (c : Weights) {u q_clk L_noArq : ℝ} (hu1 : u ≤ 1) (hq0 : 0 ≤ q_clk)
    (hq : q_clk ≤ Real.exp (-m.clockTolerance)) (s p_busy : Fin R → ℝ)
    (hs : ∀ r, 0 < s r) (hp0 : ∀ r, 0 ≤ p_busy r)
    (hp : ∀ r, m.host r ≠ m.sender →
      ENNReal.ofReal (p_busy r)
        ≤ ENNReal.ofReal (Real.exp (-(f.outageRate m.sender (m.host r) * s r))
            * (f.outageRate m.sender (m.host r) * s r))
          * f.outageLength m.sender (m.host r) (Set.Ioi (s r)))
    (hL : L_noArq ≤ (c.missed : ℝ) * ((1 - u) * m.rate * q_clk / 6)
      * ((R : ℝ)⁻¹ * ∑ r : Fin R, if m.host r = m.sender then 0 else p_busy r)) :
    ENNReal.ofReal L_noArq ≤ Unisono.Solutions.NoArq.noArqOutageFloor m f c u := by
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hm0 : 0 ≤ m.rate := m.rate_pos.le
  have hfac0 : 0 ≤ (1 - u) * m.rate * q_clk / 6 := by positivity
  rw [ENNReal.ofReal_mul (mul_nonneg c.missed.coe_nonneg hfac0),
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg R)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hR), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun r _ => by split_ifs <;> [exact le_rfl; exact hp0 r]]
  refine le_trans ?_ (Unisono.Solutions.NoArq.exp_mul_outageLength_le_noArqOutageFloor m f c u s hs)
  refine mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    (mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (mul_nonneg h1u hm0)) (by norm_num)
  · by_cases hr : m.host r = m.sender
    · simp [hr]
    · simp only [hr, ↓reduceIte]; exact hp r hr

/-- **Direct strict `<` separation against ANY handover-only (`NoArq`) solution `τ`
(`adaptive_lt_noArq_of_eval`):** wires `NoArq.noArqOutageFloor_le_expectedCost` directly into
`(adaptiveCodedSolutionOfTold …).expectedCost < τ.expectedCost`. -/
theorem adaptive_lt_noArq_of_eval [DecidableEq H] [Countable H] {Msg' Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    {lookahead : ℕ+} {c : Weights} {u U L_noArq : ℝ} (adaptTime : ℝ) {τ : Solution H R Msg'}
    (hB2 : 2 ≤ m.devBlockSize none) (hW : Holds m f P world) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hhand : Unisono.Solutions.NoArq.SendsFramesOnlyAtHandover m τ)
    (hstep : AlmostSurely m f fun w => τ.WithinStep w lookahead u)
    (hU0 : 0 ≤ U) (hlt : U < L_noArq)
    (hfloor : ENNReal.ofReal L_noArq ≤ Unisono.Solutions.NoArq.noArqOutageFloor m f c u)
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < τ.expectedCost P world lookahead c :=
  adaptive_lt_baseline_of_eval adaptTime hU0 hlt hup
    (hfloor.trans (Unisono.Solutions.NoArq.noArqOutageFloor_le_expectedCost hB2 hW τ lookahead c
      hu0 hu1 hhand hstep))

/-- Direct strict `<` separation against `FixedDelay.solution p` (for any `copies : ℕ`) via
`NoArqLowerBound`. -/
theorem adaptive_lt_fixedDelay_of_noArq_eval [DecidableEq H] [Countable H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    {lookahead : ℕ+} {c : Weights} {u U L_noArq : ℝ} (adaptTime : ℝ)
    (p : Unisono.Solutions.FixedDelay.Params H) (hps : p.sender = m.sender)
    (hslew0 : 0 ≤ p.slew) (hslew : p.slew ≤ u) (hu1 : u < 1)
    (hB2 : 2 ≤ m.devBlockSize none) (hW : Holds m f P world)
    (hU0 : 0 ≤ U) (hlt : U < L_noArq)
    (hfloor : ENNReal.ofReal L_noArq ≤ Unisono.Solutions.NoArq.noArqOutageFloor m f c u)
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < (Unisono.Solutions.FixedDelay.solution p :
          Solution H R Unisono.Solutions.FixedDelay.Payload).expectedCost P world lookahead c :=
  adaptive_lt_baseline_of_eval adaptTime hU0 hlt hup
    (hfloor.trans (Unisono.Solutions.NoArq.fixedDelay_expectedCost_ge_noArqOutageFloor hB2 hW p
      hps hslew0 hslew hu1 lookahead c))

/-- Direct strict `<` separation against `Controller.combined` (for any `copies : ℕ`) via
`NoArqLowerBound`. -/
theorem adaptive_lt_controller_combined_of_noArq_eval [DecidableEq H] [Countable H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    {lookahead : ℕ+} {c : Weights} {u J U L_noArq : ℝ} (adaptTime : ℝ)
    (p : Unisono.Solutions.FixedDelay.Params H) (hps : p.sender = m.sender)
    (t : Unisono.Solutions.Controller.TimingSettings)
    (q : Unisono.Solutions.Controller.LevelSettings) (share : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hJ : 1 ≤ J)
    (hB2 : 2 ≤ m.devBlockSize none) (hW : Holds m f P world)
    (hU0 : 0 ≤ U) (hlt : U < L_noArq)
    (hfloor : ENNReal.ofReal L_noArq ≤ Unisono.Solutions.NoArq.noArqOutageFloor m f c u)
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < (Unisono.Solutions.Controller.combined p t q share u J :
          Solution H R Unisono.Solutions.Controller.Payload).expectedCost P world lookahead c :=
  adaptive_lt_baseline_of_eval adaptTime hU0 hlt hup
    (hfloor.trans (Unisono.Solutions.NoArq.controller_combined_expectedCost_ge_noArqOutageFloor hB2
      hW p hps t q share hu0 hu1 hJ lookahead c))

/-- **Rational lower bound on the two-speaker star asymmetry floor
(`starFloor_two_speakers_ge_of_bounds`):** combines `Baseline.starAsymRisk_two_speakers` with
a real lower bound `p_int ≤ interiorProb m f`. -/
theorem starFloor_two_speakers_ge_of_bounds [Fintype H] [DecidableEq H]
    {m : Told H 2} {f : Member m} (h01 : m.host 0 ≠ m.host 1) (h0 : m.host 0 ≠ m.sender)
    (h1 : m.host 1 ≠ m.sender) (c : Weights) {p_int L_star : ℝ} (hp0 : 0 ≤ p_int)
    (hp : ENNReal.ofReal p_int ≤ interiorProb m f)
    (hL : L_star ≤ p_int * (((c.sync : ℝ) + 2 * (c.tracking : ℝ)) / 16
      * (f.roundTrip m.sender (m.host 0) ^ 2 / (2 * m.pairShape m.sender (m.host 0) + 1)
        + f.roundTrip m.sender (m.host 1) ^ 2 / (2 * m.pairShape m.sender (m.host 1) + 1)))) :
    ENNReal.ofReal L_star ≤ interiorProb m f * Unisono.Solutions.Baseline.starAsymRisk m f c := by
  rw [Unisono.Solutions.Baseline.starAsymRisk_two_speakers h01 h0 h1 c]
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  rw [ENNReal.ofReal_mul hp0]
  exact mul_le_mul_left hp _

/-- **Direct strict `<` separation against ANY compared `IsStar` solution `τ`
(`adaptive_lt_star_of_eval`):** wires `Baseline.Compared.star_asymmetry_lower_bound` (discharging
the host-cover side condition automatically from `Holds`) directly into
`(adaptiveCodedSolutionOfTold …).expectedCost < τ.expectedCost`. -/
theorem adaptive_lt_star_of_eval [Fintype H] [DecidableEq H] {Msg' Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    {lookahead : ℕ+} {c : Weights} {u U L_star : ℝ} (adaptTime : ℝ) {τ : Solution H R Msg'}
    (hτ : Compared m f lookahead c u Msg' τ) (hstar : τ.IsStar m.sender)
    (hW : Holds m f P world) (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : AsymMissedCond m f c u) (hU0 : 0 ≤ U) (hlt : U < L_star)
    (hfloor : ENNReal.ofReal L_star
      ≤ interiorProb m f * Unisono.Solutions.Baseline.starAsymRisk m f c)
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < τ.expectedCost P world lookahead c :=
  adaptive_lt_baseline_of_eval adaptTime hU0 hlt hup
    (hfloor.trans (Unisono.Solutions.Baseline.Compared.star_asymmetry_lower_bound hτ hstar hW
      (holds_hosts_cover_eval hW) hR hu0 hu1 hmissed))

/-- **Two-speaker direct strict `<` separation against any compared `IsStar` solution `τ`:**
eliminates `starAsymRisk` in favor of the explicit closed form of `starAsymRisk_two_speakers`. -/
theorem adaptive_lt_star_two_speakers_of_eval [Fintype H] [DecidableEq H] {Msg' Ω : Type}
    [MeasurableSpace Ω] {m : Told H 2} {f : Member m} {P : Measure Ω} {world : Ω → World H 2}
    {lookahead : ℕ+} {c : Weights} {u U p_int L_star : ℝ} (adaptTime : ℝ) {τ : Solution H 2 Msg'}
    (h01 : m.host 0 ≠ m.host 1) (h0 : m.host 0 ≠ m.sender) (h1 : m.host 1 ≠ m.sender)
    (hτ : Compared m f lookahead c u Msg' τ) (hstar : τ.IsStar m.sender)
    (hW : Holds m f P world) (hu0 : 0 ≤ u) (hu1 : u < 1) (hmissed : AsymMissedCond m f c u)
    (hU0 : 0 ≤ U) (hlt : U < L_star) (hp0 : 0 ≤ p_int)
    (hp : ENNReal.ofReal p_int ≤ interiorProb m f)
    (hL : L_star ≤ p_int * (((c.sync : ℝ) + 2 * (c.tracking : ℝ)) / 16
      * (f.roundTrip m.sender (m.host 0) ^ 2 / (2 * m.pairShape m.sender (m.host 0) + 1)
        + f.roundTrip m.sender (m.host 1) ^ 2 / (2 * m.pairShape m.sender (m.host 1) + 1))))
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < τ.expectedCost P world lookahead c :=
  adaptive_lt_star_of_eval adaptTime hτ hstar hW (by norm_num) hu0 hu1 hmissed hU0 hlt
    (starFloor_two_speakers_ge_of_bounds h01 h0 h1 c hp0 hp hL) hup

end ExpectedCostEvaluators

/-! ## Section 3 — Exact `Beta(a, a)`, `expMeasure`, Dirac/Bounded & Mixture `SubExpLaw` Builders -/

section LawConstructors

/-- Exact mean of symmetric `Beta(a, a)` (`a > 0`): `∫ x, x ∂(betaMeasure a a) = 1 / 2`. -/
theorem betaSymm_mean {a : ℝ} (ha : 0 < a) :
    ∫ x, x ∂(betaMeasure a a) = 1 / 2 :=
  Unisono.Solutions.Baseline.integral_id_betaMeasure_symm ha

/-- Exact variance of symmetric `Beta(a, a)` (`a > 0`):
`∫ x, (x - 1 / 2) ^ 2 ∂(betaMeasure a a) = 1 / (4 * (2 * a + 1))`. -/
theorem betaSymm_var {a : ℝ} (ha : 0 < a) :
    ∫ x, (x - 1 / 2) ^ 2 ∂(betaMeasure a a) = 1 / (4 * (2 * a + 1)) :=
  Unisono.Solutions.Baseline.integral_centered_sq_betaMeasure_symm ha

/-- Exact second moment of symmetric `Beta(a, a)` (`a > 0`):
`∫ x, x ^ 2 ∂(betaMeasure a a) = (a + 1) / (2 * (2 * a + 1))`. -/
theorem betaSymm_second_moment {a : ℝ} (ha : 0 < a) :
    ∫ x, x ^ 2 ∂(betaMeasure a a) = (a + 1) / (2 * (2 * a + 1)) := by
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have hae : ∀ᵐ x ∂(betaMeasure a a), x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact GenerativeWorld.betaMeasure_compl_Ioo a a
  have hint1 : Integrable (fun x : ℝ => x) (betaMeasure a a) :=
    Integrable.of_bound measurable_id.aestronglyMeasurable 1 <|
      hae.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.le
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (betaMeasure a a) :=
    Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable 1 <|
      hae.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2]
  have hvar := betaSymm_var ha
  have hmn := betaSymm_mean ha
  have hrew : (fun x : ℝ => (x - 1 / 2) ^ 2)
      = fun x : ℝ => x ^ 2 - x + (1 / 4 : ℝ) := funext fun x => by ring
  have h12 : Integrable (fun x : ℝ => x ^ 2 - x) (betaMeasure a a) := hint2.sub hint1
  rw [hrew, integral_add h12 (integrable_const _), integral_sub hint2 hint1,
    integral_const, probReal_univ, one_smul, hmn] at hvar
  have h2a1 : 2 * a + 1 ≠ 0 := by linarith
  field_simp [h2a1] at hvar ⊢
  linarith

/-- `SubExpLaw` witness for `betaMeasure a a` (`a > 0`) at any `θ > 0` with `M = Real.exp θ`. -/
theorem betaSymm_subExpLaw {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    SubExpLaw (betaMeasure a a) θ (Real.exp θ) := by
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have h0 : betaMeasure a a (Set.Iio 0) = 0 :=
    measure_mono_null
      (fun x (hx : x < 0) => show x ∉ Set.Ioo (0 : ℝ) 1 from fun h => by linarith [h.1])
      (GenerativeWorld.betaMeasure_compl_Ioo a a)
  have h1 : betaMeasure a a (Set.Ioi 1) = 0 :=
    measure_mono_null
      (fun x (hx : 1 < x) => show x ∉ Set.Ioo (0 : ℝ) 1 from fun h => by linarith [h.2])
      (GenerativeWorld.betaMeasure_compl_Ioo a a)
  simpa only [mul_one] using subExpLaw_bounded h0 h1 hθ

/-- Purely rational Padé `[1/1]` `SubExpLaw` witness for `betaMeasure a a`
(`a > 0`, `0 < θ < 2`). -/
theorem betaSymm_subExpLaw_pade11 {a θ : ℝ} (ha : 0 < a) (hθ0 : 0 < θ) (hθ2 : θ < 2) :
    SubExpLaw (betaMeasure a a) θ ((2 + θ) / (2 - θ)) :=
  (betaSymm_subExpLaw ha hθ0).mono_M (exp_le_pade11 hθ0.le hθ2)

/-- **Exact mean of `expMeasure μ` (`μ > 0`):** `∫ x, x ∂(expMeasure μ) = 1 / μ`. -/
theorem expMeasure_mean {μ : ℝ} (hμ : 0 < μ) :
    ∫ x, x ∂(expMeasure μ) = 1 / μ := by
  have hsub := subExpLaw_expMeasure_half hμ
  have hint : Integrable (fun x : ℝ => x) (expMeasure μ) := subExpLaw_integrable_id hsub
  have hnn : ∀ᵐ x ∂(expMeasure μ), 0 ≤ x := by
    rw [ae_iff]; simpa [Set.Iio] using hsub.nonneg
  have hlin : ∫⁻ x, ENNReal.ofReal x ∂(expMeasure μ) = ENNReal.ofReal (1 / μ) := by
    have hm1 : Measurable (gammaPDF 1 μ) := (measurable_gammaPDFReal 1 μ).ennreal_ofReal
    have hm2 : Measurable (gammaPDF 2 μ) := (measurable_gammaPDFReal 2 μ).ennreal_ofReal
    rw [expMeasure, gammaMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hm1 ENNReal.measurable_ofReal]
    have hpt : ∀ x : ℝ, (gammaPDF 1 μ * fun y => ENNReal.ofReal y) x
        = ENNReal.ofReal (1 / μ) * gammaPDF 2 μ x := fun x => by
      simp only [Pi.mul_apply]
      by_cases hx : 0 ≤ x
      · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hG2 : Real.Gamma 2 = 1 := by
          rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
        simp only [Real.Gamma_one, hG2, div_one, sub_self, Real.rpow_zero, Real.rpow_one,
          show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two]
        field_simp [hμ.ne']
      · have hlt := lt_of_not_ge hx
        rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
    simp_rw [hpt]
    rw [lintegral_const_mul _ hm2, lintegral_gammaPDF_eq_one (by norm_num) hμ, mul_one]
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hlin] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (by positivity)).mp hof

/-- **Exact second moment of `expMeasure μ` (`μ > 0`):**
`∫ x, x ^ 2 ∂(expMeasure μ) = 2 / μ ^ 2`. -/
theorem expMeasure_second_moment {μ : ℝ} (hμ : 0 < μ) :
    ∫ x, x ^ 2 ∂(expMeasure μ) = 2 / μ ^ 2 := by
  have hsub := subExpLaw_expMeasure_half hμ
  have hnn : ∀ᵐ x ∂(expMeasure μ), 0 ≤ x := by
    rw [ae_iff]; simpa [Set.Iio] using hsub.nonneg
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (expMeasure μ) := by
    refine (hsub.integrable.const_mul (8 / μ ^ 2)).mono'
      (measurable_id.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hnn] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg x)]
    have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg (half_pos hμ).le hx)
    have hsq : (μ / 2 * x) ^ 2 / 2 ≤ Real.exp (μ / 2 * x) := by
      have : 0 ≤ μ / 2 * x := mul_nonneg (half_pos hμ).le hx
      linarith
    have hmul : 8 / μ ^ 2 * ((μ / 2 * x) ^ 2 / 2) = x ^ 2 := by field_simp [hμ.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 8 / μ ^ 2 by positivity)]
  have hlin : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(expMeasure μ) = ENNReal.ofReal (2 / μ ^ 2) := by
    have hm1 : Measurable (gammaPDF 1 μ) := (measurable_gammaPDFReal 1 μ).ennreal_ofReal
    have hm3 : Measurable (gammaPDF 3 μ) := (measurable_gammaPDFReal 3 μ).ennreal_ofReal
    rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm1 (by fun_prop)]
    have hpt : ∀ x : ℝ, (gammaPDF 1 μ * fun y => ENNReal.ofReal (y ^ 2)) x
        = ENNReal.ofReal (2 / μ ^ 2) * gammaPDF 3 μ x := fun x => by
      simp only [Pi.mul_apply]
      by_cases hx : 0 ≤ x
      · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hG3 : Real.Gamma 3 = 2 := by
          rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
        have hpow3 : μ ^ (3 : ℝ) = μ ^ 3 := by exact_mod_cast Real.rpow_natCast μ 3
        simp only [Real.Gamma_one, hG3, div_one, sub_self, Real.rpow_zero, Real.rpow_one,
          show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two, hpow3]
        field_simp [hμ.ne']
      · have hlt := lt_of_not_ge hx
        rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
    simp_rw [hpt]
    rw [lintegral_const_mul _ hm3, lintegral_gammaPDF_eq_one (by norm_num) hμ, mul_one]
  have hof := ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x => sq_nonneg x)
  rw [hlin] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => sq_nonneg x) (by positivity)).mp hof

/-- **Exact variance of `expMeasure μ` (`μ > 0`):**
`∫ x, (x - 1 / μ) ^ 2 ∂(expMeasure μ) = 1 / μ ^ 2`. -/
theorem expMeasure_variance {μ : ℝ} (hμ : 0 < μ) :
    ∫ x, (x - 1 / μ) ^ 2 ∂(expMeasure μ) = 1 / μ ^ 2 := by
  have _ : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  have hsub := subExpLaw_expMeasure_half hμ
  have hint1 : Integrable (fun x : ℝ => x) (expMeasure μ) := subExpLaw_integrable_id hsub
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (expMeasure μ) := by
    have hnn : ∀ᵐ x ∂(expMeasure μ), 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using hsub.nonneg
    refine (hsub.integrable.const_mul (8 / μ ^ 2)).mono'
      (measurable_id.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hnn] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg x)]
    have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg (half_pos hμ).le hx)
    have hsq : (μ / 2 * x) ^ 2 / 2 ≤ Real.exp (μ / 2 * x) := by
      have : 0 ≤ μ / 2 * x := mul_nonneg (half_pos hμ).le hx; linarith
    have hmul : 8 / μ ^ 2 * ((μ / 2 * x) ^ 2 / 2) = x ^ 2 := by field_simp [hμ.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 8 / μ ^ 2 by positivity)]
  have hrew : (fun x : ℝ => (x - 1 / μ) ^ 2)
      = fun x : ℝ => x ^ 2 - (2 / μ) * x + (1 / μ) ^ 2 := funext fun x => by ring
  have h12 : Integrable (fun x : ℝ => x ^ 2 - (2 / μ) * x) (expMeasure μ) :=
    hint2.sub (hint1.const_mul _)
  rw [hrew, integral_add h12 (integrable_const _),
    integral_sub hint2 (hint1.const_mul _), integral_const_mul, integral_const, probReal_univ,
    one_smul, expMeasure_second_moment hμ, expMeasure_mean hμ]
  field_simp [hμ.ne']; ring

/-- **Exact survival tail of `expMeasure μ` (`μ > 0`, `t ≥ 0`):**
`expMeasure μ (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(μ * t)))`. -/
theorem expMeasure_tail_eq {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    expMeasure μ (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(μ * t))) := by
  have _ : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  have hIoi0 : expMeasure μ (Set.Ioi (0 : ℝ)) = 1 := by
    rw [show Set.Ioi (0 : ℝ) = (Set.Iic (0 : ℝ))ᶜ by ext x; simp,
      measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
      expMeasure_Iic_zero μ, tsub_zero]
  rw [← mul_one (ENNReal.ofReal (Real.exp (-(μ * t)))), ← hIoi0,
    expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi,
    withDensity_apply _ measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self _ t, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  by_cases hy : 0 < y
  · have hyt : t < y + t := by linarith
    have hy0 : 0 ≤ y + t := by linarith
    simp only [Set.indicator_of_mem (show y + t ∈ Set.Ioi t from hyt),
      Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy),
      gammaPDF, gammaPDFReal, hy0, hy.le, ↓reduceIte, Real.Gamma_one, div_one, sub_self,
      Real.rpow_zero, Real.rpow_one, mul_one]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1
    rw [show -(μ * (y + t)) = -(μ * t) + -(μ * y) by ring, Real.exp_add]; ring
  · have hnyt : ¬ t < y + t := fun h => hy (by linarith)
    simp only [Set.indicator_of_notMem (show y + t ∉ Set.Ioi t from hnyt),
      Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy), mul_zero]

/-- Rational Padé `[1/1]` lower bound on `expMeasure μ (Set.Ioi t)` for `0 ≤ t`, `μ * t < 2`. -/
theorem expMeasure_tail_ge_of_pade11 {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) (hμt : μ * t < 2) :
    ENNReal.ofReal ((2 - μ * t) / (2 + μ * t)) ≤ expMeasure μ (Set.Ioi t) := by
  rw [expMeasure_tail_eq hμ ht]
  exact ENNReal.ofReal_le_ofReal (exp_neg_ge_pade11 (mul_nonneg hμ.le ht) hμt)

/-- Rational degree-3 upper bound on `expMeasure μ (Set.Ioi t)` for `μ > 0`, `t ≥ 0`. -/
theorem expMeasure_tail_le_of_poly3 {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    expMeasure μ (Set.Ioi t)
      ≤ ENNReal.ofReal (1 / (1 + μ * t + (μ * t) ^ 2 / 2 + (μ * t) ^ 3 / 6)) := by
  rw [expMeasure_tail_eq hμ ht]
  exact ENNReal.ofReal_le_ofReal (exp_neg_le_inv_poly3 (mul_nonneg hμ.le ht))

/-- Exact mean of a Dirac mass: `∫ x, x ∂(Measure.dirac a) = a`. -/
theorem dirac_mean (a : ℝ) : ∫ x, x ∂(Measure.dirac a) = a := by
  simp

/-- Purely rational Padé `[1/1]` `SubExpLaw` witness for `Measure.dirac a`
(`0 ≤ a`, `θ * a < 2`). -/
theorem subExpLaw_dirac_pade11 {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) (hsmall : θ * a < 2) :
    SubExpLaw (Measure.dirac a) θ ((2 + θ * a) / (2 - θ * a)) :=
  subExpLaw_dirac_const_le ha hθ (exp_le_pade11 (mul_nonneg hθ.le ha) hsmall)

/-- Purely rational Padé `[1/1]` `SubExpLaw` witness for a law supported on `[0, b]`
(`0 ≤ b`, `θ * b < 2`). -/
theorem subExpLaw_bounded_pade11 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : μ (Set.Iio 0) = 0) {b θ : ℝ} (hb0 : 0 ≤ b) (hb : μ (Set.Ioi b) = 0)
    (hθ : 0 < θ) (hsmall : θ * b < 2) :
    SubExpLaw μ θ ((2 + θ * b) / (2 - θ * b)) :=
  subExpLaw_bounded_le hnn hb hθ (exp_le_pade11 (mul_nonneg hθ.le hb0) hsmall)

/-- Upper bound `∫ x, x ∂μ ≤ b` for any probability law supported on `[0, b]`. -/
theorem bounded_mean_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : μ (Set.Iio 0) = 0) {b : ℝ} (hb : μ (Set.Ioi b) = 0) :
    ∫ x, x ∂μ ≤ b := by
  have hle : ∀ᵐ x ∂μ, x ≤ b := by rw [ae_iff]; simpa [Set.Ioi] using hb
  have hge : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using hnn
  have hint : Integrable (fun x : ℝ => x) μ :=
    Integrable.of_bound measurable_id.aestronglyMeasurable b <|
      (hge.and hle).mono fun x ⟨h0, h1⟩ => by rw [Real.norm_of_nonneg h0]; exact h1
  calc ∫ x, x ∂μ ≤ ∫ _x, b ∂μ := integral_mono_ae hint (integrable_const b) hle
    _ = b := by rw [integral_const, probReal_univ, one_smul]

/-- Two-component convex mixture `ofReal a • ν₁ + ofReal b • ν₂` is a probability measure. -/
theorem isProbabilityMeasure_convexMixture {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

/-- **Two-component convex mixture `SubExpLaw` combinator (`subExpLaw_convexMixture`):**
if `SubExpLaw ν₁ θ M₁` and `SubExpLaw ν₂ θ M₂` and `a, b ≥ 0` with `a + b = 1`, then
`ofReal a • ν₁ + ofReal b • ν₂` satisfies `SubExpLaw` with `M = a * M₁ + b * M₂`. -/
theorem subExpLaw_convexMixture {ν₁ ν₂ : Measure ℝ} {θ M₁ M₂ a b : ℝ}
    (h₁ : SubExpLaw ν₁ θ M₁) (h₂ : SubExpLaw ν₂ θ M₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    SubExpLaw (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) θ (a * M₁ + b * M₂) := by
  have _ : IsProbabilityMeasure ν₁ := h₁.prob
  have _ : IsProbabilityMeasure ν₂ := h₂.prob
  have _ : IsProbabilityMeasure (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) :=
    isProbabilityMeasure_convexMixture ha hb hab
  have hnn : (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) (Set.Iio 0) = 0 := by
    simp [h₁.nonneg, h₂.nonneg]
  refine SubExpLaw.of_lintegral_le hnn h₁.θ_pos ?_
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  have hM1 : 0 ≤ M₁ := zero_le_one.trans h₁.one_le_M
  have hM2 : 0 ≤ M₂ := zero_le_one.trans h₂.one_le_M
  calc ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂ν₁
        + ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂ν₂
      ≤ ENNReal.ofReal a * ENNReal.ofReal M₁ + ENNReal.ofReal b * ENNReal.ofReal M₂ :=
        add_le_add (mul_le_mul_right h₁.lintegral_exp_le _) (mul_le_mul_right h₂.lintegral_exp_le _)
    _ = ENNReal.ofReal (a * M₁ + b * M₂) := by
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha hM1) (mul_nonneg hb hM2)]

/-- `subExpLaw_convexMixture` with an explicit rational upper bound `a * M₁ + b * M₂ ≤ M`. -/
theorem subExpLaw_convexMixture_le {ν₁ ν₂ : Measure ℝ} {θ M₁ M₂ a b M : ℝ}
    (h₁ : SubExpLaw ν₁ θ M₁) (h₂ : SubExpLaw ν₂ θ M₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hM : a * M₁ + b * M₂ ≤ M) :
    SubExpLaw (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) θ M :=
  (subExpLaw_convexMixture h₁ h₂ ha hb hab).mono_M hM

/-- Exact mean of a two-component convex mixture of integrable laws. -/
theorem convexMixture_mean {ν₁ ν₂ : Measure ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : Integrable (fun x : ℝ => x) ν₁) (h₂ : Integrable (fun x : ℝ => x) ν₂) :
    ∫ x, x ∂(ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂)
      = a * (∫ x, x ∂ν₁) + b * (∫ x, x ∂ν₂) := by
  have hs1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal a • ν₁) :=
    h₁.smul_measure ENNReal.ofReal_ne_top
  have hs2 : Integrable (fun x : ℝ => x) (ENNReal.ofReal b • ν₂) :=
    h₂.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hs1 hs2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

/-- Exact survival tail of a two-component convex mixture. -/
theorem convexMixture_tail (ν₁ ν₂ : Measure ℝ) (a b t : ℝ) :
    (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) (Set.Ioi t)
      = ENNReal.ofReal a * ν₁ (Set.Ioi t) + ENNReal.ofReal b * ν₂ (Set.Ioi t) := by
  simp

/-- **Two-component hyper-exponential `SubExpLaw` witness (`subExpLaw_hyperExp2`):**
`ofReal a • expMeasure μ₁ + ofReal b • expMeasure μ₂` satisfies `SubExpLaw` at any
`0 < θ < min μ₁ μ₂` with exact MGF `a * (μ₁ / (μ₁ - θ)) + b * (μ₂ / (μ₂ - θ))`. -/
theorem subExpLaw_hyperExp2 {μ₁ μ₂ θ a b : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ : 0 < θ) (hθ₁ : θ < μ₁) (hθ₂ : θ < μ₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    SubExpLaw (ENNReal.ofReal a • expMeasure μ₁ + ENNReal.ofReal b • expMeasure μ₂) θ
      (a * (μ₁ / (μ₁ - θ)) + b * (μ₂ / (μ₂ - θ))) :=
  subExpLaw_convexMixture (subExpLaw_expMeasure hμ₁ hθ hθ₁) (subExpLaw_expMeasure hμ₂ hθ hθ₂)
    ha hb hab

/-- Exact mean of a two-component hyper-exponential law: `a / μ₁ + b / μ₂`. -/
theorem hyperExp2_mean {μ₁ μ₂ a b : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x, x ∂(ENNReal.ofReal a • expMeasure μ₁ + ENNReal.ofReal b • expMeasure μ₂)
      = a / μ₁ + b / μ₂ := by
  rw [convexMixture_mean ha hb (subExpLaw_integrable_id (subExpLaw_expMeasure_half hμ₁))
    (subExpLaw_integrable_id (subExpLaw_expMeasure_half hμ₂)),
    expMeasure_mean hμ₁, expMeasure_mean hμ₂]
  ring

/-- Finite convex mixture `Measure.sum (fun i : Fin n => ofReal (w i) • ν i)` is a probability
measure whenever `w i ≥ 0` and `∑ i, w i = 1`. -/
theorem isProbabilityMeasure_finConvexMixture {n : ℕ} {w : Fin n → ℝ} {ν : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : Fin n, w i = 1) :
    IsProbabilityMeasure (Measure.sum fun i : Fin n => ENNReal.ofReal (w i) • ν i) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, hsum, ENNReal.ofReal_one]

/-- **Finite convex mixture `SubExpLaw` combinator (`subExpLaw_finConvexMixture`):**
for `n` sub-exponential laws `SubExpLaw (ν i) θ (M i)` and convex weights `w i ≥ 0` with
`∑ i, w i = 1`, `Measure.sum (fun i => ofReal (w i) • ν i)` satisfies `SubExpLaw` with
`M = ∑ i, w i * M i`. -/
theorem subExpLaw_finConvexMixture {n : ℕ} {w M : Fin n → ℝ} {ν : Fin n → Measure ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hSub : ∀ i, SubExpLaw (ν i) θ (M i)) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin n, w i = 1) :
    SubExpLaw (Measure.sum fun i : Fin n => ENNReal.ofReal (w i) • ν i) θ
      (∑ i : Fin n, w i * M i) := by
  have _ : ∀ i, IsProbabilityMeasure (ν i) := fun i => (hSub i).prob
  have _ : IsProbabilityMeasure (Measure.sum fun i : Fin n => ENNReal.ofReal (w i) • ν i) :=
    isProbabilityMeasure_finConvexMixture hw hsum
  have hnn : (Measure.sum fun i : Fin n => ENNReal.ofReal (w i) • ν i) (Set.Iio 0) = 0 := by
    rw [Measure.sum_apply _ measurableSet_Iio, tsum_fintype]
    exact Finset.sum_eq_zero fun i _ => by simp [(hSub i).nonneg]
  refine SubExpLaw.of_lintegral_le hnn hθ ?_
  rw [lintegral_sum_measure, tsum_fintype]
  calc ∑ i : Fin n, ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(ENNReal.ofReal (w i) • ν i)
      = ∑ i : Fin n, ENNReal.ofReal (w i) * ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(ν i) :=
        Finset.sum_congr rfl fun i _ => lintegral_smul_measure _ _
    _ ≤ ∑ i : Fin n, ENNReal.ofReal (w i) * ENNReal.ofReal (M i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_right (hSub i).lintegral_exp_le _
    _ = ENNReal.ofReal (∑ i : Fin n, w i * M i) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
          mul_nonneg (hw i) (zero_le_one.trans (hSub i).one_le_M)]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (hw i)).symm

/-- Exact mean of a finite convex mixture of integrable laws. -/
theorem finConvexMixture_mean {n : ℕ} {w : Fin n → ℝ} {ν : Fin n → Measure ℝ}
    (hw : ∀ i, 0 ≤ w i) (hint : ∀ i, Integrable (fun x : ℝ => x) (ν i)) :
    ∫ x, x ∂(Measure.sum fun i : Fin n => ENNReal.ofReal (w i) • ν i)
      = ∑ i : Fin n, w i * ∫ x, x ∂(ν i) := by
  have heq : Measure.sum (fun i : Fin n => ENNReal.ofReal (w i) • ν i)
      = ∑ i : Fin n, ENNReal.ofReal (w i) • ν i := by
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_fintype]
    suffices ∀ t : Finset (Fin n),
        (∑ i ∈ t, ENNReal.ofReal (w i) • ν i) s = ∑ i ∈ t, (ENNReal.ofReal (w i) • ν i) s from
      (this Finset.univ).symm
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  rw [heq]
  suffices key : ∀ s : Finset (Fin n),
      Integrable (fun x : ℝ => x) (∑ i ∈ s, ENNReal.ofReal (w i) • ν i)
        ∧ ∫ x, x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • ν i)
            = ∑ i ∈ s, w i * ∫ x, x ∂(ν i) from (key Finset.univ).2
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (w a) • ν a) :=
      (hint a).smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨hs1.add_measure ih.1, ?_⟩
    rw [integral_add_measure hs1 ih.1, integral_smul_measure, ENNReal.toReal_ofReal (hw a),
      smul_eq_mul, ih.2]

/-- Single-sub-episode survival tail lower bound for `ClusteredBurstLaw`:
`ofReal b.stopProb * b.subLaw (Set.Ioi s) ≤ b.measure (Set.Ioi s)`. -/
theorem clusteredBurstLaw_tail_ge (b : ClusteredBurstLaw) (s : ℝ) :
    ENNReal.ofReal b.stopProb * b.subLaw (Set.Ioi s) ≤ b.measure (Set.Ioi s) := by
  have _ : IsProbabilityMeasure b.subLaw := b.subLaw_prob
  rw [ClusteredBurstLaw.measure, Measure.sum_apply _ measurableSet_Ioi]
  refine le_trans ?_ (le_tsum _ (0 : ℕ))
  simp [GenerativeWorld.sumLaw, Measure.dirac_zero_conv]

/-- Exact mean of `clusteredBurstLaw_of_exp stopProb rate`: `1 / (stopProb * rate)`. -/
theorem clusteredBurstLaw_exp_mean {stopProb rate : ℝ} (hp0 : 0 < stopProb) (hp1 : stopProb ≤ 1)
    (hr : 0 < rate) :
    ∫ x, x ∂(clusteredBurstLaw_of_exp stopProb rate hp0 hp1 hr).measure
      = 1 / (stopProb * rate) := by
  rw [(clusteredBurstLaw_of_exp stopProb rate hp0 hp1 hr).integral_eq]
  change (∫ x, x ∂(expMeasure rate)) / stopProb = 1 / (stopProb * rate)
  rw [expMeasure_mean hr]
  field_simp [hp0.ne', hr.ne']

end LawConstructors

end Unisono.Solutions.Adaptive
