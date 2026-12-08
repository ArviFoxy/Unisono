/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Unisono.Solutions.Adaptive.UnifiedSliceDeviceBounds
public import Unisono.Solutions.Adaptive.UnifiedNoArqSlice

/-!
# Concrete Positive-Mass Static Boxes and Baseline Floors for End-to-End Separations

Constructs three measurable, strictly positive-mass static-hyperparameter boxes on `UnifiedWorld`
together with their coordinate envelopes and closed-form numeric baseline lower bounds:

1. **Numeric `TargetBlind` floor (`Section 1`):**
   - `gaussianReal_Ici_one_ge`: elementary 5-interval FTC lower bound
     `ENNReal.ofReal (139 / 1000) ≤ gaussianReal 0 1 (Set.Ici 1)`.
   - `unifiedTargetBlindFloor_ge_numeric`: whenever `0 < R`, `u = 1 / 1000`, and
     `(c.tracking : ℝ) * (1 / 50000) / dep.rate ≤ (c.missed : ℝ) / 7`,
     `ENNReal.ofReal ((40 / 10 ^ 7 : ℝ) * (c.tracking : ℝ)) ≤ unifiedTargetBlindFloor dep c u`.
2. **Local quiet device box (`Section 2`, `H = Unit, R = 1`, for `TargetBlind` separation):**
   - `localQuietStaticBox`: measurable, strictly positive `staticHyperMeasure` mass,
     `TargetBaseIndependent`, with `qStep ≤ 1 / 10 ^ 5`, `staticHostSwRate ≤ 1 / 10 ^ 12`,
     `staticXiOs ≤ -48`, and pointwise `maxDevWanderLipSq ≤ 1 / 10 ^ 16`.
3. **2-host Wi-Fi ARQ outage box (`Section 3`, `H = Fin 2, R = 1`, for `NoArq` separation):**
   - `wifiArqSepStaticBox`: measurable, strictly positive `staticHyperMeasure` mass, with
     `staticXiPairNet θ_s 0 1 ∈ [-171 / 20, -169 / 20]` (`[-8.55, -8.45]`), quiet OS/channel/switch
     rates (`≤ 1 / 10 ^ 55`), and closed-form `UnifiedHandoverOnly` (`NoArq`) lower bound
     `≥ ENNReal.ofReal ((c.missed : ℝ) * dep.rate * (1 - u) * (5 / 10 ^ 19))`!
4. **3-host quiet hybrid peer box (`Section 4`, `H = Fin 3, R = 2`, for `Star` separation):**
   - `hybridPeerQuietStaticBox R_slow R_peer`: measurable, strictly positive `staticHyperMeasure`
     mass where ALL THREE links have quiet `xiPairNet ≤ -10`, sender links `(0, 1), (0, 2)` have
     `baseRtt ∈ [R_slow, R_slow * exp (7 / 20)]` and `splitSpread ≥ 9 / 20`, peer link `(1, 2)`
     has `baseRtt ≤ R_peer`, and EVERY `Star` solution pays at least
     `ENNReal.ofReal (hybridPeerStarFloorLB dep.rate R_slow c uMax)`!
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (pairOf refOrientation refOrientation_pairOf)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Elementary FTC lower bound on `gaussianReal 0 1 (Set.Ici 1)` and `TargetBlind` -/

section NumericTargetBlindFloor

private theorem exp_neg_le_inv_sum_succ {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (-x) ≤ (∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ))⁻¹ := by
  have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
    have hmem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    have hle := Finset.single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) hmem
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle
    linarith
  rw [Real.exp_neg]
  exact inv_anti₀ hsum_pos (Real.sum_le_exp_of_nonneg hx (n + 1))

private theorem integral_exp_neg_sq_div_two_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Real.exp (-(a ^ 2 / 2)) - Real.exp (-(b ^ 2 / 2))) / b
      ≤ ∫ x in Set.Ioc a b, Real.exp (-(x ^ 2 / 2)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2 / 2)))
        (x * Real.exp (-(x ^ 2 / 2))) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hneg := (hsq.div_const 2).neg
      rwa [show -(2 * x / 2) = -x by ring] at hneg
    have h2 := ((Real.hasDerivAt_exp _).comp x h1).neg
    rwa [show -(Real.exp (-(x ^ 2 / 2)) * (-x)) = x * Real.exp (-(x ^ 2 / 2)) by ring] at h2
  have hcont1 : Continuous (fun t : ℝ => t * Real.exp (-(t ^ 2 / 2))) := by fun_prop
  have hcont2 : Continuous (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) := by fun_prop
  have hftc : ∫ x in a..b, x * Real.exp (-(x ^ 2 / 2))
      = Real.exp (-(a ^ 2 / 2)) - Real.exp (-(b ^ 2 / 2)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont1.intervalIntegrable a b)]
    ring
  have hmono : ∫ x in a..b, (1 / b) * (x * Real.exp (-(x ^ 2 / 2)))
      ≤ ∫ x in a..b, Real.exp (-(x ^ 2 / 2)) := by
    refine intervalIntegral.integral_mono_on hab ((hcont1.const_mul _).intervalIntegrable a b)
      (hcont2.intervalIntegrable a b) fun x hx => ?_
    have hx_le : x / b ≤ 1 := (div_le_one hb).mpr hx.2
    calc (1 / b) * (x * Real.exp (-(x ^ 2 / 2)))
        = (x / b) * Real.exp (-(x ^ 2 / 2)) := by ring
      _ ≤ 1 * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
      _ = Real.exp (-(x ^ 2 / 2)) := one_mul _
  rw [intervalIntegral.integral_const_mul, hftc, one_div_mul_eq_div,
    intervalIntegral.integral_of_le hab] at hmono
  exact hmono

/-- **Elementary 5-interval FTC lower bound on the standard normal tail `P(Z ≥ 1)`:**
`ENNReal.ofReal (139 / 1000) ≤ gaussianReal 0 1 (Set.Ici 1)`. -/
theorem gaussianReal_Ici_one_ge :
    ENNReal.ofReal (139 / 1000 : ℝ) ≤ gaussianReal 0 1 (Set.Ici (1 : ℝ)) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Ici]
  have hsqrt : Real.sqrt (2 * Real.pi) ≤ 251 / 100 := by
    have hsq : 2 * Real.pi ≤ (251 / 100 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
    calc Real.sqrt (2 * Real.pi) ≤ Real.sqrt ((251 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 251 / 100 := Real.sqrt_sq (by norm_num)
  have hinv_pi : (100 / 251 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [show (100 / 251 : ℝ) = (251 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt
  -- Decompose `Set.Ioc 1 3 ⊆ Set.Ici 1` into 5 adjacent intervals `[1, 6/5, 7/5, 8/5, 2, 3]`.
  have hsub : Set.Ioc (1 : ℝ) 3 ⊆ Set.Ici (1 : ℝ) := fun x hx => hx.1.le
  have hcont : Continuous (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) := by fun_prop
  have hint : ∀ a b : ℝ, IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) (Set.Ioc a b) volume :=
    fun a b => hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplit : ∀ a b c : ℝ, a ≤ b → b ≤ c →
      ∫ x in Set.Ioc a c, Real.exp (-(x ^ 2 / 2))
        = (∫ x in Set.Ioc a b, Real.exp (-(x ^ 2 / 2)))
          + ∫ x in Set.Ioc b c, Real.exp (-(x ^ 2 / 2)) := fun a b c hab hbc => by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint a b) (hint b c)]
  have hI1 := integral_exp_neg_sq_div_two_ge (a := 1) (b := 6 / 5) (by norm_num) (by norm_num)
  have hI2 := integral_exp_neg_sq_div_two_ge (a := 6 / 5) (b := 7 / 5) (by norm_num) (by norm_num)
  have hI3 := integral_exp_neg_sq_div_two_ge (a := 7 / 5) (b := 8 / 5) (by norm_num) (by norm_num)
  have hI4 := integral_exp_neg_sq_div_two_ge (a := 8 / 5) (b := 2) (by norm_num) (by norm_num)
  have hI5 := integral_exp_neg_sq_div_two_ge (a := 2) (b := 3) (by norm_num) (by norm_num)
  -- Elementary rational bounds on `exp (-x)` at the 6 knot values.
  have he0 : (20 / 33 : ℝ) ≤ Real.exp (-(1 ^ 2 / 2 : ℝ)) := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (33 / 20 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      calc Real.exp ((2 : ℕ) * (1 / 2 : ℝ)) = Real.exp 1 := by congr 1; norm_num
        _ ≤ (33 / 20 : ℝ) ^ 2 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hle : Real.exp (1 / 2 : ℝ) ≤ 33 / 20 := by
      have hp := (Real.exp_pos (1 / 2 : ℝ)).le
      nlinarith [sq_nonneg (Real.exp (1 / 2 : ℝ) - 33 / 20)]
    rw [show -(1 ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg,
      show (20 / 33 : ℝ) = (33 / 20 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (Real.exp_pos _) hle
  have he1 : Real.exp (-((6 / 5 : ℝ) ^ 2 / 2)) ≤ 487 / 1000 := by
    have h := exp_neg_le_inv_sum_succ (x := (6 / 5 : ℝ) ^ 2 / 2) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he2 : Real.exp (-((7 / 5 : ℝ) ^ 2 / 2)) ≤ 376 / 1000 := by
    have h := exp_neg_le_inv_sum_succ (x := (7 / 5 : ℝ) ^ 2 / 2) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he3 : Real.exp (-((8 / 5 : ℝ) ^ 2 / 2)) ≤ 279 / 1000 := by
    have h := exp_neg_le_inv_sum_succ (x := (8 / 5 : ℝ) ^ 2 / 2) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he4 : Real.exp (-((2 : ℝ) ^ 2 / 2)) ≤ 136 / 1000 := by
    have h := exp_neg_le_inv_sum_succ (x := (2 : ℝ) ^ 2 / 2) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he5 : Real.exp (-((3 : ℝ) ^ 2 / 2)) ≤ 12 / 1000 := by
    have h := exp_neg_le_inv_sum_succ (x := (3 : ℝ) ^ 2 / 2) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hI_ge : (35 / 100 : ℝ) ≤ ∫ x in Set.Ioc (1 : ℝ) 3, Real.exp (-(x ^ 2 / 2)) := by
    rw [hsplit 1 (6 / 5) 3 (by norm_num) (by norm_num),
      hsplit (6 / 5) (7 / 5) 3 (by norm_num) (by norm_num),
      hsplit (7 / 5) (8 / 5) 3 (by norm_num) (by norm_num),
      hsplit (8 / 5) 2 3 (by norm_num) (by norm_num)]
    linarith
  calc ENNReal.ofReal (139 / 1000 : ℝ)
      ≤ ENNReal.ofReal ((100 / 251 : ℝ) * ∫ x in Set.Ioc (1 : ℝ) 3, Real.exp (-(x ^ 2 / 2))) := by
        refine ENNReal.ofReal_le_ofReal ?_; linarith
    _ = ∫⁻ x in Set.Ioc (1 : ℝ) 3, ENNReal.ofReal ((100 / 251 : ℝ) * Real.exp (-(x ^ 2 / 2))) := by
        rw [← integral_const_mul]
        exact ofReal_integral_eq_lintegral_ofReal ((hint 1 3).const_mul _)
          (ae_of_all _ fun _ => by positivity)
    _ ≤ ∫⁻ x in Set.Ioc (1 : ℝ) 3, gaussianPDF 0 1 x := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x _ => ?_)
        unfold gaussianPDF gaussianPDFReal
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [NNReal.coe_one, mul_one, sub_zero]
        rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring]
        exact mul_le_mul_of_nonneg_right hinv_pi (Real.exp_pos _).le
    _ ≤ ∫⁻ x in Set.Ici (1 : ℝ), gaussianPDF 0 1 x :=
        lintegral_mono_set hsub

/-- **Concrete numeric lower bound on `targetBaseSqFloor`:**
`ENNReal.ofReal (161 / 10 ^ 7) ≤ targetBaseSqFloor` (`≈ 1.61 × 10⁻⁵`). -/
theorem targetBaseSqFloor_ge_numeric :
    ENNReal.ofReal (161 / 10 ^ 7 : ℝ) ≤ targetBaseSqFloor := by
  unfold targetBaseSqFloor targetBaseSqCap
  have hcap : (116 / 10 ^ 6 : ℝ)
      ≤ Real.exp (-1) * (((1 / 20 : ℝ) * (Real.exp (7 / 20) - Real.exp (-7 / 20)) / 2) ^ 2) := by
    have he_m1 : (100 / 272 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, show (100 / 272 : ℝ) = (272 / 100 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
    have he_p : (1419 / 1000 : ℝ) ≤ Real.exp (7 / 20 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (7 / 20 : ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have he_m : Real.exp (-(7 / 20 : ℝ)) ≤ 705 / 1000 := by
      have h := exp_neg_le_inv_sum_succ (x := (7 / 20 : ℝ)) (by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hdiff : (714 / 1000 : ℝ) ≤ Real.exp (7 / 20 : ℝ) - Real.exp (-(7 / 20 : ℝ)) := by
      linarith
    have hsq : ((1 / 20 : ℝ) * (714 / 1000 : ℝ) / 2) ^ 2
        ≤ ((1 / 20 : ℝ) * (Real.exp (7 / 20) - Real.exp (-7 / 20)) / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [Real.exp_pos (-1 : ℝ)]
  calc ENNReal.ofReal (161 / 10 ^ 7 : ℝ)
      ≤ ENNReal.ofReal ((139 / 1000 : ℝ) * (116 / 10 ^ 6 : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by norm_num)
    _ = ENNReal.ofReal (139 / 1000 : ℝ) * ENNReal.ofReal (116 / 10 ^ 6 : ℝ) :=
        ENNReal.ofReal_mul (by norm_num)
    _ ≤ gaussianReal 0 1 (Set.Ici (1 : ℝ)) * ENNReal.ofReal _ :=
        mul_le_mul' gaussianReal_Ici_one_ge (ENNReal.ofReal_le_ofReal hcap)

/-- **Explicit numeric `TargetBlind` tracking lower bound:**
when `0 < R`, `u = 1 / 1000`, and `(c.tracking : ℝ) * (2 / 10 ^ 5) / dep.rate ≤ (c.missed : ℝ) / 7`
(so silence/muting is never cheaper than tracking),
`ENNReal.ofReal ((40 / 10 ^ 7 : ℝ) * (c.tracking : ℝ)) ≤ unifiedTargetBlindFloor dep c (1 / 1000)`.
-/
theorem unifiedTargetBlindFloor_ge_numeric (dep : Deployment H R) (c : Weights) (hR : 0 < R)
    (hm_ge : (c.tracking : ℝ) * (2 / 10 ^ 5 : ℝ) / dep.rate ≤ (c.missed : ℝ) / 7) :
    ENNReal.ofReal ((40 / 10 ^ 7 : ℝ) * (c.tracking : ℝ))
      ≤ unifiedTargetBlindFloor dep c (1 / 1000) := by
  unfold unifiedTargetBlindFloor
  rw [ite_eq_left ⟨hR, by norm_num⟩]
  have hrp : 0 < dep.rate := dep.rate_pos
  have hexp_ge : (999 / 1000 : ℝ) ≤ Real.exp (-maxClockLogRate) := by
    unfold maxClockLogRate
    have h := Real.add_one_le_exp (-(5 / 10000 : ℝ))
    linarith
  have hmin_ge : ENNReal.ofReal ((c.tracking : ℝ) * (161 / 10 ^ 7 : ℝ)
        * (Real.exp (-maxClockLogRate) / dep.rate))
      ≤ min ((c.tracking : ℝ≥0∞) * targetBaseSqFloor
              * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
            ((c.missed : ℝ≥0∞) / 7) := by
    refine le_min ?_ ?_
    · rw [ENNReal.ofReal_mul (mul_nonneg c.tracking.coe_nonneg (by norm_num)),
        ENNReal.ofReal_mul c.tracking.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_left (mul_le_mul_right targetBaseSqFloor_ge_numeric _) _
    · have hexp_le1 : Real.exp (-maxClockLogRate) ≤ 1 := by
        unfold maxClockLogRate; exact Real.exp_le_one_iff.mpr (by norm_num)
      have hle_r : (c.tracking : ℝ) * (161 / 10 ^ 7 : ℝ)
            * (Real.exp (-maxClockLogRate) / dep.rate) ≤ (c.missed : ℝ) / 7 := by
        have h1 : Real.exp (-maxClockLogRate) / dep.rate ≤ 1 / dep.rate :=
          div_le_div_of_nonneg_right hexp_le1 hrp.le
        have h2 : (c.tracking : ℝ) * (161 / 10 ^ 7 : ℝ)
              * (Real.exp (-maxClockLogRate) / dep.rate)
            ≤ (c.tracking : ℝ) * (2 / 10 ^ 5 : ℝ) / dep.rate := by
          have ht : 0 ≤ (c.tracking : ℝ) := c.tracking.coe_nonneg
          calc (c.tracking : ℝ) * (161 / 10 ^ 7 : ℝ)
                * (Real.exp (-maxClockLogRate) / dep.rate)
              ≤ (c.tracking : ℝ) * (161 / 10 ^ 7 : ℝ) * (1 / dep.rate) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (c.tracking : ℝ) * (161 / 10 ^ 7 : ℝ) / dep.rate := by ring
            _ ≤ (c.tracking : ℝ) * (2 / 10 ^ 5 : ℝ) / dep.rate :=
                div_le_div_of_nonneg_right (by linarith) hrp.le
        exact h2.trans hm_ge
      calc ENNReal.ofReal ((c.tracking : ℝ) * (161 / 10 ^ 7 : ℝ)
              * (Real.exp (-maxClockLogRate) / dep.rate))
          ≤ ENNReal.ofReal ((c.missed : ℝ) / 7) := ENNReal.ofReal_le_ofReal hle_r
        _ = (c.missed : ℝ≥0∞) / 7 := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 7),
              ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  refine le_trans ?_ (mul_le_mul_right hmin_ge _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcancel : (1 / 4 : ℝ) * (1 - 1 / 1000) * Real.exp (-maxClockLogRate) * dep.rate
        * ((c.tracking : ℝ) * (161 / 10 ^ 7 : ℝ) * (Real.exp (-maxClockLogRate) / dep.rate))
      = (1 / 4 : ℝ) * (999 / 1000 : ℝ) * (161 / 10 ^ 7 : ℝ)
        * (Real.exp (-maxClockLogRate) ^ 2) * (c.tracking : ℝ) := by
    have hne : dep.rate ≠ 0 := hrp.ne'
    field_simp [hne]; ring
  rw [hcancel]
  have hexp2 : (999 / 1000 : ℝ) ^ 2 ≤ Real.exp (-maxClockLogRate) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hexp_ge 2
  have ht : 0 ≤ (c.tracking : ℝ) := c.tracking.coe_nonneg
  nlinarith

end NumericTargetBlindFloor

/-! ## Section 2: `localQuietStaticBox` (`H = Unit, R = 1`) — `TargetBlind` Separation Box -/

section LocalQuietBox

open scoped Classical in
/-- Finite set of static hyperparameter coordinates constrained by `localQuietStaticBox`. -/
def localQuietCoords : Finset (StaticHyperCoord Unit 1) :=
  { ⟨.devQuantStepG none, rfl⟩, ⟨.devQuantStepG (some 0), rfl⟩,
    ⟨.swHostRateG (), rfl⟩, ⟨.xiHostOs (), rfl⟩,
    ⟨.hostWanderAmpG () 0, rfl⟩, ⟨.hostWanderAmpG () 1, rfl⟩,
    ⟨.hostWanderTimeG () 0, rfl⟩, ⟨.hostWanderTimeG () 1, rfl⟩,
    ⟨.devWanderAmpG none 0, rfl⟩, ⟨.devWanderAmpG none 1, rfl⟩,
    ⟨.devWanderAmpG (some 0) 0, rfl⟩, ⟨.devWanderAmpG (some 0) 1, rfl⟩,
    ⟨.devWanderTimeG none 0, rfl⟩, ⟨.devWanderTimeG none 1, rfl⟩,
    ⟨.devWanderTimeG (some 0) 0, rfl⟩, ⟨.devWanderTimeG (some 0) 1, rfl⟩ }

/-- Positive-mass static box on `StaticHyperSpace Unit 1` with fine timestamp quantization
(`qStep ≤ 1 / 10 ^ 5`), ultra-rare host switches (`lamSw ≤ 1 / 10 ^ 12`), quiet OS
(`xiOs ≤ -48`), and tiny crystal wander (`maxDevWanderLipSq ≤ 1 / 10 ^ 16`). -/
def localQuietStaticBox : Set (StaticHyperSpace Unit 1) :=
  let lo : StaticHyperCoord Unit 1 → ℝ := fun c =>
    match c.1 with
    | .devQuantStepG _ => -12
    | .swHostRateG _ => -50
    | .xiHostOs _ => -50
    | .hostWanderAmpG _ _ => -12
    | .devWanderAmpG _ _ => -12
    | .hostWanderTimeG _ _ => 0
    | .devWanderTimeG _ _ => 0
    | _ => 0
  let hi : StaticHyperCoord Unit 1 → ℝ := fun c =>
    match c.1 with
    | .devQuantStepG _ => -10
    | .swHostRateG _ => -48
    | .xiHostOs _ => -48
    | .hostWanderAmpG _ _ => -10
    | .devWanderAmpG _ _ => -10
    | .hostWanderTimeG _ _ => 2
    | .devWanderTimeG _ _ => 2
    | _ => 1
  staticHyperBox localQuietCoords lo hi

theorem measurableSet_localQuietStaticBox : MeasurableSet localQuietStaticBox :=
  measurableSet_staticHyperBox _ _ _

theorem staticHyperMeasure_localQuietStaticBox_pos :
    0 < staticHyperMeasure localQuietStaticBox := by
  classical
  unfold localQuietStaticBox
  refine staticHyperMeasure_staticHyperBox_pos _ _ _ fun c _ => ?_
  rcases c with ⟨c, _⟩
  cases c <;> dsimp only <;> norm_num

/-- Coordinate envelopes holding pointwise on `localQuietStaticBox`. -/
theorem localQuietStaticBox_envelopes {θ_s : StaticHyperSpace Unit 1}
    (hθ : θ_s ∈ localQuietStaticBox) (dep : Deployment Unit 1) :
    (∀ x : Option (Fin 1),
      PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ_s ⟨.devQuantStepG x, rfl⟩)
        ≤ 1 / 10 ^ 5)
    ∧ staticHostSwRate θ_s () ≤ 1 / 10 ^ 12
    ∧ staticXiOs θ_s () ≤ -48
    ∧ ∀ q : DynHyperSpace Unit 1 × DynSpace Unit 1,
        maxDevWanderLipSq dep (extractHyper (assembleRaw θ_s q).1) ≤ 1 / 10 ^ 16 := by
  have hget : ∀ (c : StaticHyperCoord Unit 1), c ∈ localQuietCoords →
      (cast (staticHyperCoord_val c) (θ_s c) : ℝ)
        ∈ Set.Icc (match c.1 with
          | .devQuantStepG _ => (-12 : ℝ) | .swHostRateG _ => -50
          | .xiHostOs _ => -50
          | .hostWanderAmpG _ _ => -12 | .devWanderAmpG _ _ => -12
          | .hostWanderTimeG _ _ => 0 | .devWanderTimeG _ _ => 0 | _ => 0)
          (match c.1 with
          | .devQuantStepG _ => (-10 : ℝ) | .swHostRateG _ => -48
          | .xiHostOs _ => -48
          | .hostWanderAmpG _ _ => -10 | .devWanderAmpG _ _ => -10
          | .hostWanderTimeG _ _ => 2 | .devWanderTimeG _ _ => 2 | _ => 1) :=
    fun c hc => hθ c hc
  have he4_le : Real.exp (-4 : ℝ) ≤ 1 / 50 := by
    have h := exp_neg_le_inv_sum_succ (x := (4 : ℝ)) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hx_le : (θ_s ⟨.devQuantStepG x, rfl⟩ : ℝ) ≤ -10 := by
      cases x with
      | none => exact (hget ⟨.devQuantStepG none, rfl⟩ (by simp [localQuietCoords])).2
      | some r => fin_cases r; exact (hget ⟨.devQuantStepG (some 0), rfl⟩
          (by simp [localQuietCoords])).2
    unfold PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    have he5 : Real.exp ((1 / 2 : ℝ) * (θ_s ⟨.devQuantStepG x, rfl⟩ : ℝ)) ≤ 1 / 50 :=
      (Real.exp_le_exp.mpr (by linarith)).trans he4_le
    linarith
  · have hsw_le : (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ) ≤ -48 :=
      (hget ⟨.swHostRateG (), rfl⟩ (by simp [localQuietCoords])).2
    unfold staticHostSwRate PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    have he24 : Real.exp ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ)) ≤ 1 / 10 ^ 10 := by
      have h1 : Real.exp ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ)) ≤ Real.exp (-24) :=
        Real.exp_le_exp.mpr (by linarith)
      have hpow : Real.exp (-24 : ℝ) = Real.exp (-4 : ℝ) ^ 6 := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num
      have hle : Real.exp (-4 : ℝ) ^ 6 ≤ (1 / 50 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (Real.exp_pos _).le he4_le 6
      norm_num at hle; linarith
    linarith
  · exact (hget ⟨.xiHostOs (), rfl⟩ (by simp [localQuietCoords])).2
  · intro q
    have hbound := maxDevWanderLipSq_le_of_bounds dep (extractHyper (assembleRaw θ_s q).1)
      (a_hi := -10) (t_lo := 0)
      (fun h k => by
        rw [sliceHyper_eq θ_s q]; cases h; fin_cases k
        · exact (hget ⟨.hostWanderAmpG () 0, rfl⟩ (by simp [localQuietCoords])).2
        · exact (hget ⟨.hostWanderAmpG () 1, rfl⟩ (by simp [localQuietCoords])).2)
      (fun h k => by
        rw [sliceHyper_eq θ_s q]; cases h; fin_cases k
        · exact (hget ⟨.hostWanderTimeG () 0, rfl⟩ (by simp [localQuietCoords])).1
        · exact (hget ⟨.hostWanderTimeG () 1, rfl⟩ (by simp [localQuietCoords])).1)
      (fun x k => by
        rw [sliceHyper_eq θ_s q]; cases x with
        | none =>
          fin_cases k
          · exact (hget ⟨.devWanderAmpG none 0, rfl⟩ (by simp [localQuietCoords])).2
          · exact (hget ⟨.devWanderAmpG none 1, rfl⟩ (by simp [localQuietCoords])).2
        | some r =>
          fin_cases r; fin_cases k
          · exact (hget ⟨.devWanderAmpG (some 0) 0, rfl⟩ (by simp [localQuietCoords])).2
          · exact (hget ⟨.devWanderAmpG (some 0) 1, rfl⟩ (by simp [localQuietCoords])).2)
      (fun x k => by
        rw [sliceHyper_eq θ_s q]; cases x with
        | none =>
          fin_cases k
          · exact (hget ⟨.devWanderTimeG none 0, rfl⟩ (by simp [localQuietCoords])).1
          · exact (hget ⟨.devWanderTimeG none 1, rfl⟩ (by simp [localQuietCoords])).1
        | some r =>
          fin_cases r; fin_cases k
          · exact (hget ⟨.devWanderTimeG (some 0) 0, rfl⟩ (by simp [localQuietCoords])).1
          · exact (hget ⟨.devWanderTimeG (some 0) 1, rfl⟩ (by simp [localQuietCoords])).1)
    refine hbound.trans ?_
    have he4' : Real.exp ((2 / 5 : ℝ) * (-10 - 0)) ≤ 1 / 50 := by
      rw [show (2 / 5 : ℝ) * (-10 - 0) = -4 by norm_num]; exact he4_le
    have hsq : ((16 / 60000000 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-10 - 0))) ^ 2
        ≤ ((16 / 60000000 : ℝ) * (1 / 50 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left he4' (by norm_num)) 2
    push_cast; norm_num at hsq ⊢; linarith

/-- **Numeric `TargetBlind` lower bound on `localQuietStaticBox`:**
EVERY `TargetBlind` coded solution `τ` (including `FixedDelay.solution p` for EVERY fixed latency)
incurs at least `ENNReal.ofReal ((40 / 10 ^ 7 : ℝ) * (c.tracking : ℝ))` on
`sliceMeasure (staticHyperSlice localQuietStaticBox)` whenever `c.missed` suffices to rule out
silence! -/
theorem localQuiet_targetBlind_leastExpectedCost_ge (dep : Deployment Unit 1)
    {Msg : Type} (τ : CodedSolution Unit 1 Msg) (lookahead : ℕ+) (c : Weights)
    (htb : TargetBlind τ)
    (hm_ge : (c.tracking : ℝ) * (2 / 10 ^ 5 : ℝ) / dep.rate ≤ (c.missed : ℝ) / 7)
    (hmeas : ∀ T : Time, Measurable fun p : UnifiedSpace Unit 1 =>
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T)
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice localQuietStaticBox),
      τ.WithinStep (unifiedWorld dep p) lookahead (1 / 1000)) :
    ENNReal.ofReal ((40 / 10 ^ 7 : ℝ) * (c.tracking : ℝ))
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice localQuietStaticBox))
          (unifiedWorld dep) lookahead c := by
  have hpos_h : 0 < hyperMeasure (staticHyperSlice localQuietStaticBox) := by
    rw [hyperMeasure_staticHyperSlice measurableSet_localQuietStaticBox]
    exact staticHyperMeasure_localQuietStaticBox_pos
  exact (unifiedTargetBlindFloor_ge_numeric dep c Nat.one_pos hm_ge).trans
    (slice_targetBlind_leastExpectedCost_ge dep τ lookahead c (by norm_num) (by norm_num) htb
      (targetBaseIndependent_staticHyperSlice measurableSet_localQuietStaticBox)
      hpos_h hmeas hstep)

end LocalQuietBox

/-! ## Section 3: `wifiArqSepStaticBox` (`H = Fin 2, R = 1`) — `NoArq` Separation Box -/

section WifiArqSepBox

open scoped Classical in
/-- Finite set of static hyperparameter coordinates constrained by `wifiArqSepStaticBox`. -/
def wifiArqSepCoords : Finset (StaticHyperCoord (Fin 2) 1) :=
  let z01 : HostPair (Fin 2) := pairOf (0 : Fin 2) 1 (by decide)
  { ⟨.xiGlobalNet, rfl⟩, ⟨.xiHostNet 0, rfl⟩, ⟨.xiHostNet 1, rfl⟩,
    ⟨.xiHostOs 0, rfl⟩, ⟨.xiHostOs 1, rfl⟩,
    ⟨.xiChannel, rfl⟩, ⟨.swChannelRateG, rfl⟩,
    ⟨.swHostRateG 0, rfl⟩, ⟨.swHostRateG 1, rfl⟩,
    ⟨.swLinkRateG 0 1, rfl⟩, ⟨.swLinkRateG 1 0, rfl⟩,
    ⟨.xiPairRoute z01, rfl⟩, ⟨.pairBaseRttG z01, rfl⟩,
    ⟨.hostWanderAmpG 0 0, rfl⟩, ⟨.hostWanderAmpG 0 1, rfl⟩,
    ⟨.hostWanderAmpG 1 0, rfl⟩, ⟨.hostWanderAmpG 1 1, rfl⟩,
    ⟨.hostWanderTimeG 0 0, rfl⟩, ⟨.hostWanderTimeG 0 1, rfl⟩,
    ⟨.hostWanderTimeG 1 0, rfl⟩, ⟨.hostWanderTimeG 1 1, rfl⟩,
    ⟨.devWanderAmpG none 0, rfl⟩, ⟨.devWanderAmpG none 1, rfl⟩,
    ⟨.devWanderAmpG (some 0) 0, rfl⟩, ⟨.devWanderAmpG (some 0) 1, rfl⟩,
    ⟨.devWanderTimeG none 0, rfl⟩, ⟨.devWanderTimeG none 1, rfl⟩,
    ⟨.devWanderTimeG (some 0) 0, rfl⟩, ⟨.devWanderTimeG (some 0) 1, rfl⟩ }

/-- Positive-mass 2-host (`Fin 2`, `R = 1`) static box tuned for end-to-end `NoArq` separation:
- `staticXiPairNet θ_s 0 1 ∈ [-171 / 20, -169 / 20]` (`[-8.55, -8.45]`), giving
  `NoArq` outage floor `≥ (c.missed * dep.rate * (1 - u)) * (5 / 10 ^ 19)` while ARQ jittered
  escape + `3`-of-`200` packet loss is `< 2 × 10⁻²³` (`> 25,000×` smaller!),
- ultra-quiet OS/channel (`≤ -58`) and switch rates (`≤ 1 / 10 ^ 53`),
- tiny `baseRtt ≤ 1 / 10 ^ 6` and tiny crystal wander `maxDevWanderLipSq ≤ 1 / 10 ^ 16`. -/
def wifiArqSepStaticBox : Set (StaticHyperSpace (Fin 2) 1) :=
  let lo : StaticHyperCoord (Fin 2) 1 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => -1 / 100
    | .xiHostNet 0 => -50
    | .xiHostNet 1 => -1423 / 100
    | .xiHostOs _ => -60
    | .xiChannel => -60
    | .swChannelRateG => -122
    | .swHostRateG _ => -122
    | .swLinkRateG _ _ => -122
    | .xiPairRoute _ => -1
    | .pairBaseRttG _ => -10
    | .hostWanderAmpG _ _ => -12
    | .devWanderAmpG _ _ => -12
    | .hostWanderTimeG _ _ => 0
    | .devWanderTimeG _ _ => 0
    | _ => 0
  let hi : StaticHyperCoord (Fin 2) 1 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => 1 / 100
    | .xiHostNet 0 => -48
    | .xiHostNet 1 => -1410 / 100
    | .xiHostOs _ => -58
    | .xiChannel => -58
    | .swChannelRateG => -120
    | .swHostRateG _ => -120
    | .swLinkRateG _ _ => -120
    | .xiPairRoute _ => 0
    | .pairBaseRttG _ => -8
    | .hostWanderAmpG _ _ => -10
    | .devWanderAmpG _ _ => -10
    | .hostWanderTimeG _ _ => 2
    | .devWanderTimeG _ _ => 2
    | _ => 1
  staticHyperBox wifiArqSepCoords lo hi

theorem measurableSet_wifiArqSepStaticBox : MeasurableSet wifiArqSepStaticBox :=
  measurableSet_staticHyperBox _ _ _

theorem staticHyperMeasure_wifiArqSepStaticBox_pos :
    0 < staticHyperMeasure wifiArqSepStaticBox := by
  classical
  unfold wifiArqSepStaticBox
  refine staticHyperMeasure_staticHyperBox_pos _ _ _ fun c _ => ?_
  rcases c with ⟨c, _⟩
  cases c with
  | xiHostNet h => fin_cases h <;> dsimp only <;> norm_num
  | _ => dsimp only; norm_num

private theorem exp_neg_120_le : Real.exp (-120 : ℝ) ≤ 1 / 10 ^ 50 := by
  have he4 : Real.exp (-4 : ℝ) ≤ 1 / 50 := by
    have h := exp_neg_le_inv_sum_succ (x := (4 : ℝ)) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hpow : Real.exp (-120 : ℝ) = Real.exp (-4 : ℝ) ^ 30 := by
    rw [← Real.exp_natCast_mul]; congr 1; norm_num
  rw [hpow]
  have hle : Real.exp (-4 : ℝ) ^ 30 ≤ (1 / 50 : ℝ) ^ 30 :=
    pow_le_pow_left₀ (Real.exp_pos _).le he4 30
  exact hle.trans (by norm_num)

/-- Coordinate envelopes holding pointwise on `wifiArqSepStaticBox`. -/
theorem wifiArqSepStaticBox_envelopes {θ_s : StaticHyperSpace (Fin 2) 1}
    (hθ : θ_s ∈ wifiArqSepStaticBox) :
    (-171 / 20 : ℝ) ≤ staticXiPairNet θ_s 0 1
    ∧ staticXiPairNet θ_s 0 1 ≤ -169 / 20
    ∧ staticLinkSwRate θ_s 0 1 ≤ 1 / 10 ^ 52
    ∧ staticLinkSwRate θ_s 1 0 ≤ 1 / 10 ^ 52
    ∧ (∀ h : Fin 2, staticHostSwRate θ_s h ≤ 1 / 10 ^ 52)
    ∧ staticChSwRate θ_s ≤ 1 / 10 ^ 52
    ∧ (∀ h : Fin 2, staticXiOs θ_s h ≤ -58)
    ∧ staticXiCh θ_s ≤ -58 := by
  have hget : ∀ (c : StaticHyperCoord (Fin 2) 1), c ∈ wifiArqSepCoords →
      (cast (staticHyperCoord_val c) (θ_s c) : ℝ)
        ∈ Set.Icc (match c.1 with
          | .xiGlobalNet => (-1 / 100 : ℝ) | .xiHostNet 0 => -50
          | .xiHostNet 1 => -1423 / 100 | .xiHostOs _ => -60
          | .xiChannel => -60 | .swChannelRateG => -122 | .swHostRateG _ => -122
          | .swLinkRateG _ _ => -122 | .xiPairRoute _ => -1 | .pairBaseRttG _ => -10
          | .hostWanderAmpG _ _ => -12 | .devWanderAmpG _ _ => -12
          | .hostWanderTimeG _ _ => 0 | .devWanderTimeG _ _ => 0 | _ => 0)
          (match c.1 with
          | .xiGlobalNet => (1 / 100 : ℝ) | .xiHostNet 0 => -48
          | .xiHostNet 1 => -1410 / 100 | .xiHostOs _ => -58
          | .xiChannel => -58 | .swChannelRateG => -120 | .swHostRateG _ => -120
          | .swLinkRateG _ _ => -120 | .xiPairRoute _ => 0 | .pairBaseRttG _ => -8
          | .hostWanderAmpG _ _ => -10 | .devWanderAmpG _ _ => -10
          | .hostWanderTimeG _ _ => 2 | .devWanderTimeG _ _ => 2 | _ => 1) :=
    fun c hc => hθ c hc
  have hgn : (θ_s ⟨.xiGlobalNet, rfl⟩ : ℝ) ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100) :=
    hget ⟨.xiGlobalNet, rfl⟩ (by simp [wifiArqSepCoords])
  have hn0 : (θ_s ⟨.xiHostNet 0, rfl⟩ : ℝ) ∈ Set.Icc (-50 : ℝ) (-48) :=
    hget ⟨.xiHostNet 0, rfl⟩ (by simp [wifiArqSepCoords])
  have hn1 : (θ_s ⟨.xiHostNet 1, rfl⟩ : ℝ) ∈ Set.Icc (-1423 / 100 : ℝ) (-1410 / 100) :=
    hget ⟨.xiHostNet 1, rfl⟩ (by simp [wifiArqSepCoords])
  have hsw_fn : ∀ z : ℝ, z ≤ -120 →
      PathSample.logNorm (Real.log (1 / 300)) 1 z ≤ 1 / 10 ^ 52 := fun z hz => by
    unfold PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    have h1 : Real.exp ((1 : ℝ) * z) ≤ Real.exp (-120 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [exp_neg_120_le]
  have hsw01 := hsw_fn _ (hget ⟨.swLinkRateG 0 1, rfl⟩ (by simp [wifiArqSepCoords])).2
  have hsw10 := hsw_fn _ (hget ⟨.swLinkRateG 1 0, rfl⟩ (by simp [wifiArqSepCoords])).2
  have hswH : ∀ h : Fin 2, staticHostSwRate θ_s h ≤ 1 / 10 ^ 52 := fun h => by
    fin_cases h
    · exact hsw_fn _ (hget ⟨.swHostRateG 0, rfl⟩ (by simp [wifiArqSepCoords])).2
    · exact hsw_fn _ (hget ⟨.swHostRateG 1, rfl⟩ (by simp [wifiArqSepCoords])).2
  have hswC : staticChSwRate θ_s ≤ 1 / 10 ^ 52 :=
    hsw_fn _ (hget ⟨.swChannelRateG, rfl⟩ (by simp [wifiArqSepCoords])).2
  have hxiOs : ∀ h : Fin 2, staticXiOs θ_s h ≤ -58 := fun h => by
    unfold staticXiOs
    fin_cases h
    · exact (hget ⟨.xiHostOs 0, rfl⟩ (by simp [wifiArqSepCoords])).2
    · exact (hget ⟨.xiHostOs 1, rfl⟩ (by simp [wifiArqSepCoords])).2
  have hxiC : staticXiCh θ_s ≤ -58 := (hget ⟨.xiChannel, rfl⟩ (by simp [wifiArqSepCoords])).2
  have hx0 : staticXiNet θ_s 0 ≤ -171 / 20 := by
    unfold staticXiNet; dsimp only at hgn hn0; linarith [hgn.2, hn0.2]
  have hx1_lo : (-171 / 20 : ℝ) ≤ staticXiNet θ_s 1 := by
    unfold staticXiNet; dsimp only at hgn hn1; linarith [hgn.1, hn1.1]
  have hx1_hi : staticXiNet θ_s 1 ≤ -169 / 20 := by
    unfold staticXiNet; dsimp only at hgn hn1; linarith [hgn.2, hn1.2]
  refine ⟨?_, ?_, hsw01, hsw10, hswH, hswC, hxiOs, hxiC⟩
  · unfold staticXiPairNet; exact le_trans hx1_lo (le_max_right _ _)
  · unfold staticXiPairNet; exact max_le (hx0.trans (by norm_num)) hx1_hi

/-- **Closed-form `NoArq` (`UnifiedHandoverOnly`) lower bound on `wifiArqSepStaticBox`:**
for any 2-host deployment (`sender = 0, host 0 = 1`) and any `UnifiedHandoverOnly` coded solution
`τ`, `τ.leastExpectedCost` on `sliceMeasure (staticHyperSlice wifiArqSepStaticBox)` is at least
`c.missed * ((1 / 64) * (1 - u) * exp (-maxClockLogRate) * dep.rate)`
`* noArqOutageProbLB (-171 / 20) (-169 / 20) (1 / 1000) (1 / 1000)`. -/
theorem wifiArqSep_noArq_leastExpectedCost_ge (dep : Deployment (Fin 2) 1)
    (hsend : dep.sender = 0) (hh0 : dep.host 0 = 1)
    {Msg : Type} (τ : CodedSolution (Fin 2) 1 Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice wifiArqSepStaticBox),
      τ.WithinStep (unifiedWorld dep p) lookahead u) :
    (c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
        * ENNReal.ofReal (noArqOutageProbLB (-171 / 20) (-169 / 20) (1 / 1000) (1 / 1000))
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice wifiArqSepStaticBox))
          (unifiedWorld dep) lookahead c := by
  have h1 := staticSlice_noArq_leastExpectedCost_ge_of_box dep
    measurableSet_wifiArqSepStaticBox staticHyperMeasure_wifiArqSepStaticBox_pos
    τ lookahead c hu0 hu1 hho hstep (r₀ := 0) (by rw [hsend, hh0]; decide)
    (wn_lo := -171 / 20) (wn_hi := -169 / 20) (δ := 1 / 1000) (h := 1 / 1000)
    (by norm_num) (by norm_num)
    (fun θ_s hθ => by
      obtain ⟨hlo, hhi, hsw, _⟩ := wifiArqSepStaticBox_envelopes hθ
      rw [hsend, hh0]
      refine ⟨hlo, hhi, ?_⟩
      have hcast : ((1 / 1000 : ℚ) : ℝ) = (1 / 1000 : ℝ) := by norm_num
      rw [hcast]; linarith)
  simpa using h1

end WifiArqSepBox

/-! ## Section 4: `hybridPeerQuietStaticBox` (`H = Fin 3, R = 2`) — `Star` Separation Box -/

section HybridPeerQuietBox

open scoped Classical in
/-- Finite set of static hyperparameter coordinates constrained by `hybridPeerQuietStaticBox`. -/
def hybridPeerQuietCoords : Finset (StaticHyperCoord (Fin 3) 2) :=
  let z01 : HostPair (Fin 3) := pairOf (0 : Fin 3) 1 (by decide)
  let z02 : HostPair (Fin 3) := pairOf (0 : Fin 3) 2 (by decide)
  let z12 : HostPair (Fin 3) := pairOf (1 : Fin 3) 2 (by decide)
  { ⟨.xiGlobalNet, rfl⟩, ⟨.xiHostNet 0, rfl⟩, ⟨.xiHostNet 1, rfl⟩, ⟨.xiHostNet 2, rfl⟩,
    ⟨.xiHostOs 0, rfl⟩, ⟨.xiHostOs 1, rfl⟩, ⟨.xiHostOs 2, rfl⟩,
    ⟨.xiChannel, rfl⟩, ⟨.swChannelRateG, rfl⟩,
    ⟨.swHostRateG 0, rfl⟩, ⟨.swHostRateG 1, rfl⟩, ⟨.swHostRateG 2, rfl⟩,
    ⟨.swLinkRateG 0 1, rfl⟩, ⟨.swLinkRateG 1 0, rfl⟩,
    ⟨.swLinkRateG 0 2, rfl⟩, ⟨.swLinkRateG 2 0, rfl⟩,
    ⟨.swLinkRateG 1 2, rfl⟩, ⟨.swLinkRateG 2 1, rfl⟩,
    ⟨.xiPairRoute z01, rfl⟩, ⟨.xiPairRoute z02, rfl⟩, ⟨.xiPairRoute z12, rfl⟩,
    ⟨.pairBaseRttG z01, rfl⟩, ⟨.pairBaseRttG z02, rfl⟩, ⟨.pairBaseRttG z12, rfl⟩,
    ⟨.pairSplitSpreadG z01, rfl⟩, ⟨.pairSplitSpreadG z02, rfl⟩,
    ⟨.hostOffsetScaleG 0, rfl⟩, ⟨.hostOffsetScaleG 1, rfl⟩, ⟨.hostOffsetScaleG 2, rfl⟩,
    ⟨.devQuantStepG none, rfl⟩, ⟨.devQuantStepG (some 0), rfl⟩, ⟨.devQuantStepG (some 1), rfl⟩ }

/-- **Quiet 3-host hybrid peer static box (`Fin 3`, `R = 2`):**
ALL THREE links have ultra-quiet `xiPairNet ∈ [-14, -10]` (negligible outages/losses/jitter),
sender links `(0, 1)` and `(0, 2)` have `baseRtt ≥ R_slow` and `splitSpread ≥ 9 / 20`, while
wired-LAN peer link `(1, 2)` has `baseRtt ≤ R_peer`!
Every `Star` solution pays at least `hybridPeerStarFloorLB dep.rate R_slow c uMax`, while
`unifiedSolution`'s blind measured-RTT Graph-BLUE locks `(1, 2)` to `O(R_peer)`! -/
def hybridPeerQuietStaticBox (R_slow R_peer : ℝ) : Set (StaticHyperSpace (Fin 3) 2) :=
  let z12 : HostPair (Fin 3) := pairOf (1 : Fin 3) 2 (by decide)
  -- `xiGlobalNet, xiHostNet h ∈ [-10, -8]` ⇒ `xiNet h ∈ [-14, -56/5] ⊆ [-14, -10]`.
  -- On `(0,1),(0,2)`: `xiPairRoute ∈ [0, 1]`, so `(7/5)*(xiPairNet + (7/20)*xiPairRoute) ≥ -98/5`.
  let gSlow : ℝ := (Real.log R_slow - Real.log (1 / 1000) + 98 / 5) / (7 / 20)
  -- On `(1,2)`: `xiPairNet ≤ -10` and `xiPairRoute ≤ 0`, so `(7/5)*(...) ≤ -14`.
  let gPeer : ℝ := (Real.log R_peer - Real.log (1 / 1000) + 14) / (7 / 20)
  let lo : StaticHyperCoord (Fin 3) 2 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => -10
    | .xiHostNet _ => -10
    | .xiHostOs _ => -50
    | .xiChannel => -50
    | .swChannelRateG => -122
    | .swHostRateG _ => -122
    | .swLinkRateG _ _ => -122
    | .xiPairRoute z => if z = z12 then -1 else 0
    | .pairBaseRttG z => if z = z12 then gPeer - 1 else gSlow
    | .pairSplitSpreadG _ => 70
    | .hostOffsetScaleG _ => 0
    | .devQuantStepG _ => -12
    | _ => 0
  let hi : StaticHyperCoord (Fin 3) 2 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => -8
    | .xiHostNet _ => -8
    | .xiHostOs _ => -48
    | .xiChannel => -48
    | .swChannelRateG => -120
    | .swHostRateG _ => -120
    | .swLinkRateG _ _ => -120
    | .xiPairRoute z => if z = z12 then 0 else 1
    | .pairBaseRttG z => if z = z12 then gPeer else gSlow + 1
    | .pairSplitSpreadG _ => 71
    | .hostOffsetScaleG _ => 1
    | .devQuantStepG _ => -10
    | _ => 1
  staticHyperBox hybridPeerQuietCoords lo hi

theorem measurableSet_hybridPeerQuietStaticBox (R_slow R_peer : ℝ) :
    MeasurableSet (hybridPeerQuietStaticBox R_slow R_peer) :=
  measurableSet_staticHyperBox _ _ _

theorem staticHyperMeasure_hybridPeerQuietStaticBox_pos (R_slow R_peer : ℝ) :
    0 < staticHyperMeasure (hybridPeerQuietStaticBox R_slow R_peer) := by
  classical
  unfold hybridPeerQuietStaticBox
  refine staticHyperMeasure_staticHyperBox_pos _ _ _ fun c _ => ?_
  rcases c with ⟨c, _⟩
  cases c with
  | xiPairRoute z => dsimp only; split_ifs <;> norm_num
  | pairBaseRttG z => dsimp only; split_ifs <;> linarith
  | _ => dsimp only; norm_num

/-- Coordinate envelopes holding pointwise on `hybridPeerQuietStaticBox R_slow R_peer`. -/
theorem hybridPeerQuietStaticBox_envelopes {R_slow R_peer : ℝ} (hRs : 0 < R_slow)
    (hRp : 0 < R_peer) {θ_s : StaticHyperSpace (Fin 3) 2}
    (hθ : θ_s ∈ hybridPeerQuietStaticBox R_slow R_peer) :
    let θ := staticToHyper (extractStaticHyper θ_s)
    R_slow ≤ PathSample.baseRtt θ 0 1
    ∧ R_slow ≤ PathSample.baseRtt θ 0 2
    ∧ PathSample.baseRtt θ 1 2 ≤ R_peer
    ∧ 9 / 20 ≤ PathSample.splitSpread θ 0 1
    ∧ 9 / 20 ≤ PathSample.splitSpread θ 0 2
    ∧ (∀ h : Fin 3, 1000 ≤ PathSample.hostOffsetScale θ h)
    ∧ (∀ i j : Fin 3, staticXiPairNet θ_s i j ≤ -10) := by
  intro θ
  let z01 : HostPair (Fin 3) := pairOf (0 : Fin 3) 1 (by decide)
  let z02 : HostPair (Fin 3) := pairOf (0 : Fin 3) 2 (by decide)
  let z12 : HostPair (Fin 3) := pairOf (1 : Fin 3) 2 (by decide)
  let gSlow : ℝ := (Real.log R_slow - Real.log (1 / 1000) + 98 / 5) / (7 / 20)
  let gPeer : ℝ := (Real.log R_peer - Real.log (1 / 1000) + 14) / (7 / 20)
  have hz01_ne : z01 ≠ z12 := by decide
  have hz02_ne : z02 ≠ z12 := by decide
  have hget : ∀ (c : StaticHyperCoord (Fin 3) 2), c ∈ hybridPeerQuietCoords →
      (cast (staticHyperCoord_val c) (θ_s c) : ℝ)
        ∈ Set.Icc (match c.1 with
          | .xiGlobalNet => (-10 : ℝ) | .xiHostNet _ => -10
          | .xiHostOs _ => -50 | .xiChannel => -50
          | .swChannelRateG => -122 | .swHostRateG _ => -122 | .swLinkRateG _ _ => -122
          | .xiPairRoute z => if z = z12 then -1 else 0
          | .pairBaseRttG z => if z = z12 then gPeer - 1 else gSlow
          | .pairSplitSpreadG _ => 70 | .hostOffsetScaleG _ => 0
          | .devQuantStepG _ => -12 | _ => 0)
          (match c.1 with
          | .xiGlobalNet => (-8 : ℝ) | .xiHostNet _ => -8
          | .xiHostOs _ => -48 | .xiChannel => -48
          | .swChannelRateG => -120 | .swHostRateG _ => -120 | .swLinkRateG _ _ => -120
          | .xiPairRoute z => if z = z12 then 0 else 1
          | .pairBaseRttG z => if z = z12 then gPeer else gSlow + 1
          | .pairSplitSpreadG _ => 71 | .hostOffsetScaleG _ => 1
          | .devQuantStepG _ => -10 | _ => 1) := fun c hc => hθ c hc
  have hgn : (θ_s ⟨.xiGlobalNet, rfl⟩ : ℝ) ∈ Set.Icc (-10 : ℝ) (-8) :=
    hget ⟨.xiGlobalNet, rfl⟩ (by simp [hybridPeerQuietCoords])
  have hxn : ∀ h : Fin 3, (-14 : ℝ) ≤ PathSample.xiNet θ h ∧ PathSample.xiNet θ h ≤ -10 := by
    intro h
    have hh : (θ_s ⟨.xiHostNet h, rfl⟩ : ℝ) ∈ Set.Icc (-10 : ℝ) (-8) := by
      fin_cases h
      · exact hget ⟨.xiHostNet 0, rfl⟩ (by simp [hybridPeerQuietCoords])
      · exact hget ⟨.xiHostNet 1, rfl⟩ (by simp [hybridPeerQuietCoords])
      · exact hget ⟨.xiHostNet 2, rfl⟩ (by simp [hybridPeerQuietCoords])
    change (-14 : ℝ) ≤ (4 / 5) * (θ_s ⟨.xiGlobalNet, rfl⟩ : ℝ)
        + (3 / 5) * (θ_s ⟨.xiHostNet h, rfl⟩ : ℝ)
      ∧ (4 / 5) * (θ_s ⟨.xiGlobalNet, rfl⟩ : ℝ)
        + (3 / 5) * (θ_s ⟨.xiHostNet h, rfl⟩ : ℝ) ≤ -10
    constructor <;> linarith [hgn.1, hgn.2, hh.1, hh.2]
  have hxp_lo : ∀ i j : Fin 3, (-14 : ℝ) ≤ PathSample.xiPairNet θ i j := fun i j =>
    le_trans (hxn i).1 (le_max_left _ _)
  have hxp_hi : ∀ i j : Fin 3, PathSample.xiPairNet θ i j ≤ -10 := fun i j =>
    max_le (hxn i).2 (hxn j).2
  have hr01 : (0 : ℝ) ≤ θ (.xiPairRoute z01) := by
    have h := (hget ⟨.xiPairRoute z01, rfl⟩ (by simp [hybridPeerQuietCoords, z01])).1
    dsimp only at h; rw [ite_eq_right hz01_ne] at h; exact h
  have hr02 : (0 : ℝ) ≤ θ (.xiPairRoute z02) := by
    have h := (hget ⟨.xiPairRoute z02, rfl⟩ (by simp [hybridPeerQuietCoords, z02])).1
    dsimp only at h; rw [ite_eq_right hz02_ne] at h; exact h
  have hr12 : θ (.xiPairRoute z12) ≤ 0 := by
    have h := (hget ⟨.xiPairRoute z12, rfl⟩ (by simp [hybridPeerQuietCoords, z12])).2
    dsimp only at h; rw [ite_eq_left rfl] at h; exact h
  have hb01 : gSlow ≤ θ (.pairBaseRttG z01) := by
    have h := (hget ⟨.pairBaseRttG z01, rfl⟩ (by simp [hybridPeerQuietCoords, z01])).1
    dsimp only at h; rw [ite_eq_right hz01_ne] at h; exact h
  have hb02 : gSlow ≤ θ (.pairBaseRttG z02) := by
    have h := (hget ⟨.pairBaseRttG z02, rfl⟩ (by simp [hybridPeerQuietCoords, z02])).1
    dsimp only at h; rw [ite_eq_right hz02_ne] at h; exact h
  have hb12 : θ (.pairBaseRttG z12) ≤ gPeer := by
    have h := (hget ⟨.pairBaseRttG z12, rfl⟩ (by simp [hybridPeerQuietCoords, z12])).2
    dsimp only at h; rw [ite_eq_left rfl] at h; exact h
  have hs01 : (70 : ℝ) ≤ θ (.pairSplitSpreadG z01) :=
    (hget ⟨.pairSplitSpreadG z01, rfl⟩ (by simp [hybridPeerQuietCoords, z01])).1
  have hs02 : (70 : ℝ) ≤ θ (.pairSplitSpreadG z02) :=
    (hget ⟨.pairSplitSpreadG z02, rfl⟩ (by simp [hybridPeerQuietCoords, z02])).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PathSample.baseRtt PathSample.logNorm
    rw [dite_eq_right (by decide : (0 : Fin 3) ≠ 1), ← Real.exp_log hRs]
    refine Real.exp_le_exp.mpr ?_
    have hm : Real.log R_slow - Real.log (1 / 1000) + 98 / 5
        ≤ (7 / 20) * θ (.pairBaseRttG z01) := by
      dsimp only [gSlow] at hb01; linarith
    change Real.log R_slow ≤ Real.log (1 / 1000) + (7 / 5) * (PathSample.xiPairNet θ 0 1
      + (7 / 20) * θ (.xiPairRoute z01)) + (7 / 20) * θ (.pairBaseRttG z01)
    linarith [hxp_lo 0 1, hr01]
  · unfold PathSample.baseRtt PathSample.logNorm
    rw [dite_eq_right (by decide : (0 : Fin 3) ≠ 2), ← Real.exp_log hRs]
    refine Real.exp_le_exp.mpr ?_
    have hm : Real.log R_slow - Real.log (1 / 1000) + 98 / 5
        ≤ (7 / 20) * θ (.pairBaseRttG z02) := by
      dsimp only [gSlow] at hb02; linarith
    change Real.log R_slow ≤ Real.log (1 / 1000) + (7 / 5) * (PathSample.xiPairNet θ 0 2
      + (7 / 20) * θ (.xiPairRoute z02)) + (7 / 20) * θ (.pairBaseRttG z02)
    linarith [hxp_lo 0 2, hr02]
  · unfold PathSample.baseRtt PathSample.logNorm
    rw [dite_eq_right (by decide : (1 : Fin 3) ≠ 2), ← Real.exp_log hRp]
    refine Real.exp_le_exp.mpr ?_
    have hm : (7 / 20) * θ (.pairBaseRttG z12) ≤ Real.log R_peer - Real.log (1 / 1000) + 14 := by
      dsimp only [gPeer] at hb12; linarith
    change Real.log (1 / 1000) + (7 / 5) * (PathSample.xiPairNet θ 1 2
      + (7 / 20) * θ (.xiPairRoute z12)) + (7 / 20) * θ (.pairBaseRttG z12) ≤ Real.log R_peer
    linarith [hxp_hi 1 2, hr12]
  · unfold PathSample.splitSpread
    rw [dite_eq_right (by decide : (0 : Fin 3) ≠ 1)]
    have harg : (0 : ℝ) ≤ -6 / 5 + (7 / 5) * (PathSample.xiPairNet θ 0 1
        + (2 / 5) * θ (.xiPairRoute z01)) + (3 / 10) * θ (.pairSplitSpreadG z01) := by
      linarith [hxp_lo 0 1, hr01, hs01]
    have hsig : (1 / 2 : ℝ) ≤ sigmoid (-6 / 5 + (7 / 5) * (PathSample.xiPairNet θ 0 1
        + (2 / 5) * θ (.xiPairRoute z01)) + (3 / 10) * θ (.pairSplitSpreadG z01)) := by
      calc (1 / 2 : ℝ) = sigmoid 0 := by unfold sigmoid; norm_num
        _ ≤ _ := sigmoid_strictMono.monotone harg
    change 9 / 20 ≤ (9 / 10) * sigmoid _
    linarith
  · unfold PathSample.splitSpread
    rw [dite_eq_right (by decide : (0 : Fin 3) ≠ 2)]
    have harg : (0 : ℝ) ≤ -6 / 5 + (7 / 5) * (PathSample.xiPairNet θ 0 2
        + (2 / 5) * θ (.xiPairRoute z02)) + (3 / 10) * θ (.pairSplitSpreadG z02) := by
      linarith [hxp_lo 0 2, hr02, hs02]
    have hsig : (1 / 2 : ℝ) ≤ sigmoid (-6 / 5 + (7 / 5) * (PathSample.xiPairNet θ 0 2
        + (2 / 5) * θ (.xiPairRoute z02)) + (3 / 10) * θ (.pairSplitSpreadG z02)) := by
      calc (1 / 2 : ℝ) = sigmoid 0 := by unfold sigmoid; norm_num
        _ ≤ _ := sigmoid_strictMono.monotone harg
    change 9 / 20 ≤ (9 / 10) * sigmoid _
    linarith
  · intro h
    unfold PathSample.hostOffsetScale PathSample.logNorm
    have hge0 : (0 : ℝ) ≤ θ (.hostOffsetScaleG h) := by
      fin_cases h
      · exact (hget ⟨.hostOffsetScaleG 0, rfl⟩ (by simp [hybridPeerQuietCoords])).1
      · exact (hget ⟨.hostOffsetScaleG 1, rfl⟩ (by simp [hybridPeerQuietCoords])).1
      · exact (hget ⟨.hostOffsetScaleG 2, rfl⟩ (by simp [hybridPeerQuietCoords])).1
    calc (1000 : ℝ) = Real.exp (Real.log 1000) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log 1000 + (1 / 2) * θ (.hostOffsetScaleG h)) :=
          Real.exp_le_exp.mpr (by linarith)
  · intro i j
    exact hxp_hi i j

/-- **Closed-form `Star` lower bound on `hybridPeerQuietStaticBox R_slow R_peer`:**
EVERY `Star` coded solution `τ` incurs at least
`ENNReal.ofReal (hybridPeerStarFloorLB dep.rate R_slow c uMax)` on
`sliceMeasure (staticHyperSlice (hybridPeerQuietStaticBox R_slow R_peer))`, EVEN THOUGH all three
links have quiet `xiPairNet ≤ -10`! -/
theorem hybridPeerQuiet_star_leastExpectedCost_ge {Msg : Type} (dep : Deployment (Fin 3) 2)
    (hsend : dep.sender = 0) (hh0 : dep.host 0 = 1) (hh1 : dep.host 1 = 2)
    {R_slow R_peer : ℝ} (hRs : 0 < R_slow) (hRp : 0 < R_peer)
    (lookahead : ℕ+) (c : Weights) {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (τ : CodedSolution (Fin 3) 2 Msg) (hstar : τ.IsStar dep.sender)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace (Fin 3) 2 → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths (Fin 3) 2) (ω : DynPaths (Fin 3) 2) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice (hybridPeerQuietStaticBox R_slow R_peer)),
      τ.WithinStep (unifiedWorld dep p) lookahead uMax) :
    ENNReal.ofReal (hybridPeerStarFloorLB dep.rate R_slow c uMax)
      ≤ τ.leastExpectedCost
          (sliceMeasure (staticHyperSlice (hybridPeerQuietStaticBox R_slow R_peer)))
          (unifiedWorld dep) lookahead c := by
  refine staticSlice_star_leastExpectedCost_ge_of_forall dep (by omega) lookahead c hu0 hu1
    hybridPeerSyncShift (by rw [hsend]; rfl)
    (measurableSet_hybridPeerQuietStaticBox R_slow R_peer)
    (staticHyperMeasure_hybridPeerQuietStaticBox_pos R_slow R_peer)
    ?_ τ hstar hacc hstep
  intro θ_s hθ
  set θ := staticToHyper (extractStaticHyper θ_s)
  obtain ⟨hr01, hr02, _, hs01, hs02, hsc, _⟩ := hybridPeerQuietStaticBox_envelopes hRs hRp hθ
  by_cases hm0 : (c.missed : ℝ) = 0
  · simp [hybridPeerStarFloorLB, hm0, starGaugeAsymLongRunFloor]
  have hm_pos : 0 < (c.missed : ℝ) := lt_of_le_of_ne c.missed.coe_nonneg (Ne.symm hm0)
  have hu_ne : hybridPeerSyncShift 1 ≠ 0 := by simp [hybridPeerSyncShift]
  have hI_pos : 0 < starLaplacianInfo dep θ hybridPeerSyncShift :=
    starLaplacianInfo_pos_of_ne_zero dep θ hu_ne
  unfold hybridPeerStarFloorLB starGaugeAsymLongRunFloor
  rw [ite_eq_right hm0, ite_eq_right (not_or.mpr ⟨hm0, hI_pos.ne'⟩)]
  have hx : (fun r : Fin 2 => hybridPeerSyncShift (dep.host r)) = ![1, -1] := by
    ext r; fin_cases r <;> simp [hh0, hh1, hybridPeerSyncShift]
  have hmean : meanFin (fun r : Fin 2 => hybridPeerSyncShift (dep.host r)) = 0 := by
    rw [hx]; unfold meanFin; simp [Fin.sum_univ_two]
  have hvar : varFin (fun r : Fin 2 => hybridPeerSyncShift (dep.host r)) = 1 := by
    rw [hx]; unfold varFin meanFin; simp [Fin.sum_univ_two]
  have hsc_eq : shiftCost c (fun r => hybridPeerSyncShift (dep.host r))
      = (c.sync : ℝ) + (c.tracking : ℝ) := by
    unfold shiftCost; rw [hvar, hx]; simp [Fin.sum_univ_two]
  have hsum_ssc : ∑ r : Fin 2, speakerShiftCost c (fun r' => hybridPeerSyncShift (dep.host r')) r
      ≤ 4 * ((c.sync : ℝ) + (c.tracking : ℝ)) := by
    simp only [Fin.sum_univ_two, speakerShiftCost, hh0, hh1, hybridPeerSyncShift]
    have ht : 0 ≤ (c.tracking : ℝ) := c.tracking.coe_nonneg
    have hs : 0 ≤ (c.sync : ℝ) := c.sync.coe_nonneg
    linarith
  let z01 : HostPair (Fin 3) := pairOf (0 : Fin 3) 1 (by decide)
  let z02 : HostPair (Fin 3) := pairOf (0 : Fin 3) 2 (by decide)
  have hstarPairs : starPairs dep = {z01, z02} := by
    ext z
    simp only [starPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hsend]
    rcases z with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by intro h; subst h; exact hs (Sym2.mk_isDiag_iff.mpr rfl)
      fin_cases a <;> fin_cases b <;> simp_all [z01, z02, pairOf, Sym2.eq_swap]
  have hz01_ne_z02 : z01 ≠ z02 := by decide
  have hcut_ge : (1 / 9 : ℝ) ≤ starSplitCutoffMean dep θ := by
    unfold starSplitCutoffMean
    rw [hstarPairs, Finset.prod_pair hz01_ne_z02]
    have h1 := one_third_le_splitCutoffMean1D (edgeSpread_pos θ z01) (edgeSpread_lt_one θ z01)
    have h2 := one_third_le_splitCutoffMean1D (edgeSpread_pos θ z02) (edgeSpread_lt_one θ z02)
    nlinarith
  have hedge_ub : ∀ (h : Fin 3) (hne : (0 : Fin 3) ≠ h) (h1 : h = 1 ∨ h = 2),
      R_slow ≤ edgeRtt θ (pairOf 0 h hne)
      ∧ 9 / 20 ≤ edgeSpread θ (pairOf 0 h hne)
      ∧ (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2 ≤ 1 / R_slow ^ 2 := by
    intro h hne h1
    have hor := refOrientation_pairOf (0 : Fin 3) h hne
    have hrtt_sym : ∀ i j : Fin 3, PathSample.baseRtt θ i j = PathSample.baseRtt θ j i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · unfold PathSample.baseRtt
        rw [dite_eq_right hij, dite_eq_right (Ne.symm hij)]
        have hp : pairOf i j hij = pairOf j i (Ne.symm hij) := by
          ext; simp [pairOf, Sym2.eq_swap]
        have hxp : PathSample.xiPairNet θ i j = PathSample.xiPairNet θ j i := max_comm _ _
        rw [hp, hxp]
    have hsp_sym : ∀ i j : Fin 3, PathSample.splitSpread θ i j = PathSample.splitSpread θ j i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · unfold PathSample.splitSpread
        rw [dite_eq_right hij, dite_eq_right (Ne.symm hij)]
        have hp : pairOf i j hij = pairOf j i (Ne.symm hij) := by
          ext; simp [pairOf, Sym2.eq_swap]
        have hxp : PathSample.xiPairNet θ i j = PathSample.xiPairNet θ j i := max_comm _ _
        rw [hp, hxp]
    have hr_le : R_slow ≤ edgeRtt θ (pairOf 0 h hne) := by
      unfold edgeRtt
      rcases hor with heq | heq <;> rw [heq]
      · rcases h1 with rfl | rfl <;> assumption
      · rw [hrtt_sym]; rcases h1 with rfl | rfl <;> assumption
    have hs_le : 9 / 20 ≤ edgeSpread θ (pairOf 0 h hne) := by
      unfold edgeSpread
      rcases hor with heq | heq <;> rw [heq]
      · rcases h1 with rfl | rfl <;> assumption
      · rw [hsp_sym]; rcases h1 with rfl | rfl <;> assumption
    have hsh_sq : (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2 ≤ 1 / R_slow ^ 2 := by
      unfold edgeShift
      have hnum : (hybridPeerSyncShift (refOrientation (Fin 3) (pairOf 0 h hne)).1.2
          - hybridPeerSyncShift (refOrientation (Fin 3) (pairOf 0 h hne)).1.1) ^ 2 = 1 := by
        rcases hor with heq | heq <;> rw [heq] <;>
          (rcases h1 with rfl | rfl <;> simp [hybridPeerSyncShift])
      rw [div_pow, hnum]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hRs)
        (pow_le_pow_left₀ hRs.le hr_le 2)
    exact ⟨hr_le, hs_le, hsh_sq⟩
  have he_term_ub : ∀ (h : Fin 3) (hne : (0 : Fin 3) ≠ h) (h1 : h = 1 ∨ h = 2),
      (8454 / (edgeSpread θ (pairOf 0 h hne)) ^ 2)
        * (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2
      ≤ 42000 / R_slow ^ 2 := fun h hne h1 => by
    obtain ⟨_, hs_le, hsh_sq⟩ := hedge_ub h hne h1
    have hsp_sq : (9 / 20 : ℝ) ^ 2 ≤ (edgeSpread θ (pairOf 0 h hne)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hs_le 2
    have hfac : 8454 / (edgeSpread θ (pairOf 0 h hne)) ^ 2 ≤ 42000 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsp_sq).trans (by norm_num)
    calc _ ≤ 42000 * (1 / R_slow ^ 2) :=
            mul_le_mul hfac hsh_sq (sq_nonneg _) (by norm_num)
      _ = 42000 / R_slow ^ 2 := by ring
  have hI_le : starLaplacianInfo dep θ hybridPeerSyncShift ≤ 84000 / R_slow ^ 2 + 1 / 200 := by
    unfold starLaplacianInfo
    rw [hstarPairs, Finset.sum_pair hz01_ne_z02]
    have ht1 := he_term_ub 1 (by decide) (Or.inl rfl)
    have ht2 := he_term_ub 2 (by decide) (Or.inr rfl)
    have hex2 : Real.exp (2 * maxClockLogRate) ≤ 2 := by
      have h1 : 2 * maxClockLogRate = 1 / 1000 := by unfold maxClockLogRate; norm_num
      rw [h1]
      have hneg : 1 - (1 / 1000 : ℝ) ≤ Real.exp (-(1 / 1000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
      have hmul : Real.exp (1 / 1000 : ℝ) * (999 / 1000 : ℝ) ≤ 1 := by
        calc _ ≤ Real.exp (1 / 1000 : ℝ) * Real.exp (-(1 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hhost : ∑ h : Fin 3, (Real.exp (2 * maxClockLogRate)
          / (8 * (PathSample.hostOffsetScale θ h) ^ 2)) * (hybridPeerSyncShift h) ^ 2
        ≤ 1 / 1000 := by
      simp only [Fin.sum_univ_three, hybridPeerSyncShift]
      have h1 : Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ 1) ^ 2)
          ≤ 2 / (8 * 1000 ^ 2) :=
        div_le_div₀ (by norm_num) hex2 (by norm_num)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (hsc 1) 2) (by norm_num))
      have h2 : Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ 2) ^ 2)
          ≤ 2 / (8 * 1000 ^ 2) :=
        div_le_div₀ (by norm_num) hex2 (by norm_num)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (hsc 2) 2) (by norm_num))
      norm_num at h1 h2 ⊢; linarith
    have hdev : ∑ d : Fin 2, (1 / 800 : ℝ) * (hybridPeerSyncShift (dep.host d)) ^ 2 = 1 / 400 := by
      simp only [Fin.sum_univ_two, hh0, hh1, hybridPeerSyncShift]; norm_num
    have hsum2 : 42000 / R_slow ^ 2 + 42000 / R_slow ^ 2 = 84000 / R_slow ^ 2 := by ring
    dsimp only [z01, z02]; linarith
  have hden_le : starGaugeLongRunDenom dep θ c hybridPeerSyncShift
      ≤ max (8 * (84000 / R_slow ^ 2 + 1 / 200))
          (6 * ((c.sync : ℝ) + (c.tracking : ℝ))
            / ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))) := by
    unfold starGaugeLongRunDenom
    refine max_le_max (by linarith) ?_
    have hden_pos : 0 < (c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)) := by
      have := dep.rate_pos; positivity
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have hnum_le : (1 / 9 : ℝ) * ((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
        * Real.exp (-4 * maxClockLogRate)
      ≤ starSplitCutoffMean dep θ * shiftCost c (fun r => hybridPeerSyncShift (dep.host r))
        * (1 - uMax) * Real.exp (-4 * maxClockLogRate) := by
    rw [hsc_eq]
    have hnn : 0 ≤ ((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
        * Real.exp (-4 * maxClockLogRate) := by
      have : 0 ≤ (c.sync : ℝ) + (c.tracking : ℝ) :=
        add_nonneg c.sync.coe_nonneg c.tracking.coe_nonneg
      have : 0 < 1 - uMax := sub_pos.mpr hu1
      positivity
    calc _ = (1 / 9 : ℝ) * (((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
              * Real.exp (-4 * maxClockLogRate)) := by ring
      _ ≤ starSplitCutoffMean dep θ * (((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
              * Real.exp (-4 * maxClockLogRate)) := mul_le_mul_of_nonneg_right hcut_ge hnn
      _ = _ := by ring
  exact div_le_div₀
    (by
      rw [hsc_eq]
      have := starSplitCutoffMean_pos dep θ
      have : 0 ≤ (c.sync : ℝ) + (c.tracking : ℝ) :=
        add_nonneg c.sync.coe_nonneg c.tracking.coe_nonneg
      have : 0 < 1 - uMax := sub_pos.mpr hu1
      positivity)
    hnum_le
    (mul_pos (by norm_num) (starGaugeLongRunDenom_pos dep θ c hybridPeerSyncShift hI_pos))
    (mul_le_mul_of_nonneg_left hden_le (by norm_num))

end HybridPeerQuietBox

end Unisono.Solutions.Adaptive.Unified
