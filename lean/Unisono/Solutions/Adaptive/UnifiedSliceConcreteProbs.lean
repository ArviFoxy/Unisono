/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceBoxes

/-!
# Concrete Numerical Probability and Floor Bounds on the Three Separation Static Boxes

Specializes the general probability bounds of `UnifiedSliceAggregates`, `UnifiedSliceLinkDelay`,
`UnifiedSliceDeviceBounds`, and `UnifiedSliceBoxes` to explicit closed-form rational constants:

1. **Local quiet device box (`Section 1`, `localQuietStaticBox`):**
   - `localQuiet_devOutlier_ge_55_le`: `≤ 2 / 10 ^ 11` for arbitrary random callback times.
   - `localQuiet_devCbJitter_set_gt_le`: `≤ 1 / 10 ^ 12` for `> 1 / 10 ^ 5` jitter over `131`
     blocks at arbitrary random callback times.
   - `localQuiet_devReport_median_sq_le`: `≤ 76 / 10 ^ 8` (`7.6 × 10⁻⁷ s²`) per device!
2. **2-host Wi-Fi ARQ outage box (`Section 2`, `wifiArqSepStaticBox`):**
   - `wifiArqSep_noArqOutageProbLB_ge` and `wifiArqSep_noArq_floor_numeric`:
     `NoArq` floor `≥ (c.missed * dep.rate * (1 - u)) * (3 / 10 ^ 18)`.
   - `wifiArqSep_pkt_loss_3_of_200_le`: `3`-of-`200` random-release drop/MAC loss `≤ 1 / 10 ^ 25`.
3. **3-host quiet hybrid peer box (`Section 3`, `hybridPeerQuietStaticBox 4 (1 / 10000)`):**
   - `hybridPeerQuiet_star_floor_numeric`: `Star` floor `≥ 160` for `100 ≤ dep.rate`,
     `c.sync = 10 ^ 9`, `c.missed = 10 ^ 6`, `c.tracking = 1`, `uMax = 1 / 1000`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Tame backlog)

/-! ## Local elementary exponential arithmetic helpers -/

private theorem exp_neg_le_inv_sum_cp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (-x) ≤ (∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ))⁻¹ := by
  have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
    have hmem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    have hle := Finset.single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) hmem
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle
    linarith
  rw [Real.exp_neg]
  exact inv_anti₀ hsum_pos (Real.sum_le_exp_of_nonneg hx (n + 1))

private theorem exp_neg_three_le_cp : Real.exp (-3 : ℝ) ≤ 1 / 20 := by
  have h := exp_neg_le_inv_sum_cp (x := (3 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

private theorem exp_neg_four_le_cp : Real.exp (-4 : ℝ) ≤ 1 / 50 := by
  have h := exp_neg_le_inv_sum_cp (x := (4 : ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

private theorem exp_neg_five_le_cp : Real.exp (-5 : ℝ) ≤ 1 / 148 := by
  have h := exp_neg_le_inv_sum_cp (x := (5 : ℝ)) (by norm_num) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

private theorem exp_neg_pow_le_cp {a b : ℝ} {m : ℕ} (h : Real.exp (-a) ≤ b) :
    Real.exp (-((m : ℝ) * a)) ≤ b ^ m := by
  rw [show -((m : ℝ) * a) = (m : ℕ) * (-a) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h m

private theorem sigmoid_le_of_exp_neg_ge {x c : ℝ} (hc0 : 0 < c)
    (he : (1 - c) / c ≤ Real.exp (-x)) :
    sigmoid x ≤ c := by
  unfold sigmoid
  have hden : c⁻¹ ≤ 1 + Real.exp (-x) := by
    have h1 : c⁻¹ = 1 + (1 - c) / c := by field_simp [hc0.ne']; ring
    linarith
  calc (1 + Real.exp (-x))⁻¹ ≤ (c⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hc0) hden
    _ = c := inv_inv c

/-! ## Section 1: Concrete numerical bounds on `localQuietStaticBox` -/

section LocalQuietConcreteProbs

/-- On `localQuietStaticBox`, the `condMeasure` probability of `≥ 55` outliers in any `≤ 131`
blocks with arbitrary random callback times `tOf b q ∈ [t₀, t₀ + W]` (`0 ≤ W ≤ 10`) is at most
`ENNReal.ofReal (2 / 10 ^ 11)`. -/
theorem localQuiet_devOutlier_ge_55_le (dep : Deployment Unit 1) (x : Option (Fin 1))
    {θ_s : StaticHyperSpace Unit 1} (hθ : θ_s ∈ localQuietStaticBox)
    {t₀ W : Time} (hW0 : 0 ≤ W) (hW10 : W ≤ 10)
    (S : Finset ℕ) (hS : S.card ≤ 131)
    (tOf : ℕ → DynHyperSpace Unit 1 × DynSpace Unit 1 → Time)
    (ht : ∀ q, ∀ b ∈ S, t₀ ≤ tOf b q ∧ tOf b q ≤ t₀ + W) :
    condMeasure {q : DynHyperSpace Unit 1 × DynSpace Unit 1 |
        55 ≤ (S.filter fun b => q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1)
              (PathSample.devHost dep x)
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              (PathSample.devHost dep x) (tOf b q))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b q)))).card}
      ≤ ENNReal.ofReal (2 / 10 ^ 11 : ℝ) := by
  obtain ⟨_, _, hxi, _⟩ := localQuietStaticBox_envelopes hθ dep
  let z : Fin 4 → ℝ := fun i =>
    if i.val = 0 then 4 else if i.val = 1 then 55 / 10
    else if i.val = 2 then 68 / 10 else 82 / 10
  let p_hi : Fin 4 → ℝ := fun i =>
    if i.val = 0 then 1 / 10 else if i.val = 1 then 17 / 100
    else if i.val = 2 then 25 / 100 else 33 / 100
  have hp_ge_old : ∀ i : Fin 4, (1 / 2 : ℝ) * sigmoid (-7 / 2 + (1 / 2) * z i) ≤ p_hi i := by
    intro i
    fin_cases i <;> simp only [z, p_hi, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, Nat.reduceEqDiff]
    · have hs : sigmoid (-7 / 2 + (1 / 2) * 4) ≤ 1 / 5 := by
        refine sigmoid_le_of_exp_neg_ge (by norm_num) ?_
        rw [show -(-7 / 2 + (1 / 2 : ℝ) * 4) = 3 / 2 by norm_num]
        have h := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      linarith
    · have hs : sigmoid (-7 / 2 + (1 / 2) * (55 / 10)) ≤ 34 / 100 := by
        refine sigmoid_le_of_exp_neg_ge (by norm_num) ?_
        rw [show -(-7 / 2 + (1 / 2 : ℝ) * (55 / 10)) = 3 / 4 by norm_num]
        have h := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      linarith
    · have hs : sigmoid (-7 / 2 + (1 / 2) * (68 / 10)) ≤ 1 / 2 := by
        calc sigmoid (-7 / 2 + (1 / 2 : ℝ) * (68 / 10))
            ≤ sigmoid 0 := sigmoid_strictMono.monotone (by norm_num)
          _ = 1 / 2 := by unfold sigmoid; norm_num
      linarith
    · have hs : sigmoid (-7 / 2 + (1 / 2) * (82 / 10)) ≤ 66 / 100 := by
        refine sigmoid_le_of_exp_neg_ge (by norm_num) ?_
        rw [show -(-7 / 2 + (1 / 2 : ℝ) * (82 / 10)) = -(3 / 5 : ℝ) by norm_num]
        have hpos : (0 : ℝ) < Real.exp (3 / 5) := Real.exp_pos _
        have hle : Real.exp (3 / 5 : ℝ) ≤ 19 / 10 := by
          have hsq : Real.exp (3 / 5 : ℝ) ^ 2 ≤ (19 / 10 : ℝ) ^ 2 := by
            rw [← Real.exp_natCast_mul]
            have h12 : Real.exp ((2 : ℕ) * (3 / 5 : ℝ)) = Real.exp 1 * Real.exp (1 / 5 : ℝ) := by
              rw [← Real.exp_add]; congr 1; norm_num
            have h02 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
              have hneg := Real.add_one_le_exp (-(1 / 5 : ℝ))
              have hmul : Real.exp (1 / 5 : ℝ) * (4 / 5 : ℝ) ≤ 1 := by
                calc Real.exp (1 / 5 : ℝ) * (4 / 5 : ℝ)
                    ≤ Real.exp (1 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ)) :=
                      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
                  _ = 1 := by rw [← Real.exp_add]; simp
              linarith
            rw [h12]
            have he1 := Real.exp_one_lt_d9.le
            nlinarith [Real.exp_pos (1 / 5 : ℝ)]
          nlinarith [sq_nonneg (Real.exp (3 / 5 : ℝ) - 19 / 10)]
        rw [Real.exp_neg]
        calc (1 - 66 / 100 : ℝ) / (66 / 100) ≤ (19 / 10 : ℝ)⁻¹ := by norm_num
          _ ≤ (Real.exp (3 / 5 : ℝ))⁻¹ := inv_anti₀ hpos hle
      linarith
  have hp_ge : ∀ i : Fin 4,
      (1 / 2 : ℝ) * sigmoid (-9 / 2 + (2 / 5) * θ_s ⟨.xiHostOs (PathSample.devHost dep x), rfl⟩
        + (3 / 10) * z i) ≤ p_hi i := fun i => by
    have hz_nn : 0 ≤ z i := by fin_cases i <;> simp [z] <;> norm_num
    have harg : -9 / 2 + (2 / 5) * (θ_s ⟨.xiHostOs (PathSample.devHost dep x), rfl⟩ : ℝ)
        + (3 / 10) * z i ≤ -7 / 2 + (1 / 2) * z i := by
      have : (θ_s ⟨.xiHostOs (PathSample.devHost dep x), rfl⟩ : ℝ) ≤ -48 := hxi
      linarith
    exact (mul_le_mul_of_nonneg_left (sigmoid_strictMono.monotone harg) (by norm_num)).trans
      (hp_ge_old i)
  have hmb := condMeasure_devOutlier_ge_randTime_multiband_le dep x θ_s t₀ W hW0 S
    (N := 131) (K := 55) (M := 3) hS (by norm_num) (by norm_num) tOf ht z p_hi
    (by simp [z])
    (fun j => by fin_cases j <;> simp [z] <;> norm_num)
    hp_ge
    (fun i => by fin_cases i <;> simp [p_hi] <;> norm_num)
  refine hmb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsw_tiny : staticHostSwRate θ_s (PathSample.devHost dep x) * W ≤ 1 / 10 ^ 15 := by
    have hsw48 : (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ) ≤ -48 :=
      (hθ ⟨.swHostRateG (), rfl⟩ (by simp [localQuietCoords])).2
    have hdev : PathSample.devHost dep x = () := rfl
    rw [hdev]
    unfold staticHostSwRate PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    have he48 : Real.exp ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ)) ≤ (1 / 50 : ℝ) ^ 12 := by
      calc Real.exp ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ))
          ≤ Real.exp (-((12 : ℕ) * (4 : ℝ))) := Real.exp_le_exp.mpr (by norm_num; linarith)
        _ ≤ (1 / 50 : ℝ) ^ 12 := exp_neg_pow_le_cp exp_neg_four_le_cp
    have hrate : (1 / 300 : ℝ) * Real.exp ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ))
        ≤ 1 / 10 ^ 16 := by
      have h50 : (1 / 50 : ℝ) ^ 12 ≤ 1 / 10 ^ 20 := by norm_num
      linarith
    have hpos := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 300)
      (Real.exp_pos ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ))).le
    nlinarith
  -- Tail Gaussian factors `exp(-z^2/2) / (2*z)`:
  have hg0 : Real.exp (-(4 ^ 2 / 2 : ℝ)) / (2 * 4) ≤ 1 / 20000 := by
    have h : Real.exp (-((2 : ℕ) * (4 : ℝ))) ≤ (1 / 50 : ℝ) ^ 2 :=
      exp_neg_pow_le_cp exp_neg_four_le_cp
    norm_num at h ⊢; linarith
  have hg1 : Real.exp (-((55 / 10 : ℝ) ^ 2 / 2)) / (2 * (55 / 10)) ≤ 1 / 30000000 := by
    have h1 : Real.exp (-((55 / 10 : ℝ) ^ 2 / 2)) ≤ Real.exp (-15 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    have h15 : Real.exp (-15 : ℝ) ≤ (1 / 20 : ℝ) ^ 5 := by
      have h := exp_neg_pow_le_cp (m := 5) exp_neg_three_le_cp
      rwa [show -((5 : ℕ) * (3 : ℝ)) = -15 by norm_num] at h
    norm_num at h15 ⊢; linarith
  have hg2 : Real.exp (-((68 / 10 : ℝ) ^ 2 / 2)) / (2 * (68 / 10)) ≤ 1 / 10 ^ 10 := by
    have h1 : Real.exp (-((68 / 10 : ℝ) ^ 2 / 2)) ≤ Real.exp (-23 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    have h23 : Real.exp (-23 : ℝ) ≤ Real.exp (-20 : ℝ) * Real.exp (-3 : ℝ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
    have h20 : Real.exp (-20 : ℝ) ≤ (1 / 50 : ℝ) ^ 5 := by
      have h := exp_neg_pow_le_cp (m := 5) exp_neg_four_le_cp
      rwa [show -((5 : ℕ) * (4 : ℝ)) = -20 by norm_num] at h
    have hprod : Real.exp (-23 : ℝ) ≤ (1 / 50 : ℝ) ^ 5 * (1 / 20 : ℝ) :=
      h23.trans (mul_le_mul h20 exp_neg_three_le_cp (Real.exp_pos _).le (by positivity))
    norm_num at hprod ⊢; linarith
  have hg3 : Real.exp (-((82 / 10 : ℝ) ^ 2 / 2)) / (2 * (82 / 10)) ≤ 1 / 10 ^ 14 := by
    have h1 : Real.exp (-((82 / 10 : ℝ) ^ 2 / 2)) ≤ Real.exp (-32 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    have h32 : Real.exp (-32 : ℝ) ≤ (1 / 50 : ℝ) ^ 8 := by
      have h := exp_neg_pow_le_cp (m := 8) exp_neg_four_le_cp
      rwa [show -((8 : ℕ) * (4 : ℝ)) = -32 by norm_num] at h
    norm_num at h32 ⊢; linarith
  -- Evaluate the 4 `binomChernoffUB` terms by pure `norm_num`!
  have hb0 : binomChernoffUB 131 (1 / 10) 55 ≤ 2 / 10 ^ 20 := by
    show ((131 : ℝ) * (1 / 10) / 55) ^ 55 * ((131 : ℝ) * (1 - 1 / 10) / 76) ^ 76 ≤ _; norm_num
  have hb1 : binomChernoffUB 131 (17 / 100) 55 ≤ 2 / 10 ^ 10 := by
    show ((131 : ℝ) * (17 / 100) / 55) ^ 55 * ((131 : ℝ) * (1 - 17 / 100) / 76) ^ 76 ≤ _; norm_num
  have hb2 : binomChernoffUB 131 (25 / 100) 55 ≤ 2 / 10 ^ 4 := by
    show ((131 : ℝ) * (25 / 100) / 55) ^ 55 * ((131 : ℝ) * (1 - 25 / 100) / 76) ^ 76 ≤ _; norm_num
  have hb3 : binomChernoffUB 131 (33 / 100) 55 ≤ 11 / 100 := by
    show ((131 : ℝ) * (33 / 100) / 55) ^ 55 * ((131 : ℝ) * (1 - 33 / 100) / 76) ^ 76 ≤ _; norm_num
  rw [Fin.sum_univ_three]
  simp only [z, p_hi, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_castSucc, Fin.val_succ,
    Fin.val_last, Fin.isValue, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, Nat.reduceAdd, Nat.reduceEqDiff]
  have h1 : (Real.exp (-(4 ^ 2 / 2 : ℝ)) / (2 * 4)) * binomChernoffUB 131 (17 / 100) 55
      ≤ (1 / 20000 : ℝ) * (2 / 10 ^ 10) :=
    mul_le_mul hg0 hb1 (binomChernoffUB_nonneg (by norm_num) (by norm_num)) (by norm_num)
  have h2 : (Real.exp (-((55 / 10 : ℝ) ^ 2 / 2)) / (2 * (55 / 10)))
        * binomChernoffUB 131 (25 / 100) 55
      ≤ (1 / 30000000 : ℝ) * (2 / 10 ^ 4) :=
    mul_le_mul hg1 hb2 (binomChernoffUB_nonneg (by norm_num) (by norm_num)) (by norm_num)
  have h3 : (Real.exp (-((68 / 10 : ℝ) ^ 2 / 2)) / (2 * (68 / 10)))
        * binomChernoffUB 131 (33 / 100) 55
      ≤ (1 / 10 ^ 10 : ℝ) * (11 / 100) :=
    mul_le_mul hg2 hb3 (binomChernoffUB_nonneg (by norm_num) (by norm_num)) (by norm_num)
  linarith

/-- On `localQuietStaticBox`, the `condMeasure` probability that any of `≤ 131` blocks at
arbitrary random times `tOf b q ∈ [t₀, t₀ + W]` (`0 ≤ W ≤ 10`) has callback jitter `> 1 / 10 ^ 5`
is at most `ENNReal.ofReal (1 / 10 ^ 12)`. -/
theorem localQuiet_devCbJitter_set_gt_le (dep : Deployment Unit 1) (x : Option (Fin 1))
    {θ_s : StaticHyperSpace Unit 1} (hθ : θ_s ∈ localQuietStaticBox)
    {t₀ W : Time} (hW0 : 0 ≤ W) (hW10 : W ≤ 10)
    (S : Finset ℕ) (hS : S.card ≤ 131)
    (tOf : ℕ → DynHyperSpace Unit 1 × DynSpace Unit 1 → Time)
    (ht : ∀ q, ∀ b ∈ S, t₀ ≤ tOf b q ∧ tOf b q ≤ t₀ + W) :
    condMeasure {q : DynHyperSpace Unit 1 × DynSpace Unit 1 |
        ∃ b ∈ S, (1 / 10 ^ 5 : ℝ) < PathSample.devCbJitter (extractHyper (assembleRaw θ_s q).1)
          (extractDyn q.2) dep x b (tOf b q)}
      ≤ ENNReal.ofReal (1 / 10 ^ 12 : ℝ) := by
  obtain ⟨_, _, hxi, _⟩ := localQuietStaticBox_envelopes hθ dep
  have hcb := condMeasure_devCbJitter_set_randTime_gt_le dep x θ_s t₀ W hW0 S tOf ht
    (xi_hi := -48) (z₀ := 8) (a := 1 / 10 ^ 5) (by exact hxi) (by norm_num) (by norm_num)
  refine hcb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsw_tiny : staticHostSwRate θ_s (PathSample.devHost dep x) * W ≤ 1 / 10 ^ 15 := by
    have hsw48 : (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ) ≤ -48 :=
      (hθ ⟨.swHostRateG (), rfl⟩ (by simp [localQuietCoords])).2
    have hdev : PathSample.devHost dep x = () := rfl
    rw [hdev]
    unfold staticHostSwRate PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    have he48 : Real.exp ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ)) ≤ (1 / 50 : ℝ) ^ 12 := by
      calc Real.exp ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ))
          ≤ Real.exp (-((12 : ℕ) * (4 : ℝ))) := Real.exp_le_exp.mpr (by norm_num; linarith)
        _ ≤ (1 / 50 : ℝ) ^ 12 := exp_neg_pow_le_cp exp_neg_four_le_cp
    have hrate : (1 / 300 : ℝ) * Real.exp ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ))
        ≤ 1 / 10 ^ 16 := by
      have h50 : (1 / 50 : ℝ) ^ 12 ≤ 1 / 10 ^ 20 := by norm_num
      linarith
    have hpos := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 300)
      (Real.exp_pos ((1 : ℝ) * (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ))).le
    nlinarith
  have hz8 : Real.exp (-(8 ^ 2 / 2 : ℝ)) ≤ 1 / 10 ^ 13 := by
    have h32 : Real.exp (-32 : ℝ) ≤ (1 / 50 : ℝ) ^ 8 := by
      have h := exp_neg_pow_le_cp (m := 8) exp_neg_four_le_cp
      rwa [show -((8 : ℕ) * (4 : ℝ)) = -32 by norm_num] at h
    norm_num at h32 ⊢; linarith
  have hS_le : (3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * (-48) + (2 / 5 : ℝ) * 8)
      ≤ 1 / 10 ^ 11 := by
    have he20 : Real.exp ((1 / 2 : ℝ) * (-48) + (2 / 5 : ℝ) * 8) ≤ (1 / 50 : ℝ) ^ 5 := by
      calc Real.exp ((1 / 2 : ℝ) * (-48) + (2 / 5 : ℝ) * 8)
          ≤ Real.exp (-((5 : ℕ) * (4 : ℝ))) := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ (1 / 50 : ℝ) ^ 5 := exp_neg_pow_le_cp exp_neg_four_le_cp
    norm_num at he20 ⊢; linarith
  have hS_pos : 0 < (3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * (-48) + (2 / 5 : ℝ) * 8) := by
    positivity
  have hdiv : (10 ^ 6 : ℝ) ≤ (1 / 10 ^ 5 : ℝ)
      / ((3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * (-48) + (2 / 5 : ℝ) * 8)) := by
    rw [le_div_iff₀ hS_pos]; linarith
  have hexp_cb : Real.exp (-((1 / 10 ^ 5 : ℝ)
      / ((3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * (-48) + (2 / 5 : ℝ) * 8)))) ≤ 1 / 10 ^ 16 := by
    calc Real.exp (-((1 / 10 ^ 5 : ℝ)
            / ((3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * (-48) + (2 / 5 : ℝ) * 8))))
        ≤ Real.exp (-((10 : ℕ) * (4 : ℝ))) := Real.exp_le_exp.mpr (by norm_num; linarith)
      _ ≤ (1 / 50 : ℝ) ^ 10 := exp_neg_pow_le_cp exp_neg_four_le_cp
      _ ≤ 1 / 10 ^ 16 := by norm_num
  have hcard : (S.card : ℝ) ≤ 131 := Nat.cast_le.mpr hS
  have hmul : (S.card : ℝ) * Real.exp (-((1 / 10 ^ 5 : ℝ)
      / ((3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * (-48) + (2 / 5 : ℝ) * 8))))
      ≤ 131 * (1 / 10 ^ 16 : ℝ) :=
    mul_le_mul hcard hexp_cb (Real.exp_pos _).le (by norm_num)
  linarith

/-- On `localQuietStaticBox`, the random-time median-of-131 device timestamp L2 bound evaluates to
`≤ ENNReal.ofReal (76 / 10 ^ 8)` (`7.6 × 10⁻⁷ s²`) per device! -/
theorem localQuiet_devReport_median_sq_le (dep : Deployment Unit 1) (x : Option (Fin 1))
    {θ_s : StaticHyperSpace Unit 1} (hθ : θ_s ∈ localQuietStaticBox)
    (S : Finset ℕ) (hS : S.card ≤ 131)
    (tOf qOf : ℕ → DynHyperSpace Unit 1 × DynSpace Unit 1 → Time)
    (ht_m : ∀ b ∈ S, Measurable (tOf b))
    (ht_indep : ∀ b ∈ S, ∀ q₁ q₂ : DynHyperSpace Unit 1 × DynSpace Unit 1,
      (∀ c : DynHyperCoord Unit 1, ¬ isDevGpHyperCoord x c → q₁.1 c = q₂.1 c) →
      (∀ d : DynCoord Unit 1, d ≠ .devReportGP x → q₁.2 d = q₂.2 d) →
      tOf b q₁ = tOf b q₂)
    (M : DynHyperSpace Unit 1 × DynSpace Unit 1 → ℝ)
    (hM_lo : ∀ q, 66 ≤ (S.filter fun b =>
      PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b q) (qOf b q) ≤ M q).card)
    (hM_hi : ∀ q, 66 ≤ (S.filter fun b =>
      M q ≤ PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b q) (qOf b q)).card) :
    let h := PathSample.devHost dep x
    let G : Set (DynHyperSpace Unit 1 × DynSpace Unit 1) :=
      {q | (S.filter fun b => q.2 (.devOutU x b) <
              (1 / 2) * sigmoid ((-5 + (2 / 5)
                  * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
                + (3 / 10) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
                  h (tOf b q))))
                + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
                  x 2 (tOf b q)))).card ≤ 54
          ∧ (∀ b ∈ S,
              backlog (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h)
                (qOf b q) = 0)
          ∧ (∀ b ∈ S,
              backlog (PathSample.devBiasEp (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
                dep x) (tOf b q) = 0)}
    ∫⁻ q, G.indicator (fun q => ENNReal.ofReal (M q ^ 2)) q ∂condMeasure
      ≤ ENNReal.ofReal (76 / 10 ^ 8 : ℝ) := by
  obtain ⟨hq, _, _, _⟩ := localQuietStaticBox_envelopes hθ dep
  have h1 := condMeasure_devReport_median_sq_le_randTime dep x θ_s S hS tOf qOf ht_m ht_indep M
    hM_lo hM_hi
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hq0 : 0 ≤ PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ_s ⟨.devQuantStepG x, rfl⟩) :=
    (PathSample.logNorm_pos _ _ _).le
  have hq_sq : (PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
        (θ_s ⟨.devQuantStepG x, rfl⟩) / 2) ^ 2 ≤ (1 / 10 ^ 5 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [hq x]) 2
  nlinarith

end LocalQuietConcreteProbs

/-! ## Section 2: Concrete numerical bounds on `wifiArqSepStaticBox` (`NoArq`) -/

section WifiArqSepConcreteProbs

/-- Concrete numerical evaluation of `noArqOutageProbLB (-171 / 20) (-169 / 20) (1 / 1000)`
at `h = 1 / 1000`: `≥ 2 / 10 ^ 16`! -/
theorem wifiArqSep_noArqOutageProbLB_ge :
    (2 / 10 ^ 16 : ℝ) ≤ noArqOutageProbLB (-171 / 20) (-169 / 20) (1 / 1000) (1 / 1000) := by
  unfold noArqOutageProbLB
  have hcast : ((1 / 1000 : ℚ) : ℝ) = (1 / 1000 : ℝ) := by norm_num
  rw [hcast]
  have he_m1 : (3678 / 10000 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg]
    calc (3678 / 10000 : ℝ) ≤ (27183 / 10000 : ℝ)⁻¹ := by norm_num
      _ ≤ (Real.exp 1)⁻¹ :=
        inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hmu1_lo : (65 / 10 ^ 5 : ℝ)
      ≤ (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-171 / 20) - 2 / 5) := by
    have he382 : (217 / 10000 : ℝ) ≤ Real.exp (-191 / 50 : ℝ) := by
      have h4 : (3678 / 10000 : ℝ) ^ 4 ≤ Real.exp (-4 : ℝ) := by
        rw [show (-4 : ℝ) = (4 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by norm_num) he_m1 4
      have h018 : (1197 / 1000 : ℝ) ≤ Real.exp (9 / 50 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (x := (9 / 50 : ℝ)) (by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      rw [show (-191 / 50 : ℝ) = -4 + 9 / 50 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (-4 : ℝ), Real.exp_pos (9 / 50 : ℝ)]
    rw [show (2 / 5 : ℝ) * (-171 / 20) - 2 / 5 = -191 / 50 by norm_num]
    linarith
  have hmu_hi : (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
      + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5) ≤ 13 / 1000 := by
    have he298 : Real.exp (-149 / 50 : ℝ) ≤ 51 / 1000 := by
      have h := exp_neg_le_inv_sum_cp (x := (149 / 50 : ℝ)) (by norm_num) 8
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    rw [show (2 / 5 : ℝ) * (-169 / 20) + 2 / 5 = -149 / 50 by norm_num]
    linarith
  have hw_lo : (98 / 100 : ℝ) ≤ sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20)) := by
    unfold sigmoid
    have he4 : Real.exp (-(3 / 2 - (1 / 3 : ℝ) * (-169 / 20))) ≤ 1 / 50 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans exp_neg_four_le_cp
    rw [show (98 / 100 : ℝ) = (100 / 98 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (by linarith)
  have hload_lo : (11 / 10 ^ 13 : ℝ)
      ≤ (1 / 4 : ℝ) * (Real.exp (-9 + 2 * (-171 / 20))
          / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) + Real.exp (-9 + 2 * (-171 / 20)))) := by
    have he261 : (45 / 10 ^ 13 : ℝ) ≤ Real.exp (-261 / 10 : ℝ) := by
      have h26 : (3678 / 10000 : ℝ) ^ 26 ≤ Real.exp (-26 : ℝ) := by
        rw [show (-26 : ℝ) = (26 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by norm_num) he_m1 26
      have h01 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10 : ℝ) := by
        linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
      rw [show (-261 / 10 : ℝ) = -26 + (-1 / 10) by norm_num, Real.exp_add]
      have h26n : (5 / 10 ^ 12 : ℝ) ≤ (3678 / 10000 : ℝ) ^ 26 := by norm_num
      nlinarith [Real.exp_pos (-26 : ℝ), Real.exp_pos (-1 / 10 : ℝ)]
    have hden_le : 1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20))
        + Real.exp (-9 + 2 * (-171 / 20)) ≤ 101 / 100 := by
      have ha0 : Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) ≤ 1 / 1000 := by
        calc Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20))
            ≤ Real.exp (-((2 : ℕ) * (4 : ℝ))) := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ (1 / 50 : ℝ) ^ 2 := exp_neg_pow_le_cp exp_neg_four_le_cp
          _ ≤ 1 / 1000 := by norm_num
      have ha1 : Real.exp (-9 + 2 * (-171 / 20)) ≤ 1 / 1000 := by
        calc Real.exp (-9 + 2 * (-171 / 20))
            ≤ Real.exp (-((2 : ℕ) * (4 : ℝ))) := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ (1 / 50 : ℝ) ^ 2 := exp_neg_pow_le_cp exp_neg_four_le_cp
          _ ≤ 1 / 1000 := by norm_num
      linarith
    rw [show (-9 + 2 * (-171 / 20 : ℝ)) = -261 / 10 by norm_num] at hden_le ⊢
    have hdiv : (45 / 10 ^ 13 : ℝ) / (101 / 100 : ℝ)
        ≤ Real.exp (-261 / 10 : ℝ)
          / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) + Real.exp (-261 / 10 : ℝ)) :=
      div_le_div₀ (by positivity) he261 (by positivity) hden_le
    linarith
  have hlam_lo : (82 / 10 ^ 15 : ℝ)
      ≤ sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20))
        * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (-171 / 20))
            / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) + Real.exp (-9 + 2 * (-171 / 20)))))
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
            + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5))
        * (1 / 1000 : ℝ) := by
    have hnum : (98 / 100 : ℝ) * (11 / 10 ^ 13 : ℝ)
        ≤ sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20))
          * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (-171 / 20))
              / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20))
                + Real.exp (-9 + 2 * (-171 / 20))))) :=
      mul_le_mul hw_lo hload_lo (by positivity) (sigmoid_pos _).le
    have hdiv : ((98 / 100 : ℝ) * (11 / 10 ^ 13 : ℝ)) / (13 / 1000 : ℝ)
        ≤ _ / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
            + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hmu_hi
    linarith
  have hlam_hi : sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20))
        * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (-171 / 20))
            / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) + Real.exp (-9 + 2 * (-171 / 20)))))
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
            + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5))
        * (1 / 1000 : ℝ) ≤ 1 / 100 := by
    have hmu_lo : (65 / 10 ^ 5 : ℝ)
        ≤ (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
          + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5) := by
      have he : Real.exp ((2 / 5 : ℝ) * (-171 / 20) - 2 / 5)
          ≤ Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5) := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_pos ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)]
    have ha1_le : Real.exp (-9 + 2 * (-171 / 20)) ≤ 1 / 1000 := by
      calc Real.exp (-9 + 2 * (-171 / 20))
          ≤ Real.exp (-((2 : ℕ) * (4 : ℝ))) := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ (1 / 50 : ℝ) ^ 2 := exp_neg_pow_le_cp exp_neg_four_le_cp
        _ ≤ 1 / 1000 := by norm_num
    have hfrac_le : Real.exp (-9 + 2 * (-171 / 20))
        / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) + Real.exp (-9 + 2 * (-171 / 20)))
        ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Real.exp_pos (-4 + (7 / 5 : ℝ) * (-169 / 20)),
        Real.exp_pos (-9 + 2 * (-171 / 20))]
    have hw_le : sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20)) ≤ 1 := (sigmoid_lt_one _).le
    have hnum_le : sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20))
        * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (-171 / 20))
          / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) + Real.exp (-9 + 2 * (-171 / 20)))))
        ≤ 1 / 4000 := by
      nlinarith [sigmoid_pos (3 / 2 - (1 / 3 : ℝ) * (-169 / 20)),
        div_nonneg (Real.exp_pos (-9 + 2 * (-171 / 20))).le
          (show 0 ≤ 1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20))
            + Real.exp (-9 + 2 * (-171 / 20)) by positivity)]
    have hdiv_le : _ / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
          + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5))
        ≤ (1 / 4000 : ℝ) / (65 / 10 ^ 5 : ℝ) :=
      div_le_div₀ (by norm_num) hnum_le (by norm_num) hmu_lo
    linarith
  have hexp_lam : (99 / 100 : ℝ) ≤ Real.exp (-(
      sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20))
        * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (-171 / 20))
            / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) + Real.exp (-9 + 2 * (-171 / 20)))))
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
            + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5))
        * (1 / 1000 : ℝ))) := by
    linarith [Real.add_one_le_exp (-(
      sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20))
        * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (-171 / 20))
            / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) + Real.exp (-9 + 2 * (-171 / 20)))))
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
            + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5))
        * (1 / 1000 : ℝ)))]
  have hthr : (45 / 1000 : ℝ) ≤ Real.exp (-(((1 / 1000 : ℝ) + 1 / 1000)
      / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-171 / 20) - 2 / 5)))) := by
    have hfrac : ((1 / 1000 : ℝ) + 1 / 1000)
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-171 / 20) - 2 / 5)) ≤ 308 / 100 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have he308 : (45 / 1000 : ℝ) ≤ Real.exp (-(308 / 100 : ℝ)) := by
      have h3 : (3678 / 10000 : ℝ) ^ 3 ≤ Real.exp (-3 : ℝ) := by
        rw [show (-3 : ℝ) = (3 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by norm_num) he_m1 3
      have h08 : (92 / 100 : ℝ) ≤ Real.exp (-8 / 100 : ℝ) := by
        linarith [Real.add_one_le_exp (-(8 / 100 : ℝ))]
      rw [show -(308 / 100 : ℝ) = -3 + (-8 / 100) by norm_num, Real.exp_add]
      have h3n : (497 / 10000 : ℝ) ≤ (3678 / 10000 : ℝ) ^ 3 := by norm_num
      nlinarith [Real.exp_pos (-3 : ℝ), Real.exp_pos (-8 / 100 : ℝ)]
    exact he308.trans (Real.exp_le_exp.mpr (neg_le_neg hfrac))
  dsimp only
  have hsplit : Real.exp (-(
      sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20))
        * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (-171 / 20))
            / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20)) + Real.exp (-9 + 2 * (-171 / 20)))))
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
            + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5))
        * (1 / 1000 : ℝ))
      - ((1 / 1000 : ℝ) + 1 / 1000)
          / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-171 / 20) - 2 / 5)))
      = Real.exp (-(
          sigmoid (3 / 2 - (1 / 3 : ℝ) * (-169 / 20))
            * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (-171 / 20))
                / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (-169 / 20))
                  + Real.exp (-9 + 2 * (-171 / 20)))))
            / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5)
                + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-169 / 20) + 2 / 5))
            * (1 / 1000 : ℝ)))
        * Real.exp (-(((1 / 1000 : ℝ) + 1 / 1000)
            / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (-171 / 20) - 2 / 5)))) := by
    rw [sub_eq_add_neg, Real.exp_add]
  rw [hsplit, ← mul_assoc]
  have h1 := mul_le_mul hlam_lo hexp_lam (by norm_num) (by linarith)
  have h2 := mul_le_mul h1 hthr (by norm_num) (by positivity)
  linarith

/-- **Explicit numeric `NoArq` floor on `wifiArqSepStaticBox`:**
`ENNReal.ofReal ((c.missed : ℝ) * dep.rate * (1 - u) * (3 / 10 ^ 18)) ≤ τ.leastExpectedCost ...`!
-/
theorem wifiArqSep_noArq_floor_numeric (dep : Deployment (Fin 2) 1)
    (hsend : dep.sender = 0) (hh0 : dep.host 0 = 1)
    {Msg : Type} (τ : CodedSolution (Fin 2) 1 Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice wifiArqSepStaticBox),
      τ.WithinStep (unifiedWorld dep p) lookahead u) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * (1 - u) * (3 / 10 ^ 18 : ℝ))
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice wifiArqSepStaticBox))
          (unifiedWorld dep) lookahead c := by
  refine le_trans ?_
    (wifiArqSep_noArq_leastExpectedCost_ge dep hsend hh0 τ lookahead c hu0 hu1 hho hstep)
  rw [← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul c.missed.coe_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg c.missed.coe_nonneg (by
      have := dep.rate_pos; have : 0 < 1 - u := sub_pos.mpr hu1; positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : (999 / 1000 : ℝ) ≤ Real.exp (-maxClockLogRate) := by
    unfold maxClockLogRate; linarith [Real.add_one_le_exp (-(5 / 10000 : ℝ))]
  have h1 : (3 / 10 ^ 18 : ℝ) ≤ (1 / 64 : ℝ) * (999 / 1000 : ℝ) * (2 / 10 ^ 16 : ℝ) := by norm_num
  have h2 : (1 / 64 : ℝ) * (1 - u) * (999 / 1000 : ℝ) * dep.rate * (2 / 10 ^ 16 : ℝ)
      ≤ (1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
        * noArqOutageProbLB (-171 / 20) (-169 / 20) (1 / 1000) (1 / 1000) := by
    have hnn1 : 0 ≤ (1 / 64 : ℝ) * (1 - u) * dep.rate := by
      have := dep.rate_pos; have : 0 < 1 - u := sub_pos.mpr hu1; positivity
    have hA : (1 / 64 : ℝ) * (1 - u) * (999 / 1000 : ℝ) * dep.rate
        ≤ (1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate := by
      nlinarith
    exact mul_le_mul hA wifiArqSep_noArqOutageProbLB_ge (by positivity) (by
      have := dep.rate_pos; have : 0 < 1 - u := sub_pos.mpr hu1; positivity)
  have hm_nn : 0 ≤ (c.missed : ℝ) := c.missed.coe_nonneg
  have h3 : (c.missed : ℝ) * dep.rate * (1 - u) * (3 / 10 ^ 18 : ℝ)
      ≤ (c.missed : ℝ) * ((1 / 64 : ℝ) * (1 - u) * (999 / 1000 : ℝ) * dep.rate
        * (2 / 10 ^ 16 : ℝ)) := by
    have hnn : 0 ≤ (c.missed : ℝ) * dep.rate * (1 - u) := by
      have := dep.rate_pos; have : 0 < 1 - u := sub_pos.mpr hu1; positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hnn
    linarith
  have h4 := mul_le_mul_of_nonneg_left h2 hm_nn
  linarith

/-- On `wifiArqSepStaticBox`, the `condMeasure` probability of `≥ 3` random-release drops or MAC
exhaustions out of `≤ 200` packets in `[t₀, t₀ + 12]` is at most `ENNReal.ofReal (1 / 10 ^ 25)`! -/
theorem wifiArqSep_pkt_loss_3_of_200_le {θ_s : StaticHyperSpace (Fin 2) 1}
    (hθ : θ_s ∈ wifiArqSepStaticBox) (t₀ : Time) (S : Finset ℕ) (hS : S.card ≤ 200)
    (relOf ctOf : ℕ → DynHyperSpace (Fin 2) 1 × DynSpace (Fin 2) 1 → Time) :
    condMeasure {q : DynHyperSpace (Fin 2) 1 × DynSpace (Fin 2) 1 |
        3 ≤ (S.filter fun pkt =>
          relOf pkt q ∈ Set.Icc t₀ (t₀ + 12)
          ∧ (q.2 (.pktDropU 0 1 pkt)
              < PathSample.dropProbAt (extractHyper (assembleRaw θ_s q).1) 0 1 (relOf pkt q)
            ∨ q.2 (.pktMacU 0 1 pkt)
              < PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) 0 1
                  (relOf pkt q) (ctOf pkt q) 0 0 ^ 5)).card}
      ≤ ENNReal.ofReal (1 / 10 ^ 25 : ℝ) := by
  obtain ⟨_, hwn_hi, hsw, _⟩ := wifiArqSepStaticBox_envelopes hθ
  have hpl := condMeasure_pkt_loss_k_of_n_randRel_le (i := (0 : Fin 2)) (j := 1) θ_s t₀ 12
    (by norm_num) S 3 relOf ctOf (wn_hi := -169 / 20) (z₂₆ := 11) (z₂₈ := 11)
    hwn_hi (by norm_num) (by norm_num)
  refine hpl.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsw12 : staticLinkSwRate θ_s 0 1 * 12 ≤ 12 / 10 ^ 52 := by linarith
  have hz11 : Real.exp (-(11 ^ 2 / 2 : ℝ)) ≤ 1 / 10 ^ 25 / 10 := by
    calc Real.exp (-(11 ^ 2 / 2 : ℝ))
        ≤ Real.exp (-((12 : ℕ) * (5 : ℝ))) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ (1 / 148 : ℝ) ^ 12 := exp_neg_pow_le_cp exp_neg_five_le_cp
      _ ≤ 1 / 10 ^ 25 / 10 := by norm_num
  have hpD : Real.exp (-23 / 2 + 3 * (-169 / 20) + (4 / 5 : ℝ) * 11) ≤ 1 / 10 ^ 11 := by
    calc Real.exp (-23 / 2 + 3 * (-169 / 20) + (4 / 5 : ℝ) * 11)
        ≤ Real.exp (-((7 : ℕ) * (4 : ℝ))) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ (1 / 50 : ℝ) ^ 7 := exp_neg_pow_le_cp exp_neg_four_le_cp
      _ ≤ 1 / 10 ^ 11 := by norm_num
  have hpM : ((3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * (-169 / 20) + (1 / 2 : ℝ) * 11)) ^ 5
      ≤ 1 / 10 ^ 25 := by
    have hbase : (3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * (-169 / 20) + (1 / 2 : ℝ) * 11)
        ≤ 1 / 10 ^ 5 := by
      have he : Real.exp (-71 / 30 + 2 * (-169 / 20) + (1 / 2 : ℝ) * 11) ≤ (1 / 50 : ℝ) ^ 3 := by
        calc Real.exp (-71 / 30 + 2 * (-169 / 20) + (1 / 2 : ℝ) * 11)
            ≤ Real.exp (-((3 : ℕ) * (4 : ℝ))) := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ (1 / 50 : ℝ) ^ 3 := exp_neg_pow_le_cp exp_neg_four_le_cp
      norm_num at he ⊢; linarith
    calc _ ≤ (1 / 10 ^ 5 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hbase 5
      _ = 1 / 10 ^ 25 := by norm_num
  have hch : (S.card.choose 3 : ℝ) ≤ ((200 : ℕ).choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 3 hS
  have h200 : ((200 : ℕ).choose 3 : ℝ) ≤ 2 * 10 ^ 6 := by
    have h3 := Nat.choose_succ_right_eq 200 2
    have h2 := Nat.choose_succ_right_eq 200 1
    have h1 : (200 : ℕ).choose 1 = 200 := Nat.choose_one_right 200
    norm_num at h2 h3
    have hval : (200 : ℕ).choose 3 = 1313400 := by omega
    rw [hval]; norm_num
  have hpow3 : (Real.exp (-23 / 2 + 3 * (-169 / 20) + (4 / 5 : ℝ) * 11)
      + ((3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * (-169 / 20) + (1 / 2 : ℝ) * 11)) ^ 5) ^ 3
      ≤ (2 / 10 ^ 11 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hterm : (S.card.choose 3 : ℝ)
        * (Real.exp (-23 / 2 + 3 * (-169 / 20) + (4 / 5 : ℝ) * 11)
          + ((3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * (-169 / 20) + (1 / 2 : ℝ) * 11)) ^ 5) ^ 3
      ≤ (2 * 10 ^ 6 : ℝ) * (2 / 10 ^ 11 : ℝ) ^ 3 :=
    mul_le_mul (hch.trans h200) hpow3 (by positivity) (by norm_num)
  norm_num at hterm ⊢
  linarith

end WifiArqSepConcreteProbs

/-! ## Section 3: Concrete numeric `Star` floor on `hybridPeerQuietStaticBox 4 (1 / 10000)` -/

section HybridPeerQuietConcreteProbs

/-- **Explicit numeric `Star` floor on `hybridPeerQuietStaticBox 4 (1 / 10000)`:**
for EVERY 3-host deployment (`sender = 0, host 0 = 1, host 1 = 2`, `100 ≤ dep.rate`) and
all-6-nonzero weights with `c.sync = 10 ^ 9`, `c.missed = 10 ^ 6`, `c.tracking = 1`,
EVERY `Star` coded solution `τ` incurs at least `ENNReal.ofReal 160`! -/
theorem hybridPeerQuiet_star_floor_numeric {Msg : Type} (dep : Deployment (Fin 3) 2)
    (hsend : dep.sender = 0) (hh0 : dep.host 0 = 1) (hh1 : dep.host 1 = 2)
    (hr100 : (100 : ℝ) ≤ dep.rate)
    (lookahead : ℕ+) (c : Weights)
    (hsync : (c.sync : ℝ) = 10 ^ 9) (hmiss : (c.missed : ℝ) = 10 ^ 6)
    (htrk : (c.tracking : ℝ) = 1)
    (τ : CodedSolution (Fin 3) 2 Msg) (hstar : τ.IsStar dep.sender)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace (Fin 3) 2 → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths (Fin 3) 2) (ω : DynPaths (Fin 3) 2) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice (hybridPeerQuietStaticBox 4 (1 / 10000))),
      τ.WithinStep (unifiedWorld dep p) lookahead (1 / 1000)) :
    ENNReal.ofReal (160 : ℝ)
      ≤ τ.leastExpectedCost
          (sliceMeasure (staticHyperSlice (hybridPeerQuietStaticBox 4 (1 / 10000))))
          (unifiedWorld dep) lookahead c := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (hybridPeerQuiet_star_leastExpectedCost_ge dep hsend hh0 hh1
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 10000)
      lookahead c (by norm_num) (by norm_num) τ hstar hacc hstep)
  unfold hybridPeerStarFloorLB
  rw [ite_eq_right (by rw [hmiss]; norm_num), hsync, hmiss, htrk]
  have hexp4 : (998 / 1000 : ℝ) ≤ Real.exp (-4 * maxClockLogRate) := by
    unfold maxClockLogRate; linarith [Real.add_one_le_exp (-4 * (5 / 10000 : ℝ))]
  have hexp1 : (999 / 1000 : ℝ) ≤ Real.exp (-maxClockLogRate) := by
    unfold maxClockLogRate; linarith [Real.add_one_le_exp (-(5 / 10000 : ℝ))]
  have hden2 : 6 * ((10 ^ 9 : ℝ) + 1) / (10 ^ 6 * (dep.rate * Real.exp (-maxClockLogRate)))
      ≤ 8 * (84000 / 4 ^ 2 + 5) := by
    have hprod : (999 / 10 : ℝ) ≤ dep.rate * Real.exp (-maxClockLogRate) := by
      have := mul_le_mul hr100 hexp1 (by norm_num) (by linarith)
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [max_eq_left hden2, le_div_iff₀ (by norm_num)]
  nlinarith

end HybridPeerQuietConcreteProbs

end Unisono.Solutions.Adaptive.Unified
