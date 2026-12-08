/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceBoxes
public import Unisono.Solutions.Adaptive.UnifiedSliceRegimeSwitch
public import Unisono.Solutions.Adaptive.UnifiedSliceRegimeCox

/-!
# Realistic `O(1σ–2.5σ)` Positive-Mass Regime Slices and Concrete Numerical Bounds

Replaces the extreme-tail (`-50σ` / `-122σ`) static boxes of `UnifiedSliceBoxes` with physically
realistic `O(1σ–2.5σ)` positive-mass regime slices on `UnifiedWorld`, where every switching rate
stays in the median `[-1, 1]` (`0σ`, `lamSw ∈ [1/815, 1/110] s⁻¹`) band and every physical
hyperparameter lies within `±2.5σ` of the hyperprior median:

1. **`realisticLocalBox` (`H = Unit, R = 1`, all coords in `[-2, 1]`, `TargetBaseIndependent`):**
   RT wired host (`xiHostOs ∈ [-2, -1]`), median USB quantization (`devQuantStepG ∈ [-1, 1]`,
   `qStep ≤ 0.85 ms`), median switching (`swHostRateG ∈ [-1, 1]`), and median crystal wander.
2. **`realisticWifiBox` (`H = Fin 2, R = 1`, all coords in `[-1, 3/2]`):**
   Home Wi-Fi (`xiPairNet ∈ [1/2, 3/2]`, median switching `swLinkRateG ∈ [-1, 1]`), proving:
   - `realisticWifi_noArqOutageProbLB_ge`: `15 / 10 ^ 9 ≤ noArqOutageProbLB ...`
     (nearly 9 orders of magnitude larger than the `-8.5σ` box!),
   - `realisticWifi_noArq_floor_numeric`: EVERY `UnifiedHandoverOnly` (`NoArq`) solution pays at
     least `ENNReal.ofReal ((c.missed : ℝ) * dep.rate * (1 - u) * (23 / 10 ^ 11))` on
     `sliceMeasure (staticHyperSlice realisticWifiBox)`.
3. **`realisticHybridBox` (`H = Fin 3, R = 2`, all coords in `[-5/2, 5/2]`):**
   Sender `0` on congested Wi-Fi/WAN (`xiHostNet 0 ∈ [2, 5/2]`, `baseRtt 0 1, 0 2 ≥ 28 ms`,
   `splitSpread 0 1, 0 2 ≥ 3/4`) with two speakers `1, 2` on wired gigabit LAN
   (`xiHostNet 1, 2 ∈ [-5/2, -2]`, `baseRtt 1 2 ≤ 1 / 10000` (`0.1 ms`)), median switching
   (`swHostRateG, swLinkRateG ∈ [-1, 1]`), proved in `realisticHybridBox_envelopes`.
4. **Outside-median quantization L2 helper (`Section 4`):**
   `sq_le_two_mul_excess_sq_add_two_mul_sq` and `sq_le_two_mul_sq_add_two_mul_sq_of_abs_le`,
   enabling clean `2 * nonQuantMSE + 2 * (qStep / 2) ^ 2` error bounds with USB quantization.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (pairOf refOrientation refOrientation_pairOf)

variable {H : Type} {R : ℕ}

/-! ## Elementary rational exponential bounds -/

section ExpHelpers

private theorem exp_neg_le_inv_sum_rs {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (-x) ≤ (∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ))⁻¹ := by
  have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
    have hmem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    have hle := Finset.single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) hmem
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle; linarith
  rw [Real.exp_neg]
  exact inv_anti₀ hsum_pos (Real.sum_le_exp_of_nonneg hx (n + 1))

private theorem exp_one_le_rs : Real.exp 1 ≤ 272 / 100 :=
  Real.exp_one_lt_d9.le.trans (by norm_num)

private theorem exp_neg_one_ge_rs : (3678 / 10000 : ℝ) ≤ Real.exp (-1 : ℝ) := by
  rw [Real.exp_neg]
  calc (3678 / 10000 : ℝ) ≤ (27183 / 10000 : ℝ)⁻¹ := by norm_num
    _ ≤ (Real.exp 1)⁻¹ :=
      inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))

private theorem exp_half_le_rs : Real.exp (1 / 2 : ℝ) ≤ 17 / 10 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (17 / 10 : ℝ) ^ 2 := by
    rw [← Real.exp_natCast_mul]; norm_num; exact exp_one_le_rs.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private theorem exp_neg_half_le_rs : Real.exp (-(1 / 2 : ℝ)) ≤ 61 / 100 := by
  have h := exp_neg_le_inv_sum_rs (x := (1 / 2 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

private theorem exp_one_ge_rs : (271 / 100 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

private theorem exp_le_inv_exp_neg_rs {x y : ℝ} (hpos : 0 < y) (h : y ≤ Real.exp (-x)) :
    Real.exp x ≤ y⁻¹ := by
  rw [show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv]]
  exact inv_anti₀ hpos h

end ExpHelpers

/-! ## Section 1: `realisticLocalBox` (`H = Unit, R = 1`, all coords in `[-2, 1]`) -/

section RealisticLocalBox

open scoped Classical in
/-- Finite coordinate set constrained by `realisticLocalBox`. -/
def realisticLocalCoords : Finset (StaticHyperCoord Unit 1) :=
  { ⟨.devQuantStepG none, rfl⟩, ⟨.devQuantStepG (some 0), rfl⟩,
    ⟨.swHostRateG (), rfl⟩, ⟨.xiHostOs (), rfl⟩,
    ⟨.hostWanderAmpG () 0, rfl⟩, ⟨.hostWanderAmpG () 1, rfl⟩,
    ⟨.hostWanderTimeG () 0, rfl⟩, ⟨.hostWanderTimeG () 1, rfl⟩,
    ⟨.devWanderAmpG none 0, rfl⟩, ⟨.devWanderAmpG none 1, rfl⟩,
    ⟨.devWanderAmpG (some 0) 0, rfl⟩, ⟨.devWanderAmpG (some 0) 1, rfl⟩,
    ⟨.devWanderTimeG none 0, rfl⟩, ⟨.devWanderTimeG none 1, rfl⟩,
    ⟨.devWanderTimeG (some 0) 0, rfl⟩, ⟨.devWanderTimeG (some 0) 1, rfl⟩ }

/-- **Realistic `O(1σ–2σ)` local RT host box (`H = Unit, R = 1`):**
every coordinate lies in `[-2, 1]` (zero `-50σ` / `-122σ` tails!), `TargetBaseIndependent`. -/
def realisticLocalBox : Set (StaticHyperSpace Unit 1) :=
  let lo : StaticHyperCoord Unit 1 → ℝ := fun c =>
    match c.1 with
    | .xiHostOs _ => -2
    | .devQuantStepG _ => -1
    | .swHostRateG _ => -1
    | .hostWanderAmpG _ _ => -1
    | .devWanderAmpG _ _ => -1
    | .hostWanderTimeG _ _ => -1
    | .devWanderTimeG _ _ => -1
    | _ => 0
  let hi : StaticHyperCoord Unit 1 → ℝ := fun c =>
    match c.1 with
    | .xiHostOs _ => -1
    | .devQuantStepG _ => 1
    | .swHostRateG _ => 1
    | .hostWanderAmpG _ _ => 1
    | .devWanderAmpG _ _ => 1
    | .hostWanderTimeG _ _ => 1
    | .devWanderTimeG _ _ => 1
    | _ => 1
  staticHyperBox realisticLocalCoords lo hi

theorem measurableSet_realisticLocalBox : MeasurableSet realisticLocalBox :=
  measurableSet_staticHyperBox _ _ _

theorem staticHyperMeasure_realisticLocalBox_pos :
    0 < staticHyperMeasure realisticLocalBox := by
  classical
  unfold realisticLocalBox
  refine staticHyperMeasure_staticHyperBox_pos _ _ _ fun c _ => ?_
  rcases c with ⟨c, _⟩
  cases c <;> dsimp only <;> norm_num

/-- `TargetBaseIndependent` holds on `realisticLocalBox`. -/
theorem targetBaseIndependent_realisticLocalBox :
    TargetBaseIndependent (staticHyperSlice realisticLocalBox) :=
  targetBaseIndependent_staticHyperSlice measurableSet_realisticLocalBox

/-- Pointwise physical envelopes on `realisticLocalBox`:
`qStep ≤ 85 / 10 ^ 5` (`0.85 ms`), `staticHostSwRate ≤ 1 / 100`, `staticXiOs ≤ -1`,
and `maxDevWanderLipSq ≤ 2 / 10 ^ 10`. -/
theorem realisticLocalBox_envelopes {θ_s : StaticHyperSpace Unit 1}
    (hθ : θ_s ∈ realisticLocalBox) (dep : Deployment Unit 1) :
    (∀ x : Option (Fin 1),
      PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ_s ⟨.devQuantStepG x, rfl⟩)
        ≤ 85 / 10 ^ 5)
    ∧ staticHostSwRate θ_s () ≤ 1 / 100
    ∧ staticXiOs θ_s () ≤ -1
    ∧ ∀ q : DynHyperSpace Unit 1 × DynSpace Unit 1,
        maxDevWanderLipSq dep (extractHyper (assembleRaw θ_s q).1) ≤ 2 / 10 ^ 10 := by
  have hget : ∀ c ∈ realisticLocalCoords,
      (cast (staticHyperCoord_val c) (θ_s c) : ℝ)
        ∈ Set.Icc (match c.1 with
          | .xiHostOs _ => (-2 : ℝ) | .devQuantStepG _ => -1 | .swHostRateG _ => -1
          | .hostWanderAmpG _ _ => -1 | .devWanderAmpG _ _ => -1
          | .hostWanderTimeG _ _ => -1 | .devWanderTimeG _ _ => -1 | _ => 0)
          (match c.1 with
          | .xiHostOs _ => (-1 : ℝ) | .devQuantStepG _ => 1 | .swHostRateG _ => 1
          | .hostWanderAmpG _ _ => 1 | .devWanderAmpG _ _ => 1
          | .hostWanderTimeG _ _ => 1 | .devWanderTimeG _ _ => 1 | _ => 1) :=
    fun c hc => hθ c hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hx_le : (θ_s ⟨.devQuantStepG x, rfl⟩ : ℝ) ≤ 1 := by
      cases x with
      | none => exact (hget ⟨.devQuantStepG none, rfl⟩ (by simp [realisticLocalCoords])).2
      | some r =>
          fin_cases r
          exact (hget ⟨.devQuantStepG (some 0), rfl⟩ (by simp [realisticLocalCoords])).2
    unfold PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    calc (1 / 2000 : ℝ) * Real.exp ((1 / 2 : ℝ) * θ_s ⟨.devQuantStepG x, rfl⟩)
        ≤ (1 / 2000 : ℝ) * Real.exp (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ ≤ (1 / 2000 : ℝ) * (17 / 10) :=
          mul_le_mul_of_nonneg_left exp_half_le_rs (by norm_num)
      _ = 85 / 10 ^ 5 := by norm_num
  · have hsw : (θ_s ⟨.swHostRateG (), rfl⟩ : ℝ) ≤ 1 :=
      (hget ⟨.swHostRateG (), rfl⟩ (by simp [realisticLocalCoords])).2
    unfold staticHostSwRate PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num), one_mul]
    calc (1 / 300 : ℝ) * Real.exp (θ_s ⟨.swHostRateG (), rfl⟩)
        ≤ (1 / 300 : ℝ) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsw) (by norm_num)
      _ ≤ (1 / 300 : ℝ) * (272 / 100) :=
          mul_le_mul_of_nonneg_left exp_one_le_rs (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  · exact (hget ⟨.xiHostOs (), rfl⟩ (by simp [realisticLocalCoords])).2
  · intro q
    have hbd := maxDevWanderLipSq_le_of_bounds dep (extractHyper (assembleRaw θ_s q).1)
      (a_hi := 1) (t_lo := -1)
      (fun h k => by
        cases h; fin_cases k
        · exact (hget ⟨.hostWanderAmpG () 0, rfl⟩ (by simp [realisticLocalCoords])).2
        · exact (hget ⟨.hostWanderAmpG () 1, rfl⟩ (by simp [realisticLocalCoords])).2)
      (fun h k => by
        cases h; fin_cases k
        · exact (hget ⟨.hostWanderTimeG () 0, rfl⟩ (by simp [realisticLocalCoords])).1
        · exact (hget ⟨.hostWanderTimeG () 1, rfl⟩ (by simp [realisticLocalCoords])).1)
      (fun x k => by
        cases x with
        | none =>
            fin_cases k
            · exact (hget ⟨.devWanderAmpG none 0, rfl⟩ (by simp [realisticLocalCoords])).2
            · exact (hget ⟨.devWanderAmpG none 1, rfl⟩ (by simp [realisticLocalCoords])).2
        | some r =>
            fin_cases r; fin_cases k
            · exact (hget ⟨.devWanderAmpG (some 0) 0, rfl⟩ (by simp [realisticLocalCoords])).2
            · exact (hget ⟨.devWanderAmpG (some 0) 1, rfl⟩ (by simp [realisticLocalCoords])).2)
      (fun x k => by
        cases x with
        | none =>
            fin_cases k
            · exact (hget ⟨.devWanderTimeG none 0, rfl⟩ (by simp [realisticLocalCoords])).1
            · exact (hget ⟨.devWanderTimeG none 1, rfl⟩ (by simp [realisticLocalCoords])).1
        | some r =>
            fin_cases r; fin_cases k
            · exact (hget ⟨.devWanderTimeG (some 0) 0, rfl⟩ (by simp [realisticLocalCoords])).1
            · exact (hget ⟨.devWanderTimeG (some 0) 1, rfl⟩ (by simp [realisticLocalCoords])).1)
    have he45 : Real.exp (4 / 5 : ℝ) ≤ 23 / 10 := by
      have h5 : (Real.exp (4 / 5 : ℝ)) ^ 5 ≤ (23 / 10 : ℝ) ^ 5 := by
        rw [← Real.exp_natCast_mul]; norm_num
        have h4 : Real.exp 4 ≤ (272 / 100 : ℝ) ^ 4 := by
          rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_rs 4
        linarith [show ((272 / 100 : ℝ) ^ 4) ≤ (23 / 10 : ℝ) ^ 5 by norm_num]
      by_contra hgt; push Not at hgt
      have : (23 / 10 : ℝ) ^ 5 < (Real.exp (4 / 5 : ℝ)) ^ 5 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    refine hbd.trans ?_
    have hpow : (Real.exp ((2 / 5 : ℝ) * (1 - (-1 : ℝ)))) ^ 2 ≤ (23 / 10 : ℝ) ^ 2 := by
      rw [show (2 / 5 : ℝ) * (1 - (-1 : ℝ)) = 4 / 5 by norm_num]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he45 2
    have hcalc : (16 / 60000000 : ℝ) ^ 2 * (Real.exp ((2 / 5 : ℝ) * (1 - (-1 : ℝ)))) ^ 2
        ≤ (16 / 60000000 : ℝ) ^ 2 * (23 / 10 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    have h1 : (16 / 60000000 : ℝ) ^ 2 * (23 / 10 : ℝ) ^ 2 ≤ 2 / 10 ^ 10 := by norm_num
    have hfin := hcalc.trans h1
    simpa [mul_pow, sub_neg_eq_add] using hfin

end RealisticLocalBox

/-! ## Section 2: `realisticWifiBox` (`H = Fin 2, R = 1`, all coords in `[-1, 3/2]`) -/

section RealisticWifiBox

open scoped Classical in
/-- Finite coordinate set constrained by `realisticWifiBox`. -/
def realisticWifiCoords : Finset (StaticHyperCoord (Fin 2) 1) :=
  { ⟨.xiGlobalNet, rfl⟩, ⟨.xiHostNet 0, rfl⟩, ⟨.xiHostNet 1, rfl⟩,
    ⟨.xiHostOs 0, rfl⟩, ⟨.xiHostOs 1, rfl⟩, ⟨.xiChannel, rfl⟩,
    ⟨.swHostRateG 0, rfl⟩, ⟨.swHostRateG 1, rfl⟩,
    ⟨.swLinkRateG 0 1, rfl⟩, ⟨.swLinkRateG 1 0, rfl⟩, ⟨.swChannelRateG, rfl⟩ }

/-- **Realistic `0.5σ–1.5σ` Wi-Fi static box (`H = Fin 2, R = 1`):**
`xiGlobalNet ∈ [0, 1/2]`, `xiHostNet 0 ∈ [0, 1]`, `xiHostNet 1 ∈ [1, 3/2]` so
`xiPairNet 0 1 ∈ [1/2, 3/2]` (`0.5σ–1.5σ` home Wi-Fi), and ALL switching rates lie in the median
`[-1, 1]` (`0σ`, `lamSw ≤ 1/100 s⁻¹`) band — ZERO `-8.5σ` or `-122σ` corners! -/
def realisticWifiBox : Set (StaticHyperSpace (Fin 2) 1) :=
  let lo : StaticHyperCoord (Fin 2) 1 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => 0
    | .xiHostNet h => if h = 0 then 0 else 1
    | .xiHostOs _ => -1
    | .xiChannel => -1
    | .swHostRateG _ => -1
    | .swLinkRateG _ _ => -1
    | .swChannelRateG => -1
    | _ => 0
  let hi : StaticHyperCoord (Fin 2) 1 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => 1 / 2
    | .xiHostNet h => if h = 0 then 1 else 3 / 2
    | .xiHostOs _ => 0
    | .xiChannel => 0
    | .swHostRateG _ => 1
    | .swLinkRateG _ _ => 1
    | .swChannelRateG => 1
    | _ => 1
  staticHyperBox realisticWifiCoords lo hi

theorem measurableSet_realisticWifiBox : MeasurableSet realisticWifiBox :=
  measurableSet_staticHyperBox _ _ _

theorem staticHyperMeasure_realisticWifiBox_pos :
    0 < staticHyperMeasure realisticWifiBox := by
  classical
  unfold realisticWifiBox
  refine staticHyperMeasure_staticHyperBox_pos _ _ _ fun c _ => ?_
  rcases c with ⟨c, _⟩
  cases c with
  | xiHostNet h => fin_cases h <;> dsimp only <;> norm_num
  | _ => dsimp only; norm_num

/-- Pointwise envelopes on `realisticWifiBox`:
`staticXiPairNet 0 1 ∈ [1/2, 3/2]`, `staticLinkSwRate ≤ 1 / 100`, `staticXiOs ≤ 0`. -/
theorem realisticWifiBox_envelopes {θ_s : StaticHyperSpace (Fin 2) 1}
    (hθ : θ_s ∈ realisticWifiBox) :
    (1 / 2 : ℝ) ≤ staticXiPairNet θ_s 0 1
    ∧ staticXiPairNet θ_s 0 1 ≤ 3 / 2
    ∧ staticLinkSwRate θ_s 0 1 ≤ 1 / 100
    ∧ staticLinkSwRate θ_s 0 1 * ((1 / 50 : ℝ) + ((1 / 50 : ℚ) : ℝ)) ≤ 1 / 20 := by
  have hG := hθ ⟨.xiGlobalNet, rfl⟩ (by simp [realisticWifiCoords])
  have hH0 := hθ ⟨.xiHostNet 0, rfl⟩ (by simp [realisticWifiCoords])
  have hH1 := hθ ⟨.xiHostNet 1, rfl⟩ (by simp [realisticWifiCoords])
  have hSw := hθ ⟨.swLinkRateG 0 1, rfl⟩ (by simp [realisticWifiCoords])
  dsimp only [realisticWifiBox] at hG hH0 hH1 hSw
  have hg_lo : (0 : ℝ) ≤ θ_s ⟨.xiGlobalNet, rfl⟩ := hG.1
  have hg_hi : (θ_s ⟨.xiGlobalNet, rfl⟩ : ℝ) ≤ 1 / 2 := hG.2
  have h0_lo : (0 : ℝ) ≤ θ_s ⟨.xiHostNet 0, rfl⟩ := by simpa using hH0.1
  have h0_hi : (θ_s ⟨.xiHostNet 0, rfl⟩ : ℝ) ≤ 1 := by simpa using hH0.2
  have h1_lo : (1 : ℝ) ≤ θ_s ⟨.xiHostNet 1, rfl⟩ := by simpa using hH1.1
  have h1_hi : (θ_s ⟨.xiHostNet 1, rfl⟩ : ℝ) ≤ 3 / 2 := by simpa using hH1.2
  have hsw_hi : (θ_s ⟨.swLinkRateG 0 1, rfl⟩ : ℝ) ≤ 1 := hSw.2
  have hsw_le : staticLinkSwRate θ_s 0 1 ≤ 1 / 100 := by
    unfold staticLinkSwRate PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num), one_mul]
    calc (1 / 300 : ℝ) * Real.exp (θ_s ⟨.swLinkRateG 0 1, rfl⟩)
        ≤ (1 / 300 : ℝ) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsw_hi) (by norm_num)
      _ ≤ (1 / 300 : ℝ) * (272 / 100) :=
          mul_le_mul_of_nonneg_left exp_one_le_rs (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hsw_nn : 0 ≤ staticLinkSwRate θ_s 0 1 := (PathSample.logNorm_pos _ _ _).le
  refine ⟨?_, ?_, hsw_le, ?_⟩
  · unfold staticXiPairNet
    exact le_trans (by linarith) (le_max_right _ _)
  · unfold staticXiPairNet
    exact max_le (by linarith) (by linarith)
  · have hq : ((1 / 50 : ℚ) : ℝ) = 1 / 50 := by norm_num
    rw [hq]; nlinarith

/-- **Concrete numeric `NoArq` outage probability lower bound on realistic `0.5σ–1.5σ` Wi-Fi:**
`15 / 10 ^ 9 ≤ noArqOutageProbLB (1 / 2) (3 / 2) (1 / 50) (1 / 50)`! -/
theorem realisticWifi_noArqOutageProbLB_ge :
    (15 / 10 ^ 9 : ℝ) ≤ noArqOutageProbLB (1 / 2) (3 / 2) (1 / 50) (1 / 50) := by
  unfold noArqOutageProbLB
  have hcast : ((1 / 50 : ℚ) : ℝ) = (1 / 50 : ℝ) := by norm_num
  rw [hcast]
  have hmu1_lo : (24 / 1000 : ℝ) ≤ (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (1 / 2) - 2 / 5) := by
    rw [show (2 / 5 : ℝ) * (1 / 2) - 2 / 5 = -(1 / 5 : ℝ) by norm_num]
    have he : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    linarith
  have hmu_hi : (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5)
      + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5) ≤ 68 / 100 := by
    rw [show (2 / 5 : ℝ) * (3 / 2) + 2 / 5 = (1 : ℝ) by norm_num]
    linarith [exp_one_le_rs]
  have hw_lo : (72 / 100 : ℝ) ≤ sigmoid (3 / 2 - (1 / 3 : ℝ) * (3 / 2)) := by
    rw [show (3 / 2 : ℝ) - (1 / 3 : ℝ) * (3 / 2) = 1 by norm_num]
    unfold sigmoid
    have he : Real.exp (-1 : ℝ) ≤ 37 / 100 := by
      rw [Real.exp_neg]
      calc (Real.exp 1)⁻¹ ≤ (271 / 100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) exp_one_ge_rs
        _ ≤ 37 / 100 := by norm_num
    rw [show (72 / 100 : ℝ) = (100 / 72 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (by linarith)
  have hload_lo : (71 / 10 ^ 6 : ℝ)
      ≤ (1 / 4 : ℝ) * (Real.exp (-9 + 2 * (1 / 2))
          / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (3 / 2)) + Real.exp (-9 + 2 * (1 / 2)))) := by
    rw [show (-9 + 2 * (1 / 2 : ℝ)) = (-8 : ℝ) by norm_num,
      show (-4 + (7 / 5 : ℝ) * (3 / 2)) = -(19 / 10 : ℝ) by norm_num]
    have he8_lo : (33 / 10 ^ 5 : ℝ) ≤ Real.exp (-8 : ℝ) := by
      have h8 : (3678 / 10000 : ℝ) ^ 8 ≤ Real.exp (-8 : ℝ) := by
        rw [show (-8 : ℝ) = (8 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by norm_num) exp_neg_one_ge_rs 8
      exact (by norm_num : (33 / 10 ^ 5 : ℝ) ≤ (3678 / 10000 : ℝ) ^ 8).trans h8
    have he8_hi : Real.exp (-8 : ℝ) ≤ 1 / 1000 := by
      have h := exp_neg_le_inv_sum_rs (x := (8 : ℝ)) (by norm_num) 8
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have he19_hi : Real.exp (-(19 / 10 : ℝ)) ≤ 16 / 100 := by
      have h := exp_neg_le_inv_sum_rs (x := (19 / 10 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hden_le : 1 + Real.exp (-(19 / 10 : ℝ)) + Real.exp (-8 : ℝ) ≤ 1161 / 1000 := by linarith
    have hdiv : (33 / 10 ^ 5 : ℝ) / (1161 / 1000 : ℝ)
        ≤ Real.exp (-8 : ℝ) / (1 + Real.exp (-(19 / 10 : ℝ)) + Real.exp (-8 : ℝ)) :=
      div_le_div₀ (by positivity) he8_lo (by positivity) hden_le
    linarith
  set Λ := sigmoid (3 / 2 - (1 / 3 : ℝ) * (3 / 2))
    * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (1 / 2))
        / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (3 / 2)) + Real.exp (-9 + 2 * (1 / 2)))))
    / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5)
        + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5)) * (1 / 50 : ℝ)
  have hΛ_lo : (15 / 10 ^ 7 : ℝ) ≤ Λ := by
    have hnum : (72 / 100 : ℝ) * (71 / 10 ^ 6)
        ≤ sigmoid (3 / 2 - (1 / 3 : ℝ) * (3 / 2))
          * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (1 / 2))
              / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (3 / 2)) + Real.exp (-9 + 2 * (1 / 2))))) :=
      mul_le_mul hw_lo hload_lo (by norm_num) (sigmoid_pos _).le
    have hdiv : ((72 / 100 : ℝ) * (71 / 10 ^ 6)) / (68 / 100)
        ≤ sigmoid (3 / 2 - (1 / 3 : ℝ) * (3 / 2))
          * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (1 / 2))
              / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (3 / 2)) + Real.exp (-9 + 2 * (1 / 2)))))
          / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5)
              + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hmu_hi
    dsimp only [Λ]; linarith
  have hΛ_hi : Λ ≤ 1 / 50 := by
    have hsig1 : sigmoid (3 / 2 - (1 / 3 : ℝ) * (3 / 2)) ≤ 1 := (sigmoid_lt_one _).le
    have hld1 : (1 / 4 : ℝ) * (Real.exp (-9 + 2 * (1 / 2))
        / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (3 / 2)) + Real.exp (-9 + 2 * (1 / 2)))) ≤ 1 / 4 := by
      have hfrac : Real.exp (-9 + 2 * (1 / 2))
          / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (3 / 2)) + Real.exp (-9 + 2 * (1 / 2))) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-4 + (7 / 5 : ℝ) * (3 / 2))])
      linarith
    have hden_ge : (1 / 4 : ℝ)
        ≤ (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5)
          + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5) := by
      rw [show (2 / 5 : ℝ) * (3 / 2) + 2 / 5 = (1 : ℝ) by norm_num]
      linarith [exp_one_ge_rs]
    have hnum_le : sigmoid (3 / 2 - (1 / 3 : ℝ) * (3 / 2))
        * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (1 / 2))
            / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (3 / 2)) + Real.exp (-9 + 2 * (1 / 2)))))
        ≤ 1 / 4 := by
      have hnn : 0 ≤ (1 / 4 : ℝ) * (Real.exp (-9 + 2 * (1 / 2))
          / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (3 / 2)) + Real.exp (-9 + 2 * (1 / 2)))) := by
        positivity
      nlinarith
    have hdiv : sigmoid (3 / 2 - (1 / 3 : ℝ) * (3 / 2))
        * ((1 / 4 : ℝ) * (Real.exp (-9 + 2 * (1 / 2))
            / (1 + Real.exp (-4 + (7 / 5 : ℝ) * (3 / 2)) + Real.exp (-9 + 2 * (1 / 2)))))
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5)
            + (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * (3 / 2) + 2 / 5)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    dsimp only [Λ]; linarith
  have hexp_ge : (184 / 1000 : ℝ)
      ≤ Real.exp (-Λ - (1 / 50 + 1 / 50)
          / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (1 / 2) - 2 / 5))) := by
    have hfrac_le : (1 / 50 + 1 / 50 : ℝ)
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (1 / 2) - 2 / 5)) ≤ 5 / 3 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have harg : (-169 / 100 : ℝ)
        ≤ -Λ - (1 / 50 + 1 / 50) / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (1 / 2) - 2 / 5)) := by
      linarith
    have he169 : (184 / 1000 : ℝ) ≤ Real.exp (-169 / 100 : ℝ) := by
      have h2 : (3678 / 10000 : ℝ) ^ 2 ≤ Real.exp (-2 : ℝ) := by
        rw [show (-2 : ℝ) = (2 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by norm_num) exp_neg_one_ge_rs 2
      have h031 : (1363 / 1000 : ℝ) ≤ Real.exp (31 / 100 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (x := (31 / 100 : ℝ)) (by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      rw [show (-169 / 100 : ℝ) = -2 + 31 / 100 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (-2 : ℝ), Real.exp_pos (31 / 100 : ℝ)]
    exact he169.trans (Real.exp_le_exp.mpr harg)
  have hprod : (15 / 10 ^ 7 : ℝ) * (184 / 1000)
      ≤ Λ * Real.exp (-Λ - (1 / 50 + 1 / 50)
          / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (1 / 2) - 2 / 5))) :=
    mul_le_mul hΛ_lo hexp_ge (by norm_num) (by linarith)
  change (15 / 10 ^ 9 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 9 : ℝ)
    * (Λ * Real.exp (-Λ - (1 / 50 + 1 / 50)
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * (1 / 2) - 2 / 5))))
  linarith

/-- **Unconditional realistic Wi-Fi `NoArq` (`UnifiedHandoverOnly`) cost floor (`0.5σ–1.5σ`):**
on `sliceMeasure (staticHyperSlice realisticWifiBox)` (ALL switching rates at literal `0σ`!),
EVERY `UnifiedHandoverOnly` solution pays at least
`ENNReal.ofReal ((c.missed : ℝ) * dep.rate * (1 - u) * (23 / 10 ^ 11))`! -/
theorem realisticWifi_noArq_floor_numeric (dep : Deployment (Fin 2) 1)
    (hs : dep.sender = 0) (hr : dep.host 0 = 1)
    {Msg : Type} (τ : CodedSolution (Fin 2) 1 Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice realisticWifiBox),
      τ.WithinStep (unifiedWorld dep p) lookahead u) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * (1 - u) * (23 / 10 ^ 11))
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice realisticWifiBox))
          (unifiedWorld dep) lookahead c := by
  have hrem : dep.host 0 ≠ dep.sender := by rw [hr, hs]; decide
  have hfl := staticSlice_noArq_leastExpectedCost_ge_of_box dep
    measurableSet_realisticWifiBox staticHyperMeasure_realisticWifiBox_pos τ lookahead c hu0 hu1
    hho hstep hrem (wn_lo := 1 / 2) (wn_hi := 3 / 2) (δ := 1 / 50) (h := 1 / 50)
    (by norm_num) (by norm_num)
    (fun θ_s hθ => by
      have ⟨h1, h2, _, h4⟩ := realisticWifiBox_envelopes hθ
      rw [hs, hr]; exact ⟨h1, h2, h4⟩)
  refine le_trans ?_ hfl
  have hex : (999 / 1000 : ℝ) ≤ Real.exp (-maxClockLogRate) := by
    unfold maxClockLogRate; linarith [Real.add_one_le_exp (-(5 / 10000 : ℝ))]
  have hlb := realisticWifi_noArqOutageProbLB_ge
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1.le
  have hrate : 0 ≤ dep.rate := dep.rate_pos.le
  have hcm : 0 ≤ (c.missed : ℝ) := NNReal.coe_nonneg _
  rw [Nat.cast_one, inv_one, one_mul, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul hcm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod : (1 / 64 : ℝ) * (1 - u) * (999 / 1000) * dep.rate * (15 / 10 ^ 9)
      ≤ (1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
        * noArqOutageProbLB (1 / 2) (3 / 2) (1 / 50) (1 / 50) := by
    have h1 : (1 / 64 : ℝ) * (1 - u) * (999 / 1000) * dep.rate
        ≤ (1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate := by
      have ha : 0 ≤ (1 / 64 : ℝ) * (1 - u) := by positivity
      have hb := mul_le_mul_of_nonneg_left hex ha
      exact mul_le_mul_of_nonneg_right hb hrate
    exact mul_le_mul h1 hlb (by norm_num) (by positivity)
  have hnum : (23 / 10 ^ 11 : ℝ) ≤ (1 / 64 : ℝ) * (999 / 1000) * (15 / 10 ^ 9) := by norm_num
  have hstep1 : (c.missed : ℝ) * dep.rate * (1 - u) * (23 / 10 ^ 11)
      ≤ (c.missed : ℝ) * ((1 / 64 : ℝ) * (1 - u) * (999 / 1000) * dep.rate * (15 / 10 ^ 9)) := by
    have hnn : 0 ≤ (c.missed : ℝ) * dep.rate * (1 - u) := by positivity
    calc (c.missed : ℝ) * dep.rate * (1 - u) * (23 / 10 ^ 11)
        ≤ (c.missed : ℝ) * dep.rate * (1 - u)
            * ((1 / 64 : ℝ) * (999 / 1000) * (15 / 10 ^ 9)) :=
          mul_le_mul_of_nonneg_left hnum hnn
      _ = (c.missed : ℝ) * ((1 / 64 : ℝ) * (1 - u) * (999 / 1000) * dep.rate * (15 / 10 ^ 9)) := by
          ring
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hprod hcm).trans_eq (by ring))

end RealisticWifiBox

/-! ## Section 3: `realisticHybridBox` (`H = Fin 3, R = 2`, all coords in `[-5/2, 5/2]`) -/

section RealisticHybridBox

open scoped Classical in
/-- Finite coordinate set constrained by `realisticHybridBox`. -/
def realisticHybridCoords : Finset (StaticHyperCoord (Fin 3) 2) :=
  { ⟨.xiGlobalNet, rfl⟩,
    ⟨.xiHostNet 0, rfl⟩, ⟨.xiHostNet 1, rfl⟩, ⟨.xiHostNet 2, rfl⟩,
    ⟨.xiHostOs 0, rfl⟩, ⟨.xiHostOs 1, rfl⟩, ⟨.xiHostOs 2, rfl⟩,
    ⟨.xiPairRoute (pairOf (0 : Fin 3) 1 (by decide)), rfl⟩,
    ⟨.xiPairRoute (pairOf (0 : Fin 3) 2 (by decide)), rfl⟩,
    ⟨.xiPairRoute (pairOf (1 : Fin 3) 2 (by decide)), rfl⟩,
    ⟨.pairBaseRttG (pairOf (0 : Fin 3) 1 (by decide)), rfl⟩,
    ⟨.pairBaseRttG (pairOf (0 : Fin 3) 2 (by decide)), rfl⟩,
    ⟨.pairBaseRttG (pairOf (1 : Fin 3) 2 (by decide)), rfl⟩,
    ⟨.pairSplitSpreadG (pairOf (0 : Fin 3) 1 (by decide)), rfl⟩,
    ⟨.pairSplitSpreadG (pairOf (0 : Fin 3) 2 (by decide)), rfl⟩,
    ⟨.devQuantStepG none, rfl⟩, ⟨.devQuantStepG (some 0), rfl⟩, ⟨.devQuantStepG (some 1), rfl⟩,
    ⟨.swHostRateG 0, rfl⟩, ⟨.swHostRateG 1, rfl⟩, ⟨.swHostRateG 2, rfl⟩,
    ⟨.swLinkRateG 0 1, rfl⟩, ⟨.swLinkRateG 1 0, rfl⟩,
    ⟨.swLinkRateG 0 2, rfl⟩, ⟨.swLinkRateG 2 0, rfl⟩,
    ⟨.swLinkRateG 1 2, rfl⟩, ⟨.swLinkRateG 2 1, rfl⟩ }

/-- **Realistic `≤ 2.5σ` hybrid Wi-Fi/WAN + wired-LAN peer box (`H = Fin 3, R = 2`):**
every single coordinate lies inside `[-5/2, 5/2]` (switching rates in median `[-1, 1]`!),
giving `baseRtt 0 1, 0 2 ≥ 28 ms`, `splitSpread 0 1, 0 2 ≥ 3 / 4`, and peer LAN
`baseRtt 1 2 ≤ 1 / 10000` (`0.1 ms`). -/
def realisticHybridBox : Set (StaticHyperSpace (Fin 3) 2) :=
  let z01 := pairOf (0 : Fin 3) 1 (by decide)
  let z02 := pairOf (0 : Fin 3) 2 (by decide)
  let lo : StaticHyperCoord (Fin 3) 2 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => 0
    | .xiHostNet h => if h = 0 then 2 else -(5 / 2)
    | .xiHostOs _ => -2
    | .xiPairRoute z => if z = z01 ∨ z = z02 then 2 else -(5 / 2)
    | .pairBaseRttG z => if z = z01 ∨ z = z02 then 2 else -(5 / 2)
    | .pairSplitSpreadG _ => 1
    | .devQuantStepG _ => -2
    | .swHostRateG _ => -1
    | .swLinkRateG _ _ => -1
    | _ => 0
  let hi : StaticHyperCoord (Fin 3) 2 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => 1 / 2
    | .xiHostNet h => if h = 0 then 5 / 2 else -2
    | .xiHostOs _ => -1
    | .xiPairRoute z => if z = z01 ∨ z = z02 then 5 / 2 else -2
    | .pairBaseRttG z => if z = z01 ∨ z = z02 then 5 / 2 else -2
    | .pairSplitSpreadG _ => 2
    | .devQuantStepG _ => -1
    | .swHostRateG _ => 1
    | .swLinkRateG _ _ => 1
    | _ => 1
  staticHyperBox realisticHybridCoords lo hi

theorem measurableSet_realisticHybridBox : MeasurableSet realisticHybridBox :=
  measurableSet_staticHyperBox _ _ _

theorem staticHyperMeasure_realisticHybridBox_pos :
    0 < staticHyperMeasure realisticHybridBox := by
  classical
  unfold realisticHybridBox
  refine staticHyperMeasure_staticHyperBox_pos _ _ _ fun c _ => ?_
  rcases c with ⟨c, _⟩
  cases c with
  | xiHostNet h => fin_cases h <;> dsimp only <;> norm_num
  | xiPairRoute z => dsimp only; split_ifs <;> norm_num
  | pairBaseRttG z => dsimp only; split_ifs <;> norm_num
  | _ => dsimp only; norm_num

/-- Helper: `baseRtt` and `splitSpread` lower bounds for the two congested sender links `(0, 1)`
and `(0, 2)` on `realisticHybridBox`, plus peer LAN `baseRtt 1 2 ≤ 1 / 10000` (`0.1 ms`) and
`qStep ≤ 31 / 100000` (`0.31 ms`), with all switching rates `≤ 1 / 100`. -/
theorem realisticHybridBox_envelopes {θ_s : StaticHyperSpace (Fin 3) 2}
    (hθ : θ_s ∈ realisticHybridBox) (q : DynHyperSpace (Fin 3) 2 × DynSpace (Fin 3) 2) :
    let θ := extractHyper (assembleRaw θ_s q).1
    (28 / 1000 : ℝ) ≤ PathSample.baseRtt θ 0 1
    ∧ (28 / 1000 : ℝ) ≤ PathSample.baseRtt θ 0 2
    ∧ (3 / 4 : ℝ) ≤ PathSample.splitSpread θ 0 1
    ∧ (3 / 4 : ℝ) ≤ PathSample.splitSpread θ 0 2
    ∧ PathSample.baseRtt θ 1 2 ≤ 1 / 10000
    ∧ PathSample.xiPairNet θ 1 2 ≤ -(4 / 5)
    ∧ (∀ x : Option (Fin 2),
        PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x)) ≤ 31 / 100000)
    ∧ (∀ h : Fin 3, staticHostSwRate θ_s h ≤ 1 / 100) := by
  intro θ
  have hget : ∀ c ∈ realisticHybridCoords,
      (cast (staticHyperCoord_val c) (θ_s c) : ℝ)
        ∈ Set.Icc
          (match c.1 with
          | .xiGlobalNet => (0 : ℝ)
          | .xiHostNet h => if h = 0 then 2 else -(5 / 2)
          | .xiHostOs _ => -2
          | .xiPairRoute z =>
              if z = pairOf (0 : Fin 3) 1 (by decide) ∨ z = pairOf (0 : Fin 3) 2 (by decide)
              then 2 else -(5 / 2)
          | .pairBaseRttG z =>
              if z = pairOf (0 : Fin 3) 1 (by decide) ∨ z = pairOf (0 : Fin 3) 2 (by decide)
              then 2 else -(5 / 2)
          | .pairSplitSpreadG _ => 1
          | .devQuantStepG _ => -2
          | .swHostRateG _ => -1
          | .swLinkRateG _ _ => -1
          | _ => 0)
          (match c.1 with
          | .xiGlobalNet => (1 / 2 : ℝ)
          | .xiHostNet h => if h = 0 then 5 / 2 else -2
          | .xiHostOs _ => -1
          | .xiPairRoute z =>
              if z = pairOf (0 : Fin 3) 1 (by decide) ∨ z = pairOf (0 : Fin 3) 2 (by decide)
              then 5 / 2 else -2
          | .pairBaseRttG z =>
              if z = pairOf (0 : Fin 3) 1 (by decide) ∨ z = pairOf (0 : Fin 3) 2 (by decide)
              then 5 / 2 else -2
          | .pairSplitSpreadG _ => 2
          | .devQuantStepG _ => -1
          | .swHostRateG _ => 1
          | .swLinkRateG _ _ => 1
          | _ => 1) := fun c hc => hθ c hc
  have hg := hget ⟨.xiGlobalNet, rfl⟩ (by simp [realisticHybridCoords])
  have hh0 := hget ⟨.xiHostNet 0, rfl⟩ (by simp [realisticHybridCoords])
  have hh1 := hget ⟨.xiHostNet 1, rfl⟩ (by simp [realisticHybridCoords])
  have hh2 := hget ⟨.xiHostNet 2, rfl⟩ (by simp [realisticHybridCoords])
  have hr01 := hget ⟨.xiPairRoute (pairOf 0 1 (by decide)), rfl⟩ (by simp [realisticHybridCoords])
  have hr02 := hget ⟨.xiPairRoute (pairOf 0 2 (by decide)), rfl⟩ (by simp [realisticHybridCoords])
  have hr12 := hget ⟨.xiPairRoute (pairOf 1 2 (by decide)), rfl⟩ (by simp [realisticHybridCoords])
  have hb01 := hget ⟨.pairBaseRttG (pairOf 0 1 (by decide)), rfl⟩ (by simp [realisticHybridCoords])
  have hb02 := hget ⟨.pairBaseRttG (pairOf 0 2 (by decide)), rfl⟩ (by simp [realisticHybridCoords])
  have hb12 := hget ⟨.pairBaseRttG (pairOf 1 2 (by decide)), rfl⟩ (by simp [realisticHybridCoords])
  have hs01 := hget ⟨.pairSplitSpreadG (pairOf 0 1 (by decide)), rfl⟩
    (by simp [realisticHybridCoords])
  have hs02 := hget ⟨.pairSplitSpreadG (pairOf 0 2 (by decide)), rfl⟩
    (by simp [realisticHybridCoords])
  dsimp only at hg hh0 hh1 hh2 hr01 hr02 hr12 hb01 hb02 hb12 hs01 hs02
  have hne12_01 : pairOf (1 : Fin 3) 2 (by decide) ≠ pairOf (0 : Fin 3) 1 (by decide) := by
    intro h; have := congrArg (fun z => z.1.toFinset) h; revert this; decide
  have hne12_02 : pairOf (1 : Fin 3) 2 (by decide) ≠ pairOf (0 : Fin 3) 2 (by decide) := by
    intro h; have := congrArg (fun z => z.1.toFinset) h; revert this; decide
  simp only [↓reduceIte, true_or, or_true] at hh0 hr01 hr02 hb01 hb02
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    hne12_01, hne12_02, or_self, ↓reduceIte] at hh1 hh2 hr12 hb12
  simp only [cast_eq] at hg hh0 hh1 hh2 hr01 hr02 hr12 hb01 hb02 hb12 hs01 hs02
  have h01_xi : (6 / 5 : ℝ) ≤ PathSample.xiPairNet θ 0 1 := by
    unfold PathSample.xiPairNet PathSample.xiNet
    have h1 : θ .xiGlobalNet = θ_s ⟨.xiGlobalNet, rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    have h2 : θ (.xiHostNet 0) = θ_s ⟨.xiHostNet 0, rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    rw [h1, h2]
    exact le_trans (by linarith [hg.1, hh0.1]) (le_max_left _ _)
  have h02_xi : (6 / 5 : ℝ) ≤ PathSample.xiPairNet θ 0 2 := by
    unfold PathSample.xiPairNet PathSample.xiNet
    have h1 : θ .xiGlobalNet = θ_s ⟨.xiGlobalNet, rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    have h2 : θ (.xiHostNet 0) = θ_s ⟨.xiHostNet 0, rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    rw [h1, h2]
    exact le_trans (by linarith [hg.1, hh0.1]) (le_max_left _ _)
  have h12_xi : PathSample.xiPairNet θ 1 2 ≤ -(4 / 5) := by
    unfold PathSample.xiPairNet PathSample.xiNet
    have h1 : θ .xiGlobalNet = θ_s ⟨.xiGlobalNet, rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    have h2 : θ (.xiHostNet 1) = θ_s ⟨.xiHostNet 1, rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    have h3 : θ (.xiHostNet 2) = θ_s ⟨.xiHostNet 2, rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    rw [h1, h2, h3]
    exact max_le (by linarith [hg.2, hh1.2]) (by linarith [hg.2, hh2.2])
  have he336 : (28 : ℝ) ≤ Real.exp (336 / 100 : ℝ) := by
    have h3 : (271 / 100 : ℝ) ^ 3 ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) exp_one_ge_rs 3
    have h36 : (143 / 100 : ℝ) ≤ Real.exp (36 / 100 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (36 / 100 : ℝ)) (by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    rw [show (336 / 100 : ℝ) = 3 + 36 / 100 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (3 : ℝ), Real.exp_pos (36 / 100 : ℝ)]
  have hbase_ge : ∀ j : Fin 3, (hne : (0 : Fin 3) ≠ j) →
      (6 / 5 : ℝ) ≤ PathSample.xiPairNet θ 0 j →
      (2 : ℝ) ≤ θ_s ⟨.xiPairRoute (pairOf 0 j hne), rfl⟩ →
      (2 : ℝ) ≤ θ_s ⟨.pairBaseRttG (pairOf 0 j hne), rfl⟩ →
      (28 / 1000 : ℝ) ≤ PathSample.baseRtt θ 0 j := by
    intro j hne hxi hr hb
    unfold PathSample.baseRtt PathSample.logNorm
    simp only [hne, ↓reduceDIte]
    have hr' : θ (.xiPairRoute (pairOf 0 j hne)) = θ_s ⟨.xiPairRoute (pairOf 0 j hne), rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    have hb' : θ (.pairBaseRttG (pairOf 0 j hne)) = θ_s ⟨.pairBaseRttG (pairOf 0 j hne), rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    rw [hr', hb', add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
    have harg : (336 / 100 : ℝ) ≤
        (7 / 5 : ℝ) * (PathSample.xiPairNet θ 0 j
          + (7 / 20 : ℝ) * θ_s ⟨.xiPairRoute (pairOf 0 j hne), rfl⟩)
        + (7 / 20 : ℝ) * θ_s ⟨.pairBaseRttG (pairOf 0 j hne), rfl⟩ := by linarith
    have hex := he336.trans (Real.exp_le_exp.mpr harg)
    linarith
  have hsplit_ge : ∀ j : Fin 3, (hne : (0 : Fin 3) ≠ j) →
      (6 / 5 : ℝ) ≤ PathSample.xiPairNet θ 0 j →
      (2 : ℝ) ≤ θ_s ⟨.xiPairRoute (pairOf 0 j hne), rfl⟩ →
      (1 : ℝ) ≤ θ_s ⟨.pairSplitSpreadG (pairOf 0 j hne), rfl⟩ →
      (3 / 4 : ℝ) ≤ PathSample.splitSpread θ 0 j := by
    intro j hne hxi hr hs
    unfold PathSample.splitSpread
    simp only [hne, ↓reduceDIte]
    have hr' : θ (.xiPairRoute (pairOf 0 j hne)) = θ_s ⟨.xiPairRoute (pairOf 0 j hne), rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    have hs' : θ (.pairSplitSpreadG (pairOf 0 j hne))
        = θ_s ⟨.pairSplitSpreadG (pairOf 0 j hne), rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    rw [hr', hs']
    have harg : (19 / 10 : ℝ) ≤
        -(6 / 5 : ℝ) + (7 / 5 : ℝ) * (PathSample.xiPairNet θ 0 j
          + (2 / 5 : ℝ) * θ_s ⟨.xiPairRoute (pairOf 0 j hne), rfl⟩)
        + (3 / 10 : ℝ) * θ_s ⟨.pairSplitSpreadG (pairOf 0 j hne), rfl⟩ := by linarith
    have hsm : (5 / 6 : ℝ) ≤ sigmoid (-(6 / 5 : ℝ) + (7 / 5 : ℝ) * (PathSample.xiPairNet θ 0 j
          + (2 / 5 : ℝ) * θ_s ⟨.xiPairRoute (pairOf 0 j hne), rfl⟩)
        + (3 / 10 : ℝ) * θ_s ⟨.pairSplitSpreadG (pairOf 0 j hne), rfl⟩) := by
      unfold sigmoid
      have he1 : Real.exp (-(19 / 10 : ℝ)) ≤ 1 / 5 := by
        have h := exp_neg_le_inv_sum_rs (x := (19 / 10 : ℝ)) (by norm_num) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have he2 : Real.exp (-(-(6 / 5 : ℝ) + (7 / 5 : ℝ) * (PathSample.xiPairNet θ 0 j
            + (2 / 5 : ℝ) * θ_s ⟨.xiPairRoute (pairOf 0 j hne), rfl⟩)
          + (3 / 10 : ℝ) * θ_s ⟨.pairSplitSpreadG (pairOf 0 j hne), rfl⟩)) ≤ 1 / 5 :=
        (Real.exp_le_exp.mpr (by linarith)).trans he1
      rw [show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) (by linarith)
    linarith
  refine ⟨hbase_ge 1 (by decide) h01_xi hr01.1 hb01.1,
    hbase_ge 2 (by decide) h02_xi hr02.1 hb02.1,
    hsplit_ge 1 (by decide) h01_xi hr01.1 hs01.1,
    hsplit_ge 2 (by decide) h02_xi hr02.1 hs02.1,
    ?_, h12_xi, ?_, ?_⟩
  · unfold PathSample.baseRtt PathSample.logNorm
    simp only [show (1 : Fin 3) ≠ 2 by decide, ↓reduceDIte]
    have hr' : θ (.xiPairRoute (pairOf 1 2 (by decide)))
        = θ_s ⟨.xiPairRoute (pairOf 1 2 (by decide)), rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    have hb' : θ (.pairBaseRttG (pairOf 1 2 (by decide)))
        = θ_s ⟨.pairBaseRttG (pairOf 1 2 (by decide)), rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    rw [hr', hb', add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
    have harg : (7 / 5 : ℝ) * (PathSample.xiPairNet θ 1 2
        + (7 / 20 : ℝ) * θ_s ⟨.xiPairRoute (pairOf 1 2 (by decide)), rfl⟩)
        + (7 / 20 : ℝ) * θ_s ⟨.pairBaseRttG (pairOf 1 2 (by decide)), rfl⟩
        ≤ -(28 / 10 : ℝ) := by linarith [h12_xi, hr12.2, hb12.2]
    have he28 : Real.exp (-(28 / 10 : ℝ)) ≤ 1 / 10 := by
      have h := exp_neg_le_inv_sum_rs (x := (28 / 10 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hex := (Real.exp_le_exp.mpr harg).trans he28
    linarith
  · intro x
    have hq_hi : (θ_s ⟨.devQuantStepG x, rfl⟩ : ℝ) ≤ -1 := by
      cases x with
      | none => exact (hget ⟨.devQuantStepG none, rfl⟩ (by simp [realisticHybridCoords])).2
      | some r =>
          fin_cases r
          · exact (hget ⟨.devQuantStepG (some 0), rfl⟩ (by simp [realisticHybridCoords])).2
          · exact (hget ⟨.devQuantStepG (some 1), rfl⟩ (by simp [realisticHybridCoords])).2
    unfold PathSample.logNorm
    have hq' : θ (.devQuantStepG x) = θ_s ⟨.devQuantStepG x, rfl⟩ := by
      simp [θ, extractHyper, extractHyperCoord, assembleRaw, mergePi, isDynHyper]
    rw [hq', Real.exp_add, Real.exp_log (by norm_num)]
    have he_half : Real.exp (-(1 / 2 : ℝ)) ≤ 62 / 100 := by
      have h := exp_neg_le_inv_sum_rs (x := (1 / 2 : ℝ)) (by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hle : Real.exp ((1 / 2 : ℝ) * θ_s ⟨.devQuantStepG x, rfl⟩) ≤ 62 / 100 :=
      (Real.exp_le_exp.mpr (by linarith)).trans he_half
    linarith
  · intro h
    have hsw : (θ_s ⟨.swHostRateG h, rfl⟩ : ℝ) ≤ 1 := by
      fin_cases h
      · exact (hget ⟨.swHostRateG 0, rfl⟩ (by simp [realisticHybridCoords])).2
      · exact (hget ⟨.swHostRateG 1, rfl⟩ (by simp [realisticHybridCoords])).2
      · exact (hget ⟨.swHostRateG 2, rfl⟩ (by simp [realisticHybridCoords])).2
    unfold staticHostSwRate PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num), one_mul]
    calc (1 / 300 : ℝ) * Real.exp (θ_s ⟨.swHostRateG h, rfl⟩)
        ≤ (1 / 300 : ℝ) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsw) (by norm_num)
      _ ≤ (1 / 300 : ℝ) * (272 / 100) :=
          mul_le_mul_of_nonneg_left exp_one_le_rs (by norm_num)
      _ ≤ 1 / 100 := by norm_num

end RealisticHybridBox

/-! ## Section 4: Outside-median quantization L2 helpers -/

section OutsideQuantHelpers

/-- Elementary split `x ^ 2 ≤ 2 * (max 0 (|x| - Q)) ^ 2 + 2 * Q ^ 2`, used to keep deterministic
phase-locked USB quantization (`|qErr| ≤ qStep / 2`) outside the median-of-samples outlier step
without losing a factor in the outlier threshold. -/
theorem sq_le_two_mul_excess_sq_add_two_mul_sq (x Q : ℝ) :
    x ^ 2 ≤ 2 * (max 0 (|x| - Q)) ^ 2 + 2 * Q ^ 2 := by
  have habs : |x| ≤ max 0 (|x| - Q) + Q := by
    rcases le_or_gt |x| Q with h | h
    · have : max 0 (|x| - Q) = 0 := max_eq_left (by linarith)
      linarith
    · have : max 0 (|x| - Q) = |x| - Q := max_eq_right (by linarith)
      linarith
  have hsq : x ^ 2 ≤ (max 0 (|x| - Q) + Q) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg x, le_max_left (0 : ℝ) (|x| - Q)]) habs
  have h2 : (max 0 (|x| - Q) + Q) ^ 2 ≤ 2 * (max 0 (|x| - Q)) ^ 2 + 2 * Q ^ 2 := by
    nlinarith [sq_nonneg (max 0 (|x| - Q) - Q)]
  exact hsq.trans h2

/-- If `|x| ≤ y + Q`, then `max 0 (|x| - Q) ≤ y` and therefore `x ^ 2 ≤ 2 * y ^ 2 + 2 * Q ^ 2`. -/
theorem sq_le_two_mul_sq_add_two_mul_sq_of_abs_le {x y Q : ℝ} (hy : 0 ≤ y)
    (h : |x| ≤ y + Q) :
    x ^ 2 ≤ 2 * y ^ 2 + 2 * Q ^ 2 := by
  have hex : max 0 (|x| - Q) ≤ y := max_le hy (by linarith)
  have hsq := sq_le_two_mul_excess_sq_add_two_mul_sq x Q
  have hpow : (max 0 (|x| - Q)) ^ 2 ≤ y ^ 2 :=
    sq_le_sq' (by linarith [le_max_left (0 : ℝ) (|x| - Q)]) hex
  linarith

end OutsideQuantHelpers

end Unisono.Solutions.Adaptive.Unified
