/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldLaws
public import Unisono.Solutions.Adaptive.UnifiedEstProb
public import Unisono.Solutions.Adaptive.UnifiedBaselines

/-!
# Measurable Regime Slices, Prior Mass, and All-Order Hyperprior Moments on `UnifiedWorld`

Within the **one and only** hierarchical Bayesian model `UnifiedWorld` (no competing models or
hardcoded topologies), this module proves:

1. **Positive prior mass on every realistic deployment regime (`Section 1`):**
   - `gaussianReal_Icc_pos`: every non-degenerate closed interval `[a, b]` (`a < b`) has strictly
     positive `N(0, 1)` probability mass.
   - `hyperMeasure_gaussCylinder_pos`: any finite cylinder of non-degenerate intervals over
     Gaussian `HyperCoord`s has strictly positive `hyperMeasure` mass.
   - Four explicit measurable slices on `HyperSpace H R` for arbitrary finite topologies
     `[Fintype H] [DecidableEq H]`:
     * `wiredLanSlice` (switched wired Ethernet LAN: `baseRtt ≤ 2 ms`, `splitSpread ≤ 1 / 5`),
     * `hybridSlice` (mixed wired/Wi-Fi deployment),
     * `wifiSlice` (typical Wi-Fi LAN),
     * `congestedWifiSlice` (congested/stormy Wi-Fi),
     each proved `MeasurableSet` with **strictly positive** `hyperMeasure` mass
     (`hyperMeasure_wiredLanSlice_pos`, `hyperMeasure_hybridSlice_pos`,
      `hyperMeasure_wifiSlice_pos`, `hyperMeasure_congestedWifiSlice_pos`).
2. **All-order (`p : ℕ`) finite hyperprior moments (`Section 2`):**
   - `lintegral_hostSwRate_pow_lt_top`, `lintegral_linkSwRate_pow_lt_top`,
     `lintegral_chSwRate_pow_lt_top`, `lintegral_targetSwRate_pow_lt_top`.
   - `lintegral_baseRtt_pow_lt_top`: finite `p`-th moment of `baseRtt θ i j` under `hyperMeasure`.
   - `lintegral_targetLatencyAt_pow_le`: **time-uniform** closed-form finite `p`-th moment of
     `targetLatencyAt θ t` under `hyperMeasure` (for every `t : Time` and every `p : ℕ`).
   - `lintegral_hostWanderLip_pow_lt_top`: finite `p`-th moment of `hostWanderLip θ h` under
     `hyperMeasure`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (pairOf)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Positive prior mass on wired LAN, hybrid, Wi-Fi, and congested Wi-Fi slices -/

section RegimeSlices

/-- Every non-degenerate compact interval `[a, b]` (`a < b`) has strictly positive `N(0, 1)`
mass. -/
theorem gaussianReal_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Set.Icc a b) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  set M : ℝ := max (|a|) (|b|)
  have hmin : ∀ x ∈ Set.Icc a b,
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2) / 2)) ≤ gaussianPDF 0 1 x :=
    fun x hx => by
      unfold gaussianPDF gaussianPDFReal
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [NNReal.coe_one, sub_zero, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hax : |x| ≤ M := by
        rw [abs_le]
        have ha : -M ≤ a := by
          have := le_max_left (|a|) (|b|)
          linarith [neg_abs_le a]
        have hb : b ≤ M := by
          have := le_max_right (|a|) (|b|)
          linarith [le_abs_self b]
        exact ⟨ha.trans hx.1, hx.2.trans hb⟩
      have hsq : x ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) hax 2
      linarith
  have hpos : 0 < ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2) / 2)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
      (Real.exp_pos _))
  calc 0 < ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2) / 2))
            * volume (Set.Icc a b) := by
          rw [Real.volume_Icc]
          exact ENNReal.mul_pos hpos.ne' (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    _ = ∫⁻ _ in Set.Icc a b,
          ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2) / 2)) ∂volume := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Set.Icc a b, gaussianPDF 0 1 x ∂volume :=
          setLIntegral_mono' measurableSet_Icc hmin

/-- Helper: finite intersection of independent coordinate events on `hyperMeasure` factors as a
product of marginal measures. -/
theorem hyperMeasure_biInter_coords [DecidableEq (HyperCoord H R)]
    (S : Finset (HyperCoord H R)) (A : (c : HyperCoord H R) → Set c.Val)
    (hA : ∀ c ∈ S, MeasurableSet (A c)) :
    hyperMeasure (⋂ c ∈ S, {θ : HyperSpace H R | θ c ∈ A c})
      = ∏ c ∈ S, hyperCoordLaw c (A c) := by
  have hpi : (⋂ c ∈ S, {θ : HyperSpace H R | θ c ∈ A c})
      = Set.pi (S : Set (HyperCoord H R)) A := by
    ext θ; simp [Set.mem_pi]
  rw [hpi]
  unfold hyperMeasure
  exact Measure.infinitePi_pi hyperCoordLaw hA

/-- **Generic macro-regime slice on `HyperSpace H R`** specified by box intervals on the macro
wireless/OS/channel/routing/RTT/asymmetry hyperprior coordinates (polymorphic over arbitrary
finite topologies `[Fintype H] [DecidableEq H]`). -/
def macroRegimeSlice [DecidableEq H]
    (gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi : ℝ) :
    Set (HyperSpace H R) :=
  {θ | θ .xiGlobalNet ∈ Set.Icc gLo gHi
    ∧ (∀ h : H, θ (.xiHostNet h) ∈ Set.Icc hNetLo hNetHi)
    ∧ (∀ h : H, θ (.xiHostOs h) ∈ Set.Icc hOsLo hOsHi)
    ∧ θ .xiChannel ∈ Set.Icc chLo chHi
    ∧ (∀ z : HostPair H, θ (.xiPairRoute z) ∈ Set.Icc rLo rHi)
    ∧ (∀ z : HostPair H, θ (.pairBaseRttG z) ∈ Set.Icc rttLo rttHi)
    ∧ (∀ z : HostPair H, θ (.pairSplitSpreadG z) ∈ Set.Icc spLo spHi)}

/-- Every `macroRegimeSlice` is Borel measurable on `HyperSpace H R` for arbitrary finite `H`. -/
theorem measurableSet_macroRegimeSlice [Fintype H] [DecidableEq H]
    (gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi : ℝ) :
    MeasurableSet (macroRegimeSlice (H := H) (R := R)
      gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi) := by
  have heq : macroRegimeSlice (H := H) (R := R)
      gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi
      = {θ | θ .xiGlobalNet ∈ Set.Icc gLo gHi}
        ∩ (⋂ h : H, {θ | θ (.xiHostNet h) ∈ Set.Icc hNetLo hNetHi})
        ∩ (⋂ h : H, {θ | θ (.xiHostOs h) ∈ Set.Icc hOsLo hOsHi})
        ∩ {θ | θ .xiChannel ∈ Set.Icc chLo chHi}
        ∩ (⋂ z : HostPair H, {θ | θ (.xiPairRoute z) ∈ Set.Icc rLo rHi})
        ∩ (⋂ z : HostPair H, {θ | θ (.pairBaseRttG z) ∈ Set.Icc rttLo rttHi})
        ∩ (⋂ z : HostPair H, {θ | θ (.pairSplitSpreadG z) ∈ Set.Icc spLo spHi}) := by
    ext θ; simp [macroRegimeSlice, and_assoc]
  rw [heq]
  have hm : ∀ (f : HyperSpace H R → ℝ), Measurable f → ∀ a b : ℝ,
      MeasurableSet {θ : HyperSpace H R | f θ ∈ Set.Icc a b} := fun _ hf _ _ =>
    measurableSet_Icc.preimage hf
  exact ((((((hm (fun θ => θ .xiGlobalNet) (measurable_pi_apply _) gLo gHi).inter
    (MeasurableSet.iInter fun h =>
      hm (fun θ => θ (.xiHostNet h)) (measurable_pi_apply _) hNetLo hNetHi)).inter
    (MeasurableSet.iInter fun h =>
      hm (fun θ => θ (.xiHostOs h)) (measurable_pi_apply _) hOsLo hOsHi)).inter
    (hm (fun θ => θ .xiChannel) (measurable_pi_apply _) chLo chHi)).inter
    (MeasurableSet.iInter fun z =>
      hm (fun θ => θ (.xiPairRoute z)) (measurable_pi_apply _) rLo rHi)).inter
    (MeasurableSet.iInter fun z =>
      hm (fun θ => θ (.pairBaseRttG z)) (measurable_pi_apply _) rttLo rttHi)).inter
    (MeasurableSet.iInter fun z =>
      hm (fun θ => θ (.pairSplitSpreadG z)) (measurable_pi_apply _) spLo spHi)

/-- Every non-degenerate `macroRegimeSlice` carries **strictly positive** `hyperMeasure` mass for
EVERY finite topology `[Fintype H] [DecidableEq H]`. -/
theorem hyperMeasure_macroRegimeSlice_pos [Fintype H] [DecidableEq H]
    {gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi : ℝ}
    (hg : gLo < gHi) (hnet : hNetLo < hNetHi) (hos : hOsLo < hOsHi) (hch : chLo < chHi)
    (hr : rLo < rHi) (hrtt : rttLo < rttHi) (hsp : spLo < spHi) :
    0 < hyperMeasure (macroRegimeSlice (H := H) (R := R)
      gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi) := by
  classical
  let S : Finset (HyperCoord H R) :=
    {.xiGlobalNet, .xiChannel}
      ∪ (Finset.univ.image (fun h : H => HyperCoord.xiHostNet (R := R) h))
      ∪ (Finset.univ.image (fun h : H => HyperCoord.xiHostOs (R := R) h))
      ∪ (Finset.univ.image (fun z : HostPair H => HyperCoord.xiPairRoute (R := R) z))
      ∪ (Finset.univ.image (fun z : HostPair H => HyperCoord.pairBaseRttG (R := R) z))
      ∪ (Finset.univ.image (fun z : HostPair H => HyperCoord.pairSplitSpreadG (R := R) z))
  let A : (c : HyperCoord H R) → Set c.Val := fun c =>
    match c with
    | .xiGlobalNet => Set.Icc gLo gHi
    | .xiHostNet _ => Set.Icc hNetLo hNetHi
    | .xiHostOs _ => Set.Icc hOsLo hOsHi
    | .xiChannel => Set.Icc chLo chHi
    | .xiPairRoute _ => Set.Icc rLo rHi
    | .pairBaseRttG _ => Set.Icc rttLo rttHi
    | .pairSplitSpreadG _ => Set.Icc spLo spHi
    | _ => Set.univ
  have hEq : macroRegimeSlice (H := H) (R := R)
      gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi
      = ⋂ c ∈ S, {θ : HyperSpace H R | θ c ∈ A c} := by
    ext θ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, S, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ c hc
      rcases hc with (((((rfl | rfl) | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨z, rfl⟩) | ⟨z, rfl⟩) | ⟨z, rfl⟩
      · exact h1
      · exact h4
      · exact h2 h
      · exact h3 h
      · exact h5 z
      · exact h6 z
      · exact h7 z
    · intro hall
      refine ⟨hall .xiGlobalNet (by simp),
        fun h => hall (.xiHostNet h) (by simp),
        fun h => hall (.xiHostOs h) (by simp),
        hall .xiChannel (by simp),
        fun z => hall (.xiPairRoute z) (by simp),
        fun z => hall (.pairBaseRttG z) (by simp),
        fun z => hall (.pairSplitSpreadG z) (by simp)⟩
  have hAm : ∀ c ∈ S, MeasurableSet (A c) := fun c _ => by
    cases c <;> simp [A, measurableSet_Icc]
  rw [hEq, hyperMeasure_biInter_coords S A hAm]
  have hne0 : (∏ c ∈ S, hyperCoordLaw c (A c)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro c hc
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hc
    rcases hc with (((((rfl | rfl) | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨z, rfl⟩) | ⟨z, rfl⟩) | ⟨z, rfl⟩
    · exact (gaussianReal_Icc_pos hg).ne'
    · exact (gaussianReal_Icc_pos hch).ne'
    · exact (gaussianReal_Icc_pos hnet).ne'
    · exact (gaussianReal_Icc_pos hos).ne'
    · exact (gaussianReal_Icc_pos hr).ne'
    · exact (gaussianReal_Icc_pos hrtt).ne'
    · exact (gaussianReal_Icc_pos hsp).ne'
  exact pos_iff_ne_zero.mpr hne0

/-- **Switched wired Ethernet LAN slice inside `UnifiedWorld`** (`baseRtt ≤ 2 ms`,
`splitSpread ≤ 1 / 4`, quiet OS/RF environment). -/
def wiredLanSlice [DecidableEq H] : Set (HyperSpace H R) :=
  macroRegimeSlice (-3) (-1) (-2) (1 / 2) (-2) 1 (-2) 1 (-1) 1 (-1) 1 (-1) 1

/-- **Hybrid wired + Wi-Fi slice inside `UnifiedWorld`.** -/
def hybridSlice [DecidableEq H] : Set (HyperSpace H R) :=
  macroRegimeSlice (-1 / 2) (1 / 2) (-2) 2 (-1) 1 (-1) 1 (-1) 1 (-1) 1 (-1) 1

/-- **Typical Wi-Fi LAN slice inside `UnifiedWorld`.** -/
def wifiSlice [DecidableEq H] : Set (HyperSpace H R) :=
  macroRegimeSlice (1 / 2) 2 (-1) (3 / 2) (-1) 1 (-1) (3 / 2) (-1) 1 (-1) 1 (-1) 1

/-- **Congested / stormy Wi-Fi slice inside `UnifiedWorld`.** -/
def congestedWifiSlice [DecidableEq H] : Set (HyperSpace H R) :=
  macroRegimeSlice 2 3 (-1) 2 (-1) 2 0 2 (-1) 1 (-1) 1 (-1) 1

theorem measurableSet_wiredLanSlice [Fintype H] [DecidableEq H] :
    MeasurableSet (wiredLanSlice (H := H) (R := R)) :=
  measurableSet_macroRegimeSlice ..

theorem measurableSet_hybridSlice [Fintype H] [DecidableEq H] :
    MeasurableSet (hybridSlice (H := H) (R := R)) :=
  measurableSet_macroRegimeSlice ..

theorem measurableSet_wifiSlice [Fintype H] [DecidableEq H] :
    MeasurableSet (wifiSlice (H := H) (R := R)) :=
  measurableSet_macroRegimeSlice ..

theorem measurableSet_congestedWifiSlice [Fintype H] [DecidableEq H] :
    MeasurableSet (congestedWifiSlice (H := H) (R := R)) :=
  measurableSet_macroRegimeSlice ..

theorem hyperMeasure_wiredLanSlice_pos [Fintype H] [DecidableEq H] :
    0 < hyperMeasure (wiredLanSlice (H := H) (R := R)) :=
  hyperMeasure_macroRegimeSlice_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem hyperMeasure_hybridSlice_pos [Fintype H] [DecidableEq H] :
    0 < hyperMeasure (hybridSlice (H := H) (R := R)) :=
  hyperMeasure_macroRegimeSlice_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem hyperMeasure_wifiSlice_pos [Fintype H] [DecidableEq H] :
    0 < hyperMeasure (wifiSlice (H := H) (R := R)) :=
  hyperMeasure_macroRegimeSlice_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem hyperMeasure_congestedWifiSlice_pos [Fintype H] [DecidableEq H] :
    0 < hyperMeasure (congestedWifiSlice (H := H) (R := R)) :=
  hyperMeasure_macroRegimeSlice_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Wired LAN parameter envelope:** on `wiredLanSlice`, every host has `xiNet ≤ -1 / 2`, every
pair has propagation floor `baseRtt ≤ 2 ms`, and every pair has unimodal asymmetry spread
`splitSpread ≤ 1 / 4`. -/
theorem wiredLanSlice_envelopes [DecidableEq H] {θ : HyperSpace H R}
    (hθ : θ ∈ wiredLanSlice) (i j : H) :
    PathSample.xiNet (extractHyper θ) i ≤ -1 / 2
      ∧ PathSample.baseRtt (extractHyper θ) i j ≤ 2 / 1000
      ∧ PathSample.splitSpread (extractHyper θ) i j ≤ 1 / 4 := by
  obtain ⟨hG, hHN, -, -, hPR, hRTT, hSP⟩ := hθ
  have hxi : ∀ h : H, PathSample.xiNet (extractHyper θ) h ≤ -1 / 2 := fun h => by
    unfold PathSample.xiNet
    have h1 : θ .xiGlobalNet ≤ -1 := hG.2
    have h2 : θ (.xiHostNet h) ≤ 1 / 2 := (hHN h).2
    change (4 / 5 : ℝ) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet h) ≤ -1 / 2
    linarith
  refine ⟨hxi i, ?_, ?_⟩
  · unfold PathSample.baseRtt
    split_ifs with heq
    · norm_num
    · unfold PathSample.logNorm
      have hpn : PathSample.xiPairNet (extractHyper θ) i j ≤ -1 / 2 :=
        max_le (hxi i) (hxi j)
      have hr : extractHyper θ (.xiPairRoute (pairOf i j heq)) ≤ 1 := (hPR _).2
      have hrt : extractHyper θ (.pairBaseRttG (pairOf i j heq)) ≤ 1 := (hRTT _).2
      have hexp_arg : Real.log (1 / 1000) + 7 / 5 *
            (PathSample.xiPairNet (extractHyper θ) i j
              + 7 / 20 * extractHyper θ (.xiPairRoute (pairOf i j heq)))
          + 7 / 20 * extractHyper θ (.pairBaseRttG (pairOf i j heq))
          ≤ Real.log (1 / 1000) + 1 / 5 := by linarith
      have hexp_le : Real.exp (1 / 5 : ℝ) ≤ 2 := by
        have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 5 : ℝ)); linarith
        have h2 : Real.exp (1 / 5 : ℝ) ≤ (4 / 5 : ℝ)⁻¹ := by
          rw [← inv_inv (Real.exp _), ← Real.exp_neg]
          exact inv_anti₀ (by norm_num) h1
        exact h2.trans (by norm_num)
      calc Real.exp _ ≤ Real.exp (Real.log (1 / 1000) + 1 / 5) := Real.exp_le_exp.mpr hexp_arg
        _ = (1 / 1000) * Real.exp (1 / 5) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ (1 / 1000) * 2 := by linarith
        _ = 2 / 1000 := by ring
  · unfold PathSample.splitSpread
    split_ifs with heq
    · norm_num
    · have hpn : PathSample.xiPairNet (extractHyper θ) i j ≤ -1 / 2 :=
        max_le (hxi i) (hxi j)
      have hr : extractHyper θ (.xiPairRoute (pairOf i j heq)) ≤ 1 := (hPR _).2
      have hsp : extractHyper θ (.pairSplitSpreadG (pairOf i j heq)) ≤ 1 := (hSP _).2
      have harg : -6 / 5 + 7 / 5 * (PathSample.xiPairNet (extractHyper θ) i j
            + 2 / 5 * extractHyper θ (.xiPairRoute (pairOf i j heq)))
          + 3 / 10 * extractHyper θ (.pairSplitSpreadG (pairOf i j heq)) ≤ -1 := by linarith
      have hsig_mono : ∀ {a b : ℝ}, a ≤ b → sigmoid a ≤ sigmoid b := fun hab => by
        unfold sigmoid
        exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg hab)])
      have he1 : (13 / 5 : ℝ) ≤ Real.exp (1 : ℝ) := by
        have h1 : (1 + (1 / 16 : ℝ)) ≤ Real.exp (1 / 16 : ℝ) := by
          have := Real.add_one_le_exp (1 / 16 : ℝ); linarith
        have h16 : Real.exp (1 : ℝ) = (Real.exp (1 / 16 : ℝ)) ^ 16 := by
          rw [← Real.exp_natCast_mul]; congr 1; norm_num
        rw [h16]
        calc (13 / 5 : ℝ) ≤ (1 + 1 / 16 : ℝ) ^ 16 := by norm_num
          _ ≤ (Real.exp (1 / 16 : ℝ)) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
      have hsig_le : sigmoid (-1 : ℝ) ≤ 5 / 18 := by
        unfold sigmoid
        rw [neg_neg]
        have hden : (18 / 5 : ℝ) ≤ 1 + Real.exp 1 := by linarith
        exact (inv_anti₀ (by norm_num) hden).trans (by norm_num)
      calc (9 / 10 : ℝ) * sigmoid _ ≤ (9 / 10 : ℝ) * sigmoid (-1 : ℝ) :=
              mul_le_mul_of_nonneg_left (hsig_mono harg) (by norm_num)
        _ ≤ (9 / 10 : ℝ) * (5 / 18) := mul_le_mul_of_nonneg_left hsig_le (by norm_num)
        _ = 1 / 4 := by norm_num

end RegimeSlices

/-! ## Section 2: All-order (`p : ℕ`) finite hyperprior moments -/

section AllOrderMoments

/-- Exact `p`-th moment of `exp (μ + σ * f θ)` for any standard Gaussian observable
`f : HyperSpace H R → ℝ` under `hyperMeasure`. -/
theorem lintegral_hyper_real_exp_pow_eq {f : HyperSpace H R → ℝ} (hf : Measurable f)
    (hlaw : Measure.map f hyperMeasure = gaussianReal 0 1) (μ σ : ℝ) (p : ℕ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (μ + σ * f θ) ^ p) ∂hyperMeasure
      = ENNReal.ofReal (Real.exp ((p : ℝ) * μ + ((p : ℝ) * σ) ^ 2 / 2)) := by
  have hg : Measurable fun g : ℝ => ENNReal.ofReal (Real.exp (μ + σ * g) ^ p) :=
    ((Real.continuous_exp.comp
      (continuous_const.add (continuous_const.mul continuous_id))).pow p).measurable.ennreal_ofReal
  have hm := lintegral_map hg hf (μ := hyperMeasure)
  rw [hlaw] at hm
  rw [← hm]
  exact logNorm_lintegral_pow_eq μ σ p

theorem lintegral_hyper_real_exp_pow_lt_top {f : HyperSpace H R → ℝ} (hf : Measurable f)
    (hlaw : Measure.map f hyperMeasure = gaussianReal 0 1) (μ σ : ℝ) (p : ℕ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (μ + σ * f θ) ^ p) ∂hyperMeasure < ⊤ := by
  rw [lintegral_hyper_real_exp_pow_eq hf hlaw μ σ p]
  exact ENNReal.ofReal_lt_top

/-- Finite `p`-th moment of `hostSwRate θ h` under `hyperMeasure`. -/
theorem lintegral_hostSwRate_pow_lt_top (h : H) (p : ℕ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.hostSwRate (extractHyper θ) h ^ p)
        ∂hyperMeasure < ⊤ :=
  lintegral_hyper_real_exp_pow_lt_top (measurable_pi_apply (HyperCoord.swHostRateG h))
    (measurePreserving_eval_infinitePi hyperCoordLaw (HyperCoord.swHostRateG h)).map_eq
    (Real.log (1 / 300)) 1 p

/-- Finite `p`-th moment of `linkSwRate θ i j` under `hyperMeasure`. -/
theorem lintegral_linkSwRate_pow_lt_top (i j : H) (p : ℕ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.linkSwRate (extractHyper θ) i j ^ p)
        ∂hyperMeasure < ⊤ :=
  lintegral_hyper_real_exp_pow_lt_top (measurable_pi_apply (HyperCoord.swLinkRateG i j))
    (measurePreserving_eval_infinitePi hyperCoordLaw (HyperCoord.swLinkRateG i j)).map_eq
    (Real.log (1 / 300)) 1 p

/-- Finite `p`-th moment of `chSwRate θ` under `hyperMeasure`. -/
theorem lintegral_chSwRate_pow_lt_top (p : ℕ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.chSwRate (extractHyper θ) ^ p)
        ∂hyperMeasure < ⊤ :=
  lintegral_hyper_real_exp_pow_lt_top (measurable_pi_apply HyperCoord.swChannelRateG)
    (measurePreserving_eval_infinitePi hyperCoordLaw HyperCoord.swChannelRateG).map_eq
    (Real.log (1 / 300)) 1 p

/-- Finite `p`-th moment of `targetSwRate θ` under `hyperMeasure`. -/
theorem lintegral_targetSwRate_pow_lt_top (p : ℕ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ) ^ p)
        ∂hyperMeasure < ⊤ :=
  lintegral_hyper_real_exp_pow_lt_top (measurable_pi_apply HyperCoord.swTargetRateG)
    (measurePreserving_eval_infinitePi hyperCoordLaw HyperCoord.swTargetRateG).map_eq
    (Real.log (1 / 600)) 1 p

/-- **Time-uniform all-order moment bound for `targetLatencyAt θ t`:** for EVERY true time
`t : Time` and EVERY order `p : ℕ`, the `p`-th moment of `targetLatencyAt (extractHyper θ) t`
under `hyperMeasure` is uniformly bounded by a single explicit finite constant independent of
`t`. -/
theorem lintegral_targetLatencyAt_pow_le (t : Time) (p : ℕ) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper θ) t ^ p) ∂hyperMeasure
      ≤ ENNReal.ofReal (Real.exp ((p : ℝ) * (Real.log (1 / 20) + 1 / 2)
          + ((p : ℝ) * (7 / 20)) ^ 2 / 2)) := by
  -- Pointwise upper bound eliminating `targetGP` and `targetRegimeParam 1`:
  have hpt : ∀ θ : HyperSpace H R,
      PathSample.targetLatencyAt (extractHyper θ) t ^ p
        ≤ Real.exp ((Real.log (1 / 20) + 1 / 2)
          + (7 / 20)
            * θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t))) ^ p := by
    intro θ
    refine pow_le_pow_left₀ (PathSample.targetLatencyAt_pos _ t).le ?_ p
    unfold PathSample.targetLatencyAt PathSample.logNorm
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hgp : |PathSample.targetGP (extractHyper θ) t| ≤ 1 := by
      unfold PathSample.targetGP
      exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _)
        (extractHyper θ .targetModGP) t
    have hs0 : 0 < sigmoid (extractHyper θ (.targetRegimeParam 1
        (PathSample.targetRegime (extractHyper θ) t))) := sigmoid_pos _
    have hs1 : sigmoid (extractHyper θ (.targetRegimeParam 1
        (PathSample.targetRegime (extractHyper θ) t))) < 1 := sigmoid_lt_one _
    have hmul : (1 / 2 : ℝ) * sigmoid (extractHyper θ (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper θ) t)))
        * PathSample.targetGP (extractHyper θ) t ≤ 1 / 2 := by
      have h1 := (abs_le.mp hgp).2
      nlinarith
    have heq : extractHyper θ (.targetRegimeParam 0
          (PathSample.targetRegime (extractHyper θ) t))
        = θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t)) := rfl
    rw [heq]; linarith
  -- Law of `G θ := θ (.targetRegimeParam 0 (targetRegime θ t))` is exact `N(0, 1)` by
  -- `hyperMeasure_activeTargetParam_mem`!
  let G : HyperSpace H R → ℝ := fun θ =>
    θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t))
  have hG_meas : Measurable G := by
    refine measurable_of_Iic fun a => ?_
    exact measurableSet_activeTargetParam_mem t measurableSet_Iic
  have hG_law : Measure.map G hyperMeasure = gaussianReal 0 1 := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hG_meas hA]
    exact hyperMeasure_activeTargetParam_mem t hA
  calc ∫⁻ θ, ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper θ) t ^ p) ∂hyperMeasure
      ≤ ∫⁻ θ, ENNReal.ofReal (Real.exp ((Real.log (1 / 20) + 1 / 2) + (7 / 20) * G θ) ^ p)
          ∂hyperMeasure := lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hpt θ)
    _ = ∫⁻ g, ENNReal.ofReal (Real.exp ((Real.log (1 / 20) + 1 / 2) + (7 / 20) * g) ^ p)
          ∂(Measure.map G hyperMeasure) := by
          rw [lintegral_map _ hG_meas]
          exact ((Real.continuous_exp.comp
            (continuous_const.add (continuous_const.mul continuous_id))).pow
            p).measurable.ennreal_ofReal
    _ = ENNReal.ofReal (Real.exp ((p : ℝ) * (Real.log (1 / 20) + 1 / 2)
          + ((p : ℝ) * (7 / 20)) ^ 2 / 2)) := by
          rw [hG_law]
          exact logNorm_lintegral_pow_eq _ _ p

private theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b; have h2 := le_max_right a b; linarith
  have hmp : (a + b) ^ p ≤ (2 * max a b) ^ p := pow_le_pow_left₀ (add_nonneg ha hb) hmax p
  rw [mul_pow] at hmp
  refine hmp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; linarith [pow_nonneg ha p]
  · rw [max_eq_left hba]; linarith [pow_nonneg hb p]

private theorem mul_le_sq_add_sq (a b : ℝ) : a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

private theorem lintegral_hyper_gauss_exp_lt_top {f : HyperSpace H R → ℝ} (hf : Measurable f)
    (hlaw : Measure.map f hyperMeasure = gaussianReal 0 1) (μ σ : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (μ + σ * f θ)) ∂hyperMeasure < ⊤ := by
  simpa using lintegral_hyper_real_exp_pow_lt_top hf hlaw μ σ 1

/-- **All-order (`p : ℕ`) finite moments of `baseRtt θ i j` under `hyperMeasure`** (including
`p = 2` for synchronization and tracking MSE bounds). -/
theorem lintegral_baseRtt_pow_lt_top [DecidableEq H] (i j : H) (p : ℕ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.baseRtt (extractHyper θ) i j ^ p)
        ∂hyperMeasure < ⊤ := by
  by_cases heq : i = j
  · subst heq
    have hconst : ∀ θ : HyperSpace H R,
        ENNReal.ofReal (PathSample.baseRtt (extractHyper θ) i i ^ p)
          = ENNReal.ofReal ((1 / 10000 : ℝ) ^ p) := fun _ => by
      simp [PathSample.baseRtt]
    simp_rw [hconst]
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  · set z := pairOf i j heq
    have hpt : ∀ θ : HyperSpace H R,
        PathSample.baseRtt (extractHyper θ) i j ^ p
          ≤ Real.exp ((p : ℝ) * Real.log (1 / 1000))
            * (2 * Real.exp (0 + 4 * ((p : ℝ) * (28 / 25)) * θ .xiGlobalNet)
              + Real.exp (0 + 4 * ((p : ℝ) * (21 / 25)) * θ (.xiHostNet i))
              + Real.exp (0 + 4 * ((p : ℝ) * (21 / 25)) * θ (.xiHostNet j))
              + 2 * Real.exp (0 + 4 * ((p : ℝ) * (49 / 100)) * θ (.xiPairRoute z))
              + 2 * Real.exp (0 + 4 * ((p : ℝ) * (7 / 20)) * θ (.pairBaseRttG z))) := fun θ => by
      have hbr : PathSample.baseRtt (extractHyper θ) i j ^ p
          = Real.exp ((p : ℝ) * Real.log (1 / 1000))
            * Real.exp ((p : ℝ) * ((7 / 5) * PathSample.xiPairNet (extractHyper θ) i j))
            * (Real.exp ((p : ℝ) * ((49 / 100) * θ (.xiPairRoute z)))
              * Real.exp ((p : ℝ) * ((7 / 20) * θ (.pairBaseRttG z)))) := by
        unfold PathSample.baseRtt PathSample.logNorm
        rw [dite_eq_right heq]; dsimp only [extractHyper, extractHyperCoord, id_eq]
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hbr]
      have hpair : Real.exp ((p : ℝ) * ((7 / 5) * PathSample.xiPairNet (extractHyper θ) i j))
          ≤ Real.exp ((p : ℝ) * (28 / 25) * θ .xiGlobalNet)
            * (Real.exp ((p : ℝ) * (21 / 25) * θ (.xiHostNet i))
              + Real.exp ((p : ℝ) * (21 / 25) * θ (.xiHostNet j))) := by
        unfold PathSample.xiPairNet PathSample.xiNet
        dsimp only [extractHyper, extractHyperCoord, id_eq]
        rcases le_total ((4 / 5 : ℝ) * θ .xiGlobalNet + 3 / 5 * θ (.xiHostNet i))
            ((4 / 5 : ℝ) * θ .xiGlobalNet + 3 / 5 * θ (.xiHostNet j)) with hle | hle
        · rw [max_eq_right hle]
          have he : Real.exp ((p : ℝ) * (7 / 5 *
                (4 / 5 * θ .xiGlobalNet + 3 / 5 * θ (.xiHostNet j))))
              = Real.exp ((p : ℝ) * (28 / 25) * θ .xiGlobalNet)
                * Real.exp ((p : ℝ) * (21 / 25) * θ (.xiHostNet j)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he]
          have := mul_nonneg (Real.exp_pos ((p : ℝ) * (28 / 25) * θ .xiGlobalNet)).le
            (Real.exp_pos ((p : ℝ) * (21 / 25) * θ (.xiHostNet i))).le
          linarith
        · rw [max_eq_left hle]
          have he : Real.exp ((p : ℝ) * (7 / 5 *
                (4 / 5 * θ .xiGlobalNet + 3 / 5 * θ (.xiHostNet i))))
              = Real.exp ((p : ℝ) * (28 / 25) * θ .xiGlobalNet)
                * Real.exp ((p : ℝ) * (21 / 25) * θ (.xiHostNet i)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he]
          have := mul_nonneg (Real.exp_pos ((p : ℝ) * (28 / 25) * θ .xiGlobalNet)).le
            (Real.exp_pos ((p : ℝ) * (21 / 25) * θ (.xiHostNet j))).le
          linarith
      have h4 : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
          a * b * (c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := fun a b c d _ _ _ _ => by
        have h1 := mul_le_sq_add_sq (a * b) (c * d)
        have h2 := mul_le_sq_add_sq (a ^ 2) (b ^ 2)
        have h3 := mul_le_sq_add_sq (c ^ 2) (d ^ 2)
        nlinarith [sq_nonneg (a ^ 2), sq_nonneg (b ^ 2), sq_nonneg (c ^ 2), sq_nonneg (d ^ 2)]
      set eg := Real.exp ((p : ℝ) * (28 / 25) * θ .xiGlobalNet)
      set ei := Real.exp ((p : ℝ) * (21 / 25) * θ (.xiHostNet i))
      set ej := Real.exp ((p : ℝ) * (21 / 25) * θ (.xiHostNet j))
      set er := Real.exp ((p : ℝ) * ((49 / 100) * θ (.xiPairRoute z)))
      set eb := Real.exp ((p : ℝ) * ((7 / 20) * θ (.pairBaseRttG z)))
      have hpow4 : ∀ x : ℝ, (Real.exp x) ^ 4 = Real.exp (4 * x) := fun x => by
        rw [← Real.exp_natCast_mul]; norm_num
      have h1 := h4 eg ei er eb (Real.exp_pos _).le (Real.exp_pos _).le
        (Real.exp_pos _).le (Real.exp_pos _).le
      have h2 := h4 eg ej er eb (Real.exp_pos _).le (Real.exp_pos _).le
        (Real.exp_pos _).le (Real.exp_pos _).le
      have hcomb : eg * (ei + ej) * (er * eb)
          ≤ 2 * eg ^ 4 + ei ^ 4 + ej ^ 4 + 2 * er ^ 4 + 2 * eb ^ 4 := by linarith
      have hstep : Real.exp ((p : ℝ) * ((7 / 5) * PathSample.xiPairNet (extractHyper θ) i j))
            * (er * eb) ≤ eg * (ei + ej) * (er * eb) :=
        mul_le_mul_of_nonneg_right hpair (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hstep.trans (hcomb.trans ?_)) (Real.exp_pos _).le
      simp only [eg, ei, ej, er, eb, hpow4, zero_add]
      have ha1 : 4 * ((p : ℝ) * (28 / 25) * θ .xiGlobalNet)
          = 4 * ((p : ℝ) * (28 / 25)) * θ .xiGlobalNet := by ring
      have ha2 : 4 * ((p : ℝ) * (21 / 25) * θ (.xiHostNet i))
          = 4 * ((p : ℝ) * (21 / 25)) * θ (.xiHostNet i) := by ring
      have ha3 : 4 * ((p : ℝ) * (21 / 25) * θ (.xiHostNet j))
          = 4 * ((p : ℝ) * (21 / 25)) * θ (.xiHostNet j) := by ring
      have ha4 : 4 * ((p : ℝ) * (49 / 100 * θ (.xiPairRoute z)))
          = 4 * ((p : ℝ) * (49 / 100)) * θ (.xiPairRoute z) := by ring
      have ha5 : 4 * ((p : ℝ) * (7 / 20 * θ (.pairBaseRttG z)))
          = 4 * ((p : ℝ) * (7 / 20)) * θ (.pairBaseRttG z) := by ring
      rw [ha1, ha2, ha3, ha4, ha5]
    refine lt_of_le_of_lt (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hpt θ)) ?_
    have h1 := lintegral_hyper_gauss_exp_lt_top
      (measurable_pi_apply (HyperCoord.xiGlobalNet (H := H) (R := R)))
      (measurePreserving_eval_infinitePi hyperCoordLaw .xiGlobalNet).map_eq 0
      (4 * ((p : ℝ) * (28 / 25)))
    have h2 := lintegral_hyper_gauss_exp_lt_top
      (measurable_pi_apply (HyperCoord.xiHostNet (R := R) i))
      (measurePreserving_eval_infinitePi hyperCoordLaw (.xiHostNet i)).map_eq 0
      (4 * ((p : ℝ) * (21 / 25)))
    have h3 := lintegral_hyper_gauss_exp_lt_top
      (measurable_pi_apply (HyperCoord.xiHostNet (R := R) j))
      (measurePreserving_eval_infinitePi hyperCoordLaw (.xiHostNet j)).map_eq 0
      (4 * ((p : ℝ) * (21 / 25)))
    have h4 := lintegral_hyper_gauss_exp_lt_top
      (measurable_pi_apply (HyperCoord.xiPairRoute (R := R) z))
      (measurePreserving_eval_infinitePi hyperCoordLaw (.xiPairRoute z)).map_eq 0
      (4 * ((p : ℝ) * (49 / 100)))
    have h5 := lintegral_hyper_gauss_exp_lt_top
      (measurable_pi_apply (HyperCoord.pairBaseRttG (R := R) z))
      (measurePreserving_eval_infinitePi hyperCoordLaw (.pairBaseRttG z)).map_eq 0
      (4 * ((p : ℝ) * (7 / 20)))
    have hsplit : ∀ θ : HyperSpace H R,
        ENNReal.ofReal (Real.exp ((p : ℝ) * Real.log (1 / 1000))
          * (2 * Real.exp (0 + 4 * ((p : ℝ) * (28 / 25)) * θ .xiGlobalNet)
            + Real.exp (0 + 4 * ((p : ℝ) * (21 / 25)) * θ (.xiHostNet i))
            + Real.exp (0 + 4 * ((p : ℝ) * (21 / 25)) * θ (.xiHostNet j))
            + 2 * Real.exp (0 + 4 * ((p : ℝ) * (49 / 100)) * θ (.xiPairRoute z))
            + 2 * Real.exp (0 + 4 * ((p : ℝ) * (7 / 20)) * θ (.pairBaseRttG z))))
        = ENNReal.ofReal (Real.exp ((p : ℝ) * Real.log (1 / 1000)))
          * (ENNReal.ofReal 2
              * ENNReal.ofReal (Real.exp (0 + 4 * ((p : ℝ) * (28 / 25)) * θ .xiGlobalNet))
            + ENNReal.ofReal (Real.exp (0 + 4 * ((p : ℝ) * (21 / 25)) * θ (.xiHostNet i)))
            + ENNReal.ofReal (Real.exp (0 + 4 * ((p : ℝ) * (21 / 25)) * θ (.xiHostNet j)))
            + ENNReal.ofReal 2
              * ENNReal.ofReal (Real.exp (0 + 4 * ((p : ℝ) * (49 / 100)) * θ (.xiPairRoute z)))
            + ENNReal.ofReal 2
              * ENNReal.ofReal
                (Real.exp (0 + 4 * ((p : ℝ) * (7 / 20)) * θ (.pairBaseRttG z)))) := by
      intro θ
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num)]
    simp_rw [hsplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1, h2⟩, h3⟩,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top h4⟩,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top h5⟩)

/-- **All-order (`p : ℕ`) finite moments of `hostWanderLip θ h` under `hyperMeasure`.** -/
theorem lintegral_hostWanderLip_pow_lt_top (h : H) (p : ℕ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (hostWanderLip (extractHyper θ) h ^ p)
        ∂hyperMeasure < ⊤ := by
  have hterm : ∀ k : Fin 2,
      ∫⁻ θ : HyperSpace H R,
          ENNReal.ofReal ((2 * PathSample.hostWanderAmp (extractHyper θ) h k
            / PathSample.hostWanderTime (extractHyper θ) h k) ^ p) ∂hyperMeasure < ⊤ := fun k => by
    let μt : ℝ := if k = 0 then Real.log 300 else Real.log 1200
    have hpt : ∀ θ : HyperSpace H R,
        (2 * PathSample.hostWanderAmp (extractHyper θ) h k
          / PathSample.hostWanderTime (extractHyper θ) h k) ^ p
        ≤ (2 : ℝ) ^ p * (Real.exp (2 * ((p : ℝ) * (Real.log (1 / 200000) + (2 / 5)
              * θ (.hostWanderAmpG h k))))
          + Real.exp (2 * ((p : ℝ) * (-(μt + (2 / 5) * θ (.hostWanderTimeG h k)))))) := fun θ => by
      have hrew : (2 * PathSample.hostWanderAmp (extractHyper θ) h k
            / PathSample.hostWanderTime (extractHyper θ) h k) ^ p
          = (2 : ℝ) ^ p
            * (Real.exp ((p : ℝ) * (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k)))
              * Real.exp ((p : ℝ) * (-(μt + (2 / 5) * θ (.hostWanderTimeG h k))))) := by
        unfold PathSample.hostWanderAmp PathSample.hostWanderTime PathSample.logNorm
        rw [div_eq_mul_inv, mul_assoc, mul_pow, mul_pow, ← Real.exp_neg, ← Real.exp_natCast_mul,
          ← Real.exp_natCast_mul]
        rfl
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsq := mul_le_sq_add_sq
        (Real.exp ((p : ℝ) * (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))))
        (Real.exp ((p : ℝ) * (-(μt + (2 / 5) * θ (.hostWanderTimeG h k)))))
      have hp2 : ∀ x : ℝ, (Real.exp x) ^ 2 = Real.exp (2 * x) := fun x => by
        rw [← Real.exp_natCast_mul]; norm_num
      rwa [hp2, hp2] at hsq
    have hint1 : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp
          (2 * ((p : ℝ) * Real.log (1 / 200000))
            + (2 * (p : ℝ) * (2 / 5)) * θ (.hostWanderAmpG h k))) ∂hyperMeasure < ⊤ :=
      lintegral_hyper_gauss_exp_lt_top
        (measurable_pi_apply (HyperCoord.hostWanderAmpG (R := R) h k))
        (measurePreserving_eval_infinitePi hyperCoordLaw (.hostWanderAmpG h k)).map_eq _ _
    have hint2 : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp
          (-(2 * (p : ℝ) * μt)
            + (-(2 * (p : ℝ) * (2 / 5))) * θ (.hostWanderTimeG h k))) ∂hyperMeasure < ⊤ :=
      lintegral_hyper_gauss_exp_lt_top
        (measurable_pi_apply (HyperCoord.hostWanderTimeG (R := R) h k))
        (measurePreserving_eval_infinitePi hyperCoordLaw (.hostWanderTimeG h k)).map_eq _ _
    refine lt_of_le_of_lt (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hpt θ)) ?_
    have hsplit1 : ∀ θ : HyperSpace H R,
        ENNReal.ofReal ((2 : ℝ) ^ p * (Real.exp (2 * ((p : ℝ) * (Real.log (1 / 200000) + (2 / 5)
              * θ (.hostWanderAmpG h k))))
          + Real.exp (2 * ((p : ℝ) * (-(μt + (2 / 5) * θ (.hostWanderTimeG h k)))))))
        = ENNReal.ofReal ((2 : ℝ) ^ p)
          * (ENNReal.ofReal (Real.exp (2 * ((p : ℝ) * Real.log (1 / 200000))
              + (2 * (p : ℝ) * (2 / 5)) * θ (.hostWanderAmpG h k)))
            + ENNReal.ofReal (Real.exp (-(2 * (p : ℝ) * μt)
              + (-(2 * (p : ℝ) * (2 / 5))) * θ (.hostWanderTimeG h k)))) := fun θ => by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      congr 2 <;> congr 1 <;> congr 1 <;> ring
    simp_rw [hsplit1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hint1, hint2⟩)
  have hsum : ∀ θ : HyperSpace H R,
      hostWanderLip (extractHyper θ) h ^ p
        ≤ (2 : ℝ) ^ p * ((2 * PathSample.hostWanderAmp (extractHyper θ) h 0
              / PathSample.hostWanderTime (extractHyper θ) h 0) ^ p
          + (2 * PathSample.hostWanderAmp (extractHyper θ) h 1
              / PathSample.hostWanderTime (extractHyper θ) h 1) ^ p) := fun θ => by
    unfold hostWanderLip
    rw [Fin.sum_univ_two]
    exact add_pow_le_two_pow
      (div_nonneg (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)
        (PathSample.logNorm_pos _ _ _).le)
      (div_nonneg (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)
        (PathSample.logNorm_pos _ _ _).le) p
  refine lt_of_le_of_lt (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hsum θ)) ?_
  have hsplit2 : ∀ θ : HyperSpace H R,
      ENNReal.ofReal ((2 : ℝ) ^ p * ((2 * PathSample.hostWanderAmp (extractHyper θ) h 0
            / PathSample.hostWanderTime (extractHyper θ) h 0) ^ p
        + (2 * PathSample.hostWanderAmp (extractHyper θ) h 1
            / PathSample.hostWanderTime (extractHyper θ) h 1) ^ p))
      = ENNReal.ofReal ((2 : ℝ) ^ p)
        * (ENNReal.ofReal ((2 * PathSample.hostWanderAmp (extractHyper θ) h 0
              / PathSample.hostWanderTime (extractHyper θ) h 0) ^ p)
          + ENNReal.ofReal ((2 * PathSample.hostWanderAmp (extractHyper θ) h 1
              / PathSample.hostWanderTime (extractHyper θ) h 1) ^ p)) := fun θ => by
    have hnn : ∀ k : Fin 2, 0 ≤ (2 * PathSample.hostWanderAmp (extractHyper θ) h k
        / PathSample.hostWanderTime (extractHyper θ) h k) ^ p := fun k =>
      pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)
        (PathSample.logNorm_pos _ _ _).le) p
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (hnn 0) (hnn 1)]
  have hm0 : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal ((2 * PathSample.hostWanderAmp (extractHyper θ) h 0
        / PathSample.hostWanderTime (extractHyper θ) h 0) ^ p) := by
    unfold PathSample.hostWanderAmp PathSample.hostWanderTime PathSample.logNorm
    change Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal ((2 * Real.exp (Real.log (1 / 200000) + 2 / 5 * θ (.hostWanderAmpG h 0))
        / Real.exp ((if (0 : Fin 2) = 0 then Real.log 300 else Real.log 1200)
          + 2 / 5 * θ (.hostWanderTimeG h 0))) ^ p)
    fun_prop
  simp_rw [hsplit2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm0]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hterm 0, hterm 1⟩)

end AllOrderMoments

end Unisono.Solutions.Adaptive.Unified
