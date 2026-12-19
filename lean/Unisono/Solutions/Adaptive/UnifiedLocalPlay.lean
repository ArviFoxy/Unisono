/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedLocalPlayEvents

/-!
# Unconditional Closed-Loop Local-Speaker Playout and `< 1 / 16` Mute-Rate Bound on `UnifiedWorld`

Proves an unconditional, complete closed-loop playout & `< 1 / 16` mute-rate theorem for
`unifiedSolution` on `UnifiedWorld` over local deployments (`∀ r : Fin R, dep.host r = dep.sender`):
- `LocalPlayContract`, `48 kHz` (`168`-sample / `3.5 ms`) witness `exists_localPlayContract`,
  and pure-Abel fixed-point certificate (`totZ = 5916850 ≤ 6250000 = 1 / 16`).
- Local-host state invariants (`inFlight = []`, contiguous `st.held`, exact `st.capRef` at the last
  kept capture block, `pauseGateAccepts`, and asymmetric `deviceFilter` accuracy).
- Deterministic closed-loop playout liveness and zero-multiplier jump-decomposition mute bound.
- Elementary `UnifiedWorld` probability tail bounds and `longRun` assembly yielding
  `unifiedSolution_local_muted_longRun_le`, `unifiedSolution_local_strictly_beats_silence`, and
  `not_unifiedOptimalWithin_silence`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}


/-! ## Section 5: Expected Muted-Sample Bound, Long-Run Mute Rate, and Separation from Silence -/

section ExpectedMutedAndHeadlines

private def mInd (s : Set (UnifiedSpace H R)) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (toMeasurable unifiedMeasure s).indicator (fun _ => 1) p

private theorem measurable_mInd (s : Set (UnifiedSpace H R)) : Measurable (mInd s) :=
  measurable_const.indicator (measurableSet_toMeasurable unifiedMeasure s)

private theorem le_mInd_of_mem {s : Set (UnifiedSpace H R)} {p : UnifiedSpace H R} (hp : p ∈ s) :
    (1 : ℝ≥0∞) ≤ mInd s p := by
  unfold mInd; rw [Set.indicator_of_mem (subset_toMeasurable unifiedMeasure s hp)]

private theorem lintegral_mInd (s : Set (UnifiedSpace H R)) :
    ∫⁻ p, mInd s p ∂unifiedMeasure = unifiedMeasure s :=
  (lintegral_indicator_one (measurableSet_toMeasurable unifiedMeasure s)).trans
    (measure_toMeasurable s)

private theorem card_filter_le_sum_mInd (S : Finset ℕ) (P : ℕ → UnifiedSpace H R → Prop)
    (p : UnifiedSpace H R) [DecidablePred fun j => P j p] :
    ((S.filter fun j => P j p).card : ℝ≥0∞) ≤ ∑ j ∈ S, mInd {q | P j q} p := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : P j p
  · rw [ite_eq_left h, Nat.cast_one]; exact le_mInd_of_mem h
  · rw [ite_eq_right h, Nat.cast_zero]; exact zero_le

private theorem prob_not_SuperSafe_le [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+}
    {u : ℝ} (hC : LocalPlayContract dep lookahead u) (r : Fin R) (m : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | mStart dep r p ≤ m ∧ ¬ SuperSafe dep r p m}
      ≤ ENNReal.ofReal (zToR (pWinZ + pAncZ + pTgtZ + pPbZ + pSpkSwZ)) := by
  have hsub : {p : UnifiedSpace H R | mStart dep r p ≤ m ∧ ¬ SuperSafe dep r p m}
      ⊆ ({p | ¬ SpkWinOk dep r p m ∨ ¬ CapWinOk dep r p m} ∪ {p | ¬ PbOk dep r p m})
        ∪ ({p | mStart dep r p ≤ m ∧ ¬ TgtOk dep r p m} ∪ {p | ¬ SpkSwOk dep r p m}) := by
    intro p ⟨hm, hnot⟩; by_contra h; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩⟩ := h
    push Not at h1 h2 h3 h4 h5
    exact hnot ⟨h1, h2, h3, h4 hm, h5⟩
  have h1 := prob_not_SpkWinOk_CapWinOk_le hC r m
  have h2 := prob_not_PbOk_le hC r m
  have h3 := prob_not_TgtOk_le hC r m
  have h4 := prob_not_SpkSwOk_le hC r m
  have hnn : ∀ z : ℤ, 0 ≤ z → 0 ≤ zToR z := fun z hz =>
    div_nonneg (by exact_mod_cast hz) zScale_pos_real.le
  have hW : 0 ≤ zToR pWinZ := hnn _ (by decide +kernel)
  have hA : 0 ≤ zToR pAncZ := hnn _ (by decide +kernel)
  have hT : 0 ≤ zToR pTgtZ := hnn _ (by decide +kernel)
  have hP : 0 ≤ zToR pPbZ := hnn _ (by decide +kernel)
  have hS : 0 ≤ zToR pSpkSwZ := hnn _ (by decide +kernel)
  refine ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (measure_union_le _ _)))).trans ?_
  refine (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq ?_
  rw [← ENNReal.ofReal_add hW hA, ← ENNReal.ofReal_add (add_nonneg hW hA) hP,
    ← ENNReal.ofReal_add hT hS,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hW hA) hP) (add_nonneg hT hS)]
  congr 1; unfold zToR; push_cast; ring

private theorem lintegral_neg_devStartTime_unified (d : Fin R) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) d))
        ∂unifiedMeasure ≤ ENNReal.ofReal 10 := by
  have hm : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) d)) := by
    have hds : Measurable fun p : UnifiedSpace H R =>
        PathSample.devStartTime (extractDyn p.2) d := by
      have : (fun p : UnifiedSpace H R => PathSample.devStartTime (extractDyn p.2) d)
          = fun p => (1 / 4 : ℝ) * (p.2 (.devStartG d) : ℝ) := funext fun _ => rfl
      rw [this]
      exact measurable_const.mul ((measurable_pi_apply (DynCoord.devStartG d)).comp measurable_snd)
    exact ENNReal.measurable_ofReal.comp (measurable_const.max hds.neg)
  unfold unifiedMeasure
  rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ _θ : HyperSpace H R, ∫⁻ ω : DynSpace H R,
        ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω) d)) ∂dynMeasure ∂hyperMeasure
      ≤ ∫⁻ _θ : HyperSpace H R, ENNReal.ofReal 10 ∂hyperMeasure :=
        lintegral_mono fun _ => lintegral_neg_devStartTime_le d
    _ = ENNReal.ofReal 10 := by rw [lintegral_const, measure_univ, mul_one]

private theorem local_coeff_le_one_sixteenth {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) :
    let Bs := dep.devBlockSize (some (dep.device r))
    let Mhi := (zToR (zMulHi ekZ deltaHiZ) + zToR laOverRZ) * dep.rate
    let A1 := zToR (pFifoZ dCbSpkZ) + zToR elBlZ + (zToR (pFifoZ dCapZ) + zToR elBlZ) + zToR (elZ
      + pCapDropCbZ)
    let A2 := zToR (pOutZ + pGpZ)
    let A3 := zToR (pWinZ + pAncZ + pTgtZ + pPbZ + pSpkSwZ)
    zToR pClkZ + (((Bs + 1 : ℕ) : ℝ) / (Bs : ℝ)) * A1
      + ((((Bs + 1 : ℕ) : ℝ) + Mhi) / (Bs : ℝ)) * A2
      + ((((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) / (20 * (Bs : ℝ))) * A3
      + (zToR driftZ + 1 / dep.rate) ≤ 1 / 16 := by
  intro Bs Mhi A1 A2 A3
  have hBs : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hBsR : (0 : ℝ) < (Bs : ℝ) := Nat.cast_pos.mpr hBs
  have hnnZ : ∀ z : ℤ, 0 ≤ z → 0 ≤ zToR z := fun z hz =>
    div_nonneg (by exact_mod_cast hz) zScale_pos_real.le
  have hpF1_nn : 0 ≤ zToR (pFifoZ dCbSpkZ) := hnnZ _ (by decide +kernel)
  have hpF2_nn : 0 ≤ zToR (pFifoZ dCapZ) := hnnZ _ (by decide +kernel)
  have helBl_nn : 0 ≤ zToR elBlZ := hnnZ _ (by decide +kernel)
  have hpInt_nn : 0 ≤ zToR (elZ + pCapDropCbZ) := hnnZ _ (by decide +kernel)
  have hpBlk_nn : 0 ≤ A2 := hnnZ _ (by decide +kernel)
  have hpSup_nn : 0 ≤ A3 := hnnZ _ (by decide +kernel)
  have hBs_lo : 44100 * zToR dLoZ ≤ (Bs : ℝ) := by
    have h1 := hC.hrate; have h2 := hC.houtDur_lo r
    have h3 : zToR dLoZ = 33 / 10000 := by unfold zToR dLoZ zScale; norm_num
    rw [h3]; have h4 : (44100 : ℝ) * (33 / 10000) ≤ dep.rate * ((Bs : ℝ) / dep.rate) :=
      mul_le_mul h1 h2 (by norm_num) dep.rate_pos.le
    rwa [mul_div_cancel₀ _ dep.rate_pos.ne'] at h4
  have hinvBs : 1 / (Bs : ℝ) ≤ zToR loPenZ := by
    have hdLo_pos : 0 < 44100 * dLoZ := by decide +kernel
    have h1 : 1 / (Bs : ℝ) ≤ zToR zScale / zToR (44100 * dLoZ) := by
      rw [show zToR zScale = 1 by unfold zToR; exact div_self zScale_pos_real.ne',
        show zToR (44100 * dLoZ) = 44100 * zToR dLoZ by unfold zToR; push_cast; ring]
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) (by unfold zToR dLoZ zScale; norm_num))
        hBs_lo
    exact h1.trans (zDivHi_ge zScale hdLo_pos)
  have h1Bs : ((Bs + 1 : ℕ) : ℝ) / (Bs : ℝ) ≤ zToR (zScale + loPenZ) := by
    have heq : ((Bs + 1 : ℕ) : ℝ) / (Bs : ℝ) = 1 + 1 / (Bs : ℝ) := by
      push_cast; rw [add_div, div_self hBsR.ne']
    have hz : zToR (zScale + loPenZ) = 1 + zToR loPenZ := by
      unfold zToR; rw [Int.cast_add, add_div, div_self zScale_pos_real.ne']
    linarith only [heq, hz, hinvBs]
  have hmBlk_ge : (((Bs + 1 : ℕ) : ℝ) + Mhi) / (Bs : ℝ) ≤ zToR mBlkZ := by
    have hMdiv : Mhi / (Bs : ℝ) ≤ zToR (zDivHi (zMulHi ekZ deltaHiZ + laOverRZ) dLoZ) := by
      have heq : Mhi / (Bs : ℝ) = zToR (zMulHi ekZ deltaHiZ
          + laOverRZ) / ((Bs : ℝ) / dep.rate) := by
        dsimp only [Mhi]; unfold zToR; push_cast; field_simp [dep.rate_pos.ne', hBsR.ne']
      have hnum_nn : 0 ≤ zToR (zMulHi ekZ deltaHiZ + laOverRZ) := hnnZ _ (by decide +kernel)
      have hdLo_le : zToR dLoZ ≤ (Bs : ℝ) / dep.rate := by
        rw [show zToR dLoZ = 33 / 10000 by unfold zToR dLoZ zScale; norm_num]; exact hC.houtDur_lo r
      rw [heq]
      exact (div_le_div_of_nonneg_left hnum_nn (by unfold zToR dLoZ zScale; norm_num) hdLo_le).trans
        (zDivHi_ge _ (by decide +kernel))
    have hsum : (((Bs + 1 : ℕ) : ℝ) + Mhi) / (Bs : ℝ) = ((Bs + 1 : ℕ) : ℝ) / (Bs : ℝ)
      + Mhi / (Bs : ℝ) := add_div _ _ _
    have hz : zToR mBlkZ = zToR (zScale + loPenZ)
        + zToR (zDivHi (zMulHi ekZ deltaHiZ + laOverRZ) dLoZ) := by
      unfold mBlkZ; simp only [zToR_add]
    linarith only [hsum, hz, h1Bs, hMdiv]
  have hmSup_ge : (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) / (20 * (Bs : ℝ)) ≤ zToR mSupZ := by
    have hMdiv : Mhi / (20 * (Bs : ℝ))
        ≤ zToR (zDivHi (zMulHi ekZ deltaHiZ + laOverRZ) (20 * dLoZ)) := by
      have heq : Mhi / (20 * (Bs : ℝ)) = zToR (zMulHi ekZ deltaHiZ + laOverRZ) / (20
          * ((Bs : ℝ) / dep.rate)) := by
        dsimp only [Mhi]; unfold zToR; push_cast; field_simp [dep.rate_pos.ne', hBsR.ne']
      have hnum_nn : 0 ≤ zToR (zMulHi ekZ deltaHiZ + laOverRZ) := hnnZ _ (by decide +kernel)
      have hdLo_le : zToR (20 * dLoZ) ≤ 20 * ((Bs : ℝ) / dep.rate) := by
        rw [show zToR (20 * dLoZ) = 20 * (33 / 10000) by unfold zToR dLoZ zScale; norm_num]
        linarith [hC.houtDur_lo r]
      rw [heq]
      exact (div_le_div_of_nonneg_left hnum_nn (by unfold zToR dLoZ zScale; norm_num) hdLo_le).trans
        (zDivHi_ge _ (by decide +kernel))
    have hsum : (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) / (20 * (Bs : ℝ))
        = ((Bs + 1 : ℕ) : ℝ) / (Bs : ℝ) + Mhi / (20 * (Bs : ℝ)) := by
      rw [add_div]; congr 1; push_cast; field_simp [hBsR.ne']
    have hz : zToR mSupZ = zToR (zScale + loPenZ)
        + zToR (zDivHi (zMulHi ekZ deltaHiZ + laOverRZ) (20 * dLoZ)) := by
      unfold mSupZ; simp only [zToR_add]
    linarith only [hsum, hz, h1Bs, hMdiv]
  have hratePen : 1 / dep.rate ≤ zToR ratePenZ := by
    have h1 : 1 / dep.rate ≤ 1 / (44100 : ℝ) := one_div_le_one_div_of_le (by norm_num) hC.hrate
    have h2 : (1 : ℝ) / 44100 ≤ zToR (2 * ekZ) / zToR (44100 * zScale) := by
      rw [show zToR (44100 * zScale)
        = 44100 by unfold zToR; push_cast; field_simp [zScale_pos_real.ne']]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [zToR_mul_int 2, show ((2 : ℤ) : ℝ) = 2 by norm_num]
      have : (1 : ℝ) ≤ zToR ekZ :=
        (Real.one_le_exp (by unfold maxClockLogRate; norm_num)).trans exp_emk_bounds.2.1
      linarith only [this]
    exact (h1.trans h2).trans (zDivHi_ge (2 * ekZ) (by unfold zScale; decide))
  have hA1_le : (((Bs + 1 : ℕ) : ℝ) / (Bs : ℝ)) * A1
      ≤ zToR (zMulHi (zScale + loPenZ) (pFifoZ dCbSpkZ))
        + zToR (zMulHi (zScale + loPenZ) (pFifoZ dCapZ))
        + zToR (zMulHi (2 * zScale + 2 * loPenZ) elBlZ)
        + zToR (zMulHi (zScale + loPenZ) (elZ + pCapDropCbZ)) := by
    have hm1 := (mul_le_mul_of_nonneg_right h1Bs hpF1_nn).trans (zMulHi_ge _ _)
    have hm2 := (mul_le_mul_of_nonneg_right h1Bs hpF2_nn).trans (zMulHi_ge _ _)
    have hm3 : 2 * (((Bs + 1 : ℕ) : ℝ) / (Bs : ℝ)) * zToR elBlZ
        ≤ zToR (zMulHi (2 * zScale + 2 * loPenZ) elBlZ) := by
      have h2 : 2 * (((Bs + 1 : ℕ) : ℝ) / (Bs : ℝ)) ≤ zToR (2 * zScale + 2 * loPenZ) := by
        rw [show 2 * zScale + 2 * loPenZ = 2 * (zScale + loPenZ) by ring, zToR_mul_int,
          show ((2 : ℤ) : ℝ) = 2 by norm_num]
        linarith only [h1Bs]
      exact (mul_le_mul_of_nonneg_right h2 helBl_nn).trans (zMulHi_ge _ _)
    have hm4 := (mul_le_mul_of_nonneg_right h1Bs hpInt_nn).trans (zMulHi_ge _ _)
    dsimp only [A1]; linarith only [hm1, hm2, hm3, hm4]
  have hA2_le : ((((Bs + 1 : ℕ) : ℝ) + Mhi) / (Bs : ℝ)) * A2 ≤ zToR (zMulHi mBlkZ (pOutZ + pGpZ)) :=
    (mul_le_mul_of_nonneg_right hmBlk_ge hpBlk_nn).trans (zMulHi_ge _ _)
  have hA3_le : ((((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) / (20 * (Bs : ℝ))) * A3
      ≤ zToR (zMulHi mSupZ (pWinZ + pAncZ + pTgtZ + pPbZ + pSpkSwZ)) :=
    (mul_le_mul_of_nonneg_right hmSup_ge hpSup_nn).trans (zMulHi_ge _ _)
  have htot : zToR totCertZ ≤ 1 / 16 := by
    have h1 : (totCertZ : ℝ) ≤ 6250000 := by exact_mod_cast certChecks.1
    unfold zToR zScale; norm_num; linarith only [h1]
  have htot_eq : zToR totCertZ = zToR pClkZ + zToR (zMulHi (zScale + loPenZ) (pFifoZ dCbSpkZ))
      + zToR (zMulHi (zScale + loPenZ) (pFifoZ dCapZ))
        + zToR (zMulHi (2 * zScale + 2 * loPenZ) elBlZ)
      + zToR (zMulHi (zScale + loPenZ) (elZ + pCapDropCbZ))
      + zToR (zMulHi mSupZ (pWinZ + pAncZ + pTgtZ + pPbZ + pSpkSwZ))
      + zToR (zMulHi mBlkZ (pOutZ + pGpZ)) + zToR driftZ + zToR ratePenZ := by
    unfold totCertZ; simp only [zToR_add]
  linarith only [hA1_le, hA2_le, hA3_le, hratePen, htot, htot_eq]

private theorem local_real_bd_aux {rOut Bs Bs1 B20 Mhi pClk A1 A2 A3 dr K bHi mHi N : ℝ}
    (hK_nn : 0 ≤ K) (hBs1_nn : 0 ≤ Bs1) (hB20_nn : 0 ≤ B20) (hMhi_nn : 0 ≤ Mhi)
    (hA1_nn : 0 ≤ A1) (hA2_nn : 0 ≤ A2) (hA3_nn : 0 ≤ A3)
    (hK_le : K ≤ rOut * N + (rOut + 2))
    (hbHi_le : bHi ≤ K / Bs + 1) (hmHi_le : mHi ≤ K / (20 * Bs) + 1)
    (hcoeff : pClk + (Bs1 / Bs) * A1 + ((Bs1 + Mhi) / Bs) * A2 + ((B20 + Mhi) / (20 * Bs)) * A3 + dr
      ≤ 1 / 16) :
    (rOut + 20 * Bs * 16) * 10 + (20 * Bs * 231 + 1 + Mhi + dr * K) + K * pClk
        + Bs1 * (bHi * A1) + (Bs1 + Mhi) * (bHi * A2) + (B20 + Mhi) * (mHi * A3)
      ≤ ((1 / 16 : ℝ) * rOut) * N
        + (10 * rOut + 20 * Bs * 391 + 1 + Mhi + Bs1 * A1 + (Bs1 + Mhi) * A2
            + (B20 + Mhi) * A3 + (1 / 16 : ℝ) * (rOut + 2)) := by
  have hb1 : Bs1 * (bHi * A1) ≤ (Bs1 / Bs) * A1 * K + Bs1 * A1 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbHi_le hA1_nn) hBs1_nn
    have h2 : Bs1 * ((K / Bs + 1) * A1) = (Bs1 / Bs) * A1 * K + Bs1 * A1 := by ring
    linarith only [h1, h2]
  have hb2 : (Bs1 + Mhi) * (bHi * A2) ≤ ((Bs1 + Mhi) / Bs) * A2 * K + (Bs1 + Mhi) * A2 := by
    have h1 :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbHi_le hA2_nn)
      (add_nonneg hBs1_nn hMhi_nn)
    have h2 : (Bs1 + Mhi) * ((K / Bs + 1) * A2) = ((Bs1 + Mhi) / Bs) * A2 * K + (Bs1 + Mhi)
      * A2 := by ring
    linarith only [h1, h2]
  have hb3 : (B20 + Mhi) * (mHi * A3) ≤ ((B20 + Mhi) / (20 * Bs)) * A3 * K + (B20 + Mhi) * A3 := by
    have h1 :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmHi_le hA3_nn)
      (add_nonneg hB20_nn hMhi_nn)
    have h2 : (B20 + Mhi) * ((K / (20 * Bs) + 1) * A3) = ((B20 + Mhi) / (20 * Bs)) * A3 * K + (B20
      + Mhi) * A3 := by ring
    linarith only [h1, h2]
  have hK : (pClk + (Bs1 / Bs) * A1 + ((Bs1 + Mhi) / Bs) * A2 + ((B20 + Mhi) / (20 * Bs)) * A3 + dr)
    * K
      ≤ (1 / 16 : ℝ) * (rOut * N + (rOut + 2)) :=
    (mul_le_mul_of_nonneg_right hcoeff hK_nn).trans (mul_le_mul_of_nonneg_left hK_le (by norm_num))
  linarith only [hb1, hb2, hb3, hK]

open Classical in
private theorem expected_muted_speaker_le [DecidableEq H] {dep : Deployment H R}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {knobs : UnifiedKnobs ℝ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c) (hK : LocalKnobsContract knobs)
    (r : Fin R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∃ g : UnifiedSpace H R → ℝ≥0∞, Measurable g
      ∧ (∀ p : UnifiedSpace H R,
          (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < (N : ℝ) + 1 then
              (if (unifiedSolution dep lookahead c u knobs).plays
                (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
            else 0) ≤ g p)
      ∧ ∫⁻ p : UnifiedSpace H R, g p ∂unifiedMeasure
        ≤ ENNReal.ofReal ((1 / 16 : ℝ) * (dep.rate * Real.exp maxClockLogRate)) * (N : ℝ≥0∞)
          + ENNReal.ofReal C := by
  set σ := unifiedSolution dep lookahead c u knobs
  set Bs := dep.devBlockSize (some (dep.device r))
  set rOut := dep.rate * Real.exp maxClockLogRate
  set Mhi := (zToR (zMulHi ekZ deltaHiZ) + zToR laOverRZ) * dep.rate
  have hBs : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hBsR : (0 : ℝ) < (Bs : ℝ) := Nat.cast_pos.mpr hBs
  have hrOut_pos : 0 < rOut := mul_pos dep.rate_pos (Real.exp_pos _)
  have hMhi_nn : 0 ≤ Mhi := mul_nonneg (add_nonneg
    (div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ)
      ≤ zMulHi ekZ deltaHiZ)) zScale_pos_real.le)
    (div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ)
      ≤ laOverRZ)) zScale_pos_real.le)) dep.rate_pos.le
  have hnnZ : ∀ z : ℤ, 0 ≤ z → 0 ≤ zToR z := fun z hz =>
    div_nonneg (by exact_mod_cast hz) zScale_pos_real.le
  have hpClk_nn : 0 ≤ zToR pClkZ := hnnZ _ (by decide +kernel)
  have hpF1_nn : 0 ≤ zToR (pFifoZ dCbSpkZ) := hnnZ _ (by decide +kernel)
  have hpF2_nn : 0 ≤ zToR (pFifoZ dCapZ) := hnnZ _ (by decide +kernel)
  have helBl_nn : 0 ≤ zToR elBlZ := hnnZ _ (by decide +kernel)
  have hpInt_nn : 0 ≤ zToR (elZ + pCapDropCbZ) := hnnZ _ (by decide +kernel)
  have hpBlk_nn : 0 ≤ zToR (pOutZ + pGpZ) := hnnZ _ (by decide +kernel)
  have hpSup_nn : 0 ≤ zToR (pWinZ + pAncZ + pTgtZ + pPbZ + pSpkSwZ) := hnnZ _ (by decide +kernel)
  have hdr_nn : 0 ≤ zToR driftZ := hnnZ _ (by decide +kernel)
  set A1 : ℝ := zToR (pFifoZ dCbSpkZ) + zToR elBlZ + (zToR (pFifoZ dCapZ) + zToR elBlZ) + zToR (elZ
    + pCapDropCbZ)
  set A2 : ℝ := zToR (pOutZ + pGpZ)
  set A3 : ℝ := zToR (pWinZ + pAncZ + pTgtZ + pPbZ + pSpkSwZ)
  have hA1_nn : 0 ≤ A1 :=
    add_nonneg (add_nonneg (add_nonneg hpF1_nn helBl_nn) (add_nonneg hpF2_nn helBl_nn)) hpInt_nn
  have hcoeff_le := local_coeff_le_one_sixteenth hC r
  set C : ℝ := 10 * rOut + 20 * (Bs : ℝ) * 391 + 1 + Mhi
    + ((Bs + 1 : ℕ) : ℝ) * A1 + (((Bs + 1 : ℕ) : ℝ) + Mhi) * A2
    + (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) * A3 + (1 / 16 : ℝ) * (rOut + 2)
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity) hMhi_nn)
      (mul_nonneg (Nat.cast_nonneg _) hA1_nn))
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hMhi_nn) hpBlk_nn))
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hMhi_nn) hpSup_nn)) (by positivity)
  refine ⟨C, hC_nn, fun N => ?_⟩
  set T : Time := (N : ℝ) + 1
  have hT_nn : 0 ≤ T := by positivity
  set K : ℕ := Nat.ceil (rOut * T) + 1
  set bHi : ℕ := K / Bs + 1
  set mHi : ℕ := K / Bs / 20 + 1
  have hK_le : (K : ℝ) ≤ rOut * (N : ℝ) + (rOut + 2) := by
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg hrOut_pos.le hT_nn)).le
    have h2 : (K : ℝ) = (Nat.ceil (rOut * T) : ℝ) + 1 := by simp [K]
    dsimp only [T] at h1 ⊢; linarith
  have hbHi_le : (bHi : ℝ) ≤ (K : ℝ) / (Bs : ℝ) + 1 := by
    have h1 : (K / Bs : ℕ) * Bs ≤ K := Nat.div_mul_le_self K Bs
    have h2 : ((K / Bs : ℕ) : ℝ) * (Bs : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
    have h3 : ((K / Bs : ℕ) : ℝ) ≤ (K : ℝ) / (Bs : ℝ) := (le_div_iff₀ hBsR).mpr h2
    have h4 : (bHi : ℝ) = ((K / Bs : ℕ) : ℝ) + 1 := by simp [bHi]
    linarith
  have hmHi_le : (mHi : ℝ) ≤ (K : ℝ) / (20 * (Bs : ℝ)) + 1 := by
    have h1 : (K / Bs / 20 : ℕ) * (20 * Bs) ≤ K := by
      rw [Nat.div_div_eq_div_mul, mul_comm Bs 20]; exact Nat.div_mul_le_self K (20 * Bs)
    have h2 : ((K / Bs / 20 : ℕ) : ℝ) * (20 * (Bs : ℝ)) ≤ (K : ℝ) := by exact_mod_cast h1
    have h3 : ((K / Bs / 20 : ℕ) : ℝ) ≤ (K : ℝ) / (20 * (Bs : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr h2
    have h4 : (mHi : ℝ) = ((K / Bs / 20 : ℕ) : ℝ) + 1 := by simp [mHi]
    linarith
  have hds_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) := by
    have hds : Measurable fun p : UnifiedSpace H R =>
        PathSample.devStartTime (extractDyn p.2) (dep.device r) := by
      have : (fun p : UnifiedSpace H R => PathSample.devStartTime (extractDyn p.2) (dep.device r))
          = fun p => (1 / 4 : ℝ) * (p.2 (.devStartG (dep.device r)) : ℝ) := funext fun _ => rfl
      rw [this]
      exact measurable_const.mul
        ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp measurable_snd)
    exact ENNReal.measurable_ofReal.comp (measurable_const.max hds.neg)
  let F : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
        * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
      + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ))
      + (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p
      + ENNReal.ofReal ((Bs + 1 : ℕ) : ℝ)
          * ((∑ b ∈ Finset.range bHi, mInd {q | ¬ NoXrun dep r q b} p)
            + (∑ b ∈ Finset.range bHi, mInd {q | ¬ CapFrontier dep r q b} p)
            + (∑ b ∈ Finset.range bHi,
              mInd {q | mStart dep r q ≤ b / 20 ∧ ¬ CapWinIntact dep r q (b / 20)} p))
      + ENNReal.ofReal (((Bs + 1 : ℕ) : ℝ) + Mhi)
          * (∑ b ∈ Finset.range bHi, mInd {q | ¬ BlockSafe dep r q b} p)
      + ENNReal.ofReal (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi)
          * (∑ m ∈ Finset.range mHi, mInd {q | mStart dep r q ≤ m ∧ ¬ SuperSafe dep r q m} p)
  have hpt : ∀ p : UnifiedSpace H R,
      (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
          (if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
        else 0) ≤ F p := fun p => by
    set w := unifiedWorld dep p
    set ds := max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))
    have hds_nn : 0 ≤ ds := le_max_left _ _
    set Kp := Nat.ceil (rOut * (T + ds))
    have hsupp : ∀ k : ℕ, k ∉ Finset.range (max K Kp) →
        (if (w.speaker r).out k < T then
          (if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0) else 0) = 0 := fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      have hge : ¬ (w.speaker r).out k < T := fun hlt => by
        have hbd := unifiedWorld_out_lt_bound dep p r hlt
        have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r) ≤ T + ds := by
          linarith [le_max_right (0 : ℝ) (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
        have h2 : rOut * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ (Kp : ℝ) :=
          (mul_le_mul_of_nonneg_left h1 hrOut_pos.le).trans (Nat.le_ceil _)
        have h3 : (Kp : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (le_max_right K Kp) hk)
        linarith
      simp [hge]
    rw [tsum_eq_sum hsupp]
    have hsplit : ∑ k ∈ Finset.range (max K Kp), (if (w.speaker r).out k < T then
          (if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0) else 0)
        ≤ (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ≥0∞)
          + ENNReal.ofReal (rOut * ds) := by
      have hle_sum : ∑ k ∈ Finset.range (max K Kp), (if (w.speaker r).out k < T then
            (if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0) else 0)
          ≤ (∑ k ∈ Finset.range K, if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0)
            + (∑ _k ∈ Finset.Ico K (max K Kp), (1 : ℝ≥0∞)) := by
        rw [← Finset.sum_range_add_sum_Ico _ (le_max_left K Kp)]
        refine add_le_add (Finset.sum_le_sum fun k _ => by split_ifs <;> simp)
          (Finset.sum_le_sum fun k _ => by split_ifs <;> simp)
      have h1 : (∑ k ∈ Finset.range K, if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0)
          = (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      have h2 : (∑ _k ∈ Finset.Ico K (max K Kp), (1 : ℝ≥0∞)) ≤ ENNReal.ofReal (rOut * ds) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hle : Kp ≤ K
        · rw [max_eq_left hle, Nat.sub_self, Nat.cast_zero]; exact mul_nonneg hrOut_pos.le hds_nn
        · push Not at hle; rw [max_eq_right hle.le, Nat.cast_sub hle.le]
          have hKp_le : (Kp : ℝ) ≤ rOut * (T + ds) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          have hK_ge : rOut * T + 1 ≤ (K : ℝ) := by
            have : (K : ℝ) = (Nat.ceil (rOut * T) : ℝ) + 1 := by simp [K]
            linarith [Nat.le_ceil (rOut * T)]
          linarith
      exact hle_sum.trans (add_le_add h1.le h2)
    refine hsplit.trans ?_
    by_cases hClk : ClkOk dep r p
    · have hdet := local_muted_count_le (c := c) hC hw hK p r hClk K
      have hmSt : ((20 * mStart dep r p * Bs : ℕ) : ℝ) ≤ 20 * (Bs : ℝ) * (231 + 16 * ds) := by
        have h1 : (mStart dep r p : ℝ) ≤ 231 + 16 * ds := by
          unfold mStart; push_cast
          linarith [(Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 * ds by positivity)).le]
        push_cast; nlinarith [hBsR]
      have hsub_nx : ((Finset.Ico (20 * mStart dep r p) bHi).filter fun b =>
        ¬ NoXrun dep r p b).card
          ≤ ((Finset.range bHi).filter fun b => ¬ NoXrun dep r p b).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ fun b hb =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2)
      have hsub_cf : ((Finset.Ico (20 * mStart dep r p) bHi).filter fun b =>
        ¬ CapFrontier dep r p b).card
          ≤ ((Finset.range bHi).filter fun b => ¬ CapFrontier dep r p b).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ fun b hb =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2)
      have hsub_ci : ((Finset.Ico (20 * mStart dep r p) bHi).filter fun b =>
        ¬ CapWinIntact dep r p (b / 20)).card
          ≤ ((Finset.range bHi).filter fun b => mStart dep r p ≤ b / 20
            ∧ ¬ CapWinIntact dep r p (b / 20)).card :=
        Finset.card_le_card fun b hb => by
          rw [Finset.mem_filter, Finset.mem_Ico] at hb; rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hb.1.2, by omega, hb.2⟩
      have hsub_bs : ((Finset.Ico (20 * mStart dep r p) bHi).filter fun b =>
        ¬ BlockSafe dep r p b).card
          ≤ ((Finset.range bHi).filter fun b => ¬ BlockSafe dep r p b).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ fun b hb =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2)
      have hsub_ss : ((Finset.Ico (mStart dep r p) mHi).filter fun m => ¬ SuperSafe dep r p m).card
          ≤ ((Finset.range mHi).filter fun m => mStart dep r p ≤ m ∧ ¬ SuperSafe dep r p m).card :=
        Finset.card_le_card fun m hm => by
          rw [Finset.mem_filter, Finset.mem_Ico] at hm; rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hm.1.2, hm.1.1, hm.2⟩
      have hdetE : (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ≥0∞)
          + ENNReal.ofReal (rOut * ds)
          ≤ ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16) * ENNReal.ofReal ds
            + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate)
              * (K : ℝ))
            + ENNReal.ofReal ((Bs + 1 : ℕ) : ℝ)
                * ((((Finset.range bHi).filter fun b => ¬ NoXrun dep r p b).card : ℝ≥0∞)
                  + (((Finset.range bHi).filter fun b => ¬ CapFrontier dep r p b).card : ℝ≥0∞)
                  + (((Finset.range bHi).filter fun b => mStart dep r p ≤ b / 20
                    ∧ ¬ CapWinIntact dep r p (b / 20)).card : ℝ≥0∞))
            + ENNReal.ofReal (((Bs + 1 : ℕ) : ℝ) + Mhi)
                * (((Finset.range bHi).filter fun b => ¬ BlockSafe dep r p b).card : ℝ≥0∞)
            + ENNReal.ofReal (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi)
                * (((Finset.range mHi).filter fun m => mStart dep r p ≤ m
                    ∧ ¬ SuperSafe dep r p m).card : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg hrOut_pos.le hds_nn)]
        have h1 : (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ)
          + rOut * ds
            ≤ (rOut + 20 * (Bs : ℝ) * 16) * ds
              + (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ))
              + ((Bs + 1 : ℕ) : ℝ)
                  * ((((Finset.range bHi).filter fun b => ¬ NoXrun dep r p b).card : ℝ)
                    + (((Finset.range bHi).filter fun b => ¬ CapFrontier dep r p b).card : ℝ)
                    + (((Finset.range bHi).filter fun b => mStart dep r p ≤ b / 20
                      ∧ ¬ CapWinIntact dep r p (b / 20)).card : ℝ))
              + (((Bs + 1 : ℕ) : ℝ) + Mhi)
                  * (((Finset.range bHi).filter fun b => ¬ BlockSafe dep r p b).card : ℝ)
              + (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi)
                  * (((Finset.range mHi).filter fun m => mStart dep r p ≤ m
                      ∧ ¬ SuperSafe dep r p m).card : ℝ) := by
          have hsnx : (((Finset.Ico (20 * mStart dep r p) bHi).filter fun b =>
            ¬ NoXrun dep r p b).card : ℝ)
              ≤ (((Finset.range bHi).filter fun b =>
                ¬ NoXrun dep r p b).card : ℝ) := by exact_mod_cast hsub_nx
          have hscf : (((Finset.Ico (20 * mStart dep r p) bHi).filter fun b =>
            ¬ CapFrontier dep r p b).card : ℝ)
              ≤ (((Finset.range bHi).filter fun b =>
                ¬ CapFrontier dep r p b).card : ℝ) := by exact_mod_cast hsub_cf
          have hsci : (((Finset.Ico (20 * mStart dep r p) bHi).filter fun b =>
            ¬ CapWinIntact dep r p (b / 20)).card : ℝ)
              ≤ (((Finset.range bHi).filter fun b => mStart dep r p ≤ b / 20
                  ∧ ¬ CapWinIntact dep r p (b / 20)).card : ℝ) := by
            exact_mod_cast hsub_ci
          have hsbs : (((Finset.Ico (20 * mStart dep r p) bHi).filter fun b =>
            ¬ BlockSafe dep r p b).card : ℝ)
              ≤ (((Finset.range bHi).filter fun b =>
                ¬ BlockSafe dep r p b).card : ℝ) := by exact_mod_cast hsub_bs
          have hsss : (((Finset.Ico (mStart dep r p) mHi).filter fun m =>
            ¬ SuperSafe dep r p m).card : ℝ)
              ≤ (((Finset.range mHi).filter fun m => mStart dep r p ≤ m
                  ∧ ¬ SuperSafe dep r p m).card : ℝ) := by
            exact_mod_cast hsub_ss
          have hm_3 :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsnx hscf) hsci) (Nat.cast_nonneg (Bs
            + 1))
          have hm_4 :=
            mul_le_mul_of_nonneg_left hsbs (add_nonneg (Nat.cast_nonneg (Bs + 1)) hMhi_nn)
          have hm_5 :=
            mul_le_mul_of_nonneg_left hsss (add_nonneg (Nat.cast_nonneg (20 * (Bs + 1))) hMhi_nn)
          linarith only [hdet, hmSt, hm_3, hm_4, hm_5]
        refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
        have hnn1 : (0 : ℝ) ≤ (rOut + 20 * (Bs : ℝ) * 16) * ds := by positivity
        have hnn2 : (0 : ℝ) ≤ 20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate)
          * (K : ℝ) :=
          add_nonneg (add_nonneg (by positivity) hMhi_nn)
            (mul_nonneg (add_nonneg hdr_nn (div_nonneg zero_le_one dep.rate_pos.le))
              (Nat.cast_nonneg K))
        have hnn3 : (0 : ℝ) ≤ ((Bs + 1 : ℕ) : ℝ)
            * ((((Finset.range bHi).filter fun b => ¬ NoXrun dep r p b).card : ℝ)
              + (((Finset.range bHi).filter fun b => ¬ CapFrontier dep r p b).card : ℝ)
              + (((Finset.range bHi).filter fun b => mStart dep r p ≤ b / 20
                ∧ ¬ CapWinIntact dep r p (b / 20)).card : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        have hnn4 : (0 : ℝ) ≤ (((Bs + 1 : ℕ) : ℝ) + Mhi)
            * (((Finset.range bHi).filter fun b => ¬ BlockSafe dep r p b).card : ℝ) :=
          mul_nonneg (add_nonneg (Nat.cast_nonneg _) hMhi_nn) (Nat.cast_nonneg _)
        have hnn5 : (0 : ℝ) ≤ (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi)
            * (((Finset.range mHi).filter fun m => mStart dep r p ≤ m
              ∧ ¬ SuperSafe dep r p m).card : ℝ) :=
          mul_nonneg (add_nonneg (Nat.cast_nonneg _) hMhi_nn) (Nat.cast_nonneg _)
        rw [ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4) hnn5,
          ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4,
          ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3, ENNReal.ofReal_add hnn1 hnn2,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (add_nonneg (Nat.cast_nonneg _) hMhi_nn),
          ENNReal.ofReal_mul (add_nonneg (Nat.cast_nonneg _) hMhi_nn),
          ENNReal.ofReal_add (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _),
          ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        simp only [ENNReal.ofReal_natCast]
      refine hdetE.trans ?_; dsimp only [F]
      have h1 := card_filter_le_sum_mInd (Finset.range bHi) (fun b q => ¬ NoXrun dep r q b) p
      have h2 := card_filter_le_sum_mInd (Finset.range bHi) (fun b q => ¬ CapFrontier dep r q b) p
      have h3 := card_filter_le_sum_mInd (Finset.range bHi) (fun b q => mStart dep r q ≤ b / 20
        ∧ ¬ CapWinIntact dep r q (b / 20)) p
      have h4 := card_filter_le_sum_mInd (Finset.range bHi) (fun b q => ¬ BlockSafe dep r q b) p
      have h5 := card_filter_le_sum_mInd (Finset.range mHi) (fun m q => mStart dep r q ≤ m
        ∧ ¬ SuperSafe dep r q m) p
      have h0 : (0 : ℝ≥0∞) ≤ (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p := zero_le
      exact add_le_add (add_le_add (add_le_add (le_add_of_nonneg_right h0)
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) zero_le))
        (mul_le_mul_of_nonneg_left h4 zero_le)) (mul_le_mul_of_nonneg_left h5 zero_le)
    · have hcard : (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ≥0∞)
          ≤ (K : ℝ≥0∞) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range K)
      have hclk_ind : (K : ℝ≥0∞) ≤ (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_mInd_of_mem (s :=
          {q | ¬ ClkOk dep r q}) hClk) zero_le
      have hds_le : ENNReal.ofReal (rOut * ds) ≤ ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
          * ENNReal.ofReal ds := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hBsR, hds_nn])
      dsimp only [F]
      calc (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ≥0∞)
        + ENNReal.ofReal (rOut * ds)
          ≤ (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p
            + ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16) * ENNReal.ofReal ds :=
              add_le_add (hcard.trans hclk_ind) hds_le
        _ ≤ ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16) * ENNReal.ofReal ds
            + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate)
              * (K : ℝ))
            + (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p := by
              rw [add_comm ((K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p), add_assoc]
              exact add_le_add le_rfl le_add_self
        _ ≤ _ := le_trans (le_add_of_nonneg_right zero_le)
              (le_trans (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le))
  have hm_sum : ∀ (n : ℕ) (S' : ℕ → Set (UnifiedSpace H R)),
      Measurable fun p : UnifiedSpace H R => ∑ j ∈ Finset.range n, mInd (S' j) p := fun n S' =>
    Finset.measurable_sum _ fun j _ => measurable_mInd (S' j)
  have hint_F : ∫⁻ p, F p ∂unifiedMeasure
      ≤ ENNReal.ofReal ((rOut + 20 * (Bs : ℝ) * 16) * 10
          + (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ))
          + (K : ℝ) * zToR pClkZ
          + ((Bs + 1 : ℕ) : ℝ) * ((bHi : ℝ) * A1)
          + (((Bs + 1 : ℕ) : ℝ) + Mhi) * ((bHi : ℝ) * A2)
          + (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) * ((mHi : ℝ) * A3)) := by
    have hsum_bd : ∀ (n : ℕ) (S' : ℕ → Set (UnifiedSpace H R)) (q : ℝ), 0 ≤ q →
        (∀ j ∈ Finset.range n, unifiedMeasure (S' j) ≤ ENNReal.ofReal q) →
        ∫⁻ p, (∑ j ∈ Finset.range n, mInd (S' j) p) ∂unifiedMeasure ≤ ENNReal.ofReal ((n : ℝ)
            * q) := by
      intro n S' q hq hbd
      rw [lp_lintegral_finset_sum _ fun j _ => measurable_mInd (S' j)]
      calc ∑ j ∈ Finset.range n, ∫⁻ p, mInd (S' j) p ∂unifiedMeasure
          = ∑ j ∈ Finset.range n, unifiedMeasure (S' j) :=
            Finset.sum_congr rfl fun j _ => lintegral_mInd _
        _ ≤ ∑ _j ∈ Finset.range n, ENNReal.ofReal q := Finset.sum_le_sum hbd
        _ = (n : ℝ≥0∞) * ENNReal.ofReal q := by rw [Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        _ = ENNReal.ofReal ((n : ℝ) * q) := by rw [← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hm0 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
          * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) :=
      measurable_const.mul hds_m
    have hm1 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
          * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
        + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ)) :=
      hm0.add measurable_const
    have hm2 : Measurable fun p : UnifiedSpace H R =>
        (ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
            * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
          + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ)))
        + (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p :=
      hm1.add (measurable_const.mul (measurable_mInd _))
    have hm3 : Measurable fun p : UnifiedSpace H R =>
        ((ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
              * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
            + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate)
              * (K : ℝ)))
          + (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p)
        + ENNReal.ofReal ((Bs + 1 : ℕ) : ℝ)
            * ((∑ b ∈ Finset.range bHi, mInd {q | ¬ NoXrun dep r q b} p)
              + (∑ b ∈ Finset.range bHi, mInd {q | ¬ CapFrontier dep r q b} p)
              + (∑ b ∈ Finset.range bHi,
                mInd {q | mStart dep r q ≤ b / 20 ∧ ¬ CapWinIntact dep r q (b / 20)} p)) :=
      hm2.add (measurable_const.mul (((hm_sum _ _).add (hm_sum _ _)).add (hm_sum _ _)))
    have hm4 : Measurable fun p : UnifiedSpace H R =>
        (((ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
                * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
              + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate)
                * (K : ℝ)))
            + (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p)
          + ENNReal.ofReal ((Bs + 1 : ℕ) : ℝ)
              * ((∑ b ∈ Finset.range bHi, mInd {q | ¬ NoXrun dep r q b} p)
                + (∑ b ∈ Finset.range bHi, mInd {q | ¬ CapFrontier dep r q b} p)
                + (∑ b ∈ Finset.range bHi,
                  mInd {q | mStart dep r q ≤ b / 20 ∧ ¬ CapWinIntact dep r q (b / 20)} p)))
        + ENNReal.ofReal (((Bs + 1 : ℕ) : ℝ) + Mhi)
            * (∑ b ∈ Finset.range bHi, mInd {q | ¬ BlockSafe dep r q b} p) :=
      hm3.add (measurable_const.mul (hm_sum _ _))
    have hm3ab : Measurable fun p : UnifiedSpace H R =>
        (∑ b ∈ Finset.range bHi, mInd {q | ¬ NoXrun dep r q b} p)
        + (∑ b ∈ Finset.range bHi, mInd {q | ¬ CapFrontier dep r q b} p) :=
      (hm_sum _ _).add (hm_sum _ _)
    dsimp only [F]
    rw [lintegral_add_left hm4, lintegral_add_left hm3, lintegral_add_left hm2,
      lintegral_add_left hm1, lintegral_add_left hm0,
      lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (ENNReal.natCast_ne_top K),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left hm3ab, lintegral_add_left (hm_sum _ _),
      lintegral_mInd]
    have hI0 : ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
          * ∫⁻ p,
            ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
            ∂unifiedMeasure
        ≤ ENNReal.ofReal ((rOut + 20 * (Bs : ℝ) * 16) * 10) :=
      (mul_le_mul_of_nonneg_left (lintegral_neg_devStartTime_unified (H :=
        H) (dep.device r)) zero_le).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm
    have hI2 : (K : ℝ≥0∞) * unifiedMeasure {q | ¬ ClkOk dep r q} ≤ ENNReal.ofReal ((K : ℝ)
      * zToR pClkZ) :=
      (mul_le_mul_of_nonneg_left (prob_not_ClkOk_le hC r) zero_le).trans_eq
        (by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])
    have hI3a := hsum_bd bHi (fun b => {q | ¬ NoXrun dep r q b}) (zToR (pFifoZ dCbSpkZ)
      + zToR elBlZ)
      (add_nonneg hpF1_nn helBl_nn) fun b _ => (prob_not_NoXrun_le hC r b).trans_eq
        (ENNReal.ofReal_add hpF1_nn helBl_nn).symm
    have hI3b := hsum_bd bHi (fun b => {q | ¬ CapFrontier dep r q b}) (zToR (pFifoZ dCapZ)
      + zToR elBlZ)
      (add_nonneg hpF2_nn helBl_nn) fun b _ => (prob_not_CapFrontier_le hC r b).trans_eq
        (ENNReal.ofReal_add hpF2_nn helBl_nn).symm
    have hI3c :=
      hsum_bd bHi (fun b => {q | mStart dep r q ≤ b / 20 ∧ ¬ CapWinIntact dep r q (b / 20)})
      (zToR (elZ + pCapDropCbZ)) hpInt_nn fun b _ => prob_not_CapWinIntact_le hC r (b / 20)
    have hI3_rhs : ENNReal.ofReal ((Bs + 1 : ℕ) : ℝ)
      * (ENNReal.ofReal ((bHi : ℝ) * (zToR (pFifoZ dCbSpkZ) + zToR elBlZ))
          + ENNReal.ofReal ((bHi : ℝ) * (zToR (pFifoZ dCapZ) + zToR elBlZ))
          + ENNReal.ofReal ((bHi : ℝ) * zToR (elZ + pCapDropCbZ)))
        = ENNReal.ofReal (((Bs + 1 : ℕ) : ℝ) * ((bHi : ℝ) * A1)) := by
      have hna : 0 ≤ (bHi : ℝ) * (zToR (pFifoZ dCbSpkZ) + zToR elBlZ) :=
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg hpF1_nn helBl_nn)
      have hnb : 0 ≤ (bHi : ℝ) * (zToR (pFifoZ dCapZ) + zToR elBlZ) :=
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg hpF2_nn helBl_nn)
      have hnc : 0 ≤ (bHi : ℝ) * zToR (elZ + pCapDropCbZ) := mul_nonneg (Nat.cast_nonneg _) hpInt_nn
      rw [← ENNReal.ofReal_add hna hnb, ← ENNReal.ofReal_add (add_nonneg hna hnb) hnc,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; dsimp only [A1]; ring
    have hI3 := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hI3a hI3b) hI3c)
      (zero_le (a := ENNReal.ofReal ((Bs + 1 : ℕ) : ℝ)))).trans_eq hI3_rhs
    have hI4 : ENNReal.ofReal (((Bs + 1 : ℕ) : ℝ) + Mhi) * _
      ≤ ENNReal.ofReal ((((Bs + 1 : ℕ) : ℝ) + Mhi) * ((bHi : ℝ) * A2)) :=
      (mul_le_mul_of_nonneg_left (hsum_bd bHi _ A2 hpBlk_nn fun b _ =>
        prob_not_BlockSafe_le hC r b) zero_le).trans_eq
        (ENNReal.ofReal_mul (add_nonneg (Nat.cast_nonneg _) hMhi_nn)).symm
    have hI5 : ENNReal.ofReal (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) * _
        ≤ ENNReal.ofReal ((((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) * ((mHi : ℝ) * A3)) :=
      (mul_le_mul_of_nonneg_left (hsum_bd mHi _ A3 hpSup_nn fun m _ =>
        prob_not_SuperSafe_le hC r m) zero_le).trans_eq
        (ENNReal.ofReal_mul (add_nonneg (Nat.cast_nonneg _) hMhi_nn)).symm
    have hn0 : 0 ≤ (rOut + 20 * (Bs : ℝ) * 16) * 10 := by positivity
    have hn1 : 0 ≤ 20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ) :=
      add_nonneg (add_nonneg (by positivity) hMhi_nn)
        (mul_nonneg (add_nonneg hdr_nn (div_nonneg zero_le_one dep.rate_pos.le))
          (Nat.cast_nonneg K))
    have hn2 : 0 ≤ (K : ℝ) * zToR pClkZ := mul_nonneg (Nat.cast_nonneg _) hpClk_nn
    have hn3 : 0 ≤ ((Bs + 1 : ℕ) : ℝ) * ((bHi : ℝ) * A1) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA1_nn)
    have hn4 : 0 ≤ (((Bs + 1 : ℕ) : ℝ) + Mhi) * ((bHi : ℝ) * A2) :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) hMhi_nn) (mul_nonneg (Nat.cast_nonneg _) hpBlk_nn)
    have hn5 : 0 ≤ (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) * ((mHi : ℝ) * A3) :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) hMhi_nn) (mul_nonneg (Nat.cast_nonneg _) hpSup_nn)
    refine
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hI0 le_rfl) hI2) hI3) hI4)
      hI5).trans_eq ?_
    rw [← ENNReal.ofReal_add hn0 hn1,
      ← ENNReal.ofReal_add (add_nonneg hn0 hn1) hn2,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn0 hn1) hn2) hn3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hn0 hn1) hn2) hn3) hn4,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg hn0 hn1) hn2) hn3) hn4)
        hn5]
  have hreal_bd : (rOut + 20 * (Bs : ℝ) * 16) * 10
        + (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ))
        + (K : ℝ) * zToR pClkZ
        + ((Bs + 1 : ℕ) : ℝ) * ((bHi : ℝ) * A1)
        + (((Bs + 1 : ℕ) : ℝ) + Mhi) * ((bHi : ℝ) * A2)
        + (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi) * ((mHi : ℝ) * A3)
      ≤ ((1 / 16 : ℝ) * rOut) * (N : ℝ) + C :=
    local_real_bd_aux (Nat.cast_nonneg K) (Nat.cast_nonneg (Bs + 1)) (Nat.cast_nonneg (20 * (Bs
      + 1)))
      hMhi_nn hA1_nn hpBlk_nn hpSup_nn hK_le hbHi_le hmHi_le hcoeff_le
  have hm_F : Measurable F := by
    have hm0 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
          * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) :=
      measurable_const.mul hds_m
    have hm1 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
            * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
          + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate)
            * (K : ℝ)) :=
      hm0.add measurable_const
    have hm2 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
            * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
          + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ))
          + (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p :=
      hm1.add (measurable_const.mul (measurable_mInd _))
    have hm3 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
            * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
          + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ))
          + (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p
          + ENNReal.ofReal ((Bs + 1 : ℕ) : ℝ)
              * ((∑ b ∈ Finset.range bHi, mInd {q | ¬ NoXrun dep r q b} p)
                + (∑ b ∈ Finset.range bHi, mInd {q | ¬ CapFrontier dep r q b} p)
                + (∑ b ∈ Finset.range bHi,
                  mInd {q | mStart dep r q ≤ b / 20 ∧ ¬ CapWinIntact dep r q (b / 20)} p)) :=
      hm2.add (measurable_const.mul (((hm_sum _ _).add (hm_sum _ _)).add (hm_sum _ _)))
    have hm4 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (rOut + 20 * (Bs : ℝ) * 16)
            * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
          + ENNReal.ofReal (20 * (Bs : ℝ) * 231 + 1 + Mhi + (zToR driftZ + 1 / dep.rate) * (K : ℝ))
          + (K : ℝ≥0∞) * mInd {q | ¬ ClkOk dep r q} p
          + ENNReal.ofReal ((Bs + 1 : ℕ) : ℝ)
              * ((∑ b ∈ Finset.range bHi, mInd {q | ¬ NoXrun dep r q b} p)
                + (∑ b ∈ Finset.range bHi, mInd {q | ¬ CapFrontier dep r q b} p)
                + (∑ b ∈ Finset.range bHi,
                  mInd {q | mStart dep r q ≤ b / 20 ∧ ¬ CapWinIntact dep r q (b / 20)} p))
          + ENNReal.ofReal (((Bs + 1 : ℕ) : ℝ) + Mhi)
              * (∑ b ∈ Finset.range bHi, mInd {q | ¬ BlockSafe dep r q b} p) :=
      hm3.add (measurable_const.mul (hm_sum _ _))
    exact hm4.add (measurable_const.mul (hm_sum _ _))
  refine ⟨F, hm_F, hpt, ?_⟩
  calc ∫⁻ p, F p ∂unifiedMeasure
      ≤ ENNReal.ofReal (((1 / 16 : ℝ) * rOut) * (N : ℝ) + C) :=
        hint_F.trans (ENNReal.ofReal_le_ofReal hreal_bd)
    _ = ENNReal.ofReal ((1 / 16 : ℝ) * rOut) * (N : ℝ≥0∞) + ENNReal.ofReal C := by
        rw [ENNReal.ofReal_add (by positivity) hC_nn,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- **Headline `< 1 / 16` closed-loop mute-rate bound on `UnifiedWorld`:**
under `LocalPlayContract dep lookahead u` and `LocalKnobsContract knobs`, `unifiedSolution`
unconditionally achieves long-run expected muted-sample rate at most
`(1 / 16) * dep.rate * exp maxClockLogRate`. -/
theorem unifiedSolution_local_muted_longRun_le [DecidableEq H] {dep : Deployment H R}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {knobs : UnifiedKnobs ℝ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c)
    (hK : LocalKnobsContract knobs) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs
        (fun r k => if (unifiedSolution dep lookahead c u knobs).plays
          (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
      ∂unifiedMeasure)
    ≤ ENNReal.ofReal ((1 / 16 : ℝ) * dep.rate * Real.exp maxClockLogRate) := by
  set σ := unifiedSolution dep lookahead c u knobs
  set rOut := dep.rate * Real.exp maxClockLogRate
  have hmono : Monotone fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs
        (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
      ∂unifiedMeasure := fun T₁ T₂ h12 => lintegral_mono fun p => by
    unfold World.accruedOutputs; gcongr with r _ k
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_lt_of_le h1 h12))
    · exact zero_le
    · exact le_rfl
  choose Cr hCr_nn hCr_bd using fun r =>
    expected_muted_speaker_le (c := c) hC hw hK r
  set Ctot : ℝ := ∑ r : Fin R, Cr r
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun r _ => hCr_nn r
  have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hC.hR.ne'
  have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  rw [mul_assoc]
  refine longRun_le_of_nat_bound hmono (C := (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal Ctot)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hR_ne0) ENNReal.ofReal_ne_top) fun N => ?_
  choose gr hgr_m hgr_le hgr_int using fun r => hCr_bd r N
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs
        (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k
          = none then (1 : ℝ≥0∞) else 0) ((N : ℝ) + 1)
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, gr r p := fun p => by
    unfold World.accruedOutputs; gcongr with r _; exact hgr_le r p
  calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k
          = none then (1 : ℝ≥0∞) else 0) ((N : ℝ) + 1)
        ∂unifiedMeasure
      ≤ ∫⁻ p, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, gr r p) ∂unifiedMeasure := lintegral_mono hpt
    _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ p, gr r p ∂unifiedMeasure := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
          lp_lintegral_finset_sum Finset.univ fun r _ => hgr_m r]
    _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (ENNReal.ofReal ((1 / 16 : ℝ) * rOut) * (N : ℝ≥0∞)
      + ENNReal.ofReal (Cr r)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hgr_int r) zero_le
    _ = (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * (ENNReal.ofReal ((1 / 16 : ℝ) * rOut) * (N : ℝ≥0∞))
        + ENNReal.ofReal Ctot) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul,
          ← ENNReal.ofReal_sum_of_nonneg fun r _ => hCr_nn r]
    _ = ENNReal.ofReal ((1 / 16 : ℝ) * rOut) * (N : ℝ≥0∞) + (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal Ctot := by
        rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]

/-- **Finite-horizon linear expected muted-sample bound on local `UnifiedWorld`:**
for every real horizon `T ≥ 0`, expected muted outputs up to `T` are bounded by
`(1 / 16) * (dep.rate * exp maxClockLogRate) * T + C` for an explicit finite transient `C < ⊤`. -/
theorem unifiedSolution_local_muted_lintegral_le [DecidableEq H] {dep : Deployment H R}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {knobs : UnifiedKnobs ℝ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c)
    (hK : LocalKnobsContract knobs) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ T : Time, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u knobs).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((1 / 16 : ℝ) * (dep.rate * Real.exp maxClockLogRate))
          * ENNReal.ofReal T + C := by
  set σ := unifiedSolution dep lookahead c u knobs
  set rOut := dep.rate * Real.exp maxClockLogRate
  choose Cr hCr_nn hCr_bd using fun r =>
    expected_muted_speaker_le (c := c) hC hw hK r
  set Ctot : ℝ := ∑ r : Fin R, Cr r
  have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hC.hR.ne'
  have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  refine ⟨(R : ℝ≥0∞)⁻¹ * ENNReal.ofReal Ctot,
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hR_ne0)) ENNReal.ofReal_lt_top,
    fun T hT => ?_⟩
  set N : ℕ := Nat.floor T
  have hT_le : T ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one T).le
  have hN_le : (N : ℝ) ≤ T := Nat.floor_le hT
  choose gr hgr_m hgr_le hgr_int using fun r => hCr_bd r N
  have hmono : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs
          (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k
            = none then (1 : ℝ≥0∞) else 0) T
        ≤ (unifiedWorld dep p).accruedOutputs
            (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k
              = none then (1 : ℝ≥0∞) else 0) ((N : ℝ) + 1) := fun p => by
    unfold World.accruedOutputs; gcongr with r _ k
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_lt_of_le h1 hT_le))
    · exact zero_le
    · exact le_rfl
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs
        (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k
          = none then (1 : ℝ≥0∞) else 0) ((N : ℝ) + 1)
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, gr r p := fun p => by
    unfold World.accruedOutputs; gcongr with r _; exact hgr_le r p
  calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k
          = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure
      ≤ ∫⁻ p, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, gr r p) ∂unifiedMeasure :=
        lintegral_mono fun p => (hmono p).trans (hpt p)
    _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ p, gr r p ∂unifiedMeasure := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
          lp_lintegral_finset_sum Finset.univ fun r _ => hgr_m r]
    _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (ENNReal.ofReal ((1 / 16 : ℝ) * rOut) * (N : ℝ≥0∞)
          + ENNReal.ofReal (Cr r)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hgr_int r) zero_le
    _ = (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * (ENNReal.ofReal ((1 / 16 : ℝ) * rOut) * (N : ℝ≥0∞))
          + ENNReal.ofReal Ctot) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_sum_of_nonneg fun r _ => hCr_nn r]
    _ = ENNReal.ofReal ((1 / 16 : ℝ) * rOut) * (N : ℝ≥0∞)
          + (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal Ctot := by
        rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
    _ ≤ ENNReal.ofReal ((1 / 16 : ℝ) * rOut) * ENNReal.ofReal T
          + (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal Ctot := by
        gcongr; rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hN_le

/-- **Strict separation beating `CodedSolution.silence` on local `UnifiedWorld`:**
under `LocalPlayContract`, whenever `unifiedSharpCeiling ... (1 / 16) < silenceFloor`,
`unifiedSolution` strictly beats `CodedSolution.silence`. -/
theorem unifiedSolution_local_strictly_beats_silence [DecidableEq H] {dep : Deployment H R}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {knobs : UnifiedKnobs ℝ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c) (hK : LocalKnobsContract knobs)
    (hstrict : unifiedSharpCeiling dep lookahead c u knobs (1 / 16)
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    (unifiedSolution dep lookahead c u knobs).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      < (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost
          unifiedMeasure (unifiedWorld dep) lookahead c :=
  unifiedSolution_strictly_beats_silence_of_muteRate dep lookahead c hC.hu_nonneg
    (by linarith [hC.hu_le]) hK.hvalid (by norm_num) hC.hR
    (by rw [← mul_assoc]; exact unifiedSolution_local_muted_longRun_le hC hw hK) hstrict

/-- **Formal refutation of `CodedSolution.silence` on local `UnifiedWorld`:**
under `LocalPlayContract`, `LocalWeightOk c`, `LocalKnobsContract knobs`, and `2 * U < silenceFloor`
(strict inequality),
`unifiedSolution` satisfies `UnifiedOptimalWithin dep lookahead c u (U - F)` while
`CodedSolution.silence` provably fails it. -/
theorem not_unifiedOptimalWithin_silence [Fintype H] [DecidableEq H] {dep : Deployment H R}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {knobs : UnifiedKnobs ℝ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c) (hK : LocalKnobsContract knobs)
    (h2lt : 2 * unifiedSharpCeiling dep lookahead c u knobs (1 / 16)
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    let U := unifiedSharpCeiling dep lookahead c u knobs (1 / 16)
    let F := unifiedNonGaugeFloor dep c u
    UnifiedOptimalWithin dep lookahead c u (U - F)
        (unifiedSolution dep lookahead c u knobs)
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
          (CodedSolution.silence : CodedSolution H R Unit) :=
  unifiedSolution_nonTrivial_optimal_refutes_silence dep lookahead c hC.hu_nonneg
    (by linarith [hC.hu_le]) hK.hvalid (by norm_num) hC.hR
    (by rw [← mul_assoc]; exact unifiedSolution_local_muted_longRun_le hC hw hK) h2lt

/-- **Concrete zero-hypothesis separation and silence refutation witness** on `48 kHz` local
audio hardware (`localAudioWitnessDep`), parametric in `knobs`, strictly beating
`CodedSolution.silence` by `> 2×`. -/
theorem exists_local_strictly_beats_and_refutes_silence {knobs : UnifiedKnobs ℝ}
    (hK : LocalKnobsContract knobs) :
    let dep := localAudioWitnessDep
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c : Weights := ⟨0, 0, 0, 0, 1, 0⟩
    let u : ℝ := 1 / 500
    let σ := unifiedSolution dep lookahead c u knobs
    let U := unifiedSharpCeiling dep lookahead c u knobs (1 / 16)
    let F := unifiedNonGaugeFloor dep c u
    σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
        < (CodedSolution.silence : CodedSolution Unit 1 Unit).leastExpectedCost
            unifiedMeasure (unifiedWorld dep) lookahead c
      ∧ UnifiedOptimalWithin dep lookahead c u (U - F) σ
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
          (CodedSolution.silence : CodedSolution Unit 1 Unit) := by
  intro dep lookahead c u σ U F
  have hC : LocalPlayContract dep lookahead u := by
    refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;> (dsimp [dep, localAudioWitnessDep, lookahead]; norm_num)
  have h2lt : 2 * U < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) := by
    set rOut := dep.rate * Real.exp maxClockLogRate
    have hrOut_pos : 0 < rOut := mul_pos dep.rate_pos (Real.exp_pos _)
    have he1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    have hU_eq : U = ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u + 1 / 4) * rOut) := by
      dsimp only [U, c, unifiedSharpCeiling]
      simp only [ENNReal.coe_zero, zero_mul, zero_add, add_zero, ENNReal.coe_one, one_mul]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_add (mul_nonneg (by dsimp only [u]; linarith [he1]) hrOut_pos.le)
          (by positivity)]
      congr 1; ring
    have h2U : 2 * U = ENNReal.ofReal (2 * (Real.exp (2 * maxClockLogRate) - 1 + u + 1 / 4)
        * rOut) := by
      rw [hU_eq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    rw [h2U]
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos (mul_pos (by dsimp [c]; norm_num) dep.rate_pos)
      (Real.exp_pos _))).mpr ?_
    have hek : Real.exp maxClockLogRate ≤ 10006 / 10000 := by
      have h := exp_emk_bounds.2.1; rw [certChecks.2.2.2.1] at h; unfold zToR zScale at h; linarith
    have he2k : Real.exp (2 * maxClockLogRate) ≤ 1002 / 1000 := by
      have h := exp_emk_bounds.2.2.2
      have h1 : e2kZ ≤ 100200000 := by decide +kernel
      have h1R : zToR e2kZ ≤ 1002 / 1000 := by
        unfold zToR zScale
        have h' : (e2kZ : ℝ) ≤ 100200000 := by exact_mod_cast h1
        norm_num; linarith
      linarith
    have hemk : 999 / 1000 ≤ Real.exp (-maxClockLogRate) := by
      have h := exp_emk_bounds.1
      have h1 : 99900000 ≤ emkZ := by decide +kernel
      have h1R : 999 / 1000 ≤ zToR emkZ := by
        unfold zToR zScale
        have h' : (99900000 : ℝ) ≤ (emkZ : ℝ) := by exact_mod_cast h1
        norm_num; linarith
      linarith
    have hmul : 2 * (Real.exp (2 * maxClockLogRate) - 1 + u + 1 / 4) * Real.exp maxClockLogRate
        < Real.exp (-maxClockLogRate) := by
      have hpos : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 + u + 1 / 4 := by dsimp [u]; linarith
      have h1 := mul_le_mul (show 2 * (Real.exp (2 * maxClockLogRate) - 1 + u + 1 / 4)
          ≤ 2 * (1002 / 1000 - 1 + 1 / 500 + 1 / 4) by dsimp [u]; linarith)
        hek (Real.exp_pos _).le (by linarith)
      linarith
    dsimp only [rOut, c]; simp only [NNReal.coe_one, one_mul]
    nlinarith [dep.rate_pos]
  have h1lt : U < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) :=
    lt_of_le_of_lt (by
      have : (1 : ℝ≥0∞) * U ≤ 2 * U := mul_le_mul_of_nonneg_right (by norm_num) zero_le
      rwa [one_mul] at this) h2lt
  exact ⟨unifiedSolution_local_strictly_beats_silence hC (Or.inl rfl) hK h1lt,
    not_unifiedOptimalWithin_silence hC (Or.inl rfl) hK h2lt⟩

/-- Concrete `48 kHz` / `168`-sample (`3.5 ms`) local **two-speaker** witness deployment
(`R = 2`, active pairwise `syncCost`). -/
def localTwoSpeakerWitnessDep : Deployment Unit 2 where
  rate := 48000
  rate_pos := by norm_num
  sender := ()
  host := fun _ => ()
  hosts_covered := fun h => Or.inl (Subsingleton.elim h ())
  device := fun r => r
  device_idem := fun _ => rfl
  device_host := fun _ => rfl
  devBlockSize := fun _ => 168
  devBlockSize_pos := fun _ => by decide
  speakerLead := fun _ => 1 / 400
  speakerLead_pos := fun _ => by norm_num
  captureBuffer := 6000
  captureBuffer_pos := by decide
  messages := 500
  messages_pos := by decide
  frames := 48000
  frames_pos := by decide

/-- Canonical all-6-nonzero objective weights (`c.sync = 1`, `c.latency = 1 / 5000`,
`c.tracking = 1`, `c.roughness = 1`, `c.missed = 1`, `c.discontinuities = 1`). -/
def allSixLocalWeights : Weights := ⟨1, 1 / 5000, 1, 1, 1, 1⟩

theorem allSixLocalWeights_ok : LocalWeightOk allSixLocalWeights := by
  right; refine ⟨by dsimp [allSixLocalWeights]; norm_num, ?_⟩
  dsimp [allSixLocalWeights]; norm_num

theorem unifiedLocalTightCeiling_all6_lt_half_silence {R : ℕ}
    (dep : Deployment Unit R) (hR : 0 < R) (hR2 : R ≤ 2)
    (hrate : dep.rate = 48000) (hbs : ∀ d, dep.devBlockSize d = 168)
    (hlead : ∀ r, dep.speakerLead r = 1 / 400) (hcb : dep.captureBuffer = 6000)
    {knobs : UnifiedKnobs ℝ} (hK : LocalKnobsContract knobs) (hcd_hi : knobs.clampDur ≤ 1 / 2) :
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c := allSixLocalWeights
    let u : ℝ := 1 / 500
    2 * unifiedLocalTightCeiling dep lookahead c u knobs (1 / 16)
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) := by
  intro lookahead c u
  set L := unifiedLocalHardLatencyCap dep lookahead c u knobs
  set rOut := dep.rate * Real.exp maxClockLogRate
  set rr := unifiedTightRoughRate dep lookahead c u knobs (1 / 16)
  have hek : Real.exp maxClockLogRate ≤ 10006 / 10000 := by
    have h := exp_emk_bounds.2.1; rw [certChecks.2.2.2.1] at h; unfold zToR zScale at h; linarith
  have he2k : Real.exp (2 * maxClockLogRate) ≤ 10011 / 10000 := by
    have h := exp_emk_bounds.2.2.2
    have h1 : e2kZ ≤ 100110000 := by decide +kernel
    have h1R : zToR e2kZ ≤ 10011 / 10000 := by
      unfold zToR zScale; have h' : (e2kZ : ℝ) ≤ 100110000 := by exact_mod_cast h1
      norm_num; linarith
    linarith
  have he2k_ge : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hem2k : 999 / 1000 ≤ Real.exp (-(2 * maxClockLogRate)) := by
    have h := Real.add_one_le_exp (-(2 * maxClockLogRate))
    unfold maxClockLogRate at h ⊢; linarith
  have hemk : 999 / 1000 ≤ Real.exp (-maxClockLogRate) := by
    have h := exp_emk_bounds.1
    have h1 : 99900000 ≤ emkZ := by decide +kernel
    have h1R : 999 / 1000 ≤ zToR emkZ := by
      unfold zToR zScale; have h' : (99900000 : ℝ) ≤ (emkZ : ℝ) := by exact_mod_cast h1
      norm_num; linarith
    linarith
  have he1_lt3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he5k : Real.exp (5 * maxClockLogRate) ≤ 3 :=
    (Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num)).trans he1_lt3
  have he11k : Real.exp (11 * maxClockLogRate) ≤ 3 :=
    (Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num)).trans he1_lt3
  have hrOut_le : rOut ≤ 48029 := by
    dsimp only [rOut]; rw [hrate]; linarith
  have hL_pos : 0 < L := unifiedLocalHardLatencyCap_pos dep lookahead c u hK.hvalid
  have hL_le : L ≤ 431 / 10 := by
    dsimp only [L]; unfold unifiedLocalHardLatencyCap unifiedHostHardLatencyCap
      unifiedHostCapRefLagCap depMaxLeadBlock UnifiedConfig.capBufDur UnifiedConfig.blockDur
      UnifiedConfig.capBlock UnifiedConfig.ofDeployment
    simp only [↓reduceIte, hlead, hbs, hrate, hcb]
    have hmax1 : max 1 168 = 168 := by decide
    have hageS : (paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack = 11 :=
      hK.hageSum
    have hpr : (physRateBound : ℝ) = 10006 / 10000 := rfl
    rw [hmax1, hageS, hpr]
    have hsum_le : ∑ _r : Fin R, Real.exp maxClockLogRate * ((1 / 400 : ℝ) + (168 : ℝ) / 48000)
        ≤ 2 * (10006 / 10000 * ((1 / 400 : ℝ) + (168 : ℝ) / 48000)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hR_le : (R : ℝ) ≤ 2 := by exact_mod_cast hR2
      have hterm : Real.exp maxClockLogRate * ((1 / 400 : ℝ) + (168 : ℝ) / 48000)
          ≤ 10006 / 10000 * ((1 / 400 : ℝ) + (168 : ℝ) / 48000) := by nlinarith
      nlinarith [Real.exp_pos maxClockLogRate]
    nlinarith [Real.exp_pos maxClockLogRate]
  have htgt_sq_le : unifiedTargetSqMoment ≤ 1 := by
    unfold unifiedTargetSqMoment
    have h1 : 2 * (Real.log (1 / 20) + 1 / 2) + (7 / 10 : ℝ) ^ 2 / 2
        = 2 * Real.log (1 / 20) + 249 / 200 := by ring
    rw [h1, Real.exp_add,
      show 2 * Real.log (1 / 20) = ((2 : ℕ) : ℝ) * Real.log (1 / 20) by norm_num,
      Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have he2 : Real.exp (249 / 200) ≤ 9 := by
      have hle : Real.exp (249 / 200) ≤ Real.exp (1 + 1) := Real.exp_le_exp.mpr (by norm_num)
      rw [Real.exp_add] at hle; nlinarith [Real.exp_pos (1 : ℝ)]
    linarith
  have hcp_le : unifiedContPaceCap dep lookahead c u knobs ≤ 4 / 48000 := by
    unfold unifiedContPaceCap
    set up := paramsOfDeployment dep lookahead c u knobs
    have hmaxB : depMaxOutBlock dep ≤ 168 := by
      unfold depMaxOutBlock; refine Finset.sup_le fun r _ => by rw [hbs]
    have hmaxBR : (depMaxOutBlock dep : ℝ) ≤ 168 := by exact_mod_cast hmaxB
    have hgain : up.base.gain ≤ 9 / (2 * 48000) ∧ up.base.gainE ≤ 3 / (48000 * 48000)
        ∧ 0 ≤ up.base.gain ∧ 0 ≤ up.base.gainE := by
      dsimp only [up, paramsOfDeployment, deriveUnifiedParams,
        UnifiedConfig.ofDeployment, deriveLqrGains,
        ObjectiveWeights.ofWeights, c, allSixLocalWeights]
      rw [hrate]
      have hcond : (0 : ℝ) < (1 : ℝ) ∧ (0 : ℝ) < (1 : ℝ) + (1 : ℝ) ∧ (0 : ℝ) < 48000 := by
        norm_num
      simp only [NNReal.coe_one, hcond, and_self, ↓reduceIte]
      set a2 : ℝ := Real.sqrt (((1 : ℝ) + 1) / 1) / (48000 * 48000)
      have ha2_nn : 0 ≤ a2 := by dsimp only [a2]; positivity
      have ha2_le : a2 ≤ 2 / (48000 * 48000) := by
        dsimp only [a2]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        have hsq : Real.sqrt (((1 : ℝ) + 1) / 1) ≤ Real.sqrt (2 ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num)
        rwa [Real.sqrt_sq (by norm_num)] at hsq
      set y0 : ℝ := (a2 + Real.sqrt (a2 * a2 + 16)) / 2
      have hy0_nn : 0 ≤ y0 := by dsimp only [y0]; positivity
      have hy0_le : y0 ≤ 3 := by
        have hsq : Real.sqrt (a2 * a2 + 16) ≤ Real.sqrt (5 ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        rw [Real.sqrt_sq (by norm_num)] at hsq
        dsimp only [y0]; linarith
      set s0 : ℝ := Real.sqrt (a2 * y0)
      have hs0_nn : 0 ≤ s0 := Real.sqrt_nonneg _
      have hs0_le_y0 : s0 ≤ y0 := by
        have ha2_le_y0 : a2 ≤ y0 := by
          have : a2 ≤ Real.sqrt (a2 * a2 + 16) := by
            calc a2 = Real.sqrt (a2 ^ 2) := (Real.sqrt_sq ha2_nn).symm
              _ ≤ Real.sqrt (a2 * a2 + 16) := Real.sqrt_le_sqrt (by nlinarith)
          dsimp only [y0]; linarith
        calc s0 = Real.sqrt (a2 * y0) := rfl
          _ ≤ Real.sqrt (y0 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = y0 := Real.sqrt_sq hy0_nn
      have hs0_le : s0 ≤ 3 / 48000 := by
        have hsq : s0 ≤ Real.sqrt ((3 / 48000 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq (by norm_num)] at hsq
      set d0 : ℝ := (y0 - s0) / 2
      have hd0_nn : 0 ≤ d0 := by dsimp only [d0]; linarith
      have hd0_le : d0 ≤ 3 / 2 := by dsimp only [d0]; linarith
      refine ⟨by nlinarith, by nlinarith, mul_nonneg hd0_nn hs0_nn, mul_nonneg ha2_nn hd0_nn⟩
    have hu_eq : u = 1 / 500 := rfl
    rw [hrate, hu_eq]
    nlinarith [hgain.1, hgain.2.1, hgain.2.2.1, hgain.2.2.2, hcd_hi, hK.hvalid.clampDur_nonneg]
  have hcp_nn : 0 ≤ unifiedContPaceCap dep lookahead c u knobs := by
    unfold unifiedContPaceCap
    set up := paramsOfDeployment dep lookahead c u knobs
    have hg : 0 ≤ up.base.gain ∧ 0 ≤ up.base.gainE := by
      dsimp only [up, paramsOfDeployment, deriveUnifiedParams,
        UnifiedConfig.ofDeployment, deriveLqrGains,
        ObjectiveWeights.ofWeights, c, allSixLocalWeights]
      rw [hrate]
      have hcond : (0 : ℝ) < (1 : ℝ) ∧ (0 : ℝ) < (1 : ℝ) + (1 : ℝ) ∧ (0 : ℝ) < 48000 := by
        norm_num
      simp only [NNReal.coe_one, hcond, and_self, ↓reduceIte]
      set a2 : ℝ := Real.sqrt (((1 : ℝ) + 1) / 1) / (48000 * 48000)
      have ha2_nn : 0 ≤ a2 := by dsimp only [a2]; positivity
      set y0 : ℝ := (a2 + Real.sqrt (a2 * a2 + 16)) / 2
      have hy0_nn : 0 ≤ y0 := by dsimp only [y0]; positivity
      have hs0_le_y0 : Real.sqrt (a2 * y0) ≤ y0 := by
        have ha2_le_y0 : a2 ≤ y0 := by
          have : a2 ≤ Real.sqrt (a2 * a2 + 16) := by
            calc a2 = Real.sqrt (a2 ^ 2) := (Real.sqrt_sq ha2_nn).symm
              _ ≤ Real.sqrt (a2 * a2 + 16) := Real.sqrt_le_sqrt (by nlinarith)
          dsimp only [y0]; linarith
        calc Real.sqrt (a2 * y0) ≤ Real.sqrt (y0 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = y0 := Real.sqrt_sq hy0_nn
      exact ⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _), mul_nonneg ha2_nn (by linarith)⟩
    have hcd_nn : 0 ≤ knobs.clampDur := hK.hvalid.clampDur_nonneg
    exact add_nonneg (mul_nonneg hg.2 (by rw [hrate]; dsimp only [u]; positivity))
      (mul_nonneg hg.1 (by dsimp only [u]; norm_num))
  have hrr_le : rr ≤ 5700 := by
    dsimp only [rr]; unfold unifiedTightRoughRate unifiedJumpRoughCap
    set cp := unifiedContPaceCap dep lookahead c u knobs
    have hcp_sq : cp ^ 2 ≤ (4 / 48000 : ℝ) ^ 2 := pow_le_pow_left₀ hcp_nn hcp_le 2
    have hterm1 : 2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2 * rOut ≤ 100 := by
      have h1 : 2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
          ≤ 2 * 48000 * 3 * (4 / 48000) ^ 2 := by
        rw [hrate]; nlinarith [Real.exp_pos (5 * maxClockLogRate), sq_nonneg cp]
      have h2 := mul_le_mul h1 hrOut_le (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
        (by norm_num)
      linarith
    have hterm2 : 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
          * ((R : ℝ) / 10 ^ 10) / dep.rate * rOut ≤ 1 := by
      have hR_le : (R : ℝ) ≤ 2 := by exact_mod_cast hR2
      have h1 : 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) * ((R : ℝ) / 10 ^ 10)
          ≤ 200 * (1 + 1 / 500) ^ 2 * 3 * (2 / 10 ^ 10) := by
        dsimp only [u]; nlinarith [Real.exp_pos (11 * maxClockLogRate)]
      have hdiv : 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
            * ((R : ℝ) / 10 ^ 10) / dep.rate
          ≤ (200 * (1 + 1 / 500) ^ 2 * 3 * (2 / 10 ^ 10)) / 48000 := by
        rw [hrate]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      have h2 := mul_le_mul hdiv hrOut_le (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
        (by norm_num)
      linarith
    have hj_diff : 0 ≤ (1 + u) * Real.exp (2 * maxClockLogRate)
          - (1 - u) * Real.exp (-(2 * maxClockLogRate))
        ∧ (1 + u) * Real.exp (2 * maxClockLogRate)
            - (1 - u) * Real.exp (-(2 * maxClockLogRate)) ≤ 62 / 10000 := by
      have hneg1 : Real.exp (-(2 * maxClockLogRate)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by unfold maxClockLogRate; norm_num)
      dsimp only [u]; constructor <;> nlinarith
    have hj_sq : ((1 + u) * Real.exp (2 * maxClockLogRate)
          - (1 - u) * Real.exp (-(2 * maxClockLogRate))) ^ 2 ≤ (62 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hj_diff.1 hj_diff.2 2
    have hterm3 : ((1 + u) * Real.exp (2 * maxClockLogRate)
          - (1 - u) * Real.exp (-(2 * maxClockLogRate))) ^ 2
        * dep.rate * Real.exp maxClockLogRate * (1 / 16 * rOut) ≤ 5599 := by
      have h1 : ((1 + u) * Real.exp (2 * maxClockLogRate)
            - (1 - u) * Real.exp (-(2 * maxClockLogRate))) ^ 2 * dep.rate * Real.exp maxClockLogRate
          ≤ (62 / 10000 : ℝ) ^ 2 * 48029 := by
        have hmul_r : dep.rate * Real.exp maxClockLogRate ≤ 48029 := hrOut_le
        rw [mul_assoc]
        exact mul_le_mul hj_sq hmul_r (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
          (by norm_num)
      have h2 := mul_le_mul h1 (show (1 / 16 : ℝ) * rOut ≤ 1 / 16 * 48029 by linarith)
        (by positivity) (by norm_num)
      linarith
    have hrew : (2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
          + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
            * ((R : ℝ) / 10 ^ 10) / dep.rate) * rOut
        = 2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2 * rOut
          + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
            * ((R : ℝ) / 10 ^ 10) / dep.rate * rOut := by ring
    dsimp only
    rw [show -2 * maxClockLogRate = -(2 * maxClockLogRate) by ring]
    linarith [hrew, hterm1, hterm2, hterm3]
  have hsync_coeff : 2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ) ≤ 1 := by
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
    rw [div_le_one hRpos]
    have h1 : 2 * (R - 1) ≤ R := by omega
    exact_mod_cast h1
  have hU_le : unifiedLocalTightCeiling dep lookahead c u knobs (1 / 16)
      ≤ ENNReal.ofReal 21000 := by
    unfold unifiedLocalTightCeiling
    have hc_sync : (c.sync : ℝ≥0∞) = ENNReal.ofReal 1 := by simp [c, allSixLocalWeights]
    have hc_lat : (c.latency : ℝ≥0∞) = ENNReal.ofReal (1 / 5000) := by
      dsimp only [c, allSixLocalWeights]
      rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; congr 1
    have hc_trk : (c.tracking : ℝ≥0∞) = ENNReal.ofReal 1 := by simp [c, allSixLocalWeights]
    have hc_rgh : (c.roughness : ℝ≥0∞) = ENNReal.ofReal 1 := by simp [c, allSixLocalWeights]
    have hc_mis : (c.missed : ℝ≥0∞) = ENNReal.ofReal 1 := by simp [c, allSixLocalWeights]
    have hc_dis : (c.discontinuities : ℝ≥0∞) = ENNReal.ofReal 1 := by simp [c, allSixLocalWeights]
    rw [hc_sync, hc_lat, hc_trk, hc_rgh, hc_mis, hc_dis]
    have hL2 : L ^ 2 ≤ (431 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le 2
    have h1 : ENNReal.ofReal 1 * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
        ≤ ENNReal.ofReal 1860 := by
      rw [ENNReal.ofReal_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg L])
    have h2 : ENNReal.ofReal (1 / 5000) * ENNReal.ofReal L ≤ ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h3 : ENNReal.ofReal 1 * (ENNReal.ofReal (2 * L ^ 2)
          + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)
        ≤ ENNReal.ofReal 3720 := by
      rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by norm_num) unifiedTargetSqMoment_pos.le)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have h4 : ENNReal.ofReal 1 * ENNReal.ofReal rr ≤ ENNReal.ofReal 5700 := by
      rw [ENNReal.ofReal_one, one_mul]; exact ENNReal.ofReal_le_ofReal hrr_le
    have h5 : ENNReal.ofReal 1 * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut)
          + ENNReal.ofReal 2 * ENNReal.ofReal (1 / 16 * rOut))
        ≤ ENNReal.ofReal 6200 := by
      rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by dsimp only [u]; linarith) (by positivity))
          (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hα_le : Real.exp (2 * maxClockLogRate) - 1 + u ≤ 31 / 10000 := by
        dsimp only [u]; linarith
      have hm1 := mul_le_mul hα_le hrOut_le (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
        (by norm_num)
      linarith
    have h6 : ENNReal.ofReal 1 * ENNReal.ofReal (1 / 16 * rOut) ≤ ENNReal.ofReal 3010 := by
      rw [ENNReal.ofReal_one, one_mul]; exact ENNReal.ofReal_le_ofReal (by linarith)
    calc _ ≤ ENNReal.ofReal 1860 + ENNReal.ofReal 1 + ENNReal.ofReal 3720 + ENNReal.ofReal 5700
            + ENNReal.ofReal 6200 + ENNReal.ofReal 3010 :=
              add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5) h6
      _ = ENNReal.ofReal (1860 + 1 + 3720 + 5700 + 6200 + 3010) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      _ ≤ ENNReal.ofReal 21000 := ENNReal.ofReal_le_ofReal (by norm_num)
  calc 2 * unifiedLocalTightCeiling dep lookahead c u knobs (1 / 16)
      ≤ 2 * ENNReal.ofReal 21000 := mul_le_mul_of_nonneg_left hU_le zero_le
    _ = ENNReal.ofReal 42000 := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) := by
          have hcm : (0 : ℝ) < (c.missed : ℝ) := by dsimp [c, allSixLocalWeights]; norm_num
          refine (ENNReal.ofReal_lt_ofReal_iff
            (mul_pos (mul_pos hcm dep.rate_pos) (Real.exp_pos _))).mpr ?_
          dsimp only [c, allSixLocalWeights]; rw [NNReal.coe_one, one_mul, hrate]; linarith

/-- **All-6-nonzero zero-hypothesis silence refutation on `48 kHz` local audio (`R = 1`):**
with all 6 objective weights strictly positive (`c = ⟨1, 1 / 5000, 1, 1, 1, 1⟩`), `unifiedSolution`
strictly beats `CodedSolution.silence`, satisfies `UnifiedOptimalWithin` with tight margin `U - F`,
and formally refutes `CodedSolution.silence` on the exact same certificate. -/
theorem exists_local_all6_strictly_beats_and_refutes_silence {knobs : UnifiedKnobs ℝ}
    (hK : LocalKnobsContract knobs) (hcd_hi : knobs.clampDur ≤ 1 / 2) :
    let dep := localAudioWitnessDep
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c := allSixLocalWeights
    let u : ℝ := 1 / 500
    let σ := unifiedSolution dep lookahead c u knobs
    let U := unifiedLocalTightCeiling dep lookahead c u knobs (1 / 16)
    let F := unifiedNonGaugeFloor dep c u
    σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
        < (CodedSolution.silence : CodedSolution Unit 1 Unit).leastExpectedCost
            unifiedMeasure (unifiedWorld dep) lookahead c
      ∧ UnifiedOptimalWithin dep lookahead c u (U - F) σ
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
          (CodedSolution.silence : CodedSolution Unit 1 Unit) := by
  intro dep lookahead c u σ U F
  have hC : LocalPlayContract dep lookahead u := by
    refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;> (dsimp [dep, localAudioWitnessDep, lookahead]; norm_num)
  have hmute := unifiedSolution_local_muted_longRun_le (c := c) (knobs := knobs)
    hC allSixLocalWeights_ok hK
  exact unifiedSolution_nonTrivial_optimal_refutes_silence_local_tight dep lookahead c
    hC.hu_nonneg (by dsimp [u]; norm_num) hK.hvalid (by norm_num) hC.hR hC.hlocal
    (by rwa [← mul_assoc])
    (unifiedLocalTightCeiling_all6_lt_half_silence dep (by decide) (by decide) rfl
      (fun _ => rfl) (fun _ => rfl) rfl hK hcd_hi)

/-- **All-6-nonzero zero-hypothesis silence refutation on `48 kHz` TWO-SPEAKER local audio
(`R = 2`, active `c.sync = 1`):** proves strict beating of `Silence`, `UnifiedOptimalWithin`, and
formal refutation of `Silence` with ALL 6 objective weights strictly positive simultaneously. -/
theorem exists_local_two_speaker_all6_refutes_silence {knobs : UnifiedKnobs ℝ}
    (hK : LocalKnobsContract knobs) (hcd_hi : knobs.clampDur ≤ 1 / 2) :
    let dep := localTwoSpeakerWitnessDep
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c := allSixLocalWeights
    let u : ℝ := 1 / 500
    let σ := unifiedSolution dep lookahead c u knobs
    let U := unifiedLocalTightCeiling dep lookahead c u knobs (1 / 16)
    let F := unifiedNonGaugeFloor dep c u
    σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
        < (CodedSolution.silence : CodedSolution Unit 2 Unit).leastExpectedCost
            unifiedMeasure (unifiedWorld dep) lookahead c
      ∧ UnifiedOptimalWithin dep lookahead c u (U - F) σ
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
          (CodedSolution.silence : CodedSolution Unit 2 Unit) := by
  intro dep lookahead c u σ U F
  have hC : LocalPlayContract dep lookahead u := by
    refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;>
      (dsimp [dep, localTwoSpeakerWitnessDep, lookahead]; norm_num)
  have hmute := unifiedSolution_local_muted_longRun_le (c := c) (knobs := knobs)
    hC allSixLocalWeights_ok hK
  exact unifiedSolution_nonTrivial_optimal_refutes_silence_local_tight dep lookahead c
    hC.hu_nonneg (by dsimp [u]; norm_num) hK.hvalid (by norm_num) hC.hR hC.hlocal
    (by rwa [← mul_assoc])
    (unifiedLocalTightCeiling_all6_lt_half_silence dep (by decide) (by decide) rfl
      (fun _ => rfl) (fun _ => rfl) rfl hK hcd_hi)

end ExpectedMutedAndHeadlines

end Unisono.Solutions.Adaptive.Unified
