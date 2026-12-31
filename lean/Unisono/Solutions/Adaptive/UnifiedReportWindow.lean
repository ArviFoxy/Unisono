-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightDevSharp

/-!
# Maximum timestamp error in a report window

All reports in one host regime share a scale draw. A weighted Young
inequality lets us charge the scale once per touched regime. The two
bounds use the same window, including any changes of regime during it.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming Unisono.Spec.Processes
open Unisono.Solutions.Adaptive.Unified (lintegral_unified_regimeExp_eq fp_measurable_hostRegime)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [law : WorldPrior ℝ]

theorem reportWindowSixth_real (W : ℝ) : reportWindowSixth W =
    min (reportTiltedSixth (6 : ℝ))
      (((1 + fpHostSwRateMean * W) * Real.exp ((2 * law.report.logSd)^2 / 2))^2 *
        reportTiltedSixth 2) := by
  have two : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  have six : (sQ 6 1 : ℝ) = 6 := by change ((6 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 6; norm_num
  unfold reportWindowSixth reportScaleMoment
  rw [regimeCountMoments_real, two, six]
  simp only [sq]
  rfl

theorem reportWindowSixth_pos [TimingSupport law] {W : ℝ} (hW : 0 ≤ W) :
    0 < reportWindowSixth W := by
  rw [reportWindowSixth_real]
  have := fpHostSwRateMean_nonneg
  exact lt_min (reportTiltedSixth_pos _) (mul_pos (by positivity) (reportTiltedSixth_pos _))

local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure (UnifiedSpace H R))

private theorem regime_mono (h : H) (p : U) :
    Monotone (PathSample.hostRegime (extractHyper p.1) h) := by
  intro a b hab
  unfold PathSample.hostRegime regimeIdx
  exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left hab
    (PathSample.logNorm_pos _ _ _).le))

private theorem measurable_reportWeight (dep : Deployment H R) (x : Option (Fin R)) (q : ℝ)
    {t : U → Time} (ht : Measurable t) :
    Measurable fun p => reportWeight dep x q (t p) p := by
  have hs : Measurable fun y : ℤ × HyperSpace H R =>
      y.2 (.devRegimeParam x DeviceDraw.reportScale y.1) :=
    measurable_from_prod_countable_right fun m =>
      measurable_pi_apply (HyperCoord.devRegimeParam x DeviceDraw.reportScale m : HyperCoord H R)
  have hm := fp_measurable_hostRegime (PathSample.devHost dep x) ht
  exact Real.measurable_exp.comp (measurable_const.mul (hs.comp (hm.prodMk measurable_fst)))

private def regimeIndicator (lo hi : U → ℤ) (m : ℤ) (p : U) : ℝ≥0∞ :=
  if m ∈ Finset.Icc (lo p) (hi p) then 1 else 0

omit law in
private theorem regimeIndicator_count {lo hi : U → ℤ} (p : U) (hle : lo p ≤ hi p) :
    ∑' m, regimeIndicator lo hi m p =
      ENNReal.ofReal 1 + ENNReal.ofReal ((hi p - lo p : ℤ) : ℝ) := by
  rw [tsum_eq_sum (f := fun m => regimeIndicator lo hi m p) (s := Finset.Icc (lo p) (hi p))
    (fun m hm => by simp only [regimeIndicator, hm, ↓reduceIte])]
  rw [Finset.sum_congr rfl (f := fun m => regimeIndicator lo hi m p)
    (g := fun _ => (1 : ℝ≥0∞)) (fun _ hm => by simp only [regimeIndicator, hm, ↓reduceIte]),
    Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_add zero_le_one (by exact_mod_cast sub_nonneg.mpr hle)]
  have hc : ((hi p + 1 - lo p).toNat : ℝ) = ((hi p + 1 - lo p : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ hi p + 1 - lo p by omega)
  rw [hc]
  push_cast
  congr 1
  ring


/-- Integrate only the scale marks selected by the two endpoint regimes.
The endpoints can depend on the clocks but cannot read these marks. -/
private theorem reportScale_sum (x : Option (Fin R)) {lo hi : U → ℤ}
    (hlo : Measurable lo) (hhi : Measurable hi)
    (hind : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.reportScale m, θ₁ c = θ₂ c) →
      (lo (θ₁, ω), hi (θ₁, ω)) = (lo (θ₂, ω), hi (θ₂, ω))) :
    ∫⁻ p, ∑' m, regimeIndicator lo hi m p * ENNReal.ofReal
        (Real.exp (2 * law.report.logSd * p.1 (.devRegimeParam x DeviceDraw.reportScale m))) ∂μ =
      (∫⁻ p, ∑' m, regimeIndicator lo hi m p ∂μ) *
        ENNReal.ofReal (Real.exp ((2 * law.report.logSd)^2 / 2)) := by
  let Y := fun (m : ℤ) (p : U) => ENNReal.ofReal
    (Real.exp (2 * law.report.logSd * p.1 (.devRegimeParam x DeviceDraw.reportScale m)))
  have hm (m) : Measurable (regimeIndicator lo hi m) := by
    unfold regimeIndicator
    simp only [Finset.mem_Icc]
    exact Measurable.ite ((measurableSet_le hlo measurable_const).inter
      (measurableSet_le measurable_const hhi)) measurable_const measurable_const
  have hY (m) : Measurable (Y m) := by
    have h : Measurable fun p : U => p.1 (.devRegimeParam x DeviceDraw.reportScale m) :=
      (measurable_pi_apply (HyperCoord.devRegimeParam x DeviceDraw.reportScale m : HyperCoord H R)).comp
        measurable_fst
    exact (Real.measurable_exp.comp (measurable_const.mul h)).ennreal_ofReal
  have hprod (m) : Measurable fun p => regimeIndicator lo hi m p * Y m p :=
    (hm m).mul (hY m)
  change (∫⁻ p, ∑' m, regimeIndicator lo hi m p * Y m p ∂μ) = _
  rw [lintegral_tsum fun m => (hprod m).aemeasurable,
    lintegral_tsum fun m => (hm m).aemeasurable, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun m => ?_
  refine lintegral_unified_regimeExp_eq (c := fun k => .devRegimeParam x DeviceDraw.reportScale k)
    (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (M := fun _ => m) (hm m) measurable_const ?_ (2 * law.report.logSd)
  intro k θ₁ θ₂ ω hne
  obtain ⟨hl,hh⟩ := Prod.mk.inj (hind k θ₁ θ₂ ω hne)
  unfold regimeIndicator
  rw [hl, hh]


private theorem reportScale_envelope (dep : Deployment H R) (x : Option (Fin R))
    (t : ℕ → U → Time) {a b : ℕ} {W : ℝ} (hab : a ≤ b) (hW : 0 ≤ W)
    (hm : ∀ i, Measurable (t i)) (hmono : ∀ p, Monotone fun i => t i p)
    (hspan : ∀ p, t b p - t a p ≤ W)
    (hnoSw : ∀ i θ₁ θ₂ ω, (∀ c ≠ .swHostCells (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      t i (θ₁, ω) = t i (θ₂, ω))
    (hnoMark : ∀ i m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.reportScale m, θ₁ c = θ₂ c) →
      t i (θ₁, ω) = t i (θ₂, ω)) :
    ∃ g : U → ℝ≥0∞,
      (∀ i ∈ Finset.Icc a b, ∀ p, ENNReal.ofReal (reportWeight dep x 2 (t i p) p) ≤ g p) ∧
      (∫⁻ p, g p ∂μ) ≤ ENNReal.ofReal
        ((1 + fpHostSwRateMean * W) * Real.exp ((2 * law.report.logSd)^2 / 2)) := by
  let h := PathSample.devHost dep x
  let M := fun i (p : U) => PathSample.hostRegime (extractHyper p.1) h (t i p)
  have hM (p) : Monotone fun i => M i p := (regime_mono h p).comp (hmono p)
  have hM_ind (i m) (θ₁ θ₂ : HyperSpace H R) (ω : DynSpace H R)
      (hne : ∀ c ≠ .devRegimeParam x DeviceDraw.reportScale m, θ₁ c = θ₂ c) :
      M i (θ₁, ω) = M i (θ₂, ω) := by
    unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
    dsimp only
    rw [hne (.swHostCells h) (by simp), hne (.swHostRateG h) (by simp), hnoMark i m θ₁ θ₂ ω hne]
  refine ⟨fun p => ∑' m, regimeIndicator (M a) (M b) m p * ENNReal.ofReal
    (Real.exp (2 * law.report.logSd * p.1 (.devRegimeParam x DeviceDraw.reportScale m))), ?_, ?_⟩
  · intro i hi p
    have hi' : M i p ∈ Finset.Icc (M a p) (M b p) :=
      Finset.mem_Icc.mpr ⟨hM p (Finset.mem_Icc.mp hi).1, hM p (Finset.mem_Icc.mp hi).2⟩
    refine le_trans ?_ (le_tsum _ (M i p))
    simp only [regimeIndicator, hi', ↓reduceIte, one_mul, reportWeight,
      show ((6 : ℝ) - 2) / 2 = 2 by norm_num]
    exact le_rfl
  · have hn := mul_nonneg fpHostSwRateMean_nonneg hW
    rw [reportScale_sum x (lo := M a) (hi := M b) (fp_measurable_hostRegime h (hm a))
      (fp_measurable_hostRegime h (hm b))
      (fun m θ₁ θ₂ ω he => Prod.ext (hM_ind a m θ₁ θ₂ ω he) (hM_ind b m θ₁ θ₂ ω he)),
      ENNReal.ofReal_mul (add_nonneg zero_le_one hn)]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    simp_rw [fun p => regimeIndicator_count (lo := M a) (hi := M b) p (hM p hab)]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add zero_le_one hn]
    exact add_le_add le_rfl (unified_hostRegime_sub_lintegral_le h (hm a) (hm b)
      (fun p => hmono p hab) hspan (hnoSw a) (hnoSw b))


/-- Squared maximum for the implemented report search. The marginal
sixth moment is always available. When few regimes are touched, use
the cheaper estimate from the common scale envelope. -/
theorem reportWindow_max [TimingSupport law] (dep : Deployment H R) (x : Option (Fin R))
    (t : ℕ → U → Time) {a b : ℕ} {W : ℝ} (hab : a ≤ b) (hW : 0 ≤ W)
    (hm : ∀ i, Measurable (t i)) (hmono : ∀ p, Monotone fun i => t i p)
    (hspan : ∀ p, t b p - t a p ≤ W)
    (hnoSw : ∀ i θ₁ θ₂ ω, (∀ c ≠ .swHostCells (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      t i (θ₁, ω) = t i (θ₂, ω))
    (hnoMark : ∀ i m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.reportScale m, θ₁ c = θ₂ c) →
      t i (θ₁, ω) = t i (θ₂, ω))
    {N : ℕ} (hc : (Finset.Icc a b).card ≤ N)
    (hf : ∀ i, Measurable fun p => devGpErrAt dep x (t i p) p)
    (h6 : ∀ i q, ∫⁻ p, ENNReal.ofReal
      ((devGpErrAt dep x (t i p) p)^6 / (reportWeight dep x q (t i p) p)^2) ∂μ ≤
        ENNReal.ofReal (reportTiltedSixth q)) :
    ∫⁻ p, ENNReal.ofReal ((Real.sqrt ((Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr hab)
      fun i => (devGpErrAt dep x (t i p) p)^2))^2) ∂μ ≤
        ENNReal.ofReal (((N : ℝ) * reportWindowSixth W)^(1/3 : ℝ)) := by
  let I := Finset.Icc a b
  have hne : I.Nonempty := Finset.nonempty_Icc.mpr hab
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr ((Finset.card_pos.mpr hne).trans_le hc)
  let f := fun i (p : U) => devGpErrAt dep x (t i p) p
  let M := fun p => (Real.sqrt (I.sup' hne fun i => (f i p)^2))^2
  have hM (p) : ∃ i ∈ I, M p = (f i p)^2 := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hne fun i => (f i p)^2
    exact ⟨i, hi, by unfold M; rw [he, Real.sq_sqrt (sq_nonneg _)]⟩
  have weighted (q A : ℝ) (hA : 0 < A) (g : U → ℝ≥0∞)
      (henv : ∀ i ∈ I, ∀ p, ENNReal.ofReal (reportWeight dep x q (t i p) p) ≤ g p)
      (hg : ∫⁻ p, g p ∂μ ≤ ENNReal.ofReal A) :
      ∫⁻ p, ENNReal.ofReal (M p) ∂μ ≤
        ENNReal.ofReal (((N : ℝ) * (A^2 * reportTiltedSixth q))^(1/3 : ℝ)) :=
    lintegral_finset_max_sq_le_pow6 I (f := f)
      (a := fun i p => reportWeight dep x q (t i p) p) (fun i _ => hf i)
      (fun i _ => measurable_reportWeight dep x q (hm i)) (fun _ _ _ => Real.exp_pos _)
      hA (reportTiltedSixth_pos q) hN (Nat.cast_le.mpr hc) henv hg (fun i _ => h6 i q) hM
  rw [reportWindowSixth_real]
  rcases min_choice (reportTiltedSixth (6 : ℝ))
    (((1 + fpHostSwRateMean * W) * Real.exp ((2 * law.report.logSd)^2 / 2))^2 *
      reportTiltedSixth 2) with h|h <;> rw [h]
  · have hplain := weighted 6 1 zero_lt_one (fun _ => 1)
      (by intros; simp [reportWeight]) (by simp)
    simpa only [one_pow, one_mul] using hplain
  · obtain ⟨g, henv, hg⟩ := reportScale_envelope dep x t hab hW hm hmono hspan hnoSw hnoMark
    have := fpHostSwRateMean_nonneg
    exact weighted 2 _ (by positivity) g henv hg

end Unisono.Solutions.Tight
