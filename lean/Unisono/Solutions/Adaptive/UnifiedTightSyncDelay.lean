/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightSyncCox

/-!
# Truncated `dynBaseDelay` & Jitter Scale Window Suprema (`UnifiedTightSyncDelay`)

Companion module to `UnifiedTightSyncCox.lean` providing 100%-parametric truncated full-prior
`L¹` and `L²` bounds on `{baseRtt i j ≤ B}` over any deterministic true-time window `[a, b]`
of width `W = b - a ≥ 0`:

1. **Section 1 (`HostRegimeAndDynRegimeHelpers`):**
   - `unified_hostRegime_count_moments_eq`: exact `1 + (hostRegime h b - hostRegime h a)` `L¹`/`L²`
     moments (`fpLinkSwFactor1`, `fpLinkSwFactor2`),
   - `lintegral_unified_regime_sum_pair_apply_le`: 2-parameter regime-sum expectation bound
     peeling independent `(scale, vol)` coordinates per regime,
   - `lintegral_unified_dynRegime_apply_le` & `lintegral_unified_dynRegime_sum_apply_le`: `DynCoord`
     counterparts for `routeJumpExp`,
   - `measurable_cumIntensity_pausedPath` & `lintegral_cumIntensity_routeJump_moments_le`: exact
     Tonelli + `ENNReal` Cauchy-Schwarz bounds on `Λ = cumIntensity ... b - cumIntensity ... a`
     and `Λ²` with ZERO `N_m` blowup!
2. **Section 2 (`DynBaseDelayWindowBounds`):**
   - `dynBaseDelayWinSup`, `dynBaseDelay_le_winSup`, `fpDynBaseWinTruncL1`, `fpDynBaseWinTruncSq`,
   - `unified_dynBaseDelayWinSup_trunc_moments_le`.
3. **Section 3 (`JitterScaleWindowBounds`):**
   - `txJitScaleWinSup`, `rxJitScaleWinSup`, `ownJitScaleWinSup`, `pktJitScaleWinSup` (pure
     functions of `θ : HyperSpace H R`, hence automatically independent of all `DynSpace` noise!),
   - Pointwise domination of `txJitter`, `rxJitter`, `ownJitter`, `pktJitter`,
   - Closed-form truncated `L¹`/`L²` theorems for all 4 jitter scale window suprema.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pausedPath pausedPath_monotone
  measurable_pausedPath pairOf)
open Unisono.Spec.StreamingWorld (abs_tanh_le_one)
open Unisono.Solutions.Adaptive.Unified (
  lintegral_exp_of_hasLaw_gaussian hasLaw_hyperCoord_fp hasLaw_dynCoord_fp
  indepFun_hyper_of_disjoint lintegral_unified_fst
  indepFun_unified_hyperCoord indepFun_unified_dynCoord)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Host Regime Moments, 2-Param Regime Sums, `DynCoord` Sums & `cumIntensity` -/

section HostRegimeAndDynRegimeHelpers

/-- Exact first and second moment of `(1 + (hostRegime h b - hostRegime h a))` over `hyperMeasure`
(same law as `linkRegime`: `fpLinkSwFactor1 (b - a)` and `fpLinkSwFactor2 (b - a)`). -/
theorem unified_hostRegime_count_moments_eq (h : H) {a b : Time} (hab : a ≤ b) :
    (∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((1 + ((PathSample.hostRegime (extractHyper θ) h b
          - PathSample.hostRegime (extractHyper θ) h a : ℤ) : ℝ))) ∂hyperMeasure
      = ENNReal.ofReal (fpLinkSwFactor1 (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((1 + ((PathSample.hostRegime (extractHyper θ) h b
          - PathSample.hostRegime (extractHyper θ) h a : ℤ) : ℝ)) ^ 2) ∂hyperMeasure
      = ENNReal.ofReal (fpLinkSwFactor2 (b - a))) := by
  have hind : IndepFun (fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h)
      (fun θ : HyperSpace H R => θ (.swHostCells h)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.swHostRateG h}) (T := {.swHostCells h})
      (by rw [Set.disjoint_singleton]; simp)
      (f' := fun u => Real.exp (Real.log (1 / 300) + 1 * u ⟨.swHostRateG h, rfl⟩))
      (g' := fun v => v ⟨.swHostCells h, rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
  have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h := by
    unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord; fun_prop
  have hsw_m : Measurable fun θ : HyperSpace H R => θ (.swHostCells h) := measurable_pi_apply _
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hlam_m.aemeasurable hsw_m.aemeasurable).mp hind
  have hcl : hyperCoordLaw (H := H) (R := R) (.swHostCells h) = cellsLaw 1 (Measure.dirac 1) := rfl
  rw [(hasLaw_hyperCoord_fp (.swHostCells h)).map_eq, hcl] at hmap
  have hae : ∀ᵐ lam ∂(hyperMeasure.map fun θ : HyperSpace H R =>
      PathSample.hostSwRate (extractHyper θ) h), 0 ≤ lam := by
    rw [ae_map_iff hlam_m.aemeasurable measurableSet_Ici]
    exact Eventually.of_forall fun θ => (PathSample.logNorm_pos _ _ _).le
  have hlam1 : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.hostSwRate (extractHyper θ) h)
      ∂hyperMeasure = ENNReal.ofReal fpHostSwRateMean := by
    have hrew : (fun θ : HyperSpace H R => ENNReal.ofReal (PathSample.hostSwRate (extractHyper θ) h))
        = fun θ => ENNReal.ofReal (1 / 300) * ENNReal.ofReal (Real.exp (1 * θ (.swHostRateG h))) :=
      funext fun θ => by
        unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord
        dsimp only [id]; rw [Real.exp_add, Real.exp_log (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.swHostRateG h)) 1,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; unfold fpHostSwRateMean; ring
  have hlam2 : ∫⁻ θ : HyperSpace H R,
      ENNReal.ofReal ((PathSample.hostSwRate (extractHyper θ) h) ^ 2) ∂hyperMeasure
      = ENNReal.ofReal ((1 / 300 : ℝ) ^ 2 * Real.exp 2) := by
    have hrew : (fun θ : HyperSpace H R =>
          ENNReal.ofReal ((PathSample.hostSwRate (extractHyper θ) h) ^ 2))
        = fun θ => ENNReal.ofReal ((1 / 300 : ℝ) ^ 2)
            * ENNReal.ofReal (Real.exp (2 * θ (.swHostRateG h))) := funext fun θ => by
      unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord
      dsimp only [id]; rw [Real.exp_add, Real.exp_log (by norm_num), mul_pow,
        ← Real.exp_natCast_mul, ENNReal.ofReal_mul (by positivity)]
      congr 2; push_cast; ring
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.swHostRateG h)) 2,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; norm_num
  have hF_m : ∀ k : ℕ, Measurable fun q : ℝ × Cells =>
      ENNReal.ofReal ((1 + ((regimeIdx (pausedPath q.2) q.1 b
        - regimeIdx (pausedPath q.2) q.1 a : ℤ) : ℝ)) ^ k) := fun k => by
    have hm1 : Measurable fun q : ℝ × Cells => regimeIdx (pausedPath q.2) q.1 b :=
      Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (measurable_snd.prodMk (measurable_fst.mul_const b)))
    have hm2 : Measurable fun q : ℝ × Cells => regimeIdx (pausedPath q.2) q.1 a :=
      Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (measurable_snd.prodMk (measurable_fst.mul_const a)))
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.add ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        (hm1.sub hm2)))).pow_const k)
  constructor
  · have h1 := lintegral_map (μ := hyperMeasure) (hF_m 1) (hlam_m.prodMk hsw_m)
    rw [hmap, lintegral_prod _ (hF_m 1).aemeasurable] at h1
    simp_rw [pow_one] at h1
    change ∫⁻ θ, ENNReal.ofReal (1 + ((regimeIdx (pausedPath (θ (.swHostCells h)))
        (PathSample.hostSwRate (extractHyper θ) h) b
        - regimeIdx (pausedPath (θ (.swHostCells h)))
        (PathSample.hostSwRate (extractHyper θ) h) a : ℤ) : ℝ)) ∂hyperMeasure = _
    rw [← h1]
    have hinner : ∀ᵐ lam ∂(hyperMeasure.map fun θ : HyperSpace H R =>
        PathSample.hostSwRate (extractHyper θ) h),
        (∫⁻ c : Cells, ENNReal.ofReal (1 + ((regimeIdx (pausedPath c) lam b
          - regimeIdx (pausedPath c) lam a : ℤ) : ℝ)) ∂cellsLaw 1 (Measure.dirac 1))
        = ENNReal.ofReal (1 + lam * (b - a)) := hae.mono fun lam hlam => by
      have hsub_nn : ∀ c : Cells, 0 ≤ ((regimeIdx (pausedPath c) lam b
          - regimeIdx (pausedPath c) lam a : ℤ) : ℝ) := fun c => by
        have hle : regimeIdx (pausedPath c) lam a ≤ regimeIdx (pausedPath c) lam b :=
          Int.floor_mono (pausedPath_monotone c (mul_le_mul_of_nonneg_left hab hlam))
        have : (0 : ℤ) ≤ regimeIdx (pausedPath c) lam b - regimeIdx (pausedPath c) lam a := by omega
        exact_mod_cast this
      have hadd : ∀ c : Cells, ENNReal.ofReal (1 + ((regimeIdx (pausedPath c) lam b
            - regimeIdx (pausedPath c) lam a : ℤ) : ℝ))
          = 1 + ENNReal.ofReal ((regimeIdx (pausedPath c) lam b
              - regimeIdx (pausedPath c) lam a : ℤ) : ℝ) := fun c => by
        rw [ENNReal.ofReal_add (by norm_num) (hsub_nn c), ENNReal.ofReal_one]
      simp_rw [hadd]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_regimeIdx_sub_eq' hlam hab, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by norm_num) (mul_nonneg hlam (sub_nonneg.mpr hab))]
    rw [lintegral_congr_ae hinner, lintegral_map
      (f := fun lam : ℝ => ENNReal.ofReal (1 + lam * (b - a))) (by fun_prop) hlam_m]
    have hadd2 : ∀ θ : HyperSpace H R,
        ENNReal.ofReal (1 + PathSample.hostSwRate (extractHyper θ) h * (b - a))
        = 1 + ENNReal.ofReal (b - a)
            * ENNReal.ofReal (PathSample.hostSwRate (extractHyper θ) h) := fun θ => by
      have hl0 : 0 ≤ PathSample.hostSwRate (extractHyper θ) h := (PathSample.logNorm_pos _ _ _).le
      rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg hl0 (sub_nonneg.mpr hab)),
        ENNReal.ofReal_one, mul_comm, ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
    simp_rw [hadd2]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlam1, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
      ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (sub_nonneg.mpr hab) fpHostSwRateMean_nonneg)]
    congr 1; unfold fpLinkSwFactor1; ring
  · have h1 := lintegral_map (μ := hyperMeasure) (hF_m 2) (hlam_m.prodMk hsw_m)
    rw [hmap, lintegral_prod _ (hF_m 2).aemeasurable] at h1
    change ∫⁻ θ, ENNReal.ofReal ((1 + ((regimeIdx (pausedPath (θ (.swHostCells h)))
        (PathSample.hostSwRate (extractHyper θ) h) b
        - regimeIdx (pausedPath (θ (.swHostCells h)))
        (PathSample.hostSwRate (extractHyper θ) h) a : ℤ) : ℝ)) ^ 2) ∂hyperMeasure = _
    rw [← h1]
    have hinner : ∀ᵐ lam ∂(hyperMeasure.map fun θ : HyperSpace H R =>
        PathSample.hostSwRate (extractHyper θ) h),
        (∫⁻ c : Cells, ENNReal.ofReal ((1 + ((regimeIdx (pausedPath c) lam b
          - regimeIdx (pausedPath c) lam a : ℤ) : ℝ)) ^ 2) ∂cellsLaw 1 (Measure.dirac 1))
        = ENNReal.ofReal (1 + 3 * lam * (b - a) + (lam * (b - a)) ^ 2) :=
      hae.mono fun lam hlam => lintegral_one_add_regimeSub_sq_eq hlam hab
    rw [lintegral_congr_ae hinner, lintegral_map (by fun_prop) hlam_m]
    have hadd3 : ∀ θ : HyperSpace H R,
        ENNReal.ofReal (1 + 3 * PathSample.hostSwRate (extractHyper θ) h * (b - a)
          + (PathSample.hostSwRate (extractHyper θ) h * (b - a)) ^ 2)
        = 1 + ENNReal.ofReal (3 * (b - a))
            * ENNReal.ofReal (PathSample.hostSwRate (extractHyper θ) h)
          + ENNReal.ofReal ((b - a) ^ 2)
            * ENNReal.ofReal ((PathSample.hostSwRate (extractHyper θ) h) ^ 2) := fun θ => by
      have hW0 : 0 ≤ b - a := sub_nonneg.mpr hab
      have hl0 : 0 ≤ PathSample.hostSwRate (extractHyper θ) h := (PathSample.logNorm_pos _ _ _).le
      rw [mul_pow, mul_comm (PathSample.hostSwRate (extractHyper θ) h ^ 2) _,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
        show 3 * PathSample.hostSwRate (extractHyper θ) h * (b - a)
          = (3 * (b - a)) * PathSample.hostSwRate (extractHyper θ) h by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hadd3]
    have hm_lhs : Measurable fun θ : HyperSpace H R =>
        (1 : ℝ≥0∞) + ENNReal.ofReal (3 * (b - a))
          * ENNReal.ofReal (PathSample.hostSwRate (extractHyper θ) h) :=
      measurable_const.add (measurable_const.mul (ENNReal.measurable_ofReal.comp hlam_m))
    rw [lintegral_add_left hm_lhs, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlam1, hlam2,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 3 * (b - a)),
      ← ENNReal.ofReal_mul (sq_nonneg (b - a)),
      ← ENNReal.ofReal_add (by norm_num) (by have := fpHostSwRateMean_nonneg; positivity),
      ← ENNReal.ofReal_add (by have := fpHostSwRateMean_nonneg; positivity) (by positivity)]
    congr 1; unfold fpLinkSwFactor2; ring

/-- Two-parameter regime-sum bound: peels two distinct independent standard-normal regime
coordinate families `c₁, c₂ : ℤ → HyperCoord H R` (`∀ m, c₁ m ≠ c₂ m`) per term in
`W p * ∑ k ∈ range (N p), f₁(c₁(mLo p + k)) * f₂(c₂(mLo p + k))`. -/
theorem lintegral_unified_regime_sum_pair_apply_le {c₁ c₂ : ℤ → HyperCoord H R}
    (hne12 : ∀ m₁ m₂ : ℤ, c₁ m₁ ≠ c₂ m₂)
    (eval₁ : ∀ m, (c₁ m).Val → ℝ) (hval₁_m : ∀ m, Measurable (eval₁ m))
    (hv₁ : ∀ m, Nonempty (c₁ m).Val)
    (hLaw₁ : ∀ m, (hyperCoordLaw (c₁ m)).map (eval₁ m) = gaussianReal 0 1)
    (eval₂ : ∀ m, (c₂ m).Val → ℝ) (hval₂_m : ∀ m, Measurable (eval₂ m))
    (hv₂ : ∀ m, Nonempty (c₂ m).Val)
    (hLaw₂ : ∀ m, (hyperCoordLaw (c₂ m)).map (eval₂ m) = gaussianReal 0 1)
    {W : UnifiedSpace H R → ℝ≥0∞} {mLo : UnifiedSpace H R → ℤ} {N : UnifiedSpace H R → ℕ}
    (hW_m : Measurable W) (hmLo_m : Measurable mLo) (hN_m : Measurable N)
    (hInd₁ : ∀ m : ℤ, ∀ θ₁ θ₂ ω, (∀ k ≠ c₁ m, θ₁ k = θ₂ k) →
      W (θ₁, ω) = W (θ₂, ω) ∧ mLo (θ₁, ω) = mLo (θ₂, ω) ∧ N (θ₁, ω) = N (θ₂, ω))
    (hInd₂ : ∀ m : ℤ, ∀ θ₁ θ₂ ω, (∀ k ≠ c₂ m, θ₁ k = θ₂ k) →
      W (θ₁, ω) = W (θ₂, ω) ∧ mLo (θ₁, ω) = mLo (θ₂, ω) ∧ N (θ₁, ω) = N (θ₂, ω))
    {f₁ f₂ : ℝ → ℝ≥0∞} (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    {C₁ C₂ : ℝ≥0∞}
    (hC₁ : ∫⁻ z : ℝ, f₁ z ∂(gaussianReal 0 1) ≤ C₁)
    (hC₂ : ∫⁻ z : ℝ, f₂ z ∂(gaussianReal 0 1) ≤ C₂) :
    ∫⁻ p : UnifiedSpace H R,
        W p * ∑ k ∈ Finset.range (N p),
          f₁ (eval₁ (mLo p + (k : ℤ)) (p.1 (c₁ (mLo p + (k : ℤ)))))
          * f₂ (eval₂ (mLo p + (k : ℤ)) (p.1 (c₂ (mLo p + (k : ℤ)))))
        ∂unifiedMeasure
      ≤ (C₁ * C₂) * ∫⁻ p : UnifiedSpace H R, W p * (N p : ℝ≥0∞) ∂unifiedMeasure := by
  have htsum : ∀ p : UnifiedSpace H R,
      W p * ∑ k ∈ Finset.range (N p),
          f₁ (eval₁ (mLo p + (k : ℤ)) (p.1 (c₁ (mLo p + (k : ℤ)))))
          * f₂ (eval₂ (mLo p + (k : ℤ)) (p.1 (c₂ (mLo p + (k : ℤ)))))
        = ∑' k : ℕ, (({p' : UnifiedSpace H R | k < N p'}).indicator W p
            * f₁ (eval₁ (mLo p + (k : ℤ)) (p.1 (c₁ (mLo p + (k : ℤ))))))
            * f₂ (eval₂ (mLo p + (k : ℤ)) (p.1 (c₂ (mLo p + (k : ℤ))))) := fun p => by
    rw [tsum_eq_sum (s := Finset.range (N p)) (fun k hk => by
      have hnot : ¬ k < N p := fun h => hk (Finset.mem_range.mpr h)
      rw [Set.indicator_of_notMem hnot, zero_mul, zero_mul])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Set.indicator_of_mem (Finset.mem_range.mp hk), mul_assoc]
  simp_rw [htsum]
  have hm_f : ∀ (c : ℤ → HyperCoord H R) (ev : ∀ m, (c m).Val → ℝ) (_ : ∀ m, Measurable (ev m))
      (f : ℝ → ℝ≥0∞) (_ : Measurable f) (k : ℕ),
      Measurable fun p : UnifiedSpace H R => f (ev (mLo p + (k : ℤ)) (p.1 (c (mLo p + (k : ℤ))))) := by
    intro c ev hev f hf k
    have hM_m : Measurable fun p : UnifiedSpace H R => mLo p + (k : ℤ) := hmLo_m.add measurable_const
    have hrew : (fun p : UnifiedSpace H R => f (ev (mLo p + (k : ℤ)) (p.1 (c (mLo p + (k : ℤ))))))
        = fun p => ∑' m : ℤ, ({p' : UnifiedSpace H R | mLo p' + (k : ℤ) = m}).indicator
            (fun p' => f (ev m (p'.1 (c m)))) p := funext fun p => by
      rw [tsum_eq_single (mLo p + (k : ℤ))]
      · rw [Set.indicator_of_mem rfl]
      · intro m hm; exact Set.indicator_of_notMem (Ne.symm hm) _
    rw [hrew]
    exact Measurable.tsum fun m =>
      (hf.comp ((hev m).comp ((measurable_pi_apply (c m)).comp measurable_fst))).indicator
        (measurableSet_eq_fun hM_m measurable_const)
  have hm_term : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      (({p' : UnifiedSpace H R | k < N p'}).indicator W p
        * f₁ (eval₁ (mLo p + (k : ℤ)) (p.1 (c₁ (mLo p + (k : ℤ))))))
        * f₂ (eval₂ (mLo p + (k : ℤ)) (p.1 (c₂ (mLo p + (k : ℤ))))) := fun k =>
    ((hW_m.indicator (measurableSet_lt measurable_const hN_m)).mul
      (hm_f c₁ eval₁ hval₁_m f₁ hf₁_m k)).mul (hm_f c₂ eval₂ hval₂_m f₂ hf₂_m k)
  rw [lintegral_tsum fun k => (hm_term k).aemeasurable]
  have hper : ∀ k : ℕ,
      ∫⁻ p : UnifiedSpace H R,
          (({p' : UnifiedSpace H R | k < N p'}).indicator W p
            * f₁ (eval₁ (mLo p + (k : ℤ)) (p.1 (c₁ (mLo p + (k : ℤ))))))
            * f₂ (eval₂ (mLo p + (k : ℤ)) (p.1 (c₂ (mLo p + (k : ℤ))))) ∂unifiedMeasure
        ≤ (C₁ * C₂) * ∫⁻ p : UnifiedSpace H R,
            ({p' : UnifiedSpace H R | k < N p'}).indicator W p ∂unifiedMeasure := fun k => by
    have hstep2 := lintegral_unified_regime_apply_le eval₂ hval₂_m hv₂ hLaw₂
      (W := fun p => ({p' : UnifiedSpace H R | k < N p'}).indicator W p
        * f₁ (eval₁ (mLo p + (k : ℤ)) (p.1 (c₁ (mLo p + (k : ℤ))))))
      (M := fun p => mLo p + (k : ℤ))
      ((hW_m.indicator (measurableSet_lt measurable_const hN_m)).mul (hm_f c₁ eval₁ hval₁_m f₁ hf₁_m k))
      (hmLo_m.add measurable_const)
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hW, hmLo, hN⟩ := hInd₂ m θ₁ θ₂ ω hne
        refine Prod.ext ?_ (by dsimp only; rw [hmLo])
        dsimp only
        have hEq1 : f₁ (eval₁ (mLo (θ₁, ω) + (k : ℤ)) (θ₁ (c₁ (mLo (θ₁, ω) + (k : ℤ)))))
            = f₁ (eval₁ (mLo (θ₂, ω) + (k : ℤ)) (θ₂ (c₁ (mLo (θ₂, ω) + (k : ℤ))))) := by
          rw [hmLo, hne (c₁ (mLo (θ₂, ω) + (k : ℤ))) (hne12 _ m)]
        by_cases hk : k < N (θ₁, ω)
        · have hk2 : k < N (θ₂, ω) := hN ▸ hk
          rw [Set.indicator_of_mem (show (θ₁, ω) ∈ {p' : UnifiedSpace H R | k < N p'} from hk),
            Set.indicator_of_mem (show (θ₂, ω) ∈ {p' : UnifiedSpace H R | k < N p'} from hk2),
            hW, hEq1]
        · have hk2 : ¬ k < N (θ₂, ω) := hN ▸ hk
          rw [Set.indicator_of_notMem (show (θ₁, ω) ∉ {p' : UnifiedSpace H R | k < N p'} from hk),
            Set.indicator_of_notMem (show (θ₂, ω) ∉ {p' : UnifiedSpace H R | k < N p'} from hk2),
            zero_mul, zero_mul])
      hf₂_m hC₂
    have hstep1 := lintegral_unified_regime_apply_le eval₁ hval₁_m hv₁ hLaw₁
      (W := fun p => ({p' : UnifiedSpace H R | k < N p'}).indicator W p)
      (M := fun p => mLo p + (k : ℤ))
      (hW_m.indicator (measurableSet_lt measurable_const hN_m))
      (hmLo_m.add measurable_const)
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hW, hmLo, hN⟩ := hInd₁ m θ₁ θ₂ ω hne
        refine Prod.ext ?_ (by dsimp only; rw [hmLo])
        dsimp only
        by_cases hk : k < N (θ₁, ω)
        · have hk2 : k < N (θ₂, ω) := hN ▸ hk
          rw [Set.indicator_of_mem (show (θ₁, ω) ∈ {p' : UnifiedSpace H R | k < N p'} from hk),
            Set.indicator_of_mem (show (θ₂, ω) ∈ {p' : UnifiedSpace H R | k < N p'} from hk2), hW]
        · have hk2 : ¬ k < N (θ₂, ω) := hN ▸ hk
          rw [Set.indicator_of_notMem (show (θ₁, ω) ∉ {p' : UnifiedSpace H R | k < N p'} from hk),
            Set.indicator_of_notMem (show (θ₂, ω) ∉ {p' : UnifiedSpace H R | k < N p'} from hk2)])
      hf₁_m hC₁
    exact hstep2.trans ((mul_le_mul_of_nonneg_left hstep1 zero_le).trans_eq (by rw [← mul_assoc, mul_comm C₂ C₁]))
  refine (tsum_le_tsum hper).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun k =>
    (hW_m.indicator (measurableSet_lt measurable_const hN_m)).aemeasurable]
  refine le_of_eq (congrArg ((C₁ * C₂) * ·) (lintegral_congr fun p => ?_))
  rw [tsum_eq_sum (s := Finset.range (N p)) (fun k hk =>
    Set.indicator_of_notMem (fun h => hk (Finset.mem_range.mpr h)) _)]
  rw [Finset.sum_congr rfl fun k hk => Set.indicator_of_mem (Finset.mem_range.mp hk) W]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Single-index `DynCoord` regime-apply bound: `∫⁻ p, W p * f (eval (M p) (p.2 (c (M p)))) ≤ C * ∫⁻ p, W p`
whenever `W, M` are independent of every `c m` and `∫⁻ x, f (eval m x) ∂(dynCoordLaw (c m)) ≤ C`. -/
theorem lintegral_unified_dynRegime_apply_le {c : ℤ → DynCoord H R}
    (eval : ∀ m, (c m).Val → ℝ) (hval_m : ∀ m, Measurable (eval m))
    (hv : ∀ m, Nonempty (c m).Val)
    {W : UnifiedSpace H R → ℝ≥0∞} {M : UnifiedSpace H R → ℤ}
    (hW_m : Measurable W) (hM_m : Measurable M)
    (hWM_ind : ∀ m : ℤ, ∀ θ ω₁ ω₂, (∀ k ≠ c m, ω₁ k = ω₂ k) →
      (W (θ, ω₁), M (θ, ω₁)) = (W (θ, ω₂), M (θ, ω₂)))
    {f : ℝ → ℝ≥0∞} (hf_m : Measurable f) {C : ℝ≥0∞}
    (hC : ∀ m, ∫⁻ x : (c m).Val, f (eval m x) ∂(dynCoordLaw (c m)) ≤ C) :
    ∫⁻ p : UnifiedSpace H R, W p * f (eval (M p) (p.2 (c (M p)))) ∂unifiedMeasure
      ≤ C * ∫⁻ p : UnifiedSpace H R, W p ∂unifiedMeasure := by
  have htsum : ∀ p : UnifiedSpace H R,
      W p * f (eval (M p) (p.2 (c (M p))))
        = ∑' m : ℤ, ({p' : UnifiedSpace H R | M p' = m}).indicator W p
            * f (eval m (p.2 (c m))) := fun p => by
    rw [tsum_eq_single (M p)]
    · rw [Set.indicator_of_mem rfl]
    · intro m hm
      rw [Set.indicator_of_notMem (show M p ≠ m from Ne.symm hm), zero_mul]
  simp_rw [htsum]
  have hm_term : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
      ({p' : UnifiedSpace H R | M p' = m}).indicator W p * f (eval m (p.2 (c m))) := fun m =>
    (hW_m.indicator (measurableSet_eq_fun hM_m measurable_const)).mul
      (hf_m.comp ((hval_m m).comp ((measurable_pi_apply (c m)).comp measurable_snd)))
  rw [lintegral_tsum fun m => (hm_term m).aemeasurable]
  have hper : ∀ m : ℤ,
      ∫⁻ p : UnifiedSpace H R, ({p' : UnifiedSpace H R | M p' = m}).indicator W p
          * f (eval m (p.2 (c m))) ∂unifiedMeasure
        ≤ C * ∫⁻ p : UnifiedSpace H R, ({p' : UnifiedSpace H R | M p' = m}).indicator W p
          ∂unifiedMeasure := fun m => by
    have hwm : Measurable fun p : UnifiedSpace H R =>
        ({p' : UnifiedSpace H R | M p' = m}).indicator W p :=
      hW_m.indicator (measurableSet_eq_fun hM_m measurable_const)
    have hind : IndepFun
        (fun p : UnifiedSpace H R => ({p' : UnifiedSpace H R | M p' = m}).indicator W p)
        (fun p : UnifiedSpace H R => p.2 (c m)) unifiedMeasure := by
      refine indepFun_unified_dynCoord (c m) (hv m) hwm ?_
      intro θ ω₁ ω₂ hne'
      have hpair := hWM_ind m θ ω₁ ω₂ hne'
      have hWeq : W (θ, ω₁) = W (θ, ω₂) := congrArg Prod.fst hpair
      have hMeq : M (θ, ω₁) = M (θ, ω₂) := congrArg Prod.snd hpair
      by_cases hm : M (θ, ω₁) = m
      · have hm2 : M (θ, ω₂) = m := hMeq.symm.trans hm
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm2, hWeq]
      · have hm2 : M (θ, ω₂) ≠ m := fun h => hm (hMeq.trans h)
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm2]
    have hindf : IndepFun
        (fun p : UnifiedSpace H R => ({p' : UnifiedSpace H R | M p' = m}).indicator W p)
        (fun p : UnifiedSpace H R => f (eval m (p.2 (c m)))) unifiedMeasure :=
      hind.comp measurable_id (hf_m.comp (hval_m m))
    have hfm : Measurable fun p : UnifiedSpace H R => f (eval m (p.2 (c m))) :=
      hf_m.comp ((hval_m m).comp ((measurable_pi_apply (c m)).comp measurable_snd))
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hwm.aemeasurable hfm.aemeasurable).mp hindf
    have h1 := lintegral_map' (μ := unifiedMeasure) (measurable_fst.mul measurable_snd).aemeasurable
      (hwm.prodMk hfm).aemeasurable
    rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
    dsimp only [Pi.mul_apply] at h1
    rw [← h1]
    have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(unifiedMeasure.map
        fun p : UnifiedSpace H R => f (eval m (p.2 (c m))))
        = x * ∫⁻ y : ℝ≥0∞, y ∂(unifiedMeasure.map
            fun p : UnifiedSpace H R => f (eval m (p.2 (c m)))) :=
      fun x => lintegral_const_mul x measurable_id
    simp_rw [hpull]
    rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hwm.aemeasurable,
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hfm.aemeasurable]
    have hf_law : ∫⁻ p : UnifiedSpace H R, f (eval m (p.2 (c m))) ∂unifiedMeasure
        = ∫⁻ x : (c m).Val, f (eval m x) ∂(dynCoordLaw (c m)) := by
      have hcoord : HasLaw (fun p : UnifiedSpace H R => p.2 (c m)) (dynCoordLaw (c m)) unifiedMeasure :=
        Unisono.Solutions.Adaptive.Unified.hasLaw_unified_dynCoord (c m)
      have hlm := lintegral_map (μ := unifiedMeasure) (g := fun p : UnifiedSpace H R => p.2 (c m))
        (hf_m.comp (hval_m m)) ((measurable_pi_apply (c m)).comp measurable_snd)
      rw [hcoord.map_eq] at hlm; exact hlm.symm
    rw [hf_law, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC m) zero_le
  refine (tsum_le_tsum hper).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun m =>
    (hW_m.indicator (measurableSet_eq_fun hM_m measurable_const)).aemeasurable]
  refine le_of_eq (congrArg (C * ·) (lintegral_congr fun p => ?_))
  rw [tsum_eq_single (M p)]
  · exact Set.indicator_of_mem (show p ∈ {p' : UnifiedSpace H R | M p' = M p} from rfl) W
  · intro m hm
    exact Set.indicator_of_notMem (show p ∉ {p' : UnifiedSpace H R | M p' = m} from Ne.symm hm) W

/-- Sum version of `lintegral_unified_dynRegime_apply_le` for `routeJumpExp` sums over `Finset.range (N p)`. -/
theorem lintegral_unified_dynRegime_sum_apply_le {c : ℤ → DynCoord H R}
    (eval : ∀ m, (c m).Val → ℝ) (hval_m : ∀ m, Measurable (eval m))
    (hv : ∀ m, Nonempty (c m).Val)
    {W : UnifiedSpace H R → ℝ≥0∞} {jLo : UnifiedSpace H R → ℤ} {N : UnifiedSpace H R → ℕ}
    (hW_m : Measurable W) (hjLo_m : Measurable jLo) (hN_m : Measurable N)
    (hInd : ∀ m : ℤ, ∀ θ ω₁ ω₂, (∀ k ≠ c m, ω₁ k = ω₂ k) →
      W (θ, ω₁) = W (θ, ω₂) ∧ jLo (θ, ω₁) = jLo (θ, ω₂) ∧ N (θ, ω₁) = N (θ, ω₂))
    {f : ℝ → ℝ≥0∞} (hf_m : Measurable f) {C : ℝ≥0∞}
    (hC : ∀ m, ∫⁻ x : (c m).Val, f (eval m x) ∂(dynCoordLaw (c m)) ≤ C) :
    ∫⁻ p : UnifiedSpace H R,
        W p * ∑ k ∈ Finset.range (N p), f (eval (jLo p + (k : ℤ)) (p.2 (c (jLo p + (k : ℤ)))))
        ∂unifiedMeasure
      ≤ C * ∫⁻ p : UnifiedSpace H R, W p * (N p : ℝ≥0∞) ∂unifiedMeasure := by
  have htsum : ∀ p : UnifiedSpace H R,
      W p * ∑ k ∈ Finset.range (N p), f (eval (jLo p + (k : ℤ)) (p.2 (c (jLo p + (k : ℤ)))))
        = ∑' k : ℕ, ({p' : UnifiedSpace H R | k < N p'}).indicator W p
            * f (eval (jLo p + (k : ℤ)) (p.2 (c (jLo p + (k : ℤ))))) := fun p => by
    rw [tsum_eq_sum (s := Finset.range (N p)) (fun k hk => by
      have hnot : ¬ k < N p := fun h => hk (Finset.mem_range.mpr h)
      rw [Set.indicator_of_notMem hnot, zero_mul])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Set.indicator_of_mem (Finset.mem_range.mp hk)]
  simp_rw [htsum]
  have hm_term : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ({p' : UnifiedSpace H R | k < N p'}).indicator W p
        * f (eval (jLo p + (k : ℤ)) (p.2 (c (jLo p + (k : ℤ))))) := fun k => by
    refine (hW_m.indicator (measurableSet_lt measurable_const hN_m)).mul ?_
    have hM_m : Measurable fun p : UnifiedSpace H R => jLo p + (k : ℤ) := hjLo_m.add measurable_const
    have hrew : (fun p : UnifiedSpace H R => f (eval (jLo p + (k : ℤ)) (p.2 (c (jLo p + (k : ℤ))))))
        = fun p => ∑' m : ℤ, ({p' : UnifiedSpace H R | jLo p' + (k : ℤ) = m}).indicator
            (fun p' => f (eval m (p'.2 (c m)))) p := funext fun p => by
      rw [tsum_eq_single (jLo p + (k : ℤ))]
      · rw [Set.indicator_of_mem rfl]
      · intro m hm; exact Set.indicator_of_notMem (Ne.symm hm) _
    rw [hrew]
    exact Measurable.tsum fun m =>
      (hf_m.comp ((hval_m m).comp ((measurable_pi_apply (c m)).comp measurable_snd))).indicator
        (measurableSet_eq_fun hM_m measurable_const)
  rw [lintegral_tsum fun k => (hm_term k).aemeasurable]
  have hper : ∀ k : ℕ,
      ∫⁻ p : UnifiedSpace H R, ({p' : UnifiedSpace H R | k < N p'}).indicator W p
          * f (eval (jLo p + (k : ℤ)) (p.2 (c (jLo p + (k : ℤ))))) ∂unifiedMeasure
        ≤ C * ∫⁻ p : UnifiedSpace H R, ({p' : UnifiedSpace H R | k < N p'}).indicator W p
          ∂unifiedMeasure := fun k => by
    refine lintegral_unified_dynRegime_apply_le eval hval_m hv
      (W := fun p => ({p' : UnifiedSpace H R | k < N p'}).indicator W p)
      (M := fun p => jLo p + (k : ℤ))
      (hW_m.indicator (measurableSet_lt measurable_const hN_m))
      (hjLo_m.add measurable_const) ?_ hf_m hC
    intro m θ ω₁ ω₂ hne
    obtain ⟨hW, hjLo, hN⟩ := hInd m θ ω₁ ω₂ hne
    refine Prod.ext ?_ (by dsimp only; rw [hjLo])
    dsimp only
    by_cases hk : k < N (θ, ω₁)
    · have hk2 : k < N (θ, ω₂) := hN ▸ hk
      rw [Set.indicator_of_mem (show (θ, ω₁) ∈ {p' : UnifiedSpace H R | k < N p'} from hk),
        Set.indicator_of_mem (show (θ, ω₂) ∈ {p' : UnifiedSpace H R | k < N p'} from hk2), hW]
    · have hk2 : ¬ k < N (θ, ω₂) := hN ▸ hk
      rw [Set.indicator_of_notMem (show (θ, ω₁) ∉ {p' : UnifiedSpace H R | k < N p'} from hk),
        Set.indicator_of_notMem (show (θ, ω₂) ∉ {p' : UnifiedSpace H R | k < N p'} from hk2)]
  refine (tsum_le_tsum hper).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun k =>
    (hW_m.indicator (measurableSet_lt measurable_const hN_m)).aemeasurable]
  refine le_of_eq (congrArg (C * ·) (lintegral_congr fun p => ?_))
  rw [tsum_eq_sum (s := Finset.range (N p)) (fun k hk =>
    Set.indicator_of_notMem (fun h => hk (Finset.mem_range.mpr h)) _)]
  rw [Finset.sum_congr rfl fun k hk => Set.indicator_of_mem (Finset.mem_range.mp hk) W]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Joint measurability of `cumIntensity (pausedPath (sw θ)) (lamSw θ) (rate θ) t` in `θ`. -/
theorem measurable_cumIntensity_pausedPath {Θ : Type*} [MeasurableSpace Θ]
    {sw : Θ → Cells} {lamSw : Θ → ℝ} {rate : Θ → ℤ → ℝ}
    (hsw_m : Measurable sw) (hlam_m : Measurable lamSw)
    (hrate_m : ∀ m, Measurable fun θ => rate θ m) (t : Time) :
    Measurable fun θ : Θ => cumIntensity (pausedPath (sw θ)) (lamSw θ) (rate θ) t := by
  have hreg : Measurable fun p : Θ × Time => regimeIdx (pausedPath (sw p.1)) (lamSw p.1) p.2 :=
    Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      ((hsw_m.comp measurable_fst).prodMk ((hlam_m.comp measurable_fst).mul measurable_snd)))
  have hint_m : Measurable fun p : Θ × Time =>
      rate p.1 (regimeIdx (pausedPath (sw p.1)) (lamSw p.1) p.2) := by
    have heq : (fun p : Θ × Time => rate p.1 (regimeIdx (pausedPath (sw p.1)) (lamSw p.1) p.2))
        = fun p => ∑' m : ℤ, if m = regimeIdx (pausedPath (sw p.1)) (lamSw p.1) p.2
            then rate p.1 m else 0 := funext fun p => (tsum_ite_eq _ _).symm
    rw [heq]
    exact Measurable.tsum fun m =>
      ((hrate_m m).comp measurable_fst).ite (measurableSet_eq_fun measurable_const hreg) measurable_const
  rcases le_total (0 : ℝ) t with ht | ht
  · have heq : (fun θ : Θ => cumIntensity (pausedPath (sw θ)) (lamSw θ) (rate θ) t)
        = fun θ => ∫ u, rate θ (regimeIdx (pausedPath (sw θ)) (lamSw θ) u)
            ∂(volume.restrict (Set.Ioc 0 t)) := funext fun θ => by
      unfold cumIntensity; rw [intervalIntegral.integral_of_le ht]
    rw [heq]
    exact hint_m.stronglyMeasurable.integral_prod_right'.measurable
  · have heq : (fun θ : Θ => cumIntensity (pausedPath (sw θ)) (lamSw θ) (rate θ) t)
        = fun θ => -∫ u, rate θ (regimeIdx (pausedPath (sw θ)) (lamSw θ) u)
            ∂(volume.restrict (Set.Ioc t 0)) := funext fun θ => by
      unfold cumIntensity; rw [intervalIntegral.integral_of_ge ht]
    rw [heq]
    exact hint_m.stronglyMeasurable.integral_prod_right'.measurable.neg

/-- Exact `ENNReal` Cauchy-Schwarz inequality on `Set.Ioc a b`:
`(∫⁻ u in Ioc a b, f u)^2 ≤ ofReal (b - a) * ∫⁻ u in Ioc a b, (f u)^2`. -/
theorem lintegral_Ioc_sq_le (a b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u in Set.Ioc a b, f u) ^ 2
      ≤ ENNReal.ofReal (b - a) * ∫⁻ u in Set.Ioc a b, (f u) ^ 2 := by
  set μ := volume.restrict (Set.Ioc a b)
  have hsq : (∫⁻ u, f u ∂μ) ^ 2 = ∫⁻ u, ∫⁻ v, f u * f v ∂μ ∂μ := by
    rw [sq]
    have hpull : ∀ u : ℝ, ∫⁻ v, f u * f v ∂μ = f u * ∫⁻ v, f v ∂μ :=
      fun u => lintegral_const_mul (f u) hf
    simp_rw [hpull]
    rw [lintegral_mul_const _ hf]
  rw [hsq]
  have ham : ∀ u v : ℝ, f u * f v ≤ ENNReal.ofReal (1 / 2) * (f u) ^ 2
      + ENNReal.ofReal (1 / 2) * (f v) ^ 2 := fun u v => by
    by_cases hu : f u = ⊤
    · rw [hu]; by_cases hv : f v = 0
      · rw [hv, mul_zero]; exact zero_le
      · rw [ENNReal.top_mul hv, ENNReal.top_pow (by norm_num),
          ENNReal.mul_top (by positivity), top_add]
    · by_cases hv : f v = ⊤
      · rw [hv]; by_cases hu0 : f u = 0
        · rw [hu0, zero_mul]; exact zero_le
        · rw [ENNReal.mul_top hu0, ENNReal.top_pow (by norm_num),
            ENNReal.mul_top (by positivity), add_top]
      · rw [← ENNReal.ofReal_toReal hu, ← ENNReal.ofReal_toReal hv,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg ((f u).toReal - (f v).toReal)]
  have hμ_univ : μ Set.univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  calc ∫⁻ u, ∫⁻ v, f u * f v ∂μ ∂μ
      ≤ ∫⁻ u, ∫⁻ v, (ENNReal.ofReal (1 / 2) * (f u) ^ 2
          + ENNReal.ofReal (1 / 2) * (f v) ^ 2) ∂μ ∂μ :=
        lintegral_mono fun u => lintegral_mono fun v => ham u v
    _ = ∫⁻ u, (ENNReal.ofReal (1 / 2) * (f u) ^ 2 * ENNReal.ofReal (b - a)
          + ENNReal.ofReal (1 / 2) * ∫⁻ v, (f v) ^ 2 ∂μ) ∂μ := by
        refine lintegral_congr fun u => ?_
        rw [lintegral_add_left measurable_const, lintegral_const, hμ_univ,
          lintegral_const_mul _ (hf.pow_const 2)]
    _ = ENNReal.ofReal (1 / 2) * (∫⁻ u, (f u) ^ 2 ∂μ) * ENNReal.ofReal (b - a)
          + ENNReal.ofReal (1 / 2) * (∫⁻ v, (f v) ^ 2 ∂μ) * ENNReal.ofReal (b - a) := by
        have hm_f2 : Measurable fun u : ℝ => ENNReal.ofReal (1 / 2) * (f u) ^ 2 :=
          measurable_const.mul (hf.pow_const 2)
        have hm_l : Measurable fun u : ℝ =>
            ENNReal.ofReal (1 / 2) * (f u) ^ 2 * ENNReal.ofReal (b - a) :=
          hm_f2.mul measurable_const
        rw [lintegral_add_left hm_l, lintegral_mul_const _ hm_f2,
          lintegral_const_mul _ (hf.pow_const 2), lintegral_const, hμ_univ]
    _ = ENNReal.ofReal (b - a) * ∫⁻ u, (f u) ^ 2 ∂μ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul, mul_comm]

/-- Exact Tonelli + Cauchy-Schwarz moment bounds on the route-jump cumulative intensity increment
`Λ = cumIntensity ... routeJumpRate b - cumIntensity ... routeJumpRate a` weighted by ANY
measurable `W : HyperSpace H R → ℝ≥0∞` independent of `linkRegimeParam i j 17 _` (ZERO `N_m` blowup!). -/
theorem lintegral_cumIntensity_routeJump_moments_le (i j : H) {a b : Time} (hab : a ≤ b)
    {W : HyperSpace H R → ℝ≥0∞} (hW_m : Measurable W)
    (hW_ind : ∀ m : ℤ, ∀ θ₁ θ₂, (∀ k ≠ .linkRegimeParam i j 17 m, θ₁ k = θ₂ k) → W θ₁ = W θ₂) :
    let Λ : HyperSpace H R → ℝ := fun θ =>
      cumIntensity (pausedPath (θ (.swLinkCells i j))) (PathSample.linkSwRate (extractHyper θ) i j)
        (PathSample.routeJumpRate (extractHyper θ) i j) b
      - cumIntensity (pausedPath (θ (.swLinkCells i j))) (PathSample.linkSwRate (extractHyper θ) i j)
        (PathSample.routeJumpRate (extractHyper θ) i j) a
    (∫⁻ θ : HyperSpace H R, W θ * ENNReal.ofReal (Λ θ) ∂hyperMeasure
        ≤ ENNReal.ofReal ((b - a) * (1 / 120 : ℝ) * Real.exp (8 / 25))
          * ∫⁻ θ : HyperSpace H R, W θ ∂hyperMeasure)
      ∧ (∫⁻ θ : HyperSpace H R, W θ * ENNReal.ofReal ((Λ θ) ^ 2) ∂hyperMeasure
        ≤ ENNReal.ofReal ((b - a) ^ 2 * (1 / 120 : ℝ) ^ 2 * Real.exp (32 / 25))
          * ∫⁻ θ : HyperSpace H R, W θ ∂hyperMeasure) := by
  intro Λ
  have hΛ_eq : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (Λ θ)
        = ∫⁻ u in Set.Ioc a b,
            ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
              (PathSample.linkRegime (extractHyper θ) i j u)) := fun θ => by
    have hlam_nn : 0 ≤ PathSample.linkSwRate (extractHyper θ) i j := (PathSample.logNorm_pos _ _ _).le
    have hsub := cumIntensity_sub (pausedPath_monotone (θ (.swLinkCells i j)))
      hlam_nn (PathSample.routeJumpRate (extractHyper θ) i j) a b
    change ENNReal.ofReal (cumIntensity _ _ _ b - cumIntensity _ _ _ a) = _
    rw [hsub, intervalIntegral.integral_of_le hab]
    have hint := intervalIntegrable_regimeConst (pausedPath_monotone (θ (.swLinkCells i j)))
      hlam_nn (PathSample.routeJumpRate (extractHyper θ) i j) a b
    have hint_ioc : IntegrableOn (fun u => PathSample.routeJumpRate (extractHyper θ) i j
        (PathSample.linkRegime (extractHyper θ) i j u)) (Set.Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_ioc
      (Eventually.of_forall fun u => (PathSample.logNorm_pos _ _ _).le)
  have hreg_joint : Measurable fun q : HyperSpace H R × Time =>
      PathSample.linkRegime (extractHyper q.1) i j q.2 := by
    have hsw_m : Measurable fun θ : HyperSpace H R => (θ (.swLinkCells i j) : Cells) :=
      measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)
    have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j := by
      have hrew : (fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j)
          = fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)) := funext fun _ => rfl
      rw [hrew]; fun_prop
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      ((hsw_m.comp measurable_fst).prodMk ((hlam_m.comp measurable_fst).mul measurable_snd)))
  have hrate_joint : Measurable fun q : HyperSpace H R × Time =>
      ENNReal.ofReal (PathSample.routeJumpRate (extractHyper q.1) i j
        (PathSample.linkRegime (extractHyper q.1) i j q.2)) := by
    have heq : (fun q : HyperSpace H R × Time =>
          ENNReal.ofReal (PathSample.routeJumpRate (extractHyper q.1) i j
            (PathSample.linkRegime (extractHyper q.1) i j q.2)))
        = fun q => ∑' m : ℤ, ({q' : HyperSpace H R × Time |
            PathSample.linkRegime (extractHyper q'.1) i j q'.2 = m}).indicator
            (fun q' => ENNReal.ofReal (PathSample.routeJumpRate (extractHyper q'.1) i j m)) q :=
      funext fun q => by
        rw [tsum_eq_single (PathSample.linkRegime (extractHyper q.1) i j q.2)]
        · rw [Set.indicator_of_mem rfl]
        · intro m hm; exact Set.indicator_of_notMem (Ne.symm hm) _
    rw [heq]
    refine Measurable.tsum fun m => ?_
    have hm_r : Measurable fun q : HyperSpace H R × Time =>
        ENNReal.ofReal (PathSample.routeJumpRate (extractHyper q.1) i j m) := by
      have hrew : (fun q : HyperSpace H R × Time =>
            ENNReal.ofReal (PathSample.routeJumpRate (extractHyper q.1) i j m))
          = fun q => ENNReal.ofReal (Real.exp (Real.log (1 / 120)
              + (4 / 5) * q.1 (.linkRegimeParam i j 17 m))) := funext fun _ => rfl
      rw [hrew]; fun_prop
    exact hm_r.indicator (measurableSet_eq_fun hreg_joint measurable_const)
  have hper_u : ∀ (k : ℕ) (u : Time),
      ∫⁻ θ : HyperSpace H R,
          W θ * (ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
            (PathSample.linkRegime (extractHyper θ) i j u))) ^ k ∂hyperMeasure
        ≤ ENNReal.ofReal ((1 / 120 : ℝ) ^ k * Real.exp (((k : ℝ) * (4 / 5)) ^ 2 / 2))
          * ∫⁻ θ : HyperSpace H R, W θ ∂hyperMeasure := fun k u => by
    -- Lift to `unifiedMeasure` via `lintegral_unified_fst` and apply `lintegral_unified_regime_apply_le`
    have hreg_u : Measurable fun p : UnifiedSpace H R => PathSample.linkRegime (extractHyper p.1) i j u := by
      have hsw_m : Measurable fun p : UnifiedSpace H R => (p.1 (.swLinkCells i j) : Cells) :=
        (measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)).comp measurable_fst
      have hlam_m : Measurable fun p : UnifiedSpace H R => PathSample.linkSwRate (extractHyper p.1) i j := by
        have hrew : (fun p : UnifiedSpace H R => PathSample.linkSwRate (extractHyper p.1) i j)
            = fun p => Real.exp (Real.log (1 / 300) + 1 * p.1 (.swLinkRateG i j)) := funext fun _ => rfl
        rw [hrew]; fun_prop
      exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (hsw_m.prodMk (hlam_m.mul measurable_const)))
    have hLHS : ∫⁻ θ : HyperSpace H R,
          W θ * (ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
            (PathSample.linkRegime (extractHyper θ) i j u))) ^ k ∂hyperMeasure
        = ∫⁻ p : UnifiedSpace H R, W p.1 * ENNReal.ofReal ((1 / 120 : ℝ) ^ k
            * Real.exp (((k : ℝ) * (4 / 5)) * p.1 (.linkRegimeParam i j 17
              (PathSample.linkRegime (extractHyper p.1) i j u)))) ∂unifiedMeasure := by
      have hm_in : Measurable fun θ : HyperSpace H R =>
          W θ * (ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
            (PathSample.linkRegime (extractHyper θ) i j u))) ^ k :=
        hW_m.mul ((hrate_joint.comp (Measurable.prodMk (f := fun θ : HyperSpace H R => θ)
          (g := fun _ : HyperSpace H R => u) measurable_id measurable_const)).pow_const k)
      rw [← lintegral_unified_fst hm_in]
      refine lintegral_congr fun p => ?_
      congr 1
      have hnn : 0 ≤ PathSample.routeJumpRate (extractHyper p.1) i j
          (PathSample.linkRegime (extractHyper p.1) i j u) := (PathSample.logNorm_pos _ _ _).le
      rw [← ENNReal.ofReal_pow hnn]
      congr 1
      unfold PathSample.routeJumpRate PathSample.logNorm
      have hcoord : extractHyper p.1 (.linkRegimeParam i j 17 (PathSample.linkRegime (extractHyper p.1) i j u))
          = p.1 (.linkRegimeParam i j 17 (PathSample.linkRegime (extractHyper p.1) i j u)) := rfl
      rw [hcoord, Real.exp_add, Real.exp_log (by norm_num), mul_pow, ← Real.exp_natCast_mul]
      congr 2; ring
    rw [hLHS]
    have hstep := lintegral_unified_regime_apply_le
      (c := fun m => HyperCoord.linkRegimeParam i j 17 m)
      (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
      (fun _ => by simp [hyperCoordLaw])
      (W := fun p => W p.1) (M := fun p => PathSample.linkRegime (extractHyper p.1) i j u)
      (hW_m.comp measurable_fst) hreg_u
      (fun m θ₁ θ₂ ω hne => by
        refine Prod.ext (hW_ind m θ₁ θ₂ hne) ?_
        change regimeIdx (pausedPath (θ₁ (.swLinkCells i j)))
            (Real.exp (Real.log (1 / 300) + 1 * θ₁ (.swLinkRateG i j))) u
          = regimeIdx (pausedPath (θ₂ (.swLinkCells i j)))
            (Real.exp (Real.log (1 / 300) + 1 * θ₂ (.swLinkRateG i j))) u
        rw [hne (.swLinkCells i j) (by simp), hne (.swLinkRateG i j) (by simp)])
      (f := fun x => ENNReal.ofReal ((1 / 120 : ℝ) ^ k * Real.exp (((k : ℝ) * (4 / 5)) * x)))
      (by fun_prop)
      (C := ENNReal.ofReal ((1 / 120 : ℝ) ^ k * Real.exp (((k : ℝ) * (4 / 5)) ^ 2 / 2)))
      (le_of_eq (by
        have hrew : (fun x : ℝ => ENNReal.ofReal ((1 / 120 : ℝ) ^ k * Real.exp (((k : ℝ) * (4 / 5)) * x)))
            = fun x => ENNReal.ofReal ((1 / 120 : ℝ) ^ k)
                * ENNReal.ofReal (Real.exp (((k : ℝ) * (4 / 5)) * x)) :=
          funext fun x => ENNReal.ofReal_mul (by positivity)
        have hl_id : HasLaw (fun x : ℝ => x) (gaussianReal 0 1) (gaussianReal 0 1) :=
          ⟨measurable_id.aemeasurable, Measure.map_id⟩
        rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_exp_of_hasLaw_gaussian hl_id ((k : ℝ) * (4 / 5)),
          ← ENNReal.ofReal_mul (by positivity)]))
    rw [lintegral_unified_fst hW_m] at hstep
    exact hstep
  have hμ_univ : (volume.restrict (Set.Ioc a b)) Set.univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  constructor
  · -- `L¹` via Tonelli
    have hrew : ∀ θ : HyperSpace H R,
        W θ * ENNReal.ofReal (Λ θ)
          = ∫⁻ u in Set.Ioc a b,
              W θ * ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
                (PathSample.linkRegime (extractHyper θ) i j u)) := fun θ => by
      have hm_u : Measurable fun u : Time =>
          ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
            (PathSample.linkRegime (extractHyper θ) i j u)) := by
        have hreg_u : Measurable fun u : Time => PathSample.linkRegime (extractHyper θ) i j u :=
          Int.measurable_floor.comp ((pausedPath_monotone (θ (.swLinkCells i j))).measurable.comp
            (measurable_const.mul measurable_id))
        exact (Measurable.of_discrete (f := fun m : ℤ =>
          ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j m))).comp hreg_u
      rw [hΛ_eq θ, ← lintegral_const_mul (W θ) hm_u]
    simp_rw [hrew]
    rw [lintegral_lintegral_swap (((hW_m.comp measurable_fst).mul hrate_joint).aemeasurable)]
    have hbd : ∀ u : Time,
        ∫⁻ θ : HyperSpace H R, W θ * ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
            (PathSample.linkRegime (extractHyper θ) i j u)) ∂hyperMeasure
          ≤ ENNReal.ofReal ((1 / 120 : ℝ) * Real.exp (8 / 25)) * ∫⁻ θ, W θ ∂hyperMeasure := fun u => by
      have h1 := hper_u 1 u
      simp only [pow_one, Nat.cast_one, one_mul] at h1
      rwa [show (4 / 5 : ℝ) ^ 2 / 2 = 8 / 25 by norm_num] at h1
    refine (lintegral_mono hbd).trans ?_
    rw [lintegral_const, hμ_univ, mul_comm _ (ENNReal.ofReal (b - a)), ← mul_assoc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
    refine le_of_eq (congrArg (· * _) (congrArg ENNReal.ofReal (by ring)))
  · -- `L²` via `lintegral_Ioc_sq_le` + Tonelli
    have hpt2 : ∀ θ : HyperSpace H R,
        W θ * ENNReal.ofReal ((Λ θ) ^ 2)
          ≤ ENNReal.ofReal (b - a) * ∫⁻ u in Set.Ioc a b,
              W θ * (ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
                (PathSample.linkRegime (extractHyper θ) i j u))) ^ 2 := fun θ => by
      have hΛ_nn : 0 ≤ Λ θ := by
        have hlam_nn : 0 ≤ PathSample.linkSwRate (extractHyper θ) i j := (PathSample.logNorm_pos _ _ _).le
        have hmono := cumIntensity_mono (pausedPath_monotone (θ (.swLinkCells i j)))
          hlam_nn (rate := PathSample.routeJumpRate (extractHyper θ) i j)
          (fun _ => (PathSample.logNorm_pos _ _ _).le) hab
        exact sub_nonneg.mpr hmono
      rw [ENNReal.ofReal_pow hΛ_nn, hΛ_eq θ]
      have hm_u : Measurable fun u : Time =>
          ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
            (PathSample.linkRegime (extractHyper θ) i j u)) := by
        have hreg_u : Measurable fun u : Time => PathSample.linkRegime (extractHyper θ) i j u :=
          Int.measurable_floor.comp ((pausedPath_monotone (θ (.swLinkCells i j))).measurable.comp
            (measurable_const.mul measurable_id))
        exact (Measurable.of_discrete (f := fun m : ℤ =>
          ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j m))).comp hreg_u
      have hm_u2 : Measurable fun u : Time =>
          (ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
            (PathSample.linkRegime (extractHyper θ) i j u))) ^ 2 := hm_u.pow_const 2
      have hcs := lintegral_Ioc_sq_le a b hm_u
      refine (mul_le_mul_of_nonneg_left hcs zero_le).trans_eq ?_
      rw [mul_left_comm, ← lintegral_const_mul (W θ) hm_u2]
    refine (lintegral_mono hpt2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap (((hW_m.comp measurable_fst).mul (hrate_joint.pow_const 2)).aemeasurable)]
    have hbd : ∀ u : Time,
        ∫⁻ θ : HyperSpace H R, W θ * (ENNReal.ofReal (PathSample.routeJumpRate (extractHyper θ) i j
            (PathSample.linkRegime (extractHyper θ) i j u))) ^ 2 ∂hyperMeasure
          ≤ ENNReal.ofReal ((1 / 120 : ℝ) ^ 2 * Real.exp (32 / 25)) * ∫⁻ θ, W θ ∂hyperMeasure := fun u => by
      have h2 := hper_u 2 u
      simp only [Nat.cast_ofNat] at h2
      rwa [show ((2 : ℝ) * (4 / 5)) ^ 2 / 2 = 32 / 25 by norm_num] at h2
    refine (mul_le_mul_of_nonneg_left (lintegral_mono hbd) zero_le).trans ?_
    rw [lintegral_const, hμ_univ, mul_comm _ (ENNReal.ofReal (b - a)), ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab), ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg (· * _) (congrArg ENNReal.ofReal (by ring)))

end HostRegimeAndDynRegimeHelpers

/-! ## Section 2: Truncated `dynBaseDelay` Window Supremum Bounds -/

section DynBaseDelayWindowBounds

/-- Reusable truncated `L¹` and `L²` moment bounds for a link-regime sum of log-normal parameters
`∑ k ∈ range N_m, logNorm (log c0 + α * xiPairNet i j) σ (θ (.linkRegimeParam i j idx (mLo + k)))`
truncated on `{baseRtt i j ≤ B}` (`c0 > 0`). -/
theorem unified_linkRegimeLogNormSum_trunc_moments_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    {c0 : ℝ} (hc0 : 0 < c0) (α σ : ℝ) (idx : Fin 30) {a b : Time} (hab : a ≤ b) (B : ℝ) :
    let S : HyperSpace H R → ℝ := fun θ =>
      let mLo := PathSample.linkRegime (extractHyper θ) i j a
      let mHi := PathSample.linkRegime (extractHyper θ) i j b
      ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
        PathSample.logNorm (Real.log c0 + α * PathSample.xiPairNet (extractHyper θ) i j) σ
          (θ (.linkRegimeParam i j idx (mLo + (k : ℤ))))
    (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (S θ')) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (c0 * Real.exp (σ ^ 2 / 2) * fpLinkSwFactor1 (b - a)
          * (2 * fpTruncXiNetExp α B)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((S θ') ^ 2)) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (c0 ^ 2 * Real.exp ((2 * σ) ^ 2 / 2) * fpLinkSwFactor2 (b - a)
          * (2 * fpTruncXiNetExp (2 * α) B))) := by
  intro S
  set z := pairOf i j hij
  have hW : 0 ≤ b - a := sub_nonneg.mpr hab
  have hreg_m : ∀ t : Time, Measurable fun θ : HyperSpace H R =>
      PathSample.linkRegime (extractHyper θ) i j t := fun t => by
    have hsw_m : Measurable fun θ : HyperSpace H R => (θ (.swLinkCells i j) : Cells) :=
      measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)
    have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j := by
      have hrew : (fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j)
          = fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)) := funext fun _ => rfl
      rw [hrew]; fun_prop
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      (hsw_m.prodMk (hlam_m.mul measurable_const)))
  have hmRtt : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
        = fun θ => Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute z))
          + (7 / 20) * θ (.pairBaseRttG z)) := funext fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
      rw [dite_eq_right hij]; rfl
    rw [h1]; fun_prop
  have hm_wn : Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
        = fun θ => max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
            ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j)) := funext fun _ => rfl
    rw [h1]; fun_prop
  have hN_eq : ∀ θ : HyperSpace H R,
      (((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ)
        = 1 + ((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ) := fun θ => by
    have hle : PathSample.linkRegime (extractHyper θ) i j a
        ≤ PathSample.linkRegime (extractHyper θ) i j b := by
      unfold PathSample.linkRegime regimeIdx
      exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left hab
        (PathSample.logNorm_pos _ _ _).le))
    have h0 : 0 ≤ PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a := sub_nonneg.mpr hle
    have hto : ((PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a).toNat : ℤ)
        = PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a := Int.toNat_of_nonneg h0
    have htoR : (((PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a).toNat : ℕ) : ℝ)
        = ((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ) := by exact_mod_cast hto
    push_cast; rw [Int.cast_sub] at htoR; linarith
  have hprod_core : ∀ (k : ℕ) (hk : k = 1 ∨ k = 2),
      ∫⁻ θ : HyperSpace H R,
          ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (Real.exp (((k : ℝ) * α)
              * PathSample.xiPairNet (extractHyper θ') i j))) θ
          * ((((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
        ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpTruncXiNetExp ((k : ℝ) * α) B)
        * ENNReal.ofReal (if k = 1 then fpLinkSwFactor1 (b - a) else fpLinkSwFactor2 (b - a)) := by
    intro k hk
    let T1 : Set (HyperCoord H R) := {.swLinkRateG i j, .swLinkCells i j}
    have hdisj1 : Disjoint ({.xiGlobalNet, .xiHostNet i, .xiHostNet j,
        .xiPairRoute z, .pairBaseRttG z} : Set (HyperCoord H R)) T1 := by
      rw [Set.disjoint_left]; intro c hc
      simp only [T1, Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
    refine lintegral_hyper_trunc_xiPairNet_mul_indep hij ((k : ℝ) * α) B hdisj1 ?_ ?_
    · refine ⟨fun u => ((((regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
            (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) b
          - regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
            (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) a).toNat
          + 1 : ℕ) : ℝ≥0∞) ^ k), ?_, fun _ => rfl⟩
      have hm_lam : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩) := by fun_prop
      let cSw : {c : HyperCoord H R // c ∈ T1} := ⟨.swLinkCells i j, by simp [T1]⟩
      have hm_cells : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          (u cSw : Cells) := measurable_pi_apply cSw
      have hm_rb := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (hm_cells.prodMk (hm_lam.mul_const b)))
      have hm_ra := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (hm_cells.prodMk (hm_lam.mul_const a)))
      exact (Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp (hm_rb.sub hm_ra))
    · have hptS : ∀ θ : HyperSpace H R,
          ((((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
          = ENNReal.ofReal ((1 + ((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ)) ^ k) := fun θ => by
        rw [← hN_eq θ, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp_rw [hptS]
      rcases hk with rfl | rfl
      · simp only [pow_one, ↓reduceIte]; exact (unified_linkRegime_count_moments_eq i j hab).1.le
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        exact (unified_linkRegime_count_moments_eq i j hab).2.le
  have hS_m : Measurable S := by
    have hrew : S = fun θ => ∑' m : ℤ, ({θ' : HyperSpace H R |
        PathSample.linkRegime (extractHyper θ') i j a = m}).indicator
        (fun θ' => ∑' n : ℕ, ({θ'' : HyperSpace H R |
          (PathSample.linkRegime (extractHyper θ'') i j b
            - PathSample.linkRegime (extractHyper θ'') i j a).toNat + 1 = n}).indicator
          (fun θ'' => ∑ k ∈ Finset.range n,
            Real.exp (Real.log c0 + α * PathSample.xiPairNet (extractHyper θ'') i j
              + σ * θ'' (.linkRegimeParam i j idx (m + (k : ℤ))))) θ') θ := funext fun θ => by
      rw [tsum_eq_single (PathSample.linkRegime (extractHyper θ) i j a)]
      · rw [Set.indicator_of_mem rfl]
        rw [tsum_eq_single ((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1)]
        · rw [Set.indicator_of_mem rfl]; rfl
        · intro n hn; exact Set.indicator_of_notMem (Ne.symm hn) _
      · intro m hm; exact Set.indicator_of_notMem (Ne.symm hm) _
    rw [hrew]
    refine Measurable.tsum fun m => ?_
    refine (Measurable.tsum fun n => ?_).indicator (measurableSet_eq_fun (hreg_m a) measurable_const)
    have hN_m : Measurable fun θ : HyperSpace H R =>
        (PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 :=
      (Measurable.of_discrete (f := fun r : ℕ => r + 1)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a)))
    refine (Finset.measurable_sum _ fun k _ => ?_).indicator (measurableSet_eq_fun hN_m measurable_const)
    exact Real.measurable_exp.comp ((measurable_const.add (measurable_const.mul hm_wn)).add
      (measurable_const.mul (measurable_pi_apply _)))
  have hreg_p : ∀ t : Time, Measurable fun p : UnifiedSpace H R =>
      PathSample.linkRegime (extractHyper p.1) i j t := fun t => (hreg_m t).comp measurable_fst
  have hN_p : Measurable fun p : UnifiedSpace H R =>
      (PathSample.linkRegime (extractHyper p.1) i j b
        - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 :=
    (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp
      ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_p b).sub (hreg_p a)))
  have hInd_base : ∀ m : ℤ, ∀ θ₁ θ₂ : HyperSpace H R,
      (∀ k ≠ .linkRegimeParam i j idx m, θ₁ k = θ₂ k) →
      PathSample.baseRtt (extractHyper θ₁) i j = PathSample.baseRtt (extractHyper θ₂) i j
      ∧ PathSample.xiPairNet (extractHyper θ₁) i j = PathSample.xiPairNet (extractHyper θ₂) i j
      ∧ ∀ t, PathSample.linkRegime (extractHyper θ₁) i j t
          = PathSample.linkRegime (extractHyper θ₂) i j t := fun m θ₁ θ₂ hne => by
    refine ⟨?_, ?_, fun t => ?_⟩
    · unfold PathSample.baseRtt; rw [dite_eq_right hij, dite_eq_right hij]
      change Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
              ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
            + (7 / 20) * θ₁ (.xiPairRoute z)) + (7 / 20) * θ₁ (.pairBaseRttG z))
        = Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
              ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
            + (7 / 20) * θ₂ (.xiPairRoute z)) + (7 / 20) * θ₂ (.pairBaseRttG z))
      rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp),
        hne (.xiPairRoute z) (by simp), hne (.pairBaseRttG z) (by simp)]
    · change max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
          ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
        = max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
          ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
      rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp)]
    · change regimeIdx (pausedPath (θ₁ (.swLinkCells i j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₁ (.swLinkRateG i j))) t
        = regimeIdx (pausedPath (θ₂ (.swLinkCells i j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₂ (.swLinkRateG i j))) t
      rw [hne (.swLinkCells i j) (by simp), hne (.swLinkRateG i j) (by simp)]
  constructor
  · -- `L¹` bound
    rw [← lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal (S θ')) θ)
      ((ENNReal.measurable_ofReal.comp hS_m).indicator (measurableSet_le hmRtt measurable_const))]
    have hpt1 : ∀ p : UnifiedSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (S θ')) p.1
        = (ENNReal.ofReal c0
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiPairNet (extractHyper θ') i j))) p.1)
          * ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
              ENNReal.ofReal (Real.exp (σ * p.1 (.linkRegimeParam i j idx
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [S]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold PathSample.logNorm
        rw [Real.exp_add, Real.exp_add, Real.exp_log hc0]
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB, mul_zero, zero_mul]
    simp_rw [hpt1]
    have hW1_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal c0
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiPairNet (extractHyper θ') i j))) p.1 :=
      measurable_const.mul (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).comp
        measurable_fst)
    have hstep := lintegral_unified_regime_sum_apply_le
      (c := fun m => HyperCoord.linkRegimeParam i j idx m)
      (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
      (fun _ => by simp [hyperCoordLaw])
      hW1_m (hreg_p a) hN_p
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hwn, hreg⟩ := hInd_base m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩
        dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hwn]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2])
      (f := fun x => ENNReal.ofReal (Real.exp (σ * x))) (by fun_prop)
      (C := ENNReal.ofReal (Real.exp (σ ^ 2 / 2)))
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ σ))
    refine hstep.trans ?_
    have hm_in : Measurable fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * α * PathSample.xiPairNet (extractHyper θ') i j))) θ
        * ((((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1) :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 1)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew1 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal c0
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal c0
          * (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * α * PathSample.xiPairNet (extractHyper θ') i j))) p.1
              * ((((PathSample.linkRegime (extractHyper p.1) i j b
                  - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1)) :=
      fun p => by simp only [Nat.cast_one, one_mul, pow_one, mul_assoc]
    simp_rw [hrew1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_in]
    have hc1 := hprod_core 1 (Or.inl rfl)
    simp only [↓reduceIte] at hc1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 zero_le) zero_le).trans_eq ?_
    have h1 := fpTruncXiNetExp_nonneg α B
    have h2 := fpLinkSwFactor1_nonneg hW
    simp only [Nat.cast_one, one_mul]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; ring
  · -- `L²` bound via `sq_sum_le_card_mul_sum_sq`
    rw [← lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((S θ') ^ 2)) θ)
      ((ENNReal.measurable_ofReal.comp (hS_m.pow_const 2)).indicator
        (measurableSet_le hmRtt measurable_const))]
    have hpt2 : ∀ p : UnifiedSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((S θ') ^ 2)) p.1
        ≤ (ENNReal.ofReal (c0 ^ 2)
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((2 * α) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞))
          * ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
              ENNReal.ofReal (Real.exp ((2 * σ) * p.1 (.linkRegimeParam i j idx
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB,
          ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (sq_nonneg c0), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [S]
        set N := (PathSample.linkRegime (extractHyper p.1) i j b
          - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
          (f := fun k => PathSample.logNorm (Real.log c0 + α * PathSample.xiPairNet (extractHyper p.1) i j) σ
            (p.1 (.linkRegimeParam i j idx (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))))
        rw [Finset.card_range] at hcs
        refine hcs.trans_eq ?_
        rw [show c0 ^ 2 * Real.exp (2 * α * PathSample.xiPairNet (extractHyper p.1) i j) * (N : ℝ)
            * ∑ k ∈ Finset.range N, Real.exp (2 * σ * p.1 (.linkRegimeParam i j idx
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))
          = (N : ℝ) * (c0 ^ 2 * Real.exp (2 * α * PathSample.xiPairNet (extractHyper p.1) i j)
            * ∑ k ∈ Finset.range N, Real.exp (2 * σ * p.1 (.linkRegimeParam i j idx
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) by ring]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold PathSample.logNorm
        rw [← Real.exp_natCast_mul]
        have hlog : (2 : ℝ) * Real.log c0 = Real.log (c0 ^ 2) := by rw [Real.log_pow]; push_cast; rfl
        have harg : ((2 : ℕ) : ℝ) * (Real.log c0 + α * PathSample.xiPairNet (extractHyper p.1) i j
              + σ * p.1 (.linkRegimeParam i j idx (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))
            = Real.log (c0 ^ 2) + (2 * α * PathSample.xiPairNet (extractHyper p.1) i j
              + 2 * σ * p.1 (.linkRegimeParam i j idx (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))) := by
          push_cast; rw [← hlog]; ring
        rw [harg, Real.exp_add, Real.exp_log (pow_pos hc0 2), Real.exp_add, ← mul_assoc]
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]; simp
    refine (lintegral_mono hpt2).trans ?_
    have hW2_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (c0 ^ 2)
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp ((2 * α) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
          * (((PathSample.linkRegime (extractHyper p.1) i j b
              - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) :=
      ((measurable_const.mul (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).comp
        measurable_fst)).mul ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hN_p))
    have hstep := lintegral_unified_regime_sum_apply_le
      (c := fun m => HyperCoord.linkRegimeParam i j idx m)
      (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
      (fun _ => by simp [hyperCoordLaw])
      hW2_m (hreg_p a) hN_p
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hwn, hreg⟩ := hInd_base m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩
        dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hwn, hreg a, hreg b]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2, hreg a, hreg b])
      (f := fun x => ENNReal.ofReal (Real.exp ((2 * σ) * x))) (by fun_prop)
      (C := ENNReal.ofReal (Real.exp ((2 * σ) ^ 2 / 2)))
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ (2 * σ)))
    refine hstep.trans ?_
    have hm_in : Measurable fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * α * PathSample.xiPairNet (extractHyper θ') i j))) θ
        * ((((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 2)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew2 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal (c0 ^ 2)
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((2 * α) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal (c0 ^ 2)
          * (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * α * PathSample.xiPairNet (extractHyper θ') i j))) p.1
              * ((((PathSample.linkRegime (extractHyper p.1) i j b
                  - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2)) :=
      fun p => by simp only [Nat.cast_ofNat, sq, mul_assoc]
    simp_rw [hrew2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_in]
    have hc2 := hprod_core 2 (Or.inr rfl)
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hc2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc2 zero_le) zero_le).trans_eq ?_
    have h1 := fpTruncXiNetExp_nonneg (2 * α) B
    have h2 := fpLinkSwFactor2_nonneg hW
    simp only [Nat.cast_ofNat]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg c0),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; ring

/-- Window supremum of `dynBaseDelay i j rel ct` over `rel ∈ [a, b]` and ALL `ct : Time`. -/
def dynBaseDelayWinSup [DecidableEq H] (i j : H) (a b : Time) (p : UnifiedSpace H R) : ℝ :=
  let mLo := PathSample.linkRegime (extractHyper p.1) i j a
  let mHi := PathSample.linkRegime (extractHyper p.1) i j b
  let N_m := (mHi - mLo).toNat + 1
  let wn := PathSample.xiPairNet (extractHyper p.1) i j
  let pairTerm := ∑ k ∈ Finset.range N_m,
    PathSample.logNorm (Real.log (4 / 100000) + (8 / 5) * wn) (7 / 20)
      (p.1 (.linkRegimeParam i j 15 (mLo + (k : ℤ))))
  let dirTerm := ∑ k ∈ Finset.range N_m,
    PathSample.logNorm
      (Real.log (2 / 100000) + (8 / 5) * (wn + (3 / 10) * PathSample.xiPair (extractHyper p.1) i j))
      (7 / 20) (p.1 (.linkRegimeParam i j 16 (mLo + (k : ℤ))))
  let clkA := cumIntensity (pausedPath (p.1 (.swLinkCells i j)))
    (PathSample.linkSwRate (extractHyper p.1) i j) (PathSample.routeJumpRate (extractHyper p.1) i j) a
  let clkB := cumIntensity (pausedPath (p.1 (.swLinkCells i j)))
    (PathSample.linkSwRate (extractHyper p.1) i j) (PathSample.routeJumpRate (extractHyper p.1) i j) b
  let jLo : ℤ := ⌊pausedPath (p.2 (.routeJumpCount i j)) clkA⌋
  let jHi : ℤ := ⌊pausedPath (p.2 (.routeJumpCount i j)) clkB⌋
  let N_j := (jHi - jLo).toNat + 1
  let jmpScaleSum := ∑ k ∈ Finset.range N_m,
    PathSample.logNorm (Real.log (4 / 100000) + (8 / 5) * wn) (7 / 20)
      (p.1 (.linkRegimeParam i j 18 (mLo + (k : ℤ))))
  let jmpExpSum := ∑ r ∈ Finset.range N_j, max 0 (p.2 (.routeJumpExp i j (jLo + (r : ℤ))))
  pairTerm + dirTerm + jmpScaleSum * jmpExpSum

theorem dynBaseDelayWinSup_nonneg [DecidableEq H] (i j : H) (a b : Time) (p : UnifiedSpace H R) :
    0 ≤ dynBaseDelayWinSup i j a b p := by
  unfold dynBaseDelayWinSup
  exact add_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ => (PathSample.logNorm_pos _ _ _).le)
      (Finset.sum_nonneg fun _ _ => (PathSample.logNorm_pos _ _ _).le))
    (mul_nonneg (Finset.sum_nonneg fun _ _ => (PathSample.logNorm_pos _ _ _).le)
      (Finset.sum_nonneg fun _ _ => le_max_left _ _))

/-- Pointwise domination: for all `rel ∈ [a, b]` and ALL `ct : Time`,
`dynBaseDelay i j rel ct ≤ dynBaseDelayWinSup i j a b p`. -/
theorem dynBaseDelay_le_winSup [DecidableEq H] (i j : H) {a b rel ct : Time}
    (h1 : a ≤ rel) (h2 : rel ≤ b) (p : UnifiedSpace H R) :
    PathSample.dynBaseDelay (extractHyper p.1) (extractDyn p.2) i j rel ct
      ≤ dynBaseDelayWinSup i j a b p := by
  unfold PathSample.dynBaseDelay dynBaseDelayWinSup
  set mLo := PathSample.linkRegime (extractHyper p.1) i j a
  set m := PathSample.linkRegime (extractHyper p.1) i j rel
  set mHi := PathSample.linkRegime (extractHyper p.1) i j b
  have hmLo : mLo ≤ m := by
    unfold mLo m PathSample.linkRegime regimeIdx
    exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h1
      (PathSample.logNorm_pos _ _ _).le))
  have hmHi : m ≤ mHi := by
    unfold m mHi PathSample.linkRegime regimeIdx
    exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h2
      (PathSample.logNorm_pos _ _ _).le))
  have hmem_m : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by
    rw [Finset.mem_range]; omega
  have hidx_m : mLo + ((m - mLo).toNat : ℤ) = m := by omega
  have hlam_nn : 0 ≤ PathSample.linkSwRate (extractHyper p.1) i j := (PathSample.logNorm_pos _ _ _).le
  have hclkLo : cumIntensity (pausedPath (p.1 (.swLinkCells i j)))
        (PathSample.linkSwRate (extractHyper p.1) i j) (PathSample.routeJumpRate (extractHyper p.1) i j) a
      ≤ cumIntensity (pausedPath (p.1 (.swLinkCells i j)))
        (PathSample.linkSwRate (extractHyper p.1) i j) (PathSample.routeJumpRate (extractHyper p.1) i j) rel :=
    cumIntensity_mono (pausedPath_monotone _) hlam_nn (fun _ => (PathSample.logNorm_pos _ _ _).le) h1
  have hclkHi : cumIntensity (pausedPath (p.1 (.swLinkCells i j)))
        (PathSample.linkSwRate (extractHyper p.1) i j) (PathSample.routeJumpRate (extractHyper p.1) i j) rel
      ≤ cumIntensity (pausedPath (p.1 (.swLinkCells i j)))
        (PathSample.linkSwRate (extractHyper p.1) i j) (PathSample.routeJumpRate (extractHyper p.1) i j) b :=
    cumIntensity_mono (pausedPath_monotone _) hlam_nn (fun _ => (PathSample.logNorm_pos _ _ _).le) h2
  set jLo : ℤ := ⌊pausedPath (p.2 (.routeJumpCount i j))
    (cumIntensity (pausedPath (p.1 (.swLinkCells i j)))
      (PathSample.linkSwRate (extractHyper p.1) i j) (PathSample.routeJumpRate (extractHyper p.1) i j) a)⌋
  set jIdx : ℤ := ⌊pausedPath (p.2 (.routeJumpCount i j))
    (cumIntensity (pausedPath (p.1 (.swLinkCells i j)))
      (PathSample.linkSwRate (extractHyper p.1) i j) (PathSample.routeJumpRate (extractHyper p.1) i j) rel)⌋
  set jHi : ℤ := ⌊pausedPath (p.2 (.routeJumpCount i j))
    (cumIntensity (pausedPath (p.1 (.swLinkCells i j)))
      (PathSample.linkSwRate (extractHyper p.1) i j) (PathSample.routeJumpRate (extractHyper p.1) i j) b)⌋
  have hjLo : jLo ≤ jIdx := Int.floor_mono (pausedPath_monotone _ hclkLo)
  have hjHi : jIdx ≤ jHi := Int.floor_mono (pausedPath_monotone _ hclkHi)
  have hmem_j : (jIdx - jLo).toNat ∈ Finset.range ((jHi - jLo).toNat + 1) := by
    rw [Finset.mem_range]; omega
  have hidx_j : jLo + ((jIdx - jLo).toNat : ℤ) = jIdx := by omega
  have hu1 : unitMod (PathSample.pairGP (extractHyper p.1) i j ct) ≤ 1 := by
    unfold unitMod
    have h := (abs_le.mp (abs_tanh_le_one (PathSample.pairGP (extractHyper p.1) i j ct))).2
    linarith
  have hu2 : unitMod (PathSample.linkGP (extractHyper p.1) i j 3 rel) ≤ 1 := by
    unfold unitMod
    have h := (abs_le.mp (abs_tanh_le_one (PathSample.linkGP (extractHyper p.1) i j 3 rel))).2
    linarith
  have hp1 : PathSample.logNorm (Real.log (4 / 100000) + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
        (7 / 20) (p.1 (.linkRegimeParam i j 15 m))
        * unitMod (PathSample.pairGP (extractHyper p.1) i j ct)
      ≤ ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
          PathSample.logNorm (Real.log (4 / 100000) + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
            (7 / 20) (p.1 (.linkRegimeParam i j 15 (mLo + (k : ℤ)))) := by
    have hle := Finset.single_le_sum (f := fun k : ℕ =>
        PathSample.logNorm (Real.log (4 / 100000) + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
          (7 / 20) (p.1 (.linkRegimeParam i j 15 (mLo + (k : ℤ)))))
      (fun _ _ => (PathSample.logNorm_pos _ _ _).le) hmem_m
    rw [hidx_m] at hle
    exact (mul_le_of_le_one_right (PathSample.logNorm_pos _ _ _).le hu1).trans hle
  have hp2 : PathSample.logNorm (Real.log (2 / 100000)
          + 8 / 5 * (PathSample.xiPairNet (extractHyper p.1) i j
            + 3 / 10 * PathSample.xiPair (extractHyper p.1) i j))
        (7 / 20) (p.1 (.linkRegimeParam i j 16 m))
        * unitMod (PathSample.linkGP (extractHyper p.1) i j 3 rel)
      ≤ ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
          PathSample.logNorm (Real.log (2 / 100000)
              + 8 / 5 * (PathSample.xiPairNet (extractHyper p.1) i j
                + 3 / 10 * PathSample.xiPair (extractHyper p.1) i j))
            (7 / 20) (p.1 (.linkRegimeParam i j 16 (mLo + (k : ℤ)))) := by
    have hle := Finset.single_le_sum (f := fun k : ℕ =>
        PathSample.logNorm (Real.log (2 / 100000)
            + 8 / 5 * (PathSample.xiPairNet (extractHyper p.1) i j
              + 3 / 10 * PathSample.xiPair (extractHyper p.1) i j))
          (7 / 20) (p.1 (.linkRegimeParam i j 16 (mLo + (k : ℤ)))))
      (fun _ _ => (PathSample.logNorm_pos _ _ _).le) hmem_m
    rw [hidx_m] at hle
    exact (mul_le_of_le_one_right (PathSample.logNorm_pos _ _ _).le hu2).trans hle
  have hp3 : PathSample.logNorm (Real.log (4 / 100000) + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
        (7 / 20) (p.1 (.linkRegimeParam i j 18 m)) * max 0 (p.2 (.routeJumpExp i j jIdx))
      ≤ (∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
          PathSample.logNorm (Real.log (4 / 100000) + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
            (7 / 20) (p.1 (.linkRegimeParam i j 18 (mLo + (k : ℤ)))))
        * (∑ r ∈ Finset.range ((jHi - jLo).toNat + 1),
          max 0 (p.2 (.routeJumpExp i j (jLo + (r : ℤ))))) := by
    have hle1 := Finset.single_le_sum (f := fun k : ℕ =>
        PathSample.logNorm (Real.log (4 / 100000) + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
          (7 / 20) (p.1 (.linkRegimeParam i j 18 (mLo + (k : ℤ)))))
      (fun _ _ => (PathSample.logNorm_pos _ _ _).le) hmem_m
    rw [hidx_m] at hle1
    have hle2 := Finset.single_le_sum (f := fun r : ℕ => max 0 (p.2 (.routeJumpExp i j (jLo + (r : ℤ)))))
      (fun _ _ => le_max_left _ _) hmem_j
    rw [hidx_j] at hle2
    exact mul_le_mul hle1 hle2 (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ => (PathSample.logNorm_pos _ _ _).le)
  exact add_le_add (add_le_add hp1 hp2) hp3

/-- Closed-form route-jump Poisson-Exponential `L¹` and `L²` multipliers over width `W ≥ 0`. -/
def fpRouteJumpFactor1 (W : ℝ) : ℝ :=
  1 + W * (1 / 120 : ℝ) * Real.exp (8 / 25)

def fpRouteJumpFactor2 (W : ℝ) : ℝ :=
  2 * (1 + 3 * W * (1 / 120 : ℝ) * Real.exp (8 / 25)
    + W ^ 2 * (1 / 120 : ℝ) ^ 2 * Real.exp (32 / 25))

/-- Closed-form truncated `L¹` and `L²` bounds on `dynBaseDelayWinSup i j a b` over `{baseRtt i j ≤ B}`. -/
def fpPairAmpWinTruncL1 (B W : ℝ) : ℝ :=
  (4 / 100000 : ℝ) * Real.exp ((7 / 20 : ℝ) ^ 2 / 2) * fpLinkSwFactor1 W
    * (2 * fpTruncXiNetExp (8 / 5) B)

def fpPairAmpWinTruncSq (B W : ℝ) : ℝ :=
  (4 / 100000 : ℝ) ^ 2 * Real.exp ((7 / 10 : ℝ) ^ 2 / 2) * fpLinkSwFactor2 W
    * (2 * fpTruncXiNetExp (16 / 5) B)

def fpDirAmpWinL1 (W : ℝ) : ℝ :=
  (2 / 100000 : ℝ) * Real.exp ((7 / 20 : ℝ) ^ 2 / 2 + (12 / 25 : ℝ) ^ 2 / 2 + (8 / 5 : ℝ) ^ 2 / 2)
    * fpLinkSwFactor1 W * 2

def fpDirAmpWinSq (W : ℝ) : ℝ :=
  (2 / 100000 : ℝ) ^ 2 * Real.exp ((7 / 10 : ℝ) ^ 2 / 2 + (24 / 25 : ℝ) ^ 2 / 2 + (16 / 5 : ℝ) ^ 2 / 2)
    * fpLinkSwFactor2 W * 2

def fpDynBaseWinTruncL1 (B W : ℝ) : ℝ :=
  fpPairAmpWinTruncL1 B W + fpDirAmpWinL1 W + fpPairAmpWinTruncL1 B W * fpRouteJumpFactor1 W

def fpDynBaseWinTruncSq (B W : ℝ) : ℝ :=
  3 * (fpPairAmpWinTruncSq B W + fpDirAmpWinSq W + fpPairAmpWinTruncSq B W * fpRouteJumpFactor2 W)

theorem fpDynBaseWinTruncL1_nonneg (B : ℝ) {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpDynBaseWinTruncL1 B W := by
  unfold fpDynBaseWinTruncL1 fpPairAmpWinTruncL1 fpDirAmpWinL1 fpRouteJumpFactor1
  have := fpLinkSwFactor1_nonneg hW; have := fpTruncXiNetExp_nonneg (8 / 5) B; positivity

theorem fpDynBaseWinTruncSq_nonneg (B : ℝ) {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpDynBaseWinTruncSq B W := by
  unfold fpDynBaseWinTruncSq fpPairAmpWinTruncSq fpDirAmpWinSq fpRouteJumpFactor2
  have := fpLinkSwFactor2_nonneg hW; have := fpTruncXiNetExp_nonneg (16 / 5) B; positivity

/-- Untruncated `L¹` and `L²` bounds for `dirTerm` in `dynBaseDelayWinSup` (`~0.54 ms` RMS even
without `{baseRtt ≤ B}` truncation!). -/
private theorem unified_dirAmpWinSum_moments_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    {a b : Time} (hab : a ≤ b) :
    let D : HyperSpace H R → ℝ := fun θ =>
      let mLo := PathSample.linkRegime (extractHyper θ) i j a
      let mHi := PathSample.linkRegime (extractHyper θ) i j b
      ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
        PathSample.logNorm
          (Real.log (2 / 100000) + (8 / 5) * (PathSample.xiPairNet (extractHyper θ) i j
            + (3 / 10) * PathSample.xiPair (extractHyper θ) i j))
          (7 / 20) (θ (.linkRegimeParam i j 16 (mLo + (k : ℤ))))
    (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (D θ) ∂hyperMeasure
      ≤ ENNReal.ofReal (fpDirAmpWinL1 (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((D θ) ^ 2) ∂hyperMeasure
      ≤ ENNReal.ofReal (fpDirAmpWinSq (b - a))) := by
  intro D
  set z := pairOf i j hij
  have hW : 0 ≤ b - a := sub_nonneg.mpr hab
  have hreg_m : ∀ t : Time, Measurable fun θ : HyperSpace H R =>
      PathSample.linkRegime (extractHyper θ) i j t := fun t => by
    have hsw_m : Measurable fun θ : HyperSpace H R => (θ (.swLinkCells i j) : Cells) :=
      measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)
    have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j := by
      have hrew : (fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j)
          = fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)) := funext fun _ => rfl
      rw [hrew]; fun_prop
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      (hsw_m.prodMk (hlam_m.mul measurable_const)))
  have hm_wn : Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
        = fun θ => max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
            ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j)) := funext fun _ => rfl
    rw [h1]; fun_prop
  have hm_xp : Measurable fun θ : HyperSpace H R => PathSample.xiPair (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.xiPair (extractHyper θ) i j)
        = fun θ => θ (.xiPairRoute z) := funext fun θ => by
      unfold PathSample.xiPair; rw [dite_eq_right hij]; rfl
    rw [h1]; fun_prop
  have hN_eq : ∀ θ : HyperSpace H R,
      (((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ)
        = 1 + ((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ) := fun θ => by
    have hle : PathSample.linkRegime (extractHyper θ) i j a
        ≤ PathSample.linkRegime (extractHyper θ) i j b := by
      unfold PathSample.linkRegime regimeIdx
      exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left hab
        (PathSample.logNorm_pos _ _ _).le))
    have h0 : 0 ≤ PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a := sub_nonneg.mpr hle
    have hto : ((PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a).toNat : ℤ)
        = PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a := Int.toNat_of_nonneg h0
    have htoR : (((PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a).toNat : ℕ) : ℝ)
        = ((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ) := by exact_mod_cast hto
    push_cast; rw [Int.cast_sub] at htoR; linarith
  have hind_mul : ∀ {f1 f2 : HyperSpace H R → ℝ≥0∞}, Measurable f1 → Measurable f2 →
      IndepFun f1 f2 hyperMeasure →
      ∫⁻ θ, f1 θ * f2 θ ∂hyperMeasure = (∫⁻ θ, f1 θ ∂hyperMeasure) * (∫⁻ θ, f2 θ ∂hyperMeasure) := by
    intro f1 f2 hm1 hm2 hind
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp hind
    have h1 := lintegral_map' (μ := hyperMeasure) (measurable_fst.mul measurable_snd).aemeasurable
      (hm1.prodMk hm2).aemeasurable
    rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
    dsimp only [Pi.mul_apply] at h1; rw [← h1]
    have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(hyperMeasure.map f2)
        = x * ∫⁻ y : ℝ≥0∞, y ∂(hyperMeasure.map f2) := fun x => lintegral_const_mul x measurable_id
    simp_rw [hpull]
    rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hm1.aemeasurable,
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hm2.aemeasurable]
  -- Independent product bound on `exp(k*(8/5)*wn) * exp(k*(12/25)*xiPairRoute z) * N_m^k`
  have hprod_dir : ∀ (k : ℕ) (hk : k = 1 ∨ k = 2),
      ∫⁻ θ : HyperSpace H R,
          ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5)) * PathSample.xiPairNet (extractHyper θ) i j))
          * ENNReal.ofReal (Real.exp (((k : ℝ) * (12 / 25)) * θ (.xiPairRoute z)))
          * ((((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
        ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * Real.exp (((k : ℝ) * (8 / 5)) ^ 2 / 2))
        * (ENNReal.ofReal (Real.exp (((k : ℝ) * (12 / 25)) ^ 2 / 2))
          * ENNReal.ofReal (if k = 1 then fpLinkSwFactor1 (b - a) else fpLinkSwFactor2 (b - a))) := by
    intro k hk
    let f1 : HyperSpace H R → ℝ≥0∞ := fun θ =>
      ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5)) * PathSample.xiPairNet (extractHyper θ) i j))
    let f2 : HyperSpace H R → ℝ≥0∞ := fun θ =>
      ENNReal.ofReal (Real.exp (((k : ℝ) * (12 / 25)) * θ (.xiPairRoute z)))
    let f3 : HyperSpace H R → ℝ≥0∞ := fun θ =>
      ((((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
    have hf1_m : Measurable f1 := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul hm_wn))
    have hf2_m : Measurable f2 := by dsimp only [f2]; fun_prop
    have hf3_m : Measurable f3 :=
      (Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a)))
    have hI23 : IndepFun f2 f3 hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiPairRoute z}) (T := {.swLinkRateG i j, .swLinkCells i j})
        (by rw [Set.disjoint_singleton_left]; simp)
        (f' := fun u => ENNReal.ofReal (Real.exp (((k : ℝ) * (12 / 25)) * u ⟨.xiPairRoute z, rfl⟩)))
        (g' := fun v => ((((regimeIdx (pausedPath (v ⟨.swLinkCells i j, by simp⟩))
            (Real.exp (Real.log (1 / 300) + 1 * v ⟨.swLinkRateG i j, by simp⟩)) b
          - regimeIdx (pausedPath (v ⟨.swLinkCells i j, by simp⟩))
            (Real.exp (Real.log (1 / 300) + 1 * v ⟨.swLinkRateG i j, by simp⟩)) a).toNat
          + 1 : ℕ) : ℝ≥0∞) ^ k))
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by
          have hm_lam : Measurable fun v : ((c : {c : HyperCoord H R //
              c ∈ ({.swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))}) → c.1.Val) =>
              Real.exp (Real.log (1 / 300) + 1 * v ⟨.swLinkRateG i j, by simp⟩) := by fun_prop
          let cSw' : {c : HyperCoord H R //
              c ∈ ({.swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))} :=
            ⟨.swLinkCells i j, by simp⟩
          have hm_c : Measurable fun v : ((c : {c : HyperCoord H R //
              c ∈ ({.swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))}) → c.1.Val) =>
              (v cSw' : Cells) := measurable_pi_apply cSw'
          have hm_rb := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
            (hm_c.prodMk (hm_lam.mul_const b)))
          have hm_ra := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
            (hm_c.prodMk (hm_lam.mul_const a)))
          exact (Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
            ((Measurable.of_discrete (f := Int.toNat)).comp (hm_rb.sub hm_ra)))
    have hI1 : IndepFun f1 (fun θ => f2 θ * f3 θ) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
        (T := {.xiPairRoute z, .swLinkRateG i j, .swLinkCells i j})
        (by
          rw [Set.disjoint_left]; intro c hc
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
          rcases hc with rfl | rfl | rfl <;> simp)
        (f' := fun u => ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5))
          * max ((4 / 5) * u ⟨.xiGlobalNet, Set.mem_insert _ _⟩
              + (3 / 5) * u ⟨.xiHostNet i, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Set.mem_insert _ _⟩
              + (3 / 5) * u ⟨.xiHostNet j, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)⟩))))
        (g' := fun v => ENNReal.ofReal (Real.exp (((k : ℝ) * (12 / 25))
            * v ⟨.xiPairRoute z, by simp⟩))
          * ((((regimeIdx (pausedPath (v ⟨.swLinkCells i j, by simp⟩))
              (Real.exp (Real.log (1 / 300) + 1 * v ⟨.swLinkRateG i j, by simp⟩)) b
            - regimeIdx (pausedPath (v ⟨.swLinkCells i j, by simp⟩))
              (Real.exp (Real.log (1 / 300) + 1 * v ⟨.swLinkRateG i j, by simp⟩)) a).toNat
            + 1 : ℕ) : ℝ≥0∞) ^ k))
        (fun _ => rfl) (fun _ => rfl) (by
          have h1 : Measurable fun u : ((c : {c : HyperCoord H R //
              c ∈ ({.xiGlobalNet, .xiHostNet i, .xiHostNet j} : Set (HyperCoord H R))}) → c.1.Val) =>
              (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp⟩ + (3 / 5) * u ⟨.xiHostNet i, by simp⟩ := by fun_prop
          have h2 : Measurable fun u : ((c : {c : HyperCoord H R //
              c ∈ ({.xiGlobalNet, .xiHostNet i, .xiHostNet j} : Set (HyperCoord H R))}) → c.1.Val) =>
              (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp⟩ + (3 / 5) * u ⟨.xiHostNet j, by simp⟩ := by fun_prop
          exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul (h1.max h2)))) (by
          have hm_lam : Measurable fun v : ((c : {c : HyperCoord H R //
              c ∈ ({.xiPairRoute z, .swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))}) → c.1.Val) =>
              Real.exp (Real.log (1 / 300) + 1 * v ⟨.swLinkRateG i j, by simp⟩) := by fun_prop
          let cSw' : {c : HyperCoord H R //
              c ∈ ({.xiPairRoute z, .swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))} :=
            ⟨.swLinkCells i j, by simp⟩
          have hm_c : Measurable fun v : ((c : {c : HyperCoord H R //
              c ∈ ({.xiPairRoute z, .swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))}) → c.1.Val) =>
              (v cSw' : Cells) := measurable_pi_apply cSw'
          have hm_rb := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
            (hm_c.prodMk (hm_lam.mul_const b)))
          have hm_ra := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
            (hm_c.prodMk (hm_lam.mul_const a)))
          exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul (measurable_pi_apply _)))).mul
            ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
              ((Measurable.of_discrete (f := Int.toNat)).comp (hm_rb.sub hm_ra))))
    have hrew : ∀ θ : HyperSpace H R, f1 θ * f2 θ * f3 θ = f1 θ * (f2 θ * f3 θ) := fun _ => mul_assoc _ _ _
    change ∫⁻ θ, f1 θ * f2 θ * f3 θ ∂hyperMeasure ≤ _
    simp_rw [hrew]
    have hm23 : Measurable fun θ : HyperSpace H R => f2 θ * f3 θ := hf2_m.mul hf3_m
    rw [hind_mul hf1_m hm23 hI1, hind_mul hf2_m hf3_m hI23,
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiPairRoute z)) ((k : ℝ) * (12 / 25))]
    have hf3_eq : ∫⁻ θ, f3 θ ∂hyperMeasure
        = ENNReal.ofReal (if k = 1 then fpLinkSwFactor1 (b - a) else fpLinkSwFactor2 (b - a)) := by
      have hptS : ∀ θ : HyperSpace H R, f3 θ
          = ENNReal.ofReal ((1 + ((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ)) ^ k) := fun θ => by
        dsimp only [f3]; rw [← hN_eq θ, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp_rw [hptS]
      rcases hk with rfl | rfl
      · simp only [pow_one, ↓reduceIte]; exact (unified_linkRegime_count_moments_eq i j hab).1
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        exact (unified_linkRegime_count_moments_eq i j hab).2
    have hf1_le : ∫⁻ θ, f1 θ ∂hyperMeasure
        ≤ ENNReal.ofReal (2 * Real.exp (((k : ℝ) * (8 / 5)) ^ 2 / 2)) := by
      have hpt : ∀ θ : HyperSpace H R, f1 θ
          ≤ ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5)) * PathSample.xiNet (extractHyper θ) i))
            + ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5)) * PathSample.xiNet (extractHyper θ) j)) :=
        fun θ => by
          dsimp only [f1]; unfold PathSample.xiPairNet
          rcases le_total (PathSample.xiNet (extractHyper θ) i) (PathSample.xiNet (extractHyper θ) j)
              with hle | hle
          · rw [max_eq_right hle]; exact le_add_self
          · rw [max_eq_left hle]; exact le_self_add
      have hxi_int : ∀ h : H,
          ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5))
            * PathSample.xiNet (extractHyper θ) h)) ∂hyperMeasure
          = ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5)) ^ 2 / 2)) := fun h => by
        have hfac : ∀ θ : HyperSpace H R,
            ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5)) * PathSample.xiNet (extractHyper θ) h))
            = ENNReal.ofReal (Real.exp (((k : ℝ) * (32 / 25)) * θ .xiGlobalNet))
              * ENNReal.ofReal (Real.exp (((k : ℝ) * (24 / 25)) * θ (.xiHostNet h))) := fun θ => by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2
          change (k : ℝ) * (8 / 5) * ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet h)) = _; ring
        simp_rw [hfac]
        have hI : IndepFun
            (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (((k : ℝ) * (32 / 25)) * θ .xiGlobalNet)))
            (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (((k : ℝ) * (24 / 25)) * θ (.xiHostNet h))))
            hyperMeasure :=
          indepFun_hyper_of_disjoint (S := {.xiGlobalNet}) (T := {.xiHostNet h})
            (by rw [Set.disjoint_singleton]; simp)
            (f' := fun u => ENNReal.ofReal (Real.exp (((k : ℝ) * (32 / 25)) * u ⟨.xiGlobalNet, rfl⟩)))
            (g' := fun v => ENNReal.ofReal (Real.exp (((k : ℝ) * (24 / 25)) * v ⟨.xiHostNet h, rfl⟩)))
            (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
        rw [hind_mul (by fun_prop) (by fun_prop) hI,
          lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp .xiGlobalNet) ((k : ℝ) * (32 / 25)),
          lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostNet h)) ((k : ℝ) * (24 / 25)),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      have hm_xiI : Measurable fun θ : HyperSpace H R =>
          ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5)) * PathSample.xiNet (extractHyper θ) i)) := by
        have h1 : ∀ θ : HyperSpace H R, PathSample.xiNet (extractHyper θ) i
            = (4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i) := fun _ => rfl
        simp_rw [h1]; fun_prop
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left hm_xiI, hxi_int i, hxi_int j,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
    rw [hf3_eq]
    exact mul_le_mul_of_nonneg_right hf1_le zero_le
  have hD_m : Measurable D := by
    have hrew : D = fun θ => ∑' m : ℤ, ({θ' : HyperSpace H R |
        PathSample.linkRegime (extractHyper θ') i j a = m}).indicator
        (fun θ' => ∑' n : ℕ, ({θ'' : HyperSpace H R |
          (PathSample.linkRegime (extractHyper θ'') i j b
            - PathSample.linkRegime (extractHyper θ'') i j a).toNat + 1 = n}).indicator
          (fun θ'' => ∑ k ∈ Finset.range n,
            Real.exp (Real.log (2 / 100000) + (8 / 5) * (PathSample.xiPairNet (extractHyper θ'') i j
              + (3 / 10) * PathSample.xiPair (extractHyper θ'') i j)
              + (7 / 20) * θ'' (.linkRegimeParam i j 16 (m + (k : ℤ))))) θ') θ := funext fun θ => by
      rw [tsum_eq_single (PathSample.linkRegime (extractHyper θ) i j a)]
      · rw [Set.indicator_of_mem rfl]
        rw [tsum_eq_single ((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1)]
        · rw [Set.indicator_of_mem rfl]; rfl
        · intro n hn; exact Set.indicator_of_notMem (Ne.symm hn) _
      · intro m hm; exact Set.indicator_of_notMem (Ne.symm hm) _
    rw [hrew]
    refine Measurable.tsum fun m => ?_
    refine (Measurable.tsum fun n => ?_).indicator (measurableSet_eq_fun (hreg_m a) measurable_const)
    have hN_m : Measurable fun θ : HyperSpace H R =>
        (PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 :=
      (Measurable.of_discrete (f := fun r : ℕ => r + 1)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a)))
    refine (Finset.measurable_sum _ fun k _ => ?_).indicator (measurableSet_eq_fun hN_m measurable_const)
    exact Real.measurable_exp.comp ((measurable_const.add (measurable_const.mul (hm_wn.add
      (measurable_const.mul hm_xp)))).add (measurable_const.mul (measurable_pi_apply _)))
  have hreg_p : ∀ t : Time, Measurable fun p : UnifiedSpace H R =>
      PathSample.linkRegime (extractHyper p.1) i j t := fun t => (hreg_m t).comp measurable_fst
  have hN_p : Measurable fun p : UnifiedSpace H R =>
      (PathSample.linkRegime (extractHyper p.1) i j b
        - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 :=
    (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp
      ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_p b).sub (hreg_p a)))
  have hInd_dir : ∀ m : ℤ, ∀ θ₁ θ₂ : HyperSpace H R,
      (∀ k ≠ .linkRegimeParam i j 16 m, θ₁ k = θ₂ k) →
      PathSample.xiPairNet (extractHyper θ₁) i j = PathSample.xiPairNet (extractHyper θ₂) i j
      ∧ θ₁ (.xiPairRoute z) = θ₂ (.xiPairRoute z)
      ∧ ∀ t, PathSample.linkRegime (extractHyper θ₁) i j t
          = PathSample.linkRegime (extractHyper θ₂) i j t := fun m θ₁ θ₂ hne => by
    refine ⟨?_, hne (.xiPairRoute z) (by simp), fun t => ?_⟩
    · change max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
          ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
        = max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
          ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
      rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp)]
    · change regimeIdx (pausedPath (θ₁ (.swLinkCells i j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₁ (.swLinkRateG i j))) t
        = regimeIdx (pausedPath (θ₂ (.swLinkCells i j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₂ (.swLinkRateG i j))) t
      rw [hne (.swLinkCells i j) (by simp), hne (.swLinkRateG i j) (by simp)]
  have hxp_eq : ∀ θ : HyperSpace H R, PathSample.xiPair (extractHyper θ) i j = θ (.xiPairRoute z) :=
    fun θ => by unfold PathSample.xiPair; rw [dite_eq_right hij]; rfl
  constructor
  · -- `L¹`
    rw [← lintegral_unified_fst (f := fun θ : HyperSpace H R => ENNReal.ofReal (D θ))
      (ENNReal.measurable_ofReal.comp hD_m)]
    have hpt1 : ∀ p : UnifiedSpace H R, ENNReal.ofReal (D p.1)
        = (ENNReal.ofReal (2 / 100000)
            * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * PathSample.xiPairNet (extractHyper p.1) i j))
            * ENNReal.ofReal (Real.exp ((12 / 25 : ℝ) * p.1 (.xiPairRoute z))))
          * ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
              ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) * p.1 (.linkRegimeParam i j 16
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) := fun p => by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [D]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold PathSample.logNorm; rw [hxp_eq p.1]
      have harg : Real.log (2 / 100000)
            + (8 / 5) * (PathSample.xiPairNet (extractHyper p.1) i j + (3 / 10) * p.1 (.xiPairRoute z))
            + (7 / 20) * p.1 (.linkRegimeParam i j 16 (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))
          = Real.log (2 / 100000) + ((8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
            + ((12 / 25) * p.1 (.xiPairRoute z)
              + (7 / 20) * p.1 (.linkRegimeParam i j 16 (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) := by
        ring
      rw [harg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]; ring
    simp_rw [hpt1]
    have hW1_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (2 / 100000)
          * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * PathSample.xiPairNet (extractHyper p.1) i j))
          * ENNReal.ofReal (Real.exp ((12 / 25 : ℝ) * p.1 (.xiPairRoute z))) :=
      (measurable_const.mul ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).comp measurable_fst)).mul (by fun_prop)
    have hstep := lintegral_unified_regime_sum_apply_le
      (c := fun m => HyperCoord.linkRegimeParam i j 16 m)
      (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
      (fun _ => by simp [hyperCoordLaw])
      hW1_m (hreg_p a) hN_p
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hwn, hxp, hreg⟩ := hInd_dir m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩
        dsimp only; rw [hwn, hxp])
      (f := fun x => ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) * x))) (by fun_prop)
      (C := ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2)))
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ (7 / 20)))
    refine hstep.trans ?_
    have hm_in : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j))
        * ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * (12 / 25) * θ (.xiPairRoute z)))
        * ((((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1) :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).mul (by fun_prop)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 1)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew1 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal (2 / 100000)
            * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * PathSample.xiPairNet (extractHyper p.1) i j))
            * ENNReal.ofReal (Real.exp ((12 / 25 : ℝ) * p.1 (.xiPairRoute z)))
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal (2 / 100000)
          * (ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j))
            * ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * (12 / 25) * p.1 (.xiPairRoute z)))
            * ((((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1)) :=
      fun p => by simp only [Nat.cast_one, one_mul, pow_one, mul_assoc]
    simp_rw [hrew1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_in]
    have hc1 := hprod_dir 1 (Or.inl rfl)
    simp only [↓reduceIte] at hc1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 zero_le) zero_le).trans_eq ?_
    have hsw := fpLinkSwFactor1_nonneg hW
    simp only [Nat.cast_one, one_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; unfold fpDirAmpWinL1
    have hex : Real.exp ((7 / 20 : ℝ) ^ 2 / 2) * Real.exp ((8 / 5 : ℝ) ^ 2 / 2)
        * Real.exp ((12 / 25 : ℝ) ^ 2 / 2)
        = Real.exp ((7 / 20 : ℝ) ^ 2 / 2 + (12 / 25 : ℝ) ^ 2 / 2 + (8 / 5 : ℝ) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp ((7 / 20 : ℝ) ^ 2 / 2) * ((2 / 100000 : ℝ)
            * (2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2)
              * (Real.exp ((12 / 25 : ℝ) ^ 2 / 2) * fpLinkSwFactor1 (b - a))))
        = (2 / 100000 : ℝ) * (Real.exp ((7 / 20 : ℝ) ^ 2 / 2) * Real.exp ((8 / 5 : ℝ) ^ 2 / 2)
            * Real.exp ((12 / 25 : ℝ) ^ 2 / 2)) * fpLinkSwFactor1 (b - a) * 2 := by ring
      _ = _ := by rw [hex]
  · -- `L²`
    rw [← lintegral_unified_fst (f := fun θ : HyperSpace H R => ENNReal.ofReal ((D θ) ^ 2))
      (ENNReal.measurable_ofReal.comp (hD_m.pow_const 2))]
    have hpt2 : ∀ p : UnifiedSpace H R, ENNReal.ofReal ((D p.1) ^ 2)
        ≤ (ENNReal.ofReal ((2 / 100000 : ℝ) ^ 2)
            * ENNReal.ofReal (Real.exp ((16 / 5 : ℝ) * PathSample.xiPairNet (extractHyper p.1) i j))
            * ENNReal.ofReal (Real.exp ((24 / 25 : ℝ) * p.1 (.xiPairRoute z)))
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞))
          * ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
              ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) * p.1 (.linkRegimeParam i j 16
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) := fun p => by
      rw [← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [D]
      set N := (PathSample.linkRegime (extractHyper p.1) i j b
        - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
        (f := fun k => PathSample.logNorm (Real.log (2 / 100000)
            + (8 / 5) * (PathSample.xiPairNet (extractHyper p.1) i j + (3 / 10) * PathSample.xiPair (extractHyper p.1) i j))
          (7 / 20) (p.1 (.linkRegimeParam i j 16 (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))))
      rw [Finset.card_range] at hcs
      refine hcs.trans_eq ?_
      rw [show (2 / 100000 : ℝ) ^ 2 * Real.exp (16 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
            * Real.exp (24 / 25 * p.1 (.xiPairRoute z)) * (N : ℝ)
            * ∑ k ∈ Finset.range N, Real.exp (7 / 10 * p.1 (.linkRegimeParam i j 16
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))
          = (N : ℝ) * ((2 / 100000 : ℝ) ^ 2
            * Real.exp (16 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
            * Real.exp (24 / 25 * p.1 (.xiPairRoute z))
            * ∑ k ∈ Finset.range N, Real.exp (7 / 10 * p.1 (.linkRegimeParam i j 16
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) by ring]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold PathSample.logNorm; rw [hxp_eq p.1, ← Real.exp_natCast_mul]
      have hlog : (2 : ℝ) * Real.log (2 / 100000 : ℝ) = Real.log ((2 / 100000 : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; rfl
      have harg : ((2 : ℕ) : ℝ) * (Real.log (2 / 100000)
            + (8 / 5) * (PathSample.xiPairNet (extractHyper p.1) i j + (3 / 10) * p.1 (.xiPairRoute z))
            + (7 / 20) * p.1 (.linkRegimeParam i j 16 (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))
          = Real.log ((2 / 100000 : ℝ) ^ 2)
            + (16 / 5 * PathSample.xiPairNet (extractHyper p.1) i j
              + (24 / 25 * p.1 (.xiPairRoute z)
                + 7 / 10 * p.1 (.linkRegimeParam i j 16 (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) := by
        push_cast; rw [← hlog]; ring
      rw [harg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]; ring
    refine (lintegral_mono hpt2).trans ?_
    have hW2_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ((2 / 100000 : ℝ) ^ 2)
          * ENNReal.ofReal (Real.exp ((16 / 5 : ℝ) * PathSample.xiPairNet (extractHyper p.1) i j))
          * ENNReal.ofReal (Real.exp ((24 / 25 : ℝ) * p.1 (.xiPairRoute z)))
          * (((PathSample.linkRegime (extractHyper p.1) i j b
              - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) :=
      (((measurable_const.mul ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).comp measurable_fst)).mul (by fun_prop)).mul
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hN_p))
    have hstep := lintegral_unified_regime_sum_apply_le
      (c := fun m => HyperCoord.linkRegimeParam i j 16 m)
      (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
      (fun _ => by simp [hyperCoordLaw])
      hW2_m (hreg_p a) hN_p
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hwn, hxp, hreg⟩ := hInd_dir m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩
        dsimp only; rw [hwn, hxp, hreg a, hreg b])
      (f := fun x => ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) * x))) (by fun_prop)
      (C := ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) ^ 2 / 2)))
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ (7 / 10)))
    refine hstep.trans ?_
    have hm_in : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j))
        * ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * (12 / 25) * θ (.xiPairRoute z)))
        * ((((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).mul (by fun_prop)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 2)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew2 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal ((2 / 100000 : ℝ) ^ 2)
            * ENNReal.ofReal (Real.exp ((16 / 5 : ℝ) * PathSample.xiPairNet (extractHyper p.1) i j))
            * ENNReal.ofReal (Real.exp ((24 / 25 : ℝ) * p.1 (.xiPairRoute z)))
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal ((2 / 100000 : ℝ) ^ 2)
          * (ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j))
            * ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * (12 / 25) * p.1 (.xiPairRoute z)))
            * ((((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2)) :=
      fun p => by
        rw [show ((2 : ℕ) : ℝ) * (8 / 5) = 16 / 5 by norm_num,
          show ((2 : ℕ) : ℝ) * (12 / 25) = 24 / 25 by norm_num]
        simp only [sq, mul_assoc]
    simp_rw [hrew2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_in]
    have hc2 := hprod_dir 2 (Or.inr rfl)
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hc2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc2 zero_le) zero_le).trans_eq ?_
    have hsw := fpLinkSwFactor2_nonneg hW
    rw [show ((2 : ℕ) : ℝ) * (8 / 5) = 16 / 5 by norm_num,
      show ((2 : ℕ) : ℝ) * (12 / 25) = 24 / 25 by norm_num]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; unfold fpDirAmpWinSq
    have hex : Real.exp ((7 / 10 : ℝ) ^ 2 / 2) * Real.exp ((16 / 5 : ℝ) ^ 2 / 2)
        * Real.exp ((24 / 25 : ℝ) ^ 2 / 2)
        = Real.exp ((7 / 10 : ℝ) ^ 2 / 2 + (24 / 25 : ℝ) ^ 2 / 2 + (16 / 5 : ℝ) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp ((7 / 10 : ℝ) ^ 2 / 2) * ((2 / 100000 : ℝ) ^ 2
            * (2 * Real.exp ((16 / 5 : ℝ) ^ 2 / 2)
              * (Real.exp ((24 / 25 : ℝ) ^ 2 / 2) * fpLinkSwFactor2 (b - a))))
        = (2 / 100000 : ℝ) ^ 2 * (Real.exp ((7 / 10 : ℝ) ^ 2 / 2) * Real.exp ((16 / 5 : ℝ) ^ 2 / 2)
            * Real.exp ((24 / 25 : ℝ) ^ 2 / 2)) * fpLinkSwFactor2 (b - a) * 2 := by ring
      _ = _ := by rw [hex]

/-- **Truncated `L¹` and `L²` bounds on `dynBaseDelayWinSup i j a b` over `{baseRtt i j ≤ B}`:**
combines `pairTerm` (truncated), `dirTerm` (untruncated `~0.54 ms`), and `jmpTerm` (peeling
`routeJumpExp` → `routeJumpCount` → `cumIntensity` via Tonelli+Cauchy-Schwarz → `jmpScaleSum`). -/
theorem unified_dynBaseDelayWinSup_trunc_moments_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    {a b : Time} (hab : a ≤ b) (B : ℝ) :
    (∫⁻ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal (dynBaseDelayWinSup i j a b p')) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDynBaseWinTruncL1 B (b - a)))
    ∧ (∫⁻ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal ((dynBaseDelayWinSup i j a b p') ^ 2)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDynBaseWinTruncSq B (b - a))) := by
  set z := pairOf i j hij
  have hW : 0 ≤ b - a := sub_nonneg.mpr hab
  let P_term : HyperSpace H R → ℝ := fun θ =>
    let mLo := PathSample.linkRegime (extractHyper θ) i j a
    let mHi := PathSample.linkRegime (extractHyper θ) i j b
    ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
      PathSample.logNorm (Real.log (4 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
        (7 / 20) (θ (.linkRegimeParam i j 15 (mLo + (k : ℤ))))
  let D_term : HyperSpace H R → ℝ := fun θ =>
    let mLo := PathSample.linkRegime (extractHyper θ) i j a
    let mHi := PathSample.linkRegime (extractHyper θ) i j b
    ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
      PathSample.logNorm (Real.log (2 / 100000) + (8 / 5) * (PathSample.xiPairNet (extractHyper θ) i j
          + (3 / 10) * PathSample.xiPair (extractHyper θ) i j))
        (7 / 20) (θ (.linkRegimeParam i j 16 (mLo + (k : ℤ))))
  let J_scale : HyperSpace H R → ℝ := fun θ =>
    let mLo := PathSample.linkRegime (extractHyper θ) i j a
    let mHi := PathSample.linkRegime (extractHyper θ) i j b
    ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
      PathSample.logNorm (Real.log (4 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
        (7 / 20) (θ (.linkRegimeParam i j 18 (mLo + (k : ℤ))))
  let clk : Time → HyperSpace H R → ℝ := fun t θ =>
    cumIntensity (pausedPath (θ (.swLinkCells i j)))
      (PathSample.linkSwRate (extractHyper θ) i j) (PathSample.routeJumpRate (extractHyper θ) i j) t
  let jLo : UnifiedSpace H R → ℤ := fun p => ⌊pausedPath (p.2 (.routeJumpCount i j)) (clk a p.1)⌋
  let jHi : UnifiedSpace H R → ℤ := fun p => ⌊pausedPath (p.2 (.routeJumpCount i j)) (clk b p.1)⌋
  let N_j : UnifiedSpace H R → ℕ := fun p => (jHi p - jLo p).toNat + 1
  let J_exp : UnifiedSpace H R → ℝ := fun p =>
    ∑ r ∈ Finset.range (N_j p), max 0 (p.2 (.routeJumpExp i j (jLo p + (r : ℤ))))
  -- Measurability of `baseRtt`, `P_term`, `D_term`, `J_scale`, `clk`, `jLo`, `N_j`
  have hmRtt : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
        = fun θ => Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute z))
          + (7 / 20) * θ (.pairBaseRttG z)) := funext fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
      rw [dite_eq_right hij]; rfl
    rw [h1]; fun_prop
  have hreg_m : ∀ t : Time, Measurable fun θ : HyperSpace H R =>
      PathSample.linkRegime (extractHyper θ) i j t := fun t => by
    have hsw_m : Measurable fun θ : HyperSpace H R => (θ (.swLinkCells i j) : Cells) :=
      measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)
    have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j := by
      have hrew : (fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j)
          = fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)) := funext fun _ => rfl
      rw [hrew]; fun_prop
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      (hsw_m.prodMk (hlam_m.mul measurable_const)))
  have hm_wn : Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
        = fun θ => max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
            ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j)) := funext fun _ => rfl
    rw [h1]; fun_prop
  have hm_xp : Measurable fun θ : HyperSpace H R => PathSample.xiPair (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.xiPair (extractHyper θ) i j)
        = fun θ => θ (.xiPairRoute z) := funext fun θ => by
      unfold PathSample.xiPair; rw [dite_eq_right hij]; rfl
    rw [h1]; fun_prop
  have hm_sum : ∀ (f : HyperSpace H R → ℤ → ℝ), (∀ m, Measurable fun θ => f θ m) →
      Measurable fun θ : HyperSpace H R =>
        ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1),
          f θ (PathSample.linkRegime (extractHyper θ) i j a + (k : ℤ)) := fun f hf => by
    have hrew : (fun θ : HyperSpace H R =>
          ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1),
            f θ (PathSample.linkRegime (extractHyper θ) i j a + (k : ℤ)))
        = fun θ => ∑' m : ℤ, ({θ' : HyperSpace H R |
            PathSample.linkRegime (extractHyper θ') i j a = m}).indicator
          (fun θ' => ∑' n : ℕ, ({θ'' : HyperSpace H R |
            (PathSample.linkRegime (extractHyper θ'') i j b
              - PathSample.linkRegime (extractHyper θ'') i j a).toNat + 1 = n}).indicator
            (fun θ'' => ∑ k ∈ Finset.range n, f θ'' (m + (k : ℤ))) θ') θ := funext fun θ => by
      rw [tsum_eq_single (PathSample.linkRegime (extractHyper θ) i j a)]
      · rw [Set.indicator_of_mem rfl]
        rw [tsum_eq_single ((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1)]
        · rw [Set.indicator_of_mem rfl]
        · intro n hn; exact Set.indicator_of_notMem (Ne.symm hn) _
      · intro m hm; exact Set.indicator_of_notMem (Ne.symm hm) _
    rw [hrew]
    refine Measurable.tsum fun m => ?_
    refine (Measurable.tsum fun n => ?_).indicator (measurableSet_eq_fun (hreg_m a) measurable_const)
    have hN_m : Measurable fun θ : HyperSpace H R =>
        (PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 :=
      (Measurable.of_discrete (f := fun r : ℕ => r + 1)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a)))
    exact (Finset.measurable_sum _ fun k _ => hf _).indicator (measurableSet_eq_fun hN_m measurable_const)
  have hP_m : Measurable P_term :=
    hm_sum (fun θ m => PathSample.logNorm (Real.log (4 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
      (7 / 20) (θ (.linkRegimeParam i j 15 m))) fun m => by
      unfold PathSample.logNorm
      exact Real.measurable_exp.comp ((measurable_const.add (measurable_const.mul hm_wn)).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.linkRegimeParam i j 15 m : HyperCoord H R))))
  have hD_m : Measurable D_term :=
    hm_sum (fun θ m => PathSample.logNorm (Real.log (2 / 100000) + (8 / 5) * (PathSample.xiPairNet (extractHyper θ) i j
      + (3 / 10) * PathSample.xiPair (extractHyper θ) i j)) (7 / 20) (θ (.linkRegimeParam i j 16 m))) fun m => by
      unfold PathSample.logNorm
      exact Real.measurable_exp.comp ((measurable_const.add (measurable_const.mul (hm_wn.add
        (measurable_const.mul hm_xp)))).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.linkRegimeParam i j 16 m : HyperCoord H R))))
  have hJ_m : Measurable J_scale :=
    hm_sum (fun θ m => PathSample.logNorm (Real.log (4 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
      (7 / 20) (θ (.linkRegimeParam i j 18 m))) fun m => by
      unfold PathSample.logNorm
      exact Real.measurable_exp.comp ((measurable_const.add (measurable_const.mul hm_wn)).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.linkRegimeParam i j 18 m : HyperCoord H R))))
  have hclk_m : ∀ t : Time, Measurable (clk t) := fun t => by
    have hsw_m : Measurable fun θ : HyperSpace H R => (θ (.swLinkCells i j) : Cells) :=
      measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)
    have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j := by
      have hrew : (fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j)
          = fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)) := funext fun _ => rfl
      rw [hrew]; fun_prop
    refine measurable_cumIntensity_pausedPath hsw_m hlam_m (fun m => ?_) t
    have hrew : (fun θ : HyperSpace H R => PathSample.routeJumpRate (extractHyper θ) i j m)
        = fun θ => Real.exp (Real.log (1 / 120) + (4 / 5) * θ (.linkRegimeParam i j 17 m)) := funext fun _ => rfl
    rw [hrew]; fun_prop
  have hjLo_m : Measurable jLo := by
    have hrc_m : Measurable fun p : UnifiedSpace H R => (p.2 (.routeJumpCount i j) : Cells) :=
      (measurable_pi_apply (DynCoord.routeJumpCount i j : DynCoord H R)).comp measurable_snd
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      (hrc_m.prodMk ((hclk_m a).comp measurable_fst)))
  have hjHi_m : Measurable jHi := by
    have hrc_m : Measurable fun p : UnifiedSpace H R => (p.2 (.routeJumpCount i j) : Cells) :=
      (measurable_pi_apply (DynCoord.routeJumpCount i j : DynCoord H R)).comp measurable_snd
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      (hrc_m.prodMk ((hclk_m b).comp measurable_fst)))
  have hNj_m : Measurable N_j :=
    (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp
      ((Measurable.of_discrete (f := Int.toNat)).comp (hjHi_m.sub hjLo_m))
  -- Exact `DynSpace` moments of `N_j` and `N_j^2` for fixed `θ : HyperSpace H R`
  have hNj_dyn : ∀ θ : HyperSpace H R,
      (∫⁻ ω : DynSpace H R, (N_j (θ, ω) : ℝ≥0∞) ∂dynMeasure
          = ENNReal.ofReal (1 + (clk b θ - clk a θ)))
      ∧ (∫⁻ ω : DynSpace H R, ((N_j (θ, ω) : ℝ≥0∞) ^ 2) ∂dynMeasure
          = ENNReal.ofReal (1 + 3 * (clk b θ - clk a θ) + (clk b θ - clk a θ) ^ 2)) := fun θ => by
    have hclk_le : clk a θ ≤ clk b θ :=
      cumIntensity_mono (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le
        (fun _ => (PathSample.logNorm_pos _ _ _).le) hab
    have hrc_m : Measurable fun ω : DynSpace H R => (ω (.routeJumpCount i j) : Cells) :=
      measurable_pi_apply (DynCoord.routeJumpCount i j : DynCoord H R)
    have hcl : dynCoordLaw (H := H) (R := R) (.routeJumpCount i j) = cellsLaw 1 (Measure.dirac 1) := rfl
    have hmap : dynMeasure.map (fun ω : DynSpace H R => (ω (.routeJumpCount i j) : Cells))
        = cellsLaw 1 (Measure.dirac 1) := by
      rw [(hasLaw_dynCoord_fp (H := H) (R := R) (.routeJumpCount i j)).map_eq, hcl]
    have hN_eq_c : ∀ c : Cells,
        (((⌊pausedPath c (clk b θ)⌋ - ⌊pausedPath c (clk a θ)⌋).toNat + 1 : ℕ) : ℝ)
          = 1 + ((regimeIdx (pausedPath c) 1 (clk b θ) - regimeIdx (pausedPath c) 1 (clk a θ) : ℤ) : ℝ) := by
      intro c
      unfold regimeIdx; simp only [one_mul]
      have hle : ⌊pausedPath c (clk a θ)⌋ ≤ ⌊pausedPath c (clk b θ)⌋ :=
        Int.floor_mono (pausedPath_monotone c hclk_le)
      have hto : ((⌊pausedPath c (clk b θ)⌋ - ⌊pausedPath c (clk a θ)⌋).toNat : ℤ)
          = ⌊pausedPath c (clk b θ)⌋ - ⌊pausedPath c (clk a θ)⌋ := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
      have htoR : (((⌊pausedPath c (clk b θ)⌋ - ⌊pausedPath c (clk a θ)⌋).toNat : ℕ) : ℝ)
          = ((⌊pausedPath c (clk b θ)⌋ - ⌊pausedPath c (clk a θ)⌋ : ℤ) : ℝ) := by exact_mod_cast hto
      push_cast; rw [Int.cast_sub] at htoR; linarith
    have hFc_m : ∀ k : ℕ, Measurable fun c : Cells =>
        ENNReal.ofReal ((1 + ((regimeIdx (pausedPath c) 1 (clk b θ)
          - regimeIdx (pausedPath c) 1 (clk a θ) : ℤ) : ℝ)) ^ k) := fun k => by
      have hm1 : Measurable fun c : Cells => regimeIdx (pausedPath c) 1 (clk b θ) :=
        Int.measurable_floor.comp (measurable_pausedPath _)
      have hm2 : Measurable fun c : Cells => regimeIdx (pausedPath c) 1 (clk a θ) :=
        Int.measurable_floor.comp (measurable_pausedPath _)
      exact ENNReal.measurable_ofReal.comp ((measurable_const.add
        ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (hm1.sub hm2))).pow_const k)
    constructor
    · have hpt : ∀ ω : DynSpace H R, (N_j (θ, ω) : ℝ≥0∞)
          = ENNReal.ofReal ((1 + ((regimeIdx (pausedPath (ω (.routeJumpCount i j))) 1 (clk b θ)
              - regimeIdx (pausedPath (ω (.routeJumpCount i j))) 1 (clk a θ) : ℤ) : ℝ)) ^ 1) := fun ω => by
        dsimp only [N_j, jHi, jLo]; rw [pow_one, ← hN_eq_c, ENNReal.ofReal_natCast]
      simp_rw [hpt]
      have hlm := lintegral_map (μ := dynMeasure) (hFc_m 1) hrc_m
      rw [hmap] at hlm; rw [← hlm]; simp_rw [pow_one]
      have hadd : ∀ c : Cells,
          ENNReal.ofReal (1 + ((regimeIdx (pausedPath c) 1 (clk b θ)
              - regimeIdx (pausedPath c) 1 (clk a θ) : ℤ) : ℝ))
          = 1 + ENNReal.ofReal ((regimeIdx (pausedPath c) 1 (clk b θ)
              - regimeIdx (pausedPath c) 1 (clk a θ) : ℤ) : ℝ) := fun c => by
        have hle : regimeIdx (pausedPath c) 1 (clk a θ) ≤ regimeIdx (pausedPath c) 1 (clk b θ) :=
          Int.floor_mono (pausedPath_monotone c (by linarith))
        have hnn : (0 : ℝ) ≤ ((regimeIdx (pausedPath c) 1 (clk b θ)
            - regimeIdx (pausedPath c) 1 (clk a θ) : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hle
        rw [ENNReal.ofReal_add (by norm_num) hnn, ENNReal.ofReal_one]
      simp_rw [hadd]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_regimeIdx_sub_eq' (by norm_num : (0 : ℝ) ≤ 1) hclk_le, one_mul,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr hclk_le)]
    · have hpt : ∀ ω : DynSpace H R, ((N_j (θ, ω) : ℝ≥0∞) ^ 2)
          = ENNReal.ofReal ((1 + ((regimeIdx (pausedPath (ω (.routeJumpCount i j))) 1 (clk b θ)
              - regimeIdx (pausedPath (ω (.routeJumpCount i j))) 1 (clk a θ) : ℤ) : ℝ)) ^ 2) := fun ω => by
        dsimp only [N_j, jHi, jLo]
        rw [← hN_eq_c, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp_rw [hpt]
      have hlm := lintegral_map (μ := dynMeasure) (hFc_m 2) hrc_m
      rw [hmap] at hlm; rw [← hlm, lintegral_one_add_regimeSub_sq_eq (by norm_num) hclk_le]
      simp only [mul_one, one_mul]
  -- Core bounds on `P_term`, `D_term`, and `J_scale`
  have hP_bd := unified_linkRegimeLogNormSum_trunc_moments_le (R := R) hij (by norm_num : (0 : ℝ) < 4 / 100000)
    (8 / 5) (7 / 20) 15 hab B
  have hD_bd := unified_dirAmpWinSum_moments_le (R := R) hij hab
  have hJ_bd := unified_linkRegimeLogNormSum_trunc_moments_le (R := R) hij (by norm_num : (0 : ℝ) < 4 / 100000)
    (8 / 5) (7 / 20) 18 hab B
  -- Helper: `1_{baseRtt ≤ B} * J_scale^k` is independent of `linkRegimeParam i j 17 _`
  have hJ_ind17 : ∀ (k : ℕ) (m : ℤ) (θ₁ θ₂ : HyperSpace H R),
      (∀ c ≠ .linkRegimeParam i j 17 m, θ₁ c = θ₂ c) →
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((J_scale θ') ^ k)) θ₁
      = ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((J_scale θ') ^ k)) θ₂ := fun k m θ₁ θ₂ hne => by
    have hbr : PathSample.baseRtt (extractHyper θ₁) i j = PathSample.baseRtt (extractHyper θ₂) i j := by
      unfold PathSample.baseRtt; rw [dite_eq_right hij, dite_eq_right hij]
      change Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
              ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
            + (7 / 20) * θ₁ (.xiPairRoute z)) + (7 / 20) * θ₁ (.pairBaseRttG z))
        = Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
              ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
            + (7 / 20) * θ₂ (.xiPairRoute z)) + (7 / 20) * θ₂ (.pairBaseRttG z))
      rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp),
        hne (.xiPairRoute z) (by simp), hne (.pairBaseRttG z) (by simp)]
    have hwn : PathSample.xiPairNet (extractHyper θ₁) i j = PathSample.xiPairNet (extractHyper θ₂) i j := by
      change max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
          ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
        = max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
          ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
      rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp)]
    have hreg : ∀ t, PathSample.linkRegime (extractHyper θ₁) i j t
        = PathSample.linkRegime (extractHyper θ₂) i j t := fun t => by
      change regimeIdx (pausedPath (θ₁ (.swLinkCells i j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₁ (.swLinkRateG i j))) t
        = regimeIdx (pausedPath (θ₂ (.swLinkCells i j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₂ (.swLinkRateG i j))) t
      rw [hne (.swLinkCells i j) (by simp), hne (.swLinkRateG i j) (by simp)]
    have hJeq : J_scale θ₁ = J_scale θ₂ := by
      dsimp only [J_scale]; rw [hreg a, hreg b, hwn]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hne (.linkRegimeParam i j 18 _) (by simp)]
    by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
    · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
      rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hJeq]
    · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
      rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2]
  -- Nonnegativity of components
  have hP_nn : ∀ θ, 0 ≤ P_term θ := fun θ => Finset.sum_nonneg fun _ _ => (PathSample.logNorm_pos _ _ _).le
  have hD_nn : ∀ θ, 0 ≤ D_term θ := fun θ => Finset.sum_nonneg fun _ _ => (PathSample.logNorm_pos _ _ _).le
  have hJ_nn : ∀ θ, 0 ≤ J_scale θ := fun θ => Finset.sum_nonneg fun _ _ => (PathSample.logNorm_pos _ _ _).le
  have hJe_nn : ∀ p, 0 ≤ J_exp p := fun p => Finset.sum_nonneg fun _ _ => le_max_left _ _
  constructor
  · -- `L¹` bound
    have hsplit : ∀ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal (dynBaseDelayWinSup i j a b p')) p
        ≤ ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (P_term θ')) p.1
          + ENNReal.ofReal (D_term p.1)
          + ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (J_scale θ')) p.1
            * ∑ r ∈ Finset.range (N_j p),
                ENNReal.ofReal (max 0 (p.2 (.routeJumpExp i j (jLo p + (r : ℤ))))) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB, Set.indicator_of_mem hB,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left _ _),
          ← ENNReal.ofReal_mul (hJ_nn p.1)]
        change ENNReal.ofReal (P_term p.1 + D_term p.1 + J_scale p.1 * J_exp p) ≤ _
        rw [ENNReal.ofReal_add (add_nonneg (hP_nn p.1) (hD_nn p.1)) (mul_nonneg (hJ_nn p.1) (hJe_nn p)),
          ENNReal.ofReal_add (hP_nn p.1) (hD_nn p.1)]
      · rw [Set.indicator_of_notMem hB]; exact zero_le
    refine (lintegral_mono hsplit).trans ?_
    have hmP : Measurable fun p : UnifiedSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (P_term θ')) p.1 :=
      ((ENNReal.measurable_ofReal.comp hP_m).indicator (measurableSet_le hmRtt measurable_const)).comp
        measurable_fst
    have hmD : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (D_term p.1) :=
      (ENNReal.measurable_ofReal.comp hD_m).comp measurable_fst
    have hmPD : Measurable fun p : UnifiedSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (P_term θ')) p.1 + ENNReal.ofReal (D_term p.1) := hmP.add hmD
    rw [lintegral_add_left hmPD, lintegral_add_left hmP,
      lintegral_unified_fst (f := fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (P_term θ')) θ)
        ((ENNReal.measurable_ofReal.comp hP_m).indicator (measurableSet_le hmRtt measurable_const)),
      lintegral_unified_fst (f := fun θ : HyperSpace H R => ENNReal.ofReal (D_term θ))
        (ENNReal.measurable_ofReal.comp hD_m)]
    -- Bound the `J_scale * J_exp` term: peel `routeJumpExp` → `routeJumpCount` → `cumIntensity` → `J_scale`
    let WJ1 : HyperSpace H R → ℝ≥0∞ := fun θ =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal (J_scale θ')) θ
    have hWJ1_m : Measurable WJ1 :=
      (ENNReal.measurable_ofReal.comp hJ_m).indicator (measurableSet_le hmRtt measurable_const)
    have hJ1_step1 := lintegral_unified_dynRegime_sum_apply_le
      (c := fun m => DynCoord.routeJumpExp i j m)
      (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
      (W := fun p => WJ1 p.1) (hWJ1_m.comp measurable_fst) hjLo_m hNj_m
      (fun m θ ω₁ ω₂ hne => by
        have hrc := hne (.routeJumpCount i j) (by simp)
        refine ⟨rfl, ?_, ?_⟩
        · dsimp only [jLo]; rw [hrc]
        · dsimp only [N_j, jHi, jLo]; rw [hrc])
      (f := fun x => ENNReal.ofReal (max 0 x)) (by fun_prop) (C := 1)
      (fun _ => le_of_eq (by
        have h := unitExp_lintegral_pow 1
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, ENNReal.ofReal_one] at h
        exact h))
    rw [one_mul] at hJ1_step1
    have hJ1_step2 : ∫⁻ p : UnifiedSpace H R, WJ1 p.1 * (N_j p : ℝ≥0∞) ∂unifiedMeasure
        = ∫⁻ θ : HyperSpace H R, WJ1 θ * ENNReal.ofReal (1 + (clk b θ - clk a θ)) ∂hyperMeasure := by
      unfold unifiedMeasure
      rw [lintegral_prod (f := fun p : UnifiedSpace H R => WJ1 p.1 * (N_j p : ℝ≥0∞))
        ((hWJ1_m.comp measurable_fst).mul
          ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hNj_m)).aemeasurable]
      refine lintegral_congr fun θ => ?_
      have hNj_θ_m : Measurable fun ω : DynSpace H R => (N_j (θ, ω) : ℝ≥0∞) :=
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hNj_m).comp
          (Measurable.prodMk (f := fun _ : DynSpace H R => θ) (g := fun ω => ω) measurable_const measurable_id)
      dsimp only
      rw [lintegral_const_mul (WJ1 θ) hNj_θ_m, (hNj_dyn θ).1]
    have hJ1_step3 : ∫⁻ θ : HyperSpace H R, WJ1 θ * ENNReal.ofReal (1 + (clk b θ - clk a θ)) ∂hyperMeasure
        ≤ ENNReal.ofReal (fpRouteJumpFactor1 (b - a)) * ∫⁻ θ : HyperSpace H R, WJ1 θ ∂hyperMeasure := by
      have hrew : ∀ θ : HyperSpace H R,
          WJ1 θ * ENNReal.ofReal (1 + (clk b θ - clk a θ))
          = WJ1 θ + WJ1 θ * ENNReal.ofReal (clk b θ - clk a θ) := fun θ => by
        have hnn : 0 ≤ clk b θ - clk a θ := sub_nonneg.mpr
          (cumIntensity_mono (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le
            (rate := PathSample.routeJumpRate (extractHyper θ) i j)
            (fun _ => (PathSample.logNorm_pos _ _ _).le) hab)
        rw [ENNReal.ofReal_add (by norm_num) hnn, ENNReal.ofReal_one, mul_add, mul_one]
      simp_rw [hrew]
      rw [lintegral_add_left hWJ1_m]
      have hci := (lintegral_cumIntensity_routeJump_moments_le (R := R) i j hab hWJ1_m
        (fun m θ₁ θ₂ hne => by
          have h := hJ_ind17 1 m θ₁ θ₂ hne; simp only [pow_one] at h; exact h)).1
      refine (add_le_add le_rfl hci).trans_eq ?_
      calc ∫⁻ θ, WJ1 θ ∂hyperMeasure
            + ENNReal.ofReal ((b - a) * (1 / 120) * Real.exp (8 / 25)) * ∫⁻ θ, WJ1 θ ∂hyperMeasure
          = (ENNReal.ofReal 1 + ENNReal.ofReal ((b - a) * (1 / 120) * Real.exp (8 / 25)))
              * ∫⁻ θ, WJ1 θ ∂hyperMeasure := by
            rw [ENNReal.ofReal_one, add_mul, one_mul]
        _ = ENNReal.ofReal (fpRouteJumpFactor1 (b - a)) * ∫⁻ θ, WJ1 θ ∂hyperMeasure := by
            rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]; rfl
    have hJ1_fin : ∫⁻ p : UnifiedSpace H R, WJ1 p.1
          * ∑ r ∈ Finset.range (N_j p), ENNReal.ofReal (max 0 (p.2 (.routeJumpExp i j (jLo p + (r : ℤ)))))
          ∂unifiedMeasure
        ≤ ENNReal.ofReal (fpPairAmpWinTruncL1 B (b - a) * fpRouteJumpFactor1 (b - a)) := by
      refine hJ1_step1.trans ((hJ1_step2.le.trans hJ1_step3).trans ?_)
      have hJb := hJ_bd.1
      refine (mul_le_mul_of_nonneg_left hJb zero_le).trans_eq ?_
      have h1 := fpLinkSwFactor1_nonneg hW; have h2 := fpTruncXiNetExp_nonneg (8 / 5) B
      rw [← ENNReal.ofReal_mul (by unfold fpRouteJumpFactor1; positivity)]
      congr 1; unfold fpPairAmpWinTruncL1; ring
    have hP1 : ∫⁻ θ : HyperSpace H R,
          ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (P_term θ')) θ ∂hyperMeasure
        ≤ ENNReal.ofReal (fpPairAmpWinTruncL1 B (b - a)) := hP_bd.1
    refine (add_le_add (add_le_add hP1 hD_bd.1) hJ1_fin).trans_eq ?_
    have h1 := fpLinkSwFactor1_nonneg hW; have h2 := fpTruncXiNetExp_nonneg (8 / 5) B
    have hp_nn : 0 ≤ fpPairAmpWinTruncL1 B (b - a) := by unfold fpPairAmpWinTruncL1; positivity
    have hd_nn : 0 ≤ fpDirAmpWinL1 (b - a) := by unfold fpDirAmpWinL1; positivity
    have hr_nn : 0 ≤ fpRouteJumpFactor1 (b - a) := by unfold fpRouteJumpFactor1; positivity
    rw [← ENNReal.ofReal_add hp_nn hd_nn, ← ENNReal.ofReal_add (add_nonneg hp_nn hd_nn)
      (mul_nonneg hp_nn hr_nn)]
    rfl
  · -- `L²` bound via `(x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2)`
    have hsplit2 : ∀ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal ((dynBaseDelayWinSup i j a b p') ^ 2)) p
        ≤ ENNReal.ofReal 3 * (
            ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal ((P_term θ') ^ 2)) p.1
            + ENNReal.ofReal ((D_term p.1) ^ 2)
            + (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal ((J_scale θ') ^ 2)) p.1 * (N_j p : ℝ≥0∞))
              * ∑ r ∈ Finset.range (N_j p),
                  ENNReal.ofReal ((max 0 (p.2 (.routeJumpExp i j (jLo p + (r : ℤ))))) ^ 2)) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB, Set.indicator_of_mem hB,
          ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : (P_term p.1 + D_term p.1 + J_scale p.1 * J_exp p) ^ 2
            ≤ 3 * ((P_term p.1) ^ 2 + (D_term p.1) ^ 2 + (J_scale p.1 * J_exp p) ^ 2) := by
          nlinarith [sq_nonneg (P_term p.1 - D_term p.1),
            sq_nonneg (P_term p.1 - J_scale p.1 * J_exp p),
            sq_nonneg (D_term p.1 - J_scale p.1 * J_exp p)]
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (N_j p))
          (f := fun r => max 0 (p.2 (.routeJumpExp i j (jLo p + (r : ℤ)))))
        rw [Finset.card_range] at hcs
        have hj2 : (J_scale p.1 * J_exp p) ^ 2
            ≤ (J_scale p.1) ^ 2 * (N_j p : ℝ)
              * ∑ r ∈ Finset.range (N_j p), (max 0 (p.2 (.routeJumpExp i j (jLo p + (r : ℤ))))) ^ 2 := by
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        change (P_term p.1 + D_term p.1 + J_scale p.1 * J_exp p) ^ 2 ≤ _
        linarith
      · rw [Set.indicator_of_notMem hB]; exact zero_le
    refine (lintegral_mono hsplit2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmP2 : Measurable fun p : UnifiedSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((P_term θ') ^ 2)) p.1 :=
      ((ENNReal.measurable_ofReal.comp (hP_m.pow_const 2)).indicator
        (measurableSet_le hmRtt measurable_const)).comp measurable_fst
    have hmD2 : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal ((D_term p.1) ^ 2) :=
      (ENNReal.measurable_ofReal.comp (hD_m.pow_const 2)).comp measurable_fst
    have hmPD2 : Measurable fun p : UnifiedSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((P_term θ') ^ 2)) p.1 + ENNReal.ofReal ((D_term p.1) ^ 2) :=
      hmP2.add hmD2
    rw [lintegral_add_left hmPD2, lintegral_add_left hmP2,
      lintegral_unified_fst (f := fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((P_term θ') ^ 2)) θ)
        ((ENNReal.measurable_ofReal.comp (hP_m.pow_const 2)).indicator
          (measurableSet_le hmRtt measurable_const)),
      lintegral_unified_fst (f := fun θ : HyperSpace H R => ENNReal.ofReal ((D_term θ) ^ 2))
        (ENNReal.measurable_ofReal.comp (hD_m.pow_const 2))]
    -- Bound the `J_scale^2 * N_j * ∑ Exp^2` term
    let WJ2 : HyperSpace H R → ℝ≥0∞ := fun θ =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((J_scale θ') ^ 2)) θ
    have hWJ2_m : Measurable WJ2 :=
      (ENNReal.measurable_ofReal.comp (hJ_m.pow_const 2)).indicator
        (measurableSet_le hmRtt measurable_const)
    have hJ2_step1 := lintegral_unified_dynRegime_sum_apply_le
      (c := fun m => DynCoord.routeJumpExp i j m)
      (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
      (W := fun p => WJ2 p.1 * (N_j p : ℝ≥0∞))
      ((hWJ2_m.comp measurable_fst).mul ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hNj_m))
      hjLo_m hNj_m
      (fun m θ ω₁ ω₂ hne => by
        have hrc := hne (.routeJumpCount i j) (by simp)
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [N_j, jHi, jLo]; rw [hrc]
        · dsimp only [jLo]; rw [hrc]
        · dsimp only [N_j, jHi, jLo]; rw [hrc])
      (f := fun x => ENNReal.ofReal ((max 0 x) ^ 2)) (by fun_prop) (C := ENNReal.ofReal 2)
      (fun _ => le_of_eq (by
        change ∫⁻ x : ℝ, ENNReal.ofReal ((max 0 x) ^ 2) ∂unitExp = ENNReal.ofReal 2
        rw [unitExp_lintegral_pow 2]; norm_num [Nat.factorial]))
    have hJ2_step2 : ∫⁻ p : UnifiedSpace H R, WJ2 p.1 * (N_j p : ℝ≥0∞) * (N_j p : ℝ≥0∞) ∂unifiedMeasure
        = ∫⁻ θ : HyperSpace H R, WJ2 θ
            * ENNReal.ofReal (1 + 3 * (clk b θ - clk a θ) + (clk b θ - clk a θ) ^ 2) ∂hyperMeasure := by
      have hsq : ∀ p : UnifiedSpace H R, WJ2 p.1 * (N_j p : ℝ≥0∞) * (N_j p : ℝ≥0∞)
          = WJ2 p.1 * ((N_j p : ℝ≥0∞) ^ 2) := fun p => by rw [mul_assoc, sq]
      simp_rw [hsq]
      unfold unifiedMeasure
      rw [lintegral_prod (f := fun p : UnifiedSpace H R => WJ2 p.1 * ((N_j p : ℝ≥0∞) ^ 2))
        ((hWJ2_m.comp measurable_fst).mul
          (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hNj_m).pow_const 2)).aemeasurable]
      refine lintegral_congr fun θ => ?_
      have hNj2_θ_m : Measurable fun ω : DynSpace H R => ((N_j (θ, ω) : ℝ≥0∞) ^ 2) :=
        (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hNj_m).pow_const 2).comp
          (Measurable.prodMk (f := fun _ : DynSpace H R => θ) (g := fun ω => ω) measurable_const measurable_id)
      dsimp only
      rw [lintegral_const_mul (WJ2 θ) hNj2_θ_m, (hNj_dyn θ).2]
    have hJ2_step3 : ENNReal.ofReal 2 * ∫⁻ θ : HyperSpace H R, WJ2 θ
            * ENNReal.ofReal (1 + 3 * (clk b θ - clk a θ) + (clk b θ - clk a θ) ^ 2) ∂hyperMeasure
        ≤ ENNReal.ofReal (fpRouteJumpFactor2 (b - a)) * ∫⁻ θ : HyperSpace H R, WJ2 θ ∂hyperMeasure := by
      have hrew : ∀ θ : HyperSpace H R,
          WJ2 θ * ENNReal.ofReal (1 + 3 * (clk b θ - clk a θ) + (clk b θ - clk a θ) ^ 2)
          = WJ2 θ + ENNReal.ofReal 3 * (WJ2 θ * ENNReal.ofReal (clk b θ - clk a θ))
            + WJ2 θ * ENNReal.ofReal ((clk b θ - clk a θ) ^ 2) := fun θ => by
        have hnn : 0 ≤ clk b θ - clk a θ := sub_nonneg.mpr
          (cumIntensity_mono (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le
            (rate := PathSample.routeJumpRate (extractHyper θ) i j)
            (fun _ => (PathSample.logNorm_pos _ _ _).le) hab)
        rw [ENNReal.ofReal_add (by positivity) (sq_nonneg _),
          ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul (by norm_num), mul_add, mul_add, mul_one, mul_left_comm]
      simp_rw [hrew]
      have hm_mid : Measurable fun θ : HyperSpace H R =>
          WJ2 θ + ENNReal.ofReal 3 * (WJ2 θ * ENNReal.ofReal (clk b θ - clk a θ)) :=
        hWJ2_m.add (measurable_const.mul (hWJ2_m.mul (ENNReal.measurable_ofReal.comp
          ((hclk_m b).sub (hclk_m a)))))
      rw [lintegral_add_left hm_mid, lintegral_add_left hWJ2_m,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hci := lintegral_cumIntensity_routeJump_moments_le (R := R) i j hab hWJ2_m (hJ_ind17 2)
      refine (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hci.1 zero_le)) hci.2) zero_le).trans_eq ?_
      set I := ∫⁻ θ : HyperSpace H R, WJ2 θ ∂hyperMeasure
      calc ENNReal.ofReal 2 * (I
              + ENNReal.ofReal 3 * (ENNReal.ofReal ((b - a) * (1 / 120) * Real.exp (8 / 25)) * I)
              + ENNReal.ofReal ((b - a) ^ 2 * (1 / 120) ^ 2 * Real.exp (32 / 25)) * I)
          = ENNReal.ofReal 2 * ((ENNReal.ofReal 1
              + ENNReal.ofReal 3 * ENNReal.ofReal ((b - a) * (1 / 120) * Real.exp (8 / 25))
              + ENNReal.ofReal ((b - a) ^ 2 * (1 / 120) ^ 2 * Real.exp (32 / 25))) * I) := by
            rw [ENNReal.ofReal_one, add_mul, add_mul, one_mul, mul_assoc (ENNReal.ofReal 3)]
        _ = ENNReal.ofReal (fpRouteJumpFactor2 (b - a)) * I := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; unfold fpRouteJumpFactor2; ring
    have hJ2_fin : ∫⁻ p : UnifiedSpace H R, (WJ2 p.1 * (N_j p : ℝ≥0∞))
          * ∑ r ∈ Finset.range (N_j p),
              ENNReal.ofReal ((max 0 (p.2 (.routeJumpExp i j (jLo p + (r : ℤ))))) ^ 2) ∂unifiedMeasure
        ≤ ENNReal.ofReal (fpPairAmpWinTruncSq B (b - a) * fpRouteJumpFactor2 (b - a)) := by
      refine hJ2_step1.trans ((mul_le_mul_of_nonneg_left hJ2_step2.le zero_le).trans (hJ2_step3.trans ?_))
      have hJb := hJ_bd.2
      refine (mul_le_mul_of_nonneg_left hJb zero_le).trans_eq ?_
      have h1 := fpLinkSwFactor2_nonneg hW; have h2 := fpTruncXiNetExp_nonneg (16 / 5) B
      rw [← ENNReal.ofReal_mul (by unfold fpRouteJumpFactor2; positivity)]
      congr 1; unfold fpPairAmpWinTruncSq; ring
    have hP2 : ∫⁻ θ : HyperSpace H R,
          ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal ((P_term θ') ^ 2)) θ ∂hyperMeasure
        ≤ ENNReal.ofReal (fpPairAmpWinTruncSq B (b - a)) := by
      refine hP_bd.2.trans_eq ?_; congr 1; unfold fpPairAmpWinTruncSq; norm_num
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hP2 hD_bd.2) hJ2_fin) zero_le).trans_eq ?_
    have h1 := fpLinkSwFactor2_nonneg hW; have h2 := fpTruncXiNetExp_nonneg (16 / 5) B
    have hp_nn : 0 ≤ fpPairAmpWinTruncSq B (b - a) := by unfold fpPairAmpWinTruncSq; positivity
    have hd_nn : 0 ≤ fpDirAmpWinSq (b - a) := by unfold fpDirAmpWinSq; positivity
    have hr_nn : 0 ≤ fpRouteJumpFactor2 (b - a) := by unfold fpRouteJumpFactor2; positivity
    rw [← ENNReal.ofReal_add hp_nn hd_nn, ← ENNReal.ofReal_add (add_nonneg hp_nn hd_nn)
      (mul_nonneg hp_nn hr_nn), ← ENNReal.ofReal_mul (by norm_num)]
    rfl

end DynBaseDelayWindowBounds

/-! ## Section 3: Truncated Jitter Scale Window Suprema (`tx`, `rx`, `own`, `pkt`) -/

section JitterScaleWindowBounds

/-- Pure-`HyperSpace` window supremum on host jitter scale × volatility envelope over `[a, b]`. -/
def hostJitScaleWinSup (h : H) (idxS idxV : Fin 18) (a b : Time) (θ : HyperSpace H R) : ℝ :=
  let mLo := PathSample.hostRegime (extractHyper θ) h a
  let mHi := PathSample.hostRegime (extractHyper θ) h b
  ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
    PathSample.logNorm (Real.log (8 / 100000) + (8 / 5) * PathSample.xiNet (extractHyper θ) h)
      (7 / 20) (θ (.hostRegimeParam h idxS (mLo + (k : ℤ))))
    * Real.exp (sigmoid (-1 / 2 + (1 / 2) * θ (.hostRegimeParam h idxV (mLo + (k : ℤ)))))

def txJitScaleWinSup (h : H) (a b : Time) (θ : HyperSpace H R) : ℝ :=
  hostJitScaleWinSup h 11 12 a b θ

def rxJitScaleWinSup (h : H) (a b : Time) (θ : HyperSpace H R) : ℝ :=
  hostJitScaleWinSup h 14 15 a b θ

/-- Pure-`HyperSpace` window supremum on link jitter scale × volatility envelope over `[a, b]`. -/
def linkJitScaleWinSup (c0 : ℝ) (i j : H) (idxS idxV : Fin 30) (a b : Time)
    (θ : HyperSpace H R) : ℝ :=
  let mLo := PathSample.linkRegime (extractHyper θ) i j a
  let mHi := PathSample.linkRegime (extractHyper θ) i j b
  ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
    PathSample.logNorm (Real.log c0 + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
      (7 / 20) (θ (.linkRegimeParam i j idxS (mLo + (k : ℤ))))
    * Real.exp (sigmoid (-1 / 2 + (1 / 2) * θ (.linkRegimeParam i j idxV (mLo + (k : ℤ)))))

def ownJitScaleWinSup (i j : H) (a b : Time) (θ : HyperSpace H R) : ℝ :=
  linkJitScaleWinSup (1 / 10000) i j 20 21 a b θ

def pktJitScaleWinSup (i j : H) (a b : Time) (θ : HyperSpace H R) : ℝ :=
  linkJitScaleWinSup (8 / 100000) i j 22 23 a b θ

theorem hostJitScaleWinSup_nonneg (h : H) (idxS idxV : Fin 18) (a b : Time) (θ : HyperSpace H R) :
    0 ≤ hostJitScaleWinSup h idxS idxV a b θ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le

theorem linkJitScaleWinSup_nonneg (c0 : ℝ) (i j : H) (idxS idxV : Fin 30) (a b : Time)
    (θ : HyperSpace H R) : 0 ≤ linkJitScaleWinSup c0 i j idxS idxV a b θ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le

theorem txJitter_le_scaleWinSup_mul_exp (h : H) {a b t : Time} (h1 : a ≤ t) (h2 : t ≤ b)
    (p : UnifiedSpace H R) :
    PathSample.txJitter (extractHyper p.1) (extractDyn p.2) h t
      ≤ txJitScaleWinSup h a b p.1
        * max 0 (p.2 (.txJitExp h ⌊pausedPath (p.2 (.txJitCount h))
            (cumIntensity (pausedPath (p.1 (.swHostCells h))) (PathSample.hostSwRate (extractHyper p.1) h)
              (PathSample.txJitRate (extractHyper p.1) h) t)⌋)) := by
  unfold PathSample.txJitter txJitScaleWinSup hostJitScaleWinSup
  set mLo := PathSample.hostRegime (extractHyper p.1) h a
  set m := PathSample.hostRegime (extractHyper p.1) h t
  set mHi := PathSample.hostRegime (extractHyper p.1) h b
  have hmLo : mLo ≤ m := Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h1
    (PathSample.logNorm_pos _ _ _).le))
  have hmHi : m ≤ mHi := Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h2
    (PathSample.logNorm_pos _ _ _).le))
  have hmem : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by rw [Finset.mem_range]; omega
  have hidx : mLo + ((m - mLo).toNat : ℤ) = m := by omega
  have hvol : Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.hostRegimeParam h 12 m))
        * Real.tanh (PathSample.hostGP (extractHyper p.1) h 2 t))
      ≤ Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.hostRegimeParam h 12 m))) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (sigmoid_pos _).le
      (abs_le.mp (abs_tanh_le_one _)).2)
  have hsum := Finset.single_le_sum (f := fun k : ℕ =>
      PathSample.logNorm (Real.log (8 / 100000) + 8 / 5 * PathSample.xiNet (extractHyper p.1) h)
        (7 / 20) (p.1 (.hostRegimeParam h 11 (mLo + (k : ℤ))))
      * Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.hostRegimeParam h 12 (mLo + (k : ℤ))))))
    (fun _ _ => mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le) hmem
  rw [hidx] at hsum
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hvol (PathSample.logNorm_pos _ _ _).le).trans hsum) (le_max_left _ _)

theorem rxJitter_le_scaleWinSup_mul_exp (h : H) {a b t : Time} (h1 : a ≤ t) (h2 : t ≤ b)
    (p : UnifiedSpace H R) :
    PathSample.rxJitter (extractHyper p.1) (extractDyn p.2) h t
      ≤ rxJitScaleWinSup h a b p.1
        * max 0 (p.2 (.rxJitExp h ⌊pausedPath (p.2 (.rxJitCount h))
            (cumIntensity (pausedPath (p.1 (.swHostCells h))) (PathSample.hostSwRate (extractHyper p.1) h)
              (PathSample.rxJitRate (extractHyper p.1) h) t)⌋)) := by
  unfold PathSample.rxJitter rxJitScaleWinSup hostJitScaleWinSup
  set mLo := PathSample.hostRegime (extractHyper p.1) h a
  set m := PathSample.hostRegime (extractHyper p.1) h t
  set mHi := PathSample.hostRegime (extractHyper p.1) h b
  have hmLo : mLo ≤ m := Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h1
    (PathSample.logNorm_pos _ _ _).le))
  have hmHi : m ≤ mHi := Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h2
    (PathSample.logNorm_pos _ _ _).le))
  have hmem : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by rw [Finset.mem_range]; omega
  have hidx : mLo + ((m - mLo).toNat : ℤ) = m := by omega
  have hvol : Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.hostRegimeParam h 15 m))
        * Real.tanh (PathSample.hostGP (extractHyper p.1) h 3 t))
      ≤ Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.hostRegimeParam h 15 m))) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (sigmoid_pos _).le
      (abs_le.mp (abs_tanh_le_one _)).2)
  have hsum := Finset.single_le_sum (f := fun k : ℕ =>
      PathSample.logNorm (Real.log (8 / 100000) + 8 / 5 * PathSample.xiNet (extractHyper p.1) h)
        (7 / 20) (p.1 (.hostRegimeParam h 14 (mLo + (k : ℤ))))
      * Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.hostRegimeParam h 15 (mLo + (k : ℤ))))))
    (fun _ _ => mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le) hmem
  rw [hidx] at hsum
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hvol (PathSample.logNorm_pos _ _ _).le).trans hsum) (le_max_left _ _)

theorem ownJitter_le_scaleWinSup_mul_exp (i j : H) {a b t : Time} (h1 : a ≤ t) (h2 : t ≤ b)
    (p : UnifiedSpace H R) :
    PathSample.ownJitter (extractHyper p.1) (extractDyn p.2) i j t
      ≤ ownJitScaleWinSup i j a b p.1
        * max 0 (p.2 (.ownJitExp i j ⌊pausedPath (p.2 (.ownJitCount i j))
            (cumIntensity (pausedPath (p.1 (.swLinkCells i j))) (PathSample.linkSwRate (extractHyper p.1) i j)
              (PathSample.ownJitRate (extractHyper p.1) i j) t)⌋)) := by
  unfold PathSample.ownJitter ownJitScaleWinSup linkJitScaleWinSup
  set mLo := PathSample.linkRegime (extractHyper p.1) i j a
  set m := PathSample.linkRegime (extractHyper p.1) i j t
  set mHi := PathSample.linkRegime (extractHyper p.1) i j b
  have hmLo : mLo ≤ m := Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h1
    (PathSample.logNorm_pos _ _ _).le))
  have hmHi : m ≤ mHi := Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h2
    (PathSample.logNorm_pos _ _ _).le))
  have hmem : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by rw [Finset.mem_range]; omega
  have hidx : mLo + ((m - mLo).toNat : ℤ) = m := by omega
  have hvol : Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.linkRegimeParam i j 21 m))
        * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 4 t))
      ≤ Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.linkRegimeParam i j 21 m))) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (sigmoid_pos _).le
      (abs_le.mp (abs_tanh_le_one _)).2)
  have hsum := Finset.single_le_sum (f := fun k : ℕ =>
      PathSample.logNorm (Real.log (1 / 10000) + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
        (7 / 20) (p.1 (.linkRegimeParam i j 20 (mLo + (k : ℤ))))
      * Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.linkRegimeParam i j 21 (mLo + (k : ℤ))))))
    (fun _ _ => mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le) hmem
  rw [hidx] at hsum
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hvol (PathSample.logNorm_pos _ _ _).le).trans hsum) (le_max_left _ _)

theorem pktJitter_le_scaleWinSup_mul_exp (i j : H) {a b t : Time} (h1 : a ≤ t) (h2 : t ≤ b)
    (q : ℕ) (p : UnifiedSpace H R) :
    PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j t q
      ≤ pktJitScaleWinSup i j a b p.1 * max 0 (p.2 (.pktJitExp i j q)) := by
  unfold PathSample.pktJitter pktJitScaleWinSup linkJitScaleWinSup
  set mLo := PathSample.linkRegime (extractHyper p.1) i j a
  set m := PathSample.linkRegime (extractHyper p.1) i j t
  set mHi := PathSample.linkRegime (extractHyper p.1) i j b
  have hmLo : mLo ≤ m := Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h1
    (PathSample.logNorm_pos _ _ _).le))
  have hmHi : m ≤ mHi := Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h2
    (PathSample.logNorm_pos _ _ _).le))
  have hmem : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by rw [Finset.mem_range]; omega
  have hidx : mLo + ((m - mLo).toNat : ℤ) = m := by omega
  have hvol : Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.linkRegimeParam i j 23 m))
        * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 5 t))
      ≤ Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.linkRegimeParam i j 23 m))) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (sigmoid_pos _).le
      (abs_le.mp (abs_tanh_le_one _)).2)
  have hsum := Finset.single_le_sum (f := fun k : ℕ =>
      PathSample.logNorm (Real.log (8 / 100000) + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
        (7 / 20) (p.1 (.linkRegimeParam i j 22 (mLo + (k : ℤ))))
      * Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.linkRegimeParam i j 23 (mLo + (k : ℤ))))))
    (fun _ _ => mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le) hmem
  rw [hidx] at hsum
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hvol (PathSample.logNorm_pos _ _ _).le).trans hsum) (le_max_left _ _)

/-- Closed-form truncated `L¹`/`L²` bounds on `hostJitScaleWinSup` and `linkJitScaleWinSup`. -/
def fpHostJitScaleTruncL1 (B W : ℝ) : ℝ :=
  (8 / 100000 : ℝ) * Real.exp ((7 / 20 : ℝ) ^ 2 / 2) * fpVolExpPow 1
    * fpLinkSwFactor1 W * fpTruncXiNetExp (8 / 5) B

def fpHostJitScaleTruncSq (B W : ℝ) : ℝ :=
  (8 / 100000 : ℝ) ^ 2 * Real.exp ((7 / 10 : ℝ) ^ 2 / 2) * fpVolExpPow 2
    * fpLinkSwFactor2 W * fpTruncXiNetExp (16 / 5) B

def fpLinkJitScaleTruncL1 (c0 B W : ℝ) : ℝ :=
  c0 * Real.exp ((7 / 20 : ℝ) ^ 2 / 2) * fpVolExpPow 1
    * fpLinkSwFactor1 W * (2 * fpTruncXiNetExp (8 / 5) B)

def fpLinkJitScaleTruncSq (c0 B W : ℝ) : ℝ :=
  c0 ^ 2 * Real.exp ((7 / 10 : ℝ) ^ 2 / 2) * fpVolExpPow 2
    * fpLinkSwFactor2 W * (2 * fpTruncXiNetExp (16 / 5) B)

theorem fpHostJitScaleTruncL1_nonneg (B : ℝ) {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpHostJitScaleTruncL1 B W := by
  unfold fpHostJitScaleTruncL1
  have := fpVolExpPow_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  have := fpLinkSwFactor1_nonneg hW; have := fpTruncXiNetExp_nonneg (8 / 5) B; positivity

theorem fpHostJitScaleTruncSq_nonneg (B : ℝ) {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpHostJitScaleTruncSq B W := by
  unfold fpHostJitScaleTruncSq
  have := fpVolExpPow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  have := fpLinkSwFactor2_nonneg hW; have := fpTruncXiNetExp_nonneg (16 / 5) B; positivity

theorem fpLinkJitScaleTruncL1_nonneg {c0 : ℝ} (hc0 : 0 ≤ c0) (B : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ fpLinkJitScaleTruncL1 c0 B W := by
  unfold fpLinkJitScaleTruncL1
  have := fpVolExpPow_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  have := fpLinkSwFactor1_nonneg hW; have := fpTruncXiNetExp_nonneg (8 / 5) B; positivity

theorem fpLinkJitScaleTruncSq_nonneg (c0 B : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ fpLinkJitScaleTruncSq c0 B W := by
  unfold fpLinkJitScaleTruncSq
  have := fpVolExpPow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  have := fpLinkSwFactor2_nonneg hW; have := fpTruncXiNetExp_nonneg (16 / 5) B; positivity

/-- Truncated `L¹` and `L²` bounds on `hostJitScaleWinSup h idxS idxV a b` over `{baseRtt i j ≤ B}`
for `h ∈ {i, j}` and `idxS ≠ idxV` (covers both `txJitScaleWinSup` and `rxJitScaleWinSup`). -/
theorem unified_hostJitScaleWinSup_trunc_moments_le [DecidableEq H] {i j h : H} (hij : i ≠ j)
    (hh : h = i ∨ h = j) {idxS idxV : Fin 18} (hSV : idxS ≠ idxV)
    {a b : Time} (hab : a ≤ b) (B : ℝ) :
    (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (hostJitScaleWinSup h idxS idxV a b θ')) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpHostJitScaleTruncL1 B (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((hostJitScaleWinSup h idxS idxV a b θ') ^ 2)) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpHostJitScaleTruncSq B (b - a))) := by
  set z := pairOf i j hij
  have hW : 0 ≤ b - a := sub_nonneg.mpr hab
  have hreg_m : ∀ t : Time, Measurable fun θ : HyperSpace H R =>
      PathSample.hostRegime (extractHyper θ) h t := fun t => by
    have hsw_m : Measurable fun θ : HyperSpace H R => (θ (.swHostCells h) : Cells) :=
      measurable_pi_apply (HyperCoord.swHostCells h : HyperCoord H R)
    have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h := by
      have hrew : (fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h)
          = fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swHostRateG h)) := funext fun _ => rfl
      rw [hrew]; fun_prop
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      (hsw_m.prodMk (hlam_m.mul measurable_const)))
  have hmRtt : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
        = fun θ => Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute z))
          + (7 / 20) * θ (.pairBaseRttG z)) := funext fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
      rw [dite_eq_right hij]; rfl
    rw [h1]; fun_prop
  have hm_xi : Measurable fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h := by
    have h1 : (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h)
        = fun θ => (4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet h) := funext fun _ => rfl
    rw [h1]; fun_prop
  have hS_m : Measurable (hostJitScaleWinSup (R := R) h idxS idxV a b) := by
    have hrew : hostJitScaleWinSup (R := R) h idxS idxV a b = fun θ =>
        ∑' m : ℤ, ({θ' : HyperSpace H R | PathSample.hostRegime (extractHyper θ') h a = m}).indicator
          (fun θ' => ∑' n : ℕ, ({θ'' : HyperSpace H R |
            (PathSample.hostRegime (extractHyper θ'') h b
              - PathSample.hostRegime (extractHyper θ'') h a).toNat + 1 = n}).indicator
            (fun θ'' => ∑ k ∈ Finset.range n,
              Real.exp (Real.log (8 / 100000) + (8 / 5) * PathSample.xiNet (extractHyper θ'') h
                + (7 / 20) * θ'' (.hostRegimeParam h idxS (m + (k : ℤ))))
              * Real.exp (sigmoid (-1 / 2 + (1 / 2) * θ'' (.hostRegimeParam h idxV (m + (k : ℤ)))))) θ') θ :=
      funext fun θ => by
        rw [tsum_eq_single (PathSample.hostRegime (extractHyper θ) h a)]
        · rw [Set.indicator_of_mem rfl]
          rw [tsum_eq_single ((PathSample.hostRegime (extractHyper θ) h b
              - PathSample.hostRegime (extractHyper θ) h a).toNat + 1)]
          · rw [Set.indicator_of_mem rfl]; rfl
          · intro n hn; exact Set.indicator_of_notMem (Ne.symm hn) _
        · intro m hm; exact Set.indicator_of_notMem (Ne.symm hm) _
    rw [hrew]
    refine Measurable.tsum fun m => ?_
    refine (Measurable.tsum fun n => ?_).indicator (measurableSet_eq_fun (hreg_m a) measurable_const)
    have hN_m : Measurable fun θ : HyperSpace H R =>
        (PathSample.hostRegime (extractHyper θ) h b
          - PathSample.hostRegime (extractHyper θ) h a).toNat + 1 :=
      (Measurable.of_discrete (f := fun r : ℕ => r + 1)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a)))
    refine (Finset.measurable_sum _ fun k _ => ?_).indicator (measurableSet_eq_fun hN_m measurable_const)
    refine (Real.measurable_exp.comp ((measurable_const.add (measurable_const.mul hm_xi)).add
      (measurable_const.mul (measurable_pi_apply _)))).mul ?_
    unfold sigmoid; fun_prop
  have hN_eq : ∀ θ : HyperSpace H R,
      (((PathSample.hostRegime (extractHyper θ) h b
          - PathSample.hostRegime (extractHyper θ) h a).toNat + 1 : ℕ) : ℝ)
        = 1 + ((PathSample.hostRegime (extractHyper θ) h b
            - PathSample.hostRegime (extractHyper θ) h a : ℤ) : ℝ) := fun θ => by
    have hle : PathSample.hostRegime (extractHyper θ) h a
        ≤ PathSample.hostRegime (extractHyper θ) h b :=
      Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left hab
        (PathSample.logNorm_pos _ _ _).le))
    have hto : ((PathSample.hostRegime (extractHyper θ) h b
        - PathSample.hostRegime (extractHyper θ) h a).toNat : ℤ)
        = PathSample.hostRegime (extractHyper θ) h b
          - PathSample.hostRegime (extractHyper θ) h a := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have htoR : (((PathSample.hostRegime (extractHyper θ) h b
        - PathSample.hostRegime (extractHyper θ) h a).toNat : ℕ) : ℝ)
        = ((PathSample.hostRegime (extractHyper θ) h b
          - PathSample.hostRegime (extractHyper θ) h a : ℤ) : ℝ) := by exact_mod_cast hto
    push_cast; rw [Int.cast_sub] at htoR; linarith
  -- Factor `1_{baseRtt ≤ B} * exp(k*(8/5)*xiNet h)` × `N_h^k` by independence
  have hprod_h : ∀ (k : ℕ) (hk : k = 1 ∨ k = 2),
      ∫⁻ θ : HyperSpace H R,
          ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5))
              * PathSample.xiNet (extractHyper θ') h))) θ
          * ((((PathSample.hostRegime (extractHyper θ) h b
              - PathSample.hostRegime (extractHyper θ) h a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
        ∂hyperMeasure
      ≤ ENNReal.ofReal (fpTruncXiNetExp ((k : ℝ) * (8 / 5)) B)
        * ENNReal.ofReal (if k = 1 then fpLinkSwFactor1 (b - a) else fpLinkSwFactor2 (b - a)) := by
    intro k hk
    let S_net : Set (HyperCoord H R) :=
      {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .xiPairRoute z, .pairBaseRttG z}
    let T_sw : Set (HyperCoord H R) := {.swHostRateG h, .swHostCells h}
    have hdisj : Disjoint S_net T_sw := by
      rw [Set.disjoint_left]; intro c hc
      simp only [S_net, T_sw, Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
    let g : HyperSpace H R → ℝ≥0∞ := fun θ =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5))
          * PathSample.xiNet (extractHyper θ') h))) θ
    let f : HyperSpace H R → ℝ≥0∞ := fun θ =>
      ((((PathSample.hostRegime (extractHyper θ) h b
          - PathSample.hostRegime (extractHyper θ) h a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
    have hgm : Measurable g :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_xi))).indicator (measurableSet_le hmRtt measurable_const)
    have hfm : Measurable f :=
      (Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a)))
    have hind : IndepFun g f hyperMeasure := by
      refine indepFun_hyper_of_disjoint hdisj
        (f' := fun u =>
          let xiI := (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S_net]⟩
            + (3 / 5) * u ⟨.xiHostNet i, by simp [S_net]⟩
          let xiJ := (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S_net]⟩
            + (3 / 5) * u ⟨.xiHostNet j, by simp [S_net]⟩
          let bRtt := Real.exp (Real.log (1 / 1000)
            + (7 / 5) * (max xiI xiJ + (7 / 20) * u ⟨.xiPairRoute z, by simp [S_net]⟩)
            + (7 / 20) * u ⟨.pairBaseRttG z, by simp [S_net]⟩)
          if bRtt ≤ B then ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5))
            * (if h = i then xiI else xiJ))) else 0)
        (g' := fun v => ((((regimeIdx (pausedPath (v ⟨.swHostCells h, by simp [T_sw]⟩))
            (Real.exp (Real.log (1 / 300) + 1 * v ⟨.swHostRateG h, by simp [T_sw]⟩)) b
          - regimeIdx (pausedPath (v ⟨.swHostCells h, by simp [T_sw]⟩))
            (Real.exp (Real.log (1 / 300) + 1 * v ⟨.swHostRateG h, by simp [T_sw]⟩)) a).toNat
          + 1 : ℕ) : ℝ≥0∞) ^ k))
        ?_ (fun _ => rfl) ?_ ?_
      · intro θ; dsimp only [g]
        have hxiH : PathSample.xiNet (extractHyper θ) h
            = if h = i then (4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i)
              else (4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j) := by
          rcases hh with hhi | hhj
          · rw [hhi]; simp only [↓reduceIte]; rfl
          · rw [hhj]; simp only [Ne.symm hij, ↓reduceIte]; rfl
        have hbr : PathSample.baseRtt (extractHyper θ) i j
            = Real.exp (Real.log (1 / 1000)
                + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
                    ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
                  + (7 / 20) * θ (.xiPairRoute z))
                + (7 / 20) * θ (.pairBaseRttG z)) := by
          unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
          rw [dite_eq_right hij]; rfl
        by_cases hle : PathSample.baseRtt (extractHyper θ) i j ≤ B
        · have hle' : Real.exp (Real.log (1 / 1000)
              + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
                  ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
                + (7 / 20) * θ (.xiPairRoute z))
              + (7 / 20) * θ (.pairBaseRttG z)) ≤ B := hbr ▸ hle
          rw [Set.indicator_of_mem hle, hxiH]; simp only [hle', ↓reduceIte]
        · have hle' : ¬ Real.exp (Real.log (1 / 1000)
              + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
                  ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
                + (7 / 20) * θ (.xiPairRoute z))
              + (7 / 20) * θ (.pairBaseRttG z)) ≤ B := hbr ▸ hle
          rw [Set.indicator_of_notMem hle]; simp only [hle', ↓reduceIte]
      · have hm_xiI : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S_net}) → c.1.Val) =>
            (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S_net]⟩ + (3 / 5) * u ⟨.xiHostNet i, by simp [S_net]⟩ := by
          fun_prop
        have hm_xiJ : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S_net}) → c.1.Val) =>
            (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S_net]⟩ + (3 / 5) * u ⟨.xiHostNet j, by simp [S_net]⟩ := by
          fun_prop
        have hm_xiH : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S_net}) → c.1.Val) =>
            if h = i then (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S_net]⟩ + (3 / 5) * u ⟨.xiHostNet i, by simp [S_net]⟩
            else (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S_net]⟩ + (3 / 5) * u ⟨.xiHostNet j, by simp [S_net]⟩ := by
          by_cases hhi : h = i
          · simp only [hhi, ↓reduceIte]; exact hm_xiI
          · simp only [hhi, ↓reduceIte]; exact hm_xiJ
        have hm_rtt : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S_net}) → c.1.Val) =>
            Real.exp (Real.log (1 / 1000)
              + (7 / 5) * (max ((4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S_net]⟩
                  + (3 / 5) * u ⟨.xiHostNet i, by simp [S_net]⟩)
                  ((4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S_net]⟩
                  + (3 / 5) * u ⟨.xiHostNet j, by simp [S_net]⟩)
                + (7 / 20) * u ⟨.xiPairRoute z, by simp [S_net]⟩)
              + (7 / 20) * u ⟨.pairBaseRttG z, by simp [S_net]⟩) :=
          Real.measurable_exp.comp (((measurable_const.add (measurable_const.mul
            ((hm_xiI.max hm_xiJ).add (measurable_const.mul (measurable_pi_apply _))))).add
            (measurable_const.mul (measurable_pi_apply _))))
        exact Measurable.ite (measurableSet_le hm_rtt measurable_const)
          (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hm_xiH)))
          measurable_const
      · have hm_lam : Measurable fun v : ((c : {c : HyperCoord H R // c ∈ T_sw}) → c.1.Val) =>
            Real.exp (Real.log (1 / 300) + 1 * v ⟨.swHostRateG h, by simp [T_sw]⟩) := by fun_prop
        let cSw : {c : HyperCoord H R // c ∈ T_sw} := ⟨.swHostCells h, by simp [T_sw]⟩
        have hm_c : Measurable fun v : ((c : {c : HyperCoord H R // c ∈ T_sw}) → c.1.Val) =>
            (v cSw : Cells) := measurable_pi_apply cSw
        have hm_rb := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
          (hm_c.prodMk (hm_lam.mul_const b)))
        have hm_ra := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
          (hm_c.prodMk (hm_lam.mul_const a)))
        exact (Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp (hm_rb.sub hm_ra))
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hgm.aemeasurable hfm.aemeasurable).mp hind
    have h1 := lintegral_map' (μ := hyperMeasure) (measurable_fst.mul measurable_snd).aemeasurable
      (hgm.prodMk hfm).aemeasurable
    rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
    dsimp only [Pi.mul_apply] at h1
    change ∫⁻ θ, g θ * f θ ∂hyperMeasure ≤ _
    rw [← h1]
    have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(hyperMeasure.map f)
        = x * ∫⁻ y : ℝ≥0∞, y ∂(hyperMeasure.map f) := fun x => lintegral_const_mul x measurable_id
    simp_rw [hpull]
    rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hgm.aemeasurable,
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hfm.aemeasurable]
    have hf_eq : ∫⁻ θ, f θ ∂hyperMeasure
        = ENNReal.ofReal (if k = 1 then fpLinkSwFactor1 (b - a) else fpLinkSwFactor2 (b - a)) := by
      have hptS : ∀ θ : HyperSpace H R, f θ
          = ENNReal.ofReal ((1 + ((PathSample.hostRegime (extractHyper θ) h b
            - PathSample.hostRegime (extractHyper θ) h a : ℤ) : ℝ)) ^ k) := fun θ => by
        dsimp only [f]; rw [← hN_eq θ, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp_rw [hptS]
      rcases hk with rfl | rfl
      · simp only [pow_one, ↓reduceIte]; exact (unified_hostRegime_count_moments_eq h hab).1
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        exact (unified_hostRegime_count_moments_eq h hab).2
    rw [hf_eq]
    exact mul_le_mul_of_nonneg_right (unified_baseRtt_trunc_xiNet_exp_le hij hh ((k : ℝ) * (8 / 5)) B) zero_le
  have hreg_p : ∀ t : Time, Measurable fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) h t := fun t => (hreg_m t).comp measurable_fst
  have hN_p : Measurable fun p : UnifiedSpace H R =>
      (PathSample.hostRegime (extractHyper p.1) h b
        - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1 :=
    (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp
      ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_p b).sub (hreg_p a)))
  have hInd_host : ∀ (idx : Fin 18) (m : ℤ) (θ₁ θ₂ : HyperSpace H R),
      (∀ c ≠ .hostRegimeParam h idx m, θ₁ c = θ₂ c) →
      PathSample.baseRtt (extractHyper θ₁) i j = PathSample.baseRtt (extractHyper θ₂) i j
      ∧ PathSample.xiNet (extractHyper θ₁) h = PathSample.xiNet (extractHyper θ₂) h
      ∧ ∀ t, PathSample.hostRegime (extractHyper θ₁) h t
          = PathSample.hostRegime (extractHyper θ₂) h t := fun idx m θ₁ θ₂ hne => by
    refine ⟨?_, ?_, fun t => ?_⟩
    · unfold PathSample.baseRtt; rw [dite_eq_right hij, dite_eq_right hij]
      change Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
              ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
            + (7 / 20) * θ₁ (.xiPairRoute z)) + (7 / 20) * θ₁ (.pairBaseRttG z))
        = Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
              ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
            + (7 / 20) * θ₂ (.xiPairRoute z)) + (7 / 20) * θ₂ (.pairBaseRttG z))
      rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp),
        hne (.xiPairRoute z) (by simp), hne (.pairBaseRttG z) (by simp)]
    · change (4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet h)
        = (4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet h)
      rw [hne .xiGlobalNet (by simp), hne (.xiHostNet h) (by simp)]
    · change regimeIdx (pausedPath (θ₁ (.swHostCells h)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₁ (.swHostRateG h))) t
        = regimeIdx (pausedPath (θ₂ (.swHostCells h)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₂ (.swHostRateG h))) t
      rw [hne (.swHostCells h) (by simp), hne (.swHostRateG h) (by simp)]
  have hSV_ne : ∀ m₁ m₂ : ℤ,
      (HyperCoord.hostRegimeParam (R := R) h idxS m₁) ≠ HyperCoord.hostRegimeParam h idxV m₂ := by
    intro m₁ m₂ heq; injection heq with _ hIdx _; exact hSV hIdx
  constructor
  · -- `L¹`
    rw [← lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal (hostJitScaleWinSup h idxS idxV a b θ')) θ)
      ((ENNReal.measurable_ofReal.comp hS_m).indicator (measurableSet_le hmRtt measurable_const))]
    have hpt1 : ∀ p : UnifiedSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (hostJitScaleWinSup h idxS idxV a b θ')) p.1
        = (ENNReal.ofReal (8 / 100000)
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * PathSample.xiNet (extractHyper θ') h))) p.1)
          * ∑ k ∈ Finset.range ((PathSample.hostRegime (extractHyper p.1) h b
                - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1),
              ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) * p.1 (.hostRegimeParam h idxS
                (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ)))))
              * ENNReal.ofReal (Real.exp (1 * sigmoid (-1 / 2 + (1 / 2) * p.1 (.hostRegimeParam h idxV
                (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ)))))) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
        simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold hostJitScaleWinSup; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold PathSample.logNorm
        rw [one_mul, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]; ring
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB, mul_zero, zero_mul]
    simp_rw [hpt1]
    have hW1_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (8 / 100000)
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * PathSample.xiNet (extractHyper θ') h))) p.1 :=
      measurable_const.mul (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_xi))).indicator (measurableSet_le hmRtt measurable_const)).comp
        measurable_fst)
    have hstep := lintegral_unified_regime_sum_pair_apply_le hSV_ne
      (eval₁ := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => by simp [hyperCoordLaw])
      (eval₂ := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => by simp [hyperCoordLaw])
      hW1_m (hreg_p a) hN_p
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hxi, hreg⟩ := hInd_host idxS m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩; dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hxi]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2])
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hxi, hreg⟩ := hInd_host idxV m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩; dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hxi]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2])
      (f₁ := fun x => ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) * x)))
      (f₂ := fun x => ENNReal.ofReal (Real.exp (1 * sigmoid (-1 / 2 + (1 / 2) * x))))
      (by fun_prop) (by unfold sigmoid; fun_prop)
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ (7 / 20)))
      (lintegral_exp_mul_vol_gaussian_le (by norm_num))
    refine hstep.trans ?_
    have hm_in : Measurable fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * (8 / 5) * PathSample.xiNet (extractHyper θ') h))) θ
        * ((((PathSample.hostRegime (extractHyper θ) h b
            - PathSample.hostRegime (extractHyper θ) h a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1) :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_xi))).indicator (measurableSet_le hmRtt measurable_const)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 1)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew1 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal (8 / 100000)
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * PathSample.xiNet (extractHyper θ') h))) p.1
            * (((PathSample.hostRegime (extractHyper p.1) h b
                - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal (8 / 100000)
          * (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * (8 / 5) * PathSample.xiNet (extractHyper θ') h))) p.1
              * ((((PathSample.hostRegime (extractHyper p.1) h b
                  - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1)) :=
      fun p => by simp only [Nat.cast_one, one_mul, pow_one, mul_assoc]
    simp_rw [hrew1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_in]
    have hc1 := hprod_h 1 (Or.inl rfl)
    simp only [↓reduceIte] at hc1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 zero_le) zero_le).trans_eq ?_
    have hv := fpVolExpPow_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    have h1 := fpTruncXiNetExp_nonneg (8 / 5) B
    have h2 := fpLinkSwFactor1_nonneg hW
    simp only [Nat.cast_one, one_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold fpHostJitScaleTruncL1; ring
  · -- `L²`
    rw [← lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((hostJitScaleWinSup h idxS idxV a b θ') ^ 2)) θ)
      ((ENNReal.measurable_ofReal.comp (hS_m.pow_const 2)).indicator
        (measurableSet_le hmRtt measurable_const))]
    have hpt2 : ∀ p : UnifiedSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((hostJitScaleWinSup h idxS idxV a b θ') ^ 2)) p.1
        ≤ (ENNReal.ofReal ((8 / 100000 : ℝ) ^ 2)
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((16 / 5 : ℝ) * PathSample.xiNet (extractHyper θ') h))) p.1
            * (((PathSample.hostRegime (extractHyper p.1) h b
                - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1 : ℕ) : ℝ≥0∞))
          * ∑ k ∈ Finset.range ((PathSample.hostRegime (extractHyper p.1) h b
                - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1),
              ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) * p.1 (.hostRegimeParam h idxS
                (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ)))))
              * ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * p.1 (.hostRegimeParam h idxV
                (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ)))))) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
        simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold hostJitScaleWinSup
        set N := (PathSample.hostRegime (extractHyper p.1) h b
          - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
          (f := fun k => PathSample.logNorm (Real.log (8 / 100000) + 8 / 5 * PathSample.xiNet (extractHyper p.1) h)
            (7 / 20) (p.1 (.hostRegimeParam h idxS (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ))))
            * Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.hostRegimeParam h idxV
              (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ))))))
        rw [Finset.card_range] at hcs
        refine hcs.trans_eq ?_
        rw [show (8 / 100000 : ℝ) ^ 2 * Real.exp (16 / 5 * PathSample.xiNet (extractHyper p.1) h) * (N : ℝ)
            * ∑ k ∈ Finset.range N,
                (Real.exp (7 / 10 * p.1 (.hostRegimeParam h idxS
                  (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ))))
                * Real.exp (2 * sigmoid (-1 / 2 + 1 / 2 * p.1 (.hostRegimeParam h idxV
                  (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ))))))
          = (N : ℝ) * ((8 / 100000 : ℝ) ^ 2 * Real.exp (16 / 5 * PathSample.xiNet (extractHyper p.1) h)
            * ∑ k ∈ Finset.range N,
                (Real.exp (7 / 10 * p.1 (.hostRegimeParam h idxS
                  (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ))))
                * Real.exp (2 * sigmoid (-1 / 2 + 1 / 2 * p.1 (.hostRegimeParam h idxV
                  (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ))))))) by ring]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold PathSample.logNorm
        rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
        have hlog : (2 : ℝ) * Real.log (8 / 100000 : ℝ) = Real.log ((8 / 100000 : ℝ) ^ 2) := by
          rw [Real.log_pow]; push_cast; rfl
        have harg : ((2 : ℕ) : ℝ) * (Real.log (8 / 100000) + 8 / 5 * PathSample.xiNet (extractHyper p.1) h
              + 7 / 20 * p.1 (.hostRegimeParam h idxS (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ))))
            = Real.log ((8 / 100000 : ℝ) ^ 2)
              + (16 / 5 * PathSample.xiNet (extractHyper p.1) h
                + 7 / 10 * p.1 (.hostRegimeParam h idxS (PathSample.hostRegime (extractHyper p.1) h a + (k : ℤ)))) := by
          push_cast; rw [← hlog]; ring
        rw [harg, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]; push_cast; ring
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]; simp
    refine (lintegral_mono hpt2).trans ?_
    have hW2_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ((8 / 100000 : ℝ) ^ 2)
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp ((16 / 5 : ℝ) * PathSample.xiNet (extractHyper θ') h))) p.1
          * (((PathSample.hostRegime (extractHyper p.1) h b
              - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1 : ℕ) : ℝ≥0∞) :=
      ((measurable_const.mul (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_xi))).indicator (measurableSet_le hmRtt measurable_const)).comp
        measurable_fst)).mul ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hN_p))
    have hstep := lintegral_unified_regime_sum_pair_apply_le hSV_ne
      (eval₁ := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => by simp [hyperCoordLaw])
      (eval₂ := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => by simp [hyperCoordLaw])
      hW2_m (hreg_p a) hN_p
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hxi, hreg⟩ := hInd_host idxS m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩; dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hxi, hreg a, hreg b]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2, hreg a, hreg b])
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hxi, hreg⟩ := hInd_host idxV m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩; dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hxi, hreg a, hreg b]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2, hreg a, hreg b])
      (f₁ := fun x => ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) * x)))
      (f₂ := fun x => ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * x))))
      (by fun_prop) (by unfold sigmoid; fun_prop)
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ (7 / 10)))
      (lintegral_exp_mul_vol_gaussian_le (by norm_num))
    refine hstep.trans ?_
    have hm_in : Measurable fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * (8 / 5) * PathSample.xiNet (extractHyper θ') h))) θ
        * ((((PathSample.hostRegime (extractHyper θ) h b
            - PathSample.hostRegime (extractHyper θ) h a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_xi))).indicator (measurableSet_le hmRtt measurable_const)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 2)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew2 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal ((8 / 100000 : ℝ) ^ 2)
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((16 / 5 : ℝ) * PathSample.xiNet (extractHyper θ') h))) p.1
            * (((PathSample.hostRegime (extractHyper p.1) h b
                - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1 : ℕ) : ℝ≥0∞)
            * (((PathSample.hostRegime (extractHyper p.1) h b
                - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal ((8 / 100000 : ℝ) ^ 2)
          * (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * (8 / 5) * PathSample.xiNet (extractHyper θ') h))) p.1
              * ((((PathSample.hostRegime (extractHyper p.1) h b
                  - PathSample.hostRegime (extractHyper p.1) h a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2)) :=
      fun p => by
        rw [show ((2 : ℕ) : ℝ) * (8 / 5) = 16 / 5 by norm_num]; simp only [sq, mul_assoc]
    simp_rw [hrew2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_in]
    have hc2 := hprod_h 2 (Or.inr rfl)
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hc2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc2 zero_le) zero_le).trans_eq ?_
    have hv := fpVolExpPow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    have h1 := fpTruncXiNetExp_nonneg (16 / 5) B
    have h2 := fpLinkSwFactor2_nonneg hW
    rw [show ((2 : ℕ) : ℝ) * (8 / 5) = 16 / 5 by norm_num]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold fpHostJitScaleTruncSq; ring

/-- Truncated `L¹` and `L²` bounds on `linkJitScaleWinSup c0 i j idxS idxV a b` over `{baseRtt i j ≤ B}`
for `i ≠ j`, `c0 > 0`, and `idxS ≠ idxV` (covers both `ownJitScaleWinSup` and `pktJitScaleWinSup`). -/
theorem unified_linkJitScaleWinSup_trunc_moments_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    {c0 : ℝ} (hc0 : 0 < c0) {idxS idxV : Fin 30} (hSV : idxS ≠ idxV)
    {a b : Time} (hab : a ≤ b) (B : ℝ) :
    (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (linkJitScaleWinSup c0 i j idxS idxV a b θ')) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpLinkJitScaleTruncL1 c0 B (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((linkJitScaleWinSup c0 i j idxS idxV a b θ') ^ 2)) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpLinkJitScaleTruncSq c0 B (b - a))) := by
  set z := pairOf i j hij
  have hW : 0 ≤ b - a := sub_nonneg.mpr hab
  have hreg_m : ∀ t : Time, Measurable fun θ : HyperSpace H R =>
      PathSample.linkRegime (extractHyper θ) i j t := fun t => by
    have hsw_m : Measurable fun θ : HyperSpace H R => (θ (.swLinkCells i j) : Cells) :=
      measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)
    have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j := by
      have hrew : (fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j)
          = fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)) := funext fun _ => rfl
      rw [hrew]; fun_prop
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      (hsw_m.prodMk (hlam_m.mul measurable_const)))
  have hmRtt : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
        = fun θ => Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute z))
          + (7 / 20) * θ (.pairBaseRttG z)) := funext fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
      rw [dite_eq_right hij]; rfl
    rw [h1]; fun_prop
  have hm_wn : Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
        = fun θ => max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
            ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j)) := funext fun _ => rfl
    rw [h1]; fun_prop
  have hS_m : Measurable (linkJitScaleWinSup (R := R) c0 i j idxS idxV a b) := by
    have hrew : linkJitScaleWinSup (R := R) c0 i j idxS idxV a b = fun θ =>
        ∑' m : ℤ, ({θ' : HyperSpace H R | PathSample.linkRegime (extractHyper θ') i j a = m}).indicator
          (fun θ' => ∑' n : ℕ, ({θ'' : HyperSpace H R |
            (PathSample.linkRegime (extractHyper θ'') i j b
              - PathSample.linkRegime (extractHyper θ'') i j a).toNat + 1 = n}).indicator
            (fun θ'' => ∑ k ∈ Finset.range n,
              Real.exp (Real.log c0 + (8 / 5) * PathSample.xiPairNet (extractHyper θ'') i j
                + (7 / 20) * θ'' (.linkRegimeParam i j idxS (m + (k : ℤ))))
              * Real.exp (sigmoid (-1 / 2 + (1 / 2) * θ'' (.linkRegimeParam i j idxV (m + (k : ℤ)))))) θ') θ :=
      funext fun θ => by
        rw [tsum_eq_single (PathSample.linkRegime (extractHyper θ) i j a)]
        · rw [Set.indicator_of_mem rfl]
          rw [tsum_eq_single ((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1)]
          · rw [Set.indicator_of_mem rfl]; rfl
          · intro n hn; exact Set.indicator_of_notMem (Ne.symm hn) _
        · intro m hm; exact Set.indicator_of_notMem (Ne.symm hm) _
    rw [hrew]
    refine Measurable.tsum fun m => ?_
    refine (Measurable.tsum fun n => ?_).indicator (measurableSet_eq_fun (hreg_m a) measurable_const)
    have hN_m : Measurable fun θ : HyperSpace H R =>
        (PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 :=
      (Measurable.of_discrete (f := fun r : ℕ => r + 1)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a)))
    refine (Finset.measurable_sum _ fun k _ => ?_).indicator (measurableSet_eq_fun hN_m measurable_const)
    refine (Real.measurable_exp.comp ((measurable_const.add (measurable_const.mul hm_wn)).add
      (measurable_const.mul (measurable_pi_apply _)))).mul ?_
    unfold sigmoid; fun_prop
  have hN_eq : ∀ θ : HyperSpace H R,
      (((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ)
        = 1 + ((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ) := fun θ => by
    have hle : PathSample.linkRegime (extractHyper θ) i j a
        ≤ PathSample.linkRegime (extractHyper θ) i j b :=
      Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left hab
        (PathSample.logNorm_pos _ _ _).le))
    have hto : ((PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a).toNat : ℤ)
        = PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have htoR : (((PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a).toNat : ℕ) : ℝ)
        = ((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ) := by exact_mod_cast hto
    push_cast; rw [Int.cast_sub] at htoR; linarith
  have hprod_l : ∀ (k : ℕ) (hk : k = 1 ∨ k = 2),
      ∫⁻ θ : HyperSpace H R,
          ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (Real.exp (((k : ℝ) * (8 / 5))
              * PathSample.xiPairNet (extractHyper θ') i j))) θ
          * ((((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
        ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpTruncXiNetExp ((k : ℝ) * (8 / 5)) B)
        * ENNReal.ofReal (if k = 1 then fpLinkSwFactor1 (b - a) else fpLinkSwFactor2 (b - a)) := by
    intro k hk
    let T1 : Set (HyperCoord H R) := {.swLinkRateG i j, .swLinkCells i j}
    have hdisj1 : Disjoint ({.xiGlobalNet, .xiHostNet i, .xiHostNet j,
        .xiPairRoute z, .pairBaseRttG z} : Set (HyperCoord H R)) T1 := by
      rw [Set.disjoint_left]; intro c hc
      simp only [T1, Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
    refine lintegral_hyper_trunc_xiPairNet_mul_indep hij ((k : ℝ) * (8 / 5)) B hdisj1 ?_ ?_
    · refine ⟨fun u => ((((regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
            (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) b
          - regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
            (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) a).toNat
          + 1 : ℕ) : ℝ≥0∞) ^ k), ?_, fun _ => rfl⟩
      have hm_lam : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩) := by fun_prop
      let cSw : {c : HyperCoord H R // c ∈ T1} := ⟨.swLinkCells i j, by simp [T1]⟩
      have hm_c : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          (u cSw : Cells) := measurable_pi_apply cSw
      have hm_rb := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (hm_c.prodMk (hm_lam.mul_const b)))
      have hm_ra := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (hm_c.prodMk (hm_lam.mul_const a)))
      exact (Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp (hm_rb.sub hm_ra))
    · have hptS : ∀ θ : HyperSpace H R,
          ((((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
          = ENNReal.ofReal ((1 + ((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ)) ^ k) := fun θ => by
        rw [← hN_eq θ, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp_rw [hptS]
      rcases hk with rfl | rfl
      · simp only [pow_one, ↓reduceIte]; exact (unified_linkRegime_count_moments_eq i j hab).1.le
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        exact (unified_linkRegime_count_moments_eq i j hab).2.le
  have hreg_p : ∀ t : Time, Measurable fun p : UnifiedSpace H R =>
      PathSample.linkRegime (extractHyper p.1) i j t := fun t => (hreg_m t).comp measurable_fst
  have hN_p : Measurable fun p : UnifiedSpace H R =>
      (PathSample.linkRegime (extractHyper p.1) i j b
        - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 :=
    (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp
      ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_p b).sub (hreg_p a)))
  have hInd_link : ∀ (idx : Fin 30) (m : ℤ) (θ₁ θ₂ : HyperSpace H R),
      (∀ c ≠ .linkRegimeParam i j idx m, θ₁ c = θ₂ c) →
      PathSample.baseRtt (extractHyper θ₁) i j = PathSample.baseRtt (extractHyper θ₂) i j
      ∧ PathSample.xiPairNet (extractHyper θ₁) i j = PathSample.xiPairNet (extractHyper θ₂) i j
      ∧ ∀ t, PathSample.linkRegime (extractHyper θ₁) i j t
          = PathSample.linkRegime (extractHyper θ₂) i j t := fun idx m θ₁ θ₂ hne => by
    refine ⟨?_, ?_, fun t => ?_⟩
    · unfold PathSample.baseRtt; rw [dite_eq_right hij, dite_eq_right hij]
      change Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
              ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
            + (7 / 20) * θ₁ (.xiPairRoute z)) + (7 / 20) * θ₁ (.pairBaseRttG z))
        = Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
              ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
            + (7 / 20) * θ₂ (.xiPairRoute z)) + (7 / 20) * θ₂ (.pairBaseRttG z))
      rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp),
        hne (.xiPairRoute z) (by simp), hne (.pairBaseRttG z) (by simp)]
    · change max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
          ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
        = max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
          ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
      rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp)]
    · change regimeIdx (pausedPath (θ₁ (.swLinkCells i j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₁ (.swLinkRateG i j))) t
        = regimeIdx (pausedPath (θ₂ (.swLinkCells i j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ₂ (.swLinkRateG i j))) t
      rw [hne (.swLinkCells i j) (by simp), hne (.swLinkRateG i j) (by simp)]
  have hSV_ne : ∀ m₁ m₂ : ℤ,
      (HyperCoord.linkRegimeParam (R := R) i j idxS m₁) ≠ HyperCoord.linkRegimeParam i j idxV m₂ := by
    intro m₁ m₂ heq; injection heq with _ _ hIdx _; exact hSV hIdx
  constructor
  · -- `L¹`
    rw [← lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal (linkJitScaleWinSup c0 i j idxS idxV a b θ')) θ)
      ((ENNReal.measurable_ofReal.comp hS_m).indicator (measurableSet_le hmRtt measurable_const))]
    have hpt1 : ∀ p : UnifiedSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (linkJitScaleWinSup c0 i j idxS idxV a b θ')) p.1
        = (ENNReal.ofReal c0
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * PathSample.xiPairNet (extractHyper θ') i j))) p.1)
          * ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
              ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) * p.1 (.linkRegimeParam i j idxS
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))))
              * ENNReal.ofReal (Real.exp (1 * sigmoid (-1 / 2 + (1 / 2) * p.1 (.linkRegimeParam i j idxV
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))))) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
        simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold linkJitScaleWinSup; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold PathSample.logNorm
        rw [one_mul, Real.exp_add, Real.exp_add, Real.exp_log hc0]; ring
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB, mul_zero, zero_mul]
    simp_rw [hpt1]
    have hW1_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal c0
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * PathSample.xiPairNet (extractHyper θ') i j))) p.1 :=
      measurable_const.mul (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).comp
        measurable_fst)
    have hstep := lintegral_unified_regime_sum_pair_apply_le hSV_ne
      (eval₁ := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => by simp [hyperCoordLaw])
      (eval₂ := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => by simp [hyperCoordLaw])
      hW1_m (hreg_p a) hN_p
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hwn, hreg⟩ := hInd_link idxS m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩; dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hwn]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2])
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hwn, hreg⟩ := hInd_link idxV m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩; dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hwn]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2])
      (f₁ := fun x => ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) * x)))
      (f₂ := fun x => ENNReal.ofReal (Real.exp (1 * sigmoid (-1 / 2 + (1 / 2) * x))))
      (by fun_prop) (by unfold sigmoid; fun_prop)
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ (7 / 20)))
      (lintegral_exp_mul_vol_gaussian_le (by norm_num))
    refine hstep.trans ?_
    have hm_in : Measurable fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * (8 / 5) * PathSample.xiPairNet (extractHyper θ') i j))) θ
        * ((((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1) :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 1)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew1 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal c0
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal c0
          * (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * (8 / 5) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
              * ((((PathSample.linkRegime (extractHyper p.1) i j b
                  - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1)) :=
      fun p => by simp only [Nat.cast_one, one_mul, pow_one, mul_assoc]
    simp_rw [hrew1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_in]
    have hc1 := hprod_l 1 (Or.inl rfl)
    simp only [↓reduceIte] at hc1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 zero_le) zero_le).trans_eq ?_
    have hv := fpVolExpPow_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    have h1 := fpTruncXiNetExp_nonneg (8 / 5) B
    have h2 := fpLinkSwFactor1_nonneg hW
    simp only [Nat.cast_one, one_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold fpLinkJitScaleTruncL1; ring
  · -- `L²`
    rw [← lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((linkJitScaleWinSup c0 i j idxS idxV a b θ') ^ 2)) θ)
      ((ENNReal.measurable_ofReal.comp (hS_m.pow_const 2)).indicator
        (measurableSet_le hmRtt measurable_const))]
    have hpt2 : ∀ p : UnifiedSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((linkJitScaleWinSup c0 i j idxS idxV a b θ') ^ 2)) p.1
        ≤ (ENNReal.ofReal (c0 ^ 2)
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((16 / 5 : ℝ) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞))
          * ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
              ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) * p.1 (.linkRegimeParam i j idxS
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))))
              * ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * p.1 (.linkRegimeParam i j idxV
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))))) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
        simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          ← ENNReal.ofReal_mul (sq_nonneg c0), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold linkJitScaleWinSup
        set N := (PathSample.linkRegime (extractHyper p.1) i j b
          - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
          (f := fun k => PathSample.logNorm (Real.log c0 + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
            (7 / 20) (p.1 (.linkRegimeParam i j idxS (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))
            * Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.linkRegimeParam i j idxV
              (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))))
        rw [Finset.card_range] at hcs
        refine hcs.trans_eq ?_
        rw [show c0 ^ 2 * Real.exp (16 / 5 * PathSample.xiPairNet (extractHyper p.1) i j) * (N : ℝ)
            * ∑ k ∈ Finset.range N,
                (Real.exp (7 / 10 * p.1 (.linkRegimeParam i j idxS
                  (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))
                * Real.exp (2 * sigmoid (-1 / 2 + 1 / 2 * p.1 (.linkRegimeParam i j idxV
                  (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))))
          = (N : ℝ) * (c0 ^ 2 * Real.exp (16 / 5 * PathSample.xiPairNet (extractHyper p.1) i j)
            * ∑ k ∈ Finset.range N,
                (Real.exp (7 / 10 * p.1 (.linkRegimeParam i j idxS
                  (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))
                * Real.exp (2 * sigmoid (-1 / 2 + 1 / 2 * p.1 (.linkRegimeParam i j idxV
                  (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))))) by ring]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold PathSample.logNorm
        rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
        have hlog : (2 : ℝ) * Real.log c0 = Real.log (c0 ^ 2) := by rw [Real.log_pow]; push_cast; rfl
        have harg : ((2 : ℕ) : ℝ) * (Real.log c0 + 8 / 5 * PathSample.xiPairNet (extractHyper p.1) i j
              + 7 / 20 * p.1 (.linkRegimeParam i j idxS (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))
            = Real.log (c0 ^ 2)
              + (16 / 5 * PathSample.xiPairNet (extractHyper p.1) i j
                + 7 / 10 * p.1 (.linkRegimeParam i j idxS (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))) := by
          push_cast; rw [← hlog]; ring
        rw [harg, Real.exp_add, Real.exp_add, Real.exp_log (pow_pos hc0 2)]; push_cast; ring
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]; simp
    refine (lintegral_mono hpt2).trans ?_
    have hW2_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (c0 ^ 2)
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp ((16 / 5 : ℝ) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
          * (((PathSample.linkRegime (extractHyper p.1) i j b
              - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) :=
      ((measurable_const.mul (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).comp
        measurable_fst)).mul ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hN_p))
    have hstep := lintegral_unified_regime_sum_pair_apply_le hSV_ne
      (eval₁ := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => by simp [hyperCoordLaw])
      (eval₂ := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => by simp [hyperCoordLaw])
      hW2_m (hreg_p a) hN_p
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hwn, hreg⟩ := hInd_link idxS m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩; dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hwn, hreg a, hreg b]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2, hreg a, hreg b])
      (fun m θ₁ θ₂ ω hne => by
        obtain ⟨hbr, hwn, hreg⟩ := hInd_link idxV m θ₁ θ₂ hne
        refine ⟨?_, hreg a, by dsimp only; rw [hreg a, hreg b]⟩; dsimp only
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hwn, hreg a, hreg b]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2, hreg a, hreg b])
      (f₁ := fun x => ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) * x)))
      (f₂ := fun x => ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * x))))
      (by fun_prop) (by unfold sigmoid; fun_prop)
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ (7 / 10)))
      (lintegral_exp_mul_vol_gaussian_le (by norm_num))
    refine hstep.trans ?_
    have hm_in : Measurable fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * (8 / 5) * PathSample.xiPairNet (extractHyper θ') i j))) θ
        * ((((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 2)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew2 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal (c0 ^ 2)
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((16 / 5 : ℝ) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal (c0 ^ 2)
          * (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * (8 / 5) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
              * ((((PathSample.linkRegime (extractHyper p.1) i j b
                  - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2)) :=
      fun p => by
        rw [show ((2 : ℕ) : ℝ) * (8 / 5) = 16 / 5 by norm_num]; simp only [sq, mul_assoc]
    simp_rw [hrew2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_in]
    have hc2 := hprod_l 2 (Or.inr rfl)
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hc2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc2 zero_le) zero_le).trans_eq ?_
    have hv := fpVolExpPow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    have h1 := fpTruncXiNetExp_nonneg (16 / 5) B
    have h2 := fpLinkSwFactor2_nonneg hW
    rw [show ((2 : ℕ) : ℝ) * (8 / 5) = 16 / 5 by norm_num]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg c0), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold fpLinkJitScaleTruncSq; ring

theorem unified_txJitScaleWinSup_trunc_moments_le [DecidableEq H] {i j h : H} (hij : i ≠ j)
    (hh : h = i ∨ h = j) {a b : Time} (hab : a ≤ b) (B : ℝ) :
    (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (txJitScaleWinSup h a b θ')) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpHostJitScaleTruncL1 B (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((txJitScaleWinSup h a b θ') ^ 2)) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpHostJitScaleTruncSq B (b - a))) :=
  unified_hostJitScaleWinSup_trunc_moments_le hij hh (by decide) hab B

theorem unified_rxJitScaleWinSup_trunc_moments_le [DecidableEq H] {i j h : H} (hij : i ≠ j)
    (hh : h = i ∨ h = j) {a b : Time} (hab : a ≤ b) (B : ℝ) :
    (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (rxJitScaleWinSup h a b θ')) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpHostJitScaleTruncL1 B (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((rxJitScaleWinSup h a b θ') ^ 2)) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpHostJitScaleTruncSq B (b - a))) :=
  unified_hostJitScaleWinSup_trunc_moments_le hij hh (by decide) hab B

theorem unified_ownJitScaleWinSup_trunc_moments_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    {a b : Time} (hab : a ≤ b) (B : ℝ) :
    (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (ownJitScaleWinSup i j a b θ')) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpLinkJitScaleTruncL1 (1 / 10000) B (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((ownJitScaleWinSup i j a b θ') ^ 2)) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpLinkJitScaleTruncSq (1 / 10000) B (b - a))) :=
  unified_linkJitScaleWinSup_trunc_moments_le hij (by norm_num) (by decide) hab B

theorem unified_pktJitScaleWinSup_trunc_moments_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    {a b : Time} (hab : a ≤ b) (B : ℝ) :
    (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (pktJitScaleWinSup i j a b θ')) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpLinkJitScaleTruncL1 (8 / 100000) B (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((pktJitScaleWinSup i j a b θ') ^ 2)) θ ∂hyperMeasure
      ≤ ENNReal.ofReal (fpLinkJitScaleTruncSq (8 / 100000) B (b - a))) :=
  unified_linkJitScaleWinSup_trunc_moments_le hij (by norm_num) (by decide) hab B

end JitterScaleWindowBounds

end Unisono.Solutions.Tight
