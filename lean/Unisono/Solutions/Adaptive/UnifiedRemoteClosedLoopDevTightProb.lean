/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevTight

/-!
# Full-Prior Tight Device-Window Bad-Block & Exit Bounds (`UnifiedRemoteClosedLoopDevTightProb`)

Probabilistic companion to `UnifiedRemoteClosedLoopDevTight`:
1. **Section 1 (`TightDevProbHelpers`):** tight Gaussian linear-combination tails, filtered
   bad-host-regime counts across all 4 device-regime scales (`z_cb`, `z_r`, `z_o`, `z_p`),
   i.i.d. Bernoulli Chernoff on `devOutU`, Gaussian marginal tail on `devReportGP`, and
   `devBiasEp` positive-backlog probability bounds.
2. **Section 2 (`TightDevMainBounds`):** full-prior bad-block and exit-block expectations
   `unified_devTight_bad_lintegral_le`, `unified_devTight_exit_lintegral_le`, and
   `unified_devTight_bad_and_exit_lintegral_le`.
3. **Section 3 (`TightDevSpecializations`):** speaker (`OutTightGood`) and capture (`CapTightGood`)
   specializations (`outTightGood_implies_readErr`, `capTightGood_implies_readErr`,
   `unified_outTight_bad_and_exit_lintegral_le`, `unified_capTight_bad_and_exit_lintegral_le`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog handledAt handledAt_mono le_handledAt)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one fifoMax fifoMax_mono le_fifoMax)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 3: Full-Prior Probability Helpers (`TightDevProbHelpers`) -/

section TightDevProbHelpers

/-- Helper: tight Gaussian tail for linear combination `a * X + b * Y` of independent `N(0, 1)`. -/
theorem fp_prob_gaussian_linear_tight_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    (hind : IndepFun X Y P) {a b z : ℝ} (hab : 0 < a ^ 2 + b ^ 2) (hz : 0 < z) :
    P {ω | z * Real.sqrt (a ^ 2 + b ^ 2) < a * X ω + b * Y ω}
      ≤ ENNReal.ofReal (tightGaussTail z) := by
  set σ := Real.sqrt (a ^ 2 + b ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hab
  let v : ℝ≥0 := ⟨a ^ 2 + b ^ 2, hab.le⟩
  have hl_raw := fp_hasLaw_gaussian_linear hX hY hind a b
  have hv_eq : NNReal.mk (a ^ 2) (sq_nonneg _) * 1 + NNReal.mk (b ^ 2) (sq_nonneg _) * 1 = v := by
    apply NNReal.eq; change a ^ 2 * 1 + b ^ 2 * 1 = a ^ 2 + b ^ 2; ring
  rw [hv_eq] at hl_raw
  have hl_std : HasLaw (fun ω => (a * X ω + b * Y ω) / σ) (gaussianReal 0 1) P := by
    refine ⟨hl_raw.aemeasurable.div_const σ, ?_⟩
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) σ⁻¹
    rw [mul_zero] at h1
    have hv1 : NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg _) * v = 1 := by
      apply NNReal.eq; change (σ⁻¹) ^ 2 * (a ^ 2 + b ^ 2) = 1
      rw [inv_pow, Real.sq_sqrt hab.le, inv_mul_cancel₀ hab.ne']
    rw [hv1] at h1
    have hc : (fun ω => (a * X ω + b * Y ω) / σ)
        = (fun x => σ⁻¹ * x) ∘ (fun ω => a * X ω + b * Y ω) :=
      funext fun ω => div_eq_inv_mul _ _
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul σ⁻¹).aemeasurable
      hl_raw.aemeasurable, hl_raw.map_eq, h1]
  have hset : {ω | z * σ < a * X ω + b * Y ω} = {ω | z < (a * X ω + b * Y ω) / σ} := by
    ext ω; exact (lt_div_iff₀ hσ_pos).symm
  rw [hset]
  exact fp_prob_gaussian_tight_gt hl_std hz

open Classical in
/-- **Generic filtered bad-host-regime count (`unified_hostRegime_badPred_lintegral_le`):**
for ANY measurable predicate `P : ℤ → HyperSpace H R → Prop` independent of `{swHostCells h,
swHostRateG h}` and `isClockDevHyperCoord`, with uniform tail `hyperMeasure {θ | P m θ} ≤ ofReal q`,
the expected number of visited regimes `m ∈ [hostRegime h (t₀ p), hostRegime h (t₁ p)]` satisfying
`P m p.1` is at most `q * (1 + fpHostSwRateMean * L)`! -/
theorem unified_hostRegime_badPred_lintegral_le (h : H) (P : ℤ → HyperSpace H R → Prop)
    {q : ℝ} (_hq : 0 ≤ q)
    (hP_m : ∀ m, MeasurableSet {θ : HyperSpace H R | P m θ})
    (hP_indep : ∀ m s L, IndepFun (fun θ : HyperSpace H R =>
        (PathSample.hostRegime (extractHyper θ) h s,
          PathSample.hostRegime (extractHyper θ) h (s + L)))
      (fun θ : HyperSpace H R => Set.indicator {θ' | P m θ'} (1 : HyperSpace H R → ℝ≥0∞) θ)
      hyperMeasure)
    (hP_cd : ∀ m θ₁ θ₂, (∀ c, ¬ isClockDevHyperCoord c → θ₁ c = θ₂ c) → (P m θ₁ ↔ P m θ₂))
    (hP_prob : ∀ m, hyperMeasure {θ : HyperSpace H R | P m θ} ≤ ENNReal.ofReal q)
    {t₀ t₁ : UnifiedSpace H R → Time} {L : ℝ} (hL : 0 ≤ L)
    (_ht_le : ∀ p, t₀ p ≤ t₁ p) (ht_span : ∀ p, t₁ p - t₀ p ≤ L)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂) :
    ∫⁻ p : UnifiedSpace H R,
        (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
            (PathSample.hostRegime (extractHyper p.1) h (t₁ p))).filter fun m =>
          P m p.1).card : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (q * (1 + fpHostSwRateMean * L)) := by
  classical
  have hdet : ∀ s : Time,
      ∫⁻ p : UnifiedSpace H R,
          (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
              (PathSample.hostRegime (extractHyper p.1) h (s + L))).filter fun m =>
            P m p.1).card : ℝ≥0∞) ∂unifiedMeasure
        ≤ ENNReal.ofReal (q * (1 + fpHostSwRateMean * L)) := fun s => by
    let m0 : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h s
    let m1 : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (s + L)
    have hm0_m : Measurable m0 := fp_measurable_hostRegime h measurable_const
    have hm1_m : Measurable m1 := fp_measurable_hostRegime h measurable_const
    have hcard_tsum : ∀ p : UnifiedSpace H R,
        (((Finset.Icc (m0 p) (m1 p)).filter fun m => P m p.1).card : ℝ≥0∞)
        = ∑' m : ℤ, Set.indicator {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1} 1 p := by
      intro p
      rw [tsum_eq_sum (s := Finset.Icc (m0 p) (m1 p)) (fun m hm => by
        rw [Set.indicator_of_notMem]; intro hmem; exact hm (Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩))]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      by_cases hPm : P m p.1
      · rw [ite_eq_left hPm, Set.indicator_of_mem (show p ∈ {r : UnifiedSpace H R |
            m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1} from ⟨h1, h2, hPm⟩)]
        simp
      · rw [ite_eq_right hPm, Set.indicator_of_notMem (show p ∉ {r : UnifiedSpace H R |
            m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1} from fun hc => hPm hc.2.2)]
        simp
    change ∫⁻ p, (((Finset.Icc (m0 p) (m1 p)).filter fun m => P m p.1).card : ℝ≥0∞)
      ∂unifiedMeasure ≤ _
    simp_rw [hcard_tsum]
    have hm_ind : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
        Set.indicator {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1}
          (1 : UnifiedSpace H R → ℝ≥0∞) p := fun m => by
      refine measurable_const.indicator ?_
      have hs1 : MeasurableSet {r : UnifiedSpace H R | m0 r ≤ m} :=
        measurableSet_le hm0_m measurable_const
      have hs2 : MeasurableSet {r : UnifiedSpace H R | m ≤ m1 r} :=
        measurableSet_le measurable_const hm1_m
      have hs3 : MeasurableSet {r : UnifiedSpace H R | P m r.1} := measurable_fst (hP_m m)
      exact hs1.inter (hs2.inter hs3)
    rw [lintegral_tsum fun m => (hm_ind m).aemeasurable]
    have hterm : ∀ m : ℤ, ∫⁻ p, Set.indicator {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1}
          1 p ∂unifiedMeasure
        ≤ unifiedMeasure {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r}
          * ENNReal.ofReal q := fun m => by
      have hset : {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1}
          = {θ : HyperSpace H R | PathSample.hostRegime (extractHyper θ) h s ≤ m
              ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L) ∧ P m θ} ×ˢ Set.univ := by
        ext p; simp [m0, m1]
      have h1 : ∫⁻ p, Set.indicator {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1} 1 p
            ∂unifiedMeasure
          = hyperMeasure {θ : HyperSpace H R | PathSample.hostRegime (extractHyper θ) h s ≤ m
              ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L) ∧ P m θ} := by
        have hms : MeasurableSet {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1} :=
          (measurableSet_le hm0_m measurable_const).inter
            ((measurableSet_le measurable_const hm1_m).inter (measurable_fst (hP_m m)))
        rw [lintegral_indicator_one hms, hset]
        unfold unifiedMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
      have h2 : unifiedMeasure {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r}
          = hyperMeasure {θ : HyperSpace H R | PathSample.hostRegime (extractHyper θ) h s ≤ m
              ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L)} := by
        have hset2 : {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r}
            = {θ : HyperSpace H R | PathSample.hostRegime (extractHyper θ) h s ≤ m
                ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L)} ×ˢ Set.univ := by
          ext p; simp [m0, m1]
        unfold unifiedMeasure; rw [hset2, Measure.prod_prod, measure_univ, mul_one]
      rw [h1, h2]
      set A := {θ : HyperSpace H R | PathSample.hostRegime (extractHyper θ) h s ≤ m
        ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L)}
      have hA_m : MeasurableSet A := by
        let ω₀ : DynSpace H R :=
          fun d => Classical.choice (Measure.nonempty_of_neZero (dynCoordLaw d))
        have hm0h : Measurable fun θ : HyperSpace H R =>
            PathSample.hostRegime (extractHyper θ) h s := by
          have := hm0_m.comp
            (measurable_id.prodMk (measurable_const : Measurable fun _ : HyperSpace H R => ω₀))
          exact this
        have hm1h : Measurable fun θ : HyperSpace H R =>
            PathSample.hostRegime (extractHyper θ) h (s + L) := by
          have := hm1_m.comp
            (measurable_id.prodMk (measurable_const : Measurable fun _ : HyperSpace H R => ω₀))
          exact this
        exact (measurableSet_le hm0h measurable_const).inter
          (measurableSet_le measurable_const hm1h)
      have hprod_eq : hyperMeasure (A ∩ {θ | P m θ})
          = hyperMeasure A * hyperMeasure {θ | P m θ} := by
        let fA : ℤ × ℤ → ℝ≥0∞ := fun ab => if ab.1 ≤ m ∧ m ≤ ab.2 then 1 else 0
        have hfA_m : Measurable fA :=
          Measurable.ite (by measurability) measurable_const measurable_const
        have hind_ind : IndepFun (fA ∘ fun θ : HyperSpace H R =>
              (PathSample.hostRegime (extractHyper θ) h s,
                PathSample.hostRegime (extractHyper θ) h (s + L)))
            (id ∘ fun θ : HyperSpace H R =>
              Set.indicator {θ' | P m θ'} (1 : HyperSpace H R → ℝ≥0∞) θ) hyperMeasure :=
          (hP_indep m s L).comp hfA_m measurable_id
        have hprod_int := lintegral_mul_of_indepFun
          (Measurable.ite hA_m measurable_const measurable_const)
          (measurable_const.indicator (hP_m m)) hind_ind
        have hlhs : ∫⁻ θ, (if PathSample.hostRegime (extractHyper θ) h s ≤ m
              ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L) then (1 : ℝ≥0∞) else 0)
            * Set.indicator {θ' | P m θ'} 1 θ ∂hyperMeasure
            = hyperMeasure (A ∩ {θ | P m θ}) := by
          rw [← lintegral_indicator_one (hA_m.inter (hP_m m))]
          refine lintegral_congr fun θ => ?_
          by_cases hA : PathSample.hostRegime (extractHyper θ) h s ≤ m
              ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L) <;> by_cases hP : P m θ
          · rw [ite_eq_left hA, Set.indicator_of_mem hP,
              Set.indicator_of_mem (show θ ∈ A ∩ {θ | P m θ} from ⟨hA, hP⟩)]; simp
          · rw [ite_eq_left hA, Set.indicator_of_notMem hP,
              Set.indicator_of_notMem (show θ ∉ A ∩ {θ | P m θ} from fun c => hP c.2)]; simp
          · rw [ite_eq_right hA,
              Set.indicator_of_notMem (show θ ∉ A ∩ {θ | P m θ} from fun c => hA c.1)]; simp
          · rw [ite_eq_right hA,
              Set.indicator_of_notMem (show θ ∉ A ∩ {θ | P m θ} from fun c => hA c.1)]; simp
        have hrhs1 : ∫⁻ θ : HyperSpace H R, (if PathSample.hostRegime (extractHyper θ) h s ≤ m
              ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L) then (1 : ℝ≥0∞) else 0)
            ∂hyperMeasure = hyperMeasure A := by
          rw [← lintegral_indicator_one hA_m]
          refine lintegral_congr fun θ => ?_
          by_cases hA : PathSample.hostRegime (extractHyper θ) h s ≤ m
              ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L)
          · rw [ite_eq_left hA, Set.indicator_of_mem (show θ ∈ A from hA)]; simp
          · rw [ite_eq_right hA, Set.indicator_of_notMem (show θ ∉ A from hA)]
        have hprod_int' : ∫⁻ θ : HyperSpace H R, (if PathSample.hostRegime (extractHyper θ) h s ≤ m
              ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L) then (1 : ℝ≥0∞) else 0)
            * Set.indicator {θ' | P m θ'} (1 : HyperSpace H R → ℝ≥0∞) θ ∂hyperMeasure
            = (∫⁻ θ : HyperSpace H R, (if PathSample.hostRegime (extractHyper θ) h s ≤ m
                ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L) then (1 : ℝ≥0∞) else 0)
                ∂hyperMeasure)
              * ∫⁻ θ : HyperSpace H R,
                  Set.indicator {θ' | P m θ'} (1 : HyperSpace H R → ℝ≥0∞) θ ∂hyperMeasure :=
          hprod_int
        rw [hlhs, hrhs1, lintegral_indicator_one (hP_m m)] at hprod_int'
        exact hprod_int'
      have hinter_eq : {θ : HyperSpace H R | PathSample.hostRegime (extractHyper θ) h s ≤ m
            ∧ m ≤ PathSample.hostRegime (extractHyper θ) h (s + L) ∧ P m θ}
          = A ∩ {θ | P m θ} := by ext θ; simp [A, and_assoc]
      rw [hinter_eq, hprod_eq]
      exact mul_le_mul_of_nonneg_left (hP_prob m) zero_le
    have hsum_Icc : ∑' m : ℤ, unifiedMeasure {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r}
        = ∫⁻ p : UnifiedSpace H R, (((Finset.Icc (m0 p) (m1 p)).card : ℕ) : ℝ≥0∞)
            ∂unifiedMeasure := by
      have hts : ∀ p : UnifiedSpace H R, (((Finset.Icc (m0 p) (m1 p)).card : ℕ) : ℝ≥0∞)
          = ∑' m : ℤ, Set.indicator {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r} 1 p := fun p => by
        rw [tsum_eq_sum (s := Finset.Icc (m0 p) (m1 p)) (fun m hm => by
          rw [Set.indicator_of_notMem]; intro hmem; exact hm (Finset.mem_Icc.mpr hmem))]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Set.indicator_of_mem (show p ∈ {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r}
          from Finset.mem_Icc.mp hm), Pi.one_apply, Nat.cast_one]
      have hms_r : ∀ m : ℤ, MeasurableSet {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r} := fun m =>
        (measurableSet_le hm0_m measurable_const).inter (measurableSet_le measurable_const hm1_m)
      simp_rw [hts]
      rw [lintegral_tsum (f := fun m => Set.indicator {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r}
        (1 : UnifiedSpace H R → ℝ≥0∞)) fun m => (measurable_const.indicator (hms_r m)).aemeasurable]
      refine tsum_congr fun m => ?_
      rw [lintegral_indicator_one (hms_r m)]
    have hcard_le : ∫⁻ p : UnifiedSpace H R, (((Finset.Icc (m0 p) (m1 p)).card : ℕ) : ℝ≥0∞)
          ∂unifiedMeasure
        ≤ ENNReal.ofReal (1 + fpHostSwRateMean * L) := by
      have hpt_c : ∀ p : UnifiedSpace H R, (((Finset.Icc (m0 p) (m1 p)).card : ℕ) : ℝ≥0∞)
          = ENNReal.ofReal 1 + (((m1 p - m0 p).toNat : ℕ) : ℝ≥0∞) := fun p => by
        have hle_m : m0 p ≤ m1 p := by
          unfold m0 m1 PathSample.hostRegime regimeIdx extractHyper extractHyperCoord; dsimp only
          exact Int.floor_mono (pausedPath_monotone _
            (mul_le_mul_of_nonneg_left (by linarith) (PathSample.logNorm_pos _ _ _).le))
        have hc : (Finset.Icc (m0 p) (m1 p)).card = (m1 p - m0 p).toNat + 1 := by
          rw [Int.card_Icc]; omega
        rw [hc, Nat.cast_add, Nat.cast_one, add_comm, ENNReal.ofReal_one]
      simp_rw [hpt_c]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      have hsw := unified_hostSw_count_lintegral_eq (H := H) (R := R) h (s := s) (t := s + L)
        (by linarith)
      rw [add_sub_cancel_left] at hsw
      refine le_of_eq ?_
      calc ENNReal.ofReal 1 + ∫⁻ p, (((m1 p - m0 p).toNat : ℕ) : ℝ≥0∞) ∂unifiedMeasure
          = ENNReal.ofReal 1 + ENNReal.ofReal (fpHostSwRateMean * L) := by
              change ENNReal.ofReal 1 + ∫⁻ p, (((PathSample.hostRegime (extractHyper p.1) h (s + L)
                - PathSample.hostRegime (extractHyper p.1) h s).toNat : ℕ) : ℝ≥0∞) ∂unifiedMeasure
                = _
              rw [hsw]
        _ = ENNReal.ofReal (1 + fpHostSwRateMean * L) :=
            (ENNReal.ofReal_add zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hL)).symm
    calc ∑' m : ℤ, ∫⁻ p, Set.indicator {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1} 1 p
            ∂unifiedMeasure
        ≤ ∑' m : ℤ, unifiedMeasure {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r}
            * ENNReal.ofReal q :=
            tsum_le_tsum hterm
      _ = (∑' m : ℤ, unifiedMeasure {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r})
            * ENNReal.ofReal q :=
            ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal (1 + fpHostSwRateMean * L) * ENNReal.ofReal q := by
            rw [hsum_Icc]; gcongr
      _ = ENNReal.ofReal (q * (1 + fpHostSwRateMean * L)) := by
            rw [← ENNReal.ofReal_mul (by linarith [mul_nonneg fpHostSwRateMean_nonneg hL]),
              mul_comm]
  have hmono_p : ∀ p : UnifiedSpace H R,
      (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
          (PathSample.hostRegime (extractHyper p.1) h (t₁ p))).filter fun m => P m p.1).card : ℝ≥0∞)
      ≤ (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
          (PathSample.hostRegime (extractHyper p.1) h (t₀ p + L))).filter fun m =>
        P m p.1).card : ℝ≥0∞) := fun p => by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.Icc_subset_Icc_right (by
      unfold PathSample.hostRegime regimeIdx extractHyper extractHyperCoord; dsimp only
      exact Int.floor_mono (pausedPath_monotone _
        (mul_le_mul_of_nonneg_left (by linarith [ht_span p]) (PathSample.logNorm_pos _ _ _).le)))))
  refine (lintegral_mono hmono_p).trans ?_
  exact lintegral_unified_split_frozen_le isClockDevHyperCoord isClockDevDynCoord
    (τ := t₀)
    (F := fun p s => (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
        (PathSample.hostRegime (extractHyper p.1) h (s + L))).filter fun m => P m p.1).card : ℝ≥0∞))
    ht₀_cd
    (fun p₁ p₂ s hH _ => by
      have hsw : p₁.1 (.swHostCells h) = p₂.1 (.swHostCells h) :=
        hH (.swHostCells h) (by simp [isClockDevHyperCoord])
      have hrt : p₁.1 (.swHostRateG h) = p₂.1 (.swHostRateG h) :=
        hH (.swHostRateG h) (by simp [isClockDevHyperCoord])
      have hr : ∀ t', PathSample.hostRegime (extractHyper p₁.1) h t'
          = PathSample.hostRegime (extractHyper p₂.1) h t' := fun t' => by
        unfold PathSample.hostRegime PathSample.hostSwRate regimeIdx extractHyper extractHyperCoord
        dsimp only; rw [hsw, hrt]
      rw [hr s, hr (s + L)]
      congr 2; ext m; simp only [Finset.mem_filter, and_congr_right_iff]
      intro _; exact hP_cd m p₁.1 p₂.1 hH)
    hdet

/-- Helper: independence of `(hostRegime h s, hostRegime h (s + L))` from a measurable indicator
depending only on `T : Set (HyperCoord H R)` disjoint from `{swHostCells h, swHostRateG h}`. -/
private theorem indepFun_hostRegime_pair_of_disjoint (h : H) (s L : Time)
    {T : Set (HyperCoord H R)}
    (hdisj : Disjoint ({.swHostCells h, .swHostRateG h} : Set (HyperCoord H R)) T)
    {P : HyperSpace H R → Prop} (hP_m : MeasurableSet {θ | P θ})
    (hP_T : ∀ θ₁ θ₂, (∀ c ∈ T, θ₁ c = θ₂ c) → (P θ₁ ↔ P θ₂)) :
    IndepFun (fun θ : HyperSpace H R =>
        (PathSample.hostRegime (extractHyper θ) h s,
          PathSample.hostRegime (extractHyper θ) h (s + L)))
      (fun θ : HyperSpace H R => Set.indicator {θ' | P θ'} (1 : HyperSpace H R → ℝ≥0∞) θ)
      hyperMeasure := by
  classical
  let θ₀ : HyperSpace H R :=
    fun c => Classical.choice (Measure.nonempty_of_neZero (hyperCoordLaw c))
  let g' : ((c : T) → c.1.Val) → ℝ≥0∞ := fun v =>
    Set.indicator {θ' | P θ'} 1 (fun c => if hc : c ∈ T then v ⟨c, hc⟩ else θ₀ c)
  have hg'_eq : ∀ θ : HyperSpace H R, g' (fun c : T => θ c.1)
      = Set.indicator {θ' | P θ'} (1 : HyperSpace H R → ℝ≥0∞) θ := fun θ => by
    dsimp only [g']
    have hiff : P (fun c => if hc : c ∈ T then θ c else θ₀ c) ↔ P θ :=
      hP_T _ _ fun c hc => dite_eq_left hc
    by_cases hP : P θ
    · rw [Set.indicator_of_mem (hiff.mpr hP), Set.indicator_of_mem hP]; rfl
    · rw [Set.indicator_of_notMem (fun hc => hP (hiff.mp hc)), Set.indicator_of_notMem hP]
  have hg'_m : Measurable g' := by
    have hemb : Measurable (fun (v : (c : T) → c.1.Val) (c : HyperCoord H R) =>
        if hc : c ∈ T then v ⟨c, hc⟩ else θ₀ c) := by
      refine Measurable.of_eval fun c => ?_
      by_cases hc : c ∈ T
      · have heq : (fun v : (c : T) → c.1.Val => if hc' : c ∈ T then v ⟨c, hc'⟩ else θ₀ c)
            = fun v => v ⟨c, hc⟩ := funext fun _ => dite_eq_left hc
        rw [heq]; exact measurable_pi_apply (⟨c, hc⟩ : T)
      · have heq : (fun v : (c : T) → c.1.Val => if hc' : c ∈ T then v ⟨c, hc'⟩ else θ₀ c)
            = fun _ => θ₀ c := funext fun _ => dite_eq_right hc
        rw [heq]; exact measurable_const
    exact (measurable_const.indicator hP_m).comp hemb
  exact indepFun_hyper_of_disjoint (S := {.swHostCells h, .swHostRateG h}) (T := T) hdisj
    (f' := fun u =>
      (regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
        (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) s,
       regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
        (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) (s + L)))
    (g' := g') (fun _ => rfl) (fun θ => (hg'_eq θ).symm)
    (by
      have hr : ∀ t', Measurable fun u : (c : ({.swHostCells h, .swHostRateG h} :
          Set (HyperCoord H R))) → c.1.Val =>
          regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
            (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) t' :=
        fun t' => by
          unfold regimeIdx PathSample.logNorm
          have hc : Measurable fun u : (c : ({HyperCoord.swHostCells h, .swHostRateG h} :
              Set (HyperCoord H R))) → c.1.Val => (u ⟨.swHostCells h, Or.inl rfl⟩ : Cells) :=
            measurable_pi_apply _
          have hr' : Measurable fun u : (c : ({HyperCoord.swHostCells h, .swHostRateG h} :
              Set (HyperCoord H R))) → c.1.Val => (u ⟨.swHostRateG h, Or.inr rfl⟩ : ℝ) :=
            measurable_pi_apply _
          exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
            (hc.prodMk ((Real.continuous_exp.measurable.comp
              (measurable_const.add (measurable_const.mul hr'))).mul_const t')))
      exact (hr s).prodMk (hr (s + L)))
    hg'_m

/-- Pointwise bad-host-regime predicate failing any of the 4 regime-switched bounds in
`DevTightRegGood`. -/
def DevTightRegBad (dep : Deployment H R) (x : Option (Fin R)) (ap : DevTightParams)
    (m : ℤ) (θ : HyperSpace H R) : Prop :=
  let h := PathSample.devHost dep x
  ¬ ((1 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devRegimeParam x 0 m)
        ≤ ap.z_cb * Real.sqrt (41 / 100)
    ∧ θ (.devRegimeParam x 2 m) ≤ ap.z_r
    ∧ (2 / 5) * θ (.xiHostOs h) + (3 / 10) * θ (.devRegimeParam x 4 m) ≤ (1 / 2) * ap.z_o
    ∧ (3 / 5) * θ (.xiHostOs h) + (2 / 5) * θ (.devRegimeParam x 6 m)
        ≤ ap.z_p * Real.sqrt (13 / 25))

/-- Measurability of `{θ | DevTightRegBad dep x ap m θ}`. -/
theorem measurableSet_devTightRegBad (dep : Deployment H R) (x : Option (Fin R))
    (ap : DevTightParams) (m : ℤ) :
    MeasurableSet {θ : HyperSpace H R | DevTightRegBad dep x ap m θ} := by
  set h := PathSample.devHost dep x
  have hm_os : Measurable fun θ : HyperSpace H R => θ (.xiHostOs h) :=
    measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)
  have h1 : MeasurableSet {θ : HyperSpace H R | (1 / 2) * θ (.xiHostOs h)
      + (2 / 5) * θ (.devRegimeParam x 0 m) ≤ ap.z_cb * Real.sqrt (41 / 100)} :=
    measurableSet_le ((measurable_const.mul hm_os).add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)))) measurable_const
  have h2 : MeasurableSet {θ : HyperSpace H R | θ (.devRegimeParam x 2 m) ≤ ap.z_r} :=
    measurableSet_le (measurable_pi_apply (HyperCoord.devRegimeParam x 2 m : HyperCoord H R))
      measurable_const
  have h3 : MeasurableSet {θ : HyperSpace H R | (2 / 5) * θ (.xiHostOs h)
      + (3 / 10) * θ (.devRegimeParam x 4 m) ≤ (1 / 2) * ap.z_o} :=
    measurableSet_le ((measurable_const.mul hm_os).add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.devRegimeParam x 4 m : HyperCoord H R)))) measurable_const
  have h4 : MeasurableSet {θ : HyperSpace H R | (3 / 5) * θ (.xiHostOs h)
      + (2 / 5) * θ (.devRegimeParam x 6 m) ≤ ap.z_p * Real.sqrt (13 / 25)} :=
    measurableSet_le ((measurable_const.mul hm_os).add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.devRegimeParam x 6 m : HyperCoord H R)))) measurable_const
  exact (h1.inter (h2.inter (h3.inter h4))).compl

open Classical in
/-- **Combined 4-scale bad-host-regime count (`unified_devTightReg_bad_count_le`):**
expected number of regimes `m ∈ [hostRegime h (t₀ p), hostRegime h (t₁ p)]` failing any of the 4
regime-switched bounds in `DevTightRegGood` is at most
`(tightGaussTail z_cb + tightGaussTail z_r + tightGaussTail z_o + tightGaussTail z_p)
  * (1 + fpHostSwRateMean * L)`. -/
theorem unified_devTightReg_bad_count_le (dep : Deployment H R) (x : Option (Fin R))
    {ap : DevTightParams} {win : ℕ} {D : ℝ} (hv : DevTightValid ap win D)
    {t₀ t₁ : UnifiedSpace H R → Time} {L : ℝ} (hL : 0 ≤ L)
    (ht_le : ∀ p, t₀ p ≤ t₁ p) (ht_span : ∀ p, t₁ p - t₀ p ≤ L)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂) :
    let h := PathSample.devHost dep x
    let regSum := tightGaussTail ap.z_cb + tightGaussTail ap.z_r
      + tightGaussTail ap.z_o + tightGaussTail ap.z_p
    ∫⁻ p : UnifiedSpace H R,
        (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
            (PathSample.hostRegime (extractHyper p.1) h (t₁ p))).filter fun m =>
          DevTightRegBad dep x ap m p.1).card : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (regSum * (1 + fpHostSwRateMean * L)) := by
  intro h regSum
  let P1 : ℤ → HyperSpace H R → Prop := fun m θ =>
    ap.z_cb * Real.sqrt (41 / 100) < (1 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devRegimeParam x 0 m)
  let P2 : ℤ → HyperSpace H R → Prop := fun m θ => ap.z_r < θ (.devRegimeParam x 2 m)
  let P3 : ℤ → HyperSpace H R → Prop := fun m θ =>
    (1 / 2) * ap.z_o < (2 / 5) * θ (.xiHostOs h) + (3 / 10) * θ (.devRegimeParam x 4 m)
  let P4 : ℤ → HyperSpace H R → Prop := fun m θ =>
    ap.z_p * Real.sqrt (13 / 25) < (3 / 5) * θ (.xiHostOs h) + (2 / 5) * θ (.devRegimeParam x 6 m)
  have hP_m := measurableSet_devTightRegBad dep x ap
  have hP_prob : ∀ m, hyperMeasure {θ : HyperSpace H R | DevTightRegBad dep x ap m θ}
      ≤ ENNReal.ofReal regSum := fun m => by
    have hind_os : ∀ idx : Fin 8, IndepFun (fun θ : HyperSpace H R => θ (.xiHostOs h))
        (fun θ : HyperSpace H R => θ (.devRegimeParam x idx m)) hyperMeasure := fun idx =>
      indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.devRegimeParam x idx m})
        (Set.disjoint_singleton.mpr (by intro h'; cases h'))
        (f' := fun u => u ⟨.xiHostOs h, rfl⟩) (g' := fun v => v ⟨.devRegimeParam x idx m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
    have hp1 : hyperMeasure {θ | P1 m θ} ≤ ENNReal.ofReal (tightGaussTail ap.z_cb) := by
      have h1 := fp_prob_gaussian_linear_tight_gt (hasLaw_hyperCoord_fp (.xiHostOs h))
        (hasLaw_hyperCoord_fp (.devRegimeParam x 0 m)) (hind_os 0)
        (a := 1 / 2) (b := 2 / 5) (by norm_num) hv.z_cb_pos
      have hsq : (1 / 2 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2 = 41 / 100 := by norm_num
      rwa [hsq] at h1
    have hp2 : hyperMeasure {θ | P2 m θ} ≤ ENNReal.ofReal (tightGaussTail ap.z_r) :=
      fp_prob_gaussian_tight_gt (hasLaw_hyperCoord_fp (.devRegimeParam x 2 m)) hv.z_r_pos
    have hp3 : hyperMeasure {θ | P3 m θ} ≤ ENNReal.ofReal (tightGaussTail ap.z_o) := by
      have h1 := fp_prob_gaussian_linear_tight_gt (hasLaw_hyperCoord_fp (.xiHostOs h))
        (hasLaw_hyperCoord_fp (.devRegimeParam x 4 m)) (hind_os 4)
        (a := 2 / 5) (b := 3 / 10) (by norm_num) hv.z_o_pos
      have hsq : Real.sqrt ((2 / 5 : ℝ) ^ 2 + (3 / 10 : ℝ) ^ 2) = 1 / 2 := by
        rw [show (2 / 5 : ℝ) ^ 2 + (3 / 10 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsq, mul_comm] at h1; exact h1
    have hp4 : hyperMeasure {θ | P4 m θ} ≤ ENNReal.ofReal (tightGaussTail ap.z_p) := by
      have h1 := fp_prob_gaussian_linear_tight_gt (hasLaw_hyperCoord_fp (.xiHostOs h))
        (hasLaw_hyperCoord_fp (.devRegimeParam x 6 m)) (hind_os 6)
        (a := 3 / 5) (b := 2 / 5) (by norm_num) hv.z_p_pos
      have hsq : (3 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2 = 13 / 25 := by norm_num
      rwa [hsq] at h1
    have hcov : {θ : HyperSpace H R | DevTightRegBad dep x ap m θ}
        = {θ | P1 m θ} ∪ ({θ | P2 m θ} ∪ ({θ | P3 m θ} ∪ {θ | P4 m θ})) := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_union, DevTightRegBad, P1, P2, P3, P4, h,
        not_and_or, not_le]
    rw [hcov]
    have hnn1 := tightGaussTail_nonneg ap.z_cb
    have hnn2 := tightGaussTail_nonneg ap.z_r
    have hnn3 := tightGaussTail_nonneg ap.z_o
    have hnn4 := tightGaussTail_nonneg ap.z_p
    calc hyperMeasure ({θ | P1 m θ} ∪ ({θ | P2 m θ} ∪ ({θ | P3 m θ} ∪ {θ | P4 m θ})))
        ≤ hyperMeasure {θ | P1 m θ} + hyperMeasure {θ | P2 m θ}
          + hyperMeasure {θ | P3 m θ} + hyperMeasure {θ | P4 m θ} := by
            have h1 := measure_union_le (μ := hyperMeasure)
              {θ | P1 m θ} ({θ | P2 m θ} ∪ ({θ | P3 m θ} ∪ {θ | P4 m θ}))
            have h2 := measure_union_le (μ := hyperMeasure)
              {θ | P2 m θ} ({θ | P3 m θ} ∪ {θ | P4 m θ})
            have h3 := measure_union_le (μ := hyperMeasure)
              {θ | P3 m θ} {θ | P4 m θ}
            calc _ ≤ _ := h1
              _ ≤ hyperMeasure {θ | P1 m θ} + (hyperMeasure {θ | P2 m θ}
                  + (hyperMeasure {θ | P3 m θ} + hyperMeasure {θ | P4 m θ})) :=
                add_le_add le_rfl (h2.trans (add_le_add le_rfl h3))
              _ = _ := by ac_rfl
      _ ≤ ENNReal.ofReal (tightGaussTail ap.z_cb) + ENNReal.ofReal (tightGaussTail ap.z_r)
          + ENNReal.ofReal (tightGaussTail ap.z_o) + ENNReal.ofReal (tightGaussTail ap.z_p) :=
            add_le_add (add_le_add (add_le_add hp1 hp2) hp3) hp4
      _ = ENNReal.ofReal regSum := by
            dsimp only [regSum]
            rw [← ENNReal.ofReal_add hnn1 hnn2,
              ← ENNReal.ofReal_add (by linarith) hnn3,
              ← ENNReal.ofReal_add (by linarith) hnn4]
  have hreg_nn : 0 ≤ regSum := by
    dsimp only [regSum]
    linarith [tightGaussTail_nonneg ap.z_cb, tightGaussTail_nonneg ap.z_r,
      tightGaussTail_nonneg ap.z_o, tightGaussTail_nonneg ap.z_p]
  exact unified_hostRegime_badPred_lintegral_le h (DevTightRegBad dep x ap) hreg_nn hP_m
    (fun m s L' => indepFun_hostRegime_pair_of_disjoint h s L'
      (T := {.xiHostOs h, .devRegimeParam x 0 m, .devRegimeParam x 2 m,
        .devRegimeParam x 4 m, .devRegimeParam x 6 m})
      (Set.disjoint_left.mpr fun c hc1 hc2 => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
        rcases hc1 with rfl | rfl <;> rcases hc2 with h' | h' | h' | h' | h' <;> cases h')
      (hP_m m) (fun θ₁ θ₂ heq => by
        have h0 := heq (.xiHostOs h) (Or.inl rfl)
        have h1 := heq (.devRegimeParam x 0 m) (Or.inr (Or.inl rfl))
        have h2 := heq (.devRegimeParam x 2 m) (Or.inr (Or.inr (Or.inl rfl)))
        have h3 := heq (.devRegimeParam x 4 m) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        have h4 := heq (.devRegimeParam x 6 m) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        simp only [DevTightRegBad, h, h0, h1, h2, h3, h4]))
    (fun m θ₁ θ₂ heq => by
      have h0 := heq (.xiHostOs h) not_false
      have h1 := heq (.devRegimeParam x 0 m) not_false
      have h2 := heq (.devRegimeParam x 2 m) not_false
      have h3 := heq (.devRegimeParam x 4 m) not_false
      have h4 := heq (.devRegimeParam x 6 m) not_false
      simp only [DevTightRegBad, h, h0, h1, h2, h3, h4])
    hP_prob hL ht_le ht_span ht₀_cd

/-- **I.i.d. Bernoulli Chernoff bound for `BadOut` (`unified_devOut_chernoff_prob_le`):**
`P(θ_out ≤ #{j ∈ [a, a + W_ch) | devOutU x j < devOutProbCap z_o}) ≤ devOutChunkFailProb`. -/
theorem unified_devOut_chernoff_prob_le (x : Option (Fin R)) (a W_ch θ_out : ℕ)
    {z_o t_out : ℝ} (ht : 0 < t_out) :
    open Classical in
    unifiedMeasure {p : UnifiedSpace H R |
        θ_out ≤ ((Finset.Ico a (a + W_ch)).filter (DevTightBadOut x z_o p)).card}
      ≤ ENNReal.ofReal (devOutChunkFailProb z_o W_ch t_out θ_out) := by
  classical
  set q := devOutProbCap z_o
  have hq0 : 0 < q := devOutProbCap_pos z_o
  have hexp_ge1 : 1 ≤ Real.exp t_out := Real.one_le_exp ht.le
  have hmgf_pos : 0 < 1 + q * (Real.exp t_out - 1) := by nlinarith
  let g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (if u < q then t_out else 0))
  have hg_m : Measurable g := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const))
  have hind : iIndepFun (fun (j : ℕ) (ω : DynSpace H R) => g (ω (.devOutU x j))) dynMeasure := by
    have hinj : Function.Injective (fun j : ℕ => (DynCoord.devOutU x j : DynCoord H R)) :=
      fun _ _ h => by injection h
    exact ((iIndepFun_dynCoords_fp (H := H) (R := R)).precomp hinj).comp (fun _ => g)
      (fun _ => hg_m)
  have h1_int : ∀ j, ∫⁻ ω : DynSpace H R, g (ω (.devOutU x j)) ∂dynMeasure
      ≤ ENNReal.ofReal (1 + q * (Real.exp t_out - 1)) := fun j => by
    have hpt : ∀ ω : DynSpace H R, g (ω (.devOutU x j)) = ENNReal.ofReal 1
        + ENNReal.ofReal (Real.exp t_out - 1)
          * Set.indicator {ω' : DynSpace H R | ω' (.devOutU x j) < q} 1 ω := fun ω => by
      dsimp only [g]
      by_cases hlt : ω (.devOutU x j) < q
      · rw [ite_eq_left hlt, Set.indicator_of_mem
            (show ω ∈ {ω' : DynSpace H R | ω' (.devOutU x j) < q} from hlt)]
        simp only [Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_add zero_le_one (by linarith)]; congr 1; ring
      · rw [ite_eq_right hlt, Set.indicator_of_notMem
            (show ω ∉ {ω' : DynSpace H R | ω' (.devOutU x j) < q} from hlt)]
        simp
    simp_rw [hpt]
    have hms : MeasurableSet {ω' : DynSpace H R | ω' (.devOutU x j) < q} :=
      measurableSet_lt (measurable_pi_apply (DynCoord.devOutU x j : DynCoord H R)) measurable_const
    have hm1 : Measurable (Set.indicator {ω' : DynSpace H R | ω' (.devOutU x j) < q}
        (1 : DynSpace H R → ℝ≥0∞)) := measurable_const.indicator hms
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hm1, lintegral_indicator_one hms]
    have hlaw := hasLaw_dynCoord_fp (H := H) (R := R) (.devOutU x j)
    have hmeas_le : dynMeasure {ω' : DynSpace H R | ω' (.devOutU x j) < q} ≤ ENNReal.ofReal q := by
      have hpre : {ω' : DynSpace H R | ω' (.devOutU x j) < q}
          = (fun ω' : DynSpace H R => ω' (.devOutU x j)) ⁻¹' Set.Iio q := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
        hlaw.map_eq]
      exact unitUniform_Iio_le_fp q
    calc ENNReal.ofReal 1 + ENNReal.ofReal (Real.exp t_out - 1)
            * dynMeasure {ω' : DynSpace H R | ω' (.devOutU x j) < q}
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal (Real.exp t_out - 1) * ENNReal.ofReal q := by gcongr
      _ = ENNReal.ofReal (1 + q * (Real.exp t_out - 1)) := by
          rw [← ENNReal.ofReal_mul (by linarith), mul_comm (Real.exp t_out - 1),
            ← ENNReal.ofReal_add zero_le_one (by nlinarith)]
  have hprod_int : ∫⁻ ω : DynSpace H R, (∏ j ∈ Finset.Ico a (a + W_ch), g (ω (.devOutU x j)))
        ∂dynMeasure
      ≤ ENNReal.ofReal ((1 + q * (Real.exp t_out - 1)) ^ W_ch) := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.Ico a (a + W_ch))
      (fun (j : ℕ) (ω : DynSpace H R) => g (ω (.devOutU x j))) hind
      (fun j => hg_m.comp (measurable_pi_apply (DynCoord.devOutU x j : DynCoord H R)))]
    calc ∏ j ∈ Finset.Ico a (a + W_ch), ∫⁻ ω, g (ω (.devOutU x j)) ∂dynMeasure
        ≤ ∏ _j ∈ Finset.Ico a (a + W_ch), ENNReal.ofReal (1 + q * (Real.exp t_out - 1)) :=
          Finset.prod_le_prod fun j _ => h1_int j
      _ = ENNReal.ofReal (1 + q * (Real.exp t_out - 1)) ^ W_ch := by
          rw [Finset.prod_const, Nat.card_Ico, add_tsub_cancel_left]
      _ = ENNReal.ofReal ((1 + q * (Real.exp t_out - 1)) ^ W_ch) :=
          (ENNReal.ofReal_pow hmgf_pos.le W_ch).symm
  have hlift : unifiedMeasure {p : UnifiedSpace H R |
        θ_out ≤ ((Finset.Ico a (a + W_ch)).filter (DevTightBadOut x z_o p)).card}
      = dynMeasure {ω : DynSpace H R |
        θ_out ≤ ((Finset.Ico a (a + W_ch)).filter fun j => ω (.devOutU x j) < q).card} := by
    have hset : {p : UnifiedSpace H R |
          θ_out ≤ ((Finset.Ico a (a + W_ch)).filter (DevTightBadOut x z_o p)).card}
        = Set.univ ×ˢ {ω : DynSpace H R |
          θ_out ≤ ((Finset.Ico a (a + W_ch)).filter fun j => ω (.devOutU x j) < q).card} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
        DevTightBadOut, q]; rfl
    unfold unifiedMeasure; rw [hset, Measure.prod_prod, measure_univ, one_mul]
  rw [hlift]
  set c_thr := ENNReal.ofReal (Real.exp (t_out * (θ_out : ℝ)))
  have hc_pos : c_thr ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc_top : c_thr ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {ω : DynSpace H R |
        θ_out ≤ ((Finset.Ico a (a + W_ch)).filter fun j => ω (.devOutU x j) < q).card}
      ⊆ {ω : DynSpace H R |
          c_thr ≤ ∏ j ∈ Finset.Ico a (a + W_ch), g (ω (.devOutU x j))} := fun ω hω => by
    have hprod_eq : ∏ j ∈ Finset.Ico a (a + W_ch), g (ω (.devOutU x j))
        = ENNReal.ofReal (Real.exp (t_out *
            (((Finset.Ico a (a + W_ch)).filter fun j => ω (.devOutU x j) < q).card : ℝ))) := by
      dsimp only [g]
      rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum]
      congr 2
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : ω (.devOutU x j) < q
      · simp only [hlt, ↓reduceIte, Nat.cast_one, mul_one]
      · simp only [hlt, ↓reduceIte, Nat.cast_zero, mul_zero]
    change c_thr ≤ ∏ j ∈ Finset.Ico a (a + W_ch), g (ω (.devOutU x j))
    rw [hprod_eq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hω) ht.le))
  have hprod_m : Measurable fun ω : DynSpace H R =>
      ∏ j ∈ Finset.Ico a (a + W_ch), g (ω (.devOutU x j)) :=
    Finset.measurable_prod (Finset.Ico a (a + W_ch)) fun j _ =>
      hg_m.comp (measurable_pi_apply (DynCoord.devOutU x j : DynCoord H R))
  have hmk := mul_meas_ge_le_lintegral₀
    (μ := (dynMeasure : Measure (DynSpace H R))) hprod_m.aemeasurable c_thr
  have hle : dynMeasure {ω : DynSpace H R |
        c_thr ≤ ∏ j ∈ Finset.Ico a (a + W_ch), g (ω (.devOutU x j))}
      ≤ ENNReal.ofReal ((1 + q * (Real.exp t_out - 1)) ^ W_ch) / c_thr := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl hc_top), mul_comm]
    exact hmk.trans hprod_int
  refine (measure_mono hsub).trans (hle.trans_eq ?_)
  dsimp only [c_thr, devOutChunkFailProb]
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  congr 1
  rw [Real.exp_sub]; congr 1
  rw [mul_comm (W_ch : ℝ), Real.exp_mul, Real.exp_log hmgf_pos, Real.rpow_natCast]

/-- **Single-block `devReportGP` Gaussian exceedance (`unified_devReportGP_gt_prob_le`):**
for any measurable `t0` independent of `devReportGP x` and any `z_g > 0`,
`unifiedMeasure {p | DevTightBadGp x t0 z_g p j} ≤ ENNReal.ofReal (2 * tightGaussTail z_g)`. -/
theorem unified_devReportGP_gt_prob_le (x : Option (Fin R))
    {t0 : UnifiedSpace H R → ℕ → Time} (j : ℕ) {z_g : ℝ} (hz : 0 < z_g)
    (ht0_m : Measurable fun p => t0 p j)
    (ht0_noGP : ∀ θ ω₁ ω₂, (∀ d ≠ .devReportGP x, ω₁ d = ω₂ d) → t0 (θ, ω₁) j = t0 (θ, ω₂) j) :
    unifiedMeasure {p : UnifiedSpace H R | DevTightBadGp x t0 z_g p j}
      ≤ ENNReal.ofReal (2 * tightGaussTail z_g) := by
  let U : UnifiedSpace H R → ℝ := fun p =>
    t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x))
  have hU_m : Measurable U := by
    unfold U PathSample.logNorm
    have h1 : Measurable fun p : UnifiedSpace H R => p.1 (.devReportTimeG x) :=
      (measurable_pi_apply (HyperCoord.devReportTimeG x : HyperCoord H R)).comp measurable_fst
    fun_prop
  have hmGP : Measurable fun p : UnifiedSpace H R => p.2 (.devReportGP x) :=
    (measurable_pi_apply (DynCoord.devReportGP x : DynCoord H R)).comp measurable_snd
  have hindGP : IndepFun U (fun p : UnifiedSpace H R => p.2 (.devReportGP x)) unifiedMeasure :=
    indepFun_unified_dynCoord (.devReportGP x) ⟨fun _ => 0⟩ hU_m fun θ ω₁ ω₂ hne' => by
      dsimp only [U]; rw [ht0_noGP θ ω₁ ω₂ hne']
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hU_m.aemeasurable hmGP.aemeasurable).mp hindGP
  rw [(hasLaw_unified_dynCoord (.devReportGP x)).map_eq] at hmap
  let S : Set (ℝ × (ℝ≥0 → ℝ)) := {q | z_g < |stationaryPath 1 1 q.2 q.1|}
  have hS_m : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_stationaryPath_uncurry 1 1).comp (measurable_snd.prodMk measurable_fst)).abs
  have hpre : {p : UnifiedSpace H R | DevTightBadGp x t0 z_g p j}
      = (fun p => (U p, p.2 (.devReportGP x))) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply (hU_m.prodMk hmGP) hS_m, hmap]
  have : IsProbabilityMeasure (unifiedMeasure.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_m.aemeasurable).mpr inferInstance
  change ((unifiedMeasure.map U).prod (stationaryLaw 1 1)) S ≤ _
  rw [Measure.prod_apply hS_m]
  have hslice : ∀ u : ℝ, stationaryLaw 1 1 (Prod.mk u ⁻¹' S)
      ≤ ENNReal.ofReal (2 * tightGaussTail z_g) := fun u => by
    have hG := (isGaussianProcess_stationaryPath 1 zero_lt_one).hasGaussianLaw_eval u
    have hL2 : MemLp (fun y => stationaryPath 1 1 y u) 2 (stationaryLaw 1 1) := hG.memLp_two
    have hvar : Var[fun y => stationaryPath 1 1 y u; stationaryLaw 1 1] = 1 := by
      have h1 := covariance_stationaryPath 1 zero_lt_one u u
      rw [covariance_self hL2.aemeasurable] at h1; simp at h1; exact h1
    have hlaw_pos : HasLaw (fun y => stationaryPath 1 1 y u) (gaussianReal 0 1)
        (stationaryLaw 1 1) := by
      refine ⟨(measurable_stationaryPath_apply 1 1 u).aemeasurable, ?_⟩
      rw [hG.map_eq_gaussianReal, integral_stationaryPath 1 zero_lt_one u, hvar, Real.toNNReal_one]
    have hcov : Prod.mk u ⁻¹' S
        = {y : ℝ≥0 → ℝ | z_g < stationaryPath 1 1 y u}
          ∪ {y : ℝ≥0 → ℝ | z_g < -stationaryPath 1 1 y u} := by
      ext y; simp [S, lt_abs]
    rw [hcov]
    have hlaw_neg : HasLaw (fun y => -stationaryPath 1 1 y u) (gaussianReal 0 1)
        (stationaryLaw 1 1) := by
      refine ⟨hlaw_pos.aemeasurable.neg, ?_⟩
      have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
      rw [mul_zero] at h1
      have hv1 : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = 1 := by
        apply NNReal.eq; norm_num
      rw [hv1] at h1
      have hc : (fun y : ℝ≥0 → ℝ => -stationaryPath 1 1 y u)
          = (fun z : ℝ => (-1 : ℝ) * z) ∘ (fun y => stationaryPath 1 1 y u) := by
        funext y; simp only [Function.comp_apply, neg_mul, one_mul]
      rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (-1 : ℝ)).aemeasurable
        hlaw_pos.aemeasurable, hlaw_pos.map_eq, h1]
    calc stationaryLaw 1 1
            ({y | z_g < stationaryPath 1 1 y u} ∪ {y | z_g < -stationaryPath 1 1 y u})
        ≤ stationaryLaw 1 1 {y | z_g < stationaryPath 1 1 y u}
          + stationaryLaw 1 1 {y | z_g < -stationaryPath 1 1 y u} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (tightGaussTail z_g) + ENNReal.ofReal (tightGaussTail z_g) :=
          add_le_add (fp_prob_gaussian_tight_gt hlaw_pos hz) (fp_prob_gaussian_tight_gt hlaw_neg hz)
      _ = ENNReal.ofReal (2 * tightGaussTail z_g) := by
          rw [← ENNReal.ofReal_add (tightGaussTail_nonneg _) (tightGaussTail_nonneg _), two_mul]
  calc ∫⁻ u, stationaryLaw 1 1 (Prod.mk u ⁻¹' S) ∂(unifiedMeasure.map U)
      ≤ ∫⁻ _u, ENNReal.ofReal (2 * tightGaussTail z_g) ∂(unifiedMeasure.map U) :=
          lintegral_mono hslice
    _ = ENNReal.ofReal (2 * tightGaussTail z_g) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Helper: for any monotone `f : ℝ → ℤ` and `a ≤ b`, the Lebesgue measure of
`{u ∈ [a, b] | f u = m}` equals `b_m - a_m` where `a_m, b_m` are countable rational infima. -/
private theorem monotone_int_level_integral_eq_sub {f : ℝ → ℤ} (hf : Monotone f) (m : ℤ)
    {a b : ℝ} (hab : a ≤ b) :
    open Classical in
    let Q := {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}
    let infAt : ℤ → ℝ := fun k =>
      if _hQ : Nonempty Q then ⨅ q : Q, (if k ≤ f (q : ℝ) then (q : ℝ) else b) else a
    (∫ u in a..b, if f u = m then (1 : ℝ) else 0) = infAt (m + 1) - infAt m := by
  classical
  intro Q infAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same]
    dsimp only [infAt]
    by_cases hQ : Nonempty Q
    · rw [dite_eq_left hQ, dite_eq_left hQ]
      have hval : ∀ k : ℤ, (⨅ q : Q, if k ≤ f (q : ℝ) then (q : ℝ) else a) = a := fun k => by
        have hconst : (fun q : Q => if k ≤ f (q : ℝ) then (q : ℝ) else a) = fun _ => a := by
          funext q; have hqa : (q : ℝ) = a := le_antisymm q.2.2 q.2.1; rw [hqa, ite_self]
        rw [hconst, ciInf_const]
      rw [hval (m + 1), hval m, sub_self]
    · rw [dite_eq_right hQ, dite_eq_right hQ, sub_self]
  · obtain ⟨q₀, hq₀a, hq₀b⟩ := exists_rat_btwn hlt
    have hne : Nonempty Q := ⟨⟨q₀, hq₀a.le, hq₀b.le⟩⟩
    have hbdd : ∀ k, BddBelow (Set.range fun q : Q => if k ≤ f (q : ℝ) then (q : ℝ) else b) :=
      fun k =>
      ⟨a, by rintro _ ⟨q, rfl⟩; dsimp only; split_ifs; exacts [q.2.1, hab]⟩
    have hmem_Icc : ∀ k, a ≤ infAt k ∧ infAt k ≤ b := fun k => by
      dsimp only [infAt]; rw [dite_eq_left hne]
      constructor
      · refine le_ciInf fun q => ?_
        split_ifs; exacts [q.2.1, hab]
      · refine (ciInf_le (hbdd k) ⟨q₀, hq₀a.le, hq₀b.le⟩).trans ?_
        split_ifs; exacts [hq₀b.le, le_rfl]
    have hlt_imp : ∀ {k : ℤ} {u : ℝ}, a ≤ u → u < infAt k → f u < k := fun {k u} hau hult => by
      by_contra hge; push Not at hge
      have hlt' : u < infAt k := hult
      obtain ⟨q, huq, hqinf⟩ := exists_rat_btwn hlt'
      have hqb : (q : ℝ) ≤ b := hqinf.le.trans (hmem_Icc k).2
      have hfq : k ≤ f (q : ℝ) := hge.trans (hf huq.le)
      have hle_q : infAt k ≤ (q : ℝ) := by
        dsimp only [infAt]; rw [dite_eq_left hne]
        calc _ ≤ (if k ≤ f (q : ℝ) then (q : ℝ) else b) :=
              ciInf_le (hbdd k) ⟨q, hau.trans huq.le, hqb⟩
          _ = (q : ℝ) := ite_eq_left hfq
      linarith
    have hgt_imp : ∀ {k : ℤ} {u : ℝ}, infAt k < u → u ≤ b → k ≤ f u := fun {k u} hgt hub => by
      have hinf_lt : (⨅ q : Q, if k ≤ f (q : ℝ) then (q : ℝ) else b) < u := by
        dsimp only [infAt] at hgt; rwa [dite_eq_left hne] at hgt
      obtain ⟨q, hqu⟩ := exists_lt_of_ciInf_lt hinf_lt
      by_cases hfq : k ≤ f (q : ℝ)
      · rw [ite_eq_left hfq] at hqu; exact hfq.trans (hf hqu.le)
      · rw [ite_eq_right hfq] at hqu; linarith
    have hle_ab : infAt m ≤ infAt (m + 1) := by
      dsimp only [infAt]; rw [dite_eq_left hne, dite_eq_left hne]
      refine ciInf_mono (hbdd m) fun q => ?_
      by_cases h1 : m + 1 ≤ f (q : ℝ)
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : m ≤ f (q : ℝ)
        · rw [ite_eq_left h2]; exact q.2.2
        · rw [ite_eq_right h2]
    have hae : ∀ᵐ u ∂volume, u ∈ Set.Ioc a b →
        (if f u = m then (1 : ℝ) else 0)
          = (Set.Ioc (infAt m) (infAt (m + 1))).indicator (fun _ => (1 : ℝ)) u := by
      have hnull : volume ({infAt m, infAt (m + 1)} : Set ℝ) = 0 := by
        have hpair : ({infAt m, infAt (m + 1)} : Set ℝ) = {infAt m} ∪ {infAt (m + 1)} := rfl
        rw [hpair, measure_union_null_iff]
        exact ⟨Real.volume_singleton, Real.volume_singleton⟩
      have hae_ne : ∀ᵐ u ∂volume, u ≠ infAt m ∧ u ≠ infAt (m + 1) := by
        rw [ae_iff]
        refine measure_mono_null (fun u hu => ?_) hnull
        simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hu
        exact hu
      filter_upwards [hae_ne] with u ⟨hne1, hne2⟩ ⟨hua, hub⟩
      rcases lt_or_gt_of_ne hne1 with h1 | h1
      · have hltm : f u < m := hlt_imp hua.le h1
        rw [ite_eq_right (ne_of_lt hltm),
          Set.indicator_of_notMem (show u ∉ Set.Ioc (infAt m) (infAt (m + 1)) from
            fun hc => not_lt_of_ge hc.1.le h1)]
      · rcases lt_or_gt_of_ne hne2 with h2 | h2
        · have hge : m ≤ f u := hgt_imp h1 hub
          have hlt1 : f u < m + 1 := hlt_imp hua.le h2
          rw [ite_eq_left (by omega),
            Set.indicator_of_mem (show u ∈ Set.Ioc (infAt m) (infAt (m + 1)) from ⟨h1, h2.le⟩)]
        · have hge1 : m + 1 ≤ f u := hgt_imp h2 hub
          rw [ite_eq_right (by omega),
            Set.indicator_of_notMem (show u ∉ Set.Ioc (infAt m) (infAt (m + 1)) from
              fun hc => not_lt_of_ge hc.2 h2)]
    rw [intervalIntegral.integral_of_le hab,
      MeasureTheory.setIntegral_congr_ae measurableSet_Ioc hae,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc (hmem_Icc m).1 (hmem_Icc (m + 1)).2),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le hle_ab]

/-- Helper: measurability of the host-regime duration `∫ u in 0..t, 1[hostRegime θ h u = m]`. -/
private theorem measurable_hostRegime_duration (h : H) (m : ℤ) (t : Time) :
    Measurable fun θ : HyperSpace H R =>
      ∫ u in (0 : ℝ)..t, if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0 := by
  classical
  have hIcc : ∀ {a b : ℝ}, a ≤ b →
      Measurable fun θ : HyperSpace H R =>
        ∫ u in a..b, if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0 :=
    fun {a b} hab => by
    have hmono : ∀ θ : HyperSpace H R, Monotone (PathSample.hostRegime (extractHyper θ) h) :=
      fun θ _ _ hle => by
      unfold PathSample.hostRegime regimeIdx extractHyper extractHyperCoord; dsimp only
      exact Int.floor_mono (pausedPath_monotone _
        (mul_le_mul_of_nonneg_left hle (PathSample.logNorm_pos _ _ _).le))
    have heq : (fun θ : HyperSpace H R =>
        ∫ u in a..b, if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0)
      = fun θ =>
        let Q := {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}
        (if _hQ : Nonempty Q then
          ⨅ q : Q, (if m + 1 ≤ PathSample.hostRegime (extractHyper θ) h (q : ℝ) then (q : ℝ) else b)
          else a)
        - (if _hQ : Nonempty Q then
          ⨅ q : Q, (if m ≤ PathSample.hostRegime (extractHyper θ) h (q : ℝ) then (q : ℝ) else b)
          else a) := by
      funext θ; exact monotone_int_level_integral_eq_sub (hmono θ) m hab
    rw [heq]
    have hterm : ∀ k : ℤ, Measurable fun θ : HyperSpace H R =>
        if hQ : Nonempty {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b} then
          ⨅ q : {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b},
            (if k ≤ PathSample.hostRegime (extractHyper θ) h (q : ℝ) then (q : ℝ) else b)
        else a := fun k => by
      by_cases hQ : Nonempty {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}
      · have heq' : (fun θ : HyperSpace H R =>
            if hQ' : Nonempty {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b} then
              ⨅ q : {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b},
                (if k ≤ PathSample.hostRegime (extractHyper θ) h (q : ℝ) then (q : ℝ) else b)
            else a)
            = fun θ => ⨅ q : {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b},
                (if k ≤ PathSample.hostRegime (extractHyper θ) h (q : ℝ) then (q : ℝ) else b) :=
          funext fun _ => dite_eq_left hQ
        rw [heq']
        refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
        have hrm : Measurable fun θ : HyperSpace H R =>
            PathSample.hostRegime (extractHyper θ) h (q : ℝ) := by
          unfold PathSample.hostRegime PathSample.hostSwRate PathSample.logNorm regimeIdx
            extractHyper extractHyperCoord
          dsimp only
          have hc : Measurable fun θ : HyperSpace H R => (θ (.swHostCells h) : Cells) :=
            measurable_pi_apply (HyperCoord.swHostCells h : HyperCoord H R)
          have hr' : Measurable fun θ : HyperSpace H R => (θ (.swHostRateG h) : ℝ) :=
            measurable_pi_apply (HyperCoord.swHostRateG h : HyperCoord H R)
          exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
            (hc.prodMk ((Real.continuous_exp.measurable.comp
              (measurable_const.add (measurable_const.mul hr'))).mul_const (q : ℝ))))
        exact measurableSet_le measurable_const hrm
      · have heq' : (fun θ : HyperSpace H R =>
            if hQ' : Nonempty {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b} then
              ⨅ q : {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b},
                (if k ≤ PathSample.hostRegime (extractHyper θ) h (q : ℝ) then (q : ℝ) else b)
            else a)
            = fun _ => a := funext fun _ => dite_eq_right hQ
        rw [heq']; exact measurable_const
    exact (hterm (m + 1)).sub (hterm m)
  by_cases ht : 0 ≤ t
  · exact hIcc ht
  · push Not at ht
    have heq : (fun θ : HyperSpace H R =>
        ∫ u in (0 : ℝ)..t, if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0)
      = fun θ => -(∫ u in t..(0 : ℝ),
        if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0) := by
      funext θ
      exact intervalIntegral.integral_symm
        (f := fun u => if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0)
        t 0
    rw [heq]; exact (hIcc ht.le).neg

/-- Helper: measurability of `backlog (devBiasEp θ ω dep x) s` for any fixed constant `s : Time`. -/
private theorem measurable_backlog_devBiasEp_const (dep : Deployment H R) (x : Option (Fin R))
    (s : Time) :
    Measurable fun p : UnifiedSpace H R =>
      backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) s := by
  classical
  set h := PathSample.devHost dep x
  let rate : HyperSpace H R → ℤ → ℝ := fun θ m =>
    PathSample.devBiasLoad (extractHyper θ) dep x m
      / (2 * PathSample.devBiasMean (extractHyper θ) x m)
  let raw : UnifiedSpace H R → Time → ℝ := fun p t =>
    switchedCoxRaw ((extractHyper p.1) (.swHostCells h))
      (PathSample.hostSwRate (extractHyper p.1) h)
      (fun m _ => rate p.1 m) (fun m _ => rate p.1 m)
      (PathSample.devBiasMean (extractHyper p.1) x) (PathSample.devBiasMean (extractHyper p.1) x)
      (fun m => (extractDyn p.2) (.devBiasCells x 0 m))
      (fun m => (extractDyn p.2) (.devBiasCells x 1 m)) t
  have hraw_mono : ∀ p, Monotone (raw p) := fun p =>
    switchedCoxRaw_monotone (pausedPath_zero _) (pausedPath_monotone _)
      (PathSample.logNorm_pos _ _ _).le (fun _ => continuous_const) (fun _ => continuous_const)
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_pos zero_lt_two (PathSample.logNorm_pos _ _ _)).le)
      (fun _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (mul_pos zero_lt_two (PathSample.logNorm_pos _ _ _)).le)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hraw_m : ∀ t : Time, Measurable fun p : UnifiedSpace H R => raw p t := fun t => by
    have hr_m : ∀ m : ℤ, Measurable fun θ : HyperSpace H R => rate θ m := fun m => by
      unfold rate PathSample.devBiasLoad PathSample.devBiasMean PathSample.xiOs PathSample.logNorm
        extractHyper extractHyperCoord; dsimp only
      exact (measurable_const.mul (measurable_sigmoid.comp
        ((measurable_const.add (measurable_const.mul
            (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul
            (measurable_pi_apply (HyperCoord.devBiasParam x 0 m : HyperCoord H R)))))).div
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.add (measurable_const.mul
            (measurable_pi_apply (HyperCoord.devBiasParam x 1 m : HyperCoord H R))))))
    have hmean_m : ∀ m : ℤ, Measurable fun θ : HyperSpace H R =>
        PathSample.devBiasMean (extractHyper θ) x m := fun m => by
      unfold PathSample.devBiasMean PathSample.logNorm extractHyper extractHyperCoord; dsimp only
      fun_prop
    have hI_eq : ∀ (θ : HyperSpace H R) (m : ℤ),
        regimeCumIntensity ((extractHyper θ) (.swHostCells h))
            (PathSample.hostSwRate (extractHyper θ) h) (fun m _ => rate θ m) m t
          = rate θ m * ∫ u in (0 : ℝ)..t,
              if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0 := fun θ m => by
      unfold regimeCumIntensity PathSample.hostRegime
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      split_ifs <;> ring
    have hI_m : ∀ m : ℤ, Measurable fun θ : HyperSpace H R =>
        regimeCumIntensity ((extractHyper θ) (.swHostCells h))
          (PathSample.hostSwRate (extractHyper θ) h) (fun m _ => rate θ m) m t := fun m => by
      simp_rw [hI_eq]
      exact (hr_m m).mul (measurable_hostRegime_duration h m t)
    let F : ℤ × UnifiedSpace H R → ℝ := fun q =>
      ∑ m ∈ Finset.Icc (min 0 q.1) (max 0 q.1),
        (PathSample.devBiasMean (extractHyper q.2.1) x m
            * pausedPath (q.2.2 (.devBiasCells x 0 m))
                (regimeCumIntensity ((extractHyper q.2.1) (.swHostCells h))
                  (PathSample.hostSwRate (extractHyper q.2.1) h) (fun m _ => rate q.2.1 m) m t)
          + PathSample.devBiasMean (extractHyper q.2.1) x m
            * pausedPath (q.2.2 (.devBiasCells x 1 m))
                (regimeCumIntensity ((extractHyper q.2.1) (.swHostCells h))
                  (PathSample.hostSwRate (extractHyper q.2.1) h) (fun m _ => rate q.2.1 m) m t))
    have hF : Measurable F := measurable_from_prod_countable_right fun k => by
      show Measurable fun y : UnifiedSpace H R => ∑ m ∈ Finset.Icc (min 0 k) (max 0 k),
        (PathSample.devBiasMean (extractHyper y.1) x m
            * pausedPath (y.2 (.devBiasCells x 0 m))
                (regimeCumIntensity ((extractHyper y.1) (.swHostCells h))
                  (PathSample.hostSwRate (extractHyper y.1) h) (fun m _ => rate y.1 m) m t)
          + PathSample.devBiasMean (extractHyper y.1) x m
            * pausedPath (y.2 (.devBiasCells x 1 m))
                (regimeCumIntensity ((extractHyper y.1) (.swHostCells h))
                  (PathSample.hostSwRate (extractHyper y.1) h) (fun m _ => rate y.1 m) m t))
      have hterm_m : ∀ (ph : Fin 2) (m : ℤ), Measurable fun y : UnifiedSpace H R =>
          PathSample.devBiasMean (extractHyper y.1) x m
            * pausedPath (y.2 (.devBiasCells x ph m))
                (regimeCumIntensity ((extractHyper y.1) (.swHostCells h))
                  (PathSample.hostSwRate (extractHyper y.1) h) (fun m _ => rate y.1 m) m t) :=
        fun ph m =>
          have hc : Measurable fun y : UnifiedSpace H R => (y.2 (.devBiasCells x ph m) : Cells) :=
            (measurable_pi_apply (DynCoord.devBiasCells x ph m : DynCoord H R)).comp measurable_snd
          ((hmean_m m).comp measurable_fst).mul
            (measurable_pausedPath_uncurry.comp (hc.prodMk ((hI_m m).comp measurable_fst)))
      exact Finset.measurable_sum _ fun m _ => (hterm_m 0 m).add (hterm_m 1 m)
    have hraw_eq : (fun p : UnifiedSpace H R => raw p t)
        = F ∘ fun p => (PathSample.hostRegime (extractHyper p.1) h t, p) := by
      funext p; unfold raw switchedCoxRaw F PathSample.hostRegime; rfl
    rw [hraw_eq]
    exact hF.comp ((fp_measurable_hostRegime h measurable_const).prodMk measurable_id)
  have htame_m : MeasurableSet {p : UnifiedSpace H R | Tame (raw p)} := by
    rw [show {p : UnifiedSpace H R | Tame (raw p)}
        = ⋃ B : ℕ, ⋂ n : ℕ,
            {p : UnifiedSpace H R | raw p 0 - raw p (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} by
      ext p; simp [Tame]]
    exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
      measurableSet_le (((hraw_m 0).sub (hraw_m (-(n : ℝ)))).sub measurable_const) measurable_const
  have hsup_m : Measurable fun p : UnifiedSpace H R =>
      ⨆ q : {q : ℚ // 0 ≤ q}, (raw p s - raw p (s - (q : ℚ)) - (q : ℚ)) :=
    Measurable.iSup fun q => ((hraw_m s).sub (hraw_m (s - (q : ℚ)))).sub measurable_const
  have heq : (fun p : UnifiedSpace H R =>
        backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) s)
      = fun p => if Tame (raw p) then
          ⨆ q : {q : ℚ // 0 ≤ q}, (raw p s - raw p (s - (q : ℚ)) - (q : ℚ)) else 0 := by
    funext p
    have hdb_eq : PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
        = switchedCox ((extractHyper p.1) (.swHostCells h))
            (PathSample.hostSwRate (extractHyper p.1) h)
            (fun m _ => rate p.1 m) (fun m _ => rate p.1 m)
            (PathSample.devBiasMean (extractHyper p.1) x)
            (PathSample.devBiasMean (extractHyper p.1) x)
            (fun m => (extractDyn p.2) (.devBiasCells x 0 m))
            (fun m => (extractDyn p.2) (.devBiasCells x 1 m)) := rfl
    rw [hdb_eq]
    by_cases ht : Tame (raw p)
    · rw [ite_eq_left ht, switchedCox_eq_raw ht (hraw_mono p), backlog_eq_iSup_rat ht (hraw_mono p)]
    · rw [ite_eq_right ht]
      have h0 : switchedCox ((extractHyper p.1) (.swHostCells h))
          (PathSample.hostSwRate (extractHyper p.1) h)
          (fun m _ => rate p.1 m) (fun m _ => rate p.1 m)
          (PathSample.devBiasMean (extractHyper p.1) x)
          (PathSample.devBiasMean (extractHyper p.1) x)
          (fun m => (extractDyn p.2) (.devBiasCells x 0 m))
          (fun m => (extractDyn p.2) (.devBiasCells x 1 m)) = fun _ => 0 := by
        unfold switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0]
      exact le_antisymm
        (csSup_le ⟨0, s, le_rfl, by simp⟩ fun _ ⟨u, hu, hx⟩ => by rw [hx]; linarith)
        (backlog_nonneg _ _)
  rw [heq]; exact Measurable.ite htame_m hsup_m measurable_const

/-- Coordinate predicate of `devBiasEp x` hyperparameters (disjoint from `swHostCells`,
`swHostRateG`, and `isClockDev`). -/
def isDevBiasHyperCoord (dep : Deployment H R) (x : Option (Fin R)) : HyperCoord H R → Prop
  | .xiHostOs h' => h' = PathSample.devHost dep x
  | .devBiasParam x' idx _ => x' = x ∧ idx.val ≤ 1
  | _ => False

/-- Coordinate predicate of `devBiasEp x` Cox cells. -/
def isDevBiasDynCoord (x : Option (Fin R)) : DynCoord H R → Prop
  | .devBiasCells x' _ _ => x' = x
  | _ => False

/-- **Full-prior `devBiasEp` backlog tail at any constant time `s`** (`≤ fpDevBiasLoad + (86/9) *
fpDevBiasCvar / W`). -/
theorem unified_devBiasEp_backlog_gt_const_le (dep : Deployment H R) (x : Option (Fin R))
    (s : Time) {W : ℝ} (hW : 0 < W) :
    unifiedMeasure {p : UnifiedSpace H R |
        W < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) s}
      ≤ ENNReal.ofReal (fpDevBiasLoad + (86 / 9) * fpDevBiasCvar / W) := by
  classical
  set h := PathSample.devHost dep x
  let Ph := isDevBiasHyperCoord dep x
  let Pd := isDevBiasDynCoord (H := H) x
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-11 + (3 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devBiasParam x 0 m))
  let V_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    2 * ((1 / 4) * 2 * Real.exp (-11 + (3 / 2) * θ (.xiHostOs h)
      + (2 / 5) * θ (.devBiasParam x 0 m) + (1 / 2) * θ (.devBiasParam x 1 m)))
  have hL_le : ∀ θ m, PathSample.devBiasLoad (extractHyper θ) dep x m ≤ L_cap θ m := fun θ m =>
    mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by norm_num)
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpDevBiasLoad := fun m => by
    have hind : IndepFun
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((3 / 2) * θ (.xiHostOs h))))
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))))
        hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.devBiasParam x 0 m}) (by simp)
        (f' := fun u => ENNReal.ofReal (Real.exp ((3 / 2) * u ⟨.xiHostOs h, rfl⟩)))
        (g' := fun v => ENNReal.ofReal (Real.exp ((2 / 5) * v ⟨.devBiasParam x 0 m, rfl⟩)))
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
    have hpt : ∀ θ : HyperSpace H R, ENNReal.ofReal (L_cap θ m)
        = ENNReal.ofReal ((1 / 4) * Real.exp (-11))
          * (ENNReal.ofReal (Real.exp ((3 / 2) * θ (.xiHostOs h)))
            * ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m)))) := fun θ => by
      dsimp only [L_cap]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 3; ring
    simp_rw [hpt]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_mul_of_indepFun (by fun_prop) (by fun_prop) hind,
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (3 / 2),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devBiasParam x 0 m)) (2 / 5),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    unfold fpDevBiasLoad; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hV_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpDevBiasCvar) := fun m => by
    have hind1 : IndepFun
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((3 / 2) * θ (.xiHostOs h))))
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))))
        hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.devBiasParam x 0 m}) (by simp)
        (f' := fun u => ENNReal.ofReal (Real.exp ((3 / 2) * u ⟨.xiHostOs h, rfl⟩)))
        (g' := fun v => ENNReal.ofReal (Real.exp ((2 / 5) * v ⟨.devBiasParam x 0 m, rfl⟩)))
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
    have hind2 : IndepFun (fun θ : HyperSpace H R =>
          ENNReal.ofReal (Real.exp ((3 / 2) * θ (.xiHostOs h)))
            * ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))))
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((1 / 2) * θ (.devBiasParam x 1 m))))
        hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiHostOs h, .devBiasParam x 0 m})
        (T := {.devBiasParam x 1 m}) (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => ENNReal.ofReal (Real.exp ((3 / 2) * u ⟨.xiHostOs h, Or.inl rfl⟩))
            * ENNReal.ofReal (Real.exp ((2 / 5) * u ⟨.devBiasParam x 0 m, Or.inr rfl⟩)))
        (g' := fun v => ENNReal.ofReal (Real.exp ((1 / 2) * v ⟨.devBiasParam x 1 m, rfl⟩)))
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
    have hpt : ∀ θ : HyperSpace H R, ENNReal.ofReal (V_cap θ m)
        = ENNReal.ofReal (2 * ((1 / 4) * 2) * Real.exp (-11))
          * ((ENNReal.ofReal (Real.exp ((3 / 2) * θ (.xiHostOs h)))
              * ENNReal.ofReal (Real.exp ((2 / 5) * θ (.devBiasParam x 0 m))))
            * ENNReal.ofReal (Real.exp ((1 / 2) * θ (.devBiasParam x 1 m)))) := fun θ => by
      dsimp only [V_cap]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      have harg : -11 + (3 / 2 * θ (.xiHostOs h) + 2 / 5 * θ (.devBiasParam x 0 m)
          + 1 / 2 * θ (.devBiasParam x 1 m))
        = -11 + 3 / 2 * θ (.xiHostOs h) + 2 / 5 * θ (.devBiasParam x 0 m)
          + 1 / 2 * θ (.devBiasParam x 1 m) := by ring
      rw [← mul_assoc (1 / 4 : ℝ), ← mul_assoc (2 : ℝ), harg]
    simp_rw [hpt]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_mul_of_indepFun (by fun_prop) (by fun_prop) hind2,
      lintegral_mul_of_indepFun (by fun_prop) (by fun_prop) hind1,
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (3 / 2),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devBiasParam x 0 m)) (2 / 5),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devBiasParam x 1 m)) (1 / 2),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    unfold fpDevBiasCvar
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have harg : -11 + ((3 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (1 / 2 : ℝ) ^ 2 / 2)
        = -11 + (3 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (1 / 2 : ℝ) ^ 2 / 2 := by ring
    rw [harg]
  have hcoord_eq_Ph : ∀ {c : HyperCoord H R} (hc : Ph c) u v₁ v₂,
      eh.symm (u, v₁) c = eh.symm (u, v₂) c := fun {c} hc u v₁ v₂ => by
    have h1 : eh.symm (u, v₁) c = u ⟨c, hc⟩ := dite_eq_left hc
    have h2 : eh.symm (u, v₂) c = u ⟨c, hc⟩ := dite_eq_left hc
    exact h1.trans h2.symm
  have hcoord_eq_nPh : ∀ {c : HyperCoord H R} (hc : ¬ Ph c) u₁ u₂ v,
      eh.symm (u₁, v) c = eh.symm (u₂, v) c := fun {c} hc u₁ u₂ v => by
    have h1 : eh.symm (u₁, v) c = v ⟨c, hc⟩ := dite_eq_right hc
    have h2 : eh.symm (u₂, v) c = v ⟨c, hc⟩ := dite_eq_right hc
    exact h1.trans h2.symm
  have hcoord_eq_Pd : ∀ (ph : Fin 2) (m : ℤ) u_d v_d,
      ed.symm (u_d, v_d) (.devBiasCells x ph m) = u_d ⟨.devBiasCells x ph m, rfl⟩ :=
    fun ph m u_d v_d =>
      dite_eq_left (show Pd (.devBiasCells x ph m) from rfl)
  exact switchedCox_unified_backlog_gt_randomTime_le Ph Pd
    (sw := fun θ => (extractHyper θ) (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun u₁ u₂ v => by
      change pausedPath (eh.symm (u₁, v) (.swHostCells h))
        = pausedPath (eh.symm (u₂, v) (.swHostCells h))
      rw [hcoord_eq_nPh (by simp [Ph, isDevBiasHyperCoord])])
    (fun u₁ u₂ v => by
      unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hcoord_eq_nPh (by simp [Ph, isDevBiasHyperCoord])])
    (rate₁ := fun θ m _ => PathSample.devBiasLoad (extractHyper θ) dep x m
      / (2 * PathSample.devBiasMean (extractHyper θ) x m))
    (rate₂ := fun θ m _ => PathSample.devBiasLoad (extractHyper θ) dep x m
      / (2 * PathSample.devBiasMean (extractHyper θ) x m))
    (mean₁ := fun θ m => PathSample.devBiasMean (extractHyper θ) x m)
    (mean₂ := fun θ m => PathSample.devBiasMean (extractHyper θ) x m)
    (M₁ := fun θ m => PathSample.devBiasLoad (extractHyper θ) dep x m
      / (2 * PathSample.devBiasMean (extractHyper θ) x m))
    (M₂ := fun θ m => PathSample.devBiasLoad (extractHyper θ) dep x m
      / (2 * PathSample.devBiasMean (extractHyper θ) x m))
    (fun _ _ => continuous_const) (fun _ _ => continuous_const)
    (fun _ _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
      (mul_pos zero_lt_two (PathSample.logNorm_pos _ _ _)).le)
    (fun _ _ _ => div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
      (mul_pos zero_lt_two (PathSample.logNorm_pos _ _ _)).le)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ => (PathSample.logNorm_pos _ _ _).le) (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
    (fun θ m _ => by
      have hm := PathSample.logNorm_pos (Real.log 2) (1 / 2)
        ((extractHyper θ) (.devBiasParam x 1 m))
      have heq : PathSample.devBiasMean (extractHyper θ) x m
            * (PathSample.devBiasLoad (extractHyper θ) dep x m
              / (2 * PathSample.devBiasMean (extractHyper θ) x m))
          + PathSample.devBiasMean (extractHyper θ) x m
            * (PathSample.devBiasLoad (extractHyper θ) dep x m
              / (2 * PathSample.devBiasMean (extractHyper θ) x m))
          = PathSample.devBiasLoad (extractHyper θ) dep x m := by
        unfold PathSample.devBiasMean at hm ⊢; field_simp [hm.ne']; ring
      rw [heq]; unfold PathSample.devBiasLoad
      exact (mul_le_of_le_one_right (by norm_num) (sigmoid_lt_one _).le))
    (cell₁ := fun ω m => ω (.devBiasCells x 0 m)) (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
    (fun v_d => by
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
      have hind_pi := iIndepFun_infinitePi
        (P := fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1)
        (X := fun _ x => x) (fun _ => measurable_id)
      let g : Fin 2 × ℤ → {c : DynCoord H R // Pd c} := fun k => ⟨.devBiasCells x k.1 k.2, rfl⟩
      have hg_inj : Function.Injective g := fun ⟨p1, m1⟩ ⟨p2, m2⟩ heq => by
        have := congrArg Subtype.val heq
        simp only [g, DynCoord.devBiasCells.injEq] at this
        exact Prod.ext this.2.1 this.2.2
      have hpre := hind_pi.precomp hg_inj
      have heq : (fun (k : Fin 2 × ℤ) (u_d : (c : {c : DynCoord H R // Pd c}) → c.1.Val) =>
            if k.1 = 0 then ed.symm (u_d, v_d) (.devBiasCells x 0 k.2)
            else ed.symm (u_d, v_d) (.devBiasCells x 1 k.2)) = fun k u_d => u_d (g k) := by
        funext ⟨ph, m⟩ u_d; fin_cases ph
        · change (if (0 : Fin 2) = 0 then _ else _) = _
          rw [ite_eq_left (rfl : (0 : Fin 2) = 0), hcoord_eq_Pd]; rfl
        · change (if (1 : Fin 2) = 0 then _ else _) = _
          rw [ite_eq_right (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)), hcoord_eq_Pd]; rfl
      change iIndepFun (fun (k : Fin 2 × ℤ) u_d =>
        if k.1 = 0 then ed.symm (u_d, v_d) (.devBiasCells x 0 k.2)
        else ed.symm (u_d, v_d) (.devBiasCells x 1 k.2)) μ_d
      rw [heq]; exact hpre)
    (fun v_d m => by
      let c₀ : {c : DynCoord H R // Pd c} := ⟨.devBiasCells x 0 m, rfl⟩
      have heq : (fun u_d => ed.symm (u_d, v_d) (.devBiasCells x 0 m)) = fun u_d => u_d c₀ :=
        funext fun u_d => hcoord_eq_Pd 0 m u_d v_d
      change HasLaw (fun u_d => ed.symm (u_d, v_d) (.devBiasCells x 0 m)) (cellsLaw 1 unitExp) _
      rw [heq]; exact ⟨(measurable_pi_apply c₀).aemeasurable, Measure.infinitePi_map_eval _ c₀⟩)
    (fun v_d m => by
      let c₁ : {c : DynCoord H R // Pd c} := ⟨.devBiasCells x 1 m, rfl⟩
      have heq : (fun u_d => ed.symm (u_d, v_d) (.devBiasCells x 1 m)) = fun u_d => u_d c₁ :=
        funext fun u_d => hcoord_eq_Pd 1 m u_d v_d
      change HasLaw (fun u_d => ed.symm (u_d, v_d) (.devBiasCells x 1 m)) (cellsLaw 1 unitExp) _
      rw [heq]; exact ⟨(measurable_pi_apply c₁).aemeasurable, Measure.infinitePi_map_eval _ c₁⟩)
    (L_cap := L_cap) (V_cap := V_cap) (E_load := fpDevBiasLoad) (C_var := fpDevBiasCvar)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [V_cap]; positivity)
    fpDevBiasLoad_nonneg fpDevBiasCvar_nonneg
    (fun θ m _ => by
      have hm := PathSample.logNorm_pos (Real.log 2) (1 / 2)
        ((extractHyper θ) (.devBiasParam x 1 m))
      have heq : PathSample.devBiasMean (extractHyper θ) x m
            * (PathSample.devBiasLoad (extractHyper θ) dep x m
              / (2 * PathSample.devBiasMean (extractHyper θ) x m))
          + PathSample.devBiasMean (extractHyper θ) x m
            * (PathSample.devBiasLoad (extractHyper θ) dep x m
              / (2 * PathSample.devBiasMean (extractHyper θ) x m))
          = PathSample.devBiasLoad (extractHyper θ) dep x m := by
        unfold PathSample.devBiasMean at hm ⊢; field_simp [hm.ne']; ring
      rw [heq]; exact hL_le θ m)
    (fun θ m _ => by
      have hm := PathSample.logNorm_pos (Real.log 2) (1 / 2)
        ((extractHyper θ) (.devBiasParam x 1 m))
      have heq : 2 * (PathSample.devBiasMean (extractHyper θ) x m ^ 2
            * (PathSample.devBiasLoad (extractHyper θ) dep x m
              / (2 * PathSample.devBiasMean (extractHyper θ) x m))
          + PathSample.devBiasMean (extractHyper θ) x m ^ 2
            * (PathSample.devBiasLoad (extractHyper θ) dep x m
              / (2 * PathSample.devBiasMean (extractHyper θ) x m)))
          = 2 * (PathSample.devBiasLoad (extractHyper θ) dep x m
              * PathSample.devBiasMean (extractHyper θ) x m) := by
        unfold PathSample.devBiasMean at hm ⊢; field_simp [hm.ne']; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hL_le θ m) hm.le).trans_eq ?_)
        zero_le_two
      dsimp only [L_cap]; unfold PathSample.logNorm extractHyper extractHyperCoord
      simp only [id_eq]
      have hlog2 : Real.exp (Real.log 2 + 1 / 2 * θ (.devBiasParam x 1 m))
          = 2 * Real.exp (1 / 2 * θ (.devBiasParam x 1 m)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      rw [hlog2]
      calc (1 / 4 : ℝ)
              * Real.exp (-11 + 3 / 2 * θ (.xiHostOs h) + 2 / 5 * θ (.devBiasParam x 0 m))
              * (2 * Real.exp (1 / 2 * θ (.devBiasParam x 1 m)))
          = 1 / 4 * 2
              * (Real.exp (-11 + 3 / 2 * θ (.xiHostOs h) + 2 / 5 * θ (.devBiasParam x 0 m))
                * Real.exp (1 / 2 * θ (.devBiasParam x 1 m))) := by ring
        _ = _ := by rw [← Real.exp_add])
    (fun m u v₁ v₂ => by
      dsimp only [L_cap]
      rw [hcoord_eq_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_eq_Ph (show Ph (.devBiasParam x 0 m) from ⟨rfl, by decide⟩) u v₁ v₂])
    (fun m u v₁ v₂ => by
      dsimp only [V_cap]
      rw [hcoord_eq_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_eq_Ph (show Ph (.devBiasParam x 0 m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_eq_Ph (show Ph (.devBiasParam x 1 m) from ⟨rfl, by decide⟩) u v₁ v₂])
    (fun m => by dsimp only [L_cap]; fun_prop) (fun m => by dsimp only [V_cap]; fun_prop)
    hL_int hV_int (fun _ _ _ _ _ _ => rfl) hW
    (measurableSet_lt measurable_const (measurable_backlog_devBiasEp_const dep x s))

/-- **Single-block `devBiasEp` positive-backlog probability bound
(`unified_devBiasEp_backlog_pos_prob_le`):**
for any clock/device random time `t0 p j`, freezing `clockDev` on a `δ_grid` grid gives
`unifiedMeasure {p | 0 < backlog (devBiasEp dep x) (t0 p j)}`
`≤ ofReal (devBiasBlockFailProb W_bias δ_grid)`. -/
theorem unified_devBiasEp_backlog_pos_prob_le (dep : Deployment H R) (x : Option (Fin R))
    {t0 : UnifiedSpace H R → ℕ → Time} (j : ℕ) {W_bias δ_grid : ℝ}
    (hW : 0 < W_bias) (hδ : 0 < δ_grid)
    (ht0_m : Measurable fun p => t0 p j)
    (ht0_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t0 p₁ j = t0 p₂ j) :
    unifiedMeasure {p : UnifiedSpace H R | DevTightBadBias dep x t0 p j}
      ≤ ENNReal.ofReal (devBiasBlockFailProb W_bias δ_grid) := by
  let qIdx : UnifiedSpace H R → ℤ := fun p => ⌊t0 p j / δ_grid⌋
  have hq_m : Measurable qIdx := Int.measurable_floor.comp (ht0_m.div_const δ_grid)
  have hq_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → qIdx p₁ = qIdx p₂ := fun p₁ p₂ hH hD => by
    dsimp only [qIdx]; rw [ht0_cd p₁ p₂ hH hD]
  let Q : ℤ → Set (UnifiedSpace H R) := fun k =>
    let t_lo := (k : ℝ) * δ_grid
    let t_hi := ((k + 1 : ℤ) : ℝ) * δ_grid
    {p | 0 < PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x t_hi
          - PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (t_lo - W_bias)}
      ∪ {p | W_bias < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x)
          (t_lo - W_bias)}
  have hsub : {p : UnifiedSpace H R | DevTightBadBias dep x t0 p j}
      ⊆ {p : UnifiedSpace H R | p ∈ Q (qIdx p)} := fun p hp => by
    set k := qIdx p
    set t_lo := (k : ℝ) * δ_grid
    set t_hi := ((k + 1 : ℤ) : ℝ) * δ_grid
    have hlo : t_lo ≤ t0 p j := by
      have h1 : (k : ℝ) ≤ t0 p j / δ_grid := Int.floor_le (t0 p j / δ_grid)
      have := mul_le_mul_of_nonneg_right h1 hδ.le
      rwa [div_mul_cancel₀ _ hδ.ne'] at this
    have hhi : t0 p j ≤ t_hi := by
      have h1 : t0 p j / δ_grid < (k : ℝ) + 1 := Int.lt_floor_add_one (t0 p j / δ_grid)
      have := mul_lt_mul_of_pos_right h1 hδ
      rw [div_mul_cancel₀ _ hδ.ne'] at this
      have heq : t_hi = ((k : ℝ) + 1) * δ_grid := by dsimp only [t_hi]; push_cast; ring
      linarith
    set W' := t0 p j - (t_lo - W_bias)
    have hW'_ge : W_bias ≤ W' := by dsimp only [W']; linarith
    have hdisj := backlog_pos_imp_work_or_past (switchedCox_tame ..) (switchedCox_monotone ..)
      (t0 p j) W' hp
    have hsub_eq : t0 p j - W' = t_lo - W_bias := by dsimp only [W']; ring
    rw [hsub_eq] at hdisj
    dsimp only [Set.mem_ofPred_eq, Q]
    rcases hdisj with hwork | hpast
    · left
      have hmono : PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (t0 p j)
          ≤ PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x t_hi :=
        switchedCox_monotone _ _ _ _ _ _ _ _ hhi
      change 0 < PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (t0 p j)
          - PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (t_lo - W_bias) at hwork
      change 0 < PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x t_hi
          - PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (t_lo - W_bias)
      linarith
    · right
      change W' < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x)
          (t_lo - W_bias) at hpast
      change W_bias < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x)
          (t_lo - W_bias)
      linarith
  have hQ_comp : ∀ k p₁ p₂, (∀ c, ¬ isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, ¬ isClockDevDynCoord d → p₁.2 d = p₂.2 d) → (p₁ ∈ Q k ↔ p₂ ∈ Q k) := by
    intro k p₁ p₂ hH hD
    set h := PathSample.devHost dep x
    have hdb_eq : PathSample.devBiasEp (extractHyper p₁.1) (extractDyn p₁.2) dep x
        = PathSample.devBiasEp (extractHyper p₂.1) (extractDyn p₂.2) dep x := by
      have hsw : (extractHyper p₁.1) (.swHostCells h) = (extractHyper p₂.1) (.swHostCells h) :=
        congrArg pausedPath (hH (.swHostCells h) (by simp [isClockDevHyperCoord]))
      have hrt : PathSample.hostSwRate (extractHyper p₁.1) h
          = PathSample.hostSwRate (extractHyper p₂.1) h := by
        unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
        rw [hH (.swHostRateG h) (by simp [isClockDevHyperCoord])]
      have hld : ∀ m, PathSample.devBiasLoad (extractHyper p₁.1) dep x m
          = PathSample.devBiasLoad (extractHyper p₂.1) dep x m := fun m => by
        unfold PathSample.devBiasLoad PathSample.xiOs extractHyper extractHyperCoord; dsimp only
        rw [hH (.xiHostOs h) (by simp [isClockDevHyperCoord]),
          hH (.devBiasParam x 0 m) (by simp [isClockDevHyperCoord])]
      have hmn : ∀ m, PathSample.devBiasMean (extractHyper p₁.1) x m
          = PathSample.devBiasMean (extractHyper p₂.1) x m := fun m => by
        unfold PathSample.devBiasMean extractHyper extractHyperCoord; dsimp only
        rw [hH (.devBiasParam x 1 m) (by simp [isClockDevHyperCoord])]
      have hc0 : (fun m => (extractDyn p₁.2) (.devBiasCells x 0 m))
          = fun m => (extractDyn p₂.2) (.devBiasCells x 0 m) := funext fun m =>
        congrArg pausedPath (hD (.devBiasCells x 0 m) (by simp [isClockDevDynCoord]))
      have hc1 : (fun m => (extractDyn p₁.2) (.devBiasCells x 1 m))
          = fun m => (extractDyn p₂.2) (.devBiasCells x 1 m) := funext fun m =>
        congrArg pausedPath (hD (.devBiasCells x 1 m) (by simp [isClockDevDynCoord]))
      unfold PathSample.devBiasEp; dsimp only
      rw [hsw, hrt, hc0, hc1]
      congr 1 <;> [funext m _; funext m _; funext m; funext m] <;> simp [hld, hmn]
    simp only [Q, Set.mem_union, Set.mem_ofPred_eq, hdb_eq]
  classical
  refine (measure_mono hsub).trans ?_
  refine measure_unified_split_countable_le isClockDevHyperCoord isClockDevDynCoord
    hq_m hq_cd hQ_comp fun k => ?_
  set t_lo := (k : ℝ) * δ_grid
  set t_hi := ((k + 1 : ℤ) : ℝ) * δ_grid
  have hspan : t_hi - (t_lo - W_bias) = W_bias + δ_grid := by
    dsimp only [t_lo, t_hi]; push_cast; ring
  have hle_t : t_lo - W_bias ≤ t_hi := by linarith
  have h1 := (unified_devBiasEp_inc_and_jump_le dep x hle_t).2
  rw [hspan] at h1
  have h1' : unifiedMeasure {p : UnifiedSpace H R |
        0 < PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x t_hi
          - PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (t_lo - W_bias)}
      ≤ ENNReal.ofReal (fpDevBiasRate * (W_bias + δ_grid)) := by
    have heq : {p : UnifiedSpace H R |
          0 < PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x t_hi
            - PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (t_lo - W_bias)}
        = {p : UnifiedSpace H R |
          PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (t_lo - W_bias)
            < PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x t_hi} := by
      ext p; exact sub_pos
    rw [heq]; exact h1
  have h2 := unified_devBiasEp_backlog_gt_const_le dep x (t_lo - W_bias) hW
  calc unifiedMeasure (Q k)
      ≤ ENNReal.ofReal (fpDevBiasRate * (W_bias + δ_grid))
        + ENNReal.ofReal (fpDevBiasLoad + (86 / 9) * fpDevBiasCvar / W_bias) :=
          (measure_union_le _ _).trans (add_le_add h1' h2)
    _ = ENNReal.ofReal (devBiasBlockFailProb W_bias δ_grid) := by
          rw [← ENNReal.ofReal_add (mul_nonneg fpDevBiasRate_nonneg (by linarith))
            (add_nonneg fpDevBiasLoad_nonneg (by have := fpDevBiasCvar_nonneg; positivity))]
          unfold devBiasBlockFailProb; congr 1; ring

end TightDevProbHelpers

/-! ## Section 2: Master Full-Prior `DevTight` Bad-Block & Exit Bounds (`TightDevMainBounds`) -/

section TightDevMainBounds

open Classical in
/-- Helper: `ℝ≥0∞` form of `hystCount_bad_and_exit_le`. -/
private theorem hystCount_ennreal_le (P : ℕ → Prop) {win θ_lo θ_hi : ℕ}
    (hwin : 1 ≤ win) (hlo_pos : 1 ≤ θ_lo) (hlo_hi : θ_lo ≤ θ_hi) (N_b : ℕ) :
    let cnt := fun b => ((Finset.Icc (b + 1 - win) b).filter P).card
    let good := fun b => hystGood cnt θ_lo θ_hi b = true
    let Pcard := (((Finset.range N_b).filter P).card : ℝ≥0∞)
    ((((Finset.range N_b).filter fun b => ¬ good b).card : ℕ) : ℝ≥0∞)
        ≤ ENNReal.ofReal ((win : ℝ) / (θ_lo : ℝ)) * Pcard
      ∧ ((((Finset.range N_b).filter fun b => 0 < b ∧ ¬ good (b - 1) ∧ good b).card : ℕ) : ℝ≥0∞)
        ≤ ENNReal.ofReal 1
          + ENNReal.ofReal (1 / ((θ_hi - θ_lo + 1 : ℕ) : ℝ)) * Pcard := by
  intro cnt good Pcard
  obtain ⟨hbad, hex⟩ := hystCount_bad_and_exit_le P hwin hlo_pos hlo_hi N_b
  set B := ((Finset.range N_b).filter fun b => ¬ good b).card
  set E := ((Finset.range N_b).filter fun b => 0 < b ∧ ¬ good (b - 1) ∧ good b).card
  set Pn := ((Finset.range N_b).filter P).card
  have hlo_r : (0 : ℝ) < (θ_lo : ℝ) := by exact_mod_cast hlo_pos
  have hgap_r : (0 : ℝ) < ((θ_hi - θ_lo + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have hbr : (B : ℝ) ≤ ((win : ℝ) / (θ_lo : ℝ)) * (Pn : ℝ) := by
      have h1 : (θ_lo : ℝ) * (B : ℝ) ≤ (win : ℝ) * (Pn : ℝ) := by exact_mod_cast hbad
      rw [div_mul_eq_mul_div, le_div_iff₀ hlo_r]; linarith
    calc (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := (ENNReal.ofReal_natCast B).symm
      _ ≤ ENNReal.ofReal (((win : ℝ) / (θ_lo : ℝ)) * (Pn : ℝ)) := ENNReal.ofReal_le_ofReal hbr
      _ = ENNReal.ofReal ((win : ℝ) / (θ_lo : ℝ)) * Pcard := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  · have her : (E : ℝ) ≤ 1 + (1 / ((θ_hi - θ_lo + 1 : ℕ) : ℝ)) * (Pn : ℝ) := by
      by_cases hE0 : E = 0
      · rw [hE0]; simp only [Nat.cast_zero]; positivity
      · have hE1 : 1 ≤ E := Nat.pos_of_ne_zero hE0
        have h1 : ((θ_hi - θ_lo + 1 : ℕ) : ℝ) * ((E - 1 : ℕ) : ℝ) ≤ (Pn : ℝ) := by
          exact_mod_cast hex
        rw [Nat.cast_sub hE1, Nat.cast_one] at h1
        have h2 : (E : ℝ) - 1 ≤ (Pn : ℝ) / ((θ_hi - θ_lo + 1 : ℕ) : ℝ) :=
          (le_div_iff₀ hgap_r).mpr (by linarith)
        rw [one_div, inv_mul_eq_div]; linarith
    calc (E : ℝ≥0∞) = ENNReal.ofReal (E : ℝ) := (ENNReal.ofReal_natCast E).symm
      _ ≤ ENNReal.ofReal (1 + (1 / ((θ_hi - θ_lo + 1 : ℕ) : ℝ)) * (Pn : ℝ)) :=
          ENNReal.ofReal_le_ofReal her
      _ = ENNReal.ofReal 1 + ENNReal.ofReal (1 / ((θ_hi - θ_lo + 1 : ℕ) : ℝ)) * Pcard := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]

open Classical in
/-- Helper: measurability of the filtered bad-host-regime count on `[hostRegime h (t₀ p),
hostRegime h (t₁ p)]`. -/
private theorem measurable_hostRegime_badCount (h : H) (P : ℤ → HyperSpace H R → Prop)
    (hP_m : ∀ m, MeasurableSet {θ : HyperSpace H R | P m θ})
    {t₀ t₁ : UnifiedSpace H R → Time} (ht₀ : Measurable t₀) (ht₁ : Measurable t₁) :
    Measurable fun p : UnifiedSpace H R =>
      (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
          (PathSample.hostRegime (extractHyper p.1) h (t₁ p))).filter fun m =>
        P m p.1).card : ℝ≥0∞) := by
  let m0 : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (t₀ p)
  let m1 : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (t₁ p)
  have hm0 : Measurable m0 := fp_measurable_hostRegime h ht₀
  have hm1 : Measurable m1 := fp_measurable_hostRegime h ht₁
  have heq : (fun p : UnifiedSpace H R =>
        (((Finset.Icc (m0 p) (m1 p)).filter fun m => P m p.1).card : ℝ≥0∞))
      = fun p => ⨆ s : Finset ℤ, ∑ m ∈ s,
          Set.indicator {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1}
            (1 : UnifiedSpace H R → ℝ≥0∞) p := by
    funext p
    rw [← tsum_eq_iSup_sum]
    rw [tsum_eq_sum (s := (Finset.Icc (m0 p) (m1 p)).filter fun m => P m p.1) (fun m hm => by
      rw [Set.indicator_of_notMem]; intro hmem
      exact hm (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩, hmem.2.2⟩))]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hmI, hmP⟩ := Finset.mem_filter.mp hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmI
    rw [Set.indicator_of_mem (show p ∈ {r : UnifiedSpace H R | m0 r ≤ m ∧ m ≤ m1 r ∧ P m r.1}
      from ⟨h1, h2, hmP⟩), Pi.one_apply, Nat.cast_one]
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun m _ =>
    measurable_const.indicator
      ((measurableSet_le hm0 measurable_const).inter
        ((measurableSet_le measurable_const hm1).inter ((hP_m m).preimage measurable_fst)))

/-- Helper: integer division transition `(b - 1) / L ≠ b / L` forces `b = ((b - 1) / L + 1) * L`. -/
private theorem eq_succ_div_mul_of_div_ne {b L : ℕ} (hb : 0 < b) (hL : 1 ≤ L)
    (hne : (b - 1) / L ≠ b / L) :
    b = ((b - 1) / L + 1) * L := by
  have hmod0 : b % L = 0 := by
    by_contra hpos
    have hr : 0 < b % L := Nat.pos_of_ne_zero hpos
    have hlt : b % L - 1 < L := by have := Nat.mod_lt b hL; omega
    have hdm := Nat.div_add_mod b L
    have hb1 : b - 1 = L * (b / L) + (b % L - 1) := by omega
    have hdiv : (b - 1) / L = b / L := by
      rw [hb1, Nat.mul_add_div hL, Nat.div_eq_of_lt hlt, add_zero]
    exact hne hdiv
  have hbd : b = L * (b / L) := by have := Nat.div_add_mod b L; omega
  have hq_pos : 1 ≤ b / L := by
    by_contra h0; push Not at h0
    have hq0 : b / L = 0 := Nat.lt_one_iff.mp h0
    rw [hq0, mul_zero] at hbd; omega
  have hLmul : L * (b / L) = L * (b / L - 1) + L := by
    calc L * (b / L) = L * ((b / L - 1) + 1) := by rw [Nat.sub_add_cancel hq_pos]
      _ = L * (b / L - 1) + L := by rw [Nat.mul_add, mul_one]
  have hb1 : b - 1 = L * (b / L - 1) + (L - 1) := by omega
  have hdiv : (b - 1) / L = b / L - 1 := by
    rw [hb1, Nat.mul_add_div hL, Nat.div_eq_of_lt (show L - 1 < L by omega), add_zero]
  rw [hdiv, Nat.sub_add_cancel hq_pos, mul_comm]
  exact hbd

open Classical in
private theorem devTight_cb_chunk_prob_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase : UnifiedSpace H R → ℕ → Time} {win : ℕ} {D : ℝ} {ap : DevTightParams}
    (hv : DevTightValid ap win D)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (q : ℕ) (hs_le : ap.s_skip ≤ q * ap.L_blk + 1 - win) (hw_le : win ≤ q * ap.L_blk + 1) :
    let h := PathSample.devHost dep x
    let W_ch := win + ap.L_blk - 1
    let qPre : UnifiedSpace H R → ℕ → Time := fun p j =>
      StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) j
    unifiedMeasure {p : UnifiedSpace H R |
        (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h
              (tBase p ((q * ap.L_blk + 1 - win) - ap.s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h
              (tBase p ((q * ap.L_blk + 1 - win) + W_ch - 1))),
          (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
            ≤ ap.z_cb * Real.sqrt (41 / 100))
        ∧ ¬ DevTightCbChunkGood tBase qPre win ap p q}
      ≤ ENNReal.ofReal (devCbSubWinFailProb (devScaleCap ap.z_cb) D ap.δ_cb ap.s_skip W_ch
          ap.t_cb (ap.θ_cb : ℝ)) := by
  intro h W_ch qPre
  have hW_ch_pos : 0 < W_ch := by have := hv.win_pos; have := hv.L_blk_pos; omega
  have hqL : (q + 1) * ap.L_blk = q * ap.L_blk + ap.L_blk := by ring
  have hIco : q * ap.L_blk + 1 - win + W_ch = (q + 1) * ap.L_blk := by
    have := hv.win_pos; have := hv.L_blk_pos; dsimp only [W_ch]; omega
  have hsub : {p : UnifiedSpace H R |
        (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h
              (tBase p ((q * ap.L_blk + 1 - win) - ap.s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h
              (tBase p ((q * ap.L_blk + 1 - win) + W_ch - 1))),
          (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
            ≤ ap.z_cb * Real.sqrt (41 / 100))
        ∧ ¬ DevTightCbChunkGood tBase qPre win ap p q}
      ⊆ {p : UnifiedSpace H R |
        (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h
              (tBase p ((q * ap.L_blk + 1 - win) - ap.s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h
              (tBase p ((q * ap.L_blk + 1 - win) + W_ch - 1))),
          (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
            ≤ ap.z_cb * Real.sqrt (41 / 100))
        ∧ (ap.θ_cb : ℝ) ≤ (((Finset.Ico (q * ap.L_blk + 1 - win)
            (q * ap.L_blk + 1 - win + W_ch)).filter fun j =>
            tBase p j + ap.δ_cb < qPre p j).card : ℝ)} := by
    intro p ⟨hr, hncb⟩
    refine ⟨hr, ?_⟩
    unfold DevTightCbChunkGood at hncb; push Not at hncb
    rw [hIco]
    have hcard_eq : ((Finset.Ico (q * ap.L_blk + 1 - win) ((q + 1) * ap.L_blk)).filter
          (DevTightBadCb tBase qPre ap.δ_cb p)).card
        = ((Finset.Ico (q * ap.L_blk + 1 - win) ((q + 1) * ap.L_blk)).filter fun j =>
            tBase p j + ap.δ_cb < qPre p j).card := by
      congr 1
    rw [hcard_eq] at hncb
    exact_mod_cast hncb
  refine (measure_mono hsub).trans ?_
  exact unified_devCb_subWin_fail_prob_le dep x hv.D_pos hv.δ_cb_pos hv.t_cb_pos hv.t_cb_lt
    htBase_m (fun p _ _ hik => htBase_step p hik)
    (fun b m θ₁ θ₂ ω hne => htBase_cd b (θ₁, ω) (θ₂, ω)
      (fun c hc => hne c (by intro heq; subst heq; simp [isClockDevHyperCoord] at hc))
      (fun _ _ => rfl))
    (fun b b' θ ω₁ ω₂ hne => htBase_cd b (θ, ω₁) (θ, ω₂) (fun _ _ => rfl)
      (fun d hd => hne d (by intro heq; subst heq; simp [isClockDevDynCoord] at hd)))
    hs_le hW_ch_pos

open Classical in
private theorem devTight_out_chunk_prob_le (x : Option (Fin R)) {win : ℕ} {D : ℝ}
    {ap : DevTightParams} (hv : DevTightValid ap win D) (q : ℕ) (hw_le : win ≤ q * ap.L_blk + 1) :
    let W_ch := win + ap.L_blk - 1
    unifiedMeasure {p : UnifiedSpace H R | ¬ DevTightOutChunkGood x win ap p q}
      ≤ ENNReal.ofReal (devOutChunkFailProb ap.z_o W_ch ap.t_out ap.θ_out) := by
  intro W_ch
  have hqL : (q + 1) * ap.L_blk = q * ap.L_blk + ap.L_blk := by ring
  have hIco : q * ap.L_blk + 1 - win + W_ch = (q + 1) * ap.L_blk := by
    have := hv.win_pos; have := hv.L_blk_pos; dsimp only [W_ch]; omega
  have hsub : {p : UnifiedSpace H R | ¬ DevTightOutChunkGood x win ap p q}
      ⊆ {p : UnifiedSpace H R | ap.θ_out ≤ ((Finset.Ico (q * ap.L_blk + 1 - win)
          (q * ap.L_blk + 1 - win + W_ch)).filter (DevTightBadOut x ap.z_o p)).card} := by
    intro p hno
    unfold DevTightOutChunkGood at hno; push Not at hno
    rw [hIco]
    have hcard_eq : ((Finset.Ico (q * ap.L_blk + 1 - win) ((q + 1) * ap.L_blk)).filter
          (DevTightBadOut x ap.z_o p)).card
        = ((Finset.Ico (q * ap.L_blk + 1 - win) ((q + 1) * ap.L_blk)).filter
          (DevTightBadOut x ap.z_o p)).card := rfl
    exact hno
  exact (measure_mono hsub).trans
    (unified_devOut_chernoff_prob_le x (q * ap.L_blk + 1 - win) W_ch ap.θ_out hv.t_out_pos)

private theorem dt_hostRegime_mono (h : H) (p : UnifiedSpace H R) {s₁ s₂ : Time} (hle : s₁ ≤ s₂) :
    PathSample.hostRegime (extractHyper p.1) h s₁
      ≤ PathSample.hostRegime (extractHyper p.1) h s₂ := by
  unfold PathSample.hostRegime regimeIdx extractHyper extractHyperCoord; dsimp only
  exact Int.floor_mono (pausedPath_monotone _
    (mul_le_mul_of_nonneg_left hle (PathSample.logNorm_pos _ _ _).le))

private theorem dt_card_le_toMeasurable_sum (S : ℕ → Set (UnifiedSpace H R)) (M : ℕ)
    (p : UnifiedSpace H R) [DecidablePred fun k => p ∈ S k] :
    ((((Finset.range M).filter fun k => p ∈ S k).card : ℕ) : ℝ≥0∞)
      ≤ ∑ k ∈ Finset.range M,
          Set.indicator (toMeasurable unifiedMeasure (S k)) (1 : UnifiedSpace H R → ℝ≥0∞) p := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : p ∈ S k
  · rw [ite_eq_left hk, Set.indicator_of_mem (subset_toMeasurable unifiedMeasure (S k) hk)]; simp
  · rw [ite_eq_right hk]; simp

private theorem dt_lintegral_toMeasurable_sum (S : ℕ → Set (UnifiedSpace H R)) (M : ℕ) :
    ∫⁻ p : UnifiedSpace H R,
        (∑ k ∈ Finset.range M,
          Set.indicator (toMeasurable unifiedMeasure (S k)) (1 : UnifiedSpace H R → ℝ≥0∞) p)
        ∂unifiedMeasure
      = ∑ k ∈ Finset.range M, unifiedMeasure (S k) := by
  rw [lintegral_finsetSum (Finset.range M)
    (f := fun k => Set.indicator (toMeasurable unifiedMeasure (S k))
      (1 : UnifiedSpace H R → ℝ≥0∞)) fun k _ =>
      measurable_const.indicator (measurableSet_toMeasurable unifiedMeasure (S k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_indicator_one (measurableSet_toMeasurable unifiedMeasure (S k)),
    measure_toMeasurable]

open Classical in
/-- **Full-prior tight device-window bad-block bound (`unified_devTight_bad_lintegral_le`).** -/
theorem unified_devTight_bad_lintegral_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase t0 tRegLo tRegHi : UnifiedSpace H R → ℕ → Time} {f₀ : UnifiedSpace H R → ℝ}
    {win : ℕ} {D L_reg : ℝ} {ap : DevTightParams}
    (hv : DevTightValid ap win D) (hL_reg : 0 ≤ L_reg)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (ht0_m : ∀ b, Measurable fun p => t0 p b)
    (ht0_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t0 p₁ b = t0 p₂ b)
    (htRegLo_m : ∀ b, Measurable fun p => tRegLo p b)
    (htRegHi_m : ∀ b, Measurable fun p => tRegHi p b)
    (htRegLo_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tRegLo p₁ b = tRegLo p₂ b)
    (htReg_le : ∀ p b, tRegLo p b ≤ tRegHi p b)
    (htReg_span : ∀ p b, tRegHi p b - tRegLo p b ≤ L_reg)
    (htReg_cov_cb : ∀ p b, 2 * win + ap.L_blk + ap.s_skip ≤ b + 1 →
      let q := b / ap.L_blk; let a := q * ap.L_blk + 1 - win
      tRegLo p b ≤ tBase p (a - ap.s_skip)
        ∧ tBase p (a + (win + ap.L_blk - 1) - 1) ≤ tRegHi p b)
    (hf₀_m : Measurable f₀)
    (hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep x)) (tBase p 0) ≤ f₀ p)
    (N_b : ℕ) :
    let qPre : UnifiedSpace H R → ℕ → Time := fun p j =>
      StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) j
    let D_eff := D * Real.exp (-maxClockLogRate)
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card : ℕ) : ℝ≥0∞)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devTightBadRate ap win D L_reg
            + devTightBadConst ap win D) := by
  intro qPre D_eff
  set h := PathSample.devHost dep x
  set W_ch := win + ap.L_blk - 1
  set regSum := tightGaussTail ap.z_cb + tightGaussTail ap.z_r
    + tightGaussTail ap.z_o + tightGaussTail ap.z_p
  set p_cb := devCbSubWinFailProb (devScaleCap ap.z_cb) D ap.δ_cb ap.s_skip W_ch ap.t_cb
    (ap.θ_cb : ℝ)
  set p_out := devOutChunkFailProb ap.z_o W_ch ap.t_out ap.θ_out
  set hostRate := fpHostPausedRate * (Real.exp maxClockLogRate * D)
    + fpHostPausedLoad * (Real.exp maxClockLogRate * D) / D_eff
  set gpRate := 2 * tightGaussTail ap.z_g
  set biasRate := devBiasBlockFailProb ap.W_bias ap.δ_grid
  have hD_pos := hv.D_pos
  have hD_eff : 0 < D_eff := mul_pos hv.D_pos (Real.exp_pos _)
  have hsw_nn := fpHostSwRateMean_nonneg
  have hhl_nn := fpHostPausedLoad_nonneg
  have hhr_nn := fpHostPausedRate_nonneg
  have hq_nn := tightGaussTail_nonneg ap.z_q
  have hreg_nn : 0 ≤ regSum := by
    dsimp only [regSum]
    linarith [tightGaussTail_nonneg ap.z_cb, tightGaussTail_nonneg ap.z_r,
      tightGaussTail_nonneg ap.z_o, tightGaussTail_nonneg ap.z_p]
  have hpcb_nn : 0 ≤ p_cb := devCbSubWinFailProb_nonneg hv.D_pos hv.δ_cb_pos ..
  have hpout_nn : 0 ≤ p_out := devOutChunkFailProb_nonneg ..
  have hhost_nn : 0 ≤ hostRate := by dsimp only [hostRate]; positivity
  have hgp_nn : 0 ≤ gpRate := mul_nonneg zero_le_two (tightGaussTail_nonneg _)
  have hbias_nn : 0 ≤ biasRate := devBiasBlockFailProb_nonneg hv.W_bias_pos hv.δ_grid_pos
  have hδcb_nn : 0 ≤ ap.δ_cb := hv.δ_cb_pos.le
  let Tm : (ℕ → Set (UnifiedSpace H R)) → ℕ → Set (UnifiedSpace H R) :=
    fun S k => toMeasurable unifiedMeasure (S k)
  have hm_sum : ∀ (S : ℕ → Set (UnifiedSpace H R)) (M : ℕ),
      Measurable fun p : UnifiedSpace H R =>
        ∑ k ∈ Finset.range M, Set.indicator (Tm S k) (1 : UnifiedSpace H R → ℝ≥0∞) p := fun S M =>
    Finset.measurable_sum _ fun k _ =>
      measurable_const.indicator (measurableSet_toMeasurable unifiedMeasure (S k))
  let Q_q : Set (UnifiedSpace H R) := {p | ap.z_q < p.1 (.devQuantStepG x)}
  have hQq_m : MeasurableSet Q_q := measurableSet_lt measurable_const
    ((measurable_pi_apply (HyperCoord.devQuantStepG x : HyperCoord H R)).comp measurable_fst)
  have hQq_prob : unifiedMeasure Q_q ≤ ENNReal.ofReal (tightGaussTail ap.z_q) := by
    have hset : Q_q = {θ : HyperSpace H R | ap.z_q < θ (.devQuantStepG x)} ×ˢ Set.univ := by
      ext p; simp [Q_q]
    unfold unifiedMeasure; rw [hset, Measure.prod_prod, measure_univ, mul_one]
    exact fp_prob_gaussian_tight_gt (hasLaw_hyperCoord_fp (.devQuantStepG x)) hv.z_q_pos
  let RegCard : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun b p =>
    (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tRegLo p b))
        (PathSample.hostRegime (extractHyper p.1) h (tRegHi p b))).filter fun m =>
      DevTightRegBad dep x ap m p.1).card : ℝ≥0∞)
  have hRegCard_m : ∀ b, Measurable (RegCard b) := fun b =>
    measurable_hostRegime_badCount h (DevTightRegBad dep x ap)
      (measurableSet_devTightRegBad dep x ap) (htRegLo_m b) (htRegHi_m b)
  let Q_cb : ℕ → Set (UnifiedSpace H R) := fun b =>
    {p | 2 * win + ap.L_blk + ap.s_skip ≤ b + 1
      ∧ DevTightRegGood dep x tRegLo tRegHi ap p b
      ∧ ¬ DevTightCbChunkGood tBase qPre win ap p (b / ap.L_blk)}
  let Q_out : ℕ → Set (UnifiedSpace H R) := fun b =>
    {p | 2 * win + ap.L_blk + ap.s_skip ≤ b + 1
      ∧ ¬ DevTightOutChunkGood x win ap p (b / ap.L_blk)}
  let Q_gp : ℕ → Set (UnifiedSpace H R) := fun j => {p | DevTightBadGp x t0 ap.z_g p j}
  let Q_bias : ℕ → Set (UnifiedSpace H R) := fun j => {p | DevTightBadBias dep x t0 p j}
  have hpt : ∀ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter fun b =>
          ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card : ℕ) : ℝ≥0∞)
      ≤ (ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
          + ENNReal.ofReal (N_b : ℝ) * Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞) p
          + ∑ b ∈ Finset.range N_b, RegCard b p
          + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_cb b) (1 : UnifiedSpace H R → ℝ≥0∞) p
          + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_out b) (1 : UnifiedSpace H R → ℝ≥0∞) p
          + ENNReal.ofReal ((win : ℝ) / (ap.θ_gp_lo : ℝ))
              * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) (1 : UnifiedSpace H R → ℝ≥0∞) p
          + ENNReal.ofReal ((win : ℝ) / (ap.θ_bias_lo : ℝ))
              * ∑ j ∈ Finset.range N_b,
                  Set.indicator (Tm Q_bias j) (1 : UnifiedSpace H R → ℝ≥0∞) p)
        + ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))
            * ((((Finset.range N_b).filter
                (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞) := by
    intro p
    set Rng := Finset.range N_b
    set S0 := Rng.filter fun b => b + 1 < 2 * win + ap.L_blk + ap.s_skip
    set S1 := Rng.filter fun _ => p ∈ Q_q
    set S2 := Rng.filter fun b => ¬ DevTightRegGood dep x tRegLo tRegHi ap p b
    set S3 := Rng.filter fun b => p ∈ Q_cb b
    set S4 := Rng.filter fun b => p ∈ Q_out b
    set S5 := Rng.filter fun b => ¬ DevTightHostHyst dep x tBase win ap p b
    set S6 := Rng.filter fun b => ¬ DevTightGpHyst x t0 win ap p b
    set S7 := Rng.filter fun b => ¬ DevTightBiasHyst dep x t0 win ap p b
    have hcov : (Rng.filter fun b => ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b)
        ⊆ S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ (S6 ∪ S7)))))) := by
      intro b hb
      obtain ⟨hbR, hng⟩ := Finset.mem_filter.mp hb
      by_cases h0 : b + 1 < 2 * win + ap.L_blk + ap.s_skip
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, h0⟩)
      push Not at h0
      by_cases h1 : ap.z_q < p.1 (.devQuantStepG x)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, h1⟩))
      push Not at h1
      by_cases h2 : ¬ DevTightRegGood dep x tRegLo tRegHi ap p b
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, h2⟩)))
      push Not at h2
      by_cases h3 : ¬ DevTightCbChunkGood tBase qPre win ap p (b / ap.L_blk)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, h0, h2, h3⟩))))
      push Not at h3
      by_cases h4 : ¬ DevTightOutChunkGood x win ap p (b / ap.L_blk)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hbR, h0, h4⟩)))))
      push Not at h4
      by_cases h5 : ¬ DevTightHostHyst dep x tBase win ap p b
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, h5⟩))))))
      push Not at h5
      by_cases h6 : ¬ DevTightGpHyst x t0 win ap p b
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, h6⟩)))))))
      push Not at h6
      by_cases h7 : ¬ DevTightBiasHyst dep x t0 win ap p b
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbR, h7⟩)))))))
      push Not at h7
      exact False.elim (hng ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩)
    have hcard_u : ((Rng.filter fun b =>
          ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card : ℝ≥0∞)
        ≤ (S0.card : ℝ≥0∞) + (S1.card : ℝ≥0∞) + (S2.card : ℝ≥0∞) + (S3.card : ℝ≥0∞)
          + (S4.card : ℝ≥0∞) + (S6.card : ℝ≥0∞) + (S7.card : ℝ≥0∞) + (S5.card : ℝ≥0∞) := by
      have hu : (Rng.filter fun b =>
            ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card
          ≤ S0.card + S1.card + S2.card + S3.card + S4.card + S6.card + S7.card + S5.card := by
        have c0 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have c1 := Finset.card_union_le S1 (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ (S6 ∪ S7)))))
        have c2 := Finset.card_union_le S2 (S3 ∪ (S4 ∪ (S5 ∪ (S6 ∪ S7))))
        have c3 := Finset.card_union_le S3 (S4 ∪ (S5 ∪ (S6 ∪ S7)))
        have c4 := Finset.card_union_le S4 (S5 ∪ (S6 ∪ S7))
        have c5 := Finset.card_union_le S5 (S6 ∪ S7)
        have c6 := Finset.card_union_le S6 S7
        omega
      exact_mod_cast hu
    have hS0 : (S0.card : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
      have hsub : S0 ⊆ Finset.range (2 * win + ap.L_blk + ap.s_skip) := fun b hb => by
        have := (Finset.mem_filter.mp hb).2; exact Finset.mem_range.mpr (by omega)
      exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    have hS1 : (S1.card : ℝ≥0∞)
        ≤ ENNReal.ofReal (N_b : ℝ) * Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      by_cases hq : p ∈ Q_q
      · rw [Set.indicator_of_mem hq, Pi.one_apply, mul_one, ENNReal.ofReal_natCast]
        exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      · have hemp : S1 = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ => hq
        rw [hemp, Finset.card_empty, Nat.cast_zero]; exact zero_le
    have hS2 : (S2.card : ℝ≥0∞) ≤ ∑ b ∈ Finset.range N_b, RegCard b p := by
      dsimp only [S2]; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hnr : ¬ DevTightRegGood dep x tRegLo tRegHi ap p b
      · rw [ite_eq_left hnr, Nat.cast_one]
        have ⟨m, hmI, hmBad⟩ : ∃ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tRegLo p b))
            (PathSample.hostRegime (extractHyper p.1) h (tRegHi p b)),
            DevTightRegBad dep x ap m p.1 := by
          by_contra hall; push Not at hall
          exact hnr fun m hm => by_contra fun hbad => hall m hm hbad
        have h1 : 1 ≤ ((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tRegLo p b))
            (PathSample.hostRegime (extractHyper p.1) h (tRegHi p b))).filter fun m =>
            DevTightRegBad dep x ap m p.1).card :=
          Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hmI, hmBad⟩⟩
        dsimp only [RegCard]; exact_mod_cast h1
      · rw [ite_eq_right hnr, Nat.cast_zero]; exact zero_le
    have hS5 : (S5.card : ℝ≥0∞) ≤ ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))
        * (((Rng.filter (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞) := by
      have h5eq : S5 = Rng.filter fun b => ¬ (hystGood (fun i =>
          ((Finset.Icc (i + 1 - win) i).filter (DevTightBadHost dep x tBase ap.δ_cb p)).card)
          ap.θ_h_lo ap.θ_h_hi b = true) := by
        ext b; dsimp only [S5]; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [DevTightHostHyst]
      rw [h5eq]
      exact (hystCount_ennreal_le (DevTightBadHost dep x tBase ap.δ_cb p) hv.win_pos
        hv.θ_h_lo_pos hv.θ_h_le N_b).1
    have hS6 : (S6.card : ℝ≥0∞) ≤ ENNReal.ofReal ((win : ℝ) / (ap.θ_gp_lo : ℝ))
        * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      have h6eq : S6 = Rng.filter fun b => ¬ (hystGood (fun i =>
          ((Finset.Icc (i + 1 - win) i).filter (DevTightBadGp x t0 ap.z_g p)).card)
          ap.θ_gp_lo ap.θ_gp_hi b = true) := by
        ext b; dsimp only [S6]; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [DevTightGpHyst]
      rw [h6eq]
      exact ((hystCount_ennreal_le (DevTightBadGp x t0 ap.z_g p) hv.win_pos
        hv.θ_gp_lo_pos hv.θ_gp_le N_b).1).trans
        (mul_le_mul_of_nonneg_left (dt_card_le_toMeasurable_sum Q_gp N_b p) zero_le)
    have hS7 : (S7.card : ℝ≥0∞) ≤ ENNReal.ofReal ((win : ℝ) / (ap.θ_bias_lo : ℝ))
        * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_bias j) (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      have h7eq : S7 = Rng.filter fun b => ¬ (hystGood (fun i =>
          ((Finset.Icc (i + 1 - win) i).filter (DevTightBadBias dep x t0 p)).card)
          ap.θ_bias_lo ap.θ_bias_hi b = true) := by
        ext b; dsimp only [S7]; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [DevTightBiasHyst]
      rw [h7eq]
      exact ((hystCount_ennreal_le (DevTightBadBias dep x t0 p) hv.win_pos
        hv.θ_bias_lo_pos hv.θ_bias_le N_b).1).trans
        (mul_le_mul_of_nonneg_left (dt_card_le_toMeasurable_sum Q_bias N_b p) zero_le)
    exact hcard_u.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hS0 hS1) hS2) (dt_card_le_toMeasurable_sum Q_cb N_b p))
      (dt_card_le_toMeasurable_sum Q_out N_b p)) hS6) hS7) hS5)
  have hReg_sum : ∫⁻ p, (∑ b ∈ Finset.range N_b, RegCard b p) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((N_b : ℝ) * (regSum * (1 + fpHostSwRateMean * L_reg))) := by
    rw [lintegral_finsetSum (Finset.range N_b) fun b _ => hRegCard_m b]
    calc ∑ b ∈ Finset.range N_b, ∫⁻ p, RegCard b p ∂unifiedMeasure
        ≤ ∑ _b ∈ Finset.range N_b, ENNReal.ofReal (regSum * (1 + fpHostSwRateMean * L_reg)) :=
          Finset.sum_le_sum fun b _ =>
            unified_devTightReg_bad_count_le dep x hv hL_reg (fun p => htReg_le p b)
              (fun p => htReg_span p b) (htRegLo_cd b)
      _ = (N_b : ℝ≥0∞) * ENNReal.ofReal (regSum * (1 + fpHostSwRateMean * L_reg)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal ((N_b : ℝ) * (regSum * (1 + fpHostSwRateMean * L_reg))) := by
          rw [← ENNReal.ofReal_natCast N_b, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hCb_sum : ∑ b ∈ Finset.range N_b, unifiedMeasure (Q_cb b)
      ≤ ENNReal.ofReal ((N_b : ℝ) * p_cb) := by
    calc ∑ b ∈ Finset.range N_b, unifiedMeasure (Q_cb b)
        ≤ ∑ _b ∈ Finset.range N_b, ENNReal.ofReal p_cb := Finset.sum_le_sum fun b _ => by
          by_cases hw : 2 * win + ap.L_blk + ap.s_skip ≤ b + 1
          · set q := b / ap.L_blk
            have hqm : q * ap.L_blk = ap.L_blk * q := mul_comm _ _
            have hq_lo : 2 * win + ap.s_skip ≤ q * ap.L_blk := by
              have h1 : ap.L_blk * q + b % ap.L_blk = b := Nat.div_add_mod b ap.L_blk
              have h2 := Nat.mod_lt b hv.L_blk_pos; omega
            have hsub : Q_cb b ⊆ {p : UnifiedSpace H R |
                (∀ m ∈ Finset.Icc
                    (PathSample.hostRegime (extractHyper p.1) h
                      (tBase p ((q * ap.L_blk + 1 - win) - ap.s_skip)))
                    (PathSample.hostRegime (extractHyper p.1) h
                      (tBase p ((q * ap.L_blk + 1 - win) + W_ch - 1))),
                  (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
                    ≤ ap.z_cb * Real.sqrt (41 / 100))
                ∧ ¬ DevTightCbChunkGood tBase qPre win ap p q} := by
              intro p ⟨_, hreg, hncb⟩
              refine ⟨fun m hm => ?_, hncb⟩
              obtain ⟨hlo, hhi⟩ := htReg_cov_cb p b hw
              obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
              exact (hreg m (Finset.mem_Icc.mpr
                ⟨(dt_hostRegime_mono h p hlo).trans hm1,
                  hm2.trans (dt_hostRegime_mono h p hhi)⟩)).1
            exact (measure_mono hsub).trans (devTight_cb_chunk_prob_le dep x hv htBase_m htBase_cd
              (fun p _ _ hik => (htBase_step p hik).1) q (by omega) (by omega))
          · have hemp : Q_cb b = ∅ := by ext p; simp [Q_cb, hw]
            rw [hemp, measure_empty]; exact zero_le
      _ = ENNReal.ofReal ((N_b : ℝ) * p_cb) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N_b, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hOut_sum : ∑ b ∈ Finset.range N_b, unifiedMeasure (Q_out b)
      ≤ ENNReal.ofReal ((N_b : ℝ) * p_out) := by
    calc ∑ b ∈ Finset.range N_b, unifiedMeasure (Q_out b)
        ≤ ∑ _b ∈ Finset.range N_b, ENNReal.ofReal p_out := Finset.sum_le_sum fun b _ => by
          by_cases hw : 2 * win + ap.L_blk + ap.s_skip ≤ b + 1
          · set q := b / ap.L_blk
            have hqm : q * ap.L_blk = ap.L_blk * q := mul_comm _ _
            have hq_lo : 2 * win + ap.s_skip ≤ q * ap.L_blk := by
              have h1 : ap.L_blk * q + b % ap.L_blk = b := Nat.div_add_mod b ap.L_blk
              have h2 := Nat.mod_lt b hv.L_blk_pos; omega
            exact (measure_mono fun (p : UnifiedSpace H R) (hp : p ∈ Q_out b) => hp.2).trans
              (devTight_out_chunk_prob_le x hv q (by omega))
          · have hemp : Q_out b = ∅ := by ext p; simp [Q_out, hw]
            rw [hemp, measure_empty]; exact zero_le
      _ = ENNReal.ofReal ((N_b : ℝ) * p_out) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N_b, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hGp_sum : ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_gp j)
      ≤ ENNReal.ofReal ((N_b : ℝ) * gpRate) := by
    calc ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_gp j)
        ≤ ∑ _j ∈ Finset.range N_b, ENNReal.ofReal gpRate := Finset.sum_le_sum fun j _ =>
          unified_devReportGP_gt_prob_le x j hv.z_g_pos (ht0_m j) fun θ ω₁ ω₂ hne =>
            ht0_cd j (θ, ω₁) (θ, ω₂) (fun _ _ => rfl) fun d hd =>
              hne d (by intro heq; subst heq; simp [isClockDevDynCoord] at hd)
      _ = ENNReal.ofReal ((N_b : ℝ) * gpRate) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N_b, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hBias_sum : ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_bias j)
      ≤ ENNReal.ofReal ((N_b : ℝ) * biasRate) := by
    calc ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_bias j)
        ≤ ∑ _j ∈ Finset.range N_b, ENNReal.ofReal biasRate := Finset.sum_le_sum fun j _ =>
          unified_devBiasEp_backlog_pos_prob_le dep x j hv.W_bias_pos hv.δ_grid_pos
            (ht0_m j) (ht0_cd j)
      _ = ENNReal.ofReal ((N_b : ℝ) * biasRate) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N_b, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hHost_int : ∫⁻ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞)
        ∂unifiedMeasure
      ≤ (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * hostRate + (1 + fpHostPausedLoad * ap.δ_cb / D_eff)) := by
    have h1 := unified_hostPaused_pos_blocks_lintegral_le h hv.D_pos hv.δ_cb_pos.le
      htBase_m htBase_cd htBase_step hf₀_m hf₀_ge N_b
    refine (le_of_eq (lintegral_congr fun p => ?_)).trans (h1.trans_eq ?_)
    · congr 1
    · congr 2; dsimp only [hostRate, D_eff]; ring
  have hmQq1 : Measurable fun p : UnifiedSpace H R =>
      Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    measurable_const.indicator hQq_m
  have hm1 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
        + ENNReal.ofReal (N_b : ℝ) * Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    measurable_const.add (measurable_const.mul hmQq1)
  have hm2 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
        + ENNReal.ofReal (N_b : ℝ) * Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ b ∈ Finset.range N_b, RegCard b p :=
    hm1.add (Finset.measurable_sum (Finset.range N_b) fun b _ => hRegCard_m b)
  have hm3 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
        + ENNReal.ofReal (N_b : ℝ) * Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ b ∈ Finset.range N_b, RegCard b p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_cb b) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    hm2.add (hm_sum Q_cb N_b)
  have hm4 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
        + ENNReal.ofReal (N_b : ℝ) * Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ b ∈ Finset.range N_b, RegCard b p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_cb b) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_out b) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    hm3.add (hm_sum Q_out N_b)
  have hm5 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
        + ENNReal.ofReal (N_b : ℝ) * Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ b ∈ Finset.range N_b, RegCard b p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_cb b) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_out b) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ENNReal.ofReal ((win : ℝ) / (ap.θ_gp_lo : ℝ))
            * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    hm4.add (measurable_const.mul (hm_sum Q_gp N_b))
  have hm6 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
        + ENNReal.ofReal (N_b : ℝ) * Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ b ∈ Finset.range N_b, RegCard b p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_cb b) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_out b) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ENNReal.ofReal ((win : ℝ) / (ap.θ_gp_lo : ℝ))
            * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ENNReal.ofReal ((win : ℝ) / (ap.θ_bias_lo : ℝ))
            * ∑ j ∈ Finset.range N_b,
                Set.indicator (Tm Q_bias j) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    hm5.add (measurable_const.mul (hm_sum Q_bias N_b))
  calc ∫⁻ p, ((((Finset.range N_b).filter fun b =>
            ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card : ℕ) : ℝ≥0∞)
          ∂unifiedMeasure
      ≤ ∫⁻ p, ((ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
            + ENNReal.ofReal (N_b : ℝ) * Set.indicator Q_q 1 p
            + ∑ b ∈ Finset.range N_b, RegCard b p
            + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_cb b) 1 p
            + ∑ b ∈ Finset.range N_b, Set.indicator (Tm Q_out b) 1 p
            + ENNReal.ofReal ((win : ℝ) / (ap.θ_gp_lo : ℝ))
                * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) 1 p
            + ENNReal.ofReal ((win : ℝ) / (ap.θ_bias_lo : ℝ))
                * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_bias j) 1 p)
          + ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))
              * ((((Finset.range N_b).filter
                  (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞))
          ∂unifiedMeasure := lintegral_mono hpt
    _ = (ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
          + ENNReal.ofReal (N_b : ℝ) * unifiedMeasure Q_q
          + ∫⁻ p, (∑ b ∈ Finset.range N_b, RegCard b p) ∂unifiedMeasure
          + ∑ b ∈ Finset.range N_b, unifiedMeasure (Q_cb b)
          + ∑ b ∈ Finset.range N_b, unifiedMeasure (Q_out b)
          + ENNReal.ofReal ((win : ℝ) / (ap.θ_gp_lo : ℝ))
              * ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_gp j)
          + ENNReal.ofReal ((win : ℝ) / (ap.θ_bias_lo : ℝ))
              * ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_bias j))
        + ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))
            * ∫⁻ p, ((((Finset.range N_b).filter
                (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞)
                ∂unifiedMeasure := by
        have hmQq1 : Measurable (Set.indicator Q_q (1 : UnifiedSpace H R → ℝ≥0∞)) :=
          measurable_const.indicator hQq_m
        rw [lintegral_add_left hm6, lintegral_add_left hm5, lintegral_add_left hm4,
          lintegral_add_left hm3, lintegral_add_left hm2, lintegral_add_left hm1,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hmQq1, lintegral_indicator_one hQq_m,
          dt_lintegral_toMeasurable_sum Q_cb N_b, dt_lintegral_toMeasurable_sum Q_out N_b,
          lintegral_const_mul _ (hm_sum Q_gp N_b), dt_lintegral_toMeasurable_sum Q_gp N_b,
          lintegral_const_mul _ (hm_sum Q_bias N_b), dt_lintegral_toMeasurable_sum Q_bias N_b,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (ENNReal.ofReal ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
          + ENNReal.ofReal (N_b : ℝ) * ENNReal.ofReal (tightGaussTail ap.z_q)
          + ENNReal.ofReal ((N_b : ℝ) * (regSum * (1 + fpHostSwRateMean * L_reg)))
          + ENNReal.ofReal ((N_b : ℝ) * p_cb)
          + ENNReal.ofReal ((N_b : ℝ) * p_out)
          + ENNReal.ofReal ((win : ℝ) / (ap.θ_gp_lo : ℝ))
              * ENNReal.ofReal ((N_b : ℝ) * gpRate)
          + ENNReal.ofReal ((win : ℝ) / (ap.θ_bias_lo : ℝ))
              * ENNReal.ofReal ((N_b : ℝ) * biasRate))
        + ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))
            * ((∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
              + ENNReal.ofReal ((N_b : ℝ) * hostRate
                  + (1 + fpHostPausedLoad * ap.δ_cb / D_eff))) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQq_prob zero_le))
          hReg_sum) hCb_sum) hOut_sum)
          (mul_le_mul_of_nonneg_left hGp_sum zero_le))
          (mul_le_mul_of_nonneg_left hBias_sum zero_le))
          (mul_le_mul_of_nonneg_left hHost_int zero_le)
    _ = _ := by
        rw [mul_add (ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N_b),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        set I0 := ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))
          * ∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure
        have hre : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : ℝ≥0∞,
            (a1 + a2 + a3 + a4 + a5 + a6 + a7) + (I0 + a8)
            = I0 + (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) := fun _ _ _ _ _ _ _ _ => by ac_rfl
        rw [hre, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; unfold devTightBadRate devTightBadConst
        dsimp only [D_eff, W_ch, regSum, p_cb, p_out, hostRate, gpRate, biasRate]; ring

open Classical in
/-- **Full-prior tight device-window exit-block bound (`unified_devTight_exit_lintegral_le`).** -/
theorem unified_devTight_exit_lintegral_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase t0 tRegLo tRegHi : UnifiedSpace H R → ℕ → Time} {f₀ : UnifiedSpace H R → ℝ}
    {win : ℕ} {D L_reg L_step : ℝ} {ap : DevTightParams}
    (hv : DevTightValid ap win D) (hL_reg : 0 ≤ L_reg) (hL_step : 0 ≤ L_step)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (ht0_m : ∀ b, Measurable fun p => t0 p b)
    (ht0_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t0 p₁ b = t0 p₂ b)
    (htRegLo_m : ∀ b, Measurable fun p => tRegLo p b)
    (htRegHi_m : ∀ b, Measurable fun p => tRegHi p b)
    (htRegLo_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tRegLo p₁ b = tRegLo p₂ b)
    (htReg_le : ∀ p b, tRegLo p b ≤ tRegHi p b)
    (htReg_span : ∀ p b, tRegHi p b - tRegLo p b ≤ L_reg)
    (htReg_mono_lo : ∀ p {a b}, a ≤ b → tRegLo p a ≤ tRegLo p b)
    (htReg_mono_hi : ∀ p {a b}, a ≤ b → tRegHi p a ≤ tRegHi p b)
    (htReg_step_hi : ∀ p b, tRegHi p (b + 1) - tRegHi p b ≤ L_step)
    (htReg_cov_cb_prev : ∀ p b, 2 * win + ap.L_blk + ap.s_skip ≤ b + 1 → 0 < b →
      let q' := (b - 1) / ap.L_blk; let a' := q' * ap.L_blk + 1 - win
      tRegLo p b ≤ tBase p (a' - ap.s_skip)
        ∧ tBase p (a' + (win + ap.L_blk - 1) - 1) ≤ tRegHi p b)
    (hf₀_m : Measurable f₀)
    (hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep x)) (tBase p 0) ≤ f₀ p)
    (N_b : ℕ) :
    let qPre : UnifiedSpace H R → ℕ → Time := fun p j =>
      StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) j
    let D_eff := D * Real.exp (-maxClockLogRate)
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p (b - 1)
            ∧ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card : ℕ) : ℝ≥0∞)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devTightExitRate ap win D L_step
            + devTightExitConst ap win D L_reg) := by
  intro qPre D_eff
  set h := PathSample.devHost dep x
  set W_ch := win + ap.L_blk - 1
  set N_q := N_b / ap.L_blk + 1
  set regSum := tightGaussTail ap.z_cb + tightGaussTail ap.z_r
    + tightGaussTail ap.z_o + tightGaussTail ap.z_p
  set p_cb := devCbSubWinFailProb (devScaleCap ap.z_cb) D ap.δ_cb ap.s_skip W_ch ap.t_cb
    (ap.θ_cb : ℝ)
  set p_out := devOutChunkFailProb ap.z_o W_ch ap.t_out ap.θ_out
  set hostRate := fpHostPausedRate * (Real.exp maxClockLogRate * D)
    + fpHostPausedLoad * (Real.exp maxClockLogRate * D) / D_eff
  set gpRate := 2 * tightGaussTail ap.z_g
  set biasRate := devBiasBlockFailProb ap.W_bias ap.δ_grid
  have hD_pos := hv.D_pos
  have hD_eff : 0 < D_eff := mul_pos hv.D_pos (Real.exp_pos _)
  have hsw_nn := fpHostSwRateMean_nonneg
  have hhl_nn := fpHostPausedLoad_nonneg
  have hhr_nn := fpHostPausedRate_nonneg
  have hreg_nn : 0 ≤ regSum := by
    dsimp only [regSum]
    linarith [tightGaussTail_nonneg ap.z_cb, tightGaussTail_nonneg ap.z_r,
      tightGaussTail_nonneg ap.z_o, tightGaussTail_nonneg ap.z_p]
  have hpcb_nn : 0 ≤ p_cb := devCbSubWinFailProb_nonneg hv.D_pos hv.δ_cb_pos ..
  have hpout_nn : 0 ≤ p_out := devOutChunkFailProb_nonneg ..
  have hhost_nn : 0 ≤ hostRate := by dsimp only [hostRate]; positivity
  have hgp_nn : 0 ≤ gpRate := mul_nonneg zero_le_two (tightGaussTail_nonneg _)
  have hbias_nn : 0 ≤ biasRate := devBiasBlockFailProb_nonneg hv.W_bias_pos hv.δ_grid_pos
  have hδcb_nn : 0 ≤ ap.δ_cb := hv.δ_cb_pos.le
  let Tm : (ℕ → Set (UnifiedSpace H R)) → ℕ → Set (UnifiedSpace H R) :=
    fun S k => toMeasurable unifiedMeasure (S k)
  have hm_sum : ∀ (S : ℕ → Set (UnifiedSpace H R)) (M : ℕ),
      Measurable fun p : UnifiedSpace H R =>
        ∑ k ∈ Finset.range M, Set.indicator (Tm S k) (1 : UnifiedSpace H R → ℝ≥0∞) p := fun S M =>
    Finset.measurable_sum _ fun k _ =>
      measurable_const.indicator (measurableSet_toMeasurable unifiedMeasure (S k))
  let RegTot : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tRegLo p 0))
        (PathSample.hostRegime (extractHyper p.1) h (tRegHi p N_b))).filter fun m =>
      DevTightRegBad dep x ap m p.1).card : ℝ≥0∞)
  have hRegTot_m : Measurable RegTot :=
    measurable_hostRegime_badCount h (DevTightRegBad dep x ap)
      (measurableSet_devTightRegBad dep x ap) (htRegLo_m 0) (htRegHi_m N_b)
  let Q_cbE : ℕ → Set (UnifiedSpace H R) := fun q =>
    {p | 2 * win + ap.L_blk + ap.s_skip ≤ (q + 1) * ap.L_blk + 1
      ∧ DevTightRegGood dep x tRegLo tRegHi ap p ((q + 1) * ap.L_blk)
      ∧ ¬ DevTightCbChunkGood tBase qPre win ap p q}
  let Q_outE : ℕ → Set (UnifiedSpace H R) := fun q =>
    {p | 2 * win + ap.L_blk + ap.s_skip ≤ (q + 1) * ap.L_blk + 1
      ∧ ¬ DevTightOutChunkGood x win ap p q}
  let Q_gp : ℕ → Set (UnifiedSpace H R) := fun j => {p | DevTightBadGp x t0 ap.z_g p j}
  let Q_bias : ℕ → Set (UnifiedSpace H R) := fun j => {p | DevTightBadBias dep x t0 p j}
  have hpt : ∀ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter fun b =>
        0 < b ∧ ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p (b - 1)
          ∧ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card : ℕ) : ℝ≥0∞)
      ≤ (ENNReal.ofReal 4
          + RegTot p
          + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbE q) (1 : UnifiedSpace H R → ℝ≥0∞) p
          + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_outE q) (1 : UnifiedSpace H R → ℝ≥0∞) p
          + ENNReal.ofReal (1 / ((ap.θ_gp_hi - ap.θ_gp_lo + 1 : ℕ) : ℝ))
              * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) (1 : UnifiedSpace H R → ℝ≥0∞) p
          + ENNReal.ofReal (1 / ((ap.θ_bias_hi - ap.θ_bias_lo + 1 : ℕ) : ℝ))
              * ∑ j ∈ Finset.range N_b,
                  Set.indicator (Tm Q_bias j) (1 : UnifiedSpace H R → ℝ≥0∞) p)
        + ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
            * ((((Finset.range N_b).filter
                (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞) := by
    intro p
    set Rng := Finset.range N_b
    set E0 := Rng.filter fun b => 0 < b ∧ b < 2 * win + ap.L_blk + ap.s_skip
      ∧ 2 * win + ap.L_blk + ap.s_skip ≤ b + 1
    set E1 := Rng.filter fun b => 0 < b
      ∧ ¬ DevTightRegGood dep x tRegLo tRegHi ap p (b - 1)
      ∧ DevTightRegGood dep x tRegLo tRegHi ap p b
    set E2 := Rng.filter fun b => 0 < b
      ∧ 2 * win + ap.L_blk + ap.s_skip ≤ b + 1
      ∧ DevTightRegGood dep x tRegLo tRegHi ap p b
      ∧ ¬ DevTightCbChunkGood tBase qPre win ap p ((b - 1) / ap.L_blk)
      ∧ DevTightCbChunkGood tBase qPre win ap p (b / ap.L_blk)
    set E3 := Rng.filter fun b => 0 < b
      ∧ 2 * win + ap.L_blk + ap.s_skip ≤ b + 1
      ∧ ¬ DevTightOutChunkGood x win ap p ((b - 1) / ap.L_blk)
      ∧ DevTightOutChunkGood x win ap p (b / ap.L_blk)
    set E4 := Rng.filter fun b => 0 < b
      ∧ ¬ DevTightHostHyst dep x tBase win ap p (b - 1) ∧ DevTightHostHyst dep x tBase win ap p b
    set E5 := Rng.filter fun b => 0 < b
      ∧ ¬ DevTightGpHyst x t0 win ap p (b - 1) ∧ DevTightGpHyst x t0 win ap p b
    set E6 := Rng.filter fun b => 0 < b
      ∧ ¬ DevTightBiasHyst dep x t0 win ap p (b - 1) ∧ DevTightBiasHyst dep x t0 win ap p b
    have hcov : (Rng.filter fun b => 0 < b
          ∧ ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p (b - 1)
          ∧ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b)
        ⊆ E0 ∪ (E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ (E5 ∪ E6))))) := by
      intro b hb
      obtain ⟨hbR, hb0, hng, hgb⟩ := Finset.mem_filter.mp hb
      obtain ⟨hw_b, hq_b, hreg_b, hcb_b, hout_b, hh_b, hgp_b, hbi_b⟩ := hgb
      by_cases h0 : b < 2 * win + ap.L_blk + ap.s_skip
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, hb0, h0, hw_b⟩)
      push Not at h0
      have hw_p : 2 * win + ap.L_blk + ap.s_skip ≤ b - 1 + 1 := by omega
      by_cases h1 : ¬ DevTightRegGood dep x tRegLo tRegHi ap p (b - 1)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hbR, hb0, h1, hreg_b⟩))
      push Not at h1
      by_cases h2 : ¬ DevTightCbChunkGood tBase qPre win ap p ((b - 1) / ap.L_blk)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hbR, hb0, hw_b, hreg_b, h2, hcb_b⟩)))
      push Not at h2
      by_cases h3 : ¬ DevTightOutChunkGood x win ap p ((b - 1) / ap.L_blk)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, hb0, hw_b, h3, hout_b⟩))))
      push Not at h3
      by_cases h4 : ¬ DevTightHostHyst dep x tBase win ap p (b - 1)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hbR, hb0, h4, hh_b⟩)))))
      push Not at h4
      by_cases h5 : ¬ DevTightGpHyst x t0 win ap p (b - 1)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, hb0, h5, hgp_b⟩))))))
      push Not at h5
      by_cases h6 : ¬ DevTightBiasHyst dep x t0 win ap p (b - 1)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hbR, hb0, h6, hbi_b⟩))))))
      push Not at h6
      exact False.elim (hng ⟨hw_p, hq_b, h1, h2, h3, h4, h5, h6⟩)
    have hE0 : E0.card ≤ 1 := by
      have hsub : E0 ⊆ {2 * win + ap.L_blk + ap.s_skip - 1} := fun b hb => by
        obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hb
        rw [Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hE1 : (E1.card : ℝ≥0∞) ≤ RegTot p := by
      have hex : ∀ b ∈ E1, ∃ m ∈ Finset.Icc
          (PathSample.hostRegime (extractHyper p.1) h (tRegLo p 0))
          (PathSample.hostRegime (extractHyper p.1) h (tRegHi p N_b)),
          DevTightRegBad dep x ap m p.1
            ∧ PathSample.hostRegime (extractHyper p.1) h (tRegLo p (b - 1)) ≤ m
            ∧ m < PathSample.hostRegime (extractHyper p.1) h (tRegLo p b) := by
        intro b hb
        obtain ⟨hbR, _, hnr, hgb⟩ := Finset.mem_filter.mp hb
        have hbN : b < N_b := Finset.mem_range.mp hbR
        have ⟨m, hmI, hmBad⟩ : ∃ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tRegLo p (b - 1)))
            (PathSample.hostRegime (extractHyper p.1) h (tRegHi p (b - 1))),
            DevTightRegBad dep x ap m p.1 := by
          by_contra hall; push Not at hall
          exact hnr fun m hm => by_contra fun hbad => hall m hm hbad
        obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hmI
        have hm_le_hi : m ≤ PathSample.hostRegime (extractHyper p.1) h (tRegHi p b) :=
          hm_hi.trans (dt_hostRegime_mono h p (htReg_mono_hi p (Nat.sub_le b 1)))
        have hm_lt_lo : m < PathSample.hostRegime (extractHyper p.1) h (tRegLo p b) := by
          by_contra hge; push Not at hge
          exact hmBad (hgb m (Finset.mem_Icc.mpr ⟨hge, hm_le_hi⟩))
        exact ⟨m, Finset.mem_Icc.mpr
          ⟨(dt_hostRegime_mono h p (htReg_mono_lo p (Nat.zero_le _))).trans hm_lo,
            hm_le_hi.trans (dt_hostRegime_mono h p (htReg_mono_hi p hbN.le))⟩,
          hmBad, hm_lo, hm_lt_lo⟩
      let f : ℕ → ℤ := fun b =>
        if hb : b ∈ E1 then (hex b hb).choose else 0
      have hf_mem : ∀ b ∈ E1, f b ∈ (Finset.Icc
          (PathSample.hostRegime (extractHyper p.1) h (tRegLo p 0))
          (PathSample.hostRegime (extractHyper p.1) h (tRegHi p N_b))).filter fun m =>
            DevTightRegBad dep x ap m p.1 := fun b hb => by
        dsimp only [f]; rw [dite_eq_left hb]
        exact Finset.mem_filter.mpr ⟨(hex b hb).choose_spec.1, (hex b hb).choose_spec.2.1⟩
      have hf_inj : Set.InjOn f E1 := fun b₁ hb₁ b₂ hb₂ heq => by
        by_contra hne
        have hlt_imp : ∀ {u v}, u ∈ E1 → v ∈ E1 → u < v → f u < f v := fun {u v} hu hv' hlt => by
          dsimp only [f]; rw [dite_eq_left hu, dite_eq_left hv']
          have h1 := (hex u hu).choose_spec.2.2.2
          have h2 := (hex v hv').choose_spec.2.2.1
          have h3 := dt_hostRegime_mono h p (htReg_mono_lo p (show u ≤ v - 1 by omega))
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (ne_of_lt (hlt_imp hb₁ hb₂ hlt)) heq
        · exact (ne_of_gt (hlt_imp hb₂ hb₁ hgt)) heq
      dsimp only [RegTot]
      exact_mod_cast Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hE2 : (E2.card : ℝ≥0∞)
        ≤ ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbE q) (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      have hle : E2.card ≤ ((Finset.range N_q).filter fun q => p ∈ Q_cbE q).card := by
        refine Finset.card_le_card_of_injOn (fun b => (b - 1) / ap.L_blk) (fun b hb => ?_)
          (fun b₁ hb₁ b₂ hb₂ heq => ?_)
        · obtain ⟨hbR, hb0, hwb, hregb, hncb, hcb⟩ := Finset.mem_filter.mp hb
          have hne : (b - 1) / ap.L_blk ≠ b / ap.L_blk := fun h => hncb (h ▸ hcb)
          have hbeq := eq_succ_div_mul_of_div_ne hb0 hv.L_blk_pos hne
          have hbN : b < N_b := Finset.mem_range.mp hbR
          have hq_lt : (b - 1) / ap.L_blk < N_q := by
            have := Nat.div_le_div_right (c := ap.L_blk) (show b - 1 ≤ N_b by omega); omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt,
            hbeq ▸ hwb, hbeq ▸ hregb, hncb⟩
        · obtain ⟨_, hb1_0, _, _, hncb1, hcb1⟩ := Finset.mem_filter.mp hb₁
          obtain ⟨_, hb2_0, _, _, hncb2, hcb2⟩ := Finset.mem_filter.mp hb₂
          have h1 := eq_succ_div_mul_of_div_ne hb1_0 hv.L_blk_pos fun h => hncb1 (h ▸ hcb1)
          have h2 := eq_succ_div_mul_of_div_ne hb2_0 hv.L_blk_pos fun h => hncb2 (h ▸ hcb2)
          dsimp only at heq; rw [h1, h2, heq]
      exact (by exact_mod_cast hle : (E2.card : ℝ≥0∞) ≤ _).trans
        (dt_card_le_toMeasurable_sum Q_cbE N_q p)
    have hE3 : (E3.card : ℝ≥0∞)
        ≤ ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_outE q) (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      have hle : E3.card ≤ ((Finset.range N_q).filter fun q => p ∈ Q_outE q).card := by
        refine Finset.card_le_card_of_injOn (fun b => (b - 1) / ap.L_blk) (fun b hb => ?_)
          (fun b₁ hb₁ b₂ hb₂ heq => ?_)
        · obtain ⟨hbR, hb0, hwb, hno, ho⟩ := Finset.mem_filter.mp hb
          have hne : (b - 1) / ap.L_blk ≠ b / ap.L_blk := fun h => hno (h ▸ ho)
          have hbeq := eq_succ_div_mul_of_div_ne hb0 hv.L_blk_pos hne
          have hbN : b < N_b := Finset.mem_range.mp hbR
          have hq_lt : (b - 1) / ap.L_blk < N_q := by
            have := Nat.div_le_div_right (c := ap.L_blk) (show b - 1 ≤ N_b by omega); omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hbeq ▸ hwb, hno⟩
        · obtain ⟨_, hb1_0, _, hno1, ho1⟩ := Finset.mem_filter.mp hb₁
          obtain ⟨_, hb2_0, _, hno2, ho2⟩ := Finset.mem_filter.mp hb₂
          have h1 := eq_succ_div_mul_of_div_ne hb1_0 hv.L_blk_pos fun h => hno1 (h ▸ ho1)
          have h2 := eq_succ_div_mul_of_div_ne hb2_0 hv.L_blk_pos fun h => hno2 (h ▸ ho2)
          dsimp only at heq; rw [h1, h2, heq]
      exact (by exact_mod_cast hle : (E3.card : ℝ≥0∞) ≤ _).trans
        (dt_card_le_toMeasurable_sum Q_outE N_q p)
    have hE4 : (E4.card : ℝ≥0∞) ≤ ENNReal.ofReal 1
        + ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
            * (((Rng.filter (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞) := by
      have h4eq : E4 = Rng.filter fun b => 0 < b
          ∧ ¬ (hystGood (fun i => ((Finset.Icc (i + 1 - win) i).filter
              (DevTightBadHost dep x tBase ap.δ_cb p)).card) ap.θ_h_lo ap.θ_h_hi (b - 1) = true)
          ∧ hystGood (fun i => ((Finset.Icc (i + 1 - win) i).filter
              (DevTightBadHost dep x tBase ap.δ_cb p)).card) ap.θ_h_lo ap.θ_h_hi b = true := by
        ext b; dsimp only [E4]; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [DevTightHostHyst]
      rw [h4eq]
      exact (hystCount_ennreal_le (DevTightBadHost dep x tBase ap.δ_cb p) hv.win_pos
        hv.θ_h_lo_pos hv.θ_h_le N_b).2
    have hE5 : (E5.card : ℝ≥0∞) ≤ ENNReal.ofReal 1
        + ENNReal.ofReal (1 / ((ap.θ_gp_hi - ap.θ_gp_lo + 1 : ℕ) : ℝ))
            * ∑ j ∈ Finset.range N_b,
                Set.indicator (Tm Q_gp j) (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      have h5eq : E5 = Rng.filter fun b => 0 < b
          ∧ ¬ (hystGood (fun i => ((Finset.Icc (i + 1 - win) i).filter
              (DevTightBadGp x t0 ap.z_g p)).card) ap.θ_gp_lo ap.θ_gp_hi (b - 1) = true)
          ∧ hystGood (fun i => ((Finset.Icc (i + 1 - win) i).filter
              (DevTightBadGp x t0 ap.z_g p)).card) ap.θ_gp_lo ap.θ_gp_hi b = true := by
        ext b; dsimp only [E5]; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [DevTightGpHyst]
      rw [h5eq]
      exact ((hystCount_ennreal_le (DevTightBadGp x t0 ap.z_g p) hv.win_pos
        hv.θ_gp_lo_pos hv.θ_gp_le N_b).2).trans
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (dt_card_le_toMeasurable_sum Q_gp N_b p) zero_le))
    have hE6 : (E6.card : ℝ≥0∞) ≤ ENNReal.ofReal 1
        + ENNReal.ofReal (1 / ((ap.θ_bias_hi - ap.θ_bias_lo + 1 : ℕ) : ℝ))
            * ∑ j ∈ Finset.range N_b,
                Set.indicator (Tm Q_bias j) (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      have h6eq : E6 = Rng.filter fun b => 0 < b
          ∧ ¬ (hystGood (fun i => ((Finset.Icc (i + 1 - win) i).filter
              (DevTightBadBias dep x t0 p)).card) ap.θ_bias_lo ap.θ_bias_hi (b - 1) = true)
          ∧ hystGood (fun i => ((Finset.Icc (i + 1 - win) i).filter
              (DevTightBadBias dep x t0 p)).card) ap.θ_bias_lo ap.θ_bias_hi b = true := by
        ext b; dsimp only [E6]; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [DevTightBiasHyst]
      rw [h6eq]
      exact ((hystCount_ennreal_le (DevTightBadBias dep x t0 p) hv.win_pos
        hv.θ_bias_lo_pos hv.θ_bias_le N_b).2).trans
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (dt_card_le_toMeasurable_sum Q_bias N_b p) zero_le))
    have hcard_u : ((Rng.filter fun b => 0 < b
          ∧ ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p (b - 1)
          ∧ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card : ℝ≥0∞)
        ≤ (E0.card : ℝ≥0∞) + (E1.card : ℝ≥0∞) + (E2.card : ℝ≥0∞) + (E3.card : ℝ≥0∞)
          + (E5.card : ℝ≥0∞) + (E6.card : ℝ≥0∞) + (E4.card : ℝ≥0∞) := by
      have hu : (Rng.filter fun b => 0 < b
            ∧ ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p (b - 1)
            ∧ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card
          ≤ E0.card + E1.card + E2.card + E3.card + E5.card + E6.card + E4.card := by
        have c0 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have c1 := Finset.card_union_le E1 (E2 ∪ (E3 ∪ (E4 ∪ (E5 ∪ E6))))
        have c2 := Finset.card_union_le E2 (E3 ∪ (E4 ∪ (E5 ∪ E6)))
        have c3 := Finset.card_union_le E3 (E4 ∪ (E5 ∪ E6))
        have c4 := Finset.card_union_le E4 (E5 ∪ E6)
        have c5 := Finset.card_union_le E5 E6
        omega
      exact_mod_cast hu
    have hE0' : (E0.card : ℝ≥0∞) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]; exact_mod_cast hE0
    have h4 : ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal 1 + ENNReal.ofReal 1 + ENNReal.ofReal 1
        = ENNReal.ofReal 4 := by
      rw [← ENNReal.ofReal_add zero_le_one zero_le_one,
        ← ENNReal.ofReal_add (by norm_num) zero_le_one,
        ← ENNReal.ofReal_add (by norm_num) zero_le_one]; norm_num
    calc _ ≤ ENNReal.ofReal 1 + RegTot p
            + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbE q) 1 p
            + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_outE q) 1 p
            + (ENNReal.ofReal 1 + ENNReal.ofReal (1 / ((ap.θ_gp_hi - ap.θ_gp_lo + 1 : ℕ) : ℝ))
                * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) 1 p)
            + (ENNReal.ofReal 1 + ENNReal.ofReal (1 / ((ap.θ_bias_hi - ap.θ_bias_lo + 1 : ℕ) : ℝ))
                * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_bias j) 1 p)
            + (ENNReal.ofReal 1 + ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
                * ((((Finset.range N_b).filter
                    (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞)) :=
          hcard_u.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (add_le_add hE0' hE1) hE2) hE3) hE5) hE6) hE4)
      _ = _ := by rw [← h4]; ac_rfl
  have hRegTot_int : ∫⁻ p, RegTot p ∂unifiedMeasure
      ≤ ENNReal.ofReal (regSum * (1 + fpHostSwRateMean * (L_reg + (N_b : ℝ) * L_step))) := by
    have hstep_all : ∀ (p : UnifiedSpace H R) (k : ℕ),
        tRegHi p k - tRegHi p 0 ≤ (k : ℝ) * L_step := fun p k => by
      induction k with
      | zero => simp
      | succ m ih =>
          have h1 := htReg_step_hi p m
          push_cast; linarith
    exact unified_devTightReg_bad_count_le dep x hv (by positivity)
      (fun p => (htReg_le p 0).trans (htReg_mono_hi p (Nat.zero_le N_b)))
      (fun p => by linarith [htReg_span p 0, hstep_all p N_b])
      (htRegLo_cd 0)
  have hNq_le : (N_q : ℝ) ≤ (N_b : ℝ) / (ap.L_blk : ℝ) + 1 := by
    have hLpos : (0 : ℝ) < (ap.L_blk : ℝ) := by exact_mod_cast hv.L_blk_pos
    have hdiv : ((N_b / ap.L_blk : ℕ) : ℝ) ≤ (N_b : ℝ) / (ap.L_blk : ℝ) :=
      (le_div_iff₀ hLpos).mpr (by exact_mod_cast Nat.div_mul_le_self N_b ap.L_blk)
    dsimp only [N_q]; push_cast; linarith
  have hCbE_sum : ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_cbE q)
      ≤ ENNReal.ofReal ((N_b : ℝ) * (p_cb / (ap.L_blk : ℝ)) + p_cb) := by
    calc ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_cbE q)
        ≤ ∑ _q ∈ Finset.range N_q, ENNReal.ofReal p_cb := Finset.sum_le_sum fun q _ => by
          by_cases hw : 2 * win + ap.L_blk + ap.s_skip ≤ (q + 1) * ap.L_blk + 1
          · have hq_lo : 2 * win + ap.s_skip ≤ q * ap.L_blk + 1 := by
              have : (q + 1) * ap.L_blk = q * ap.L_blk + ap.L_blk := by ring
              omega
            have hdiv_prev : ((q + 1) * ap.L_blk - 1) / ap.L_blk = q := by
              have h0 : (q + 1) * ap.L_blk = ap.L_blk * q + ap.L_blk := by ring
              have h1 : (q + 1) * ap.L_blk - 1 = ap.L_blk * q + (ap.L_blk - 1) := by
                have := hv.L_blk_pos; omega
              rw [h1, Nat.mul_add_div hv.L_blk_pos,
                Nat.div_eq_of_lt (show ap.L_blk - 1 < ap.L_blk by have := hv.L_blk_pos; omega),
                add_zero]
            have hsub : Q_cbE q ⊆ {p : UnifiedSpace H R |
                (∀ m ∈ Finset.Icc
                    (PathSample.hostRegime (extractHyper p.1) h
                      (tBase p ((q * ap.L_blk + 1 - win) - ap.s_skip)))
                    (PathSample.hostRegime (extractHyper p.1) h
                      (tBase p ((q * ap.L_blk + 1 - win) + W_ch - 1))),
                  (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
                    ≤ ap.z_cb * Real.sqrt (41 / 100))
                ∧ ¬ DevTightCbChunkGood tBase qPre win ap p q} := by
              intro p ⟨_, hreg, hncb⟩
              refine ⟨fun m hm => ?_, hncb⟩
              have hpos_b : 0 < (q + 1) * ap.L_blk := Nat.mul_pos (Nat.succ_pos q) hv.L_blk_pos
              have hcov := htReg_cov_cb_prev p ((q + 1) * ap.L_blk) hw hpos_b
              dsimp only at hcov; rw [hdiv_prev] at hcov
              obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
              exact (hreg m (Finset.mem_Icc.mpr
                ⟨(dt_hostRegime_mono h p hcov.1).trans hm1,
                  hm2.trans (dt_hostRegime_mono h p hcov.2)⟩)).1
            exact (measure_mono hsub).trans (devTight_cb_chunk_prob_le dep x hv htBase_m htBase_cd
              (fun p _ _ hik => (htBase_step p hik).1) q (by have := hv.win_pos; omega) (by omega))
          · have hemp : Q_cbE q = ∅ := by ext p; simp [Q_cbE, hw]
            rw [hemp, measure_empty]; exact zero_le
      _ = ENNReal.ofReal ((N_q : ℝ) * p_cb) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N_q, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((N_b : ℝ) * (p_cb / (ap.L_blk : ℝ)) + p_cb) :=
          ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_right hNq_le hpcb_nn; linarith [show
              ((N_b : ℝ) / (ap.L_blk : ℝ) + 1) * p_cb
              = (N_b : ℝ) * (p_cb / (ap.L_blk : ℝ)) + p_cb by ring])
  have hOutE_sum : ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_outE q)
      ≤ ENNReal.ofReal ((N_b : ℝ) * (p_out / (ap.L_blk : ℝ)) + p_out) := by
    calc ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_outE q)
        ≤ ∑ _q ∈ Finset.range N_q, ENNReal.ofReal p_out := Finset.sum_le_sum fun q _ => by
          by_cases hw : 2 * win + ap.L_blk + ap.s_skip ≤ (q + 1) * ap.L_blk + 1
          · have hq_lo : 2 * win + ap.s_skip ≤ q * ap.L_blk + 1 := by
              have : (q + 1) * ap.L_blk = q * ap.L_blk + ap.L_blk := by ring
              omega
            exact (measure_mono fun (p : UnifiedSpace H R) (hp : p ∈ Q_outE q) => hp.2).trans
              (devTight_out_chunk_prob_le x hv q (by omega))
          · have hemp : Q_outE q = ∅ := by ext p; simp [Q_outE, hw]
            rw [hemp, measure_empty]; exact zero_le
      _ = ENNReal.ofReal ((N_q : ℝ) * p_out) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N_q, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((N_b : ℝ) * (p_out / (ap.L_blk : ℝ)) + p_out) :=
          ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_right hNq_le hpout_nn; linarith [show
              ((N_b : ℝ) / (ap.L_blk : ℝ) + 1) * p_out
              = (N_b : ℝ) * (p_out / (ap.L_blk : ℝ)) + p_out by ring])
  have hGp_sum : ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_gp j)
      ≤ ENNReal.ofReal ((N_b : ℝ) * gpRate) := by
    calc ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_gp j)
        ≤ ∑ _j ∈ Finset.range N_b, ENNReal.ofReal gpRate := Finset.sum_le_sum fun j _ =>
          unified_devReportGP_gt_prob_le x j hv.z_g_pos (ht0_m j) fun θ ω₁ ω₂ hne =>
            ht0_cd j (θ, ω₁) (θ, ω₂) (fun _ _ => rfl) fun d hd =>
              hne d (by intro heq; subst heq; simp [isClockDevDynCoord] at hd)
      _ = ENNReal.ofReal ((N_b : ℝ) * gpRate) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N_b, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hBias_sum : ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_bias j)
      ≤ ENNReal.ofReal ((N_b : ℝ) * biasRate) := by
    calc ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_bias j)
        ≤ ∑ _j ∈ Finset.range N_b, ENNReal.ofReal biasRate := Finset.sum_le_sum fun j _ =>
          unified_devBiasEp_backlog_pos_prob_le dep x j hv.W_bias_pos hv.δ_grid_pos
            (ht0_m j) (ht0_cd j)
      _ = ENNReal.ofReal ((N_b : ℝ) * biasRate) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N_b, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hHost_int : ∫⁻ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞)
        ∂unifiedMeasure
      ≤ (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * hostRate + (1 + fpHostPausedLoad * ap.δ_cb / D_eff)) := by
    have h1 := unified_hostPaused_pos_blocks_lintegral_le h hv.D_pos hv.δ_cb_pos.le
      htBase_m htBase_cd htBase_step hf₀_m hf₀_ge N_b
    refine (le_of_eq (lintegral_congr fun p => ?_)).trans (h1.trans_eq ?_)
    · congr 1
    · congr 2; dsimp only [hostRate, D_eff]; ring
  have hm1 : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal 4 + RegTot p :=
    measurable_const.add hRegTot_m
  have hm2 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal 4 + RegTot p
        + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbE q) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    hm1.add (hm_sum Q_cbE N_q)
  have hm3 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal 4 + RegTot p
        + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbE q) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_outE q) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    hm2.add (hm_sum Q_outE N_q)
  have hm4 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal 4 + RegTot p
        + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbE q) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_outE q) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ENNReal.ofReal (1 / ((ap.θ_gp_hi - ap.θ_gp_lo + 1 : ℕ) : ℝ))
            * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    hm3.add (measurable_const.mul (hm_sum Q_gp N_b))
  have hm5 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal 4 + RegTot p
        + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbE q) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_outE q) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ENNReal.ofReal (1 / ((ap.θ_gp_hi - ap.θ_gp_lo + 1 : ℕ) : ℝ))
            * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) (1 : UnifiedSpace H R → ℝ≥0∞) p
        + ENNReal.ofReal (1 / ((ap.θ_bias_hi - ap.θ_bias_lo + 1 : ℕ) : ℝ))
            * ∑ j ∈ Finset.range N_b,
                Set.indicator (Tm Q_bias j) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    hm4.add (measurable_const.mul (hm_sum Q_bias N_b))
  calc ∫⁻ p, ((((Finset.range N_b).filter fun b => 0 < b
            ∧ ¬ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p (b - 1)
            ∧ DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b).card : ℕ) : ℝ≥0∞)
          ∂unifiedMeasure
      ≤ ∫⁻ p, ((ENNReal.ofReal 4 + RegTot p
            + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbE q) 1 p
            + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_outE q) 1 p
            + ENNReal.ofReal (1 / ((ap.θ_gp_hi - ap.θ_gp_lo + 1 : ℕ) : ℝ))
                * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_gp j) 1 p
            + ENNReal.ofReal (1 / ((ap.θ_bias_hi - ap.θ_bias_lo + 1 : ℕ) : ℝ))
                * ∑ j ∈ Finset.range N_b, Set.indicator (Tm Q_bias j) 1 p)
          + ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
              * ((((Finset.range N_b).filter
                  (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞))
          ∂unifiedMeasure := lintegral_mono hpt
    _ = (ENNReal.ofReal 4 + (∫⁻ p, RegTot p ∂unifiedMeasure)
          + ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_cbE q)
          + ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_outE q)
          + ENNReal.ofReal (1 / ((ap.θ_gp_hi - ap.θ_gp_lo + 1 : ℕ) : ℝ))
              * ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_gp j)
          + ENNReal.ofReal (1 / ((ap.θ_bias_hi - ap.θ_bias_lo + 1 : ℕ) : ℝ))
              * ∑ j ∈ Finset.range N_b, unifiedMeasure (Q_bias j))
        + ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
            * ∫⁻ p, ((((Finset.range N_b).filter
                (DevTightBadHost dep x tBase ap.δ_cb p)).card : ℕ) : ℝ≥0∞)
                ∂unifiedMeasure := by
        rw [lintegral_add_left hm5, lintegral_add_left hm4, lintegral_add_left hm3,
          lintegral_add_left hm2, lintegral_add_left hm1, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one,
          dt_lintegral_toMeasurable_sum Q_cbE N_q, dt_lintegral_toMeasurable_sum Q_outE N_q,
          lintegral_const_mul _ (hm_sum Q_gp N_b), dt_lintegral_toMeasurable_sum Q_gp N_b,
          lintegral_const_mul _ (hm_sum Q_bias N_b), dt_lintegral_toMeasurable_sum Q_bias N_b,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (ENNReal.ofReal 4
          + ENNReal.ofReal (regSum * (1 + fpHostSwRateMean * (L_reg + (N_b : ℝ) * L_step)))
          + ENNReal.ofReal ((N_b : ℝ) * (p_cb / (ap.L_blk : ℝ)) + p_cb)
          + ENNReal.ofReal ((N_b : ℝ) * (p_out / (ap.L_blk : ℝ)) + p_out)
          + ENNReal.ofReal (1 / ((ap.θ_gp_hi - ap.θ_gp_lo + 1 : ℕ) : ℝ))
              * ENNReal.ofReal ((N_b : ℝ) * gpRate)
          + ENNReal.ofReal (1 / ((ap.θ_bias_hi - ap.θ_bias_lo + 1 : ℕ) : ℝ))
              * ENNReal.ofReal ((N_b : ℝ) * biasRate))
        + ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
            * ((∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
              + ENNReal.ofReal ((N_b : ℝ) * hostRate
                  + (1 + fpHostPausedLoad * ap.δ_cb / D_eff))) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add le_rfl hRegTot_int) hCbE_sum) hOutE_sum)
          (mul_le_mul_of_nonneg_left hGp_sum zero_le))
          (mul_le_mul_of_nonneg_left hBias_sum zero_le))
          (mul_le_mul_of_nonneg_left hHost_int zero_le)
    _ = _ := by
        rw [mul_add (ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        set I0 := ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
          * ∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure
        have hre : ∀ a1 a2 a3 a4 a5 a6 a7 : ℝ≥0∞,
            (a1 + a2 + a3 + a4 + a5 + a6) + (I0 + a7)
            = I0 + (a1 + a2 + a3 + a4 + a5 + a6 + a7) := fun _ _ _ _ _ _ _ => by ac_rfl
        rw [hre, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; unfold devTightExitRate devTightExitConst
        dsimp only [D_eff, W_ch, regSum, p_cb, p_out, hostRate, gpRate, biasRate]; ring

end TightDevMainBounds

/-! ## Section 3: Speaker (`OutTightGood`) and Capture (`CapTightGood`) Specializations -/

section TightDevSpecializations

/-- Helper: `PathSample.outAt` depends only on `clockDev` coordinates. -/
theorem outAt_clockDev_only (dep : Deployment H R) (r : Fin R) (k : ℕ)
    {p₁ p₂ : UnifiedSpace H R}
    (hH : ∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) :
    PathSample.outAt (extractHyper p₁.1) (extractDyn p₁.2) dep r k
      = PathSample.outAt (extractHyper p₂.1) (extractDyn p₂.2) dep r k :=
  devTimeOf_clockDev_only dep (some (dep.device r)) hH hD
    (by unfold PathSample.devStartTime extractDyn extractDynCoord; dsimp only
        rw [hD (.devStartG (dep.device r)) trivial])

/-- Tight speaker-device window goodness predicate `OutTightGood` (drop-in upgrade of
`OutWindowGood`). -/
def OutTightGood (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (ap : DevTightParams)
    (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let B := dep.devBlockSize (some (dep.device r))
  let Δ_0 := Real.exp maxClockLogRate * |dep.speakerLead r|
  DevTightGood dep (some (dep.device r))
    (fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
    (fun q i => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B))
    (fun q k => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r
      (k + 1 - win - 2 * ap.L_blk - ap.s_skip) - Δ_0)
    (fun q k => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r (k + ap.L_blk) + Δ_0)
    (fun q j => PathSample.speakerPrePause (extractHyper q.1) (extractDyn q.2) dep r j)
    win ap p b

/-- Tight capture-device window goodness predicate `CapTightGood` (drop-in upgrade of
`CapWindowGood`). -/
def CapTightGood (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (ap : DevTightParams)
    (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let B := dep.devBlockSize none
  let D := (B : ℝ) / dep.rate
  let Δ_0 := Real.exp maxClockLogRate * D
  DevTightGood dep none
    (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep ((i + 1) * B - 1))
    (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B))
    (fun q k => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((k + 1 - win - 2 * ap.L_blk - ap.s_skip + 1) * B - 1) - Δ_0)
    (fun q k => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((k + ap.L_blk + 1) * B - 1) + Δ_0)
    (fun q j => PathSample.capturePrePause (extractHyper q.1) (extractDyn q.2) dep j)
    win ap p b

/-- Regime span `L_reg` for `OutTightGood` on speaker `r`. -/
def outTightRegSpan (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (ap : DevTightParams)
    (r : Fin R) : ℝ :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
  Real.exp maxClockLogRate * (((win + 3 * ap.L_blk + ap.s_skip : ℕ) : ℝ) * D)
    + 2 * (Real.exp maxClockLogRate * |dep.speakerLead r|)

/-- Regime span `L_reg` for `CapTightGood` on capture. -/
def capTightRegSpan (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (ap : DevTightParams) : ℝ :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let D := (dep.devBlockSize none : ℝ) / dep.rate
  Real.exp maxClockLogRate * (((win + 3 * ap.L_blk + ap.s_skip : ℕ) : ℝ) * D)
    + 2 * (Real.exp maxClockLogRate * D)

variable [DecidableEq H]

/-- **`OutTightGood` implies tight speaker `readAt` bound (`outTightGood_implies_readErr`).** -/
theorem outTightGood_implies_readErr (dep : Deployment H R) {knobs : UnifiedKnobs ℝ}
    {ap : DevTightParams} (r : Fin R)
    (hv : DevTightValid ap (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
    (hδ_gate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      Real.exp maxClockLogRate * ap.δ_cb + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D
        ≤ gateTol physRateBound win D)
    (hε_hi :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε_rep := devTightErrCore ap + (Real.exp (2 * maxClockLogRate) - 1) * |dep.speakerLead r|
      ε_rep ≤ devBiasTol knobs.biasTolFloor D (dep.speakerLead r))
    (hε_lo :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε_rep := devTightErrCore ap + (Real.exp (2 * maxClockLogRate) - 1) * |dep.speakerLead r|
      Real.exp maxClockLogRate * ap.δ_cb + ε_rep
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (dep.speakerLead r)))
    (p : UnifiedSpace H R) {stride b : ℕ} (hgood : OutTightGood dep knobs ap r p b)
    (slowRing : List (ℕ × ℝ)) :
    let w := unifiedWorld dep p
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize (some (dep.device r))
    let D := (B : ℝ) / dep.rate
    let ε_rep := devTightErrCore ap + (Real.exp (2 * maxClockLogRate) - 1) * |dep.speakerLead r|
    let ring := deviceRing (2 * win) (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
      (unifiedOutSafeRep dep knobs w r) b
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ ∀ k, b * B ≤ k → k < (b + 1) * B →
          |e.readAt dep.rate D k - (w.clock (dep.host r)).read ((w.speaker r).out k)|
            ≤ unifiedTightDevReadErr knobs D (dep.speakerLead r) ε_rep := by
  set win := 2 * (knobs.devWinHalf : ℕ) + 1
  set B := dep.devBlockSize (some (dep.device r))
  set D := (B : ℝ) / dep.rate
  set Δ_0 := Real.exp maxClockLogRate * |dep.speakerLead r|
  have htBase_mono : ∀ {i k : ℕ}, i ≤ k →
      PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i
        ≤ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r k := fun {i k} hik => by
    have hle : (((i * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        ≤ (((k * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) := by
      have : (i * B : ℕ) ≤ k * B := Nat.mul_le_mul_right B hik
      linarith [div_le_div_of_nonneg_right (show ((i * B : ℕ) : ℝ) ≤ ((k * B : ℕ) : ℝ) by
        exact_mod_cast this) dep.rate_pos.le]
    have h1 := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle).1
    have hnn : 0 ≤ Real.exp (-maxClockLogRate)
        * ((((k * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
          - (((i * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)
    unfold PathSample.requestAt; linarith
  have hmaj := devTightGood_imp_majority dep (some (dep.device r)) hv p
    (fun j => by
      unfold PathSample.speakerPrePause; dsimp only
      exact (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..)).trans
        (le_fifoMax (fun b' => PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
              b' (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b')) j))
    (fun j hj => by
      obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj
      have hdiff : |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * B)
          - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j| ≤ Δ_0 := by
        unfold PathSample.outAt PathSample.requestAt
        rcases le_total 0 (dep.speakerLead r) with hL | hL
        · have hle : (((j * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
              ≤ ((j * B : ℕ) : ℝ) / dep.rate := by linarith
          obtain ⟨h1, h2⟩ := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2)
            (extractRegular p.1 p.2) dep (some (dep.device r))
            (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle
          have hsub : ((j * B : ℕ) : ℝ) / dep.rate
              - (((j * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) = dep.speakerLead r := by ring
          rw [hsub] at h1 h2
          rw [abs_of_nonneg (by
            have := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le hL; linarith)]
          dsimp only [Δ_0]; rwa [abs_of_nonneg hL]
        · have hle : ((j * B : ℕ) : ℝ) / dep.rate
              ≤ (((j * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) := by linarith
          obtain ⟨h1, h2⟩ := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2)
            (extractRegular p.1 p.2) dep (some (dep.device r))
            (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle
          have hsub : (((j * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
              - ((j * B : ℕ) : ℝ) / dep.rate = -dep.speakerLead r := by ring
          rw [hsub] at h1 h2
          rw [abs_sub_comm, abs_of_nonneg (by
            have := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le (neg_nonneg.mpr hL); linarith)]
          dsimp only [Δ_0]; rwa [abs_of_nonpos hL]
      obtain ⟨hd1, hd2⟩ := abs_le.mp hdiff
      have hm1 := htBase_mono (show b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ j by omega)
      have hm2 := htBase_mono (show j ≤ b + ap.L_blk by omega)
      exact ⟨by linarith, by linarith⟩)
    hgood
  have hhost_eq : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  dsimp only at hmaj; rw [hhost_eq] at hmaj
  exact unifiedOutRead_tight_err_of_window dep p r (by have := hgood.1; omega)
    hδ_gate hε_hi hε_lo hmaj slowRing

/-- **`CapTightGood` implies tight capture `readAt` & clamped bound
(`capTightGood_implies_readErr`).** -/
theorem capTightGood_implies_readErr (dep : Deployment H R) {knobs : UnifiedKnobs ℝ}
    {ap : DevTightParams}
    (hv : DevTightValid ap (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize none : ℝ) / dep.rate))
    (hδ_gate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      Real.exp maxClockLogRate * ap.δ_cb + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D
        ≤ gateTol physRateBound win D)
    (hε_hi :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε_rep := devTightErrCore ap + (Real.exp (2 * maxClockLogRate) - 1) * D + 1 / dep.rate
      ε_rep ≤ devBiasTol knobs.biasTolFloor D (-D))
    (hε_lo :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε_rep := devTightErrCore ap + (Real.exp (2 * maxClockLogRate) - 1) * D + 1 / dep.rate
      Real.exp maxClockLogRate * ap.δ_cb + ε_rep
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (-D)))
    (p : UnifiedSpace H R) {stride b : ℕ} (hgood : CapTightGood dep knobs ap p b)
    (slowRing : List (ℕ × ℝ)) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    let ε_rep := devTightErrCore ap + (Real.exp (2 * maxClockLogRate) - 1) * D + 1 / dep.rate
    let ring := deviceRing (2 * win) (fun i => (w.clock dep.sender).read (w.source.handed i))
      (unifiedCapSafeRep dep knobs w) b
    let now := (w.clock dep.sender).read (w.source.handed b)
    let capErr := unifiedTightDevReadErr knobs D (-D) ε_rep + 1 / dep.rate
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ |e.readAt dep.rate D (b * B) - (w.clock dep.sender).read (w.source.capture (b * B))|
          ≤ capErr
      ∧ (w.source.kept b = true →
          |max (now - 2 * cfg.capBufDur) (min now (e.readAt dep.rate D (b * B)))
              - (w.clock dep.sender).read (w.source.capture (b * B))| ≤ capErr) := by
  set win := 2 * (knobs.devWinHalf : ℕ) + 1
  set B := dep.devBlockSize none
  set D := (B : ℝ) / dep.rate
  set Δ_0 := Real.exp maxClockLogRate * D
  have hBpos : 0 < B := dep.devBlockSize_pos none
  have hD0 : 0 ≤ D := hv.D_pos.le
  have hcap_mono := (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep).monotone
  have hmaj := devTightGood_imp_majority dep none hv p
    (fun j => by
      unfold PathSample.capturePrePause; dsimp only
      exact (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..)).trans
        (le_fifoMax (fun b' => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
            ((b' + 1) * B - 1)
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none b'
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((b' + 1) * B - 1))) j))
    (fun j hj => by
      obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj
      have hjb : j * B ≤ (j + 1) * B - 1 := by
        have : j * B + 1 ≤ (j + 1) * B := by nlinarith
        omega
      have hle_j : ((j * B : ℕ) : ℝ) / dep.rate ≤ (((j + 1) * B - 1 : ℕ) : ℝ) / dep.rate :=
        div_le_div_of_nonneg_right (by exact_mod_cast hjb) dep.rate_pos.le
      have hsub_le : (((j + 1) * B - 1 : ℕ) : ℝ) / dep.rate - ((j * B : ℕ) : ℝ) / dep.rate ≤ D := by
        have h1 : 1 ≤ (j + 1) * B := Nat.mul_pos (Nat.succ_pos j) hBpos
        rw [Nat.cast_sub h1]; dsimp only [D]; push_cast
        have := div_pos one_pos dep.rate_pos; linarith [show
          (((j : ℝ) + 1) * (B : ℝ) - 1) / dep.rate - (j : ℝ) * (B : ℝ) / dep.rate
          = (B : ℝ) / dep.rate - 1 / dep.rate by ring]
      have hdiff := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep none 0 hle_j).2
      have hdiff_le : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((j + 1) * B - 1)
          - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * B) ≤ Δ_0 :=
        hdiff.trans (mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le)
      have hm1 : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
            ((b + 1 - win - 2 * ap.L_blk - ap.s_skip + 1) * B - 1)
          ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((j + 1) * B - 1) :=
        hcap_mono (Nat.sub_le_sub_right (Nat.mul_le_mul_right B (by omega)) 1)
      have hm2 : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * B)
          ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              ((b + ap.L_blk + 1) * B - 1) :=
        hcap_mono (by
          have : (j + 1) * B - 1 ≤ (b + ap.L_blk + 1) * B - 1 :=
            Nat.sub_le_sub_right (Nat.mul_le_mul_right B (by omega)) 1
          omega)
      have hΔ0 : 0 ≤ Δ_0 := mul_nonneg (Real.exp_pos _).le hD0
      exact ⟨by linarith, by linarith⟩)
    hgood
  exact unifiedCapRead_tight_err_of_window dep p (by have := hgood.1; omega)
    hδ_gate hε_hi hε_lo hmaj slowRing

open Classical in
/-- **Full-prior tight speaker device-window bad-block & exit bounds
(`unified_outTight_bad_and_exit_lintegral_le`).** -/
theorem unified_outTight_bad_and_exit_lintegral_le (dep : Deployment H R) (knobs : UnifiedKnobs ℝ)
    {ap : DevTightParams} (r : Fin R)
    (hv : DevTightValid ap (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
    (N_b : ℕ) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
    let D_eff := D * Real.exp (-maxClockLogRate)
    let L_reg := outTightRegSpan dep knobs ap r
    let L_step := Real.exp maxClockLogRate * D
    let f₀ : UnifiedSpace H R → ℝ := fun p =>
      ((unifiedWorld dep p).speaker r).asked 0
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r 0
    (∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          ¬ OutTightGood dep knobs ap r p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devTightBadRate ap win D L_reg
            + devTightBadConst ap win D))
    ∧ (∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ OutTightGood dep knobs ap r p (b - 1)
            ∧ OutTightGood dep knobs ap r p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devTightExitRate ap win D L_step
            + devTightExitConst ap win D L_reg)) := by
  intro win D D_eff L_reg L_step f₀
  set B := dep.devBlockSize (some (dep.device r))
  set Δ_0 := Real.exp maxClockLogRate * |dep.speakerLead r|
  have hD0 : 0 ≤ D := hv.D_pos.le
  have hΔ0 : 0 ≤ Δ_0 := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hLreg_nn : 0 ≤ L_reg := by
    dsimp only [L_reg]; unfold outTightRegSpan
    have hD' : 0 ≤ (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := hD0
    positivity
  have hLstep_nn : 0 ≤ L_step := mul_nonneg (Real.exp_pos _).le hD0
  have htBase_step : ∀ p : UnifiedSpace H R, ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D)
        ≤ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r k
          - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i
      ∧ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r k
          - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i
        ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
    intro p i k hik
    have hle : (((i * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        ≤ (((k * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) := by
      have : (i * B : ℕ) ≤ k * B := Nat.mul_le_mul_right B hik
      linarith [div_le_div_of_nonneg_right (show ((i * B : ℕ) : ℝ) ≤ ((k * B : ℕ) : ℝ) by
        exact_mod_cast this) dep.rate_pos.le]
    have hdiff : (((k * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        - (((i * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) = ((k : ℝ) - (i : ℝ)) * D := by
      dsimp only [D, B]; push_cast; ring
    have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle
    rwa [hdiff] at hsb
  have hmono_req : ∀ (p : UnifiedSpace H R) {i k : ℕ}, i ≤ k →
      PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i
        ≤ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r k := fun p {i k} hik => by
    have h1 := (htBase_step p hik).1
    have hnn : 0 ≤ Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hik)) hD0)
    linarith
  have hhost_eq : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  let tBase : UnifiedSpace H R → ℕ → Time := fun q i =>
    PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i
  let t0 : UnifiedSpace H R → ℕ → Time := fun q i =>
    PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B)
  let tRegLo : UnifiedSpace H R → ℕ → Time := fun q k =>
    tBase q (k + 1 - win - 2 * ap.L_blk - ap.s_skip) - Δ_0
  let tRegHi : UnifiedSpace H R → ℕ → Time := fun q k => tBase q (k + ap.L_blk) + Δ_0
  have htReg_le : ∀ p b, tRegLo p b ≤ tRegHi p b := fun p b => by
    dsimp only [tRegLo, tRegHi, tBase]
    have hm := hmono_req p (show b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ b + ap.L_blk by omega)
    linarith
  have htReg_span : ∀ p b, tRegHi p b - tRegLo p b ≤ L_reg := fun p b => by
    dsimp only [tRegLo, tRegHi, tBase]
    have hhi := (htBase_step p (show b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ b + ap.L_blk by
      omega)).2
    have hidx : ((b + ap.L_blk : ℕ) : ℝ)
        - ((b + 1 - win - 2 * ap.L_blk - ap.s_skip : ℕ) : ℝ)
        ≤ ((win + 3 * ap.L_blk + ap.s_skip : ℕ) : ℝ) := by
      have : (b + ap.L_blk) - (b + 1 - win - 2 * ap.L_blk - ap.s_skip)
          ≤ win + 3 * ap.L_blk + ap.s_skip := by omega
      have hle : b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ b + ap.L_blk := by omega
      rw [← Nat.cast_sub hle]; exact_mod_cast this
    have hbd := hhi.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hidx hD0) (Real.exp_pos _).le)
    dsimp only [L_reg, Δ_0]; unfold outTightRegSpan; linarith
  have hf₀_m : Measurable f₀ :=
    ((unifiedWorld_measurableWorld dep).asked r 0).sub (measurable_requestAt dep r 0)
  have hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep (some (dep.device r)))) (tBase p 0) ≤ f₀ p := fun p => by
    rw [hhost_eq]
    exact backlog_hostPaused_tBase0_le (dep.host r) p (by
      unfold PathSample.speakerPrePause StreamingWorld.fifoMax
      exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..))
  have hOut_eq : OutTightGood dep knobs ap r
      = DevTightGood dep (some (dep.device r)) tBase t0 tRegLo tRegHi
          (fun p j => StreamingWorld.fifoMax (fun b' => tBase p b'
            + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep
                (some (dep.device r)) b' (tBase p b')) j) win ap := rfl
  rw [hOut_eq]
  refine ⟨?_, ?_⟩
  · exact unified_devTight_bad_lintegral_le dep (some (dep.device r))
      (tBase := tBase) (t0 := t0) (tRegLo := tRegLo) (tRegHi := tRegHi) hv hLreg_nn
      (fun b => measurable_requestAt dep r b)
      (fun b _ _ hH hD => requestAt_clockDev_only dep r b hH hD)
      htBase_step
      (fun b => (unifiedWorld_measurableWorld dep).out r (b * B))
      (fun b _ _ hH hD => outAt_clockDev_only dep r (b * B) hH hD)
      (fun b => (measurable_requestAt dep r _).sub measurable_const)
      (fun b => (measurable_requestAt dep r _).add measurable_const)
      (fun b _ _ hH hD => by dsimp only [tRegLo, tBase]; rw [requestAt_clockDev_only dep r _ hH hD])
      htReg_le htReg_span
      (fun p b hw => by
        set q := b / ap.L_blk; set a := q * ap.L_blk + 1 - win
        have hqm : q * ap.L_blk = ap.L_blk * q := mul_comm _ _
        have hq1 : ap.L_blk * q + b % ap.L_blk = b := Nat.div_add_mod b ap.L_blk
        have hq2 := Nat.mod_lt b hv.L_blk_pos
        dsimp only [tRegLo, tRegHi, tBase]
        have hm1 := hmono_req p (show b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ a - ap.s_skip by
          omega)
        have hm2 := hmono_req p (show a + (win + ap.L_blk - 1) - 1 ≤ b + ap.L_blk by
          have := hv.win_pos; omega)
        exact ⟨by linarith, by linarith⟩)
      hf₀_m hf₀_ge N_b
  · exact unified_devTight_exit_lintegral_le dep (some (dep.device r))
      (tBase := tBase) (t0 := t0) (tRegLo := tRegLo) (tRegHi := tRegHi) hv hLreg_nn hLstep_nn
      (fun b => measurable_requestAt dep r b)
      (fun b _ _ hH hD => requestAt_clockDev_only dep r b hH hD)
      htBase_step
      (fun b => (unifiedWorld_measurableWorld dep).out r (b * B))
      (fun b _ _ hH hD => outAt_clockDev_only dep r (b * B) hH hD)
      (fun b => (measurable_requestAt dep r _).sub measurable_const)
      (fun b => (measurable_requestAt dep r _).add measurable_const)
      (fun b _ _ hH hD => by dsimp only [tRegLo, tBase]; rw [requestAt_clockDev_only dep r _ hH hD])
      htReg_le htReg_span
      (fun p {a b} hab => by
        dsimp only [tRegLo, tBase]
        linarith [hmono_req p (show a + 1 - win - 2 * ap.L_blk - ap.s_skip
          ≤ b + 1 - win - 2 * ap.L_blk - ap.s_skip by omega)])
      (fun p {a b} hab => by
        dsimp only [tRegHi, tBase]
        linarith [hmono_req p (show a + ap.L_blk ≤ b + ap.L_blk by omega)])
      (fun p b => by
        dsimp only [tRegHi, tBase]
        have h1 := (htBase_step p (show b + ap.L_blk ≤ b + 1 + ap.L_blk by omega)).2
        have hdiff : ((b + 1 + ap.L_blk : ℕ) : ℝ) - ((b + ap.L_blk : ℕ) : ℝ) = 1 := by
          push_cast; ring
        rw [hdiff, one_mul] at h1; dsimp only [L_step]; linarith)
      (fun p b hw _ => by
        set q' := (b - 1) / ap.L_blk; set a' := q' * ap.L_blk + 1 - win
        have hqm : q' * ap.L_blk = ap.L_blk * q' := mul_comm _ _
        have hq1 : ap.L_blk * q' + (b - 1) % ap.L_blk = b - 1 := Nat.div_add_mod (b - 1) ap.L_blk
        have hq2 := Nat.mod_lt (b - 1) hv.L_blk_pos
        dsimp only [tRegLo, tRegHi, tBase]
        have hm1 := hmono_req p (show b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ a' - ap.s_skip by
          omega)
        have hm2 := hmono_req p (show a' + (win + ap.L_blk - 1) - 1 ≤ b + ap.L_blk by
          have := hv.win_pos; omega)
        exact ⟨by linarith, by linarith⟩)
      hf₀_m hf₀_ge N_b

open Classical in
/-- **Full-prior tight capture device-window bad-block & exit bounds
(`unified_capTight_bad_and_exit_lintegral_le`).** -/
theorem unified_capTight_bad_and_exit_lintegral_le (dep : Deployment H R) (knobs : UnifiedKnobs ℝ)
    {ap : DevTightParams}
    (hv : DevTightValid ap (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize none : ℝ) / dep.rate))
    (N_b : ℕ) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    let D_eff := D * Real.exp (-maxClockLogRate)
    let L_reg := capTightRegSpan dep knobs ap
    let L_step := Real.exp maxClockLogRate * D
    let f₀ : UnifiedSpace H R → ℝ := fun p =>
      (unifiedWorld dep p).source.handed 0
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B - 1)
    (∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          ¬ CapTightGood dep knobs ap p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((win : ℝ) / (ap.θ_h_lo : ℝ))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devTightBadRate ap win D L_reg
            + devTightBadConst ap win D))
    ∧ (∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ CapTightGood dep knobs ap p (b - 1)
            ∧ CapTightGood dep knobs ap p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devTightExitRate ap win D L_step
            + devTightExitConst ap win D L_reg)) := by
  intro win B D D_eff L_reg L_step f₀
  set Δ_0 := Real.exp maxClockLogRate * D
  have hBpos : 0 < B := dep.devBlockSize_pos none
  have hD0 : 0 ≤ D := hv.D_pos.le
  have hΔ0 : 0 ≤ Δ_0 := mul_nonneg (Real.exp_pos _).le hD0
  have hLreg_nn : 0 ≤ L_reg := by
    dsimp only [L_reg]; unfold capTightRegSpan
    have hD' : 0 ≤ (dep.devBlockSize none : ℝ) / dep.rate := hD0
    positivity
  have hLstep_nn : 0 ≤ L_step := mul_nonneg (Real.exp_pos _).le hD0
  have htBase_step : ∀ p : UnifiedSpace H R, ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D)
        ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((k + 1) * B - 1)
          - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((i + 1) * B - 1)
      ∧ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((k + 1) * B - 1)
          - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((i + 1) * B - 1)
        ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
    intro p i k hik
    have hle_n : (i + 1) * B - 1 ≤ (k + 1) * B - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right B (Nat.add_le_add_right hik 1)) 1
    have hle : (((i + 1) * B - 1 : ℕ) : ℝ) / dep.rate
        ≤ (((k + 1) * B - 1 : ℕ) : ℝ) / dep.rate :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle_n) dep.rate_pos.le
    have h1i : 1 ≤ (i + 1) * B := Nat.mul_pos (Nat.succ_pos i) hBpos
    have h1k : 1 ≤ (k + 1) * B := Nat.mul_pos (Nat.succ_pos k) hBpos
    have hdiff : (((k + 1) * B - 1 : ℕ) : ℝ) / dep.rate
        - (((i + 1) * B - 1 : ℕ) : ℝ) / dep.rate = ((k : ℝ) - (i : ℝ)) * D := by
      rw [Nat.cast_sub h1k, Nat.cast_sub h1i]; dsimp only [D]; push_cast; ring
    have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep none 0 hle
    rwa [hdiff] at hsb
  have hmono_cap : ∀ (p : UnifiedSpace H R) {i k : ℕ}, i ≤ k →
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((i + 1) * B - 1)
        ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((k + 1) * B - 1) :=
    fun p {i k} hik =>
      (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep).monotone
        (Nat.sub_le_sub_right (Nat.mul_le_mul_right B (Nat.add_le_add_right hik 1)) 1)
  let tBase : UnifiedSpace H R → ℕ → Time := fun q i =>
    PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep ((i + 1) * B - 1)
  let t0 : UnifiedSpace H R → ℕ → Time := fun q i =>
    PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B)
  let tRegLo : UnifiedSpace H R → ℕ → Time := fun q k =>
    tBase q (k + 1 - win - 2 * ap.L_blk - ap.s_skip) - Δ_0
  let tRegHi : UnifiedSpace H R → ℕ → Time := fun q k => tBase q (k + ap.L_blk) + Δ_0
  have htReg_le : ∀ p b, tRegLo p b ≤ tRegHi p b := fun p b => by
    dsimp only [tRegLo, tRegHi, tBase]
    have hm := hmono_cap p (show b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ b + ap.L_blk by omega)
    linarith
  have htReg_span : ∀ p b, tRegHi p b - tRegLo p b ≤ L_reg := fun p b => by
    dsimp only [tRegLo, tRegHi, tBase]
    have hhi := (htBase_step p (show b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ b + ap.L_blk by
      omega)).2
    have hidx : ((b + ap.L_blk : ℕ) : ℝ)
        - ((b + 1 - win - 2 * ap.L_blk - ap.s_skip : ℕ) : ℝ)
        ≤ ((win + 3 * ap.L_blk + ap.s_skip : ℕ) : ℝ) := by
      have : (b + ap.L_blk) - (b + 1 - win - 2 * ap.L_blk - ap.s_skip)
          ≤ win + 3 * ap.L_blk + ap.s_skip := by omega
      have hle : b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ b + ap.L_blk := by omega
      rw [← Nat.cast_sub hle]; exact_mod_cast this
    have hbd := hhi.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hidx hD0) (Real.exp_pos _).le)
    dsimp only [L_reg, Δ_0]; unfold capTightRegSpan; linarith
  have hf₀_m : Measurable f₀ :=
    ((unifiedWorld_measurableWorld dep).handed 0).sub (measurable_captureAt dep (B - 1))
  have hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep none)) (tBase p 0) ≤ f₀ p := fun p => by
    dsimp only [tBase]; simp only [zero_add, one_mul]
    exact backlog_hostPaused_tBase0_le dep.sender p (by
      change PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B - 1)
        ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((0 + 1) * B - 1)
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none 0
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((0 + 1) * B - 1))
      simp only [zero_add, one_mul]
      exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..))
  have hCap_eq : CapTightGood dep knobs ap
      = DevTightGood dep none tBase t0 tRegLo tRegHi
          (fun p j => StreamingWorld.fifoMax (fun b' => tBase p b'
            + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none b'
                (tBase p b')) j) win ap := rfl
  rw [hCap_eq]
  refine ⟨?_, ?_⟩
  · exact unified_devTight_bad_lintegral_le dep none
      (tBase := tBase) (t0 := t0) (tRegLo := tRegLo) (tRegHi := tRegHi) hv hLreg_nn
      (fun b => measurable_captureAt dep ((b + 1) * B - 1))
      (fun b _ _ hH hD => captureAt_clockDev_only dep ((b + 1) * B - 1) hH hD)
      htBase_step
      (fun b => measurable_captureAt dep (b * B))
      (fun b _ _ hH hD => captureAt_clockDev_only dep (b * B) hH hD)
      (fun b => (measurable_captureAt dep _).sub measurable_const)
      (fun b => (measurable_captureAt dep _).add measurable_const)
      (fun b _ _ hH hD => by dsimp only [tRegLo, tBase]; rw [captureAt_clockDev_only dep _ hH hD])
      htReg_le htReg_span
      (fun p b hw => by
        set q := b / ap.L_blk; set a := q * ap.L_blk + 1 - win
        have hqm : q * ap.L_blk = ap.L_blk * q := mul_comm _ _
        have hq1 : ap.L_blk * q + b % ap.L_blk = b := Nat.div_add_mod b ap.L_blk
        have hq2 := Nat.mod_lt b hv.L_blk_pos
        dsimp only [tRegLo, tRegHi, tBase]
        have hm1 := hmono_cap p (show b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ a - ap.s_skip by
          omega)
        have hm2 := hmono_cap p (show a + (win + ap.L_blk - 1) - 1 ≤ b + ap.L_blk by
          have := hv.win_pos; omega)
        exact ⟨by linarith, by linarith⟩)
      hf₀_m hf₀_ge N_b
  · exact unified_devTight_exit_lintegral_le dep none
      (tBase := tBase) (t0 := t0) (tRegLo := tRegLo) (tRegHi := tRegHi) hv hLreg_nn hLstep_nn
      (fun b => measurable_captureAt dep ((b + 1) * B - 1))
      (fun b _ _ hH hD => captureAt_clockDev_only dep ((b + 1) * B - 1) hH hD)
      htBase_step
      (fun b => measurable_captureAt dep (b * B))
      (fun b _ _ hH hD => captureAt_clockDev_only dep (b * B) hH hD)
      (fun b => (measurable_captureAt dep _).sub measurable_const)
      (fun b => (measurable_captureAt dep _).add measurable_const)
      (fun b _ _ hH hD => by dsimp only [tRegLo, tBase]; rw [captureAt_clockDev_only dep _ hH hD])
      htReg_le htReg_span
      (fun p {a b} hab => by
        dsimp only [tRegLo, tBase]
        linarith [hmono_cap p (show a + 1 - win - 2 * ap.L_blk - ap.s_skip
          ≤ b + 1 - win - 2 * ap.L_blk - ap.s_skip by omega)])
      (fun p {a b} hab => by
        dsimp only [tRegHi, tBase]
        linarith [hmono_cap p (show a + ap.L_blk ≤ b + ap.L_blk by omega)])
      (fun p b => by
        dsimp only [tRegHi, tBase]
        have h1 := (htBase_step p (show b + ap.L_blk ≤ b + 1 + ap.L_blk by omega)).2
        have hdiff : ((b + 1 + ap.L_blk : ℕ) : ℝ) - ((b + ap.L_blk : ℕ) : ℝ) = 1 := by
          push_cast; ring
        rw [hdiff, one_mul] at h1; dsimp only [L_step]; linarith)
      (fun p b hw _ => by
        set q' := (b - 1) / ap.L_blk; set a' := q' * ap.L_blk + 1 - win
        have hqm : q' * ap.L_blk = ap.L_blk * q' := mul_comm _ _
        have hq1 : ap.L_blk * q' + (b - 1) % ap.L_blk = b - 1 := Nat.div_add_mod (b - 1) ap.L_blk
        have hq2 := Nat.mod_lt (b - 1) hv.L_blk_pos
        dsimp only [tRegLo, tRegHi, tBase]
        have hm1 := hmono_cap p (show b + 1 - win - 2 * ap.L_blk - ap.s_skip ≤ a' - ap.s_skip by
          omega)
        have hm2 := hmono_cap p (show a' + (win + ap.L_blk - 1) - 1 ≤ b + ap.L_blk by
          have := hv.win_pos; omega)
        exact ⟨by linarith, by linarith⟩)
      hf₀_m hf₀_ge N_b

end TightDevSpecializations

end Unisono.Solutions.Adaptive.Unified
