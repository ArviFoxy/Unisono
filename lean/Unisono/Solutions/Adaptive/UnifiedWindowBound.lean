/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedOptimal
public import Unisono.Solutions.Adaptive.UnifiedRoughnessBound
public import Unisono.Solutions.Adaptive.UnifiedRegimes

/-!
# Window-Split End-to-End Cost Ceilings and Strict Baseline Separations on `UnifiedWorld`

Wires the sharp component bounds (`UnifiedPlayoutBound`, `UnifiedRoughnessBound`,
`UnifiedTailBound`, `UnifiedOptimal`) into an end-to-end **Good/Bad window-splitting** cost engine
for `unifiedSolution` on `UnifiedWorld`:

1. **All-order time-uniform target moments (`Section 1`):**
   - `unifiedTargetPowMoment k`: closed-form `k`-th moment ceiling for `targetLatencyAt`.
   - `unifiedWorld_accruedFrames_target_pow_lintegral_le`: proves
     `∫⁻ p, accruedFrames (target^k) T ≤ unifiedTargetPowMoment k * (T + exp κ / dep.rate)`
     for every `k : ℕ` (`k = 1` mean, `k = 2` variance, `k = 4` Cauchy–Schwarz Bad-frame tail).
2. **Integrated Good/Bad window-split ceiling (`Section 2`):**
   - Splits capture frames into `GoodFrame n p` (charging sharp estimation/LQR/ERM bounds
     `S_good`, `L_good`, `T_good`) and `¬ GoodFrame n p` (probability `≤ p_bad`, charging hard
     caps `L_hard` multiplied by `p_bad` and Cauchy–Schwarz target tail `2 * √(e² p_bad M₄)`).
   - Splits output roughness via `UnifiedRoughnessBound` into continuous-triple LQR pace-change
     rate `P_rate`, smooth clock-wander Lipschitz rate `O(R / 10¹⁰)`, and jump-boundary rate
     `unifiedJumpRoughCap * λ_disc`.
   - Proves `unifiedSolution_avgExpectedCost_le_window`.
3. **Non-triviality, formal `Silence` refutation, and baseline separation wrappers (`Section 3`):**
   - `unifiedSolution_nonTrivial_optimal_refutes_silence_of_upper`: proves BOTH
     `UnifiedOptimalWithin` for `unifiedSolution` AND `¬ UnifiedOptimalWithin` for
     `CodedSolution.silence` on the exact same certificate whenever `2 * U < silenceFloor`.
   - `unifiedSolution_strictly_beats_baseline_of_upper`: strict `<` end-to-end cost separation
     against any baseline lower bound `F_base` (`Silence`, `TargetBlind`, `UnifiedHandoverOnly`,
     `Star`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: All-order time-uniform accrued target-moment bounds on `UnifiedWorld` -/

section TargetPowMoments

variable [DecidableEq H]

/-- Closed-form `k`-th moment ceiling for `targetLatencyAt` on `UnifiedWorld`:
`exp (k * (log (1 / 20) + 1 / 2) + (k * 7 / 20)² / 2)`. -/
def unifiedTargetPowMoment (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2) + ((k : ℝ) * (7 / 20)) ^ 2 / 2)

omit [DecidableEq H] in
theorem unifiedTargetPowMoment_pos (k : ℕ) : 0 < unifiedTargetPowMoment k :=
  Real.exp_pos _

private theorem measurable_targetPowMajorant (dep : Deployment H R) (k : ℕ) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
        ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
          + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n)))))
          * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
            - (unifiedWorld dep p).source.capture n)
      else 0 := by
  have hts : ∀ f : ℕ → UnifiedSpace H R → ℝ≥0∞,
      (fun p => ∑' n, f n p) = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s, f n p :=
    fun _ => funext fun _ => tsum_eq_iSup_sum
  rw [hts]
  refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
  have hcap_m : Measurable fun p : UnifiedSpace H R => (unifiedWorld dep p).source.capture n :=
    (unifiedWorld_measurableWorld dep).capture n
  have hcap1_m : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).source.capture (n + 1) :=
    (unifiedWorld_measurableWorld dep).capture (n + 1)
  have hreg_m : Measurable fun p : UnifiedSpace H R =>
      PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n) := by
    unfold PathSample.targetRegime PathSample.targetSwRate PathSample.logNorm regimeIdx
    have hsw : Measurable fun p : UnifiedSpace H R =>
        Real.exp (Real.log (1 / 600) + 1 * p.1 .swTargetRateG)
          * (unifiedWorld dep p).source.capture n :=
      (Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul continuous_id))).measurable.comp
          ((measurable_pi_apply HyperCoord.swTargetRateG).comp measurable_fst) |>.mul hcap_m
    have hpath : Measurable fun q : (UnifiedSpace H R) × Time =>
        (extractHyper q.1.1 .swTargetCells) q.2 := by
      have hm1 : Measurable fun q : (UnifiedSpace H R) × Time =>
          (q.1.1 .swTargetCells, q.2) :=
        ((measurable_pi_apply HyperCoord.swTargetCells).comp
          (measurable_fst.comp measurable_fst)).prodMk measurable_snd
      exact Unisono.Spec.UnifiedWorld.measurable_pausedPath_uncurry.comp hm1
    exact Int.measurable_floor.comp (hpath.comp (measurable_id.prodMk hsw))
  have hparam_m : Measurable fun p : UnifiedSpace H R =>
      p.1 (.targetRegimeParam 0
        (PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n))) := by
    have hpair : Measurable fun q : ℤ × UnifiedSpace H R =>
        q.2.1 (.targetRegimeParam 0 q.1) :=
      measurable_from_prod_countable_right fun m =>
        (measurable_pi_apply (HyperCoord.targetRegimeParam 0 m)).comp measurable_fst
    exact hpair.comp (hreg_m.prodMk measurable_id)
  refine Measurable.ite (measurableSet_lt hcap_m measurable_const) ?_ measurable_const
  exact ((Real.continuous_exp.comp (continuous_const.add
      (continuous_const.mul continuous_id))).measurable.comp hparam_m).ennreal_ofReal.mul
    ((hcap1_m.sub hcap_m).ennreal_ofReal)

/-- **All-order time-uniform `unifiedMeasure` expectation of accrued `(w.target n) ^ k`:**
valid for every `k : ℕ`, every `dep : Deployment H R`, and every horizon `T : Time`. -/
theorem unifiedWorld_accruedFrames_target_pow_lintegral_le (dep : Deployment H R) (k : ℕ)
    (T : Time) :
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ k)) T
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (unifiedTargetPowMoment k)
          * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ k)) T
      ≤ ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
          ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1)
                ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0 := fun p => by
    unfold World.accruedFrames
    refine tsum_le_tsum fun n => ?_
    split_ifs with hlt
    · gcongr
      refine ENNReal.ofReal_le_ofReal ?_
      set t := (unifiedWorld dep p).source.capture n
      have hpos := PathSample.targetLatencyAt_pos (extractHyper p.1) t
      have hbase : PathSample.targetLatencyAt (extractHyper p.1) t
          ≤ Real.exp ((Real.log (1 / 20) + 1 / 2)
            + (7 / 20) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) := by
        unfold PathSample.targetLatencyAt PathSample.logNorm
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hgp : |PathSample.targetGP (extractHyper p.1) t| ≤ 1 := by
          unfold PathSample.targetGP
          exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ t
        have hs0 := sigmoid_pos (extractHyper p.1 (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper p.1) t)))
        have hs1 := sigmoid_lt_one (extractHyper p.1 (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper p.1) t)))
        have h1 := (abs_le.mp hgp).2
        have hmul : (1 / 2 : ℝ) * sigmoid (extractHyper p.1 (.targetRegimeParam 1
              (PathSample.targetRegime (extractHyper p.1) t)))
            * PathSample.targetGP (extractHyper p.1) t ≤ 1 / 2 := by nlinarith
        change Real.log (1 / 20) + 7 / 20 * p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1) t)) + _ ≤ _
        linarith
      have hpow := pow_le_pow_left₀ hpos.le hbase k
      have hexpk : Real.exp ((Real.log (1 / 20) + 1 / 2)
            + (7 / 20) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) ^ k
          = Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      exact hpow.trans_eq hexpk
    · exact le_rfl
  let G : TargetBaseSpace H R × NonTargetSpace H R → ℝ≥0∞ := fun q =>
    let p0 := splitTargetEquiv.symm (zeroTargetBase, q.2)
    let w0 := unifiedWorld dep p0
    ∑' n : ℕ, if w0.source.capture n < T then
      ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
        + ((k : ℝ) * (7 / 20)) * q.1 ⟨.targetRegimeParam 0
          (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩))
        * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
    else 0
  have hG_eq : ∀ p : UnifiedSpace H R,
      (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
        ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
          + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n)))))
          * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
            - (unifiedWorld dep p).source.capture n)
      else 0) = G (splitTargetEquiv p) := fun p => by
    set q := splitTargetEquiv p
    set p0 := splitTargetEquiv.symm (zeroTargetBase, q.2)
    have hps : p = splitTargetEquiv.symm (q.1, q.2) := (splitTargetEquiv.symm_apply_apply p).symm
    have hsame := unifiedWorld_sameExceptTarget dep q.1 zeroTargetBase q.2
    have hcap_eq : ∀ n, (unifiedWorld dep p).source.capture n
        = (unifiedWorld dep p0).source.capture n := fun n => by
      rw [hps]; exact congrFun (congrArg CaptureDevice.capture hsame.source) n
    have hreg_eq : ∀ t, PathSample.targetRegime (extractHyper p.1) t
        = PathSample.targetRegime (extractHyper p0.1) t := fun t => by
      unfold PathSample.targetRegime PathSample.targetSwRate
      have h1 : extractHyper p.1 .swTargetCells = extractHyper p0.1 .swTargetCells := by
        rw [hps]; rfl
      have h2 : extractHyper p.1 .swTargetRateG = extractHyper p0.1 .swTargetRateG := by
        rw [hps]; rfl
      rw [h1, h2]
    dsimp only [G]
    refine tsum_congr fun n => ?_
    rw [hcap_eq n, hcap_eq (n + 1), hreg_eq]
    split_ifs
    · congr 4
    · rfl
  have hG_meas_slice : ∀ rem : NonTargetSpace H R, ∀ n : ℕ,
      Measurable fun tb : TargetBaseSpace H R =>
        let p0 := splitTargetEquiv.symm (zeroTargetBase, rem)
        let w0 := unifiedWorld dep p0
        if w0.source.capture n < T then
          ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * tb ⟨.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩))
            * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
        else 0 := fun rem n => by
    dsimp only
    split_ifs
    · exact ((Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul continuous_id))).measurable.comp
        (measurable_pi_apply _)).ennreal_ofReal.mul measurable_const
    · exact measurable_const
  have hG_meas : Measurable G := by
    have hEq : G = (fun p : UnifiedSpace H R =>
        ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
          ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1)
                ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0) ∘ splitTargetEquiv.symm := funext fun q => by
      have h1 := hG_eq (splitTargetEquiv.symm q)
      rw [splitTargetEquiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hEq]
    exact (measurable_targetPowMajorant dep k T).comp splitTargetEquiv.symm.measurable
  have hmgf_tb : ∀ m : ℤ,
      ∫⁻ tb : TargetBaseSpace H R,
          ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * tb ⟨.targetRegimeParam 0 m, trivial⟩))
          ∂targetBaseMeasure
        = ENNReal.ofReal (unifiedTargetPowMoment k) := fun m => by
    let c0 : {c : HyperCoord H R // isTargetBaseCoord c} := ⟨.targetRegimeParam 0 m, trivial⟩
    have hlaw : Measure.map (fun tb : TargetBaseSpace H R => tb c0)
        targetBaseMeasure = gaussianReal 0 1 := by
      unfold targetBaseMeasure
      exact (measurePreserving_eval_infinitePi _ c0).map_eq
    set f : ℝ → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2) + ((k : ℝ) * (7 / 20)) * x))
    have hfm : Measurable f := by unfold f; fun_prop
    have hmap := lintegral_map hfm (measurable_pi_apply c0) (μ := targetBaseMeasure)
    rw [hlaw] at hmap
    rw [← hmap]
    have hrew : ∀ x : ℝ, f x = ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)))
        * ENNReal.ofReal (Real.exp (((k : ℝ) * (7 / 20)) * x)) := fun x => by
      dsimp only [f]
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint : Integrable (fun x : ℝ => Real.exp (((k : ℝ) * (7 / 20)) * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    have hval := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) ((k : ℝ) * (7 / 20))
    unfold mgf at hval
    simp only [NNReal.coe_one, zero_mul, zero_add, one_mul, id_eq] at hval
    rw [hval, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    rfl
  have hinner : ∀ rem : NonTargetSpace H R,
      ∫⁻ tb : TargetBaseSpace H R, G (tb, rem) ∂targetBaseMeasure
        ≤ ENNReal.ofReal (unifiedTargetPowMoment k)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := fun rem => by
    set p0 := splitTargetEquiv.symm (zeroTargetBase, rem)
    set w0 := unifiedWorld dep p0
    dsimp only [G]
    rw [lintegral_tsum fun n => (hG_meas_slice rem n).aemeasurable]
    calc ∑' n : ℕ, ∫⁻ tb : TargetBaseSpace H R,
            (if w0.source.capture n < T then
              ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
                + ((k : ℝ) * (7 / 20)) * tb ⟨.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩))
                * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
            else 0) ∂targetBaseMeasure
        = ∑' n : ℕ, ENNReal.ofReal (unifiedTargetPowMoment k)
            * (if w0.source.capture n < T then
                ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n) else 0) := by
            refine tsum_congr fun n => ?_
            split_ifs
            · rw [lintegral_mul_const _ (by
                  exact ((Real.continuous_exp.comp (continuous_const.add
                    (continuous_const.mul continuous_id))).measurable.comp
                    (measurable_pi_apply _)).ennreal_ofReal),
                hmgf_tb]
            · simp
      _ = ENNReal.ofReal (unifiedTargetPowMoment k)
            * ∑' n : ℕ, (if w0.source.capture n < T then
                ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n) else 0) :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (unifiedTargetPowMoment k)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
            gcongr; exact unifiedWorld_frameSpan_le dep p0 T
  calc ∫⁻ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ k)) T ∂unifiedMeasure
      ≤ ∫⁻ p : UnifiedSpace H R, G (splitTargetEquiv p) ∂unifiedMeasure :=
          lintegral_mono fun p => (hpt p).trans_eq (hG_eq p)
    _ = ∫⁻ q : TargetBaseSpace H R × NonTargetSpace H R, G q
          ∂(targetBaseMeasure.prod nonTargetMeasure) := by
          rw [← measurePreserving_splitTargetEquiv.map_eq,
            lintegral_map hG_meas splitTargetEquiv.measurable]
    _ = ∫⁻ rem : NonTargetSpace H R, (∫⁻ tb : TargetBaseSpace H R, G (tb, rem) ∂targetBaseMeasure)
          ∂nonTargetMeasure := MeasureTheory.lintegral_prod_symm G hG_meas.aemeasurable
    _ ≤ ∫⁻ _rem : NonTargetSpace H R,
          (ENNReal.ofReal (unifiedTargetPowMoment k)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)) ∂nonTargetMeasure :=
          lintegral_mono hinner
    _ = ENNReal.ofReal (unifiedTargetPowMoment k)
          * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
          rw [lintegral_const, measure_univ, mul_one]

end TargetPowMoments

/-! ## Section 2: Good/Bad Window-Split End-to-End Cost Ceiling on `UnifiedWorld` -/

section WindowSplitCeiling

variable [DecidableEq H]

/-- **Good/Bad window-split end-to-end cost ceiling for `unifiedSolution` on `UnifiedWorld`:**
charges sharp estimation/LQR/ERM bounds `(S_good, L_good, T_good)` on Good frames, hard caps
multiplied by `p_bad` + Cauchy–Schwarz target tail on Bad frames, Lipschitz + LQR pace-change +
jump-boundary roughness, and sharp mute/discontinuity rates! -/
def unifiedWindowCeiling (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ)
    (S_good L_good T_good p_bad P_rate μ lamDisc : ℝ) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  let e2 := Real.exp (2 * maxClockLogRate)
  (c.sync : ℝ≥0∞) * ENNReal.ofReal (S_good + e2 * p_bad * (2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal (L_good + unifiedTargetPowMoment 1 + e2 * p_bad * L)
    + (c.tracking : ℝ≥0∞)
        * ENNReal.ofReal (T_good + e2 * p_bad * (2 * L ^ 2)
          + 2 * Real.sqrt (e2 * p_bad * unifiedTargetPowMoment 4))
    + (c.roughness : ℝ≥0∞)
        * ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate) * P_rate
          + 200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * ((R : ℝ) / 10 ^ 10)
          + unifiedJumpRoughCap dep u * lamDisc)
    + (c.missed : ℝ≥0∞)
        * ENNReal.ofReal (((Real.exp (2 * maxClockLogRate) - 1 + u) + 4 * μ) * rOut)
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal lamDisc

omit [DecidableEq H] in
theorem unifiedWindowCeiling_lt_top (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (S_good L_good T_good p_bad P_rate μ lamDisc : ℝ) :
    unifiedWindowCeiling dep lookahead c u adaptTime ermWindow
        S_good L_good T_good p_bad P_rate μ lamDisc < ⊤ := by
  unfold unifiedWindowCeiling
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

/-- Helper: expected accrued capture-time spent in Bad frames `¬ GoodFrame n p` up to `T ≥ 0`
is bounded linearly by `exp (2κ) * p_bad * T + O(1)`. -/
private theorem badFrames_span_lintegral_le (dep : Deployment H R)
    {GoodFrame : ℕ → UnifiedSpace H R → Prop}
    (hmG : ∀ n, MeasurableSet {p | GoodFrame n p})
    {p_bad : ℝ} (hp0 : 0 ≤ p_bad)
    (hbad : ∀ n, unifiedMeasure {p | ¬ GoodFrame n p} ≤ ENNReal.ofReal p_bad)
    {T : Time} (hT : 0 ≤ T) :
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p) T ∂unifiedMeasure
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad) * ENNReal.ofReal T
        + ENNReal.ofReal (2 * Real.exp maxClockLogRate * p_bad / dep.rate) := by
  set N : ℕ := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ + 1
  have hrp : 0 < dep.rate := dep.rate_pos
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames
        (fun n => Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p) T
      ≤ ∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p := fun p => by
    unfold World.accruedFrames
    have hsupp : ∀ n : ℕ, n ∉ Finset.range N →
        (if (unifiedWorld dep p).source.capture n < T then
          Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0) = 0 := fun n hn => by
      rw [Finset.mem_range, not_lt] at hn
      have hge : ¬ (unifiedWorld dep p).source.capture n < T := fun hlt => by
        have hbd := unifiedWorld_capture_lt_bound dep p hlt
        have hN : dep.rate * Real.exp maxClockLogRate * T ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [hge]
    rw [tsum_eq_sum hsupp]
    refine Finset.sum_le_sum fun n _ => ?_
    have hdt : (unifiedWorld dep p).source.capture (n + 1) - (unifiedWorld dep p).source.capture n
        ≤ Real.exp maxClockLogRate / dep.rate := by
      have h := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
      have hc : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
      rw [hc, mul_one_div] at h; exact h
    by_cases hG : GoodFrame n p
    · have hind : Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p = 0 :=
        Set.indicator_of_notMem (by simp [hG]) _
      simp [hind]
    · have hind : Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p = 1 :=
        Set.indicator_of_mem hG _
      rw [hind, mul_one, one_mul]
      split_ifs
      · exact ENNReal.ofReal_le_ofReal hdt
      · exact zero_le
  calc ∫⁻ p, (unifiedWorld dep p).accruedFrames
          (fun n => Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p) T ∂unifiedMeasure
      ≤ ∫⁻ p, (∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p) ∂unifiedMeasure :=
          lintegral_mono hpt
    _ = ∑ n ∈ Finset.range N, ∫⁻ p,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure :=
          lintegral_finsetSum _ fun n _ =>
            measurable_const.mul (measurable_const.indicator (hmG n).compl)
    _ = ∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * unifiedMeasure {q | ¬ GoodFrame n q} := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_indicator_one (hmG n).compl
    _ ≤ ∑ _n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ENNReal.ofReal p_bad :=
          Finset.sum_le_sum fun n _ => mul_le_mul_right (hbad n) _
    _ = (N : ℝ≥0∞)
          * (ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ENNReal.ofReal p_bad) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad) * ENNReal.ofReal T
          + ENNReal.ofReal (2 * Real.exp maxClockLogRate * p_bad / dep.rate) := by
          have hN_le : (N : ℝ) ≤ dep.rate * Real.exp maxClockLogRate * T + 2 := by
            have h1 := (Nat.ceil_lt_add_one (show 0 ≤ dep.rate * Real.exp maxClockLogRate * T by
              positivity)).le
            have h2 : (N : ℝ) = (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℝ) + 1 := by
              dsimp only [N]; push_cast; rfl
            linarith
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (N : ℝ) * (Real.exp maxClockLogRate / dep.rate * p_bad)
              ≤ (dep.rate * Real.exp maxClockLogRate * T + 2)
                  * (Real.exp maxClockLogRate / dep.rate * p_bad) :=
                mul_le_mul_of_nonneg_right hN_le (by positivity)
            _ = Real.exp (2 * maxClockLogRate) * p_bad * T
                  + 2 * Real.exp maxClockLogRate * p_bad / dep.rate := by
                rw [show 2 * maxClockLogRate = maxClockLogRate + maxClockLogRate by ring,
                  Real.exp_add]
                field_simp [hrp.ne']

/-- **Window-split integrated `avgExpectedCost` upper bound for `unifiedSolution` on
`UnifiedWorld`:** combines sharp Good-frame estimation/LQR/ERM accuracy, Bad-frame Cauchy–Schwarz
truncation, Lipschitz + LQR pace-change + jump-boundary roughness, and mute/discontinuity rates into
a single closed-form `unifiedWindowCeiling`. -/
theorem unifiedSolution_avgExpectedCost_le_window [Countable H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 < adaptTime) (ermWindow : ℕ)
    {GoodFrame : ℕ → UnifiedSpace H R → Prop}
    (hmG : ∀ n, MeasurableSet {p | GoodFrame n p})
    {S_good L_good T_good p_bad P_rate μ lamDisc : ℝ}
    (hS0 : 0 ≤ S_good) (hL0 : 0 ≤ L_good) (hT0 : 0 ≤ T_good) (hp0 : 0 ≤ p_bad)
    (hP0 : 0 ≤ P_rate) (_hμ0 : 0 ≤ μ) (hlam0 : 0 ≤ lamDisc)
    (hbad : ∀ n, unifiedMeasure {p | ¬ GoodFrame n p} ≤ ENNReal.ofReal p_bad)
    (hgood_sync : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal T_good)
    (hpace : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal P_rate)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt
            ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
              (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal lamDisc) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ unifiedWindowCeiling dep lookahead c u adaptTime ermWindow
          S_good L_good T_good p_bad P_rate μ lamDisc := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  set e2 := Real.exp (2 * maxClockLogRate)
  set s0 := Real.exp maxClockLogRate / dep.rate
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow
  have hrp : 0 < dep.rate := dep.rate_pos
  have hrOut_nn : 0 ≤ rOut := by positivity
  have hs0_nn : 0 ≤ s0 := by positivity
  have he2_ge1 : 1 ≤ e2 := Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  -- Auxiliary `longRun` terms.
  set fSpan : Time → ℝ≥0∞ := fun T => ENNReal.ofReal (T + s0)
  set badInd : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p
  set fBad : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames (fun n => badInd n p) T ∂unifiedMeasure
  set fTgt1 : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T ∂unifiedMeasure
  set fTgt4 : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)) T ∂unifiedMeasure
  set fPace : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T
      ∂unifiedMeasure
  set fLipOut : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
      * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure
  set fOut : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
      ∂unifiedMeasure
  set fDisc : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
      ∂unifiedMeasure
  -- Monotonicity and `longRun` bounds for each primitive term.
  have hspan_lr : longRun fSpan ≤ 1 := by
    refine longRun_le_of_nat_bound (fun _ _ h => ENNReal.ofReal_le_ofReal (by linarith))
      (C := ENNReal.ofReal (1 + s0)) ENNReal.ofReal_ne_top fun N => ?_
    rw [show (N : ℝ) + 1 + s0 = (N : ℝ) + (1 + s0) by ring,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast, one_mul]
  have hbad_lr : longRun fBad ≤ ENNReal.ofReal (e2 * p_bad) := by
    have hmono : Monotone fBad := fun T₁ T₂ h12 => lintegral_mono fun p =>
      World.accruedFrames_monotone _ _ h12
    refine longRun_le_of_nat_bound hmono
      (C := ENNReal.ofReal (e2 * p_bad + 2 * Real.exp maxClockLogRate * p_bad / dep.rate))
      ENNReal.ofReal_ne_top fun N => ?_
    refine (badFrames_span_lintegral_le dep hmG hp0 hbad (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast, mul_add,
      ENNReal.ofReal_one, mul_one, add_assoc,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have htgt1_lr : longRun fTgt1 ≤ ENNReal.ofReal (unifiedTargetPowMoment 1) := by
    have hmono : Monotone fTgt1 := fun _ _ h => lintegral_mono fun _ =>
      World.accruedFrames_monotone _ _ h
    refine longRun_le_of_nat_bound hmono
      (C := ENNReal.ofReal (unifiedTargetPowMoment 1) * ENNReal.ofReal (1 + s0))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
    have h1 := unifiedWorld_accruedFrames_target_pow_lintegral_le dep 1 ((N : ℝ) + 1)
    simp only [pow_one] at h1
    refine h1.trans_eq ?_
    rw [show (N : ℝ) + 1 + s0 = (N : ℝ) + (1 + s0) by ring,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast, mul_add]
  have htgt4_lr : longRun fTgt4 ≤ ENNReal.ofReal (unifiedTargetPowMoment 4) := by
    have hmono : Monotone fTgt4 := fun _ _ h => lintegral_mono fun _ =>
      World.accruedFrames_monotone _ _ h
    refine longRun_le_of_nat_bound hmono
      (C := ENNReal.ofReal (unifiedTargetPowMoment 4) * ENNReal.ofReal (1 + s0))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
    refine (unifiedWorld_accruedFrames_target_pow_lintegral_le dep 4 ((N : ℝ) + 1)).trans_eq ?_
    rw [show (N : ℝ) + 1 + s0 = (N : ℝ) + (1 + s0) by ring,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast, mul_add]
  have hout_lr : longRun fOut ≤ ENNReal.ofReal rOut := by
    have hmono : Monotone fOut := fun _ _ h => lintegral_mono fun _ =>
      World.accruedOutputs_monotone _ _ h
    refine longRun_le_of_nat_bound hmono (C := ENNReal.ofReal (11 * rOut + 1))
      ENNReal.ofReal_ne_top fun N => ?_
    by_cases hR : R = 0
    · subst hR; simp [fOut, World.accruedOutputs]
    · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      have hpt_out : ∀ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) ((N : ℝ) + 1)
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1) := by
        intro p; unfold World.accruedOutputs; gcongr with r _
        exact unifiedWorld_outCount_le dep p r (by positivity)
      calc fOut ((N : ℝ) + 1)
          ≤ ∫⁻ p, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1))
              ∂unifiedMeasure := lintegral_mono hpt_out
        _ = ∫⁻ θ, (∫⁻ ω, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
              ∂dynMeasure) ∂hyperMeasure := by
              unfold unifiedMeasure
              refine MeasureTheory.lintegral_prod _ (Measurable.aemeasurable ?_)
              refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
              change Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                + max 0 (-(10 * p.2 (.devStartG (dep.device r))))) + 1)
              fun_prop
        _ ≤ ∫⁻ _θ, (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1))
              ∂hyperMeasure := by
              refine lintegral_mono fun θ => ?_
              rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
                lintegral_finsetSum _ fun r _ => by
                  change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                    + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
                  fun_prop]
              have hper : ∀ r : Fin R,
                  ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                    + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                    ∂dynMeasure
                  ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun r => by
                have hrew : ∀ ω : DynSpace H R,
                    ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                    = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ENNReal.ofReal
                        (max 0 (-PathSample.devStartTime (extractDyn ω)
                          (dep.device r))) := fun ω => by
                  have h1 : rOut * (((N : ℝ) + 1)
                        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
                      = rOut * (N : ℝ) + (rOut + 1)
                        + rOut * max 0 (-PathSample.devStartTime (extractDyn ω)
                          (dep.device r)) := by
                    ring
                  rw [h1,
                    ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
                    ENNReal.ofReal_add (by positivity) (by linarith), ENNReal.ofReal_mul hrOut_nn,
                    ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
                simp_rw [hrew]
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                        (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
                        ∂dynMeasure
                    ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                        gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
                  _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                        have hm : ENNReal.ofReal rOut * ENNReal.ofReal 10
                            = ENNReal.ofReal (10 * rOut) := by
                          rw [← ENNReal.ofReal_mul hrOut_nn]; congr 1; ring
                        rw [add_assoc, hm, ← ENNReal.ofReal_add (by linarith) (by linarith)]
                        congr 2; ring
              calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                      ∂dynMeasure
                  ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                      (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
                      gcongr with r _; exact hper r
                _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                        ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
              rw [lintegral_const, measure_univ, mul_one]
  -- `fLipOut` factors cleanly by Fubini (hyperprior `maxDevWanderLipSq` × dynamic `outCount`)!
  have hlip_lr : longRun fLipOut ≤ ENNReal.ofReal (((R : ℝ) / 10 ^ 10) * rOut) := by
    have hmono : Monotone fLipOut := fun _ _ h => lintegral_mono fun _ =>
      mul_le_mul_right (World.accruedOutputs_monotone _ _ h) _
    have hm_lip : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
      have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
          hostWanderLip (extractHyper θ) h := by
        intro h; unfold hostWanderLip PathSample.hostWanderAmp PathSample.hostWanderTime
          PathSample.logNorm
        refine Finset.measurable_sum Finset.univ fun k _ => ?_
        change Measurable fun θ : HyperSpace H R =>
          2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
            / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
              + (2 / 5) * θ (.hostWanderTimeG h k))
        fun_prop
      have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
          ownDevWanderLip (extractHyper θ) x := by
        intro x; unfold ownDevWanderLip PathSample.devWanderAmp PathSample.devWanderTime
          PathSample.logNorm
        refine Finset.measurable_sum Finset.univ fun k _ => ?_
        change Measurable fun θ : HyperSpace H R =>
          2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
            / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
              + (2 / 5) * θ (.devWanderTimeG x k))
        fun_prop
      unfold maxDevWanderLipSq devWanderLip
      exact (Finset.measurable_sum Finset.univ fun r _ =>
        (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2).ennreal_ofReal
    refine longRun_le_of_nat_bound hmono
      (C := ENNReal.ofReal (((R : ℝ) / 10 ^ 10) * (11 * rOut + 1)))
      ENNReal.ofReal_ne_top fun N => ?_
    by_cases hR : R = 0
    · subst hR; simp [fLipOut, World.accruedOutputs]
    · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      have hpt : ∀ p : UnifiedSpace H R,
          ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) ((N : ℝ) + 1)
          ≤ ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)) := by
        intro p; gcongr; unfold World.accruedOutputs; gcongr with r _
        exact unifiedWorld_outCount_le dep p r (by positivity)
      have hm_prod : Measurable fun p : UnifiedSpace H R =>
          ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)) := by
        refine (hm_lip.comp measurable_fst).mul (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun r _ => ?_))
        change Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
          + max 0 (-(10 * p.2 (.devStartG (dep.device r))))) + 1)
        fun_prop
      calc fLipOut ((N : ℝ) + 1)
          ≤ ∫⁻ p, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
              * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                  + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1))
              ∂unifiedMeasure := lintegral_mono hpt
        _ = ∫⁻ θ, (∫⁻ ω, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
              * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                  + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
              ∂dynMeasure) ∂hyperMeasure := by
              unfold unifiedMeasure; exact MeasureTheory.lintegral_prod _ hm_prod.aemeasurable
        _ ≤ ∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
              * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1))
              ∂hyperMeasure := by
              refine lintegral_mono fun θ => ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              gcongr
              rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
                lintegral_finsetSum _ fun r _ => by
                  change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                    + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
                  fun_prop]
              have hper : ∀ r : Fin R,
                  ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                    + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                    ∂dynMeasure
                  ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun r => by
                have hrew : ∀ ω : DynSpace H R,
                    ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                    = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ENNReal.ofReal
                        (max 0 (-PathSample.devStartTime (extractDyn ω)
                          (dep.device r))) := fun ω => by
                  have h1 : rOut * (((N : ℝ) + 1)
                        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
                      = rOut * (N : ℝ) + (rOut + 1)
                        + rOut * max 0 (-PathSample.devStartTime (extractDyn ω)
                          (dep.device r)) := by
                    ring
                  rw [h1,
                    ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
                    ENNReal.ofReal_add (by positivity) (by linarith), ENNReal.ofReal_mul hrOut_nn,
                    ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
                simp_rw [hrew]
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                calc _ ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                        gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
                  _ = _ := by
                        have hm : ENNReal.ofReal rOut * ENNReal.ofReal 10
                            = ENNReal.ofReal (10 * rOut) := by
                          rw [← ENNReal.ofReal_mul hrOut_nn]; congr 1; ring
                        rw [add_assoc, hm, ← ENNReal.ofReal_add (by linarith) (by linarith)]
                        congr 2; ring
              calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                      (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
                      gcongr with r _; exact hper r
                _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                        ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
        _ = (∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂hyperMeasure)
              * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) :=
              lintegral_mul_const _ hm_lip
        _ ≤ ENNReal.ofReal ((R : ℝ) / 10 ^ 10)
              * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
              gcongr; exact lintegral_maxDevWanderLipSq_le dep
        _ = ENNReal.ofReal (((R : ℝ) / 10 ^ 10) * rOut) * (N : ℝ≥0∞)
              + ENNReal.ofReal (((R : ℝ) / 10 ^ 10) * (11 * rOut + 1)) := by
              rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
  -- Choose AM-GM parameter `α > 0` for the Bad-frame Cauchy–Schwarz target² term!
  -- When `p_bad > 0`, pick `α = √(e2 * p_bad / M4)`. When `p_bad = 0`, pick any `ε > 0`
  -- and take the limit `ε → 0⁺` via `le_of_forall_pos_le_add`!
  have hmain_α : ∀ α : ℝ, 0 < α →
      σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
        ≤ (c.sync : ℝ≥0∞) * ENNReal.ofReal (S_good + e2 * p_bad * (2 * L) ^ 2)
          + (c.latency : ℝ≥0∞)
              * ENNReal.ofReal (L_good + unifiedTargetPowMoment 1 + e2 * p_bad * L)
          + (c.tracking : ℝ≥0∞)
              * ENNReal.ofReal (T_good + e2 * p_bad * (2 * L ^ 2)
                + (1 / α) * (e2 * p_bad) + α * unifiedTargetPowMoment 4)
          + (c.roughness : ℝ≥0∞)
              * ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate) * P_rate
                + 200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * ((R : ℝ) / 10 ^ 10)
                + unifiedJumpRoughCap dep u * lamDisc)
          + (c.missed : ℝ≥0∞)
              * ENNReal.ofReal (((Real.exp (2 * maxClockLogRate) - 1 + u) + 4 * μ) * rOut)
          + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal lamDisc := by
    intro α hα
    set C0 : ℝ≥0∞ := ENNReal.ofReal (1 + rOut * (L + s0))
    set B_span : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal S_good
      + (c.latency : ℝ≥0∞) * ENNReal.ofReal L_good
      + (c.tracking : ℝ≥0∞) * ENNReal.ofReal T_good
    set B_bad : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
      + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
      + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2 + 1 / α)
    set B_tgt1 : ℝ≥0∞ := (c.latency : ℝ≥0∞)
    set B_tgt4 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal α
    set B_pace : ℝ≥0∞ := (c.roughness : ℝ≥0∞)
      * ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
    set B_lip : ℝ≥0∞ := (c.roughness : ℝ≥0∞)
      * ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
    set B_out : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
    set B_mute : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal 4
    set B_disc : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedJumpRoughCap dep u)
      + (c.discontinuities : ℝ≥0∞)
    set B_const : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedJumpRoughCap dep u)
      + (c.missed : ℝ≥0∞) * C0
    -- Pointwise bound at every `T ≥ 0` and every `p`.
    have hT_le : ∀ T : Time, 0 ≤ T →
        ∫⁻ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
          ∂unifiedMeasure
        ≤ B_span * fSpan T + B_bad * fBad T + B_tgt1 * fTgt1 T + B_tgt4 * fTgt4 T
          + B_pace * fPace T + B_lip * fLipOut T + B_out * fOut T
          + B_mute * fMute T + B_disc * fDisc T + B_const := by
      intro T hT_nn
      have hpt : ∀ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
          ≤ B_span * fSpan T
            + B_bad * (unifiedWorld dep p).accruedFrames (fun n => badInd n p) T
            + B_tgt1 * (unifiedWorld dep p).accruedFrames
                (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
            + B_tgt4 * (unifiedWorld dep p).accruedFrames
                (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)) T
            + B_pace * (unifiedWorld dep p).accruedOutputs
                (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T
            + B_lip * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + B_out * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + B_mute * (unifiedWorld dep p).accruedOutputs
                (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                  then (1 : ℝ≥0∞) else 0) T
            + B_disc * (unifiedWorld dep p).accruedOutputs
                (fun r k => (discontinuityAt
                  (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            + B_const := fun p => by
        set w := unifiedWorld dep p
        set plays := σ.plays w lookahead
        unfold World.accruedCost
        -- Sync split
        have hsync : w.accruedFrames (w.syncCost plays) T
            ≤ ENNReal.ofReal S_good * fSpan T
              + ENNReal.ofReal ((2 * L) ^ 2) * w.accruedFrames (fun n => badInd n p) T := by
          unfold World.accruedFrames
          calc ∑' n, (if w.source.capture n < T then
                  w.syncCost plays n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                else 0)
              ≤ ∑' n, (ENNReal.ofReal S_good * (if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                  + ENNReal.ofReal ((2 * L) ^ 2) * (if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
                  tsum_le_tsum fun n => by
                    split_ifs with hlt
                    · by_cases hG : GoodFrame n p
                      · have h1 := hgood_sync p n hG
                        have h2 : w.syncCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal S_good
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                          gcongr
                        exact h2.trans (le_add_right le_rfl)
                      · have hind : badInd n p = 1 := Set.indicator_of_mem hG _
                        have h1 := unifiedSolution_syncCost_le dep lookahead c u ha.le ermWindow p n
                        have h2 : w.syncCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal ((2 * L) ^ 2)
                              * (badInd n p
                                * ENNReal.ofReal
                                  (w.source.capture (n + 1) - w.source.capture n)) := by
                          rw [hind, one_mul]; gcongr
                        exact h2.trans (le_add_left le_rfl)
                    · simp
            _ = ENNReal.ofReal S_good * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal ((2 * L) ^ 2) * (∑' n, if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
            _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
        -- Latency split
        have hlat : w.accruedFrames (w.latencyCost plays) T
            ≤ ENNReal.ofReal L_good * fSpan T
              + w.accruedFrames (fun n => ENNReal.ofReal (w.target n)) T
              + ENNReal.ofReal L * w.accruedFrames (fun n => badInd n p) T := by
          unfold World.accruedFrames
          calc ∑' n, (if w.source.capture n < T then
                  w.latencyCost plays n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                else 0)
              ≤ ∑' n, ((ENNReal.ofReal L_good * (if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                  + (if w.source.capture n < T then ENNReal.ofReal (w.target n)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
                  + ENNReal.ofReal L * (if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
                  tsum_le_tsum fun n => by
                    split_ifs with hlt
                    · by_cases hG : GoodFrame n p
                      · have h1 := hgood_lat p n hG
                        have hpos : 0 ≤ (unifiedWorld dep p).target n :=
                          (PathSample.targetLatencyAt_pos (extractHyper p.1)
                            (w.source.capture n)).le
                        rw [ENNReal.ofReal_add hL0 hpos] at h1
                        have h2 : w.latencyCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal L_good
                                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                              + ENNReal.ofReal (w.target n)
                                * ENNReal.ofReal
                                  (w.source.capture (n + 1) - w.source.capture n) := by
                          rw [← add_mul]; gcongr
                        exact h2.trans (le_add_right le_rfl)
                      · have hind : badInd n p = 1 := Set.indicator_of_mem hG _
                        have h1 := unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow
                          p n
                        have h2 : w.latencyCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal L
                              * (badInd n p
                                * ENNReal.ofReal
                                  (w.source.capture (n + 1) - w.source.capture n)) := by
                          rw [hind, one_mul]; gcongr
                        exact h2.trans (le_add_left le_rfl)
                    · simp
            _ = ENNReal.ofReal L_good * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + (∑' n, if w.source.capture n < T then ENNReal.ofReal (w.target n)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal L * (∑' n, if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
            _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
        -- Tracking split with AM-GM `2 * t^2 ≤ 1 / α + α * t^4` on Bad frames!
        have htrk : w.accruedFrames (w.trackingCost plays) T
            ≤ ENNReal.ofReal T_good * fSpan T
              + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * w.accruedFrames (fun n => badInd n p) T
              + ENNReal.ofReal α
                * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 4)) T := by
          unfold World.accruedFrames
          calc ∑' n, (if w.source.capture n < T then
                  w.trackingCost plays n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                else 0)
              ≤ ∑' n, ((ENNReal.ofReal T_good * (if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                  + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * (if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
                  + ENNReal.ofReal α * (if w.source.capture n < T then
                    ENNReal.ofReal ((w.target n) ^ 4)
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
                  tsum_le_tsum fun n => by
                    split_ifs with hlt
                    · by_cases hG : GoodFrame n p
                      · have h1 := hgood_trk p n hG
                        have h2 : w.trackingCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal T_good
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                          gcongr
                        exact h2.trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
                      · have hind : badInd n p = 1 := Set.indicator_of_mem hG _
                        have h1 := unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow
                          p n
                        have ham : 2 * (w.target n) ^ 2 ≤ 1 / α + α * (w.target n) ^ 4 := by
                          have hsq : 0 ≤ (1 - α * (w.target n) ^ 2) ^ 2 := sq_nonneg _
                          have hmul : 2 * α * (w.target n) ^ 2 ≤ 1 + α ^ 2 * (w.target n) ^ 4 := by
                            nlinarith
                          have hdiv := div_le_div_of_nonneg_right hmul hα.le
                          calc 2 * (w.target n) ^ 2 = (2 * α * (w.target n) ^ 2) / α := by
                                field_simp [hα.ne']
                            _ ≤ (1 + α ^ 2 * (w.target n) ^ 4) / α := hdiv
                            _ = 1 / α + α * (w.target n) ^ 4 := by field_simp [hα.ne']
                        have htrk_pt : w.trackingCost plays n
                            ≤ ENNReal.ofReal (2 * L ^ 2 + 1 / α)
                              + ENNReal.ofReal α * ENNReal.ofReal ((w.target n) ^ 4) := by
                          refine h1.trans ?_
                          rw [← ENNReal.ofReal_mul (by norm_num),
                            ← ENNReal.ofReal_add (by positivity) (by positivity),
                            ← ENNReal.ofReal_mul hα.le,
                            ← ENNReal.ofReal_add (by positivity) (by positivity)]
                          exact ENNReal.ofReal_le_ofReal (by linarith)
                        have h2 : w.trackingCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal (2 * L ^ 2 + 1 / α)
                                * (badInd n p
                                  * ENNReal.ofReal
                                    (w.source.capture (n + 1) - w.source.capture n))
                              + ENNReal.ofReal α
                                * (ENNReal.ofReal ((w.target n) ^ 4)
                                  * ENNReal.ofReal
                                    (w.source.capture (n + 1) - w.source.capture n)) := by
                          rw [hind, one_mul, ← mul_assoc, ← add_mul]; gcongr
                        calc _ ≤ _ := h2
                          _ ≤ _ := add_le_add (le_add_left le_rfl) le_rfl
                    · simp
            _ = ENNReal.ofReal T_good * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * (∑' n, if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal α * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal ((w.target n) ^ 4)
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
                    ENNReal.tsum_mul_left]
            _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
        -- Roughness split via `UnifiedRoughnessBound`
        have hrough : w.accruedOutputs (w.roughnessCost plays) T
            ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                * w.accruedOutputs (paceChangeSq plays) T
              + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
                * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                  * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
              + ENNReal.ofReal (unifiedJumpRoughCap dep u)
                * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1) := by
          have h1 := unifiedWorld_accruedOutputs_roughness_split_le dep p hu0 hu1
            (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
            (fun r k x y hx hy => by
              have hst := unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w
                lookahead r hx hy
              obtain ⟨ha', hb'⟩ := abs_le.mp hst
              exact ⟨by linarith, by linarith⟩)
            (fun r k x hx => codedSolution_plays_nonneg σ w lookahead r k hx) T
          refine h1.trans_eq ?_
          congr 2
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        have hmiss := unifiedSolution_accruedOutputs_missed_le dep lookahead c hu0 hu1 ha.le
          ermWindow p hT_nn
        calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
              + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
              + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
              + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
              + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
              + (c.discontinuities : ℝ≥0∞)
                  * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
            ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal S_good * fSpan T
                  + ENNReal.ofReal ((2 * L) ^ 2) * w.accruedFrames (fun n => badInd n p) T)
              + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L_good * fSpan T
                  + w.accruedFrames (fun n => ENNReal.ofReal (w.target n)) T
                  + ENNReal.ofReal L * w.accruedFrames (fun n => badInd n p) T)
              + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal T_good * fSpan T
                  + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * w.accruedFrames (fun n => badInd n p) T
                  + ENNReal.ofReal α
                    * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 4)) T)
              + (c.roughness : ℝ≥0∞)
                  * (ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                      * w.accruedOutputs (paceChangeSq plays) T
                    + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                        / dep.rate)
                      * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                        * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
                    + ENNReal.ofReal (unifiedJumpRoughCap dep u)
                      * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
                        + 1))
              + (c.missed : ℝ≥0∞)
                  * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
                      * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                    + ENNReal.ofReal 4
                      * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                    + C0)
              + (c.discontinuities : ℝ≥0∞)
                  * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T := by
              gcongr
          _ = _ := by
              dsimp only [B_span, B_bad, B_tgt1, B_tgt4, B_pace, B_lip, B_out, B_mute, B_disc,
                B_const, C0]
              ring
      -- Measurability of `paceChangeSq`, `plays = none`, and `discontinuityAt` via
      -- `measurable_codedPlays_of_world`.
      let _ : MeasurableSpace H := ⊤
      have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
      classical
      obtain ⟨S, G, hSm, hGm, hSG⟩ := measurable_codedPlays_of_world
        (unifiedWorld_measurableWorld dep)
        (unifiedSolution_codedMeasurable dep lookahead c u adaptTime ermWindow) lookahead
      have hm_pace : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedOutputs
            (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T := by
        unfold World.accruedOutputs
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        have hts : (fun p : UnifiedSpace H R =>
              ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
                then paceChangeSq (σ.plays (unifiedWorld dep p) lookahead) r k else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
                if ((unifiedWorld dep p).speaker r).out k < T
                  then paceChangeSq (σ.plays (unifiedWorld dep p) lookahead) r k else 0 :=
          funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun k _ => ?_
        have hpc_eq : (fun p : UnifiedSpace H R =>
              paceChangeSq (σ.plays (unifiedWorld dep p) lookahead) r k)
            = fun p => if p ∈ S r k ∩ S r (k + 1) ∩ S r (k + 2) then
                ENNReal.ofReal (((G r (k + 2) p - G r (k + 1) p)
                  - (G r (k + 1) p - G r k p)) ^ 2) else 0 := funext fun p => by
          unfold paceChangeSq
          rw [hSG p r k, hSG p r (k + 1), hSG p r (k + 2)]
          unfold StreamingWorld.playsSG
          by_cases h0 : p ∈ S r k <;> by_cases h1 : p ∈ S r (k + 1) <;>
            by_cases h2 : p ∈ S r (k + 2) <;> simp [h0, h1, h2]
        refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) ?_ measurable_const
        rw [hpc_eq]
        exact Measurable.ite (((hSm r k).inter (hSm r (k + 1))).inter (hSm r (k + 2)))
          ((((hGm r (k + 2)).sub (hGm r (k + 1))).sub
            ((hGm r (k + 1)).sub (hGm r k))).pow_const 2).ennreal_ofReal
          measurable_const
      have hm_mute : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedOutputs
            (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
              then (1 : ℝ≥0∞) else 0) T := by
        unfold World.accruedOutputs
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        have hts : (fun p : UnifiedSpace H R =>
              ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                (if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
              else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
                if ((unifiedWorld dep p).speaker r).out k < T then
                  (if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
                else 0 := funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun k _ => ?_
        have hmn_eq : (fun p : UnifiedSpace H R =>
              if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
            = fun p => if p ∈ (S r k)ᶜ then (1 : ℝ≥0∞) else 0 := funext fun p => by
          rw [hSG p r k]; unfold StreamingWorld.playsSG
          by_cases h0 : p ∈ S r k <;> simp [h0]
        refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) ?_ measurable_const
        rw [hmn_eq]
        exact Measurable.ite (hSm r k).compl measurable_const measurable_const
      have hm_disc : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedOutputs
            (fun r k => (discontinuityAt
              (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T := by
        unfold World.accruedOutputs
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        have hts : (fun p : UnifiedSpace H R =>
              ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
                if ((unifiedWorld dep p).speaker r).out k < T then
                  (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0 :=
          funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun k _ => ?_
        have hd_eq : (fun p : UnifiedSpace H R =>
              (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞))
            = fun p => if p ∈ S r k ∩ (S r (k + 1)
                ∩ {q | G r k q < G r (k + 1) q}
                ∩ {q | G r (k + 1) q < G r k q + 2})ᶜ then (1 : ℝ≥0∞) else 0 := funext fun p => by
          unfold discontinuityAt PlaysContinuously
          rw [hSG p r k, hSG p r (k + 1)]
          unfold StreamingWorld.playsSG
          by_cases h0 : p ∈ S r k <;> by_cases h1 : p ∈ S r (k + 1)
          · by_cases hlt1 : G r k p < G r (k + 1) p <;>
              by_cases hlt2 : G r (k + 1) p < G r k p + 2 <;> simp [h0, h1, hlt1, hlt2]
          · simp [h0, h1]
          · simp [h0, h1]
          · simp [h0, h1]
        refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) ?_ measurable_const
        rw [hd_eq]
        have hset : MeasurableSet (S r k ∩ (S r (k + 1)
            ∩ {q | G r k q < G r (k + 1) q}
            ∩ {q | G r (k + 1) q < G r k q + 2})ᶜ) :=
          (hSm r k).inter ((((hSm r (k + 1)).inter
              (measurableSet_lt (hGm r k) (hGm r (k + 1)))).inter
            (measurableSet_lt (hGm r (k + 1)) ((hGm r k).add measurable_const))).compl)
        exact Measurable.ite hset measurable_const measurable_const
      have hm_bad : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedFrames (fun n => badInd n p) T := by
        unfold World.accruedFrames
        have hts : (fun p : UnifiedSpace H R =>
              ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
                badInd n p * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                  - (unifiedWorld dep p).source.capture n)
              else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
                if (unifiedWorld dep p).source.capture n < T then
                  badInd n p * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                    - (unifiedWorld dep p).source.capture n)
                else 0 := funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
        have hc0 := (unifiedWorld_measurableWorld dep).capture n
        have hc1 := (unifiedWorld_measurableWorld dep).capture (n + 1)
        exact Measurable.ite (measurableSet_lt hc0 measurable_const)
          ((measurable_const.indicator (hmG n).compl).mul (hc1.sub hc0).ennreal_ofReal)
          measurable_const
      have hm_tgt1 : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T := by
        unfold World.accruedFrames
        have hts : (fun p : UnifiedSpace H R =>
              ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
                ENNReal.ofReal ((unifiedWorld dep p).target n)
                  * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                    - (unifiedWorld dep p).source.capture n)
              else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
                if (unifiedWorld dep p).source.capture n < T then
                  ENNReal.ofReal ((unifiedWorld dep p).target n)
                    * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                      - (unifiedWorld dep p).source.capture n)
                else 0 := funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
        have hc0 := (unifiedWorld_measurableWorld dep).capture n
        have hc1 := (unifiedWorld_measurableWorld dep).capture (n + 1)
        exact Measurable.ite (measurableSet_lt hc0 measurable_const)
          (((unifiedWorld_measurableWorld dep).target n).ennreal_ofReal.mul
            (hc1.sub hc0).ennreal_ofReal) measurable_const
      have hm_tgt4 : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)) T := by
        unfold World.accruedFrames
        have hts : (fun p : UnifiedSpace H R =>
              ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
                ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)
                  * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                    - (unifiedWorld dep p).source.capture n)
              else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
                if (unifiedWorld dep p).source.capture n < T then
                  ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)
                    * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                      - (unifiedWorld dep p).source.capture n)
                else 0 := funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
        have hc0 := (unifiedWorld_measurableWorld dep).capture n
        have hc1 := (unifiedWorld_measurableWorld dep).capture (n + 1)
        exact Measurable.ite (measurableSet_lt hc0 measurable_const)
          ((((unifiedWorld_measurableWorld dep).target n).pow_const 4).ennreal_ofReal.mul
            (hc1.sub hc0).ennreal_ofReal) measurable_const
      have hm_out : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
        unfold World.accruedOutputs
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        have hts : (fun p : UnifiedSpace H R =>
              ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
                if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0 :=
          funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
          Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
            measurable_const) measurable_const measurable_const
      have hm_lip : Measurable fun p : UnifiedSpace H R =>
          ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
        have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
          hostWanderLip (extractHyper θ) h := by
          intro h; unfold hostWanderLip PathSample.hostWanderAmp PathSample.hostWanderTime
            PathSample.logNorm
          refine Finset.measurable_sum Finset.univ fun k _ => ?_
          change Measurable fun θ : HyperSpace H R =>
            2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
              / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
                + (2 / 5) * θ (.hostWanderTimeG h k))
          fun_prop
        have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
            ownDevWanderLip (extractHyper θ) x := by
          intro x; unfold ownDevWanderLip PathSample.devWanderAmp PathSample.devWanderTime
            PathSample.logNorm
          refine Finset.measurable_sum Finset.univ fun k _ => ?_
          change Measurable fun θ : HyperSpace H R =>
            2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
              / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
                + (2 / 5) * θ (.devWanderTimeG x k))
          fun_prop
        have hml : Measurable fun θ : HyperSpace H R =>
            ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
          unfold maxDevWanderLipSq devWanderLip
          exact (Finset.measurable_sum Finset.univ fun r _ =>
            (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2).ennreal_ofReal
        exact (hml.comp measurable_fst).mul hm_out
      have hB_bad_top : B_bad ≠ ⊤ := by
        dsimp only [B_bad]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
            ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
          ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
      have hB_tgt1_top : B_tgt1 ≠ ⊤ := ENNReal.coe_ne_top
      have hB_tgt4_top : B_tgt4 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_pace_top : B_pace ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_lip_top : B_lip ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_out_top : B_out ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_mute_top : B_mute ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_disc_top : B_disc ≠ ⊤ := ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
      calc ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
              ∂unifiedMeasure
          ≤ ∫⁻ p, (B_span * fSpan T
              + B_bad * (unifiedWorld dep p).accruedFrames (fun n => badInd n p) T
              + B_tgt1 * (unifiedWorld dep p).accruedFrames
                  (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
              + B_tgt4 * (unifiedWorld dep p).accruedFrames
                  (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)) T
              + B_pace * (unifiedWorld dep p).accruedOutputs
                  (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T
              + B_lip * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                  * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
              + B_out * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
              + B_mute * (unifiedWorld dep p).accruedOutputs
                  (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                    then (1 : ℝ≥0∞) else 0) T
              + B_disc * (unifiedWorld dep p).accruedOutputs
                  (fun r k => (discontinuityAt
                    (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
              + B_const) ∂unifiedMeasure := lintegral_mono hpt
        _ = B_span * fSpan T + B_bad * fBad T + B_tgt1 * fTgt1 T + B_tgt4 * fTgt4 T
              + B_pace * fPace T + B_lip * fLipOut T + B_out * fOut T
              + B_mute * fMute T + B_disc * fDisc T + B_const := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_add_right _ (hm_disc.const_mul B_disc),
                lintegral_add_right _ (hm_mute.const_mul B_mute),
                lintegral_add_right _ (hm_out.const_mul B_out),
                lintegral_add_right _ (hm_lip.const_mul B_lip),
                lintegral_add_right _ (hm_pace.const_mul B_pace),
                lintegral_add_right _ (hm_tgt4.const_mul B_tgt4),
                lintegral_add_right _ (hm_tgt1.const_mul B_tgt1),
                lintegral_add_right _ (hm_bad.const_mul B_bad),
                lintegral_const, measure_univ, mul_one,
                lintegral_const_mul' _ _ hB_bad_top, lintegral_const_mul' _ _ hB_tgt1_top,
                lintegral_const_mul' _ _ hB_tgt4_top, lintegral_const_mul' _ _ hB_pace_top,
                lintegral_const_mul' _ _ hB_lip_top, lintegral_const_mul' _ _ hB_out_top,
                lintegral_const_mul' _ _ hB_mute_top, lintegral_const_mul' _ _ hB_disc_top]
    -- Apply `longRun` subadditivity & homogeneity.
    have hB_span_top : B_span ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
    have hB_bad_top : B_bad ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
    have hB_tgt1_top : B_tgt1 ≠ ⊤ := ENNReal.coe_ne_top
    have hB_tgt4_top : B_tgt4 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_pace_top : B_pace ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_lip_top : B_lip ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_out_top : B_out ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_mute_top : B_mute ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_disc_top : B_disc ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
    have hB_const_top : B_const ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
    have hconst_zero : longRun (fun _ => B_const) = 0 :=
      le_antisymm (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) hB_const_top fun _ => by simp)
        zero_le
    have havg_le : σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
        ≤ longRun (fun T => B_span * fSpan T + B_bad * fBad T + B_tgt1 * fTgt1 T
            + B_tgt4 * fTgt4 T + B_pace * fPace T + B_lip * fLipOut T + B_out * fOut T
            + B_mute * fMute T + B_disc * fDisc T + B_const) := by
      unfold CodedSolution.avgExpectedCost longRun
      refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
      exact ENNReal.div_le_div_right (hT_le T hT) _
    have hsplit_lr : longRun (fun T => B_span * fSpan T + B_bad * fBad T + B_tgt1 * fTgt1 T
            + B_tgt4 * fTgt4 T + B_pace * fPace T + B_lip * fLipOut T + B_out * fOut T
            + B_mute * fMute T + B_disc * fDisc T + B_const)
        ≤ longRun (fun T => B_span * fSpan T) + longRun (fun T => B_bad * fBad T)
          + longRun (fun T => B_tgt1 * fTgt1 T) + longRun (fun T => B_tgt4 * fTgt4 T)
          + longRun (fun T => B_pace * fPace T) + longRun (fun T => B_lip * fLipOut T)
          + longRun (fun T => B_out * fOut T) + longRun (fun T => B_mute * fMute T)
          + longRun (fun T => B_disc * fDisc T) + longRun (fun _ => B_const) := by
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact longRun_add_le _ _
    have hlip_prod : ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
          * ENNReal.ofReal (((R : ℝ) / 10 ^ 10) * rOut)
        = ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate)
          * ((R : ℝ) / 10 ^ 10)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [rOut]
      rw [show 12 * maxClockLogRate = 11 * maxClockLogRate + maxClockLogRate by ring,
        Real.exp_add]
      field_simp [hrp.ne']
    have hmiss_sum : ENNReal.ofReal (e2 - 1 + u) * ENNReal.ofReal rOut
          + ENNReal.ofReal 4 * ENNReal.ofReal (μ * rOut)
        = ENNReal.ofReal (((e2 - 1 + u) + 4 * μ) * rOut) := by
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by nlinarith) (by positivity)]
      congr 1; ring
    have hjump_nn : 0 ≤ unifiedJumpRoughCap dep u := unifiedJumpRoughCap_nonneg dep u
    calc σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
        ≤ _ := havg_le.trans hsplit_lr
      _ ≤ B_span * longRun fSpan + B_bad * longRun fBad + B_tgt1 * longRun fTgt1
            + B_tgt4 * longRun fTgt4 + B_pace * longRun fPace + B_lip * longRun fLipOut
            + B_out * longRun fOut + B_mute * longRun fMute + B_disc * longRun fDisc + 0 := by
            rw [hconst_zero]
            gcongr
            · exact longRun_const_mul_le hB_span_top fSpan
            · exact longRun_const_mul_le hB_bad_top fBad
            · exact longRun_const_mul_le hB_tgt1_top fTgt1
            · exact longRun_const_mul_le hB_tgt4_top fTgt4
            · exact longRun_const_mul_le hB_pace_top fPace
            · exact longRun_const_mul_le hB_lip_top fLipOut
            · exact longRun_const_mul_le hB_out_top fOut
            · exact longRun_const_mul_le hB_mute_top fMute
            · exact longRun_const_mul_le hB_disc_top fDisc
      _ ≤ B_span * 1 + B_bad * ENNReal.ofReal (e2 * p_bad)
            + B_tgt1 * ENNReal.ofReal (unifiedTargetPowMoment 1)
            + B_tgt4 * ENNReal.ofReal (unifiedTargetPowMoment 4)
            + B_pace * ENNReal.ofReal P_rate
            + B_lip * ENNReal.ofReal (((R : ℝ) / 10 ^ 10) * rOut)
            + B_out * ENNReal.ofReal rOut
            + B_mute * ENNReal.ofReal (μ * rOut)
            + B_disc * ENNReal.ofReal lamDisc + 0 := by
            gcongr
      _ = _ := by
            dsimp only [B_span, B_bad, B_tgt1, B_tgt4, B_pace, B_lip, B_out, B_mute, B_disc]
            rw [mul_one, add_zero]
            -- Combine each of the 6 weight coefficients cleanly!
            have hS : ENNReal.ofReal S_good + ENNReal.ofReal ((2 * L) ^ 2)
                  * ENNReal.ofReal (e2 * p_bad)
                = ENNReal.ofReal (S_good + e2 * p_bad * (2 * L) ^ 2) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add hS0 (by positivity)]
              congr 1; ring
            have hLa : ENNReal.ofReal L_good + ENNReal.ofReal (unifiedTargetPowMoment 1)
                  + ENNReal.ofReal L * ENNReal.ofReal (e2 * p_bad)
                = ENNReal.ofReal (L_good + unifiedTargetPowMoment 1 + e2 * p_bad * L) := by
              rw [← ENNReal.ofReal_mul hL_pos.le,
                ← ENNReal.ofReal_add hL0 (unifiedTargetPowMoment_pos 1).le,
                ← ENNReal.ofReal_add (add_nonneg hL0 (unifiedTargetPowMoment_pos 1).le)
                  (by positivity)]
              congr 1; ring
            have hTr : ENNReal.ofReal T_good
                  + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * ENNReal.ofReal (e2 * p_bad)
                  + ENNReal.ofReal α * ENNReal.ofReal (unifiedTargetPowMoment 4)
                = ENNReal.ofReal (T_good + e2 * p_bad * (2 * L ^ 2)
                  + (1 / α) * (e2 * p_bad) + α * unifiedTargetPowMoment 4) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hα.le,
                ← ENNReal.ofReal_add hT0 (by positivity),
                ← ENNReal.ofReal_add (add_nonneg hT0 (by positivity))
                  (mul_nonneg hα.le (unifiedTargetPowMoment_pos 4).le)]
              congr 1; ring
            have hRo : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                    * ENNReal.ofReal P_rate
                  + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
                    * ENNReal.ofReal (((R : ℝ) / 10 ^ 10) * rOut)
                  + ENNReal.ofReal (unifiedJumpRoughCap dep u) * ENNReal.ofReal lamDisc
                = ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate) * P_rate
                  + 200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * ((R : ℝ) / 10 ^ 10)
                  + unifiedJumpRoughCap dep u * lamDisc) := by
              rw [hlip_prod, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul hjump_nn,
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
            calc _ = (c.sync : ℝ≥0∞) * (ENNReal.ofReal S_good
                        + ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (e2 * p_bad))
                    + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L_good
                        + ENNReal.ofReal (unifiedTargetPowMoment 1)
                        + ENNReal.ofReal L * ENNReal.ofReal (e2 * p_bad))
                    + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal T_good
                        + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * ENNReal.ofReal (e2 * p_bad)
                        + ENNReal.ofReal α * ENNReal.ofReal (unifiedTargetPowMoment 4))
                    + (c.roughness : ℝ≥0∞)
                        * (ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                            * ENNReal.ofReal P_rate
                          + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                              / dep.rate)
                            * ENNReal.ofReal (((R : ℝ) / 10 ^ 10) * rOut)
                          + ENNReal.ofReal (unifiedJumpRoughCap dep u) * ENNReal.ofReal lamDisc)
                    + (c.missed : ℝ≥0∞) * (ENNReal.ofReal (e2 - 1 + u) * ENNReal.ofReal rOut
                        + ENNReal.ofReal 4 * ENNReal.ofReal (μ * rOut))
                    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal lamDisc := by ring
              _ = _ := by rw [hS, hLa, hTr, hRo, hmiss_sum]
  -- Optimize `α > 0`!
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · -- `p_bad = 0`: take `α → 0⁺` via `ENNReal.le_of_forall_pos_le_add`!
    unfold unifiedWindowCeiling
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set M4 := unifiedTargetPowMoment 4
    have hM4_pos : 0 < M4 := unifiedTargetPowMoment_pos 4
    by_cases hcT : (c.tracking : ℝ≥0∞) = 0
    · have h1 := hmain_α 1 zero_lt_one
      simp only [hcT, zero_mul, mul_zero, zero_mul, add_zero] at h1 ⊢
      exact h1.trans (le_add_right le_rfl)
    · have hcT_pos : 0 < (c.tracking : ℝ) := by
        have : (c.tracking : ℝ≥0) ≠ 0 := fun h => hcT (by simp [h])
        exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr this)
      set δ : ℝ := (ε : ℝ)
      have hδ_pos : 0 < δ := NNReal.coe_pos.mpr hε
      have hδ_le : ENNReal.ofReal δ ≤ (ε : ℝ≥0∞) := by
        dsimp only [δ]; rw [ENNReal.ofReal_coe_nnreal]
      set α := δ / ((c.tracking : ℝ) * M4)
      have hα_pos : 0 < α := div_pos hδ_pos (mul_pos hcT_pos hM4_pos)
      have h1 := hmain_α α hα_pos
      simp only [mul_zero, zero_mul, add_zero] at h1
      refine h1.trans ?_
      have hsplit : (c.tracking : ℝ≥0∞) * ENNReal.ofReal (T_good + α * M4)
          ≤ (c.tracking : ℝ≥0∞) * ENNReal.ofReal T_good + ε := by
        rw [ENNReal.ofReal_add hT0 (mul_nonneg hα_pos.le hM4_pos.le), mul_add]
        refine add_le_add le_rfl ?_
        have hmul : (c.tracking : ℝ≥0∞) * ENNReal.ofReal (α * M4) = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.tracking.coe_nonneg]
          congr 1; dsimp only [α]; field_simp [hcT_pos.ne', hM4_pos.ne']
        rw [hmul]; exact hδ_le
      calc _ ≤ _ + ((c.tracking : ℝ≥0∞) * ENNReal.ofReal T_good + ε) + _ + _ + _ := by
              gcongr
        _ = _ := by ring
  · set M4 := unifiedTargetPowMoment 4
    have hM4_pos : 0 < M4 := unifiedTargetPowMoment_pos 4
    set α := Real.sqrt (e2 * p_bad / M4)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (mul_pos (Real.exp_pos _) hp_pos) hM4_pos)
    refine (hmain_α α hα_pos).trans_eq ?_
    have heq : (1 / α) * (e2 * p_bad) + α * M4 = 2 * Real.sqrt (e2 * p_bad * M4) := by
      have h1 : α * M4 = Real.sqrt (e2 * p_bad * M4) := by
        calc α * M4 = Real.sqrt (e2 * p_bad / M4) * Real.sqrt (M4 ^ 2) := by
              rw [Real.sqrt_sq hM4_pos.le]
          _ = Real.sqrt ((e2 * p_bad / M4) * M4 ^ 2) :=
              (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt (e2 * p_bad * M4) := by
              congr 1; field_simp [hM4_pos.ne']
      have h2 : (1 / α) * (e2 * p_bad) = Real.sqrt (e2 * p_bad * M4) := by
        rw [one_div, inv_mul_eq_div, div_eq_iff hα_pos.ne']
        dsimp only [α]
        rw [← Real.sqrt_mul (by positivity)]
        have hsq : e2 * p_bad * M4 * (e2 * p_bad / M4) = (e2 * p_bad) ^ 2 := by
          field_simp [hM4_pos.ne']
        rw [hsq, Real.sqrt_sq (by positivity)]
      linarith
    unfold unifiedWindowCeiling
    dsimp only [L, rOut, e2, M4] at heq ⊢
    rw [add_assoc (T_good + _), heq]

end WindowSplitCeiling

/-! ## Section 3: Non-Triviality, Formal `Silence` Refutation, and Baseline Separation Wrappers -/

section WindowSeparations

variable [DecidableEq H]

/-- **Non-triviality & formal refutation of `CodedSolution.silence` from a window-split bound:**
whenever `2 * U < silenceFloor` (where `U` is a proved upper bound on `unifiedSolution`'s
`avgExpectedCost`), `unifiedSolution` satisfies `UnifiedOptimalWithin dep lookahead c u (U - F)`
while **`CodedSolution.silence` PROVABLY FAILS** the exact same optimality certificate! -/
theorem unifiedSolution_nonTrivial_optimal_refutes_silence_of_upper [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) (hR : 0 < R)
    {U : ℝ≥0∞}
    (hU : (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c ≤ U)
    (h2lt : 2 * U < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    let F := unifiedNonGaugeFloor dep c u
    UnifiedOptimalWithin dep lookahead c u (U - F)
        (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
          (CodedSolution.silence : CodedSolution H R Unit) := by
  intro F
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  have hcmp := unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow
  have hopt : UnifiedOptimalWithin dep lookahead c u (U - F) σ :=
    unifiedOptimalWithin_of_bounds dep lookahead c u hcmp hU
      (fun _ _ hτ => hτ.nonGaugeFloor_le_leastExpectedCost) le_add_tsub
  refine ⟨hopt, fun hsil => ?_⟩
  have hle := hsil.2 (Msg H R ℝ) σ hcmp
  have hsf : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
          unifiedMeasure (unifiedWorld dep) lookahead c :=
    (unified_silence_leastExpectedCost_ge dep lookahead c hR).trans
      (CodedSolution.leastExpectedCost_le_avgExpectedCost _)
  have hσ_least : σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U :=
    (CodedSolution.leastExpectedCost_le_avgExpectedCost _).trans hU
  have h2 : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) ≤ 2 * U :=
    calc ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
            unifiedMeasure (unifiedWorld dep) lookahead c := hsf
      _ ≤ σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c + (U - F) := hle
      _ ≤ U + U := add_le_add hσ_least tsub_le_self
      _ = 2 * U := (two_mul U).symm
  exact not_lt_of_ge h2 h2lt

/-- **Generic strict end-to-end baseline separation on `UnifiedWorld`:** given any proved upper
bound `U` on `unifiedSolution` and any baseline lower bound `F_base` with `U < F_base`,
`unifiedSolution` strictly beats every solution in that baseline class in expected cost! -/
theorem unifiedSolution_strictly_beats_baseline_of_upper
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ)
    {U F_base : ℝ≥0∞}
    (hU : (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c ≤ U)
    {Msg' : Type} {τ : CodedSolution H R Msg'}
    (hF : F_base ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c)
    (hlt : U < F_base) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      < τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c :=
  lt_of_le_of_lt hU (lt_of_lt_of_le hlt hF)

end WindowSeparations

end Unisono.Solutions.Adaptive.Unified
