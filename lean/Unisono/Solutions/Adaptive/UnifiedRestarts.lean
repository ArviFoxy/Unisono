/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Restarts
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Poisson-Restart Renewal Cost and Finite-Horizon Convergence on `UnifiedWorld`

Connects the Poisson-restart renewal-reward framework of `Unisono.Spec.Restarts` directly to
`UnifiedWorld` and `unifiedSolution`, quantifying startup and session-restart cost for arbitrary
finite topologies `dep : Deployment H R` and restart rates `lam > 0`:

1. **Coded Poisson-restart cost (`codedRestartCost`, `codedRestartExpectedCost`):** evaluates
   `Spec.renewalCost lam` on the accrued cost process of any `CodedSolution H R Msg` over
   `UnifiedWorld`, with the exact Tonelli identity
   (`codedRestartExpectedCost_eq_lintegral_expected`)
   for every `UnifiedCompared` solution.
2. **Unconditional finite-transient bound & `lam → 0⁺` limit (`unifiedSolution`):**
   - `unifiedSolution_accruedCost_lintegral_le`: proves
     `∫⁻ p, accruedCost T ∂unifiedMeasure ≤ B_boot + unifiedTailCeiling ... * ENNReal.ofReal T`
     for every `T ≥ 0`.
   - `unifiedSolution_restartExpectedCost_le`: proves
     `codedRestartExpectedCost ... ≤ unifiedTailCeiling ... + ENNReal.ofReal lam * B_boot`
     for every restart rate `lam > 0`, with `limsup_{lam → 0⁺} ≤ unifiedTailCeiling ...`.
   - `codedRestartExpectedCost_le_of_expected_phases`: two-phase startup/steady-state bound
     `M * (1 - exp (-lam * T)) + C * exp (-lam * T) ≤ C + lam * M * T` on `UnifiedWorld`.
3. **Exact finite-horizon `Silence` lower bound & slow-adaptation barrier under restarts:**
   - `unified_silence_restartExpectedCost_ge`: using Gaussian symmetry of `devStartTime`, proves
     `ENNReal.ofReal (c.missed * dep.rate * exp (-maxClockLogRate)) ≤ codedRestartExpectedCost ...
     CodedSolution.silence` for **every** `lam > 0` (independent of `lam`).
   - `unified_slow_adaptation_restart_lower`: any `UnifiedCompared` solution whose expected accrued
     cost exceeds steady-state rate `C_inf` by at least `α * T * Δ` over `[0, T]` pays at least
     `C_inf + lam * α * T * Δ * exp (-lam * T)` under Poisson restarts on `UnifiedWorld`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Coded Poisson-restart expected cost and Tonelli identity on `UnifiedWorld` -/

section CodedRestartDefs

variable [DecidableEq H]

/-- Renewal-reward Poisson-restart cost of a coded solution `σ` in a deterministic world `w`
at restart rate `lam > 0`. -/
def codedRestartCost {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (c : Weights) (lam : ℝ) : ℝ≥0∞ :=
  renewalCost lam fun T => w.accruedCost (σ.plays w lookahead) c T

/-- Expected Poisson-restart cost of a coded solution `σ` on `UnifiedWorld` for deployment `dep`
and restart rate `lam > 0`. -/
def codedRestartExpectedCost {Msg : Type} (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (lam : ℝ) (σ : CodedSolution H R Msg) : ℝ≥0∞ :=
  ∫⁻ p : UnifiedSpace H R, codedRestartCost σ (unifiedWorld dep p) lookahead c lam ∂unifiedMeasure

/-- **Exact Tonelli identity on `UnifiedWorld`:** for any `UnifiedCompared` coded solution `τ`
and any restart rate `lam > 0`, the expected Poisson-restart cost equals `lam` times the
`Exp(lam)`-average of the expected accrued cost at horizon `t`. -/
theorem codedRestartExpectedCost_eq_lintegral_expected {Msg : Type}
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u lam : ℝ} (hlam : 0 < lam)
    (τ : CodedSolution H R Msg) (hcmp : UnifiedCompared dep lookahead c u Msg τ) :
    codedRestartExpectedCost dep lookahead c lam τ
      = ENNReal.ofReal lam * ∫⁻ t,
          (∫⁻ p : UnifiedSpace H R,
            (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c t
            ∂unifiedMeasure)
          ∂(expSessionMeasure lam) := by
  unfold codedRestartExpectedCost codedRestartCost
  exact lintegral_renewalCost_eq hlam
    (fun p => World.accruedCost_monotone _ _ _)
    (fun t => (hcmp.measurableAccrued t).aemeasurable)

/-- **Expected-transient upper bound on `UnifiedWorld`:** if `τ` is `UnifiedCompared` and its
expected accrued cost at every horizon `t > 0` is at most `B + C * t`, then its Poisson-restart
expected cost at rate `lam > 0` is at most `C + lam * B`. -/
theorem codedRestartExpectedCost_le_of_expected_bound {Msg : Type}
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u lam : ℝ} (hlam : 0 < lam)
    (τ : CodedSolution H R Msg) (hcmp : UnifiedCompared dep lookahead c u Msg τ)
    {B C : ℝ≥0∞}
    (hbound : ∀ t > 0, ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c t
        ∂unifiedMeasure
      ≤ B + C * ENNReal.ofReal t) :
    codedRestartExpectedCost dep lookahead c lam τ ≤ C + ENNReal.ofReal lam * B := by
  unfold codedRestartExpectedCost codedRestartCost
  rw [add_comm]
  exact lintegral_renewalCost_le_of_expected_bound hlam
    (fun p => World.accruedCost_monotone _ _ _)
    (fun t => (hcmp.measurableAccrued t).aemeasurable) hbound

/-- **Two-phase expected-convergence upper bound on `UnifiedWorld`:** if `τ` is `UnifiedCompared`
and its expected accrued cost is at most `M` per second up to convergence time `T_conv` and `C`
per second afterwards, then its Poisson-restart cost at rate `lam > 0` is at most
`M * (1 - exp (-lam * T_conv)) + C * exp (-lam * T_conv) ≤ C + lam * M * T_conv`. -/
theorem codedRestartExpectedCost_le_of_expected_phases {Msg : Type}
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u lam T_conv : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T_conv)
    (τ : CodedSolution H R Msg) (hcmp : UnifiedCompared dep lookahead c u Msg τ)
    {M C : ℝ≥0∞}
    (hbound : ∀ t > 0, ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c t
        ∂unifiedMeasure
      ≤ M * ENNReal.ofReal (min t T_conv) + C * ENNReal.ofReal (t - T_conv)) :
    codedRestartExpectedCost dep lookahead c lam τ
        ≤ M * ENNReal.ofReal (1 - Real.exp (-lam * T_conv))
          + C * ENNReal.ofReal (Real.exp (-lam * T_conv))
      ∧ codedRestartExpectedCost dep lookahead c lam τ
        ≤ C + ENNReal.ofReal lam * M * ENNReal.ofReal T_conv := by
  have h1 : codedRestartExpectedCost dep lookahead c lam τ
      ≤ M * ENNReal.ofReal (1 - Real.exp (-lam * T_conv))
        + C * ENNReal.ofReal (Real.exp (-lam * T_conv)) := by
    unfold codedRestartExpectedCost codedRestartCost
    exact lintegral_renewalCost_le_of_expected_phases hlam hT
      (fun p => World.accruedCost_monotone _ _ _)
      (fun t => (hcmp.measurableAccrued t).aemeasurable) hbound
  exact ⟨h1, h1.trans (renewal_phases_le_add_transient hlam hT M C)⟩

end CodedRestartDefs

/-! ## Section 2: Unconditional finite-horizon & Poisson-restart bounds for `unifiedSolution` -/

section UnifiedRestartUpper

variable [DecidableEq H]

/-- Finite startup/transient constant `B_boot < ⊤` for `unifiedSolution` on `UnifiedWorld`. -/
def unifiedBootTransient (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  let s0 := Real.exp maxClockLogRate / dep.rate
  (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal s0)
    + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L * ENNReal.ofReal s0)
    + (c.tracking : ℝ≥0∞)
      * ((ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)
        * ENNReal.ofReal s0)
    + (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u * (10 * rOut + 1))
    + (c.missed : ℝ≥0∞)
      * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) + 3 + u) * (10 * rOut + 1))
        + ENNReal.ofReal (1 + rOut * (L + s0)))
    + (c.discontinuities : ℝ≥0∞) * (ENNReal.ofReal (10 * rOut + 1) + 1)

omit [DecidableEq H] in
theorem unifiedBootTransient_lt_top (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) :
    unifiedBootTransient dep lookahead c u adaptTime ermWindow < ⊤ := by
  unfold unifiedBootTransient
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩) ENNReal.ofReal_lt_top)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)

private theorem unifiedWorld_accruedOutputs_one_lintegral_le (dep : Deployment H R)
    {T : Time} (hT : 0 ≤ T) :
    let rOut := dep.rate * Real.exp maxClockLogRate
    ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        ∂unifiedMeasure
      ≤ ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1) := by
  intro rOut
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  by_cases hR : R = 0
  · subst hR; simp [World.accruedOutputs]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
            + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1) := by
      intro p; unfold World.accruedOutputs; gcongr with r _
      exact unifiedWorld_outCount_le dep p r hT
    calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure
        ≤ ∫⁻ p, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
            + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1))
            ∂unifiedMeasure := lintegral_mono hpt
      _ = ∫⁻ θ, (∫⁻ ω, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
            ∂dynMeasure) ∂hyperMeasure := by
            unfold unifiedMeasure
            refine MeasureTheory.lintegral_prod _ (Measurable.aemeasurable ?_)
            refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
            change Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (rOut * (T
              + max 0 (-(10 * p.2 (.devStartG (dep.device r))))) + 1)
            fun_prop
      _ ≤ ∫⁻ _θ, (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1))
            ∂hyperMeasure := by
            refine lintegral_mono fun θ => ?_
            rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
              lintegral_finsetSum _ fun r _ => by
                change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (T
                  + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
                fun_prop]
            have hper : ∀ r : Fin R,
                ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (T
                  + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                  ∂dynMeasure
                ≤ ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1) := by
              intro r
              have hrew : ∀ ω : DynSpace H R,
                  ENNReal.ofReal (rOut * (T
                    + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                  = ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal 1
                    + ENNReal.ofReal rOut * ENNReal.ofReal
                      (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := by
                intro ω
                have h1 : rOut * (T
                      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
                    = rOut * T + 1
                      + rOut * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by
                  ring
                rw [h1,
                  ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
                  ENNReal.ofReal_add (mul_nonneg hrOut_nn hT) zero_le_one,
                  ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn]
              simp_rw [hrew]
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              calc ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal 1
                    + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                      (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
                      ∂dynMeasure
                  ≤ ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal 1
                    + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                      gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
                _ = ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1) := by
                      have hm : ENNReal.ofReal rOut * ENNReal.ofReal 10
                          = ENNReal.ofReal (10 * rOut) := by
                        rw [← ENNReal.ofReal_mul hrOut_nn]; congr 1; ring
                      rw [add_assoc, hm, ← ENNReal.ofReal_add zero_le_one (by linarith)]
                      congr 2; ring
            calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, ENNReal.ofReal (rOut * (T
                    + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                    ∂dynMeasure
                ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                    (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1)) := by
                    gcongr with r _; exact hper r
              _ = ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
      _ = ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1) := by
            rw [lintegral_const, measure_univ, mul_one]

/-- **Unconditional linear-in-`T` expected accrued cost bound for `unifiedSolution` on
`UnifiedWorld`:** holds for every `T ≥ 0`, every finite topology `dep : Deployment H R`, and
every `0 ≤ u < 1`, `0 < adaptTime`. -/
theorem unifiedSolution_accruedCost_lintegral_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime)
    (ermWindow : ℕ) {T : Time} (hT : 0 ≤ T) :
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost
          ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead) c T
        ∂unifiedMeasure
      ≤ unifiedBootTransient dep lookahead c u adaptTime ermWindow
        + unifiedTailCeiling dep lookahead c u adaptTime ermWindow * ENNReal.ofReal T := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  set s0 := Real.exp maxClockLogRate / dep.rate
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hs0_nn : 0 ≤ s0 := div_nonneg (Real.exp_pos _).le dep.rate_pos.le
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hmiss_nn : 0 ≤ Real.exp (2 * maxClockLogRate) + 3 + u := by linarith
  have hrough_nn : 0 ≤ unifiedRoughCap dep u := by
    unfold unifiedRoughCap
    exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le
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
  have hm_tgt : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T := by
    unfold World.accruedFrames
    have hts : (fun p : UnifiedSpace H R =>
          ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
            ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)
              * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                - (unifiedWorld dep p).source.capture n)
          else 0)
        = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
            if (unifiedWorld dep p).source.capture n < T then
              ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)
                * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                  - (unifiedWorld dep p).source.capture n)
            else 0 := funext fun _ => tsum_eq_iSup_sum
    rw [hts]
    refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
    refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).capture n)
      measurable_const) ?_ measurable_const
    exact (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.mul
      ((((unifiedWorld_measurableWorld dep).capture (n + 1)).sub
        ((unifiedWorld_measurableWorld dep).capture n)).ennreal_ofReal)
  set A0 : ℝ≥0∞ := ((c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)) * ENNReal.ofReal (T + s0)
  set A1 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set A2 : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
    + (c.discontinuities : ℝ≥0∞)
  set A3 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal (1 + rOut * (L + s0))
    + (c.discontinuities : ℝ≥0∞)
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
      ≤ A0
        + A1 * (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T
        + A2 * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        + A3 := by
    intro p
    set w := unifiedWorld dep p
    set plays := σ.plays w lookahead
    unfold World.accruedCost
    have hsync : w.accruedFrames (w.syncCost plays) T
        ≤ ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (T + s0) := by
      unfold World.accruedFrames
      calc ∑' n, (if w.source.capture n < T then
              w.syncCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
            else 0)
          ≤ ∑' n, ENNReal.ofReal ((2 * L) ^ 2) * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              tsum_le_tsum fun n => by
                split_ifs
                · gcongr; exact unifiedSolution_syncCost_le dep lookahead c u ha.le ermWindow p n
                · simp
        _ = ENNReal.ofReal ((2 * L) ^ 2) * ∑' n, (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (T + s0) := by
              gcongr; exact unifiedWorld_frameSpan_le dep p T
    have hlat : w.accruedFrames (w.latencyCost plays) T
        ≤ ENNReal.ofReal L * ENNReal.ofReal (T + s0) := by
      unfold World.accruedFrames
      calc ∑' n, (if w.source.capture n < T then
              w.latencyCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
            else 0)
          ≤ ∑' n, ENNReal.ofReal L * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              tsum_le_tsum fun n => by
                split_ifs
                · gcongr; exact unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow p n
                · simp
        _ = ENNReal.ofReal L * ∑' n, (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal L * ENNReal.ofReal (T + s0) := by
              gcongr; exact unifiedWorld_frameSpan_le dep p T
    have htrk : w.accruedFrames (w.trackingCost plays) T
        ≤ ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (T + s0)
          + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T := by
      unfold World.accruedFrames
      calc ∑' n, (if w.source.capture n < T then
              w.trackingCost plays n
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
            else 0)
          ≤ ∑' n, (ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
              + ENNReal.ofReal 2 * (if w.source.capture n < T then
                ENNReal.ofReal ((w.target n) ^ 2)
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
              tsum_le_tsum fun n => by
                split_ifs
                · calc w.trackingCost plays n
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                      ≤ (ENNReal.ofReal (2 * L ^ 2)
                          + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2))
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                          gcongr
                          exact unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow
                            p n
                    _ = _ := by rw [add_mul, mul_assoc]
                · simp
        _ = ENNReal.ofReal (2 * L ^ 2) * ∑' n, (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal 2 * ∑' n, (if w.source.capture n < T then
                ENNReal.ofReal ((w.target n) ^ 2)
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
              rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
    have hrough : w.accruedOutputs (w.roughnessCost plays) T
        ≤ ENNReal.ofReal (unifiedRoughCap dep u)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (unifiedRoughCap dep u)), mul_assoc]
      gcongr
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k => ?_
      split_ifs
      · rw [mul_one]
        exact unifiedWorld_roughnessCost_le_const dep p hu0 hu1
          (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
          (fun r' k' x' hx' => codedSolution_plays_nonneg σ w lookahead r' k' hx') r k
      · simp
    have hmute_le : w.accruedOutputs
          (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
        ≤ w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs; gcongr with r _ k
      dsimp only
      split_ifs <;> first | exact le_rfl | exact zero_le
    have hmiss : w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          + ENNReal.ofReal (1 + rOut * (L + s0)) := by
      have h1 := unifiedSolution_accruedOutputs_missed_le dep lookahead c hu0 hu1 ha.le
        ermWindow p hT
      have hcoef : ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u) + ENNReal.ofReal 4
          = ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u) := by
        rw [← ENNReal.ofReal_add (by linarith) (by norm_num)]
        congr 1; ring
      calc w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
          ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal 4 * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal (1 + rOut * (L + s0)) := h1.trans (by gcongr)
        _ = (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u) + ENNReal.ofReal 4)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal (1 + rOut * (L + s0)) := by ring
        _ = _ := by rw [hcoef]
    have hdisc : w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        ≤ w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 1 :=
      (unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 adaptTime ermWindow p
        hT).trans
        (add_le_add hmute_le le_rfl)
    calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
          + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
          + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
          + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
          + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
          + (c.discontinuities : ℝ≥0∞)
              * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (T + s0))
          + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L * ENNReal.ofReal (T + s0))
          + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (T + s0)
              + ENNReal.ofReal 2
                * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T)
          + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
          + (c.missed : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
                * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
              + ENNReal.ofReal (1 + rOut * (L + s0)))
          + (c.discontinuities : ℝ≥0∞)
              * (w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 1) := by gcongr
      _ = _ := by dsimp only [A0, A1, A2, A3]; ring
  have hA1_top : A1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hA2_top : A2 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩, ENNReal.coe_ne_top⟩
  have hm01 : Measurable fun p : UnifiedSpace H R =>
      A0 + A1 * (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T :=
    measurable_const.add (measurable_const.mul hm_tgt)
  have hspan_add : ENNReal.ofReal (T + s0) = ENNReal.ofReal T + ENNReal.ofReal s0 :=
    ENNReal.ofReal_add hT hs0_nn
  calc ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
          ∂unifiedMeasure
      ≤ ∫⁻ p, (A0
          + A1 * (unifiedWorld dep p).accruedFrames
              (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T
          + A2 * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          + A3) ∂unifiedMeasure := lintegral_mono hpt
    _ = A0
          + A1 * ∫⁻ p, (unifiedWorld dep p).accruedFrames
              (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T ∂unifiedMeasure
          + A2 * ∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure
          + A3 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_add_left hm01, lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ hA1_top, lintegral_const_mul' _ _ hA2_top]
    _ ≤ A0
          + A1 * (ENNReal.ofReal unifiedTargetSqMoment * ENNReal.ofReal (T + s0))
          + A2 * (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1))
          + A3 := by
          gcongr
          · exact unifiedWorld_accruedFrames_target_sq_lintegral_le dep T
          · exact unifiedWorld_accruedOutputs_one_lintegral_le dep hT
    _ = unifiedBootTransient dep lookahead c u adaptTime ermWindow
          + unifiedTailCeiling dep lookahead c u adaptTime ermWindow * ENNReal.ofReal T := by
          unfold unifiedBootTransient unifiedTailCeiling
          dsimp only [A0, A1, A2, A3, L, rOut, s0]
          rw [hspan_add, ENNReal.ofReal_mul hrough_nn, ENNReal.ofReal_mul hrough_nn,
            ENNReal.ofReal_mul hmiss_nn, ENNReal.ofReal_mul hmiss_nn]
          ring

/-- **Unconditional Poisson-restart cost upper bound for `unifiedSolution` on `UnifiedWorld`:**
holds for EVERY finite topology `dep : Deployment H R` (`[Fintype H]`), every `lookahead`,
`c`, `0 ≤ u < 1`, `0 < adaptTime`, `ermWindow`, and every restart rate `lam > 0`. -/
theorem unifiedSolution_restartExpectedCost_le [Fintype H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    codedRestartExpectedCost dep lookahead c lam
        (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ≤ unifiedTailCeiling dep lookahead c u adaptTime ermWindow
        + ENNReal.ofReal lam * unifiedBootTransient dep lookahead c u adaptTime ermWindow :=
  codedRestartExpectedCost_le_of_expected_bound dep lookahead c hlam
    (unifiedSolution dep lookahead c u adaptTime ermWindow)
    (unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow)
    fun _ ht => unifiedSolution_accruedCost_lintegral_le dep lookahead c hu0 hu1 ha ermWindow ht.le

/-- **Small-restart-rate limit (`lam → 0⁺`) for `unifiedSolution` on `UnifiedWorld`:** as the
Poisson restart rate vanishes, the Poisson-restart expected cost converges to at most the
steady-state ceiling `unifiedTailCeiling`. -/
theorem unifiedSolution_limsup_restartExpectedCost_le [Fintype H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) :
    Filter.limsup
      (fun lam : ℝ => codedRestartExpectedCost dep lookahead c lam
        (unifiedSolution dep lookahead c u adaptTime ermWindow))
      (nhdsWithin 0 (Set.Ioi 0))
      ≤ unifiedTailCeiling dep lookahead c u adaptTime ermWindow := by
  set C := unifiedTailCeiling dep lookahead c u adaptTime ermWindow
  set B := unifiedBootTransient dep lookahead c u adaptTime ermWindow
  have hbound : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      codedRestartExpectedCost dep lookahead c lam
        (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ≤ C + ENNReal.ofReal lam * B := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact unifiedSolution_restartExpectedCost_le dep lookahead c hu0 hu1 ha ermWindow hlam
  have hB_ne : B ≠ ⊤ := (unifiedBootTransient_lt_top dep lookahead c u adaptTime ermWindow).ne
  have htend : Tendsto (fun lam : ℝ => C + ENNReal.ofReal lam * B)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C) := by
    have hmul : Tendsto (fun lam : ℝ => ENNReal.ofReal lam * B) (nhds (0 : ℝ)) (nhds (0 * B)) := by
      have h0 : Tendsto (fun lam : ℝ => ENNReal.ofReal lam) (nhds (0 : ℝ)) (nhds 0) := by
        simpa [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto (0 : ℝ)
      exact ENNReal.Tendsto.mul_const h0 (Or.inr hB_ne)
    rw [zero_mul] at hmul
    have hadd : Tendsto (fun lam : ℝ => C + ENNReal.ofReal lam * B) (nhds (0 : ℝ)) (nhds (C + 0)) :=
      tendsto_const_nhds.add hmul
    rw [add_zero] at hadd
    exact hadd.mono_left nhdsWithin_le_nhds
  calc Filter.limsup
        (fun lam : ℝ => codedRestartExpectedCost dep lookahead c lam
          (unifiedSolution dep lookahead c u adaptTime ermWindow))
        (nhdsWithin 0 (Set.Ioi 0))
      ≤ Filter.limsup (fun lam : ℝ => C + ENNReal.ofReal lam * B)
          (nhdsWithin 0 (Set.Ioi 0)) := Filter.limsup_le_limsup hbound
    _ = C := htend.limsup_eq

end UnifiedRestartUpper

/-! ## Section 3: Exact `Silence` lower bound & slow-adaptation barrier under Poisson restarts -/

section UnifiedRestartLower

variable [DecidableEq H]

omit [DecidableEq H] in
private theorem lintegral_max_sub_devStartTime_ge (d : Fin R) (t : Time) :
    ENNReal.ofReal t
      ≤ ∫⁻ ω : DynSpace H R, ENNReal.ofReal (max 0 (t - PathSample.devStartTime (extractDyn ω) d))
          ∂dynMeasure := by
  have hlaw : Measure.map (fun ω : DynSpace H R => ω (.devStartG d)) dynMeasure
      = gaussianReal 0 1 :=
    (measurePreserving_eval_infinitePi dynCoordLaw (.devStartG d)).map_eq
  have hsymm : Measure.map (fun g : ℝ => -g) (gaussianReal 0 1) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  set f : ℝ → ℝ≥0∞ := fun g => ENNReal.ofReal (max 0 (t - 10 * g))
  have hf_m : Measurable f := by unfold f; fun_prop
  have hmap : ∫⁻ ω : DynSpace H R,
        ENNReal.ofReal (max 0 (t - PathSample.devStartTime (extractDyn ω) d)) ∂dynMeasure
      = ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by
    have h1 := lintegral_map hf_m (measurable_pi_apply (DynCoord.devStartG (H := H) (R := R) d))
      (μ := dynMeasure)
    rw [hlaw] at h1
    exact h1.symm
  have hneg : ∫⁻ g : ℝ, f (-g) ∂(gaussianReal 0 1) = ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by
    have h1 := lintegral_map hf_m measurable_neg (μ := gaussianReal 0 1)
    rw [hsymm] at h1
    exact h1.symm
  have hpair : ∀ g : ℝ, ENNReal.ofReal (2 * t) ≤ f g + f (-g) := fun g => by
    dsimp only [f]
    rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : t - 10 * g ≤ max 0 (t - 10 * g) := le_max_right _ _
    have h2 : t - 10 * (-g) ≤ max 0 (t - 10 * (-g)) := le_max_right _ _
    linarith
  have h2 : ENNReal.ofReal 2 * ENNReal.ofReal t
      ≤ ENNReal.ofReal 2 * ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by
    calc ENNReal.ofReal 2 * ENNReal.ofReal t
        = ENNReal.ofReal (2 * t) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ = ∫⁻ _g : ℝ, ENNReal.ofReal (2 * t) ∂(gaussianReal 0 1) := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ g : ℝ, (f g + f (-g)) ∂(gaussianReal 0 1) := lintegral_mono hpair
      _ = (∫⁻ g : ℝ, f g ∂(gaussianReal 0 1)) + ∫⁻ g : ℝ, f (-g) ∂(gaussianReal 0 1) :=
            lintegral_add_left hf_m _
      _ = (∫⁻ g : ℝ, f g ∂(gaussianReal 0 1)) + ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by rw [hneg]
      _ = ENNReal.ofReal 2 * ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by
            rw [← two_mul]; norm_num
  rw [hmap]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr two_pos).ne'
    ENNReal.ofReal_ne_top).mp h2

private theorem unifiedWorld_outCount_ge (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (t : Time) :
    ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)
        * max 0 (t - PathSample.devStartTime (extractDyn p.2) (dep.device r)))
      ≤ ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < t then (1 : ℝ≥0∞) else 0 := by
  set w := unifiedWorld dep p
  set s := PathSample.devStartTime (extractDyn p.2) (dep.device r)
  set ρ := dep.rate * Real.exp (-maxClockLogRate)
  have hρ_pos : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
  by_cases hst : t ≤ s
  · have h0 : max 0 (t - s) = 0 := max_eq_left (by linarith)
    rw [h0, mul_zero, ENNReal.ofReal_zero]; exact zero_le
  · push Not at hst
    set X : ℝ := ρ * (t - s)
    have hX_pos : 0 < X := mul_pos hρ_pos (sub_pos.mpr hst)
    set M : ℕ := ⌈X⌉₊
    have hM_ge : X ≤ (M : ℝ) := Nat.le_ceil X
    have hlt_all : ∀ k ∈ Finset.range M, (w.speaker r).out k < t := fun k hk => by
      have hk_lt : (k : ℝ) < X := by
        have hk1 : k + 1 ≤ M := Finset.mem_range.mp hk
        have hlt_ceil : (M : ℝ) - 1 < X := by
          have := Nat.ceil_lt_add_one hX_pos.le
          linarith
        have hcast : (k : ℝ) ≤ (M : ℝ) - 1 := by
          have : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk1
          linarith
        linarith
      have hsub := (unifiedWorld_out_sub_bounds dep p r (Nat.zero_le k)).2
      rw [unifiedWorld_out_zero, Nat.cast_zero, sub_zero] at hsub
      have hmul : Real.exp maxClockLogRate * ((k : ℝ) / dep.rate) < t - s := by
        have h1 : Real.exp maxClockLogRate * (X / dep.rate) = t - s := by
          dsimp only [X, ρ]
          have hexp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
            rw [← Real.exp_add]; simp
          field_simp [dep.rate_pos.ne']
          linarith [show Real.exp maxClockLogRate
                * (dep.rate * Real.exp (-maxClockLogRate) * (t - s))
              = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
                * dep.rate * (t - s) by ring, hexp]
        have hdiv : (k : ℝ) / dep.rate < X / dep.rate := div_lt_div_of_pos_right hk_lt dep.rate_pos
        linarith [mul_lt_mul_of_pos_left hdiv (Real.exp_pos maxClockLogRate)]
      change (w.speaker r).out k < t
      dsimp only [s] at hmul
      linarith
    have hmax : max 0 (t - s) = t - s := max_eq_right (sub_pos.mpr hst).le
    rw [hmax]
    calc ENNReal.ofReal X ≤ ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_le_ofReal hM_ge
      _ = (M : ℝ≥0∞) := ENNReal.ofReal_natCast M
      _ = ∑ k ∈ Finset.range M, if (w.speaker r).out k < t then (1 : ℝ≥0∞) else 0 := by
            rw [Finset.sum_congr rfl fun k hk => ite_eq_left (hlt_all k hk),
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ ∑' k : ℕ, if (w.speaker r).out k < t then (1 : ℝ≥0∞) else 0 :=
            sum_le_tsum (Finset.range M)

/-- **Exact Poisson-restart lower bound for `CodedSolution.silence` on `UnifiedWorld`:**
for EVERY finite topology with `0 < R` and EVERY restart rate `lam > 0`, `Silence` pays at least
`c.missed * dep.rate * exp (-maxClockLogRate)` (independent of `lam`). -/
theorem unified_silence_restartExpectedCost_ge (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ codedRestartExpectedCost dep lookahead c lam
          (CodedSolution.silence : CodedSolution H R Unit) := by
  have _ := expSessionMeasure_isProbabilityMeasure hlam
  set ρ := dep.rate * Real.exp (-maxClockLogRate)
  have hρ_nn : 0 ≤ ρ := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  -- First show `∫⁻ p, accruedCost(silence, t) ≥ c.missed * ρ * t` for every `t ≥ 0`.
  have hplays_sil : ∀ p : UnifiedSpace H R,
      (CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead
      = fun _ _ => none := fun _ =>
    funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
  have hmeas_sil : ∀ t : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost
        ((CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead)
        c t := fun t => by
    simp_rw [hplays_sil]
    have hzero : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (fun _ _ => none) c t
        = (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) t := by
      intro p
      unfold World.accruedCost
      have hpt0 : ∀ r n, (unifiedWorld dep p).playTime (fun _ _ => none) r n = none := fun r n => by
        unfold World.playTime playTime; simp
      have hs : (unifiedWorld dep p).accruedFrames
          ((unifiedWorld dep p).syncCost (fun _ _ => none)) t = 0 := by
        unfold World.accruedFrames World.syncCost World.pairCost
        simp [hpt0]
      have hl : (unifiedWorld dep p).accruedFrames
          ((unifiedWorld dep p).latencyCost (fun _ _ => none)) t = 0 := by
        unfold World.accruedFrames World.latencyCost World.latencyAt World.latency
        simp [hpt0]
      have ht : (unifiedWorld dep p).accruedFrames
          ((unifiedWorld dep p).trackingCost (fun _ _ => none)) t = 0 := by
        unfold World.accruedFrames World.trackingCost World.trackingAt World.latency
        simp [hpt0]
      have hr : (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost (fun _ _ => none)) t = 0 := by
        unfold World.accruedOutputs World.roughnessCost World.speed; simp
      have hd : (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt (fun _ => none) k : ℝ≥0∞)) t = 0 := by
        unfold World.accruedOutputs discontinuityAt; simp
      have hm : (fun (_ : Fin R) k => (missedAt (fun _ => none) k : ℝ≥0∞))
          = fun _ _ => (1 : ℝ≥0∞) := by
        funext r k; simp [missedAt]
      rw [hs, hl, ht, hr, hd, hm]; simp
    simp_rw [hzero]
    refine measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun r _ => ?_))
    have hts : (fun p : UnifiedSpace H R =>
          ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < t then (1 : ℝ≥0∞) else 0)
        = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
            if ((unifiedWorld dep p).speaker r).out k < t then (1 : ℝ≥0∞) else 0 :=
      funext fun _ => tsum_eq_iSup_sum
    rw [hts]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
      Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
        measurable_const) measurable_const measurable_const
  have hexp_ge : ∀ t > 0,
      ENNReal.ofReal ((c.missed : ℝ) * ρ) * ENNReal.ofReal t
        ≤ ∫⁻ p : UnifiedSpace H R,
            (unifiedWorld dep p).accruedCost
              ((CodedSolution.silence : CodedSolution H R Unit).plays
                (unifiedWorld dep p) lookahead)
              c t ∂unifiedMeasure := by
    intro t ht
    have hpt : ∀ p : UnifiedSpace H R,
        (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ENNReal.ofReal (ρ * max 0 (t - PathSample.devStartTime (extractDyn p.2) (dep.device r))))
        ≤ (unifiedWorld dep p).accruedCost
            ((CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead)
            c t := fun p => by
      have hm1 : (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
            (fun r k => (missedAt (fun _ => none) k : ℝ≥0∞)) t
          ≤ (unifiedWorld dep p).accruedCost
              ((CodedSolution.silence : CodedSolution H R Unit).plays
                (unifiedWorld dep p) lookahead)
              c t := by
        rw [hplays_sil p]; unfold World.accruedCost
        exact le_trans le_add_self (le_add_right le_rfl)
      refine le_trans ?_ hm1
      gcongr
      unfold World.accruedOutputs
      gcongr with r _
      simpa [missedAt] using unifiedWorld_outCount_ge dep p r t
    have hint_ge : (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ * ENNReal.ofReal t
        ≤ ∫⁻ p : UnifiedSpace H R,
            (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ENNReal.ofReal (ρ * max 0
                (t - PathSample.devStartTime (extractDyn p.2) (dep.device r))))
            ∂unifiedMeasure := by
      have hm_in : Measurable fun p : UnifiedSpace H R =>
          (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ENNReal.ofReal (ρ * max 0
              (t - PathSample.devStartTime (extractDyn p.2) (dep.device r)))) := by
        refine measurable_const.mul (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun r _ => ?_))
        change Measurable fun p : UnifiedSpace H R =>
          ENNReal.ofReal (ρ * max 0 (t - 10 * p.2 (.devStartG (dep.device r))))
        fun_prop
      rw [show unifiedMeasure = hyperMeasure.prod dynMeasure from rfl,
        MeasureTheory.lintegral_prod _ hm_in.aemeasurable]
      have hinner : ∀ θ : HyperSpace H R,
          (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ * ENNReal.ofReal t
          ≤ ∫⁻ ω : DynSpace H R,
              (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                ENNReal.ofReal (ρ * max 0
                  (t - PathSample.devStartTime (extractDyn ω) (dep.device r))))
              ∂dynMeasure := fun θ => by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
          lintegral_finsetSum _ fun r _ => by
            change Measurable fun ω : DynSpace H R =>
              ENNReal.ofReal (ρ * max 0 (t - 10 * ω (.devStartG (dep.device r))))
            fun_prop]
        have hper : ∀ r : Fin R,
            ENNReal.ofReal ρ * ENNReal.ofReal t
            ≤ ∫⁻ ω : DynSpace H R,
                ENNReal.ofReal (ρ * max 0
                  (t - PathSample.devStartTime (extractDyn ω) (dep.device r)))
                ∂dynMeasure := fun r => by
          have hrew : ∀ ω : DynSpace H R,
              ENNReal.ofReal (ρ * max 0
                (t - PathSample.devStartTime (extractDyn ω) (dep.device r)))
              = ENNReal.ofReal ρ * ENNReal.ofReal
                  (max 0 (t - PathSample.devStartTime (extractDyn ω) (dep.device r))) :=
            fun _ => ENNReal.ofReal_mul hρ_nn
          simp_rw [hrew]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (lintegral_max_sub_devStartTime_ge (dep.device r) t) _
        calc (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ * ENNReal.ofReal t
            = (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                (ENNReal.ofReal ρ * ENNReal.ofReal t)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc (R : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul,
                  mul_assoc]
          _ ≤ _ := by gcongr with r _; exact hper r
      calc (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ * ENNReal.ofReal t
          = ∫⁻ _θ : HyperSpace H R, (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ * ENNReal.ofReal t
              ∂hyperMeasure := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ _ := lintegral_mono hinner
    have heq_coef : ENNReal.ofReal ((c.missed : ℝ) * ρ) = (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ := by
      rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [heq_coef]
    exact hint_ge.trans (lintegral_mono hpt)
  unfold codedRestartExpectedCost codedRestartCost
  rw [lintegral_renewalCost_eq hlam (fun p => World.accruedCost_monotone _ _ _)
    (fun t => (hmeas_sil t).aemeasurable)]
  have heq_mul : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      = ENNReal.ofReal ((c.missed : ℝ) * ρ) := by dsimp only [ρ]; congr 1; ring
  rw [heq_mul]
  calc ENNReal.ofReal ((c.missed : ℝ) * ρ)
      = ENNReal.ofReal lam * (ENNReal.ofReal ((c.missed : ℝ) * ρ) * ENNReal.ofReal (1 / lam)) := by
          rw [mul_left_comm (ENNReal.ofReal lam), ← ENNReal.ofReal_mul hlam.le,
            mul_one_div_cancel hlam.ne', ENNReal.ofReal_one, mul_one]
    _ = ENNReal.ofReal lam * ∫⁻ t, (ENNReal.ofReal ((c.missed : ℝ) * ρ) * ENNReal.ofReal t)
          ∂(expSessionMeasure lam) := by
          rw [lintegral_const_mul _ ENNReal.measurable_ofReal, lintegral_id_expSessionMeasure hlam]
    _ ≤ ENNReal.ofReal lam * ∫⁻ t,
          (∫⁻ p : UnifiedSpace H R,
            (unifiedWorld dep p).accruedCost
              ((CodedSolution.silence : CodedSolution H R Unit).plays
                (unifiedWorld dep p) lookahead)
              c t ∂unifiedMeasure)
          ∂(expSessionMeasure lam) :=
          mul_le_mul_right (lintegral_expSessionMeasure_mono hexp_ge) _

/-- **Slow-adaptation Poisson-restart lower bound on `UnifiedWorld`:** any `UnifiedCompared`
solution `τ` whose expected accrued cost stays at least `C_inf * t` on all `(0, ∞)` and incurs
at least `α * T * Δ` excess expected cost by horizon `T ≥ 0` pays an irreducible
`Ω(lam * α * T * Δ * exp (-lam * T))` restart penalty above `C_inf`. -/
theorem unified_slow_adaptation_restart_lower {Msg : Type} (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u lam C_inf α T Δ : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hα : 0 ≤ α) (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    (τ : CodedSolution H R Msg) (hcmp : UnifiedCompared dep lookahead c u Msg τ)
    (hfloor : ∀ t > 0, ENNReal.ofReal (C_inf * t)
      ≤ ∫⁻ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c t
          ∂unifiedMeasure)
    (hexcess : ∀ t ≥ T, ENNReal.ofReal (C_inf * t + α * T * Δ)
      ≤ ∫⁻ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c t
          ∂unifiedMeasure) :
    ENNReal.ofReal (C_inf + lam * α * T * Δ * Real.exp (-lam * T))
      ≤ codedRestartExpectedCost dep lookahead c lam τ := by
  rw [codedRestartExpectedCost_eq_lintegral_expected dep lookahead c hlam τ hcmp]
  have hmono : Monotone fun t : Time => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c t
      ∂unifiedMeasure :=
    fun _ _ h12 => lintegral_mono fun p => World.accruedCost_monotone _ _ _ h12
  rw [← renewalCost_eq_lintegral_expSessionMeasure hmono.measurable]
  exact renewalCost_ge_of_horizon_excess hlam hC hα hT hΔ hfloor fun t ht _ => hexcess t ht

end UnifiedRestartLower

end Unisono.Solutions.Adaptive.Unified
