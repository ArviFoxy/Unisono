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
4. **Partial restarts — single-host reboot and single-device timeline reset (`Section 4`):**
   - `withHostReboot` / `hostRebootPlays` / `hostRebootExpectedCost`: host `h₀ : H` reboots at
     true time `t_r`, stays offline for `max 0 Δ_down` seconds (zero sends, zero timers, silence),
     and wakes at `t_r + max 0 Δ_down` with fresh clock offset `δ_r : ℝ` and empty state
     `UnifiedState.init`, while all other hosts `h ≠ h₀` keep their running state and clocks.
   - `worldDeviceReset` / `deviceResetExpectedCost`: playback device `r₀ : Fin R` undergoes a
     suspend gap `[t_r, t_r + max 0 Δ_s]` and arbitrary device-clock jump `δ_d : ℝ`.
   - Proves step safety (`WithinStep`), budget safety (`WithinBudget`), deterministic latency
     bounds, finite expected accrued and renewal cost bounds, and the `Silence` lower bound.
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
              + max 0 (-((1 / 4 : ℝ) * p.2 (.devStartG (dep.device r))))) + 1)
            fun_prop
      _ ≤ ∫⁻ _θ, (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1))
            ∂hyperMeasure := by
            refine lintegral_mono fun θ => ?_
            rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
              lintegral_finsetSum _ fun r _ => by
                change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (T
                  + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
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
  set f : ℝ → ℝ≥0∞ := fun g => ENNReal.ofReal (max 0 (t - (1 / 4 : ℝ) * g))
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
    have h1 : t - (1 / 4 : ℝ) * g ≤ max 0 (t - (1 / 4 : ℝ) * g) := le_max_right _ _
    have h2 : t - (1 / 4 : ℝ) * (-g) ≤ max 0 (t - (1 / 4 : ℝ) * (-g)) := le_max_right _ _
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
          ENNReal.ofReal (ρ * max 0 (t - (1 / 4 : ℝ) * p.2 (.devStartG (dep.device r))))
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
              ENNReal.ofReal (ρ * max 0 (t - (1 / 4 : ℝ) * ω (.devStartG (dep.device r))))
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

/-! ## Section 4: Partial Restarts — Single-Host Reboot and Single-Device Reset -/

section PartialRestarts

/-! ### 4.1 Single-host reboot and single-device timeline reset constructions -/

/-- Shift local host-clock timestamps inside an observation into a fresh clock epoch `+ δ`. -/
def shiftObs {Msg : Type} (δ : ℝ) :
    Observation H R (Msg × CodedSend) → Observation H R (Msg × CodedSend)
  | .handed f r => .handed f (r + δ)
  | .asked r o rep => .asked r o (rep + δ)
  | .received i c f s => .received i c f (s + δ)
  | .timer => .timer

/-- Shift a host event's clock reading and local timestamps by `+ δ`. -/
def shiftEvent {Msg : Type} (δ : ℝ) (e : Event H R (Msg × CodedSend)) :
    Event H R (Msg × CodedSend) := ⟨e.reading + δ, shiftObs δ e.observation⟩

/-- Whether an event list already contains a playback request for speaker `r`. -/
def hasAskedFor {Msg : Type} (r : Fin R) (l : List (Event H R (Msg × CodedSend))) : Bool :=
  l.any fun e => match e.observation with | .asked r' _ _ => decide (r' = r) | _ => false

/-- Whether `e` is the first playback request for its speaker at or after clock reading `r_r`. -/
def isFirstPostAsked {Msg : Type} (r_r : ℝ) (prev : List (Event H R (Msg × CodedSend)))
    (e : Event H R (Msg × CodedSend)) : Bool :=
  match e.observation with
  | .asked r _ _ => !hasAskedFor r (prev.filter fun x => decide (r_r ≤ x.reading))
  | _ => false

/-- Drop the first playback request for each speaker `r` (the single reboot-interrupted DMA block).
-/
def dropFirstAsked {Msg : Type} :
    (Fin R → Bool) → List (Event H R (Msg × CodedSend)) → List (Event H R (Msg × CodedSend))
  | _, [] => []
  | seen, e :: rest => match e.observation with
    | .asked r _ _ => if seen r then e :: dropFirstAsked seen rest
        else dropFirstAsked (Function.update seen r true) rest
    | _ => e :: dropFirstAsked seen rest

/-- Post-reboot visible history of host `h₀` after rebooting at clock reading `r_r` with fresh
clock offset `δ_r`: truncates pre-`r_r` history, drops the interrupted DMA block, shifts by `+ δ_r`.
-/
def postRebootView {Msg : Type} (r_r δ_r : ℝ)
    (view : List (Event H R (Msg × CodedSend))) : List (Event H R (Msg × CodedSend)) :=
  (dropFirstAsked (fun _ => false) (view.filter fun e => decide (r_r ≤ e.reading))).map
    (shiftEvent δ_r)

/-- **Single-host reboot wrapper with explicit offline downtime (`withHostReboot`):** hosts
`h ≠ h₀` run `σ h` uninterrupted; host `h₀` runs `σ h₀` before `r_r`, remains offline (zero sends,
zero timers, silence) during `[r_r, r_wake)`, and restarts from empty state on its shifted
post-`r_wake` stream (timers shifted back by `- δ_r`), muting the single post-wake interrupted DMA
block per speaker. -/
def withHostReboot [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (h₀ : H) (r_r r_wake δ_r : ℝ) : CodedSolution H R Msg :=
  fun h view =>
    if h = h₀ then match view.getLast? with
      | none => σ h₀ []
      | some last =>
          if last.reading < r_r then σ h₀ view
          else if last.reading < r_wake then ⟨[], [], fun _ => none⟩
          else if isFirstPostAsked r_wake view.dropLast last then ⟨[], [], fun _ => none⟩
          else let act := σ h₀ (postRebootView r_wake δ_r view)
            ⟨act.sends, act.timers.map (· - δ_r), act.plays⟩
    else σ h view

/-- Combined playback when host `h₀` reboots at true time `t_r`, remains offline for
`max 0 Δ_down` seconds until `t_r + max 0 Δ_down`, and wakes with fresh clock offset `δ_r`. -/
def hostRebootPlays [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (h₀ : H) (t_r Δ_down δ_r : ℝ) : Fin R → ℕ → Option ℝ :=
  (withHostReboot σ h₀ ((w.clock h₀).read t_r) ((w.clock h₀).read (t_r + max 0 Δ_down)) δ_r).plays
    w lookahead

/-- Renewal-reward Poisson-restart cost at rate `lam > 0` under single-host reboot
`(h₀, t_r, Δ_down, δ_r)`. -/
def hostRebootCost [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (c : Weights) (lam : ℝ) (h₀ : H) (t_r Δ_down δ_r : ℝ) : ℝ≥0∞ :=
  renewalCost lam fun T => w.accruedCost (hostRebootPlays σ w lookahead h₀ t_r Δ_down δ_r) c T

/-- Expected Poisson-restart cost on `UnifiedWorld` under single-host reboot
`(h₀, t_r, Δ_down, δ_r)`. -/
def hostRebootExpectedCost [DecidableEq H] {Msg : Type} (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (lam : ℝ) (h₀ : H) (t_r Δ_down δ_r : ℝ) (σ : CodedSolution H R Msg) : ℝ≥0∞ :=
  ∫⁻ p : UnifiedSpace H R,
    hostRebootCost σ (unifiedWorld dep p) lookahead c lam h₀ t_r Δ_down δ_r ∂unifiedMeasure

/-- **Single-speaker device timeline reset (`worldDeviceReset`):** speaker `r₀ : Fin R` undergoes
a suspend gap `[t_r, t_r + max 0 Δ_s]` and a device-clock jump `+ δ_d : ℝ` on reported timestamps
at/after `t_r`, while all hosts, clocks, capture device, network, and speakers `r ≠ r₀` continue. -/
def worldDeviceReset (w : World H R) (r₀ : Fin R) (t_r Δ_s δ_d : ℝ) : World H R :=
  { w with
    speaker := fun r => if r = r₀ then let sp := w.speaker r₀
      { sp with
        asked := fun b =>
          if sp.asked b < t_r then sp.asked b else max (sp.asked b) (t_r + max 0 Δ_s)
        asked_mono := fun b₁ b₂ h12 => by
          dsimp only; have hm := sp.asked_mono h12; split_ifs with h1 h2 h2
          · exact hm
          · exact h1.le.trans
              ((le_add_of_nonneg_right (le_max_left 0 Δ_s)).trans (le_max_right _ _))
          · exact absurd (lt_of_le_of_lt hm h2) h1
          · exact max_le_max hm le_rfl
        reported := fun b => if sp.asked b < t_r then sp.reported b else sp.reported b + δ_d }
      else w.speaker r }

/-- Expected Poisson-restart cost on `UnifiedWorld` under single-speaker device reset. -/
def deviceResetExpectedCost [DecidableEq H] {Msg : Type} (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (lam : ℝ) (r₀ : Fin R) (t_r Δ_s δ_d : ℝ) (σ : CodedSolution H R Msg) : ℝ≥0∞ :=
  ∫⁻ p : UnifiedSpace H R,
    codedRestartCost σ (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead c lam
      ∂unifiedMeasure

theorem worldDeviceReset_accruedCost_eq (w : World H R) (r₀ : Fin R) (t_r Δ_s δ_d : ℝ)
    (plays : Fin R → ℕ → Option ℝ) (c : Weights) (T : Time) :
    (worldDeviceReset w r₀ t_r Δ_s δ_d).accruedCost plays c T = w.accruedCost plays c T := by
  have hout : ∀ r k, ((worldDeviceReset w r₀ t_r Δ_s δ_d).speaker r).out k = (w.speaker r).out k :=
    fun r k => by dsimp only [worldDeviceReset]; split_ifs with hr <;> simp [hr]
  have hpt : ∀ r n, (worldDeviceReset w r₀ t_r Δ_s δ_d).playTime plays r n = w.playTime plays r n :=
    fun r n => by unfold World.playTime; congr 1; funext k; exact hout r k
  have hlat : ∀ r n, (worldDeviceReset w r₀ t_r Δ_s δ_d).latency plays r n = w.latency plays r n :=
    fun r n => by unfold World.latency; rw [hpt]; rfl
  have hr : ∀ r k, (worldDeviceReset w r₀ t_r Δ_s δ_d).roughnessCost plays r k
      = w.roughnessCost plays r k := fun r k => by
    have hs : ∀ j, (worldDeviceReset w r₀ t_r Δ_s δ_d).speed plays r j = w.speed plays r j :=
      fun j => by
        unfold World.speed; simp only [hout]; cases plays r j <;> cases plays r (j + 1) <;> rfl
    unfold World.roughnessCost; simp only [hs, hout]
  unfold World.accruedCost World.accruedFrames World.accruedOutputs World.syncCost World.pairCost
    World.latencyCost World.latencyAt World.trackingCost World.trackingAt
  simp only [hout, hpt, hlat, hr]; rfl

private theorem dropFirstAsked_sublist {Msg : Type} (seen : Fin R → Bool)
    (l : List (Event H R (Msg × CodedSend))) : (dropFirstAsked seen l).Sublist l := by
  induction l generalizing seen with
  | nil => exact List.Sublist.slnil
  | cons e rest ih =>
      unfold dropFirstAsked; cases e.observation with
      | asked r _ _ => dsimp only; split_ifs <;> [exact (ih seen).cons_cons e; exact (ih _).cons e]
      | _ => exact (ih seen).cons_cons e

private theorem dropFirstAsked_append {Msg : Type} (seen : Fin R → Bool)
    (l : List (Event H R (Msg × CodedSend))) (e : Event H R (Msg × CodedSend)) :
    dropFirstAsked seen (l ++ [e]) = dropFirstAsked seen l ++
      match e.observation with
      | .asked r _ _ => if seen r || hasAskedFor r l then [e] else [] | _ => [e] := by
  induction l generalizing seen with
  | nil =>
      simp only [List.nil_append, dropFirstAsked, hasAskedFor, List.any_nil, Bool.or_false]
      cases e.observation <;> simp
  | cons x xs ih =>
      simp only [List.cons_append, dropFirstAsked]
      cases hx : x.observation with
      | asked r₀ _ _ =>
          dsimp only; cases hs : seen r₀ with
          | true =>
              simp only [↓reduceIte, List.cons_append, ih seen]; congr 1
              cases e.observation with
              | asked r _ _ =>
                  by_cases hrr : r = r₀
                  · subst hrr; simp [hs]
                  · simp [hasAskedFor, hx, Ne.symm hrr]
              | _ => rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ih (Function.update seen r₀ true)]; congr 1
              cases e.observation with
              | asked r _ _ =>
                  by_cases hrr : r = r₀
                  · subst hrr; simp [hasAskedFor, hx]
                  · simp [Function.update_of_ne hrr, hasAskedFor, hx, Ne.symm hrr]
              | _ => rfl
      | _ =>
          simp only [List.cons_append, ih seen]; congr 1
          cases e.observation with | asked r _ _ => simp [hasAskedFor, hx] | _ => rfl

private theorem postRebootView_append_lt {Msg : Type} (r_r δ_r : ℝ)
    (v : List (Event H R (Msg × CodedSend))) {e : Event H R (Msg × CodedSend)}
    (hlt : e.reading < r_r) : postRebootView r_r δ_r (v ++ [e]) = postRebootView r_r δ_r v := by
  unfold postRebootView
  simp only [List.filter_append, List.filter_cons, decide_eq_false (not_le.mpr hlt),
    Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]

private theorem postRebootView_append_ge {Msg : Type} (r_r δ_r : ℝ)
    (v : List (Event H R (Msg × CodedSend))) {e : Event H R (Msg × CodedSend)}
    (hge : r_r ≤ e.reading) :
    postRebootView r_r δ_r (v ++ [e]) = if isFirstPostAsked r_r v e then postRebootView r_r δ_r v
      else postRebootView r_r δ_r v ++ [shiftEvent δ_r e] := by
  unfold postRebootView isFirstPostAsked
  simp only [List.filter_append, List.filter_cons, decide_eq_true hge, ↓reduceIte,
    List.filter_nil, dropFirstAsked_append]
  cases e.observation with
  | asked r _ _ => cases h : hasAskedFor r (v.filter fun x => decide (r_r ≤ x.reading)) <;> simp [h]
  | _ => simp

private theorem postRebootView_sorted (r_r δ_r : ℝ)
    {v : List (Event H R (Msg H R ℝ × CodedSend))}
    (hs : v.Pairwise fun a b => a.reading ≤ b.reading) :
    ((postRebootView r_r δ_r v).map toHostEvent).Pairwise fun a b => a.reading ≤ b.reading := by
  unfold postRebootView; rw [List.map_map, List.pairwise_map]
  exact (hs.sublist ((dropFirstAsked_sublist _ _).trans List.filter_sublist)).imp fun h => by
    change _ + δ_r ≤ _ + δ_r; linarith

private theorem withHostReboot_append_pre [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (h₀ : H) (r_r r_wake δ_r : ℝ) (v : List (Event H R (Msg × CodedSend)))
    {e : Event H R (Msg × CodedSend)} (hlt : e.reading < r_r) :
    withHostReboot σ h₀ r_r r_wake δ_r h₀ (v ++ [e]) = σ h₀ (v ++ [e]) := by
  unfold withHostReboot; simp [hlt]

private theorem withHostReboot_append_offline [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (h₀ : H) (r_r r_wake δ_r : ℝ)
    (v : List (Event H R (Msg × CodedSend))) {e : Event H R (Msg × CodedSend)}
    (hge : r_r ≤ e.reading) (hlt : e.reading < r_wake) :
    withHostReboot σ h₀ r_r r_wake δ_r h₀ (v ++ [e]) = ⟨[], [], fun _ => none⟩ := by
  unfold withHostReboot; simp [not_lt.mpr hge, hlt]

private theorem withHostReboot_append_post_first [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (h₀ : H) {r_r r_wake : ℝ} (hrrw : r_r ≤ r_wake) (δ_r : ℝ)
    (v : List (Event H R (Msg × CodedSend))) {e : Event H R (Msg × CodedSend)}
    (hge : r_wake ≤ e.reading) (hfa : isFirstPostAsked r_wake v e = true) :
    withHostReboot σ h₀ r_r r_wake δ_r h₀ (v ++ [e]) = ⟨[], [], fun _ => none⟩ := by
  unfold withHostReboot; simp [not_lt.mpr (hrrw.trans hge), not_lt.mpr hge, hfa]

private theorem withHostReboot_append_post_step [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (h₀ : H) {r_r r_wake : ℝ} (hrrw : r_r ≤ r_wake) (δ_r : ℝ)
    (v : List (Event H R (Msg × CodedSend))) {e : Event H R (Msg × CodedSend)}
    (hge : r_wake ≤ e.reading) (hfa : isFirstPostAsked r_wake v e = false) :
    let act := σ h₀ (postRebootView r_wake δ_r v ++ [shiftEvent δ_r e])
    withHostReboot σ h₀ r_r r_wake δ_r h₀ (v ++ [e]) =
      ⟨act.sends, act.timers.map (· - δ_r), act.plays⟩ := by
  unfold withHostReboot
  simp [not_lt.mpr (hrrw.trans hge), not_lt.mpr hge, hfa, postRebootView_append_ge r_wake δ_r v hge]

/-! ### 4.2 Budget and step safety under single-device reset and single-host reboot -/

section PartialSafety

variable [DecidableEq H]

/-- **Deterministic step safety (`WithinStep`) under single-speaker device reset.** -/
theorem unifiedSolution_deviceReset_withinStep (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ)
    (w : World H R) (r₀ : Fin R) (t_r Δ_s δ_d : ℝ) (la : ℕ+) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).WithinStep
      (worldDeviceReset w r₀ t_r Δ_s δ_d) la u :=
  unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow _ la

private theorem pStepRecv_keeps (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (st : UnifiedState H R ℝ) (now : ℝ) (o : H) (m : Msg H R ℝ) (b : List ℕ) (s : ℝ) :
    (unifiedStepReceived cfg up h st now o m b s).state.log = st.log
      ∧ (unifiedStepReceived cfg up h st now o m b s).state.lastPlayed = st.lastPlayed := by
  cases m with
  | ping _ | edgeReport _ _ => simp only [unifiedStepReceived]; split_ifs <;> exact ⟨rfl, rfl⟩
  | sync _ => simp only [unifiedStepReceived, unifiedApplySync]; split_ifs <;> exact ⟨rfl, rfl⟩
  | audio _ _ _ _ _ _ =>
      simp only [unifiedStepReceived, unifiedReceiveAudio, unifiedApplySync]
      split_ifs <;> exact ⟨rfl, rfl⟩
  | feedback _ _ _ =>
      simp only [unifiedStepReceived, unifiedReceiveFeedback]; split_ifs <;> exact ⟨rfl, rfl⟩
  | pong _ _ _ =>
      simp only [unifiedStepReceived, unifiedReceivePong]; by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]; cases unifiedPeerEdge up.base now _ <;> exact ⟨rfl, rfl⟩
      · simp only [hh, ↓reduceIte]; split_ifs <;> exact ⟨rfl, rfl⟩

private def pSendCost (cfg : UnifiedConfig H R ℝ) (o : Option (ℕ × ℕ)) : ℕ :=
  if o.isSome then cfg.capBlock else 0

private def pRunSends (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (view : List (HostEvent H R ℝ)) : List (ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)) :=
  (view.foldl (fun acc e => let r := unifiedStepHost Nat.floor Int.floor cfg up h acc.1 e
    (r.1, acc.2 ++ r.2.sends.map (Prod.mk e.reading))) (UnifiedState.init, [])).2

private theorem pRunSends_append (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (view : List (HostEvent H R ℝ)) (e : HostEvent H R ℝ) :
    pRunSends cfg up h (view ++ [e]) = pRunSends cfg up h view
      ++ (unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h view).1 e).2.sends.map
          (Prod.mk e.reading) := by
  have hfst : ∀ (v : List (HostEvent H R ℝ))
      (acc : UnifiedState H R ℝ × List (ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)))
      (act : HostAction H R ℝ),
      (v.foldl (fun a x => let r := unifiedStepHost Nat.floor Int.floor cfg up h a.1 x
        (r.1, a.2 ++ r.2.sends.map (Prod.mk x.reading))) acc).1
        = (v.foldl (fun a x => unifiedStepHost Nat.floor Int.floor cfg up h a.1 x)
            (acc.1, act)).1 := fun v => by
    induction v with | nil => intro _ _; rfl | cons _ _ ih => intro _ _; exact ih _ _
  simp only [pRunSends, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hfst view (UnifiedState.init, []) ⟨[], [], []⟩]; rfl

private theorem pRunSends_fits (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H) :
    ∀ {view : List (HostEvent H R ℝ)}, view.Pairwise (fun a b => a.reading ≤ b.reading) →
      (∀ c, (∀ e ∈ view, e.reading ≤ c) →
        GateInvariant (unifiedLaneBudget up.base) (pSendCost cfg) physRateBound c
          (runUnifiedHostStep Nat.floor Int.floor cfg up h view).1.log (pRunSends cfg up h view))
      ∧ ∀ c l d, FitsBudget (unifiedLaneBudget up.base l)
        ((laneSends (pSendCost cfg) l d (pRunSends cfg up h view)).filter
          fun x => decide (x.1 ≤ c ∧ c - x.1 ≤ physRateBound)) := by
  have hgate : ∀ st e, ∃ cands,
      (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.log
        = (gateSends (unifiedLaneBudget up.base) (pSendCost cfg) physRateBound e.reading st.log
            cands).1
      ∧ (unifiedStepHost Nat.floor Int.floor cfg up h st e).2.sends
        = (gateSends (unifiedLaneBudget up.base) (pSendCost cfg) physRateBound e.reading st.log
            cands).2 := fun st ⟨now, obs⟩ => by
    unfold unifiedStepHost; dsimp only
    set st0 := if st.ticking then st else { st with epochStart := now }
    have h0 : st0.log = st.log := by dsimp only [st0]; split_ifs <;> rfl
    set o : UnifiedOutcome H R ℝ := match obs with
      | .handed f r => unifiedStepHanded cfg up h st0 now f r
      | .asked r o rep => unifiedStepAsked Nat.floor cfg up h st0 now r o rep
      | .received o m b s => unifiedStepReceived cfg up h st0 now o m b s
      | .timer => unifiedStepTimer cfg up h st0 now
    have hlog : o.state.log = st.log := by
      dsimp only [o]; cases obs with
      | handed _ _ => simp [unifiedStepHanded, h0]
      | asked _ _ _ => simp [unifiedStepAsked, h0]
      | timer => simp only [unifiedStepTimer]; split_ifs <;> simp [h0]
      | received _ _ _ _ => rw [(pStepRecv_keeps cfg up h st0 now _ _ _ _).1, h0]
    refine ⟨(if h = cfg.sender then o.audio else []).map (fun a => (a.1, a.2.1, some a.2.2))
      ++ o.ctrl.map fun c => (c.1, c.2, none), ?_, ?_⟩
    · rw [← hlog]; cases obs <;> rfl
    · rw [← hlog]; cases obs <;> rfl
  intro view; induction view using List.reverseRecOn with
  | nil =>
      intro _; exact ⟨fun _ _ _ _ _ _ => ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩,
        fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  | append_singleton v e ih =>
      intro hv; rw [List.pairwise_append] at hv
      obtain ⟨hv, -, hle⟩ := hv; obtain ⟨ih1, ih2⟩ := ih hv
      obtain ⟨cands, hlog, hsends⟩ := hgate (runUnifiedHostStep Nat.floor Int.floor cfg up h v).1 e
      have hinv := gateSends_invariant (pRunSends cfg up h v) cands
        ((runUnifiedHostStep Nat.floor Int.floor cfg up h v).1.log, [])
        (by rw [List.map_nil, List.append_nil]
            exact ih1 e.reading fun a ha => hle a ha e (List.mem_singleton_self e))
      have hcat : (runUnifiedHostStep Nat.floor Int.floor cfg up h (v ++ [e])).1
          = (unifiedStepHost Nat.floor Int.floor cfg up h
              (runUnifiedHostStep Nat.floor Int.floor cfg up h v).1 e).1 := by
        simp [runUnifiedHostStep]
      change GateInvariant _ _ _ _ (gateSends (unifiedLaneBudget up.base) (pSendCost cfg)
        physRateBound e.reading _ cands).1 (pRunSends cfg up h v ++ (gateSends
        (unifiedLaneBudget up.base) (pSendCost cfg) physRateBound e.reading _ cands).2.map
        (Prod.mk e.reading)) at hinv
      rw [← hlog, ← hsends, ← pRunSends_append, ← hcat] at hinv
      refine ⟨fun c hc c' hc' => hinv c'
        ((hc e (List.mem_append_right _ (List.mem_singleton_self e))).trans hc'), fun c l d => ?_⟩
      rcases lt_or_ge c e.reading with hlt | hge
      · have hnil : (laneSends (pSendCost cfg) l d ((unifiedStepHost Nat.floor Int.floor cfg up h
            (runUnifiedHostStep Nat.floor Int.floor cfg up h v).1 e).2.sends.map
            (Prod.mk e.reading))).filter (fun x => decide (x.1 ≤ c ∧ c - x.1 ≤ physRateBound))
            = [] := List.filter_eq_nil_iff.2 fun x hx => by
          obtain ⟨y, hy, hyx⟩ := mem_laneSends hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
          simp only [decide_eq_true_eq, not_and, not_le]
          exact fun hxc => absurd hxc (by rw [← hyx]; exact not_le.2 hlt)
        rw [pRunSends_append, laneSends_append, List.filter_append, hnil, List.append_nil]
        exact ih2 c l d
      · exact (hinv c hge l d).2.of_sublist (List.monotone_filter_right _ fun x hx => by
          simp only [decide_eq_true_eq] at hx ⊢; exact hx.2)

private theorem pBudget_of_forall₂ (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (i j : H) (t : Time) {clk : Time → ℝ}
    (hmono : StrictMono clk) (hclk : clk (t + 1) - clk t ≤ physRateBound)
    {view : List (HostEvent H R ℝ)} (hsort : view.Pairwise fun a b => a.reading ≤ b.reading)
    {sentSub : List (Sent H)}
    (hF0 : List.Forall₂ (fun (s : Sent H) (x : ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)) =>
        clk s.time = x.1 ∧ s.destination = x.2.1
          ∧ s.frames ≤ pSendCost (UnifiedConfig.ofDeployment dep) x.2.2.2)
      sentSub (pRunSends (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u adaptTime ermWindow) i view)) :
    let win := sentSub.filter fun s => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1)
    win.length ≤ dep.messages ∧ (win.map Sent.frames).sum ≤ dep.frames := by
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set cfg := UnifiedConfig.ofDeployment dep; set G := pRunSends cfg up i view
  have hlanes : up.base.pingMsgs + up.base.pongMsgs + up.base.reportMsgs + up.base.fbMsgs
      + up.base.freshMsgs + up.base.retxMsgs = dep.messages
      ∧ up.base.freshFrames + up.base.retxFrames = dep.frames :=
    deriveUnifiedParams_lanes Nat.floor Real.sqrt cfg
      lookahead (ObjectiveWeights.ofWeights c) u adaptTime ermWindow
  set q : ℝ × H × Msg H R ℝ × Option (ℕ × ℕ) → Bool := fun x =>
    decide (x.2.1 = j ∧ clk t ≤ x.1 ∧ x.1 < clk (t + 1)) with hq
  have hF := List.rel_filter
    (p := fun s : Sent H => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1)) (q := q)
    (fun s x ⟨h1, h2, _⟩ => by
      simp only [hq, decide_eq_true_eq]; rw [← h1, ← h2, hmono.le_iff_le, hmono.lt_iff_lt]) hF0
  have hfits := (pRunSends_fits cfg up i hsort).2 (clk t + physRateBound)
  have hlane : ∀ l, (G.filter fun x => q x && decide (x.2.2.1.lane = l)).length
        ≤ (unifiedLaneBudget up.base l).1
      ∧ ((G.filter fun x => q x && decide (x.2.2.1.lane = l)).map
        fun x => pSendCost cfg x.2.2.2).sum ≤ (unifiedLaneBudget up.base l).2 := fun l => by
    have hsub : ((G.filter fun x => q x && decide (x.2.2.1.lane = l)).map
        fun x => (x.1, pSendCost cfg x.2.2.2)).Sublist
        ((laneSends (pSendCost cfg) l j G).filter fun x =>
          decide (x.1 ≤ clk t + physRateBound ∧ clk t + physRateBound - x.1 ≤ physRateBound)) := by
      rw [laneSends, List.filter_map, List.filter_filter]
      refine (List.monotone_filter_right _ fun x hx => ?_).map _
      simp only [hq, Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply] at hx ⊢
      exact ⟨⟨by linarith only [hx.1.2.2, hclk], by linarith only [hx.1.2.1]⟩, hx.2, hx.1.1⟩
    obtain ⟨h1, h2⟩ := (hfits l j).of_sublist hsub
    rw [List.length_map] at h1; rw [List.map_map] at h2; exact ⟨h1, h2⟩
  refine ⟨?_, (forall₂_sum_le (fun _ _ h => h.2.2) hF).trans ?_⟩
  · rw [hF.length_eq, ← sum_map_one, sum_filter_lanes (fun x => x.2.2.1.lane) _ q G,
      sum_map_one, sum_map_one, sum_map_one, sum_map_one, sum_map_one, sum_map_one, ← hlanes.1]
    have := (hlane .ping).1; have := (hlane .pong).1; have := (hlane .report).1
    have := (hlane .timerFeedback).1; have := (hlane .audioFresh).1; have := (hlane .audioRetx).1
    simp only [unifiedLaneBudget] at *; omega
  · rw [sum_filter_lanes (fun x => x.2.2.1.lane) _ q G, ← hlanes.2]
    have := (hlane .ping).2; have := (hlane .pong).2; have := (hlane .report).2
    have := (hlane .timerFeedback).2; have := (hlane .audioFresh).2; have := (hlane .audioRetx).2
    simp only [unifiedLaneBudget] at *; omega

private theorem pWithinBudget_core (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (p : UnifiedSpace H R) (w : World H R)
    (hclk_eq : w.clock = (unifiedWorld dep p).clock) (rb : Option (H × Time × ℝ × ℝ)) (la : ℕ+)
    (n : ℕ) (i j : H) (t : Time)
    (hi : match rb with | none => True | some (h₀, t_r, _, _) => i ≠ h₀ ∨ t_r ≤ t) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let σ_eff := match rb with
      | none => σ
      | some (h₀, t_r, Δ_down, δ_r) =>
          withHostReboot σ h₀ ((w.clock h₀).read t_r) ((w.clock h₀).read (t_r + max 0 Δ_down)) δ_r
    let win := (σ_eff.states w la n).sent.filter fun s =>
      s.origin = i ∧ s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1
    win.length ≤ dep.messages ∧ (win.map Sent.frames).sum ≤ dep.frames := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  have hclk0 : (w.clock i).read (t + 1) - (w.clock i).read t ≤ physRateBound := by
    rw [hclk_eq]; have h1 := unifiedWorld_clock_sub_le dep p i
      (le_add_of_nonneg_right zero_le_one : t ≤ t + 1); rwa [add_sub_cancel_left, mul_one] at h1
  have hUnmod : ∀ (σ' : CodedSolution H R (Msg H R ℝ)), (∀ v, σ' i v = σ i v) →
      let win := (σ'.states w la n).sent.filter fun s =>
        s.origin = i ∧ s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1
      win.length ≤ dep.messages ∧ (win.map Sent.frames).sum ≤ dep.frames := fun σ' hagree => by
    have hF0 : ∀ m, List.Forall₂ (fun (s : Sent H) (x : ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)) =>
          (w.clock i).read s.time = x.1 ∧ s.destination = x.2.1 ∧ s.frames ≤ pSendCost cfg x.2.2.2)
        ((σ'.states w la m).sent.filter fun s => s.origin = i)
        (pRunSends cfg up i (((σ'.states w la m).views i).map toHostEvent)) := fun m => by
      induction m with
      | zero => exact List.Forall₂.nil
      | succ m ih =>
          obtain ⟨h, obs, hv, hs, -⟩ := states_succ_cases σ' w la m
          rw [hv, hs, List.filter_append]; by_cases hh : h = i
          · rcases hh with rfl
            rw [Function.update_self, List.map_append, List.map_singleton, pRunSends_append, hagree]
            refine List.rel_append ih ?_
            rw [List.filter_eq_self.2 fun s hs' => by
              obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs'; simp]
            simp only [σ, unifiedSolution, HostAction.toCodedAction, List.map_map, List.map_append,
              List.map_singleton, runUnifiedHostStep, List.foldl_append,
              List.foldl_cons, List.foldl_nil]
            rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
            exact fun _ _ => ⟨rfl, rfl, codedSendOf_cost_le cfg.toNeutralTold _ _ _⟩
          · rw [Function.update_of_ne (Ne.symm hh), (List.filter_eq_nil_iff (l := List.map _ _)).2
                fun s hs' => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs'; simpa using hh,
              List.append_nil]; exact ih
    have hwin : ((σ'.states w la n).sent.filter fun s => s.origin = i ∧ s.destination = j
          ∧ t ≤ s.time ∧ s.time < t + 1) =
          ((σ'.states w la n).sent.filter fun s => s.origin = i).filter
          fun s => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1) := by
      rw [List.filter_filter]
      exact List.filter_congr fun s _ => by by_cases h : s.origin = i <;> simp [h]
    dsimp only; rw [hwin]
    exact pBudget_of_forall₂ dep lookahead c u adaptTime ermWindow i j t
      (w.clock i).strictMono hclk0
      ((List.pairwise_map (f := toHostEvent)).2 (views_reading_sorted σ' w la i n).1) (hF0 n)
  cases rb with
  | none => exact hUnmod σ fun _ => rfl
  | some p4 =>
      rcases p4 with ⟨h₀, t_r, Δ_down, δ_r⟩
      set t_wake := t_r + max 0 Δ_down
      set r_r := (w.clock h₀).read t_r; set r_wake := (w.clock h₀).read t_wake
      have htw : t_r ≤ t_wake := le_add_of_nonneg_right (le_max_left 0 Δ_down)
      have hrrw : r_r ≤ r_wake := (w.clock h₀).strictMono.monotone htw
      set σ_r := withHostReboot σ h₀ r_r r_wake δ_r
      rcases eq_or_ne i h₀ with rfl | hne
      · have ht : t_r ≤ t := hi.resolve_left (not_not.mpr rfl)
        set clk : Time → ℝ := fun τ => (w.clock i).read τ + δ_r
        have hF0 : ∀ m, List.Forall₂ (fun (s : Sent H) (x : ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)) =>
              clk s.time = x.1 ∧ s.destination = x.2.1 ∧ s.frames ≤ pSendCost cfg x.2.2.2)
            ((σ_r.states w la m).sent.filter fun s => decide (s.origin = i ∧ t_r ≤ s.time))
            (pRunSends cfg up i ((postRebootView r_wake δ_r ((σ_r.states w la m).views i)).map
              toHostEvent)) := fun m => by
          induction m with
          | zero => exact List.Forall₂.nil
          | succ m ih =>
              obtain ⟨h, obs, hv, hs, -⟩ := states_succ_cases σ_r w la m
              rw [hv, hs, List.filter_append]; by_cases hh : h = i
              · rcases hh with rfl; rw [Function.update_self]
                set ev : Event H R (Msg H R ℝ × CodedSend) :=
                  ⟨(w.clock h).read (σ_r.eventTime w la m), obs⟩
                by_cases htr : σ_r.eventTime w la m < t_r
                · rw [postRebootView_append_lt r_wake δ_r _
                      ((w.clock h).strictMono (lt_of_lt_of_le htr htw)),
                    (List.filter_eq_nil_iff (l := List.map _ _)).2 fun s hs' => by
                      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs'; simp [not_le.mpr htr],
                    List.append_nil]; exact ih
                · push Not at htr
                  by_cases htw_lt : σ_r.eventTime w la m < t_wake
                  · have hge_r : r_r ≤ ev.reading := (w.clock h).strictMono.monotone htr
                    have hlt_w : ev.reading < r_wake := (w.clock h).strictMono htw_lt
                    have h0 := withHostReboot_append_offline σ h r_r r_wake δ_r
                      ((σ_r.states w la m).views h) hge_r hlt_w
                    rw [postRebootView_append_lt r_wake δ_r _ hlt_w]
                    change List.Forall₂ _
                      (_ ++ (List.map _ (withHostReboot σ h r_r r_wake δ_r h _).sends).filter _) _
                    rw [h0, List.map_nil, List.filter_nil, List.append_nil]; exact ih
                  · push Not at htw_lt
                    have hge : r_wake ≤ ev.reading := (w.clock h).strictMono.monotone htw_lt
                    rw [postRebootView_append_ge r_wake δ_r _ hge]
                    by_cases hfa : isFirstPostAsked r_wake ((σ_r.states w la m).views h) ev = true
                    · have h0 := withHostReboot_append_post_first σ h hrrw δ_r _ hge hfa
                      rw [ite_eq_left hfa]; change List.Forall₂ _
                        (_ ++ (List.map _ (withHostReboot σ h r_r r_wake δ_r h _).sends).filter _) _
                      rw [h0, List.map_nil, List.filter_nil, List.append_nil]; exact ih
                    · have h1 := withHostReboot_append_post_step σ h hrrw δ_r _ hge
                        (Bool.eq_false_iff.mpr hfa)
                      rw [ite_eq_right hfa, List.map_append, List.map_singleton, pRunSends_append]
                      change List.Forall₂ _
                        (_ ++ (List.map _ (withHostReboot σ h r_r r_wake δ_r h _).sends).filter _) _
                      rw [h1]; refine List.rel_append ih ?_
                      rw [List.filter_eq_self.2 fun s hs' => by
                        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs'; simp [htr]]
                      simp only [σ, unifiedSolution, HostAction.toCodedAction, List.map_map,
                        List.map_append, List.map_singleton, runUnifiedHostStep, List.foldl_append,
                        List.foldl_cons, List.foldl_nil]
                      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
                      exact fun _ _ => ⟨rfl, rfl, codedSendOf_cost_le cfg.toNeutralTold _ _ _⟩
              · rw [Function.update_of_ne (Ne.symm hh),
                  (List.filter_eq_nil_iff (l := List.map _ _)).2
                    fun s hs' => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs'; simp [hh],
                  List.append_nil]; exact ih
        have hwin : ((σ_r.states w la n).sent.filter fun s => s.origin = i ∧ s.destination = j
              ∧ t ≤ s.time ∧ s.time < t + 1)
            = ((σ_r.states w la n).sent.filter fun s => decide (s.origin = i ∧ t_r ≤ s.time)).filter
                fun s => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1) := by
          rw [List.filter_filter]; refine List.filter_congr fun s _ => ?_
          by_cases ho : s.origin = i <;> by_cases hd : s.destination = j <;>
            by_cases h1 : t ≤ s.time <;> by_cases h2 : s.time < t + 1 <;>
            simp [ho, hd, h1, h2]; exact ht.trans h1
        dsimp only; rw [hwin]
        exact pBudget_of_forall₂ dep lookahead c u adaptTime ermWindow i j t
          (fun _ _ hab => by dsimp only [clk]; linarith [(w.clock i).strictMono hab])
          (by dsimp only [clk]; linarith)
          (postRebootView_sorted r_wake δ_r (views_reading_sorted σ_r w la i n).1) (hF0 n)
      · exact hUnmod σ_r fun v => by dsimp only [σ_r, withHostReboot]; rw [ite_eq_right hne]

/-- **Deterministic per-link budget (`WithinBudget`) under single-speaker device reset.** -/
theorem unifiedSolution_deviceReset_withinBudget (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (p : UnifiedSpace H R)
    (r₀ : Fin R) (t_r Δ_s δ_d : ℝ) (la : ℕ+) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).WithinBudget
      (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) la dep.messages dep.frames :=
  fun n i j t => pWithinBudget_core dep lookahead c u adaptTime ermWindow p
    (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) rfl none la n i j t trivial

/-- **Per-host budget safety under single-host reboot with offline downtime:** every host `i ≠ h₀`
obeys `(dep.messages, dep.frames)` in every 1-second window `[t, t + 1)`, and `h₀` obeys
`(dep.messages, dep.frames)` in every window from reboot onward (`t_r ≤ t`, emitting zero packets
during offline downtime `[t_r, t_r + max 0 Δ_down)`). -/
theorem unifiedSolution_hostReboot_withinBudget (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (p : UnifiedSpace H R)
    (h₀ : H) (t_r Δ_down δ_r : ℝ) (la : ℕ+) (n : ℕ) (i j : H) (t : Time)
    (hi : i ≠ h₀ ∨ t_r ≤ t) :
    let w := unifiedWorld dep p
    let σ_r := withHostReboot (unifiedSolution dep lookahead c u adaptTime ermWindow)
      h₀ ((w.clock h₀).read t_r) ((w.clock h₀).read (t_r + max 0 Δ_down)) δ_r
    let inWindow := (σ_r.states w la n).sent.filter fun s =>
      s.origin = i ∧ s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1
    inWindow.length ≤ dep.messages ∧ (inWindow.map Sent.frames).sum ≤ dep.frames :=
  pWithinBudget_core dep lookahead c u adaptTime ermWindow p _ rfl (some (h₀, t_r, Δ_down, δ_r))
    la n i j t hi

private theorem views_asked_lt_askedNext {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (r : Fin R) :
    ∀ (n : ℕ), ∀ e ∈ (σ.states w la n).views (w.host r), ∀ outs rep,
      e.observation = .asked r outs rep →
      ∃ b < (σ.states w la n).askedNext r,
        e.reading = (w.clock (w.host r)).read ((w.speaker r).asked b) := fun n => by
  induction n with
  | zero => intro _ h; cases h
  | succ n ih =>
      obtain ⟨h, obs, hv, -, hobs⟩ := states_succ_cases σ w la n
      have hmono := askedNext_monotone σ w la r (Nat.le_succ n)
      intro e he outs rep hEq; rw [hv] at he; by_cases hh : h = w.host r
      · rcases hh with rfl; rw [Function.update_self] at he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨b, hb, hr⟩ := ih e he outs rep hEq; exact ⟨b, lt_of_lt_of_le hb hmono, hr⟩
        · rw [List.mem_singleton.mp he] at hEq ⊢; have he0 := (hobs r outs rep hEq).2
          have ht : σ.eventTime w la n = (w.speaker r).asked ((σ.states w la n).askedNext r) := by
            unfold CodedSolution.eventTime; simp [he0, State.key]
          exact ⟨_, by rw [askedNext_succ_of_asked σ w la he0]; exact Nat.lt_succ_self _,
            by rw [ht]⟩
      · rw [Function.update_of_ne (Ne.symm hh)] at he
        obtain ⟨b, hb, hr⟩ := ih e he outs rep hEq; exact ⟨b, lt_of_lt_of_le hb hmono, hr⟩

/-- **Adjacent-sample speed bound under single-host reboot with offline downtime:** for EVERY
speaker `r : Fin R` (whether on `h₀` or on `h ≠ h₀`), adjacent played samples satisfy
`|y - x - 1| ≤ u`. -/
theorem unifiedSolution_hostReboot_adj_step (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ)
    (w : World H R) (h₀ : H) (t_r Δ_down δ_r : ℝ) (la : ℕ+) (r : Fin R) {k : ℕ} {x y : ℝ}
    (hx : hostRebootPlays (unifiedSolution dep lookahead c u adaptTime ermWindow)
      w la h₀ t_r Δ_down δ_r r k = some x)
    (hy : hostRebootPlays (unifiedSolution dep lookahead c u adaptTime ermWindow)
      w la h₀ t_r Δ_down δ_r r (k + 1) = some y) :
    |y - x - 1| ≤ u := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set r_r := (w.clock h₀).read t_r
  set r_wake := (w.clock h₀).read (t_r + max 0 Δ_down)
  have hrrw : r_r ≤ r_wake :=
    (w.clock h₀).strictMono.monotone (le_add_of_nonneg_right (le_max_left 0 Δ_down))
  set σ_r := withHostReboot σ h₀ r_r r_wake δ_r
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  obtain ⟨b₁, n₁, hk₁, hb₁, he₁, hx'⟩ := exists_asked_step_of_plays σ_r w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, hy'⟩ := exists_asked_step_of_plays σ_r w la hy
  let selView (usePost : Bool) (v : List (Event H R (Msg H R ℝ × CodedSend))) :=
    if usePost then postRebootView r_wake δ_r v else v
  let lastAt (usePost : Bool) (n : ℕ) : Option (ℕ × ℝ) :=
    (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
      ((selView usePost ((σ_r.states w la n).views (w.host r))).map toHostEvent)).1.lastPlayed r
  have hlp_ne : ∀ st (e : HostEvent H R ℝ), (∀ outs rep, e.obs ≠ .asked r outs rep) →
      (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st e).1.lastPlayed r
        = st.lastPlayed r := fun st ⟨now, obs⟩ hr => by
    unfold unifiedStepHost; dsimp only
    set st0 := if st.ticking then st else { st with epochStart := now }
    have h0 : st0.lastPlayed = st.lastPlayed := by dsimp only [st0]; split_ifs <;> rfl
    cases obs with
    | handed _ _ => simp [unifiedStepHanded, h0]
    | asked r' o rep =>
        have hne : r ≠ r' := fun h => hr o rep (by rw [h])
        simp [unifiedStepAsked, Function.update_of_ne hne, h0]
    | timer => simp only [unifiedStepTimer]; split_ifs <;> simp [h0]
    | received _ _ _ _ => rw [(pStepRecv_keeps cfg up (w.host r) st0 now _ _ _ _).2, h0]
  have hno_step : ∀ usePost n,
      earliest ((σ_r.states w la n).toState.key w) (σ_r.states w la n).toState.due
        ≠ some (.asked r ((σ_r.states w la n).askedNext r)) →
      lastAt usePost (n + 1) = lastAt usePost n := fun usePost n hne => by
    obtain ⟨h, obs, hv, -, hobs⟩ := states_succ_cases σ_r w la n
    dsimp only [lastAt]; rw [hv]; by_cases hh : h = w.host r
    · rcases hh with rfl; rw [Function.update_self]
      set ev : Event H R (Msg H R ℝ × CodedSend) :=
        ⟨(w.clock (w.host r)).read (σ_r.eventTime w la n), obs⟩
      have hne_obs : ∀ outs rep, obs ≠ .asked r outs rep := fun o rep h => hne (hobs r o rep h).2
      have hstep : ∀ v e', (∀ outs rep, e'.obs ≠ .asked r outs rep) →
          (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r) (v ++ [e'])).1.lastPlayed r
            = (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r) v).1.lastPlayed r :=
        fun v e' h' => by
          simp only [runUnifiedHostStep, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact hlp_ne _ e' h'
      cases usePost with
      | true =>
          dsimp only [selView]; simp only [↓reduceIte]; by_cases hlt : ev.reading < r_wake
          · rw [postRebootView_append_lt r_wake δ_r _ hlt]
          · rw [postRebootView_append_ge r_wake δ_r _ (not_lt.mp hlt)]; split_ifs
            · rfl
            · rw [List.map_append, List.map_singleton]
              exact hstep _ _ fun _ _ hc => by
                cases obs <;> simp [ev, shiftEvent, shiftObs, toHostEvent, toObs] at hc
                exact hne_obs _ _ (by rw [hc.1])
      | false =>
          dsimp only [selView]; simp only [Bool.false_eq_true, ↓reduceIte,
            List.map_append, List.map_singleton]
          exact hstep _ _ fun _ _ hc => by
            cases obs <;> simp [ev, toHostEvent, toObs] at hc; exact hne_obs _ _ (by rw [hc.1])
    · rw [Function.update_of_ne (Ne.symm hh)]
  have hasked_at : ∀ {b n k₀ z},
      earliest ((σ_r.states w la n).toState.key w) (σ_r.states w la n).toState.due
        = some (.asked r b) →
      (σ_r (w.host r) ((σ_r.states w la n).views (w.host r)
        ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k₀ = some z →
      let usePost := decide (w.host r = h₀ ∧ r_wake ≤ (w.clock h₀).read ((w.speaker r).asked b))
      ∃ g tg q, lastAt usePost (n + 1)
          = (playBlock up.base g tg (lastAt usePost n) q ((w.speaker r).block b)).1
        ∧ ∀ j, (σ_r (w.host r) ((σ_r.states w la n).views (w.host r)
            ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
              .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays j
          = playAt (playBlock up.base g tg (lastAt usePost n) q ((w.speaker r).block b)).2.2 j := by
    intro b n k₀ z he hz
    set ev : Event H R (Msg H R ℝ × CodedSend) :=
      ⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩
    have hrun : ∀ v now' rep', ∃ g tg q,
        (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
            (v ++ [⟨now', .asked r ((w.speaker r).block b) rep'⟩])).1.lastPlayed r
          = (playBlock up.base g tg ((runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
              v).1.lastPlayed r) q ((w.speaker r).block b)).1
        ∧ ∀ j, ((runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
            (v ++ [⟨now', .asked r ((w.speaker r).block b) rep'⟩])).2.toCodedAction up.base.fecK
            cfg.capBlock).plays j
          = playAt (playBlock up.base g tg ((runUnifiedHostStep Nat.floor Int.floor cfg up
              (w.host r) v).1.lastPlayed r) q ((w.speaker r).block b)).2.2 j :=
        fun v now' rep' => by
      set st := (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r) v).1
      have hst : ∃ g tg q,
          (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
            ⟨now', .asked r ((w.speaker r).block b) rep'⟩).1.lastPlayed r
            = (playBlock up.base g tg (st.lastPlayed r) q ((w.speaker r).block b)).1
          ∧ (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
            ⟨now', .asked r ((w.speaker r).block b) rep'⟩).2.plays
            = (playBlock up.base g tg (st.lastPlayed r) q ((w.speaker r).block b)).2.2 := by
        unfold unifiedStepHost; dsimp only
        set st0 := if st.ticking then st else { st with epochStart := now' }
        have hlp : st0.lastPlayed r = st.lastPlayed r := by dsimp only [st0]; split_ifs <;> rfl
        have hlqr : st0.lqr r = st.lqr r := by dsimp only [st0]; split_ifs <;> rfl
        unfold unifiedStepAsked; dsimp only
        rw [Function.update_self, hlp, hlqr]; exact ⟨_, _, _, rfl, rfl⟩
      obtain ⟨g, tg, q, h1, h2⟩ := hst
      refine ⟨g, tg, q, ?_, fun j => ?_⟩
      · simp only [runUnifiedHostStep, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact h1
      · simp only [HostAction.toCodedAction, runUnifiedHostStep, List.foldl_append, List.foldl_cons,
          List.foldl_nil]; exact congrArg (fun l => playAt l j) h2
    by_cases hup : w.host r = h₀ ∧ r_wake ≤ (w.clock h₀).read ((w.speaker r).asked b)
    · obtain ⟨hh, hge⟩ := hup
      have hge' : r_wake ≤ ev.reading := by dsimp only [ev]; rw [hh]; exact hge
      have hfa : isFirstPostAsked r_wake ((σ_r.states w la n).views (w.host r)) ev = false := by
        by_contra ht
        have h0 : withHostReboot σ h₀ r_r r_wake δ_r (w.host r)
            ((σ_r.states w la n).views (w.host r) ++ [ev]) = ⟨[], [], fun _ => none⟩ := by
          have ht' := Bool.eq_true_of_not_eq_false ht
          rw [hh] at ht' ⊢; exact withHostReboot_append_post_first σ h₀ hrrw δ_r _ hge' ht'
        change (withHostReboot σ h₀ r_r r_wake δ_r (w.host r) _).plays k₀ = some z at hz
        rw [h0] at hz; cases hz
      have hact : (withHostReboot σ h₀ r_r r_wake δ_r (w.host r)
            ((σ_r.states w la n).views (w.host r) ++ [ev])).plays
          = (σ (w.host r) (postRebootView r_wake δ_r ((σ_r.states w la n).views (w.host r))
              ++ [shiftEvent δ_r ev])).plays := by
        have hfa' := hfa; rw [hh] at hfa' ⊢
        rw [withHostReboot_append_post_step σ h₀ hrrw δ_r _ hge' hfa']
      obtain ⟨g, tg, q, h1, h2⟩ := hrun
        ((postRebootView r_wake δ_r ((σ_r.states w la n).views (w.host r))).map toHostEvent)
        (ev.reading + δ_r) ((w.speaker r).reported b + δ_r)
      refine ⟨g, tg, q, ?_, fun j => ?_⟩
      · dsimp only [lastAt, selView]; rw [decide_eq_true ⟨hh, hge⟩]; simp only [↓reduceIte]
        rw [asked_step_views σ_r w la he, Function.update_self,
          postRebootView_append_ge r_wake δ_r _ hge', hfa]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_singleton]; exact h1
      · dsimp only [lastAt, selView]; rw [decide_eq_true ⟨hh, hge⟩]; simp only [↓reduceIte]
        change (withHostReboot σ h₀ r_r r_wake δ_r (w.host r) _).plays j = _
        rw [hact]; dsimp only [σ, unifiedSolution]; rw [List.map_append, List.map_singleton]
        exact h2 j
    · have hact : withHostReboot σ h₀ r_r r_wake δ_r (w.host r)
            ((σ_r.states w la n).views (w.host r) ++ [ev])
          = σ (w.host r) ((σ_r.states w la n).views (w.host r) ++ [ev]) := by
        by_cases hh : w.host r = h₀
        · have hlt_w : ev.reading < r_wake :=
            not_le.mp fun hle => hup ⟨hh, by simpa [ev, hh] using hle⟩
          by_cases hlt_r : ev.reading < r_r
          · rw [hh]; exact withHostReboot_append_pre σ h₀ r_r r_wake δ_r _ hlt_r
          · exfalso
            have h0 : withHostReboot σ h₀ r_r r_wake δ_r (w.host r)
                ((σ_r.states w la n).views (w.host r) ++ [ev]) = ⟨[], [], fun _ => none⟩ := by
              rw [hh]; exact withHostReboot_append_offline σ h₀ r_r r_wake δ_r _
                (not_lt.mp hlt_r) hlt_w
            change (withHostReboot σ h₀ r_r r_wake δ_r (w.host r) _).plays k₀ = some z at hz
            rw [h0] at hz; cases hz
        · unfold withHostReboot; rw [ite_eq_right hh]
      obtain ⟨g, tg, q, h1, h2⟩ := hrun (((σ_r.states w la n).views (w.host r)).map toHostEvent)
        ev.reading ((w.speaker r).reported b)
      refine ⟨g, tg, q, ?_, fun j => ?_⟩
      · dsimp only [lastAt, selView]
        rw [decide_eq_false hup]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [asked_step_views σ_r w la he, Function.update_self, List.map_append, List.map_singleton]
        exact h1
      · dsimp only [lastAt, selView]
        rw [decide_eq_false hup]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (withHostReboot σ h₀ r_r r_wake δ_r (w.host r) _).plays j = _
        rw [hact]; dsimp only [σ, unifiedSolution]; rw [List.map_append, List.map_singleton]
        exact h2 j
  obtain ⟨g₁, tg₁, q₁, hl₁, hp₁⟩ := hasked_at he₁ hx'; rw [hp₁] at hx'
  rcases block_succ hk₁ hk₂ with rfl | ⟨rfl, hfirst⟩
  · obtain rfl := asked_step_eq σ_r w la hb₁ he₁ hb₂ he₂; rw [hp₁] at hy'
    exact fold_emit_step hu0 g₁ tg₁ (acc := (_, q₁, [])) rfl (playAt_mem hx') (playAt_mem hy')
  · have hsame_ep :
        decide (w.host r = h₀ ∧ r_wake ≤ (w.clock h₀).read ((w.speaker r).asked (b₁ + 1)))
        = decide (w.host r = h₀ ∧ r_wake ≤ (w.clock h₀).read ((w.speaker r).asked b₁)) := by
      by_cases hh : w.host r = h₀
      · by_cases hge1 : r_wake ≤ (w.clock h₀).read ((w.speaker r).asked b₁)
        · have hge2 := hge1.trans ((w.clock h₀).strictMono.monotone
            ((w.speaker r).asked_mono (Nat.le_succ b₁))); simp [hh, hge1, hge2]
        · by_cases hge2 : r_wake ≤ (w.clock h₀).read ((w.speaker r).asked (b₁ + 1))
          · exfalso
            have hno : hasAskedFor r (((σ_r.states w la n₂).views (w.host r)).filter
                fun e => decide (r_wake ≤ e.reading)) = false := by
              rw [hasAskedFor, List.any_eq_false]; intro e he
              obtain ⟨he1, he2⟩ := List.mem_filter.mp he
              cases hobs : e.observation with
              | asked r' outs rep =>
                  by_cases hrr : r' = r
                  · rcases hrr with rfl
                    obtain ⟨b', hb', hrb⟩ :=
                      views_asked_lt_askedNext σ_r w la r' n₂ e he1 outs rep hobs
                    rw [hb₂] at hb'
                    have hle := (w.clock h₀).strictMono.monotone
                      ((w.speaker r').asked_mono (by omega : b' ≤ b₁))
                    have hge' : r_wake ≤ e.reading := decide_eq_true_eq.mp he2
                    rw [hrb, hh] at hge'; exact absurd (hge'.trans hle) hge1
                  · simp [hrr]
              | _ => simp
            have hfa2 : isFirstPostAsked r_wake ((σ_r.states w la n₂).views h₀)
                ⟨(w.clock h₀).read ((w.speaker r).asked (b₁ + 1)),
                  .asked r ((w.speaker r).block (b₁ + 1))
                    ((w.speaker r).reported (b₁ + 1))⟩ = true := by
              simp [isFirstPostAsked, ← hh, hno]
            have h0 := withHostReboot_append_post_first σ h₀ hrrw δ_r _ hge2 hfa2
            rw [hh] at hy'; dsimp only [σ_r] at hy'; rw [h0] at hy'; cases hy'
          · simp [hh, hge1, hge2]
      · simp [hh]
    set up1 := decide (w.host r = h₀ ∧ r_wake ≤ (w.clock h₀).read ((w.speaker r).asked b₁))
    have hlt₁ := (w.speaker r).first_strictMono (Nat.lt_add_one b₁)
    have hk : k = (w.speaker r).first b₁
        + ((w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) - 1 := by omega
    have hx'' := playAt_mem hx'; rw [hk] at hx''
    have hlast : lastAt up1 (n₁ + 1) = some (k, x) := by
      rw [hl₁, hk]; exact fold_emit_last up.base g₁ tg₁ (by omega) (acc := (_, q₁, [])) rfl hx''
    have hn := asked_step_lt σ_r w la hb₁ hb₂ (Nat.lt_succ_self b₁)
    have hsame : ∀ m, n₁ + 1 ≤ m → m ≤ n₂ → lastAt up1 m = lastAt up1 (n₁ + 1) := by
      intro m hm1 hm2; induction m, hm1 using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
          rw [hno_step up1 m fun he => by
            have ha1 := askedNext_monotone σ_r w la r hm
            have ha2 := askedNext_monotone σ_r w la r (by omega : m ≤ n₂)
            dsimp only at ha1 ha2
            rw [askedNext_succ_of_asked σ_r w la he₁] at ha1; rw [hb₂] at ha2
            have hbn : (σ_r.states w la m).askedNext r = b₁ + 1 := by omega
            rw [hbn] at he; exact absurd (asked_step_eq σ_r w la hbn he hb₂ he₂) (by omega),
            ih (by omega)]
    obtain ⟨g₂, tg₂, q₂, -, hp₂⟩ := hasked_at he₂ hy'; rw [hp₂, hsame_ep] at hy'
    have hy'' := playAt_mem hy'; rw [hsame n₂ hn le_rfl, hlast] at hy''
    unfold playBlock PlaybackDevice.block at hy''; rw [hfirst] at hy''
    exact fold_emit_first hu0 g₂ tg₂ hy''

/-- **Deterministic step safety (`WithinStep`) under single-host reboot with offline downtime:**
for EVERY speaker `r : Fin R` (whether on `h₀` or on `h ≠ h₀`), adjacent played samples satisfy
`|y - x - 1| ≤ u`. -/
theorem unifiedSolution_hostReboot_withinStep (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ)
    (w : World H R) (h₀ : H) (t_r Δ_down δ_r : ℝ) (la : ℕ+) :
    (withHostReboot (unifiedSolution dep lookahead c u adaptTime ermWindow)
      h₀ ((w.clock h₀).read t_r) ((w.clock h₀).read (t_r + max 0 Δ_down)) δ_r).WithinStep w la u :=
  fun r _ _ _ hx hy _ _ =>
    unifiedSolution_hostReboot_adj_step dep lookahead c hu0 adaptTime ermWindow w h₀ t_r Δ_down δ_r
      la r hx hy

/-- **Exact `Silence` lower bound under arbitrary single-host reboots with offline downtime.** -/
theorem unified_silence_hostReboot_restartExpectedCost_ge (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) (h₀ : H) (t_r Δ_down δ_r : ℝ) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ hostRebootExpectedCost dep lookahead c lam h₀ t_r Δ_down δ_r
          (CodedSolution.silence : CodedSolution H R Unit) := by
  have hsil : ∀ r_r r_wake : ℝ,
      withHostReboot (CodedSolution.silence : CodedSolution H R Unit) h₀ r_r r_wake δ_r
      = CodedSolution.silence := fun r_r r_wake => funext fun h => funext fun view => by
    unfold withHostReboot CodedSolution.silence; by_cases hh : h = h₀
    · rw [ite_eq_left hh]; cases view.getLast? with
      | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    · rw [ite_eq_right hh]
  unfold hostRebootExpectedCost hostRebootCost hostRebootPlays; simp only [hsil]
  exact unified_silence_restartExpectedCost_ge dep lookahead c hR hlam

/-- **Exact `Silence` lower bound under single-speaker device timeline reset.** -/
theorem unified_silence_deviceReset_restartExpectedCost_ge (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) (r₀ : Fin R) (t_r Δ_s δ_d : ℝ) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ deviceResetExpectedCost dep lookahead c lam r₀ t_r Δ_s δ_d
          (CodedSolution.silence : CodedSolution H R Unit) := by
  have heq : deviceResetExpectedCost dep lookahead c lam r₀ t_r Δ_s δ_d
        (CodedSolution.silence : CodedSolution H R Unit)
      = codedRestartExpectedCost dep lookahead c lam
          (CodedSolution.silence : CodedSolution H R Unit) := by
    unfold deviceResetExpectedCost codedRestartExpectedCost codedRestartCost
    refine lintegral_congr fun p => ?_
    have h1 : (CodedSolution.silence : CodedSolution H R Unit).plays
        (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead = fun _ _ => none :=
      funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
    have h2 : (CodedSolution.silence : CodedSolution H R Unit).plays
        (unifiedWorld dep p) lookahead = fun _ _ => none :=
      funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
    rw [h1, h2]; congr 1; funext T
    exact worldDeviceReset_accruedCost_eq (unifiedWorld dep p) r₀ t_r Δ_s δ_d _ c T
  rw [heq]; exact unified_silence_restartExpectedCost_ge dep lookahead c hR hlam

end PartialSafety

/-! ### 4.3 Unified causal latency ceiling under single-device reset and single-host reboot -/

section PartialLatency

variable [DecidableEq H]

/-- **Deterministic hard latency ceiling under single-host reboot with clock offset `δ_r`:**
every frame played by `unifiedSolution` under `withHostReboot _ h₀ _ δ_r` has latency at most
`unifiedHardLatencyCap ... + 4 * |δ_r| * exp maxClockLogRate` (matching `unifiedHardLatencyCap`
when `δ_r = 0`). -/
def hostRebootHardLatencyCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (δ_r : ℝ) : ℝ :=
  unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    + 4 * |δ_r| * Real.exp maxClockLogRate

omit [DecidableEq H] in
theorem hostRebootHardLatencyCap_pos (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (δ_r : ℝ) :
    0 < hostRebootHardLatencyCap dep lookahead c u adaptTime ermWindow δ_r := by
  unfold hostRebootHardLatencyCap
  have h1 := unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow
  have h2 : 0 ≤ 4 * |δ_r| * Real.exp maxClockLogRate := by positivity
  linarith

private structure PartialWorldLike (dep : Deployment H R) (p : UnifiedSpace H R)
    (w : World H R) : Prop where
  sender : w.sender = dep.sender
  host : w.host = (unifiedWorld dep p).host
  clock : w.clock = (unifiedWorld dep p).clock
  source : w.source = (unifiedWorld dep p).source
  target : w.target = (unifiedWorld dep p).target
  out : ∀ r, (w.speaker r).out = ((unifiedWorld dep p).speaker r).out
  first : ∀ r, (w.speaker r).first = ((unifiedWorld dep p).speaker r).first
  asked_ge : ∀ r b, ((unifiedWorld dep p).speaker r).asked b ≤ (w.speaker r).asked b

private def effClk (w : World H R) (rb : Option (H × Time × ℝ × ℝ)) (h : H) (t : Time) : ℝ :=
  (w.clock h).read t + match rb with
    | none => 0
    | some (h₀, t_r, Δ_down, δ_r) => if h = h₀ ∧ t_r + max 0 Δ_down ≤ t then δ_r else 0

private def rbJump : Option (H × Time × ℝ × ℝ) → ℝ
  | none => 0
  | some (_, _, _, δ_r) => |δ_r|

private def effSol {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) :
    Option (H × Time × ℝ × ℝ) → CodedSolution H R Msg
  | none => σ
  | some (h₀, t_r, Δ_down, δ_r) =>
      withHostReboot σ h₀ ((w.clock h₀).read t_r) ((w.clock h₀).read (t_r + max 0 Δ_down)) δ_r

private def activeView (w : World H R) (rb : Option (H × Time × ℝ × ℝ)) (h : H)
    (v : List (Event H R (Msg H R ℝ × CodedSend))) : List (Event H R (Msg H R ℝ × CodedSend)) :=
  match rb with
  | none => v
  | some (h₀, t_r, Δ_down, δ_r) =>
      if h = h₀ ∧ v.any (fun e => decide ((w.clock h₀).read t_r ≤ e.reading))
      then postRebootView ((w.clock h₀).read (t_r + max 0 Δ_down)) δ_r v else v

private theorem effClk_time_sub_le (dep : Deployment H R) (p : UnifiedSpace H R)
    (rb : Option (H × Time × ℝ × ℝ)) (h : H) {t₁ t₂ B : Time} (hB : 0 ≤ B)
    (hcl : effClk (unifiedWorld dep p) rb h t₂ - effClk (unifiedWorld dep p) rb h t₁ ≤ B) :
    t₂ - t₁ ≤ (B + rbJump rb) * Real.exp maxClockLogRate := by
  have hrj : 0 ≤ rbJump rb := by cases rb <;> [exact le_rfl; exact abs_nonneg _]
  have hraw : ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
      ≤ B + rbJump rb := by
    unfold effClk at hcl; unfold rbJump
    cases rb with
    | none => linarith
    | some q =>
        rcases q with ⟨h₀, t_r, Δ_down, δ_r⟩; dsimp only at hcl ⊢
        split_ifs at hcl <;> linarith [neg_abs_le δ_r, le_abs_self δ_r]
  rcases le_total t₂ t₁ with hle | hle
  · have : 0 ≤ (B + rbJump rb) * Real.exp maxClockLogRate := by positivity
    linarith
  · have hlo := (StreamingWorld.clockAdvance_sub_bounds
      (PathSample.continuous_hostLogRateAt _ _ (extractRegular p.1 p.2) h)
      (PathSample.abs_hostLogRateAt_le _ _ h) hle).1
    have hread : ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
        = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₂
          - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₁ := by
      change PathSample.hostReading _ _ h t₂ - PathSample.hostReading _ _ h t₁ = _
      unfold PathSample.hostReading; ring
    rw [hread] at hraw
    have hmul := mul_le_mul_of_nonneg_right (hlo.trans hraw) (Real.exp_pos maxClockLogRate).le
    have hinv : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith

private theorem pBrings_nonempty (dep : Deployment H R) (p : UnifiedSpace H R) (b b' : ℕ)
    (hne : (((unifiedWorld dep p).source.brings b).map
      fun n => (n, (unifiedWorld dep p).target n)).isEmpty = false) :
    (((((unifiedWorld dep p).source.brings b).map
        fun n => (n, (unifiedWorld dep p).target n)).head?.map Prod.fst).getD
      (b' * (UnifiedConfig.ofDeployment dep).capBlock))
      = b * (UnifiedConfig.ofDeployment dep).capBlock
    ∧ (unifiedWorld dep p).source.handed b
        - (unifiedWorld dep p).source.capture (b * (UnifiedConfig.ofDeployment dep).capBlock)
      ≤ Real.exp maxClockLogRate * (UnifiedConfig.ofDeployment dep).capBufDur := by
  set w := unifiedWorld dep p; set cfg := UnifiedConfig.ofDeployment dep
  have hcb : cfg.capBlock = dep.devBlockSize none :=
    Nat.max_eq_right (dep.devBlockSize_pos none)
  have hcb_pos := dep.devBlockSize_pos none
  have hkept : w.source.kept b = true := by
    by_contra hk; simp [CaptureDevice.brings, Bool.eq_false_iff.mpr hk] at hne
  have hbr : w.source.brings b =
      List.range' (b * dep.devBlockSize none) (dep.devBlockSize none) := by
    unfold CaptureDevice.brings CaptureDevice.block; rw [hkept]
    change List.range' (b * dep.devBlockSize none)
      ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none) = _
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [hbr, hcb]
    cases hsz : dep.devBlockSize none with
    | zero => omega
    | succ m => simp [List.range']
  · have hlt : w.source.handed b
        < w.source.capture ((b + dep.captureBuffer) * dep.devBlockSize none) :=
      decide_eq_true_eq.mp hkept
    have hsub := (unifiedWorld_capture_sub_bounds dep p
      (Nat.mul_le_mul_right (dep.devBlockSize none) (Nat.le_add_right b dep.captureBuffer))).2
    have hdiff : ((((b + dep.captureBuffer) * dep.devBlockSize none : ℕ) : ℝ)
          - ((b * dep.devBlockSize none : ℕ) : ℝ)) / dep.rate = cfg.capBufDur := by
      unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur; rw [hcb]
      change (((((b + dep.captureBuffer) * dep.devBlockSize none : ℕ) : ℝ)
        - ((b * dep.devBlockSize none : ℕ) : ℝ)) / dep.rate)
        = (dep.captureBuffer : ℝ) * ((dep.devBlockSize none : ℝ) / dep.rate)
      push_cast; ring
    rw [hdiff] at hsub; rw [hcb]; linarith

private theorem pMem_sendAll {Msg : Type} (w : World H R) (h : H) (t : Time) (held : Finset ℕ)
    (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg)
    {m : InFlight H (Msg × CodedSend)} (hm : m ∈ (st.sendAll w h t held sends).inFlight) :
    m ∈ st.inFlight ∨ ∃ s ∈ sends, m.origin = h ∧ m.destination = s.1 ∧ m.contents.1 = s.2.1
      ∧ t < m.arrival := by
  induction sends generalizing st with
  | nil => exact Or.inl hm
  | cons s ss ih =>
      rcases ih (st.send w h t s.1 s.2.1 (s.2.2.authorize held)) hm with h1 | ⟨s', hs', h2⟩
      · unfold CodedState.send at h1
        cases hd : w.network.deliver h s.1 t (st.sentCount h s.1) with
        | none => rw [hd] at h1; exact Or.inl h1
        | some arr =>
            rw [hd] at h1; simp only [List.mem_append, List.mem_singleton] at h1
            rcases h1 with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr ⟨s, List.mem_cons_self, rfl, rfl, rfl, w.network.after h s.1 t _ _ hd⟩
      · exact Or.inr ⟨s', List.mem_cons_of_mem s hs', h2⟩

private theorem pMem_pushBounded {α : Type} {cap : ℕ} {x : α} {l : List α} {y : α}
    (hy : y ∈ pushBounded cap x l) : y = x ∨ y ∈ l := by
  unfold pushBounded at hy
  rcases List.mem_append.mp (List.mem_of_mem_drop hy) with h | h
  · exact Or.inr h
  · exact Or.inl (List.mem_singleton.mp h)

private theorem pStepHost_fields (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (st : UnifiedState H R ℝ) (now : ℝ) (obs : Obs H R ℝ) :
    let st0 := if st.ticking then st else { st with epochStart := now }
    let o := match obs with
      | .handed f r => unifiedStepHanded cfg up h st0 now f r
      | .asked r out rep => unifiedStepAsked Nat.floor cfg up h st0 now r out rep
      | .received orig m b s => unifiedStepReceived cfg up h st0 now orig m b s
      | .timer => unifiedStepTimer cfg up h st0 now
    let res := unifiedStepHost Nat.floor Int.floor cfg up h st ⟨now, obs⟩
    res.1.cache = o.state.cache ∧ res.1.pend = o.state.pend ∧ res.1.pongFence = o.state.pongFence
      ∧ res.1.capRef = o.state.capRef ∧ res.1.capRefRx = o.state.capRefRx
      ∧ ∀ dst msg sym, (dst, msg, sym) ∈ res.2.sends →
          (h = cfg.sender ∧ ∃ a ∈ o.audio, a.1 = dst ∧ a.2.1 = msg)
          ∨ (dst, msg) ∈ o.ctrl := by
  dsimp only; unfold unifiedStepHost; dsimp only
  have hs : ∀ (o : UnifiedOutcome H R ℝ) (dst : H) (msg : Msg H R ℝ) (sym : Option (ℕ × ℕ)),
      (dst, msg, sym) ∈ (gateSends (unifiedLaneBudget up.base)
        (fun s => if s.isSome then cfg.capBlock else 0) physRateBound now o.state.log
        ((if h = cfg.sender then o.audio else []).map (fun a => (a.1, a.2.1, some a.2.2))
          ++ o.ctrl.map fun c => (c.1, c.2, none))).2 →
      (h = cfg.sender ∧ ∃ a ∈ o.audio, a.1 = dst ∧ a.2.1 = msg) ∨ (dst, msg) ∈ o.ctrl :=
    fun o dst msg sym hmem => by
    rcases List.mem_append.mp (gateSends_mem hmem) with hm | hm
    · obtain ⟨a, ha, haeq⟩ := List.mem_map.mp hm
      by_cases hh : h = cfg.sender
      · rw [ite_eq_left hh] at ha
        exact Or.inl ⟨hh, a, ha, congrArg Prod.fst haeq, congrArg (fun z => z.2.1) haeq⟩
      · rw [ite_eq_right hh] at ha; cases ha
    · obtain ⟨c, hc, hceq⟩ := List.mem_map.mp hm
      have h1 : c.1 = dst := congrArg Prod.fst hceq
      have h2 : c.2 = msg := congrArg (fun z => z.2.1) hceq
      exact Or.inr (h1 ▸ h2 ▸ hc)
  cases obs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun dst msg sym hm => hs _ dst msg sym hm⟩

private def PGoodAudio (dep : Deployment H R) (p : UnifiedSpace H R)
    (rb : Option (H × Time × ℝ × ℝ)) (first : ℕ) (capRead : ℝ) : Prop :=
  let w := unifiedWorld dep p; let cfg := UnifiedConfig.ofDeployment dep
  ∃ b : ℕ, first = b * cfg.capBlock
    ∧ capRead ≤ effClk w rb dep.sender (w.source.handed b)
    ∧ w.source.handed b - w.source.capture first ≤ Real.exp maxClockLogRate * cfg.capBufDur

private def PGoodFlight (dep : Deployment H R) (p : UnifiedSpace H R)
    (rb : Option (H × Time × ℝ × ℝ)) (m : InFlight H (Msg H R ℝ × CodedSend)) : Prop :=
  let w := unifiedWorld dep p
  match m.contents.1 with
  | .ping t1 => ∃ s₁ < m.arrival, effClk w rb m.origin s₁ = t1
  | .pong t1 _ t3 => m.origin = dep.sender →
      ∃ s₁ s₃, s₁ < s₃ ∧ s₃ < m.arrival ∧ effClk w rb m.destination s₁ = t1
        ∧ effClk w rb dep.sender s₃ = t3
  | .audio _ first capRead _ _ _ => m.origin = dep.sender → PGoodAudio dep p rb first capRead
  | _ => True

private structure PGoodHost (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (p : UnifiedSpace H R) (w : World H R)
    (rb : Option (H × Time × ℝ × ℝ)) (stS : CodedState H R (Msg H R ℝ))
    (h : H) (st : UnifiedState H R ℝ) : Prop where
  cache : h = dep.sender → ∀ e ∈ st.cache, PGoodAudio dep p rb e.2.1 e.2.2.1
  pend : h = dep.sender → ∀ peer t1 t2, st.pend peer = some (t1, t2) →
    ∃ s₁ a₂, s₁ < a₂ ∧ stS.toState.DueFrom w a₂ ∧ effClk (unifiedWorld dep p) rb peer s₁ = t1
  fence : h ≠ dep.sender → ∀ t1 t3 t4, st.pongFence = some (t1, t3, t4) →
    ∃ s₁ s₃ s₄, s₁ < s₃ ∧ s₃ < s₄ ∧ effClk (unifiedWorld dep p) rb h s₁ = t1
      ∧ effClk (unifiedWorld dep p) rb dep.sender s₃ = t3 ∧ effClk (unifiedWorld dep p) rb h s₄ = t4
      ∧ s₄ - s₁ ≤ ((2 * (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat + 1)
          * physRateBound + rbJump rb) * Real.exp maxClockLogRate
  capRef : ∀ ref refRead tgtLat, st.capRef = some (ref, refRead, tgtLat) →
    ∃ t_rx, effClk (unifiedWorld dep p) rb h t_rx = st.capRefRx
      ∧ t_rx - (unifiedWorld dep p).source.capture ref
          ≤ unifiedCapRefLagCap dep lookahead c u adaptTime ermWindow
            + 3 * rbJump rb * Real.exp maxClockLogRate

private theorem pGoodHost_init (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (p : UnifiedSpace H R) (w : World H R)
    (rb : Option (H × Time × ℝ × ℝ)) (stS : CodedState H R (Msg H R ℝ)) (h : H) :
    PGoodHost dep lookahead c u adaptTime ermWindow p w rb stS h UnifiedState.init :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
    fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

private theorem pDueFrom_le {Msg : Type} {st : State H R Msg} {w : World H R} {a : Time}
    (hda : st.DueFrom w a) {d : Due R} (hd : d ∈ st.due) : a ≤ (st.key w d).1 := by
  rcases st.mem_due hd with rfl | ⟨r, rfl⟩ | ⟨idx, hidx, rfl⟩ | ⟨idx, hidx, rfl⟩
  · exact hda.1
  · exact hda.2.1 r
  · simp [State.key, List.getElem?_eq_getElem hidx]; exact hda.2.2.1 _ (List.getElem_mem hidx)
  · simp [State.key, List.getElem?_eq_getElem hidx]; exact hda.2.2.2 _ (List.getElem_mem hidx)

private theorem pGoodHost_mono {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} {p : UnifiedSpace H R} {w : World H R}
    {rb : Option (H × Time × ℝ × ℝ)} {stS stS' : CodedState H R (Msg H R ℝ)} {t : Time}
    {h : H} {st : UnifiedState H R ℝ}
    (hG : PGoodHost dep lookahead c u adaptTime ermWindow p w rb stS h st)
    (hle : ∀ a, stS.toState.DueFrom w a → a ≤ t) (hdue' : stS'.toState.DueFrom w t) :
    PGoodHost dep lookahead c u adaptTime ermWindow p w rb stS' h st :=
  ⟨hG.cache, fun hh peer t1 t2 hp => by
    obtain ⟨s₁, a₂, h12, hda, hr⟩ := hG.pend hh peer t1 t2 hp
    have ha := hle a₂ hda
    exact ⟨s₁, a₂, h12, ⟨ha.trans hdue'.1, fun r => ha.trans (hdue'.2.1 r),
      fun m hm => ha.trans (hdue'.2.2.1 m hm), fun u hu => ha.trans (hdue'.2.2.2 u hu)⟩, hr⟩,
    hG.fence, hG.capRef⟩

private theorem pStepOutcome_preserves (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (p : UnifiedSpace H R)
    (w : World H R) (rb : Option (H × Time × ℝ × ℝ)) (stS stS' : CodedState H R (Msg H R ℝ))
    (h : H) (t : Time) (st0 : UnifiedState H R ℝ) (hobs : Obs H R ℝ)
    (hG : PGoodHost dep lookahead c u adaptTime ermWindow p w rb stS h st0)
    (hle : ∀ a, stS.toState.DueFrom w a → a ≤ t) (hdue' : stS'.toState.DueFrom w t)
    (hobs_ok : match hobs with
      | .handed frames _ => ∃ b, h = dep.sender ∧ t = (unifiedWorld dep p).source.handed b
          ∧ frames = ((unifiedWorld dep p).source.brings b).map
              fun k => (k, (unifiedWorld dep p).target k)
      | .asked _ _ _ => True
      | .received origin contents _ _ => ∃ m0, m0.origin = origin ∧ m0.destination = h
          ∧ m0.contents.1 = contents ∧ m0.arrival = t ∧ PGoodFlight dep p rb m0
      | .timer => True) :
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let now := effClk (unifiedWorld dep p) rb h t
    let o := match hobs with
      | .handed f r => unifiedStepHanded cfg up h st0 now f r
      | .asked r out rep => unifiedStepAsked Nat.floor cfg up h st0 now r out rep
      | .received orig m b s => unifiedStepReceived cfg up h st0 now orig m b s
      | .timer => unifiedStepTimer cfg up h st0 now
    PGoodHost dep lookahead c u adaptTime ermWindow p w rb stS' h o.state
      ∧ ∀ dst msg, ((h = cfg.sender ∧ ∃ a ∈ o.audio, a.1 = dst ∧ a.2.1 = msg)
          ∨ (dst, msg) ∈ o.ctrl) →
        ∀ m : InFlight H (Msg H R ℝ × CodedSend),
          m.origin = h → m.destination = dst → m.contents.1 = msg → t < m.arrival →
          PGoodFlight dep p rb m := by
  dsimp only; set w₀ := unifiedWorld dep p; set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set now := effClk w₀ rb h t
  have hG0 := pGoodHost_mono hG hle hdue'
  have hcb_nn : 0 ≤ cfg.capBufDur := by
    dsimp only [cfg]; unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur UnifiedConfig.capBlock
      UnifiedConfig.ofDeployment; have := dep.rate_pos; positivity
  have hfc_nn := unifiedFenceCap_nonneg dep lookahead c u ha ermWindow
  have hrj_nn : 0 ≤ rbJump rb := by cases rb <;> [exact le_rfl; exact abs_nonneg _]
  cases hobs with
  | handed frames rep =>
      obtain ⟨b, rfl, rfl, rfl⟩ := hobs_ok
      refine ⟨⟨fun _ e he => ?_, hG0.pend, fun hne => absurd rfl hne, fun ref rr tl hcr => ?_⟩,
        fun dst msg hs m _ _ hm3 _ => ?_⟩
      · unfold unifiedStepHanded at he; dsimp only at he; split_ifs at he with hlf
        · exact hG0.cache rfl e he
        · rcases pMem_pushBounded he with rfl | he'
          · obtain ⟨h1, h2⟩ := pBrings_nonempty dep p b st0.capCount (Bool.eq_false_iff.mpr hlf)
            exact ⟨b, h1, max_le (by linarith) (min_le_left _ _), by rw [h1]; exact h2⟩
          · exact hG0.cache rfl e he'
      · unfold unifiedStepHanded at hcr ⊢; dsimp only at hcr ⊢; split_ifs at hcr ⊢ with hlf
        · exact hG0.capRef ref rr tl hcr
        · cases hcr
          obtain ⟨h1, h2⟩ := pBrings_nonempty dep p b st0.capCount (Bool.eq_false_iff.mpr hlf)
          refine ⟨w₀.source.handed b, rfl, ?_⟩
          rw [h1]; unfold unifiedCapRefLagCap; dsimp only
          have hM : (0 : ℝ) ≤
              (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat := by
            change (0 : ℝ) ≤ 10; norm_num
          have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
          have hex := (Real.exp_pos maxClockLogRate).le
          have hpos : 0 ≤ (2 * unifiedFenceCap dep lookahead c u adaptTime ermWindow
              + (2 * (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat + 1)
                * physRateBound + 3 * rbJump rb) * Real.exp maxClockLogRate :=
            mul_nonneg (by nlinarith) hex
          dsimp only [w₀]; linarith
      · rcases hs with ⟨_, a, ha', _, hmsg⟩ | hnil
        · unfold unifiedStepHanded at ha'; dsimp only at ha'
          obtain ⟨_, _, ha1⟩ := List.mem_flatMap.mp ha'
          by_cases hlf : ((w₀.source.brings b).map fun k => (k, w₀.target k)).isEmpty = true
          · rw [ite_eq_left hlf] at ha1; cases ha1
          · rw [ite_eq_right hlf] at ha1
            obtain ⟨h1, h2⟩ := pBrings_nonempty dep p b st0.capCount (Bool.eq_false_iff.mpr hlf)
            have hga : ∀ raw : ℝ, PGoodAudio dep p rb
                (((((w₀.source.brings b).map fun k => (k, w₀.target k)).head?.map Prod.fst).getD
                  (st0.capCount * cfg.capBlock)))
                (max (now - 2 * cfg.capBufDur) (min now raw)) := fun _ =>
              ⟨b, h1, max_le (by linarith) (min_le_left _ _), by rw [h1]; exact h2⟩
            rcases List.mem_cons.mp ha1 with rfl | ha1
            · unfold PGoodFlight; rw [hm3, ← hmsg]; exact fun _ => hga _
            · split at ha1
              · split_ifs at ha1
                · simp only [List.mem_singleton] at ha1
                  rcases ha1 with rfl
                  unfold PGoodFlight; rw [hm3, ← hmsg]; exact fun _ => hga _
                · cases ha1
              · cases ha1
        · cases hnil
  | asked r outs rep =>
      exact ⟨⟨hG0.cache, hG0.pend, hG0.fence, hG0.capRef⟩,
        fun _ _ hs => by rcases hs with ⟨_, _, ha', _⟩ | hc <;> [cases ha'; cases hc]⟩
  | received origin contents brought stamp =>
      obtain ⟨m0, rfl, rfl, rfl, rfl, hm0⟩ := hobs_ok
      cases hmc : m0.contents.1 with
      | ping t1 =>
          simp only [unifiedStepReceived]
          refine ⟨⟨fun hh => by split_ifs <;> exact hG0.cache hh, fun hh peer t1' t2' hp => ?_,
            fun hh => by split_ifs <;> exact hG0.fence hh,
            fun ref rr tl hcr => by split_ifs at hcr ⊢ <;> exact hG0.capRef ref rr tl hcr⟩,
            fun _ _ hs => by rcases hs with ⟨_, _, ha', _⟩ | hc <;> [cases ha'; cases hc]⟩
          split_ifs at hp
          · dsimp only at hp; by_cases hpo : peer = m0.origin
            · subst hpo; rw [Function.update_self] at hp; cases hp
              unfold PGoodFlight at hm0; rw [hmc] at hm0
              obtain ⟨s₁, hs1, hr1⟩ := hm0; exact ⟨s₁, m0.arrival, hs1, hdue', hr1⟩
            · rw [Function.update_of_ne hpo] at hp; exact hG0.pend hh peer t1' t2' hp
          · exact hG0.pend hh peer t1' t2' hp
      | edgeReport _ _ =>
          simp only [unifiedStepReceived]
          refine ⟨⟨fun hh => by split_ifs <;> exact hG0.cache hh,
            fun hh => by split_ifs <;> exact hG0.pend hh,
            fun hh => by split_ifs <;> exact hG0.fence hh,
            fun ref rr tl hcr => by split_ifs at hcr ⊢ <;> exact hG0.capRef ref rr tl hcr⟩,
            fun _ _ hs => by rcases hs with ⟨_, _, ha', _⟩ | hc <;> (split_ifs at * <;> cases ‹_›)⟩
      | sync _ =>
          simp only [unifiedStepReceived, unifiedApplySync]
          refine ⟨⟨fun hh => by split_ifs <;> exact hG0.cache hh,
            fun hh => by split_ifs <;> exact hG0.pend hh,
            fun hh => by split_ifs <;> exact hG0.fence hh,
            fun ref rr tl hcr => by split_ifs at hcr ⊢ <;> exact hG0.capRef ref rr tl hcr⟩,
            fun _ _ hs => by rcases hs with ⟨_, _, ha', _⟩ | hc <;> [cases ha'; cases hc]⟩
      | pong t1 t2 t3 =>
          simp only [unifiedStepReceived, unifiedReceivePong]
          by_cases hhs : m0.destination = cfg.sender
          · rw [ite_eq_left hhs]
            cases unifiedPeerEdge up.base now _ with
            | none =>
                exact ⟨⟨fun hh => hG0.cache hh, fun hh => hG0.pend hh, fun hh => hG0.fence hh,
                    fun ref rr tl hcr => hG0.capRef ref rr tl hcr⟩,
                  fun _ _ hs => by rcases hs with ⟨_, _, ha', _⟩ | hc <;> [cases ha'; cases hc]⟩
            | some e =>
                refine ⟨⟨fun hh => hG0.cache hh, fun hh => hG0.pend hh, fun hh => hG0.fence hh,
                    fun ref rr tl hcr => hG0.capRef ref rr tl hcr⟩,
                  fun dst msg hs m _ _ hm3 _ => ?_⟩
                rcases hs with ⟨_, _, ha', _⟩ | hc
                · cases ha'
                · split_ifs at hc
                  · simp only [List.mem_singleton, Prod.mk.injEq] at hc
                    unfold PGoodFlight; rw [hm3, hc.2]; trivial
                  · cases hc
          · rw [ite_eq_right hhs]
            refine ⟨⟨fun hh => absurd hh hhs, fun hh => absurd hh hhs, fun hh t1' t3' t4' hf => ?_,
              fun ref rr tl hcr => by split_ifs at hcr ⊢ <;> exact hG0.capRef ref rr tl hcr⟩,
              fun _ _ hs => by rcases hs with ⟨_, _, ha', _⟩ | hc <;> [cases ha'; cases hc]⟩
            split_ifs at hf with hcond
            · cases hf; unfold PGoodFlight at hm0; rw [hmc] at hm0
              obtain ⟨s₁, s₃, h13, h3a, hr1, hr3⟩ := hm0 hcond.1
              have hB : 0 ≤ (2 * up.base.maxLat + 1) * physRateBound := by
                change (0 : ℝ) ≤ (2 * 10 + 1) * physRateBound; unfold physRateBound; norm_num
              exact ⟨s₁, s₃, m0.arrival, h13, h3a, hr1, hr3, rfl,
                effClk_time_sub_le dep p rb m0.destination hB
                  (by simpa only [now, hr1] using hcond.2)⟩
            · exact hG0.fence hh t1' t3' t4' hf
      | audio seq first capRead tgtLat fr info =>
          simp only [unifiedStepReceived]
          by_cases hskip : m0.destination = cfg.sender ∨ m0.origin ≠ cfg.sender
          · rw [ite_eq_left hskip]
            exact ⟨⟨hG0.cache, hG0.pend, hG0.fence, hG0.capRef⟩,
              fun _ _ hs => by rcases hs with ⟨_, _, ha', _⟩ | hc <;> [cases ha'; cases hc]⟩
          · rw [ite_eq_right hskip]
            push Not at hskip; obtain ⟨hne_s, horig⟩ := hskip
            unfold unifiedReceiveAudio; dsimp only
            set st1 := unifiedApplySync
              { st0 with held := addHeld up.base.cacheCap st0.held brought } info
            have hA_pf : st1.pongFence = st0.pongFence := by
              dsimp only [st1]; unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
            have hA_cr : st1.capRef = st0.capRef := by
              dsimp only [st1]; unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
            have hA_rx : st1.capRefRx = st0.capRefRx := by
              dsimp only [st1]; unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
            refine ⟨⟨fun hh => absurd hh hne_s, fun hh => absurd hh hne_s,
              fun hh t1 t3 t4 hf => hG0.fence hh t1 t3 t4 (hA_pf ▸ hf), fun ref rr tl hcr => ?_⟩,
              fun dst msg hs m _ _ hm3 _ => by
                rcases hs with ⟨_, _, ha', _⟩ | hc
                · cases ha'
                · split_ifs at hc
                  · simp only [List.mem_singleton, Prod.mk.injEq] at hc
                    unfold PGoodFlight; rw [hm3, hc.2]; trivial
                  · simp only [List.mem_singleton, Prod.mk.injEq] at hc
                    unfold PGoodFlight; rw [hm3, hc.2]; trivial
                  · cases hc⟩
            dsimp only at hcr ⊢
            rw [hA_pf, hA_cr] at hcr; rw [hA_pf, hA_rx]
            split_ifs at hcr ⊢ with hupd
            · cases hcr
              have hfenced := ((Bool.and_eq_true _ _).mp hupd).2
              cases hpf : st0.pongFence with
              | none => rw [hpf] at hfenced; cases hfenced
              | some f3 =>
                  rcases f3 with ⟨t1, t3, t4⟩; rw [hpf] at hfenced
                  obtain ⟨h4, h3⟩ := decide_eq_true_eq.mp hfenced
                  obtain ⟨s₁, s₃, s₄, h13, h34, hr1, hr3, hr4, h41⟩ := hG0.fence hne_s t1 t3 t4 hpf
                  unfold PGoodFlight at hm0; rw [hmc] at hm0
                  obtain ⟨b_hw, hfb, hcr_le, hhc⟩ := hm0 horig
                  have hdt1 := effClk_time_sub_le dep p rb m0.destination
                    (t₁ := s₄) (t₂ := m0.arrival)
                    hfc_nn (hr4 ▸ h4)
                  have hdt2 := effClk_time_sub_le dep p rb dep.sender
                    (t₁ := (unifiedWorld dep p).source.handed b_hw) (t₂ := s₃)
                    hfc_nn (by rw [hr3]; unfold unifiedFenceCap; dsimp only; linarith)
                  refine ⟨m0.arrival, rfl, ?_⟩; unfold unifiedCapRefLagCap; dsimp only; linarith
            · exact hG0.capRef ref rr tl hcr
      | feedback fbEpoch missing stats =>
          simp only [unifiedStepReceived]
          by_cases hhs : m0.destination = cfg.sender
          · rw [ite_eq_left hhs]; unfold unifiedReceiveFeedback; dsimp only
            refine ⟨⟨fun hh => hG0.cache hh, fun hh => hG0.pend hh,
                fun hh => absurd hh (not_not.mpr hhs),
                fun ref rr tl hcr => hG0.capRef ref rr tl hcr⟩,
              fun dst msg hs m _ _ hm3 _ => ?_⟩
            rcases hs with ⟨_, a, ha', _, hmsg⟩ | hc
            · by_cases hpc : ((st0.log .audioRetx m0.origin).all fun x =>
                  decide (3 * up.base.tick / 4 ≤ now - x.1)) = true
              · rw [ite_eq_left hpc] at ha'
                have hfold : ∀ (l : List ℕ) (f : (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) → ℕ →
                    List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))
                    (P : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) → Prop)
                    (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
                    (∀ b s, P b → P (f b s)) → P acc → P (l.foldl f acc) := by
                  intro l f P; induction l with
                  | nil => intro acc _ h; exact h
                  | cons s ss ih => intro acc hf h; exact ih (f acc s) hf (hf acc s h)
                have hgood : ∃ sq fi cr tl fr inf, a.2.1 = .audio sq fi cr tl fr inf
                    ∧ PGoodAudio dep p rb fi cr := by
                  refine hfold _ _ (fun acc => ∀ x ∈ acc.1,
                      ∃ sq fi cr tl fr inf, x.2.1 = .audio sq fi cr tl fr inf
                        ∧ PGoodAudio dep p rb fi cr) _ ?_ (fun _ h => (by cases h)) a ha'
                  intro acc s hacc x hx
                  by_cases hcond : acc.1.length < up.base.arqBatchCap
                      ∧ (!onRetxCooldown up.base.retxCooldown acc.2 now s) = true
                  · rw [ite_eq_left hcond] at hx
                    cases hfind :
                        List.find? (fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ up.base.maxLat))
                        st0.cache with
                    | none => rw [hfind] at hx; exact hacc x hx
                    | some e =>
                        rw [hfind] at hx; rcases List.mem_append.mp hx with hx | hx
                        · exact hacc x hx
                        · rw [List.mem_singleton.mp hx]
                          exact ⟨_, _, _, _, _, _, rfl,
                            hG0.cache hhs e (List.mem_of_find?_eq_some hfind)⟩
                  · rw [ite_eq_right hcond] at hx; exact hacc x hx
                obtain ⟨_, _, _, _, _, _, hEq, hga⟩ := hgood
                unfold PGoodFlight; rw [hm3, ← hmsg, hEq]; exact fun _ => hga
              · rw [ite_eq_right hpc] at ha'; cases ha'
            · cases hc
          · rw [ite_eq_right hhs]
            exact ⟨⟨hG0.cache, hG0.pend, hG0.fence, hG0.capRef⟩,
              fun _ _ hs => by rcases hs with ⟨_, _, ha', _⟩ | hc <;> [cases ha'; cases hc]⟩
  | timer =>
      have ht_eq : (unifiedStepTimer cfg up h st0 now).state.cache = st0.cache
          ∧ (unifiedStepTimer cfg up h st0 now).state.pend = st0.pend
          ∧ (unifiedStepTimer cfg up h st0 now).state.pongFence = st0.pongFence
          ∧ (unifiedStepTimer cfg up h st0 now).state.capRef = st0.capRef
          ∧ (unifiedStepTimer cfg up h st0 now).state.capRefRx = st0.capRefRx
          ∧ (unifiedStepTimer cfg up h st0 now).audio = [] := by
        unfold unifiedStepTimer; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨⟨ht_eq.1 ▸ hG0.cache, ht_eq.2.1 ▸ hG0.pend, ht_eq.2.2.1 ▸ hG0.fence,
        fun ref rr tl hcr => ht_eq.2.2.2.2.1 ▸ hG0.capRef ref rr tl (ht_eq.2.2.2.1 ▸ hcr)⟩,
        fun dst msg hs m hm1 hm2 hm3 hlt => ?_⟩
      rcases hs with ⟨_, _, ha', _⟩ | hctrl
      · rw [ht_eq.2.2.2.2.2] at ha'; cases ha'
      · have hping : ∀ q ∈ ((cfg.peers h).map fun d => (d, Msg.ping now)),
            q = (dst, msg) → PGoodFlight dep p rb m := fun q hq hEq => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; unfold PGoodFlight
          rw [hm3, ← (Prod.mk.inj hEq).2, hm1]; exact ⟨t, hlt, rfl⟩
        have hpong : ∀ q ∈ ((cfg.peers h).filterMap fun d =>
              (st0.pend d).map fun x => (d, Msg.pong x.1 x.2 now)),
            q = (dst, msg) → PGoodFlight dep p rb m := fun q hq hEq => by
          obtain ⟨peer, _, hsome⟩ := List.mem_filterMap.mp hq
          cases hp : st0.pend peer with
          | none => rw [hp] at hsome; cases hsome
          | some pr =>
              rcases pr with ⟨x1, x2⟩
              rw [hp] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome; subst hsome
              unfold PGoodFlight; rw [hm3, ← (Prod.mk.inj hEq).2]; dsimp only; intro horig
              have hh : h = dep.sender := hm1.symm.trans horig
              obtain ⟨s₁, a₂, h12, hda, hr1⟩ := hG.pend hh peer x1 x2 hp
              exact ⟨s₁, t, lt_of_lt_of_le h12 (hle a₂ hda), hlt,
                by rw [hm2, ← (Prod.mk.inj hEq).1]; exact hr1, by rw [← hh]⟩
        unfold unifiedStepTimer at hctrl; dsimp only at hctrl
        by_cases hhs : h = cfg.sender
        · rw [ite_eq_left hhs] at hctrl; simp only [List.mem_append] at hctrl
          rcases hctrl with (hq | hq) | hq
          · exact hping _ hq rfl
          · obtain ⟨_, _, hq⟩ := List.mem_map.mp hq; unfold PGoodFlight
            rw [hm3, ← (Prod.mk.inj hq).2]; trivial
          · exact hpong _ hq rfl
        · rw [ite_eq_right hhs] at hctrl; simp only [List.mem_append] at hctrl
          rcases hctrl with ((hq | hq) | hq) | hq
          · exact hping _ hq rfl
          · split_ifs at hq
            · obtain ⟨_, _, hs'⟩ := List.mem_filterMap.mp hq; split_ifs at hs'
              cases hpe : unifiedPeerEdge up.base now _ with
              | none => rw [hpe] at hs'; cases hs'
              | some _ =>
                  rw [hpe] at hs'; simp only [Option.map_some, Option.some.injEq] at hs'
                  unfold PGoodFlight; rw [hm3, ← (Prod.mk.inj hs').2]; trivial
            · cases hq
          · split_ifs at hq
            · cases hq
            · simp only [List.mem_singleton] at hq
              unfold PGoodFlight; rw [hm3, (Prod.mk.inj hq).2]; trivial
          · exact hpong _ hq rfl

private theorem pStepHost_preserves (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (p : UnifiedSpace H R)
    (w : World H R) (rb : Option (H × Time × ℝ × ℝ)) (stS stS' : CodedState H R (Msg H R ℝ))
    (h : H) (t : Time) (st : UnifiedState H R ℝ) (hobs : Obs H R ℝ)
    (hG : PGoodHost dep lookahead c u adaptTime ermWindow p w rb stS h st)
    (hle : ∀ a, stS.toState.DueFrom w a → a ≤ t) (hdue' : stS'.toState.DueFrom w t)
    (hobs_ok : match hobs with
      | .handed frames _ => ∃ b, h = dep.sender ∧ t = (unifiedWorld dep p).source.handed b
          ∧ frames = ((unifiedWorld dep p).source.brings b).map
              fun k => (k, (unifiedWorld dep p).target k)
      | .asked _ _ _ => True
      | .received origin contents _ _ => ∃ m0, m0.origin = origin ∧ m0.destination = h
          ∧ m0.contents.1 = contents ∧ m0.arrival = t ∧ PGoodFlight dep p rb m0
      | .timer => True) :
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let res := unifiedStepHost Nat.floor Int.floor cfg up h st
      ⟨effClk (unifiedWorld dep p) rb h t, hobs⟩
    PGoodHost dep lookahead c u adaptTime ermWindow p w rb stS' h res.1
      ∧ ∀ dst msg sym, (dst, msg, sym) ∈ res.2.sends → ∀ m : InFlight H (Msg H R ℝ × CodedSend),
          m.origin = h → m.destination = dst → m.contents.1 = msg → t < m.arrival →
          PGoodFlight dep p rb m := by
  dsimp only
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set now := effClk (unifiedWorld dep p) rb h t
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hG0 : PGoodHost dep lookahead c u adaptTime ermWindow p w rb stS h st0 := by
    have hEq : st0.cache = st.cache ∧ st0.pend = st.pend ∧ st0.pongFence = st.pongFence
        ∧ st0.capRef = st.capRef ∧ st0.capRefRx = st.capRefRx := by
      dsimp only [st0]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hEq.1 ▸ hG.cache, hEq.2.1 ▸ hG.pend, hEq.2.2.1 ▸ hG.fence,
      fun ref rr tl hcr => hEq.2.2.2.2 ▸ hG.capRef ref rr tl (hEq.2.2.2.1 ▸ hcr)⟩
  obtain ⟨hf_c, hf_p, hf_f, hf_r, hf_rx, hf_s⟩ := pStepHost_fields cfg up h st now hobs
  obtain ⟨hO1, hO2⟩ := pStepOutcome_preserves dep lookahead c u ha ermWindow p w rb stS stS' h t
    st0 hobs hG0 hle hdue' hobs_ok
  exact ⟨⟨hf_c ▸ hO1.cache, hf_p ▸ hO1.pend, hf_f ▸ hO1.fence,
      fun ref rr tl hcr => hf_rx ▸ hO1.capRef ref rr tl (hf_r ▸ hcr)⟩,
    fun dst msg sym hs => hO2 dst msg (hf_s dst msg sym hs)⟩

private theorem pStep_dispatch (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (p : UnifiedSpace H R) (w : World H R)
    (hw : PartialWorldLike dep p w) (rb : Option (H × Time × ℝ × ℝ)) (la : ℕ+) (n : ℕ)
    (h : H) (t : Time) (obs : Observation H R (Msg H R ℝ × CodedSend))
    (ht : (effSol (unifiedSolution dep lookahead c u adaptTime ermWindow) w rb).eventTime
      w la n = t)
    (hG : PGoodHost dep lookahead c u adaptTime ermWindow p w rb
      ((effSol (unifiedSolution dep lookahead c u adaptTime ermWindow) w rb).states w la n) h
      (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u adaptTime ermWindow) h
        ((activeView w rb h (((effSol (unifiedSolution dep lookahead c u adaptTime ermWindow)
          w rb).states w la n).views h)).map toHostEvent)).1) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let σ_eff := effSol σ w rb
    let v := (σ_eff.states w la n).views h
    let ev : Event H R (Msg H R ℝ × CodedSend) := ⟨(w.clock h).read t, obs⟩
    ∃ v_base, PGoodHost dep lookahead c u adaptTime ermWindow p w rb (σ_eff.states w la n) h
        (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u adaptTime ermWindow) h (v_base.map toHostEvent)).1
      ∧ ((activeView w rb h (v ++ [ev]) = v_base ∧ σ_eff h (v ++ [ev]) = ⟨[], [], fun _ => none⟩)
        ∨ ∃ δ : ℝ, (δ = 0 ∨ ∃ t_r Δ_down, rb = some (h, t_r, Δ_down, δ))
            ∧ activeView w rb h (v ++ [ev]) = v_base ++ [shiftEvent δ ev]
            ∧ (shiftEvent δ ev).reading = effClk (unifiedWorld dep p) rb h t
            ∧ (σ_eff h (v ++ [ev])).sends = (σ h (v_base ++ [shiftEvent δ ev])).sends
            ∧ (σ_eff h (v ++ [ev])).plays = (σ h (v_base ++ [shiftEvent δ ev])).plays) := by
  dsimp only; set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set ev : Event H R (Msg H R ℝ × CodedSend) := ⟨(w.clock h).read t, obs⟩
  have hsh0 : shiftEvent (0 : ℝ) ev = ev := by cases obs <;> simp [ev, shiftEvent, shiftObs]
  cases rb with
  | none =>
      refine ⟨(σ.states w la n).views h, hG, Or.inr ⟨0, Or.inl rfl,
        by dsimp only [activeView, effSol]; rw [hsh0],
        by dsimp only [effClk, ev]; rw [hsh0, ← hw.clock]; ring,
        by dsimp only [effSol]; rw [hsh0], by dsimp only [effSol]; rw [hsh0]⟩⟩
  | some q =>
      rcases q with ⟨h₀, t_r, Δ_down, δ_r⟩
      set t_wake := t_r + max 0 Δ_down
      set r_r := (w.clock h₀).read t_r; set r_wake := (w.clock h₀).read t_wake
      have htw : t_r ≤ t_wake := le_add_of_nonneg_right (le_max_left 0 Δ_down)
      have hrrw : r_r ≤ r_wake := (w.clock h₀).strictMono.monotone htw
      set σ_r := withHostReboot σ h₀ r_r r_wake δ_r
      set v := (σ_r.states w la n).views h
      by_cases hh : h = h₀
      · rcases hh with rfl
        by_cases hlt : t < t_r
        · have hrl : ev.reading < r_r := (w.clock h).strictMono hlt
          have hno : v.any (fun e => decide (r_r ≤ e.reading)) = false := by
            rw [List.any_eq_false]; intro e he; simp only [decide_eq_true_eq, not_le]
            exact lt_of_le_of_lt
              (by change e.reading ≤ (w.clock h).read t; rw [← ht]
                  exact (views_reading_sorted σ_r w la h n).2 e he) hrl
          have hno2 : (v ++ [ev]).any (fun e => decide (r_r ≤ e.reading)) = false := by
            simp [List.any_append, hno, not_le.mpr hrl]
          have hpre := withHostReboot_append_pre σ h r_r r_wake δ_r v hrl
          have hG' : PGoodHost dep lookahead c u adaptTime ermWindow p w
              (some (h, t_r, Δ_down, δ_r)) (σ_r.states w la n) h
              (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
                (paramsOfDeployment dep lookahead c u adaptTime ermWindow)
                h (v.map toHostEvent)).1 := by
            dsimp only [activeView, effSol] at hG
            have hact_eq : (if h = h ∧ (v.any fun e => decide (r_r ≤ e.reading)) = true
                then postRebootView r_wake δ_r v else v) = v :=
              ite_eq_right (by simp [hno])
            change PGoodHost _ _ _ _ _ _ _ _ _ _ _ (runUnifiedHostStep _ _ _ _ _
              ((if h = h ∧ (v.any fun e => decide (r_r ≤ e.reading)) = true
                then postRebootView r_wake δ_r v else v).map toHostEvent)).1 at hG
            rwa [hact_eq] at hG
          refine ⟨v, hG',
            Or.inr ⟨0, Or.inl rfl,
              by dsimp only [activeView, effSol]
                 change (if h = h ∧ ((v ++ [ev]).any fun e => decide (r_r ≤ e.reading)) = true
                   then _ else v ++ [ev]) = _
                 rw [ite_eq_right (by simp [hno2]), hsh0],
              by
                dsimp only [effClk, ev]
                rw [hsh0, ite_eq_right (fun ⟨_, hle⟩ => not_le.mpr (lt_of_lt_of_le hlt htw) hle),
                  ← hw.clock]
                ring,
              by dsimp only [effSol]; rw [hpre, hsh0], by dsimp only [effSol]; rw [hpre, hsh0]⟩⟩
        · push Not at hlt
          have hge_r : r_r ≤ ev.reading := (w.clock h).strictMono.monotone hlt
          have hyes : (v ++ [ev]).any (fun e => decide (r_r ≤ e.reading)) = true := by
            simp [List.any_append, hge_r]
          by_cases hlt_w : t < t_wake
          · have hlt_rw : ev.reading < r_wake := (w.clock h).strictMono hlt_w
            have hnil_v : v.filter (fun e => decide (r_wake ≤ e.reading)) = [] :=
              List.filter_eq_nil_iff.2 fun e he => by
                simp only [decide_eq_true_eq, not_le]
                exact lt_of_le_of_lt
                  (by change e.reading ≤ (w.clock h).read t; rw [← ht]
                      exact (views_reading_sorted σ_r w la h n).2 e he) hlt_rw
            have hpv : postRebootView r_wake δ_r v = [] := by
              simp [postRebootView, hnil_v, dropFirstAsked]
            have hGb0 : PGoodHost dep lookahead c u adaptTime ermWindow p w
                (some (h, t_r, Δ_down, δ_r)) (σ_r.states w la n) h
                (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
                  (paramsOfDeployment dep lookahead c u adaptTime ermWindow)
                  h (([] : List (Event H R (Msg H R ℝ × CodedSend))).map toHostEvent)).1 := by
              dsimp only [List.map_nil, runUnifiedHostStep, List.foldl_nil]
              exact pGoodHost_init dep lookahead c u adaptTime ermWindow p w
                (some (h, t_r, Δ_down, δ_r)) (σ_r.states w la n) h
            refine ⟨[], hGb0, Or.inl ⟨?_, ?_⟩⟩
            · dsimp only [activeView, effSol]
              change (if h = h ∧ ((v ++ [ev]).any fun e => decide (r_r ≤ e.reading)) = true
                then postRebootView r_wake δ_r (v ++ [ev]) else _) = []
              rw [ite_eq_left ⟨rfl, hyes⟩, postRebootView_append_lt r_wake δ_r v hlt_rw, hpv]
            · exact withHostReboot_append_offline σ h r_r r_wake δ_r v hge_r hlt_rw
          · push Not at hlt_w
            have hge : r_wake ≤ ev.reading := (w.clock h).strictMono.monotone hlt_w
            have hGb : PGoodHost dep lookahead c u adaptTime ermWindow p w
                (some (h, t_r, Δ_down, δ_r)) (σ_r.states w la n) h
                (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
                  (paramsOfDeployment dep lookahead c u adaptTime ermWindow)
                  h ((postRebootView r_wake δ_r v).map toHostEvent)).1 := by
              cases ha' : v.any (fun e => decide (r_r ≤ e.reading)) with
              | true =>
                  dsimp only [activeView, effSol] at hG
                  change PGoodHost _ _ _ _ _ _ _ _ _ _ _ (runUnifiedHostStep _ _ _ _ _
                    ((if h = h ∧ (v.any fun e => decide (r_r ≤ e.reading)) = true
                      then postRebootView r_wake δ_r v else v).map toHostEvent)).1 at hG
                  rw [ite_eq_left ⟨rfl, ha'⟩] at hG; exact hG
              | false =>
                  have hnil : v.filter (fun e => decide (r_wake ≤ e.reading)) = [] :=
                    List.filter_eq_nil_iff.2 fun e he => by
                      have hlt_e : e.reading < r_r := by
                        have := (List.any_eq_false.mp ha') e he; simpa using this
                      simp [not_le.mpr (lt_of_lt_of_le hlt_e hrrw)]
                  have hpv : postRebootView r_wake δ_r v = [] := by
                    simp [postRebootView, hnil, dropFirstAsked]
                  rw [hpv]; dsimp only [List.map_nil, runUnifiedHostStep, List.foldl_nil]
                  exact pGoodHost_init dep lookahead c u adaptTime ermWindow p w
                    (some (h, t_r, Δ_down, δ_r)) (σ_r.states w la n) h
            by_cases hfa : isFirstPostAsked r_wake v ev = true
            · refine ⟨postRebootView r_wake δ_r v, hGb, Or.inl ⟨?_, ?_⟩⟩
              · dsimp only [activeView, effSol]
                change (if h = h ∧ ((v ++ [ev]).any fun e => decide (r_r ≤ e.reading)) = true
                  then postRebootView r_wake δ_r (v ++ [ev]) else _) = _
                rw [ite_eq_left ⟨rfl, hyes⟩, postRebootView_append_ge r_wake δ_r v hge,
                  ite_eq_left hfa]
              · exact withHostReboot_append_post_first σ h hrrw δ_r v hge hfa
            · have hf := Bool.eq_false_iff.mpr hfa
              have hst := withHostReboot_append_post_step σ h hrrw δ_r v hge hf
              refine ⟨postRebootView r_wake δ_r v, hGb,
                Or.inr ⟨δ_r, Or.inr ⟨t_r, Δ_down, rfl⟩, ?_, ?_, ?_, ?_⟩⟩
              · dsimp only [activeView, effSol]
                change (if h = h ∧ ((v ++ [ev]).any fun e => decide (r_r ≤ e.reading)) = true
                  then postRebootView r_wake δ_r (v ++ [ev]) else _) = _
                rw [ite_eq_left ⟨rfl, hyes⟩, postRebootView_append_ge r_wake δ_r v hge,
                  ite_eq_right hfa]
              · dsimp only [effClk, shiftEvent, ev]
                rw [ite_eq_left ⟨rfl, hlt_w⟩, ← hw.clock]
              · dsimp only [effSol]; rw [hst]
              · dsimp only [effSol]; rw [hst]
      · refine ⟨v, by
            dsimp only [activeView, effSol] at hG
            rw [ite_eq_right (by simp [hh])] at hG; exact hG,
          Or.inr ⟨0, Or.inl rfl,
            by dsimp only [activeView, effSol]; rw [ite_eq_right (by simp [hh]), hsh0],
            by dsimp only [effClk, ev]; rw [hsh0, ite_eq_right (by simp [hh]), ← hw.clock]; ring,
            by dsimp only [effSol, withHostReboot]; rw [ite_eq_right hh, hsh0],
            by dsimp only [effSol, withHostReboot]; rw [ite_eq_right hh, hsh0]⟩⟩

private theorem pCausalInv_states (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (p : UnifiedSpace H R)
    (w : World H R) (hw : PartialWorldLike dep p w) (rb : Option (H × Time × ℝ × ℝ)) (la : ℕ+)
    (n : ℕ) :
    let σ_eff := effSol (unifiedSolution dep lookahead c u adaptTime ermWindow) w rb
    (∀ h, PGoodHost dep lookahead c u adaptTime ermWindow p w rb (σ_eff.states w la n) h
        (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u adaptTime ermWindow) h
          ((activeView w rb h ((σ_eff.states w la n).views h)).map toHostEvent)).1)
      ∧ ∀ m ∈ (σ_eff.states w la n).inFlight, PGoodFlight dep p rb m := by
  dsimp only; set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set σ_eff := effSol σ w rb; set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  induction n with
  | zero => exact ⟨fun h => by
      have h0 : activeView w rb h [] = [] := by cases rb <;> simp [activeView]
      change PGoodHost dep lookahead c u adaptTime ermWindow p w rb (σ_eff.states w la 0) h
        (runUnifiedHostStep Nat.floor Int.floor cfg up h ((activeView w rb h []).map toHostEvent)).1
      rw [h0]; dsimp only [List.map_nil, runUnifiedHostStep, List.foldl_nil]
      exact pGoodHost_init dep lookahead c u adaptTime ermWindow p w rb (σ_eff.states w la 0) h,
      fun _ h => (by cases h)⟩
  | succ n ih =>
      obtain ⟨ihH, ihF⟩ := ih
      set st := σ_eff.states w la n
      have hdue_cur := σ_eff.eventTime_dueFrom w la n
      cases he : earliest (st.toState.key w) st.toState.due with
      | none =>
          have hst : σ_eff.states w la (n + 1) = st := by
            change st.step σ_eff w la = st; unfold CodedState.step; rw [he]
          rw [hst]; exact ⟨ihH, ihF⟩
      | some due =>
          have hmem_due := (earliest_spec _ _ _ he).1
          have hteq : σ_eff.eventTime w la n = (st.toState.key w due).1 := by
            unfold CodedSolution.eventTime; simp [st, he]
          have hdue' := st.step_dueFrom σ_eff w la he (hteq ▸ hdue_cur)
          have hstep_gen : ∀ (stE : CodedState H R (Msg H R ℝ)) (h : H) (t : Time)
              (obs : Observation H R (Msg H R ℝ × CodedSend))
              (hviews : stE.views = st.views)
              (hinf : ∀ m ∈ stE.inFlight, PGoodFlight dep p rb m)
              (hst1 : (σ_eff.states w la (n + 1)).views = (stE.handle σ_eff w la h t obs).views
                ∧ (σ_eff.states w la (n + 1)).inFlight = (stE.handle σ_eff w la h t obs).inFlight)
              (ht_eq : t = (st.toState.key w due).1)
              (hobs_ok : ∀ δ : ℝ, match toObs (shiftObs δ obs) with
                | .handed frames _ => ∃ b, h = dep.sender ∧ t = (unifiedWorld dep p).source.handed b
                    ∧ frames = ((unifiedWorld dep p).source.brings b).map
                        fun k => (k, (unifiedWorld dep p).target k)
                | .asked _ _ _ => True
                | .received origin contents _ _ => ∃ m0, m0.origin = origin ∧ m0.destination = h
                    ∧ m0.contents.1 = contents ∧ m0.arrival = t ∧ PGoodFlight dep p rb m0
                | .timer => True),
              (∀ h', PGoodHost dep lookahead c u adaptTime ermWindow p w rb
                (σ_eff.states w la (n + 1)) h' (runUnifiedHostStep Nat.floor Int.floor cfg up h'
                  ((activeView w rb h' ((σ_eff.states w la (n + 1)).views h')).map toHostEvent)).1)
              ∧ ∀ m ∈ (σ_eff.states w la (n + 1)).inFlight, PGoodFlight dep p rb m := by
            intro stE h t obs hviews hinf hst1 ht_eq hobs_ok
            have hle : ∀ a, st.toState.DueFrom w a → a ≤ t := fun a ha =>
              ht_eq ▸ pDueFrom_le ha hmem_due
            have hdue_t : (σ_eff.states w la (n + 1)).toState.DueFrom w t := ht_eq ▸ hdue'
            obtain ⟨v_base, hGb, hcase⟩ := pStep_dispatch dep lookahead c u adaptTime ermWindow p w
              hw rb la n h t obs (hteq.trans ht_eq.symm) (ihH h)
            have hv_upd : ∀ h', (σ_eff.states w la (n + 1)).views h'
                = if h' = h then st.views h ++ [⟨(w.clock h).read t, obs⟩]
                  else st.views h' := fun h' => by
              rw [hst1.1, handle_views_eq, hviews]; by_cases hh : h' = h
              · subst hh; simp [Function.update_self]
              · simp [hh]
            rcases hcase with ⟨hav, hact⟩ | ⟨δ, _, hav, hread, hsends, _⟩
            · refine ⟨fun h' => ?_, fun m hm => ?_⟩
              · rw [hv_upd h']; by_cases hh : h' = h
                · subst hh; rw [ite_eq_left rfl]; dsimp only [st, σ_eff]; rw [hav]
                  exact pGoodHost_mono hGb hle hdue_t
                · rw [ite_eq_right hh]; exact pGoodHost_mono (ihH h') hle hdue_t
              · rw [hst1.2] at hm; dsimp only [CodedState.handle] at hm
                rw [hviews] at hm; dsimp only [st, σ_eff] at hm; rw [hact] at hm
                rcases pMem_sendAll w h t _ _ _ hm with hm0 | ⟨_, hnil, _⟩
                · exact hinf m hm0
                · cases hnil
            · have hpres := pStepHost_preserves dep lookahead c u ha ermWindow p w rb st
                (σ_eff.states w la (n + 1)) h t
                (runUnifiedHostStep Nat.floor Int.floor cfg up h (v_base.map toHostEvent)).1
                (toObs (shiftObs δ obs)) hGb hle hdue_t (hobs_ok δ)
              have hev' : toHostEvent (shiftEvent δ ⟨(w.clock h).read t, obs⟩)
                  = ⟨effClk (unifiedWorld dep p) rb h t, toObs (shiftObs δ obs)⟩ := by
                unfold toHostEvent; rw [← hread]; rfl
              refine ⟨fun h' => ?_, fun m hm => ?_⟩
              · rw [hv_upd h']; by_cases hh : h' = h
                · subst hh; rw [ite_eq_left rfl]; dsimp only [st, σ_eff]; rw [hav, List.map_append,
                    List.map_singleton, hev']
                  simpa only [runUnifiedHostStep, List.foldl_append,
                    List.foldl_cons, List.foldl_nil]
                    using hpres.1
                · rw [ite_eq_right hh]; exact pGoodHost_mono (ihH h') hle hdue_t
              · rw [hst1.2] at hm; dsimp only [CodedState.handle] at hm
                rcases pMem_sendAll w h t _ _ _ hm with hm0 | ⟨s, hs, hm1, hm2, hm3, hlt⟩
                · exact hinf m hm0
                · rw [hviews] at hs; dsimp only [st, σ_eff] at hs; rw [hsends] at hs
                  simp only [unifiedSolution, HostAction.toCodedAction, List.mem_map,
                    List.map_append, List.map_singleton, hev', runUnifiedHostStep,
                    List.foldl_append,
                    List.foldl_cons, List.foldl_nil] at hs
                  obtain ⟨s0, hs0, hseq⟩ := hs
                  exact hpres.2 s0.1 s0.2.1 s0.2.2 hs0 m hm1
                    (hm2.trans (congrArg Prod.fst hseq).symm)
                    (hm3.trans (congrArg (fun z => z.2.1) hseq).symm) hlt
          rcases st.toState.mem_due hmem_due with
            rfl | ⟨r, rfl⟩ | ⟨idx, hidx, rfl⟩ | ⟨idx, hidx, rfl⟩
          · refine hstep_gen st w.sender (w.source.handed st.handedNext) _ rfl ihF
              ⟨by change (st.step σ_eff w la).views = _; unfold CodedState.step; rw [he],
               by change (st.step σ_eff w la).inFlight = _; unfold CodedState.step; rw [he]⟩
              (by simp [State.key]) fun _ => by
                dsimp only [shiftObs, toObs]
                exact ⟨st.handedNext, hw.sender, by rw [hw.source], by rw [hw.source, hw.target]⟩
          · refine hstep_gen st (w.host r) ((w.speaker r).asked (st.askedNext r)) _ rfl ihF
              ⟨by change (st.step σ_eff w la).views = _; unfold CodedState.step; rw [he],
               by change (st.step σ_eff w la).inFlight = _; unfold CodedState.step; rw [he]⟩
              (by simp [State.key]) fun _ => trivial
          · set m0 := st.inFlight[idx]
            refine hstep_gen { st with inFlight := st.inFlight.eraseIdx idx }
              m0.destination m0.arrival _ rfl (fun m hm => ihF m (List.mem_of_mem_eraseIdx hm))
              ⟨by change (st.step σ_eff w la).views = _; unfold CodedState.step; rw [he]
                  dsimp only; rw [List.getElem?_eq_getElem hidx],
               by change (st.step σ_eff w la).inFlight = _; unfold CodedState.step; rw [he]
                  dsimp only; rw [List.getElem?_eq_getElem hidx]⟩
              (by simp [State.key, List.getElem?_eq_getElem hidx, m0]) fun _ => by
                dsimp only [shiftObs, toObs]
                exact ⟨m0, rfl, rfl, rfl, rfl, ihF m0 (List.getElem_mem hidx)⟩
          · set u0 := st.timers[idx]
            refine hstep_gen { st with timers := st.timers.eraseIdx idx } u0.host u0.time .timer
              rfl ihF
              ⟨by change (st.step σ_eff w la).views = _; unfold CodedState.step; rw [he]
                  dsimp only; rw [List.getElem?_eq_getElem hidx],
               by change (st.step σ_eff w la).inFlight = _; unfold CodedState.step; rw [he]
                  dsimp only; rw [List.getElem?_eq_getElem hidx]⟩
              (by simp [State.key, List.getElem?_eq_getElem hidx, u0]) fun _ => trivial

private theorem pPlayBlock_mem_guard (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (outs : List ℕ) {j : ℕ} {x : ℝ}
    (hmem : (j, x) ∈ (playBlock p guard target last lqr outs).2.2) : guard x = true := by
  have hfold : ∀ (l : List ℕ) (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)),
      (∀ z ∈ acc.2.2, guard z.2 = true) →
      ∀ z ∈ (l.foldl (fun a k => playSample p guard (target k) k a) acc).2.2, guard z.2 = true := by
    intro l; induction l with
    | nil => intro _ h; exact h
    | cons k ks ih =>
        intro acc hacc; refine ih _ fun z hz => ?_
        unfold playSample at hz; dsimp only at hz; split_ifs at hz with hg
        · rcases List.mem_append.mp hz with hz | hz
          · exact hacc z hz
          · rw [List.mem_singleton.mp hz]; exact hg
        · exact hacc z hz
  exact hfold outs (last, lqr, []) (fun _ h => (by cases h)) (j, x) hmem

private theorem partial_played_lag_and_latency (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (p : UnifiedSpace H R)
    (w : World H R) (hw : PartialWorldLike dep p w) (rb : Option (H × Time × ℝ × ℝ)) :
    let σ_eff := effSol (unifiedSolution dep lookahead c u adaptTime ermWindow) w rb
    let plays := σ_eff.plays w lookahead
    let w₀ := unifiedWorld dep p
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
      + 4 * rbJump rb * Real.exp maxClockLogRate
    (∀ r k x, plays r k = some x →
      -(Real.exp maxClockLogRate / dep.rate) ≤ (w₀.speaker r).out k - w₀.captured x
        ∧ (w₀.speaker r).out k - w₀.captured x ≤ L)
    ∧ (∀ r n l, w₀.latency plays r n = some l →
      -(Real.exp maxClockLogRate / dep.rate) ≤ l ∧ l ≤ L) := by
  dsimp only; set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set σ_eff := effSol σ w rb; set plays := σ_eff.plays w lookahead
  set w₀ := unifiedWorld dep p; set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    + 4 * rbJump rb * Real.exp maxClockLogRate
  have hlag_k : ∀ r k x, plays r k = some x →
      0 ≤ x ∧ (w₀.speaker r).out (k + 1) - w₀.source.capture ⌊x⌋₊ ≤ L
        ∧ w₀.source.capture ⌊x⌋₊ < (w₀.speaker r).out k := fun r k x hx => by
    obtain ⟨hx0, hcap_lt⟩ := codedSolution_plays_capture_lt_out σ_eff w lookahead r k hx
    have hfl : ⌊x⌋.toNat = ⌊x⌋₊ := by
      rw [Int.floor_eq_iff.mpr ⟨Nat.floor_le hx0, by exact_mod_cast Nat.lt_floor_add_one x⟩]
      exact Int.toNat_natCast ⌊x⌋₊
    rw [hfl, hw.source, hw.out] at hcap_lt
    obtain ⟨b, n, hk, -, he, hact⟩ := exists_asked_step_of_plays σ_eff w lookahead hx
    have hteq : σ_eff.eventTime w lookahead n = (w.speaker r).asked b := by
      unfold CodedSolution.eventTime; simp [he, State.key]
    have hInv :=
      (pCausalInv_states dep lookahead c u ha ermWindow p w hw rb lookahead n).1 (w.host r)
    obtain ⟨v_base, hGb, hcase⟩ := pStep_dispatch dep lookahead c u adaptTime ermWindow p w hw rb
      lookahead n (w.host r) ((w.speaker r).asked b)
      (.asked r ((w.speaker r).block b) ((w.speaker r).reported b)) hteq hInv
    rcases hcase with ⟨_, h0⟩ | ⟨δ, _, _, hread, _, hplays⟩
    · dsimp only [σ_eff] at hact; rw [h0] at hact; cases hact
    · set st :=
        (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r) (v_base.map toHostEvent)).1
      set now := effClk w₀ rb (w.host r) ((w.speaker r).asked b)
      have hev' : toHostEvent (shiftEvent δ (⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩ :
            Event H R (Msg H R ℝ × CodedSend)))
          = ⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b + δ)⟩ := by
        unfold toHostEvent; rw [← hread]; rfl
      dsimp only [σ_eff] at hact; rw [hplays] at hact
      simp only [unifiedSolution, HostAction.toCodedAction, List.map_append, List.map_singleton,
        hev', runUnifiedHostStep, List.foldl_append, List.foldl_cons, List.foldl_nil] at hact
      have hguard : unifiedAskedGuard dep lookahead c u adaptTime ermWindow
          (w.host r) st now x = true := by
        have hmem := playAt_mem hact
        have heq_p : (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
              ⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b + δ)⟩).2.plays
            = (playBlock up.base
                (unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st now)
                (unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st now r
                  ((w.speaker r).block b) ((w.speaker r).reported b + δ))
                (st.lastPlayed r) (st.lqr r) ((w.speaker r).block b)).2.2 := by
          unfold unifiedStepHost; dsimp only; cases ht : st.ticking <;>
            · simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked]
              exact congrArg (fun q : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => q.2.2) (by congr 1)
        change (k, x) ∈ (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
          ⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b + δ)⟩).2.plays at hmem
        rw [heq_p] at hmem; exact pPlayBlock_mem_guard _ _ _ _ _ _ hmem
      obtain ⟨ref, refRead, tgtLat, hcr, href_le, _, hfresh⟩ :=
        unifiedAskedGuard_ageBounded dep lookahead c u adaptTime ermWindow (w.host r) st hguard
      obtain ⟨t_rx, hrx_eq, hrx_lag⟩ := hGb.capRef ref refRead tgtLat hcr
      have hdt_ask := effClk_time_sub_le dep p rb (w.host r)
        (t₁ := t_rx) (t₂ := (w.speaker r).asked b)
        (show (0 : ℝ) ≤ (up.base.maxLat + 1) * physRateBound by
          change (0 : ℝ) ≤ (10 + 1) * physRateBound; unfold physRateBound; norm_num)
        (by dsimp only [now] at hfresh; rw [hrx_eq]; exact hfresh)
      have hdt_out : (w₀.speaker r).out (k + 1) - (w.speaker r).asked b ≤ depMaxLeadBlock dep := by
        have hmem : (w₀.speaker r).first b ≤ k ∧ k < (w₀.speaker r).first (b + 1) := by
          unfold PlaybackDevice.block at hk; rw [List.mem_range'] at hk
          dsimp only [w₀]; rw [hw.first] at hk; omega
        have hfb : (w₀.speaker r).first b = b * dep.devBlockSize (some (dep.device r)) := rfl
        have hfb1 : (w₀.speaker r).first (b + 1) =
            (b + 1) * dep.devBlockSize (some (dep.device r)) := rfl
        have hsub := (unifiedWorld_out_sub_bounds dep p r
          (by rw [hfb] at hmem; omega : b * dep.devBlockSize (some (dep.device r)) ≤ k + 1)).2
        have hdiff : (((k + 1 : ℕ) : ℝ) - ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ))
              / dep.rate ≤ (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
          refine div_le_div_of_nonneg_right ?_ dep.rate_pos.le
          have h1 : k + 1 - b * dep.devBlockSize (some (dep.device r))
              ≤ dep.devBlockSize (some (dep.device r)) := by
            rw [hfb1] at hmem; have := add_mul b 1 (dep.devBlockSize (some (dep.device r))); omega
          rw [← Nat.cast_sub (by rw [hfb] at hmem; omega)]; exact_mod_cast h1
        have hreq : (w₀.speaker r).out (b * dep.devBlockSize (some (dep.device r)))
            - Real.exp maxClockLogRate * dep.speakerLead r ≤ (w₀.speaker r).asked b := by
          have h1 : PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b
              ≤ (w₀.speaker r).asked b :=
            GenerativeWorld.le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _
          have h2 : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
              ≤ PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b := by
            unfold PathSample.speakerPrePause
            refine le_trans ?_ (StreamingWorld.le_fifoMax _ b)
            exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..)
          set ℓ := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2)
            dep (some (dep.device r))
          have hcont := PathSample.continuous_devLogRateAt _ _ (extractRegular p.1 p.2)
            dep (some (dep.device r))
          have hbdd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2)
            dep (some (dep.device r))
          have hsurj := clockAdvance_surjective hcont
            (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
            (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
          have h12 : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
              ≤ (w₀.speaker r).out (b * dep.devBlockSize (some (dep.device r))) :=
            (clockAdvanceTime_strictMono hcont hsurj).monotone (by linarith [dep.speakerLead_pos r])
          have hlo := (StreamingWorld.clockAdvance_sub_bounds hcont hbdd h12).1
          have hca1 : clockAdvance ℓ
              (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b)
              = clockAdvance ℓ (PathSample.devStartTime (extractDyn p.2) (dep.device r))
                + ((b * dep.devBlockSize (some (dep.device r)) : ℕ) / dep.rate
                  - dep.speakerLead r) :=
            clockAdvance_clockAdvanceTime hsurj _
          have hca2 : clockAdvance ℓ
              ((w₀.speaker r).out (b * dep.devBlockSize (some (dep.device r))))
              = clockAdvance ℓ (PathSample.devStartTime (extractDyn p.2) (dep.device r))
                + ((b * dep.devBlockSize (some (dep.device r)) : ℕ) / dep.rate) :=
            clockAdvance_clockAdvanceTime hsurj _
          have hinv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
            rw [← Real.exp_add]; simp
          rw [hca1, hca2] at hlo
          have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos maxClockLogRate).le
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos maxClockLogRate).le
        linarith [hw.asked_ge r b, speaker_lead_block_le_depMaxLeadBlock dep r]
      have hdt_ref : w₀.source.capture ref - w₀.source.capture ⌊x⌋₊
          ≤ Real.exp maxClockLogRate * (up.base.maxLat + 1)
            + Real.exp maxClockLogRate / dep.rate := by
        rcases le_total ref ⌊x⌋₊ with hle | hle
        · have hm := w₀.source.capture_strictMono.monotone hle
          have h1 : 0 ≤ Real.exp maxClockLogRate * (up.base.maxLat + 1) := by
            change 0 ≤ Real.exp maxClockLogRate * (10 + 1); positivity
          have h2 : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
            div_nonneg (Real.exp_pos _).le dep.rate_pos.le
          linarith
        · have hsub := (unifiedWorld_capture_sub_bounds dep p hle).2
          have hlt := Nat.lt_floor_add_one x
          have hd : ((ref : ℝ) - (⌊x⌋₊ : ℝ)) / dep.rate ≤ (up.base.maxLat + 1) + 1 / dep.rate := by
            have h1 := div_le_div_of_nonneg_right
              (by linarith : (ref : ℝ) - (⌊x⌋₊ : ℝ) ≤ (up.base.maxLat + 1) * dep.rate + 1)
              dep.rate_pos.le
            rwa [add_div, mul_div_cancel_right₀ _ dep.rate_pos.ne'] at h1
          have hm := mul_le_mul_of_nonneg_left hd (Real.exp_pos maxClockLogRate).le
          rw [mul_add, mul_one_div] at hm; exact hsub.trans hm
      refine ⟨hx0, ?_, hcap_lt⟩; dsimp only [L]; unfold unifiedHardLatencyCap; dsimp only; linarith
  refine ⟨fun r k x hx => ?_, fun r n l hl => ?_⟩
  · obtain ⟨hx0, hhi, hlo⟩ := hlag_k r k x hx
    have hcap_eq : w₀.captured x = w₀.source.capture ⌊x⌋₊
        + (x - (⌊x⌋₊ : ℝ)) * (w₀.source.capture (⌊x⌋₊ + 1) - w₀.source.capture ⌊x⌋₊) := rfl
    have hstep_nn : 0 ≤ w₀.source.capture (⌊x⌋₊ + 1) - w₀.source.capture ⌊x⌋₊ :=
      sub_nonneg.mpr (w₀.source.capture_strictMono (Nat.lt_succ_self _)).le
    have hcf : w₀.source.capture ⌊x⌋₊ ≤ w₀.captured x := by
      rw [hcap_eq]; nlinarith [Nat.floor_le hx0]
    have hcc : w₀.captured x ≤ w₀.source.capture (⌊x⌋₊ + 1) := by
      rw [hcap_eq]; nlinarith [Nat.lt_floor_add_one x]
    have hstep := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ ⌊x⌋₊)).2
    have h1 : (((⌊x⌋₊ + 1 : ℕ) : ℝ) - (⌊x⌋₊ : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    rw [h1, mul_one_div] at hstep
    have hout_m := ((w₀.speaker r).out_strictMono (Nat.lt_succ_self k)).le
    exact ⟨by linarith, by linarith⟩
  · classical
    unfold World.latency World.playTime Spec.playTime at hl
    simp only [Option.map_eq_some_iff] at hl; obtain ⟨t_play, htp, rfl⟩ := hl
    by_cases hex : ∃ k, Covers (plays r) k n
    · rw [dite_eq_left hex] at htp; set k := Nat.find hex
      rcases Nat.find_spec hex with ⟨x, y, hkx, hky, hxy, _, hxn, hny⟩
      rw [hkx, hky] at htp; simp only [Option.some.injEq] at htp
      have hfr0 : 0 ≤ ((n : ℝ) - x) / (y - x) := div_nonneg (by linarith) (by linarith)
      have hfr1 : ((n : ℝ) - x) / (y - x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hom : 0 ≤ (w₀.speaker r).out (k + 1) - (w₀.speaker r).out k :=
        sub_nonneg.mpr ((w₀.speaker r).out_strictMono (Nat.lt_succ_self k)).le
      have ht_lo : (w₀.speaker r).out k ≤ t_play := by rw [← htp]; nlinarith
      have ht_hi : t_play ≤ (w₀.speaker r).out (k + 1) := by rw [← htp]; nlinarith
      obtain ⟨_, hhi_k, _⟩ := hlag_k r k x hkx
      obtain ⟨_, _, hcap_y⟩ := hlag_k r (k + 1) y hky
      have hc_lo := w₀.source.capture_strictMono.monotone (Nat.floor_le_of_le hxn)
      have hc_hi := w₀.source.capture_strictMono.monotone (Nat.le_floor hny)
      have hstep := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)).2
      have h1 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
      rw [h1, mul_one_div] at hstep
      exact ⟨by linarith, by linarith⟩
    · rw [dite_eq_right hex] at htp; cases htp

/-- **Deterministic latency bounds under single-speaker device timeline reset:** across any suspend
gap `Δ_s` and arbitrary device-clock jump `δ_d`, `unifiedSolution`'s `deviceFilter` + `ageBounded`
guard keeps every played frame's latency within `[-exp κ / dep.rate, unifiedHardLatencyCap]`. -/
theorem unifiedSolution_deviceReset_latency_bounds (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (r₀ : Fin R) (t_r Δ_s δ_d : ℝ) (r : Fin R) (n : ℕ) {l : ℝ}
    (hl : (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d).latency
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
        (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead) r n = some l) :
    -(Real.exp maxClockLogRate / dep.rate) ≤ l
      ∧ l ≤ unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow := by
  have hw : PartialWorldLike dep p (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) :=
    ⟨rfl, rfl, rfl, rfl, rfl,
      fun r' => by by_cases hr : r' = r₀ <;> simp [worldDeviceReset, hr],
      fun r' => by by_cases hr : r' = r₀ <;> simp [worldDeviceReset, hr],
      fun r' b => by
        by_cases hr : r' = r₀
        · subst hr; dsimp only [worldDeviceReset]; rw [ite_eq_left rfl]; dsimp only
          split_ifs <;> [exact le_rfl; exact le_max_left _ _]
        · dsimp only [worldDeviceReset]; rw [ite_eq_right hr]⟩
  have hlat_eq : (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d).latency
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
        (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead) r n
      = (unifiedWorld dep p).latency ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
        (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead) r n := by
    unfold World.latency World.playTime; congr 2; funext k; exact hw.out r ▸ rfl
  rw [hlat_eq] at hl
  simpa only [rbJump, mul_zero, zero_mul, add_zero] using
    (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _ hw none).2 r n l hl

/-- **Deterministic latency bounds under single-host reboot with offline downtime:** for any
rebooted host `h₀`, reboot time `t_r`, offline downtime `Δ_down`, and fresh clock offset `δ_r : ℝ`,
every played frame's latency lies in `[-exp κ / dep.rate, hostRebootHardLatencyCap ... δ_r]`. -/
theorem unifiedSolution_hostReboot_latency_bounds (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (h₀ : H) (t_r Δ_down δ_r : ℝ) (r : Fin R) (n : ℕ) {l : ℝ}
    (hl : (unifiedWorld dep p).latency
      (hostRebootPlays (unifiedSolution dep lookahead c u adaptTime ermWindow)
        (unifiedWorld dep p) lookahead h₀ t_r Δ_down δ_r) r n = some l) :
    -(Real.exp maxClockLogRate / dep.rate) ≤ l
      ∧ l ≤ hostRebootHardLatencyCap dep lookahead c u adaptTime ermWindow δ_r :=
  (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => le_rfl⟩
    (some (h₀, t_r, Δ_down, δ_r))).2 r n l hl

end PartialLatency

/-! ### 4.4 Expected Accrued Cost & Poisson Renewal Cost Bounds under Partial Restarts -/

section PartialExpectedBounds

variable [DecidableEq H]

omit [DecidableEq H] in
/-- Finite transient budget for the partial-restart expected-cost bound parameterized by a
deterministic latency ceiling `L`. -/
def partialBootTransient (dep : Deployment H R) (c : Weights) (u L : ℝ) : ℝ≥0∞ :=
  let rOut := dep.rate * Real.exp maxClockLogRate
  let s0 := Real.exp maxClockLogRate / dep.rate
  let mCoef := Real.exp (2 * maxClockLogRate) + rOut * (L + s0)
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal s0
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L * ENNReal.ofReal s0
    + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2)
        + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment) * ENNReal.ofReal s0
    + (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u * (10 * rOut + 1))
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal (mCoef * (10 * rOut + 1))
    + (c.discontinuities : ℝ≥0∞) * (ENNReal.ofReal (10 * rOut + 1) + 1)

omit [DecidableEq H] in
/-- Finite steady-state cost-rate ceiling for the partial-restart expected-cost bound parameterized
by a deterministic latency ceiling `L`. -/
def partialTailCeiling (dep : Deployment H R) (c : Weights) (u L : ℝ) : ℝ≥0∞ :=
  let rOut := dep.rate * Real.exp maxClockLogRate
  let s0 := Real.exp maxClockLogRate / dep.rate
  let mCoef := Real.exp (2 * maxClockLogRate) + rOut * (L + s0)
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2)
        + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)
    + (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u * rOut)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal (mCoef * rOut)
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal rOut

omit [DecidableEq H] in
theorem partialBootTransient_lt_top (dep : Deployment H R) (c : Weights) (u L : ℝ) :
    partialBootTransient dep c u L < ⊤ := by
  unfold partialBootTransient; dsimp only
  repeat refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  all_goals first
    | exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top
    | exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)) ENNReal.ofReal_lt_top
    | exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    | exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)

omit [DecidableEq H] in
theorem partialTailCeiling_lt_top (dep : Deployment H R) (c : Weights) (u L : ℝ) :
    partialTailCeiling dep c u L < ⊤ := by
  unfold partialTailCeiling; dsimp only
  repeat refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  all_goals first
    | exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    | exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)

private def pLastIdx (plays : ℕ → Option ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if (plays k).isSome then k else pLastIdx plays k

omit [DecidableEq H] in
private theorem pLastIdx_spec (plays : ℕ → Option ℝ) (K : ℕ) :
    pLastIdx plays K ≤ K
      ∧ ((∃ j < K, (plays j).isSome) →
          pLastIdx plays K < K ∧ (plays (pLastIdx plays K)).isSome
            ∧ Nat.findGreatest (fun j => (plays j).isSome) (K - 1) = pLastIdx plays K) := by
  induction K with
  | zero => exact ⟨le_rfl, fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
      dsimp only [pLastIdx]; split_ifs with hk
      · refine ⟨Nat.le_succ k, fun _ => ⟨Nat.lt_succ_self k, hk, ?_⟩⟩
        exact le_antisymm (Nat.findGreatest_le k) (Nat.le_findGreatest le_rfl hk)
      · refine ⟨ih.1.trans (Nat.le_succ k), fun ⟨j, hjk, hj⟩ => ?_⟩
        have hlt : j < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | rfl
          · exact h
          · exact absurd hj hk
        obtain ⟨h1, h2, h3⟩ := ih.2 ⟨j, hlt, hj⟩
        refine ⟨h1.trans (Nat.lt_succ_self k), h2, ?_⟩
        have hk_pos : 0 < k := Nat.zero_lt_of_lt hlt
        have hfg : Nat.findGreatest (fun i => (plays i).isSome) k
            = Nat.findGreatest (fun i => (plays i).isSome) (k - 1) := by
          have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
          conv_lhs => rw [this, Nat.findGreatest_succ]
          rw [← this, ite_eq_right hk]
        simpa [Nat.add_sub_cancel] using hfg.trans h3

private theorem partial_sum_missedAt_le (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
    {plays : ℕ → Option ℝ} {u L : ℝ} (hu1 : u < 1) (hL : 0 ≤ L)
    (hnonneg : ∀ k x, plays k = some x → 0 ≤ x)
    (hstep : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hlag : ∀ k x, plays k = some x →
      -(Real.exp maxClockLogRate / dep.rate) ≤ ((unifiedWorld dep p).speaker r).out k
        - (unifiedWorld dep p).captured x
      ∧ ((unifiedWorld dep p).speaker r).out k - (unifiedWorld dep p).captured x ≤ L) (K : ℕ) :
    ∑ k ∈ Finset.range K, (missedAt plays k : ℝ)
      ≤ (Real.exp (2 * maxClockLogRate)
          + dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate))
        * (K : ℝ) := by
  set s0 := Real.exp maxClockLogRate / dep.rate
  set rOut := dep.rate * Real.exp maxClockLogRate
  set a := Real.exp (2 * maxClockLogRate) - 1
  set b := 1 + rOut * (L + s0)
  have ha_nn : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hs0_nn : 0 ≤ s0 := div_nonneg (Real.exp_pos _).le dep.rate_pos.le
  have hb_ge1 : 1 ≤ b := le_add_of_nonneg_right (mul_nonneg hrOut_nn (by linarith))
  have hmain : ∀ m : ℕ, ∑ k ∈ Finset.range m, (missedAt plays k : ℝ)
      ≤ a * (pLastIdx plays m : ℝ) + b * (m : ℝ) := by
    intro m; induction m with
    | zero => simp [pLastIdx]
    | succ k ih =>
        rw [Finset.sum_range_succ]; dsimp only [pLastIdx]
        cases hk : plays k with
        | none =>
            have hm1 : missedAt plays k = 1 := by unfold missedAt; rw [hk]
            rw [hm1]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              Nat.cast_one, Nat.cast_add]; linarith
        | some y =>
            simp only [Option.isSome_some, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            by_cases hex : ∃ j < k, (plays j).isSome
            · obtain ⟨hj_lt, hj_some, hfg⟩ := (pLastIdx_spec plays k).2 hex
              set j := pLastIdx plays k
              rcases Option.isSome_iff_exists.mp hj_some with ⟨x, hx⟩
              by_cases hadj : j + 1 = k
              · have hm0 : missedAt plays k = 0 := by
                  rw [← hadj] at hk ⊢
                  exact missedAt_eq_zero_of_continuous_withinStep hu1 hx hk (hstep j x y hx hk)
                rw [hm0, Nat.cast_zero]
                have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj_lt.le
                nlinarith
              · have hm_eq : missedAt plays k
                    = (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat + ⌊1 - (y - x)⌋.toNat := by
                  unfold missedAt; rw [hk]; dsimp only; rw [ite_eq_left hex, hfg, hx]
                have hres := missedAt_resume_le_of_latency dep p r hj_lt
                  (hnonneg j x hx) (hnonneg k y hk)
                dsimp only at hres
                obtain ⟨hlj1, hlj2⟩ := hlag j x hx
                obtain ⟨hlk1, hlk2⟩ := hlag k y hk
                have habs : |((unifiedWorld dep p).speaker r).out j
                    - (unifiedWorld dep p).captured x
                    - (((unifiedWorld dep p).speaker r).out k - (unifiedWorld dep p).captured y)|
                    ≤ L + s0 := abs_le.mpr ⟨by linarith, by linarith⟩
                have hmul := mul_le_mul_of_nonneg_left habs hrOut_nn
                rw [hm_eq]; linarith
            · have hm0 : missedAt plays k = 0 := by
                unfold missedAt; rw [hk]; dsimp only; rw [ite_eq_right hex]
              have hj0 : (pLastIdx plays k : ℝ) ≤ (k : ℝ) :=
                by exact_mod_cast (pLastIdx_spec plays k).1
              rw [hm0, Nat.cast_zero]; nlinarith
  have hle : (pLastIdx plays K : ℝ) ≤ (K : ℝ) := by exact_mod_cast (pLastIdx_spec plays K).1
  calc ∑ k ∈ Finset.range K, (missedAt plays k : ℝ)
      ≤ a * (pLastIdx plays K : ℝ) + b * (K : ℝ) := hmain K
    _ ≤ a * (K : ℝ) + b * (K : ℝ) := by nlinarith
    _ = _ := by dsimp only [a, b, rOut, s0]; ring

private theorem partial_accrued_and_renewal_le (dep : Deployment H R) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) {L : ℝ} (hs0L : Real.exp maxClockLogRate / dep.rate ≤ L)
    (plays : UnifiedSpace H R → Fin R → ℕ → Option ℝ)
    (hnonneg : ∀ p r k x, plays p r k = some x → 0 ≤ x)
    (hstep : ∀ p r k x y, plays p r k = some x → plays p r (k + 1) = some y → |y - x - 1| ≤ u)
    (hlag : ∀ p r k x, plays p r k = some x →
      -(Real.exp maxClockLogRate / dep.rate) ≤ ((unifiedWorld dep p).speaker r).out k
        - (unifiedWorld dep p).captured x
      ∧ ((unifiedWorld dep p).speaker r).out k - (unifiedWorld dep p).captured x ≤ L)
    (hlat : ∀ p r n l, (unifiedWorld dep p).latency (plays p) r n = some l →
      -(Real.exp maxClockLogRate / dep.rate) ≤ l ∧ l ≤ L) :
    (∀ {T : Time}, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedCost (plays p) c T ∂unifiedMeasure
        ≤ partialBootTransient dep c u L + partialTailCeiling dep c u L * ENNReal.ofReal T)
    ∧ (∀ {lam : ℝ}, 0 < lam →
      ∫⁻ p : UnifiedSpace H R,
          renewalCost lam (fun T => (unifiedWorld dep p).accruedCost (plays p) c T) ∂unifiedMeasure
        ≤ partialTailCeiling dep c u L + ENNReal.ofReal lam * partialBootTransient dep c u L) := by
  set rOut := dep.rate * Real.exp maxClockLogRate
  set s0 := Real.exp maxClockLogRate / dep.rate
  set mCoef := Real.exp (2 * maxClockLogRate) + rOut * (L + s0)
  have hs0_nn : 0 ≤ s0 := div_nonneg (Real.exp_pos _).le dep.rate_pos.le
  have hL_nn : 0 ≤ L := hs0_nn.trans hs0L
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hrough_nn : 0 ≤ unifiedRoughCap dep u := by
    unfold unifiedRoughCap
    exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le
  have hmCoef_nn : 0 ≤ mCoef :=
    add_nonneg (Real.exp_pos _).le (mul_nonneg hrOut_nn (add_nonneg hL_nn hs0_nn))
  set A0 : Time → ℝ≥0∞ := fun T => ((c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)) * ENNReal.ofReal (T + s0)
  set A1 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set A2 : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal mCoef + (c.discontinuities : ℝ≥0∞)
  set M : UnifiedSpace H R → Time → ℝ≥0∞ := fun p T =>
    A0 T
    + A1 * (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T
    + A2 * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
    + (c.discontinuities : ℝ≥0∞)
  have hM_mono : ∀ p, Monotone (M p) := fun p T₁ T₂ hT => by
    dsimp only [M, A0]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
    · gcongr
    · exact mul_le_mul_right ((unifiedWorld dep p).accruedFrames_monotone _ hT) _
    · exact mul_le_mul_right ((unifiedWorld dep p).accruedOutputs_monotone _ hT) _
  have hm_out : ∀ T, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := fun T => by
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
  have hm_tgt : ∀ T, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T := fun T => by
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
    refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ =>
      Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).capture n)
        measurable_const)
        ((((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.mul
          ((((unifiedWorld_measurableWorld dep).capture (n + 1)).sub
            ((unifiedWorld_measurableWorld dep).capture n)).ennreal_ofReal))
        measurable_const
  have hM_meas : ∀ T, Measurable fun p : UnifiedSpace H R => M p T := fun T =>
    ((measurable_const.add (measurable_const.mul (hm_tgt T))).add
      (measurable_const.mul (hm_out T))).add measurable_const
  have hM_ge : ∀ p T, 0 ≤ T → (unifiedWorld dep p).accruedCost (plays p) c T ≤ M p T :=
    fun p T _ => by
    set w := unifiedWorld dep p; set pl := plays p; unfold World.accruedCost
    have hsync_n : ∀ n, w.syncCost pl n ≤ ENNReal.ofReal ((2 * L) ^ 2) := fun n => by
      by_cases hR : R = 0
      · subst hR; simp [World.syncCost]
      · have hR2_0 : ((R : ℝ≥0∞) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hR)
        have hR2_t : ((R : ℝ≥0∞) ^ 2) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top R)
        unfold World.syncCost
        calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2),
              w.pairCost pl q.1 q.2 n
            ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ _q ∈ Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2),
              ENNReal.ofReal ((2 * L) ^ 2) := by
              gcongr with q _; unfold World.pairCost
              cases ht1 : w.playTime pl q.1 n with
              | none => exact zero_le
              | some t1 => cases ht2 : w.playTime pl q.2 n with
                | none => exact zero_le
                | some t2 =>
                    have hl1 := hlat p q.1 n (t1 - w.source.capture n)
                      (by dsimp only [w, pl] at ht1 ⊢; simp [World.latency, ht1])
                    have hl2 := hlat p q.2 n (t2 - w.source.capture n)
                      (by dsimp only [w, pl] at ht2 ⊢; simp [World.latency, ht2])
                    refine ENNReal.ofReal_le_ofReal ?_
                    have hdiff : |t1 - t2| ≤ 2 * L := abs_le.mpr ⟨by linarith, by linarith⟩
                    nlinarith [sq_abs (t1 - t2)]
          _ ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ((R : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((2 * L) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; gcongr
              have hcard : (Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)).card
                  ≤ R ^ 2 := by
                calc _ ≤ (Finset.univ : Finset (Fin R × Fin R)).card := Finset.card_filter_le _ _
                  _ = R ^ 2 := by simp [sq]
              exact_mod_cast hcard
          _ = ENNReal.ofReal ((2 * L) ^ 2) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hR2_0 hR2_t, one_mul]
    have hlat_n : ∀ n, w.latencyCost pl n ≤ ENNReal.ofReal L := fun n => by
      by_cases hR : R = 0
      · subst hR; simp [World.latencyCost]
      · have hR0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
        have hRt : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
        unfold World.latencyCost
        calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.latencyAt pl r n
            ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal L := by
              gcongr with r _; unfold World.latencyAt
              cases hl : w.latency pl r n with
              | none => exact zero_le
              | some l => exact ENNReal.ofReal_le_ofReal (hlat p r n l hl).2
          _ = ENNReal.ofReal L := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, ENNReal.inv_mul_cancel hR0 hRt, one_mul]
    have htrk_n : ∀ n, w.trackingCost pl n
        ≤ ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2) :=
      fun n => by
      by_cases hR : R = 0
      · subst hR; simp [World.trackingCost]
      · have hR0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
        have hRt : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
        unfold World.trackingCost
        calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.trackingAt pl r n
            ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                (ENNReal.ofReal (2 * L ^ 2)
                  + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2)) := by
              gcongr with r _; unfold World.trackingAt
              cases hl : w.latency pl r n with
              | none => exact zero_le
              | some l =>
                  obtain ⟨hlo, hhi⟩ := hlat p r n l hl
                  rw [← ENNReal.ofReal_mul (by norm_num),
                    ← ENNReal.ofReal_add (by positivity) (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hsq : l ^ 2 ≤ L ^ 2 := by nlinarith
                  nlinarith [sq_nonneg (l + w.target n)]
          _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, ENNReal.inv_mul_cancel hR0 hRt, one_mul]
    have hsync : w.accruedFrames (w.syncCost pl) T
        ≤ ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (T + s0) := by
      unfold World.accruedFrames
      calc _ ≤ ∑' n, ENNReal.ofReal ((2 * L) ^ 2) * (if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            tsum_le_tsum fun n => by split_ifs <;> [exact mul_le_mul_left (hsync_n n) _; simp]
        _ = ENNReal.ofReal ((2 * L) ^ 2) * ∑' n, (if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            ENNReal.tsum_mul_left
        _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
    have hlatF : w.accruedFrames (w.latencyCost pl) T
        ≤ ENNReal.ofReal L * ENNReal.ofReal (T + s0) := by
      unfold World.accruedFrames
      calc _ ≤ ∑' n, ENNReal.ofReal L * (if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            tsum_le_tsum fun n => by split_ifs <;> [exact mul_le_mul_left (hlat_n n) _; simp]
        _ = ENNReal.ofReal L * ∑' n, (if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            ENNReal.tsum_mul_left
        _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
    have htrk : w.accruedFrames (w.trackingCost pl) T
        ≤ ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (T + s0)
          + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T := by
      unfold World.accruedFrames
      calc _ ≤ ∑' n, (ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal 2 * (if w.source.capture n < T then
              ENNReal.ofReal ((w.target n) ^ 2)
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
            tsum_le_tsum fun n => by
              split_ifs
              · calc w.trackingCost pl n
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                    ≤ (ENNReal.ofReal (2 * L ^ 2)
                        + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2))
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
                      mul_le_mul_left (htrk_n n) _
                  _ = _ := by rw [add_mul, mul_assoc]
              · simp
        _ = _ := by rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
    have hrough : w.accruedOutputs (w.roughnessCost pl) T
        ≤ ENNReal.ofReal (unifiedRoughCap dep u) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (unifiedRoughCap dep u)), mul_assoc]
      gcongr; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k => ?_; split_ifs
      · rw [mul_one]
        exact unifiedWorld_roughnessCost_le_const dep p hu0 hu1
          (fun r' k' x' y' hx hy _ _ => hstep p r' k' x' y' hx hy) (hnonneg p) r k
      · simp
    have hout_seg : ∀ r : Fin R, ∃ N : ℕ, ∀ k, ((w.speaker r).out k < T ↔ k < N) := fun r => by
      classical
      set K := ⌈rOut * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r))⌉₊ + 1
      set s := (Finset.range K).filter fun k => (w.speaker r).out k < T
      refine ⟨s.card, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · have hsub : Finset.range (k + 1) ⊆ s := fun j hj => by
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hjT : (w.speaker r).out j < T :=
            lt_of_le_of_lt ((w.speaker r).out_strictMono.monotone hjk) hk
          have hjK : j < K := by
            have hb := unifiedWorld_out_lt_bound dep p r hjT
            have hc := Nat.le_ceil
              (rOut * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)))
            have : (j : ℝ) < (K : ℝ) := by dsimp only [K]; push_cast; linarith
            exact_mod_cast this
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, hjT⟩
        have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
      · by_contra hge; push Not at hge
        have hsub : s ⊆ Finset.range k := fun j hj => by
          have hjT := (Finset.mem_filter.mp hj).2
          refine Finset.mem_range.mpr ?_
          by_contra hjk; push Not at hjk
          exact absurd (lt_of_le_of_lt (hge.trans ((w.speaker r).out_strictMono.monotone hjk)) hjT)
            (lt_irrefl _)
        have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
    have hmiss : w.accruedOutputs (fun r k => (missedAt (pl r) k : ℝ≥0∞)) T
        ≤ ENNReal.ofReal mCoef * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      rw [← mul_assoc, mul_comm (ENNReal.ofReal mCoef), mul_assoc]
      gcongr; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
      obtain ⟨N, hN⟩ := hout_seg r
      have hts1 : (∑' k, if (w.speaker r).out k < T then (missedAt (pl r) k : ℝ≥0∞) else 0)
          = ∑ k ∈ Finset.range N, (missedAt (pl r) k : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
          rw [ite_eq_right (fun h => hk (Finset.mem_range.mpr ((hN k).mp h)))]]
        refine Finset.sum_congr rfl fun k hk => ite_eq_left ((hN k).mpr (Finset.mem_range.mp hk))
      have hts2 : (∑' k, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) = (N : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
          rw [ite_eq_right (fun h => hk (Finset.mem_range.mpr ((hN k).mp h)))]]
        rw [Finset.sum_congr rfl fun k hk => ite_eq_left ((hN k).mpr (Finset.mem_range.mp hk))]
        simp
      rw [hts1, hts2]
      have hreal := partial_sum_missedAt_le dep p r hu1 hL_nn (hnonneg p r) (hstep p r) (hlag p r) N
      have hcast : (∑ k ∈ Finset.range N, (missedAt (pl r) k : ℝ≥0∞))
          = ENNReal.ofReal (∑ k ∈ Finset.range N, (missedAt (pl r) k : ℝ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
        refine Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_natCast _).symm
      rw [hcast]
      calc ENNReal.ofReal (∑ k ∈ Finset.range N, (missedAt (pl r) k : ℝ))
          ≤ ENNReal.ofReal (mCoef * (N : ℝ)) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal mCoef * (N : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul hmCoef_nn, ENNReal.ofReal_natCast]
    have hdisc : w.accruedOutputs (fun r k => (discontinuityAt (pl r) k : ℝ≥0∞)) T
        ≤ w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 1 := by
      by_cases hR : R = 0
      · subst hR; simp [World.accruedOutputs]
      · have hR0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
        have hRt : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
        unfold World.accruedOutputs
        have hper : ∀ r : Fin R,
            (∑' k, if (w.speaker r).out k < T then (discontinuityAt (pl r) k : ℝ≥0∞) else 0)
            ≤ (∑' k, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) + 1 := fun r => by
          obtain ⟨N, hN⟩ := hout_seg r
          have hts1 :
              (∑' k, if (w.speaker r).out k < T then (discontinuityAt (pl r) k : ℝ≥0∞) else 0)
              = ∑ k ∈ Finset.range N, (discontinuityAt (pl r) k : ℝ≥0∞) := by
            rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
              rw [ite_eq_right (fun h => hk (Finset.mem_range.mpr ((hN k).mp h)))]]
            refine Finset.sum_congr rfl fun k hk =>
              ite_eq_left ((hN k).mpr (Finset.mem_range.mp hk))
          have hts2 : (∑' k, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) = (N : ℝ≥0∞) := by
            rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
              rw [ite_eq_right (fun h => hk (Finset.mem_range.mpr ((hN k).mp h)))]]
            rw [Finset.sum_congr rfl fun k hk => ite_eq_left ((hN k).mpr (Finset.mem_range.mp hk))]
            simp
          rw [hts1, hts2]
          have hnat := sum_discontinuityAt_le_muted_succ (plays := pl r)
            (fun k x y hx hy => by
              have := abs_le.mp (hstep p r k x y hx hy); constructor <;> linarith) N
          have hle : ((Finset.range N).filter fun k => pl r k = none).card ≤ N :=
            (Finset.card_filter_le _ _).trans (by simp)
          have hnat' : ∑ k ∈ Finset.range N, discontinuityAt (pl r) k ≤ N + 1 :=
            hnat.trans (Nat.add_le_add_right hle 1)
          exact_mod_cast hnat'
        calc (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R,
              ∑' k, if (w.speaker r).out k < T then (discontinuityAt (pl r) k : ℝ≥0∞) else 0)
            ≤ (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R,
              ((∑' k, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) + 1)) := by
              gcongr with r _; exact hper r
          _ = (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R, ∑' k, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
              + (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * 1) := by
              rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hR0 hRt, one_mul]
    calc _ ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (T + s0))
          + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L * ENNReal.ofReal (T + s0))
          + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (T + s0)
              + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T)
          + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
          + (c.missed : ℝ≥0∞) * (ENNReal.ofReal mCoef
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
          + (c.discontinuities : ℝ≥0∞) * (w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 1) := by
            gcongr
      _ = M p T := by dsimp only [M, A0, A1, A2]; ring
  have hM_int : ∀ {T : Time}, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R, M p T ∂unifiedMeasure
        ≤ partialBootTransient dep c u L + partialTailCeiling dep c u L * ENNReal.ofReal T := by
    intro T hT
    have hA1_top : A1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hA2_top : A2 ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩, ENNReal.coe_ne_top⟩
    have hm01 : Measurable fun p : UnifiedSpace H R =>
        A0 T + A1 * (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T :=
      measurable_const.add (measurable_const.mul (hm_tgt T))
    calc ∫⁻ p, M p T ∂unifiedMeasure
        = A0 T + A1 * ∫⁻ p, (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T ∂unifiedMeasure
          + A2 * ∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure
          + (c.discontinuities : ℝ≥0∞) := by
            dsimp only [M]
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_left hm01, lintegral_add_left measurable_const,
              lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ hA1_top, lintegral_const_mul' _ _ hA2_top]
      _ ≤ A0 T + A1 * (ENNReal.ofReal unifiedTargetSqMoment * ENNReal.ofReal (T + s0))
          + A2 * (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1))
          + (c.discontinuities : ℝ≥0∞) := by
            gcongr
            · exact unifiedWorld_accruedFrames_target_sq_lintegral_le dep T
            · exact unifiedWorld_accruedOutputs_one_lintegral_le dep hT
      _ = partialBootTransient dep c u L + partialTailCeiling dep c u L * ENNReal.ofReal T := by
            unfold partialBootTransient partialTailCeiling
            dsimp only [A0, A1, A2, rOut, s0, mCoef]
            rw [ENNReal.ofReal_add hT hs0_nn, ENNReal.ofReal_mul hrough_nn,
              ENNReal.ofReal_mul hrough_nn, ENNReal.ofReal_mul hmCoef_nn,
              ENNReal.ofReal_mul hmCoef_nn]
            ring
  refine ⟨fun {T} hT => (lintegral_mono fun p => hM_ge p T hT).trans (hM_int hT),
    fun {lam} hlam => ?_⟩
  calc ∫⁻ p, renewalCost lam
          (fun T => (unifiedWorld dep p).accruedCost (plays p) c T) ∂unifiedMeasure
      ≤ ∫⁻ p, renewalCost lam (M p) ∂unifiedMeasure :=
        lintegral_mono fun p => renewalCost_mono fun t ht => hM_ge p t ht.le
    _ ≤ ENNReal.ofReal lam * partialBootTransient dep c u L + partialTailCeiling dep c u L :=
        lintegral_renewalCost_le_of_expected_bound hlam hM_mono
          (fun t => (hM_meas t).aemeasurable) (fun t ht => hM_int ht.le)
    _ = partialTailCeiling dep c u L + ENNReal.ofReal lam * partialBootTransient dep c u L :=
        add_comm _ _

omit [DecidableEq H] in
private theorem s0_le_unifiedHardLatencyCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) :
    Real.exp maxClockLogRate / dep.rate
      ≤ unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow := by
  unfold unifiedHardLatencyCap; dsimp only
  have h1 := depMaxLeadBlock_nonneg dep
  have h2 := unifiedCapRefLagCap_nonneg dep lookahead c u ha ermWindow
  have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
  have h3 : 0 ≤ Real.exp maxClockLogRate * ((10 + 1) * physRateBound + (10 + 1)) :=
    mul_nonneg (Real.exp_pos _).le (by nlinarith)
  have hml : (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat = 10 := rfl
  rw [hml]; linarith

private theorem deviceReset_partialWorldLike (dep : Deployment H R) (p : UnifiedSpace H R)
    (r₀ : Fin R) (t_r Δ_s δ_d : ℝ) :
    PartialWorldLike dep p (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    fun r' => by by_cases hr : r' = r₀ <;> simp [worldDeviceReset, hr],
    fun r' => by by_cases hr : r' = r₀ <;> simp [worldDeviceReset, hr],
    fun r' b => by
      by_cases hr : r' = r₀
      · subst hr; dsimp only [worldDeviceReset]; rw [ite_eq_left rfl]; dsimp only
        split_ifs <;> [exact le_rfl; exact le_max_left _ _]
      · dsimp only [worldDeviceReset]; rw [ite_eq_right hr]⟩

/-- **Bounded expected accrued cost under a single-speaker device timeline reset:** for any speaker
`r₀ : Fin R`, reset time `t_r`, suspend gap `Δ_s`, and arbitrary device-clock jump `δ_d : ℝ`,
`unifiedSolution`'s expected accrued cost over `[0, T]` stays bounded linearly in `T` by finite
constants independent of `r₀`, `t_r`, `Δ_s`, and `δ_d`. -/
theorem unifiedSolution_deviceReset_accruedCost_lintegral_le (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (r₀ : Fin R) (t_r Δ_s δ_d : ℝ) {T : Time} (hT : 0 ≤ T) :
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    ∫⁻ p : UnifiedSpace H R,
        (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d).accruedCost
          ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead) c T
        ∂unifiedMeasure
      ≤ partialBootTransient dep c u L + partialTailCeiling dep c u L * ENNReal.ofReal T := by
  dsimp only
  simp_rw [worldDeviceReset_accruedCost_eq]
  exact (partial_accrued_and_renewal_le dep c hu0 hu1
    (s0_le_unifiedHardLatencyCap dep lookahead c u ha ermWindow)
    (fun p => (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
      (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead)
    (fun p r k x hx => codedSolution_plays_nonneg _ _ _ r k hx)
    (fun p r _ _ _ hx hy => unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow
      _ lookahead r hx hy)
    (fun p r k x hx => by
      simpa only [rbJump, mul_zero, zero_mul, add_zero] using
        (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _
          (deviceReset_partialWorldLike dep p r₀ t_r Δ_s δ_d) none).1 r k x hx)
    (fun p r n l hl => by
      simpa only [rbJump, mul_zero, zero_mul, add_zero] using
        (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _
          (deviceReset_partialWorldLike dep p r₀ t_r Δ_s δ_d) none).2 r n l hl)).1 hT

/-- **Bounded Poisson renewal expected cost under a single-speaker device timeline reset:** for any
restart rate `lam > 0`, speaker `r₀`, suspend gap `Δ_s`, and arbitrary device-clock jump `δ_d`,
`deviceResetExpectedCost` stays finite and bounded by
`partialTailCeiling + lam * partialBootTransient`. -/
theorem unifiedSolution_deviceReset_restartExpectedCost_le (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (r₀ : Fin R) (t_r Δ_s δ_d : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    deviceResetExpectedCost dep lookahead c lam r₀ t_r Δ_s δ_d
        (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ≤ partialTailCeiling dep c u L + ENNReal.ofReal lam * partialBootTransient dep c u L := by
  dsimp only; unfold deviceResetExpectedCost codedRestartCost
  have hrew : ∀ p : UnifiedSpace H R,
      (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d).accruedCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead) c
      = (fun T => (unifiedWorld dep p).accruedCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead) c T) :=
    fun p => funext fun T => worldDeviceReset_accruedCost_eq _ r₀ t_r Δ_s δ_d _ c T
  simp_rw [hrew]
  exact (partial_accrued_and_renewal_le dep c hu0 hu1
    (s0_le_unifiedHardLatencyCap dep lookahead c u ha ermWindow)
    (fun p => (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
      (worldDeviceReset (unifiedWorld dep p) r₀ t_r Δ_s δ_d) lookahead)
    (fun p r k x hx => codedSolution_plays_nonneg _ _ _ r k hx)
    (fun p r _ _ _ hx hy => unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow
      _ lookahead r hx hy)
    (fun p r k x hx => by
      simpa only [rbJump, mul_zero, zero_mul, add_zero] using
        (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _
          (deviceReset_partialWorldLike dep p r₀ t_r Δ_s δ_d) none).1 r k x hx)
    (fun p r n l hl => by
      simpa only [rbJump, mul_zero, zero_mul, add_zero] using
        (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _
          (deviceReset_partialWorldLike dep p r₀ t_r Δ_s δ_d) none).2 r n l hl)).2 hlam

/-- **Bounded expected accrued cost under a single-host reboot with offline downtime:** for any
rebooted host `h₀ : H`, reboot time `t_r`, offline downtime `Δ_down`, and fresh monotonic clock
offset `δ_r : ℝ`, `unifiedSolution`'s expected accrued cost over `[0, T]` stays bounded linearly
in `T` by finite constants. -/
theorem unifiedSolution_hostReboot_accruedCost_lintegral_le (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (h₀ : H) (t_r Δ_down δ_r : ℝ) {T : Time} (hT : 0 ≤ T) :
    let L := hostRebootHardLatencyCap dep lookahead c u adaptTime ermWindow δ_r
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost
          (hostRebootPlays (unifiedSolution dep lookahead c u adaptTime ermWindow)
            (unifiedWorld dep p) lookahead h₀ t_r Δ_down δ_r) c T
        ∂unifiedMeasure
      ≤ partialBootTransient dep c u L + partialTailCeiling dep c u L * ENNReal.ofReal T := by
  dsimp only
  have hs0L : Real.exp maxClockLogRate / dep.rate
      ≤ hostRebootHardLatencyCap dep lookahead c u adaptTime ermWindow δ_r := by
    unfold hostRebootHardLatencyCap
    linarith [s0_le_unifiedHardLatencyCap dep lookahead c u ha ermWindow,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg δ_r))
        (Real.exp_pos maxClockLogRate).le]
  exact (partial_accrued_and_renewal_le dep c hu0 hu1 hs0L
    (fun p => hostRebootPlays (unifiedSolution dep lookahead c u adaptTime ermWindow)
      (unifiedWorld dep p) lookahead h₀ t_r Δ_down δ_r)
    (fun p r k x hx => codedSolution_plays_nonneg _ _ _ r k hx)
    (fun p r _ _ _ hx hy => unifiedSolution_hostReboot_adj_step dep lookahead c hu0 adaptTime
      ermWindow (unifiedWorld dep p) h₀ t_r Δ_down δ_r lookahead r hx hy)
    (fun p r k x hx => (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => le_rfl⟩
      (some (h₀, t_r, Δ_down, δ_r))).1 r k x hx)
    (fun p r n l hl => (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => le_rfl⟩
      (some (h₀, t_r, Δ_down, δ_r))).2 r n l hl)).1 hT

/-- **Bounded Poisson partial-restart renewal expected cost under a single-host reboot with
offline downtime:** for any reboot rate `lam > 0`, rebooted host `h₀ : H`, reboot time `t_r`,
offline downtime `Δ_down`, and fresh monotonic clock offset `δ_r : ℝ`, `hostRebootExpectedCost`
stays finite and bounded by `partialTailCeiling + lam * partialBootTransient`. -/
theorem unifiedSolution_hostReboot_restartExpectedCost_le (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (h₀ : H) (t_r Δ_down δ_r : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    let L := hostRebootHardLatencyCap dep lookahead c u adaptTime ermWindow δ_r
    hostRebootExpectedCost dep lookahead c lam h₀ t_r Δ_down δ_r
        (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ≤ partialTailCeiling dep c u L + ENNReal.ofReal lam * partialBootTransient dep c u L := by
  dsimp only; unfold hostRebootExpectedCost hostRebootCost
  have hs0L : Real.exp maxClockLogRate / dep.rate
      ≤ hostRebootHardLatencyCap dep lookahead c u adaptTime ermWindow δ_r := by
    unfold hostRebootHardLatencyCap
    linarith [s0_le_unifiedHardLatencyCap dep lookahead c u ha ermWindow,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg δ_r))
        (Real.exp_pos maxClockLogRate).le]
  exact (partial_accrued_and_renewal_le dep c hu0 hu1 hs0L
    (fun p => hostRebootPlays (unifiedSolution dep lookahead c u adaptTime ermWindow)
      (unifiedWorld dep p) lookahead h₀ t_r Δ_down δ_r)
    (fun p r k x hx => codedSolution_plays_nonneg _ _ _ r k hx)
    (fun p r _ _ _ hx hy => unifiedSolution_hostReboot_adj_step dep lookahead c hu0 adaptTime
      ermWindow (unifiedWorld dep p) h₀ t_r Δ_down δ_r lookahead r hx hy)
    (fun p r k x hx => (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => le_rfl⟩
      (some (h₀, t_r, Δ_down, δ_r))).1 r k x hx)
    (fun p r n l hl => (partial_played_lag_and_latency dep lookahead c u ha ermWindow p _
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => le_rfl⟩
      (some (h₀, t_r, Δ_down, δ_r))).2 r n l hl)).2 hlam

end PartialExpectedBounds

end PartialRestarts

end Unisono.Solutions.Adaptive.Unified
