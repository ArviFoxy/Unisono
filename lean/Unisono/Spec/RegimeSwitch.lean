/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Restarts
public import Unisono.Spec.Models.StreamingCodedLower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [DEPRECATED] Regime-switching renewal cost, mid-run spliced worlds, and window optimality

**DEPRECATED as a standalone spliced specification model:** Superseded by native per-entity
hyperprior-redrawing regime switching inside the single unified hierarchical Bayesian world model
`Unisono.Spec.Models.UnifiedWorld`. Reusable renewal-cost lemmas remain compiling as helpers.

Real wired and wireless deployments experience random transitions between
operating regimes (such as calm and stress episodes) without deterministic
periodic cycles: inside a stress episode, pauses and drops occur at elevated
rates with good gaps between them, while across longer horizons calm-to-stress
transitions cluster bad events in time. Under purely stationary `longRun`
expected cost, any finite warm-up vanishes as `T → ∞`, so frozen or unbounded-
window learners cannot be ranked against finite-window adaptive protocols.

This module layers non-stationary regime switching explicitly on top of
stationary `StreamingWorld`, reusing the canonical `StreamingWorld.CodedCompared`
and `StreamingWorld.CodedSolutionClass` definitions from
`Unisono.Spec.Models.StreamingCodedLower` with zero duplication:

* **Coded restart cost.** Lifts `World.accruedCost`, `Solution.restartCost`,
  `restartExpectedCost`, `alignedRestartExpectedCost`, `RestartOptimalWithin`,
  and both fast-convergence and slow-adaptation renewal bounds cleanly to
  `CodedSolution`, proving exact equality under `Solution.toCoded`.
* **Piecewise-stationary Poisson-switching regime model.** A `RegimeSpec m K`
  carries an explicit switch-rate bound `switchRate ≥ 0` and pairs `K`
  `StreamingWorld.Member m` regimes with stationary occupancy weights
  `occupancy` summing to `1` and Poisson exit rates `0 < exitRate k ≤
  switchRate`. It defines:
  - `regimeExpectedCost`: the occupancy-weighted renewal-reward cost across
    `Exp(exitRate k)` sojourns in all `K` regimes;
  - `twoPhaseSwitchCost`: explicit mid-stream calm-to-stress switch at an
    independent `τ₁ ~ Exp(lam₁)` followed by an independent `τ₂ ~ Exp(lam₂)`
    stress sojourn (`lam₁, lam₂ ≤ switchRate`), evaluated on
    `accruedCost (τ₁ + τ₂) - accruedCost τ₁` divided by `E[τ₂]`;
  - `RegimeOptimalWithin`: optimality over `StreamingWorld.CodedCompared`
    parameterized explicitly by `RegimeSpec m K` (and its `switchRate`).
* **Window-ranking separation theorems** (parametric in `c : Weights`):
  - `frozen_fails_regime_switch`, `frozen_fails_twoPhaseSwitch`, and
    `unbounded_adaptation_fails_regime_switch`: any solution frozen at a calm
    buffer level (or with adaptation time `T_adapt → ∞`) suffers an irreducible
    `Ω(1)` stress-regime excess cost that does not vanish as `lam → 0⁺`.
  - `finiteWindow_regime_tradeoff` and `optimalWindow_scales_with_switchRate`:
    a finite sliding window `W > 0` with sampling excess `A / √W` and switch
    transient `lam * B * W` is uniquely and strictly minimized by the
    closed-form optimal window `W*(lam) = (A / (2 * lam * B)) ^ (2 / 3)`,
    achieving excess `(3 / 2 ^ (2 / 3)) * A ^ (2 / 3) * (B * lam) ^ (1 / 3) =
    O(switchRate ^ (1 / 3))`, while both tiny (`W ≪ W*`) and huge
    (`W ≫ W*`) windows pay strictly higher excess.
  - `regimeSwitchRate_calibrates_window`: the single parameter `switchRate`
    calibrates `W*` uniformly across quiet and volatile deployments with exact
    `(λ₂ / λ₁) ^ (2 / 3)` window scaling and no deployment-type branching.
* **Genuine mid-run spliced regime switching on a single non-stationary world:**
  - `spliceNetworkAt`, `spliceWorldAt`, and `splicedNetworkWorld`: constructs
    ONE non-stationary world keeping all devices, clocks, hosts, and targets
    continuous from `w₁` while switching the network from `w₁.network` (sent at
    `t < T_sw`) to `net₂` (sent at `t ≥ T_sw`).
  - `plays_spliceWorldAt_eq_before`: exact causality before the switch for any
    `Solution` or `CodedSolution`.
  - `frozenLevel_postSwitch_stall_ge`, `cumulative_postSwitch_cost_le`, and
    `forgettingEpoch_postSwitch_cost_le`: honest post-switch separation on the
    product probability space `P₁.prod P₂` of an independent pre-switch draw
    `(f₁, P₁)` and post-switch draw `(f₂, P₂)`, using expectation-based and
    asymptotic post-switch hypotheses (zero vacuous pathwise uniform linear
    bounds) valid on unbounded-outage `StreamingWorld` runs. A causal solution
    whose post-switch buffer stays at most `L_calm` suffers `f₂`'s outage and
    link-pause stall floor on `[T_sw, ∞)`, while any solution (even cumulative)
    with finite pre-switch cost and post-switch asymptotic expected rate `≤ C₂`
    attains `expectedCost ≤ ENNReal.ofReal C₂`, and a forgetting-epoch solution
    additionally controls aligned Poisson-restart cost by
    `ENNReal.ofReal (C₂ + lam * W * C_trans)`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.RegimeSwitch

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec
open Unisono.Spec.CodedTransport

variable {H : Type} {R : ℕ} {Msg : Type}

/-! ## 1. Coded restart cost -/

/-- The class of all coded solutions. -/
def allCodedSolutions : StreamingWorld.CodedSolutionClass H R := fun _ _ => True

section CodedRestarts

variable [DecidableEq H]

/-- Accrued weighted cost of a coded solution `σ` in world `w` up to true
time `T`. -/
def _root_.Unisono.Spec.CodedTransport.CodedSolution.accruedCost
    (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (c : Weights) (T : Time) : ℝ≥0∞ :=
  w.accruedCost (σ.plays w lookahead) c T

theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.accruedCost_monotone
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+) (c : Weights) :
    Monotone (σ.accruedCost w lookahead c) :=
  w.accruedCost_monotone (σ.plays w lookahead) c

theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.accruedCost_measurable
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+) (c : Weights) :
    Measurable (σ.accruedCost w lookahead c) :=
  w.accruedCost_measurable (σ.plays w lookahead) c

/-- Renewal / Poisson-restart cost of a coded solution `σ` in a single world
`w` under restart rate `lam > 0`. -/
def _root_.Unisono.Spec.CodedTransport.CodedSolution.restartCost
    (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (c : Weights) (lam : ℝ) : ℝ≥0∞ :=
  renewalCost lam (σ.accruedCost w lookahead c)

/-- Renewal / Poisson-restart expected cost of a coded solution `σ` in a
random world `(P, world)` under restart rate `lam > 0`. -/
def _root_.Unisono.Spec.CodedTransport.CodedSolution.restartExpectedCost
    (lam : ℝ) (_hlam : 0 < lam)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R)
    (σ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) : ℝ≥0∞ :=
  ∫⁻ ω, σ.restartCost (world ω) lookahead c lam ∂P

/-- Aligned Poisson-restart expected cost of a coded solution `σ` in a random
world `(P, world)` for sessions measured from `tStart ω`. -/
def _root_.Unisono.Spec.CodedTransport.CodedSolution.alignedRestartExpectedCost
    (lam : ℝ) (_hlam : 0 < lam)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R)
    (tStart : Ω → Time) (σ : CodedSolution H R Msg) (lookahead : ℕ+)
    (c : Weights) : ℝ≥0∞ :=
  alignedRenewalCost lam P world (fun ω => σ.plays (world ω) lookahead) tStart c

/-- Restart-aware optimality within margin `ε` over a class of coded
solutions at restart rate `lam > 0`. -/
def CodedRestartOptimalWithin {ι : Type} (lam : ℝ) (hlam : 0 < lam)
    (laws : ι → RandomWorlds H R) (allowed : ι → StreamingWorld.CodedSolutionClass H R)
    (lookahead : ℕ+) (c : Weights) (ε : ι → ℝ≥0∞)
    (σ : CodedSolution H R Msg) : Prop :=
  (∀ f, ε f ≠ ⊤ → allowed f Msg σ) ∧
    ∀ (f : ι) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (world : Ω → World H R),
      laws f Ω P world → ∀ (Msg' : Type) (τ : CodedSolution H R Msg'),
        allowed f Msg' τ →
        σ.restartExpectedCost lam hlam P world lookahead c
          ≤ τ.restartExpectedCost lam hlam P world lookahead c + ε f

theorem CodedRestartOptimalWithin.restartExpectedCost_eq {ι : Type}
    {lam : ℝ} {hlam : 0 < lam} {laws : ι → RandomWorlds H R}
    {allowed : ι → StreamingWorld.CodedSolutionClass H R} {lookahead : ℕ+} {c : Weights}
    {σ : CodedSolution H R Msg} {Msg' : Type} {τ : CodedSolution H R Msg'}
    (hσ : CodedRestartOptimalWithin lam hlam laws allowed lookahead c 0 σ)
    (hτ : CodedRestartOptimalWithin lam hlam laws allowed lookahead c 0 τ)
    {f : ι} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {world : Ω → World H R} (h : laws f Ω P world) :
    σ.restartExpectedCost lam hlam P world lookahead c
      = τ.restartExpectedCost lam hlam P world lookahead c := by
  refine le_antisymm ?_ ?_
  · simpa using hσ.2 f Ω P world h Msg' τ (hτ.1 f (by simp))
  · simpa using hτ.2 f Ω P world h Msg σ (hσ.1 f (by simp))

/-- `σ.toCoded` accrues the exact same cost as `σ` up to every horizon `T`. -/
theorem toCoded_accruedCost_eq (σ : Solution H R Msg) (w : World H R)
    (lookahead : ℕ+) (c : Weights) (T : Time) :
    σ.toCoded.accruedCost w lookahead c T = σ.accruedCost w lookahead c T := by
  simp only [CodedSolution.accruedCost, Solution.accruedCost, toCoded_plays_eq]

/-- `σ.toCoded` has the exact same per-world restart cost as `σ`. -/
theorem toCoded_restartCost_eq (σ : Solution H R Msg) (w : World H R)
    (lookahead : ℕ+) (c : Weights) (lam : ℝ) :
    σ.toCoded.restartCost w lookahead c lam = σ.restartCost w lookahead c lam := by
  simp only [CodedSolution.restartCost, Solution.restartCost]
  congr 1
  funext T
  exact toCoded_accruedCost_eq σ w lookahead c T

/-- `σ.toCoded` has the exact same restart expected cost as `σ` in every
random world. -/
theorem toCoded_restartExpectedCost_eq {Ω : Type} [MeasurableSpace Ω]
    (lam : ℝ) (hlam : 0 < lam) (P : Measure Ω) (world : Ω → World H R)
    (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights) :
    σ.toCoded.restartExpectedCost lam hlam P world lookahead c
      = restartExpectedCost lam hlam P world σ lookahead c := by
  simp only [CodedSolution.restartExpectedCost, restartExpectedCost,
    toCoded_restartCost_eq]

/-- `σ.toCoded` has the exact same aligned restart expected cost as `σ` in every
random world. -/
theorem toCoded_alignedRestartExpectedCost_eq {Ω : Type} [MeasurableSpace Ω]
    (lam : ℝ) (hlam : 0 < lam) (P : Measure Ω) (world : Ω → World H R)
    (tStart : Ω → Time) (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights) :
    σ.toCoded.alignedRestartExpectedCost lam hlam P world tStart lookahead c
      = alignedRestartExpectedCost lam hlam P world tStart σ lookahead c := by
  simp only [CodedSolution.alignedRestartExpectedCost, alignedRestartExpectedCost,
    toCoded_plays_eq]

/-- Pathwise fast-convergence upper bound for coded solutions under Poisson
restarts. For unbounded-outage `StreamingWorld` runs where no path satisfies a
uniform linear bound for all `t > 0`, use the expectation-based versions
`restartExpectedCost_le_of_expected_bound`,
`restartExpectedCost_le_of_expected_convergence`, and
`alignedRestartExpectedCost_le_of_expected_bound` below. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.restartExpectedCost_le_of_fast_convergence
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {lam C_inf T_conv M_init : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    (hconv : ∀ᵐ ω ∂P, ∀ t > 0,
      σ.accruedCost (world ω) lookahead c t
        ≤ ENNReal.ofReal (C_inf * t + T_conv * M_init)) :
    σ.restartExpectedCost lam hlam P world lookahead c
      ≤ ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
  unfold CodedSolution.restartExpectedCost CodedSolution.restartCost
  calc ∫⁻ ω, renewalCost lam (σ.accruedCost (world ω) lookahead c) ∂P
      ≤ ∫⁻ _, ENNReal.ofReal (C_inf + lam * T_conv * M_init) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hconv] with ω hω
        exact renewalCost_le_of_transient_bound hlam hC hT hM hω
    _ = ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Piecewise fast-convergence upper bound for coded solutions. -/
theorem
    _root_.Unisono.Spec.CodedTransport.CodedSolution.restartExpectedCost_le_of_piecewise_convergence
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {lam C_inf T_conv M_init : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    (hconv : ∀ᵐ ω ∂P, ∀ t > 0,
      σ.accruedCost (world ω) lookahead c t
        ≤ ENNReal.ofReal (C_inf * t + M_init * min t T_conv)) :
    σ.restartExpectedCost lam hlam P world lookahead c
      ≤ ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
  refine σ.restartExpectedCost_le_of_fast_convergence hlam hC hT hM ?_
  filter_upwards [hconv] with ω hω t ht
  refine le_trans (hω t ht) (ENNReal.ofReal_le_ofReal ?_)
  have hmin : min t T_conv ≤ T_conv := min_le_right t T_conv
  nlinarith

/-- As `lam → 0⁺`, a fast-converging coded solution's restart expected cost
has limit superior at most `C_inf`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.limsup_restartExpectedCost_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {C_inf T_conv M_init : ℝ}
    (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    (hconv : ∀ᵐ ω ∂P, ∀ t > 0,
      σ.accruedCost (world ω) lookahead c t
        ≤ ENNReal.ofReal (C_inf * t + T_conv * M_init)) :
    Filter.limsup
      (fun lam : ℝ =>
        if h : 0 < lam then σ.restartExpectedCost lam h P world lookahead c else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      ≤ ENNReal.ofReal C_inf := by
  have hbound : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (if h : 0 < lam then σ.restartExpectedCost lam h P world lookahead c else 0)
        ≤ ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    simp only [Set.mem_Ioi.mp hlam, dite_eq_left]
    exact σ.restartExpectedCost_le_of_fast_convergence hlam hC hT hM hconv
  have htend : Tendsto (fun lam : ℝ => ENNReal.ofReal (C_inf + lam * T_conv * M_init))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal C_inf)) := by
    have hcont : Continuous fun lam : ℝ =>
        ENNReal.ofReal (C_inf + lam * T_conv * M_init) :=
      ENNReal.continuous_ofReal.comp
        (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const))
    have h0 := hcont.tendsto 0
    simp only [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  calc Filter.limsup
        (fun lam : ℝ =>
          if h : 0 < lam then σ.restartExpectedCost lam h P world lookahead c else 0)
        (nhdsWithin 0 (Set.Ioi 0))
      ≤ Filter.limsup (fun lam : ℝ => ENNReal.ofReal (C_inf + lam * T_conv * M_init))
          (nhdsWithin 0 (Set.Ioi 0)) := Filter.limsup_le_limsup hbound
    _ = ENNReal.ofReal C_inf := htend.limsup_eq

/-- **Expectation-based upper bound for coded solutions under Poisson restarts**
(requiring no deterministic per-path bound, so it applies directly to
unbounded-outage `StreamingWorld` runs): if the expected accrued cost over
`[0, t)` is at most `B_boot + C_inf * t` for every `t > 0`, then
`σ.restartExpectedCost lam hlam P world lookahead c ≤ lam * B_boot + C_inf`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.restartExpectedCost_le_of_expected_bound
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {lam : ℝ} (hlam : 0 < lam)
    (hmeas : ∀ t, AEMeasurable (fun ω => σ.accruedCost (world ω) lookahead c t) P)
    {B_boot C_inf : ℝ≥0∞}
    (hbound : ∀ t > 0, ∫⁻ ω, σ.accruedCost (world ω) lookahead c t ∂P
      ≤ B_boot + C_inf * ENNReal.ofReal t) :
    σ.restartExpectedCost lam hlam P world lookahead c
      ≤ ENNReal.ofReal lam * B_boot + C_inf :=
  lintegral_renewalCost_le_of_expected_bound hlam
    (fun ω => σ.accruedCost_monotone (world ω) lookahead c) hmeas hbound

/-- **Expectation-based fast-convergence upper bound for coded solutions under
Poisson restarts** (real-parameter analog of
`restartExpectedCost_le_of_fast_convergence`, valid on unbounded-outage runs):
if `∫⁻ ω, σ.accruedCost (world ω) lookahead c t ∂P ≤ ofReal (C_inf * t + T_conv * M_init)`
for every `t > 0`, then `σ.restartExpectedCost ≤ ofReal (C_inf + lam * T_conv * M_init)`. -/
theorem
    _root_.Unisono.Spec.CodedTransport.CodedSolution.restartExpectedCost_le_of_expected_convergence
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {lam C_inf T_conv M_init : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    (hmeas : ∀ t, AEMeasurable (fun ω => σ.accruedCost (world ω) lookahead c t) P)
    (hconv : ∀ t > 0, ∫⁻ ω, σ.accruedCost (world ω) lookahead c t ∂P
      ≤ ENNReal.ofReal (C_inf * t + T_conv * M_init)) :
    σ.restartExpectedCost lam hlam P world lookahead c
      ≤ ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
  have h1 := σ.restartExpectedCost_le_of_expected_bound hlam hmeas
    (B_boot := ENNReal.ofReal (T_conv * M_init)) (C_inf := ENNReal.ofReal C_inf) fun t ht => by
      refine (hconv t ht).trans_eq ?_
      rw [add_comm, ENNReal.ofReal_add (mul_nonneg hT hM) (mul_nonneg hC ht.le),
        ENNReal.ofReal_mul hC]
  refine h1.trans_eq ?_
  rw [← ENNReal.ofReal_mul hlam.le, add_comm,
    ← ENNReal.ofReal_add hC (mul_nonneg hlam.le (mul_nonneg hT hM))]
  congr 1; ring

/-- As `lam → 0⁺`, a coded solution with an expectation-based fast-convergence
bound has restart expected cost `limsup` at most `C_inf`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.limsup_restartExpectedCost_le_of_expected
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {C_inf T_conv M_init : ℝ}
    (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    (hmeas : ∀ t, AEMeasurable (fun ω => σ.accruedCost (world ω) lookahead c t) P)
    (hconv : ∀ t > 0, ∫⁻ ω, σ.accruedCost (world ω) lookahead c t ∂P
      ≤ ENNReal.ofReal (C_inf * t + T_conv * M_init)) :
    Filter.limsup
      (fun lam : ℝ =>
        if h : 0 < lam then σ.restartExpectedCost lam h P world lookahead c else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      ≤ ENNReal.ofReal C_inf := by
  have hbound : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (if h : 0 < lam then σ.restartExpectedCost lam h P world lookahead c else 0)
        ≤ ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    simp only [Set.mem_Ioi.mp hlam, dite_eq_left]
    exact σ.restartExpectedCost_le_of_expected_convergence hlam hC hT hM hmeas hconv
  have htend : Tendsto (fun lam : ℝ => ENNReal.ofReal (C_inf + lam * T_conv * M_init))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal C_inf)) := by
    have hcont : Continuous fun lam : ℝ =>
        ENNReal.ofReal (C_inf + lam * T_conv * M_init) :=
      ENNReal.continuous_ofReal.comp
        (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const))
    have h0 := hcont.tendsto 0
    simp only [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  calc Filter.limsup
        (fun lam : ℝ =>
          if h : 0 < lam then σ.restartExpectedCost lam h P world lookahead c else 0)
        (nhdsWithin 0 (Set.Ioi 0))
      ≤ Filter.limsup (fun lam : ℝ => ENNReal.ofReal (C_inf + lam * T_conv * M_init))
          (nhdsWithin 0 (Set.Ioi 0)) := Filter.limsup_le_limsup hbound
    _ = ENNReal.ofReal C_inf := htend.limsup_eq

/-- **Expectation-based aligned Poisson-restart upper bound for coded solutions**
(coded analog of `Restarts.alignedRestartExpectedCost_le_of_expected_bound`). -/
theorem
    _root_.Unisono.Spec.CodedTransport.CodedSolution.alignedRestartExpectedCost_le_of_expected_bound
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {world : Ω → World H R} {tStart : Ω → Time} {σ : CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {lam : ℝ} (hlam : 0 < lam)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    {B_boot C_ss : ℝ≥0∞}
    (hbound : ∀ t > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ B_boot + C_ss * ENNReal.ofReal t) :
    σ.alignedRestartExpectedCost lam hlam P world tStart lookahead c
      ≤ ENNReal.ofReal lam * B_boot + C_ss :=
  alignedRenewalCost_le_of_expected_transient hlam hmeas hbound

/-- **Two-phase expectation-based aligned Poisson-restart upper bound for coded
solutions** (coded analog of
`Restarts.alignedRestartExpectedCost_le_of_expected_phases`): yields both the
sharp exponential transient `R_boot (1 - exp (-lam * T_boot)) + C_ss exp (-lam * T_boot)`
and its linear form `C_ss + lam * R_boot * T_boot`. -/
theorem
  _root_.Unisono.Spec.CodedTransport.CodedSolution.alignedRestartExpectedCost_le_of_expected_phases
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {world : Ω → World H R} {tStart : Ω → Time} {σ : CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {lam T_boot : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T_boot)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    {R_boot C_ss : ℝ≥0∞}
    (hboot : ∀ t, 0 < t → t ≤ T_boot →
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ R_boot * ENNReal.ofReal t)
    (hss : ∀ s > 0, ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c
      (tStart ω + T_boot) s ∂P ≤ C_ss * ENNReal.ofReal s) :
    σ.alignedRestartExpectedCost lam hlam P world tStart lookahead c
        ≤ R_boot * ENNReal.ofReal (1 - Real.exp (-lam * T_boot))
          + C_ss * ENNReal.ofReal (Real.exp (-lam * T_boot))
      ∧ σ.alignedRestartExpectedCost lam hlam P world tStart lookahead c
        ≤ C_ss + ENNReal.ofReal lam * R_boot * ENNReal.ofReal T_boot := by
  have h : σ.alignedRestartExpectedCost lam hlam P world tStart lookahead c
      ≤ R_boot * ENNReal.ofReal (1 - Real.exp (-lam * T_boot))
        + C_ss * ENNReal.ofReal (Real.exp (-lam * T_boot)) :=
    alignedRenewalCost_le_of_expected_phases hlam hT hmeas hboot hss
  exact ⟨h, h.trans (renewal_phases_le_add_transient hlam hT R_boot C_ss)⟩

/-- Slow-adaptation impossibility (horizon form) for coded solutions. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.restartExpectedCost_ge_of_slow_adaptation
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {lam C_inf α T Δ : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hα : 0 ≤ α) (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    (hfloor : ∀ᵐ ω ∂P, ∀ t > 0,
      ENNReal.ofReal (C_inf * t) ≤ σ.accruedCost (world ω) lookahead c t)
    (hexcess : ∀ᵐ ω ∂P, ∀ t ≥ T, 0 < t →
      ENNReal.ofReal (C_inf * t + α * T * Δ)
        ≤ σ.accruedCost (world ω) lookahead c t) :
    ENNReal.ofReal (C_inf + lam * α * T * Δ * Real.exp (-lam * T))
      ≤ σ.restartExpectedCost lam hlam P world lookahead c := by
  unfold CodedSolution.restartExpectedCost CodedSolution.restartCost
  calc ENNReal.ofReal (C_inf + lam * α * T * Δ * Real.exp (-lam * T))
      = ∫⁻ _, ENNReal.ofReal (C_inf + lam * α * T * Δ * Real.exp (-lam * T)) ∂P := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, renewalCost lam (σ.accruedCost (world ω) lookahead c) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hfloor, hexcess] with ω hωf hωe
        exact renewalCost_ge_of_horizon_excess hlam hC hα hT hΔ hωf hωe

/-- Slow-adaptation impossibility (suboptimal-fraction form) for coded
solutions. -/
theorem
    _root_.Unisono.Spec.CodedTransport.CodedSolution.restartExpectedCost_ge_of_suboptimal_fraction
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {lam C_inf α T Δ : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hα : 0 ≤ α) (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    (hsubopt : ∀ᵐ ω ∂P, ∀ t > 0,
      ENNReal.ofReal (C_inf * t + α * Δ * min t T)
        ≤ σ.accruedCost (world ω) lookahead c t) :
    ENNReal.ofReal (C_inf + lam * α * T * Δ / (1 + lam * T))
      ≤ σ.restartExpectedCost lam hlam P world lookahead c := by
  have hexp_bound :
      ENNReal.ofReal (C_inf + α * Δ * (1 - Real.exp (-lam * T)))
        ≤ σ.restartExpectedCost lam hlam P world lookahead c := by
    unfold CodedSolution.restartExpectedCost CodedSolution.restartCost
    calc ENNReal.ofReal (C_inf + α * Δ * (1 - Real.exp (-lam * T)))
        = ∫⁻ _, ENNReal.ofReal (C_inf + α * Δ * (1 - Real.exp (-lam * T))) ∂P := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, renewalCost lam (σ.accruedCost (world ω) lookahead c) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsubopt] with ω hω
          exact renewalCost_ge_of_suboptimal_fraction hlam hC hα hT hΔ hω
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hexp_bound
  have h1 : lam * T / (1 + lam * T) ≤ 1 - Real.exp (-lam * T) := by
    simpa [neg_mul] using div_one_add_le_one_sub_exp_neg (mul_nonneg hlam.le hT)
  have hmul : α * Δ * (lam * T / (1 + lam * T))
      ≤ α * Δ * (1 - Real.exp (-lam * T)) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hα hΔ)
  have heq : α * Δ * (lam * T / (1 + lam * T)) = lam * α * T * Δ / (1 + lam * T) := by
    ring
  linarith

/-- Linear-rate renewal lower bound: if `accrued t ≥ r * t` for all `t > 0`,
then `renewalCost lam accrued ≥ r` for every `lam > 0`. -/
theorem renewalCost_ge_of_linear_floor {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r)
    {accrued : Time → ℝ≥0∞}
    (hfloor : ∀ t > 0, ENNReal.ofReal (r * t) ≤ accrued t) :
    ENNReal.ofReal r ≤ renewalCost lam accrued := by
  have h := renewalCost_ge_of_suboptimal_fraction hlam hr le_rfl le_rfl le_rfl
    (accrued := accrued) (fun t ht => by simpa using hfloor t ht)
  simpa using h

/-- Linear-rate restart expected cost lower bound for coded solutions. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.restartExpectedCost_ge_of_linear_floor
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r)
    (hfloor : ∀ᵐ ω ∂P, ∀ t > 0,
      ENNReal.ofReal (r * t) ≤ σ.accruedCost (world ω) lookahead c t) :
    ENNReal.ofReal r ≤ σ.restartExpectedCost lam hlam P world lookahead c := by
  unfold CodedSolution.restartExpectedCost CodedSolution.restartCost
  calc ENNReal.ofReal r
      = ∫⁻ _, ENNReal.ofReal r ∂P := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, renewalCost lam (σ.accruedCost (world ω) lookahead c) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hfloor] with ω hω
        exact renewalCost_ge_of_linear_floor hlam hr hω

end CodedRestarts

/-! ## 2. Coded compared class bridge (reusing `StreamingWorld.CodedCompared`) -/

section CodedComparedBridge

variable [DecidableEq H]

/-- An uncoded solution belongs to `StreamingWorld.Compared` iff its coded
embedding belongs to `StreamingWorld.CodedCompared`. -/
theorem toCoded_codedCompared_iff {m : StreamingWorld.Told H R}
    {f : StreamingWorld.Member m} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {τ : Solution H R Msg} :
    StreamingWorld.CodedCompared m f lookahead c u Msg τ.toCoded
      ↔ StreamingWorld.Compared m f lookahead c u Msg τ :=
  ⟨StreamingWorld.CodedCompared.ofToCoded, StreamingWorld.Compared.toCoded⟩

/-- Any coded solution that is `CodedRestartOptimalWithin` over
`StreamingWorld.CodedCompared` automatically dominates every uncoded solution
in `StreamingWorld.Compared`. -/
theorem CodedRestartOptimalWithin.le_uncoded {m : StreamingWorld.Told H R}
    {lam : ℝ} {hlam : 0 < lam} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {ε : StreamingWorld.Member m → ℝ≥0∞} {σ : CodedSolution H R Msg}
    (hopt : CodedRestartOptimalWithin lam hlam (StreamingWorld.laws m)
      (fun f => StreamingWorld.CodedCompared m f lookahead c u) lookahead c ε σ)
    {f : StreamingWorld.Member m} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {world : Ω → World H R}
    (hH : StreamingWorld.Holds m f P world)
    {Msg' : Type} (τ : Solution H R Msg')
    (hτ : StreamingWorld.Compared m f lookahead c u Msg' τ) :
    σ.restartExpectedCost lam hlam P world lookahead c
      ≤ restartExpectedCost lam hlam P world τ lookahead c + ε f := by
  have h1 := hopt.2 f Ω P world hH Msg' τ.toCoded hτ.toCoded
  rwa [toCoded_restartExpectedCost_eq] at h1

end CodedComparedBridge

/-! ## 3. Piecewise-stationary Poisson-switching regime model -/

/-- A `K`-regime Markov/renewal switching specification governed by an explicit
regime-switch rate bound `switchRate ≥ 0`. Each regime `k : Fin K` has its
own `StreamingWorld.Member m` (so stress episodes carry elevated pause/outage/
loss/jitter rates while preserving good gaps inside each episode and avoiding
deterministic periodic cycles), stationary occupancy `occupancy k`, and Poisson
exit rate `0 < exitRate k ≤ switchRate`. -/
structure RegimeSpec (m : StreamingWorld.Told H R) (K : ℕ) where
  /-- Upper bound on the Poisson regime-switch / exit rates (in `s⁻¹`). -/
  switchRate : ℝ
  switchRate_nonneg : 0 ≤ switchRate
  /-- The `StreamingWorld` member active during regime `k`. -/
  regime : Fin K → StreamingWorld.Member m
  /-- Stationary occupancy weight of regime `k`. -/
  occupancy : Fin K → ℝ
  occupancy_nonneg : ∀ k, 0 ≤ occupancy k
  occupancy_sum : ∑ k, occupancy k = 1
  /-- Poisson exit / switching rate out of regime `k`, bounded by
  `switchRate`. -/
  exitRate : Fin K → ℝ
  exitRate_pos : ∀ k, 0 < exitRate k
  exitRate_le : ∀ k, exitRate k ≤ switchRate

namespace RegimeSpec

theorem switchRate_pos {m : StreamingWorld.Told H R} {K : ℕ}
    (spec : RegimeSpec m K) (hK : 0 < K) : 0 < spec.switchRate :=
  lt_of_lt_of_le (spec.exitRate_pos ⟨0, hK⟩) (spec.exitRate_le ⟨0, hK⟩)

theorem occupancy_le_one {m : StreamingWorld.Told H R} {K : ℕ}
    (spec : RegimeSpec m K) (k : Fin K) : spec.occupancy k ≤ 1 := by
  have hle : spec.occupancy k ≤ ∑ j : Fin K, spec.occupancy j :=
    Finset.single_le_sum (f := spec.occupancy) (fun j _ => spec.occupancy_nonneg j)
      (Finset.mem_univ k)
  linarith [spec.occupancy_sum]

/-- Canonical two-regime continuous-time Markov chain (`0 = calm`, `1 = stress`)
with switching rates `lamCS` (`calm → stress`) and `lamSC` (`stress → calm`),
both bounded by `switchRate`, and exact stationary occupancies
`lamSC / (lamCS + lamSC)` and `lamCS / (lamCS + lamSC)`. -/
def twoRegime {m : StreamingWorld.Told H R}
    (calm stress : StreamingWorld.Member m) (switchRate lamCS lamSC : ℝ)
    (hCS0 : 0 < lamCS) (hCS : lamCS ≤ switchRate)
    (hSC0 : 0 < lamSC) (hSC : lamSC ≤ switchRate) :
    RegimeSpec m 2 where
  switchRate := switchRate
  switchRate_nonneg := le_trans hCS0.le hCS
  regime := ![calm, stress]
  occupancy := ![lamSC / (lamCS + lamSC), lamCS / (lamCS + lamSC)]
  occupancy_nonneg := fun k => by
    fin_cases k
    · exact div_nonneg hSC0.le (add_pos hCS0 hSC0).le
    · exact div_nonneg hCS0.le (add_pos hCS0 hSC0).le
  occupancy_sum := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hpos : lamCS + lamSC ≠ 0 := (add_pos hCS0 hSC0).ne'
    field_simp [hpos]
    ring
  exitRate := ![lamCS, lamSC]
  exitRate_pos := fun k => by fin_cases k <;> assumption
  exitRate_le := fun k => by fin_cases k <;> assumption

theorem twoRegime_stress_occupancy_pos {m : StreamingWorld.Told H R}
    {calm stress : StreamingWorld.Member m} {switchRate lamCS lamSC : ℝ}
    (hCS0 : 0 < lamCS) (hCS : lamCS ≤ switchRate)
    (hSC0 : 0 < lamSC) (hSC : lamSC ≤ switchRate) :
    0 < (twoRegime calm stress switchRate lamCS lamSC hCS0 hCS hSC0 hSC).occupancy 1 := by
  simp only [twoRegime, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact div_pos hCS0 (add_pos hCS0 hSC0)

end RegimeSpec

/-- A bundled stochastic realization of all `K` regimes in a `RegimeSpec`. -/
structure RegimeProcess {m : StreamingWorld.Told H R} {K : ℕ}
    (spec : RegimeSpec m K) where
  Ω : Fin K → Type
  instMeas : ∀ k, MeasurableSpace (Ω k)
  P : ∀ k, Measure (Ω k)
  world : ∀ k, Ω k → World H R
  holds : ∀ k, StreamingWorld.Holds m (spec.regime k) (P k) (world k)

section RegimeCost

variable [DecidableEq H]

/-- **Regime-switching renewal expected cost** of a coded solution `σ` across
the `K` regimes of `spec`, weighting each regime's `Exp(exitRate k)` renewal
cost by its stationary occupancy `occupancy k`. -/
def regimeExpectedCost {m : StreamingWorld.Told H R} {K : ℕ}
    (spec : RegimeSpec m K) {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (world : ∀ k, Ω k → World H R)
    (σ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) : ℝ≥0∞ :=
  ∑ k : Fin K, ENNReal.ofReal (spec.occupancy k) *
    σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
      (P k) (world k) lookahead c

/-- Exact agreement of `regimeExpectedCost` under the uncoded embedding
`Solution.toCoded`. -/
theorem regimeExpectedCost_toCoded {m : StreamingWorld.Told H R} {K : ℕ}
    (spec : RegimeSpec m K) {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (world : ∀ k, Ω k → World H R)
    (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights) :
    regimeExpectedCost spec P world σ.toCoded lookahead c
      = ∑ k : Fin K, ENNReal.ofReal (spec.occupancy k) *
          restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
            (P k) (world k) σ lookahead c := by
  unfold regimeExpectedCost
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toCoded_restartExpectedCost_eq]

/-- A single regime `k₀` lower-bounds `regimeExpectedCost` by its occupancy
times its renewal cost. -/
theorem regimeExpectedCost_ge_single {m : StreamingWorld.Told H R} {K : ℕ}
    (spec : RegimeSpec m K) {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (world : ∀ k, Ω k → World H R)
    (σ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) (k₀ : Fin K) :
    ENNReal.ofReal (spec.occupancy k₀) *
        σ.restartExpectedCost (spec.exitRate k₀) (spec.exitRate_pos k₀)
          (P k₀) (world k₀) lookahead c
      ≤ regimeExpectedCost spec P world σ lookahead c := by
  unfold regimeExpectedCost
  exact Finset.single_le_sum
    (f := fun k : Fin K => ENNReal.ofReal (spec.occupancy k) *
      σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
        (P k) (world k) lookahead c)
    (fun _ _ => zero_le) (Finset.mem_univ k₀)

/-- Fast-convergence upper bound for `regimeExpectedCost`, bounded uniformly by
`spec.switchRate`. -/
theorem regimeExpectedCost_le_of_fast_convergence
    {m : StreamingWorld.Told H R} {K : ℕ} (spec : RegimeSpec m K)
    {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {world : ∀ k, Ω k → World H R} {σ : CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {C_inf T_conv M_init : Fin K → ℝ}
    (hC : ∀ k, 0 ≤ C_inf k) (hT : ∀ k, 0 ≤ T_conv k) (hM : ∀ k, 0 ≤ M_init k)
    (hconv : ∀ k, ∀ᵐ ω ∂(P k), ∀ t > 0,
      σ.accruedCost (world k ω) lookahead c t
        ≤ ENNReal.ofReal (C_inf k * t + T_conv k * M_init k)) :
    regimeExpectedCost spec P world σ lookahead c
      ≤ ENNReal.ofReal (∑ k : Fin K, spec.occupancy k *
          (C_inf k + spec.switchRate * T_conv k * M_init k)) := by
  unfold regimeExpectedCost
  have hterm : ∀ k : Fin K,
      ENNReal.ofReal (spec.occupancy k) *
          σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
            (P k) (world k) lookahead c
        ≤ ENNReal.ofReal (spec.occupancy k *
            (C_inf k + spec.switchRate * T_conv k * M_init k)) := by
    intro k
    have h1 := σ.restartExpectedCost_le_of_fast_convergence
      (spec.exitRate_pos k) (hC k) (hT k) (hM k) (hconv k)
    have h2 : C_inf k + spec.exitRate k * T_conv k * M_init k
        ≤ C_inf k + spec.switchRate * T_conv k * M_init k := by
      have hTM : 0 ≤ T_conv k * M_init k := mul_nonneg (hT k) (hM k)
      have hm := mul_le_mul_of_nonneg_right (spec.exitRate_le k) hTM
      linarith
    have h3 : σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
        (P k) (world k) lookahead c
        ≤ ENNReal.ofReal (C_inf k + spec.switchRate * T_conv k * M_init k) :=
      le_trans h1 (ENNReal.ofReal_le_ofReal h2)
    calc ENNReal.ofReal (spec.occupancy k) *
            σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
              (P k) (world k) lookahead c
        ≤ ENNReal.ofReal (spec.occupancy k) *
            ENNReal.ofReal (C_inf k + spec.switchRate * T_conv k * M_init k) :=
          mul_le_mul_right h3 _
      _ = ENNReal.ofReal (spec.occupancy k *
            (C_inf k + spec.switchRate * T_conv k * M_init k)) :=
          (ENNReal.ofReal_mul (spec.occupancy_nonneg k)).symm
  calc ∑ k : Fin K, ENNReal.ofReal (spec.occupancy k) *
          σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
            (P k) (world k) lookahead c
      ≤ ∑ k : Fin K, ENNReal.ofReal (spec.occupancy k *
          (C_inf k + spec.switchRate * T_conv k * M_init k)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ENNReal.ofReal (∑ k : Fin K, spec.occupancy k *
          (C_inf k + spec.switchRate * T_conv k * M_init k)) := by
        symm
        refine ENNReal.ofReal_sum_of_nonneg fun k _ => ?_
        exact mul_nonneg (spec.occupancy_nonneg k)
          (add_nonneg (hC k)
            (mul_nonneg (mul_nonneg spec.switchRate_nonneg (hT k)) (hM k)))

/-- **Expectation-based upper bound for `regimeExpectedCost`** (no per-path
uniform linear bound, valid on unbounded-outage `StreamingWorld` runs). -/
theorem regimeExpectedCost_le_of_expected_bound
    {m : StreamingWorld.Told H R} {K : ℕ} (spec : RegimeSpec m K)
    {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, SFinite (P k)]
    {world : ∀ k, Ω k → World H R} {σ : CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {C_inf T_conv M_init : Fin K → ℝ}
    (hC : ∀ k, 0 ≤ C_inf k) (hT : ∀ k, 0 ≤ T_conv k) (hM : ∀ k, 0 ≤ M_init k)
    (hmeas : ∀ k t, AEMeasurable (fun ω => σ.accruedCost (world k ω) lookahead c t) (P k))
    (hconv : ∀ k, ∀ t > 0, ∫⁻ ω, σ.accruedCost (world k ω) lookahead c t ∂(P k)
      ≤ ENNReal.ofReal (C_inf k * t + T_conv k * M_init k)) :
    regimeExpectedCost spec P world σ lookahead c
      ≤ ENNReal.ofReal (∑ k : Fin K, spec.occupancy k *
          (C_inf k + spec.switchRate * T_conv k * M_init k)) := by
  unfold regimeExpectedCost
  have hterm : ∀ k : Fin K,
      ENNReal.ofReal (spec.occupancy k) *
          σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
            (P k) (world k) lookahead c
        ≤ ENNReal.ofReal (spec.occupancy k *
            (C_inf k + spec.switchRate * T_conv k * M_init k)) := by
    intro k
    have h1 := σ.restartExpectedCost_le_of_expected_convergence
      (spec.exitRate_pos k) (hC k) (hT k) (hM k) (hmeas k) (hconv k)
    have h2 : C_inf k + spec.exitRate k * T_conv k * M_init k
        ≤ C_inf k + spec.switchRate * T_conv k * M_init k := by
      have hTM : 0 ≤ T_conv k * M_init k := mul_nonneg (hT k) (hM k)
      linarith [mul_le_mul_of_nonneg_right (spec.exitRate_le k) hTM]
    have h3 := le_trans h1 (ENNReal.ofReal_le_ofReal h2)
    calc ENNReal.ofReal (spec.occupancy k) *
            σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
              (P k) (world k) lookahead c
        ≤ ENNReal.ofReal (spec.occupancy k) *
            ENNReal.ofReal (C_inf k + spec.switchRate * T_conv k * M_init k) :=
          mul_le_mul_right h3 _
      _ = ENNReal.ofReal (spec.occupancy k *
            (C_inf k + spec.switchRate * T_conv k * M_init k)) :=
          (ENNReal.ofReal_mul (spec.occupancy_nonneg k)).symm
  calc ∑ k : Fin K, ENNReal.ofReal (spec.occupancy k) *
          σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
            (P k) (world k) lookahead c
      ≤ ∑ k : Fin K, ENNReal.ofReal (spec.occupancy k *
          (C_inf k + spec.switchRate * T_conv k * M_init k)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ENNReal.ofReal (∑ k : Fin K, spec.occupancy k *
          (C_inf k + spec.switchRate * T_conv k * M_init k)) := by
        symm
        refine ENNReal.ofReal_sum_of_nonneg fun k _ => ?_
        exact mul_nonneg (spec.occupancy_nonneg k)
          (add_nonneg (hC k)
            (mul_nonneg (mul_nonneg spec.switchRate_nonneg (hT k)) (hM k)))

/-! ### Explicit two-phase mid-stream calm → stress switch cost -/

/-- Renewal-reward time-averaged cost of an accrued process `accrued` over a
post-switch sojourn `[τ₁, τ₁ + τ₂]`, where an independent mid-stream switch
occurs at `τ₁ ~ Exp(lam₁)` and the post-switch regime lasts `τ₂ ~ Exp(lam₂)`:
`E[accrued (τ₁ + τ₂) - accrued τ₁] / E[τ₂]`. -/
def twoPhaseRenewalCost (lam₁ lam₂ : ℝ) (accrued : Time → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal lam₂ *
    ∫⁻ t₁ in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam₁ * Real.exp (-lam₁ * t₁)) *
      (∫⁻ t₂ in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam₂ * Real.exp (-lam₂ * t₂)) *
        (accrued (t₁ + t₂) - accrued t₁) ∂volume) ∂volume

/-- `twoPhaseRenewalCost` equals the `Exp(lam₁)` average of the post-switch
`renewalCost lam₂` starting from each switch time `t₁ > 0`. -/
theorem twoPhaseRenewalCost_eq_avg_renewalCost (lam₁ lam₂ : ℝ)
    (accrued : Time → ℝ≥0∞) :
    twoPhaseRenewalCost lam₁ lam₂ accrued
      = ∫⁻ t₁ in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam₁ * Real.exp (-lam₁ * t₁)) *
          renewalCost lam₂ (fun t₂ => accrued (t₁ + t₂) - accrued t₁) ∂volume := by
  unfold twoPhaseRenewalCost renewalCost
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t₁ _ => ?_
  ring

/-- **Explicit mid-stream two-phase switch expected cost**: calm → stress
switch at `τ₁ ~ Exp(lam₁)` followed by an independent `τ₂ ~ Exp(lam₂)` stress
sojourn, both rates bounded by `switchRate`. -/
def twoPhaseSwitchCost (switchRate lam₁ lam₂ : ℝ)
    (_hlam₁ : 0 < lam₁) (_hle₁ : lam₁ ≤ switchRate)
    (_hlam₂ : 0 < lam₂) (_hle₂ : lam₂ ≤ switchRate)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R)
    (σ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) : ℝ≥0∞ :=
  ∫⁻ ω, twoPhaseRenewalCost lam₁ lam₂ (σ.accruedCost (world ω) lookahead c) ∂P

/-- `twoPhaseSwitchCost` agrees identically on `σ.toCoded` and `σ`. -/
theorem twoPhaseSwitchCost_toCoded (switchRate lam₁ lam₂ : ℝ)
    (hlam₁ : 0 < lam₁) (hle₁ : lam₁ ≤ switchRate)
    (hlam₂ : 0 < lam₂) (hle₂ : lam₂ ≤ switchRate)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R)
    (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights) :
    twoPhaseSwitchCost switchRate lam₁ lam₂ hlam₁ hle₁ hlam₂ hle₂ P world σ.toCoded lookahead c
      = ∫⁻ ω, twoPhaseRenewalCost lam₁ lam₂ (σ.accruedCost (world ω) lookahead c) ∂P := by
  unfold twoPhaseSwitchCost
  refine lintegral_congr fun ω => ?_
  congr 1
  funext T
  exact toCoded_accruedCost_eq σ (world ω) lookahead c T

private theorem setLIntegral_exp_density_mul_const {lam : ℝ} (hlam : 0 < lam)
    (a : ℝ≥0∞) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-lam * t)) * a ∂volume
      = a := by
  rw [lintegral_mul_const _ (measurable_expDensity lam), lintegral_exp_density_Ioi hlam]
  simp

/-- Post-switch fast-convergence upper bound for `twoPhaseSwitchCost`. -/
theorem twoPhaseSwitchCost_le_of_post_switch_convergence
    {switchRate lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hle₁ : lam₁ ≤ switchRate)
    (hlam₂ : 0 < lam₂) (hle₂ : lam₂ ≤ switchRate)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {C_stress T_conv M_switch : ℝ}
    (hC : 0 ≤ C_stress) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_switch)
    (hconv : ∀ᵐ ω ∂P, ∀ t₁ > 0, ∀ t₂ > 0,
      σ.accruedCost (world ω) lookahead c (t₁ + t₂)
          - σ.accruedCost (world ω) lookahead c t₁
        ≤ ENNReal.ofReal (C_stress * t₂ + T_conv * M_switch)) :
    twoPhaseSwitchCost switchRate lam₁ lam₂ hlam₁ hle₁ hlam₂ hle₂ P world σ lookahead c
      ≤ ENNReal.ofReal (C_stress + switchRate * T_conv * M_switch) := by
  unfold twoPhaseSwitchCost
  have hbound : C_stress + lam₂ * T_conv * M_switch
      ≤ C_stress + switchRate * T_conv * M_switch := by
    have hTM : 0 ≤ T_conv * M_switch := mul_nonneg hT hM
    have hm := mul_le_mul_of_nonneg_right hle₂ hTM
    linarith
  calc ∫⁻ ω, twoPhaseRenewalCost lam₁ lam₂ (σ.accruedCost (world ω) lookahead c) ∂P
      ≤ ∫⁻ _, ENNReal.ofReal (C_stress + lam₂ * T_conv * M_switch) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hconv] with ω hω
        rw [twoPhaseRenewalCost_eq_avg_renewalCost]
        calc ∫⁻ t₁ in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam₁ * Real.exp (-lam₁ * t₁)) *
                renewalCost lam₂
                  (fun t₂ => σ.accruedCost (world ω) lookahead c (t₁ + t₂)
                    - σ.accruedCost (world ω) lookahead c t₁) ∂volume
            ≤ ∫⁻ t₁ in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam₁ * Real.exp (-lam₁ * t₁)) *
                ENNReal.ofReal (C_stress + lam₂ * T_conv * M_switch) ∂volume := by
              refine setLIntegral_mono' measurableSet_Ioi fun t₁ ht₁ => ?_
              exact mul_le_mul_right
                (renewalCost_le_of_transient_bound hlam₂ hC hT hM (hω t₁ (Set.mem_Ioi.mp ht₁))) _
          _ = ENNReal.ofReal (C_stress + lam₂ * T_conv * M_switch) :=
              setLIntegral_exp_density_mul_const hlam₁ _
    _ = ENNReal.ofReal (C_stress + lam₂ * T_conv * M_switch) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (C_stress + switchRate * T_conv * M_switch) :=
        ENNReal.ofReal_le_ofReal hbound

/-- Post-switch linear lower bound for `twoPhaseSwitchCost`. -/
theorem twoPhaseSwitchCost_ge_of_post_switch_floor
    {switchRate lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hle₁ : lam₁ ≤ switchRate)
    (hlam₂ : 0 < lam₂) (hle₂ : lam₂ ≤ switchRate)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {r : ℝ} (hr : 0 ≤ r)
    (hfloor : ∀ᵐ ω ∂P, ∀ t₁ > 0, ∀ t₂ > 0,
      ENNReal.ofReal (r * t₂)
        ≤ σ.accruedCost (world ω) lookahead c (t₁ + t₂)
            - σ.accruedCost (world ω) lookahead c t₁) :
    ENNReal.ofReal r
      ≤ twoPhaseSwitchCost switchRate lam₁ lam₂ hlam₁ hle₁ hlam₂ hle₂ P world σ lookahead c := by
  unfold twoPhaseSwitchCost
  calc ENNReal.ofReal r
      = ∫⁻ _, ENNReal.ofReal r ∂P := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, twoPhaseRenewalCost lam₁ lam₂ (σ.accruedCost (world ω) lookahead c) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hfloor] with ω hω
        rw [twoPhaseRenewalCost_eq_avg_renewalCost]
        calc ENNReal.ofReal r
            = ∫⁻ t₁ in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam₁ * Real.exp (-lam₁ * t₁)) *
                ENNReal.ofReal r ∂volume :=
              (setLIntegral_exp_density_mul_const hlam₁ _).symm
          _ ≤ ∫⁻ t₁ in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam₁ * Real.exp (-lam₁ * t₁)) *
                renewalCost lam₂
                  (fun t₂ => σ.accruedCost (world ω) lookahead c (t₁ + t₂)
                    - σ.accruedCost (world ω) lookahead c t₁) ∂volume := by
              refine setLIntegral_mono' measurableSet_Ioi fun t₁ ht₁ => ?_
              exact mul_le_mul_right
                (renewalCost_ge_of_linear_floor hlam₂ hr (hω t₁ (Set.mem_Ioi.mp ht₁))) _

/-- Post-switch suboptimal-fraction lower bound for `twoPhaseSwitchCost`: if
after every switch time `t₁ > 0` a solution stays suboptimal by excess rate
`Δ ≥ 0` on fraction at least `α ≥ 0` of `[t₁, t₁ + min t₂ T]`, then
`twoPhaseSwitchCost ≥ C_stress + lam₂ * α * T * Δ / (1 + lam₂ * T)`. -/
theorem twoPhaseSwitchCost_ge_of_post_switch_suboptimal_fraction
    {switchRate lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hle₁ : lam₁ ≤ switchRate)
    (hlam₂ : 0 < lam₂) (hle₂ : lam₂ ≤ switchRate)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {C_stress α T Δ : ℝ}
    (hC : 0 ≤ C_stress) (hα : 0 ≤ α) (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    (hsubopt : ∀ᵐ ω ∂P, ∀ t₁ > 0, ∀ t₂ > 0,
      ENNReal.ofReal (C_stress * t₂ + α * Δ * min t₂ T)
        ≤ σ.accruedCost (world ω) lookahead c (t₁ + t₂)
            - σ.accruedCost (world ω) lookahead c t₁) :
    ENNReal.ofReal (C_stress + lam₂ * α * T * Δ / (1 + lam₂ * T))
      ≤ twoPhaseSwitchCost switchRate lam₁ lam₂ hlam₁ hle₁ hlam₂ hle₂ P world σ lookahead c := by
  have hexp :
      ENNReal.ofReal (C_stress + α * Δ * (1 - Real.exp (-lam₂ * T)))
        ≤ twoPhaseSwitchCost switchRate lam₁ lam₂ hlam₁ hle₁ hlam₂ hle₂
            P world σ lookahead c := by
    unfold twoPhaseSwitchCost
    calc ENNReal.ofReal (C_stress + α * Δ * (1 - Real.exp (-lam₂ * T)))
        = ∫⁻ _, ENNReal.ofReal (C_stress + α * Δ * (1 - Real.exp (-lam₂ * T))) ∂P := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, twoPhaseRenewalCost lam₁ lam₂ (σ.accruedCost (world ω) lookahead c) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsubopt] with ω hω
          rw [twoPhaseRenewalCost_eq_avg_renewalCost]
          calc ENNReal.ofReal (C_stress + α * Δ * (1 - Real.exp (-lam₂ * T)))
              = ∫⁻ t₁ in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam₁ * Real.exp (-lam₁ * t₁)) *
                  ENNReal.ofReal (C_stress + α * Δ * (1 - Real.exp (-lam₂ * T))) ∂volume :=
                (setLIntegral_exp_density_mul_const hlam₁ _).symm
            _ ≤ ∫⁻ t₁ in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam₁ * Real.exp (-lam₁ * t₁)) *
                  renewalCost lam₂
                    (fun t₂ => σ.accruedCost (world ω) lookahead c (t₁ + t₂)
                      - σ.accruedCost (world ω) lookahead c t₁) ∂volume := by
                refine setLIntegral_mono' measurableSet_Ioi fun t₁ ht₁ => ?_
                exact mul_le_mul_right
                  (renewalCost_ge_of_suboptimal_fraction hlam₂ hC hα hT hΔ
                    (hω t₁ (Set.mem_Ioi.mp ht₁))) _
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hexp
  have h1 : lam₂ * T / (1 + lam₂ * T) ≤ 1 - Real.exp (-lam₂ * T) := by
    simpa [neg_mul] using div_one_add_le_one_sub_exp_neg (mul_nonneg hlam₂.le hT)
  have hmul : α * Δ * (lam₂ * T / (1 + lam₂ * T))
      ≤ α * Δ * (1 - Real.exp (-lam₂ * T)) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hα hΔ)
  have heq : α * Δ * (lam₂ * T / (1 + lam₂ * T)) = lam₂ * α * T * Δ / (1 + lam₂ * T) := by
    ring
  linarith

/-! ### Regime optimality over `CodedCompared` -/

/-- A coded solution belongs to `StreamingWorld.CodedCompared` simultaneously in
every regime of `spec`. -/
def RegimeCompared {K : ℕ} (m : StreamingWorld.Told H R)
    (spec : RegimeSpec m K) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    (Msg : Type) (τ : CodedSolution H R Msg) : Prop :=
  ∀ k : Fin K, StreamingWorld.CodedCompared m (spec.regime k) lookahead c u Msg τ

/-- **Regime-switching optimality within margin `ε`**: parameterized explicitly
by `RegimeSpec m K` (carrying `switchRate`), comparing coded solutions in
`RegimeCompared` under `regimeExpectedCost`. -/
def RegimeOptimalWithin (m : StreamingWorld.Told H R) (K : ℕ)
    (lookahead : ℕ+) (c : Weights) (u : ℝ)
    (ε : RegimeSpec m K → ℝ≥0∞) (σ : CodedSolution H R Msg) : Prop :=
  (∀ spec : RegimeSpec m K, ε spec ≠ ⊤ → RegimeCompared m spec lookahead c u Msg σ) ∧
    ∀ (spec : RegimeSpec m K) (Ω : Fin K → Type) [∀ k, MeasurableSpace (Ω k)]
      (P : ∀ k, Measure (Ω k)) (world : ∀ k, Ω k → World H R),
      (∀ k, StreamingWorld.Holds m (spec.regime k) (P k) (world k)) →
      ∀ (Msg' : Type) (τ : CodedSolution H R Msg'),
        RegimeCompared m spec lookahead c u Msg' τ →
        regimeExpectedCost spec P world σ lookahead c
          ≤ regimeExpectedCost spec P world τ lookahead c + ε spec

theorem RegimeOptimalWithin.regimeExpectedCost_eq
    {m : StreamingWorld.Told H R} {K : ℕ} {lookahead : ℕ+} {c : Weights}
    {u : ℝ} {σ : CodedSolution H R Msg} {Msg' : Type}
    {τ : CodedSolution H R Msg'}
    (hσ : RegimeOptimalWithin m K lookahead c u 0 σ)
    (hτ : RegimeOptimalWithin m K lookahead c u 0 τ)
    {spec : RegimeSpec m K} {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {world : ∀ k, Ω k → World H R}
    (hH : ∀ k, StreamingWorld.Holds m (spec.regime k) (P k) (world k)) :
    regimeExpectedCost spec P world σ lookahead c
      = regimeExpectedCost spec P world τ lookahead c := by
  refine le_antisymm ?_ ?_
  · simpa using hσ.2 spec Ω P world hH Msg' τ (hτ.1 spec (by simp))
  · simpa using hτ.2 spec Ω P world hH Msg σ (hσ.1 spec (by simp))

theorem RegimeOptimalWithin.mono {m : StreamingWorld.Told H R} {K : ℕ}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {ε₁ ε₂ : RegimeSpec m K → ℝ≥0∞}
    {σ : CodedSolution H R Msg} (h : RegimeOptimalWithin m K lookahead c u ε₁ σ)
    (hle : ∀ spec, ε₁ spec ≤ ε₂ spec) :
    RegimeOptimalWithin m K lookahead c u ε₂ σ := by
  refine ⟨fun spec htop => h.1 spec fun h1 => htop (top_unique (h1 ▸ hle spec)),
    fun spec Ω _ P world hH Msg' τ hτ => ?_⟩
  exact le_trans (h.2 spec Ω P world hH Msg' τ hτ) (add_le_add_right (hle spec) _)

end RegimeCost

/-! ## 4. Window-ranking separation theorems -/

/-- Excess missed-sample cost rate paid in a stress regime when a frozen buffer
level suffers miss probability `p_stress` instead of `p_opt`, parametric in
`c : Weights` and effective output sample rate `ρ_eff`. -/
def frozenMissExcess (c : Weights) (ρ_eff p_stress p_opt : ℝ) : ℝ :=
  (c.missed : ℝ) * ρ_eff * (p_stress - p_opt)

theorem frozenMissExcess_pos {c : Weights} {ρ_eff p_stress p_opt : ℝ}
    (hwM : 0 < (c.missed : ℝ)) (hρ : 0 < ρ_eff) (hp : p_opt < p_stress) :
    0 < frozenMissExcess c ρ_eff p_stress p_opt :=
  mul_pos (mul_pos hwM hρ) (sub_pos.mpr hp)

theorem frozenMissExcess_nonneg {c : Weights} {ρ_eff p_stress p_opt : ℝ}
    (hρ : 0 ≤ ρ_eff) (hp : p_opt ≤ p_stress) :
    0 ≤ frozenMissExcess c ρ_eff p_stress p_opt :=
  mul_nonneg (mul_nonneg c.missed.coe_nonneg hρ) (sub_nonneg.mpr hp)

section FrozenFailure

variable [DecidableEq H]

/-- **Frozen / infinite-window failure under regime switching:**
if a coded solution `σ` freezes its buffer at a calm regime's level so that in
stress regime `k_s` it incurs miss probability `p_stress > p_opt` (excess rate
`frozenMissExcess c ρ_eff p_stress p_opt`) throughout the stress sojourn, then
`regimeExpectedCost` exceeds the optimal steady-state average
`∑ k, occupancy k * C_opt k` by at least
`occupancy k_s * frozenMissExcess c ρ_eff p_stress p_opt > 0`—an irreducible
`Ω(1)` penalty completely independent of `exitRate` and `spec.switchRate`
that never vanishes as `lam → 0⁺`. -/
theorem frozen_fails_regime_switch
    {m : StreamingWorld.Told H R} {K : ℕ} (spec : RegimeSpec m K)
    {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {world : ∀ k, Ω k → World H R} {σ : CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {C_opt : Fin K → ℝ}
    {k_s : Fin K} {ρ_eff p_stress p_opt : ℝ}
    (hC : ∀ k, 0 ≤ C_opt k)
    (hπ : 0 < spec.occupancy k_s) (hwM : 0 < (c.missed : ℝ))
    (hρ : 0 < ρ_eff) (hp : p_opt < p_stress)
    (hfloor : ∀ k, ∀ᵐ ω ∂(P k), ∀ t > 0,
      ENNReal.ofReal (C_opt k * t) ≤ σ.accruedCost (world k ω) lookahead c t)
    (hfrozen : ∀ᵐ ω ∂(P k_s), ∀ t > 0,
      ENNReal.ofReal ((C_opt k_s + frozenMissExcess c ρ_eff p_stress p_opt) * t)
        ≤ σ.accruedCost (world k_s ω) lookahead c t) :
    0 < spec.occupancy k_s * frozenMissExcess c ρ_eff p_stress p_opt ∧
      ENNReal.ofReal ((∑ k : Fin K, spec.occupancy k * C_opt k)
          + spec.occupancy k_s * frozenMissExcess c ρ_eff p_stress p_opt)
        ≤ regimeExpectedCost spec P world σ lookahead c := by
  set Δ := frozenMissExcess c ρ_eff p_stress p_opt
  have hΔpos : 0 < Δ := frozenMissExcess_pos hwM hρ hp
  refine ⟨mul_pos hπ hΔpos, ?_⟩
  unfold regimeExpectedCost
  have hterm : ∀ k : Fin K,
      ENNReal.ofReal (spec.occupancy k * (C_opt k + if k = k_s then Δ else 0))
        ≤ ENNReal.ofReal (spec.occupancy k) *
            σ.restartExpectedCost (spec.exitRate k) (spec.exitRate_pos k)
              (P k) (world k) lookahead c := by
    intro k
    by_cases hk : k = k_s
    · subst hk
      simp only [ite_true]
      rw [ENNReal.ofReal_mul (spec.occupancy_nonneg k)]
      exact mul_le_mul_right
        (σ.restartExpectedCost_ge_of_linear_floor (spec.exitRate_pos k)
          (add_nonneg (hC k) hΔpos.le) hfrozen) _
    · simp only [hk, ite_false, add_zero]
      rw [ENNReal.ofReal_mul (spec.occupancy_nonneg k)]
      exact mul_le_mul_right
        (σ.restartExpectedCost_ge_of_linear_floor (spec.exitRate_pos k)
          (hC k) (hfloor k)) _
  have hsum_eq :
      (∑ k : Fin K, spec.occupancy k * (C_opt k + if k = k_s then Δ else 0))
        = (∑ k : Fin K, spec.occupancy k * C_opt k) + spec.occupancy k_s * Δ := by
    have hsplit : ∀ k : Fin K,
        spec.occupancy k * (C_opt k + if k = k_s then Δ else 0)
          = spec.occupancy k * C_opt k + (if k = k_s then spec.occupancy k * Δ else 0) := by
      intro k; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  rw [← hsum_eq, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_le_sum fun k _ => hterm k
  · intro k _
    refine mul_nonneg (spec.occupancy_nonneg k) (add_nonneg (hC k) ?_)
    split_ifs <;> linarith

/-- **Frozen failure under an explicit mid-stream calm → stress switch:**
for every `0 < lam₁, lam₂ ≤ switchRate`, a solution frozen at a calm
buffer level pays the full irreducible `Ω(1)` stress excess
`frozenMissExcess c ρ_eff p_stress p_opt > 0` in `twoPhaseSwitchCost`, with
no decay as `lam₁, lam₂ → 0⁺`. -/
theorem frozen_fails_twoPhaseSwitch
    {switchRate lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hle₁ : lam₁ ≤ switchRate)
    (hlam₂ : 0 < lam₂) (hle₂ : lam₂ ≤ switchRate)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {C_opt ρ_eff p_stress p_opt : ℝ}
    (hC : 0 ≤ C_opt) (hwM : 0 < (c.missed : ℝ))
    (hρ : 0 < ρ_eff) (hp : p_opt < p_stress)
    (hfrozen : ∀ᵐ ω ∂P, ∀ t₁ > 0, ∀ t₂ > 0,
      ENNReal.ofReal ((C_opt + frozenMissExcess c ρ_eff p_stress p_opt) * t₂)
        ≤ σ.accruedCost (world ω) lookahead c (t₁ + t₂)
            - σ.accruedCost (world ω) lookahead c t₁) :
    0 < frozenMissExcess c ρ_eff p_stress p_opt ∧
      ENNReal.ofReal (C_opt + frozenMissExcess c ρ_eff p_stress p_opt)
        ≤ twoPhaseSwitchCost switchRate lam₁ lam₂ hlam₁ hle₁ hlam₂ hle₂
            P world σ lookahead c := by
  have hΔ := frozenMissExcess_pos hwM hρ hp
  exact ⟨hΔ, twoPhaseSwitchCost_ge_of_post_switch_floor hlam₁ hle₁ hlam₂ hle₂
    (add_nonneg hC hΔ.le) hfrozen⟩

/-- **Unbounded adaptation-time failure (`T_adapt → ∞`):**
any sequence of solutions `σ_n` whose stress-regime adaptation horizon
`T_adapt n → +∞` stays suboptimal by `Δ = frozenMissExcess c ρ_eff p_stress
p_opt > 0` on fraction `α > 0` of `[0, min τ (T_adapt n)]` suffers a stress
penalty `lam * α * T_adapt n * Δ / (1 + lam * T_adapt n)` that converges to the
irreducible `Ω(1)` constant `α * Δ > 0`. -/
theorem unbounded_adaptation_fails_regime_switch
    {m : StreamingWorld.Told H R} {K : ℕ} (spec : RegimeSpec m K)
    {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {world : ∀ k, Ω k → World H R} {σ : ℕ → CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {C_opt α ρ_eff p_stress p_opt : ℝ}
    {k_s : Fin K} {T_adapt : ℕ → ℝ}
    (hC : 0 ≤ C_opt) (hα : 0 < α) (hwM : 0 < (c.missed : ℝ))
    (hρ : 0 < ρ_eff) (hp : p_opt < p_stress)
    (hT_nn : ∀ n, 0 ≤ T_adapt n) (hT_top : Tendsto T_adapt atTop atTop)
    (hsubopt : ∀ n, ∀ᵐ ω ∂(P k_s), ∀ t > 0,
      ENNReal.ofReal
          (C_opt * t + α * frozenMissExcess c ρ_eff p_stress p_opt * min t (T_adapt n))
        ≤ (σ n).accruedCost (world k_s ω) lookahead c t) :
    (∀ n, ENNReal.ofReal (spec.occupancy k_s *
        (C_opt + spec.exitRate k_s * α * T_adapt n
            * frozenMissExcess c ρ_eff p_stress p_opt
            / (1 + spec.exitRate k_s * T_adapt n)))
      ≤ regimeExpectedCost spec P world (σ n) lookahead c) ∧
    Tendsto
      (fun n => spec.exitRate k_s * α * T_adapt n
        * frozenMissExcess c ρ_eff p_stress p_opt
        / (1 + spec.exitRate k_s * T_adapt n))
      atTop (nhds (α * frozenMissExcess c ρ_eff p_stress p_opt)) := by
  set lam := spec.exitRate k_s
  set Δ := frozenMissExcess c ρ_eff p_stress p_opt
  have hlam : 0 < lam := spec.exitRate_pos k_s
  have hΔ : 0 < Δ := frozenMissExcess_pos hwM hρ hp
  constructor
  · intro n
    refine le_trans ?_ (regimeExpectedCost_ge_single spec P world (σ n) lookahead c k_s)
    rw [ENNReal.ofReal_mul (spec.occupancy_nonneg k_s)]
    exact mul_le_mul_right
      ((σ n).restartExpectedCost_ge_of_suboptimal_fraction
        hlam hC hα.le (hT_nn n) hΔ.le (hsubopt n)) _
  · have h_lt : Tendsto (fun n => lam * T_adapt n) atTop atTop :=
      Tendsto.const_mul_atTop hlam hT_top
    have h_inv : Tendsto (fun n => (lam * T_adapt n)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h_lt
    have h_den : Tendsto (fun n => 1 + (lam * T_adapt n)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add h_inv
    have h_frac : Tendsto (fun n => (α * Δ) / (1 + (lam * T_adapt n)⁻¹))
        atTop (nhds (α * Δ)) := by
      have hdiv := (tendsto_const_nhds (x := α * Δ)).div h_den one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    refine h_frac.congr' ?_
    filter_upwards [h_lt.eventually_gt_atTop 0] with n hn
    have h1 : 1 + lam * T_adapt n ≠ 0 := by linarith
    have h2 : 1 + (lam * T_adapt n)⁻¹ ≠ 0 := by positivity
    have hlt0 : lam * T_adapt n ≠ 0 := hn.ne'
    have hT0 : T_adapt n ≠ 0 := fun h0 => by rw [h0, mul_zero] at hn; exact lt_irrefl 0 hn
    field_simp [h1, h2, hlt0, hT0]
    ring

end FrozenFailure

/-! ## 5. Finite-window tradeoff and closed-form optimal window scaling -/

/-- Total renewal excess cost of a finite sliding-window estimator with window
length `W > 0`, sampling-noise scale `A`, switch-transient scale `B`, and
regime-switch rate `lam`: `A / √W + lam * B * W`. -/
def windowExcess (A B lam W : ℝ) : ℝ :=
  A / Real.sqrt W + lam * B * W

/-- Closed-form optimal sliding-window length derived directly from the
regime-switch rate `lam`: `W*(lam) = (A / (2 * lam * B)) ^ (2 / 3)`. -/
def optimalWindow (A B lam : ℝ) : ℝ :=
  (A / (2 * lam * B)) ^ ((2 : ℝ) / 3)

/-- Optimal renewal excess achieved at `W*(lam)`:
`(3 / 2 ^ (2 / 3)) * A ^ (2 / 3) * (B * lam) ^ (1 / 3)`. -/
def optimalWindowExcess (A B lam : ℝ) : ℝ :=
  (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * (B * lam) ^ ((1 : ℝ) / 3)

/-- Optimal sliding-window length parameterized directly by
`spec.switchRate` (eliminating free window hyperparameters). -/
def RegimeSpec.optimalWindow {m : StreamingWorld.Told H R} {K : ℕ}
    (spec : RegimeSpec m K) (A B : ℝ) : ℝ :=
  RegimeSwitch.optimalWindow A B spec.switchRate

theorem optimalWindow_pos {A B lam : ℝ} (hA : 0 < A) (hB : 0 < B) (hlam : 0 < lam) :
    0 < optimalWindow A B lam := by
  unfold optimalWindow
  exact Real.rpow_pos_of_pos (div_pos hA (by positivity)) _

theorem optimalWindowExcess_pos {A B lam : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) : 0 < optimalWindowExcess A B lam := by
  unfold optimalWindowExcess
  have h1 : 0 < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < A ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hA _
  have h3 : 0 < (B * lam) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (mul_pos hB hlam) _
  positivity

private theorem sqrt_optimalWindow {A B lam : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) :
    Real.sqrt (optimalWindow A B lam) = (A / (2 * lam * B)) ^ ((1 : ℝ) / 3) := by
  unfold optimalWindow
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hA (by positivity)).le]
  norm_num

private theorem noise_at_optimalWindow {A B lam : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) :
    A / Real.sqrt (optimalWindow A B lam)
      = (2 / 3 : ℝ) * optimalWindowExcess A B lam := by
  rw [sqrt_optimalWindow hA hB hlam]
  unfold optimalWindowExcess
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hBlam : 0 < B * lam := mul_pos hB hlam
  have h2lamB : 0 < 2 * lam * B := by positivity
  have hr1 : (A / (2 * lam * B)) ^ ((1 : ℝ) / 3)
      = A ^ ((1 : ℝ) / 3) / (2 ^ ((1 : ℝ) / 3) * (B * lam) ^ ((1 : ℝ) / 3)) := by
    rw [Real.div_rpow hA.le h2lamB.le,
      show 2 * lam * B = 2 * (B * lam) by ring,
      Real.mul_rpow h2pos.le hBlam.le]
  rw [hr1, div_div_eq_mul_div]
  have hA1 : A ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have h2_23 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos h2pos _).ne'
  have hA_split : A = A ^ ((2 : ℝ) / 3) * A ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hA]; norm_num
  have h2_split : (2 : ℝ) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add h2pos]; norm_num
  field_simp [hA1, h2_23]
  rw [mul_assoc A, ← h2_split]
  conv_lhs => rw [hA_split]
  ring

private theorem transient_at_optimalWindow {A B lam : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) :
    lam * B * optimalWindow A B lam
      = (1 / 3 : ℝ) * optimalWindowExcess A B lam := by
  unfold optimalWindow optimalWindowExcess
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hBlam : 0 < B * lam := mul_pos hB hlam
  have h2lamB : 0 < 2 * lam * B := by positivity
  have hr2 : (A / (2 * lam * B)) ^ ((2 : ℝ) / 3)
      = A ^ ((2 : ℝ) / 3) / (2 ^ ((2 : ℝ) / 3) * (B * lam) ^ ((2 : ℝ) / 3)) := by
    rw [Real.div_rpow hA.le h2lamB.le,
      show 2 * lam * B = 2 * (B * lam) by ring,
      Real.mul_rpow h2pos.le hBlam.le]
  rw [hr2]
  have h2_23 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos h2pos _).ne'
  have hBl_23 : (B * lam) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hBlam _).ne'
  field_simp [h2_23, hBl_23]
  rw [← Real.rpow_add (mul_pos hlam hB)]
  norm_num

/-- Exact closed-form evaluation of `windowExcess` at `W*(lam)`. -/
theorem windowExcess_at_optimalWindow {A B lam : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) :
    windowExcess A B lam (optimalWindow A B lam) = optimalWindowExcess A B lam := by
  unfold windowExcess
  rw [noise_at_optimalWindow hA hB hlam, transient_at_optimalWindow hA hB hlam]
  ring

/-- Exact dimensionless factorization of `windowExcess` around `W*(lam)`:
setting `r = √(W / W*(lam)) > 0`,
`windowExcess A B lam W - optimalWindowExcess A B lam
  = optimalWindowExcess A B lam * ((r + 2) * (r - 1) ^ 2 / (3 * r))`. -/
theorem windowExcess_sub_optimal_eq {A B lam W : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) (hW : 0 < W) :
    let r := Real.sqrt (W / optimalWindow A B lam)
    windowExcess A B lam W - optimalWindowExcess A B lam
      = optimalWindowExcess A B lam * ((r + 2) * (r - 1) ^ 2 / (3 * r)) := by
  intro r
  set W0 := optimalWindow A B lam
  have hW0 : 0 < W0 := optimalWindow_pos hA hB hlam
  have hrpos : 0 < r := Real.sqrt_pos.mpr (div_pos hW hW0)
  have hr2 : r ^ 2 = W / W0 := Real.sq_sqrt (div_pos hW hW0).le
  have hW_eq : W = r ^ 2 * W0 := by
    rw [hr2, div_mul_cancel₀ _ hW0.ne']
  have hsqrtW : Real.sqrt W = r * Real.sqrt W0 := by
    rw [hW_eq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hrpos.le]
  have hnoise : A / Real.sqrt W = ((2 / 3 : ℝ) * optimalWindowExcess A B lam) / r := by
    rw [hsqrtW, div_mul_eq_div_div, div_right_comm, noise_at_optimalWindow hA hB hlam]
  have htrans : lam * B * W = r ^ 2 * ((1 / 3 : ℝ) * optimalWindowExcess A B lam) := by
    rw [hW_eq, ← transient_at_optimalWindow hA hB hlam]
    ring
  unfold windowExcess
  rw [hnoise, htrans]
  have hrne : r ≠ 0 := hrpos.ne'
  field_simp [hrne]
  ring

/-- Global optimality: `W*(lam)` minimizes `A / √W + lam * B * W` over all
`W > 0`. -/
theorem optimalWindow_minimizes {A B lam W : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) (hW : 0 < W) :
    optimalWindowExcess A B lam ≤ windowExcess A B lam W := by
  have hdiff := windowExcess_sub_optimal_eq hA hB hlam hW
  dsimp only at hdiff
  set r := Real.sqrt (W / optimalWindow A B lam)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (div_pos hW (optimalWindow_pos hA hB hlam))
  have hfpos : 0 < optimalWindowExcess A B lam := optimalWindowExcess_pos hA hB hlam
  have hnn : 0 ≤ optimalWindowExcess A B lam * ((r + 2) * (r - 1) ^ 2 / (3 * r)) :=
    mul_nonneg hfpos.le (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith))
  linarith

/-- Strict global optimality: every `W > 0` with `W ≠ W*(lam)` pays strictly
higher renewal excess than `W*(lam)`. -/
theorem optimalWindow_strictly_minimizes {A B lam W : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) (hW : 0 < W) (hne : W ≠ optimalWindow A B lam) :
    optimalWindowExcess A B lam < windowExcess A B lam W := by
  have hdiff := windowExcess_sub_optimal_eq hA hB hlam hW
  dsimp only at hdiff
  set W0 := optimalWindow A B lam
  set r := Real.sqrt (W / W0)
  have hW0 : 0 < W0 := optimalWindow_pos hA hB hlam
  have hrpos : 0 < r := Real.sqrt_pos.mpr (div_pos hW hW0)
  have hrne1 : r ≠ 1 := by
    intro hr1
    have hsq : r ^ 2 = 1 := by rw [hr1]; norm_num
    rw [Real.sq_sqrt (div_pos hW hW0).le] at hsq
    have : W = W0 := (div_eq_one_iff_eq hW0.ne').mp hsq
    exact hne this
  have hsqpos : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hrne1)
  have hfpos : 0 < optimalWindowExcess A B lam := optimalWindowExcess_pos hA hB hlam
  have hpos : 0 < optimalWindowExcess A B lam * ((r + 2) * (r - 1) ^ 2 / (3 * r)) :=
    mul_pos hfpos (div_pos (mul_pos (by linarith) hsqpos) (by linarith))
  linarith

/-- Overly tiny window penalty (`W ≤ c * W*`, `0 < c < 1`): sampling noise
inflates by at least `1 / √c` and total excess strictly exceeds optimal. -/
theorem tinyWindow_strictly_suboptimal {A B lam W c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) (hW : 0 < W) (hc0 : 0 < c) (hc1 : c < 1)
    (hsmall : W ≤ c * optimalWindow A B lam) :
    (2 / (3 * Real.sqrt c)) * optimalWindowExcess A B lam ≤ A / Real.sqrt W ∧
      optimalWindowExcess A B lam < windowExcess A B lam W := by
  set W0 := optimalWindow A B lam
  have hW0 : 0 < W0 := optimalWindow_pos hA hB hlam
  have hne : W ≠ W0 := by nlinarith
  refine ⟨?_, optimalWindow_strictly_minimizes hA hB hlam hW hne⟩
  have hsqrt_le : Real.sqrt W ≤ Real.sqrt c * Real.sqrt W0 := by
    rw [← Real.sqrt_mul hc0.le]
    exact Real.sqrt_le_sqrt hsmall
  have hdiv : A / (Real.sqrt c * Real.sqrt W0) ≤ A / Real.sqrt W :=
    div_le_div_of_nonneg_left hA.le (Real.sqrt_pos.mpr hW) hsqrt_le
  have heq : A / (Real.sqrt c * Real.sqrt W0)
      = (2 / (3 * Real.sqrt c)) * optimalWindowExcess A B lam := by
    rw [div_mul_eq_div_div, div_right_comm, noise_at_optimalWindow hA hB hlam]
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc0).ne'
    field_simp [hsc]
  linarith

/-- Overly huge / near-frozen window penalty (`C * W* ≤ W`, `1 < C`): switch
transient inflates by at least `C` and total excess strictly exceeds optimal. -/
theorem hugeWindow_strictly_suboptimal {A B lam W C : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 0 < lam) (hC : 1 < C) (hbig : C * optimalWindow A B lam ≤ W) :
    (C / 3) * optimalWindowExcess A B lam ≤ lam * B * W ∧
      optimalWindowExcess A B lam < windowExcess A B lam W := by
  set W0 := optimalWindow A B lam
  have hW0 : 0 < W0 := optimalWindow_pos hA hB hlam
  have hW : 0 < W := lt_of_lt_of_le (mul_pos (by linarith) hW0) hbig
  have hne : W ≠ W0 := by nlinarith
  refine ⟨?_, optimalWindow_strictly_minimizes hA hB hlam hW hne⟩
  have hmul : lam * B * (C * W0) ≤ lam * B * W :=
    mul_le_mul_of_nonneg_left hbig (mul_pos hlam hB).le
  have heq : lam * B * (C * W0) = (C / 3) * optimalWindowExcess A B lam := by
    have ht := transient_at_optimalWindow hA hB hlam
    calc lam * B * (C * W0) = C * (lam * B * W0) := by ring
      _ = C * ((1 / 3 : ℝ) * optimalWindowExcess A B lam) := by rw [ht]
      _ = (C / 3) * optimalWindowExcess A B lam := by ring
  linarith

/-- As the window shrinks to `0⁺`, `windowExcess` diverges to `+∞`. -/
theorem tendsto_windowExcess_atZero {A B lam : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hlam : 0 ≤ lam) :
    Tendsto (fun W => windowExcess A B lam W) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hsqrt : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with W hW
      exact Real.sqrt_pos.mpr hW
  have hinv : Tendsto (fun W => (Real.sqrt W)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt
  have hnoise : Tendsto (fun W => A / Real.sqrt W) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hA hinv
  refine tendsto_atTop_mono' _ ?_ hnoise
  filter_upwards [self_mem_nhdsWithin] with W hW
  unfold windowExcess
  have hnn : 0 ≤ lam * B * W := mul_nonneg (mul_nonneg hlam hB) (Set.mem_Ioi.mp hW).le
  linarith

/-- As the window grows to `+∞` (approaching a frozen learner), `windowExcess`
diverges to `+∞` whenever `0 < lam * B`. -/
theorem tendsto_windowExcess_atTop {A B lam : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hlam : 0 < lam) :
    Tendsto (fun W => windowExcess A B lam W) atTop atTop := by
  have htrans : Tendsto (fun W => lam * B * W) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hlam hB) tendsto_id
  refine tendsto_atTop_mono' _ ?_ htrans
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with W hW
  unfold windowExcess
  have hnn : 0 ≤ A / Real.sqrt W := div_nonneg hA (Real.sqrt_nonneg W)
  linarith

/-- As `lam → 0⁺`, the optimal renewal excess `optimalWindowExcess A B lam =
O(lam ^ (1 / 3))` vanishes to `0`. -/
theorem tendsto_optimalWindowExcess_zero {A B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun lam => optimalWindowExcess A B lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  unfold optimalWindowExcess
  have hcont : Continuous fun lam : ℝ =>
      (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * (B * lam) ^ ((1 : ℝ) / 3) := by
    refine continuous_const.mul ?_
    exact (continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
  have h0 := hcont.tendsto 0
  have hval : (B * (0 : ℝ)) ^ ((1 : ℝ) / 3) = 0 := by
    rw [mul_zero, Real.zero_rpow (by norm_num)]
  have _ := hB
  rw [hval, mul_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

section FiniteWindowRegimes

variable [DecidableEq H]

/-- **Finite-window renewal tradeoff across a `RegimeSpec`:**
if a sliding-window coded solution `σ` with window length `W > 0` attains
steady-state rate at most `C_opt k + A / √W` and switch-transient cost at most
`W * B` in every regime `k`, then its `regimeExpectedCost` is bounded by the
average steady-state optimum plus `windowExcess A B spec.switchRate W`. -/
theorem finiteWindow_regime_tradeoff
    {m : StreamingWorld.Told H R} {K : ℕ} (spec : RegimeSpec m K)
    {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {world : ∀ k, Ω k → World H R} {σ : CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {C_opt : Fin K → ℝ} {A B W : ℝ}
    (hC : ∀ k, 0 ≤ C_opt k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 < W)
    (hconv : ∀ k, ∀ᵐ ω ∂(P k), ∀ t > 0,
      σ.accruedCost (world k ω) lookahead c t
        ≤ ENNReal.ofReal ((C_opt k + A / Real.sqrt W) * t + W * B)) :
    regimeExpectedCost spec P world σ lookahead c
      ≤ ENNReal.ofReal ((∑ k : Fin K, spec.occupancy k * C_opt k)
          + windowExcess A B spec.switchRate W) := by
  have h1 := regimeExpectedCost_le_of_fast_convergence spec
    (C_inf := fun k => C_opt k + A / Real.sqrt W)
    (T_conv := fun _ => W) (M_init := fun _ => B)
    (fun k => add_nonneg (hC k) (div_nonneg hA (Real.sqrt_nonneg W)))
    (fun _ => hW.le) (fun _ => hB) hconv
  refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
  have hsum :
      (∑ k : Fin K, spec.occupancy k *
          (C_opt k + A / Real.sqrt W + spec.switchRate * W * B))
        = (∑ k : Fin K, spec.occupancy k * C_opt k)
            + (∑ k : Fin K, spec.occupancy k) * windowExcess A B spec.switchRate W := by
    unfold windowExcess
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum, spec.occupancy_sum, one_mul]

/-- **Finite-window renewal tradeoff for explicit two-phase switches:**
if after every calm → stress switch time `t₁ > 0` a window-`W` coded solution
attains post-switch rate `C_stress + A / √W` with transient `W * B`, then
`twoPhaseSwitchCost` is bounded by
`C_stress + windowExcess A B switchRate W`. -/
theorem finiteWindow_twoPhaseSwitch_tradeoff
    {switchRate lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hle₁ : lam₁ ≤ switchRate)
    (hlam₂ : 0 < lam₂) (hle₂ : lam₂ ≤ switchRate)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : CodedSolution H R Msg} {lookahead : ℕ+}
    {c : Weights} {C_stress A B W : ℝ}
    (hC : 0 ≤ C_stress) (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 < W)
    (hconv : ∀ᵐ ω ∂P, ∀ t₁ > 0, ∀ t₂ > 0,
      σ.accruedCost (world ω) lookahead c (t₁ + t₂)
          - σ.accruedCost (world ω) lookahead c t₁
        ≤ ENNReal.ofReal ((C_stress + A / Real.sqrt W) * t₂ + W * B)) :
    twoPhaseSwitchCost switchRate lam₁ lam₂ hlam₁ hle₁ hlam₂ hle₂ P world σ lookahead c
      ≤ ENNReal.ofReal (C_stress + windowExcess A B switchRate W) := by
  have h1 := twoPhaseSwitchCost_le_of_post_switch_convergence hlam₁ hle₁ hlam₂ hle₂
    (C_stress := C_stress + A / Real.sqrt W) (T_conv := W) (M_switch := B)
    (add_nonneg hC (div_nonneg hA (Real.sqrt_nonneg W))) hW.le hB hconv
  refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
  unfold windowExcess
  linarith

/-- **Optimal window scaling with `spec.switchRate`:**
setting `W = spec.optimalWindow A B` directly from the regime switch-rate
bound yields:
1. `regimeExpectedCost` excess at most `optimalWindowExcess A B spec.switchRate
   = (3 / 2 ^ (2 / 3)) * A ^ (2 / 3) * (B * spec.switchRate) ^ (1 / 3)`,
2. strict global optimality of `W*(spec.switchRate)` over all `W > 0`,
3. vanishing excess as `switchRate → 0⁺`. -/
theorem optimalWindow_scales_with_switchRate
    {m : StreamingWorld.Told H R} {K : ℕ} (spec : RegimeSpec m K)
    {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {world : ∀ k, Ω k → World H R} {σ : CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {C_opt : Fin K → ℝ} {A B : ℝ}
    (hlam : 0 < spec.switchRate) (hC : ∀ k, 0 ≤ C_opt k)
    (hA : 0 < A) (hB : 0 < B)
    (hconv : ∀ k, ∀ᵐ ω ∂(P k), ∀ t > 0,
      σ.accruedCost (world k ω) lookahead c t
        ≤ ENNReal.ofReal
            ((C_opt k + A / Real.sqrt (spec.optimalWindow A B)) * t
              + spec.optimalWindow A B * B)) :
    regimeExpectedCost spec P world σ lookahead c
        ≤ ENNReal.ofReal ((∑ k : Fin K, spec.occupancy k * C_opt k)
            + optimalWindowExcess A B spec.switchRate) ∧
      (∀ W > 0, W ≠ spec.optimalWindow A B →
        optimalWindowExcess A B spec.switchRate
          < windowExcess A B spec.switchRate W) ∧
      Tendsto (fun lam => optimalWindowExcess A B lam)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hWpos : 0 < spec.optimalWindow A B := optimalWindow_pos hA hB hlam
  have htrade := finiteWindow_regime_tradeoff spec hC hA.le hB.le hWpos hconv
  rw [RegimeSpec.optimalWindow, windowExcess_at_optimalWindow hA hB hlam] at htrade
  exact ⟨htrade,
    fun W hW hne => optimalWindow_strictly_minimizes hA hB hlam hW hne,
    tendsto_optimalWindowExcess_zero hB.le⟩

/-- **Strict separation: finite-window `W*(spec.switchRate)` beats any
frozen calm-buffer learner** as soon as the `O(spec.switchRate ^ (1 / 3))`
optimal window excess lies below the irreducible `Ω(1)` frozen stress penalty
`occupancy k_s * frozenMissExcess c ρ_eff p_stress p_opt`. -/
theorem finiteWindow_beats_frozen
    {m : StreamingWorld.Told H R} {K : ℕ} (spec : RegimeSpec m K)
    {Ω : Fin K → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {world : ∀ k, Ω k → World H R}
    {σ_win σ_frz : CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {C_opt : Fin K → ℝ}
    {k_s : Fin K} {A B ρ_eff p_stress p_opt : ℝ}
    (hlam : 0 < spec.switchRate) (hC : ∀ k, 0 ≤ C_opt k)
    (hA : 0 < A) (hB : 0 < B)
    (hπ : 0 < spec.occupancy k_s) (hwM : 0 < (c.missed : ℝ))
    (hρ : 0 < ρ_eff) (hp : p_opt < p_stress)
    (hsmall : optimalWindowExcess A B spec.switchRate
      < spec.occupancy k_s * frozenMissExcess c ρ_eff p_stress p_opt)
    (hwin : ∀ k, ∀ᵐ ω ∂(P k), ∀ t > 0,
      σ_win.accruedCost (world k ω) lookahead c t
        ≤ ENNReal.ofReal
            ((C_opt k + A / Real.sqrt (spec.optimalWindow A B)) * t
              + spec.optimalWindow A B * B))
    (hfloor : ∀ k, ∀ᵐ ω ∂(P k), ∀ t > 0,
      ENNReal.ofReal (C_opt k * t) ≤ σ_frz.accruedCost (world k ω) lookahead c t)
    (hfrozen : ∀ᵐ ω ∂(P k_s), ∀ t > 0,
      ENNReal.ofReal ((C_opt k_s + frozenMissExcess c ρ_eff p_stress p_opt) * t)
        ≤ σ_frz.accruedCost (world k_s ω) lookahead c t) :
    regimeExpectedCost spec P world σ_win lookahead c
      < regimeExpectedCost spec P world σ_frz lookahead c := by
  have h1 := (optimalWindow_scales_with_switchRate spec hlam hC hA hB hwin).1
  have h2 := (frozen_fails_regime_switch spec hC hπ hwM hρ hp hfloor hfrozen).2
  have hbase_nn : 0 ≤ ∑ k : Fin K, spec.occupancy k * C_opt k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (spec.occupancy_nonneg k) (hC k)
  have hlt : ENNReal.ofReal ((∑ k : Fin K, spec.occupancy k * C_opt k)
        + optimalWindowExcess A B spec.switchRate)
      < ENNReal.ofReal ((∑ k : Fin K, spec.occupancy k * C_opt k)
        + spec.occupancy k_s * frozenMissExcess c ρ_eff p_stress p_opt) := by
    rw [ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos hbase_nn (mul_pos hπ (frozenMissExcess_pos hwM hρ hp)))]
    linarith
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)

/-- **Two-regime calm ↔ stress separation corollary:**
in a two-state Markov switching deployment (`RegimeSpec.twoRegime calm stress
switchRate lamCS lamSC`), a finite sliding-window solution calibrated directly
with `optimalWindow A B switchRate` strictly beats any frozen calm-buffer
learner whenever `optimalWindowExcess A B switchRate` lies below the stationary
stress occupancy `lamCS / (lamCS + lamSC)` times
`frozenMissExcess c ρ_eff p_stress p_opt`. -/
theorem twoRegime_finiteWindow_beats_frozen
    {m : StreamingWorld.Told H R}
    (calm stress : StreamingWorld.Member m) {switchRate lamCS lamSC : ℝ}
    (hCS0 : 0 < lamCS) (hCS : lamCS ≤ switchRate)
    (hSC0 : 0 < lamSC) (hSC : lamSC ≤ switchRate)
    {Ω : Fin 2 → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {world : ∀ k, Ω k → World H R}
    {σ_win σ_frz : CodedSolution H R Msg}
    {lookahead : ℕ+} {c : Weights} {C_opt : Fin 2 → ℝ}
    {A B ρ_eff p_stress p_opt : ℝ}
    (hC : ∀ k, 0 ≤ C_opt k) (hA : 0 < A) (hB : 0 < B)
    (hwM : 0 < (c.missed : ℝ)) (hρ : 0 < ρ_eff) (hp : p_opt < p_stress)
    (hsmall : optimalWindowExcess A B switchRate
      < (lamCS / (lamCS + lamSC)) * frozenMissExcess c ρ_eff p_stress p_opt)
    (hwin : ∀ k, ∀ᵐ ω ∂(P k), ∀ t > 0,
      σ_win.accruedCost (world k ω) lookahead c t
        ≤ ENNReal.ofReal
            ((C_opt k + A / Real.sqrt (optimalWindow A B switchRate)) * t
              + optimalWindow A B switchRate * B))
    (hfloor : ∀ k, ∀ᵐ ω ∂(P k), ∀ t > 0,
      ENNReal.ofReal (C_opt k * t) ≤ σ_frz.accruedCost (world k ω) lookahead c t)
    (hfrozen : ∀ᵐ ω ∂(P 1), ∀ t > 0,
      ENNReal.ofReal ((C_opt 1 + frozenMissExcess c ρ_eff p_stress p_opt) * t)
        ≤ σ_frz.accruedCost (world 1 ω) lookahead c t) :
    let spec := RegimeSpec.twoRegime calm stress switchRate lamCS lamSC hCS0 hCS hSC0 hSC
    regimeExpectedCost spec P world σ_win lookahead c
      < regimeExpectedCost spec P world σ_frz lookahead c := by
  intro spec
  have hlam : 0 < spec.switchRate := lt_of_lt_of_le hCS0 hCS
  have hπ : 0 < spec.occupancy 1 :=
    RegimeSpec.twoRegime_stress_occupancy_pos hCS0 hCS hSC0 hSC
  have hsmall' : optimalWindowExcess A B spec.switchRate
      < spec.occupancy 1 * frozenMissExcess c ρ_eff p_stress p_opt := by
    simpa [spec, RegimeSpec.twoRegime] using hsmall
  exact finiteWindow_beats_frozen spec hlam hC hA hB hπ hwM hρ hp hsmall'
    hwin hfloor hfrozen

end FiniteWindowRegimes

/-! ## 6. Concrete uniform calibration check (no deployment-type branching) -/

/-- **Uniform calibration from `switchRate` alone:**
for any two regime-switching rates `0 < lam₁ < lam₂` (for example, a quiet
wired deployment versus a volatile wireless calm ↔ stress deployment), the
single branch-free formula `optimalWindow A B lam = (A / (2 * lam * B)) ^
(2 / 3)` satisfies:
1. exact `(lam₂ / lam₁) ^ (2 / 3)` window-length ratio,
2. strictly shorter window under higher switch rate (`W*(lam₂) < W*(lam₁)`),
3. exact `(lam₂ / lam₁) ^ (1 / 3)` optimal excess ratio,
4. simultaneous global optimality in both deployments without any wired-vs-
   wireless conditional branch. -/
theorem regimeSwitchRate_calibrates_window
    {lam₁ lam₂ A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (h1 : 0 < lam₁) (h12 : lam₁ < lam₂) :
    optimalWindow A B lam₁ / optimalWindow A B lam₂
        = (lam₂ / lam₁) ^ ((2 : ℝ) / 3) ∧
      optimalWindow A B lam₂ < optimalWindow A B lam₁ ∧
      optimalWindowExcess A B lam₂ / optimalWindowExcess A B lam₁
        = (lam₂ / lam₁) ^ ((1 : ℝ) / 3) ∧
      (∀ W > 0, optimalWindowExcess A B lam₁ ≤ windowExcess A B lam₁ W) ∧
      (∀ W > 0, optimalWindowExcess A B lam₂ ≤ windowExcess A B lam₂ W) := by
  have h2 : 0 < lam₂ := lt_trans h1 h12
  have hratio_W : optimalWindow A B lam₁ / optimalWindow A B lam₂
      = (lam₂ / lam₁) ^ ((2 : ℝ) / 3) := by
    unfold optimalWindow
    have hnum1 : 0 < A / (2 * lam₁ * B) := div_pos hA (by positivity)
    have hnum2 : 0 < A / (2 * lam₂ * B) := div_pos hA (by positivity)
    rw [← Real.div_rpow hnum1.le hnum2.le]
    congr 1
    have hAne : A ≠ 0 := hA.ne'
    have hBne : B ≠ 0 := hB.ne'
    have h1ne : lam₁ ≠ 0 := h1.ne'
    have h2ne : lam₂ ≠ 0 := h2.ne'
    field_simp [hAne, hBne, h1ne, h2ne]
  have hlt_W : optimalWindow A B lam₂ < optimalWindow A B lam₁ := by
    have hW2 : 0 < optimalWindow A B lam₂ := optimalWindow_pos hA hB h2
    have hgt1 : 1 < lam₂ / lam₁ := (one_lt_div h1).mpr h12
    have hrpow : 1 < (lam₂ / lam₁) ^ ((2 : ℝ) / 3) :=
      Real.one_lt_rpow hgt1 (by norm_num)
    rw [← hratio_W] at hrpow
    exact (one_lt_div hW2).mp hrpow
  have hratio_E :
      optimalWindowExcess A B lam₂ / optimalWindowExcess A B lam₁
        = (lam₂ / lam₁) ^ ((1 : ℝ) / 3) := by
    unfold optimalWindowExcess
    have hcpos : 0 < (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) := by
      have h2_23 : 0 < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
      have hA_23 : 0 < A ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hA _
      positivity
    rw [mul_div_mul_left _ _ hcpos.ne',
      ← Real.div_rpow (mul_pos hB h2).le (mul_pos hB h1).le,
      mul_div_mul_left _ _ hB.ne']
  exact ⟨hratio_W, hlt_W, hratio_E,
    fun W hW => optimalWindow_minimizes hA hB h1 hW,
    fun W hW => optimalWindow_minimizes hA hB h2 hW⟩

/-- `RegimeSpec` specialization of `regimeSwitchRate_calibrates_window`. -/
theorem RegimeSpec.calibrates_window
    {m₁ m₂ : StreamingWorld.Told H R} {K₁ K₂ : ℕ}
    (spec₁ : RegimeSpec m₁ K₁) (spec₂ : RegimeSpec m₂ K₂) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (h1 : 0 < spec₁.switchRate) (h12 : spec₁.switchRate < spec₂.switchRate) :
    spec₁.optimalWindow A B / spec₂.optimalWindow A B
        = (spec₂.switchRate / spec₁.switchRate) ^ ((2 : ℝ) / 3) ∧
      spec₂.optimalWindow A B < spec₁.optimalWindow A B ∧
      optimalWindowExcess A B spec₂.switchRate / optimalWindowExcess A B spec₁.switchRate
        = (spec₂.switchRate / spec₁.switchRate) ^ ((1 : ℝ) / 3) ∧
      (∀ W > 0, optimalWindowExcess A B spec₁.switchRate
        ≤ windowExcess A B spec₁.switchRate W) ∧
      (∀ W > 0, optimalWindowExcess A B spec₂.switchRate
        ≤ windowExcess A B spec₂.switchRate W) :=
  regimeSwitchRate_calibrates_window hA hB h1 h12

/-! ## 7. Genuine mid-run spliced regime switching on one non-stationary world -/

section SplicedWorld

/-! ### 7.1 Spliced non-stationary network and world construction -/

/-- Spliced non-stationary network: messages sent strictly before `T_sw`
traverse `net₁`, while messages sent at or after `T_sw` traverse `net₂`. -/
def spliceNetworkAt (net₁ net₂ : Network H) (T_sw : Time) : Network H where
  deliver i j s q := if s < T_sw then net₁.deliver i j s q else net₂.deliver i j s q
  reach i j s q := if s < T_sw then net₁.reach i j s q else net₂.reach i j s q
  reach_mem i j s q a h := by
    by_cases hs : s < T_sw
    · simp only [hs, ite_true] at h ⊢
      exact net₁.reach_mem i j s q a h
    · simp only [hs, ite_false] at h ⊢
      exact net₂.reach_mem i j s q a h

theorem spliceNetworkAt_deliver_lt (net₁ net₂ : Network H) (T_sw : Time)
    (i j : H) {s : Time} (hs : s < T_sw) (q : ℕ) :
    (spliceNetworkAt net₁ net₂ T_sw).deliver i j s q = net₁.deliver i j s q :=
  ite_eq_left hs

theorem spliceNetworkAt_deliver_ge (net₁ net₂ : Network H) (T_sw : Time)
    (i j : H) {s : Time} (hs : T_sw ≤ s) (q : ℕ) :
    (spliceNetworkAt net₁ net₂ T_sw).deliver i j s q = net₂.deliver i j s q :=
  ite_eq_right (not_lt.mpr hs)

theorem spliceNetworkAt_reach_lt (net₁ net₂ : Network H) (T_sw : Time)
    (i j : H) {s : Time} (hs : s < T_sw) (q : ℕ) :
    (spliceNetworkAt net₁ net₂ T_sw).reach i j s q = net₁.reach i j s q :=
  ite_eq_left hs

theorem spliceNetworkAt_reach_ge (net₁ net₂ : Network H) (T_sw : Time)
    (i j : H) {s : Time} (hs : T_sw ≤ s) (q : ℕ) :
    (spliceNetworkAt net₁ net₂ T_sw).reach i j s q = net₂.reach i j s q :=
  ite_eq_right (not_lt.mpr hs)

/-- **Single non-stationary spliced world**: keeps `rate`, `sender`, `host`,
`hosts`, `clock`, `source`, `speaker`, and `target` continuous from `w₁`,
while switching the network from `w₁.network` (sent at `t < T_sw`) to `net₂`
(sent at `t ≥ T_sw`). -/
def spliceWorldAt (w₁ : World H R) (net₂ : Network H) (T_sw : Time) : World H R where
  rate := w₁.rate
  rate_pos := w₁.rate_pos
  sender := w₁.sender
  host := w₁.host
  hosts := w₁.hosts
  clock := w₁.clock
  source := w₁.source
  speaker := w₁.speaker
  network := spliceNetworkAt w₁.network net₂ T_sw
  target := w₁.target

/-- Convenience wrapper splicing `w₂.network` into base world `w₁` at `T_sw`. -/
abbrev splicedNetworkWorld (w₁ w₂ : World H R) (T_sw : Time) : World H R :=
  spliceWorldAt w₁ w₂.network T_sw

/-- Every message sent before `T_sw` is delivered identically in `w₁` and
`spliceWorldAt w₁ net₂ T_sw`, while every message sent at or after `T_sw` is
either dropped or handled strictly after `T_sw` in both worlds. -/
theorem spliceWorldAt_networkSameBefore (w₁ : World H R) (net₂ : Network H)
    (T_sw : Time) :
    World.NetworkSameBefore T_sw w₁ (spliceWorldAt w₁ net₂ T_sw) := by
  intro i j t q
  by_cases ht : t < T_sw
  · left
    refine ⟨?_, fun _ _ => ?_⟩
    · exact (spliceNetworkAt_deliver_lt w₁.network net₂ T_sw i j ht q).symm
    · exact (spliceNetworkAt_reach_lt w₁.network net₂ T_sw i j ht q).symm
  · right
    have hge : T_sw ≤ t := not_lt.mp ht
    refine ⟨fun a₁ ha₁ => le_trans hge (w₁.network.after i j t q a₁ ha₁).le,
      fun a₂ ha₂ => le_trans hge
        ((spliceWorldAt w₁ net₂ T_sw).network.after i j t q a₂ ha₂).le⟩

/-! ### 7.2 Pre-switch causality (`plays_spliceWorldAt_eq_before`) -/

section PreSwitchCausality

variable [DecidableEq H]

/-- Up to every step before `T_sw`, the states of an uncoded solution on `w₁`
and `spliceWorldAt w₁ net₂ T_sw` agree before `T_sw`. -/
theorem _root_.Unisono.Spec.Solution.states_spliceWorldAt_agreesBefore
    (σ : Solution H R Msg) (w₁ : World H R) (net₂ : Network H) (T_sw : Time)
    (lookahead : ℕ+) (n : ℕ)
    (hT : ∀ j < n, σ.eventTime w₁ lookahead j < T_sw) :
    (σ.states w₁ lookahead n).AgreesBefore T_sw
      (σ.states (spliceWorldAt w₁ net₂ T_sw) lookahead n) :=
  σ.agreesBefore_states (w₁ := w₁) (w₂ := spliceWorldAt w₁ net₂ T_sw)
    rfl rfl rfl (World.SourceHandedSameBefore.of_eq rfl)
    (World.SpeakerAskedSameBefore.of_eq rfl) rfl
    (spliceWorldAt_networkSameBefore w₁ net₂ T_sw) lookahead n hT

/-- **Causality before the switch (uncoded solutions):** every uncoded solution
produces identical playback on `spliceWorldAt w₁ net₂ T_sw` and `w₁` for every
output sample of every playback block requested strictly before `T_sw`. -/
theorem _root_.Unisono.Spec.Solution.plays_spliceWorldAt_eq_before
    (σ : Solution H R Msg) (w₁ : World H R) (net₂ : Network H) (T_sw : Time)
    (lookahead : ℕ+) {r : Fin R} {b k : ℕ}
    (hb : (w₁.speaker r).asked b < T_sw) (hk : k ∈ (w₁.speaker r).block b) :
    σ.plays (spliceWorldAt w₁ net₂ T_sw) lookahead r k = σ.plays w₁ lookahead r k :=
  σ.plays_eq_of_agreesBefore (w₁ := w₁) (w₂ := spliceWorldAt w₁ net₂ T_sw)
    rfl rfl rfl (World.SourceHandedSameBefore.of_eq rfl)
    rfl rfl (spliceWorldAt_networkSameBefore w₁ net₂ T_sw) lookahead hb hk

/-- **Causality before the switch (coded solutions):** every causal coded
solution produces identical playback on `spliceWorldAt w₁ net₂ T_sw` and `w₁`
for every output sample of every playback block requested strictly before
`T_sw`. -/
theorem plays_spliceWorldAt_eq_before
    (τ : CodedSolution H R Msg) (w₁ : World H R) (net₂ : Network H) (T_sw : Time)
    (lookahead : ℕ+) {r : Fin R} {b k : ℕ}
    (hb : (w₁.speaker r).asked b < T_sw) (hk : k ∈ (w₁.speaker r).block b) :
    τ.plays (spliceWorldAt w₁ net₂ T_sw) lookahead r k = τ.plays w₁ lookahead r k := by
  rw [← τ.toUncoded_plays_eq (spliceWorldAt w₁ net₂ T_sw) lookahead,
    ← τ.toUncoded_plays_eq w₁ lookahead]
  exact (τ.toUncoded lookahead).plays_spliceWorldAt_eq_before w₁ net₂ T_sw
    lookahead hb hk

end PreSwitchCausality

/-! ### 7.3 Honest post-switch stall lower bound on `P₁.prod P₂` -/

/-- A playback keeps speaker `r`'s playout buffer (age from frame capture to
playback) at most `L_calm` on all output samples leaving at or after `T_sw`. -/
def PostSwitchBufferBounded (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r : Fin R) (T_sw L_calm : ℝ) : Prop :=
  ∀ k x, T_sw ≤ (w.speaker r).out k → plays r k = some x →
    (w.speaker r).out k - w.source.capture ⌊x⌋₊ ≤ L_calm

/-- Excess stall samples forced on a remote speaker whose post-switch buffer
stays at most `L_calm`, whenever a post-switch quiet disturbance of duration
at least `D` occurs inside an `ℓ`-second cell (`0 < ℓ < D`), under step bound
`u < 1`. -/
def postSwitchStallSamples (m : StreamingWorld.Told H R) (u L_calm D ℓ : ℝ) : ℝ :=
  let κ := m.clockTolerance
  let s := 1 - u
  max (m.rate * s * Real.exp (-κ) * (D - ℓ)
      - m.rate * Real.exp κ * L_calm - Real.exp (2 * κ) - 3 * s) 0

/-- Post-switch stall cost rate lower bound driven by a compound-Poisson
episode process `(rate, law)` at threshold `D > 0` with cell width `ℓ ∈ (0, D)`,
when the solution's post-switch buffer stays at most `L_calm`. -/
def postSwitchEpisodeFloor (m : StreamingWorld.Told H R) (rate : ℝ) (law : Measure ℝ)
    (c : Weights) (u L_calm D ℓ : ℝ) : ℝ≥0∞ :=
  let s := 1 - u
  let wEff := min (c.missed : ℝ) ((c.discontinuities : ℝ) / s)
  (R : ℝ≥0∞)⁻¹
    * ENNReal.ofReal (wEff * postSwitchStallSamples m u L_calm D ℓ / D)
    * GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D)

/-- Post-switch stall cost rate lower bound driven by post-switch regime `f₂`'s
burst-outage tail on `(m.sender, m.host r)` at threshold `D > 0`. -/
def postSwitchOutageFloor (m : StreamingWorld.Told H R) (f₂ : StreamingWorld.Member m)
    (c : Weights) (r : Fin R) (u L_calm D ℓ : ℝ) : ℝ≥0∞ :=
  postSwitchEpisodeFloor m (f₂.outageRate m.sender (m.host r))
    (f₂.outageLength m.sender (m.host r)) c u L_calm D ℓ

/-- Post-switch stall cost rate lower bound driven by post-switch regime `f₂`'s
link-pause delay tail on `(m.sender, m.host r)` at threshold `D > 0`. -/
def postSwitchLinkPauseFloor (m : StreamingWorld.Told H R) (f₂ : StreamingWorld.Member m)
    (c : Weights) (r : Fin R) (u L_calm D ℓ : ℝ) : ℝ≥0∞ :=
  postSwitchEpisodeFloor m (f₂.linkPauseRate m.sender (m.host r))
    (f₂.linkPauseLength m.sender (m.host r)) c u L_calm D ℓ

theorem postSwitchStallSamples_nonneg (m : StreamingWorld.Told H R)
    (u L_calm D ℓ : ℝ) : 0 ≤ postSwitchStallSamples m u L_calm D ℓ :=
  le_max_right _ _

theorem postSwitchStallSamples_pos {m : StreamingWorld.Told H R} {u L_calm D ℓ : ℝ}
    (hgap : m.rate * Real.exp m.clockTolerance * L_calm
        + Real.exp (2 * m.clockTolerance) + 3 * (1 - u)
      < m.rate * (1 - u) * Real.exp (-m.clockTolerance) * (D - ℓ)) :
    0 < postSwitchStallSamples m u L_calm D ℓ := by
  unfold postSwitchStallSamples
  exact lt_max_of_lt_left (by linarith)

/-- Single-jump lower bound on `postSwitchEpisodeFloor`, exhibiting the exact
dependence on `rate * ℓ * exp (-rate * ℓ) * law (Set.Ici D)`. -/
theorem postSwitchEpisodeFloor_ge_singleJump (m : StreamingWorld.Told H R)
    {rate : ℝ} (hrate : 0 ≤ rate) {law : Measure ℝ} [IsProbabilityMeasure law]
    (hlaw_pos : law (Set.Iic 0) = 0) (c : Weights) {u L_calm D ℓ : ℝ}
    (hD : 0 < D) (hℓ : 0 ≤ ℓ) :
    let s := 1 - u
    let wEff := min (c.missed : ℝ) ((c.discontinuities : ℝ) / s)
    (R : ℝ≥0∞)⁻¹
      * ENNReal.ofReal (wEff * postSwitchStallSamples m u L_calm D ℓ / D)
      * (ENNReal.ofReal (Real.exp (-(rate * ℓ)) * (rate * ℓ)) * law (Set.Ici D))
      ≤ postSwitchEpisodeFloor m rate law c u L_calm D ℓ := by
  unfold postSwitchEpisodeFloor
  refine mul_le_mul_right ?_ _
  have h1 := StreamingWorld.lintegral_pauseLaw_Ioi_ge_one
    (Real.toNNReal (rate * ℓ)) hlaw_pos ((Set.Ici D).indicator (1 : ℝ → ℝ≥0∞))
  have hnn : 0 ≤ rate * ℓ := mul_nonneg hrate hℓ
  have hcoe : (Real.toNNReal (rate * ℓ) : ℝ) = rate * ℓ := Real.coe_toNNReal _ hnn
  rw [hcoe, lintegral_indicator_one measurableSet_Ici] at h1
  have h2 : ∫⁻ x in Set.Ioi (0 : ℝ), (Set.Ici D).indicator (1 : ℝ → ℝ≥0∞) x
        ∂(GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law)
      ≤ GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D) := by
    calc ∫⁻ x in Set.Ioi (0 : ℝ), (Set.Ici D).indicator (1 : ℝ → ℝ≥0∞) x
          ∂(GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law)
        ≤ ∫⁻ x, (Set.Ici D).indicator (1 : ℝ → ℝ≥0∞) x
            ∂(GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law) :=
          setLIntegral_le_lintegral _ _
      _ = GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D) :=
          lintegral_indicator_one measurableSet_Ici
  have _ := hD
  exact h1.trans h2

/-- Strict positivity of `postSwitchEpisodeFloor` whenever both missed-sample
and discontinuity weights are positive, `rate > 0`, `law (Set.Ici D) > 0`, and
`D - ℓ` exceeds the calm buffer plus clock/step margin. -/
theorem postSwitchEpisodeFloor_pos {m : StreamingWorld.Told H R}
    {rate : ℝ} (hrate : 0 < rate) {law : Measure ℝ} [IsProbabilityMeasure law]
    (hlaw_pos : law (Set.Iic 0) = 0) {c : Weights}
    (hwM : 0 < (c.missed : ℝ)) (hwD : 0 < (c.discontinuities : ℝ))
    {u L_calm D ℓ : ℝ} (hu1 : u < 1) (hD : 0 < D) (hℓ : 0 < ℓ)
    (htail : 0 < law (Set.Ici D))
    (hgap : m.rate * Real.exp m.clockTolerance * L_calm
        + Real.exp (2 * m.clockTolerance) + 3 * (1 - u)
      < m.rate * (1 - u) * Real.exp (-m.clockTolerance) * (D - ℓ)) :
    0 < postSwitchEpisodeFloor m rate law c u L_calm D ℓ := by
  have hs : 0 < 1 - u := sub_pos.mpr hu1
  have hwEff : 0 < min (c.missed : ℝ) ((c.discontinuities : ℝ) / (1 - u)) :=
    lt_min hwM (div_pos hwD hs)
  have hst : 0 < postSwitchStallSamples m u L_calm D ℓ := postSwitchStallSamples_pos hgap
  have hR_inv : (0 : ℝ≥0∞) < (R : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top R)
  have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal
      (min (c.missed : ℝ) ((c.discontinuities : ℝ) / (1 - u))
        * postSwitchStallSamples m u L_calm D ℓ / D) :=
    ENNReal.ofReal_pos.mpr (div_pos (mul_pos hwEff hst) hD)
  have h2 : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-(rate * ℓ)) * (rate * ℓ)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (mul_pos hrate hℓ))
  exact lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.mul_pos hR_inv.ne' h1.ne').ne' (ENNReal.mul_pos h2.ne' htail.ne').ne')
    (postSwitchEpisodeFloor_ge_singleJump m hrate.le hlaw_pos c hD hℓ.le)

/-- Strict positivity of `postSwitchOutageFloor` driven by `f₂`'s outage rate
and outage-duration tail above `D`. -/
theorem postSwitchOutageFloor_pos {m : StreamingWorld.Told H R}
    (f₂ : StreamingWorld.Member m) {c : Weights} (r : Fin R)
    (hwM : 0 < (c.missed : ℝ)) (hwD : 0 < (c.discontinuities : ℝ))
    {u L_calm D ℓ : ℝ} (hu1 : u < 1) (hD : 0 < D) (hℓ : 0 < ℓ)
    (hrate : 0 < f₂.outageRate m.sender (m.host r))
    (htail : 0 < f₂.outageLength m.sender (m.host r) (Set.Ici D))
    (hgap : m.rate * Real.exp m.clockTolerance * L_calm
        + Real.exp (2 * m.clockTolerance) + 3 * (1 - u)
      < m.rate * (1 - u) * Real.exp (-m.clockTolerance) * (D - ℓ)) :
    0 < postSwitchOutageFloor m f₂ c r u L_calm D ℓ := by
  have _ : IsProbabilityMeasure (f₂.outageLength m.sender (m.host r)) :=
    f₂.outageLength_prob m.sender (m.host r)
  exact postSwitchEpisodeFloor_pos hrate (f₂.outageLength_pos m.sender (m.host r))
    hwM hwD hu1 hD hℓ htail hgap

/-- Strict positivity of `postSwitchLinkPauseFloor` driven by `f₂`'s link-pause
rate and pause-duration tail above `D`. -/
theorem postSwitchLinkPauseFloor_pos {m : StreamingWorld.Told H R}
    (f₂ : StreamingWorld.Member m) {c : Weights} (r : Fin R)
    (hwM : 0 < (c.missed : ℝ)) (hwD : 0 < (c.discontinuities : ℝ))
    {u L_calm D ℓ : ℝ} (hu1 : u < 1) (hD : 0 < D) (hℓ : 0 < ℓ)
    (hrate : 0 < f₂.linkPauseRate m.sender (m.host r))
    (htail : 0 < f₂.linkPauseLength m.sender (m.host r) (Set.Ici D))
    (hgap : m.rate * Real.exp m.clockTolerance * L_calm
        + Real.exp (2 * m.clockTolerance) + 3 * (1 - u)
      < m.rate * (1 - u) * Real.exp (-m.clockTolerance) * (D - ℓ)) :
    0 < postSwitchLinkPauseFloor m f₂ c r u L_calm D ℓ := by
  have _ : IsProbabilityMeasure (f₂.linkPauseLength m.sender (m.host r)) :=
    f₂.linkPauseLength_prob m.sender (m.host r)
  exact postSwitchEpisodeFloor_pos hrate (f₂.linkPauseLength_pos m.sender (m.host r))
    hwM hwD hu1 hD hℓ htail hgap

section PostSwitchLowerProof

variable [DecidableEq H]

private theorem exists_mem_playback_block (d : PlaybackDevice) (k : ℕ) :
    ∃ b, k ∈ d.block b := by
  classical
  have hm := d.first_strictMono
  have hex : ∃ b, k < d.first (b + 1) :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hm.id_le (k + 1))⟩
  refine ⟨Nat.find hex, ?_⟩
  have hspec := Nat.find_spec hex
  unfold PlaybackDevice.block
  rw [List.mem_range'_1]
  constructor
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, d.first_zero]; exact Nat.zero_le k
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel hpos] at hmin
      exact not_lt.mp hmin
  · have := (hm (Nat.lt_succ_self (Nat.find hex))).le
    omega

private theorem le_of_out_le_quiet_world (σ : Solution H R Msg) (w : World H R)
    (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = w.sender ∨ dst = w.sender)
    {r : Fin R} (hr : w.host r ≠ w.sender) {t₀ e : Time}
    (hquiet : ∀ u q a, t₀ ≤ u → w.network.deliver w.sender (w.host r) u q = some a → e ≤ a)
    {c : ℕ} (hc : t₀ ≤ w.source.handed c) {k : ℕ} (hk : (w.speaker r).out k ≤ e)
    {x : ℝ} (hplay : σ.plays w lookahead r k = some x) :
    x ≤ (w.source.first c : ℝ) - ((lookahead : ℕ) : ℝ) := by
  classical
  let E : H → Time → Time := fun h T => if h = w.host r then quietBound t₀ e T else T
  have hE : ∀ h u q a, w.network.deliver w.sender h u q = some a → ∀ T ≤ u, E h T ≤ a := by
    intro h u q a ha T hT
    have hafter : u < a := w.network.after _ _ _ _ _ ha
    by_cases hh : h = w.host r
    · simp only [E, hh, ite_true]
      subst hh
      unfold quietBound
      split_ifs with h1
      · linarith
      · exact max_le (by linarith) (hquiet u q a ((not_lt.mp h1).trans hT) ha)
    · simp only [E, hh, ite_false]; linarith
  have hle : ∀ h T, T ≤ E h T := fun h T => by
    by_cases hh : h = w.host r
    · simp only [E, hh, ite_true]; exact le_quietBound t₀ e T
    · simp only [E, hh, ite_false]; exact le_rfl
  have hmono : ∀ h, Monotone (E h) := fun h => by
    by_cases hh : h = w.host r
    · simp only [E, hh, ite_true]; exact quietBound_mono t₀ e
    · simp only [E, hh, ite_false]; exact monotone_id
  obtain ⟨b, hkb⟩ := exists_mem_playback_block (w.speaker r) k
  have hasked_lt : (w.speaker r).asked b < (w.speaker r).out k :=
    σ.asked_lt_out_of_plays w lookahead hkb hplay
  have hcE : (w.speaker r).asked b ≤ E (w.host r) (w.source.handed c) := by
    simp only [E, ite_true]
    exact (hasked_lt.le.trans hk).trans (le_quietBound_of_le hc)
  have hk_lt : k < (w.speaker r).first (b + 1) := by
    unfold PlaybackDevice.block at hkb
    rw [List.mem_range'_1] at hkb
    have := ((w.speaker r).first_strictMono (Nat.lt_succ_self b)).le
    omega
  exact σ.le_of_plays_before_earliest w lookahead hE hle hmono hframes hr hcE hk_lt hplay

omit [DecidableEq H] in
private theorem draw_released_le_observed {m : StreamingWorld.Told H R}
    {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R} (hd : d.Regular f)
    (i j : H) (u : Time) (q : ℕ) :
    d.released i j u ≤ d.observed f i j u q := by
  have hrx : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j u q) := hd.rxJitter_nonneg j _
  have harr_le : d.arrivesAtRx f i j u q ≤ d.reaches f i j u q := by
    unfold StreamingWorld.Draw.reaches; linarith
  have hobs := harr_le.trans (hd.reaches_le_observed i j u q)
  have hsp : 0 ≤ d.split i j * f.roundTrip i j :=
    mul_nonneg (hd.split_mem i j).1.le (f.roundTrip_pos i j).le
  have hjit : 0 ≤ d.jitter i j (d.released i j u) := hd.jitter_nonneg i j _
  have hsb : 0 ≤ f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i u) :=
    mul_nonneg (f.stormCoupling_nonneg i j) (StreamingWorld.backlog_nonneg _ _)
  have hchb : 0 ≤ f.channelCoupling i j
      * GenerativeWorld.backlog d.channelStorm (d.channelTime f i u) :=
    mul_nonneg (f.channelCoupling_nonneg i j) (StreamingWorld.backlog_nonneg _ _)
  have hjs : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i u)
          then f.stormJitterFactor i j else 0)
        + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i u)
          then f.channelJitterFactor i j else 0))
      * d.jitter i j (d.released i j u) := by
    refine mul_nonneg ?_ hjit
    have hsf : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i u)
        then f.stormJitterFactor i j else 0 := by
      split_ifs
      · exact f.stormJitterFactor_nonneg i j
      · exact le_rfl
    have hcf : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i u)
        then f.channelJitterFactor i j else 0 := by
      split_ifs
      · exact f.channelJitterFactor_nonneg i j
      · exact le_rfl
    linarith
  have htx : 0 ≤ d.txJitter i (d.leaves i u) := hd.txJitter_nonneg i _
  have hpkt : 0 ≤ d.pktJitter i j q := hd.pktJitter_nonneg i j q
  unfold StreamingWorld.Draw.arrivesAtRx at hobs
  dsimp only at hobs
  linarith

omit [DecidableEq H] in
private theorem quiet_of_outage_interval {m : StreamingWorld.Told H R}
    {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) {i j : H}
    (hout_tame : GenerativeWorld.Tame (d.outage i j))
    {a b D : Time} (hab : a ≤ b) (hinc : D ≤ d.outage i j b - d.outage i j a) :
    ∀ u q arr, b ≤ u → d.delivery f i j u q = some arr → a + D ≤ arr := by
  intro u q arr hu ha
  classical
  unfold StreamingWorld.Draw.delivery at ha
  split_ifs at ha with hlost
  have ha_eq : d.observed f i j u q = arr := Option.some.inj ha
  rw [← ha_eq]
  have hbk0 : GenerativeWorld.backlog (d.outage i j) (d.released i j u) ≤ 0 := by
    by_contra hpos
    exact hlost (Or.inl (not_le.mp hpos))
  have hrel_ge : b ≤ d.released i j u := by
    have h1 := hd.hostBacklog_nonneg i u
    have h2 := hd.linkBacklog_nonneg i j (d.leaves i u)
    unfold StreamingWorld.Draw.released StreamingWorld.Draw.leaves at h2 ⊢
    linarith
  have hbk_is := GenerativeWorld.isBacklog_backlog hout_tame (hs.outage_monotone i j)
    (d.released i j u)
  have hbk_ge : d.outage i j (d.released i j u) - d.outage i j a - (d.released i j u - a)
      ≤ GenerativeWorld.backlog (d.outage i j) (d.released i j u) :=
    hbk_is.1 ⟨a, hab.trans hrel_ge, rfl⟩
  have hmono := hs.outage_monotone i j hrel_ge
  have hobs := draw_released_le_observed hd i j u q
  linarith

omit [DecidableEq H] in
private theorem quiet_of_linkPaused_interval {m : StreamingWorld.Told H R}
    {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Regular f) {i j : H} {a b D : Time} (hab : a ≤ b)
    (hinc : D ≤ d.linkPaused i j b - d.linkPaused i j a) :
    ∀ u q arr, b ≤ u → d.delivery f i j u q = some arr → a + D ≤ arr := by
  intro u q arr hu ha
  classical
  unfold StreamingWorld.Draw.delivery at ha
  split_ifs at ha
  have ha_eq : d.observed f i j u q = arr := Option.some.inj ha
  rw [← ha_eq]
  have hleaves_ge : b ≤ d.leaves i u := by
    unfold StreamingWorld.Draw.leaves; linarith [hd.hostBacklog_nonneg i u]
  have hbk_is := GenerativeWorld.isBacklog_backlog (hd.linkPaused_tame i j)
    (hd.linkPaused_monotone i j) (d.leaves i u)
  have hbk_ge : d.linkPaused i j (d.leaves i u) - d.linkPaused i j a - (d.leaves i u - a)
      ≤ GenerativeWorld.backlog (d.linkPaused i j) (d.leaves i u) :=
    hbk_is.1 ⟨a, hab.trans hleaves_ge, rfl⟩
  have hmono := hd.linkPaused_monotone i j hleaves_ge
  have hrel : a + D ≤ d.released i j u := by
    unfold StreamingWorld.Draw.released; linarith
  exact hrel.trans (draw_released_le_observed hd i j u q)

omit [DecidableEq H] in
private theorem room_le_of_postSwitchBuffer {m : StreamingWorld.Told H R}
    {f₁ : StreamingWorld.Member m} {d₁ : StreamingWorld.Draw H R} (hd₁ : d₁.Regular f₁)
    {r : Fin R} {t₀ L_calm x₁ : ℝ} {c_blk k₁ : ℕ}
    (hx₁_nn : 0 ≤ x₁) (hx₁_le : x₁ ≤ ((c_blk * m.devBlockSize none : ℕ) : ℝ))
    (hc_lt : d₁.captureAt f₁ (c_blk * m.devBlockSize none)
      < t₀ + Real.exp m.clockTolerance / m.rate)
    (hk₁_ge : t₀ ≤ d₁.outAt f₁ r k₁)
    (hbuf₁ : d₁.outAt f₁ r k₁ - d₁.captureAt f₁ ⌊x₁⌋₊ ≤ L_calm) :
    ((c_blk * m.devBlockSize none : ℕ) : ℝ) - x₁
      ≤ m.rate * Real.exp m.clockTolerance * L_calm + Real.exp (2 * m.clockTolerance) := by
  set κ := m.clockTolerance
  have hfl_le : (⌊x₁⌋₊ : ℝ) ≤ x₁ := Nat.floor_le hx₁_nn
  have hfl_le_cB : ⌊x₁⌋₊ ≤ c_blk * m.devBlockSize none := by
    exact_mod_cast (hfl_le.trans hx₁_le)
  have hcap_lb := (hd₁.deviceTime_sub_bounds none (d₁.timeOf f₁ m.sender f₁.captureStart)
    (a := (⌊x₁⌋₊ : ℝ) / m.rate) (b := ((c_blk * m.devBlockSize none : ℕ) : ℝ) / m.rate)
    (div_le_div_of_nonneg_right (by exact_mod_cast hfl_le_cB) m.rate_pos.le)).1
  change Real.exp (-κ) * (((c_blk * m.devBlockSize none : ℕ) : ℝ) / m.rate
      - (⌊x₁⌋₊ : ℝ) / m.rate)
    ≤ d₁.captureAt f₁ (c_blk * m.devBlockSize none) - d₁.captureAt f₁ ⌊x₁⌋₊ at hcap_lb
  have hdiff_le : ((c_blk * m.devBlockSize none : ℕ) : ℝ) - (⌊x₁⌋₊ : ℝ)
      ≤ m.rate * Real.exp κ
          * (d₁.captureAt f₁ (c_blk * m.devBlockSize none) - d₁.captureAt f₁ ⌊x₁⌋₊) := by
    have hpos : 0 < m.rate * Real.exp κ := mul_pos m.rate_pos (Real.exp_pos _)
    have h1 := mul_le_mul_of_nonneg_left hcap_lb hpos.le
    have hsimp : m.rate * Real.exp κ
          * (Real.exp (-κ) * (((c_blk * m.devBlockSize none : ℕ) : ℝ) / m.rate
              - (⌊x₁⌋₊ : ℝ) / m.rate))
        = ((c_blk * m.devBlockSize none : ℕ) : ℝ) - (⌊x₁⌋₊ : ℝ) := by
      have hexp : Real.exp κ * Real.exp (-κ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc m.rate * Real.exp κ
              * (Real.exp (-κ) * (((c_blk * m.devBlockSize none : ℕ) : ℝ) / m.rate
                  - (⌊x₁⌋₊ : ℝ) / m.rate))
          = (Real.exp κ * Real.exp (-κ))
              * (m.rate * (((c_blk * m.devBlockSize none : ℕ) : ℝ) / m.rate
                  - (⌊x₁⌋₊ : ℝ) / m.rate)) := by ring
        _ = m.rate * (((c_blk * m.devBlockSize none : ℕ) : ℝ) / m.rate
              - (⌊x₁⌋₊ : ℝ) / m.rate) := by rw [hexp, one_mul]
        _ = ((c_blk * m.devBlockSize none : ℕ) : ℝ) - (⌊x₁⌋₊ : ℝ) := by
            field_simp [m.rate_pos.ne']
    linarith
  have hcap_diff : d₁.captureAt f₁ (c_blk * m.devBlockSize none) - d₁.captureAt f₁ ⌊x₁⌋₊
      ≤ L_calm + Real.exp κ / m.rate := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcap_diff
    (mul_nonneg m.rate_pos.le (Real.exp_pos κ).le)
  have hexp2 : m.rate * Real.exp κ * (Real.exp κ / m.rate) = Real.exp (2 * κ) := by
    have hrew : Real.exp (2 * κ) = Real.exp κ * Real.exp κ := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew]; field_simp [m.rate_pos.ne']
  have hexpand : m.rate * Real.exp κ * (L_calm + Real.exp κ / m.rate)
      = m.rate * Real.exp κ * L_calm + m.rate * Real.exp κ * (Real.exp κ / m.rate) := by ring
  rw [hexpand, hexp2] at hmul
  linarith

private theorem quiet_cell_stall_cost_ge {m : StreamingWorld.Told H R}
    {f₁ : StreamingWorld.Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d₁ : StreamingWorld.Draw H R} (hd₁ : d₁.Regular f₁)
    (net₂ : Network H) (T_sw : Time)
    (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} (hr : m.host r ≠ m.sender) {u L_calm a D ℓ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hL : 0 ≤ L_calm)
    (haT : T_sw ≤ a) (hℓ : 0 < ℓ) (_hℓD : ℓ < D)
    (hcap0 : d₁.captureAt f₁ (m.devBlockSize none - 1) < a + ℓ)
    (hout0 : d₁.outAt f₁ r 0 < a + ℓ)
    (hstep : σ.WithinStep (spliceWorldAt (StreamingWorld.drawWorld m f₁ hex d₁ hd₁) net₂ T_sw)
      lookahead u)
    (hbuf : PostSwitchBufferBounded
      (spliceWorldAt (StreamingWorld.drawWorld m f₁ hex d₁ hd₁) net₂ T_sw)
      (σ.plays (spliceWorldAt (StreamingWorld.drawWorld m f₁ hex d₁ hd₁) net₂ T_sw) lookahead)
      r T_sw L_calm)
    (hquiet : ∀ u' q arr, a + ℓ ≤ u' →
      (spliceWorldAt (StreamingWorld.drawWorld m f₁ hex d₁ hd₁) net₂ T_sw).network.deliver
        m.sender (m.host r) u' q = some arr → a + D ≤ arr) :
    let w := spliceWorldAt (StreamingWorld.drawWorld m f₁ hex d₁ hd₁) net₂ T_sw
    let k₀ := StreamingWorld.outSampleFromM m f₁ d₁ r (a + ℓ)
    let K := StreamingWorld.outSampleAfterM m f₁ d₁ r (a + D) - 1
    let wEff := min (c.missed : ℝ) ((c.discontinuities : ℝ) / (1 - u))
    ENNReal.ofReal (wEff * postSwitchStallSamples m u L_calm D ℓ)
      ≤ (c.missed : ℝ≥0∞) * ∑ k ∈ Finset.Ico k₀ (K + 1),
            (missedAt (σ.plays w lookahead r) k : ℝ≥0∞)
        + (c.discontinuities : ℝ≥0∞) * ∑ k ∈ Finset.Ico k₀ K,
            (discontinuityAt (σ.plays w lookahead r) k : ℝ≥0∞) := by
  classical
  dsimp only
  set w₁ := StreamingWorld.drawWorld m f₁ hex d₁ hd₁
  set w := spliceWorldAt w₁ net₂ T_sw
  set plays := σ.plays w lookahead r
  set κ := m.clockTolerance
  set s := 1 - u
  set wEff := min (c.missed : ℝ) ((c.discontinuities : ℝ) / s)
  set k₀ := StreamingWorld.outSampleFromM m f₁ d₁ r (a + ℓ)
  set K := StreamingWorld.outSampleAfterM m f₁ d₁ r (a + D) - 1
  have hs0 : 0 < s := sub_pos.mpr hu1
  have hs1 : s ≤ 1 := by linarith
  have hwEff0 : 0 ≤ wEff :=
    le_min c.missed.coe_nonneg (div_nonneg c.discontinuities.coe_nonneg hs0.le)
  have hwEffM : wEff ≤ c.missed := min_le_left _ _
  have hwEffD : wEff * s ≤ c.discontinuities := by
    have h1 := min_le_right (c.missed : ℝ) ((c.discontinuities : ℝ) / s)
    exact (mul_le_mul_of_nonneg_right h1 hs0.le).trans_eq (div_mul_cancel₀ _ hs0.ne')
  have hk_bnds := StreamingWorld.outSampleFromM_bounds hd₁ r hout0
  have hk_ub : d₁.outAt f₁ r k₀ < a + ℓ + Real.exp κ / m.rate := hk_bnds.2.2.2
  have hk_lb : a + ℓ ≤ d₁.outAt f₁ r k₀ := StreamingWorld.le_outAt_outSampleFromM hd₁ r (a + ℓ)
  by_cases hne : d₁.outAt f₁ r k₀ ≤ a + D
  · have hK_bnds := StreamingWorld.outSampleAfterM_bounds hd₁ r hne
    have hKge : k₀ ≤ K := hK_bnds.1
    have hKle : d₁.outAt f₁ r K ≤ a + D := hK_bnds.2.1
    have hKrate : m.rate * Real.exp (-κ) * (a + D - d₁.outAt f₁ r k₀)
        ≤ (K : ℝ) + 1 - (k₀ : ℝ) := hK_bnds.2.2.2
    have hK_lb : m.rate * Real.exp (-κ) * (D - ℓ) - 1 ≤ (K : ℝ) + 1 - (k₀ : ℝ) := by
      have hdiff : D - ℓ - Real.exp κ / m.rate ≤ a + D - d₁.outAt f₁ r k₀ := by linarith
      have h1 := (mul_le_mul_of_nonneg_left hdiff
        (mul_nonneg m.rate_pos.le (Real.exp_pos _).le)).trans hKrate
      have hcancel : m.rate * Real.exp (-κ) * (Real.exp κ / m.rate) = 1 := by
        have hrew : m.rate * Real.exp (-κ) * (Real.exp κ / m.rate)
            = (m.rate / m.rate) * (Real.exp (-κ) * Real.exp κ) := by ring
        rw [hrew, div_self m.rate_pos.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hexp : m.rate * Real.exp (-κ) * (D - ℓ - Real.exp κ / m.rate)
          = m.rate * Real.exp (-κ) * (D - ℓ) - m.rate * Real.exp (-κ) * (Real.exp κ / m.rate) := by
        ring
      rw [hexp, hcancel] at h1
      linarith
    set c_blk := StreamingWorld.capBlockFrom m f₁ d₁ (a + ℓ)
    have hc_handed : a + ℓ ≤ w.source.handed c_blk :=
      StreamingWorld.le_handed_capBlockFrom hex hd₁ (a + ℓ)
    have hc_lt : d₁.captureAt f₁ (c_blk * m.devBlockSize none)
        < a + ℓ + Real.exp κ / m.rate :=
      (StreamingWorld.captureAt_capBlockFrom_lt hd₁ hcap0).2
    set P : ℝ := ((c_blk * m.devBlockSize none : ℕ) : ℝ) - ((lookahead : ℕ) : ℝ)
    have hP : ∀ k, k ≤ K → ∀ x, plays k = some x → x ≤ P := by
      intro k hkK x hpx
      have hout_k : (w.speaker r).out k ≤ a + D := by
        have hmono : d₁.outAt f₁ r k ≤ d₁.outAt f₁ r K :=
          (hd₁.deviceTime_strict (some (m.device r)) _).monotone
            (div_le_div_of_nonneg_right (by exact_mod_cast hkK) m.rate_pos.le)
        exact hmono.trans hKle
      exact le_of_out_le_quiet_world σ w lookahead hframes hr hquiet hc_handed hout_k hpx
    have hnn : ∀ k x, plays k = some x → 0 ≤ x := fun k x hpx =>
      (σ.earliest_lt_asked_of_plays w lookahead (E := fun _ T => T)
        (fun _ u' _ arr ha T hT => hT.trans (w.network.after _ _ _ _ _ ha).le)
        (fun _ _ => le_rfl) hframes hr hpx).1
    have hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y →
        x < y → y < x + 2 → x + s ≤ y := fun k x y hx hy h1 h2 => by
      have h := hstep r k x y hx hy h1 h2
      linarith [abs_le.mp h]
    set M_real : ℝ := ∑ k ∈ Finset.Ico k₀ (K + 1), (missedAt plays k : ℝ)
    set D_real : ℝ := ∑ k ∈ Finset.Ico k₀ K, (discontinuityAt plays k : ℝ)
    have hM_nn : 0 ≤ M_real := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hD_nn : 0 ≤ D_real := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hmain_real : s * ((K : ℝ) + 1 - k₀)
          - (m.rate * Real.exp κ * L_calm + Real.exp (2 * κ)) - 2 * s
        ≤ M_real + s * D_real := by
      by_cases hex_some : ∃ k, k₀ ≤ k ∧ k ≤ K ∧ (plays k).isSome
      · set k₁ := Nat.find hex_some
        have hk₁_spec := Nat.find_spec hex_some
        have hk₀₁ : k₀ ≤ k₁ := hk₁_spec.1
        have hk₁K : k₁ ≤ K := hk₁_spec.2.1
        obtain ⟨x₁, hx₁_eq⟩ := Option.isSome_iff_exists.mp hk₁_spec.2.2
        have hnone_before : ∀ k ∈ Finset.Ico k₀ k₁, plays k = none := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          by_contra hne'
          exact Nat.find_min hex_some hk.2 ⟨hk.1, hk.2.le.trans hk₁K,
            Option.isSome_iff_ne_none.mpr hne'⟩
        have hM1 : ∑ k ∈ Finset.Ico k₀ k₁, (missedAt plays k : ℝ) = (k₁ : ℝ) - k₀ := by
          have hone : ∀ k ∈ Finset.Ico k₀ k₁, (missedAt plays k : ℝ) = 1 := fun k hk => by
            rw [missedAt_of_none (hnone_before k hk)]; norm_num
          rw [Finset.sum_congr rfl hone, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
            Nat.cast_sub hk₀₁]
        have hk₁_out_ge : a + ℓ ≤ d₁.outAt f₁ r k₁ :=
          hk_lb.trans ((hd₁.deviceTime_strict (some (m.device r)) _).monotone
            (div_le_div_of_nonneg_right (by exact_mod_cast hk₀₁) m.rate_pos.le))
        have hroom : P - x₁ ≤ m.rate * Real.exp κ * L_calm + Real.exp (2 * κ) := by
          have hx₁_nn : 0 ≤ x₁ := hnn k₁ x₁ hx₁_eq
          have hx₁_P : x₁ ≤ P := hP k₁ hk₁K x₁ hx₁_eq
          have hL_nn : (0 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := Nat.cast_nonneg _
          have hbuf₁ : d₁.outAt f₁ r k₁ - d₁.captureAt f₁ ⌊x₁⌋₊ ≤ L_calm :=
            hbuf k₁ x₁ (show T_sw ≤ (w.speaker r).out k₁ by
              change T_sw ≤ d₁.outAt f₁ r k₁; linarith) hx₁_eq
          have hr1 := room_le_of_postSwitchBuffer hd₁ hx₁_nn (by linarith) hc_lt hk₁_out_ge hbuf₁
          linarith
        rcases eq_or_lt_of_le hk₁K with hEq | hLt
        · have hM1_le : ∑ k ∈ Finset.Ico k₀ k₁, (missedAt plays k : ℝ) ≤ M_real :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico le_rfl (by omega)) (fun _ _ _ => Nat.cast_nonneg _)
          have hK_eq : (K : ℝ) + 1 - k₀ = ((k₁ : ℝ) - k₀) + 1 := by rw [hEq]; ring
          have h0_nn : 0 ≤ m.rate * Real.exp κ * L_calm + Real.exp (2 * κ) :=
            add_nonneg (mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hL)
              (Real.exp_pos _).le
          have hs_le : s * ((k₁ : ℝ) - k₀) ≤ (k₁ : ℝ) - k₀ :=
            mul_le_of_le_one_left (sub_nonneg.mpr (by exact_mod_cast hk₀₁)) hs1
          have hD_term : 0 ≤ s * D_real := mul_nonneg hs0.le hD_nn
          nlinarith
        · have hK2 : k₁ + 1 ≤ K := hLt
          have hlast : lastPlayed plays (k₁ + 1) = some x₁ := lastPlayed_succ_some hx₁_eq
          have hx₁_P : (lastPlayed plays (k₁ + 1)).getD 0 ≤ P := by
            simp only [hlast, Option.getD_some]; exact hP k₁ hk₁K x₁ hx₁_eq
          have hst2 := stall_le_of_le hs0.le hs1 hnn hslow hK2 hx₁_P
            (fun k _ hkK x hpx => hP k hkK x hpx)
          simp only [hlast, Option.getD_some] at hst2
          have hM_split : (∑ k ∈ Finset.Ico k₀ k₁, (missedAt plays k : ℝ))
              + (∑ k ∈ Finset.Ico (k₁ + 1) (K + 1), (missedAt plays k : ℝ)) ≤ M_real := by
            have hdisj : Disjoint (Finset.Ico k₀ k₁) (Finset.Ico (k₁ + 1) (K + 1)) := by
              rw [Finset.disjoint_left]
              intro k h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
            rw [← Finset.sum_union hdisj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
            intro k hk
            rcases Finset.mem_union.mp hk with h1 | h2
            · rw [Finset.mem_Ico] at h1 ⊢; omega
            · rw [Finset.mem_Ico] at h2 ⊢; omega
          have hD2_le : ∑ k ∈ Finset.Ico (k₁ + 1) K, (discontinuityAt plays k : ℝ) ≤ D_real :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico (by omega) le_rfl) (fun _ _ _ => Nat.cast_nonneg _)
          have hs_le : s * ((k₁ : ℝ) - k₀) ≤ (k₁ : ℝ) - k₀ :=
            mul_le_of_le_one_left (sub_nonneg.mpr (by exact_mod_cast hk₀₁)) hs1
          have hcast : ((k₁ + 1 : ℕ) : ℝ) = (k₁ : ℝ) + 1 := by push_cast; ring
          rw [hcast] at hst2
          nlinarith
      · have hnone_all : ∀ k ∈ Finset.Ico k₀ (K + 1), plays k = none := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          by_contra hne'
          exact hex_some ⟨k, hk.1, Nat.lt_succ_iff.mp hk.2, Option.isSome_iff_ne_none.mpr hne'⟩
        have hM_eq : M_real = (K : ℝ) + 1 - k₀ := by
          have hone : ∀ k ∈ Finset.Ico k₀ (K + 1), (missedAt plays k : ℝ) = 1 := fun k hk => by
            rw [missedAt_of_none (hnone_all k hk)]; norm_num
          change ∑ k ∈ Finset.Ico k₀ (K + 1), (missedAt plays k : ℝ) = _
          rw [Finset.sum_congr rfl hone, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
            Nat.cast_sub (Nat.le_succ_of_le hKge)]
          push_cast; ring
        have h0_nn : 0 ≤ m.rate * Real.exp κ * L_calm + Real.exp (2 * κ) :=
          add_nonneg (mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hL)
            (Real.exp_pos _).le
        have hlen_nn : 0 ≤ (K : ℝ) + 1 - k₀ := by
          have : (k₀ : ℝ) ≤ K := by exact_mod_cast hKge
          linarith
        have hs_le : s * ((K : ℝ) + 1 - k₀) ≤ (K : ℝ) + 1 - k₀ := mul_le_of_le_one_left hlen_nn hs1
        have hD_term : 0 ≤ s * D_real := mul_nonneg hs0.le hD_nn
        linarith
    have hst_le : postSwitchStallSamples m u L_calm D ℓ ≤ M_real + s * D_real := by
      unfold postSwitchStallSamples
      refine max_le ?_ (add_nonneg hM_nn (mul_nonneg hs0.le hD_nn))
      have hmul := mul_le_mul_of_nonneg_left hK_lb hs0.le
      linarith
    have hreal_bound : wEff * postSwitchStallSamples m u L_calm D ℓ
        ≤ (c.missed : ℝ) * M_real + (c.discontinuities : ℝ) * D_real := by
      calc wEff * postSwitchStallSamples m u L_calm D ℓ
          ≤ wEff * (M_real + s * D_real) := mul_le_mul_of_nonneg_left hst_le hwEff0
        _ = wEff * M_real + (wEff * s) * D_real := by ring
        _ ≤ (c.missed : ℝ) * M_real + (c.discontinuities : ℝ) * D_real :=
            add_le_add (mul_le_mul_of_nonneg_right hwEffM hM_nn)
              (mul_le_mul_of_nonneg_right hwEffD hD_nn)
    refine (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg c.missed.coe_nonneg hM_nn)
        (mul_nonneg c.discontinuities.coe_nonneg hD_nn),
      ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_mul c.discontinuities.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    have hM_eq : ENNReal.ofReal M_real
        = ∑ k ∈ Finset.Ico k₀ (K + 1), (missedAt plays k : ℝ≥0∞) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_natCast _
    have hD_eq : ENNReal.ofReal D_real
        = ∑ k ∈ Finset.Ico k₀ K, (discontinuityAt plays k : ℝ≥0∞) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_natCast _
    rw [hM_eq, hD_eq]
  · -- Empty window (`a + D < d₁.outAt f₁ r k₀`): `postSwitchStallSamples = 0`.
    have hDL : D - ℓ < Real.exp κ / m.rate := by linarith [not_le.mp hne]
    have hcancel : m.rate * s * Real.exp (-κ) * (Real.exp κ / m.rate) = s := by
      have hrew : m.rate * s * Real.exp (-κ) * (Real.exp κ / m.rate)
          = s * (m.rate / m.rate) * (Real.exp (-κ) * Real.exp κ) := by ring
      rw [hrew, div_self m.rate_pos.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
        mul_one]
    have h1 : m.rate * s * Real.exp (-κ) * (D - ℓ) ≤ s := by
      have hpos : 0 ≤ m.rate * s * Real.exp (-κ) :=
        mul_nonneg (mul_nonneg m.rate_pos.le hs0.le) (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_left hDL.le hpos).trans_eq hcancel
    have h2 : 0 ≤ m.rate * Real.exp κ * L_calm :=
      mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hL
    have h3 : 0 ≤ Real.exp (2 * κ) := (Real.exp_pos _).le
    have hst0 : postSwitchStallSamples m u L_calm D ℓ = 0 := by
      unfold postSwitchStallSamples
      exact max_eq_right (by linarith)
    rw [hst0, mul_zero, ENNReal.ofReal_zero]
    exact zero_le

private theorem frozenLevel_postSwitch_stall_ge_of_episode
    {m : StreamingWorld.Told H R} (hR : 0 < R)
    {f₁ f₂ : StreamingWorld.Member m}
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {world₁ : Ω₁ → World H R} {world₂ : Ω₂ → World H R}
    {D₁ : Ω₁ → StreamingWorld.Draw H R} {D₂ : Ω₂ → StreamingWorld.Draw H R}
    (hD₁ : StreamingWorld.Prior m f₁ P₁ D₁)
    (hB₁ : ∀ ω₁, StreamingWorld.Builds m f₁ (D₁ ω₁) (world₁ ω₁))
    (hD₂ : StreamingWorld.Prior m f₂ P₂ D₂)
    {rate : ℝ} {law : Measure ℝ} {X : StreamingWorld.Draw H R → Time → ℝ}
    (hEp : StreamingWorld.IsEpisodePath rate law (fun t ω₂ => X (D₂ ω₂) t) P₂)
    {T_sw : Time} {r : Fin R} (hr : m.host r ≠ m.sender)
    {u L_calm D ℓ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hL : 0 ≤ L_calm)
    (hℓ : 0 < ℓ) (hℓD : ℓ < D)
    (hquiet_ep : ∀ᵐ ω₂ ∂P₂, ∀ a u' q arr, T_sw ≤ a → a + ℓ ≤ u' →
      D ≤ X (D₂ ω₂) (a + ℓ) - X (D₂ ω₂) a →
      (world₂ ω₂).network.deliver m.sender (m.host r) u' q = some arr → a + D ≤ arr)
    (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    (hframes : τ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : ∀ᵐ p ∂(P₁.prod P₂),
      τ.WithinStep (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead u)
    (hbuf : ∀ᵐ p ∂(P₁.prod P₂),
      PostSwitchBufferBounded
        (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw)
        (τ.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        r T_sw L_calm) :
    postSwitchEpisodeFloor m rate law c u L_calm D ℓ
      ≤ τ.expectedCost (P₁.prod P₂)
          (fun p => spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead c := by
  classical
  have _ : IsProbabilityMeasure P₁ := hD₁.prob
  have _ : IsProbabilityMeasure P₂ := hD₂.prob
  have _ : IsProbabilityMeasure (P₁.prod P₂) := Measure.prod.instIsProbabilityMeasure P₁ P₂
  have hDpos : 0 < D := lt_trans hℓ hℓD
  have hnonempty : Nonempty Ω₁ := by
    by_contra h
    have hempty : IsEmpty Ω₁ := not_nonempty_iff.mp h
    have h0 : P₁ Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty]
    exact one_ne_zero (measure_univ.symm.trans h0)
  have hex : ∀ h, h = m.sender ∨ ∃ r', m.host r' = h := by
    obtain ⟨ω₀⟩ := hnonempty
    intro h
    rcases (world₁ ω₀).hosts h with hs | ⟨r', hr'⟩
    · exact Or.inl (hs.trans (hB₁ ω₀).sender_eq)
    · exact Or.inr ⟨r', by rw [← (hB₁ ω₀).host_eq]; exact hr'⟩
  have hcntH : Countable H := by
    have hsub : (Set.univ : Set H) ⊆ insert m.sender (Set.range m.host) := by
      intro h _
      rcases hex h with rfl | ⟨r', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r', rfl⟩
    have hfin : (Set.univ : Set H).Finite :=
      ((Set.finite_range m.host).insert m.sender).subset hsub
    have : Finite H := Set.finite_univ_iff.mp hfin
    exact Finite.to_countable
  set splicedW : Ω₁ × Ω₂ → World H R := fun p =>
    spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw
  set σ : Solution H R (Msg × CodedSend) := τ.toUncoded lookahead
  have hframesσ : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender :=
    τ.toUncoded_carriesFramesOn lookahead hframes
  set s := 1 - u
  set wEff := min (c.missed : ℝ) ((c.discontinuities : ℝ) / s)
  set cCell : ℝ≥0∞ := (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (wEff * postSwitchStallSamples m u L_calm D ℓ)
  have hcCell_ne : cCell ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hR.ne')) ENNReal.ofReal_ne_top
  let aOf : ℕ → Time := fun j => T_sw + (j : ℝ) * D
  let ΔOf : ℕ → Ω₂ → ℝ := fun j ω₂ => X (D₂ ω₂) (aOf j + ℓ) - X (D₂ ω₂) (aOf j)
  let N₀ : ℕ := ⌈max (-T_sw) 0 / D⌉₊ + 1
  let Nseq : ℕ → ℕ := fun n => N₀ + n
  let Tseq : ℕ → Time := fun n => T_sw + (Nseq n : ℝ) * D + 1
  have hT_ge : ∀ n : ℕ, 1 + (n : ℝ) * D ≤ Tseq n := fun n => by
    have hN0 : max (-T_sw) 0 / D ≤ (N₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hN0D : -T_sw ≤ (N₀ : ℝ) * D :=
      (le_max_left _ _).trans ((div_le_iff₀ hDpos).mp hN0)
    dsimp only [Tseq, Nseq]
    push_cast
    nlinarith
  have hT_pos : ∀ n, 0 < Tseq n := fun n => by
    have h1 := hT_ge n
    have h2 : 0 ≤ (n : ℝ) * D := mul_nonneg (Nat.cast_nonneg n) hDpos.le
    linarith
  have hT_tendsto : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hT_ge
      (tendsto_atTop_add_const_left atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop.atTop_mul_const hDpos))
  let G : ℕ → Ω₁ × Ω₂ → ℝ≥0∞ := fun n p =>
    (∑ j ∈ Finset.range (Nseq n), (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2))
      / ENNReal.ofReal (Tseq n)
  -- Uniform finite bound on `G n p` for Reverse Fatou.
  set M_bd : ℝ≥0∞ := ENNReal.ofReal ((N₀ : ℝ) + 1 / D) * cCell
  have hM_ne : M_bd ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcCell_ne
  have hG_bd : ∀ n p, G n p ≤ M_bd := fun n p => by
    have hsum_le : ∑ j ∈ Finset.range (Nseq n),
          (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2)
        ≤ (Nseq n : ℝ≥0∞) * cCell := by
      calc ∑ j ∈ Finset.range (Nseq n), (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2)
          ≤ ∑ _j ∈ Finset.range (Nseq n), cCell :=
            Finset.sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => zero_le) _
        _ = (Nseq n : ℝ≥0∞) * cCell := by simp
    have hratio : (Nseq n : ℝ) / Tseq n ≤ (N₀ : ℝ) + 1 / D := by
      have h1 : (N₀ : ℝ) / Tseq n ≤ (N₀ : ℝ) :=
        div_le_self (Nat.cast_nonneg N₀)
          (by linarith [hT_ge n, mul_nonneg (Nat.cast_nonneg n) hDpos.le])
      have h2 : (n : ℝ) / Tseq n ≤ 1 / D := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp only [Nat.cast_zero, zero_div]
          exact div_nonneg zero_le_one hDpos.le
        · have hnD : (n : ℝ) * D ≤ Tseq n := by linarith [hT_ge n]
          have hnD_pos : 0 < (n : ℝ) * D := mul_pos (Nat.cast_pos.mpr hn) hDpos
          calc (n : ℝ) / Tseq n ≤ (n : ℝ) / ((n : ℝ) * D) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg n) hnD_pos hnD
            _ = 1 / D := by field_simp [(Nat.cast_pos.mpr hn).ne', hDpos.ne']
      dsimp only [Nseq]
      push_cast
      rw [add_div]
      linarith
    have hdiv_eq : (Nseq n : ℝ≥0∞) / ENNReal.ofReal (Tseq n)
        = ENNReal.ofReal ((Nseq n : ℝ) / Tseq n) := by
      rw [ENNReal.ofReal_div_of_pos (hT_pos n), ENNReal.ofReal_natCast]
    calc G n p
        ≤ ((Nseq n : ℝ≥0∞) * cCell) / ENNReal.ofReal (Tseq n) :=
          ENNReal.div_le_div_right hsum_le _
      _ = ((Nseq n : ℝ≥0∞) / ENNReal.ofReal (Tseq n)) * cCell := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ = ENNReal.ofReal ((Nseq n : ℝ) / Tseq n) * cCell := by rw [hdiv_eq]
      _ ≤ M_bd := mul_le_mul_left (ENNReal.ofReal_le_ofReal hratio) _
  -- Exact integral of `G n` over `P₁.prod P₂`.
  have hG_int : ∀ n, ∫⁻ p, G n p ∂(P₁.prod P₂)
      = ENNReal.ofReal ((Nseq n : ℝ) / Tseq n) * cCell
          * GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D) := fun n => by
    have hmap_snd : (P₁.prod P₂).map Prod.snd = P₂ := by
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply measurable_snd hs, Measure.prod_apply (measurable_snd hs)]
      have hsec : ∀ ω₁ : Ω₁, P₂ (Prod.mk ω₁ ⁻¹' (Prod.snd ⁻¹' s)) = P₂ s := fun _ => rfl
      simp [hsec]
    have hterm_aem : ∀ j, AEMeasurable
        (fun p : Ω₁ × Ω₂ => (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2))
        (P₁.prod P₂) := fun j => by
      have hlaw := hEp.law (aOf j) (aOf j + ℓ) (by linarith)
      have haem_Δ : AEMeasurable (fun p : Ω₁ × Ω₂ => ΔOf j p.2) (P₁.prod P₂) :=
        hlaw.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (measurable_const.indicator measurableSet_Ici).comp_aemeasurable haem_Δ
    have hterm_int : ∀ j,
        ∫⁻ p, (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2) ∂(P₁.prod P₂)
          = cCell * GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D) := by
      intro j
      have hlaw := hEp.law (aOf j) (aOf j + ℓ) (by linarith)
      have hsub : aOf j + ℓ - aOf j = ℓ := by ring
      have hmap : (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ => ΔOf j p.2)
          = GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law := by
        have hcomp : (fun p : Ω₁ × Ω₂ => ΔOf j p.2) = ΔOf j ∘ Prod.snd := rfl
        rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
          (by rw [hmap_snd]; exact hlaw.aemeasurable)
          measurable_snd.aemeasurable, hmap_snd, hlaw.map_eq, hsub]
      have haem_Δ : AEMeasurable (fun p : Ω₁ × Ω₂ => ΔOf j p.2) (P₁.prod P₂) :=
        hlaw.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      rw [← lintegral_map' (measurable_const.indicator measurableSet_Ici).aemeasurable haem_Δ,
        hmap, lintegral_indicator_const measurableSet_Ici]
    have hsum_int : ∀ k,
        ∫⁻ p, (∑ j ∈ Finset.range k,
            (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2)) ∂(P₁.prod P₂)
          = (k : ℝ≥0∞) * (cCell
              * GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        rw [lintegral_add_right' _ (hterm_aem k), ih, hterm_int k, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
    have hdiv_out : ∫⁻ p, G n p ∂(P₁.prod P₂)
        = (∫⁻ p, ∑ j ∈ Finset.range (Nseq n),
            (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2) ∂(P₁.prod P₂))
          / ENNReal.ofReal (Tseq n) := by
      simp only [G, ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hT_pos n)).ne')]
    rw [hdiv_out, hsum_int (Nseq n)]
    have hdiv_eq : (Nseq n : ℝ≥0∞) / ENNReal.ofReal (Tseq n)
        = ENNReal.ofReal ((Nseq n : ℝ) / Tseq n) := by
      rw [ENNReal.ofReal_div_of_pos (hT_pos n), ENNReal.ofReal_natCast]
    rw [← hdiv_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring
  -- Limit of `∫⁻ G n` as `n → ∞` equals `postSwitchEpisodeFloor`.
  have hratio_lim : Tendsto (fun n => (Nseq n : ℝ) / Tseq n) atTop (𝓝 (1 / D)) := by
    have hrew : ∀ n, (Nseq n : ℝ) / Tseq n = 1 / (D + (T_sw + 1) / (Nseq n : ℝ)) := fun n => by
      have hNpos : 0 < (Nseq n : ℝ) := by
        dsimp only [Nseq, N₀]; positivity
      have hden_eq : D + (T_sw + 1) / (Nseq n : ℝ) = Tseq n / (Nseq n : ℝ) := by
        dsimp only [Tseq]; field_simp [hNpos.ne']; ring
      rw [hden_eq, one_div_div]
    simp_rw [hrew]
    have hNtop : Tendsto (fun n => (Nseq n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp only [Nseq]; exact_mod_cast Nat.le_add_left n N₀)
        tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n => D + (T_sw + 1) / (Nseq n : ℝ)) atTop (𝓝 (D + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hNtop)
    rw [add_zero] at hden
    exact tendsto_const_nhds.div hden hDpos.ne'
  have hint_lim : Tendsto (fun n => ∫⁻ p, G n p ∂(P₁.prod P₂)) atTop
      (𝓝 (postSwitchEpisodeFloor m rate law c u L_calm D ℓ)) := by
    simp_rw [hG_int]
    have h1 : Tendsto (fun n => ENNReal.ofReal ((Nseq n : ℝ) / Tseq n) * cCell)
        atTop (𝓝 (ENNReal.ofReal (1 / D) * cCell)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hratio_lim)
        (Or.inr hcCell_ne)
    have hlaw_ne : GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D) ≠ ⊤ := by
      have hlaw0 := hEp.law 0 ℓ hℓ.le
      rw [sub_zero] at hlaw0
      rw [← hlaw0.map_eq]
      exact measure_ne_top _ _
    have hcont : Tendsto (fun n => ENNReal.ofReal ((Nseq n : ℝ) / Tseq n) * cCell
          * GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D))
        atTop (𝓝 (ENNReal.ofReal (1 / D) * cCell
          * GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D))) :=
      ENNReal.Tendsto.mul_const h1 (Or.inr hlaw_ne)
    have heq_lim : ENNReal.ofReal (1 / D) * cCell
          * GenerativeWorld.pauseLaw (Real.toNNReal (rate * ℓ)) law (Set.Ici D)
        = postSwitchEpisodeFloor m rate law c u L_calm D ℓ := by
      unfold postSwitchEpisodeFloor
      dsimp only [cCell]
      congr 1
      rw [mul_left_comm (ENNReal.ofReal (1 / D)),
        ← ENNReal.ofReal_mul (div_nonneg zero_le_one hDpos.le)]
      congr 2
      ring
    rwa [heq_lim] at hcont
  -- Almost-everywhere `limsup G n p ≤ τ.cost (splicedW p) lookahead c`.
  have hae_reg₁ : ∀ᵐ p ∂(P₁.prod P₂), (D₁ p.1).Regular f₁ :=
    Measure.quasiMeasurePreserving_fst.ae hD₁.ae_regular
  have hae_quiet₂ : ∀ᵐ p ∂(P₁.prod P₂), ∀ a u' q arr, T_sw ≤ a → a + ℓ ≤ u' →
      D ≤ X (D₂ p.2) (a + ℓ) - X (D₂ p.2) a →
      (world₂ p.2).network.deliver m.sender (m.host r) u' q = some arr → a + D ≤ arr :=
    Measure.quasiMeasurePreserving_snd.ae hquiet_ep
  have hcost_ae : ∀ᵐ p ∂(P₁.prod P₂),
      limsup (fun n => G n p) atTop ≤ τ.cost (splicedW p) lookahead c := by
    filter_upwards [hae_reg₁, hae_quiet₂, hstep, hbuf] with p hd₁ hq₂ hst_p hbf_p
    have hw₁_eq : world₁ p.1 = StreamingWorld.drawWorld m f₁ hex (D₁ p.1) hd₁ :=
      (hB₁ p.1).eq_drawWorld hex hd₁
    have hstσ : σ.WithinStep (spliceWorldAt (StreamingWorld.drawWorld m f₁ hex (D₁ p.1) hd₁)
        (world₂ p.2).network T_sw) lookahead u := by
      rw [← hw₁_eq]
      exact (τ.toUncoded_withinStep_iff (splicedW p) lookahead u).mpr hst_p
    have hbfσ : PostSwitchBufferBounded
        (spliceWorldAt (StreamingWorld.drawWorld m f₁ hex (D₁ p.1) hd₁) (world₂ p.2).network T_sw)
        (σ.plays (spliceWorldAt (StreamingWorld.drawWorld m f₁ hex (D₁ p.1) hd₁)
          (world₂ p.2).network T_sw) lookahead)
        r T_sw L_calm := by
      rw [← hw₁_eq, τ.toUncoded_plays_eq]
      exact hbf_p
    -- Pick `J₀` large enough that capture block 0 and output sample 0 precede `aOf j + ℓ`.
    let t_start := max ((D₁ p.1).captureAt f₁ (m.devBlockSize none - 1))
      ((D₁ p.1).outAt f₁ r 0)
    let J₀ : ℕ := ⌈max (t_start - T_sw) 0 / D⌉₊ + 1
    have hJ₀_gt : ∀ j, J₀ ≤ j → t_start < aOf j + ℓ := fun j hj => by
      have h1 : max (t_start - T_sw) 0 / D ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hj)
      have h2 : t_start - T_sw ≤ (j : ℝ) * D := (le_max_left _ _).trans ((div_le_iff₀ hDpos).mp h1)
      dsimp only [aOf]; linarith
    -- For every `n`, bound `G n p` by `accruedCost (Tseq n) / Tseq n + J₀ * cCell / Tseq n`.
    have hGn_le : ∀ n, G n p ≤ τ.accruedCost (splicedW p) lookahead c (Tseq n)
          / ENNReal.ofReal (Tseq n) + ((J₀ : ℝ≥0∞) * cCell) / ENNReal.ofReal (Tseq n) := by
      intro n
      set w0 := spliceWorldAt (StreamingWorld.drawWorld m f₁ hex (D₁ p.1) hd₁)
        (world₂ p.2).network T_sw
      have hw0_eq : splicedW p = w0 := by dsimp only [splicedW, w0]; rw [hw₁_eq]
      rw [← ENNReal.add_div]
      refine ENNReal.div_le_div_right ?_ _
      -- Split `range (Nseq n)` into `j < J₀` and `J₀ ≤ j < Nseq n`.
      have hsplit : ∑ j ∈ Finset.range (Nseq n),
            (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2)
          ≤ (∑ j ∈ Finset.Ico J₀ (Nseq n),
              (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2))
            + (J₀ : ℝ≥0∞) * cCell := by
        have hpart : ∑ j ∈ Finset.range (Nseq n),
              (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2)
            = (∑ j ∈ (Finset.range (Nseq n)).filter (fun j => J₀ ≤ j),
                (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2))
              + (∑ j ∈ (Finset.range (Nseq n)).filter (fun j => ¬ J₀ ≤ j),
                (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hpart]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum_of_subset ?_
          intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          exact Finset.mem_Ico.mpr ⟨hj.2, hj.1⟩
        · calc ∑ j ∈ (Finset.range (Nseq n)).filter (fun j => ¬ J₀ ≤ j),
                (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2)
              ≤ ∑ _j ∈ Finset.range J₀, cCell := by
                refine (Finset.sum_le_sum_of_subset ?_).trans
                  (Finset.sum_le_sum fun _ _ => Set.indicator_le_self' (fun _ _ => zero_le) _)
                intro j hj
                rw [Finset.mem_filter] at hj
                exact Finset.mem_range.mpr (not_le.mp hj.2)
            _ = (J₀ : ℝ≥0∞) * cCell := by simp
      refine hsplit.trans (add_le_add_left ?_ _)
      -- Bound the sum over `Ico J₀ (Nseq n)` by `τ.accruedCost`.
      let k₀Of : ℕ → ℕ := fun j => StreamingWorld.outSampleFromM m f₁ (D₁ p.1) r (aOf j + ℓ)
      let KOf : ℕ → ℕ := fun j => StreamingWorld.outSampleAfterM m f₁ (D₁ p.1) r (aOf j + D) - 1
      have hwin_bnds : ∀ j ∈ Finset.Ico J₀ (Nseq n), ∀ k ∈ Finset.Ico (k₀Of j) (KOf j + 1),
          aOf j + ℓ ≤ (D₁ p.1).outAt f₁ r k ∧ (D₁ p.1).outAt f₁ r k ≤ aOf j + D := by
        intro j hj k hk
        rw [Finset.mem_Ico] at hj hk
        have hout0_j : (D₁ p.1).outAt f₁ r 0 < aOf j + ℓ :=
          lt_of_le_of_lt (le_max_right _ _) (hJ₀_gt j hj.1)
        have hk1 : 1 ≤ k₀Of j := (StreamingWorld.outSampleFromM_bounds hd₁ r hout0_j).1
        have hlo : aOf j + ℓ ≤ (D₁ p.1).outAt f₁ r k :=
          (StreamingWorld.le_outAt_outSampleFromM hd₁ r (aOf j + ℓ)).trans
            ((hd₁.deviceTime_strict (some (m.device r)) _).monotone
              (div_le_div_of_nonneg_right (by exact_mod_cast hk.1) m.rate_pos.le))
        have hpos_after : 1 ≤ StreamingWorld.outSampleAfterM m f₁ (D₁ p.1) r (aOf j + D) := by
          by_contra h0
          have hz : StreamingWorld.outSampleAfterM m f₁ (D₁ p.1) r (aOf j + D) = 0 := by omega
          have hK0 : KOf j = 0 := by dsimp only [KOf]; rw [hz]
          omega
        have hk_lt_after : k < StreamingWorld.outSampleAfterM m f₁ (D₁ p.1) r (aOf j + D) := by
          dsimp only [KOf] at hk; omega
        exact ⟨hlo, StreamingWorld.outAt_le_of_lt_outSampleAfterM hd₁ r (aOf j + D) hk_lt_after⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Ico J₀ (Nseq n) : Set ℕ)
          (fun j => Finset.Ico (k₀Of j) (KOf j + 1)) := by
        intro j₁ hj₁ j₂ hj₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have hb1 := hwin_bnds j₁ (Finset.mem_coe.mp hj₁) k hk1
        have hb2 := hwin_bnds j₂ (Finset.mem_coe.mp hj₂) k hk2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
          dsimp only [aOf] at hb1 hb2; nlinarith
        · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
          dsimp only [aOf] at hb1 hb2; nlinarith
      have hcell : ∀ j ∈ Finset.Ico J₀ (Nseq n),
          (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2)
            ≤ (R : ℝ≥0∞)⁻¹ * ((c.missed : ℝ≥0∞) * ∑ k ∈ Finset.Ico (k₀Of j) (KOf j + 1),
                  (missedAt (σ.plays w0 lookahead r) k : ℝ≥0∞)
                + (c.discontinuities : ℝ≥0∞) * ∑ k ∈ Finset.Ico (k₀Of j) (KOf j + 1),
                  (discontinuityAt (σ.plays w0 lookahead r) k : ℝ≥0∞)) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        by_cases hmem : ΔOf j p.2 ∈ Set.Ici D
        · rw [Set.indicator_of_mem hmem]
          have hcap0_j : (D₁ p.1).captureAt f₁ (m.devBlockSize none - 1) < aOf j + ℓ :=
            lt_of_le_of_lt (le_max_left _ _) (hJ₀_gt j hj.1)
          have hout0_j : (D₁ p.1).outAt f₁ r 0 < aOf j + ℓ :=
            lt_of_le_of_lt (le_max_right _ _) (hJ₀_gt j hj.1)
          have haT_j : T_sw ≤ aOf j := by
            dsimp only [aOf]; linarith [mul_nonneg (Nat.cast_nonneg j) hDpos.le]
          have hq_j : ∀ u' q arr, aOf j + ℓ ≤ u' →
              w0.network.deliver m.sender (m.host r) u' q = some arr → aOf j + D ≤ arr := by
            intro u' q arr hu' harr
            have huT : T_sw ≤ u' := by linarith
            rw [show w0.network.deliver m.sender (m.host r) u' q
                = (world₂ p.2).network.deliver m.sender (m.host r) u' q from
                spliceNetworkAt_deliver_ge _ _ T_sw m.sender (m.host r) huT q] at harr
            exact hq₂ (aOf j) u' q arr haT_j hu' hmem harr
          have hst_j := quiet_cell_stall_cost_ge hex hd₁ (world₂ p.2).network T_sw σ lookahead c
            hframesσ hr hu0 hu1 hL haT_j hℓ hℓD hcap0_j hout0_j hstσ hbfσ hq_j
          have hD_sub : ∑ k ∈ Finset.Ico (k₀Of j) (KOf j),
                (discontinuityAt (σ.plays w0 lookahead r) k : ℝ≥0∞)
              ≤ ∑ k ∈ Finset.Ico (k₀Of j) (KOf j + 1),
                (discontinuityAt (σ.plays w0 lookahead r) k : ℝ≥0∞) :=
            Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (Nat.le_succ _))
          exact mul_le_mul_right (hst_j.trans (add_le_add le_rfl (mul_le_mul_right hD_sub _))) _
        · rw [Set.indicator_of_notMem hmem]; exact zero_le
      set U : Finset ℕ :=
        (Finset.Ico J₀ (Nseq n)).biUnion (fun j => Finset.Ico (k₀Of j) (KOf j + 1))
      have hU_lt : ∀ k ∈ U, (w0.speaker r).out k < Tseq n := by
        intro k hk
        rw [Finset.mem_biUnion] at hk
        obtain ⟨j, hj, hk_j⟩ := hk
        have hle := (hwin_bnds j hj k hk_j).2
        rw [Finset.mem_Ico] at hj
        have hjN : (j : ℝ) + 1 ≤ (Nseq n : ℝ) := by exact_mod_cast hj.2
        change (D₁ p.1).outAt f₁ r k < T_sw + (Nseq n : ℝ) * D + 1
        dsimp only [aOf] at hle
        nlinarith
      have hM_out : (R : ℝ≥0∞)⁻¹ * ∑ k ∈ U, (missedAt (σ.plays w0 lookahead r) k : ℝ≥0∞)
          ≤ w0.accruedOutputs
              (fun r' k => (missedAt (σ.plays w0 lookahead r') k : ℝ≥0∞)) (Tseq n) := by
        have h1 := w0.sum_le_accruedOutputs
          (fun r' k => (missedAt (σ.plays w0 lookahead r') k : ℝ≥0∞))
          (S := fun r' => if r' = r then U else ∅)
          (fun r' k hk => by
            by_cases hr' : r' = r
            · subst hr'; simp only [ite_true] at hk; exact hU_lt k hk
            · simp [hr'] at hk)
        have hsum : ∑ r' : Fin R, ∑ k ∈ (if r' = r then U else ∅),
              (missedAt (σ.plays w0 lookahead r') k : ℝ≥0∞)
            = ∑ k ∈ U, (missedAt (σ.plays w0 lookahead r) k : ℝ≥0∞) := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ r) h
        rwa [hsum] at h1
      have hD_out : (R : ℝ≥0∞)⁻¹ * ∑ k ∈ U, (discontinuityAt (σ.plays w0 lookahead r) k : ℝ≥0∞)
          ≤ w0.accruedOutputs
              (fun r' k => (discontinuityAt (σ.plays w0 lookahead r') k : ℝ≥0∞)) (Tseq n) := by
        have h1 := w0.sum_le_accruedOutputs
          (fun r' k => (discontinuityAt (σ.plays w0 lookahead r') k : ℝ≥0∞))
          (S := fun r' => if r' = r then U else ∅)
          (fun r' k hk => by
            by_cases hr' : r' = r
            · subst hr'; simp only [ite_true] at hk; exact hU_lt k hk
            · simp [hr'] at hk)
        have hsum : ∑ r' : Fin R, ∑ k ∈ (if r' = r then U else ∅),
              (discontinuityAt (σ.plays w0 lookahead r') k : ℝ≥0∞)
            = ∑ k ∈ U, (discontinuityAt (σ.plays w0 lookahead r) k : ℝ≥0∞) := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ r) h
        rwa [hsum] at h1
      have hacc_ge : (c.missed : ℝ≥0∞)
            * w0.accruedOutputs (fun r' k => (missedAt (σ.plays w0 lookahead r') k : ℝ≥0∞)) (Tseq n)
          + (c.discontinuities : ℝ≥0∞)
            * w0.accruedOutputs
                (fun r' k => (discontinuityAt (σ.plays w0 lookahead r') k : ℝ≥0∞)) (Tseq n)
          ≤ τ.accruedCost (splicedW p) lookahead c (Tseq n) := by
        rw [hw0_eq]
        unfold CodedSolution.accruedCost World.accruedCost
        rw [← τ.toUncoded_plays_eq w0 lookahead]
        exact add_le_add le_add_self le_rfl
      calc ∑ j ∈ Finset.Ico J₀ (Nseq n), (Set.Ici D).indicator (fun _ => cCell) (ΔOf j p.2)
          ≤ ∑ j ∈ Finset.Ico J₀ (Nseq n), (R : ℝ≥0∞)⁻¹ *
              ((c.missed : ℝ≥0∞) * ∑ k ∈ Finset.Ico (k₀Of j) (KOf j + 1),
                  (missedAt (σ.plays w0 lookahead r) k : ℝ≥0∞)
                + (c.discontinuities : ℝ≥0∞) * ∑ k ∈ Finset.Ico (k₀Of j) (KOf j + 1),
                  (discontinuityAt (σ.plays w0 lookahead r) k : ℝ≥0∞)) :=
            Finset.sum_le_sum hcell
        _ = (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ k ∈ U,
                (missedAt (σ.plays w0 lookahead r) k : ℝ≥0∞))
              + (c.discontinuities : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ k ∈ U,
                (discontinuityAt (σ.plays w0 lookahead r) k : ℝ≥0∞)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.sum_biUnion hdisj, ← Finset.sum_biUnion hdisj, mul_add,
              mul_left_comm (R : ℝ≥0∞)⁻¹, mul_left_comm (R : ℝ≥0∞)⁻¹]
        _ ≤ (c.missed : ℝ≥0∞) * w0.accruedOutputs
                (fun r' k => (missedAt (σ.plays w0 lookahead r') k : ℝ≥0∞)) (Tseq n)
              + (c.discontinuities : ℝ≥0∞) * w0.accruedOutputs
                (fun r' k => (discontinuityAt (σ.plays w0 lookahead r') k : ℝ≥0∞)) (Tseq n) :=
            add_le_add (mul_le_mul_right hM_out _) (mul_le_mul_right hD_out _)
        _ ≤ τ.accruedCost (splicedW p) lookahead c (Tseq n) := hacc_ge
    -- Pass to `limsup` as `n → ∞`.
    have hrem_zero : Tendsto (fun n => ((J₀ : ℝ≥0∞) * cCell) / ENNReal.ofReal (Tseq n))
        atTop (𝓝 0) := by
      have hfin : (J₀ : ℝ≥0∞) * cCell ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top J₀) hcCell_ne
      simpa using ENNReal.Tendsto.const_div (ENNReal.tendsto_ofReal_atTop.comp hT_tendsto)
        (Or.inr hfin)
    have hsub_le : limsup (fun n => τ.accruedCost (splicedW p) lookahead c (Tseq n)
          / ENNReal.ofReal (Tseq n)) atTop
        ≤ τ.cost (splicedW p) lookahead c := by
      change limsup (fun n => (splicedW p).accruedCost (τ.plays (splicedW p) lookahead) c (Tseq n)
          / ENNReal.ofReal (Tseq n)) atTop
        ≤ longRun ((splicedW p).accruedCost (τ.plays (splicedW p) lookahead) c)
      exact limsup_le_longRun _ hT_tendsto
    calc limsup (fun n => G n p) atTop
        ≤ limsup (fun n => τ.accruedCost (splicedW p) lookahead c (Tseq n)
              / ENNReal.ofReal (Tseq n)
            + ((J₀ : ℝ≥0∞) * cCell) / ENNReal.ofReal (Tseq n)) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall hGn_le)
      _ ≤ limsup (fun n => τ.accruedCost (splicedW p) lookahead c (Tseq n)
              / ENNReal.ofReal (Tseq n)) atTop
            + limsup (fun n => ((J₀ : ℝ≥0∞) * cCell) / ENNReal.ofReal (Tseq n)) atTop := by
          rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
            Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.iInf_add]
          refine le_iInf fun n₁ => ?_
          rw [ENNReal.add_iInf]
          refine le_iInf fun n₂ => ?_
          exact iInf_le_of_le (max n₁ n₂) (iSup₂_le fun m hm =>
            add_le_add (le_iSup₂_of_le m (le_trans (le_max_left _ _) hm) le_rfl)
              (le_iSup₂_of_le m (le_trans (le_max_right _ _) hm) le_rfl))
      _ = limsup (fun n => τ.accruedCost (splicedW p) lookahead c (Tseq n)
              / ENNReal.ofReal (Tseq n)) atTop := by
          rw [hrem_zero.limsup_eq, add_zero]
      _ ≤ τ.cost (splicedW p) lookahead c := hsub_le
  -- Conclude via Reverse Fatou (`limsup_lintegral_le_of_bounded`).
  have hrf := limsup_lintegral_le_of_bounded (μ := P₁.prod P₂)
    (M := M_bd) hM_ne hG_bd hcost_ae
  rw [hint_lim.limsup_eq] at hrf
  exact hrf

omit [DecidableEq H] in
private theorem countable_of_holds {m : StreamingWorld.Told H R}
    {f : StreamingWorld.Member m} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {world : Ω → World H R}
    (hH : StreamingWorld.Holds m f P world) : Countable H := by
  obtain ⟨D, hD, hB⟩ := hH
  have _ : IsProbabilityMeasure P := hD.prob
  have hne : Nonempty Ω := by
    by_contra h
    have hempty : IsEmpty Ω := not_nonempty_iff.mp h
    have h0 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty]
    exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨ω₀⟩ := hne
  have hsub : (Set.univ : Set H) ⊆ insert m.sender (Set.range m.host) := by
    intro h _
    rcases (world ω₀).hosts h with hs | ⟨r', hr'⟩
    · exact Or.inl (hs.trans (hB ω₀).sender_eq)
    · exact Or.inr ⟨r', by rw [← (hB ω₀).host_eq]; exact hr'⟩
  have hfin : (Set.univ : Set H).Finite := ((Set.finite_range m.host).insert m.sender).subset hsub
  have : Finite H := Set.finite_univ_iff.mp hfin
  exact Finite.to_countable

/-- **Honest post-switch stall lower bound (outage tail) on one spliced world:**
on the product space `P₁.prod P₂` of independent pre-switch `(f₁, P₁)` and
post-switch `(f₂, P₂)` draws, any causal coded solution whose post-switch
playout buffer stays at most `L_calm` on speaker `r` (`m.host r ≠ m.sender`)
suffers `f₂`'s full burst-outage stall floor on `[T_sw, ∞)`. -/
theorem frozenLevel_postSwitch_outage_stall_ge
    {m : StreamingWorld.Told H R} (hR : 0 < R)
    {f₁ f₂ : StreamingWorld.Member m}
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {world₁ : Ω₁ → World H R} {world₂ : Ω₂ → World H R}
    (hH₁ : StreamingWorld.Holds m f₁ P₁ world₁)
    (hH₂ : StreamingWorld.Holds m f₂ P₂ world₂)
    (T_sw : Time) {r : Fin R} (hr : m.host r ≠ m.sender)
    (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u L_calm D ℓ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hL : 0 ≤ L_calm)
    (hℓ : 0 < ℓ) (hℓD : ℓ < D)
    (hframes : τ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : ∀ᵐ p ∂(P₁.prod P₂),
      τ.WithinStep (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead u)
    (hbuf : ∀ᵐ p ∂(P₁.prod P₂),
      PostSwitchBufferBounded
        (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw)
        (τ.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        r T_sw L_calm) :
    postSwitchOutageFloor m f₂ c r u L_calm D ℓ
      ≤ τ.expectedCost (P₁.prod P₂)
          (fun p => spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead c := by
  have _ : Countable H := countable_of_holds hH₁
  obtain ⟨D₁, hD₁, hB₁⟩ := hH₁
  obtain ⟨D₂, hD₂, hB₂⟩ := hH₂
  refine frozenLevel_postSwitch_stall_ge_of_episode hR hD₁ hB₁ hD₂
    (X := fun d => d.outage m.sender (m.host r))
    (hD₂.outage_law m.sender (m.host r)) hr hu0 hu1 hL hℓ hℓD ?_ τ lookahead c
    hframes hstep hbuf
  filter_upwards [hD₂.ae_regular, hD₂.ae_outage_tame m.sender (m.host r)] with ω₂ hd₂ hout₂
  intro a u' q arr _ hu' hinc hdel
  rw [(hB₂ ω₂).deliver] at hdel
  exact quiet_of_outage_interval hd₂ (hD₂.shaped ω₂) hout₂ (by linarith) hinc u' q arr hu' hdel

/-- **Honest post-switch stall lower bound (link-pause delay tail) on one
spliced world:** the same post-switch causal lower bound driven by `f₂`'s
link-pause delay tail at `L_calm`. -/
theorem frozenLevel_postSwitch_linkPause_stall_ge
    {m : StreamingWorld.Told H R} (hR : 0 < R)
    {f₁ f₂ : StreamingWorld.Member m}
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {world₁ : Ω₁ → World H R} {world₂ : Ω₂ → World H R}
    (hH₁ : StreamingWorld.Holds m f₁ P₁ world₁)
    (hH₂ : StreamingWorld.Holds m f₂ P₂ world₂)
    (T_sw : Time) {r : Fin R} (hr : m.host r ≠ m.sender)
    (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u L_calm D ℓ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hL : 0 ≤ L_calm)
    (hℓ : 0 < ℓ) (hℓD : ℓ < D)
    (hframes : τ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : ∀ᵐ p ∂(P₁.prod P₂),
      τ.WithinStep (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead u)
    (hbuf : ∀ᵐ p ∂(P₁.prod P₂),
      PostSwitchBufferBounded
        (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw)
        (τ.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        r T_sw L_calm) :
    postSwitchLinkPauseFloor m f₂ c r u L_calm D ℓ
      ≤ τ.expectedCost (P₁.prod P₂)
          (fun p => spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead c := by
  have _ : Countable H := countable_of_holds hH₁
  obtain ⟨D₁, hD₁, hB₁⟩ := hH₁
  obtain ⟨D₂, hD₂, hB₂⟩ := hH₂
  refine frozenLevel_postSwitch_stall_ge_of_episode hR hD₁ hB₁ hD₂
    (X := fun d => d.linkPaused m.sender (m.host r))
    (hD₂.linkPaused_law m.sender (m.host r)) hr hu0 hu1 hL hℓ hℓD ?_ τ lookahead c
    hframes hstep hbuf
  filter_upwards [hD₂.ae_regular] with ω₂ hd₂
  intro a u' q arr _ hu' hinc hdel
  rw [(hB₂ ω₂).deliver] at hdel
  exact quiet_of_linkPaused_interval hd₂ (by linarith) hinc u' q arr hu' hdel

/-- **Honest post-switch stall lower bound on a single non-stationary spliced
world:** on the product space `P₁.prod P₂` of independent pre-switch `(f₁, P₁)`
and post-switch `(f₂, P₂)` draws, any causal coded solution whose playout
buffer stays at most `L_calm` after `T_sw` suffers at least the maximum of
`f₂`'s burst-outage and link-pause delay tail stall floors on `[T_sw, ∞)`. -/
theorem frozenLevel_postSwitch_stall_ge
    {m : StreamingWorld.Told H R} (hR : 0 < R)
    {f₁ f₂ : StreamingWorld.Member m}
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {world₁ : Ω₁ → World H R} {world₂ : Ω₂ → World H R}
    (hH₁ : StreamingWorld.Holds m f₁ P₁ world₁)
    (hH₂ : StreamingWorld.Holds m f₂ P₂ world₂)
    (T_sw : Time) {r : Fin R} (hr : m.host r ≠ m.sender)
    (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u L_calm D ℓ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hL : 0 ≤ L_calm)
    (hℓ : 0 < ℓ) (hℓD : ℓ < D)
    (hframes : τ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : ∀ᵐ p ∂(P₁.prod P₂),
      τ.WithinStep (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead u)
    (hbuf : ∀ᵐ p ∂(P₁.prod P₂),
      PostSwitchBufferBounded
        (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw)
        (τ.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        r T_sw L_calm) :
    max (postSwitchOutageFloor m f₂ c r u L_calm D ℓ)
        (postSwitchLinkPauseFloor m f₂ c r u L_calm D ℓ)
      ≤ τ.expectedCost (P₁.prod P₂)
          (fun p => spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead c :=
  max_le
    (frozenLevel_postSwitch_outage_stall_ge hR hH₁ hH₂ T_sw hr τ lookahead c
      hu0 hu1 hL hℓ hℓD hframes hstep hbuf)
    (frozenLevel_postSwitch_linkPause_stall_ge hR hH₁ hH₂ T_sw hr τ lookahead c
      hu0 hu1 hL hℓ hℓD hframes hstep hbuf)

end PostSwitchLowerProof

/-! ### 7.4 Honest post-switch upper bounds (cumulative & forgetting-epoch) and strict separation -/

section ForgettingEpoch

variable [DecidableEq H]

private theorem limsup_sub_const_eq (g : ℝ → ℝ≥0∞) (c : ℝ) :
    Filter.limsup (fun T : ℝ => g (T - c)) atTop = Filter.limsup g atTop := by
  have hset : {a : ℝ≥0∞ | ∀ᶠ T : ℝ in atTop, g (T - c) ≤ a}
      = {a : ℝ≥0∞ | ∀ᶠ s : ℝ in atTop, g s ≤ a} := by
    ext a
    simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M - c, fun s hs => ?_⟩
      simpa using hM (s + c) (by linarith)
    · rintro ⟨M, hM⟩
      exact ⟨M + c, fun T hT => hM (T - c) (by linarith)⟩
  simp only [Filter.limsup_eq, hset]

private theorem limsup_add_tendsto_zero_le {e h : ℝ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) :
    Filter.limsup (fun T => e T + h T) atTop ≤ Filter.limsup h atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨b', hLb', hb'b⟩ := exists_between hb
  have hb'_ne : b' ≠ ⊤ := ne_top_of_lt hb'b
  have hsub_pos : (0 : ℝ≥0∞) < b - b' := tsub_pos_of_lt hb'b
  have hev_h : ∀ᶠ T in atTop, h T < b' := Filter.eventually_lt_of_limsup_lt hLb'
  have hev_e : ∀ᶠ T in atTop, e T < b - b' := (tendsto_order.mp he).2 (b - b') hsub_pos
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev_e, hev_h] with T hTe hTh
  calc e T + h T ≤ (b - b') + b' := add_le_add hTe.le hTh.le
    _ = b := tsub_add_cancel_of_le hb'b.le

private theorem limsup_mul_tendsto_one_le {g c : ℝ → ℝ≥0∞}
    (hc : Tendsto c atTop (𝓝 1)) :
    Filter.limsup (fun T => g T * c T) atTop ≤ Filter.limsup g atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨b', hLb', hb'b⟩ := exists_between hb
  have hb'_ne : b' ≠ ⊤ := ne_top_of_lt hb'b
  have hb'_pos : (0 : ℝ≥0∞) < b' := lt_of_le_of_lt zero_le hLb'
  have hdiv_gt : (1 : ℝ≥0∞) < b / b' := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hb'_pos.ne') (Or.inl hb'_ne), one_mul]
    exact hb'b
  have hev_g : ∀ᶠ T in atTop, g T < b' := Filter.eventually_lt_of_limsup_lt hLb'
  have hev_c : ∀ᶠ T in atTop, c T < b / b' := (tendsto_order.mp hc).2 (b / b') hdiv_gt
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev_g, hev_c] with T hTg hTc
  calc g T * c T ≤ b' * (b / b') := mul_le_mul' hTg.le hTc.le
    _ = b := ENNReal.mul_div_cancel hb'_pos.ne' hb'_ne

private theorem tendsto_ofReal_sub_div (T₀ : ℝ) :
    Tendsto (fun T : ℝ => ENNReal.ofReal ((T - T₀) / T)) atTop (𝓝 1) := by
  have hrew : ∀ᶠ T : ℝ in atTop, (T - T₀) / T = 1 - T₀ / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp [hT.ne']
  have hr : Tendsto (fun T : ℝ => (T - T₀) / T) atTop (𝓝 1) := by
    have hsub : Tendsto (fun T : ℝ => 1 - T₀ / T) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := T₀)).div_atTop tendsto_id)
    exact hsub.congr' (hrew.mono fun _ h => h.symm)
  have h := (ENNReal.continuous_ofReal.tendsto 1).comp hr
  rw [ENNReal.ofReal_one] at h
  exact h

private theorem div_ofReal_eq_mul_ofReal_div (x : ℝ≥0∞) {s T : ℝ} (hs : 0 < s) (hT : 0 < T) :
    x / ENNReal.ofReal T = (x / ENNReal.ofReal s) * ENNReal.ofReal (s / T) := by
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  rw [ENNReal.ofReal_div_of_pos hT, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_assoc, ← mul_assoc (ENNReal.ofReal s)⁻¹, ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top,
    one_mul]

omit [DecidableEq H] in
/-- **Exact shift invariance of long-run cost:** on any world `w` whose accrued
cost up to a finite time `T₀` is finite (`w.accruedCost plays c T₀ ≠ ⊤`), the
pre-`T₀` cost vanishes identically in `limsup_{T → ∞} (1 / T) accruedCost T`,
so `w.cost plays c = longRun (w.alignedAccruedCost plays c T₀)`. Requires no
uniform linear bound on post-`T₀` intervals. -/
theorem world_cost_eq_longRun_alignedAccruedCost (w : World H R)
    (plays : Fin R → ℕ → Option ℝ) (c : Weights) {T₀ : Time}
    (hpre : w.accruedCost plays c T₀ ≠ ⊤) :
    w.cost plays c = longRun (w.alignedAccruedCost plays c T₀) := by
  rw [w.cost_eq_longRun_accruedCost plays c]
  unfold longRun
  apply le_antisymm
  · have hbound : ∀ᶠ T : Time in atTop,
        w.accruedCost plays c T / ENNReal.ofReal T
          = w.accruedCost plays c T₀ / ENNReal.ofReal T
            + (w.alignedAccruedCost plays c T₀ (T - T₀) / ENNReal.ofReal (T - T₀))
              * ENNReal.ofReal ((T - T₀) / T) := by
      filter_upwards [eventually_gt_atTop (max T₀ 0)] with T hT
      have hTpos : 0 < T := lt_of_le_of_lt (le_max_right _ _) hT
      have hspos : 0 < T - T₀ := sub_pos.mpr (lt_of_le_of_lt (le_max_left _ _) hT)
      have hsplit := w.accruedCost_add_alignedAccruedCost plays c
        (t₀ := T₀) (t := T - T₀) hspos.le
      rw [add_sub_cancel] at hsplit
      rw [← hsplit, ENNReal.add_div,
        div_ofReal_eq_mul_ofReal_div (w.alignedAccruedCost plays c T₀ (T - T₀)) hspos hTpos]
    have hzero : Tendsto (fun T : Time => w.accruedCost plays c T₀ / ENNReal.ofReal T)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop (Or.inr hpre)
    calc Filter.limsup (fun T : Time => w.accruedCost plays c T / ENNReal.ofReal T) atTop
        = Filter.limsup (fun T : Time => w.accruedCost plays c T₀ / ENNReal.ofReal T
            + (w.alignedAccruedCost plays c T₀ (T - T₀) / ENNReal.ofReal (T - T₀))
              * ENNReal.ofReal ((T - T₀) / T)) atTop := Filter.limsup_congr hbound
      _ ≤ Filter.limsup (fun T : Time =>
            (w.alignedAccruedCost plays c T₀ (T - T₀) / ENNReal.ofReal (T - T₀))
              * ENNReal.ofReal ((T - T₀) / T)) atTop :=
          limsup_add_tendsto_zero_le hzero
      _ ≤ Filter.limsup (fun T : Time =>
            w.alignedAccruedCost plays c T₀ (T - T₀) / ENNReal.ofReal (T - T₀)) atTop :=
          limsup_mul_tendsto_one_le (tendsto_ofReal_sub_div T₀)
      _ = Filter.limsup (fun s : Time =>
            w.alignedAccruedCost plays c T₀ s / ENNReal.ofReal s) atTop :=
          limsup_sub_const_eq
            (fun s : Time => w.alignedAccruedCost plays c T₀ s / ENNReal.ofReal s) T₀
  · have hbound : ∀ᶠ s : Time in atTop,
        w.alignedAccruedCost plays c T₀ s / ENNReal.ofReal s
          ≤ (w.accruedCost plays c (s + T₀) / ENNReal.ofReal (s + T₀))
            * ENNReal.ofReal ((s + T₀) / s) := by
      filter_upwards [eventually_gt_atTop (max (-T₀) 0)] with s hs
      have hspos : 0 < s := lt_of_le_of_lt (le_max_right _ _) hs
      have hTpos : 0 < s + T₀ := by linarith [lt_of_le_of_lt (le_max_left _ _) hs]
      have hle : w.alignedAccruedCost plays c T₀ s ≤ w.accruedCost plays c (s + T₀) := by
        have hsplit := w.accruedCost_add_alignedAccruedCost plays c (t₀ := T₀) (t := s) hspos.le
        rw [add_comm T₀ s] at hsplit
        rw [← hsplit]
        exact le_add_self
      calc w.alignedAccruedCost plays c T₀ s / ENNReal.ofReal s
          ≤ w.accruedCost plays c (s + T₀) / ENNReal.ofReal s :=
            ENNReal.div_le_div_right hle _
        _ = (w.accruedCost plays c (s + T₀) / ENNReal.ofReal (s + T₀))
              * ENNReal.ofReal ((s + T₀) / s) :=
            div_ofReal_eq_mul_ofReal_div _ hTpos hspos
    have hshift : Filter.limsup (fun s : Time =>
          w.accruedCost plays c (s + T₀) / ENNReal.ofReal (s + T₀)) atTop
        = Filter.limsup (fun T : Time =>
          w.accruedCost plays c T / ENNReal.ofReal T) atTop := by
      simpa only [sub_neg_eq_add] using
        limsup_sub_const_eq (fun T : Time => w.accruedCost plays c T / ENNReal.ofReal T) (-T₀)
    have h1 : Tendsto (fun s : Time => ENNReal.ofReal ((s + T₀) / s)) atTop (𝓝 1) := by
      simpa only [sub_neg_eq_add] using tendsto_ofReal_sub_div (-T₀)
    calc Filter.limsup (fun s : Time =>
            w.alignedAccruedCost plays c T₀ s / ENNReal.ofReal s) atTop
        ≤ Filter.limsup (fun s : Time =>
            (w.accruedCost plays c (s + T₀) / ENNReal.ofReal (s + T₀))
              * ENNReal.ofReal ((s + T₀) / s)) atTop :=
          Filter.limsup_le_limsup hbound
      _ ≤ Filter.limsup (fun s : Time =>
            w.accruedCost plays c (s + T₀) / ENNReal.ofReal (s + T₀)) atTop :=
          limsup_mul_tendsto_one_le h1
      _ = Filter.limsup (fun T : Time => w.accruedCost plays c T / ENNReal.ofReal T) atTop :=
          hshift

omit [DecidableEq H] in
/-- **Expectation-to-long-run Fatou bridge:** if a process `F ω s` satisfies the
purely expectation-based bound `∫⁻ ω, F ω s ∂P ≤ B + C * ENNReal.ofReal s` for
all `s > 0` (with `B ≠ ⊤`) and its Cesàro average converges almost surely
(`limsup ≤ liminf` a.e.), then `∫⁻ ω, longRun (F ω) ∂P ≤ C`. Requires no
per-path uniform linear bound. -/
theorem lintegral_longRun_le_of_expected_bound
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → Time → ℝ≥0∞}
    (hmeas : ∀ t, AEMeasurable (fun ω => F ω t) P)
    {B C : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ s > 0, ∫⁻ ω, F ω s ∂P ≤ B + C * ENNReal.ofReal s)
    (hlim : ∀ᵐ ω ∂P,
      Filter.limsup (fun s : Time => F ω s / ENNReal.ofReal s) atTop
        ≤ Filter.liminf (fun s : Time => F ω s / ENNReal.ofReal s) atTop) :
    ∫⁻ ω, longRun (F ω) ∂P ≤ C := by
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω => F ω ((n : ℝ) + 1) / ENNReal.ofReal ((n : ℝ) + 1)
  have hg_meas : ∀ n, AEMeasurable (g n) P := fun n =>
    (hmeas ((n : ℝ) + 1)).div_const _
  have hsub : ∀ᵐ ω ∂P, longRun (F ω) ≤ Filter.liminf (fun n => g n ω) atTop := by
    filter_upwards [hlim] with ω hω
    refine hω.trans ?_
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    rw [Filter.liminf_eq, Filter.liminf_eq]
    exact sSup_le_sSup fun _ ha => hnat.eventually ha
  have hint_le : ∀ n : ℕ,
      ∫⁻ ω, g n ω ∂P ≤ B / ENNReal.ofReal ((n : ℝ) + 1) + C := fun n => by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne0 : ENNReal.ofReal ((n : ℝ) + 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    calc ∫⁻ ω, F ω ((n : ℝ) + 1) / ENNReal.ofReal ((n : ℝ) + 1) ∂P
        = (∫⁻ ω, F ω ((n : ℝ) + 1) ∂P) / ENNReal.ofReal ((n : ℝ) + 1) := by
          simp_rw [div_eq_mul_inv]
          exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hne0)
      _ ≤ (B + C * ENNReal.ofReal ((n : ℝ) + 1)) / ENNReal.ofReal ((n : ℝ) + 1) :=
          ENNReal.div_le_div_right (hbound _ hpos) _
      _ = B / ENNReal.ofReal ((n : ℝ) + 1) + C := by
          rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hne0 ENNReal.ofReal_ne_top]
  have hlim_rhs : Tendsto (fun n : ℕ => B / ENNReal.ofReal ((n : ℝ) + 1) + C)
      atTop (𝓝 C) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hzero : Tendsto (fun n : ℕ => B / ENNReal.ofReal ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div (ENNReal.tendsto_ofReal_atTop.comp hnat) (Or.inr hB)
    simpa using hzero.add tendsto_const_nhds
  calc ∫⁻ ω, longRun (F ω) ∂P
      ≤ ∫⁻ ω, Filter.liminf (fun n => g n ω) atTop ∂P := lintegral_mono_ae hsub
    _ ≤ Filter.liminf (fun n => ∫⁻ ω, g n ω ∂P) atTop := lintegral_liminf_le' hg_meas
    _ ≤ Filter.liminf (fun n : ℕ => B / ENNReal.ofReal ((n : ℝ) + 1) + C) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hint_le)
    _ = C := hlim_rhs.liminf_eq

omit [DecidableEq H] in
/-- Finite a.s. pre-switch cost plus finite expected transient cost over `[T_sw, T_sw + W)`
implies finite a.s. accrued cost up to `T_sw + W`. -/
theorem ae_accruedCost_add_ne_top_of_lintegral_lt_top
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {world : Ω → World H R} {plays : Ω → Fin R → ℕ → Option ℝ} {c : Weights}
    {T_sw W : ℝ} (hW : 0 ≤ W)
    (hmeasW : AEMeasurable (fun ω => (world ω).alignedAccruedCost (plays ω) c T_sw W) P)
    (hpre : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c T_sw ≠ ⊤)
    (htrans : ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c T_sw W ∂P < ⊤) :
    ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (T_sw + W) ≠ ⊤ := by
  have htr_ae : ∀ᵐ ω ∂P, (world ω).alignedAccruedCost (plays ω) c T_sw W < ⊤ :=
    ae_lt_top' hmeasW htrans.ne
  filter_upwards [hpre, htr_ae] with ω hωp hωt
  rw [← (world ω).accruedCost_add_alignedAccruedCost (plays ω) c hW]
  exact ENNReal.add_ne_top.mpr ⟨hωp, hωt.ne⟩

omit [DecidableEq H] in
/-- Pathwise long-run upper bound for a post-switch playback: any finite
pre-switch accrued cost on `(-∞, T_sw)` and finite adaptation transient on
`[T_sw, T_sw + W)` vanish as `T → ∞`, leaving `w.cost ≤ C₂` whenever the
post-window long-run average is at most `C₂`. Requires no uniform linear bound
`∀ s > 0, alignedAccruedCost ≤ C₂ * s`. -/
theorem forgettingEpoch_longRun_cost_le (w : World H R)
    (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    {T_sw W C₂ : ℝ} (hW : 0 ≤ W)
    (hpre : w.accruedCost plays c T_sw ≠ ⊤)
    (htrans : w.alignedAccruedCost plays c T_sw W ≠ ⊤)
    (hpost : longRun (w.alignedAccruedCost plays c (T_sw + W)) ≤ ENNReal.ofReal C₂) :
    w.cost plays c ≤ ENNReal.ofReal C₂ := by
  have hfin : w.accruedCost plays c (T_sw + W) ≠ ⊤ := by
    rw [← w.accruedCost_add_alignedAccruedCost plays c hW]
    exact ENNReal.add_ne_top.mpr ⟨hpre, htrans⟩
  rw [world_cost_eq_longRun_alignedAccruedCost w plays c hfin]
  exact hpost

/-- **Honest permanent-switch long-run upper bound (even for cumulative,
non-forgetting solutions):** on a single permanent switch at fixed finite `T_sw`,
any a.s. finite pre-switch accrued cost on `(-∞, T_sw)` vanishes identically in
`limsup_{T → ∞} (1 / T) accruedCost T`, so `τ.expectedCost` equals the post-`T_sw`
expected long-run rate. Thus even cumulative (non-forgetting) statistics attain
`expectedCost ≤ ENNReal.ofReal C₂` whenever their post-switch asymptotic expected
rate is at most `C₂` (with zero vacuous pathwise uniform linear bound). Forgetting
epochs separate from cumulative learners on finite-horizon / Poisson-restart cost
(`alignedRestartExpectedCost`), not on `T → ∞` average cost after a single
permanent switch. -/
theorem cumulative_postSwitch_cost_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {world : Ω → World H R} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {T_sw C₂ : ℝ}
    (hpre : ∀ᵐ ω ∂P, (world ω).accruedCost (τ.plays (world ω) lookahead) c T_sw ≠ ⊤)
    (hpost : ∫⁻ ω, longRun ((world ω).alignedAccruedCost
        (τ.plays (world ω) lookahead) c T_sw) ∂P ≤ ENNReal.ofReal C₂) :
    τ.expectedCost P world lookahead c ≤ ENNReal.ofReal C₂ := by
  unfold CodedSolution.expectedCost CodedSolution.cost
  have heq : ∀ᵐ ω ∂P,
      (world ω).cost (τ.plays (world ω) lookahead) c
        = longRun ((world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw) :=
    hpre.mono fun ω hω => world_cost_eq_longRun_alignedAccruedCost (world ω) _ c hω
  exact (lintegral_congr_ae heq).le.trans hpost

/-- **Honest strict separation on ONE permanent-switch spliced world (even for
cumulative, non-forgetting adaptive solutions):** any solution `τ_adapt` with a.s.
finite pre-switch cost on `(-∞, T_sw)` and post-switch asymptotic expected rate
`≤ C₂` strictly beats any causal solution `τ_frozen` whose post-switch buffer
stays at most `L_calm`, whenever `ENNReal.ofReal C₂` lies below `f₂`'s stall
floor at `L_calm`. Uses zero pathwise uniform linear hypotheses. -/
theorem cumulative_beats_frozen_splicedWorld
    {m : StreamingWorld.Told H R} (hR : 0 < R)
    {f₁ f₂ : StreamingWorld.Member m}
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {world₁ : Ω₁ → World H R} {world₂ : Ω₂ → World H R}
    (hH₁ : StreamingWorld.Holds m f₁ P₁ world₁)
    (hH₂ : StreamingWorld.Holds m f₂ P₂ world₂)
    (T_sw : Time) {r : Fin R} (hr : m.host r ≠ m.sender)
    {Msg₁ Msg₂ : Type}
    (τ_adapt : CodedSolution H R Msg₁) (τ_frozen : CodedSolution H R Msg₂)
    (lookahead : ℕ+) (c : Weights)
    {u L_calm D ℓ C₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hL : 0 ≤ L_calm) (hℓ : 0 < ℓ) (hℓD : ℓ < D)
    (hsep : ENNReal.ofReal C₂
      < max (postSwitchOutageFloor m f₂ c r u L_calm D ℓ)
          (postSwitchLinkPauseFloor m f₂ c r u L_calm D ℓ))
    (hpre : ∀ᵐ p ∂(P₁.prod P₂),
      (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).accruedCost
        (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        c T_sw ≠ ⊤)
    (hpost : ∫⁻ p, longRun
        ((spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).alignedAccruedCost
          (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
          c T_sw) ∂(P₁.prod P₂) ≤ ENNReal.ofReal C₂)
    (hframes : τ_frozen.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : ∀ᵐ p ∂(P₁.prod P₂),
      τ_frozen.WithinStep (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead u)
    (hbuf : ∀ᵐ p ∂(P₁.prod P₂),
      PostSwitchBufferBounded
        (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw)
        (τ_frozen.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        r T_sw L_calm) :
    let splicedW : Ω₁ × Ω₂ → World H R := fun p =>
      spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw
    τ_adapt.expectedCost (P₁.prod P₂) splicedW lookahead c
      < τ_frozen.expectedCost (P₁.prod P₂) splicedW lookahead c := by
  have hadapt := cumulative_postSwitch_cost_le τ_adapt lookahead c hpre hpost
  have hfrozen := frozenLevel_postSwitch_stall_ge hR hH₁ hH₂ T_sw hr τ_frozen lookahead c
    hu0 hu1 hL hℓ hℓD hframes hstep hbuf
  exact lt_of_le_of_lt hadapt (lt_of_lt_of_le hsep hfrozen)

/-- Expectation-form aligned Poisson-restart upper bound for forgetting-epoch
solutions (requiring no deterministic per-path bound, directly via
`alignedRestartExpectedCost_le_of_expected_bound`): if the expected post-switch
cost accrued over `[T_sw, T_sw + W)` is at most `C_trans * W` and over
`[T_sw + W, T_sw + W + s)` is at most `C₂ * s`, then
`alignedRestartExpectedCost ≤ C₂ + lam * (C_trans * W)`. -/
theorem forgettingEpoch_alignedRestartExpectedCost_le_of_expected
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {world : Ω → World H R} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {T_sw W C_trans C₂ lam : ℝ}
    (hW : 0 ≤ W) (hCtrans : 0 ≤ C_trans) (hC₂ : 0 ≤ C₂) (hlam : 0 < lam)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw t) P)
    (htrans : ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw W ∂P
      ≤ ENNReal.ofReal (C_trans * W))
    (hpost : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c (T_sw + W) s ∂P
        ≤ ENNReal.ofReal C₂ * ENNReal.ofReal s) :
    τ.alignedRestartExpectedCost lam hlam P world (fun _ => T_sw) lookahead c
      ≤ ENNReal.ofReal (C₂ + lam * W * C_trans) := by
  have hbound : ∀ t > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw t ∂P
        ≤ ENNReal.ofReal (C_trans * W) + ENNReal.ofReal C₂ * ENNReal.ofReal t := by
    intro t ht
    rcases le_or_gt t W with hle | hgt
    · have hmono : ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw t ∂P
          ≤ ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw W ∂P :=
        lintegral_mono fun ω =>
          (world ω).alignedAccruedCost_monotone (τ.plays (world ω) lookahead) c T_sw hle
      exact (hmono.trans htrans).trans le_self_add
    · have hsplit : ∀ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw t
          = (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw W
            + (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c (T_sw + W) (t - W) :=
        fun ω => by
          have h := (world ω).alignedAccruedCost_add
            (τ.plays (world ω) lookahead) c T_sw hW (sub_pos.mpr hgt).le
          rwa [show W + (t - W) = t by ring] at h
      simp_rw [hsplit]
      rw [lintegral_add_left' (hmeas W)]
      refine add_le_add htrans ((hpost (t - W) (sub_pos.mpr hgt)).trans ?_)
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith)) _
  have h1 := τ.alignedRestartExpectedCost_le_of_expected_bound hlam hmeas hbound
  refine h1.trans_eq ?_
  rw [← ENNReal.ofReal_mul hlam.le, add_comm,
    ← ENNReal.ofReal_add hC₂ (mul_nonneg hlam.le (mul_nonneg hCtrans hW))]
  congr 1; ring

/-- Two-phase expectation-form aligned Poisson-restart upper bound for
forgetting-epoch solutions via `alignedRestartExpectedCost_le_of_expected_phases`:
if the expected cost accrued over `[T_sw, T_sw + t)` (`0 < t ≤ W`) is at most
`C_trans * t` and over `[T_sw + W, T_sw + W + s)` (`s > 0`) is at most `C₂ * s`,
then `alignedRestartExpectedCost` satisfies both the sharp exponential transient
bound and its linear bound `C₂ + lam * W * C_trans`. -/
theorem forgettingEpoch_alignedRestartExpectedCost_le_of_expected_phases
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {world : Ω → World H R} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {T_sw W C_trans C₂ lam : ℝ}
    (hW : 0 ≤ W) (hCtrans : 0 ≤ C_trans) (hC₂ : 0 ≤ C₂) (hlam : 0 < lam)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw t) P)
    (htrans : ∀ t, 0 < t → t ≤ W →
      ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw t ∂P
        ≤ ENNReal.ofReal C_trans * ENNReal.ofReal t)
    (hpost : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c (T_sw + W) s ∂P
        ≤ ENNReal.ofReal C₂ * ENNReal.ofReal s) :
    τ.alignedRestartExpectedCost lam hlam P world (fun _ => T_sw) lookahead c
        ≤ ENNReal.ofReal (C_trans * (1 - Real.exp (-lam * W)) + C₂ * Real.exp (-lam * W))
      ∧ τ.alignedRestartExpectedCost lam hlam P world (fun _ => T_sw) lookahead c
        ≤ ENNReal.ofReal (C₂ + lam * W * C_trans) := by
  have h := τ.alignedRestartExpectedCost_le_of_expected_phases hlam hW hmeas htrans hpost
  have hexp_le : Real.exp (-lam * W) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h1sub : 0 ≤ 1 - Real.exp (-lam * W) := sub_nonneg.mpr hexp_le
  constructor
  · refine h.1.trans_eq ?_
    rw [← ENNReal.ofReal_mul hCtrans, ← ENNReal.ofReal_mul hC₂,
      ← ENNReal.ofReal_add (mul_nonneg hCtrans h1sub) (mul_nonneg hC₂ (Real.exp_pos _).le)]
  · refine h.2.trans_eq ?_
    rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul (mul_nonneg hlam.le hCtrans),
      ← ENNReal.ofReal_add hC₂ (mul_nonneg (mul_nonneg hlam.le hCtrans) hW)]
    congr 1; ring

/-- **Forgetting-epoch post-switch cost bound (long-run + aligned Poisson
restarts, expectation/asymptotic form):** any coded solution with a.s. finite
pre-switch cost on `(-∞, T_sw)`, expected transient cost at most `C_trans * W`
on `[T_sw, T_sw + W)`, expected steady-state post-window cost at most `C₂ * s`
on `[T_sw + W, T_sw + W + s)`, and post-window asymptotic expected rate at most
`C₂` satisfies both:
1. Long-run `expectedCost ≤ ENNReal.ofReal C₂` (the pre-switch and adaptation
   transients vanish in `limsup_{T → ∞} (1 / T)`), and
2. Under aligned Poisson restarts starting at `T_sw` at rate `lam > 0`,
   `alignedRestartExpectedCost ≤ ENNReal.ofReal (C₂ + lam * W * C_trans)`.
Uses zero vacuous per-path uniform linear hypotheses, so it applies directly
to unbounded-outage `StreamingWorld` runs. -/
theorem forgettingEpoch_postSwitch_cost_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {world : Ω → World H R} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {T_sw W C_trans C₂ lam : ℝ}
    (hW : 0 ≤ W) (hCtrans : 0 ≤ C_trans) (hC₂ : 0 ≤ C₂) (hlam : 0 < lam)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw t) P)
    (hpre : ∀ᵐ ω ∂P, (world ω).accruedCost (τ.plays (world ω) lookahead) c T_sw ≠ ⊤)
    (htrans : ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw W ∂P
      ≤ ENNReal.ofReal (C_trans * W))
    (hpost_exp : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c (T_sw + W) s ∂P
        ≤ ENNReal.ofReal C₂ * ENNReal.ofReal s)
    (hpost_asymp : ∫⁻ ω, longRun ((world ω).alignedAccruedCost
        (τ.plays (world ω) lookahead) c (T_sw + W)) ∂P ≤ ENNReal.ofReal C₂) :
    τ.expectedCost P world lookahead c ≤ ENNReal.ofReal C₂ ∧
      τ.alignedRestartExpectedCost lam hlam P world (fun _ => T_sw) lookahead c
        ≤ ENNReal.ofReal (C₂ + lam * W * C_trans) := by
  constructor
  · have hpreW := ae_accruedCost_add_ne_top_of_lintegral_lt_top hW (hmeas W) hpre
      (lt_of_le_of_lt htrans ENNReal.ofReal_lt_top)
    exact cumulative_postSwitch_cost_le τ lookahead c hpreW hpost_asymp
  · exact forgettingEpoch_alignedRestartExpectedCost_le_of_expected τ lookahead c
      hW hCtrans hC₂ hlam hmeas htrans hpost_exp

/-- **Forgetting-epoch post-switch cost bound from purely expected accrued-cost
bounds + a.e. Cesàro convergence** (no separate `hpost_asymp` needed; derived
directly from `hpost_exp` by Fatou's lemma `lintegral_longRun_le_of_expected_bound`). -/
theorem forgettingEpoch_postSwitch_cost_le_of_expected_convergent
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {world : Ω → World H R} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {T_sw W C_trans C₂ lam : ℝ}
    (hW : 0 ≤ W) (hCtrans : 0 ≤ C_trans) (hC₂ : 0 ≤ C₂) (hlam : 0 < lam)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw t) P)
    (hmeas_post : ∀ s, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c (T_sw + W) s) P)
    (hpre : ∀ᵐ ω ∂P, (world ω).accruedCost (τ.plays (world ω) lookahead) c T_sw ≠ ⊤)
    (htrans : ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c T_sw W ∂P
      ≤ ENNReal.ofReal (C_trans * W))
    (hpost_exp : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (τ.plays (world ω) lookahead) c (T_sw + W) s ∂P
        ≤ ENNReal.ofReal C₂ * ENNReal.ofReal s)
    (hlim : ∀ᵐ ω ∂P,
      Filter.limsup (fun s : Time => (world ω).alignedAccruedCost
          (τ.plays (world ω) lookahead) c (T_sw + W) s / ENNReal.ofReal s) atTop
        ≤ Filter.liminf (fun s : Time => (world ω).alignedAccruedCost
          (τ.plays (world ω) lookahead) c (T_sw + W) s / ENNReal.ofReal s) atTop) :
    τ.expectedCost P world lookahead c ≤ ENNReal.ofReal C₂ ∧
      τ.alignedRestartExpectedCost lam hlam P world (fun _ => T_sw) lookahead c
        ≤ ENNReal.ofReal (C₂ + lam * W * C_trans) := by
  have hpost_asymp : ∫⁻ ω, longRun ((world ω).alignedAccruedCost
      (τ.plays (world ω) lookahead) c (T_sw + W)) ∂P ≤ ENNReal.ofReal C₂ :=
    lintegral_longRun_le_of_expected_bound hmeas_post (B := 0) ENNReal.zero_ne_top
      (fun s hs => by simpa only [zero_add] using hpost_exp s hs) hlim
  exact forgettingEpoch_postSwitch_cost_le τ lookahead c hW hCtrans hC₂ hlam
    hmeas hpre htrans hpost_exp hpost_asymp

/-- **Strict post-switch separation on ONE non-stationary spliced world
(honest asymptotic form):** on `spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw`
under `P₁.prod P₂`, a forgetting-epoch solution `τ_adapt` with a.s. finite
pre-switch cost on `(-∞, T_sw)`, a.s. finite adaptation transient on
`[T_sw, T_sw + W)`, and post-window asymptotic expected cost rate `≤ C₂`
strictly beats any causal solution `τ_frozen` whose post-switch buffer stays at
most `L_calm`, whenever `ENNReal.ofReal C₂` lies below `f₂`'s post-switch outage
or link-pause stall floor at `L_calm`. Uses zero vacuous pathwise uniform linear
bounds. -/
theorem forgettingEpoch_beats_frozen_splicedWorld
    {m : StreamingWorld.Told H R} (hR : 0 < R)
    {f₁ f₂ : StreamingWorld.Member m}
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {world₁ : Ω₁ → World H R} {world₂ : Ω₂ → World H R}
    (hH₁ : StreamingWorld.Holds m f₁ P₁ world₁)
    (hH₂ : StreamingWorld.Holds m f₂ P₂ world₂)
    (T_sw : Time) {r : Fin R} (hr : m.host r ≠ m.sender)
    {Msg₁ Msg₂ : Type}
    (τ_adapt : CodedSolution H R Msg₁) (τ_frozen : CodedSolution H R Msg₂)
    (lookahead : ℕ+) (c : Weights)
    {u L_calm D ℓ W C₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hL : 0 ≤ L_calm) (hℓ : 0 < ℓ) (hℓD : ℓ < D)
    (hW : 0 ≤ W)
    (hsep : ENNReal.ofReal C₂
      < max (postSwitchOutageFloor m f₂ c r u L_calm D ℓ)
          (postSwitchLinkPauseFloor m f₂ c r u L_calm D ℓ))
    (hpre : ∀ᵐ p ∂(P₁.prod P₂),
      (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).accruedCost
        (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        c T_sw ≠ ⊤)
    (htrans : ∀ᵐ p ∂(P₁.prod P₂),
      (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).alignedAccruedCost
        (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        c T_sw W ≠ ⊤)
    (hpost : ∫⁻ p, longRun
        ((spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).alignedAccruedCost
          (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
          c (T_sw + W)) ∂(P₁.prod P₂) ≤ ENNReal.ofReal C₂)
    (hframes : τ_frozen.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : ∀ᵐ p ∂(P₁.prod P₂),
      τ_frozen.WithinStep (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead u)
    (hbuf : ∀ᵐ p ∂(P₁.prod P₂),
      PostSwitchBufferBounded
        (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw)
        (τ_frozen.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        r T_sw L_calm) :
    let splicedW : Ω₁ × Ω₂ → World H R := fun p =>
      spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw
    τ_adapt.expectedCost (P₁.prod P₂) splicedW lookahead c
      < τ_frozen.expectedCost (P₁.prod P₂) splicedW lookahead c := by
  have hpreW : ∀ᵐ p ∂(P₁.prod P₂),
      (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).accruedCost
        (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        c (T_sw + W) ≠ ⊤ := by
    filter_upwards [hpre, htrans] with p hp ht
    rw [← (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).accruedCost_add_alignedAccruedCost
      _ c hW]
    exact ENNReal.add_ne_top.mpr ⟨hp, ht⟩
  have hadapt := cumulative_postSwitch_cost_le τ_adapt lookahead c hpreW hpost
  have hfrozen := frozenLevel_postSwitch_stall_ge hR hH₁ hH₂ T_sw hr τ_frozen lookahead c
    hu0 hu1 hL hℓ hℓD hframes hstep hbuf
  exact lt_of_le_of_lt hadapt (lt_of_lt_of_le hsep hfrozen)

/-- **Joint strict spliced-world separation + aligned Poisson-restart transient
bound from purely expectation-based hypotheses:** proves both strict long-run
dominance `τ_adapt.expectedCost < τ_frozen.expectedCost` and explicit finite-
horizon aligned restart cost `≤ ENNReal.ofReal (C₂ + lam * W * C_trans)` on
`spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw` under `P₁.prod P₂`, with
zero pathwise uniform linear bounds. -/
theorem forgettingEpoch_beats_frozen_splicedWorld_of_expected
    {m : StreamingWorld.Told H R} (hR : 0 < R)
    {f₁ f₂ : StreamingWorld.Member m}
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {world₁ : Ω₁ → World H R} {world₂ : Ω₂ → World H R}
    (hH₁ : StreamingWorld.Holds m f₁ P₁ world₁)
    (hH₂ : StreamingWorld.Holds m f₂ P₂ world₂)
    (T_sw : Time) {r : Fin R} (hr : m.host r ≠ m.sender)
    {Msg₁ Msg₂ : Type}
    (τ_adapt : CodedSolution H R Msg₁) (τ_frozen : CodedSolution H R Msg₂)
    (lookahead : ℕ+) (c : Weights)
    {u L_calm D ℓ W C_trans C₂ lam : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hL : 0 ≤ L_calm) (hℓ : 0 < ℓ) (hℓD : ℓ < D)
    (hW : 0 ≤ W) (hCtrans : 0 ≤ C_trans) (hC₂ : 0 ≤ C₂) (hlam : 0 < lam)
    (hsep : ENNReal.ofReal C₂
      < max (postSwitchOutageFloor m f₂ c r u L_calm D ℓ)
          (postSwitchLinkPauseFloor m f₂ c r u L_calm D ℓ))
    (hmeas : ∀ t, AEMeasurable
      (fun p : Ω₁ × Ω₂ =>
        (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).alignedAccruedCost
          (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
          c T_sw t)
      (P₁.prod P₂))
    (hpre : ∀ᵐ p ∂(P₁.prod P₂),
      (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).accruedCost
        (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        c T_sw ≠ ⊤)
    (htrans : ∫⁻ p, (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).alignedAccruedCost
        (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        c T_sw W ∂(P₁.prod P₂) ≤ ENNReal.ofReal (C_trans * W))
    (hpost_exp : ∀ s > 0,
      ∫⁻ p, (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).alignedAccruedCost
        (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        c (T_sw + W) s ∂(P₁.prod P₂) ≤ ENNReal.ofReal C₂ * ENNReal.ofReal s)
    (hpost_asymp : ∫⁻ p, longRun
        ((spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw).alignedAccruedCost
          (τ_adapt.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
          c (T_sw + W)) ∂(P₁.prod P₂) ≤ ENNReal.ofReal C₂)
    (hframes : τ_frozen.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : ∀ᵐ p ∂(P₁.prod P₂),
      τ_frozen.WithinStep (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead u)
    (hbuf : ∀ᵐ p ∂(P₁.prod P₂),
      PostSwitchBufferBounded
        (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw)
        (τ_frozen.plays (spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw) lookahead)
        r T_sw L_calm) :
    let splicedW : Ω₁ × Ω₂ → World H R := fun p =>
      spliceWorldAt (world₁ p.1) (world₂ p.2).network T_sw
    τ_adapt.expectedCost (P₁.prod P₂) splicedW lookahead c
        < τ_frozen.expectedCost (P₁.prod P₂) splicedW lookahead c
      ∧ τ_adapt.alignedRestartExpectedCost lam hlam (P₁.prod P₂) splicedW
          (fun _ => T_sw) lookahead c
        ≤ ENNReal.ofReal (C₂ + lam * W * C_trans) := by
  have _ : IsProbabilityMeasure P₁ := (Classical.choose_spec hH₁).1.prob
  have _ : IsProbabilityMeasure P₂ := (Classical.choose_spec hH₂).1.prob
  have _ : IsProbabilityMeasure (P₁.prod P₂) := Measure.prod.instIsProbabilityMeasure P₁ P₂
  have hboth := forgettingEpoch_postSwitch_cost_le τ_adapt lookahead c hW hCtrans hC₂ hlam
    hmeas hpre htrans hpost_exp hpost_asymp
  have hfrozen := frozenLevel_postSwitch_stall_ge hR hH₁ hH₂ T_sw hr τ_frozen lookahead c
    hu0 hu1 hL hℓ hℓD hframes hstep hbuf
  exact ⟨lt_of_le_of_lt hboth.1 (lt_of_lt_of_le hsep hfrozen), hboth.2⟩

end ForgettingEpoch

end SplicedWorld

end Unisono.Spec.RegimeSwitch
