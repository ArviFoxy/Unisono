/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Objectives
public import Unisono.Spec.Optimality
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Renewal and Poisson-restart expected cost

When hosts or audio streams restart and clear their in-memory state, a solution
starts over from scratch. Under a Poisson restart process of rate `lam > 0`,
each session has an independent exponentially distributed duration `τ ~ Exp(lam)`
with mean `E[τ] = 1 / lam`. By the renewal-reward theorem, the long-run
time-averaged cost across independent sessions is

  `E[accrued τ] / E[τ] = lam * E[accrued τ]`.

This module defines:

* `World.accruedCost` and `Solution.accruedCost`: the weighted sum of the six
  approved objectives accrued up to true time `T` (`Objectives.lean`).
* `expSessionMeasure`: the exponential probability law of a session duration
  `τ ~ Exp(lam)` on `(0, ∞)`.
* `renewalCost`, `Solution.restartCost`, and `restartExpectedCost`: the
  renewal-reward time-averaged cost over an `Exp(lam)` random session horizon
  in a deterministic or random world.
* `World.alignedAccruedCost`: the cost accrued in a session that starts at a
  given true time, additive over the phases of the session.
* `alignedRenewalCost` and `alignedRestartExpectedCost`: the renewal-reward
  cost of sessions measured from their start instead of from true time `0`, with
  the exact renewal formula (`alignedRenewalCost_eq_lintegral_expSessionMeasure`,
  `alignedRenewalCost_eq_lintegral_expected`).
* `RestartOptimalWithin`: the restart-aware analogue of `OptimalWithin`.
* **Fast-convergence upper bound** (`restartExpectedCost_le_of_fast_convergence`
  and `limsup_restartExpectedCost_le`): a solution that converges within finite
  time `T_conv` to steady-state cost rate `C_inf` with transient excess rate at
  most `M_init` satisfies
  `restartExpectedCost lam hlam ... ≤ C_inf + lam * T_conv * M_init`,
  and therefore converges to at most `C_inf` as `lam → 0⁺`.
* **Fast-convergence upper bounds on expectations**
  (`alignedRenewalCost_le_of_expected_transient`,
  `alignedRestartExpectedCost_le_of_expected_bound`,
  `alignedRestartExpectedCost_le_of_expected_phases`): if the expected cost accrued
  in a session of length `t` is at most `B_boot + C_ss t`, the aligned cost is at
  most `lam B_boot + C_ss`. No path needs a bound, so pauses and runs of losses may
  be unbounded.
* **Slow-adaptation impossibility** (`restartExpectedCost_ge_of_slow_adaptation`,
  `restartExpectedCost_ge_of_suboptimal_fraction`, and
  `restartExpectedCost_ge_of_slow_adaptation_small_rate`): any solution whose
  latency or buffer target stays suboptimal by excess rate `Δ > 0` for fraction
  at least `α > 0` of a warm-up horizon `[0, T]` pays an irreducible `Ω(lam)`
  restart penalty above the steady-state floor `C_inf`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## Accrued cost up to a finite horizon -/

namespace World

/-- The weighted sum of the six approved objectives accrued by `plays` in world
`w` up to true time `T`. -/
def accruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights) (T : Time) :
    ℝ≥0∞ :=
  c.sync * w.accruedFrames (w.syncCost plays) T
    + c.latency * w.accruedFrames (w.latencyCost plays) T
    + c.tracking * w.accruedFrames (w.trackingCost plays) T
    + c.roughness * w.accruedOutputs (w.roughnessCost plays) T
    + c.missed * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
    + c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T

/-- The long-run cost of a playback is the `longRun` average of `accruedCost`. -/
theorem cost_eq_longRun_accruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) :
    w.cost plays c = longRun (w.accruedCost plays c) := rfl

theorem accruedFrames_monotone (w : World H R) (cost : ℕ → ℝ≥0∞) :
    Monotone (w.accruedFrames cost) := by
  intro T₁ T₂ hT
  unfold accruedFrames
  refine tsum_le_tsum fun n => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hT) h2
  · exact zero_le
  · exact le_rfl

theorem accruedOutputs_monotone (w : World H R) (cost : Fin R → ℕ → ℝ≥0∞) :
    Monotone (w.accruedOutputs cost) := by
  intro T₁ T₂ hT
  unfold accruedOutputs
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hT) h2
  · exact zero_le
  · exact le_rfl

/-- Accrued cost is monotone in the horizon `T`. -/
theorem accruedCost_monotone (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights) :
    Monotone (w.accruedCost plays c) := by
  intro T₁ T₂ hT
  unfold accruedCost
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact mul_le_mul_right (w.accruedFrames_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedFrames_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedFrames_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ hT) _

/-- Accrued cost is a measurable function of the horizon `T`. -/
theorem accruedCost_measurable (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights) :
    Measurable (w.accruedCost plays c) :=
  (w.accruedCost_monotone plays c).measurable

/-- Latency accrued cost alone lower-bounds total accrued cost. -/
theorem latency_le_accruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (T : Time) :
    (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
      ≤ w.accruedCost plays c T := by
  unfold accruedCost
  exact le_trans (le_add_left le_rfl)
    (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add)))

/-- Tracking accrued cost alone lower-bounds total accrued cost. -/
theorem tracking_le_accruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (T : Time) :
    (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
      ≤ w.accruedCost plays c T := by
  unfold accruedCost
  exact le_trans (le_add_left le_rfl)
    (le_trans le_self_add (le_trans le_self_add le_self_add))

/-- Concrete bridge to `Objectives.lean`: if a playback's per-frame latency
cost stays at least `L_opt` on all frames captured in `[0, t]` and exceeds
`L_opt` by at least `Δ_lat` on frames satisfying `S`, then `accruedCost`
exceeds the corresponding weighted capture-time sum. -/
theorem accruedCost_ge_of_suboptimal_latency_frames
    (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    {L_opt Δ_lat : ℝ} (hL : 0 ≤ L_opt) (hΔ : 0 ≤ Δ_lat) (t : Time)
    (S : ℕ → Prop) [DecidablePred S]
    (hbase : ∀ n, w.source.capture n < t → ENNReal.ofReal L_opt ≤ w.latencyCost plays n)
    (hexcess : ∀ n, S n → w.source.capture n < t →
      ENNReal.ofReal (L_opt + Δ_lat) ≤ w.latencyCost plays n) :
    (c.latency : ℝ≥0∞)
      * (ENNReal.ofReal L_opt
          * (∑' n, if w.source.capture n < t then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + ENNReal.ofReal Δ_lat
          * (∑' n, if S n ∧ w.source.capture n < t then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
      ≤ w.accruedCost plays c t := by
  refine le_trans ?_ (w.latency_le_accruedCost plays c t)
  refine mul_le_mul_right ?_ _
  unfold World.accruedFrames
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun n => ?_
  by_cases hlt : w.source.capture n < t
  · by_cases hS : S n
    · simp only [hlt, hS, and_self, ite_true]
      rw [← add_mul, ← ENNReal.ofReal_add hL hΔ]
      exact mul_le_mul_left (hexcess n hS hlt) _
    · simp only [hlt, hS, false_and, ite_true, ite_false, mul_zero, add_zero]
      exact mul_le_mul_left (hbase n hlt) _
  · simp [hlt]

end World

/-! ## Cost accrued from the start of a session -/

namespace World

/-- A cost of each frame of the source, counted only for the frames captured at
time `t₀` or later. -/
def framesFrom (w : World H R) (t₀ : Time) (cost : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  if t₀ ≤ w.source.capture n then cost n else 0

/-- A cost of each output sample, counted only for the samples that leave at
time `t₀` or later. -/
def outputsFrom (w : World H R) (t₀ : Time) (cost : Fin R → ℕ → ℝ≥0∞) (r : Fin R) (k : ℕ) :
    ℝ≥0∞ :=
  if t₀ ≤ (w.speaker r).out k then cost r k else 0

/-- **The cost accrued in a session.** The weighted sum of the six approved
objectives accrued by `plays` in world `w` over the first `t` seconds of a
session that starts at true time `t₀`: over the frames captured, and the output
samples that leave, in `[t₀, t₀ + t)`. Unlike `accruedCost`, it does not depend on
what true time `0` is. -/
def alignedAccruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (t₀ t : Time) : ℝ≥0∞ :=
  c.sync * w.accruedFrames (w.framesFrom t₀ (w.syncCost plays)) (t₀ + t)
    + c.latency * w.accruedFrames (w.framesFrom t₀ (w.latencyCost plays)) (t₀ + t)
    + c.tracking * w.accruedFrames (w.framesFrom t₀ (w.trackingCost plays)) (t₀ + t)
    + c.roughness * w.accruedOutputs (w.outputsFrom t₀ (w.roughnessCost plays)) (t₀ + t)
    + c.missed * w.accruedOutputs
        (w.outputsFrom t₀ fun r k => (missedAt (plays r) k : ℝ≥0∞)) (t₀ + t)
    + c.discontinuities * w.accruedOutputs
        (w.outputsFrom t₀ fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) (t₀ + t)

/-- The frames captured before `t₀` and those captured from `t₀` to `t₀ + t`. -/
theorem accruedFrames_add_framesFrom (w : World H R) (cost : ℕ → ℝ≥0∞) {t₀ t : Time}
    (ht : 0 ≤ t) :
    w.accruedFrames cost t₀ + w.accruedFrames (w.framesFrom t₀ cost) (t₀ + t)
      = w.accruedFrames cost (t₀ + t) := by
  unfold accruedFrames framesFrom
  rw [← tsum_add]
  refine tsum_congr fun n => ?_
  by_cases h : w.source.capture n < t₀
  · simp [h, not_le.2 h, lt_of_lt_of_le h (le_add_of_nonneg_right ht)]
  · simp [h, not_lt.1 h]

/-- The output samples that leave before `t₀` and those that leave from `t₀` to
`t₀ + t`. -/
theorem accruedOutputs_add_outputsFrom (w : World H R) (cost : Fin R → ℕ → ℝ≥0∞) {t₀ t : Time}
    (ht : 0 ≤ t) :
    w.accruedOutputs cost t₀ + w.accruedOutputs (w.outputsFrom t₀ cost) (t₀ + t)
      = w.accruedOutputs cost (t₀ + t) := by
  unfold accruedOutputs outputsFrom
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← tsum_add]
  refine tsum_congr fun k => ?_
  by_cases h : (w.speaker r).out k < t₀
  · simp [h, not_le.2 h, lt_of_lt_of_le h (le_add_of_nonneg_right ht)]
  · simp [h, not_lt.1 h]

/-- **What accrues up to the end of a session is what accrues before it starts and
in it.** -/
theorem accruedCost_add_alignedAccruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) {t₀ t : Time} (ht : 0 ≤ t) :
    w.accruedCost plays c t₀ + w.alignedAccruedCost plays c t₀ t
      = w.accruedCost plays c (t₀ + t) := by
  unfold accruedCost alignedAccruedCost
  rw [← w.accruedFrames_add_framesFrom (w.syncCost plays) ht,
    ← w.accruedFrames_add_framesFrom (w.latencyCost plays) ht,
    ← w.accruedFrames_add_framesFrom (w.trackingCost plays) ht,
    ← w.accruedOutputs_add_outputsFrom (w.roughnessCost plays) ht,
    ← w.accruedOutputs_add_outputsFrom (fun r k => (missedAt (plays r) k : ℝ≥0∞)) ht,
    ← w.accruedOutputs_add_outputsFrom (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) ht]
  ring

/-- When finitely much accrues before a session starts, the cost accrued in it is
the difference of the accrued costs at its end and at its start. -/
theorem alignedAccruedCost_eq_sub (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    {t₀ t : Time} (ht : 0 ≤ t) (hfin : w.accruedCost plays c t₀ ≠ ⊤) :
    w.alignedAccruedCost plays c t₀ t
      = w.accruedCost plays c (t₀ + t) - w.accruedCost plays c t₀ :=
  ENNReal.eq_sub_of_add_eq hfin
    ((add_comm _ _).trans (w.accruedCost_add_alignedAccruedCost plays c ht))

/-- Nothing accrues in a session that has not lasted. -/
theorem alignedAccruedCost_of_nonpos (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (t₀ : Time) {t : Time} (ht : t ≤ 0) : w.alignedAccruedCost plays c t₀ t = 0 := by
  have hF : ∀ cost : ℕ → ℝ≥0∞, w.accruedFrames (w.framesFrom t₀ cost) (t₀ + t) = 0 := fun cost => by
    unfold accruedFrames framesFrom
    refine tsum_eq_zero_iff.2 fun n => ?_
    split_ifs with h1 h2
    · linarith
    · rw [zero_mul]
    · rfl
  have hO : ∀ cost : Fin R → ℕ → ℝ≥0∞,
      w.accruedOutputs (w.outputsFrom t₀ cost) (t₀ + t) = 0 := fun cost => by
    unfold accruedOutputs outputsFrom
    rw [Finset.sum_eq_zero fun r _ => tsum_eq_zero_iff.2 fun k => ?_, mul_zero]
    split_ifs with h1 h2
    · linarith
    · rfl
    · rfl
  unfold alignedAccruedCost
  simp only [hF, hO, mul_zero, add_zero]

/-- The cost accrued in a session is monotone in its duration. -/
theorem alignedAccruedCost_monotone (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (t₀ : Time) : Monotone (w.alignedAccruedCost plays c t₀) := by
  intro s t hst
  have h : t₀ + s ≤ t₀ + t := by linarith
  unfold alignedAccruedCost
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact mul_le_mul_right (w.accruedFrames_monotone _ h) _
  · exact mul_le_mul_right (w.accruedFrames_monotone _ h) _
  · exact mul_le_mul_right (w.accruedFrames_monotone _ h) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ h) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ h) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ h) _

/-- The cost accrued in a session is a measurable function of its duration. -/
theorem alignedAccruedCost_measurable (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (t₀ : Time) : Measurable (w.alignedAccruedCost plays c t₀) :=
  (w.alignedAccruedCost_monotone plays c t₀).measurable

/-- The cost accrued in a session is at most what accrues up to its end. -/
theorem alignedAccruedCost_le_accruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (t₀ t : Time) :
    w.alignedAccruedCost plays c t₀ t ≤ w.accruedCost plays c (t₀ + t) := by
  rcases le_total 0 t with ht | ht
  · rw [← w.accruedCost_add_alignedAccruedCost plays c ht]
    exact le_add_self
  · rw [w.alignedAccruedCost_of_nonpos plays c t₀ ht]
    exact zero_le

/-- **The cost accrued in a session is additive over its phases**: in the first `s`
seconds and in the `t` seconds after them. -/
theorem alignedAccruedCost_add (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (t₀ : Time) {s t : Time} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    w.alignedAccruedCost plays c t₀ (s + t)
      = w.alignedAccruedCost plays c t₀ s + w.alignedAccruedCost plays c (t₀ + s) t := by
  have hF : ∀ cost : ℕ → ℝ≥0∞, w.accruedFrames (w.framesFrom t₀ cost) (t₀ + (s + t))
      = w.accruedFrames (w.framesFrom t₀ cost) (t₀ + s)
        + w.accruedFrames (w.framesFrom (t₀ + s) cost) (t₀ + s + t) := fun cost => by
    have hcomp : w.framesFrom (t₀ + s) (w.framesFrom t₀ cost) = w.framesFrom (t₀ + s) cost := by
      funext n
      unfold framesFrom
      split_ifs with h1 h2
      · rfl
      · linarith
      · rfl
    rw [← add_assoc, ← w.accruedFrames_add_framesFrom (w.framesFrom t₀ cost) ht, hcomp]
  have hO : ∀ cost : Fin R → ℕ → ℝ≥0∞, w.accruedOutputs (w.outputsFrom t₀ cost) (t₀ + (s + t))
      = w.accruedOutputs (w.outputsFrom t₀ cost) (t₀ + s)
        + w.accruedOutputs (w.outputsFrom (t₀ + s) cost) (t₀ + s + t) := fun cost => by
    have hcomp : w.outputsFrom (t₀ + s) (w.outputsFrom t₀ cost) = w.outputsFrom (t₀ + s) cost := by
      funext r k
      unfold outputsFrom
      split_ifs with h1 h2
      · rfl
      · linarith
      · rfl
    rw [← add_assoc, ← w.accruedOutputs_add_outputsFrom (w.outputsFrom t₀ cost) ht, hcomp]
  unfold alignedAccruedCost
  rw [hF, hF, hF, hO, hO, hO]
  ring

end World

variable {Msg : Type} [DecidableEq H]

/-- The accrued cost of a solution `σ` in world `w` up to true time `T`. -/
def Solution.accruedCost (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    (c : Weights) (T : Time) : ℝ≥0∞ :=
  w.accruedCost (σ.plays w lookahead) c T

theorem Solution.accruedCost_monotone (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    (c : Weights) :
    Monotone (σ.accruedCost w lookahead c) :=
  w.accruedCost_monotone (σ.plays w lookahead) c

theorem Solution.accruedCost_measurable (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    (c : Weights) :
    Measurable (σ.accruedCost w lookahead c) :=
  w.accruedCost_measurable (σ.plays w lookahead) c

/-! ## Exponential session-horizon measure and elementary integrals -/

/-- The exponential probability law `Exp(lam)` on `(0, ∞)` representing the
random duration of a session between Poisson restarts of rate `lam`. -/
def expSessionMeasure (lam : ℝ) : Measure Time :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t =>
    ENNReal.ofReal (lam * Real.exp (-lam * t))

theorem measurable_expDensity (lam : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (lam * Real.exp (-lam * t)) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))

private theorem hasDerivAt_neg_add_inv_mul_exp {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt (fun x : ℝ => -(x + 1 / lam) * Real.exp (-lam * x))
      (t * (lam * Real.exp (-lam * t))) t := by
  have h1 : HasDerivAt (fun x : ℝ => -(x + 1 / lam)) (-1) t := by
    have hadd : HasDerivAt (fun x : ℝ => x + 1 / lam) 1 t := (hasDerivAt_id t).add_const (1 / lam)
    exact hadd.neg
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-lam * x)) (Real.exp (-lam * t) * (-lam)) t := by
    have ha : HasDerivAt (fun x : ℝ => -lam * x) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    exact ha.exp
  convert h1.mul h2 using 1
  field_simp [hlam.ne']
  ring

private theorem tendsto_neg_add_inv_mul_exp {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ => -(x + 1 / lam) * Real.exp (-lam * x)) atTop (nhds 0) := by
  have h_mul : Tendsto (fun x : ℝ => lam * x) atTop atTop :=
    Tendsto.const_mul_atTop hlam tendsto_id
  have h_uexp : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (nhds 0) := by
    simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h_xexp : Tendsto (fun x : ℝ => x * Real.exp (-lam * x)) atTop (nhds 0) := by
    have hdiv : Tendsto (fun x : ℝ => (1 / lam) * ((lam * x) * Real.exp (-(lam * x))))
        atTop (nhds ((1 / lam) * 0)) := (h_uexp.comp h_mul).const_mul (1 / lam)
    rw [mul_zero] at hdiv
    refine hdiv.congr fun x => ?_
    rw [neg_mul]
    field_simp [hlam.ne']
  have h_exp : Tendsto (fun x : ℝ => Real.exp (-lam * x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id)
  have hsub : Tendsto (fun x : ℝ => -(x * Real.exp (-lam * x)) - (1 / lam) * Real.exp (-lam * x))
      atTop (nhds (-0 - (1 / lam) * 0)) := h_xexp.neg.sub (h_exp.const_mul (1 / lam))
  rw [neg_zero, mul_zero, sub_zero] at hsub
  refine hsub.congr fun x => ?_
  ring

theorem integral_exp_density_Ioi {lam a : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi a, lam * Real.exp (-lam * t) ∂volume = Real.exp (-lam * a) := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun x => -Real.exp (-lam * x)) (lam * Real.exp (-lam * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun x => -lam * x) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    convert h1.exp.neg using 1
    ring
  have hlim : Tendsto (fun x => -Real.exp (-lam * x)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x => -lam * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ lam * Real.exp (-lam * t) := fun t _ =>
    mul_nonneg hlam.le (Real.exp_pos _).le
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  simpa using h

theorem lintegral_exp_density_Ioi {lam a : ℝ} (hlam : 0 < lam) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (lam * Real.exp (-lam * t)) ∂volume
      = ENNReal.ofReal (Real.exp (-lam * a)) := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun x => -Real.exp (-lam * x)) (lam * Real.exp (-lam * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun x => -lam * x) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    convert h1.exp.neg using 1
    ring
  have hlim : Tendsto (fun x => -Real.exp (-lam * x)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x => -lam * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ lam * Real.exp (-lam * t) := fun t _ =>
    mul_nonneg hlam.le (Real.exp_pos _).le
  have hint : IntegrableOn (fun t => lam * Real.exp (-lam * t)) (Set.Ioi a) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t => mul_nonneg hlam.le (Real.exp_pos _).le),
    integral_exp_density_Ioi hlam]

theorem expSessionMeasure_isProbabilityMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (expSessionMeasure lam) := by
  refine ⟨?_⟩
  rw [expSessionMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_exp_density_Ioi hlam]
  simp

theorem expSessionMeasure_Ici {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    expSessionMeasure lam (Set.Ici T) = ENNReal.ofReal (Real.exp (-lam * T)) := by
  rw [expSessionMeasure, withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  have hsub : (Set.Ici T ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi T := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hdiff : (Set.Ici T ∩ Set.Ioi (0 : ℝ)) \ Set.Ioi T ⊆ {T} := fun t ht => by
        rcases eq_or_lt_of_le ht.1.1 with rfl | hlt
        · exact rfl
        · exact absurd hlt ht.2
      exact measure_mono_null hdiff (by simp)
    · have hdiff : Set.Ioi T \ (Set.Ici T ∩ Set.Ioi (0 : ℝ)) = ∅ := by
        ext t
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ici,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro ht h
        exact absurd (lt_of_le_of_lt hT ht) (h ht.le)
      rw [hdiff, measure_empty]
  rw [Measure.restrict_congr_set hsub, lintegral_exp_density_Ioi hlam]

theorem lintegral_expSessionMeasure {lam : ℝ} {f : Time → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂(expSessionMeasure lam)
      = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-lam * t)) * f t ∂volume := by
  unfold expSessionMeasure
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_expDensity lam) hf

theorem integral_mul_exp_density_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), t * (lam * Real.exp (-lam * t)) ∂volume = 1 / lam := by
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ t * (lam * Real.exp (-lam * t)) := fun t ht =>
    mul_nonneg (Set.mem_Ioi.mp ht).le (mul_nonneg hlam.le (Real.exp_pos _).le)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t _ => hasDerivAt_neg_add_inv_mul_exp hlam t) hnn (tendsto_neg_add_inv_mul_exp hlam)
  simpa using h

/-- The mean duration of an `Exp(lam)` session is `1 / lam`. -/
theorem lintegral_id_expSessionMeasure {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ t, ENNReal.ofReal t ∂(expSessionMeasure lam) = ENNReal.ofReal (1 / lam) := by
  rw [lintegral_expSessionMeasure ENNReal.measurable_ofReal]
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ t * (lam * Real.exp (-lam * t)) := fun t ht =>
    mul_nonneg (Set.mem_Ioi.mp ht).le (mul_nonneg hlam.le (Real.exp_pos _).le)
  have hint : IntegrableOn (fun t => t * (lam * Real.exp (-lam * t))) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun t _ => hasDerivAt_neg_add_inv_mul_exp hlam t) hnn (tendsto_neg_add_inv_mul_exp hlam)
  have heq_fn : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (lam * Real.exp (-lam * t)) * ENNReal.ofReal t
        = ENNReal.ofReal (t * (lam * Real.exp (-lam * t))) := fun t _ => by
    rw [← ENNReal.ofReal_mul (mul_nonneg hlam.le (Real.exp_pos _).le), mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq_fn,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn)),
    integral_mul_exp_density_Ioi hlam]

/-- Exact expectation of `min τ T` for `τ ~ Exp(lam)`:
`E[min τ T] = (1 - exp (-lam * T)) / lam`. -/
theorem lintegral_min_expSessionMeasure {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    ∫⁻ t, ENNReal.ofReal (min t T) ∂(expSessionMeasure lam)
      = ENNReal.ofReal ((1 - Real.exp (-lam * T)) / lam) := by
  have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (min t T) := by fun_prop
  rw [lintegral_expSessionMeasure hmeas]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi_same
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 :
      ∫⁻ t in Set.Ioc (0 : ℝ) T,
          ENNReal.ofReal (lam * Real.exp (-lam * t)) * ENNReal.ofReal (min t T) ∂volume
        = ENNReal.ofReal ((1 - Real.exp (-lam * T)) / lam - T * Real.exp (-lam * T)) := by
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) T,
        ENNReal.ofReal (lam * Real.exp (-lam * t)) * ENNReal.ofReal (min t T)
          = ENNReal.ofReal (t * (lam * Real.exp (-lam * t))) := fun t ht => by
      rw [min_eq_left ht.2, ← ENNReal.ofReal_mul (mul_nonneg hlam.le (Real.exp_pos _).le),
        mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
    have hcont : Continuous fun t : ℝ => t * (lam * Real.exp (-lam * t)) :=
      continuous_id.mul
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hint : IntegrableOn (fun t : ℝ => t * (lam * Real.exp (-lam * t))) (Set.Ioc 0 T) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) T, 0 ≤ t * (lam * Real.exp (-lam * t)) := fun t ht =>
      mul_nonneg ht.1.le (mul_nonneg hlam.le (Real.exp_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnn))]
    congr 1
    rw [← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_neg_add_inv_mul_exp hlam t) (hcont.intervalIntegrable 0 T)]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hlam.ne']
    ring
  have hpart2 :
      ∫⁻ t in Set.Ioi T,
          ENNReal.ofReal (lam * Real.exp (-lam * t)) * ENNReal.ofReal (min t T) ∂volume
        = ENNReal.ofReal (T * Real.exp (-lam * T)) := by
    have hcongr : ∀ t ∈ Set.Ioi T,
        ENNReal.ofReal (lam * Real.exp (-lam * t)) * ENNReal.ofReal (min t T)
          = ENNReal.ofReal (lam * Real.exp (-lam * t)) * ENNReal.ofReal T := fun t ht => by
      rw [min_eq_right (Set.mem_Ioi.mp ht).le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_mul_const _ (measurable_expDensity lam),
      lintegral_exp_density_Ioi hlam,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  rw [hpart1, hpart2]
  have h1_nn : 0 ≤ (1 - Real.exp (-lam * T)) / lam - T * Real.exp (-lam * T) := by
    have hexp : 1 + lam * T ≤ Real.exp (lam * T) := by linarith [Real.add_one_le_exp (lam * T)]
    have hpos : 0 < Real.exp (lam * T) := Real.exp_pos _
    have hmul : (1 + lam * T) * Real.exp (-lam * T) ≤ 1 := by
      have hinv : Real.exp (-lam * T) = (Real.exp (lam * T))⁻¹ := by
        rw [← Real.exp_neg, neg_mul]
      rw [hinv, ← div_eq_mul_inv, div_le_one hpos]
      exact hexp
    have hstep : 0 ≤ 1 - Real.exp (-lam * T) - lam * T * Real.exp (-lam * T) := by linarith
    have hdiv : 0 ≤ (1 - Real.exp (-lam * T) - lam * T * Real.exp (-lam * T)) / lam :=
      div_nonneg hstep hlam.le
    calc 0 ≤ (1 - Real.exp (-lam * T) - lam * T * Real.exp (-lam * T)) / lam := hdiv
      _ = (1 - Real.exp (-lam * T)) / lam - T * Real.exp (-lam * T) := by
        field_simp [hlam.ne']
  have h2_nn : 0 ≤ T * Real.exp (-lam * T) := mul_nonneg hT (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add h1_nn h2_nn]
  congr 1
  ring

/-! ## Renewal / Poisson-restart expected cost -/

/-- Renewal-reward time-averaged cost of an accrued cost process over an
`Exp(lam)` random session horizon: `E[accrued τ] / E[τ] = lam * E[accrued τ]`. -/
def renewalCost (lam : ℝ) (accrued : Time → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal lam * ∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (lam * Real.exp (-lam * t)) * accrued t ∂volume

/-- For any measurable accrued cost process (in particular any monotone one,
such as `World.accruedCost`), `renewalCost` equals `lam * E_{τ ~ Exp(lam)}[accrued τ]`. -/
theorem renewalCost_eq_lintegral_expSessionMeasure {lam : ℝ} {accrued : Time → ℝ≥0∞}
    (hmeas : Measurable accrued) :
    renewalCost lam accrued = ENNReal.ofReal lam * ∫⁻ t, accrued t ∂(expSessionMeasure lam) := by
  rw [renewalCost, lintegral_expSessionMeasure hmeas]

/-- Renewal / Poisson-restart cost of a solution `σ` in a single world `w`,
when sessions restart at Poisson rate `lam > 0` and clear host state. -/
def Solution.restartCost (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    (c : Weights) (lam : ℝ) : ℝ≥0∞ :=
  renewalCost lam (σ.accruedCost w lookahead c)

/-- **Renewal / Poisson-restart expected cost** of a solution `σ` in a random
world `(P, world)` when host/stream restarts arrive as a Poisson process of
rate `lam > 0` (session horizon `τ ~ Exp(lam)`), clearing host state at each
restart. -/
def restartExpectedCost (lam : ℝ) (_hlam : 0 < lam) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (world : Ω → World H R) (σ : Solution H R Msg) (lookahead : ℕ+)
    (c : Weights) : ℝ≥0∞ :=
  ∫⁻ ω, σ.restartCost (world ω) lookahead c lam ∂P

/-- Restart-aware optimality within margin `ε`, mirroring `OptimalWithin` for
the Poisson-restart expected cost at rate `lam > 0`. -/
def RestartOptimalWithin {ι : Type} (lam : ℝ) (hlam : 0 < lam)
    (laws : ι → RandomWorlds H R) (allowed : ι → SolutionClass H R)
    (lookahead : ℕ+) (c : Weights) (ε : ι → ℝ≥0∞) (σ : Solution H R Msg) : Prop :=
  (∀ f, ε f ≠ ⊤ → allowed f Msg σ) ∧
    ∀ (f : ι) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R),
      laws f Ω P world → ∀ (Msg' : Type) (τ : Solution H R Msg'), allowed f Msg' τ →
        restartExpectedCost lam hlam P world σ lookahead c
          ≤ restartExpectedCost lam hlam P world τ lookahead c + ε f

theorem RestartOptimalWithin.restartExpectedCost_eq {ι : Type} {lam : ℝ} {hlam : 0 < lam}
    {laws : ι → RandomWorlds H R} {allowed : ι → SolutionClass H R}
    {lookahead : ℕ+} {c : Weights} {σ : Solution H R Msg} {Msg' : Type}
    {τ : Solution H R Msg'}
    (hσ : RestartOptimalWithin lam hlam laws allowed lookahead c 0 σ)
    (hτ : RestartOptimalWithin lam hlam laws allowed lookahead c 0 τ)
    {f : ι} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World H R}
    (h : laws f Ω P world) :
    restartExpectedCost lam hlam P world σ lookahead c
      = restartExpectedCost lam hlam P world τ lookahead c := by
  refine le_antisymm ?_ ?_
  · simpa using hσ.2 f Ω P world h Msg' τ (hτ.1 f (by simp))
  · simpa using hτ.2 f Ω P world h Msg σ (hσ.1 f (by simp))

/-! ## Elementary inequalities for `1 - exp (-x)` -/

theorem one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  linarith

theorem div_one_add_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos1 : 0 < 1 + x := by linarith
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos1 h1
  have hsub : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [hpos1.ne']
    ring
  linarith

/-! ## Fast-convergence upper bound and `lam → 0⁺` limit -/

/-- Exact renewal-reward upper bound for any accrued cost process with
steady-state rate at most `C_inf` and total transient excess at most
`T_conv * M_init`. -/
theorem renewalCost_le_of_transient_bound {lam C_inf T_conv M_init : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    {accrued : Time → ℝ≥0∞}
    (hbound : ∀ t > 0, accrued t ≤ ENNReal.ofReal (C_inf * t + T_conv * M_init)) :
    renewalCost lam accrued ≤ ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
  have _ : IsProbabilityMeasure (expSessionMeasure lam) :=
    expSessionMeasure_isProbabilityMeasure hlam
  unfold renewalCost
  have hmeas_rhs : Measurable fun t : ℝ =>
      ENNReal.ofReal C_inf * ENNReal.ofReal t + ENNReal.ofReal (T_conv * M_init) := by fun_prop
  have hle_int :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-lam * t)) * accrued t ∂volume
        ≤ ∫⁻ t, (ENNReal.ofReal C_inf * ENNReal.ofReal t + ENNReal.ofReal (T_conv * M_init))
            ∂(expSessionMeasure lam) := by
    rw [lintegral_expSessionMeasure hmeas_rhs]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => mul_le_mul_right ?_ _
    have htm : ENNReal.ofReal (C_inf * t + T_conv * M_init)
        = ENNReal.ofReal C_inf * ENNReal.ofReal t + ENNReal.ofReal (T_conv * M_init) := by
      rw [ENNReal.ofReal_add (mul_nonneg hC (Set.mem_Ioi.mp ht).le) (mul_nonneg hT hM),
        ENNReal.ofReal_mul hC]
    rw [← htm]
    exact hbound t ht
  have heval : ∫⁻ t, (ENNReal.ofReal C_inf * ENNReal.ofReal t + ENNReal.ofReal (T_conv * M_init))
      ∂(expSessionMeasure lam)
      = ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam) + ENNReal.ofReal (T_conv * M_init) := by
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul _ ENNReal.measurable_ofReal,
      lintegral_id_expSessionMeasure hlam,
      lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal lam * ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (lam * Real.exp (-lam * t)) * accrued t ∂volume
      ≤ ENNReal.ofReal lam
          * (ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
            + ENNReal.ofReal (T_conv * M_init)) := by
        rw [← heval]
        exact mul_le_mul_right hle_int _
    _ = ENNReal.ofReal lam * (ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam))
          + ENNReal.ofReal lam * ENNReal.ofReal (T_conv * M_init) := mul_add _ _ _
    _ = ENNReal.ofReal C_inf + ENNReal.ofReal (lam * T_conv * M_init) := by
        congr 1
        · rw [← mul_assoc, mul_comm (ENNReal.ofReal lam), mul_assoc,
            ← ENNReal.ofReal_mul hlam.le, mul_one_div_cancel hlam.ne', ENNReal.ofReal_one, mul_one]
        · rw [← ENNReal.ofReal_mul hlam.le, mul_assoc]
    _ = ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
        rw [ENNReal.ofReal_add hC (mul_nonneg (mul_nonneg hlam.le hT) hM)]

/-- Sharper renewal-reward bound when the transient excess rate is bounded by
`M_init` during `[0, T_conv]` and zero after `T_conv`. -/
theorem renewalCost_le_of_finite_convergence {lam C_inf T_conv M_init : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    {accrued : Time → ℝ≥0∞}
    (hbound : ∀ t > 0, accrued t ≤ ENNReal.ofReal (C_inf * t + M_init * min t T_conv)) :
    renewalCost lam accrued
      ≤ ENNReal.ofReal (C_inf + M_init * (1 - Real.exp (-lam * T_conv))) := by
  have _ : IsProbabilityMeasure (expSessionMeasure lam) :=
    expSessionMeasure_isProbabilityMeasure hlam
  unfold renewalCost
  have hmeas_min0 : Measurable fun t : ℝ => ENNReal.ofReal (min t T_conv) := by fun_prop
  have hmeas_min : Measurable fun t : ℝ =>
      ENNReal.ofReal M_init * ENNReal.ofReal (min t T_conv) := measurable_const.mul hmeas_min0
  have hmeas_rhs : Measurable fun t : ℝ =>
      ENNReal.ofReal C_inf * ENNReal.ofReal t
        + ENNReal.ofReal M_init * ENNReal.ofReal (min t T_conv) := by fun_prop
  have hle_int :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-lam * t)) * accrued t ∂volume
        ≤ ∫⁻ t, (ENNReal.ofReal C_inf * ENNReal.ofReal t
            + ENNReal.ofReal M_init * ENNReal.ofReal (min t T_conv))
            ∂(expSessionMeasure lam) := by
    rw [lintegral_expSessionMeasure hmeas_rhs]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => mul_le_mul_right ?_ _
    have hmin_nn : 0 ≤ min t T_conv := le_min (Set.mem_Ioi.mp ht).le hT
    have htm : ENNReal.ofReal (C_inf * t + M_init * min t T_conv)
        = ENNReal.ofReal C_inf * ENNReal.ofReal t
          + ENNReal.ofReal M_init * ENNReal.ofReal (min t T_conv) := by
      rw [ENNReal.ofReal_add (mul_nonneg hC (Set.mem_Ioi.mp ht).le) (mul_nonneg hM hmin_nn),
        ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hM]
    rw [← htm]
    exact hbound t ht
  have heval : ∫⁻ t, (ENNReal.ofReal C_inf * ENNReal.ofReal t
        + ENNReal.ofReal M_init * ENNReal.ofReal (min t T_conv))
        ∂(expSessionMeasure lam)
      = ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
        + ENNReal.ofReal M_init * ENNReal.ofReal ((1 - Real.exp (-lam * T_conv)) / lam) := by
    rw [lintegral_add_right _ hmeas_min,
      lintegral_const_mul _ ENNReal.measurable_ofReal,
      lintegral_const_mul _ hmeas_min0,
      lintegral_id_expSessionMeasure hlam,
      lintegral_min_expSessionMeasure hlam hT]
  have h1e_nn : 0 ≤ 1 - Real.exp (-lam * T_conv) := by
    have : Real.exp (-lam * T_conv) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  calc ENNReal.ofReal lam * ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (lam * Real.exp (-lam * t)) * accrued t ∂volume
      ≤ ENNReal.ofReal lam
          * (ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
            + ENNReal.ofReal M_init * ENNReal.ofReal ((1 - Real.exp (-lam * T_conv)) / lam)) := by
        rw [← heval]
        exact mul_le_mul_right hle_int _
    _ = ENNReal.ofReal lam * (ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam))
          + ENNReal.ofReal lam
            * (ENNReal.ofReal M_init * ENNReal.ofReal ((1 - Real.exp (-lam * T_conv)) / lam)) :=
        mul_add _ _ _
    _ = ENNReal.ofReal C_inf + ENNReal.ofReal (M_init * (1 - Real.exp (-lam * T_conv))) := by
        congr 1
        · rw [← mul_assoc, mul_comm (ENNReal.ofReal lam), mul_assoc,
            ← ENNReal.ofReal_mul hlam.le, mul_one_div_cancel hlam.ne', ENNReal.ofReal_one, mul_one]
        · rw [mul_left_comm (ENNReal.ofReal lam), ← ENNReal.ofReal_mul hlam.le,
            mul_div_cancel₀ _ hlam.ne', ← ENNReal.ofReal_mul hM]
    _ = ENNReal.ofReal (C_inf + M_init * (1 - Real.exp (-lam * T_conv))) := by
        rw [ENNReal.ofReal_add hC (mul_nonneg hM h1e_nn)]

/-- **Fast-convergence bound for Poisson-restart expected cost.**
In any random world `(P, world)` with probability measure `P`, if a solution `σ`
converges within finite time `T_conv` to steady-state rate `C_inf` with
bounded transient penalty `M_init` (so `accruedCost t ≤ C_inf * t + T_conv * M_init`
for all `t > 0`, a.s.), then for every restart rate `lam > 0`:
`restartExpectedCost lam hlam P world σ lookahead c ≤ C_inf + lam * T_conv * M_init`. -/
theorem restartExpectedCost_le_of_fast_convergence
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : Solution H R Msg} {lookahead : ℕ+} {c : Weights}
    {lam C_inf T_conv M_init : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    (hconv : ∀ᵐ ω ∂P, ∀ t > 0,
      σ.accruedCost (world ω) lookahead c t ≤ ENNReal.ofReal (C_inf * t + T_conv * M_init)) :
    restartExpectedCost lam hlam P world σ lookahead c
      ≤ ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
  unfold restartExpectedCost Solution.restartCost
  calc ∫⁻ ω, renewalCost lam (σ.accruedCost (world ω) lookahead c) ∂P
      ≤ ∫⁻ _, ENNReal.ofReal (C_inf + lam * T_conv * M_init) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hconv] with ω hω
        exact renewalCost_le_of_transient_bound hlam hC hT hM hω
    _ = ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Corollary for piecewise fast convergence: if `accruedCost t ≤ (C_inf + M_init) * t`
on `(0, T_conv]` and `accruedCost t ≤ C_inf * t + T_conv * M_init` for `t ≥ T_conv`,
then `restartExpectedCost ≤ C_inf + lam * T_conv * M_init`. -/
theorem restartExpectedCost_le_of_piecewise_convergence
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : Solution H R Msg} {lookahead : ℕ+} {c : Weights}
    {lam C_inf T_conv M_init : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    (hconv : ∀ᵐ ω ∂P, ∀ t > 0,
      σ.accruedCost (world ω) lookahead c t
        ≤ ENNReal.ofReal (C_inf * t + M_init * min t T_conv)) :
    restartExpectedCost lam hlam P world σ lookahead c
      ≤ ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
  refine restartExpectedCost_le_of_fast_convergence hlam hC hT hM ?_
  filter_upwards [hconv] with ω hω t ht
  refine le_trans (hω t ht) (ENNReal.ofReal_le_ofReal ?_)
  have hmin : min t T_conv ≤ T_conv := min_le_right t T_conv
  nlinarith

/-- As the restart rate `lam → 0⁺`, the upper bound `C_inf + lam * T_conv * M_init`
converges to the steady-state rate `C_inf`, so the `limsup` of
`restartExpectedCost` as `lam → 0⁺` is at most `C_inf`. -/
theorem limsup_restartExpectedCost_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : Solution H R Msg} {lookahead : ℕ+} {c : Weights}
    {C_inf T_conv M_init : ℝ} (hC : 0 ≤ C_inf) (hT : 0 ≤ T_conv) (hM : 0 ≤ M_init)
    (hconv : ∀ᵐ ω ∂P, ∀ t > 0,
      σ.accruedCost (world ω) lookahead c t ≤ ENNReal.ofReal (C_inf * t + T_conv * M_init)) :
    Filter.limsup
      (fun lam : ℝ => if h : 0 < lam then restartExpectedCost lam h P world σ lookahead c else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      ≤ ENNReal.ofReal C_inf := by
  have hbound : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (if h : 0 < lam then restartExpectedCost lam h P world σ lookahead c else 0)
        ≤ ENNReal.ofReal (C_inf + lam * T_conv * M_init) := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    simp only [Set.mem_Ioi.mp hlam, dite_eq_left]
    exact restartExpectedCost_le_of_fast_convergence hlam hC hT hM hconv
  have htend : Tendsto (fun lam : ℝ => ENNReal.ofReal (C_inf + lam * T_conv * M_init))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal C_inf)) := by
    have hcont : Continuous fun lam : ℝ => ENNReal.ofReal (C_inf + lam * T_conv * M_init) :=
      ENNReal.continuous_ofReal.comp
        (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const))
    have h0 := hcont.tendsto 0
    simp only [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  calc Filter.limsup
        (fun lam : ℝ => if h : 0 < lam then restartExpectedCost lam h P world σ lookahead c else 0)
        (nhdsWithin 0 (Set.Ioi 0))
      ≤ Filter.limsup (fun lam : ℝ => ENNReal.ofReal (C_inf + lam * T_conv * M_init))
          (nhdsWithin 0 (Set.Ioi 0)) := Filter.limsup_le_limsup hbound
    _ = ENNReal.ofReal C_inf := htend.limsup_eq

/-! ## Slow-adaptation impossibility lemmas -/

/-- Renewal-reward lower bound when a process stays at or above rate `C_inf` on
all of `(0, ∞)` and accrues at least `α * T * Δ` excess cost by time `T`:
`renewalCost lam accrued ≥ C_inf + lam * α * T * Δ * exp (-lam * T)`. -/
theorem renewalCost_ge_of_horizon_excess {lam C_inf α T Δ : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hα : 0 ≤ α) (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    {accrued : Time → ℝ≥0∞}
    (hfloor : ∀ t > 0, ENNReal.ofReal (C_inf * t) ≤ accrued t)
    (hexcess : ∀ t ≥ T, 0 < t → ENNReal.ofReal (C_inf * t + α * T * Δ) ≤ accrued t) :
    ENNReal.ofReal (C_inf + lam * α * T * Δ * Real.exp (-lam * T)) ≤ renewalCost lam accrued := by
  have _ : IsProbabilityMeasure (expSessionMeasure lam) :=
    expSessionMeasure_isProbabilityMeasure hlam
  unfold renewalCost
  have hmeas_ind : Measurable
      ((Set.Ici T).indicator fun _ : ℝ => ENNReal.ofReal (α * T * Δ)) :=
    measurable_const.indicator measurableSet_Ici
  have hmeas_lhs : Measurable fun t : ℝ =>
      ENNReal.ofReal C_inf * ENNReal.ofReal t
        + (Set.Ici T).indicator (fun _ => ENNReal.ofReal (α * T * Δ)) t :=
    (measurable_const.mul ENNReal.measurable_ofReal).add hmeas_ind
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal C_inf * ENNReal.ofReal t
        + (Set.Ici T).indicator (fun _ => ENNReal.ofReal (α * T * Δ)) t
        ≤ accrued t := fun t ht => by
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    by_cases hge : T ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hge), ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_add (mul_nonneg hC htpos.le) (mul_nonneg (mul_nonneg hα hT) hΔ)]
      exact hexcess t hge htpos
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici T from hge), add_zero, ← ENNReal.ofReal_mul hC]
      exact hfloor t htpos
  have hint_ge :
      ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
        + ENNReal.ofReal (α * T * Δ) * ENNReal.ofReal (Real.exp (-lam * T))
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * accrued t ∂volume := by
    have heval : ∫⁻ t, (ENNReal.ofReal C_inf * ENNReal.ofReal t
          + (Set.Ici T).indicator (fun _ => ENNReal.ofReal (α * T * Δ)) t)
          ∂(expSessionMeasure lam)
        = ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
          + ENNReal.ofReal (α * T * Δ) * ENNReal.ofReal (Real.exp (-lam * T)) := by
      rw [lintegral_add_right _ hmeas_ind,
        lintegral_const_mul _ ENNReal.measurable_ofReal,
        lintegral_id_expSessionMeasure hlam,
        lintegral_indicator measurableSet_Ici,
        setLIntegral_const, expSessionMeasure_Ici hlam hT]
    rw [← heval, lintegral_expSessionMeasure hmeas_lhs]
    exact setLIntegral_mono' measurableSet_Ioi fun t ht => mul_le_mul_right (hpt t ht) _
  calc ENNReal.ofReal (C_inf + lam * α * T * Δ * Real.exp (-lam * T))
      = ENNReal.ofReal C_inf + ENNReal.ofReal (lam * α * T * Δ * Real.exp (-lam * T)) :=
        ENNReal.ofReal_add hC
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam.le hα) hT) hΔ) (Real.exp_pos _).le)
    _ = ENNReal.ofReal lam * (ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam))
          + ENNReal.ofReal lam
            * (ENNReal.ofReal (α * T * Δ) * ENNReal.ofReal (Real.exp (-lam * T))) := by
        congr 1
        · rw [← mul_assoc, mul_comm (ENNReal.ofReal lam), mul_assoc,
            ← ENNReal.ofReal_mul hlam.le, mul_one_div_cancel hlam.ne', ENNReal.ofReal_one, mul_one]
        · rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hα hT) hΔ),
            ← ENNReal.ofReal_mul hlam.le]
          congr 1
          ring
    _ = ENNReal.ofReal lam
          * (ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
            + ENNReal.ofReal (α * T * Δ) * ENNReal.ofReal (Real.exp (-lam * T))) :=
        (mul_add _ _ _).symm
    _ ≤ ENNReal.ofReal lam * ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (lam * Real.exp (-lam * t)) * accrued t ∂volume :=
        mul_le_mul_right hint_ge _

/-- Renewal-reward lower bound when a solution spends fraction at least `α` of
`[0, min τ T]` at excess cost rate at least `Δ > 0` on every session `[0, τ]`:
`renewalCost lam accrued ≥ C_inf + α * Δ * (1 - exp (-lam * T))`. -/
theorem renewalCost_ge_of_suboptimal_fraction {lam C_inf α T Δ : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hα : 0 ≤ α) (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    {accrued : Time → ℝ≥0∞}
    (hsubopt : ∀ t > 0, ENNReal.ofReal (C_inf * t + α * Δ * min t T) ≤ accrued t) :
    ENNReal.ofReal (C_inf + α * Δ * (1 - Real.exp (-lam * T))) ≤ renewalCost lam accrued := by
  have _ : IsProbabilityMeasure (expSessionMeasure lam) :=
    expSessionMeasure_isProbabilityMeasure hlam
  unfold renewalCost
  have h1e_nn : 0 ≤ 1 - Real.exp (-lam * T) := by
    have : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hmeas_min0 : Measurable fun t : ℝ => ENNReal.ofReal (min t T) := by fun_prop
  have hmeas_min : Measurable fun t : ℝ =>
      ENNReal.ofReal (α * Δ) * ENNReal.ofReal (min t T) := measurable_const.mul hmeas_min0
  have hmeas_lhs : Measurable fun t : ℝ =>
      ENNReal.ofReal C_inf * ENNReal.ofReal t
        + ENNReal.ofReal (α * Δ) * ENNReal.ofReal (min t T) := by fun_prop
  have hint_ge :
      ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
        + ENNReal.ofReal (α * Δ) * ENNReal.ofReal ((1 - Real.exp (-lam * T)) / lam)
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * accrued t ∂volume := by
    have heval : ∫⁻ t, (ENNReal.ofReal C_inf * ENNReal.ofReal t
          + ENNReal.ofReal (α * Δ) * ENNReal.ofReal (min t T))
          ∂(expSessionMeasure lam)
        = ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
          + ENNReal.ofReal (α * Δ) * ENNReal.ofReal ((1 - Real.exp (-lam * T)) / lam) := by
      rw [lintegral_add_right _ hmeas_min,
        lintegral_const_mul _ ENNReal.measurable_ofReal,
        lintegral_const_mul _ hmeas_min0,
        lintegral_id_expSessionMeasure hlam,
        lintegral_min_expSessionMeasure hlam hT]
    rw [← heval, lintegral_expSessionMeasure hmeas_lhs]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => mul_le_mul_right ?_ _
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    have hmin_nn : 0 ≤ min t T := le_min htpos.le hT
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hα hΔ),
      ← ENNReal.ofReal_add (mul_nonneg hC htpos.le) (mul_nonneg (mul_nonneg hα hΔ) hmin_nn)]
    exact hsubopt t htpos
  calc ENNReal.ofReal (C_inf + α * Δ * (1 - Real.exp (-lam * T)))
      = ENNReal.ofReal C_inf + ENNReal.ofReal (α * Δ * (1 - Real.exp (-lam * T))) :=
        ENNReal.ofReal_add hC (mul_nonneg (mul_nonneg hα hΔ) h1e_nn)
    _ = ENNReal.ofReal lam * (ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam))
          + ENNReal.ofReal lam
            * (ENNReal.ofReal (α * Δ) * ENNReal.ofReal ((1 - Real.exp (-lam * T)) / lam)) := by
        congr 1
        · rw [← mul_assoc, mul_comm (ENNReal.ofReal lam), mul_assoc,
            ← ENNReal.ofReal_mul hlam.le, mul_one_div_cancel hlam.ne', ENNReal.ofReal_one, mul_one]
        · rw [mul_left_comm (ENNReal.ofReal lam), ← ENNReal.ofReal_mul hlam.le,
            mul_div_cancel₀ _ hlam.ne', ← ENNReal.ofReal_mul (mul_nonneg hα hΔ)]
    _ = ENNReal.ofReal lam
          * (ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
            + ENNReal.ofReal (α * Δ) * ENNReal.ofReal ((1 - Real.exp (-lam * T)) / lam)) :=
        (mul_add _ _ _).symm
    _ ≤ ENNReal.ofReal lam * ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (lam * Real.exp (-lam * t)) * accrued t ∂volume :=
        mul_le_mul_right hint_ge _

/-- **Slow-adaptation impossibility lemma (horizon form).**
In any random world `(P, world)` with probability measure `P`, if a solution
`σ` has steady-state floor `C_inf` and on every session `[0, τ]` with `τ ≥ T`
stays suboptimal by excess rate `Δ > 0` for fraction at least `α` of `[0, T]`
(accruing at least `α * T * Δ` extra cost over `[0, T]`), then it pays an
irreducible restart penalty `lam * α * T * Δ * exp (-lam * T)`. -/
theorem restartExpectedCost_ge_of_slow_adaptation
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : Solution H R Msg} {lookahead : ℕ+} {c : Weights}
    {lam C_inf α T Δ : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hα : 0 ≤ α) (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    (hfloor : ∀ᵐ ω ∂P, ∀ t > 0,
      ENNReal.ofReal (C_inf * t) ≤ σ.accruedCost (world ω) lookahead c t)
    (hexcess : ∀ᵐ ω ∂P, ∀ t ≥ T, 0 < t →
      ENNReal.ofReal (C_inf * t + α * T * Δ) ≤ σ.accruedCost (world ω) lookahead c t) :
    ENNReal.ofReal (C_inf + lam * α * T * Δ * Real.exp (-lam * T))
      ≤ restartExpectedCost lam hlam P world σ lookahead c := by
  unfold restartExpectedCost Solution.restartCost
  calc ENNReal.ofReal (C_inf + lam * α * T * Δ * Real.exp (-lam * T))
      = ∫⁻ _, ENNReal.ofReal (C_inf + lam * α * T * Δ * Real.exp (-lam * T)) ∂P := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, renewalCost lam (σ.accruedCost (world ω) lookahead c) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hfloor, hexcess] with ω hωf hωe
        exact renewalCost_ge_of_horizon_excess hlam hC hα hT hΔ hωf hωe

/-- **Explicit linear-in-`lam` slow-adaptation penalty** in the regime
`lam * T ≤ 1`: `restartExpectedCost ≥ C_inf + exp (-1) * lam * α * T * Δ`. -/
theorem restartExpectedCost_ge_of_slow_adaptation_small_rate
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : Solution H R Msg} {lookahead : ℕ+} {c : Weights}
    {lam C_inf α T Δ : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hα : 0 ≤ α) (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    (hsmall : lam * T ≤ 1)
    (hfloor : ∀ᵐ ω ∂P, ∀ t > 0,
      ENNReal.ofReal (C_inf * t) ≤ σ.accruedCost (world ω) lookahead c t)
    (hexcess : ∀ᵐ ω ∂P, ∀ t ≥ T, 0 < t →
      ENNReal.ofReal (C_inf * t + α * T * Δ) ≤ σ.accruedCost (world ω) lookahead c t) :
    ENNReal.ofReal (C_inf + Real.exp (-1) * lam * α * T * Δ)
      ≤ restartExpectedCost lam hlam P world σ lookahead c := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (restartExpectedCost_ge_of_slow_adaptation hlam hC hα hT hΔ hfloor hexcess)
  have hexp : Real.exp (-1) ≤ Real.exp (-lam * T) := Real.exp_le_exp.mpr (by linarith)
  have hcoef : 0 ≤ lam * α * T * Δ := mul_nonneg (mul_nonneg (mul_nonneg hlam.le hα) hT) hΔ
  have hmul : Real.exp (-1) * (lam * α * T * Δ) ≤ Real.exp (-lam * T) * (lam * α * T * Δ) :=
    mul_le_mul_of_nonneg_right hexp hcoef
  linarith

/-- **Slow-adaptation impossibility lemma (suboptimal-fraction form).**
If a solution's latency or buffer target stays suboptimal by excess rate
`Δ > 0` for fraction at least `α` of `[0, min τ T]` on every session `[0, τ]`,
then for every restart rate `lam > 0`:
`restartExpectedCost ≥ C_inf + lam * α * T * Δ / (1 + lam * T)`.
In particular, whenever `lam * T ≤ 1`, the penalty is at least
`(1 / 2) * lam * α * T * Δ`. -/
theorem restartExpectedCost_ge_of_suboptimal_fraction
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {world : Ω → World H R} {σ : Solution H R Msg} {lookahead : ℕ+} {c : Weights}
    {lam C_inf α T Δ : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C_inf) (hα : 0 ≤ α) (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    (hsubopt : ∀ᵐ ω ∂P, ∀ t > 0,
      ENNReal.ofReal (C_inf * t + α * Δ * min t T)
        ≤ σ.accruedCost (world ω) lookahead c t) :
    ENNReal.ofReal (C_inf + lam * α * T * Δ / (1 + lam * T))
      ≤ restartExpectedCost lam hlam P world σ lookahead c := by
  have hexp_bound :
      ENNReal.ofReal (C_inf + α * Δ * (1 - Real.exp (-lam * T)))
        ≤ restartExpectedCost lam hlam P world σ lookahead c := by
    unfold restartExpectedCost Solution.restartCost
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
  have hmul : α * Δ * (lam * T / (1 + lam * T)) ≤ α * Δ * (1 - Real.exp (-lam * T)) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hα hΔ)
  have heq : α * Δ * (lam * T / (1 + lam * T)) = lam * α * T * Δ / (1 + lam * T) := by ring
  linarith

/-! ## Expectations of accrued costs that grow with the horizon -/

/-- The renewal cost is monotone in the accrued cost. -/
theorem renewalCost_mono {lam : ℝ} {f g : Time → ℝ≥0∞} (h : ∀ t > 0, f t ≤ g t) :
    renewalCost lam f ≤ renewalCost lam g :=
  mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht =>
    mul_le_mul_right (h t ht) _) _

/-- The law of the duration of a session gives no mass to a single duration. -/
theorem nullSingletonClass_expSessionMeasure (lam : ℝ) :
    NullSingletonClass (expSessionMeasure lam) :=
  ⟨fun t => ((withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous) (measure_singleton t)⟩

/-- **A process that grows with the horizon and is measurable at each horizon is
measurable in the outcome and the horizon together**, almost everywhere for a law
of the horizon that gives no mass to single horizons: it lies between the suprema
and the infima over rational horizons, which are measurable and differ at most at
the countably many jumps of each path. -/
theorem aemeasurable_uncurry_of_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Time} [SFinite μ] [NullSingletonClass μ] {F : Ω → Time → ℝ≥0∞}
    (hmono : ∀ ω, Monotone (F ω)) (hmeas : ∀ t, AEMeasurable (fun ω => F ω t) P) :
    AEMeasurable (Function.uncurry F) (P.prod μ) := by
  let G : ℚ → Ω → ℝ≥0∞ := fun q => (hmeas q).mk _
  have hGm : ∀ q, Measurable (G q) := fun q => (hmeas q).measurable_mk
  have hG : ∀ᵐ ω ∂P, ∀ q : ℚ, F ω q = G q ω := ae_all_iff.2 fun q => (hmeas q).ae_eq_mk
  let lo : Ω × Time → ℝ≥0∞ := fun p => ⨆ q : ℚ, if (q : ℝ) < p.2 then G q p.1 else 0
  let hi : Ω × Time → ℝ≥0∞ := fun p => ⨅ q : ℚ, if p.2 < (q : ℝ) then G q p.1 else ⊤
  have hlo : Measurable lo := Measurable.iSup fun q =>
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((hGm q).comp measurable_fst) measurable_const
  have hhi : Measurable hi := Measurable.iInf fun q =>
    Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      ((hGm q).comp measurable_fst) measurable_const
  have hloF : ∀ ω, (∀ q : ℚ, F ω q = G q ω) → ∀ t, lo (ω, t) ≤ F ω t := fun ω hω t => by
    refine iSup_le fun q => ?_
    dsimp only
    split_ifs with hq
    · exact (hω q).symm.trans_le (hmono ω hq.le)
    · exact zero_le
  have hFhi : ∀ ω, (∀ q : ℚ, F ω q = G q ω) → ∀ t, F ω t ≤ hi (ω, t) := fun ω hω t => by
    refine le_iInf fun q => ?_
    dsimp only
    split_ifs with hq
    · exact (hmono ω hq.le).trans_eq (hω q)
    · exact le_top
  have hcont : ∀ ω, (∀ q : ℚ, F ω q = G q ω) → ∀ t, ContinuousAt (F ω) t →
      lo (ω, t) = hi (ω, t) := fun ω hω t hc => by
    refine le_antisymm ((hloF ω hω t).trans (hFhi ω hω t)) ?_
    have h1 : F ω t ≤ lo (ω, t) := le_of_forall_lt fun a ha => by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds ha))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - ε < t by linarith)
      have hlt : a < F ω q := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      refine hlt.trans_le (le_iSup_of_le q ?_)
      dsimp only
      rw [ite_eq_left hq2, hω q]
    have h2 : hi (ω, t) ≤ F ω t := le_of_forall_gt fun a ha => by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds ha))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
      have hlt : F ω q < a := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      refine lt_of_le_of_lt (iInf_le_of_le q ?_) hlt
      dsimp only
      rw [ite_eq_left hq1, hω q]
    exact h2.trans h1
  have hnull : (P.prod μ) {p | lo p ≠ hi p} = 0 := by
    refine Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun hlo hhi).compl ?_
    filter_upwards [hG] with ω hω
    exact measure_mono_null (fun t ht => fun hc => ht (hcont ω hω t hc))
      ((hmono ω).countable_not_continuousAt.measure_zero μ)
  refine ⟨lo, hlo, ?_⟩
  have hG' : ∀ᵐ p ∂(P.prod μ), ∀ q : ℚ, F p.1 q = G q p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hG
  filter_upwards [hG', measure_eq_zero_iff_ae_notMem.1 hnull] with p hp hne
  have heq : lo p = hi p := not_not.1 hne
  exact le_antisymm ((hFhi p.1 hp p.2).trans_eq heq.symm) (hloF p.1 hp p.2)

/-- **The expected renewal cost is the renewal cost of the expected accrued cost**
(Tonelli), for an accrued cost that grows with the horizon and is measurable at
each horizon. -/
theorem lintegral_renewalCost_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {lam : ℝ} (hlam : 0 < lam) {F : Ω → Time → ℝ≥0∞} (hmono : ∀ ω, Monotone (F ω))
    (hmeas : ∀ t, AEMeasurable (fun ω => F ω t) P) :
    ∫⁻ ω, renewalCost lam (F ω) ∂P
      = ENNReal.ofReal lam * ∫⁻ t, (∫⁻ ω, F ω t ∂P) ∂(expSessionMeasure lam) := by
  have _ := expSessionMeasure_isProbabilityMeasure hlam
  have _ := nullSingletonClass_expSessionMeasure lam
  simp only [renewalCost_eq_lintegral_expSessionMeasure (hmono _).measurable]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (aemeasurable_uncurry_of_monotone hmono hmeas)]

/-- An expectation over the duration of a session only needs a bound at positive
durations. -/
theorem lintegral_expSessionMeasure_mono {lam : ℝ} {f g : Time → ℝ≥0∞}
    (h : ∀ t > 0, f t ≤ g t) :
    ∫⁻ t, f t ∂(expSessionMeasure lam) ≤ ∫⁻ t, g t ∂(expSessionMeasure lam) :=
  lintegral_mono_ae ((withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => h t ht)))

/-- The expected time that a session lasts beyond `T`:
`E[(τ - T)⁺] = exp (-lam * T) / lam`. -/
theorem lintegral_sub_expSessionMeasure {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    ∫⁻ t, ENNReal.ofReal (t - T) ∂(expSessionMeasure lam)
      = ENNReal.ofReal (Real.exp (-lam * T) / lam) := by
  have hexp : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsplit : ∀ t > 0, ENNReal.ofReal t
      = ENNReal.ofReal (min t T) + ENNReal.ofReal (t - T) := fun t ht => by
    rcases le_total t T with h | h
    · rw [min_eq_left h, ENNReal.ofReal_of_nonpos (by linarith : t - T ≤ 0), add_zero]
    · rw [min_eq_right h, ← ENNReal.ofReal_add hT (by linarith)]
      congr 1
      ring
  have hsum : ENNReal.ofReal ((1 - Real.exp (-lam * T)) / lam)
      + ∫⁻ t, ENNReal.ofReal (t - T) ∂(expSessionMeasure lam)
      = ENNReal.ofReal ((1 - Real.exp (-lam * T)) / lam)
        + ENNReal.ofReal (Real.exp (-lam * T) / lam) := by
    rw [← ENNReal.ofReal_add (div_nonneg (by linarith) hlam.le)
      (div_nonneg (Real.exp_pos _).le hlam.le), ← add_div, sub_add_cancel,
      ← lintegral_min_expSessionMeasure hlam hT, ← lintegral_add_left (by fun_prop),
      ← lintegral_id_expSessionMeasure hlam]
    exact le_antisymm (lintegral_expSessionMeasure_mono fun t ht => (hsplit t ht).ge)
      (lintegral_expSessionMeasure_mono fun t ht => (hsplit t ht).le)
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hsum

/-- **Renewal cost of an expected accrued cost with a transient.** If the expected
accrued cost is at most `B + C t` at every horizon `t > 0`, the expected renewal
cost is at most `lam B + C`. The paths need no bound. -/
theorem lintegral_renewalCost_le_of_expected_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {lam : ℝ} (hlam : 0 < lam) {F : Ω → Time → ℝ≥0∞}
    (hmono : ∀ ω, Monotone (F ω)) (hmeas : ∀ t, AEMeasurable (fun ω => F ω t) P)
    {B C : ℝ≥0∞} (hbound : ∀ t > 0, ∫⁻ ω, F ω t ∂P ≤ B + C * ENNReal.ofReal t) :
    ∫⁻ ω, renewalCost lam (F ω) ∂P ≤ ENNReal.ofReal lam * B + C := by
  have _ := expSessionMeasure_isProbabilityMeasure hlam
  rw [lintegral_renewalCost_eq hlam hmono hmeas]
  calc ENNReal.ofReal lam * ∫⁻ t, (∫⁻ ω, F ω t ∂P) ∂(expSessionMeasure lam)
      ≤ ENNReal.ofReal lam * ∫⁻ t, (B + C * ENNReal.ofReal t) ∂(expSessionMeasure lam) :=
        mul_le_mul_right (lintegral_expSessionMeasure_mono hbound) _
    _ = ENNReal.ofReal lam * (B + C * ENNReal.ofReal (1 / lam)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ ENNReal.measurable_ofReal, lintegral_id_expSessionMeasure hlam]
    _ = ENNReal.ofReal lam * B + C := by
        rw [mul_add, mul_left_comm (ENNReal.ofReal lam) C, ← ENNReal.ofReal_mul hlam.le,
          mul_one_div_cancel hlam.ne', ENNReal.ofReal_one, mul_one]

/-- **Renewal cost of an expected accrued cost with two phases.** If the expected
accrued cost at every horizon `t > 0` is at most `M` per second up to `T` and `C`
per second after it, the expected renewal cost is at most
`M (1 - exp (-lam T)) + C exp (-lam T)`. -/
theorem lintegral_renewalCost_le_of_expected_phases {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    {F : Ω → Time → ℝ≥0∞} (hmono : ∀ ω, Monotone (F ω))
    (hmeas : ∀ t, AEMeasurable (fun ω => F ω t) P) {M C : ℝ≥0∞}
    (hbound : ∀ t > 0, ∫⁻ ω, F ω t ∂P
      ≤ M * ENNReal.ofReal (min t T) + C * ENNReal.ofReal (t - T)) :
    ∫⁻ ω, renewalCost lam (F ω) ∂P
      ≤ M * ENNReal.ofReal (1 - Real.exp (-lam * T))
        + C * ENNReal.ofReal (Real.exp (-lam * T)) := by
  rw [lintegral_renewalCost_eq hlam hmono hmeas]
  calc ENNReal.ofReal lam * ∫⁻ t, (∫⁻ ω, F ω t ∂P) ∂(expSessionMeasure lam)
      ≤ ENNReal.ofReal lam * ∫⁻ t, (M * ENNReal.ofReal (min t T) + C * ENNReal.ofReal (t - T))
          ∂(expSessionMeasure lam) :=
        mul_le_mul_right (lintegral_expSessionMeasure_mono hbound) _
    _ = ENNReal.ofReal lam * (M * ENNReal.ofReal ((1 - Real.exp (-lam * T)) / lam)
          + C * ENNReal.ofReal (Real.exp (-lam * T) / lam)) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop), lintegral_min_expSessionMeasure hlam hT,
          lintegral_sub_expSessionMeasure hlam hT]
    _ = _ := by
        rw [mul_add, mul_left_comm (ENNReal.ofReal lam) M, mul_left_comm (ENNReal.ofReal lam) C,
          ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hlam.le,
          mul_div_cancel₀ _ hlam.ne', mul_div_cancel₀ _ hlam.ne']

/-- The two-phase bound is at most the rate of the later phase plus the cost of the
first phase once per session: `M (1 - exp (-lam T)) + C exp (-lam T) ≤ C + lam M T`. -/
theorem renewal_phases_le_add_transient {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) (M C : ℝ≥0∞) :
    M * ENNReal.ofReal (1 - Real.exp (-lam * T)) + C * ENNReal.ofReal (Real.exp (-lam * T))
      ≤ C + ENNReal.ofReal lam * M * ENNReal.ofReal T := by
  have h1 : ENNReal.ofReal (1 - Real.exp (-lam * T)) ≤ ENNReal.ofReal lam * ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_mul hlam.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [neg_mul] using one_sub_exp_neg_le (lam * T)
  have h2 : ENNReal.ofReal (Real.exp (-lam * T)) ≤ 1 :=
    ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.mpr (by nlinarith))
  calc M * ENNReal.ofReal (1 - Real.exp (-lam * T)) + C * ENNReal.ofReal (Real.exp (-lam * T))
      ≤ M * (ENNReal.ofReal lam * ENNReal.ofReal T) + C * 1 :=
        add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
    _ = C + ENNReal.ofReal lam * M * ENNReal.ofReal T := by ring

/-! ## Renewal cost of sessions that start when the devices have started -/

section AlignedSessions

variable {Ω : Type} [MeasurableSpace Ω]

omit [DecidableEq H] in
/-- **Renewal cost of sessions that start at `tStart`** (`alignedRenewalCost`), for
any playback in a random world: the renewal-reward time-averaged cost of
`World.alignedAccruedCost` over an `Exp(lam)` session, averaged over the worlds.
Devices start at different true times, for example when the clocks of their hosts
read a given value; `tStart ω` is the true time at which the session starts, for
example the last of the times at which the capture device and the speakers start.
`renewalCost` of `World.accruedCost` counts everything that accrues before true time
`t`, from the first frame on, as the cost of a session of length `t`. As there, the
costs are those of a run that is not interrupted at the end of the session: the
frames captured shortly before the end count as played, although a restart loses
them. -/
def alignedRenewalCost (lam : ℝ) (P : Measure Ω) (world : Ω → World H R)
    (plays : Ω → Fin R → ℕ → Option ℝ) (tStart : Ω → Time) (c : Weights) : ℝ≥0∞ :=
  ∫⁻ ω, renewalCost lam ((world ω).alignedAccruedCost (plays ω) c (tStart ω)) ∂P

/-- **Poisson-restart expected cost with aligned sessions**
(`alignedRestartExpectedCost`): `restartExpectedCost` with the cost of each session
measured from its start `tStart ω`. -/
def alignedRestartExpectedCost (lam : ℝ) (_hlam : 0 < lam) (P : Measure Ω)
    (world : Ω → World H R) (tStart : Ω → Time) (σ : Solution H R Msg) (lookahead : ℕ+)
    (c : Weights) : ℝ≥0∞ :=
  alignedRenewalCost lam P world (fun ω => σ.plays (world ω) lookahead) tStart c

variable {P : Measure Ω} {world : Ω → World H R} {plays : Ω → Fin R → ℕ → Option ℝ}
  {tStart : Ω → Time} {c : Weights} {lam : ℝ}

omit [DecidableEq H] in
/-- **The cost accrued in a session is measurable in the outcome** when the accrued
cost is a measurable function `A` of the horizon and of data `D` of the outcome, the
start of the session is measurable, and finitely much accrues before it. -/
theorem aemeasurable_alignedAccruedCost {X : Type*} [MeasurableSpace X] {A : Time × X → ℝ≥0∞}
    (hA : Measurable A) {D : Ω → X} (hD : AEMeasurable D P) (htStart : AEMeasurable tStart P)
    (hacc : ∀ᵐ ω ∂P, ∀ t, (world ω).accruedCost (plays ω) c t = A (t, D ω))
    (hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (tStart ω) ≠ ⊤) (t : Time) :
    AEMeasurable (fun ω => (world ω).alignedAccruedCost (plays ω) c (tStart ω) t) P := by
  rcases le_total t 0 with ht | ht
  · simp only [World.alignedAccruedCost_of_nonpos _ _ _ _ ht]
    exact aemeasurable_const
  · have hsub : AEMeasurable (fun ω => A (tStart ω + t, D ω) - A (tStart ω, D ω)) P :=
      (hA.comp_aemeasurable ((htStart.add_const t).prodMk hD)).sub
        (hA.comp_aemeasurable (htStart.prodMk hD))
    refine hsub.congr ?_
    filter_upwards [hacc, hfin] with ω hω hf
    rw [(world ω).alignedAccruedCost_eq_sub (plays ω) c ht hf, hω, hω]

omit [DecidableEq H] in
/-- **Exact renewal formula for aligned sessions**:
`alignedRenewalCost = lam * E[accrued τ]` over the worlds and `τ ~ Exp(lam)`. -/
theorem alignedRenewalCost_eq_lintegral_expSessionMeasure :
    alignedRenewalCost lam P world plays tStart c
      = ENNReal.ofReal lam * ∫⁻ ω, (∫⁻ t, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t
          ∂(expSessionMeasure lam)) ∂P := by
  unfold alignedRenewalCost
  simp only [renewalCost_eq_lintegral_expSessionMeasure
    ((world _).alignedAccruedCost_measurable (plays _) c (tStart _))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit [DecidableEq H] in
/-- **The renewal formula in expected accrued costs**: when the cost accrued at each
duration is measurable in the outcome, `alignedRenewalCost` is `lam` times the
expectation over `τ ~ Exp(lam)` of the expected cost accrued in a session of length
`τ`. -/
theorem alignedRenewalCost_eq_lintegral_expected [SFinite P] (hlam : 0 < lam)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (plays ω) c (tStart ω) t) P) :
    alignedRenewalCost lam P world plays tStart c
      = ENNReal.ofReal lam * ∫⁻ t, (∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t ∂P)
          ∂(expSessionMeasure lam) :=
  lintegral_renewalCost_eq hlam
    (fun ω => (world ω).alignedAccruedCost_monotone (plays ω) c (tStart ω)) hmeas

omit [DecidableEq H] in
/-- **Monotone domination**: a playback whose sessions almost surely accrue at most
those of another has at most its renewal cost. -/
theorem alignedRenewalCost_mono {world' : Ω → World H R} {plays' : Ω → Fin R → ℕ → Option ℝ}
    {tStart' : Ω → Time} {c' : Weights}
    (h : ∀ᵐ ω ∂P, ∀ t > 0, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t
      ≤ (world' ω).alignedAccruedCost (plays' ω) c' (tStart' ω) t) :
    alignedRenewalCost lam P world plays tStart c
      ≤ alignedRenewalCost lam P world' plays' tStart' c' :=
  lintegral_mono_ae (h.mono fun _ hω => renewalCost_mono hω)

omit [DecidableEq H] in
/-- **Expected-transient bound for aligned sessions**: if the expected cost accrued
in a session of length `t` is at most `B_boot + C_ss t` for every `t > 0`, the renewal
cost is at most `lam B_boot + C_ss`. The bound is on expectations, so it can hold
with pauses and losses of unbounded length, where no path keeps a linear bound. -/
theorem alignedRenewalCost_le_of_expected_transient [SFinite P] (hlam : 0 < lam)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (plays ω) c (tStart ω) t) P)
    {B_boot C_ss : ℝ≥0∞}
    (hbound : ∀ t > 0, ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t ∂P
      ≤ B_boot + C_ss * ENNReal.ofReal t) :
    alignedRenewalCost lam P world plays tStart c ≤ ENNReal.ofReal lam * B_boot + C_ss :=
  lintegral_renewalCost_le_of_expected_bound hlam
    (fun ω => (world ω).alignedAccruedCost_monotone (plays ω) c (tStart ω)) hmeas hbound

omit [DecidableEq H] in
/-- **Two-phase bound for aligned sessions**: if a session accrues in expectation at
most `R_boot t` in its first `t ≤ T_boot` seconds, and at most `C_ss s` in the `s`
seconds after the first `T_boot`, the renewal cost is at most
`R_boot (1 - exp (-lam T_boot)) + C_ss exp (-lam T_boot)`. -/
theorem alignedRenewalCost_le_of_expected_phases [SFinite P] (hlam : 0 < lam) {T_boot : ℝ}
    (hT : 0 ≤ T_boot)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (plays ω) c (tStart ω) t) P)
    {R_boot C_ss : ℝ≥0∞}
    (hboot : ∀ t, 0 < t → t ≤ T_boot →
      ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t ∂P
        ≤ R_boot * ENNReal.ofReal t)
    (hss : ∀ s > 0, ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω + T_boot) s ∂P
      ≤ C_ss * ENNReal.ofReal s) :
    alignedRenewalCost lam P world plays tStart c
      ≤ R_boot * ENNReal.ofReal (1 - Real.exp (-lam * T_boot))
        + C_ss * ENNReal.ofReal (Real.exp (-lam * T_boot)) := by
  refine lintegral_renewalCost_le_of_expected_phases hlam hT
    (fun ω => (world ω).alignedAccruedCost_monotone (plays ω) c (tStart ω)) hmeas fun t ht => ?_
  rcases le_or_gt t T_boot with h | h
  · rw [min_eq_left h]
    exact (hboot t ht h).trans le_self_add
  · rw [min_eq_right h.le]
    have hsplit : ∀ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t
        = (world ω).alignedAccruedCost (plays ω) c (tStart ω) T_boot
          + (world ω).alignedAccruedCost (plays ω) c (tStart ω + T_boot) (t - T_boot) := fun ω => by
      rw [← (world ω).alignedAccruedCost_add (plays ω) c (tStart ω) hT (sub_nonneg.2 h.le)]
      congr 1
      ring
    simp only [hsplit]
    rw [lintegral_add_left' (hmeas T_boot)]
    refine add_le_add ?_ (hss _ (sub_pos.2 h))
    rcases hT.eq_or_lt with h0 | hpos
    · simp only [← h0, (world _).alignedAccruedCost_of_nonpos (plays _) c (tStart _) le_rfl,
        lintegral_zero]
      exact zero_le
    · exact hboot T_boot hpos le_rfl

/-- **Expected-transient bound for the aligned Poisson-restart cost** of a solution
(`alignedRenewalCost_le_of_expected_transient`). -/
theorem alignedRestartExpectedCost_le_of_expected_bound [SFinite P] (hlam : 0 < lam)
    {σ : Solution H R Msg} {lookahead : ℕ+}
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    {B_boot C_ss : ℝ≥0∞}
    (hbound : ∀ t > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ B_boot + C_ss * ENNReal.ofReal t) :
    alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
      ≤ ENNReal.ofReal lam * B_boot + C_ss :=
  alignedRenewalCost_le_of_expected_transient hlam hmeas hbound

/-- **Two-phase bound for the aligned Poisson-restart cost** of a solution
(`alignedRenewalCost_le_of_expected_phases`), and its linear form in the restart
rate: at most `C_ss + lam R_boot T_boot`. -/
theorem alignedRestartExpectedCost_le_of_expected_phases [SFinite P] (hlam : 0 < lam)
    {σ : Solution H R Msg} {lookahead : ℕ+} {T_boot : ℝ} (hT : 0 ≤ T_boot)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    {R_boot C_ss : ℝ≥0∞}
    (hboot : ∀ t, 0 < t → t ≤ T_boot →
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ R_boot * ENNReal.ofReal t)
    (hss : ∀ s > 0, ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c
      (tStart ω + T_boot) s ∂P ≤ C_ss * ENNReal.ofReal s) :
    alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
        ≤ R_boot * ENNReal.ofReal (1 - Real.exp (-lam * T_boot))
          + C_ss * ENNReal.ofReal (Real.exp (-lam * T_boot))
      ∧ alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
        ≤ C_ss + ENNReal.ofReal lam * R_boot * ENNReal.ofReal T_boot := by
  have h : alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
      ≤ R_boot * ENNReal.ofReal (1 - Real.exp (-lam * T_boot))
        + C_ss * ENNReal.ofReal (Real.exp (-lam * T_boot)) :=
    alignedRenewalCost_le_of_expected_phases hlam hT hmeas hboot hss
  exact ⟨h, h.trans (renewal_phases_le_add_transient hlam hT R_boot C_ss)⟩

end AlignedSessions

end Unisono.Spec
