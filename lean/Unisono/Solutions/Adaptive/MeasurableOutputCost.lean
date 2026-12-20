/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedMeasurable

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

section TailSplitLongRun

variable [DecidableEq H]

private theorem measurable_tsum_nat_ts {α : Type} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun a => ∑' n, f n a := by
  have heq : (fun a => ∑' n, f n a) = fun a => ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n a :=
    funext fun a => ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun n _ => hf n

/-- Automatic measurability of `accruedOutputs` for any measurable world-event predicate. -/
theorem measurable_accruedOutputs_indicator (dep : Deployment H R)
    (P : UnifiedSpace H R → Fin R → ℕ → Prop) [∀ p r, DecidablePred (P p r)]
    (hP : ∀ r k, MeasurableSet {p : UnifiedSpace H R | P p r k}) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (fun r k => if P p r k then (1 : ℝ≥0∞) else 0) T := by
  unfold World.accruedOutputs
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
  refine measurable_tsum_nat_ts fun k => ?_
  refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
    measurable_const) ?_ measurable_const
  exact Measurable.ite (hP r k) measurable_const measurable_const

end TailSplitLongRun

end Unisono.Solutions.Adaptive.Unified
