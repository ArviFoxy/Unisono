-- SPDX-License-Identifier: AGPL-3.0-only
module
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Unisono.Research
import Unisono.Production
import Unisono.Components

/-!
# Proof audit

Pin the public research entry points and audit every imported Unisono
declaration, including dependencies reached through opaque proofs. Lean
records axiom dependencies in compiled modules. Checking by module also
covers declarations outside the Unisono namespace.
-/

open Lean

-- An imported scoped instance could silently specialize a public declaration
-- without changing its name. Check for the law in its actual binder list.
private def acceptsPopulation : Expr → Bool
  | .forallE _ ty body _ => ty.isAppOf ``Unisono.Spec.WorldPrior || acceptsPopulation body
  | _ => false

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let parametric := #[
    ``Unisono.Spec.UnifiedWorld.unifiedWorld,
    ``Unisono.Spec.UnifiedWorld.UnifiedOptimalWithin,
    ``Unisono.Spec.UnifiedWorld.PathSample.channelStorm,
    ``Unisono.Spec.UnifiedWorld.PathSample.targetLatencyAt,
    ``Unisono.Spec.UnifiedWorldKernel.macExhaustionK_eq,
    ``Unisono.Spec.UnifiedWorldKernel.targetLatencyK_eq,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.runHostStep,
    ``Unisono.Solutions.Tight.unifiedTightSolution,
    ``Unisono.Solutions.Adaptive.Unified.targetMoment_at,
    ``Unisono.Solutions.Tight.carryReference_eq_target_ratio,
    ``Unisono.Solutions.Tight.pathRenewalRate_eq,
    ``Unisono.Solutions.Tight.decisionRenewalRate_eq]
  for decl in parametric do
    let some info := env.find? decl | throwError "Missing declaration {decl}"
    unless acceptsPopulation info.type do
      throwError "{decl} must accept a population law"
  let anchors := parametric ++ #[
    ``Unisono.Spec.UnifiedWorld.unifiedMeasure,
    ``Unisono.Solutions.Tight.unifiedTightSolution_unifiedCompared,
    ``Unisono.Solutions.Adaptive.Unified.unified_macExhaust_envelope,
    ``Unisono.Solutions.Adaptive.Unified.unified_source_unkept_count_lintegral_le,
    ``Unisono.Solutions.Tight.Arrival.first_crossing_count,
    ``Unisono.Solutions.Tight.Arrival.first_crossing_count_forced,
    ``Unisono.Solutions.Tight.Arrival.sum_nearbyMisses,
    ``Unisono.Solutions.Tight.Arrival.weighted_nearbyMisses,
    ``Unisono.Solutions.Tight.Arrival.AdvancePlan.grouped,
    ``Unisono.Solutions.Tight.unifiedTightSolution_excess_le_splitService,
    ``Unisono.Solutions.Tight.Bellman.bayes_mse,
    ``Unisono.Solutions.Tight.Bellman.remainingLoss_le_drain,
    ``Unisono.Solutions.Tight.Bellman.slotPrice_le_of_feasible,
    ``Unisono.Solutions.Tight.Bellman.outputs_le,
    ``Unisono.Solutions.Tight.Bellman.avg_eq_prefix,
    ``Unisono.Solutions.Tight.Bellman.excess_le_prefix_forecasts,
    ``Unisono.Solutions.Tight.Bellman.excess_le_boundary,
    ``Unisono.Solutions.Tight.Bellman.excess_tendsto,
    ``Unisono.Solutions.Tight.Bellman.prefix_tendsto,
    ``Unisono.Solutions.Tight.Bellman.excess_le_decisions,
    ``Unisono.Solutions.Tight.Bellman.arrivalGap_balance,
    ``Unisono.Solutions.Tight.Bellman.decisions_le_bound_add_startup,
    ``Unisono.Solutions.Tight.Bellman.excess_le_forecasts_and_tail,
    ``Unisono.Solutions.Tight.Bellman.excess_le_decision_forecasts,
    ``Unisono.Solutions.Tight.Bellman.allLosses_balance,
    ``Unisono.Solutions.Tight.Bellman.excess_le_all_forecasts,
    ``Unisono.Solutions.Core.solution]
  let mut pending := anchors.toList
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Unisono).isPrefixOf mod do continue
    for decl in data.constNames do
      if pending.contains decl then pending := pending.erase decl
      for ax in ← collectAxioms decl do
        unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
          throwError "{mod} declaration {decl} depends on unexpected axiom {ax}"
  unless pending.isEmpty do
    throwError "Missing declarations in audited modules: {pending}"
