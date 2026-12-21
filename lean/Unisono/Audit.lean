-- SPDX-License-Identifier: AGPL-3.0-only
module
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FindExpr
import Lean.Util.FoldConsts
import Unisono.Research
import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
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

-- A declaration may accept one law but still use the historical instance
-- for some fields. Check both the statement and any available definition.
private def usesProofPrior (e : Expr) : Bool :=
  (e.find? fun t => t.isConstOf ``Unisono.Spec.ProofPrior.law ||
    t.isConstOf ``Unisono.Spec.proofPrior).isSome

-- A helper without a population binder can silently close over the old
-- law. Follow definition bodies and statement types, sharing the visited
-- set across roots. Proof terms have a separate axiom audit below.
private partial def checkPopulationDeps (env : Environment) (root decl : Name) (seen : NameSet) :
    Lean.Elab.Command.CommandElabM NameSet := do
  if seen.contains decl || !(`Unisono).isPrefixOf (privateToUserName decl) then return seen
  let some info := env.find? decl | throwError "Missing population dependency {decl}"
  let mut checked := seen.insert decl
  let mut deps := info.type.getUsedConstants
  if let .defnInfo d := info then
    deps := deps ++ d.value.getUsedConstants
  for dep in deps do
    if dep == ``Unisono.Spec.ProofPrior.law || dep == ``Unisono.Spec.proofPrior then
      throwError "{root} reaches the historical law through {decl}"
    checked ← checkPopulationDeps env root dep checked
  return checked

-- A population binder alone would allow a formula to quietly reintroduce
-- a duration such as 45 / 1000. Check real numerals in the path construction
-- and rational constructors in the scalar kernel. Zero, unity and binary
-- splits are structural. Coordinate indices are not real-valued scales.
private def physicalLiteral (e : Expr) : Bool :=
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let args := e.getAppArgs
    (args[0]!.isConstOf ``Real || args[0]!.isConstOf ``Unisono.Spec.Time) &&
      args[1]!.rawNatLit?.any (· > 2)
  else e.isConstOf ``OfScientific.ofScientific

private def embedsScale (decl : Name) (e : Expr) : Bool :=
  if (`Unisono.Spec.UnifiedWorld.PathSample).isPrefixOf decl then physicalLiteral e
  else if (`Unisono.Spec.UnifiedWorldKernel).isPrefixOf decl then
    let allowed := #[``Unisono.Spec.UnifiedWorldKernel.sQ,
      ``Unisono.Spec.UnifiedWorldKernel.maxClockLogRateK,
      ``Unisono.Spec.UnifiedWorldKernel.unitModK]
    !allowed.contains decl && (e.isConstOf ``Unisono.Spec.UnifiedWorldKernel.sQ ||
      e.isConstOf ``Unisono.Spec.UnifiedWorldKernel.AlgScalar.ofFrac)
  else false

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let physicalInputs := #[
    ``Unisono.Solutions.Tight.sharedRttLog,
    ``Unisono.Solutions.Adaptive.Unified.pktJitterScale,
    ``Unisono.Spec.UnifiedWorld.hostPausedRaw,
    ``Unisono.Spec.UnifiedWorld.mediumStormRaw,
    ``Unisono.Spec.UnifiedWorld.linkPausedRaw,
    ``Unisono.Spec.UnifiedWorld.outageRaw,
    ``Unisono.Spec.UnifiedWorld.stormLossRaw,
    ``Unisono.Spec.UnifiedWorld.channelStormRaw,
    ``Unisono.Spec.UnifiedWorld.macHolPausedRaw,
    ``Unisono.Spec.UnifiedWorld.devBiasEpRaw]
  let parametric := physicalInputs ++ #[
    ``Unisono.Spec.UnifiedWorld.unifiedWorld,
    ``Unisono.Spec.UnifiedWorld.PathSample.devStartTime,
    ``Unisono.Spec.UnifiedWorld.speakerSampleCount_bounds,
    ``Unisono.Spec.UnifiedWorld.unified_silence_cost_bounds,
    ``Unisono.Spec.UnifiedWorld.unified_silence_avgExpectedCost_le,
    ``Unisono.Spec.UnifiedWorld.unified_silence_leastExpectedCost_ge,
    ``Unisono.Spec.UnifiedWorld.unified_silence_unifiedCompared,
    ``Unisono.Spec.UnifiedWorld.measurableSet_startGoodSet,
    ``Unisono.Spec.UnifiedWorld.measurableSet_startGoodRem,
    ``Unisono.Spec.UnifiedWorld.startupInvStd,
    ``Unisono.Spec.UnifiedWorld.startupInvStd_shift,
    ``Unisono.Spec.UnifiedWorld.gaugeLaplacianInfo,
    ``Unisono.Spec.UnifiedWorld.gaugeLaplacianInfo_smul,
    ``Unisono.Spec.UnifiedWorld.gaugeLaplacianInfo_static,
    ``Unisono.Spec.UnifiedWorld.UnifiedOptimalWithin,
    ``Unisono.Spec.UnifiedWorld.PathSample.channelStorm,
    ``Unisono.Spec.UnifiedWorld.PathSample.targetLatencyAt,
    ``Unisono.Spec.UnifiedWorld.hostPauseRate_props,
    ``Unisono.Spec.UnifiedWorld.hostStormRate_props,
    ``Unisono.Spec.UnifiedWorld.linkPauseRate_props,
    ``Unisono.Spec.UnifiedWorld.outageRate_props,
    ``Unisono.Spec.UnifiedWorld.stormLossRate_props,
    ``Unisono.Spec.UnifiedWorld.hostPausedRaw_ae_tame_and_eq,
    ``Unisono.Spec.UnifiedWorld.mediumStormRaw_ae_tame_and_eq,
    ``Unisono.Spec.UnifiedWorld.linkPausedRaw_ae_tame_and_eq,
    ``Unisono.Spec.UnifiedWorld.outageRaw_ae_tame_and_eq,
    ``Unisono.Spec.UnifiedWorld.stormLossRaw_ae_tame_and_eq,
    ``Unisono.Spec.UnifiedWorld.channelStormRaw_ae_tame_and_eq,
    ``Unisono.Spec.UnifiedWorld.macHolPausedRaw_laws,
    ``Unisono.Spec.UnifiedWorld.devBiasEpRaw_laws,
    ``Unisono.Spec.UnifiedWorld.integrable_baseRtt,
    ``Unisono.Spec.UnifiedWorld.integrable_pktJitter,
    ``Unisono.Spec.UnifiedWorld.integrable_devCbJitter,
    ``Unisono.Spec.UnifiedWorld.unifiedWorld_wellPosed,
    ``Unisono.Spec.UnifiedWorld.exists_unifiedWorld,
    ``Unisono.Spec.UnifiedWorld.measurable_targetLatencyAt,
    ``Unisono.Spec.UnifiedWorld.lintegral_targetLatencyAt_lt_top,
    ``Unisono.Spec.UnifiedWorld.integrable_targetLatencyAt,
    ``Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld,
    ``Unisono.Solutions.Adaptive.Unified.measurable_captureQueue,
    ``Unisono.Solutions.Adaptive.Unified.unifiedWorld_capture_sub_bounds,
    ``Unisono.Solutions.Adaptive.Unified.unifiedWorld_out_sub_bounds,
    ``Unisono.Solutions.Adaptive.Unified.unifiedWorld_speed_bounds,
    ``Unisono.Spec.UnifiedWorld.PathSample.dropProbAt,
    ``Unisono.Spec.UnifiedWorld.PathSample.macFailProb,
    ``Unisono.Spec.UnifiedWorld.PathSample.lost,
    ``Unisono.Solutions.Adaptive.Unified.fp_hasLaw_xiNet,
    ``Unisono.Solutions.Adaptive.Unified.fp_measurable_linkRegime,
    ``Unisono.Solutions.Adaptive.Unified.measurable_channelTime,
    ``Unisono.Solutions.Tight.unifiedWorld_capture_unbounded_tight,
    ``Unisono.Solutions.Tight.handoversBefore,
    ``Unisono.Solutions.Tight.handoverFrames_le,
    ``Unisono.Solutions.Tight.lossInputsAt,
    ``Unisono.Solutions.Tight.lossAtSend_none,
    ``Unisono.Solutions.Tight.inputs_valid,
    ``Unisono.Solutions.Tight.Exposure.drop_envelope,
    ``Unisono.Solutions.Tight.Exposure.mac_envelope,
    ``Unisono.Solutions.Tight.Exposure.background,
    ``Unisono.Solutions.Tight.Exposure.packet,
    ``Unisono.Solutions.Tight.Exposure.charge,
    ``Unisono.Solutions.Tight.Exposure.prefix_le,
    ``Unisono.Solutions.Tight.Exposure.release_le,
    ``Unisono.Solutions.Tight.Exposure.analyticCap,
    ``Unisono.Solutions.Tight.Exposure.disruption_le,
    ``Unisono.Solutions.Tight.Exposure.longRun_release_le,
    ``Unisono.Solutions.Tight.Exposure.Queue.allowance,
    ``Unisono.Solutions.Tight.Exposure.Queue.expectedAllowance,
    ``Unisono.Solutions.Tight.Exposure.Queue.longRun_allowance_le,
    ``Unisono.Spec.UnifiedWorldKernel.macExhaustionK_eq,
    ``Unisono.Spec.UnifiedWorldKernel.targetLatencyK_eq,
    ``Unisono.Spec.UnifiedWorldKernel.switchRates_eq,
    ``Unisono.Spec.UnifiedWorld.PathSample.devReportGpErr,
    ``Unisono.Spec.UnifiedWorld.PathSample.devQuantErr,
    ``Unisono.Spec.UnifiedWorld.PathSample.devTotalReportErr,
    ``Unisono.Spec.UnifiedWorldKernel.devReportK_eq,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.wanderBandRms,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.wanderPairSq,
    ``Unisono.Solutions.Adaptive.Unified.hostWanderLip,
    ``Unisono.Solutions.Adaptive.Unified.ownDevWanderLip,
    ``Unisono.Solutions.Adaptive.Unified.devWanderLip,
    ``Unisono.Solutions.Adaptive.Unified.unifiedWorld_devLogRate_lipschitz,
    ``Unisono.Solutions.Adaptive.Unified.unifiedWorld_roughnessCost_le_lipschitz,
    ``Unisono.Solutions.Adaptive.Unified.unifiedWorld_accruedOutputs_roughness_split_le,
    ``Unisono.Solutions.Adaptive.Unified.wanderBandRms_real,
    ``Unisono.Solutions.Adaptive.Unified.wanderPairSq_real,
    ``Unisono.Solutions.Adaptive.Unified.lintegral_wanderBand_sq,
    ``Unisono.Solutions.Adaptive.Unified.lintegral_devWanderLip_pair_sq_le,
    ``Unisono.Solutions.Adaptive.Unified.lintegral_maxDevWanderLipSq_le,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.captureReadSq,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.playbackReadSq,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.captureFrameSq,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.playbackFrameSq,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.timestampFrameSq,
    ``Unisono.Solutions.Tight.tightSmoothRoughRate,
    ``Unisono.Solutions.Tight.capReadErrSup,
    ``Unisono.Solutions.Tight.outDevErrAt,
    ``Unisono.Solutions.Tight.captureReadSq_le,
    ``Unisono.Solutions.Tight.playbackReadSq_le,
    ``Unisono.Solutions.Tight.fpCapDevL2Sq,
    ``Unisono.Solutions.Tight.fpOutDevL2Sq,
    ``Unisono.Solutions.Tight.capDevErrSup,
    ``Unisono.Solutions.Tight.unified_capDevErrSup_longRun_sq_le,
    ``Unisono.Solutions.Tight.captureFrameSq_real,
    ``Unisono.Solutions.Tight.playbackFrameSq_real,
    ``Unisono.Solutions.Tight.abs_capTimeX_sub_capture_le_capDevErrSup,
    ``Unisono.Solutions.Tight.speakerOutDevErrFrame,
    ``Unisono.Solutions.Tight.abs_outOrigin_sub_out_le_speakerOutDevErrFrame,
    ``Unisono.Solutions.Tight.accruedFrames_max_k0_le_sum_outBlocks,
    ``Unisono.Solutions.Tight.unifiedTightSolution_outDev_longRun_sq_le,
    ``Unisono.Solutions.Tight.playedEndpoint_exists,
    ``Unisono.Solutions.Tight.endpointTimestampError,
    ``Unisono.Solutions.Tight.preCaptureMean_bounds,
    ``Unisono.Solutions.Tight.endpointClockError,
    ``Unisono.Solutions.Tight.unifiedTightSolution_playTime_error_split,
    ``Unisono.Solutions.Tight.endpointTimestampError_le,
    ``Unisono.Solutions.Tight.playedTimestampSq,
    ``Unisono.Solutions.Tight.unifiedTightSolution_timestamp_longRun_sq_le,
    ``Unisono.Solutions.Adaptive.Unified.pktJitter_eq_scale_mul,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.pairRateRms,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.timingFrameSq,
    ``Unisono.Solutions.Tight.unified_pktJitter_min_tail_le,
    ``Unisono.Solutions.Tight.nicAsymScale,
    ``Unisono.Solutions.Tight.unified_gaugeAsym_sq_lintegral_le,
    ``Unisono.Solutions.Tight.GoodHalfWin,
    ``Unisono.Solutions.Tight.propagationCredit,
    ``Unisono.Solutions.Tight.propagationCredit_nonneg,
    ``Unisono.Solutions.Tight.goodHalfWin_off_err_le,
    ``Unisono.Solutions.Tight.edgeOff_le_of_active_sumFB,
    ``Unisono.Solutions.Tight.syncInfoFor_offset_le,
    ``Unisono.Solutions.Tight.ValidPongAt,
    ``Unisono.Solutions.Tight.SyncInfoWinCov,
    ``Unisono.Solutions.Tight.tightSyncWinInv_run,
    ``Unisono.Solutions.Tight.ping_pong_roundTrip_validPongAt,
    ``Unisono.Solutions.Tight.GoodEdgeEst,
    ``Unisono.Solutions.Tight.GoodSyncInfo,
    ``Unisono.Solutions.Tight.updatePeerSync_good,
    ``Unisono.Solutions.Tight.syncInfoFor_good,
    ``Unisono.Solutions.Tight.tightSyncInv_run,
    ``Unisono.Solutions.Tight.SyncedOutEstimate,
    ``Unisono.Solutions.Tight.unifiedTightSolution_fenced_syncedOut_err_det,
    ``Unisono.Solutions.Tight.unifiedTightSolution_played_syncedOut_err_det,
    ``Unisono.Solutions.Tight.fencedClockError_le,
    ``Unisono.Solutions.Tight.endpointClockError_le,
    ``Unisono.Solutions.Tight.playedTimingSq,
    ``Unisono.Solutions.Tight.unifiedTightSolution_timing_longRun_sq_le,
    ``Unisono.Solutions.Tight.playTimeExcessSq,
    ``Unisono.Solutions.Tight.playTimeExcessSq_le,
    ``Unisono.Solutions.Tight.unifiedTightSolution_remote_playTime_excess_le,
    ``Unisono.Solutions.Tight.unifiedTightSolution_longRun_missed_le_mutes_drop,
    ``Unisono.Solutions.Tight.unifiedTightSolution_roughness_le_drain,
    ``Unisono.Solutions.Tight.outputCheck,
    ``Unisono.Solutions.Tight.outputCheck_agrees,
    ``Unisono.Solutions.Tight.unifiedTightSolution_longRun_missed_input_bounds,
    ``Unisono.Solutions.Tight.outputCheck_startup_before,
    ``Unisono.Solutions.Tight.unifiedTightSolution_startupRate_eq_zero,
    ``Unisono.Solutions.Tight.sender_timer_by_first_sample,
    ``Unisono.Solutions.Tight.sender_probe_by_first_sample,
    ``Unisono.Solutions.Tight.expected_preProbe_missed_le,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.oscillatorEnvelopeSq,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.timestampClockRms,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.timestampTerms,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.captureTimestampTerms,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.playbackTimestampTerms,
    ``Unisono.Solutions.Tight.hostClockRateEnv,
    ``Unisono.Solutions.Tight.ownDevClockRateEnv,
    ``Unisono.Solutions.Tight.devClockRateEnv,
    ``Unisono.Solutions.Tight.hostPairClockRate,
    ``Unisono.Solutions.Tight.abs_devLogRateAt_le_env,
    ``Unisono.Solutions.Tight.fpClockSkewTail,
    ``Unisono.Solutions.Tight.unified_devLogRate_diff_gt_prob_le,
    ``Unisono.Solutions.Tight.fpHostLogRateSq,
    ``Unisono.Solutions.Tight.unified_hostClockRateEnv_sq_lintegral_le,
    ``Unisono.Solutions.Tight.unified_hostLogRateAt_sq_lintegral_le,
    ``Unisono.Solutions.Tight.unified_hostPairClockRate_sq_lintegral_le,
    ``Unisono.Solutions.Tight.unified_ownDevClockRateEnv_sq_lintegral_le,
    ``Unisono.Solutions.Tight.unified_devClockRateEnv_sq_lintegral_le,
    ``Unisono.Solutions.Tight.capGpWinMaxSq,
    ``Unisono.Solutions.Tight.outGpWinMaxSq,
    ``Unisono.Solutions.Tight.outBiasStepWinSq,
    ``Unisono.Solutions.Tight.capCleanEnv,
    ``Unisono.Solutions.Tight.outCleanEnv,
    ``Unisono.Solutions.Tight.timestampRms_real,
    ``Unisono.Solutions.Tight.timestampWindow_capture,
    ``Unisono.Solutions.Tight.timestampWindow_playback,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.reportVolatilitySixth,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.reportMoments,
    ``Unisono.Solutions.Tight.reportVolatilitySixth_real,
    ``Unisono.Solutions.Tight.reportMoments_real,
    ``Unisono.Solutions.Tight.fpDevQErrSq,
    ``Unisono.Solutions.Tight.fpDevGpErrSq,
    ``Unisono.Solutions.Tight.fpDevPBiasSq,
    ``Unisono.Solutions.Tight.fpDevGpVolPow6,
    ``Unisono.Solutions.Tight.fpDevGpErrPow6Sharp,
    ``Unisono.Solutions.Tight.devGpErrAt,
    ``Unisono.Solutions.Tight.abs_devQErr_le_env,
    ``Unisono.Solutions.Tight.unified_devQErrEnv_sq_lintegral_eq,
    ``Unisono.Solutions.Tight.unified_devReportClean_orthog_sq_le,
    ``Unisono.Solutions.Tight.unified_devGpErr_pow6_sharp_le,
    ``Unisono.Solutions.Tight.reportSixth_capture,
    ``Unisono.Solutions.Tight.reportSixth_playback,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.pauseMoments,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.pauseWindow,
    ``Unisono.Solutions.Tight.fpPBiasTanhSq,
    ``Unisono.Solutions.Tight.fpPBiasHostLoad,
    ``Unisono.Solutions.Tight.fpPBiasHostLoadInc,
    ``Unisono.Solutions.Tight.fpPBiasHostCvar,
    ``Unisono.Solutions.Tight.fpPBiasBacklogSq,
    ``Unisono.Solutions.Tight.pauseMoments_real,
    ``Unisono.Solutions.Tight.pauseWindow_real,
    ``Unisono.Solutions.Tight.devPBiasBlWinSq,
    ``Unisono.Solutions.Tight.abs_devPBias_mul_backlog_le_sqrt,
    ``Unisono.Solutions.Tight.unified_devPBiasBlWinSq_le,
    ``Unisono.Solutions.Tight.capPBiasBlWinSq,
    ``Unisono.Solutions.Tight.outPBiasBlWinSq,
    ``Unisono.Solutions.Tight.pauseWindow_capture,
    ``Unisono.Solutions.Tight.pauseWindow_playback,
    ``Unisono.Spec.UnifiedWorldKernel.devOutProbK,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.outlierIntercept,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.outlierVariance,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.outlierTilt,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.outlierLogMoment,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.outlierScan,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.outlierMajority,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.captureOutlierRisk,
    ``Unisono.Solutions.Tight.devOutEvent,
    ``Unisono.Solutions.Tight.devOutEvent_kernel,
    ``Unisono.Solutions.Tight.measurableSet_devOutEvent,
    ``Unisono.Solutions.Tight.measurableSet_devOut_count,
    ``Unisono.Solutions.Tight.outlierLogMoment_real,
    ``Unisono.Solutions.Tight.fpDevOutCountTail,
    ``Unisono.Solutions.Tight.unified_devOut_subset_prob_le,
    ``Unisono.Solutions.Tight.unified_devOut_count_ge_prob_le,
    ``Unisono.Solutions.Tight.outlierMajority_isLeast,
    ``Unisono.Solutions.Tight.unified_devOut_majority_le,
    ``Unisono.Solutions.Tight.capBadOut,
    ``Unisono.Solutions.Tight.outBadOut,
    ``Unisono.Solutions.Tight.unified_capBadOut_prob_le,
    ``Unisono.Solutions.Tight.unified_outBadOut_prob_le,
    ``Unisono.Spec.UnifiedWorldKernel.devBiasK_eq,
    ``Unisono.Spec.UnifiedWorldKernel.modulation_eq,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.rttLogVariance,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.endpointRttTail,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.bothRttLower,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.forcedMuteProbUpper,
    ``Unisono.Solutions.Adaptive.Unified.measurable_accruedOutputs_indicator,
    ``Unisono.Solutions.Tight.rttLogVariance_eq,
    ``Unisono.Solutions.Tight.hasLaw_rttEndpoint,
    ``Unisono.Solutions.Tight.baseRtt_private,
    ``Unisono.Solutions.Tight.rtt_both_lower,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.rttPrivateLoad,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.productRttSqUpper,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.midpointRttSqUpper,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.truncatedRttSqUpper,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.splitOddsBudget,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.staticOffsetSqUpper,
    ``Unisono.Solutions.Tight.lintegral_orderedRttScore_le,
    ``Unisono.Solutions.Tight.rtt_mid_contrast_laws,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.admittedNetExpUpper,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.admittedNicMoments,
    ``Unisono.Solutions.Tight.tiltedRttMass,
    ``Unisono.Solutions.Tight.fpTruncXiNetExp,
    ``Unisono.Solutions.Tight.admittedNetExpUpper_real,
    ``Unisono.Solutions.Tight.unified_baseRtt_trunc_xiNet_exp_le,
    ``Unisono.Solutions.Tight.unified_baseRtt_trunc_xiPairNet_exp_le,
    ``Unisono.Solutions.Tight.lintegral_hyper_trunc_xiPairNet_mul_indep,
    ``Unisono.Solutions.Tight.txNicBase_add_rxNicBase_eq,
    ``Unisono.Solutions.Tight.fpNicBasePairTruncMoment,
    ``Unisono.Solutions.Tight.admittedNicMoments_real,
    ``Unisono.Solutions.Tight.unified_nicBasePair_trunc_L1_le,
    ``Unisono.Solutions.Tight.unified_nicBasePair_trunc_sq_le,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.inverseRttSqUpper,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.driftRttRisk,
    ``Unisono.Solutions.Tight.pairRate_sq_lintegral_le,
    ``Unisono.Solutions.Tight.measurable_pairRate,
    ``Unisono.Solutions.Tight.pairRateEnvelope_real,
    ``Unisono.Solutions.Tight.inverseRttSq_lintegral_le,
    ``Unisono.Solutions.Tight.unified_clockDrift_gt_baseRtt_prob_le,
    ``Unisono.Solutions.Tight.ProbeClockSafe,
    ``Unisono.Solutions.Tight.unified_probeClock_failure_le,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.beaconTilt,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.beaconWindowMoment,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.volatilityUpper,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.jitterVolatility,
    ``Unisono.Solutions.Tight.beaconWaitWinSup,
    ``Unisono.Solutions.Tight.beaconWait_le_winSup,
    ``Unisono.Solutions.Tight.beaconWindowMoment_real,
    ``Unisono.Solutions.Tight.beaconWindow_moment_le,
    ``Unisono.Solutions.Tight.unified_beaconWaitWinSup_trunc_moments_le,
    ``Unisono.Solutions.Tight.fpVolExpPow,
    ``Unisono.Solutions.Tight.jitterVolatility_real,
    ``Unisono.Solutions.Tight.lintegral_exp_mul_vol_gaussian_le,
    ``Unisono.Solutions.Tight.rtt_exp_moment,
    ``Unisono.Solutions.Tight.unified_baseRtt_sq_trunc_lintegral_le,
    ``Unisono.Solutions.Tight.truncatedRttSqUpper_real,
    ``Unisono.Solutions.Tight.admittedRttMeanLower_real,
    ``Unisono.Solutions.Tight.splitOdds_first_moment,
    ``Unisono.Solutions.Tight.splitOddsBudget_real,
    ``Unisono.Solutions.Tight.splitCredit_pos_iff,
    ``Unisono.Solutions.Tight.staticOffsetSqUpper_real,
    ``Unisono.Solutions.Tight.splitSyncPrior_interval,
    ``Unisono.Solutions.Tight.staticSyncEnvelope_le_kernel,
    ``Unisono.Solutions.Tight.longRun_playedStaticSync_le,
    ``Unisono.Solutions.Tight.unifiedTightSolution_longRun_sync_le_static_add,
    ``Unisono.Solutions.Tight.bothRttLower_real,
    ``Unisono.Solutions.Tight.baseRtt_gt_prob_le,
    ``Unisono.Solutions.Tight.tightInGate_iff_rtt,
    ``Unisono.Solutions.Tight.forcedMiss,
    ``Unisono.Solutions.Tight.longRun_forcedMiss_le,
    ``Unisono.Solutions.Tight.inGateMissCap,
    ``Unisono.Solutions.Tight.unifiedTightSolution_longRun_missed_le_forced_add,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.biasMoments,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.biasWindow,
    ``Unisono.Solutions.Adaptive.Unified.biasMoments_real,
    ``Unisono.Solutions.Adaptive.Unified.biasMagnitude_sq,
    ``Unisono.Solutions.Adaptive.Unified.biasLoadDuration_le,
    ``Unisono.Solutions.Adaptive.Unified.unified_devBiasEp_inc_and_jump_le,
    ``Unisono.Solutions.Tight.fpHostSwRateMean,
    ``Unisono.Solutions.Tight.unified_hostRegime_sub_lintegral_le,
    ``Unisono.Solutions.Tight.unified_linkRegime_count_moments_eq,
    ``Unisono.Solutions.Tight.unified_hostRegime_count_moments_eq,
    ``Unisono.Solutions.Tight.fpDevBiasAmpSq,
    ``Unisono.Solutions.Tight.fpDevBiasWinProb,
    ``Unisono.Solutions.Tight.biasWindow_real,
    ``Unisono.Solutions.Tight.biasWindow_capture,
    ``Unisono.Solutions.Tight.biasWindow_fixed,
    ``Unisono.Solutions.Tight.unified_devBiasEp_window_longRun_le,
    ``Unisono.Solutions.Tight.unified_devBiasStepWinSq_le,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.disruptionMoments,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.queueModulationRatio,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.densityLossCaps,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.syncRmsUpper,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.jitterSignal,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.runHostStep,
    ``Unisono.Solutions.Tight.unifiedTightSolution,
    ``Unisono.Solutions.Adaptive.Unified.earlyStartMean,
    ``Unisono.Solutions.Tight.unifiedTightSolution_withinStep,
    ``Unisono.Solutions.Tight.unifiedTightSolution_withinBudget,
    ``Unisono.Solutions.Tight.unifiedTightSolution_nonZeno,
    ``Unisono.Solutions.Tight.unifiedTightSolution_unifiedCompared,
    ``Unisono.Solutions.Tight.unifiedTightSolution_played_sample_lag_le,
    ``Unisono.Solutions.Tight.unifiedTightSolution_longRun_missed_split_inGate_le,
    ``Unisono.Solutions.Tight.unifiedTightSolution_longRun_roughness_le,
    ``Unisono.Solutions.Tight.speakerPredProbAt_antitone,
    ``Unisono.Solutions.Tight.chooseLevelsHyst_bounds,
    ``Unisono.Solutions.Tight.chooseLevelsHyst_sync_quad_le,
    ``Unisono.Solutions.Tight.unifiedTightSolution_playTime_sub_canonical_le,
    ``Unisono.Solutions.Adaptive.Unified.unified_hostPaused_inc_and_jump_le_modulated,
    ``Unisono.Solutions.Adaptive.Unified.unified_linkPaused_inc_and_jump_le_modulated,
    ``Unisono.Solutions.Adaptive.Unified.unified_outage_inc_and_jump_le_modulated,
    ``Unisono.Solutions.Adaptive.Unified.unified_mediumStorm_inc_and_jump_le_modulated,
    ``Unisono.Solutions.Adaptive.Unified.unified_channelStorm_inc_and_jump_le_modulated,
    ``Unisono.Solutions.Adaptive.Unified.unified_devCbJitter_pow4_lintegral_le,
    ``Unisono.Solutions.Adaptive.Unified.callbackFourth_capture,
    ``Unisono.Solutions.Adaptive.UnifiedBoundKernel.callbackFourth,
    ``Unisono.Solutions.Tight.Exposure.Queue.queueModulationRatio_real,
    ``Unisono.Solutions.Tight.Exposure.Queue.disruptionMoments_real,
    ``Unisono.Solutions.Tight.Exposure.Queue.perRemote_eq,
    ``Unisono.Solutions.Tight.Exposure.Queue.queueSaving_pos,
    ``Unisono.Solutions.Tight.Exposure.Queue.callbackSaving_pos,
    ``Unisono.Solutions.Adaptive.Unified.targetMoment_at,
    ``Unisono.Solutions.Adaptive.Unified.unified_targetSw_count_lintegral_le,
    ``Unisono.Solutions.Tight.unified_targetLatencyAt_sq_lintegral_eq,
    ``Unisono.Solutions.Tight.targetRevisionRate_eq,
    ``Unisono.Solutions.Tight.Bellman.targetFourth_capture,
    ``Unisono.Solutions.Tight.carryReference_eq_target_ratio,
    ``Unisono.Solutions.Tight.pathRenewalRate_eq,
    ``Unisono.Solutions.Tight.decisionRenewalRate_eq]
  let mut checked : NameSet := {}
  for decl in parametric do
    let some info := env.find? decl | throwError "Missing declaration {decl}"
    unless acceptsPopulation info.type do
      throwError "{decl} must accept a population law"
    if physicalInputs.contains decl then
      let some body := info.value? | throwError "Missing physical input definition {decl}"
      if let some literal := body.find? physicalLiteral then
        throwError "{decl} embeds {literal}. Use the same population inputs as the guarded path."
    if usesProofPrior info.type || info.value?.any usesProofPrior then
      throwError "{decl} directly uses the historical law"
    checked ← checkPopulationDeps env decl decl checked
  let anchors := parametric ++ #[
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.probeRttLimit,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.outputSyncAge,
    ``Unisono.Solutions.Adaptive.UnifiedAlgKernel.clockTerms,
    ``Unisono.Solutions.Tight.startupClockError,
    ``Unisono.Solutions.Tight.startupCutoff,
    ``Unisono.Solutions.Tight.rtt_le_probeRttLimit_of_accept,
    ``Unisono.Solutions.Tight.timestampRead_sq_le,
    ``Unisono.Solutions.Tight.playbackClampCap_real,
    ``Unisono.Solutions.Tight.regimeCountMoments_real,
    ``Unisono.Solutions.Tight.pauseSignSq_real,
    ``Unisono.Solutions.Tight.lintegral_tanh_sq_gaussian_le,
    ``Unisono.Solutions.Tight.capturePauseSpans_real,
    ``Unisono.Solutions.Tight.playbackPauseSpans_real,
    ``Unisono.Solutions.Tight.backlogFactor_real,
    ``Unisono.Solutions.Adaptive.Unified.switchedCox_backlog_gt_geometric_le,
    ``Unisono.Solutions.Tight.switchedCox_unified_weighted_backlog_gt_le,
    ``Unisono.Spec.UnifiedWorld.unifiedMeasure,
    ``Unisono.Solutions.Tight.Exposure.rate_le,
    ``Unisono.Solutions.Tight.Exposure.rateCap_le_analytic,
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
      if mod == `Unisono.Spec.Models.UnifiedWorld || mod == `Unisono.Spec.Models.UnifiedWorldKernel then
        if let some (.defnInfo info) := env.find? decl then
          if let some literal := info.value.find? (embedsScale decl) then
            throwError "{decl} embeds {literal}. Supply physical scales through WorldPrior."
      for ax in ← collectAxioms decl do
        unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
          throwError "{mod} declaration {decl} depends on unexpected axiom {ax}"
  unless pending.isEmpty do
    throwError "Missing declarations in audited modules: {pending}"
