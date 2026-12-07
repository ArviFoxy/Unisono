/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldLaws
public import Unisono.Solutions.Adaptive.UnifiedEstProb
public import Unisono.Solutions.FixedDelay
public import Unisono.Solutions.StarEndToEndLower

/-!
# Baseline Structural Lower Bounds on `UnifiedWorld`

Establishes clean, unconditional structural barriers on `UnifiedWorld` for the three principal
non-adaptive / non-peer-mesh / non-ARQ baselines (polymorphic over arbitrary finite deployments
`dep : Deployment H R`):

1. **`Star` peer-blindness (`Section 1`):**
   - `unifiedWorld_starEq_of_peerSplit_change`: altering `pairSplitG z` for any peer pair `z`
     not containing `dep.sender` produces a `StarEq` world on `UnifiedWorld`.
   - `star_coded_plays_eq_of_peerSplit_change` & `star_coded_cost_eq_of_peerSplit_change`:
     every `Star` coded solution (`τ.IsStar dep.sender`) has identical playback and identical cost
     regardless of peer-to-peer link asymmetries, so it extracts zero peer-mesh Fisher information
     (whereas `unifiedSolution`'s peer-mesh `blindBlueSolve` achieves strictly `2 / 3` of `Star`'s
     sync variance on symmetric 3-host triangles via `triangle_blindBlue_strictly_beats_star`).
2. **`FixedDelay` / constant-target tracking barrier (`Section 2`):**
   - `targetLatencyAt_const_sq_floor`: under `hyperMeasure`, for EVERY true time `t : Time` and
     EVERY constant playout latency `L : ℝ`, the expected squared tracking error
     `∫⁻ θ, ENNReal.ofReal ((targetLatencyAt (extractHyper θ) t - L) ^ 2) ∂hyperMeasure`
     is bounded below by a strictly positive explicit constant `fixedTargetTrackFloor > 0`,
     uniformly in `t` and `L` (whereas `unifiedSolution` tracks `w.target n` live).
3. **`NoArq` (handover-only) burst-outage loss barrier (`Section 3`):**
   - `UnifiedHandoverOnly`: coded solutions that send frame data or coded symbols only from
     `dep.sender` at `.handed` events for the just-handed capture block (satisfied by
     `FixedDelay.solution.toCoded` for arbitrary `copies : ℕ`).
   - `outage_drops_all_copies`: whenever `0 < backlog (outage i j) (released i j s)`, every copy
     `q : ℕ` sent on `(i, j)` at time `s` is dropped.
   - `noArq_block_never_held_of_outage` & `noArq_block_never_played_of_outage`: whenever an outage
     is active on `(dep.sender, dep.host r)` at `w.source.handed b`, NO frame of block `b` is ever
     held by `dep.host r` or played by speaker `r` (`¬ PlaysFrame (τ.plays w lookahead r) n`),
     for ANY redundancy count `copies : ℕ` or intra-block FEC.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (backlog pairOf)
open Unisono.Solutions.Baseline (StarEq)

variable {H : Type} {R : ℕ}

/-! ## Section 1: `Star` peer-link asymmetry blindness on `UnifiedWorld` -/

section StarBarrier

/-- Two dynamic outcomes `(ω, ω')` agree everywhere except possibly on `pairSplitG z` for
non-sender peer pairs `z` (`sender ∉ z.1`). -/
def PeerSplitOnlyDiff (sender : H) (ω ω' : DynSpace H R) : Prop :=
  ∀ c : DynCoord H R,
    (∀ z : HostPair H, c = .pairSplitG z → sender ∈ z.1) → ω' c = ω c

theorem PeerSplitOnlyDiff.extractDyn_eq {sender : H} {ω ω' : DynSpace H R}
    (h : PeerSplitOnlyDiff sender ω ω') (c : DynCoord H R)
    (hc : ∀ z : HostPair H, c = .pairSplitG z → sender ∈ z.1) :
    extractDyn ω' c = extractDyn ω c := by
  unfold extractDyn
  rw [h c hc]

theorem PeerSplitOnlyDiff.baseSplit_eq [DecidableEq H] {sender : H} {θ : HyperPaths H R}
    {ω ω' : DynSpace H R} (h : PeerSplitOnlyDiff sender ω ω') {i j : H}
    (hij : i = sender ∨ j = sender) :
    PathSample.baseSplit θ (extractDyn ω') i j = PathSample.baseSplit θ (extractDyn ω) i j := by
  unfold PathSample.baseSplit
  split_ifs with heq
  · rfl
  · have hmem : sender ∈ (pairOf i j heq).1 := by
      rcases hij with rfl | rfl
      · exact Sym2.mem_mk_left i j
      · exact Sym2.mem_mk_right i j
    have hcoord : extractDyn ω' (.pairSplitG (pairOf i j heq))
        = extractDyn ω (.pairSplitG (pairOf i j heq)) :=
      h.extractDyn_eq (.pairSplitG (pairOf i j heq)) fun z hz => by
        cases DynCoord.pairSplitG.inj hz
        exact hmem
    dsimp only
    split_ifs <;> rw [hcoord]

/-- Altering `pairSplitG z` on any speaker-to-speaker peer pairs (`dep.sender ∉ z.1`) leaves all
clocks, devices, targets, and sender-incident links unchanged, yielding `StarEq`. -/
theorem unifiedWorld_starEq_of_peerSplit_change [DecidableEq H] (dep : Deployment H R)
    (θ : HyperSpace H R) {ω ω' : DynSpace H R}
    (h : PeerSplitOnlyDiff dep.sender ω ω') :
    StarEq (unifiedWorld dep (θ, ω)) (unifiedWorld dep (θ, ω')) := by
  have hnc : ∀ c : DynCoord H R, (∀ z, c ≠ .pairSplitG z) → extractDyn ω' c = extractDyn ω c :=
    fun c hc => h.extractDyn_eq c fun z hz => False.elim (hc z hz)
  have hrawHost : ∀ i t, PathSample.rawHostLogRateAt (extractHyper θ) (extractDyn ω') i t
      = PathSample.rawHostLogRateAt (extractHyper θ) (extractDyn ω) i t := fun i t => by
    unfold PathSample.rawHostLogRateAt
    rw [hnc (.hostLogRateG i) (fun _ hc => by cases hc)]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hnc (.hostWanderGP i k) (fun _ hc => by cases hc)]
  have hhostLog : ∀ i t, PathSample.hostLogRateAt (extractHyper θ) (extractDyn ω') i t
      = PathSample.hostLogRateAt (extractHyper θ) (extractDyn ω) i t := fun i t => by
    unfold PathSample.hostLogRateAt; rw [hrawHost]
  have hdevLog : ∀ x t, PathSample.devLogRateAt (extractHyper θ) (extractDyn ω') dep x t
      = PathSample.devLogRateAt (extractHyper θ) (extractDyn ω) dep x t := fun x t => by
    unfold PathSample.devLogRateAt PathSample.ownDevLogRateAt
    dsimp only
    rw [hrawHost, hnc (.devLogRateG x) (fun _ hc => by cases hc)]
    congr 1; congr 1; congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hnc (.devWanderGP x k) (fun _ hc => by cases hc)]
  have hhostRead : ∀ i t, PathSample.hostReading (extractHyper θ) (extractDyn ω') i t
      = PathSample.hostReading (extractHyper θ) (extractDyn ω) i t := fun i t => by
    unfold PathSample.hostReading
    rw [hnc (.hostOffsetG i) (fun _ hc => by cases hc)]
    have hfn : PathSample.hostLogRateAt (extractHyper θ) (extractDyn ω') i
        = PathSample.hostLogRateAt (extractHyper θ) (extractDyn ω) i := funext (hhostLog i)
    rw [hfn]
  have hhostP : ∀ i, PathSample.hostPaused (extractHyper θ) (extractDyn ω') i
      = PathSample.hostPaused (extractHyper θ) (extractDyn ω) i := fun i => by
    unfold PathSample.hostPaused
    have h0 : (fun m => extractDyn ω' (.hostPauseCells i 0 m))
        = fun m => extractDyn ω (.hostPauseCells i 0 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    have h1 : (fun m => extractDyn ω' (.hostPauseCells i 1 m))
        = fun m => extractDyn ω (.hostPauseCells i 1 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    rw [h0, h1]
  have hmedS : ∀ i, PathSample.mediumStorm (extractHyper θ) (extractDyn ω') i
      = PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i := fun i => by
    unfold PathSample.mediumStorm
    have h0 : (fun m => extractDyn ω' (.hostStormCells i 0 m))
        = fun m => extractDyn ω (.hostStormCells i 0 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    have h1 : (fun m => extractDyn ω' (.hostStormCells i 1 m))
        = fun m => extractDyn ω (.hostStormCells i 1 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    rw [h0, h1]
  have hlinkP : ∀ i j, PathSample.linkPaused (extractHyper θ) (extractDyn ω') i j
      = PathSample.linkPaused (extractHyper θ) (extractDyn ω) i j := fun i j => by
    unfold PathSample.linkPaused
    have h0 : (fun m => extractDyn ω' (.linkPauseCells i j 0 m))
        = fun m => extractDyn ω (.linkPauseCells i j 0 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    have h1 : (fun m => extractDyn ω' (.linkPauseCells i j 1 m))
        = fun m => extractDyn ω (.linkPauseCells i j 1 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    rw [h0, h1]
  have hout : ∀ i j, PathSample.outage (extractHyper θ) (extractDyn ω') i j
      = PathSample.outage (extractHyper θ) (extractDyn ω) i j := fun i j => by
    unfold PathSample.outage
    have h0 : (fun m => extractDyn ω' (.outageCells i j 0 m))
        = fun m => extractDyn ω (.outageCells i j 0 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    have h1 : (fun m => extractDyn ω' (.outageCells i j 1 m))
        = fun m => extractDyn ω (.outageCells i j 1 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    rw [h0, h1]
  have hstL : ∀ i j, PathSample.stormLoss (extractHyper θ) (extractDyn ω') i j
      = PathSample.stormLoss (extractHyper θ) (extractDyn ω) i j := fun i j => by
    unfold PathSample.stormLoss
    have h0 : (fun m => extractDyn ω' (.stormLossCells i j 0 m))
        = fun m => extractDyn ω (.stormLossCells i j 0 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    have h1 : (fun m => extractDyn ω' (.stormLossCells i j 1 m))
        = fun m => extractDyn ω (.stormLossCells i j 1 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    rw [h0, h1]
  have hchS : PathSample.channelStorm (extractHyper θ) (extractDyn ω')
      = PathSample.channelStorm (extractHyper θ) (extractDyn ω) := by
    unfold PathSample.channelStorm
    have h0 : (fun m => extractDyn ω' (.chStormCells 0 m))
        = fun m => extractDyn ω (.chStormCells 0 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    have h1 : (fun m => extractDyn ω' (.chStormCells 1 m))
        = fun m => extractDyn ω (.chStormCells 1 m) :=
      funext fun m => hnc _ (fun _ hc => by cases hc)
    rw [h0, h1]
  have hcapAt : ∀ n, PathSample.captureAt (extractHyper θ) (extractDyn ω') dep n
      = PathSample.captureAt (extractHyper θ) (extractDyn ω) dep n := fun n => by
    unfold PathSample.captureAt PathSample.devTimeOf
    have hfn : PathSample.devLogRateAt (extractHyper θ) (extractDyn ω') dep none
        = PathSample.devLogRateAt (extractHyper θ) (extractDyn ω) dep none := funext (hdevLog none)
    rw [hfn]
  have houtAt : ∀ r k, PathSample.outAt (extractHyper θ) (extractDyn ω') dep r k
      = PathSample.outAt (extractHyper θ) (extractDyn ω) dep r k := fun r k => by
    unfold PathSample.outAt PathSample.devStartTime PathSample.devTimeOf
    rw [hnc (.devStartG (dep.device r)) (fun _ hc => by cases hc)]
    have hfn : PathSample.devLogRateAt (extractHyper θ) (extractDyn ω') dep (some (dep.device r))
        = PathSample.devLogRateAt (extractHyper θ) (extractDyn ω) dep (some (dep.device r)) :=
      funext (hdevLog (some (dep.device r)))
    rw [hfn]
  have hcbJit : ∀ x b t, PathSample.devCbJitter (extractHyper θ) (extractDyn ω') dep x b t
      = PathSample.devCbJitter (extractHyper θ) (extractDyn ω) dep x b t := fun x b t => by
    unfold PathSample.devCbJitter
    rw [hnc (.devCbExp x b) (fun _ hc => by cases hc)]
  have hrepErr : ∀ x b t q,
      PathSample.devTotalReportErr (extractHyper θ) (extractDyn ω') dep x b t q
        = PathSample.devTotalReportErr (extractHyper θ) (extractDyn ω) dep x b t q :=
    fun x b t q => by
    unfold PathSample.devTotalReportErr
    dsimp only
    rw [hnc (.devReportGP x) (fun _ hc => by cases hc),
      hnc (.devQuantU x b) (fun _ hc => by cases hc),
      hnc (.devOutU x b) (fun _ hc => by cases hc),
      hnc (.devOutJumpG x b) (fun _ hc => by cases hc), hhostP]
  have hcapPre : ∀ b, PathSample.capturePrePause (extractHyper θ) (extractDyn ω') dep b
      = PathSample.capturePrePause (extractHyper θ) (extractDyn ω) dep b := fun b => by
    unfold PathSample.capturePrePause
    congr 1; funext j; dsimp only; rw [hcapAt, hcbJit]
  have hspkPre : ∀ r b, PathSample.speakerPrePause (extractHyper θ) (extractDyn ω') dep r b
      = PathSample.speakerPrePause (extractHyper θ) (extractDyn ω) dep r b := fun r b => by
    unfold PathSample.speakerPrePause PathSample.requestAt PathSample.devStartTime
      PathSample.devTimeOf
    congr 1; funext j; dsimp only
    rw [hnc (.devStartG (dep.device r)) (fun _ hc => by cases hc),
      show PathSample.devLogRateAt (extractHyper θ) (extractDyn ω') dep (some (dep.device r))
        = PathSample.devLogRateAt (extractHyper θ) (extractDyn ω) dep (some (dep.device r)) from
        funext (hdevLog (some (dep.device r))), hcbJit]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    change Clock.mk (PathSample.hostReading (extractHyper θ) (extractDyn ω') i) _ _
      = Clock.mk (PathSample.hostReading (extractHyper θ) (extractDyn ω) i) _ _
    congr 1; funext t; exact hhostRead i t
  · change CaptureDevice.mk (PathSample.captureAt (extractHyper θ) (extractDyn ω') dep) _ _ _ _ _ _
        _ _ _
      = CaptureDevice.mk (PathSample.captureAt (extractHyper θ) (extractDyn ω) dep) _ _ _ _ _ _
        _ _ _
    congr 1
    · funext n; exact hcapAt n
    · funext b; dsimp only; rw [hhostP, hcapPre]
    · funext b; dsimp only; rw [hcapAt, hcapPre, hhostRead, hrepErr]
    · funext b; dsimp only; rw [hhostP, hcapPre, hcapAt]
  · funext r
    change PlaybackDevice.mk (PathSample.outAt (extractHyper θ) (extractDyn ω') dep r) _ _ _ _ _ _ _
      = PlaybackDevice.mk (PathSample.outAt (extractHyper θ) (extractDyn ω) dep r) _ _ _ _ _ _ _
    congr 1
    · funext k; exact houtAt r k
    · funext b; dsimp only; rw [hhostP, hspkPre]
    · funext b; dsimp only; rw [houtAt, hspkPre, hhostRead, hrepErr]
  · funext n
    change PathSample.targetLatencyAt (extractHyper θ) (PathSample.captureAt _ _ _ n)
      = PathSample.targetLatencyAt (extractHyper θ) (PathSample.captureAt _ _ _ n)
    rw [hcapAt]
  · intro i j s q hij
    have hlv : PathSample.leaves (extractHyper θ) (extractDyn ω') i s
        = PathSample.leaves (extractHyper θ) (extractDyn ω) i s := by
      unfold PathSample.leaves; rw [hhostP]
    have hrel : PathSample.released (extractHyper θ) (extractDyn ω') i j s
        = PathSample.released (extractHyper θ) (extractDyn ω) i j s := by
      unfold PathSample.released; rw [hlv, hlinkP]
    have hct : PathSample.channelTime (extractHyper θ) (extractDyn ω') dep i s
        = PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s := by
      unfold PathSample.channelTime
      rw [hlv, h.baseSplit_eq (Or.inr rfl)]
    have htxNic : PathSample.txNicBase (extractHyper θ) (extractDyn ω') i
        = PathSample.txNicBase (extractHyper θ) (extractDyn ω) i := by
      unfold PathSample.txNicBase; rw [hnc (.hostNicSplitG i) (fun _ hc => by cases hc)]
    have hrxNic : PathSample.rxNicBase (extractHyper θ) (extractDyn ω') j
        = PathSample.rxNicBase (extractHyper θ) (extractDyn ω) j := by
      unfold PathSample.rxNicBase; rw [hnc (.hostNicSplitG j) (fun _ hc => by cases hc)]
    have htxJ : ∀ t, PathSample.txJitter (extractHyper θ) (extractDyn ω') i t
        = PathSample.txJitter (extractHyper θ) (extractDyn ω) i t := fun t => by
      unfold PathSample.txJitter
      dsimp only
      rw [hnc (.txJitCount i) (fun _ hc => by cases hc)]
      congr 1; rw [hnc (.txJitExp i _) (fun _ hc => by cases hc)]
    have hrxJ : ∀ t, PathSample.rxJitter (extractHyper θ) (extractDyn ω') j t
        = PathSample.rxJitter (extractHyper θ) (extractDyn ω) j t := fun t => by
      unfold PathSample.rxJitter
      dsimp only
      rw [hnc (.rxJitCount j) (fun _ hc => by cases hc)]
      congr 1; rw [hnc (.rxJitExp j _) (fun _ hc => by cases hc)]
    have hownJ : ∀ t, PathSample.ownJitter (extractHyper θ) (extractDyn ω') i j t
        = PathSample.ownJitter (extractHyper θ) (extractDyn ω) i j t := fun t => by
      unfold PathSample.ownJitter
      dsimp only
      rw [hnc (.ownJitCount i j) (fun _ hc => by cases hc)]
      congr 1; rw [hnc (.ownJitExp i j _) (fun _ hc => by cases hc)]
    have hpktJ : ∀ t, PathSample.pktJitter (extractHyper θ) (extractDyn ω') i j t q
        = PathSample.pktJitter (extractHyper θ) (extractDyn ω) i j t q := fun t => by
      unfold PathSample.pktJitter
      rw [hnc (.pktJitExp i j q) (fun _ hc => by cases hc)]
    have hdynB : ∀ r1 c1, PathSample.dynBaseDelay (extractHyper θ) (extractDyn ω') i j r1 c1
        = PathSample.dynBaseDelay (extractHyper θ) (extractDyn ω) i j r1 c1 := fun r1 c1 => by
      unfold PathSample.dynBaseDelay
      dsimp only
      rw [hnc (.routeJumpCount i j) (fun _ hc => by cases hc)]
      congr 2; rw [hnc (.routeJumpExp i j _) (fun _ hc => by cases hc)]
    have hmacD : ∀ r1 c1 sb chb,
        PathSample.macRetryDelay (extractHyper θ) (extractDyn ω') i j r1 c1 sb chb q
        = PathSample.macRetryDelay (extractHyper θ) (extractDyn ω) i j r1 c1 sb chb q :=
      fun r1 c1 sb chb => by
        unfold PathSample.macRetryDelay
        rw [hnc (.pktMacU i j q) (fun _ hc => by cases hc),
          hnc (.pktMacExp i j q) (fun _ hc => by cases hc)]
    have hlost : PathSample.lost (extractHyper θ) (extractDyn ω') dep i j s q
        ↔ PathSample.lost (extractHyper θ) (extractDyn ω) dep i j s q := by
      unfold PathSample.lost
      dsimp only
      rw [hlv, hrel, hct, hmedS, hchS, hout, hstL,
        hnc (.pktMacU i j q) (fun _ hc => by cases hc),
        hnc (.pktDropU i j q) (fun _ hc => by cases hc)]
    have harr : PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω') dep i j s q
        = PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω) dep i j s q := by
      unfold PathSample.arrivesAtRx; dsimp only
      rw [hlv, hrel, hct, hmedS, hchS, htxNic, htxJ, h.baseSplit_eq hij, hdynB, hmacD, hownJ, hpktJ]
    have hreach : PathSample.reaches (extractHyper θ) (extractDyn ω') dep i j s q
        = PathSample.reaches (extractHyper θ) (extractDyn ω) dep i j s q := by
      unfold PathSample.reaches; rw [harr, hrxNic, hrxJ]
    have hobs : PathSample.observed (extractHyper θ) (extractDyn ω') dep i j s q
        = PathSample.observed (extractHyper θ) (extractDyn ω) dep i j s q := by
      unfold PathSample.observed; rw [hreach, hhostP]
    constructor
    · change PathSample.delivery (extractHyper θ) (extractDyn ω') dep i j s q
        = PathSample.delivery (extractHyper θ) (extractDyn ω) dep i j s q
      unfold PathSample.delivery
      by_cases hl : PathSample.lost (extractHyper θ) (extractDyn ω) dep i j s q
      · simp [hlost.mpr hl, hl]
      · simp [hlost.not.mpr hl, hl, hobs]
    · exact hreach

/-- **Star playback invariance on `UnifiedWorld`:** every `Star` coded solution plays identically
regardless of peer-to-peer directional split asymmetries `pairSplitG z` (`dep.sender ∉ z.1`). -/
theorem star_coded_plays_eq_of_peerSplit_change [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) {Msg : Type} {τ : CodedSolution H R Msg} (hstar : τ.IsStar dep.sender)
    (θ : HyperSpace H R) {ω ω' : DynSpace H R} (h : PeerSplitOnlyDiff dep.sender ω ω') :
    τ.plays (unifiedWorld dep (θ, ω')) lookahead = τ.plays (unifiedWorld dep (θ, ω)) lookahead :=
  ((unifiedWorld_starEq_of_peerSplit_change dep θ h).coded_run_eq lookahead hstar).2

/-- **Star cost invariance on `UnifiedWorld`:** every `Star` coded solution incurs identical cost
regardless of peer-to-peer directional split asymmetries `pairSplitG z` (`dep.sender ∉ z.1`). -/
theorem star_coded_cost_eq_of_peerSplit_change [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {Msg : Type} {τ : CodedSolution H R Msg}
    (hstar : τ.IsStar dep.sender) (θ : HyperSpace H R) {ω ω' : DynSpace H R}
    (h : PeerSplitOnlyDiff dep.sender ω ω') :
    τ.cost (unifiedWorld dep (θ, ω')) lookahead c
      = τ.cost (unifiedWorld dep (θ, ω)) lookahead c := by
  have hst := unifiedWorld_starEq_of_peerSplit_change dep θ h
  unfold CodedSolution.cost
  rw [(hst.coded_run_eq lookahead hstar).2]
  obtain ⟨-, -, -, hsrc, hspk, htgt, -⟩ := hst
  generalize unifiedWorld dep (θ, ω) = w at hsrc hspk htgt ⊢
  generalize unifiedWorld dep (θ, ω') = w' at hsrc hspk htgt ⊢
  cases w; cases w'; dsimp only at hsrc hspk htgt; subst hsrc hspk htgt; rfl

end StarBarrier

/-! ## Section 2: Constant-target tracking barrier (`FixedDelay`) on `UnifiedWorld` -/

section FixedTargetBarrier

/-- Strictly positive probability mass of `(-∞, -2]` under `N(0, 1)`. -/
theorem gaussianReal_Iic_neg_two_pos : 0 < gaussianReal 0 1 (Set.Iic (-2 : ℝ)) := by
  have hsub : Set.Icc (-3 : ℝ) (-2) ⊆ Set.Iic (-2 : ℝ) := fun _ hx => hx.2
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  have hmin : ∀ x ∈ Set.Icc (-3 : ℝ) (-2),
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-9 / 2)) ≤ gaussianPDF 0 1 x := fun x hx => by
    unfold gaussianPDF gaussianPDFReal
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.coe_one, sub_zero, mul_one]
    gcongr
    have : x ^ 2 ≤ 9 := by nlinarith [hx.1, hx.2]
    linarith
  have hpos : 0 < ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-9 / 2)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
      (Real.exp_pos _))
  calc 0 < ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-9 / 2))
            * volume (Set.Icc (-3 : ℝ) (-2)) := by
          rw [Real.volume_Icc]
          exact ENNReal.mul_pos hpos.ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    _ = ∫⁻ _ in Set.Icc (-3 : ℝ) (-2),
          ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-9 / 2)) ∂volume := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Set.Icc (-3 : ℝ) (-2), gaussianPDF 0 1 x ∂volume :=
          setLIntegral_mono' measurableSet_Icc hmin

/-- Strictly positive probability mass of `[3, ∞)` under `N(0, 1)`. -/
theorem gaussianReal_Ici_three_pos : 0 < gaussianReal 0 1 (Set.Ici (3 : ℝ)) := by
  have hsub : Set.Icc (3 : ℝ) 4 ⊆ Set.Ici (3 : ℝ) := fun _ hx => hx.1
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  have hmin : ∀ x ∈ Set.Icc (3 : ℝ) 4,
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-8)) ≤ gaussianPDF 0 1 x := fun x hx => by
    unfold gaussianPDF gaussianPDFReal
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.coe_one, sub_zero, mul_one]
    gcongr
    have : x ^ 2 ≤ 16 := by nlinarith [hx.1, hx.2]
    linarith
  have hpos : 0 < ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-8)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
      (Real.exp_pos _))
  calc 0 < ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-8))
            * volume (Set.Icc (3 : ℝ) 4) := by
          rw [Real.volume_Icc]
          exact ENNReal.mul_pos hpos.ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    _ = ∫⁻ _ in Set.Icc (3 : ℝ) 4,
          ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-8)) ∂volume := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Set.Icc (3 : ℝ) 4, gaussianPDF 0 1 x ∂volume :=
          setLIntegral_mono' measurableSet_Icc hmin

/-- Explicit strictly positive universal tracking-variance floor for ANY constant playout latency
`L : ℝ` against `UnifiedWorld`'s regime-switching target latency `targetLatencyAt θ t`. -/
def fixedTargetTrackFloor : ℝ≥0∞ :=
  ENNReal.ofReal ((2 / 100 : ℝ) ^ 2)
    * min (gaussianReal 0 1 (Set.Iic (-2 : ℝ))) (gaussianReal 0 1 (Set.Ici (3 : ℝ)))

theorem fixedTargetTrackFloor_pos : 0 < fixedTargetTrackFloor :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (lt_min gaussianReal_Iic_neg_two_pos gaussianReal_Ici_three_pos).ne'

/-- Measurability of the active target-latency regime index `targetRegime (extractHyper θ) t`. -/
theorem measurable_activeTargetRegime (t : Time) :
    Measurable fun θ : HyperSpace H R => PathSample.targetRegime (extractHyper θ) t := by
  unfold PathSample.targetRegime PathSample.targetSwRate regimeIdx PathSample.logNorm
  have hsw : Measurable fun θ : HyperSpace H R =>
      extractHyper θ .swTargetCells
        (Real.exp (Real.log (1 / 600) + 1 * θ .swTargetRateG) * t) := by
    have h1 : (fun θ : HyperSpace H R =>
          extractHyper θ .swTargetCells
            (Real.exp (Real.log (1 / 600) + 1 * θ .swTargetRateG) * t))
        = (fun p : GenerativeWorld.Cells × Time => GenerativeWorld.pausedPath p.1 p.2) ∘
          (fun θ : HyperSpace H R => (θ .swTargetCells,
            Real.exp (Real.log (1 / 600) + 1 * θ .swTargetRateG) * t)) := rfl
    rw [h1]
    exact measurable_pausedPath_uncurry.comp
      ((measurable_pi_apply _).prodMk
        (((Real.continuous_exp.measurable.comp
          (measurable_const.add (measurable_const.mul (measurable_pi_apply _)))).mul
          measurable_const)))
  exact Int.measurable_floor.comp hsw

/-- Measurability of `{θ | θ (.targetRegimeParam 0 (targetRegime θ t)) ∈ A}`. -/
theorem measurableSet_activeTargetParam_mem (t : Time) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {θ : HyperSpace H R |
      θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t)) ∈ A} := by
  have hpart : {θ : HyperSpace H R |
        θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t)) ∈ A}
      = ⋃ m : ℤ, ({θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m}
        ∩ {θ : HyperSpace H R | θ (.targetRegimeParam 0 m) ∈ A}) := by
    ext θ; simp
  rw [hpart]
  exact MeasurableSet.iUnion fun m =>
    ((measurable_activeTargetRegime t) (measurableSet_singleton m)).inter
      (hA.preimage (measurable_pi_apply _))

/-- **Exact law of the active target-latency regime parameter `θ (.targetRegimeParam 0 m)`:**
because the regime index `m = targetRegime θ t` depends only on `(swTargetCells, targetSwRateG)`,
which are independent of the family `m ↦ targetRegimeParam 0 m`, the active parameter has exact
marginal distribution `N(0, 1)` at EVERY true time `t : Time`! -/
theorem hyperMeasure_activeTargetParam_mem (t : Time) {A : Set ℝ} (hA : MeasurableSet A) :
    hyperMeasure {θ : HyperSpace H R |
        θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t)) ∈ A}
      = gaussianReal 0 1 A := by
  let swCoords : Set (HyperCoord H R) := {.swTargetCells, .swTargetRateG}
  have hpi : iIndepFun (fun (c : HyperCoord H R) (θ : HyperSpace H R) => θ c) hyperMeasure :=
    iIndepFun_infinitePi fun _ => measurable_id
  have hpart : {θ : HyperSpace H R |
        θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t)) ∈ A}
      = ⋃ m : ℤ, ({θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m}
        ∩ {θ : HyperSpace H R | θ (.targetRegimeParam 0 m) ∈ A}) := by
    ext θ; simp
  have hdisj_m : Pairwise fun m₁ m₂ : ℤ =>
      Disjoint ({θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m₁}
        ∩ {θ : HyperSpace H R | θ (.targetRegimeParam 0 m₁) ∈ A})
      ({θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m₂}
        ∩ {θ : HyperSpace H R | θ (.targetRegimeParam 0 m₂) ∈ A}) := fun m₁ m₂ hne =>
    Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.1.symm.trans h2.1)
  have hreg_meas := measurable_activeTargetRegime (H := H) (R := R) t
  have hm_each : ∀ m : ℤ, MeasurableSet
      ({θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m}
        ∩ {θ : HyperSpace H R | θ (.targetRegimeParam 0 m) ∈ A}) := fun m =>
    (hreg_meas (measurableSet_singleton m)).inter (hA.preimage (measurable_pi_apply _))
  have hind_m : ∀ m : ℤ,
      hyperMeasure ({θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m}
        ∩ {θ : HyperSpace H R | θ (.targetRegimeParam 0 m) ∈ A})
      = hyperMeasure {θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m}
        * gaussianReal 0 1 A := fun m => by
    have hdisj : Disjoint swCoords {HyperCoord.targetRegimeParam 0 m} := by
      rw [Set.disjoint_singleton_right]
      simp only [swCoords, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · intro hc; cases hc
      · intro hc; cases hc
    have hind := iIndepFun.indepFun_set₀ hdisj hpi (fun c => (measurable_pi_apply c).aemeasurable)
    let cCells : swCoords := ⟨.swTargetCells, by simp [swCoords]⟩
    let cRate : swCoords := ⟨.swTargetRateG, by simp [swCoords]⟩
    let regFn : ((c : swCoords) → c.1.Val) → ℤ := fun f =>
      ⌊GenerativeWorld.pausedPath (f cCells)
        (Real.exp (Real.log (1 / 600) + 1 * (f cRate : ℝ)) * t)⌋
    have hregFn_meas : Measurable regFn := by
      have hcomp : regFn = (Int.floor ∘ fun p : GenerativeWorld.Cells × Time =>
            GenerativeWorld.pausedPath p.1 p.2) ∘
          (fun f : (c : swCoords) → c.1.Val =>
            (f cCells, Real.exp (Real.log (1 / 600) + 1 * (f cRate : ℝ)) * t)) := rfl
      rw [hcomp]
      exact (Int.measurable_floor.comp measurable_pausedPath_uncurry).comp
        ((measurable_pi_apply cCells).prodMk
          ((Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul (measurable_pi_apply cRate)))).mul
            measurable_const))
    let S1 : Set ((c : swCoords) → c.1.Val) := regFn ⁻¹' {m}
    let cPar : ({HyperCoord.targetRegimeParam (H := H) (R := R) 0 m} : Set (HyperCoord H R)) :=
      ⟨.targetRegimeParam 0 m, rfl⟩
    let S2 : Set ((c : ({HyperCoord.targetRegimeParam (H := H) (R := R) 0 m} :
        Set (HyperCoord H R))) → c.1.Val) := (fun f => f cPar) ⁻¹' A
    have hpre1 : {θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m}
        = (fun θ (c : swCoords) => θ c.1) ⁻¹' S1 := rfl
    have hpre2 : {θ : HyperSpace H R | θ (.targetRegimeParam 0 m) ∈ A}
        = (fun θ (c : ({HyperCoord.targetRegimeParam (H := H) (R := R) 0 m} :
            Set (HyperCoord H R))) => θ c.1) ⁻¹' S2 := rfl
    rw [hpre1, hpre2, hind.measure_inter_preimage_eq_mul S1 S2
      (hregFn_meas (measurableSet_singleton m)) (hA.preimage (measurable_pi_apply cPar)),
      ← hpre1, ← hpre2]
    congr 1
    have hmp := measurePreserving_eval_infinitePi
      (hyperCoordLaw (H := H) (R := R)) (.targetRegimeParam 0 m)
    change (Measure.infinitePi hyperCoordLaw)
      (Function.eval (.targetRegimeParam 0 m) ⁻¹' A) = gaussianReal 0 1 A
    exact hmp.measure_preimage hA.nullMeasurableSet
  rw [hpart, measure_iUnion hdisj_m hm_each]
  simp_rw [hind_m]
  rw [ENNReal.tsum_mul_right]
  have huniv : ∑' m : ℤ,
      hyperMeasure {θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m} = 1 := by
    have hdisj2 : Pairwise fun m₁ m₂ : ℤ =>
        Disjoint {θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m₁}
          {θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m₂} :=
      fun m₁ m₂ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2)
    rw [← measure_iUnion hdisj2 fun m => hreg_meas (measurableSet_singleton m)]
    have hu : (⋃ m : ℤ, {θ : HyperSpace H R | PathSample.targetRegime (extractHyper θ) t = m})
        = Set.univ := by ext θ; simp
    rw [hu, measure_univ]
  rw [huniv, one_mul]

/-- **Universal constant-target tracking floor on `UnifiedWorld`:** for EVERY true time `t : Time`
and EVERY fixed constant playout latency `L : ℝ`, the expected squared tracking error of `L`
against `UnifiedWorld`'s regime-switching target latency `targetLatencyAt θ t` is bounded below
by `fixedTargetTrackFloor > 0` (uniformly in `t` and `L`). -/
theorem targetLatencyAt_const_sq_floor (t : Time) (L : ℝ) :
    fixedTargetTrackFloor
      ≤ ∫⁻ θ : HyperSpace H R,
          ENNReal.ofReal ((PathSample.targetLatencyAt (extractHyper θ) t - L) ^ 2)
          ∂hyperMeasure := by
  have hgp_abs : ∀ θ : HyperSpace H R, |PathSample.targetGP (extractHyper θ) t| ≤ 1 := fun θ => by
    unfold PathSample.targetGP
    exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _)
      (extractHyper θ .targetModGP) t
  have hamp_le : ∀ θ : HyperSpace H R,
      |(1 / 2) * sigmoid (extractHyper θ (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper θ) t)))
        * PathSample.targetGP (extractHyper θ) t| ≤ 1 / 2 := fun θ => by
    have hs0 : 0 < sigmoid (extractHyper θ (.targetRegimeParam 1
        (PathSample.targetRegime (extractHyper θ) t))) := sigmoid_pos _
    have hs1 : sigmoid (extractHyper θ (.targetRegimeParam 1
        (PathSample.targetRegime (extractHyper θ) t))) < 1 := sigmoid_lt_one _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hs0]
    calc (1 / 2) * sigmoid _ * |PathSample.targetGP (extractHyper θ) t|
        ≤ (1 / 2) * 1 * 1 := by
            have := hgp_abs θ
            nlinarith
      _ = 1 / 2 := by ring
  -- Lower/upper envelopes of `targetLatencyAt` on `g ≤ -2` and `3 ≤ g`:
  have hexp_neg : Real.exp (-(1 / 5 : ℝ)) ≤ 5 / 6 := by
    have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
      have := Real.add_one_le_exp (1 / 5 : ℝ); linarith
    rw [Real.exp_neg, ← inv_inv (5 / 6 : ℝ)]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hexp_pos : (31 / 20 : ℝ) ≤ Real.exp (11 / 20 : ℝ) := by
    have := Real.add_one_le_exp (11 / 20 : ℝ); linarith
  by_cases hL : L ≤ 62 / 1000
  · -- When `L ≤ 62 ms`, on `{g ≥ 3}` we have `target ≥ 85 ms`, so `|target - L| ≥ 23 ms > 20 ms`.
    have hexp_pos8 : (17 / 10 : ℝ) ≤ Real.exp (11 / 20 : ℝ) := by
      have h1 : (1 + (11 / 160 : ℝ)) ≤ Real.exp (11 / 160 : ℝ) := by
        have := Real.add_one_le_exp (11 / 160 : ℝ); linarith
      have h8 : Real.exp (11 / 20 : ℝ) = (Real.exp (11 / 160 : ℝ)) ^ 8 := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num
      rw [h8]
      calc (17 / 10 : ℝ) ≤ (1 + 11 / 160 : ℝ) ^ 8 := by norm_num
        _ ≤ (Real.exp (11 / 160 : ℝ)) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
    let E : Set (HyperSpace H R) :=
      {θ | (3 : ℝ) ≤ θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t))}
    have hE_val : ∀ θ ∈ E, (2 / 100 : ℝ) ^ 2
        ≤ (PathSample.targetLatencyAt (extractHyper θ) t - L) ^ 2 := fun θ hθ => by
      have hrew : Real.exp (Real.log (1 / 20) + 7 / 20 *
            extractHyper θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t)))
          * Real.exp (1 / 2 * sigmoid (extractHyper θ (.targetRegimeParam 1
              (PathSample.targetRegime (extractHyper θ) t)))
            * PathSample.targetGP (extractHyper θ) t)
          = Real.exp (Real.log (1 / 20) + 7 / 20 *
              θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t))
            + 1 / 2 * sigmoid (extractHyper θ (.targetRegimeParam 1
                (PathSample.targetRegime (extractHyper θ) t)))
              * PathSample.targetGP (extractHyper θ) t) := by
        rw [← Real.exp_add]; rfl
      have htarget : PathSample.targetLatencyAt (extractHyper θ) t
          = Real.exp (Real.log (1 / 20) + 7 / 20 *
              θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t))
            + 1 / 2 * sigmoid (extractHyper θ (.targetRegimeParam 1
                (PathSample.targetRegime (extractHyper θ) t)))
              * PathSample.targetGP (extractHyper θ) t) := by
        unfold PathSample.targetLatencyAt PathSample.logNorm
        exact hrew
      have htgt : 85 / 1000 ≤ PathSample.targetLatencyAt (extractHyper θ) t := by
        rw [htarget]
        have hamp := (abs_le.mp (hamp_le θ)).1
        have hcomb : Real.log (1 / 20) + 11 / 20
            ≤ Real.log (1 / 20) + 7 / 20 * θ (.targetRegimeParam 0
                (PathSample.targetRegime (extractHyper θ) t))
              + 1 / 2 * sigmoid (extractHyper θ (.targetRegimeParam 1
                  (PathSample.targetRegime (extractHyper θ) t)))
                * PathSample.targetGP (extractHyper θ) t := by
          have hg : (3 : ℝ) ≤ θ (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper θ) t)) := hθ
          linarith
        calc (85 / 1000 : ℝ) = (1 / 20) * (17 / 10) := by norm_num
          _ ≤ (1 / 20) * Real.exp (11 / 20) := by linarith
          _ = Real.exp (Real.log (1 / 20) + 11 / 20) := by
                rw [Real.exp_add, Real.exp_log (by norm_num)]
          _ ≤ Real.exp _ := Real.exp_le_exp.mpr hcomb
      have hdiff : 2 / 100 ≤ PathSample.targetLatencyAt (extractHyper θ) t - L := by linarith
      nlinarith
    calc fixedTargetTrackFloor
        ≤ ENNReal.ofReal ((2 / 100 : ℝ) ^ 2) * gaussianReal 0 1 (Set.Ici (3 : ℝ)) := by
            unfold fixedTargetTrackFloor; gcongr; exact min_le_right _ _
      _ = ENNReal.ofReal ((2 / 100 : ℝ) ^ 2) * hyperMeasure E := by
            rw [← hyperMeasure_activeTargetParam_mem (H := H) (R := R) t measurableSet_Ici]; rfl
      _ = ∫⁻ _ in E, ENNReal.ofReal ((2 / 100 : ℝ) ^ 2) ∂hyperMeasure :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ θ in E,
            ENNReal.ofReal ((PathSample.targetLatencyAt (extractHyper θ) t - L) ^ 2)
            ∂hyperMeasure :=
            setLIntegral_mono' (measurableSet_activeTargetParam_mem t measurableSet_Ici)
              fun θ hθ => ENNReal.ofReal_le_ofReal (hE_val θ hθ)
      _ ≤ ∫⁻ θ, ENNReal.ofReal ((PathSample.targetLatencyAt (extractHyper θ) t - L) ^ 2)
            ∂hyperMeasure := setLIntegral_le_lintegral _ _
  · -- `62 / 1000 < L`: on `{g ≤ -2}`, `target ≤ (1/20) * (5/6) = 5/120 < 41.7 ms`, diff > 20.3 ms!
    let E : Set (HyperSpace H R) :=
      {θ | θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t)) ≤ (-2 : ℝ)}
    have hE_val : ∀ θ ∈ E, (2 / 100 : ℝ) ^ 2
        ≤ (PathSample.targetLatencyAt (extractHyper θ) t - L) ^ 2 := fun θ hθ => by
      have hrew : Real.exp (Real.log (1 / 20) + 7 / 20 *
            extractHyper θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t)))
          * Real.exp (1 / 2 * sigmoid (extractHyper θ (.targetRegimeParam 1
              (PathSample.targetRegime (extractHyper θ) t)))
            * PathSample.targetGP (extractHyper θ) t)
          = Real.exp (Real.log (1 / 20) + 7 / 20 *
              θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t))
            + 1 / 2 * sigmoid (extractHyper θ (.targetRegimeParam 1
                (PathSample.targetRegime (extractHyper θ) t)))
              * PathSample.targetGP (extractHyper θ) t) := by
        rw [← Real.exp_add]; rfl
      have htarget : PathSample.targetLatencyAt (extractHyper θ) t
          = Real.exp (Real.log (1 / 20) + 7 / 20 *
              θ (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper θ) t))
            + 1 / 2 * sigmoid (extractHyper θ (.targetRegimeParam 1
                (PathSample.targetRegime (extractHyper θ) t)))
              * PathSample.targetGP (extractHyper θ) t) := by
        unfold PathSample.targetLatencyAt PathSample.logNorm
        exact hrew
      have htgt : PathSample.targetLatencyAt (extractHyper θ) t ≤ 42 / 1000 := by
        rw [htarget]
        have hamp := (abs_le.mp (hamp_le θ)).2
        have hcomb : Real.log (1 / 20) + 7 / 20 * θ (.targetRegimeParam 0
                (PathSample.targetRegime (extractHyper θ) t))
              + 1 / 2 * sigmoid (extractHyper θ (.targetRegimeParam 1
                  (PathSample.targetRegime (extractHyper θ) t)))
                * PathSample.targetGP (extractHyper θ) t
            ≤ Real.log (1 / 20) + (-(1 / 5)) := by
          have hg : θ (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper θ) t)) ≤ (-2 : ℝ) := hθ
          linarith
        calc Real.exp _ ≤ Real.exp (Real.log (1 / 20) + (-(1 / 5))) := Real.exp_le_exp.mpr hcomb
          _ = (1 / 20) * Real.exp (-(1 / 5)) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
          _ ≤ (1 / 20) * (5 / 6) := by linarith
          _ ≤ 42 / 1000 := by norm_num
      have hdiff : 2 / 100 ≤ L - PathSample.targetLatencyAt (extractHyper θ) t := by linarith
      nlinarith
    calc fixedTargetTrackFloor
        ≤ ENNReal.ofReal ((2 / 100 : ℝ) ^ 2) * gaussianReal 0 1 (Set.Iic (-2 : ℝ)) := by
            unfold fixedTargetTrackFloor; gcongr; exact min_le_left _ _
      _ = ENNReal.ofReal ((2 / 100 : ℝ) ^ 2) * hyperMeasure E := by
            rw [← hyperMeasure_activeTargetParam_mem (H := H) (R := R) t measurableSet_Iic]; rfl
      _ = ∫⁻ _ in E, ENNReal.ofReal ((2 / 100 : ℝ) ^ 2) ∂hyperMeasure :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ θ in E,
            ENNReal.ofReal ((PathSample.targetLatencyAt (extractHyper θ) t - L) ^ 2)
            ∂hyperMeasure :=
            setLIntegral_mono' (measurableSet_activeTargetParam_mem t measurableSet_Iic)
              fun θ hθ => ENNReal.ofReal_le_ofReal (hE_val θ hθ)
      _ ≤ ∫⁻ θ, ENNReal.ofReal ((PathSample.targetLatencyAt (extractHyper θ) t - L) ^ 2)
            ∂hyperMeasure := setLIntegral_le_lintegral _ _

end FixedTargetBarrier

/-! ## Section 3: `NoArq` (handover-only) burst-outage loss barrier on `UnifiedWorld` -/

section NoArqBarrier

/-- A coded solution is **handover-only** (no ARQ retransmission and no cross-block FEC) on
deployment `dep` if every message carrying frame data or coded symbols is sent strictly by
`dep.sender` at a `.handed` event and depends only on the frames just handed over. -/
def UnifiedHandoverOnly [DecidableEq H] (dep : Deployment H R) {Msg : Type}
    (τ : CodedSolution H R Msg) : Prop :=
  ∀ h view dst msg cs, (dst, msg, cs) ∈ (τ h view).sends → cs.needs ≠ ∅ →
    h = dep.sender ∧
      ∃ r frames rep, view.getLast? = some ⟨r, .handed frames rep⟩
        ∧ cs.needs ⊆ (frames.map Prod.fst).toFinset

/-- `FixedDelay.solution.toCoded` is handover-only for ANY `copies : ℕ` and ANY `L : ℝ`. -/
theorem fixedDelay_unifiedHandoverOnly [DecidableEq H] (dep : Deployment H R)
    (p : FixedDelay.Params H) (hps : p.sender = dep.sender) :
    UnifiedHandoverOnly dep (FixedDelay.solution p).toCoded := by
  intro h view dst msg cs hmem hne
  unfold Solution.toCoded at hmem
  simp only [List.mem_map] at hmem
  obtain ⟨⟨dst', msg', F⟩, hs, heq⟩ := hmem
  cases heq
  simp only [CodedSend.needs] at hne ⊢
  unfold FixedDelay.solution at hs
  rw [List.getLast?_map] at hs
  cases hlast : view.getLast? with
  | none => simp [hlast] at hs
  | some ev =>
      rcases ev with ⟨r, obs⟩
      cases obs with
      | handed frames rep =>
          simp only [hlast, Option.map_some, forgetEvent, forgetObservation, FixedDelay.act] at hs
          split_ifs at hs with hhs
          · cases hhd : frames.head? with
            | none => simp [hhd] at hs
            | some hd =>
                simp only [hhd, List.mem_flatMap, List.mem_replicate] at hs
                obtain ⟨_, _, _, heq2⟩ := hs
                cases heq2
                exact ⟨hhs.trans hps, r, frames, rep, rfl, Finset.Subset.refl _⟩
          · simp at hs
      | asked _ _ _ =>
          simp only [hlast, Option.map_some, forgetEvent, forgetObservation, FixedDelay.act] at hs
          split_ifs at hs
          · simp only [List.mem_replicate] at hs
            cases hs.2
            exact False.elim (hne rfl)
          · simp at hs
      | received _ m' _ _ =>
          rcases m' with ⟨pay, cs'⟩
          cases pay with
          | ask _ =>
              simp only [hlast, Option.map_some, forgetEvent, forgetObservation,
                FixedDelay.act] at hs
              split_ifs at hs
              · simp only [List.mem_replicate] at hs
                cases hs.2
                exact False.elim (hne rfl)
              · simp at hs
          | block _ _ =>
              simp only [hlast, Option.map_some, forgetEvent, forgetObservation,
                FixedDelay.act] at hs
              simp at hs
          | answer _ _ =>
              simp only [hlast, Option.map_some, forgetEvent, forgetObservation,
                FixedDelay.act] at hs
              simp at hs
      | timer =>
          simp only [hlast, Option.map_some, forgetEvent, forgetObservation, FixedDelay.act] at hs
          simp at hs

/-- Whenever a burst outage is active on directed link `(i, j)` at release time `released i j s`,
EVERY copy `q : ℕ` sent at true time `s` is dropped on `UnifiedWorld`. -/
theorem outage_drops_all_copies [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) (s : Time)
    (hout : 0 < backlog (PathSample.outage θ ω i j) (PathSample.released θ ω i j s)) (q : ℕ) :
    PathSample.delivery θ ω dep i j s q = none := by
  unfold PathSample.delivery
  have hl : PathSample.lost θ ω dep i j s q := Or.inl hout
  simp [hl]

/-- **Handover-only outage impossibility (`noArq_block_never_held_of_outage`):**
for ANY handover-only coded solution `τ` on `UnifiedWorld`, ANY capture block `b`, and ANY remote
host `h ≠ dep.sender`, if a burst outage is active on `(dep.sender, h)` at `w.source.handed b`,
then NO frame `n ∈ w.source.block b` EVER enters `st.held h` (or `st.symbols h g` / `st.inFlight`
to `h`) at ANY step `step : ℕ` of the run — regardless of `copies : ℕ` or intra-block FEC! -/
theorem noArq_block_never_held_of_outage [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    {Msg : Type} {τ : CodedSolution H R Msg} (hho : UnifiedHandoverOnly dep τ)
    (p : UnifiedSpace H R) (b : ℕ) {h : H} (hh : h ≠ dep.sender)
    (hout : 0 < backlog (PathSample.outage (extractHyper p.1) (extractDyn p.2) dep.sender h)
        (PathSample.released (extractHyper p.1) (extractDyn p.2) dep.sender h
          ((unifiedWorld dep p).source.handed b)))
    {n : ℕ} (hn : n ∈ (unifiedWorld dep p).source.block b) (step : ℕ) :
    let st := τ.states (unifiedWorld dep p) lookahead step
    n ∉ st.held h
      ∧ (∀ g i, i ∈ st.symbols h g → n ∉ g.needs i)
      ∧ (∀ m ∈ st.inFlight, m.destination = h → n ∉ m.contents.2.needs) := by
  set w := unifiedWorld dep p
  have hdeliv : ∀ q : ℕ, w.network.deliver dep.sender h (w.source.handed b) q = none := fun q =>
    outage_drops_all_copies dep (extractHyper p.1) (extractDyn p.2) dep.sender h
      (w.source.handed b) hout q
  -- Disjointness of distinct capture blocks on `w`:
  have hblk_uniq : ∀ b', n ∈ w.source.block b' → b' = b := fun b' hn' => by
    have hmem : ∀ k, n ∈ w.source.block k →
        w.source.first k ≤ n ∧ n < w.source.first (k + 1) := fun k hk => by
      simp only [CaptureDevice.block, List.mem_range'] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      have hlt : w.source.first k < w.source.first (k + 1) :=
        w.source.first_strictMono (Nat.lt_succ_self k)
      omega
    have h1 := hmem b hn
    have h2 := hmem b' hn'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h2.2.trans_le (w.source.first_strictMono.monotone (Nat.succ_le_of_lt hlt))).not_ge h1.1
    · exact (h1.2.trans_le (w.source.first_strictMono.monotone (Nat.succ_le_of_lt hgt))).not_ge h2.1
  -- Helper: `sendAll` preserves the 3-part invariant whenever sends come from `τ`.
  have hsendAll_pres : ∀ (src : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
      (st : CodedState H R Msg),
      (n ∉ st.held h ∧ (∀ g i, i ∈ st.symbols h g → n ∉ g.needs i)
        ∧ (∀ m ∈ st.inFlight, m.destination = h → n ∉ m.contents.2.needs)) →
      (∀ dst msg cs, (dst, msg, cs) ∈ sends → dst = h → n ∈ cs.needs →
        src = dep.sender ∧ t = w.source.handed b) →
      let st' := st.sendAll w src t held sends
      n ∉ st'.held h ∧ (∀ g i, i ∈ st'.symbols h g → n ∉ g.needs i)
        ∧ (∀ m ∈ st'.inFlight, m.destination = h → n ∉ m.contents.2.needs) := by
    intro src t held sends
    induction sends with
    | nil => intro st hinv _; exact hinv
    | cons x xs ih =>
        intro st hinv hcond
        refine ih (st.send w src t x.1 x.2.1 (x.2.2.authorize held)) ?_
          (fun dst msg cs hm => hcond dst msg cs (List.mem_cons_of_mem _ hm))
        refine ⟨hinv.1, hinv.2.1, fun m hm hdst hn_in => ?_⟩
        unfold CodedState.send at hm
        dsimp only at hm
        cases hd : w.network.deliver src x.1 t (st.sentCount src x.1) with
        | none =>
            rw [hd] at hm
            exact hinv.2.2 m hm hdst hn_in
        | some a =>
            rw [hd, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm_old | rfl
            · exact hinv.2.2 m hm_old hdst hn_in
            · dsimp only at hdst hn_in
              have hn_orig : n ∈ x.2.2.needs := by
                cases hx : x.2.2 with
                | raw F =>
                    rw [hx] at hn_in
                    exact (Finset.mem_filter.mp hn_in).1
                | fec g i =>
                    rw [hx] at hn_in
                    simp only [CodedSend.authorize] at hn_in
                    split_ifs at hn_in with hsub
                    · exact hn_in
                    · simp [CodedSend.needs] at hn_in
              have ⟨hsrc, ht⟩ := hcond x.1 x.2.1 x.2.2 (List.mem_cons_self ..) hdst hn_orig
              subst hsrc hdst ht
              rw [hdeliv] at hd
              cases hd
  induction step with
  | zero =>
      refine ⟨Finset.notMem_empty _, fun _ _ hi => False.elim (Finset.notMem_empty _ hi),
        fun _ hm => by cases hm⟩
  | succ step ih =>
      dsimp only [CodedSolution.states]
      set st := τ.states w lookahead step
      unfold CodedState.step
      cases he : earliest (st.toState.key w) st.toState.due with
      | none => exact ih
      | some due =>
          cases due with
          | handed b' =>
              dsimp only [CodedState.handle, CodedState.observe]
              have hinv0 : n ∉ (st.observe w w.sender (w.source.handed b')
                    (.handed ((w.source.brings b').map fun k => (k, w.target k))
                      (w.source.reported b'))).held h
                  ∧ (∀ g i, i ∈ (st.observe w w.sender (w.source.handed b')
                      (.handed ((w.source.brings b').map fun k => (k, w.target k))
                        (w.source.reported b'))).symbols h g → n ∉ g.needs i)
                  ∧ (∀ m ∈ (st.observe w w.sender (w.source.handed b')
                      (.handed ((w.source.brings b').map fun k => (k, w.target k))
                        (w.source.reported b'))).inFlight,
                      m.destination = h → n ∉ m.contents.2.needs) := by
                have hh' : h ≠ w.sender := hh
                refine ⟨?_, ?_, ih.2.2⟩
                · simp only [CodedState.observe, Function.update_of_ne hh']; exact ih.1
                · intro g i hi
                  simp only [CodedState.observe, Function.update_of_ne hh'] at hi
                  exact ih.2.1 g i hi
              refine hsendAll_pres w.sender (w.source.handed b') _ _ _ hinv0 ?_
              intro dst msg cs hmem _ hn_in
              have ⟨_, _, frames, rep, hlast, hsub⟩ := hho w.sender _ dst msg cs hmem
                (Finset.ne_empty_iff_nonempty.mpr ⟨n, hn_in⟩)
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
              simp only [List.getLast?_singleton, Option.some.injEq, Event.mk.injEq,
                Observation.handed.injEq] at hlast
              obtain ⟨_, rfl, _⟩ := hlast
              have hn_br : n ∈ w.source.brings b' := by
                have h1 := List.mem_toFinset.mp (hsub hn_in)
                obtain ⟨⟨k, _⟩, hk, rfl⟩ := List.mem_map.mp h1
                obtain ⟨m, hm, hm_eq⟩ := List.mem_map.mp hk
                cases hm_eq
                exact hm
              have hn_blk : n ∈ w.source.block b' := by
                unfold CaptureDevice.brings at hn_br
                split_ifs at hn_br
                · exact hn_br
                · cases hn_br
              exact ⟨rfl, by rw [hblk_uniq b' hn_blk]⟩
          | asked r b' =>
              dsimp only [CodedState.handle, CodedState.observe]
              have hinv0 : n ∉ (st.observe w (w.host r) ((w.speaker r).asked b')
                    (.asked r ((w.speaker r).block b') ((w.speaker r).reported b'))).held h
                  ∧ (∀ g i, i ∈ (st.observe w (w.host r) ((w.speaker r).asked b')
                      (.asked r ((w.speaker r).block b') ((w.speaker r).reported b'))).symbols h g
                      → n ∉ g.needs i)
                  ∧ (∀ m ∈ (st.observe w (w.host r) ((w.speaker r).asked b')
                      (.asked r ((w.speaker r).block b') ((w.speaker r).reported b'))).inFlight,
                      m.destination = h → n ∉ m.contents.2.needs) := by
                refine ⟨?_, ?_, ih.2.2⟩
                · by_cases hhr : h = w.host r
                  · subst hhr
                    simp only [CodedState.observe, Function.update_self, Observation.frames,
                      Finset.union_empty]
                    exact ih.1
                  · simp only [CodedState.observe, Function.update_of_ne hhr]; exact ih.1
                · intro g i hi
                  by_cases hhr : h = w.host r
                  · subst hhr
                    simp only [CodedState.observe, Function.update_self,
                      CodedState.symbolsAfter] at hi
                    exact ih.2.1 g i hi
                  · simp only [CodedState.observe, Function.update_of_ne hhr] at hi
                    exact ih.2.1 g i hi
              refine hsendAll_pres (w.host r) ((w.speaker r).asked b') _ _ _ hinv0 ?_
              intro dst msg cs hmem _ hn_in
              have ⟨_, _, _, _, hlast, _⟩ := hho (w.host r) _ dst msg cs hmem
                (Finset.ne_empty_iff_nonempty.mpr ⟨n, hn_in⟩)
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
              simp at hlast
          | arrival idx =>
              dsimp only
              cases hget : st.inFlight[idx]? with
              | none => exact ih
              | some m =>
                  have hm_in : m ∈ st.inFlight := List.mem_of_getElem? hget
                  dsimp only [CodedState.handle, CodedState.observe]
                  have hinv0 : n ∉ (({ st with inFlight := st.inFlight.eraseIdx idx }).observe w
                        m.destination m.arrival
                        (.received m.origin m.contents (st.brought m)
                          ((w.clock m.destination).read m.reached))).held h
                      ∧ (∀ g i, i ∈ (({ st with inFlight := st.inFlight.eraseIdx idx }).observe w
                          m.destination m.arrival
                          (.received m.origin m.contents (st.brought m)
                            ((w.clock m.destination).read m.reached))).symbols h g → n ∉ g.needs i)
                      ∧ (∀ m' ∈ (({ st with inFlight := st.inFlight.eraseIdx idx }).observe w
                          m.destination m.arrival
                          (.received m.origin m.contents (st.brought m)
                            ((w.clock m.destination).read m.reached))).inFlight,
                          m'.destination = h → n ∉ m'.contents.2.needs) := by
                    refine ⟨?_, ?_, ?_⟩
                    · by_cases hhd : h = m.destination
                      · subst hhd
                        simp only [CodedState.observe, Function.update_self, Observation.frames,
                          Finset.mem_union, not_or]
                        refine ⟨ih.1, fun hn_br => ?_⟩
                        unfold CodedState.brought at hn_br
                        cases hcs : m.contents.2 with
                        | raw F =>
                            rw [hcs] at hn_br
                            exact ih.2.2 m hm_in rfl (by simpa [hcs, CodedSend.needs] using hn_br)
                        | fec g i =>
                            rw [hcs] at hn_br
                            obtain ⟨j, hj, hnj⟩ := FecGroup.exists_needs_of_mem_recovered hn_br
                            rcases Finset.mem_insert.mp hj with rfl | hj_old
                            · exact ih.2.2 m hm_in rfl (by simpa [hcs, CodedSend.needs] using hnj)
                            · exact ih.2.1 g j hj_old hnj
                      · simp only [CodedState.observe, Function.update_of_ne hhd]; exact ih.1
                    · intro g i hi
                      by_cases hhd : h = m.destination
                      · subst hhd
                        simp only [CodedState.observe, Function.update_self,
                          CodedState.symbolsAfter] at hi
                        rcases hmc : m.contents with ⟨msg_m, cs_m⟩
                        cases cs_m with
                        | raw F =>
                            rw [hmc] at hi; exact ih.2.1 g i hi
                        | fec g' i' =>
                            rw [hmc] at hi
                            by_cases hgg : g = g'
                            · subst hgg
                              simp only [Function.update_self, Finset.mem_insert] at hi
                              rcases hi with rfl | hi_old
                              · exact fun hni => ih.2.2 m hm_in rfl
                                  (by simpa [hmc, CodedSend.needs] using hni)
                              · exact ih.2.1 g i hi_old
                            · dsimp only [Function.update] at hi
                              rw [dite_eq_right hgg] at hi
                              exact ih.2.1 g i hi
                      · simp only [CodedState.observe, Function.update_of_ne hhd] at hi
                        exact ih.2.1 g i hi
                    · intro m' hm' hdst
                      exact ih.2.2 m' (List.mem_of_mem_eraseIdx hm') hdst
                  refine hsendAll_pres m.destination m.arrival _ _ _ hinv0 ?_
                  intro dst msg cs hmem _ hn_in
                  have ⟨_, _, _, _, hlast, _⟩ := hho m.destination _ dst msg cs hmem
                    (Finset.ne_empty_iff_nonempty.mpr ⟨n, hn_in⟩)
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
                  simp at hlast
          | timer idx =>
              dsimp only
              cases hget : st.timers[idx]? with
              | none => exact ih
              | some u =>
                  dsimp only [CodedState.handle, CodedState.observe]
                  have hinv0 : n ∉ (({ st with timers := st.timers.eraseIdx idx }).observe w
                        u.host u.time .timer).held h
                      ∧ (∀ g i, i ∈ (({ st with timers := st.timers.eraseIdx idx }).observe w
                          u.host u.time .timer).symbols h g → n ∉ g.needs i)
                      ∧ (∀ m' ∈ (({ st with timers := st.timers.eraseIdx idx }).observe w
                          u.host u.time .timer).inFlight,
                          m'.destination = h → n ∉ m'.contents.2.needs) := by
                    refine ⟨?_, ?_, ih.2.2⟩
                    · by_cases hhu : h = u.host
                      · subst hhu
                        simp only [CodedState.observe, Function.update_self, Observation.frames,
                          Finset.union_empty]
                        exact ih.1
                      · simp only [CodedState.observe, Function.update_of_ne hhu]; exact ih.1
                    · intro g i hi
                      by_cases hhu : h = u.host
                      · subst hhu
                        simp only [CodedState.observe, Function.update_self,
                          CodedState.symbolsAfter] at hi
                        exact ih.2.1 g i hi
                      · simp only [CodedState.observe, Function.update_of_ne hhu] at hi
                        exact ih.2.1 g i hi
                  refine hsendAll_pres u.host u.time _ _ _ hinv0 ?_
                  intro dst msg cs hmem _ hn_in
                  have ⟨_, _, _, _, hlast, _⟩ := hho u.host _ dst msg cs hmem
                    (Finset.ne_empty_iff_nonempty.mpr ⟨n, hn_in⟩)
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
                  simp at hlast

private theorem codedState_sendAll_plays_eq [DecidableEq H] {Msg : Type} (w : World H R)
    (src : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) :
    (st.sendAll w src t held sends).plays = st.plays := by
  induction sends generalizing st with
  | nil => rfl
  | cons x xs ih =>
      simp only [CodedState.sendAll, List.foldl_cons]
      exact ih _

/-- **Every frame of a handover-outage block is permanently unplayed (`playTime = none`)**
by every remote speaker under ANY handover-only coded solution `τ` on `UnifiedWorld`. -/
theorem noArq_block_never_played_of_outage [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    {Msg : Type} {τ : CodedSolution H R Msg} (hho : UnifiedHandoverOnly dep τ)
    (p : UnifiedSpace H R) (b : ℕ) (r : Fin R) (hr : dep.host r ≠ dep.sender)
    (hout : 0 < backlog (PathSample.outage (extractHyper p.1) (extractDyn p.2)
          dep.sender (dep.host r))
        (PathSample.released (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
          ((unifiedWorld dep p).source.handed b)))
    {n : ℕ} (hn : n ∈ (unifiedWorld dep p).source.block b) :
    (unifiedWorld dep p).playTime (τ.plays (unifiedWorld dep p) lookahead) r n = none := by
  set w := unifiedWorld dep p
  have hnot_held : ∀ step : ℕ, n ∉ (τ.states w lookahead step).held (dep.host r) := fun step =>
    (noArq_block_never_held_of_outage dep lookahead hho p b hr hout hn step).1
  have hfar : ∀ k x, τ.plays w lookahead r k = some x → (1 : ℝ) ≤ |(n : ℝ) - x| := by
    intro k x hx
    have hstep_far : ∀ step : ℕ, (τ.states w lookahead step).plays r k = some x →
        (1 : ℝ) ≤ |(n : ℝ) - x| := by
      intro step
      induction step with
      | zero => intro h0; cases h0
      | succ step ih =>
          intro h1
          dsimp only [CodedSolution.states] at h1
          set st := τ.states w lookahead step
          unfold CodedState.step at h1
          cases he : earliest (st.toState.key w) st.toState.due with
          | none => rw [he] at h1; exact ih h1
          | some due =>
              rw [he] at h1
              cases due with
              | handed b' =>
                  dsimp only [CodedState.handle] at h1
                  rw [codedState_sendAll_plays_eq] at h1
                  exact ih h1
              | arrival idx =>
                  dsimp only at h1
                  cases hget : st.inFlight[idx]? with
                  | none => rw [hget] at h1; exact ih h1
                  | some m =>
                      rw [hget] at h1
                      dsimp only [CodedState.handle] at h1
                      rw [codedState_sendAll_plays_eq] at h1
                      exact ih h1
              | timer idx =>
                  dsimp only at h1
                  cases hget : st.timers[idx]? with
                  | none => rw [hget] at h1; exact ih h1
                  | some u =>
                      rw [hget] at h1
                      dsimp only [CodedState.handle] at h1
                      rw [codedState_sendAll_plays_eq] at h1
                      exact ih h1
              | asked r' b' =>
                  dsimp only [CodedState.handle] at h1
                  rw [codedState_sendAll_plays_eq] at h1
                  split_ifs at h1 with hrk hlt
                  · obtain ⟨rfl, _⟩ := hrk
                    cases hact : (τ (w.host r) _).plays k with
                    | none => rw [hact] at h1; simp [playable] at h1
                    | some y =>
                        rw [hact] at h1
                        dsimp only [playable] at h1
                        split_ifs at h1 with hcond
                        · simp only [Option.some.injEq] at h1
                          subst h1
                          by_contra hlt1
                          push Not at hlt1
                          have hlt_la : |(n : ℝ) - y| < ((lookahead : ℕ) : ℝ) := by
                            have h1la : (1 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := by
                              exact_mod_cast lookahead.pos
                            linarith
                          have hmem : n ∈ st.held (w.host r) ∪ ∅ := hcond.2 n hlt_la
                          rw [Finset.union_empty] at hmem
                          exact hnot_held step hmem
                  · exact ih h1
    unfold CodedSolution.plays at hx
    split_ifs at hx with hex
    · exact hstep_far (Nat.find hex) hx
  unfold World.playTime Spec.playTime
  have hncov : ¬ ∃ k, Covers (τ.plays w lookahead r) k n := by
    rintro ⟨k, x, y, hkx, hky, hxy, hy2, hxn, hny⟩
    have h1 := hfar k x hkx
    have h2 := hfar (k + 1) y hky
    rw [abs_of_nonneg (sub_nonneg.mpr hxn)] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr hny)] at h2
    linarith
  simp [hncov]

end NoArqBarrier

end Unisono.Solutions.Adaptive.Unified
