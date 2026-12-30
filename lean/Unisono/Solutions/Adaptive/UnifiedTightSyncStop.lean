-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Spec.CodedTransport
public import Unisono.Spec.Models.UnifiedWorldLower

/-!
# Causal Packet Stopping-Time Indifference & Optional-Stopping Product Bound (`UnifiedTightSyncStop`)

Provides the purely probabilistic and causal stopping-time foundation for bounding
multi-probe network sync accuracy on `UnifiedWorld`:

- `states_eq_of_pktCoords_eq_lt`: causal indifference of `σ.states w la k` to
  `(.pktMacU, .pktDropU, .pktJitExp, .pktMacExp)` on `(i, j)` for indices `q ≥ sentCount i j`.
- `pair_stopping_all_fail_prob_le`: exact 2-step optional-stopping product bound on
  `(ℕ → α) × (ℕ → α)` under `Measure.infinitePi`.
- `splitTwoLinkPktsEquiv` & `measurePreserving_splitTwoLinkPktsEquiv`: `MeasurePreserving`
  equivalence splitting `dynMeasure` into `(otherCoords) × (ℕ → PktSample) × (ℕ → PktSample)` for
  any `i ≠ j`.
-/

@[expose] public noncomputable section

set_option linter.concreteInstances false

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Streaming
open Unisono.Spec.Processes

variable {H : Type} {R : ℕ}

/-! ## Section 3: Causal Packet Stopping-Time Indifference & Optional-Stopping Product Bound -/

section CausalPacketStoppingTime

variable [DecidableEq H]

/-- Predicate picking the 4 per-packet coordinates of link `(i, j)` at index `q`. -/
def isLinkPktCoordAt (i j : H) (q : ℕ) : DynCoord H R → Prop
  | .pktMacU i' j' q' => i' = i ∧ j' = j ∧ q' = q
  | .pktDropU i' j' q' => i' = i ∧ j' = j ∧ q' = q
  | .pktJitExp i' j' q' => i' = i ∧ j' = j ∧ q' = q
  | .pktMacExp i' j' q' => i' = i ∧ j' = j ∧ q' = q
  | _ => False

/-- Predicate picking ALL per-packet coordinates of link `(i, j)` at indices `q ≥ Q`. -/
def isLinkPktCoordGe (i j : H) (Q : ℕ) : DynCoord H R → Prop
  | .pktMacU i' j' q' => i' = i ∧ j' = j ∧ Q ≤ q'
  | .pktDropU i' j' q' => i' = i ∧ j' = j ∧ Q ≤ q'
  | .pktJitExp i' j' q' => i' = i ∧ j' = j ∧ Q ≤ q'
  | .pktMacExp i' j' q' => i' = i ∧ j' = j ∧ Q ≤ q'
  | _ => False

/-- With the physical fields held fixed, a packet number affects
delivery only through its four private draws. The two numbers need
not coincide, and no independence between queue fields is assumed. -/
theorem unifiedWorld_match_packet [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (θ : HyperSpace H R)
    (i j : H) (Q : ℕ) {ω₁ ω₂ : DynSpace H R}
    (heq : ∀ c : DynCoord H R, ¬ isLinkPktCoordGe i j Q c → ω₁ c = ω₂ c) :
    let w₁ := unifiedWorld dep (θ, ω₁)
    let w₂ := unifiedWorld dep (θ, ω₂)
    w₁.clock = w₂.clock
    ∧ w₁.source = w₂.source
    ∧ w₁.speaker = w₂.speaker
    ∧ w₁.target = w₂.target
    ∧ ∀ i' j' s q n,
        extractDyn ω₁ (.pktMacU i' j' q) = extractDyn ω₂ (.pktMacU i' j' n) →
        extractDyn ω₁ (.pktDropU i' j' q) = extractDyn ω₂ (.pktDropU i' j' n) →
        extractDyn ω₁ (.pktJitExp i' j' q) = extractDyn ω₂ (.pktJitExp i' j' n) →
        extractDyn ω₁ (.pktMacExp i' j' q) = extractDyn ω₂ (.pktMacExp i' j' n) →
        w₁.network.deliver i' j' s q = w₂.network.deliver i' j' s n
        ∧ w₁.network.reach i' j' s q = w₂.network.reach i' j' s n := by
  intro w₁ w₂
  have hnot_pkt : ∀ c : DynCoord H R,
      (∀ i' j' q', c ≠ .pktMacU i' j' q' ∧ c ≠ .pktDropU i' j' q'
        ∧ c ≠ .pktJitExp i' j' q' ∧ c ≠ .pktMacExp i' j' q') →
      extractDyn ω₁ c = extractDyn ω₂ c := fun c hc => by
    unfold extractDyn
    have hnot : ¬ isLinkPktCoordGe i j Q c := by
      cases c <;> try exact id
      · exact False.elim ((hc _ _ _).2.2.1 rfl)
      · exact False.elim ((hc _ _ _).1 rfl)
      · exact False.elim ((hc _ _ _).2.2.2 rfl)
      · exact False.elim ((hc _ _ _).2.1 rfl)
    rw [heq c hnot]
  have hsame_c : ∀ c : DynCoord H R, ¬ isLinkPktCoordGe i j Q c →
      extractDyn ω₁ c = extractDyn ω₂ c := fun c h => by unfold extractDyn; rw [heq c h]
  -- Helper lemmas for every non-packet physical process
  have hrawHostLog : ∀ h t, PathSample.rawHostLogRateAt (extractHyper θ) (extractDyn ω₁) h t
      = PathSample.rawHostLogRateAt (extractHyper θ) (extractDyn ω₂) h t := fun h t => by
    unfold PathSample.rawHostLogRateAt
    simp only [hsame_c (.hostLogRateG h) id, hsame_c (.hostWanderGP h _) id]
  have hhostLog : ∀ h t, PathSample.hostLogRateAt (extractHyper θ) (extractDyn ω₁) h t
      = PathSample.hostLogRateAt (extractHyper θ) (extractDyn ω₂) h t := fun h t => by
    unfold PathSample.hostLogRateAt; rw [hrawHostLog]
  have hhostRead : ∀ h t, PathSample.hostReading (extractHyper θ) (extractDyn ω₁) h t
      = PathSample.hostReading (extractHyper θ) (extractDyn ω₂) h t := fun h t => by
    unfold PathSample.hostReading
    rw [hsame_c (.hostOffsetG h) id]
    congr 1; exact congrArg (fun f => clockAdvance f t) (funext (hhostLog h))
  have hdevLog : ∀ x t, PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₁) dep x t
      = PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₂) dep x t := fun x t => by
    unfold PathSample.devLogRateAt PathSample.ownDevLogRateAt
    simp only [hrawHostLog, hsame_c (.devLogRateG x) id, hsame_c (.devWanderGP x _) id]
  have hdevTime : ∀ x t0 u, PathSample.devTimeOf (extractHyper θ) (extractDyn ω₁) dep x t0 u
      = PathSample.devTimeOf (extractHyper θ) (extractDyn ω₂) dep x t0 u := fun x t0 u => by
    unfold PathSample.devTimeOf
    have hf : PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₁) dep x
        = PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₂) dep x := funext (hdevLog x)
    rw [hf]
  have hcap : ∀ n, PathSample.captureAt (extractHyper θ) (extractDyn ω₁) dep n
      = PathSample.captureAt (extractHyper θ) (extractDyn ω₂) dep n := fun n => hdevTime none 0 _
  have hout : ∀ r k, PathSample.outAt (extractHyper θ) (extractDyn ω₁) dep r k
      = PathSample.outAt (extractHyper θ) (extractDyn ω₂) dep r k := fun r k => by
    unfold PathSample.outAt PathSample.devStartTime
    rw [hsame_c (.devStartG (dep.device r)) id]; exact hdevTime _ _ _
  have hreq : ∀ r b, PathSample.requestAt (extractHyper θ) (extractDyn ω₁) dep r b
      = PathSample.requestAt (extractHyper θ) (extractDyn ω₂) dep r b := fun r b => by
    unfold PathSample.requestAt PathSample.devStartTime
    rw [hsame_c (.devStartG (dep.device r)) id]; exact hdevTime _ _ _
  have hcb : ∀ x b t, PathSample.devCbJitter (extractHyper θ) (extractDyn ω₁) dep x b t
      = PathSample.devCbJitter (extractHyper θ) (extractDyn ω₂) dep x b t := fun x b t => by
    unfold PathSample.devCbJitter; rw [hsame_c (.devCbExp x b) id]
  have hhp : ∀ h, PathSample.hostPaused (extractHyper θ) (extractDyn ω₁) h
      = PathSample.hostPaused (extractHyper θ) (extractDyn ω₂) h := fun h => by
    funext t; unfold PathSample.hostPaused
    simp only [hsame_c (.hostPauseCells h _ _) id]
  have hcpre : ∀ b, PathSample.capturePrePause (extractHyper θ) (extractDyn ω₁) dep b
      = PathSample.capturePrePause (extractHyper θ) (extractDyn ω₂) dep b := fun b => by
    unfold PathSample.capturePrePause
    have hf : (fun b' => PathSample.captureAt (extractHyper θ) (extractDyn ω₁) dep
          ((b' + 1) * dep.devBlockSize none - 1)
          + PathSample.devCbJitter (extractHyper θ) (extractDyn ω₁) dep none b'
              (PathSample.captureAt (extractHyper θ) (extractDyn ω₁) dep
                ((b' + 1) * dep.devBlockSize none - 1)))
        = (fun b' => PathSample.captureAt (extractHyper θ) (extractDyn ω₂) dep
          ((b' + 1) * dep.devBlockSize none - 1)
          + PathSample.devCbJitter (extractHyper θ) (extractDyn ω₂) dep none b'
              (PathSample.captureAt (extractHyper θ) (extractDyn ω₂) dep
                ((b' + 1) * dep.devBlockSize none - 1))) :=
      funext fun b' => by rw [hcap, hcb]
    rw [hf]
  have hspre : ∀ r b, PathSample.speakerPrePause (extractHyper θ) (extractDyn ω₁) dep r b
      = PathSample.speakerPrePause (extractHyper θ) (extractDyn ω₂) dep r b := fun r b => by
    unfold PathSample.speakerPrePause
    have hf : (fun b' => PathSample.requestAt (extractHyper θ) (extractDyn ω₁) dep r b'
          + PathSample.devCbJitter (extractHyper θ) (extractDyn ω₁) dep (some (dep.device r)) b'
              (PathSample.requestAt (extractHyper θ) (extractDyn ω₁) dep r b'))
        = (fun b' => PathSample.requestAt (extractHyper θ) (extractDyn ω₂) dep r b'
          + PathSample.devCbJitter (extractHyper θ) (extractDyn ω₂) dep (some (dep.device r)) b'
              (PathSample.requestAt (extractHyper θ) (extractDyn ω₂) dep r b')) :=
      funext fun b' => by rw [hreq, hcb]
    rw [hf]
  have hdevRep : ∀ x b t0 q, PathSample.devTotalReportErr (extractHyper θ) (extractDyn ω₁) dep x b t0 q
      = PathSample.devTotalReportErr (extractHyper θ) (extractDyn ω₂) dep x b t0 q := fun x b t0 q => by
    have hdb : PathSample.devBiasEp (extractHyper θ) (extractDyn ω₁) dep x
        = PathSample.devBiasEp (extractHyper θ) (extractDyn ω₂) dep x := by
      funext t; unfold PathSample.devBiasEp; simp only [hsame_c (.devBiasCells x _ _) id]
    unfold PathSample.devTotalReportErr PathSample.devReportGpErr PathSample.devQuantErr PathSample.devBiasStep
    simp only [hhp, hdb, hsame_c (.devReportGP x) id, hsame_c (.devQuantU x _) id,
      hsame_c (.devOutU x b) id, hsame_c (.devOutJumpG x b) id]
  have hclk : w₁.clock = w₂.clock := by
    funext h; change Clock.mk (PathSample.hostReading _ _ h) _ _ = Clock.mk (PathSample.hostReading _ _ h) _ _
    congr 1; exact funext (hhostRead h)
  have hsrc : w₁.source = w₂.source := by
    change CaptureDevice.mk _ _ _ _ _ _ _ _ _ _ = CaptureDevice.mk _ _ _ _ _ _ _ _ _ _
    congr 1
    · exact funext hcap
    · exact funext fun b => by simp only [hhp, hcpre]
    · exact funext fun b => by simp only [hcap, hcpre, hhostRead, hdevRep]
    · exact funext fun b => by simp only [hhp, hcpre, hcap]
  have hspk : w₁.speaker = w₂.speaker := by
    funext r
    change PlaybackDevice.mk _ _ _ _ _ _ _ _ = PlaybackDevice.mk _ _ _ _ _ _ _ _
    congr 1
    · exact funext (hout r)
    · exact funext fun b => by simp only [hhp, hspre]
    · exact funext fun b => by simp only [hout r, hspre r, hhostRead, hdevRep]
  have htgt : w₁.target = w₂.target := by
    funext n
    change PathSample.targetLatencyAt (extractHyper θ) (PathSample.captureAt (extractHyper θ) (extractDyn ω₁) dep n)
      = PathSample.targetLatencyAt (extractHyper θ) (PathSample.captureAt (extractHyper θ) (extractDyn ω₂) dep n)
    rw [hcap]
  refine ⟨hclk, hsrc, hspk, htgt, fun i' j' s q n hpm hpd hpj hpme => ?_⟩
  have hlv : PathSample.leaves (extractHyper θ) (extractDyn ω₁) i' s
      = PathSample.leaves (extractHyper θ) (extractDyn ω₂) i' s := by
    unfold PathSample.leaves; rw [hhp]
  have hlp : PathSample.linkPaused (extractHyper θ) (extractDyn ω₁) i' j'
      = PathSample.linkPaused (extractHyper θ) (extractDyn ω₂) i' j' := by
    funext t; unfold PathSample.linkPaused; simp only [hsame_c (.linkPauseCells i' j' _ _) id]
  have hrel : PathSample.released (extractHyper θ) (extractDyn ω₁) i' j' s
      = PathSample.released (extractHyper θ) (extractDyn ω₂) i' j' s := by
    unfold PathSample.released; rw [hlv, hlp]
  have hsp : ∀ a b, PathSample.baseSplit (extractHyper θ) (extractDyn ω₁) a b
      = PathSample.baseSplit (extractHyper θ) (extractDyn ω₂) a b := fun a b => by
    unfold PathSample.baseSplit; simp only [hsame_c (.pairSplitG _) id]
  have hct : PathSample.channelTime (extractHyper θ) (extractDyn ω₁) dep i' s
      = PathSample.channelTime (extractHyper θ) (extractDyn ω₂) dep i' s := by
    unfold PathSample.channelTime; rw [hlv, hsp]
  have hms : PathSample.mediumStorm (extractHyper θ) (extractDyn ω₁) i'
      = PathSample.mediumStorm (extractHyper θ) (extractDyn ω₂) i' := by
    funext t; unfold PathSample.mediumStorm; simp only [hsame_c (.hostStormCells i' _ _) id]
  have hcs : PathSample.channelStorm (extractHyper θ) (extractDyn ω₁)
      = PathSample.channelStorm (extractHyper θ) (extractDyn ω₂) := by
    funext t; unfold PathSample.channelStorm; simp only [hsame_c (.chStormCells _ _) id]
  have hout_p : PathSample.outage (extractHyper θ) (extractDyn ω₁) i' j'
      = PathSample.outage (extractHyper θ) (extractDyn ω₂) i' j' := by
    funext t; unfold PathSample.outage; simp only [hsame_c (.outageCells i' j' _ _) id]
  have hsl_p : PathSample.stormLoss (extractHyper θ) (extractDyn ω₁) i' j'
      = PathSample.stormLoss (extractHyper θ) (extractDyn ω₂) i' j' := by
    funext t; unfold PathSample.stormLoss; simp only [hsame_c (.stormLossCells i' j' _ _) id]
  have hmh : PathSample.macHolPaused (extractHyper θ) (extractDyn ω₁) i' j'
      = PathSample.macHolPaused (extractHyper θ) (extractDyn ω₂) i' j' := by
    funext t; unfold PathSample.macHolPaused; simp only [hsame_c (.macHolCells i' j' _ _) id]
  have hbw : ∀ t, PathSample.beaconWait (extractHyper θ) (extractDyn ω₁) i' j' t
      = PathSample.beaconWait (extractHyper θ) (extractDyn ω₂) i' j' t := fun t => by
    unfold PathSample.beaconWait; rw [hsame_c (.linkBeaconPhaseU i' j') id]
  have htxN : PathSample.txNicBase (extractHyper θ) (extractDyn ω₁) i'
      = PathSample.txNicBase (extractHyper θ) (extractDyn ω₂) i' := by
    unfold PathSample.txNicBase; rw [hsame_c (.hostNicSplitG i') id]
  have hrxN : PathSample.rxNicBase (extractHyper θ) (extractDyn ω₁) j'
      = PathSample.rxNicBase (extractHyper θ) (extractDyn ω₂) j' := by
    unfold PathSample.rxNicBase; rw [hsame_c (.hostNicSplitG j') id]
  have htxJ : ∀ t, PathSample.txJitter (extractHyper θ) (extractDyn ω₁) i' t
      = PathSample.txJitter (extractHyper θ) (extractDyn ω₂) i' t := fun t => by
    unfold PathSample.txJitter
    rw [hsame_c (.txJitCount i') id]
    simp only [hsame_c (.txJitExp i' _) id]
  have hrxJ : ∀ t, PathSample.rxJitter (extractHyper θ) (extractDyn ω₁) j' t
      = PathSample.rxJitter (extractHyper θ) (extractDyn ω₂) j' t := fun t => by
    unfold PathSample.rxJitter
    rw [hsame_c (.rxJitCount j') id]
    simp only [hsame_c (.rxJitExp j' _) id]
  have hownJ : ∀ t, PathSample.ownJitter (extractHyper θ) (extractDyn ω₁) i' j' t
      = PathSample.ownJitter (extractHyper θ) (extractDyn ω₂) i' j' t := fun t => by
    unfold PathSample.ownJitter
    rw [hsame_c (.ownJitCount i' j') id]
    simp only [hsame_c (.ownJitExp i' j' _) id]
  have hdynB : ∀ r t, PathSample.dynBaseDelay (extractHyper θ) (extractDyn ω₁) i' j' r t
      = PathSample.dynBaseDelay (extractHyper θ) (extractDyn ω₂) i' j' r t := fun r t => by
    unfold PathSample.dynBaseDelay
    rw [hsame_c (.routeJumpCount i' j') id]
    simp only [hsame_c (.routeJumpExp i' j' _) id]
  have hpj_eq : ∀ t, PathSample.pktJitter (extractHyper θ) (extractDyn ω₁) i' j' t q
      = PathSample.pktJitter (extractHyper θ) (extractDyn ω₂) i' j' t n := fun t => by
    unfold PathSample.pktJitter; rw [hpj]
  have hmr_eq : ∀ rel ct sb chb,
      PathSample.macRetryDelay (extractHyper θ) (extractDyn ω₁) i' j' rel ct sb chb q
      = PathSample.macRetryDelay (extractHyper θ) (extractDyn ω₂) i' j' rel ct sb chb n := fun _ _ _ _ => by
    unfold PathSample.macRetryDelay; rw [hpm, hpme]
  have harr : PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω₁) dep i' j' s q
      = PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω₂) dep i' j' s n := by
    unfold PathSample.arrivesAtRx
    simp only [hlv, hrel, hmh, hbw, hct, hms, hcs, htxN, htxJ, hsp, hdynB, hownJ, hmr_eq, hpj_eq]
  have hreach : PathSample.reaches (extractHyper θ) (extractDyn ω₁) dep i' j' s q
      = PathSample.reaches (extractHyper θ) (extractDyn ω₂) dep i' j' s n := by
    unfold PathSample.reaches; rw [harr, hrxN, hrxJ]
  have hobs : PathSample.observed (extractHyper θ) (extractDyn ω₁) dep i' j' s q
      = PathSample.observed (extractHyper θ) (extractDyn ω₂) dep i' j' s n := by
    unfold PathSample.observed; rw [hreach, hhp]
  have hlost : PathSample.lost (extractHyper θ) (extractDyn ω₁) dep i' j' s q
      ↔ PathSample.lost (extractHyper θ) (extractDyn ω₂) dep i' j' s n := by
    unfold PathSample.lost; simp only [hlv, hrel, hct, hms, hcs, hout_p, hsl_p, hpm, hpd]
  refine ⟨?_, hreach⟩
  change PathSample.delivery _ _ _ _ _ _ _ = PathSample.delivery _ _ _ _ _ _ _
  unfold PathSample.delivery
  by_cases hl : PathSample.lost (extractHyper θ) (extractDyn ω₁) dep i' j' s q
  · rw [ite_eq_left hl, ite_eq_left (hlost.mp hl)]
  · rw [ite_eq_right hl, ite_eq_right (fun h => hl (hlost.mpr h)), hobs]

/-- Helper: agreeing off `isLinkPktCoordGe i j Q` preserves clocks, source, speakers, targets, and
all network deliveries/reaches except possibly `(i, j, q)` with `q ≥ Q`. -/
theorem unifiedWorld_eq_off_pktGe [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (θ : HyperSpace H R)
    (i j : H) (Q : ℕ) {ω₁ ω₂ : DynSpace H R}
    (heq : ∀ c : DynCoord H R, ¬ isLinkPktCoordGe i j Q c → ω₁ c = ω₂ c) :
    let w₁ := unifiedWorld dep (θ, ω₁)
    let w₂ := unifiedWorld dep (θ, ω₂)
    w₁.clock = w₂.clock
    ∧ w₁.source = w₂.source
    ∧ w₁.speaker = w₂.speaker
    ∧ w₁.target = w₂.target
    ∧ ∀ i' j' s q, (i' ≠ i ∨ j' ≠ j ∨ q < Q) →
        w₁.network.deliver i' j' s q = w₂.network.deliver i' j' s q
        ∧ w₁.network.reach i' j' s q = w₂.network.reach i' j' s q := by
  obtain ⟨hclk,hsrc,hspk,htgt,net⟩ := unifiedWorld_match_packet dep θ i j Q heq
  refine ⟨hclk,hsrc,hspk,htgt,fun i' j' s q hcond => ?_⟩
  have hnot_ge : ¬ (i' = i ∧ j' = j ∧ Q ≤ q) := by
    intro ⟨h1, h2, h3⟩
    rcases hcond with h | h | h
    · exact h h1
    · exact h h2
    · omega
  have same (c : DynCoord H R) (hc : ¬ isLinkPktCoordGe i j Q c) :
      extractDyn ω₁ c = extractDyn ω₂ c := by
    unfold extractDyn
    rw [heq c hc]
  exact net i' j' s q q (same _ hnot_ge) (same _ hnot_ge) (same _ hnot_ge) (same _ hnot_ge)

/-- Abstract causal world indifference helper (avoids unfolding `unifiedWorld` during induction). -/
private theorem states_eq_of_world_eq_lt {Msg : Type} (σ : CodedSolution H R Msg)
    (w₁ w₂ : World H R) (la : ℕ+) (i j : H) (Q : ℕ)
    (hsender : w₁.sender = w₂.sender) (hhost : w₁.host = w₂.host)
    (hhi : w₁.hostIndex = w₂.hostIndex)
    (hclk : w₁.clock = w₂.clock) (hsrc : w₁.source = w₂.source)
    (hspk : w₁.speaker = w₂.speaker) (htgt : w₁.target = w₂.target)
    (hnet : ∀ i' j' s q, (i' ≠ i ∨ j' ≠ j ∨ q < Q) →
      w₁.network.deliver i' j' s q = w₂.network.deliver i' j' s q
      ∧ w₁.network.reach i' j' s q = w₂.network.reach i' j' s q) :
    ∀ k : ℕ, (σ.states w₁ la k).sentCount i j ≤ Q → σ.states w₁ la k = σ.states w₂ la k := by
  have hkey_eq : ∀ st : CodedState H R Msg, st.toState.key w₁ = st.toState.key w₂ := fun st => by
    funext d; cases d with
    | handed b => simp [State.key, hsrc]
    | asked r b => simp [State.key, hspk]
    | arrival _ => simp [State.key, hhi]
    | timer _ => simp [State.key]
  have hsc_send_mono : ∀ (w : World H R) (h : H) (t : Time) (held : Finset ℕ)
      (ss : List (H × Msg × CodedSend)) (st : CodedState H R Msg),
      st.sentCount i j ≤ (st.sendAll w h t held ss).sentCount i j := by
    intro w h t held ss
    induction ss with
    | nil => intro _; exact le_rfl
    | cons x rest ih =>
        intro st
        refine le_trans ?_ (ih _)
        unfold CodedState.send; dsimp only
        by_cases h1 : i = h
        · subst h1; rw [Function.update_self]
          by_cases h2 : j = x.1
          · subst h2; simp
          · rw [Function.update_of_ne h2]
        · rw [Function.update_of_ne h1]
  have hsendAll_eq : ∀ (h : H) (t : Time) (held : Finset ℕ)
      (ss : List (H × Msg × CodedSend)) (st : CodedState H R Msg),
      (st.sendAll w₁ h t held ss).sentCount i j ≤ Q →
      st.sendAll w₁ h t held ss = st.sendAll w₂ h t held ss := by
    intro h t held ss
    induction ss with
    | nil => intro _ _; rfl
    | cons x rest ih =>
        intro st hle
        have hstep_le : (st.send w₁ h t x.1 x.2.1 (x.2.2.authorize held)).sentCount i j ≤ Q :=
          (hsc_send_mono w₁ h t held rest _).trans hle
        have h1 : st.send w₁ h t x.1 x.2.1 (x.2.2.authorize held)
            = st.send w₂ h t x.1 x.2.1 (x.2.2.authorize held) := by
          unfold CodedState.send
          have hcond : h ≠ i ∨ x.1 ≠ j ∨ st.sentCount h x.1 < Q := by
            by_cases hi : h = i
            · by_cases hj : x.1 = j
              · subst hi; subst hj; right; right
                have hinc : st.sentCount h x.1 + 1 ≤ Q := by
                  unfold CodedState.send at hstep_le; simp at hstep_le; exact hstep_le
                omega
              · exact Or.inr (Or.inl hj)
            · exact Or.inl hi
          obtain ⟨hd, hr⟩ := hnet h x.1 t (st.sentCount h x.1) hcond
          rw [hd, hr]
        dsimp only [CodedState.sendAll, List.foldl_cons] at hle ⊢
        rw [← h1]
        exact ih _ hle
  have hhandle_eq : ∀ (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend))
      (st : CodedState H R Msg),
      (st.handle σ w₁ la h t obs).sentCount i j ≤ Q →
      st.handle σ w₁ la h t obs = st.handle σ w₂ la h t obs := by
    intro h t obs st hle
    have hobs : st.observe w₁ h t obs = st.observe w₂ h t obs := by
      unfold CodedState.observe; rw [hclk]
    have hle' : ((st.observe w₁ h t obs).sendAll w₁ h t (st.held h ∪ obs.frames)
        (σ h (st.views h ++ [⟨(w₁.clock h).read t, obs⟩])).sends).sentCount i j ≤ Q := hle
    have hsa := hsendAll_eq h t (st.held h ∪ obs.frames)
      (σ h (st.views h ++ [⟨(w₁.clock h).read t, obs⟩])).sends (st.observe w₁ h t obs) hle'
    unfold CodedState.handle; dsimp only
    rw [hclk, hspk]
    have hclk_rd : (w₁.clock h).read = (w₂.clock h).read := by rw [hclk]
    rw [← hclk_rd, ← hobs, hsa]
  have hsc_step_mono : ∀ k,
      (σ.states w₁ la k).sentCount i j ≤ (σ.states w₁ la (k + 1)).sentCount i j := fun k => by
    set st := σ.states w₁ la k
    change st.sentCount i j ≤ (st.step σ w₁ la).sentCount i j
    unfold CodedState.step
    cases he : earliest (st.toState.key w₁) st.toState.due with
    | none => exact le_rfl
    | some ev =>
        cases ev with
        | handed _ => exact hsc_send_mono w₁ _ _ _ _ (st.observe w₁ _ _ _)
        | asked _ _ => exact hsc_send_mono w₁ _ _ _ _ (st.observe w₁ _ _ _)
        | arrival idx =>
            dsimp only
            cases st.inFlight[idx]? with
            | none => exact le_rfl
            | some m0 =>
                exact hsc_send_mono w₁ _ _ _ _
                  ({ st with inFlight := st.inFlight.eraseIdx idx }.observe w₁ _ _ _)
        | timer idx =>
            dsimp only
            cases st.timers[idx]? with
            | none => exact le_rfl
            | some tm0 =>
                exact hsc_send_mono w₁ _ _ _ _
                  ({ st with timers := st.timers.eraseIdx idx }.observe w₁ _ _ _)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hle
      have hprev : σ.states w₁ la k = σ.states w₂ la k := ih ((hsc_step_mono k).trans hle)
      change (σ.states w₁ la k).step σ w₁ la = (σ.states w₂ la k).step σ w₂ la
      rw [← hprev]
      set st := σ.states w₁ la k
      change (st.step σ w₁ la).sentCount i j ≤ Q at hle
      unfold CodedState.step at hle ⊢
      rw [hkey_eq st] at hle ⊢
      cases he : earliest (st.toState.key w₂) st.toState.due with
      | none => rfl
      | some ev =>
          rw [he] at hle
          cases ev with
          | handed b =>
              dsimp only at hle ⊢
              rw [hsrc, htgt, hsender] at hle ⊢
              rw [hhandle_eq _ _ _ st hle]
          | asked r b =>
              dsimp only at hle ⊢
              rw [hspk, hhost] at hle ⊢
              rw [hhandle_eq _ _ _ st hle]
          | arrival idx =>
              dsimp only at hle ⊢
              cases hget : st.inFlight[idx]? with
              | none => rfl
              | some m0 =>
                  rw [hget] at hle; dsimp only at hle ⊢
                  rw [hclk] at hle ⊢
                  exact hhandle_eq _ _ _ { st with inFlight := st.inFlight.eraseIdx idx } hle
          | timer idx =>
              dsimp only at hle ⊢
              cases hget : st.timers[idx]? with
              | none => rfl
              | some tm0 =>
                  rw [hget] at hle; dsimp only at hle ⊢
                  exact hhandle_eq _ _ _ { st with timers := st.timers.eraseIdx idx } hle

/-- **Causal packet stopping-time indifference (`states_eq_of_pktCoords_eq_lt`):**
for ANY fixed `θ`, link `(i, j)`, and threshold `Q : ℕ`, if `ω₁` and `ω₂` agree on all `DynCoord`s
except possibly `(.pktMacU, .pktDropU, .pktJitExp, .pktMacExp)` on `(i, j)` at indices `q ≥ Q`,
then for EVERY step `k : ℕ`, `(σ.states w₁ la k).sentCount i j ≤ Q` implies
`σ.states w₁ la k = σ.states w₂ la k`! -/
theorem states_eq_of_pktCoords_eq_lt [population : WorldPrior ℝ] [TimingSupport population] {Msg : Type} (σ : CodedSolution H R Msg)
    (dep : Deployment H R) (la : ℕ+) (θ : HyperSpace H R) (i j : H) (Q : ℕ)
    {ω₁ ω₂ : DynSpace H R}
    (heq : ∀ c : DynCoord H R, ¬ isLinkPktCoordGe i j Q c → ω₁ c = ω₂ c) :
    ∀ k : ℕ,
      (σ.states (unifiedWorld dep (θ, ω₁)) la k).sentCount i j ≤ Q →
      σ.states (unifiedWorld dep (θ, ω₁)) la k = σ.states (unifiedWorld dep (θ, ω₂)) la k := by
  obtain ⟨hclk, hsrc, hspk, htgt, hnet⟩ := unifiedWorld_eq_off_pktGe dep θ i j Q heq
  exact states_eq_of_world_eq_lt σ (unifiedWorld dep (θ, ω₁)) (unifiedWorld dep (θ, ω₂)) la i j Q
    rfl rfl rfl hclk hsrc hspk htgt hnet

/-- Helper: under `Measure.infinitePi (fun _ : ℕ => ν)` on `ℕ → α` crossed with any measure space
`(β, μ₂)`, a measurable event `H` that does NOT depend on coordinate `q` of the first factor is
independent of `{z | z.1 q ∈ B}`! -/
private theorem prod_infinitePi_fst_coord_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) [IsProbabilityMeasure ν] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    (q : ℕ) {H : Set ((ℕ → α) × β)} {B : Set α}
    (hH_m : MeasurableSet H) (hB_m : MeasurableSet B)
    (hH_ind : ∀ x₁ x₂ y, (∀ r ≠ q, x₁ r = x₂ r) → ((x₁, y) ∈ H ↔ (x₂, y) ∈ H)) :
    ((Measure.infinitePi fun _ : ℕ => ν).prod μ₂) (H ∩ {z | z.1 q ∈ B})
      = ((Measure.infinitePi fun _ : ℕ => ν).prod μ₂) H * ν B := by
  let μ₁ := Measure.infinitePi fun _ : ℕ => ν
  let e := splitPiEquiv (fun n : ℕ => n = q) (fun _ : ℕ => α)
  let μ_q := Measure.infinitePi fun _ : {n : ℕ // n = q} => ν
  let μ_r := Measure.infinitePi fun _ : {n : ℕ // n ≠ q} => ν
  have : IsProbabilityMeasure μ₁ := inferInstance
  have : IsProbabilityMeasure μ_q := inferInstance
  have : IsProbabilityMeasure μ_r := inferInstance
  have hmp_e : MeasurePreserving e.symm (μ_q.prod μ_r) μ₁ :=
    (measurePreserving_splitPiEquiv (fun n : ℕ => n = q) (fun _ : ℕ => ν)).symm
  -- Equivalence `φ : α ≃ᵐ ({n // n = q} → α)`
  let φ : α ≃ᵐ ({n : ℕ // n = q} → α) :=
    { toFun := fun a _ => a
      invFun := fun f => f ⟨q, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun ⟨n, hn⟩ => by subst hn; rfl
      measurable_toFun := measurable_pi_iff.mpr fun _ => measurable_id
      measurable_invFun := measurable_pi_apply (⟨q, rfl⟩ : {n : ℕ // n = q}) }
  have hmp_φ : MeasurePreserving φ ν μ_q := by
    refine ⟨φ.measurable, ?_⟩
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply φ.measurable (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    by_cases hmem : (⟨q, rfl⟩ : {n : ℕ // n = q}) ∈ s
    · have hs_eq : s = {⟨q, rfl⟩} := by
        ext ⟨n, hn⟩; subst hn; simp [hmem]
      subst hs_eq
      simp only [Finset.prod_singleton, Finset.coe_singleton, Set.singleton_pi]
      rfl
    · have hs_eq : s = ∅ := by
        ext ⟨n, hn⟩; subst hn; simp [hmem]
      subst hs_eq; simp [φ]
  -- Combine into `Ψ : α × (({n // n ≠ q} → α) × β) ≃ᵐ (ℕ → α) × β`
  let Ψ : α × (({n : ℕ // n ≠ q} → α) × β) ≃ᵐ (ℕ → α) × β :=
    (MeasurableEquiv.prodAssoc.symm.trans
      ((φ.prodCongr (MeasurableEquiv.refl _)).prodCongr (MeasurableEquiv.refl _))).trans
        (e.symm.prodCongr (MeasurableEquiv.refl _))
  have hΨ : ∀ a r b, Ψ (a, r, b) = (e.symm (φ a, r), b) := fun _ _ _ => rfl
  have hmp_Ψ : MeasurePreserving Ψ (ν.prod (μ_r.prod μ₂)) (μ₁.prod μ₂) := by
    have h1 := MeasureTheory.measurePreserving_prodAssoc (μa := ν) (μb := μ_r) (μc := μ₂)
    have h2 := (hmp_φ.prod (MeasurePreserving.id μ_r)).prod (MeasurePreserving.id μ₂)
    have h3 := hmp_e.prod (MeasurePreserving.id μ₂)
    exact (h3.comp h2).comp h1.symm
  -- Under `Ψ`, `Ψ ⁻¹' H = univ ×ˢ H_r` and `Ψ ⁻¹' {z.1 q ∈ B} = B ×ˢ univ`!
  have hne_α : Nonempty α := Measure.nonempty_of_neZero ν
  obtain ⟨a0⟩ := hne_α
  let H_r : Set (({n : ℕ // n ≠ q} → α) × β) := {rb | Ψ (a0, rb) ∈ H}
  have hHr_m : MeasurableSet H_r :=
    (Ψ.measurable.comp (measurable_const.prodMk measurable_id)) hH_m
  have hpre_H : Ψ ⁻¹' H = Set.univ ×ˢ H_r := by
    ext ⟨a, r, b⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, H_r, Set.mem_ofPred_eq, hΨ]
    refine hH_ind _ _ b fun n hn => ?_
    simp [e, splitPiEquiv, hn]
  have hpre_B : Ψ ⁻¹' {z : (ℕ → α) × β | z.1 q ∈ B} = B ×ˢ Set.univ := by
    ext ⟨a, r, b⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, hΨ]
    simp [e, splitPiEquiv, φ]
  have hpre_inter : Ψ ⁻¹' (H ∩ {z | z.1 q ∈ B}) = B ×ˢ H_r := by
    rw [Set.preimage_inter, hpre_H, hpre_B, Set.prod_inter_prod, Set.univ_inter, Set.inter_univ]
  change (μ₁.prod μ₂) (H ∩ {z | z.1 q ∈ B}) = (μ₁.prod μ₂) H * ν B
  have hB_set : MeasurableSet {z : (ℕ → α) × β | z.1 q ∈ B} :=
    ((measurable_pi_apply q).comp measurable_fst) hB_m
  rw [← hmp_Ψ.measure_preimage (hH_m.inter hB_set).nullMeasurableSet,
    ← hmp_Ψ.measure_preimage hH_m.nullMeasurableSet, hpre_inter, hpre_H,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, mul_comm]

/-- Symmetric helper for coordinate `q` of the SECOND factor in `μ₁.prod (Measure.infinitePi ...)`. -/
private theorem prod_infinitePi_snd_coord_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure β) [IsProbabilityMeasure μ₁] (ν : Measure α) [IsProbabilityMeasure ν]
    (q : ℕ) {H : Set (β × (ℕ → α))} {B : Set α}
    (hH_m : MeasurableSet H) (hB_m : MeasurableSet B)
    (hH_ind : ∀ y x₁ x₂, (∀ r ≠ q, x₁ r = x₂ r) → ((y, x₁) ∈ H ↔ (y, x₂) ∈ H)) :
    (μ₁.prod (Measure.infinitePi fun _ : ℕ => ν)) (H ∩ {z | z.2 q ∈ B})
      = (μ₁.prod (Measure.infinitePi fun _ : ℕ => ν)) H * ν B := by
  let μ₂ := Measure.infinitePi fun _ : ℕ => ν
  have : IsProbabilityMeasure μ₂ := inferInstance
  have hswap := Measure.measurePreserving_swap (μ := μ₁) (ν := μ₂)
  let H' : Set ((ℕ → α) × β) := Prod.swap ⁻¹' H
  have hH'_m : MeasurableSet H' := measurable_swap hH_m
  have hH'_ind : ∀ x₁ x₂ y, (∀ r ≠ q, x₁ r = x₂ r) → ((x₁, y) ∈ H' ↔ (x₂, y) ∈ H') :=
    fun x₁ x₂ y h => hH_ind y x₁ x₂ h
  have h1 := prod_infinitePi_fst_coord_indep ν μ₁ q hH'_m hB_m hH'_ind
  have hpre1 : Prod.swap ⁻¹' (H' ∩ {z | z.1 q ∈ B}) = H ∩ {z | z.2 q ∈ B} := by
    ext ⟨y, x⟩; simp [H']
  have hpre2 : Prod.swap ⁻¹' H' = H := by ext ⟨y, x⟩; simp [H']
  have hB_set : MeasurableSet {z : (ℕ → α) × β | z.1 q ∈ B} :=
    ((measurable_pi_apply q).comp measurable_fst) hB_m
  change (μ₁.prod μ₂) (H ∩ {z | z.2 q ∈ B}) = (μ₁.prod μ₂) H * ν B
  rw [← hpre1, ← hpre2, hswap.measure_preimage (hH'_m.inter hB_set).nullMeasurableSet,
    hswap.measure_preimage hH'_m.nullMeasurableSet]
  exact h1

/-- **Exact 2-step optional-stopping product bound (`pair_stopping_all_fail_prob_le`):**
on `(ℕ → α) × (ℕ → α)` with product i.i.d. law `μ_f.prod μ_b` (`μ_f = μ_b = Measure.infinitePi ν`),
for ANY measurable predictable stopping-index pairs `(τ_f m, τ_b m)` and measurable good sets
`G_f, G_b : Set α`:
the event that every slot `m < K` either fails at `τ_f m` (`z.1 q_f ∉ G_f`) OR passes `τ_f m` and
fails at `τ_b m` (`z.2 q_b ∉ G_b`) has probability `≤ (1 - ν G_f * ν G_b) ^ K`! -/
theorem pair_stopping_all_fail_prob_le {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (τ_f τ_b : ℕ → (ℕ → α) × (ℕ → α) → Option ℕ)
    (hτf_m : ∀ m q, MeasurableSet {z | τ_f m z = some q})
    (hτb_m : ∀ m q, MeasurableSet {z | τ_b m z = some q})
    {G_f G_b : Set α} (hGf_m : MeasurableSet G_f) (hGb_m : MeasurableSet G_b)
    (SlotBadOrNone : ℕ → (ℕ → α) × (ℕ → α) → Prop := fun m z =>
      (∃ q_f, τ_f m z = some q_f ∧ z.1 q_f ∉ G_f)
      ∨ ((∃ q_f, τ_f m z = some q_f ∧ z.1 q_f ∈ G_f) ∧ (∃ q_b, τ_b m z = some q_b ∧ z.2 q_b ∉ G_b)))
    (hdef : SlotBadOrNone = fun m z =>
      (∃ q_f, τ_f m z = some q_f ∧ z.1 q_f ∉ G_f)
      ∨ ((∃ q_f, τ_f m z = some q_f ∧ z.1 q_f ∈ G_f) ∧ (∃ q_b, τ_b m z = some q_b ∧ z.2 q_b ∉ G_b)))
    (hpred_f : ∀ m q x₁ x₂ y, (∀ r < q, x₁ r = x₂ r) →
      (τ_f m (x₁, y) = some q ↔ τ_f m (x₂, y) = some q)
      ∧ (τ_f m (x₁, y) = some q →
          ((∀ j < m, SlotBadOrNone j (x₁, y)) ↔ (∀ j < m, SlotBadOrNone j (x₂, y)))))
    (hpred_b : ∀ m q x y₁ y₂, (∀ r < q, y₁ r = y₂ r) →
      (τ_b m (x, y₁) = some q ↔ τ_b m (x, y₂) = some q)
      ∧ (τ_b m (x, y₁) = some q →
          (((∀ j < m, SlotBadOrNone j (x, y₁)) ∧ ∃ q_f, τ_f m (x, y₁) = some q_f ∧ x q_f ∈ G_f)
            ↔ ((∀ j < m, SlotBadOrNone j (x, y₂)) ∧ ∃ q_f, τ_f m (x, y₂) = some q_f ∧ x q_f ∈ G_f)))) :
    let P := (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ => ν)
    ∀ K : ℕ, P {z | ∀ m < K, SlotBadOrNone m z} ≤ (1 - ν G_f * ν G_b) ^ K := by
  intro P
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => ν) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  have hgood_f_m : ∀ m, MeasurableSet {z : (ℕ → α) × (ℕ → α) | ∃ q_f, τ_f m z = some q_f ∧ z.1 q_f ∈ G_f} :=
    fun m => by
      have : {z : (ℕ → α) × (ℕ → α) | ∃ q_f, τ_f m z = some q_f ∧ z.1 q_f ∈ G_f}
          = ⋃ q_f : ℕ, ({z | τ_f m z = some q_f} ∩ {z | z.1 q_f ∈ G_f}) := by ext z; simp
      rw [this]
      exact MeasurableSet.iUnion fun q => (hτf_m m q).inter ((measurable_pi_apply q).comp measurable_fst hGf_m)
  have hbad_f_m : ∀ m, MeasurableSet {z : (ℕ → α) × (ℕ → α) | ∃ q_f, τ_f m z = some q_f ∧ z.1 q_f ∉ G_f} :=
    fun m => by
      have : {z : (ℕ → α) × (ℕ → α) | ∃ q_f, τ_f m z = some q_f ∧ z.1 q_f ∉ G_f}
          = ⋃ q_f : ℕ, ({z | τ_f m z = some q_f} ∩ {z | z.1 q_f ∈ G_fᶜ}) := by ext z; simp
      rw [this]
      exact MeasurableSet.iUnion fun q => (hτf_m m q).inter ((measurable_pi_apply q).comp measurable_fst hGf_m.compl)
  have hbad_b_m : ∀ m, MeasurableSet {z : (ℕ → α) × (ℕ → α) | ∃ q_b, τ_b m z = some q_b ∧ z.2 q_b ∉ G_b} :=
    fun m => by
      have : {z : (ℕ → α) × (ℕ → α) | ∃ q_b, τ_b m z = some q_b ∧ z.2 q_b ∉ G_b}
          = ⋃ q_b : ℕ, ({z | τ_b m z = some q_b} ∩ {z | z.2 q_b ∈ G_bᶜ}) := by ext z; simp
      rw [this]
      exact MeasurableSet.iUnion fun q => (hτb_m m q).inter ((measurable_pi_apply q).comp measurable_snd hGb_m.compl)
  have hslot_m : ∀ m, MeasurableSet {z | SlotBadOrNone m z} := fun m => by
    rw [hdef]; exact (hbad_f_m m).union ((hgood_f_m m).inter (hbad_b_m m))
  have hAK_m : ∀ K, MeasurableSet {z | ∀ m < K, SlotBadOrNone m z} := fun K => by
    have : {z | ∀ m < K, SlotBadOrNone m z} = ⋂ m ∈ Finset.range K, {z | SlotBadOrNone m z} := by
      ext z; simp
    rw [this]
    exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range K)) fun m _ => hslot_m m
  have hprob_id : ν G_fᶜ + ν G_f * ν G_bᶜ = 1 - ν G_f * ν G_b := by
    have h1 : ν G_fᶜ = 1 - ν G_f := by rw [measure_compl hGf_m (measure_ne_top _ _), measure_univ]
    have h2 : ν G_bᶜ = 1 - ν G_b := by rw [measure_compl hGb_m (measure_ne_top _ _), measure_univ]
    have hgf1 : ν G_f ≤ 1 := prob_le_one
    have hgb1 : ν G_b ≤ 1 := prob_le_one
    rw [h1, h2]
    have hne_f : ν G_f ≠ ⊤ := measure_ne_top _ _
    have hne_b : ν G_b ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.mul_sub (fun _ _ => hne_f), mul_one]
    have hle1 : ν G_f * ν G_b ≤ ν G_f := mul_le_of_le_one_right' hgb1
    have hadd : (1 - ν G_f) + (ν G_f - ν G_f * ν G_b) + ν G_f * ν G_b = 1 := by
      rw [add_assoc, tsub_add_cancel_of_le hle1, tsub_add_cancel_of_le hgf1]
    exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top hne_f hne_b) hadd
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
      set A_K : Set ((ℕ → α) × (ℕ → α)) := {z | ∀ m < K, SlotBadOrNone m z}
      have hAK_split : {z | ∀ m < K + 1, SlotBadOrNone m z}
          = (⋃ q_f : ℕ, ((A_K ∩ {z | τ_f K z = some q_f}) ∩ {z | z.1 q_f ∈ G_fᶜ}))
            ∪ (⋃ q_b : ℕ, (((A_K ∩ {z | ∃ q_f, τ_f K z = some q_f ∧ z.1 q_f ∈ G_f})
                ∩ {z | τ_b K z = some q_b}) ∩ {z | z.2 q_b ∈ G_bᶜ})) := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_compl_iff, A_K]
        constructor
        · intro h
          have hprev : ∀ m < K, SlotBadOrNone m z := fun m hm => h m (Nat.lt_succ_of_lt hm)
          have hcur := h K (Nat.lt_succ_self K)
          rw [hdef] at hcur
          rcases hcur with ⟨qf, hqf, hbad⟩ | ⟨hgood, ⟨qb, hqb, hbad⟩⟩
          · exact Or.inl ⟨qf, ⟨hprev, hqf⟩, hbad⟩
          · exact Or.inr ⟨qb, ⟨⟨hprev, hgood⟩, hqb⟩, hbad⟩
        · rintro (⟨qf, ⟨hprev, hqf⟩, hbad⟩ | ⟨qb, ⟨⟨hprev, hgood⟩, hqb⟩, hbad⟩) m hm
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
            · exact hprev m hlt
            · rw [hdef]; exact Or.inl ⟨qf, hqf, hbad⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
            · exact hprev m hlt
            · rw [hdef]; exact Or.inr ⟨hgood, qb, hqb, hbad⟩
      let H_f : ℕ → Set ((ℕ → α) × (ℕ → α)) := fun q => A_K ∩ {z | τ_f K z = some q}
      let J_b : ℕ → Set ((ℕ → α) × (ℕ → α)) := fun q =>
        (A_K ∩ {z | ∃ q_f, τ_f K z = some q_f ∧ z.1 q_f ∈ G_f}) ∩ {z | τ_b K z = some q}
      have hHf_disj : Pairwise fun q₁ q₂ => Disjoint (H_f q₁) (H_f q₂) := fun q₁ q₂ hne =>
        Set.disjoint_left.mpr fun z h1 h2 => by
          have h12 : τ_f K z = some q₁ := h1.2
          have h22 : τ_f K z = some q₂ := h2.2
          exact hne (Option.some.inj (h12.symm.trans h22))
      have hJb_disj : Pairwise fun q₁ q₂ => Disjoint (J_b q₁) (J_b q₂) := fun q₁ q₂ hne =>
        Set.disjoint_left.mpr fun z h1 h2 => by
          have h12 : τ_b K z = some q₁ := h1.2
          have h22 : τ_b K z = some q₂ := h2.2
          exact hne (Option.some.inj (h12.symm.trans h22))
      have hHf_m : ∀ q, MeasurableSet (H_f q) := fun q => (hAK_m K).inter (hτf_m K q)
      have hJb_m : ∀ q, MeasurableSet (J_b q) := fun q =>
        ((hAK_m K).inter (hgood_f_m K)).inter (hτb_m K q)
      have hHf_ind : ∀ q x₁ x₂ y, (∀ r ≠ q, x₁ r = x₂ r) → ((x₁, y) ∈ H_f q ↔ (x₂, y) ∈ H_f q) := by
        intro q x₁ x₂ y hne
        have hlt : ∀ r < q, x₁ r = x₂ r := fun r hr => hne r (ne_of_lt hr)
        obtain ⟨ht, ha⟩ := hpred_f K q x₁ x₂ y hlt
        constructor
        · intro ⟨h1, h2⟩; exact ⟨(ha h2).mp h1, ht.mp h2⟩
        · intro ⟨h1, h2⟩; exact ⟨(ha (ht.mpr h2)).mpr h1, ht.mpr h2⟩
      have hJb_ind : ∀ q x y₁ y₂, (∀ r ≠ q, y₁ r = y₂ r) → ((x, y₁) ∈ J_b q ↔ (x, y₂) ∈ J_b q) := by
        intro q x y₁ y₂ hne
        have hlt : ∀ r < q, y₁ r = y₂ r := fun r hr => hne r (ne_of_lt hr)
        obtain ⟨ht, ha⟩ := hpred_b K q x y₁ y₂ hlt
        constructor
        · intro ⟨h1, h2⟩; exact ⟨(ha h2).mp h1, ht.mp h2⟩
        · intro ⟨h1, h2⟩; exact ⟨(ha (ht.mpr h2)).mpr h1, ht.mpr h2⟩
      have hGf_c_m : ∀ q, MeasurableSet {z : (ℕ → α) × (ℕ → α) | z.1 q ∈ G_fᶜ} := fun q =>
        ((measurable_pi_apply q).comp measurable_fst) hGf_m.compl
      have hGf_s_m : ∀ q, MeasurableSet {z : (ℕ → α) × (ℕ → α) | z.1 q ∈ G_f} := fun q =>
        ((measurable_pi_apply q).comp measurable_fst) hGf_m
      have hGb_c_m : ∀ q, MeasurableSet {z : (ℕ → α) × (ℕ → α) | z.2 q ∈ G_bᶜ} := fun q =>
        ((measurable_pi_apply q).comp measurable_snd) hGb_m.compl
      -- Piece 1: `∑_q P(H_f q) * ν G_fᶜ`
      have hP1 : P (⋃ q, (H_f q ∩ {z | z.1 q ∈ G_fᶜ})) = (∑' q, P (H_f q)) * ν G_fᶜ := by
        rw [measure_iUnion (fun q₁ q₂ hne => (hHf_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun q => (hHf_m q).inter (hGf_c_m q))]
        rw [← ENNReal.tsum_mul_right]
        congr 1; funext q
        exact prod_infinitePi_fst_coord_indep ν _ q (hHf_m q) hGf_m.compl (hHf_ind q)
      -- Piece 2: `∑_q P(J_b q) * ν G_bᶜ ≤ (∑_q P(H_f q)) * ν G_f * ν G_bᶜ`
      have hJ_le : (∑' q, P (J_b q)) ≤ (∑' q, P (H_f q)) * ν G_f := by
        rw [← measure_iUnion hJb_disj hJb_m]
        have hsub : (⋃ q, J_b q) ⊆ ⋃ q_f, (H_f q_f ∩ {z | z.1 q_f ∈ G_f}) := by
          intro z hz; rw [Set.mem_iUnion] at hz ⊢
          obtain ⟨_, ⟨hA, qf, hqf, hgf⟩, _⟩ := hz
          exact ⟨qf, ⟨hA, hqf⟩, hgf⟩
        calc P (⋃ q, J_b q)
            ≤ P (⋃ q_f, (H_f q_f ∩ {z | z.1 q_f ∈ G_f})) := measure_mono hsub
          _ = ∑' q_f, P (H_f q_f ∩ {z | z.1 q_f ∈ G_f}) :=
                measure_iUnion (fun q₁ q₂ hne => (hHf_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
                  (fun q => (hHf_m q).inter (hGf_s_m q))
          _ = (∑' q_f, P (H_f q_f)) * ν G_f := by
                rw [← ENNReal.tsum_mul_right]; congr 1; funext q
                exact prod_infinitePi_fst_coord_indep ν _ q (hHf_m q) hGf_m (hHf_ind q)
      have hP2 : P (⋃ q, (J_b q ∩ {z | z.2 q ∈ G_bᶜ})) ≤ (∑' q, P (H_f q)) * (ν G_f * ν G_bᶜ) := by
        rw [measure_iUnion (fun q₁ q₂ hne => (hJb_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun q => (hJb_m q).inter (hGb_c_m q))]
        have hsum : (∑' q, P (J_b q ∩ {z | z.2 q ∈ G_bᶜ})) = (∑' q, P (J_b q)) * ν G_bᶜ := by
          rw [← ENNReal.tsum_mul_right]; congr 1; funext q
          exact prod_infinitePi_snd_coord_indep _ ν q (hJb_m q) hGb_m.compl (hJb_ind q)
        rw [hsum, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hJ_le bot_le
      have hH_le_A : (∑' q, P (H_f q)) ≤ P A_K := by
        rw [← measure_iUnion hHf_disj hHf_m]
        exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)
      calc P {z | ∀ m < K + 1, SlotBadOrNone m z}
          ≤ P (⋃ q, (H_f q ∩ {z | z.1 q ∈ G_fᶜ})) + P (⋃ q, (J_b q ∩ {z | z.2 q ∈ G_bᶜ})) := by
              rw [hAK_split]; exact measure_union_le _ _
        _ ≤ (∑' q, P (H_f q)) * ν G_fᶜ + (∑' q, P (H_f q)) * (ν G_f * ν G_bᶜ) :=
              add_le_add (le_of_eq hP1) hP2
        _ = (∑' q, P (H_f q)) * (ν G_fᶜ + ν G_f * ν G_bᶜ) := (mul_add _ _ _).symm
        _ = (∑' q, P (H_f q)) * (1 - ν G_f * ν G_b) := by rw [hprob_id]
        _ ≤ P A_K * (1 - ν G_f * ν G_b) := mul_le_mul_of_nonneg_right hH_le_A bot_le
        _ ≤ (1 - ν G_f * ν G_b) ^ K * (1 - ν G_f * ν G_b) :=
              mul_le_mul_of_nonneg_right ih bot_le
        _ = (1 - ν G_f * ν G_b) ^ (K + 1) := by rw [pow_succ]

/-- One per-packet 4-tuple `(pktMacU, pktDropU, pktJitExp, pktMacExp)` and its exact product law. -/
abbrev PktSample := ℝ × ℝ × ℝ × ℝ

def pktSampleLaw : Measure PktSample :=
  unitUniform.prod (unitUniform.prod (unitExp.prod unitExp))

instance isProbabilityMeasure_pktSampleLaw : IsProbabilityMeasure pktSampleLaw := by
  unfold pktSampleLaw; infer_instance

/-- Predicate picking all per-packet coordinates of a single directed link `(i, j)`. -/
def isLinkPktCoord (i j : H) : DynCoord H R → Prop
  | .pktMacU i' j' _ | .pktDropU i' j' _ | .pktJitExp i' j' _ | .pktMacExp i' j' _ =>
      i' = i ∧ j' = j
  | _ => False

instance instDecidablePredIsLinkPktCoord (i j : H) :
    DecidablePred (isLinkPktCoord (H := H) (R := R) i j) := by
  intro c; cases c <;> simp only [isLinkPktCoord] <;> infer_instance

/-- Predicate picking all per-packet coordinates of the bidirectional pair `{(i, j), (j, i)}`. -/
def isTwoLinkPktCoord (i j : H) (c : DynCoord H R) : Prop :=
  isLinkPktCoord i j c ∨ isLinkPktCoord j i c

instance instDecidablePredIsTwoLinkPktCoord (i j : H) :
    DecidablePred (isTwoLinkPktCoord (H := H) (R := R) i j) := by
  intro c; unfold isTwoLinkPktCoord; infer_instance

/-- Helper: measurable equivalence between `{c : DynCoord H R // isLinkPktCoord i j c} → c.1.Val`
and `ℕ → PktSample`, preserving `Measure.infinitePi`. -/
def linkPktSeqEquiv (i j : H) :
    ((c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c}) → c.1.Val)
      ≃ᵐ (ℕ → PktSample) where
  toFun f q :=
    (f ⟨.pktMacU i j q, rfl, rfl⟩, f ⟨.pktDropU i j q, rfl, rfl⟩,
     f ⟨.pktJitExp i j q, rfl, rfl⟩, f ⟨.pktMacExp i j q, rfl, rfl⟩)
  invFun g c := by
    rcases c with ⟨c0, hc⟩
    cases c0 with
    | pktMacU i' j' q => exact (g q).1
    | pktDropU i' j' q => exact (g q).2.1
    | pktJitExp i' j' q => exact (g q).2.2.1
    | pktMacExp i' j' q => exact (g q).2.2.2
    | _ => exact False.elim hc
  left_inv f := funext fun ⟨c0, hc⟩ => by
    cases c0 with
    | pktMacU i' j' q => obtain ⟨rfl, rfl⟩ := hc; rfl
    | pktDropU i' j' q => obtain ⟨rfl, rfl⟩ := hc; rfl
    | pktJitExp i' j' q => obtain ⟨rfl, rfl⟩ := hc; rfl
    | pktMacExp i' j' q => obtain ⟨rfl, rfl⟩ := hc; rfl
    | _ => exact False.elim hc
  right_inv g := funext fun q => by rfl
  measurable_toFun := measurable_pi_iff.mpr fun q =>
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  measurable_invFun := measurable_pi_iff.mpr fun ⟨c0, hc⟩ => by
    cases c0 with
    | pktMacU i' j' q => exact measurable_fst.comp (measurable_pi_apply q)
    | pktDropU i' j' q => exact (measurable_fst.comp measurable_snd).comp (measurable_pi_apply q)
    | pktJitExp i' j' q => exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply q)
    | pktMacExp i' j' q => exact (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply q)
    | _ => exact False.elim hc

omit [DecidableEq H] in
theorem measurePreserving_linkPktSeqEquiv (i j : H) :
    MeasurePreserving (linkPktSeqEquiv (H := H) (R := R) i j)
      (Measure.infinitePi fun c : {c : DynCoord H R // isLinkPktCoord i j c} => dynCoordLaw c.1)
      (Measure.infinitePi fun _ : ℕ => pktSampleLaw) := by
  refine ⟨(linkPktSeqEquiv i j).measurable, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (linkPktSeqEquiv i j).measurable
    (MeasurableSet.pi s.countable_toSet fun q _ => ht q)]
  classical
  have hcoord : ∀ q : ℕ,
      Measure.map (fun f : (c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c}) → c.1.Val =>
        (linkPktSeqEquiv i j f) q)
        (Measure.infinitePi fun c : {c : DynCoord H R // isLinkPktCoord i j c} => dynCoordLaw c.1)
      = pktSampleLaw := fun q => by
    have hind := iIndepFun_infinitePi
      (P := fun c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} => dynCoordLaw c.1)
      (X := fun _ => id) (fun _ => measurable_id)
    have hm1 : Measurable fun f : (c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c}) → c.1.Val =>
        f ⟨.pktMacU i j q, rfl, rfl⟩ := measurable_pi_apply _
    have hm2 : Measurable fun f : (c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c}) → c.1.Val =>
        f ⟨.pktDropU i j q, rfl, rfl⟩ := measurable_pi_apply _
    have hm3 : Measurable fun f : (c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c}) → c.1.Val =>
        f ⟨.pktJitExp i j q, rfl, rfl⟩ := measurable_pi_apply _
    have hm4 : Measurable fun f : (c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c}) → c.1.Val =>
        f ⟨.pktMacExp i j q, rfl, rfl⟩ := measurable_pi_apply _
    have h1234 : IndepFun (fun f => f ⟨.pktMacU i j q, rfl, rfl⟩)
        (fun f => (f ⟨.pktDropU i j q, rfl, rfl⟩, (f ⟨.pktJitExp i j q, rfl, rfl⟩, f ⟨.pktMacExp i j q, rfl, rfl⟩)))
        (Measure.infinitePi fun c : {c : DynCoord H R // isLinkPktCoord i j c} => dynCoordLaw c.1) := by
      have hdisj1 : Disjoint ({⟨.pktMacU i j q, rfl, rfl⟩} :
            Finset {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c})
          {⟨.pktDropU i j q, rfl, rfl⟩, ⟨.pktJitExp i j q, rfl, rfl⟩, ⟨.pktMacExp i j q, rfl, rfl⟩} := by
        rw [Finset.disjoint_left]; intro c h1 h2
        simp only [Finset.mem_singleton, Finset.mem_insert] at h1 h2
        subst h1; rcases h2 with h | h | h <;> cases h
      have hsub := hind.indepFun_finset _ _ hdisj1 (fun _ => measurable_pi_apply _)
      exact hsub.comp (measurable_pi_apply ⟨⟨.pktMacU i j q, rfl, rfl⟩, by simp⟩)
        ((measurable_pi_apply ⟨⟨.pktDropU i j q, rfl, rfl⟩, by simp⟩).prodMk
          ((measurable_pi_apply ⟨⟨.pktJitExp i j q, rfl, rfl⟩, by simp⟩).prodMk
            (measurable_pi_apply ⟨⟨.pktMacExp i j q, rfl, rfl⟩, by simp⟩)))
    have h234 : IndepFun (fun f => f ⟨.pktDropU i j q, rfl, rfl⟩)
        (fun f => (f ⟨.pktJitExp i j q, rfl, rfl⟩, f ⟨.pktMacExp i j q, rfl, rfl⟩))
        (Measure.infinitePi fun c : {c : DynCoord H R // isLinkPktCoord i j c} => dynCoordLaw c.1) := by
      have hdisj2 : Disjoint ({⟨.pktDropU i j q, rfl, rfl⟩} :
            Finset {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c})
          {⟨.pktJitExp i j q, rfl, rfl⟩, ⟨.pktMacExp i j q, rfl, rfl⟩} := by
        rw [Finset.disjoint_left]; intro c h1 h2
        simp only [Finset.mem_singleton, Finset.mem_insert] at h1 h2
        subst h1; rcases h2 with h | h <;> cases h
      have hsub := hind.indepFun_finset _ _ hdisj2 (fun _ => measurable_pi_apply _)
      exact hsub.comp (measurable_pi_apply ⟨⟨.pktDropU i j q, rfl, rfl⟩, by simp⟩)
        ((measurable_pi_apply ⟨⟨.pktJitExp i j q, rfl, rfl⟩, by simp⟩).prodMk
          (measurable_pi_apply ⟨⟨.pktMacExp i j q, rfl, rfl⟩, by simp⟩))
    have h34 : IndepFun (fun f => f ⟨.pktJitExp i j q, rfl, rfl⟩)
        (fun f => f ⟨.pktMacExp i j q, rfl, rfl⟩)
        (Measure.infinitePi fun c : {c : DynCoord H R // isLinkPktCoord i j c} => dynCoordLaw c.1) :=
      hind.indepFun (by intro h; cases h)
    have hev := fun c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} =>
      Measure.infinitePi_map_eval
        (fun c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} => dynCoordLaw c.1) c
    change Measure.map
        (fun f : (c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c}) → c.1.Val =>
          (f ⟨.pktMacU i j q, rfl, rfl⟩,
            (f ⟨.pktDropU i j q, rfl, rfl⟩, (f ⟨.pktJitExp i j q, rfl, rfl⟩, f ⟨.pktMacExp i j q, rfl, rfl⟩)))) _ = _
    rw [(indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable (hm2.prodMk (hm3.prodMk hm4)).aemeasurable).mp h1234,
      (indepFun_iff_map_prod_eq_prod_map_map hm2.aemeasurable (hm3.prodMk hm4).aemeasurable).mp h234,
      (indepFun_iff_map_prod_eq_prod_map_map hm3.aemeasurable hm4.aemeasurable).mp h34]
    let c1 : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} := ⟨.pktMacU i j q, rfl, rfl⟩
    let c2 : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} := ⟨.pktDropU i j q, rfl, rfl⟩
    let c3 : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} := ⟨.pktJitExp i j q, rfl, rfl⟩
    let c4 : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} := ⟨.pktMacExp i j q, rfl, rfl⟩
    exact congrArg₂ Measure.prod (hev c1)
      (congrArg₂ Measure.prod (hev c2) (congrArg₂ Measure.prod (hev c3) (hev c4)))
  let μ := Measure.infinitePi fun c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} =>
    dynCoordLaw c.1
  have : IsProbabilityMeasure μ := inferInstance
  let group : ℕ → Finset {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} := fun q =>
    {⟨.pktMacU i j q, rfl, rfl⟩, ⟨.pktDropU i j q, rfl, rfl⟩,
     ⟨.pktJitExp i j q, rfl, rfl⟩, ⟨.pktMacExp i j q, rfl, rfl⟩}
  have hind := iIndepFun_infinitePi
    (P := fun c : {c : DynCoord H R // isLinkPktCoord (H := H) (R := R) i j c} => dynCoordLaw c.1)
    (X := fun _ => id) (fun _ => measurable_id)
  change μ (linkPktSeqEquiv i j ⁻¹' Set.pi (↑s) t) = ∏ q ∈ s, pktSampleLaw (t q)
  induction s using Finset.induction_on with
  | empty => simp [measure_univ]
  | @insert q s hq ih =>
      have hpre : linkPktSeqEquiv (H := H) (R := R) i j ⁻¹' Set.pi (↑(insert q s)) t
          = ((fun f => (linkPktSeqEquiv (H := H) (R := R) i j f) q) ⁻¹' t q)
            ∩ (linkPktSeqEquiv (H := H) (R := R) i j ⁻¹' Set.pi (↑s) t) := by
        ext f; simp [Set.mem_pi]
      have hdisj : Disjoint (group q) (s.biUnion group) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        rw [Finset.mem_biUnion] at h2
        obtain ⟨q', hq', hc2⟩ := h2
        simp only [group, Finset.mem_insert, Finset.mem_singleton] at h1 hc2
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases hc2 with h | h | h | h <;>
          cases h <;> exact hq hq'
      have hsub := hind.indepFun_finset (group q) (s.biUnion group) hdisj (fun _ => measurable_pi_apply _)
      let proj1 : ((c : group q) → c.1.1.Val) → PktSample := fun g =>
        (g ⟨⟨.pktMacU i j q, rfl, rfl⟩, by simp [group]⟩,
         g ⟨⟨.pktDropU i j q, rfl, rfl⟩, by simp [group]⟩,
         g ⟨⟨.pktJitExp i j q, rfl, rfl⟩, by simp [group]⟩,
         g ⟨⟨.pktMacExp i j q, rfl, rfl⟩, by simp [group]⟩)
      let proj2 : ((c : s.biUnion group) → c.1.1.Val) → (r : s) → PktSample := fun g r =>
        (g ⟨⟨.pktMacU i j r.1, rfl, rfl⟩, Finset.mem_biUnion.mpr ⟨r.1, r.2, by simp [group]⟩⟩,
         g ⟨⟨.pktDropU i j r.1, rfl, rfl⟩, Finset.mem_biUnion.mpr ⟨r.1, r.2, by simp [group]⟩⟩,
         g ⟨⟨.pktJitExp i j r.1, rfl, rfl⟩, Finset.mem_biUnion.mpr ⟨r.1, r.2, by simp [group]⟩⟩,
         g ⟨⟨.pktMacExp i j r.1, rfl, rfl⟩, Finset.mem_biUnion.mpr ⟨r.1, r.2, by simp [group]⟩⟩)
      have hm_p1 : Measurable proj1 :=
        (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
      have hm_p2 : Measurable proj2 := measurable_pi_iff.mpr fun r =>
        (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
      have hind_pair : IndepFun (fun f => (linkPktSeqEquiv i j f) q)
          (fun f (r : s) => (linkPktSeqEquiv i j f) r.1) μ := hsub.comp hm_p1 hm_p2
      let S2 : Set ((r : s) → PktSample) := Set.pi Set.univ fun r => t r.1
      have hS2_m : MeasurableSet S2 := MeasurableSet.univ_pi fun r => ht r.1
      have hpre2 : (fun f (r : s) => (linkPktSeqEquiv (H := H) (R := R) i j f) r.1) ⁻¹' S2
          = linkPktSeqEquiv (H := H) (R := R) i j ⁻¹' Set.pi (↑s) t := by
        ext f; simp [S2, Set.mem_pi]
      rw [hpre, ← hpre2, hind_pair.measure_inter_preimage_eq_mul _ _ (ht q) hS2_m, hpre2, ih,
        Finset.prod_insert hq]
      congr 1
      have hm_q : Measurable fun f => (linkPktSeqEquiv (H := H) (R := R) i j f) q :=
        (measurable_pi_apply q).comp (linkPktSeqEquiv i j).measurable
      rw [← Measure.map_apply hm_q (ht q), hcoord q]

/-- Helper: inverse map for `splitTwoLinkPktsEquiv`. -/
def splitTwoInv (i j : H)
    (z : ((c : {c : DynCoord H R // ¬ isTwoLinkPktCoord i j c}) → c.1.Val)
      × ((ℕ → PktSample) × (ℕ → PktSample)))
    (c : DynCoord H R) : c.Val :=
  if h1 : isLinkPktCoord i j c then
    match c, h1 with
    | .pktMacU _ _ q, _ => (z.2.1 q).1
    | .pktDropU _ _ q, _ => (z.2.1 q).2.1
    | .pktJitExp _ _ q, _ => (z.2.1 q).2.2.1
    | .pktMacExp _ _ q, _ => (z.2.1 q).2.2.2
  else if h2 : isLinkPktCoord j i c then
    match c, h2 with
    | .pktMacU _ _ q, _ => (z.2.2 q).1
    | .pktDropU _ _ q, _ => (z.2.2 q).2.1
    | .pktJitExp _ _ q, _ => (z.2.2 q).2.2.1
    | .pktMacExp _ _ q, _ => (z.2.2 q).2.2.2
  else z.1 ⟨c, fun h => h.elim h1 h2⟩

/-- Direct measurable equivalence splitting `DynSpace H R` into
`(other DynCoords) × ((ℕ → PktSample) × (ℕ → PktSample))` for any `i ≠ j`. -/
def splitTwoLinkPktsEquiv (i j : H) (hij : i ≠ j) :
    DynSpace H R ≃ᵐ
      ((c : {c : DynCoord H R // ¬ isTwoLinkPktCoord i j c}) → c.1.Val)
        × ((ℕ → PktSample) × (ℕ → PktSample)) where
  toFun ω :=
    (fun c => ω c.1,
     (fun q => (ω (.pktMacU i j q), ω (.pktDropU i j q), ω (.pktJitExp i j q), ω (.pktMacExp i j q)),
      fun q => (ω (.pktMacU j i q), ω (.pktDropU j i q), ω (.pktJitExp j i q), ω (.pktMacExp j i q))))
  invFun := splitTwoInv i j
  left_inv ω := funext fun c => by
    unfold splitTwoInv
    by_cases h1 : isLinkPktCoord i j c
    · rw [dite_eq_left h1]
      cases c with
      | pktMacU i' j' q => obtain ⟨rfl, rfl⟩ := h1; rfl
      | pktDropU i' j' q => obtain ⟨rfl, rfl⟩ := h1; rfl
      | pktJitExp i' j' q => obtain ⟨rfl, rfl⟩ := h1; rfl
      | pktMacExp i' j' q => obtain ⟨rfl, rfl⟩ := h1; rfl
      | _ => exact False.elim h1
    · rw [dite_eq_right h1]
      by_cases h2 : isLinkPktCoord j i c
      · rw [dite_eq_left h2]
        cases c with
        | pktMacU i' j' q => obtain ⟨rfl, rfl⟩ := h2; rfl
        | pktDropU i' j' q => obtain ⟨rfl, rfl⟩ := h2; rfl
        | pktJitExp i' j' q => obtain ⟨rfl, rfl⟩ := h2; rfl
        | pktMacExp i' j' q => obtain ⟨rfl, rfl⟩ := h2; rfl
        | _ => exact False.elim h2
      · rw [dite_eq_right h2]
  right_inv z := by
    have hji : ¬ (j = i ∧ i = j) := fun h => hij h.2
    refine Prod.ext (funext fun ⟨c, hc⟩ => ?_) (Prod.ext (funext fun q => ?_) (funext fun q => ?_))
    · have h1 : ¬ isLinkPktCoord i j c := fun h => hc (Or.inl h)
      have h2 : ¬ isLinkPktCoord j i c := fun h => hc (Or.inr h)
      dsimp only; unfold splitTwoInv; rw [dite_eq_right h1, dite_eq_right h2]
    · dsimp only; unfold splitTwoInv
      simp only [isLinkPktCoord, and_self, ↓reduceDIte]
    · dsimp only; unfold splitTwoInv
      simp only [isLinkPktCoord, hji, and_self, ↓reduceDIte]
  measurable_toFun := by
    refine (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1).prodMk
      ((measurable_pi_iff.mpr fun q => ?_).prodMk (measurable_pi_iff.mpr fun q => ?_))
    · exact (measurable_pi_apply (DynCoord.pktMacU i j q)).prodMk
        ((measurable_pi_apply (DynCoord.pktDropU i j q)).prodMk
          ((measurable_pi_apply (DynCoord.pktJitExp i j q)).prodMk
            (measurable_pi_apply (DynCoord.pktMacExp i j q))))
    · exact (measurable_pi_apply (DynCoord.pktMacU j i q)).prodMk
        ((measurable_pi_apply (DynCoord.pktDropU j i q)).prodMk
          ((measurable_pi_apply (DynCoord.pktJitExp j i q)).prodMk
            (measurable_pi_apply (DynCoord.pktMacExp j i q))))
  measurable_invFun := measurable_pi_iff.mpr fun c => by
    change Measurable fun z => splitTwoInv i j z c
    unfold splitTwoInv
    by_cases h1 : isLinkPktCoord i j c
    · simp only [dite_eq_left h1]
      cases c with
      | pktMacU _ _ q =>
          exact measurable_fst.comp ((measurable_pi_apply q).comp (measurable_fst.comp measurable_snd))
      | pktDropU _ _ q =>
          exact (measurable_fst.comp measurable_snd).comp
            ((measurable_pi_apply q).comp (measurable_fst.comp measurable_snd))
      | pktJitExp _ _ q =>
          exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
            ((measurable_pi_apply q).comp (measurable_fst.comp measurable_snd))
      | pktMacExp _ _ q =>
          exact (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
            ((measurable_pi_apply q).comp (measurable_fst.comp measurable_snd))
      | _ => exact False.elim h1
    · by_cases h2 : isLinkPktCoord j i c
      · simp only [dite_eq_right h1, dite_eq_left h2]
        cases c with
        | pktMacU _ _ q =>
            exact measurable_fst.comp ((measurable_pi_apply q).comp (measurable_snd.comp measurable_snd))
        | pktDropU _ _ q =>
            exact (measurable_fst.comp measurable_snd).comp
              ((measurable_pi_apply q).comp (measurable_snd.comp measurable_snd))
        | pktJitExp _ _ q =>
            exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
              ((measurable_pi_apply q).comp (measurable_snd.comp measurable_snd))
        | pktMacExp _ _ q =>
            exact (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
              ((measurable_pi_apply q).comp (measurable_snd.comp measurable_snd))
        | _ => exact False.elim h2
      · simp only [dite_eq_right h1, dite_eq_right h2]
        exact (measurable_pi_apply (⟨c, fun h => h.elim h1 h2⟩ :
          {c : DynCoord H R // ¬ isTwoLinkPktCoord i j c})).comp measurable_fst

/-- **Bidirectional link-packet splitting of `dynMeasure` (`measurePreserving_splitTwoLinkPktsEquiv`):**
`splitTwoLinkPktsEquiv` is measure-preserving from `dynMeasure` to
`(other DynCoords) × ((ℕ → PktSample) × (ℕ → PktSample))`! -/
theorem measurePreserving_splitTwoLinkPktsEquiv (i j : H) (hij : i ≠ j) :
    MeasurePreserving (splitTwoLinkPktsEquiv (H := H) (R := R) i j hij) dynMeasure
      ((Measure.infinitePi fun c : {c : DynCoord H R // ¬ isTwoLinkPktCoord i j c} => dynCoordLaw c.1).prod
        ((Measure.infinitePi fun _ : ℕ => pktSampleLaw).prod
          (Measure.infinitePi fun _ : ℕ => pktSampleLaw))) := by
  refine ⟨(splitTwoLinkPktsEquiv i j hij).measurable, ?_⟩
  let e_rest : DynSpace H R → ((c : {c : DynCoord H R // ¬ isTwoLinkPktCoord i j c}) → c.1.Val) :=
    fun ω c => ω c.1
  let e_f : DynSpace H R → (ℕ → PktSample) :=
    fun ω q => (ω (.pktMacU i j q), ω (.pktDropU i j q), ω (.pktJitExp i j q), ω (.pktMacExp i j q))
  let e_b : DynSpace H R → (ℕ → PktSample) :=
    fun ω q => (ω (.pktMacU j i q), ω (.pktDropU j i q), ω (.pktJitExp j i q), ω (.pktMacExp j i q))
  have hm_r : Measurable e_rest := measurable_pi_iff.mpr fun c => measurable_pi_apply c.1
  have hm_f : Measurable e_f := measurable_pi_iff.mpr fun q =>
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  have hm_b : Measurable e_b := measurable_pi_iff.mpr fun q =>
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  have hind := iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R))
    (X := fun _ => id) (fun _ => measurable_id)
  have hdisj_rb : Disjoint {c : DynCoord H R | ¬ isTwoLinkPktCoord i j c}
      {c : DynCoord H R | isTwoLinkPktCoord i j c} :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1 h2
  have hdisj_fb : Disjoint {c : DynCoord H R | isLinkPktCoord i j c}
      {c : DynCoord H R | isLinkPktCoord j i c} :=
    Set.disjoint_left.mpr fun c h1 h2 => by
      cases c with
      | pktMacU _ _ _ | pktDropU _ _ _ | pktJitExp _ _ _ | pktMacExp _ _ _ =>
          exact hij (h1.1.symm.trans h2.1)
      | _ => exact h1
  have hind_r_fb : IndepFun e_rest (fun ω => (e_f ω, e_b ω)) dynMeasure := by
    have hsub := hind.indepFun_set _ _ hdisj_rb (fun c => measurable_pi_apply c)
    let g_fb : ((c : {c : DynCoord H R // isTwoLinkPktCoord i j c}) → c.1.Val) →
        (ℕ → PktSample) × (ℕ → PktSample) := fun f =>
      (fun q => (f ⟨.pktMacU i j q, Or.inl ⟨rfl, rfl⟩⟩, f ⟨.pktDropU i j q, Or.inl ⟨rfl, rfl⟩⟩,
          f ⟨.pktJitExp i j q, Or.inl ⟨rfl, rfl⟩⟩, f ⟨.pktMacExp i j q, Or.inl ⟨rfl, rfl⟩⟩),
       fun q => (f ⟨.pktMacU j i q, Or.inr ⟨rfl, rfl⟩⟩, f ⟨.pktDropU j i q, Or.inr ⟨rfl, rfl⟩⟩,
          f ⟨.pktJitExp j i q, Or.inr ⟨rfl, rfl⟩⟩, f ⟨.pktMacExp j i q, Or.inr ⟨rfl, rfl⟩⟩))
    have hmg : Measurable g_fb := by
      dsimp only [g_fb]
      refine (measurable_pi_iff.mpr fun q => ?_).prodMk (measurable_pi_iff.mpr fun q => ?_)
      · exact (measurable_pi_apply (⟨.pktMacU i j q, Or.inl ⟨rfl, rfl⟩⟩ :
            {c : DynCoord H R // isTwoLinkPktCoord i j c})).prodMk
          ((measurable_pi_apply (⟨.pktDropU i j q, Or.inl ⟨rfl, rfl⟩⟩ :
              {c : DynCoord H R // isTwoLinkPktCoord i j c})).prodMk
            ((measurable_pi_apply (⟨.pktJitExp i j q, Or.inl ⟨rfl, rfl⟩⟩ :
                {c : DynCoord H R // isTwoLinkPktCoord i j c})).prodMk
              (measurable_pi_apply (⟨.pktMacExp i j q, Or.inl ⟨rfl, rfl⟩⟩ :
                {c : DynCoord H R // isTwoLinkPktCoord i j c}))))
      · exact (measurable_pi_apply (⟨.pktMacU j i q, Or.inr ⟨rfl, rfl⟩⟩ :
            {c : DynCoord H R // isTwoLinkPktCoord i j c})).prodMk
          ((measurable_pi_apply (⟨.pktDropU j i q, Or.inr ⟨rfl, rfl⟩⟩ :
              {c : DynCoord H R // isTwoLinkPktCoord i j c})).prodMk
            ((measurable_pi_apply (⟨.pktJitExp j i q, Or.inr ⟨rfl, rfl⟩⟩ :
                {c : DynCoord H R // isTwoLinkPktCoord i j c})).prodMk
              (measurable_pi_apply (⟨.pktMacExp j i q, Or.inr ⟨rfl, rfl⟩⟩ :
                {c : DynCoord H R // isTwoLinkPktCoord i j c}))))
    exact hsub.comp measurable_id hmg
  have hind_f_b : IndepFun e_f e_b dynMeasure := by
    have hsub := hind.indepFun_set _ _ hdisj_fb (fun c => measurable_pi_apply c)
    exact hsub.comp (linkPktSeqEquiv i j).measurable (linkPktSeqEquiv j i).measurable
  have hfun : (splitTwoLinkPktsEquiv (H := H) (R := R) i j hij : DynSpace H R → _)
      = fun ω => (e_rest ω, (e_f ω, e_b ω)) := rfl
  rw [hfun]
  rw [(indepFun_iff_map_prod_eq_prod_map_map hm_r.aemeasurable (hm_f.prodMk hm_b).aemeasurable).mp hind_r_fb,
    (indepFun_iff_map_prod_eq_prod_map_map hm_f.aemeasurable hm_b.aemeasurable).mp hind_f_b]
  congr 1
  · exact (MeasureTheory.measurePreserving_fst.comp
      (measurePreserving_splitPiEquiv (fun c => ¬ isTwoLinkPktCoord (H := H) (R := R) i j c)
        (dynCoordLaw (H := H) (R := R)))).map_eq
  · congr 1
    · have hf_eq : e_f = (linkPktSeqEquiv i j) ∘ fun ω (c : {c : DynCoord H R // isLinkPktCoord i j c}) => ω c.1 := rfl
      rw [hf_eq, ← Measure.map_map (linkPktSeqEquiv i j).measurable
        (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)]
      have hsub := (MeasureTheory.measurePreserving_fst.comp
        (measurePreserving_splitPiEquiv (isLinkPktCoord (H := H) (R := R) i j)
          (dynCoordLaw (H := H) (R := R)))).map_eq
      change Measure.map (fun (x : DynSpace H R)
        (c : {c : DynCoord H R // isLinkPktCoord i j c}) => x c.1) dynMeasure = _ at hsub
      change (dynMeasure.map _).map (linkPktSeqEquiv i j) = _
      rw [hsub]
      exact (measurePreserving_linkPktSeqEquiv i j).map_eq
    · have hb_eq : e_b = (linkPktSeqEquiv j i) ∘ fun ω (c : {c : DynCoord H R // isLinkPktCoord j i c}) => ω c.1 := rfl
      rw [hb_eq, ← Measure.map_map (linkPktSeqEquiv j i).measurable
        (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)]
      have hsub := (MeasureTheory.measurePreserving_fst.comp
        (measurePreserving_splitPiEquiv (isLinkPktCoord (H := H) (R := R) j i)
          (dynCoordLaw (H := H) (R := R)))).map_eq
      change Measure.map (fun (x : DynSpace H R)
        (c : {c : DynCoord H R // isLinkPktCoord j i c}) => x c.1) dynMeasure = _ at hsub
      change (dynMeasure.map _).map (linkPktSeqEquiv j i) = _
      rw [hsub]
      exact (measurePreserving_linkPktSeqEquiv j i).map_eq

end CausalPacketStoppingTime

end Unisono.Solutions.Tight
