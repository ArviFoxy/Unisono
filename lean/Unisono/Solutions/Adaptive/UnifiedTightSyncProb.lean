-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightProbCore

/-!
# Deterministic propagation floor

A causal probe must pay for travel in both directions, even when
the route has no queueing delay. This bound holds for every supplied
population. The probability of failing the resulting gate is handled
in `UnifiedTightSyncAdmission`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Processes (backlog pairOf)
open Unisono.Spec.Streaming (backlog_nonneg)

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [DecidableEq H]

/-- Symmetry of the unordered pair propagation floor `baseRtt`. -/
theorem baseRtt_symm (θ : HyperPaths H R) (i j : H) :
    PathSample.baseRtt θ i j = PathSample.baseRtt θ j i := by
  unfold PathSample.baseRtt
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    rw [dite_eq_right h, dite_eq_right hji]; dsimp only
    have hz : pairOf i j h = pairOf j i hji := Subtype.ext Sym2.eq_swap
    rw [hz]; simp only [PathSample.xiPairNet, max_comm]

/-- The transmission time including both storm delays. The channel
workload is sampled at shifted departure, its coupling at link release. -/
def stormTime (θ : HyperPaths H R) (ω : DynPaths H R) (dep : Deployment H R)
    (i j : H) (s : Time) : Time :=
  let lv := PathSample.leaves θ ω i s
  let rel := PathSample.released θ ω i j s
  let ct := PathSample.channelTime θ ω dep i s
  let h := rel + backlog (PathSample.macHolPaused θ ω i j) rel
  h + PathSample.beaconWait θ ω i j h +
    PathSample.stormCouplingAt θ i lv * backlog (PathSample.mediumStorm θ ω i) lv +
    PathSample.channelCouplingAt θ i j rel ct * backlog (PathSample.channelStorm θ ω) ct

theorem beacon_le_stormTime (θ : HyperPaths H R) (ω : DynPaths H R) (dep : Deployment H R)
    (i j : H) (s : Time) :
    let rel := PathSample.released θ ω i j s
    let h := rel + backlog (PathSample.macHolPaused θ ω i j) rel
    h + PathSample.beaconWait θ ω i j h ≤ stormTime θ ω dep i j s := by
  refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_) <;>
    exact mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)

/-- Charge both storm delays and persistent jitter, even on packets
which survive the loss gates. The jitter multipliers are at least one. -/
theorem stormTime_add_jitter_le_arrival (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    let lv := PathSample.leaves θ ω i s
    let rel := PathSample.released θ ω i j s
    stormTime θ ω dep i j s + PathSample.txJitter θ ω i lv
      + PathSample.dynBaseDelay θ ω i j rel (PathSample.channelTime θ ω dep i s)
      + PathSample.ownJitter θ ω i j rel
      + PathSample.txNicBase θ ω i + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
      ≤ PathSample.arrivesAtRx θ ω dep i j s q := by
  dsimp only
  set lv := s + backlog (PathSample.hostPaused θ ω i) s
  set rel := lv + backlog (PathSample.linkPaused θ ω i j) lv
  set hol := rel + backlog (PathSample.macHolPaused θ ω i j) rel
  set tx := hol + PathSample.beaconWait θ ω i j hol
  set ct := lv + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender
  set sb := backlog (PathSample.mediumStorm θ ω i) lv
  set chb := backlog (PathSample.channelStorm θ ω) ct
  have hmac : 0 ≤ PathSample.macRetryDelay θ ω i j rel ct sb chb q :=
    PathSample.macRetryDelay_nonneg θ ω i j rel ct sb chb q
  have hsc1 : 0 ≤ if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have hsc2 : 0 ≤ if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have h8 : PathSample.ownJitter θ ω i j rel ≤ (1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
      + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
      * PathSample.ownJitter θ ω i j rel :=
    le_mul_of_one_le_left (PathSample.ownJitter_nonneg θ ω i j rel) (by linarith only [hsc1, hsc2])
  have h9 : 0 ≤ PathSample.pktJitter θ ω i j rel q := PathSample.pktJitter_nonneg θ ω i j rel q
  have hlv : PathSample.leaves θ ω i s = lv := rfl
  have hrel : PathSample.released θ ω i j s = rel := rfl
  have hct : PathSample.channelTime θ ω dep i s = ct := rfl
  have harr : PathSample.arrivesAtRx θ ω dep i j s q
      = tx + PathSample.txNicBase θ ω i + PathSample.stormCouplingAt θ i lv * sb
          + PathSample.channelCouplingAt θ i j rel ct * chb + PathSample.txJitter θ ω i lv
          + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
          + PathSample.dynBaseDelay θ ω i j rel ct
          + PathSample.macRetryDelay θ ω i j rel ct sb chb q
          + ((1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
              + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
            * PathSample.ownJitter θ ω i j rel)
          + PathSample.pktJitter θ ω i j rel q := by
    unfold PathSample.arrivesAtRx
    simp only [hlv, hrel, hct, hol, tx, sb, chb]
  change tx + PathSample.stormCouplingAt θ i lv * sb +
      PathSample.channelCouplingAt θ i j rel ct * chb + PathSample.txJitter θ ω i lv + PathSample.dynBaseDelay θ ω i j rel ct
      + PathSample.ownJitter θ ω i j rel + PathSample.txNicBase θ ω i
      + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j ≤ _
  rw [harr]
  linarith only [hmac, h8, h9]

/-- Retain persistent delay draws before receive-side jitter. The
storm multipliers can amplify link jitter, never attenuate it. -/
theorem beacon_add_jitter_le_arrival (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    let lv := PathSample.leaves θ ω i s
    let rel := PathSample.released θ ω i j s
    let h := rel + backlog (PathSample.macHolPaused θ ω i j) rel
    h + PathSample.beaconWait θ ω i j h + PathSample.txJitter θ ω i lv
      + PathSample.dynBaseDelay θ ω i j rel (PathSample.channelTime θ ω dep i s)
      + PathSample.ownJitter θ ω i j rel
      + PathSample.txNicBase θ ω i + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
      ≤ PathSample.arrivesAtRx θ ω dep i j s q := by
  have h := stormTime_add_jitter_le_arrival θ ω dep i j s q
  have hb := beacon_le_stormTime θ ω dep i j s
  dsimp only at h hb ⊢
  exact le_trans (by gcongr) h

/-- Keep the power-save delay at the actual MAC departure. A change
of regime can affect this wait between successive transmissions. -/
theorem beacon_add_baseFwd_le_reaches (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    let h := PathSample.released θ ω i j s +
        backlog (PathSample.macHolPaused θ ω i j) (PathSample.released θ ω i j s)
    h + PathSample.beaconWait θ ω i j h
        + PathSample.txNicBase θ ω i + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
        + PathSample.rxNicBase θ ω j
      ≤ PathSample.reaches θ ω dep i j s q := by
  let lv := PathSample.leaves θ ω i s
  let rel := PathSample.released θ ω i j s
  let ct := PathSample.channelTime θ ω dep i s
  have h := beacon_add_jitter_le_arrival θ ω dep i j s q
  dsimp only at h ⊢
  unfold PathSample.reaches
  linarith only [h, PathSample.txJitter_nonneg θ ω i lv,
    PathSample.ownJitter_nonneg θ ω i j rel, PathSample.dynBaseDelay_nonneg θ ω i j rel ct,
    PathSample.rxJitter_nonneg θ ω j (PathSample.arrivesAtRx θ ω dep i j s q)]

/-- Even with no extra jitter or retries, a packet must first clear the sender,
link and MAC queues before incurring the base transit and NIC delays. -/
theorem hol_add_baseFwd_le_reaches [TimingSupport pop] (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    PathSample.released θ ω i j s +
        backlog (PathSample.macHolPaused θ ω i j) (PathSample.released θ ω i j s)
        + PathSample.txNicBase θ ω i + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
        + PathSample.rxNicBase θ ω j
      ≤ PathSample.reaches θ ω dep i j s q := by
  refine le_trans ?_ (beacon_add_baseFwd_le_reaches θ ω dep i j s q)
  exact add_le_add_left (add_le_add_left (add_le_add_left
    (le_add_of_nonneg_right (PathSample.beaconWait_nonneg ..)) _) _) _

/-- Deterministic lower bound on physical packet arrival time `reaches`:
every packet sent from `i` to `j` at true time `s` takes at least
`baseSplit i j * baseRtt i j + txNicBase i + rxNicBase j` true-time seconds to reach `j`'s NIC. -/
theorem s_add_baseFwd_le_reaches [TimingSupport pop] (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    s + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
        + PathSample.txNicBase θ ω i + PathSample.rxNicBase θ ω j
      ≤ PathSample.reaches θ ω dep i j s q := by
  refine le_trans ?_ (hol_add_baseFwd_le_reaches θ ω dep i j s q)
  have hlv : s ≤ PathSample.leaves θ ω i s := le_add_of_nonneg_right (backlog_nonneg _ _)
  have hrel : PathSample.leaves θ ω i s ≤ PathSample.released θ ω i j s :=
    le_add_of_nonneg_right (backlog_nonneg _ _)
  have hhol := backlog_nonneg (PathSample.macHolPaused θ ω i j) (PathSample.released θ ω i j s)
  linarith only [hlv, hrel, hhol]

/-- Any causal ping-pong round trip (`s₁ → a₂ ≤ s₃ → a₄`) where forward travel `a₂ - s₁` and
backward travel `a₄ - s₃` obey `s_add_baseFwd_le_reaches` satisfies
`r_s(a₄) - r_s(s₁) ≥ exp (-maxClockLogRate) * baseRtt θ dep.sender peer`. -/
theorem ping_pong_read_rtt_ge_baseRtt [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R) (peer : H)
    {s₁ a₂ s₃ a₄ : Time} (h23 : a₂ ≤ s₃)
    (hfwd : s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₂)
    (hbwd : s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
        * PathSample.baseRtt (extractHyper p.1) peer dep.sender ≤ a₄) :
    Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper p.1) dep.sender peer
      ≤ ((unifiedWorld dep p).clock dep.sender).read a₄
        - ((unifiedWorld dep p).clock dep.sender).read s₁ := by
  have hsymm := baseRtt_symm (extractHyper p.1) dep.sender peer
  have hsplit := PathSample.baseSplit_symm_add (extractHyper p.1) (extractDyn p.2) dep.sender peer
  have hdt : PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₄ - s₁ := by
    rw [← hsymm] at hbwd
    have hsum : (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
        + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender)
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer
        = PathSample.baseRtt (extractHyper p.1) dep.sender peer := by
      rw [hsplit, one_mul]
    linarith
  have h14 : s₁ ≤ a₄ := by
    linarith [PathSample.baseRtt_nonneg (extractHyper p.1) dep.sender peer]
  have hclk := (unifiedWorld_clock_sub_bounds dep p dep.sender h14).1
  calc Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper p.1) dep.sender peer
      ≤ Real.exp (-maxClockLogRate) * (a₄ - s₁) :=
          mul_le_mul_of_nonneg_left hdt (Real.exp_pos _).le
    _ ≤ ((unifiedWorld dep p).clock dep.sender).read a₄
        - ((unifiedWorld dep p).clock dep.sender).read s₁ := hclk

end Unisono.Solutions.Tight
