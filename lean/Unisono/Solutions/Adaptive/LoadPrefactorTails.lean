/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingWorld
public import Unisono.Spec.Models.StreamingDrawLaw
public import Unisono.Solutions.Optimal.FastArqBounds
public import Unisono.Solutions.Adaptive.AlgorithmCodedDelivery

/-!
# Load-Prefactor Delay Tails & Sharp Busy-Period Survival Bounds

This module sharpens the delay and multi-time episode-survival bounds of
`AlgorithmCodedDelivery` and `FastArqBounds` directly under `StreamingWorld.Prior`:

1. **Rational Exponential Bounds, Load-Prefactor Single-Attempt Delay Tails & Staircase Sums:**
   - `expSeries7`, `expNegQuad`, and `expPosOct` provide rational upper bounds on `exp (-x)` and
     `exp x` suitable for `norm_num`-based regime certificates.
   - `DelayEpisodeSpecs` bundles valid `TwoPhaseEpisodes` witnesses for all 5 delay-adding
     episode processes (`hostPaused i`, `linkPaused i j`, `mediumStorm i`, `channelStorm`,
     `hostPaused j`), and `JitterTailBounds` bundles tail bounds for the 4 jitter sources.
   - `streaming_single_attempt_delay_tail_load_le` and
     `streaming_single_attempt_observed_delay_tail_load_le` replace prefactor-`1`
     Cramér–Lundberg tails with exact load-prefactor tails `TwoPhaseEpisodes.longer`.
   - `staircaseSumBound`, `measure_add_gt_le_staircase`, `measure_add_scaled_backlogM_gt_le`,
     `streaming_released_sub_gt_staircase_le`, and `streaming_observed_delay_staircase_le`
     convolve causally independent episode backlogs with zero budget-splitting loss.
   - Reusable measurable `StreamingWorld.Part` subsets (`arrivesParts`, `reachesParts`,
     `obsParts`, `allNonDropParts`) and projections (`splitOfParts`, `arrivesOfParts`,
     `reachesOfParts`, `observedOfParts`).
2. **Sharp Two-Time & Three-Time Busy-Period Episode Survival:**
   - `measure_two_backlogM_pos_le_busy_add_load_sq` and `measure_three_backlogM_pos_le` sharpen
     `FastArqBounds.measure_two_backlogM_pos_le` by replacing the linear `load * (rate * s)`
     restart penalty with `load ^ 2` (and `load ^ 3` across three times) via a discrete-grid
     first-idle decomposition.
   - `epIncTail`, `epBusyStaircase`, `epTwiceSharp`, `epThreeSharp`, `measure_epInc_gt_le`,
     `measure_epBusy_le`, `measure_epTwo_sharp_le`, and `measure_epThree_sharp_le` specialize
     these bounds to `TwoPhaseEpisodes`.
   - `lossTwiceSharp`, `pairThreeSharp`, `lossThreeSharp`, `measure_two_episodeLoss_sharp_le`,
     and `measure_three_episodeLoss_sharp_le` lift the sharp two-time and three-time survival
     bounds to `EpisodeLoss`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)

/-! ## Section 1 — Rational Bounds, Load-Prefactor Single-Attempt Delay Tails & Staircase Sums -/

section RationalBounds

/-- Degree-7 Horner polynomial bounding `exp y` from below on `y ≥ 0` (matching `expNegUpper 8`). -/
def expSeries7 (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040

theorem expSeries7_pos {y : ℝ} (hy : 0 ≤ y) : 0 < expSeries7 y := by
  unfold expSeries7; positivity

theorem expNegUpper_eight_eq_inv_series7 (y : ℝ) : expNegUpper 8 y = (expSeries7 y)⁻¹ := by
  unfold expNegUpper expSeries7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num

/-- Quartered rational upper bound `(expNegUpper 8 (x / 4)) ^ 4` on `Real.exp (-x)` for `x ≥ 0`. -/
def expNegQuad (x : ℝ) : ℝ := (expNegUpper 8 (x / 4)) ^ 4

theorem exp_neg_le_expNegQuad {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ expNegQuad x := by
  have h4 : Real.exp (-(x / 4)) ≤ expNegUpper 8 (x / 4) :=
    exp_neg_le_expNegUpper (by decide) (by linarith)
  calc Real.exp (-x) = Real.exp (((4 : ℕ) : ℝ) * (-(x / 4))) := by congr 1; push_cast; ring
    _ = (Real.exp (-(x / 4))) ^ 4 := Real.exp_natCast_mul 4 (-(x / 4))
    _ ≤ (expNegUpper 8 (x / 4)) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h4 4

theorem expNegQuad_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expNegQuad x :=
  (Real.exp_pos _).le.trans (exp_neg_le_expNegQuad hx)

/-- Fast rational check `expNegQuad x ≤ u ^ 4` via `1 ≤ u * expSeries7 (x / 4)`. -/
theorem expNegQuad_le {x u : ℝ} (hx : 0 ≤ x) (h : 1 ≤ u * expSeries7 (x / 4)) :
    expNegQuad x ≤ u ^ 4 := by
  have hp : 0 < expSeries7 (x / 4) := expSeries7_pos (by linarith)
  have hinv : (expSeries7 (x / 4))⁻¹ ≤ u := by rw [inv_le_iff_one_le_mul₀' hp]; linarith
  unfold expNegQuad; rw [expNegUpper_eight_eq_inv_series7]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hinv 4

/-- Rational upper bound `(1 - y / 8)⁻¹ ^ 8` on `Real.exp y` for `y < 8`. -/
def expPosOct (y : ℝ) : ℝ := (1 - y / 8)⁻¹ ^ 8

theorem exp_le_expPosOct {y : ℝ} (hy : y < 8) : Real.exp y ≤ expPosOct y := by
  have h1 : 0 < 1 - y / 8 := by linarith
  have hstep : Real.exp (y / 8) ≤ (1 - y / 8)⁻¹ := by
    have hneg : 1 - y / 8 ≤ Real.exp (-(y / 8)) := by
      linarith [Real.add_one_le_exp (-(y / 8))]
    rw [Real.exp_neg] at hneg
    exact (le_inv_comm₀ h1 (Real.exp_pos _)).mp hneg
  calc Real.exp y = Real.exp (((8 : ℕ) : ℝ) * (y / 8)) := by congr 1; push_cast; ring
    _ = (Real.exp (y / 8)) ^ 8 := Real.exp_natCast_mul 8 (y / 8)
    _ ≤ (1 - y / 8)⁻¹ ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 8

theorem expPosOct_nonneg {y : ℝ} (hy : y < 8) : 0 ≤ expPosOct y :=
  (Real.exp_pos _).le.trans (exp_le_expPosOct hy)

end RationalBounds

section SingleAttemptLoadTails

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- Valid `TwoPhaseEpisodes` witnesses for all 5 delay-adding episode processes on link `(i, j)`. -/
structure DelayEpisodeSpecs (m : Told H R) (f : Member m) (i j : H) where
  hostTx : TwoPhaseEpisodes
  hostTx_valid : hostTx.Valid
  hostTx_rate : hostTx.rate = f.hostPauseRate i
  hostTx_law : hostTx.law = f.hostPauseLength i
  linkPause : TwoPhaseEpisodes
  linkPause_valid : linkPause.Valid
  linkPause_rate : linkPause.rate = f.linkPauseRate i j
  linkPause_law : linkPause.law = f.linkPauseLength i j
  mediumStorm : TwoPhaseEpisodes
  mediumStorm_valid : mediumStorm.Valid
  mediumStorm_rate : mediumStorm.rate = f.stormRate i
  mediumStorm_law : mediumStorm.law = f.stormLaw i
  channelStorm : TwoPhaseEpisodes
  channelStorm_valid : channelStorm.Valid
  channelStorm_rate : channelStorm.rate = f.channelStormRate
  channelStorm_law : channelStorm.law = f.channelStormLaw
  hostRx : TwoPhaseEpisodes
  hostRx_valid : hostRx.Valid
  hostRx_rate : hostRx.rate = f.hostPauseRate j
  hostRx_law : hostRx.law = f.hostPauseLength j

/-- Tail upper bounds on the 4 jitter laws of link `(i, j)` (works for both exact exponential tails
with prefactor `1` and general `SubExpLaw` Chernoff tails). -/
structure JitterTailBounds (m : Told H R) (f : Member m) (i j : H) where
  txTail : ℝ → ℝ
  ownTail : ℝ → ℝ
  pktTail : ℝ → ℝ
  rxTail : ℝ → ℝ
  tx_nonneg : ∀ x, 0 ≤ x → 0 ≤ txTail x
  own_nonneg : ∀ x, 0 ≤ x → 0 ≤ ownTail x
  pkt_nonneg : ∀ x, 0 ≤ x → 0 ≤ pktTail x
  rx_nonneg : ∀ x, 0 ≤ x → 0 ≤ rxTail x
  tx_le : ∀ x, 0 ≤ x → (f.txJitterLaw i) (Set.Ioi x) ≤ ENNReal.ofReal (txTail x)
  own_le : ∀ x, 0 ≤ x → (f.jitterLaw i j) (Set.Ioi x) ≤ ENNReal.ofReal (ownTail x)
  pkt_le : ∀ x, 0 ≤ x → (f.pktJitterLaw i j) (Set.Ioi x) ≤ ENNReal.ofReal (pktTail x)
  rx_le : ∀ x, 0 ≤ x → (f.rxJitterLaw j) (Set.Ioi x) ≤ ENNReal.ofReal (rxTail x)

/-- Build `JitterTailBounds` from `SubExpLaw` witnesses using an exponential upper bound `E`. -/
def JitterTailBounds.ofSubExp {m : Told H R} {f : Member m} {i j : H} {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {θ_tx M_tx θ_own M_own θ_pkt M_pkt θ_rx M_rx : ℝ}
    (htx : SubExpLaw (f.txJitterLaw i) θ_tx M_tx)
    (hown : SubExpLaw (f.jitterLaw i j) θ_own M_own)
    (hpkt : SubExpLaw (f.pktJitterLaw i j) θ_pkt M_pkt)
    (hrx : SubExpLaw (f.rxJitterLaw j) θ_rx M_rx) : JitterTailBounds m f i j where
  txTail x := M_tx * E (θ_tx * x)
  ownTail x := M_own * E (θ_own * x)
  pktTail x := M_pkt * E (θ_pkt * x)
  rxTail x := M_rx * E (θ_rx * x)
  tx_nonneg x hx := mul_nonneg (zero_le_one.trans htx.one_le_M)
    ((Real.exp_pos _).le.trans (hE _ (mul_nonneg htx.θ_pos.le hx)))
  own_nonneg x hx := mul_nonneg (zero_le_one.trans hown.one_le_M)
    ((Real.exp_pos _).le.trans (hE _ (mul_nonneg hown.θ_pos.le hx)))
  pkt_nonneg x hx := mul_nonneg (zero_le_one.trans hpkt.one_le_M)
    ((Real.exp_pos _).le.trans (hE _ (mul_nonneg hpkt.θ_pos.le hx)))
  rx_nonneg x hx := mul_nonneg (zero_le_one.trans hrx.one_le_M)
    ((Real.exp_pos _).le.trans (hE _ (mul_nonneg hrx.θ_pos.le hx)))
  tx_le x hx := (subExpLaw_Ioi_le htx x).trans (ENNReal.ofReal_le_ofReal (by
    rw [neg_mul]; exact mul_le_mul_of_nonneg_left (hE _ (mul_nonneg htx.θ_pos.le hx))
      (zero_le_one.trans htx.one_le_M)))
  own_le x hx := (subExpLaw_Ioi_le hown x).trans (ENNReal.ofReal_le_ofReal (by
    rw [neg_mul]; exact mul_le_mul_of_nonneg_left (hE _ (mul_nonneg hown.θ_pos.le hx))
      (zero_le_one.trans hown.one_le_M)))
  pkt_le x hx := (subExpLaw_Ioi_le hpkt x).trans (ENNReal.ofReal_le_ofReal (by
    rw [neg_mul]; exact mul_le_mul_of_nonneg_left (hE _ (mul_nonneg hpkt.θ_pos.le hx))
      (zero_le_one.trans hpkt.one_le_M)))
  rx_le x hx := (subExpLaw_Ioi_le hrx x).trans (ENNReal.ofReal_le_ofReal (by
    rw [neg_mul]; exact mul_le_mul_of_nonneg_left (hE _ (mul_nonneg hrx.θ_pos.le hx))
      (zero_le_one.trans hrx.one_le_M)))

/-- Build exact prefactor-`1` `JitterTailBounds` when all 4 jitter laws are exponential. -/
def JitterTailBounds.ofExp {m : Told H R} {f : Member m} {i j : H} {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {r_tx r_own r_pkt r_rx : ℝ} (htx0 : 0 < r_tx) (hown0 : 0 < r_own)
    (hpkt0 : 0 < r_pkt) (hrx0 : 0 < r_rx)
    (htx : f.txJitterLaw i = expMeasure r_tx)
    (hown : f.jitterLaw i j = expMeasure r_own)
    (hpkt : f.pktJitterLaw i j = expMeasure r_pkt)
    (hrx : f.rxJitterLaw j = expMeasure r_rx) : JitterTailBounds m f i j where
  txTail x := E (r_tx * x)
  ownTail x := E (r_own * x)
  pktTail x := E (r_pkt * x)
  rxTail x := E (r_rx * x)
  tx_nonneg x hx := (Real.exp_pos _).le.trans (hE _ (mul_nonneg htx0.le hx))
  own_nonneg x hx := (Real.exp_pos _).le.trans (hE _ (mul_nonneg hown0.le hx))
  pkt_nonneg x hx := (Real.exp_pos _).le.trans (hE _ (mul_nonneg hpkt0.le hx))
  rx_nonneg x hx := (Real.exp_pos _).le.trans (hE _ (mul_nonneg hrx0.le hx))
  tx_le x hx := by
    rw [htx, expMeasure_Ioi htx0 hx, neg_mul]
    exact ENNReal.ofReal_le_ofReal (hE _ (mul_nonneg htx0.le hx))
  own_le x hx := by
    rw [hown, expMeasure_Ioi hown0 hx, neg_mul]
    exact ENNReal.ofReal_le_ofReal (hE _ (mul_nonneg hown0.le hx))
  pkt_le x hx := by
    rw [hpkt, expMeasure_Ioi hpkt0 hx, neg_mul]
    exact ENNReal.ofReal_le_ofReal (hE _ (mul_nonneg hpkt0.le hx))
  rx_le x hx := by
    rw [hrx, expMeasure_Ioi hrx0 hx, neg_mul]
    exact ENNReal.ofReal_le_ofReal (hE _ (mul_nonneg hrx0.le hx))

/-- Closed-form load-prefactor single-attempt kernel-arrival delay bound. -/
def singleAttemptDelayLoadBound {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (jb : JitterTailBounds m f i j)
    (E : ℝ → ℝ) (b : DelayBudget) : ℝ :=
  ep.hostTx.longer E b.hostTx
    + ep.linkPause.longer E b.linkPause
    + (if 0 < f.stormCoupling i j then
        ep.mediumStorm.longer E (b.mediumStorm / f.stormCoupling i j) else 0)
    + (if 0 < f.channelCoupling i j then
        ep.channelStorm.longer E (b.channelStorm / f.channelCoupling i j) else 0)
    + jb.txTail b.txJitter
    + jb.ownTail (b.ownJitter / maxJitterScale f i j)
    + jb.pktTail b.pktJitter
    + jb.rxTail b.rxJitter

theorem singleAttemptDelayLoadBound_nonneg {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (jb : JitterTailBounds m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {b : DelayBudget} (hb : b.Nonneg) :
    0 ≤ singleAttemptDelayLoadBound f ep jb E b := by
  unfold singleAttemptDelayLoadBound
  have h1 := ep.hostTx_valid.longer_nonneg hE hb.hostTx
  have h2 := ep.linkPause_valid.longer_nonneg hE hb.linkPause
  have h3 : 0 ≤ (if 0 < f.stormCoupling i j then
      ep.mediumStorm.longer E (b.mediumStorm / f.stormCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.mediumStorm_valid.longer_nonneg hE (div_nonneg hb.mediumStorm hc.le)
    · exact le_rfl
  have h4 : 0 ≤ (if 0 < f.channelCoupling i j then
      ep.channelStorm.longer E (b.channelStorm / f.channelCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.channelStorm_valid.longer_nonneg hE (div_nonneg hb.channelStorm hc.le)
    · exact le_rfl
  have h5 := jb.tx_nonneg _ hb.txJitter
  have h6 := jb.own_nonneg _ (div_nonneg hb.ownJitter (maxJitterScale_pos f i j).le)
  have h7 := jb.pkt_nonneg _ hb.pktJitter
  have h8 := jb.rx_nonneg _ hb.rxJitter
  linarith

/-- **Load-prefactor single-attempt kernel-arrival delay tail bound**
(`streaming_single_attempt_delay_tail_load_le`): sharpens
`AlgorithmCodedDelivery.streaming_single_attempt_delay_tail_le_of_subExp` by replacing every
prefactor-`1` backlog tail with `TwoPhaseEpisodes.Valid.measure_gt_le` (`longer`). -/
theorem streaming_single_attempt_delay_tail_load_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (jb : JitterTailBounds m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) (s : Time) (q : ℕ) {Δ : ℝ} (b : DelayBudget)
    (hb : b.Nonneg) (hsum : b.sum + f.roundTrip i j ≤ Δ) :
    P {ω | delayExceeds f (D ω) i j s q Δ}
      ≤ ENNReal.ofReal (singleAttemptDelayLoadBound f ep jb E b) := by
  have hX1 : EpisodeProcess ep.hostTx.rate ep.hostTx.law (fun ω => (D ω).hostPaused i) P := by
    rw [ep.hostTx_rate, ep.hostTx_law]; exact episodeProcess_hostPaused hD i
  have hX2 : EpisodeProcess ep.linkPause.rate ep.linkPause.law
      (fun ω => (D ω).linkPaused i j) P := by
    rw [ep.linkPause_rate, ep.linkPause_law]; exact episodeProcess_linkPaused hD i j
  have hX3 : EpisodeProcess ep.mediumStorm.rate ep.mediumStorm.law
      (fun ω => (D ω).mediumStorm i) P := by
    rw [ep.mediumStorm_rate, ep.mediumStorm_law]; exact episodeProcess_mediumStorm hD i
  have hX4 : EpisodeProcess ep.channelStorm.rate ep.channelStorm.law
      (fun ω => (D ω).channelStorm) P := by
    rw [ep.channelStorm_rate, ep.channelStorm_law]; exact episodeProcess_channelStorm hD
  have h1 := ep.hostTx_valid.measure_gt_le hE hX1 0 hb.hostTx
  have h2 := ep.linkPause_valid.measure_gt_le hE hX2 0 hb.linkPause
  have h3 : (if 0 < f.stormCoupling i j then
        P {ω | b.mediumStorm / f.stormCoupling i j < backlogM ((D ω).mediumStorm i) 0} else 0)
      ≤ ENNReal.ofReal (if 0 < f.stormCoupling i j then
          ep.mediumStorm.longer E (b.mediumStorm / f.stormCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.mediumStorm_valid.measure_gt_le hE hX3 0 (div_nonneg hb.mediumStorm hc.le)
    · simp
  have h4 : (if 0 < f.channelCoupling i j then
        P {ω | b.channelStorm / f.channelCoupling i j < backlogM (D ω).channelStorm 0} else 0)
      ≤ ENNReal.ofReal (if 0 < f.channelCoupling i j then
          ep.channelStorm.longer E (b.channelStorm / f.channelCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.channelStorm_valid.measure_gt_le hE hX4 0 (div_nonneg hb.channelStorm hc.le)
    · simp
  have h5 := jb.tx_le _ hb.txJitter
  have h6 := jb.own_le _ (div_nonneg hb.ownJitter (maxJitterScale_pos f i j).le)
  have h7 := jb.pkt_le _ hb.pktJitter
  have h8 := jb.rx_le _ hb.rxJitter
  have h1n := ep.hostTx_valid.longer_nonneg hE hb.hostTx
  have h2n := ep.linkPause_valid.longer_nonneg hE hb.linkPause
  have h3n : 0 ≤ (if 0 < f.stormCoupling i j then
      ep.mediumStorm.longer E (b.mediumStorm / f.stormCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.mediumStorm_valid.longer_nonneg hE (div_nonneg hb.mediumStorm hc.le)
    · exact le_rfl
  have h4n : 0 ≤ (if 0 < f.channelCoupling i j then
      ep.channelStorm.longer E (b.channelStorm / f.channelCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.channelStorm_valid.longer_nonneg hE (div_nonneg hb.channelStorm hc.le)
    · exact le_rfl
  have h5n := jb.tx_nonneg _ hb.txJitter
  have h6n := jb.own_nonneg _ (div_nonneg hb.ownJitter (maxJitterScale_pos f i j).le)
  have h7n := jb.pkt_nonneg _ hb.pktJitter
  have h8n := jb.rx_nonneg _ hb.rxJitter
  refine (streaming_single_attempt_delay_tail_le hD i j s q b hb hsum).trans ?_
  calc _ ≤ ENNReal.ofReal (ep.hostTx.longer E b.hostTx)
          + ENNReal.ofReal (ep.linkPause.longer E b.linkPause)
          + ENNReal.ofReal (if 0 < f.stormCoupling i j then
              ep.mediumStorm.longer E (b.mediumStorm / f.stormCoupling i j) else 0)
          + ENNReal.ofReal (if 0 < f.channelCoupling i j then
              ep.channelStorm.longer E (b.channelStorm / f.channelCoupling i j) else 0)
          + ENNReal.ofReal (jb.txTail b.txJitter)
          + ENNReal.ofReal (jb.ownTail (b.ownJitter / maxJitterScale f i j))
          + ENNReal.ofReal (jb.pktTail b.pktJitter)
          + ENNReal.ofReal (jb.rxTail b.rxJitter) := by gcongr
    _ = ENNReal.ofReal (singleAttemptDelayLoadBound f ep jb E b) := by
        unfold singleAttemptDelayLoadBound
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Load-prefactor single-attempt userspace-observation delay tail bound** (`i ≠ j`):
adds the receiver host-pause load-prefactor tail `ep.hostRx.longer E b_hostRx`. -/
theorem streaming_single_attempt_observed_delay_tail_load_le [DecidableEq H] {m : Told H R}
    {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (hij : i ≠ j) (ep : DelayEpisodeSpecs m f i j) (jb : JitterTailBounds m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) (s : Time) (q : ℕ) {Δ b_hostRx : ℝ}
    (b : DelayBudget) (hb : b.Nonneg) (hbRx : 0 ≤ b_hostRx)
    (hsum : b.sum + b_hostRx + f.roundTrip i j ≤ Δ) :
    P {ω | observedDelayExceeds f (D ω) i j s q Δ}
      ≤ ENNReal.ofReal (singleAttemptDelayLoadBound f ep jb E b + ep.hostRx.longer E b_hostRx) := by
  have hX5 : EpisodeProcess ep.hostRx.rate ep.hostRx.law (fun ω => (D ω).hostPaused j) P := by
    rw [ep.hostRx_rate, ep.hostRx_law]; exact episodeProcess_hostPaused hD j
  have hbase := streaming_single_attempt_observed_delay_tail_le hD hij s q b hb hsum
  have h1 := ep.hostTx_valid.measure_gt_le hE
    (by rw [ep.hostTx_rate, ep.hostTx_law]; exact episodeProcess_hostPaused hD i) 0 hb.hostTx
  have h2 := ep.linkPause_valid.measure_gt_le hE
    (by rw [ep.linkPause_rate, ep.linkPause_law]; exact episodeProcess_linkPaused hD i j)
    0 hb.linkPause
  have h3 : (if 0 < f.stormCoupling i j then
        P {ω | b.mediumStorm / f.stormCoupling i j < backlogM ((D ω).mediumStorm i) 0} else 0)
      ≤ ENNReal.ofReal (if 0 < f.stormCoupling i j then
          ep.mediumStorm.longer E (b.mediumStorm / f.stormCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.mediumStorm_valid.measure_gt_le hE
        (by rw [ep.mediumStorm_rate, ep.mediumStorm_law]; exact episodeProcess_mediumStorm hD i)
        0 (div_nonneg hb.mediumStorm hc.le)
    · simp
  have h4 : (if 0 < f.channelCoupling i j then
        P {ω | b.channelStorm / f.channelCoupling i j < backlogM (D ω).channelStorm 0} else 0)
      ≤ ENNReal.ofReal (if 0 < f.channelCoupling i j then
          ep.channelStorm.longer E (b.channelStorm / f.channelCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.channelStorm_valid.measure_gt_le hE
        (by rw [ep.channelStorm_rate, ep.channelStorm_law]; exact episodeProcess_channelStorm hD)
        0 (div_nonneg hb.channelStorm hc.le)
    · simp
  have h5 := jb.tx_le _ hb.txJitter
  have h6 := jb.own_le _ (div_nonneg hb.ownJitter (maxJitterScale_pos f i j).le)
  have h7 := jb.pkt_le _ hb.pktJitter
  have h8 := jb.rx_le _ hb.rxJitter
  have h9 := ep.hostRx_valid.measure_gt_le hE hX5 0 hbRx
  have h1n := ep.hostTx_valid.longer_nonneg hE hb.hostTx
  have h2n := ep.linkPause_valid.longer_nonneg hE hb.linkPause
  have h3n : 0 ≤ (if 0 < f.stormCoupling i j then
      ep.mediumStorm.longer E (b.mediumStorm / f.stormCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.mediumStorm_valid.longer_nonneg hE (div_nonneg hb.mediumStorm hc.le)
    · exact le_rfl
  have h4n : 0 ≤ (if 0 < f.channelCoupling i j then
      ep.channelStorm.longer E (b.channelStorm / f.channelCoupling i j) else 0) := by
    split_ifs with hc
    · exact ep.channelStorm_valid.longer_nonneg hE (div_nonneg hb.channelStorm hc.le)
    · exact le_rfl
  have h5n := jb.tx_nonneg _ hb.txJitter
  have h6n := jb.own_nonneg _ (div_nonneg hb.ownJitter (maxJitterScale_pos f i j).le)
  have h7n := jb.pkt_nonneg _ hb.pktJitter
  have h8n := jb.rx_nonneg _ hb.rxJitter
  have h9n := ep.hostRx_valid.longer_nonneg hE hbRx
  refine hbase.trans ?_
  calc _ ≤ ENNReal.ofReal (ep.hostTx.longer E b.hostTx)
          + ENNReal.ofReal (ep.linkPause.longer E b.linkPause)
          + ENNReal.ofReal (if 0 < f.stormCoupling i j then
              ep.mediumStorm.longer E (b.mediumStorm / f.stormCoupling i j) else 0)
          + ENNReal.ofReal (if 0 < f.channelCoupling i j then
              ep.channelStorm.longer E (b.channelStorm / f.channelCoupling i j) else 0)
          + ENNReal.ofReal (jb.txTail b.txJitter)
          + ENNReal.ofReal (jb.ownTail (b.ownJitter / maxJitterScale f i j))
          + ENNReal.ofReal (jb.pktTail b.pktJitter)
          + ENNReal.ofReal (jb.rxTail b.rxJitter)
          + ENNReal.ofReal (ep.hostRx.longer E b_hostRx) := by gcongr
    _ = ENNReal.ofReal (singleAttemptDelayLoadBound f ep jb E b + ep.hostRx.longer E b_hostRx) := by
        unfold singleAttemptDelayLoadBound
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end SingleAttemptLoadTails

/-! ### Staircase Convolution of Sequentially Independent Nonnegative Variables -/

section StaircaseConvolution

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Tonelli conditional-stationary backlog tail**: when `X` is an `EpisodeProcess` independent of
`(Z, τ)`, intersecting `{Z ∈ A}` with `{B < backlogM X τ}` factors as
`P {Z ∈ A} * P {B < backlogM X 0}`. -/
theorem measure_inter_backlogM_gt_eq [IsProbabilityMeasure P] {rate : ℝ} {μ : Measure ℝ}
    {X : Ω → Time → ℝ} (hX : EpisodeProcess rate μ X P) (hXm : AEMeasurable X P)
    {β : Type*} [MeasurableSpace β] {Z : Ω → β} {τ : Ω → Time}
    (hZ : AEMeasurable Z P) (hτ : AEMeasurable τ P)
    (hind : IndepFun (fun ω => (Z ω, τ ω)) X P) {A : Set β} (hA : MeasurableSet A) (B : ℝ) :
    P ({ω | Z ω ∈ A} ∩ {ω | B < backlogM (X ω) (τ ω)})
      = P {ω | Z ω ∈ A} * P {ω | B < backlogM (X ω) 0} := by
  have _ : IsProbabilityMeasure (P.map fun ω => (Z ω, τ ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hτ)).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  let S : Set ((β × Time) × (Time → ℝ)) := {q | q.1.1 ∈ A ∧ B < backlogM q.2 q.1.2}
  have hS : MeasurableSet S :=
    ((measurable_fst.comp measurable_fst) hA).inter
      (measurableSet_lt measurable_const
        (measurable_backlogM_comp measurable_snd (measurable_snd.comp measurable_fst)))
  have heq : P ({ω | Z ω ∈ A} ∩ {ω | B < backlogM (X ω) (τ ω)})
      = ∫⁻ q, P {ω | q.1 ∈ A ∧ B < backlogM (X ω) q.2} ∂(P.map fun ω => (Z ω, τ ω)) := by
    change P ((fun ω => ((Z ω, τ ω), X ω)) ⁻¹' S) = _
    rw [← Measure.map_apply_of_aemeasurable ((hZ.prodMk hτ).prodMk hXm) hS,
      (indepFun_iff_map_prod_eq_prod_map_map (hZ.prodMk hτ) hXm).mp hind, Measure.prod_apply hS]
    refine lintegral_congr fun q => ?_
    rw [Measure.map_apply_of_aemeasurable hXm (measurable_prodMk_left hS)]; rfl
  rw [heq]
  have hpt : ∀ q : β × Time, P {ω | q.1 ∈ A ∧ B < backlogM (X ω) q.2}
      = Set.indicator {q : β × Time | q.1 ∈ A}
          (fun _ => P {ω | B < backlogM (X ω) 0}) q := fun q => by
    by_cases hq : q.1 ∈ A
    · rw [Set.indicator_of_mem (show q ∈ {q : β × Time | q.1 ∈ A} from hq)]
      have hset : {ω | q.1 ∈ A ∧ B < backlogM (X ω) q.2} = {ω | B < backlogM (X ω) q.2} := by
        ext ω; simp [hq]
      rw [hset]
      exact (identDistrib_backlogM hX q.2 0).measure_mem_eq measurableSet_Ioi
    · rw [Set.indicator_of_notMem (show q ∉ {q : β × Time | q.1 ∈ A} from hq)]
      have hempty : {ω | q.1 ∈ A ∧ B < backlogM (X ω) q.2} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => hq h.1
      rw [hempty, measure_empty]
  simp_rw [hpt]
  have hB : MeasurableSet {q : β × Time | q.1 ∈ A} := measurable_fst hA
  rw [lintegral_indicator hB, setLIntegral_const,
    Measure.map_apply_of_aemeasurable (hZ.prodMk hτ) hB, mul_comm]
  rfl

/-- Discrete staircase convolution upper bound on `P(B < U + V)` over a nondecreasing grid
`0 = a 0 ≤ a 1 ≤ ... ≤ a m = B`. -/
def staircaseSumBound {m : ℕ} (tU tV : ℝ → ℝ) (a : Fin (m + 1) → ℝ) : ℝ :=
  tU (a (Fin.last m)) + tV (a (Fin.last m))
    + ∑ k : Fin m, tU (a k.castSucc) * tV (a (Fin.last m) - a k.succ)

theorem staircaseSumBound_nonneg {m : ℕ} {tU tV : ℝ → ℝ} {a : Fin (m + 1) → ℝ}
    (ha0 : a 0 = 0) (ham : Monotone a)
    (hU : ∀ x, 0 ≤ x → 0 ≤ tU x) (hV : ∀ x, 0 ≤ x → 0 ≤ tV x) :
    0 ≤ staircaseSumBound tU tV a := by
  have hlast : 0 ≤ a (Fin.last m) := ha0 ▸ ham (Fin.zero_le _)
  refine add_nonneg (add_nonneg (hU _ hlast) (hV _ hlast)) (Finset.sum_nonneg fun k _ => ?_)
  exact mul_nonneg (hU _ (ha0 ▸ ham (Fin.zero_le _)))
    (hV _ (sub_nonneg.mpr (ham (Fin.le_last _))))

/-- **Exact staircase convolution bound (`measure_add_gt_le_staircase`)**: for nonnegative `U, V`
and any nondecreasing partition `0 = a 0 ≤ a 1 ≤ ... ≤ a m = B` whose cross-events factor,
`P(B < U + V) ≤ ofReal (staircaseSumBound tU tV a)`. -/
theorem measure_add_gt_le_staircase {m : ℕ} {U V : Ω → ℝ} {tU tV : ℝ → ℝ}
    {a : Fin (m + 1) → ℝ} (ha0 : a 0 = 0) (ham : Monotone a)
    (htU0 : ∀ x, 0 ≤ x → 0 ≤ tU x) (htV0 : ∀ x, 0 ≤ x → 0 ≤ tV x)
    (hU : ∀ x, 0 ≤ x → P {ω | x < U ω} ≤ ENNReal.ofReal (tU x))
    (hV : ∀ x, 0 ≤ x → P {ω | x < V ω} ≤ ENNReal.ofReal (tV x))
    (hcross : ∀ k : Fin m,
      P ({ω | a k.castSucc < U ω} ∩ {ω | a (Fin.last m) - a k.succ < V ω})
        ≤ P {ω | a k.castSucc < U ω} * ENNReal.ofReal (tV (a (Fin.last m) - a k.succ))) :
    P {ω | a (Fin.last m) < U ω + V ω} ≤ ENNReal.ofReal (staircaseSumBound tU tV a) := by
  set B := a (Fin.last m)
  have hB0 : 0 ≤ B := ha0 ▸ ham (Fin.zero_le _)
  have hcover : {ω | B < U ω + V ω}
      ⊆ {ω | B < U ω} ∪ {ω | B < V ω}
        ∪ ⋃ k : Fin m, ({ω | a k.castSucc < U ω} ∩ {ω | B - a k.succ < V ω}) := by
    intro ω hω
    change B < U ω + V ω at hω
    by_cases h1 : B < U ω
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : B < V ω
      · exact Or.inl (Or.inr h2)
      · refine Or.inr ?_
        have hUpos : 0 < U ω := by linarith [not_lt.mp h2]
        have hUle : U ω ≤ B := not_lt.mp h1
        have hex : ∃ k : Fin m, a k.castSucc < U ω ∧ U ω ≤ a k.succ := by
          have hm_pos : 0 < m := by
            by_contra hm0; push Not at hm0
            have hm' : m = 0 := Nat.eq_zero_of_le_zero hm0
            subst hm'; simp only [B, Fin.last_zero, ha0] at hUle; linarith
          let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j => U ω ≤ a j
          have hSne : S.Nonempty := ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUle⟩⟩
          let j0 := S.min' hSne
          have hj0_mem : U ω ≤ a j0 := (Finset.mem_filter.mp (S.min'_mem hSne)).2
          have hj0_pos : 0 < j0.val := by
            by_contra h0; push Not at h0
            have : j0 = 0 := Fin.ext (Nat.eq_zero_of_le_zero h0)
            rw [this, ha0] at hj0_mem; linarith
          refine ⟨⟨j0.val - 1, by omega⟩, ?_, ?_⟩
          · by_contra hle; push Not at hle
            have hmem : (⟨j0.val - 1, by omega⟩ : Fin (m + 1)) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have hmin := S.min'_le _ hmem
            change j0.val ≤ j0.val - 1 at hmin; omega
          · convert hj0_mem using 2; ext; dsimp; omega
        obtain ⟨k, hk1, hk2⟩ := hex
        exact Set.mem_iUnion.mpr ⟨k, hk1, show B - a k.succ < V ω by linarith⟩
  have hsum : P (⋃ k : Fin m, ({ω | a k.castSucc < U ω} ∩ {ω | B - a k.succ < V ω}))
      ≤ ENNReal.ofReal (∑ k : Fin m, tU (a k.castSucc) * tV (B - a k.succ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (htU0 _ (ha0 ▸ ham (Fin.zero_le _)))
        (htV0 _ (sub_nonneg.mpr (ham (Fin.le_last _))))]
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hUk := hU (a k.castSucc) (ha0 ▸ ham (Fin.zero_le _))
    rw [ENNReal.ofReal_mul (htU0 _ (ha0 ▸ ham (Fin.zero_le _)))]
    exact (hcross k).trans (mul_le_mul' hUk le_rfl)
  refine ((measure_mono hcover).trans (measure_union_le _ _)).trans ?_
  have h12 : P ({ω | B < U ω} ∪ {ω | B < V ω}) ≤ ENNReal.ofReal (tU B + tV B) := by
    rw [ENNReal.ofReal_add (htU0 _ hB0) (htV0 _ hB0)]
    exact (measure_union_le _ _).trans (add_le_add (hU B hB0) (hV B hB0))
  refine (add_le_add h12 hsum).trans_eq ?_
  rw [← ENNReal.ofReal_add (add_nonneg (htU0 _ hB0) (htV0 _ hB0))
    (Finset.sum_nonneg fun k _ => mul_nonneg (htU0 _ (ha0 ▸ ham (Fin.zero_le _)))
      (htV0 _ (sub_nonneg.mpr (ham (Fin.le_last _)))))]
  rfl

/-- Uniform `m`-step grid `k ↦ (k / m) * B` on `[0, B]` for `m ≥ 1`. -/
def uniformGridPts (m : ℕ) (B : ℝ) (k : Fin (m + 1)) : ℝ :=
  (k.val : ℝ) / (m : ℝ) * B

theorem uniformGridPts_zero (m : ℕ) (B : ℝ) : uniformGridPts m B 0 = 0 := by
  simp [uniformGridPts]

theorem uniformGridPts_last {m : ℕ} (hm : 0 < m) (B : ℝ) :
    uniformGridPts m B (Fin.last m) = B := by
  unfold uniformGridPts; simp [Fin.last]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm0]

theorem uniformGridPts_mono {m : ℕ} {B : ℝ} (hB : 0 ≤ B) : Monotone (uniformGridPts m B) := by
  intro i j hij
  unfold uniformGridPts
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg m)) hB

/-- Uniform `m`-step staircase convolution operator `staircaseStep m tU tV B`. -/
def staircaseStep (m : ℕ) (tU tV : ℝ → ℝ) (B : ℝ) : ℝ :=
  staircaseSumBound tU tV (uniformGridPts m B)

theorem staircaseStep_nonneg {m : ℕ} {tU tV : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ x, 0 ≤ x → 0 ≤ tU x) (hV : ∀ x, 0 ≤ x → 0 ≤ tV x) :
    0 ≤ staircaseStep m tU tV B :=
  staircaseSumBound_nonneg (uniformGridPts_zero m B) (uniformGridPts_mono hB) hU hV

/-- Coupled episode tail `min e.load (e.longer E (x / c))` when `c > 0`, and `0` when `c ≤ 0`. -/
def scaledLonger (c : ℝ) (e : TwoPhaseEpisodes) (E : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < c then min e.load (e.longer E (x / c)) else 0

theorem scaledLonger_nonneg {c : ℝ} {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ scaledLonger c e E x := by
  unfold scaledLonger
  split_ifs with hc
  · exact le_min hv.load_nonneg (hv.longer_nonneg hE (div_nonneg hx hc.le))
  · exact le_rfl

/-- One causal staircase step adding a coupled independent episode backlog `c * backlogM X τ`
to a nonnegative base delay `U`. -/
theorem measure_add_scaled_backlogM_gt_le [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : AEMeasurable X P)
    {U τ : Ω → ℝ} (hU_aem : AEMeasurable U P) (hτ_aem : AEMeasurable τ P)
    (hind : IndepFun (fun ω => (U ω, τ ω)) X P)
    {tU : ℝ → ℝ} (htU0 : ∀ x, 0 ≤ x → 0 ≤ tU x)
    (hU : ∀ x, 0 ≤ x → P {ω | x < U ω} ≤ ENNReal.ofReal (tU x))
    {c : ℝ} (hc : 0 ≤ c) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | B < U ω + c * backlogM (X ω) (τ ω)}
      ≤ ENNReal.ofReal (staircaseStep m tU (scaledLonger c e E) B) := by
  have htail0 : ∀ x, 0 ≤ x → P {ω | x < c * backlogM (X ω) 0}
      ≤ ENNReal.ofReal (scaledLonger c e E x) := fun x hx => by
    unfold scaledLonger
    split_ifs with hcp
    · have heq : {ω | x < c * backlogM (X ω) 0} = {ω | x / c < backlogM (X ω) 0} := by
        ext ω; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hcp]
      rw [heq, ENNReal.ofReal_min]
      refine le_min ?_ (hv.measure_gt_le hE hX 0 (div_nonneg hx hcp.le))
      exact (measure_mono fun ω hω => lt_of_le_of_lt (div_nonneg hx hcp.le) hω).trans
        (hv.measure_pos_le hX 0)
    · have hc0 : c = 0 := le_antisymm (not_lt.mp hcp) hc
      have hempty : {ω | x < c * backlogM (X ω) 0} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => by
          change x < c * _ at hω; rw [hc0, zero_mul] at hω; linarith
      rw [hempty, measure_empty]; exact zero_le
  have hV_le : ∀ x, 0 ≤ x → P {ω | x < c * backlogM (X ω) (τ ω)}
      ≤ ENNReal.ofReal (scaledLonger c e E x) := fun x hx => by
    have h1 := measure_inter_backlogM_gt_eq hX hXm hU_aem hτ_aem hind MeasurableSet.univ (x / c)
    unfold scaledLonger
    split_ifs with hcp
    · have heq : {ω | x < c * backlogM (X ω) (τ ω)} = {ω | x / c < backlogM (X ω) (τ ω)} := by
        ext ω; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hcp]
      rw [heq]
      have hinter : {ω | U ω ∈ (Set.univ : Set ℝ)} ∩ {ω | x / c < backlogM (X ω) (τ ω)}
          = {ω | x / c < backlogM (X ω) (τ ω)} := by ext ω; simp
      rw [hinter, show {ω | U ω ∈ (Set.univ : Set ℝ)} = Set.univ from rfl, measure_univ,
        one_mul] at h1
      rw [h1]
      have h0 := htail0 x hx
      unfold scaledLonger at h0; rw [ite_eq_left hcp] at h0
      rwa [show {ω | x < c * backlogM (X ω) 0} = {ω | x / c < backlogM (X ω) 0} by
        ext ω; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hcp]] at h0
    · have hc0 : c = 0 := le_antisymm (not_lt.mp hcp) hc
      have hempty : {ω | x < c * backlogM (X ω) (τ ω)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => by
          change x < c * _ at hω; rw [hc0, zero_mul] at hω; linarith
      rw [hempty, measure_empty]; exact zero_le
  have hcross : ∀ k : Fin m,
      P ({ω | uniformGridPts m B k.castSucc < U ω}
          ∩ {ω | uniformGridPts m B (Fin.last m) - uniformGridPts m B k.succ
              < c * backlogM (X ω) (τ ω)})
        ≤ P {ω | uniformGridPts m B k.castSucc < U ω}
          * ENNReal.ofReal (scaledLonger c e E
              (uniformGridPts m B (Fin.last m) - uniformGridPts m B k.succ)) := fun k => by
    set x := uniformGridPts m B (Fin.last m) - uniformGridPts m B k.succ
    have hx : 0 ≤ x := sub_nonneg.mpr (uniformGridPts_mono hB (Fin.le_last _))
    unfold scaledLonger
    split_ifs with hcp
    · have heq : {ω | x < c * backlogM (X ω) (τ ω)} = {ω | x / c < backlogM (X ω) (τ ω)} := by
        ext ω; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hcp]
      rw [heq, show {ω | uniformGridPts m B k.castSucc < U ω}
          = {ω | U ω ∈ Set.Ioi (uniformGridPts m B k.castSucc)} from rfl,
        measure_inter_backlogM_gt_eq hX hXm hU_aem hτ_aem hind measurableSet_Ioi (x / c)]
      refine mul_le_mul' le_rfl ?_
      have h0 := htail0 x hx
      unfold scaledLonger at h0; rw [ite_eq_left hcp] at h0
      rwa [show {ω | x < c * backlogM (X ω) 0} = {ω | x / c < backlogM (X ω) 0} by
        ext ω; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hcp]] at h0
    · have hc0 : c = 0 := le_antisymm (not_lt.mp hcp) hc
      have hempty : {ω | x < c * backlogM (X ω) (τ ω)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => by
          change x < c * _ at hω; rw [hc0, zero_mul] at hω; linarith
      rw [hempty, Set.inter_empty, measure_empty]; exact zero_le
  have hmain := measure_add_gt_le_staircase (uniformGridPts_zero m B) (uniformGridPts_mono hB)
    htU0 (fun x hx => scaledLonger_nonneg hv hE hx) hU hV_le hcross
  rwa [uniformGridPts_last hm B] at hmain

end StaircaseConvolution

/-! ### Reusable `StreamingWorld.Part` Projections & Multi-Stage Delay Staircases -/

section StreamingPartsAndStaircase

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- Reusable measurable `split` coordinate extraction from a subset `S` of parts. -/
def splitOfParts [DecidableEq H] (a b : H) (S : Set (Part H R))
    (hS : ∀ h : a ≠ b, Part.split (pairOf a b h) ∈ S) (x : (p : S) → p.1.Val) : ℝ :=
  if h : a = b then 1 / 2
  else
    let v : ℝ := x ⟨.split (pairOf a b h), hS h⟩
    if (refOrientation H (pairOf a b h)).1 = (a, b) then v else 1 - v

theorem measurable_splitOfParts [DecidableEq H] (a b : H) (S : Set (Part H R))
    (hS : ∀ h : a ≠ b, Part.split (pairOf a b h) ∈ S) :
    Measurable (splitOfParts a b S hS) := by
  unfold splitOfParts
  by_cases h : a = b
  · simp only [dite_eq_left h]; exact measurable_const
  · simp only [dite_eq_right h]
    have hp0 : Measurable fun x : (p : S) → p.1.Val =>
        (x ⟨.split (pairOf a b h), hS h⟩ : ℝ) := measurable_pi_apply _
    by_cases hp : (refOrientation H (pairOf a b h)).1 = (a, b)
    · simp only [ite_eq_left hp]; exact hp0
    · simp only [ite_eq_right hp]; exact measurable_const.sub hp0

theorem splitOfParts_eq [DecidableEq H] (a b : H) (d : Draw H R)
    (hswap : ∀ u v, d.split u v + d.split v u = 1) {S : Set (Part H R)}
    {hS : ∀ h : a ≠ b, Part.split (pairOf a b h) ∈ S} :
    splitOfParts a b S hS (fun p => d.part (refOrientation H) p.1) = d.split a b := by
  unfold splitOfParts
  by_cases h : a = b
  · subst h; simp only [↓reduceDIte]; linarith [hswap a a]
  · simp only [dite_eq_right h]
    rcases refOrientation_pairOf a b h with hp | hp
    · rw [ite_eq_left hp]
      change d.split (refOrientation H (pairOf a b h)).1.1
        (refOrientation H (pairOf a b h)).1.2 = d.split a b
      rw [hp]
    · have hne : (refOrientation H (pairOf a b h)).1 ≠ (a, b) := by
        rw [hp]; intro he; exact h (Prod.ext_iff.mp he).2
      rw [ite_eq_right hne]
      change 1 - d.split (refOrientation H (pairOf a b h)).1.1
        (refOrientation H (pairOf a b h)).1.2 = d.split a b
      rw [hp]; linarith [hswap a b]

/-- Parts determining `d.arrivesAtRx f i j s q` and `d.rxJitterCount j` (disjoint from
`rxJitterLevel j` and `hostPaused j` when `i ≠ j`). -/
def arrivesParts [DecidableEq H] (m : Told H R) (i j : H) : Set (Part H R) :=
  msgTimeParts m i j ∪
    ({.mediumStorm i, .channelStorm, .txJitterCount i, .txJitterLevel i,
      .jitterCount i j, .jitterLevel i j, .pktJitter i j, .rxJitterCount j} : Set (Part H R)) ∪
    (if h : i = j then ∅ else {.split (pairOf i j h)})

/-- Parts determining `d.reaches f i j s q` (note `hostPaused j ∉ reachesParts` when `i ≠ j`). -/
def reachesParts [DecidableEq H] (m : Told H R) (i j : H) : Set (Part H R) :=
  arrivesParts m i j ∪ {.rxJitterLevel j}

/-- Parts determining `d.observed f i j s q` (adds receiver `hostPaused j`). -/
def obsParts [DecidableEq H] (m : Told H R) (i j : H) : Set (Part H R) :=
  reachesParts m i j ∪ {.hostPaused j}

/-- All non-drop parts governing both `EpisodeLoss` and `d.observed` on link `(i, j)`. -/
def allNonDropParts [DecidableEq H] (m : Told H R) (i j : H) : Set (Part H R) :=
  obsParts m i j ∪ lossParts (R := R) i j

theorem arrivesParts_countable [DecidableEq H] (m : Told H R) (i j : H) :
    Countable (arrivesParts m i j) := by
  have hmsg : (msgTimeParts m i j).Countable := by
    unfold msgTimeParts; split_ifs
    · exact ((Set.finite_singleton _).insert _).countable
    · exact (((Set.finite_singleton _).insert _).insert _).countable
  have hmid : ({.mediumStorm i, .channelStorm, .txJitterCount i, .txJitterLevel i,
      .jitterCount i j, .jitterLevel i j, .pktJitter i j,
      .rxJitterCount j} : Set (Part H R)).Countable :=
    ((((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert
      _).insert _).countable
  have hsp : (if h : i = j then (∅ : Set (Part H R)) else {.split (pairOf i j h)}).Countable := by
    split_ifs; exact Set.countable_empty; exact Set.countable_singleton _
  exact ((hmsg.union hmid).union hsp).to_subtype

theorem reachesParts_countable [DecidableEq H] (m : Told H R) (i j : H) :
    Countable (reachesParts m i j) :=
  ((Set.countable_coe_iff.mp (arrivesParts_countable m i j)).union
    (Set.countable_singleton _)).to_subtype

theorem obsParts_countable [DecidableEq H] (m : Told H R) (i j : H) :
    Countable (obsParts m i j) :=
  ((Set.countable_coe_iff.mp (reachesParts_countable m i j)).union
    (Set.countable_singleton _)).to_subtype

theorem allNonDropParts_countable [DecidableEq H] (m : Told H R) (i j : H) :
    Countable (allNonDropParts m i j) :=
  ((Set.countable_coe_iff.mp (obsParts_countable m i j)).union
    ((((Set.finite_singleton _).insert _).insert _).insert _).countable).to_subtype

private theorem disjoint_arrivesParts_rxJitterLevel [DecidableEq H] (m : Told H R) (i j : H) :
    Disjoint (arrivesParts m i j) ({.rxJitterLevel j} : Set (Part H R)) := by
  rw [Set.disjoint_singleton_right]; intro h
  rcases h with (hm | hmid) | hsp
  · unfold msgTimeParts at hm; split_ifs at hm <;> simp at hm
  · simp at hmid
  · split_ifs at hsp <;> simp at hsp

theorem disjoint_reachesParts_hostPaused [DecidableEq H] (m : Told H R) {i j : H} (hij : i ≠ j) :
    Disjoint (reachesParts m i j) ({.hostPaused j} : Set (Part H R)) := by
  rw [Set.disjoint_singleton_right]; intro h
  rcases h with ((hm | hmid) | hsp) | hrl
  · unfold msgTimeParts at hm; split_ifs at hm <;> (simp at hm; exact hij hm.symm)
  · simp at hmid
  · split_ifs at hsp <;> simp at hsp
  · simp at hrl

theorem disjoint_obsParts_outage_stormLoss [DecidableEq H] (m : Told H R) (i j : H) :
    Disjoint (obsParts m i j) ({.outage i j, .stormLoss i j} : Set (Part H R)) := by
  rw [Set.disjoint_left]; intro p hp hl
  rcases hl with rfl | rfl <;>
  · rcases hp with (((hm | hmid) | hsp) | hrl) | hrx
    · unfold msgTimeParts at hm; split_ifs at hm <;> simp at hm
    · simp at hmid
    · split_ifs at hsp <;> simp at hsp
    · simp at hrl
    · simp at hrx

theorem disjoint_allNonDropParts_dropParts [DecidableEq H] (m : Told H R) (i j : H) :
    Disjoint (allNonDropParts m i j) (dropParts (R := R) i j) := by
  rw [Set.disjoint_left]; rintro p hp ⟨q, rfl⟩
  rcases hp with ((((hm | hmid) | hsp) | hrl) | hrx) | hl
  · unfold msgTimeParts at hm; split_ifs at hm <;> simp at hm
  · simp at hmid
  · split_ifs at hsp <;> simp at hsp
  · simp at hrl
  · simp at hrx
  · simp [lossParts] at hl

theorem mem_arrivesParts_split_sender [DecidableEq H] (m : Told H R) (i j : H)
    (h : i ≠ m.sender) : Part.split (pairOf i m.sender h) ∈ arrivesParts m i j :=
  Or.inl (Or.inl (by unfold msgTimeParts; simp [h]))

theorem mem_arrivesParts_split_ij [DecidableEq H] (m : Told H R) (i j : H)
    (h : i ≠ j) : Part.split (pairOf i j h) ∈ arrivesParts m i j :=
  Or.inr (by simp [h])

theorem mem_reachesParts_split_sender [DecidableEq H] (m : Told H R) (i j : H)
    (h : i ≠ m.sender) : Part.split (pairOf i m.sender h) ∈ reachesParts m i j :=
  Or.inl (mem_arrivesParts_split_sender m i j h)

/-- Measurable reconstruction of `d.arrivesAtRx f i j s q` from `arrivesParts m i j`. -/
def arrivesOfParts [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (s : Time) (q : ℕ) (x : (p : arrivesParts m i j) → p.1.Val) : Time :=
  let hp : Time → ℝ :=
    x ⟨.hostPaused i, Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp))⟩
  let lp : Time → ℝ :=
    x ⟨.linkPaused i j, Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp))⟩
  let lv : Time := leavesM hp s
  let rel : Time := releasedM hp lp s
  let spS : ℝ :=
    splitOfParts i m.sender (arrivesParts m i j) (mem_arrivesParts_split_sender m i j) x
  let spIJ : ℝ := splitOfParts i j (arrivesParts m i j) (mem_arrivesParts_split_ij m i j) x
  let ct : Time := lv + spS * f.roundTrip i m.sender
  let sb : ℝ := backlogM (x ⟨.mediumStorm i, Or.inl (Or.inr (by simp))⟩) lv
  let chb : ℝ := backlogM (x ⟨.channelStorm, Or.inl (Or.inr (by simp))⟩) ct
  let jScale : ℝ := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
    + (if 0 < chb then f.channelJitterFactor i j else 0)
  rel + f.stormCoupling i j * sb + f.channelCoupling i j * chb
    + redrawnM (x ⟨.txJitterCount i, Or.inl (Or.inr (by simp))⟩)
        (x ⟨.txJitterLevel i, Or.inl (Or.inr (by simp))⟩) lv
    + spIJ * f.roundTrip i j
    + jScale * redrawnM (x ⟨.jitterCount i j, Or.inl (Or.inr (by simp))⟩)
        (x ⟨.jitterLevel i j, Or.inl (Or.inr (by simp))⟩) rel
    + (x ⟨.pktJitter i j, Or.inl (Or.inr (by simp))⟩ : ℕ → ℝ) q

theorem measurable_arrivesOfParts [DecidableEq H] {m : Told H R} (f : Member m)
    (i j : H) (s : Time) (q : ℕ) : Measurable (arrivesOfParts f i j s q) := by
  unfold arrivesOfParts
  let S := arrivesParts m i j
  let T := (p : S) → p.1.Val
  have hhp : Measurable fun x : T => (x ⟨.hostPaused i, Or.inl (Or.inl (by
      unfold msgTimeParts; split_ifs <;> simp))⟩ : Time → ℝ) := measurable_pi_apply _
  have hlp : Measurable fun x : T => (x ⟨.linkPaused i j, Or.inl (Or.inl (by
      unfold msgTimeParts; split_ifs <;> simp))⟩ : Time → ℝ) := measurable_pi_apply _
  have hlv := measurable_leavesM_comp hhp (measurable_const (a := s))
  have hrel := measurable_releasedM_comp hhp hlp (measurable_const (a := s))
  have hspS := measurable_splitOfParts i m.sender S (mem_arrivesParts_split_sender m i j)
  have hspIJ := measurable_splitOfParts i j S (mem_arrivesParts_split_ij m i j)
  have hct := hlv.add (hspS.mul_const (f.roundTrip i m.sender))
  have hsb := measurable_backlogM_comp
    (measurable_pi_apply (⟨.mediumStorm i, Or.inl (Or.inr (by simp))⟩ : S)) hlv
  have hchb := measurable_backlogM_comp
    (measurable_pi_apply (⟨.channelStorm, Or.inl (Or.inr (by simp))⟩ : S)) hct
  have hjS : Measurable fun x : T =>
      (1 : ℝ) + (if 0 < backlogM (x ⟨.mediumStorm i, Or.inl (Or.inr (by simp))⟩) (leavesM _ s)
          then f.stormJitterFactor i j else 0)
        + (if 0 < backlogM (x ⟨.channelStorm, Or.inl (Or.inr (by simp))⟩) _
          then f.channelJitterFactor i j else 0) :=
    ((measurable_const (a := (1 : ℝ))).add
      (Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ))) hsb)
        (measurable_const (a := f.stormJitterFactor i j)) (measurable_const (a := (0 : ℝ))))).add
      (Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ))) hchb)
        (measurable_const (a := f.channelJitterFactor i j)) (measurable_const (a := (0 : ℝ))))
  have htx := measurable_redrawnM_comp
    (measurable_pi_apply (⟨.txJitterCount i, Or.inl (Or.inr (by simp))⟩ : S))
    (measurable_pi_apply (⟨.txJitterLevel i, Or.inl (Or.inr (by simp))⟩ : S)) hlv
  have hjit := measurable_redrawnM_comp
    (measurable_pi_apply (⟨.jitterCount i j, Or.inl (Or.inr (by simp))⟩ : S))
    (measurable_pi_apply (⟨.jitterLevel i j, Or.inl (Or.inr (by simp))⟩ : S)) hrel
  have hpkt : Measurable fun x : T =>
      (x ⟨.pktJitter i j, Or.inl (Or.inr (by simp))⟩ : ℕ → ℝ) q :=
    (measurable_pi_apply q).comp (measurable_pi_apply _)
  exact (((((hrel.add (hsb.const_mul (f.stormCoupling i j))).add
    (hchb.const_mul (f.channelCoupling i j))).add htx).add
    (hspIJ.mul_const (f.roundTrip i j))).add (hjS.mul hjit)).add hpkt

theorem arrivesOfParts_eq [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (s : Time) (q : ℕ) {d : Draw H R} (hd : d.Shaped f) :
    arrivesOfParts f i j s q (fun p => d.part (refOrientation H) p.1)
      = d.arrivesAtRx f i j s q := by
  dsimp only [arrivesOfParts, Draw.arrivesAtRx, Draw.channelTime, Draw.txJitter, Draw.jitter,
    redrawn, redrawnM]
  rw [splitOfParts_eq i m.sender d hd.split_swap, splitOfParts_eq i j d hd.split_swap]
  dsimp only [Draw.part]
  simp only [← shaped_leaves_eq_M hd i s, ← shaped_released_eq_M hd i j s,
    backlog_eq_backlogM (hd.mediumStorm_monotone i) (hd.mediumStorm_right i),
    backlog_eq_backlogM hd.channelStorm_monotone hd.channelStorm_right,
    valueAfter_eq (hd.txJitterCount_right i _), valueAfter_eq (hd.jitterCount_right i j _)]

/-- Measurable reconstruction of `d.reaches f i j s q` from `reachesParts m i j`. -/
def reachesOfParts [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (s : Time) (q : ℕ) (x : (p : reachesParts m i j) → p.1.Val) : Time :=
  let arr : Time := arrivesOfParts f i j s q (fun p => x ⟨p.1, Or.inl p.2⟩)
  arr + redrawnM (x ⟨.rxJitterCount j, Or.inl (Or.inl (Or.inr (by simp)))⟩)
    (x ⟨.rxJitterLevel j, Or.inr (by simp)⟩) arr

theorem measurable_reachesOfParts [DecidableEq H] {m : Told H R} (f : Member m)
    (i j : H) (s : Time) (q : ℕ) : Measurable (reachesOfParts f i j s q) := by
  unfold reachesOfParts
  have harr : Measurable fun x : (p : reachesParts m i j) → p.1.Val =>
      arrivesOfParts f i j s q (fun p => x ⟨p.1, Or.inl p.2⟩) :=
    (measurable_arrivesOfParts f i j s q).comp
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  exact harr.add (measurable_redrawnM_comp (measurable_pi_apply _) (measurable_pi_apply _) harr)

theorem reachesOfParts_eq [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (s : Time) (q : ℕ) {d : Draw H R} (hd : d.Shaped f) :
    reachesOfParts f i j s q (fun p => d.part (refOrientation H) p.1) = d.reaches f i j s q := by
  dsimp only [reachesOfParts, Draw.reaches, Draw.rxJitter, redrawn, redrawnM]
  rw [arrivesOfParts_eq f i j s q hd]
  dsimp only [Draw.part]
  rw [valueAfter_eq (hd.rxJitterCount_right j _)]

/-- Measurable reconstruction of `d.observed f i j s q` from `obsParts m i j`. -/
def observedOfParts [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (s : Time) (q : ℕ) (x : (p : obsParts m i j) → p.1.Val) : Time :=
  let rch : Time := reachesOfParts f i j s q (fun p => x ⟨p.1, Or.inl p.2⟩)
  rch + backlogM (x ⟨.hostPaused j, Or.inr (by simp)⟩) rch

theorem measurable_observedOfParts [DecidableEq H] {m : Told H R} (f : Member m)
    (i j : H) (s : Time) (q : ℕ) : Measurable (observedOfParts f i j s q) := by
  unfold observedOfParts
  have hrch : Measurable fun x : (p : obsParts m i j) → p.1.Val =>
      reachesOfParts f i j s q (fun p => x ⟨p.1, Or.inl p.2⟩) :=
    (measurable_reachesOfParts f i j s q).comp
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  exact hrch.add (measurable_backlogM_comp (measurable_pi_apply _) hrch)

theorem observedOfParts_eq [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (s : Time) (q : ℕ) {d : Draw H R} (hd : d.Shaped f) :
    observedOfParts f i j s q (fun p => d.part (refOrientation H) p.1) = d.observed f i j s q := by
  dsimp only [observedOfParts, Draw.observed]
  rw [reachesOfParts_eq f i j s q hd]
  dsimp only [Draw.part]
  rw [backlog_eq_backlogM (hd.hostPaused_monotone j) (hd.hostPaused_right j)]

/-- Staircase upper bound on the release backlog `d.released i j s - s = hostTx + linkPause`. -/
def releaseBacklogStaircaseBound {m : Told H R} {f : Member m} {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (E : ℝ → ℝ) (grid : ℕ) (B : ℝ) : ℝ :=
  staircaseStep grid
    (fun x => min ep.hostTx.load (ep.hostTx.longer E x))
    (scaledLonger 1 ep.linkPause E) B

theorem releaseBacklogStaircaseBound_nonneg {m : Told H R} {f : Member m} {i j : H}
    (ep : DelayEpisodeSpecs m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    (grid : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ releaseBacklogStaircaseBound ep E grid B :=
  staircaseStep_nonneg hB
    (fun _ hx => le_min ep.hostTx_valid.load_nonneg (ep.hostTx_valid.longer_nonneg hE hx))
    (fun _ hx => scaledLonger_nonneg ep.linkPause_valid hE hx)

/-- **Staircase convolution bound on release backlog** `d.released i j s - s`:
convolves `hostPaused i` and `linkPaused i j` with zero budget-splitting loss. -/
theorem streaming_released_sub_gt_staircase_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {grid : ℕ} (hgrid : 0 < grid) (s : Time) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | B < (D ω).released i j s - s}
      ≤ ENNReal.ofReal (releaseBacklogStaircaseBound ep E grid B) := by
  have _ := hD.prob
  have hX1 : EpisodeProcess ep.hostTx.rate ep.hostTx.law (fun ω => (D ω).hostPaused i) P := by
    rw [ep.hostTx_rate, ep.hostTx_law]; exact episodeProcess_hostPaused hD i
  have hX2 : EpisodeProcess ep.linkPause.rate ep.linkPause.law
      (fun ω => (D ω).linkPaused i j) P := by
    rw [ep.linkPause_rate, ep.linkPause_law]; exact episodeProcess_linkPaused hD i j
  have hU_aem : AEMeasurable (fun ω => backlogM ((D ω).hostPaused i) s) P :=
    hX1.aemeasurable_backlogM s
  have hτ_aem : AEMeasurable (fun ω => leavesM ((D ω).hostPaused i) s) P :=
    (measurable_leavesM_comp measurable_id measurable_const).comp_aemeasurable
      (hD.hostPaused_law i).aemeasurable_path
  have hind : IndepFun (fun ω => (backlogM ((D ω).hostPaused i) s,
      leavesM ((D ω).hostPaused i) s)) (fun ω => (D ω).linkPaused i j) P :=
    indepFun_parts_of_disjoint hD (refOrientation H)
      (by simp : Disjoint ({Part.hostPaused (R := R) i} : Set (Part H R)) {.linkPaused i j})
      (φ₁ := fun x => (backlogM (x ⟨.hostPaused i, by simp⟩) s,
        leavesM (x ⟨.hostPaused i, by simp⟩) s))
      (φ₂ := fun x => (x ⟨.linkPaused i j, by simp⟩ : Time → ℝ))
      ((measurable_backlogM_comp (measurable_pi_apply _) measurable_const).prodMk
        (measurable_leavesM_comp (measurable_pi_apply _) measurable_const))
      (measurable_pi_apply _)
  have hU_le : ∀ x, 0 ≤ x → P {ω | x < backlogM ((D ω).hostPaused i) s}
      ≤ ENNReal.ofReal (min ep.hostTx.load (ep.hostTx.longer E x)) := fun x hx => by
    rw [ENNReal.ofReal_min]
    refine le_min ?_ (ep.hostTx_valid.measure_gt_le hE hX1 s hx)
    exact (measure_mono fun ω hω => lt_of_le_of_lt hx hω).trans
      (ep.hostTx_valid.measure_pos_le hX1 s)
  have heq : {ω | B < (D ω).released i j s - s}
      = {ω | B < backlogM ((D ω).hostPaused i) s
          + 1 * backlogM ((D ω).linkPaused i j) (leavesM ((D ω).hostPaused i) s)} := by
    ext ω
    have hrel := shaped_released_eq_M (hD.shaped ω) i j s
    simp only [Set.mem_ofPred_eq, one_mul]
    rw [hrel]; unfold releasedM leavesM
    constructor <;> intro h <;> linarith
  rw [heq]
  exact measure_add_scaled_backlogM_gt_le hgrid ep.linkPause_valid hE hX2
    (hD.linkPaused_law i j).aemeasurable_path hU_aem hτ_aem hind
    (fun _ hx => le_min ep.hostTx_valid.load_nonneg (ep.hostTx_valid.longer_nonneg hE hx))
    hU_le zero_le_one hB

/-- 3-stage staircase tail (`hostTx + linkPause + c_st * mediumStorm`). -/
def threeEpTail {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (E : ℝ → ℝ) (grid : ℕ) (B : ℝ) : ℝ :=
  staircaseStep grid (releaseBacklogStaircaseBound ep E grid)
    (scaledLonger (f.stormCoupling i j) ep.mediumStorm E) B

/-- 4-stage staircase tail (`hostTx + linkPause + c_st * mediumStorm + c_ch * channelStorm`). -/
def fourEpTail {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (E : ℝ → ℝ) (grid : ℕ) (B : ℝ) : ℝ :=
  staircaseStep grid (threeEpTail f ep E grid)
    (scaledLonger (f.channelCoupling i j) ep.channelStorm E) B

/-- 5-stage causal staircase convolution bound on the sum of all 5 delay-adding episode backlogs
(`hostTx + linkPause + c_st * mediumStorm + c_ch * channelStorm + hostRx`). -/
def fiveEpisodeStaircaseBound {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (E : ℝ → ℝ) (grid : ℕ) (B : ℝ) : ℝ :=
  staircaseStep grid (fourEpTail f ep E grid) (scaledLonger 1 ep.hostRx E) B

private theorem threeEpTail_nonneg {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    (grid : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ threeEpTail f ep E grid B :=
  staircaseStep_nonneg hB (fun _ hx => releaseBacklogStaircaseBound_nonneg ep hE grid hx)
    (fun _ hy => scaledLonger_nonneg ep.mediumStorm_valid hE hy)

private theorem fourEpTail_nonneg {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    (grid : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ fourEpTail f ep E grid B :=
  staircaseStep_nonneg hB (fun _ hx => threeEpTail_nonneg f ep hE grid hx)
    (fun _ hy => scaledLonger_nonneg ep.channelStorm_valid hE hy)

theorem fiveEpisodeStaircaseBound_nonneg {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    (grid : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ fiveEpisodeStaircaseBound f ep E grid B :=
  staircaseStep_nonneg hB (fun _ hx => fourEpTail_nonneg f ep hE grid hx)
    (fun _ hy => scaledLonger_nonneg ep.hostRx_valid hE hy)

/-- Closed-form single-attempt observed-delay bound combining the 5-stage episode staircase with
4 jitter tails `jb`. -/
def obsDelayStaircaseBound {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (jb : JitterTailBounds m f i j)
    (E : ℝ → ℝ) (grid : ℕ) (B_ep b_tx b_own b_pkt b_rx : ℝ) : ℝ :=
  fiveEpisodeStaircaseBound f ep E grid B_ep
    + jb.txTail b_tx + jb.ownTail (b_own / maxJitterScale f i j)
    + jb.pktTail b_pkt + jb.rxTail b_rx

theorem obsDelayStaircaseBound_nonneg {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (jb : JitterTailBounds m f i j)
    {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) (grid : ℕ)
    {B_ep b_tx b_own b_pkt b_rx : ℝ} (hB : 0 ≤ B_ep) (htx : 0 ≤ b_tx)
    (hown : 0 ≤ b_own) (hpkt : 0 ≤ b_pkt) (hrx : 0 ≤ b_rx) :
    0 ≤ obsDelayStaircaseBound f ep jb E grid B_ep b_tx b_own b_pkt b_rx := by
  unfold obsDelayStaircaseBound
  have h1 := fiveEpisodeStaircaseBound_nonneg f ep hE grid hB
  have h2 := jb.tx_nonneg _ htx
  have h3 := jb.own_nonneg _ (div_nonneg hown (maxJitterScale_pos f i j).le)
  have h4 := jb.pkt_nonneg _ hpkt
  have h5 := jb.rx_nonneg _ hrx
  linarith

/-- Sum of the first 3 delay-adding episode backlogs (`hostTx`, `linkPause`, `mediumStorm`). -/
private def threeEpSum {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time) : ℝ :=
  backlogM (d.hostPaused i) s
    + 1 * backlogM (d.linkPaused i j) (leavesM (d.hostPaused i) s)
    + f.stormCoupling i j * backlogM (d.mediumStorm i) (leavesM (d.hostPaused i) s)

/-- Sum of the first 4 delay-adding episode backlogs (up to kernel arrival). -/
private def fourEpSum {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time) : ℝ :=
  threeEpSum f d i j s
    + f.channelCoupling i j * backlogM d.channelStorm (d.channelTime f i s)

private theorem measure_threeEpSum_gt_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {grid : ℕ} (hgrid : 0 < grid) (s : Time) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | B < threeEpSum f (D ω) i j s} ≤ ENNReal.ofReal (threeEpTail f ep E grid B) := by
  have _ := hD.prob
  let o := refOrientation H
  let U2 : Ω → ℝ := fun ω =>
    backlogM ((D ω).hostPaused i) s
      + 1 * backlogM ((D ω).linkPaused i j) (leavesM ((D ω).hostPaused i) s)
  have hX3 : EpisodeProcess ep.mediumStorm.rate ep.mediumStorm.law
      (fun ω => (D ω).mediumStorm i) P := by
    rw [ep.mediumStorm_rate, ep.mediumStorm_law]; exact episodeProcess_mediumStorm hD i
  have hlv_aem : AEMeasurable (fun ω => leavesM ((D ω).hostPaused i) s) P :=
    ((measurable_leavesM_comp measurable_id measurable_const).comp_aemeasurable
      (hD.hostPaused_law i).aemeasurable_path).congr (ae_of_all _ fun _ => rfl)
  let S2 : Set (Part H R) := {.hostPaused i, .linkPaused i j}
  have _ : Countable S2 := (((Set.finite_singleton _).insert _).countable).to_subtype
  have hhp2 : Measurable fun y : (p : S2) → p.1.Val =>
      (y ⟨.hostPaused i, by simp [S2]⟩ : Time → ℝ) := measurable_pi_apply _
  have hlp2 : Measurable fun y : (p : S2) → p.1.Val =>
      (y ⟨.linkPaused i j, by simp [S2]⟩ : Time → ℝ) := measurable_pi_apply _
  have hlv2 := measurable_leavesM_comp hhp2 (measurable_const (a := s))
  let φU2 : ((p : S2) → p.1.Val) → ℝ := fun y =>
    backlogM (y ⟨.hostPaused i, by simp [S2]⟩) s
      + 1 * backlogM (y ⟨.linkPaused i j, by simp [S2]⟩)
          (leavesM (y ⟨.hostPaused i, by simp [S2]⟩) s)
  have hφU2_m : Measurable φU2 :=
    (measurable_backlogM_comp hhp2 measurable_const).add
      (measurable_const.mul (measurable_backlogM_comp hlp2 hlv2))
  have hpi2 : AEMeasurable (fun ω (p : S2) => (D ω).part o p.1) P :=
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD o p.1
  have hU2_aem : AEMeasurable U2 P :=
    (hφU2_m.comp_aemeasurable hpi2).congr (ae_of_all _ fun _ => rfl)
  have hU2_le : ∀ x, 0 ≤ x → P {ω | x < U2 ω}
      ≤ ENNReal.ofReal (releaseBacklogStaircaseBound ep E grid x) := fun x hx => by
    have heq : {ω | x < U2 ω} = {ω | x < (D ω).released i j s - s} := by
      ext ω; have hrel := shaped_released_eq_M (hD.shaped ω) i j s
      simp only [Set.mem_ofPred_eq, U2, one_mul]; rw [hrel]; unfold releasedM leavesM
      constructor <;> intro h <;> linarith
    rw [heq]; exact streaming_released_sub_gt_staircase_le hD ep hE hgrid s hx
  have hind : IndepFun (fun ω => (U2 ω, leavesM ((D ω).hostPaused i) s))
      (fun ω => (D ω).mediumStorm i) P :=
    (indepFun_parts_of_disjoint hD o (by rw [Set.disjoint_singleton_right]; simp [S2])
      (φ₁ := fun y => (φU2 y, leavesM (y ⟨.hostPaused i, by simp [S2]⟩) s))
      (φ₂ := fun y : (p : ({.mediumStorm i} : Set (Part H R))) → p.1.Val =>
        (y ⟨.mediumStorm i, by simp⟩ : Time → ℝ))
      (hφU2_m.prodMk hlv2) (measurable_pi_apply _)).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  exact measure_add_scaled_backlogM_gt_le hgrid ep.mediumStorm_valid hE hX3
    (hD.mediumStorm_law i).aemeasurable_path hU2_aem hlv_aem hind
    (fun _ hx => releaseBacklogStaircaseBound_nonneg ep hE grid hx) hU2_le
    (f.stormCoupling_nonneg i j) hB

private theorem measure_fourEpSum_gt_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {grid : ℕ} (hgrid : 0 < grid) (s : Time) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | B < fourEpSum f (D ω) i j s} ≤ ENNReal.ofReal (fourEpTail f ep E grid B) := by
  have _ := hD.prob
  let o := refOrientation H
  have hX4 : EpisodeProcess ep.channelStorm.rate ep.channelStorm.law
      (fun ω => (D ω).channelStorm) P := by
    rw [ep.channelStorm_rate, ep.channelStorm_law]; exact episodeProcess_channelStorm hD
  let S3 : Set (Part H R) := msgTimeParts m i j ∪ {.mediumStorm i}
  have hdisj : Disjoint S3 ({.channelStorm} : Set (Part H R)) := by
    rw [Set.disjoint_singleton_right]; intro h; rcases h with hm | hs
    · unfold msgTimeParts at hm; split_ifs at hm <;> simp at hm
    · simp at hs
  have hspS3 : ∀ h : i ≠ m.sender, Part.split (pairOf i m.sender h) ∈ S3 :=
    fun h => Or.inl (by unfold msgTimeParts; simp [h])
  have hhp3 : Measurable fun y : (p : S3) → p.1.Val =>
      (y ⟨.hostPaused i, Or.inl (by unfold msgTimeParts; split_ifs <;> simp)⟩ : Time → ℝ) :=
    measurable_pi_apply _
  have hlp3 : Measurable fun y : (p : S3) → p.1.Val =>
      (y ⟨.linkPaused i j, Or.inl (by unfold msgTimeParts; split_ifs <;> simp)⟩ : Time → ℝ) :=
    measurable_pi_apply _
  have hms3 : Measurable fun y : (p : S3) → p.1.Val =>
      (y ⟨.mediumStorm i, Or.inr (by simp)⟩ : Time → ℝ) := measurable_pi_apply _
  have hlv3 := measurable_leavesM_comp hhp3 (measurable_const (a := s))
  have hsp3 := measurable_splitOfParts i m.sender S3 hspS3
  let φU3 : ((p : S3) → p.1.Val) → ℝ := fun y =>
    backlogM (y ⟨.hostPaused i, Or.inl (by unfold msgTimeParts; split_ifs <;> simp)⟩) s
      + 1 * backlogM (y ⟨.linkPaused i j, Or.inl (by unfold msgTimeParts; split_ifs <;> simp)⟩)
          (leavesM (y ⟨.hostPaused i, Or.inl (by unfold msgTimeParts; split_ifs <;> simp)⟩) s)
      + f.stormCoupling i j * backlogM (y ⟨.mediumStorm i, Or.inr (by simp)⟩)
          (leavesM (y ⟨.hostPaused i, Or.inl (by unfold msgTimeParts; split_ifs <;> simp)⟩) s)
  let φct : ((p : S3) → p.1.Val) → Time := fun y =>
    leavesM (y ⟨.hostPaused i, Or.inl (by unfold msgTimeParts; split_ifs <;> simp)⟩) s
      + splitOfParts i m.sender S3 hspS3 y * f.roundTrip i m.sender
  have hφU3_m : Measurable φU3 :=
    ((measurable_backlogM_comp hhp3 measurable_const).add
      (measurable_const.mul (measurable_backlogM_comp hlp3 hlv3))).add
      (measurable_const.mul (measurable_backlogM_comp hms3 hlv3))
  have hφct_m : Measurable φct := hlv3.add (hsp3.mul_const (f.roundTrip i m.sender))
  have hS3_cnt : Countable S3 := by
    have hm : (msgTimeParts m i j).Countable := by
      unfold msgTimeParts; split_ifs
      · exact ((Set.finite_singleton _).insert _).countable
      · exact (((Set.finite_singleton _).insert _).insert _).countable
    exact (hm.union (Set.countable_singleton _)).to_subtype
  have hpi : AEMeasurable (fun ω (p : S3) => (D ω).part o p.1) P :=
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD o p.1
  have hU3_aem : AEMeasurable (fun ω => threeEpSum f (D ω) i j s) P :=
    (hφU3_m.comp_aemeasurable hpi).congr (ae_of_all _ fun _ => rfl)
  have hct_aem : AEMeasurable (fun ω => (D ω).channelTime f i s) P :=
    (hφct_m.comp_aemeasurable hpi).congr (ae_of_all _ fun ω => by
      dsimp only [Function.comp_apply, φct, Draw.channelTime]
      rw [splitOfParts_eq i m.sender (D ω) (hD.split_swap ω),
        shaped_leaves_eq_M (hD.shaped ω) i s]
      rfl)
  have hind : IndepFun (fun ω => (threeEpSum f (D ω) i j s, (D ω).channelTime f i s))
      (fun ω => (D ω).channelStorm) P :=
    (indepFun_parts_of_disjoint hD o hdisj (φ₁ := fun y => (φU3 y, φct y))
      (φ₂ := fun y : (p : ({.channelStorm} : Set (Part H R))) → p.1.Val =>
        (y ⟨.channelStorm, by simp⟩ : Time → ℝ))
      (hφU3_m.prodMk hφct_m) (measurable_pi_apply _)).congr
      (ae_of_all _ fun ω => Prod.ext rfl (by
        dsimp only [φct, Draw.channelTime]
        rw [splitOfParts_eq i m.sender (D ω) (hD.split_swap ω),
          shaped_leaves_eq_M (hD.shaped ω) i s]
        rfl))
      (ae_of_all _ fun _ => rfl)
  exact measure_add_scaled_backlogM_gt_le hgrid ep.channelStorm_valid hE hX4
    hD.channelStorm_law.aemeasurable_path hU3_aem hct_aem hind
    (fun _ hx => threeEpTail_nonneg f ep hE grid hx)
    (fun _ hx => measure_threeEpSum_gt_le hD ep hE hgrid s hx)
    (f.channelCoupling_nonneg i j) hB

private theorem measure_fiveEpSum_gt_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H} (hij : i ≠ j)
    (ep : DelayEpisodeSpecs m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {grid : ℕ} (hgrid : 0 < grid) (s : Time) (q : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | B < fourEpSum f (D ω) i j s
        + 1 * backlogM ((D ω).hostPaused j) ((D ω).reaches f i j s q)}
      ≤ ENNReal.ofReal (fiveEpisodeStaircaseBound f ep E grid B) := by
  have _ := hD.prob
  let o := refOrientation H
  have hX5 : EpisodeProcess ep.hostRx.rate ep.hostRx.law (fun ω => (D ω).hostPaused j) P := by
    rw [ep.hostRx_rate, ep.hostRx_law]; exact episodeProcess_hostPaused hD j
  let S4 := reachesParts m i j
  have _ := reachesParts_countable m i j
  have hhp4 : Measurable fun y : (p : S4) → p.1.Val =>
      (y ⟨.hostPaused i, Or.inl (Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp)))⟩ :
        Time → ℝ) := measurable_pi_apply _
  have hlp4 : Measurable fun y : (p : S4) → p.1.Val =>
      (y ⟨.linkPaused i j, Or.inl (Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp)))⟩ :
        Time → ℝ) := measurable_pi_apply _
  have hms4 : Measurable fun y : (p : S4) → p.1.Val =>
      (y ⟨.mediumStorm i, Or.inl (Or.inl (Or.inr (by simp)))⟩ : Time → ℝ) := measurable_pi_apply _
  have hcs4 : Measurable fun y : (p : S4) → p.1.Val =>
      (y ⟨.channelStorm, Or.inl (Or.inl (Or.inr (by simp)))⟩ : Time → ℝ) := measurable_pi_apply _
  have hlv4 := measurable_leavesM_comp hhp4 (measurable_const (a := s))
  have hsp4 := measurable_splitOfParts i m.sender S4 (mem_reachesParts_split_sender m i j)
  have hct4 := hlv4.add (hsp4.mul_const (f.roundTrip i m.sender))
  let fourOf : ((p : S4) → p.1.Val) → ℝ := fun y =>
    let hp : Time → ℝ :=
      y ⟨.hostPaused i, Or.inl (Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp)))⟩
    let lp : Time → ℝ :=
      y ⟨.linkPaused i j, Or.inl (Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp)))⟩
    let lv : Time := leavesM hp s
    backlogM hp s + 1 * backlogM lp lv
      + f.stormCoupling i j * backlogM (y ⟨.mediumStorm i, Or.inl (Or.inl (Or.inr (by simp)))⟩) lv
      + f.channelCoupling i j * backlogM (y ⟨.channelStorm, Or.inl (Or.inl (Or.inr (by simp)))⟩)
          (lv + splitOfParts i m.sender S4 (mem_reachesParts_split_sender m i j) y
              * f.roundTrip i m.sender)
  have hfour_m : Measurable fourOf :=
    (((measurable_backlogM_comp hhp4 measurable_const).add
      (measurable_const.mul (measurable_backlogM_comp hlp4 hlv4))).add
      (measurable_const.mul (measurable_backlogM_comp hms4 hlv4))).add
      (measurable_const.mul (measurable_backlogM_comp hcs4 hct4))
  have hfour_eq : ∀ ω, fourOf (fun p => (D ω).part o p.1) = fourEpSum f (D ω) i j s := fun ω => by
    dsimp only [fourOf, fourEpSum, threeEpSum, Draw.channelTime]
    rw [splitOfParts_eq i m.sender (D ω) (hD.split_swap ω),
      shaped_leaves_eq_M (hD.shaped ω) i s]
    rfl
  have hpi : AEMeasurable (fun ω (p : S4) => (D ω).part o p.1) P :=
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD o p.1
  have hU4_aem : AEMeasurable (fun ω => fourEpSum f (D ω) i j s) P :=
    (hfour_m.comp_aemeasurable hpi).congr (ae_of_all _ hfour_eq)
  have hreach_aem : AEMeasurable (fun ω => (D ω).reaches f i j s q) P :=
    ((measurable_reachesOfParts f i j s q).comp_aemeasurable hpi).congr
      (ae_of_all _ fun ω => reachesOfParts_eq f i j s q (hD.shaped ω))
  have hind : IndepFun (fun ω => (fourEpSum f (D ω) i j s, (D ω).reaches f i j s q))
      (fun ω => (D ω).hostPaused j) P :=
    (indepFun_parts_of_disjoint hD o (disjoint_reachesParts_hostPaused m hij)
      (φ₁ := fun y => (fourOf y, reachesOfParts f i j s q y))
      (φ₂ := fun y : (p : ({.hostPaused j} : Set (Part H R))) → p.1.Val =>
        (y ⟨.hostPaused j, by simp⟩ : Time → ℝ))
      (hfour_m.prodMk (measurable_reachesOfParts f i j s q))
      (measurable_pi_apply _)).congr
      (ae_of_all _ fun ω => Prod.ext (hfour_eq ω) (reachesOfParts_eq f i j s q (hD.shaped ω)))
      (ae_of_all _ fun _ => rfl)
  exact measure_add_scaled_backlogM_gt_le hgrid ep.hostRx_valid hE hX5
    (hD.hostPaused_law j).aemeasurable_path hU4_aem hreach_aem hind
    (fun _ hx => fourEpTail_nonneg f ep hE grid hx)
    (fun _ hx => measure_fourEpSum_gt_le hD ep hE hgrid s hx) zero_le_one hB

private theorem measure_fourJitters_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (jb : JitterTailBounds m f i j) (s : Time) (q : ℕ) {b_tx b_own b_pkt b_rx : ℝ}
    (htx : 0 ≤ b_tx) (hown : 0 ≤ b_own) (hpkt : 0 ≤ b_pkt) (hrx : 0 ≤ b_rx) :
    P {ω | b_tx < (D ω).txJitter i ((D ω).leaves i s)} ≤ ENNReal.ofReal (jb.txTail b_tx)
      ∧ P {ω | b_own / maxJitterScale f i j < (D ω).jitter i j ((D ω).released i j s)}
          ≤ ENNReal.ofReal (jb.ownTail (b_own / maxJitterScale f i j))
      ∧ P {ω | b_pkt < (D ω).pktJitter i j q} ≤ ENNReal.ofReal (jb.pktTail b_pkt)
      ∧ P {ω | b_rx < (D ω).rxJitter j ((D ω).arrivesAtRx f i j s q)}
          ≤ ENNReal.ofReal (jb.rxTail b_rx) := by
  have _ := hD.prob
  have _ := f.txJitterLaw_prob i
  have _ := f.jitterLaw_prob i j
  have _ := f.pktJitterLaw_prob i j
  have _ := f.rxJitterLaw_prob j
  let o := refOrientation H
  have hlv_aem : AEMeasurable (fun ω => (D ω).leaves i s) P :=
    ((measurable_leavesM_comp measurable_id measurable_const).comp_aemeasurable
      (hD.hostPaused_law i).aemeasurable_path).congr
      (ae_of_all _ fun ω => (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hind : IndepFun (fun ω => ((D ω).txJitterCount i, (D ω).leaves i s))
        (fun ω => (D ω).txJitterLevel i) P :=
      (indepFun_parts_of_disjoint hD o
        (by rw [Set.disjoint_singleton_right]; simp :
          Disjoint ({.txJitterCount i, .hostPaused i} : Set (Part H R)) {.txJitterLevel i})
        (φ₁ := fun x => (x ⟨.txJitterCount i, by simp⟩, leavesM (x ⟨.hostPaused i, by simp⟩) s))
        (φ₂ := fun x => (x ⟨.txJitterLevel i, by simp⟩ : ℤ → ℝ))
        ((measurable_pi_apply _).prodMk (measurable_leavesM_comp (measurable_pi_apply _)
          measurable_const)) (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext rfl (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
        (ae_of_all _ fun _ => rfl)
    exact (measure_redrawn_mem_eq_of_indep (hD.txJitterCount_law i).aemeasurable_path hlv_aem
      (fun ω t => (hD.shaped ω).txJitterCount_right i t) (hD.txJitterLevel_law i) hind
      measurableSet_Ioi).le.trans (jb.tx_le _ htx)
  · have hrel_aem : AEMeasurable (fun ω => (D ω).released i j s) P :=
      ((measurable_releasedM_comp measurable_fst measurable_snd measurable_const).comp_aemeasurable
        ((hD.hostPaused_law i).aemeasurable_path.prodMk
          (hD.linkPaused_law i j).aemeasurable_path)).congr
        (ae_of_all _ fun ω => (shaped_released_eq_M (hD.shaped ω) i j s).symm)
    have hind : IndepFun (fun ω => ((D ω).jitterCount i j, (D ω).released i j s))
        (fun ω => (D ω).jitterLevel i j) P :=
      (indepFun_parts_of_disjoint hD o
        (by rw [Set.disjoint_singleton_right]; simp :
          Disjoint ({.jitterCount i j, .hostPaused i, .linkPaused i j} : Set (Part H R))
            {.jitterLevel i j})
        (φ₁ := fun x => (x ⟨.jitterCount i j, by simp⟩,
          releasedM (x ⟨.hostPaused i, by simp⟩) (x ⟨.linkPaused i j, by simp⟩) s))
        (φ₂ := fun x => (x ⟨.jitterLevel i j, by simp⟩ : ℤ → ℝ))
        ((measurable_pi_apply _).prodMk (measurable_releasedM_comp (measurable_pi_apply _)
          (measurable_pi_apply _) measurable_const)) (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext rfl (shaped_released_eq_M (hD.shaped ω) i j s).symm)
        (ae_of_all _ fun _ => rfl)
    exact (measure_redrawn_mem_eq_of_indep (hD.jitterCount_law i j).aemeasurable_path hrel_aem
      (fun ω t => (hD.shaped ω).jitterCount_right i j t) (hD.jitterLevel_law i j) hind
      measurableSet_Ioi).le.trans (jb.own_le _ (div_nonneg hown (maxJitterScale_pos f i j).le))
  · have hlaw := hD.pktJitter_law i j
    have heq : P {ω | b_pkt < (D ω).pktJitter i j q} = (f.pktJitterLaw i j) (Set.Ioi b_pkt) := by
      change P ((fun ω => (D ω).pktJitter i j) ⁻¹' ((fun g : ℕ → ℝ => g q) ⁻¹' Set.Ioi b_pkt)) = _
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        (measurable_pi_apply q measurableSet_Ioi), hlaw.map_eq,
        (measurePreserving_eval_infinitePi (fun _ : ℕ => f.pktJitterLaw i j) q).measure_preimage
          measurableSet_Ioi.nullMeasurableSet]
    exact heq.le.trans (jb.pkt_le _ hpkt)
  · have _ := arrivesParts_countable m i j
    have harr_aem : AEMeasurable (fun ω => (D ω).arrivesAtRx f i j s q) P :=
      ((measurable_arrivesOfParts f i j s q).comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD o p.1)).congr
        (ae_of_all _ fun ω => arrivesOfParts_eq f i j s q (hD.shaped ω))
    have hind : IndepFun (fun ω => ((D ω).rxJitterCount j, (D ω).arrivesAtRx f i j s q))
        (fun ω => (D ω).rxJitterLevel j) P :=
      (indepFun_parts_of_disjoint hD o (disjoint_arrivesParts_rxJitterLevel m i j)
        (φ₁ := fun x => (x ⟨.rxJitterCount j, Or.inl (Or.inr (by simp))⟩,
          arrivesOfParts f i j s q x))
        (φ₂ := fun x => (x ⟨.rxJitterLevel j, by simp⟩ : ℤ → ℝ))
        ((measurable_pi_apply _).prodMk (measurable_arrivesOfParts f i j s q))
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext rfl (arrivesOfParts_eq f i j s q (hD.shaped ω)))
        (ae_of_all _ fun _ => rfl)
    exact (measure_redrawn_mem_eq_of_indep (hD.rxJitterCount_law j).aemeasurable_path harr_aem
      (fun ω t => (hD.shaped ω).rxJitterCount_right j t) (hD.rxJitterLevel_law j) hind
      measurableSet_Ioi).le.trans (jb.rx_le _ hrx)

/-- **5-stage staircase convolution bound on single-attempt userspace-observed delay** (`i ≠ j`):
convolves all 5 causally independent episode backlogs (`hostTx`, `linkPause`, `mediumStorm`,
`channelStorm`, `hostRx`) without splitting the episode delay budget `B_ep`, and adds only the
4 jitter tails. -/
theorem streaming_observed_delay_staircase_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H} (hij : i ≠ j)
    (ep : DelayEpisodeSpecs m f i j) (jb : JitterTailBounds m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {grid : ℕ} (hgrid : 0 < grid)
    (s : Time) (q : ℕ) {Δ B_ep b_tx b_own b_pkt b_rx : ℝ}
    (hB : 0 ≤ B_ep) (htx : 0 ≤ b_tx) (hown : 0 ≤ b_own) (hpkt : 0 ≤ b_pkt) (hrx : 0 ≤ b_rx)
    (hsum : B_ep + b_tx + b_own + b_pkt + b_rx + f.roundTrip i j ≤ Δ) :
    P {ω | observedDelayExceeds f (D ω) i j s q Δ}
      ≤ ENNReal.ofReal (obsDelayStaircaseBound f ep jb E grid B_ep b_tx b_own b_pkt b_rx) := by
  let E_ep : Set Ω := {ω | B_ep < fourEpSum f (D ω) i j s
    + 1 * backlogM ((D ω).hostPaused j) ((D ω).reaches f i j s q)}
  let E_tx : Set Ω := {ω | b_tx < (D ω).txJitter i ((D ω).leaves i s)}
  let E_own : Set Ω :=
    {ω | b_own / maxJitterScale f i j < (D ω).jitter i j ((D ω).released i j s)}
  let E_pkt : Set Ω := {ω | b_pkt < (D ω).pktJitter i j q}
  let E_rx : Set Ω := {ω | b_rx < (D ω).rxJitter j ((D ω).arrivesAtRx f i j s q)}
  have hcover : {ω | observedDelayExceeds f (D ω) i j s q Δ}
      ⊆ (((E_ep ∪ E_tx) ∪ E_own) ∪ E_pkt) ∪ E_rx := by
    intro ω hω
    change Δ < (D ω).observed f i j s q - s at hω
    by_contra hnot
    simp only [Set.mem_union, not_or, E_ep, E_tx, E_own, E_pkt, E_rx, Set.mem_ofPred_eq,
      not_lt] at hnot
    rcases hnot with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have hd := hD.shaped ω
    have hobs := observed_sub_eq_reaches_add f (D ω) i j s q
    have hdec := reaches_sub_eq_decomp f (D ω) i j s q
    dsimp only at hdec
    rw [backlog_eq_backlogM (hd.hostPaused_monotone j) (hd.hostPaused_right j)] at hobs
    have hlv := shaped_leaves_eq_M hd i s
    rw [backlog_eq_backlogM (hd.hostPaused_monotone i) (hd.hostPaused_right i),
      backlog_eq_backlogM (hd.linkPaused_monotone i j) (hd.linkPaused_right i j),
      backlog_eq_backlogM (hd.mediumStorm_monotone i) (hd.mediumStorm_right i),
      backlog_eq_backlogM hd.channelStorm_monotone hd.channelStorm_right, hlv] at hdec
    rw [hlv] at h2
    have hsp : (D ω).split i j * f.roundTrip i j ≤ f.roundTrip i j := by
      nlinarith [(hd.split_mem i j).2, f.roundTrip_pos i j]
    have hjS_le : 1 + (if 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) s)
          then f.stormJitterFactor i j else 0)
        + (if 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)
          then f.channelJitterFactor i j else 0) ≤ maxJitterScale f i j := by
      unfold maxJitterScale
      have ha : (if 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) s)
          then f.stormJitterFactor i j else 0) ≤ f.stormJitterFactor i j := by
        split_ifs; exact le_rfl; exact f.stormJitterFactor_nonneg i j
      have hc : (if 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)
          then f.channelJitterFactor i j else 0) ≤ f.channelJitterFactor i j := by
        split_ifs; exact le_rfl; exact f.channelJitterFactor_nonneg i j
      linarith
    have hjit_le : (1 + (if 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) s)
          then f.stormJitterFactor i j else 0)
        + (if 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)
          then f.channelJitterFactor i j else 0)) * (D ω).jitter i j ((D ω).released i j s)
        ≤ b_own := by
      have hsc := maxJitterScale_pos f i j
      have hmul : maxJitterScale f i j * (D ω).jitter i j ((D ω).released i j s) ≤ b_own := by
        have := mul_le_mul_of_nonneg_left h3 hsc.le; rwa [mul_div_cancel₀ _ hsc.ne'] at this
      exact (mul_le_mul_of_nonneg_right hjS_le (hd.jitterLevel_nonneg i j _)).trans hmul
    unfold fourEpSum threeEpSum at h1; linarith
  have hU5 := measure_fiveEpSum_gt_le hD hij ep hE hgrid s q hB
  obtain ⟨hEtx, hEown, hEpkt, hErx⟩ := measure_fourJitters_le hD jb s q htx hown hpkt hrx
  have h1n := fiveEpisodeStaircaseBound_nonneg f ep hE grid hB
  have h2n := jb.tx_nonneg _ htx
  have h3n := jb.own_nonneg _ (div_nonneg hown (maxJitterScale_pos f i j).le)
  have h4n := jb.pkt_nonneg _ hpkt
  have h5n := jb.rx_nonneg _ hrx
  refine (measure_mono hcover).trans ?_
  calc P ((((E_ep ∪ E_tx) ∪ E_own) ∪ E_pkt) ∪ E_rx)
      ≤ P E_ep + P E_tx + P E_own + P E_pkt + P E_rx := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (fiveEpisodeStaircaseBound f ep E grid B_ep)
        + ENNReal.ofReal (jb.txTail b_tx)
        + ENNReal.ofReal (jb.ownTail (b_own / maxJitterScale f i j))
        + ENNReal.ofReal (jb.pktTail b_pkt)
        + ENNReal.ofReal (jb.rxTail b_rx) := by gcongr
    _ = ENNReal.ofReal (obsDelayStaircaseBound f ep jb E grid B_ep b_tx b_own b_pkt b_rx) := by
        unfold obsDelayStaircaseBound
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end StreamingPartsAndStaircase

/-! ## Section 2 — Sharp Two-Time & Three-Time Busy-Period Survival Bounds -/

section SharpTwoThreeTimes

variable {Ω : Type*} [MeasurableSpace Ω] {rate θ M : ℝ} {μ : Measure ℝ}
  {X : Ω → Time → ℝ} {P : Measure Ω}

/-- Post-cut path `v ↦ x (max v u) - x u` depending solely on increments after `u`. -/
def postPath (x : Time → ℝ) (u v : Time) : ℝ := x (max v u) - x u

theorem postPath_monotone {x : Time → ℝ} (hmono : Monotone x) (u : Time) :
    Monotone (postPath x u) := fun _ _ h =>
  sub_le_sub_right (hmono (max_le_max_right u h)) _

theorem postPath_rightContinuous {x : Time → ℝ}
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (u t : Time) :
    ContinuousWithinAt (postPath x u) (Set.Ici t) t := by
  unfold postPath
  refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
  have hmax : ContinuousWithinAt (fun v : ℝ => max v u) (Set.Ici t) t :=
    continuousWithinAt_id.max continuousWithinAt_const
  exact ContinuousWithinAt.comp (hright (max t u)) hmax
    (fun v hv => by simp only [Set.mem_Ici] at hv ⊢; exact max_le_max_right u hv)

private theorem bddAbove_backDiff_of_tame {x : Time → ℝ} (hmono : Monotone x) (htame : Tame x)
    (t : Time) :
    BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} => x t - x (t - (q : ℚ)) - (q : ℚ)) := by
  obtain ⟨B, hB⟩ := htame
  refine ⟨max (x t - x 0) ((x t - x 0) + (B : ℝ) + (1 - t)), ?_⟩
  rintro _ ⟨q, rfl⟩
  have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
  rcases le_total 0 (t - ((q : ℚ) : ℝ)) with h | h
  · exact le_trans (by linarith [hmono h]) (le_max_left _ _)
  · let k : ℕ := ⌈((q : ℚ) : ℝ) - t⌉₊
    have hk1 : ((q : ℚ) : ℝ) - t ≤ (k : ℝ) := Nat.le_ceil _
    have hk2 : (k : ℝ) < ((q : ℚ) : ℝ) - t + 1 := Nat.ceil_lt_add_one (by linarith)
    have hle : x (-(k : ℝ)) ≤ x (t - ((q : ℚ) : ℝ)) := hmono (by linarith)
    have hBk := hB k
    exact le_trans (by linarith) (le_max_right _ _)

private theorem bddAbove_postPath_backDiff {x : Time → ℝ} (hmono : Monotone x) {u t : Time}
    (hut : u ≤ t) :
    BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      postPath x u t - postPath x u (t - (q : ℚ)) - (q : ℚ)) := by
  refine ⟨x t - x u, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
  dsimp only [postPath]; rw [max_eq_left hut]
  linarith [hmono (le_max_right (t - ((q : ℚ) : ℝ)) u)]

private theorem sub_sub_le_backlogM_of_tame {x : Time → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (htame : Tame x) (t : Time) {v : ℝ}
    (hv : 0 ≤ v) : x t - x (t - v) - v ≤ backlogM x t := by
  have hbdd := bddAbove_backDiff_of_tame hmono htame t
  rw [backlogM_eq_iSup hright t]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v < v + ε by linarith)
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hv.trans hq1.le
  have hle := le_ciSup hbdd ⟨q, hq0⟩
  dsimp only at hle
  linarith [hmono (show t - (q : ℝ) ≤ t - v by linarith)]

theorem backlogM_postPath_le {x : Time → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (htame : Tame x) {u t : Time}
    (hut : u ≤ t) : backlogM (postPath x u) t ≤ backlogM x t := by
  have hrc := postPath_rightContinuous hright u
  have hbdd := bddAbove_backDiff_of_tame hmono htame t
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  rw [backlogM_eq_iSup hrc t, backlogM_eq_iSup hright t]
  refine ciSup_le fun q => le_trans ?_ (le_ciSup hbdd q)
  dsimp only [postPath]; rw [max_eq_left hut]
  linarith [hmono (le_max_left (t - ((q : ℚ) : ℝ)) u)]

theorem backlogM_eq_postPath_of_zero {x : Time → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (htame : Tame x) {u t : Time}
    (hut : u ≤ t) (hu0 : backlogM x u = 0) :
    backlogM x t = backlogM (postPath x u) t := by
  refine le_antisymm ?_ (backlogM_postPath_le hmono hright htame hut)
  have hrc := postPath_rightContinuous hright u
  have hbddP := bddAbove_postPath_backDiff hmono hut
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  rw [backlogM_eq_iSup hright t]
  refine ciSup_le fun q => ?_
  have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
  rcases le_total u (t - ((q : ℚ) : ℝ)) with hle | hle
  · rw [backlogM_eq_iSup hrc t]
    refine le_trans ?_ (le_ciSup hbddP q)
    dsimp only [postPath]; rw [max_eq_left hut, max_eq_left hle]; linarith
  · have hstep := sub_sub_le_backlogM_of_tame hmono hright htame u
      (show 0 ≤ u - (t - (q : ℚ)) by linarith)
    rw [hu0, show u - (u - (t - ((q : ℚ) : ℝ))) = t - ((q : ℚ) : ℝ) by ring] at hstep
    rw [backlogM_eq_iSup hrc t]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - u < t - u + ε by linarith)
    have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (sub_nonneg.mpr hut).trans hr1.le
    have hleP : postPath x u t - postPath x u (t - ((r : ℚ) : ℝ)) - ((r : ℚ) : ℝ)
        ≤ ⨆ q : {q : ℚ // 0 ≤ q}, postPath x u t - postPath x u (t - (q : ℚ)) - (q : ℚ) :=
      le_ciSup hbddP ⟨r, hr0⟩
    have hval : postPath x u t - postPath x u (t - ((r : ℚ) : ℝ)) - ((r : ℚ) : ℝ)
        = x t - x u - ((r : ℚ) : ℝ) := by
      unfold postPath
      rw [max_eq_left hut, max_eq_right (show t - ((r : ℚ) : ℝ) ≤ u by linarith)]; ring
    rw [hval] at hleP
    linarith

/-- Telescoping `backlogM_add_le` on a uniform grid: if `h < backlogM x (t₀ + k * h)` for every
`k < n`, then `backlogM x (t₀ + n * h) ≤ backlogM x t₀ + (x (t₀ + n * h) - x t₀) - n * h`. -/
private theorem backlogM_grid_telescope {x : Time → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (t₀ : Time) {h : ℝ} (hh : 0 ≤ h) :
    ∀ n : ℕ, (∀ k < n, h < backlogM x (t₀ + (k : ℝ) * h)) →
      backlogM x (t₀ + (n : ℝ) * h) ≤ backlogM x t₀ + (x (t₀ + (n : ℝ) * h) - x t₀) - (n : ℝ) * h
  | 0, _ => by simp
  | n + 1, hall => by
    have ih := backlogM_grid_telescope hmono hright t₀ hh n fun k hk =>
      hall k (Nat.lt_succ_of_lt hk)
    have hlast := hall n (Nat.lt_succ_self n)
    have hstep := backlogM_add_le hmono hright (t₀ + (n : ℝ) * h) hh
    rw [show t₀ + (n : ℝ) * h + h = t₀ + ((n + 1 : ℕ) : ℝ) * h by push_cast; ring,
      max_eq_right (sub_nonneg.mpr hlast.le)] at hstep
    have hcast : ((n + 1 : ℕ) : ℝ) * h = (n : ℝ) * h + h := by push_cast; ring
    linarith

/-- **General past-future increment independence** (`indepFun_past_future_increments`):
for any `EpisodeProcess` and cut time `cut`, any family of increments on intervals `≤ cut` is
jointly independent of any family of increments on intervals `≥ cut`. -/
theorem indepFun_past_future_increments (hX : EpisodeProcess rate μ X P) (cut : Time)
    {ι₁ ι₂ : Type*} (a₁ b₁ : ι₁ → Time) (a₂ b₂ : ι₂ → Time)
    (h₁ : ∀ i, a₁ i ≤ b₁ i ∧ b₁ i ≤ cut) (h₂ : ∀ j, cut ≤ a₂ j ∧ a₂ j ≤ b₂ j) :
    IndepFun (fun ω i => X ω (b₁ i) - X ω (a₁ i))
      (fun ω j => X ω (b₂ j) - X ω (a₂ j)) P := by
  have _ : IsProbabilityMeasure P := hX.prob
  have hm₁ : ∀ i, AEMeasurable (fun ω => X ω (b₁ i) - X ω (a₁ i)) P :=
    fun i => (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
  have hm₂ : ∀ j, AEMeasurable (fun ω => X ω (b₂ j) - X ω (a₂ j)) P :=
    fun j => (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
  refine IndepFun.process_indepFun_process₀ hm₁ hm₂ fun I J => ?_
  classical
  let S : Finset ℝ := insert cut ((I.image a₁ ∪ I.image b₁) ∪ (J.image a₂ ∪ J.image b₂))
  have hcutS : cut ∈ S := Finset.mem_insert_self cut _
  let N : ℕ := S.card
  have hNpos : 0 < N := Finset.card_pos.mpr ⟨cut, hcutS⟩
  let e : Fin N ↪o ℝ := S.orderEmbOfFin rfl
  have hmem_e : ∀ x ∈ S, ∃ k : Fin N, e k = x := fun x hx => by
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  obtain ⟨m, hm_eq⟩ := hmem_e cut hcutS
  let τ : ℕ → ℝ := fun k =>
    if hk : k < N then e ⟨k, hk⟩ else e ⟨N - 1, Nat.sub_lt hNpos zero_lt_one⟩
  have hτ_mono : Monotone τ := by
    refine monotone_nat_of_le_succ fun k => ?_
    dsimp only [τ]
    split_ifs with h1 h2 h2
    · exact e.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
    · exact e.monotone (Fin.mk_le_mk.mpr (by omega))
    · omega
    · exact le_rfl
  let Δ : ℕ → Ω → ℝ := fun k ω => X ω (τ (k + 1)) - X ω (τ k)
  have hΔ_aem : ∀ k, AEMeasurable (Δ k) P := fun k =>
    (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
  have hind : IndepFun (fun ω (k : Finset.range m.val) => Δ k ω)
      (fun ω (k : Finset.Ico m.val (N - 1)) => Δ k ω) P :=
    (hX.increments.nat hτ_mono).indepFun_finset₀ (Finset.range m.val) (Finset.Ico m.val (N - 1))
      (Finset.disjoint_left.mpr fun k hk1 hk2 => by
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega) hΔ_aem
  let idx : (x : ℝ) → x ∈ S → Fin N := fun x hx => Classical.choose (hmem_e x hx)
  have hidx_eq : ∀ x (hx : x ∈ S), e (idx x hx) = x := fun x hx =>
    Classical.choose_spec (hmem_e x hx)
  have hteles : ∀ (p q : ℕ) (hpq : p ≤ q) (hqN : q < N) (ω : Ω),
      ∑ k ∈ Finset.Ico p q, Δ k ω = X ω (e ⟨q, hqN⟩) - X ω (e ⟨p, lt_of_le_of_lt hpq hqN⟩) := by
    intro p q hpq hqN ω
    dsimp only [Δ]
    rw [Finset.sum_Ico_sub (fun k => X ω (τ k)) hpq]
    dsimp only [τ]
    rw [dite_eq_left hqN, dite_eq_left (lt_of_le_of_lt hpq hqN)]
  let φ₁ : (Finset.range m.val → ℝ) → (I → ℝ) := fun v i =>
    let haS : a₁ i.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem a₁ i.2)))
    let hbS : b₁ i.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem b₁ i.2)))
    ∑ k : Finset.range m.val,
      if (idx (a₁ i.1) haS).val ≤ k.val ∧ k.val < (idx (b₁ i.1) hbS).val then v k else 0
  let φ₂ : (Finset.Ico m.val (N - 1) → ℝ) → (J → ℝ) := fun v j =>
    let haS : a₂ j.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem a₂ j.2)))
    let hbS : b₂ j.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem b₂ j.2)))
    ∑ k : Finset.Ico m.val (N - 1),
      if (idx (a₂ j.1) haS).val ≤ k.val ∧ k.val < (idx (b₂ j.1) hbS).val then v k else 0
  have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun i =>
    Finset.measurable_sum _ fun k _ => by
      split_ifs; exact measurable_pi_apply k; exact measurable_const
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun j =>
    Finset.measurable_sum _ fun k _ => by
      split_ifs; exact measurable_pi_apply k; exact measurable_const
  refine (hind.comp hφ₁ hφ₂).congr (ae_of_all _ fun ω => funext fun i => ?_)
    (ae_of_all _ fun ω => funext fun j => ?_)
  · dsimp only [Function.comp_apply, φ₁]
    set haS : a₁ i.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem a₁ i.2)))
    set hbS : b₁ i.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem b₁ i.2)))
    have hle : (idx (a₁ i.1) haS).val ≤ (idx (b₁ i.1) hbS).val :=
      Fin.le_def.mp (e.le_iff_le.mp (by rw [hidx_eq _ haS, hidx_eq _ hbS]; exact (h₁ i.1).1))
    have hbm : (idx (b₁ i.1) hbS).val ≤ m.val :=
      Fin.le_def.mp (e.le_iff_le.mp (by rw [hidx_eq _ hbS, hm_eq]; exact (h₁ i.1).2))
    rw [Finset.sum_coe_sort (Finset.range m.val)
      (fun k => if (idx (a₁ i.1) haS).val ≤ k ∧ k < (idx (b₁ i.1) hbS).val then Δ k ω else 0),
      ← Finset.sum_filter, show (Finset.range m.val).filter
        (fun k => (idx (a₁ i.1) haS).val ≤ k ∧ k < (idx (b₁ i.1) hbS).val)
        = Finset.Ico (idx (a₁ i.1) haS).val (idx (b₁ i.1) hbS).val by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      hteles _ _ hle (idx (b₁ i.1) hbS).isLt ω]
    simp only [Fin.eta, hidx_eq _ haS, hidx_eq _ hbS]
  · dsimp only [Function.comp_apply, φ₂]
    set haS : a₂ j.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem a₂ j.2)))
    set hbS : b₂ j.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem b₂ j.2)))
    have hma : m.val ≤ (idx (a₂ j.1) haS).val :=
      Fin.le_def.mp (e.le_iff_le.mp (by rw [hm_eq, hidx_eq _ haS]; exact (h₂ j.1).1))
    have hle : (idx (a₂ j.1) haS).val ≤ (idx (b₂ j.1) hbS).val :=
      Fin.le_def.mp (e.le_iff_le.mp (by rw [hidx_eq _ haS, hidx_eq _ hbS]; exact (h₂ j.1).2))
    have hbN : (idx (b₂ j.1) hbS).val ≤ N - 1 := by have := (idx (b₂ j.1) hbS).isLt; omega
    rw [Finset.sum_coe_sort (Finset.Ico m.val (N - 1))
      (fun k => if (idx (a₂ j.1) haS).val ≤ k ∧ k < (idx (b₂ j.1) hbS).val then Δ k ω else 0),
      ← Finset.sum_filter, show (Finset.Ico m.val (N - 1)).filter
        (fun k => (idx (a₂ j.1) haS).val ≤ k ∧ k < (idx (b₂ j.1) hbS).val)
        = Finset.Ico (idx (a₂ j.1) haS).val (idx (b₂ j.1) hbS).val by
          ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
      hteles _ _ hle (idx (b₂ j.1) hbS).isLt ω]
    simp only [Fin.eta, hidx_eq _ haS, hidx_eq _ hbS]

private def backlogOfQ (g : {q : ℚ // 0 ≤ q} → ℝ) : ℝ :=
  ⨆ q : {q : ℚ // 0 ≤ q}, g q - ((q : ℚ) : ℝ)

private theorem measurable_backlogOfQ : Measurable backlogOfQ :=
  Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const

/-- **Past-future independence for backlogs, increments, and post-cut backlogs** on arbitrary
index types `{α β γ : Type*}`. -/
theorem indepFun_past_future_postPath (hX : EpisodeProcess rate μ X P) (cut : Time)
    {α β γ : Type*} (a : α → Time) (b₁ b₂ : β → Time) (c : γ → Time)
    (ha : ∀ i, a i ≤ cut) (hb : ∀ j, b₁ j ≤ b₂ j ∧ b₂ j ≤ cut) (hc : ∀ l, cut ≤ c l) :
    IndepFun
      (fun ω => (fun i : α => backlogM (X ω) (a i), fun j : β => X ω (b₂ j) - X ω (b₁ j)))
      (fun ω (l : γ) => backlogM (postPath (X ω) cut) (c l)) P := by
  let ι₁ := (α × {r : ℚ // 0 ≤ r}) ⊕ β
  let ι₂ := γ × {r : ℚ // 0 ≤ r}
  let L₁ : ι₁ → Time := Sum.elim (fun x => a x.1 - ((x.2 : ℚ) : ℝ)) b₁
  let R₁ : ι₁ → Time := Sum.elim (fun x => a x.1) b₂
  let L₂ : ι₂ → Time := fun y => max (c y.1 - ((y.2 : ℚ) : ℝ)) cut
  let R₂ : ι₂ → Time := fun y => c y.1
  have h₁ : ∀ x : ι₁, L₁ x ≤ R₁ x ∧ R₁ x ≤ cut := fun x => by
    cases x with
    | inl x =>
      have hr : (0 : ℝ) ≤ (x.2 : ℚ) := by exact_mod_cast x.2.2
      exact ⟨by dsimp only [L₁, R₁, Sum.elim]; linarith, ha x.1⟩
    | inr j => exact hb j
  have h₂ : ∀ y : ι₂, cut ≤ L₂ y ∧ L₂ y ≤ R₂ y := fun y => by
    have hr : (0 : ℝ) ≤ (y.2 : ℚ) := by exact_mod_cast y.2.2
    exact ⟨le_max_right _ _, max_le (by linarith) (hc y.1)⟩
  have hind := indepFun_past_future_increments hX cut L₁ R₁ L₂ R₂ h₁ h₂
  let φ₁ : (ι₁ → ℝ) → (α → ℝ) × (β → ℝ) := fun f =>
    (fun i => backlogOfQ (fun r => f (Sum.inl (i, r))), fun j => f (Sum.inr j))
  let φ₂ : (ι₂ → ℝ) → (γ → ℝ) := fun g l => backlogOfQ (fun r => g (l, r))
  have hφ₁ : Measurable φ₁ :=
    (measurable_pi_iff.mpr fun i => measurable_backlogOfQ.comp
      (measurable_pi_iff.mpr fun r => measurable_pi_apply (Sum.inl (i, r)))).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j))
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun l =>
    measurable_backlogOfQ.comp (measurable_pi_iff.mpr fun r => measurable_pi_apply (l, r))
  refine (hind.comp hφ₁ hφ₂).congr (ae_of_all _ fun ω => Prod.ext (funext fun i => ?_) rfl)
    (ae_of_all _ fun ω => funext fun l => ?_)
  · exact (backlogM_eq_iSup (hX.rightContinuous ω) (a i)).symm
  · dsimp only [Function.comp_apply, φ₂, backlogOfQ, L₂, R₂]
    rw [backlogM_eq_iSup (postPath_rightContinuous (hX.rightContinuous ω) cut) (c l)]
    congr 1; funext r; unfold postPath; rw [max_eq_left (hc l)]; ring

/-- Past-future independence of past backlogs + past increments from one future increment. -/
private theorem indepFun_past_future_one_inc (hX : EpisodeProcess rate μ X P) (cut u₁ u₂ : Time)
    {α β : Type*} (a : α → Time) (b₁ b₂ : β → Time)
    (ha : ∀ i, a i ≤ cut) (hb : ∀ j, b₁ j ≤ b₂ j ∧ b₂ j ≤ cut) (hu : cut ≤ u₁ ∧ u₁ ≤ u₂) :
    IndepFun
      (fun ω => (fun i : α => backlogM (X ω) (a i), fun j : β => X ω (b₂ j) - X ω (b₁ j)))
      (fun ω => X ω u₂ - X ω u₁) P := by
  let ι₁ := (α × {r : ℚ // 0 ≤ r}) ⊕ β
  let L₁ : ι₁ → Time := Sum.elim (fun x => a x.1 - ((x.2 : ℚ) : ℝ)) b₁
  let R₁ : ι₁ → Time := Sum.elim (fun x => a x.1) b₂
  have h₁ : ∀ x : ι₁, L₁ x ≤ R₁ x ∧ R₁ x ≤ cut := fun x => by
    cases x with
    | inl x =>
      have hr : (0 : ℝ) ≤ (x.2 : ℚ) := by exact_mod_cast x.2.2
      exact ⟨by dsimp only [L₁, R₁, Sum.elim]; linarith, ha x.1⟩
    | inr j => exact hb j
  have hind := indepFun_past_future_increments hX cut L₁ R₁
    (fun _ : Unit => u₁) (fun _ : Unit => u₂) h₁ (fun _ => hu)
  let φ₁ : (ι₁ → ℝ) → (α → ℝ) × (β → ℝ) := fun f =>
    (fun i => backlogOfQ (fun r => f (Sum.inl (i, r))), fun j => f (Sum.inr j))
  have hφ₁ : Measurable φ₁ :=
    (measurable_pi_iff.mpr fun i => measurable_backlogOfQ.comp
      (measurable_pi_iff.mpr fun r => measurable_pi_apply (Sum.inl (i, r)))).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j))
  exact (hind.comp hφ₁ (measurable_pi_apply ())).congr
    (ae_of_all _ fun ω => Prod.ext
      (funext fun i => (backlogM_eq_iSup (hX.rightContinuous ω) (a i)).symm) rfl)
    (ae_of_all _ fun _ => rfl)

/-- Measurable helper for a finite-intersection event on past backlogs. -/
private theorem measurableSet_gridPast {p q m : ℕ} {A_past : Set ((Fin p → ℝ) × (Fin q → ℝ))}
    (hA : MeasurableSet A_past) (h : ℝ) (lastPred : Set ℝ) (hlast : MeasurableSet lastPred) :
    MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
      (fun i => v.1 (Sum.inl i), v.2) ∈ A_past
        ∧ 0 < v.1 (Sum.inr ⟨0, Nat.succ_pos m⟩)
        ∧ (∀ j : Fin m, h < v.1 (Sum.inr j.castSucc))
        ∧ v.1 (Sum.inr (Fin.last m)) ∈ lastPred} := by
  have hproj : Measurable fun v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) =>
      (fun i : Fin p => v.1 (Sum.inl i), v.2) :=
    (measurable_pi_iff.mpr fun i => (measurable_pi_apply (Sum.inl i)).comp measurable_fst).prodMk
      measurable_snd
  have h1 : MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
      (fun i => v.1 (Sum.inl i), v.2) ∈ A_past} := hproj hA
  have h2 : MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
      0 < v.1 (Sum.inr ⟨0, Nat.succ_pos m⟩)} :=
    measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)
  have h3 : MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
      ∀ j : Fin m, h < v.1 (Sum.inr j.castSucc)} := by
    rw [show {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
        ∀ j : Fin m, h < v.1 (Sum.inr j.castSucc)}
      = ⋂ j : Fin m, {v | h < v.1 (Sum.inr j.castSucc)} by ext v; simp]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)
  have h4 : MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
      v.1 (Sum.inr (Fin.last m)) ∈ lastPred} :=
    ((measurable_pi_apply (Sum.inr (Fin.last m))).comp measurable_fst) hlast
  exact ((h1.inter h2).inter (h3.inter h4)).congr (by ext v; simp [and_assoc])

private theorem measure_past_grid_jump_le (hX : EpisodeProcess rate μ X P)
    {p q : ℕ} {a : Fin p → Time} {b₁ b₂ : Fin q → Time}
    {A_past : Set ((Fin p → ℝ) × (Fin q → ℝ))} (hA : MeasurableSet A_past)
    {u h : ℝ} (hh : 0 < h) (ha : ∀ i, a i ≤ u) (hb : ∀ j, b₁ j ≤ b₂ j ∧ b₂ j ≤ u) (k : ℕ) :
    let g : ℕ → Time := fun j => u + (j : ℝ) * h
    let Z : Ω → (Fin p → ℝ) × (Fin q → ℝ) :=
      fun ω => (fun i => backlogM (X ω) (a i), fun j => X ω (b₂ j) - X ω (b₁ j))
    let Fk : Set Ω := Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
      ∩ (⋂ j : Fin (k + 1), {ω | h < backlogM (X ω) (g j.val)})
      ∩ {ω | backlogM (X ω) (g (k + 1)) ≤ h}
    P (Fk ∩ {ω | 0 < X ω (g (k + 2)) - X ω (g (k + 1))})
      ≤ P Fk * ENNReal.ofReal (rate * h) := by
  intro g Z Fk
  have hg0 : g 0 = u := by simp [g]
  have hg_mono : Monotone g := fun i j hij =>
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le) u
  have hg_step : g (k + 2) = g (k + 1) + h := by dsimp only [g]; push_cast; ring
  let ak : Fin p ⊕ Fin (k + 2) → Time := Sum.elim a (fun j => g j.val)
  have hind := indepFun_past_future_one_inc hX (g (k + 1)) (g (k + 1)) (g (k + 2)) ak b₁ b₂
    (fun idx => by cases idx with
      | inl i => exact (ha i).trans (hg0 ▸ hg_mono (Nat.zero_le _))
      | inr j => exact hg_mono (by omega))
    (fun j => ⟨(hb j).1, (hb j).2.trans (hg0 ▸ hg_mono (Nat.zero_le _))⟩)
    ⟨le_rfl, hg_mono (by omega)⟩
  let S_F := {v : ((Fin p ⊕ Fin (k + 2)) → ℝ) × (Fin q → ℝ) |
    (fun i => v.1 (Sum.inl i), v.2) ∈ A_past
      ∧ 0 < v.1 (Sum.inr ⟨0, Nat.succ_pos _⟩)
      ∧ (∀ j : Fin (k + 1), h < v.1 (Sum.inr j.castSucc))
      ∧ v.1 (Sum.inr (Fin.last (k + 1))) ∈ Set.Iic h}
  have hSF_m : MeasurableSet S_F := measurableSet_gridPast hA h (Set.Iic h) measurableSet_Iic
  have hF_pre : Fk = (fun ω => (fun idx => backlogM (X ω) (ak idx),
      fun j => X ω (b₂ j) - X ω (b₁ j))) ⁻¹' S_F := by
    ext ω; dsimp only [Fk, S_F, Z]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_Iic, ak, Sum.elim_inl, Sum.elim_inr, hg0, Fin.val_castSucc, Fin.val_last]
    tauto
  rw [hF_pre, show {ω | 0 < X ω (g (k + 2)) - X ω (g (k + 1))}
      = (fun ω => X ω (g (k + 2)) - X ω (g (k + 1))) ⁻¹' Set.Ioi 0 from rfl,
    hind.measure_inter_preimage_eq_mul S_F (Set.Ioi 0) hSF_m measurableSet_Ioi]
  refine mul_le_mul' le_rfl ?_
  have hinc_le := measure_increment_pos_le hX (g (k + 1)) hh.le
  rw [← hg_step] at hinc_le
  exact hinc_le.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(rate * h))]))

private theorem measure_past_grid_idle_le (hX : EpisodeProcess rate μ X P)
    {p q d : ℕ} {a : Fin p → Time} {b₁ b₂ : Fin q → Time} {c : Fin d → Time}
    {A_past : Set ((Fin p → ℝ) × (Fin q → ℝ))} (hA : MeasurableSet A_past)
    {u h : ℝ} (hh : 0 < h) (ha : ∀ i, a i ≤ u) (hb : ∀ j, b₁ j ≤ b₂ j ∧ b₂ j ≤ u)
    (k : ℕ) (hc : ∀ l, u + ((k + 2 : ℕ) : ℝ) * h ≤ c l) :
    let g : ℕ → Time := fun j => u + (j : ℝ) * h
    let Z : Ω → (Fin p → ℝ) × (Fin q → ℝ) :=
      fun ω => (fun i => backlogM (X ω) (a i), fun j => X ω (b₂ j) - X ω (b₁ j))
    let Fk : Set Ω := Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
      ∩ (⋂ j : Fin (k + 1), {ω | h < backlogM (X ω) (g j.val)})
      ∩ {ω | backlogM (X ω) (g (k + 1)) ≤ h}
    P (Fk ∩ {ω | X ω (g (k + 2)) - X ω (g (k + 1)) = 0}
        ∩ {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g (k + 2))) (c l)})
      ≤ P Fk * P {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g (k + 2))) (c l)} := by
  intro g Z Fk
  have hg0 : g 0 = u := by simp [g]
  have hg_mono : Monotone g := fun i j hij =>
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le) u
  let ak : Fin p ⊕ Fin (k + 2) → Time := Sum.elim a (fun j => g j.val)
  let b₁k : Fin q ⊕ Unit → Time := Sum.elim b₁ (fun _ => g (k + 1))
  let b₂k : Fin q ⊕ Unit → Time := Sum.elim b₂ (fun _ => g (k + 2))
  have hind := indepFun_past_future_postPath hX (g (k + 2)) ak b₁k b₂k c
    (fun idx => by cases idx with
      | inl i => exact (ha i).trans (hg0 ▸ hg_mono (Nat.zero_le _))
      | inr j => exact hg_mono (by omega))
    (fun j => by cases j with
      | inl j => exact ⟨(hb j).1, (hb j).2.trans (hg0 ▸ hg_mono (Nat.zero_le _))⟩
      | inr _ => exact ⟨hg_mono (by omega), le_rfl⟩) hc
  let S_F0 : Set (((Fin p ⊕ Fin (k + 2)) → ℝ) × ((Fin q ⊕ Unit) → ℝ)) :=
    {v | (fun i => v.1 (Sum.inl i), fun j => v.2 (Sum.inl j)) ∈ A_past
      ∧ 0 < v.1 (Sum.inr ⟨0, Nat.succ_pos _⟩)
      ∧ (∀ j : Fin (k + 1), h < v.1 (Sum.inr j.castSucc))
      ∧ v.1 (Sum.inr (Fin.last (k + 1))) ≤ h
      ∧ v.2 (Sum.inr ()) = 0}
  have hSF0_m : MeasurableSet S_F0 := by
    have hproj : Measurable fun v : ((Fin p ⊕ Fin (k + 2)) → ℝ) × ((Fin q ⊕ Unit) → ℝ) =>
        (v.1, fun j : Fin q => v.2 (Sum.inl j)) :=
      measurable_fst.prodMk
        (measurable_pi_iff.mpr fun j => (measurable_pi_apply (Sum.inl j)).comp measurable_snd)
    have h1 := hproj (measurableSet_gridPast hA h (Set.Iic h) measurableSet_Iic)
    have h2 : MeasurableSet {v : ((Fin p ⊕ Fin (k + 2)) → ℝ) × ((Fin q ⊕ Unit) → ℝ) |
        v.2 (Sum.inr ()) = 0} :=
      ((measurable_pi_apply (Sum.inr ())).comp measurable_snd) (measurableSet_singleton 0)
    exact (h1.inter h2).congr (by ext v; simp [S_F0, and_assoc])
  have hSfut_m : MeasurableSet {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} := by
    rw [show {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} = ⋂ l : Fin d, {w | 0 < w l} by ext w; simp]
    exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const (measurable_pi_apply l)
  have hpre : Fk ∩ {ω | X ω (g (k + 2)) - X ω (g (k + 1)) = 0}
      = (fun ω => (fun idx => backlogM (X ω) (ak idx),
          fun j => X ω (b₂k j) - X ω (b₁k j))) ⁻¹' S_F0 := by
    ext ω; dsimp only [Fk, S_F0, Z]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
      ak, b₁k, b₂k, Sum.elim_inl, Sum.elim_inr, hg0, Fin.val_castSucc, Fin.val_last]
    tauto
  rw [hpre, show {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g (k + 2))) (c l)}
      = (fun ω (l : Fin d) => backlogM (postPath (X ω) (g (k + 2))) (c l)) ⁻¹'
          {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} from rfl,
    hind.measure_inter_preimage_eq_mul S_F0 _ hSF0_m hSfut_m, ← hpre]
  exact mul_le_mul' (measure_mono Set.inter_subset_left) le_rfl

private theorem measure_past_grid_idle_last_le (hX : EpisodeProcess rate μ X P)
    {p q d : ℕ} {a : Fin p → Time} {b₁ b₂ : Fin q → Time} {c : Fin d → Time}
    {A_past : Set ((Fin p → ℝ) × (Fin q → ℝ))} (hA : MeasurableSet A_past)
    {u h : ℝ} (hh : 0 < h) (ha : ∀ i, a i ≤ u) (hb : ∀ j, b₁ j ≤ b₂ j ∧ b₂ j ≤ u)
    (N : ℕ) (hc : ∀ l, u + (N : ℝ) * h ≤ c l) :
    let g : ℕ → Time := fun j => u + (j : ℝ) * h
    let Z : Ω → (Fin p → ℝ) × (Fin q → ℝ) :=
      fun ω => (fun i => backlogM (X ω) (a i), fun j => X ω (b₂ j) - X ω (b₁ j))
    let FN : Set Ω := Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
      ∩ (⋂ j : Fin N, {ω | h < backlogM (X ω) (g j.val)})
      ∩ {ω | backlogM (X ω) (g N) = 0}
    P (FN ∩ {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g N)) (c l)})
      ≤ P FN * P {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g N)) (c l)} := by
  intro g Z FN
  have hg0 : g 0 = u := by simp [g]
  have hg_mono : Monotone g := fun i j hij =>
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le) u
  let aN : Fin p ⊕ Fin (N + 1) → Time := Sum.elim a (fun j => g j.val)
  have hind := indepFun_past_future_postPath hX (g N) aN b₁ b₂ c
    (fun idx => by cases idx with
      | inl i => exact (ha i).trans (hg0 ▸ hg_mono (Nat.zero_le _))
      | inr j => exact hg_mono (by omega))
    (fun j => ⟨(hb j).1, (hb j).2.trans (hg0 ▸ hg_mono (Nat.zero_le _))⟩) hc
  let S_FN := {v : ((Fin p ⊕ Fin (N + 1)) → ℝ) × (Fin q → ℝ) |
    (fun i => v.1 (Sum.inl i), v.2) ∈ A_past
      ∧ 0 < v.1 (Sum.inr ⟨0, Nat.succ_pos N⟩)
      ∧ (∀ j : Fin N, h < v.1 (Sum.inr j.castSucc))
      ∧ v.1 (Sum.inr (Fin.last N)) ∈ ({0} : Set ℝ)}
  have hSFN_m : MeasurableSet S_FN :=
    measurableSet_gridPast hA h {0} (measurableSet_singleton 0)
  have hSfut_m : MeasurableSet {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} := by
    rw [show {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} = ⋂ l : Fin d, {w | 0 < w l} by ext w; simp]
    exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const (measurable_pi_apply l)
  have hpre : FN = (fun ω => (fun idx => backlogM (X ω) (aN idx),
      fun j => X ω (b₂ j) - X ω (b₁ j))) ⁻¹' S_FN := by
    ext ω; dsimp only [FN, S_FN, Z]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_singleton_iff, aN, Sum.elim_inl, Sum.elim_inr, hg0, Fin.val_castSucc, Fin.val_last]
    tauto
  rw [hpre, show {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g N)) (c l)}
      = (fun ω (l : Fin d) => backlogM (postPath (X ω) (g N)) (c l)) ⁻¹'
          {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} from rfl,
    hind.measure_inter_preimage_eq_mul S_FN _ hSFN_m hSfut_m, ← hpre]

private theorem nullMeasurableSet_backlogM_gt (hX : EpisodeProcess rate μ X P) (t c : ℝ) :
    NullMeasurableSet {ω | c < backlogM (X ω) t} P :=
  (hX.aemeasurable_backlogM t).nullMeasurableSet_preimage (measurableSet_Ioi (a := c))

private theorem nullMeasurableSet_backlogM_le (hX : EpisodeProcess rate μ X P) (t c : ℝ) :
    NullMeasurableSet {ω | backlogM (X ω) t ≤ c} P :=
  (hX.aemeasurable_backlogM t).nullMeasurableSet_preimage (measurableSet_Iic (a := c))

private theorem nullMeasurableSet_backlogM_eq (hX : EpisodeProcess rate μ X P) (t c : ℝ) :
    NullMeasurableSet {ω | backlogM (X ω) t = c} P :=
  (hX.aemeasurable_backlogM t).nullMeasurableSet_preimage (measurableSet_singleton c)

/-- **Master discrete-grid first-idle decomposition** (`measure_past_inter_pos_le`):
for any past event `Z ⁻¹' A_past` up to `u` and any future times `c : Fin d → Time` (`u + s ≤ c l`),
splits `{Z ∈ A_past, 0 < V u, ∀ l, 0 < V (c l)}` into busy survival `{0 < V(u+s) ≤ V u + ΔX - s}`
plus independent restart `P(Z ∈ A_past ∧ 0 < V u) * P(∀ l, 0 < V (c l))`. -/
private theorem measure_past_inter_pos_le (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) {u s : Time} (hs : 0 < s)
    {p q d : ℕ} {a : Fin p → Time} {b₁ b₂ : Fin q → Time} {c : Fin d → Time}
    (ha : ∀ i, a i ≤ u) (hb : ∀ j, b₁ j ≤ b₂ j ∧ b₂ j ≤ u) (hc : ∀ l, u + s ≤ c l)
    {A_past : Set ((Fin p → ℝ) × (Fin q → ℝ))} (hA : MeasurableSet A_past) :
    let Z : Ω → (Fin p → ℝ) × (Fin q → ℝ) :=
      fun ω => (fun i => backlogM (X ω) (a i), fun j => X ω (b₂ j) - X ω (b₁ j))
    let E_busy : Set Ω := {ω | 0 < backlogM (X ω) (u + s)
      ∧ backlogM (X ω) (u + s) ≤ backlogM (X ω) u + (X ω (u + s) - X ω u) - s}
    let E_fut : Set Ω := {ω | ∀ l : Fin d, 0 < backlogM (X ω) (c l)}
    P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u} ∩ E_fut)
      ≤ P (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
        + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut := by
  have _ : IsProbabilityMeasure P := hX.prob
  intro Z E_busy E_fut
  have htame_ae : ∀ᵐ ω ∂P, Tame (X ω) := ae_tame_of_subExp hX hμ hstab
  have hSfut_m : MeasurableSet {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} := by
    rw [show {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} = ⋂ l : Fin d, {w | 0 < w l} by ext w; simp]
    exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const (measurable_pi_apply l)
  have hpost_sub : ∀ cut, (∀ l : Fin d, cut ≤ c l) →
      P {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) cut) (c l)} ≤ P E_fut := fun cut hcut => by
    refine measure_mono_ae ?_
    filter_upwards [htame_ae] with ω htame hall l
    exact lt_of_lt_of_le (hall l) (backlogM_postPath_le (hX.monotone ω) (hX.rightContinuous ω)
      htame (hcut l))
  have hgrid : ∀ n : ℕ,
      let h : ℝ := s / ((n : ℝ) + 1)
      P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u} ∩ E_fut)
        ≤ P (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
          + P {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ h}
          + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * ENNReal.ofReal (rate * h)
          + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut := fun n => by
    set N : ℕ := n + 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos n
    set h : ℝ := s / (N : ℝ)
    have hh : 0 < h := div_pos hs hNpos
    let g : ℕ → Time := fun k => u + (k : ℝ) * h
    have hg0 : g 0 = u := by simp [g]
    have hgN : g N = u + s := by dsimp only [g, h]; field_simp [hNpos.ne']
    have hg_mono : Monotone g := fun i j hij =>
      add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le) u
    have hg_step : ∀ k, g (k + 1) = g k + h := fun k => by dsimp only [g]; push_cast; ring
    let F : Fin N → Set Ω := fun k =>
      if hk : k.val + 1 < N then
        Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
          ∩ (⋂ j : Fin (k.val + 1), {ω | h < backlogM (X ω) (g j.val)})
          ∩ {ω | backlogM (X ω) (g (k.val + 1)) ≤ h}
      else
        Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
          ∩ (⋂ j : Fin N, {ω | h < backlogM (X ω) (g j.val)})
          ∩ {ω | backlogM (X ω) (g N) = 0}
    have hF_sub : ∀ k : Fin N, F k ⊆ Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u} := fun k => by
      dsimp only [F]; split_ifs <;> exact Set.inter_subset_left.trans Set.inter_subset_left
    have hF_disj : Pairwise fun k₁ k₂ : Fin N => Disjoint (F k₁) (F k₂) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]; intro ω h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hk1 : k₁.val + 1 < N := by omega
        dsimp only [F] at h1 h2; rw [dite_eq_left hk1] at h1
        have hle : backlogM (X ω) (g (k₁.val + 1)) ≤ h := h1.2
        split_ifs at h2 with hk2
        · have hgt : h < backlogM (X ω) (g (k₁.val + 1)) :=
            Set.mem_iInter.mp h2.1.2 ⟨k₁.val + 1, by omega⟩
          linarith
        · have hgt : h < backlogM (X ω) (g (k₁.val + 1)) :=
            Set.mem_iInter.mp h2.1.2 ⟨k₁.val + 1, hk1⟩
          linarith
      · have hk2 : k₂.val + 1 < N := by omega
        dsimp only [F] at h1 h2; rw [dite_eq_left hk2] at h2
        have hle : backlogM (X ω) (g (k₂.val + 1)) ≤ h := h2.2
        split_ifs at h1 with hk1
        · have hgt : h < backlogM (X ω) (g (k₂.val + 1)) :=
            Set.mem_iInter.mp h1.1.2 ⟨k₂.val + 1, by omega⟩
          linarith
        · have hgt : h < backlogM (X ω) (g (k₂.val + 1)) :=
            Set.mem_iInter.mp h1.1.2 ⟨k₂.val + 1, hk2⟩
          linarith
    have hZ_aem : AEMeasurable Z P :=
      (aemeasurable_pi_iff.mpr fun i => hX.aemeasurable_backlogM (a i)).prodMk
        (aemeasurable_pi_iff.mpr fun j => (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _))
    have hF_nm : ∀ k : Fin N, NullMeasurableSet (F k) P := fun k => by
      dsimp only [F]; split_ifs
      · exact (((hZ_aem.nullMeasurableSet_preimage hA).inter
          (nullMeasurableSet_backlogM_gt hX u 0)).inter
          (NullMeasurableSet.iInter fun j : Fin (k.val + 1) =>
            nullMeasurableSet_backlogM_gt hX (g j.val) h)).inter
          (nullMeasurableSet_backlogM_le hX (g (k.val + 1)) h)
      · exact (((hZ_aem.nullMeasurableSet_preimage hA).inter
          (nullMeasurableSet_backlogM_gt hX u 0)).inter
          (NullMeasurableSet.iInter fun j : Fin N =>
            nullMeasurableSet_backlogM_gt hX (g j.val) h)).inter
          (nullMeasurableSet_backlogM_eq hX (g N) 0)
    have hF_sum : ∑ k : Fin N, P (F k) ≤ P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) := by
      rw [← measure_biUnion_finset₀ (s := Finset.univ)
        (fun k₁ _ k₂ _ hne => (hF_disj hne).aedisjoint) (fun k _ => hF_nm k)]
      exact measure_mono (Set.iUnion₂_subset fun k _ => hF_sub k)
    let G : Fin N → Set Ω := fun k =>
      if hk : k.val + 1 < N then F k ∩ {ω | 0 < X ω (g (k.val + 2)) - X ω (g (k.val + 1))} else ∅
    let H : Fin N → Set Ω := fun k =>
      if hk : k.val + 1 < N then
        F k ∩ {ω | X ω (g (k.val + 2)) - X ω (g (k.val + 1)) = 0}
          ∩ {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g (k.val + 2))) (c l)}
      else F k ∩ {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g N)) (c l)}
    have hcover_ae : ∀ᵐ ω ∂P,
        ω ∈ Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u} ∩ E_fut →
        ω ∈ (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
          ∪ {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ h}
          ∪ (⋃ k : Fin N, G k) ∪ (⋃ k : Fin N, H k) := by
      filter_upwards [htame_ae] with ω htame ⟨⟨hZω, hu_pos⟩, hfut⟩
      by_cases h0 : backlogM (X ω) u ≤ h
      · exact Or.inl (Or.inl (Or.inr ⟨hu_pos, h0⟩))
      · push Not at h0
        by_cases hall : ∀ j : Fin N, h < backlogM (X ω) (g j.val)
        · rcases (backlogM_nonneg (hX.rightContinuous ω) (g N)).eq_or_lt with hN0 | hNpos'
          · refine Or.inr (Set.mem_iUnion.mpr
              ⟨⟨N - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩, ?_⟩)
            have hnot : ¬ ((N - 1) + 1 < N) := by omega
            dsimp only [H, F]; rw [dite_eq_right hnot, dite_eq_right hnot]
            refine ⟨⟨⟨⟨hZω, hu_pos⟩, Set.mem_iInter.mpr hall⟩, hN0.symm⟩, fun l => ?_⟩
            rw [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame
              (hgN ▸ hc l) hN0.symm]
            exact hfut l
          · refine Or.inl (Or.inl (Or.inl ⟨⟨hZω, ?_⟩, hfut⟩))
            have htel := backlogM_grid_telescope (hX.monotone ω) (hX.rightContinuous ω) u hh.le N
              fun k hk => hall ⟨k, hk⟩
            have hNs : (N : ℝ) * h = s := by dsimp only [h]; field_simp [hNpos.ne']
            rw [hNs] at htel
            change 0 < backlogM (X ω) (u + (N : ℝ) * h) at hNpos'
            rw [hNs] at hNpos'; exact ⟨hNpos', htel⟩
        · push Not at hall
          let Sbad : Finset (Fin N) := Finset.univ.filter fun j => backlogM (X ω) (g j.val) ≤ h
          have hSne : Sbad.Nonempty := by
            obtain ⟨j, hj⟩ := hall; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
          let j0 : Fin N := Sbad.min' hSne
          have hj0_le : backlogM (X ω) (g j0.val) ≤ h :=
            (Finset.mem_filter.mp (Sbad.min'_mem hSne)).2
          have hj0_pos : 0 < j0.val := by
            by_contra hje; push Not at hje
            rw [Nat.eq_zero_of_le_zero hje, hg0] at hj0_le; linarith
          let k : Fin N := ⟨j0.val - 1, by omega⟩
          have hklt : k.val + 1 < N := by dsimp only [k]; omega
          have hkeq : k.val + 1 = j0.val := by dsimp only [k]; omega
          have hFk : ω ∈ F k := by
            dsimp only [F]; rw [dite_eq_left hklt]
            refine ⟨⟨⟨hZω, hu_pos⟩, Set.mem_iInter.mpr fun j => ?_⟩, hkeq ▸ hj0_le⟩
            by_contra hnot
            change ¬ (h < backlogM (X ω) (g j.val)) at hnot
            push Not at hnot
            have hmin := Sbad.min'_le (⟨j.val, by omega⟩ : Fin N)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
            change j0.val ≤ j.val at hmin; omega
          have hinc_nn : 0 ≤ X ω (g (k.val + 2)) - X ω (g (k.val + 1)) :=
            sub_nonneg.mpr (hX.monotone ω (hg_mono (by omega)))
          rcases hinc_nn.eq_or_lt with hinc0 | hinc_pos
          · refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
            dsimp only [H]; rw [dite_eq_left hklt]
            refine ⟨⟨hFk, hinc0.symm⟩, fun l => ?_⟩
            have hstep :=
              backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω) (g (k.val + 1)) hh.le
            rw [← hg_step (k.val + 1), ← hinc0, zero_add,
              max_eq_left (sub_nonpos.mpr (hkeq ▸ hj0_le))] at hstep
            have hzero : backlogM (X ω) (g (k.val + 2)) = 0 :=
              le_antisymm hstep (backlogM_nonneg (hX.rightContinuous ω) _)
            have hle_c : g (k.val + 2) ≤ c l :=
              (hg_mono (by omega : k.val + 2 ≤ N)).trans (hgN ▸ hc l)
            rw [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame
              hle_c hzero]
            exact hfut l
          · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))
            dsimp only [G]; rw [dite_eq_left hklt]; exact ⟨hFk, hinc_pos⟩
    have hG_le : ∀ k : Fin N, P (G k) ≤ P (F k) * ENNReal.ofReal (rate * h) := fun k => by
      dsimp only [G]; split_ifs with hk
      · dsimp only [F]; rw [dite_eq_left hk]
        exact measure_past_grid_jump_le hX hA hh ha hb k.val
      · rw [measure_empty]; exact zero_le
    have hH_le : ∀ k : Fin N, P (H k) ≤ P (F k) * P E_fut := fun k => by
      dsimp only [H]; split_ifs with hk
      · dsimp only [F]; rw [dite_eq_left hk]
        have hle_c : ∀ l, g (k.val + 2) ≤ c l := fun l =>
          (hg_mono (by omega : k.val + 2 ≤ N)).trans (hgN ▸ hc l)
        exact (measure_past_grid_idle_le hX hA hh ha hb k.val hle_c).trans
          (mul_le_mul' le_rfl (hpost_sub _ hle_c))
      · dsimp only [F]; rw [dite_eq_right hk]
        have hle_c : ∀ l, g N ≤ c l := fun l => hgN ▸ hc l
        exact (measure_past_grid_idle_last_le hX hA hh ha hb N hle_c).trans
          (mul_le_mul' le_rfl (hpost_sub _ hle_c))
    have hG_sum : P (⋃ k : Fin N, G k)
        ≤ P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * ENNReal.ofReal (rate * h) := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => hG_le k).trans ?_)
      rw [← Finset.sum_mul]; exact mul_le_mul' hF_sum le_rfl
    have hH_sum : P (⋃ k : Fin N, H k)
        ≤ P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => hH_le k).trans ?_)
      rw [← Finset.sum_mul]; exact mul_le_mul' hF_sum le_rfl
    have h_eq : s / ((n : ℝ) + 1) = h := by dsimp only [h, N]; push_cast; rfl
    dsimp only; rw [h_eq]
    refine (measure_mono_ae hcover_ae).trans ?_
    refine (measure_union_le _ _).trans (add_le_add ?_ hH_sum)
    refine (measure_union_le _ _).trans (add_le_add ?_ hG_sum)
    exact measure_union_le _ _
  have hanti : Antitone fun n : ℕ =>
      {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)} :=
    fun n₁ n₂ hle ω ⟨hpos, hbd⟩ => ⟨hpos, hbd.trans (div_le_div_of_nonneg_left hs.le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1))⟩
  have hinter :
      (⋂ n : ℕ, {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)}) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have h0 := Set.mem_iInter.mp hω 0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos h0.1 hs)
    have hle := (Set.mem_iInter.mp hω n).2
    have hmul : s / ((n : ℝ) + 1) < backlogM (X ω) u := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (lt_div_iff₀ hs).mp hn
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at h1; linarith
    linarith
  have hlim1 : Tendsto (fun n : ℕ =>
      P {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P)
      (s := fun n : ℕ => {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)})
      (fun n : ℕ => (nullMeasurableSet_backlogM_gt hX u 0).inter
        (nullMeasurableSet_backlogM_le hX u (s / ((n : ℝ) + 1))))
      hanti ⟨0, measure_ne_top P _⟩
    rwa [hinter, measure_empty] at h
  have hlim2 : Tendsto (fun n : ℕ => ENNReal.ofReal (rate * (s / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => rate * (s * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (rate * (s * 0))) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s |>.const_mul rate
    simp only [mul_zero, mul_one_div] at h0
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  have hlim_rhs : Tendsto (fun n : ℕ =>
      P (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
        + P {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)}
        + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u})
            * ENNReal.ofReal (rate * (s / ((n : ℝ) + 1)))
        + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut) atTop
      (𝓝 (P (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
        + 0 + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * 0
        + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut)) :=
    ((tendsto_const_nhds.add hlim1).add
      (ENNReal.Tendsto.const_mul hlim2 (Or.inr (measure_ne_top P _)))).add tendsto_const_nhds
  simp only [add_zero, mul_zero] at hlim_rhs
  exact ge_of_tendsto' hlim_rhs hgrid

/-- **Sharp two-time backlog survival bound** (`measure_two_backlogM_pos_le_busy_add_load_sq`):
replaces the loose linear `load * (rate * s)` restart penalty of
`FastArqBounds.measure_two_backlogM_pos_le` with the sharp `P(0 < V 0) ^ 2` independent-restart
bound. -/
theorem measure_two_backlogM_pos_le_busy_add_load_sq (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) {t₀ t₁ s : Time}
    (hs : 0 ≤ s) (ht : t₀ + s ≤ t₁) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
      ≤ P {ω | s < backlogM (X ω) t₀ + (X ω (t₀ + s) - X ω t₀)}
        + P {ω | 0 < backlogM (X ω) 0} ^ 2 := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · refine (measure_mono fun ω hω => ?_).trans (le_add_right le_rfl)
    simp only [Set.mem_ofPred_eq, add_zero, sub_self] at hω ⊢; exact hω.1
  · have hm := measure_past_inter_pos_le hX hμ hstab hs_pos
      (p := 0) (q := 0) (d := 1) (a := Fin.elim0) (b₁ := Fin.elim0) (b₂ := Fin.elim0)
      (c := ![t₁]) (fun i => i.elim0) (fun j => j.elim0)
      (fun l => by fin_cases l; exact ht) MeasurableSet.univ
    have hlhs : {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
        = (fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
            fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
          ∩ {ω | 0 < backlogM (X ω) t₀}
          ∩ {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₁] l)} := by
      ext ω; simp
    rw [hlhs]
    refine hm.trans (add_le_add (measure_mono fun ω hω => ?_) ?_)
    · have h1 : 0 < backlogM (X ω) (t₀ + s) := hω.1.2.1
      have h2 : backlogM (X ω) (t₀ + s) ≤ backlogM (X ω) t₀ + (X ω (t₀ + s) - X ω t₀) - s :=
        hω.1.2.2
      change s < backlogM (X ω) t₀ + (X ω (t₀ + s) - X ω t₀); linarith
    · have h1 : P ((fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
          fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
          ∩ {ω | 0 < backlogM (X ω) t₀}) = P {ω | 0 < backlogM (X ω) 0} := by
        rw [Set.preimage_univ, Set.univ_inter]
        exact (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi
      have h2 : P {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₁] l)}
          = P {ω | 0 < backlogM (X ω) 0} := by
        have : {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₁] l)} = {ω | 0 < backlogM (X ω) t₁} := by
          ext ω; simp
        rw [this]
        exact (identDistrib_backlogM hX t₁ 0).measure_mem_eq measurableSet_Ioi
      rw [h1, h2, sq]

/-- Stationarity of the busy-period sum `backlogM (X ω) t + (X ω (t + s) - X ω t)`. -/
private theorem measure_busy_shift_eq (hX : EpisodeProcess rate μ X P) (t t' : Time) {s : ℝ}
    (hs : 0 ≤ s) :
    P {ω | s < backlogM (X ω) t + (X ω (t + s) - X ω t)}
      = P {ω | s < backlogM (X ω) t' + (X ω (t' + s) - X ω t')} := by
  have _ : IsProbabilityMeasure P := hX.prob
  have h1 : IdentDistrib (fun ω => backlogM (X ω) t) (fun ω => backlogM (X ω) t') P P :=
    identDistrib_backlogM hX t t'
  have h2 : IdentDistrib (fun ω => X ω (t + s) - X ω t) (fun ω => X ω (t' + s) - X ω t') P P := by
    have hl1 := hX.law t (t + s) (by linarith)
    have hl2 := hX.law t' (t' + s) (by linarith)
    rw [add_sub_cancel_left] at hl1 hl2
    exact ⟨hl1.aemeasurable, hl2.aemeasurable, hl1.map_eq.trans hl2.map_eq.symm⟩
  have hind1 := indepFun_backlogM_later_increment hX (t := t) (u := t) le_rfl hs
  have hind2 := indepFun_backlogM_later_increment hX (t := t') (u := t') le_rfl hs
  have hprod : IdentDistrib
      (fun ω => (backlogM (X ω) t, X ω (t + s) - X ω t))
      (fun ω => (backlogM (X ω) t', X ω (t' + s) - X ω t')) P P := by
    refine ⟨(hX.aemeasurable_backlogM t).prodMk h2.aemeasurable_fst,
      (hX.aemeasurable_backlogM t').prodMk h2.aemeasurable_snd, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hX.aemeasurable_backlogM t)
        h2.aemeasurable_fst).mp hind1,
      (indepFun_iff_map_prod_eq_prod_map_map (hX.aemeasurable_backlogM t')
        h2.aemeasurable_snd).mp hind2, h1.map_eq, h2.map_eq]
  exact (hprod.comp (measurable_fst.add measurable_snd)).measure_mem_eq measurableSet_Ioi

/-- **Sharp three-time backlog survival bound** (`measure_three_backlogM_pos_le`):
for any three times `t₀ + s₁ ≤ t₁` and `t₁ + s₂ ≤ t₂` (`s₁, s₂ ≥ 0`),
`P(0 < V t₀ ∧ 0 < V t₁ ∧ 0 < V t₂) ≤ busy(s₁ + s₂) + busy(s₁)*load + load*busy(s₂) + load^3`. -/
theorem measure_three_backlogM_pos_le (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) {t₀ t₁ t₂ s₁ s₂ : Time}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (ht₁ : t₀ + s₁ ≤ t₁) (ht₂ : t₁ + s₂ ≤ t₂) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      ≤ P {ω | s₁ + s₂ < backlogM (X ω) 0 + (X ω (s₁ + s₂) - X ω 0)}
        + P {ω | s₁ < backlogM (X ω) 0 + (X ω s₁ - X ω 0)} * P {ω | 0 < backlogM (X ω) 0}
        + P {ω | 0 < backlogM (X ω) 0} * P {ω | s₂ < backlogM (X ω) 0 + (X ω s₂ - X ω 0)}
        + P {ω | 0 < backlogM (X ω) 0} ^ 3 := by
  have _ : IsProbabilityMeasure P := hX.prob
  have hload_eq : ∀ t, P {ω | 0 < backlogM (X ω) t} = P {ω | 0 < backlogM (X ω) 0} := fun t =>
    (identDistrib_backlogM hX t 0).measure_mem_eq measurableSet_Ioi
  rcases hs₁.eq_or_lt with rfl | hs₁_pos
  · simp only [zero_add, sub_self, add_zero]
    refine ((measure_mono (t := {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₂})
      (by rintro ω ⟨h0, _, h2⟩; exact ⟨h0, h2⟩)).trans
      (measure_two_backlogM_pos_le_busy_add_load_sq hX hμ hstab hs₂ (by linarith))).trans ?_
    rw [measure_busy_shift_eq hX t₀ 0 hs₂, zero_add, sq]
    exact (le_add_right le_rfl).trans (le_add_right le_rfl)
  rcases hs₂.eq_or_lt with rfl | hs₂_pos
  · simp only [add_zero, sub_self]
    refine ((measure_mono (t := {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁})
      (by rintro ω ⟨h0, h1, _⟩; exact ⟨h0, h1⟩)).trans
      (measure_two_backlogM_pos_le_busy_add_load_sq hX hμ hstab hs₁_pos.le ht₁)).trans ?_
    rw [measure_busy_shift_eq hX t₀ 0 hs₁_pos.le, zero_add, sq]
    refine le_trans ?_ (le_add_right le_rfl)
    rw [add_assoc]; exact add_le_add le_rfl (le_add_left le_rfl)
  have hstep1 := measure_past_inter_pos_le hX hμ hstab hs₁_pos
    (p := 0) (q := 0) (d := 2) (a := Fin.elim0) (b₁ := Fin.elim0) (b₂ := Fin.elim0)
    (c := ![t₁, t₂]) (fun i => i.elim0) (fun j => j.elim0)
    (fun l => by fin_cases l; exact ht₁; dsimp; linarith) MeasurableSet.univ
  have hlhs1 : {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      = (fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
          fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
        ∩ {ω | 0 < backlogM (X ω) t₀}
        ∩ {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)} := by
    ext ω; simp [Fin.forall_fin_two]
  have htwo12 : P {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)}
      ≤ P {ω | s₂ < backlogM (X ω) 0 + (X ω s₂ - X ω 0)} + P {ω | 0 < backlogM (X ω) 0} ^ 2 := by
    rw [show {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)}
        = {ω | 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂} by ext ω; simp [Fin.forall_fin_two]]
    refine (measure_two_backlogM_pos_le_busy_add_load_sq hX hμ hstab hs₂_pos.le ht₂).trans_eq ?_
    rw [measure_busy_shift_eq hX t₁ 0 hs₂_pos.le, zero_add]
  let S_tel : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)) := {v | v.1 1 ≤ v.1 0 + v.2 0 - s₁}
  have hStel_m : MeasurableSet S_tel :=
    measurableSet_le ((measurable_pi_apply (1 : Fin 2)).comp measurable_fst)
      ((((measurable_pi_apply (0 : Fin 2)).comp measurable_fst).add
        ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)).sub (measurable_const (a := s₁)))
  have hstep2 := measure_past_inter_pos_le hX hμ hstab hs₂_pos
    (u := t₀ + s₁) (a := ![t₀, t₀ + s₁]) (b₁ := ![t₀]) (b₂ := ![t₀ + s₁]) (c := ![t₂])
    (fun i => by fin_cases i <;> (dsimp; linarith))
    (fun j => by fin_cases j; exact ⟨by dsimp; linarith, le_rfl⟩)
    (fun l => by fin_cases l; dsimp; linarith) hStel_m
  have hmid_le : P ((fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
        fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
        ∩ {ω | 0 < backlogM (X ω) (t₀ + s₁)
            ∧ backlogM (X ω) (t₀ + s₁) ≤ backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀) - s₁}
        ∩ {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)})
      ≤ P {ω | s₁ + s₂ < backlogM (X ω) 0 + (X ω (s₁ + s₂) - X ω 0)}
        + P {ω | s₁ < backlogM (X ω) 0 + (X ω s₁ - X ω 0)} * P {ω | 0 < backlogM (X ω) 0} := by
    have hsub1 : (fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
          fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
          ∩ {ω | 0 < backlogM (X ω) (t₀ + s₁)
              ∧ backlogM (X ω) (t₀ + s₁) ≤ backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀) - s₁}
          ∩ {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)}
        ⊆ (fun ω => (fun i => backlogM (X ω) (![t₀, t₀ + s₁] i),
            fun j => X ω (![t₀ + s₁] j) - X ω (![t₀] j))) ⁻¹' S_tel
          ∩ {ω | 0 < backlogM (X ω) (t₀ + s₁)}
          ∩ {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₂] l)} := by
      rintro ω ⟨⟨_, hpos, hle⟩, hfut⟩
      exact ⟨⟨hle, hpos⟩, fun l => by fin_cases l; exact hfut 1⟩
    refine ((measure_mono hsub1).trans hstep2).trans (add_le_add ?_ ?_)
    · refine (measure_mono (t := {ω | s₁ + s₂ < backlogM (X ω) t₀
          + (X ω (t₀ + (s₁ + s₂)) - X ω t₀)}) fun ω hω => ?_).trans_eq
        (by simpa using measure_busy_shift_eq hX t₀ 0 (add_nonneg hs₁_pos.le hs₂_pos.le))
      have h1 : backlogM (X ω) (t₀ + s₁) ≤ backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀) - s₁ :=
        hω.1.1
      have h2 : 0 < backlogM (X ω) (t₀ + s₁ + s₂) := hω.1.2.1
      have h3 : backlogM (X ω) (t₀ + s₁ + s₂)
          ≤ backlogM (X ω) (t₀ + s₁) + (X ω (t₀ + s₁ + s₂) - X ω (t₀ + s₁)) - s₂ := hω.1.2.2
      rw [add_assoc] at h2 h3
      change s₁ + s₂ < backlogM (X ω) t₀ + (X ω (t₀ + (s₁ + s₂)) - X ω t₀); linarith
    · have hfst : P ((fun ω => (fun i => backlogM (X ω) (![t₀, t₀ + s₁] i),
            fun j => X ω (![t₀ + s₁] j) - X ω (![t₀] j))) ⁻¹' S_tel
            ∩ {ω | 0 < backlogM (X ω) (t₀ + s₁)})
          ≤ P {ω | s₁ < backlogM (X ω) 0 + (X ω s₁ - X ω 0)} := by
        refine (measure_mono (t := {ω | s₁ < backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀)})
          (by rintro ω ⟨hle, hpos⟩
              change backlogM (X ω) (t₀ + s₁) ≤ backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀) - s₁
                at hle
              change 0 < backlogM (X ω) (t₀ + s₁) at hpos
              change s₁ < backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀); linarith)).trans_eq
          (by simpa using measure_busy_shift_eq hX t₀ 0 hs₁_pos.le)
      have hsnd : P {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₂] l)}
          = P {ω | 0 < backlogM (X ω) 0} := by
        rw [show {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₂] l)} = {ω | 0 < backlogM (X ω) t₂}
          by ext ω; simp]
        exact hload_eq t₂
      rw [hsnd]; exact mul_le_mul' hfst le_rfl
  rw [hlhs1]
  refine hstep1.trans ?_
  have hfst0 : P ((fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
        fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
        ∩ {ω | 0 < backlogM (X ω) t₀}) = P {ω | 0 < backlogM (X ω) 0} := by
    rw [Set.preimage_univ, Set.univ_inter]; exact hload_eq t₀
  rw [hfst0]
  refine (add_le_add hmid_le (mul_le_mul' le_rfl htwo12)).trans_eq ?_
  have hcube : P {ω | 0 < backlogM (X ω) 0} * P {ω | 0 < backlogM (X ω) 0} ^ 2
      = P {ω | 0 < backlogM (X ω) 0} ^ 3 := by rw [← pow_succ']
  rw [mul_add, hcube, ← add_assoc]

/-! ### Compound-Poisson Increment Tails, `epBusyStaircase`, `epTwiceSharp`, and `epThreeSharp` -/

/-- Compound-Poisson increment tail upper bound on `P(x < X(t + s) - X(t))`:
minimum of the Poisson onset bound `e.rate * s` and the 1st-order exact two-phase jump tail
plus 2nd-order Chernoff remainder using `E` (upper bound on `exp (-·)`) and `Ep` (upper bound on
`exp (+·)`). -/
def epIncTail (e : TwoPhaseEpisodes) (E Ep : ℝ → ℝ) (s x : ℝ) : ℝ :=
  min (e.rate * s)
    (e.rate * s * (e.weight * E (e.rate₁ * x) + (1 - e.weight) * E (e.rate₂ * x))
      + (e.rate * s * e.mgf) ^ 2 / 2 * Ep (e.rate * s * (e.mgf - 1)) * E (e.tilt * x))

theorem epIncTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hEp : Real.exp (e.rate * s * (e.mgf - 1)) ≤ Ep (e.rate * s * (e.mgf - 1))) :
    0 ≤ epIncTail e E Ep s x := by
  have hE0 : ∀ z, 0 ≤ z → 0 ≤ E z := fun z hz => (Real.exp_pos _).le.trans (hE z hz)
  have hEp0 : 0 ≤ Ep (e.rate * s * (e.mgf - 1)) := (Real.exp_pos _).le.trans hEp
  have hr := hv.rate_nonneg
  have hw := hv.weight_nonneg
  have h1w := hv.one_sub_weight_nonneg
  unfold epIncTail
  exact le_min (mul_nonneg hr hs) (add_nonneg
    (mul_nonneg (mul_nonneg hr hs) (add_nonneg
      (mul_nonneg hw (hE0 _ (mul_nonneg hv.rate₁_pos.le hx)))
      (mul_nonneg h1w (hE0 _ (mul_nonneg hv.rate₂_pos.le hx)))))
    (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) hEp0)
      (hE0 _ (mul_nonneg hv.tilt_pos.le hx))))

/-- **Compound-Poisson increment tail bound** (`measure_epInc_gt_le`):
`P(x < X(t + s) - X(t)) ≤ ofReal (epIncTail e E Ep s x)` for all `s ≥ 0, x ≥ 0`. -/
theorem measure_epInc_gt_le {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    (hX : EpisodeProcess e.rate e.law X P) (t : Time) {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hEp : Real.exp (e.rate * s * (e.mgf - 1)) ≤ Ep (e.rate * s * (e.mgf - 1))) :
    P {ω | x < X ω (t + s) - X ω t} ≤ ENNReal.ofReal (epIncTail e E Ep s x) := by
  have _ : IsProbabilityMeasure P := hX.prob
  have hrs : 0 ≤ e.rate * s := mul_nonneg hv.rate_nonneg hs
  rw [epIncTail, ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · refine (measure_mono fun ω hω => lt_of_le_of_lt hx hω).trans
      ((measure_increment_pos_le hX t hs).trans (ENNReal.ofReal_le_ofReal ?_))
    linarith [Real.add_one_le_exp (-(e.rate * s))]
  · have hlaw := hX.law t (t + s) (by linarith)
    rw [add_sub_cancel_left] at hlaw
    set c : ℝ≥0 := Real.toNNReal (e.rate * s)
    have hc : (c : ℝ) = e.rate * s := Real.coe_toNNReal _ hrs
    have hmap : P {ω | x < X ω (t + s) - X ω t} = GenerativeWorld.pauseLaw c e.law (Set.Ioi x) := by
      change P ((fun ω => X ω (t + s) - X ω t) ⁻¹' Set.Ioi x) = _
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
    rw [hmap, GenerativeWorld.pauseLaw, Measure.sum_apply _ measurableSet_Ioi]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : GenerativeWorld.sumLaw e.law 0 (Set.Ioi x) = 0 := by
      rw [GenerativeWorld.sumLaw, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem (by simp [hx])]
    have h1 : GenerativeWorld.sumLaw e.law 1 (Set.Ioi x) = e.law (Set.Ioi x) := by
      have _ := hv.subExp.prob
      rw [GenerativeWorld.sumLaw, GenerativeWorld.sumLaw, Measure.dirac_zero_conv]
    have h1_le : poissonMeasure c {1} * e.law (Set.Ioi x)
        ≤ ENNReal.ofReal (e.rate * s * (e.weight * E (e.rate₁ * x)
            + (1 - e.weight) * E (e.rate₂ * x))) := by
      have hp1 : poissonMeasure c {1} ≤ ENNReal.ofReal (e.rate * s) := by
        rw [poissonMeasure_singleton, hc]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        exact mul_le_of_le_one_left hrs (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hrs))
      have hlaw1 : e.law (Set.Ioi x)
          ≤ ENNReal.ofReal (e.weight * E (e.rate₁ * x) + (1 - e.weight) * E (e.rate₂ * x)) := by
        simp only [TwoPhaseEpisodes.law, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, expMeasure_Ioi hv.rate₁_pos hx,
          expMeasure_Ioi hv.rate₂_pos hx]
        rw [← ENNReal.ofReal_mul hv.weight_nonneg, ← ENNReal.ofReal_mul hv.one_sub_weight_nonneg,
          ← ENNReal.ofReal_add (mul_nonneg hv.weight_nonneg (Real.exp_pos _).le)
            (mul_nonneg hv.one_sub_weight_nonneg (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [neg_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hE _ (mul_nonneg hv.rate₁_pos.le hx)) hv.weight_nonneg)
          (mul_le_mul_of_nonneg_left (hE _ (mul_nonneg hv.rate₂_pos.le hx))
            hv.one_sub_weight_nonneg)
      rw [ENNReal.ofReal_mul hrs]; exact mul_le_mul' hp1 hlaw1
    have hge2_step : ∀ n : ℕ, GenerativeWorld.sumLaw e.law n (Set.Ioi x)
        ≤ ENNReal.ofReal (Real.exp (-e.tilt * x)) * ENNReal.ofReal (e.mgf ^ n) := fun n => by
      have hsub : Set.Ioi x ⊆ {y | ENNReal.ofReal (Real.exp (e.tilt * x))
          ≤ ENNReal.ofReal (Real.exp (e.tilt * y))} := fun _ hy =>
        ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hy) hv.tilt_pos.le))
      have hmk : ENNReal.ofReal (Real.exp (e.tilt * x)) * GenerativeWorld.sumLaw e.law n (Set.Ioi x)
          ≤ ENNReal.ofReal (e.mgf ^ n) :=
        (mul_le_mul' le_rfl (measure_mono hsub)).trans
          ((mul_meas_ge_le_lintegral₀ (by fun_prop) _).trans (sumLaw_lintegral_exp_le hv.subExp n))
      rw [show GenerativeWorld.sumLaw e.law n (Set.Ioi x)
          = (ENNReal.ofReal (Real.exp (e.tilt * x)))⁻¹
              * (ENNReal.ofReal (Real.exp (e.tilt * x))
                  * GenerativeWorld.sumLaw e.law n (Set.Ioi x)) by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
              ENNReal.ofReal_ne_top, one_mul]]
      refine (mul_le_mul' le_rfl hmk).trans_eq ?_
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul]
    have hM0 : 0 ≤ e.mgf := zero_le_one.trans hv.subExp.one_le_M
    have hC0 : 0 ≤ Real.exp (-e.tilt * x) := (Real.exp_pos _).le
    have htail2 : ∑' n, poissonMeasure c {n + 1 + 1}
          * GenerativeWorld.sumLaw e.law (n + 1 + 1) (Set.Ioi x)
        ≤ ENNReal.ofReal ((e.rate * s * e.mgf) ^ 2 / 2
            * Ep (e.rate * s * (e.mgf - 1)) * E (e.tilt * x)) := by
      have hsum : HasSum (fun n : ℕ =>
            Real.exp (-e.tilt * x) * (((c : ℝ) * e.mgf) ^ 2 / 2 * Real.exp (-(c : ℝ)))
              * (((c : ℝ) * e.mgf) ^ n / (n.factorial : ℝ)))
          (Real.exp (-e.tilt * x)
            * (((c : ℝ) * e.mgf) ^ 2 / 2 * Real.exp ((c : ℝ) * (e.mgf - 1)))) := by
        have h1 := (NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) * e.mgf)).mul_left
          (Real.exp (-e.tilt * x) * (((c : ℝ) * e.mgf) ^ 2 / 2 * Real.exp (-(c : ℝ))))
        have he : Real.exp (-e.tilt * x) * (((c : ℝ) * e.mgf) ^ 2 / 2 * Real.exp (-(c : ℝ)))
              * Real.exp ((c : ℝ) * e.mgf)
            = Real.exp (-e.tilt * x)
              * (((c : ℝ) * e.mgf) ^ 2 / 2 * Real.exp ((c : ℝ) * (e.mgf - 1))) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring
        rwa [← Real.exp_eq_exp_ℝ, he] at h1
      have htsum : ∑' n, poissonMeasure c {n + 1 + 1}
            * GenerativeWorld.sumLaw e.law (n + 1 + 1) (Set.Ioi x)
          ≤ ENNReal.ofReal (Real.exp (-e.tilt * x)
              * (((c : ℝ) * e.mgf) ^ 2 / 2 * Real.exp ((c : ℝ) * (e.mgf - 1)))) := by
        rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable]
        refine tsum_le_tsum fun n => ?_
        refine (mul_le_mul' (poissonMeasure_singleton c (n + 1 + 1)).le
          (hge2_step (n + 1 + 1))).trans ?_
        rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfac : (2 : ℝ) * n.factorial ≤ (n + 1 + 1).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast
          have hf : (0 : ℝ) < n.factorial := by positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hf.le]
        have hf : (0 : ℝ) < n.factorial := by positivity
        rw [show Real.exp (-(c : ℝ)) * (c : ℝ) ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ)
              * (Real.exp (-e.tilt * x) * e.mgf ^ (n + 1 + 1))
            = Real.exp (-(c : ℝ)) * Real.exp (-e.tilt * x) * ((c : ℝ) * e.mgf) ^ (n + 1 + 1)
              * (1 / ((n + 1 + 1).factorial : ℝ)) by rw [mul_pow]; ring,
          show Real.exp (-e.tilt * x) * (((c : ℝ) * e.mgf) ^ 2 / 2 * Real.exp (-(c : ℝ)))
              * (((c : ℝ) * e.mgf) ^ n / (n.factorial : ℝ))
            = Real.exp (-(c : ℝ)) * Real.exp (-e.tilt * x) * ((c : ℝ) * e.mgf) ^ (n + 1 + 1)
              * (1 / (2 * (n.factorial : ℝ))) by rw [pow_add, pow_add]; field_simp]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) hfac) (by positivity)
      refine htsum.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hc, neg_mul]
      have h1 := hE (e.tilt * x) (mul_nonneg hv.tilt_pos.le hx)
      have hEp0 : 0 ≤ Ep (e.rate * s * (e.mgf - 1)) := (Real.exp_pos _).le.trans hEp
      have hsq0 : 0 ≤ (e.rate * s * e.mgf) ^ 2 / 2 := by positivity
      calc Real.exp (-(e.tilt * x))
              * ((e.rate * s * e.mgf) ^ 2 / 2 * Real.exp (e.rate * s * (e.mgf - 1)))
          = (e.rate * s * e.mgf) ^ 2 / 2 * Real.exp (e.rate * s * (e.mgf - 1))
              * Real.exp (-(e.tilt * x)) := by ring
        _ ≤ (e.rate * s * e.mgf) ^ 2 / 2 * Ep (e.rate * s * (e.mgf - 1))
              * E (e.tilt * x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hEp hsq0) h1 (Real.exp_pos _).le
              (mul_nonneg hsq0 hEp0)
    rw [h0, mul_zero, zero_add, h1]
    have hE0 : ∀ z, 0 ≤ z → 0 ≤ E z := fun z hz => (Real.exp_pos _).le.trans (hE z hz)
    have hEp0 : 0 ≤ Ep (e.rate * s * (e.mgf - 1)) := (Real.exp_pos _).le.trans hEp
    rw [ENNReal.ofReal_add (mul_nonneg hrs (add_nonneg
        (mul_nonneg hv.weight_nonneg (hE0 _ (mul_nonneg hv.rate₁_pos.le hx)))
        (mul_nonneg hv.one_sub_weight_nonneg (hE0 _ (mul_nonneg hv.rate₂_pos.le hx)))))
      (mul_nonneg (mul_nonneg (by positivity) hEp0) (hE0 _ (mul_nonneg hv.tilt_pos.le hx)))]
    exact add_le_add h1_le htail2

/-- Staircase upper bound on busy-period survival `P(s < V t + (X (t + s) - X t))`. -/
def epBusyStaircase (e : TwoPhaseEpisodes) (E Ep : ℝ → ℝ) (grid : ℕ) (s : ℝ) : ℝ :=
  staircaseStep grid (fun x => min e.load (e.longer E x)) (epIncTail e E Ep s) s

/-- Sharp two-time positive-backlog bound replacing `e.twice`'s linear `load * rate * s`
penalty with `e.load ^ 2`. -/
def epTwiceSharp (e : TwoPhaseEpisodes) (E Ep : ℝ → ℝ) (grid : ℕ) (s : ℝ) : ℝ :=
  min e.load (epBusyStaircase e E Ep grid (e.used s) + e.load ^ 2)

/-- Sharp three-time positive-backlog bound with `e.load ^ 3` independent-restart term. -/
def epThreeSharp (e : TwoPhaseEpisodes) (E Ep : ℝ → ℝ) (grid : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  min (epTwiceSharp e E Ep grid (s₁ + s₂))
    (epBusyStaircase e E Ep grid (e.used s₁ + e.used s₂)
      + epBusyStaircase e E Ep grid (e.used s₁) * e.load
      + e.load * epBusyStaircase e E Ep grid (e.used s₂)
      + e.load ^ 3)

theorem epBusyStaircase_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (grid : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hEp : Real.exp (e.rate * s * (e.mgf - 1)) ≤ Ep (e.rate * s * (e.mgf - 1))) :
    0 ≤ epBusyStaircase e E Ep grid s :=
  staircaseStep_nonneg hs
    (fun _ hx => le_min hv.load_nonneg (hv.longer_nonneg hE hx))
    (fun _ hx => epIncTail_nonneg hv hE hs hx hEp)

theorem epTwiceSharp_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (grid : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hEp : Real.exp (e.rate * e.used s * (e.mgf - 1)) ≤ Ep (e.rate * e.used s * (e.mgf - 1))) :
    0 ≤ epTwiceSharp e E Ep grid s :=
  le_min hv.load_nonneg (add_nonneg (epBusyStaircase_nonneg hv hE grid (hv.used_nonneg hs) hEp)
    (sq_nonneg _))

private theorem ep_used_add_le {e : TwoPhaseEpisodes} (hspan : 0 ≤ e.span) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    e.used (s₁ + s₂) ≤ e.used s₁ + e.used s₂ := by
  unfold TwoPhaseEpisodes.used
  split_ifs <;> linarith

theorem epThreeSharp_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (grid : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hEp : ∀ u, 0 ≤ u → u ≤ e.used s₁ + e.used s₂ →
      Real.exp (e.rate * u * (e.mgf - 1)) ≤ Ep (e.rate * u * (e.mgf - 1))) :
    0 ≤ epThreeSharp e E Ep grid s₁ s₂ := by
  have hu₁ := hv.used_nonneg hs₁
  have hu₂ := hv.used_nonneg hs₂
  have h1 := epTwiceSharp_nonneg hv hE grid (add_nonneg hs₁ hs₂)
    (hEp _ (hv.used_nonneg (add_nonneg hs₁ hs₂)) (ep_used_add_le hv.span_nonneg hs₁ hs₂))
  have hb12 :=
    epBusyStaircase_nonneg hv hE grid (add_nonneg hu₁ hu₂) (hEp _ (add_nonneg hu₁ hu₂) le_rfl)
  have hb1 := epBusyStaircase_nonneg hv hE grid hu₁ (hEp _ hu₁ (by linarith))
  have hb2 := epBusyStaircase_nonneg hv hE grid hu₂ (hEp _ hu₂ (by linarith))
  have hl := hv.load_nonneg
  exact le_min h1 (by positivity)

/-- **Busy-period survival bound** (`measure_epBusy_le`):
`P(s < V t + (X (t + s) - X t)) ≤ ofReal (epBusyStaircase e E Ep grid s)`. -/
theorem measure_epBusy_le {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {grid : ℕ} (hgrid : 0 < grid)
    (hX : EpisodeProcess e.rate e.law X P) (t : Time) {s : ℝ} (hs : 0 ≤ s)
    (hEp : Real.exp (e.rate * s * (e.mgf - 1)) ≤ Ep (e.rate * s * (e.mgf - 1))) :
    P {ω | s < backlogM (X ω) t + (X ω (t + s) - X ω t)}
      ≤ ENNReal.ofReal (epBusyStaircase e E Ep grid s) := by
  have hind := indepFun_backlogM_later_increment hX (t := t) (u := t) le_rfl hs
  have hU_le : ∀ x, 0 ≤ x → P {ω | x < backlogM (X ω) t}
      ≤ ENNReal.ofReal (min e.load (e.longer E x)) := fun x hx => by
    rw [ENNReal.ofReal_min]
    refine le_min ?_ (hv.measure_gt_le hE hX t hx)
    exact (measure_mono fun ω hω => lt_of_le_of_lt hx hω).trans (hv.measure_pos_le hX t)
  have hV_le : ∀ x, 0 ≤ x → P {ω | x < X ω (t + s) - X ω t}
      ≤ ENNReal.ofReal (epIncTail e E Ep s x) := fun x hx =>
    measure_epInc_gt_le hv hE hX t hs hx hEp
  have hcross : ∀ k : Fin grid,
      P ({ω | uniformGridPts grid s k.castSucc < backlogM (X ω) t}
          ∩ {ω | uniformGridPts grid s (Fin.last grid) - uniformGridPts grid s k.succ
              < X ω (t + s) - X ω t})
        ≤ P {ω | uniformGridPts grid s k.castSucc < backlogM (X ω) t}
          * ENNReal.ofReal (epIncTail e E Ep s
              (uniformGridPts grid s (Fin.last grid) - uniformGridPts grid s k.succ)) := fun k => by
    rw [show {ω | uniformGridPts grid s k.castSucc < backlogM (X ω) t}
        = (fun ω => backlogM (X ω) t) ⁻¹' Set.Ioi _ from rfl,
      show {ω | uniformGridPts grid s (Fin.last grid) - uniformGridPts grid s k.succ
          < X ω (t + s) - X ω t}
        = (fun ω => X ω (t + s) - X ω t) ⁻¹' Set.Ioi _ from rfl,
      hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi]
    exact mul_le_mul' le_rfl (hV_le _ (sub_nonneg.mpr (uniformGridPts_mono hs (Fin.le_last _))))
  have hmain := measure_add_gt_le_staircase (uniformGridPts_zero grid s) (uniformGridPts_mono hs)
    (fun _ hx => le_min hv.load_nonneg (hv.longer_nonneg hE hx))
    (fun _ hx => epIncTail_nonneg hv hE hs hx hEp) hU_le hV_le hcross
  rwa [uniformGridPts_last hgrid s] at hmain

/-- **Sharp two-time survival bound for `TwoPhaseEpisodes`** (`measure_epTwo_sharp_le`). -/
theorem measure_epTwo_sharp_le {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {grid : ℕ} (hgrid : 0 < grid)
    (hX : EpisodeProcess e.rate e.law X P) {t₀ t₁ s : Time} (hs : 0 ≤ s) (ht : t₀ + s ≤ t₁)
    (hEp : Real.exp (e.rate * e.used s * (e.mgf - 1)) ≤ Ep (e.rate * e.used s * (e.mgf - 1))) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
      ≤ ENNReal.ofReal (epTwiceSharp e E Ep grid s) := by
  have hu := hv.used_nonneg hs
  rw [epTwiceSharp, ENNReal.ofReal_min]
  refine le_min ((measure_mono (by rintro ω ⟨h0, _⟩; exact h0)).trans (hv.measure_pos_le hX t₀)) ?_
  refine (measure_two_backlogM_pos_le_busy_add_load_sq hX hv.subExp hv.stable hu
    ((add_le_add le_rfl (e.used_le s)).trans ht)).trans ?_
  rw [ENNReal.ofReal_add (epBusyStaircase_nonneg hv hE grid hu hEp) (sq_nonneg _),
    ENNReal.ofReal_pow hv.load_nonneg]
  exact add_le_add (measure_epBusy_le hv hE hgrid hX t₀ hu hEp)
    (pow_le_pow_left' (hv.measure_pos_le hX 0) 2)

/-- **Sharp three-time survival bound for `TwoPhaseEpisodes`** (`measure_epThree_sharp_le`). -/
theorem measure_epThree_sharp_le {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {grid : ℕ} (hgrid : 0 < grid)
    (hX : EpisodeProcess e.rate e.law X P) {t₀ t₁ t₂ s₁ s₂ : Time}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (ht₁ : t₀ + s₁ ≤ t₁) (ht₂ : t₁ + s₂ ≤ t₂)
    (hEp : ∀ u, 0 ≤ u → u ≤ e.used s₁ + e.used s₂ →
      Real.exp (e.rate * u * (e.mgf - 1)) ≤ Ep (e.rate * u * (e.mgf - 1))) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      ≤ ENNReal.ofReal (epThreeSharp e E Ep grid s₁ s₂) := by
  have hu₁ := hv.used_nonneg hs₁
  have hu₂ := hv.used_nonneg hs₂
  have hEp12 := hEp _ (add_nonneg hu₁ hu₂) le_rfl
  have hEp1 := hEp _ hu₁ (by linarith)
  have hEp2 := hEp _ hu₂ (by linarith)
  have hEp_sum :=
    hEp _ (hv.used_nonneg (add_nonneg hs₁ hs₂)) (ep_used_add_le hv.span_nonneg hs₁ hs₂)
  rw [epThreeSharp, ENNReal.ofReal_min]
  refine le_min ((measure_mono (t := {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₂})
      (by rintro ω ⟨h0, _, h2⟩; exact ⟨h0, h2⟩)).trans
    (measure_epTwo_sharp_le hv hE hgrid hX (add_nonneg hs₁ hs₂) (by linarith) hEp_sum)) ?_
  refine (measure_three_backlogM_pos_le hX hv.subExp hv.stable hu₁ hu₂
    ((add_le_add le_rfl (e.used_le s₁)).trans ht₁)
    ((add_le_add le_rfl (e.used_le s₂)).trans ht₂)).trans ?_
  have hb12 := epBusyStaircase_nonneg hv hE grid (add_nonneg hu₁ hu₂) hEp12
  have hb1 := epBusyStaircase_nonneg hv hE grid hu₁ hEp1
  have hb2 := epBusyStaircase_nonneg hv hE grid hu₂ hEp2
  have hl := hv.load_nonneg
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hb12 (by positivity),
    ENNReal.ofReal_mul hb1, ENNReal.ofReal_mul hl, ENNReal.ofReal_pow hl]
  have h0_12 := measure_epBusy_le hv hE hgrid hX 0 (add_nonneg hu₁ hu₂) hEp12
  have h0_1 := measure_epBusy_le hv hE hgrid hX 0 hu₁ hEp1
  have h0_2 := measure_epBusy_le hv hE hgrid hX 0 hu₂ hEp2
  simp only [zero_add] at h0_12 h0_1 h0_2
  exact add_le_add (add_le_add (add_le_add h0_12
    (mul_le_mul' h0_1 (hv.measure_pos_le hX 0)))
    (mul_le_mul' (hv.measure_pos_le hX 0) h0_2))
    (pow_le_pow_left' (hv.measure_pos_le hX 0) 3)

/-! ### Sharp Two-Time & Three-Time `EpisodeLoss` Bounds -/

/-- Sharp two-time `EpisodeLoss` bound using `epTwiceSharp` for all four episode processes. -/
def lossTwiceSharp (E Ep : ℝ → ℝ) (grid : ℕ) (o m c l : TwoPhaseEpisodes) (s : ℝ) : ℝ :=
  epTwiceSharp o E Ep grid s
    + (epTwiceSharp m E Ep grid s + epTwiceSharp c E Ep grid s + 2 * (m.load * c.load))
        * epTwiceSharp l E Ep grid s
    + 2 * (o.load * ((m.load + c.load) * l.load))

/-- Helper: 3-time storm-union bound `S₀ ∩ S₁ ∩ S₂` for two independent processes `m, c`. -/
def pairThreeSharp (E Ep : ℝ → ℝ) (grid : ℕ) (m c : TwoPhaseEpisodes) (s₁ s₂ : ℝ) : ℝ :=
  epThreeSharp m E Ep grid s₁ s₂ + epThreeSharp c E Ep grid s₁ s₂
    + (epTwiceSharp m E Ep grid s₁ + epTwiceSharp m E Ep grid (s₁ + s₂)
        + epTwiceSharp m E Ep grid s₂) * c.load
    + m.load * (epTwiceSharp c E Ep grid s₂ + epTwiceSharp c E Ep grid (s₁ + s₂)
        + epTwiceSharp c E Ep grid s₁)

/-- Sharp three-time `EpisodeLoss` bound for three messages spaced by `s₁` and `s₂`. -/
def lossThreeSharp (E Ep : ℝ → ℝ) (grid : ℕ) (o m c l : TwoPhaseEpisodes) (s₁ s₂ : ℝ) : ℝ :=
  let g1 := (m.load + c.load) * l.load
  let g2 (s : ℝ) :=
    (epTwiceSharp m E Ep grid s + epTwiceSharp c E Ep grid s + 2 * (m.load * c.load))
      * epTwiceSharp l E Ep grid s
  let g3 := pairThreeSharp E Ep grid m c s₁ s₂ * epThreeSharp l E Ep grid s₁ s₂
  epThreeSharp o E Ep grid s₁ s₂ + g3
    + (epTwiceSharp o E Ep grid s₁ + epTwiceSharp o E Ep grid (s₁ + s₂)
        + epTwiceSharp o E Ep grid s₂) * g1
    + o.load * (g2 s₂ + g2 (s₁ + s₂) + g2 s₁)

/-- Reusable 8-case expansion for `P((A₀ ∪ B₀) ∩ (A₁ ∪ B₁) ∩ (A₂ ∪ B₂))` when `A ⊥ B`. -/
private theorem measure_three_union_indep_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} (hind : IndepFun X Y P)
    {A₀ A₁ A₂ : Set α} {B₀ B₁ B₂ : Set β}
    (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hB₀ : MeasurableSet B₀) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    {a₁ a₂_01 a₂_02 a₂_12 a₃ b₁ b₂_01 b₂_02 b₂_12 b₃ : ℝ≥0∞}
    (ha0 : P (X ⁻¹' A₀) ≤ a₁) (ha1 : P (X ⁻¹' A₁) ≤ a₁) (ha2 : P (X ⁻¹' A₂) ≤ a₁)
    (ha01 : P (X ⁻¹' (A₀ ∩ A₁)) ≤ a₂_01) (ha02 : P (X ⁻¹' (A₀ ∩ A₂)) ≤ a₂_02)
    (ha12 : P (X ⁻¹' (A₁ ∩ A₂)) ≤ a₂_12) (ha3 : P (X ⁻¹' (A₀ ∩ A₁ ∩ A₂)) ≤ a₃)
    (hb0 : P (Y ⁻¹' B₀) ≤ b₁) (hb1 : P (Y ⁻¹' B₁) ≤ b₁) (hb2 : P (Y ⁻¹' B₂) ≤ b₁)
    (hb01 : P (Y ⁻¹' (B₀ ∩ B₁)) ≤ b₂_01) (hb02 : P (Y ⁻¹' (B₀ ∩ B₂)) ≤ b₂_02)
    (hb12 : P (Y ⁻¹' (B₁ ∩ B₂)) ≤ b₂_12) (hb3 : P (Y ⁻¹' (B₀ ∩ B₁ ∩ B₂)) ≤ b₃) :
    P ((X ⁻¹' A₀ ∪ Y ⁻¹' B₀) ∩ (X ⁻¹' A₁ ∪ Y ⁻¹' B₁) ∩ (X ⁻¹' A₂ ∪ Y ⁻¹' B₂))
      ≤ a₃ + b₃ + (a₂_01 + a₂_02 + a₂_12) * b₁ + a₁ * (b₂_12 + b₂_02 + b₂_01) := by
  have hcov : (X ⁻¹' A₀ ∪ Y ⁻¹' B₀) ∩ (X ⁻¹' A₁ ∪ Y ⁻¹' B₁) ∩ (X ⁻¹' A₂ ∪ Y ⁻¹' B₂)
      ⊆ (X ⁻¹' (A₀ ∩ A₁ ∩ A₂) ∪ Y ⁻¹' (B₀ ∩ B₁ ∩ B₂))
        ∪ ((X ⁻¹' (A₀ ∩ A₁) ∩ Y ⁻¹' B₂) ∪ (X ⁻¹' (A₀ ∩ A₂) ∩ Y ⁻¹' B₁)
            ∪ (X ⁻¹' (A₁ ∩ A₂) ∩ Y ⁻¹' B₀))
        ∪ ((X ⁻¹' A₀ ∩ Y ⁻¹' (B₁ ∩ B₂)) ∪ (X ⁻¹' A₁ ∩ Y ⁻¹' (B₀ ∩ B₂))
            ∪ (X ⁻¹' A₂ ∩ Y ⁻¹' (B₀ ∩ B₁))) := by
    rintro ω ⟨⟨h0 | h0, h1 | h1⟩, h2 | h2⟩
    · exact Or.inl (Or.inl (Or.inl ⟨⟨h0, h1⟩, h2⟩))
    · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨⟨h0, h1⟩, h2⟩)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨h0, h2⟩, h1⟩)))
    · exact Or.inr (Or.inl (Or.inl ⟨h0, h1, h2⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨⟨h1, h2⟩, h0⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨h1, h0, h2⟩))
    · exact Or.inr (Or.inr ⟨h2, h0, h1⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h0, h1⟩, h2⟩))
  have hmul : ∀ {S : Set α} {T : Set β}, MeasurableSet S → MeasurableSet T →
      P (X ⁻¹' S ∩ Y ⁻¹' T) = P (X ⁻¹' S) * P (Y ⁻¹' T) :=
    fun {S T} hS hT => hind.measure_inter_preimage_eq_mul S T hS hT
  refine (measure_mono hcov).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add ha3 hb3)) ?_)
    refine (measure_union_le _ _).trans ?_
    rw [add_mul, add_mul]
    refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [hmul (hA₀.inter hA₁) hB₂]; exact mul_le_mul' ha01 hb2
    · rw [hmul (hA₀.inter hA₂) hB₁]; exact mul_le_mul' ha02 hb1
    · rw [hmul (hA₁.inter hA₂) hB₀]; exact mul_le_mul' ha12 hb0
  · refine (measure_union_le _ _).trans ?_
    rw [mul_add, mul_add]
    refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [hmul hA₀ (hB₁.inter hB₂)]; exact mul_le_mul' ha0 hb12
    · rw [hmul hA₁ (hB₀.inter hB₂)]; exact mul_le_mul' ha1 hb02
    · rw [hmul hA₂ (hB₀.inter hB₁)]; exact mul_le_mul' ha2 hb01

/-- **Sharp two-time `EpisodeLoss` bound** (`measure_two_episodeLoss_sharp_le`). -/
theorem measure_two_episodeLoss_sharp_le {o m c l : TwoPhaseEpisodes} {Y : Ω → LossPaths}
    (hY : LossModel o m c l Y P) {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {grid : ℕ} (hgrid : 0 < grid) {τ τ' : MessageTimes} {s : ℝ} (hs : 0 ≤ s)
    (h : SpacedBy τ τ' s)
    (hEpo : Real.exp (o.rate * o.used s * (o.mgf - 1)) ≤ Ep (o.rate * o.used s * (o.mgf - 1)))
    (hEpm : Real.exp (m.rate * m.used s * (m.mgf - 1)) ≤ Ep (m.rate * m.used s * (m.mgf - 1)))
    (hEpc : Real.exp (c.rate * c.used s * (c.mgf - 1)) ≤ Ep (c.rate * c.used s * (c.mgf - 1)))
    (hEpl : Real.exp (l.rate * l.used s * (l.mgf - 1)) ≤ Ep (l.rate * l.used s * (l.mgf - 1))) :
    P {ω | EpisodeLoss (Y ω) τ ∧ EpisodeLoss (Y ω) τ'}
      ≤ ENNReal.ofReal (lossTwiceSharp E Ep grid o m c l s) := by
  have ho := hY.outage_valid.load_nonneg
  have hm := hY.medium_valid.load_nonneg
  have hc := hY.channel_valid.load_nonneg
  have hl := hY.burst_valid.load_nonneg
  have ho₂ := epTwiceSharp_nonneg hY.outage_valid hE grid hs hEpo
  have hm₂ := epTwiceSharp_nonneg hY.medium_valid hE grid hs hEpm
  have hc₂ := epTwiceSharp_nonneg hY.channel_valid hE grid hs hEpc
  have hl₂ := epTwiceSharp_nonneg hY.burst_valid hE grid hs hEpl
  have htwo : ENNReal.ofReal 2 = 2 := by simp
  rw [lossTwiceSharp, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add ho₂ (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hm₂ hc₂,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hm, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul ho, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hm hc, htwo]
  exact Unisono.Solutions.Optimal.V2.measure_two_episodeLoss_le hY.indep_outage hY.indep_burst
    hY.indep_storm
    (fun t => hY.outage_valid.measure_pos_le hY.outage t)
    (fun t => hY.medium_valid.measure_pos_le hY.medium t)
    (fun t => hY.channel_valid.measure_pos_le hY.channel t)
    (fun t => hY.burst_valid.measure_pos_le hY.burst t)
    (measure_epTwo_sharp_le hY.outage_valid hE hgrid hY.outage hs h.1 hEpo)
    (measure_epTwo_sharp_le hY.medium_valid hE hgrid hY.medium hs h.2.1 hEpm)
    (measure_epTwo_sharp_le hY.channel_valid hE hgrid hY.channel hs h.2.2 hEpc)
    (measure_epTwo_sharp_le hY.burst_valid hE hgrid hY.burst hs h.2.1 hEpl)

/-- **Sharp three-time `EpisodeLoss` bound** (`measure_three_episodeLoss_sharp_le`). -/
theorem measure_three_episodeLoss_sharp_le {o m c l : TwoPhaseEpisodes}
    {Y : Ω → LossPaths} (hY : LossModel o m c l Y P) {E Ep : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {grid : ℕ} (hgrid : 0 < grid)
    {τ₀ τ₁ τ₂ : MessageTimes} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h₁ : SpacedBy τ₀ τ₁ s₁) (h₂ : SpacedBy τ₁ τ₂ s₂)
    (hEpo : ∀ u, 0 ≤ u → u ≤ o.used s₁ + o.used s₂ →
      Real.exp (o.rate * u * (o.mgf - 1)) ≤ Ep (o.rate * u * (o.mgf - 1)))
    (hEpm : ∀ u, 0 ≤ u → u ≤ m.used s₁ + m.used s₂ →
      Real.exp (m.rate * u * (m.mgf - 1)) ≤ Ep (m.rate * u * (m.mgf - 1)))
    (hEpc : ∀ u, 0 ≤ u → u ≤ c.used s₁ + c.used s₂ →
      Real.exp (c.rate * u * (c.mgf - 1)) ≤ Ep (c.rate * u * (c.mgf - 1)))
    (hEpl : ∀ u, 0 ≤ u → u ≤ l.used s₁ + l.used s₂ →
      Real.exp (l.rate * u * (l.mgf - 1)) ≤ Ep (l.rate * u * (l.mgf - 1))) :
    P {ω | EpisodeLoss (Y ω) τ₀ ∧ EpisodeLoss (Y ω) τ₁ ∧ EpisodeLoss (Y ω) τ₂}
      ≤ ENNReal.ofReal (lossThreeSharp E Ep grid o m c l s₁ s₂) := by
  have hs12 : 0 ≤ s₁ + s₂ := add_nonneg hs₁ hs₂
  have h12 : SpacedBy τ₀ τ₂ (s₁ + s₂) :=
    ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2.1, h₂.2.1], by linarith [h₁.2.2, h₂.2.2]⟩
  have hpos_m : ∀ t : ℝ, MeasurableSet {x : ℝ → ℝ | 0 < backlogM x t} := fun t =>
    measurableSet_lt measurable_const (measurable_backlogM_comp measurable_id measurable_const)
  let stAt : MessageTimes → Set ((ℝ → ℝ) × (ℝ → ℝ)) := fun τ =>
    {x | 0 < backlogM x.1 τ.2.1 ∨ 0 < backlogM x.2 τ.2.2}
  have hst_m : ∀ τ, MeasurableSet (stAt τ) := fun τ =>
    (measurable_fst (hpos_m τ.2.1)).union (measurable_snd (hpos_m τ.2.2))
  let gtAt : MessageTimes → Set (((ℝ → ℝ) × (ℝ → ℝ)) × (ℝ → ℝ)) := fun τ =>
    {y | y.1 ∈ stAt τ ∧ 0 < backlogM y.2 τ.2.1}
  have hgt_m : ∀ τ, MeasurableSet (gtAt τ) := fun τ =>
    (measurable_fst (hst_m τ)).inter (measurable_snd (hpos_m τ.2.1))
  have ho_s1 :=
    hEpo _ (hY.outage_valid.used_nonneg hs₁) (by linarith [hY.outage_valid.used_nonneg hs₂])
  have ho_s2 :=
    hEpo _ (hY.outage_valid.used_nonneg hs₂) (by linarith [hY.outage_valid.used_nonneg hs₁])
  have ho_s12 := hEpo _ (hY.outage_valid.used_nonneg hs12)
    (ep_used_add_le hY.outage_valid.span_nonneg hs₁ hs₂)
  have hm_s1 :=
    hEpm _ (hY.medium_valid.used_nonneg hs₁) (by linarith [hY.medium_valid.used_nonneg hs₂])
  have hm_s2 :=
    hEpm _ (hY.medium_valid.used_nonneg hs₂) (by linarith [hY.medium_valid.used_nonneg hs₁])
  have hm_s12 := hEpm _ (hY.medium_valid.used_nonneg hs12)
    (ep_used_add_le hY.medium_valid.span_nonneg hs₁ hs₂)
  have hc_s1 :=
    hEpc _ (hY.channel_valid.used_nonneg hs₁) (by linarith [hY.channel_valid.used_nonneg hs₂])
  have hc_s2 :=
    hEpc _ (hY.channel_valid.used_nonneg hs₂) (by linarith [hY.channel_valid.used_nonneg hs₁])
  have hc_s12 := hEpc _ (hY.channel_valid.used_nonneg hs12)
    (ep_used_add_le hY.channel_valid.span_nonneg hs₁ hs₂)
  have hl_s1 :=
    hEpl _ (hY.burst_valid.used_nonneg hs₁) (by linarith [hY.burst_valid.used_nonneg hs₂])
  have hl_s2 :=
    hEpl _ (hY.burst_valid.used_nonneg hs₂) (by linarith [hY.burst_valid.used_nonneg hs₁])
  have hl_s12 := hEpl _ (hY.burst_valid.used_nonneg hs12)
    (ep_used_add_le hY.burst_valid.span_nonneg hs₁ hs₂)
  have hg1_le : ∀ τ, P ((fun ω => (Y ω).2) ⁻¹' gtAt τ)
      ≤ ENNReal.ofReal ((m.load + c.load) * l.load) := fun τ => by
    rw [show (fun ω => (Y ω).2) ⁻¹' gtAt τ
        = (fun ω => (Y ω).2.1) ⁻¹' stAt τ ∩ (fun ω => (Y ω).2.2) ⁻¹' {x | 0 < backlogM x τ.2.1}
        from rfl,
      hY.indep_burst.measure_inter_preimage_eq_mul _ _ (hst_m τ) (hpos_m τ.2.1),
      ENNReal.ofReal_mul (add_nonneg hY.medium_valid.load_nonneg hY.channel_valid.load_nonneg),
      ENNReal.ofReal_add hY.medium_valid.load_nonneg hY.channel_valid.load_nonneg]
    exact mul_le_mul' ((measure_union_le _ _).trans (add_le_add
      (hY.medium_valid.measure_pos_le hY.medium _) (hY.channel_valid.measure_pos_le hY.channel _)))
      (hY.burst_valid.measure_pos_le hY.burst _)
  have hg2_le : ∀ {τa τb : MessageTimes} {s : ℝ} (hs : 0 ≤ s), SpacedBy τa τb s →
      Real.exp (m.rate * m.used s * (m.mgf - 1)) ≤ Ep (m.rate * m.used s * (m.mgf - 1)) →
      Real.exp (c.rate * c.used s * (c.mgf - 1)) ≤ Ep (c.rate * c.used s * (c.mgf - 1)) →
      Real.exp (l.rate * l.used s * (l.mgf - 1)) ≤ Ep (l.rate * l.used s * (l.mgf - 1)) →
      P ((fun ω => (Y ω).2) ⁻¹' (gtAt τa ∩ gtAt τb))
        ≤ ENNReal.ofReal ((epTwiceSharp m E Ep grid s + epTwiceSharp c E Ep grid s
            + 2 * (m.load * c.load)) * epTwiceSharp l E Ep grid s) :=
    fun {τa τb s} hs hab hEm hEc hEl => by
    rw [show (fun ω => (Y ω).2) ⁻¹' (gtAt τa ∩ gtAt τb)
        = (fun ω => (Y ω).2.1) ⁻¹' (stAt τa ∩ stAt τb)
          ∩ (fun ω => (Y ω).2.2) ⁻¹' ({x | 0 < backlogM x τa.2.1} ∩ {x | 0 < backlogM x τb.2.1})
        by
          ext ω
          exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
            fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩,
      hY.indep_burst.measure_inter_preimage_eq_mul _ _ ((hst_m τa).inter (hst_m τb))
        ((hpos_m τa.2.1).inter (hpos_m τb.2.1))]
    have hm_nn := hY.medium_valid.load_nonneg
    have hc_nn := hY.channel_valid.load_nonneg
    have hm2_nn := epTwiceSharp_nonneg hY.medium_valid hE grid hs hEm
    have hc2_nn := epTwiceSharp_nonneg hY.channel_valid hE grid hs hEc
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hm2_nn hc2_nn, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul hm_nn,
      show ENNReal.ofReal 2 = 2 by simp]
    refine mul_le_mul' ?_ (measure_epTwo_sharp_le hY.burst_valid hE hgrid hY.burst hs hab.2.1 hEl)
    have hcov : (fun ω => (Y ω).2.1) ⁻¹' (stAt τa ∩ stAt τb)
        ⊆ (((fun ω => (Y ω).2.1.1) ⁻¹' ({x | 0 < backlogM x τa.2.1} ∩ {x | 0 < backlogM x τb.2.1})
            ∪ (fun ω => (Y ω).2.1.2) ⁻¹'
                ({x | 0 < backlogM x τa.2.2} ∩ {x | 0 < backlogM x τb.2.2}))
          ∪ (((fun ω => (Y ω).2.1.1) ⁻¹' {x | 0 < backlogM x τa.2.1}
              ∩ (fun ω => (Y ω).2.1.2) ⁻¹' {x | 0 < backlogM x τb.2.2})
            ∪ ((fun ω => (Y ω).2.1.1) ⁻¹' {x | 0 < backlogM x τb.2.1}
              ∩ (fun ω => (Y ω).2.1.2) ⁻¹' {x | 0 < backlogM x τa.2.2}))) := by
      rintro ω ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        (measure_epTwo_sharp_le hY.medium_valid hE hgrid hY.medium hs hab.2.1 hEm)
        (measure_epTwo_sharp_le hY.channel_valid hE hgrid hY.channel hs hab.2.2 hEc)))
      ((measure_union_le _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul _).symm))))
    · rw [hY.indep_storm.measure_inter_preimage_eq_mul _ _ (hpos_m τa.2.1) (hpos_m τb.2.2)]
      exact mul_le_mul' (hY.medium_valid.measure_pos_le hY.medium _)
        (hY.channel_valid.measure_pos_le hY.channel _)
    · rw [hY.indep_storm.measure_inter_preimage_eq_mul _ _ (hpos_m τb.2.1) (hpos_m τa.2.2)]
      exact mul_le_mul' (hY.medium_valid.measure_pos_le hY.medium _)
        (hY.channel_valid.measure_pos_le hY.channel _)
  have hst3_le : P ((fun ω => (Y ω).2.1) ⁻¹' (stAt τ₀ ∩ stAt τ₁ ∩ stAt τ₂))
      ≤ ENNReal.ofReal (pairThreeSharp E Ep grid m c s₁ s₂) := by
    have hm_nn := hY.medium_valid.load_nonneg
    have hc_nn := hY.channel_valid.load_nonneg
    have hm3_nn := epThreeSharp_nonneg hY.medium_valid hE grid hs₁ hs₂ hEpm
    have hc3_nn := epThreeSharp_nonneg hY.channel_valid hE grid hs₁ hs₂ hEpc
    have hm2_1 := epTwiceSharp_nonneg hY.medium_valid hE grid hs₁ hm_s1
    have hm2_12 := epTwiceSharp_nonneg hY.medium_valid hE grid hs12 hm_s12
    have hm2_2 := epTwiceSharp_nonneg hY.medium_valid hE grid hs₂ hm_s2
    have hc2_1 := epTwiceSharp_nonneg hY.channel_valid hE grid hs₁ hc_s1
    have hc2_12 := epTwiceSharp_nonneg hY.channel_valid hE grid hs12 hc_s12
    have hc2_2 := epTwiceSharp_nonneg hY.channel_valid hE grid hs₂ hc_s2
    rw [pairThreeSharp, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hm3_nn hc3_nn,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) hm2_2,
      ENNReal.ofReal_add hm2_1 hm2_12, ENNReal.ofReal_mul hm_nn,
      ENNReal.ofReal_add (by positivity) hc2_1, ENNReal.ofReal_add hc2_2 hc2_12]
    exact measure_three_union_indep_le hY.indep_storm
      (hpos_m τ₀.2.1) (hpos_m τ₁.2.1) (hpos_m τ₂.2.1)
      (hpos_m τ₀.2.2) (hpos_m τ₁.2.2) (hpos_m τ₂.2.2)
      (hY.medium_valid.measure_pos_le hY.medium _) (hY.medium_valid.measure_pos_le hY.medium _)
      (hY.medium_valid.measure_pos_le hY.medium _)
      (measure_epTwo_sharp_le hY.medium_valid hE hgrid hY.medium hs₁ h₁.2.1 hm_s1)
      (measure_epTwo_sharp_le hY.medium_valid hE hgrid hY.medium hs12 h12.2.1 hm_s12)
      (measure_epTwo_sharp_le hY.medium_valid hE hgrid hY.medium hs₂ h₂.2.1 hm_s2)
      (by convert measure_epThree_sharp_le hY.medium_valid hE hgrid hY.medium hs₁ hs₂ h₁.2.1 h₂.2.1
            hEpm using 2; ext ω; simp [and_assoc])
      (hY.channel_valid.measure_pos_le hY.channel _) (hY.channel_valid.measure_pos_le hY.channel _)
      (hY.channel_valid.measure_pos_le hY.channel _)
      (measure_epTwo_sharp_le hY.channel_valid hE hgrid hY.channel hs₁ h₁.2.2 hc_s1)
      (measure_epTwo_sharp_le hY.channel_valid hE hgrid hY.channel hs12 h12.2.2 hc_s12)
      (measure_epTwo_sharp_le hY.channel_valid hE hgrid hY.channel hs₂ h₂.2.2 hc_s2)
      (by convert measure_epThree_sharp_le hY.channel_valid hE hgrid hY.channel hs₁ hs₂ h₁.2.2
            h₂.2.2 hEpc using 2; ext ω; simp [and_assoc])
  have hg3_le : P ((fun ω => (Y ω).2) ⁻¹' (gtAt τ₀ ∩ gtAt τ₁ ∩ gtAt τ₂))
      ≤ ENNReal.ofReal (pairThreeSharp E Ep grid m c s₁ s₂ * epThreeSharp l E Ep grid s₁ s₂) := by
    have hst3_nn : 0 ≤ pairThreeSharp E Ep grid m c s₁ s₂ := by
      have hm_nn := hY.medium_valid.load_nonneg
      have hc_nn := hY.channel_valid.load_nonneg
      have hm3_nn := epThreeSharp_nonneg hY.medium_valid hE grid hs₁ hs₂ hEpm
      have hc3_nn := epThreeSharp_nonneg hY.channel_valid hE grid hs₁ hs₂ hEpc
      have hm2_1 := epTwiceSharp_nonneg hY.medium_valid hE grid hs₁ hm_s1
      have hm2_12 := epTwiceSharp_nonneg hY.medium_valid hE grid hs12 hm_s12
      have hm2_2 := epTwiceSharp_nonneg hY.medium_valid hE grid hs₂ hm_s2
      have hc2_1 := epTwiceSharp_nonneg hY.channel_valid hE grid hs₁ hc_s1
      have hc2_12 := epTwiceSharp_nonneg hY.channel_valid hE grid hs12 hc_s12
      have hc2_2 := epTwiceSharp_nonneg hY.channel_valid hE grid hs₂ hc_s2
      unfold pairThreeSharp; positivity
    rw [show (fun ω => (Y ω).2) ⁻¹' (gtAt τ₀ ∩ gtAt τ₁ ∩ gtAt τ₂)
        = (fun ω => (Y ω).2.1) ⁻¹' (stAt τ₀ ∩ stAt τ₁ ∩ stAt τ₂)
          ∩ (fun ω => (Y ω).2.2) ⁻¹' ({x | 0 < backlogM x τ₀.2.1}
            ∩ {x | 0 < backlogM x τ₁.2.1} ∩ {x | 0 < backlogM x τ₂.2.1}) by
        ext ω; exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ => ⟨⟨⟨h0.1, h1.1⟩, h2.1⟩, ⟨h0.2, h1.2⟩, h2.2⟩,
          fun ⟨⟨⟨h0, h1⟩, h2⟩, ⟨l0, l1⟩, l2⟩ => ⟨⟨⟨h0, l0⟩, ⟨h1, l1⟩⟩, ⟨h2, l2⟩⟩⟩,
      hY.indep_burst.measure_inter_preimage_eq_mul _ _
        (((hst_m τ₀).inter (hst_m τ₁)).inter (hst_m τ₂))
        (((hpos_m τ₀.2.1).inter (hpos_m τ₁.2.1)).inter (hpos_m τ₂.2.1)),
      ENNReal.ofReal_mul hst3_nn]
    exact mul_le_mul' hst3_le (by
      convert measure_epThree_sharp_le hY.burst_valid hE hgrid hY.burst hs₁ hs₂ h₁.2.1 h₂.2.1 hEpl
        using 2
      ext ω; simp [and_assoc])
  have ho_nn := hY.outage_valid.load_nonneg
  have hm_nn := hY.medium_valid.load_nonneg
  have hc_nn := hY.channel_valid.load_nonneg
  have hl_nn := hY.burst_valid.load_nonneg
  have ho3_nn := epThreeSharp_nonneg hY.outage_valid hE grid hs₁ hs₂ hEpo
  have ho2_1 := epTwiceSharp_nonneg hY.outage_valid hE grid hs₁ ho_s1
  have ho2_12 := epTwiceSharp_nonneg hY.outage_valid hE grid hs12 ho_s12
  have ho2_2 := epTwiceSharp_nonneg hY.outage_valid hE grid hs₂ ho_s2
  have hm3_nn := epThreeSharp_nonneg hY.medium_valid hE grid hs₁ hs₂ hEpm
  have hc3_nn := epThreeSharp_nonneg hY.channel_valid hE grid hs₁ hs₂ hEpc
  have hl3_nn := epThreeSharp_nonneg hY.burst_valid hE grid hs₁ hs₂ hEpl
  have hm2_1 := epTwiceSharp_nonneg hY.medium_valid hE grid hs₁ hm_s1
  have hm2_12 := epTwiceSharp_nonneg hY.medium_valid hE grid hs12 hm_s12
  have hm2_2 := epTwiceSharp_nonneg hY.medium_valid hE grid hs₂ hm_s2
  have hc2_1 := epTwiceSharp_nonneg hY.channel_valid hE grid hs₁ hc_s1
  have hc2_12 := epTwiceSharp_nonneg hY.channel_valid hE grid hs12 hc_s12
  have hc2_2 := epTwiceSharp_nonneg hY.channel_valid hE grid hs₂ hc_s2
  have hl2_1 := epTwiceSharp_nonneg hY.burst_valid hE grid hs₁ hl_s1
  have hl2_12 := epTwiceSharp_nonneg hY.burst_valid hE grid hs12 hl_s12
  have hl2_2 := epTwiceSharp_nonneg hY.burst_valid hE grid hs₂ hl_s2
  have hst3_nn : 0 ≤ pairThreeSharp E Ep grid m c s₁ s₂ := by unfold pairThreeSharp; positivity
  rw [show {ω | EpisodeLoss (Y ω) τ₀ ∧ EpisodeLoss (Y ω) τ₁ ∧ EpisodeLoss (Y ω) τ₂}
      = ((fun ω => (Y ω).1) ⁻¹' {x | 0 < backlogM x τ₀.1} ∪ (fun ω => (Y ω).2) ⁻¹' gtAt τ₀)
        ∩ ((fun ω => (Y ω).1) ⁻¹' {x | 0 < backlogM x τ₁.1} ∪ (fun ω => (Y ω).2) ⁻¹' gtAt τ₁)
        ∩ ((fun ω => (Y ω).1) ⁻¹' {x | 0 < backlogM x τ₂.1} ∪ (fun ω => (Y ω).2) ⁻¹' gtAt τ₂)
      by ext ω; simp [EpisodeLoss, gtAt, stAt, and_assoc]]
  let g1 := (m.load + c.load) * l.load
  let g2 : ℝ → ℝ := fun s =>
    (epTwiceSharp m E Ep grid s + epTwiceSharp c E Ep grid s + 2 * (m.load * c.load))
      * epTwiceSharp l E Ep grid s
  let g3 := pairThreeSharp E Ep grid m c s₁ s₂ * epThreeSharp l E Ep grid s₁ s₂
  have hg1_nn : 0 ≤ g1 := by dsimp only [g1]; positivity
  have hg2_1_nn : 0 ≤ g2 s₁ := by dsimp only [g2]; positivity
  have hg2_12_nn : 0 ≤ g2 (s₁ + s₂) := by dsimp only [g2]; positivity
  have hg2_2_nn : 0 ≤ g2 s₂ := by dsimp only [g2]; positivity
  have hg3_nn : 0 ≤ g3 := by dsimp only [g3]; positivity
  have h3eq : ENNReal.ofReal (lossThreeSharp E Ep grid o m c l s₁ s₂)
      = ENNReal.ofReal (epThreeSharp o E Ep grid s₁ s₂) + ENNReal.ofReal g3
        + (ENNReal.ofReal (epTwiceSharp o E Ep grid s₁)
            + ENNReal.ofReal (epTwiceSharp o E Ep grid (s₁ + s₂))
            + ENNReal.ofReal (epTwiceSharp o E Ep grid s₂)) * ENNReal.ofReal g1
        + ENNReal.ofReal o.load
            * (ENNReal.ofReal (g2 s₂) + ENNReal.ofReal (g2 (s₁ + s₂))
                + ENNReal.ofReal (g2 s₁)) := by
    change ENNReal.ofReal (epThreeSharp o E Ep grid s₁ s₂ + g3
      + (epTwiceSharp o E Ep grid s₁ + epTwiceSharp o E Ep grid (s₁ + s₂)
          + epTwiceSharp o E Ep grid s₂) * g1
      + o.load * (g2 s₂ + g2 (s₁ + s₂) + g2 s₁)) = _
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ho3_nn hg3_nn]
    congr 1
    · congr 1
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) ho2_2,
        ENNReal.ofReal_add ho2_1 ho2_12]
    · rw [ENNReal.ofReal_mul ho_nn, ENNReal.ofReal_add (by positivity) hg2_1_nn,
        ENNReal.ofReal_add hg2_2_nn hg2_12_nn]
  rw [h3eq]
  exact measure_three_union_indep_le hY.indep_outage
    (hpos_m τ₀.1) (hpos_m τ₁.1) (hpos_m τ₂.1) (hgt_m τ₀) (hgt_m τ₁) (hgt_m τ₂)
    (hY.outage_valid.measure_pos_le hY.outage _) (hY.outage_valid.measure_pos_le hY.outage _)
    (hY.outage_valid.measure_pos_le hY.outage _)
    (measure_epTwo_sharp_le hY.outage_valid hE hgrid hY.outage hs₁ h₁.1 ho_s1)
    (measure_epTwo_sharp_le hY.outage_valid hE hgrid hY.outage hs12 h12.1 ho_s12)
    (measure_epTwo_sharp_le hY.outage_valid hE hgrid hY.outage hs₂ h₂.1 ho_s2)
    (by convert measure_epThree_sharp_le hY.outage_valid hE hgrid hY.outage hs₁ hs₂ h₁.1 h₂.1 hEpo
          using 2; ext ω; simp [and_assoc])
    (hg1_le τ₀) (hg1_le τ₁) (hg1_le τ₂)
    (hg2_le hs₁ h₁ hm_s1 hc_s1 hl_s1) (hg2_le hs12 h12 hm_s12 hc_s12 hl_s12)
    (hg2_le hs₂ h₂ hm_s2 hc_s2 hl_s2) hg3_le

end SharpTwoThreeTimes

end Unisono.Solutions.Adaptive
