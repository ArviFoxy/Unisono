/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.ClockBlueRbs
public import Unisono.Solutions.Optimal.RobustDeviceFilter
public import Unisono.Spec.Models.StreamingWorld
public import Unisono.Spec.Models.StreamingAsymmetry
public import Unisono.Spec.Models.StreamingDrawLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Clock estimation and device timestamp filtering in the streaming model

This file applies the estimators of `ClockBlueRbs` and `RobustDeviceFilter` to the draws and
worlds of the streaming model (`Unisono.Spec.Models.StreamingWorld`), and compares the BLUE of the
gauge shift with the Bayes posterior mean of `StreamingAsymmetry`.

## Clocks of the model

* `Draw.hostRateBounds`, `Draw.deviceRateBounds`: in a world built from a shaped draw, every host
  clock and every device clock has a rate within `exp m.clockTolerance - 1` of one that changes
  by at most `exp m.clockTolerance * m.driftBound` per second (`RateBounds`). The device clock is
  packaged as a `Clock` by `Draw.deviceClock`.
* `Draw.rbs_stamp_cancels_shared_tx`: the kernel stamps of one broadcast at two receivers differ by
  the receivers' clock difference at the shared departure `Draw.txDeparture` plus the difference
  of their own delays; the shared transmit jitter of the sender cancels.
* `Draw.twoWindowOffsetEst_error_le`, `Draw.offsetAt_error_le`: two-window tracking of the clock
  offset between two hosts, with the least delays `Draw.leastDelay` of the model, within
  `O(ε + κ |bF - bB| + κ δ + L δ² + L W²)` and no term in `κ W`.

## Device timestamps of the model

* `capture_medianResidualEst_error_le`, `speaker_medianResidualEst_error_le`: the median of a window
  of frame-counter residuals (`captureWindow`, `speakerWindow`) is within
  `E + q / 2 + 2 (exp m.clockTolerance - 1) T + |pauseReportBias| B` of the true clock reading
  whenever fewer than half of the window's blocks carry a gross outlier, whatever their sizes, and
  clean blocks have host-pause backlog at most `B` at callback time (`capturePrePauseTime`,
  `speakerPrePauseTime`); `E` bounds the Gaussian report error, `q` is the quantisation step and
  `T` the window's time span. Also stated in combined-outlier (`*_of_clean_majority`),
  zero-pause (`*_of_nopause`), and zero-bias (`*_of_bias_zero`) forms.
* `measure_window_outliers_ge_le`, `measure_window25_outliers_lt`: in every random world of a
  member, a window of `M` blocks holds `M - M / 2` or more gross outliers with probability at most
  `C(M, M - M / 2) c ^ (M - M / 2)` for the told outlier cap `c`; below `10⁻¹⁰` for `M = 25` and
  `c ≤ 1/50`.

## The symmetric Beta law

* `integral_id_betaMeasure`, `integral_sub_half_sq_betaMeasure`: mean `1/2` and variance
  `1 / (4 (2 k + 1))`.
* `integral_betaScore`, `integral_betaScore_sq`, `betaFisherRatio_eq`: the score
  `betaScore k x = (k - 1) (1 / x - 1 / (1 - x))`, the derivative of the log density of
  Beta`(k, k)` at `x`, has mean zero and, for `k > 2`, second moment (Fisher information)
  `betaFisherInfo k = 4 (k - 1) (2 k - 1) / (k - 2)`; times the variance this is
  `1 + 3 / ((k - 2) (2 k + 1))`, which tends to one.
* `hasDerivAt_betaPDFReal`, `betaPDFDeriv_eq_mul_score`: for `k > 2` the density is
  differentiable on the whole line, and inside `(0, 1)` its derivative is the density times the
  score.

## The gauge shift: BLUE against Bayes

* `lintegral_fiber_shiftEdgeSplits`, `integral_fiber_shiftEdgeSplits`: averaging over the
  posterior of the shift and then over the prior of the splits gives back the prior average, for
  lower integrals of measurable functions and for Bochner integrals of integrable ones.
* `blueShift`: the exact BLUE of the gauge shift on the complete host graph with edge weights
  `edgeWeight = splitWeight (edgeShape) (roundTrip)`; `blueShift_shiftEdgeSplits` (it moves with
  the gauge) and `graphBlueShift_dist_blueShift_le` (the computable Jacobi sweeps converge to it
  geometrically).
* `bayesAsymRisk_le_blueAsymRisk`: the Bayes risk is at most the BLUE risk; at each split vector
  the gap is `shiftCost` of the difference of the two estimates
  (`bayesAsymRiskAt_le_blueAsymRiskAt`).
* `blueAsymRisk_eq`, `blueAsymRisk_eq_blueVar`: the BLUE risk is the prior risk of the BLUE itself,
  in closed form through grounded Laplacian solves (`blueVar`).
* `blueAsymRisk_le_vanTrees_mul_bayesAsymRisk`: the Van Trees inequality (the Bayesian
  Cramér–Rao bound). When every edge shape exceeds two, the BLUE risk is at most
  `vanTreesFactor m` times the Bayes risk, where `vanTreesFactor m = 1 + 3 / ((k - 2) (2 k + 1))`
  for the least edge shape `k` (`vanTreesFactor_eq`). For each linear functional of the shift, the
  proof pairs its posterior error with the score of the prior along the grounded Laplacian solve of
  that functional (`integral_centeredShift_mul_dirDeriv`, by differentiating under the integral),
  bounds the product by the inequality of arithmetic and geometric means
  (`ofReal_le_score_bound`), and evaluates the prior Fisher information along that direction
  (`integral_dirScore_sq`, `sum_fisher_le`); `ofReal_blueVar_le` is the result for one
  functional.
* `blueAsymRisk_le_starRisk`: the BLUE risk is at most the risk of the star estimate, which uses
  only the edges at the sender. The bound is Gauss–Markov with the star coefficients
  (`blueVar_le_starVar`); its right side is the closed form of `starAsymRisk` of the star-only
  model.
-/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-! ## Rates of the clocks of a draw -/

/-- The log-rate of host `h`'s clock is continuous in true time. -/
theorem Draw.continuous_logRateAt (hd : d.Shaped f) (h : H) :
    Continuous (d.logRateAt f h) := by
  unfold Draw.logRateAt
  exact continuous_const.add (continuous_finsetSum _ fun k _ =>
    continuous_smoothBand (f.wanderSize_nonneg h k) (f.wanderTime_pos h k)
      (hd.wander_continuous h k))

/-- The log-rate of audio device `x`'s clock is continuous in true time. -/
theorem Draw.continuous_deviceLogRateAt (hd : d.Shaped f) (x : Option (Fin R)) :
    Continuous (d.deviceLogRateAt f x) := by
  unfold Draw.deviceLogRateAt
  exact continuous_const.add (continuous_finsetSum _ fun k _ =>
    continuous_smoothBand (f.deviceWanderSize_nonneg x k) (f.deviceWanderTime_pos x k)
      (hd.deviceWander_continuous x k))

/-- The log-rate of host `h`'s clock stays within the told tolerance `m.clockTolerance`. -/
theorem Draw.abs_logRateAt_le (hd : d.Shaped f) (h : H) (t : ℝ) :
    |d.logRateAt f h t| ≤ m.clockTolerance := by
  unfold Draw.logRateAt
  have h1 : |d.logRate h| ≤ f.rateSpread := abs_le.2 (hd.logRate_mem h)
  have h2 : |∑ k ∈ Finset.range f.scales,
      smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) t|
      ≤ ∑ k ∈ Finset.range f.scales, f.wanderSize h k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      abs_smoothBand_le (f.wanderSize_nonneg h k) (f.wanderTime_pos h k) _ _)
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (f.hostClock_within_tolerance h)

/-- The log-rate of audio device `x`'s clock stays within `m.clockTolerance`. -/
theorem Draw.abs_deviceLogRateAt_le (hd : d.Shaped f) (x : Option (Fin R)) (t : ℝ) :
    |d.deviceLogRateAt f x t| ≤ m.clockTolerance := by
  unfold Draw.deviceLogRateAt
  have h1 : |d.deviceLogRate x| ≤ f.rateSpread := abs_le.2 (hd.deviceLogRate_mem x)
  have h2 : |∑ k ∈ Finset.range f.scales,
      smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) t|
      ≤ ∑ k ∈ Finset.range f.scales, f.deviceWanderSize x k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      abs_smoothBand_le (f.deviceWanderSize_nonneg x k) (f.deviceWanderTime_pos x k) _ _)
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (f.deviceClock_within_tolerance x)

/-- The log-rate of host `h`'s clock changes by at most `m.driftBound` per second. -/
theorem Draw.abs_logRateAt_sub_le (hd : d.Shaped f) (h : H) (x y : ℝ) :
    |d.logRateAt f h x - d.logRateAt f h y| ≤ m.driftBound * |x - y| := by
  unfold Draw.logRateAt
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range f.scales,
        (smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) x
          - smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) y)|
      ≤ ∑ k ∈ Finset.range f.scales, 2 * f.wanderSize h k / f.wanderTime h k * |x - y| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
          abs_smoothBand_sub_le (f.wanderSize_nonneg h k) (f.wanderTime_pos h k)
            (hd.wander_continuous h k) y x)
    _ = f.hostDrift h * |x - y| := by rw [Member.hostDrift, Finset.sum_mul]
    _ ≤ m.driftBound * |x - y| := mul_le_mul_of_nonneg_right (f.hostDrift_le h) (abs_nonneg _)

/-- The log-rate of audio device `x`'s clock changes by at most `m.driftBound` per second. -/
theorem Draw.abs_deviceLogRateAt_sub_le (hd : d.Shaped f) (x : Option (Fin R)) (a b : ℝ) :
    |d.deviceLogRateAt f x a - d.deviceLogRateAt f x b| ≤ m.driftBound * |a - b| := by
  unfold Draw.deviceLogRateAt
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range f.scales,
        (smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) a
          - smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) b)|
      ≤ ∑ k ∈ Finset.range f.scales,
          2 * f.deviceWanderSize x k / f.deviceWanderTime x k * |a - b| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
          abs_smoothBand_sub_le (f.deviceWanderSize_nonneg x k) (f.deviceWanderTime_pos x k)
            (hd.deviceWander_continuous x k) b a)
    _ = f.deviceDrift x * |a - b| := by rw [Member.deviceDrift, Finset.sum_mul]
    _ ≤ m.driftBound * |a - b| :=
        mul_le_mul_of_nonneg_right (f.deviceDrift_le x) (abs_nonneg _)

/-- The reading of host `h`'s clock has derivative `exp` of its log-rate. -/
theorem Draw.hasDerivAt_reading (hd : d.Shaped f) (h : H) (t : ℝ) :
    HasDerivAt (d.reading f h) (Real.exp (d.logRateAt f h t)) t := by
  unfold Draw.reading
  exact (((Real.continuous_exp.comp (Draw.continuous_logRateAt hd h)).integral_hasStrictDerivAt
    0 t).hasDerivAt).const_add _

/-- The advance of audio device `x`'s clock has derivative `exp` of its log-rate. -/
theorem Draw.hasDerivAt_deviceReading (hd : d.Shaped f) (x : Option (Fin R)) (t : ℝ) :
    HasDerivAt (d.deviceReading f x) (Real.exp (d.deviceLogRateAt f x t)) t := by
  unfold Draw.deviceReading
  exact ((Real.continuous_exp.comp (Draw.continuous_deviceLogRateAt hd x)).integral_hasStrictDerivAt
    0 t).hasDerivAt

/-- **Rate bounds of a host clock** (`Draw.hostRateBounds`). In a world built from a shaped draw,
host `h`'s clock has rate `exp` of its log-rate, which stays within `exp m.clockTolerance - 1` of
one and changes by at most `exp m.clockTolerance * m.driftBound` per second. -/
theorem Draw.hostRateBounds {w : World H R} (hw : Devices m f d w) (hd : d.Shaped f) (h : H) :
    RateBounds (w.clock h) (fun t => Real.exp (d.logRateAt f h t))
      (Real.exp m.clockTolerance - 1) (Real.exp m.clockTolerance * m.driftBound) := by
  have hread : (w.clock h).read = d.reading f h := funext (hw.clock h)
  exact RateBounds.of_logRate (fun t => hread ▸ Draw.hasDerivAt_reading hd h t)
    (Draw.abs_logRateAt_le hd h) (Draw.abs_logRateAt_sub_le hd h)

/-- The clock of audio device `x` of a shaped draw, as a `Clock`: its advance from true time
zero. -/
noncomputable def Draw.deviceClock (hd : d.Shaped f) (x : Option (Fin R)) : Clock where
  read := d.deviceReading f x
  strictMono := strictMono_of_deriv_pos fun t => by
    rw [(Draw.hasDerivAt_deviceReading hd x t).deriv]
    exact Real.exp_pos _
  continuous := continuous_iff_continuousAt.2 fun t =>
    (Draw.hasDerivAt_deviceReading hd x t).continuousAt

/-- **Rate bounds of a device clock** (`Draw.deviceRateBounds`). -/
theorem Draw.deviceRateBounds (hd : d.Shaped f) (x : Option (Fin R)) :
    RateBounds (Draw.deviceClock hd x) (fun t => Real.exp (d.deviceLogRateAt f x t))
      (Real.exp m.clockTolerance - 1) (Real.exp m.clockTolerance * m.driftBound) :=
  RateBounds.of_logRate (fun t => Draw.hasDerivAt_deviceReading hd x t)
    (Draw.abs_deviceLogRateAt_le hd x) (Draw.abs_deviceLogRateAt_sub_le hd x)

/-! ## Reference broadcasts on the draws of the model -/

/-- When a message that host `i` sends at true time `s` leaves the host's interface: after the
host's backlog and its shared transmit jitter. Every receiver of a broadcast sees the same
moment. -/
noncomputable def Draw.txDeparture (d : Draw H R) (i : H) (s : ℝ) : ℝ :=
  d.leaves i s + d.txJitter i (d.leaves i s)

/-- The delay after the shared departure is the receiver's own: the link backlog, the contention
delays that the storm of the host's medium and the storm of the shared channel add to the link, the
share of the round-trip time, the link jitter scaled by the two storms, the packet's jitter and the
receiver's jitter. -/
theorem Draw.reaches_sub_txDeparture (i j : H) (s : ℝ) (q : ℕ) :
    let lv := d.leaves i s
    let sb := GenerativeWorld.backlog (d.mediumStorm i) lv
    let chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
    let jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
      + (if 0 < chb then f.channelJitterFactor i j else 0)
    d.reaches f i j s q - Draw.txDeparture d i s
      = GenerativeWorld.backlog (d.linkPaused i j) lv
        + f.stormCoupling i j * sb
        + f.channelCoupling i j * chb
        + d.split i j * f.roundTrip i j
        + jScale * d.jitter i j (d.released i j s)
        + d.pktJitter i j q
        + d.rxJitter j (d.arrivesAtRx f i j s q) := by
  unfold Draw.reaches Draw.arrivesAtRx Draw.released Draw.txDeparture
  dsimp only
  ring

/-- **Reference broadcasts on the draws** (`Draw.rbs_stamp_cancels_shared_tx`). Host `i` sends at
true time `s` to `j₁` and `j₂`. The difference of the kernel stamps at `j₁` and `j₂` is the clock
difference `C_{j₁} - C_{j₂}` at the shared departure `txDeparture`, plus the difference of the
receivers' own delays, up to `(exp m.clockTolerance - 1)` times their sizes. The shared transmit
jitter of `i` does not enter. -/
theorem Draw.rbs_stamp_cancels_shared_tx {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (i j₁ j₂ : H) (s : ℝ) (q₁ q₂ : ℕ) :
    |rbsDiffEst (d.stamp f i j₁ s q₁) (d.stamp f i j₂ s q₂)
        - ((w.clock j₁).read (Draw.txDeparture d i s)
          - (w.clock j₂).read (Draw.txDeparture d i s))
        - (d.reaches f i j₁ s q₁ - d.reaches f i j₂ s q₂)|
      ≤ (Real.exp m.clockTolerance - 1)
        * (|d.reaches f i j₁ s q₁ - Draw.txDeparture d i s|
          + |d.reaches f i j₂ s q₂ - Draw.txDeparture d i s|) := by
  have key := rbs_cancels_shared_tx (Draw.hostRateBounds hw hd j₁) (Draw.hostRateBounds hw hd j₂)
    (d.leaves i s) 0 (d.txJitter i (d.leaves i s))
    (d.reaches f i j₁ s q₁ - Draw.txDeparture d i s)
    (d.reaches f i j₂ s q₂ - Draw.txDeparture d i s)
  have hT : d.leaves i s + (0 + d.txJitter i (d.leaves i s)) = Draw.txDeparture d i s := by
    unfold Draw.txDeparture
    ring
  rw [hT] at key
  have e₁ : Draw.txDeparture d i s + (d.reaches f i j₁ s q₁ - Draw.txDeparture d i s)
      = d.reaches f i j₁ s q₁ := by ring
  have e₂ : Draw.txDeparture d i s + (d.reaches f i j₂ s q₂ - Draw.txDeparture d i s)
      = d.reaches f i j₂ s q₂ := by ring
  rw [e₁, e₂] at key
  have hs₁ : d.stamp f i j₁ s q₁ = (w.clock j₁).read (d.reaches f i j₁ s q₁) :=
    (hw.clock j₁ _).symm
  have hs₂ : d.stamp f i j₂ s q₂ = (w.clock j₂).read (d.reaches f i j₂ s q₂) :=
    (hw.clock j₂ _).symm
  rw [hs₁, hs₂]
  calc _ = |rbsDiffEst ((w.clock j₁).read (d.reaches f i j₁ s q₁))
          ((w.clock j₂).read (d.reaches f i j₂ s q₂))
        - ((w.clock j₁).read (Draw.txDeparture d i s)
          - (w.clock j₂).read (Draw.txDeparture d i s))
        - ((d.reaches f i j₁ s q₁ - Draw.txDeparture d i s)
          - (d.reaches f i j₂ s q₂ - Draw.txDeparture d i s))| := by congr 2; ring
    _ ≤ _ := key

/-! ## Two-window clock tracking on the draws of the model -/

/-- The least delay from host `i` to host `j` in a draw: the share `split i j` of the round-trip
time. Every message from `i` to `j` takes at least this long. -/
noncomputable def Draw.leastDelay (d : Draw H R) (f : Member m) (i j : H) : ℝ :=
  d.split i j * f.roundTrip i j

/-- The shared transmit jitter of a shaped draw is nonnegative. -/
theorem Draw.txJitter_nonneg (hd : d.Shaped f) (i : H) (u : ℝ) : 0 ≤ d.txJitter i u :=
  hd.txJitterLevel_nonneg i _

/-- The receive jitter of a shaped draw is nonnegative. -/
theorem Draw.rxJitter_nonneg (hd : d.Shaped f) (j : H) (u : ℝ) : 0 ≤ d.rxJitter j u :=
  hd.rxJitterLevel_nonneg j _

/-- The own jitter of a link of a shaped draw is nonnegative. -/
theorem Draw.jitter_nonneg (hd : d.Shaped f) (i j : H) (u : ℝ) : 0 ≤ d.jitter i j u :=
  hd.jitterLevel_nonneg i j _

/-- Every message from `i` to `j` takes at least the least delay of its direction. -/
theorem Draw.leastDelay_le_reaches_sub (hd : d.Shaped f) (i j : H) (s : ℝ) (q : ℕ) :
    Draw.leastDelay d f i j ≤ d.reaches f i j s q - s := by
  have h1 := backlog_nonneg (d.hostPaused i) s
  have h2 := backlog_nonneg (d.linkPaused i j) (d.leaves i s)
  have h3 := Draw.txJitter_nonneg hd i (d.leaves i s)
  have h4 := Draw.jitter_nonneg hd i j (d.released i j s)
  have h5 := hd.pktJitter_nonneg i j q
  have h6 := Draw.rxJitter_nonneg hd j (d.arrivesAtRx f i j s q)
  have hsb : 0 ≤ f.stormCoupling i j
      * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s) :=
    mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
  have hchb : 0 ≤ f.channelCoupling i j
      * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) :=
    mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
  have hjScale : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        then f.stormJitterFactor i j else 0)
      + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0)) * d.jitter i j (d.released i j s) := by
    refine mul_nonneg (add_nonneg (add_nonneg zero_le_one ?_) ?_) h4
    · split_ifs
      exacts [f.stormJitterFactor_nonneg i j, le_rfl]
    · split_ifs
      exacts [f.channelJitterFactor_nonneg i j, le_rfl]
  have hreach : d.reaches f i j s q
      = d.arrivesAtRx f i j s q + d.rxJitter j (d.arrivesAtRx f i j s q) := rfl
  have harr : d.arrivesAtRx f i j s q
      = s + GenerativeWorld.backlog (d.hostPaused i) s
        + GenerativeWorld.backlog (d.linkPaused i j) (d.leaves i s)
        + f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        + f.channelCoupling i j * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        + d.txJitter i (d.leaves i s)
        + d.split i j * f.roundTrip i j
        + (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
              then f.stormJitterFactor i j else 0)
            + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
              then f.channelJitterFactor i j else 0)) * d.jitter i j (d.released i j s)
        + d.pktJitter i j q := rfl
  unfold Draw.leastDelay
  linarith

/-- The least delay of a direction is nonnegative. -/
theorem Draw.leastDelay_nonneg (hd : d.Shaped f) (i j : H) : 0 ≤ Draw.leastDelay d f i j := by
  unfold Draw.leastDelay
  have := (hd.split_mem i j).1
  have := f.roundTrip_pos i j
  positivity

/-- The probe exchange of a draw: host `i` sends its `q₁`-th message to `j` at `s₁`, and host
`j` replies with its `q₂`-th message to `i` at `s₂`. -/
noncomputable def Draw.probeExchange (d : Draw H R) (f : Member m) (i j : H) (s₁ : ℝ)
    (q₁ : ℕ) (s₂ : ℝ) (q₂ : ℕ) : ProbeExchange :=
  ⟨s₁, d.reaches f i j s₁ q₁ - s₁, s₂, d.reaches f j i s₂ q₂ - s₂⟩

/-- The stamps of a draw's probe exchange are the send readings and the kernel stamps. -/
theorem Draw.stamps_probeExchange {w : World H R} (hw : Devices m f d w) (i j : H) (s₁ : ℝ)
    (q₁ : ℕ) (s₂ : ℝ) (q₂ : ℕ) :
    (Draw.probeExchange d f i j s₁ q₁ s₂ q₂).stamps (w.clock i) (w.clock j)
      = ⟨(w.clock i).read s₁, d.stamp f i j s₁ q₁, (w.clock j).read s₂, d.stamp f j i s₂ q₂⟩ := by
  simp only [ProbeExchange.stamps, Draw.probeExchange, add_sub_cancel, Draw.stamp, hw.clock]

/-- The one-way delays of a draw's probe exchange are at least the least delays. -/
theorem Draw.probeExchange_least (hd : d.Shaped f) (i j : H) (s₁ : ℝ) (q₁ : ℕ) (s₂ : ℝ)
    (q₂ : ℕ) :
    Draw.leastDelay d f i j ≤ (Draw.probeExchange d f i j s₁ q₁ s₂ q₂).fwd
      ∧ Draw.leastDelay d f j i ≤ (Draw.probeExchange d f i j s₁ q₁ s₂ q₂).bwd :=
  ⟨Draw.leastDelay_le_reaches_sub hd i j s₁ q₁, Draw.leastDelay_le_reaches_sub hd j i s₂ q₂⟩

/-- **Two-window clock tracking in the streaming model** (`Draw.twoWindowOffsetEst_error_le`).
In a world built from a shaped draw whose clocks satisfy `exp m.clockTolerance - 1 ≤ 1/100`, two
clean exchanges between hosts `i` and `j` in windows of length `W` give an estimate of
`C_j(t) - C_i(t) - asymOffset` within `3 ε + 3 κ |bF - bB| + 3 L δ² + (21/5) L W²`, where
`κ = exp m.clockTolerance - 1`, `L = exp m.clockTolerance * m.driftBound`, and `bF`, `bB` are the
least delays of the two directions. No term grows with `κ W`. -/
theorem Draw.twoWindowOffsetEst_error_le {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (hκ : Real.exp m.clockTolerance - 1 ≤ 1 / 100) {i j : H}
    {x₁ x₂ : ProbeExchange} {δ ε W t : ℝ} (hx₁ : x₁.WellFormed δ) (hx₂ : x₂.WellFormed δ)
    (hc₁ : x₁.Clean (Draw.leastDelay d f i j) (Draw.leastDelay d f j i) ε)
    (hc₂ : x₂.Clean (Draw.leastDelay d f i j) (Draw.leastDelay d f j i) ε) (hW : 0 < W)
    (h₁ : t - 2 * W ≤ x₁.sendI) (hsep : x₁.sendJ + x₁.bwd + W / 2 ≤ x₂.sendI)
    (h₂ : t - W ≤ x₂.sendI) (hend : x₂.sendJ + x₂.bwd ≤ t) :
    |twoWindowOffsetEst (x₁.stamps (w.clock i) (w.clock j)) (x₂.stamps (w.clock i) (w.clock j))
        ((w.clock i).read t)
        - ((w.clock j).read t - (w.clock i).read t
          - asymOffset (Draw.leastDelay d f i j) (Draw.leastDelay d f j i))|
      ≤ 3 * ε + 3 * (Real.exp m.clockTolerance - 1)
          * |Draw.leastDelay d f i j - Draw.leastDelay d f j i|
        + 3 * (Real.exp m.clockTolerance * m.driftBound) * δ ^ 2
        + 21 / 5 * (Real.exp m.clockTolerance * m.driftBound) * W ^ 2 :=
  V2.twoWindowOffsetEst_error_le (Draw.hostRateBounds hw hd i) (Draw.hostRateBounds hw hd j) hκ
    hx₁ hx₂ hc₁ hc₂ hW h₁ hsep h₂ hend

/-- **Two-window clock tracking with least round-trip selection in the streaming model.** The
windows hold well-formed exchanges between hosts `i` and `j` of a world built from a shaped draw,
each window holds a clean exchange, and the windows follow the geometry of
`TwoWindowClockEst.offsetAt_error_le`. Then the estimate from the stamps is within
`6 ε + 3 κ |bF - bB| + 12 κ δ + 3 L δ² + (21/5) L W²`, with `κ`, `L`, `bF`, `bB` as in
`Draw.twoWindowOffsetEst_error_le`. -/
theorem Draw.offsetAt_error_le {w : World H R} (hw : Devices m f d w) (hd : d.Shaped f)
    (hκ : Real.exp m.clockTolerance - 1 ≤ 1 / 100) {i j : H} {w₁ w₂ : List ProbeExchange}
    {δ ε W t : ℝ} (hwf : ∀ x ∈ w₁ ++ w₂, x.WellFormed δ)
    (hleast : ∀ x ∈ w₁ ++ w₂, Draw.leastDelay d f i j ≤ x.fwd ∧ Draw.leastDelay d f j i ≤ x.bwd)
    (hclean₁ : ∃ k ∈ w₁, k.Clean (Draw.leastDelay d f i j) (Draw.leastDelay d f j i) ε)
    (hclean₂ : ∃ k ∈ w₂, k.Clean (Draw.leastDelay d f i j) (Draw.leastDelay d f j i) ε) (hW : 0 < W)
    (h₁ : ∀ x ∈ w₁, t - 2 * W ≤ x.sendI)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂, x.sendJ + x.bwd + W / 2 ≤ y.sendI)
    (h₂ : ∀ y ∈ w₂, t - W ≤ y.sendI ∧ y.sendJ + y.bwd ≤ t) {e : TwoWindowClockEst ℝ}
    (he : TwoWindowClockEst.ofWindows (w₁.map (·.stamps (w.clock i) (w.clock j)))
      (w₂.map (·.stamps (w.clock i) (w.clock j))) = some e) :
    |e.offsetAt ((w.clock i).read t)
        - ((w.clock j).read t - (w.clock i).read t
          - asymOffset (Draw.leastDelay d f i j) (Draw.leastDelay d f j i))|
      ≤ 6 * ε + 3 * (Real.exp m.clockTolerance - 1)
          * |Draw.leastDelay d f i j - Draw.leastDelay d f j i|
        + 12 * (Real.exp m.clockTolerance - 1) * δ
        + 3 * (Real.exp m.clockTolerance * m.driftBound) * δ ^ 2
        + 21 / 5 * (Real.exp m.clockTolerance * m.driftBound) * W ^ 2 :=
  TwoWindowClockEst.offsetAt_error_le (Draw.hostRateBounds hw hd i) (Draw.hostRateBounds hw hd j)
    hκ hwf hleast hclean₁ hclean₂ hW h₁ hsep h₂ he

/-! ## Device timestamps in the streaming model -/

/-- The residuals of the `M` capture blocks `b₀, …, b₀ + M - 1` of a world, anchored at block
`b₀` on the frame counter with the nominal rate. -/
noncomputable def captureWindow (w : World H R) (b₀ M : ℕ) : Fin M → ℝ := fun j =>
  counterResidual w.source.reported w.source.first b₀ w.rate (b₀ + j)

/-- The residuals of the `M` playback blocks `b₀, …, b₀ + M - 1` of speaker `r` of a world,
anchored at block `b₀` on the sample counter with the nominal rate. -/
noncomputable def speakerWindow (w : World H R) (r : Fin R) (b₀ M : ℕ) : Fin M → ℝ := fun j =>
  counterResidual (w.speaker r).reported (w.speaker r).first b₀ w.rate (b₀ + j)

/-- Two clocks whose rates stay within `κ` of one advance by the same amount over an interval,
up to `2 κ` times its length. -/
theorem abs_read_sub_sub_read_le {C₁ C₂ : Clock} {ρ₁ ρ₂ : ℝ → ℝ} {κ L₁ L₂ : ℝ}
    (h₁ : RateBounds C₁ ρ₁ κ L₁) (h₂ : RateBounds C₂ ρ₂ κ L₂) (a b : ℝ) :
    |(C₁.read b - C₁.read a) - (C₂.read b - C₂.read a)| ≤ 2 * κ * |b - a| := by
  have e₁ := h₁.abs_read_sub_sub_le b a
  have e₂ := h₂.abs_read_sub_sub_le b a
  calc |(C₁.read b - C₁.read a) - (C₂.read b - C₂.read a)|
      = |(C₁.read b - C₁.read a - (b - a)) - (C₂.read b - C₂.read a - (b - a))| := by
        congr 1; ring
    _ ≤ κ * |b - a| + κ * |b - a| := (abs_sub _ _).trans (add_le_add e₁ e₂)
    _ = 2 * κ * |b - a| := by ring

/-- Pre-pause FIFO callback time of capture block `b`: the running maximum over `b' ≤ b` of the
block's last-frame capture time plus its device callback jitter. -/
noncomputable def capturePrePauseTime (w : World H R) (d : Draw H R) (b : ℕ) : Time :=
  fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1) + d.deviceJitter none b') b

/-- Pre-pause FIFO callback time of playback block `b` of speaker `r`: the running maximum over
`b' ≤ b` of the block's request time plus its device callback jitter, extracted from
`hw.speaker_asked`. On any shaped draw this is independent of the choice of request-time sequence
`ρ` (`speakerPrePauseTime_eq`). -/
noncomputable def speakerPrePauseTime {w : World H R} (hw : Devices m f d w) (r : Fin R)
    (b : ℕ) : Time :=
  fifoMax (fun b' => (hw.speaker_asked r b).choose b' + d.deviceJitter (some (m.device r)) b') b

/-- On any shaped draw, every request-time sequence `ρ` matching `m.speakerLead r` on `b' ≤ b`
determines the same pre-pause FIFO callback time `speakerPrePauseTime hw r b`. -/
theorem speakerPrePauseTime_eq {w : World H R} (hw : Devices m f d w) (hd : d.Shaped f)
    (r : Fin R) (b : ℕ) (ρ : ℕ → Time)
    (hρ : ∀ b' ≤ b,
      d.deviceReading f (some (m.device r)) ((w.speaker r).out ((w.speaker r).first b'))
        - d.deviceReading f (some (m.device r)) (ρ b') = m.speakerLead r) :
    fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
      = speakerPrePauseTime hw r b := by
  have hinj : Function.Injective (d.deviceReading f (some (m.device r))) :=
    (Draw.deviceClock hd (some (m.device r))).strictMono.injective
  have hρ₀ := (hw.speaker_asked r b).choose_spec.1
  unfold speakerPrePauseTime
  refine Finset.sup'_congr _ rfl fun b' hb' => ?_
  have hle : b' ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hb')
  have heq : ρ b' = (hw.speaker_asked r b).choose b' := hinj (by linarith [hρ b' hle, hρ₀ b' hle])
  rw [heq]

/-- **The capture timestamp median is immune to gross outliers and large pauses**
(`capture_medianResidualEst_error_le_of_clean_majority`). In a world built from a shaped draw,
take the residuals of the `M` capture blocks from `b₀`. If fewer than half of these blocks either
carry a gross outlier (`reportOutlier ≠ 0`) or have host-pause backlog above `B` at callback time,
the Gaussian report error stays within `E` on the window, and the window's blocks start within `T`
of block `b₀`, then the median lies within
`E + q / 2 + 2 (exp m.clockTolerance - 1) T + |pauseReportBias none| * B` of the sender's clock
reading at the capture of block `b₀`. -/
theorem capture_medianResidualEst_error_le_of_clean_majority {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (b₀ M : ℕ) {E T B : ℝ}
    (herr : ∀ j : Fin M,
      |d.reportError none (w.source.capture (w.source.first (b₀ + j)))| ≤ E)
    (hspan : ∀ j : Fin M,
      |w.source.capture (w.source.first (b₀ + j)) - w.source.capture (w.source.first b₀)| ≤ T)
    (hbad : 2 * (Finset.univ.filter fun j : Fin M =>
      d.reportOutlier none (b₀ + j) ≠ 0
        ∨ B < GenerativeWorld.backlog (d.hostPaused w.sender)
            (capturePrePauseTime w d (b₀ + j))).card < M) :
    |medianResidualEst (List.ofFn (captureWindow w b₀ M))
        - (w.clock w.sender).read (w.source.capture (w.source.first b₀))|
      ≤ E + m.reportQuantum none / 2 + 2 * (Real.exp m.clockTolerance - 1) * T
        + |f.pauseReportBias none| * B := by
  refine medianResidualEst_ofFn_error_le _ (fun j hj => ?_) hbad
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not, not_lt] at hj
  set t₀ := w.source.capture (w.source.first b₀)
  set tj := w.source.capture (w.source.first (b₀ + j))
  have hrep := hw.capture_reported (b₀ + j)
  have hdev : d.deviceReading f none tj - d.deviceReading f none t₀
      = ((w.source.first (b₀ + j) : ℝ) - (w.source.first b₀ : ℝ)) / w.rate := by
    rw [hw.rate_eq, sub_div, ← hw.capture (w.source.first (b₀ + j)),
      ← hw.capture (w.source.first b₀)]
    ring
  have hclock := abs_read_sub_sub_read_le (Draw.hostRateBounds hw hd w.sender)
    (Draw.deviceRateBounds hd none) t₀ tj
  have hq := abs_le.2 (hd.reportQuant_mem none (b₀ + j))
  have hκ : 0 ≤ Real.exp m.clockTolerance - 1 := by
    have := Real.add_one_le_exp m.clockTolerance
    linarith [m.clockTolerance_nonneg]
  have hdecomp : captureWindow w b₀ M j - (w.clock w.sender).read t₀
      = ((w.clock w.sender).read tj - (w.clock w.sender).read t₀
          - ((Draw.deviceClock hd none).read tj - (Draw.deviceClock hd none).read t₀))
        + d.reportError none tj + d.reportQuant none (b₀ + j)
        + f.pauseReportBias none
          * GenerativeWorld.backlog (d.hostPaused w.sender) (capturePrePauseTime w d (b₀ + j)) := by
    simp only [captureWindow, counterResidual, hrep, capturePrePauseTime, Draw.totalReportError,
      hj.1, add_zero]
    rw [← hdev]
    simp only [Draw.deviceClock]
    ring
  have hbias : |f.pauseReportBias none
      * GenerativeWorld.backlog (d.hostPaused w.sender) (capturePrePauseTime w d (b₀ + j))|
      ≤ |f.pauseReportBias none| * B := by
    rw [abs_mul, abs_of_nonneg (backlog_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hj.2 (abs_nonneg _)
  rw [hdecomp]
  calc _ ≤ |((w.clock w.sender).read tj - (w.clock w.sender).read t₀
              - ((Draw.deviceClock hd none).read tj - (Draw.deviceClock hd none).read t₀))
            + d.reportError none tj + d.reportQuant none (b₀ + j)|
          + |f.pauseReportBias none
            * GenerativeWorld.backlog (d.hostPaused w.sender)
              (capturePrePauseTime w d (b₀ + j))| := abs_add_le _ _
    _ ≤ (|(w.clock w.sender).read tj - (w.clock w.sender).read t₀
            - ((Draw.deviceClock hd none).read tj - (Draw.deviceClock hd none).read t₀)|
          + |d.reportError none tj| + |d.reportQuant none (b₀ + j)|)
        + |f.pauseReportBias none| * B := add_le_add (abs_add_three _ _ _) hbias
    _ ≤ (2 * (Real.exp m.clockTolerance - 1) * T + E + m.reportQuantum none / 2)
        + |f.pauseReportBias none| * B := by
        gcongr
        · exact hclock.trans (mul_le_mul_of_nonneg_left (hspan j) (by positivity))
        · exact herr j
    _ = _ := by ring

/-- **The capture timestamp median is immune to gross outliers**
(`capture_medianResidualEst_error_le`). In a world built from a shaped draw, take the residuals of
the `M` capture blocks from `b₀`. If fewer than half of these blocks carry a gross outlier
(`reportOutlier ≠ 0`), of any size, clean blocks have host-pause backlog at most `B` at callback
time, the Gaussian report error stays within `E` on the window, and the window's blocks start
within `T` of block `b₀`, then the median lies within
`E + q / 2 + 2 (exp m.clockTolerance - 1) T + |pauseReportBias none| * B` of the sender's clock
reading at the capture of block `b₀`. -/
theorem capture_medianResidualEst_error_le {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (b₀ M : ℕ) {E T B : ℝ}
    (herr : ∀ j : Fin M,
      |d.reportError none (w.source.capture (w.source.first (b₀ + j)))| ≤ E)
    (hspan : ∀ j : Fin M,
      |w.source.capture (w.source.first (b₀ + j)) - w.source.capture (w.source.first b₀)| ≤ T)
    (hpause : ∀ j : Fin M, d.reportOutlier none (b₀ + j) = 0 →
      GenerativeWorld.backlog (d.hostPaused w.sender) (capturePrePauseTime w d (b₀ + j)) ≤ B)
    (hout : 2 * (Finset.univ.filter fun j : Fin M => d.reportOutlier none (b₀ + j) ≠ 0).card
      < M) :
    |medianResidualEst (List.ofFn (captureWindow w b₀ M))
        - (w.clock w.sender).read (w.source.capture (w.source.first b₀))|
      ≤ E + m.reportQuantum none / 2 + 2 * (Real.exp m.clockTolerance - 1) * T
        + |f.pauseReportBias none| * B := by
  refine capture_medianResidualEst_error_le_of_clean_majority hw hd b₀ M herr hspan ?_
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_)) hout
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_contra h0
  rcases hj with hne | hlt
  · exact hne h0
  · exact not_le.2 hlt (hpause j h0)

/-- Zero-pause specialization of `capture_medianResidualEst_error_le`: when clean blocks have zero
host-pause backlog at callback time, the pause-bias term vanishes for every `f.pauseReportBias`. -/
theorem capture_medianResidualEst_error_le_of_nopause {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (b₀ M : ℕ) {E T : ℝ}
    (herr : ∀ j : Fin M,
      |d.reportError none (w.source.capture (w.source.first (b₀ + j)))| ≤ E)
    (hspan : ∀ j : Fin M,
      |w.source.capture (w.source.first (b₀ + j)) - w.source.capture (w.source.first b₀)| ≤ T)
    (hpause : ∀ j : Fin M, d.reportOutlier none (b₀ + j) = 0 →
      GenerativeWorld.backlog (d.hostPaused w.sender) (capturePrePauseTime w d (b₀ + j)) = 0)
    (hout : 2 * (Finset.univ.filter fun j : Fin M => d.reportOutlier none (b₀ + j) ≠ 0).card
      < M) :
    |medianResidualEst (List.ofFn (captureWindow w b₀ M))
        - (w.clock w.sender).read (w.source.capture (w.source.first b₀))|
      ≤ E + m.reportQuantum none / 2 + 2 * (Real.exp m.clockTolerance - 1) * T := by
  simpa only [mul_zero, add_zero] using
    capture_medianResidualEst_error_le hw hd b₀ M (B := 0) herr hspan
      (fun j hj => (hpause j hj).le) hout

/-- Zero-bias specialization of `capture_medianResidualEst_error_le`: when
`f.pauseReportBias none = 0`, the pause-bias term vanishes regardless of host pauses. -/
theorem capture_medianResidualEst_error_le_of_bias_zero {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (b₀ M : ℕ) {E T : ℝ}
    (herr : ∀ j : Fin M,
      |d.reportError none (w.source.capture (w.source.first (b₀ + j)))| ≤ E)
    (hspan : ∀ j : Fin M,
      |w.source.capture (w.source.first (b₀ + j)) - w.source.capture (w.source.first b₀)| ≤ T)
    (hbias : f.pauseReportBias none = 0)
    (hout : 2 * (Finset.univ.filter fun j : Fin M => d.reportOutlier none (b₀ + j) ≠ 0).card
      < M) :
    |medianResidualEst (List.ofFn (captureWindow w b₀ M))
        - (w.clock w.sender).read (w.source.capture (w.source.first b₀))|
      ≤ E + m.reportQuantum none / 2 + 2 * (Real.exp m.clockTolerance - 1) * T := by
  have hM : 0 < M := by omega
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  set B := Finset.univ.sup' hne fun j : Fin M =>
    GenerativeWorld.backlog (d.hostPaused w.sender) (capturePrePauseTime w d (b₀ + j))
  have h := capture_medianResidualEst_error_le hw hd b₀ M (B := B) herr hspan
    (fun j _ => Finset.le_sup' (f := fun j : Fin M =>
      GenerativeWorld.backlog (d.hostPaused w.sender) (capturePrePauseTime w d (b₀ + j)))
      (Finset.mem_univ j)) hout
  simpa only [hbias, abs_zero, zero_mul, add_zero] using h

/-- **The playback timestamp median is immune to gross outliers and large pauses**
(`speaker_medianResidualEst_error_le_of_clean_majority`). The playback counterpart of
`capture_medianResidualEst_error_le_of_clean_majority` for speaker `r`. -/
theorem speaker_medianResidualEst_error_le_of_clean_majority {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (r : Fin R) (b₀ M : ℕ) {E T B : ℝ}
    (herr : ∀ j : Fin M, |d.reportError (some (m.device r))
      ((w.speaker r).out ((w.speaker r).first (b₀ + j)))| ≤ E)
    (hspan : ∀ j : Fin M, |(w.speaker r).out ((w.speaker r).first (b₀ + j))
      - (w.speaker r).out ((w.speaker r).first b₀)| ≤ T)
    (hbad : 2 * (Finset.univ.filter fun j : Fin M =>
      d.reportOutlier (some (m.device r)) (b₀ + j) ≠ 0
        ∨ B < GenerativeWorld.backlog (d.hostPaused (w.host r))
            (speakerPrePauseTime hw r (b₀ + j))).card < M) :
    |medianResidualEst (List.ofFn (speakerWindow w r b₀ M))
        - (w.clock (w.host r)).read ((w.speaker r).out ((w.speaker r).first b₀))|
      ≤ E + m.reportQuantum (some (m.device r)) / 2
        + 2 * (Real.exp m.clockTolerance - 1) * T
        + |f.pauseReportBias (some (m.device r))| * B := by
  refine medianResidualEst_ofFn_error_le _ (fun j hj => ?_) hbad
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not, not_lt] at hj
  set t₀ := (w.speaker r).out ((w.speaker r).first b₀)
  set tj := (w.speaker r).out ((w.speaker r).first (b₀ + j))
  have hrep := hw.speaker_reported r (b₀ + j) (hw.speaker_asked r (b₀ + j)).choose
    (hw.speaker_asked r (b₀ + j)).choose_spec.1
  have hdev : d.deviceReading f (some (m.device r)) tj - d.deviceReading f (some (m.device r)) t₀
      = (((w.speaker r).first (b₀ + j) : ℝ) - ((w.speaker r).first b₀ : ℝ)) / w.rate := by
    rw [hw.rate_eq, sub_div, ← hw.speaker_out r ((w.speaker r).first (b₀ + j)),
      ← hw.speaker_out r ((w.speaker r).first b₀)]
    ring
  have hclock := abs_read_sub_sub_read_le (Draw.hostRateBounds hw hd (w.host r))
    (Draw.deviceRateBounds hd (some (m.device r))) t₀ tj
  have hq := abs_le.2 (hd.reportQuant_mem (some (m.device r)) (b₀ + j))
  have hκ : 0 ≤ Real.exp m.clockTolerance - 1 := by
    have := Real.add_one_le_exp m.clockTolerance
    linarith [m.clockTolerance_nonneg]
  have hdecomp : speakerWindow w r b₀ M j - (w.clock (w.host r)).read t₀
      = ((w.clock (w.host r)).read tj - (w.clock (w.host r)).read t₀
          - ((Draw.deviceClock hd (some (m.device r))).read tj
            - (Draw.deviceClock hd (some (m.device r))).read t₀))
        + d.reportError (some (m.device r)) tj
        + d.reportQuant (some (m.device r)) (b₀ + j)
        + f.pauseReportBias (some (m.device r))
          * GenerativeWorld.backlog (d.hostPaused (w.host r))
              (speakerPrePauseTime hw r (b₀ + j)) := by
    simp only [speakerWindow, counterResidual, hrep, speakerPrePauseTime, Draw.totalReportError,
      hj.1, add_zero]
    rw [← hdev]
    simp only [Draw.deviceClock]
    ring
  have hbias : |f.pauseReportBias (some (m.device r))
      * GenerativeWorld.backlog (d.hostPaused (w.host r)) (speakerPrePauseTime hw r (b₀ + j))|
      ≤ |f.pauseReportBias (some (m.device r))| * B := by
    rw [abs_mul, abs_of_nonneg (backlog_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hj.2 (abs_nonneg _)
  rw [hdecomp]
  calc _ ≤ |((w.clock (w.host r)).read tj - (w.clock (w.host r)).read t₀
              - ((Draw.deviceClock hd (some (m.device r))).read tj
                - (Draw.deviceClock hd (some (m.device r))).read t₀))
            + d.reportError (some (m.device r)) tj
            + d.reportQuant (some (m.device r)) (b₀ + j)|
          + |f.pauseReportBias (some (m.device r))
            * GenerativeWorld.backlog (d.hostPaused (w.host r))
              (speakerPrePauseTime hw r (b₀ + j))| := abs_add_le _ _
    _ ≤ (|(w.clock (w.host r)).read tj - (w.clock (w.host r)).read t₀
            - ((Draw.deviceClock hd (some (m.device r))).read tj
              - (Draw.deviceClock hd (some (m.device r))).read t₀)|
          + |d.reportError (some (m.device r)) tj|
          + |d.reportQuant (some (m.device r)) (b₀ + j)|)
        + |f.pauseReportBias (some (m.device r))| * B :=
      add_le_add (abs_add_three _ _ _) hbias
    _ ≤ (2 * (Real.exp m.clockTolerance - 1) * T + E
          + m.reportQuantum (some (m.device r)) / 2)
        + |f.pauseReportBias (some (m.device r))| * B := by
        gcongr
        · exact hclock.trans (mul_le_mul_of_nonneg_left (hspan j) (by positivity))
        · exact herr j
    _ = _ := by ring

/-- **The playback timestamp median is immune to gross outliers**
(`speaker_medianResidualEst_error_le`). The same as `capture_medianResidualEst_error_le` for the
playback device of speaker `r`: when clean blocks have host-pause backlog at most `B` at callback
time, the median of the window's residuals lies within
`E + q / 2 + 2 (exp m.clockTolerance - 1) T + |pauseReportBias (some (m.device r))| * B` of the
speaker's host clock reading when the first output sample of block `b₀` leaves. -/
theorem speaker_medianResidualEst_error_le {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (r : Fin R) (b₀ M : ℕ) {E T B : ℝ}
    (herr : ∀ j : Fin M, |d.reportError (some (m.device r))
      ((w.speaker r).out ((w.speaker r).first (b₀ + j)))| ≤ E)
    (hspan : ∀ j : Fin M, |(w.speaker r).out ((w.speaker r).first (b₀ + j))
      - (w.speaker r).out ((w.speaker r).first b₀)| ≤ T)
    (hpause : ∀ j : Fin M, d.reportOutlier (some (m.device r)) (b₀ + j) = 0 →
      GenerativeWorld.backlog (d.hostPaused (w.host r))
        (speakerPrePauseTime hw r (b₀ + j)) ≤ B)
    (hout : 2 * (Finset.univ.filter fun j : Fin M =>
      d.reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card < M) :
    |medianResidualEst (List.ofFn (speakerWindow w r b₀ M))
        - (w.clock (w.host r)).read ((w.speaker r).out ((w.speaker r).first b₀))|
      ≤ E + m.reportQuantum (some (m.device r)) / 2
        + 2 * (Real.exp m.clockTolerance - 1) * T
        + |f.pauseReportBias (some (m.device r))| * B := by
  refine speaker_medianResidualEst_error_le_of_clean_majority hw hd r b₀ M herr hspan ?_
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_)) hout
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_contra h0
  rcases hj with hne | hlt
  · exact hne h0
  · exact not_le.2 hlt (hpause j h0)

/-- Zero-pause specialization of `speaker_medianResidualEst_error_le`: when clean blocks have zero
host-pause backlog at callback time, the pause-bias term vanishes for every `f.pauseReportBias`. -/
theorem speaker_medianResidualEst_error_le_of_nopause {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (r : Fin R) (b₀ M : ℕ) {E T : ℝ}
    (herr : ∀ j : Fin M, |d.reportError (some (m.device r))
      ((w.speaker r).out ((w.speaker r).first (b₀ + j)))| ≤ E)
    (hspan : ∀ j : Fin M, |(w.speaker r).out ((w.speaker r).first (b₀ + j))
      - (w.speaker r).out ((w.speaker r).first b₀)| ≤ T)
    (hpause : ∀ j : Fin M, d.reportOutlier (some (m.device r)) (b₀ + j) = 0 →
      GenerativeWorld.backlog (d.hostPaused (w.host r))
        (speakerPrePauseTime hw r (b₀ + j)) = 0)
    (hout : 2 * (Finset.univ.filter fun j : Fin M =>
      d.reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card < M) :
    |medianResidualEst (List.ofFn (speakerWindow w r b₀ M))
        - (w.clock (w.host r)).read ((w.speaker r).out ((w.speaker r).first b₀))|
      ≤ E + m.reportQuantum (some (m.device r)) / 2
        + 2 * (Real.exp m.clockTolerance - 1) * T := by
  simpa only [mul_zero, add_zero] using
    speaker_medianResidualEst_error_le hw hd r b₀ M (B := 0) herr hspan
      (fun j hj => (hpause j hj).le) hout

/-- Zero-bias specialization of `speaker_medianResidualEst_error_le`: when
`f.pauseReportBias (some (m.device r)) = 0`, the pause-bias term vanishes regardless of host
pauses. -/
theorem speaker_medianResidualEst_error_le_of_bias_zero {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (r : Fin R) (b₀ M : ℕ) {E T : ℝ}
    (herr : ∀ j : Fin M, |d.reportError (some (m.device r))
      ((w.speaker r).out ((w.speaker r).first (b₀ + j)))| ≤ E)
    (hspan : ∀ j : Fin M, |(w.speaker r).out ((w.speaker r).first (b₀ + j))
      - (w.speaker r).out ((w.speaker r).first b₀)| ≤ T)
    (hbias : f.pauseReportBias (some (m.device r)) = 0)
    (hout : 2 * (Finset.univ.filter fun j : Fin M =>
      d.reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card < M) :
    |medianResidualEst (List.ofFn (speakerWindow w r b₀ M))
        - (w.clock (w.host r)).read ((w.speaker r).out ((w.speaker r).first b₀))|
      ≤ E + m.reportQuantum (some (m.device r)) / 2
        + 2 * (Real.exp m.clockTolerance - 1) * T := by
  have hM : 0 < M := by omega
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  set B := Finset.univ.sup' hne fun j : Fin M =>
    GenerativeWorld.backlog (d.hostPaused (w.host r)) (speakerPrePauseTime hw r (b₀ + j))
  have h := speaker_medianResidualEst_error_le hw hd r b₀ M (B := B) herr hspan
    (fun j _ => Finset.le_sup' (f := fun j : Fin M =>
      GenerativeWorld.backlog (d.hostPaused (w.host r)) (speakerPrePauseTime hw r (b₀ + j)))
      (Finset.mem_univ j)) hout
  simpa only [hbias, abs_zero, zero_mul, add_zero] using h

/-! ## How often a window holds too many gross outliers -/

/-- If any `q` of `M` events occur together with probability at most `p ^ q`, at least `q` of them
occur with probability at most `C(M, q) p ^ q`. -/
theorem measure_card_ge_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M q : ℕ}
    (A : Fin M → Set Ω) [∀ ω, DecidablePred fun j => ω ∈ A j] {p : ℝ}
    (hrate : ∀ T : Finset (Fin M), T.card = q → P (⋂ j ∈ T, A j) ≤ ENNReal.ofReal (p ^ q)) :
    P {ω | q ≤ (Finset.univ.filter fun j => ω ∈ A j).card}
      ≤ ENNReal.ofReal (M.choose q * p ^ q) := by
  have hsub : {ω | q ≤ (Finset.univ.filter fun j => ω ∈ A j).card}
      ⊆ ⋃ T ∈ Finset.powersetCard q (Finset.univ : Finset (Fin M)), ⋂ j ∈ T, A j := by
    intro ω hω
    have hcard : q ≤ (Finset.univ.filter fun j => ω ∈ A j).card := hω
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    simp only [Set.mem_iUnion, Set.mem_iInter]
    refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTcard⟩, fun j hj => ?_⟩
    simpa using hTS hj
  calc P {ω | q ≤ (Finset.univ.filter fun j => ω ∈ A j).card}
      ≤ P (⋃ T ∈ Finset.powersetCard q (Finset.univ : Finset (Fin M)), ⋂ j ∈ T, A j) :=
        measure_mono hsub
    _ ≤ ∑ T ∈ Finset.powersetCard q (Finset.univ : Finset (Fin M)), P (⋂ j ∈ T, A j) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ Finset.powersetCard q (Finset.univ : Finset (Fin M)), ENNReal.ofReal (p ^ q) :=
        Finset.sum_le_sum fun T hT => hrate T (Finset.mem_powersetCard.1 hT).2
    _ = ENNReal.ofReal (M.choose q * p ^ q) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- A block carries a gross outlier with probability at most the told cap: under the law
`outlierLaw p L`, the value is nonzero with probability at most `p`. -/
theorem outlierLaw_compl_zero_le {p : ℝ} {L : Measure ℝ} [IsProbabilityMeasure L] :
    outlierLaw p L {0}ᶜ ≤ ENNReal.ofReal p := by
  have h0 : Measure.dirac (0 : ℝ) {0}ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
    simp
  simp only [outlierLaw, add_apply, smul_apply, smul_eq_mul, h0, mul_zero, zero_add]
  calc ENNReal.ofReal p * L {0}ᶜ ≤ ENNReal.ofReal p * 1 := by gcongr; exact prob_le_one
    _ = ENNReal.ofReal p := mul_one _

/-- **Gross outliers of a device window** (`measure_window_outliers_ge_le`). In every random
world of member `f`, at least `q = M - M / 2` of the `M` blocks `b₀, …, b₀ + M - 1` of device `x`
carry a gross timestamp outlier with probability at most `C(M, q) c ^ q`, where `c` is the told
cap `m.reportOutlierCap < 1/2` on the outlier rate. -/
theorem measure_window_outliers_ge_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (x : Option (Fin R)) (b₀ M : ℕ) :
    P {ω | M - M / 2
        ≤ (Finset.univ.filter fun j : Fin M => (D ω).reportOutlier x (b₀ + j) ≠ 0).card}
      ≤ ENNReal.ofReal (M.choose (M - M / 2) * m.reportOutlierCap ^ (M - M / 2)) := by
  classical
  have hY := hD.reportOutlier_law x
  have hcap0 := m.reportOutlierCap_nonneg
  have hmu : ∀ n : ℕ, outlierLaw (f.reportOutlierRate x) (f.reportOutlierLaw x) {0}ᶜ
      ≤ ENNReal.ofReal m.reportOutlierCap := fun _ =>
    outlierLaw_compl_zero_le.trans (ENNReal.ofReal_le_ofReal (f.reportOutlierRate_le x))
  have hset : {ω | M - M / 2
      ≤ (Finset.univ.filter fun j : Fin M => (D ω).reportOutlier x (b₀ + j) ≠ 0).card}
      = {ω | M - M / 2 ≤ (Finset.univ.filter fun j : Fin M =>
          ω ∈ {ω' | (D ω').reportOutlier x (b₀ + j) ≠ 0}).card} := rfl
  rw [hset]
  refine measure_card_ge_le P _ fun T hT => ?_
  set T' : Finset ℕ := T.image fun j : Fin M => b₀ + (j : ℕ) with hT'
  have hinj : Function.Injective fun j : Fin M => b₀ + (j : ℕ) := fun a b hab =>
    Fin.ext (by simpa using hab)
  have hcardT' : T'.card = T.card := Finset.card_image_of_injective _ hinj
  have hpre : (⋂ j ∈ T, {ω | (D ω).reportOutlier x (b₀ + j) ≠ 0})
      = (fun ω => (D ω).reportOutlier x) ⁻¹' Set.pi (↑T') (fun _ => ({0}ᶜ : Set ℝ)) := by
    ext ω
    simp [hT', Set.mem_pi]
  have hmeas : MeasurableSet (Set.pi (↑T' : Set ℕ) (fun _ => ({0}ᶜ : Set ℝ))) :=
    MeasurableSet.pi T'.countable_toSet fun _ _ => (measurableSet_singleton 0).compl
  have hinst : ∀ _ : ℕ,
      IsProbabilityMeasure (outlierLaw (f.reportOutlierRate x) (f.reportOutlierLaw x)) :=
    fun _ => outlierLaw_prob (f.reportOutlierRate_nonneg x) (f.reportOutlierRate_le_one x)
  rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable hmeas, hY.map_eq,
    Measure.infinitePi_pi (hμ := hinst) _ fun _ _ => (measurableSet_singleton 0).compl]
  calc ∏ n ∈ T', outlierLaw (f.reportOutlierRate x) (f.reportOutlierLaw x) {0}ᶜ
      ≤ ∏ _n ∈ T', ENNReal.ofReal m.reportOutlierCap := Finset.prod_le_prod fun n _ => hmu n
    _ = ENNReal.ofReal (m.reportOutlierCap ^ (M - M / 2)) := by
        rw [Finset.prod_const, hcardT', hT, ENNReal.ofReal_pow hcap0]

/-- With a window of `25` blocks and the outlier cap at most `1/50`, a window holds `13` or more
gross outliers with probability below `10⁻¹⁰`. -/
theorem measure_window25_outliers_lt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (x : Option (Fin R)) (b₀ : ℕ)
    (hcap : m.reportOutlierCap ≤ 1 / 50) :
    P {ω | 25 - 25 / 2
        ≤ (Finset.univ.filter fun j : Fin 25 => (D ω).reportOutlier x (b₀ + j) ≠ 0).card}
      ≤ ENNReal.ofReal (1 / 10 ^ 10) := by
  refine (measure_window_outliers_ge_le hD x b₀ 25).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcap0 := m.reportOutlierCap_nonneg
  calc ((25 : ℕ).choose (25 - 25 / 2) : ℝ) * m.reportOutlierCap ^ (25 - 25 / 2)
      ≤ ((25 : ℕ).choose (25 - 25 / 2) : ℝ) * (1 / 50 : ℝ) ^ (25 - 25 / 2) := by gcongr
    _ ≤ 1 / 10 ^ 10 := choose_mul_pow_window25_lt.le

/-! ## Moments of the symmetric Beta law -/

/-- The Beta density is nonnegative for positive shapes. -/
theorem betaPDFReal_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ betaPDFReal a b x := by
  unfold betaPDFReal
  split_ifs with h
  · have := beta_pos ha hb
    have h1 := Real.rpow_nonneg h.1.le (a - 1)
    have h2 := Real.rpow_nonneg (by linarith [h.2] : (0 : ℝ) ≤ 1 - x) (b - 1)
    positivity
  · exact le_rfl

/-- The Beta density integrates to one. -/
theorem integral_betaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, betaPDFReal a b x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
    (betaPDFReal_nonneg ha hb)) (measurable_betaPDFReal a b).aestronglyMeasurable]
  have h := lintegral_betaPDF_eq_one ha hb
  simp only [betaPDF] at h
  rw [h, ENNReal.toReal_one]

/-- The symmetric Beta density is symmetric about `1/2`. -/
theorem betaPDFReal_one_sub (k x : ℝ) : betaPDFReal k k (1 - x) = betaPDFReal k k x := by
  unfold betaPDFReal
  by_cases h : 0 < x ∧ x < 1
  · have h' : 0 < 1 - x ∧ 1 - x < 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [ite_eq_left h', ite_eq_left h, sub_sub_cancel]
    ring
  · have h' : ¬(0 < 1 - x ∧ 1 - x < 1) := fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩
    rw [ite_eq_right h', ite_eq_right h]

/-- Integrals against the Beta law are integrals against its density. -/
theorem integral_betaMeasure_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂(betaMeasure a b) = ∫ x, betaPDFReal a b x * g x := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg ha hb x), smul_eq_mul]

/-- The Beta law lives on `(0, 1)`. -/
theorem ae_mem_Ioo_betaMeasure (a b : ℝ) : ∀ᵐ x ∂(betaMeasure a b), x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  have : {x : ℝ | x ∉ Set.Ioo (0 : ℝ) 1} = (Set.Ioo (0 : ℝ) 1)ᶜ := rfl
  rw [this]
  exact GenerativeWorld.betaMeasure_compl_Ioo a b

/-- A function bounded on `(0, 1)` and measurable is integrable against the Beta law. -/
theorem integrable_betaMeasure_of_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |g x| ≤ C) :
    Integrable g (betaMeasure a b) := by
  have _ := isProbabilityMeasureBeta ha hb
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Ioo_betaMeasure a b] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx

/-- The symmetric Beta law is invariant under `x ↦ 1 - x`. -/
theorem integral_betaMeasure_one_sub {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ) :
    ∫ x, g (1 - x) ∂(betaMeasure k k) = ∫ x, g x ∂(betaMeasure k k) := by
  rw [integral_betaMeasure_eq hk hk, integral_betaMeasure_eq hk hk]
  have h := integral_sub_left_eq_self (μ := (volume : Measure ℝ))
    (fun x => betaPDFReal k k x * g x) 1
  simp only [betaPDFReal_one_sub] at h
  exact h

/-- **The symmetric Beta law has mean `1/2`.** -/
theorem integral_id_betaMeasure {k : ℝ} (hk : 0 < k) :
    ∫ x, x ∂(betaMeasure k k) = 1 / 2 := by
  have _ := isProbabilityMeasureBeta hk hk
  have hint : Integrable (fun x : ℝ => x) (betaMeasure k k) :=
    integrable_betaMeasure_of_bound hk hk measurable_id fun x hx => by
      rw [abs_of_pos hx.1]; exact hx.2.le
  have hsym := integral_betaMeasure_one_sub hk (fun x => x)
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hsym
  linarith

/-- The Beta function at `k + 1, k + 1` is `k / (2 (2 k + 1))` times its value at `k, k`. -/
theorem beta_succ_succ {k : ℝ} (hk : 0 < k) :
    beta (k + 1) (k + 1) = k / (2 * (2 * k + 1)) * beta k k := by
  unfold beta
  have h1 : Real.Gamma (k + 1) = k * Real.Gamma k := Real.Gamma_add_one hk.ne'
  have h2 : (k + 1) + (k + 1) = (2 * k + 1) + 1 := by ring
  have h3 : Real.Gamma ((2 * k + 1) + 1) = (2 * k + 1) * Real.Gamma (2 * k + 1) :=
    Real.Gamma_add_one (by positivity)
  have h4 : Real.Gamma (2 * k + 1) = (2 * k) * Real.Gamma (2 * k) :=
    Real.Gamma_add_one (by positivity)
  have h5 : k + k = 2 * k := by ring
  have hG : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  have hG2 : 0 < Real.Gamma (2 * k) := Real.Gamma_pos_of_pos (by positivity)
  rw [h1, h2, h3, h4, h5]
  field_simp

/-- Under the symmetric Beta law, `E[x (1 - x)] = k / (2 (2 k + 1))`. -/
theorem integral_mul_one_sub_betaMeasure {k : ℝ} (hk : 0 < k) :
    ∫ x, x * (1 - x) ∂(betaMeasure k k) = k / (2 * (2 * k + 1)) := by
  rw [integral_betaMeasure_eq hk hk]
  have hpt : ∀ x, betaPDFReal k k x * (x * (1 - x))
      = beta (k + 1) (k + 1) / beta k k * betaPDFReal (k + 1) (k + 1) x := by
    intro x
    unfold betaPDFReal
    split_ifs with h
    · have hx0 := h.1
      have hx1 : 0 < 1 - x := by linarith [h.2]
      have hb := beta_pos hk hk
      have hb' := beta_pos (by linarith : 0 < k + 1) (by linarith : 0 < k + 1)
      rw [show k + 1 - 1 = (k - 1) + 1 by ring, Real.rpow_add_one hx0.ne',
        Real.rpow_add_one hx1.ne']
      field_simp
    · simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_betaPDFReal (by linarith) (by linarith), mul_one,
    beta_succ_succ hk]
  have hb := beta_pos hk hk
  field_simp

/-- **The symmetric Beta law has variance `1 / (4 (2 k + 1))`.** -/
theorem integral_sub_half_sq_betaMeasure {k : ℝ} (hk : 0 < k) :
    ∫ x, (x - 1 / 2) ^ 2 ∂(betaMeasure k k) = 1 / (4 * (2 * k + 1)) := by
  have _ := isProbabilityMeasureBeta hk hk
  have hint : Integrable (fun x : ℝ => x * (1 - x)) (betaMeasure k k) :=
    integrable_betaMeasure_of_bound hk hk (C := 1) (by fun_prop) fun x hx => by
      have h1 : 0 < 1 - x := by linarith [hx.2]
      rw [abs_of_pos (mul_pos hx.1 h1)]
      nlinarith [hx.1, hx.2]
  have hpt : ∀ x : ℝ, (x - 1 / 2) ^ 2 = 1 / 4 - x * (1 - x) := fun x => by ring
  simp_rw [hpt]
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_mul_one_sub_betaMeasure hk]
  field_simp
  ring

/-! ## The gauge fiber averages back to the prior -/

section Fiber

variable [Fintype H] [DecidableEq H]

/-- The density of the prior `splitPrior m` of the edge splits: the product of the Beta
densities of the edges. -/
noncomputable def splitDensity (m : Told H R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  ∏ z : Edge H, betaPDF (m.edgeShape z) (m.edgeShape z) (s z)

/-- The density of the split prior is measurable. -/
theorem measurable_splitDensity (m : Told H R) : Measurable (splitDensity m) :=
  Finset.measurable_prod _ fun z _ =>
    (measurable_betaPDFReal (m.edgeShape z) (m.edgeShape z)).ennreal_ofReal.comp
      (measurable_pi_apply z)

/-- The weight of a shift in the fiber is the prior density of the shifted splits. -/
theorem fiberWeight_eq_splitDensity (m : Told H R) (f : Member m) (s : Edge H → ℝ)
    (δ : NonSender m → ℝ) : fiberWeight m f s δ = splitDensity m (shiftEdgeSplits m f s δ) :=
  rfl

omit [Fintype H] in
/-- A shift moves the splits by a vector that does not depend on them. -/
theorem shiftEdgeSplits_eq_add (m : Told H R) (f : Member m) (s : Edge H → ℝ)
    (δ : NonSender m → ℝ) : shiftEdgeSplits m f s δ = s + shiftEdgeSplits m f 0 δ := by
  funext z
  simp [shiftEdgeSplits]

omit [Fintype H] in
/-- The opposite shift moves the splits back. -/
theorem shiftEdgeSplits_neg_eq_sub (m : Told H R) (f : Member m) (s : Edge H → ℝ)
    (δ : NonSender m → ℝ) : shiftEdgeSplits m f s (-δ) = s - shiftEdgeSplits m f 0 δ := by
  funext z
  simp only [shiftEdgeSplits, extendDelta_neg, Pi.sub_apply, Pi.zero_apply, zero_add]
  ring

/-- The split prior has density `splitDensity m` against Lebesgue measure. -/
theorem splitPrior_eq_withDensity_splitDensity (m : Told H R) :
    splitPrior m = volume.withDensity (splitDensity m) :=
  splitPrior_eq_withDensity m

/-- Away from a null set of the prior, the fiber's normaliser is positive and finite. -/
theorem ae_inv_fiberZ_mul (m : Told H R) (f : Member m) (g : (Edge H → ℝ) → ℝ≥0∞) :
    ∀ᵐ s ∂(volume : Measure (Edge H → ℝ)),
      fiberZ m f s * ((fiberZ m f s)⁻¹ * (splitDensity m s * g s))
        = splitDensity m s * g s := by
  have h := ae_fiberZ_pos_lt_top m f
  rw [splitPrior_eq_withDensity_splitDensity, ae_withDensity_iff (measurable_splitDensity m)] at h
  filter_upwards [h] with s hs
  by_cases h0 : splitDensity m s = 0
  · rw [h0, zero_mul, mul_zero, mul_zero]
  · obtain ⟨-, hpos, hfin⟩ := hs h0
    rw [← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_mul]

/-- **The gauge fiber averages back to the prior** (`lintegral_fiber_shiftEdgeSplits`). For every
measurable `g`, averaging `g` of the shifted splits over the posterior of the shift given the
splits, and then over the prior of the splits, gives the prior average of `g`. -/
theorem lintegral_fiber_shiftEdgeSplits (m : Told H R) (f : Member m)
    {g : (Edge H → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, (∫⁻ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s) ∂splitPrior m
      = ∫⁻ s, g s ∂splitPrior m := by
  have hπ := measurable_splitDensity m
  have hZ := measurable_fiberZ m f
  have hfw := measurable_fiberWeight m f
  have hsh := measurable_shiftEdgeSplits m f
  have hfg : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      fiberWeight m f p.1 p.2 * g (shiftEdgeSplits m f p.1 p.2) := hfw.mul (hg.comp hsh)
  have hfw_s : ∀ s, Measurable (fiberWeight m f s) := fun s =>
    hfw.comp (measurable_const.prodMk measurable_id)
  have hg_s : ∀ s, Measurable fun δ => g (shiftEdgeSplits m f s δ) := fun s =>
    hg.comp (hsh.comp (measurable_const.prodMk measurable_id))
  -- The inner integral against the fiber.
  have hinner : ∀ s, ∫⁻ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s
      = (fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ * g (shiftEdgeSplits m f s δ) := by
    intro s
    rw [fiberMeasure, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ (hfw_s s) (hg_s s)]
    rfl
  have hmeas_inner : Measurable fun s => (fiberZ m f s)⁻¹
      * ∫⁻ δ, fiberWeight m f s δ * g (shiftEdgeSplits m f s δ) :=
    hZ.inv.mul hfg.lintegral_prod_right'
  -- The joint integrand on (splits, shift).
  set F : (Edge H → ℝ) × (NonSender m → ℝ) → ℝ≥0∞ := fun p =>
    splitDensity m p.1 * (fiberZ m f p.1)⁻¹
      * (fiberWeight m f p.1 p.2 * g (shiftEdgeSplits m f p.1 p.2)) with hF_def
  have hF : Measurable F :=
    ((hπ.comp measurable_fst).mul (hZ.comp measurable_fst).inv).mul hfg
  have h1 : ∫⁻ s, (∫⁻ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s) ∂splitPrior m
      = ∫⁻ s, ∫⁻ δ, F (s, δ) := by
    rw [lintegral_congr hinner, splitPrior_eq_withDensity_splitDensity,
      lintegral_withDensity_eq_lintegral_mul _ hπ hmeas_inner]
    refine lintegral_congr fun s => ?_
    have hfg_s : Measurable fun δ => fiberWeight m f s δ * g (shiftEdgeSplits m f s δ) :=
      (hfw_s s).mul (hg_s s)
    simp only [Pi.mul_apply, hF_def]
    rw [← mul_assoc]
    exact (lintegral_const_mul _ hfg_s).symm
  -- The joint integrand after moving the splits by the shift.
  set G : (NonSender m → ℝ) × (Edge H → ℝ) → ℝ≥0∞ := fun p =>
    fiberWeight m f p.2 (-p.1) * ((fiberZ m f p.2)⁻¹ * (splitDensity m p.2 * g p.2))
    with hG_def
  have hG : Measurable G :=
    (hfw.comp (measurable_snd.prodMk measurable_fst.neg)).mul
      ((hZ.comp measurable_snd).inv.mul ((hπ.comp measurable_snd).mul (hg.comp measurable_snd)))
  have h2 : ∀ δ : NonSender m → ℝ, ∫⁻ s, F (s, δ) = ∫⁻ s, G (δ, s) := by
    intro δ
    set v := shiftEdgeSplits m f 0 δ
    have hΦ : ∀ s, F (s, δ) = (fun u => G (δ, u)) (s + v) := by
      intro s
      have hZv : fiberZ m f (s + v) = fiberZ m f s := by
        rw [← shiftEdgeSplits_eq_add]
        exact fiberZ_shift m f s δ
      simp only [hF_def, hG_def]
      rw [fiberWeight_eq_splitDensity m f s δ, fiberWeight_eq_splitDensity m f (s + v) (-δ),
        shiftEdgeSplits_neg_eq_sub, add_sub_cancel_right, shiftEdgeSplits_eq_add m f s δ, hZv]
      ring
    rw [lintegral_congr hΦ]
    exact lintegral_add_right_eq_self (fun u => G (δ, u)) v
  have h3 : ∀ s, ∫⁻ δ, G (δ, s)
      = fiberZ m f s * ((fiberZ m f s)⁻¹ * (splitDensity m s * g s)) := by
    intro s
    have hneg : Measurable fun δ : NonSender m → ℝ => fiberWeight m f s (-δ) :=
      (hfw_s s).comp measurable_neg
    simp only [hG_def]
    rw [lintegral_mul_const _ hneg, lintegral_neg_eq_self (fiberWeight m f s)]
    rfl
  calc ∫⁻ s, (∫⁻ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s) ∂splitPrior m
      = ∫⁻ s, ∫⁻ δ, F (s, δ) := h1
    _ = ∫⁻ δ, ∫⁻ s, F (s, δ) := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ δ, ∫⁻ s, G (δ, s) := lintegral_congr h2
    _ = ∫⁻ s, ∫⁻ δ, G (δ, s) := lintegral_lintegral_swap hG.aemeasurable
    _ = ∫⁻ s, fiberZ m f s * ((fiberZ m f s)⁻¹ * (splitDensity m s * g s)) := lintegral_congr h3
    _ = ∫⁻ s, splitDensity m s * g s := lintegral_congr_ae (ae_inv_fiberZ_mul m f g)
    _ = ∫⁻ s, g s ∂splitPrior m := by
        rw [splitPrior_eq_withDensity_splitDensity,
          lintegral_withDensity_eq_lintegral_mul _ hπ hg]
        rfl

/-- Averaging a measurable function of the shifted splits over the posterior gives a measurable
function of the splits. -/
theorem measurable_lintegral_fiber (m : Told H R) (f : Member m) {g : (Edge H → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable fun s => ∫⁻ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s := by
  have hfw := measurable_fiberWeight m f
  have hsh := measurable_shiftEdgeSplits m f
  have hfg : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      fiberWeight m f p.1 p.2 * g (shiftEdgeSplits m f p.1 p.2) := hfw.mul (hg.comp hsh)
  have hfw_s : ∀ s, Measurable (fiberWeight m f s) := fun s =>
    hfw.comp (measurable_const.prodMk measurable_id)
  have hg_s : ∀ s, Measurable fun δ => g (shiftEdgeSplits m f s δ) := fun s =>
    hg.comp (hsh.comp (measurable_const.prodMk measurable_id))
  have hinner : (fun s => ∫⁻ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s)
      = fun s => (fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ * g (shiftEdgeSplits m f s δ) := by
    funext s
    rw [fiberMeasure, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ (hfw_s s) (hg_s s)]
    rfl
  rw [hinner]
  exact (measurable_fiberZ m f).inv.mul hfg.lintegral_prod_right'

/-- **The disintegration identity for nonnegative Bochner integrands**
(`integral_fiber_shiftEdgeSplits_of_nonneg`): for measurable `g ≥ 0` with finite prior mean, the
prior mean of the posterior mean of `g` of the shifted splits is the prior mean of `g`. -/
theorem integral_fiber_shiftEdgeSplits_of_nonneg (m : Told H R) (f : Member m)
    {g : (Edge H → ℝ) → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂splitPrior m < ⊤) :
    ∫ s, (∫ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s) ∂splitPrior m
      = ∫ s, g s ∂splitPrior m := by
  have hgo : Measurable fun x => ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp hg
  have hGm := measurable_lintegral_fiber m f hgo
  have hGint := lintegral_fiber_shiftEdgeSplits m f hgo
  have hGfin : ∀ᵐ s ∂splitPrior m,
      ∫⁻ δ, ENNReal.ofReal (g (shiftEdgeSplits m f s δ)) ∂fiberMeasure m f s < ⊤ :=
    ae_lt_top hGm (by rw [hGint]; exact hfin.ne)
  have hinner : ∀ s, ∫ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s
      = (∫⁻ δ, ENNReal.ofReal (g (shiftEdgeSplits m f s δ)) ∂fiberMeasure m f s).toReal := by
    intro s
    have hm : Measurable fun δ => g (shiftEdgeSplits m f s δ) :=
      hg.comp ((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id))
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun δ => hg0 _)
      hm.aestronglyMeasurable
  simp_rw [hinner]
  rw [integral_toReal hGm.aemeasurable hGfin, hGint,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0) hg.aestronglyMeasurable]

/-- **The disintegration identity for Bochner integrals** (`integral_fiber_shiftEdgeSplits`): for
every measurable `g` integrable under the split prior, the prior mean of the posterior mean of `g`
of the shifted splits is the prior mean of `g`. -/
theorem integral_fiber_shiftEdgeSplits (m : Told H R) (f : Member m) {g : (Edge H → ℝ) → ℝ}
    (hg : Measurable g) (hint : Integrable g (splitPrior m)) :
    ∫ s, (∫ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s) ∂splitPrior m
      = ∫ s, g s ∂splitPrior m := by
  have hp : Measurable fun x => max (g x) 0 := hg.max measurable_const
  have hn : Measurable fun x => max (-g x) 0 := hg.neg.max measurable_const
  have hpfin := hint.pos_part.lintegral_lt_top
  have hnfin := hint.neg_part.lintegral_lt_top
  have hpost : ∀ {φ : (Edge H → ℝ) → ℝ}, Measurable φ → (∀ x, 0 ≤ φ x) →
      ∫⁻ x, ENNReal.ofReal (φ x) ∂splitPrior m < ⊤ →
      ∀ᵐ s ∂splitPrior m,
        Integrable (fun δ => φ (shiftEdgeSplits m f s δ)) (fiberMeasure m f s) := by
    intro φ hφ hφ0 hφfin
    have hgo : Measurable fun x => ENNReal.ofReal (φ x) := ENNReal.measurable_ofReal.comp hφ
    filter_upwards [ae_lt_top (measurable_lintegral_fiber m f hgo)
      (by rw [lintegral_fiber_shiftEdgeSplits m f hgo]; exact hφfin.ne)] with s hs
    have hm : Measurable fun δ => φ (shiftEdgeSplits m f s δ) :=
      hφ.comp ((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id))
    exact ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun δ => hφ0 _)).2 hs⟩
  have hprior : ∀ {φ : (Edge H → ℝ) → ℝ}, Measurable φ → (∀ x, 0 ≤ φ x) →
      ∫⁻ x, ENNReal.ofReal (φ x) ∂splitPrior m < ⊤ →
      Integrable (fun s => ∫ δ, φ (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s)
        (splitPrior m) := by
    intro φ hφ hφ0 hφfin
    have hgo : Measurable fun x => ENNReal.ofReal (φ x) := ENNReal.measurable_ofReal.comp hφ
    have heq : (fun s => ∫ δ, φ (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s)
        = fun s => (∫⁻ δ, ENNReal.ofReal (φ (shiftEdgeSplits m f s δ))
            ∂fiberMeasure m f s).toReal := by
      funext s
      have hm : Measurable fun δ => φ (shiftEdgeSplits m f s δ) :=
        hφ.comp ((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id))
      exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun δ => hφ0 _)
        hm.aestronglyMeasurable
    rw [heq]
    exact integrable_toReal_of_lintegral_ne_top (measurable_lintegral_fiber m f hgo).aemeasurable
      (by rw [lintegral_fiber_shiftEdgeSplits m f hgo]; exact hφfin.ne)
  have hp0 : ∀ x, 0 ≤ max (g x) 0 := fun x => le_max_right _ _
  have hn0 : ∀ x, 0 ≤ max (-g x) 0 := fun x => le_max_right _ _
  have hinner : ∀ᵐ s ∂splitPrior m, ∫ δ, g (shiftEdgeSplits m f s δ) ∂fiberMeasure m f s
      = ∫ δ, max (g (shiftEdgeSplits m f s δ)) 0 ∂fiberMeasure m f s
        - ∫ δ, max (-g (shiftEdgeSplits m f s δ)) 0 ∂fiberMeasure m f s := by
    filter_upwards [hpost hp hp0 hpfin, hpost hn hn0 hnfin] with s hps hns
    rw [← integral_sub hps hns]
    congr 1
    funext δ
    exact (max_zero_sub_eq_self _).symm
  rw [integral_congr_ae hinner, integral_sub (hprior hp hp0 hpfin) (hprior hn hn0 hnfin),
    integral_fiber_shiftEdgeSplits_of_nonneg m f hp hp0 hpfin,
    integral_fiber_shiftEdgeSplits_of_nonneg m f hn hn0 hnfin,
    ← integral_sub hint.pos_part hint.neg_part]
  congr 1
  funext x
  exact max_zero_sub_eq_self _

end Fiber

/-! ## Linearity of the graph Laplacian -/

section LapLinear

variable {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V) (w : E → ℝ)

/-- The Laplacian is additive in the vector it acts on. -/
theorem lapApply_add (θ₁ θ₂ : V → ℝ) (v : V) :
    lapApply src tgt w (θ₁ + θ₂) v = lapApply src tgt w θ₁ v + lapApply src tgt w θ₂ v := by
  unfold lapApply
  have h1 : ∀ e, (if tgt e = v then w e * ((θ₁ + θ₂) (tgt e) - (θ₁ + θ₂) (src e)) else 0)
      = (if tgt e = v then w e * (θ₁ (tgt e) - θ₁ (src e)) else 0)
        + (if tgt e = v then w e * (θ₂ (tgt e) - θ₂ (src e)) else 0) := by
    intro e
    split_ifs
    · simp only [Pi.add_apply]; ring
    · simp
  have h2 : ∀ e, (if src e = v then w e * ((θ₁ + θ₂) (tgt e) - (θ₁ + θ₂) (src e)) else 0)
      = (if src e = v then w e * (θ₁ (tgt e) - θ₁ (src e)) else 0)
        + (if src e = v then w e * (θ₂ (tgt e) - θ₂ (src e)) else 0) := by
    intro e
    split_ifs
    · simp only [Pi.add_apply]; ring
    · simp
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_congr rfl fun e _ => h2 e,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- The Laplacian is homogeneous in the vector it acts on. -/
theorem lapApply_smul (a : ℝ) (θ : V → ℝ) (v : V) :
    lapApply src tgt w (a • θ) v = a * lapApply src tgt w θ v := by
  unfold lapApply
  have h1 : ∀ e, (if tgt e = v then w e * ((a • θ) (tgt e) - (a • θ) (src e)) else 0)
      = a * (if tgt e = v then w e * (θ (tgt e) - θ (src e)) else 0) := by
    intro e
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp
  have h2 : ∀ e, (if src e = v then w e * ((a • θ) (tgt e) - (a • θ) (src e)) else 0)
      = a * (if src e = v then w e * (θ (tgt e) - θ (src e)) else 0) := by
    intro e
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_congr rfl fun e _ => h2 e,
    ← Finset.mul_sum, ← Finset.mul_sum, mul_sub]

/-- The right-hand side of the normal equations is subtractive in the measurements. -/
theorem lapRhs_sub (y₁ y₂ : E → ℝ) (v : V) :
    lapRhs src tgt w (fun e => y₁ e - y₂ e) v = lapRhs src tgt w y₁ v - lapRhs src tgt w y₂ v := by
  unfold lapRhs
  have h1 : ∀ e, (if tgt e = v then w e * (y₁ e - y₂ e) else 0)
      = (if tgt e = v then w e * y₁ e else 0) - (if tgt e = v then w e * y₂ e else 0) := by
    intro e; split_ifs <;> ring
  have h2 : ∀ e, (if src e = v then w e * (y₁ e - y₂ e) else 0)
      = (if src e = v then w e * y₁ e else 0) - (if src e = v then w e * y₂ e else 0) := by
    intro e; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_congr rfl fun e _ => h2 e,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- Measurements that are exact differences of a vector give the Laplacian of that vector. -/
theorem lapRhs_diff (θ : V → ℝ) (v : V) :
    lapRhs src tgt w (fun e => θ (tgt e) - θ (src e)) v = lapApply src tgt w θ v := rfl

end LapLinear

/-! ## The BLUE of the gauge shift on the complete host graph -/

section Blue

variable [Fintype H] [DecidableEq H]

/-- The first host of edge `z` in the fixed order of its pair. -/
noncomputable def edgeSrc (z : Edge H) : H := (GenerativeWorld.refOrientation H z).1.1

/-- The second host of edge `z` in the fixed order of its pair. -/
noncomputable def edgeTgt (z : Edge H) : H := (GenerativeWorld.refOrientation H z).1.2

/-- The weight of edge `z`: the inverse variance `4 (2 k + 1) / R²` of the offset error
`(σ - 1/2) R` that a Beta`(k, k)` split `σ` of the round-trip time `R` causes. -/
noncomputable def edgeWeight (m : Told H R) (f : Member m) (z : Edge H) : ℝ :=
  splitWeight (m.edgeShape z) (f.roundTrip (edgeSrc z) (edgeTgt z))

/-- What the splits `s` say about the shift difference across edge `z`: `(1/2 - s z) R`. A shift
`δ` that makes the splits typical has `δ (edgeTgt z) - δ (edgeSrc z)` close to it. -/
noncomputable def edgeMeas (f : Member m) (s : Edge H → ℝ) (z : Edge H) : ℝ :=
  (1 / 2 - s z) * f.roundTrip (edgeSrc z) (edgeTgt z)

omit [Fintype H] [DecidableEq H] in
/-- Every edge has a positive weight. -/
theorem edgeWeight_pos (m : Told H R) (f : Member m) (z : Edge H) : 0 < edgeWeight m f z :=
  splitWeight_pos (m.edgeShape_pos z).le (f.roundTrip_pos _ _).ne'

/-- Every host other than the sender has an edge of positive weight to the sender. -/
theorem refWeight_edge_pos (m : Told H R) (f : Member m) {v : H} (hv : v ≠ m.sender) :
    0 < refWeight edgeSrc edgeTgt (edgeWeight m f) m.sender v := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = GenerativeWorld.pairOf m.sender v hv.symm := ⟨_, rfl⟩
  have hw := edgeWeight_pos m f z₀
  have hnn₁ : ∀ e ∈ (Finset.univ : Finset (Edge H)), 0 ≤ (if edgeTgt e = v ∧ edgeSrc e = m.sender
      then edgeWeight m f e else 0) := fun e _ => by
    split_ifs
    · exact (edgeWeight_pos m f e).le
    · exact le_rfl
  have hnn₂ : ∀ e ∈ (Finset.univ : Finset (Edge H)), 0 ≤ (if edgeSrc e = v ∧ edgeTgt e = m.sender
      then edgeWeight m f e else 0) := fun e _ => by
    split_ifs
    · exact (edgeWeight_pos m f e).le
    · exact le_rfl
  unfold refWeight
  rcases GenerativeWorld.refOrientation_pairOf m.sender v hv.symm with hp | hp
  · rw [← hz₀] at hp
    have hs : edgeSrc z₀ = m.sender := by unfold edgeSrc; rw [hp]
    have ht : edgeTgt z₀ = v := by unfold edgeTgt; rw [hp]
    have h1 := Finset.single_le_sum hnn₁ (Finset.mem_univ z₀)
    simp only [hs, ht, and_self, ite_true] at h1
    have h2 := Finset.sum_nonneg hnn₂
    linarith
  · rw [← hz₀] at hp
    have hs : edgeSrc z₀ = v := by unfold edgeSrc; rw [hp]
    have ht : edgeTgt z₀ = m.sender := by unfold edgeTgt; rw [hp]
    have h1 := Finset.single_le_sum hnn₂ (Finset.mem_univ z₀)
    simp only [hs, ht, and_self, ite_true] at h1
    have h2 := Finset.sum_nonneg hnn₁
    linarith

/-- The Jacobi sweeps of the host graph contract: some `ρ < 1` satisfies the hypotheses of
`jacobiStep_contracting`. -/
theorem streaming_contraction (m : Told H R) (f : Member m) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ v, v ≠ m.sender → 0 < wdeg edgeSrc edgeTgt (edgeWeight m f) v) ∧
      ∀ v, v ≠ m.sender → wdeg edgeSrc edgeTgt (edgeWeight m f) v
        - refWeight edgeSrc edgeTgt (edgeWeight m f) m.sender v
        ≤ ρ * wdeg edgeSrc edgeTgt (edgeWeight m f) v :=
  exists_contraction_rate edgeSrc edgeTgt (edgeWeight m f) m.sender
    (fun z => (edgeWeight_pos m f z).le) fun _ hv => refWeight_edge_pos m f hv

/-- The grounded system of the host graph has exactly one solution for every right-hand side. -/
theorem groundedSolve_existsUnique (m : Told H R) (f : Member m) (b : H → ℝ) :
    ∃! θ : H → ℝ, θ m.sender = 0 ∧
      ∀ v, v ≠ m.sender → lapApply edgeSrc edgeTgt (edgeWeight m f) θ v = b v := by
  obtain ⟨ρ, hρ0, hρ1, hdeg, hρ⟩ := streaming_contraction m f
  exact existsUnique_grounded edgeSrc edgeTgt (edgeWeight m f) m.sender
    (fun z => (edgeWeight_pos m f z).le) hρ0 hρ1 hdeg hρ b

/-- The solution of the grounded system of the host graph with right-hand side `b`, the shift of
the sender fixed at zero. -/
noncomputable def groundedSolve (m : Told H R) (f : Member m) (b : H → ℝ) : H → ℝ :=
  Classical.choose (groundedSolve_existsUnique m f b).exists

/-- `groundedSolve` solves the grounded system. -/
theorem groundedSolve_spec (m : Told H R) (f : Member m) (b : H → ℝ) :
    groundedSolve m f b m.sender = 0 ∧ ∀ v, v ≠ m.sender →
      lapApply edgeSrc edgeTgt (edgeWeight m f) (groundedSolve m f b) v = b v :=
  Classical.choose_spec (groundedSolve_existsUnique m f b).exists

/-- Any solution of the grounded system is `groundedSolve`. -/
theorem groundedSolve_eq_of {m : Told H R} {f : Member m} {b θ : H → ℝ} (h0 : θ m.sender = 0)
    (hθ : ∀ v, v ≠ m.sender → lapApply edgeSrc edgeTgt (edgeWeight m f) θ v = b v) :
    θ = groundedSolve m f b :=
  (groundedSolve_existsUnique m f b).unique ⟨h0, hθ⟩ (groundedSolve_spec m f b)

/-- The grounded solve as a linear map. -/
noncomputable def groundedSolveLin (m : Told H R) (f : Member m) : (H → ℝ) →ₗ[ℝ] (H → ℝ) where
  toFun := groundedSolve m f
  map_add' b₁ b₂ := by
    symm
    refine groundedSolve_eq_of ?_ fun v hv => ?_
    · simp [(groundedSolve_spec m f b₁).1, (groundedSolve_spec m f b₂).1]
    · rw [lapApply_add, (groundedSolve_spec m f b₁).2 v hv, (groundedSolve_spec m f b₂).2 v hv]
      rfl
  map_smul' a b := by
    symm
    refine groundedSolve_eq_of ?_ fun v hv => ?_
    · simp [(groundedSolve_spec m f b).1]
    · rw [RingHom.id_apply, lapApply_smul, (groundedSolve_spec m f b).2 v hv]
      rfl

/-- The grounded solve is continuous. -/
theorem continuous_groundedSolve (m : Told H R) (f : Member m) :
    Continuous (groundedSolve m f) :=
  (groundedSolveLin m f).continuous_of_finiteDimensional

/-- **The exact BLUE of the gauge shift** (`blueShift`): the weighted least-squares fit of the
shift differences across all edges to the measurements `edgeMeas f s`, with weights
`edgeWeight`, the sender's shift fixed at zero. `graphBlueShift` computes it by Jacobi sweeps. -/
noncomputable def blueShift (m : Told H R) (f : Member m) (s : Edge H → ℝ) : H → ℝ :=
  groundedSolve m f (lapRhs edgeSrc edgeTgt (edgeWeight m f) (edgeMeas f s))

/-- The BLUE fixes the sender's shift at zero. -/
theorem blueShift_sender (m : Told H R) (f : Member m) (s : Edge H → ℝ) :
    blueShift m f s m.sender = 0 :=
  (groundedSolve_spec m f _).1

/-- The BLUE solves the normal equations of the host graph. -/
theorem blueShift_normal (m : Told H R) (f : Member m) (s : Edge H → ℝ) {v : H}
    (hv : v ≠ m.sender) :
    lapApply edgeSrc edgeTgt (edgeWeight m f) (blueShift m f s) v
      = lapRhs edgeSrc edgeTgt (edgeWeight m f) (edgeMeas f s) v :=
  (groundedSolve_spec m f _).2 v hv

/-- The BLUE is continuous in the splits. -/
theorem continuous_blueShift (m : Told H R) (f : Member m) : Continuous (blueShift m f) := by
  refine (continuous_groundedSolve m f).comp (continuous_pi fun v => ?_)
  unfold lapRhs edgeMeas
  refine Continuous.sub (continuous_finsetSum _ fun e _ => ?_)
    (continuous_finsetSum _ fun e _ => ?_)
  · split_ifs
    · exact continuous_const.mul ((continuous_const.sub (continuous_apply e)).mul continuous_const)
    · exact continuous_const
  · split_ifs
    · exact continuous_const.mul ((continuous_const.sub (continuous_apply e)).mul continuous_const)
    · exact continuous_const

/-- **The BLUE moves with the gauge** (`blueShift_shiftEdgeSplits`): shifting the splits by the
gauge shift `δ` moves the BLUE by `-δ`. -/
theorem blueShift_shiftEdgeSplits (m : Told H R) (f : Member m) (s : Edge H → ℝ)
    (δ : NonSender m → ℝ) :
    blueShift m f (shiftEdgeSplits m f s δ) = fun h => blueShift m f s h - extendDelta m δ h := by
  symm
  refine groundedSolve_eq_of ?_ fun v hv => ?_
  · simp [blueShift_sender, extendDelta_sender]
  · have hmeas : edgeMeas f (shiftEdgeSplits m f s δ)
        = fun z => edgeMeas f s z
          - (extendDelta m δ (edgeTgt z) - extendDelta m δ (edgeSrc z)) := by
      funext z
      have hR := (f.roundTrip_pos (edgeSrc z) (edgeTgt z)).ne'
      simp only [edgeMeas, shiftEdgeSplits, edgeSrc, edgeTgt] at hR ⊢
      field_simp
      ring
    have hsub : (fun h => blueShift m f s h - extendDelta m δ h)
        = blueShift m f s + (-1 : ℝ) • fun h => extendDelta m δ h := by
      funext h; simp; ring
    rw [hsub, lapApply_add, lapApply_smul, blueShift_normal m f s hv, hmeas, lapRhs_sub,
      lapRhs_diff]
    ring

/-! ## The BLUE risk against the Bayes risk -/

/-- The single-frame risk of the BLUE at split vector `s`: the posterior mean of `shiftCost` of
the speakers' true shifts minus the BLUE's. -/
noncomputable def blueAsymRiskAt (m : Told H R) (f : Member m) (c : Weights) (s : Edge H → ℝ) :
    ℝ :=
  ∫ δ, shiftCost c (fun r => extendDelta m δ (m.host r) - blueShift m f s (m.host r))
    ∂(fiberMeasure m f s)

/-- **The expected BLUE asymmetry risk** (`blueAsymRisk`), the counterpart of `bayesAsymRisk`
for the BLUE. -/
noncomputable def blueAsymRisk (m : Told H R) (f : Member m) (c : Weights) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (blueAsymRiskAt m f c s) ∂(splitPrior m)

end Blue

/-! ## Pythagoras for the cost of a shift -/

/-- For `R > 0` the cost of a shift is `(sync + tracking) ∑ x² / R - sync (∑ x)² / R²`. -/
theorem shiftCost_eq_sums (c : Weights) (hR : 0 < R) (x : Fin R → ℝ) :
    shiftCost c x = ((c.sync : ℝ) + c.tracking) * (∑ r, x r ^ 2) / R
      - (c.sync : ℝ) * (∑ r, x r) ^ 2 / R ^ 2 := by
  have h := modal_sq_split hR x
  have hvar : varFin x = (∑ r, x r ^ 2) / R - meanFin x ^ 2 := by linarith
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  unfold shiftCost
  rw [hvar]
  unfold meanFin
  field_simp
  ring

/-- **Pythagoras for the cost of a shift.** Adding a constant `a` to the shifts `η` adds
`shiftCost c a` and a term linear in `η`. -/
theorem shiftCost_add (c : Weights) (hR : 0 < R) (η a : Fin R → ℝ) :
    shiftCost c (fun r => η r + a r) = shiftCost c η + shiftCost c a
      + ∑ r, η r * (2 * ((c.sync : ℝ) + c.tracking) * a r / R
        - 2 * (c.sync : ℝ) * (∑ r', a r') / R ^ 2) := by
  rw [shiftCost_eq_sums c hR, shiftCost_eq_sums c hR, shiftCost_eq_sums c hR]
  have h1 : ∑ r, (η r + a r) ^ 2 = ∑ r, η r ^ 2 + ∑ r, a r ^ 2 + 2 * ∑ r, η r * a r := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have h2 : ∑ r, (η r + a r) = ∑ r, η r + ∑ r, a r := Finset.sum_add_distrib
  have h3 : ∑ r, η r * (2 * ((c.sync : ℝ) + c.tracking) * a r / R
        - 2 * (c.sync : ℝ) * (∑ r', a r') / R ^ 2)
      = 2 * ((c.sync : ℝ) + c.tracking) * (∑ r, η r * a r) / R
        - 2 * (c.sync : ℝ) * (∑ r, η r) * (∑ r', a r') / R ^ 2 := by
    have hpt : ∀ r, η r * (2 * ((c.sync : ℝ) + c.tracking) * a r / R
        - 2 * (c.sync : ℝ) * (∑ r', a r') / R ^ 2)
        = (2 * ((c.sync : ℝ) + c.tracking) / R) * (η r * a r)
          - (2 * (c.sync : ℝ) * (∑ r', a r') / R ^ 2) * η r := fun r => by ring
    rw [Finset.sum_congr rfl fun r _ => hpt r, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  rw [h1, h2, h3]
  ring

/-- The cost of a shift does not change when the shift is reversed. -/
theorem shiftCost_neg (c : Weights) (hR : 0 < R) (x : Fin R → ℝ) :
    shiftCost c (fun r => -x r) = shiftCost c x := by
  rw [shiftCost_eq_sums c hR, shiftCost_eq_sums c hR, Finset.sum_neg_distrib]
  simp only [neg_sq]

/-- The cost of a shift is continuous. -/
theorem continuous_shiftCost (c : Weights) : Continuous (shiftCost (R := R) c) := by
  unfold shiftCost varFin meanFin
  fun_prop

/-- **Pythagoras in the mean.** If the shifts `η` have mean zero and finite second moments, adding a
constant `a` adds exactly `shiftCost c a` to the mean cost. -/
theorem integral_shiftCost_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : Weights) (hR : 0 < R) {η : Ω → Fin R → ℝ}
    (hint : ∀ r, Integrable (fun ω => η ω r) μ) (hmean : ∀ r, ∫ ω, η ω r ∂μ = 0)
    (hcost : Integrable (fun ω => shiftCost c (η ω)) μ) (a : Fin R → ℝ) :
    ∫ ω, shiftCost c (fun r => η ω r + a r) ∂μ = ∫ ω, shiftCost c (η ω) ∂μ + shiftCost c a := by
  simp_rw [shiftCost_add c hR]
  have hcross : Integrable (fun ω => ∑ r, η ω r * (2 * ((c.sync : ℝ) + c.tracking) * a r / R
      - 2 * (c.sync : ℝ) * (∑ r', a r') / R ^ 2)) μ :=
    integrable_finsetSum _ fun r _ => (hint r).mul_const _
  have h1 : Integrable (fun ω => shiftCost c (η ω) + shiftCost c a) μ :=
    hcost.add (integrable_const _)
  rw [integral_add h1 hcross, integral_add hcost (integrable_const _), integral_const,
    probReal_univ, one_smul,
    integral_finsetSum _ fun r _ => (hint r).mul_const _]
  simp [integral_mul_const, hmean]

section BlueRisk

variable [Fintype H] [DecidableEq H]

/-- Products of centred gauge shifts are integrable against the posterior. -/
theorem integrable_extendDelta_sub_mul {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (h₁ h₂ : H) (b₁ b₂ : ℝ) :
    Integrable (fun δ => (extendDelta m δ h₁ - b₁) * (extendDelta m δ h₂ - b₂))
      (fiberMeasure m f s) := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  have e : (fun δ => (extendDelta m δ h₁ - b₁) * (extendDelta m δ h₂ - b₂))
      = fun δ => extendDelta m δ h₁ * extendDelta m δ h₂ - b₂ * extendDelta m δ h₁
        - b₁ * extendDelta m δ h₂ + b₁ * b₂ := by
    funext δ; ring
  rw [e]
  exact (((integrable_extendDelta_sq_fiber hs hpos hfin h₁ h₂).sub
    ((integrable_extendDelta_fiber hs hpos hfin h₁).const_mul b₂)).sub
    ((integrable_extendDelta_fiber hs hpos hfin h₂).const_mul b₁)).add (integrable_const _)

/-- The cost of the speakers' centred gauge shifts is integrable against the posterior. -/
theorem integrable_shiftCost_extendDelta_sub {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (c : Weights) (hR : 0 < R) (b : H → ℝ) :
    Integrable (fun δ => shiftCost c (fun r => extendDelta m δ (m.host r) - b (m.host r)))
      (fiberMeasure m f s) := by
  simp_rw [shiftCost_eq_sums c hR]
  have hsq : Integrable (fun δ => ∑ r, (extendDelta m δ (m.host r) - b (m.host r)) ^ 2)
      (fiberMeasure m f s) := integrable_finsetSum _ fun r _ => by
    simp_rw [sq]
    exact integrable_extendDelta_sub_mul hs hpos hfin _ _ _ _
  have hS : Integrable (fun δ => (∑ r, (extendDelta m δ (m.host r) - b (m.host r))) ^ 2)
      (fiberMeasure m f s) := by
    simp_rw [sq, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ =>
      integrable_extendDelta_sub_mul hs hpos hfin _ _ _ _
  exact ((hsq.const_mul _).div_const _).sub ((hS.const_mul _).div_const _)

/-- **The posterior mean beats the BLUE at every split vector**
(`bayesAsymRiskAt_le_blueAsymRiskAt`): the Bayes risk at `s` plus `shiftCost` of the gap between
the posterior mean and the BLUE is the BLUE's risk at `s`. -/
theorem bayesAsymRiskAt_le_blueAsymRiskAt {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (c : Weights) (hR : 0 < R) :
    bayesAsymRiskAt m f c s ≤ blueAsymRiskAt m f c s := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  have hint : ∀ r, Integrable
      (fun δ => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)) (fiberMeasure m f s) :=
    fun r => (integrable_extendDelta_fiber hs hpos hfin (m.host r)).sub (integrable_const _)
  have hmean : ∀ r, ∫ δ, (extendDelta m δ (m.host r) - bayesShift m f s (m.host r))
      ∂(fiberMeasure m f s) = 0 := fun r => by
    rw [integral_sub (integrable_extendDelta_fiber hs hpos hfin (m.host r)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact sub_self _
  have key := integral_shiftCost_add_const (μ := fiberMeasure m f s) c hR
    (η := fun δ r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)) hint hmean
    (integrable_shiftCost_extendDelta_sub hs hpos hfin c hR (bayesShift m f s))
    (fun r => bayesShift m f s (m.host r) - blueShift m f s (m.host r))
  have heq : (fun δ => shiftCost c (fun r => (extendDelta m δ (m.host r)
        - bayesShift m f s (m.host r)) + (bayesShift m f s (m.host r)
        - blueShift m f s (m.host r))))
      = fun δ => shiftCost c
          (fun r => extendDelta m δ (m.host r) - blueShift m f s (m.host r)) := by
    funext δ
    congr 1
    funext r
    ring
  unfold blueAsymRiskAt bayesAsymRiskAt
  rw [← heq, key]
  have := shiftCost_nonneg c (fun r => bayesShift m f s (m.host r) - blueShift m f s (m.host r))
  linarith

/-- **The Bayes risk is at most the BLUE risk** (`bayesAsymRisk_le_blueAsymRisk`). -/
theorem bayesAsymRisk_le_blueAsymRisk (m : Told H R) (f : Member m) (c : Weights)
    (hR : 0 < R) : bayesAsymRisk m f c ≤ blueAsymRisk m f c := by
  unfold bayesAsymRisk blueAsymRisk
  refine lintegral_mono_ae ?_
  filter_upwards [ae_fiberZ_pos_lt_top m f] with s hs
  exact ENNReal.ofReal_le_ofReal
    (bayesAsymRiskAt_le_blueAsymRiskAt hs.1 hs.2.1 hs.2.2 c hR)

/-- **The BLUE risk is the prior risk of the BLUE** (`blueAsymRisk_eq`): the expected cost of the
gap between the speakers' true shifts and the BLUE equals the prior mean of the cost of the BLUE
itself. -/
theorem blueAsymRisk_eq (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R) :
    blueAsymRisk m f c
      = ∫⁻ s, ENNReal.ofReal (shiftCost c (fun r => blueShift m f s (m.host r)))
          ∂(splitPrior m) := by
  set g : (Edge H → ℝ) → ℝ := fun s => shiftCost c (fun r => blueShift m f s (m.host r))
    with hg_def
  have hgm : Measurable g :=
    ((continuous_shiftCost c).comp (continuous_pi fun r =>
      (continuous_apply (m.host r)).comp (continuous_blueShift m f))).measurable
  have hpt : ∀ s δ, shiftCost c (fun r => extendDelta m δ (m.host r) - blueShift m f s (m.host r))
      = g (shiftEdgeSplits m f s δ) := by
    intro s δ
    simp only [hg_def, blueShift_shiftEdgeSplits]
    rw [← shiftCost_neg c hR]
    congr 1
    funext r
    ring
  have hae : ∀ᵐ s ∂(splitPrior m), ENNReal.ofReal (blueAsymRiskAt m f c s)
      = ∫⁻ δ, ENNReal.ofReal (g (shiftEdgeSplits m f s δ)) ∂(fiberMeasure m f s) := by
    filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, hpos, hfin⟩
    have hint := integrable_shiftCost_extendDelta_sub hs hpos hfin c hR (blueShift m f s)
    unfold blueAsymRiskAt
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun δ => shiftCost_nonneg c _)]
    exact lintegral_congr fun δ => by rw [hpt]
  unfold blueAsymRisk
  rw [lintegral_congr_ae hae]
  exact lintegral_fiber_shiftEdgeSplits m f (ENNReal.measurable_ofReal.comp hgm)

end BlueRisk

/-! ## The exact BLUE risk -/

section BlueVariance

variable [Fintype H] [DecidableEq H]

/-- The BLUE variance of a linear functional `γ` of the host shifts: `∑ v, γ v * ψ v` for the
grounded solution `ψ` of `L ψ = γ`. -/
noncomputable def blueVar (m : Told H R) (f : Member m) (γ : H → ℝ) : ℝ :=
  ∑ v, γ v * groundedSolve m f γ v

omit [Fintype H] [DecidableEq H] in
/-- The edge laws of the split prior are probability measures. -/
theorem isProbabilityMeasure_edgeLaw (m : Told H R) (z : Edge H) :
    IsProbabilityMeasure (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
  isProbabilityMeasureBeta (m.edgeShape_pos z) (m.edgeShape_pos z)

/-- Under the split prior, the split of edge `z` has the Beta law of its shape. -/
theorem integral_splitPrior_eval (m : Told H R) (z : Edge H) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ s, φ (s z) ∂(splitPrior m) = ∫ x, φ x ∂(betaMeasure (m.edgeShape z) (m.edgeShape z)) := by
  have hmp := @measurePreserving_eval (Edge H) (fun _ => ℝ) _ _
    (fun z => betaMeasure (m.edgeShape z) (m.edgeShape z)) (isProbabilityMeasure_edgeLaw m) z
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hφ.aestronglyMeasurable]
  rfl

/-- Under the split prior, every split lies in `(0, 1)`. -/
theorem ae_splitPrior_mem_Ioo (m : Told H R) (f : Member m) :
    ∀ᵐ s ∂(splitPrior m), ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_fiberZ_pos_lt_top m f] with s hs
  exact hs.1

/-- The edge measurements have mean zero under the split prior. -/
theorem integral_edgeMeas (m : Told H R) (f : Member m) (z : Edge H) :
    ∫ s, edgeMeas f s z ∂(splitPrior m) = 0 := by
  have hk := m.edgeShape_pos z
  have _ := isProbabilityMeasure_edgeLaw m z
  have hm : Measurable fun x : ℝ => (1 / 2 - x) * f.roundTrip (edgeSrc z) (edgeTgt z) := by
    fun_prop
  have h := integral_splitPrior_eval m z hm
  have hint : Integrable (fun x : ℝ => x) (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    integrable_betaMeasure_of_bound hk hk measurable_id (C := 1) fun x hx => by
      rw [abs_of_pos hx.1]; exact hx.2.le
  simp only [edgeMeas]
  rw [h, integral_mul_const, integral_sub (integrable_const (1 / 2 : ℝ)) hint,
    integral_const, probReal_univ, one_smul, integral_id_betaMeasure hk]
  ring

/-- The edge measurements have finite second moments under the split prior. -/
theorem memLp_edgeMeas (m : Told H R) (f : Member m) (z : Edge H) :
    MemLp (fun s => edgeMeas f s z) 2 (splitPrior m) := by
  have hmeas : Measurable fun s : Edge H → ℝ => edgeMeas f s z :=
    (measurable_const.sub (measurable_pi_apply z)).mul measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable (f.roundTrip (edgeSrc z) (edgeTgt z)) ?_
  filter_upwards [ae_splitPrior_mem_Ioo m f] with s hs
  have hz := hs z
  have hR := f.roundTrip_pos (edgeSrc z) (edgeTgt z)
  rw [Real.norm_eq_abs, edgeMeas, abs_mul, abs_of_pos hR]
  have : |1 / 2 - s z| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  nlinarith [abs_nonneg (1 / 2 - s z)]

/-- **The edge measurements have variance `1 / edgeWeight`** under the split prior: the variance
`R² / (4 (2 k + 1))` of `(1/2 - σ) R` for a Beta`(k, k)` split `σ`. -/
theorem variance_edgeMeas (m : Told H R) (f : Member m) (z : Edge H) :
    variance (fun s => edgeMeas f s z) (splitPrior m) = 1 / edgeWeight m f z := by
  have hk := m.edgeShape_pos z
  have _ := isProbabilityMeasure_edgeLaw m z
  have hR := f.roundTrip_pos (edgeSrc z) (edgeTgt z)
  rw [variance_eq_sub (memLp_edgeMeas m f z), integral_edgeMeas m f z]
  have hm : Measurable fun x : ℝ => ((1 / 2 - x) * f.roundTrip (edgeSrc z) (edgeTgt z)) ^ 2 := by
    fun_prop
  have h := integral_splitPrior_eval m z hm
  simp only [Pi.pow_apply, edgeMeas]
  rw [h]
  have hpt : ∀ x : ℝ, ((1 / 2 - x) * f.roundTrip (edgeSrc z) (edgeTgt z)) ^ 2
      = f.roundTrip (edgeSrc z) (edgeTgt z) ^ 2 * (x - 1 / 2) ^ 2 := fun x => by ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_half_sq_betaMeasure hk, edgeWeight, splitWeight]
  field_simp
  ring

/-- The edge measurements are independent under the split prior. -/
theorem iIndepFun_edgeMeas (m : Told H R) (f : Member m) :
    iIndepFun (fun z s => edgeMeas f s z) (splitPrior m) :=
  @iIndepFun_pi (Edge H) _ (fun _ => ℝ) _ (fun z => betaMeasure (m.edgeShape z) (m.edgeShape z))
    (isProbabilityMeasure_edgeLaw m) (fun _ => ℝ) _
    (fun z x => (1 / 2 - x) * f.roundTrip (edgeSrc z) (edgeTgt z))
    (fun _ => by fun_prop)

/-- **The BLUE of every linear functional has variance `blueVar`**
(`integral_sq_functional_blueShift`): under the split prior, the mean square of
`∑ v, γ v * blueShift v` is `∑ v, γ v * ψ v` for the grounded solution `ψ` of `L ψ = γ`. -/
theorem integral_sq_functional_blueShift (m : Told H R) (f : Member m) (γ : H → ℝ) :
    ∫ s, (∑ v, γ v * blueShift m f s v) ^ 2 ∂(splitPrior m) = blueVar m f γ := by
  set ψ := groundedSolve m f γ with hψ_def
  have hψ := groundedSolve_spec m f γ
  set a := blueCoeff edgeSrc edgeTgt (edgeWeight m f) ψ with ha_def
  have hpt : ∀ s, ∑ v, γ v * blueShift m f s v
      = ∑ z, a z * ((fun _ => (0 : ℝ)) z + edgeMeas f s z) := by
    intro s
    simp only [zero_add, ha_def]
    exact graphBlue_estimate_eq edgeSrc edgeTgt (edgeWeight m f) m.sender hψ.1 hψ.2
      (edgeMeas f s) (blueShift_sender m f s) fun v hv => blueShift_normal m f s hv
  simp_rw [hpt]
  have hY : MemLp (fun s => ∑ z, a z * ((fun _ => (0 : ℝ)) z + edgeMeas f s z)) 2
      (splitPrior m) := by
    simp only [zero_add]
    exact memLp_finsetSum _ fun z _ => (memLp_edgeMeas m f z).const_mul (a z)
  have hvar := variance_linEst_eq (edgeWeight m f) (P := splitPrior m) (memLp_edgeMeas m f)
    (fun z z' hzz' => (iIndepFun_edgeMeas m f).indepFun hzz') (variance_edgeMeas m f)
    (fun _ => 0) a
  have hmean : ∫ s, ∑ z, a z * ((fun _ => (0 : ℝ)) z + edgeMeas f s z) ∂(splitPrior m) = 0 := by
    simp only [zero_add]
    rw [integral_finsetSum _ fun z _ => ((memLp_edgeMeas m f z).integrable one_le_two).const_mul
      (a z)]
    simp [integral_const_mul, integral_edgeMeas]
  have hsub := variance_eq_sub hY
  rw [hmean] at hsub
  simp only [Pi.pow_apply] at hsub
  rw [hvar, linVariance_blueCoeff edgeSrc edgeTgt (edgeWeight m f) m.sender
    (edgeWeight_pos m f) hψ.1 hψ.2] at hsub
  rw [blueVar, ← hψ_def]
  linarith

/-- The indicator of the host of speaker `r`, as a functional of the host shifts. -/
noncomputable def hostIndicator (m : Told H R) (r : Fin R) (v : H) : ℝ :=
  if v = m.host r then 1 else 0

/-- **The exact BLUE risk** (`blueAsymRisk_eq_blueVar`). The expected asymmetry cost of the BLUE
is `(sync + tracking) / R` times the sum over the speakers of the BLUE variances of their hosts'
shifts, minus `sync / R²` times the BLUE variance of the sum of the speakers' shifts. -/
theorem blueAsymRisk_eq_blueVar (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R) :
    blueAsymRisk m f c = ENNReal.ofReal
      (((c.sync : ℝ) + c.tracking) * (∑ r, blueVar m f (hostIndicator m r)) / R
        - (c.sync : ℝ) * blueVar m f (fun v => ∑ r, hostIndicator m r v) / R ^ 2) := by
  rw [blueAsymRisk_eq m f c hR]
  have hhost : ∀ s r,
      blueShift m f s (m.host r) = ∑ v, hostIndicator m r v * blueShift m f s v := by
    intro s r
    simp [hostIndicator]
  have hsum : ∀ s, ∑ r, blueShift m f s (m.host r)
      = ∑ v, (∑ r, hostIndicator m r v) * blueShift m f s v := by
    intro s
    simp_rw [hhost, Finset.sum_mul]
    exact Finset.sum_comm
  have hsq : ∀ γ : H → ℝ, Integrable (fun s => (∑ v, γ v * blueShift m f s v) ^ 2)
      (splitPrior m) := by
    intro γ
    have hψ := groundedSolve_spec m f γ
    have hpt : (fun s => ∑ v, γ v * blueShift m f s v) = fun s => ∑ z,
        blueCoeff edgeSrc edgeTgt (edgeWeight m f) (groundedSolve m f γ) z * edgeMeas f s z := by
      funext s
      exact graphBlue_estimate_eq edgeSrc edgeTgt (edgeWeight m f) m.sender hψ.1 hψ.2
        (edgeMeas f s) (blueShift_sender m f s) fun v hv => blueShift_normal m f s hv
    have hL : MemLp (fun s => ∑ v, γ v * blueShift m f s v) 2 (splitPrior m) := by
      rw [hpt]
      exact memLp_finsetSum _ fun z _ => (memLp_edgeMeas m f z).const_mul _
    exact hL.integrable_sq
  have hcost : ∀ s, shiftCost c (fun r => blueShift m f s (m.host r))
      = ((c.sync : ℝ) + c.tracking) * (∑ r, (∑ v, hostIndicator m r v * blueShift m f s v) ^ 2)
          / R
        - (c.sync : ℝ) * (∑ v, (∑ r, hostIndicator m r v) * blueShift m f s v) ^ 2 / R ^ 2 := by
    intro s
    rw [shiftCost_eq_sums c hR, hsum]
    simp_rw [hhost]
  simp_rw [hcost]
  have hint : Integrable (fun s => ((c.sync : ℝ) + c.tracking)
        * (∑ r, (∑ v, hostIndicator m r v * blueShift m f s v) ^ 2) / R
        - (c.sync : ℝ) * (∑ v, (∑ r, hostIndicator m r v) * blueShift m f s v) ^ 2 / R ^ 2)
      (splitPrior m) :=
    (((integrable_finsetSum _ fun r _ => hsq (hostIndicator m r)).const_mul _).div_const _).sub
      (((hsq _).const_mul _).div_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun s => by
    dsimp only [Pi.zero_apply]; rw [← hcost]; exact shiftCost_nonneg c _)]
  congr 1
  rw [integral_sub (((integrable_finsetSum _ fun r _ => hsq (hostIndicator m r)).const_mul
      _).div_const _) (((hsq _).const_mul _).div_const _),
    integral_div, integral_div, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun r _ => hsq (hostIndicator m r)]
  simp_rw [integral_sq_functional_blueShift]

end BlueVariance

/-! ## The computable estimator converges to the exact BLUE -/

section Jacobi

variable [Fintype H] [DecidableEq H]

/-- **The computable Jacobi sweeps converge geometrically to the exact BLUE**
(`graphBlueShift_dist_blueShift_le`). There is a rate `ρ < 1`, fixed by the member, such that after
`n` sweeps from zero the largest error over the hosts is at most `‖J 0‖ ρⁿ / (1 - ρ)`, where `J 0`
is the first sweep. -/
theorem graphBlueShift_dist_blueShift_le (m : Told H R) (f : Member m) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (s : Edge H → ℝ) (n : ℕ),
      dist (graphBlueShift edgeSrc edgeTgt (edgeWeight m f) (edgeMeas f s) m.sender n)
          (blueShift m f s)
        ≤ dist (0 : H → ℝ) (jacobiStep edgeSrc edgeTgt (edgeWeight m f) m.sender
            (lapRhs edgeSrc edgeTgt (edgeWeight m f) (edgeMeas f s)) 0) * ρ ^ n / (1 - ρ) := by
  obtain ⟨ρ, hρ0, hρ1, hdeg, hρ⟩ := streaming_contraction m f
  exact ⟨ρ, hρ0, hρ1, fun s n => graphBlueShift_dist_le edgeSrc edgeTgt (edgeWeight m f)
    m.sender (fun z => (edgeWeight_pos m f z).le) hρ0 hρ1 hdeg hρ (edgeMeas f s)
    (blueShift_sender m f s) (fun v hv => blueShift_normal m f s hv) n⟩

end Jacobi

/-! ## Fisher information of the symmetric Beta law -/

/-- The score of the symmetric Beta`(k, k)` law in its location: the derivative of the log of its
density, `(k - 1) (1 / x - 1 / (1 - x))`. -/
noncomputable def betaScore (k x : ℝ) : ℝ := (k - 1) * (1 / x - 1 / (1 - x))

/-- The Fisher information `4 (k - 1) (2 k - 1) / (k - 2)` of the location of the symmetric
Beta`(k, k)` law, finite for `k > 2`. -/
noncomputable def betaFisherInfo (k : ℝ) : ℝ := 4 * (k - 1) * (2 * k - 1) / (k - 2)

/-- The ratio of the Fisher information to the inverse variance of the symmetric Beta`(k, k)` law:
by how much the Cramér–Rao bound of one edge undercuts the variance of the BLUE's measurement. -/
noncomputable def betaFisherRatio (k : ℝ) : ℝ := (k - 1) * (2 * k - 1) / ((k - 2) * (2 * k + 1))

/-- The score of the symmetric Beta law changes sign under `x ↦ 1 - x`. -/
theorem betaScore_one_sub (k x : ℝ) : betaScore k (1 - x) = -betaScore k x := by
  unfold betaScore
  rw [sub_sub_cancel]
  ring

/-- **The score has mean zero** under the symmetric Beta law. -/
theorem integral_betaScore {k : ℝ} (hk : 0 < k) : ∫ x, betaScore k x ∂(betaMeasure k k) = 0 := by
  have h := integral_betaMeasure_one_sub hk (betaScore k)
  simp only [betaScore_one_sub, integral_neg] at h
  linarith

/-- The Beta density is integrable. -/
theorem integrable_betaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (betaPDFReal a b) := by
  refine ⟨(measurable_betaPDFReal a b).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h : ∀ x, ‖betaPDFReal a b x‖ₑ = betaPDF a b x := fun x => by
    rw [Real.eNorm_eq_ofReal (betaPDFReal_nonneg ha hb x)]
    rfl
  simp_rw [h]
  rw [lintegral_betaPDF_eq_one ha hb]
  exact ENNReal.one_lt_top

/-- The Beta function at `k - 2, k` against its value at `k, k`. -/
theorem beta_sub_two_div {k : ℝ} (hk : 2 < k) :
    beta (k - 2) k / beta k k = (2 * k - 1) * (2 * k - 2) / ((k - 1) * (k - 2)) := by
  unfold beta
  have h1 : Real.Gamma k = (k - 1) * Real.Gamma (k - 1) := by
    have := Real.Gamma_add_one (s := k - 1) (by linarith)
    rwa [sub_add_cancel] at this
  have h2 : Real.Gamma (k - 1) = (k - 2) * Real.Gamma (k - 2) := by
    have := Real.Gamma_add_one (s := k - 2) (by linarith)
    rwa [show k - 2 + 1 = k - 1 by ring] at this
  have h3 : Real.Gamma (k + k) = (2 * k - 1) * Real.Gamma (2 * k - 1) := by
    have := Real.Gamma_add_one (s := 2 * k - 1) (by linarith)
    rwa [show 2 * k - 1 + 1 = k + k by ring] at this
  have h4 : Real.Gamma (2 * k - 1) = (2 * k - 2) * Real.Gamma (2 * k - 2) := by
    have := Real.Gamma_add_one (s := 2 * k - 2) (by linarith)
    rwa [show 2 * k - 2 + 1 = 2 * k - 1 by ring] at this
  have hG2 : 0 < Real.Gamma (k - 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2k : 0 < Real.Gamma (2 * k - 2) := Real.Gamma_pos_of_pos (by linarith)
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hk2 : (0 : ℝ) < k - 2 := by linarith
  rw [show k - 2 + k = 2 * k - 2 by ring, h1, h2, h3, h4]
  field_simp

/-- The Beta function at `k - 1, k - 1` against its value at `k, k`. -/
theorem beta_sub_one_div {k : ℝ} (hk : 1 < k) :
    beta (k - 1) (k - 1) / beta k k = (2 * k - 1) * (2 * k - 2) / ((k - 1) * (k - 1)) := by
  unfold beta
  have h1 : Real.Gamma k = (k - 1) * Real.Gamma (k - 1) := by
    have := Real.Gamma_add_one (s := k - 1) (by linarith)
    rwa [sub_add_cancel] at this
  have h3 : Real.Gamma (k + k) = (2 * k - 1) * Real.Gamma (2 * k - 1) := by
    have := Real.Gamma_add_one (s := 2 * k - 1) (by linarith)
    rwa [show 2 * k - 1 + 1 = k + k by ring] at this
  have h4 : Real.Gamma (2 * k - 1) = (2 * k - 2) * Real.Gamma (2 * k - 2) := by
    have := Real.Gamma_add_one (s := 2 * k - 2) (by linarith)
    rwa [show 2 * k - 2 + 1 = 2 * k - 1 by ring] at this
  have hG1 : 0 < Real.Gamma (k - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2k : 0 < Real.Gamma (2 * k - 2) := Real.Gamma_pos_of_pos (by linarith)
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  rw [show k - 1 + (k - 1) = 2 * k - 2 by ring, h1, h3, h4]
  field_simp

/-- The Beta function is symmetric in its two arguments. -/
theorem beta_comm (a b : ℝ) : beta a b = beta b a := by
  unfold beta
  rw [mul_comm (Real.Gamma a), add_comm a]

/-- **Fisher information of the symmetric Beta law** (`integral_betaScore_sq`). For `k > 2` the
score has second moment `4 (k - 1) (2 k - 1) / (k - 2)`. -/
theorem integral_betaScore_sq {k : ℝ} (hk : 2 < k) :
    ∫ x, betaScore k x ^ 2 ∂(betaMeasure k k) = betaFisherInfo k := by
  have hk0 : 0 < k := by linarith
  have hk2 : 0 < k - 2 := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hB := beta_pos hk0 hk0
  have hB₁ := beta_pos hk2 hk0
  have hB₂ := beta_pos hk1 hk1
  set c₁ := beta (k - 2) k / beta k k with hc₁
  set c₂ := beta (k - 1) (k - 1) / beta k k with hc₂
  have hpt : ∀ x, betaPDFReal k k x * betaScore k x ^ 2
      = (k - 1) ^ 2 * (c₁ * betaPDFReal (k - 2) k x - 2 * (c₂ * betaPDFReal (k - 1) (k - 1) x)
        + c₁ * betaPDFReal k (k - 2) x) := by
    intro x
    unfold betaPDFReal betaScore
    split_ifs with h
    · have hx0 := h.1
      have hx1 : 0 < 1 - x := by linarith [h.2]
      have e1 : x ^ (k - 1) = x ^ (k - 3) * x * x := by
        rw [← Real.rpow_add_one hx0.ne', ← Real.rpow_add_one hx0.ne']; congr 1; ring
      have e2 : (1 - x) ^ (k - 1) = (1 - x) ^ (k - 3) * (1 - x) * (1 - x) := by
        rw [← Real.rpow_add_one hx1.ne', ← Real.rpow_add_one hx1.ne']; congr 1; ring
      have e3 : x ^ (k - 1 - 1) = x ^ (k - 3) * x := by
        rw [← Real.rpow_add_one hx0.ne']; congr 1; ring
      have e4 : (1 - x) ^ (k - 1 - 1) = (1 - x) ^ (k - 3) * (1 - x) := by
        rw [← Real.rpow_add_one hx1.ne']; congr 1; ring
      have e5 : x ^ (k - 2 - 1) = x ^ (k - 3) := by congr 1; ring
      have e6 : (1 - x) ^ (k - 2 - 1) = (1 - x) ^ (k - 3) := by congr 1; ring
      rw [e1, e2, e3, e4, e5, e6, hc₁, hc₂, beta_comm k (k - 2)]
      field_simp
      ring
    · simp
  rw [integral_betaMeasure_eq hk0 hk0]
  simp_rw [hpt]
  have j₁ : Integrable fun x => c₁ * betaPDFReal (k - 2) k x :=
    (integrable_betaPDFReal hk2 hk0).const_mul _
  have j₂ : Integrable fun x => 2 * (c₂ * betaPDFReal (k - 1) (k - 1) x) :=
    ((integrable_betaPDFReal hk1 hk1).const_mul _).const_mul _
  have j₃ : Integrable fun x => c₁ * betaPDFReal k (k - 2) x :=
    (integrable_betaPDFReal hk0 hk2).const_mul _
  have j₁₂ : Integrable fun x => c₁ * betaPDFReal (k - 2) k x
      - 2 * (c₂ * betaPDFReal (k - 1) (k - 1) x) := j₁.sub j₂
  rw [integral_const_mul, integral_add j₁₂ j₃, integral_sub j₁ j₂,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_betaPDFReal hk2 hk0, integral_betaPDFReal hk1 hk1, integral_betaPDFReal hk0 hk2,
    hc₁, hc₂, beta_sub_two_div hk, beta_sub_one_div (by linarith), betaFisherInfo]
  field_simp
  ring

/-- The Fisher information times the variance `1 / (4 (2 k + 1))` is `betaFisherRatio k`. -/
theorem betaFisherInfo_mul_variance {k : ℝ} (hk : 2 < k) :
    betaFisherInfo k * (1 / (4 * (2 * k + 1))) = betaFisherRatio k := by
  have : 0 < k - 2 := by linarith
  unfold betaFisherInfo betaFisherRatio
  field_simp

/-- **The per-edge gap between the BLUE weight and the Fisher information**
(`betaFisherRatio_eq`): `betaFisherRatio k = 1 + 3 / ((k - 2) (2 k + 1))`. -/
theorem betaFisherRatio_eq {k : ℝ} (hk : 2 < k) :
    betaFisherRatio k = 1 + 3 / ((k - 2) * (2 * k + 1)) := by
  have : 0 < k - 2 := by linarith
  unfold betaFisherRatio
  field_simp
  ring

/-- The ratio tends to one as the shape grows. -/
theorem tendsto_betaFisherRatio :
    Filter.Tendsto betaFisherRatio Filter.atTop (nhds 1) := by
  have h : ∀ᶠ k : ℝ in Filter.atTop, 1 + 3 / ((k - 2) * (2 * k + 1)) = betaFisherRatio k := by
    filter_upwards [Filter.eventually_gt_atTop 2] with k hk
    exact (betaFisherRatio_eq hk).symm
  refine Filter.Tendsto.congr' h ?_
  have h0 : Filter.Tendsto (fun k : ℝ => (k - 2) * (2 * k + 1)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop 3] with k hk
    show k ≤ (k - 2) * (2 * k + 1)
    nlinarith
  have h1 := (h0.const_div_atTop 3).const_add 1
  simpa using h1

/-- At shape `10` the ratio is below `1.02`, and at shape `20` below `1.005`. -/
theorem betaFisherRatio_ten_twenty :
    betaFisherRatio 10 < 102 / 100 ∧ betaFisherRatio 20 < 1005 / 1000 := by
  unfold betaFisherRatio
  constructor <;> norm_num

/-! ## Smoothness of the symmetric Beta density -/

/-- The unnormalised symmetric Beta density `x ^ (k - 1) (1 - x) ^ (k - 1)`. -/
noncomputable def betaKernel (k x : ℝ) : ℝ := x ^ (k - 1) * (1 - x) ^ (k - 1)

/-- The derivative of `betaKernel`. -/
noncomputable def betaKernelDeriv (k x : ℝ) : ℝ :=
  (k - 1) * x ^ (k - 2) * (1 - x) ^ (k - 1) - (k - 1) * x ^ (k - 1) * (1 - x) ^ (k - 2)

/-- For `k ≥ 2` the kernel is differentiable everywhere. -/
theorem hasDerivAt_betaKernel {k : ℝ} (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (betaKernel k) (betaKernelDeriv k x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (k - 1)) ((k - 1) * x ^ (k - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (k - 1))
      (-1 * (k - 1) * (1 - x) ^ (k - 1 - 1)) x :=
    ((hasDerivAt_id' x).const_sub 1).rpow_const (Or.inr (by linarith))
  have h := h1.mul h2
  rw [show k - 1 - 1 = k - 2 by ring] at h
  unfold betaKernel betaKernelDeriv
  convert h using 1
  ring

/-- On `[0, 1]` the derivative of the kernel is at most `2 (k - 1)` in size. -/
theorem abs_betaKernelDeriv_le {k : ℝ} (hk : 2 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |betaKernelDeriv k x| ≤ 2 * (k - 1) := by
  have h0 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have h1 : 1 - x ≤ 1 := by linarith [hx.1]
  have a1 := Real.rpow_le_one hx.1 hx.2 (by linarith : (0 : ℝ) ≤ k - 2)
  have a2 := Real.rpow_le_one h0 h1 (by linarith : (0 : ℝ) ≤ k - 1)
  have a3 := Real.rpow_le_one hx.1 hx.2 (by linarith : (0 : ℝ) ≤ k - 1)
  have a4 := Real.rpow_le_one h0 h1 (by linarith : (0 : ℝ) ≤ k - 2)
  have b1 := Real.rpow_nonneg hx.1 (k - 2)
  have b2 := Real.rpow_nonneg h0 (k - 1)
  have b3 := Real.rpow_nonneg hx.1 (k - 1)
  have b4 := Real.rpow_nonneg h0 (k - 2)
  have c1 : x ^ (k - 2) * (1 - x) ^ (k - 1) ≤ 1 := by
    simpa using mul_le_mul a1 a2 b2 zero_le_one
  have c2 : x ^ (k - 1) * (1 - x) ^ (k - 2) ≤ 1 := by
    simpa using mul_le_mul a3 a4 b4 zero_le_one
  have d1 : 0 ≤ x ^ (k - 2) * (1 - x) ^ (k - 1) := mul_nonneg b1 b2
  have d2 : 0 ≤ x ^ (k - 1) * (1 - x) ^ (k - 2) := mul_nonneg b3 b4
  have hk1 : 0 ≤ k - 1 := by linarith
  unfold betaKernelDeriv
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left c1 hk1, mul_le_mul_of_nonneg_left c2 hk1,
    mul_nonneg hk1 d1, mul_nonneg hk1 d2]

/-- On `[0, 1]` the symmetric Beta density is the kernel divided by the Beta function. -/
theorem betaPDFReal_eq_kernel {k : ℝ} (hk : 1 < k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    betaPDFReal k k x = betaKernel k x / beta k k := by
  unfold betaPDFReal betaKernel
  by_cases h : 0 < x ∧ x < 1
  · rw [ite_eq_left h]
    ring
  · rw [ite_eq_right h]
    have hk0 : k - 1 ≠ 0 := by linarith
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · rw [← h0, Real.zero_rpow hk0]
      ring
    · have h1 : x = 1 := by
        by_contra hne
        exact h ⟨h0, lt_of_le_of_ne hx.2 hne⟩
      rw [h1, sub_self, Real.zero_rpow hk0]
      ring

/-- `x` clamped to `[0, 1]`. -/
noncomputable def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The clamped value lies in `[0, 1]`. -/
theorem clampUnit_mem (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Clamping moves two values apart by no more than they were. -/
theorem abs_clampUnit_sub_le (x y : ℝ) : |clampUnit x - clampUnit y| ≤ |x - y| := by
  unfold clampUnit
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  refine (abs_min_sub_min_le_max 1 x 1 y).trans ?_
  simp

/-- The symmetric Beta density does not change when its argument is clamped to `[0, 1]`. -/
theorem betaPDFReal_clampUnit (k x : ℝ) : betaPDFReal k k (clampUnit x) = betaPDFReal k k x := by
  unfold clampUnit
  by_cases h : 0 < x ∧ x < 1
  · rw [min_eq_right h.2.le, max_eq_right h.1.le]
  · have hcl : ¬(0 < max 0 (min 1 x) ∧ max 0 (min 1 x) < 1) := by
      intro hc
      apply h
      refine ⟨?_, ?_⟩
      · by_contra hx
        push Not at hx
        have : max 0 (min 1 x) = 0 := max_eq_left (le_trans (min_le_right _ _) hx)
        linarith [hc.1]
      · by_contra hx
        push Not at hx
        have : max 0 (min 1 x) = 1 := by
          rw [min_eq_left hx]; exact max_eq_right zero_le_one
        linarith [hc.2]
    unfold betaPDFReal
    rw [ite_eq_right hcl, ite_eq_right h]

/-- **The symmetric Beta density is Lipschitz** for `k ≥ 2`, with constant `2 (k - 1) / B(k, k)`. -/
theorem abs_betaPDFReal_sub_le {k : ℝ} (hk : 2 ≤ k) (x y : ℝ) :
    |betaPDFReal k k x - betaPDFReal k k y| ≤ 2 * (k - 1) / beta k k * |x - y| := by
  have hB := beta_pos (by linarith : (0 : ℝ) < k) (by linarith : (0 : ℝ) < k)
  rw [← betaPDFReal_clampUnit k x, ← betaPDFReal_clampUnit k y,
    betaPDFReal_eq_kernel (by linarith) (clampUnit_mem x),
    betaPDFReal_eq_kernel (by linarith) (clampUnit_mem y), ← sub_div, abs_div, abs_of_pos hB]
  have hmvt : |betaKernel k (clampUnit x) - betaKernel k (clampUnit y)|
      ≤ 2 * (k - 1) * |clampUnit x - clampUnit y| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := betaKernel k) (f' := betaKernelDeriv k) (s := Set.Icc (0 : ℝ) 1)
      (fun z _ => (hasDerivAt_betaKernel hk z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact abs_betaKernelDeriv_le hk hz)
      (convex_Icc 0 1) (clampUnit_mem y) (clampUnit_mem x)
    simpa [Real.norm_eq_abs] using this
  rw [div_le_iff₀ hB]
  calc |betaKernel k (clampUnit x) - betaKernel k (clampUnit y)|
      ≤ 2 * (k - 1) * |clampUnit x - clampUnit y| := hmvt
    _ ≤ 2 * (k - 1) * |x - y| :=
        mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le x y) (by linarith)
    _ = 2 * (k - 1) / beta k k * |x - y| * beta k k := by field_simp

/-- The symmetric Beta density is at most `1 / B(k, k)` for `k ≥ 1`. -/
theorem betaPDFReal_le {k : ℝ} (hk : 1 ≤ k) (x : ℝ) : betaPDFReal k k x ≤ 1 / beta k k := by
  have hB := beta_pos (by linarith : (0 : ℝ) < k) (by linarith : (0 : ℝ) < k)
  unfold betaPDFReal
  split_ifs with h
  · have a1 := Real.rpow_le_one h.1.le h.2.le (by linarith : (0 : ℝ) ≤ k - 1)
    have a2 := Real.rpow_le_one (by linarith [h.2] : (0 : ℝ) ≤ 1 - x) (by linarith [h.1])
      (by linarith : (0 : ℝ) ≤ k - 1)
    have b2 := Real.rpow_nonneg (by linarith [h.2] : (0 : ℝ) ≤ 1 - x) (k - 1)
    have hp : x ^ (k - 1) * (1 - x) ^ (k - 1) ≤ 1 := by
      simpa using mul_le_mul a1 a2 b2 zero_le_one
    have hpos : 0 < 1 / beta k k := by positivity
    calc 1 / beta k k * x ^ (k - 1) * (1 - x) ^ (k - 1)
        = 1 / beta k k * (x ^ (k - 1) * (1 - x) ^ (k - 1)) := by ring
      _ ≤ 1 / beta k k * 1 := mul_le_mul_of_nonneg_left hp hpos.le
      _ = 1 / beta k k := mul_one _
  · positivity

/-- The derivative of the symmetric Beta density: the kernel's derivative over `B(k, k)` inside
`(0, 1)` and zero outside. -/
noncomputable def betaPDFDeriv (k x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then betaKernelDeriv k x / beta k k else 0

/-- **The symmetric Beta density is differentiable everywhere** for `k > 2`. -/
theorem hasDerivAt_betaPDFReal {k : ℝ} (hk : 2 < k) (x : ℝ) :
    HasDerivAt (betaPDFReal k k) (betaPDFDeriv k x) x := by
  have hk2 : 2 ≤ k := hk.le
  have hk1 : 1 < k := by linarith
  have hK : ∀ y, HasDerivAt (fun z => betaKernel k z / beta k k)
      (betaKernelDeriv k y / beta k k) y :=
    fun y => (hasDerivAt_betaKernel hk2 y).div_const _
  have hzero₁ : betaKernelDeriv k 0 = 0 := by
    unfold betaKernelDeriv
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    ring
  have hzero₂ : betaKernelDeriv k 1 = 0 := by
    unfold betaKernelDeriv
    rw [sub_self, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    ring
  rcases lt_trichotomy x 0 with hx | hx | hx
  · -- Left of the interval the density vanishes nearby.
    have hev : betaPDFReal k k =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      unfold betaPDFReal
      rw [ite_eq_right fun h => absurd h.1 (not_lt.2 (le_of_lt hy))]
    have hd : betaPDFDeriv k x = 0 := by
      unfold betaPDFDeriv; rw [ite_eq_right fun h => absurd h.1 (not_lt.2 hx.le)]
    rw [hd]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · -- At zero both one-sided derivatives vanish.
    subst hx
    have hd : betaPDFDeriv k 0 = 0 := by
      unfold betaPDFDeriv; rw [ite_eq_right fun h => absurd h.1 (lt_irrefl 0)]
    rw [hd, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr (fun y hy => ?_) ?_
      · unfold betaPDFReal
        rw [ite_eq_right fun h => absurd h.1 (not_lt.2 hy)]
      · unfold betaPDFReal
        rw [ite_eq_right fun h => absurd h.1 (lt_irrefl 0)]
    · have hev : betaPDFReal k k =ᶠ[nhdsWithin 0 (Set.Ici 0)]
          fun z => betaKernel k z / beta k k := by
        filter_upwards [inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) (Iio_mem_nhds one_pos)]
          with y hy
        exact betaPDFReal_eq_kernel hk1 ⟨hy.1, le_of_lt hy.2⟩
      have := (hK 0).hasDerivWithinAt (s := Set.Ici 0)
      rw [hzero₁, zero_div] at this
      exact this.congr_of_eventuallyEq hev (betaPDFReal_eq_kernel hk1 ⟨le_rfl, zero_le_one⟩)
  · rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
    · -- Inside the interval the density is the kernel nearby.
      have hev : betaPDFReal k k =ᶠ[nhds x] fun z => betaKernel k z / beta k k := by
        filter_upwards [Ioo_mem_nhds hx hx1] with y hy
        exact betaPDFReal_eq_kernel hk1 ⟨hy.1.le, hy.2.le⟩
      have hd : betaPDFDeriv k x = betaKernelDeriv k x / beta k k := by
        unfold betaPDFDeriv; rw [ite_eq_left ⟨hx, hx1⟩]
      rw [hd]
      exact (hK x).congr_of_eventuallyEq hev
    · -- At one both one-sided derivatives vanish.
      subst hx1
      have hd : betaPDFDeriv k 1 = 0 := by
        unfold betaPDFDeriv; rw [ite_eq_right fun h => absurd h.2 (lt_irrefl 1)]
      rw [hd, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have hev : betaPDFReal k k =ᶠ[nhdsWithin 1 (Set.Iic 1)]
            fun z => betaKernel k z / beta k k := by
          filter_upwards [inter_mem_nhdsWithin (Set.Iic (1 : ℝ)) (Ioi_mem_nhds zero_lt_one)]
            with y hy
          exact betaPDFReal_eq_kernel hk1 ⟨le_of_lt hy.2, hy.1⟩
        have := (hK 1).hasDerivWithinAt (s := Set.Iic 1)
        rw [hzero₂, zero_div] at this
        exact this.congr_of_eventuallyEq hev (betaPDFReal_eq_kernel hk1 ⟨zero_le_one, le_rfl⟩)
      · refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (0 : ℝ)).congr (fun y hy => ?_) ?_
        · unfold betaPDFReal
          rw [ite_eq_right fun h => absurd h.2 (not_lt.2 hy)]
        · unfold betaPDFReal
          rw [ite_eq_right fun h => absurd h.2 (lt_irrefl 1)]
    · -- Right of the interval the density vanishes nearby.
      have hev : betaPDFReal k k =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        unfold betaPDFReal
        rw [ite_eq_right fun h => absurd h.2 (not_lt.2 (le_of_lt hy))]
      have hd : betaPDFDeriv k x = 0 := by
        unfold betaPDFDeriv; rw [ite_eq_right fun h => absurd h.2 (not_lt.2 hx1.le)]
      rw [hd]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- The derivative of the symmetric Beta density is at most `2 (k - 1) / B(k, k)` in size. -/
theorem abs_betaPDFDeriv_le {k : ℝ} (hk : 2 ≤ k) (x : ℝ) :
    |betaPDFDeriv k x| ≤ 2 * (k - 1) / beta k k := by
  have hB := beta_pos (by linarith : (0 : ℝ) < k) (by linarith : (0 : ℝ) < k)
  unfold betaPDFDeriv
  split_ifs with h
  · rw [abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right (abs_betaKernelDeriv_le hk ⟨h.1.le, h.2.le⟩) hB.le
  · rw [abs_zero]; exact div_nonneg (by linarith) hB.le

/-- Inside `(0, 1)` the derivative of the density is the density times the score. -/
theorem betaPDFDeriv_eq_mul_score {k x : ℝ} (hk : 0 < k) (hx : 0 < x ∧ x < 1) :
    betaPDFDeriv k x = betaPDFReal k k x * betaScore k x := by
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hx0' : x ≠ 0 := hx.1.ne'
  have hx1' : 1 - x ≠ 0 := hx1.ne'
  have hB : beta k k ≠ 0 := (beta_pos hk hk).ne'
  have e1 : x ^ (k - 2) = x ^ (k - 1) / x := by
    rw [show k - 2 = (k - 1) - 1 by ring, Real.rpow_sub_one hx0']
  have e2 : (1 - x) ^ (k - 2) = (1 - x) ^ (k - 1) / (1 - x) := by
    rw [show k - 2 = (k - 1) - 1 by ring, Real.rpow_sub_one hx1']
  unfold betaPDFDeriv betaPDFReal betaScore betaKernelDeriv
  rw [ite_eq_left hx, ite_eq_left hx, e1, e2]
  field_simp

/-! ## The split prior along a direction -/

section Direction

variable [Fintype H] [DecidableEq H]

/-- The density of the split prior as a real number. -/
noncomputable def priorDensityReal (m : Told H R) (σ : Edge H → ℝ) : ℝ :=
  ∏ z, betaPDFReal (m.edgeShape z) (m.edgeShape z) (σ z)

/-- The derivative of the prior density along the direction `w`, at `σ`. -/
noncomputable def dirDeriv (m : Told H R) (w σ : Edge H → ℝ) : ℝ :=
  ∑ z, (∏ z' ∈ Finset.univ.erase z, betaPDFReal (m.edgeShape z') (m.edgeShape z') (σ z'))
    * (betaPDFDeriv (m.edgeShape z) (σ z) * w z)

/-- The score of the split prior along the direction `w`, at `σ`. -/
noncomputable def dirScore (m : Told H R) (w σ : Edge H → ℝ) : ℝ :=
  ∑ z, w z * betaScore (m.edgeShape z) (σ z)

/-- A bound on the size of `dirDeriv m w`, uniform in the point. -/
noncomputable def dirDerivBound (m : Told H R) (w : Edge H → ℝ) : ℝ :=
  ∑ z, (∏ z' ∈ Finset.univ.erase z, 1 / beta (m.edgeShape z') (m.edgeShape z'))
    * (2 * (m.edgeShape z - 1) / beta (m.edgeShape z) (m.edgeShape z) * |w z|)

/-- For shapes above two the prior density is differentiable along every line. -/
theorem hasDerivAt_priorDensityReal {m : Told H R} (hk : ∀ z, 2 < m.edgeShape z)
    (w σ : Edge H → ℝ) (t : ℝ) :
    HasDerivAt (fun t => priorDensityReal m (σ + t • w)) (dirDeriv m w (σ + t • w)) t := by
  have h : ∀ z ∈ (Finset.univ : Finset (Edge H)),
      HasDerivAt (fun t => betaPDFReal (m.edgeShape z) (m.edgeShape z) (σ z + t * w z))
        (betaPDFDeriv (m.edgeShape z) (σ z + t * w z) * w z) t := by
    intro z _
    have hlin : HasDerivAt (fun t : ℝ => σ z + t * w z) (w z) t := by
      simpa using ((hasDerivAt_id t).mul_const (w z)).const_add (σ z)
    exact (hasDerivAt_betaPDFReal (hk z) (σ z + t * w z)).comp t hlin
  have hp := HasDerivAt.fun_finsetProd h
  unfold priorDensityReal dirDeriv
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
  exact hp

/-- The derivative of the prior density along `w` is bounded by `dirDerivBound m w`. -/
theorem abs_dirDeriv_le {m : Told H R} (hk : ∀ z, 2 < m.edgeShape z) (w σ : Edge H → ℝ) :
    |dirDeriv m w σ| ≤ dirDerivBound m w := by
  unfold dirDeriv dirDerivBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  have hB : ∀ z' : Edge H, 0 < beta (m.edgeShape z') (m.edgeShape z') := fun z' =>
    beta_pos (m.edgeShape_pos z') (m.edgeShape_pos z')
  rw [abs_mul, abs_mul]
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right (abs_betaPDFDeriv_le (hk z).le _)
    (abs_nonneg _)) (by positivity) (Finset.prod_nonneg fun z' _ => (one_div_pos.2 (hB z')).le)
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun z' _ => abs_nonneg _) fun z' _ => by
    rw [abs_of_nonneg (betaPDFReal_nonneg (m.edgeShape_pos z') (m.edgeShape_pos z') _)]
    exact betaPDFReal_le (by linarith [hk z']) _

/-- The derivative of the prior density along `w` is the density times the score along `w`. -/
theorem dirDeriv_eq {m : Told H R} (hk : ∀ z, 2 < m.edgeShape z) (w σ : Edge H → ℝ) :
    dirDeriv m w σ = priorDensityReal m σ * dirScore m w σ := by
  by_cases hin : ∀ z, 0 < σ z ∧ σ z < 1
  · unfold dirDeriv priorDensityReal dirScore
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [betaPDFDeriv_eq_mul_score (by linarith [hk z]) (hin z),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ z)]
    ring
  · obtain ⟨z₀, hz₀⟩ := not_forall.1 hin
    have hp0 : betaPDFReal (m.edgeShape z₀) (m.edgeShape z₀) (σ z₀) = 0 := by
      unfold betaPDFReal; rw [ite_eq_right hz₀]
    have hd0 : betaPDFDeriv (m.edgeShape z₀) (σ z₀) = 0 := by
      unfold betaPDFDeriv; rw [ite_eq_right hz₀]
    have hπ : priorDensityReal m σ = 0 := Finset.prod_eq_zero (Finset.mem_univ z₀) hp0
    rw [hπ, zero_mul]
    unfold dirDeriv
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z = z₀
    · subst hz
      rw [hd0, zero_mul, mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hz, Finset.mem_univ z₀⟩) hp0,
        zero_mul]

/-- The fiber weight is the real prior density of the shifted splits. -/
theorem toReal_fiberWeight (m : Told H R) (f : Member m) (s : Edge H → ℝ)
    (δ : NonSender m → ℝ) :
    (fiberWeight m f s δ).toReal = priorDensityReal m (shiftEdgeSplits m f s δ) := by
  unfold fiberWeight priorDensityReal
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [betaPDF, ENNReal.toReal_ofReal
    (betaPDFReal_nonneg (m.edgeShape_pos z) (m.edgeShape_pos z) _)]

/-- The prior density is nonnegative. -/
theorem priorDensityReal_nonneg (m : Told H R) (σ : Edge H → ℝ) : 0 ≤ priorDensityReal m σ :=
  Finset.prod_nonneg fun z _ => betaPDFReal_nonneg (m.edgeShape_pos z) (m.edgeShape_pos z) _

/-- The prior density is at most the product of the inverse Beta functions. -/
theorem priorDensityReal_le {m : Told H R} (hk : ∀ z, 1 ≤ m.edgeShape z) (σ : Edge H → ℝ) :
    priorDensityReal m σ ≤ ∏ z, 1 / beta (m.edgeShape z) (m.edgeShape z) :=
  Finset.prod_le_prod₀ (fun z _ => betaPDFReal_nonneg (m.edgeShape_pos z) (m.edgeShape_pos z) _)
    fun z _ => betaPDFReal_le (hk z) _

/-- The size of the box of shifts outside which the shifted splits leave the unit cube, for
steps of size at most one along `w`. -/
noncomputable def shiftReach (m : Told H R) (f : Member m) (s w : Edge H → ℝ) (h : NonSender m) :
    ℝ :=
  f.roundTrip m.sender h.1 * (|s (GenerativeWorld.pairOf m.sender h.1 h.2.symm)| + 1
    + |w (GenerativeWorld.pairOf m.sender h.1 h.2.symm)|)

/-- The box of shifts `|δ h| ≤ shiftReach h`. -/
noncomputable def reachBox (m : Told H R) (f : Member m) (s w : Edge H → ℝ) :
    Set (NonSender m → ℝ) :=
  Set.univ.pi fun h => Set.Icc (-shiftReach m f s w h) (shiftReach m f s w h)

omit [DecidableEq H] in
/-- The box of shifts is measurable. -/
theorem measurableSet_reachBox (m : Told H R) (f : Member m) (s w : Edge H → ℝ) :
    MeasurableSet (reachBox m f s w) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- **Outside the box the shifted prior density vanishes** for steps of size at most one along
`w`. -/
theorem priorDensityReal_eq_zero_of_notMem {m : Told H R} {f : Member m} {s w : Edge H → ℝ}
    {δ : NonSender m → ℝ} (hδ : δ ∉ reachBox m f s w) {t : ℝ} (ht : |t| ≤ 1) :
    priorDensityReal m (shiftEdgeSplits m f s δ + t • w) = 0 := by
  simp only [reachBox, Set.mem_univ_pi, Set.mem_Icc, not_forall] at hδ
  obtain ⟨h, hh⟩ := hδ
  have hδh : shiftReach m f s w h < |δ h| := by
    by_contra hle
    push Not at hle
    exact hh (abs_le.1 hle)
  obtain ⟨z, hz⟩ : ∃ z, z = GenerativeWorld.pairOf m.sender h.1 h.2.symm := ⟨_, rfl⟩
  have hR := f.roundTrip_pos m.sender h.1
  have hcoord : 1 < |(shiftEdgeSplits m f s δ + t • w) z| := by
    have hreach : shiftReach m f s w h = f.roundTrip m.sender h.1 * (|s z| + 1 + |w z|) := by
      rw [hz]; rfl
    rw [hreach] at hδh
    have hdiv : |s z| + 1 + |w z| < |δ h| / f.roundTrip m.sender h.1 := by
      rw [lt_div_iff₀ hR]; linarith
    have hval : |(shiftEdgeSplits m f s δ + t • w) z - s z - t * w z|
        = |δ h| / f.roundTrip m.sender h.1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftEdgeSplits]
      rcases GenerativeWorld.refOrientation_pairOf m.sender h.1 h.2.symm with hp | hp
      · rw [← hz] at hp
        rw [show (GenerativeWorld.refOrientation H z).1.1 = m.sender by rw [hp],
          show (GenerativeWorld.refOrientation H z).1.2 = h.1 by rw [hp],
          extendDelta_sender, extendDelta_of_ne m δ h.2]
        rw [show s z + (δ ⟨h.1, h.2⟩ - 0) / f.roundTrip m.sender h.1 + t * w z - s z - t * w z
          = δ h / f.roundTrip m.sender h.1 by ring, abs_div, abs_of_pos hR]
      · rw [← hz] at hp
        rw [show (GenerativeWorld.refOrientation H z).1.1 = h.1 by rw [hp],
          show (GenerativeWorld.refOrientation H z).1.2 = m.sender by rw [hp],
          extendDelta_sender, extendDelta_of_ne m δ h.2, f.roundTrip_symm h.1 m.sender]
        rw [show s z + (0 - δ ⟨h.1, h.2⟩) / f.roundTrip m.sender h.1 + t * w z - s z - t * w z
          = -(δ h / f.roundTrip m.sender h.1) by ring, abs_neg, abs_div, abs_of_pos hR]
    have htw : |t * w z| ≤ |w z| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ht
    have := abs_sub_abs_le_abs_sub ((shiftEdgeSplits m f s δ + t • w) z) (s z + t * w z)
    have hst := abs_add_le (s z) (t * w z)
    rw [← hval] at hdiv
    have t1 := abs_sub ((shiftEdgeSplits m f s δ + t • w) z - s z) (t * w z)
    have t2 := abs_sub ((shiftEdgeSplits m f s δ + t • w) z) (s z)
    linarith
  have hnot : ¬(0 < (shiftEdgeSplits m f s δ + t • w) z
      ∧ (shiftEdgeSplits m f s δ + t • w) z < 1) := by
    rintro ⟨h0, h1⟩
    rw [abs_of_pos h0] at hcoord
    linarith
  unfold priorDensityReal
  refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
  unfold betaPDFReal
  rw [ite_eq_right hnot]

end Direction

/-! ## The score identity on the gauge fiber -/

section Score

variable [Fintype H] [DecidableEq H]

omit [Fintype H] in
/-- Extending a scaled shift scales the extension. -/
theorem extendDelta_smul (m : Told H R) (t : ℝ) (δ : NonSender m → ℝ) (h : H) :
    extendDelta m (t • δ) h = t * extendDelta m δ h := by
  by_cases hh : h = m.sender <;> simp [extendDelta, hh]

/-- The restriction of a vector on the hosts to the hosts other than the sender. -/
def restrictNS (m : Told H R) (u : H → ℝ) : NonSender m → ℝ := fun h => u h.1

omit [Fintype H] in
/-- Extending the restriction of a vector that vanishes at the sender gives the vector back. -/
theorem extendDelta_restrictNS (m : Told H R) {u : H → ℝ} (hu : u m.sender = 0) (h : H) :
    extendDelta m (restrictNS m u) h = u h := by
  by_cases hh : h = m.sender
  · rw [hh, extendDelta_sender, hu]
  · rw [extendDelta_of_ne m _ hh]; rfl

omit [Fintype H] in
/-- Shifting by `δ + t u'` moves the splits by `t` times the move of `u'`. -/
theorem shiftEdgeSplits_add_smul (m : Told H R) (f : Member m) (s : Edge H → ℝ)
    (δ u' : NonSender m → ℝ) (t : ℝ) :
    shiftEdgeSplits m f s (δ + t • u')
      = shiftEdgeSplits m f s δ + t • shiftEdgeSplits m f 0 u' := by
  funext z
  simp only [shiftEdgeSplits, extendDelta_add, extendDelta_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, zero_add]
  ring

/-- A linear functional `γ` of the gauge shift, centred at its posterior mean. -/
noncomputable def centeredShift (m : Told H R) (f : Member m) (s : Edge H → ℝ) (γ : H → ℝ)
    (δ : NonSender m → ℝ) : ℝ :=
  ∑ v, γ v * extendDelta m δ v - ∑ v, γ v * bayesShift m f s v

/-- The reach of host `v`: zero for the sender, `shiftReach` otherwise. -/
noncomputable def reachOf (m : Told H R) (f : Member m) (s w : Edge H → ℝ) (v : H) : ℝ :=
  if hv : v = m.sender then 0 else shiftReach m f s w ⟨v, hv⟩

omit [Fintype H] in
/-- Inside the box every extended shift is within its reach. -/
theorem abs_extendDelta_le_reachOf {m : Told H R} {f : Member m} {s w : Edge H → ℝ}
    {δ : NonSender m → ℝ} (hδ : δ ∈ reachBox m f s w) (v : H) :
    |extendDelta m δ v| ≤ reachOf m f s w v := by
  unfold reachOf
  by_cases hv : v = m.sender
  · rw [dite_eq_left hv, hv, extendDelta_sender, abs_zero]
  · rw [dite_eq_right hv, extendDelta_of_ne m δ hv]
    exact abs_le.2 (hδ ⟨v, hv⟩ trivial)

/-- A bound on the centred functional over the box. -/
noncomputable def centeredBound (m : Told H R) (f : Member m) (s w : Edge H → ℝ) (γ : H → ℝ) : ℝ :=
  ∑ v, |γ v| * reachOf m f s w v + |∑ v, γ v * bayesShift m f s v|

/-- Inside the box the centred functional is within `centeredBound`. -/
theorem abs_centeredShift_le {m : Told H R} {f : Member m} {s w : Edge H → ℝ} (γ : H → ℝ)
    {δ : NonSender m → ℝ} (hδ : δ ∈ reachBox m f s w) :
    |centeredShift m f s γ δ| ≤ centeredBound m f s w γ := by
  unfold centeredShift centeredBound
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_extendDelta_le_reachOf hδ v) (abs_nonneg _)

/-- The centred functional is measurable. -/
theorem measurable_centeredShift (m : Told H R) (f : Member m) (s : Edge H → ℝ) (γ : H → ℝ) :
    Measurable (centeredShift m f s γ) := by
  unfold centeredShift
  exact (Finset.measurable_sum _ fun v _ =>
    measurable_const.mul (measurable_extendDelta m v)).sub measurable_const

/-- The real prior density is measurable. -/
theorem measurable_priorDensityReal (m : Told H R) : Measurable (priorDensityReal m) :=
  Finset.measurable_prod _ fun z _ => (measurable_betaPDFReal _ _).comp (measurable_pi_apply z)

/-- The shifted prior density is measurable in the shift. -/
theorem measurable_priorDensity_shift (m : Told H R) (f : Member m) (s w : Edge H → ℝ) (t : ℝ) :
    Measurable fun δ : NonSender m → ℝ => priorDensityReal m (shiftEdgeSplits m f s δ + t • w) :=
  (measurable_priorDensityReal m).comp
    (((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id)).add_const _)

/-- The box of shifts has finite volume. -/
theorem volume_reachBox_lt_top (m : Told H R) (f : Member m) (s w : Edge H → ℝ) :
    volume (reachBox m f s w) < ⊤ :=
  (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top

/-- A measurable function bounded on the box, times the shifted prior density, is integrable. -/
theorem integrable_mul_priorDensity_shift {m : Told H R} {f : Member m} {s w : Edge H → ℝ}
    (hk : ∀ z, 1 ≤ m.edgeShape z) {t : ℝ} (ht : |t| ≤ 1) {φ : (NonSender m → ℝ) → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ δ ∈ reachBox m f s w, |φ δ| ≤ C) :
    Integrable fun δ => φ δ * priorDensityReal m (shiftEdgeSplits m f s δ + t • w) := by
  set M := ∏ z, 1 / beta (m.edgeShape z) (m.edgeShape z)
  have hM : 0 ≤ M := Finset.prod_nonneg fun z _ =>
    (one_div_pos.2 (beta_pos (m.edgeShape_pos z) (m.edgeShape_pos z))).le
  have hbound : Integrable ((reachBox m f s w).indicator fun _ => C * M) :=
    (integrableOn_const (volume_reachBox_lt_top m f s w).ne).integrable_indicator
      (measurableSet_reachBox m f s w)
  refine hbound.mono' (hφ.mul (measurable_priorDensity_shift m f s w t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun δ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (priorDensityReal_nonneg m _)]
  by_cases hδ : δ ∈ reachBox m f s w
  · rw [Set.indicator_of_mem hδ]
    exact mul_le_mul (hC δ hδ) (priorDensityReal_le hk _) (priorDensityReal_nonneg m _)
      ((abs_nonneg _).trans (hC δ hδ))
  · rw [Set.indicator_of_notMem hδ, priorDensityReal_eq_zero_of_notMem hδ ht, mul_zero]

/-- Integrals against the posterior are Lebesgue integrals against the shifted prior density,
divided by the normaliser. -/
theorem integral_fiberMeasure_eq (m : Told H R) (f : Member m) (s : Edge H → ℝ)
    (φ : (NonSender m → ℝ) → ℝ) :
    ∫ δ, φ δ ∂(fiberMeasure m f s)
      = ((fiberZ m f s).toReal)⁻¹ * ∫ δ, priorDensityReal m (shiftEdgeSplits m f s δ) * φ δ := by
  have hfw : Measurable (fiberWeight m f s) :=
    (measurable_fiberWeight m f).comp (measurable_const.prodMk measurable_id)
  have hlt : ∀ᵐ δ ∂(volume : Measure (NonSender m → ℝ)), fiberWeight m f s δ < ⊤ :=
    Filter.Eventually.of_forall fun δ => ENNReal.prod_lt_top fun z _ => ENNReal.ofReal_lt_top
  rw [fiberMeasure, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hfw hlt,
    ENNReal.toReal_inv, smul_eq_mul]
  simp only [toReal_fiberWeight, smul_eq_mul]

/-- The normaliser of the posterior is the Lebesgue integral of the shifted prior density. -/
theorem toReal_fiberZ (m : Told H R) (f : Member m) (s : Edge H → ℝ) :
    (fiberZ m f s).toReal = ∫ δ, priorDensityReal m (shiftEdgeSplits m f s δ) := by
  have hfw : Measurable (fiberWeight m f s) :=
    (measurable_fiberWeight m f).comp (measurable_const.prodMk measurable_id)
  have hlt : ∀ᵐ δ ∂(volume : Measure (NonSender m → ℝ)), fiberWeight m f s δ < ⊤ :=
    Filter.Eventually.of_forall fun δ => ENNReal.prod_lt_top fun z _ => ENNReal.ofReal_lt_top
  rw [fiberZ, ← integral_toReal hfw.aemeasurable hlt]
  simp only [toReal_fiberWeight]

/-- The derivative of the symmetric Beta density is measurable. -/
theorem measurable_betaPDFDeriv (k : ℝ) : Measurable (betaPDFDeriv k) := by
  unfold betaPDFDeriv betaKernelDeriv
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- **The score identity on the gauge fiber** (`integral_centeredShift_mul_dirDeriv`). For a
functional `γ` and a vector `u` with `u sender = 0`, the Lebesgue integral of the centred
functional times the derivative of the shifted prior density along the move of `u` is
`-(∑ v, γ v * u v)` times the normaliser. -/
theorem integral_centeredShift_mul_dirDeriv {m : Told H R} {f : Member m}
    (hk : ∀ z, 2 < m.edgeShape z) {s : Edge H → ℝ} (hpos : 0 < fiberZ m f s)
    (hfin : fiberZ m f s < ⊤) (γ u : H → ℝ) (hu : u m.sender = 0) :
    ∫ δ, centeredShift m f s γ δ
        * dirDeriv m (shiftEdgeSplits m f 0 (restrictNS m u)) (shiftEdgeSplits m f s δ)
      = -(∑ v, γ v * u v) * (fiberZ m f s).toReal := by
  have hk1 : ∀ z, 1 ≤ m.edgeShape z := fun z => by linarith [hk z]
  set u' := restrictNS m u with hu'_def
  set w := shiftEdgeSplits m f 0 u' with hw_def
  set c := ∑ v, γ v * u v with hc_def
  set Zr := (fiberZ m f s).toReal with hZr_def
  have hZr : 0 < Zr := ENNReal.toReal_pos hpos.ne' hfin.ne
  set g := centeredShift m f s γ with hg_def
  have hgm : Measurable g := measurable_centeredShift m f s γ
  have hgb := fun δ (hδ : δ ∈ reachBox m f s w) => abs_centeredShift_le γ hδ
  -- The functional moves linearly along `u'`.
  have hgshift : ∀ (t : ℝ) (δ : NonSender m → ℝ), g (δ - t • u') = g δ - t * c := by
    intro t δ
    have hext : ∀ v, extendDelta m (δ - t • u') v = extendDelta m δ v - t * u v := by
      intro v
      rw [sub_eq_add_neg, extendDelta_add, ← neg_smul, extendDelta_smul,
        extendDelta_restrictNS m hu]
      ring
    have h1 : ∑ v, γ v * extendDelta m (δ - t • u') v
        = ∑ v, γ v * extendDelta m δ v - t * c := by
      simp_rw [hext]
      rw [hc_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [hg_def, centeredShift]
    rw [h1]
    ring
  -- Integrability of the pieces at step zero.
  have hπint : Integrable fun δ => priorDensityReal m (shiftEdgeSplits m f s δ) := by
    have h := integrable_mul_priorDensity_shift (f := f) (s := s) (w := w) hk1 (t := 0)
      (by simp) (φ := fun _ => (1 : ℝ)) measurable_const (C := 1) fun _ _ => by simp
    simpa using h
  have hextint : ∀ v, Integrable fun δ =>
      extendDelta m δ v * priorDensityReal m (shiftEdgeSplits m f s δ) := by
    intro v
    have h := integrable_mul_priorDensity_shift (f := f) (s := s) (w := w) hk1 (t := 0)
      (by simp) (measurable_extendDelta m v) fun δ hδ => abs_extendDelta_le_reachOf hδ v
    simpa using h
  have hgint : Integrable fun δ => g δ * priorDensityReal m (shiftEdgeSplits m f s δ) := by
    have h := integrable_mul_priorDensity_shift (f := f) (s := s) (w := w) hk1 (t := 0)
      (by simp) hgm hgb
    simpa using h
  -- The posterior mean of each extended shift.
  have hmean : ∀ v, ∫ δ, extendDelta m δ v * priorDensityReal m (shiftEdgeSplits m f s δ)
      = Zr * bayesShift m f s v := by
    intro v
    have h := integral_fiberMeasure_eq m f s (fun δ => extendDelta m δ v)
    have hb : bayesShift m f s v = ∫ δ, extendDelta m δ v ∂(fiberMeasure m f s) := rfl
    rw [hb, h, ← hZr_def, ← mul_assoc, mul_inv_cancel₀ hZr.ne', one_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun δ => by simp [mul_comm])
  have hg0 : ∫ δ, g δ * priorDensityReal m (shiftEdgeSplits m f s δ) = 0 := by
    have hsplit : (fun δ => g δ * priorDensityReal m (shiftEdgeSplits m f s δ))
        = fun δ => ∑ v, γ v * (extendDelta m δ v * priorDensityReal m (shiftEdgeSplits m f s δ))
          - (∑ v, γ v * bayesShift m f s v) * priorDensityReal m (shiftEdgeSplits m f s δ) := by
      funext δ
      simp only [hg_def, centeredShift, sub_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit, integral_sub (integrable_finsetSum _ fun v _ => (hextint v).const_mul (γ v))
      (hπint.const_mul _), integral_finsetSum _ fun v _ => (hextint v).const_mul (γ v),
      integral_const_mul, ← toReal_fiberZ, ← hZr_def]
    simp_rw [integral_const_mul, hmean]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun v _ => by ring
  -- Step one: the integral along the line is exactly linear in the step.
  have hA : ∀ t : ℝ, ∫ δ, g δ * priorDensityReal m (shiftEdgeSplits m f s δ + t • w)
      = -t * c * Zr := by
    intro t
    have h1 : (fun δ => g δ * priorDensityReal m (shiftEdgeSplits m f s δ + t • w))
        = fun δ => (fun δ' => g (δ' - t • u') * priorDensityReal m (shiftEdgeSplits m f s δ'))
          (δ + t • u') := by
      funext δ
      simp only [add_sub_cancel_right, shiftEdgeSplits_add_smul, hw_def]
    rw [h1, integral_add_right_eq_self
      (fun δ' => g (δ' - t • u') * priorDensityReal m (shiftEdgeSplits m f s δ')) (t • u')]
    simp_rw [hgshift t, sub_mul]
    rw [integral_sub hgint (hπint.const_mul (t * c)), integral_const_mul, hg0, ← toReal_fiberZ,
      ← hZr_def]
    ring
  -- Step two: differentiate under the integral sign at step zero.
  set C := dirDerivBound m w with hC_def
  set G := centeredBound m f s w γ with hG_def
  have hreach0 : ∀ v, 0 ≤ reachOf m f s w v := by
    intro v
    unfold reachOf shiftReach
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (f.roundTrip_pos _ _).le (by positivity)
  have hG0 : 0 ≤ G := add_nonneg (Finset.sum_nonneg fun v _ =>
    mul_nonneg (abs_nonneg _) (hreach0 v)) (abs_nonneg _)
  have hderiv : ∀ δ t, HasDerivAt
      (fun t => g δ * priorDensityReal m (shiftEdgeSplits m f s δ + t • w))
      (g δ * dirDeriv m w (shiftEdgeSplits m f s δ + t • w)) t :=
    fun δ t => (hasDerivAt_priorDensityReal hk w (shiftEdgeSplits m f s δ) t).const_mul (g δ)
  have hlip : ∀ δ, LipschitzOnWith (Real.nnabs ((reachBox m f s w).indicator (fun _ => G * C) δ))
      (fun t : ℝ => g δ * priorDensityReal m (shiftEdgeSplits m f s δ + t • w))
      (Set.Icc (-1 : ℝ) 1) := by
    intro δ
    by_cases hδ : δ ∈ reachBox m f s w
    · rw [Set.indicator_of_mem hδ]
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
        (fun t _ => (hderiv δ t).hasDerivWithinAt) fun t _ => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_nnabs, abs_mul]
      calc |g δ| * |dirDeriv m w (shiftEdgeSplits m f s δ + t • w)| ≤ G * C :=
            mul_le_mul (hgb δ hδ) (abs_dirDeriv_le hk w _) (abs_nonneg _) hG0
        _ ≤ |G * C| := le_abs_self _
    · rw [Set.indicator_of_notMem hδ]
      refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
      rw [priorDensityReal_eq_zero_of_notMem (t := t) hδ (abs_le.2 ⟨ht.1, ht.2⟩),
        priorDensityReal_eq_zero_of_notMem (t := t') hδ (abs_le.2 ⟨ht'.1, ht'.2⟩)]
      simp
  have hdirm : Measurable fun δ => g δ * dirDeriv m w (shiftEdgeSplits m f s δ) := by
    refine hgm.mul ?_
    unfold dirDeriv
    refine Finset.measurable_sum _ fun z _ => ?_
    refine (Finset.measurable_prod _ fun z' _ => ?_).mul
      (((measurable_betaPDFDeriv _).comp ?_).mul_const _)
    · exact (measurable_betaPDFReal _ _).comp ((measurable_pi_apply z').comp
        ((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id)))
    · exact (measurable_pi_apply z).comp
        ((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id))
  have hB := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume)
    (F := fun t δ => g δ * priorDensityReal m (shiftEdgeSplits m f s δ + t • w))
    (F' := fun δ => g δ * dirDeriv m w (shiftEdgeSplits m f s δ)) (x₀ := 0)
    (bound := (reachBox m f s w).indicator fun _ => G * C) (s := Set.Icc (-1) 1)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun t =>
      (hgm.mul (measurable_priorDensity_shift m f s w t)).aestronglyMeasurable)
    (by simpa using hgint) hdirm.aestronglyMeasurable (Filter.Eventually.of_forall hlip)
    ((integrableOn_const (volume_reachBox_lt_top m f s w).ne).integrable_indicator
      (measurableSet_reachBox m f s w))
    (Filter.Eventually.of_forall fun δ => by simpa using hderiv δ 0)
  -- Step three: compare the two derivatives at zero.
  have hfun : (fun t => ∫ δ, g δ * priorDensityReal m (shiftEdgeSplits m f s δ + t • w))
      = fun t => -t * c * Zr := funext hA
  have hlin : HasDerivAt (fun t : ℝ => -t * c * Zr) (-c * Zr) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const c).mul_const Zr
  rw [hfun] at hB
  exact hB.2.unique hlin

end Score

/-- `ofReal` of an integral is at most the integral of `ofReal`. -/
theorem ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : α → ℝ) : ENNReal.ofReal (∫ x, φ x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (φ x) ∂μ := by
  by_cases hφ : Integrable φ μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφ]
    calc ENNReal.ofReal ((∫⁻ a, ENNReal.ofReal (φ a) ∂μ).toReal
          - (∫⁻ a, ENNReal.ofReal (-φ a) ∂μ).toReal)
        ≤ ENNReal.ofReal ((∫⁻ a, ENNReal.ofReal (φ a) ∂μ).toReal) :=
          ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)
      _ ≤ ∫⁻ a, ENNReal.ofReal (φ a) ∂μ := ENNReal.ofReal_toReal_le
  · rw [integral_undef hφ, ENNReal.ofReal_zero]
    exact zero_le

section VanTreesFiber

variable [Fintype H] [DecidableEq H]

/-- **The score identity against the posterior.** The posterior mean of the centred functional
`γ` times the prior score along the move of `u` (with `u sender = 0`) is `-(∑ v, γ v * u v)`. -/
theorem integral_fiber_centeredShift_mul_dirScore {m : Told H R} {f : Member m}
    (hk : ∀ z, 2 < m.edgeShape z) {s : Edge H → ℝ} (hpos : 0 < fiberZ m f s)
    (hfin : fiberZ m f s < ⊤) (γ u : H → ℝ) (hu : u m.sender = 0) :
    ∫ δ, centeredShift m f s γ δ
        * dirScore m (shiftEdgeSplits m f 0 (restrictNS m u)) (shiftEdgeSplits m f s δ)
        ∂(fiberMeasure m f s)
      = -(∑ v, γ v * u v) := by
  have hZr : 0 < (fiberZ m f s).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [integral_fiberMeasure_eq]
  have h : ∀ δ, priorDensityReal m (shiftEdgeSplits m f s δ)
      * (centeredShift m f s γ δ
        * dirScore m (shiftEdgeSplits m f 0 (restrictNS m u)) (shiftEdgeSplits m f s δ))
      = centeredShift m f s γ δ
        * dirDeriv m (shiftEdgeSplits m f 0 (restrictNS m u)) (shiftEdgeSplits m f s δ) := by
    intro δ
    rw [dirDeriv_eq hk]
    ring
  simp_rw [h]
  rw [integral_centeredShift_mul_dirDeriv hk hpos hfin γ u hu]
  field_simp

/-- **The score inequality at one split vector.** For every `a > 0`, `∑ v, γ v * u v` is at most
`a / 2` times the posterior mean square of the centred functional plus `1 / (2 a)` times the
posterior mean square of the prior score along the move of `u`. -/
theorem ofReal_le_score_bound {m : Told H R} {f : Member m} (hk : ∀ z, 2 < m.edgeShape z)
    {s : Edge H → ℝ} (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤) (γ u : H → ℝ)
    (hu : u m.sender = 0) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (∑ v, γ v * u v)
      ≤ ENNReal.ofReal (a / 2)
          * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s γ δ ^ 2) ∂(fiberMeasure m f s)
        + ENNReal.ofReal (1 / (2 * a))
          * ∫⁻ δ, ENNReal.ofReal
              (dirScore m (shiftEdgeSplits m f 0 (restrictNS m u)) (shiftEdgeSplits m f s δ) ^ 2)
              ∂(fiberMeasure m f s) := by
  set w := shiftEdgeSplits m f 0 (restrictNS m u)
  have hid := integral_fiber_centeredShift_mul_dirScore hk hpos hfin γ u hu
  have hneg : ∑ v, γ v * u v = ∫ δ, -(centeredShift m f s γ δ
      * dirScore m w (shiftEdgeSplits m f s δ)) ∂(fiberMeasure m f s) := by
    rw [integral_neg, hid, neg_neg]
  rw [hneg]
  refine (ofReal_integral_le_lintegral_ofReal _).trans ?_
  have hpt : ∀ δ, ENNReal.ofReal (-(centeredShift m f s γ δ
        * dirScore m w (shiftEdgeSplits m f s δ)))
      ≤ ENNReal.ofReal (a / 2) * ENNReal.ofReal (centeredShift m f s γ δ ^ 2)
        + ENNReal.ofReal (1 / (2 * a))
          * ENNReal.ofReal (dirScore m w (shiftEdgeSplits m f s δ) ^ 2) := by
    intro δ
    set x := centeredShift m f s γ δ
    set y := dirScore m w (shiftEdgeSplits m f s δ)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ (a * x + y) ^ 2 := sq_nonneg _
    have h2 : a / 2 * x ^ 2 + 1 / (2 * a) * y ^ 2 + x * y = (a * x + y) ^ 2 / (2 * a) := by
      field_simp
      ring
    have h3 : 0 ≤ (a * x + y) ^ 2 / (2 * a) := by positivity
    linarith
  have hmeas : Measurable fun δ => ENNReal.ofReal (centeredShift m f s γ δ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_centeredShift m f s γ).pow_const 2)
  calc ∫⁻ δ, ENNReal.ofReal (-(centeredShift m f s γ δ
        * dirScore m w (shiftEdgeSplits m f s δ))) ∂(fiberMeasure m f s)
      ≤ ∫⁻ δ, (ENNReal.ofReal (a / 2) * ENNReal.ofReal (centeredShift m f s γ δ ^ 2)
          + ENNReal.ofReal (1 / (2 * a))
            * ENNReal.ofReal (dirScore m w (shiftEdgeSplits m f s δ) ^ 2))
          ∂(fiberMeasure m f s) := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_left (hmeas.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end VanTreesFiber

/-! ## The prior Fisher information along the BLUE direction -/

/-- The Beta score is measurable. -/
theorem measurable_betaScore (k : ℝ) : Measurable (betaScore k) := by
  unfold betaScore
  fun_prop

/-- The Fisher information of a Beta`(k, k)` law is positive for `k > 2`. -/
theorem betaFisherInfo_pos {k : ℝ} (hk : 2 < k) : 0 < betaFisherInfo k := by
  unfold betaFisherInfo
  have h1 : 0 < k - 1 := by linarith
  have h2 : 0 < 2 * k - 1 := by linarith
  have h3 : 0 < k - 2 := by linarith
  exact div_pos (mul_pos (mul_pos (by norm_num) h1) h2) h3

/-- For `k > 2` the square of the Beta score is integrable. -/
theorem integrable_betaScore_sq {k : ℝ} (hk : 2 < k) :
    Integrable (fun x => betaScore k x ^ 2) (betaMeasure k k) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_betaScore_sq hk]
  exact (betaFisherInfo_pos hk).ne'

section VanTreesPrior

variable [Fintype H] [DecidableEq H]

/-- Under the split prior, the score of edge `z` has a finite second moment. -/
theorem memLp_betaScore_eval {m : Told H R} (hk : ∀ z, 2 < m.edgeShape z) (z : Edge H) :
    MemLp (fun σ : Edge H → ℝ => betaScore (m.edgeShape z) (σ z)) 2 (splitPrior m) := by
  have hmp : MeasurePreserving (fun σ : Edge H → ℝ => σ z) (splitPrior m)
      (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    @measurePreserving_eval (Edge H) (fun _ => ℝ) _ _
      (fun z => betaMeasure (m.edgeShape z) (m.edgeShape z)) (isProbabilityMeasure_edgeLaw m) z
  have hint : Integrable (fun σ : Edge H → ℝ => betaScore (m.edgeShape z) (σ z) ^ 2)
      (splitPrior m) := hmp.integrable_comp_of_integrable (integrable_betaScore_sq (hk z))
  exact (memLp_two_iff_integrable_sq
    ((measurable_betaScore _).comp (measurable_pi_apply z)).aestronglyMeasurable).2 hint

/-- Under the split prior, the score along `w` has a finite second moment. -/
theorem memLp_dirScore {m : Told H R} (hk : ∀ z, 2 < m.edgeShape z) (w : Edge H → ℝ) :
    MemLp (dirScore m w) 2 (splitPrior m) := by
  have h : dirScore m w = fun σ => ∑ z, w z * betaScore (m.edgeShape z) (σ z) := by
    funext σ; rfl
  rw [h]
  exact memLp_finsetSum _ fun z _ => (memLp_betaScore_eval hk z).const_mul (w z)

/-- The score along `w` is measurable. -/
theorem measurable_dirScore (m : Told H R) (w : Edge H → ℝ) : Measurable (dirScore m w) := by
  have h : dirScore m w = fun σ => ∑ z, w z * betaScore (m.edgeShape z) (σ z) := by
    funext σ; rfl
  rw [h]
  exact Finset.measurable_sum _ fun z _ =>
    measurable_const.mul ((measurable_betaScore _).comp (measurable_pi_apply z))

/-- **The prior Fisher information along a direction** (`integral_dirScore_sq`). Under the split
prior the score of the prior density along `w` has mean square
`∑ z, w z ^ 2 * betaFisherInfo (m.edgeShape z)`: the edge scores are independent with mean zero. -/
theorem integral_dirScore_sq {m : Told H R} (hk : ∀ z, 2 < m.edgeShape z) (w : Edge H → ℝ) :
    ∫ σ, dirScore m w σ ^ 2 ∂(splitPrior m) = ∑ z, w z ^ 2 * betaFisherInfo (m.edgeShape z) := by
  have hmem := memLp_betaScore_eval hk
  have hmean : ∀ z, ∫ σ, betaScore (m.edgeShape z) (σ z) ∂(splitPrior m) = 0 := fun z => by
    rw [integral_splitPrior_eval m z (measurable_betaScore _)]
    exact integral_betaScore (by linarith [hk z])
  have hsq : ∀ z, ∫ σ, betaScore (m.edgeShape z) (σ z) ^ 2 ∂(splitPrior m)
      = betaFisherInfo (m.edgeShape z) := fun z =>
    (integral_splitPrior_eval m z (φ := fun x => betaScore (m.edgeShape z) x ^ 2)
      ((measurable_betaScore _).pow_const 2)).trans (integral_betaScore_sq (hk z))
  have hvar : ∀ z, variance (fun σ : Edge H → ℝ => betaScore (m.edgeShape z) (σ z)) (splitPrior m)
      = 1 / (betaFisherInfo (m.edgeShape z))⁻¹ := fun z => by
    rw [variance_eq_sub (hmem z), one_div, inv_inv]
    simp only [Pi.pow_apply]
    rw [hsq z, hmean z]
    ring
  have hind : iIndepFun (fun z (σ : Edge H → ℝ) => betaScore (m.edgeShape z) (σ z))
      (splitPrior m) :=
    @iIndepFun_pi (Edge H) _ (fun _ => ℝ) _ (fun z => betaMeasure (m.edgeShape z) (m.edgeShape z))
      (isProbabilityMeasure_edgeLaw m) (fun _ => ℝ) _ (fun z x => betaScore (m.edgeShape z) x)
      (fun _ => (measurable_betaScore _).aemeasurable)
  have hv := variance_linEst_eq (fun z => (betaFisherInfo (m.edgeShape z))⁻¹)
    (P := splitPrior m) hmem (fun z z' hzz' => hind.indepFun hzz') hvar (fun _ => 0) w
  have hY : MemLp (fun σ => ∑ z, w z * ((fun _ => (0 : ℝ)) z
      + betaScore (m.edgeShape z) (σ z))) 2 (splitPrior m) := by
    simp only [zero_add]
    exact memLp_finsetSum _ fun z _ => (hmem z).const_mul (w z)
  have hm0 : ∫ σ, ∑ z, w z * ((fun _ => (0 : ℝ)) z + betaScore (m.edgeShape z) (σ z))
      ∂(splitPrior m) = 0 := by
    simp only [zero_add]
    rw [integral_finsetSum _ fun z _ => ((hmem z).integrable one_le_two).const_mul (w z)]
    simp [integral_const_mul, hmean]
  have hsub := variance_eq_sub hY
  rw [hm0] at hsub
  simp only [Pi.pow_apply] at hsub
  rw [hv] at hsub
  unfold linVariance at hsub
  simp only [div_inv_eq_mul] at hsub
  have hds : ∀ σ, dirScore m w σ
      = ∑ z, w z * ((fun _ => (0 : ℝ)) z + betaScore (m.edgeShape z) (σ z)) := fun σ => by
    simp [dirScore]
  simp_rw [hds]
  linarith

/-- The BLUE variance of `γ` is the energy of the grounded solution `ψ` of `L ψ = γ`:
`∑ z, edgeWeight z * (ψ (edgeTgt z) - ψ (edgeSrc z)) ^ 2`. -/
theorem blueVar_eq_energy (m : Told H R) (f : Member m) (γ : H → ℝ) :
    blueVar m f γ = ∑ z, edgeWeight m f z
      * (groundedSolve m f γ (edgeTgt z) - groundedSolve m f γ (edgeSrc z)) ^ 2 := by
  have hψ := groundedSolve_spec m f γ
  unfold blueVar
  rw [show (∑ v, γ v * groundedSolve m f γ v) = ∑ v, groundedSolve m f γ v * γ v from
    Finset.sum_congr rfl fun v _ => mul_comm _ _]
  rw [← sum_mul_congr_of_ref m.sender hψ.1 hψ.2, sum_mul_lapApply]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- BLUE variances are nonnegative. -/
theorem blueVar_nonneg (m : Told H R) (f : Member m) (γ : H → ℝ) : 0 ≤ blueVar m f γ := by
  rw [blueVar_eq_energy]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (edgeWeight_pos m f z).le (sq_nonneg _)

omit [Fintype H] in
/-- The move of the splits that a move `u` of the host shifts with `u sender = 0` makes on edge
`z`: the difference of `u` across the edge over the edge's round-trip time. -/
theorem shiftEdgeSplits_restrictNS_apply (m : Told H R) (f : Member m) {u : H → ℝ}
    (hu : u m.sender = 0) (z : Edge H) :
    shiftEdgeSplits m f 0 (restrictNS m u) z
      = (u (edgeTgt z) - u (edgeSrc z)) / f.roundTrip (edgeSrc z) (edgeTgt z) := by
  simp only [shiftEdgeSplits, Pi.zero_apply, zero_add, extendDelta_restrictNS m hu, edgeSrc,
    edgeTgt]

/-- **The prior information of the BLUE direction** (`sum_fisher_le`). Moving the host shifts
along the grounded solution `ψ` of `L ψ = γ` has prior Fisher information at most `α` times the
BLUE variance of `γ`, when `α` bounds `betaFisherRatio` of every edge. -/
theorem sum_fisher_le (m : Told H R) (f : Member m) (hk : ∀ z, 2 < m.edgeShape z) {α : ℝ}
    (hα : ∀ z, betaFisherRatio (m.edgeShape z) ≤ α) (γ : H → ℝ) :
    ∑ z, shiftEdgeSplits m f 0 (restrictNS m (groundedSolve m f γ)) z ^ 2
        * betaFisherInfo (m.edgeShape z)
      ≤ α * blueVar m f γ := by
  have hψ0 := (groundedSolve_spec m f γ).1
  rw [blueVar_eq_energy, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [shiftEdgeSplits_restrictNS_apply m f hψ0 z]
  have h4 : 4 * (2 * m.edgeShape z + 1) ≠ 0 := by linarith [hk z]
  have hJ : betaFisherInfo (m.edgeShape z)
      = betaFisherRatio (m.edgeShape z) * (4 * (2 * m.edgeShape z + 1)) := by
    rw [← betaFisherInfo_mul_variance (hk z), mul_assoc, one_div_mul_cancel h4, mul_one]
  have heq : ((groundedSolve m f γ (edgeTgt z) - groundedSolve m f γ (edgeSrc z))
        / f.roundTrip (edgeSrc z) (edgeTgt z)) ^ 2 * betaFisherInfo (m.edgeShape z)
      = betaFisherRatio (m.edgeShape z) * (edgeWeight m f z
        * (groundedSolve m f γ (edgeTgt z) - groundedSolve m f γ (edgeSrc z)) ^ 2) := by
    rw [hJ]
    simp only [edgeWeight, splitWeight]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hα z) (mul_nonneg (edgeWeight_pos m f z).le (sq_nonneg _))

/-- In `ℝ≥0∞`: from `ofReal x ≤ ofReal (a / 2) * B + ofReal (x / 2)` with `x ≥ 0` follows
`ofReal x ≤ ofReal a * B`. -/
theorem ofReal_le_of_le_half_add {x a : ℝ} (hx : 0 ≤ x) {B : ℝ≥0∞}
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal (a / 2) * B + ENNReal.ofReal (x / 2)) :
    ENNReal.ofReal x ≤ ENNReal.ofReal a * B := by
  have h3 : ENNReal.ofReal (x / 2) + ENNReal.ofReal (x / 2)
      ≤ ENNReal.ofReal (a / 2) * B + ENNReal.ofReal (x / 2) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
    exact h
  have h4 := ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h3
  calc ENNReal.ofReal x = ENNReal.ofReal 2 * ENNReal.ofReal (x / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (a / 2) * B) := by gcongr
    _ = ENNReal.ofReal a * B := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring

/-- **The Van Trees inequality for one linear functional** (`ofReal_blueVar_le`). If `α > 0`
bounds `betaFisherRatio` of every edge, the BLUE variance of the functional `γ` of the host shifts
is at most `α` times its Bayes risk: the prior mean of the posterior mean square of `γ` applied
to the shift minus its posterior mean. -/
theorem ofReal_blueVar_le {m : Told H R} {f : Member m} (hk : ∀ z, 2 < m.edgeShape z) {α : ℝ}
    (hα0 : 0 < α) (hα : ∀ z, betaFisherRatio (m.edgeShape z) ≤ α) (γ : H → ℝ) :
    ENNReal.ofReal (blueVar m f γ)
      ≤ ENNReal.ofReal α * ∫⁻ s, ∫⁻ δ, ENNReal.ofReal (centeredShift m f s γ δ ^ 2)
          ∂(fiberMeasure m f s) ∂(splitPrior m) := by
  have hψ0 : groundedSolve m f γ m.sender = 0 := (groundedSolve_spec m f γ).1
  have hSm : Measurable fun σ => ENNReal.ofReal
      (dirScore m (shiftEdgeSplits m f 0 (restrictNS m (groundedSolve m f γ))) σ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_dirScore m _).pow_const 2)
  have hI : ∫⁻ s, ∫⁻ δ, ENNReal.ofReal
        (dirScore m (shiftEdgeSplits m f 0 (restrictNS m (groundedSolve m f γ)))
          (shiftEdgeSplits m f s δ) ^ 2) ∂(fiberMeasure m f s) ∂(splitPrior m)
      ≤ ENNReal.ofReal (α * blueVar m f γ) := by
    rw [lintegral_fiber_shiftEdgeSplits m f hSm,
      ← ofReal_integral_eq_lintegral_ofReal (memLp_dirScore hk _).integrable_sq
        (Filter.Eventually.of_forall fun σ => sq_nonneg _), integral_dirScore_sq hk]
    exact ENNReal.ofReal_le_ofReal (sum_fisher_le m f hk hα γ)
  have hpt : ∀ᵐ s ∂(splitPrior m), ENNReal.ofReal (blueVar m f γ)
      ≤ ENNReal.ofReal (α / 2) * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s γ δ ^ 2)
          ∂(fiberMeasure m f s)
        + ENNReal.ofReal (1 / (2 * α)) * ∫⁻ δ, ENNReal.ofReal
          (dirScore m (shiftEdgeSplits m f 0 (restrictNS m (groundedSolve m f γ)))
            (shiftEdgeSplits m f s δ) ^ 2) ∂(fiberMeasure m f s) := by
    filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨_hs, hpos, hfin⟩
    exact ofReal_le_score_bound hk hpos hfin γ _ hψ0 hα0
  have h1 := lintegral_mono_ae hpt
  rw [lintegral_const, measure_univ, mul_one,
    lintegral_add_right _ ((measurable_lintegral_fiber m f hSm).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have h2 : ENNReal.ofReal (1 / (2 * α)) * ∫⁻ s, ∫⁻ δ, ENNReal.ofReal
        (dirScore m (shiftEdgeSplits m f 0 (restrictNS m (groundedSolve m f γ)))
          (shiftEdgeSplits m f s δ) ^ 2) ∂(fiberMeasure m f s) ∂(splitPrior m)
      ≤ ENNReal.ofReal (blueVar m f γ / 2) := by
    have hα' : α ≠ 0 := hα0.ne'
    calc _ ≤ ENNReal.ofReal (1 / (2 * α)) * ENNReal.ofReal (α * blueVar m f γ) := by gcongr
      _ = ENNReal.ofReal (blueVar m f γ / 2) := by
        rw [← ENNReal.ofReal_mul (one_div_pos.2 (by linarith)).le]
        congr 1
        field_simp
  refine ofReal_le_of_le_half_add (blueVar_nonneg m f γ) (h1.trans ?_)
  gcongr

end VanTreesPrior

/-! ## Assembly: the BLUE is within the Van Trees factor of the Bayes risk -/

/-- The lower integral is superadditive over finite sums. -/
theorem sum_lintegral_le_lintegral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (t : Finset ι) (F : ι → α → ℝ≥0∞) :
    ∑ i ∈ t, ∫⁻ a, F i a ∂μ ≤ ∫⁻ a, ∑ i ∈ t, F i a ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    calc ∫⁻ a, F i a ∂μ + ∑ j ∈ t, ∫⁻ a, F j a ∂μ
        ≤ ∫⁻ a, F i a ∂μ + ∫⁻ a, ∑ j ∈ t, F j a ∂μ := by gcongr
      _ ≤ ∫⁻ a, (F i a + ∑ j ∈ t, F j a) ∂μ := le_lintegral_add _ _
      _ = ∫⁻ a, ∑ j ∈ insert i t, F j a ∂μ := by
          congr 1
          funext a
          rw [Finset.sum_insert hi]

/-- `betaFisherRatio` is at least one for shapes above two. -/
theorem one_le_betaFisherRatio {k : ℝ} (hk : 2 < k) : 1 ≤ betaFisherRatio k := by
  rw [betaFisherRatio_eq hk]
  have h1 : 0 < k - 2 := by linarith
  have h2 : 0 < 2 * k + 1 := by linarith
  have : 0 ≤ 3 / ((k - 2) * (2 * k + 1)) := (div_pos (by norm_num) (mul_pos h1 h2)).le
  linarith

/-- `betaFisherRatio` decreases in the shape above two. -/
theorem betaFisherRatio_anti {a b : ℝ} (ha : 2 < a) (hab : a ≤ b) :
    betaFisherRatio b ≤ betaFisherRatio a := by
  have hb : 2 < b := lt_of_lt_of_le ha hab
  rw [betaFisherRatio_eq ha, betaFisherRatio_eq hb]
  have h1 : 0 < (a - 2) * (2 * a + 1) := mul_pos (by linarith) (by linarith)
  have h2 : (a - 2) * (2 * a + 1) ≤ (b - 2) * (2 * b + 1) := by nlinarith
  have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) h1 h2
  linarith

section VanTreesAssembly

variable [Fintype H] [DecidableEq H]

/-- **The Van Trees factor of a member** (`vanTreesFactor`): `betaFisherRatio` at the least edge
shape `k_min`, which is `1 + 3 / ((k_min - 2) (2 k_min + 1))` when `k_min > 2`
(`vanTreesFactor_eq`), and `1` when the host graph has no edges. -/
noncomputable def vanTreesFactor (m : Told H R) : ℝ :=
  if h : (Finset.univ : Finset (Edge H)).Nonempty then
    betaFisherRatio ((Finset.univ : Finset (Edge H)).inf' h m.edgeShape)
  else 1

/-- The Van Trees factor in closed form. -/
theorem vanTreesFactor_eq {m : Told H R} (hne : (Finset.univ : Finset (Edge H)).Nonempty)
    (hk : ∀ z, 2 < m.edgeShape z) :
    vanTreesFactor m = 1 + 3 / (((Finset.univ : Finset (Edge H)).inf' hne m.edgeShape - 2)
      * (2 * (Finset.univ : Finset (Edge H)).inf' hne m.edgeShape + 1)) := by
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_mem_eq_inf' hne m.edgeShape
  unfold vanTreesFactor
  rw [dite_eq_left hne, hz₀, betaFisherRatio_eq (hk z₀)]

/-- The Van Trees factor bounds `betaFisherRatio` of every edge. -/
theorem betaFisherRatio_le_vanTreesFactor {m : Told H R} (hk : ∀ z, 2 < m.edgeShape z)
    (z : Edge H) : betaFisherRatio (m.edgeShape z) ≤ vanTreesFactor m := by
  have hne : (Finset.univ : Finset (Edge H)).Nonempty := ⟨z, Finset.mem_univ z⟩
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_mem_eq_inf' hne m.edgeShape
  unfold vanTreesFactor
  rw [dite_eq_left hne]
  refine betaFisherRatio_anti ?_ (Finset.inf'_le _ (Finset.mem_univ z))
  rw [hz₀]
  exact hk z₀

/-- The Van Trees factor is at least one. -/
theorem one_le_vanTreesFactor {m : Told H R} (hk : ∀ z, 2 < m.edgeShape z) :
    1 ≤ vanTreesFactor m := by
  unfold vanTreesFactor
  split_ifs with hne
  · obtain ⟨z₀, -, hz₀⟩ := Finset.exists_mem_eq_inf' hne m.edgeShape
    rw [hz₀]
    exact one_le_betaFisherRatio (hk z₀)
  · exact le_rfl

/-- The deviation of speaker `r`'s host shift from the mean over the speakers, as a functional
of the host shifts. -/
noncomputable def hostSpread (m : Told H R) (r : Fin R) (v : H) : ℝ :=
  hostIndicator m r v - (∑ r', hostIndicator m r' v) / R

/-- The functional `hostIndicator m r` reads the shift of speaker `r`'s host. -/
theorem sum_hostIndicator_mul (m : Told H R) (r : Fin R) (g : H → ℝ) :
    ∑ v, hostIndicator m r v * g v = g (m.host r) := by
  simp [hostIndicator]

/-- The functional `hostSpread m r` reads the deviation of speaker `r`'s host shift from the mean
over the speakers. -/
theorem sum_hostSpread_mul (m : Told H R) (r : Fin R) (g : H → ℝ) :
    ∑ v, hostSpread m r v * g v = g (m.host r) - (∑ r', g (m.host r')) / R := by
  have e1 : ∀ v, (∑ r', hostIndicator m r' v) / R * g v
      = (∑ r', hostIndicator m r' v * g v) / R := fun v => by
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  simp only [hostSpread, sub_mul, Finset.sum_sub_distrib, sum_hostIndicator_mul]
  congr 1
  simp_rw [e1, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [sum_hostIndicator_mul]

/-- **The cost of a shift as a sum of squares of functionals** (`shiftCost_eq_sum_sq`): the cost
of the speakers' shifts read off `g` is `sync / R` times the squares of their deviations from
their mean plus `tracking / R` times the squares of the shifts. -/
theorem shiftCost_eq_sum_sq (m : Told H R) (c : Weights) (g : H → ℝ) :
    shiftCost c (fun r => g (m.host r))
      = ∑ r, ((c.sync : ℝ) / R * (∑ v, hostSpread m r v * g v) ^ 2
        + (c.tracking : ℝ) / R * (∑ v, hostIndicator m r v * g v) ^ 2) := by
  simp only [sum_hostSpread_mul, sum_hostIndicator_mul]
  unfold shiftCost varFin meanFin
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The mean square of the BLUE of `γ` is finite. -/
theorem integrable_sq_functional_blueShift (m : Told H R) (f : Member m) (γ : H → ℝ) :
    Integrable (fun s => (∑ v, γ v * blueShift m f s v) ^ 2) (splitPrior m) := by
  have hψ := groundedSolve_spec m f γ
  have hpt : (fun s => ∑ v, γ v * blueShift m f s v) = fun s => ∑ z,
      blueCoeff edgeSrc edgeTgt (edgeWeight m f) (groundedSolve m f γ) z * edgeMeas f s z := by
    funext s
    exact graphBlue_estimate_eq edgeSrc edgeTgt (edgeWeight m f) m.sender hψ.1 hψ.2
      (edgeMeas f s) (blueShift_sender m f s) fun v hv => blueShift_normal m f s hv
  have hL : MemLp (fun s => ∑ v, γ v * blueShift m f s v) 2 (splitPrior m) := by
    rw [hpt]
    exact memLp_finsetSum _ fun z _ => (memLp_edgeMeas m f z).const_mul _
  exact hL.integrable_sq

/-- The mean square of the BLUE of `γ` as a lower integral. -/
theorem lintegral_sq_functional_blueShift (m : Told H R) (f : Member m) (γ : H → ℝ) :
    ∫⁻ s, ENNReal.ofReal ((∑ v, γ v * blueShift m f s v) ^ 2) ∂(splitPrior m)
      = ENNReal.ofReal (blueVar m f γ) := by
  rw [← integral_sq_functional_blueShift m f γ,
    ofReal_integral_eq_lintegral_ofReal (integrable_sq_functional_blueShift m f γ)
      (Filter.Eventually.of_forall fun s => sq_nonneg _)]

/-- The squared BLUE of `γ`, as an extended real, is measurable in the splits. -/
theorem measurable_ofReal_sq_functional_blueShift (m : Told H R) (f : Member m) (γ : H → ℝ) :
    Measurable fun s => ENNReal.ofReal ((∑ v, γ v * blueShift m f s v) ^ 2) :=
  ENNReal.measurable_ofReal.comp ((continuous_finsetSum _ fun v _ => continuous_const.mul
    ((continuous_apply v).comp (continuous_blueShift m f))).pow 2).measurable

/-- **The BLUE risk as a sum of BLUE variances** (`blueAsymRisk_eq_sum`): `sync / R` times the
BLUE variances of the speakers' deviations from their mean plus `tracking / R` times the BLUE
variances of their shifts. -/
theorem blueAsymRisk_eq_sum (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R) :
    blueAsymRisk m f c = ∑ r, (ENNReal.ofReal ((c.sync : ℝ) / R)
        * ENNReal.ofReal (blueVar m f (hostSpread m r))
      + ENNReal.ofReal ((c.tracking : ℝ) / R)
        * ENNReal.ofReal (blueVar m f (hostIndicator m r))) := by
  rw [blueAsymRisk_eq m f c hR]
  have hpt : ∀ s, ENNReal.ofReal (shiftCost c (fun r => blueShift m f s (m.host r)))
      = ∑ r, (ENNReal.ofReal ((c.sync : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostSpread m r v * blueShift m f s v) ^ 2)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostIndicator m r v * blueShift m f s v) ^ 2)) := by
    intro s
    rw [shiftCost_eq_sum_sq m c (blueShift m f s),
      ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hm : ∀ r ∈ (Finset.univ : Finset (Fin R)), Measurable fun s =>
      ENNReal.ofReal ((c.sync : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostSpread m r v * blueShift m f s v) ^ 2)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostIndicator m r v * blueShift m f s v) ^ 2) := fun r _ =>
    ((measurable_ofReal_sq_functional_blueShift m f _).const_mul _).add
      ((measurable_ofReal_sq_functional_blueShift m f _).const_mul _)
  rw [lintegral_congr hpt, lintegral_finsetSum _ hm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lintegral_add_left ((measurable_ofReal_sq_functional_blueShift m f _).const_mul _),
    lintegral_const_mul _ (measurable_ofReal_sq_functional_blueShift m f _),
    lintegral_const_mul _ (measurable_ofReal_sq_functional_blueShift m f _),
    lintegral_sq_functional_blueShift, lintegral_sq_functional_blueShift]

/-- Applying `γ` to the shift minus the posterior mean gives the centred functional. -/
theorem sum_mul_sub_bayesShift (m : Told H R) (f : Member m) (s : Edge H → ℝ) (γ : H → ℝ)
    (δ : NonSender m → ℝ) :
    ∑ v, γ v * (extendDelta m δ v - bayesShift m f s v) = centeredShift m f s γ δ := by
  simp only [centeredShift, mul_sub, Finset.sum_sub_distrib]

/-- **The Bayes risk at a split vector as a sum of posterior mean squares**
(`ofReal_bayesAsymRiskAt_eq`). -/
theorem ofReal_bayesAsymRiskAt_eq {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (c : Weights) (hR : 0 < R) :
    ENNReal.ofReal (bayesAsymRiskAt m f c s)
      = ∑ r, (ENNReal.ofReal ((c.sync : ℝ) / R)
          * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostSpread m r) δ ^ 2)
            ∂(fiberMeasure m f s)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostIndicator m r) δ ^ 2)
            ∂(fiberMeasure m f s)) := by
  have hint := integrable_shiftCost_extendDelta_sub hs hpos hfin c hR (bayesShift m f s)
  have hmeas : ∀ γ : H → ℝ, Measurable fun δ => ENNReal.ofReal (centeredShift m f s γ δ ^ 2) :=
    fun γ => ENNReal.measurable_ofReal.comp ((measurable_centeredShift m f s γ).pow_const 2)
  unfold bayesAsymRiskAt
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun δ => shiftCost_nonneg c _)]
  have hpt : ∀ δ, ENNReal.ofReal
      (shiftCost c (fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)))
      = ∑ r, (ENNReal.ofReal ((c.sync : ℝ) / R)
          * ENNReal.ofReal (centeredShift m f s (hostSpread m r) δ ^ 2)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ENNReal.ofReal (centeredShift m f s (hostIndicator m r) δ ^ 2)) := by
    intro δ
    have h := shiftCost_eq_sum_sq m c (fun v => extendDelta m δ v - bayesShift m f s v)
    simp only [sum_mul_sub_bayesShift] at h
    rw [h, ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hm : ∀ r ∈ (Finset.univ : Finset (Fin R)), Measurable fun δ =>
      ENNReal.ofReal ((c.sync : ℝ) / R)
          * ENNReal.ofReal (centeredShift m f s (hostSpread m r) δ ^ 2)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ENNReal.ofReal (centeredShift m f s (hostIndicator m r) δ ^ 2) := fun r _ =>
    ((hmeas _).const_mul _).add ((hmeas _).const_mul _)
  rw [lintegral_congr hpt, lintegral_finsetSum _ hm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lintegral_add_left ((hmeas _).const_mul _), lintegral_const_mul _ (hmeas _),
    lintegral_const_mul _ (hmeas _)]

/-- **The BLUE is within the Van Trees factor of the Bayes risk**
(`blueAsymRisk_le_vanTrees_mul_bayesAsymRisk`). For every member, every weights `c`, and edge
shapes above two, the expected asymmetry cost of the exact BLUE is at most `vanTreesFactor m`
times the Bayes risk. The factor is `1 + 3 / ((k_min - 2) (2 k_min + 1))` for the least edge shape
`k_min` (`vanTreesFactor_eq`), so it tends to one as the shapes grow. -/
theorem blueAsymRisk_le_vanTrees_mul_bayesAsymRisk (m : Told H R) (f : Member m) (c : Weights)
    (hR : 0 < R) (hk : ∀ z : Edge H, 2 < m.edgeShape z) :
    blueAsymRisk m f c ≤ ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c := by
  have hα0 : 0 < vanTreesFactor m := lt_of_lt_of_le one_pos (one_le_vanTreesFactor hk)
  have hB := ofReal_blueVar_le (f := f) hk hα0 (betaFisherRatio_le_vanTreesFactor hk)
  have hbayes : ∀ᵐ s ∂(splitPrior m), ENNReal.ofReal (bayesAsymRiskAt m f c s)
      = ∑ r, (ENNReal.ofReal ((c.sync : ℝ) / R)
          * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostSpread m r) δ ^ 2)
            ∂(fiberMeasure m f s)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostIndicator m r) δ ^ 2)
            ∂(fiberMeasure m f s)) := by
    filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, hpos, hfin⟩
    exact ofReal_bayesAsymRiskAt_eq hs hpos hfin c hR
  rw [blueAsymRisk_eq_sum m f c hR]
  calc ∑ r, (ENNReal.ofReal ((c.sync : ℝ) / R) * ENNReal.ofReal (blueVar m f (hostSpread m r))
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ENNReal.ofReal (blueVar m f (hostIndicator m r)))
      ≤ ∑ r, (ENNReal.ofReal ((c.sync : ℝ) / R) * (ENNReal.ofReal (vanTreesFactor m)
          * ∫⁻ s, ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostSpread m r) δ ^ 2)
            ∂(fiberMeasure m f s) ∂(splitPrior m))
        + ENNReal.ofReal ((c.tracking : ℝ) / R) * (ENNReal.ofReal (vanTreesFactor m)
          * ∫⁻ s, ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostIndicator m r) δ ^ 2)
            ∂(fiberMeasure m f s) ∂(splitPrior m))) := by
        gcongr with r
        · exact hB _
        · exact hB _
    _ = ENNReal.ofReal (vanTreesFactor m) * ∑ r,
          (∫⁻ s, ENNReal.ofReal ((c.sync : ℝ) / R)
            * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostSpread m r) δ ^ 2)
              ∂(fiberMeasure m f s) ∂(splitPrior m)
          + ∫⁻ s, ENNReal.ofReal ((c.tracking : ℝ) / R)
            * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostIndicator m r) δ ^ 2)
              ∂(fiberMeasure m f s) ∂(splitPrior m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ ENNReal.ofReal (vanTreesFactor m) * ∑ r, ∫⁻ s,
          (ENNReal.ofReal ((c.sync : ℝ) / R)
            * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostSpread m r) δ ^ 2)
              ∂(fiberMeasure m f s)
          + ENNReal.ofReal ((c.tracking : ℝ) / R)
            * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostIndicator m r) δ ^ 2)
              ∂(fiberMeasure m f s)) ∂(splitPrior m) := by
        gcongr with r
        exact le_lintegral_add _ _
    _ ≤ ENNReal.ofReal (vanTreesFactor m) * ∫⁻ s, ∑ r,
          (ENNReal.ofReal ((c.sync : ℝ) / R)
            * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostSpread m r) δ ^ 2)
              ∂(fiberMeasure m f s)
          + ENNReal.ofReal ((c.tracking : ℝ) / R)
            * ∫⁻ δ, ENNReal.ofReal (centeredShift m f s (hostIndicator m r) δ ^ 2)
              ∂(fiberMeasure m f s)) ∂(splitPrior m) := by
        gcongr
        exact sum_lintegral_le_lintegral_sum _ _
    _ = ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c := by
        unfold bayesAsymRisk
        rw [lintegral_congr_ae hbayes]

end VanTreesAssembly

/-! ## The BLUE against the star estimate -/

section Star

variable [Fintype H] [DecidableEq H]

/-- The edge between the sender and host `h`. -/
def starEdge (m : Told H R) (h : NonSender m) : Edge H :=
  GenerativeWorld.pairOf m.sender h.1 (Ne.symm h.2)

omit [Fintype H] [DecidableEq H] in
/-- Different hosts have different edges to the sender. -/
theorem starEdge_injective (m : Told H R) : Function.Injective (starEdge m) := by
  intro h h' hh
  have h1 : s(m.sender, h.1) = s(m.sender, h'.1) := congrArg Subtype.val hh
  rcases Sym2.eq_iff.mp h1 with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact Subtype.ext h2
  · exact absurd h2 h.2

omit [Fintype H] [DecidableEq H] in
/-- The ordered ends of the edge between the sender and `h` are `(sender, h)` or
`(h, sender)`. -/
theorem starEdge_ends (m : Told H R) (h : NonSender m) :
    (edgeSrc (starEdge m h) = m.sender ∧ edgeTgt (starEdge m h) = h.1)
      ∨ (edgeSrc (starEdge m h) = h.1 ∧ edgeTgt (starEdge m h) = m.sender) := by
  rcases GenerativeWorld.refOrientation_pairOf m.sender h.1 (Ne.symm h.2) with hp | hp
  · left
    exact ⟨by unfold edgeSrc starEdge; rw [hp], by unfold edgeTgt starEdge; rw [hp]⟩
  · right
    exact ⟨by unfold edgeSrc starEdge; rw [hp], by unfold edgeTgt starEdge; rw [hp]⟩

/-- The sign of the edge between the sender and `h`: `1` when the sender is its first end, `-1`
otherwise. -/
noncomputable def starSign (m : Told H R) (h : NonSender m) : ℝ :=
  if edgeSrc (starEdge m h) = m.sender then 1 else -1

omit [Fintype H] in
/-- Across the edge between the sender and `h`, `starSign` times the difference of a vector that
vanishes at the sender is its value at `h`. -/
theorem starSign_mul_diff (m : Told H R) (h : NonSender m) {θ : H → ℝ} (hθ : θ m.sender = 0) :
    starSign m h * (θ (edgeTgt (starEdge m h)) - θ (edgeSrc (starEdge m h))) = θ h.1 := by
  unfold starSign
  rcases starEdge_ends m h with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [ite_eq_left hs, hs, ht, hθ]
    ring
  · rw [ite_eq_right (by rw [hs]; exact h.2), hs, ht, hθ]
    ring

omit [Fintype H] in
/-- The sign squares to one. -/
theorem starSign_sq (m : Told H R) (h : NonSender m) : starSign m h ^ 2 = 1 := by
  unfold starSign
  split_ifs <;> norm_num

omit [Fintype H] [DecidableEq H] in
/-- The weight of the edge between the sender and `h`. -/
theorem edgeWeight_starEdge (m : Told H R) (f : Member m) (h : NonSender m) :
    edgeWeight m f (starEdge m h)
      = splitWeight (m.pairShape m.sender h.1) (f.roundTrip m.sender h.1) := by
  have hk : m.edgeShape (starEdge m h) = m.pairShape m.sender h.1 := rfl
  unfold edgeWeight
  rcases starEdge_ends m h with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht, hk]
  · rw [hs, ht, hk, f.roundTrip_symm]

/-- A sum over the hosts of a function that vanishes at the sender is its sum over the other
hosts. -/
theorem sum_nonSender_eq (m : Told H R) {F : H → ℝ} (hF : F m.sender = 0) :
    ∑ h : NonSender m, F h.1 = ∑ v, F v := by
  rw [← Finset.sum_erase Finset.univ hF]
  exact (Finset.sum_subtype _ (fun x => by simp) F).symm

/-- Pairing `γ` with an extended shift is the sum over the hosts other than the sender. -/
theorem sum_mul_extendDelta (m : Told H R) (γ : H → ℝ) (δ : NonSender m → ℝ) :
    ∑ v, γ v * extendDelta m δ v = ∑ h : NonSender m, γ h.1 * δ h := by
  rw [← sum_nonSender_eq m (F := fun v => γ v * extendDelta m δ v)
    (by simp [extendDelta_sender])]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact congrArg (fun x => γ h.1 * x) (extendDelta_of_ne m δ h.2)

/-- The coefficients of the star estimate of the functional `γ`: `γ h` times `starSign m h` on
the edge between the sender and `h`, and zero on the edges between two other hosts. -/
noncomputable def starEdgeCoeff (m : Told H R) (γ : H → ℝ) (z : Edge H) : ℝ :=
  ∑ h : NonSender m, if z = starEdge m h then γ h.1 * starSign m h else 0

/-- The star estimate is unbiased. -/
theorem starEdgeCoeff_unbiased (m : Told H R) (γ : H → ℝ) :
    LinUnbiased edgeSrc edgeTgt m.sender γ (starEdgeCoeff m γ) := by
  intro θ hθ
  have h1 : ∀ z, starEdgeCoeff m γ z * (θ (edgeTgt z) - θ (edgeSrc z))
      = ∑ h : NonSender m, if z = starEdge m h then γ h.1 * starSign m h
          * (θ (edgeTgt (starEdge m h)) - θ (edgeSrc (starEdge m h))) else 0 := by
    intro z
    unfold starEdgeCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs with hz
    · rw [hz]
    · ring
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← sum_nonSender_eq m (F := fun v => γ v * θ v) (by simp [hθ])]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_assoc, starSign_mul_diff m h hθ]

/-- The variance of the star estimate of the functional `γ`: `∑ h, γ h ^ 2 / w h` over the hosts
other than the sender, with `w h` the weight of the edge between the sender and `h`. -/
noncomputable def starVar (m : Told H R) (f : Member m) (γ : H → ℝ) : ℝ :=
  ∑ h : NonSender m, γ h.1 ^ 2 / edgeWeight m f (starEdge m h)

/-- Star variances are nonnegative. -/
theorem starVar_nonneg (m : Told H R) (f : Member m) (γ : H → ℝ) : 0 ≤ starVar m f γ :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (edgeWeight_pos m f _).le

/-- The variance of the star coefficients is `starVar`. -/
theorem linVariance_starEdgeCoeff (m : Told H R) (f : Member m) (γ : H → ℝ) :
    linVariance (edgeWeight m f) (starEdgeCoeff m γ) = starVar m f γ := by
  have hinj := starEdge_injective m
  have hval : ∀ h₀ : NonSender m, starEdgeCoeff m γ (starEdge m h₀) = γ h₀.1 * starSign m h₀ := by
    intro h₀
    unfold starEdgeCoeff
    rw [Finset.sum_eq_single h₀]
    · exact ite_eq_left rfl
    · intro h _ hne
      exact ite_eq_right fun heq => hne (hinj heq).symm
    · intro h
      exact absurd (Finset.mem_univ h₀) h
  have hpt : ∀ z, starEdgeCoeff m γ z ^ 2 / edgeWeight m f z
      = ∑ h : NonSender m, if z = starEdge m h then γ h.1 ^ 2 / edgeWeight m f (starEdge m h)
          else 0 := by
    intro z
    by_cases hz : ∃ h, z = starEdge m h
    · obtain ⟨h₀, rfl⟩ := hz
      rw [hval, Finset.sum_eq_single h₀]
      · rw [ite_eq_left rfl, mul_pow, starSign_sq, mul_one]
      · intro h _ hne
        exact ite_eq_right fun heq => hne (hinj heq).symm
      · intro h
        exact absurd (Finset.mem_univ h₀) h
    · have hz' : ∀ h, z ≠ starEdge m h := fun h heq => hz ⟨h, heq⟩
      have h0 : starEdgeCoeff m γ z = 0 :=
        Finset.sum_eq_zero fun h _ => ite_eq_right (hz' h)
      rw [h0, Finset.sum_eq_zero fun h _ => ite_eq_right (hz' h)]
      simp
  unfold linVariance starVar
  rw [Finset.sum_congr rfl fun z _ => hpt z, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Gauss–Markov against the star estimate** (`blueVar_le_starVar`): for every functional `γ`
the BLUE variance is at most the variance of the star estimate. -/
theorem blueVar_le_starVar (m : Told H R) (f : Member m) (γ : H → ℝ) :
    blueVar m f γ ≤ starVar m f γ := by
  have hψ := groundedSolve_spec m f γ
  rw [← linVariance_starEdgeCoeff m f γ, blueVar, ← linVariance_blueCoeff edgeSrc edgeTgt
    (edgeWeight m f) m.sender (edgeWeight_pos m f) hψ.1 hψ.2]
  exact graphBlue_variance_le edgeSrc edgeTgt (edgeWeight m f) m.sender (edgeWeight_pos m f)
    hψ.1 hψ.2 (starEdgeCoeff_unbiased m γ)

/-- The law of the splits of the edges at the sender in the star-only model: independent
Beta`(k, k)` laws, with `k` the pair shape of the sender and the other host. It is the measure
`starSplitPrior` of `Unisono.Solutions.StarLowerBound`, written out. -/
noncomputable def starPrior (m : Told H R) : Measure (NonSender m → ℝ) :=
  Measure.pi fun h : NonSender m =>
    betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)

omit [Fintype H] [DecidableEq H] in
/-- The laws of the star splits are probability measures. -/
theorem isProbabilityMeasure_starLaw (m : Told H R) (h : NonSender m) :
    IsProbabilityMeasure (betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)) :=
  isProbabilityMeasureBeta (m.pairShape_pos _ _) (m.pairShape_pos _ _)

/-- The star prior is a probability measure. -/
theorem isProbabilityMeasure_starPrior (m : Told H R) : IsProbabilityMeasure (starPrior m) := by
  have _ := isProbabilityMeasure_starLaw m
  unfold starPrior
  infer_instance

/-- Under the star prior, the split of the edge of `h` has the Beta law of its shape. -/
theorem integral_starPrior_eval (m : Told H R) (h : NonSender m) {φ : ℝ → ℝ}
    (hφ : Measurable φ) :
    ∫ u, φ (u h) ∂(starPrior m)
      = ∫ x, φ x ∂(betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)) := by
  have hmp := @measurePreserving_eval (NonSender m) (fun _ => ℝ) _ _
    (fun h => betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1))
    (isProbabilityMeasure_starLaw m) h
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hφ.aestronglyMeasurable]
  rfl

/-- The error `(u h - 1/2) R` of the star estimate of the shift of `h`, for star splits `u` and
the round-trip time `R` between the sender and `h`. -/
noncomputable def starErr (m : Told H R) (f : Member m) (h : NonSender m) (u : NonSender m → ℝ) :
    ℝ :=
  (u h - 1 / 2) * f.roundTrip m.sender h.1

/-- The star errors have finite second moments. -/
theorem memLp_starErr (m : Told H R) (f : Member m) (h : NonSender m) :
    MemLp (starErr m f h) 2 (starPrior m) := by
  have hk := m.pairShape_pos m.sender h.1
  have hmp : MeasurePreserving (fun u : NonSender m → ℝ => u h) (starPrior m)
      (betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)) :=
    @measurePreserving_eval (NonSender m) (fun _ => ℝ) _ _
      (fun h => betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1))
      (isProbabilityMeasure_starLaw m) h
  have hg : Measurable fun x : ℝ => ((x - 1 / 2) * f.roundTrip m.sender h.1) ^ 2 := by fun_prop
  have hint : Integrable (fun x : ℝ => ((x - 1 / 2) * f.roundTrip m.sender h.1) ^ 2)
      (betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)) :=
    integrable_betaMeasure_of_bound hk hk hg (C := f.roundTrip m.sender h.1 ^ 2) fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _), mul_pow]
      have h1 : (x - 1 / 2) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith [sq_nonneg (f.roundTrip m.sender h.1)]
  have hint' : Integrable (fun u : NonSender m → ℝ => starErr m f h u ^ 2) (starPrior m) :=
    hmp.integrable_comp_of_integrable hint
  have hm : Measurable (starErr m f h) :=
    ((measurable_pi_apply h).sub measurable_const).mul measurable_const
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hint'

/-- The star errors have mean zero. -/
theorem integral_starErr (m : Told H R) (f : Member m) (h : NonSender m) :
    ∫ u, starErr m f h u ∂(starPrior m) = 0 := by
  have hk := m.pairShape_pos m.sender h.1
  have _ := isProbabilityMeasure_starLaw m h
  have hm : Measurable fun x : ℝ => (x - 1 / 2) * f.roundTrip m.sender h.1 := by fun_prop
  have h1 := integral_starPrior_eval m h hm
  have hint : Integrable (fun x : ℝ => x)
      (betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)) :=
    integrable_betaMeasure_of_bound hk hk measurable_id (C := 1) fun x hx => by
      rw [abs_of_pos hx.1]; exact hx.2.le
  simp only [starErr]
  rw [h1, integral_mul_const, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_id_betaMeasure hk]
  ring

/-- The star error of `h` has variance one over the weight of the edge of `h`. -/
theorem variance_starErr (m : Told H R) (f : Member m) (h : NonSender m) :
    variance (starErr m f h) (starPrior m) = 1 / edgeWeight m f (starEdge m h) := by
  have _ := isProbabilityMeasure_starPrior m
  have hk := m.pairShape_pos m.sender h.1
  have _ := isProbabilityMeasure_starLaw m h
  have hR := f.roundTrip_pos m.sender h.1
  rw [variance_eq_sub (memLp_starErr m f h), integral_starErr m f h]
  have hm : Measurable fun x : ℝ => ((x - 1 / 2) * f.roundTrip m.sender h.1) ^ 2 := by fun_prop
  have h1 := integral_starPrior_eval m h hm
  simp only [Pi.pow_apply, starErr]
  rw [h1]
  have hpt : ∀ x : ℝ, ((x - 1 / 2) * f.roundTrip m.sender h.1) ^ 2
      = f.roundTrip m.sender h.1 ^ 2 * (x - 1 / 2) ^ 2 := fun x => by ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_half_sq_betaMeasure hk, edgeWeight_starEdge, splitWeight]
  field_simp
  ring

/-- The star errors are independent. -/
theorem iIndepFun_starErr (m : Told H R) (f : Member m) :
    iIndepFun (fun h u => starErr m f h u) (starPrior m) :=
  @iIndepFun_pi (NonSender m) _ (fun _ => ℝ) _
    (fun h => betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1))
    (isProbabilityMeasure_starLaw m) (fun _ => ℝ) _
    (fun h x => (x - 1 / 2) * f.roundTrip m.sender h.1) (fun _ => by fun_prop)

/-- Under the star prior, the star estimate of `γ` has mean square `starVar m f γ`. -/
theorem integral_sq_functional_star (m : Told H R) (f : Member m) (γ : H → ℝ) :
    ∫ u, (∑ h : NonSender m, γ h.1 * starErr m f h u) ^ 2 ∂(starPrior m) = starVar m f γ := by
  have _ := isProbabilityMeasure_starPrior m
  have hv := variance_linEst_eq (fun h => edgeWeight m f (starEdge m h)) (P := starPrior m)
    (memLp_starErr m f) (fun h h' hhh' => (iIndepFun_starErr m f).indepFun hhh')
    (variance_starErr m f) (fun _ => 0) (fun h => γ h.1)
  have hY : MemLp (fun u => ∑ h : NonSender m, γ h.1 * ((fun _ => (0 : ℝ)) h
      + starErr m f h u)) 2 (starPrior m) := by
    simp only [zero_add]
    exact memLp_finsetSum _ fun h _ => (memLp_starErr m f h).const_mul _
  have hm0 : ∫ u, ∑ h : NonSender m, γ h.1 * ((fun _ => (0 : ℝ)) h + starErr m f h u)
      ∂(starPrior m) = 0 := by
    simp only [zero_add]
    rw [integral_finsetSum _ fun h _ =>
      ((memLp_starErr m f h).integrable one_le_two).const_mul _]
    simp [integral_const_mul, integral_starErr]
  have hsub := variance_eq_sub hY
  rw [hm0] at hsub
  simp only [Pi.pow_apply] at hsub
  rw [hv] at hsub
  unfold linVariance at hsub
  have hpt : ∀ u, ∑ h : NonSender m, γ h.1 * starErr m f h u
      = ∑ h : NonSender m, γ h.1 * ((fun _ => (0 : ℝ)) h + starErr m f h u) := fun u => by
    simp
  simp_rw [hpt]
  unfold starVar
  linarith

/-- **The BLUE beats the star estimate** (`blueAsymRisk_le_starRisk`). For every member, every
weights `c` and `R > 0`, the expected asymmetry cost of the exact BLUE is at most the prior mean
of the cost of the star estimate, which estimates the shift of every host from its own edge to the
sender. The right side is the closed form of `starAsymRisk m f c` in
`Unisono.Solutions.StarLowerBound` (`starAsymRisk_eq_ofReal` with `starAsymRiskAt_eq_const`;
`starPrior` is `starSplitPrior` written out), so `blueAsymRisk m f c ≤ starAsymRisk m f c`
follows wherever both modules are imported. -/
theorem blueAsymRisk_le_starRisk (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R) :
    blueAsymRisk m f c ≤ ENNReal.ofReal (∫ u, shiftCost c (fun r =>
        if hr : m.host r = m.sender then 0
        else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r)) ∂(starPrior m)) := by
  have _ := isProbabilityMeasure_starPrior m
  have hX : ∀ u : NonSender m → ℝ, (fun r => if hr : m.host r = m.sender then (0 : ℝ)
        else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r))
      = fun r => extendDelta m (fun h => starErr m f h u) (m.host r) := fun u => rfl
  have hcost : ∀ u, shiftCost c (fun r => if hr : m.host r = m.sender then (0 : ℝ)
        else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r))
      = ∑ r, ((c.sync : ℝ) / R * (∑ h : NonSender m, hostSpread m r h.1 * starErr m f h u) ^ 2
        + (c.tracking : ℝ) / R
          * (∑ h : NonSender m, hostIndicator m r h.1 * starErr m f h u) ^ 2) := by
    intro u
    rw [hX u, shiftCost_eq_sum_sq m c]
    simp only [sum_mul_extendDelta]
  have hint_sq : ∀ γ : H → ℝ, Integrable
      (fun u => (∑ h : NonSender m, γ h.1 * starErr m f h u) ^ 2) (starPrior m) :=
    fun γ => (memLp_finsetSum _ fun h _ => (memLp_starErr m f h).const_mul _).integrable_sq
  have hi : ∀ r ∈ (Finset.univ : Finset (Fin R)), Integrable (fun u =>
      (c.sync : ℝ) / R * (∑ h : NonSender m, hostSpread m r h.1 * starErr m f h u) ^ 2
        + (c.tracking : ℝ) / R
          * (∑ h : NonSender m, hostIndicator m r h.1 * starErr m f h u) ^ 2) (starPrior m) :=
    fun r _ => ((hint_sq (hostSpread m r)).const_mul _).add
      ((hint_sq (hostIndicator m r)).const_mul _)
  have hval : ∫ u, shiftCost c (fun r => if hr : m.host r = m.sender then (0 : ℝ)
        else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r)) ∂(starPrior m)
      = ∑ r, ((c.sync : ℝ) / R * starVar m f (hostSpread m r)
        + (c.tracking : ℝ) / R * starVar m f (hostIndicator m r)) := by
    simp_rw [hcost]
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_add ((hint_sq (hostSpread m r)).const_mul _)
        ((hint_sq (hostIndicator m r)).const_mul _), integral_const_mul, integral_const_mul,
      integral_sq_functional_star, integral_sq_functional_star]
  have hnn : ∀ r : Fin R, 0 ≤ (c.sync : ℝ) / R * starVar m f (hostSpread m r)
      + (c.tracking : ℝ) / R * starVar m f (hostIndicator m r) := fun r =>
    add_nonneg (mul_nonneg (by positivity) (starVar_nonneg m f _))
      (mul_nonneg (by positivity) (starVar_nonneg m f _))
  rw [hval, blueAsymRisk_eq_sum m f c hR, ENNReal.ofReal_sum_of_nonneg fun r _ => hnn r]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (starVar_nonneg m f _))
      (mul_nonneg (by positivity) (starVar_nonneg m f _)),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  gcongr
  · exact blueVar_le_starVar m f _
  · exact blueVar_le_starVar m f _

end Star

end Unisono.Solutions.Optimal.V2
