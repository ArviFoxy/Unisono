/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.GenerativeDelivery
public import Unisono.Spec.FrameArrival
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# [DEPRECATED] The end-to-end streaming model

**DEPRECATED as a standalone multi-member specification model:** Superseded by the single unified
hierarchical Bayesian world model `Unisono.Spec.Models.UnifiedWorld` (zero environment
parameters, zero scenarios, all clocks/links/disturbances/regime-switching governed by
continuous hierarchical hyperpriors). Reusable primitives (`smoothBand`, `fifoMax`, `redrawn`,
`ClusteredBurstLaw`) remain compiling as internal building blocks.

A realistic generative model of multi-room audio streaming over wired and
wireless networks, covering estimation and control end to end.

## What the model includes

* **Network propagation and per-pair irreducible asymmetry.** Each unordered
  pair of distinct hosts has an unknown per-link round-trip time
  `roundTrip i j > 0`. The directional split `split i j ∈ (0, 1)`, with
  `split i j + split j i = 1`, is drawn from
  `Beta(pairShape i j, pairShape i j)` independently across pairs, allowing
  tight symmetry on wired pairs and loose asymmetry on wireless pairs in the
  same deployment.
* **TX / RX / own-link / per-packet jitter decomposition and shared-medium
  wireless storms.** Each host `i` experiences a compound-Poisson host-local
  medium storm process `mediumStorm i` (rate `stormRate i`, positive finite-mean
  law `stormLaw i`, load `< 1`), the wireless medium has a single shared
  AP-frame RF channel storm process `channelStorm` (rate `channelStormRate`,
  positive finite-mean law `channelStormLaw`, load `< 1`), and each directed
  link `(i, j)` has a storm-gated compound-Poisson burst-loss process
  `stormLoss i j` (rate `stormLossRate i j`, law `stormLossLaw i j`, load `< 1`).
  A packet sent by host `i` to host `j` at true time `s` (index `q`) has
  departure time `lv = leaves i s`, release time `rel = released i j s`,
  AP/sender-frame channel access time
  `ct = channelTime f i s = lv + split i m.sender * roundTrip i m.sender`
  (preserving exact per-host gauge symmetry while coupling all Wi-Fi
  transmitters onto one shared RF medium), host storm backlog
  `sb = backlog (mediumStorm i) lv`, and shared-channel storm backlog
  `chb = backlog channelStorm ct`. It experiences:
  - shared-medium contention delay
    `stormCoupling i j * sb + channelCoupling i j * chb`;
  - shared outgoing jitter `txJitter i lv` (Poisson redraws at rate
    `txJitterRate i ≥ 0` from `txJitterLaw i`), identical across simultaneous
    packets sent by `i` to different receivers;
  - directed-link redrawn own jitter `jitter i j rel` (Poisson redraws at rate
    `jitterRate i j > 0` from `jitterLaw i j`), scaled by
    `1 + (if 0 < sb then stormJitterFactor i j else 0) + (if 0 < chb then
    channelJitterFactor i j else 0)`;
  - unscaled independent per-packet jitter `pktJitter i j q` (i.i.d. from
    `pktJitterLaw i j`);
  - shared incoming jitter `rxJitter j (arrivesAtRx f i j s q)` (Poisson
    redraws at rate `rxJitterRate j ≥ 0` from `rxJitterLaw j`).
* **Link pauses (FIFO), outages, and storm-gated burst drops.** Each directed
  link suffers compound-Poisson FIFO queueing stalls (`linkPaused`) and burst
  drop outages (`outage`), each with arbitrary positive finite-mean length laws
  (including geometric cluster bursts `ClusteredBurstLaw`) and load strictly
  below one. A packet is dropped if `outage` is active at release, if its
  independent Bernoulli drop `dropped i j q` fires (`lossProbability i j ∈ [0, 1)`),
  or if either `mediumStorm i` (at `lv`) or `channelStorm` (at `ct`) is active
  simultaneously with `stormLoss i j` (at `lv`).
* **Host pauses and kernel timestamps.** Each host suffers compound-Poisson
  scheduling pauses (`hostPaused`, load `< 1`) shared across all its links
  and audio devices. Incoming messages are stamped by the kernel at
  `reaches` before the receiving host's pause backlog (`observed`).
* **Per-device block sizes, per-speaker leads, and device callback jitter.**
  Each physical audio device (`none` for capture, `some (device r)` for
  playback) has its own block size `devBlockSize x > 0` and i.i.d. nonnegative
  finite-mean callback handling jitter (`deviceJitter`) delivered in FIFO
  block order; each speaker `r` has its own request lead `speakerLead r > 0`.
* **Bounded multi-scale smooth clock wander.** Every host clock and audio
  device oscillator has a uniform mean log-rate in `[-rateSpread, rateSpread]`
  plus a sum of `scales` independent $C^1$-smooth bounded bands
  `smoothBand ν ϑ Z`, obtained by time-averaging `tanh` of a unit-variance
  stationary Gaussian Ornstein-Uhlenbeck process `Z` over its correlation
  time `ϑ`. The total log-rate excursion is bounded by `clockTolerance ≥ 0`
  and the total log-rate Lipschitz drift rate is bounded by `driftBound ≥ 0`.
* **Correlated, quantized, sparse-outlier, and pause-biased device timestamp
  errors.** Each audio device's hardware timestamp reports combine a stationary
  Gaussian error (`reportError`, with correlation time
  `reportTime x ≤ reportTimeScale x`), bounded per-block quantization error
  `reportQuant x b ∈ [-q/2, q/2]` (where `q = reportQuantum x ≥ 0`), sparse
  independent per-block gross outlier jumps `reportOutlier x b` occurring with
  probability `reportOutlierRate x ≤ reportOutlierCap < 1/2` from an arbitrary
  probability law `reportOutlierLaw x`, and a causal pause-coupled report bias
  `pauseReportBias x * backlog (hostPaused h) q` at the block's pre-pause FIFO
  callback time `q`.
* **Twenty-four independent draw parts.** `Part` decomposes every `Draw` into
  24 independent components (`DrawCore` 14-tuple + `DrawExt` 10-tuple).
* **Compared solutions.** `Compared` admits solutions with measurable cost
  and playback that satisfy the speed bound (`WithinStep`), the bandwidth
  budget (`WithinBudget`), and direct audio-frame routing from the sender
  (`CarriesFramesOn`), with completely unrestricted peer-to-peer timing and
  control messages between all hosts.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-! ## Smooth bounded multi-scale clock wander -/

/-- A single $C^1$-smooth bounded frequency-wander band of amplitude at most
`ν` and correlation window `ϑ > 0`, driven by a continuous path `Z`. -/
def smoothBand (ν ϑ : ℝ) (Z : Time → ℝ) (t : Time) : ℝ :=
  (ν / ϑ) * ∫ u in (t - ϑ)..t, Real.tanh (Z u)

theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hlt : Real.sinh x ^ 2 < Real.cosh x ^ 2 := by linarith
  have h1 : |Real.sinh x| ^ 2 < |Real.cosh x| ^ 2 := by simpa [sq_abs] using hlt
  have h2 : |Real.sinh x| < |Real.cosh x| := by
    nlinarith [abs_nonneg (Real.sinh x), abs_nonneg (Real.cosh x)]
  rwa [abs_of_pos (Real.cosh_pos x)] at h2

theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := (abs_tanh_lt_one x).le

theorem continuous_tanh : Continuous Real.tanh := by
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- Every smooth band is deterministically bounded by its amplitude `ν`. -/
theorem abs_smoothBand_le {ν ϑ : ℝ} (hν : 0 ≤ ν) (hϑ : 0 < ϑ) (Z : Time → ℝ) (t : Time) :
    |smoothBand ν ϑ Z t| ≤ ν := by
  unfold smoothBand
  rw [abs_mul, abs_of_nonneg (div_nonneg hν hϑ.le)]
  have hle : |∫ u in (t - ϑ)..t, Real.tanh (Z u)| ≤ 1 * |t - (t - ϑ)| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => Real.tanh (Z u))
      (a := t - ϑ) (b := t) (C := 1)
      (fun u _ => by simpa [Real.norm_eq_abs] using abs_tanh_le_one (Z u))
    simpa [Real.norm_eq_abs] using h
  have habs : |t - (t - ϑ)| = ϑ := by
    rw [show t - (t - ϑ) = ϑ by ring, abs_of_pos hϑ]
  rw [habs, one_mul] at hle
  calc (ν / ϑ) * |∫ u in (t - ϑ)..t, Real.tanh (Z u)|
      ≤ (ν / ϑ) * ϑ := mul_le_mul_of_nonneg_left hle (div_nonneg hν hϑ.le)
    _ = ν := div_mul_cancel₀ ν hϑ.ne'

/-- Every smooth band is deterministically Lipschitz with constant `2 * ν / ϑ`. -/
theorem abs_smoothBand_sub_le {ν ϑ : ℝ} (hν : 0 ≤ ν) (hϑ : 0 < ϑ) {Z : Time → ℝ}
    (hZ : Continuous Z) (t₁ t₂ : Time) :
    |smoothBand ν ϑ Z t₂ - smoothBand ν ϑ Z t₁| ≤ (2 * ν / ϑ) * |t₂ - t₁| := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.tanh (Z u)) volume a b := fun a b =>
    (continuous_tanh.comp hZ).intervalIntegrable a b
  have hsplit : (∫ u in (t₂ - ϑ)..t₂, Real.tanh (Z u)) - (∫ u in (t₁ - ϑ)..t₁, Real.tanh (Z u))
      = (∫ u in t₁..t₂, Real.tanh (Z u)) - (∫ u in (t₁ - ϑ)..(t₂ - ϑ), Real.tanh (Z u)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (t₁ - ϑ) t₁) (hint t₁ t₂)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (t₁ - ϑ) (t₂ - ϑ))
      (hint (t₂ - ϑ) t₂)
    linarith
  have hb1 : |∫ u in t₁..t₂, Real.tanh (Z u)| ≤ 1 * |t₂ - t₁| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => Real.tanh (Z u))
      (a := t₁) (b := t₂) (C := 1) fun u _ => by
        simpa [Real.norm_eq_abs] using abs_tanh_le_one (Z u)
    simpa [Real.norm_eq_abs] using h
  have hb2 : |∫ u in (t₁ - ϑ)..(t₂ - ϑ), Real.tanh (Z u)| ≤ 1 * |(t₂ - ϑ) - (t₁ - ϑ)| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => Real.tanh (Z u))
      (a := t₁ - ϑ) (b := t₂ - ϑ) (C := 1) fun u _ => by
        simpa [Real.norm_eq_abs] using abs_tanh_le_one (Z u)
    simpa [Real.norm_eq_abs] using h
  have heq : |(t₂ - ϑ) - (t₁ - ϑ)| = |t₂ - t₁| := by congr 1; ring
  rw [heq] at hb2
  unfold smoothBand
  rw [← mul_sub, hsplit, abs_mul, abs_of_nonneg (div_nonneg hν hϑ.le)]
  have htri : |(∫ u in t₁..t₂, Real.tanh (Z u)) - (∫ u in (t₁ - ϑ)..(t₂ - ϑ), Real.tanh (Z u))|
      ≤ 2 * |t₂ - t₁| := by
    calc _ ≤ |∫ u in t₁..t₂, Real.tanh (Z u)| + |∫ u in (t₁ - ϑ)..(t₂ - ϑ), Real.tanh (Z u)| :=
          abs_sub _ _
      _ ≤ 1 * |t₂ - t₁| + 1 * |t₂ - t₁| := add_le_add hb1 hb2
      _ = 2 * |t₂ - t₁| := by ring
  calc (ν / ϑ) * _ ≤ (ν / ϑ) * (2 * |t₂ - t₁|) :=
        mul_le_mul_of_nonneg_left htri (div_nonneg hν hϑ.le)
    _ = (2 * ν / ϑ) * |t₂ - t₁| := by ring

theorem continuous_smoothBand {ν ϑ : ℝ} (hν : 0 ≤ ν) (hϑ : 0 < ϑ) {Z : Time → ℝ}
    (hZ : Continuous Z) : Continuous (smoothBand ν ϑ Z) := by
  refine Metric.continuous_iff.mpr fun t ε hε => ?_
  let L := 2 * ν / ϑ + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun t' ht' => ?_⟩
  rw [Real.dist_eq] at ht' ⊢
  have h1 := abs_smoothBand_sub_le hν hϑ hZ t t'
  have h2 : 2 * ν / ϑ < L := by simp [L]
  calc |smoothBand ν ϑ Z t' - smoothBand ν ϑ Z t|
      ≤ (2 * ν / ϑ) * |t' - t| := h1
    _ ≤ L * |t' - t| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left ht' hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Shifting the driving path shifts the smooth band identically. -/
theorem smoothBand_shift (ν ϑ : ℝ) (Z : Time → ℝ) (a t : Time) :
    smoothBand ν ϑ (fun u => Z (u + a)) t = smoothBand ν ϑ Z (t + a) := by
  unfold smoothBand
  congr 1
  rw [intervalIntegral.integral_comp_add_right (fun u => Real.tanh (Z u)) a]
  congr 1
  ring

theorem smoothBand_zero_amp (ϑ : ℝ) (Z : Time → ℝ) (t : Time) :
    smoothBand 0 ϑ Z t = 0 := by
  simp [smoothBand]

/-! ## Elementary bounded uniform and sparse-outlier laws -/

/-- The law of a bounded symmetric uniform variable on `[-spread, spread]` when
`spread > 0`, and point mass at `0` when `spread = 0`. Used for both oscillator
mean log-rates and bounded timestamp quantization error in `[-q/2, q/2]`. -/
def rateLaw (spread : ℝ) : Measure ℝ :=
  if 0 < spread then ProbabilityTheory.cond volume (Set.Icc (-spread) spread)
  else Measure.dirac 0

theorem isProbabilityMeasure_rateLaw (spread : ℝ) : IsProbabilityMeasure (rateLaw spread) := by
  unfold rateLaw
  split_ifs with hs
  · have hpos : 0 < spread - -spread := by linarith
    exact cond_isProbabilityMeasure_of_finite
      (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · exact inferInstance

theorem ae_mem_rateLaw {spread : ℝ} (h0 : 0 ≤ spread) :
    ∀ᵐ x ∂rateLaw spread, x ∈ Set.Icc (-spread) spread := by
  unfold rateLaw
  split_ifs with hs
  · exact ProbabilityTheory.ae_cond_mem measurableSet_Icc
  · have hzero : spread = 0 := le_antisymm (not_lt.mp hs) h0
    subst hzero
    simp

/-- Mixture law of a sparse per-block outlier jump: `0` with probability `1 - p`,
and drawn from `L` with probability `p`. -/
def outlierLaw (p : ℝ) (L : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • L

theorem outlierLaw_prob {p : ℝ} {L : Measure ℝ} [IsProbabilityMeasure L]
    (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (outlierLaw p L) := by
  refine ⟨?_⟩
  simp only [outlierLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp

theorem outlierLaw_zero_ge {p : ℝ} {L : Measure ℝ} :
    ENNReal.ofReal (1 - p) ≤ outlierLaw p L {0} := by
  simp only [outlierLaw, add_apply, smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0),
    Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply, mul_one]
  exact le_self_add

theorem outlierLaw_zero_eq_dirac (L : Measure ℝ) : outlierLaw 0 L = Measure.dirac 0 := by
  simp [outlierLaw]

/-! ## What a solution is told, and the members of the model -/

/-- What a solution is told: the topology, nominal audio settings, per-pair
link-split shapes, per-device block sizes, per-speaker request leads, physical
clock-rate and frequency-drift tolerances, report-error quantization and
outlier cap, correlation lengthscale cap, and per-second per-link network
budget. -/
structure Told (H : Type) (R : ℕ) extends GenerativeWorld H R where
  /-- Upper bound on the absolute log-rate of every host and audio-device
  oscillator: every clock runs at a true-time rate in
  `[exp (-clockTolerance), exp clockTolerance]`. -/
  clockTolerance : ℝ
  clockTolerance_nonneg : 0 ≤ clockTolerance
  /-- Maximum messages a host may send another host in any one true-time second. -/
  messages : ℕ
  /-- Maximum source frames those messages may carry together in any second. -/
  frames : ℕ
  /-- Per-pair Beta shape parameter of the directional split law between hosts
  `i` and `j`: `split i j ~ Beta(pairShape i j, pairShape i j)`. -/
  pairShape : H → H → ℝ
  pairShape_pos : ∀ i j, 0 < pairShape i j
  pairShape_symm : ∀ i j, pairShape i j = pairShape j i
  /-- Frames per capture block (`none`) or output samples per playback block
  (`some (device r)`) for each physical audio device. -/
  devBlockSize : Option (Fin R) → ℕ
  devBlockSize_pos : ∀ x, 0 < devBlockSize x
  /-- Per-speaker request lead: how long before a block's first output sample
  leaves, measured on the speaker's device clock, speaker `r` asks its host for
  the block. -/
  speakerLead : Fin R → ℝ
  speakerLead_pos : ∀ r, 0 < speakerLead r
  /-- Hardware timestamp quantization step (in seconds) of audio device `x`:
  quantization error lies in `[-reportQuantum x / 2, reportQuantum x / 2]`. -/
  reportQuantum : Option (Fin R) → ℝ
  reportQuantum_nonneg : ∀ x, 0 ≤ reportQuantum x
  /-- Upper bound on the per-block gross-outlier probability of device timestamp
  reports, strictly below the breakdown point `1 / 2`. -/
  reportOutlierCap : ℝ
  reportOutlierCap_nonneg : 0 ≤ reportOutlierCap
  reportOutlierCap_lt_half : reportOutlierCap < 1 / 2
  /-- Upper bound on the frequency-drift rate (Lipschitz constant of
  instantaneous log-rate, in s⁻¹) of every host and audio device. -/
  driftBound : ℝ
  driftBound_nonneg : 0 ≤ driftBound
  /-- Upper bound on the correlation time (in seconds) of audio device `x`'s
  stationary Gaussian report-error process. -/
  reportTimeScale : Option (Fin R) → ℝ
  reportTimeScale_pos : ∀ x, 0 < reportTimeScale x
  /-- The number of blocks that the buffer of the capture device holds. The
  device overwrites block `b` when it begins to capture block
  `b + captureBuffer`; a block that the sender's host has not taken by then is
  lost. -/
  captureBuffer : ℕ
  captureBuffer_pos : 0 < captureBuffer

/-- The Beta shape parameter of an unordered pair of distinct hosts `z`. -/
def Told.edgeShape (m : Told H R) (z : {z : Sym2 H // ¬ z.IsDiag}) : ℝ :=
  Quot.liftOn z.1 (fun p => m.pairShape p.1 p.2) (fun _ _ h => by
    cases h with
    | refl => rfl
    | swap _ _ => exact m.pairShape_symm _ _)

theorem Told.edgeShape_pos (m : Told H R) (z : {z : Sym2 H // ¬ z.IsDiag}) :
    0 < m.edgeShape z := by
  rcases z with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ i j => exact m.pairShape_pos i j

theorem Told.edgeShape_pairOf (m : Told H R) {i j : H} (hij : i ≠ j) :
    m.edgeShape (GenerativeWorld.pairOf i j hij) = m.pairShape i j := rfl

theorem Told.edgeShape_orient (m : Told H R) (o : GenerativeWorld.Orientation H)
    (z : {z : Sym2 H // ¬ z.IsDiag}) :
    m.edgeShape z = m.pairShape (o z).1.1 (o z).1.2 := by
  have heq : s((o z).1.1, (o z).1.2) = z.1 := (o z).2
  have h1 : m.edgeShape ⟨s((o z).1.1, (o z).1.2), by rw [heq]; exact z.2⟩
      = m.pairShape (o z).1.1 (o z).1.2 := rfl
  have hsub : (⟨s((o z).1.1, (o z).1.2), by rw [heq]; exact z.2⟩
      : {z : Sym2 H // ¬ z.IsDiag}) = z :=
    Subtype.ext heq
  rw [hsub] at h1
  exact h1

/-- One member of the streaming model: the unknown network, host, device and
oscillator parameters that a solution is not told and must learn online. -/
structure Member (m : Told H R) where
  /-- Minimum per-link round-trip time between two hosts, in seconds. -/
  roundTrip : H → H → ℝ
  roundTrip_pos : ∀ i j, 0 < roundTrip i j
  roundTrip_symm : ∀ i j, roundTrip i j = roundTrip j i
  /-- Poisson redraw rate of shared outgoing TX jitter at host `h`, in s⁻¹. -/
  txJitterRate : H → ℝ
  txJitterRate_nonneg : ∀ h, 0 ≤ txJitterRate h
  /-- Law of the shared outgoing TX jitter at host `h`, in seconds. -/
  txJitterLaw : H → Measure ℝ
  txJitterLaw_prob : ∀ h, IsProbabilityMeasure (txJitterLaw h)
  txJitterLaw_nonneg : ∀ h, txJitterLaw h (Set.Iio 0) = 0
  txJitterLaw_mean : ∀ h, Integrable (fun x : ℝ => x) (txJitterLaw h)
  txJitterLaw_near_zero : ∀ h (ε : ℝ), 0 < ε → 0 < txJitterLaw h (Set.Iio ε)
  /-- Poisson redraw rate of shared incoming RX jitter at host `h`, in s⁻¹. -/
  rxJitterRate : H → ℝ
  rxJitterRate_nonneg : ∀ h, 0 ≤ rxJitterRate h
  /-- Law of the shared incoming RX jitter at host `h`, in seconds. -/
  rxJitterLaw : H → Measure ℝ
  rxJitterLaw_prob : ∀ h, IsProbabilityMeasure (rxJitterLaw h)
  rxJitterLaw_nonneg : ∀ h, rxJitterLaw h (Set.Iio 0) = 0
  rxJitterLaw_mean : ∀ h, Integrable (fun x : ℝ => x) (rxJitterLaw h)
  rxJitterLaw_near_zero : ∀ h (ε : ℝ), 0 < ε → 0 < rxJitterLaw h (Set.Iio ε)
  /-- Law of independent per-packet jitter on directed link `(i, j)`, in seconds. -/
  pktJitterLaw : H → H → Measure ℝ
  pktJitterLaw_prob : ∀ i j, IsProbabilityMeasure (pktJitterLaw i j)
  pktJitterLaw_nonneg : ∀ i j, pktJitterLaw i j (Set.Iio 0) = 0
  pktJitterLaw_mean : ∀ i j, Integrable (fun x : ℝ => x) (pktJitterLaw i j)
  pktJitterLaw_near_zero : ∀ i j (ε : ℝ), 0 < ε → 0 < pktJitterLaw i j (Set.Iio ε)
  /-- Poisson redraw rate of directed-link own jitter, in s⁻¹. -/
  jitterRate : H → H → ℝ
  jitterRate_pos : ∀ i j, 0 < jitterRate i j
  /-- Law of the redrawn own jitter on link `(i, j)`, in seconds. -/
  jitterLaw : H → H → Measure ℝ
  jitterLaw_prob : ∀ i j, IsProbabilityMeasure (jitterLaw i j)
  jitterLaw_nonneg : ∀ i j, jitterLaw i j (Set.Iio 0) = 0
  jitterLaw_mean : ∀ i j, Integrable (fun x : ℝ => x) (jitterLaw i j)
  jitterLaw_near_zero : ∀ i j (ε : ℝ), 0 < ε → 0 < jitterLaw i j (Set.Iio ε)
  /-- Poisson onset rate of FIFO pauses on link `(i, j)`, in s⁻¹. -/
  linkPauseRate : H → H → ℝ
  linkPauseRate_nonneg : ∀ i j, 0 ≤ linkPauseRate i j
  /-- Law of the duration of a pause of link `(i, j)`. -/
  linkPauseLength : H → H → Measure ℝ
  linkPauseLength_prob : ∀ i j, IsProbabilityMeasure (linkPauseLength i j)
  linkPauseLength_pos : ∀ i j, linkPauseLength i j (Set.Iic 0) = 0
  linkPauseLength_mean : ∀ i j, Integrable (fun x : ℝ => x) (linkPauseLength i j)
  linkLoad_lt_one : ∀ i j, linkPauseRate i j * ∫ x, x ∂(linkPauseLength i j) < 1
  /-- Poisson onset rate of burst-drop outages on link `(i, j)`, in s⁻¹. -/
  outageRate : H → H → ℝ
  outageRate_nonneg : ∀ i j, 0 ≤ outageRate i j
  /-- Law of the duration of an outage of link `(i, j)`. -/
  outageLength : H → H → Measure ℝ
  outageLength_prob : ∀ i j, IsProbabilityMeasure (outageLength i j)
  outageLength_pos : ∀ i j, outageLength i j (Set.Iic 0) = 0
  outageLength_mean : ∀ i j, Integrable (fun x : ℝ => x) (outageLength i j)
  outageLoad_lt_one : ∀ i j, outageRate i j * ∫ x, x ∂(outageLength i j) < 1
  /-- Probability that link `(i, j)` drops an individual message independently. -/
  lossProbability : H → H → ℝ
  lossProbability_nonneg : ∀ i j, 0 ≤ lossProbability i j
  lossProbability_lt_one : ∀ i j, lossProbability i j < 1
  /-- Poisson onset rate of scheduling pauses of host `h`, in s⁻¹. -/
  hostPauseRate : H → ℝ
  hostPauseRate_nonneg : ∀ h, 0 ≤ hostPauseRate h
  /-- Law of the duration of a scheduling pause of host `h`. -/
  hostPauseLength : H → Measure ℝ
  hostPauseLength_prob : ∀ h, IsProbabilityMeasure (hostPauseLength h)
  hostPauseLength_pos : ∀ h, hostPauseLength h (Set.Iic 0) = 0
  hostPauseLength_mean : ∀ h, Integrable (fun x : ℝ => x) (hostPauseLength h)
  hostLoad_lt_one : ∀ h, hostPauseRate h * ∫ x, x ∂(hostPauseLength h) < 1
  /-- Law of per-block callback handling jitter for each physical audio device
  (`none` for capture, `some (m.device r)` for playback). -/
  deviceJitterLaw : Option (Fin R) → Measure ℝ
  deviceJitterLaw_prob : ∀ x, IsProbabilityMeasure (deviceJitterLaw x)
  deviceJitterLaw_nonneg : ∀ x, deviceJitterLaw x (Set.Iio 0) = 0
  deviceJitterLaw_mean : ∀ x, Integrable (fun y : ℝ => y) (deviceJitterLaw x)
  /-- Half-width of the uniform mean log-rate of every oscillator. -/
  rateSpread : ℝ
  rateSpread_nonneg : 0 ≤ rateSpread
  /-- Number of multi-scale frequency-wander bands. -/
  scales : ℕ
  /-- Amplitude of band `k` of host `h`'s clock wander. -/
  wanderSize : H → ℕ → ℝ
  wanderSize_nonneg : ∀ h k, 0 ≤ wanderSize h k
  /-- Correlation window of band `k` of host `h`'s clock wander, in seconds. -/
  wanderTime : H → ℕ → ℝ
  wanderTime_pos : ∀ h k, 0 < wanderTime h k
  /-- Amplitude of band `k` of audio device `x`'s clock wander. -/
  deviceWanderSize : Option (Fin R) → ℕ → ℝ
  deviceWanderSize_nonneg : ∀ x k, 0 ≤ deviceWanderSize x k
  /-- Correlation window of band `k` of audio device `x`'s clock wander, in seconds. -/
  deviceWanderTime : Option (Fin R) → ℕ → ℝ
  deviceWanderTime_pos : ∀ x k, 0 < deviceWanderTime x k
  /-- Every host clock stays within the told physical tolerance. -/
  hostClock_within_tolerance : ∀ h,
    rateSpread + ∑ k ∈ Finset.range scales, wanderSize h k ≤ m.clockTolerance
  /-- Every audio-device clock stays within the told physical tolerance. -/
  deviceClock_within_tolerance : ∀ x,
    rateSpread + ∑ k ∈ Finset.range scales, deviceWanderSize x k ≤ m.clockTolerance
  /-- Every host clock's frequency-drift rate stays within `m.driftBound`. -/
  hostDrift_le : ∀ h,
    ∑ k ∈ Finset.range scales, 2 * wanderSize h k / wanderTime h k ≤ m.driftBound
  /-- Every audio-device clock's frequency-drift rate stays within `m.driftBound`. -/
  deviceDrift_le : ∀ x,
    ∑ k ∈ Finset.range scales, 2 * deviceWanderSize x k / deviceWanderTime x k ≤ m.driftBound
  /-- Standard deviation of the Gaussian report error of audio device `x`. -/
  reportSize : Option (Fin R) → ℝ
  reportSize_nonneg : ∀ x, 0 ≤ reportSize x
  /-- Correlation time of the report error of audio device `x`. -/
  reportTime : Option (Fin R) → ℝ
  reportTime_pos : ∀ x, 0 < reportTime x
  /-- Report-error correlation time stays within `m.reportTimeScale`. -/
  reportTime_le : ∀ x, reportTime x ≤ m.reportTimeScale x
  /-- Per-block probability of a gross timestamp outlier on audio device `x`. -/
  reportOutlierRate : Option (Fin R) → ℝ
  reportOutlierRate_nonneg : ∀ x, 0 ≤ reportOutlierRate x
  reportOutlierRate_le : ∀ x, reportOutlierRate x ≤ m.reportOutlierCap
  /-- Distribution of a gross timestamp outlier jump on audio device `x`. -/
  reportOutlierLaw : Option (Fin R) → Measure ℝ
  reportOutlierLaw_prob : ∀ x, IsProbabilityMeasure (reportOutlierLaw x)
  /-- Half-width of the uniform prior on host clock offsets. -/
  offsetRange : ℝ
  offsetRange_pos : 0 < offsetRange
  /-- Reading of the sender's clock when frame zero is captured. -/
  captureStart : ℝ
  /-- Reading of its host's clock when output sample zero of each device leaves. -/
  speakerStart : Fin R → ℝ
  /-- Poisson onset rate of shared-medium wireless storms at host `h`, in s⁻¹. -/
  stormRate : H → ℝ
  stormRate_nonneg : ∀ h, 0 ≤ stormRate h
  /-- Law of the duration of a shared-medium storm at host `h`. -/
  stormLaw : H → Measure ℝ
  stormLaw_prob : ∀ h, IsProbabilityMeasure (stormLaw h)
  stormLaw_pos : ∀ h, stormLaw h (Set.Iic 0) = 0
  stormLaw_mean : ∀ h, Integrable (fun x : ℝ => x) (stormLaw h)
  stormLoad_lt_one : ∀ h, stormRate h * ∫ x, x ∂(stormLaw h) < 1
  /-- Coupling multiplier translating host `i`'s shared-medium storm backlog
  into contention delay on directed link `(i, j)`. -/
  stormCoupling : H → H → ℝ
  stormCoupling_nonneg : ∀ i j, 0 ≤ stormCoupling i j
  /-- Extra own-link jitter multiplier during a shared-medium storm at host `i`
  (own jitter scales by `1 + stormJitterFactor i j` when storm backlog `> 0`). -/
  stormJitterFactor : H → H → ℝ
  stormJitterFactor_nonneg : ∀ i j, 0 ≤ stormJitterFactor i j
  /-- Poisson onset rate of shared-RF-channel wireless storms, in s⁻¹. -/
  channelStormRate : ℝ
  channelStormRate_nonneg : 0 ≤ channelStormRate
  /-- Law of the duration of a shared-RF-channel wireless storm. -/
  channelStormLaw : Measure ℝ
  channelStormLaw_prob : IsProbabilityMeasure channelStormLaw
  channelStormLaw_pos : channelStormLaw (Set.Iic 0) = 0
  channelStormLaw_mean : Integrable (fun x : ℝ => x) channelStormLaw
  channelStormLoad_lt_one : channelStormRate * ∫ x, x ∂channelStormLaw < 1
  /-- Coupling multiplier translating the shared-RF-channel storm backlog into
  contention delay on directed link `(i, j)`. -/
  channelCoupling : H → H → ℝ
  channelCoupling_nonneg : ∀ i j, 0 ≤ channelCoupling i j
  /-- Extra own-link jitter multiplier during a shared-RF-channel storm
  (adds `channelJitterFactor i j` to own-link jitter scale when channel-storm
  backlog `> 0`). -/
  channelJitterFactor : H → H → ℝ
  channelJitterFactor_nonneg : ∀ i j, 0 ≤ channelJitterFactor i j
  /-- Poisson onset rate of storm-gated burst loss on directed link `(i, j)`, in s⁻¹. -/
  stormLossRate : H → H → ℝ
  stormLossRate_nonneg : ∀ i j, 0 ≤ stormLossRate i j
  /-- Law of the duration of a storm-gated burst-loss episode on link `(i, j)`. -/
  stormLossLaw : H → H → Measure ℝ
  stormLossLaw_prob : ∀ i j, IsProbabilityMeasure (stormLossLaw i j)
  stormLossLaw_pos : ∀ i j, stormLossLaw i j (Set.Iic 0) = 0
  stormLossLaw_mean : ∀ i j, Integrable (fun x : ℝ => x) (stormLossLaw i j)
  stormLossLoad_lt_one : ∀ i j, stormLossRate i j * ∫ x, x ∂(stormLossLaw i j) < 1
  /-- Causal pause-coupled report bias coefficient for audio device `x`
  (unrestricted sign), multiplying the host's pause backlog at callback time. -/
  pauseReportBias : Option (Fin R) → ℝ

/-- Total minimum round-trip time between hosts `i` and `j`, in seconds. -/
def Member.totalRoundTrip {m : Told H R} (f : Member m) (i j : H) : ℝ :=
  f.roundTrip i j

theorem Member.totalRoundTrip_pos {m : Told H R} (f : Member m) (i j : H) :
    0 < f.totalRoundTrip i j :=
  f.roundTrip_pos i j

theorem Member.totalRoundTrip_symm {m : Told H R} (f : Member m) (i j : H) :
    f.totalRoundTrip i j = f.totalRoundTrip j i :=
  f.roundTrip_symm i j

/-- Maximum frequency-drift rate (Lipschitz constant of log-rate) of host `h`. -/
def Member.hostDrift {m : Told H R} (f : Member m) (h : H) : ℝ :=
  ∑ k ∈ Finset.range f.scales, 2 * f.wanderSize h k / f.wanderTime h k

/-- Maximum frequency-drift rate (Lipschitz constant of log-rate) of audio
device `x`. -/
def Member.deviceDrift {m : Told H R} (f : Member m) (x : Option (Fin R)) : ℝ :=
  ∑ k ∈ Finset.range f.scales, 2 * f.deviceWanderSize x k / f.deviceWanderTime x k

theorem Member.hostDrift_le_bound {m : Told H R} (f : Member m) (h : H) :
    f.hostDrift h ≤ m.driftBound := f.hostDrift_le h

theorem Member.deviceDrift_le_bound {m : Told H R} (f : Member m) (x : Option (Fin R)) :
    f.deviceDrift x ≤ m.driftBound := f.deviceDrift_le x

theorem Member.reportOutlierRate_lt_half {m : Told H R} (f : Member m) (x : Option (Fin R)) :
    f.reportOutlierRate x < 1 / 2 :=
  lt_of_le_of_lt (f.reportOutlierRate_le x) m.reportOutlierCap_lt_half

theorem Member.reportOutlierRate_le_one {m : Told H R} (f : Member m) (x : Option (Fin R)) :
    f.reportOutlierRate x ≤ 1 := by
  linarith [f.reportOutlierRate_lt_half x]

/-! ## Random draws and world construction -/

/-- One complete random outcome of the streaming model. -/
structure Draw (H : Type) (R : ℕ) where
  split : H → H → ℝ
  offset : H → ℝ
  logRate : H → ℝ
  wander : H → ℕ → Time → ℝ
  deviceLogRate : Option (Fin R) → ℝ
  deviceWander : Option (Fin R) → ℕ → Time → ℝ
  reportError : Option (Fin R) → Time → ℝ
  deviceJitter : Option (Fin R) → ℕ → ℝ
  jitterCount : H → H → Time → ℝ
  jitterLevel : H → H → ℤ → ℝ
  linkPaused : H → H → Time → ℝ
  outage : H → H → Time → ℝ
  dropped : H → H → ℕ → Bool
  hostPaused : H → Time → ℝ
  reportQuant : Option (Fin R) → ℕ → ℝ
  reportOutlier : Option (Fin R) → ℕ → ℝ
  txJitterCount : H → Time → ℝ
  txJitterLevel : H → ℤ → ℝ
  rxJitterCount : H → Time → ℝ
  rxJitterLevel : H → ℤ → ℝ
  pktJitter : H → H → ℕ → ℝ
  mediumStorm : H → Time → ℝ
  stormLoss : H → H → Time → ℝ
  channelStorm : Time → ℝ

/-- A value that is redrawn at the integer jumps of `count`. -/
def redrawn {α : Type} (count : Time → ℝ) (level : ℤ → α) (t : Time) : α :=
  level ⌊count t⌋

/-- Running maximum of `g` over blocks `b' ≤ b`, modeling a FIFO callback queue. -/
def fifoMax (g : ℕ → Time) (b : ℕ) : Time :=
  (Finset.range (b + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero b)) g

theorem le_fifoMax (g : ℕ → Time) (b : ℕ) : g b ≤ fifoMax g b :=
  Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_self b))

theorem fifoMax_mono (g : ℕ → Time) : Monotone (fifoMax g) := by
  intro a b hab
  unfold fifoMax
  refine Finset.sup'_le _ _ fun c hc => ?_
  exact Finset.le_sup' g (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hc)
    (Nat.succ_le_succ hab)))

theorem fifoMax_add_const (g : ℕ → Time) (c : ℝ) (b : ℕ) :
    fifoMax (fun b' => g b' + c) b = fifoMax g b + c := by
  unfold fifoMax
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun b' hb' => ?_
    exact add_le_add (Finset.le_sup' g hb') le_rfl
  · rw [← le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun b' hb' => ?_
    have h1 := Finset.le_sup' (fun k => g k + c) hb'
    linarith

theorem fifoMax_eq_of_mono {g : ℕ → Time} (hg : Monotone g) (b : ℕ) :
    fifoMax g b = g b := by
  refine le_antisymm ?_ (le_fifoMax g b)
  refine Finset.sup'_le _ _ fun b' hb' => ?_
  exact hg (Nat.le_of_lt_succ (Finset.mem_range.mp hb'))

namespace Draw

variable {m : Told H R} (d : Draw H R) (f : Member m)

/-- Instantaneous log-rate of host `h`'s clock at true time `t`. -/
def logRateAt (h : H) (t : Time) : ℝ :=
  d.logRate h + ∑ k ∈ Finset.range f.scales,
    smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) t

/-- Instantaneous log-rate of audio device `x`'s clock at true time `t`. -/
def deviceLogRateAt (x : Option (Fin R)) (t : Time) : ℝ :=
  d.deviceLogRate x + ∑ k ∈ Finset.range f.scales,
    smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) t

/-- Reading of host `h`'s clock at true time `t`. -/
def reading (h : H) (t : Time) : ℝ :=
  d.offset h + ∫ x in (0 : ℝ)..t, Real.exp (d.logRateAt f h x)

/-- Advance of audio device `x`'s clock from true time `0` to true time `t`. -/
def deviceReading (x : Option (Fin R)) (t : Time) : ℝ :=
  ∫ y in (0 : ℝ)..t, Real.exp (d.deviceLogRateAt f x y)

/-- Combined device timestamp report error on block `b` at true time `t`:
stationary correlated Gaussian error + bounded quantization error + sparse
per-block gross outlier jump. -/
def totalReportError (x : Option (Fin R)) (b : ℕ) (t : Time) : ℝ :=
  d.reportError x t + d.reportQuant x b + d.reportOutlier x b

/-- Shared outgoing TX jitter of host `i` at true time `u`. -/
def txJitter (i : H) (u : Time) : ℝ := redrawn (d.txJitterCount i) (d.txJitterLevel i) u

/-- Shared incoming RX jitter of host `j` at true time `u`. -/
def rxJitter (j : H) (u : Time) : ℝ := redrawn (d.rxJitterCount j) (d.rxJitterLevel j) u

/-- Redrawn own jitter of directed link `(i, j)` at true time `u`. -/
def jitter (i j : H) (u : Time) : ℝ := redrawn (d.jitterCount i j) (d.jitterLevel i j) u

/-- When a message sent by host `i` at `s` leaves host `i`'s program. -/
def leaves (i : H) (s : Time) : Time := s + GenerativeWorld.backlog (d.hostPaused i) s

/-- When a message from `i` to `j` sent at `s` is released onto link `(i, j)`. -/
def released (i j : H) (s : Time) : Time :=
  d.leaves i s + GenerativeWorld.backlog (d.linkPaused i j) (d.leaves i s)

/-- Time at which a message sent by host `i` at `s` accesses the shared
AP-frame wireless RF medium (shifted into the sender/AP reference frame by
`d.split i m.sender * f.roundTrip i m.sender`, preserving exact per-host gauge
symmetry and independent of the receiver `j`). -/
def channelTime (i : H) (s : Time) : Time :=
  d.leaves i s + d.split i m.sender * f.roundTrip i m.sender

/-- Whether the `q`-th message from `i` to `j` sent at `s` is dropped:
either link `(i, j)` is in a burst outage at release, or the packet suffers
an independent drop, or either host `i`'s shared-medium storm (at `d.leaves i s`)
or the shared AP-frame RF channel storm (at `d.channelTime f i s`) is active
simultaneously with a storm-gated burst loss on `(i, j)` at `d.leaves i s`. -/
def lost (i j : H) (s : Time) (q : ℕ) : Prop :=
  0 < GenerativeWorld.backlog (d.outage i j) (d.released i j s)
    ∨ (d.dropped i j q = true
      ∨ ((0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
          ∨ 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s))
        ∧ 0 < GenerativeWorld.backlog (d.stormLoss i j) (d.leaves i s)))

/-- When the `q`-th message from `i` to `j` sent at `s` arrives at host `j`'s
incoming interface, before host `j`'s shared RX jitter. During a host medium
storm (`0 < sb`) and/or a shared AP-frame RF channel storm (`0 < chb`), link
`(i, j)` incurs coupled contention backlog
`f.stormCoupling i j * sb + f.channelCoupling i j * chb` and scaled own-link
jitter `(1 + (if 0 < sb then f.stormJitterFactor i j else 0) + (if 0 < chb
then f.channelJitterFactor i j else 0)) * d.jitter i j rel`, while
`d.pktJitter i j q` remains unscaled. -/
def arrivesAtRx (i j : H) (s : Time) (q : ℕ) : Time :=
  let lv := d.leaves i s
  let rel := d.released i j s
  let sb := GenerativeWorld.backlog (d.mediumStorm i) lv
  let chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
  let jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
    + (if 0 < chb then f.channelJitterFactor i j else 0)
  rel + f.stormCoupling i j * sb + f.channelCoupling i j * chb
    + d.txJitter i lv + d.split i j * f.roundTrip i j
    + jScale * d.jitter i j rel + d.pktJitter i j q

/-- When the `q`-th message from `i` to `j` sent at `s` reaches host `j`'s kernel. -/
def reaches (i j : H) (s : Time) (q : ℕ) : Time :=
  d.arrivesAtRx f i j s q + d.rxJitter j (d.arrivesAtRx f i j s q)

/-- Simultaneous messages sent by host `i` at true time `s` to two receivers
`j₁` and `j₂` experience the exact same departure time `d.leaves i s` and
shared outgoing jitter `d.txJitter i (d.leaves i s)`, which cancel identically
in their arrival-time difference. -/
theorem reaches_sub_tx_cancel (i j₁ j₂ : H) (s : Time) (q₁ q₂ : ℕ) :
    let lv := d.leaves i s
    let sb := GenerativeWorld.backlog (d.mediumStorm i) lv
    let chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
    let s₁ := 1 + (if 0 < sb then f.stormJitterFactor i j₁ else 0)
      + (if 0 < chb then f.channelJitterFactor i j₁ else 0)
    let s₂ := 1 + (if 0 < sb then f.stormJitterFactor i j₂ else 0)
      + (if 0 < chb then f.channelJitterFactor i j₂ else 0)
    d.reaches f i j₁ s q₁ - d.reaches f i j₂ s q₂
      = (GenerativeWorld.backlog (d.linkPaused i j₁) lv
          + f.stormCoupling i j₁ * sb
          + f.channelCoupling i j₁ * chb
          + d.split i j₁ * f.roundTrip i j₁
          + s₁ * d.jitter i j₁ (d.released i j₁ s)
          + d.pktJitter i j₁ q₁
          + d.rxJitter j₁ (d.arrivesAtRx f i j₁ s q₁))
        - (GenerativeWorld.backlog (d.linkPaused i j₂) lv
          + f.stormCoupling i j₂ * sb
          + f.channelCoupling i j₂ * chb
          + d.split i j₂ * f.roundTrip i j₂
          + s₂ * d.jitter i j₂ (d.released i j₂ s)
          + d.pktJitter i j₂ q₂
          + d.rxJitter j₂ (d.arrivesAtRx f i j₂ s q₂)) := by
  unfold reaches arrivesAtRx released
  dsimp only
  ring

/-- When two receivers `j₁` and `j₂` share both host storm coupling
(`f.stormCoupling i j₁ = f.stormCoupling i j₂`) and shared-channel storm
coupling (`f.channelCoupling i j₁ = f.channelCoupling i j₂`), both the
host-local contention backlog `f.stormCoupling i j * sb` and the shared
AP-frame channel contention backlog `f.channelCoupling i j * chb` cancel
identically in their arrival-time difference. -/
theorem reaches_sub_shared_storm_cancel (i j₁ j₂ : H) (s : Time) (q₁ q₂ : ℕ)
    (hc : f.stormCoupling i j₁ = f.stormCoupling i j₂)
    (hcc : f.channelCoupling i j₁ = f.channelCoupling i j₂) :
    let lv := d.leaves i s
    let sb := GenerativeWorld.backlog (d.mediumStorm i) lv
    let chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
    let s₁ := 1 + (if 0 < sb then f.stormJitterFactor i j₁ else 0)
      + (if 0 < chb then f.channelJitterFactor i j₁ else 0)
    let s₂ := 1 + (if 0 < sb then f.stormJitterFactor i j₂ else 0)
      + (if 0 < chb then f.channelJitterFactor i j₂ else 0)
    d.reaches f i j₁ s q₁ - d.reaches f i j₂ s q₂
      = (GenerativeWorld.backlog (d.linkPaused i j₁) lv
          + d.split i j₁ * f.roundTrip i j₁
          + s₁ * d.jitter i j₁ (d.released i j₁ s)
          + d.pktJitter i j₁ q₁
          + d.rxJitter j₁ (d.arrivesAtRx f i j₁ s q₁))
        - (GenerativeWorld.backlog (d.linkPaused i j₂) lv
          + d.split i j₂ * f.roundTrip i j₂
          + s₂ * d.jitter i j₂ (d.released i j₂ s)
          + d.pktJitter i j₂ q₂
          + d.rxJitter j₂ (d.arrivesAtRx f i j₂ s q₂)) := by
  unfold reaches arrivesAtRx released
  dsimp only
  rw [hc, hcc]
  ring

/-- Kernel timestamp of the `q`-th message from `i` to `j` sent at `s`. -/
def stamp (i j : H) (s : Time) (q : ℕ) : ℝ := d.reading f j (d.reaches f i j s q)

/-- When host `j`'s userspace program handles the `q`-th message sent by `i` at `s`. -/
def observed (i j : H) (s : Time) (q : ℕ) : Time :=
  d.reaches f i j s q + GenerativeWorld.backlog (d.hostPaused j) (d.reaches f i j s q)

/-- Delivery outcome of the `q`-th message from `i` to `j` sent at `s`. -/
def delivery (i j : H) (s : Time) (q : ℕ) : Option Time := by
  classical
  exact if d.lost f i j s q then none else some (d.observed f i j s q)

end Draw

theorem backlog_nonneg (X : Time → ℝ) (t : Time) : 0 ≤ GenerativeWorld.backlog X t := by
  unfold GenerativeWorld.backlog
  by_cases hb : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
  · exact le_csSup hb ⟨t, le_rfl, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hb]

/-- Clocks and audio devices of world `w` built from draw `d` in member `f`. -/
structure Devices (m : Told H R) (f : Member m) (d : Draw H R) (w : World H R) : Prop where
  rate_eq : w.rate = m.rate
  sender_eq : w.sender = m.sender
  host_eq : w.host = m.host
  clock : ∀ h t, (w.clock h).read t = d.reading f h t
  capture_start : (w.clock w.sender).read (w.source.capture 0) = f.captureStart
  capture : ∀ n : ℕ,
    d.deviceReading f none (w.source.capture n) - d.deviceReading f none (w.source.capture 0)
      = (n : ℝ) / m.rate
  capture_first : ∀ b : ℕ, w.source.first b = b * m.devBlockSize none
  capture_handed : ∀ b : ℕ,
    let q := fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
      + d.deviceJitter none b') b
    w.source.handed b = q + GenerativeWorld.backlog (d.hostPaused w.sender) q
  capture_reported : ∀ b : ℕ,
    let q := fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
      + d.deviceJitter none b') b
    w.source.reported b
      = (w.clock w.sender).read (w.source.capture (w.source.first b))
        + d.totalReportError none b (w.source.capture (w.source.first b))
        + f.pauseReportBias none * GenerativeWorld.backlog (d.hostPaused w.sender) q
  capture_kept : ∀ b : ℕ, w.source.kept b = true ↔
    w.source.handed b < w.source.capture (w.source.first (b + m.captureBuffer))
  speaker_start : ∀ r : Fin R,
    (w.clock (w.host r)).read ((w.speaker r).out 0) = f.speakerStart (m.device r)
  speaker_out : ∀ (r : Fin R) (k : ℕ),
    d.deviceReading f (some (m.device r)) ((w.speaker r).out k)
        - d.deviceReading f (some (m.device r)) ((w.speaker r).out 0)
      = (k : ℝ) / m.rate
  speaker_first : ∀ (r : Fin R) (b : ℕ),
    (w.speaker r).first b = b * m.devBlockSize (some (m.device r))
  speaker_asked : ∀ (r : Fin R) (b : ℕ), ∃ ρ : ℕ → Time,
    (∀ b' ≤ b,
      d.deviceReading f (some (m.device r)) ((w.speaker r).out ((w.speaker r).first b'))
        - d.deviceReading f (some (m.device r)) (ρ b') = m.speakerLead r)
    ∧ let q := fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
      (w.speaker r).asked b = q + GenerativeWorld.backlog (d.hostPaused (w.host r)) q
  speaker_reported : ∀ (r : Fin R) (b : ℕ) (ρ : ℕ → Time),
    (∀ b' ≤ b,
      d.deviceReading f (some (m.device r)) ((w.speaker r).out ((w.speaker r).first b'))
        - d.deviceReading f (some (m.device r)) (ρ b') = m.speakerLead r) →
    let q := fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
    (w.speaker r).reported b
      = (w.clock (w.host r)).read ((w.speaker r).out ((w.speaker r).first b))
        + d.totalReportError (some (m.device r)) b ((w.speaker r).out ((w.speaker r).first b))
        + f.pauseReportBias (some (m.device r))
          * GenerativeWorld.backlog (d.hostPaused (w.host r)) q
  target_eq : ∀ n : ℕ, w.target n = m.targetLatency

/-- Compound-Poisson episode path (shared definition with `ProposedWorld`). -/
structure IsEpisodePath (rate : ℝ) (F : Measure ℝ) (X : Time → Ω → ℝ) (P : Measure Ω) :
    Prop where
  zero : ∀ ω, X 0 ω = 0
  monotone : ∀ ω, Monotone fun t => X t ω
  rightContinuous : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t
  increments : HasIndepIncrements X P
  law : ∀ s t, s ≤ t →
    HasLaw (fun ω => X t ω - X s ω)
      (GenerativeWorld.pauseLaw (Real.toNNReal (rate * (t - s))) F) P

/-- Law of an independent Bernoulli packet drop with probability `p`. -/
def dropLaw (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem dropLaw_true (p : ℝ) : dropLaw p {b | b = true} = ENNReal.ofReal p := by
  simp [dropLaw]

theorem dropLaw_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (dropLaw p) := by
  refine ⟨?_⟩
  simp only [dropLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

instance {m : Told H R} (f : Member m) (i j : H) : IsProbabilityMeasure (f.jitterLaw i j) :=
  f.jitterLaw_prob i j

instance {m : Told H R} (f : Member m) (h : H) : IsProbabilityMeasure (f.txJitterLaw h) :=
  f.txJitterLaw_prob h

instance {m : Told H R} (f : Member m) (h : H) : IsProbabilityMeasure (f.rxJitterLaw h) :=
  f.rxJitterLaw_prob h

instance {m : Told H R} (f : Member m) (i j : H) : IsProbabilityMeasure (f.pktJitterLaw i j) :=
  f.pktJitterLaw_prob i j

instance {m : Told H R} (f : Member m) (x : Option (Fin R)) :
    IsProbabilityMeasure (f.deviceJitterLaw x) :=
  f.deviceJitterLaw_prob x

instance {m : Told H R} (f : Member m) (x : Option (Fin R)) :
    IsProbabilityMeasure (f.reportOutlierLaw x) :=
  f.reportOutlierLaw_prob x

/-! ## Independent parts of a draw and the prior -/

/-- The twenty-four independent parts of a draw. -/
inductive Part (H : Type) (R : ℕ) where
  | split (z : {z : Sym2 H // ¬ z.IsDiag})
  | offset (h : H)
  | logRate (h : H)
  | wander (h : H) (k : ℕ)
  | deviceLogRate (x : Option (Fin R))
  | deviceWander (x : Option (Fin R)) (k : ℕ)
  | reportError (x : Option (Fin R))
  | deviceJitter (x : Option (Fin R))
  | jitterCount (i j : H)
  | jitterLevel (i j : H)
  | linkPaused (i j : H)
  | outage (i j : H)
  | dropped (i j : H) (q : ℕ)
  | hostPaused (h : H)
  | reportQuant (x : Option (Fin R))
  | reportOutlier (x : Option (Fin R))
  | txJitterCount (h : H)
  | txJitterLevel (h : H)
  | rxJitterCount (h : H)
  | rxJitterLevel (h : H)
  | pktJitter (i j : H)
  | mediumStorm (h : H)
  | stormLoss (i j : H)
  | channelStorm

abbrev Part.Val : Part H R → Type
  | .split _ => ℝ
  | .offset _ => ℝ
  | .logRate _ => ℝ
  | .wander _ _ => Time → ℝ
  | .deviceLogRate _ => ℝ
  | .deviceWander _ _ => Time → ℝ
  | .reportError _ => Time → ℝ
  | .deviceJitter _ => ℕ → ℝ
  | .jitterCount _ _ => Time → ℝ
  | .jitterLevel _ _ => ℤ → ℝ
  | .linkPaused _ _ => Time → ℝ
  | .outage _ _ => Time → ℝ
  | .dropped _ _ _ => Bool
  | .hostPaused _ => Time → ℝ
  | .reportQuant _ => ℕ → ℝ
  | .reportOutlier _ => ℕ → ℝ
  | .txJitterCount _ => Time → ℝ
  | .txJitterLevel _ => ℤ → ℝ
  | .rxJitterCount _ => Time → ℝ
  | .rxJitterLevel _ => ℤ → ℝ
  | .pktJitter _ _ => ℕ → ℝ
  | .mediumStorm _ => Time → ℝ
  | .stormLoss _ _ => Time → ℝ
  | .channelStorm => Time → ℝ

instance (p : Part H R) : MeasurableSpace p.Val := by
  cases p
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace (ℕ → ℝ))
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace (ℤ → ℝ))
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace Bool)
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace (ℕ → ℝ))
  · exact inferInstanceAs (MeasurableSpace (ℕ → ℝ))
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace (ℤ → ℝ))
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace (ℤ → ℝ))
  · exact inferInstanceAs (MeasurableSpace (ℕ → ℝ))
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))
  · exact inferInstanceAs (MeasurableSpace (Time → ℝ))

def Draw.part (d : Draw H R) (o : GenerativeWorld.Orientation H) : (p : Part H R) → p.Val
  | .split z => d.split (o z).1.1 (o z).1.2
  | .offset h => d.offset h
  | .logRate h => d.logRate h
  | .wander h k => d.wander h k
  | .deviceLogRate x => d.deviceLogRate x
  | .deviceWander x k => d.deviceWander x k
  | .reportError x => d.reportError x
  | .deviceJitter x => d.deviceJitter x
  | .jitterCount i j => d.jitterCount i j
  | .jitterLevel i j => d.jitterLevel i j
  | .linkPaused i j => d.linkPaused i j
  | .outage i j => d.outage i j
  | .dropped i j q => d.dropped i j q
  | .hostPaused h => d.hostPaused h
  | .reportQuant x => d.reportQuant x
  | .reportOutlier x => d.reportOutlier x
  | .txJitterCount h => d.txJitterCount h
  | .txJitterLevel h => d.txJitterLevel h
  | .rxJitterCount h => d.rxJitterCount h
  | .rxJitterLevel h => d.rxJitterLevel h
  | .pktJitter i j => d.pktJitter i j
  | .mediumStorm h => d.mediumStorm h
  | .stormLoss i j => d.stormLoss i j
  | .channelStorm => d.channelStorm

/-- **The prior of the streaming model.** -/
structure Prior (m : Told H R) (f : Member m) (P : Measure Ω) (D : Ω → Draw H R) : Prop where
  prob : IsProbabilityMeasure P
  split_swap : ∀ ω i j, (D ω).split i j + (D ω).split j i = 1
  split_mem : ∀ ω i j, (D ω).split i j ∈ Set.Ioo (0 : ℝ) 1
  split_law : ∀ i j, i ≠ j →
    HasLaw (fun ω => (D ω).split i j) (betaMeasure (m.pairShape i j) (m.pairShape i j)) P
  offset_law : ∀ h, MeasureTheory.pdf.IsUniform (fun ω => (D ω).offset h)
    (Set.Icc (-f.offsetRange) f.offsetRange) P
  logRate_law : ∀ h, HasLaw (fun ω => (D ω).logRate h) (rateLaw f.rateSpread) P
  logRate_mem : ∀ ω h, (D ω).logRate h ∈ Set.Icc (-f.rateSpread) f.rateSpread
  wander_gaussian : ∀ h k, IsGaussianProcess (fun t ω => (D ω).wander h k t) P
  wander_mean : ∀ h k t, ∫ ω, (D ω).wander h k t ∂P = 0
  wander_covariance : ∀ h k s t,
    cov[fun ω => (D ω).wander h k s, fun ω => (D ω).wander h k t; P]
      = Real.exp (-|s - t| / f.wanderTime h k)
  wander_continuous : ∀ ω h k, Continuous ((D ω).wander h k)
  deviceLogRate_law : ∀ x, HasLaw (fun ω => (D ω).deviceLogRate x) (rateLaw f.rateSpread) P
  deviceLogRate_mem : ∀ ω x, (D ω).deviceLogRate x ∈ Set.Icc (-f.rateSpread) f.rateSpread
  deviceWander_gaussian : ∀ x k, IsGaussianProcess (fun t ω => (D ω).deviceWander x k t) P
  deviceWander_mean : ∀ x k t, ∫ ω, (D ω).deviceWander x k t ∂P = 0
  deviceWander_covariance : ∀ x k s t,
    cov[fun ω => (D ω).deviceWander x k s, fun ω => (D ω).deviceWander x k t; P]
      = Real.exp (-|s - t| / f.deviceWanderTime x k)
  deviceWander_continuous : ∀ ω x k, Continuous ((D ω).deviceWander x k)
  reportError_gaussian : ∀ x, IsGaussianProcess (fun t ω => (D ω).reportError x t) P
  reportError_mean : ∀ x t, ∫ ω, (D ω).reportError x t ∂P = 0
  reportError_covariance : ∀ x s t,
    cov[fun ω => (D ω).reportError x s, fun ω => (D ω).reportError x t; P]
      = f.reportSize x ^ 2 * Real.exp (-|s - t| / f.reportTime x)
  reportError_continuous : ∀ ω x, Continuous ((D ω).reportError x)
  reportQuant_law : ∀ x,
    HasLaw (fun ω => (D ω).reportQuant x)
      (Measure.infinitePi fun _ : ℕ => rateLaw (m.reportQuantum x / 2)) P
  reportQuant_mem : ∀ ω x b,
    (D ω).reportQuant x b ∈ Set.Icc (-(m.reportQuantum x / 2)) (m.reportQuantum x / 2)
  reportOutlier_law : ∀ x,
    HasLaw (fun ω => (D ω).reportOutlier x)
      (Measure.infinitePi fun _ : ℕ => outlierLaw (f.reportOutlierRate x) (f.reportOutlierLaw x)) P
  deviceJitter_law : ∀ x,
    HasLaw (fun ω => (D ω).deviceJitter x) (Measure.infinitePi fun _ : ℕ => f.deviceJitterLaw x) P
  deviceJitter_nonneg : ∀ ω x b, 0 ≤ (D ω).deviceJitter x b
  txJitterCount_law : ∀ h,
    IsEpisodePath (f.txJitterRate h) (Measure.dirac 1) (fun t ω => (D ω).txJitterCount h t) P
  txJitterLevel_law : ∀ h,
    HasLaw (fun ω => (D ω).txJitterLevel h) (Measure.infinitePi fun _ : ℤ => f.txJitterLaw h) P
  txJitterLevel_nonneg : ∀ ω h n, 0 ≤ (D ω).txJitterLevel h n
  rxJitterCount_law : ∀ h,
    IsEpisodePath (f.rxJitterRate h) (Measure.dirac 1) (fun t ω => (D ω).rxJitterCount h t) P
  rxJitterLevel_law : ∀ h,
    HasLaw (fun ω => (D ω).rxJitterLevel h) (Measure.infinitePi fun _ : ℤ => f.rxJitterLaw h) P
  rxJitterLevel_nonneg : ∀ ω h n, 0 ≤ (D ω).rxJitterLevel h n
  pktJitter_law : ∀ i j,
    HasLaw (fun ω => (D ω).pktJitter i j) (Measure.infinitePi fun _ : ℕ => f.pktJitterLaw i j) P
  pktJitter_nonneg : ∀ ω i j q, 0 ≤ (D ω).pktJitter i j q
  jitterCount_law : ∀ i j,
    IsEpisodePath (f.jitterRate i j) (Measure.dirac 1) (fun t ω => (D ω).jitterCount i j t) P
  jitterLevel_law : ∀ i j,
    HasLaw (fun ω => (D ω).jitterLevel i j) (Measure.infinitePi fun _ : ℤ => f.jitterLaw i j) P
  jitterLevel_nonneg : ∀ ω i j n, 0 ≤ (D ω).jitterLevel i j n
  linkPaused_law : ∀ i j,
    IsEpisodePath (f.linkPauseRate i j) (f.linkPauseLength i j)
      (fun t ω => (D ω).linkPaused i j t) P
  outage_law : ∀ i j,
    IsEpisodePath (f.outageRate i j) (f.outageLength i j) (fun t ω => (D ω).outage i j t) P
  dropped_law : ∀ i j q,
    HasLaw (fun ω => (D ω).dropped i j q) (dropLaw (f.lossProbability i j)) P
  hostPaused_law : ∀ h,
    IsEpisodePath (f.hostPauseRate h) (f.hostPauseLength h) (fun t ω => (D ω).hostPaused h t) P
  mediumStorm_law : ∀ h,
    IsEpisodePath (f.stormRate h) (f.stormLaw h) (fun t ω => (D ω).mediumStorm h t) P
  stormLoss_law : ∀ i j,
    IsEpisodePath (f.stormLossRate i j) (f.stormLossLaw i j) (fun t ω => (D ω).stormLoss i j t) P
  channelStorm_law :
    IsEpisodePath f.channelStormRate f.channelStormLaw (fun t ω => (D ω).channelStorm t) P
  independent : ∀ o : GenerativeWorld.Orientation H, iIndepFun (fun p ω => (D ω).part o p) P

/-- **The world `w` is built from draw `d` in member `f`.** -/
structure Builds (m : Told H R) (f : Member m) (d : Draw H R) (w : World H R) : Prop
    extends Devices m f d w where
  deliver : ∀ i j s q, w.network.deliver i j s q = d.delivery f i j s q
  reach : ∀ i j s q, w.network.reach i j s q = d.reaches f i j s q

/-- The first fourteen fields of `Draw H R`, packaged as a tuple for measurability. -/
abbrev DrawCore (H : Type) (R : ℕ) :=
  (H → H → ℝ) × (H → ℝ) × (H → ℝ) × (H → ℕ → Time → ℝ) ×
  (Option (Fin R) → ℝ) × (Option (Fin R) → ℕ → Time → ℝ) ×
  (Option (Fin R) → Time → ℝ) × (Option (Fin R) → ℕ → ℝ) ×
  (H → H → Time → ℝ) × (H → H → ℤ → ℝ) × (H → H → Time → ℝ) ×
  (H → H → Time → ℝ) × (H → H → ℕ → Bool) × (H → Time → ℝ)

/-- The ten extended fields of `Draw H R` (report quantization/outliers,
TX/RX/per-packet jitter, and host/link/shared-channel storm paths), packaged
as a tuple for measurability. -/
abbrev DrawExt (H : Type) (R : ℕ) :=
  (Option (Fin R) → ℕ → ℝ) × (Option (Fin R) → ℕ → ℝ) ×
  (H → Time → ℝ) × (H → ℤ → ℝ) × (H → Time → ℝ) × (H → ℤ → ℝ) ×
  (H → H → ℕ → ℝ) × (H → Time → ℝ) × (H → H → Time → ℝ) × (Time → ℝ)

def Draw.toCore (d : Draw H R) : DrawCore H R :=
  (d.split, d.offset, d.logRate, d.wander, d.deviceLogRate, d.deviceWander, d.reportError,
    d.deviceJitter, d.jitterCount, d.jitterLevel, d.linkPaused, d.outage, d.dropped,
    d.hostPaused)

def Draw.toExt (d : Draw H R) : DrawExt H R :=
  (d.reportQuant, d.reportOutlier, d.txJitterCount, d.txJitterLevel,
    d.rxJitterCount, d.rxJitterLevel, d.pktJitter, d.mediumStorm, d.stormLoss,
    d.channelStorm)

instance : MeasurableSpace (Draw H R) :=
  MeasurableSpace.comap (Draw.toCore (H := H) (R := R)) inferInstance
    ⊔ MeasurableSpace.comap (Draw.toExt (H := H) (R := R)) inferInstance

/-- A random world belongs to member `f` of the streaming model. -/
def Holds (m : Told H R) (f : Member m) (P : Measure Ω) (world : Ω → World H R) : Prop :=
  ∃ D : Ω → Draw H R, Prior m f P D ∧ ∀ ω, Builds m f (D ω) (world ω)

/-- The family of laws of the streaming model. -/
def laws (m : Told H R) : Member m → RandomWorlds H R :=
  fun f _ _ P world => Holds m f P world

/-- A property of the world holds almost surely in member `f`. -/
def AlmostSurely (m : Told H R) (f : Member m) (p : World H R → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R) (world : Ω → World H R),
    Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) → ∀ᵐ ω ∂P, p (world ω)

/-- Solutions whose cost is a measurable function of the draw in member `f`. -/
def measurableCost [DecidableEq H] (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (c : Weights) : SolutionClass H R :=
  fun _ τ => ∃ F : Draw H R → ℝ≥0∞, Measurable F ∧
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
      (world : Ω' → World H R),
      Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
        ∀ᵐ ω ∂P, τ.cost (world ω) lookahead c = F (D ω)

/-- Solutions whose playback at each output sample is a measurable function of
the draw in member `f`. -/
def measurablePlays [DecidableEq H] (m : Told H R) (f : Member m) (lookahead : ℕ+) :
    SolutionClass H R :=
  fun _ τ => ∃ (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ),
    (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
      (world : Ω' → World H R),
      Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
        ∀ r k, ∀ᵐ ω ∂P, ∀ x : ℝ,
          τ.plays (world ω) lookahead r k = some x ↔ D ω ∈ S r k ∧ G r k (D ω) = x

/-- **The compared class of solutions at member `f`**: measurable cost and
playback, step bound `u`, network budget `(m.messages, m.frames)`, and direct
audio-frame delivery on sender links (with completely unrestricted peer-to-peer
control and timing messages). -/
structure Compared [DecidableEq H] (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (Msg : Type) (τ : Solution H R Msg) : Prop where
  measurable : measurableCost m f lookahead c Msg τ
  playsMeasurable : measurablePlays m f lookahead Msg τ
  withinStep : AlmostSurely m f fun w => τ.WithinStep w lookahead u
  withinBudget : AlmostSurely m f fun w => τ.WithinBudget w lookahead m.messages m.frames
  carriesFrames : τ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender

/-- **Optimality under the streaming model.** -/
def OptimalWithin [DecidableEq H] (m : Told H R)
    (allowed : Member m → SolutionClass H R) (lookahead : ℕ+) (c : Weights)
    (ε : Member m → ℝ≥0∞) {Msg : Type} (σ : Solution H R Msg) : Prop :=
  Unisono.Spec.OptimalWithin (laws m) allowed lookahead c ε σ

/-! ## Clustered compound-Poisson bursts as first-class members -/

/-- A geometric cluster burst law: each burst consists of `N ~ Geometric(p)`
(`N ≥ 1`, mean `1 / p`) independent positive sub-episodes drawn from `G`, with
zero deterministic periodic cycles. -/
structure ClusteredBurstLaw where
  /-- Probability that the current sub-episode ends the cluster (`0 < stopProb ≤ 1`). -/
  stopProb : ℝ
  stopProb_pos : 0 < stopProb
  stopProb_le_one : stopProb ≤ 1
  /-- Law of each positive finite-mean sub-episode duration. -/
  subLaw : Measure ℝ
  subLaw_prob : IsProbabilityMeasure subLaw
  subLaw_pos : subLaw (Set.Iic 0) = 0
  subLaw_mean : Integrable (fun x : ℝ => x) subLaw

/-- The measure of a geometric cluster burst duration:
`∑_{n=0}^∞ p (1 - p)^n · subLaw^{*(n+1)}`. -/
def ClusteredBurstLaw.measure (b : ClusteredBurstLaw) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    ENNReal.ofReal (b.stopProb * (1 - b.stopProb) ^ n) • GenerativeWorld.sumLaw b.subLaw (n + 1)

private theorem sumLaw_Iic_zero {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Iic 0) = 0) : ∀ n : ℕ, GenerativeWorld.sumLaw G (n + 1) (Set.Iic 0) = 0
  | 0 => by
    simp only [GenerativeWorld.sumLaw, Measure.dirac_zero_conv]
    exact hG
  | n + 1 => by
    have ih := sumLaw_Iic_zero hG n
    have _ : IsProbabilityMeasure (GenerativeWorld.sumLaw G (n + 1)) :=
      GenerativeWorld.sumLaw_prob G (n + 1)
    change ((GenerativeWorld.sumLaw G (n + 1)).prod G).map (fun p : ℝ × ℝ => p.1 + p.2)
      (Set.Iic 0) = 0
    have hadd_m : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    rw [Measure.map_apply hadd_m measurableSet_Iic]
    have hsub : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic 0
        ⊆ (Set.Iic (0 : ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic (0 : ℝ)) := by
      intro ⟨x, y⟩ hxy
      simp only [Set.mem_preimage, Set.mem_Iic] at hxy
      by_cases hx : x ≤ 0
      · exact Or.inl ⟨hx, trivial⟩
      · exact Or.inr ⟨trivial, show y ≤ 0 by linarith⟩
    refine measure_mono_null hsub ?_
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, ih, zero_mul]
    · rw [Measure.prod_prod, hG, mul_zero]

private theorem sumLaw_Iio_zero {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Iic 0) = 0) : ∀ n : ℕ, GenerativeWorld.sumLaw G n (Set.Iio 0) = 0
  | 0 => by simp [GenerativeWorld.sumLaw]
  | n + 1 => measure_mono_null Set.Iio_subset_Iic_self (sumLaw_Iic_zero hG n)

private theorem lintegral_sumLaw {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Iic 0) = 0) :
    ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal x ∂(GenerativeWorld.sumLaw G n)
      = (n : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal x ∂G
  | 0 => by simp [GenerativeWorld.sumLaw]
  | n + 1 => by
    have ih := lintegral_sumLaw hG n
    have _ : IsProbabilityMeasure (GenerativeWorld.sumLaw G n) :=
      GenerativeWorld.sumLaw_prob G n
    change ∫⁻ x, ENNReal.ofReal x
        ∂(((GenerativeWorld.sumLaw G n).prod G).map (fun p : ℝ × ℝ => p.1 + p.2)) = _
    have hadd_m : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    rw [lintegral_map ENNReal.measurable_ofReal hadd_m]
    have hae : ∀ᵐ p : ℝ × ℝ ∂((GenerativeWorld.sumLaw G n).prod G),
        ENNReal.ofReal (p.1 + p.2) = ENNReal.ofReal p.1 + ENNReal.ofReal p.2 := by
      have hx : ∀ᵐ x ∂(GenerativeWorld.sumLaw G n), 0 ≤ x := by
        rw [ae_iff]
        have : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
        rw [this]
        exact sumLaw_Iio_zero hG n
      have hy : ∀ᵐ y ∂G, 0 ≤ y := by
        rw [ae_iff]
        have : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by ext y; simp
        rw [this]
        exact measure_mono_null Set.Iio_subset_Iic_self hG
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
        Measure.quasiMeasurePreserving_snd.ae hy] with p hp1 hp2
      exact ENNReal.ofReal_add hp1 hp2
    rw [lintegral_congr_ae hae,
      lintegral_add_left (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1),
      lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).aemeasurable,
      lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.2).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one, ih]
    push_cast
    ring

private theorem tsum_geom_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' n : ℕ, ENNReal.ofReal (p * (1 - p) ^ n) = 1 := by
  have h1p0 : 0 ≤ 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hsum : HasSum (fun n : ℕ => p * (1 - p) ^ n) 1 := by
    have hg := (hasSum_geometric_of_lt_one h1p0 h1p1).mul_left p
    have heq : p * (1 - (1 - p))⁻¹ = 1 := by field_simp [hp0.ne']; ring
    rwa [heq] at hg
  have hnn : ∀ n : ℕ, 0 ≤ p * (1 - p) ^ n := fun n => mul_nonneg hp0.le (pow_nonneg h1p0 n)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

private theorem tsum_geom_succ_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' n : ℕ, ENNReal.ofReal (p * (1 - p) ^ n) * ((n + 1 : ℕ) : ℝ≥0∞)
      = ENNReal.ofReal (1 / p) := by
  have h1p0 : 0 ≤ 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hnorm : ‖(1 - p : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg h1p0]; exact h1p1
  have hbase : HasSum (fun n : ℕ => (n : ℝ) * (1 - p) ^ n) ((1 - p) / (1 - (1 - p)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hgeom : HasSum (fun n : ℕ => (1 - p) ^ n) (1 - (1 - p))⁻¹ :=
    hasSum_geometric_of_lt_one h1p0 h1p1
  have hadd : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (1 - p) ^ n)
      ((1 - p) / (1 - (1 - p)) ^ 2 + (1 - (1 - p))⁻¹) := by
    convert hbase.add hgeom using 1
    ext n; push_cast; ring
  have hmul : HasSum (fun n : ℕ => p * (1 - p) ^ n * ((n + 1 : ℕ) : ℝ)) (1 / p) := by
    convert hadd.mul_left p using 1
    · ext n; ring
    · field_simp [hp0.ne']; ring
  have hnn : ∀ n : ℕ, 0 ≤ p * (1 - p) ^ n * ((n + 1 : ℕ) : ℝ) := fun n =>
    mul_nonneg (mul_nonneg hp0.le (pow_nonneg h1p0 n)) (Nat.cast_nonneg _)
  have hconv : (fun n : ℕ => ENNReal.ofReal (p * (1 - p) ^ n) * ((n + 1 : ℕ) : ℝ≥0∞))
      = fun n : ℕ => ENNReal.ofReal (p * (1 - p) ^ n * ((n + 1 : ℕ) : ℝ)) := by
    ext n
    rw [ENNReal.ofReal_mul (mul_nonneg hp0.le (pow_nonneg h1p0 n)), ENNReal.ofReal_natCast]
  rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg hnn hmul.summable, hmul.tsum_eq]

/-- Every `ClusteredBurstLaw` is a probability measure. -/
theorem ClusteredBurstLaw.isProbabilityMeasure (b : ClusteredBurstLaw) :
    IsProbabilityMeasure b.measure := by
  have _ := b.subLaw_prob
  refine ⟨?_⟩
  rw [ClusteredBurstLaw.measure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul]
  have h1 : ∀ n : ℕ, GenerativeWorld.sumLaw b.subLaw (n + 1) Set.univ = 1 := fun n => by
    have _ := GenerativeWorld.sumLaw_prob b.subLaw (n + 1)
    exact measure_univ
  simp_rw [h1, mul_one]
  exact tsum_geom_prob b.stopProb_pos b.stopProb_le_one

/-- Every `ClusteredBurstLaw` is supported strictly on `(0, ∞)`. -/
theorem ClusteredBurstLaw.measure_Iic_zero (b : ClusteredBurstLaw) :
    b.measure (Set.Iic 0) = 0 := by
  have _ := b.subLaw_prob
  rw [ClusteredBurstLaw.measure, Measure.sum_apply _ measurableSet_Iic]
  refine tsum_eq_zero_iff.mpr fun n => ?_
  simp only [smul_apply, smul_eq_mul, sumLaw_Iic_zero b.subLaw_pos n, mul_zero]

/-- Wald's identity for `ClusteredBurstLaw`: the mean cluster duration equals
`(∫ x, x ∂b.subLaw) / b.stopProb`, and `id` is integrable. -/
theorem ClusteredBurstLaw.lintegral_ofReal (b : ClusteredBurstLaw) :
    ∫⁻ x, ENNReal.ofReal x ∂b.measure
      = ENNReal.ofReal ((∫ x, x ∂b.subLaw) / b.stopProb) := by
  have _ := b.subLaw_prob
  have hsub_nn : ∀ᵐ x ∂b.subLaw, 0 ≤ x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [this]
    exact measure_mono_null Set.Iio_subset_Iic_self b.subLaw_pos
  have hsub_int : ∫⁻ x, ENNReal.ofReal x ∂b.subLaw = ENNReal.ofReal (∫ x, x ∂b.subLaw) :=
    (ofReal_integral_eq_lintegral_ofReal b.subLaw_mean hsub_nn).symm
  have hsub_mean_nn : 0 ≤ ∫ x, x ∂b.subLaw := integral_nonneg_of_ae hsub_nn
  rw [ClusteredBurstLaw.measure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_sumLaw b.subLaw_pos, ← mul_assoc]
  rw [ENNReal.tsum_mul_right, tsum_geom_succ_prob b.stopProb_pos b.stopProb_le_one, hsub_int,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one b.stopProb_pos.le)]
  congr 1
  ring

theorem ClusteredBurstLaw.integrable (b : ClusteredBurstLaw) :
    Integrable (fun x : ℝ => x) b.measure := by
  have hnn : ∀ᵐ x ∂b.measure, 0 ≤ x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [this]
    exact measure_mono_null Set.Iio_subset_Iic_self b.measure_Iic_zero
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∀ᵐ x ∂b.measure, ‖x‖ₑ = ENNReal.ofReal x := by
    filter_upwards [hnn] with x hx
    rw [Real.eNorm_eq_ofReal hx]
  rw [lintegral_congr_ae heq, b.lintegral_ofReal]
  exact ENNReal.ofReal_lt_top

theorem ClusteredBurstLaw.integral_eq (b : ClusteredBurstLaw) :
    ∫ x, x ∂b.measure = (∫ x, x ∂b.subLaw) / b.stopProb := by
  have _ := b.subLaw_prob
  have hnn : ∀ᵐ x ∂b.measure, 0 ≤ x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [this]
    exact measure_mono_null Set.Iio_subset_Iic_self b.measure_Iic_zero
  have hsub_nn : ∀ᵐ x ∂b.subLaw, 0 ≤ x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [this]
    exact measure_mono_null Set.Iio_subset_Iic_self b.subLaw_pos
  have hsub_mean_nn : 0 ≤ ∫ x, x ∂b.subLaw := integral_nonneg_of_ae hsub_nn
  have h := ofReal_integral_eq_lintegral_ofReal b.integrable hnn
  rw [b.lintegral_ofReal] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
    (div_nonneg hsub_mean_nn b.stopProb_pos.le)).mp h

/-- Any compound-Poisson geometric cluster burst law `b` (with load
`rate * ((∫ x, x ∂b.subLaw) / b.stopProb) < 1`) can directly replace the link
pause law of any member `f : Member m`, demonstrating that clustered bursts are
first-class members of `StreamingWorld`. -/
def Member.withClusteredLinkPause {m : Told H R} (f : Member m)
    (rate : H → H → ℝ) (hrate : ∀ i j, 0 ≤ rate i j)
    (b : H → H → ClusteredBurstLaw)
    (hload : ∀ i j, rate i j * ((∫ x, x ∂(b i j).subLaw) / (b i j).stopProb) < 1) :
    Member m :=
  { f with
    linkPauseRate := rate
    linkPauseRate_nonneg := hrate
    linkPauseLength := fun i j => (b i j).measure
    linkPauseLength_prob := fun i j => (b i j).isProbabilityMeasure
    linkPauseLength_pos := fun i j => (b i j).measure_Iic_zero
    linkPauseLength_mean := fun i j => (b i j).integrable
    linkLoad_lt_one := fun i j => by rw [(b i j).integral_eq]; exact hload i j }

/-- Same for clustered compound-Poisson burst outages. -/
def Member.withClusteredOutage {m : Told H R} (f : Member m)
    (rate : H → H → ℝ) (hrate : ∀ i j, 0 ≤ rate i j)
    (b : H → H → ClusteredBurstLaw)
    (hload : ∀ i j, rate i j * ((∫ x, x ∂(b i j).subLaw) / (b i j).stopProb) < 1) :
    Member m :=
  { f with
    outageRate := rate
    outageRate_nonneg := hrate
    outageLength := fun i j => (b i j).measure
    outageLength_prob := fun i j => (b i j).isProbabilityMeasure
    outageLength_pos := fun i j => (b i j).measure_Iic_zero
    outageLength_mean := fun i j => (b i j).integrable
    outageLoad_lt_one := fun i j => by rw [(b i j).integral_eq]; exact hload i j }

/-- Same for clustered compound-Poisson host scheduling pauses. -/
def Member.withClusteredHostPause {m : Told H R} (f : Member m)
    (rate : H → ℝ) (hrate : ∀ h, 0 ≤ rate h)
    (b : H → ClusteredBurstLaw)
    (hload : ∀ h, rate h * ((∫ x, x ∂(b h).subLaw) / (b h).stopProb) < 1) :
    Member m :=
  { f with
    hostPauseRate := rate
    hostPauseRate_nonneg := hrate
    hostPauseLength := fun h => (b h).measure
    hostPauseLength_prob := fun h => (b h).isProbabilityMeasure
    hostPauseLength_pos := fun h => (b h).measure_Iic_zero
    hostPauseLength_mean := fun h => (b h).integrable
    hostLoad_lt_one := fun h => by rw [(b h).integral_eq]; exact hload h }

end Unisono.Spec.StreamingWorld
