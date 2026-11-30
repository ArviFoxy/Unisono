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
# The end-to-end streaming model

A realistic generative model of multi-room audio streaming over wired and
wireless networks, covering estimation and control end to end.

## What the model includes

* **Network propagation and irreducible asymmetry.** Each unordered pair of
  distinct hosts has an unknown least round-trip time `roundTrip i j > 0`
  (part of the member, learned by probing). Its directional split
  `split i j ∈ (0, 1)`, with `split i j + split j i = 1`, is drawn from
  `Beta(shape, shape)` independently across pairs.
* **Redrawn link jitter.** Each directed link has jitter redrawn at the
  instants of a Poisson process of rate `jitterRate i j > 0` from an
  arbitrary nonnegative finite-mean law `jitterLaw i j` with positive mass
  arbitrarily close to zero. Messages released close together share jitter.
* **Link pauses (FIFO) and link outages (burst drops).** Each directed link
  suffers compound-Poisson FIFO queueing stalls (`linkPaused`) and burst drop
  outages (`outage`), each with arbitrary positive finite-mean length laws
  and load strictly below one.
* **Independent single-packet drops.** Each directed link independently drops
  each packet with probability `lossProbability i j ∈ [0, 1)`.
* **Host pauses and kernel timestamps.** Each host suffers compound-Poisson
  scheduling pauses (`hostPaused`, load `< 1`) shared across all its links
  and audio devices. Incoming messages are stamped by the kernel at
  `reaches` before the receiving host's pause backlog (`observed`).
* **Device callback jitter.** Each physical audio device (capture `none`,
  playback `some (device r)`) suffers i.i.d. nonnegative finite-mean callback
  handling jitter (`deviceJitter`) delivered in FIFO block order.
* **Bounded multi-scale smooth clock wander.** Every host clock and audio
  device oscillator has a uniform mean log-rate in `[-rateSpread, rateSpread]`
  plus a sum of `scales` independent $C^1$-smooth bounded bands
  `smoothBand ν ϑ Z`, obtained by time-averaging `tanh` of a unit-variance
  stationary Gaussian Ornstein-Uhlenbeck process `Z` over its correlation
  time `ϑ`. The total log-rate excursion is bounded by the told physical
  oscillator tolerance `clockTolerance ≥ 0`, so every clock rate stays in
  `[exp (-clockTolerance), exp clockTolerance]`: `WithinBudget` and
  `WithinStep` are physically achievable and roughness stays finite at every
  sample rate.
* **Correlated device report errors.** Each audio device's hardware timestamp
  reports carry a stationary Gaussian error (`reportError`).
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
  have h2 : |Real.sinh x| < |Real.cosh x| := by nlinarith [abs_nonneg (Real.sinh x), abs_nonneg (Real.cosh x)]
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

/-! ## Law of a bounded uniform mean log-rate -/

/-- The law of a clock's mean log-rate: uniform on `[-spread, spread]` when
`spread > 0`, and point mass at `0` when `spread = 0`. -/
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

/-! ## What a solution is told, and the members of the model -/

/-- What a solution is told: the topology, nominal audio settings, link-split
shape, physical clock-rate tolerance, and per-second per-link network budget. -/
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

/-- One member of the streaming model: the unknown network, host, device and
oscillator parameters that a solution is not told and must learn online. -/
structure Member (m : Told H R) where
  /-- Least round-trip time between two hosts, in seconds. -/
  roundTrip : H → H → ℝ
  roundTrip_pos : ∀ i j, 0 < roundTrip i j
  roundTrip_symm : ∀ i j, roundTrip i j = roundTrip j i
  /-- Poisson redraw rate of link jitter, in s⁻¹. -/
  jitterRate : H → H → ℝ
  jitterRate_pos : ∀ i j, 0 < jitterRate i j
  /-- Law of the redrawn jitter on link `(i, j)`, in seconds. -/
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
  /-- Correlation window of band `k` of audio device `x`'s clock wander. -/
  deviceWanderTime : Option (Fin R) → ℕ → ℝ
  deviceWanderTime_pos : ∀ x k, 0 < deviceWanderTime x k
  /-- Every host clock stays within the told physical tolerance. -/
  hostClock_within_tolerance : ∀ h,
    rateSpread + ∑ k ∈ Finset.range scales, wanderSize h k ≤ m.clockTolerance
  /-- Every audio-device clock stays within the told physical tolerance. -/
  deviceClock_within_tolerance : ∀ x,
    rateSpread + ∑ k ∈ Finset.range scales, deviceWanderSize x k ≤ m.clockTolerance
  /-- Standard deviation of the Gaussian report error of audio device `x`. -/
  reportSize : Option (Fin R) → ℝ
  reportSize_nonneg : ∀ x, 0 ≤ reportSize x
  /-- Correlation time of the report error of audio device `x`. -/
  reportTime : Option (Fin R) → ℝ
  reportTime_pos : ∀ x, 0 < reportTime x
  /-- Half-width of the uniform prior on host clock offsets. -/
  offsetRange : ℝ
  offsetRange_pos : 0 < offsetRange
  /-- Reading of the sender's clock when frame zero is captured. -/
  captureStart : ℝ
  /-- Reading of its host's clock when output sample zero of each device leaves. -/
  speakerStart : Fin R → ℝ

/-- Maximum frequency-drift rate (Lipschitz constant of log-rate) of host `h`. -/
def Member.hostDrift {m : Told H R} (f : Member m) (h : H) : ℝ :=
  ∑ k ∈ Finset.range f.scales, 2 * f.wanderSize h k / f.wanderTime h k

/-- Maximum frequency-drift rate (Lipschitz constant of log-rate) of audio
device `x`. -/
def Member.deviceDrift {m : Told H R} (f : Member m) (x : Option (Fin R)) : ℝ :=
  ∑ k ∈ Finset.range f.scales, 2 * f.deviceWanderSize x k / f.deviceWanderTime x k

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

/-- Redrawn jitter of link `(i, j)` at true time `u`. -/
def jitter (i j : H) (u : Time) : ℝ := redrawn (d.jitterCount i j) (d.jitterLevel i j) u

/-- When a message sent by host `i` at `s` leaves host `i`'s program. -/
def leaves (i : H) (s : Time) : Time := s + GenerativeWorld.backlog (d.hostPaused i) s

/-- When a message from `i` to `j` sent at `s` is released onto link `(i, j)`. -/
def released (i j : H) (s : Time) : Time :=
  d.leaves i s + GenerativeWorld.backlog (d.linkPaused i j) (d.leaves i s)

/-- Whether the `q`-th message from `i` to `j` sent at `s` is dropped. -/
def lost (i j : H) (s : Time) (q : ℕ) : Prop :=
  0 < GenerativeWorld.backlog (d.outage i j) (d.released i j s) ∨ d.dropped i j q = true

/-- When a message from `i` to `j` sent at `s` reaches host `j`'s kernel. -/
def reaches (i j : H) (s : Time) : Time :=
  d.released i j s + d.split i j * f.roundTrip i j + d.jitter i j (d.released i j s)

/-- Kernel timestamp of a message from `i` to `j` sent at `s`. -/
def stamp (i j : H) (s : Time) : ℝ := d.reading f j (d.reaches f i j s)

/-- When host `j`'s userspace program handles a message sent by `i` at `s`. -/
def observed (i j : H) (s : Time) : Time :=
  d.reaches f i j s + GenerativeWorld.backlog (d.hostPaused j) (d.reaches f i j s)

/-- Delivery outcome of the `q`-th message from `i` to `j` sent at `s`. -/
def delivery (i j : H) (s : Time) (q : ℕ) : Option Time := by
  classical
  exact if d.lost i j s q then none else some (d.observed f i j s)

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
  capture_first : ∀ b : ℕ, w.source.first b = b * m.blockSize
  capture_handed : ∀ b : ℕ,
    let q := fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
      + d.deviceJitter none b') b
    w.source.handed b = q + GenerativeWorld.backlog (d.hostPaused w.sender) q
  capture_reported : ∀ b : ℕ,
    w.source.reported b
      = (w.clock w.sender).read (w.source.capture (w.source.first b))
        + d.reportError none (w.source.capture (w.source.first b))
  speaker_start : ∀ r : Fin R,
    (w.clock (w.host r)).read ((w.speaker r).out 0) = f.speakerStart (m.device r)
  speaker_out : ∀ (r : Fin R) (k : ℕ),
    d.deviceReading f (some (m.device r)) ((w.speaker r).out k)
        - d.deviceReading f (some (m.device r)) ((w.speaker r).out 0)
      = (k : ℝ) / m.rate
  speaker_first : ∀ (r : Fin R) (b : ℕ), (w.speaker r).first b = b * m.blockSize
  speaker_asked : ∀ (r : Fin R) (b : ℕ), ∃ ρ : ℕ → Time,
    (∀ b' ≤ b,
      d.deviceReading f (some (m.device r)) ((w.speaker r).out ((w.speaker r).first b'))
        - d.deviceReading f (some (m.device r)) (ρ b') = m.lead)
    ∧ let q := fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
      (w.speaker r).asked b = q + GenerativeWorld.backlog (d.hostPaused (w.host r)) q
  speaker_reported : ∀ (r : Fin R) (b : ℕ),
    (w.speaker r).reported b
      = (w.clock (w.host r)).read ((w.speaker r).out ((w.speaker r).first b))
        + d.reportError (some (m.device r)) ((w.speaker r).out ((w.speaker r).first b))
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

instance {m : Told H R} (f : Member m) (x : Option (Fin R)) :
    IsProbabilityMeasure (f.deviceJitterLaw x) :=
  f.deviceJitterLaw_prob x

/-! ## Independent parts of a draw and the prior -/

/-- The fourteen independent parts of a draw. -/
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

/-- **The prior of the streaming model.** -/
structure Prior (m : Told H R) (f : Member m) (P : Measure Ω) (D : Ω → Draw H R) : Prop where
  prob : IsProbabilityMeasure P
  split_swap : ∀ ω i j, (D ω).split i j + (D ω).split j i = 1
  split_mem : ∀ ω i j, (D ω).split i j ∈ Set.Ioo (0 : ℝ) 1
  split_law : ∀ i j, i ≠ j →
    HasLaw (fun ω => (D ω).split i j) (betaMeasure m.shape m.shape) P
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
  deviceJitter_law : ∀ x,
    HasLaw (fun ω => (D ω).deviceJitter x) (Measure.infinitePi fun _ : ℕ => f.deviceJitterLaw x) P
  deviceJitter_nonneg : ∀ ω x b, 0 ≤ (D ω).deviceJitter x b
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
  independent : ∀ o : GenerativeWorld.Orientation H, iIndepFun (fun p ω => (D ω).part o p) P

/-- **The world `w` is built from draw `d` in member `f`.** -/
structure Builds (m : Told H R) (f : Member m) (d : Draw H R) (w : World H R) : Prop
    extends Devices m f d w where
  deliver : ∀ i j s q, w.network.deliver i j s q = d.delivery f i j s q
  reach : ∀ i j s q, w.network.reach i j s q = d.reaches f i j s

instance : MeasurableSpace (Draw H R) :=
  MeasurableSpace.comap
    (fun d : Draw H R =>
      (d.split, d.offset, d.logRate, d.wander, d.deviceLogRate, d.deviceWander, d.reportError,
        d.deviceJitter, d.jitterCount, d.jitterLevel, d.linkPaused, d.outage, d.dropped,
        d.hostPaused))
    inferInstance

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

end Unisono.Spec.StreamingWorld
