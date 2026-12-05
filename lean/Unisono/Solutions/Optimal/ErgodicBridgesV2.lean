/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.ErgodicUpperV2

/-!
# Clocks, redrawn jitters, delivery tails and late handlings in the streaming model

Facts about every member of the streaming model (`Unisono.Spec.Models.StreamingWorld`)
that upper bounds on the expected cost of a solution use.

## Device clocks

The clock of an audio device advances at rate `exp ℓ t`, where the log-rate `ℓ` stays
within the told tolerance `tol` and changes at most at the told drift bound `driftBound`
per second (`abs_deviceLogRateAt_le`, `abs_deviceLogRateAt_sub_le`). Consecutive output
samples of a speaker, and consecutive captured frames, are between `exp (-tol) / rate`
and `exp tol / rate` apart (`out_succ_sub_mem`, `capture_succ_sub_mem`); consecutive
output periods `o k`, `o (k + 1)` differ by a factor of at most
`exp (driftBound (o k + o (k + 1)))` (`out_period_le_mul_exp`); the ratio of the rates of
two device clocks lies in `[exp (-2 tol), exp (2 tol)]` and is Lipschitz in true time
with constant `2 driftBound exp (2 tol)` (`deviceRateRatio_mem`,
`abs_deviceRateRatio_sub_le`).

## Redrawn jitters

A shared or own jitter of the model is redrawn i.i.d. at the jumps of a Poisson count:
its value at time `t` is `level ⌊count t⌋`. At a fixed time, and at a random time `T`
for which the pair of the count path and `T` is independent of the levels, its law is
the told jitter law (`streaming_txJitter_law`, `streaming_rxJitter_law`,
`streaming_linkJitter_law` and their versions `_at` at random times). The core fact is
that an i.i.d. sequence read at an independent random index has the common law
(`hasLaw_eval_indepIndex`). A law `μ` with `∫ exp (θ x) dμ ≤ M` exceeds `B` with
probability at most `M exp (-θ B)` (`SubExpLaw.measure_Ioi_le`).

## Delays over a window of time

The model evaluates pauses and jitters of a message at random times (when it leaves its
host, when it is released onto the link, when it arrives). Inside a window `[t, t + W]`,
the backlog of a pause path is at most its backlog at `t` plus the paused time that
begins in the window (`backlog_le_add_sub`), and a redrawn value is at most `J` when the
count rises by at most `N` and the `N + 1` levels from `⌊count t⌋` on are at most `J`
(`redrawn_le_of_window`). This bounds the tails over the whole window
(`measure_backlog_window_gt_le`, `measure_redrawn_window_gt_le`) without measurability
of the random times. Consequences: the time at which the model hands a message to the
receiving program, from budgets of its nine delays (`observed_le_of_budgets`), the tail
of that time (`streaming_observed_late_prob_le`), and the tail of a delivery of `n`
copies that can fail through the events that the statement lists
(`streaming_full_delivery_miss_prob_le`).

## Values at predictable indices

If the index of the next message of a link is chosen from what was observed before it
(a predictable index), the drops and the per-message jitters of the chosen messages are
still i.i.d. (`measure_forall_eval_predictable`, `streaming_dropped_predictable`,
`streaming_pktJitter_predictable`).

## Late handlings of requests

A first-in-first-out queue that handles request `b` at the running maximum of the
request times plus the handling jitters `y` handles at most `∑ ⌈(y b - L) / δ⌉₊` of the
first `K` requests more than `L` late, when consecutive requests are at least `δ` apart
(`card_fifo_late_le`). The requests of a speaker are at least
`δ = blockSize / rate · exp (-tol)` apart (`request_add_le`). Shifting an i.i.d.
sequence preserves its law (`measurePreserving_shiftSeq`), so the maximal ergodic
inequality bounds the expected rate of late handlings per request and per second
(`streaming_fifo_late_rate_le`, `streaming_fifo_excess_bound`).

## Not shown here

* A shift of the whole draw by a whole number of device blocks. The next block boundary
  is a random time, and shifting the draw to it does not preserve the law of the draw:
  the block that contains a fixed time is longer than a typical block. The law that
  such shifts preserve is the Palm law of the block boundaries, not constructed here.
* A bound on the change of `World.speed` from one output sample to the next, and the
  accrued roughness of the playout of `LqrPlayout`. Both need the capture times between
  frames (`World.captured`) in terms of the clock bounds above; not done here.
* The jitter laws `_at` at the random times at which the model evaluates the jitters;
  the window bounds above replace them in the tails.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## The clocks of the audio devices -/

section Clocks

variable {m : StreamingWorld.Told H R} {f : StreamingWorld.Member m}
  {d : StreamingWorld.Draw H R}

/-- **The log-rate of a device stays within the told tolerance.** -/
theorem abs_deviceLogRateAt_le (hd : d.Shaped f) (x : Option (Fin R)) (t : Time) :
    |d.deviceLogRateAt f x t| ≤ m.clockTolerance := by
  unfold StreamingWorld.Draw.deviceLogRateAt
  have h1 : |d.deviceLogRate x| ≤ f.rateSpread :=
    abs_le.mpr ⟨(hd.deviceLogRate_mem x).1, (hd.deviceLogRate_mem x).2⟩
  have h2 : |∑ k ∈ Finset.range f.scales, StreamingWorld.smoothBand (f.deviceWanderSize x k)
      (f.deviceWanderTime x k) (d.deviceWander x k) t|
        ≤ ∑ k ∈ Finset.range f.scales, f.deviceWanderSize x k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      StreamingWorld.abs_smoothBand_le (f.deviceWanderSize_nonneg x k)
        (f.deviceWanderTime_pos x k) _ t)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (f.deviceClock_within_tolerance x))

/-- **The log-rate of a device drifts at most at the told rate.** -/
theorem abs_deviceLogRateAt_sub_le (hd : d.Shaped f) (x : Option (Fin R)) (s t : Time) :
    |d.deviceLogRateAt f x t - d.deviceLogRateAt f x s| ≤ m.driftBound * |t - s| := by
  unfold StreamingWorld.Draw.deviceLogRateAt
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range f.scales, |StreamingWorld.smoothBand (f.deviceWanderSize x k)
          (f.deviceWanderTime x k) (d.deviceWander x k) t - StreamingWorld.smoothBand
          (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range f.scales,
          2 * f.deviceWanderSize x k / f.deviceWanderTime x k * |t - s| :=
        Finset.sum_le_sum fun k _ => StreamingWorld.abs_smoothBand_sub_le
          (f.deviceWanderSize_nonneg x k) (f.deviceWanderTime_pos x k)
          (hd.deviceWander_continuous x k) s t
    _ = f.deviceDrift x * |t - s| := by rw [← Finset.sum_mul]; rfl
    _ ≤ m.driftBound * |t - s| :=
        mul_le_mul_of_nonneg_right (f.deviceDrift_le_bound x) (abs_nonneg _)

/-- The log-rate of a device clock is continuous in true time. -/
theorem continuous_deviceLogRateAt (hd : d.Shaped f) (x : Option (Fin R)) :
    Continuous (d.deviceLogRateAt f x) :=
  continuous_const.add (continuous_finsetSum _ fun k _ => StreamingWorld.continuous_smoothBand
    (f.deviceWanderSize_nonneg x k) (f.deviceWanderTime_pos x k) (hd.deviceWander_continuous x k))

/-- **A device clock advances at a rate within the tolerance.** Over `[a, b]` its
reading advances by between `(b - a) exp (-tol)` and `(b - a) exp tol`. -/
theorem deviceReading_sub_mem (hd : d.Shaped f) (x : Option (Fin R)) {a b : Time}
    (hab : a ≤ b) :
    (b - a) * Real.exp (-m.clockTolerance) ≤ d.deviceReading f x b - d.deviceReading f x a
      ∧ d.deviceReading f x b - d.deviceReading f x a ≤ (b - a) * Real.exp m.clockTolerance := by
  have hcont : Continuous fun y => Real.exp (d.deviceLogRateAt f x y) :=
    Real.continuous_exp.comp (continuous_deviceLogRateAt hd x)
  have hint : ∀ u v, IntervalIntegrable (fun y => Real.exp (d.deviceLogRateAt f x y)) volume u v :=
    fun u v => hcont.intervalIntegrable u v
  have hsub : d.deviceReading f x b - d.deviceReading f x a
      = ∫ y in a..b, Real.exp (d.deviceLogRateAt f x y) := by
    unfold StreamingWorld.Draw.deviceReading
    exact intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)
  have hlo : ∀ y, Real.exp (-m.clockTolerance) ≤ Real.exp (d.deviceLogRateAt f x y) := fun y =>
    Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_deviceLogRateAt_le hd x y))
  have hhi : ∀ y, Real.exp (d.deviceLogRateAt f x y) ≤ Real.exp m.clockTolerance := fun y =>
    Real.exp_le_exp.mpr (le_of_abs_le (abs_deviceLogRateAt_le hd x y))
  rw [hsub]
  constructor
  · have := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b)
      fun y _ => hlo y
    simpa [mul_comm] using this
  · have := intervalIntegral.integral_mono_on hab (hint a b) intervalIntegrable_const
      fun y _ => hhi y
    simpa [mul_comm] using this

/-- From a step of a device reading of `1 / rate` over `Δ > 0` seconds, the step lies
within `exp (∓ tol) / rate`. -/
theorem step_mem_of_reading {tol rate Δ : ℝ} (hrate : 0 < rate)
    (hlo : Δ * Real.exp (-tol) ≤ 1 / rate) (hhi : 1 / rate ≤ Δ * Real.exp tol) :
    Real.exp (-tol) / rate ≤ Δ ∧ Δ ≤ Real.exp tol / rate := by
  have hE : Real.exp tol * Real.exp (-tol) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE0 : 0 < Real.exp (-tol) := Real.exp_pos _
  have hE1 : 0 < Real.exp tol := Real.exp_pos _
  constructor
  · rw [div_le_iff₀ hrate]
    have h1 : 1 ≤ Δ * Real.exp tol * rate := by
      have := mul_le_mul_of_nonneg_right hhi hrate.le
      rwa [one_div, inv_mul_cancel₀ hrate.ne'] at this
    have h2 := mul_le_mul_of_nonneg_left h1 hE0.le
    calc Real.exp (-tol) = Real.exp (-tol) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-tol) * (Δ * Real.exp tol * rate) := h2
      _ = Δ * rate := by
          rw [show Real.exp (-tol) * (Δ * Real.exp tol * rate)
            = Δ * rate * (Real.exp tol * Real.exp (-tol)) by ring, hE, mul_one]
  · rw [le_div_iff₀ hrate]
    have h1 : Δ ≤ Real.exp tol * (1 / rate) := by
      have := mul_le_mul_of_nonneg_left hlo hE1.le
      rwa [mul_left_comm, hE, mul_one] at this
    calc Δ * rate ≤ Real.exp tol * (1 / rate) * rate := mul_le_mul_of_nonneg_right h1 hrate.le
      _ = Real.exp tol := by field_simp

/-- **Output periods.** In a world built from a shaped draw, consecutive output
samples of every speaker leave between `exp (-tol) / rate` and `exp tol / rate`
apart. -/
theorem out_succ_sub_mem {w : World H R} (hw : StreamingWorld.Devices m f d w)
    (hd : d.Shaped f) (r : Fin R) (k : ℕ) :
    Real.exp (-m.clockTolerance) / m.rate ≤ (w.speaker r).out (k + 1) - (w.speaker r).out k
      ∧ (w.speaker r).out (k + 1) - (w.speaker r).out k ≤ Real.exp m.clockTolerance / m.rate := by
  have hk := hw.speaker_out r k
  have hk1 := hw.speaker_out r (k + 1)
  have hstep : d.deviceReading f (some (m.device r)) ((w.speaker r).out (k + 1))
      - d.deviceReading f (some (m.device r)) ((w.speaker r).out k) = 1 / m.rate := by
    have : ((k + 1 : ℕ) : ℝ) / m.rate - (k : ℝ) / m.rate = 1 / m.rate := by push_cast; ring
    linarith
  obtain ⟨hlo, hhi⟩ := deviceReading_sub_mem hd (some (m.device r))
    ((w.speaker r).out_strictMono (Nat.lt_succ_self k)).le
  rw [hstep] at hlo hhi
  exact step_mem_of_reading m.rate_pos hlo hhi

/-- **Capture periods.** Consecutive frames are captured between `exp (-tol) / rate`
and `exp tol / rate` apart. -/
theorem capture_succ_sub_mem {w : World H R} (hw : StreamingWorld.Devices m f d w)
    (hd : d.Shaped f) (n : ℕ) :
    Real.exp (-m.clockTolerance) / m.rate ≤ w.source.capture (n + 1) - w.source.capture n
      ∧ w.source.capture (n + 1) - w.source.capture n ≤ Real.exp m.clockTolerance / m.rate := by
  have hn := hw.capture n
  have hn1 := hw.capture (n + 1)
  have hstep : d.deviceReading f none (w.source.capture (n + 1))
      - d.deviceReading f none (w.source.capture n) = 1 / m.rate := by
    have : ((n + 1 : ℕ) : ℝ) / m.rate - (n : ℝ) / m.rate = 1 / m.rate := by push_cast; ring
    linarith
  obtain ⟨hlo, hhi⟩ := deviceReading_sub_mem hd none
    (w.source.capture_strictMono (Nat.lt_succ_self n)).le
  rw [hstep] at hlo hhi
  exact step_mem_of_reading m.rate_pos hlo hhi

/-- The rate of the clock of device `x` relative to that of device `y` at true time
`t`: for `x` a speaker's device and `y = none`, how fast the speaker's output
samples leave relative to the capture of frames. -/
def deviceRateRatio (d : StreamingWorld.Draw H R) (f : StreamingWorld.Member m)
    (x y : Option (Fin R)) (t : Time) : ℝ :=
  Real.exp (d.deviceLogRateAt f x t - d.deviceLogRateAt f y t)

/-- The exponential is Lipschitz below `K` with constant `exp K`. -/
theorem abs_exp_sub_exp_le {a b K : ℝ} (ha : a ≤ K) (hb : b ≤ K) :
    |Real.exp a - Real.exp b| ≤ Real.exp K * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
    have h2 : Real.exp b = Real.exp a * Real.exp (-(a - b)) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 := Unisono.Spec.one_sub_exp_neg_le (a - b)
    rw [h2]
    nlinarith [Real.exp_pos a]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hab))

/-- **The relative rate of two device clocks** lies within `exp (∓ 2 tol)`. -/
theorem deviceRateRatio_mem (hd : d.Shaped f) (x y : Option (Fin R)) (t : Time) :
    Real.exp (-(2 * m.clockTolerance)) ≤ deviceRateRatio d f x y t
      ∧ deviceRateRatio d f x y t ≤ Real.exp (2 * m.clockTolerance) := by
  have hx := abs_le.mp (abs_deviceLogRateAt_le hd x t)
  have hy := abs_le.mp (abs_deviceLogRateAt_le hd y t)
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- **The relative rate of two device clocks drifts slowly**: it is Lipschitz in
true time with constant `2 · driftBound · exp (2 tol)`. -/
theorem abs_deviceRateRatio_sub_le (hd : d.Shaped f) (x y : Option (Fin R)) (s t : Time) :
    |deviceRateRatio d f x y t - deviceRateRatio d f x y s|
      ≤ 2 * m.driftBound * Real.exp (2 * m.clockTolerance) * |t - s| := by
  have hxt := abs_le.mp (abs_deviceLogRateAt_le hd x t)
  have hyt := abs_le.mp (abs_deviceLogRateAt_le hd y t)
  have hxs := abs_le.mp (abs_deviceLogRateAt_le hd x s)
  have hys := abs_le.mp (abs_deviceLogRateAt_le hd y s)
  have h1 := abs_exp_sub_exp_le (a := d.deviceLogRateAt f x t - d.deviceLogRateAt f y t)
    (b := d.deviceLogRateAt f x s - d.deviceLogRateAt f y s) (K := 2 * m.clockTolerance)
    (by linarith) (by linarith)
  have h2 : |(d.deviceLogRateAt f x t - d.deviceLogRateAt f y t)
      - (d.deviceLogRateAt f x s - d.deviceLogRateAt f y s)| ≤ 2 * m.driftBound * |t - s| := by
    have hx' := abs_deviceLogRateAt_sub_le hd x s t
    have hy' := abs_deviceLogRateAt_sub_le hd y s t
    calc _ = |(d.deviceLogRateAt f x t - d.deviceLogRateAt f x s)
          - (d.deviceLogRateAt f y t - d.deviceLogRateAt f y s)| := by ring_nf
      _ ≤ |d.deviceLogRateAt f x t - d.deviceLogRateAt f x s|
          + |d.deviceLogRateAt f y t - d.deviceLogRateAt f y s| := abs_sub _ _
      _ ≤ m.driftBound * |t - s| + m.driftBound * |t - s| := add_le_add hx' hy'
      _ = 2 * m.driftBound * |t - s| := by ring
  calc |deviceRateRatio d f x y t - deviceRateRatio d f x y s|
      ≤ Real.exp (2 * m.clockTolerance) * |(d.deviceLogRateAt f x t - d.deviceLogRateAt f y t)
          - (d.deviceLogRateAt f x s - d.deviceLogRateAt f y s)| := h1
    _ ≤ Real.exp (2 * m.clockTolerance) * (2 * m.driftBound * |t - s|) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 2 * m.driftBound * Real.exp (2 * m.clockTolerance) * |t - s| := by ring

/-- **A device clock near a time.** If every time of `[a, b]` is within `r` of `t₀`, the
reading of device `x` advances over `[a, b]` by between `(b - a) exp (ℓ - d r)` and
`(b - a) exp (ℓ + d r)`, for the log-rate `ℓ` of the device at `t₀` and the drift bound
`d`. -/
theorem deviceReading_sub_mem_near (hd : d.Shaped f) (x : Option (Fin R)) {a b t₀ r : ℝ}
    (hab : a ≤ b) (hr : ∀ y ∈ Set.Icc a b, |y - t₀| ≤ r) :
    (b - a) * Real.exp (d.deviceLogRateAt f x t₀ - m.driftBound * r)
        ≤ d.deviceReading f x b - d.deviceReading f x a
      ∧ d.deviceReading f x b - d.deviceReading f x a
        ≤ (b - a) * Real.exp (d.deviceLogRateAt f x t₀ + m.driftBound * r) := by
  have hcont : Continuous fun y => Real.exp (d.deviceLogRateAt f x y) :=
    Real.continuous_exp.comp (continuous_deviceLogRateAt hd x)
  have hint : ∀ u v, IntervalIntegrable (fun y => Real.exp (d.deviceLogRateAt f x y)) volume u v :=
    fun u v => hcont.intervalIntegrable u v
  have hsub : d.deviceReading f x b - d.deviceReading f x a
      = ∫ y in a..b, Real.exp (d.deviceLogRateAt f x y) := by
    unfold StreamingWorld.Draw.deviceReading
    exact intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)
  have hnear : ∀ y ∈ Set.Icc a b,
      |d.deviceLogRateAt f x y - d.deviceLogRateAt f x t₀| ≤ m.driftBound * r := fun y hy =>
    (abs_deviceLogRateAt_sub_le hd x t₀ y).trans
      (mul_le_mul_of_nonneg_left (hr y hy) m.driftBound_nonneg)
  rw [hsub]
  constructor
  · have := intervalIntegral.integral_mono_on
      (f := fun _ => Real.exp (d.deviceLogRateAt f x t₀ - m.driftBound * r))
      (g := fun y => Real.exp (d.deviceLogRateAt f x y)) hab intervalIntegrable_const (hint a b)
      fun y hy => Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hnear y hy)).1])
    simpa [mul_comm] using this
  · have := intervalIntegral.integral_mono_on
      (f := fun y => Real.exp (d.deviceLogRateAt f x y))
      (g := fun _ => Real.exp (d.deviceLogRateAt f x t₀ + m.driftBound * r)) hab (hint a b)
      intervalIntegrable_const
      fun y hy => Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hnear y hy)).2])
    simpa [mul_comm] using this

/-- **Consecutive steps of equal reading take nearly equal times.** If the reading of
device `x` advances equally over `[a, b]` and `[b, c]`, each step is at most
`exp (driftBound (c - a))` times the other. -/
theorem step_le_mul_exp_of_reading (hd : d.Shaped f) (x : Option (Fin R)) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (heq : d.deviceReading f x b - d.deviceReading f x a
      = d.deviceReading f x c - d.deviceReading f x b) :
    c - b ≤ (b - a) * Real.exp (m.driftBound * (c - a))
      ∧ b - a ≤ (c - b) * Real.exp (m.driftBound * (c - a)) := by
  have h1 := deviceReading_sub_mem_near hd x hab (t₀ := b) (r := b - a) fun y hy => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2])]; linarith [hy.1]
  have h2 := deviceReading_sub_mem_near hd x hbc (t₀ := b) (r := c - b) fun y hy => by
    rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
  set ℓ := d.deviceLogRateAt f x b
  have hdb := m.driftBound_nonneg
  have hE : ∀ u v : ℝ, Real.exp (ℓ + u) = Real.exp (ℓ - v) * Real.exp (u + v) := fun u v => by
    rw [← Real.exp_add]; ring_nf
  constructor
  · -- `(c - b) e^{ℓ - d (c - b)} ≤ h ≤ (b - a) e^{ℓ + d (b - a)}`
    have h3 : (c - b) * Real.exp (ℓ - m.driftBound * (c - b))
        ≤ (b - a) * Real.exp (ℓ - m.driftBound * (c - b)) * Real.exp (m.driftBound * (c - a)) := by
      have := h2.1.trans (heq ▸ h1.2)
      rw [hE (m.driftBound * (b - a)) (m.driftBound * (c - b))] at this
      calc _ ≤ _ := this
        _ = _ := by ring_nf
    have hpos := Real.exp_pos (ℓ - m.driftBound * (c - b))
    nlinarith
  · have h3 : (b - a) * Real.exp (ℓ - m.driftBound * (b - a))
        ≤ (c - b) * Real.exp (ℓ - m.driftBound * (b - a)) * Real.exp (m.driftBound * (c - a)) := by
      have := h1.1.trans (heq.symm ▸ h2.2)
      rw [hE (m.driftBound * (c - b)) (m.driftBound * (b - a))] at this
      calc _ ≤ _ := this
        _ = _ := by ring_nf
    have hpos := Real.exp_pos (ℓ - m.driftBound * (b - a))
    nlinarith

/-- **Consecutive output periods of a speaker are nearly equal:** each is at most
`exp (driftBound (o k + o (k + 1)))` times the other, for the periods `o`. -/
theorem out_period_le_mul_exp {w : World H R} (hw : StreamingWorld.Devices m f d w)
    (hd : d.Shaped f) (r : Fin R) (k : ℕ) :
    (w.speaker r).out (k + 2) - (w.speaker r).out (k + 1)
        ≤ ((w.speaker r).out (k + 1) - (w.speaker r).out k)
          * Real.exp (m.driftBound * ((w.speaker r).out (k + 2) - (w.speaker r).out k))
      ∧ (w.speaker r).out (k + 1) - (w.speaker r).out k
        ≤ ((w.speaker r).out (k + 2) - (w.speaker r).out (k + 1))
          * Real.exp (m.driftBound * ((w.speaker r).out (k + 2) - (w.speaker r).out k)) := by
  have h0 := hw.speaker_out r k
  have h1 := hw.speaker_out r (k + 1)
  have h2 := hw.speaker_out r (k + 2)
  refine step_le_mul_exp_of_reading hd (some (m.device r))
    ((w.speaker r).out_strictMono (Nat.lt_succ_self k)).le
    ((w.speaker r).out_strictMono (Nat.lt_succ_self (k + 1))).le ?_
  have : ((k + 1 : ℕ) : ℝ) / m.rate - (k : ℝ) / m.rate
      = ((k + 2 : ℕ) : ℝ) / m.rate - ((k + 1 : ℕ) : ℝ) / m.rate := by push_cast; ring
  linarith

end Clocks

/-! ## Redrawn jitters at random times -/

section Redrawn

/-- **An i.i.d. sequence read at an independent random index.** If the entries of
`X` are independent with common law `μ` and the index `K` is independent of `X`, the
entry `X ω (K ω)` has law `μ`. -/
theorem hasLaw_eval_indepIndex {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {K : Ω → ι}
    (hX : HasLaw X (Measure.infinitePi fun _ : ι => μ) P) (hK : AEMeasurable K P)
    (hind : IndepFun K X P) : HasLaw (fun ω => X ω (K ω)) μ P := by
  have hXm := hX.aemeasurable
  have hZ : AEMeasurable (fun ω => X ω (K ω)) P := by
    have hev : Measurable fun p : (ι → ℝ) × ι => p.1 p.2 :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    exact hev.comp_aemeasurable (hXm.prodMk hK)
  refine ⟨hZ, ?_⟩
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hZ hA]
  have hdecomp : (fun ω => X ω (K ω)) ⁻¹' A
      = ⋃ k, K ⁻¹' {k} ∩ X ⁻¹' ((fun x : ι → ℝ => x k) ⁻¹' A) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨K ω, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k => K ⁻¹' {k}) := fun a b hab =>
    Set.disjoint_left.mpr fun ω ha hb => hab ((Set.mem_singleton_iff.mp ha).symm.trans
      (Set.mem_singleton_iff.mp hb))
  have hnull : ∀ k, NullMeasurableSet (K ⁻¹' {k}) P := fun k =>
    hK.nullMeasurable (measurableSet_singleton k)
  have hk : ∀ k, P (K ⁻¹' {k} ∩ X ⁻¹' ((fun x : ι → ℝ => x k) ⁻¹' A)) = P (K ⁻¹' {k}) * μ A := by
    intro k
    rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k)
      (measurable_pi_apply k hA)]
    congr 1
    rw [← Measure.map_apply_of_aemeasurable hXm (measurable_pi_apply k hA), hX.map_eq,
      ← Measure.map_apply (measurable_pi_apply k) hA, Measure.infinitePi_map_eval]
  rw [hdecomp, measure_iUnion₀
    ((hdisj.mono fun a b h => h.mono Set.inter_subset_left Set.inter_subset_left).mono
      fun _ _ h => h.aedisjoint)
    (fun k => (hnull k).inter (hXm.nullMeasurable (measurable_pi_apply k hA)))]
  simp_rw [hk]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion₀ (hdisj.mono fun _ _ h => h.aedisjoint) hnull]
  rw [show (⋃ k, K ⁻¹' {k}) = Set.univ from Set.eq_univ_of_forall fun ω =>
    Set.mem_iUnion.mpr ⟨K ω, rfl⟩, measure_univ, one_mul]


/-- Reading a path at a time through its right limits along rationals is jointly
measurable in the path and the time. -/
theorem measurable_valueAfter : Measurable fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : (ℝ → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
  have hr : Measurable (ratAfter n) :=
    (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact h.comp (measurable_fst.prodMk (hr.comp measurable_snd))

end Redrawn

section JitterLaws

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- **A value redrawn i.i.d. at the jumps of a count, read at a random time.** Let
`level` have independent entries of law `μ`, let the count paths be
right-continuous, and let the pair of the count path and the random time `T` be
independent of `level`. Then the redrawn value at `T` has law `μ`. -/
theorem hasLaw_redrawn_at {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {count : Ω → Time → ℝ} {level : Ω → ℤ → ℝ} {T : Ω → Time}
    (hlevel : HasLaw level (Measure.infinitePi fun _ : ℤ => μ) P)
    (hcount : AEMeasurable count P) (hright : ∀ ω t, ContinuousWithinAt (count ω) (Set.Ici t) t)
    (hT : AEMeasurable T P) (hind : IndepFun (fun ω => (count ω, T ω)) level P) :
    HasLaw (fun ω => StreamingWorld.redrawn (count ω) (level ω) (T ω)) μ P := by
  have hφ : Measurable fun p : (Time → ℝ) × Time => ⌊valueAfter p.1 p.2⌋ :=
    Int.measurable_floor.comp measurable_valueAfter
  have hK : (fun ω => ⌊count ω (T ω)⌋) = (fun p : (Time → ℝ) × Time => ⌊valueAfter p.1 p.2⌋)
      ∘ fun ω => (count ω, T ω) := by
    funext ω
    simp only [Function.comp_apply, valueAfter_eq (hright ω (T ω))]
  have hind' : IndepFun (fun ω => ⌊count ω (T ω)⌋) level P := by
    rw [hK]; exact hind.comp hφ measurable_id
  have hKm : AEMeasurable (fun ω => ⌊count ω (T ω)⌋) P := by
    rw [hK]; exact hφ.comp_aemeasurable (hcount.prodMk hT)
  exact hasLaw_eval_indepIndex (X := level) (K := fun ω => ⌊count ω (T ω)⌋) hlevel hKm hind'

/-- The independence of a redraw count and its levels, from the independence of
the parts of a draw. -/
theorem streaming_indep_txJitter (hD : StreamingWorld.Prior m f P D) (h : H) :
    IndepFun (fun ω => (D ω).txJitterCount h) (fun ω => (D ω).txJitterLevel h) P :=
  (hD.independent (GenerativeWorld.refOrientation H)).indepFun
    (i := StreamingWorld.Part.txJitterCount h) (j := StreamingWorld.Part.txJitterLevel h)
    (by intro hc; cases hc)

/-- **The law of the shared outgoing jitter of a host at a fixed time** is the told
jitter law of the host. -/
theorem streaming_txJitter_law (hD : StreamingWorld.Prior m f P D) (h : H) (t : Time) :
    HasLaw (fun ω => (D ω).txJitter h t) (f.txJitterLaw h) P := by
  have _ := hD.prob
  exact hasLaw_redrawn_at (hD.txJitterLevel_law h) (hD.txJitterCount_law h).aemeasurable_path
    (fun ω t => (hD.txJitterCount_law h).rightContinuous ω t) aemeasurable_const
    ((streaming_indep_txJitter hD h).comp (φ := fun c => (c, t)) (measurable_id.prodMk
      measurable_const) measurable_id)


/-- **The law of the shared outgoing jitter of a host at a random time `T`** that,
together with the redraw count of the host, is independent of the redrawn levels:
the told jitter law of the host. -/
theorem streaming_txJitter_law_at (hD : StreamingWorld.Prior m f P D) (h : H) {T : Ω → Time}
    (hT : AEMeasurable T P)
    (hind : IndepFun (fun ω => ((D ω).txJitterCount h, T ω)) (fun ω => (D ω).txJitterLevel h) P) :
    HasLaw (fun ω => (D ω).txJitter h (T ω)) (f.txJitterLaw h) P :=
  have _ := hD.prob
  hasLaw_redrawn_at (hD.txJitterLevel_law h) (hD.txJitterCount_law h).aemeasurable_path
    (hD.txJitterCount_law h).rightContinuous hT hind

/-- **The law of the shared incoming jitter of a host at a random time `T`** that,
together with the redraw count of the host, is independent of the redrawn levels. -/
theorem streaming_rxJitter_law_at (hD : StreamingWorld.Prior m f P D) (h : H) {T : Ω → Time}
    (hT : AEMeasurable T P)
    (hind : IndepFun (fun ω => ((D ω).rxJitterCount h, T ω)) (fun ω => (D ω).rxJitterLevel h) P) :
    HasLaw (fun ω => (D ω).rxJitter h (T ω)) (f.rxJitterLaw h) P :=
  have _ := hD.prob
  hasLaw_redrawn_at (hD.rxJitterLevel_law h) (hD.rxJitterCount_law h).aemeasurable_path
    (hD.rxJitterCount_law h).rightContinuous hT hind

/-- **The law of the own jitter of a link at a random time `T`** that, together with
the redraw count of the link, is independent of the redrawn levels. -/
theorem streaming_linkJitter_law_at (hD : StreamingWorld.Prior m f P D) (i j : H)
    {T : Ω → Time} (hT : AEMeasurable T P)
    (hind : IndepFun (fun ω => ((D ω).jitterCount i j, T ω)) (fun ω => (D ω).jitterLevel i j) P) :
    HasLaw (fun ω => (D ω).jitter i j (T ω)) (f.jitterLaw i j) P :=
  have _ := hD.prob
  hasLaw_redrawn_at (hD.jitterLevel_law i j) (hD.jitterCount_law i j).aemeasurable_path
    (hD.jitterCount_law i j).rightContinuous hT hind

/-- The redraw count of the incoming jitter of a host is independent of its levels. -/
theorem streaming_indep_rxJitter (hD : StreamingWorld.Prior m f P D) (h : H) :
    IndepFun (fun ω => (D ω).rxJitterCount h) (fun ω => (D ω).rxJitterLevel h) P :=
  (hD.independent (GenerativeWorld.refOrientation H)).indepFun
    (i := StreamingWorld.Part.rxJitterCount h) (j := StreamingWorld.Part.rxJitterLevel h)
    (by intro hc; cases hc)

/-- The redraw count of the own jitter of a link is independent of its levels. -/
theorem streaming_indep_linkJitter (hD : StreamingWorld.Prior m f P D) (i j : H) :
    IndepFun (fun ω => (D ω).jitterCount i j) (fun ω => (D ω).jitterLevel i j) P :=
  (hD.independent (GenerativeWorld.refOrientation H)).indepFun
    (i := StreamingWorld.Part.jitterCount i j) (j := StreamingWorld.Part.jitterLevel i j)
    (by intro hc; cases hc)

/-- **The law of the shared incoming jitter of a host at a fixed time.** -/
theorem streaming_rxJitter_law (hD : StreamingWorld.Prior m f P D) (h : H) (t : Time) :
    HasLaw (fun ω => (D ω).rxJitter h t) (f.rxJitterLaw h) P :=
  streaming_rxJitter_law_at hD h aemeasurable_const
    ((streaming_indep_rxJitter hD h).comp (φ := fun c => (c, t))
      (measurable_id.prodMk measurable_const) measurable_id)

/-- **The law of the own jitter of a link at a fixed time.** -/
theorem streaming_linkJitter_law (hD : StreamingWorld.Prior m f P D) (i j : H) (t : Time) :
    HasLaw (fun ω => (D ω).jitter i j t) (f.jitterLaw i j) P :=
  streaming_linkJitter_law_at hD i j aemeasurable_const
    ((streaming_indep_linkJitter hD i j).comp (φ := fun c => (c, t))
      (measurable_id.prodMk measurable_const) measurable_id)

/-- **The law of the per-message jitter of a fixed message** of a link. -/
theorem streaming_pktJitter_law (hD : StreamingWorld.Prior m f P D) (i j : H) (q : ℕ) :
    HasLaw (fun ω => (D ω).pktJitter i j q) (f.pktJitterLaw i j) P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => f.pktJitterLaw i j) q).hasLaw.fun_comp
    (hD.pktJitter_law i j)

/-- **The Chernoff bound of a sub-exponential law**: a value of a law `μ` with
`∫ exp (θ x) dμ ≤ M` exceeds `B` with probability at most `M exp (-θ B)`. -/
theorem SubExpLaw.measure_Ioi_le {μ : Measure ℝ} {θ M : ℝ} (hμ : SubExpLaw μ θ M) (B : ℝ) :
    μ (Set.Ioi B) ≤ ENNReal.ofReal (M * Real.exp (-θ * B)) := by
  have hsub : Set.Ioi B ⊆ {x | ENNReal.ofReal (Real.exp (θ * B))
      ≤ ENNReal.ofReal (Real.exp (θ * x))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt hx) hμ.θ_pos.le))
  have hle : ENNReal.ofReal (Real.exp (θ * B)) * μ (Set.Ioi B) ≤ ENNReal.ofReal M :=
    (by gcongr : ENNReal.ofReal (Real.exp (θ * B)) * μ (Set.Ioi B) ≤ _).trans
      ((mul_meas_ge_le_lintegral₀ (by fun_prop) _).trans hμ.lintegral_exp_le)
  have hpos : ENNReal.ofReal (Real.exp (θ * B)) ≠ 0 := by
    simpa using Real.exp_pos (θ * B)
  calc μ (Set.Ioi B) = (ENNReal.ofReal (Real.exp (θ * B)))⁻¹
        * (ENNReal.ofReal (Real.exp (θ * B)) * μ (Set.Ioi B)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (θ * B)))⁻¹ * ENNReal.ofReal M := by gcongr
    _ = ENNReal.ofReal (M * Real.exp (-θ * B)) := by
          rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le), ← Real.exp_neg, mul_comm,
            neg_mul]

/-- **The Chernoff bound of a random value with a sub-exponential law.** -/
theorem measure_lt_le_of_hasLaw {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {X : Ω' → ℝ}
    {μ : Measure ℝ} {θ M : ℝ} (hX : HasLaw X μ Q) (hμ : SubExpLaw μ θ M) (B : ℝ) :
    Q {ω | B < X ω} ≤ ENNReal.ofReal (M * Real.exp (-θ * B)) := by
  rw [hX.measure_eq (p := fun x => B < x) measurableSet_Ioi]
  exact hμ.measure_Ioi_le B

end JitterLaws

/-! ## Pauses and redrawn jitters over a window of time -/

section Windows

/-- **A redrawn value over a window of time.** If a count that never decreases rises
by at most `N` over `[t, t + W]`, and the `N + 1` levels from index `⌊count t⌋` on
are at most `J`, the value redrawn at the jumps of the count is at most `J` at every
time of the window. -/
theorem redrawn_le_of_window {count : Time → ℝ} {level : ℤ → ℝ} (hmono : Monotone count)
    {t W J : ℝ} {N : ℕ} (hN : count (t + W) - count t ≤ N)
    (hlev : ∀ k ≤ N, level (⌊count t⌋ + k) ≤ J) {T : Time} (hT : T ∈ Set.Icc t (t + W)) :
    StreamingWorld.redrawn count level T ≤ J := by
  unfold StreamingWorld.redrawn
  have h1 : ⌊count t⌋ ≤ ⌊count T⌋ := Int.floor_mono (hmono hT.1)
  have h2 : ⌊count T⌋ ≤ ⌊count t⌋ + N := by
    rw [← Int.floor_add_natCast]
    exact Int.floor_mono ((hmono hT.2).trans (by linarith))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌊count T⌋ = ⌊count t⌋ + k :=
    ⟨(⌊count T⌋ - ⌊count t⌋).toNat, by omega⟩
  rw [hk]
  exact hlev k (by omega)

/-- **A backlog grows at most by the paused time that begins.** For a path of paused
time that never decreases, the backlog at `T ≥ t` is at most the backlog at `t` plus
the paused time that begins in `(t, T]`. -/
theorem backlog_le_add_sub {X : Time → ℝ} (hmono : Monotone X) {t T : Time} (htT : t ≤ T) :
    GenerativeWorld.backlog X T ≤ GenerativeWorld.backlog X t + (X T - X t) := by
  have h0t := StreamingWorld.backlog_nonneg X t
  have hXT := hmono htT
  unfold GenerativeWorld.backlog at h0t ⊢
  by_cases hb : BddAbove {x | ∃ s ≤ T, x = X T - X s - (T - s)}
  · have hbt : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)} := by
      obtain ⟨c, hc⟩ := hb
      refine ⟨c + (T - t), ?_⟩
      rintro x ⟨s, hs, rfl⟩
      have := hc ⟨s, hs.trans htT, rfl⟩
      linarith
    refine csSup_le ⟨0, T, le_rfl, by ring⟩ ?_
    rintro x ⟨s, hs, rfl⟩
    rcases le_total s t with hst | hts
    · have h1 : X t - X s - (t - s) ≤ sSup {x | ∃ s ≤ t, x = X t - X s - (t - s)} :=
        le_csSup hbt ⟨s, hst, rfl⟩
      linarith
    · have := hmono hts
      linarith
  · rw [Real.sSup_of_not_bddAbove hb]
    linarith

/-- The backlog of a path of paused time that never decreases and is continuous
from the right is at most its measurable version `backlogM`. -/
theorem backlog_le_backlogM {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t : Time) :
    GenerativeWorld.backlog X t ≤ backlogM X t := by
  unfold GenerativeWorld.backlog
  by_cases hb : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
  · rw [backlogM_eq_iSup hright]
    have hbq : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
        X t - X (t - (q : ℚ)) - (q : ℚ)) := by
      obtain ⟨c, hc⟩ := hb
      refine ⟨c, ?_⟩
      rintro x ⟨q, rfl⟩
      have hq : (0 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2
      exact hc ⟨t - (q : ℚ), by linarith, by ring⟩
    refine csSup_le ⟨0, t, le_rfl, by ring⟩ ?_
    rintro x ⟨s, hs, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + ε by linarith)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.mpr hs).trans hq1.le
    have h1 := le_ciSup hbq ⟨q, hq0⟩
    have h2 := hmono (show t - (q : ℝ) ≤ s by linarith)
    simp only at h1
    linarith
  · rw [Real.sSup_of_not_bddAbove hb]
    exact backlogM_nonneg hright t

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The tail of a backlog over a window of time.** For an episode process whose
episode lengths have sub-exponential law with `rate (M - 1) ≤ θ`, the backlog
exceeds `B + B'` somewhere in `[t, t + W]` with probability at most
`exp (-θ B) + exp (rate W (M - 1) - θ B')`. -/
theorem measure_backlog_window_gt_le {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}
    (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) ≤ θ)
    (t : Time) {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (B' : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), B + B' < GenerativeWorld.backlog (X ω) T}
      ≤ ENNReal.ofReal (Real.exp (-θ * B))
        + ENNReal.ofReal (Real.exp (rate * W * (M - 1) - θ * B')) := by
  have hcover : {ω | ∃ T ∈ Set.Icc t (t + W), B + B' < GenerativeWorld.backlog (X ω) T}
      ⊆ {ω | B < backlogM (X ω) t} ∪ {ω | B' < X ω (t + W) - X ω t} := by
    rintro ω ⟨T, hT, hlt⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have h1 := backlog_le_add_sub (hX.monotone ω) hT.1
    have h2 := backlog_le_backlogM (hX.monotone ω) (hX.rightContinuous ω) t
    have h3 := hX.monotone ω hT.2
    linarith [hnot.1, hnot.2]
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add
    (measure_backlogM_gt_le_of_subExp hX hμ hstab t hB)
    (measure_inc_gt_le_of_subExp hX hμ t hW B')))

/-- **The tail of a redrawn value over a window of time.** Let the redraws happen at
the jumps of a Poisson count of rate `rate`, independent of i.i.d. levels of law
`μ`. For every `θ > 0` and `N`, the redrawn value exceeds `J` somewhere in
`[t, t + W]` with probability at most
`exp (rate W (exp θ - 1) - θ N) + (N + 1) μ (J, ∞)`. -/
theorem measure_redrawn_window_gt_le [IsProbabilityMeasure P] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {rate : ℝ} (hrate : 0 ≤ rate) {count : Time → Ω → ℝ}
    {level : Ω → ℤ → ℝ} (hcount : StreamingWorld.IsEpisodePath rate (Measure.dirac 1) count P)
    (hlevel : HasLaw level (Measure.infinitePi fun _ : ℤ => μ) P)
    (hind : IndepFun (fun ω t => count t ω) level P) {θ : ℝ} (hθ : 0 < θ) (t : Time) {W : ℝ}
    (hW : 0 ≤ W) (N : ℕ) (J : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), J < StreamingWorld.redrawn (fun s => count s ω) (level ω) T}
      ≤ ENNReal.ofReal (Real.exp (rate * W * (Real.exp θ - 1) - θ * N))
        + ((N : ℝ≥0∞) + 1) * μ (Set.Ioi J) := by
  have hEP := episodeProcess_of_isEpisodePath hrate hcount
  have hcover : {ω | ∃ T ∈ Set.Icc t (t + W),
        J < StreamingWorld.redrawn (fun s => count s ω) (level ω) T}
      ⊆ {ω | (N : ℝ) < count (t + W) ω - count t ω}
        ∪ ⋃ k ∈ Finset.range (N + 1), {ω | J < level ω (⌊count t ω⌋ + k)} := by
    rintro ω ⟨T, hT, hlt⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, not_or,
      not_lt, not_exists] at hnot
    exact absurd (redrawn_le_of_window (hcount.monotone ω) hnot.1
      (fun k hk => hnot.2 k (Nat.lt_succ_of_le hk)) hT) (not_le.mpr hlt)
  have hlev : ∀ k : ℕ, P {ω | J < level ω (⌊count t ω⌋ + k)} = μ (Set.Ioi J) := by
    intro k
    have hφ : Measurable fun c : Time → ℝ => ⌊c t⌋ + (k : ℤ) :=
      (Int.measurable_floor.comp (measurable_pi_apply t)).add_const _
    have hlaw := hasLaw_eval_indepIndex (X := level)
      (K := fun ω => ⌊count t ω⌋ + (k : ℤ)) hlevel
      (hφ.comp_aemeasurable hcount.aemeasurable_path) (hind.comp hφ measurable_id)
    exact hlaw.measure_eq (p := fun x => J < x) measurableSet_Ioi
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · have h := measure_inc_gt_le_of_subExp hEP (dirac_subExp zero_le_one hθ) t hW (N : ℝ)
    simpa only [mul_one] using h
  · refine (measure_biUnion_finset_le _ _).trans ?_
    simp only [hlev, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, le_refl]


end Windows

/-! ## Delivery through all the delays and losses of the streaming model -/

section Delivery

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- Sub-exponential tails, with exponent `θ` and moment bound `M`, of the told laws of
the shared outgoing and incoming jitters of the hosts and of the own and per-message
jitters of the links of a member. -/
structure JitterSubExp (f : StreamingWorld.Member m) (θ M : ℝ) : Prop where
  /-- The shared outgoing jitter of each host. -/
  tx : ∀ h, SubExpLaw (f.txJitterLaw h) θ M
  /-- The shared incoming jitter of each host. -/
  rx : ∀ h, SubExpLaw (f.rxJitterLaw h) θ M
  /-- The own jitter of each link. -/
  link : ∀ i j, SubExpLaw (f.jitterLaw i j) θ M
  /-- The per-message jitter of each link. -/
  pkt : ∀ i j, SubExpLaw (f.pktJitterLaw i j) θ M

/-- The bound of `measure_backlog_window_gt_le` on the probability that a backlog
exceeds `B + B'` in a window of length `W`: `exp (-θ B) + exp (rate W (M - 1) - θ B')`. -/
def backlogWindowTail (rate θ M W B B' : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-θ * B)) + ENNReal.ofReal (Real.exp (rate * W * (M - 1) - θ * B'))

/-- The bound of `measure_redrawn_window_gt_le` on the probability that a value
redrawn at rate `rate` from a law with `∫ exp (θj x) ≤ Mj` exceeds `J` in a window of
length `W`, with `N` redraws allowed: `exp (rate W (exp θc - 1) - θc N) +
(N + 1) Mj exp (-θj J)`. -/
def redrawnWindowTail (rate θc W : ℝ) (N : ℕ) (θj Mj J : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (rate * W * (Real.exp θc - 1) - θc * N))
    + ((N : ℝ≥0∞) + 1) * ENNReal.ofReal (Mj * Real.exp (-θj * J))

/-- The tail of the backlog of the pauses of a host over a window. -/
theorem streaming_hostPause_window_tail (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (h : H) (t : Time) {W B : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B) (B' : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), B + B' < GenerativeWorld.backlog ((D ω).hostPaused h) T}
      ≤ backlogWindowTail (f.hostPauseRate h) θ M W B B' :=
  measure_backlog_window_gt_le (streaming_hostPaused_episode hD h) (hsub.host h) (hst.host h) t
    hW hB B'

/-- The tail of the backlog of the pauses of a link over a window. -/
theorem streaming_linkPause_window_tail (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (i j : H) (t : Time) {W B : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B) (B' : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), B + B' < GenerativeWorld.backlog ((D ω).linkPaused i j) T}
      ≤ backlogWindowTail (f.linkPauseRate i j) θ M W B B' :=
  measure_backlog_window_gt_le (streaming_linkPaused_episode hD i j) (hsub.link i j)
    (hst.link i j) t hW hB B'

/-- The storm time of the shared medium of a host of the streaming prior is an episode
process. -/
theorem streaming_mediumStorm_episode (hD : StreamingWorld.Prior m f P D) (h : H) :
    EpisodeProcess (f.stormRate h) (f.stormLaw h) (fun ω => (D ω).mediumStorm h) P :=
  have _ := hD.prob
  episodeProcess_of_isEpisodePath (f.stormRate_nonneg h) (hD.mediumStorm_law h)

/-- The tail of the backlog of the storms of the shared medium of a host over a window, when
the storm lengths have a sub-exponential law with constants `θ, M` and the storm rate satisfies
`stormRate h * (M - 1) ≤ θ`. -/
theorem streaming_mediumStorm_window_tail (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (h : H) (hsubS : SubExpLaw (f.stormLaw h) θ M) (hstS : f.stormRate h * (M - 1) ≤ θ)
    (t : Time) {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (B' : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), B + B' < GenerativeWorld.backlog ((D ω).mediumStorm h) T}
      ≤ backlogWindowTail (f.stormRate h) θ M W B B' :=
  measure_backlog_window_gt_le (streaming_mediumStorm_episode hD h) hsubS hstS t hW hB B'

/-- The storm time of the channel shared by all hosts of the streaming prior is an episode
process. -/
theorem streaming_channelStorm_episode (hD : StreamingWorld.Prior m f P D) :
    EpisodeProcess f.channelStormRate f.channelStormLaw (fun ω => (D ω).channelStorm) P :=
  have _ := hD.prob
  episodeProcess_of_isEpisodePath f.channelStormRate_nonneg hD.channelStorm_law

/-- The tail of the backlog of the storms of the shared channel over a window, when the storm
lengths have a sub-exponential law with constants `θ, M` and the storm rate satisfies
`channelStormRate * (M - 1) ≤ θ`. -/
theorem streaming_channelStorm_window_tail (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (t : Time) {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (B' : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), B + B' < GenerativeWorld.backlog (D ω).channelStorm T}
      ≤ backlogWindowTail f.channelStormRate θ M W B B' :=
  measure_backlog_window_gt_le (streaming_channelStorm_episode hD) hsubC hstC t hW hB B'

/-- The tail of the backlog of the outages of a link over a window. -/
theorem streaming_outage_window_tail (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (i j : H) (t : Time) {W B : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B) (B' : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), B + B' < GenerativeWorld.backlog ((D ω).outage i j) T}
      ≤ backlogWindowTail (f.outageRate i j) θ M W B B' :=
  measure_backlog_window_gt_le (streaming_outage_episode hD i j) (hsub.outage i j)
    (hst.outage i j) t hW hB B'

/-- The tail of the shared outgoing jitter of a host over a window. -/
theorem streaming_txJitter_window_tail (hD : StreamingWorld.Prior m f P D) {θj Mj θc : ℝ}
    (hjit : JitterSubExp f θj Mj) (hθc : 0 < θc) (h : H) (t : Time) {W : ℝ} (hW : 0 ≤ W)
    (N : ℕ) (J : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), J < (D ω).txJitter h T}
      ≤ redrawnWindowTail (f.txJitterRate h) θc W N θj Mj J :=
  have _ := hD.prob
  (measure_redrawn_window_gt_le (f.txJitterRate_nonneg h) (hD.txJitterCount_law h)
    (hD.txJitterLevel_law h) (streaming_indep_txJitter hD h) hθc t hW N J).trans
    (add_le_add le_rfl (by gcongr; exact (hjit.tx h).measure_Ioi_le J))

/-- The tail of the shared incoming jitter of a host over a window. -/
theorem streaming_rxJitter_window_tail (hD : StreamingWorld.Prior m f P D) {θj Mj θc : ℝ}
    (hjit : JitterSubExp f θj Mj) (hθc : 0 < θc) (h : H) (t : Time) {W : ℝ} (hW : 0 ≤ W)
    (N : ℕ) (J : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), J < (D ω).rxJitter h T}
      ≤ redrawnWindowTail (f.rxJitterRate h) θc W N θj Mj J :=
  have _ := hD.prob
  (measure_redrawn_window_gt_le (f.rxJitterRate_nonneg h) (hD.rxJitterCount_law h)
    (hD.rxJitterLevel_law h) (streaming_indep_rxJitter hD h) hθc t hW N J).trans
    (add_le_add le_rfl (by gcongr; exact (hjit.rx h).measure_Ioi_le J))

/-- The tail of the own jitter of a link over a window. -/
theorem streaming_linkJitter_window_tail (hD : StreamingWorld.Prior m f P D) {θj Mj θc : ℝ}
    (hjit : JitterSubExp f θj Mj) (hθc : 0 < θc) (i j : H) (t : Time) {W : ℝ} (hW : 0 ≤ W)
    (N : ℕ) (J : ℝ) :
    P {ω | ∃ T ∈ Set.Icc t (t + W), J < (D ω).jitter i j T}
      ≤ redrawnWindowTail (f.jitterRate i j) θc W N θj Mj J :=
  have _ := hD.prob
  (measure_redrawn_window_gt_le (f.jitterRate_pos i j).le (hD.jitterCount_law i j)
    (hD.jitterLevel_law i j) (streaming_indep_linkJitter hD i j) hθc t hW N J).trans
    (add_le_add le_rfl (by gcongr; exact (hjit.link i j).measure_Ioi_le J))

/-- Some of `n` messages of a link has a per-message jitter above `J` with probability
at most `n Mj exp (-θj J)`. -/
theorem streaming_pktJitter_some_tail (hD : StreamingWorld.Prior m f P D) {θj Mj : ℝ}
    (hjit : JitterSubExp f θj Mj) (i j : H) {n : ℕ} (q : Fin n → ℕ) (J : ℝ) :
    P (⋃ k, {ω | J < (D ω).pktJitter i j (q k)})
      ≤ (n : ℝ≥0∞) * ENNReal.ofReal (Mj * Real.exp (-θj * J)) := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ k, P {ω | J < (D ω).pktJitter i j (q k)}
      ≤ ∑ _k : Fin n, ENNReal.ofReal (Mj * Real.exp (-θj * J)) := Finset.sum_le_sum fun k _ =>
        measure_lt_le_of_hasLaw (streaming_pktJitter_law hD i j (q k)) (hjit.pkt i j) J
    _ = (n : ℝ≥0∞) * ENNReal.ofReal (Mj * Real.exp (-θj * J)) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **A delivery that can fail through the pauses, outages, jitters and drops of the streaming
model.** Let a message from host `a` to host `b`, sent as `n` copies with distinct message
indices `q k` of the link, be missed only if, somewhere in the window `[t, t + W]`,
the backlog of the pauses of `a`, of the link, of `b` or of the outages of the link
exceeds `B₁ + B₁'`, `B₂ + B₂'`, `B₃ + B₃'` or `B₄ + B₄'`, or the shared outgoing jitter of
`a`, the own jitter of the link or the shared incoming jitter of `b` exceeds `J₁`, `J₂`
or `J₃`, or the per-message jitter of a copy exceeds `J₄`, or every copy is dropped.
Then it is missed with probability at most the sum of the four backlog tails over the
window, the three tails of the redrawn jitters over the window (with `N` redraws
allowed and Chernoff exponent `θc > 0` for the redraw counts), `n Mj exp (-θj J₄)` and
`p ^ n`, for the loss probability `p` of the link. Which events a protocol's delivery
can fail through is the hypothesis `hrec`; the storms are not among them.
`observed_le_of_budgets` gives the time at which the model delivers a message, storms
included. -/
theorem streaming_full_delivery_miss_prob_le (hD : StreamingWorld.Prior m f P D)
    {θ M θj Mj θc : ℝ} (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hjit : JitterSubExp f θj Mj) (hθc : 0 < θc) (a b : H) (t : Time) {W : ℝ} (hW : 0 ≤ W)
    (N : ℕ) {B₁ B₂ B₃ B₄ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hB₄ : 0 ≤ B₄)
    (B₁' B₂' B₃' B₄' J₁ J₂ J₃ J₄ : ℝ) {n : ℕ} {q : Fin n → ℕ} (hq : Function.Injective q)
    {missed : Set Ω}
    (hrec : ∀ ω,
      (∀ T ∈ Set.Icc t (t + W), GenerativeWorld.backlog ((D ω).hostPaused a) T ≤ B₁ + B₁') →
      (∀ T ∈ Set.Icc t (t + W), GenerativeWorld.backlog ((D ω).linkPaused a b) T ≤ B₂ + B₂') →
      (∀ T ∈ Set.Icc t (t + W), GenerativeWorld.backlog ((D ω).hostPaused b) T ≤ B₃ + B₃') →
      (∀ T ∈ Set.Icc t (t + W), GenerativeWorld.backlog ((D ω).outage a b) T ≤ B₄ + B₄') →
      (∀ T ∈ Set.Icc t (t + W), (D ω).txJitter a T ≤ J₁) →
      (∀ T ∈ Set.Icc t (t + W), (D ω).jitter a b T ≤ J₂) →
      (∀ T ∈ Set.Icc t (t + W), (D ω).rxJitter b T ≤ J₃) →
      (∀ k, (D ω).pktJitter a b (q k) ≤ J₄) →
      (∃ k, (D ω).dropped a b (q k) = false) → ω ∉ missed) :
    P missed ≤ backlogWindowTail (f.hostPauseRate a) θ M W B₁ B₁'
      + backlogWindowTail (f.linkPauseRate a b) θ M W B₂ B₂'
      + backlogWindowTail (f.hostPauseRate b) θ M W B₃ B₃'
      + backlogWindowTail (f.outageRate a b) θ M W B₄ B₄'
      + redrawnWindowTail (f.txJitterRate a) θc W N θj Mj J₁
      + redrawnWindowTail (f.jitterRate a b) θc W N θj Mj J₂
      + redrawnWindowTail (f.rxJitterRate b) θc W N θj Mj J₃
      + (n : ℝ≥0∞) * ENNReal.ofReal (Mj * Real.exp (-θj * J₄))
      + ENNReal.ofReal (f.lossProbability a b ^ n) := by
  have hcover : missed ⊆
      {ω | ∃ T ∈ Set.Icc t (t + W), B₁ + B₁' < GenerativeWorld.backlog ((D ω).hostPaused a) T}
      ∪ {ω | ∃ T ∈ Set.Icc t (t + W),
          B₂ + B₂' < GenerativeWorld.backlog ((D ω).linkPaused a b) T}
      ∪ {ω | ∃ T ∈ Set.Icc t (t + W), B₃ + B₃' < GenerativeWorld.backlog ((D ω).hostPaused b) T}
      ∪ {ω | ∃ T ∈ Set.Icc t (t + W), B₄ + B₄' < GenerativeWorld.backlog ((D ω).outage a b) T}
      ∪ {ω | ∃ T ∈ Set.Icc t (t + W), J₁ < (D ω).txJitter a T}
      ∪ {ω | ∃ T ∈ Set.Icc t (t + W), J₂ < (D ω).jitter a b T}
      ∪ {ω | ∃ T ∈ Set.Icc t (t + W), J₃ < (D ω).rxJitter b T}
      ∪ (⋃ k, {ω | J₄ < (D ω).pktJitter a b (q k)})
      ∪ ⋂ k : Fin n, {ω | (D ω).dropped a b (q k) = true} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, not_or,
      not_exists, not_and, not_lt, not_forall, Bool.not_eq_true] at hnot
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨k, hk⟩⟩ := hnot
    exact hrec ω h1 h2 h3 h4 h5 h6 h7 h8 ⟨k, hk⟩ hω
  refine (measure_mono hcover).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_ (streaming_all_dropped_le hD a b hq))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_pktJitter_some_tail hD hjit a b q J₄))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_rxJitter_window_tail hD hjit hθc b t hW N J₃))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_linkJitter_window_tail hD hjit hθc a b t hW N J₂))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_txJitter_window_tail hD hjit hθc a t hW N J₁))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_outage_window_tail hD hsub hst a b t hW hB₄ B₄'))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_hostPause_window_tail hD hsub hst b t hW hB₃ B₃'))
  exact (measure_union_le _ _).trans (add_le_add
    (streaming_hostPause_window_tail hD hsub hst a t hW hB₁ B₁')
    (streaming_linkPause_window_tail hD hsub hst a b t hW hB₂ B₂'))


/-- **When the model hands a message to its receiver, from budgets of its delays.**
Let a message from `a` to `b` with index `q` be sent at true time `s`, and let the
window `[s, s + W]`, `W ≥ 0`, be long enough:
`B₁ + B₂ + stormCoupling a b * B_st + channelCoupling a b * B_ch + J₁ + roundTrip a b
+ (1 + stormJitterFactor a b + channelJitterFactor a b) * J₂ + J₄ + J₃ ≤ W`, and
`B₁ + roundTrip a sender ≤ W`, so that it contains the time at which the message accesses the
shared channel. If over the window the backlogs of the pauses of `a`, of the link and of `b`
stay within `B₁`, `B₂`, `B₃`, the backlogs of the storms of the shared medium of `a` and of the
shared channel stay within `B_st` and `B_ch`, the shared outgoing jitter of `a`, the own jitter of
the link and the shared incoming jitter of `b` stay within `J₁`, `J₂`, `J₃`, and the per-message
jitter is at most `J₄`, then the program of `b` handles the message by `s` plus all these budgets
and `roundTrip a b`: a storm adds its contention delay (`stormCoupling a b` or
`channelCoupling a b` times its backlog), and the two storms scale the own jitter of the link by at
most `1 + stormJitterFactor a b + channelJitterFactor a b`. -/
theorem observed_le_of_budgets {d : StreamingWorld.Draw H R} (hd : d.Shaped f) {a b : H}
    {q : ℕ} {s W B₁ B₂ B₃ B_st B_ch J₁ J₂ J₃ J₄ : ℝ} (hW0 : 0 ≤ W)
    (hW : B₁ + B₂ + f.stormCoupling a b * B_st + f.channelCoupling a b * B_ch + J₁
      + f.roundTrip a b + (1 + f.stormJitterFactor a b + f.channelJitterFactor a b) * J₂
      + J₄ + J₃ ≤ W)
    (hWc : B₁ + f.roundTrip a m.sender ≤ W)
    (h1 : ∀ T ∈ Set.Icc s (s + W), GenerativeWorld.backlog (d.hostPaused a) T ≤ B₁)
    (h2 : ∀ T ∈ Set.Icc s (s + W), GenerativeWorld.backlog (d.linkPaused a b) T ≤ B₂)
    (h3 : ∀ T ∈ Set.Icc s (s + W), GenerativeWorld.backlog (d.hostPaused b) T ≤ B₃)
    (h4 : ∀ T ∈ Set.Icc s (s + W), GenerativeWorld.backlog (d.mediumStorm a) T ≤ B_st)
    (h5 : ∀ T ∈ Set.Icc s (s + W), GenerativeWorld.backlog d.channelStorm T ≤ B_ch)
    (h6 : ∀ T ∈ Set.Icc s (s + W), d.txJitter a T ≤ J₁)
    (h7 : ∀ T ∈ Set.Icc s (s + W), d.jitter a b T ≤ J₂)
    (h8 : ∀ T ∈ Set.Icc s (s + W), d.rxJitter b T ≤ J₃) (h9 : d.pktJitter a b q ≤ J₄) :
    d.observed f a b s q
      ≤ s + (B₁ + B₂ + f.stormCoupling a b * B_st + f.channelCoupling a b * B_ch + J₁
        + f.roundTrip a b + (1 + f.stormJitterFactor a b + f.channelJitterFactor a b) * J₂
        + J₄ + J₃ + B₃) := by
  have hs : s ∈ Set.Icc s (s + W) := ⟨le_rfl, by linarith⟩
  have hb0 := StreamingWorld.backlog_nonneg
  have htx0 : ∀ T, 0 ≤ d.txJitter a T := fun T => hd.txJitterLevel_nonneg a _
  have hrx0 : ∀ T, 0 ≤ d.rxJitter b T := fun T => hd.rxJitterLevel_nonneg b _
  have hl0 : ∀ T, 0 ≤ d.jitter a b T := fun T => hd.jitterLevel_nonneg a b _
  have hp0 : 0 ≤ d.pktJitter a b q := hd.pktJitter_nonneg a b q
  have hB₂ : 0 ≤ B₂ := (hb0 _ s).trans (h2 s hs)
  have hJ₁ : 0 ≤ J₁ := (htx0 s).trans (h6 s hs)
  have hJ₂ : 0 ≤ J₂ := (hl0 s).trans (h7 s hs)
  have hJ₃ : 0 ≤ J₃ := (hrx0 s).trans (h8 s hs)
  have hJ₄ : 0 ≤ J₄ := hp0.trans h9
  have hcpl := f.stormCoupling_nonneg a b
  have hcplc := f.channelCoupling_nonneg a b
  have hfac := f.stormJitterFactor_nonneg a b
  have hfacc := f.channelJitterFactor_nonneg a b
  have hBst : 0 ≤ f.stormCoupling a b * B_st := mul_nonneg hcpl ((hb0 _ s).trans (h4 s hs))
  have hBch : 0 ≤ f.channelCoupling a b * B_ch := mul_nonneg hcplc ((hb0 _ s).trans (h5 s hs))
  have hJ₂' : 0 ≤ (1 + f.stormJitterFactor a b + f.channelJitterFactor a b) * J₂ :=
    mul_nonneg (by linarith) hJ₂
  have hrt := (f.roundTrip_pos a b).le
  have hsplit := hd.split_mem a b
  have hsp : d.split a b * f.roundTrip a b ≤ f.roundTrip a b :=
    mul_le_of_le_one_left hrt hsplit.2.le
  have hsp0 : 0 ≤ d.split a b * f.roundTrip a b := mul_nonneg hsplit.1.le hrt
  -- The message leaves `a` after the backlog of `a` at `s`.
  have hv₁0 := hb0 (d.hostPaused a) s
  have hv₁ := h1 s hs
  have hleaves : d.leaves a s = s + GenerativeWorld.backlog (d.hostPaused a) s := rfl
  have hLw : d.leaves a s ∈ Set.Icc s (s + W) := ⟨by linarith, by linarith⟩
  -- It accesses the shared channel up to `roundTrip a sender` after that.
  have hrtc := (f.roundTrip_pos a m.sender).le
  have hspc : d.split a m.sender * f.roundTrip a m.sender ≤ f.roundTrip a m.sender :=
    mul_le_of_le_one_left hrtc (hd.split_mem a m.sender).2.le
  have hspc0 : 0 ≤ d.split a m.sender * f.roundTrip a m.sender :=
    mul_nonneg (hd.split_mem a m.sender).1.le hrtc
  have hchT : d.channelTime f a s
      = d.leaves a s + d.split a m.sender * f.roundTrip a m.sender := rfl
  have hCw : d.channelTime f a s ∈ Set.Icc s (s + W) := ⟨by linarith, by linarith⟩
  -- It is released onto the link after the backlog of the link when it leaves.
  have hv₂0 := hb0 (d.linkPaused a b) (d.leaves a s)
  have hv₂ := h2 _ hLw
  have hrel : d.released a b s
      = d.leaves a s + GenerativeWorld.backlog (d.linkPaused a b) (d.leaves a s) := rfl
  have hRw : d.released a b s ∈ Set.Icc s (s + W) := ⟨by linarith, by linarith⟩
  -- It reaches the incoming interface of `b` after the contention delays of a storm of the
  -- medium of `a` and of a storm of the shared channel, the shared outgoing jitter of `a`, the
  -- least delay of the direction, the own jitter of the link, scaled during the storms, and its
  -- own jitter.
  have htx := h6 _ hLw
  have hlk := h7 _ hRw
  have htxl := htx0 (d.leaves a s)
  have hlkl := hl0 (d.released a b s)
  set sb := GenerativeWorld.backlog (d.mediumStorm a) (d.leaves a s) with hsb_def
  have hsb0 : 0 ≤ sb := hb0 _ _
  have hsb : sb ≤ B_st := h4 _ hLw
  set chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f a s) with hchb_def
  have hchb0 : 0 ≤ chb := hb0 _ _
  have hchb : chb ≤ B_ch := h5 _ hCw
  set js : ℝ := 1 + (if 0 < sb then f.stormJitterFactor a b else 0)
    + (if 0 < chb then f.channelJitterFactor a b else 0) with hjs_def
  have hjs1 : 1 ≤ js := by rw [hjs_def]; split_ifs <;> linarith
  have hjsle : js ≤ 1 + f.stormJitterFactor a b + f.channelJitterFactor a b := by
    rw [hjs_def]; split_ifs <;> linarith
  have hst_le : f.stormCoupling a b * sb ≤ f.stormCoupling a b * B_st :=
    mul_le_mul_of_nonneg_left hsb hcpl
  have hst0 : 0 ≤ f.stormCoupling a b * sb := mul_nonneg hcpl hsb0
  have hch_le : f.channelCoupling a b * chb ≤ f.channelCoupling a b * B_ch :=
    mul_le_mul_of_nonneg_left hchb hcplc
  have hch0 : 0 ≤ f.channelCoupling a b * chb := mul_nonneg hcplc hchb0
  have hjit_le : js * d.jitter a b (d.released a b s)
      ≤ (1 + f.stormJitterFactor a b + f.channelJitterFactor a b) * J₂ :=
    mul_le_mul hjsle hlk hlkl (by linarith)
  have hjit0 : 0 ≤ js * d.jitter a b (d.released a b s) := mul_nonneg (by linarith) hlkl
  have harr : d.arrivesAtRx f a b s q = d.released a b s + f.stormCoupling a b * sb
      + f.channelCoupling a b * chb
      + d.txJitter a (d.leaves a s) + d.split a b * f.roundTrip a b
      + js * d.jitter a b (d.released a b s) + d.pktJitter a b q := rfl
  have harrle : d.arrivesAtRx f a b s q
      ≤ s + (B₁ + B₂ + f.stormCoupling a b * B_st + f.channelCoupling a b * B_ch + J₁
        + f.roundTrip a b + (1 + f.stormJitterFactor a b + f.channelJitterFactor a b) * J₂
        + J₄) := by linarith
  have hAw : d.arrivesAtRx f a b s q ∈ Set.Icc s (s + W) := ⟨by linarith, by linarith⟩
  -- It reaches the kernel of `b` after the shared incoming jitter of `b`.
  have hrx := h8 _ hAw
  have hrxl := hrx0 (d.arrivesAtRx f a b s q)
  have hreach : d.reaches f a b s q
      = d.arrivesAtRx f a b s q + d.rxJitter b (d.arrivesAtRx f a b s q) := rfl
  have hRchw : d.reaches f a b s q ∈ Set.Icc s (s + W) := ⟨by linarith, by linarith⟩
  -- The program of `b` handles it after the backlog of `b` when it reaches `b`.
  have hv₃ := h3 _ hRchw
  have hobs : d.observed f a b s q = d.reaches f a b s q
      + GenerativeWorld.backlog (d.hostPaused b) (d.reaches f a b s q) := rfl
  linarith

/-- **The tail of the delay of a message in the streaming model.** A message from host
`a` to host `b` with index `q`, sent at true time `s`, is handled by the program of
`b` later than `s + Δ`, where `Δ` is `roundTrip a b` plus the budgets `B₁ + B₁'` of the
backlog of `a`, `B₂ + B₂'` of the backlog of the link, `stormCoupling a b * (B_st + B_st')`
for the backlog `B_st + B_st'` of the storms of the shared medium of `a`,
`channelCoupling a b * (B_ch + B_ch')` for the backlog `B_ch + B_ch'` of the storms of the shared
channel, `J₁`, `(1 + stormJitterFactor a b + channelJitterFactor a b) * J₂`, `J₄`, `J₃` of the four
jitters and `B₃ + B₃'` of the backlog of `b`, with probability at most the sum of the tails of these
nine delays over a window `[s, s + W]` that contains the times at which the message accesses the
shared channel and reaches `b`. The storm lengths of `a` and of the channel have sub-exponential
laws with constants `θ, M`, and `stormRate a * (M - 1) ≤ θ`, `channelStormRate * (M - 1) ≤ θ`. -/
theorem streaming_observed_late_prob_le (hD : StreamingWorld.Prior m f P D)
    {θ M θj Mj θc : ℝ} (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hjit : JitterSubExp f θj Mj) (hθc : 0 < θc) (a b : H)
    (hsubS : SubExpLaw (f.stormLaw a) θ M) (hstS : f.stormRate a * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (s : Time) (q : ℕ) {W : ℝ}
    (hW0 : 0 ≤ W) (N : ℕ) {B₁ B₂ B₃ B_st B_ch : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hB_st : 0 ≤ B_st) (hB_ch : 0 ≤ B_ch) (B₁' B₂' B₃' B_st' B_ch' J₁ J₂ J₃ J₄ : ℝ)
    (hW : B₁ + B₁' + (B₂ + B₂') + f.stormCoupling a b * (B_st + B_st')
      + f.channelCoupling a b * (B_ch + B_ch') + J₁ + f.roundTrip a b
      + (1 + f.stormJitterFactor a b + f.channelJitterFactor a b) * J₂ + J₄ + J₃ ≤ W)
    (hWc : B₁ + B₁' + f.roundTrip a m.sender ≤ W) :
    P {ω | s + (B₁ + B₁' + (B₂ + B₂') + f.stormCoupling a b * (B_st + B_st')
        + f.channelCoupling a b * (B_ch + B_ch') + J₁ + f.roundTrip a b
        + (1 + f.stormJitterFactor a b + f.channelJitterFactor a b) * J₂ + J₄ + J₃
        + (B₃ + B₃')) < (D ω).observed f a b s q}
      ≤ backlogWindowTail (f.hostPauseRate a) θ M W B₁ B₁'
        + backlogWindowTail (f.linkPauseRate a b) θ M W B₂ B₂'
        + backlogWindowTail (f.hostPauseRate b) θ M W B₃ B₃'
        + backlogWindowTail (f.stormRate a) θ M W B_st B_st'
        + backlogWindowTail f.channelStormRate θ M W B_ch B_ch'
        + redrawnWindowTail (f.txJitterRate a) θc W N θj Mj J₁
        + redrawnWindowTail (f.jitterRate a b) θc W N θj Mj J₂
        + redrawnWindowTail (f.rxJitterRate b) θc W N θj Mj J₃
        + ENNReal.ofReal (Mj * Real.exp (-θj * J₄)) := by
  have hcover : {ω | s + (B₁ + B₁' + (B₂ + B₂') + f.stormCoupling a b * (B_st + B_st')
        + f.channelCoupling a b * (B_ch + B_ch') + J₁ + f.roundTrip a b
        + (1 + f.stormJitterFactor a b + f.channelJitterFactor a b) * J₂ + J₄ + J₃
        + (B₃ + B₃')) < (D ω).observed f a b s q} ⊆
      {ω | ∃ T ∈ Set.Icc s (s + W), B₁ + B₁' < GenerativeWorld.backlog ((D ω).hostPaused a) T}
      ∪ {ω | ∃ T ∈ Set.Icc s (s + W),
          B₂ + B₂' < GenerativeWorld.backlog ((D ω).linkPaused a b) T}
      ∪ {ω | ∃ T ∈ Set.Icc s (s + W), B₃ + B₃' < GenerativeWorld.backlog ((D ω).hostPaused b) T}
      ∪ {ω | ∃ T ∈ Set.Icc s (s + W),
          B_st + B_st' < GenerativeWorld.backlog ((D ω).mediumStorm a) T}
      ∪ {ω | ∃ T ∈ Set.Icc s (s + W),
          B_ch + B_ch' < GenerativeWorld.backlog (D ω).channelStorm T}
      ∪ {ω | ∃ T ∈ Set.Icc s (s + W), J₁ < (D ω).txJitter a T}
      ∪ {ω | ∃ T ∈ Set.Icc s (s + W), J₂ < (D ω).jitter a b T}
      ∪ {ω | ∃ T ∈ Set.Icc s (s + W), J₃ < (D ω).rxJitter b T}
      ∪ {ω | J₄ < (D ω).pktJitter a b q} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hnot
    exact absurd (observed_le_of_budgets (hD.shaped ω) hW0 hW hWc h1 h2 h3 h4 h5 h6 h7 h8 h9)
      (not_le.mpr hω)
  refine (measure_mono hcover).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_
    (measure_lt_le_of_hasLaw (streaming_pktJitter_law hD a b q) (hjit.pkt a b) J₄))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_rxJitter_window_tail hD hjit hθc b s hW0 N J₃))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_linkJitter_window_tail hD hjit hθc a b s hW0 N J₂))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_txJitter_window_tail hD hjit hθc a s hW0 N J₁))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_channelStorm_window_tail hD hsubC hstC s hW0 hB_ch B_ch'))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_mediumStorm_window_tail hD a hsubS hstS s hW0 hB_st B_st'))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_hostPause_window_tail hD hsub hst b s hW0 hB₃ B₃'))
  exact (measure_union_le _ _).trans (add_le_add
    (streaming_hostPause_window_tail hD hsub hst a s hW0 hB₁ B₁')
    (streaming_linkPause_window_tail hD hsub hst a b s hW0 hB₂ B₂'))

end Delivery

section Fifo

/-- The sequence `x` shifted by `k` places: `n ↦ x (n + k)`. -/
def shiftSeq (k : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun n => x (n + k)

/-- Shifting sequences is measurable. -/
theorem measurable_shiftSeq (k : ℕ) : Measurable (shiftSeq k) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n + k)

/-- Shifting `i` times by `k` places shifts by `k i` places. -/
theorem iterate_shiftSeq (k i : ℕ) (x : ℕ → ℝ) :
    (shiftSeq k)^[i] x = fun n => x (n + k * i) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    funext n
    simp only [shiftSeq]
    congr 1
    ring

/-- **Shifting an i.i.d. sequence preserves its law.** -/
theorem measurePreserving_shiftSeq (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (shiftSeq k) (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.infinitePi fun _ : ℕ => μ) := by
  refine ⟨measurable_shiftSeq k, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_shiftSeq k)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : shiftSeq k ⁻¹' Set.pi (↑s) t
      = Set.pi ↑(s.map (addRightEmbedding k)) (fun j => t (j - k)) := by
    ext x
    simp [shiftSeq, Set.mem_pi]
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ => μ) (t := fun j => t (j - k))
    (fun i _ => ht (i - k)),
    Finset.prod_map]
  simp [addRightEmbedding]


/-- Requests at least `δ` apart: `ρ b' + (b - b') δ ≤ ρ b` for `b' ≤ b`. -/
theorem add_mul_le_of_spacing {ρ : ℕ → ℝ} {δ : ℝ} (hρ : ∀ b, ρ b + δ ≤ ρ (b + 1)) {b' b : ℕ}
    (h : b' ≤ b) : ρ b' + ((b - b' : ℕ) : ℝ) * δ ≤ ρ b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := hρ n
    rw [Nat.sub_add_comm hn]
    push_cast
    linarith

/-- **How many requests a first-in-first-out queue handles late.** Let request `b` be
raised at `ρ b`, consecutive requests at least `δ > 0` apart, and let request `b` be
handled at the running maximum over `b' ≤ b` of `ρ b' + y b'`, where `y b'` is the
handling jitter of request `b'`. Among the first `K` requests, at most
`∑_{b' < K} ⌈(y b' - L) / δ⌉₊` are handled more than `L` after they are raised: a late
handling of request `b` comes from a request `b' ≤ b` whose jitter exceeds
`L + (b - b') δ`. -/
theorem card_fifo_late_le {ρ y : ℕ → ℝ} {δ L : ℝ} (hδ : 0 < δ)
    (hρ : ∀ b, ρ b + δ ≤ ρ (b + 1)) (K : ℕ) :
    ((Finset.range K).filter fun b =>
        L < StreamingWorld.fifoMax (fun b' => ρ b' + y b') b - ρ b).card
      ≤ ∑ b' ∈ Finset.range K, ⌈(y b' - L) / δ⌉₊ := by
  classical
  have hsub : ((Finset.range K).filter fun b =>
        L < StreamingWorld.fifoMax (fun b' => ρ b' + y b') b - ρ b)
      ⊆ (Finset.range K).biUnion fun b' => Finset.Ico b' (b' + ⌈(y b' - L) / δ⌉₊) := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hbK, hlate⟩ := hb
    obtain ⟨b', hb', hmax⟩ := Finset.exists_mem_eq_sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero b)) (fun b' => ρ b' + y b')
    have hb'b : b' ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
    have hsp := add_mul_le_of_spacing hρ hb'b
    have hfifo : StreamingWorld.fifoMax (fun b' => ρ b' + y b') b = ρ b' + y b' := hmax
    rw [hfifo] at hlate
    have hlt : ((b - b' : ℕ) : ℝ) < (y b' - L) / δ := by
      rw [lt_div_iff₀ hδ]; linarith
    have hceil : b - b' < ⌈(y b' - L) / δ⌉₊ := Nat.lt_ceil.mpr hlt
    exact Finset.mem_biUnion.mpr ⟨b', Finset.mem_range.mpr (lt_of_le_of_lt hb'b hbK),
      Finset.mem_Ico.mpr ⟨hb'b, by omega⟩⟩
  calc _ ≤ ((Finset.range K).biUnion fun b' => Finset.Ico b' (b' + ⌈(y b' - L) / δ⌉₊)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ b' ∈ Finset.range K, (Finset.Ico b' (b' + ⌈(y b' - L) / δ⌉₊)).card :=
        Finset.card_biUnion_le
    _ = ∑ b' ∈ Finset.range K, ⌈(y b' - L) / δ⌉₊ := by simp

/-- **From a rate per item to a rate per second.** Let `S n` be a nondecreasing
finite total over the first `n` items, and let at most `c T + e` items come before
time `T`, for finite `c ≠ 0` and `e`. Then the limit superior of `S (K T) / T` is at
most `c` times the limit superior of `S n / n`. -/
theorem limsup_comp_div_le {S : ℕ → ℝ≥0∞} (hS : Monotone S) (hfin : ∀ n, S n ≠ ⊤)
    {K : ℕ → ℕ} {c e : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) (he : e ≠ ⊤)
    (hK : ∀ T, (K T : ℝ≥0∞) ≤ c * T + e) :
    limsup (fun T : ℕ => S (K T) / T) atTop ≤ c * limsup (fun n : ℕ => S n / n) atTop := by
  set A := limsup (fun n : ℕ => S n / n) atTop
  have key : ∀ a' : ℝ≥0∞, A < a' → a' ≠ ⊤ →
      limsup (fun T : ℕ => S (K T) / T) atTop ≤ c * a' := by
    intro a' hA ha'
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hA)
    have hbound : ∀ T, S (K T) ≤ (S N₀ + a' * e) + a' * c * T := by
      intro T
      rcases le_or_gt (K T) N₀ with h | h
      · exact (hS h).trans (le_self_add.trans le_self_add)
      · have h1 := hN₀ (K T) h.le
        have hK0 : (K T : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show K T ≠ 0 by omega)
        rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _))] at h1
        calc S (K T) ≤ a' * K T := h1.le
          _ ≤ a' * (c * T + e) := by gcongr; exact hK T
          _ = a' * e + a' * c * T := by ring
          _ ≤ (S N₀ + a' * e) + a' * c * T := by gcongr; exact le_add_self
    have hx : S N₀ + a' * e ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfin N₀, ENNReal.mul_ne_top ha' he⟩
    have hlim : Tendsto (fun T : ℕ => (S N₀ + a' * e) * (T : ℝ≥0∞)⁻¹ + a' * c) atTop
        (𝓝 ((S N₀ + a' * e) * 0 + a' * c)) :=
      (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hx)).add
        tendsto_const_nhds
    calc limsup (fun T : ℕ => S (K T) / T) atTop
        ≤ limsup (fun T : ℕ => (S N₀ + a' * e) * (T : ℝ≥0∞)⁻¹ + a' * c) atTop := by
          refine limsup_le_limsup (eventually_atTop.mpr ⟨1, fun T hT => ?_⟩)
          have hT0 : (T : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
          calc S (K T) / T ≤ ((S N₀ + a' * e) + a' * c * T) / T := by gcongr; exact hbound T
            _ = (S N₀ + a' * e) * (T : ℝ≥0∞)⁻¹ + a' * c := by
              rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hT0 (ENNReal.natCast_ne_top _),
                div_eq_mul_inv]
      _ = (S N₀ + a' * e) * 0 + a' * c := hlim.limsup_eq
      _ = c * a' := by rw [mul_zero, zero_add, mul_comm]
  by_cases hA : A = ⊤
  · rw [hA, ENNReal.mul_top hc0]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεc : (ε : ℝ≥0∞) / c ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hε.ne', hc⟩
  have hεc' : (ε : ℝ≥0∞) / c ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hc0
  refine (key (A + ε / c) (ENNReal.lt_add_right hA hεc)
    (ENNReal.add_ne_top.mpr ⟨hA, hεc'⟩)).trans (le_of_eq ?_)
  rw [mul_add, ENNReal.mul_div_cancel hc0 hc]


/-- Every request raised before `T` has an index below `⌈(T - ρ 0) / δ⌉₊`, when
consecutive requests are at least `δ > 0` apart. -/
theorem lt_ceil_of_request_lt {ρ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hρ : ∀ b, ρ b + δ ≤ ρ (b + 1)) {b : ℕ} {T : ℝ} (hb : ρ b < T) :
    b < ⌈(T - ρ 0) / δ⌉₊ := by
  have h := add_mul_le_of_spacing hρ (Nat.zero_le b)
  rw [Nat.sub_zero] at h
  apply Nat.lt_ceil.mpr
  rw [lt_div_iff₀ hδ]; linarith

/-- At most `T / δ + |ρ 0| / δ + 1` requests come before `T`, in `ℝ≥0∞`. -/
theorem natCast_ceil_le {δ ρ₀ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ((⌈((T : ℝ) - ρ₀) / δ⌉₊ : ℕ) : ℝ≥0∞)
      ≤ ENNReal.ofReal δ⁻¹ * T + ENNReal.ofReal (|ρ₀| / δ + 1) := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h0 : 0 ≤ |ρ₀| / δ := div_nonneg (abs_nonneg _) hδ.le
  have hreal : ((⌈((T : ℝ) - ρ₀) / δ⌉₊ : ℕ) : ℝ) ≤ δ⁻¹ * T + (|ρ₀| / δ + 1) := by
    have ha : ((T : ℝ) - ρ₀) / δ ≤ δ⁻¹ * T + |ρ₀| / δ := by
      rw [sub_div, inv_mul_eq_div]
      have : -ρ₀ / δ ≤ |ρ₀| / δ := div_le_div_of_nonneg_right (neg_le_abs ρ₀) hδ.le
      linarith [show -(ρ₀ / δ) = -ρ₀ / δ from (neg_div δ ρ₀).symm]
    rcases le_or_gt 0 (((T : ℝ) - ρ₀) / δ) with hpos | hneg
    · linarith [Nat.ceil_lt_add_one hpos]
    · rw [Nat.ceil_eq_zero.mpr hneg.le, Nat.cast_zero]
      positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast T,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le),
    ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hδ.le) hT) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

section Streaming

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- **Averages over blocks of the handling jitter of a device (maximal ergodic
inequality).** For an observable `Γ` of the sequence of handling jitters of a device
and every stride `k`, the expected limit superior of the averages of `Γ` over that
sequence shifted by `0, k, 2k, …` blocks is at most the mean of `Γ` under the law of
the sequence. -/
theorem streaming_lintegral_limsup_deviceBlockShift (hD : StreamingWorld.Prior m f P D)
    (x : Option (Fin R)) (k : ℕ) {Γ : (ℕ → ℝ) → ℝ≥0∞} (hΓ : Measurable Γ) :
    ∫⁻ ω, limsup (fun n : ℕ => (∑ i ∈ Finset.range n,
        Γ (fun b => (D ω).deviceJitter x (b + k * i))) / n) atTop ∂P
      ≤ ∫⁻ y, Γ y ∂(Measure.infinitePi fun _ : ℕ => f.deviceJitterLaw x) := by
  have _ := hD.prob
  have hlaw := hD.deviceJitter_law x
  have hT : MeasurePreserving (shiftSeq k) (P.map fun ω => (D ω).deviceJitter x)
      (P.map fun ω => (D ω).deviceJitter x) := by
    rw [hlaw.map_eq]; exact measurePreserving_shiftSeq _ k
  have h := lintegral_orbitAverage_le hlaw.aemeasurable hT hΓ
  rw [hlaw.lintegral_comp hΓ.aemeasurable] at h
  refine (lintegral_congr fun ω => ?_).trans_le h
  simp only [orbitAverage, iterate_shiftSeq]

/-- **The mean rate of a function of the handling jitter of a device.** The expected
limit superior of the averages of `⌈(y b - L) / δ⌉₊` over the first `n` blocks `b` is
at most `∫ ⌈(y - L) / δ⌉₊ dμ(y)`, for the told law `μ` of the handling jitter. -/
theorem streaming_lintegral_limsup_avg_ceil_le (hD : StreamingWorld.Prior m f P D)
    (x : Option (Fin R)) (δ L : ℝ) :
    ∫⁻ ω, limsup (fun n : ℕ => (∑ b ∈ Finset.range n,
        ((⌈((D ω).deviceJitter x b - L) / δ⌉₊ : ℕ) : ℝ≥0∞)) / n) atTop ∂P
      ≤ ∫⁻ y, ((⌈(y - L) / δ⌉₊ : ℕ) : ℝ≥0∞) ∂(f.deviceJitterLaw x) := by
  have hφ : Measurable fun y : ℝ => ((⌈(y - L) / δ⌉₊ : ℕ) : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp
      (Nat.measurable_ceil.comp ((measurable_id.sub_const L).div_const δ))
  have hmain := streaming_lintegral_limsup_deviceBlockShift hD x 1
    (Γ := fun z : ℕ → ℝ => ((⌈(z 0 - L) / δ⌉₊ : ℕ) : ℝ≥0∞)) (hφ.comp (measurable_pi_apply 0))
  have hR : ∫⁻ z : ℕ → ℝ, ((⌈(z 0 - L) / δ⌉₊ : ℕ) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => f.deviceJitterLaw x)
      = ∫⁻ y, ((⌈(y - L) / δ⌉₊ : ℕ) : ℝ≥0∞) ∂(f.deviceJitterLaw x) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => f.deviceJitterLaw x) 0).lintegral_comp hφ
  refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (hmain.trans_eq hR)
  simp only [zero_add, one_mul]

/-- **The rate of late handlings in the queue of a device.** Let the requests `ρ ω b`
of a device be at least `δ > 0` apart, and let request `b` be handled, without the
pauses of the host, at the running maximum over `b' ≤ b` of `ρ ω b'` plus the handling
jitter of block `b'`. The expected limit superior over `K` of the fraction of the
first `K` requests handled more than `L` after they are raised is at most
`∫ ⌈(y - L) / δ⌉₊ dμ(y)`, for the told law `μ` of the handling jitter of the device.
`⌈z⌉₊` is `0` for `z ≤ 0`, so only jitters above `L` count; for a law with
sub-exponential tails the bound is exponentially small in `L`. -/
theorem streaming_fifo_late_rate_le (hD : StreamingWorld.Prior m f P D) (x : Option (Fin R))
    {ρ : Ω → ℕ → Time} {δ : ℝ} (hδ : 0 < δ) (hρ : ∀ ω b, ρ ω b + δ ≤ ρ ω (b + 1)) (L : ℝ) :
    ∫⁻ ω, limsup (fun K : ℕ => ((((Finset.range K).filter fun b => L <
        StreamingWorld.fifoMax (fun b' => ρ ω b' + (D ω).deviceJitter x b') b - ρ ω b).card
          : ℕ) : ℝ≥0∞) / K) atTop ∂P
      ≤ ∫⁻ y, ((⌈(y - L) / δ⌉₊ : ℕ) : ℝ≥0∞) ∂(f.deviceJitterLaw x) := by
  refine le_trans (lintegral_mono fun ω => ?_) (streaming_lintegral_limsup_avg_ceil_le hD x δ L)
  refine limsup_le_limsup (Eventually.of_forall fun K => ?_)
  gcongr
  exact_mod_cast card_fifo_late_le (y := (D ω).deviceJitter x) (L := L) hδ (hρ ω) K

/-- **The rate per second of late handlings in the queue of a device.** Under the
hypotheses of `streaming_fifo_late_rate_le`, the expected limit superior over whole
seconds `T` of the number of requests raised before `T` and handled more than `L`
after they are raised, divided by `T`, is at most `(1 / δ) ∫ ⌈(y - L) / δ⌉₊ dμ(y)`,
where `1 / δ` bounds the number of requests per second. Every request raised before
`T` has an index below `⌈(T - ρ ω 0) / δ⌉₊` (`lt_ceil_of_request_lt`), so the count
below is over all of them. -/
theorem streaming_fifo_late_rate_per_second_le (hD : StreamingWorld.Prior m f P D)
    (x : Option (Fin R)) {ρ : Ω → ℕ → Time} {δ : ℝ} (hδ : 0 < δ)
    (hρ : ∀ ω b, ρ ω b + δ ≤ ρ ω (b + 1)) (L : ℝ) :
    ∫⁻ ω, limsup (fun T : ℕ => ((((Finset.range ⌈((T : ℝ) - ρ ω 0) / δ⌉₊).filter fun b =>
        ρ ω b < T ∧ L < StreamingWorld.fifoMax (fun b' => ρ ω b' + (D ω).deviceJitter x b') b
          - ρ ω b).card : ℕ) : ℝ≥0∞) / T) atTop ∂P
      ≤ ENNReal.ofReal δ⁻¹ * ∫⁻ y, ((⌈(y - L) / δ⌉₊ : ℕ) : ℝ≥0∞) ∂(f.deviceJitterLaw x) := by
  have hc0 : ENNReal.ofReal δ⁻¹ ≠ 0 := by simp [hδ]
  have hpt : ∀ ω, limsup (fun T : ℕ => ((((Finset.range ⌈((T : ℝ) - ρ ω 0) / δ⌉₊).filter
        fun b => ρ ω b < T ∧ L < StreamingWorld.fifoMax
          (fun b' => ρ ω b' + (D ω).deviceJitter x b') b - ρ ω b).card : ℕ) : ℝ≥0∞) / T) atTop
      ≤ ENNReal.ofReal δ⁻¹ * limsup (fun n : ℕ => (∑ b ∈ Finset.range n,
          ((⌈((D ω).deviceJitter x b - L) / δ⌉₊ : ℕ) : ℝ≥0∞)) / n) atTop := by
    intro ω
    set S : ℕ → ℝ≥0∞ := fun n => ∑ b ∈ Finset.range n,
      ((⌈((D ω).deviceJitter x b - L) / δ⌉₊ : ℕ) : ℝ≥0∞) with hS
    have hSmono : Monotone S := fun a b hab =>
      Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    have hSfin : ∀ n, S n ≠ ⊤ := fun n =>
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.natCast_ne_top _
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun T => ?_))
      (limsup_comp_div_le hSmono hSfin hc0 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        (K := fun T : ℕ => ⌈((T : ℝ) - ρ ω 0) / δ⌉₊) (natCast_ceil_le hδ))
    gcongr
    have hcard := card_fifo_late_le (y := (D ω).deviceJitter x) (L := L) hδ (hρ ω)
      ⌈((T : ℝ) - ρ ω 0) / δ⌉₊
    have hsub : ((Finset.range ⌈((T : ℝ) - ρ ω 0) / δ⌉₊).filter fun b => ρ ω b < T ∧ L <
          StreamingWorld.fifoMax (fun b' => ρ ω b' + (D ω).deviceJitter x b') b - ρ ω b).card
        ≤ ((Finset.range ⌈((T : ℝ) - ρ ω 0) / δ⌉₊).filter fun b => L <
          StreamingWorld.fifoMax (fun b' => ρ ω b' + (D ω).deviceJitter x b') b - ρ ω b).card :=
      Finset.card_le_card fun b hb => by
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨hb.1, hb.2.2⟩
    simp only [hS]
    exact_mod_cast hsub.trans hcard
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal δ⁻¹ * limsup (fun n : ℕ => (∑ b ∈ Finset.range n,
          ((⌈((D ω).deviceJitter x b - L) / δ⌉₊ : ℕ) : ℝ≥0∞)) / n) atTop ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal δ⁻¹ * ∫⁻ ω, limsup (fun n : ℕ => (∑ b ∈ Finset.range n,
          ((⌈((D ω).deviceJitter x b - L) / δ⌉₊ : ℕ) : ℝ≥0∞)) / n) atTop ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr; exact streaming_lintegral_limsup_avg_ceil_le hD x δ L

end Streaming
end Fifo

/-! ## The requests of the speakers -/

section Requests

variable {m : StreamingWorld.Told H R} {f : StreamingWorld.Member m}
  {d : StreamingWorld.Draw H R}

/-- A device clock advances strictly. -/
theorem deviceReading_strictMono (hd : d.Shaped f) (x : Option (Fin R)) :
    StrictMono (d.deviceReading f x) := fun a b hab => by
  have h := (deviceReading_sub_mem hd x hab.le).1
  have : 0 < (b - a) * Real.exp (-m.clockTolerance) :=
    mul_pos (sub_pos.mpr hab) (Real.exp_pos _)
  linarith

/-- **Two events whose device readings differ by `Δ ≥ 0` are at least
`Δ exp (-tol)` apart in true time.** -/
theorem add_le_of_reading_step (hd : d.Shaped f) (x : Option (Fin R)) {u v Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hstep : d.deviceReading f x v - d.deviceReading f x u = Δ) :
    u + Δ * Real.exp (-m.clockTolerance) ≤ v := by
  have huv : u ≤ v := by
    by_contra hlt
    have := deviceReading_strictMono hd x (lt_of_not_ge hlt)
    linarith
  have hhi := (deviceReading_sub_mem hd x huv).2
  rw [hstep] at hhi
  have hE : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h := mul_le_mul_of_nonneg_right hhi (Real.exp_pos (-m.clockTolerance)).le
  rw [mul_assoc, hE, mul_one] at h
  linarith

/-- The requests of a speaker: `ρ b` is the true time at which the device of speaker
`r` requests block `b`, when its clock reads the request lead `speakerLead r` before
the first output sample of the block. -/
def IsRequests (w : World H R) (m : StreamingWorld.Told H R) (f : StreamingWorld.Member m)
    (d : StreamingWorld.Draw H R) (r : Fin R) (ρ : ℕ → Time) : Prop :=
  ∀ b, d.deviceReading f (some (m.device r)) ((w.speaker r).out ((w.speaker r).first b))
    - d.deviceReading f (some (m.device r)) (ρ b) = m.speakerLead r

/-- Every speaker of a world built from a draw has requests. -/
theorem exists_isRequests {w : World H R} (hw : StreamingWorld.Devices m f d w) (r : Fin R) :
    ∃ ρ, IsRequests w m f d r ρ :=
  ⟨fun b => (hw.speaker_asked r b).choose b, fun b => (hw.speaker_asked r b).choose_spec.1 b le_rfl⟩

/-- **Consecutive requests of a speaker are at least a block apart:** at least
`δ = devBlockSize / rate · exp (-tol)` seconds. -/
theorem request_add_le {w : World H R} (hw : StreamingWorld.Devices m f d w) (hd : d.Shaped f)
    (r : Fin R) {ρ : ℕ → Time} (hρ : IsRequests w m f d r ρ) (b : ℕ) :
    ρ b + m.devBlockSize (some (m.device r)) / m.rate * Real.exp (-m.clockTolerance)
      ≤ ρ (b + 1) := by
  have hk : (((w.speaker r).first (b + 1) : ℕ) : ℝ) - ((w.speaker r).first b : ℕ)
      = m.devBlockSize (some (m.device r)) := by
    rw [hw.speaker_first r (b + 1), hw.speaker_first r b]; push_cast; ring
  have h1 := hρ b
  have h2 := hρ (b + 1)
  have h3 := hw.speaker_out r ((w.speaker r).first b)
  have h4 := hw.speaker_out r ((w.speaker r).first (b + 1))
  have h5 : (((w.speaker r).first (b + 1) : ℕ) : ℝ) / m.rate
      - (((w.speaker r).first b : ℕ) : ℝ) / m.rate
        = m.devBlockSize (some (m.device r)) / m.rate := by
    rw [← sub_div, hk]
  refine add_le_of_reading_step hd (some (m.device r))
    (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le) ?_
  linarith

/-- **When the host of a speaker handles a request.** For the requests `ρ` of speaker
`r`, the host handles block `b` at the running maximum `q` over `b' ≤ b` of `ρ b'` plus
the handling jitter of block `b'`, delayed by the backlog of the pauses of the host at
`q`. -/
theorem asked_eq_fifoMax {w : World H R} (hw : StreamingWorld.Devices m f d w)
    (hd : d.Shaped f) (r : Fin R) {ρ : ℕ → Time} (hρ : IsRequests w m f d r ρ) (b : ℕ) :
    (w.speaker r).asked b
      = StreamingWorld.fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
        + GenerativeWorld.backlog (d.hostPaused (w.host r))
          (StreamingWorld.fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b) := by
  obtain ⟨ρ', hρ', hasked⟩ := hw.speaker_asked r b
  have hagree : StreamingWorld.fifoMax (fun b' => ρ' b' + d.deviceJitter (some (m.device r)) b') b
      = StreamingWorld.fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b := by
    unfold StreamingWorld.fifoMax
    refine Finset.sup'_congr _ rfl fun b' hb' => ?_
    have h1 := hρ' b' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'))
    have h2 := hρ b'
    have : ρ' b' = ρ b' := (deviceReading_strictMono hd _).injective (by linarith)
    rw [this]
  simp only at hasked
  rw [hasked, hagree]

end Requests

/-! ## Late handlings of the requests of a speaker -/

section SpeakerFifo

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- **The rate per second of late handlings of the requests of a speaker.** In the
worlds built from the streaming prior, let `ρ ω` be the requests of speaker `r`, and
let a request be handled late when the running maximum of the requests plus their
handling jitters, which is the time of `asked_eq_fifoMax` without the pauses of the
host, comes more than `L` after it. With the least spacing of the requests
`δ = blockSize / rate · exp (-tol)` (`request_add_le`), the expected limit superior over
whole seconds `T` of the number of requests raised before `T` and handled late,
divided by `T`, is at most `(rate exp tol / blockSize) ∫ ⌈(y - L) / δ⌉₊ dμ(y)`, for the
told law `μ` of the handling jitter of the device of the speaker. -/
theorem streaming_fifo_excess_bound (hD : StreamingWorld.Prior m f P D)
    {world : Ω → World H R} (hw : ∀ ω, StreamingWorld.Devices m f (D ω) (world ω)) (r : Fin R)
    {ρ : Ω → ℕ → Time} (hρ : ∀ ω, IsRequests (world ω) m f (D ω) r (ρ ω)) (L : ℝ) :
    ∫⁻ ω, limsup (fun T : ℕ => ((((Finset.range ⌈((T : ℝ) - ρ ω 0)
        / (m.devBlockSize (some (m.device r)) / m.rate * Real.exp (-m.clockTolerance))⌉₊).filter
          fun b => ρ ω b < T ∧ L < StreamingWorld.fifoMax
            (fun b' => ρ ω b' + (D ω).deviceJitter (some (m.device r)) b') b - ρ ω b).card
              : ℕ) : ℝ≥0∞) / T) atTop ∂P
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance / m.devBlockSize (some (m.device r)))
        * ∫⁻ y, ((⌈(y - L) / (m.devBlockSize (some (m.device r)) / m.rate
            * Real.exp (-m.clockTolerance))⌉₊ : ℕ) : ℝ≥0∞)
          ∂(f.deviceJitterLaw (some (m.device r))) := by
  have hbs : (0 : ℝ) < m.devBlockSize (some (m.device r)) := by
    exact_mod_cast m.devBlockSize_pos _
  have hδ : 0 < (m.devBlockSize (some (m.device r)) : ℝ) / m.rate * Real.exp (-m.clockTolerance) :=
    mul_pos (div_pos hbs m.rate_pos) (Real.exp_pos _)
  have hinv : ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate * Real.exp (-m.clockTolerance))⁻¹
      = m.rate * Real.exp m.clockTolerance / m.devBlockSize (some (m.device r)) := by
    rw [Real.exp_neg]
    field_simp
  rw [← hinv]
  exact streaming_fifo_late_rate_per_second_le hD (some (m.device r)) hδ
    (fun ω b => request_add_le (hw ω) (hD.shaped ω) r (hρ ω) b) L

end SpeakerFifo

/-! ## Values at predictable indices -/

section Predictable

variable {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]

/-- The information `G ω` together with the values of the sequence `X ω` before `j`. -/
def pastOf (G : Ω → γ) (X : Ω → ℕ → α) (j : ℕ) (ω : Ω) : γ × (Fin j → α) :=
  (G ω, fun i => X ω i)

/-- A random index `Q` is **predictable** for the sequence `X` given the information
`G` when, for every `j`, whether `Q = j` is determined by `G` and the values of `X`
before `j`. -/
def IsPredictable (G : Ω → γ) (X : Ω → ℕ → α) (Q : Ω → ℕ) : Prop :=
  ∀ j, MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] {ω | Q ω = j}

omit [MeasurableSpace Ω] in
/-- What is determined by the past before `i` is determined by the past before `j ≥ i`. -/
theorem comap_pastOf_mono (G : Ω → γ) (X : Ω → ℕ → α) {i j : ℕ} (hij : i ≤ j) :
    MeasurableSpace.comap (pastOf G X i) inferInstance
      ≤ MeasurableSpace.comap (pastOf G X j) inferInstance := by
  have hπ : Measurable fun p : γ × (Fin j → α) => (p.1, fun l : Fin i => p.2 (Fin.castLE hij l)) :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun l => (measurable_pi_apply _).comp measurable_snd)
  have hcomp : pastOf G X i
      = (fun p : γ × (Fin j → α) => (p.1, fun l : Fin i => p.2 (Fin.castLE hij l)))
        ∘ pastOf G X j := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hπ.comap_le

omit [MeasurableSpace Ω] in
/-- The value of `X` at `i < j` is determined by the past before `j`. -/
theorem measurableSet_eval_pastOf (G : Ω → γ) (X : Ω → ℕ → α) {i j : ℕ} (hij : i < j)
    {A : Set α} (hA : MeasurableSet A) :
    MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] {ω | X ω i ∈ A} :=
  MeasurableSpace.measurableSet_comap.mpr ⟨{p | p.2 ⟨i, hij⟩ ∈ A},
    ((measurable_pi_apply _).comp measurable_snd) hA, rfl⟩

/-- **Values read at predictable indices are i.i.d. (optional skipping).** Let each
`X ω j` have law `μ` and be independent of the information `G` and the values of `X`
before `j`, and let `Q 0 < Q 1 < …` be predictable indices. Then for measurable sets
`A k`, the values at the first `n` indices lie in `A 0, …, A (n - 1)` with probability
`∏ μ (A k)`: the values `X (Q k)` are independent with law `μ`. -/
theorem measure_forall_eval_predictable {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {G : Ω → γ} {X : Ω → ℕ → α} (hG : AEMeasurable G P)
    (hX : ∀ j, HasLaw (fun ω => X ω j) μ P)
    (hind : ∀ j, IndepFun (fun ω => X ω j) (pastOf G X j) P)
    {Q : ℕ → Ω → ℕ} (hQ : ∀ k, IsPredictable G X (Q k)) (hmono : ∀ k ω, Q k ω < Q (k + 1) ω)
    {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k)) (n : ℕ) :
    P {ω | ∀ k < n, X ω (Q k ω) ∈ A k} = ∏ k ∈ Finset.range n, μ (A k) := by
  have hpast : ∀ j, AEMeasurable (pastOf G X j) P := fun j =>
    hG.prodMk (aemeasurable_pi_iff.mpr fun i => (hX i).aemeasurable)
  have hnull : ∀ j S, MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] S →
      NullMeasurableSet S P := by
    intro j S hS
    obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    exact (hpast j).nullMeasurable hT
  have hlt : ∀ ω k k', k < k' → Q k ω < Q k' ω := fun ω =>
    strictMono_nat_of_lt_succ fun k => hmono k ω
  induction n with
  | zero => simp
  | succ n ih =>
    set E := {ω | ∀ k < n, X ω (Q k ω) ∈ A k} with hE
    -- the event of the first `n` values together with `Q n = j` is determined by the past
    have hS : ∀ j, MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance]
        ({ω | Q n ω = j} ∩ E) := by
      intro j
      have heq : {ω | Q n ω = j} ∩ E = {ω | Q n ω = j} ∩ ⋂ k ∈ Finset.range n,
          ⋃ i ∈ Finset.range j, ({ω | Q k ω = i} ∩ {ω | X ω i ∈ A k}) := by
        ext ω
        simp only [hE, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
          Finset.mem_range]
        constructor
        · rintro ⟨hj, h⟩
          exact ⟨hj, fun k hk => ⟨Q k ω, hj ▸ hlt ω k n hk, rfl, h k hk⟩⟩
        · rintro ⟨hj, h⟩
          refine ⟨hj, fun k hk => ?_⟩
          obtain ⟨i, -, hi, hx⟩ := h k hk
          rw [hi]; exact hx
      rw [heq]
      refine (hQ n j).inter (Finset.measurableSet_biInter _ fun k _ =>
        Finset.measurableSet_biUnion _ fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      exact (comap_pastOf_mono G X hi'.le _ (hQ k i)).inter
        (measurableSet_eval_pastOf G X hi' (hA k))
    have hdisj : Pairwise (Function.onFun Disjoint fun j => {ω | Q n ω = j} ∩ E) :=
      fun a b hab => Set.disjoint_left.mpr fun ω ha hb => hab (ha.1.symm.trans hb.1)
    have hsplit : {ω | ∀ k < n + 1, X ω (Q k ω) ∈ A k}
        = ⋃ j, ({ω | Q n ω = j} ∩ E) ∩ (fun ω => X ω j) ⁻¹' A n := by
      ext ω
      simp only [hE, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨Q n ω, ⟨rfl, fun k hk => h k (Nat.lt_succ_of_lt hk)⟩, h n (Nat.lt_succ_self n)⟩
      · rintro ⟨j, ⟨hj, h⟩, hx⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact h k hk
        · rw [hj]; exact hx
    have hE_eq : E = ⋃ j, {ω | Q n ω = j} ∩ E := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨Q n ω, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
    have hterm : ∀ j, P (({ω | Q n ω = j} ∩ E) ∩ (fun ω => X ω j) ⁻¹' A n)
        = P ({ω | Q n ω = j} ∩ E) * μ (A n) := by
      intro j
      obtain ⟨T, hT, hTeq⟩ := MeasurableSpace.measurableSet_comap.mp (hS j)
      rw [← hTeq, Set.inter_comm, (hind j).measure_inter_preimage_eq_mul _ _ (hA n) hT,
        ← Measure.map_apply_of_aemeasurable (hX j).aemeasurable (hA n), (hX j).map_eq, mul_comm]
    rw [hsplit, measure_iUnion₀ ((hdisj.mono fun a b h =>
        h.mono Set.inter_subset_left Set.inter_subset_left).mono fun _ _ h => h.aedisjoint)
      (fun j => (hnull j _ (hS j)).inter ((hX j).aemeasurable.nullMeasurable (hA n)))]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion₀ (hdisj.mono fun _ _ h => h.aedisjoint)
      (fun j => hnull j _ (hS j)), ← hE_eq, ih, Finset.prod_range_succ]

/-- **The past of an independent sequence.** If the values of `X` are independent, the
value at `j` is independent of the values before `j` (with no other information). -/
theorem indepFun_pastOf_of_iIndepFun {P : Measure Ω} {X : Ω → ℕ → α}
    (hX : iIndepFun (fun q ω => X ω q) P) (hXm : ∀ q, AEMeasurable (fun ω => X ω q) P)
    (j : ℕ) : IndepFun (fun ω => X ω j) (pastOf (fun _ => ()) X j) P := by
  have h := hX.indepFun_finset₀ {j} (Finset.range j)
    (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self) hXm
  have hφ : Measurable fun y : ({j} : Finset ℕ) → α => y ⟨j, Finset.mem_singleton_self j⟩ :=
    measurable_pi_apply _
  have hψ : Measurable fun y : Finset.range j → α =>
      ((), fun i : Fin j => y ⟨i, Finset.mem_range.mpr i.2⟩) :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
  exact h.comp hφ hψ

end Predictable

section PredictableStreaming

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- The drops of the messages of a link are independent. -/
theorem streaming_iIndepFun_dropped_nat (hD : StreamingWorld.Prior m f P D) (i j : H) :
    iIndepFun (fun q ω => (D ω).dropped i j q) P :=
  (hD.independent (GenerativeWorld.refOrientation H)).precomp
    (g := fun q : ℕ => StreamingWorld.Part.dropped i j q)
    fun _ _ hab => (StreamingWorld.Part.dropped.inj hab).2.2

/-- The per-message jitters of the messages of a link are independent. -/
theorem streaming_iIndepFun_pktJitter (hD : StreamingWorld.Prior m f P D) (i j : H) :
    iIndepFun (fun q ω => (D ω).pktJitter i j q) P := by
  have _ := hD.prob
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ (hD.pktJitter_law i j).aemeasurable]
  have hq : ∀ q, P.map (fun ω => (D ω).pktJitter i j q) = f.pktJitterLaw i j := fun q =>
    (streaming_pktJitter_law hD i j q).map_eq
  simp only [hq]
  exact (hD.pktJitter_law i j).map_eq

/-- **Drops at predictable message indices.** Let the message indices `Q 0 < Q 1 < …`
used on link `(i, j)` be chosen from the drops of the earlier messages of the link
(`IsPredictable` with no other information). Then all of the first `n` chosen
messages are dropped with probability `p ^ n`, for the loss probability `p` of the
link. -/
theorem streaming_dropped_predictable (hD : StreamingWorld.Prior m f P D) (i j : H)
    {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k, IsPredictable (fun _ => ()) (fun ω q => (D ω).dropped i j q) (Q k))
    (hmono : ∀ k ω, Q k ω < Q (k + 1) ω) (n : ℕ) :
    P {ω | ∀ k < n, (D ω).dropped i j (Q k ω) = true}
      = ENNReal.ofReal (f.lossProbability i j) ^ n := by
  have _ := hD.prob
  have h := measure_forall_eval_predictable (μ := StreamingWorld.dropLaw (f.lossProbability i j))
    (G := fun _ : Ω => ()) (X := fun ω q => (D ω).dropped i j q) aemeasurable_const
    (fun q => hD.dropped_law i j q)
    (indepFun_pastOf_of_iIndepFun (streaming_iIndepFun_dropped_nat hD i j)
      fun q => (hD.dropped_law i j q).aemeasurable) hQ hmono
    (A := fun _ => {true}) (fun _ => measurableSet_singleton true) n
  rw [Finset.prod_const, Finset.card_range] at h
  rw [← StreamingWorld.dropLaw_true]
  exact h

/-- **Per-message jitters at predictable message indices are i.i.d.** Let the message
indices `Q 0 < Q 1 < …` used on link `(i, j)` be chosen from the per-message jitters of
the earlier messages of the link. Then the jitters of the first `n` chosen messages lie
in `A 0, …, A (n - 1)` with probability `∏ μ (A k)`, for the told law `μ` of the
per-message jitter. -/
theorem streaming_pktJitter_predictable (hD : StreamingWorld.Prior m f P D) (i j : H)
    {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k, IsPredictable (fun _ => ()) (fun ω q => (D ω).pktJitter i j q) (Q k))
    (hmono : ∀ k ω, Q k ω < Q (k + 1) ω) {A : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k))
    (n : ℕ) :
    P {ω | ∀ k < n, (D ω).pktJitter i j (Q k ω) ∈ A k}
      = ∏ k ∈ Finset.range n, f.pktJitterLaw i j (A k) := by
  have _ := hD.prob
  exact measure_forall_eval_predictable (G := fun _ : Ω => ())
    (X := fun ω q => (D ω).pktJitter i j q) aemeasurable_const
    (fun q => streaming_pktJitter_law hD i j q)
    (indepFun_pastOf_of_iIndepFun (streaming_iIndepFun_pktJitter hD i j)
      fun q => (streaming_pktJitter_law hD i j q).aemeasurable) hQ hmono hA n

end PredictableStreaming

end Unisono.Solutions.Optimal.V2
