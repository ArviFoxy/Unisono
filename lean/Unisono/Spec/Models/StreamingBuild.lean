/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingWorld
public import Unisono.Spec.Models.GenerativePauses
public import Unisono.Spec.Models.ClockAdvance

/-!
# The world of a draw of the streaming model

Because every oscillator's log-rate is deterministically bounded by
`m.clockTolerance` (`|logRateAt| ≤ m.clockTolerance`), every clock advances
strictly linearly between `exp (-m.clockTolerance)` and `exp m.clockTolerance`
per second of true time. Consequently:

* Every clock deterministically tends to `±∞` (`clockAdvance_tendsto_atTop_of_le`),
  without any almost-sure exceptional set.
* Frame capture intervals, output sample intervals, and request leads are
  deterministically bounded in `[exp (-η) / rate, exp η / rate]` and
  `[exp (-η) * lead, exp η * lead]`.
* Every regular draw `d` (`Draw.Regular`) builds a unique world `drawWorld`
  satisfying `Builds m f d (drawWorld ...)` (`drawWorld_builds`,
  `Builds.eq_drawWorld`).
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory Filter Topology
open GenerativeWorld (backlog handledAt Tame)

variable {H : Type} {R : ℕ}

/-! ## Deterministic clock-advance bounds from bounded log-rates -/

/-- If a continuous log-rate `g` stays within `[-η, η]`, then `clockAdvance g`
grows at rate at least `exp (-η)` and at most `exp η` on every interval. -/
theorem clockAdvance_sub_bounds {g : Time → ℝ} {η : ℝ} (hg : Continuous g)
    (hb : ∀ t, |g t| ≤ η) {a b : Time} (hab : a ≤ b) :
    Real.exp (-η) * (b - a) ≤ clockAdvance g b - clockAdvance g a
      ∧ clockAdvance g b - clockAdvance g a ≤ Real.exp η * (b - a) := by
  have hint : ∀ x y, IntervalIntegrable (fun u => Real.exp (g u)) volume x y := fun x y =>
    (Real.continuous_exp.comp hg).intervalIntegrable x y
  have hsub : clockAdvance g b - clockAdvance g a = ∫ u in a..b, Real.exp (g u) := by
    unfold clockAdvance
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
    linarith
  rw [hsub]
  constructor
  · have hlo : ∫ _ in a..b, Real.exp (-η) ≤ ∫ u in a..b, Real.exp (g u) :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b) fun u _ =>
        Real.exp_le_exp.mpr (abs_le.mp (hb u)).1
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hlo
  · have hhi : ∫ u in a..b, Real.exp (g u) ≤ ∫ _ in a..b, Real.exp η :=
      intervalIntegral.integral_mono_on hab (hint a b) intervalIntegrable_const fun u _ =>
        Real.exp_le_exp.mpr (abs_le.mp (hb u)).2
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hhi

/-- A bounded continuous log-rate deterministically drives `clockAdvance` to `+∞`. -/
theorem clockAdvance_tendsto_atTop_of_bdd {g : Time → ℝ} {η : ℝ} (hg : Continuous g)
    (hb : ∀ t, |g t| ≤ η) : Tendsto (clockAdvance g) atTop atTop := by
  have hpos : 0 < Real.exp (-η) := Real.exp_pos (-η)
  have hlin : Tendsto (fun t : ℝ => Real.exp (-η) * t) atTop atTop :=
    Tendsto.const_mul_atTop hpos tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h1 := (clockAdvance_sub_bounds hg hb ht).1
  have h0 : clockAdvance g 0 = 0 := by simp [clockAdvance]
  linarith

/-- A bounded continuous log-rate deterministically drives `clockAdvance` to `-∞`. -/
theorem clockAdvance_tendsto_atBot_of_bdd {g : Time → ℝ} {η : ℝ} (hg : Continuous g)
    (hb : ∀ t, |g t| ≤ η) : Tendsto (clockAdvance g) atBot atBot := by
  have hpos : 0 < Real.exp (-η) := Real.exp_pos (-η)
  have hlin : Tendsto (fun t : ℝ => Real.exp (-η) * t) atBot atBot :=
    Tendsto.const_mul_atBot hpos tendsto_id
  refine tendsto_atBot_mono' atBot ?_ hlin
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have h1 := (clockAdvance_sub_bounds hg hb ht).1
  have h0 : clockAdvance g 0 = 0 := by simp [clockAdvance]
  linarith

/-! ## Regular draws and deterministic bounds -/

namespace Draw

variable {m : Told H R} (d : Draw H R) (f : Member m)

theorem reading_eq (h : H) (t : Time) :
    d.reading f h t = d.offset h + clockAdvance (d.logRateAt f h) t := rfl

theorem deviceReading_eq (x : Option (Fin R)) (t : Time) :
    d.deviceReading f x t = clockAdvance (d.deviceLogRateAt f x) t := rfl

/-- **A draw from which a world can be built.** Every condition holds
deterministically on the canonical probability space without null-set
patching. -/
structure Regular : Prop where
  split_mem : ∀ i j, d.split i j ∈ Set.Ioo (0 : ℝ) 1
  logRate_mem : ∀ h, d.logRate h ∈ Set.Icc (-f.rateSpread) f.rateSpread
  wander_continuous : ∀ h k, Continuous (d.wander h k)
  deviceLogRate_mem : ∀ x, d.deviceLogRate x ∈ Set.Icc (-f.rateSpread) f.rateSpread
  deviceWander_continuous : ∀ x k, Continuous (d.deviceWander x k)
  deviceJitter_nonneg : ∀ x b, 0 ≤ d.deviceJitter x b
  jitter_nonneg : ∀ i j n, 0 ≤ d.jitterLevel i j n
  txJitter_nonneg : ∀ h n, 0 ≤ d.txJitterLevel h n
  rxJitter_nonneg : ∀ h n, 0 ≤ d.rxJitterLevel h n
  pktJitter_nonneg : ∀ i j q, 0 ≤ d.pktJitter i j q
  linkPaused_monotone : ∀ i j, Monotone (d.linkPaused i j)
  linkPaused_tame : ∀ i j, Tame (d.linkPaused i j)
  hostPaused_monotone : ∀ h, Monotone (d.hostPaused h)
  hostPaused_tame : ∀ h, Tame (d.hostPaused h)

/-- True time at which host `h`'s clock reads `c`. -/
def timeOf (h : H) (c : ℝ) : Time := clockAdvanceTime (d.logRateAt f h) (c - d.offset h)

/-- True time at which audio device `x`'s clock has advanced by `a` since `t₀`. -/
def deviceTime (x : Option (Fin R)) (t₀ : Time) (a : ℝ) : Time :=
  clockAdvanceTime (d.deviceLogRateAt f x) (clockAdvance (d.deviceLogRateAt f x) t₀ + a)

/-- When frame `n` is captured. -/
def captureAt (n : ℕ) : Time :=
  d.deviceTime f none (d.timeOf f m.sender f.captureStart) ((n : ℝ) / m.rate)

/-- When output sample `k` of speaker `r` leaves. -/
def outAt (r : Fin R) (k : ℕ) : Time :=
  d.deviceTime f (some (m.device r))
    (d.timeOf f (m.host r) (f.speakerStart (m.device r))) ((k : ℝ) / m.rate)

/-- Nominal device request time of playback block `b` of speaker `r`, before
callback jitter and host pauses. -/
def requestAt (r : Fin R) (b : ℕ) : Time :=
  d.deviceTime f (some (m.device r))
    (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
    (((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)

variable {d f}

namespace Regular

variable (hd : d.Regular f)
include hd

theorem abs_logRateAt_le (h : H) (t : Time) : |d.logRateAt f h t| ≤ m.clockTolerance := by
  unfold Draw.logRateAt
  have h1 : |d.logRate h| ≤ f.rateSpread := abs_le.mpr (hd.logRate_mem h)
  have h2 : |∑ k ∈ Finset.range f.scales,
        smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) t|
      ≤ ∑ k ∈ Finset.range f.scales, f.wanderSize h k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact abs_smoothBand_le (f.wanderSize_nonneg h k) (f.wanderTime_pos h k) _ t
  calc |d.logRate h + _|
      ≤ |d.logRate h| + |∑ k ∈ Finset.range f.scales,
          smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) t| := abs_add_le _ _
    _ ≤ f.rateSpread + ∑ k ∈ Finset.range f.scales, f.wanderSize h k := add_le_add h1 h2
    _ ≤ m.clockTolerance := f.hostClock_within_tolerance h

theorem abs_deviceLogRateAt_le (x : Option (Fin R)) (t : Time) :
    |d.deviceLogRateAt f x t| ≤ m.clockTolerance := by
  unfold Draw.deviceLogRateAt
  have h1 : |d.deviceLogRate x| ≤ f.rateSpread := abs_le.mpr (hd.deviceLogRate_mem x)
  have h2 : |∑ k ∈ Finset.range f.scales,
        smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) t|
      ≤ ∑ k ∈ Finset.range f.scales, f.deviceWanderSize x k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact abs_smoothBand_le (f.deviceWanderSize_nonneg x k) (f.deviceWanderTime_pos x k) _ t
  calc |d.deviceLogRate x + _|
      ≤ |d.deviceLogRate x| + |∑ k ∈ Finset.range f.scales,
          smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) t| :=
        abs_add_le _ _
    _ ≤ f.rateSpread + ∑ k ∈ Finset.range f.scales, f.deviceWanderSize x k := add_le_add h1 h2
    _ ≤ m.clockTolerance := f.deviceClock_within_tolerance x

theorem abs_logRateAt_sub_le (h : H) (t₁ t₂ : Time) :
    |d.logRateAt f h t₂ - d.logRateAt f h t₁| ≤ f.hostDrift h * |t₂ - t₁| := by
  unfold Draw.logRateAt Member.hostDrift
  have hsub : (d.logRate h + ∑ k ∈ Finset.range f.scales,
        smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) t₂)
      - (d.logRate h + ∑ k ∈ Finset.range f.scales,
        smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) t₁)
      = ∑ k ∈ Finset.range f.scales,
          (smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) t₂
            - smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) t₁) := by
    rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  rw [hsub, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
    abs_smoothBand_sub_le (f.wanderSize_nonneg h k) (f.wanderTime_pos h k)
      (hd.wander_continuous h k) t₁ t₂)

theorem abs_deviceLogRateAt_sub_le (x : Option (Fin R)) (t₁ t₂ : Time) :
    |d.deviceLogRateAt f x t₂ - d.deviceLogRateAt f x t₁| ≤ f.deviceDrift x * |t₂ - t₁| := by
  unfold Draw.deviceLogRateAt Member.deviceDrift
  have hsub : (d.deviceLogRate x + ∑ k ∈ Finset.range f.scales,
        smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) t₂)
      - (d.deviceLogRate x + ∑ k ∈ Finset.range f.scales,
        smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) t₁)
      = ∑ k ∈ Finset.range f.scales,
          (smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) t₂
            - smoothBand (f.deviceWanderSize x k) (f.deviceWanderTime x k)
                (d.deviceWander x k) t₁) := by
    rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  rw [hsub, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
    abs_smoothBand_sub_le (f.deviceWanderSize_nonneg x k) (f.deviceWanderTime_pos x k)
      (hd.deviceWander_continuous x k) t₁ t₂)

theorem clock_continuous (h : H) : Continuous (d.logRateAt f h) :=
  continuous_const.add (continuous_finsetSum _ fun k _ =>
    continuous_smoothBand (f.wanderSize_nonneg h k) (f.wanderTime_pos h k)
      (hd.wander_continuous h k))

theorem device_continuous (x : Option (Fin R)) : Continuous (d.deviceLogRateAt f x) :=
  continuous_const.add (continuous_finsetSum _ fun k _ =>
    continuous_smoothBand (f.deviceWanderSize_nonneg x k) (f.deviceWanderTime_pos x k)
      (hd.deviceWander_continuous x k))

theorem clock_top (h : H) : Tendsto (clockAdvance (d.logRateAt f h)) atTop atTop :=
  clockAdvance_tendsto_atTop_of_bdd (hd.clock_continuous h) (hd.abs_logRateAt_le h)

theorem clock_bot (h : H) : Tendsto (clockAdvance (d.logRateAt f h)) atBot atBot :=
  clockAdvance_tendsto_atBot_of_bdd (hd.clock_continuous h) (hd.abs_logRateAt_le h)

theorem device_top (x : Option (Fin R)) :
    Tendsto (clockAdvance (d.deviceLogRateAt f x)) atTop atTop :=
  clockAdvance_tendsto_atTop_of_bdd (hd.device_continuous x) (hd.abs_deviceLogRateAt_le x)

theorem device_bot (x : Option (Fin R)) :
    Tendsto (clockAdvance (d.deviceLogRateAt f x)) atBot atBot :=
  clockAdvance_tendsto_atBot_of_bdd (hd.device_continuous x) (hd.abs_deviceLogRateAt_le x)

theorem clock_surjective (h : H) : Function.Surjective (clockAdvance (d.logRateAt f h)) :=
  clockAdvance_surjective (hd.clock_continuous h) (hd.clock_top h) (hd.clock_bot h)

theorem device_surjective (x : Option (Fin R)) :
    Function.Surjective (clockAdvance (d.deviceLogRateAt f x)) :=
  clockAdvance_surjective (hd.device_continuous x) (hd.device_top x) (hd.device_bot x)

theorem reading_timeOf (h : H) (c : ℝ) : d.reading f h (d.timeOf f h c) = c := by
  rw [reading_eq, timeOf, clockAdvance_clockAdvanceTime (hd.clock_surjective h)]
  ring

theorem reading_deviceTime (x : Option (Fin R)) (t₀ : Time) (a : ℝ) :
    d.deviceReading f x (d.deviceTime f x t₀ a) = d.deviceReading f x t₀ + a := by
  rw [deviceReading_eq, deviceReading_eq, deviceTime,
    clockAdvance_clockAdvanceTime (hd.device_surjective x)]

theorem deviceTime_zero (x : Option (Fin R)) (t₀ : Time) : d.deviceTime f x t₀ 0 = t₀ := by
  rw [deviceTime, add_zero, clockAdvanceTime_clockAdvance (hd.device_continuous x)]

theorem deviceTime_strict (x : Option (Fin R)) (t₀ : Time) :
    StrictMono (d.deviceTime f x t₀) := fun _ _ hab =>
  clockAdvanceTime_strictMono (hd.device_continuous x) (hd.device_surjective x) (by linarith)

/-- Deterministic bounds on the true-time interval needed for device `x` to
advance by `a ≥ 0`. -/
theorem deviceTime_sub_bounds (x : Option (Fin R)) (t₀ : Time) {a b : ℝ} (hab : a ≤ b) :
    Real.exp (-m.clockTolerance) * (b - a) ≤ d.deviceTime f x t₀ b - d.deviceTime f x t₀ a
      ∧ d.deviceTime f x t₀ b - d.deviceTime f x t₀ a ≤ Real.exp m.clockTolerance * (b - a) := by
  have hle : d.deviceTime f x t₀ a ≤ d.deviceTime f x t₀ b :=
    (hd.deviceTime_strict x t₀).monotone hab
  have hsub := clockAdvance_sub_bounds (hd.device_continuous x) (hd.abs_deviceLogRateAt_le x) hle
  have hdiff : clockAdvance (d.deviceLogRateAt f x) (d.deviceTime f x t₀ b)
      - clockAdvance (d.deviceLogRateAt f x) (d.deviceTime f x t₀ a) = b - a := by
    have h1 := hd.reading_deviceTime x t₀ b
    have h2 := hd.reading_deviceTime x t₀ a
    rw [deviceReading_eq, deviceReading_eq] at h1 h2
    linarith
  rw [hdiff] at hsub
  have hexp_pos : 0 < Real.exp m.clockTolerance := Real.exp_pos _
  have hexpn_pos : 0 < Real.exp (-m.clockTolerance) := Real.exp_pos _
  have hinv1 : (Real.exp m.clockTolerance)⁻¹ = Real.exp (-m.clockTolerance) :=
    (Real.exp_neg _).symm
  have hinv2 : (Real.exp (-m.clockTolerance))⁻¹ = Real.exp m.clockTolerance := by
    rw [Real.exp_neg, inv_inv]
  constructor
  · have h1 : (b - a) / Real.exp m.clockTolerance ≤ d.deviceTime f x t₀ b - d.deviceTime f x t₀ a :=
      (div_le_iff₀' hexp_pos).mpr hsub.2
    rw [div_eq_inv_mul, hinv1] at h1
    exact h1
  · have h1 : d.deviceTime f x t₀ b - d.deviceTime f x t₀ a
        ≤ (b - a) / Real.exp (-m.clockTolerance) :=
      (le_div_iff₀' hexpn_pos).mpr hsub.1
    rw [div_eq_inv_mul, hinv2] at h1
    exact h1

/-- Deterministic bounds on the true time between consecutive captured frames. -/
theorem captureAt_succ_sub_bounds (n : ℕ) :
    Real.exp (-m.clockTolerance) / m.rate ≤ d.captureAt f (n + 1) - d.captureAt f n
      ∧ d.captureAt f (n + 1) - d.captureAt f n ≤ Real.exp m.clockTolerance / m.rate := by
  have h := hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
    (a := (n : ℝ) / m.rate) (b := ((n + 1 : ℕ) : ℝ) / m.rate)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) m.rate_pos.le)
  have hdiff : ((n + 1 : ℕ) : ℝ) / m.rate - (n : ℝ) / m.rate = 1 / m.rate := by
    push_cast; ring
  rw [hdiff, mul_one_div, mul_one_div] at h
  exact h

/-- Deterministic bounds on the true time between consecutive output samples. -/
theorem outAt_succ_sub_bounds (r : Fin R) (k : ℕ) :
    Real.exp (-m.clockTolerance) / m.rate ≤ d.outAt f r (k + 1) - d.outAt f r k
      ∧ d.outAt f r (k + 1) - d.outAt f r k ≤ Real.exp m.clockTolerance / m.rate := by
  have h := hd.deviceTime_sub_bounds (some (m.device r))
    (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
    (a := (k : ℝ) / m.rate) (b := ((k + 1 : ℕ) : ℝ) / m.rate)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) m.rate_pos.le)
  have hdiff : ((k + 1 : ℕ) : ℝ) / m.rate - (k : ℝ) / m.rate = 1 / m.rate := by
    push_cast; ring
  rw [hdiff, mul_one_div, mul_one_div] at h
  exact h

/-- Deterministic bounds on the true-time request lead of playback block `b`. -/
theorem outAt_sub_requestAt_bounds (r : Fin R) (b : ℕ) :
    Real.exp (-m.clockTolerance) * m.speakerLead r
        ≤ d.outAt f r (b * m.devBlockSize (some (m.device r))) - d.requestAt f r b
      ∧ d.outAt f r (b * m.devBlockSize (some (m.device r))) - d.requestAt f r b
          ≤ Real.exp m.clockTolerance * m.speakerLead r := by
  have h := hd.deviceTime_sub_bounds (some (m.device r))
    (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
    (a := ((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
    (b := ((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate)
    (by linarith [m.speakerLead_pos r])
  have hdiff : ((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate
      - (((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
      = m.speakerLead r := by ring
  rw [hdiff] at h
  exact h

theorem hostBacklog_nonneg (h : H) (t : Time) : 0 ≤ backlog (d.hostPaused h) t :=
  (GenerativeWorld.isBacklog_backlog (hd.hostPaused_tame h) (hd.hostPaused_monotone h) t).nonneg

theorem linkBacklog_nonneg (i j : H) (t : Time) : 0 ≤ backlog (d.linkPaused i j) t :=
  (GenerativeWorld.isBacklog_backlog (hd.linkPaused_tame i j)
    (hd.linkPaused_monotone i j) t).nonneg

theorem lt_reaches (i j : H) (s : Time) (q : ℕ) : s < d.reaches f i j s q := by
  have h1 := hd.hostBacklog_nonneg i s
  have h2 := hd.linkBacklog_nonneg i j (d.leaves i s)
  have h3 : 0 < d.split i j * f.roundTrip i j :=
    mul_pos (hd.split_mem i j).1 (f.roundTrip_pos i j)
  have h4 : 0 ≤ d.jitter i j (d.released i j s) := hd.jitter_nonneg i j _
  have hsb : 0 ≤ f.stormCoupling i j * backlog (d.mediumStorm i) (d.leaves i s) :=
    mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
  have hchb : 0 ≤ f.channelCoupling i j * backlog d.channelStorm (d.channelTime f i s) :=
    mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
  have hjs : 0 ≤ (1 + (if 0 < backlog (d.mediumStorm i) (d.leaves i s)
        then f.stormJitterFactor i j else 0)
      + (if 0 < backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0)) * d.jitter i j (d.released i j s) := by
    refine mul_nonneg ?_ h4
    have hsf : 0 ≤ if 0 < backlog (d.mediumStorm i) (d.leaves i s)
        then f.stormJitterFactor i j else 0 := by
      split_ifs
      · exact f.stormJitterFactor_nonneg i j
      · exact le_rfl
    have hcf : 0 ≤ if 0 < backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0 := by
      split_ifs
      · exact f.channelJitterFactor_nonneg i j
      · exact le_rfl
    linarith
  have h6 : 0 ≤ d.txJitter i (d.leaves i s) := hd.txJitter_nonneg i _
  have h7 : 0 ≤ d.pktJitter i j q := hd.pktJitter_nonneg i j q
  have h8 : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j s q) := hd.rxJitter_nonneg j _
  unfold reaches arrivesAtRx released leaves at *
  dsimp only at *
  linarith

theorem reaches_le_observed (i j : H) (s : Time) (q : ℕ) :
    d.reaches f i j s q ≤ d.observed f i j s q := by
  have := hd.hostBacklog_nonneg j (d.reaches f i j s q)
  unfold observed
  linarith

theorem reach_mem (i j : H) (s : Time) (q : ℕ) (a : Time)
    (h : d.delivery f i j s q = some a) :
    s < d.reaches f i j s q ∧ d.reaches f i j s q ≤ a := by
  classical
  unfold delivery at h
  split_ifs at h with hl
  have ha : d.observed f i j s q = a := Option.some.inj h
  rw [← ha]
  exact ⟨hd.lt_reaches i j s q, hd.reaches_le_observed i j s q⟩

end Regular

end Draw

/-! ## The world built from a regular draw -/

/-- **The world of a regular draw.** -/
def drawWorld (m : Told H R) (f : Member m) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (d : Draw H R) (hd : d.Regular f) : World H R where
  rate := m.rate
  rate_pos := m.rate_pos
  sender := m.sender
  host := m.host
  hosts := hex
  clock := fun h =>
    { read := d.reading f h
      strictMono := fun a b hab => by
        have := clockAdvance_strictMono (hd.clock_continuous h) hab
        rw [Draw.reading_eq, Draw.reading_eq]
        linarith
      continuous :=
        continuous_const.add (continuous_clockAdvance (hd.clock_continuous h)) }
  source :=
    { capture := d.captureAt f
      capture_strictMono := fun a b hab =>
        hd.deviceTime_strict none _
          (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) m.rate_pos)
      first := fun b => b * m.devBlockSize none
      first_zero := Nat.zero_mul _
      first_strictMono := fun _ _ hab => Nat.mul_lt_mul_of_pos_right hab (m.devBlockSize_pos none)
      handed := fun b =>
        handledAt (d.hostPaused m.sender)
          (fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
            + d.deviceJitter none b') b)
      kept := fun b => by
        classical
        exact decide (handledAt (d.hostPaused m.sender)
            (fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
              + d.deviceJitter none b') b)
          < d.captureAt f ((b + m.captureBuffer) * m.devBlockSize none))
      handed_mono := fun a b hab =>
        GenerativeWorld.handledAt_mono (hd.hostPaused_tame _) (hd.hostPaused_monotone _)
          (fifoMax_mono _ hab)
      handed_after := fun b => by
        have h1 : d.captureAt f ((b + 1) * m.devBlockSize none - 1)
            ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + d.deviceJitter none b := by
          linarith [hd.deviceJitter_nonneg none b]
        have h2 := le_fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
          + d.deviceJitter none b') b
        have h3 := GenerativeWorld.le_handledAt (hd.hostPaused_tame m.sender)
          (hd.hostPaused_monotone m.sender)
          (fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
            + d.deviceJitter none b') b)
        exact h1.trans (h2.trans h3)
      reported := fun b =>
        let q := fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
          + d.deviceJitter none b') b
        d.reading f m.sender (d.captureAt f (b * m.devBlockSize none))
          + d.totalReportError none b (d.captureAt f (b * m.devBlockSize none))
          + f.pauseReportBias none * backlog (d.hostPaused m.sender) q }
  speaker := fun r =>
    { out := d.outAt f r
      out_strictMono := fun a b hab =>
        hd.deviceTime_strict _ _
          (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) m.rate_pos)
      first := fun b => b * m.devBlockSize (some (m.device r))
      first_zero := Nat.zero_mul _
      first_strictMono := fun _ _ hab =>
        Nat.mul_lt_mul_of_pos_right hab (m.devBlockSize_pos (some (m.device r)))
      asked := fun b =>
        handledAt (d.hostPaused (m.host r))
          (fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b)
      asked_mono := fun a b hab =>
        GenerativeWorld.handledAt_mono (hd.hostPaused_tame _) (hd.hostPaused_monotone _)
          (fifoMax_mono _ hab)
      reported := fun b =>
        let q := fifoMax (fun b' => d.requestAt f r b'
          + d.deviceJitter (some (m.device r)) b') b
        d.reading f (m.host r) (d.outAt f r (b * m.devBlockSize (some (m.device r))))
          + d.totalReportError (some (m.device r)) b
              (d.outAt f r (b * m.devBlockSize (some (m.device r))))
          + f.pauseReportBias (some (m.device r)) * backlog (d.hostPaused (m.host r)) q }
  network :=
    { deliver := d.delivery f
      reach := d.reaches f
      reach_mem := hd.reach_mem }
  target := fun _ => m.targetLatency

/-- **The world of a regular draw satisfies `Builds`.** -/
theorem drawWorld_builds (m : Told H R) (f : Member m)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (d : Draw H R) (hd : d.Regular f) :
    Builds m f d (drawWorld m f hex d hd) where
  rate_eq := rfl
  sender_eq := rfl
  host_eq := rfl
  clock := fun _ _ => rfl
  capture_start := by
    show d.reading f m.sender (d.captureAt f 0) = f.captureStart
    unfold Draw.captureAt
    rw [Nat.cast_zero, zero_div, hd.deviceTime_zero, hd.reading_timeOf]
  capture := fun n => by
    show d.deviceReading f none (d.captureAt f n) - d.deviceReading f none (d.captureAt f 0)
      = (n : ℝ) / m.rate
    unfold Draw.captureAt
    rw [hd.reading_deviceTime, hd.reading_deviceTime, Nat.cast_zero, zero_div]
    ring
  capture_first := fun _ => rfl
  capture_handed := fun _ => rfl
  capture_reported := fun _ => rfl
  capture_kept := fun _ => decide_eq_true_iff
  speaker_start := fun r => by
    show d.reading f (m.host r) (d.outAt f r 0) = f.speakerStart (m.device r)
    unfold Draw.outAt
    rw [Nat.cast_zero, zero_div, hd.deviceTime_zero, hd.reading_timeOf]
  speaker_out := fun r k => by
    show d.deviceReading f (some (m.device r)) (d.outAt f r k)
        - d.deviceReading f (some (m.device r)) (d.outAt f r 0) = (k : ℝ) / m.rate
    unfold Draw.outAt
    rw [hd.reading_deviceTime, hd.reading_deviceTime, Nat.cast_zero, zero_div]
    ring
  speaker_first := fun _ _ => rfl
  speaker_asked := fun r b => by
    refine ⟨d.requestAt f r, fun b' _ => ?_, rfl⟩
    show d.deviceReading f (some (m.device r))
        (d.outAt f r (b' * m.devBlockSize (some (m.device r))))
        - d.deviceReading f (some (m.device r)) (d.requestAt f r b') = m.speakerLead r
    unfold Draw.outAt Draw.requestAt
    rw [hd.reading_deviceTime, hd.reading_deviceTime]
    ring
  speaker_reported := fun r b ρ hρ => by
    have hdev_inj : Function.Injective (d.deviceReading f (some (m.device r))) :=
      (clockAdvance_strictMono (hd.device_continuous (some (m.device r)))).injective
    have hρeq : ∀ b' ∈ Finset.range (b + 1), ρ b' = d.requestAt f r b' := fun b' hb' => by
      apply hdev_inj
      have h1 := hρ b' (Nat.le_of_lt_succ (Finset.mem_range.mp hb'))
      have h2 : d.deviceReading f (some (m.device r))
            (d.outAt f r (b' * m.devBlockSize (some (m.device r))))
          - d.deviceReading f (some (m.device r)) (d.requestAt f r b') = m.speakerLead r := by
        unfold Draw.outAt Draw.requestAt
        rw [hd.reading_deviceTime, hd.reading_deviceTime]
        ring
      dsimp only [drawWorld] at h1
      linarith
    have hfm : fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
        = fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b := by
      unfold fifoMax
      refine Finset.sup'_congr _ rfl fun b' hb' => ?_
      rw [hρeq b' hb']
    dsimp only [drawWorld]
    rw [hfm]
  target_eq := fun _ => rfl
  deliver := fun _ _ _ _ => rfl
  reach := fun _ _ _ _ => rfl

/-- **Uniqueness of the world built from a regular draw.** Any world built from
a regular draw `d` is equal to `drawWorld d`. -/
theorem Builds.eq_drawWorld {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) :
    w = drawWorld m f hex d hd := by
  have hclock_inj : ∀ h, Function.Injective (d.reading f h) := fun h a b hab => by
    have hst : StrictMono (d.reading f h) := fun x y hxy => by
      have := clockAdvance_strictMono (hd.clock_continuous h) hxy
      rw [Draw.reading_eq, Draw.reading_eq]
      linarith
    exact hst.injective hab
  have hdev_inj : ∀ x, Function.Injective (d.deviceReading f x) := fun x a b hab =>
    (clockAdvance_strictMono (hd.device_continuous x)).injective hab
  have hB0 := drawWorld_builds m f hex d hd
  have hcap0 : w.source.capture 0 = d.captureAt f 0 := by
    apply hclock_inj m.sender
    have h1 := hB.capture_start
    rw [hB.sender_eq, hB.clock] at h1
    have h2 := hB0.capture_start
    rw [hB0.sender_eq, hB0.clock] at h2
    exact h1.trans h2.symm
  have hcap : w.source.capture = d.captureAt f := by
    funext n
    apply hdev_inj none
    have h1 := hB.capture n
    have h2 : d.deviceReading f none (d.captureAt f n) - d.deviceReading f none (d.captureAt f 0)
        = (n : ℝ) / m.rate := hB0.capture n
    rw [hcap0] at h1
    linarith
  have hout0 : ∀ r, (w.speaker r).out 0 = d.outAt f r 0 := fun r => by
    apply hclock_inj (m.host r)
    have h1 := hB.speaker_start r
    rw [hB.host_eq, hB.clock] at h1
    have h2 := hB0.speaker_start r
    rw [hB0.host_eq, hB0.clock] at h2
    exact h1.trans h2.symm
  have hout : ∀ r, (w.speaker r).out = d.outAt f r := fun r => by
    funext k
    apply hdev_inj (some (m.device r))
    have h1 := hB.speaker_out r k
    have h2 : d.deviceReading f (some (m.device r)) (d.outAt f r k)
        - d.deviceReading f (some (m.device r)) (d.outAt f r 0) = (k : ℝ) / m.rate :=
      hB0.speaker_out r k
    rw [hout0 r] at h1
    linarith
  have hfirst_c : w.source.first = fun b => b * m.devBlockSize none := funext hB.capture_first
  have hhanded : w.source.handed = (drawWorld m f hex d hd).source.handed := by
    funext b
    have h1 := hB.capture_handed b
    rw [hB.sender_eq, hcap, hfirst_c] at h1
    exact h1
  have hrep_c : w.source.reported = (drawWorld m f hex d hd).source.reported := by
    funext b
    have h1 := hB.capture_reported b
    rw [hB.sender_eq, hB.clock, hcap, hfirst_c] at h1
    exact h1
  have hkept_c : w.source.kept = (drawWorld m f hex d hd).source.kept := by
    funext b
    rw [Bool.eq_iff_iff, hB.capture_kept b, (drawWorld_builds m f hex d hd).capture_kept b,
      hhanded, hcap, hfirst_c]
    rfl
  have hspk : w.speaker = (drawWorld m f hex d hd).speaker := by
    funext r
    have hfirst_s : (w.speaker r).first = fun b => b * m.devBlockSize (some (m.device r)) :=
      funext (hB.speaker_first r)
    have hasked : (w.speaker r).asked = ((drawWorld m f hex d hd).speaker r).asked := by
      funext b
      obtain ⟨ρ, hρ, ha⟩ := hB.speaker_asked r b
      have hρeq : ∀ b' ∈ Finset.range (b + 1), ρ b' = d.requestAt f r b' := fun b' hb' => by
        apply hdev_inj (some (m.device r))
        have h1 := hρ b' (Nat.le_of_lt_succ (Finset.mem_range.mp hb'))
        rw [hout r, hfirst_s] at h1
        have h2 : d.deviceReading f (some (m.device r))
              (d.outAt f r (b' * m.devBlockSize (some (m.device r))))
            - d.deviceReading f (some (m.device r)) (d.requestAt f r b') = m.speakerLead r := by
          unfold Draw.outAt Draw.requestAt
          rw [hd.reading_deviceTime, hd.reading_deviceTime]
          ring
        linarith
      have hfm : fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
          = fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b := by
        unfold fifoMax
        refine Finset.sup'_congr _ rfl fun b' hb' => ?_
        rw [hρeq b' hb']
      rw [ha, hB.host_eq, hfm]
      rfl
    have hrep_s : (w.speaker r).reported = ((drawWorld m f hex d hd).speaker r).reported := by
      funext b
      have hρ_req : ∀ b' ≤ b,
          d.deviceReading f (some (m.device r)) ((w.speaker r).out ((w.speaker r).first b'))
            - d.deviceReading f (some (m.device r)) (d.requestAt f r b') = m.speakerLead r := by
        intro b' _
        rw [hout r, hfirst_s]
        unfold Draw.outAt Draw.requestAt
        rw [hd.reading_deviceTime, hd.reading_deviceTime]
        ring
      have h1 := hB.speaker_reported r b (d.requestAt f r) hρ_req
      rw [hB.host_eq, hB.clock, hout r, hfirst_s] at h1
      exact h1
    have ho := hout r
    cases hws : w.speaker r
    simp only [hws] at ho hfirst_s hasked hrep_s
    simp only [drawWorld] at hasked hrep_s ⊢
    congr 1
  have hclk : w.clock = (drawWorld m f hex d hd).clock := by
    funext h
    cases hwc : w.clock h
    have hr : (w.clock h).read = d.reading f h := funext (hB.clock h)
    rw [hwc] at hr
    dsimp only at hr
    subst hr
    rfl
  have hsrc : w.source = (drawWorld m f hex d hd).source := by
    cases hws : w.source
    simp only [hws] at hcap hfirst_c hhanded hrep_c hkept_c
    simp only [drawWorld] at hhanded hrep_c hkept_c ⊢
    congr 1
  have hnet : w.network = (drawWorld m f hex d hd).network := by
    cases hwn : w.network
    have hd_eq : w.network.deliver = d.delivery f := by
      funext i j s q; exact hB.deliver i j s q
    have hr_eq : w.network.reach = d.reaches f := by
      funext i j s q; exact hB.reach i j s q
    rw [hwn] at hd_eq hr_eq
    dsimp only at hd_eq hr_eq
    subst hd_eq; subst hr_eq
    rfl
  have htgt : w.target = fun _ => m.targetLatency := funext hB.target_eq
  cases w
  dsimp only at hB hclk hsrc hspk hnet htgt
  have hr := hB.rate_eq
  have hs := hB.sender_eq
  have hh := hB.host_eq
  dsimp only at hr hs hh
  subst hr; subst hs; subst hh
  simp only [drawWorld] at hclk hsrc hspk hnet ⊢
  congr 1

end Unisono.Spec.StreamingWorld
