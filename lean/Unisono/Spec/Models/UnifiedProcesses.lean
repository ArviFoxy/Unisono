/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingBuild
public import Unisono.Spec.Models.StationaryGaussian

/-!
# Stochastic process primitives for the unified hierarchical Bayesian world model

Core known deployment interface (`Deployment`) and continuous-time stochastic process building
blocks shared across `Unisono.Spec.Models.UnifiedWorld` and its lower/upper optimality proofs:

* **`Deployment H R`:** The known host/speaker topology and local audio hardware contract
  (arbitrary finite hosts `H`, `R` speakers, sender, speaker host/device maps, nominal sample
  rate, per-device block sizes, speaker request leads, capture ring-buffer depth, and per-link
  capacity budget). Carries **zero** network, link, clock, or disturbance hyperparameters.
* **Smooth unconstrained links (`sigmoid`, `unitMod`, `softmaxLoad`):** Map unconstrained Normal
  hyperprior and Gaussian-process values smoothly into `(0, 1)` and the open load simplex
  `∑ ρ_k < 1` without artificial hard truncation boxes.
* **Time-rescaled $C^1$ Gaussian wander (`scaledBand`):** Wraps `StreamingWorld.smoothBand` around
  a standard unit-timescale Ornstein–Uhlenbeck Gaussian process `Z (u / τ)`, preserving
  deterministic excursion and Lipschitz bounds per hyperparameter draw.
* **Per-entity regime-switched GP-modulated Cox episode process (`switchedCoxRaw`, `switchedCox`):**
  For an entity whose independent Poisson switch count `sw` runs at hyperprior-drawn rate
  `lamSw > 0`, sums finitely many visited regimes `m ∈ ℤ`, combining each regime's two-phase
  hyper-exponential duration scales with continuous-time GP intensity modulation.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.UnifiedWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec.StreamingWorld (smoothBand abs_smoothBand_le abs_smoothBand_sub_le
  continuous_smoothBand abs_tanh_lt_one abs_tanh_le_one continuous_tanh)
open Unisono.Spec.GenerativeWorld (Cells pausedPath pausedPath_zero pausedPath_monotone
  pausedPath_sub Tame backlog isBacklog_backlog handledAt le_handledAt handledAt_mono)

/-! ## Known deployment topology and local hardware contract -/

/-- The known deployment topology and local hardware contract shared by the unified world model
and any solution. Contains **zero** network, link, clock, or disturbance hyperparameters (no
`pairShape`, no clock tolerance, no RTTs, no noise scales, no target latency). -/
structure Deployment (H : Type) (R : ℕ) where
  /-- Nominal audio sample rate of every device, in frames per second. -/
  rate : ℝ
  rate_pos : 0 < rate
  /-- Host driving the capture device. -/
  sender : H
  /-- Host driving each speaker. -/
  host : Fin R → H
  /-- Every host is either the sender or drives at least one speaker. -/
  hosts_covered : ∀ h : H, h = sender ∨ ∃ r : Fin R, host r = h
  /-- Canonical speaker index representing each speaker's physical playback device. -/
  device : Fin R → Fin R
  device_idem : ∀ r : Fin R, device (device r) = device r
  device_host : ∀ r : Fin R, host (device r) = host r
  /-- Frames per capture block (`none`) or samples per playback block (`some (device r)`). -/
  devBlockSize : Option (Fin R) → ℕ
  devBlockSize_pos : ∀ x : Option (Fin R), 0 < devBlockSize x
  /-- Per-speaker hardware request lead, in seconds on the speaker's device clock. -/
  speakerLead : Fin R → ℝ
  speakerLead_pos : ∀ r : Fin R, 0 < speakerLead r
  /-- Capture device ring-buffer depth, in blocks. -/
  captureBuffer : ℕ
  captureBuffer_pos : 0 < captureBuffer
  /-- Per-link message capacity budget per true-time second. -/
  messages : ℕ
  messages_pos : 0 < messages
  /-- Per-link source-frame capacity budget per true-time second. -/
  frames : ℕ
  frames_pos : 0 < frames

/-! ## Smooth unconstrained links -/

/-- Standard logistic sigmoid `(1 + exp (-x))⁻¹ ∈ (0, 1)`. -/
def sigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  unfold sigmoid
  exact inv_pos.mpr (by linarith [Real.exp_pos (-x)])

theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  unfold sigmoid
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-x)])

theorem sigmoid_mem (x : ℝ) : sigmoid x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sigmoid_pos x, sigmoid_lt_one x⟩

theorem sigmoid_add_neg (x : ℝ) : sigmoid x + sigmoid (-x) = 1 := by
  unfold sigmoid
  have h1 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have h2 : Real.exp (- -x) = (Real.exp (-x))⁻¹ := by rw [neg_neg, Real.exp_neg, inv_inv]
  rw [h2]
  have hne1 : 1 + Real.exp (-x) ≠ 0 := by linarith
  have hne2 : 1 + (Real.exp (-x))⁻¹ ≠ 0 := by positivity
  field_simp [hne1, hne2, h1.ne']
  ring

theorem continuous_sigmoid : Continuous sigmoid := by
  unfold sigmoid
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
    fun x => by simp only [Pi.add_apply, Function.comp_apply]; linarith [Real.exp_pos (-x)]

theorem measurable_sigmoid : Measurable sigmoid := continuous_sigmoid.measurable

/-- Smooth bounded GP modulation `(1 + tanh z) / 2 ∈ (0, 1)`. -/
def unitMod (z : ℝ) : ℝ := (1 + Real.tanh z) / 2

theorem unitMod_pos (z : ℝ) : 0 < unitMod z := by
  unfold unitMod
  have h := (abs_lt.mp (abs_tanh_lt_one z)).1
  linarith

theorem unitMod_lt_one (z : ℝ) : unitMod z < 1 := by
  unfold unitMod
  have h := (abs_lt.mp (abs_tanh_lt_one z)).2
  linarith

theorem continuous_unitMod : Continuous unitMod := by
  unfold unitMod
  exact (continuous_const.add continuous_tanh).div_const 2

/-- Softmax duty-cycle load `exp (a i) / (1 + ∑ j, exp (a j)) ∈ (0, 1)`, guaranteeing that the
total combined blocking load stays strictly below `1` everywhere without hard cutoffs. -/
def softmaxLoad {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (a i) / (1 + ∑ j : ι, Real.exp (a j))

theorem softmaxLoad_denom_pos {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    0 < 1 + ∑ j : ι, Real.exp (a j) := by
  have hnn : 0 ≤ ∑ j : ι, Real.exp (a j) := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  linarith

theorem softmaxLoad_pos {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    0 < softmaxLoad a i :=
  div_pos (Real.exp_pos (a i)) (softmaxLoad_denom_pos a)

theorem sum_softmaxLoad_lt_one {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∑ i : ι, softmaxLoad a i < 1 := by
  unfold softmaxLoad
  rw [← Finset.sum_div, div_lt_one (softmaxLoad_denom_pos a)]
  linarith

theorem softmaxLoad_lt_one {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    softmaxLoad a i < 1 := by
  have hle : softmaxLoad a i ≤ ∑ j : ι, softmaxLoad a j :=
    Finset.single_le_sum (fun j _ => (softmaxLoad_pos a j).le) (Finset.mem_univ i)
  exact lt_of_le_of_lt hle (sum_softmaxLoad_lt_one a)

/-! ## Time-rescaled smooth bounded Gaussian wander -/

/-- Smooth $C^1$ bounded wander driven by a unit-timescale continuous path `Z` rescaled to
correlation window `τ > 0` with amplitude `ν ≥ 0`. -/
def scaledBand (ν τ : ℝ) (Z : Time → ℝ) (t : Time) : ℝ :=
  smoothBand ν τ (fun u => Z (u / τ)) t

theorem abs_scaledBand_le {ν τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 < τ) (Z : Time → ℝ) (t : Time) :
    |scaledBand ν τ Z t| ≤ ν :=
  abs_smoothBand_le hν hτ (fun u => Z (u / τ)) t

theorem abs_scaledBand_sub_le {ν τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 < τ) {Z : Time → ℝ}
    (hZ : Continuous Z) (t₁ t₂ : Time) :
    |scaledBand ν τ Z t₂ - scaledBand ν τ Z t₁| ≤ (2 * ν / τ) * |t₂ - t₁| :=
  abs_smoothBand_sub_le hν hτ (hZ.comp (continuous_id.div_const τ)) t₁ t₂

theorem continuous_scaledBand {ν τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 < τ) {Z : Time → ℝ}
    (hZ : Continuous Z) : Continuous (scaledBand ν τ Z) :=
  continuous_smoothBand hν hτ (hZ.comp (continuous_id.div_const τ))

/-! ## Universal physical oscillator tolerance -/

/-- Universal physical crystal/NTP frequency tolerance `500 ppm` (`5 / 10000`, matching the POSIX
`adjtimex` slew ceiling). Host and audio-device oscillator log-rates saturate smoothly inside
`(-maxClockLogRate, maxClockLogRate)` via `tanh`, preventing unphysical super-exponential sample
rates while keeping the latent hierarchical rate distribution unconstrained and continuous. -/
def maxClockLogRate : ℝ := 5 / 10000

theorem maxClockLogRate_pos : 0 < maxClockLogRate := by
  unfold maxClockLogRate; norm_num

/-- Smooth `tanh` saturation into `(-maxClockLogRate, maxClockLogRate)`. -/
def clampLogRate (x : ℝ) : ℝ := maxClockLogRate * Real.tanh (x / maxClockLogRate)

theorem abs_clampLogRate_lt (x : ℝ) : |clampLogRate x| < maxClockLogRate := by
  unfold clampLogRate
  rw [abs_mul, abs_of_pos maxClockLogRate_pos]
  calc maxClockLogRate * |Real.tanh (x / maxClockLogRate)|
      < maxClockLogRate * 1 := mul_lt_mul_of_pos_left (abs_tanh_lt_one _) maxClockLogRate_pos
    _ = maxClockLogRate := mul_one _

theorem abs_clampLogRate_le (x : ℝ) : |clampLogRate x| ≤ maxClockLogRate :=
  (abs_clampLogRate_lt x).le

theorem continuous_clampLogRate : Continuous clampLogRate := by
  unfold clampLogRate
  exact continuous_const.mul (continuous_tanh.comp (continuous_id.div_const _))

/-! ## Regime-switched GP-modulated two-phase hyper-exponential Cox processes -/

/-- Active integer regime index of an entity with monotone unit-rate Poisson switch path
`sw : Time → ℝ` and hyperprior-drawn switch rate `lamSw > 0` at true time `t`. -/
def regimeIdx (sw : Time → ℝ) (lamSw : ℝ) (t : Time) : ℤ :=
  ⌊sw (lamSw * t)⌋

theorem regimeIdx_zero {sw : Time → ℝ} (h0 : sw 0 = 0) (lamSw : ℝ) :
    regimeIdx sw lamSw 0 = 0 := by
  simp [regimeIdx, h0]

theorem regimeIdx_mono {sw : Time → ℝ} (hm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw) :
    Monotone (regimeIdx sw lamSw) := fun _ _ hst =>
  Int.floor_le_floor (hm (mul_le_mul_of_nonneg_left hst hlam))

theorem regimeIdx_shift {sw : Time → ℝ} {lamSw c : ℝ} {k₀ : ℤ}
    (hk : sw (-(lamSw * c)) = (k₀ : ℝ)) (u : Time) :
    regimeIdx (fun v => sw (v + -(lamSw * c)) - sw (-(lamSw * c))) lamSw u
      = regimeIdx sw lamSw (u - c) - k₀ := by
  unfold regimeIdx
  rw [hk, Int.floor_sub_intCast, show lamSw * u + -(lamSw * c) = lamSw * (u - c) by ring]

/-- Indicator of `{u | regimeIdx sw lamSw u = m}` is measurable whenever `sw` is monotone and
`lamSw ≥ 0`. -/
theorem measurableSet_regimeIdx_eq {sw : Time → ℝ} (hm : Monotone sw) {lamSw : ℝ}
    (hlam : 0 ≤ lamSw) (m : ℤ) :
    MeasurableSet {u : Time | regimeIdx sw lamSw u = m} :=
  (regimeIdx_mono hm hlam).measurable (measurableSet_singleton m)

/-- Cumulative redraw intensity `∫_0^t rate (regimeIdx sw lamSw u) du` for a regime-switched
inhomogeneous Poisson redraw clock. Continuous, monotone for nonneg `rate`, free of wall-clock
teleportation across regime switches, and exactly equivariant under arbitrary real time shifts. -/
def cumIntensity (sw : Time → ℝ) (lamSw : ℝ) (rate : ℤ → ℝ) (t : Time) : ℝ :=
  ∫ u in (0 : ℝ)..t, rate (regimeIdx sw lamSw u)

theorem cumIntensity_zero (sw : Time → ℝ) (lamSw : ℝ) (rate : ℤ → ℝ) :
    cumIntensity sw lamSw rate 0 = 0 := by
  simp [cumIntensity]

theorem intervalIntegrable_regimeConst {sw : Time → ℝ} (hm : Monotone sw) {lamSw : ℝ}
    (hlam : 0 ≤ lamSw) (rate : ℤ → ℝ) (a b : Time) :
    IntervalIntegrable (fun u => rate (regimeIdx sw lamSw u)) volume a b := by
  have hmeas : Measurable (fun u => rate (regimeIdx sw lamSw u)) :=
    (measurable_of_countable rate).comp (regimeIdx_mono hm hlam).measurable
  let S := Finset.Icc (regimeIdx sw lamSw (min a b)) (regimeIdx sw lamSw (max a b))
  let B : ℝ := ∑ m ∈ S, |rate m|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := B))
    hmeas.aestronglyMeasurable ?_
  show ∀ᵐ u ∂volume.restrict (Set.uIoc a b), ‖rate (regimeIdx sw lamSw u)‖ ≤ ‖B‖
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hB]
  have hu' : u ∈ Set.Icc (min a b) (max a b) :=
    ⟨(Set.mem_uIoc.mp hu).elim (fun h => (min_le_left a b).trans h.1.le)
        (fun h => (min_le_right a b).trans h.1.le),
     (Set.mem_uIoc.mp hu).elim (fun h => h.2.trans (le_max_right a b))
        (fun h => h.2.trans (le_max_left a b))⟩
  have hmem : regimeIdx sw lamSw u ∈ S :=
    Finset.mem_Icc.mpr ⟨regimeIdx_mono hm hlam hu'.1, regimeIdx_mono hm hlam hu'.2⟩
  exact Finset.single_le_sum (f := fun m => |rate m|) (fun _ _ => abs_nonneg _) hmem

theorem cumIntensity_mono {sw : Time → ℝ} (hm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate : ℤ → ℝ} (hnn : ∀ m, 0 ≤ rate m) :
    Monotone (cumIntensity sw lamSw rate) := by
  intro s t hst
  unfold cumIntensity
  have h1 := intervalIntegrable_regimeConst hm hlam rate 0 s
  have h2 := intervalIntegrable_regimeConst hm hlam rate s t
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hge : 0 ≤ ∫ u in s..t, rate (regimeIdx sw lamSw u) :=
    intervalIntegral.integral_nonneg hst fun u _ => hnn _
  linarith

theorem cumIntensity_sub {sw : Time → ℝ} (hm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    (rate : ℤ → ℝ) (s t : Time) :
    cumIntensity sw lamSw rate t - cumIntensity sw lamSw rate s
      = ∫ u in s..t, rate (regimeIdx sw lamSw u) := by
  unfold cumIntensity
  have h1 := intervalIntegrable_regimeConst hm hlam rate 0 s
  have h2 := intervalIntegrable_regimeConst hm hlam rate s t
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

theorem cumIntensity_shift {sw : Time → ℝ} (hm : Monotone sw) {lamSw c : ℝ} (hlam : 0 ≤ lamSw)
    {k₀ : ℤ} (hk : sw (-(lamSw * c)) = (k₀ : ℝ)) (rate : ℤ → ℝ) (t : Time) :
    cumIntensity (fun v => sw (v + -(lamSw * c)) - sw (-(lamSw * c))) lamSw
        (fun m => rate (m + k₀)) t
      = cumIntensity sw lamSw rate (t - c) - cumIntensity sw lamSw rate (-c) := by
  unfold cumIntensity
  have hfun : (fun u => rate (regimeIdx (fun v => sw (v + -(lamSw * c)) - sw (-(lamSw * c)))
        lamSw u + k₀))
      = fun u => rate (regimeIdx sw lamSw (u - c)) := by
    funext u
    rw [regimeIdx_shift hk u, sub_add_cancel]
  rw [hfun, intervalIntegral.integral_comp_sub_right (f := fun v => rate (regimeIdx sw lamSw v)) c,
    zero_sub, ← cumIntensity_sub hm hlam rate (-c) (t - c)]
  rfl

/-- Cumulative active intensity spent in regime `m` up to true time `t` (negative for `t < 0`),
with nonneg instantaneous intensity `phaseRate m u`. -/
def regimeCumIntensity (sw : Time → ℝ) (lamSw : ℝ) (phaseRate : ℤ → Time → ℝ) (m : ℤ)
    (t : Time) : ℝ :=
  ∫ u in (0 : ℝ)..t, if regimeIdx sw lamSw u = m then phaseRate m u else 0

theorem regimeCumIntensity_zero (sw : Time → ℝ) (lamSw : ℝ) (phaseRate : ℤ → Time → ℝ) (m : ℤ) :
    regimeCumIntensity sw lamSw phaseRate m 0 = 0 := by
  simp [regimeCumIntensity]

/-- If `m` lies strictly outside the closed interval of regimes visited between `0` and `t`,
its cumulative intensity up to `t` is zero. -/
theorem regimeCumIntensity_eq_zero_of_not_mem {sw : Time → ℝ} (h0 : sw 0 = 0) (hm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) (phaseRate : ℤ → Time → ℝ) {m : ℤ} {t : Time}
    (hmem : m ∉ Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t))) :
    regimeCumIntensity sw lamSw phaseRate m t = 0 := by
  unfold regimeCumIntensity
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
  · exact intervalIntegral.integral_zero
  rw [ite_eq_right]
  intro heq
  apply hmem
  rw [Finset.mem_Icc]
  have hmono := regimeIdx_mono hm hlam
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht] at hu
    have h0' : 0 ≤ regimeIdx sw lamSw u := by
      rw [← regimeIdx_zero h0 lamSw]; exact hmono hu.1
    have h1 : regimeIdx sw lamSw u ≤ regimeIdx sw lamSw t := hmono hu.2
    rw [heq] at h0' h1
    exact ⟨le_trans (min_le_left _ _) h0', le_trans h1 (le_max_right _ _)⟩
  · rw [Set.uIcc_of_ge ht] at hu
    have h0' : regimeIdx sw lamSw t ≤ regimeIdx sw lamSw u := hmono hu.1
    have h1 : regimeIdx sw lamSw u ≤ 0 := by
      rw [← regimeIdx_zero h0 lamSw]; exact hmono hu.2
    rw [heq] at h0' h1
    exact ⟨le_trans (min_le_right _ _) h0', le_trans h1 (le_max_left _ _)⟩

/-- Interval integrability of a bounded nonneg continuous-in-time rate gated by `regimeIdx`. -/
theorem intervalIntegrable_regimeRate {sw : Time → ℝ} (hm : Monotone sw) {lamSw : ℝ}
    (hlam : 0 ≤ lamSw) {phaseRate : ℤ → Time → ℝ} {M : ℝ} (m : ℤ)
    (hcont : Continuous (phaseRate m)) (hnn : ∀ u, 0 ≤ phaseRate m u)
    (hbdd : ∀ u, phaseRate m u ≤ M) (a b : Time) :
    IntervalIntegrable (fun u => if regimeIdx sw lamSw u = m then phaseRate m u else 0)
      volume a b := by
  have hmeas : Measurable (fun u => if regimeIdx sw lamSw u = m then phaseRate m u else 0) :=
    hcont.measurable.ite (measurableSet_regimeIdx_eq hm hlam m) measurable_const
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := max 0 M))
    hmeas.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_max_left 0 M)]
  split_ifs
  · rw [abs_of_nonneg (hnn u)]
    exact (hbdd u).trans (le_max_right 0 M)
  · rw [abs_zero]
    exact le_max_left 0 M

/-- Cumulative intensity in regime `m` is monotone in time for bounded nonneg continuous rates. -/
theorem regimeCumIntensity_mono {sw : Time → ℝ} (hm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {phaseRate : ℤ → Time → ℝ} {M : ℝ} (m : ℤ)
    (hcont : Continuous (phaseRate m)) (hnn : ∀ u, 0 ≤ phaseRate m u)
    (hbdd : ∀ u, phaseRate m u ≤ M) :
    Monotone (regimeCumIntensity sw lamSw phaseRate m) := by
  intro s t hst
  unfold regimeCumIntensity
  have h1 := intervalIntegrable_regimeRate hm hlam m hcont hnn hbdd 0 s
  have h2 := intervalIntegrable_regimeRate hm hlam m hcont hnn hbdd s t
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hge : 0 ≤ ∫ u in s..t, if regimeIdx sw lamSw u = m then phaseRate m u else 0 := by
    refine intervalIntegral.integral_nonneg hst fun u _ => ?_
    split_ifs
    · exact hnn u
    · exact le_rfl
  linarith

/-- Increment of cumulative intensity in regime `m` over `[s, t]`. -/
theorem regimeCumIntensity_sub {sw : Time → ℝ} (hm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {phaseRate : ℤ → Time → ℝ} {M : ℝ} (m : ℤ)
    (hcont : Continuous (phaseRate m)) (hnn : ∀ u, 0 ≤ phaseRate m u)
    (hbdd : ∀ u, phaseRate m u ≤ M) (s t : Time) :
    regimeCumIntensity sw lamSw phaseRate m t - regimeCumIntensity sw lamSw phaseRate m s
      = ∫ u in s..t, if regimeIdx sw lamSw u = m then phaseRate m u else 0 := by
  unfold regimeCumIntensity
  have h1 := intervalIntegrable_regimeRate hm hlam m hcont hnn hbdd 0 s
  have h2 := intervalIntegrable_regimeRate hm hlam m hcont hnn hbdd s t
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

/-- Exact real-time shift equivariance of `regimeCumIntensity`. -/
theorem regimeCumIntensity_shift {sw : Time → ℝ} (hm : Monotone sw) {lamSw c : ℝ}
    (hlam : 0 ≤ lamSw) {k₀ : ℤ} (hk : sw (-(lamSw * c)) = (k₀ : ℝ))
    {phaseRate : ℤ → Time → ℝ} {M : ℤ → ℝ}
    (hcont : ∀ m, Continuous (phaseRate m)) (hnn : ∀ m u, 0 ≤ phaseRate m u)
    (hbdd : ∀ m u, phaseRate m u ≤ M m) (m : ℤ) (t : Time) :
    regimeCumIntensity (fun v => sw (v + -(lamSw * c)) - sw (-(lamSw * c))) lamSw
        (fun j u => phaseRate (j + k₀) (u - c)) m t
      = regimeCumIntensity sw lamSw phaseRate (m + k₀) (t - c)
        - regimeCumIntensity sw lamSw phaseRate (m + k₀) (-c) := by
  unfold regimeCumIntensity
  have hfun : (fun u => if regimeIdx (fun v => sw (v + -(lamSw * c)) - sw (-(lamSw * c)))
          lamSw u = m then phaseRate (m + k₀) (u - c) else 0)
      = fun u => if regimeIdx sw lamSw (u - c) = m + k₀ then phaseRate (m + k₀) (u - c) else 0 := by
    funext u
    rw [regimeIdx_shift hk u]
    congr 1
    exact propext sub_eq_iff_eq_add
  rw [hfun,
    intervalIntegral.integral_comp_sub_right
      (f := fun v => if regimeIdx sw lamSw v = m + k₀ then phaseRate (m + k₀) v else 0) c,
    zero_sub,
    ← regimeCumIntensity_sub hm hlam (m + k₀) (hcont _) (hnn _) (hbdd _) (-c) (t - c)]
  rfl

/-- Raw regime-switched GP-modulated two-phase hyper-exponential Cox work path: sums over the
finitely many regimes visited between `0` and `t`, scaling each regime's unit-rate `Exp(1)`
compound-Poisson paths `path₁ m` and `path₂ m` by its fast/slow mean durations `mean₁ m`,
`mean₂ m`. -/
def switchedCoxRaw (sw : Time → ℝ) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (path₁ path₂ : ℤ → Time → ℝ) (t : Time) : ℝ :=
  ∑ m ∈ Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t)),
    (mean₁ m * path₁ m (regimeCumIntensity sw lamSw rate₁ m t)
      + mean₂ m * path₂ m (regimeCumIntensity sw lamSw rate₂ m t))

theorem switchedCoxRaw_zero {sw : Time → ℝ} (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) {path₁ path₂ : ℤ → Time → ℝ}
    (hp₁ : ∀ m, path₁ m 0 = 0) (hp₂ : ∀ m, path₂ m 0 = 0) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ 0 = 0 := by
  unfold switchedCoxRaw
  refine Finset.sum_eq_zero fun m _ => ?_
  simp [regimeCumIntensity_zero, hp₁, hp₂]

/-- `switchedCoxRaw` can be summed over any finite set of regimes covering those visited between
`0` and `t`. -/
theorem switchedCoxRaw_eq_sum {sw : Time → ℝ} (h0 : sw 0 = 0) (hm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) (rate₁ rate₂ : ℤ → Time → ℝ) (mean₁ mean₂ : ℤ → ℝ)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁ : ∀ m, path₁ m 0 = 0) (hp₂ : ∀ m, path₂ m 0 = 0)
    {t : Time} {S : Finset ℤ}
    (hS : Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t)) ⊆ S) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ t
      = ∑ m ∈ S,
          (mean₁ m * path₁ m (regimeCumIntensity sw lamSw rate₁ m t)
            + mean₂ m * path₂ m (regimeCumIntensity sw lamSw rate₂ m t)) := by
  unfold switchedCoxRaw
  refine Finset.sum_subset hS fun m _ hmem => ?_
  rw [regimeCumIntensity_eq_zero_of_not_mem h0 hm hlam rate₁ hmem,
    regimeCumIntensity_eq_zero_of_not_mem h0 hm hlam rate₂ hmem, hp₁, hp₂]
  ring

/-- `switchedCoxRaw` is monotone for bounded nonneg continuous regime rates, nonneg means,
and monotone zero-at-zero paths. -/
theorem switchedCoxRaw_monotone {sw : Time → ℝ} (h0 : sw 0 = 0) (hm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    (hp₁m : ∀ m, Monotone (path₁ m)) (hp₂m : ∀ m, Monotone (path₂ m)) :
    Monotone (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂) := by
  intro s t hst
  let Is := Finset.Icc (min 0 (regimeIdx sw lamSw s)) (max 0 (regimeIdx sw lamSw s))
  let It := Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t))
  rw [switchedCoxRaw_eq_sum h0 hm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Is ∪ It) Finset.subset_union_left,
    switchedCoxRaw_eq_sum h0 hm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Is ∪ It) Finset.subset_union_right]
  refine Finset.sum_le_sum fun m _ => add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_left
      (hp₁m m (regimeCumIntensity_mono hm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst)) (hm₁ m)
  · exact mul_le_mul_of_nonneg_left
      (hp₂m m (regimeCumIntensity_mono hm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst)) (hm₂ m)

/-- On any interval `[s, t]` inside a single regime `m₀` (no switch between `s` and `t`),
`switchedCoxRaw` reduces to the exact two-phase hyper-exponential Cox increment of regime `m₀`. -/
theorem switchedCoxRaw_sub_single_regime {sw : Time → ℝ} (h0 : sw 0 = 0) (hm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    {s t : Time} {m₀ : ℤ} (hst : s ≤ t)
    (hs : regimeIdx sw lamSw s = m₀) (ht : regimeIdx sw lamSw t = m₀) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ t
      - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ s
      = mean₁ m₀ * (path₁ m₀ (regimeCumIntensity sw lamSw rate₁ m₀ t)
          - path₁ m₀ (regimeCumIntensity sw lamSw rate₁ m₀ s))
        + mean₂ m₀ * (path₂ m₀ (regimeCumIntensity sw lamSw rate₂ m₀ t)
          - path₂ m₀ (regimeCumIntensity sw lamSw rate₂ m₀ s)) := by
  let S := Finset.Icc (min 0 m₀) (max 0 m₀)
  have hSs : Finset.Icc (min 0 (regimeIdx sw lamSw s)) (max 0 (regimeIdx sw lamSw s)) ⊆ S := by
    rw [hs]
  have hSt : Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t)) ⊆ S := by
    rw [ht]
  rw [switchedCoxRaw_eq_sum h0 hm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 hSt,
    switchedCoxRaw_eq_sum h0 hm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 hSs,
    ← Finset.sum_sub_distrib]
  have hm₀S : m₀ ∈ S := Finset.mem_Icc.mpr ⟨min_le_right 0 m₀, le_max_right 0 m₀⟩
  rw [Finset.sum_eq_single m₀]
  · ring
  · intro m _ hmne
    have hconst : ∀ (r : ℤ → Time → ℝ) (hcr : Continuous (r m)) (hnn : ∀ u, 0 ≤ r m u)
        (hb : ∀ u, r m u ≤ M₁ m ∨ r m u ≤ M₂ m),
        regimeCumIntensity sw lamSw r m t = regimeCumIntensity sw lamSw r m s := by
      intro r hcr hnn hb
      have hsub : regimeCumIntensity sw lamSw r m t - regimeCumIntensity sw lamSw r m s = 0 := by
        have hM : ∃ M, ∀ u, r m u ≤ M := ⟨max (M₁ m) (M₂ m), fun u =>
          (hb u).elim (fun h => h.trans (le_max_left _ _)) (fun h => h.trans (le_max_right _ _))⟩
        obtain ⟨M, hMb⟩ := hM
        rw [regimeCumIntensity_sub hm hlam m hcr hnn hMb s t,
          intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
        · exact intervalIntegral.integral_zero
        rw [Set.uIcc_of_le hst] at hu
        have h1 : m₀ ≤ regimeIdx sw lamSw u := by
          rw [← hs]; exact regimeIdx_mono hm hlam hu.1
        have h2 : regimeIdx sw lamSw u ≤ m₀ := by
          rw [← ht]; exact regimeIdx_mono hm hlam hu.2
        have heq : regimeIdx sw lamSw u = m₀ := le_antisymm h2 h1
        rw [heq, ite_eq_right]
        exact fun h => absurd h.symm hmne
      linarith
    have h1 := hconst rate₁ (hcont₁ m) (hnn₁ m) (fun u => Or.inl (hbdd₁ m u))
    have h2 := hconst rate₂ (hcont₂ m) (hnn₂ m) (fun u => Or.inr (hbdd₂ m u))
    rw [h1, h2]
    ring
  · intro h; exact absurd hm₀S h

/-- Exact real-time shift equivariance of `switchedCoxRaw`: shifting the switch path by
`-(lamSw * c)`, re-indexing regimes by `+k₀`, and shifting each regime's compound-Poisson paths by
its cumulative intensity at `-c` yields `raw (t - c) - raw (-c)` identically for every `t`. -/
theorem switchedCoxRaw_shift {sw : Time → ℝ} (h0 : sw 0 = 0) (hm : Monotone sw)
    {lamSw c : ℝ} (hlam : 0 ≤ lamSw) {k₀ : ℤ} (hk : sw (-(lamSw * c)) = (k₀ : ℝ))
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    (t : Time) :
    let sw' : Time → ℝ := fun v => sw (v + -(lamSw * c)) - sw (-(lamSw * c))
    let a₁ : ℤ → ℝ := fun m => regimeCumIntensity sw lamSw rate₁ (m + k₀) (-c)
    let a₂ : ℤ → ℝ := fun m => regimeCumIntensity sw lamSw rate₂ (m + k₀) (-c)
    let path₁' : ℤ → Time → ℝ := fun m v => path₁ (m + k₀) (v + a₁ m) - path₁ (m + k₀) (a₁ m)
    let path₂' : ℤ → Time → ℝ := fun m v => path₂ (m + k₀) (v + a₂ m) - path₂ (m + k₀) (a₂ m)
    switchedCoxRaw sw' lamSw (fun m u => rate₁ (m + k₀) (u - c))
        (fun m u => rate₂ (m + k₀) (u - c)) (fun m => mean₁ (m + k₀)) (fun m => mean₂ (m + k₀))
        path₁' path₂' t
      = switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ (t - c)
        - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ (-c) := by
  intro sw' a₁ a₂ path₁' path₂'
  have hsw'0 : sw' 0 = 0 := by simp [sw']
  have hsw'm : Monotone sw' := fun a b hab => sub_le_sub_right (hm (by linarith)) _
  have hp₁'0 : ∀ m, path₁' m 0 = 0 := fun m => by simp [path₁']
  have hp₂'0 : ∀ m, path₂' m 0 = 0 := fun m => by simp [path₂']
  let S₁ := Finset.Icc (min 0 (regimeIdx sw' lamSw t)) (max 0 (regimeIdx sw' lamSw t))
  let S₂ := Finset.Icc (min 0 (regimeIdx sw lamSw (t - c))) (max 0 (regimeIdx sw lamSw (t - c)))
  let S₃ := Finset.Icc (min 0 (regimeIdx sw lamSw (-c))) (max 0 (regimeIdx sw lamSw (-c)))
  let Sbig := (S₁.image (· + k₀)) ∪ S₂ ∪ S₃
  let Sshift := Sbig.image (· - k₀)
  have hS₁ : S₁ ⊆ Sshift := fun m hmS => by
    refine Finset.mem_image.mpr ⟨m + k₀, ?_, by omega⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmS))
  have hS₂ : S₂ ⊆ Sbig := Finset.subset_union_left.trans' Finset.subset_union_right
  have hS₃ : S₃ ⊆ Sbig := Finset.subset_union_right
  rw [switchedCoxRaw_eq_sum hsw'0 hsw'm hlam _ _ _ _ hp₁'0 hp₂'0 hS₁,
    switchedCoxRaw_eq_sum h0 hm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 hS₂,
    switchedCoxRaw_eq_sum h0 hm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 hS₃,
    ← Finset.sum_sub_distrib]
  dsimp only [Sshift]
  rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmk : (m - k₀) + k₀ = m := sub_add_cancel m k₀
  have hI₁ := regimeCumIntensity_shift hm hlam hk hcont₁ hnn₁ hbdd₁ (m - k₀) t
  have hI₂ := regimeCumIntensity_shift hm hlam hk hcont₂ hnn₂ hbdd₂ (m - k₀) t
  dsimp only [path₁', path₂', a₁, a₂]
  change mean₁ (m - k₀ + k₀) * (path₁ (m - k₀ + k₀)
        (regimeCumIntensity sw' lamSw (fun j u => rate₁ (j + k₀) (u - c)) (m - k₀) t
          + regimeCumIntensity sw lamSw rate₁ (m - k₀ + k₀) (-c))
        - path₁ (m - k₀ + k₀) (regimeCumIntensity sw lamSw rate₁ (m - k₀ + k₀) (-c)))
      + mean₂ (m - k₀ + k₀) * (path₂ (m - k₀ + k₀)
        (regimeCumIntensity sw' lamSw (fun j u => rate₂ (j + k₀) (u - c)) (m - k₀) t
          + regimeCumIntensity sw lamSw rate₂ (m - k₀ + k₀) (-c))
        - path₂ (m - k₀ + k₀) (regimeCumIntensity sw lamSw rate₂ (m - k₀ + k₀) (-c))) = _
  rw [hI₁, hI₂, hmk, sub_add_cancel, sub_add_cancel]
  ring

/-- Tamed regime-switched Cox work path: equals `switchedCoxRaw` whenever the path is tame and
monotone, and `0` on the null set of untame paths so every outcome deterministically builds a
finite-backlog world (`Tame`, `Monotone`, `zero`). -/
def switchedCox (sw : Time → ℝ) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (path₁ path₂ : ℤ → Time → ℝ) : Time → ℝ := by
  classical
  let raw := switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂
  exact if Tame raw ∧ Monotone raw then raw else fun _ => 0

theorem switchedCox_zero {sw : Time → ℝ} (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) {path₁ path₂ : ℤ → Time → ℝ}
    (hp₁ : ∀ m, path₁ m 0 = 0) (hp₂ : ∀ m, path₂ m 0 = 0) :
    switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ 0 = 0 := by
  unfold switchedCox
  split_ifs
  · exact switchedCoxRaw_zero lamSw rate₁ rate₂ mean₁ mean₂ hp₁ hp₂
  · rfl

theorem switchedCox_monotone (sw : Time → ℝ) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (path₁ path₂ : ℤ → Time → ℝ) :
    Monotone (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂) := by
  unfold switchedCox
  dsimp only
  split_ifs with h
  · exact h.2
  · exact monotone_const

theorem switchedCox_tame (sw : Time → ℝ) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (path₁ path₂ : ℤ → Time → ℝ) :
    Tame (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂) := by
  unfold switchedCox
  dsimp only
  split_ifs with h
  · exact h.1
  · exact ⟨0, fun n => by simp⟩

theorem switchedCox_eq_raw {sw : Time → ℝ} {lamSw : ℝ} {rate₁ rate₂ : ℤ → Time → ℝ}
    {mean₁ mean₂ : ℤ → ℝ} {path₁ path₂ : ℤ → Time → ℝ}
    (ht : Tame (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂))
    (hm : Monotone (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂)) :
    switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂
      = switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ := by
  unfold switchedCox
  dsimp only
  exact ite_eq_left ⟨ht, hm⟩

/-- Tameness is preserved by shifting a monotone path by any real time `c`. -/
theorem tame_shift_sub {X : Time → ℝ} (ht : Tame X) (hmono : Monotone X) (c : Time) :
    Tame (fun u => X (u - c) - X (-c)) := by
  obtain ⟨B, hB⟩ := ht
  refine ⟨⌈max 0 (X (-c) - X 0)⌉₊ + B + ⌈max 0 c⌉₊, fun n => ?_⟩
  set k := ⌈max 0 c⌉₊
  have hk : c ≤ (k : ℝ) := (le_max_right 0 c).trans (Nat.le_ceil _)
  have hm : -(↑(n + k) : ℝ) ≤ -(n : ℝ) - c := by push_cast; linarith
  have hXm : X (-(↑(n + k) : ℝ)) ≤ X (-(n : ℝ) - c) := hmono hm
  have hBn := hB (n + k)
  have hXc : X (-c) - X 0 ≤ (⌈max 0 (X (-c) - X 0)⌉₊ : ℝ) :=
    (le_max_right 0 _).trans (Nat.le_ceil _)
  have hsub : (X (0 - c) - X (-c)) - (X (-(n : ℝ) - c) - X (-c)) - (n : ℝ)
      = (X (-c) - X 0) + (X 0 - X (-(↑(n + k) : ℝ)) - ↑(n + k))
        + (X (-(↑(n + k) : ℝ)) - X (-(n : ℝ) - c)) + (k : ℝ) := by
    rw [zero_sub]; push_cast; ring
  rw [hsub]
  push_cast at hXm hBn ⊢
  linarith

theorem tame_shift_sub_iff {X : Time → ℝ} (hmono : Monotone X) (c : Time) :
    Tame (fun u => X (u - c) - X (-c)) ↔ Tame X := by
  refine ⟨fun h => ?_, fun h => tame_shift_sub h hmono c⟩
  have hmono' : Monotone (fun u => X (u - c) - X (-c)) :=
    fun a b hab => sub_le_sub_right (hmono (by linarith)) _
  have h2 := tame_shift_sub h hmono' (-c)
  have hfun : (fun u => (X (u - -c - c) - X (-c)) - (X (- -c - c) - X (-c)))
      = fun u => X u - X 0 := by
    funext u; ring_nf
  rw [hfun] at h2
  obtain ⟨B, hB⟩ := h2
  exact ⟨B, fun n => by simpa using hB n⟩

/-- Exact real-time shift equivariance of `switchedCox`. -/
theorem switchedCox_shift {sw : Time → ℝ} (h0 : sw 0 = 0) (hm : Monotone sw)
    {lamSw c : ℝ} (hlam : 0 ≤ lamSw) {k₀ : ℤ} (hk : sw (-(lamSw * c)) = (k₀ : ℝ))
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    (hp₁m : ∀ m, Monotone (path₁ m)) (hp₂m : ∀ m, Monotone (path₂ m)) (t : Time) :
    let sw' : Time → ℝ := fun v => sw (v + -(lamSw * c)) - sw (-(lamSw * c))
    let a₁ : ℤ → ℝ := fun m => regimeCumIntensity sw lamSw rate₁ (m + k₀) (-c)
    let a₂ : ℤ → ℝ := fun m => regimeCumIntensity sw lamSw rate₂ (m + k₀) (-c)
    let path₁' : ℤ → Time → ℝ := fun m v => path₁ (m + k₀) (v + a₁ m) - path₁ (m + k₀) (a₁ m)
    let path₂' : ℤ → Time → ℝ := fun m v => path₂ (m + k₀) (v + a₂ m) - path₂ (m + k₀) (a₂ m)
    switchedCox sw' lamSw (fun m u => rate₁ (m + k₀) (u - c))
        (fun m u => rate₂ (m + k₀) (u - c)) (fun m => mean₁ (m + k₀)) (fun m => mean₂ (m + k₀))
        path₁' path₂' t
      = switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ (t - c)
        - switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ (-c) := by
  intro sw' a₁ a₂ path₁' path₂'
  have hraw : switchedCoxRaw sw' lamSw (fun m u => rate₁ (m + k₀) (u - c))
        (fun m u => rate₂ (m + k₀) (u - c)) (fun m => mean₁ (m + k₀)) (fun m => mean₂ (m + k₀))
        path₁' path₂'
      = fun u => switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ (u - c)
          - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ (-c) :=
    funext fun u => switchedCoxRaw_shift h0 hm hlam hk hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hp₁0 hp₂0 u
  have hmono_raw : Monotone (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂) :=
    switchedCoxRaw_monotone h0 hm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      hp₁0 hp₂0 hp₁m hp₂m
  have hmono_raw' : Monotone (switchedCoxRaw sw' lamSw (fun m u => rate₁ (m + k₀) (u - c))
        (fun m u => rate₂ (m + k₀) (u - c)) (fun m => mean₁ (m + k₀)) (fun m => mean₂ (m + k₀))
        path₁' path₂') := by
    rw [hraw]; exact fun a b hab => sub_le_sub_right (hmono_raw (by linarith)) _
  unfold switchedCox
  have ht_iff : Tame (switchedCoxRaw sw' lamSw (fun m u => rate₁ (m + k₀) (u - c))
        (fun m u => rate₂ (m + k₀) (u - c)) (fun m => mean₁ (m + k₀)) (fun m => mean₂ (m + k₀))
        path₁' path₂')
      ↔ Tame (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂) := by
    rw [hraw]; exact tame_shift_sub_iff hmono_raw c
  by_cases ht : Tame (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂)
  · have ht' : Tame (switchedCoxRaw sw' lamSw (fun m u => rate₁ (m + k₀) (u - c))
        (fun m u => rate₂ (m + k₀) (u - c)) (fun m => mean₁ (m + k₀)) (fun m => mean₂ (m + k₀))
        path₁' path₂') := ht_iff.mpr ht
    rw [ite_eq_left ⟨ht', hmono_raw'⟩, ite_eq_left ⟨ht, hmono_raw⟩, hraw]
  · have ht' : ¬ Tame (switchedCoxRaw sw' lamSw (fun m u => rate₁ (m + k₀) (u - c))
        (fun m u => rate₂ (m + k₀) (u - c)) (fun m => mean₁ (m + k₀)) (fun m => mean₂ (m + k₀))
        path₁' path₂') := fun h => ht (ht_iff.mp h)
    rw [ite_eq_right (fun h => ht' h.1), ite_eq_right (fun h => ht h.1)]
    simp

/-! ## IEEE 802.11-style MAC retry backoff (coupled retry delay + retry-exhaustion loss) -/

/-- Binary exponential MAC retry backoff multiplier (`0, 1, 2, 4, 8` slots for `0, 1, 2, 3, 4`
link-layer retries given per-attempt failure probability `p ∈ (0, 1)` and uniform trigger `u`).
Exhaustion (`u < p ^ 5`) drops the packet in `lost`, coupling late delivery and packet loss. -/
def macRetryBackoff (p u : ℝ) : ℝ :=
  if u < p ^ 4 then 8
  else if u < p ^ 3 then 4
  else if u < p ^ 2 then 2
  else if u < p then 1
  else 0

theorem macRetryBackoff_nonneg (p u : ℝ) : 0 ≤ macRetryBackoff p u := by
  unfold macRetryBackoff; split_ifs <;> norm_num

theorem macRetryBackoff_le (p u : ℝ) : macRetryBackoff p u ≤ 8 := by
  unfold macRetryBackoff; split_ifs <;> norm_num

/-- **Pathwise Cox backlog dominance:** If a monotone tame path `X` has increments bounded above
by a dominating monotone tame path `Y` (`X t - X s ≤ Y t - Y s` for all `s ≤ t`), then its
backlog at every time `t` is bounded above by the backlog of `Y` at `t`. -/
theorem backlog_le_of_increment_le {X Y : Time → ℝ} (hXt : Tame X) (hXm : Monotone X)
    (hYt : Tame Y) (hYm : Monotone Y) (hle : ∀ s t, s ≤ t → X t - X s ≤ Y t - Y s)
    (t : Time) :
    backlog X t ≤ backlog Y t := by
  have hX := isBacklog_backlog hXt hXm t
  have hY := isBacklog_backlog hYt hYm t
  exact csSup_le ⟨0, t, le_rfl, by simp⟩ fun x hx => by
    obtain ⟨s, hs, rfl⟩ := hx
    exact (sub_le_sub_right (hle s t hs) (t - s)).trans
      (le_csSup (hYt.bddAbove hYm t) ⟨s, hs, rfl⟩)

end Unisono.Spec.UnifiedWorld
