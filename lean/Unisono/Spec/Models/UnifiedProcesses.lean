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

/-! ## Regime-switched GP-modulated two-phase hyper-exponential Cox processes -/

/-- Active integer regime index of an entity with unit-rate Poisson switch count `sw` and
hyperprior-drawn switch rate `lamSw > 0` at true time `t`. -/
def regimeIdx (sw : Cells) (lamSw : ℝ) (t : Time) : ℤ :=
  ⌊pausedPath sw (lamSw * t)⌋

theorem regimeIdx_zero (sw : Cells) (lamSw : ℝ) : regimeIdx sw lamSw 0 = 0 := by
  simp [regimeIdx, pausedPath_zero]

theorem regimeIdx_mono (sw : Cells) {lamSw : ℝ} (hlam : 0 ≤ lamSw) :
    Monotone (regimeIdx sw lamSw) := fun _ _ hst =>
  Int.floor_le_floor (pausedPath_monotone sw (mul_le_mul_of_nonneg_left hst hlam))

/-- Cumulative active intensity spent in regime `m` up to true time `t` (negative for `t < 0`),
with nonneg instantaneous intensity `phaseRate m u`. -/
def regimeCumIntensity (sw : Cells) (lamSw : ℝ) (phaseRate : ℤ → Time → ℝ) (m : ℤ)
    (t : Time) : ℝ :=
  ∫ u in (0 : ℝ)..t, if regimeIdx sw lamSw u = m then phaseRate m u else 0

theorem regimeCumIntensity_zero (sw : Cells) (lamSw : ℝ) (phaseRate : ℤ → Time → ℝ) (m : ℤ) :
    regimeCumIntensity sw lamSw phaseRate m 0 = 0 := by
  simp [regimeCumIntensity]

/-- If `m` lies strictly outside the closed interval of regimes visited between `0` and `t`,
its cumulative intensity up to `t` is zero. -/
theorem regimeCumIntensity_eq_zero_of_not_mem (sw : Cells) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    (phaseRate : ℤ → Time → ℝ) {m : ℤ} {t : Time}
    (hm : m ∉ Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t))) :
    regimeCumIntensity sw lamSw phaseRate m t = 0 := by
  unfold regimeCumIntensity
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
  · exact intervalIntegral.integral_zero
  rw [ite_eq_right]
  intro heq
  apply hm
  rw [Finset.mem_Icc]
  have hmono := regimeIdx_mono sw hlam
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht] at hu
    have h0 : 0 ≤ regimeIdx sw lamSw u := by
      rw [← regimeIdx_zero sw lamSw]; exact hmono hu.1
    have h1 : regimeIdx sw lamSw u ≤ regimeIdx sw lamSw t := hmono hu.2
    rw [heq] at h0 h1
    exact ⟨le_trans (min_le_left _ _) h0, le_trans h1 (le_max_right _ _)⟩
  · rw [Set.uIcc_of_ge ht] at hu
    have h0 : regimeIdx sw lamSw t ≤ regimeIdx sw lamSw u := hmono hu.1
    have h1 : regimeIdx sw lamSw u ≤ 0 := by
      rw [← regimeIdx_zero sw lamSw]; exact hmono hu.2
    rw [heq] at h0 h1
    exact ⟨le_trans (min_le_right _ _) h0, le_trans h1 (le_max_left _ _)⟩

/-- Indicator of `{u | regimeIdx sw lamSw u = m}` is measurable whenever `lamSw ≥ 0`
(since `regimeIdx` is monotone). -/
theorem measurableSet_regimeIdx_eq (sw : Cells) {lamSw : ℝ} (hlam : 0 ≤ lamSw) (m : ℤ) :
    MeasurableSet {u : Time | regimeIdx sw lamSw u = m} :=
  (regimeIdx_mono sw hlam).measurable (measurableSet_singleton m)

/-- Interval integrability of a bounded nonneg continuous-in-time rate gated by `regimeIdx`. -/
theorem intervalIntegrable_regimeRate (sw : Cells) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {phaseRate : ℤ → Time → ℝ} {M : ℝ} (m : ℤ)
    (hcont : Continuous (phaseRate m)) (hnn : ∀ u, 0 ≤ phaseRate m u)
    (hbdd : ∀ u, phaseRate m u ≤ M) (a b : Time) :
    IntervalIntegrable (fun u => if regimeIdx sw lamSw u = m then phaseRate m u else 0)
      volume a b := by
  have hm : Measurable (fun u => if regimeIdx sw lamSw u = m then phaseRate m u else 0) :=
    hcont.measurable.ite (measurableSet_regimeIdx_eq sw hlam m) measurable_const
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := max 0 M))
    hm.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_max_left 0 M)]
  split_ifs
  · rw [abs_of_nonneg (hnn u)]
    exact (hbdd u).trans (le_max_right 0 M)
  · rw [abs_zero]
    exact le_max_left 0 M

/-- Cumulative intensity in regime `m` is monotone in time for bounded nonneg continuous rates. -/
theorem regimeCumIntensity_mono (sw : Cells) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {phaseRate : ℤ → Time → ℝ} {M : ℝ} (m : ℤ)
    (hcont : Continuous (phaseRate m)) (hnn : ∀ u, 0 ≤ phaseRate m u)
    (hbdd : ∀ u, phaseRate m u ≤ M) :
    Monotone (regimeCumIntensity sw lamSw phaseRate m) := by
  intro s t hst
  unfold regimeCumIntensity
  have h1 := intervalIntegrable_regimeRate sw hlam m hcont hnn hbdd 0 s
  have h2 := intervalIntegrable_regimeRate sw hlam m hcont hnn hbdd s t
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hge : 0 ≤ ∫ u in s..t, if regimeIdx sw lamSw u = m then phaseRate m u else 0 := by
    refine intervalIntegral.integral_nonneg hst fun u _ => ?_
    split_ifs
    · exact hnn u
    · exact le_rfl
  linarith

/-- Increment of cumulative intensity in regime `m` over `[s, t]`. -/
theorem regimeCumIntensity_sub (sw : Cells) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {phaseRate : ℤ → Time → ℝ} {M : ℝ} (m : ℤ)
    (hcont : Continuous (phaseRate m)) (hnn : ∀ u, 0 ≤ phaseRate m u)
    (hbdd : ∀ u, phaseRate m u ≤ M) (s t : Time) :
    regimeCumIntensity sw lamSw phaseRate m t - regimeCumIntensity sw lamSw phaseRate m s
      = ∫ u in s..t, if regimeIdx sw lamSw u = m then phaseRate m u else 0 := by
  unfold regimeCumIntensity
  have h1 := intervalIntegrable_regimeRate sw hlam m hcont hnn hbdd 0 s
  have h2 := intervalIntegrable_regimeRate sw hlam m hcont hnn hbdd s t
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

/-- Raw regime-switched GP-modulated two-phase hyper-exponential Cox work path: sums over the
finitely many regimes visited between `0` and `t`, scaling each regime's unit-rate `Exp(1)`
compound-Poisson processes `cells₁ m` and `cells₂ m` by its fast/slow mean durations `mean₁ m`,
`mean₂ m`. -/
def switchedCoxRaw (sw : Cells) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (cells₁ cells₂ : ℤ → Cells) (t : Time) : ℝ :=
  ∑ m ∈ Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t)),
    (mean₁ m * pausedPath (cells₁ m) (regimeCumIntensity sw lamSw rate₁ m t)
      + mean₂ m * pausedPath (cells₂ m) (regimeCumIntensity sw lamSw rate₂ m t))

theorem switchedCoxRaw_zero (sw : Cells) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (cells₁ cells₂ : ℤ → Cells) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂ 0 = 0 := by
  unfold switchedCoxRaw
  refine Finset.sum_eq_zero fun m _ => ?_
  simp [regimeCumIntensity_zero, pausedPath_zero]

/-- `switchedCoxRaw` can be summed over any finite set of regimes covering those visited between
`0` and `t`. -/
theorem switchedCoxRaw_eq_sum (sw : Cells) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    (rate₁ rate₂ : ℤ → Time → ℝ) (mean₁ mean₂ : ℤ → ℝ) (cells₁ cells₂ : ℤ → Cells)
    {t : Time} {S : Finset ℤ}
    (hS : Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t)) ⊆ S) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂ t
      = ∑ m ∈ S,
          (mean₁ m * pausedPath (cells₁ m) (regimeCumIntensity sw lamSw rate₁ m t)
            + mean₂ m * pausedPath (cells₂ m) (regimeCumIntensity sw lamSw rate₂ m t)) := by
  unfold switchedCoxRaw
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [regimeCumIntensity_eq_zero_of_not_mem sw hlam rate₁ hm,
    regimeCumIntensity_eq_zero_of_not_mem sw hlam rate₂ hm, pausedPath_zero, pausedPath_zero]
  ring

/-- `switchedCoxRaw` is monotone for bounded nonneg continuous regime rates and nonneg means. -/
theorem switchedCoxRaw_monotone (sw : Cells) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    (cells₁ cells₂ : ℤ → Cells) :
    Monotone (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂) := by
  intro s t hst
  let Is := Finset.Icc (min 0 (regimeIdx sw lamSw s)) (max 0 (regimeIdx sw lamSw s))
  let It := Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t))
  rw [switchedCoxRaw_eq_sum sw hlam rate₁ rate₂ mean₁ mean₂ cells₁ cells₂
      (S := Is ∪ It) Finset.subset_union_left,
    switchedCoxRaw_eq_sum sw hlam rate₁ rate₂ mean₁ mean₂ cells₁ cells₂
      (S := Is ∪ It) Finset.subset_union_right]
  refine Finset.sum_le_sum fun m _ => add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_left
      (pausedPath_monotone (cells₁ m)
        (regimeCumIntensity_mono sw hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst)) (hm₁ m)
  · exact mul_le_mul_of_nonneg_left
      (pausedPath_monotone (cells₂ m)
        (regimeCumIntensity_mono sw hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst)) (hm₂ m)

/-- On any interval `[s, t]` inside a single regime `m₀` (no switch between `s` and `t`),
`switchedCoxRaw` reduces to the exact two-phase hyper-exponential Cox increment of regime `m₀`. -/
theorem switchedCoxRaw_sub_single_regime (sw : Cells) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (cells₁ cells₂ : ℤ → Cells) {s t : Time} {m₀ : ℤ} (hst : s ≤ t)
    (hs : regimeIdx sw lamSw s = m₀) (ht : regimeIdx sw lamSw t = m₀) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂ t
      - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂ s
      = mean₁ m₀ * (pausedPath (cells₁ m₀) (regimeCumIntensity sw lamSw rate₁ m₀ t)
          - pausedPath (cells₁ m₀) (regimeCumIntensity sw lamSw rate₁ m₀ s))
        + mean₂ m₀ * (pausedPath (cells₂ m₀) (regimeCumIntensity sw lamSw rate₂ m₀ t)
          - pausedPath (cells₂ m₀) (regimeCumIntensity sw lamSw rate₂ m₀ s)) := by
  let S := Finset.Icc (min 0 m₀) (max 0 m₀)
  have hSs : Finset.Icc (min 0 (regimeIdx sw lamSw s)) (max 0 (regimeIdx sw lamSw s)) ⊆ S := by
    rw [hs]
  have hSt : Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t)) ⊆ S := by
    rw [ht]
  rw [switchedCoxRaw_eq_sum sw hlam rate₁ rate₂ mean₁ mean₂ cells₁ cells₂ hSt,
    switchedCoxRaw_eq_sum sw hlam rate₁ rate₂ mean₁ mean₂ cells₁ cells₂ hSs,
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
        rw [regimeCumIntensity_sub sw hlam m hcr hnn hMb s t,
          intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
        · exact intervalIntegral.integral_zero
        rw [Set.uIcc_of_le hst] at hu
        have h1 : m₀ ≤ regimeIdx sw lamSw u := by
          rw [← hs]; exact regimeIdx_mono sw hlam hu.1
        have h2 : regimeIdx sw lamSw u ≤ m₀ := by
          rw [← ht]; exact regimeIdx_mono sw hlam hu.2
        have heq : regimeIdx sw lamSw u = m₀ := le_antisymm h2 h1
        rw [heq, ite_eq_right]
        exact fun h => absurd h.symm hmne
      linarith
    have h1 := hconst rate₁ (hcont₁ m) (hnn₁ m) (fun u => Or.inl (hbdd₁ m u))
    have h2 := hconst rate₂ (hcont₂ m) (hnn₂ m) (fun u => Or.inr (hbdd₂ m u))
    rw [h1, h2]
    ring
  · intro h; exact absurd hm₀S h

/-- Tamed regime-switched Cox work path: equals `switchedCoxRaw` whenever the path is tame and
monotone, and `0` on the null set of untame paths so every outcome deterministically builds a
finite-backlog world (`Tame`, `Monotone`, `zero`). -/
def switchedCox (sw : Cells) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (cells₁ cells₂ : ℤ → Cells) : Time → ℝ := by
  classical
  let raw := switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂
  exact if Tame raw ∧ Monotone raw then raw else fun _ => 0

theorem switchedCox_zero (sw : Cells) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (cells₁ cells₂ : ℤ → Cells) :
    switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂ 0 = 0 := by
  unfold switchedCox
  split_ifs
  · exact switchedCoxRaw_zero sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂
  · rfl

theorem switchedCox_monotone (sw : Cells) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (cells₁ cells₂ : ℤ → Cells) :
    Monotone (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂) := by
  unfold switchedCox
  dsimp only
  split_ifs with h
  · exact h.2
  · exact monotone_const

theorem switchedCox_tame (sw : Cells) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (cells₁ cells₂ : ℤ → Cells) :
    Tame (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂) := by
  unfold switchedCox
  dsimp only
  split_ifs with h
  · exact h.1
  · exact ⟨0, fun n => by simp⟩

theorem switchedCox_eq_raw {sw : Cells} {lamSw : ℝ} {rate₁ rate₂ : ℤ → Time → ℝ}
    {mean₁ mean₂ : ℤ → ℝ} {cells₁ cells₂ : ℤ → Cells}
    (ht : Tame (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂))
    (hm : Monotone (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂)) :
    switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂
      = switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ cells₁ cells₂ := by
  unfold switchedCox
  dsimp only
  exact ite_eq_left ⟨ht, hm⟩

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
