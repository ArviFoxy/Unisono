/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain a copy of the MPL at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightDevClosedLoop

@[expose] public noncomputable section

/-!
# Unconditional Full-Prior Closed-Loop Playback Device `L²` Bound (`UnifiedTightOutDevL2`)

This module proves the playback-side closed-loop device timestamp estimation `L²` bound for
`unifiedTightSolution`, completing the device-error half of the unconditional full-prior
`syncCost`, `latencyCost`, and `trackingCost` bounds on `UnifiedWorld`.

Key theorems exported:
- `out_clockSlip_abs_le_env`: sharp playback clock-slip envelope (`outAt` vs `hostReading`),
  invariant to arbitrary Gaussian `devStartTime`.
- `outBadCap`, `outPBiasBacklogCap`, `outBlockCovFactor`, `outDevErrAt`,
  `speakerOutDevErrFrame`, `fpOutDevL2Sq`: 100%-parametric playback device error envelope and
  full-prior `L²` bound (zero hardcoded non-physical constants; `min (h + 1) 18` is the
  proof-only analytic minimizer of the world prior's outlier exponent).
- `abs_outOrigin_sub_out_le_outDevErrAt` & `abs_outOrigin_sub_out_le_speakerOutDevErrFrame`:
  deterministic domination of `|outOriginExact + k / rate - r_h(out k)|` for every played frame.
- `unifiedTightSolution_outDev_longRun_sq_le`: unconditional 100%-parametric `longRun` `L²`
  bound `≤ ofReal (fpOutDevL2Sq dep knobs r)`, handling arbitrary Gaussian `devStartTime ∈ ℝ`
  with zero penalty via the telescoping `min M (a + b) + (c - b) ≤ min M a + c` cancellation and
  at-most-`(2 + u)` boundary multiplicity (`covFactor = exp κ * (1 + u + (3 + u) / outBlock)`).
-/

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (longRun_add_le longRun_const_mul_le
  unifiedWorld_out_sub_bounds unifiedWorld_capture_sub_bounds
  fpDevBiasLoad fpDevBiasRate fpDevBiasLoad_nonneg fpDevBiasRate_nonneg
  unified_devBiasEp_inc_and_jump_le
  fp_measurable_hostRegime)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Playback `outAt` Clock-Slip Envelope, Start Time & Coordinate Independence -/

section OutAtHelpers

/-- Exact playback start time identity: `outAt θ ω dep r 0 = (1 / 4) * ω (.devStartG (dep.device r))`. -/
theorem outAt_zero_eq (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R) :
    PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0
      = (1 / 4 : ℝ) * p.2 (.devStartG (dep.device r)) := by
  unfold PathSample.outAt PathSample.devTimeOf PathSample.devStartTime
  simp only [Nat.cast_zero, zero_div, add_zero]
  set g := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
  have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep (some (dep.device r))
  have hbd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2)
    dep (some (dep.device r))
  have hsurj : Function.Surjective (clockAdvance g) :=
    clockAdvance_surjective hcont
      (clockAdvance_tendsto_atTop_of_bdd hcont hbd)
      (clockAdvance_tendsto_atBot_of_bdd hcont hbd)
  have hstrict := clockAdvance_strictMono hcont
  apply hstrict.injective
  rw [clockAdvance_clockAdvanceTime hsurj]
  rfl

/-- Sharp playback clock-slip envelope (`out_clockSlip_abs_le_env`):
for any speaker `r` and any output sample indices `k₁, k₂ : ℕ`,
`|r_h(out k₂) - r_h(out k₁) - (k₂ - k₁) / rate| ≤ exp(2κ) * (η_h + η_d) * |k₂ - k₁| / rate`. -/
theorem out_clockSlip_abs_le_env [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (k₁ k₂ : ℕ) :
    let w := unifiedWorld dep p
    let hst := dep.host r
    let rh := (w.clock hst).read
    |rh ((w.speaker r).out k₂) - rh ((w.speaker r).out k₁)
        - (((k₂ : ℝ) - (k₁ : ℝ)) / dep.rate)|
      ≤ Real.exp (2 * maxClockLogRate)
        * (hostClockRateEnv p hst + devClockRateEnv dep p (some (dep.device r)))
        * (|((k₂ : ℝ) - (k₁ : ℝ))| / dep.rate) := by
  intro w hst rh
  set x_dev : Option (Fin R) := some (dep.device r)
  set η : ℝ := Real.exp (2 * maxClockLogRate)
    * (hostClockRateEnv p hst + devClockRateEnv dep p x_dev)
  have hcase : ∀ a b : ℕ, a ≤ b →
      |rh ((w.speaker r).out b) - rh ((w.speaker r).out a) - (((b : ℝ) - (a : ℝ)) / dep.rate)|
        ≤ η * ((((b : ℝ) - (a : ℝ)) / dep.rate)) := by
    intro a b hab
    set Δ : ℝ := ((b : ℝ) - (a : ℝ)) / dep.rate
    have hΔ_nn : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) dep.rate_pos.le
    set ηh : ℝ := min maxClockLogRate (hostClockRateEnv p hst)
    set ηd : ℝ := min maxClockLogRate (devClockRateEnv dep p x_dev)
    have hηh_nn : 0 ≤ ηh :=
      le_min (by unfold maxClockLogRate; norm_num) (hostClockRateEnv_nonneg p hst)
    have hηd_nn : 0 ≤ ηd :=
      le_min (by unfold maxClockLogRate; norm_num)
        ((hostClockRateEnv_nonneg p (PathSample.devHost dep x_dev)).trans (le_max_left _ _))
    have hηh_le : ηh ≤ maxClockLogRate := min_le_left _ _
    have hηd_le : ηd ≤ maxClockLogRate := min_le_left _ _
    have hout_b : Real.exp (-ηd) * Δ ≤ (w.speaker r).out b - (w.speaker r).out a
        ∧ (w.speaker r).out b - (w.speaker r).out a ≤ Real.exp ηd * Δ := by
      set g := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep x_dev
      have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep x_dev
      have hbd_g : ∀ t, |g t| ≤ ηd := fun t =>
        le_min (PathSample.abs_devLogRateAt_le _ _ dep x_dev t) (abs_devLogRateAt_le_env dep p x_dev t)
      have hbd_max : ∀ u : Time, |g u| ≤ maxClockLogRate := fun u => (hbd_g u).trans hηd_le
      have hsurj : Function.Surjective (clockAdvance g) :=
        clockAdvance_surjective hcont
          (clockAdvance_tendsto_atTop_of_bdd hcont hbd_max)
          (clockAdvance_tendsto_atBot_of_bdd hcont hbd_max)
      have hsub := Unisono.Spec.StreamingWorld.clockAdvance_sub_bounds hcont hbd_g
        ((w.speaker r).out_strictMono.monotone hab)
      have hadv_eq : clockAdvance g ((w.speaker r).out b)
          - clockAdvance g ((w.speaker r).out a) = Δ := by
        change clockAdvance g (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x_dev
              (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((b : ℝ) / dep.rate))
            - clockAdvance g (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x_dev
              (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((a : ℝ) / dep.rate)) = Δ
        unfold PathSample.devTimeOf
        rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]
        dsimp only [Δ]; ring
      rw [hadv_eq] at hsub
      have hprod1 : Real.exp (-ηd) * Real.exp ηd = 1 := by rw [← Real.exp_add]; simp
      have hprod2 : Real.exp ηd * Real.exp (-ηd) = 1 := by rw [← Real.exp_add]; simp
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hsub.2 (Real.exp_pos (-ηd)).le
        rwa [← mul_assoc, hprod1, one_mul] at h1
      · have h1 := mul_le_mul_of_nonneg_left hsub.1 (Real.exp_pos ηd).le
        rwa [← mul_assoc, hprod2, one_mul] at h1
    have hclk_b : Real.exp (-ηh) * ((w.speaker r).out b - (w.speaker r).out a)
          ≤ rh ((w.speaker r).out b) - rh ((w.speaker r).out a)
        ∧ rh ((w.speaker r).out b) - rh ((w.speaker r).out a)
          ≤ Real.exp ηh * ((w.speaker r).out b - (w.speaker r).out a) := by
      have hsub := Unisono.Spec.StreamingWorld.clockAdvance_sub_bounds
        (PathSample.continuous_hostLogRateAt _ _ (extractRegular p.1 p.2) hst)
        (abs_hostLogRateAt_le_env p hst) ((w.speaker r).out_strictMono.monotone hab)
      have heq : rh ((w.speaker r).out b) - rh ((w.speaker r).out a)
          = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) hst)
              ((w.speaker r).out b)
            - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) hst)
              ((w.speaker r).out a) := by
        change (PathSample.hostOffsetScale (extractHyper p.1) hst
              * (extractDyn p.2) (.hostOffsetG hst) + clockAdvance _ _)
          - (PathSample.hostOffsetScale (extractHyper p.1) hst
              * (extractDyn p.2) (.hostOffsetG hst) + clockAdvance _ _) = _
        ring
      rw [heq]; exact hsub
    have hlo : Real.exp (-(ηh + ηd)) * Δ ≤ rh ((w.speaker r).out b) - rh ((w.speaker r).out a) := by
      have h1 := mul_le_mul_of_nonneg_left hout_b.1 (Real.exp_pos (-ηh)).le
      have hexp : Real.exp (-ηh) * (Real.exp (-ηd) * Δ) = Real.exp (-(ηh + ηd)) * Δ := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hexp] at h1; exact h1.trans hclk_b.1
    have hhi : rh ((w.speaker r).out b) - rh ((w.speaker r).out a) ≤ Real.exp (ηh + ηd) * Δ := by
      have h1 := mul_le_mul_of_nonneg_left hout_b.2 (Real.exp_pos ηh).le
      have hexp : Real.exp ηh * (Real.exp ηd * Δ) = Real.exp (ηh + ηd) * Δ := by
        rw [← mul_assoc, ← Real.exp_add]
      rw [hexp] at h1; exact hclk_b.2.trans h1
    have hup : Real.exp (ηh + ηd) - 1 ≤ Real.exp (2 * maxClockLogRate) * (ηh + ηd) := by
      have h1 : 1 - Real.exp (-(ηh + ηd)) ≤ ηh + ηd := by
        linarith [Real.add_one_le_exp (-(ηh + ηd))]
      have h2 : Real.exp (ηh + ηd) - 1 = Real.exp (ηh + ηd) * (1 - Real.exp (-(ηh + ηd))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; simp
      rw [h2]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (add_nonneg hηh_nn hηd_nn))
    have hdn : 1 - Real.exp (-(ηh + ηd)) ≤ Real.exp (2 * maxClockLogRate) * (ηh + ηd) := by
      have h1 : 1 - Real.exp (-(ηh + ηd)) ≤ ηh + ηd := by
        linarith [Real.add_one_le_exp (-(ηh + ηd))]
      have he1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
        Real.one_le_exp (by unfold maxClockLogRate; norm_num)
      nlinarith
    have hsum_le : ηh + ηd ≤ hostClockRateEnv p hst + devClockRateEnv dep p x_dev :=
      add_le_add (min_le_right _ _) (min_le_right _ _)
    have hcoef_le : Real.exp (2 * maxClockLogRate) * (ηh + ηd) ≤ η :=
      mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    rw [abs_le]; constructor <;> nlinarith
  rcases le_total k₁ k₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    exact hcase k₁ k₂ hle
  · have hrew : rh ((w.speaker r).out k₂) - rh ((w.speaker r).out k₁)
          - ((k₂ : ℝ) - (k₁ : ℝ)) / dep.rate
        = -(rh ((w.speaker r).out k₁) - rh ((w.speaker r).out k₂)
          - ((k₁ : ℝ) - (k₂ : ℝ)) / dep.rate) := by ring
    rw [hrew, abs_neg, abs_sub_comm (k₂ : ℝ) (k₁ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    exact hcase k₂ k₁ hle

/-- Deterministic worst-case playback clock-slip bound (`≤ (exp(2κ) - 1) * |k₂ - k₁| / rate`). -/
theorem out_clockSlip_abs_le_det [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (k₁ k₂ : ℕ) :
    let w := unifiedWorld dep p
    let rh := (w.clock (dep.host r)).read
    |rh ((w.speaker r).out k₂) - rh ((w.speaker r).out k₁)
        - (((k₂ : ℝ) - (k₁ : ℝ)) / dep.rate)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * (|((k₂ : ℝ) - (k₁ : ℝ))| / dep.rate) := by
  intro w rh
  have hcase : ∀ a b : ℕ, a ≤ b →
      |rh ((w.speaker r).out b) - rh ((w.speaker r).out a) - (((b : ℝ) - (a : ℝ)) / dep.rate)|
        ≤ (Real.exp (2 * maxClockLogRate) - 1) * (((b : ℝ) - (a : ℝ)) / dep.rate) := by
    intro a b hab
    set Δ : ℝ := ((b : ℝ) - (a : ℝ)) / dep.rate
    have hΔ_nn : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) dep.rate_pos.le
    obtain ⟨hout_lo, hout_hi⟩ := unifiedWorld_out_sub_bounds dep p r hab
    have hclk := Unisono.Spec.StreamingWorld.clockAdvance_sub_bounds
      (PathSample.continuous_hostLogRateAt _ _ (extractRegular p.1 p.2) (dep.host r))
      (PathSample.abs_hostLogRateAt_le _ _ (dep.host r))
      ((w.speaker r).out_strictMono.monotone hab)
    have heq : rh ((w.speaker r).out b) - rh ((w.speaker r).out a)
        = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) (dep.host r))
            ((w.speaker r).out b)
          - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) (dep.host r))
            ((w.speaker r).out a) := by
      change (PathSample.hostOffsetScale (extractHyper p.1) (dep.host r)
            * (extractDyn p.2) (.hostOffsetG (dep.host r)) + clockAdvance _ _)
        - (PathSample.hostOffsetScale (extractHyper p.1) (dep.host r)
            * (extractDyn p.2) (.hostOffsetG (dep.host r)) + clockAdvance _ _) = _
      ring
    rw [heq]
    have hlo : Real.exp (-(2 * maxClockLogRate)) * Δ
        ≤ clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) (dep.host r))
            ((w.speaker r).out b)
          - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) (dep.host r))
            ((w.speaker r).out a) := by
      have h1 := mul_le_mul_of_nonneg_left hout_lo (Real.exp_pos (-maxClockLogRate)).le
      have hexp : Real.exp (-maxClockLogRate) * (Real.exp (-maxClockLogRate) * Δ)
          = Real.exp (-(2 * maxClockLogRate)) * Δ := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hexp] at h1; exact h1.trans hclk.1
    have hhi : clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) (dep.host r))
            ((w.speaker r).out b)
          - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) (dep.host r))
            ((w.speaker r).out a)
        ≤ Real.exp (2 * maxClockLogRate) * Δ := by
      have h1 := mul_le_mul_of_nonneg_left hout_hi (Real.exp_pos maxClockLogRate).le
      have hexp : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * Δ)
          = Real.exp (2 * maxClockLogRate) * Δ := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hexp] at h1; exact hclk.2.trans h1
    have hsym : 1 - Real.exp (-(2 * maxClockLogRate)) ≤ Real.exp (2 * maxClockLogRate) - 1 := by
      have hpos : 0 ≤ (Real.exp maxClockLogRate - Real.exp (-maxClockLogRate)) ^ 2 := sq_nonneg _
      have hexp_mul : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      have hsq1 : Real.exp maxClockLogRate ^ 2 = Real.exp (2 * maxClockLogRate) := by
        rw [sq, ← Real.exp_add, ← two_mul]
      have hsq2 : Real.exp (-maxClockLogRate) ^ 2 = Real.exp (-(2 * maxClockLogRate)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith
    rw [abs_le]; constructor <;> nlinarith
  rcases le_total k₁ k₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    exact hcase k₁ k₂ hle
  · have hrew : rh ((w.speaker r).out k₂) - rh ((w.speaker r).out k₁)
          - ((k₂ : ℝ) - (k₁ : ℝ)) / dep.rate
        = -(rh ((w.speaker r).out k₁) - rh ((w.speaker r).out k₂)
          - ((k₁ : ℝ) - (k₂ : ℝ)) / dep.rate) := by ring
    rw [hrew, abs_neg, abs_sub_comm (k₂ : ℝ) (k₁ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    exact hcase k₂ k₁ hle

private theorem outAt_eq_of_hyper_eq (dep : Deployment H R) (r : Fin R)
    {θ₁ θ₂ : HyperSpace H R} {ω : DynSpace H R} (k : ℕ)
    (hcp : θ₁ (.devHostCouplingG (some (dep.device r))) = θ₂ (.devHostCouplingG (some (dep.device r))))
    (hhs : θ₁ (.hostSkewScaleG (dep.host r)) = θ₂ (.hostSkewScaleG (dep.host r)))
    (hha : ∀ j, θ₁ (.hostWanderAmpG (dep.host r) j) = θ₂ (.hostWanderAmpG (dep.host r) j))
    (hht : ∀ j, θ₁ (.hostWanderTimeG (dep.host r) j) = θ₂ (.hostWanderTimeG (dep.host r) j))
    (hds : θ₁ (.devSkewScaleG (some (dep.device r))) = θ₂ (.devSkewScaleG (some (dep.device r))))
    (hda : ∀ j, θ₁ (.devWanderAmpG (some (dep.device r)) j)
      = θ₂ (.devWanderAmpG (some (dep.device r)) j))
    (hdt : ∀ j, θ₁ (.devWanderTimeG (some (dep.device r)) j)
      = θ₂ (.devWanderTimeG (some (dep.device r)) j)) :
    PathSample.outAt (extractHyper θ₁) (extractDyn ω) dep r k
      = PathSample.outAt (extractHyper θ₂) (extractDyn ω) dep r k := by
  have hdl : PathSample.devLogRateAt (extractHyper θ₁) (extractDyn ω) dep (some (dep.device r))
      = PathSample.devLogRateAt (extractHyper θ₂) (extractDyn ω) dep (some (dep.device r)) := by
    funext t
    have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
    unfold PathSample.devLogRateAt
    rw [hdh]
    unfold PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
      PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.hostWanderTime
      PathSample.devSkewScale PathSample.devWanderAmp PathSample.devWanderTime PathSample.logNorm
    simp only [extractHyper, extractHyperCoord, hcp, hhs, hha, hht, hds, hda, hdt]
  unfold PathSample.outAt PathSample.devTimeOf
  rw [hdl]

private theorem outAt_eq_of_dyn_eq (dep : Deployment H R) (r : Fin R)
    {θ : HyperSpace H R} {ω₁ ω₂ : DynSpace H R} (k : ℕ)
    (hst : ω₁ (.devStartG (dep.device r)) = ω₂ (.devStartG (dep.device r)))
    (hhl : ω₁ (.hostLogRateG (dep.host r)) = ω₂ (.hostLogRateG (dep.host r)))
    (hhw : ∀ j, ω₁ (.hostWanderGP (dep.host r) j) = ω₂ (.hostWanderGP (dep.host r) j))
    (hdl : ω₁ (.devLogRateG (some (dep.device r))) = ω₂ (.devLogRateG (some (dep.device r))))
    (hdw : ∀ j, ω₁ (.devWanderGP (some (dep.device r)) j)
      = ω₂ (.devWanderGP (some (dep.device r)) j)) :
    PathSample.outAt (extractHyper θ) (extractDyn ω₁) dep r k
      = PathSample.outAt (extractHyper θ) (extractDyn ω₂) dep r k := by
  have hlr : PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₁) dep (some (dep.device r))
      = PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₂) dep (some (dep.device r)) := by
    funext t
    have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
    unfold PathSample.devLogRateAt
    rw [hdh]
    unfold PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
    simp only [extractDyn, extractDynCoord, hhl, hhw, hdl, hdw]
  have hst' : PathSample.devStartTime (extractDyn ω₁) (dep.device r)
      = PathSample.devStartTime (extractDyn ω₂) (dep.device r) := by
    unfold PathSample.devStartTime; simp only [extractDyn, extractDynCoord, hst]
  unfold PathSample.outAt PathSample.devTimeOf
  rw [hlr, hst']

private theorem outBlockDur_pos (dep : Deployment H R) (r : Fin R) :
    0 < (AlgConfig.ofDeployment dep).outBlockDur r := by
  unfold AlgConfig.outBlockDur
  have hob : (AlgConfig.ofDeployment dep).outBlock r = dep.devBlockSize (some (dep.device r)) :=
    outBlock_eq dep r
  have hpos : 0 < (AlgConfig.ofDeployment dep).outBlock r :=
    hob ▸ dep.devBlockSize_pos (some (dep.device r))
  exact div_pos (Nat.cast_pos.mpr hpos) dep.rate_pos

private theorem outClampSpan_nonneg (dep : Deployment H R) (n : ℕ) (r : Fin R) :
    0 ≤ outClampSpan (AlgConfig.ofDeployment dep) n r := by
  unfold outClampSpan
  have hl := dep.speakerLead_pos r
  have hb := outBlockDur_pos dep r
  change 0 ≤ dep.speakerLead r + (n : ℝ) * (AlgConfig.ofDeployment dep).outBlockDur r
  positivity

private theorem outAt_zero_abs_lintegral_lt_top (dep : Deployment H R) (r : Fin R) :
    ∫⁻ p : UnifiedSpace H R,
      ENNReal.ofReal |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0|
      ∂unifiedMeasure < ⊤ := by
  have hpt : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0|
        ≤ ENNReal.ofReal (1 + (p.2 (.devStartG (dep.device r))) ^ 6) := fun p => by
    rw [outAt_zero_eq dep p r, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    refine ENNReal.ofReal_le_ofReal ?_
    set z := p.2 (.devStartG (dep.device r))
    have hz6 : |z| ≤ 1 + z ^ 6 := by
      by_cases h1 : |z| ≤ 1
      · have : 0 ≤ z ^ 6 := by positivity
        linarith
      · push Not at h1
        have hp : |z| ^ 1 ≤ |z| ^ 6 := pow_le_pow_right₀ h1.le (by omega)
        rw [pow_one, show |z| ^ 6 = z ^ 6 by
          rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]] at hp
        linarith
    linarith [abs_nonneg z]
  have hmp : MeasurePreserving (fun p : UnifiedSpace H R => p.2 (.devStartG (dep.device r)))
      unifiedMeasure (gaussianReal 0 1) := by
    have h1 : MeasurePreserving (fun ω : DynSpace H R => ω (.devStartG (dep.device r)))
        (Measure.infinitePi (dynCoordLaw (H := H) (R := R))) (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) (.devStartG (dep.device r))
    exact h1.comp MeasureTheory.measurePreserving_snd
  have h6_eq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((p.2 (.devStartG (dep.device r))) ^ 6) ∂unifiedMeasure
      = ENNReal.ofReal 15 := by
    have h1 := hmp.lintegral_comp (f := fun z : ℝ => ENNReal.ofReal (z ^ 6)) (by fun_prop)
    exact h1.trans lintegral_pow6_gaussianReal_eq
  have hle : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0| ∂unifiedMeasure
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal 15 := by
    refine (lintegral_mono hpt).trans ?_
    have hrew : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal (1 + (p.2 (.devStartG (dep.device r))) ^ 6)
          = ENNReal.ofReal 1 + ENNReal.ofReal ((p.2 (.devStartG (dep.device r))) ^ 6) := fun p =>
      ENNReal.ofReal_add (by norm_num) (by positivity)
    simp_rw [hrew]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, h6_eq]
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

end OutAtHelpers

/-! ## Section 2: Playback Device Error Envelope & Pointwise Domination -/

section PlaybackDevEnvelope

/-- Universal deterministic cap on `|outOriginExact + k / rate - r_h(out k)|` for every non-xrun
played sample `k ∈ block b` (`asked b < out k`) — holds unconditionally even for `b < 2 * h` and
on outlier / persistent-bias events! -/
def outBadCap (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  2 * (outClampSpan cfg (2 * h + 1) r + knobs.devClampTol)
    + (Real.exp (2 * maxClockLogRate) - 1) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r

/-- Deterministic upper bound on `backlog (hostPaused (dep.host r)) (speakerPrePause r b')` for
any `b' ∈ [b - 2*h, b]` whenever `asked b < out k` (`k ∈ block b`). -/
def outPBiasBacklogCap (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  Real.exp maxClockLogRate * (((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r + dep.speakerLead r)

/-- Playback block-to-frame coverage factor (`≈ 1.009` at default knobs): converts frame-weighted
`accruedFrames` of `max (at (k0 / L)) (at ((k0 + 1) / L))` to a sum over playback blocks with
zero factor-of-2 boundary blowup. -/
def outBlockCovFactor (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  Real.exp maxClockLogRate
    * (1 + knobs.speedBound + (3 + knobs.speedBound) / (cfg.outBlock r : ℝ))

/-- Window maximum of squared GP timestamp error over playback blocks `[b - 2*h, b]`. -/
def outGpWinMaxSq (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let I := Finset.Icc (b - 2 * h) b
  I.sup' (Finset.nonempty_Icc.mpr (by omega)) fun b' =>
    (devGpErrAt dep (some (dep.device r))
      (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) p) ^ 2

/-- Regime-sum envelope of squared pause-coupled bias scale over playback blocks `[b - 2*h, b]`. -/
def outPBiasWinSq (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let tLo := PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
    ((b - 2 * h) * cfg.outBlock r)
  let tHi := PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b * cfg.outBlock r)
  let mLo := PathSample.hostRegime (extractHyper p.1) (dep.host r) tLo
  let mHi := PathSample.hostRegime (extractHyper p.1) (dep.host r) tHi
  (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs (dep.host r)))
    * ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
        Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam (some (dep.device r)) 6 (mLo + (k : ℤ))))

/-- Clean-event playback timestamp error envelope at speaker `r`, block `b` (step-independent). -/
def outCleanEnv (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  devQErrEnv p (some (dep.device r))
    + Real.sqrt (outGpWinMaxSq dep knobs r b p)
    + outPBiasBacklogCap dep knobs r * Real.sqrt (outPBiasWinSq dep knobs r b p)
    + Real.exp (2 * maxClockLogRate)
        * (hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r)))
        * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r

/-- Bad playback-outlier event at speaker `r`, block `b`: at least `h + 1` outliers in
`[b - 2*h, b]`. -/
def outBadOut (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  h + 1 ≤ (@Finset.filter ℕ (fun b' =>
    devOutEvent dep (some (dep.device r)) b'
      (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) p)
    (Classical.decPred _) (Finset.Icc (b - 2 * h) b)).card

/-- Bad playback persistent-bias event at speaker `r`, block `b`: some block in `[b - 2*h, b]`
lies inside an active `devBiasEp` episode. -/
def outBadBias (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  ∃ b' ∈ Finset.Icc (b - 2 * h) b,
    0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)))
      (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r))

/-- Step-independent, plays-independent playback device error bound at speaker `r`, block `b`. -/
def outDevErrAt (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : ℝ :=
  let h := knobs.devWinHalf
  @ite ℝ (b < 2 * h ∨ outBadOut dep knobs r p b ∨ outBadBias dep knobs r p b)
    (Classical.propDecidable _) (outBadCap dep knobs r) (min (outBadCap dep knobs r)
      (outCleanEnv dep knobs r p b))

/-- Frame-indexed playback device error bound for `unifiedTightSolution` at speaker `r`, frame `n`:
`max` of `outDevErrAt` over the two endpoints `{k0 / L, (k0 + 1) / L}` of the first covering
sample `k0 = Nat.find hcov` (zero when frame `n` is not covered). -/
noncomputable def speakerOutDevErrFrame [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (r : Fin R) (p : UnifiedSpace H R) (n : ℕ) : ℝ :=
  let σ := unifiedTightSolution dep lookahead c knobs
  let w := unifiedWorld dep p
  let L := (AlgConfig.ofDeployment dep).outBlock r
  @dite ℝ (∃ k, Covers (σ.plays w lookahead r) k n) (Classical.propDecidable _)
    (fun hcov =>
      let k0 := @Nat.find _ (Classical.decPred _) hcov
      max (outDevErrAt dep knobs r p (k0 / L)) (outDevErrAt dep knobs r p ((k0 + 1) / L)))
    (fun _ => 0)

/-- **100% parametric full-prior playback device `L²` bound `fpOutDevL2Sq dep knobs r`**
(`≈ (3.79 ms)²` at default knobs). Notice `min (h + 1) 18` is the proof-only analytic minimizer
of the world prior's fixed outlier exponent `-(9/2) * m + m^2 / 8` (zero algorithm constants). -/
def fpOutDevL2Sq (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let L_win : ℕ := 2 * h + 1
  let W_out : ℝ := Real.exp maxClockLogRate * ((2 * h : ℕ) : ℝ) * cfg.outBlockDur r
  let C_bad : ℝ := outBadCap dep knobs r
  let cleanRms : ℝ :=
    Real.sqrt fpDevQErrSq
    + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6) ^ (1 / 3 : ℝ))
    + outPBiasBacklogCap dep knobs r * Real.sqrt (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out))
    + Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
        * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
  let outProb : ℝ := fpDevOutCountTail (2 * h + 1) (h + 1) (min (h + 1) 18)
  let biasProb : ℝ := Real.exp (3 * maxClockLogRate)
    * (fpDevBiasLoad + 2 * (L_win : ℝ) * cfg.outBlockDur r * fpDevBiasRate)
  outBlockCovFactor dep knobs r
    * (Real.exp maxClockLogRate * (cleanRms ^ 2 + C_bad ^ 2 * outProb) + C_bad ^ 2 * biasProb)

theorem outBadCap_nonneg (dep : Deployment H R) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (r : Fin R) : 0 ≤ outBadCap dep knobs r := by
  unfold outBadCap
  have h1 := outClampSpan_nonneg dep (2 * knobs.devWinHalf + 1) r
  have h2 := hk.devClampTol_pos.le
  have h3 : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by
    have : (1 : ℝ) ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    linarith
  have h4 := (outBlockDur_pos dep r).le
  positivity

theorem outPBiasBacklogCap_nonneg (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) :
    0 ≤ outPBiasBacklogCap dep knobs r := by
  unfold outPBiasBacklogCap
  have h1 := (outBlockDur_pos dep r).le
  have h2 := (dep.speakerLead_pos r).le
  positivity

theorem outBlockCovFactor_nonneg (dep : Deployment H R) {knobs : TightKnobs ℝ}
    (hk : TightKnobsValid knobs) (r : Fin R) : 0 ≤ outBlockCovFactor dep knobs r := by
  unfold outBlockCovFactor
  have hu := hk.speedBound_nonneg
  positivity

theorem fpOutDevL2Sq_nonneg (dep : Deployment H R) {knobs : TightKnobs ℝ}
    (hk : TightKnobsValid knobs) (r : Fin R) : 0 ≤ fpOutDevL2Sq dep knobs r := by
  unfold fpOutDevL2Sq
  have hc := outBlockCovFactor_nonneg dep hk r
  have ho := fpDevOutCountTail_nonneg (2 * knobs.devWinHalf + 1) (knobs.devWinHalf + 1)
    (min (knobs.devWinHalf + 1) 18)
  have hbl := fpDevBiasLoad_nonneg
  have hbr := fpDevBiasRate_nonneg
  have hbd := (outBlockDur_pos dep r).le
  positivity

theorem outDevErrAt_le_outBadCap (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) :
    outDevErrAt dep knobs r p b ≤ outBadCap dep knobs r := by
  unfold outDevErrAt
  by_cases hbad : b < 2 * knobs.devWinHalf ∨ outBadOut dep knobs r p b ∨ outBadBias dep knobs r p b
  · rw [ite_eq_left hbad]
  · rw [ite_eq_right hbad]; exact min_le_left _ _

private theorem outCleanEnv_nonneg (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : 0 ≤ outCleanEnv dep knobs r p b := by
  unfold outCleanEnv
  have hq : 0 ≤ devQErrEnv p (some (dep.device r)) := by
    unfold devQErrEnv; positivity
  have hgp : 0 ≤ Real.sqrt (outGpWinMaxSq dep knobs r b p) := Real.sqrt_nonneg _
  have hpb := mul_nonneg (outPBiasBacklogCap_nonneg dep knobs r)
    (Real.sqrt_nonneg (outPBiasWinSq dep knobs r b p))
  have hce : 0 ≤ hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r)) :=
    add_nonneg (hostClockRateEnv_nonneg p (dep.host r))
      ((hostClockRateEnv_nonneg p (PathSample.devHost dep (some (dep.device r)))).trans
        (le_max_left _ _))
  have hbd := (outBlockDur_pos dep r).le
  have hsl : 0 ≤ Real.exp (2 * maxClockLogRate)
      * (hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r)))
      * ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * (AlgConfig.ofDeployment dep).outBlockDur r := by
    positivity
  linarith

theorem outDevErrAt_nonneg (dep : Deployment H R) {knobs : TightKnobs ℝ}
    (hk : TightKnobsValid knobs) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) :
    0 ≤ outDevErrAt dep knobs r p b := by
  unfold outDevErrAt
  by_cases hbad : b < 2 * knobs.devWinHalf ∨ outBadOut dep knobs r p b ∨ outBadBias dep knobs r p b
  · rw [ite_eq_left hbad]; exact outBadCap_nonneg dep hk r
  · rw [ite_eq_right hbad]; exact le_min (outBadCap_nonneg dep hk r) (outCleanEnv_nonneg dep knobs r p b)

/-- Deterministic universal cap on `|outOriginExact + k / rate - r_h(out k)|`: holds for ALL
non-xrun played samples (`k ∈ block b`, `asked b < out k`), even when `b < 2 * h` or bad events
occur. -/
private theorem abs_outOrigin_sub_out_le_outBadCap [DecidableEq H] (dep : Deployment H R)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (r : Fin R)
    {b k : ℕ} (hk_blk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hlt_out : ((unifiedWorld dep p).speaker r).asked b < ((unifiedWorld dep p).speaker r).out k) :
    let w := unifiedWorld dep p
    let rh := (w.clock (dep.host r)).read
    |outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)|
      ≤ outBadCap dep knobs r := by
  intro w rh
  set cfg := AlgConfig.ofDeployment dep
  set h := knobs.devWinHalf
  set L := cfg.outBlock r
  have hob_eq : L = dep.devBlockSize (some (dep.device r)) := outBlock_eq dep r
  have hL_pos : 0 < L := hob_eq ▸ dep.devBlockSize_pos (some (dep.device r))
  set t0 : ℕ → Time := fun j => (w.speaker r).out (j * L)
  set len := min (b + 1) (2 * h + 1)
  set start := b + 1 - len
  set idxList := List.range' start len
  set xs := idxList.map (outDevResid dep p knobs r)
  have hlen_pos : 0 < len := by omega
  have hxs_ne : xs ≠ [] := List.ne_nil_of_length_pos (by simp [xs, idxList]; omega)
  set center := rh (t0 b) - (b : ℝ) * cfg.outBlockDur r
  have hcnt := medianK_count_abs_ge hxs_ne center
  have hpos_filt : 0 < (xs.filter fun x => decide (|medianK xs - center| ≤ |x - center|)).length := by
    have : 0 < (xs.length + 1) / 2 := by
      have : 0 < xs.length := List.length_pos_of_ne_nil hxs_ne; omega
    omega
  obtain ⟨x_mem, hx_filt⟩ := List.exists_mem_of_length_pos hpos_filt
  rw [List.mem_filter] at hx_filt
  obtain ⟨hx_in, hx_le⟩ := hx_filt
  have hmed_le : |outOriginExact dep p knobs r b - center| ≤ |x_mem - center| :=
    of_decide_eq_true hx_le
  rw [List.mem_map] at hx_in
  obtain ⟨b', hb'_mem, rfl⟩ := hx_in
  rw [List.mem_range'_1] at hb'_mem
  have hb'_le : b' ≤ b := by omega
  have hb'_gap : b + 1 - b' ≤ 2 * h + 1 := by omega
  have hbb'_le : b - b' ≤ 2 * h := by omega
  -- Bound `|safeOutReport - rh (t0 b')| ≤ 2 * (outClampSpan + devClampTol)`
  have hsafe := out_t0_mem_safeOutReport_Icc dep p hk r hk_blk hlt_out hb'_le hb'_gap
  have htol_nn : 0 ≤ outClampSpan cfg (2 * h + 1) r + knobs.devClampTol :=
    add_nonneg (outClampSpan_nonneg dep (2 * h + 1) r) hk.devClampTol_pos.le
  set now' := rh ((w.speaker r).asked b')
  set sp := outClampSpan cfg (2 * h + 1) r
  set hiLead := ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * cfg.speakerLead r
  have hrep_bd : |safeOutReport cfg knobs r now' ((w.speaker r).reported b') - rh (t0 b')|
      ≤ 2 * (sp + knobs.devClampTol) := by
    unfold safeOutReport safeDevReport
    change |max (now' + (hiLead - sp) - (sp + knobs.devClampTol))
        (min (now' + (hiLead - sp) + (sp + knobs.devClampTol)) ((w.speaker r).reported b'))
        - rh (t0 b')| ≤ _
    have hlo : now' + (hiLead - sp) - (sp + knobs.devClampTol)
        ≤ max (now' + (hiLead - sp) - (sp + knobs.devClampTol))
            (min (now' + (hiLead - sp) + (sp + knobs.devClampTol)) ((w.speaker r).reported b')) :=
      le_max_left _ _
    have hhi : max (now' + (hiLead - sp) - (sp + knobs.devClampTol))
            (min (now' + (hiLead - sp) + (sp + knobs.devClampTol)) ((w.speaker r).reported b'))
        ≤ now' + (hiLead - sp) + (sp + knobs.devClampTol) :=
      max_le (by linarith) (min_le_left _ _)
    rw [abs_le]; constructor <;> linarith [hsafe.1, hsafe.2]
  -- Combine with within-window + intra-block deterministic clock slip
  have hkb_mem : b * L ≤ k ∧ k < (b + 1) * L := by
    unfold PlaybackDevice.block at hk_blk
    simp only [List.mem_range'_1] at hk_blk
    change b * dep.devBlockSize (some (dep.device r)) ≤ k
      ∧ k < b * dep.devBlockSize (some (dep.device r))
        + ((b + 1) * dep.devBlockSize (some (dep.device r))
          - b * dep.devBlockSize (some (dep.device r))) at hk_blk
    rw [← hob_eq] at hk_blk
    have : b * L ≤ (b + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ b)
    omega
  have hslip1 := out_clockSlip_abs_le_det dep p r (b * L) (b' * L)
  have hslip2 := out_clockSlip_abs_le_det dep p r (b * L) k
  have hcast1 : (((b' * L : ℕ) : ℝ) - ((b * L : ℕ) : ℝ)) / dep.rate
      = ((b' : ℝ) - (b : ℝ)) * cfg.outBlockDur r := by
    unfold AlgConfig.outBlockDur; push_cast
    change ((b' : ℝ) * (L : ℝ) - (b : ℝ) * (L : ℝ)) / dep.rate
      = ((b' : ℝ) - (b : ℝ)) * ((L : ℝ) / dep.rate)
    ring
  have habs1 : |((b' * L : ℕ) : ℝ) - ((b * L : ℕ) : ℝ)| / dep.rate
      ≤ ((2 * h : ℕ) : ℝ) * cfg.outBlockDur r := by
    have hsub : |((b' * L : ℕ) : ℝ) - ((b * L : ℕ) : ℝ)| = ((b - b' : ℕ) : ℝ) * (L : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.mul_le_mul_right L hb'_le))),
        ← Nat.cast_sub (Nat.mul_le_mul_right L hb'_le), ← Nat.sub_mul, Nat.cast_mul]
    rw [hsub, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbb'_le) (outBlockDur_pos dep r).le
  have habs2 : |((k : ℝ) - ((b * L : ℕ) : ℝ))| / dep.rate ≤ cfg.outBlockDur r := by
    have hsub : |((k : ℝ) - ((b * L : ℕ) : ℝ))| = ((k - b * L : ℕ) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkb_mem.1)), ← Nat.cast_sub hkb_mem.1]
    rw [hsub]
    have hle : k - b * L ≤ L := by rw [add_mul, one_mul] at hkb_mem; omega
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) dep.rate_pos.le
  have hde_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by
    have : (1 : ℝ) ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    linarith
  have hs1 : |(rh (t0 b') - rh (t0 b)) - (((b' : ℝ) - (b : ℝ)) * cfg.outBlockDur r)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * (((2 * h : ℕ) : ℝ) * cfg.outBlockDur r) := by
    rw [hcast1] at hslip1
    exact hslip1.trans (mul_le_mul_of_nonneg_left habs1 hde_nn)
  have hs2 : |(rh ((w.speaker r).out k) - rh (t0 b)) - (((k : ℝ) - ((b * L : ℕ) : ℝ)) / dep.rate)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * cfg.outBlockDur r :=
    hslip2.trans (mul_le_mul_of_nonneg_left habs2 hde_nn)
  have hresid_tri : |outDevResid dep p knobs r b' - center|
      ≤ |safeOutReport cfg knobs r now' ((w.speaker r).reported b') - rh (t0 b')|
        + |(rh (t0 b') - rh (t0 b)) - (((b' : ℝ) - (b : ℝ)) * cfg.outBlockDur r)| := by
    have hrew : outDevResid dep p knobs r b' - center
        = (safeOutReport cfg knobs r now' ((w.speaker r).reported b') - rh (t0 b'))
          + ((rh (t0 b') - rh (t0 b)) - (((b' : ℝ) - (b : ℝ)) * cfg.outBlockDur r)) := by
      unfold outDevResid; dsimp only [center, now', rh, t0]; ring
    rw [hrew]; exact abs_add_le _ _
  have hmain_tri : |outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)|
      ≤ |outOriginExact dep p knobs r b - center|
        + |(rh ((w.speaker r).out k) - rh (t0 b)) - (((k : ℝ) - ((b * L : ℕ) : ℝ)) / dep.rate)| := by
    have hrew : outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)
        = (outOriginExact dep p knobs r b - center)
          - ((rh ((w.speaker r).out k) - rh (t0 b)) - (((k : ℝ) - ((b * L : ℕ) : ℝ)) / dep.rate)) := by
      dsimp only [center]; unfold AlgConfig.outBlockDur; push_cast
      change outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)
        = (outOriginExact dep p knobs r b - (rh (t0 b) - (b : ℝ) * ((L : ℝ) / dep.rate)))
          - ((rh ((w.speaker r).out k) - rh (t0 b)) - ((k : ℝ) - (b : ℝ) * (L : ℝ)) / dep.rate)
      ring
    rw [hrew]; exact abs_sub _ _
  have hcast_h : ((2 * h + 1 : ℕ) : ℝ) = ((2 * h : ℕ) : ℝ) + 1 := by push_cast; ring
  unfold outBadCap; dsimp only
  change |outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)|
    ≤ 2 * (sp + knobs.devClampTol)
      + (Real.exp (2 * maxClockLogRate) - 1) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
  rw [hcast_h]; nlinarith

/-- **Deterministic domination of playback device timestamp error by `outDevErrAt`:**
for every non-xrun played sample `k ∈ block b` (`asked b < out k`),
`|outOriginExact dep p knobs r b + k / rate - r_h(out k)| ≤ outDevErrAt dep knobs r p b`. -/
theorem abs_outOrigin_sub_out_le_outDevErrAt [DecidableEq H] (dep : Deployment H R)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (r : Fin R)
    {b k : ℕ} (hk_blk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hlt_out : ((unifiedWorld dep p).speaker r).asked b < ((unifiedWorld dep p).speaker r).out k) :
    let w := unifiedWorld dep p
    let rh := (w.clock (dep.host r)).read
    |outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)|
      ≤ outDevErrAt dep knobs r p b := by
  intro w rh
  have hcap := abs_outOrigin_sub_out_le_outBadCap dep hk p r hk_blk hlt_out
  set cfg := AlgConfig.ofDeployment dep
  set h := knobs.devWinHalf
  set L := cfg.outBlock r
  have hob_eq : L = dep.devBlockSize (some (dep.device r)) := outBlock_eq dep r
  have hL_pos : 0 < L := hob_eq ▸ dep.devBlockSize_pos (some (dep.device r))
  set t0 : ℕ → Time := fun j => (w.speaker r).out (j * L)
  unfold outDevErrAt; dsimp only
  by_cases hbad : b < 2 * h ∨ outBadOut dep knobs r p b ∨ outBadBias dep knobs r p b
  · rw [ite_eq_left hbad]; exact hcap
  · rw [ite_eq_right hbad]
    refine le_min hcap ?_
    push Not at hbad
    obtain ⟨hb_ge, hnoOut, hnoBias⟩ := hbad
    have hlen_eq : min (b + 1) (2 * h + 1) = 2 * h + 1 := min_eq_right (by omega)
    have hstart_eq : b + 1 - (2 * h + 1) = b - 2 * h := by omega
    set center := rh (t0 b) - (b : ℝ) * cfg.outBlockDur r
    set idxList := List.range' (b - 2 * h) (2 * h + 1)
    set xs := idxList.map (outDevResid dep p knobs r)
    have hxs_ne : xs ≠ [] := List.ne_nil_of_length_pos (by simp [xs, idxList])
    have horig_eq : outOriginExact dep p knobs r b = medianK xs := by
      unfold outOriginExact; dsimp only; rw [hlen_eq, hstart_eq]
    have hcnt := medianK_count_abs_ge hxs_ne center
    have hlen_xs : (xs.length + 1) / 2 = h + 1 := by simp [xs, idxList]; omega
    rw [hlen_xs, ← horig_eq] at hcnt
    have hfilt_eq : (xs.filter fun x => decide (|outOriginExact dep p knobs r b - center| ≤ |x - center|)).length
        = (idxList.filter fun b' => decide (|outOriginExact dep p knobs r b - center|
            ≤ |outDevResid dep p knobs r b' - center|)).length := by
      simp [xs, List.filter_map]; rfl
    rw [hfilt_eq] at hcnt
    have hnd_idx : idxList.Nodup := List.nodup_range'
    have hout_lt : (@Finset.filter ℕ (fun b' => devOutEvent dep (some (dep.device r)) b' (t0 b') p)
        (Classical.decPred _) (Finset.Icc (b - 2 * h) b)).card < h + 1 :=
      lt_of_not_ge hnoOut
    set S_ge := (Finset.Icc (b - 2 * h) b).filter fun b' =>
      |outOriginExact dep p knobs r b - center| ≤ |outDevResid dep p knobs r b' - center|
    set S_out := @Finset.filter ℕ (fun b' => devOutEvent dep (some (dep.device r)) b' (t0 b') p)
      (Classical.decPred _) (Finset.Icc (b - 2 * h) b)
    have hSge_card : h + 1 ≤ S_ge.card := by
      have hfilt_nd : (idxList.filter fun b' => decide (|outOriginExact dep p knobs r b - center|
          ≤ |outDevResid dep p knobs r b' - center|)).Nodup := hnd_idx.filter _
      have hfeq : (idxList.filter fun b' => decide (|outOriginExact dep p knobs r b - center|
          ≤ |outDevResid dep p knobs r b' - center|)).toFinset = S_ge := by
        ext b'
        simp only [S_ge, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
          Finset.mem_Icc, idxList, List.mem_range'_1]
        exact and_congr (by omega) Iff.rfl
      rw [← hfeq, List.toFinset_card_of_nodup hfilt_nd]
      exact hcnt
    have hdiff_ne : (S_ge \ S_out).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have := Finset.card_le_card hempty
      omega
    obtain ⟨b', hb'_mem⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hb'_mem
    obtain ⟨hb'_ge, hb'_notOut⟩ := hb'_mem
    obtain ⟨hb'_Icc, hmed_le⟩ := Finset.mem_filter.mp hb'_ge
    have hb'_lo : b - 2 * h ≤ b' := (Finset.mem_Icc.mp hb'_Icc).1
    have hb'_le : b' ≤ b := (Finset.mem_Icc.mp hb'_Icc).2
    have hb'_gap : b + 1 - b' ≤ 2 * h + 1 := by omega
    have hb'_not_out : ¬ devOutEvent dep (some (dep.device r)) b' (t0 b') p := fun ho =>
      hb'_notOut ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hb'_Icc, ho⟩)
    have hbias0 : backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep
        (some (dep.device r))) (t0 b') = 0 :=
      le_antisymm (not_lt.mp fun hlt => hnoBias ⟨b', hb'_Icc, hlt⟩) (backlog_nonneg _ _)
    -- Bound clean `|reported b' - rh (t0 b')|`
    have hsafe := out_t0_mem_safeOutReport_Icc dep p hk r hk_blk hlt_out hb'_le hb'_gap
    have hrep_le : |safeOutReport cfg knobs r (rh ((w.speaker r).asked b')) ((w.speaker r).reported b')
        - rh (t0 b')| ≤ |(w.speaker r).reported b' - rh (t0 b')| := by
      unfold safeOutReport; dsimp only
      exact abs_safeDevReport_sub_le_of_mem hsafe.1 hsafe.2
    have hkb_mem : b * L ≤ k ∧ k < (b + 1) * L := by
      unfold PlaybackDevice.block at hk_blk
      simp only [List.mem_range'_1] at hk_blk
      change b * dep.devBlockSize (some (dep.device r)) ≤ k
        ∧ k < b * dep.devBlockSize (some (dep.device r))
          + ((b + 1) * dep.devBlockSize (some (dep.device r))
            - b * dep.devBlockSize (some (dep.device r))) at hk_blk
      rw [← hob_eq] at hk_blk
      have : b * L ≤ (b + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ b)
      omega
    have hbl_le : backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r))
          (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b')
        ≤ outPBiasBacklogCap dep knobs r := by
      set q := PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b'
      have hask_eq : (w.speaker r).asked b'
          = q + backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r)) q := rfl
      have hreq_le_q : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b' ≤ q := by
        unfold q PathSample.speakerPrePause
        exact (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg _ _ dep (some (dep.device r)) b' _)).trans
          (le_fifoMax (fun j =>
            let req := PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j
            req + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep
              (some (dep.device r)) j req) b')
      have hask_le : (w.speaker r).asked b' ≤ (w.speaker r).asked b :=
        (w.speaker r).asked_mono hb'_le
      have hk_lt_next : (w.speaker r).out k < (w.speaker r).out ((b + 1) * L) :=
        (w.speaker r).out_strictMono hkb_mem.2
      -- Bound `out ((b + 1) * L) - requestAt r b' ≤ outPBiasBacklogCap`
      set g := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
      have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep (some (dep.device r))
      have hbd_g := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2)
        dep (some (dep.device r))
      have hsurj : Function.Surjective (clockAdvance g) :=
        clockAdvance_surjective hcont
          (clockAdvance_tendsto_atTop_of_bdd hcont hbd_g)
          (clockAdvance_tendsto_atBot_of_bdd hcont hbd_g)
      have hreq_le_out : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
          ≤ (w.speaker r).out ((b + 1) * L) := by
        linarith [backlog_nonneg (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r)) q]
      have hsub := Unisono.Spec.StreamingWorld.clockAdvance_sub_bounds hcont hbd_g hreq_le_out
      have hadv_eq : clockAdvance g ((w.speaker r).out ((b + 1) * L))
            - clockAdvance g (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b')
          = ((((b + 1) * L : ℕ) : ℝ) - ((b' * L : ℕ) : ℝ)) / dep.rate + dep.speakerLead r := by
        change clockAdvance g (PathSample.devTimeOf _ _ dep (some (dep.device r)) _
              ((((b + 1) * L : ℕ) : ℝ) / dep.rate))
            - clockAdvance g (PathSample.devTimeOf _ _ dep (some (dep.device r)) _
              (((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r)) = _
        rw [← hob_eq]; unfold PathSample.devTimeOf
        rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]; ring
      rw [hadv_eq] at hsub
      have hprod : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      have hout_req : (w.speaker r).out ((b + 1) * L)
            - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
          ≤ Real.exp maxClockLogRate
              * (((((b + 1) * L : ℕ) : ℝ) - ((b' * L : ℕ) : ℝ)) / dep.rate + dep.speakerLead r) := by
        have h1 := mul_le_mul_of_nonneg_left hsub.1 (Real.exp_pos maxClockLogRate).le
        rwa [← mul_assoc, hprod, one_mul] at h1
      have hspan : ((((b + 1) * L : ℕ) : ℝ) - ((b' * L : ℕ) : ℝ)) / dep.rate
          ≤ ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r := by
        have hle_b : b' * L ≤ (b + 1) * L := Nat.mul_le_mul_right L (by omega)
        have hnat : (b + 1) * L - b' * L ≤ (2 * h + 1) * L := by
          rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right L (by omega)
        have hcast : (((b + 1) * L : ℕ) : ℝ) - ((b' * L : ℕ) : ℝ) ≤ (((2 * h + 1) * L : ℕ) : ℝ) := by
          rw [← Nat.cast_sub hle_b]; exact Nat.cast_le.mpr hnat
        refine (div_le_div_of_nonneg_right hcast dep.rate_pos.le).trans_eq ?_
        unfold AlgConfig.outBlockDur; push_cast
        change ((2 * (h : ℝ) + 1) * (L : ℝ)) / dep.rate
          = (2 * (h : ℝ) + 1) * ((L : ℝ) / dep.rate)
        ring
      have htot : (w.speaker r).out ((b + 1) * L)
            - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
          ≤ outPBiasBacklogCap dep knobs r := by
        unfold outPBiasBacklogCap
        exact hout_req.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
      linarith
    have hrep_clean : |(w.speaker r).reported b' - rh (t0 b')|
        ≤ devQErrEnv p (some (dep.device r))
          + Real.sqrt (outGpWinMaxSq dep knobs r b p)
          + outPBiasBacklogCap dep knobs r * Real.sqrt (outPBiasWinSq dep knobs r b p) := by
      have ht0_eq : PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
          (b' * dep.devBlockSize (some (dep.device r))) = t0 b' := by
        dsimp only [t0]; rw [hob_eq]; rfl
      have hdiff_eq : (w.speaker r).reported b' - rh (t0 b')
          = PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep
              (some (dep.device r)) b' (t0 b')
              (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b') := by
        change (rh (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * dep.devBlockSize (some (dep.device r))))
            + PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep
                (some (dep.device r)) b'
                (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                  (b' * dep.devBlockSize (some (dep.device r))))
                (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b'))
            - rh (t0 b') = _
        rw [ht0_eq]; ring
      rw [hdiff_eq]
      unfold PathSample.devTotalReportErr; dsimp only
      have hout0 : (if (extractDyn p.2) (.devOutU (some (dep.device r)) b')
            < (1 / 2 : ℝ) * sigmoid ((-5 + 2 / 5 * PathSample.xiOs (extractHyper p.1)
                (PathSample.devHost dep (some (dep.device r)))
                + 3 / 10 * (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 4
                    (PathSample.hostRegime (extractHyper p.1)
                      (PathSample.devHost dep (some (dep.device r))) (t0 b'))))
                + 1 / 2 * Real.tanh (PathSample.devGP (extractHyper p.1) (some (dep.device r)) 2 (t0 b')))
          then PathSample.logNorm (Real.log 1) (3 / 5)
              ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 5
                (PathSample.hostRegime (extractHyper p.1)
                  (PathSample.devHost dep (some (dep.device r))) (t0 b'))))
              * (extractDyn p.2) (.devOutJumpG (some (dep.device r)) b')
          else 0) = 0 := ite_eq_right hb'_not_out
      have hdb0 : PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep
          (some (dep.device r)) (t0 b') = 0 := by
        unfold PathSample.devBiasStep; dsimp only
        exact ite_eq_right (by linarith [hbias0])
      rw [hout0, hdb0, add_zero, add_zero]
      have hq_le := abs_devQErr_le_env p (some (dep.device r)) (t0 b')
      have hgp_le : |devGpErrAt dep (some (dep.device r)) (t0 b') p|
          ≤ Real.sqrt (outGpWinMaxSq dep knobs r b p) := by
        have hsq : (devGpErrAt dep (some (dep.device r)) (t0 b') p) ^ 2
            ≤ outGpWinMaxSq dep knobs r b p :=
          Finset.le_sup' (f := fun j => (devGpErrAt dep (some (dep.device r)) (t0 j) p) ^ 2) hb'_Icc
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      set m := PathSample.hostRegime (extractHyper p.1) (dep.host r) (t0 b')
      have hpB_le : |PathSample.logNorm (Real.log (1 / 200)
              + 3 / 5 * PathSample.xiOs (extractHyper p.1) (dep.host r))
            (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 m))
            * Real.tanh ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7 m))|
          ≤ Real.sqrt (outPBiasWinSq dep knobs r b p) := by
        rw [abs_mul, abs_of_pos (PathSample.logNorm_pos _ _ _)]
        have hth : |Real.tanh ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7 m))| ≤ 1 :=
          (Real.abs_tanh_lt_one _).le
        have hln_le : PathSample.logNorm (Real.log (1 / 200)
                + 3 / 5 * PathSample.xiOs (extractHyper p.1) (dep.host r))
              (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 m))
            ≤ Real.sqrt (outPBiasWinSq dep knobs r b p) := by
          rw [← Real.sqrt_sq (PathSample.logNorm_pos _ _ _).le]
          refine Real.sqrt_le_sqrt ?_
          unfold outPBiasWinSq PathSample.logNorm
          change (Real.exp (Real.log (1 / 200) + 3 / 5 * p.1 (.xiHostOs (dep.host r))
                + 2 / 5 * p.1 (.devRegimeParam (some (dep.device r)) 6 m))) ^ 2 ≤ _
          have hsq_eq : (Real.exp (Real.log (1 / 200) + 3 / 5 * p.1 (.xiHostOs (dep.host r))
                + 2 / 5 * p.1 (.devRegimeParam (some (dep.device r)) 6 m))) ^ 2
              = (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs (dep.host r)))
                * Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam (some (dep.device r)) 6 m)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_pow, mul_pow,
              ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
            congr 1
            · congr 1; congr 1; push_cast; ring
            · congr 1; push_cast; ring
          rw [hsq_eq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          set tLo := t0 (b - 2 * h)
          set tHi := t0 b
          set mLo := PathSample.hostRegime (extractHyper p.1) (dep.host r) tLo
          set mHi := PathSample.hostRegime (extractHyper p.1) (dep.host r) tHi
          have hle1 : tLo ≤ t0 b' :=
            (w.speaker r).out_strictMono.monotone (Nat.mul_le_mul_right _ hb'_lo)
          have hle2 : t0 b' ≤ tHi :=
            (w.speaker r).out_strictMono.monotone (Nat.mul_le_mul_right _ hb'_le)
          have hmLo : mLo ≤ m := by
            unfold mLo m PathSample.hostRegime regimeIdx
            exact Int.floor_mono (pausedPath_monotone _
              (mul_le_mul_of_nonneg_left hle1 (PathSample.logNorm_pos _ _ _).le))
          have hmHi : m ≤ mHi := by
            unfold m mHi PathSample.hostRegime regimeIdx
            exact Int.floor_mono (pausedPath_monotone _
              (mul_le_mul_of_nonneg_left hle2 (PathSample.logNorm_pos _ _ _).le))
          have hk_lt : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by
            rw [Finset.mem_range]; omega
          have hm_eq : m = mLo + ((m - mLo).toNat : ℤ) := by omega
          rw [hm_eq]
          change Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam (some (dep.device r)) 6
              (mLo + ((m - mLo).toNat : ℤ))))
            ≤ ∑ j ∈ Finset.range ((mHi - mLo).toNat + 1),
                Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam (some (dep.device r)) 6
                  (mLo + (j : ℤ))))
          exact Finset.single_le_sum
            (f := fun j : ℕ => Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam (some (dep.device r)) 6
              (mLo + (j : ℤ)))))
            (fun _ _ => (Real.exp_pos _).le) hk_lt
        nlinarith [PathSample.logNorm_pos (Real.log (1 / 200)
          + 3 / 5 * PathSample.xiOs (extractHyper p.1) (dep.host r))
          (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 m))]
      have hpB_mul : |PathSample.logNorm (Real.log (1 / 200)
              + 3 / 5 * PathSample.xiOs (extractHyper p.1) (dep.host r))
            (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 m))
            * Real.tanh ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7 m))
            * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r))
                (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b')|
          ≤ outPBiasBacklogCap dep knobs r * Real.sqrt (outPBiasWinSq dep knobs r b p) := by
        rw [abs_mul, abs_of_nonneg (backlog_nonneg _ _)]
        calc _ ≤ Real.sqrt (outPBiasWinSq dep knobs r b p) * outPBiasBacklogCap dep knobs r :=
                mul_le_mul hpB_le hbl_le (backlog_nonneg _ _) (Real.sqrt_nonneg _)
          _ = _ := mul_comm _ _
      have htri3 : ∀ a1 b1 c1 : ℝ, |a1 + b1 + c1| ≤ |a1| + |b1| + |c1| := fun a1 b1 c1 =>
        (abs_add_le (a1 + b1) c1).trans (add_le_add (abs_add_le a1 b1) le_rfl)
      have hsum := htri3 (devGpErrAt dep (some (dep.device r)) (t0 b') p)
        (PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
            ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))
          * (Int.fract (t0 b' / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
              ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))
              + (extractDyn p.2) (.devQuantU (some (dep.device r)) 0)) - 1 / 2))
        (PathSample.logNorm (Real.log (1 / 200)
              + 3 / 5 * PathSample.xiOs (extractHyper p.1) (dep.host r))
            (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 m))
            * Real.tanh ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7 m))
            * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r))
                (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b'))
      have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
      have hgp_eq : PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
              ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 2
                (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                  (t0 b'))))
            * Real.exp (sigmoid (-1 / 2 + 1 / 2 * (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 3
                (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                  (t0 b'))))
              * Real.tanh (PathSample.devGP (extractHyper p.1) (some (dep.device r)) 1 (t0 b')))
            * (extractDyn p.2) (.devReportGP (some (dep.device r)))
                (t0 b' / PathSample.logNorm (Real.log 2) (3 / 5)
                  ((extractHyper p.1) (.devReportTimeG (some (dep.device r)))))
          = devGpErrAt dep (some (dep.device r)) (t0 b') p := rfl
      have hreg_eq : PathSample.hostRegime (extractHyper p.1)
            (PathSample.devHost dep (some (dep.device r))) (t0 b') = m := by
        dsimp only [m]; rw [hdh]
      have hpB_eq : PathSample.logNorm (Real.log (1 / 200)
              + 3 / 5 * PathSample.xiOs (extractHyper p.1) (PathSample.devHost dep (some (dep.device r))))
            (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6
              (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                (t0 b'))))
            * Real.tanh ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7
              (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                (t0 b'))))
            * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
                (PathSample.devHost dep (some (dep.device r))))
                (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b')
          = PathSample.logNorm (Real.log (1 / 200)
              + 3 / 5 * PathSample.xiOs (extractHyper p.1) (dep.host r))
            (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 m))
            * Real.tanh ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7 m))
            * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r))
                (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b') := by
        have h6 : (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6
              (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                (t0 b')))
            = (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 m) :=
          congrArg (fun z => (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 z)) hreg_eq
        have h7 : (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7
              (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                (t0 b')))
            = (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7 m) :=
          congrArg (fun z => (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7 z)) hreg_eq
        rw [h6, h7, hdh]
      rw [hgp_eq, hpB_eq]
      linarith
    -- Sharp clock-slip bounds (within-window `b' → b` + intra-block `b * L → k`)
    have hη_nn : 0 ≤ Real.exp (2 * maxClockLogRate)
        * (hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r))) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg (hostClockRateEnv_nonneg p (dep.host r))
        ((hostClockRateEnv_nonneg p (PathSample.devHost dep (some (dep.device r)))).trans
          (le_max_left _ _)))
    have hslip1 := out_clockSlip_abs_le_env dep p r (b * L) (b' * L)
    have hslip2 := out_clockSlip_abs_le_env dep p r (b * L) k
    have hcast1 : (((b' * L : ℕ) : ℝ) - ((b * L : ℕ) : ℝ)) / dep.rate
        = ((b' : ℝ) - (b : ℝ)) * cfg.outBlockDur r := by
      unfold AlgConfig.outBlockDur; push_cast
      change ((b' : ℝ) * (L : ℝ) - (b : ℝ) * (L : ℝ)) / dep.rate
        = ((b' : ℝ) - (b : ℝ)) * ((L : ℝ) / dep.rate)
      ring
    have habs1 : |((b' * L : ℕ) : ℝ) - ((b * L : ℕ) : ℝ)| / dep.rate
        ≤ ((2 * h : ℕ) : ℝ) * cfg.outBlockDur r := by
      have hsub : |((b' * L : ℕ) : ℝ) - ((b * L : ℕ) : ℝ)| = ((b - b' : ℕ) : ℝ) * (L : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.mul_le_mul_right L hb'_le))),
          ← Nat.cast_sub (Nat.mul_le_mul_right L hb'_le), ← Nat.sub_mul, Nat.cast_mul]
      rw [hsub, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : b - b' ≤ 2 * h))
        (outBlockDur_pos dep r).le
    have habs2 : |((k : ℝ) - ((b * L : ℕ) : ℝ))| / dep.rate ≤ cfg.outBlockDur r := by
      have hsub : |((k : ℝ) - ((b * L : ℕ) : ℝ))| = ((k - b * L : ℕ) : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkb_mem.1)), ← Nat.cast_sub hkb_mem.1]
      rw [hsub]
      have hle : k - b * L ≤ L := by rw [add_mul, one_mul] at hkb_mem; omega
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) dep.rate_pos.le
    rw [hcast1] at hslip1
    have hs1 := hslip1.trans (mul_le_mul_of_nonneg_left habs1 hη_nn)
    have hs2 := hslip2.trans (mul_le_mul_of_nonneg_left habs2 hη_nn)
    have hresid_tri : |outDevResid dep p knobs r b' - center|
        ≤ |safeOutReport cfg knobs r (rh ((w.speaker r).asked b')) ((w.speaker r).reported b') - rh (t0 b')|
          + |(rh (t0 b') - rh (t0 b)) - (((b' : ℝ) - (b : ℝ)) * cfg.outBlockDur r)| := by
      have hrew : outDevResid dep p knobs r b' - center
          = (safeOutReport cfg knobs r (rh ((w.speaker r).asked b')) ((w.speaker r).reported b') - rh (t0 b'))
            + ((rh (t0 b') - rh (t0 b)) - (((b' : ℝ) - (b : ℝ)) * cfg.outBlockDur r)) := by
        unfold outDevResid; dsimp only [center, rh, t0]; ring
      rw [hrew]; exact abs_add_le _ _
    have hmain_tri : |outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)|
        ≤ |outOriginExact dep p knobs r b - center|
          + |(rh ((w.speaker r).out k) - rh (t0 b)) - (((k : ℝ) - ((b * L : ℕ) : ℝ)) / dep.rate)| := by
      have hrew : outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)
          = (outOriginExact dep p knobs r b - center)
            - ((rh ((w.speaker r).out k) - rh (t0 b)) - (((k : ℝ) - ((b * L : ℕ) : ℝ)) / dep.rate)) := by
        dsimp only [center]; unfold AlgConfig.outBlockDur; push_cast
        change outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)
          = (outOriginExact dep p knobs r b - (rh (t0 b) - (b : ℝ) * ((L : ℝ) / dep.rate)))
            - ((rh ((w.speaker r).out k) - rh (t0 b)) - ((k : ℝ) - (b : ℝ) * (L : ℝ)) / dep.rate)
        ring
      rw [hrew]; exact abs_sub _ _
    have hcast_h : ((2 * h + 1 : ℕ) : ℝ) = ((2 * h : ℕ) : ℝ) + 1 := by push_cast; ring
    unfold outCleanEnv; dsimp only
    rw [hcast_h]; nlinarith

/-- Direct bridge from `unifiedTightSolution_playTime_sub_canonical_le` to `speakerOutDevErrFrame`:
for any covering index `k0` minimal for `n`, any `k ∈ {k0, k0 + 1}` with `k ∈ block b` and
`asked b < out k`, `|outOriginExact + k / rate - r_h(out k)| ≤ speakerOutDevErrFrame n`. -/
theorem abs_outOrigin_sub_out_le_speakerOutDevErrFrame [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (p : UnifiedSpace H R) (r : Fin R) {n k0 k b : ℕ}
    (hcov0 : Covers ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r)
      k0 n)
    (hmin0 : ∀ j < k0,
      ¬ Covers ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r) j n)
    (hk_pair : k = k0 ∨ k = k0 + 1)
    (hk_blk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hlt_out : ((unifiedWorld dep p).speaker r).asked b < ((unifiedWorld dep p).speaker r).out k) :
    let w := unifiedWorld dep p
    let rh := (w.clock (dep.host r)).read
    |outOriginExact dep p knobs r b + (k : ℝ) / dep.rate - rh ((w.speaker r).out k)|
      ≤ speakerOutDevErrFrame dep lookahead c knobs r p n := by
  intro w rh
  have h1 := abs_outOrigin_sub_out_le_outDevErrAt dep hk p r hk_blk hlt_out
  set L := (AlgConfig.ofDeployment dep).outBlock r
  have hob_eq : L = dep.devBlockSize (some (dep.device r)) := outBlock_eq dep r
  have hL_pos : 0 < L := hob_eq ▸ dep.devBlockSize_pos (some (dep.device r))
  have hb_eq : b = k / L := by
    unfold PlaybackDevice.block at hk_blk
    simp only [List.mem_range'_1] at hk_blk
    change b * dep.devBlockSize (some (dep.device r)) ≤ k
      ∧ k < b * dep.devBlockSize (some (dep.device r))
        + ((b + 1) * dep.devBlockSize (some (dep.device r))
          - b * dep.devBlockSize (some (dep.device r))) at hk_blk
    rw [← hob_eq] at hk_blk
    have hmul : b * L ≤ (b + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ b)
    have hlt : k < (b + 1) * L := by omega
    have hlo : b ≤ k / L := (Nat.le_div_iff_mul_le hL_pos).mpr hk_blk.1
    have hhi : k / L < b + 1 := (Nat.div_lt_iff_lt_mul hL_pos).mpr hlt
    omega
  have hex : ∃ j, Covers ((unifiedTightSolution dep lookahead c knobs).plays w lookahead r) j n :=
    ⟨k0, hcov0⟩
  have hfind : @Nat.find _ (Classical.decPred _) hex = k0 := by
    have hle1 : @Nat.find _ (Classical.decPred _) hex ≤ k0 :=
      @Nat.find_min' _ (Classical.decPred _) hex k0 hcov0
    have hge1 : k0 ≤ @Nat.find _ (Classical.decPred _) hex := by
      by_contra hlt
      exact hmin0 _ (Nat.lt_of_not_ge hlt) (@Nat.find_spec _ (Classical.decPred _) hex)
    omega
  unfold speakerOutDevErrFrame; dsimp only
  rw [dite_eq_left hex, hfind]
  refine h1.trans ?_
  rw [hb_eq]
  rcases hk_pair with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

end PlaybackDevEnvelope

/-! ## Section 3: Measurability, Per-Block `L²` Moment & Telescoping `devBiasEp` `longRun` -/

section PlaybackDevMoments

private theorem measurable_outDevRegimeParam [DecidableEq H] (dep : Deployment H R) (r : Fin R)
    (idx : Fin 8) (b' : ℕ) (off : ℤ) :
    Measurable fun p : UnifiedSpace H R =>
      p.1 (.devRegimeParam (some (dep.device r)) idx
        (PathSample.hostRegime (extractHyper p.1) (dep.host r)
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
            (b' * (AlgConfig.ofDeployment dep).outBlock r)) + off)) := by
  have hm_out : Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
        (b' * (AlgConfig.ofDeployment dep).outBlock r) :=
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  have hm_M := (fp_measurable_hostRegime (dep.host r) hm_out).add (measurable_const (a := off))
  have hm_prod : Measurable fun q : UnifiedSpace H R × ℤ =>
      q.1.1 (.devRegimeParam (some (dep.device r)) idx q.2) :=
    measurable_from_prod_countable_left (f := fun q : UnifiedSpace H R × ℤ =>
        q.1.1 (.devRegimeParam (some (dep.device r)) idx q.2)) fun k : ℤ =>
      (measurable_pi_apply (HyperCoord.devRegimeParam (some (dep.device r)) idx k : HyperCoord H R)).comp
        measurable_fst
  exact hm_prod.comp (measurable_id.prodMk hm_M)

private theorem measurable_outGpErrAt [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b' : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      devGpErrAt dep (some (dep.device r))
        (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
          (b' * (AlgConfig.ofDeployment dep).outBlock r)) p := by
  have hm_out : Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
        (b' * (AlgConfig.ofDeployment dep).outBlock r) :=
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  have hfun_eq : (fun p : UnifiedSpace H R =>
        devGpErrAt dep (some (dep.device r))
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
            (b' * (AlgConfig.ofDeployment dep).outBlock r)) p)
      = fun p =>
        Real.exp (Real.log (1 / 10000) + 2 / 5 * p.1 (.devRegimeParam (some (dep.device r)) 2
          (PathSample.hostRegime (extractHyper p.1) (dep.host r)
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * (AlgConfig.ofDeployment dep).outBlock r)))))
        * Real.exp (sigmoid (-1 / 2 + 1 / 2 * p.1 (.devRegimeParam (some (dep.device r)) 3
            (PathSample.hostRegime (extractHyper p.1) (dep.host r)
              (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                (b' * (AlgConfig.ofDeployment dep).outBlock r)))))
          * Real.tanh (stationaryPath 1 1 (p.1 (.devModGP (some (dep.device r)) 1))
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * (AlgConfig.ofDeployment dep).outBlock r)
              / Real.exp (Real.log 120 + 3 / 5 * p.1 (.devModTimeG (some (dep.device r)) 1)))))
        * stationaryPath 1 1 (p.2 (.devReportGP (some (dep.device r))))
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * (AlgConfig.ofDeployment dep).outBlock r)
              / Real.exp (Real.log 2 + 3 / 5 * p.1 (.devReportTimeG (some (dep.device r))))) := by
    funext p
    have hreg : PathSample.hostRegime (extractHyper p.1)
        (PathSample.devHost dep (some (dep.device r)))
        (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
          (b' * (AlgConfig.ofDeployment dep).outBlock r))
      = PathSample.hostRegime (extractHyper p.1) (dep.host r)
        (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
          (b' * (AlgConfig.ofDeployment dep).outBlock r)) :=
      congrArg (fun h => PathSample.hostRegime (extractHyper p.1) h _) hdh
    unfold devGpErrAt
    have h2 : (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 2
          (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * (AlgConfig.ofDeployment dep).outBlock r))))
        = p.1 (.devRegimeParam (some (dep.device r)) 2
          (PathSample.hostRegime (extractHyper p.1) (dep.host r)
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * (AlgConfig.ofDeployment dep).outBlock r)))) :=
      congrArg (fun z => p.1 (.devRegimeParam (some (dep.device r)) 2 z)) hreg
    have h3 : (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 3
          (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * (AlgConfig.ofDeployment dep).outBlock r))))
        = p.1 (.devRegimeParam (some (dep.device r)) 3
          (PathSample.hostRegime (extractHyper p.1) (dep.host r)
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * (AlgConfig.ofDeployment dep).outBlock r)))) :=
      congrArg (fun z => p.1 (.devRegimeParam (some (dep.device r)) 3 z)) hreg
    dsimp only; rw [h2, h3]; rfl
  rw [hfun_eq]
  have hm_reg : ∀ idx : Fin 8, Measurable fun p : UnifiedSpace H R =>
      p.1 (.devRegimeParam (some (dep.device r)) idx
        (PathSample.hostRegime (extractHyper p.1) (dep.host r)
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
            (b' * (AlgConfig.ofDeployment dep).outBlock r)))) := fun idx => by
    have heq : (fun p : UnifiedSpace H R =>
          p.1 (.devRegimeParam (some (dep.device r)) idx
            (PathSample.hostRegime (extractHyper p.1) (dep.host r)
              (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                (b' * (AlgConfig.ofDeployment dep).outBlock r)) + (0 : ℤ))))
        = fun p => p.1 (.devRegimeParam (some (dep.device r)) idx
            (PathSample.hostRegime (extractHyper p.1) (dep.host r)
              (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                (b' * (AlgConfig.ofDeployment dep).outBlock r)))) :=
      funext fun p => congrArg (fun z => p.1 (.devRegimeParam (some (dep.device r)) idx z)) (by omega)
    exact heq ▸ measurable_outDevRegimeParam dep r idx b' 0
  have hm_sig : Measurable sigmoid := by
    unfold sigmoid; exact (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv
  have hm_dgp : Measurable fun p : UnifiedSpace H R =>
      stationaryPath 1 1 (p.1 (.devModGP (some (dep.device r)) 1))
        (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
          (b' * (AlgConfig.ofDeployment dep).outBlock r)
          / Real.exp (Real.log 120 + 3 / 5 * p.1 (.devModTimeG (some (dep.device r)) 1))) :=
    (measurable_stationaryPath_uncurry 1 1).comp
      (((measurable_pi_apply (HyperCoord.devModGP (some (dep.device r)) 1 : HyperCoord H R)).comp
        measurable_fst).prodMk (hm_out.div (by fun_prop)))
  have hm_rgp : Measurable fun p : UnifiedSpace H R =>
      stationaryPath 1 1 (p.2 (.devReportGP (some (dep.device r))))
        (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
          (b' * (AlgConfig.ofDeployment dep).outBlock r)
          / Real.exp (Real.log 2 + 3 / 5 * p.1 (.devReportTimeG (some (dep.device r))))) :=
    (measurable_stationaryPath_uncurry 1 1).comp
      (((measurable_pi_apply (DynCoord.devReportGP (some (dep.device r)) : DynCoord H R)).comp
        measurable_snd).prodMk (hm_out.div (by fun_prop)))
  exact ((Real.measurable_exp.comp (measurable_const.add (measurable_const.mul (hm_reg 2)))).mul
    (Real.measurable_exp.comp ((hm_sig.comp (measurable_const.add (measurable_const.mul (hm_reg 3)))).mul
      (continuous_tanh.measurable.comp hm_dgp)))).mul hm_rgp

private theorem measurable_outGpWinMaxSq [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => outGpWinMaxSq dep knobs r b p := by
  let h := knobs.devWinHalf
  let I := Finset.Icc (b - 2 * h) b
  have hne : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let g : ℕ → UnifiedSpace H R → ℝ := fun b' p =>
    (devGpErrAt dep (some (dep.device r))
      (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
        (b' * (AlgConfig.ofDeployment dep).outBlock r)) p) ^ 2
  have hrew : (fun p : UnifiedSpace H R => outGpWinMaxSq dep knobs r b p) = I.sup' hne g :=
    funext fun p => (Finset.sup'_apply hne g p).symm
  rw [hrew]
  exact Finset.measurable_sup' hne fun b' _ => (measurable_outGpErrAt dep r b').pow_const 2

private theorem measurable_outPBiasWinSq [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => outPBiasWinSq dep knobs r b p := by
  set cfg := AlgConfig.ofDeployment dep
  set h := knobs.devWinHalf
  have hm_out : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  unfold outPBiasWinSq; dsimp only
  have hmLo := fp_measurable_hostRegime (dep.host r) (hm_out (b - 2 * h))
  have hmHi := fp_measurable_hostRegime (dep.host r) (hm_out b)
  have hm_cnt : Measurable fun p : UnifiedSpace H R =>
      (PathSample.hostRegime (extractHyper p.1) (dep.host r)
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b * cfg.outBlock r))
        - PathSample.hostRegime (extractHyper p.1) (dep.host r)
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
            ((b - 2 * h) * cfg.outBlock r))).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi.sub hmLo)).add measurable_const
  have hm_at : ∀ N : ℕ, Measurable fun p : UnifiedSpace H R =>
      ∑ k ∈ Finset.range N, Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam (some (dep.device r)) 6
        (PathSample.hostRegime (extractHyper p.1) (dep.host r)
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
            ((b - 2 * h) * cfg.outBlock r)) + (k : ℤ)))) := fun N =>
    Finset.measurable_sum _ fun k _ => Real.measurable_exp.comp
      (measurable_const.mul (measurable_outDevRegimeParam dep r 6 (b - 2 * h) (k : ℤ)))
  have hm_sum : Measurable fun p : UnifiedSpace H R =>
      ∑ k ∈ Finset.range ((PathSample.hostRegime (extractHyper p.1) (dep.host r)
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b * cfg.outBlock r))
          - PathSample.hostRegime (extractHyper p.1) (dep.host r)
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              ((b - 2 * h) * cfg.outBlock r))).toNat + 1),
        Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam (some (dep.device r)) 6
          (PathSample.hostRegime (extractHyper p.1) (dep.host r)
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              ((b - 2 * h) * cfg.outBlock r)) + (k : ℤ)))) :=
    (measurable_from_prod_countable_left
      (f := fun q : UnifiedSpace H R × ℕ => ∑ k ∈ Finset.range q.2,
        Real.exp ((4 / 5 : ℝ) * q.1.1 (.devRegimeParam (some (dep.device r)) 6
          (PathSample.hostRegime (extractHyper q.1.1) (dep.host r)
            (PathSample.outAt (extractHyper q.1.1) (extractDyn q.1.2) dep r
              ((b - 2 * h) * cfg.outBlock r)) + (k : ℤ))))) hm_at).comp (measurable_id.prodMk hm_cnt)
  exact (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
    ((measurable_pi_apply (HyperCoord.xiHostOs (dep.host r) : HyperCoord H R)).comp
      measurable_fst)))).mul hm_sum

private theorem measurable_outCleanEnv [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => outCleanEnv dep knobs r p b := by
  have hm_q : Measurable fun p : UnifiedSpace H R => devQErrEnv p (some (dep.device r)) := by
    unfold devQErrEnv; fun_prop
  have hm_hce : Measurable fun p : UnifiedSpace H R => hostClockRateEnv p (dep.host r) := by
    unfold hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.logNorm
      extractHyper extractHyperCoord extractDyn extractDynCoord
    fun_prop
  have hm_dce : Measurable fun p : UnifiedSpace H R =>
      devClockRateEnv dep p (some (dep.device r)) := by
    have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
    unfold devClockRateEnv
    simp only [hdh]
    unfold ownDevClockRateEnv PathSample.devSkewScale
      PathSample.devWanderAmp PathSample.logNorm extractHyper extractHyperCoord extractDyn
      extractDynCoord
    exact hm_hce.max (by fun_prop)
  unfold outCleanEnv; dsimp only
  exact ((hm_q.add (Real.continuous_sqrt.measurable.comp (measurable_outGpWinMaxSq dep knobs r b))).add
    (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (measurable_outPBiasWinSq dep knobs r b)))).add
    (((measurable_const.mul (hm_hce.add hm_dce)).mul measurable_const).mul measurable_const)

private theorem measurableSet_outBadOut [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    MeasurableSet {p : UnifiedSpace H R | outBadOut dep knobs r p b} := by
  set cfg := AlgConfig.ofDeployment dep
  set h := knobs.devWinHalf
  have hm_out : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  have hm_one : ∀ b' : ℕ, MeasurableSet {p : UnifiedSpace H R |
      devOutEvent dep (some (dep.device r)) b'
        (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) p} := fun b' => by
    have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
    have hset_eq : {p : UnifiedSpace H R | devOutEvent dep (some (dep.device r)) b'
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) p}
        = {p : UnifiedSpace H R | p.2 (.devOutU (some (dep.device r)) b')
          < (1 / 2 : ℝ) * sigmoid ((-5 + 2 / 5 * p.1 (.xiHostOs (dep.host r)) + 3 / 10 *
              p.1 (.devRegimeParam (some (dep.device r)) 4
                (PathSample.hostRegime (extractHyper p.1) (dep.host r)
                  (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)))))
              + 1 / 2 * Real.tanh (stationaryPath 1 1 (p.1 (.devModGP (some (dep.device r)) 2))
                (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)
                  / Real.exp (Real.log 120 + 3 / 5 * p.1 (.devModTimeG (some (dep.device r)) 2)))))} := by
      ext p
      have hreg : PathSample.hostRegime (extractHyper p.1)
          (PathSample.devHost dep (some (dep.device r)))
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r))
        = PathSample.hostRegime (extractHyper p.1) (dep.host r)
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) :=
        congrArg (fun h => PathSample.hostRegime (extractHyper p.1) h _) hdh
      have hxi : PathSample.xiOs (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
          = p.1 (.xiHostOs (dep.host r)) := congrArg (fun h => p.1 (.xiHostOs h)) hdh
      have h4 : (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 4
            (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
              (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r))))
          = p.1 (.devRegimeParam (some (dep.device r)) 4
            (PathSample.hostRegime (extractHyper p.1) (dep.host r)
              (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)))) :=
        congrArg (fun z => p.1 (.devRegimeParam (some (dep.device r)) 4 z)) hreg
      unfold devOutEvent; simp only [Set.mem_ofPred_eq]; rw [hxi, h4]; rfl
    rw [hset_eq]
    have hm_g4 : Measurable fun p : UnifiedSpace H R =>
        p.1 (.devRegimeParam (some (dep.device r)) 4
          (PathSample.hostRegime (extractHyper p.1) (dep.host r)
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)))) := by
      have heq : (fun p : UnifiedSpace H R =>
            p.1 (.devRegimeParam (some (dep.device r)) 4
              (PathSample.hostRegime (extractHyper p.1) (dep.host r)
                (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                  (b' * (AlgConfig.ofDeployment dep).outBlock r)) + (0 : ℤ))))
          = fun p => p.1 (.devRegimeParam (some (dep.device r)) 4
              (PathSample.hostRegime (extractHyper p.1) (dep.host r)
                (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                  (b' * cfg.outBlock r)))) :=
        funext fun p => congrArg (fun z => p.1 (.devRegimeParam (some (dep.device r)) 4 z))
          (by dsimp only [cfg]; omega)
      exact heq ▸ measurable_outDevRegimeParam dep r 4 b' 0
    have hm_sig : Measurable sigmoid := by
      unfold sigmoid; exact (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv
    have hm_gp2 : Measurable fun p : UnifiedSpace H R =>
        stationaryPath 1 1 (p.1 (.devModGP (some (dep.device r)) 2))
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)
            / Real.exp (Real.log 120 + 3 / 5 * p.1 (.devModTimeG (some (dep.device r)) 2))) :=
      (measurable_stationaryPath_uncurry 1 1).comp
        (((measurable_pi_apply (HyperCoord.devModGP (some (dep.device r)) 2 : HyperCoord H R)).comp
          measurable_fst).prodMk ((hm_out b').div (by fun_prop)))
    have hm_lhs : Measurable fun p : UnifiedSpace H R =>
        p.2 (.devOutU (some (dep.device r)) b') :=
      (measurable_pi_apply (DynCoord.devOutU (some (dep.device r)) b' : DynCoord H R)).comp
        measurable_snd
    have hm_rhs : Measurable fun p : UnifiedSpace H R =>
        (1 / 2 : ℝ) * sigmoid ((-5 + 2 / 5 * p.1 (.xiHostOs (dep.host r)) + 3 / 10 *
          p.1 (.devRegimeParam (some (dep.device r)) 4
            (PathSample.hostRegime (extractHyper p.1) (dep.host r)
              (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)))))
          + 1 / 2 * Real.tanh (stationaryPath 1 1 (p.1 (.devModGP (some (dep.device r)) 2))
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)
              / Real.exp (Real.log 120 + 3 / 5 * p.1 (.devModTimeG (some (dep.device r)) 2))))) :=
      measurable_const.mul (hm_sig.comp (((measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.xiHostOs (dep.host r) : HyperCoord H R)).comp
          measurable_fst))).add (measurable_const.mul hm_g4)).add
        (measurable_const.mul (continuous_tanh.measurable.comp hm_gp2))))
    exact measurableSet_lt hm_lhs hm_rhs
  have hm_card : Measurable fun p : UnifiedSpace H R =>
      (@Finset.filter ℕ (fun b' =>
        devOutEvent dep (some (dep.device r)) b'
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) p)
        (Classical.decPred _) (Finset.Icc (b - 2 * h) b)).card := by
    have hrew : (fun p : UnifiedSpace H R =>
          (@Finset.filter ℕ (fun b' =>
            devOutEvent dep (some (dep.device r)) b'
              (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) p)
            (Classical.decPred _) (Finset.Icc (b - 2 * h) b)).card)
        = fun p => ∑ b' ∈ Finset.Icc (b - 2 * h) b,
            ({p' : UnifiedSpace H R | devOutEvent dep (some (dep.device r)) b'
              (PathSample.outAt (extractHyper p'.1) (extractDyn p'.2) dep r
                (b' * cfg.outBlock r)) p'}).indicator (fun _ => (1 : ℕ)) p := funext fun p => by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun b' _ => ?_
      by_cases h1 : devOutEvent dep (some (dep.device r)) b'
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) p
      · rw [ite_eq_left h1, Set.indicator_of_mem h1]
      · rw [ite_eq_right h1, Set.indicator_of_notMem h1]
    rw [hrew]
    exact Finset.measurable_sum _ fun b' _ => measurable_const.indicator (hm_one b')
  exact measurableSet_le measurable_const hm_card

private theorem unified_outCleanEnv_sq_le [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let h := knobs.devWinHalf
    let L_win : ℕ := 2 * h + 1
    let W_out : ℝ := Real.exp maxClockLogRate * ((2 * h : ℕ) : ℝ) * cfg.outBlockDur r
    let cleanRms : ℝ :=
      Real.sqrt fpDevQErrSq
      + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6) ^ (1 / 3 : ℝ))
      + outPBiasBacklogCap dep knobs r * Real.sqrt (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out))
      + Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((outCleanEnv dep knobs r p b) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (cleanRms ^ 2) := by
  intro cfg h L_win W_out cleanRms
  have hm_out : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  have hbd_nn : 0 ≤ cfg.outBlockDur r := (outBlockDur_pos dep r).le
  have hpb_cap_nn : 0 ≤ outPBiasBacklogCap dep knobs r := outPBiasBacklogCap_nonneg dep knobs r
  -- Component 1: `devQErrEnv`
  have hQ_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((devQErrEnv p (some (dep.device r))) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevQErrSq := (unified_devQErrEnv_sq_lintegral_eq (some (dep.device r))).le
  -- Component 2: `√(outGpWinMaxSq)`
  have hGP_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((Real.sqrt (outGpWinMaxSq dep knobs r b p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (((L_win : ℝ) * fpDevGpErrPow6) ^ (1 / 3 : ℝ)) := by
    let I := Finset.Icc (b - 2 * h) b
    have hne : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
    have hnn : ∀ p, 0 ≤ outGpWinMaxSq dep knobs r b p := fun p => by
      obtain ⟨b0, hb0⟩ := hne
      exact (sq_nonneg _).trans (Finset.le_sup' (f := fun b' =>
        (devGpErrAt dep (some (dep.device r)) (PathSample.outAt (extractHyper p.1) (extractDyn p.2)
          dep r (b' * cfg.outBlock r)) p) ^ 2) hb0)
    have hrew : ∀ p, (Real.sqrt (outGpWinMaxSq dep knobs r b p)) ^ 2
        = outGpWinMaxSq dep knobs r b p := fun p => Real.sq_sqrt (hnn p)
    simp_rw [hrew]
    have hfp6_pos : 0 < fpDevGpErrPow6 := by unfold fpDevGpErrPow6; positivity
    have hcube : ∀ p, (outGpWinMaxSq dep knobs r b p) ^ 3
        ≤ ∑ b' ∈ I, (devGpErrAt dep (some (dep.device r))
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * cfg.outBlock r)) p) ^ 6 := fun p => by
      obtain ⟨b0, hb0, hmax⟩ := Finset.exists_mem_eq_sup' hne fun b' =>
        (devGpErrAt dep (some (dep.device r)) (PathSample.outAt (extractHyper p.1) (extractDyn p.2)
          dep r (b' * cfg.outBlock r)) p) ^ 2
      have h1 : outGpWinMaxSq dep knobs r b p
          = (devGpErrAt dep (some (dep.device r)) (PathSample.outAt (extractHyper p.1)
              (extractDyn p.2) dep r (b0 * cfg.outBlock r)) p) ^ 2 := hmax
      rw [h1, show ((devGpErrAt dep (some (dep.device r)) (PathSample.outAt (extractHyper p.1)
            (extractDyn p.2) dep r (b0 * cfg.outBlock r)) p) ^ 2) ^ 3
          = (devGpErrAt dep (some (dep.device r)) (PathSample.outAt (extractHyper p.1)
              (extractDyn p.2) dep r (b0 * cfg.outBlock r)) p) ^ 6 by ring]
      exact Finset.single_le_sum (f := fun b' =>
        (devGpErrAt dep (some (dep.device r)) (PathSample.outAt (extractHyper p.1) (extractDyn p.2)
          dep r (b' * cfg.outBlock r)) p) ^ 6) (fun _ _ => by positivity) hb0
    have hcard : (I.card : ℝ) ≤ (L_win : ℝ) := by
      have : I.card ≤ L_win := by dsimp only [I, L_win]; rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hm_gp : ∀ b' ∈ I, Measurable fun p : UnifiedSpace H R =>
        devGpErrAt dep (some (dep.device r)) (PathSample.outAt (extractHyper p.1) (extractDyn p.2)
          dep r (b' * cfg.outBlock r)) p := fun b' _ => measurable_outGpErrAt dep r b'
    have h6 : ∀ b' ∈ I, ∫⁻ p, ENNReal.ofReal ((devGpErrAt dep (some (dep.device r))
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) p) ^ 6)
        ∂unifiedMeasure ≤ ENNReal.ofReal fpDevGpErrPow6 := fun b' _ =>
      unified_devGpErr_pow6_le dep (some (dep.device r)) (hm_out b')
        (fun θ ω₁ ω₂ hne' => outAt_eq_of_dyn_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (hne' _ (by simp)) (fun k => hne' _ (by simp)))
        (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
    have hmax_bd := lintegral_finset_max_sq_le_pow6 I hm_gp hfp6_pos h6
      (measurable_outGpWinMaxSq dep knobs r b) hnn hcube
    refine hmax_bd.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hcard hfp6_pos.le) (by norm_num)
  -- Component 3: `outPBiasBacklogCap * √(outPBiasWinSq)`
  have hPB_sq : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((outPBiasBacklogCap dep knobs r
        * Real.sqrt (outPBiasWinSq dep knobs r b p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((outPBiasBacklogCap dep knobs r ^ 2)
          * (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out))) := by
    have hnn : ∀ p, 0 ≤ outPBiasWinSq dep knobs r b p := fun p => by
      unfold outPBiasWinSq; dsimp only
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    have hrew : ∀ p, ENNReal.ofReal ((outPBiasBacklogCap dep knobs r
          * Real.sqrt (outPBiasWinSq dep knobs r b p)) ^ 2)
        = ENNReal.ofReal (outPBiasBacklogCap dep knobs r ^ 2)
          * ENNReal.ofReal (outPBiasWinSq dep knobs r b p) := fun p => by
      rw [mul_pow, Real.sq_sqrt (hnn p), ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpb := unified_devPBias_window_max_sq_le dep (some (dep.device r)) (W := W_out)
      (τ_lo := fun p => PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
        ((b - 2 * h) * cfg.outBlock r))
      (τ_hi := fun p => PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
        (b * cfg.outBlock r))
      (hm_out _) (hm_out _) (by positivity)
      (fun p => (PathSample.outAt_strictMono _ _ (extractRegular p.1 p.2) dep r).monotone
        (Nat.mul_le_mul_right _ (by omega)))
      (fun p => by
        have hidx : (b - 2 * h) * cfg.outBlock r ≤ b * cfg.outBlock r :=
          Nat.mul_le_mul_right _ (by omega)
        have hsub := (unifiedWorld_out_sub_bounds dep p r hidx).2
        have hdiff : (((b * cfg.outBlock r : ℕ) : ℝ) - (((b - 2 * h) * cfg.outBlock r : ℕ) : ℝ))
              / dep.rate ≤ ((2 * h : ℕ) : ℝ) * cfg.outBlockDur r := by
          have hnat : b * cfg.outBlock r - (b - 2 * h) * cfg.outBlock r ≤ (2 * h) * cfg.outBlock r := by
            rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right _ (by omega)
          have hcast : ((b * cfg.outBlock r : ℕ) : ℝ) - (((b - 2 * h) * cfg.outBlock r : ℕ) : ℝ)
              ≤ (((2 * h) * cfg.outBlock r : ℕ) : ℝ) := by
            rw [← Nat.cast_sub hidx]; exact Nat.cast_le.mpr hnat
          refine (div_le_div_of_nonneg_right hcast dep.rate_pos.le).trans_eq ?_
          unfold AlgConfig.outBlockDur; push_cast
          change (2 * (h : ℝ) * (cfg.outBlock r : ℝ)) / dep.rate
            = (2 * (h : ℝ)) * ((cfg.outBlock r : ℝ) / dep.rate)
          ring
        have h2 := hsub.trans (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le)
        exact h2.trans_eq (by dsimp only [W_out]; ring))
      (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
    have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
    have hpb_eq : (fun p : UnifiedSpace H R => ENNReal.ofReal (outPBiasWinSq dep knobs r b p))
        = fun p => ENNReal.ofReal ((1 / 200 : ℝ) ^ 2
            * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs (PathSample.devHost dep (some (dep.device r)))))
            * ∑ k ∈ Finset.range ((PathSample.hostRegime (extractHyper p.1)
                  (PathSample.devHost dep (some (dep.device r)))
                  (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b * cfg.outBlock r))
                - PathSample.hostRegime (extractHyper p.1)
                  (PathSample.devHost dep (some (dep.device r)))
                  (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                    ((b - 2 * h) * cfg.outBlock r))).toNat + 1),
                Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam (some (dep.device r)) 6
                  (PathSample.hostRegime (extractHyper p.1)
                    (PathSample.devHost dep (some (dep.device r)))
                    (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                      ((b - 2 * h) * cfg.outBlock r)) + (k : ℤ))))) := by
      funext p
      unfold outPBiasWinSq; dsimp only
      have hxi : p.1 (.xiHostOs (PathSample.devHost dep (some (dep.device r))))
          = p.1 (.xiHostOs (dep.host r)) := congrArg (fun h => p.1 (.xiHostOs h)) hdh
      have hreg : ∀ t, PathSample.hostRegime (extractHyper p.1)
            (PathSample.devHost dep (some (dep.device r))) t
          = PathSample.hostRegime (extractHyper p.1) (dep.host r) t := fun t =>
        congrArg (fun h => PathSample.hostRegime (extractHyper p.1) h t) hdh
      rw [hxi, hreg, hreg]
    have hpb' : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (outPBiasWinSq dep knobs r b p) ∂unifiedMeasure
        ≤ ENNReal.ofReal (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out)) := by
      rw [hpb_eq]; exact hpb
    exact (mul_le_mul_of_nonneg_left hpb' zero_le).trans_eq (by rw [← ENNReal.ofReal_mul (sq_nonneg _)])
  -- Component 4: clock-slip term
  have hHD_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((hostClockRateEnv p (dep.host r)
          + devClockRateEnv dep p (some (dep.device r))) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp) ^ 2) := by
    have hm_hce : Measurable fun p : UnifiedSpace H R => hostClockRateEnv p (dep.host r) := by
      unfold hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.logNorm
        extractHyper extractHyperCoord extractDyn extractDynCoord
      fun_prop
    have h1 := lintegral_sq_add_le_sqrt_add hm_hce fpHostLogRateSqSharp_nonneg
      (mul_nonneg (by norm_num) fpHostLogRateSqSharp_nonneg)
      (unified_hostClockRateEnv_sq_sharp_le (dep.host r))
      (unified_devClockRateEnv_sq_sharp_le dep (some (dep.device r)))
    refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [Real.sqrt_mul (by norm_num)]; ring
  have hSl_sq : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((Real.exp (2 * maxClockLogRate)
        * (hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r)))
        * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)) ^ 2) := by
    set C_sl := Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
    have hrew : ∀ p, ENNReal.ofReal ((Real.exp (2 * maxClockLogRate)
          * (hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r)))
          * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r) ^ 2)
        = ENNReal.ofReal (C_sl ^ 2)
          * ENNReal.ofReal ((hostClockRateEnv p (dep.host r)
              + devClockRateEnv dep p (some (dep.device r))) ^ 2) := fun p => by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; dsimp only [C_sl]; ring
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_of_nonneg_left hHD_sq zero_le).trans_eq
      (by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; dsimp only [C_sl]; ring)
  -- Combine all 4 components via parameter-free Minkowski `lintegral_sq_add_le_sqrt_add`
  have hm_q : Measurable fun p : UnifiedSpace H R => devQErrEnv p (some (dep.device r)) := by
    unfold devQErrEnv; fun_prop
  have hm_gp_r : Measurable fun p : UnifiedSpace H R => Real.sqrt (outGpWinMaxSq dep knobs r b p) :=
    Real.continuous_sqrt.measurable.comp (measurable_outGpWinMaxSq dep knobs r b)
  have hm_pb_r : Measurable fun p : UnifiedSpace H R =>
      outPBiasBacklogCap dep knobs r * Real.sqrt (outPBiasWinSq dep knobs r b p) :=
    measurable_const.mul (Real.continuous_sqrt.measurable.comp (measurable_outPBiasWinSq dep knobs r b))
  have h12 := lintegral_sq_add_le_sqrt_add hm_q (by unfold fpDevQErrSq; positivity)
    (by unfold fpDevGpErrPow6; positivity) hQ_sq hGP_sq
  have hPB_nn : 0 ≤ (outPBiasBacklogCap dep knobs r ^ 2)
      * (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out)) := by
    have : 0 ≤ fpDevPBiasSq := by unfold fpDevPBiasSq; positivity
    have : 0 ≤ fpHostSwRateMean := by unfold fpHostSwRateMean; positivity
    have : 0 ≤ W_out := by dsimp only [W_out]; positivity
    positivity
  have h123 := lintegral_sq_add_le_sqrt_add (hm_q.add hm_gp_r) (sq_nonneg _) hPB_nn h12 hPB_sq
  have h1234 := lintegral_sq_add_le_sqrt_add ((hm_q.add hm_gp_r).add hm_pb_r) (sq_nonneg _)
    (sq_nonneg _) h123 hSl_sq
  refine h1234.trans_eq (congrArg ENNReal.ofReal ?_)
  have hsq1 : Real.sqrt ((Real.sqrt fpDevQErrSq
        + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6) ^ (1 / 3 : ℝ))) ^ 2)
      = Real.sqrt fpDevQErrSq + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6) ^ (1 / 3 : ℝ)) :=
    Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsq2 : Real.sqrt ((outPBiasBacklogCap dep knobs r ^ 2)
        * (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out)))
      = outPBiasBacklogCap dep knobs r * Real.sqrt (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpb_cap_nn]
  have hsq3 : Real.sqrt ((Real.sqrt ((Real.sqrt fpDevQErrSq
        + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6) ^ (1 / 3 : ℝ))) ^ 2)
        + Real.sqrt ((outPBiasBacklogCap dep knobs r ^ 2)
            * (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out)))) ^ 2)
      = Real.sqrt fpDevQErrSq + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6) ^ (1 / 3 : ℝ))
        + outPBiasBacklogCap dep knobs r * Real.sqrt (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out)) := by
    rw [hsq1, hsq2]; exact Real.sqrt_sq (by positivity)
  have hsq4 : Real.sqrt ((Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
        * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)) ^ 2)
      = Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp) :=
    Real.sqrt_sq (by positivity)
  rw [hsq3, hsq4]

private theorem unified_outBadOut_prob_le [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) {b : ℕ} (hb : 2 * knobs.devWinHalf ≤ b) :
    let h := knobs.devWinHalf
    unifiedMeasure {p : UnifiedSpace H R | outBadOut dep knobs r p b}
      ≤ ENNReal.ofReal (fpDevOutCountTail (2 * h + 1) (h + 1) (min (h + 1) 18)) := by
  intro h
  set cfg := AlgConfig.ofDeployment dep
  have hm_out : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  have hcard : (Finset.Icc (b - 2 * h) b).card = 2 * h + 1 := by rw [Nat.card_Icc]; omega
  have hbd := unified_devOut_count_ge_prob_le dep (some (dep.device r)) (Finset.Icc (b - 2 * h) b)
    (h + 1) (min (h + 1) 18)
    (τ := fun b' p => PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r))
    (fun b' _ => hm_out b')
    (fun b' _ c _ θ ω₁ ω₂ hne' => outAt_eq_of_dyn_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (hne' _ (by simp)) (fun k => hne' _ (by simp)))
    (fun b' _ m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
  rwa [hcard] at hbd

/-- Pure sample-path helper: splits playback-block `outBadBias` counts over `[A, B)` into
(a) `0 < backlog X (t0 j)` at `j ∈ [A - wLen, B)`, plus (b) `wLen` times the jump count of `X ∘ t0`
on `[A - wLen, B)`. -/
private theorem outBadBias_Ico_card_split {X : Time → ℝ} (hXt : Tame X) (hXm : Monotone X)
    {t0 : ℕ → Time} (ht_mono : Monotone t0) (wLen A B : ℕ) (hAw : wLen ≤ A) :
    (((Finset.Ico A B).filter fun b =>
        ∃ b' ∈ Finset.Icc (b - wLen) b, 0 < backlog X (t0 b')).card : ℝ)
      ≤ (((Finset.Ico (A - wLen) B).filter fun j => 0 < backlog X (t0 j)).card : ℝ)
        + (wLen : ℝ) * (((Finset.Ico (A - wLen) B).filter fun j => X (t0 j) < X (t0 (j + 1))).card : ℝ) := by
  classical
  set S_win := (Finset.Ico A B).filter fun b =>
    ∃ b' ∈ Finset.Icc (b - wLen) b, 0 < backlog X (t0 b')
  set S_left := (Finset.Ico A B).filter fun b => 0 < backlog X (t0 (b - wLen))
  set S_jmp_b := (Finset.Ico A B).filter fun b =>
    ∃ j ∈ Finset.Ico (b - wLen) b, X (t0 j) < X (t0 (j + 1))
  have hsub : S_win ⊆ S_left ∪ S_jmp_b := by
    intro b hb
    obtain ⟨hbI, b', hb'I, hbl⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_union]
    by_cases h0 : 0 < backlog X (t0 (b - wLen))
    · exact Or.inl (Finset.mem_filter.mpr ⟨hbI, h0⟩)
    · right; refine Finset.mem_filter.mpr ⟨hbI, ?_⟩
      have hb'1 : b - wLen ≤ b' := (Finset.mem_Icc.mp hb'I).1
      have hb'2 : b' ≤ b := (Finset.mem_Icc.mp hb'I).2
      have hbl0 : backlog X (t0 (b - wLen)) = 0 :=
        le_antisymm (not_lt.mp h0) (backlog_nonneg _ _)
      have htle : t0 (b - wLen) ≤ t0 b' := ht_mono hb'1
      have hinc_pos : X (t0 (b - wLen)) < X (t0 b') := by
        have hbs := backlog_step_le (X := X) hXt hXm htle
        rw [hbl0] at hbs
        have hmx : max 0 (0 - (t0 b' - t0 (b - wLen))) = 0 := max_eq_left (by linarith)
        rw [hmx, zero_add] at hbs; linarith
      by_contra hno; push Not at hno
      have hconst : ∀ k : ℕ, b - wLen + k ≤ b' → X (t0 (b - wLen + k)) ≤ X (t0 (b - wLen)) := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            have hle1 := ih (by omega)
            have hstep_j := hno (b - wLen + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            rw [show b - wLen + (k + 1) = (b - wLen + k) + 1 by omega]; linarith
      have hfinal := hconst (b' - (b - wLen)) (by omega)
      rw [Nat.add_sub_of_le hb'1] at hfinal; linarith
  have hL_le : S_left.card ≤ ((Finset.Ico (A - wLen) B).filter fun j => 0 < backlog X (t0 j)).card := by
    have himg : S_left ⊆ ((Finset.Ico (A - wLen) B).filter fun j => 0 < backlog X (t0 j)).image
        (· + wLen) := by
      intro b hb
      obtain ⟨hbI, hbl⟩ := Finset.mem_filter.mp hb
      obtain ⟨hAb, hbB⟩ := Finset.mem_Ico.mp hbI
      exact Finset.mem_image.mpr ⟨b - wLen, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hbl⟩, by omega⟩
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  have hJ_le : S_jmp_b.card
      ≤ wLen * ((Finset.Ico (A - wLen) B).filter fun j => X (t0 j) < X (t0 (j + 1))).card := by
    set J := (Finset.Ico (A - wLen) B).filter fun j => X (t0 j) < X (t0 (j + 1))
    have hsub_j : S_jmp_b ⊆ J.biUnion fun j => Finset.Icc (j + 1) (j + wLen) := by
      intro b hb
      obtain ⟨hbI, j, hjI, hjlt⟩ := Finset.mem_filter.mp hb
      obtain ⟨hAb, hbB⟩ := Finset.mem_Ico.mp hbI
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hjI
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hjlt⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    refine (Finset.card_le_card hsub_j).trans (Finset.card_biUnion_le.trans ?_)
    have hcard_icc : ∀ j ∈ J, (Finset.Icc (j + 1) (j + wLen)).card ≤ wLen := fun j _ => by
      rw [Nat.card_Icc]; omega
    exact (Finset.sum_le_sum hcard_icc).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hnat : S_win.card
      ≤ ((Finset.Ico (A - wLen) B).filter fun j => 0 < backlog X (t0 j)).card
        + wLen * ((Finset.Ico (A - wLen) B).filter fun j => X (t0 j) < X (t0 (j + 1))).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hL_le hJ_le))
  exact_mod_cast hnat

private theorem longRun_mono_eventually_out {f g : Time → ℝ≥0∞}
    (h : ∀ᶠ T in atTop, f T ≤ g T) : longRun f ≤ longRun g :=
  Filter.limsup_le_limsup (h.mono fun _ hT => ENNReal.div_le_div_right hT _)

private theorem longRun_ofReal_linear_add_const_le_out (a b : ℝ) :
    longRun (fun T : Time => ENNReal.ofReal (a * T + b)) ≤ ENNReal.ofReal a := by
  by_cases ha : 0 ≤ a
  · unfold longRun
    have htend : Tendsto (fun T : Time => ENNReal.ofReal (a * T + b) / ENNReal.ofReal T)
        atTop (𝓝 (ENNReal.ofReal a)) := by
      have hreal : Tendsto (fun T : Time => a + b / T) atTop (𝓝 (a + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))
      rw [add_zero] at hreal
      have hcont : Tendsto (fun T : Time => ENNReal.ofReal (a + b / T))
          atTop (𝓝 (ENNReal.ofReal a)) := (ENNReal.continuous_ofReal.tendsto a).comp hreal
      refine hcont.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      rw [← ENNReal.ofReal_div_of_pos hT]
      congr 1; field_simp [hT.ne']
    exact le_of_eq htend.limsup_eq
  · have ha_neg : a < 0 := lt_of_not_ge ha
    have h0 : ∀ᶠ T : Time in atTop, ENNReal.ofReal (a * T + b) = 0 := by
      filter_upwards [Filter.eventually_gt_atTop (max 0 (b / (-a)))] with T hT
      have hpos_na : 0 < -a := neg_pos.mpr ha_neg
      have h1 : b / (-a) < T := lt_of_le_of_lt (le_max_right _ _) hT
      have h2 : b < T * (-a) := (div_lt_iff₀ hpos_na).mp h1
      have h3 : T * (-a) = -(a * T) := by ring
      rw [h3] at h2
      exact ENNReal.ofReal_eq_zero.mpr (by linarith)
    have hlr0 : longRun (fun T : Time => ENNReal.ofReal (a * T + b)) ≤ 0 := by
      unfold longRun
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [h0] with T hT
      rw [hT, ENNReal.zero_div]
    exact hlr0.trans zero_le

private theorem longRun_const_eq_zero_out {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    longRun (fun _ : Time => C) ≤ 0 := by
  have h1 : C = ENNReal.ofReal (0 * (0 : ℝ) + C.toReal) := by
    simp [ENNReal.ofReal_toReal hC]
  have hrew : (fun _ : Time => C) = fun T : Time => ENNReal.ofReal (0 * T + C.toReal) := by
    funext T; simp [ENNReal.ofReal_toReal hC]
  rw [hrew]
  simpa only [ENNReal.ofReal_zero] using longRun_ofReal_linear_add_const_le_out 0 C.toReal

private theorem lintegral_finset_sum_meas_out {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Playback-side `longRun` `devBiasEp` window-busy bound (`unified_outBadBias_window_longRun_le`):**
handles arbitrary Gaussian `devStartTime ∈ ℝ` with ZERO penalty via the telescoping
`min M (a + b) + (c - b) ≤ min M a + c` cancellation and `L¹` finiteness of `|outAt r 0|`. -/
private theorem unified_outBadBias_window_longRun_le [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) {M : Time → ℕ} {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hM_le : ∀ T : Time, 0 ≤ T →
      (M T : ℝ) ≤ (Real.exp maxClockLogRate / (AlgConfig.ofDeployment dep).outBlockDur r) * T + C_M) :
    let cfg := AlgConfig.ofDeployment dep
    let h := knobs.devWinHalf
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (((Finset.range (M T)).filter fun b =>
          @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
        * ENNReal.ofReal (cfg.outBlockDur r) ∂unifiedMeasure)
      ≤ ENNReal.ofReal (Real.exp (3 * maxClockLogRate)
          * (fpDevBiasLoad + 2 * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r * fpDevBiasRate)) := by
  intro cfg h
  set blkDur : ℝ := cfg.outBlockDur r
  have hbd_pos : 0 < blkDur := outBlockDur_pos dep r
  set δ : ℝ := Real.exp (-maxClockLogRate) * blkDur
  have hδ : 0 < δ := by positivity
  set X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
  set t0 : UnifiedSpace H R → ℕ → Time := fun p b =>
    PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b * cfg.outBlock r)
  have ht_step : ∀ p b, t0 p b + δ ≤ t0 p (b + 1) := fun p b => by
    have hle : b * cfg.outBlock r ≤ (b + 1) * cfg.outBlock r :=
      Nat.mul_le_mul_right _ (Nat.le_succ b)
    have h1 := (unifiedWorld_out_sub_bounds dep p r hle).1
    have hcast : ((((b + 1) * cfg.outBlock r : ℕ) : ℝ) - ((b * cfg.outBlock r : ℕ) : ℝ)) / dep.rate
        = blkDur := by
      dsimp only [blkDur]; unfold AlgConfig.outBlockDur; push_cast
      change (((b : ℝ) + 1) * (cfg.outBlock r : ℝ) - (b : ℝ) * (cfg.outBlock r : ℝ)) / dep.rate
        = (cfg.outBlock r : ℝ) / dep.rate
      ring
    rw [hcast] at h1
    change Real.exp (-maxClockLogRate) * blkDur ≤ t0 p (b + 1) - t0 p b at h1
    change t0 p b + Real.exp (-maxClockLogRate) * blkDur ≤ t0 p (b + 1)
    linarith
  have ht_mono : ∀ p, Monotone (t0 p) := fun p =>
    (PathSample.outAt_strictMono _ _ (extractRegular p.1 p.2) dep r).monotone.comp
      (fun _ _ hab => Nat.mul_le_mul_right _ hab)
  set c_M : ℝ := Real.exp maxClockLogRate / blkDur
  have hc_M_nn : 0 ≤ c_M := by positivity
  set C_hi : ℝ := Real.exp maxClockLogRate * C_M * blkDur
  have hC_hi_nn : 0 ≤ C_hi := by positivity
  -- Boundary block counts `N_neg p` and `N_pos p` (independent of `T`, finite `L¹` expectation!)
  let N_neg : UnifiedSpace H R → ℕ := fun p =>
    Nat.ceil (Real.exp maxClockLogRate * max 0 (-t0 p 0) / blkDur) + 2 * h + 1
  let N_pos : UnifiedSpace H R → ℕ := fun p =>
    Nat.ceil (max 0 (t0 p 0) / blkDur) + 2
  let Z_bdry : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((Real.exp maxClockLogRate + 1) / blkDur * |t0 p 0| + (2 * h + 5 : ℝ))
  have hZ_bdry_ge : ∀ p, ((N_neg p + N_pos p : ℕ) : ℝ≥0∞) ≤ Z_bdry p := fun p => by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (Nat.ceil (Real.exp maxClockLogRate * max 0 (-t0 p 0) / blkDur) : ℝ)
        < Real.exp maxClockLogRate * max 0 (-t0 p 0) / blkDur + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (Nat.ceil (max 0 (t0 p 0) / blkDur) : ℝ) < max 0 (t0 p 0) / blkDur + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hm1 : max 0 (-t0 p 0) ≤ |t0 p 0| := max_le (abs_nonneg _) (neg_le_abs _)
    have hm2 : max 0 (t0 p 0) ≤ |t0 p 0| := max_le (abs_nonneg _) (le_abs_self _)
    have hmul1 : Real.exp maxClockLogRate * max 0 (-t0 p 0) / blkDur
        ≤ Real.exp maxClockLogRate * |t0 p 0| / blkDur :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (Real.exp_pos _).le) hbd_pos.le
    have hmul2 : max 0 (t0 p 0) / blkDur ≤ |t0 p 0| / blkDur :=
      div_le_div_of_nonneg_right hm2 hbd_pos.le
    dsimp only [N_neg, N_pos]; push_cast
    have hsum_eq : Real.exp maxClockLogRate * |t0 p 0| / blkDur + |t0 p 0| / blkDur
        = (Real.exp maxClockLogRate + 1) / blkDur * |t0 p 0| := by ring
    linarith
  have hZ_int_lt_top : ∫⁻ p, Z_bdry p ∂unifiedMeasure < ⊤ := by
    have hsplit : ∀ p, Z_bdry p
        = ENNReal.ofReal ((Real.exp maxClockLogRate + 1) / blkDur) * ENNReal.ofReal |t0 p 0|
          + ENNReal.ofReal (2 * h + 5 : ℝ) := fun p => by
      dsimp only [Z_bdry]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity)]
    have h0eq : ∀ p, t0 p 0 = PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0 := fun p => by
      dsimp only [t0]; rw [zero_mul]
    simp_rw [hsplit, h0eq]
    have hm_t0 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ((Real.exp maxClockLogRate + 1) / blkDur)
          * ENNReal.ofReal |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0| :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          ((Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r 0)))
    rw [lintegral_add_left hm_t0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (outAt_zero_abs_lintegral_lt_top dep r),
       ENNReal.ofReal_lt_top⟩
  let B₀ : UnifiedSpace H R → ℝ≥0∞ := fun p => ENNReal.ofReal (backlog (X p) 0 / δ)
  have hB₀_m : Measurable B₀ := ENNReal.measurable_ofReal.comp
    ((measurable_backlog_devBiasEp dep (some (dep.device r)) measurable_const).div_const δ)
  have hB₀_fin : ∀ p, B₀ p ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  -- Core pointwise & integrated upper bound for all `T ≥ 1`
  have hEv : ∀ᶠ T : Time in atTop,
      (∫⁻ p, (((Finset.range (M T)).filter fun b =>
            @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞) ∂unifiedMeasure)
        ≤ (∫⁻ p, Z_bdry p ∂unifiedMeasure)
          + (∫⁻ p, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p) ∂unifiedMeasure)
          + ENNReal.ofReal (fpDevBiasLoad * (Real.exp (2 * maxClockLogRate) * T + C_hi) / δ + 1
              + ((2 * h + 1 : ℕ) : ℝ) * (2 * fpDevBiasRate
                * (Real.exp (2 * maxClockLogRate) * T + C_hi + 2 * δ))) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT1
    have hT0 : 0 ≤ T := by linarith
    set U_hi : ℝ := Real.exp (2 * maxClockLogRate) * T + C_hi
    have hU_nn : 0 ≤ U_hi := by positivity
    set K : ℕ := Nat.ceil (U_hi / δ)
    have hK_ge : U_hi / δ ≤ (K : ℝ) := Nat.le_ceil _
    have hK_lt : (K : ℝ) < U_hi / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hU_nn hδ.le)
    have hU_le_K : U_hi ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp hK_ge
    have hK1_mul : ((K + 1 : ℕ) : ℝ) * δ ≤ U_hi + 2 * δ := by
      have h1 : (K : ℝ) * δ < U_hi + δ := by
        have := mul_lt_mul_of_pos_right hK_lt hδ
        rw [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at this; exact this
      push_cast; linarith
    have hpt : ∀ p : UnifiedSpace H R,
        (((Finset.range (M T)).filter fun b =>
            @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
          ≤ Z_bdry p
            + min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p)
            + ENNReal.ofReal ((X p U_hi - X p 0) / δ)
            + 1
            + ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * 2)
              * ∑ k ∈ Finset.range (K + 1),
                  ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                    (fun _ => (1 : ℝ≥0∞)) p := fun p => by
      classical
      set A := N_neg p
      set B := M T - N_pos p
      -- Split `range (M T)` into `b < A`, `b ∈ [A, B)`, and `B ≤ b < M T`
      have hpart : ((Finset.range (M T)).filter fun b =>
              @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card
          ≤ A + N_pos p + ((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b).card := by
        set S := (Finset.range (M T)).filter fun b =>
          @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)
        have hsub : S ⊆ Finset.range A ∪ Finset.Ico B (M T)
            ∪ ((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b) := by
          intro b hb
          rw [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hb
          rw [Finset.mem_union, Finset.mem_union]
          by_cases h1 : b < A
          · exact Or.inl (Or.inl (Finset.mem_range.mpr h1))
          · by_cases h2 : b < B
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h2⟩, hb.2⟩)
            · exact Or.inl (Or.inr (Finset.mem_Ico.mpr ⟨by omega, hb.1⟩))
        have hc1 : (Finset.range A).card = A := Finset.card_range A
        have hc2 : (Finset.Ico B (M T)).card ≤ N_pos p := by
          rw [Nat.card_Ico]; dsimp only [B]; omega
        calc S.card
            ≤ (Finset.range A ∪ Finset.Ico B (M T)).card
                + ((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ (Finset.range A).card + (Finset.Ico B (M T)).card
                + ((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ A + N_pos p + ((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b).card := by
              omega
      -- Bound interior `((Finset.Ico A B).filter outBadBias).card`
      have hint_real : (((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b).card : ℝ)
          ≤ min ((c_M + C_M) * T) (backlog (X p) 0 / δ)
            + (X p U_hi - X p 0) / δ
            + 1
            + (((2 * h + 1 : ℕ) : ℝ) * 2)
              * (((Finset.range (K + 1)).filter fun k : ℕ =>
                  X p (0 + (k : ℝ) * δ) < X p (0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ) := by
        by_cases hAB : B ≤ A
        · have hem : Finset.Ico A B = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hem, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
          have h1 : 0 ≤ min ((c_M + C_M) * T) (backlog (X p) 0 / δ) :=
            le_min (by positivity) (div_nonneg (backlog_nonneg _ _) hδ.le)
          have h2 : 0 ≤ (X p U_hi - X p 0) / δ :=
            div_nonneg (sub_nonneg.mpr ((switchedCox_monotone ..) hU_nn)) hδ.le
          positivity
        · have hA_lt_B : A < B := lt_of_not_ge hAB
          have hNpos_le : N_pos p ≤ M T := by dsimp only [B] at hA_lt_B; omega
          have hAw : 2 * h ≤ A := by dsimp only [A, N_neg]; omega
          set A0 := A - 2 * h
          set len := B - A0
          let u : ℕ → Time := fun j => t0 p (A0 + j)
          have hu_step : ∀ j, u j + δ ≤ u (j + 1) := fun j => by
            dsimp only [u]; rw [show A0 + (j + 1) = (A0 + j) + 1 by omega]; exact ht_step p _
          have hu0_nn : 0 ≤ u 0 := by
            dsimp only [u]; rw [add_zero]
            have hsub := (unifiedWorld_out_sub_bounds dep p r (Nat.zero_le (A0 * cfg.outBlock r))).1
            have hcast : (((A0 * cfg.outBlock r : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / dep.rate
                = (A0 : ℝ) * blkDur := by
              dsimp only [blkDur]; unfold AlgConfig.outBlockDur; push_cast
              change ((A0 : ℝ) * (cfg.outBlock r : ℝ) - 0) / dep.rate
                = (A0 : ℝ) * ((cfg.outBlock r : ℝ) / dep.rate)
              ring
            rw [hcast] at hsub
            have h0eq : ((unifiedWorld dep p).speaker r).out 0 = t0 p 0 := by
              dsimp only [t0]; rw [zero_mul]; rfl
            have hA0_ge : Real.exp maxClockLogRate * max 0 (-t0 p 0) / blkDur ≤ (A0 : ℝ) := by
              have h1 : Nat.ceil (Real.exp maxClockLogRate * max 0 (-t0 p 0) / blkDur) ≤ A0 := by
                dsimp only [A0, A, N_neg]; omega
              exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
            have hprod : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
              rw [← Real.exp_add]; simp
            have hmul : max 0 (-t0 p 0) ≤ Real.exp (-maxClockLogRate) * ((A0 : ℝ) * blkDur) := by
              have h1 := mul_le_mul_of_nonneg_right hA0_ge hbd_pos.le
              rw [div_mul_cancel₀ _ hbd_pos.ne'] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-maxClockLogRate)).le
              rwa [← mul_assoc, hprod, one_mul] at h2
            have hm : -t0 p 0 ≤ max 0 (-t0 p 0) := le_max_right _ _
            rw [h0eq] at hsub
            change 0 ≤ ((unifiedWorld dep p).speaker r).out (A0 * cfg.outBlock r)
            linarith
          have hu_len_le : u len ≤ U_hi := by
            have hA0B : A0 + len = B := by dsimp only [len, A0]; omega
            dsimp only [u]; rw [hA0B]
            have hsub := (unifiedWorld_out_sub_bounds dep p r (Nat.zero_le (B * cfg.outBlock r))).2
            have hcast : (((B * cfg.outBlock r : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / dep.rate
                = (B : ℝ) * blkDur := by
              dsimp only [blkDur]; unfold AlgConfig.outBlockDur; push_cast
              change ((B : ℝ) * (cfg.outBlock r : ℝ) - 0) / dep.rate
                = (B : ℝ) * ((cfg.outBlock r : ℝ) / dep.rate)
              ring
            rw [hcast] at hsub
            have hB_eq : (B : ℝ) = (M T : ℝ) - (N_pos p : ℝ) := by
              dsimp only [B]; exact Nat.cast_sub hNpos_le
            have hNpos_ge : max 0 (t0 p 0) / blkDur ≤ (N_pos p : ℝ) := by
              dsimp only [N_pos]; push_cast
              linarith [Nat.le_ceil (max 0 (t0 p 0) / blkDur)]
            have h1le : (1 : ℝ) ≤ Real.exp maxClockLogRate :=
              Real.one_le_exp (by unfold maxClockLogRate; norm_num)
            have hNpos_mul : t0 p 0 ≤ Real.exp maxClockLogRate * ((N_pos p : ℝ) * blkDur) := by
              have h1 := mul_le_mul_of_nonneg_right hNpos_ge hbd_pos.le
              rw [div_mul_cancel₀ _ hbd_pos.ne'] at h1
              have h2 : max 0 (t0 p 0) ≤ Real.exp maxClockLogRate * max 0 (t0 p 0) :=
                le_mul_of_one_le_left (le_max_left _ _) h1le
              have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
              linarith [le_max_right 0 (t0 p 0)]
            have hMT_mul : Real.exp maxClockLogRate * ((M T : ℝ) * blkDur) ≤ U_hi := by
              have h1 := mul_le_mul_of_nonneg_right (hM_le T hT0) hbd_pos.le
              have h2 : ((Real.exp maxClockLogRate / blkDur) * T + C_M) * blkDur
                  = Real.exp maxClockLogRate * T + C_M * blkDur := by field_simp [hbd_pos.ne']
              rw [h2] at h1
              have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos maxClockLogRate).le
              have hexp2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
                  = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add, ← two_mul]
              dsimp only [U_hi, C_hi]
              calc Real.exp maxClockLogRate * ((M T : ℝ) * blkDur)
                  ≤ Real.exp maxClockLogRate * (Real.exp maxClockLogRate * T + C_M * blkDur) := h3
                _ = (Real.exp maxClockLogRate * Real.exp maxClockLogRate) * T
                      + Real.exp maxClockLogRate * C_M * blkDur := by ring
                _ = Real.exp (2 * maxClockLogRate) * T + Real.exp maxClockLogRate * C_M * blkDur := by
                      rw [hexp2]
            have h0eq : ((unifiedWorld dep p).speaker r).out 0 = t0 p 0 := by
              dsimp only [t0]; rw [zero_mul]; rfl
            rw [h0eq, hB_eq] at hsub
            change ((unifiedWorld dep p).speaker r).out (B * cfg.outBlock r) ≤ U_hi
            nlinarith
          have hsplit_ico := outBadBias_Ico_card_split (X := X p) (switchedCox_tame ..)
            (switchedCox_monotone ..) (ht_mono p) (2 * h) A B hAw
          -- Reindex `Ico A0 B` to `range len` via `j ↦ A0 + j`
          have hbusy_eq : ((Finset.Ico A0 B).filter fun j => 0 < backlog (X p) (t0 p j)).card
              = ((Finset.range len).filter fun j => 0 < backlog (X p) (u j)).card := by
            refine Finset.card_bij (fun j _ => j - A0) ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_filter, Finset.mem_Ico] at hj
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, ?_⟩
              dsimp only [u]; rw [Nat.add_sub_of_le hj.1.1]; exact hj.2
            · intro j1 hj1 j2 hj2 heq
              rw [Finset.mem_filter, Finset.mem_Ico] at hj1 hj2; omega
            · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
              exact ⟨A0 + j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj.2⟩,
                by omega⟩
          have hjmp_eq : ((Finset.Ico A0 B).filter fun j => X p (t0 p j) < X p (t0 p (j + 1))).card
              = ((Finset.range len).filter fun j => X p (u j) < X p (u (j + 1))).card := by
            refine Finset.card_bij (fun j _ => j - A0) ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_filter, Finset.mem_Ico] at hj
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, ?_⟩
              dsimp only [u]
              have h1 : A0 + (j - A0) = j := by omega
              have h2 : A0 + (j - A0 + 1) = j + 1 := by omega
              rw [h1, h2]; exact hj.2
            · intro j1 hj1 j2 hj2 heq
              rw [Finset.mem_filter, Finset.mem_Ico] at hj1 hj2; omega
            · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
              refine ⟨A0 + j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
                by omega⟩
              have h2 : A0 + j + 1 = A0 + (j + 1) := by omega
              rw [h2]; exact hj.2
          have hcard_u := discrete_backlog_pos_card_le (X := X p) (switchedCox_tame ..)
            (switchedCox_monotone ..) hδ hu_step len
          have hjmp_grid : (((Finset.range len).filter fun j => X p (u j) < X p (u (j + 1))).card : ℝ)
              ≤ 2 * (((Finset.range (K + 1)).filter fun k : ℕ =>
                  X p (0 + (k : ℝ) * δ) < X p (0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ) := by
            have hgrid := card_jump_random_times_le_two_mul_grid (X := X p) (switchedCox_monotone ..)
              hδ hu0_nn hu_step (hu_len_le.trans (by linarith : U_hi ≤ 0 + (K : ℝ) * δ))
            exact_mod_cast hgrid
          -- Telescoping cancellation: `min len (bl(u 0) / δ) + (X(u len) - X(u 0)) / δ`
          -- `≤ min ((c_M + C_M) * T) (bl(0) / δ) + (X(U_hi) - X(0)) / δ`!
          have hbl_u0 : backlog (X p) (u 0) ≤ backlog (X p) 0 + (X p (u 0) - X p 0) := by
            have hs := backlog_step_le (X := X p) (switchedCox_tame ..) (switchedCox_monotone ..) hu0_nn
            have hm1 : max 0 (backlog (X p) 0 - (u 0 - 0)) ≤ backlog (X p) 0 :=
              max_le (backlog_nonneg _ _) (by linarith)
            linarith
          have hlen_le_T : (len : ℝ) ≤ (c_M + C_M) * T := by
            have h1 : (len : ℝ) ≤ (M T : ℝ) := by exact_mod_cast (by dsimp only [len, B]; omega : len ≤ M T)
            have h2 := hM_le T hT0
            nlinarith
          have hmin_add : min (len : ℝ) (backlog (X p) (u 0) / δ)
              ≤ min ((c_M + C_M) * T) (backlog (X p) 0 / δ) + (X p (u 0) - X p 0) / δ := by
            have hinc_nn : 0 ≤ (X p (u 0) - X p 0) / δ :=
              div_nonneg (sub_nonneg.mpr ((switchedCox_monotone ..) hu0_nn)) hδ.le
            have hdiv_le : backlog (X p) (u 0) / δ ≤ backlog (X p) 0 / δ + (X p (u 0) - X p 0) / δ := by
              rw [← add_div]; exact div_le_div_of_nonneg_right hbl_u0 hδ.le
            rcases le_total ((c_M + C_M) * T) (backlog (X p) 0 / δ) with hle | hle
            · rw [min_eq_left hle]
              exact (min_le_left _ _).trans (by linarith)
            · rw [min_eq_right hle]
              exact (min_le_right _ _).trans hdiv_le
          have htele : min (len : ℝ) (backlog (X p) (u 0) / δ) + (X p (u len) - X p (u 0)) / δ
              ≤ min ((c_M + C_M) * T) (backlog (X p) 0 / δ) + (X p U_hi - X p 0) / δ := by
            have hX_le : X p (u len) ≤ X p U_hi := (switchedCox_monotone ..) hu_len_le
            have hdiv : (X p (u 0) - X p 0) / δ + (X p (u len) - X p (u 0)) / δ
                = (X p (u len) - X p 0) / δ := by ring
            have hdiv2 : (X p (u len) - X p 0) / δ ≤ (X p U_hi - X p 0) / δ :=
              div_le_div_of_nonneg_right (by linarith) hδ.le
            linarith
          rw [hbusy_eq, hjmp_eq] at hsplit_ico
          have hcast_w : ((2 * h + 1 : ℕ) : ℝ) = ((2 * h : ℕ) : ℝ) + 1 := by push_cast; ring
          have hjmp_mul := mul_le_mul_of_nonneg_left hjmp_grid
            (by positivity : (0 : ℝ) ≤ ((2 * h : ℕ) : ℝ) + 1)
          have hring1 : ((2 * h : ℕ) : ℝ) * (((Finset.range len).filter fun j =>
                  X p (u j) < X p (u (j + 1))).card : ℝ)
                + (((Finset.range len).filter fun j => X p (u j) < X p (u (j + 1))).card : ℝ)
              = (((2 * h : ℕ) : ℝ) + 1) * (((Finset.range len).filter fun j =>
                  X p (u j) < X p (u (j + 1))).card : ℝ) := by ring
          have hring2 : (((2 * h : ℕ) : ℝ) + 1) * (2 * (((Finset.range (K + 1)).filter fun k : ℕ =>
                  X p (0 + (k : ℝ) * δ) < X p (0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ))
              = (((2 * h : ℕ) : ℝ) + 1) * 2 * (((Finset.range (K + 1)).filter fun k : ℕ =>
                  X p (0 + (k : ℝ) * δ) < X p (0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ) := by ring
          calc (((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b).card : ℝ)
              = (((Finset.Ico A B).filter fun b =>
                  ∃ b' ∈ Finset.Icc (b - 2 * h) b, 0 < backlog (X p) (t0 p b')).card : ℝ) := by
                congr 1
            _ ≤ (((Finset.range len).filter fun j => 0 < backlog (X p) (u j)).card : ℝ)
                  + ((2 * h : ℕ) : ℝ)
                    * (((Finset.range len).filter fun j => X p (u j) < X p (u (j + 1))).card : ℝ) := by
                convert hsplit_ico using 2; congr 1; apply Finset.filter_congr_decidable
            _ ≤ (min (len : ℝ) (backlog (X p) (u 0) / δ) + (X p (u len) - X p (u 0)) / δ + 1
                  + (((Finset.range len).filter fun j => X p (u j) < X p (u (j + 1))).card : ℝ))
                  + ((2 * h : ℕ) : ℝ)
                    * (((Finset.range len).filter fun j => X p (u j) < X p (u (j + 1))).card : ℝ) :=
                add_le_add (by convert hcard_u using 2) le_rfl
            _ ≤ _ := by rw [hcast_w]; linarith
      -- Assemble in `ℝ≥0∞`
      have hsum_ind : (((Finset.range (K + 1)).filter fun k : ℕ =>
            X p (0 + (k : ℝ) * δ) < X p (0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ≥0∞)
          = ∑ k ∈ Finset.range (K + 1),
              ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                (fun _ => (1 : ℝ≥0∞)) p := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : X p (0 + (k : ℝ) * δ) < X p (0 + ((k + 1 : ℕ) : ℝ) * δ)
        · rw [ite_eq_left hk, Set.indicator_of_mem hk]; simp
        · rw [ite_eq_right hk, Set.indicator_of_notMem hk]; simp
      have hpartE : (((Finset.range (M T)).filter fun b =>
              @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
          ≤ Z_bdry p + (((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b).card : ℝ≥0∞) := by
        have h1 : (((Finset.range (M T)).filter fun b =>
                @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
            ≤ ((A + N_pos p : ℕ) : ℝ≥0∞)
              + (((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b).card : ℝ≥0∞) := by
          exact_mod_cast hpart
        exact h1.trans (add_le_add (hZ_bdry_ge p) le_rfl)
      refine hpartE.trans ?_
      have hofR := ENNReal.ofReal_le_ofReal hint_real
      have h1_nn : 0 ≤ min ((c_M + C_M) * T) (backlog (X p) 0 / δ) :=
        le_min (by positivity) (div_nonneg (backlog_nonneg _ _) hδ.le)
      have h2_nn : 0 ≤ (X p U_hi - X p 0) / δ :=
        div_nonneg (sub_nonneg.mpr ((switchedCox_monotone ..) hU_nn)) hδ.le
      have h3_nn : 0 ≤ (((2 * h + 1 : ℕ) : ℝ) * 2)
          * (((Finset.range (K + 1)).filter fun k : ℕ =>
              X p (0 + (k : ℝ) * δ) < X p (0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ) := by positivity
      have hminE : ENNReal.ofReal (min ((c_M + C_M) * T) (backlog (X p) 0 / δ))
          = min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p) :=
        Monotone.map_min (fun _ _ hle => ENNReal.ofReal_le_ofReal hle)
      rw [ENNReal.ofReal_add (by positivity) h3_nn,
        ENNReal.ofReal_add (by positivity) (by norm_num : (0 : ℝ) ≤ 1),
        ENNReal.ofReal_add h1_nn h2_nn, ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        hsum_ind, hminE] at hofR
      calc Z_bdry p + (((Finset.Ico A B).filter fun b => outBadBias dep knobs r p b).card : ℝ≥0∞)
          ≤ Z_bdry p + (min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p)
              + ENNReal.ofReal ((X p U_hi - X p 0) / δ) + 1
              + ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * 2)
                * ∑ k ∈ Finset.range (K + 1),
                    ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                      (fun _ => (1 : ℝ≥0∞)) p) := add_le_add le_rfl hofR
        _ = _ := by ac_rfl
    -- Integrate `hpt` term-by-term
    have hm_Z : Measurable Z_bdry := by
      have hm_t0' : Measurable fun p : UnifiedSpace H R => t0 p 0 := by
        have h1 := (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r 0
        have heq : (fun p : UnifiedSpace H R => ((unifiedWorld dep p).speaker r).out 0)
            = fun p => t0 p 0 := funext fun p => by dsimp only [t0]; rw [zero_mul]; rfl
        exact heq ▸ h1
      dsimp only [Z_bdry]
      exact ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (continuous_abs.measurable.comp hm_t0')).add measurable_const)
    have hm_min : Measurable fun p : UnifiedSpace H R =>
        min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p) := measurable_const.min hB₀_m
    have hm_inc : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal ((X p U_hi - X p 0) / δ) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_devBiasEp_at dep (some (dep.device r)) U_hi).sub
          (measurable_devBiasEp_at dep (some (dep.device r)) 0)).div_const δ)
    have hm_ind : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
        ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
          (fun _ => (1 : ℝ≥0∞)) p := fun k =>
      measurable_const.indicator (measurableSet_lt
        (measurable_devBiasEp_at dep (some (dep.device r)) _)
        (measurable_devBiasEp_at dep (some (dep.device r)) _))
    have hinc_bd : ∫⁻ p, ENNReal.ofReal ((X p U_hi - X p 0) / δ) ∂unifiedMeasure
        ≤ ENNReal.ofReal (fpDevBiasLoad * U_hi / δ) := by
      have hrew : ∀ p, ENNReal.ofReal ((X p U_hi - X p 0) / δ)
          = ENNReal.ofReal (1 / δ) * ENNReal.ofReal (X p U_hi - X p 0) := fun p => by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h1 := (unified_devBiasEp_inc_and_jump_le dep (some (dep.device r)) hU_nn).1
      rw [sub_zero] at h1
      refine (mul_le_mul_of_nonneg_left h1 zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hjmp_bd : ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * 2)
          * ∫⁻ p, ∑ k ∈ Finset.range (K + 1),
              ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
        ≤ ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * (2 * fpDevBiasRate * (U_hi + 2 * δ))) := by
      rw [lintegral_finset_sum_meas_out unifiedMeasure _ _ fun k _ => hm_ind k]
      have hterm : ∀ k ∈ Finset.range (K + 1),
          ∫⁻ p, ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
              (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
            ≤ ENNReal.ofReal (fpDevBiasRate * δ) := fun k _ => by
        rw [lintegral_indicator_const (measurableSet_lt
          (measurable_devBiasEp_at dep (some (dep.device r)) _)
          (measurable_devBiasEp_at dep (some (dep.device r)) _)), one_mul]
        have hstep_k : (0 : ℝ) + (k : ℝ) * δ ≤ 0 + ((k + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
        have hbd := (unified_devBiasEp_inc_and_jump_le dep (some (dep.device r)) hstep_k).2
        refine hbd.trans_eq (congrArg ENNReal.ofReal ?_); push_cast; ring
      calc _ ≤ ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * 2)
                * ∑ _k ∈ Finset.range (K + 1), ENNReal.ofReal (fpDevBiasRate * δ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le
        _ = ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * (2 * fpDevBiasRate * (((K + 1 : ℕ) : ℝ) * δ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
        _ ≤ ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * (2 * fpDevBiasRate * (U_hi + 2 * δ))) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hK1_mul (mul_nonneg (by norm_num) fpDevBiasRate_nonneg))
                (Nat.cast_nonneg _))
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (f := fun p => Z_bdry p + min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p)
          + ENNReal.ofReal ((X p U_hi - X p 0) / δ) + 1)
          (((hm_Z.add hm_min).add hm_inc).add measurable_const),
      lintegral_add_left (f := fun p => Z_bdry p + min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p)
          + ENNReal.ofReal ((X p U_hi - X p 0) / δ)) ((hm_Z.add hm_min).add hm_inc),
      lintegral_add_left (f := fun p => Z_bdry p + min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p))
          (hm_Z.add hm_min),
      lintegral_add_left (f := Z_bdry) hm_Z,
      lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hadd_tail : (∫⁻ p, ENNReal.ofReal ((X p U_hi - X p 0) / δ) ∂unifiedMeasure)
          + 1
          + ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * 2)
            * ∫⁻ p, ∑ k ∈ Finset.range (K + 1),
                ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                  (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
        ≤ ENNReal.ofReal (fpDevBiasLoad * U_hi / δ + 1
            + ((2 * h + 1 : ℕ) : ℝ) * (2 * fpDevBiasRate * (U_hi + 2 * δ))) := by
      have h1 := add_le_add (add_le_add hinc_bd (le_of_eq ENNReal.ofReal_one.symm)) hjmp_bd
      refine h1.trans_eq ?_
      have hfl := fpDevBiasLoad_nonneg
      have hfr := fpDevBiasRate_nonneg
      rw [← ENNReal.ofReal_add (by positivity) (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    calc (∫⁻ p, Z_bdry p ∂unifiedMeasure)
            + (∫⁻ p, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p) ∂unifiedMeasure)
            + (∫⁻ p, ENNReal.ofReal ((X p U_hi - X p 0) / δ) ∂unifiedMeasure)
            + 1
            + ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * 2)
              * ∫⁻ p, ∑ k ∈ Finset.range (K + 1),
                  ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                    (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
        = (∫⁻ p, Z_bdry p ∂unifiedMeasure)
            + (∫⁻ p, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p) ∂unifiedMeasure)
            + ((∫⁻ p, ENNReal.ofReal ((X p U_hi - X p 0) / δ) ∂unifiedMeasure)
              + 1
              + ENNReal.ofReal (((2 * h + 1 : ℕ) : ℝ) * 2)
                * ∫⁻ p, ∑ k ∈ Finset.range (K + 1),
                    ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                      (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure) := by ac_rfl
      _ ≤ _ := add_le_add le_rfl hadd_tail
  -- Take `longRun` of the count, then multiply by `ofReal blkDur`!
  have hrew_mul : (fun T : Time => ∫⁻ p : UnifiedSpace H R,
        (((Finset.range (M T)).filter fun b =>
          @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
        * ENNReal.ofReal blkDur ∂unifiedMeasure)
      = fun T => ENNReal.ofReal blkDur * ∫⁻ p : UnifiedSpace H R,
        (((Finset.range (M T)).filter fun b =>
          @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
        ∂unifiedMeasure := funext fun T => by
    simp_rw [mul_comm _ (ENNReal.ofReal blkDur)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hrew_mul]
  refine (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans ?_
  let F0 : Time → ℝ≥0∞ := fun _ => ∫⁻ p, Z_bdry p ∂unifiedMeasure
  let F1 : Time → ℝ≥0∞ := fun T => ∫⁻ p, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ p) ∂unifiedMeasure
  let F2 : Time → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (fpDevBiasLoad * (Real.exp (2 * maxClockLogRate) * T + C_hi) / δ + 1
      + ((2 * h + 1 : ℕ) : ℝ) * (2 * fpDevBiasRate
        * (Real.exp (2 * maxClockLogRate) * T + C_hi + 2 * δ)))
  have hF0 : longRun F0 ≤ 0 := longRun_const_eq_zero_out hZ_int_lt_top.ne
  have hF1 : longRun F1 = 0 := longRun_min_linear_finite_eq_zero hB₀_m hB₀_fin (by positivity)
  have hF2 : longRun F2 ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate)
      * (fpDevBiasLoad / δ + 2 * ((2 * h + 1 : ℕ) : ℝ) * fpDevBiasRate)) := by
    have hrew : F2 = fun T : Time => ENNReal.ofReal
        ((Real.exp (2 * maxClockLogRate)
            * (fpDevBiasLoad / δ + 2 * ((2 * h + 1 : ℕ) : ℝ) * fpDevBiasRate)) * T
          + (fpDevBiasLoad * C_hi / δ + 1
            + ((2 * h + 1 : ℕ) : ℝ) * (2 * fpDevBiasRate * (C_hi + 2 * δ)))) := by
      funext T; dsimp only [F2]; congr 1; ring
    rw [hrew]
    exact longRun_ofReal_linear_add_const_le_out _ _
  have hcnt_lr : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (((Finset.range (M T)).filter fun b =>
          @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate)
          * (fpDevBiasLoad / δ + 2 * ((2 * h + 1 : ℕ) : ℝ) * fpDevBiasRate)) := by
    have h1 := (longRun_mono_eventually_out hEv).trans
      ((longRun_add_le (fun T => F0 T + F1 T) F2).trans
        (add_le_add ((longRun_add_le F0 F1).trans (add_le_add hF0 hF1.le)) hF2))
    simpa only [zero_add] using h1
  refine (mul_le_mul_of_nonneg_left hcnt_lr zero_le).trans ?_
  rw [← ENNReal.ofReal_mul hbd_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv : blkDur / δ = Real.exp maxClockLogRate := by
    dsimp only [δ]; rw [mul_comm (Real.exp (-maxClockLogRate)), div_mul_eq_div_div,
      div_self hbd_pos.ne', one_div, Real.exp_neg, inv_inv]
  have hrew1 : blkDur * (Real.exp (2 * maxClockLogRate)
        * (fpDevBiasLoad / δ + 2 * ((2 * h + 1 : ℕ) : ℝ) * fpDevBiasRate))
      = Real.exp (2 * maxClockLogRate)
        * (Real.exp maxClockLogRate * fpDevBiasLoad
          + 2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate) := by
    rw [show blkDur * (Real.exp (2 * maxClockLogRate)
          * (fpDevBiasLoad / δ + 2 * ((2 * h + 1 : ℕ) : ℝ) * fpDevBiasRate))
        = Real.exp (2 * maxClockLogRate) * ((blkDur / δ) * fpDevBiasLoad
          + 2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate) by ring, hdiv]
  have h1le : (1 : ℝ) ≤ Real.exp maxClockLogRate :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hexp3 : Real.exp (3 * maxClockLogRate)
      = Real.exp (2 * maxClockLogRate) * Real.exp maxClockLogRate := by
    rw [← Real.exp_add]; congr 1; ring
  have hrate_nn : 0 ≤ 2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate := by
    have := fpDevBiasRate_nonneg; positivity
  have hstep_r : 2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate
      ≤ Real.exp maxClockLogRate * (2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate) :=
    le_mul_of_one_le_left hrate_nn h1le
  have hinner : Real.exp maxClockLogRate * fpDevBiasLoad
        + 2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate
      ≤ Real.exp maxClockLogRate
        * (fpDevBiasLoad + 2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate) := by linarith
  have h3 := mul_le_mul_of_nonneg_left hinner (Real.exp_pos (2 * maxClockLogRate)).le
  calc blkDur * (Real.exp (2 * maxClockLogRate)
          * (fpDevBiasLoad / δ + 2 * ((2 * h + 1 : ℕ) : ℝ) * fpDevBiasRate))
      = Real.exp (2 * maxClockLogRate)
          * (Real.exp maxClockLogRate * fpDevBiasLoad
            + 2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate) := hrew1
    _ ≤ Real.exp (2 * maxClockLogRate)
          * (Real.exp maxClockLogRate
            * (fpDevBiasLoad + 2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate)) := h3
    _ = Real.exp (3 * maxClockLogRate)
          * (fpDevBiasLoad + 2 * ((2 * h + 1 : ℕ) : ℝ) * blkDur * fpDevBiasRate) := by
            rw [hexp3]; ring

end PlaybackDevMoments

/-! ## Section 4: Playback Block-Coverage Converter & Unconditional `longRun` `L²` Bound -/

section PlaybackClosedLoopL2

/-- Deterministic playback-block horizon `M_out(T)` covering every played sample `k0` that can
cover a captured frame `n` with `capture n < T`, up to the `T`-independent startup shift `B_start`. -/
def outBlockHorizon [DecidableEq H] (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (T : Time) : ℕ :=
  let cfg := AlgConfig.ofDeployment dep
  let L_hard := tightSpeakerHardLatencyCap dep r knobs
  Nat.ceil (Real.exp maxClockLogRate * (T + L_hard + Real.exp maxClockLogRate / dep.rate)
    / cfg.outBlockDur r) + 2

/-- `T`-independent random startup-block shift compensating negative `outAt r 0`. -/
def outStartBlockShift (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) : ℕ :=
  let cfg := AlgConfig.ofDeployment dep
  Nat.ceil (Real.exp maxClockLogRate
    * max 0 (-PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0)
    / cfg.outBlockDur r)

/-- **Generic deterministic playback block-coverage converter (`accruedFrames_max_k0_le_sum_outBlocks`):**
for ANY nonnegative block-indexed function `F : ℕ → ℝ≥0∞`, converts the `accruedFrames` integral
of `max (F (k0 / L)) (F ((k0 + 1) / L))` (where `k0 = Nat.find hcov`) into a sum over playback
blocks `b < outBlockHorizon T + outStartBlockShift p + 1` with overhead
`outBlockCovFactor dep knobs r ≈ 1.009` (ZERO factor-of-2 boundary blowup!). -/
theorem accruedFrames_max_k0_le_sum_outBlocks [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (r : Fin R) (p : UnifiedSpace H R) (F : ℕ → ℝ≥0∞) {T : Time} (_hT : 0 ≤ T) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let L := cfg.outBlock r
    let fFrame : ℕ → ℝ≥0∞ := fun n =>
      @dite ℝ≥0∞ (∃ k, Covers (σ.plays w lookahead r) k n) (Classical.propDecidable _)
        (fun hcov =>
          let k0 := @Nat.find _ (Classical.decPred _) hcov
          max (F (k0 / L)) (F ((k0 + 1) / L)))
        (fun _ => 0)
    w.accruedFrames fFrame T
      ≤ ENNReal.ofReal (outBlockCovFactor dep knobs r * cfg.outBlockDur r)
        * ∑ b ∈ Finset.range (outBlockHorizon dep knobs r T + outStartBlockShift dep r p + 1), F b := by
  classical
  intro σ w cfg L fFrame
  have hob_eq : L = dep.devBlockSize (some (dep.device r)) := outBlock_eq dep r
  have hL_pos : 0 < L := hob_eq ▸ dep.devBlockSize_pos (some (dep.device r))
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hbd_pos : 0 < cfg.outBlockDur r := outBlockDur_pos dep r
  -- Step 1: Finite capture-frame horizon `N_cap`
  set N_cap : ℕ := Nat.ceil (Real.exp maxClockLogRate * T * dep.rate) + 1
  have hcap_ge : ∀ n : ℕ, N_cap ≤ n → T ≤ w.source.capture n := fun n hn => by
    have h1 := (unifiedWorld_capture_sub_bounds dep p (Nat.zero_le n)).1
    have h0 : w.source.capture 0 = 0 := by
      change PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep 0 = 0
      unfold PathSample.captureAt PathSample.devTimeOf
      rw [Nat.cast_zero, zero_div, add_zero]
      have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep none
      have hbd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep none
      have hsurj := clockAdvance_surjective hcont
        (clockAdvance_tendsto_atTop_of_bdd hcont hbd)
        (clockAdvance_tendsto_atBot_of_bdd hcont hbd)
      exact (clockAdvance_strictMono hcont).injective (clockAdvance_clockAdvanceTime hsurj _)
    rw [h0, sub_zero, Nat.cast_zero, sub_zero] at h1
    have hceil : Real.exp maxClockLogRate * T * dep.rate ≤ (n : ℝ) := by
      have hle : Nat.ceil (Real.exp maxClockLogRate * T * dep.rate) ≤ n := by
        dsimp only [N_cap] at hn; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
    have hdiv := div_le_div_of_nonneg_right hceil dep.rate_pos.le
    rw [mul_div_cancel_right₀ _ dep.rate_pos.ne'] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (-maxClockLogRate)).le
    have hprod : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
      rw [← Real.exp_add]; simp
    rw [← mul_assoc, hprod, one_mul] at hmul
    exact hmul.trans h1
  set S_T : Finset ℕ := (Finset.range N_cap).filter fun n =>
    w.source.capture n < T ∧ ∃ k, Covers (σ.plays w lookahead r) k n
  -- Step 2: Collapse `tsum` to finite sum over `S_T` and bound frame duration `≤ exp κ / dep.rate`
  have htsum_le : w.accruedFrames fFrame T
      ≤ ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ∑ n ∈ S_T, fFrame n := by
    unfold World.accruedFrames
    have hsupp : ∀ n : ℕ, n ∉ S_T →
        (if w.source.capture n < T then
          fFrame n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) = 0 := by
      intro n hn
      by_cases hlt : w.source.capture n < T
      · rw [ite_eq_left hlt]
        have hncov : ¬ ∃ k, Covers (σ.plays w lookahead r) k n := by
          intro hcov
          have hltN : n < N_cap := by
            by_contra hge
            exact not_lt.mpr (hcap_ge n (not_lt.mp hge)) hlt
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN, hlt, hcov⟩)
        have hf0 : fFrame n = 0 := by dsimp only [fFrame]; exact dite_eq_right hncov
        rw [hf0, zero_mul]
      · exact ite_eq_right hlt
    rw [tsum_eq_sum hsupp, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨_, hlt, _⟩ := Finset.mem_filter.mp hn
    rw [ite_eq_left hlt, mul_comm (ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate))]
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hs := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
    have hcast : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    rw [hcast, mul_one_div] at hs
    exact hs
  -- Step 3: For every `n ∈ S_T`, `k0 / L < outBlockHorizon T + outStartBlockShift p`
  set M_tot : ℕ := outBlockHorizon dep knobs r T + outStartBlockShift dep r p
  have hk0_lt : ∀ n ∈ S_T, ∀ (hcov : ∃ k, Covers (σ.plays w lookahead r) k n),
      @Nat.find _ (Classical.decPred _) hcov / L < M_tot := by
    intro n hn hcov
    obtain ⟨_, hcap_lt, _⟩ := Finset.mem_filter.mp hn
    set k0 := @Nat.find _ (Classical.decPred _) hcov
    obtain ⟨x0, _, hxk0, _, _, _, hx0n, _⟩ := @Nat.find_spec _ (Classical.decPred _) hcov
    have hlag := unifiedTightSolution_played_sample_lag_le dep lookahead c hk p r hxk0 hx0n
    set L_hard := tightSpeakerHardLatencyCap dep r knobs
    have hout_lt : (w.speaker r).out k0 < T + L_hard + Real.exp maxClockLogRate / dep.rate := by
      have hr := dep.rate_pos
      have : 0 < Real.exp maxClockLogRate / dep.rate := by positivity
      linarith
    set b0 := k0 / L
    have hble : b0 * L ≤ k0 := Nat.div_mul_le_self k0 L
    have hout_b0_lt : (w.speaker r).out (b0 * L) < T + L_hard + Real.exp maxClockLogRate / dep.rate :=
      lt_of_le_of_lt ((w.speaker r).out_strictMono.monotone hble) hout_lt
    have hsub := (unifiedWorld_out_sub_bounds dep p r (Nat.zero_le (b0 * L))).1
    have hcast : (((b0 * L : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / dep.rate = (b0 : ℝ) * cfg.outBlockDur r := by
      unfold AlgConfig.outBlockDur; push_cast
      change ((b0 : ℝ) * (L : ℝ) - 0) / dep.rate = (b0 : ℝ) * ((L : ℝ) / dep.rate)
      ring
    rw [hcast] at hsub
    have h0eq : (w.speaker r).out 0
        = PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0 := rfl
    have hneg_le : -(w.speaker r).out 0 ≤ max 0 (-(w.speaker r).out 0) := le_max_right _ _
    have hprod : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have hb0_bd : (b0 : ℝ) * cfg.outBlockDur r
        < Real.exp maxClockLogRate * (T + L_hard + Real.exp maxClockLogRate / dep.rate)
          + Real.exp maxClockLogRate * max 0 (-(w.speaker r).out 0) := by
      have h1 : Real.exp (-maxClockLogRate) * ((b0 : ℝ) * cfg.outBlockDur r)
          < (T + L_hard + Real.exp maxClockLogRate / dep.rate) + max 0 (-(w.speaker r).out 0) := by
        linarith
      have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos maxClockLogRate)
      rw [← mul_assoc, hprod, one_mul, mul_add] at h2
      exact h2
    have hb0_div : (b0 : ℝ)
        < Real.exp maxClockLogRate * (T + L_hard + Real.exp maxClockLogRate / dep.rate) / cfg.outBlockDur r
          + Real.exp maxClockLogRate * max 0 (-(w.speaker r).out 0) / cfg.outBlockDur r := by
      rw [← add_div]; exact (lt_div_iff₀ hbd_pos).mpr hb0_bd
    have hM_ge : Real.exp maxClockLogRate * (T + L_hard + Real.exp maxClockLogRate / dep.rate)
            / cfg.outBlockDur r
          + Real.exp maxClockLogRate * max 0 (-(w.speaker r).out 0) / cfg.outBlockDur r
        ≤ (M_tot : ℝ) := by
      dsimp only [M_tot, outBlockHorizon, outStartBlockShift]; push_cast
      rw [h0eq]
      have h1 := Nat.le_ceil (Real.exp maxClockLogRate
        * (T + L_hard + Real.exp maxClockLogRate / dep.rate) / cfg.outBlockDur r)
      have h2 := Nat.le_ceil (Real.exp maxClockLogRate
        * max 0 (-PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0) / cfg.outBlockDur r)
      linarith
    have hb0_ltR : (b0 : ℝ) < (M_tot : ℝ) := lt_of_lt_of_le hb0_div hM_ge
    exact_mod_cast hb0_ltR
  -- Step 4: Group `∑ n ∈ S_T, fFrame n` by `b0 = k0 / L` and apply `card_covered_in_block_le`!
  have hstep_adj : ∀ {k : ℕ} {x y : ℝ},
      σ.plays w lookahead r k = some x → σ.plays w lookahead r (k + 1) = some y →
      0 < y - x ∧ y - x ≤ 1 + knobs.speedBound := fun {k x y} hx hy => by
    have hadj := unifiedTightSolution_adj_step dep lookahead c knobs hk.speedBound_nonneg w lookahead r hx hy
    have hu1 : knobs.speedBound < 1 := hk.speedBound_lt_one
    rw [abs_le] at hadj
    exact ⟨by linarith, by linarith⟩
  have hsum_ST : ∑ n ∈ S_T, fFrame n
      ≤ ENNReal.ofReal ((L : ℝ) * (1 + knobs.speedBound) + 3 + knobs.speedBound)
        * ∑ b ∈ Finset.range (M_tot + 1), F b := by
    let idxOf : ℕ → ℕ := fun n =>
      @dite ℕ (∃ k, Covers (σ.plays w lookahead r) k n) (Classical.propDecidable _)
        (fun hcov => @Nat.find _ (Classical.decPred _) hcov) (fun _ => 0)
    -- Pointwise split: `fFrame n ≤ F (idxOf n / L) + (if idxOf n % L = L - 1 then F (idxOf n / L + 1) else 0)`
    have hpt_f : ∀ n ∈ S_T, fFrame n
        ≤ F (idxOf n / L)
          + (if idxOf n % L = L - 1 then F (idxOf n / L + 1) else 0) := fun n hn => by
      obtain ⟨_, _, hcov⟩ := Finset.mem_filter.mp hn
      have hff : fFrame n = max (F (@Nat.find _ (Classical.decPred _) hcov / L))
          (F ((@Nat.find _ (Classical.decPred _) hcov + 1) / L)) := by
        dsimp only [fFrame]; exact dite_eq_left hcov
      have hidx : idxOf n = @Nat.find _ (Classical.decPred _) hcov := by
        dsimp only [idxOf]; exact dite_eq_left hcov
      rw [hff, hidx]
      set k0 := @Nat.find _ (Classical.decPred _) hcov
      by_cases hbdry : k0 % L = L - 1
      · rw [ite_eq_left hbdry]
        have hdiv : (k0 + 1) / L = k0 / L + 1 := by
          have ha := Nat.div_add_mod k0 L
          have hm := Nat.mod_lt k0 hL_pos
          have heq : k0 + 1 = L * (k0 / L + 1) := by rw [mul_add, mul_one]; omega
          rw [heq, Nat.mul_div_right _ hL_pos]
        rw [hdiv]; exact max_le (le_add_right le_rfl) (le_add_left le_rfl)
      · rw [ite_eq_right hbdry, add_zero]
        have hdiv : (k0 + 1) / L = k0 / L := by
          have ha := Nat.div_add_mod k0 L
          have hm := Nat.mod_lt k0 hL_pos
          have heq : k0 + 1 = (k0 % L + 1) + L * (k0 / L) := by omega
          rw [heq, Nat.add_mul_div_left _ _ hL_pos, Nat.div_eq_of_lt (by omega), zero_add]
        rw [hdiv, max_self]
    refine (Finset.sum_le_sum hpt_f).trans ?_
    rw [Finset.sum_add_distrib]
    -- Part A: `∑ n ∈ S_T, F (idxOf n / L) ≤ ofReal (L * (1 + u) + 1) * ∑ b < M_tot, F b`
    have hPartA : ∑ n ∈ S_T, F (idxOf n / L)
        ≤ ENNReal.ofReal ((L : ℝ) * (1 + knobs.speedBound) + 1)
          * ∑ b ∈ Finset.range M_tot, F b := by
      have hmaps : ∀ n ∈ S_T, idxOf n / L ∈ Finset.range M_tot := fun n hn => by
        obtain ⟨_, _, hcov⟩ := Finset.mem_filter.mp hn
        dsimp only [idxOf]; rw [dite_eq_left hcov]
        exact Finset.mem_range.mpr (hk0_lt n hn hcov)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have hfiber_eq : ∑ n ∈ S_T.filter (fun n => idxOf n / L = b), F (idxOf n / L)
          = ((S_T.filter (fun n => idxOf n / L = b)).card : ℝ≥0∞) * F b := by
        rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [hfiber_eq]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      refine card_covered_in_block_le (plays := σ.plays w lookahead r) hk.speedBound_nonneg
        hstep_adj (b * L) L _ fun n hn => ?_
      obtain ⟨hnS, hdiv_eq⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, _, hcov⟩ := Finset.mem_filter.mp hnS
      dsimp only [idxOf] at hdiv_eq; rw [dite_eq_left hcov] at hdiv_eq
      set k0 := @Nat.find _ (Classical.decPred _) hcov
      obtain ⟨x0, y0, hx0, hy0, _, _, hx0n, hny0⟩ := @Nat.find_spec _ (Classical.decPred _) hcov
      change σ.plays w lookahead r k0 = some x0 at hx0
      change σ.plays w lookahead r (k0 + 1) = some y0 at hy0
      have hk0_lo : b * L ≤ k0 := by rw [← hdiv_eq]; exact Nat.div_mul_le_self k0 L
      have hk0_hi : k0 < b * L + L := by
        have ha := Nat.div_add_mod k0 L
        have hm := Nat.mod_lt k0 hL_pos
        rw [mul_comm, hdiv_eq] at ha; omega
      exact ⟨k0, Finset.mem_Ico.mpr ⟨hk0_lo, hk0_hi⟩, x0, y0, hx0, hy0, hx0n, hny0⟩
    -- Part B: `∑ n ∈ S_T, (if idxOf n % L = L - 1 then F (idxOf n / L + 1) else 0)`
    -- `≤ ofReal (2 + u) * ∑ b < M_tot, F (b + 1)`
    have hPartB : ∑ n ∈ S_T, (if idxOf n % L = L - 1 then F (idxOf n / L + 1) else 0)
        ≤ ENNReal.ofReal (2 + knobs.speedBound) * ∑ b ∈ Finset.range M_tot, F (b + 1) := by
      set S_bdry := S_T.filter fun n => idxOf n % L = L - 1
      rw [← Finset.sum_filter]
      have hmaps : ∀ n ∈ S_bdry, idxOf n / L ∈ Finset.range M_tot := fun n hn => by
        have hnS := (Finset.mem_filter.mp hn).1
        obtain ⟨_, _, hcov⟩ := Finset.mem_filter.mp hnS
        dsimp only [idxOf]; rw [dite_eq_left hcov]
        exact Finset.mem_range.mpr (hk0_lt n hnS hcov)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have hfiber_eq : ∑ n ∈ S_bdry.filter (fun n => idxOf n / L = b), F (idxOf n / L + 1)
          = ((S_bdry.filter (fun n => idxOf n / L = b)).card : ℝ≥0∞) * F (b + 1) := by
        rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [hfiber_eq]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := card_covered_in_block_le (plays := σ.plays w lookahead r) hk.speedBound_nonneg
        hstep_adj (b * L + (L - 1)) 1 (S_bdry.filter (fun n => idxOf n / L = b)) fun n hn => by
        obtain ⟨hnB, hdiv_eq⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnS, hmod_eq⟩ := Finset.mem_filter.mp hnB
        obtain ⟨_, _, hcov⟩ := Finset.mem_filter.mp hnS
        dsimp only [idxOf] at hdiv_eq hmod_eq; rw [dite_eq_left hcov] at hdiv_eq hmod_eq
        set k0 := @Nat.find _ (Classical.decPred _) hcov
        obtain ⟨x0, y0, hx0, hy0, _, _, hx0n, hny0⟩ := @Nat.find_spec _ (Classical.decPred _) hcov
        change σ.plays w lookahead r k0 = some x0 at hx0
        change σ.plays w lookahead r (k0 + 1) = some y0 at hy0
        have hk0_eq : k0 = b * L + (L - 1) := by
          have ha := Nat.div_add_mod k0 L
          rw [mul_comm, hdiv_eq, hmod_eq] at ha; omega
        exact ⟨k0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, x0, y0, hx0, hy0, hx0n, hny0⟩
      simpa only [Nat.cast_one, one_mul, show (1 : ℝ) + knobs.speedBound + 1 = 2 + knobs.speedBound by ring]
        using h1
    have hsum1 : ∑ b ∈ Finset.range M_tot, F b ≤ ∑ b ∈ Finset.range (M_tot + 1), F b := by
      rw [Finset.sum_range_succ]; exact le_add_right le_rfl
    have hsum2 : ∑ b ∈ Finset.range M_tot, F (b + 1) ≤ ∑ b ∈ Finset.range (M_tot + 1), F b := by
      rw [Finset.sum_range_succ']; exact le_add_right le_rfl
    have hA' := hPartA.trans (mul_le_mul_of_nonneg_left hsum1 zero_le)
    have hB' := hPartB.trans (mul_le_mul_of_nonneg_left hsum2 zero_le)
    refine (add_le_add hA' hB').trans_eq ?_
    have hu := hk.speedBound_nonneg
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  refine htsum_le.trans ((mul_le_mul_of_nonneg_left hsum_ST zero_le).trans_eq ?_)
  have hu := hk.speedBound_nonneg
  have hr := dep.rate_pos
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold outBlockCovFactor AlgConfig.outBlockDur
  change (Real.exp maxClockLogRate / dep.rate)
      * ((L : ℝ) * (1 + knobs.speedBound) + 3 + knobs.speedBound)
    = Real.exp maxClockLogRate
      * (1 + knobs.speedBound + (3 + knobs.speedBound) / (L : ℝ)) * ((L : ℝ) / dep.rate)
  field_simp [hL_posR.ne', dep.rate_pos.ne']
  ring

/-- **Unconditional 100%-parametric `longRun` `L²` bound on playback device timestamp error
(`unifiedTightSolution_outDev_longRun_sq_le`):**
`longRun (fun T => ∫⁻ p, accruedFrames (fun n => ofReal ((speakerOutDevErrFrame n)^2)) T) ≤ ofReal (fpOutDevL2Sq dep knobs r)`. -/
theorem unifiedTightSolution_outDev_longRun_sq_le [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (r : Fin R) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal ((speakerOutDevErrFrame dep lookahead c knobs r p n) ^ 2)) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (fpOutDevL2Sq dep knobs r) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set cfg := AlgConfig.ofDeployment dep
  set h := knobs.devWinHalf
  set L := cfg.outBlock r
  set blkDur := cfg.outBlockDur r
  have hbd_pos : 0 < blkDur := outBlockDur_pos dep r
  set L_win : ℕ := 2 * h + 1
  set W_out : ℝ := Real.exp maxClockLogRate * ((2 * h : ℕ) : ℝ) * blkDur
  set C_bad : ℝ := outBadCap dep knobs r
  have hCbad_nn : 0 ≤ C_bad := outBadCap_nonneg dep hk r
  set covF : ℝ := outBlockCovFactor dep knobs r
  have hcov_nn : 0 ≤ covF := outBlockCovFactor_nonneg dep hk r
  set cleanRms : ℝ :=
    Real.sqrt fpDevQErrSq
    + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6) ^ (1 / 3 : ℝ))
    + outPBiasBacklogCap dep knobs r * Real.sqrt (fpDevPBiasSq * (1 + fpHostSwRateMean * W_out))
    + Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * blkDur
        * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
  set outProb : ℝ := fpDevOutCountTail (2 * h + 1) (h + 1) (min (h + 1) 18)
  set biasProb : ℝ := Real.exp (3 * maxClockLogRate)
    * (fpDevBiasLoad + 2 * (L_win : ℝ) * blkDur * fpDevBiasRate)
  set M : Time → ℕ := outBlockHorizon dep knobs r
  -- Quadrature split of `(outDevErrAt b)^2` into `g1 p b + g2 p b`
  let g1 : UnifiedSpace H R → ℕ → ℝ≥0∞ := fun p b =>
    ENNReal.ofReal ((outCleanEnv dep knobs r p b) ^ 2)
      + (if b < 2 * h then ENNReal.ofReal (C_bad ^ 2) else 0)
      + ({p' : UnifiedSpace H R | outBadOut dep knobs r p' b}).indicator
          (fun _ => ENNReal.ofReal (C_bad ^ 2)) p
  let g2 : UnifiedSpace H R → ℕ → ℝ≥0∞ := fun p b =>
    ({p' : UnifiedSpace H R | outBadBias dep knobs r p' b}).indicator
      (fun _ => ENNReal.ofReal (C_bad ^ 2)) p
  have hg1_m : ∀ b, Measurable fun p => g1 p b := fun b =>
    ((ENNReal.measurable_ofReal.comp ((measurable_outCleanEnv dep knobs r b).pow_const 2)).add
      measurable_const).add (measurable_const.indicator (measurableSet_outBadOut dep knobs r b))
  have hpt_sq : ∀ p b, ENNReal.ofReal ((outDevErrAt dep knobs r p b) ^ 2) ≤ g1 p b + g2 p b := fun p b => by
    unfold outDevErrAt
    by_cases hbad : b < 2 * h ∨ outBadOut dep knobs r p b ∨ outBadBias dep knobs r p b
    · rw [ite_eq_left hbad]
      rcases hbad with hlt | hout | hbi
      · dsimp only [g1, g2]; rw [ite_eq_left hlt]
        exact le_trans (le_add_left le_rfl) (le_trans (le_add_right le_rfl) (le_add_right le_rfl))
      · dsimp only [g1, g2]; rw [Set.indicator_of_mem hout]
        exact le_trans (le_add_left le_rfl) (le_add_right le_rfl)
      · have hbi' : g2 p b = ENNReal.ofReal (C_bad ^ 2) := Set.indicator_of_mem hbi _
        rw [hbi']; exact le_add_left le_rfl
    · rw [ite_eq_right hbad]; dsimp only [g1, g2]
      have hmin_sq : (min C_bad (outCleanEnv dep knobs r p b)) ^ 2
          ≤ (outCleanEnv dep knobs r p b) ^ 2 := by
        have hnn : 0 ≤ min C_bad (outCleanEnv dep knobs r p b) :=
          le_min hCbad_nn (outCleanEnv_nonneg dep knobs r p b)
        exact pow_le_pow_left₀ hnn (min_le_right _ _) 2
      exact (ENNReal.ofReal_le_ofReal hmin_sq).trans
        (le_trans (le_add_right le_rfl) (le_trans (le_add_right le_rfl) (le_add_right le_rfl)))
  -- Pointwise domination of `speakerOutDevErrFrame n ^ 2` by `max_k0 (ofReal ((outDevErrAt b)^2))`
  have hframe_le : ∀ p n,
      ENNReal.ofReal ((speakerOutDevErrFrame dep lookahead c knobs r p n) ^ 2)
        ≤ @dite ℝ≥0∞ (∃ k, Covers (σ.plays (unifiedWorld dep p) lookahead r) k n)
            (Classical.propDecidable _)
            (fun hcov =>
              let k0 := @Nat.find _ (Classical.decPred _) hcov
              max (ENNReal.ofReal ((outDevErrAt dep knobs r p (k0 / L)) ^ 2))
                  (ENNReal.ofReal ((outDevErrAt dep knobs r p ((k0 + 1) / L)) ^ 2)))
            (fun _ => 0) := fun p n => by
    unfold speakerOutDevErrFrame; dsimp only
    by_cases hcov : ∃ k, Covers (σ.plays (unifiedWorld dep p) lookahead r) k n
    · rw [dite_eq_left hcov, dite_eq_left hcov]
      set k0 := @Nat.find _ (Classical.decPred _) hcov
      have hnn1 := outDevErrAt_nonneg dep hk r p (k0 / L)
      have hnn2 := outDevErrAt_nonneg dep hk r p ((k0 + 1) / L)
      rcases le_total (outDevErrAt dep knobs r p (k0 / L))
          (outDevErrAt dep knobs r p ((k0 + 1) / L)) with hle | hle
      · rw [max_eq_right hle]; exact le_max_right _ _
      · rw [max_eq_left hle]; exact le_max_left _ _
    · rw [dite_eq_right hcov, dite_eq_right hcov]; simp
  -- Bound `outStartBlockShift` by a `T`-independent `L¹` envelope `Z_start`
  let Z_start : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (covF * blkDur * C_bad ^ 2)
      * ENNReal.ofReal (Real.exp maxClockLogRate / blkDur
          * |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0| + 2)
  have hZ_start_ge : ∀ p,
      ENNReal.ofReal (covF * blkDur)
        * (((outStartBlockShift dep r p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_bad ^ 2))
        ≤ Z_start p := fun p => by
    have h1 : ENNReal.ofReal (covF * blkDur)
          * (((outStartBlockShift dep r p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_bad ^ 2))
        = ENNReal.ofReal (covF * blkDur * C_bad ^ 2)
          * ENNReal.ofReal ((outStartBlockShift dep r p + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (mul_nonneg hcov_nn hbd_pos.le)]; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
    dsimp only [outStartBlockShift]; push_cast
    have hlt := Nat.ceil_lt_add_one (a := Real.exp maxClockLogRate
      * max 0 (-PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0) / blkDur) (by positivity)
    have hm : max 0 (-PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0)
        ≤ |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0| :=
      max_le (abs_nonneg _) (neg_le_abs _)
    have hmul : Real.exp maxClockLogRate
          * max 0 (-PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0) / blkDur
        ≤ Real.exp maxClockLogRate / blkDur
          * |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0| := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    linarith
  have hZ_start_lt_top : ∫⁻ p, Z_start p ∂unifiedMeasure < ⊤ := by
    have hrew : ∀ p, Z_start p
        = ENNReal.ofReal (covF * blkDur * C_bad ^ 2)
          * (ENNReal.ofReal (Real.exp maxClockLogRate / blkDur)
              * ENNReal.ofReal |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0|
            + ENNReal.ofReal 2) := fun p => by
      dsimp only [Z_start]
      congr 1
      rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by positivity)]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm1 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (Real.exp maxClockLogRate / blkDur)
          * ENNReal.ofReal |PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0| :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r 0)))
    rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (outAt_zero_abs_lintegral_lt_top dep r),
       ENNReal.ofReal_lt_top⟩)
  -- Split the integrated `accruedFrames` into `F_start + F_g1 + F_g2` for all `T ≥ 0`
  let F_start : Time → ℝ≥0∞ := fun _ => ∫⁻ p, Z_start p ∂unifiedMeasure
  let F_g1 : Time → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (covF * blkDur) * ∫⁻ p, ∑ b ∈ Finset.range (M T), g1 p b ∂unifiedMeasure
  let F_g2 : Time → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (covF * C_bad ^ 2)
      * ∫⁻ p, (((Finset.range (M T)).filter fun b =>
          @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
        * ENNReal.ofReal blkDur ∂unifiedMeasure
  have hEv_split : ∀ᶠ T : Time in atTop,
      (∫⁻ p, (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal ((speakerOutDevErrFrame dep lookahead c knobs r p n) ^ 2)) T
        ∂unifiedMeasure)
        ≤ F_start T + F_g1 T + F_g2 T := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    have hpt : ∀ p, (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal ((speakerOutDevErrFrame dep lookahead c knobs r p n) ^ 2)) T
        ≤ Z_start p
          + ENNReal.ofReal (covF * blkDur) * ∑ b ∈ Finset.range (M T), g1 p b
          + ENNReal.ofReal (covF * C_bad ^ 2)
            * ((((Finset.range (M T)).filter fun b =>
                @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
              * ENNReal.ofReal blkDur) := fun p => by
      have h1 : (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal ((speakerOutDevErrFrame dep lookahead c knobs r p n) ^ 2)) T
          ≤ (unifiedWorld dep p).accruedFrames
            (fun n => @dite ℝ≥0∞ (∃ k, Covers (σ.plays (unifiedWorld dep p) lookahead r) k n)
              (Classical.propDecidable _)
              (fun hcov =>
                let k0 := @Nat.find _ (Classical.decPred _) hcov
                max (ENNReal.ofReal ((outDevErrAt dep knobs r p (k0 / L)) ^ 2))
                    (ENNReal.ofReal ((outDevErrAt dep knobs r p ((k0 + 1) / L)) ^ 2)))
              (fun _ => 0)) T := by
        unfold World.accruedFrames
        refine tsum_le_tsum fun n => ?_
        by_cases hlt : (unifiedWorld dep p).source.capture n < T
        · rw [ite_eq_left hlt, ite_eq_left hlt]
          exact mul_le_mul_of_nonneg_right (hframe_le p n) zero_le
        · rw [ite_eq_right hlt, ite_eq_right hlt]
      have h2 := h1.trans (accruedFrames_max_k0_le_sum_outBlocks dep lookahead c hk r p
        (fun b => ENNReal.ofReal ((outDevErrAt dep knobs r p b) ^ 2)) hT)
      -- Split `range (M T + (outStartBlockShift + 1))` into `range (M T)` + tail of length `outStartBlockShift + 1`
      have hsum_split : ∑ b ∈ Finset.range (M T + outStartBlockShift dep r p + 1),
            ENNReal.ofReal ((outDevErrAt dep knobs r p b) ^ 2)
          ≤ (∑ b ∈ Finset.range (M T), g1 p b)
            + (∑ b ∈ Finset.range (M T), g2 p b)
            + ((outStartBlockShift dep r p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_bad ^ 2) := by
        rw [add_assoc, Finset.sum_range_add]
        have hhead : ∑ b ∈ Finset.range (M T), ENNReal.ofReal ((outDevErrAt dep knobs r p b) ^ 2)
            ≤ (∑ b ∈ Finset.range (M T), g1 p b) + (∑ b ∈ Finset.range (M T), g2 p b) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun b _ => hpt_sq p b
        have htail : ∑ i ∈ Finset.range (outStartBlockShift dep r p + 1),
              ENNReal.ofReal ((outDevErrAt dep knobs r p (M T + i)) ^ 2)
            ≤ ((outStartBlockShift dep r p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_bad ^ 2) := by
          have hper : ∀ i ∈ Finset.range (outStartBlockShift dep r p + 1),
              ENNReal.ofReal ((outDevErrAt dep knobs r p (M T + i)) ^ 2)
                ≤ ENNReal.ofReal (C_bad ^ 2) := fun i _ =>
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (outDevErrAt_nonneg dep hk r p _)
              (outDevErrAt_le_outBadCap dep knobs r p _) 2)
          exact (Finset.sum_le_sum hper).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        exact add_le_add hhead htail
      have hg2_eq : ENNReal.ofReal (covF * blkDur) * ∑ b ∈ Finset.range (M T), g2 p b
          = ENNReal.ofReal (covF * C_bad ^ 2)
            * ((((Finset.range (M T)).filter fun b =>
                @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
              * ENNReal.ofReal blkDur) := by
        rw [ENNReal.ofReal_mul hcov_nn, ENNReal.ofReal_mul hcov_nn, Finset.card_filter,
          Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [g2]
        by_cases hb : outBadBias dep knobs r p b
        · have hd : @decide (outBadBias dep knobs r p b) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hb
          rw [Set.indicator_of_mem hb, hd, ite_eq_left rfl, Nat.cast_one, one_mul]; ring
        · have hd : ¬ (@decide (outBadBias dep knobs r p b) (Classical.propDecidable _) = true) := by
            rw [@decide_eq_true_eq _ (Classical.propDecidable _)]; exact hb
          rw [Set.indicator_of_notMem hb, ite_eq_right hd, Nat.cast_zero, zero_mul, mul_zero, mul_zero]
      refine h2.trans ((mul_le_mul_of_nonneg_left hsum_split zero_le).trans ?_)
      rw [mul_add, mul_add, hg2_eq]
      calc ENNReal.ofReal (covF * blkDur) * (∑ b ∈ Finset.range (M T), g1 p b)
              + ENNReal.ofReal (covF * C_bad ^ 2)
                * ((((Finset.range (M T)).filter fun b =>
                    @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
                  * ENNReal.ofReal blkDur)
              + ENNReal.ofReal (covF * blkDur)
                * (((outStartBlockShift dep r p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_bad ^ 2))
          = ENNReal.ofReal (covF * blkDur)
                * (((outStartBlockShift dep r p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_bad ^ 2))
              + ENNReal.ofReal (covF * blkDur) * (∑ b ∈ Finset.range (M T), g1 p b)
              + ENNReal.ofReal (covF * C_bad ^ 2)
                * ((((Finset.range (M T)).filter fun b =>
                    @decide (outBadBias dep knobs r p b) (Classical.propDecidable _)).card : ℝ≥0∞)
                  * ENNReal.ofReal blkDur) := by ac_rfl
        _ ≤ _ := add_le_add (add_le_add (hZ_start_ge p) le_rfl) le_rfl
    have hm_Z : Measurable Z_start := measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (continuous_abs.measurable.comp
        ((Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r 0))).add
        measurable_const))
    have hm_g1sum : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (covF * blkDur) * ∑ b ∈ Finset.range (M T), g1 p b :=
      measurable_const.mul (Finset.measurable_sum _ fun b _ => hg1_m b)
    refine (lintegral_mono hpt).trans_eq ?_
    dsimp only [F_start, F_g1, F_g2]
    rw [lintegral_add_left (f := fun p => Z_start p + ENNReal.ofReal (covF * blkDur)
            * ∑ b ∈ Finset.range (M T), g1 p b) (hm_Z.add hm_g1sum),
      lintegral_add_left (f := Z_start) hm_Z,
      lintegral_const_mul' (ENNReal.ofReal (covF * blkDur)) _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' (ENNReal.ofReal (covF * C_bad ^ 2)) _ ENNReal.ofReal_ne_top]
  -- Linear horizon bound `M T ≤ (exp κ / blkDur) * T + C_M`
  set L_hard := tightSpeakerHardLatencyCap dep r knobs
  have hLhard_nn : 0 ≤ L_hard := (tightSpeakerHardLatencyCap_pos dep r hk).le
  have hr_pos := dep.rate_pos
  set C_M : ℝ := Real.exp maxClockLogRate * (L_hard + Real.exp maxClockLogRate / dep.rate) / blkDur + 3
  have hC_M_nn : 0 ≤ C_M := by positivity
  have hM_le : ∀ T : Time, 0 ≤ T → (M T : ℝ) ≤ (Real.exp maxClockLogRate / blkDur) * T + C_M := fun T hT => by
    dsimp only [M, outBlockHorizon]; push_cast
    have hlt := Nat.ceil_lt_add_one
      (a := Real.exp maxClockLogRate * (T + L_hard + Real.exp maxClockLogRate / dep.rate) / blkDur)
      (by positivity)
    have hrew : Real.exp maxClockLogRate * (T + L_hard + Real.exp maxClockLogRate / dep.rate) / blkDur
        = (Real.exp maxClockLogRate / blkDur) * T
          + Real.exp maxClockLogRate * (L_hard + Real.exp maxClockLogRate / dep.rate) / blkDur := by ring
    change ((Nat.ceil (Real.exp maxClockLogRate * (T + L_hard + Real.exp maxClockLogRate / dep.rate)
        / blkDur) : ℕ) : ℝ) + 2 ≤ _
    dsimp only [C_M]; linarith
  -- Bound each of the 3 `longRun` pieces: `F_start`, `F_g1`, `F_g2`
  have hlr_start : longRun F_start ≤ 0 := longRun_const_eq_zero_out hZ_start_lt_top.ne
  have hlr_g1 : longRun F_g1
      ≤ ENNReal.ofReal (covF * (Real.exp maxClockLogRate * (cleanRms ^ 2 + C_bad ^ 2 * outProb))) := by
    have hEv1 : ∀ᶠ T : Time in atTop,
        F_g1 T ≤ ENNReal.ofReal
          ((covF * (Real.exp maxClockLogRate * (cleanRms ^ 2 + C_bad ^ 2 * outProb))) * T
            + covF * blkDur * (C_M * (cleanRms ^ 2 + C_bad ^ 2 * outProb)
              + ((2 * h : ℕ) : ℝ) * (cleanRms ^ 2 + 2 * C_bad ^ 2))) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
      dsimp only [F_g1]
      rw [lintegral_finset_sum_meas_out unifiedMeasure _ _ fun b _ => hg1_m b]
      have hterm : ∀ b ∈ Finset.range (M T),
          ∫⁻ p, g1 p b ∂unifiedMeasure
            ≤ ENNReal.ofReal (cleanRms ^ 2 + C_bad ^ 2 * outProb)
              + (if b < 2 * h then ENNReal.ofReal (cleanRms ^ 2 + 2 * C_bad ^ 2) else 0) := fun b _ => by
        by_cases hlt : b < 2 * h
        · rw [ite_eq_left hlt]
          dsimp only [g1]; simp_rw [ite_eq_left hlt]
          rw [lintegral_add_left
              (f := fun p => ENNReal.ofReal ((outCleanEnv dep knobs r p b) ^ 2)
                + ENNReal.ofReal (C_bad ^ 2))
              ((ENNReal.measurable_ofReal.comp ((measurable_outCleanEnv dep knobs r b).pow_const 2)).add
                measurable_const),
            lintegral_add_left
              (f := fun p => ENNReal.ofReal ((outCleanEnv dep knobs r p b) ^ 2))
              (ENNReal.measurable_ofReal.comp ((measurable_outCleanEnv dep knobs r b).pow_const 2)),
            lintegral_const, lintegral_indicator_const (measurableSet_outBadOut dep knobs r b),
            measure_univ, mul_one]
          have h1 := unified_outCleanEnv_sq_le dep knobs r b
          have h2 : ENNReal.ofReal (C_bad ^ 2)
              * unifiedMeasure {p : UnifiedSpace H R | outBadOut dep knobs r p b}
              ≤ ENNReal.ofReal (C_bad ^ 2) :=
            (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one _)
          have hsum : (∫⁻ p, ENNReal.ofReal ((outCleanEnv dep knobs r p b) ^ 2) ∂unifiedMeasure)
                + ENNReal.ofReal (C_bad ^ 2)
                + ENNReal.ofReal (C_bad ^ 2)
                  * unifiedMeasure {p : UnifiedSpace H R | outBadOut dep knobs r p b}
              ≤ ENNReal.ofReal (cleanRms ^ 2 + 2 * C_bad ^ 2) := by
            refine (add_le_add (add_le_add h1 le_rfl) h2).trans_eq ?_
            rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
              ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
            congr 1; ring
          exact hsum.trans (le_add_left le_rfl)
        · rw [ite_eq_right hlt, add_zero]
          have hge : 2 * h ≤ b := not_lt.mp hlt
          dsimp only [g1]; simp_rw [ite_eq_right hlt, add_zero]
          rw [lintegral_add_left
              (f := fun p => ENNReal.ofReal ((outCleanEnv dep knobs r p b) ^ 2))
              (ENNReal.measurable_ofReal.comp ((measurable_outCleanEnv dep knobs r b).pow_const 2)),
            lintegral_indicator_const (measurableSet_outBadOut dep knobs r b)]
          have h1 := unified_outCleanEnv_sq_le dep knobs r b
          have h2 := mul_le_mul_of_nonneg_left (unified_outBadOut_prob_le dep knobs r hge) zero_le
            (a := ENNReal.ofReal (C_bad ^ 2))
          refine (add_le_add h1 h2).trans_eq ?_
          have ho := fpDevOutCountTail_nonneg (2 * h + 1) (h + 1) (min (h + 1) 18)
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
      have hsum_bd : ∑ b ∈ Finset.range (M T), ∫⁻ p, g1 p b ∂unifiedMeasure
          ≤ ENNReal.ofReal ((M T : ℝ) * (cleanRms ^ 2 + C_bad ^ 2 * outProb)
              + ((2 * h : ℕ) : ℝ) * (cleanRms ^ 2 + 2 * C_bad ^ 2)) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        have hflt : ((Finset.range (M T)).filter (· < 2 * h)).card ≤ 2 * h := by
          have hsub : (Finset.range (M T)).filter (· < 2 * h) ⊆ Finset.range (2 * h) := fun x hx =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (2 * h))
        have hfltE : (((Finset.range (M T)).filter (· < 2 * h)).card : ℝ≥0∞) ≤ ((2 * h : ℕ) : ℝ≥0∞) :=
          Nat.cast_le.mpr hflt
        refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfltE zero_le)).trans_eq ?_
        have ho := fpDevOutCountTail_nonneg (2 * h + 1) (h + 1) (min (h + 1) 18)
        rw [← ENNReal.ofReal_natCast (M T), ← ENNReal.ofReal_natCast (2 * h),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_left hsum_bd zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ho := fpDevOutCountTail_nonneg (2 * h + 1) (h + 1) (min (h + 1) 18)
      have hM1 := mul_le_mul_of_nonneg_right (hM_le T hT)
        (by positivity : 0 ≤ cleanRms ^ 2 + C_bad ^ 2 * outProb)
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add hM1 (le_refl (((2 * h : ℕ) : ℝ) * (cleanRms ^ 2 + 2 * C_bad ^ 2))))
        (mul_nonneg hcov_nn hbd_pos.le)
      refine hmul.trans_eq ?_
      field_simp [hbd_pos.ne']; ring
    exact (longRun_mono_eventually_out hEv1).trans (longRun_ofReal_linear_add_const_le_out _ _)
  have hlr_g2 : longRun F_g2 ≤ ENNReal.ofReal (covF * (C_bad ^ 2 * biasProb)) := by
    dsimp only [F_g2]
    refine (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans ?_
    have hwin := unified_outBadBias_window_longRun_le dep knobs r hC_M_nn hM_le
    refine (mul_le_mul_of_nonneg_left hwin zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have htot := (longRun_mono_eventually_out hEv_split).trans
    ((longRun_add_le (fun T => F_start T + F_g1 T) F_g2).trans
      (add_le_add ((longRun_add_le F_start F_g1).trans (add_le_add hlr_start hlr_g1)) hlr_g2))
  refine htot.trans_eq ?_
  have ho := fpDevOutCountTail_nonneg (2 * h + 1) (h + 1) (min (h + 1) 18)
  have hbl := fpDevBiasLoad_nonneg
  have hbr := fpDevBiasRate_nonneg
  rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; unfold fpOutDevL2Sq; dsimp only; ring

end PlaybackClosedLoopL2

end Unisono.Solutions.Tight

