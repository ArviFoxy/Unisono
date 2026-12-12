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
  fp_measurable_hostRegime isHostPauseHyperCoord isHostPauseDynCoord)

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

private theorem requestAt_eq_of_hyper_eq (dep : Deployment H R) (r : Fin R)
    {θ₁ θ₂ : HyperSpace H R} {ω : DynSpace H R} (b : ℕ)
    (hcp : θ₁ (.devHostCouplingG (some (dep.device r))) = θ₂ (.devHostCouplingG (some (dep.device r))))
    (hhs : θ₁ (.hostSkewScaleG (dep.host r)) = θ₂ (.hostSkewScaleG (dep.host r)))
    (hha : ∀ j, θ₁ (.hostWanderAmpG (dep.host r) j) = θ₂ (.hostWanderAmpG (dep.host r) j))
    (hht : ∀ j, θ₁ (.hostWanderTimeG (dep.host r) j) = θ₂ (.hostWanderTimeG (dep.host r) j))
    (hds : θ₁ (.devSkewScaleG (some (dep.device r))) = θ₂ (.devSkewScaleG (some (dep.device r))))
    (hda : ∀ j, θ₁ (.devWanderAmpG (some (dep.device r)) j)
      = θ₂ (.devWanderAmpG (some (dep.device r)) j))
    (hdt : ∀ j, θ₁ (.devWanderTimeG (some (dep.device r)) j)
      = θ₂ (.devWanderTimeG (some (dep.device r)) j)) :
    PathSample.requestAt (extractHyper θ₁) (extractDyn ω) dep r b
      = PathSample.requestAt (extractHyper θ₂) (extractDyn ω) dep r b := by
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
  unfold PathSample.requestAt PathSample.devTimeOf
  rw [hdl]

private theorem requestAt_eq_of_dyn_eq (dep : Deployment H R) (r : Fin R)
    {θ : HyperSpace H R} {ω₁ ω₂ : DynSpace H R} (b : ℕ)
    (hst : ω₁ (.devStartG (dep.device r)) = ω₂ (.devStartG (dep.device r)))
    (hhl : ω₁ (.hostLogRateG (dep.host r)) = ω₂ (.hostLogRateG (dep.host r)))
    (hhw : ∀ j, ω₁ (.hostWanderGP (dep.host r) j) = ω₂ (.hostWanderGP (dep.host r) j))
    (hdl : ω₁ (.devLogRateG (some (dep.device r))) = ω₂ (.devLogRateG (some (dep.device r))))
    (hdw : ∀ j, ω₁ (.devWanderGP (some (dep.device r)) j)
      = ω₂ (.devWanderGP (some (dep.device r)) j)) :
    PathSample.requestAt (extractHyper θ) (extractDyn ω₁) dep r b
      = PathSample.requestAt (extractHyper θ) (extractDyn ω₂) dep r b := by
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
  unfold PathSample.requestAt PathSample.devTimeOf
  rw [hlr, hst']

private theorem requestAt_mono (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j₁
      ≤ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j₂ := by
  set g := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
  have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep (some (dep.device r))
  have hbd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2)
    dep (some (dep.device r))
  have hsurj := clockAdvance_surjective hcont
    (clockAdvance_tendsto_atTop_of_bdd hcont hbd)
    (clockAdvance_tendsto_atBot_of_bdd hcont hbd)
  refine (clockAdvanceTime_strictMono hcont hsurj).monotone ?_
  have hmul : ((j₁ * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate
      ≤ ((j₂ * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hle)) dep.rate_pos.le
  linarith

private theorem outAt_sub_requestAt_bounds (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
    {j m : ℕ} (hjm : j ≤ m) :
    let cfg := AlgConfig.ofDeployment dep
    PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j
      ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (m * cfg.outBlock r)
    ∧ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (m * cfg.outBlock r)
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j
      ≤ Real.exp maxClockLogRate * (((m - j : ℕ) : ℝ) * cfg.outBlockDur r + dep.speakerLead r) := by
  intro cfg
  set L := cfg.outBlock r
  have hob_eq : L = dep.devBlockSize (some (dep.device r)) := outBlock_eq dep r
  set g := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
  have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep (some (dep.device r))
  have hbd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2)
    dep (some (dep.device r))
  have hsurj := clockAdvance_surjective hcont
    (clockAdvance_tendsto_atTop_of_bdd hcont hbd)
    (clockAdvance_tendsto_atBot_of_bdd hcont hbd)
  have hle_arg : (((j * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate
        - dep.speakerLead r) ≤ ((m * L : ℕ) : ℝ) / dep.rate := by
    rw [← hob_eq]
    have hmul : ((j * L : ℕ) : ℝ) / dep.rate ≤ ((m * L : ℕ) : ℝ) / dep.rate :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right L hjm)) dep.rate_pos.le
    linarith [dep.speakerLead_pos r]
  have hle : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j
      ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (m * L) :=
    (clockAdvanceTime_strictMono hcont hsurj).monotone (by linarith)
  refine ⟨hle, ?_⟩
  have hsub := Unisono.Spec.StreamingWorld.clockAdvance_sub_bounds hcont hbd hle
  have hadv : clockAdvance g (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (m * L))
        - clockAdvance g (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j)
      = ((m - j : ℕ) : ℝ) * cfg.outBlockDur r + dep.speakerLead r := by
    unfold PathSample.outAt PathSample.requestAt PathSample.devTimeOf
    rw [← hob_eq, clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]
    have hjm_mul : j * L ≤ m * L := Nat.mul_le_mul_right L hjm
    have hcast : ((m * L : ℕ) : ℝ) - ((j * L : ℕ) : ℝ) = ((m - j : ℕ) : ℝ) * (L : ℝ) := by
      rw [← Nat.cast_sub hjm_mul, ← Nat.sub_mul, Nat.cast_mul]
    unfold AlgConfig.outBlockDur
    calc clockAdvance g (PathSample.devStartTime (extractDyn p.2) (dep.device r))
            + ((m * L : ℕ) : ℝ) / dep.rate
            - (clockAdvance g (PathSample.devStartTime (extractDyn p.2) (dep.device r))
              + (((j * L : ℕ) : ℝ) / dep.rate - dep.speakerLead r))
        = (((m * L : ℕ) : ℝ) - ((j * L : ℕ) : ℝ)) / dep.rate + dep.speakerLead r := by ring
      _ = ((m - j : ℕ) : ℝ) * (L : ℝ) / dep.rate + dep.speakerLead r := by rw [hcast]
      _ = ((m - j : ℕ) : ℝ) * ((L : ℝ) / dep.rate) + dep.speakerLead r := by ring
  rw [hadv] at hsub
  have hprod : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 := mul_le_mul_of_nonneg_left hsub.1 (Real.exp_pos maxClockLogRate).le
  rwa [← mul_assoc, hprod, one_mul] at h1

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

/-- Sharp joint pause-coupled-bias × backlog squared-envelope over playback blocks
`[b - 2*h, b]` (`devPBiasBlWinSq` with `B_out = outPBiasBacklogCap`). -/
def outPBiasBlWinSq (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let L := cfg.outBlock r
  devPBiasBlWinSq dep (some (dep.device r)) (outPBiasBacklogCap dep knobs r)
    (fun q => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r (b - 2 * h))
    (fun q => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (b * L))
    (fun q => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r ((b + 1) * L)) p

/-- Sharp `W_0`-lookback persistent-bias squared-envelope over playback blocks `[b - 2*h, b]`. -/
def outBiasStepWinSq (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let L := cfg.outBlock r
  devBiasStepWinSq dep (some (dep.device r))
    (fun q => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r ((b - 2 * h) * L))
    (fun q => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (b * L)) p

/-- Clean-event playback timestamp error envelope at speaker `r`, block `b` (step-independent). -/
def outCleanEnv (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  devQErrEnv p (some (dep.device r))
    + Real.sqrt (outGpWinMaxSq dep knobs r b p)
    + Real.sqrt (outPBiasBlWinSq dep knobs r b p)
    + Real.sqrt (outBiasStepWinSq dep knobs r b p)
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

/-- Step-independent, plays-independent playback device error bound at speaker `r`, block `b`
(outlier bad event adds in quadrature via deterministic `outBadCap`; `devBiasStep` and
`pBias * backlog` are bounded directly in `outCleanEnv`). -/
def outDevErrAt (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : ℝ :=
  let h := knobs.devWinHalf
  @ite ℝ (b < 2 * h ∨ outBadOut dep knobs r p b)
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
(`≈ (2.5 ms)²` at default knobs, sharpened via `fpDevGpErrPow6Sharp`, `fpPBiasBacklogSq`, and
`W_0`-lookback `fpDevBiasWinProb`). Notice `min (h + 1) 18` is the proof-only analytic minimizer
of the world prior's fixed outlier exponent `-(9/2) * m + m^2 / 8` (zero algorithm constants). -/
def fpOutDevL2Sq (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let L_win : ℕ := 2 * h + 1
  let W_out : ℝ := Real.exp maxClockLogRate * ((2 * h : ℕ) : ℝ) * cfg.outBlockDur r
  let W_out_reg : ℝ := Real.exp maxClockLogRate
    * (((2 * h : ℕ) : ℝ) * cfg.outBlockDur r + dep.speakerLead r)
  let B_out : ℝ := outPBiasBacklogCap dep knobs r
  let C_bad : ℝ := outBadCap dep knobs r
  let cleanRms : ℝ :=
    Real.sqrt fpDevQErrSq
    + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
    + Real.sqrt (fpPBiasBacklogSq B_out W_out_reg B_out)
    + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_out * (1 + fpHostSwRateMean * W_out))
    + Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
        * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
  let outProb : ℝ := fpDevOutCountTail (2 * h + 1) (h + 1) (min (h + 1) 18)
  outBlockCovFactor dep knobs r
    * (Real.exp maxClockLogRate * (cleanRms ^ 2 + C_bad ^ 2 * outProb))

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
  positivity

theorem outDevErrAt_le_outBadCap (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) :
    outDevErrAt dep knobs r p b ≤ outBadCap dep knobs r := by
  unfold outDevErrAt
  by_cases hbad : b < 2 * knobs.devWinHalf ∨ outBadOut dep knobs r p b
  · rw [ite_eq_left hbad]
  · rw [ite_eq_right hbad]; exact min_le_left _ _

private theorem outCleanEnv_nonneg (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : 0 ≤ outCleanEnv dep knobs r p b := by
  unfold outCleanEnv
  have hq : 0 ≤ devQErrEnv p (some (dep.device r)) := by
    unfold devQErrEnv; positivity
  have hgp : 0 ≤ Real.sqrt (outGpWinMaxSq dep knobs r b p) := Real.sqrt_nonneg _
  have hpb : 0 ≤ Real.sqrt (outPBiasBlWinSq dep knobs r b p) := Real.sqrt_nonneg _
  have hdb : 0 ≤ Real.sqrt (outBiasStepWinSq dep knobs r b p) := Real.sqrt_nonneg _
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
  by_cases hbad : b < 2 * knobs.devWinHalf ∨ outBadOut dep knobs r p b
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
  by_cases hbad : b < 2 * h ∨ outBadOut dep knobs r p b
  · rw [ite_eq_left hbad]; exact hcap
  · rw [ite_eq_right hbad]
    refine le_min hcap ?_
    push Not at hbad
    obtain ⟨hb_ge, hnoOut⟩ := hbad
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
    -- Bound clean `|reported b' - rh (t0 b')|` (with sharpened `devPBiasBlWinSq` and `devBiasStepWinSq`)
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
    set q := PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b'
    have hreq_le_q : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b' ≤ q := by
      unfold q PathSample.speakerPrePause
      exact (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg _ _ dep (some (dep.device r)) b' _)).trans
        (le_fifoMax (fun j =>
          let req := PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j
          req + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep
            (some (dep.device r)) j req) b')
    have hask_eq : (w.speaker r).asked b'
        = q + backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r)) q := rfl
    have hask_le : (w.speaker r).asked b' ≤ (w.speaker r).asked b :=
      (w.speaker r).asked_mono hb'_le
    have hk_lt_next : (w.speaker r).out k < (w.speaker r).out ((b + 1) * L) :=
      (w.speaker r).out_strictMono hkb_mem.2
    have hbl_le : backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
          (PathSample.devHost dep (some (dep.device r)))) q
        ≤ outPBiasBacklogCap dep knobs r := by
      unfold PathSample.devHost; dsimp only; rw [dep.device_host r]
      have hout_req := (outAt_sub_requestAt_bounds dep p r (j := b') (m := b + 1) (by omega)).2
      have hspan : ((b + 1 - b' : ℕ) : ℝ) * cfg.outBlockDur r + dep.speakerLead r
          ≤ ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r + dep.speakerLead r := by
        have hle_nat : b + 1 - b' ≤ 2 * h + 1 := by omega
        linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_nat) (outBlockDur_pos dep r).le]
      have htot : (w.speaker r).out ((b + 1) * L)
            - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
          ≤ outPBiasBacklogCap dep knobs r := by
        unfold outPBiasBacklogCap
        exact hout_req.trans (mul_le_mul_of_nonneg_left hspan (Real.exp_pos _).le)
      linarith only [hreq_le_q, hask_eq, hask_le, hlt_out, hk_lt_next, htot]
    have hrep_clean : |(w.speaker r).reported b' - rh (t0 b')|
        ≤ devQErrEnv p (some (dep.device r))
          + Real.sqrt (outGpWinMaxSq dep knobs r b p)
          + Real.sqrt (outPBiasBlWinSq dep knobs r b p)
          + Real.sqrt (outBiasStepWinSq dep knobs r b p) := by
      have ht0_eq : PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
          (b' * dep.devBlockSize (some (dep.device r))) = t0 b' := by
        dsimp only [t0]; rw [hob_eq]; rfl
      have hdiff_eq : (w.speaker r).reported b' - rh (t0 b')
          = PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep
              (some (dep.device r)) b' (t0 b') q := by
        change (rh (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (b' * dep.devBlockSize (some (dep.device r))))
            + PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep
                (some (dep.device r)) b'
                (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                  (b' * dep.devBlockSize (some (dep.device r)))) q)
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
      rw [hout0, add_zero]
      have hq_le := abs_devQErr_le_env p (some (dep.device r)) (t0 b')
      have hgp_le : |devGpErrAt dep (some (dep.device r)) (t0 b') p|
          ≤ Real.sqrt (outGpWinMaxSq dep knobs r b p) := by
        have hsq : (devGpErrAt dep (some (dep.device r)) (t0 b') p) ^ 2
            ≤ outGpWinMaxSq dep knobs r b p :=
          Finset.le_sup' (f := fun j => (devGpErrAt dep (some (dep.device r)) (t0 j) p) ^ 2) hb'_Icc
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      have hreq_le_t0 : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r (b - 2 * h)
          ≤ t0 b' := (outAt_sub_requestAt_bounds dep p r (j := b - 2 * h) (m := b') hb'_lo).1
      have ht0_le_hi : t0 b' ≤ t0 b :=
        (w.speaker r).out_strictMono.monotone (Nat.mul_le_mul_right L hb'_le)
      have hlo_le_t0 : t0 (b - 2 * h) ≤ t0 b' :=
        (w.speaker r).out_strictMono.monotone (Nat.mul_le_mul_right L hb'_lo)
      have hreq_lo_q : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r (b - 2 * h)
          ≤ q := (requestAt_mono dep p r hb'_lo).trans hreq_le_q
      have hq_le_next : q ≤ (w.speaker r).out ((b + 1) * L) := by
        have hbn := backlog_nonneg (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
          (dep.host r)) q
        linarith only [hask_eq, hask_le, hlt_out, hk_lt_next, hbn]
      have hpB_mul : |PathSample.logNorm (Real.log (1 / 200)
              + 3 / 5 * PathSample.xiOs (extractHyper p.1) (PathSample.devHost dep (some (dep.device r))))
            (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6
              (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                (t0 b'))))
            * Real.tanh ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7
              (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                (t0 b'))))
            * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
                (PathSample.devHost dep (some (dep.device r)))) q|
          ≤ Real.sqrt (outPBiasBlWinSq dep knobs r b p) :=
        abs_devPBias_mul_backlog_le_sqrt dep (some (dep.device r))
          (outPBiasBacklogCap_nonneg dep knobs r)
          (τ_lo := fun u => PathSample.requestAt (extractHyper u.1) (extractDyn u.2) dep r (b - 2 * h))
          (τ_hi_reg := fun u => PathSample.outAt (extractHyper u.1) (extractDyn u.2) dep r (b * L))
          (τ_hi := fun u => PathSample.outAt (extractHyper u.1) (extractDyn u.2) dep r ((b + 1) * L))
          p hreq_le_t0 ht0_le_hi hreq_lo_q hq_le_next hbl_le
      have hdb_le : |PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep
            (some (dep.device r)) (t0 b')|
          ≤ Real.sqrt (outBiasStepWinSq dep knobs r b p) :=
        abs_devBiasStep_le_sqrt_winSq dep (some (dep.device r))
          (τ_lo := fun u => PathSample.outAt (extractHyper u.1) (extractDyn u.2) dep r ((b - 2 * h) * L))
          (τ_hi := fun u => PathSample.outAt (extractHyper u.1) (extractDyn u.2) dep r (b * L))
          p hlo_le_t0 ht0_le_hi
      have htri4 : ∀ a1 b1 c1 d1 : ℝ, |a1 + b1 + c1 + d1| ≤ |a1| + |b1| + |c1| + |d1| :=
        fun a1 b1 c1 d1 =>
          (abs_add_le (a1 + b1 + c1) d1).trans
            (add_le_add ((abs_add_le (a1 + b1) c1).trans (add_le_add (abs_add_le a1 b1) le_rfl)) le_rfl)
      have hsum : |devGpErrAt dep (some (dep.device r)) (t0 b') p
          + PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
              ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))
            * (Int.fract (t0 b' / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
                ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))
                + (extractDyn p.2) (.devQuantU (some (dep.device r)) 0)) - 1 / 2)
          + PathSample.logNorm (Real.log (1 / 200)
                + 3 / 5 * PathSample.xiOs (extractHyper p.1) (PathSample.devHost dep (some (dep.device r))))
              (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6
                (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                  (t0 b'))))
              * Real.tanh ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7
                (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                  (t0 b'))))
              * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
                  (PathSample.devHost dep (some (dep.device r)))) q
          + PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) (t0 b')|
          ≤ |devGpErrAt dep (some (dep.device r)) (t0 b') p|
            + |PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
                ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))
              * (Int.fract (t0 b' / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
                  ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))
                  + (extractDyn p.2) (.devQuantU (some (dep.device r)) 0)) - 1 / 2)|
            + |PathSample.logNorm (Real.log (1 / 200)
                  + 3 / 5 * PathSample.xiOs (extractHyper p.1) (PathSample.devHost dep (some (dep.device r))))
                (2 / 5) ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6
                  (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                    (t0 b'))))
                * Real.tanh ((extractHyper p.1) (.devRegimeParam (some (dep.device r)) 7
                  (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep (some (dep.device r)))
                    (t0 b'))))
                * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
                    (PathSample.devHost dep (some (dep.device r)))) q|
            + |PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep
                (some (dep.device r)) (t0 b')| :=
        htri4 _ _ _ _
      exact (hsum.trans (add_le_add (add_le_add (add_le_add hgp_le hq_le) hpB_mul) hdb_le)).trans_eq
        (by ring)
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
    have hη_add : Real.exp (2 * maxClockLogRate)
          * (hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r)))
          * ((2 * h : ℕ) : ℝ) * cfg.outBlockDur r
        + Real.exp (2 * maxClockLogRate)
          * (hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r)))
          * cfg.outBlockDur r
      = Real.exp (2 * maxClockLogRate)
          * (hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r)))
          * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r := by rw [hcast_h]; ring
    linarith only [hmain_tri, hmed_le, hresid_tri, hrep_le, hrep_clean, hs1, hs2, hη_add]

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

private theorem measurable_outCleanEnv [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => outCleanEnv dep knobs r p b := by
  have hm_out : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k := fun k =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r k
  have hm_req : ∀ j : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j := fun j =>
    measurable_requestAt dep r j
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
  have hm_pb : Measurable fun p : UnifiedSpace H R => outPBiasBlWinSq dep knobs r b p :=
    measurable_devPBiasBlWinSq dep (some (dep.device r)) (outPBiasBacklogCap dep knobs r)
      (hm_req _) (hm_out _) (hm_out _)
  have hm_db : Measurable fun p : UnifiedSpace H R => outBiasStepWinSq dep knobs r b p :=
    measurable_devBiasStepWinSq dep (some (dep.device r)) (hm_out _) (hm_out _)
  unfold outCleanEnv; dsimp only
  exact (((hm_q.add (Real.continuous_sqrt.measurable.comp (measurable_outGpWinMaxSq dep knobs r b))).add
    (Real.continuous_sqrt.measurable.comp hm_pb)).add
    (Real.continuous_sqrt.measurable.comp hm_db)).add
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
    let W_out_reg : ℝ := Real.exp maxClockLogRate
      * (((2 * h : ℕ) : ℝ) * cfg.outBlockDur r + dep.speakerLead r)
    let B_out : ℝ := outPBiasBacklogCap dep knobs r
    let cleanRms : ℝ :=
      Real.sqrt fpDevQErrSq
      + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
      + Real.sqrt (fpPBiasBacklogSq B_out W_out_reg B_out)
      + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_out * (1 + fpHostSwRateMean * W_out))
      + Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((outCleanEnv dep knobs r p b) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (cleanRms ^ 2) := by
  intro cfg h L_win W_out W_out_reg B_out cleanRms
  have hm_out : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  have hm_req : ∀ j : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j := fun j =>
    measurable_requestAt dep r j
  have hbd_nn : 0 ≤ cfg.outBlockDur r := (outBlockDur_pos dep r).le
  have hB_nn : 0 ≤ B_out := outPBiasBacklogCap_nonneg dep knobs r
  have hWout_nn : 0 ≤ W_out := by dsimp only [W_out]; positivity
  have hWreg_nn : 0 ≤ W_out_reg := by
    have := (dep.speakerLead_pos r).le; dsimp only [W_out_reg]; positivity
  -- Component 1: `devQErrEnv`
  have hQ_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((devQErrEnv p (some (dep.device r))) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevQErrSq := (unified_devQErrEnv_sq_lintegral_eq (some (dep.device r))).le
  -- Component 2: `√(outGpWinMaxSq)` using sharpened `fpDevGpErrPow6Sharp` (`40.8×` smaller!)
  have hGP_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((Real.sqrt (outGpWinMaxSq dep knobs r b p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ)) := by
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
    have hfp6_pos : 0 < fpDevGpErrPow6Sharp := fpDevGpErrPow6Sharp_pos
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
        ∂unifiedMeasure ≤ ENNReal.ofReal fpDevGpErrPow6Sharp := fun b' _ =>
      unified_devGpErr_pow6_sharp_le dep (some (dep.device r)) (hm_out b')
        (fun θ ω₁ ω₂ hne' => outAt_eq_of_dyn_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (hne' _ (by simp)) (fun k => hne' _ (by simp)))
        (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
        (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
        (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
          (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
    have hmax_bd := lintegral_finset_max_sq_le_pow6 I hm_gp hfp6_pos h6
      (measurable_outGpWinMaxSq dep knobs r b) hnn hcube
    refine hmax_bd.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hcard hfp6_pos.le) (by norm_num)
  -- Component 3: `√(outPBiasBlWinSq)` via `unified_devPBiasBlWinSq_le`!
  have hPB_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((Real.sqrt (outPBiasBlWinSq dep knobs r b p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpPBiasBacklogSq B_out W_out_reg B_out) := by
    have hle_inc : ∀ p : UnifiedSpace H R,
        PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r (b - 2 * h)
          ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r ((b + 1) * cfg.outBlock r) :=
      fun p => (outAt_sub_requestAt_bounds dep p r (by omega)).1
    have hrew : ∀ p, (Real.sqrt (outPBiasBlWinSq dep knobs r b p)) ^ 2
        = outPBiasBlWinSq dep knobs r b p := fun p =>
      Real.sq_sqrt (devPBiasBlWinSq_nonneg dep (some (dep.device r)) hB_nn
        (τ_hi_reg := fun q => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
          (b * cfg.outBlock r)) hle_inc p)
    simp_rw [hrew]
    let _ : DecidablePred (isHostPauseHyperCoord (R := R) (PathSample.devHost dep (some (dep.device r)))) :=
      Classical.decPred _
    let _ : DecidablePred (isHostPauseDynCoord (R := R) (PathSample.devHost dep (some (dep.device r)))) :=
      Classical.decPred _
    have hout_ind : ∀ (n : ℕ) u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
        PathSample.outAt
            (extractHyper ((splitPiEquiv (isHostPauseHyperCoord (R := R)
                (PathSample.devHost dep (some (dep.device r))))
              (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h)))
            (extractDyn ((splitPiEquiv (isHostPauseDynCoord (R := R)
                (PathSample.devHost dep (some (dep.device r))))
              (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))) dep r n
          = PathSample.outAt
            (extractHyper ((splitPiEquiv (isHostPauseHyperCoord (R := R)
                (PathSample.devHost dep (some (dep.device r))))
              (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h)))
            (extractDyn ((splitPiEquiv (isHostPauseDynCoord (R := R)
                (PathSample.devHost dep (some (dep.device r))))
              (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d))) dep r n := by
      intro n u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d
      have hnh : ∀ {c : HyperCoord H R},
          ¬ isHostPauseHyperCoord (R := R) (PathSample.devHost dep (some (dep.device r))) c →
          (splitPiEquiv (isHostPauseHyperCoord (R := R)
              (PathSample.devHost dep (some (dep.device r))))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h) c
          = (splitPiEquiv (isHostPauseHyperCoord (R := R)
              (PathSample.devHost dep (some (dep.device r))))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h) c := fun {c} hnc => by
        simp only [splitPiEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_symm_mk, dite_eq_right hnc]
      have hnd : ∀ {d : DynCoord H R},
          ¬ isHostPauseDynCoord (R := R) (PathSample.devHost dep (some (dep.device r))) d →
          (splitPiEquiv (isHostPauseDynCoord (R := R)
              (PathSample.devHost dep (some (dep.device r))))
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d) d
          = (splitPiEquiv (isHostPauseDynCoord (R := R)
              (PathSample.devHost dep (some (dep.device r))))
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d) d := fun {d} hnd' => by
        simp only [splitPiEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_symm_mk, dite_eq_right hnd']
      calc _ = PathSample.outAt
              (extractHyper ((splitPiEquiv (isHostPauseHyperCoord (R := R)
                  (PathSample.devHost dep (some (dep.device r))))
                (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h)))
              (extractDyn ((splitPiEquiv (isHostPauseDynCoord (R := R)
                  (PathSample.devHost dep (some (dep.device r))))
                (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))) dep r n :=
            outAt_eq_of_hyper_eq dep r n
              (hnh (by simp [isHostPauseHyperCoord])) (hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
              (hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
        _ = _ :=
            outAt_eq_of_dyn_eq dep r n
              (hnd (by simp [isHostPauseDynCoord]))
              (hnd (by simp [isHostPauseDynCoord])) (fun k => hnd (by simp [isHostPauseDynCoord]))
              (hnd (by simp [isHostPauseDynCoord])) (fun k => hnd (by simp [isHostPauseDynCoord]))
    have hreq_ind : ∀ (j : ℕ) u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
        PathSample.requestAt
            (extractHyper ((splitPiEquiv (isHostPauseHyperCoord (R := R)
                (PathSample.devHost dep (some (dep.device r))))
              (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h)))
            (extractDyn ((splitPiEquiv (isHostPauseDynCoord (R := R)
                (PathSample.devHost dep (some (dep.device r))))
              (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))) dep r j
          = PathSample.requestAt
            (extractHyper ((splitPiEquiv (isHostPauseHyperCoord (R := R)
                (PathSample.devHost dep (some (dep.device r))))
              (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h)))
            (extractDyn ((splitPiEquiv (isHostPauseDynCoord (R := R)
                (PathSample.devHost dep (some (dep.device r))))
              (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d))) dep r j := by
      intro j u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d
      have hnh : ∀ {c : HyperCoord H R},
          ¬ isHostPauseHyperCoord (R := R) (PathSample.devHost dep (some (dep.device r))) c →
          (splitPiEquiv (isHostPauseHyperCoord (R := R)
              (PathSample.devHost dep (some (dep.device r))))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h) c
          = (splitPiEquiv (isHostPauseHyperCoord (R := R)
              (PathSample.devHost dep (some (dep.device r))))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h) c := fun {c} hnc => by
        simp only [splitPiEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_symm_mk, dite_eq_right hnc]
      have hnd : ∀ {d : DynCoord H R},
          ¬ isHostPauseDynCoord (R := R) (PathSample.devHost dep (some (dep.device r))) d →
          (splitPiEquiv (isHostPauseDynCoord (R := R)
              (PathSample.devHost dep (some (dep.device r))))
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d) d
          = (splitPiEquiv (isHostPauseDynCoord (R := R)
              (PathSample.devHost dep (some (dep.device r))))
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d) d := fun {d} hnd' => by
        simp only [splitPiEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_symm_mk, dite_eq_right hnd']
      calc _ = PathSample.requestAt
              (extractHyper ((splitPiEquiv (isHostPauseHyperCoord (R := R)
                  (PathSample.devHost dep (some (dep.device r))))
                (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h)))
              (extractDyn ((splitPiEquiv (isHostPauseDynCoord (R := R)
                  (PathSample.devHost dep (some (dep.device r))))
                (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))) dep r j :=
            requestAt_eq_of_hyper_eq dep r j
              (hnh (by simp [isHostPauseHyperCoord])) (hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
              (hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
              (fun k => hnh (by simp [isHostPauseHyperCoord]))
        _ = _ :=
            requestAt_eq_of_dyn_eq dep r j
              (hnd (by simp [isHostPauseDynCoord]))
              (hnd (by simp [isHostPauseDynCoord])) (fun k => hnd (by simp [isHostPauseDynCoord]))
              (hnd (by simp [isHostPauseDynCoord])) (fun k => hnd (by simp [isHostPauseDynCoord]))
    exact unified_devPBiasBlWinSq_le dep (some (dep.device r)) hB_nn hWreg_nn hB_nn
      (hm_req _) (hm_out _) (hm_out _)
      (fun p => (outAt_sub_requestAt_bounds dep p r (by omega)).1)
      hle_inc
      (fun p => by
        have h1 := (outAt_sub_requestAt_bounds dep p r (j := b - 2 * h) (m := b) (by omega)).2
        have hnat : b - (b - 2 * h) ≤ 2 * h := by omega
        exact h1.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat) hbd_nn) le_rfl)
          (Real.exp_pos _).le))
      (fun p => by
        have h1 := (outAt_sub_requestAt_bounds dep p r (j := b - 2 * h) (m := b + 1) (by omega)).2
        have hnat : b + 1 - (b - 2 * h) ≤ 2 * h + 1 := by omega
        exact h1.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat) hbd_nn) le_rfl)
          (Real.exp_pos _).le))
      (fun θ₁ θ₂ ω hne' => requestAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => requestAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => requestAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (hreq_ind _) (hout_ind _) (hout_ind _)
  -- Component 4: `√(outBiasStepWinSq)` via `unified_devBiasStepWinSq_le` (`W_0`-lookback)!
  have hDB_sq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((Real.sqrt (outBiasStepWinSq dep knobs r b p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasAmpSq * fpDevBiasWinProb W_out * (1 + fpHostSwRateMean * W_out)) := by
    have hrew : ∀ p, (Real.sqrt (outBiasStepWinSq dep knobs r b p)) ^ 2
        = outBiasStepWinSq dep knobs r b p := fun p => by
      unfold outBiasStepWinSq
      exact Real.sq_sqrt (devBiasStepWinSq_nonneg dep (some (dep.device r)) _ _ p)
    simp_rw [hrew]
    exact unified_devBiasStepWinSq_le dep (some (dep.device r)) (hm_out _) (hm_out _) hWout_nn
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
      (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _
        (hne' _ (by simp) (by simp)) (hne' _ (by simp) (by simp))
        (fun k => hne' _ (by simp) (by simp)) (fun k => hne' _ (by simp) (by simp))
        (hne' _ (by simp) (by simp)) (fun k => hne' _ (by simp) (by simp))
        (fun k => hne' _ (by simp) (by simp)))
      (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _
        (hne' _ (by simp) (by simp)) (hne' _ (by simp) (by simp))
        (fun k => hne' _ (by simp) (by simp)) (fun k => hne' _ (by simp) (by simp))
        (hne' _ (by simp) (by simp)) (fun k => hne' _ (by simp) (by simp))
        (fun k => hne' _ (by simp) (by simp)))
      (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
        (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
      (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _
        (hne' _ (by simp [isDevBiasHyperCoord])) (hne' _ (by simp [isDevBiasHyperCoord]))
        (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
        (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
        (hne' _ (by simp [isDevBiasHyperCoord]))
        (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
        (fun k => hne' _ (by simp [isDevBiasHyperCoord])))
      (fun θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _
        (hne' _ (by simp [isDevBiasHyperCoord])) (hne' _ (by simp [isDevBiasHyperCoord]))
        (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
        (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
        (hne' _ (by simp [isDevBiasHyperCoord]))
        (fun k => hne' _ (by simp [isDevBiasHyperCoord]))
        (fun k => hne' _ (by simp [isDevBiasHyperCoord])))
      (fun θ ω₁ ω₂ hne' => outAt_eq_of_dyn_eq dep r _
        (hne' _ (by simp [isDevBiasDynCoord]))
        (hne' _ (by simp [isDevBiasDynCoord])) (fun k => hne' _ (by simp [isDevBiasDynCoord]))
        (hne' _ (by simp [isDevBiasDynCoord])) (fun k => hne' _ (by simp [isDevBiasDynCoord])))
      (fun θ ω₁ ω₂ hne' => outAt_eq_of_dyn_eq dep r _
        (hne' _ (by simp [isDevBiasDynCoord]))
        (hne' _ (by simp [isDevBiasDynCoord])) (fun k => hne' _ (by simp [isDevBiasDynCoord]))
        (hne' _ (by simp [isDevBiasDynCoord])) (fun k => hne' _ (by simp [isDevBiasDynCoord])))
  -- Component 5: clock-slip term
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
  -- Combine all 5 components via parameter-free Minkowski `lintegral_sq_add_le_sqrt_add`
  have hm_q : Measurable fun p : UnifiedSpace H R => devQErrEnv p (some (dep.device r)) := by
    unfold devQErrEnv; fun_prop
  have hm_gp_r : Measurable fun p : UnifiedSpace H R => Real.sqrt (outGpWinMaxSq dep knobs r b p) :=
    Real.continuous_sqrt.measurable.comp (measurable_outGpWinMaxSq dep knobs r b)
  have hm_pb_r : Measurable fun p : UnifiedSpace H R => Real.sqrt (outPBiasBlWinSq dep knobs r b p) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_devPBiasBlWinSq dep (some (dep.device r)) B_out (hm_req _) (hm_out _) (hm_out _))
  have hm_db_r : Measurable fun p : UnifiedSpace H R => Real.sqrt (outBiasStepWinSq dep knobs r b p) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_devBiasStepWinSq dep (some (dep.device r)) (hm_out _) (hm_out _))
  have hDB_nn : 0 ≤ fpDevBiasAmpSq * fpDevBiasWinProb W_out * (1 + fpHostSwRateMean * W_out) := by
    have := fpDevBiasWinProb_nonneg hWout_nn
    have := fpHostSwRateMean_nonneg
    unfold fpDevBiasAmpSq; positivity
  have h12 := lintegral_sq_add_le_sqrt_add hm_q (by unfold fpDevQErrSq; positivity)
    (by have := fpDevGpErrPow6Sharp_pos; positivity) hQ_sq hGP_sq
  have h123 := lintegral_sq_add_le_sqrt_add (hm_q.add hm_gp_r) (sq_nonneg _)
    (fpPBiasBacklogSq_nonneg hB_nn hWreg_nn hB_nn) h12 hPB_sq
  have h1234 := lintegral_sq_add_le_sqrt_add ((hm_q.add hm_gp_r).add hm_pb_r) (sq_nonneg _)
    hDB_nn h123 hDB_sq
  have h12345 := lintegral_sq_add_le_sqrt_add (((hm_q.add hm_gp_r).add hm_pb_r).add hm_db_r)
    (sq_nonneg _) (sq_nonneg _) h1234 hSl_sq
  refine h12345.trans_eq (congrArg ENNReal.ofReal ?_)
  have hsq1 : Real.sqrt ((Real.sqrt fpDevQErrSq
        + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))) ^ 2)
      = Real.sqrt fpDevQErrSq + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ)) :=
    Real.sqrt_sq (by positivity)
  have hsq2 : Real.sqrt ((Real.sqrt ((Real.sqrt fpDevQErrSq
        + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))) ^ 2)
        + Real.sqrt (fpPBiasBacklogSq B_out W_out_reg B_out)) ^ 2)
      = Real.sqrt fpDevQErrSq + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
        + Real.sqrt (fpPBiasBacklogSq B_out W_out_reg B_out) := by
    rw [hsq1]; exact Real.sqrt_sq (by positivity)
  have hsq3 : Real.sqrt ((Real.sqrt ((Real.sqrt ((Real.sqrt fpDevQErrSq
        + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))) ^ 2)
        + Real.sqrt (fpPBiasBacklogSq B_out W_out_reg B_out)) ^ 2)
        + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_out * (1 + fpHostSwRateMean * W_out))) ^ 2)
      = Real.sqrt fpDevQErrSq + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
        + Real.sqrt (fpPBiasBacklogSq B_out W_out_reg B_out)
        + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_out * (1 + fpHostSwRateMean * W_out)) := by
    rw [hsq2]; exact Real.sqrt_sq (by positivity)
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
  set W_out_reg : ℝ := Real.exp maxClockLogRate
    * (((2 * h : ℕ) : ℝ) * blkDur + dep.speakerLead r)
  set B_out : ℝ := outPBiasBacklogCap dep knobs r
  set C_bad : ℝ := outBadCap dep knobs r
  have hCbad_nn : 0 ≤ C_bad := outBadCap_nonneg dep hk r
  set covF : ℝ := outBlockCovFactor dep knobs r
  have hcov_nn : 0 ≤ covF := outBlockCovFactor_nonneg dep hk r
  set cleanRms : ℝ :=
    Real.sqrt fpDevQErrSq
    + Real.sqrt (((L_win : ℝ) * fpDevGpErrPow6Sharp) ^ (1 / 3 : ℝ))
    + Real.sqrt (fpPBiasBacklogSq B_out W_out_reg B_out)
    + Real.sqrt (fpDevBiasAmpSq * fpDevBiasWinProb W_out * (1 + fpHostSwRateMean * W_out))
    + Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * blkDur
        * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSqSharp)
  set outProb : ℝ := fpDevOutCountTail (2 * h + 1) (h + 1) (min (h + 1) 18)
  set M : Time → ℕ := outBlockHorizon dep knobs r
  -- Quadrature split of `(outDevErrAt b)^2` into `g1 p b`
  let g1 : UnifiedSpace H R → ℕ → ℝ≥0∞ := fun p b =>
    ENNReal.ofReal ((outCleanEnv dep knobs r p b) ^ 2)
      + (if b < 2 * h then ENNReal.ofReal (C_bad ^ 2) else 0)
      + ({p' : UnifiedSpace H R | outBadOut dep knobs r p' b}).indicator
          (fun _ => ENNReal.ofReal (C_bad ^ 2)) p
  have hg1_m : ∀ b, Measurable fun p => g1 p b := fun b =>
    ((ENNReal.measurable_ofReal.comp ((measurable_outCleanEnv dep knobs r b).pow_const 2)).add
      measurable_const).add (measurable_const.indicator (measurableSet_outBadOut dep knobs r b))
  have hpt_sq : ∀ p b, ENNReal.ofReal ((outDevErrAt dep knobs r p b) ^ 2) ≤ g1 p b := fun p b => by
    unfold outDevErrAt
    by_cases hbad : b < 2 * h ∨ outBadOut dep knobs r p b
    · rw [ite_eq_left hbad]
      rcases hbad with hlt | hout
      · dsimp only [g1]; rw [ite_eq_left hlt]
        exact le_trans (le_add_left le_rfl) (le_add_right le_rfl)
      · dsimp only [g1]; rw [Set.indicator_of_mem hout]
        exact le_add_left le_rfl
    · rw [ite_eq_right hbad]; dsimp only [g1]
      have hmin_sq : (min C_bad (outCleanEnv dep knobs r p b)) ^ 2
          ≤ (outCleanEnv dep knobs r p b) ^ 2 := by
        have hnn : 0 ≤ min C_bad (outCleanEnv dep knobs r p b) :=
          le_min hCbad_nn (outCleanEnv_nonneg dep knobs r p b)
        exact pow_le_pow_left₀ hnn (min_le_right _ _) 2
      exact (ENNReal.ofReal_le_ofReal hmin_sq).trans
        (le_trans (le_add_right le_rfl) (le_add_right le_rfl))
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
  -- Split the integrated `accruedFrames` into `F_start + F_g1` for all `T ≥ 0`
  let F_start : Time → ℝ≥0∞ := fun _ => ∫⁻ p, Z_start p ∂unifiedMeasure
  let F_g1 : Time → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (covF * blkDur) * ∫⁻ p, ∑ b ∈ Finset.range (M T), g1 p b ∂unifiedMeasure
  have hEv_split : ∀ᶠ T : Time in atTop,
      (∫⁻ p, (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal ((speakerOutDevErrFrame dep lookahead c knobs r p n) ^ 2)) T
        ∂unifiedMeasure)
        ≤ F_start T + F_g1 T := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    have hpt : ∀ p, (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal ((speakerOutDevErrFrame dep lookahead c knobs r p n) ^ 2)) T
        ≤ Z_start p
          + ENNReal.ofReal (covF * blkDur) * ∑ b ∈ Finset.range (M T), g1 p b := fun p => by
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
            + ((outStartBlockShift dep r p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_bad ^ 2) := by
        rw [add_assoc, Finset.sum_range_add]
        have hhead : ∑ b ∈ Finset.range (M T), ENNReal.ofReal ((outDevErrAt dep knobs r p b) ^ 2)
            ≤ ∑ b ∈ Finset.range (M T), g1 p b :=
          Finset.sum_le_sum fun b _ => hpt_sq p b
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
      refine h2.trans ((mul_le_mul_of_nonneg_left hsum_split zero_le).trans ?_)
      rw [mul_add, add_comm]
      exact add_le_add (hZ_start_ge p) le_rfl
    have hm_Z : Measurable Z_start := measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (continuous_abs.measurable.comp
        ((Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r 0))).add
        measurable_const))
    refine (lintegral_mono hpt).trans_eq ?_
    dsimp only [F_start, F_g1]
    rw [lintegral_add_left (f := Z_start) hm_Z,
      lintegral_const_mul' (ENNReal.ofReal (covF * blkDur)) _ ENNReal.ofReal_ne_top]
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
  -- Bound the 2 `longRun` pieces: `F_start`, `F_g1`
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
  have htot := (longRun_mono_eventually_out hEv_split).trans
    ((longRun_add_le F_start F_g1).trans (add_le_add hlr_start hlr_g1))
  refine htot.trans_eq ?_
  rw [zero_add]
  rfl

end PlaybackClosedLoopL2

end Unisono.Solutions.Tight

