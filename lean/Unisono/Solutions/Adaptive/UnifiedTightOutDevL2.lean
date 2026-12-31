-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightDevClosedLoop

@[expose] public noncomputable section

/-!
# Playback timestamp bounds

`playbackReadSq_le` bounds the full-window error envelope including
outliers for any supported population. It combines the two possible
branches of `outDevErrAt` at a fixed playback block.

For each covered frame the controller can use either endpoint of the
first covering pair. Charge its larger squared error to exactly one block.
The startup shift is integrable under the supplied Gaussian start law.
-/

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming
open Unisono.Spec.Processes
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (longRun_add_le unifiedWorld_out_sub_bounds unifiedWorld_capture_sub_bounds fp_measurable_hostRegime isHostPauseHyperCoord isHostPauseDynCoord)

open Unisono.Solutions.Adaptive.Unified (lintegral_sq_add_le_sqrt_add)

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false

/-! ## Section 1: Playback `outAt` Clock-Slip Envelope, Start Time & Coordinate Independence -/

section OutAtHelpers

/-- Sharp playback clock-slip envelope (`out_clockSlip_abs_le_env`):
for any speaker `r` and any output sample indices `k₁, k₂ : ℕ`,
`|r_h(out k₂) - r_h(out k₁) - (k₂ - k₁) / rate| ≤ exp(2κ) * (η_h + η_d) * |k₂ - k₁| / rate`. -/
theorem out_clockSlip_abs_le_env [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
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
      have hsub := Unisono.Spec.Streaming.clockAdvance_sub_bounds hcont hbd_g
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
      have hsub := Unisono.Spec.Streaming.clockAdvance_sub_bounds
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
theorem out_clockSlip_abs_le_det [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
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
    have hclk := Unisono.Spec.Streaming.clockAdvance_sub_bounds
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

private theorem outAt_eq_of_hyper_eq [WorldPrior ℝ] (dep : Deployment H R) (r : Fin R)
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

private theorem outAt_eq_of_dyn_eq [WorldPrior ℝ] (dep : Deployment H R) (r : Fin R)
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

private theorem requestAt_eq_of_hyper_eq [WorldPrior ℝ] (dep : Deployment H R) (r : Fin R)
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

private theorem requestAt_eq_of_dyn_eq [WorldPrior ℝ] (dep : Deployment H R) (r : Fin R)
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

private theorem requestAt_mono [WorldPrior ℝ] (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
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

private theorem outAt_sub_requestAt_bounds [WorldPrior ℝ] (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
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
  have hsub := Unisono.Spec.Streaming.clockAdvance_sub_bounds hcont hbd hle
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

/-- A block of L samples can own frames from L+1 adjacent pairs.
One rounding allowance covers the whole interval of possible starts. -/
def outBlockCovFactor (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  Real.exp maxClockLogRate
    * (1 + knobs.speedBound + (2 + knobs.speedBound) / (cfg.outBlock r : ℝ))

/-- Window maximum of squared GP timestamp error over playback blocks `[b - 2*h, b]`. -/
def outGpWinMaxSq [WorldPrior ℝ] (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let I := Finset.Icc (b - 2 * h) b
  I.sup' (Finset.nonempty_Icc.mpr (by omega)) fun b' =>
    (devGpErrAt dep (some (dep.device r))
      (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r)) p) ^ 2

/-- Joint squared envelope for the pause response and backlog over playback blocks
`[b - 2*h, b]` (`devPBiasBlWinSq` with `B_out = outPBiasBacklogCap`). -/
def outPBiasBlWinSq [WorldPrior ℝ] (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let L := cfg.outBlock r
  devPBiasBlWinSq dep (some (dep.device r)) (outPBiasBacklogCap dep knobs r)
    (fun q => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r (b - 2 * h))
    (fun q => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (b * L))
    (fun q => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r ((b + 1) * L)) p

/-- Sharp `W_0`-lookback persistent-bias squared-envelope over playback blocks `[b - 2*h, b]`. -/
def outBiasStepWinSq [WorldPrior ℝ] (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let L := cfg.outBlock r
  devBiasStepWinSq dep (some (dep.device r))
    (fun q => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r ((b - 2 * h) * L))
    (fun q => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (b * L)) p

/-- Clean-event playback timestamp error envelope at speaker `r`, block `b` (step-independent). -/
def outCleanEnv [WorldPrior ℝ] (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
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
def outBadOut [WorldPrior ℝ] (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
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
def outDevErrAt [WorldPrior ℝ] (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : ℝ :=
  let h := knobs.devWinHalf
  @ite ℝ (b < 2 * h ∨ outBadOut dep knobs r p b)
    (Classical.propDecidable _) (outBadCap dep knobs r) (min (outBadCap dep knobs r)
      (outCleanEnv dep knobs r p b))

/-- Frame-indexed playback device error bound for `unifiedTightSolution` at speaker `r`, frame `n`:
`max` of `outDevErrAt` over the two endpoints `{k0 / L, (k0 + 1) / L}` of the first covering
sample `k0 = Nat.find hcov` (zero when frame `n` is not covered). -/
noncomputable def speakerOutDevErrFrame [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (r : Fin R) (p : UnifiedSpace H R) (n : ℕ) : ℝ :=
  let σ := unifiedTightSolution dep lookahead c knobs
  let w := unifiedWorld dep p
  let L := (AlgConfig.ofDeployment dep).outBlock r
  @dite ℝ (∃ k, Covers (σ.plays w lookahead r) k n) (Classical.propDecidable _)
    (fun hcov =>
      let k0 := @Nat.find _ (Classical.decPred _) hcov
      max (outDevErrAt dep knobs r p (k0 / L)) (outDevErrAt dep knobs r p ((k0 + 1) / L)))
    (fun _ => 0)

/-- Convert the full-window read moment to the allowance for covered frames. -/
def fpOutDevL2Sq [WorldPrior ℝ] (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) : ℝ :=
  outBlockCovFactor dep knobs r
    * (Real.exp maxClockLogRate * playbackReadSq (AlgConfig.ofDeployment dep) knobs r)

theorem playbackFrameSq_real [WorldPrior ℝ] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) :
    playbackFrameSq (AlgConfig.ofDeployment dep) knobs r = fpOutDevL2Sq dep knobs r := by
  have two : (sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  unfold playbackFrameSq playbackCoverage fpOutDevL2Sq outBlockCovFactor
  rw [two, maxClockLogRateK_eq]
  rfl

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

theorem playbackReadSq_nonneg [WorldPrior ℝ] (cfg : AlgConfig H R ℝ)
    (knobs : TightKnobs ℝ) (r : Fin R) : 0 ≤ playbackReadSq cfg knobs r := by
  unfold playbackReadSq TimestampTerms.fullWindowSq
  exact add_nonneg (mul_self_nonneg _) (mul_nonneg (mul_self_nonneg _) (outlierMajority_nonneg _))

theorem fpOutDevL2Sq_nonneg [WorldPrior ℝ] (dep : Deployment H R) {knobs : TightKnobs ℝ}
    (hk : TightKnobsValid knobs) (r : Fin R) : 0 ≤ fpOutDevL2Sq dep knobs r :=
  mul_nonneg (outBlockCovFactor_nonneg dep hk r)
    (mul_nonneg (Real.exp_pos _).le (playbackReadSq_nonneg _ _ _))

theorem outDevErrAt_le_outBadCap [WorldPrior ℝ] (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) :
    outDevErrAt dep knobs r p b ≤ outBadCap dep knobs r := by
  unfold outDevErrAt
  by_cases hbad : b < 2 * knobs.devWinHalf ∨ outBadOut dep knobs r p b
  · rw [ite_eq_left hbad]
  · rw [ite_eq_right hbad]; exact min_le_left _ _

private theorem outCleanEnv_nonneg [pop : WorldPrior ℝ] [TimingSupport pop]
    (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R)
    (p : UnifiedSpace H R) (b : ℕ) : 0 ≤ outCleanEnv dep knobs r p b := by
  unfold outCleanEnv
  have hq : 0 ≤ devQErrEnv p (some (dep.device r)) := by
    exact devQErrEnv_nonneg ..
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

theorem outDevErrAt_nonneg [pop : WorldPrior ℝ] [TimingSupport pop]
    (dep : Deployment H R) {knobs : TightKnobs ℝ}
    (hk : TightKnobsValid knobs) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) :
    0 ≤ outDevErrAt dep knobs r p b := by
  unfold outDevErrAt
  by_cases hbad : b < 2 * knobs.devWinHalf ∨ outBadOut dep knobs r p b
  · rw [ite_eq_left hbad]; exact outBadCap_nonneg dep hk r
  · rw [ite_eq_right hbad]; exact le_min (outBadCap_nonneg dep hk r) (outCleanEnv_nonneg dep knobs r p b)

/-- Deterministic universal cap on `|outOriginExact + k / rate - r_h(out k)|`: holds for ALL
non-xrun played samples (`k ∈ block b`, `asked b < out k`), even when `b < 2 * h` or bad events
occur. -/
private theorem abs_outOrigin_sub_out_le_outBadCap [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R)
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
theorem abs_outOrigin_sub_out_le_outDevErrAt [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R)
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
      split
      · rename_i ho
        exact (hb'_not_out ho).elim
      rw [add_zero]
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
      have hpB_mul : _ ≤ Real.sqrt (outPBiasBlWinSq dep knobs r b p) :=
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
      refine (htri4 _ _ _ _).trans ?_
      exact (add_le_add (add_le_add (add_le_add hgp_le hq_le) hpB_mul) hdb_le).trans_eq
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
theorem abs_outOrigin_sub_out_le_speakerOutDevErrFrame [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R)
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

/-- The playback clock may depend on oscillator draws. Its frame times ignore
the report marks and both Gaussian drivers. -/
theorem reportSixth_playback [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
    (dep : Deployment H R) (r : Fin R) (k : ℕ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((devGpErrAt dep (some (dep.device r))
      (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k) p) ^ 6)
      ∂unifiedMeasure ≤ ENNReal.ofReal fpDevGpErrPow6Sharp :=
  unified_devGpErr_pow6_sharp_le dep (some (dep.device r)) ((Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r k)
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

private theorem measurable_outGpErrAt [pop : WorldPrior ℝ] [TimingSupport pop]
    [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b' : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      devGpErrAt dep (some (dep.device r))
        (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
          (b' * (AlgConfig.ofDeployment dep).outBlock r)) p := by
  exact Unisono.Solutions.Adaptive.Unified.measurable_devReportGpErr dep (some (dep.device r))
    ((Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _)

private theorem measurable_outGpWinMaxSq [pop : WorldPrior ℝ] [TimingSupport pop]
    [DecidableEq H] (dep : Deployment H R)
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

private theorem measurable_outCleanEnv [pop : WorldPrior ℝ] [TimingSupport pop]
    [DecidableEq H] (dep : Deployment H R)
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

private theorem measurableSet_outBadOut [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    MeasurableSet {p : UnifiedSpace H R | outBadOut dep knobs r p b} := by
  set cfg := AlgConfig.ofDeployment dep
  set h := knobs.devWinHalf
  have hm_out : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  exact measurableSet_devOut_count dep (some (dep.device r)) (Finset.Icc (b - 2 * h) b) (h + 1)
    (τ := fun j p => PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * cfg.outBlock r))
    (fun j _ => hm_out j)

theorem playbackPauseSpans_real (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) :
    let cfg := AlgConfig.ofDeployment dep
    let h := knobs.devWinHalf
    let W_out_reg : ℝ := Real.exp maxClockLogRate
      * (((2 * h : ℕ) : ℝ) * cfg.outBlockDur r + dep.speakerLead r)
    let B_out : ℝ := outPBiasBacklogCap dep knobs r
    playbackPauseSpans (AlgConfig.ofDeployment dep) knobs r = (B_out, W_out_reg, B_out) := by
  unfold playbackPauseSpans
  rw [maxClockLogRateK_eq]
  rfl

/-- Pause error over the actual request and output times. A block may
accumulate new work after its timestamp mark has been selected. -/
theorem pauseWindow_playback [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
    (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (outPBiasBlWinSq dep knobs r b p) ∂unifiedMeasure
      ≤ ENNReal.ofReal (pauseWindow (playbackPauseSpans (AlgConfig.ofDeployment dep) knobs r)) := by
  rw [playbackPauseSpans_real, pauseWindow_real]
  let cfg := AlgConfig.ofDeployment dep
  let h := knobs.devWinHalf
  let W_out_reg : ℝ := Real.exp maxClockLogRate
    * (((2 * h : ℕ) : ℝ) * cfg.outBlockDur r + dep.speakerLead r)
  let B_out : ℝ := outPBiasBacklogCap dep knobs r
  have hm_out : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  have hm_req : ∀ j : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j := fun j =>
    measurable_requestAt dep r j
  have hbd_nn : 0 ≤ cfg.outBlockDur r := (outBlockDur_pos dep r).le
  have hB_nn : 0 ≤ B_out := outPBiasBacklogCap_nonneg dep knobs r
  have hWreg_nn : 0 ≤ W_out_reg := by
    have := (dep.speakerLead_pos r).le; dsimp only [W_out_reg]; positivity
  have hle_inc : ∀ p : UnifiedSpace H R,
      PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r (b - 2 * h)
        ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r ((b + 1) * cfg.outBlock r) :=
    fun p => (outAt_sub_requestAt_bounds dep p r (by omega)).1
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

private theorem unified_outCleanEnv_sq_le [pop : WorldPrior ℝ] [TimingSupport pop]
    [DecidableEq H] (dep : Deployment H R)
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
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSq)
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
  -- Bound the maximum over the report window by the marginal sixth moments.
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
      reportSixth_playback dep r (b' * cfg.outBlock r)
    have hmax_bd := lintegral_finset_max_sq_le_pow6 I hm_gp hfp6_pos h6
      (measurable_outGpWinMaxSq dep knobs r b) hnn hcube
    refine hmax_bd.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hcard hfp6_pos.le) (by norm_num)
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
    have hb := pauseWindow_playback dep knobs r b
    rw [playbackPauseSpans_real, pauseWindow_real] at hb
    exact hb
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
        have hsub := (Unisono.Solutions.Adaptive.Unified.unifiedWorld_out_sub_bounds dep p r hidx).2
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
        exact h2.trans_eq (mul_assoc _ _ _).symm)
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
      ≤ ENNReal.ofReal (((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSq) ^ 2) := by
    have hm_hce : Measurable fun p : UnifiedSpace H R => hostClockRateEnv p (dep.host r) := by
      unfold hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.logNorm
        extractHyper extractHyperCoord extractDyn extractDynCoord
      fun_prop
    have h1 := lintegral_sq_add_le_sqrt_add hm_hce fpHostLogRateSq_nonneg
      (mul_nonneg (by norm_num) fpHostLogRateSq_nonneg)
      (unified_hostClockRateEnv_sq_lintegral_le (dep.host r))
      (unified_devClockRateEnv_sq_lintegral_le dep (some (dep.device r)))
    refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [Real.sqrt_mul (by norm_num)]; ring
  have hSl_sq : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((Real.exp (2 * maxClockLogRate)
        * (hostClockRateEnv p (dep.host r) + devClockRateEnv dep p (some (dep.device r)))
        * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSq)) ^ 2) := by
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
    have := fpDevBiasAmpSq_pos; positivity
  have h12 := lintegral_sq_add_le_sqrt_add hm_q fpDevQErrSq_pos.le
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
        * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSq)) ^ 2)
      = Real.exp (2 * maxClockLogRate) * ((2 * h + 1 : ℕ) : ℝ) * cfg.outBlockDur r
          * ((1 + Real.sqrt 2) * Real.sqrt fpHostLogRateSq) :=
    Real.sqrt_sq (by positivity)
  rw [hsq3, hsq4]

/-- Unconditional second moment of the playback envelope at any block.
A corrupted majority is charged separately. -/
theorem timestampWindow_playback [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
    (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((outCleanEnv dep knobs r p b) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((playbackTimestampTerms (AlgConfig.ofDeployment dep) knobs r).rms ^ 2) := by
  unfold playbackTimestampTerms
  rw [playbackPauseSpans_real, maxClockLogRateK_eq]
  dsimp only
  rw [timestampRms_real (Nat.succ_pos _)]
  exact unified_outCleanEnv_sq_le dep knobs r b

theorem unified_outBadOut_prob_le [pop : WorldPrior ℝ] [TimingSupport pop]
    [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) {b : ℕ} (hb : 2 * knobs.devWinHalf ≤ b) :
    let h := knobs.devWinHalf
    unifiedMeasure {p : UnifiedSpace H R | outBadOut dep knobs r p b}
      ≤ ENNReal.ofReal (outlierMajority h) := by
  intro h
  set cfg := AlgConfig.ofDeployment dep
  have hm_out : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r) := fun b' =>
    (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).out r _
  have hcard : (Finset.Icc (b - 2 * h) b).card = 2 * h + 1 := by rw [Nat.card_Icc]; omega
  have hbd := unified_devOut_majority_le dep (some (dep.device r)) (Finset.Icc (b - 2 * h) b)
    h hcard
    (τ := fun b' p => PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b' * cfg.outBlock r))
    (fun b' _ => hm_out b')
    (fun b' _ c _ θ ω₁ ω₂ hne' => outAt_eq_of_dyn_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (hne' _ (by simp)) (fun k => hne' _ (by simp)))
    (fun b' _ m θ₁ θ₂ ω hne' => outAt_eq_of_hyper_eq dep r _ (hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)) (hne' _ (by simp))
      (fun k => hne' _ (by simp)) (fun k => hne' _ (by simp)))
  exact hbd

section PlaybackReadMoments
set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [TimingSupport pop]

omit pop in
theorem playbackClampCap_real (dep : Deployment H R) (knobs : TightKnobs ℝ) (r : Fin R) :
    playbackClampCap (AlgConfig.ofDeployment dep) knobs r = outBadCap dep knobs r := by
  have two : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  unfold playbackClampCap
  rw [two, maxClockLogRateK_eq]
  rfl

theorem measurable_outDevErrAt [DecidableEq H] (dep : Deployment H R)
    (knobs : TightKnobs ℝ) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => outDevErrAt dep knobs r p b := by
  unfold outDevErrAt
  exact Measurable.ite
    ((MeasurableSet.const (b < 2 * knobs.devWinHalf)).union (measurableSet_outBadOut dep knobs r b))
    measurable_const (measurable_const.min (measurable_outCleanEnv dep knobs r b))

/-- The full playback window includes the deterministic clamp on a bad
majority. The clean branch can only decrease under the same clamp. -/
theorem playbackReadSq_le [DecidableEq H] (dep : Deployment H R)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (r : Fin R) {b : ℕ}
    (hb : 2 * knobs.devWinHalf ≤ b) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (outDevErrAt dep knobs r p b ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (playbackReadSq (AlgConfig.ofDeployment dep) knobs r) := by
  unfold playbackReadSq
  rw [playbackClampCap_real]
  refine timestampRead_sq_le (measurable_outCleanEnv dep knobs r b)
    (measurableSet_outBadOut dep knobs r b) (outlierMajority_nonneg _)
    (timestampWindow_playback dep knobs r b) (unified_outBadOut_prob_le dep knobs r hb) ?_ ?_
  · intro p hp
    change ¬ outBadOut dep knobs r p b at hp
    simp only [outDevErrAt, not_lt.mpr hb, hp, or_self, ↓reduceIte]
    exact pow_le_pow_left₀ (le_min (outBadCap_nonneg dep hk r)
      (outCleanEnv_nonneg dep knobs r p b)) (min_le_right _ _) 2
  · intro p hp
    change outBadOut dep knobs r p b at hp
    simp only [outDevErrAt, hp, or_true, ↓reduceIte, le_refl]

end PlaybackReadMoments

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
def outStartBlockShift [WorldPrior ℝ] (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) : ℕ :=
  let cfg := AlgConfig.ofDeployment dep
  Nat.ceil (Real.exp maxClockLogRate
    * max 0 (-PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r 0)
    / cfg.outBlockDur r)

private theorem pairStart_mem {k b L : ℕ} (hL : 0 < L)
    (h : k / L = b ∨ (k + 1) / L = b) :
    k ∈ Finset.Ico (b * L - 1) (b * L - 1 + (L + 1)) := by
  have bounds (i : ℕ) (hi : i / L = b) : b * L ≤ i ∧ i < b * L + L := by
    rw [← hi]
    refine ⟨Nat.div_mul_le_self i L, ?_⟩
    have hu := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (i / L))
    rwa [Nat.succ_eq_add_one, add_mul, one_mul] at hu
  rw [Finset.mem_Ico]
  rcases h with h | h
  · have := bounds k h
    omega
  · have := bounds (k + 1) h
    omega

/-- Sum the larger endpoint charge over captured frames. A pair crossing
a block boundary contributes to just one block, including when tied. -/
theorem accruedFrames_max_k0_le_sum_outBlocks [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R)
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
    have h0 : w.source.capture 0 = 0 :=
      Unisono.Solutions.Adaptive.Unified.unifiedWorld_capture_zero dep p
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
  -- Count starts of adjacent pairs using the controller's speed bound.
  have hstep_adj : ∀ {k : ℕ} {x y : ℝ},
      σ.plays w lookahead r k = some x → σ.plays w lookahead r (k + 1) = some y →
      0 < y - x ∧ y - x ≤ 1 + knobs.speedBound := fun {k x y} hx hy => by
    have hadj := unifiedTightSolution_adj_step dep lookahead c knobs hk.speedBound_nonneg w lookahead r hx hy
    have hu1 : knobs.speedBound < 1 := hk.speedBound_lt_one
    rw [abs_le] at hadj
    exact ⟨by linarith, by linarith⟩
  have hsum_ST : ∑ n ∈ S_T, fFrame n
      ≤ ENNReal.ofReal ((L : ℝ) * (1 + knobs.speedBound) + 2 + knobs.speedBound)
        * ∑ b ∈ Finset.range (M_tot + 1), F b := by
    let idxOf : ℕ → ℕ := fun n =>
      @dite ℕ (∃ k, Covers (σ.plays w lookahead r) k n) (Classical.propDecidable _)
        (fun hcov => @Nat.find _ (Classical.decPred _) hcov) (fun _ => 0)
    let charge (n : ℕ) :=
      if F (idxOf n / L) < F ((idxOf n + 1) / L) then (idxOf n + 1) / L else idxOf n / L
    have pair (n : ℕ) : idxOf n / L = charge n ∨ (idxOf n + 1) / L = charge n := by
      unfold charge
      split <;> simp
    have hpt_f : ∀ n ∈ S_T, fFrame n = F (charge n) := fun n hn => by
      obtain ⟨_, _, hcov⟩ := Finset.mem_filter.mp hn
      dsimp only [fFrame, charge, idxOf]
      simp only [dite_eq_left hcov]
      split
      · exact max_eq_right (le_of_lt (by assumption))
      · exact max_eq_left (le_of_not_gt (by assumption))
    have hmaps : ∀ n ∈ S_T, charge n ∈ Finset.range (M_tot + 1) := fun n hn => by
      obtain ⟨_, _, hcov⟩ := Finset.mem_filter.mp hn
      have h0 : idxOf n / L < M_tot := by
        dsimp only [idxOf]
        rw [dite_eq_left hcov]
        exact hk0_lt n hn hcov
      rw [Finset.mem_range]
      rcases pair n with he | he
      · rw [← he]
        omega
      · rw [← he, Nat.div_lt_iff_lt_mul hL_pos, add_mul, one_mul]
        have := (Nat.div_lt_iff_lt_mul hL_pos).mp h0
        omega
    rw [Finset.sum_congr rfl hpt_f, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    let S := S_T.filter (fun n => charge n = b)
    have hfiber_eq : ∑ n ∈ S, F (charge n) = (S.card : ℝ≥0∞) * F b := by
      rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfiber_eq]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard := card_covered_in_block_le (plays := σ.plays w lookahead r)
      hk.speedBound_nonneg hstep_adj (b * L - 1) (L + 1) S fun n hn => by
        obtain ⟨hnS, he⟩ := Finset.mem_filter.mp hn
        obtain ⟨_, _, hcov⟩ := Finset.mem_filter.mp hnS
        have hp := pair n
        rw [he] at hp
        dsimp only [idxOf] at hp
        rw [dite_eq_left hcov] at hp
        obtain ⟨x, y, hx, hy, _, _, hxn, hny⟩ := @Nat.find_spec _ (Classical.decPred _) hcov
        exact ⟨_, pairStart_mem hL_pos hp, x, y, hx, hy, hxn, hny⟩
    refine hcard.trans_eq ?_
    push_cast
    ring
  refine htsum_le.trans ((mul_le_mul_of_nonneg_left hsum_ST zero_le).trans_eq ?_)
  have hu := hk.speedBound_nonneg
  have hr := dep.rate_pos
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold outBlockCovFactor AlgConfig.outBlockDur
  change (Real.exp maxClockLogRate / dep.rate)
      * ((L : ℝ) * (1 + knobs.speedBound) + 2 + knobs.speedBound)
    = Real.exp maxClockLogRate
      * (1 + knobs.speedBound + (2 + knobs.speedBound) / (L : ℝ)) * ((L : ℝ) / dep.rate)
  field_simp [hL_posR.ne', dep.rate_pos.ne']
  ring

/-- Long-run playback timestamp envelope under the supplied law. -/
theorem unifiedTightSolution_outDev_longRun_sq_le [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R)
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
  set C_bad : ℝ := outBadCap dep knobs r
  have hCbad_nn : 0 ≤ C_bad := outBadCap_nonneg dep hk r
  set covF : ℝ := outBlockCovFactor dep knobs r
  have hcov_nn : 0 ≤ covF := outBlockCovFactor_nonneg dep hk r
  set readSq := playbackReadSq cfg knobs r
  have hread : 0 ≤ readSq := playbackReadSq_nonneg _ _ _
  set M : Time → ℕ := outBlockHorizon dep knobs r
  let g1 : UnifiedSpace H R → ℕ → ℝ≥0∞ := fun p b => ENNReal.ofReal (outDevErrAt dep knobs r p b ^ 2)
  have hg1_m : ∀ b, Measurable fun p => g1 p b := fun b =>
    ENNReal.measurable_ofReal.comp ((measurable_outDevErrAt dep knobs r b).pow_const 2)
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
  -- Only starts before capture zero increase the output horizon.
  let early (p : UnifiedSpace H R) := max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))
  have hmEarly : Measurable early := by
    change Measurable fun p : UnifiedSpace H R =>
      max (0 : ℝ) (-(pop.startupStd * p.2 (.devStartG (dep.device r))))
    fun_prop
  have hint : ∫⁻ p, ENNReal.ofReal (early p) ∂unifiedMeasure < ⊤ := by
    simp only [early, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
    rw [Unisono.Solutions.Adaptive.Unified.earlyStartMean]
    exact ENNReal.ofReal_lt_top
  let Z_start : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (covF * blkDur * C_bad ^ 2) *
      (ENNReal.ofReal (Real.exp maxClockLogRate / blkDur) * ENNReal.ofReal (early p) +
        ENNReal.ofReal 2)
  have hZ_start_ge : ∀ p,
      ENNReal.ofReal (covF * blkDur)
        * (((outStartBlockShift dep r p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_bad ^ 2))
        ≤ Z_start p := fun p => by
    have h1 : ENNReal.ofReal (covF * blkDur)
          * (((outStartBlockShift dep r p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_bad ^ 2))
        = ENNReal.ofReal (covF * blkDur * C_bad ^ 2)
          * ENNReal.ofReal ((outStartBlockShift dep r p + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (mul_nonneg hcov_nn hbd_pos.le)]; ring
    have he : 0 ≤ early p := le_max_left _ _
    have hmul : 0 ≤ Real.exp maxClockLogRate / blkDur := by positivity
    unfold Z_start
    rw [h1, ← ENNReal.ofReal_mul hmul, ← ENNReal.ofReal_add (mul_nonneg hmul he) (by norm_num)]
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
    dsimp only [outStartBlockShift]
    rw [outAt_zero _ _ (extractRegular p.1 p.2), mul_div_right_comm]
    push_cast
    have hlt := Nat.ceil_lt_add_one (mul_nonneg hmul he)
    change (⌈Real.exp maxClockLogRate / blkDur * early p⌉₊ : ℝ) + 1 ≤ _
    linarith only [hlt]
  have hmStart : Measurable fun p =>
      ENNReal.ofReal (Real.exp maxClockLogRate / blkDur) * ENNReal.ofReal (early p) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hmEarly)
  have hm_Z : Measurable Z_start := measurable_const.mul (hmStart.add measurable_const)
  have hZ_start_lt_top : ∫⁻ p, Z_start p ∂unifiedMeasure < ⊤ := by
    unfold Z_start
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmStart,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint, ENNReal.ofReal_lt_top⟩)
  -- Separate the random startup shift from the deterministic block horizon.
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
          le_rfl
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
      ≤ ENNReal.ofReal (covF * (Real.exp maxClockLogRate * readSq)) := by
    have hEv1 : ∀ᶠ T : Time in atTop,
        F_g1 T ≤ ENNReal.ofReal
          ((covF * (Real.exp maxClockLogRate * readSq)) * T
            + covF * blkDur * (C_M * readSq
              + ((2 * h : ℕ) : ℝ) * (C_bad ^ 2))) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
      dsimp only [F_g1]
      rw [lintegral_finset_sum_meas_out unifiedMeasure _ _ fun b _ => hg1_m b]
      have hterm : ∀ b ∈ Finset.range (M T),
          ∫⁻ p, g1 p b ∂unifiedMeasure
            ≤ ENNReal.ofReal readSq
              + (if b < 2 * h then ENNReal.ofReal (C_bad ^ 2) else 0) := fun b _ => by
        by_cases hlt : b < 2 * h
        · rw [ite_eq_left hlt]
          refine le_add_left ?_
          simp only [g1, outDevErrAt, show b < 2 * knobs.devWinHalf from hlt,
            true_or, ↓reduceIte, lintegral_const, measure_univ, mul_one]
          exact le_rfl
        · rw [ite_eq_right hlt, add_zero]
          exact playbackReadSq_le dep hk r (not_lt.mp hlt)
      have hsum_bd : ∑ b ∈ Finset.range (M T), ∫⁻ p, g1 p b ∂unifiedMeasure
          ≤ ENNReal.ofReal ((M T : ℝ) * readSq
              + ((2 * h : ℕ) : ℝ) * (C_bad ^ 2)) := by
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
        rw [← ENNReal.ofReal_natCast (M T), ← ENNReal.ofReal_natCast (2 * h),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_left hsum_bd zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hM1 := mul_le_mul_of_nonneg_right (hM_le T hT)
        (by positivity : 0 ≤ readSq)
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add hM1 (le_refl (((2 * h : ℕ) : ℝ) * (C_bad ^ 2))))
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

section SelectedTimestamps

open Unisono.Solutions.Adaptive (asked_step_eq block_le)
variable [DecidableEq H]

/-- One of the two samples used to interpolate a frame, with the callback
that produced it. All fields refer to the transport trace. -/
structure PlayedEndpoint {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (r : Fin R) (n : ℕ) where
  first : ℕ
  k : ℕ
  b : ℕ
  m : ℕ
  x : ℝ
  covers : Covers (σ.plays w la r) first n
  minimal : ∀ j < first, ¬ Covers (σ.plays w la r) j n
  pair : k = first ∨ k = first + 1
  played : σ.plays w la r k = some x
  inBlock : k ∈ (w.speaker r).block b
  next : (σ.states w la m).askedNext r = b
  requested : earliest ((σ.states w la m).toState.key w) (σ.states w la m).toState.due
    = some (.asked r b)

private theorem sender_read_error (est sender raw host cap source level gate : ℝ)
    (hg : |est - cap - level| ≤ gate) :
    |sender - source - level| ≤ |(est - raw) - (sender - host)| +
      (|cap - source| + |raw - host|) + gate := by
  have he := abs_le.mp (le_refl |(est - raw) - (sender - host)|)
  have hc := abs_le.mp (le_refl |cap - source|)
  have hr := abs_le.mp (le_refl |raw - host|)
  exact abs_le.mpr ⟨by linarith only [he.2, hc.1, hr.2, (abs_le.mp hg).1],
    by linarith only [he.1, hc.2, hr.1, (abs_le.mp hg).2]⟩

variable [pop : WorldPrior ℝ] [TimingSupport pop]
    (dep : Deployment H R) (la : ℕ+) (c : Weights) (knobs : TightKnobs ℝ) (r : Fin R)

/-- Sum of the absolute timestamp errors before the host-to-sender clock
correction. The capture reference and playback origin are the reads used
at the actual callback. The play guard rules out the missing reference. -/
def endpointTimestampError (p : UnifiedSpace H R) (n : ℕ)
    (a : PlayedEndpoint (unifiedTightSolution dep la c knobs) (unifiedWorld dep p) la r n) : ℝ :=
  let w := unifiedWorld dep p
  let h := dep.host r
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c knobs
  let st := tightHostStateAt dep la c knobs w la h a.m
  let now := (w.clock h).read ((w.speaker r).asked a.b)
  let orig := stepAskedOrig1 cfg tp st now r ((w.speaker r).block a.b) ((w.speaker r).reported a.b)
  match st.capRef with
  | none => 0
  | some (ref, rd, _) =>
    let cap := sAdd rd (sMul (sSub a.x (AlgScalar.ofNat ref)) (sDiv s1 cfg.rate))
    |cap - (w.clock dep.sender).read (w.source.capture n)| +
      |orig + (a.k : ℝ) / dep.rate - (w.clock h).read ((w.speaker r).out a.k)|

/-- Worst endpoint of the first covering pair. An uncovered frame has
zero device charge here. Missed audio has a separate cost. -/
def playedTimestampSq (p : UnifiedSpace H R) (n : ℕ) : ℝ≥0∞ :=
  ⨆ a, ENNReal.ofReal ((endpointTimestampError dep la c knobs r p n a) ^ 2)

/-- Both interpolation endpoints have an actual request, even if the
two requests were handled in different blocks. -/
theorem playedEndpoint_exists (p : UnifiedSpace H R) {n k₀ k : ℕ}
    (hc : Covers ((unifiedTightSolution dep la c knobs).plays (unifiedWorld dep p) la r) k₀ n)
    (hm : ∀ j < k₀,
      ¬ Covers ((unifiedTightSolution dep la c knobs).plays (unifiedWorld dep p) la r) j n)
    (hp : k = k₀ ∨ k = k₀ + 1) :
    ∃ a : PlayedEndpoint (unifiedTightSolution dep la c knobs) (unifiedWorld dep p) la r n,
      a.k = k := by
  have hex : ∃ u, (unifiedTightSolution dep la c knobs).plays (unifiedWorld dep p) la r k =
      some u := by
    obtain ⟨x, y, hx, hy, _⟩ := hc
    rcases hp with rfl | rfl
    · exact ⟨x, hx⟩
    · exact ⟨y, hy⟩
  obtain ⟨u, hu⟩ := hex
  obtain ⟨b, m, he, hb, hn, _⟩ := unifiedTightSolution_plays_guard dep la c knobs
    (w := unifiedWorld dep p) rfl r hu
  exact ⟨⟨k₀, k, b, m, u, hc, hm, hp, hu, hb, hn, he⟩, rfl⟩

/-- Clock correction error left after separating the two device reads.
The true offset appears only in the analysis. -/
def endpointClockError (p : UnifiedSpace H R) (n : ℕ)
    (a : PlayedEndpoint (unifiedTightSolution dep la c knobs) (unifiedWorld dep p) la r n) : ℝ :=
  let w := unifiedWorld dep p
  let h := dep.host r
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c knobs
  let st := tightHostStateAt dep la c knobs w la h a.m
  let now := (w.clock h).read ((w.speaker r).asked a.b)
  let orig := stepAskedOrig1 cfg tp st now r ((w.speaker r).block a.b) ((w.speaker r).reported a.b)
  let sp := stepAskedSyncPair cfg h st orig
  let corrected := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat a.k) (sDiv s1 cfg.rate)))
  let t := (w.speaker r).out a.k
  |(corrected - (orig + (a.k : ℝ) / dep.rate)) - ((w.clock dep.sender).read t - (w.clock h).read t)|

/-- One endpoint of the first crossing used the frame's canonical command.
Keep the error in sender seconds so the same clock can center all speakers
before conversion to true time. -/
theorem unifiedTightSolution_playTime_sender {knobs : TightKnobs ℝ}
    (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) {n : ℕ} {t : Time}
    (hpt : (unifiedWorld dep p).playTime
      ((unifiedTightSolution dep la c knobs).plays (unifiedWorld dep p) la) r n = some t)
    (hready : dep.host r ≠ dep.sender
      ∨ tightStartupBlocks dep knobs * (AlgConfig.ofDeployment dep).capBlock ≤ n - 2) :
    let w := unifiedWorld dep p
    let read := (w.clock dep.sender).read
    let tp := tightParamsOfDeployment dep la c knobs
    ∃ (e : TightEpoch R) (a : PlayedEndpoint (unifiedTightSolution dep la c knobs) w la r n),
      canonicalEpochAt dep la c knobs w la n = some e ∧ GoodEpoch dep la c knobs p e ∧
      0 ≤ e.lv r ∧ |t - (w.speaker r).out a.k| ≤ Real.exp maxClockLogRate / dep.rate ∧
      |read ((w.speaker r).out a.k) - read (w.source.capture n) - e.lv r| ≤
        endpointClockError dep la c knobs r p n a + endpointTimestampError dep la c knobs r p n a
          + knobs.lqrGateFrac * tp.syncErrGate := by
  intro w read tp
  obtain ⟨e, k₀, k, b, m, bc, x, tgt, he, hg, hl, _, hc, hm, hp, hi, hx, hb, hn, hevent,
      _, _, _, _, hcr, _, _, hguard, _⟩ :=
    unifiedTightSolution_playTime_sub_canonical_le dep la c hk p (Fin.pos r) r hpt hready
  let a : PlayedEndpoint (unifiedTightSolution dep la c knobs) w la r n :=
    ⟨k₀, k, b, m, x, hc, hm, hp, hx, hb, hn, hevent⟩
  refine ⟨e, a, he, hg, hl, hi, ?_⟩
  dsimp only [endpointTimestampError, endpointClockError, a]
  rw [hcr]
  exact sender_read_error _ _ _ _ _ _ _ _ hguard

/-- For every played remote frame, separate the two device errors
from the clock estimate, guard width and clock stretch. Local
frames use the same split once their first scheduling window ends. -/
theorem unifiedTightSolution_playTime_error_split {knobs : TightKnobs ℝ}
    (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) {n : ℕ} {t : Time}
    (hpt : (unifiedWorld dep p).playTime
      ((unifiedTightSolution dep la c knobs).plays (unifiedWorld dep p) la) r n = some t)
    (hready : dep.host r ≠ dep.sender
      ∨ tightStartupBlocks dep knobs * (AlgConfig.ofDeployment dep).capBlock ≤ n - 2) :
    let w := unifiedWorld dep p
    let tp := tightParamsOfDeployment dep la c knobs
    ∃ (e : TightEpoch R) (a : PlayedEndpoint (unifiedTightSolution dep la c knobs) w la r n),
      canonicalEpochAt dep la c knobs w la n = some e ∧ GoodEpoch dep la c knobs p e ∧
      |t - (w.source.capture n + e.lv r)| ≤ Real.exp maxClockLogRate *
        (endpointClockError dep la c knobs r p n a + endpointTimestampError dep la c knobs r p n a
          + knobs.lqrGateFrac * tp.syncErrGate + (Real.exp maxClockLogRate - 1) * e.lv r)
        + Real.exp maxClockLogRate / dep.rate := by
  intro w tp
  obtain ⟨e, a, he, hg, hl, hi, hread⟩ :=
    unifiedTightSolution_playTime_sender dep la c r hk p hpt hready
  refine ⟨e, a, he, hg, ?_⟩
  have bound := synced_endpoint_sub_capture_le (κ := maxClockLogRate)
    (tOut := (w.speaker r).out a.k) (tCap := w.source.capture n)
    (eSync := 0) (eDevR := 0) (eDevS := 0)
    (by unfold maxClockLogRate; norm_num)
    (fun s u h => (unifiedWorld_clock_sub_bounds dep p dep.sender h).1)
    (fun s u h => (unifiedWorld_clock_sub_bounds dep p dep.sender h).2)
    (by rw [sub_self, abs_zero, add_zero]) (by rw [sub_self, abs_zero]) hread
  rw [zero_add, zero_add, zero_add, abs_of_nonneg hl] at bound
  rw [add_comm _ (Real.exp maxClockLogRate / dep.rate)]
  exact (abs_sub_le t ((w.speaker r).out a.k) _).trans (add_le_add hi bound)

variable {knobs}

/-- Verify the reference depth and kept block for the actual read. In
particular the duration of the first scheduling window is unrestricted. -/
theorem endpointTimestampError_le (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (n : ℕ) (a : PlayedEndpoint (unifiedTightSolution dep la c knobs) (unifiedWorld dep p) la r n) :
    endpointTimestampError dep la c knobs r p n a ∈ Set.Icc 0
      (capDevErrSup dep knobs p n + speakerOutDevErrFrame dep la c knobs r p n) := by
  let σ := unifiedTightSolution dep la c knobs
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  obtain ⟨b, m, he, hb, hn, _, ref, rd, tgt, hcr, _, hguard⟩ :=
    unifiedTightSolution_plays_guard dep la c knobs (w := w) rfl r a.played
  have hbeq : b = a.b := le_antisymm (block_le hb a.inBlock le_rfl) (block_le a.inBlock hb le_rfl)
  subst hbeq
  have hmeq : m = a.m := asked_step_eq σ w la hn he a.next a.requested
  subst hmeq
  have hdist : |(n : ℝ) - a.x| < 2 := by
    obtain ⟨x, y, hx, hy, _, hgap, hxn, hny⟩ := a.covers
    have hplay := a.played
    rcases a.pair with heq | heq
    · rw [heq, hx] at hplay
      rw [← Option.some.inj hplay, abs_of_nonneg (sub_nonneg.mpr hxn)]
      linarith only [hny, hgap]
    · rw [heq, hy] at hplay
      rw [← Option.some.inj hplay, abs_of_nonpos (sub_nonpos.mpr hny)]
      linarith only [hxn, hgap]
  obtain ⟨bc, _, href, hread⟩ :=
    (tightEpochInv_run dep la c hk p la (Fin.pos r) a.m).capRef_exact (dep.host r) ref rd tgt hcr
  subst ref
  subst rd
  have hkept := tightHostStateAt_capRef_kept dep la c knobs p la a.m (dep.host r)
    bc (capReadExact dep p knobs bc) tgt hcr
  unfold stepAskedGuard at hguard
  simp only [Bool.and_eq_true] at hguard
  have hdepth : |((bc * cfg.capBlock : ℕ) : ℝ) - a.x|
      ≤ (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) * dep.rate :=
    of_decide_eq_true hguard.2.1.2
  have hcap := abs_capTimeX_sub_capture_le_capDevErrSup dep hk p hkept hdist hdepth
  have halt : (w.speaker r).asked a.b < (w.speaker r).out a.k :=
    (σ.toUncoded la).asked_lt_out_of_plays w la a.inBlock (by
      rw [σ.toUncoded_plays_eq]
      exact a.played)
  have hout := abs_outOrigin_sub_out_le_speakerOutDevErrFrame dep la c hk p r
    a.covers a.minimal a.pair a.inBlock halt
  change (tightHostStateAt dep la c knobs w la (dep.host r) a.m).capRef = _ at hcr
  unfold endpointTimestampError
  dsimp only
  rw [hcr]
  dsimp only
  rw [stepAskedOrig1_eq_outOriginExact dep la c knobs p r a.next]
  exact ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), add_le_add hcap hout⟩

/-- Per-speaker bound for actual timestamp errors, including capture and
both endpoints used for interpolation. No assumption on the play rate,
reference quality or independence of the errors is needed. -/
theorem unifiedTightSolution_timestamp_longRun_sq_le (hk : TightKnobsValid knobs) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames (playedTimestampSq dep la c knobs r p) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal (timestampFrameSq (AlgConfig.ofDeployment dep) knobs r) := by
  have hsum := longRun_accruedFrames_sq_add_le_sqrt_add dep
    (f := capDevErrSup dep knobs) (g := speakerOutDevErrFrame dep la c knobs r)
    (measurable_capDevErrSup dep knobs) (fpCapDevL2Sq_nonneg dep knobs)
    (fpOutDevL2Sq_nonneg dep hk r) (unified_capDevErrSup_longRun_sq_le dep hk)
    (unifiedTightSolution_outDev_longRun_sq_le dep la c hk r)
  have heq : timestampFrameSq (AlgConfig.ofDeployment dep) knobs r =
      (Real.sqrt (fpCapDevL2Sq dep knobs) + Real.sqrt (fpOutDevL2Sq dep knobs r)) ^ 2 := by
    unfold timestampFrameSq
    rw [captureFrameSq_real, playbackFrameSq_real, pow_two]
    rfl
  rw [heq]
  refine le_trans (longRun_mono_eventually_out (Eventually.of_forall fun T => ?_)) hsum
  refine lintegral_mono fun p => (unifiedWorld dep p).accruedFrames_mono (fun n => ?_) T
  refine iSup_le fun a => ENNReal.ofReal_le_ofReal ?_
  have h := endpointTimestampError_le dep la c r hk p n a
  exact pow_le_pow_left₀ h.1 h.2 _

end SelectedTimestamps

end Unisono.Solutions.Tight
