/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.HostPlayback
public import Unisono.Solutions.Adaptive.UnclampedRegulator
public import Unisono.Solutions.Adaptive.MutedSamples

/-!
# How far the playback of the algorithm is from a latency that changes

A run of the adaptive algorithm changes the latency level of a speaker now and then, some of its
targets are far from the position of the level, and it mutes samples. This file applies the
potential of `Unisono.Solutions.Adaptive.PlaybackPotential` to the run, against the positions
`X k` whose latency at output sample `k` is any given `z k`: `w.captured (X k) = out k - z k`.

* `runPotential`, `runCharge`: the potential after a sample, and what a played sample adds when
  its target is farther than `E` from its position `X k` or it is the first played sample.
* `run_card_outside_le`: the samples after which the potential is at least
  `min (h Δ / 2) (u - δ)` number at most the potential at the start, `rate e^κ` times the total
  change of `z`, and the charges, divided by that fall. Here `κ = m.clockTolerance`,
  `δ = e^(2 κ) - 1`, and `h` is the gain of the regulator on the distance.
* `run_latency_le`: a played sample has the latency `z (k + 1) - 1 / rate`, up to
  `(e^κ (ρ + potential + 1) - 1) / rate`.

* `run_potential_le_age`: after a sample for which the host computes a position, the potential is
  at most `rate e^κ` times the age of the capture reference of the host plus the latency, plus
  constants, because the guard checks the position against that reference.

What this file does not show: how often the level of a run changes, how far its targets are from
the positions of the level, or how old the capture reference is.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-- **The potential of the run after output sample `k` of speaker `r`** (`runPotential`), against
the positions `X`: `gapPotential` of the sample played last and the state of the regulator. `B k` is
the block of the sample and `n k` the step that handles its request. -/
def runPotential (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (Δ ρ : ℝ) (X : ℕ → ℝ) (k : ℕ) : ℝ :=
  gapPotential (optGainE c m.rate) u (Real.exp (2 * m.clockTolerance) - 1) Δ ρ X k
    (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n k) (B k) k)

open Classical in
/-- **What a played sample adds to the potential** (`runCharge`): the potential after it, if the
host computes a position for sample `k` and the target is farther than `E` from `X k` or no sample
was played before; nothing otherwise. -/
def runCharge (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (Δ E ρ : ℝ) (X : ℕ → ℝ) (k : ℕ) : ℝ :=
  if (∃ x, (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n k)
        (B k) k).1 = some (k, x))
      ∧ (E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
            (n k) (B k) k - X k|
        ∨ (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
            (n (k - 1)) (B (k - 1)) (k - 1)).1 = none)
  then runPotential m w la c u adaptTime r B n Δ ρ X k else 0

/-- The potential of the run is not negative. -/
theorem runPotential_nonneg (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (r : Fin R) (B n : ℕ → ℕ) (Δ ρ : ℝ) (X : ℕ → ℝ) (k : ℕ) :
    0 ≤ runPotential m w la c u adaptTime r B n Δ ρ X k :=
  gapPotential_nonneg X k _

/-- The playback of a speaker of the algorithm, with the gains of its regulator. -/
theorem algorithm_gapRun (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (r : Fin R) {B n : ℕ → ℕ}
    (hreq : ∀ k, k ∈ (w.speaker r).block (B k)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).askedNext r = B k
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.due)
        = some (.asked r (B k))) :
    GapRun (optGainE c m.rate) (optGain c m.rate) u
      (fun k => askedGuard (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (w.host r)
        (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (w.host r) (n k)))
      (fun k => stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n k) (B k) k)
      (fun k => stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n k) (B k) k) := by
  have hrun := hostPlayback_gapRun (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
    hreq
  obtain ⟨h1, h2, h3⟩ := paramsOfTold_gains m la c u adaptTime
  rw [h1, h2, h3] at hrun
  exact hrun

open Classical in
/-- **The samples of a run outside the barrier, counted** (`run_card_outside_le`). Let `X k` be the
position whose latency at output sample `k` of speaker `r` is `z k`. Among the first `N` samples,
those after which the potential is at least `min (h Δ / 2) (u - δ)` number at most the potential
after the first sample, plus `rate e^κ` times the total change of `z`, plus the charges of the
samples with a target farther than `E` from `X`, all divided by that fall. -/
theorem run_card_outside_le (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ E ρ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k, k ∈ (w.speaker r).block (B k)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).askedNext r = B k
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.due)
        = some (.asked r (B k)))
    (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 ≤ u) (hΔ : 0 < Δ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : min (optGainE c m.rate * Δ / 2) (u - (Real.exp (2 * m.clockTolerance) - 1))
      + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) (N : ℕ) :
    min (optGainE c m.rate * Δ / 2) (u - (Real.exp (2 * m.clockTolerance) - 1))
        * (((Finset.range N).filter fun k =>
          min (optGainE c m.rate * Δ / 2) (u - (Real.exp (2 * m.clockTolerance) - 1))
            ≤ runPotential m w la c u adaptTime r B n Δ ρ X k).card : ℝ)
      + runPotential m w la c u adaptTime r B n Δ ρ X N
      ≤ runPotential m w la c u adaptTime r B n Δ ρ X 0
        + m.rate * Real.exp m.clockTolerance * ∑ k ∈ Finset.range N, |z (k + 2) - z (k + 1)|
        + ∑ k ∈ Finset.range N, runCharge m w la c u adaptTime r B n Δ E ρ X (k + 1) := by
  have hδ : 0 ≤ Real.exp (2 * m.clockTolerance) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])]
  have h := (algorithm_gapRun m w la c u adaptTime r hreq).card_outside_le hg hh hδ hδu hΔ hρ hρr
    hmild X N
  refine h.trans ?_
  rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have hstep := abs_captured_step_le_of_drift hw hd (le_refl |z (k + 1 + 1) - z (k + 1)|)
    (hX (k + 1)) (hX (k + 1 + 1))
  unfold targetDrift at hstep
  have hsh : max 0 (|X (k + 1 + 1) - X (k + 1) - 1| - (Real.exp (2 * m.clockTolerance) - 1))
      ≤ m.rate * Real.exp m.clockTolerance * |z (k + 2) - z (k + 1)| :=
    max_le (mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) (abs_nonneg _))
      (by linarith)
  exact add_le_add hsh le_rfl

/-- **The latency of a played sample** (`run_latency_le`). Let `X k` be the position whose latency
at output sample `k` of speaker `r` is `z k`. A sample that speaker `r` plays has the latency
`z (k + 1) - 1 / rate`, up to `(e^κ (ρ + potential + 1) - 1) / rate`. -/
theorem run_latency_le (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ ρ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k, k ∈ (w.speaker r).block (B k)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).askedNext r = B k
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.due)
        = some (.asked r (B k)))
    (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ)
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    |((w.speaker r).out k - w.captured x) - (z (k + 1) - 1 / m.rate)|
      ≤ (Real.exp m.clockTolerance
          * (ρ + runPotential m w la c u adaptTime r B n Δ ρ X k + 1) - 1) / m.rate := by
  have hpost : (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n k)
      (B k) k).1 = some (k, x) :=
    stepAskedPost_of_plays (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w hreq
      (by rw [(paramsOfTold_gains m la c u adaptTime).2.2]; exact hu) hx
  have herr := (algorithm_gapRun m w la c u adaptTime r hreq).abs_err_le
    (δ := Real.exp (2 * m.clockTolerance) - 1) (ρ := ρ) hu hh hΔ X hpost
  exact latency_of_err hw hd (hX (k + 1)) herr

omit [DecidableEq H] in
/-- Two positions are at most `rate e^κ` times as far apart as their capture times. -/
theorem abs_sub_le_of_captured (hw : Devices m f d w) (hd : d.Regular f) (a b : ℝ) :
    |a - b| ≤ m.rate * Real.exp m.clockTolerance * |w.captured a - w.captured b| := by
  have hrE : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hEE : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have key : ∀ x y : ℝ, x ≤ y →
      y - x ≤ m.rate * Real.exp m.clockTolerance * (w.captured y - w.captured x) := by
    intro x y hxy
    have h1 := mul_le_mul_of_nonneg_left (devices_captured_sub_bounds hw hd hxy).1 hrE
    have e : m.rate * Real.exp m.clockTolerance
        * ((y - x) * (Real.exp (-m.clockTolerance) / m.rate))
        = (y - x) * (Real.exp m.clockTolerance * Real.exp (-m.clockTolerance)) := by
      field_simp [m.rate_pos.ne']
    rw [e, hEE, mul_one] at h1
    exact h1
  rcases le_total a b with hab | hab
  · have h1 := key a b hab
    have h2 : 0 ≤ w.captured b - w.captured a := by
      have := (devices_captured_sub_bounds hw hd hab).1
      have h3 : 0 ≤ (b - a) * (Real.exp (-m.clockTolerance) / m.rate) :=
        mul_nonneg (sub_nonneg.2 hab) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
      linarith
    rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hab), abs_sub_comm, abs_of_nonneg h2]
    exact h1
  · have h1 := key b a hab
    have h2 : 0 ≤ w.captured a - w.captured b := by
      have := (devices_captured_sub_bounds hw hd hab).1
      have h3 : 0 ≤ (a - b) * (Real.exp (-m.clockTolerance) / m.rate) :=
        mul_nonneg (sub_nonneg.2 hab) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
      linarith
    rw [abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg h2]
    exact h1

/-- **The potential after a sample for which the host computes a position is bounded by the age of
the capture reference** (`run_potential_le_age`). The guard of the sample checks that its position
lies within `maxLat + 1` seconds of frames before, and a capture block and the lookahead after, the
frame `ref` of the capture reference of the host. So the potential is at most `rate e^κ` times the
time from the capture of that frame to the next sample plus the latency `z (k + 1)`, plus
constants. -/
theorem run_potential_le_age (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ ρ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k, k ∈ (w.speaker r).block (B k)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).askedNext r = B k
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.due)
        = some (.asked r (B k)))
    (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ)
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {k : ℕ} {x : ℝ}
    (hk : (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n k)
      (B k) k).1 = some (k, x)) :
    ∃ ref refRead tgt,
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (w.host r)
        (n k)).capRef = some (ref, refRead, tgt)
      ∧ runPotential m w la c u adaptTime r B n Δ ρ X k
        ≤ m.rate * Real.exp m.clockTolerance
            * (|(w.speaker r).out (k + 1) - w.source.capture ref| + |z (k + 1)|)
          + ((paramsOfTold m la c u adaptTime).maxLat + 1) * m.rate
          + (m.devBlockSize none : ℝ) + ((la : ℕ) : ℝ)
          + (Real.exp (2 * m.clockTolerance) - 1 + u) ^ 2 / (2 * (optGainE c m.rate * Δ)) := by
  have hδ : 0 ≤ Real.exp (2 * m.clockTolerance) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])]
  have hrE : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hu' : 0 ≤ (paramsOfTold m la c u adaptTime).speedBound := by
    rw [(paramsOfTold_gains m la c u adaptTime).2.2]
    exact hu
  obtain ⟨hgd, hcand⟩ := (stepAskedPost_fst_eq_iff (ToldConfig.ofTold m)
    (paramsOfTold m la c u adaptTime) w la hreq hu').1 hk
  unfold askedGuard at hgd
  simp only [Bool.and_eq_true] at hgd
  have ha := hgd.2
  unfold ageBounded at ha
  rcases hc : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (w.host r)
      (n k)).capRef with _ | ⟨ref, refRead, tgt⟩
  · simp [hc] at ha
  simp only [hc, decide_eq_true_eq] at ha
  rw [hcand] at ha
  refine ⟨ref, refRead, tgt, rfl, ?_⟩
  have hpot := (algorithm_gapRun m w la c u adaptTime r hreq).potential_le_abs
    (δ := Real.exp (2 * m.clockTolerance) - 1) hu hh hδ hΔ hρ0 X hk
  have hmax : (10 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
  have hrate : (ToldConfig.ofTold m).rate = m.rate := rfl
  have hcb : (ToldConfig.ofTold m).capBlock = m.devBlockSize none := ofTold_capBlock m
  have hla : (paramsOfTold m la c u adaptTime).lookahead = la := rfl
  rw [hrate, hcb, hla] at ha
  have hcapref : w.captured (ref : ℝ) = w.source.capture ref := by
    unfold World.captured
    rw [Nat.floor_natCast, sub_self, zero_mul, add_zero]
  have h1 := abs_sub_le_of_captured hw hd (X (k + 1)) (ref : ℝ)
  rw [hX (k + 1), hcapref] at h1
  have h2 : |(w.speaker r).out (k + 1) - z (k + 1) - w.source.capture ref|
      ≤ |(w.speaker r).out (k + 1) - w.source.capture ref| + |z (k + 1)| := by
    have e : (w.speaker r).out (k + 1) - z (k + 1) - w.source.capture ref
        = ((w.speaker r).out (k + 1) - w.source.capture ref) - z (k + 1) := by ring
    rw [e]
    exact abs_sub _ _
  have h3 := mul_le_mul_of_nonneg_left h2 hrE
  have h4 : |(ref : ℝ) - x|
      ≤ ((paramsOfTold m la c u adaptTime).maxLat + 1) * m.rate + (m.devBlockSize none : ℝ)
        + ((la : ℕ) : ℝ) := by
    have h5 : 0 ≤ ((paramsOfTold m la c u adaptTime).maxLat + 1) * m.rate :=
      mul_nonneg (by linarith) m.rate_pos.le
    have h6 : (0 : ℝ) ≤ (m.devBlockSize none : ℝ) + ((la : ℕ) : ℝ) := by positivity
    exact abs_le.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h7 : |X (k + 1) - x| ≤ |X (k + 1) - (ref : ℝ)| + |(ref : ℝ) - x| := abs_sub_le _ _ _
  unfold runPotential
  linarith

end Unisono.Solutions.Adaptive
