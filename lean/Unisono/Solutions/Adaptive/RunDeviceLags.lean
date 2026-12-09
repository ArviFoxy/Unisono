/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunCover
public import Unisono.Solutions.Adaptive.RunDeliveryBound
public import Unisono.Solutions.Adaptive.RandomHorizon

/-!
# The lags of the audio devices grow slower than linearly

`growthRateLe_coverTime` of `Unisono.Solutions.Adaptive.RunCover` asks that the time from the
capture of the first frame of a block to its handover, and the time from the first output sample
of a playback block to the handling of its request, grow slower than linearly in the block. This
file shows both almost surely in the streaming model, when the handling jitter of the device and
the pauses of its host have exponential moments and the pauses leave the host idle part of the
time.

* `measure_fifoMax_gt_le`: the running maximum of times at least `step` apart, each delayed by a
  jitter with an exponential tail, is late by more than `τ` with a probability that falls
  exponentially in `τ`.
* `measure_handedAtM_lag_gt_le`, `exists_handed_lag_tail`: the tail of the handover lag.
* `ae_growthRateLe_handed_lag`: the handover lag grows slower than linearly, almost surely.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts

/-! ## A running maximum of delayed times -/

/-- **The tail of a running maximum of delayed times** (`measure_fifoMax_gt_le`). Let the times
`t j`, `j ≤ b`, be at least `step` apart, and let every jitter `J j` exceed `x` with probability at
most `M e^(-θ x)`. Then the maximum over `j ≤ b` of `t j + J j` is more than `τ` after `t b` with
probability at most `M e^(-θ τ) / (1 - e^(-θ step))`. -/
theorem measure_fifoMax_gt_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {t J : ℕ → Ω → ℝ}
    {step θ M : ℝ} (hstep : 0 < step) (hθ : 0 < θ) (hM : 0 ≤ M) (b : ℕ)
    (hsp : ∀ᵐ ω ∂P, ∀ j ≤ b, ((b - j : ℕ) : ℝ) * step ≤ t b ω - t j ω)
    (hJ : ∀ j ≤ b, ∀ x : ℝ, P {ω | x < J j ω} ≤ ENNReal.ofReal (M * Real.exp (-θ * x)))
    (τ : ℝ) :
    P {ω | t b ω + τ < fifoMax (fun j => t j ω + J j ω) b}
      ≤ ENNReal.ofReal (M * Real.exp (-θ * τ) / (1 - Real.exp (-θ * step))) := by
  set r : ℝ := Real.exp (-θ * step) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hsub_ae : {ω | t b ω + τ < fifoMax (fun j => t j ω + J j ω) b}
      ≤ᵐ[P] ⋃ j ∈ Finset.range (b + 1), {ω | τ + ((b - j : ℕ) : ℝ) * step < J j ω} := by
    filter_upwards [hsp] with ω hω hmem
    by_contra hno
    have hall : ∀ j ∈ Finset.range (b + 1), t j ω + J j ω ≤ t b ω + τ := fun j hj => by
      have h1 : ¬ τ + ((b - j : ℕ) : ℝ) * step < J j ω := fun h =>
        hno (Set.mem_biUnion (Finset.mem_coe.2 hj) h)
      have h2 := hω j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      linarith [not_lt.1 h1]
    have hle : fifoMax (fun j => t j ω + J j ω) b ≤ t b ω + τ := by
      unfold fifoMax
      exact Finset.sup'_le _ _ hall
    exact absurd hmem (not_lt.2 hle)
  have hterm : ∀ j ∈ Finset.range (b + 1),
      P {ω | τ + ((b - j : ℕ) : ℝ) * step < J j ω}
        ≤ ENNReal.ofReal (M * Real.exp (-θ * τ) * r ^ (b - j)) := fun j hj => by
    refine (hJ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hexp : Real.exp (-θ * (τ + ((b - j : ℕ) : ℝ) * step))
        = Real.exp (-θ * τ) * r ^ (b - j) := by
      rw [hr, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hexp, mul_assoc]
  have hgeom : ∑ j ∈ Finset.range (b + 1), M * Real.exp (-θ * τ) * r ^ (b - j)
      ≤ M * Real.exp (-θ * τ) / (1 - r) := by
    have hsum_eq : ∑ j ∈ Finset.range (b + 1), r ^ (b - j) = ∑ k ∈ Finset.range (b + 1), r ^ k := by
      rw [← Finset.sum_range_reflect (fun k => r ^ k) (b + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      congr 1
    rw [← Finset.mul_sum, hsum_eq, geom_sum_eq hr1.ne]
    have hdiv : (r ^ (b + 1) - 1) / (r - 1) = (1 - r ^ (b + 1)) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      have hne' : 1 - r ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    rw [hdiv, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have h1 : 0 ≤ M * Real.exp (-θ * τ) := mul_nonneg hM (Real.exp_pos _).le
    nlinarith [pow_nonneg hr0.le (b + 1)]
  calc P {ω | t b ω + τ < fifoMax (fun j => t j ω + J j ω) b}
      ≤ P (⋃ j ∈ Finset.range (b + 1), {ω | τ + ((b - j : ℕ) : ℝ) * step < J j ω}) :=
        measure_mono_ae hsub_ae
    _ ≤ ∑ j ∈ Finset.range (b + 1), P {ω | τ + ((b - j : ℕ) : ℝ) * step < J j ω} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (b + 1), ENNReal.ofReal (M * Real.exp (-θ * τ) * r ^ (b - j)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (b + 1), M * Real.exp (-θ * τ) * r ^ (b - j)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (pow_nonneg hr0.le _)).symm
    _ ≤ ENNReal.ofReal (M * Real.exp (-θ * τ) / (1 - r)) := ENNReal.ofReal_le_ofReal hgeom

/-- **Two exponential tails under one** (`two_exp_le`): for `x ≥ 0`,
`K e^(-a x / 2) + e^(-g x / 2) ≤ (K + 1) e^(-(min a g / 2) x)`. -/
theorem two_exp_le {K a g x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    K * Real.exp (-a * (x / 2)) + Real.exp (-g * (x / 2))
      ≤ (K + 1) * Real.exp (-(min a g / 2) * x) := by
  have h1 : Real.exp (-a * (x / 2)) ≤ Real.exp (-(min a g / 2) * x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 (min_le_left a g)) hx])
  have h2 : Real.exp (-g * (x / 2)) ≤ Real.exp (-(min a g / 2) * x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 (min_le_right a g)) hx])
  have h3 := mul_le_mul_of_nonneg_left h1 hK
  linarith

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-! ## The handover of a capture block -/

omit [DecidableEq H] [Countable H] in
/-- A capture block is handed over within `τ + Bp` of the capture of its last frame, when it is
ready within `τ` and the pauses of the sender over that time are within `Bp`. -/
theorem handedAtM_le_of_ready_of_window {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (b : ℕ) {τ Bp : ℝ}
    (h1 : ¬ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + τ < readyAtM f b d)
    (h2 : ¬ Bp < backlogM (d.hostPaused m.sender)
        (d.captureAtM f ((b + 1) * m.devBlockSize none - 1))
      + (d.hostPaused m.sender (d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + τ)
        - d.hostPaused m.sender (d.captureAtM f ((b + 1) * m.devBlockSize none - 1)))) :
    d.handedAtM f b ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + τ + Bp := by
  have hready := not_lt.1 h1
  have hge : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
    have := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
    rwa [sub_self, mul_zero, add_zero] at this
  have hle := backlog_le_window_of_mem (hsh.hostPaused_monotone m.sender) hge hready
  have h2' := not_lt.1 h2
  rw [Draw.captureAtM_eq hd, ← backlog_eq_backlogM (hsh.hostPaused_monotone m.sender)
    (hsh.hostPaused_right m.sender)] at h2'
  have hhanded : d.handedAtM f b = readyAtM f b d
      + GenerativeWorld.backlog (d.hostPaused m.sender) (readyAtM f b d) := by
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone _) (hsh.hostPaused_right _)]
    rfl
  linarith

/-- **The tail of the handover lag** (`measure_handedAtM_lag_gt_le`): a capture block is handed
over more than `2 y` after the capture of its last frame with probability at most the tail of the
handling jitter at `y` plus that of the pauses of the sender over a time `y`. -/
theorem measure_handedAtM_lag_gt_le (hD : Prior m f P D) {θd Md θh Mh : ℝ}
    (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hstab : f.hostPauseRate m.sender * (Mh - 1) ≤ θh) (b : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    P {ω | (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1) + 2 * y
        < (D ω).handedAtM f b}
      ≤ ENNReal.ofReal (readyAtTail m θd Md y
        + Real.exp (f.hostPauseRate m.sender * y * (Mh - 1) - θh * y)) := by
  have hMd0 : 0 ≤ Md := by linarith [hsubD.one_le_M]
  set e1 : Set Ω := {ω | (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1) + y
      < readyAtM f b (D ω)}
  set e2 : Set Ω := {ω | y < backlogM ((D ω).hostPaused m.sender)
      ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1))
      + ((D ω).hostPaused m.sender ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + y)
        - (D ω).hostPaused m.sender ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1)))}
  have hcov : {ω | (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1) + 2 * y
      < (D ω).handedAtM f b} ≤ᵐ[P] e1 ∪ e2 := by
    filter_upwards [hD.ae_regular] with ω hd hmem
    by_contra hun
    simp only [Set.mem_union, not_or] at hun
    have h := handedAtM_le_of_ready_of_window hd (hD.shaped ω) b hun.1 hun.2
    have hmem' : (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1) + 2 * y
        < (D ω).handedAtM f b := hmem
    linarith
  have hb1 : P e1 ≤ ENNReal.ofReal (readyAtTail m θd Md y) := measure_readyAtM_gt_le hD hsubD b y
  have hb2 : P e2 ≤ ENNReal.ofReal (Real.exp (f.hostPauseRate m.sender * y * (Mh - 1) - θh * y)) :=
    measure_hostPaused_window_at_clock_le hD m.sender hsubH hstab
      (measurable_captureAtM f _) (fun d => captureAtM_clockDraw d _) hy
  calc P {ω | (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1) + 2 * y
        < (D ω).handedAtM f b}
      ≤ P (e1 ∪ e2) := measure_mono_ae hcov
    _ ≤ P e1 + P e2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (readyAtTail m θd Md y)
        + ENNReal.ofReal (Real.exp (f.hostPauseRate m.sender * y * (Mh - 1) - θh * y)) :=
        add_le_add hb1 hb2
    _ = ENNReal.ofReal (readyAtTail m θd Md y
        + Real.exp (f.hostPauseRate m.sender * y * (Mh - 1) - θh * y)) :=
        (ENNReal.ofReal_add (readyAtTail_nonneg m hsubD.θ_pos hMd0) (Real.exp_pos _).le).symm

/-- **One exponential tail for the handover lag of every block** (`exists_handed_lag_tail`), when
the pauses of the sender leave it idle part of the time: `rate (M - 1) < θ` for the exponential
moment `M` of their length at `θ`. -/
theorem exists_handed_lag_tail (hD : Prior m f P D) {θd Md θh Mh : ℝ}
    (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ (b : ℕ) (x : ℝ), 0 ≤ x →
      P {ω | x < (D ω).handedAtM f b - (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1)}
        ≤ ENNReal.ofReal (C * Real.exp (-α * x)) := by
  have hθd := hsubD.θ_pos
  have hMd0 : 0 ≤ Md := by linarith [hsubD.one_le_M]
  have hbs : (0 : ℝ) < m.devBlockSize none := by exact_mod_cast m.devBlockSize_pos none
  have hstep : 0 < Real.exp (-m.clockTolerance) * (m.devBlockSize none / m.rate) :=
    mul_pos (Real.exp_pos _) (div_pos hbs m.rate_pos)
  set D₀ : ℝ := 1 - Real.exp (-θd * (Real.exp (-m.clockTolerance)
    * (m.devBlockSize none / m.rate))) with hD₀
  have hD₀pos : 0 < D₀ := by
    have : Real.exp (-θd * (Real.exp (-m.clockTolerance) * (m.devBlockSize none / m.rate))) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  set g : ℝ := θh - f.hostPauseRate m.sender * (Mh - 1) with hg
  have hg0 : 0 < g := by linarith
  have hK : 0 ≤ Md / D₀ := div_nonneg hMd0 hD₀pos.le
  refine ⟨Md / D₀ + 1, min θd g / 2, by linarith, half_pos (lt_min hθd hg0), fun b x hx => ?_⟩
  have hset : {ω | x < (D ω).handedAtM f b
        - (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1)}
      = {ω | (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1) + 2 * (x / 2)
        < (D ω).handedAtM f b} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (measure_handedAtM_lag_gt_le hD hsubD hsubH hgap.le b (div_nonneg hx zero_le_two)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : readyAtTail m θd Md (x / 2) = Md / D₀ * Real.exp (-θd * (x / 2)) := by
    unfold readyAtTail
    rw [← hD₀]
    ring
  have h2 : f.hostPauseRate m.sender * (x / 2) * (Mh - 1) - θh * (x / 2) = -g * (x / 2) := by
    rw [hg]
    ring
  rw [h1, h2]
  exact two_exp_le hK hx

/-- **The handover lag grows slower than linearly, almost surely** (`ae_growthRateLe_handed_lag`):
in the worlds built from the streaming model, when the handling jitter of the capture device and
the pauses of the sender have exponential moments and the pauses leave the sender idle part of
the time. -/
theorem ae_growthRateLe_handed_lag (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {θd Md θh Mh : ℝ} (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) :
    ∀ᵐ ω ∂P, GrowthRateLe (fun j => (world ω).source.handed j
      - (world ω).source.capture ((world ω).source.first j)) 0 := by
  obtain ⟨C, α, hC, hα, htail⟩ := exists_handed_lag_tail hD hsubD hsubH hgap
  have hsub := ae_sublinear_of_expTail (P := P)
    (V := fun b ω => (D ω).handedAtM f b
      - (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1)) hC hα htail
  filter_upwards [hsub, hD.ae_regular] with ω hω hd η hη
  obtain ⟨c, hc⟩ := hω η hη
  have hw := (hB ω).toDevices
  refine ⟨c + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate), fun j => ?_⟩
  have h1 := hc j
  have hbs := m.devBlockSize_pos none
  have hidx : (j + 1) * m.devBlockSize none - 1 = j * m.devBlockSize none
      + (m.devBlockSize none - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 := (devices_capture_add_bounds hw hd (j * m.devBlockSize none)
    (m.devBlockSize none - 1)).2
  rw [← hidx, devices_capture_eq_captureAt hw hd, devices_capture_eq_captureAt hw hd] at h2
  have h3 : ((m.devBlockSize none - 1 : ℕ) : ℝ) * (Real.exp m.clockTolerance / m.rate)
      ≤ (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _)
      (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
  show (world ω).source.handed j - (world ω).source.capture ((world ω).source.first j) ≤ _
  rw [handed_eq_handedAtM (hB ω) hex hd (hD.shaped ω) j, hw.capture_first,
    devices_capture_eq_captureAt hw hd, zero_add]
  linarith

/-! ## The request of a playback block -/

omit [DecidableEq H] [Countable H] in
/-- The requests of two playback blocks are at least their blocks apart, at the fastest clock. -/
theorem requestAt_sub_ge {d : Draw H R} (hd : d.Regular f) (r : Fin R) {j b : ℕ} (hjb : j ≤ b) :
    ((b - j : ℕ) : ℝ) * (Real.exp (-m.clockTolerance)
        * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate))
      ≤ d.requestAt f r b - d.requestAt f r j := by
  have hle : ((j * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r
      ≤ ((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r :=
    sub_le_sub_right (div_le_div_of_nonneg_right
      (Nat.cast_le.2 (Nat.mul_le_mul_right _ hjb)) m.rate_pos.le) _
  have h := (hd.deviceTime_sub_bounds (some (m.device r))
    (d.timeOf f (m.host r) (f.speakerStart (m.device r))) hle).1
  have e : ((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r
      - (((j * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
      = ((b - j : ℕ) : ℝ) * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate) := by
    rw [Nat.cast_sub hjb]
    push_cast
    ring
  rw [e] at h
  unfold Draw.requestAt
  linarith

omit [DecidableEq H] [Countable H] in
/-- The request of a playback block is made before its first output sample leaves. -/
theorem requestAt_le_outAt {d : Draw H R} (hd : d.Regular f) (r : Fin R) (b : ℕ) :
    d.requestAt f r b ≤ d.outAt f r (b * m.devBlockSize (some (m.device r))) := by
  unfold Draw.requestAt Draw.outAt
  exact (hd.deviceTime_strict (some (m.device r)) _).monotone
    (by linarith [m.speakerLead_pos r])

omit [DecidableEq H] [Countable H] in
/-- The request of a playback block is handled within `τ + Bp` of when it is made, when it is
ready within `τ` and the pauses of the host over that time are within `Bp`. -/
theorem askedAtM_le_of_ready_of_window {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (r : Fin R) (b : ℕ) {τ Bp : ℝ}
    (h1 : ¬ d.requestAt f r b + τ
      < fifoMax (fun j => d.requestAt f r j + d.deviceJitter (some (m.device r)) j) b)
    (h2 : ¬ Bp < backlogM (d.hostPaused (m.host r)) (d.requestAtM f r b)
      + (d.hostPaused (m.host r) (d.requestAtM f r b + τ)
        - d.hostPaused (m.host r) (d.requestAtM f r b))) :
    d.askedAtM f r b ≤ d.requestAt f r b + τ + Bp := by
  have hready := not_lt.1 h1
  have hge : d.requestAt f r b
      ≤ fifoMax (fun j => d.requestAt f r j + d.deviceJitter (some (m.device r)) j) b :=
    (le_add_of_nonneg_right (hsh.deviceJitter_nonneg _ b)).trans
      (le_fifoMax (fun j => d.requestAt f r j + d.deviceJitter (some (m.device r)) j) b)
  have hle := backlog_le_window_of_mem (hsh.hostPaused_monotone (m.host r)) hge hready
  have h2' := not_lt.1 h2
  rw [Draw.requestAtM_eq hd, ← backlog_eq_backlogM (hsh.hostPaused_monotone (m.host r))
    (hsh.hostPaused_right (m.host r))] at h2'
  rw [Draw.askedAtM_eq hd hsh]
  unfold GenerativeWorld.handledAt
  linarith

omit [DecidableEq H] [Countable H] in
/-- The handling jitter of a device exceeds `t` with probability at most `M e^(-θ t)`. -/
theorem measure_deviceJitter_gt_le (hD : Prior m f P D) (x : Option (Fin R)) {θ M : ℝ}
    (hsub : SubExpLaw (f.deviceJitterLaw x) θ M) (j : ℕ) (t : ℝ) :
    P {ω | t < (D ω).deviceJitter x j} ≤ ENNReal.ofReal (M * Real.exp (-θ * t)) := by
  have _ := f.deviceJitterLaw_prob x
  have hY := hD.deviceJitter_law x
  have hpre : P {ω | t < (D ω).deviceJitter x j} = (f.deviceJitterLaw x) {y | t < y} := by
    show P ((fun ω => (D ω).deviceJitter x) ⁻¹' ((fun g : ℕ → ℝ => g j) ⁻¹' Set.Ioi t)) = _
    rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable
      (measurable_pi_apply j measurableSet_Ioi), hY.map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => f.deviceJitterLaw x) j).measure_preimage
        measurableSet_Ioi.nullMeasurableSet]
    rfl
  rw [hpre]
  exact subExpLaw_tail_gt_le hsub t

/-- **The tail of the request lag** (`measure_askedAtM_lag_gt_le`): the request of a playback block
is handled more than `2 y` after it is made with probability at most the tail of the handling
jitter at `y` plus that of the pauses of the host over a time `y`. -/
theorem measure_askedAtM_lag_gt_le (hD : Prior m f P D) (r : Fin R) {θd Md θh Mh : ℝ}
    (hsubD : SubExpLaw (f.deviceJitterLaw (some (m.device r))) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength (m.host r)) θh Mh)
    (hstab : f.hostPauseRate (m.host r) * (Mh - 1) ≤ θh) (b : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    P {ω | (D ω).requestAt f r b + 2 * y < (D ω).askedAtM f r b}
      ≤ ENNReal.ofReal (Md * Real.exp (-θd * y)
          / (1 - Real.exp (-θd * (Real.exp (-m.clockTolerance)
            * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate))))
        + Real.exp (f.hostPauseRate (m.host r) * y * (Mh - 1) - θh * y)) := by
  have hθd := hsubD.θ_pos
  have hMd0 : 0 ≤ Md := by linarith [hsubD.one_le_M]
  have hbs : (0 : ℝ) < (m.devBlockSize (some (m.device r)) : ℝ) := by
    exact_mod_cast m.devBlockSize_pos (some (m.device r))
  have hstep : 0 < Real.exp (-m.clockTolerance)
      * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate) :=
    mul_pos (Real.exp_pos _) (div_pos hbs m.rate_pos)
  have hden : 0 < 1 - Real.exp (-θd * (Real.exp (-m.clockTolerance)
      * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate))) := by
    have : Real.exp (-θd * (Real.exp (-m.clockTolerance)
        * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate))) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  set e1 : Set Ω := {ω | (D ω).requestAt f r b + y
      < fifoMax (fun j => (D ω).requestAt f r j + (D ω).deviceJitter (some (m.device r)) j) b}
  set e2 : Set Ω := {ω | y < backlogM ((D ω).hostPaused (m.host r)) ((D ω).requestAtM f r b)
      + ((D ω).hostPaused (m.host r) ((D ω).requestAtM f r b + y)
        - (D ω).hostPaused (m.host r) ((D ω).requestAtM f r b))}
  have hcov : {ω | (D ω).requestAt f r b + 2 * y < (D ω).askedAtM f r b} ≤ᵐ[P] e1 ∪ e2 := by
    filter_upwards [hD.ae_regular] with ω hd hmem
    by_contra hun
    simp only [Set.mem_union, not_or] at hun
    have h := askedAtM_le_of_ready_of_window hd (hD.shaped ω) r b hun.1 hun.2
    have hmem' : (D ω).requestAt f r b + 2 * y < (D ω).askedAtM f r b := hmem
    linarith
  have hb1 : P e1 ≤ ENNReal.ofReal (Md * Real.exp (-θd * y)
      / (1 - Real.exp (-θd * (Real.exp (-m.clockTolerance)
        * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate))))) :=
    measure_fifoMax_gt_le (t := fun j ω => (D ω).requestAt f r j)
      (J := fun j ω => (D ω).deviceJitter (some (m.device r)) j) hstep hθd hMd0 b
      (by
        filter_upwards [hD.ae_regular] with ω hd j hj
        exact requestAt_sub_ge hd r hj)
      (fun j _ x => measure_deviceJitter_gt_le hD _ hsubD j x) y
  have hb2 : P e2
      ≤ ENNReal.ofReal (Real.exp (f.hostPauseRate (m.host r) * y * (Mh - 1) - θh * y)) :=
    measure_hostPaused_window_at_clock_le hD (m.host r) hsubH hstab
      (measurable_requestAtM f r b) (fun _ => rfl) hy
  calc P {ω | (D ω).requestAt f r b + 2 * y < (D ω).askedAtM f r b}
      ≤ P (e1 ∪ e2) := measure_mono_ae hcov
    _ ≤ P e1 + P e2 := measure_union_le _ _
    _ ≤ _ := add_le_add hb1 hb2
    _ = _ := (ENNReal.ofReal_add (div_nonneg (mul_nonneg hMd0 (Real.exp_pos _).le) hden.le)
        (Real.exp_pos _).le).symm

/-- **One exponential tail for the request lag of every block** (`exists_asked_lag_tail`), when
the pauses of the host of the speaker leave it idle part of the time. -/
theorem exists_asked_lag_tail (hD : Prior m f P D) (r : Fin R) {θd Md θh Mh : ℝ}
    (hsubD : SubExpLaw (f.deviceJitterLaw (some (m.device r))) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength (m.host r)) θh Mh)
    (hgap : f.hostPauseRate (m.host r) * (Mh - 1) < θh) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ (b : ℕ) (x : ℝ), 0 ≤ x →
      P {ω | x < (D ω).askedAtM f r b - (D ω).requestAt f r b}
        ≤ ENNReal.ofReal (C * Real.exp (-α * x)) := by
  have hθd := hsubD.θ_pos
  have hMd0 : 0 ≤ Md := by linarith [hsubD.one_le_M]
  have hbs : (0 : ℝ) < (m.devBlockSize (some (m.device r)) : ℝ) := by
    exact_mod_cast m.devBlockSize_pos (some (m.device r))
  have hstep : 0 < Real.exp (-m.clockTolerance)
      * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate) :=
    mul_pos (Real.exp_pos _) (div_pos hbs m.rate_pos)
  set D₀ : ℝ := 1 - Real.exp (-θd * (Real.exp (-m.clockTolerance)
    * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate))) with hD₀
  have hD₀pos : 0 < D₀ := by
    have : Real.exp (-θd * (Real.exp (-m.clockTolerance)
        * ((m.devBlockSize (some (m.device r)) : ℝ) / m.rate))) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  set g : ℝ := θh - f.hostPauseRate (m.host r) * (Mh - 1) with hg
  have hg0 : 0 < g := by linarith
  have hK : 0 ≤ Md / D₀ := div_nonneg hMd0 hD₀pos.le
  refine ⟨Md / D₀ + 1, min θd g / 2, by linarith, half_pos (lt_min hθd hg0), fun b x hx => ?_⟩
  have hset : {ω | x < (D ω).askedAtM f r b - (D ω).requestAt f r b}
      = {ω | (D ω).requestAt f r b + 2 * (x / 2) < (D ω).askedAtM f r b} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (measure_askedAtM_lag_gt_le hD r hsubD hsubH hgap.le b (div_nonneg hx zero_le_two)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : Md * Real.exp (-θd * (x / 2)) / D₀ = Md / D₀ * Real.exp (-θd * (x / 2)) := by ring
  have h2 : f.hostPauseRate (m.host r) * (x / 2) * (Mh - 1) - θh * (x / 2) = -g * (x / 2) := by
    rw [hg]
    ring
  rw [h1, h2]
  exact two_exp_le hK hx

omit [DecidableEq H] [Countable H] in
/-- The handling of a request in a world built from a regular draw, read from the draw. -/
theorem asked_eq_askedAtM {d : Draw H R} {w : World H R} (hB : Builds m f d w)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (hsh : d.Shaped f)
    (r : Fin R) (b : ℕ) : (w.speaker r).asked b = d.askedAtM f r b := by
  obtain rfl := hB.eq_drawWorld hex hd
  rw [Draw.askedAtM_eq hd hsh]
  rfl

/-- **The request lag grows slower than linearly, almost surely** (`ae_growthRateLe_asked_lag`):
in the worlds built from the streaming model, when the handling jitter of the playback device of
speaker `r` and the pauses of its host have exponential moments and the pauses leave the host
idle part of the time. -/
theorem ae_growthRateLe_asked_lag (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (r : Fin R) {θd Md θh Mh : ℝ}
    (hsubD : SubExpLaw (f.deviceJitterLaw (some (m.device r))) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength (m.host r)) θh Mh)
    (hgap : f.hostPauseRate (m.host r) * (Mh - 1) < θh) :
    ∀ᵐ ω ∂P, GrowthRateLe (fun j => ((world ω).speaker r).asked j
      - ((world ω).speaker r).out (((world ω).speaker r).first j)) 0 := by
  obtain ⟨C, α, hC, hα, htail⟩ := exists_asked_lag_tail hD r hsubD hsubH hgap
  have hsub := ae_sublinear_of_expTail (P := P)
    (V := fun b ω => (D ω).askedAtM f r b - (D ω).requestAt f r b) hC hα htail
  filter_upwards [hsub, hD.ae_regular] with ω hω hd η hη
  obtain ⟨c, hc⟩ := hω η hη
  have hw := (hB ω).toDevices
  refine ⟨c, fun j => ?_⟩
  have h1 := hc j
  have h2 := requestAt_le_outAt hd r j
  show ((world ω).speaker r).asked j
    - ((world ω).speaker r).out (((world ω).speaker r).first j) ≤ _
  rw [asked_eq_askedAtM (hB ω) hex hd (hD.shaped ω) r j, hw.speaker_first,
    devices_out_eq_outAt hw hd, zero_add]
  linarith

end Unisono.Solutions.Adaptive
