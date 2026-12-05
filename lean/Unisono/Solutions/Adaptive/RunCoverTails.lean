/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.LinearTails
public import Unisono.Solutions.Adaptive.RunAgeMeans
public import Unisono.Solutions.Adaptive.RunDeviceLags

/-!
# The tail of the time that covers the first seconds

The cost bound of the adaptive algorithm counts what the run does up to the time `coverTime` by
which everything that belongs to the first `N` seconds is handled. This file shows that, under
the prior of a member of the streaming model, that time exceeds `N` by a variable with an
exponential tail whose factor grows linearly in `N` (`LinTail`).

* `expTail_of_le_add_const`: a family below a family with one exponential tail plus a constant
  has one exponential tail.
* `exists_handLag_tail`, `exists_askLag_tail`: the handover lag of a capture block and the lag
  of the request of a playback block, as the world has them, have one exponential tail.
* `coverBlock_le_cap`: the capture block that covers second `N` is at most a linear bound.
* `coverBlockOf`, `coverCountOf`, `coverTimeOf`: the block, the count of samples and the time
  that cover the first `N` seconds, as functions of the outcome.
* `linTail_coverTimeOf_sub`: `coverTimeOf N - N` has an exponential tail with a factor that
  grows linearly in `N`.
* `meanRateLe_timerBlockBound_sq`: the square of the bound of the blocks handed over since the
  last timer event, up to such a time, has mean rate zero.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts

/-! ## Tails -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The positive part of a family with tails whose factor grows linearly has such tails. -/
theorem LinTail.max_zero {V : ℕ → Ω → ℝ} (h : LinTail P V) :
    LinTail P (fun N ω => max 0 (V N ω)) := by
  obtain ⟨C, α, hC, hα, hV⟩ := h
  refine ⟨C, α, hC, hα, fun N x hx => (measure_mono fun ω hω => ?_).trans (hV N x hx)⟩
  rcases lt_max_iff.1 (show x < max 0 (V N ω) from hω) with h1 | h1
  · exact absurd h1 (not_lt.2 hx)
  · exact h1

/-- **A family below a family with one exponential tail plus a constant**
(`expTail_of_le_add_const`) has one exponential tail. -/
theorem expTail_of_le_add_const [IsProbabilityMeasure P] {V W : ℕ → Ω → ℝ} {C α c : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α)
    (hV : ∀ k (x : ℝ), 0 ≤ x → P {ω | x < V k ω} ≤ ENNReal.ofReal (C * Real.exp (-α * x)))
    (hle : ∀ k, ∀ᵐ ω ∂P, W k ω ≤ V k ω + c) (k : ℕ) (x : ℝ) :
    P {ω | x < W k ω} ≤ ENNReal.ofReal ((C + 1) * Real.exp (α * c) * Real.exp (-α * x)) := by
  have hE : Real.exp (α * c) * Real.exp (-α * x) = Real.exp (-α * (x - c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc, hE]
  rcases lt_or_ge x c with hxc | hxc
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : 1 ≤ Real.exp (-α * (x - c)) := Real.one_le_exp (by nlinarith)
    nlinarith
  · refine (measure_mono_ae ?_).trans ((hV k (x - c) (by linarith)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hle k] with ω hω hlt
      have : x < W k ω := hlt
      show x - c < V k ω
      linarith
    · nlinarith [Real.exp_pos (-α * (x - c))]

/-- One exponential tail with a constant factor is a tail with a factor that grows linearly. -/
theorem expTail_le_linear {C α : ℝ} (hC : 0 ≤ C) (N i : ℕ) :
    C * Real.exp (-α * i) ≤ C * ((N : ℝ) + 1) * Real.exp (-α * i) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC (Real.exp_pos (-α * i)).le)
  linarith

end Generic

/-! ## The lags of the devices, as the world has them -/

section Lags

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-- **One exponential tail for the handover lag of every capture block of the world**
(`exists_handLag_tail`): the time from the capture of the first frame of a block to its
handover. -/
theorem exists_handLag_tail (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {θd Md θh Mh : ℝ}
    (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ (b : ℕ) (x : ℝ),
      P {ω | x < (world ω).source.handed b
          - (world ω).source.capture ((world ω).source.first b)}
        ≤ ENNReal.ofReal (C * Real.exp (-α * x)) := by
  have _ := hD.prob
  obtain ⟨C, α, hC, hα, htail⟩ := exists_handed_lag_tail hD hsubD hsubH hgap
  set c : ℝ := (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate) with hc
  refine ⟨(C + 1) * Real.exp (α * c), α, mul_nonneg (by linarith) (Real.exp_pos _).le, hα,
    fun b x => ?_⟩
  refine expTail_of_le_add_const (c := c)
    (V := fun b ω => (D ω).handedAtM f b
      - (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1))
    (W := fun b ω => (world ω).source.handed b
      - (world ω).source.capture ((world ω).source.first b)) hC hα htail (fun j => ?_) b x
  filter_upwards [hD.ae_regular] with ω hd
  have hw := (hB ω).toDevices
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
    devices_capture_eq_captureAt hw hd]
  linarith

/-- **One exponential tail for the lag of the request of every playback block of the world**
(`exists_askLag_tail`): the time by which the request of a block is handled after the first
output sample of the block. -/
theorem exists_askLag_tail (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (r : Fin R) {θd Md θh Mh : ℝ}
    (hsubD : SubExpLaw (f.deviceJitterLaw (some (m.device r))) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength (m.host r)) θh Mh)
    (hgap : f.hostPauseRate (m.host r) * (Mh - 1) < θh) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ (b : ℕ) (x : ℝ), 0 ≤ x →
      P {ω | x < ((world ω).speaker r).asked b
          - ((world ω).speaker r).out (((world ω).speaker r).first b)}
        ≤ ENNReal.ofReal (C * Real.exp (-α * x)) := by
  obtain ⟨C, α, hC, hα, htail⟩ := exists_asked_lag_tail hD r hsubD hsubH hgap
  refine ⟨C, α, hC, hα, fun b x hx => (measure_mono_ae ?_).trans (htail b x hx)⟩
  filter_upwards [hD.ae_regular] with ω hd hlt
  have hw := (hB ω).toDevices
  have h1 : x < ((world ω).speaker r).asked b
      - ((world ω).speaker r).out (((world ω).speaker r).first b) := hlt
  have h2 := asked_eq_askedAtM (hB ω) hex hd (hD.shaped ω) r b
  have h3 := devices_out_eq_outAt hw hd r (((world ω).speaker r).first b)
  rw [hw.speaker_first] at h3
  have h4 := requestAt_le_outAt (f := f) hd r b
  rw [hw.speaker_first] at h1
  show x < (D ω).askedAtM f r b - (D ω).requestAt f r b
  linarith

end Lags

/-! ## The block and the time that cover a second, in one world -/

section Pathwise

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- The linear bound of the capture block that covers second `N`. -/
def coverBlockCap (m : Told H R) (f : Member m) (N : ℕ) : ℕ :=
  ⌈((N : ℝ) + ((m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
      + 2 * captureZeroBound m f))
    * (m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ))⌉₊

/-- **The capture block that covers second `N` is at most a linear bound**
(`coverBlock_le_cap`), when the offset of the clock of the sender is within the range of the
model. -/
theorem coverBlock_le_cap (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (hoff : |d.offset m.sender| ≤ f.offsetRange) (N : ℕ) :
    coverBlock hB.toDevices hd (N : ℝ) ≤ coverBlockCap m f N := by
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hr := m.rate_pos
  have he := Real.exp_pos m.clockTolerance
  have h1 := coverBlock_mul_le hB.toDevices hd (N : ℝ)
  have h2 := capture_first_coverBlock_le hB.toDevices hd (N : ℝ)
  have h3 := abs_le.1 (streaming_abs_capture_zero_le hB hs hoff)
  have hz := captureZeroBound_nonneg m f
  have hspan : 0 ≤ (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate) :=
    mul_nonneg hbs.le (div_nonneg he.le hr.le)
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h4 : max (w.source.capture 0)
      ((N : ℝ) + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate))
      ≤ (N : ℝ) + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
        + captureZeroBound m f := max_le (by linarith [h3.2]) (by linarith)
  have h5 : (coverBlock hB.toDevices hd (N : ℝ) : ℝ)
      * ((m.devBlockSize none : ℝ) * (Real.exp (-m.clockTolerance) / m.rate))
      ≤ (N : ℝ) + ((m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
        + 2 * captureZeroBound m f) := by linarith [h3.1]
  have hρ : 0 ≤ m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) :=
    div_nonneg (mul_nonneg hr.le he.le) hbs.le
  have h6 := mul_le_mul_of_nonneg_right h5 hρ
  have hE : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h7 : (coverBlock hB.toDevices hd (N : ℝ) : ℝ)
      * ((m.devBlockSize none : ℝ) * (Real.exp (-m.clockTolerance) / m.rate))
      * (m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ))
      = (coverBlock hB.toDevices hd (N : ℝ) : ℝ)
        * (Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance) := by
    field_simp
  rw [h7, hE, mul_one] at h6
  exact Nat.cast_le.1 (h6.trans (Nat.le_ceil _))

/-- The bound of the block that covers second `N` grows at most linearly. -/
theorem coverBlockCap_le (m : Told H R) (f : Member m) (N : ℕ) :
    (coverBlockCap m f N : ℝ)
      ≤ ((1 + ((m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
          + 2 * captureZeroBound m f))
        * (m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ)) + 1)
        * ((N : ℝ) + 1) := by
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hr := m.rate_pos
  have he := Real.exp_pos m.clockTolerance
  have hz := captureZeroBound_nonneg m f
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  set s : ℝ := (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
    + 2 * captureZeroBound m f with hs
  have hs0 : 0 ≤ s := add_nonneg (mul_nonneg hbs.le (div_nonneg he.le hr.le)) (by linarith)
  set ρ : ℝ := m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg hr.le he.le) hbs.le
  have h1 : (coverBlockCap m f N : ℝ) ≤ ((N : ℝ) + s) * ρ + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by linarith) hρ0)).le
  nlinarith [mul_nonneg hN hρ0, mul_nonneg (mul_nonneg hN hs0) hρ0, mul_nonneg hs0 hρ0]

/-- **The handover of the block that covers second `N`** is at most `N` plus the largest handover
lag up to that block and a constant. -/
theorem handed_coverBlock_sub_le (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (hoff : |d.offset m.sender| ≤ f.offsetRange) (N : ℕ) :
    w.source.handed (coverBlock hB.toDevices hd (N : ℝ)) - (N : ℝ)
      ≤ runMax (fun j => w.source.handed j - w.source.capture (w.source.first j))
          (coverBlock hB.toDevices hd (N : ℝ))
        + (captureZeroBound m f
          + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)) := by
  have h1 := le_runMax (fun j => w.source.handed j - w.source.capture (w.source.first j))
    (le_refl (coverBlock hB.toDevices hd (N : ℝ)))
  have h2 := capture_first_coverBlock_le hB.toDevices hd (N : ℝ)
  have h3 := abs_le.1 (streaming_abs_capture_zero_le hB hs hoff)
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hspan : 0 ≤ (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate) :=
    mul_nonneg hbs.le (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
  have hz := captureZeroBound_nonneg m f
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h4 : max (w.source.capture 0)
      ((N : ℝ) + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate))
      ≤ (N : ℝ) + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
        + captureZeroBound m f := max_le (by linarith [h3.2]) (by linarith)
  linarith

/-- **The request of the block of the sample after the count** is handled at most the largest
request lag, a multiple of the largest value of `A` and a constant after second `N`, when the
latency bound `L k` is at most `a + b A k`. -/
theorem asked_cover_sub_le (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (r : Fin R) (hoff : |d.offset (m.host r)| ≤ f.offsetRange) (L : ℕ → ℝ)
    (hcov : ∀ T : Time, ∃ K : ℕ, ∀ k, K ≤ k → T + L k ≤ (w.speaker r).out k) {B : ℕ → ℕ}
    (hBk : ∀ k, k ∈ (w.speaker r).block (B k)) (N : ℕ) {a b : ℝ} (hb : 0 ≤ b) {A : ℕ → ℝ}
    (hL : ∀ k, L k ≤ a + b * A k) :
    max 0 ((w.speaker r).asked (B (coverCount hB.toDevices hd r L hcov (N : ℝ) + 1)) - (N : ℝ))
      ≤ max 0 (runMax (fun j => (w.speaker r).asked j
            - (w.speaker r).out ((w.speaker r).first j))
          (coverCount hB.toDevices hd r L hcov (N : ℝ) + 1))
        + b * max 0 (runMax A (coverCount hB.toDevices hd r L hcov (N : ℝ)))
        + (outZeroBound m f r + 4 * (Real.exp m.clockTolerance / m.rate) + max 0 a) := by
  set K := coverCount hB.toDevices hd r L hcov (N : ℝ) with hK
  have hδ : 0 ≤ Real.exp m.clockTolerance / m.rate :=
    div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have hz := outZeroBound_nonneg m f r
  have hm1 := le_max_left 0 (runMax (fun j => (w.speaker r).asked j
    - (w.speaker r).out ((w.speaker r).first j)) (K + 1))
  have hm2 := mul_nonneg hb (le_max_left 0 (runMax A K))
  have hm3 := le_max_left 0 a
  refine max_le (by linarith) ?_
  have hfirst : (w.speaker r).first (B (K + 1)) ≤ K + 1 :=
    ((mem_block_iff _ _ _).1 (hBk (K + 1))).1
  have hBle : B (K + 1) ≤ K + 1 :=
    ((w.speaker r).first_strictMono.id_le (B (K + 1))).trans hfirst
  have h1 := le_runMax (fun j => (w.speaker r).asked j
    - (w.speaker r).out ((w.speaker r).first j)) hBle
  have h2 := (w.speaker r).out_strictMono.monotone hfirst
  have h3 := out_coverCount_succ_le hB.toDevices hd r L hcov (N : ℝ)
  have h4 := abs_le.1 (streaming_abs_out_zero_le hB hs r hoff)
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h5 : max (N : ℝ) ((w.speaker r).out 0) ≤ (N : ℝ) + outZeroBound m f r :=
    max_le (by linarith) (by linarith [h4.2])
  have hcs : coverSample w r L hcov (N : ℝ) - 1 ≤ K :=
    (Nat.sub_le _ _).trans (le_max_right _ _)
  have h6 : max 0 (L (coverSample w r L hcov (N : ℝ) - 1))
      ≤ max 0 a + b * max 0 (runMax A K) := by
    refine max_le (by linarith) ((hL _).trans ?_)
    have h7 := (le_runMax A hcs).trans (le_max_right 0 (runMax A K))
    have h8 := mul_le_mul_of_nonneg_left h7 hb
    linarith [le_max_right 0 a]
  have h9 := le_max_right 0 (runMax (fun j => (w.speaker r).asked j
    - (w.speaker r).out ((w.speaker r).first j)) (K + 1))
  linarith

end Pathwise

/-! ## The block, the count and the time that cover a second, as functions of the outcome -/

section Outcome

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

open Classical in
/-- **The capture block that covers second `N`, in the world of the outcome `ω`**
(`coverBlockOf`); zero for a draw that is not regular. -/
def coverBlockOf (hB : ∀ ω, Builds m f (D ω) (world ω)) (N : ℕ) (ω : Ω) : ℕ :=
  if hd : (D ω).Regular f then coverBlock (hB ω).toDevices hd (N : ℝ) else 0

open Classical in
/-- **The count of output samples of speaker `r` used for the first `N` seconds, in the world of
the outcome `ω`** (`coverCountOf`), at the latency bound `L ω`; zero when the draw is not regular
or the bound does not let the output samples cover every time. -/
def coverCountOf (hB : ∀ ω, Builds m f (D ω) (world ω)) (r : Fin R) (L : Ω → ℕ → ℝ) (N : ℕ)
    (ω : Ω) : ℕ :=
  if h : (D ω).Regular f
      ∧ ∀ T : Time, ∃ K : ℕ, ∀ k, K ≤ k → T + L ω k ≤ ((world ω).speaker r).out k
  then coverCount (hB ω).toDevices h.1 r (L ω) h.2 (N : ℝ) else 0

open Classical in
/-- **The time that covers the first `N` seconds, in the world of the outcome `ω`**
(`coverTimeOf`), at the latency bounds `L ω r` and the blocks `B ω r` of the samples; zero when
the draw is not regular or a bound does not let the output samples cover every time. -/
def coverTimeOf (hB : ∀ ω, Builds m f (D ω) (world ω)) (L : Ω → Fin R → ℕ → ℝ)
    (B : Ω → Fin R → ℕ → ℕ) (N : ℕ) (ω : Ω) : ℝ :=
  if h : (D ω).Regular f
      ∧ ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k → T + L ω r k ≤ ((world ω).speaker r).out k
  then coverTime (hB ω).toDevices h.1 (L ω) h.2 (B ω) N else 0

omit [DecidableEq H] [Countable H] [MeasurableSpace Ω] in
/-- The count of the outcome is the count of its world, when the draw is regular and the output
samples cover every time. -/
theorem coverCountOf_eq (hB : ∀ ω, Builds m f (D ω) (world ω)) (r : Fin R) (L : Ω → ℕ → ℝ)
    (N : ℕ) {ω : Ω} (hd : (D ω).Regular f)
    (hcov : ∀ T : Time, ∃ K : ℕ, ∀ k, K ≤ k → T + L ω k ≤ ((world ω).speaker r).out k) :
    coverCountOf hB r L N ω = coverCount (hB ω).toDevices hd r (L ω) hcov (N : ℝ) := by
  unfold coverCountOf
  rw [dite_eq_left ⟨hd, hcov⟩]

/-- **The time that covers the first `N` seconds exceeds `N` by a variable with an exponential
tail whose factor grows linearly in `N`** (`linTail_coverTimeOf_sub`), under the prior of a
member of the streaming model: when the handling jitters of the devices and the pauses of the
hosts have exponential moments, the pauses leave the hosts idle part of the time, and the
latency bound of every sample is at most `a + b A r k` for variables `A r k` with one
exponential tail. -/
theorem linTail_coverTimeOf_sub (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {θd Md θh Mh : ℝ}
    (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) {θp Mp θq Mq : Fin R → ℝ}
    (hsubDr : ∀ r, SubExpLaw (f.deviceJitterLaw (some (m.device r))) (θp r) (Mp r))
    (hsubHr : ∀ r, SubExpLaw (f.hostPauseLength (m.host r)) (θq r) (Mq r))
    (hgapr : ∀ r, f.hostPauseRate (m.host r) * (Mq r - 1) < θq r)
    {A : Fin R → ℕ → Ω → ℝ} {C α : Fin R → ℝ} {a b : ℝ} (hC : ∀ r, 0 ≤ C r)
    (hα : ∀ r, 0 < α r) (hb : 0 < b)
    (hA : ∀ r k (x : ℝ), P {ω | x < A r k ω}
      ≤ ENNReal.ofReal (C r * Real.exp (-α r * x)))
    {L : Ω → Fin R → ℕ → ℝ} {B : Ω → Fin R → ℕ → ℕ}
    (hL : ∀ᵐ ω ∂P, ∀ r k, L ω r k ≤ a + b * A r k ω)
    (hBk : ∀ᵐ ω ∂P, ∀ r k, k ∈ ((world ω).speaker r).block (B ω r k))
    (hcov : ∀ᵐ ω ∂P, ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k →
      T + L ω r k ≤ ((world ω).speaker r).out k) :
    LinTail P (fun N ω => coverTimeOf hB L B N ω - (N : ℝ)) := by
  have _ := hD.prob
  obtain ⟨Ch, αh, hCh, hαh, hth⟩ := exists_handLag_tail hD hB hex hsubD hsubH hgap
  choose Ca αa hCa hαa hta using fun r =>
    exists_askLag_tail hD hB hex r (hsubDr r) (hsubHr r) (hgapr r)
  have hoffS := streaming_ae_abs_offset_le hD m.sender
  have hoffR : ∀ᵐ ω ∂P, ∀ r : Fin R, |(D ω).offset (m.host r)| ≤ f.offsetRange :=
    ae_all_iff.2 fun r => streaming_ae_abs_offset_le hD (m.host r)
  -- the largest handover lag up to the block that covers second `N`
  have h0 : LinTail P (fun N ω => runMax (fun k => (world ω).source.handed k
      - (world ω).source.capture ((world ω).source.first k)) (coverBlockOf hB N ω)) := by
    refine LinTail.runMax_index (n := coverBlockCap m f) (C' := 0) (α' := 1) hCh hαh
      (c := (1 + ((m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
          + 2 * captureZeroBound m f))
        * (m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ)) + 1)
      ?_ le_rfl one_pos (fun k x _ => hth k x) (coverBlockCap_le m f) fun N i => ?_
    · have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by
        exact_mod_cast m.devBlockSize_pos none
      have h1 : 0 ≤ (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate) :=
        mul_nonneg hbs.le (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
      have h2 := captureZeroBound_nonneg m f
      have h3 : 0 ≤ m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) :=
        div_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hbs.le
      exact add_nonneg (mul_nonneg (by linarith) h3) zero_le_one
    · refine (measure_mono_ae (t := (∅ : Set Ω)) ?_).trans (by rw [measure_empty]; exact bot_le)
      filter_upwards [hD.ae_regular, hoffS] with ω hd hoff hlt
      have h1 : coverBlockOf hB N ω = coverBlock (hB ω).toDevices hd (N : ℝ) := by
        unfold coverBlockOf
        rw [dite_eq_left hd]
      have h2 := coverBlock_le_cap (hB ω) hd (hD.shaped ω) hoff N
      have h3 : coverBlockCap m f N + i < coverBlockOf hB N ω := hlt
      omega
  -- the counts of samples exceed their caps with exponentially small probability
  have hcount : ∀ r, ∃ C' α' : ℝ, 0 ≤ C' ∧ 0 < α' ∧ ∀ N i : ℕ,
      P {ω | outIndexCap m f r (N : ℝ) + 2 + i < coverCountOf hB r (fun ω => L ω r) N ω}
        ≤ ENNReal.ofReal (C' * ((N : ℝ) + 1) * Real.exp (-α' * i)) := fun r => by
    have hδ : 0 < Real.exp (-m.clockTolerance) / m.rate / b :=
      div_pos (div_pos (Real.exp_pos _) m.rate_pos) hb
    have hr1 : Real.exp (-(α r * (Real.exp (-m.clockTolerance) / m.rate / b))) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith [hα r])
    have hC'0 : 0 ≤ C r * Real.exp (α r * (a / b))
        * (1 - Real.exp (-(α r * (Real.exp (-m.clockTolerance) / m.rate / b))))⁻¹ :=
      mul_nonneg (mul_nonneg (hC r) (Real.exp_pos _).le) (inv_nonneg.2 (by linarith))
    refine ⟨C r * Real.exp (α r * (a / b))
        * (1 - Real.exp (-(α r * (Real.exp (-m.clockTolerance) / m.rate / b))))⁻¹,
      α r * (Real.exp (-m.clockTolerance) / m.rate / b), hC'0, mul_pos (hα r) hδ, ?_⟩
    intro N i
    refine (measure_lt_coverCount_le (nS := fun N => outIndexCap m f r (N : ℝ) + 2)
      (Ns := fun ω N => coverCountOf hB r (fun ω => L ω r) N ω) (L := fun ω => L ω r) (a := a)
      (hC r) (hα r) hb (hA r) hD hB r (fun _ => le_rfl) ?_ ?_ N i).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · filter_upwards [hD.ae_regular, hcov] with ω hd hc N
      exact ⟨hd, hc r, (coverCountOf_eq hB r (fun ω => L ω r) N hd (hc r)).le⟩
    · filter_upwards [hL] with ω hω k
      exact hω r k
    · rw [show -(α r * (Real.exp (-m.clockTolerance) / m.rate / b)) * (i : ℝ)
        = -(α r * (Real.exp (-m.clockTolerance) / m.rate / b)) * i from rfl]
      exact expTail_le_linear hC'0 N i
  have hcap : ∀ r (N : ℕ), ((outIndexCap m f r (N : ℝ) + 2 + 1 : ℕ) : ℝ)
      ≤ (m.rate * Real.exp m.clockTolerance
        + (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1) + 3)
        * ((N : ℝ) + 1) := fun r N => by
    have h1 := outIndexCap_le m f r (Nat.cast_nonneg (α := ℝ) N)
    have h2 : 0 ≤ m.rate * Real.exp m.clockTolerance :=
      mul_nonneg m.rate_pos.le (Real.exp_pos _).le
    have h3 : 0 ≤ outZeroBound m f r * m.rate * Real.exp m.clockTolerance :=
      mul_nonneg (mul_nonneg (outZeroBound_nonneg m f r) m.rate_pos.le) (Real.exp_pos _).le
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    push_cast
    nlinarith [mul_nonneg h3 hN]
  have hcap0 : ∀ r, 0 ≤ m.rate * Real.exp m.clockTolerance
      + (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1) + 3 := fun r => by
    have h2 : 0 ≤ m.rate * Real.exp m.clockTolerance :=
      mul_nonneg m.rate_pos.le (Real.exp_pos _).le
    have h3 : 0 ≤ outZeroBound m f r * m.rate * Real.exp m.clockTolerance :=
      mul_nonneg (mul_nonneg (outZeroBound_nonneg m f r) m.rate_pos.le) (Real.exp_pos _).le
    linarith
  -- the largest request lag and the largest value of `A` up to the count
  have h1 : ∀ r, LinTail P (fun N ω => max 0 (runMax (fun k => ((world ω).speaker r).asked k
      - ((world ω).speaker r).out (((world ω).speaker r).first k))
      (coverCountOf hB r (fun ω => L ω r) N ω + 1))) := fun r => by
    obtain ⟨C', α', hC', hα', hJ⟩ := hcount r
    refine (LinTail.runMax_index (n := fun N => outIndexCap m f r (N : ℝ) + 2 + 1) (hCa r)
      (hαa r) (hcap0 r) hC' hα' (hta r) (hcap r) fun N i => ?_).max_zero
    refine (measure_mono fun ω hω => ?_).trans (hJ N i)
    have : outIndexCap m f r (N : ℝ) + 2 + 1 + i
        < coverCountOf hB r (fun ω => L ω r) N ω + 1 := hω
    show outIndexCap m f r (N : ℝ) + 2 + i < coverCountOf hB r (fun ω => L ω r) N ω
    omega
  have h2 : ∀ r, LinTail P (fun N ω => max 0 (runMax (fun k => A r k ω)
      (coverCountOf hB r (fun ω => L ω r) N ω))) := fun r => by
    obtain ⟨C', α', hC', hα', hJ⟩ := hcount r
    refine (LinTail.runMax_index (n := fun N => outIndexCap m f r (N : ℝ) + 2) (hC r) (hα r)
      (hcap0 r) hC' hα' (fun k x _ => hA r k x) (fun N => ?_) hJ).max_zero
    have h3 := hcap r N
    push_cast at h3 ⊢
    linarith
  have hsum := (h0.add (LinTail.sum Finset.univ fun r _ =>
    ((h1 r).add ((h2 r).const_mul hb.le)).add (LinTail.const (P := P)
      (outZeroBound m f r + 4 * (Real.exp m.clockTolerance / m.rate) + max 0 a)))).add
    (LinTail.const (P := P) (captureZeroBound m f
      + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)))
  refine hsum.mono_ae fun N => ?_
  filter_upwards [hD.ae_regular, hoffS, hoffR, hL, hBk, hcov] with ω hd hoS hoR hLω hBω hcω
  have hT : coverTimeOf hB L B N ω = coverTime (hB ω).toDevices hd (L ω) hcω (B ω) N := by
    unfold coverTimeOf
    rw [dite_eq_left ⟨hd, hcω⟩]
  have hbl : coverBlockOf hB N ω = coverBlock (hB ω).toDevices hd (N : ℝ) := by
    unfold coverBlockOf
    rw [dite_eq_left hd]
  have ha := handed_coverBlock_sub_le (hB ω) hd (hD.shaped ω) hoS N
  have hr : ∀ r ∈ (Finset.univ : Finset (Fin R)),
      max 0 (((world ω).speaker r).asked (B ω r
          (coverCount (hB ω).toDevices hd r (L ω r) (hcω r) (N : ℝ) + 1)) - (N : ℝ))
        ≤ max 0 (runMax (fun k => ((world ω).speaker r).asked k
            - ((world ω).speaker r).out (((world ω).speaker r).first k))
            (coverCountOf hB r (fun ω => L ω r) N ω + 1))
          + b * max 0 (runMax (fun k => A r k ω) (coverCountOf hB r (fun ω => L ω r) N ω))
          + (outZeroBound m f r + 4 * (Real.exp m.clockTolerance / m.rate) + max 0 a) :=
    fun r _ => by
      rw [coverCountOf_eq hB r (fun ω => L ω r) N hd (hcω r)]
      exact asked_cover_sub_le (hB ω) hd (hD.shaped ω) r (hoR r) (L ω r) (hcω r) (hBω r) N hb.le
        (hLω r)
  have hs := Finset.sum_le_sum hr
  rw [hT, hbl]
  unfold coverTime
  linarith

omit [DecidableEq H] [Countable H] [MeasurableSpace Ω] in
/-- The largest of the squares of nonnegative values is at most the square of the largest. -/
theorem runMax_sq_le {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (n : ℕ) :
    runMax (fun j => A j ^ 2) n ≤ max 0 (runMax A n) ^ 2 := by
  unfold runMax
  refine Finset.sup'_le _ _ fun j hj => ?_
  have h1 : A j ≤ runMax A n := le_runMax A (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  exact pow_le_pow_left₀ (hA j) (h1.trans (le_max_right 0 (runMax A n))) 2

/-- **The largest handover lag of the capture blocks that start by a time `T N`**
(`linTail_runMax_handLag_blocksBy`) has an exponential tail with a factor that grows linearly in
`N`, when `T N - N` has one. -/
theorem linTail_runMax_handLag_blocksBy (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {θd Md θh Mh : ℝ} (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) {T : ℕ → Ω → ℝ}
    (hT : LinTail P (fun N ω => T N ω - (N : ℝ))) :
    LinTail P (fun N ω => runMax (fun k => (world ω).source.handed k
      - (world ω).source.capture ((world ω).source.first k))
      (blocksBy m (world ω) (T N ω))) := by
  have _ := hD.prob
  obtain ⟨Ch, αh, hCh, hαh, hth⟩ := exists_handLag_tail hD hB hex hsubD hsubH hgap
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  set ρb : ℝ := m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) with hρb
  have hρ0 : 0 < ρb := div_pos (mul_pos m.rate_pos (Real.exp_pos _)) hbs
  have hz := captureZeroBound_nonneg m f
  obtain ⟨C', α', hC', hα', hJ⟩ := LinTail.index_tail hT
    (J := fun N ω => blocksBy m (world ω) (T N ω))
    (n := fun N => ⌈((N : ℝ) + captureZeroBound m f) * ρb⌉₊ + 1) hρ0 fun N => by
      filter_upwards [streaming_ae_abs_offset_le hD m.sender] with ω hoff
      have h3 := abs_le.1 (streaming_abs_capture_zero_le (hB ω) (hD.shaped ω) hoff)
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hm := le_max_left 0 (T N ω - (N : ℝ))
      have h4 : max 0 (T N ω - (world ω).source.capture 0)
          ≤ (N : ℝ) + captureZeroBound m f + max 0 (T N ω - (N : ℝ)) :=
        max_le (by linarith) (by linarith [le_max_right 0 (T N ω - (N : ℝ)), h3.1])
      have h5 := (Nat.ceil_lt_add_one (mul_nonneg
        (le_max_left 0 (T N ω - (world ω).source.capture 0)) hρ0.le)).le
      have h6 := mul_le_mul_of_nonneg_right h4 hρ0.le
      have h7 := Nat.le_ceil (((N : ℝ) + captureZeroBound m f) * ρb)
      show ((blocksBy m (world ω) (T N ω) : ℕ) : ℝ)
        ≤ ((⌈((N : ℝ) + captureZeroBound m f) * ρb⌉₊ + 1 : ℕ) : ℝ)
          + ρb * max 0 (T N ω - (N : ℝ))
      unfold blocksBy
      push_cast
      rw [← hρb]
      linarith
  refine LinTail.runMax_index (n := fun N => ⌈((N : ℝ) + captureZeroBound m f) * ρb⌉₊ + 1)
    (c := (1 + captureZeroBound m f) * ρb + 2) hCh hαh
    (add_nonneg (mul_nonneg (by linarith) hρ0.le) zero_le_two) hC' hα' (fun k x _ => hth k x)
    (fun N => ?_) hJ
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 := (Nat.ceil_lt_add_one (mul_nonneg (add_nonneg hN hz) hρ0.le)).le
  push_cast
  nlinarith [mul_nonneg hN hρ0.le, mul_nonneg (mul_nonneg hN hz) hρ0.le, mul_nonneg hz hρ0.le]

/-- **The square of the bound of the blocks handed over since the last timer event has mean
rate zero** (`meanRateLe_timerBlockBound_sq`), at times `T N` that exceed `N` by a variable with
an exponential tail whose factor grows linearly in `N`. -/
theorem meanRateLe_timerBlockBound_sq (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {θd Md θh Mh : ℝ} (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) (p : ProtocolParams ℝ)
    {T : ℕ → Ω → ℝ} (hT : LinTail P (fun N ω => T N ω - (N : ℝ))) :
    MeanRateLe P (fun N ω => timerBlockBound m (world ω) p (fun N => T N ω) N ^ 2) 0 := by
  have _ := hD.prob
  have h := (linTail_runMax_handLag_blocksBy hD hB hex hsubD hsubH hgap hT).meanRateLe_pow
    (p := 2) two_ne_zero
  set a := m.rate * Real.exp m.clockTolerance / ((ToldConfig.ofTold m).capBlock : ℝ) with haa
  set t := Real.exp m.clockTolerance * p.tick with ht
  refine (((MeanRateLe.const (P := P) (2 + 4 * a ^ 2 * t ^ 2)).add
    (h.const_mul (by positivity : (0 : ℝ) ≤ 4 * a ^ 2))).mono (by simp)).mono_fun fun N =>
      ae_of_all _ fun ω => ?_
  have hlag : ∀ j, 0 ≤ (world ω).source.handed j
      - (world ω).source.capture ((world ω).source.first j) := fun j =>
    sub_nonneg.2 (devices_capture_first_le_handed (hB ω).toDevices j)
  have hM0 : 0 ≤ runMax (fun j => ((world ω).source.handed j
      - (world ω).source.capture ((world ω).source.first j)) ^ 2)
      (blocksBy m (world ω) (T N ω)) :=
    (sq_nonneg _).trans (le_runMax (fun j => ((world ω).source.handed j
      - (world ω).source.capture ((world ω).source.first j)) ^ 2) (Nat.zero_le _))
  have hq := Real.sq_sqrt hM0
  have hle := runMax_sq_le hlag (blocksBy m (world ω) (T N ω))
  unfold timerBlockBound
  rw [← haa, ← ht]
  set q := Real.sqrt (runMax (fun j => ((world ω).source.handed j
    - (world ω).source.capture ((world ω).source.first j)) ^ 2)
    (blocksBy m (world ω) (T N ω))) with hqd
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have h8 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * a ^ 2)
  nlinarith [sq_nonneg (1 - (t + q) * a), sq_nonneg ((t - q) * a)]

end Outcome

end Unisono.Solutions.Adaptive

end
