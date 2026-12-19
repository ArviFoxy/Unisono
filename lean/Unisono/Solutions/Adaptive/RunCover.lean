/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunStart

/-!
# Times and sample counts that cover the first seconds of a run

`run_cost_le_of_time_rates` of `Unisono.Solutions.Adaptive.RunHorizon` asks, for every whole number
`N` of seconds, for a time `τ N` by which every capture block with a frame before `N` is handed
over, and for a count `Ns N r` of output samples of each speaker `r` that holds every sample
playing a frame captured before `N`, with `τ` of rate `1`. This file builds both from three
lags that grow slower than linearly, on one path:

* the time from the capture of the first frame of a block to its handover,
* the time from the first output sample of a playback block to the handling of its request,
* a bound `L k` of the latency of what output sample `k` plays.

Main definitions and statements:

* `GrowthRateLe.of_self_bound`: a sequence bounded by `ν` times `n` plus an arbitrarily small
  multiple of itself has rate at most `ν`.
* `coverBlock`: the first capture block whose first frame is captured at or after a time.
* `coverSample`, `coverCount`: the first output sample from which on every sample leaves at
  least its latency bound after a time, and the count of samples used for that time.
* `coverTime`: the handover of `coverBlock N`, moved after the requests of the blocks of the
  samples `coverCount N r + 1`.
* `growthRateLe_coverCount`, `growthRateLe_coverTime`: the count has rate at most `rate e^κ` and
  the time has rate at most `1`.

What this file does not show: that the three lags grow slower than linearly.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

/-- **A sequence bounded through itself** (`GrowthRateLe.of_self_bound`): if for every `η > 0`
there is `b` with `A n ≤ ν (n + η A n + b)` for all `n`, then `A` has rate at most `ν`. -/
theorem GrowthRateLe.of_self_bound {A : ℕ → ℝ} {ν : ℝ} (hν : 0 < ν)
    (h : ∀ η : ℝ, 0 < η → ∃ b : ℝ, ∀ n : ℕ, A n ≤ ν * (n + η * A n + b)) :
    GrowthRateLe A ν := fun η' hη' => by
  have hs : 0 < ν + η' := by linarith
  have hp : 0 < ν * (ν + η') := mul_pos hν hs
  obtain ⟨η, hη0, hηe⟩ : ∃ η : ℝ, 0 < η ∧ η * (ν * (ν + η')) = η' :=
    ⟨η' / (ν * (ν + η')), div_pos hη' hp, div_mul_cancel₀ _ hp.ne'⟩
  obtain ⟨b, hb⟩ := h η hη0
  refine ⟨(ν + η') * b, fun n => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (hb n) hs.le
  have e : ν * (n + η * A n + b) * (ν + η')
      = ν * (ν + η') * (n + b) + η * (ν * (ν + η')) * A n := by ring
  rw [e, hηe] at h1
  have h2 : A n * ν ≤ (ν + η') * (n + b) * ν := by linarith
  have h3 := le_of_mul_le_mul_right h2 hν
  linarith

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-! ## The capture block that covers a time -/

/-- The capture times of `n` consecutive frames span between `n` nominal sample times at the
fastest and at the slowest device clock. -/
theorem devices_capture_add_bounds (hw : Devices m f d w) (hd : d.Regular f) (j n : ℕ) :
    (n : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
        ≤ w.source.capture (j + n) - w.source.capture j
      ∧ w.source.capture (j + n) - w.source.capture j
        ≤ (n : ℝ) * (Real.exp m.clockTolerance / m.rate) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := devices_capture_succ_bounds hw hd (j + n)
    rw [← Nat.add_assoc]
    push_cast
    constructor <;> linarith [ih.1, ih.2]

/-- Output sample `j + n` leaves at most `n` nominal sample times at the slowest device clock
after output sample `j`. -/
theorem devices_out_add_le (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (j n : ℕ) :
    (w.speaker r).out (j + n)
      ≤ (w.speaker r).out j + (n : ℝ) * (Real.exp m.clockTolerance / m.rate) := by
  have h := (devices_out_sub_bounds hw hd r (Nat.le_add_right j n)).2
  rw [Nat.add_sub_cancel_left] at h
  linarith

/-- Some capture block has its first frame captured at or after time `T`. -/
theorem exists_capture_first_ge (hw : Devices m f d w) (hd : d.Regular f) (T : Time) :
    ∃ b : ℕ, T ≤ w.source.capture (w.source.first b) := by
  obtain ⟨N, hN⟩ := devices_exists_capture_ge hw hd T
  exact ⟨N, hN _ (w.source.first_strictMono.id_le N)⟩

/-- **The capture block that covers time `T`** (`coverBlock`): the first block whose first frame
is captured at or after `T`. -/
def coverBlock (hw : Devices m f d w) (hd : d.Regular f) (T : Time) : ℕ :=
  Nat.find (exists_capture_first_ge hw hd T)

/-- The first frame of the block that covers `T` is captured at or after `T`. -/
theorem le_capture_first_coverBlock (hw : Devices m f d w) (hd : d.Regular f) (T : Time) :
    T ≤ w.source.capture (w.source.first (coverBlock hw hd T)) :=
  Nat.find_spec (exists_capture_first_ge hw hd T)

/-- The first frame of a block before the one that covers `T` is captured before `T`. -/
theorem capture_first_lt_of_lt_coverBlock (hw : Devices m f d w) (hd : d.Regular f) {T : Time}
    {b : ℕ} (h : b < coverBlock hw hd T) : w.source.capture (w.source.first b) < T :=
  not_le.1 (Nat.find_min (exists_capture_first_ge hw hd T) h)

/-- A block whose first frame is captured before `T` is before the block that covers `T`. -/
theorem lt_coverBlock (hw : Devices m f d w) (hd : d.Regular f) {T : Time} {b : ℕ}
    (h : w.source.capture (w.source.first b) < T) : b < coverBlock hw hd T := by
  by_contra hge
  have h1 := w.source.capture_strictMono.monotone
    (w.source.first_strictMono.monotone (not_lt.1 hge))
  linarith [le_capture_first_coverBlock hw hd T]

/-- The first frame of the block that covers `T` is captured at most one block after `T`, or is
frame `0`. -/
theorem capture_first_coverBlock_le (hw : Devices m f d w) (hd : d.Regular f) (T : Time) :
    w.source.capture (w.source.first (coverBlock hw hd T))
      ≤ max (w.source.capture 0)
        (T + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)) := by
  rcases Nat.eq_zero_or_pos (coverBlock hw hd T) with h0 | hpos
  · rw [h0, w.source.first_zero]
    exact le_max_left _ _
  · obtain ⟨b, hb⟩ : ∃ b, coverBlock hw hd T = b + 1 := ⟨coverBlock hw hd T - 1, by omega⟩
    have hlt := capture_first_lt_of_lt_coverBlock hw hd (T := T) (b := b) (by omega)
    have h2 := (devices_capture_add_bounds hw hd (w.source.first b) (m.devBlockSize none)).2
    have e : w.source.first (b + 1) = w.source.first b + m.devBlockSize none := by
      rw [hw.capture_first, hw.capture_first]
      ring
    rw [hb, e]
    exact le_max_of_le_right (by linarith)

/-- The block that covers `T` is at most the frames up to its first frame, in blocks. -/
theorem coverBlock_mul_le (hw : Devices m f d w) (hd : d.Regular f) (T : Time) :
    (coverBlock hw hd T : ℝ)
        * ((m.devBlockSize none : ℝ) * (Real.exp (-m.clockTolerance) / m.rate))
      ≤ w.source.capture (w.source.first (coverBlock hw hd T)) - w.source.capture 0 := by
  have h := (devices_capture_sub_zero_bounds hw hd (w.source.first (coverBlock hw hd T))).1
  rw [hw.capture_first] at h ⊢
  push_cast at h
  linarith

/-- The capture time of the first frame of the block that covers `N` has rate at most `1`. -/
theorem growthRateLe_capture_first_coverBlock (hw : Devices m f d w) (hd : d.Regular f) :
    GrowthRateLe (fun N : ℕ => w.source.capture (w.source.first (coverBlock hw hd (N : ℝ))))
      1 := by
  have hspan : 0 ≤ (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
  refine (((GrowthRateLe.natCast_mul 1).add (GrowthRateLe.const
    ((m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
      + |w.source.capture 0|))).mono (add_zero 1).le).mono_fun fun N => ?_
  refine (capture_first_coverBlock_le hw hd (N : ℝ)).trans (max_le ?_ ?_)
  · have h1 := le_abs_self (w.source.capture 0)
    have h2 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  · have h1 := abs_nonneg (w.source.capture 0)
    linarith

/-- The block that covers `N` has rate at most `rate e^κ` frames per second, in blocks. -/
theorem growthRateLe_coverBlock (hw : Devices m f d w) (hd : d.Regular f) :
    GrowthRateLe (fun N : ℕ => (coverBlock hw hd (N : ℝ) : ℝ))
      (m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ)) := by
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hr := m.rate_pos
  have he := Real.exp_pos m.clockTolerance
  set a : ℝ := m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have hinv : (m.devBlockSize none : ℝ) * (Real.exp (-m.clockTolerance) / m.rate) * a = 1 := by
    rw [ha, Real.exp_neg]
    field_simp
  set c : ℝ := (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
    + 2 * |w.source.capture 0| with hc
  refine (((GrowthRateLe.natCast_mul a).add (GrowthRateLe.const (a * c))).mono
    (add_zero a).le).mono_fun fun N => ?_
  have h1 := coverBlock_mul_le hw hd (N : ℝ)
  have h2 := capture_first_coverBlock_le hw hd (N : ℝ)
  have h3 : max (w.source.capture 0)
      ((N : ℝ) + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate))
      ≤ (N : ℝ) + (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate)
        + |w.source.capture 0| := by
    have hspan : 0 ≤ (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate) := by
      positivity
    have h4 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    refine max_le ?_ ?_
    · linarith [le_abs_self (w.source.capture 0)]
    · linarith [abs_nonneg (w.source.capture 0)]
  have h5 : (coverBlock hw hd (N : ℝ) : ℝ)
      * ((m.devBlockSize none : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)) ≤ (N : ℝ) + c := by
    rw [hc]
    linarith [neg_abs_le (w.source.capture 0)]
  have h6 := mul_le_mul_of_nonneg_right h5 ha0
  have e : (coverBlock hw hd (N : ℝ) : ℝ)
      * ((m.devBlockSize none : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)) * a
      = (coverBlock hw hd (N : ℝ) : ℝ) := by
    rw [mul_assoc, hinv, mul_one]
  rw [e] at h6
  linarith

/-- **The handover of the block that covers `N` has rate at most `1`**
(`growthRateLe_handed_coverBlock`), if the time from the capture of the first frame of a block to
its handover grows slower than linearly in the block. -/
theorem growthRateLe_handed_coverBlock (hw : Devices m f d w) (hd : d.Regular f)
    (hV : GrowthRateLe
      (fun j => w.source.handed j - w.source.capture (w.source.first j)) 0) :
    GrowthRateLe (fun N : ℕ => w.source.handed (coverBlock hw hd (N : ℝ))) 1 := by
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have ha0 : 0 ≤ m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) :=
    div_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hbs.le
  have h1 := GrowthRateLe.comp le_rfl ha0 hV (growthRateLe_coverBlock hw hd)
  have h2 := (growthRateLe_capture_first_coverBlock hw hd).add h1
  exact (h2.mono (by rw [mul_zero, add_zero])).mono_fun fun N =>
    le_of_eq (add_sub_cancel _ _).symm

/-! ## The output samples that cover a time -/

/-- From some output sample on, every sample leaves at least `L k` after `T`, if `L` grows slower
than linearly. -/
theorem exists_out_cover (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) {L : ℕ → ℝ}
    (hL : GrowthRateLe L 0) (T : Time) :
    ∃ K : ℕ, ∀ k, K ≤ k → T + L k ≤ (w.speaker r).out k := by
  have hc : 0 < Real.exp (-m.clockTolerance) / m.rate / 2 :=
    half_pos (div_pos (Real.exp_pos _) m.rate_pos)
  obtain ⟨b, hb⟩ := hL _ hc
  obtain ⟨K, hK⟩ := exists_nat_ge
    ((T + b - (w.speaker r).out 0) / (Real.exp (-m.clockTolerance) / m.rate / 2))
  refine ⟨K, fun k hk => ?_⟩
  have h1 := (devices_out_sub_bounds hw hd r (Nat.zero_le k)).1
  rw [Nat.sub_zero] at h1
  have h2 := (div_le_iff₀ hc).1 hK
  have h3 : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4 := mul_le_mul_of_nonneg_right h3 hc.le
  have h5 := hb k
  rw [zero_add] at h5
  linarith

section Count

variable (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (L : ℕ → ℝ)
  (hcov : ∀ T : Time, ∃ K : ℕ, ∀ k, K ≤ k → T + L k ≤ (w.speaker r).out k)

open Classical in
/-- **The output sample that covers time `T`** (`coverSample`): the first sample from which on
every sample `k` leaves at least `L k` after `T`. -/
def coverSample (w : World H R) (r : Fin R) (L : ℕ → ℝ)
    (hcov : ∀ T : Time, ∃ K : ℕ, ∀ k, K ≤ k → T + L k ≤ (w.speaker r).out k) (T : Time) : ℕ :=
  Nat.find (hcov T)

/-- A sample that leaves less than `L k` after `T` is before the sample that covers `T`. -/
theorem lt_coverSample {T : Time} {k : ℕ} (h : (w.speaker r).out k < T + L k) :
    k < coverSample w r L hcov T := by
  classical
  by_contra hge
  have h1 := Nat.find_spec (hcov T) k (not_lt.1 hge)
  linarith

/-- The sample before the one that covers `T` leaves less than its latency bound after `T`. -/
theorem out_coverSample_pred_lt {T : Time} (h : 0 < coverSample w r L hcov T) :
    (w.speaker r).out (coverSample w r L hcov T - 1)
      < T + L (coverSample w r L hcov T - 1) := by
  classical
  have hmin := Nat.find_min (hcov T)
    (show coverSample w r L hcov T - 1 < Nat.find (hcov T) from Nat.sub_lt h one_pos)
  push Not at hmin
  obtain ⟨k, hk, hlt⟩ := hmin
  rcases Nat.lt_or_ge k (coverSample w r L hcov T) with hk' | hk'
  · have e : k = coverSample w r L hcov T - 1 := by omega
    rw [← e]
    exact hlt
  · exact absurd (Nat.find_spec (hcov T) k hk') (not_le.2 hlt)

/-- **The count of output samples used for time `T`** (`coverCount`): two more than the samples
that leave before `T`, or the sample that covers `T` if that is later. -/
def coverCount (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (L : ℕ → ℝ)
    (hcov : ∀ T : Time, ∃ K : ℕ, ∀ k, K ≤ k → T + L k ≤ (w.speaker r).out k) (T : Time) : ℕ :=
  max (outIndexBefore hw hd r T + 2) (coverSample w r L hcov T)

/-- The count holds two more than the samples that leave before `T`. -/
theorem outIndexBefore_add_two_le_coverCount (T : Time) :
    outIndexBefore hw hd r T + 2 ≤ coverCount hw hd r L hcov T :=
  le_max_left _ _

/-- **The count holds every sample that plays a frame captured before `T`**
(`lt_coverCount_of_plays`), when `L k` bounds the latency of what sample `k` plays. -/
theorem lt_coverCount_of_plays {plays : ℕ → Option ℝ}
    (hlat : ∀ k x, plays k = some x → (w.speaker r).out k - w.captured x ≤ L k) {T : Time}
    {k : ℕ} {x : ℝ} (hx : plays k = some x)
    (hj : ∃ j : ℕ, w.source.capture j < T ∧ x ≤ (j : ℝ)) :
    k < coverCount hw hd r L hcov T := by
  obtain ⟨j, hjT, hxj⟩ := hj
  have h1 := w.captured_le_capture hxj
  have h2 := hlat k x hx
  exact lt_of_lt_of_le (lt_coverSample r L hcov (by linarith)) (le_max_right _ _)

/-- The sample after the count leaves at most four sample times after `T` or after sample `0`,
plus the latency bound of the sample before the one that covers `T`. -/
theorem out_coverCount_succ_le (T : Time) :
    (w.speaker r).out (coverCount hw hd r L hcov T + 1)
      ≤ max T ((w.speaker r).out 0) + 4 * (Real.exp m.clockTolerance / m.rate)
        + max 0 (L (coverSample w r L hcov T - 1)) := by
  have hδ : 0 ≤ Real.exp m.clockTolerance / m.rate :=
    div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have hL0 := le_max_left 0 (L (coverSample w r L hcov T - 1))
  have hdef : coverCount hw hd r L hcov T
      = max (outIndexBefore hw hd r T + 2) (coverSample w r L hcov T) := rfl
  rcases le_total (coverSample w r L hcov T) (outIndexBefore hw hd r T + 2) with hle | hle
  · rcases Nat.eq_zero_or_pos (outIndexBefore hw hd r T) with h0 | hpos
    · have e : coverCount hw hd r L hcov T + 1 = 0 + 3 := by omega
      have h1 := devices_out_add_le hw hd r 0 3
      rw [e]
      push_cast at h1
      linarith [le_max_right T ((w.speaker r).out 0)]
    · obtain ⟨i, hi⟩ : ∃ i, outIndexBefore hw hd r T = i + 1 :=
        ⟨outIndexBefore hw hd r T - 1, by omega⟩
      have hlt := (out_lt_iff_lt_outIndexBefore hw hd r T i).2 (by omega)
      have e : coverCount hw hd r L hcov T + 1 = i + 4 := by omega
      have h1 := devices_out_add_le hw hd r i 4
      rw [e]
      push_cast at h1
      linarith [le_max_left T ((w.speaker r).out 0)]
  · have hpos : 0 < coverSample w r L hcov T := by omega
    have hlt := out_coverSample_pred_lt r L hcov hpos
    have e : coverCount hw hd r L hcov T + 1 = coverSample w r L hcov T - 1 + 2 := by omega
    have h1 := devices_out_add_le hw hd r (coverSample w r L hcov T - 1) 2
    rw [e]
    push_cast at h1
    linarith [le_max_left T ((w.speaker r).out 0),
      le_max_right 0 (L (coverSample w r L hcov T - 1))]

/-- **The count has rate at most `rate e^κ`** (`growthRateLe_coverCount_succ`), if `L` grows
slower than linearly. -/
theorem growthRateLe_coverCount_succ (hL : GrowthRateLe L 0) :
    GrowthRateLe (fun N : ℕ => ((coverCount hw hd r L hcov (N : ℝ) : ℕ) : ℝ) + 1)
      (m.rate * Real.exp m.clockTolerance) := by
  have hr := m.rate_pos
  have he := Real.exp_pos m.clockTolerance
  have hν : 0 < m.rate * Real.exp m.clockTolerance := mul_pos hr he
  have hinv : m.rate * Real.exp m.clockTolerance * (Real.exp (-m.clockTolerance) / m.rate)
      = 1 := by
    rw [Real.exp_neg]
    field_simp
  refine GrowthRateLe.of_self_bound hν fun η hη => ?_
  obtain ⟨b₀, hb₀⟩ := hL η hη
  refine ⟨2 * |(w.speaker r).out 0| + 4 * (Real.exp m.clockTolerance / m.rate) + |b₀|,
    fun N => ?_⟩
  set M : ℕ := coverCount hw hd r L hcov (N : ℝ) + 1 with hM
  have hMc : ((coverCount hw hd r L hcov (N : ℝ) : ℕ) : ℝ) + 1 = (M : ℝ) := by
    rw [hM]
    push_cast
    ring
  rw [hMc]
  have h1 := (devices_out_sub_bounds hw hd r (Nat.zero_le M)).1
  rw [Nat.sub_zero] at h1
  have h2 := out_coverCount_succ_le hw hd r L hcov (N : ℝ)
  rw [← hM] at h2
  have h3 : max (N : ℝ) ((w.speaker r).out 0) ≤ (N : ℝ) + |(w.speaker r).out 0| := by
    have h4 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    refine max_le ?_ ?_
    · linarith [abs_nonneg ((w.speaker r).out 0)]
    · linarith [le_abs_self ((w.speaker r).out 0)]
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have h5 : max 0 (L (coverSample w r L hcov (N : ℝ) - 1)) ≤ η * (M : ℝ) + |b₀| := by
    refine max_le (add_nonneg (mul_nonneg hη.le hM0) (abs_nonneg _)) ?_
    have h6 := hb₀ (coverSample w r L hcov (N : ℝ) - 1)
    rw [zero_add] at h6
    have h7 : ((coverSample w r L hcov (N : ℝ) - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      have hle : coverSample w r L hcov (N : ℝ) ≤ coverCount hw hd r L hcov (N : ℝ) :=
        le_max_right _ _
      exact_mod_cast (show coverSample w r L hcov (N : ℝ) - 1 ≤ M by omega)
    have h8 := mul_le_mul_of_nonneg_left h7 hη.le
    linarith [le_abs_self b₀]
  have h9 : (M : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
      ≤ (N : ℝ) + η * (M : ℝ)
        + (2 * |(w.speaker r).out 0| + 4 * (Real.exp m.clockTolerance / m.rate) + |b₀|) := by
    linarith [neg_abs_le ((w.speaker r).out 0)]
  have h10 := mul_le_mul_of_nonneg_left h9 hν.le
  have e : m.rate * Real.exp m.clockTolerance
      * ((M : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)) = (M : ℝ) := by
    rw [mul_left_comm, hinv, mul_one]
  rw [e] at h10
  exact h10

/-- The count has rate at most `rate e^κ`. -/
theorem growthRateLe_coverCount (hL : GrowthRateLe L 0) :
    GrowthRateLe (fun N : ℕ => ((coverCount hw hd r L hcov (N : ℝ) : ℕ) : ℝ))
      (m.rate * Real.exp m.clockTolerance) :=
  (growthRateLe_coverCount_succ hw hd r L hcov hL).mono_fun fun _ => by linarith

/-- **The sample after the count leaves `N` seconds plus a time that grows slower than linearly**
(`growthRateLe_out_coverCount_sub`). -/
theorem growthRateLe_out_coverCount_sub (hL : GrowthRateLe L 0) :
    GrowthRateLe (fun N : ℕ =>
      (w.speaker r).out (coverCount hw hd r L hcov (N : ℝ) + 1) - (N : ℝ)) 0 := by
  have hν : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hK : GrowthRateLe (fun N : ℕ => ((coverSample w r L hcov (N : ℝ) - 1 : ℕ) : ℝ))
      (m.rate * Real.exp m.clockTolerance) :=
    (growthRateLe_coverCount_succ hw hd r L hcov hL).mono_fun fun N => by
      have hle : coverSample w r L hcov (N : ℝ) ≤ coverCount hw hd r L hcov (N : ℝ) :=
        le_max_right _ _
      have h1 : ((coverSample w r L hcov (N : ℝ) - 1 : ℕ) : ℝ)
          ≤ ((coverCount hw hd r L hcov (N : ℝ) : ℕ) : ℝ) := by
        exact_mod_cast (show coverSample w r L hcov (N : ℝ) - 1
          ≤ coverCount hw hd r L hcov (N : ℝ) by omega)
      linarith
  have h1 := ((GrowthRateLe.comp le_rfl hν hL hK).mono (mul_zero _).le).max_zero le_rfl
  refine (((GrowthRateLe.const (|(w.speaker r).out 0|
    + 4 * (Real.exp m.clockTolerance / m.rate))).add h1).mono (add_zero 0).le).mono_fun
    fun N => ?_
  have h2 := out_coverCount_succ_le hw hd r L hcov (N : ℝ)
  have h3 : max (N : ℝ) ((w.speaker r).out 0) ≤ (N : ℝ) + |(w.speaker r).out 0| := by
    have h4 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    refine max_le ?_ ?_
    · linarith [abs_nonneg ((w.speaker r).out 0)]
    · linarith [le_abs_self ((w.speaker r).out 0)]
  linarith

/-- **The request of the block of the sample after the count is handled `N` seconds plus a time
that grows slower than linearly** (`growthRateLe_asked_cover_sub`), if the time from the first
output sample of a playback block to the handling of its request grows slower than linearly. -/
theorem growthRateLe_asked_cover_sub (hL : GrowthRateLe L 0)
    (hW : GrowthRateLe
      (fun j => (w.speaker r).asked j - (w.speaker r).out ((w.speaker r).first j)) 0)
    {B : ℕ → ℕ} (hB : ∀ k, k ∈ (w.speaker r).block (B k)) :
    GrowthRateLe (fun N : ℕ =>
      (w.speaker r).asked (B (coverCount hw hd r L hcov (N : ℝ) + 1)) - (N : ℝ)) 0 := by
  have hν : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hfirst : ∀ k, (w.speaker r).first (B k) ≤ k := fun k => by
    have h := hB k
    unfold PlaybackDevice.block at h
    rw [List.mem_range'_1] at h
    exact h.1
  have hBle : ∀ k, B k ≤ k := fun k =>
    ((w.speaker r).first_strictMono.id_le (B k)).trans (hfirst k)
  have hK : GrowthRateLe (fun N : ℕ => ((B (coverCount hw hd r L hcov (N : ℝ) + 1) : ℕ) : ℝ))
      (m.rate * Real.exp m.clockTolerance) :=
    (growthRateLe_coverCount_succ hw hd r L hcov hL).mono_fun fun N => by
      exact_mod_cast hBle (coverCount hw hd r L hcov (N : ℝ) + 1)
  have h1 := (GrowthRateLe.comp le_rfl hν hW hK).mono (mul_zero _).le
  refine ((h1.add (growthRateLe_out_coverCount_sub hw hd r L hcov hL)).mono
    (add_zero 0).le).mono_fun fun N => ?_
  have h2 := (w.speaker r).out_strictMono.monotone
    (hfirst (coverCount hw hd r L hcov (N : ℝ) + 1))
  linarith

end Count

/-! ## The time that covers the first seconds -/

section Time

variable (hw : Devices m f d w) (hd : d.Regular f) (L : Fin R → ℕ → ℝ)
  (hcov : ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k → T + L r k ≤ (w.speaker r).out k)
  (B : Fin R → ℕ → ℕ)

/-- **The time that covers the first `N` seconds** (`coverTime`): the handover of the capture
block that covers `N`, plus, for every speaker, how long after `N` the request of the block of
the sample after its count is handled. -/
def coverTime (hw : Devices m f d w) (hd : d.Regular f) (L : Fin R → ℕ → ℝ)
    (hcov : ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k → T + L r k ≤ (w.speaker r).out k)
    (B : Fin R → ℕ → ℕ) (N : ℕ) : ℝ :=
  w.source.handed (coverBlock hw hd (N : ℝ))
    + ∑ r, max 0 ((w.speaker r).asked (B r (coverCount hw hd r (L r) (hcov r) (N : ℝ) + 1))
      - (N : ℝ))

/-- The handover of the block that covers `N` is at or before the time that covers `N`. -/
theorem handed_coverBlock_le_coverTime (N : ℕ) :
    w.source.handed (coverBlock hw hd (N : ℝ)) ≤ coverTime hw hd L hcov B N :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left 0 _)

/-- Capture block `0` is handed over by the time that covers `N`. -/
theorem handed_zero_le_coverTime (N : ℕ) : w.source.handed 0 ≤ coverTime hw hd L hcov B N :=
  (w.source.handed_mono (Nat.zero_le _)).trans (handed_coverBlock_le_coverTime hw hd L hcov B N)

/-- Every capture block with a frame before `N` is handed over by the time that covers `N`. -/
theorem handed_le_coverTime {N b : ℕ} (h : w.source.capture (w.source.first b) < (N : ℝ)) :
    w.source.handed b ≤ coverTime hw hd L hcov B N :=
  (w.source.handed_mono (lt_coverBlock hw hd h).le).trans
    (handed_coverBlock_le_coverTime hw hd L hcov B N)

/-- The request of the block of the sample after the count is handled by the time that covers
`N`. -/
theorem asked_le_coverTime (N : ℕ) (r : Fin R) :
    (w.speaker r).asked (B r (coverCount hw hd r (L r) (hcov r) (N : ℝ) + 1))
      ≤ coverTime hw hd L hcov B N := by
  have h1 := le_capture_first_coverBlock hw hd (N : ℝ)
  have h2 : w.source.first (coverBlock hw hd (N : ℝ))
      ≤ w.source.first (coverBlock hw hd (N : ℝ) + 1) - 1 :=
    Nat.le_sub_one_of_lt (w.source.first_strictMono (Nat.lt_succ_self _))
  have h3 := w.source.capture_strictMono.monotone h2
  have h4 := w.source.handed_after (coverBlock hw hd (N : ℝ))
  have h5 := Finset.single_le_sum
    (f := fun r => max 0 ((w.speaker r).asked
      (B r (coverCount hw hd r (L r) (hcov r) (N : ℝ) + 1)) - (N : ℝ)))
    (fun _ _ => le_max_left 0 _) (Finset.mem_univ r)
  have h6 := le_max_right 0 ((w.speaker r).asked
    (B r (coverCount hw hd r (L r) (hcov r) (N : ℝ) + 1)) - (N : ℝ))
  unfold coverTime
  linarith

/-- **The time that covers the first `N` seconds has rate at most `1`**
(`growthRateLe_coverTime`), if the three lags grow slower than linearly. -/
theorem growthRateLe_coverTime (hL : ∀ r, GrowthRateLe (L r) 0)
    (hV : GrowthRateLe
      (fun j => w.source.handed j - w.source.capture (w.source.first j)) 0)
    (hW : ∀ r, GrowthRateLe
      (fun j => (w.speaker r).asked j - (w.speaker r).out ((w.speaker r).first j)) 0)
    (hB : ∀ r k, k ∈ (w.speaker r).block (B r k)) :
    GrowthRateLe (coverTime hw hd L hcov B) 1 := by
  have h1 := GrowthRateLe.sum Finset.univ (U := fun _ : Fin R => (0 : ℝ)) fun r _ =>
    (growthRateLe_asked_cover_sub hw hd r (L r) (hcov r) (hL r) (hW r) (hB r)).max_zero le_rfl
  have h2 := (growthRateLe_handed_coverBlock hw hd hV).add h1
  exact h2.mono (by rw [Finset.sum_const_zero, add_zero])

end Time

/-! ## The latency of a played sample, from the age of the capture reference -/

section Latency

variable [DecidableEq H] {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {r : Fin R} {B n : ℕ → ℕ}

open Classical in
/-- **The age of the capture reference at the samples with a computed position** (`postedAge`):
`refAge` where the host computes a position for the sample, zero elsewhere. -/
def postedAge (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (k : ℕ) : ℝ :=
  if runPosted m w la c u adaptTime r B n k then refAge m w la c u adaptTime r n k else 0

/-- **The bound of the latency of a played sample by the age of the capture reference**
(`latencyByAge`): the largest latency aimed at, plus the error of the playback at the potential
that the age allows. -/
def latencyByAge (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime Δ ρ σ : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (k : ℕ) : ℝ :=
  (paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate
    + (Real.exp m.clockTolerance
        * (ρ + (m.rate * Real.exp m.clockTolerance * postedAge m w la c u adaptTime r B n k
            + potentialCap m la c u adaptTime Δ
              ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)) + 1) - 1) / m.rate

/-- **What a speaker plays is at most `latencyByAge` old** (`run_latency_le_latencyByAge`). -/
theorem run_latency_le_latencyByAge (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate)
    {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (htl : 0 ≤ m.targetLatency) (σ : ℝ) {X : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k)
      = (w.speaker r).out k - runAim m w la c u adaptTime r n σ k) {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    (w.speaker r).out k - w.captured x ≤ latencyByAge m w la c u adaptTime Δ ρ σ r B n k := by
  have h1 := (abs_le.1 (run_latency_le hw hd la c adaptTime hreq hu hh hΔ hX (ρ := ρ) (Δ := Δ)
    hx)).2
  have hpost : runPosted m w la c u adaptTime r B n k :=
    ⟨x, run_post_of_plays m w la c adaptTime hreq hu hx⟩
  have h2 := run_potential_le_refAge hw hd hreq hu hh hΔ hρ0 hX
    (fun k => abs_runAim_le m w la c u adaptTime htl r n σ k) hpost
  have h3 := (abs_le.1 (abs_runAim_le m w la c u adaptTime htl r n σ (k + 1))).2
  have e : postedAge m w la c u adaptTime r B n k = refAge m w la c u adaptTime r n k := by
    unfold postedAge
    split_ifs
    rfl
  have h4 : (Real.exp m.clockTolerance
        * (ρ + runPotential m w la c u adaptTime r B n Δ ρ X k + 1) - 1) / m.rate
      ≤ (Real.exp m.clockTolerance
        * (ρ + (m.rate * Real.exp m.clockTolerance * refAge m w la c u adaptTime r n k
            + potentialCap m la c u adaptTime Δ
              ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)) + 1) - 1)
        / m.rate := by
    refine div_le_div_of_nonneg_right ?_ m.rate_pos.le
    have h6 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos m.clockTolerance).le
    linarith
  have h5 : 0 < 1 / m.rate := one_div_pos.2 m.rate_pos
  unfold latencyByAge
  rw [e]
  linarith

/-- **The bound of the latency grows slower than linearly** (`growthRateLe_latencyByAge`), if the
age of the capture reference at the samples with a computed position does. -/
theorem growthRateLe_latencyByAge
    (hA : GrowthRateLe (postedAge m w la c u adaptTime r B n) 0) (Δ ρ σ : ℝ) :
    GrowthRateLe (latencyByAge m w la c u adaptTime Δ ρ σ r B n) 0 := by
  have hr := m.rate_pos.ne'
  have hcoef : 0 ≤ Real.exp m.clockTolerance * Real.exp m.clockTolerance :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine (((GrowthRateLe.const ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate
    + (Real.exp m.clockTolerance * (ρ + potentialCap m la c u adaptTime Δ
      ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate) + 1) - 1) / m.rate)).add
    (hA.const_mul hcoef)).mono (by rw [mul_zero, add_zero])).mono_fun fun k => le_of_eq ?_
  unfold latencyByAge
  field_simp
  ring

end Latency

end Unisono.Solutions.Adaptive
