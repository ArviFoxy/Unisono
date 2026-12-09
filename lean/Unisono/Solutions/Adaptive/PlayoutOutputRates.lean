/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingWorld
public import Unisono.Spec.Models.StreamingBuild
public import Unisono.Solutions.Optimal.LqrPlayout
public import Unisono.Solutions.Optimal.CostDecompV2

/-!
# Algorithm-independent playout output rates: missed samples, discontinuities, and tight roughness

Connects the tight unclamped LQR playout analysis (`Unisono.Solutions.Optimal.LqrPlayout`) and
output-cost decompositions (`Unisono.Solutions.Optimal.CostDecompV2`) directly to any monotone
causal playback on a regular world of the streaming model (`StreamingWorld`, `StreamingBuild`),
without any reference-age tail in `missedAt` and without any `2 u` saturation blowup in
`roughnessCost`:

* **Section 1 — Resume-Potential Missed-Sample & Discontinuity Bounds:**
  - `regular_resume_potential_le`, `regular_resume_potential_floor_le`, and
    `regular_resume_potential_natFloor_le`: exact clock-tolerance potential bounds relating position
    advance `y - x` to elapsed output samples `k - j` and latency change `lat j - lat k`.
  - `sum_missedAt_Ico_le_of_muted_latency` and `sum_missedAt_range_le_of_muted_latency`: sharp
    per-mute-run potential bounds with zero `activeCount` rate penalty whenever latency drops across
    mute gaps are bounded by `ΔL`.
  - `sum_missedAt_le_of_muted` and `sum_missedAt_Ico_le_of_muted`: global telescoping bounds using
    only initial latency `L_init` (no intermediate latency cap required).
  - `sum_discontinuityAt_le_of_muted`: bounds discontinuities on any window `[a, b)` by
    `mutedCount + 1`.
* **Section 2 — Tight Unclamped LQR Playout Roughness & Combined Output Bounds:**
  - `abs_speed_sub_le_of_continuous`, `roughnessCost_le_of_pace_change`, and
    `roughnessCost_le_of_withinStep_any`: per-sample roughness bounds for consecutive smooth steps
    (paying `tightRoughBound²` plus `O(driftBound²)` clock drift) and fallback steps outside the
    unclamped box.
  - `lqrSegment_roughness_le` and `lqrSegment_roughness_of_box_le`: bridges
    `LqrPlayout.lqrRun_unclamped_invariant_and_tightRoughBound` and `lqrRun_unclamped_of_box` into
    segment roughness bounds by both sample count and true-time duration.
  - `outputAccrued_le_of_muted_and_unclamped`, `outputAccrued_le_of_muted_and_unclamped_global`,
    and `alignedOutputAccrued_le_of_muted_and_unclamped`: combined bounds on `outputAccrued` and
    `alignedOutputAccrued` in terms of `mutedCount`, `badCount`, `goodCount`, and boundary latency.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory Filter Topology
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## Device period and capture-time bounds on regular worlds -/

section DeviceBounds

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

private theorem reading_injective (hd : d.Regular f) (h : H) :
    Function.Injective (d.reading f h) := by
  have hst : StrictMono (d.reading f h) := fun x y hxy => by
    have := clockAdvance_strictMono (hd.clock_continuous h) hxy
    rw [Draw.reading_eq, Draw.reading_eq]; linarith
  exact hst.injective

/-- On a regular draw, `Devices` forces `w.source.capture n = d.captureAt f n`. -/
theorem devices_capture_eq_captureAt (hw : Devices m f d w) (hd : d.Regular f) (n : ℕ) :
    w.source.capture n = d.captureAt f n := by
  have hcap0 : w.source.capture 0 = d.captureAt f 0 := by
    apply reading_injective hd m.sender
    have h1 := hw.capture_start
    rw [hw.sender_eq, hw.clock] at h1
    have h2 : d.reading f m.sender (d.captureAt f 0) = f.captureStart := by
      unfold Draw.captureAt
      rw [Nat.cast_zero, zero_div, hd.deviceTime_zero, hd.reading_timeOf]
    exact h1.trans h2.symm
  apply (clockAdvance_strictMono (hd.device_continuous none)).injective
  have h1 := hw.capture n
  have h2 : d.deviceReading f none (d.captureAt f n) - d.deviceReading f none (d.captureAt f 0)
      = (n : ℝ) / m.rate := by
    unfold Draw.captureAt
    rw [Nat.cast_zero, zero_div, hd.deviceTime_zero, hd.reading_deviceTime]; ring
  rw [hcap0] at h1; rw [Draw.deviceReading_eq, Draw.deviceReading_eq] at h1 h2; linarith

/-- On a regular draw, `Devices` forces `(w.speaker r).out k = d.outAt f r k`. -/
theorem devices_out_eq_outAt (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (k : ℕ) :
    (w.speaker r).out k = d.outAt f r k := by
  have hout0 : (w.speaker r).out 0 = d.outAt f r 0 := by
    apply reading_injective hd (m.host r)
    have h1 := hw.speaker_start r
    rw [hw.host_eq, hw.clock] at h1
    have h2 : d.reading f (m.host r) (d.outAt f r 0) = f.speakerStart (m.device r) := by
      unfold Draw.outAt
      rw [Nat.cast_zero, zero_div, hd.deviceTime_zero, hd.reading_timeOf]
    exact h1.trans h2.symm
  apply (clockAdvance_strictMono (hd.device_continuous (some (m.device r)))).injective
  have h1 := hw.speaker_out r k
  have h2 : d.deviceReading f (some (m.device r)) (d.outAt f r k)
        - d.deviceReading f (some (m.device r)) (d.outAt f r 0)
      = (k : ℝ) / m.rate := by
    unfold Draw.outAt
    rw [Nat.cast_zero, zero_div, hd.deviceTime_zero, hd.reading_deviceTime]; ring
  rw [hout0] at h1; rw [Draw.deviceReading_eq, Draw.deviceReading_eq] at h1 h2; linarith

/-- Consecutive capture intervals lie in `[exp (-κ) / rate, exp κ / rate]`. -/
theorem devices_capture_succ_bounds (hw : Devices m f d w) (hd : d.Regular f) (n : ℕ) :
    Real.exp (-m.clockTolerance) / m.rate ≤ w.source.capture (n + 1) - w.source.capture n
      ∧ w.source.capture (n + 1) - w.source.capture n ≤ Real.exp m.clockTolerance / m.rate := by
  rw [devices_capture_eq_captureAt hw hd (n + 1), devices_capture_eq_captureAt hw hd n]
  exact hd.captureAt_succ_sub_bounds n

/-- Consecutive output intervals lie in `[exp (-κ) / rate, exp κ / rate]`. -/
theorem devices_out_succ_bounds (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (k : ℕ) :
    Real.exp (-m.clockTolerance) / m.rate ≤ (w.speaker r).out (k + 1) - (w.speaker r).out k
      ∧ (w.speaker r).out (k + 1) - (w.speaker r).out k ≤ Real.exp m.clockTolerance / m.rate := by
  rw [devices_out_eq_outAt hw hd r (k + 1), devices_out_eq_outAt hw hd r k]
  exact hd.outAt_succ_sub_bounds r k

private theorem deviceTime_nat_sub_bounds (hd : d.Regular f) (x : Option (Fin R)) (t₀ : Time)
    {j k : ℕ} (hjk : j ≤ k) :
    ((k - j : ℕ) : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
        ≤ d.deviceTime f x t₀ ((k : ℝ) / m.rate) - d.deviceTime f x t₀ ((j : ℝ) / m.rate)
      ∧ d.deviceTime f x t₀ ((k : ℝ) / m.rate) - d.deviceTime f x t₀ ((j : ℝ) / m.rate)
        ≤ ((k - j : ℕ) : ℝ) * (Real.exp m.clockTolerance / m.rate) := by
  have h := hd.deviceTime_sub_bounds x t₀
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) m.rate_pos.le)
  have hdiff : (k : ℝ) / m.rate - (j : ℝ) / m.rate = ((k - j : ℕ) : ℝ) / m.rate := by
    rw [Nat.cast_sub hjk, sub_div]
  rw [hdiff] at h
  constructor <;> linarith [show Real.exp (-m.clockTolerance) * (((k - j : ℕ) : ℝ) / m.rate)
      = ((k - j : ℕ) : ℝ) * (Real.exp (-m.clockTolerance) / m.rate) by ring,
    show Real.exp m.clockTolerance * (((k - j : ℕ) : ℝ) / m.rate)
      = ((k - j : ℕ) : ℝ) * (Real.exp m.clockTolerance / m.rate) by ring]

private theorem outAt_sub_bounds (hd : d.Regular f) (r : Fin R) {j k : ℕ} (hjk : j ≤ k) :
    ((k - j : ℕ) : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
        ≤ d.outAt f r k - d.outAt f r j
      ∧ d.outAt f r k - d.outAt f r j
        ≤ ((k - j : ℕ) : ℝ) * (Real.exp m.clockTolerance / m.rate) :=
  deviceTime_nat_sub_bounds hd (some (m.device r)) _ hjk

private theorem captureAt_sub_bounds (hd : d.Regular f) {i j : ℕ} (hij : i ≤ j) :
    ((j - i : ℕ) : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
        ≤ d.captureAt f j - d.captureAt f i
      ∧ d.captureAt f j - d.captureAt f i
        ≤ ((j - i : ℕ) : ℝ) * (Real.exp m.clockTolerance / m.rate) :=
  deviceTime_nat_sub_bounds hd none _ hij

/-- Multi-step output time bounds for `j ≤ k` on a regular world. -/
theorem devices_out_sub_bounds (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R)
    {j k : ℕ} (hjk : j ≤ k) :
    ((k - j : ℕ) : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
        ≤ (w.speaker r).out k - (w.speaker r).out j
      ∧ (w.speaker r).out k - (w.speaker r).out j
        ≤ ((k - j : ℕ) : ℝ) * (Real.exp m.clockTolerance / m.rate) := by
  rw [devices_out_eq_outAt hw hd r k, devices_out_eq_outAt hw hd r j]
  exact outAt_sub_bounds hd r hjk

private theorem captured_sub_mem_of_bounds (w : World H R) {a b L U : ℝ} (hab : a ≤ b)
    (hper : ∀ i, ⌊a⌋₊ ≤ i → i ≤ ⌊b⌋₊ →
      L ≤ w.source.capture (i + 1) - w.source.capture i
        ∧ w.source.capture (i + 1) - w.source.capture i ≤ U) :
    (b - a) * L ≤ w.captured b - w.captured a ∧ w.captured b - w.captured a ≤ (b - a) * U := by
  have hsame : ∀ x, x ≤ b → ⌊x⌋₊ = ⌊b⌋₊ →
      (L ≤ w.source.capture (⌊x⌋₊ + 1) - w.source.capture ⌊x⌋₊
        ∧ w.source.capture (⌊x⌋₊ + 1) - w.source.capture ⌊x⌋₊ ≤ U) →
      (b - x) * L ≤ w.captured b - w.captured x
        ∧ w.captured b - w.captured x ≤ (b - x) * U := fun x hxb heq ⟨h1, h2⟩ => by
    have hsub : w.captured b - w.captured x
        = (b - x) * (w.source.capture (⌊x⌋₊ + 1) - w.source.capture ⌊x⌋₊) := by
      unfold World.captured; rw [heq]; ring
    rw [hsub]; have hbx : 0 ≤ b - x := sub_nonneg.mpr hxb; exact ⟨by nlinarith, by nlinarith⟩
  suffices key : ∀ N : ℕ, ∀ x, x ≤ b → ⌊b⌋₊ ≤ ⌊x⌋₊ + N →
      (∀ i, ⌊x⌋₊ ≤ i → i ≤ ⌊b⌋₊ →
        L ≤ w.source.capture (i + 1) - w.source.capture i
          ∧ w.source.capture (i + 1) - w.source.capture i ≤ U) →
      (b - x) * L ≤ w.captured b - w.captured x
        ∧ w.captured b - w.captured x ≤ (b - x) * U from
    key ⌊b⌋₊ a hab (by omega) hper
  intro N
  induction N with
  | zero =>
    intro x hxb hN hper
    have heq : ⌊x⌋₊ = ⌊b⌋₊ := le_antisymm (Nat.floor_mono hxb) (by omega)
    exact hsame x hxb heq (hper ⌊x⌋₊ le_rfl heq.le)
  | succ N ih =>
    intro x hxb hN hper
    rcases (Nat.floor_mono hxb).eq_or_lt with heq | hlt
    · exact hsame x hxb heq (hper ⌊x⌋₊ le_rfl heq.le)
    · have hb0 : 0 ≤ b := by
        by_contra hneg; rw [Nat.floor_of_nonpos (not_le.mp hneg).le] at hlt; omega
      have hxm : x ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one x).le
      have hmb : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ b :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)).trans (Nat.floor_le hb0)
      have hfm : ⌊((⌊x⌋₊ + 1 : ℕ) : ℝ)⌋₊ = ⌊x⌋₊ + 1 := Nat.floor_natCast _
      have hfirst : w.captured ((⌊x⌋₊ + 1 : ℕ) : ℝ) - w.captured x
          = (((⌊x⌋₊ + 1 : ℕ) : ℝ) - x)
            * (w.source.capture (⌊x⌋₊ + 1) - w.source.capture ⌊x⌋₊) := by
        unfold World.captured; rw [Nat.floor_natCast]; push_cast; ring
      obtain ⟨h1, h2⟩ := hper ⌊x⌋₊ le_rfl hlt.le
      obtain ⟨h3, h4⟩ := ih _ hmb (by rw [hfm]; omega)
        (fun i hi1 hi2 => hper i (by rw [hfm] at hi1; omega) hi2)
      have hmx : 0 ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) - x := sub_nonneg.mpr hxm
      constructor <;> nlinarith

/-- Continuous capture-time bounds for positions `x ≤ y` on a regular world. -/
theorem devices_captured_sub_bounds (hw : Devices m f d w) (hd : d.Regular f) {x y : ℝ}
    (hxy : x ≤ y) :
    (y - x) * (Real.exp (-m.clockTolerance) / m.rate) ≤ w.captured y - w.captured x
      ∧ w.captured y - w.captured x ≤ (y - x) * (Real.exp m.clockTolerance / m.rate) :=
  captured_sub_mem_of_bounds w hxy fun i _ _ => devices_capture_succ_bounds hw hd i

private theorem rate_exp_mul_inv (m : Told H R) :
    m.rate * Real.exp m.clockTolerance * (Real.exp (-m.clockTolerance) / m.rate) = 1 := by
  have := m.rate_pos
  rw [Real.exp_neg]
  field_simp

private theorem rate_exp_mul_exp (m : Told H R) :
    m.rate * Real.exp m.clockTolerance * (Real.exp m.clockTolerance / m.rate)
      = Real.exp (2 * m.clockTolerance) := by
  field_simp [m.rate_pos.ne']
  rw [sq, ← Real.exp_add, ← two_mul]

end DeviceBounds

/-! ## Section 1 — Resume-potential missed-sample and discontinuity bounds -/

section ResumePotential

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- **Continuous resume-potential bound (`regular_resume_potential_le`):** on any regular world,
for any speaker `r`, output indices `j ≤ k`, and positions `x ≤ y`, position advance plus scaled
latency at `k` is bounded by `exp (2 κ) (k - j)` plus scaled latency at `j`, with `G = rate ·
exp κ` and zero additive slack. -/
theorem regular_resume_potential_le (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R)
    {j k : ℕ} {x y : ℝ} (hjk : j ≤ k) (hxy : x ≤ y) :
    y - x + m.rate * Real.exp m.clockTolerance * ((w.speaker r).out k - w.captured y)
      ≤ Real.exp (2 * m.clockTolerance) * ((k - j : ℕ) : ℝ)
        + m.rate * Real.exp m.clockTolerance * ((w.speaker r).out j - w.captured x) := by
  have hG : 0 < m.rate * Real.exp m.clockTolerance := mul_pos m.rate_pos (Real.exp_pos _)
  have hout := (devices_out_sub_bounds hw hd r hjk).2
  have hcap := (devices_captured_sub_bounds hw hd hxy).1
  have h1 := mul_le_mul_of_nonneg_left hout hG.le
  have h2 := mul_le_mul_of_nonneg_left hcap hG.le
  rw [mul_left_comm, rate_exp_mul_inv, mul_one] at h2
  rw [mul_left_comm, rate_exp_mul_exp, mul_comm] at h1
  linarith

/-- **Integer-floor resume-potential bound (`regular_resume_potential_natFloor_le`):** pure
regular-draw version relating `⌊y⌋₊ - ⌊x⌋₊` to `d.outAt f r · - d.captureAt f ⌊·⌋₊` with zero
additive slack. -/
theorem regular_resume_potential_natFloor_le (hd : d.Regular f) (r : Fin R)
    {j k : ℕ} {x y : ℝ} (hjk : j ≤ k) (hxy : x ≤ y) :
    ((⌊y⌋₊ : ℝ) - (⌊x⌋₊ : ℝ))
        + m.rate * Real.exp m.clockTolerance * (d.outAt f r k - d.captureAt f ⌊y⌋₊)
      ≤ Real.exp (2 * m.clockTolerance) * ((k - j : ℕ) : ℝ)
        + m.rate * Real.exp m.clockTolerance * (d.outAt f r j - d.captureAt f ⌊x⌋₊) := by
  have hG : 0 < m.rate * Real.exp m.clockTolerance := mul_pos m.rate_pos (Real.exp_pos _)
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hout := (outAt_sub_bounds hd r hjk).2
  have hcap := (captureAt_sub_bounds hd hfl).1
  have h1 := mul_le_mul_of_nonneg_left hout hG.le
  have h2 := mul_le_mul_of_nonneg_left hcap hG.le
  rw [mul_left_comm, rate_exp_mul_inv, mul_one, Nat.cast_sub hfl] at h2
  rw [mul_left_comm, rate_exp_mul_exp, mul_comm] at h1
  linarith

/-- **Real-position floor-latency resume-potential bound (`regular_resume_potential_floor_le`):**
pure regular-draw version for `0 ≤ x ≤ y` using discrete capture latency
`d.outAt f r k - d.captureAt f ⌊y⌋₊`, incurring an exact `+ 1` floor-rounding term. -/
theorem regular_resume_potential_floor_le (hd : d.Regular f) (r : Fin R)
    {j k : ℕ} {x y : ℝ} (hjk : j ≤ k) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    y - x + m.rate * Real.exp m.clockTolerance * (d.outAt f r k - d.captureAt f ⌊y⌋₊)
      ≤ Real.exp (2 * m.clockTolerance) * ((k - j : ℕ) : ℝ)
        + m.rate * Real.exp m.clockTolerance * (d.outAt f r j - d.captureAt f ⌊x⌋₊) + 1 := by
  have hbase := regular_resume_potential_natFloor_le hd r hjk hxy
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfy : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  linarith

private theorem missedAt_eq_of_prev (p : ℕ → Option ℝ) {j k : ℕ} {x y : ℝ} (hjk : j < k)
    (hx : p j = some x) (hy : p k = some y) (hnone : ∀ i, j < i → i < k → p i = none) :
    missedAt p k = (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat + ⌊1 - (y - x)⌋.toNat := by
  classical
  have hj_some : (p j).isSome = true := by simp [hx]
  have hex : ∃ i < k, (p i).isSome := ⟨j, hjk, hj_some⟩
  have hfg : Nat.findGreatest (fun i => (p i).isSome) (k - 1) = j := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hle : Nat.findGreatest (fun i => (p i).isSome) (k - 1) ≤ k - 1 :=
        Nat.findGreatest_le (k - 1)
      have hspec : (p (Nat.findGreatest (fun i => (p i).isSome) (k - 1))).isSome = true :=
        Nat.findGreatest_spec (P := fun i => (p i).isSome = true) (show j ≤ k - 1 by omega) hj_some
      have hn := hnone _ hgt (by omega)
      simp [hn] at hspec
    · exact Nat.le_findGreatest (by omega) hj_some
  unfold missedAt
  simp only [hy, hex, ↓reduceIte, hfg, hx]

/-- On a continuous active step (`x < y < x + 2`), `missedAt p (j + 1) = 0`. -/
theorem missedAt_eq_zero_of_continuous (p : ℕ → Option ℝ) {j : ℕ} {x y : ℝ}
    (hx : p j = some x) (hy : p (j + 1) = some y) (hlo : x < y) (hhi : y < x + 2) :
    missedAt p (j + 1) = 0 := by
  rw [missedAt_eq_of_prev p (Nat.lt_succ_self j) hx hy (fun i h1 h2 => by omega)]
  have h1 : ⌊y - x - 1⌋ ≤ 0 := by
    rw [Int.floor_le_iff]; norm_num; linarith
  have h2 : ⌊1 - (y - x)⌋ ≤ 0 := by
    rw [Int.floor_le_iff]; norm_num; linarith
  have hsub : j + 1 - 1 - j = 0 := by omega
  rw [hsub, Nat.cast_zero, sub_zero, Int.toNat_eq_zero.mpr h1, Int.toNat_eq_zero.mpr h2]

/-- At a monotone resume `j < k` (`p j = some x`, `p k = some y`, `x ≤ y`, muted in `(j, k)`),
`missedAt p k` is at most `max (y - x - (k - j)) 0 + (if x = y then 1 else 0)`. -/
theorem missedAt_resume_le (p : ℕ → Option ℝ) {j k : ℕ} {x y : ℝ} (hjk : j < k)
    (hx : p j = some x) (hy : p k = some y) (hnone : ∀ i, j < i → i < k → p i = none)
    (hxy : x ≤ y) :
    (missedAt p k : ℝ) ≤ max (y - x - ((k - j : ℕ) : ℝ)) 0 + (if x = y then 1 else 0) := by
  rw [missedAt_eq_of_prev p hjk hx hy hnone]
  push_cast
  have hgap : ((k - 1 - j : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) := by
    have : (k - 1 - j) + 1 = k - j := by omega
    exact_mod_cast this
  have h1 : (((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℕ) : ℝ)
      ≤ max (y - x - ((k - j : ℕ) : ℝ)) 0 := by
    refine toNat_cast_le (le_max_right _ _) ?_
    push_cast
    have hfl := Int.floor_le (y - x - 1)
    linarith [le_max_left (y - x - ((k - j : ℕ) : ℝ)) 0]
  have h2 : ((⌊1 - (y - x)⌋.toNat : ℕ) : ℝ) ≤ if x = y then 1 else 0 := by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · rw [ite_eq_right hlt.ne]
      have hle0 : ⌊1 - (y - x)⌋ ≤ 0 := by
        rw [Int.floor_le_iff]
        norm_num
        linarith
      rw [Int.toNat_eq_zero.mpr hle0, Nat.cast_zero]
  linarith

/-- Over any monotone mute gap `(j, k]` (`j < k`, muted strictly between `j` and `k`), the total
missed samples `∑ i ∈ Finset.Ioc j k, missedAt p i` are at most `max (k - j) (y - x)`. -/
theorem sum_missedAt_gap_le (p : ℕ → Option ℝ) {j k : ℕ} {x y : ℝ} (hjk : j < k)
    (hx : p j = some x) (hy : p k = some y) (hnone : ∀ i, j < i → i < k → p i = none)
    (hxy : x ≤ y) :
    ∑ i ∈ Finset.Ioc j k, (missedAt p i : ℝ) ≤ max ((k - j : ℕ) : ℝ) (y - x) := by
  obtain ⟨m', rfl⟩ : ∃ m', k = m' + 1 := ⟨k - 1, by omega⟩
  have hjm : j ≤ m' := by omega
  rw [Finset.sum_Ioc_succ_top hjm]
  have hgap : ∑ i ∈ Finset.Ioc j m', (missedAt p i : ℝ) = ((m' - j : ℕ) : ℝ) := by
    have hcongr : ∀ i ∈ Finset.Ioc j m', (missedAt p i : ℝ) = 1 := fun i hi => by
      have hn := hnone i (Finset.mem_Ioc.1 hi).1 (Nat.lt_succ_of_le (Finset.mem_Ioc.1 hi).2)
      simp [missedAt, hn]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  have hcast : ((m' + 1 - j : ℕ) : ℝ) = ((m' - j : ℕ) : ℝ) + 1 := by
    have : m' + 1 - j = (m' - j) + 1 := by omega
    rw [this]; push_cast; ring
  have hres := missedAt_resume_le p hjk hx hy hnone hxy
  rw [hgap]
  rcases hxy.eq_or_lt with rfl | hlt
  · simp only [↓reduceIte, sub_self, zero_sub] at hres
    have hneg : -((m' + 1 - j : ℕ) : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    rw [max_eq_right hneg] at hres
    rw [sub_self, max_eq_left (Nat.cast_nonneg _)]
    linarith
  · rw [ite_eq_right hlt.ne, add_zero] at hres
    rcases le_total (y - x) ((m' + 1 - j : ℕ) : ℝ) with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle)] at hres
      rw [max_eq_left hle]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hle)] at hres
      rw [max_eq_right hle]
      linarith

/-- The missed samples charged at the first played sample inside `Finset.Ico a b` (zero if no
sample in `[a, b)` plays the source). Vanishes whenever `a = 0` (`windowFirstMiss_zero`). -/
def windowFirstMiss (p : ℕ → Option ℝ) (a b : ℕ) : ℕ :=
  if h : ∃ k ∈ Finset.Ico a b, (p k).isSome then
    missedAt p (((Finset.Ico a b).filter fun k => (p k).isSome).min'
      (let ⟨k, hk, hp⟩ := h; ⟨k, Finset.mem_filter.2 ⟨hk, hp⟩⟩))
  else 0

/-- At the start of a run (`a = 0`), the first played sample has no predecessor, so
`windowFirstMiss p 0 b = 0`. -/
theorem windowFirstMiss_zero (p : ℕ → Option ℝ) (b : ℕ) : windowFirstMiss p 0 b = 0 := by
  unfold windowFirstMiss
  split_ifs with h
  · set S := (Finset.Ico 0 b).filter fun k => (p k).isSome
    have hS : S.Nonempty := let ⟨k, hk, hp⟩ := h; ⟨k, Finset.mem_filter.2 ⟨hk, hp⟩⟩
    set k₀ := S.min' hS
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS
    obtain ⟨hk₀_ico, hk₀_some⟩ := Finset.mem_filter.1 hk₀_mem
    rcases Option.isSome_iff_exists.1 hk₀_some with ⟨y, hy⟩
    have hno : ¬ ∃ j < k₀, (p j).isSome := by
      rintro ⟨j, hjk, hj⟩
      have hj_ico : j ∈ Finset.Ico 0 b := Finset.mem_Ico.2 ⟨Nat.zero_le j,
        lt_trans hjk (Finset.mem_Ico.1 hk₀_ico).2⟩
      have hle : k₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.2 ⟨hj_ico, hj⟩)
      omega
    unfold missedAt
    simp only [hy, hno, ↓reduceIte]
  · rfl

private theorem windowFirstMiss_eq_zero_of_none (p : ℕ → Option ℝ) {a b : ℕ}
    (hnone : ∀ k ∈ Finset.Ico a b, p k = none) : windowFirstMiss p a b = 0 := by
  unfold windowFirstMiss
  have hno : ¬ ∃ k ∈ Finset.Ico a b, (p k).isSome := by
    rintro ⟨k, hk, hs⟩; simp [hnone k hk] at hs
  simp only [hno, ↓reduceDIte]

private theorem windowFirstMiss_succ_eq_zero (p : ℕ → Option ℝ) {a b : ℕ}
    (hnone : ∀ k ∈ Finset.Ico a b, p k = none) (hb : p b = none) :
    windowFirstMiss p a (b + 1) = 0 :=
  windowFirstMiss_eq_zero_of_none p fun k hk => by
    rcases (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk).2).lt_or_eq with hlt | rfl
    · exact hnone k (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk).1, hlt⟩)
    · exact hb

private theorem windowFirstMiss_extend (p : ℕ → Option ℝ) {a b : ℕ}
    (hex : ∃ k ∈ Finset.Ico a b, (p k).isSome) :
    windowFirstMiss p a (b + 1) = windowFirstMiss p a b := by
  have hex' : ∃ k ∈ Finset.Ico a (b + 1), (p k).isSome :=
    let ⟨k, hk, hp⟩ := hex
    ⟨k, Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk).1, Nat.lt_succ_of_lt (Finset.mem_Ico.1 hk).2⟩, hp⟩
  unfold windowFirstMiss
  simp only [hex', hex, ↓reduceDIte]
  congr 1
  set S := (Finset.Ico a b).filter fun k => (p k).isSome
  set S' := (Finset.Ico a (b + 1)).filter fun k => (p k).isSome
  have hS : S.Nonempty := let ⟨k, hk, hp⟩ := hex; ⟨k, Finset.mem_filter.2 ⟨hk, hp⟩⟩
  have hsub : S ⊆ S' := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 h1).1,
      Nat.lt_succ_of_lt (Finset.mem_Ico.1 h1).2⟩, h2⟩
  apply le_antisymm
  · exact Finset.min'_le S' _ (hsub (Finset.min'_mem S hS))
  · refine Finset.le_min' S' _ _ fun k hk => ?_
    obtain ⟨hk_ico, hk_some⟩ := Finset.mem_filter.1 hk
    rcases (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk_ico).2).lt_or_eq with hlt | rfl
    · exact Finset.min'_le S k (Finset.mem_filter.2 ⟨Finset.mem_Ico.2
        ⟨(Finset.mem_Ico.1 hk_ico).1, hlt⟩, hk_some⟩)
    · exact (Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.min'_mem S hS)).1).2.le

private theorem windowFirstMiss_first (p : ℕ → Option ℝ) {a b : ℕ} (hab : a ≤ b)
    (hnone : ∀ k ∈ Finset.Ico a b, p k = none) (hb : (p b).isSome) :
    windowFirstMiss p a (b + 1) = missedAt p b := by
  have hex : ∃ k ∈ Finset.Ico a (b + 1), (p k).isSome :=
    ⟨b, Finset.mem_Ico.2 ⟨hab, Nat.lt_succ_self b⟩, hb⟩
  unfold windowFirstMiss
  simp only [hex, ↓reduceDIte]
  congr 1
  apply le_antisymm
  · exact Finset.min'_le _ b (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hab, Nat.lt_succ_self b⟩, hb⟩)
  · refine Finset.le_min' _ _ _ fun k hk => ?_
    obtain ⟨hk_ico, hk_some⟩ := Finset.mem_filter.1 hk
    rcases (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk_ico).2).lt_or_eq with hlt | rfl
    · have := hnone k (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk_ico).1, hlt⟩)
      simp [this] at hk_some
    · exact le_rfl

private theorem card_filter_Ico_succ (a b : ℕ) (hab : a ≤ b) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico a (b + 1)).filter P).card
      = ((Finset.Ico a b).filter P).card + if P b then 1 else 0 := by
  simp only [Finset.card_filter, Finset.sum_Ico_succ_top hab]

private theorem card_resumes_le_card_muted (p : ℕ → Option ℝ) (a b : ℕ) :
    ((Finset.Ico a b).filter fun k => a < k ∧ (p k).isSome ∧ p (k - 1) = none).card
      ≤ ((Finset.Ico a b).filter fun k => p k = none).card := by
  refine Finset.card_le_card_of_injOn (fun k => k - 1) (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ h => ?_)
  · obtain ⟨hkIco, hka, _, hprev⟩ := Finset.mem_filter.1 hk
    have hb := (Finset.mem_Ico.1 hkIco).2
    dsimp only
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hprev⟩
  · have h1 := (Finset.mem_filter.1 hk₁).2.1
    have h2 := (Finset.mem_filter.1 hk₂).2.1
    dsimp only at h
    omega

/-- Last played index strictly before `a + n` inside `[a, a + n)`, or `none`. -/
private def lastPlayedIn (p : ℕ → Option ℝ) (a : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => if (p (a + n)).isSome then some (a + n) else lastPlayedIn p a n

private theorem lastPlayedIn_none_spec (p : ℕ → Option ℝ) (a n : ℕ)
    (h : lastPlayedIn p a n = none) : ∀ k ∈ Finset.Ico a (a + n), p k = none := by
  induction n with
  | zero => intro k hk; simp at hk
  | succ n ih =>
    simp only [lastPlayedIn] at h
    by_cases hs : (p (a + n)).isSome
    · simp only [hs, ↓reduceIte, reduceCtorEq] at h
    · simp only [hs] at h
      intro k hk
      have h1 := (Finset.mem_Ico.1 hk).1
      have h2 := (Finset.mem_Ico.1 hk).2
      rcases (Nat.lt_succ_iff.1 (by omega : k < (a + n) + 1)).lt_or_eq with hlt | rfl
      · exact ih h k (Finset.mem_Ico.2 ⟨h1, hlt⟩)
      · exact Option.not_isSome_iff_eq_none.1 hs

private theorem lastPlayedIn_some_spec (p : ℕ → Option ℝ) (a n j : ℕ)
    (h : lastPlayedIn p a n = some j) :
    a ≤ j ∧ j < a + n ∧ (p j).isSome ∧ ∀ i, j < i → i < a + n → p i = none := by
  induction n with
  | zero => simp [lastPlayedIn] at h
  | succ n ih =>
    simp only [lastPlayedIn] at h
    split_ifs at h with hs
    · cases h
      exact ⟨Nat.le_add_right a n, by omega, hs, fun i h1 h2 => by omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨h1, by omega, h3, fun i hi1 hi2 => ?_⟩
      rcases (Nat.lt_succ_iff.1 (by omega : i < (a + n) + 1)).lt_or_eq with hlt | rfl
      · exact h4 i hi1 hlt
      · exact Option.not_isSome_iff_eq_none.1 hs

/-- **Sharp per-mute-run missed-sample bound on `[a, b)` with zero `activeCount` penalty.**
Whenever `plays r` is monotone, continuous on consecutive active steps, and every mute gap
`(j, k]` inside `[a, b)` has latency drop `lat j - lat k ≤ ΔL`, total missed samples on `[a, b)`
are bounded by `exp (2 κ) * mutedCount + (exp (2 κ) + G * ΔL) * resumeCount + windowFirstMiss`
(with `resumeCount ≤ mutedCount` and no reference-age tail). -/
theorem sum_missedAt_Ico_le_of_muted_latency (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (a b : ℕ) {ΔL : ℝ} (hΔL : 0 ≤ ΔL)
    (hmono : ∀ j k x y, a ≤ j → j < k → k < b →
      plays r j = some x → plays r k = some y → x ≤ y)
    (hcont : ∀ k, a ≤ k → k + 1 < b → ∀ x y,
      plays r k = some x → plays r (k + 1) = some y → x < y ∧ y < x + 2)
    (hdrop : ∀ j k x y, a ≤ j → j + 1 < k → k < b →
      plays r j = some x → plays r k = some y →
      (∀ i, j < i → i < k → plays r i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ ΔL) :
    ∑ k ∈ Finset.Ico a b, (missedAt (plays r) k : ℝ)
      ≤ Real.exp (2 * m.clockTolerance)
            * (((Finset.Ico a b).filter fun k => plays r k = none).card : ℝ)
        + (Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * ΔL)
            * (((Finset.Ico a b).filter fun k =>
                a < k ∧ (plays r k).isSome ∧ plays r (k - 1) = none).card : ℝ)
        + (windowFirstMiss (plays r) a b : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · have hemp : Finset.Ico a b = ∅ := Finset.Ico_eq_empty_of_le hba
    simp [hemp, windowFirstMiss]
  obtain ⟨N, rfl⟩ : ∃ N, b = a + N := ⟨b - a, by omega⟩
  set E2 := Real.exp (2 * m.clockTolerance)
  set G := m.rate * Real.exp m.clockTolerance
  have hE2_ge1 : 1 ≤ E2 := Real.one_le_exp (by linarith [m.clockTolerance_nonneg])
  have hG0 : 0 ≤ G := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  let trail : ℕ → ℕ := fun n =>
    match lastPlayedIn (plays r) a n with
    | none => 0
    | some j => a + n - (j + 1)
  have hinv : ∀ n ≤ N,
      ∑ k ∈ Finset.Ico a (a + n), (missedAt (plays r) k : ℝ)
        ≤ E2 * (((Finset.Ico a (a + n)).filter fun k => plays r k = none).card : ℝ)
          + (E2 + G * ΔL)
              * (((Finset.Ico a (a + n)).filter fun k =>
                  a < k ∧ (plays r k).isSome ∧ plays r (k - 1) = none).card : ℝ)
          + (windowFirstMiss (plays r) a (a + n) : ℝ)
          - (E2 - 1) * (trail n : ℝ) := by
    intro n hn
    induction n with
    | zero => simp [trail, lastPlayedIn, windowFirstMiss]
    | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      have hkn : a + n < a + N := by omega
      rw [show a + (n + 1) = (a + n) + 1 by omega,
        Finset.sum_Ico_succ_top (Nat.le_add_right a n),
        card_filter_Ico_succ a (a + n) (Nat.le_add_right a n),
        card_filter_Ico_succ a (a + n) (Nat.le_add_right a n)]
      push_cast
      rcases hpn : plays r (a + n) with _ | y
      · have hmiss : (missedAt (plays r) (a + n) : ℝ) = 1 := by simp [missedAt, hpn]
        rw [hmiss]
        simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_and, and_false,
          add_zero]
        have hlast_eq : lastPlayedIn (plays r) a (n + 1) = lastPlayedIn (plays r) a n := by
          simp [lastPlayedIn, hpn]
        cases hlp : lastPlayedIn (plays r) a n with
        | none =>
          have hno := lastPlayedIn_none_spec (plays r) a n hlp
          have htr1 : trail n = 0 := by simp [trail, hlp]
          have htr2 : trail (n + 1) = 0 := by simp [trail, hlast_eq, hlp]
          rw [windowFirstMiss_eq_zero_of_none (plays r) hno, htr1] at ih'
          rw [windowFirstMiss_succ_eq_zero (plays r) hno hpn, htr2]
          push_cast at ih' ⊢; linarith
        | some j =>
          obtain ⟨haj, hjn, hjs, -⟩ := lastPlayedIn_some_spec (plays r) a n j hlp
          have htr_succ : (trail (n + 1) : ℝ) = (trail n : ℝ) + 1 := by
            have : a + (n + 1) - (j + 1) = (a + n - (j + 1)) + 1 := by omega
            simp only [trail, hlast_eq, hlp, this]; push_cast; ring
          rw [windowFirstMiss_extend (plays r) ⟨j, Finset.mem_Ico.2 ⟨haj, hjn⟩, hjs⟩, htr_succ]
          linarith
      · simp only [reduceCtorEq, ↓reduceIte, Option.isSome_some, true_and, add_zero]
        have hlast_succ : lastPlayedIn (plays r) a (n + 1) = some (a + n) := by
          simp [lastPlayedIn, hpn]
        have htr2 : trail (n + 1) = 0 := by simp only [trail, hlast_succ]; omega
        rw [htr2, Nat.cast_zero, mul_zero, sub_zero]
        cases hlp : lastPlayedIn (plays r) a n with
        | none =>
          have hno := lastPlayedIn_none_spec (plays r) a n hlp
          have htr1 : trail n = 0 := by simp [trail, hlp]
          rw [windowFirstMiss_eq_zero_of_none (plays r) hno, htr1] at ih'
          rw [windowFirstMiss_first (plays r) (Nat.le_add_right a n) hno (by simp [hpn])]
          have hrc_nn : 0 ≤ (E2 + G * ΔL) * (if a < a + n ∧ plays r (a + n - 1) = none
              then (1 : ℝ) else 0) := by split_ifs <;> positivity
          push_cast at ih' ⊢; linarith
        | some j =>
          obtain ⟨haj, hjn, hjs, hgap_none⟩ := lastPlayedIn_some_spec (plays r) a n j hlp
          rcases Option.isSome_iff_exists.1 hjs with ⟨x, hx⟩
          rw [windowFirstMiss_extend (plays r) ⟨j, Finset.mem_Ico.2 ⟨haj, hjn⟩, hjs⟩]
          rcases (Nat.succ_le_of_lt hjn).eq_or_lt with hconsec | hgap_lt
          · have hconsec' : j + 1 = a + n := hconsec
            have hpn' : plays r (j + 1) = some y := by rwa [hconsec']
            have hmiss0 : missedAt (plays r) (a + n) = 0 := by
              have hxy := hcont j haj (by omega) x y hx hpn'
              rw [← hconsec']; exact missedAt_eq_zero_of_continuous (plays r) hx hpn' hxy.1 hxy.2
            have hnot_res : ¬ (a < a + n ∧ plays r (a + n - 1) = none) := by
              intro h; rw [show a + n - 1 = j by omega, hx] at h; simp at h
            have htr1 : trail n = 0 := by simp [trail, hlp]; omega
            rw [hmiss0, ite_eq_right hnot_res]; rw [htr1] at ih'; push_cast at ih' ⊢; linarith
          · have hres_cond : a < a + n ∧ plays r (a + n - 1) = none :=
              ⟨by omega, hgap_none (a + n - 1) (by omega) (by omega)⟩
            rw [ite_eq_left hres_cond]
            have hxy : x ≤ y := hmono j (a + n) x y haj hjn hkn hx hpn
            have hpot := regular_resume_potential_le hw hd r hjn.le hxy
            have hlat := hdrop j (a + n) x y haj hgap_lt hkn hx hpn hgap_none
            have hmiss_gap := sum_missedAt_gap_le (plays r) hjn hx hpn hgap_none hxy
            have hgap_sum : ∑ i ∈ Finset.Ioc j (a + n), (missedAt (plays r) i : ℝ)
                = ((a + n - (j + 1) : ℕ) : ℝ) + (missedAt (plays r) (a + n) : ℝ) := by
              have hsplit : a + n = (a + n - 1) + 1 := by omega
              conv_lhs => rw [hsplit, Finset.sum_Ioc_succ_top (by omega : j ≤ a + n - 1)]
              rw [← hsplit]
              have hcongr : ∀ i ∈ Finset.Ioc j (a + n - 1), (missedAt (plays r) i : ℝ) = 1 :=
                fun i hi => by
                  have hn := hgap_none i (Finset.mem_Ioc.1 hi).1
                    (by have := (Finset.mem_Ioc.1 hi).2; omega)
                  simp [missedAt, hn]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
                mul_one, show a + n - 1 - j = a + n - (j + 1) by omega]
            have htr1 : trail n = a + n - (j + 1) := by simp [trail, hlp]
            have hkj : ((a + n - j : ℕ) : ℝ) = ((a + n - (j + 1) : ℕ) : ℝ) + 1 := by
              rw [show a + n - j = (a + n - (j + 1)) + 1 by omega]; push_cast; ring
            have hE2_split : E2 * ((a + n - j : ℕ) : ℝ)
                = E2 * ((a + n - (j + 1) : ℕ) : ℝ) + E2 := by rw [hkj]; ring
            have hyx_le : y - x ≤ E2 * ((a + n - j : ℕ) : ℝ) + G * ΔL := by
              have hmul := mul_le_mul_of_nonneg_left hlat hG0
              change y - x + G * ((w.speaker r).out (a + n) - w.captured y)
                ≤ E2 * ((a + n - j : ℕ) : ℝ) + G * ((w.speaker r).out j - w.captured x) at hpot
              linarith
            have hmax_le : max ((a + n - j : ℕ) : ℝ) (y - x)
                ≤ E2 * ((a + n - j : ℕ) : ℝ) + G * ΔL :=
              max_le (by have := mul_nonneg hG0 hΔL; have : 0 ≤ ((a + n - j : ℕ) : ℝ) :=
                Nat.cast_nonneg _; nlinarith) hyx_le
            rw [htr1] at ih'; linarith
  have hfinal := hinv N le_rfl
  have htr_nn : 0 ≤ (E2 - 1) * (trail N : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hE2_ge1) (Nat.cast_nonneg _)
  linarith

/-- **Sharp per-mute-run missed-sample bound on `Finset.range N`** (zero `windowFirstMiss`
boundary term and zero `activeCount` penalty). -/
theorem sum_missedAt_range_le_of_muted_latency (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (N : ℕ) {ΔL : ℝ} (hΔL : 0 ≤ ΔL)
    (hmono : ∀ j k x y, j < k → k < N → plays r j = some x → plays r k = some y → x ≤ y)
    (hcont : ∀ k, k + 1 < N → ∀ x y,
      plays r k = some x → plays r (k + 1) = some y → x < y ∧ y < x + 2)
    (hdrop : ∀ j k x y, j + 1 < k → k < N →
      plays r j = some x → plays r k = some y →
      (∀ i, j < i → i < k → plays r i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ ΔL) :
    ∑ k ∈ Finset.range N, (missedAt (plays r) k : ℝ)
      ≤ (2 * Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * ΔL)
          * (((Finset.range N).filter fun k => plays r k = none).card : ℝ) := by
  have hbase := sum_missedAt_Ico_le_of_muted_latency hw hd plays r 0 N hΔL
    (fun j k x y _ hjk hk hx hy => hmono j k x y hjk hk hx hy)
    (fun k _ hk x y hx hy => hcont k hk x y hx hy)
    (fun j k x y _ hjk hk hx hy hn => hdrop j k x y hjk hk hx hy hn)
  have hrc_le : (((Finset.Ico 0 N).filter fun k =>
        0 < k ∧ (plays r k).isSome ∧ plays r (k - 1) = none).card : ℝ)
      ≤ (((Finset.Ico 0 N).filter fun k => plays r k = none).card : ℝ) := by
    exact_mod_cast card_resumes_le_card_muted (plays r) 0 N
  rw [Nat.Ico_zero_eq_range] at hbase hrc_le
  rw [windowFirstMiss_zero, Nat.cast_zero, add_zero] at hbase
  have hcoef : 0 ≤ Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * ΔL := by
    have := m.rate_pos.le
    have := (Real.exp_pos (2 * m.clockTolerance)).le
    have := (Real.exp_pos m.clockTolerance).le
    positivity
  have hmul := mul_le_mul_of_nonneg_left hrc_le hcoef
  linarith

/-- **Global telescoping missed-sample bound on `[a, b)` with no intermediate latency cap:**
uses only monotonicity, causality (`w.captured x ≤ out k`), `WithinStep u` on consecutive active
steps, and an initial latency bound `L_init` at the first played sample in `[a, b)`. -/
theorem sum_missedAt_Ico_le_of_muted (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (a b : ℕ) {u L_init : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hL0 : 0 ≤ L_init)
    (hmono : ∀ j k x y, a ≤ j → j < k → k < b →
      plays r j = some x → plays r k = some y → x ≤ y)
    (hstep : ∀ k, a ≤ k → k + 1 < b → ∀ x y,
      plays r k = some x → plays r (k + 1) = some y → |y - x - 1| ≤ u)
    (hcausal : ∀ k, a ≤ k → k < b → ∀ x, plays r k = some x → w.captured x ≤ (w.speaker r).out k)
    (hinit : ∀ k x, a ≤ k → k < b → plays r k = some x →
      (∀ i ∈ Finset.Ico a k, plays r i = none) → (w.speaker r).out k - w.captured x ≤ L_init) :
    ∑ k ∈ Finset.Ico a b, (missedAt (plays r) k : ℝ)
      ≤ (Real.exp (2 * m.clockTolerance) + 1)
            * ((((Finset.Ico a b).filter fun k => plays r k = none).card : ℝ)
              + (((Finset.Ico a b).filter fun k =>
                  a < k ∧ (plays r k).isSome ∧ plays r (k - 1) = none).card : ℝ))
        + (Real.exp (2 * m.clockTolerance) - 1 + u)
            * (((Finset.Ico a b).filter fun k => (plays r k).isSome).card : ℝ)
        + m.rate * Real.exp m.clockTolerance * L_init
        + (windowFirstMiss (plays r) a b : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · have hemp : Finset.Ico a b = ∅ := Finset.Ico_eq_empty_of_le hba
    have hGL : 0 ≤ m.rate * Real.exp m.clockTolerance * L_init :=
      mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hL0
    simp only [windowFirstMiss, hemp, Finset.sum_empty, Finset.filter_empty, Finset.card_empty,
      Finset.notMem_empty, false_and, exists_false, ↓reduceDIte, Nat.cast_zero, add_zero,
      mul_zero, zero_add]
    exact hGL
  obtain ⟨N, rfl⟩ : ∃ N, b = a + N := ⟨b - a, by omega⟩
  set E2 := Real.exp (2 * m.clockTolerance)
  set G := m.rate * Real.exp m.clockTolerance
  have hE2_ge1 : 1 ≤ E2 := Real.one_le_exp (by linarith [m.clockTolerance_nonneg])
  have hG0 : 0 ≤ G := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  let pot : ℕ → ℝ := fun n =>
    match lastPlayedIn (plays r) a n with
    | none => 0
    | some j =>
      match plays r j with
      | none => 0
      | some x => G * ((w.speaker r).out j - w.captured x) + E2 * ((a + n - (j + 1) : ℕ) : ℝ)
  have hpot_nn : ∀ n ≤ N, 0 ≤ pot n := fun n hn => by
    dsimp only [pot]
    cases hlp : lastPlayedIn (plays r) a n with
    | none => exact le_rfl
    | some j =>
      obtain ⟨haj, hjn, -, -⟩ := lastPlayedIn_some_spec (plays r) a n j hlp
      dsimp only
      cases hxj : plays r j with
      | none => exact le_rfl
      | some x =>
        dsimp only
        have hc := hcausal j haj (by omega) x hxj
        exact add_nonneg (mul_nonneg hG0 (sub_nonneg.mpr hc))
          (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
  have hinv : ∀ n ≤ N,
      ∑ k ∈ Finset.Ico a (a + n), (missedAt (plays r) k : ℝ) + pot n
        ≤ (E2 + 1)
              * ((((Finset.Ico a (a + n)).filter fun k => plays r k = none).card : ℝ)
                + (((Finset.Ico a (a + n)).filter fun k =>
                    a < k ∧ (plays r k).isSome ∧ plays r (k - 1) = none).card : ℝ))
          + (E2 - 1 + u)
              * (((Finset.Ico a (a + n)).filter fun k => (plays r k).isSome).card : ℝ)
          + (if (lastPlayedIn (plays r) a n).isSome then G * L_init else 0)
          + (windowFirstMiss (plays r) a (a + n) : ℝ) := by
    intro n hn
    induction n with
    | zero => simp [pot, lastPlayedIn, windowFirstMiss]
    | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      have hkn : a + n < a + N := by omega
      rw [show a + (n + 1) = (a + n) + 1 by omega,
        Finset.sum_Ico_succ_top (Nat.le_add_right a n),
        card_filter_Ico_succ a (a + n) (Nat.le_add_right a n),
        card_filter_Ico_succ a (a + n) (Nat.le_add_right a n),
        card_filter_Ico_succ a (a + n) (Nat.le_add_right a n)]
      push_cast
      rcases hpn : plays r (a + n) with _ | y
      · have hmiss : (missedAt (plays r) (a + n) : ℝ) = 1 := by simp [missedAt, hpn]
        rw [hmiss]
        simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_and, and_false,
          add_zero]
        have hlast_eq : lastPlayedIn (plays r) a (n + 1) = lastPlayedIn (plays r) a n := by
          simp [lastPlayedIn, hpn]
        rw [hlast_eq]
        cases hlp : lastPlayedIn (plays r) a n with
        | none =>
          have hno := lastPlayedIn_none_spec (plays r) a n hlp
          have hpot1 : pot n = 0 := by simp [pot, hlp]
          have hpot2 : pot (n + 1) = 0 := by simp [pot, hlast_eq, hlp]
          rw [windowFirstMiss_eq_zero_of_none (plays r) hno, hpot1, hlp] at ih'
          rw [windowFirstMiss_succ_eq_zero (plays r) hno hpn, hpot2]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
            add_zero] at ih' ⊢
          linarith
        | some j =>
          obtain ⟨haj, hjn, hjs, -⟩ := lastPlayedIn_some_spec (plays r) a n j hlp
          rcases Option.isSome_iff_exists.1 hjs with ⟨x, hx⟩
          have hpot_diff : pot (n + 1) = pot n + E2 := by
            have hsub : a + (n + 1) - (j + 1) = (a + n - (j + 1)) + 1 := by omega
            simp only [pot, hlast_eq, hlp, hx, hsub]; push_cast; ring
          rw [windowFirstMiss_extend (plays r) ⟨j, Finset.mem_Ico.2 ⟨haj, hjn⟩, hjs⟩, hpot_diff]
          rw [hlp] at ih'; linarith
      · simp only [reduceCtorEq, ↓reduceIte, Option.isSome_some, true_and, add_zero]
        have hlast_succ : lastPlayedIn (plays r) a (n + 1) = some (a + n) := by
          simp [lastPlayedIn, hpn]
        have hpot2 : pot (n + 1) = G * ((w.speaker r).out (a + n) - w.captured y) := by
          simp only [pot, hlast_succ, hpn, show a + (n + 1) - (a + n + 1) = 0 by omega,
            Nat.cast_zero, mul_zero, add_zero]
        rw [hlast_succ, hpot2]; simp only [Option.isSome_some, ↓reduceIte]
        cases hlp : lastPlayedIn (plays r) a n with
        | none =>
          have hno := lastPlayedIn_none_spec (plays r) a n hlp
          have hpot1 : pot n = 0 := by simp [pot, hlp]
          have hmul0 : G * ((w.speaker r).out (a + n) - w.captured y) ≤ G * L_init :=
            mul_le_mul_of_nonneg_left (hinit (a + n) y (Nat.le_add_right a n) hkn hpn hno) hG0
          rw [windowFirstMiss_eq_zero_of_none (plays r) hno, hpot1, hlp] at ih'
          rw [windowFirstMiss_first (plays r) (Nat.le_add_right a n) hno (by simp [hpn])]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
            add_zero] at ih'
          have hres_nn : 0 ≤ (E2 + 1) * (if a < a + n ∧ plays r (a + n - 1) = none
              then (1 : ℝ) else 0) := by split_ifs <;> positivity
          have hact_nn : 0 ≤ E2 - 1 + u := by linarith
          linarith
        | some j =>
          obtain ⟨haj, hjn, hjs, hgap_none⟩ := lastPlayedIn_some_spec (plays r) a n j hlp
          rcases Option.isSome_iff_exists.1 hjs with ⟨x, hx⟩
          rw [windowFirstMiss_extend (plays r) ⟨j, Finset.mem_Ico.2 ⟨haj, hjn⟩, hjs⟩]
          rw [hlp] at ih'; simp only [Option.isSome_some, ↓reduceIte] at ih'
          have hxy : x ≤ y := hmono j (a + n) x y haj hjn hkn hx hpn
          have hpot_ineq := regular_resume_potential_le hw hd r hjn.le hxy
          change y - x + G * ((w.speaker r).out (a + n) - w.captured y)
            ≤ E2 * ((a + n - j : ℕ) : ℝ) + G * ((w.speaker r).out j - w.captured x) at hpot_ineq
          rcases (Nat.succ_le_of_lt hjn).eq_or_lt with hconsec | hgap_lt
          · have hconsec' : j + 1 = a + n := hconsec
            have hpn' : plays r (j + 1) = some y := by rwa [hconsec']
            have hst := hstep j haj (by omega) x y hx hpn'
            have hmiss0 : missedAt (plays r) (a + n) = 0 := by
              rw [← hconsec']
              exact missedAt_eq_zero_of_continuous (plays r) hx hpn'
                (by linarith [(abs_le.1 hst).1]) (by linarith [(abs_le.1 hst).2])
            have hnot_res : ¬ (a < a + n ∧ plays r (a + n - 1) = none) := by
              intro h; rw [show a + n - 1 = j by omega, hx] at h; simp at h
            have hpot1 : pot n = G * ((w.speaker r).out j - w.captured x) := by
              simp only [pot, hlp, hx, show a + n - (j + 1) = 0 by omega,
                Nat.cast_zero, mul_zero, add_zero]
            have hkj1 : ((a + n - j : ℕ) : ℝ) = 1 := by
              rw [show a + n - j = 1 by omega]; norm_num
            rw [hkj1, mul_one] at hpot_ineq
            rw [hmiss0, Nat.cast_zero, ite_eq_right hnot_res]; rw [hpot1] at ih'
            have hyx_lo : 1 - u ≤ y - x := by linarith [(abs_le.1 hst).1]
            linarith
          · have hres_cond : a < a + n ∧ plays r (a + n - 1) = none :=
              ⟨by omega, hgap_none (a + n - 1) (by omega) (by omega)⟩
            rw [ite_eq_left hres_cond]
            have hpot1 : pot n = G * ((w.speaker r).out j - w.captured x)
                + E2 * ((a + n - (j + 1) : ℕ) : ℝ) := by simp only [pot, hlp, hx]
            have hkj : ((a + n - j : ℕ) : ℝ) = ((a + n - (j + 1) : ℕ) : ℝ) + 1 := by
              rw [show a + n - j = (a + n - (j + 1)) + 1 by omega]; push_cast; ring
            have hE2_split : E2 * ((a + n - j : ℕ) : ℝ)
                = E2 * ((a + n - (j + 1) : ℕ) : ℝ) + E2 := by rw [hkj]; ring
            have hres_le := missedAt_resume_le (plays r) hjn hx hpn hgap_none hxy
            have hmiss_pot : (missedAt (plays r) (a + n) : ℝ)
                  + G * ((w.speaker r).out (a + n) - w.captured y)
                ≤ G * ((w.speaker r).out j - w.captured x)
                  + E2 * ((a + n - (j + 1) : ℕ) : ℝ) + (E2 + 1) := by
              rcases hxy.eq_or_lt with rfl | hlt
              · simp only [↓reduceIte, sub_self, zero_sub] at hres_le
                rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _))] at hres_le; linarith
              · rw [ite_eq_right hlt.ne, add_zero] at hres_le
                rcases le_total (y - x) ((a + n - j : ℕ) : ℝ) with hle | hle
                · rw [max_eq_right (sub_nonpos.mpr hle)] at hres_le; linarith
                · rw [max_eq_left (sub_nonneg.mpr hle)] at hres_le
                  have : 0 ≤ ((a + n - j : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
            have hact_nn : 0 ≤ E2 - 1 + u := by linarith
            rw [hpot1] at ih'; linarith
  have hfinal := hinv N le_rfl
  have hp0 := hpot_nn N le_rfl
  have hL_le : (if (lastPlayedIn (plays r) a N).isSome then G * L_init else 0) ≤ G * L_init := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hG0 hL0
  linarith

/-- **Global telescoping missed-sample bound on `Finset.range N` (`sum_missedAt_le_of_muted`):**
requires only monotonicity, causality, `WithinStep u`, and initial latency `L_init` at the first
played sample (zero `windowFirstMiss` term, zero intermediate latency cap). -/
theorem sum_missedAt_le_of_muted (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (N : ℕ) {u L_init : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hL0 : 0 ≤ L_init)
    (hmono : ∀ j k x y, j < k → k < N → plays r j = some x → plays r k = some y → x ≤ y)
    (hstep : ∀ k, k + 1 < N → ∀ x y,
      plays r k = some x → plays r (k + 1) = some y → |y - x - 1| ≤ u)
    (hcausal : ∀ k, k < N → ∀ x, plays r k = some x → w.captured x ≤ (w.speaker r).out k)
    (hinit : ∀ k x, k < N → plays r k = some x →
      (∀ i < k, plays r i = none) → (w.speaker r).out k - w.captured x ≤ L_init) :
    ∑ k ∈ Finset.range N, (missedAt (plays r) k : ℝ)
      ≤ 2 * (Real.exp (2 * m.clockTolerance) + 1)
            * (((Finset.range N).filter fun k => plays r k = none).card : ℝ)
        + (Real.exp (2 * m.clockTolerance) - 1 + u)
            * (((Finset.range N).filter fun k => (plays r k).isSome).card : ℝ)
        + m.rate * Real.exp m.clockTolerance * L_init := by
  have hbase := sum_missedAt_Ico_le_of_muted hw hd plays r 0 N hu0 hu1 hL0
    (fun j k x y _ hjk hk hx hy => hmono j k x y hjk hk hx hy)
    (fun k _ hk x y hx hy => hstep k hk x y hx hy)
    (fun k _ hk x hx => hcausal k hk x hx)
    (fun k x _ hk hx hno => hinit k x hk hx fun i hik =>
      hno i (Finset.mem_Ico.2 ⟨Nat.zero_le i, hik⟩))
  have hrc_le : (((Finset.Ico 0 N).filter fun k =>
        0 < k ∧ (plays r k).isSome ∧ plays r (k - 1) = none).card : ℝ)
      ≤ (((Finset.Ico 0 N).filter fun k => plays r k = none).card : ℝ) := by
    exact_mod_cast card_resumes_le_card_muted (plays r) 0 N
  rw [Nat.Ico_zero_eq_range] at hbase hrc_le
  rw [windowFirstMiss_zero, Nat.cast_zero, add_zero] at hbase
  have hE0 : 0 ≤ Real.exp (2 * m.clockTolerance) + 1 := by positivity
  nlinarith

/-- **Discontinuity bound from muted samples (`sum_discontinuityAt_le_of_muted`):** whenever
every consecutive active pair `(k, k + 1)` in `[a, b)` is continuous (`x < y < x + 2`), the
number of discontinuities in `[a, b)` is at most `mutedCount + 1`. -/
theorem sum_discontinuityAt_le_of_muted (p : ℕ → Option ℝ) (a b : ℕ)
    (hcont : ∀ k ∈ Finset.Ico a b, ∀ x y, p k = some x → p (k + 1) = some y → x < y ∧ y < x + 2) :
    ∑ k ∈ Finset.Ico a b, discontinuityAt p k
      ≤ ((Finset.Ico a b).filter fun k => p k = none).card + 1 := by
  classical
  have hsum_eq : ∑ k ∈ Finset.Ico a b, discontinuityAt p k
      = ((Finset.Ico a b).filter fun k => (p k).isSome ∧ ¬ PlaysContinuously p k).card := by
    unfold discontinuityAt
    exact (Finset.card_filter _ _).symm
  rw [hsum_eq]
  set D := (Finset.Ico a b).filter fun k => (p k).isSome ∧ ¬ PlaysContinuously p k
  set D_in := D.filter fun k => k + 1 < b
  set D_edge := D.filter fun k => ¬ (k + 1 < b)
  have hsplit : D.card = D_in.card + D_edge.card := by
    simp only [D_in, D_edge, Finset.card_filter, ← Finset.sum_add_distrib]
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> omega
  have hin : D_in.card ≤ ((Finset.Ico a b).filter fun k => p k = none).card := by
    refine Finset.card_le_card_of_injOn (fun k => k + 1) (fun k hk => ?_)
      (fun _ _ _ _ h => Nat.succ.inj h)
    obtain ⟨hkD, hk1⟩ := Finset.mem_filter.1 hk
    obtain ⟨hkIco, hks, hnc⟩ := Finset.mem_filter.1 hkD
    dsimp only
    refine Finset.mem_filter.2
      ⟨Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 hkIco).1; omega, hk1⟩, ?_⟩
    rcases hp1 : p (k + 1) with _ | y
    · rfl
    · rcases Option.isSome_iff_exists.1 hks with ⟨x, hx⟩
      have hc := hcont k hkIco x y hx hp1
      exact absurd ⟨x, y, hx, hp1, hc.1, hc.2⟩ hnc
  have hedge : D_edge.card ≤ 1 := by
    refine Finset.card_le_one.2 fun k₁ hk₁ k₂ hk₂ => ?_
    have h1 := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hk₁).1).1
    have h1' := (Finset.mem_filter.1 hk₁).2
    have h2 := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hk₂).1).1
    have h2' := (Finset.mem_filter.1 hk₂).2
    omega
  omega

end ResumePotential

/-! ## Section 2 — Tight unclamped LQR playout roughness and combined output bounds -/

section TightRoughnessAndOutput

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- Maximum log-ratio change between consecutive device clock periods:
`2 * driftBound * exp κ / rate`. -/
def clockPeriodLogStep (m : Told H R) : ℝ :=
  2 * m.driftBound * Real.exp m.clockTolerance / m.rate

/-- Clock-drift contribution to the change of speed between consecutive smooth steps:
`2 * (1 + u) * exp (2 κ) * (exp (5 * clockPeriodLogStep m) - 1)`. -/
def clockSpeedDriftErr (m : Told H R) (u : ℝ) : ℝ :=
  2 * (1 + u) * Real.exp (2 * m.clockTolerance) * (Real.exp (5 * clockPeriodLogStep m) - 1)

/-- Worst-case speed change across any two `WithinStep u` steps (even across breaks/mutes):
`(1 + u) * exp (2 κ) - (1 - u) * exp (-2 κ)` (reduces to `2 * u` when `κ = 0`). -/
def badSpeedChangeBound (m : Told H R) (u : ℝ) : ℝ :=
  (1 + u) * Real.exp (2 * m.clockTolerance) - (1 - u) * Real.exp (-2 * m.clockTolerance)

/-- Per-sample roughness cost bound for a continuous step with pace change `≤ Δ` under clock
tolerance `κ` and drift `m.driftBound`. -/
def sampleRoughnessOfPaceChange (m : Told H R) (u Δ : ℝ) : ℝ :=
  2 * m.rate * Real.exp (5 * m.clockTolerance) * Δ ^ 2
    + 2 * m.rate * Real.exp m.clockTolerance * clockSpeedDriftErr m u ^ 2

/-- Per-sample roughness cost bound inside the unclamped LQR invariant band, scaling with
`tightRoughBound (optGain c m.rate) δ η ^ 2` instead of `(2 u) ^ 2`. -/
def tightSampleRoughness (m : Told H R) (c : Weights) (u δ η : ℝ) : ℝ :=
  sampleRoughnessOfPaceChange m u (tightRoughBound (optGain c m.rate) δ η)

/-- Per-sample fallback roughness cost bound for an active step outside the unclamped LQR band. -/
def badSampleRoughness (m : Told H R) (u : ℝ) : ℝ :=
  m.rate * Real.exp m.clockTolerance * badSpeedChangeBound m u ^ 2

private theorem clockPeriodLogStep_nonneg (m : Told H R) : 0 ≤ clockPeriodLogStep m :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two m.driftBound_nonneg) (Real.exp_pos _).le)
    m.rate_pos.le

private theorem integral_exp_bounds_of_lipschitz {g : ℝ → ℝ} {L a b t₀ : ℝ}
    (hL : 0 ≤ L) (hab : a ≤ b) (ht : t₀ ∈ Set.Icc a b)
    (hint : IntervalIntegrable (fun u => Real.exp (g u)) volume a b)
    (hlip : ∀ u, |g u - g t₀| ≤ L * |u - t₀|) :
    Real.exp (g t₀ - L * (b - a)) * (b - a) ≤ ∫ u in a..b, Real.exp (g u)
      ∧ ∫ u in a..b, Real.exp (g u) ≤ Real.exp (g t₀ + L * (b - a)) * (b - a) := by
  have hbd : ∀ u ∈ Set.Icc a b, |g u - g t₀| ≤ L * (b - a) := fun u hu =>
    (hlip u).trans (mul_le_mul_of_nonneg_left
      (abs_le.2 ⟨by linarith [hu.1, ht.2], by linarith [hu.2, ht.1]⟩) hL)
  constructor
  · have h : ∫ _ in a..b, Real.exp (g t₀ - L * (b - a)) ≤ ∫ u in a..b, Real.exp (g u) :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun u hu =>
        Real.exp_le_exp.mpr (by linarith [(abs_le.1 (hbd u hu)).1])
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  · have h : ∫ u in a..b, Real.exp (g u) ≤ ∫ _ in a..b, Real.exp (g t₀ + L * (b - a)) :=
      intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun u hu =>
        Real.exp_le_exp.mpr (by linarith [(abs_le.1 (hbd u hu)).2])
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

private theorem device_step_ratio_le (hd : d.Regular f) (x : Option (Fin R)) {t₀ t₁ t₂ : Time}
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (heq : clockAdvance (d.deviceLogRateAt f x) t₁ - clockAdvance (d.deviceLogRateAt f x) t₀
      = clockAdvance (d.deviceLogRateAt f x) t₂ - clockAdvance (d.deviceLogRateAt f x) t₁) :
    t₂ - t₁ ≤ (t₁ - t₀) * Real.exp (m.driftBound * (t₂ - t₀))
      ∧ t₁ - t₀ ≤ (t₂ - t₁) * Real.exp (m.driftBound * (t₂ - t₀)) := by
  set g := d.deviceLogRateAt f x
  have hint : ∀ a b, IntervalIntegrable (fun u => Real.exp (g u)) volume a b := fun a b =>
    (Real.continuous_exp.comp (hd.device_continuous x)).intervalIntegrable a b
  have hsub : ∀ a b, clockAdvance g b - clockAdvance g a = ∫ u in a..b, Real.exp (g u) :=
    fun a b => by
      unfold clockAdvance
      linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)]
  have hdrift : ∀ u, |g u - g t₁| ≤ m.driftBound * |u - t₁| := fun u =>
    (hd.abs_deviceLogRateAt_sub_le x t₁ u).trans
      (mul_le_mul_of_nonneg_right (f.deviceDrift_le_bound x) (abs_nonneg _))
  obtain ⟨hI1_lo, hI1_hi⟩ := integral_exp_bounds_of_lipschitz m.driftBound_nonneg h01
    ⟨h01, le_rfl⟩ (hint t₀ t₁) hdrift
  obtain ⟨hI2_lo, hI2_hi⟩ := integral_exp_bounds_of_lipschitz m.driftBound_nonneg h12
    ⟨le_rfl, h12⟩ (hint t₁ t₂) hdrift
  rw [hsub t₀ t₁, hsub t₁ t₂] at heq
  set D₁ := m.driftBound * (t₁ - t₀)
  set D₂ := m.driftBound * (t₂ - t₁)
  have hD : D₁ + D₂ = m.driftBound * (t₂ - t₀) := by dsimp only [D₁, D₂]; ring
  constructor
  · have hmul := mul_le_mul_of_nonneg_left (hI2_lo.trans (heq.symm.trans_le hI1_hi))
      (Real.exp_pos (D₂ - g t₁)).le
    have hl : Real.exp (D₂ - g t₁) * (Real.exp (g t₁ - D₂) * (t₂ - t₁)) = t₂ - t₁ := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    have hr : Real.exp (D₂ - g t₁) * (Real.exp (g t₁ + D₁) * (t₁ - t₀))
        = (t₁ - t₀) * Real.exp (m.driftBound * (t₂ - t₀)) := by
      rw [← mul_assoc, ← Real.exp_add, ← hD]; ring_nf
    linarith
  · have hmul := mul_le_mul_of_nonneg_left (hI1_lo.trans (heq.trans_le hI2_hi))
      (Real.exp_pos (D₁ - g t₁)).le
    have hl : Real.exp (D₁ - g t₁) * (Real.exp (g t₁ - D₁) * (t₁ - t₀)) = t₁ - t₀ := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    have hr : Real.exp (D₁ - g t₁) * (Real.exp (g t₁ + D₂) * (t₂ - t₁))
        = (t₂ - t₁) * Real.exp (m.driftBound * (t₂ - t₀)) := by
      rw [← mul_assoc, ← Real.exp_add, ← hD]; ring_nf
    linarith

private theorem device_period_succ_ratio (hd : d.Regular f) (x : Option (Fin R))
    (seq : ℕ → Time) (n : ℕ) (hmono : StrictMono seq)
    (hread : ∀ k, d.deviceReading f x (seq k) - d.deviceReading f x (seq 0) = (k : ℝ) / m.rate)
    (hbd : ∀ k, Real.exp (-m.clockTolerance) / m.rate ≤ seq (k + 1) - seq k
      ∧ seq (k + 1) - seq k ≤ Real.exp m.clockTolerance / m.rate) :
    seq (n + 2) - seq (n + 1) ≤ (seq (n + 1) - seq n) * Real.exp (clockPeriodLogStep m)
      ∧ seq (n + 1) - seq n ≤ (seq (n + 2) - seq (n + 1)) * Real.exp (clockPeriodLogStep m) := by
  have heq : clockAdvance (d.deviceLogRateAt f x) (seq (n + 1))
        - clockAdvance (d.deviceLogRateAt f x) (seq n)
      = clockAdvance (d.deviceLogRateAt f x) (seq (n + 2))
        - clockAdvance (d.deviceLogRateAt f x) (seq (n + 1)) := by
    have h0 := hread n; have h1 := hread (n + 1); have h2 := hread (n + 2)
    rw [Draw.deviceReading_eq, Draw.deviceReading_eq] at h0 h1 h2
    push_cast at h1 h2
    have hrat : ((n : ℝ) + 1) / m.rate - (n : ℝ) / m.rate
        = ((n : ℝ) + 2) / m.rate - ((n : ℝ) + 1) / m.rate := by ring
    linarith
  obtain ⟨hr1, hr2⟩ := device_step_ratio_le hd x (hmono (Nat.lt_succ_self n)).le
    (hmono (Nat.lt_succ_self (n + 1))).le heq
  have hc0 := hbd n; have hc1 := hbd (n + 1)
  have hexp : Real.exp (m.driftBound * (seq (n + 2) - seq n))
      ≤ Real.exp (clockPeriodLogStep m) := by
    refine Real.exp_le_exp.mpr ?_
    unfold clockPeriodLogStep
    calc m.driftBound * (seq (n + 2) - seq n)
        ≤ m.driftBound * (2 * (Real.exp m.clockTolerance / m.rate)) :=
          mul_le_mul_of_nonneg_left (by linarith [hc0.2, hc1.2]) m.driftBound_nonneg
      _ = 2 * m.driftBound * Real.exp m.clockTolerance / m.rate := by ring
  have hp0 : 0 ≤ seq (n + 1) - seq n := (div_pos (Real.exp_pos _) m.rate_pos).le.trans hc0.1
  have hp1 : 0 ≤ seq (n + 2) - seq (n + 1) := (div_pos (Real.exp_pos _) m.rate_pos).le.trans hc1.1
  exact ⟨hr1.trans (mul_le_mul_of_nonneg_left hexp hp0),
    hr2.trans (mul_le_mul_of_nonneg_left hexp hp1)⟩

private theorem capture_period_succ_ratio (hw : Devices m f d w) (hd : d.Regular f) (n : ℕ) :
    w.source.capture (n + 2) - w.source.capture (n + 1)
        ≤ (w.source.capture (n + 1) - w.source.capture n) * Real.exp (clockPeriodLogStep m)
      ∧ w.source.capture (n + 1) - w.source.capture n
        ≤ (w.source.capture (n + 2) - w.source.capture (n + 1))
          * Real.exp (clockPeriodLogStep m) :=
  device_period_succ_ratio hd none w.source.capture n w.source.capture_strictMono hw.capture
    (devices_capture_succ_bounds hw hd)

private theorem out_period_succ_ratio (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R)
    (k : ℕ) :
    (w.speaker r).out (k + 2) - (w.speaker r).out (k + 1)
        ≤ ((w.speaker r).out (k + 1) - (w.speaker r).out k) * Real.exp (clockPeriodLogStep m)
      ∧ (w.speaker r).out (k + 1) - (w.speaker r).out k
        ≤ ((w.speaker r).out (k + 2) - (w.speaker r).out (k + 1))
          * Real.exp (clockPeriodLogStep m) :=
  device_period_succ_ratio hd (some (m.device r)) (w.speaker r).out k (w.speaker r).out_strictMono
    (hw.speaker_out r) (devices_out_succ_bounds hw hd r)

private theorem capture_period_shift_bounds (hw : Devices m f d w) (hd : d.Regular f) (n j : ℕ) :
    (w.source.capture (n + 1) - w.source.capture n) * Real.exp (-(j * clockPeriodLogStep m))
        ≤ w.source.capture (n + j + 1) - w.source.capture (n + j)
      ∧ w.source.capture (n + j + 1) - w.source.capture (n + j)
        ≤ (w.source.capture (n + 1) - w.source.capture n)
          * Real.exp (j * clockPeriodLogStep m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := capture_period_succ_ratio hw hd (n + j)
    have h3 : (w.source.capture (n + j + 1) - w.source.capture (n + j))
          * Real.exp (-clockPeriodLogStep m)
        ≤ w.source.capture (n + j + 2) - w.source.capture (n + j + 1) := by
      have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-clockPeriodLogStep m)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    constructor
    · calc (w.source.capture (n + 1) - w.source.capture n)
              * Real.exp (-(((j + 1 : ℕ) : ℝ) * clockPeriodLogStep m))
          = (w.source.capture (n + 1) - w.source.capture n)
              * Real.exp (-(j * clockPeriodLogStep m)) * Real.exp (-clockPeriodLogStep m) := by
            rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
        _ ≤ _ := (mul_le_mul_of_nonneg_right ih.1 (Real.exp_pos _).le).trans h3
    · calc w.source.capture (n + (j + 1) + 1) - w.source.capture (n + (j + 1))
          ≤ (w.source.capture (n + j + 1) - w.source.capture (n + j))
              * Real.exp (clockPeriodLogStep m) := h1
        _ ≤ (w.source.capture (n + 1) - w.source.capture n)
              * Real.exp (j * clockPeriodLogStep m) * Real.exp (clockPeriodLogStep m) :=
            mul_le_mul_of_nonneg_right ih.2 (Real.exp_pos _).le
        _ = (w.source.capture (n + 1) - w.source.capture n)
              * Real.exp (((j + 1 : ℕ) : ℝ) * clockPeriodLogStep m) := by
            rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf

private theorem abs_sub_le_of_mul_exp {P Q t : ℝ} (hQ : 0 ≤ Q)
    (h1 : Q * Real.exp (-t) ≤ P) (h2 : P ≤ Q * Real.exp t) :
    |P - Q| ≤ Q * (Real.exp t - 1) := by
  have he1 := Real.add_one_le_exp t
  have he2 := Real.add_one_le_exp (-t)
  have hsum : 2 ≤ Real.exp t + Real.exp (-t) := by linarith
  refine abs_le.mpr ⟨?_, by nlinarith⟩
  nlinarith

private theorem floor_le_floor_add_four {x z : ℝ} (h : z < x + 4) : ⌊z⌋₊ ≤ ⌊x⌋₊ + 4 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · have h4 := Nat.floor_add_natCast hx0 4
    push_cast at h4
    rw [← h4]
    exact Nat.floor_mono h.le
  · rw [Nat.floor_of_nonpos hx0.le]
    have : ⌊z⌋₊ ≤ ⌊((4 : ℕ) : ℝ)⌋₊ := Nat.floor_mono (by push_cast; linarith)
    rwa [Nat.floor_natCast] at this

/-- **Change of speed over two consecutive smooth steps (`abs_speed_sub_le_of_continuous`):**
for consecutive continuous steps `k` (`x → y`) and `k + 1` (`y → z`) within `u` of one frame,
`|v' - v| ≤ exp (2 κ) * |(z - y) - (y - x)| + clockSpeedDriftErr m u`. -/
theorem abs_speed_sub_le_of_continuous (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (k : ℕ) {x y z u v v' : ℝ}
    (hx : plays r k = some x) (hy : plays r (k + 1) = some y) (hz : plays r (k + 2) = some z)
    (hxy : x < y) (hxy2 : y < x + 2) (hyz : y < z) (hyz2 : z < y + 2)
    (hu1 : |y - x - 1| ≤ u) (hu2 : |z - y - 1| ≤ u)
    (hv : w.speed plays r k = some v) (hv' : w.speed plays r (k + 1) = some v') :
    |v' - v| ≤ Real.exp (2 * m.clockTolerance) * |(z - y) - (y - x)|
      + clockSpeedDriftErr m u := by
  have hv_eq : v = (w.captured y - w.captured x)
      / ((w.speaker r).out (k + 1) - (w.speaker r).out k) := by
    unfold World.speed at hv
    simp only [hx, hy, hxy, hxy2, and_self, ↓reduceIte, Option.some.injEq] at hv
    exact hv.symm
  have hv'_eq : v' = (w.captured z - w.captured y)
      / ((w.speaker r).out (k + 2) - (w.speaker r).out (k + 1)) := by
    unfold World.speed at hv'
    simp only [hy, hz, hyz, hyz2, and_self, ↓reduceIte, Option.some.injEq] at hv'
    exact hv'.symm
  set c₀ := w.source.capture (⌊x⌋₊ + 1) - w.source.capture ⌊x⌋₊
  set o := (w.speaker r).out (k + 1) - (w.speaker r).out k
  set o' := (w.speaker r).out (k + 2) - (w.speaker r).out (k + 1)
  set p := clockPeriodLogStep m
  have hp : 0 ≤ p := clockPeriodLogStep_nonneg m
  have hc₀_pos : 0 < c₀ := (div_pos (Real.exp_pos _) m.rate_pos).trans_le
    (devices_capture_succ_bounds hw hd ⌊x⌋₊).1
  have ho_pos : 0 < o := (div_pos (Real.exp_pos _) m.rate_pos).trans_le
    (devices_out_succ_bounds hw hd r k).1
  have ho'_pos : 0 < o' := (div_pos (Real.exp_pos _) m.rate_pos).trans_le
    (devices_out_succ_bounds hw hd r (k + 1)).1
  have hfl_z : ⌊z⌋₊ ≤ ⌊x⌋₊ + 4 := floor_le_floor_add_four (by linarith)
  have hfl_y : ⌊y⌋₊ ≤ ⌊x⌋₊ + 4 := (Nat.floor_mono hyz.le).trans hfl_z
  have hper4 : ∀ i, ⌊x⌋₊ ≤ i → i ≤ ⌊x⌋₊ + 4 →
      c₀ * Real.exp (-(4 * p)) ≤ w.source.capture (i + 1) - w.source.capture i
        ∧ w.source.capture (i + 1) - w.source.capture i ≤ c₀ * Real.exp (4 * p) := fun i h1 h2 => by
    obtain ⟨j, rfl⟩ : ∃ j, i = ⌊x⌋₊ + j := ⟨i - ⌊x⌋₊, by omega⟩
    have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show j ≤ 4 by omega)
    obtain ⟨ha, hb⟩ := capture_period_shift_bounds hw hd ⌊x⌋₊ j
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc₀_pos.le) ha,
      hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc₀_pos.le)⟩
  have hcap1 := captured_sub_mem_of_bounds w hxy.le fun i hi1 hi2 =>
    hper4 i hi1 (hi2.trans hfl_y)
  have hcap2 := captured_sub_mem_of_bounds w hyz.le fun i hi1 hi2 =>
    hper4 i ((Nat.floor_mono hxy.le).trans hi1) (hi2.trans hfl_z)
  have hratio : c₀ / o ≤ Real.exp (2 * m.clockTolerance) := by
    have hc := devices_capture_succ_bounds hw hd ⌊x⌋₊
    have ho := devices_out_succ_bounds hw hd r k
    calc c₀ / o ≤ (Real.exp m.clockTolerance / m.rate) / (Real.exp (-m.clockTolerance) / m.rate) :=
          div_le_div₀ (div_nonneg (Real.exp_pos _).le m.rate_pos.le) hc.2
            (div_pos (Real.exp_pos _) m.rate_pos) ho.1
      _ = Real.exp (2 * m.clockTolerance) := by
          rw [div_div_div_cancel_right₀ m.rate_pos.ne', ← Real.exp_sub]; ring_nf
  have hQ1 : 0 ≤ (y - x) * (c₀ / o) :=
    mul_nonneg (sub_nonneg.mpr hxy.le) (div_nonneg hc₀_pos.le ho_pos.le)
  have hQ2 : 0 ≤ (z - y) * (c₀ / o) :=
    mul_nonneg (sub_nonneg.mpr hyz.le) (div_nonneg hc₀_pos.le ho_pos.le)
  have hv_mem1 : (y - x) * (c₀ / o) * Real.exp (-(5 * p)) ≤ v := by
    rw [hv_eq, le_div_iff₀ ho_pos]
    have he : Real.exp (-(5 * p)) ≤ Real.exp (-(4 * p)) := Real.exp_le_exp.mpr (by linarith)
    have hstep1 : (y - x) * (c₀ * Real.exp (-(5 * p))) ≤ (y - x) * (c₀ * Real.exp (-(4 * p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hc₀_pos.le) (sub_nonneg.mpr hxy.le)
    have hmul : (y - x) * (c₀ / o) * Real.exp (-(5 * p)) * o
        = (y - x) * (c₀ * Real.exp (-(5 * p))) := by
      field_simp [ho_pos.ne']
    linarith [hcap1.1]
  have hv_mem2 : v ≤ (y - x) * (c₀ / o) * Real.exp (5 * p) := by
    rw [hv_eq, div_le_iff₀ ho_pos]
    have he : Real.exp (4 * p) ≤ Real.exp (5 * p) := Real.exp_le_exp.mpr (by linarith)
    have hstep1 : (y - x) * (c₀ * Real.exp (4 * p)) ≤ (y - x) * (c₀ * Real.exp (5 * p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hc₀_pos.le) (sub_nonneg.mpr hxy.le)
    have hmul : (y - x) * (c₀ / o) * Real.exp (5 * p) * o = (y - x) * (c₀ * Real.exp (5 * p)) := by
      field_simp [ho_pos.ne']
    linarith [hcap1.2]
  obtain ⟨ho_r1, ho_r2⟩ := out_period_succ_ratio hw hd r k
  have hv'_mem1 : (z - y) * (c₀ / o) * Real.exp (-(5 * p)) ≤ v' := by
    rw [hv'_eq, le_div_iff₀ ho'_pos]
    have hprod : Real.exp (-(5 * p)) * o' ≤ o * Real.exp (-(4 * p)) := by
      have hm := mul_le_mul_of_nonneg_left ho_r1 (Real.exp_pos (-(5 * p))).le
      have hex : Real.exp (-(5 * p)) * (o * Real.exp p) = o * Real.exp (-(4 * p)) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf
      linarith
    have hmul : (z - y) * (c₀ / o) * Real.exp (-(5 * p)) * o'
        ≤ (z - y) * (c₀ * Real.exp (-(4 * p))) := by
      have heq1 : (z - y) * (c₀ / o) * Real.exp (-(5 * p)) * o'
          = (z - y) * (c₀ / o) * (Real.exp (-(5 * p)) * o') := by ring
      have heq2 : (z - y) * (c₀ / o) * (o * Real.exp (-(4 * p)))
          = (z - y) * (c₀ * Real.exp (-(4 * p))) := by field_simp [ho_pos.ne']
      rw [heq1, ← heq2]
      exact mul_le_mul_of_nonneg_left hprod hQ2
    exact hmul.trans hcap2.1
  have hv'_mem2 : v' ≤ (z - y) * (c₀ / o) * Real.exp (5 * p) := by
    rw [hv'_eq, div_le_iff₀ ho'_pos]
    have hprod : o * Real.exp (4 * p) ≤ Real.exp (5 * p) * o' := by
      have hm := mul_le_mul_of_nonneg_right ho_r2 (Real.exp_pos (4 * p)).le
      have hex : o' * Real.exp p * Real.exp (4 * p) = Real.exp (5 * p) * o' := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      linarith
    have hmul : (z - y) * (c₀ * Real.exp (4 * p))
        ≤ (z - y) * (c₀ / o) * Real.exp (5 * p) * o' := by
      have heq1 : (z - y) * (c₀ * Real.exp (4 * p))
          = (z - y) * (c₀ / o) * (o * Real.exp (4 * p)) := by field_simp [ho_pos.ne']
      have heq2 : (z - y) * (c₀ / o) * Real.exp (5 * p) * o'
          = (z - y) * (c₀ / o) * (Real.exp (5 * p) * o') := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hprod hQ2
    exact hcap2.2.trans hmul
  have he1 := abs_sub_le_of_mul_exp hQ1 hv_mem1 hv_mem2
  have he2 := abs_sub_le_of_mul_exp hQ2 hv'_mem1 hv'_mem2
  have hmid : |(z - y) * (c₀ / o) - (y - x) * (c₀ / o)|
      ≤ Real.exp (2 * m.clockTolerance) * |(z - y) - (y - x)| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (div_nonneg hc₀_pos.le ho_pos.le), mul_comm]
    exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
  have h1u : 0 ≤ 1 + u := by linarith [abs_nonneg (y - x - 1)]
  have hE5 : 0 ≤ Real.exp (5 * p) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hq1_le : (y - x) * (c₀ / o) ≤ (1 + u) * Real.exp (2 * m.clockTolerance) :=
    mul_le_mul (by linarith [(abs_le.1 hu1).2]) hratio (div_nonneg hc₀_pos.le ho_pos.le) h1u
  have hq2_le : (z - y) * (c₀ / o) ≤ (1 + u) * Real.exp (2 * m.clockTolerance) :=
    mul_le_mul (by linarith [(abs_le.1 hu2).2]) hratio (div_nonneg hc₀_pos.le ho_pos.le) h1u
  have htri : |v' - v| ≤ |v' - (z - y) * (c₀ / o)|
      + |(z - y) * (c₀ / o) - (y - x) * (c₀ / o)| + |(y - x) * (c₀ / o) - v| := by
    have hsplit : v' - v = (v' - (z - y) * (c₀ / o))
        + ((z - y) * (c₀ / o) - (y - x) * (c₀ / o)) + ((y - x) * (c₀ / o) - v) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm ((y - x) * (c₀ / o)) v] at htri
  unfold clockSpeedDriftErr
  have hm1 := mul_le_mul_of_nonneg_right hq1_le hE5
  have hm2 := mul_le_mul_of_nonneg_right hq2_le hE5
  linarith

/-- **Per-sample roughness bound for a smooth step with pace change `≤ Δ`**
(`roughnessCost_le_of_pace_change`). -/
theorem roughnessCost_le_of_pace_change (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (k : ℕ) {x y z u Δ : ℝ} (hu1 : u < 1)
    (hx : plays r k = some x) (hy : plays r (k + 1) = some y) (hz : plays r (k + 2) = some z)
    (hstep1 : |y - x - 1| ≤ u) (hstep2 : |z - y - 1| ≤ u)
    (hΔ : |(z - y) - (y - x)| ≤ Δ) :
    w.roughnessCost plays r k ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ) := by
  have hxy : x < y := by linarith [(abs_le.1 hstep1).1]
  have hxy2 : y < x + 2 := by linarith [(abs_le.1 hstep1).2]
  have hyz : y < z := by linarith [(abs_le.1 hstep2).1]
  have hyz2 : z < y + 2 := by linarith [(abs_le.1 hstep2).2]
  have hnc : nextContinuous (plays r) k = some (k + 1) := by
    classical
    have hpc : PlaysContinuously (plays r) (k + 1) := ⟨y, z, hy, hz, hyz, hyz2⟩
    have hex : ∃ j, k < j ∧ PlaysContinuously (plays r) j := ⟨k + 1, Nat.lt_succ_self k, hpc⟩
    unfold nextContinuous
    simp only [hex, ↓reduceDIte]
    congr 1
    apply le_antisymm
    · exact Nat.find_min' hex ⟨Nat.lt_succ_self k, hpc⟩
    · exact (Nat.find_spec hex).1
  set D := Real.exp (2 * m.clockTolerance) * Δ + clockSpeedDriftErr m u
  have hdt : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  have hbase := roughnessCost_le_of_speed_change w plays r k (D := D) hdt
    (fun i => (devices_out_succ_bounds hw hd r i).1) fun j v v' hv hnj hv' => by
      rw [hnc, Option.some.injEq] at hnj
      subst hnj
      have hspd := abs_speed_sub_le_of_continuous hw hd plays r k hx hy hz
        hxy hxy2 hyz hyz2 hstep1 hstep2 hv hv'
      have hmul := mul_le_mul_of_nonneg_left hΔ (Real.exp_pos (2 * m.clockTolerance)).le
      dsimp only [D]
      linarith
  refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsq : D ^ 2 ≤ 2 * (Real.exp (2 * m.clockTolerance) * Δ) ^ 2
      + 2 * clockSpeedDriftErr m u ^ 2 := by
    dsimp only [D]
    nlinarith [sq_nonneg (Real.exp (2 * m.clockTolerance) * Δ - clockSpeedDriftErr m u)]
  have hdiv : D ^ 2 / (Real.exp (-m.clockTolerance) / m.rate)
      = m.rate * Real.exp m.clockTolerance * D ^ 2 := by
    rw [Real.exp_neg]
    field_simp [m.rate_pos.ne', (Real.exp_pos m.clockTolerance).ne']
  have hexp5 : Real.exp m.clockTolerance * (Real.exp (2 * m.clockTolerance)) ^ 2
      = Real.exp (5 * m.clockTolerance) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hdiv]
  unfold sampleRoughnessOfPaceChange
  have hG0 : 0 ≤ m.rate * Real.exp m.clockTolerance := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left hsq hG0
  have hrew : m.rate * Real.exp m.clockTolerance
        * (2 * (Real.exp (2 * m.clockTolerance) * Δ) ^ 2 + 2 * clockSpeedDriftErr m u ^ 2)
      = 2 * m.rate * Real.exp (5 * m.clockTolerance) * Δ ^ 2
        + 2 * m.rate * Real.exp m.clockTolerance * clockSpeedDriftErr m u ^ 2 := by
    rw [mul_pow, ← hexp5]
    ring
  linarith

/-- **Fallback per-sample roughness bound for any step under `WithinStep u`**
(`roughnessCost_le_of_withinStep_any`), valid even across mutes or breaks. -/
theorem roughnessCost_le_of_withinStep_any (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hstep : ∀ i x y, plays r i = some x → plays r (i + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u) :
    w.roughnessCost plays r k ≤ ENNReal.ofReal (badSampleRoughness m u) := by
  have hspd_mem : ∀ i v, w.speed plays r i = some v →
      (1 - u) * Real.exp (-2 * m.clockTolerance) ≤ v
        ∧ v ≤ (1 + u) * Real.exp (2 * m.clockTolerance) := fun i v hv => by
    unfold World.speed at hv
    rcases hx : plays r i with _ | x
    · simp [hx] at hv
    rcases hy : plays r (i + 1) with _ | y
    · simp [hx, hy] at hv
    simp only [hx, hy] at hv
    by_cases hc : x < y ∧ y < x + 2
    · simp only [hc.1, hc.2, and_self, ↓reduceIte, Option.some.injEq] at hv
      rw [← hv]
      have hst := hstep i x y hx hy hc.1 hc.2
      have hcap := devices_captured_sub_bounds hw hd hc.1.le
      have ho := devices_out_succ_bounds hw hd r i
      have hopos : 0 < (w.speaker r).out (i + 1) - (w.speaker r).out i :=
        (div_pos (Real.exp_pos _) m.rate_pos).trans_le ho.1
      constructor
      · rw [le_div_iff₀ hopos]
        have hlo : (1 - u) * (Real.exp (-m.clockTolerance) / m.rate)
            ≤ (y - x) * (Real.exp (-m.clockTolerance) / m.rate) :=
          mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hst).1])
            (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
        have h1 : (1 - u) * Real.exp (-2 * m.clockTolerance)
              * ((w.speaker r).out (i + 1) - (w.speaker r).out i)
            ≤ (1 - u) * Real.exp (-2 * m.clockTolerance) * (Real.exp m.clockTolerance / m.rate) :=
          mul_le_mul_of_nonneg_left ho.2 (mul_nonneg (by linarith) (Real.exp_pos _).le)
        have heq : (1 - u) * Real.exp (-2 * m.clockTolerance)
              * (Real.exp m.clockTolerance / m.rate)
            = (1 - u) * (Real.exp (-m.clockTolerance) / m.rate) := by
          have hex : Real.exp (-2 * m.clockTolerance) * Real.exp m.clockTolerance
              = Real.exp (-m.clockTolerance) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ = (1 - u) * ((Real.exp (-2 * m.clockTolerance) * Real.exp m.clockTolerance)
                / m.rate) := by ring
            _ = _ := by rw [hex]
        linarith [hcap.1]
      · rw [div_le_iff₀ hopos]
        have hhi : (y - x) * (Real.exp m.clockTolerance / m.rate)
            ≤ (1 + u) * (Real.exp m.clockTolerance / m.rate) :=
          mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hst).2])
            (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
        have h1 : (1 + u) * Real.exp (2 * m.clockTolerance)
              * (Real.exp (-m.clockTolerance) / m.rate)
            ≤ (1 + u) * Real.exp (2 * m.clockTolerance)
              * ((w.speaker r).out (i + 1) - (w.speaker r).out i) :=
          mul_le_mul_of_nonneg_left ho.1 (mul_nonneg (by linarith) (Real.exp_pos _).le)
        have heq : (1 + u) * Real.exp (2 * m.clockTolerance)
              * (Real.exp (-m.clockTolerance) / m.rate)
            = (1 + u) * (Real.exp m.clockTolerance / m.rate) := by
          have hex : Real.exp (2 * m.clockTolerance) * Real.exp (-m.clockTolerance)
              = Real.exp m.clockTolerance := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ = (1 + u) * ((Real.exp (2 * m.clockTolerance) * Real.exp (-m.clockTolerance))
                / m.rate) := by ring
            _ = _ := by rw [hex]
        linarith [hcap.2]
    · simp only [hc, ↓reduceIte, reduceCtorEq] at hv
  have hdt : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  have hbase := roughnessCost_le_of_speed_change w plays r k (D := badSpeedChangeBound m u) hdt
    (fun i => (devices_out_succ_bounds hw hd r i).1) fun j v v' hv _ hv' => by
      have h1 := hspd_mem k v hv
      have h2 := hspd_mem j v' hv'
      unfold badSpeedChangeBound
      exact abs_le.2 ⟨by linarith, by linarith⟩
  refine hbase.trans_eq ?_
  congr 1
  unfold badSampleRoughness
  rw [Real.exp_neg]
  field_simp [m.rate_pos.ne', (Real.exp_pos m.clockTolerance).ne']

/-- The bound on the roughness of a smooth sample is not negative. -/
theorem sampleRoughnessOfPaceChange_nonneg (m : Told H R) (u Δ : ℝ) :
    0 ≤ sampleRoughnessOfPaceChange m u Δ := by
  unfold sampleRoughnessOfPaceChange
  have := m.rate_pos.le
  have := (Real.exp_pos (5 * m.clockTolerance)).le
  have := (Real.exp_pos m.clockTolerance).le
  positivity

/-- The bound on the roughness of any played sample is not negative. -/
theorem badSampleRoughness_nonneg (m : Told H R) (u : ℝ) :
    0 ≤ badSampleRoughness m u := by
  unfold badSampleRoughness
  have := m.rate_pos.le
  have := (Real.exp_pos m.clockTolerance).le
  positivity

private theorem lqrSegment_roughness_of_bounds (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (c : Weights) {u δ η : ℝ}
    (hu1 : u < 1) (hu : tightPaceBand (optGain c m.rate) δ η ≤ u)
    {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ}
    (herr : ∀ i, |x i - (lqrRun c m.rate u x ξ s₀ i).1| ≤ tightErrBand (optGain c m.rate) δ η)
    (hpace : ∀ i, |(lqrRun c m.rate u x ξ s₀ i).2| ≤ tightPaceBand (optGain c m.rate) δ η)
    (hrough : ∀ i, |(lqrRun c m.rate u x ξ s₀ (i + 1)).2 - (lqrRun c m.rate u x ξ s₀ i).2|
      ≤ tightRoughBound (optGain c m.rate) δ η)
    (k₀ N : ℕ)
    (hmatch : ∀ i ≤ N + 1, plays r (k₀ + i) = some (lqrRun c m.rate u x ξ s₀ i).1) :
    (∀ i ≤ N + 1, |x i - (lqrRun c m.rate u x ξ s₀ i).1|
        ≤ tightErrBand (optGain c m.rate) δ η)
      ∧ (∀ k ∈ Finset.Ico k₀ (k₀ + N),
          w.roughnessCost plays r k ≤ ENNReal.ofReal (tightSampleRoughness m c u δ η))
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal ((N : ℝ) * tightSampleRoughness m c u δ η)
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * tightSampleRoughness m c u δ η
              * ((w.speaker r).out (k₀ + N) - (w.speaker r).out k₀)) := by
  set s := lqrRun c m.rate u x ξ s₀
  have hstep_eq : ∀ i, (s (i + 1)).1 - (s i).1 = 1 + (s (i + 1)).2 := fun i => by
    simp only [s, lqrRun, playRun, playStep]; ring
  have hpt : ∀ k ∈ Finset.Ico k₀ (k₀ + N),
      w.roughnessCost plays r k ≤ ENNReal.ofReal (tightSampleRoughness m c u δ η) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    obtain ⟨i, rfl⟩ : ∃ i, k = k₀ + i := ⟨k - k₀, by omega⟩
    have hi : i < N := by omega
    have hm0 := hmatch i (by omega)
    have hm1 := hmatch (i + 1) (by omega)
    have hm2 := hmatch (i + 2) (by omega)
    rw [show k₀ + (i + 1) = (k₀ + i) + 1 by omega] at hm1
    rw [show k₀ + (i + 2) = (k₀ + i) + 2 by omega] at hm2
    have hst1 : |(s (i + 1)).1 - (s i).1 - 1| ≤ u := by
      rw [hstep_eq i, add_sub_cancel_left]; exact (hpace (i + 1)).trans hu
    have hst2 : |(s (i + 2)).1 - (s (i + 1)).1 - 1| ≤ u := by
      rw [hstep_eq (i + 1), add_sub_cancel_left]; exact (hpace (i + 2)).trans hu
    have hΔ : |((s (i + 2)).1 - (s (i + 1)).1) - ((s (i + 1)).1 - (s i).1)|
        ≤ tightRoughBound (optGain c m.rate) δ η := by
      rw [hstep_eq (i + 1), hstep_eq i]; simpa using hrough (i + 1)
    exact roughnessCost_le_of_pace_change hw hd plays r (k₀ + i) hu1 hm0 hm1 hm2 hst1 hst2 hΔ
  have htsr0 : 0 ≤ tightSampleRoughness m c u δ η :=
    sampleRoughnessOfPaceChange_nonneg m u _
  have hsumN : ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
      ≤ ENNReal.ofReal ((N : ℝ) * tightSampleRoughness m c u δ η) := by
    calc ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
        ≤ ∑ _k ∈ Finset.Ico k₀ (k₀ + N), ENNReal.ofReal (tightSampleRoughness m c u δ η) :=
          Finset.sum_le_sum hpt
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (tightSampleRoughness m c u δ η) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ = ENNReal.ofReal ((N : ℝ) * tightSampleRoughness m c u δ η) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  have hsumT : ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * tightSampleRoughness m c u δ η
          * ((w.speaker r).out (k₀ + N) - (w.speaker r).out k₀)) := by
    refine hsumN.trans (ENNReal.ofReal_le_ofReal ?_)
    have hout := (devices_out_sub_bounds hw hd r (Nat.le_add_right k₀ N)).1
    rw [Nat.add_sub_cancel_left] at hout
    have hG : 0 < m.rate * Real.exp m.clockTolerance := mul_pos m.rate_pos (Real.exp_pos _)
    have hNle : (N : ℝ) ≤ m.rate * Real.exp m.clockTolerance
        * ((w.speaker r).out (k₀ + N) - (w.speaker r).out k₀) := by
      have hm := mul_le_mul_of_nonneg_left hout hG.le
      rwa [mul_left_comm, rate_exp_mul_inv, mul_one] at hm
    have := mul_le_mul_of_nonneg_right hNle htsr0
    linarith
  exact ⟨fun i _ => herr i, hpt, hsumN, hsumT⟩

/-- **Tight unclamped LQR segment roughness and tracking bound (`lqrSegment_roughness_le`):**
over any active segment `[k₀, k₀ + N + 1]` matching `lqrRun c m.rate u x ξ s₀` inside the
steady-state Lyapunov invariant ellipsoid, every sample `k ∈ [k₀, k₀ + N)` has roughness at most
`tightSampleRoughness m c u δ η`, tracking error at most `tightErrBand g δ η`, and total segment
roughness bounded both by `N * tightSampleRoughness` and by `rate * exp κ * tightSampleRoughness`
times the segment duration `(w.speaker r).out (k₀ + N) - (w.speaker r).out k₀`. -/
theorem lqrSegment_roughness_le (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (c : Weights) {u δ η : ℝ}
    (hu1 : u < 1) (hu : tightPaceBand (optGain c m.rate) δ η ≤ u)
    {x ξ : ℕ → ℝ} (hx : ∀ i, |x (i + 1) - x i - 1| ≤ δ) (hξ : ∀ i, |ξ i| ≤ η)
    {s₀ : ℝ × ℝ}
    (hs₀ : Real.sqrt (Unisono.Model.Regulation.value (optGain c m.rate) (x 0 - s₀.1, s₀.2))
      ≤ tightLyapRadius (optGain c m.rate) δ η)
    (k₀ N : ℕ)
    (hmatch : ∀ i ≤ N + 1, plays r (k₀ + i) = some (lqrRun c m.rate u x ξ s₀ i).1) :
    (∀ i ≤ N + 1, |x i - (lqrRun c m.rate u x ξ s₀ i).1|
        ≤ tightErrBand (optGain c m.rate) δ η)
      ∧ (∀ k ∈ Finset.Ico k₀ (k₀ + N),
          w.roughnessCost plays r k ≤ ENNReal.ofReal (tightSampleRoughness m c u δ η))
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal ((N : ℝ) * tightSampleRoughness m c u δ η)
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * tightSampleRoughness m c u δ η
              * ((w.speaker r).out (k₀ + N) - (w.speaker r).out k₀)) := by
  obtain ⟨herr, hpace, hrough⟩ :=
    lqrRun_unclamped_invariant_and_tightRoughBound c m.rate hu hx hξ hs₀
  exact lqrSegment_roughness_of_bounds hw hd plays r c hu1 hu herr hpace hrough k₀ N hmatch

/-- **Coordinate-box entry into `lqrSegment_roughness_le`** (`lqrSegment_roughness_of_box_le`):
connects `LqrPlayout.lqrRun_unclamped_of_box` directly to `World.roughnessCost`. -/
theorem lqrSegment_roughness_of_box_le (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (c : Weights) {u δ η B_e0 B_v0 : ℝ}
    (hu1 : u < 1) (hu : tightPaceBand (optGain c m.rate) δ η ≤ u)
    {x ξ : ℕ → ℝ} (hx : ∀ i, |x (i + 1) - x i - 1| ≤ δ) (hξ : ∀ i, |ξ i| ≤ η)
    {s₀ : ℝ × ℝ} (hE0 : |x 0 - s₀.1| ≤ B_e0) (hv0 : |s₀.2| ≤ B_v0)
    (hbox : 2 * (optGain c m.rate ^ 3
          / ((2 - optGain c m.rate) * (1 - optGain c m.rate)) * B_e0 ^ 2
        + optGain c m.rate * B_v0 ^ 2)
      ≤ tightLyapRadius (optGain c m.rate) δ η ^ 2)
    (k₀ N : ℕ)
    (hmatch : ∀ i ≤ N + 1, plays r (k₀ + i) = some (lqrRun c m.rate u x ξ s₀ i).1) :
    (∀ i ≤ N + 1, |x i - (lqrRun c m.rate u x ξ s₀ i).1|
        ≤ tightErrBand (optGain c m.rate) δ η)
      ∧ (∀ k ∈ Finset.Ico k₀ (k₀ + N),
          w.roughnessCost plays r k ≤ ENNReal.ofReal (tightSampleRoughness m c u δ η))
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal ((N : ℝ) * tightSampleRoughness m c u δ η)
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * tightSampleRoughness m c u δ η
              * ((w.speaker r).out (k₀ + N) - (w.speaker r).out k₀)) := by
  obtain ⟨herr, hpace, hrough⟩ := lqrRun_unclamped_of_box c m.rate hu hx hξ hE0 hv0 hbox
  exact lqrSegment_roughness_of_bounds hw hd plays r c hu1 hu herr hpace hrough k₀ N hmatch

/-- **Good/bad partition roughness bound over any finite sample set `I`**
(`sum_roughnessCost_le_of_good_bad`): muted samples pay `0`, samples in `Good` pay at most
`sampleRoughnessOfPaceChange m u Δ_good`, and active samples outside `Good` pay at most
`badSampleRoughness m u`. -/
theorem sum_roughnessCost_le_of_good_bad (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (I : Finset ℕ)
    (Good : ℕ → Prop) [DecidablePred Good] {u Δ_good : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hstep : ∀ i x y, plays r i = some x → plays r (i + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u)
    (hgood : ∀ k ∈ I, Good k →
      w.roughnessCost plays r k ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good)) :
    ∑ k ∈ I, w.roughnessCost plays r k
      ≤ ENNReal.ofReal
          (((I.filter Good).card : ℝ) * sampleRoughnessOfPaceChange m u Δ_good
            + ((I.filter fun k => ¬ Good k ∧ (plays r k).isSome).card : ℝ)
              * badSampleRoughness m u) := by
  have hr_good0 := sampleRoughnessOfPaceChange_nonneg m u Δ_good
  have hr_bad0 := badSampleRoughness_nonneg m u
  have hpt : ∀ k ∈ I, w.roughnessCost plays r k
      ≤ (if Good k then ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good) else 0)
        + (if ¬ Good k ∧ (plays r k).isSome
          then ENNReal.ofReal (badSampleRoughness m u) else 0) := fun k hk => by
    by_cases hg : Good k
    · rw [ite_eq_left hg, ite_eq_right (fun h => h.1 hg), add_zero]
      exact hgood k hk hg
    · rw [ite_eq_right hg, zero_add]
      rcases hp : plays r k with _ | x
      · have hzero : w.roughnessCost plays r k = 0 := by
          simp [World.roughnessCost, World.speed, hp]
        rw [hzero]
        exact zero_le
      · rw [ite_eq_left ⟨hg, rfl⟩]
        exact roughnessCost_le_of_withinStep_any hw hd plays r k hu0 hu1 hstep
  calc ∑ k ∈ I, w.roughnessCost plays r k
      ≤ ∑ k ∈ I, ((if Good k then ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good) else 0)
          + (if ¬ Good k ∧ (plays r k).isSome
            then ENNReal.ofReal (badSampleRoughness m u) else 0)) := Finset.sum_le_sum hpt
    _ = ((I.filter Good).card : ℝ≥0∞) * ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good)
          + ((I.filter fun k => ¬ Good k ∧ (plays r k).isSome).card : ℝ≥0∞)
            * ENNReal.ofReal (badSampleRoughness m u) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((I.filter Good).card : ℝ) * sampleRoughnessOfPaceChange m u Δ_good
          + ((I.filter fun k => ¬ Good k ∧ (plays r k).isSome).card : ℝ)
            * badSampleRoughness m u) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hr_good0)
            (mul_nonneg (Nat.cast_nonneg _) hr_bad0)]

/-- On a regular world, every speaker's output schedule eventually reaches or passes any
time `T`. -/
theorem devices_exists_out_ge (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (T : Time) :
    ∃ k : ℕ, T ≤ (w.speaker r).out k := by
  have hdt : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  set K := ⌈max 0 ((T - (w.speaker r).out 0) / (Real.exp (-m.clockTolerance) / m.rate))⌉₊
  refine ⟨K, ?_⟩
  have hge := (devices_out_sub_bounds hw hd r (Nat.zero_le K)).1
  rw [Nat.sub_zero] at hge
  have hc : (T - (w.speaker r).out 0) / (Real.exp (-m.clockTolerance) / m.rate) ≤ (K : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  linarith [(div_le_iff₀ hdt).1 hc]

/-- Exact finite prefix cutoff for speaker `r` before true time `T`:
`(w.speaker r).out k < T ↔ k < outIndexBefore hw hd r T`. -/
def outIndexBefore (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (T : Time) : ℕ :=
  Nat.find (devices_exists_out_ge hw hd r T)

/-- Characterization of `outIndexBefore`: sample `k` fires strictly before time `T` iff
`k < outIndexBefore hw hd r T`. -/
theorem out_lt_iff_lt_outIndexBefore (hw : Devices m f d w) (hd : d.Regular f)
    (r : Fin R) (T : Time) (k : ℕ) :
    (w.speaker r).out k < T ↔ k < outIndexBefore hw hd r T := by
  unfold outIndexBefore
  constructor
  · intro hlt
    by_contra hge
    have hle := Nat.find_spec (devices_exists_out_ge hw hd r T)
    have hmono := (w.speaker r).out_strictMono.monotone (not_lt.1 hge)
    linarith
  · intro hlt
    exact not_le.1 (Nat.find_min (devices_exists_out_ge hw hd r T) hlt)

/-- `outIndexBefore` is monotone in the cutoff time `T`. -/
theorem outIndexBefore_mono (hw : Devices m f d w) (hd : d.Regular f)
    (r : Fin R) {T₁ T₂ : Time} (hT : T₁ ≤ T₂) :
    outIndexBefore hw hd r T₁ ≤ outIndexBefore hw hd r T₂ := by
  by_contra hlt
  push Not at hlt
  have h1 := (out_lt_iff_lt_outIndexBefore hw hd r T₁ _).2 hlt
  have h2 := mt (out_lt_iff_lt_outIndexBefore hw hd r T₂ _).1 (lt_irrefl _)
  linarith

private theorem tsum_out_lt_eq_sum_range (hw : Devices m f d w) (hd : d.Regular f)
    (r : Fin R) (cost : ℕ → ℝ≥0∞) (T : Time) :
    (∑' k, if (w.speaker r).out k < T then cost k else 0)
      = ∑ k ∈ Finset.range (outIndexBefore hw hd r T), cost k := by
  rw [tsum_eq_sum (s := Finset.range (outIndexBefore hw hd r T)) fun k hk => by
    refine ite_eq_right fun hlt => ?_
    exact absurd (Finset.mem_range.2 ((out_lt_iff_lt_outIndexBefore hw hd r T k).1 hlt)) hk]
  refine Finset.sum_congr rfl fun k hk =>
    ite_eq_left ((out_lt_iff_lt_outIndexBefore hw hd r T k).2 (Finset.mem_range.1 hk))

private theorem tsum_out_Ico_eq_sum_Ico (hw : Devices m f d w) (hd : d.Regular f)
    (r : Fin R) (cost : ℕ → ℝ≥0∞) (t₀ t : Time) :
    (∑' k, if (w.speaker r).out k < t₀ + t then
        (if t₀ ≤ (w.speaker r).out k then cost k else 0) else 0)
      = ∑ k ∈ Finset.Ico (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)),
          cost k := by
  rw [tsum_eq_sum (s := Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))) fun k hk => by
    split_ifs with h1 h2
    · exfalso
      have ha : outIndexBefore hw hd r t₀ ≤ k :=
        not_lt.1 (mt (out_lt_iff_lt_outIndexBefore hw hd r t₀ k).2 (not_lt.2 h2))
      have hb : k < outIndexBefore hw hd r (t₀ + t) :=
        (out_lt_iff_lt_outIndexBefore hw hd r (t₀ + t) k).1 h1
      exact hk (Finset.mem_Ico.2 ⟨ha, hb⟩)
    · rfl
    · rfl]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨ha, hb⟩ := Finset.mem_Ico.1 hk
  have h1 : (w.speaker r).out k < t₀ + t := (out_lt_iff_lt_outIndexBefore hw hd r (t₀ + t) k).2 hb
  have h2 : t₀ ≤ (w.speaker r).out k :=
    not_lt.1 (mt (out_lt_iff_lt_outIndexBefore hw hd r t₀ k).1 (not_lt.2 ha))
  rw [ite_eq_left h1, ite_eq_left h2]

private theorem sum_nat_ennreal_eq_ofReal (I : Finset ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ I, (f k : ℝ≥0∞) = ENNReal.ofReal (∑ k ∈ I, (f k : ℝ)) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
  exact Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_natCast _).symm

private theorem weighted_three_ofReal_le (c : Weights) {R_e M_e D_e : ℝ≥0∞} {R_r M_r D_r S : ℝ}
    (hRr : 0 ≤ R_r) (hMr : 0 ≤ M_r) (hDr : 0 ≤ D_r)
    (hR : R_e ≤ ENNReal.ofReal R_r) (hM : M_e ≤ ENNReal.ofReal M_r) (hD : D_e ≤ ENNReal.ofReal D_r)
    (heq : (c.roughness : ℝ) * R_r + (c.missed : ℝ) * M_r + (c.discontinuities : ℝ) * D_r = S) :
    (c.roughness : ℝ≥0∞) * R_e + (c.missed : ℝ≥0∞) * M_e + (c.discontinuities : ℝ≥0∞) * D_e
      ≤ ENNReal.ofReal S := by
  have h1 : 0 ≤ (c.roughness : ℝ) * R_r := mul_nonneg c.roughness.coe_nonneg hRr
  have h2 : 0 ≤ (c.missed : ℝ) * M_r := mul_nonneg c.missed.coe_nonneg hMr
  have h3 : 0 ≤ (c.discontinuities : ℝ) * D_r := mul_nonneg c.discontinuities.coe_nonneg hDr
  calc (c.roughness : ℝ≥0∞) * R_e + (c.missed : ℝ≥0∞) * M_e + (c.discontinuities : ℝ≥0∞) * D_e
      ≤ (c.roughness : ℝ≥0∞) * ENNReal.ofReal R_r + (c.missed : ℝ≥0∞) * ENNReal.ofReal M_r
          + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal D_r := by gcongr
    _ = ENNReal.ofReal S := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul c.roughness.coe_nonneg, ← ENNReal.ofReal_mul c.missed.coe_nonneg,
          ← ENNReal.ofReal_mul c.discontinuities.coe_nonneg,
          ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3, heq]

private theorem sum_discontinuityAt_ennreal_le (p : ℕ → Option ℝ) (a b M : ℕ)
    (hcont : ∀ k ∈ Finset.Ico a b, ∀ x y, p k = some x → p (k + 1) = some y → x < y ∧ y < x + 2)
    (hM : ((Finset.Ico a b).filter fun k => p k = none).card ≤ M) :
    ∑ k ∈ Finset.Ico a b, (discontinuityAt p k : ℝ≥0∞) ≤ ENNReal.ofReal ((M : ℝ) + 1) := by
  have hd1 := (sum_discontinuityAt_le_of_muted p a b hcont).trans (Nat.add_le_add_right hM 1)
  rw [← Nat.cast_sum, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hd1)

private theorem sum_roughnessCost_le_of_counts (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (I : Finset ℕ) (Good : ℕ → Prop)
    [DecidablePred Good] {u Δ_good : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {G_c B_c : ℕ}
    (hstep : ∀ k x y, plays r k = some x → plays r (k + 1) = some y → |y - x - 1| ≤ u)
    (hgood : ∀ k, Good k →
      w.roughnessCost plays r k ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good))
    (hG : (I.filter Good).card ≤ G_c)
    (hB : (I.filter fun k => ¬ Good k ∧ (plays r k).isSome).card ≤ B_c) :
    ∑ k ∈ I, w.roughnessCost plays r k
      ≤ ENNReal.ofReal ((G_c : ℝ) * sampleRoughnessOfPaceChange m u Δ_good
          + (B_c : ℝ) * badSampleRoughness m u) :=
  (sum_roughnessCost_le_of_good_bad hw hd plays r I Good hu0 hu1
    (fun i x y hx hy _ _ => hstep i x y hx hy) (fun k _ hg => hgood k hg)).trans
    (ENNReal.ofReal_le_ofReal (add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hG)
        (sampleRoughnessOfPaceChange_nonneg m u Δ_good))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (badSampleRoughness_nonneg m u))))

private theorem weighted_fin_avg_merge (c : Weights) (R_f M_f D_f : Fin R → ℝ≥0∞) :
    (c.roughness : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r, R_f r)
        + (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r, M_f r)
        + (c.discontinuities : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r, D_f r)
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ((c.roughness : ℝ≥0∞) * R_f r + (c.missed : ℝ≥0∞) * M_f r
            + (c.discontinuities : ℝ≥0∞) * D_f r) := by
  simp only [mul_left_comm _ (R : ℝ≥0∞)⁻¹, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]

/-- **Combined output-accrued bound from muted, bad, and good unclamped LQR counts**
(`outputAccrued_le_of_muted_and_unclamped`, latency-potential form with zero `activeCount`
missed-sample penalty). Bounds `outputAccrued w plays c T` directly in terms of per-speaker
counts over `{k | (w.speaker r).out k < T}`. -/
theorem outputAccrued_le_of_muted_and_unclamped (hR : 0 < R) (hw : Devices m f d w)
    (hd : d.Regular f) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (Good : Fin R → ℕ → Prop) [∀ r, DecidablePred (Good r)]
    {u Δ_good ΔL : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hΔL : 0 ≤ ΔL)
    (hmono : ∀ r j k x y, j < k → plays r j = some x → plays r k = some y → x ≤ y)
    (hstep : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y → |y - x - 1| ≤ u)
    (hdrop : ∀ r j k x y, j + 1 < k → plays r j = some x → plays r k = some y →
      (∀ i, j < i → i < k → plays r i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ ΔL)
    (hgood : ∀ r k, Good r k →
      w.roughnessCost plays r k ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good))
    (T : Time)
    {M_cnt B_cnt G_cnt : Fin R → ℕ}
    (hM : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter
      fun k => plays r k = none).card ≤ M_cnt r)
    (hB : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter
      fun k => ¬ Good r k ∧ (plays r k).isSome).card ≤ B_cnt r)
    (hG : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter (Good r)).card ≤ G_cnt r) :
    outputAccrued w plays c T
      ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
          (((c.missed : ℝ) * (2 * Real.exp (2 * m.clockTolerance)
                + m.rate * Real.exp m.clockTolerance * ΔL)
              + (c.discontinuities : ℝ)) * (M_cnt r : ℝ)
            + (c.roughness : ℝ) * badSampleRoughness m u * (B_cnt r : ℝ)
            + (c.roughness : ℝ) * sampleRoughnessOfPaceChange m u Δ_good * (G_cnt r : ℝ)
            + (c.discontinuities : ℝ))) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hcont : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y → x < y ∧ y < x + 2 :=
    fun r k x y hx hy =>
      ⟨by linarith [(abs_le.1 (hstep r k x y hx hy)).1],
       by linarith [(abs_le.1 (hstep r k x y hx hy)).2]⟩
  have hr_good0 := sampleRoughnessOfPaceChange_nonneg m u Δ_good
  have hr_bad0 := badSampleRoughness_nonneg m u
  have hmiss_coef0 : 0 ≤ 2 * Real.exp (2 * m.clockTolerance)
      + m.rate * Real.exp m.clockTolerance * ΔL := by
    have := m.rate_pos.le; have := (Real.exp_pos (2 * m.clockTolerance)).le
    have := (Real.exp_pos m.clockTolerance).le; positivity
  unfold outputAccrued World.accruedOutputs
  simp_rw [tsum_out_lt_eq_sum_range hw hd]
  rw [weighted_fin_avg_merge, ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le),
    ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun r _ => by
      have := c.missed.coe_nonneg; have := c.discontinuities.coe_nonneg
      have := c.roughness.coe_nonneg; positivity]
  gcongr with r
  set N := outIndexBefore hw hd r T
  have hrough := sum_roughnessCost_le_of_counts hw hd plays r (Finset.range N) (Good r)
    hu0 hu1 (hstep r) (hgood r) (hG r) (hB r)
  have hmiss : ∑ k ∈ Finset.range N, (missedAt (plays r) k : ℝ≥0∞)
      ≤ ENNReal.ofReal ((2 * Real.exp (2 * m.clockTolerance)
          + m.rate * Real.exp m.clockTolerance * ΔL) * (M_cnt r : ℝ)) := by
    rw [sum_nat_ennreal_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ((sum_missedAt_range_le_of_muted_latency hw hd plays r N hΔL
      (fun j k x y hjk _ hx hy => hmono r j k x y hjk hx hy)
      (fun k _ x y hx hy => hcont r k x y hx hy)
      (fun j k x y hjk _ hx hy hn => hdrop r j k x y hjk hx hy hn)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hM r) hmiss_coef0))
  have hdisc : ∑ k ∈ Finset.range N, (discontinuityAt (plays r) k : ℝ≥0∞)
      ≤ ENNReal.ofReal ((M_cnt r : ℝ) + 1) := by
    rw [← Nat.Ico_zero_eq_range]
    exact sum_discontinuityAt_ennreal_le (plays r) 0 N (M_cnt r)
      (fun k _ x y hx hy => hcont r k x y hx hy) (by rw [Nat.Ico_zero_eq_range]; exact hM r)
  exact weighted_three_ofReal_le c (by positivity) (by positivity) (by positivity)
    hrough hmiss hdisc (by ring)

/-- **Global-telescoping combined `outputAccrued` bound**
(`outputAccrued_le_of_muted_and_unclamped_global`): requires no intermediate mute-latency cap `ΔL`,
only causality and initial latency `L_init` at each speaker's first played sample. -/
theorem outputAccrued_le_of_muted_and_unclamped_global (hR : 0 < R) (hw : Devices m f d w)
    (hd : d.Regular f) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (Good : Fin R → ℕ → Prop) [∀ r, DecidablePred (Good r)]
    {u Δ_good L_init : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hL0 : 0 ≤ L_init)
    (hmono : ∀ r j k x y, j < k → plays r j = some x → plays r k = some y → x ≤ y)
    (hstep : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y → |y - x - 1| ≤ u)
    (hcausal : ∀ r k x, plays r k = some x → w.captured x ≤ (w.speaker r).out k)
    (hinit : ∀ r k x, plays r k = some x → (∀ i < k, plays r i = none) →
      (w.speaker r).out k - w.captured x ≤ L_init)
    (hgood : ∀ r k, Good r k →
      w.roughnessCost plays r k ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good))
    (T : Time)
    {M_cnt A_cnt B_cnt G_cnt : Fin R → ℕ}
    (hM : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter
      fun k => plays r k = none).card ≤ M_cnt r)
    (hA : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter
      fun k => (plays r k).isSome).card ≤ A_cnt r)
    (hB : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter
      fun k => ¬ Good r k ∧ (plays r k).isSome).card ≤ B_cnt r)
    (hG : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter (Good r)).card ≤ G_cnt r) :
    outputAccrued w plays c T
      ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
          (((c.missed : ℝ) * (2 * (Real.exp (2 * m.clockTolerance) + 1))
              + (c.discontinuities : ℝ)) * (M_cnt r : ℝ)
            + (c.missed : ℝ) * (Real.exp (2 * m.clockTolerance) - 1 + u) * (A_cnt r : ℝ)
            + (c.roughness : ℝ) * badSampleRoughness m u * (B_cnt r : ℝ)
            + (c.roughness : ℝ) * sampleRoughnessOfPaceChange m u Δ_good * (G_cnt r : ℝ)
            + (c.missed : ℝ) * (m.rate * Real.exp m.clockTolerance * L_init)
            + (c.discontinuities : ℝ))) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hcont : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y → x < y ∧ y < x + 2 :=
    fun r k x y hx hy =>
      ⟨by linarith [(abs_le.1 (hstep r k x y hx hy)).1],
       by linarith [(abs_le.1 (hstep r k x y hx hy)).2]⟩
  have hAu0 : 0 ≤ Real.exp (2 * m.clockTolerance) - 1 + u := by
    have := Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by linarith [m.clockTolerance_nonneg])
    linarith
  have hr_good0 := sampleRoughnessOfPaceChange_nonneg m u Δ_good
  have hr_bad0 := badSampleRoughness_nonneg m u
  have hG0 : 0 ≤ m.rate * Real.exp m.clockTolerance := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  unfold outputAccrued World.accruedOutputs
  simp_rw [tsum_out_lt_eq_sum_range hw hd]
  rw [weighted_fin_avg_merge, ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le),
    ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun r _ => by
      have := c.missed.coe_nonneg; have := c.discontinuities.coe_nonneg
      have := c.roughness.coe_nonneg; positivity]
  gcongr with r
  set N := outIndexBefore hw hd r T
  have hrough := sum_roughnessCost_le_of_counts hw hd plays r (Finset.range N) (Good r)
    hu0 hu1 (hstep r) (hgood r) (hG r) (hB r)
  have hmiss : ∑ k ∈ Finset.range N, (missedAt (plays r) k : ℝ≥0∞)
      ≤ ENNReal.ofReal (2 * (Real.exp (2 * m.clockTolerance) + 1) * (M_cnt r : ℝ)
          + (Real.exp (2 * m.clockTolerance) - 1 + u) * (A_cnt r : ℝ)
          + m.rate * Real.exp m.clockTolerance * L_init) := by
    rw [sum_nat_ennreal_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ((sum_missedAt_le_of_muted hw hd plays r N hu0 hu1 hL0
      (fun j k x y hjk _ hx hy => hmono r j k x y hjk hx hy)
      (fun k _ x y hx hy => hstep r k x y hx hy)
      (fun k _ x hx => hcausal r k x hx)
      (fun k x _ hx hno => hinit r k x hx hno)).trans (add_le_add (add_le_add ?_ ?_) le_rfl))
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM r) (by positivity)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA r) hAu0
  have hdisc : ∑ k ∈ Finset.range N, (discontinuityAt (plays r) k : ℝ≥0∞)
      ≤ ENNReal.ofReal ((M_cnt r : ℝ) + 1) := by
    rw [← Nat.Ico_zero_eq_range]
    exact sum_discontinuityAt_ennreal_le (plays r) 0 N (M_cnt r)
      (fun k _ x y hx hy => hcont r k x y hx hy) (by rw [Nat.Ico_zero_eq_range]; exact hM r)
  have hMnn : 0 ≤ 2 * (Real.exp (2 * m.clockTolerance) + 1) * (M_cnt r : ℝ)
      + (Real.exp (2 * m.clockTolerance) - 1 + u) * (A_cnt r : ℝ)
      + m.rate * Real.exp m.clockTolerance * L_init := by
    have := (Real.exp_pos (2 * m.clockTolerance)).le
    have := mul_nonneg hG0 hL0
    positivity
  exact weighted_three_ofReal_le c (by positivity) hMnn (by positivity)
    hrough hmiss hdisc (by ring)

/-- **Aligned-window combined output-accrued bound**
(`alignedOutputAccrued_le_of_muted_and_unclamped`): bounds `alignedOutputAccrued w plays c t₀ t`
over any session window `[t₀, t₀ + t)` directly in terms of per-speaker muted, bad, and good
unclamped LQR counts inside `[t₀, t₀ + t)`, plus the single boundary-resume term
`windowFirstMiss`. Connects directly into `CostDecompV2.alignedRestartExpectedCost_le_of_epoch_avg`
and `CostDecompV2.expectedCost_le_of_epoch_avg`. -/
theorem alignedOutputAccrued_le_of_muted_and_unclamped (hR : 0 < R) (hw : Devices m f d w)
    (hd : d.Regular f) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (Good : Fin R → ℕ → Prop) [∀ r, DecidablePred (Good r)]
    {u Δ_good ΔL : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hΔL : 0 ≤ ΔL)
    (hmono : ∀ r j k x y, j < k → plays r j = some x → plays r k = some y → x ≤ y)
    (hstep : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y → |y - x - 1| ≤ u)
    (hdrop : ∀ r j k x y, j + 1 < k → plays r j = some x → plays r k = some y →
      (∀ i, j < i → i < k → plays r i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ ΔL)
    (hgood : ∀ r k, Good r k →
      w.roughnessCost plays r k ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good))
    (t₀ t : Time)
    {M_cnt B_cnt G_cnt W_cnt : Fin R → ℕ}
    (hM : ∀ r, ((Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter fun k => plays r k = none).card ≤ M_cnt r)
    (hB : ∀ r, ((Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter
      fun k => ¬ Good r k ∧ (plays r k).isSome).card ≤ B_cnt r)
    (hG : ∀ r, ((Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter (Good r)).card ≤ G_cnt r)
    (hW : ∀ r, windowFirstMiss (plays r) (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t)) ≤ W_cnt r) :
    alignedOutputAccrued w plays c t₀ t
      ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
          (((c.missed : ℝ) * (2 * Real.exp (2 * m.clockTolerance)
                + m.rate * Real.exp m.clockTolerance * ΔL)
              + (c.discontinuities : ℝ)) * (M_cnt r : ℝ)
            + (c.roughness : ℝ) * badSampleRoughness m u * (B_cnt r : ℝ)
            + (c.roughness : ℝ) * sampleRoughnessOfPaceChange m u Δ_good * (G_cnt r : ℝ)
            + (c.missed : ℝ) * (W_cnt r : ℝ)
            + (c.discontinuities : ℝ))) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hcont : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y → x < y ∧ y < x + 2 :=
    fun r k x y hx hy =>
      ⟨by linarith [(abs_le.1 (hstep r k x y hx hy)).1],
       by linarith [(abs_le.1 (hstep r k x y hx hy)).2]⟩
  have hr_good0 := sampleRoughnessOfPaceChange_nonneg m u Δ_good
  have hr_bad0 := badSampleRoughness_nonneg m u
  have hmiss_coef0 : 0 ≤ Real.exp (2 * m.clockTolerance)
      + m.rate * Real.exp m.clockTolerance * ΔL := by
    have := m.rate_pos.le; have := (Real.exp_pos (2 * m.clockTolerance)).le
    have := (Real.exp_pos m.clockTolerance).le; positivity
  have hmc0 : 0 ≤ 2 * Real.exp (2 * m.clockTolerance)
      + m.rate * Real.exp m.clockTolerance * ΔL := by
    have := (Real.exp_pos (2 * m.clockTolerance)).le; linarith
  unfold alignedOutputAccrued World.accruedOutputs World.outputsFrom
  simp_rw [tsum_out_Ico_eq_sum_Ico hw hd]
  rw [weighted_fin_avg_merge, ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le),
    ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun r _ => by
      have := c.missed.coe_nonneg; have := c.discontinuities.coe_nonneg
      have := c.roughness.coe_nonneg; positivity]
  gcongr with r
  set a := outIndexBefore hw hd r t₀
  set b := outIndexBefore hw hd r (t₀ + t)
  have hrough := sum_roughnessCost_le_of_counts hw hd plays r (Finset.Ico a b) (Good r)
    hu0 hu1 (hstep r) (hgood r) (hG r) (hB r)
  have hmiss : ∑ k ∈ Finset.Ico a b, (missedAt (plays r) k : ℝ≥0∞)
      ≤ ENNReal.ofReal ((2 * Real.exp (2 * m.clockTolerance)
            + m.rate * Real.exp m.clockTolerance * ΔL) * (M_cnt r : ℝ)
          + (W_cnt r : ℝ)) := by
    rw [sum_nat_ennreal_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := sum_missedAt_Ico_le_of_muted_latency hw hd plays r a b hΔL
      (fun j k x y _ hjk _ hx hy => hmono r j k x y hjk hx hy)
      (fun k _ _ x y hx hy => hcont r k x y hx hy)
      (fun j k x y _ hjk _ hx hy hn => hdrop r j k x y hjk hx hy hn)
    have hrc_le : (((Finset.Ico a b).filter fun k =>
          a < k ∧ (plays r k).isSome ∧ plays r (k - 1) = none).card : ℝ)
        ≤ (((Finset.Ico a b).filter fun k => plays r k = none).card : ℝ) := by
      exact_mod_cast card_resumes_le_card_muted (plays r) a b
    have hM' : (((Finset.Ico a b).filter fun k => plays r k = none).card : ℝ) ≤ (M_cnt r : ℝ) := by
      exact_mod_cast hM r
    have hW' : (windowFirstMiss (plays r) a b : ℝ) ≤ (W_cnt r : ℝ) := by exact_mod_cast hW r
    have h1 := mul_le_mul_of_nonneg_left hM' (Real.exp_pos (2 * m.clockTolerance)).le
    have h2 := mul_le_mul_of_nonneg_left (hrc_le.trans hM') hmiss_coef0
    linarith
  have hdisc : ∑ k ∈ Finset.Ico a b, (discontinuityAt (plays r) k : ℝ≥0∞)
      ≤ ENNReal.ofReal ((M_cnt r : ℝ) + 1) :=
    sum_discontinuityAt_ennreal_le (plays r) a b (M_cnt r)
      (fun k _ x y hx hy => hcont r k x y hx hy) (hM r)
  exact weighted_three_ofReal_le c (by positivity) (by positivity) (by positivity)
    hrough hmiss hdisc (by ring)

end TightRoughnessAndOutput

end Unisono.Solutions.Adaptive
