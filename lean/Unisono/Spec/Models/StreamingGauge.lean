/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingShift
public import Unisono.Spec.Topologies

/-!
# Exact gauge invariance on `Draw H R` in `StreamingWorld`

For any per-host time shift `Δ : H → ℝ` fixing the sender (`Δ m.sender = 0`),
`Draw.gaugeShift m f Δ` shifts:
* every link split `split i j` by `+(Δ j - Δ i) / f.roundTrip i j`,
* every host clock offset `offset h` by `+∫_0^{-Δ h} exp(logRateAt f h u) du`,
* every time-indexed process associated with host `h` by `-Δ h` (via `Draw.shiftBy`),

while preserving all round-trip times, clock readings as functions of local
device events, reported device timestamps, and local message arrival order.

Main theorems:
* `Draw.Regular.gaugeShift`: `gaugeShift` preserves regularity whenever the
  shifted splits stay in `(0, 1)`.
* `builds_gaugeShift` / `drawWorld_gaugeShift`: the world built from
  `d.gaugeShift m f Δ` is literally `(drawWorld m f hex d hr).shiftHosts Δ hnet`
  (whenever `d.jitterCount i j (-Δ i) ∈ ℤ`, which holds a.s. for every fixed `Δ`).
* `Solution.plays_gaugeShift_eq`: EVERY causal solution `σ` (star OR peer!)
  produces the exact same `plays` in `d` and `d.gaugeShift m f Δ`.
* `offsetShift_abs_le`: the offset shift is deterministically bounded by
  `Real.exp m.clockTolerance * |Δ h|`, independent of `d.offset`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## Gauge transformation on `Draw H R` -/

/-- The deterministic shift applied to host `h`'s clock offset under a gauge
shift `Δ`, depending only on host `h`'s clock rate (and NOT on `d.offset`). -/
def Draw.offsetShift {m : Told H R} (d : Draw H R) (f : Member m) (h : H) (Δh : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(-Δh), Real.exp (d.logRateAt f h u)

/-- Exact gauge transformation of a draw `d` by per-host timeline shifts `Δ`. -/
def Draw.gaugeShift (m : Told H R) (f : Member m) (Δ : H → ℝ) (d : Draw H R) : Draw H R :=
  let d₁ := d.shiftBy m (fun h => -Δ h)
  { d₁ with
    split := fun i j => d.split i j + (Δ j - Δ i) / f.roundTrip i j
    offset := fun h => d.offset h + d.offsetShift f h (Δ h) }

/-! ## Deterministic bound on `offsetShift` -/

theorem Draw.offsetShift_abs_le {m : Told H R} {f : Member m} {d : Draw H R}
    (hr : d.Regular f) (h : H) (Δh : ℝ) :
    |d.offsetShift f h Δh| ≤ Real.exp m.clockTolerance * |Δh| := by
  unfold Draw.offsetShift
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) (-Δh),
      ‖Real.exp (d.logRateAt f h u)‖ ≤ Real.exp m.clockTolerance := by
    intro u _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hr.abs_logRateAt_le h u))
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => Real.exp (d.logRateAt f h u)) hbound
  rw [Real.norm_eq_abs, sub_zero, abs_neg] at h1
  exact h1

theorem Draw.offsetShift_zero {m : Told H R} (d : Draw H R) (f : Member m) (h : H) :
    d.offsetShift f h 0 = 0 := by
  simp [Draw.offsetShift]

/-! ## Shifting `backlog`, `logRateAt`, `reading`, `deviceReading`, and `jitter` -/

theorem backlog_shift_sub (X : Time → ℝ) (c t : Time) :
    GenerativeWorld.backlog (fun u => X (u + -c) - X (-c)) (t + c)
      = GenerativeWorld.backlog X t := by
  unfold GenerativeWorld.backlog
  congr 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s - c, by linarith, ?_⟩
    dsimp only
    have h1 : t + c + -c = t := by ring
    have h2 : s + -c = s - c := by ring
    rw [h1, h2]; ring
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s + c, by linarith, ?_⟩
    dsimp only
    have h1 : t + c + -c = t := by ring
    have h2 : s + c + -c = s := by ring
    rw [h1, h2]; ring

theorem bddAbove_backlog_shift_sub {X : Time → ℝ} {c t : Time}
    (h : BddAbove {x | ∃ s ≤ t - c, x = X (t - c) - X s - (t - c - s)}) :
    BddAbove {x | ∃ s ≤ t, x = (X (t + -c) - X (-c)) - (X (s + -c) - X (-c)) - (t - s)} := by
  have heq : {x | ∃ s ≤ t, x = (X (t + -c) - X (-c)) - (X (s + -c) - X (-c)) - (t - s)}
      = {x | ∃ s ≤ t - c, x = X (t - c) - X s - (t - c - s)} := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s - c, by linarith, ?_⟩
      have h1 : t + -c = t - c := by ring
      have h2 : s + -c = s - c := by ring
      rw [h1, h2]; ring
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s + c, by linarith, ?_⟩
      have h1 : t + -c = t - c := by ring
      have h2 : s + c + -c = s := by ring
      rw [h1, h2]; ring
  rw [heq]
  exact h

theorem Draw.logRateAt_gaugeShift {m : Told H R} (f : Member m) (Δ : H → ℝ)
    (d : Draw H R) (h : H) (t : Time) :
    (d.gaugeShift m f Δ).logRateAt f h t = d.logRateAt f h (t - Δ h) := by
  unfold Draw.logRateAt Draw.gaugeShift Draw.shiftBy Draw.shiftIndep Draw.shiftJitterLevels
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := smoothBand_shift (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) (-Δ h) t
  rw [show t + -Δ h = t - Δ h by ring] at h1
  exact h1

theorem Draw.deviceLogRateAt_gaugeShift {m : Told H R} (f : Member m) (Δ : H → ℝ)
    (d : Draw H R) (x : Option (Fin R)) (t : Time) :
    (d.gaugeShift m f Δ).deviceLogRateAt f x t = d.deviceLogRateAt f x (t - Δ (m.deviceHost x)) := by
  unfold Draw.deviceLogRateAt Draw.gaugeShift Draw.shiftBy Draw.shiftIndep Draw.shiftJitterLevels
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := smoothBand_shift (f.deviceWanderSize x k) (f.deviceWanderTime x k)
    (d.deviceWander x k) (-Δ (m.deviceHost x)) t
  rw [show t + -Δ (m.deviceHost x) = t - Δ (m.deviceHost x) by ring] at h1
  exact h1

theorem Draw.reading_gaugeShift {m : Told H R} {f : Member m} {d : Draw H R}
    (hr : d.Regular f) (Δ : H → ℝ) (h : H) (t : Time) :
    (d.gaugeShift m f Δ).reading f h t = d.reading f h (t - Δ h) := by
  unfold Draw.reading
  have hcomp : (fun x => Real.exp ((d.gaugeShift m f Δ).logRateAt f h x))
      = fun x => Real.exp (d.logRateAt f h (x - Δ h)) :=
    funext fun x => congrArg Real.exp (d.logRateAt_gaugeShift f Δ h x)
  rw [hcomp]
  have hsub := intervalIntegral.integral_comp_sub_right
    (f := fun u => Real.exp (d.logRateAt f h u)) (a := (0 : ℝ)) (b := t) (d := Δ h)
  rw [zero_sub] at hsub
  rw [hsub]
  have hcont : Continuous fun u => Real.exp (d.logRateAt f h u) :=
    Real.continuous_exp.comp (hr.clock_continuous h)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := -Δ h) (c := t - Δ h)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  dsimp only [Draw.gaugeShift, Draw.offsetShift]
  linarith

theorem Draw.deviceReading_sub_gaugeShift {m : Told H R} {f : Member m} {d : Draw H R}
    (hr : d.Regular f) (Δ : H → ℝ) (x : Option (Fin R)) (t₁ t₂ : Time) :
    (d.gaugeShift m f Δ).deviceReading f x (t₂ + Δ (m.deviceHost x))
      - (d.gaugeShift m f Δ).deviceReading f x (t₁ + Δ (m.deviceHost x))
      = d.deviceReading f x t₂ - d.deviceReading f x t₁ := by
  unfold Draw.deviceReading
  have hcomp : (fun y => Real.exp ((d.gaugeShift m f Δ).deviceLogRateAt f x y))
      = fun y => Real.exp (d.deviceLogRateAt f x (y - Δ (m.deviceHost x))) :=
    funext fun y => congrArg Real.exp (d.deviceLogRateAt_gaugeShift f Δ x y)
  rw [hcomp]
  have hcont : Continuous fun u => Real.exp (d.deviceLogRateAt f x u) :=
    Real.continuous_exp.comp (hr.device_continuous x)
  have hcont_shift : Continuous fun u => Real.exp (d.deviceLogRateAt f x (u - Δ (m.deviceHost x))) :=
    hcont.comp (continuous_id.sub continuous_const)
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := t₁ + Δ (m.deviceHost x)) (c := t₂ + Δ (m.deviceHost x))
    (hcont_shift.intervalIntegrable _ _) (hcont_shift.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := t₁) (c := t₂)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hsub := intervalIntegral.integral_comp_sub_right
    (f := fun u => Real.exp (d.deviceLogRateAt f x u))
    (a := t₁ + Δ (m.deviceHost x)) (b := t₂ + Δ (m.deviceHost x)) (d := Δ (m.deviceHost x))
  simp only [add_sub_cancel_right] at hsub
  linarith

theorem Draw.jitter_gaugeShift {m : Told H R} (f : Member m) (Δ : H → ℝ) (d : Draw H R)
    {i j : H} (hint : ∃ k : ℤ, d.jitterCount i j (-Δ i) = (k : ℝ)) (u : Time) :
    (d.gaugeShift m f Δ).jitter i j (u + Δ i) = d.jitter i j u := by
  obtain ⟨k, hk⟩ := hint
  unfold Draw.jitter redrawn Draw.gaugeShift Draw.shiftBy Draw.shiftIndep
    Draw.shiftJitterLevels
  dsimp only
  have hu : u + Δ i + -Δ i = u := by ring
  rw [hu, hk, Int.floor_sub_intCast, Int.floor_intCast, sub_add_cancel]

theorem Draw.txJitter_gaugeShift {m : Told H R} (f : Member m) (Δ : H → ℝ) (d : Draw H R)
    {i : H} (hint : ∃ k : ℤ, d.txJitterCount i (-Δ i) = (k : ℝ)) (u : Time) :
    (d.gaugeShift m f Δ).txJitter i (u + Δ i) = d.txJitter i u := by
  obtain ⟨k, hk⟩ := hint
  unfold Draw.txJitter redrawn Draw.gaugeShift Draw.shiftBy Draw.shiftIndep
    Draw.shiftJitterLevels
  dsimp only
  have hu : u + Δ i + -Δ i = u := by ring
  rw [hu, hk, Int.floor_sub_intCast, Int.floor_intCast, sub_add_cancel]

theorem Draw.rxJitter_gaugeShift {m : Told H R} (f : Member m) (Δ : H → ℝ) (d : Draw H R)
    {j : H} (hint : ∃ k : ℤ, d.rxJitterCount j (-Δ j) = (k : ℝ)) (u : Time) :
    (d.gaugeShift m f Δ).rxJitter j (u + Δ j) = d.rxJitter j u := by
  obtain ⟨k, hk⟩ := hint
  unfold Draw.rxJitter redrawn Draw.gaugeShift Draw.shiftBy Draw.shiftIndep
    Draw.shiftJitterLevels
  dsimp only
  have hu : u + Δ j + -Δ j = u := by ring
  rw [hu, hk, Int.floor_sub_intCast, Int.floor_intCast, sub_add_cancel]

/-! ## Regularity of `gaugeShift` -/

private theorem tame_shift_sub {X : Time → ℝ} (ht : GenerativeWorld.Tame X)
    (hmono : Monotone X) (c : Time) :
    GenerativeWorld.Tame (fun u => X (u + c) - X c) := by
  obtain ⟨B, hB⟩ := ht
  refine ⟨⌈max 0 (X c - X 0)⌉₊ + B + ⌈max 0 (-c)⌉₊, fun n => ?_⟩
  set k := ⌈max 0 (-c)⌉₊
  have hk : -c ≤ (k : ℝ) := (le_max_right 0 (-c)).trans (Nat.le_ceil _)
  have hm : -(↑(n + k) : ℝ) ≤ -(n : ℝ) + c := by push_cast; linarith
  have hXm : X (-(↑(n + k) : ℝ)) ≤ X (-(n : ℝ) + c) := hmono hm
  have hBn := hB (n + k)
  have hXc : X c - X 0 ≤ (⌈max 0 (X c - X 0)⌉₊ : ℝ) :=
    (le_max_right 0 _).trans (Nat.le_ceil _)
  have hsub : (X (0 + c) - X c) - (X (-(n : ℝ) + c) - X c) - (n : ℝ)
      = (X c - X 0) + (X 0 - X (-(↑(n + k) : ℝ)) - ↑(n + k))
        + (X (-(↑(n + k) : ℝ)) - X (-(n : ℝ) + c)) + (k : ℝ) := by
    rw [zero_add]; push_cast; ring
  rw [hsub]
  push_cast at hXm hBn ⊢
  linarith

theorem Draw.Regular.gaugeShift {m : Told H R} {f : Member m} {d : Draw H R}
    (hr : d.Regular f) (Δ : H → ℝ)
    (hsplit : ∀ i j, d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1) :
    (d.gaugeShift m f Δ).Regular f where
  split_mem i j := hsplit i j
  logRate_mem h := hr.logRate_mem h
  wander_continuous h k :=
    (hr.wander_continuous h k).comp (continuous_id.add continuous_const)
  deviceLogRate_mem x := hr.deviceLogRate_mem x
  deviceWander_continuous x k :=
    (hr.deviceWander_continuous x k).comp (continuous_id.add continuous_const)
  deviceJitter_nonneg x b := hr.deviceJitter_nonneg x b
  jitter_nonneg i j n := hr.jitter_nonneg i j _
  txJitter_nonneg h n := hr.txJitter_nonneg h _
  rxJitter_nonneg h n := hr.rxJitter_nonneg h _
  pktJitter_nonneg i j q := hr.pktJitter_nonneg i j q
  linkPaused_monotone i j a b hab := by
    dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
    exact sub_le_sub_right (hr.linkPaused_monotone i j (by linarith)) _
  linkPaused_tame i j := tame_shift_sub (hr.linkPaused_tame i j) (hr.linkPaused_monotone i j) (-Δ i)
  hostPaused_monotone h a b hab := by
    dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
    exact sub_le_sub_right (hr.hostPaused_monotone h (by linarith)) _
  hostPaused_tame h := tame_shift_sub (hr.hostPaused_tame h) (hr.hostPaused_monotone h) (-Δ h)

/-! ## `drawWorld` commutes with `gaugeShift` and `World.shiftHosts` -/

theorem hnet_of_gaugeShift {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hr : d.Regular f) (Δ : H → ℝ)
    (hsplit : ∀ i j, 0 < d.split i j + (Δ j - Δ i) / f.roundTrip i j) :
    ∀ i j s q a, (drawWorld m f hex d hr).network.deliver i j s q = some a →
      s + Δ i < (drawWorld m f hex d hr).network.reach i j s q + Δ j := by
  intro i j s q a _
  have hB := drawWorld_builds m f hex d hr
  rw [hB.reach]
  have hrx : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j s q) := hr.rxJitter_nonneg j _
  unfold Draw.reaches Draw.arrivesAtRx Draw.released Draw.leaves at hrx ⊢
  have hb1 : 0 ≤ GenerativeWorld.backlog (d.hostPaused i) s := backlog_nonneg _ _
  have hb2 : 0 ≤ GenerativeWorld.backlog (d.linkPaused i j)
      (s + GenerativeWorld.backlog (d.hostPaused i) s) := backlog_nonneg _ _
  have hj : 0 ≤ d.jitter i j
      (s + GenerativeWorld.backlog (d.hostPaused i) s
        + GenerativeWorld.backlog (d.linkPaused i j)
            (s + GenerativeWorld.backlog (d.hostPaused i) s)) := hr.jitter_nonneg i j _
  have hsb : 0 ≤ f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i)
      (s + GenerativeWorld.backlog (d.hostPaused i) s) :=
    mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
  have hchb : 0 ≤ f.channelCoupling i j * GenerativeWorld.backlog d.channelStorm
      (d.channelTime f i s) :=
    mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
  have hjs : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i)
          (s + GenerativeWorld.backlog (d.hostPaused i) s)
        then f.stormJitterFactor i j else 0)
      + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0))
      * d.jitter i j
          (s + GenerativeWorld.backlog (d.hostPaused i) s
            + GenerativeWorld.backlog (d.linkPaused i j)
                (s + GenerativeWorld.backlog (d.hostPaused i) s)) := by
    refine mul_nonneg ?_ hj
    have hsf : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm i)
          (s + GenerativeWorld.backlog (d.hostPaused i) s)
        then f.stormJitterFactor i j else 0 := by
      split_ifs
      · exact f.stormJitterFactor_nonneg i j
      · exact le_rfl
    have hcf : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0 := by
      split_ifs
      · exact f.channelJitterFactor_nonneg i j
      · exact le_rfl
    linarith
  have htx : 0 ≤ d.txJitter i (s + GenerativeWorld.backlog (d.hostPaused i) s) :=
    hr.txJitter_nonneg i _
  have hpkt : 0 ≤ d.pktJitter i j q := hr.pktJitter_nonneg i j q
  have hrt : 0 < f.roundTrip i j := f.roundTrip_pos i j
  have hsp : 0 < (d.split i j + (Δ j - Δ i) / f.roundTrip i j) * f.roundTrip i j :=
    mul_pos (hsplit i j) hrt
  have hsp' : (d.split i j + (Δ j - Δ i) / f.roundTrip i j) * f.roundTrip i j
      = d.split i j * f.roundTrip i j + (Δ j - Δ i) := by
    field_simp [hrt.ne']
  rw [hsp'] at hsp
  dsimp only at *
  linarith

/-- **The shifted world `(drawWorld m f hex d hr).shiftHosts Δ hnet` is built from
`d.gaugeShift m f Δ`.** -/
theorem builds_gaugeShift {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hr : d.Regular f) (Δ : H → ℝ) (hΔs : Δ m.sender = 0)
    (hsplit : ∀ i j, 0 < d.split i j + (Δ j - Δ i) / f.roundTrip i j)
    (hint : ∀ i j, ∃ k : ℤ, d.jitterCount i j (-Δ i) = (k : ℝ))
    (htxint : ∀ h, ∃ k : ℤ, d.txJitterCount h (-Δ h) = (k : ℝ))
    (hrxint : ∀ h, ∃ k : ℤ, d.rxJitterCount h (-Δ h) = (k : ℝ)) :
    Builds m f (d.gaugeShift m f Δ)
      ((drawWorld m f hex d hr).shiftHosts Δ (hnet_of_gaugeShift hex hr Δ hsplit)) := by
  set w := drawWorld m f hex d hr
  set d' := d.gaugeShift m f Δ
  have hB := drawWorld_builds m f hex d hr
  have hleaves : ∀ i s, d'.leaves i s = d.leaves i (s - Δ i) + Δ i := fun i s => by
    unfold Draw.leaves
    have h1 := backlog_shift_sub (d.hostPaused i) (Δ i) (s - Δ i)
    rw [sub_add_cancel] at h1
    change s + GenerativeWorld.backlog (fun u => d.hostPaused i (u + -Δ i) - d.hostPaused i (-Δ i)) s = _
    rw [h1]; ring
  have hrel : ∀ i j s, d'.released i j s = d.released i j (s - Δ i) + Δ i := fun i j s => by
    unfold Draw.released
    rw [hleaves i s]
    have h1 := backlog_shift_sub (d.linkPaused i j) (Δ i) (d.leaves i (s - Δ i))
    change d.leaves i (s - Δ i) + Δ i +
      GenerativeWorld.backlog (fun u => d.linkPaused i j (u + -Δ i) - d.linkPaused i j (-Δ i))
        (d.leaves i (s - Δ i) + Δ i) = _
    rw [h1]; ring
  have hstorm : ∀ i s,
      GenerativeWorld.backlog (d'.mediumStorm i) (d'.leaves i s)
        = GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i (s - Δ i)) := fun i s => by
    rw [hleaves i s]
    exact backlog_shift_sub (d.mediumStorm i) (Δ i) (d.leaves i (s - Δ i))
  have hsloss : ∀ i j s,
      GenerativeWorld.backlog (d'.stormLoss i j) (d'.leaves i s)
        = GenerativeWorld.backlog (d.stormLoss i j) (d.leaves i (s - Δ i)) := fun i j s => by
    rw [hleaves i s]
    exact backlog_shift_sub (d.stormLoss i j) (Δ i) (d.leaves i (s - Δ i))
  have hcht : ∀ i s, d'.channelTime f i s = d.channelTime f i (s - Δ i) + Δ m.sender :=
    fun i s => by
      unfold Draw.channelTime
      rw [hleaves i s]
      have hrt : f.roundTrip i m.sender ≠ 0 := (f.roundTrip_pos i m.sender).ne'
      dsimp only [d', Draw.gaugeShift]
      field_simp [hrt]
      ring
  have hchstorm : ∀ i s,
      GenerativeWorld.backlog d'.channelStorm (d'.channelTime f i s)
        = GenerativeWorld.backlog d.channelStorm (d.channelTime f i (s - Δ i)) := fun i s => by
    rw [hcht i s]
    exact backlog_shift_sub d.channelStorm (Δ m.sender) (d.channelTime f i (s - Δ i))
  have harrives : ∀ i j s q, d'.arrivesAtRx f i j s q = d.arrivesAtRx f i j (s - Δ i) q + Δ j :=
    fun i j s q => by
      unfold Draw.arrivesAtRx
      dsimp only
      rw [hstorm i s, hchstorm i s, hrel i j s, hleaves i s, d.jitter_gaugeShift f Δ (hint i j),
        d.txJitter_gaugeShift f Δ (htxint i)]
      have hpkt : d'.pktJitter i j q = d.pktJitter i j q := rfl
      rw [hpkt]
      have hrt : f.roundTrip i j ≠ 0 := (f.roundTrip_pos i j).ne'
      dsimp only [d', Draw.gaugeShift]
      field_simp [hrt]
      ring
  have hreaches : ∀ i j s q, d'.reaches f i j s q = d.reaches f i j (s - Δ i) q + Δ j :=
    fun i j s q => by
      unfold Draw.reaches
      rw [harrives i j s q, d.rxJitter_gaugeShift f Δ (hrxint j)]
      ring
  have hobs : ∀ i j s q, d'.observed f i j s q = d.observed f i j (s - Δ i) q + Δ j :=
    fun i j s q => by
      unfold Draw.observed
      rw [hreaches i j s q]
      have h1 := backlog_shift_sub (d.hostPaused j) (Δ j) (d.reaches f i j (s - Δ i) q)
      change d.reaches f i j (s - Δ i) q + Δ j +
        GenerativeWorld.backlog (fun u => d.hostPaused j (u + -Δ j) - d.hostPaused j (-Δ j))
          (d.reaches f i j (s - Δ i) q + Δ j) = _
      rw [h1]; ring
  have hlost : ∀ i j s q, d'.lost f i j s q ↔ d.lost f i j (s - Δ i) q := fun i j s q => by
    unfold Draw.lost
    rw [hstorm i s, hchstorm i s, hsloss i j s, hrel i j s]
    have h1 := backlog_shift_sub (d.outage i j) (Δ i) (d.released i j (s - Δ i))
    have h2 : d'.dropped i j q = d.dropped i j q := rfl
    rw [h2]
    change 0 < GenerativeWorld.backlog (fun u => d.outage i j (u + -Δ i) - d.outage i j (-Δ i))
        (d.released i j (s - Δ i) + Δ i) ∨ _ ↔ _
    rw [h1]
  refine
    { rate_eq := hB.rate_eq
      sender_eq := hB.sender_eq
      host_eq := hB.host_eq
      clock := fun h t => by
        change (w.clock h).read (t - Δ h) = d'.reading f h t
        rw [hB.clock h (t - Δ h), d.reading_gaugeShift hr Δ h t]
      capture_start := by
        change (w.clock w.sender).read (w.source.capture 0 - Δ w.sender) = f.captureStart
        rw [hB.sender_eq, hΔs, sub_zero, ← hB.sender_eq]
        exact hB.capture_start
      capture := fun n => by
        have hdh : m.deviceHost none = m.sender := rfl
        have h1 := d.deviceReading_sub_gaugeShift hr Δ none (w.source.capture 0) (w.source.capture n)
        rw [hdh, hΔs, add_zero, add_zero] at h1
        change d'.deviceReading f none (w.source.capture n)
          - d'.deviceReading f none (w.source.capture 0) = (n : ℝ) / m.rate
        rw [h1]
        exact hB.capture n
      capture_first := hB.capture_first
      capture_handed := fun b => by
        have h1 := hB.capture_handed b
        set q := fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
          + d.deviceJitter none b') b
        have hbl : GenerativeWorld.backlog (d'.hostPaused w.sender) q
            = GenerativeWorld.backlog (d.hostPaused w.sender) q := by
          have h0 := backlog_shift_sub (d.hostPaused w.sender) (Δ w.sender) q
          rw [hB.sender_eq, hΔs, add_zero] at h0
          change GenerativeWorld.backlog
              (fun u => d.hostPaused w.sender (u + -Δ w.sender) - d.hostPaused w.sender (-Δ w.sender)) q
            = GenerativeWorld.backlog (d.hostPaused w.sender) q
          rw [hB.sender_eq, hΔs]
          exact h0
        change w.source.handed b = q + GenerativeWorld.backlog (d'.hostPaused w.sender) q
        rw [hbl]
        exact h1
      capture_reported := fun b => by
        set q := fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
          + d.deviceJitter none b') b
        have hbl : GenerativeWorld.backlog (d'.hostPaused w.sender) q
            = GenerativeWorld.backlog (d.hostPaused w.sender) q := by
          have h0 := backlog_shift_sub (d.hostPaused w.sender) (Δ w.sender) q
          rw [hB.sender_eq, hΔs, add_zero] at h0
          change GenerativeWorld.backlog
              (fun u => d.hostPaused w.sender (u + -Δ w.sender)
                - d.hostPaused w.sender (-Δ w.sender)) q
            = GenerativeWorld.backlog (d.hostPaused w.sender) q
          rw [hB.sender_eq, hΔs]
          exact h0
        have hre : d'.totalReportError none b (w.source.capture (w.source.first b))
            = d.totalReportError none b (w.source.capture (w.source.first b)) := by
          unfold Draw.totalReportError
          dsimp only [d', Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels,
            Told.deviceHost]
          rw [hΔs, neg_zero, add_zero]
        change w.source.reported b
          = (w.clock w.sender).read (w.source.capture (w.source.first b) - Δ w.sender)
            + d'.totalReportError none b (w.source.capture (w.source.first b))
            + f.pauseReportBias none * GenerativeWorld.backlog (d'.hostPaused w.sender) q
        rw [hB.sender_eq, hΔs, sub_zero, ← hB.sender_eq, hre, hbl]
        exact hB.capture_reported b
      capture_kept := hB.capture_kept
      speaker_start := fun r => by
        change (w.clock (w.host r)).read ((w.speaker r).out 0 + Δ (w.host r) - Δ (w.host r))
          = f.speakerStart (m.device r)
        rw [add_sub_cancel_right]
        exact hB.speaker_start r
      speaker_out := fun r k => by
        change d'.deviceReading f (some (m.device r)) ((w.speaker r).out k + Δ (w.host r))
          - d'.deviceReading f (some (m.device r)) ((w.speaker r).out 0 + Δ (w.host r))
          = (k : ℝ) / m.rate
        have h1 := d.deviceReading_sub_gaugeShift hr Δ (some (m.device r))
          ((w.speaker r).out 0) ((w.speaker r).out k)
        rw [m.deviceHost_some_device r, ← hB.host_eq] at h1
        rw [h1]
        exact hB.speaker_out r k
      speaker_first := hB.speaker_first
      speaker_asked := fun r b => by
        obtain ⟨ρ, hρ, hq⟩ := hB.speaker_asked r b
        refine ⟨fun b' => ρ b' + Δ (w.host r), fun b' hb' => ?_, ?_⟩
        · have h1 := d.deviceReading_sub_gaugeShift hr Δ (some (m.device r))
            (ρ b') ((w.speaker r).out ((w.speaker r).first b'))
          rw [m.deviceHost_some_device r, ← hB.host_eq] at h1
          change d'.deviceReading f (some (m.device r))
              ((w.speaker r).out ((w.speaker r).first b') + Δ (w.host r))
            - d'.deviceReading f (some (m.device r)) (ρ b' + Δ (w.host r)) = m.speakerLead r
          rw [h1]
          exact hρ b' hb'
        · dsimp only at hq ⊢
          have hfm : fifoMax (fun b' => ρ b' + Δ (w.host r) + d'.deviceJitter (some (m.device r)) b') b
              = fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b + Δ (w.host r) := by
            have heq : (fun b' => ρ b' + Δ (w.host r) + d'.deviceJitter (some (m.device r)) b')
                = fun b' => (ρ b' + d.deviceJitter (some (m.device r)) b') + Δ (w.host r) := by
              funext b'; dsimp only [d', Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep,
                Draw.shiftJitterLevels]; ring
            rw [heq, fifoMax_add_const]
          change (w.speaker r).asked b + Δ (w.host r) = _
          rw [hfm]
          have hbl := backlog_shift_sub (d.hostPaused (w.host r)) (Δ (w.host r))
            (fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b)
          change (w.speaker r).asked b + Δ (w.host r)
            = fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b + Δ (w.host r)
              + GenerativeWorld.backlog
                  (fun u => d.hostPaused (w.host r) (u + -Δ (w.host r))
                    - d.hostPaused (w.host r) (-Δ (w.host r)))
                  (fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b + Δ (w.host r))
          rw [hbl, hq]; ring
      speaker_reported := fun r b ρ' hρ' => by
        let ρ : ℕ → Time := fun b' => ρ' b' - Δ (w.host r)
        have hρ : ∀ b' ≤ b,
            d.deviceReading f (some (m.device r)) ((w.speaker r).out ((w.speaker r).first b'))
              - d.deviceReading f (some (m.device r)) (ρ b') = m.speakerLead r := fun b' hb' => by
          have h1 := d.deviceReading_sub_gaugeShift hr Δ (some (m.device r))
            (ρ b') ((w.speaker r).out ((w.speaker r).first b'))
          rw [m.deviceHost_some_device r, ← hB.host_eq] at h1
          have hρ'b : ρ b' + Δ (w.host r) = ρ' b' := sub_add_cancel _ _
          rw [hρ'b] at h1
          rw [← h1]
          exact hρ' b' hb'
        have hfm : fifoMax (fun b' => ρ' b' + d'.deviceJitter (some (m.device r)) b') b
            = fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
              + Δ (w.host r) := by
          have heq : (fun b' => ρ' b' + d'.deviceJitter (some (m.device r)) b')
              = fun b' => (ρ b' + d.deviceJitter (some (m.device r)) b') + Δ (w.host r) := by
            funext b'
            dsimp only [ρ, d', Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep,
              Draw.shiftJitterLevels]
            ring
          rw [heq, fifoMax_add_const]
        have hbl : GenerativeWorld.backlog (d'.hostPaused (w.host r))
              (fifoMax (fun b' => ρ' b' + d'.deviceJitter (some (m.device r)) b') b)
            = GenerativeWorld.backlog (d.hostPaused (w.host r))
                (fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b) := by
          rw [hfm]
          exact backlog_shift_sub (d.hostPaused (w.host r)) (Δ (w.host r))
            (fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b)
        have hre : d'.totalReportError (some (m.device r)) b
              ((w.speaker r).out ((w.speaker r).first b) + Δ (w.host r))
            = d.totalReportError (some (m.device r)) b
                ((w.speaker r).out ((w.speaker r).first b)) := by
          unfold Draw.totalReportError
          dsimp only [d', Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
          rw [m.deviceHost_some_device r, ← hB.host_eq]
          have harg : (w.speaker r).out ((w.speaker r).first b) + Δ (w.host r) + -Δ (w.host r)
              = (w.speaker r).out ((w.speaker r).first b) := by ring
          rw [harg]
        change (w.speaker r).reported b
          = (w.clock (w.host r)).read ((w.speaker r).out ((w.speaker r).first b) + Δ (w.host r)
              - Δ (w.host r))
            + d'.totalReportError (some (m.device r)) b
                ((w.speaker r).out ((w.speaker r).first b) + Δ (w.host r))
            + f.pauseReportBias (some (m.device r))
              * GenerativeWorld.backlog (d'.hostPaused (w.host r))
                  (fifoMax (fun b' => ρ' b' + d'.deviceJitter (some (m.device r)) b') b)
        rw [add_sub_cancel_right, hre, hbl]
        exact hB.speaker_reported r b ρ hρ
      target_eq := hB.target_eq
      deliver := fun i j s q => by
        change (w.network.deliver i j (s - Δ i) q).map (· + Δ j) = d'.delivery f i j s q
        rw [hB.deliver]
        unfold Draw.delivery
        by_cases hL : d.lost f i j (s - Δ i) q
        · have hL' : d'.lost f i j s q := (hlost i j s q).mpr hL
          simp [hL, hL']
        · have hL' : ¬ d'.lost f i j s q := mt (hlost i j s q).mp hL
          simp [hL, hL', hobs i j s q]
      reach := fun i j s q => by
        change w.network.reach i j (s - Δ i) q + Δ j = d'.reaches f i j s q
        rw [hB.reach, hreaches i j s q] }

/-- **Exact identity `drawWorld (d.gaugeShift Δ) = (drawWorld d).shiftHosts Δ`.** -/
theorem drawWorld_gaugeShift {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hr : d.Regular f) (Δ : H → ℝ) (hΔs : Δ m.sender = 0)
    (hsplit : ∀ i j, d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1)
    (hint : ∀ i j, ∃ k : ℤ, d.jitterCount i j (-Δ i) = (k : ℝ))
    (htxint : ∀ h, ∃ k : ℤ, d.txJitterCount h (-Δ h) = (k : ℝ))
    (hrxint : ∀ h, ∃ k : ℤ, d.rxJitterCount h (-Δ h) = (k : ℝ)) :
    drawWorld m f hex (d.gaugeShift m f Δ) (hr.gaugeShift Δ hsplit)
      = (drawWorld m f hex d hr).shiftHosts Δ
          (hnet_of_gaugeShift hex hr Δ fun i j => (hsplit i j).1) :=
  ((builds_gaugeShift hex hr Δ hΔs (fun i j => (hsplit i j).1) hint htxint hrxint).eq_drawWorld hex
    (hr.gaugeShift Δ hsplit)).symm

/-- **Every causal solution (star or peer!) plays identically in `d` and
`d.gaugeShift m f Δ`.** -/
theorem Solution.plays_gaugeShift_eq [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hr : d.Regular f) (lookahead : ℕ+) (Δ : H → ℝ) (hΔs : Δ m.sender = 0)
    (hsplit : ∀ i j, d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1)
    (hint : ∀ i j, ∃ k : ℤ, d.jitterCount i j (-Δ i) = (k : ℝ))
    (htxint : ∀ h, ∃ k : ℤ, d.txJitterCount h (-Δ h) = (k : ℝ))
    (hrxint : ∀ h, ∃ k : ℤ, d.rxJitterCount h (-Δ h) = (k : ℝ))
    (hprog₁ : ∀ T : Time, ∃ n, T < σ.eventTime (drawWorld m f hex d hr) lookahead n)
    (hprog₂ : ∀ T : Time, ∃ n, T < σ.eventTime
      (drawWorld m f hex (d.gaugeShift m f Δ) (hr.gaugeShift Δ hsplit)) lookahead n) :
    σ.plays (drawWorld m f hex (d.gaugeShift m f Δ) (hr.gaugeShift Δ hsplit)) lookahead
      = σ.plays (drawWorld m f hex d hr) lookahead := by
  have heq := drawWorld_gaugeShift hex hr Δ hΔs hsplit hint htxint hrxint
  rw [heq] at hprog₂ ⊢
  exact σ.plays_shiftHosts (drawWorld m f hex d hr) lookahead Δ
    (by rw [(drawWorld_builds m f hex d hr).sender_eq]; exact hΔs)
    (hnet_of_gaugeShift hex hr Δ fun i j => (hsplit i j).1) hprog₁ hprog₂

end Unisono.Spec.StreamingWorld
