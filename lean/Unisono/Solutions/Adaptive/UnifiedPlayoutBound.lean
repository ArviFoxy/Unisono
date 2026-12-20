/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorld
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

section DeviceGeometry

variable [DecidableEq H]

omit [DecidableEq H] in
private theorem devTimeOf_sub_bounds (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (t₀ : Time)
    {a b : ℝ} (hab : a ≤ b) :
    Real.exp (-maxClockLogRate) * (b - a)
      ≤ PathSample.devTimeOf θ ω dep x t₀ b - PathSample.devTimeOf θ ω dep x t₀ a
    ∧ PathSample.devTimeOf θ ω dep x t₀ b - PathSample.devTimeOf θ ω dep x t₀ a
      ≤ Real.exp maxClockLogRate * (b - a) := by
  set ℓ := PathSample.devLogRateAt θ ω dep x
  have hcont : Continuous ℓ := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hbdd : ∀ t, |ℓ t| ≤ maxClockLogRate := PathSample.abs_devLogRateAt_le θ ω dep x
  have htop := Streaming.clockAdvance_tendsto_atTop_of_bdd hcont hbdd
  have hbot := Streaming.clockAdvance_tendsto_atBot_of_bdd hcont hbdd
  have hsurj := clockAdvance_surjective hcont htop hbot
  set t₁ := PathSample.devTimeOf θ ω dep x t₀ a
  set t₂ := PathSample.devTimeOf θ ω dep x t₀ b
  have hca₁ : clockAdvance ℓ t₁ = clockAdvance ℓ t₀ + a :=
    clockAdvance_clockAdvanceTime hsurj _
  have hca₂ : clockAdvance ℓ t₂ = clockAdvance ℓ t₀ + b :=
    clockAdvance_clockAdvanceTime hsurj _
  have h12 : t₁ ≤ t₂ := by
    have hmono := (clockAdvanceTime_strictMono hcont hsurj).monotone
    exact hmono (by linarith)
  obtain ⟨hlo, hhi⟩ := Streaming.clockAdvance_sub_bounds hcont hbdd h12
  have hdiff : clockAdvance ℓ t₂ - clockAdvance ℓ t₁ = b - a := by
    rw [hca₁, hca₂]; ring
  rw [hdiff] at hlo hhi
  have hexp_pos : 0 < Real.exp maxClockLogRate := Real.exp_pos _
  have hexp_neg : 0 < Real.exp (-maxClockLogRate) := Real.exp_pos _
  have hmul_inv : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · have := mul_le_mul_of_nonneg_left hhi hexp_neg.le
    nlinarith [hmul_inv]
  · have := mul_le_mul_of_nonneg_left hlo hexp_pos.le
    nlinarith [hmul_inv]

/-- Universal physical capture-time interval bounds on `UnifiedWorld` (`±500 ppm` clamp). -/
theorem unifiedWorld_capture_sub_bounds (dep : Deployment H R) (p : UnifiedSpace H R)
    {m n : ℕ} (hmn : m ≤ n) :
    Real.exp (-maxClockLogRate) * (((n : ℝ) - (m : ℝ)) / dep.rate)
      ≤ (unifiedWorld dep p).source.capture n - (unifiedWorld dep p).source.capture m
    ∧ (unifiedWorld dep p).source.capture n - (unifiedWorld dep p).source.capture m
      ≤ Real.exp maxClockLogRate * (((n : ℝ) - (m : ℝ)) / dep.rate) := by
  have hle : (m : ℝ) / dep.rate ≤ (n : ℝ) / dep.rate :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) dep.rate_pos.le
  have h := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep none 0 hle
  change Real.exp (-maxClockLogRate) * (((n : ℝ) - (m : ℝ)) / dep.rate)
      ≤ PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0 ((n : ℝ) / dep.rate)
        - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0 ((m : ℝ) / dep.rate)
    ∧ PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0 ((n : ℝ) / dep.rate)
        - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0 ((m : ℝ) / dep.rate)
      ≤ Real.exp maxClockLogRate * (((n : ℝ) - (m : ℝ)) / dep.rate)
  rw [sub_div]
  exact h

/-- Universal physical playback-time interval bounds on `UnifiedWorld` (`±500 ppm` clamp). -/
theorem unifiedWorld_out_sub_bounds (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
    {j k : ℕ} (hjk : j ≤ k) :
    Real.exp (-maxClockLogRate) * (((k : ℝ) - (j : ℝ)) / dep.rate)
      ≤ ((unifiedWorld dep p).speaker r).out k - ((unifiedWorld dep p).speaker r).out j
    ∧ ((unifiedWorld dep p).speaker r).out k - ((unifiedWorld dep p).speaker r).out j
      ≤ Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate) := by
  have hle : (j : ℝ) / dep.rate ≤ (k : ℝ) / dep.rate :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) dep.rate_pos.le
  have h := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle
  change Real.exp (-maxClockLogRate) * (((k : ℝ) - (j : ℝ)) / dep.rate)
      ≤ PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
          (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((k : ℝ) / dep.rate)
        - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
          (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((j : ℝ) / dep.rate)
    ∧ PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
          (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((k : ℝ) / dep.rate)
        - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
          (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((j : ℝ) / dep.rate)
      ≤ Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate)
  rw [sub_div]
  exact h

/-- Frame `0` is captured at exact true time `0` on every outcome of `UnifiedWorld`. -/
theorem unifiedWorld_capture_zero (dep : Deployment H R) (p : UnifiedSpace H R) :
    (unifiedWorld dep p).source.capture 0 = 0 := by
  change PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0 ((0 : ℕ) / dep.rate)
    = 0
  simp only [Nat.cast_zero, zero_div, PathSample.devTimeOf, add_zero]
  set ℓ := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none
  have hcont : Continuous ℓ :=
    PathSample.continuous_devLogRateAt _ _ (extractRegular p.1 p.2) dep none
  exact clockAdvanceTime_clockAdvance hcont 0

/-- Output sample `0` leaves at `devStartTime` on every outcome of `UnifiedWorld`. -/
theorem unifiedWorld_out_zero (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R) :
    ((unifiedWorld dep p).speaker r).out 0 =
      PathSample.devStartTime (extractDyn p.2) (dep.device r) := by
  change PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
    (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((0 : ℕ) / dep.rate) = _
  simp only [Nat.cast_zero, zero_div, PathSample.devTimeOf, add_zero]
  set ℓ := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
  have hcont : Continuous ℓ :=
    PathSample.continuous_devLogRateAt _ _ (extractRegular p.1 p.2) dep (some (dep.device r))
  exact clockAdvanceTime_clockAdvance hcont _

/-- Piecewise-linear interpolated capture-time bounds for any `0 ≤ x ≤ y` on `UnifiedWorld`. -/
theorem unifiedWorld_captured_sub_bounds (dep : Deployment H R) (p : UnifiedSpace H R)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-maxClockLogRate) * ((y - x) / dep.rate)
      ≤ (unifiedWorld dep p).captured y - (unifiedWorld dep p).captured x
    ∧ (unifiedWorld dep p).captured y - (unifiedWorld dep p).captured x
      ≤ Real.exp maxClockLogRate * ((y - x) / dep.rate) := by
  set w := unifiedWorld dep p
  set lo := Real.exp (-maxClockLogRate) / dep.rate
  set hi := Real.exp maxClockLogRate / dep.rate
  have hstep : ∀ n : ℕ, lo ≤ w.source.capture (n + 1) - w.source.capture n
      ∧ w.source.capture (n + 1) - w.source.capture n ≤ hi := fun n => by
    have h := unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)
    have h1 : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    rw [h1, mul_one_div, mul_one_div] at h
    exact h
  have hnat : ∀ a b : ℕ, a ≤ b →
      lo * ((b : ℝ) - (a : ℝ)) ≤ w.source.capture b - w.source.capture a
      ∧ w.source.capture b - w.source.capture a ≤ hi * ((b : ℝ) - (a : ℝ)) := fun a b hab => by
    have h := unifiedWorld_capture_sub_bounds dep p hab
    have hlo' : lo * ((b : ℝ) - (a : ℝ))
        = Real.exp (-maxClockLogRate) * (((b : ℝ) - (a : ℝ)) / dep.rate) := by
      dsimp only [lo]; ring
    have hhi' : hi * ((b : ℝ) - (a : ℝ))
        = Real.exp maxClockLogRate * (((b : ℝ) - (a : ℝ)) / dep.rate) := by
      dsimp only [hi]; ring
    rw [hlo', hhi']; exact h
  have hcap_eq : ∀ z : ℝ, 0 ≤ z →
      w.captured z = w.source.capture ⌊z⌋₊
        + (z - (⌊z⌋₊ : ℝ)) * (w.source.capture (⌊z⌋₊ + 1) - w.source.capture ⌊z⌋₊) :=
    fun _ _ => rfl
  have hy : 0 ≤ y := hx.trans hxy
  rw [hcap_eq x hx, hcap_eq y hy]
  set nx := ⌊x⌋₊
  set ny := ⌊y⌋₊
  have hnx_le : (nx : ℝ) ≤ x := Nat.floor_le hx
  have hnx_lt : x < (nx : ℝ) + 1 := Nat.lt_floor_add_one x
  have hny_le : (ny : ℝ) ≤ y := Nat.floor_le hy
  have hny_lt : y < (ny : ℝ) + 1 := Nat.lt_floor_add_one y
  have hfx0 : 0 ≤ x - (nx : ℝ) := by linarith
  have hfx1 : 0 ≤ (nx : ℝ) + 1 - x := by linarith
  have hfy0 : 0 ≤ y - (ny : ℝ) := by linarith
  have hnxy : nx ≤ ny := Nat.floor_mono hxy
  rcases eq_or_lt_of_le hnxy with heq | hlt
  · rw [heq]
    have hs := hstep ny
    have hrew : (w.source.capture ny + (y - (ny : ℝ))
          * (w.source.capture (ny + 1) - w.source.capture ny))
        - (w.source.capture ny + (x - (ny : ℝ))
          * (w.source.capture (ny + 1) - w.source.capture ny))
        = (y - x) * (w.source.capture (ny + 1) - w.source.capture ny) := by ring
    rw [hrew]
    constructor
    · calc Real.exp (-maxClockLogRate) * ((y - x) / dep.rate)
          = (y - x) * lo := by dsimp only [lo]; ring
        _ ≤ (y - x) * (w.source.capture (ny + 1) - w.source.capture ny) :=
            mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr hxy)
    · calc (y - x) * (w.source.capture (ny + 1) - w.source.capture ny)
          ≤ (y - x) * hi := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hxy)
        _ = Real.exp maxClockLogRate * ((y - x) / dep.rate) := by dsimp only [hi]; ring
  · have hnx1_le : nx + 1 ≤ ny := hlt
    have hmid := hnat (nx + 1) ny hnx1_le
    have hsx := hstep nx
    have hsy := hstep ny
    have hrew : (w.source.capture ny + (y - (ny : ℝ))
          * (w.source.capture (ny + 1) - w.source.capture ny))
        - (w.source.capture nx + (x - (nx : ℝ))
          * (w.source.capture (nx + 1) - w.source.capture nx))
        = ((nx : ℝ) + 1 - x) * (w.source.capture (nx + 1) - w.source.capture nx)
          + (w.source.capture ny - w.source.capture (nx + 1))
          + (y - (ny : ℝ)) * (w.source.capture (ny + 1) - w.source.capture ny) := by ring
    rw [hrew]
    have h1lo : lo * ((nx : ℝ) + 1 - x)
        ≤ ((nx : ℝ) + 1 - x) * (w.source.capture (nx + 1) - w.source.capture nx) := by
      nlinarith [hsx.1, hfx1]
    have h1hi : ((nx : ℝ) + 1 - x) * (w.source.capture (nx + 1) - w.source.capture nx)
        ≤ hi * ((nx : ℝ) + 1 - x) := by nlinarith [hsx.2, hfx1]
    have h3lo : lo * (y - (ny : ℝ))
        ≤ (y - (ny : ℝ)) * (w.source.capture (ny + 1) - w.source.capture ny) := by
      nlinarith [hsy.1, hfy0]
    have h3hi : (y - (ny : ℝ)) * (w.source.capture (ny + 1) - w.source.capture ny)
        ≤ hi * (y - (ny : ℝ)) := by nlinarith [hsy.2, hfy0]
    have hcast : (((nx + 1 : ℕ) : ℝ)) = (nx : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hmid
    constructor
    · have : Real.exp (-maxClockLogRate) * ((y - x) / dep.rate)
          = lo * ((nx : ℝ) + 1 - x) + lo * ((ny : ℝ) - ((nx : ℝ) + 1))
            + lo * (y - (ny : ℝ)) := by dsimp only [lo]; ring
      linarith [h1lo, hmid.1, h3lo]
    · have : Real.exp maxClockLogRate * ((y - x) / dep.rate)
          = hi * ((nx : ℝ) + 1 - x) + hi * ((ny : ℝ) - ((nx : ℝ) + 1))
            + hi * (y - (ny : ℝ)) := by dsimp only [hi]; ring
      linarith [h1hi, hmid.2, h3hi]

/-- Deterministic bound on the index of any frame captured before `T` on `UnifiedWorld`. -/
theorem unifiedWorld_capture_lt_bound (dep : Deployment H R) (p : UnifiedSpace H R)
    {T : Time} {n : ℕ} (hn : (unifiedWorld dep p).source.capture n < T) :
    (n : ℝ) < dep.rate * Real.exp maxClockLogRate * T := by
  have h := (unifiedWorld_capture_sub_bounds dep p (Nat.zero_le n)).1
  rw [unifiedWorld_capture_zero, sub_zero, Nat.cast_zero, sub_zero] at h
  have hlt : Real.exp (-maxClockLogRate) * ((n : ℝ) / dep.rate) < T := lt_of_le_of_lt h hn
  have hpos : 0 < dep.rate * Real.exp maxClockLogRate := mul_pos dep.rate_pos (Real.exp_pos _)
  have hmul := mul_lt_mul_of_pos_left hlt hpos
  have hsimp : dep.rate * Real.exp maxClockLogRate
      * (Real.exp (-maxClockLogRate) * ((n : ℝ) / dep.rate)) = (n : ℝ) := by
    have hexp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have hne : dep.rate ≠ 0 := dep.rate_pos.ne'
    calc dep.rate * Real.exp maxClockLogRate
          * (Real.exp (-maxClockLogRate) * ((n : ℝ) / dep.rate))
        = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
          * (dep.rate * ((n : ℝ) / dep.rate)) := by ring
      _ = 1 * (n : ℝ) := by rw [hexp, mul_div_cancel₀ _ hne]
      _ = (n : ℝ) := one_mul _
  linarith

/-- Deterministic bound on the index of any output sample leaving before `T` on `UnifiedWorld`. -/
theorem unifiedWorld_out_lt_bound (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
    {T : Time} {k : ℕ} (hk : ((unifiedWorld dep p).speaker r).out k < T) :
    (k : ℝ) < dep.rate * Real.exp maxClockLogRate
      * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
  have h := (unifiedWorld_out_sub_bounds dep p r (Nat.zero_le k)).1
  rw [unifiedWorld_out_zero, Nat.cast_zero, sub_zero] at h
  have hlt : Real.exp (-maxClockLogRate) * ((k : ℝ) / dep.rate)
      < T - PathSample.devStartTime (extractDyn p.2) (dep.device r) := by linarith
  have hpos : 0 < dep.rate * Real.exp maxClockLogRate := mul_pos dep.rate_pos (Real.exp_pos _)
  have hmul := mul_lt_mul_of_pos_left hlt hpos
  have hsimp : dep.rate * Real.exp maxClockLogRate
      * (Real.exp (-maxClockLogRate) * ((k : ℝ) / dep.rate)) = (k : ℝ) := by
    have hexp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have hne : dep.rate ≠ 0 := dep.rate_pos.ne'
    calc dep.rate * Real.exp maxClockLogRate
          * (Real.exp (-maxClockLogRate) * ((k : ℝ) / dep.rate))
        = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
          * (dep.rate * ((k : ℝ) / dep.rate)) := by ring
      _ = 1 * (k : ℝ) := by rw [hexp, mul_div_cancel₀ _ hne]
      _ = (k : ℝ) := one_mul _
  linarith

end DeviceGeometry

section OutputCosts

variable [DecidableEq H]

/-- Universal speed bounds for any `WithinStep u` playback on `UnifiedWorld`. -/
theorem unifiedWorld_speed_bounds (dep : Deployment H R) (p : UnifiedSpace H R)
    {plays : Fin R → ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hstep : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u)
    (hcausal : ∀ r k x, plays r k = some x → 0 ≤ x)
    {r : Fin R} {k : ℕ} {v : ℝ} (hv : (unifiedWorld dep p).speed plays r k = some v) :
    (1 - u) * Real.exp (-2 * maxClockLogRate) ≤ v
      ∧ v ≤ (1 + u) * Real.exp (2 * maxClockLogRate) := by
  unfold World.speed at hv
  cases hk : plays r k with
  | none => simp [hk] at hv
  | some x =>
      cases hk1 : plays r (k + 1) with
      | none => simp [hk, hk1] at hv
      | some y =>
          simp only [hk, hk1] at hv
          split_ifs at hv with hxy
          injection hv with hv'
          rw [← hv']
          have hx0 : 0 ≤ x := hcausal r k x hk
          have hst := abs_le.mp (hstep r k x y hk hk1 hxy.1 hxy.2)
          have hnum := unifiedWorld_captured_sub_bounds dep p hx0 hxy.1.le
          have hden := unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)
          have h1 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / dep.rate = 1 / dep.rate := by
            push_cast; ring
          rw [h1] at hden
          have hden_pos : 0 < ((unifiedWorld dep p).speaker r).out (k + 1)
              - ((unifiedWorld dep p).speaker r).out k :=
            sub_pos.mpr (((unifiedWorld dep p).speaker r).out_strictMono (Nat.lt_succ_self k))
          have hlo_den : 0 < Real.exp (-maxClockLogRate) * (1 / dep.rate) :=
            mul_pos (Real.exp_pos _) (one_div_pos.mpr dep.rate_pos)
          have hhi_den : 0 < Real.exp maxClockLogRate * (1 / dep.rate) :=
            mul_pos (Real.exp_pos _) (one_div_pos.mpr dep.rate_pos)
          have hexp2 : Real.exp (-maxClockLogRate) / Real.exp maxClockLogRate
              = Real.exp (-2 * maxClockLogRate) := by
            rw [← Real.exp_sub]; congr 1; ring
          have hexp2' : Real.exp maxClockLogRate / Real.exp (-maxClockLogRate)
              = Real.exp (2 * maxClockLogRate) := by
            rw [← Real.exp_sub]; congr 1; ring
          constructor
          · have hnum_lo : Real.exp (-maxClockLogRate) * ((1 - u) / dep.rate)
                ≤ (unifiedWorld dep p).captured y - (unifiedWorld dep p).captured x := by
              have h1' : (1 - u) / dep.rate ≤ (y - x) / dep.rate :=
                div_le_div_of_nonneg_right (by linarith) dep.rate_pos.le
              exact (mul_le_mul_of_nonneg_left h1' (Real.exp_pos _).le).trans hnum.1
            calc (1 - u) * Real.exp (-2 * maxClockLogRate)
                = (Real.exp (-maxClockLogRate) * ((1 - u) / dep.rate))
                  / (Real.exp maxClockLogRate * (1 / dep.rate)) := by
                    rw [← hexp2]; field_simp [dep.rate_pos.ne', (Real.exp_pos _).ne']
              _ ≤ ((unifiedWorld dep p).captured y - (unifiedWorld dep p).captured x)
                  / (((unifiedWorld dep p).speaker r).out (k + 1)
                    - ((unifiedWorld dep p).speaker r).out k) := by
                    have hnn : 0 ≤ Real.exp (-maxClockLogRate) * ((1 - u) / dep.rate) :=
                      mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) dep.rate_pos.le)
                    exact (div_le_div_of_nonneg_right hnum_lo hhi_den.le).trans
                      (div_le_div_of_nonneg_left (hnn.trans hnum_lo) hden_pos hden.2)
          · have hnum_hi : (unifiedWorld dep p).captured y - (unifiedWorld dep p).captured x
                ≤ Real.exp maxClockLogRate * ((1 + u) / dep.rate) := by
              have h1' : (y - x) / dep.rate ≤ (1 + u) / dep.rate :=
                div_le_div_of_nonneg_right (by linarith) dep.rate_pos.le
              exact hnum.2.trans (mul_le_mul_of_nonneg_left h1' (Real.exp_pos _).le)
            calc ((unifiedWorld dep p).captured y - (unifiedWorld dep p).captured x)
                  / (((unifiedWorld dep p).speaker r).out (k + 1)
                    - ((unifiedWorld dep p).speaker r).out k)
                ≤ (Real.exp maxClockLogRate * ((1 + u) / dep.rate))
                  / (Real.exp (-maxClockLogRate) * (1 / dep.rate)) := by
                    have hnn : 0 ≤ (unifiedWorld dep p).captured y
                        - (unifiedWorld dep p).captured x :=
                      (mul_nonneg (Real.exp_pos _).le
                        (div_nonneg (sub_nonneg.mpr hxy.1.le) dep.rate_pos.le)).trans hnum.1
                    exact (div_le_div_of_nonneg_left hnn hlo_den hden.1).trans
                      (div_le_div_of_nonneg_right hnum_hi hlo_den.le)
              _ = (1 + u) * Real.exp (2 * maxClockLogRate) := by
                    rw [← hexp2']; field_simp [dep.rate_pos.ne', (Real.exp_pos _).ne']

end OutputCosts

end Unisono.Solutions.Adaptive.Unified
