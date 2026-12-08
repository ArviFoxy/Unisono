/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedInvariants
public import Unisono.Solutions.Adaptive.ClampedL2
public import Unisono.Solutions.Adaptive.HostPlayback

/-!
# Playout Geometry, Sharp L²/Roughness Bounds, and Target-Relative Frame Cost on `UnifiedWorld`

Establishes the complete pathwise playout-to-cost bridge for `unifiedSolution` on `UnifiedWorld`
with zero dependence on deprecated `StreamingWorld` models:

1. **Universal physical device geometry on `UnifiedWorld` (`Section 1`):**
   Using the physical `±500 ppm` oscillator clamp (`abs_devLogRateAt_le`), proves deterministic
   sample-step, interpolation-interval, index-count, and frame-span bounds on every outcome
   `p : UnifiedSpace H R`.
2. **Deterministic and sharp LQR output cost bounds (`Section 2`):**
   - `unifiedWorld_speed_bounds` and `unifiedWorld_roughnessCost_le_const`: deterministic upper
     bound on speed and per-step roughness for any `WithinStep u` playback.
   - `unifiedWorld_roughnessCost_le_of_paceChange`: sharp consecutive-step roughness bound in
     terms of squared LQR pace change `((z - y) - (y - x))²` (zero `2 h u (u + δ)` floor).
   - `unifiedWorld_sum_discontinuityAt_le`: discontinuity count bounded by muted count plus one.
3. **Exact target-relative (`1.000×` holding cost, pure `L²` MSE) frame cost bound (`Section 3`):**
   - `excessHoldObj` and `excSyncVar`: exact target-invariant excess holding objective matching
     `UnifiedAlgorithm`'s sliding-window ERM objective.
   - `frameCost_le_excess_l2` and `accruedFrames_le_of_excess_l2`: pointwise exact quadratic
     decomposition of `sync + latency + tracking` around live time-varying `w.target n + exc r`,
     with `1.000×` coefficient on holding cost, `1.000×` on `c.latency * w.target n`, `1.000×` on
     `c.sync * MSE` and `c.tracking * MSE`, and zero sync cross-term when speakers share `exc`.
4. **Exact `GapRun` extraction for `unifiedSolution` (`Section 4`):**
   - Connects `unifiedStepAsked` (`playBlock`) directly to `GapRun`, immediately instantiating
     `GapRun.sum_sq_err_le_sharp` and `GapRun.sum_sq_paceChange_le_sharp` from `ClampedL2` for
     `unifiedSolution` on `UnifiedWorld`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## Section 1: Universal physical device geometry on `UnifiedWorld` -/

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
  have htop := StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcont hbdd
  have hbot := StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcont hbdd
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
  obtain ⟨hlo, hhi⟩ := StreamingWorld.clockAdvance_sub_bounds hcont hbdd h12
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

/-- Deterministic finite upper bound on the capture frame span `∑_{capture n < T} Δcapture n`
for every `0 ≤ T` and every outcome `p : UnifiedSpace H R`. -/
theorem unifiedWorld_frameSpan_le (dep : Deployment H R) (p : UnifiedSpace H R) (T : Time) :
    (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
      ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
        - (unifiedWorld dep p).source.capture n) else 0)
      ≤ ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
  set w := unifiedWorld dep p
  set N : ℕ := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ + 1
  have hsupp : ∀ n : ℕ, n ∉ Finset.range N →
      (if w.source.capture n < T then
        ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hge : ¬ w.source.capture n < T := fun hlt => by
      have hbd := unifiedWorld_capture_lt_bound dep p hlt
      have hN : dep.rate * Real.exp maxClockLogRate * T ≤ (N : ℝ) := by
        have := Nat.le_ceil (dep.rate * Real.exp maxClockLogRate * T)
        have h1 : (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.le_succ _
        exact this.trans h1
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    simp [hge]
  rw [tsum_eq_sum hsupp]
  have hlast : ∀ m : ℕ,
      (∑ n ∈ Finset.range m, if w.source.capture n < T then
        ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
      ≤ ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
    intro m
    by_cases hex : ∃ n ∈ Finset.range m, w.source.capture n < T
    · set S := (Finset.range m).filter fun n => w.source.capture n < T
      have hS_ne : S.Nonempty := by
        obtain ⟨n, hn1, hn2⟩ := hex
        exact ⟨n, Finset.mem_filter.mpr ⟨hn1, hn2⟩⟩
      set M := S.max' hS_ne
      have hM_lt : w.source.capture M < T := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hsub : S ⊆ Finset.range (M + 1) := fun n hn =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S n hn))
      calc (∑ n ∈ Finset.range m, if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          = ∑ n ∈ S, ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
              rw [Finset.sum_filter]
        _ ≤ ∑ n ∈ Finset.range (M + 1),
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
              Finset.sum_le_sum_of_subset hsub
        _ = ENNReal.ofReal (∑ n ∈ Finset.range (M + 1),
              (w.source.capture (n + 1) - w.source.capture n)) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro n _
              exact sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le
        _ = ENNReal.ofReal (w.source.capture (M + 1) - w.source.capture 0) := by
              rw [Finset.sum_range_sub (fun n => w.source.capture n) (M + 1)]
        _ ≤ ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [unifiedWorld_capture_zero, sub_zero]
              have hstep := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ M)).2
              have h1 : (((M + 1 : ℕ) : ℝ) - (M : ℝ)) / dep.rate = 1 / dep.rate := by
                push_cast; ring
              rw [h1, mul_one_div] at hstep
              linarith
    · push Not at hex
      have hzero : (∑ n ∈ Finset.range m, if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) = 0 :=
        Finset.sum_eq_zero fun n hn => by simp [not_lt.mpr (hex n hn)]
      rw [hzero]; exact zero_le
  exact hlast N

end DeviceGeometry

/-! ## Section 2: Deterministic & sharp LQR output cost bounds on `UnifiedWorld` -/

section OutputCosts

variable [DecidableEq H]

/-- Universal deterministic per-step roughness cap for any `WithinStep u` playback on
`UnifiedWorld`. -/
def unifiedRoughCap (dep : Deployment H R) (u : ℝ) : ℝ :=
  (2 * (1 + u) * Real.exp (2 * maxClockLogRate)) ^ 2 * dep.rate * Real.exp maxClockLogRate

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

/-- Deterministic per-step roughness ceiling on `UnifiedWorld` for any `WithinStep u` playback. -/
theorem unifiedWorld_roughnessCost_le_const (dep : Deployment H R) (p : UnifiedSpace H R)
    {plays : Fin R → ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hstep : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u)
    (hcausal : ∀ r k x, plays r k = some x → 0 ≤ x) (r : Fin R) (k : ℕ) :
    (unifiedWorld dep p).roughnessCost plays r k ≤ ENNReal.ofReal (unifiedRoughCap dep u) := by
  unfold World.roughnessCost
  cases hv : (unifiedWorld dep p).speed plays r k with
  | none => exact zero_le
  | some v =>
      cases hnc : nextContinuous (plays r) k with
      | none => exact zero_le
      | some j =>
          dsimp only
          cases hv' : (unifiedWorld dep p).speed plays r j with
          | none => exact zero_le
          | some v' =>
              dsimp only
              refine ENNReal.ofReal_le_ofReal ?_
              have hvb := unifiedWorld_speed_bounds dep p hu0 hu1 hstep hcausal hv
              have hv'b := unifiedWorld_speed_bounds dep p hu0 hu1 hstep hcausal hv'
              have hkj : k < j := by
                classical
                unfold nextContinuous at hnc
                split_ifs at hnc with hex
                injection hnc with hjeq
                rw [← hjeq]
                exact (Nat.find_spec hex).1
              have hdt_ge : Real.exp (-maxClockLogRate) / dep.rate
                  ≤ (((unifiedWorld dep p).speaker r).out j
                    + ((unifiedWorld dep p).speaker r).out (j + 1)
                    - ((unifiedWorld dep p).speaker r).out k
                    - ((unifiedWorld dep p).speaker r).out (k + 1)) / 2 := by
                have h1 := (unifiedWorld_out_sub_bounds dep p r hkj.le).1
                have h2 := (unifiedWorld_out_sub_bounds dep p r (Nat.succ_le_succ hkj.le)).1
                have hkj' : (1 : ℝ) ≤ (j : ℝ) - (k : ℝ) := by
                  have : k + 1 ≤ j := hkj
                  have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
                  linarith
                have hsub1 : Real.exp (-maxClockLogRate) / dep.rate
                    ≤ Real.exp (-maxClockLogRate) * (((j : ℝ) - (k : ℝ)) / dep.rate) := by
                  have : 1 / dep.rate ≤ ((j : ℝ) - (k : ℝ)) / dep.rate :=
                    div_le_div_of_nonneg_right hkj' dep.rate_pos.le
                  rw [← mul_one_div]
                  exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
                have hcast : (((j + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) = (j : ℝ) - (k : ℝ) := by
                  push_cast; ring
                rw [hcast] at h2
                linarith
              have hdt_pos : 0 < Real.exp (-maxClockLogRate) / dep.rate :=
                div_pos (Real.exp_pos _) dep.rate_pos
              have hdiff_abs : |v' - v| ≤ 2 * (1 + u) * Real.exp (2 * maxClockLogRate) := by
                have hpos : 0 ≤ (1 - u) * Real.exp (-2 * maxClockLogRate) :=
                  mul_nonneg (by linarith) (Real.exp_pos _).le
                rw [abs_le]
                constructor <;> linarith [hvb.1, hvb.2, hv'b.1, hv'b.2, hpos]
              have hsq : (v' - v) ^ 2 ≤ (2 * (1 + u) * Real.exp (2 * maxClockLogRate)) ^ 2 := by
                rw [← sq_abs (v' - v)]
                exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
              calc (v' - v) ^ 2 / ((((unifiedWorld dep p).speaker r).out j
                    + ((unifiedWorld dep p).speaker r).out (j + 1)
                    - ((unifiedWorld dep p).speaker r).out k
                    - ((unifiedWorld dep p).speaker r).out (k + 1)) / 2)
                  ≤ (2 * (1 + u) * Real.exp (2 * maxClockLogRate)) ^ 2
                    / (Real.exp (-maxClockLogRate) / dep.rate) := by
                      exact (div_le_div_of_nonneg_left (sq_nonneg _) hdt_pos hdt_ge).trans
                        (div_le_div_of_nonneg_right hsq hdt_pos.le)
                _ = unifiedRoughCap dep u := by
                      unfold unifiedRoughCap
                      rw [div_div_eq_mul_div, div_eq_mul_inv, Real.exp_neg, inv_inv]

/-- **Sharp consecutive-step LQR roughness bound on `UnifiedWorld`:** connects `roughnessCost`
directly to the squared pace change `((z - y) - (y - x))²` fed by
`GapRun.sum_sq_paceChange_le_sharp`, with zero `u * (u + δ)` floor! -/
theorem unifiedWorld_roughnessCost_le_of_paceChange (dep : Deployment H R) (p : UnifiedSpace H R)
    {plays : Fin R → ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {r : Fin R} {k : ℕ} {x y z : ℝ}
    (hx0 : 0 ≤ x) (hk : plays r k = some x) (hk1 : plays r (k + 1) = some y)
    (hk2 : plays r (k + 2) = some z)
    (hstep1 : |y - x - 1| ≤ u) (hstep2 : |z - y - 1| ≤ u) :
    (unifiedWorld dep p).roughnessCost plays r k
      ≤ ENNReal.ofReal (2 * dep.rate * Real.exp maxClockLogRate
        * (Real.exp (4 * maxClockLogRate) * ((z - y) - (y - x)) ^ 2
          + (1 + u) ^ 2 * (Real.exp (2 * maxClockLogRate)
            - Real.exp (-2 * maxClockLogRate)) ^ 2)) := by
  have hxy : x < y ∧ y < x + 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hstep1; constructor <;> linarith
  have hyz : y < z ∧ z < y + 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hstep2; constructor <;> linarith
  have hcont1 : PlaysContinuously (plays r) (k + 1) := ⟨y, z, hk1, hk2, hyz.1, hyz.2⟩
  have hnc : nextContinuous (plays r) k = some (k + 1) := by
    classical
    unfold nextContinuous
    have hex : ∃ j, k < j ∧ PlaysContinuously (plays r) j := ⟨k + 1, Nat.lt_succ_self k, hcont1⟩
    rw [dite_eq_left hex]
    congr 1
    have hspec := Nat.find_spec hex
    have hle := Nat.find_min' hex ⟨Nat.lt_succ_self k, hcont1⟩
    omega
  set w := unifiedWorld dep p
  have hvk : w.speed plays r k = some ((w.captured y - w.captured x)
      / ((w.speaker r).out (k + 1) - (w.speaker r).out k)) := by
    unfold World.speed; simp [hk, hk1, hxy.1, hxy.2]
  have hvk1 : w.speed plays r (k + 1)
      = some ((w.captured z - w.captured y)
        / ((w.speaker r).out (k + 2) - (w.speaker r).out (k + 1))) := by
    unfold World.speed; simp [hk1, hk2, hyz.1, hyz.2]
  unfold World.roughnessCost
  rw [hvk, hnc]
  dsimp only
  rw [hvk1]
  dsimp only
  refine ENNReal.ofReal_le_ofReal ?_
  set v := (w.captured y - w.captured x) / ((w.speaker r).out (k + 1) - (w.speaker r).out k)
  set v' := (w.captured z - w.captured y) / ((w.speaker r).out (k + 2) - (w.speaker r).out (k + 1))
  -- Both `v / (y - x)` and `v' / (z - y)` lie in `[exp(-2κ), exp(2κ)]`.
  have hrat : ∀ {a b : ℝ} {m : ℕ}, 0 ≤ a → a < b →
      Real.exp (-2 * maxClockLogRate) * (b - a)
        ≤ (w.captured b - w.captured a) / ((w.speaker r).out (m + 1) - (w.speaker r).out m)
      ∧ (w.captured b - w.captured a) / ((w.speaker r).out (m + 1) - (w.speaker r).out m)
        ≤ Real.exp (2 * maxClockLogRate) * (b - a) := by
    intro a b m ha hab
    have hnum := unifiedWorld_captured_sub_bounds dep p ha hab.le
    have hden := unifiedWorld_out_sub_bounds dep p r (Nat.le_succ m)
    have h1 : (((m + 1 : ℕ) : ℝ) - (m : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    rw [h1] at hden
    have hden_pos : 0 < (w.speaker r).out (m + 1) - (w.speaker r).out m :=
      sub_pos.mpr ((w.speaker r).out_strictMono (Nat.lt_succ_self m))
    have hlo_den : 0 < Real.exp (-maxClockLogRate) * (1 / dep.rate) :=
      mul_pos (Real.exp_pos _) (one_div_pos.mpr dep.rate_pos)
    have hhi_den : 0 < Real.exp maxClockLogRate * (1 / dep.rate) :=
      mul_pos (Real.exp_pos _) (one_div_pos.mpr dep.rate_pos)
    have hexp2 : Real.exp (-maxClockLogRate) / Real.exp maxClockLogRate
        = Real.exp (-2 * maxClockLogRate) := by rw [← Real.exp_sub]; congr 1; ring
    have hexp2' : Real.exp maxClockLogRate / Real.exp (-maxClockLogRate)
        = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_sub]; congr 1; ring
    have hnn : 0 ≤ w.captured b - w.captured a :=
      (mul_nonneg (Real.exp_pos _).le (div_nonneg (sub_nonneg.mpr hab.le) dep.rate_pos.le)).trans
        hnum.1
    constructor
    · calc Real.exp (-2 * maxClockLogRate) * (b - a)
          = (Real.exp (-maxClockLogRate) * ((b - a) / dep.rate))
            / (Real.exp maxClockLogRate * (1 / dep.rate)) := by
              rw [← hexp2]; field_simp [dep.rate_pos.ne', (Real.exp_pos _).ne']
        _ ≤ (w.captured b - w.captured a) / ((w.speaker r).out (m + 1) - (w.speaker r).out m) :=
            (div_le_div_of_nonneg_right hnum.1 hhi_den.le).trans
              (div_le_div_of_nonneg_left hnn hden_pos hden.2)
    · calc (w.captured b - w.captured a) / ((w.speaker r).out (m + 1) - (w.speaker r).out m)
          ≤ (Real.exp maxClockLogRate * ((b - a) / dep.rate))
            / (Real.exp (-maxClockLogRate) * (1 / dep.rate)) :=
            (div_le_div_of_nonneg_left hnn hlo_den hden.1).trans
              (div_le_div_of_nonneg_right hnum.2 hlo_den.le)
        _ = Real.exp (2 * maxClockLogRate) * (b - a) := by
              rw [← hexp2']; field_simp [dep.rate_pos.ne', (Real.exp_pos _).ne']
  have hv_bd := hrat hx0 hxy.1 (m := k)
  have hv'_bd := hrat (hx0.trans hxy.1.le) hyz.1 (m := k + 1)
  set c_lo := Real.exp (-2 * maxClockLogRate)
  set c_hi := Real.exp (2 * maxClockLogRate)
  set q1 := v / (y - x)
  set q2 := v' / (z - y)
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy.1
  have hzy_pos : 0 < z - y := sub_pos.mpr hyz.1
  have hq1 : c_lo ≤ q1 ∧ q1 ≤ c_hi := by
    exact ⟨(le_div_iff₀ hyx_pos).mpr hv_bd.1, (div_le_iff₀ hyx_pos).mpr hv_bd.2⟩
  have hq2 : c_lo ≤ q2 ∧ q2 ≤ c_hi := by
    exact ⟨(le_div_iff₀ hzy_pos).mpr hv'_bd.1, (div_le_iff₀ hzy_pos).mpr hv'_bd.2⟩
  have hrew : v' - v = q2 * ((z - y) - (y - x)) + (q2 - q1) * (y - x) := by
    dsimp only [q1, q2]
    field_simp [hyx_pos.ne', hzy_pos.ne']
    ring
  have hsq_diff : (v' - v) ^ 2
      ≤ 2 * (c_hi ^ 2 * ((z - y) - (y - x)) ^ 2 + (1 + u) ^ 2 * (c_hi - c_lo) ^ 2) := by
    rw [hrew]
    have h1 : (q2 * ((z - y) - (y - x)) + (q2 - q1) * (y - x)) ^ 2
        ≤ 2 * ((q2 * ((z - y) - (y - x))) ^ 2 + ((q2 - q1) * (y - x)) ^ 2) := by
      nlinarith [sq_nonneg (q2 * ((z - y) - (y - x)) - (q2 - q1) * (y - x))]
    have hq2_sq : q2 ^ 2 ≤ c_hi ^ 2 := by
      have hc0 : 0 ≤ c_lo := Real.exp_pos _ |>.le
      nlinarith [hq2.1, hq2.2, hc0]
    have hqdiff_sq : (q2 - q1) ^ 2 ≤ (c_hi - c_lo) ^ 2 := by
      rw [← sq_abs (q2 - q1)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hq1.2, hq2.1], by linarith [hq1.1, hq2.2]⟩) 2
    have hyx_sq : (y - x) ^ 2 ≤ (1 + u) ^ 2 := by
      have := (abs_le.mp hstep1).2
      nlinarith [hyx_pos]
    have ht1 : (q2 * ((z - y) - (y - x))) ^ 2 ≤ c_hi ^ 2 * ((z - y) - (y - x)) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hq2_sq (sq_nonneg _)
    have ht2 : ((q2 - q1) * (y - x)) ^ 2 ≤ (1 + u) ^ 2 * (c_hi - c_lo) ^ 2 := by
      rw [mul_pow, mul_comm ((1 + u) ^ 2)]
      exact mul_le_mul hqdiff_sq hyx_sq (sq_nonneg _) (sq_nonneg _)
    linarith
  have hdt_ge : Real.exp (-maxClockLogRate) / dep.rate
      ≤ ((w.speaker r).out (k + 1) + (w.speaker r).out (k + 2)
        - (w.speaker r).out k - (w.speaker r).out (k + 1)) / 2 := by
    have h1 := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)).1
    have h2 := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ (k + 1))).1
    have hc1 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    have hc2 : (((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) / dep.rate = 1 / dep.rate := by
      push_cast; ring
    rw [hc1, mul_one_div] at h1; rw [hc2, mul_one_div] at h2
    linarith
  have hdt_pos : 0 < Real.exp (-maxClockLogRate) / dep.rate :=
    div_pos (Real.exp_pos _) dep.rate_pos
  have hc_hi_sq : c_hi ^ 2 = Real.exp (4 * maxClockLogRate) := by
    dsimp only [c_hi]; rw [sq, ← Real.exp_add]; congr 1; ring
  calc (v' - v) ^ 2 / (((w.speaker r).out (k + 1) + (w.speaker r).out (k + 2)
        - (w.speaker r).out k - (w.speaker r).out (k + 1)) / 2)
      ≤ (2 * (c_hi ^ 2 * ((z - y) - (y - x)) ^ 2 + (1 + u) ^ 2 * (c_hi - c_lo) ^ 2))
        / (Real.exp (-maxClockLogRate) / dep.rate) :=
          (div_le_div_of_nonneg_left (sq_nonneg _) hdt_pos hdt_ge).trans
            (div_le_div_of_nonneg_right hsq_diff hdt_pos.le)
    _ = 2 * dep.rate * Real.exp maxClockLogRate
        * (Real.exp (4 * maxClockLogRate) * ((z - y) - (y - x)) ^ 2
          + (1 + u) ^ 2 * (Real.exp (2 * maxClockLogRate)
            - Real.exp (-2 * maxClockLogRate)) ^ 2) := by
          rw [hc_hi_sq]
          dsimp only [c_hi, c_lo]
          rw [div_div_eq_mul_div, div_eq_mul_inv, Real.exp_neg, inv_inv]
          ring

/-- Every discontinuity on a playback whose consecutive played samples advance continuously occurs
only when `plays (k + 1)` is muted, so the discontinuity count over `[0, K)` is at most
`muted(0..K) + 1`. -/
theorem sum_discontinuityAt_le_muted_succ {plays : ℕ → Option ℝ}
    (hcont_of_some : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y ∧ y < x + 2)
    (K : ℕ) :
    ∑ k ∈ Finset.range K, discontinuityAt plays k
      ≤ ((Finset.range K).filter fun k => plays k = none).card + 1 := by
  have hpt : ∀ k, discontinuityAt plays k ≤ if plays (k + 1) = none then 1 else 0 := fun k => by
    unfold discontinuityAt
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      cases hk : plays k with
      | none => simp [hk] at h1
      | some x =>
          cases hk1 : plays (k + 1) with
          | none => exact h2 hk1
          | some y =>
              obtain ⟨hlo, hhi⟩ := hcont_of_some k x y hk hk1
              exact h1.2 ⟨x, y, hk, hk1, hlo, hhi⟩
    · exact Nat.zero_le _
    · exact le_rfl
  calc ∑ k ∈ Finset.range K, discontinuityAt plays k
      ≤ ∑ k ∈ Finset.range K, (if plays (k + 1) = none then 1 else 0) :=
          Finset.sum_le_sum fun k _ => hpt k
    _ ≤ (∑ k ∈ Finset.range K, if plays k = none then 1 else 0) + 1 := by
          cases K with
          | zero => simp
          | succ K =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ']
              have h1 : (if plays (K + 1) = none then 1 else 0) ≤ 1 := by split_ifs <;> omega
              omega
    _ = ((Finset.range K).filter fun k => plays k = none).card + 1 := by
          rw [Finset.sum_boole, Nat.cast_id]

end OutputCosts

/-! ## Section 3: Exact target-relative (`1.000×` holding cost, pure `L²`) frame decomposition -/

section TargetRelativeFrameCost

/-- Empirical variance of speaker excess levels `exc : Fin R → ℝ` across all speaker pairs. -/
def excSyncVar (R : ℕ) (exc : Fin R → ℝ) : ℝ :=
  ((R : ℝ) ^ 2)⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
    (exc p.1 - exc p.2) ^ 2

theorem excSyncVar_nonneg (R : ℕ) (exc : Fin R → ℝ) : 0 ≤ excSyncVar R exc := by
  unfold excSyncVar
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Target-relative holding objective (exact `1.000×` match to `UnifiedAlgorithm`'s
`excessLevelCostFromTab` without the miss-rate term). -/
def excessHoldObj (R : ℕ) (c : Weights) (exc : Fin R → ℝ) : ℝ :=
  (c.sync : ℝ) * excSyncVar R exc
    + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, exc r)
    + (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, (exc r) ^ 2)

theorem excessHoldObj_nonneg (R : ℕ) (c : Weights) {exc : Fin R → ℝ} (hexc : ∀ r, 0 ≤ exc r) :
    0 ≤ excessHoldObj R c exc := by
  unfold excessHoldObj
  have h1 : 0 ≤ (c.sync : ℝ) * excSyncVar R exc :=
    mul_nonneg c.sync.coe_nonneg (excSyncVar_nonneg R exc)
  have h2 : 0 ≤ (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, exc r) :=
    mul_nonneg c.latency.coe_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ => hexc r))
  have h3 : 0 ≤ (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, (exc r) ^ 2) :=
    mul_nonneg c.tracking.coe_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith

private theorem sum_pair_sq_le_mul_sum_sq (d : Fin R → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (d p.1 - d p.2) ^ 2
      ≤ (R : ℝ) * ∑ r : Fin R, (d r) ^ 2 := by
  set Slt := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)
  set Sgt := Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1)
  have hswap : ∑ p ∈ Sgt, (d p.1 - d p.2) ^ 2 = ∑ p ∈ Slt, (d p.1 - d p.2) ^ 2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro p _; ring
  have hfull : ∑ p : Fin R × Fin R, (d p.1 - d p.2) ^ 2
      = 2 * ∑ p ∈ Slt, (d p.1 - d p.2) ^ 2 := by
    have hpart : ∀ p : Fin R × Fin R, (d p.1 - d p.2) ^ 2
        = (if p.1 < p.2 then (d p.1 - d p.2) ^ 2 else 0)
          + (if p.2 < p.1 then (d p.1 - d p.2) ^ 2 else 0) := fun p => by
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · simp [h, not_lt.mpr h.le]
      · simp [h]
      · simp [h, not_lt.mpr h.le]
    calc ∑ p : Fin R × Fin R, (d p.1 - d p.2) ^ 2
        = ∑ p : Fin R × Fin R, ((if p.1 < p.2 then (d p.1 - d p.2) ^ 2 else 0)
            + (if p.2 < p.1 then (d p.1 - d p.2) ^ 2 else 0)) :=
            Finset.sum_congr rfl fun p _ => hpart p
      _ = (∑ p ∈ Slt, (d p.1 - d p.2) ^ 2) + (∑ p ∈ Sgt, (d p.1 - d p.2) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      _ = 2 * ∑ p ∈ Slt, (d p.1 - d p.2) ^ 2 := by rw [hswap]; ring
  have hexpand : ∑ p : Fin R × Fin R, (d p.1 - d p.2) ^ 2
      = 2 * (R : ℝ) * (∑ r : Fin R, (d r) ^ 2) - 2 * (∑ r : Fin R, d r) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin R, ∑ b : Fin R, (d a - d b) ^ 2
        = (R : ℝ) * (d a) ^ 2 - 2 * d a * (∑ b : Fin R, d b) + ∑ b : Fin R, (d b) ^ 2 := fun a => by
      have : ∀ b : Fin R, (d a - d b) ^ 2 = (d a) ^ 2 - 2 * d a * d b + (d b) ^ 2 := fun b => by
        ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ a : Fin R, 2 * d a = 2 * ∑ a : Fin R, d a := (Finset.mul_sum _ _ _).symm
    rw [h2]; ring
  nlinarith [sq_nonneg (∑ r : Fin R, d r)]

/-- **Exact target-relative (`1.000×` holding cost, pure `L²` MSE) frame cost bound:**
for ANY `w : World H R` with arbitrary dynamic `w.target n ≥ 0`, ANY `plays`, and ANY nonnegative
excess levels `exc : Fin R → ℝ`, letting `δ r` be the signed deviation of speaker `r`'s actual
latency from `w.target n + exc r` (or `0` when muted), the weighted frame cost at frame `n` is
bounded with exact `1.000×` coefficients on `c.latency * w.target n`, `excessHoldObj`, and
`(c.sync + c.tracking) * MSE`, with zero `sync` cross-term whenever `excSyncVar R exc = 0`! -/
theorem frameCost_le_excess_l2 {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    (hR : 0 < R) (c : Weights) {exc : Fin R → ℝ} (hexc : ∀ r, 0 ≤ exc r)
    {n : ℕ} (htgt : 0 ≤ w.target n) :
    let δ : Fin R → ℝ := fun r =>
      match w.latency plays r n with
      | some l => l - (w.target n + exc r)
      | none => 0
    let mse : ℝ := (R : ℝ)⁻¹ * ∑ r : Fin R, (δ r) ^ 2
    (c.sync : ℝ≥0∞) * w.syncCost plays n
      + c.latency * w.latencyCost plays n
      + c.tracking * w.trackingCost plays n
      ≤ ENNReal.ofReal ((c.latency : ℝ) * w.target n
          + excessHoldObj R c exc
          + (c.sync : ℝ) * (2 * Real.sqrt (excSyncVar R exc) * Real.sqrt mse + mse)
          + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, |δ r|)
          + (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, (2 * exc r * |δ r| + (δ r) ^ 2))) := by
  intro δ mse
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hRne_enn : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have hmse0 : 0 ≤ mse :=
    mul_nonneg (inv_nonneg.mpr hRpos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- 1. Sync bound via exact Cauchy–Schwarz on `Slt`.
  have hsync : w.syncCost plays n
      ≤ ENNReal.ofReal (excSyncVar R exc
        + 2 * Real.sqrt (excSyncVar R exc) * Real.sqrt mse + mse) := by
    unfold World.syncCost
    set Slt := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)
    have hpair : ∀ p ∈ Slt, w.pairCost plays p.1 p.2 n
        ≤ ENNReal.ofReal ((exc p.1 - exc p.2) ^ 2
          + 2 * |exc p.1 - exc p.2| * |δ p.1 - δ p.2| + (δ p.1 - δ p.2) ^ 2) := by
      intro p _
      unfold World.pairCost
      cases ht1 : w.playTime plays p.1 n with
      | none => exact zero_le
      | some t₁ =>
          cases ht2 : w.playTime plays p.2 n with
          | none => exact zero_le
          | some t₂ =>
              refine ENNReal.ofReal_le_ofReal ?_
              have hl1 : w.latency plays p.1 n = some (t₁ - w.source.capture n) := by
                unfold World.latency; rw [ht1]; rfl
              have hl2 : w.latency plays p.2 n = some (t₂ - w.source.capture n) := by
                unfold World.latency; rw [ht2]; rfl
              have hd1 : δ p.1 = t₁ - w.source.capture n - (w.target n + exc p.1) := by
                dsimp only [δ]; rw [hl1]
              have hd2 : δ p.2 = t₂ - w.source.capture n - (w.target n + exc p.2) := by
                dsimp only [δ]; rw [hl2]
              have hdiff : t₁ - t₂ = (exc p.1 - exc p.2) + (δ p.1 - δ p.2) := by linarith
              rw [hdiff]
              have hcross : (exc p.1 - exc p.2) * (δ p.1 - δ p.2)
                  ≤ |exc p.1 - exc p.2| * |δ p.1 - δ p.2| := by
                rw [← abs_mul]; exact le_abs_self _
              nlinarith
    have hsum_pair : ∑ p ∈ Slt, w.pairCost plays p.1 p.2 n
        ≤ ENNReal.ofReal (∑ p ∈ Slt, ((exc p.1 - exc p.2) ^ 2
          + 2 * |exc p.1 - exc p.2| * |δ p.1 - δ p.2| + (δ p.1 - δ p.2) ^ 2)) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_le_sum hpair
      · intro p _
        exact add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _))) (sq_nonneg _)
    have hcs_real : ∑ p ∈ Slt, |exc p.1 - exc p.2| * |δ p.1 - δ p.2|
        ≤ (R : ℝ) ^ 2 * (Real.sqrt (excSyncVar R exc) * Real.sqrt mse) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Slt
        (fun p => |exc p.1 - exc p.2|) (fun p => |δ p.1 - δ p.2|)
      simp_rw [sq_abs] at hsq
      have hA : ∑ p ∈ Slt, (exc p.1 - exc p.2) ^ 2 = (R : ℝ) ^ 2 * excSyncVar R exc := by
        unfold excSyncVar; dsimp only [Slt]; field_simp [hRne]
      have hB : ∑ p ∈ Slt, (δ p.1 - δ p.2) ^ 2 ≤ (R : ℝ) ^ 2 * mse := by
        have h1 := sum_pair_sq_le_mul_sum_sq δ
        have h2 : (R : ℝ) ^ 2 * mse = (R : ℝ) * ∑ r : Fin R, (δ r) ^ 2 := by
          dsimp only [mse]; field_simp [hRne]
        linarith
      have hprod : (∑ p ∈ Slt, |exc p.1 - exc p.2| * |δ p.1 - δ p.2|) ^ 2
          ≤ ((R : ℝ) ^ 2 * (Real.sqrt (excSyncVar R exc) * Real.sqrt mse)) ^ 2 := by
        calc (∑ p ∈ Slt, |exc p.1 - exc p.2| * |δ p.1 - δ p.2|) ^ 2
            ≤ ((R : ℝ) ^ 2 * excSyncVar R exc) * ((R : ℝ) ^ 2 * mse) := by
                rw [← hA]; exact hsq.trans (mul_le_mul_of_nonneg_left hB
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          _ = ((R : ℝ) ^ 2 * (Real.sqrt (excSyncVar R exc) * Real.sqrt mse)) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (excSyncVar_nonneg R exc),
                  Real.sq_sqrt hmse0]; ring
      have hnn : 0 ≤ (R : ℝ) ^ 2 * (Real.sqrt (excSyncVar R exc) * Real.sqrt mse) := by positivity
      nlinarith [sq_nonneg ((∑ p ∈ Slt, |exc p.1 - exc p.2| * |δ p.1 - δ p.2|)
        - (R : ℝ) ^ 2 * (Real.sqrt (excSyncVar R exc) * Real.sqrt mse)),
        Finset.sum_nonneg (s := Slt) (f := fun p => |exc p.1 - exc p.2| * |δ p.1 - δ p.2|)
          (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hsum_real : ((R : ℝ) ^ 2)⁻¹ * ∑ p ∈ Slt, ((exc p.1 - exc p.2) ^ 2
          + 2 * |exc p.1 - exc p.2| * |δ p.1 - δ p.2| + (δ p.1 - δ p.2) ^ 2)
        ≤ excSyncVar R exc + 2 * Real.sqrt (excSyncVar R exc) * Real.sqrt mse + mse := by
      simp_rw [Finset.sum_add_distrib]
      have h2sum : ∑ p ∈ Slt, 2 * |exc p.1 - exc p.2| * |δ p.1 - δ p.2|
          = 2 * ∑ p ∈ Slt, |exc p.1 - exc p.2| * |δ p.1 - δ p.2| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h2sum]
      have h1 : ((R : ℝ) ^ 2)⁻¹ * ∑ p ∈ Slt, (exc p.1 - exc p.2) ^ 2 = excSyncVar R exc := rfl
      have h2 : ((R : ℝ) ^ 2)⁻¹ * (2 * ∑ p ∈ Slt, |exc p.1 - exc p.2| * |δ p.1 - δ p.2|)
          ≤ 2 * Real.sqrt (excSyncVar R exc) * Real.sqrt mse := by
        have h2a := mul_le_mul_of_nonneg_left hcs_real (by norm_num : (0 : ℝ) ≤ 2)
        have := mul_le_mul_of_nonneg_left h2a (inv_nonneg.mpr (sq_nonneg (R : ℝ)))
        have hsimp : ((R : ℝ) ^ 2)⁻¹ * (2 * ((R : ℝ) ^ 2 * (Real.sqrt (excSyncVar R exc)
            * Real.sqrt mse))) = 2 * Real.sqrt (excSyncVar R exc) * Real.sqrt mse := by
          field_simp [hRne]
        linarith
      have h3 : ((R : ℝ) ^ 2)⁻¹ * ∑ p ∈ Slt, (δ p.1 - δ p.2) ^ 2 ≤ mse := by
        have := mul_le_mul_of_nonneg_left (sum_pair_sq_le_mul_sum_sq δ)
          (inv_nonneg.mpr (sq_nonneg (R : ℝ)))
        have hsimp : ((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) * ∑ r : Fin R, (δ r) ^ 2) = mse := by
          dsimp only [mse]; field_simp [hRne]
        linarith
      rw [mul_add, mul_add]
      linarith
    have hinv_eq : ((R : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((R : ℝ) ^ 2)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hRpos), ENNReal.ofReal_pow hRpos.le,
        ENNReal.ofReal_natCast]
    calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ Slt, w.pairCost plays p.1 p.2 n
        ≤ ENNReal.ofReal (((R : ℝ) ^ 2)⁻¹) * ENNReal.ofReal (∑ p ∈ Slt, ((exc p.1 - exc p.2) ^ 2
            + 2 * |exc p.1 - exc p.2| * |δ p.1 - δ p.2| + (δ p.1 - δ p.2) ^ 2)) := by
            rw [hinv_eq]; gcongr
      _ = ENNReal.ofReal (((R : ℝ) ^ 2)⁻¹ * ∑ p ∈ Slt, ((exc p.1 - exc p.2) ^ 2
            + 2 * |exc p.1 - exc p.2| * |δ p.1 - δ p.2| + (δ p.1 - δ p.2) ^ 2)) :=
            (ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal (excSyncVar R exc
            + 2 * Real.sqrt (excSyncVar R exc) * Real.sqrt mse + mse) :=
            ENNReal.ofReal_le_ofReal hsum_real
  -- 2. Latency bound.
  have hlat : w.latencyCost plays n
      ≤ ENNReal.ofReal (w.target n + (R : ℝ)⁻¹ * ∑ r : Fin R, exc r
        + (R : ℝ)⁻¹ * ∑ r : Fin R, |δ r|) := by
    unfold World.latencyCost
    have hpt : ∀ r : Fin R,
        w.latencyAt plays r n ≤ ENNReal.ofReal (w.target n + exc r + |δ r|) := by
      intro r
      unfold World.latencyAt
      cases hl : w.latency plays r n with
      | none => exact zero_le
      | some l =>
          refine ENNReal.ofReal_le_ofReal ?_
          have hd : δ r = l - (w.target n + exc r) := by dsimp only [δ]; rw [hl]
          linarith [le_abs_self (δ r)]
    have hinv_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.latencyAt plays r n
        ≤ ENNReal.ofReal ((R : ℝ)⁻¹)
          * ∑ r : Fin R, ENNReal.ofReal (w.target n + exc r + |δ r|) := by
            rw [hinv_eq]; gcongr with r; exact hpt r
      _ = ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R, (w.target n + exc r + |δ r|)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => by linarith [hexc r, abs_nonneg (δ r)]),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le)]
      _ = ENNReal.ofReal (w.target n + (R : ℝ)⁻¹ * ∑ r : Fin R, exc r
            + (R : ℝ)⁻¹ * ∑ r : Fin R, |δ r|) := by
            congr 1
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp [hRne]
  -- 3. Tracking bound.
  have htrk : w.trackingCost plays n
      ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R, (exc r) ^ 2
        + (R : ℝ)⁻¹ * ∑ r : Fin R, (2 * exc r * |δ r| + (δ r) ^ 2)) := by
    unfold World.trackingCost
    have hpt : ∀ r : Fin R, w.trackingAt plays r n
        ≤ ENNReal.ofReal ((exc r) ^ 2 + (2 * exc r * |δ r| + (δ r) ^ 2)) := by
      intro r
      unfold World.trackingAt
      cases hl : w.latency plays r n with
      | none => exact zero_le
      | some l =>
          refine ENNReal.ofReal_le_ofReal ?_
          have hd : δ r = l - (w.target n + exc r) := by dsimp only [δ]; rw [hl]
          have hrew : l - w.target n = exc r + δ r := by linarith
          rw [hrew]
          have hcross : exc r * δ r ≤ exc r * |δ r| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (hexc r)
          nlinarith
    have hinv_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.trackingAt plays r n
        ≤ ENNReal.ofReal ((R : ℝ)⁻¹) * ∑ r : Fin R,
            ENNReal.ofReal ((exc r) ^ 2 + (2 * exc r * |δ r| + (δ r) ^ 2)) := by
            rw [hinv_eq]; gcongr with r; exact hpt r
      _ = ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
            ((exc r) ^ 2 + (2 * exc r * |δ r| + (δ r) ^ 2))) := by
            rw [← ENNReal.ofReal_sum_of_nonneg
              (fun r _ => add_nonneg (sq_nonneg _)
                (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hexc r)) (abs_nonneg _))
                  (sq_nonneg _))),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le)]
      _ = ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R, (exc r) ^ 2
            + (R : ℝ)⁻¹ * ∑ r : Fin R, (2 * exc r * |δ r| + (δ r) ^ 2)) := by
            congr 1; rw [Finset.sum_add_distrib, mul_add]
  -- Combine all three with exact algebra.
  have hcoe : ∀ a : ℝ≥0, (a : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := fun a =>
    ENNReal.ofReal_coe_nnreal.symm
  have hs_nn : 0 ≤ excSyncVar R exc + 2 * Real.sqrt (excSyncVar R exc) * Real.sqrt mse + mse := by
    have := excSyncVar_nonneg R exc; positivity
  have hl_nn : 0 ≤ w.target n + (R : ℝ)⁻¹ * ∑ r : Fin R, exc r
      + (R : ℝ)⁻¹ * ∑ r : Fin R, |δ r| := by
    have h1 : 0 ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, exc r :=
      mul_nonneg (inv_nonneg.mpr hRpos.le) (Finset.sum_nonneg fun r _ => hexc r)
    have h2 : 0 ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, |δ r| :=
      mul_nonneg (inv_nonneg.mpr hRpos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith
  have ht_nn : 0 ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, (exc r) ^ 2
      + (R : ℝ)⁻¹ * ∑ r : Fin R, (2 * exc r * |δ r| + (δ r) ^ 2) := by
    have h1 : 0 ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, (exc r) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hRpos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : 0 ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, (2 * exc r * |δ r| + (δ r) ^ 2) :=
      mul_nonneg (inv_nonneg.mpr hRpos.le) (Finset.sum_nonneg fun r _ =>
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hexc r)) (abs_nonneg _)) (sq_nonneg _))
    linarith
  calc (c.sync : ℝ≥0∞) * w.syncCost plays n + c.latency * w.latencyCost plays n
        + c.tracking * w.trackingCost plays n
      ≤ (c.sync : ℝ≥0∞) * ENNReal.ofReal (excSyncVar R exc
          + 2 * Real.sqrt (excSyncVar R exc) * Real.sqrt mse + mse)
        + c.latency * ENNReal.ofReal (w.target n + (R : ℝ)⁻¹ * ∑ r : Fin R, exc r
          + (R : ℝ)⁻¹ * ∑ r : Fin R, |δ r|)
        + c.tracking * ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R, (exc r) ^ 2
          + (R : ℝ)⁻¹ * ∑ r : Fin R, (2 * exc r * |δ r| + (δ r) ^ 2)) := by gcongr
    _ = ENNReal.ofReal ((c.latency : ℝ) * w.target n + excessHoldObj R c exc
          + (c.sync : ℝ) * (2 * Real.sqrt (excSyncVar R exc) * Real.sqrt mse + mse)
          + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, |δ r|)
          + (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, (2 * exc r * |δ r| + (δ r) ^ 2))) := by
          rw [hcoe c.sync, hcoe c.latency, hcoe c.tracking,
            ← ENNReal.ofReal_mul c.sync.coe_nonneg,
            ← ENNReal.ofReal_mul c.latency.coe_nonneg,
            ← ENNReal.ofReal_mul c.tracking.coe_nonneg,
            ← ENNReal.ofReal_add (mul_nonneg c.sync.coe_nonneg hs_nn)
              (mul_nonneg c.latency.coe_nonneg hl_nn),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg c.sync.coe_nonneg hs_nn)
              (mul_nonneg c.latency.coe_nonneg hl_nn))
              (mul_nonneg c.tracking.coe_nonneg ht_nn)]
          congr 1
          unfold excessHoldObj
          ring

end TargetRelativeFrameCost

/-! ## Section 4: Exact `GapRun` extraction for `unifiedSolution` on `UnifiedWorld` -/

section UnifiedGapRun

variable [DecidableEq H]

/-- Internal `UnifiedState` of host `h` after `n` global events of `unifiedSolution`. -/
def unifiedHostStateAt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (ermWindow : ℕ) (w : World H R) (la : ℕ+) (h : H) (n : ℕ) : UnifiedState H R ℝ :=
  (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
    (paramsOfDeployment dep lookahead c u adaptTime ermWindow) h
    ((((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).views h).map
      toHostEvent)).1

/-- The playback guard of `unifiedStepAsked`. -/
def unifiedAskedGuard (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (ermWindow : ℕ) (h : H) (st : UnifiedState H R ℝ) (now x : ℝ) : Bool :=
  let cfg := UnifiedConfig.ofDeployment dep
  let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
  (decide (h = cfg.sender) || st.ready) && candPlayable Nat.floor p.lookahead st.held x
    && ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat st.capRef x
    && decide (now - st.capRefRx ≤ (p.maxLat + 1) * physRateBound)

/-- Polymorphic playback target function matching `unifiedStepAsked` identically. -/
def unifiedAskedTargetK {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H) (st : UnifiedState H R K)
    (now : K) (r : Fin R) (outputs : List ℕ) (reported : K) : ℕ → K :=
  let p := up.base
  let b := st.outCount r
  let first := outputs.head?.getD 0
  let outD := cfg.outBlockDur r
  let safeReported := devSafeReport (devBiasTol outD (cfg.speakerLead r)) (cfg.speakerLead r)
    now reported
  let safeRep := safeReported - ((first : K) - ((b * cfg.outBlock r : ℕ) : K)) / cfg.rate
  let ring := pushBounded (2 * p.devWin) (b, now, safeRep) (st.outRing r)
  let outStride := devSlowStride toNat outD
  let spkEst? := (deviceFilterWithSlow p.devWin outStride
    (gateTol physRateBound p.devWin outD) outD ring (st.outSlowRing r)).1
  let nextSpkEst := spkEst?.or (st.lastSpkEst r)
  let rawTarget : ℕ → K := fun j =>
    match st.capRef with
    | none => 0
    | some (ref, refRead, tgtLat) =>
        let outRead := match nextSpkEst with
          | some e => e.readAt cfg.rate outD j
          | none => (j : K) / cfg.rate
        let lvl := max 0 (min (unifiedBaseTarget p tgtLat + st.excess r) p.maxLat)
        (ref : K) + (outRead - unifiedOffsetFromSender cfg h st outRead - refRead - lvl) * cfg.rate
  unifiedClampBlockTarget cfg.rate p.speedBound p.maxLat st.capRef
    (st.lastPlayed r) first rawTarget

/-- The live-target playback target function of `unifiedStepAsked` specialized to `ℝ`. -/
def unifiedAskedTarget (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (ermWindow : ℕ) (h : H) (st : UnifiedState H R ℝ) (now : ℝ) (r : Fin R)
    (outputs : List ℕ) (reported : ℝ) : ℕ → ℝ :=
  unifiedAskedTargetK Nat.floor (UnifiedConfig.ofDeployment dep)
    (paramsOfDeployment dep lookahead c u adaptTime ermWindow) h st now r outputs reported

/-- The `(lastPlayed, lqr)` state immediately before sample `k` of block `b` handled at step `n`. -/
def unifiedStepAskedPre (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R) (n b k : ℕ) :
    Option (ℕ × ℝ) × (ℝ × ℝ) :=
  let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
  let st := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  let acc := playBlockPreState p
    (unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st now)
    (unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st now r
      ((w.speaker r).block b) ((w.speaker r).reported b))
    (st.lastPlayed r) (st.lqr r) ((w.speaker r).first b) k
  (acc.1, acc.2.1)

/-- The `(lastPlayed, lqr)` state immediately after sample `k` of block `b` handled at step `n`. -/
def unifiedStepAskedPost (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R) (n b k : ℕ) :
    Option (ℕ × ℝ) × (ℝ × ℝ) :=
  let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
  let st := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  let acc := playBlockPostState p
    (unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st now)
    (unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st now r
      ((w.speaker r).block b) ((w.speaker r).reported b))
    (st.lastPlayed r) (st.lqr r) ((w.speaker r).first b) k
  (acc.1, acc.2.1)

/-- The target position computed by `unifiedSolution` at sample `k` of block `b` handled at step
`n`. -/
def unifiedStepAskedTargetAt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R) (n b k : ℕ) : ℝ :=
  let st := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st now r
    ((w.speaker r).block b) ((w.speaker r).reported b) k

private theorem runUnifiedHostStep_concat (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (vs : List (HostEvent H R ℝ)) (e : HostEvent H R ℝ) :
    (runUnifiedHostStep Nat.floor Int.floor cfg up h (vs ++ [e])).1
      = (unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h vs).1 e).1
    ∧ (runUnifiedHostStep Nat.floor Int.floor cfg up h (vs ++ [e])).2
      = (unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h vs).1 e).2 := by
  unfold runUnifiedHostStep
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact ⟨rfl, rfl⟩

private theorem unifiedStepHost_asked_exact (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (h : H) (st : UnifiedState H R ℝ) (now : ℝ)
    (r : Fin R) (outputs : List ℕ) (reported : ℝ) :
    (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u adaptTime ermWindow) h st
        ⟨now, .asked r outputs reported⟩).2.plays
      = (playBlock (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
          (unifiedAskedGuard dep lookahead c u adaptTime ermWindow h st now)
          (unifiedAskedTarget dep lookahead c u adaptTime ermWindow h st now r outputs reported)
          (st.lastPlayed r) (st.lqr r) outputs).2.2
    ∧ (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u adaptTime ermWindow) h st
        ⟨now, .asked r outputs reported⟩).1.lastPlayed r
      = (playBlock (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
          (unifiedAskedGuard dep lookahead c u adaptTime ermWindow h st now)
          (unifiedAskedTarget dep lookahead c u adaptTime ermWindow h st now r outputs reported)
          (st.lastPlayed r) (st.lqr r) outputs).1
    ∧ (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u adaptTime ermWindow) h st
        ⟨now, .asked r outputs reported⟩).1.lqr r
      = (playBlock (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
          (unifiedAskedGuard dep lookahead c u adaptTime ermWindow h st now)
          (unifiedAskedTarget dep lookahead c u adaptTime ermWindow h st now r outputs reported)
          (st.lastPlayed r) (st.lqr r) outputs).2.1 := by
  have hoff : ∀ t, unifiedOffsetFromSender (UnifiedConfig.ofDeployment dep) h
        { st with ticking := false, epochStart := now } t
      = unifiedOffsetFromSender (UnifiedConfig.ofDeployment dep) h st t := fun _ => rfl
  have hfg : (fun x => (decide (h = (UnifiedConfig.ofDeployment dep).sender) || st.ready)
        && candPlayable Nat.floor
            (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.lookahead st.held x
        && ageBounded (UnifiedConfig.ofDeployment dep).rate
            (UnifiedConfig.ofDeployment dep).capBlock
            (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.lookahead
            (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat st.capRef x
        && decide (now - st.capRefRx
            ≤ ((paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat + 1)
              * physRateBound))
      = unifiedAskedGuard dep lookahead c u adaptTime ermWindow h st now := rfl
  have hpb_eq : ∀ f : ℕ → ℝ,
      (∀ j, f j = unifiedAskedTarget dep lookahead c u adaptTime ermWindow h st now r outputs
        reported j) →
      playBlock (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
          (unifiedAskedGuard dep lookahead c u adaptTime ermWindow h st now) f
          (st.lastPlayed r) (st.lqr r) outputs
        = playBlock (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
          (unifiedAskedGuard dep lookahead c u adaptTime ermWindow h st now)
          (unifiedAskedTarget dep lookahead c u adaptTime ermWindow h st now r outputs reported)
          (st.lastPlayed r) (st.lqr r) outputs := fun f hf => by
    rw [funext hf]
  unfold unifiedStepHost
  dsimp only
  cases ht : st.ticking
  · simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked, Function.update_self, hoff, hfg]
    refine ⟨?_, ?_, ?_⟩
    · apply congrArg (fun x : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => x.2.2)
      exact hpb_eq _ fun _ => by
        unfold unifiedAskedTarget unifiedAskedTargetK; cases st.capRef with
        | none => rfl | some val => rcases val with ⟨a, b, d⟩; dsimp only; rfl
    · apply congrArg Prod.fst
      exact hpb_eq _ fun _ => by
        unfold unifiedAskedTarget unifiedAskedTargetK; cases st.capRef with
        | none => rfl | some val => rcases val with ⟨a, b, d⟩; dsimp only; rfl
    · apply congrArg (fun x : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => x.2.1)
      exact hpb_eq _ fun _ => by
        unfold unifiedAskedTarget unifiedAskedTargetK; cases st.capRef with
        | none => rfl | some val => rcases val with ⟨a, b, d⟩; dsimp only; rfl
  · simp only [↓reduceIte, unifiedStepAsked, Function.update_self, hfg]
    refine ⟨?_, ?_, ?_⟩
    · apply congrArg (fun x : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => x.2.2)
      exact hpb_eq _ fun _ => by
        unfold unifiedAskedTarget unifiedAskedTargetK; cases st.capRef with
        | none => rfl | some val => rcases val with ⟨a, b, d⟩; dsimp only; rfl
    · apply congrArg Prod.fst
      exact hpb_eq _ fun _ => by
        unfold unifiedAskedTarget unifiedAskedTargetK; cases st.capRef with
        | none => rfl | some val => rcases val with ⟨a, b, d⟩; dsimp only; rfl
    · apply congrArg (fun x : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => x.2.1)
      exact hpb_eq _ fun _ => by
        unfold unifiedAskedTarget unifiedAskedTargetK; cases st.capRef with
        | none => rfl | some val => rcases val with ⟨a, b, d⟩; dsimp only; rfl

private theorem unifiedReceivePong_keeps_playout (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ)
    (h origin : H) (st : UnifiedState H R ℝ) (now : ℝ)
    (x : Optimal.ExactLaplacian.EdgeObs ℝ) (r : Fin R) :
    (unifiedReceivePong cfg p h origin st now x).1.lastPlayed r = st.lastPlayed r
      ∧ (unifiedReceivePong cfg p h origin st now x).1.lqr r = st.lqr r := by
  unfold unifiedReceivePong
  dsimp only
  by_cases hh : h = cfg.sender
  · simp only [hh, ↓reduceIte]
    cases unifiedPeerEdge p now _ with
    | none => exact ⟨rfl, rfl⟩
    | some _ => exact ⟨rfl, rfl⟩
  · simp only [hh, ↓reduceIte]; split_ifs <;> exact ⟨rfl, rfl⟩

private theorem unifiedStepHost_keeps_playout (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) (r : Fin R)
    (hne : ∀ outs rep, e.obs ≠ .asked r outs rep) :
    (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.lastPlayed r = st.lastPlayed r
      ∧ (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.lqr r = st.lqr r := by
  unfold unifiedStepHost
  dsimp only
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  have hlp : st0.lastPlayed r = st.lastPlayed r := by dsimp only [st0]; split_ifs <;> rfl
  have hlqr : st0.lqr r = st.lqr r := by dsimp only [st0]; split_ifs <;> rfl
  cases hobs : e.obs with
  | handed frames rep => simp [unifiedStepHanded, hlp, hlqr]
  | asked r' outs rep =>
      have hrr : r' ≠ r := fun heq => hne outs rep (by rw [hobs, heq])
      simp [unifiedStepAsked, Function.update_of_ne (Ne.symm hrr), hlp, hlqr]
  | received origin contents brought stamp =>
      unfold unifiedStepReceived
      dsimp only
      cases contents with
      | ping _ => dsimp only; split_ifs <;> simp [hlp, hlqr]
      | pong t1 t2 t3 =>
          have hp := unifiedReceivePong_keeps_playout cfg up.base h origin
            { st0 with held := addHeld up.base.cacheCap st0.held brought } e.reading
            ⟨t1, t2, t3, stamp⟩ r
          exact ⟨hp.1.trans hlp, hp.2.trans hlqr⟩
      | edgeReport _ _ => dsimp only; split_ifs <;> simp [hlp, hlqr]
      | sync info =>
          dsimp only; split_ifs
          · exact ⟨hlp, hlqr⟩
          · unfold unifiedApplySync; dsimp only; split_ifs <;> exact ⟨hlp, hlqr⟩
      | audio _ _ _ _ _ info =>
          dsimp only; split_ifs
          · exact ⟨hlp, hlqr⟩
          · unfold unifiedReceiveAudio unifiedApplySync; dsimp only; split_ifs <;> exact ⟨hlp, hlqr⟩
      | feedback _ _ _ =>
          dsimp only; split_ifs
          · unfold unifiedReceiveFeedback; exact ⟨hlp, hlqr⟩
          · exact ⟨hlp, hlqr⟩
  | timer =>
      unfold unifiedStepTimer; dsimp only; split_ifs <;> exact ⟨hlp, hlqr⟩

private theorem unifiedPlayout_eq_of_no_asked (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R)
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    (hno : ∀ n, n₁ ≤ n → n < n₂ →
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
        ≠ some (.asked r ((σ.states w la n).askedNext r))) :
    (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n₂).lastPlayed r
      = (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n₁).lastPlayed r
    ∧ (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n₂).lqr r
      = (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n₁).lqr r := by
  induction n₂ with
  | zero =>
      have : n₁ = 0 := by omega
      subst this; exact ⟨rfl, rfl⟩
  | succ m ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact ⟨rfl, rfl⟩
      · have hm : n₁ ≤ m := by omega
        obtain ⟨ih1, ih2⟩ := ih hm (fun n h1 h2 => hno n h1 (Nat.lt_succ_of_lt h2))
        obtain ⟨h, obs, hv, -, hobs⟩ :=
          states_succ_cases (unifiedSolution dep lookahead c u adaptTime ermWindow) w la m
        set stM1 := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) (m + 1)
        set stM := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) m
        have hstep : stM1.lastPlayed r = stM.lastPlayed r ∧ stM1.lqr r = stM.lqr r := by
          dsimp only [stM1, stM]; unfold unifiedHostStateAt
          rw [hv]
          by_cases hh : h = w.host r
          · subst hh
            rw [Function.update_self, List.map_append, List.map_singleton,
              (runUnifiedHostStep_concat _ _ _ _ _).1]
            refine unifiedStepHost_keeps_playout _ _ _ _ _ r fun outs rep hEq => ?_
            cases obs with
            | handed _ _ => simp [toHostEvent, toObs] at hEq
            | received _ _ _ _ => simp [toHostEvent, toObs] at hEq
            | timer => simp [toHostEvent, toObs] at hEq
            | asked r' outs' rep' =>
                simp only [toHostEvent, toObs, Obs.asked.injEq] at hEq
                obtain ⟨rfl, -, -⟩ := hEq
                exact hno m hm (Nat.lt_succ_self m) (hobs r' outs' rep' rfl).2
          · rw [Function.update_of_ne (Ne.symm hh)]; exact ⟨rfl, rfl⟩
        exact ⟨hstep.1.trans ih1, hstep.2.trans ih2⟩

/-- One sample of `unifiedSolution` is one `gapStep`. -/
theorem unifiedStepAskedPost_eq_gapStep (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R) (n b k : ℕ) :
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    unifiedStepAskedPost dep lookahead c u adaptTime ermWindow w la r n b k
      = gapStep p.gainE p.gain p.speedBound
        (unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r)
          (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n)
          ((w.clock (w.host r)).read ((w.speaker r).asked b)))
        (unifiedStepAskedTargetAt dep lookahead c u adaptTime ermWindow w la r n b k) k
        (unifiedStepAskedPre dep lookahead c u adaptTime ermWindow w la r n b k) :=
  playSample_eq_gapStep _ _ _ k _

/-- The state before sample `k + 1` of `unifiedSolution` equals the state after sample `k`, both
within a playback block and across block boundaries. -/
theorem unifiedStepAskedPre_succ (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+)
    {r : Fin R} {k b₁ n₁ b₂ n₂ : ℕ} (hk₁ : k ∈ (w.speaker r).block b₁)
    (hb₁ :
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n₁).askedNext r = b₁)
    (he₁ :
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      earliest ((σ.states w la n₁).toState.key w) ((σ.states w la n₁).toState.due)
        = some (.asked r b₁))
    (hk₂ : k + 1 ∈ (w.speaker r).block b₂)
    (hb₂ :
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n₂).askedNext r = b₂)
    (he₂ :
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      earliest ((σ.states w la n₂).toState.key w) ((σ.states w la n₂).toState.due)
        = some (.asked r b₂)) :
    unifiedStepAskedPre dep lookahead c u adaptTime ermWindow w la r n₂ b₂ (k + 1)
      = unifiedStepAskedPost dep lookahead c u adaptTime ermWindow w la r n₁ b₁ k := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
  have hmem₁ := (mem_block_iff (w.speaker r) b₁ k).1 hk₁
  have hlt₁ := (w.speaker r).first_strictMono (Nat.lt_succ_self b₁)
  rcases block_succ hk₁ hk₂ with rfl | ⟨rfl, hfirst⟩
  · obtain rfl := asked_step_eq σ w la hb₁ he₁ hb₂ he₂
    unfold unifiedStepAskedPre unifiedStepAskedPost
    dsimp only
    rw [playBlockPreState_succ p _ _ _ _ hmem₁.1]
  · have hk_last : k = (w.speaker r).first b₁
        + ((w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) - 1 := by omega
    set st₁ := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n₁
    have hpost_full := playBlockPostState_last p
      (unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st₁
        ((w.clock (w.host r)).read ((w.speaker r).asked b₁)))
      (unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st₁
        ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r ((w.speaker r).block b₁)
        ((w.speaker r).reported b₁))
      (st₁.lastPlayed r) (st₁.lqr r) (s := (w.speaker r).first b₁)
      (m := (w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) (by omega)
    rw [← hk_last] at hpost_full
    have hblk : playBlock p
          (unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st₁
            ((w.clock (w.host r)).read ((w.speaker r).asked b₁)))
          (unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st₁
            ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r ((w.speaker r).block b₁)
            ((w.speaker r).reported b₁))
          (st₁.lastPlayed r) (st₁.lqr r) ((w.speaker r).block b₁)
        = playBlockPostState p
          (unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st₁
            ((w.clock (w.host r)).read ((w.speaker r).asked b₁)))
          (unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st₁
            ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r ((w.speaker r).block b₁)
            ((w.speaker r).reported b₁))
          (st₁.lastPlayed r) (st₁.lqr r) ((w.speaker r).first b₁) k := hpost_full.symm
    have hexact := unifiedStepHost_asked_exact dep lookahead c u adaptTime ermWindow (w.host r) st₁
      ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r ((w.speaker r).block b₁)
      ((w.speaker r).reported b₁)
    have hv1 : unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) (n₁ + 1)
        = (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
            (paramsOfDeployment dep lookahead c u adaptTime ermWindow) (w.host r) st₁
            ⟨(w.clock (w.host r)).read ((w.speaker r).asked b₁),
              .asked r ((w.speaker r).block b₁) ((w.speaker r).reported b₁)⟩).1 := by
      unfold unifiedHostStateAt
      rw [asked_step_views σ w la he₁, Function.update_self, List.map_append,
        List.map_singleton, (runUnifiedHostStep_concat _ _ _ _ _).1]
      rfl
    have hn12 : n₁ + 1 ≤ n₂ := asked_step_lt σ w la hb₁ hb₂ (Nat.lt_succ_self b₁)
    have hno : ∀ n, n₁ + 1 ≤ n → n < n₂ →
        earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
          ≠ some (.asked r ((σ.states w la n).askedNext r)) := fun n h1 h2 he => by
      have ha1 : (σ.states w la (n₁ + 1)).askedNext r ≤ (σ.states w la n).askedNext r :=
        askedNext_monotone σ w la r h1
      have ha2 : (σ.states w la n).askedNext r ≤ (σ.states w la n₂).askedNext r :=
        askedNext_monotone σ w la r h2.le
      rw [askedNext_succ_of_asked σ w la he₁] at ha1
      rw [hb₂] at ha2
      have hbn : (σ.states w la n).askedNext r = b₁ + 1 := by omega
      rw [hbn] at he
      exact absurd (asked_step_eq σ w la hbn he hb₂ he₂) (by omega)
    obtain ⟨h1, h2⟩ := unifiedPlayout_eq_of_no_asked dep lookahead c u adaptTime ermWindow w la r
      hn12 hno
    unfold unifiedStepAskedPre unifiedStepAskedPost playBlockPreState
    dsimp only
    rw [hfirst, Nat.sub_self, List.range'_zero, List.foldl_nil, h1, h2, hv1, hexact.2.1,
      hexact.2.2, hblk]

/-- **Exact `GapRun` characterization of `unifiedSolution` (`unifiedHostPlayback_gapRun`):**
every speaker's playback in `unifiedSolution` is an exact `GapRun`, immediately inheriting
`GapRun.sum_sq_err_le_sharp`, `GapRun.sum_sq_paceChange_le_sharp`, and
`GapRun.card_outside_le_tight` from `ClampedL2` on `UnifiedWorld`! -/
theorem unifiedHostPlayback_gapRun (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R) {B n : ℕ → ℕ}
    (hreq : ∀ k,
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w la (n k)).askedNext r = B k
        ∧ earliest ((σ.states w la (n k)).toState.key w) ((σ.states w la (n k)).toState.due)
          = some (.asked r (B k))) :
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    GapRun p.gainE p.gain p.speedBound
      (fun k => unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r)
        (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) (n k))
        ((w.clock (w.host r)).read ((w.speaker r).asked (B k))))
      (fun k => unifiedStepAskedTargetAt dep lookahead c u adaptTime ermWindow w la r (n k) (B k) k)
      (fun k =>
        unifiedStepAskedPost dep lookahead c u adaptTime ermWindow w la r (n k) (B k) k) := by
  intro p
  refine ⟨⟨(unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) (n 0)).lqr r,
      ?_⟩, fun k => ?_, fun k x hx => ?_⟩
  · have hB0 : B 0 = 0 := by
      have h1 := ((mem_block_iff (w.speaker r) (B 0) 0).1 (hreq 0).1).1
      by_contra hne
      have h2 := (w.speaker r).first_strictMono (Nat.pos_of_ne_zero hne)
      rw [(w.speaker r).first_zero] at h2
      omega
    have h1 := (hreq 0).2.1
    rw [hB0] at h1
    rw [unifiedStepAskedPost_eq_gapStep, hB0]
    set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    have hno : ∀ j, 0 ≤ j → j < n 0 →
        earliest ((σ.states w la j).toState.key w) ((σ.states w la j).toState.due)
          ≠ some (.asked r ((σ.states w la j).askedNext r)) := fun j _ hj he => by
      have ha1 := askedNext_succ_of_asked σ w la he
      have ha2 : (σ.states w la (j + 1)).askedNext r ≤ (σ.states w la (n 0)).askedNext r :=
        askedNext_monotone σ w la r (show j + 1 ≤ n 0 by omega)
      omega
    have hlp0 := (unifiedPlayout_eq_of_no_asked dep lookahead c u adaptTime ermWindow w la r
      (Nat.zero_le (n 0)) hno).1
    set st0 := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) (n 0)
    have hinit :
        (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) 0).lastPlayed r
        = none := rfl
    have hpre0 : unifiedStepAskedPre dep lookahead c u adaptTime ermWindow w la r (n 0) 0 0
        = (none, st0.lqr r) := by
      unfold unifiedStepAskedPre playBlockPreState
      dsimp only
      rw [Nat.zero_sub, List.range'_zero, List.foldl_nil, hlp0, hinit]
    rw [hpre0]
  · rw [unifiedStepAskedPost_eq_gapStep, unifiedStepAskedPre_succ dep lookahead c u adaptTime
      ermWindow w la (hreq k).1 (hreq k).2.1 (hreq k).2.2
      (hreq (k + 1)).1 (hreq (k + 1)).2.1 (hreq (k + 1)).2.2]
  · unfold unifiedAskedGuard at hx
    simp only [Bool.and_eq_true] at hx
    exact ((candPlayable_eq_true_iff p.lookahead _ x).1 hx.1.1.2).1

end UnifiedGapRun

end Unisono.Solutions.Adaptive.Unified
