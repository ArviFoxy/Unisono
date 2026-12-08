/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedEstRun
public import Unisono.Solutions.Adaptive.UnifiedRegimes

/-!
# Sharp Lipschitz, LQR Pace-Change, and Jump-Boundary Roughness Bounds on `UnifiedWorld`

Replaces the coarse `O(dep.rate²)` worst-case roughness ceiling with a physically tight three-way
decomposition on `UnifiedWorld`:

1. **Tight jump-boundary roughness cap (`unifiedJumpRoughCap`):** uses the exact `WithinStep u`
   speed interval `[(1 - u) exp (-2κ), (1 + u) exp (2κ)]`, cutting the per-step cap from
   `(2 (1 + u) exp (2κ))² rate exp κ` down to
   `((1 + u) exp (2κ) - (1 - u) exp (-2κ))² rate exp κ` (~`2.5 × 10⁵×` smaller), and charges it
   **only** at discontinuity boundaries (`discontinuityAt (plays r) (k + 1) = 1`), never on
   continuous playback steps.
2. **Lipschitz clock-wander continuous-triple bound (`unifiedWorld_roughnessCost_le_lipschitz`):**
   exploits `unifiedWorld_devLogRate_lipschitz` (`devWanderLip θ dep x`) and the unconditional
   inequality `1 - exp (-2δ) ≤ 2δ` so `dep.rate` cancels completely in the natural oscillator-wander
   roughness rate (`O(devWanderLip²)` ≈ `10⁻¹² s⁻²` independent of sample rate!).
3. **Closed-form hyperprior moment (`lintegral_devWanderLip_sq_le`):** bounds
   `∫⁻ θ, (devWanderLip none + devWanderLip (some d))² ∂hyperMeasure ≤ 10⁻¹⁰`.
4. **Rate-independent LQR `playStep` pace-change & gain cancellation (`abs_playStep_pace_sub_le`,
   `deriveLqrGains_rate_bounds`):** shows that whenever `0 < c.roughness`, both
   `gainE * dep.rate²` and `gain * dep.rate` are bounded independently of `dep.rate`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.StreamingWorld
  (clockAdvance_tendsto_atTop_of_bdd clockAdvance_tendsto_atBot_of_bdd)
open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.V2

variable {H : Type} {R : ℕ}

/-! ## Section 1: Tightened jump-boundary roughness cap (`unifiedJumpRoughCap`) -/

section JumpRoughCap

variable [DecidableEq H]

/-- Tight per-jump roughness cap on `UnifiedWorld` using the exact `WithinStep u` speed interval
`[(1 - u) exp (-2κ), (1 + u) exp (2κ)]`. -/
def unifiedJumpRoughCap (dep : Deployment H R) (u : ℝ) : ℝ :=
  ((1 + u) * Real.exp (2 * maxClockLogRate)
      - (1 - u) * Real.exp (-2 * maxClockLogRate)) ^ 2
    * dep.rate * Real.exp maxClockLogRate

omit [DecidableEq H] in
theorem unifiedJumpRoughCap_nonneg (dep : Deployment H R) (u : ℝ) :
    0 ≤ unifiedJumpRoughCap dep u := by
  unfold unifiedJumpRoughCap
  exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le

/-- Every roughness step of any `WithinStep u` nonnegative playback on `UnifiedWorld` is bounded
by `unifiedJumpRoughCap dep u`. -/
theorem unifiedWorld_roughnessCost_le_jumpCap (dep : Deployment H R) (p : UnifiedSpace H R)
    {plays : Fin R → ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hstep : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u)
    (hcausal : ∀ r k x, plays r k = some x → 0 ≤ x) (r : Fin R) (k : ℕ) :
    (unifiedWorld dep p).roughnessCost plays r k
      ≤ ENNReal.ofReal (unifiedJumpRoughCap dep u) := by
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
                  have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hkj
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
              have hdiff_abs : |v' - v|
                  ≤ (1 + u) * Real.exp (2 * maxClockLogRate)
                    - (1 - u) * Real.exp (-2 * maxClockLogRate) := by
                rw [abs_le]
                constructor <;> linarith [hvb.1, hvb.2, hv'b.1, hv'b.2]
              have hsq : (v' - v) ^ 2
                  ≤ ((1 + u) * Real.exp (2 * maxClockLogRate)
                    - (1 - u) * Real.exp (-2 * maxClockLogRate)) ^ 2 := by
                rw [← sq_abs (v' - v)]
                exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
              calc (v' - v) ^ 2 / ((((unifiedWorld dep p).speaker r).out j
                    + ((unifiedWorld dep p).speaker r).out (j + 1)
                    - ((unifiedWorld dep p).speaker r).out k
                    - ((unifiedWorld dep p).speaker r).out (k + 1)) / 2)
                  ≤ ((1 + u) * Real.exp (2 * maxClockLogRate)
                      - (1 - u) * Real.exp (-2 * maxClockLogRate)) ^ 2
                    / (Real.exp (-maxClockLogRate) / dep.rate) :=
                      (div_le_div_of_nonneg_left (sq_nonneg _) hdt_pos hdt_ge).trans
                        (div_le_div_of_nonneg_right hsq hdt_pos.le)
                _ = unifiedJumpRoughCap dep u := by
                      unfold unifiedJumpRoughCap
                      rw [div_div_eq_mul_div, div_eq_mul_inv, Real.exp_neg, inv_inv]

end JumpRoughCap

/-! ## Section 2: Lipschitz clock-wander continuous-triple roughness bound -/

section LipschitzRoughness

variable [DecidableEq H]

/-- Unconditional ratio-to-difference inequality: if `0 < a, b ≤ B` and `b ≤ exp (2δ) * a`,
`a ≤ exp (2δ) * b` with `0 ≤ δ`, then `|b - a| ≤ 2 * B * δ` (valid for ALL `δ ≥ 0` with no
exponential blow-up!). -/
private theorem abs_sub_le_of_exp_ratio {a b B δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haB : a ≤ B) (hbB : b ≤ B) (hba : b ≤ Real.exp (2 * δ) * a)
    (hab : a ≤ Real.exp (2 * δ) * b) :
    |b - a| ≤ 2 * B * δ := by
  have h1m : 1 - Real.exp (-(2 * δ)) ≤ 2 * δ := by
    linarith [Real.add_one_le_exp (-(2 * δ))]
  have hB0 : 0 ≤ B := ha.le.trans haB
  have hside : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ B → x ≤ Real.exp (2 * δ) * y →
      x - y ≤ 2 * B * δ := by
    intro x y hx hy hxB hxy
    have hinv : Real.exp (-(2 * δ)) * x ≤ y := by
      have hmul := mul_le_mul_of_nonneg_left hxy (Real.exp_pos (-(2 * δ))).le
      have hcancel : Real.exp (-(2 * δ)) * (Real.exp (2 * δ) * y) = y := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    have hdiff : x - y ≤ x * (1 - Real.exp (-(2 * δ))) := by linarith
    have hnn : 0 ≤ 1 - Real.exp (-(2 * δ)) := by
      by_cases hδ : 0 ≤ δ
      · have : Real.exp (-(2 * δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      · exfalso
        have : Real.exp (2 * δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hba' : b < a := by nlinarith
        have hab' : a < b := by nlinarith
        linarith
    calc x - y ≤ x * (1 - Real.exp (-(2 * δ))) := hdiff
      _ ≤ B * (1 - Real.exp (-(2 * δ))) := mul_le_mul_of_nonneg_right hxB hnn
      _ ≤ B * (2 * δ) := mul_le_mul_of_nonneg_left h1m hB0
      _ = 2 * B * δ := by ring
  rw [abs_le]
  exact ⟨by linarith [hside ha hb haB hab], hside hb ha hbB hba⟩

omit [DecidableEq H] in
/-- Local interval-slope bounds for `devTimeOf` when `devLogRateAt` stays within `δ` of a
reference value `f₀` on `[t_a, t_b]`. -/
private theorem devTimeOf_sub_local_bounds (dep : Deployment H R) (p : UnifiedSpace H R)
    (x : Option (Fin R)) (tStart : Time) {a b f₀ δ : ℝ} (hab : a ≤ b)
    (hlocal : ∀ t ∈ Set.Icc
      (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart a)
      (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart b),
      |PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep x t - f₀| ≤ δ) :
    Real.exp (-(f₀ + δ)) * (b - a)
        ≤ PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart b
          - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart a
      ∧ PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart b
          - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart a
        ≤ Real.exp (-(f₀ - δ)) * (b - a) := by
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  have hreg := extractRegular p.1 p.2
  set ℓ := PathSample.devLogRateAt θ ω dep x
  have hcont : Continuous ℓ := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hbdd : ∀ t, |ℓ t| ≤ maxClockLogRate := PathSample.abs_devLogRateAt_le θ ω dep x
  have hsurj : Function.Surjective (clockAdvance ℓ) :=
    clockAdvance_surjective hcont (clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
      (clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
  set ta := PathSample.devTimeOf θ ω dep x tStart a
  set tb := PathSample.devTimeOf θ ω dep x tStart b
  have hta_le_tb : ta ≤ tb :=
    (clockAdvanceTime_strictMono hcont hsurj).monotone (add_le_add_right hab _)
  have hca_a : clockAdvance ℓ ta = clockAdvance ℓ tStart + a :=
    clockAdvance_clockAdvanceTime hsurj _
  have hca_b : clockAdvance ℓ tb = clockAdvance ℓ tStart + b :=
    clockAdvance_clockAdvanceTime hsurj _
  have hdiff_eq : ∫ t in ta..tb, Real.exp (ℓ t) = b - a := by
    have hsub : clockAdvance ℓ tb - clockAdvance ℓ ta = b - a := by linarith
    rw [← hsub]
    unfold clockAdvance
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (Real.continuous_exp.comp hcont |>.intervalIntegrable 0 ta)
      (Real.continuous_exp.comp hcont |>.intervalIntegrable ta tb)
    dsimp only [Function.comp_apply] at h1
    linarith
  have hint_ℓ : IntervalIntegrable (fun t => Real.exp (ℓ t)) volume ta tb :=
    (Real.continuous_exp.comp hcont).intervalIntegrable ta tb
  have hlo_int : Real.exp (f₀ - δ) * (tb - ta) ≤ b - a := by
    rw [← hdiff_eq, show Real.exp (f₀ - δ) * (tb - ta) = ∫ _ in ta..tb, Real.exp (f₀ - δ) by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    refine intervalIntegral.integral_mono_on hta_le_tb intervalIntegrable_const hint_ℓ
      fun t ht => ?_
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hlocal t ht)).1])
  have hhi_int : b - a ≤ Real.exp (f₀ + δ) * (tb - ta) := by
    rw [← hdiff_eq, show Real.exp (f₀ + δ) * (tb - ta) = ∫ _ in ta..tb, Real.exp (f₀ + δ) by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    refine intervalIntegral.integral_mono_on hta_le_tb hint_ℓ intervalIntegrable_const
      fun t ht => ?_
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hlocal t ht)).2])
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hhi_int (Real.exp_pos (-(f₀ + δ))).le
    have hc : Real.exp (-(f₀ + δ)) * (Real.exp (f₀ + δ) * (tb - ta)) = tb - ta := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hlo_int (Real.exp_pos (-(f₀ - δ))).le
    have hc : Real.exp (-(f₀ - δ)) * (Real.exp (f₀ - δ) * (tb - ta)) = tb - ta := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith

omit [DecidableEq H] in
/-- Piecewise-linear interpolated capture-time local bounds on `[nLo, nHi]`: if every integer step
`m ∈ [nLo, nHi)` satisfies `lo ≤ capture (m + 1) - capture m ≤ hi`, then every chord on
`[nLo, nHi]` satisfies `lo * (b - a) ≤ captured b - captured a ≤ hi * (b - a)`. -/
private theorem captured_sub_local_bounds {w : World H R} {nLo nHi : ℕ} {lo hi a b : ℝ}
    (hstep : ∀ m : ℕ, nLo ≤ m → m < nHi →
      lo ≤ w.source.capture (m + 1) - w.source.capture m
      ∧ w.source.capture (m + 1) - w.source.capture m ≤ hi)
    (ha_lo : (nLo : ℝ) ≤ a) (hab : a ≤ b) (hb_hi : b ≤ (nHi : ℝ)) :
    lo * (b - a) ≤ w.captured b - w.captured a
      ∧ w.captured b - w.captured a ≤ hi * (b - a) := by
  have ha0 : 0 ≤ a := (Nat.cast_nonneg nLo).trans ha_lo
  have hb0 : 0 ≤ b := ha0.trans hab
  have hnat : ∀ i j : ℕ, nLo ≤ i → i ≤ j → j ≤ nHi →
      lo * ((j : ℝ) - (i : ℝ)) ≤ w.source.capture j - w.source.capture i
      ∧ w.source.capture j - w.source.capture i ≤ hi * ((j : ℝ) - (i : ℝ)) := by
    intro i j hi_lo hij hj_hi
    induction j with
    | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; simp
    | succ j ih =>
        rcases eq_or_lt_of_le hij with rfl | hlt
        · simp
        · have hij' : i ≤ j := by omega
          have hj_hi' : j ≤ nHi := by omega
          obtain ⟨h1, h2⟩ := ih hij' hj_hi'
          obtain ⟨hs1, hs2⟩ := hstep j (hi_lo.trans hij') (by omega)
          have hcast : (((j + 1 : ℕ) : ℝ) - (i : ℝ)) = ((j : ℝ) - (i : ℝ)) + 1 := by
            push_cast; ring
          rw [hcast, mul_add, mul_one, mul_add, mul_one]
          exact ⟨by linarith, by linarith⟩
  have hcap_eq : ∀ z : ℝ, 0 ≤ z →
      w.captured z = w.source.capture ⌊z⌋₊
        + (z - (⌊z⌋₊ : ℝ)) * (w.source.capture (⌊z⌋₊ + 1) - w.source.capture ⌊z⌋₊) :=
    fun _ _ => rfl
  -- Handle `b = nHi` (where `⌊b⌋₊ = nHi` has zero fractional part) cleanly!
  by_cases hbeq : b = (nHi : ℝ)
  · subst hbeq
    have hcap_b : w.captured (nHi : ℝ) = w.source.capture nHi := by
      rw [hcap_eq _ hb0, Nat.floor_natCast, sub_self, zero_mul, add_zero]
    rw [hcap_b, hcap_eq a ha0]
    set na := ⌊a⌋₊
    have hna_le : (na : ℝ) ≤ a := Nat.floor_le ha0
    have hna_lt : a < (na : ℝ) + 1 := Nat.lt_floor_add_one a
    have hna_lo : nLo ≤ na := Nat.le_floor ha_lo
    rcases eq_or_lt_of_le hab with haeq | halt
    · subst haeq
      have hna_eq : na = nHi := Nat.floor_natCast nHi
      rw [hna_eq]; simp
    · have hna_lt_hi : na < nHi := by
        have : (na : ℝ) < (nHi : ℝ) := hna_le.trans_lt halt
        exact_mod_cast this
      obtain ⟨hs1, hs2⟩ := hstep na hna_lo hna_lt_hi
      obtain ⟨hm1, hm2⟩ := hnat (na + 1) nHi (by omega) (by omega) le_rfl
      have hfx1 : 0 ≤ (na : ℝ) + 1 - a := by linarith
      have hcast : (((na + 1 : ℕ) : ℝ)) = (na : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hm1 hm2
      have hrew : w.source.capture nHi
            - (w.source.capture na + (a - (na : ℝ))
              * (w.source.capture (na + 1) - w.source.capture na))
          = ((na : ℝ) + 1 - a) * (w.source.capture (na + 1) - w.source.capture na)
            + (w.source.capture nHi - w.source.capture (na + 1)) := by ring
      rw [hrew]
      constructor
      · have : lo * ((nHi : ℝ) - a)
            = lo * ((na : ℝ) + 1 - a) + lo * ((nHi : ℝ) - ((na : ℝ) + 1)) := by ring
        nlinarith
      · have : hi * ((nHi : ℝ) - a)
            = hi * ((na : ℝ) + 1 - a) + hi * ((nHi : ℝ) - ((na : ℝ) + 1)) := by ring
        nlinarith
  · have hb_lt : b < (nHi : ℝ) := lt_of_le_of_ne hb_hi hbeq
    rw [hcap_eq a ha0, hcap_eq b hb0]
    set na := ⌊a⌋₊
    set nb := ⌊b⌋₊
    have hna_le : (na : ℝ) ≤ a := Nat.floor_le ha0
    have hna_lt : a < (na : ℝ) + 1 := Nat.lt_floor_add_one a
    have hnb_le : (nb : ℝ) ≤ b := Nat.floor_le hb0
    have hna_lo : nLo ≤ na := Nat.le_floor ha_lo
    have hnb_lt_hi : nb < nHi := by
      have : (nb : ℝ) < (nHi : ℝ) := hnb_le.trans_lt hb_lt
      exact_mod_cast this
    have hnab : na ≤ nb := Nat.floor_mono hab
    rcases eq_or_lt_of_le hnab with heq | hlt
    · rw [heq]
      obtain ⟨hs1, hs2⟩ := hstep nb (hna_lo.trans hnab) hnb_lt_hi
      have hrew : (w.source.capture nb + (b - (nb : ℝ))
            * (w.source.capture (nb + 1) - w.source.capture nb))
          - (w.source.capture nb + (a - (nb : ℝ))
            * (w.source.capture (nb + 1) - w.source.capture nb))
          = (b - a) * (w.source.capture (nb + 1) - w.source.capture nb) := by ring
      rw [hrew]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hs1, hs2⟩ := hstep na hna_lo (hlt.trans hnb_lt_hi)
      obtain ⟨ht1, ht2⟩ := hstep nb (hna_lo.trans hnab) hnb_lt_hi
      obtain ⟨hm1, hm2⟩ := hnat (na + 1) nb (by omega) hlt hnb_lt_hi.le
      have hcast : (((na + 1 : ℕ) : ℝ)) = (na : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hm1 hm2
      have hrew : (w.source.capture nb + (b - (nb : ℝ))
            * (w.source.capture (nb + 1) - w.source.capture nb))
          - (w.source.capture na + (a - (na : ℝ))
            * (w.source.capture (na + 1) - w.source.capture na))
          = ((na : ℝ) + 1 - a) * (w.source.capture (na + 1) - w.source.capture na)
            + (w.source.capture nb - w.source.capture (na + 1))
            + (b - (nb : ℝ)) * (w.source.capture (nb + 1) - w.source.capture nb) := by ring
      rw [hrew]
      constructor
      · have : lo * (b - a) = lo * ((na : ℝ) + 1 - a) + lo * ((nb : ℝ) - ((na : ℝ) + 1))
            + lo * (b - (nb : ℝ)) := by ring
        nlinarith
      · have : hi * (b - a) = hi * ((na : ℝ) + 1 - a) + hi * ((nb : ℝ) - ((na : ℝ) + 1))
            + hi * (b - (nb : ℝ)) := by ring
        nlinarith

/-- **Sharp Lipschitz clock-wander continuous-triple roughness bound on `UnifiedWorld`:**
on any continuous triple `plays r k = some x`, `plays r (k + 1) = some y`,
`plays r (k + 2) = some z` within step bound `u < 1`, the natural oscillator-wander term scales as
`O(devWanderLip² / dep.rate)` so `dep.rate` cancels completely when summed over `dep.rate` samples
per second! -/
theorem unifiedWorld_roughnessCost_le_lipschitz (dep : Deployment H R) (p : UnifiedSpace H R)
    {plays : Fin R → ℕ → Option ℝ} {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u < 1)
    {r : Fin R} {k : ℕ} {x y z : ℝ}
    (hx0 : 0 ≤ x) (hk : plays r k = some x) (hk1 : plays r (k + 1) = some y)
    (hk2 : plays r (k + 2) = some z)
    (hstep1 : |y - x - 1| ≤ u) (hstep2 : |z - y - 1| ≤ u) :
    (unifiedWorld dep p).roughnessCost plays r k
      ≤ ENNReal.ofReal (
          2 * dep.rate * Real.exp (5 * maxClockLogRate) * ((z - y) - (y - x)) ^ 2
          + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
            * (devWanderLip (extractHyper p.1) dep none
                + devWanderLip (extractHyper p.1) dep (some (dep.device r))) ^ 2
            / dep.rate) := by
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
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  have hreg := extractRegular p.1 p.2
  have hvk : w.speed plays r k = some ((w.captured y - w.captured x)
      / ((w.speaker r).out (k + 1) - (w.speaker r).out k)) := by
    unfold World.speed; simp [hk, hk1, hxy.1, hxy.2]
  have hvk1 : w.speed plays r (k + 1) = some ((w.captured z - w.captured y)
      / ((w.speaker r).out (k + 2) - (w.speaker r).out (k + 1))) := by
    unfold World.speed; simp [hk1, hk2, hyz.1, hyz.2]
  unfold World.roughnessCost
  rw [hvk, hnc]; dsimp only; rw [hvk1]; dsimp only
  refine ENNReal.ofReal_le_ofReal ?_
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy.1
  have hzy_pos : 0 < z - y := sub_pos.mpr hyz.1
  have hdt1_pos : 0 < (w.speaker r).out (k + 1) - (w.speaker r).out k :=
    sub_pos.mpr ((w.speaker r).out_strictMono (Nat.lt_succ_self k))
  have hdt2_pos : 0 < (w.speaker r).out (k + 2) - (w.speaker r).out (k + 1) :=
    sub_pos.mpr ((w.speaker r).out_strictMono (Nat.lt_succ_self (k + 1)))
  set A_c1 := (w.captured y - w.captured x) / ((y - x) / dep.rate)
  set A_c2 := (w.captured z - w.captured y) / ((z - y) / dep.rate)
  set A_o1 := ((w.speaker r).out (k + 1) - (w.speaker r).out k) / (1 / dep.rate)
  set A_o2 := ((w.speaker r).out (k + 2) - (w.speaker r).out (k + 1)) / (1 / dep.rate)
  -- Global bounds `A_* ∈ [exp(-κ), exp(κ)]`.
  have hAc1_bd : Real.exp (-maxClockLogRate) ≤ A_c1 ∧ A_c1 ≤ Real.exp maxClockLogRate := by
    have h := unifiedWorld_captured_sub_bounds dep p hx0 hxy.1.le
    have hpos : 0 < (y - x) / dep.rate := div_pos hyx_pos dep.rate_pos
    exact ⟨(le_div_iff₀ hpos).mpr h.1, (div_le_iff₀ hpos).mpr h.2⟩
  have hAc2_bd : Real.exp (-maxClockLogRate) ≤ A_c2 ∧ A_c2 ≤ Real.exp maxClockLogRate := by
    have h := unifiedWorld_captured_sub_bounds dep p (hx0.trans hxy.1.le) hyz.1.le
    have hpos : 0 < (z - y) / dep.rate := div_pos hzy_pos dep.rate_pos
    exact ⟨(le_div_iff₀ hpos).mpr h.1, (div_le_iff₀ hpos).mpr h.2⟩
  have hAo1_bd : Real.exp (-maxClockLogRate) ≤ A_o1 ∧ A_o1 ≤ Real.exp maxClockLogRate := by
    have h := unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)
    have hc : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    rw [hc] at h
    have hpos : 0 < 1 / dep.rate := one_div_pos.mpr dep.rate_pos
    exact ⟨(le_div_iff₀ hpos).mpr h.1, (div_le_iff₀ hpos).mpr h.2⟩
  have hAo2_bd : Real.exp (-maxClockLogRate) ≤ A_o2 ∧ A_o2 ≤ Real.exp maxClockLogRate := by
    have h := unifiedWorld_out_sub_bounds dep p r (Nat.le_succ (k + 1))
    have hc : (((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) / dep.rate = 1 / dep.rate := by
      push_cast; ring
    rw [hc] at h
    have hpos : 0 < 1 / dep.rate := one_div_pos.mpr dep.rate_pos
    exact ⟨(le_div_iff₀ hpos).mpr h.1, (div_le_iff₀ hpos).mpr h.2⟩
  -- Lipschitz bound on `|A_c2 - A_c1|`.
  set Lc := devWanderLip θ dep none
  set Lo := devWanderLip θ dep (some (dep.device r))
  have hLc0 : 0 ≤ Lc := devWanderLip_nonneg θ dep none
  have hLo0 : 0 ≤ Lo := devWanderLip_nonneg θ dep (some (dep.device r))
  have hAc_diff : |A_c2 - A_c1| ≤ 10 * Real.exp (2 * maxClockLogRate) * Lc / dep.rate := by
    set nLo := ⌊x⌋₊
    set nHi := ⌊z⌋₊ + 1
    have hx_lo : (nLo : ℝ) ≤ x := Nat.floor_le hx0
    have h3 : (nHi : ℝ) = (⌊z⌋₊ : ℝ) + 1 := by dsimp only [nHi]; push_cast; rfl
    have hz_hi : z ≤ (nHi : ℝ) := by rw [h3]; exact (Nat.lt_floor_add_one z).le
    have hn_span : (nHi : ℝ) - (nLo : ℝ) ≤ 5 := by
      have h1 : x < (nLo : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (hx0.trans (hxy.1.le.trans hyz.1.le))
      have hfl_lt : ⌊z⌋₊ < nLo + 5 := by
        exact_mod_cast (show (⌊z⌋₊ : ℝ) < ((nLo + 5 : ℕ) : ℝ) by
          push_cast; linarith [h1, h2, hxy.2, hyz.2])
      have hle_nat : nHi ≤ nLo + 5 := by dsimp only [nHi]; omega
      have hle_real : (nHi : ℝ) ≤ ((nLo + 5 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      push_cast at hle_real
      linarith
    set t0 := w.source.capture nLo
    set t1 := w.source.capture nHi
    set f0 := PathSample.devLogRateAt θ ω dep none t0
    set δc := Lc * (t1 - t0)
    have hspan_t : t1 - t0 ≤ 5 * Real.exp maxClockLogRate / dep.rate := by
      have hnle : nLo ≤ nHi := by
        have : (nLo : ℝ) ≤ (nHi : ℝ) := hx_lo.trans (hxy.1.le.trans (hyz.1.le.trans hz_hi))
        exact_mod_cast this
      have hb := (unifiedWorld_capture_sub_bounds dep p hnle).2
      have hmul : Real.exp maxClockLogRate * (((nHi : ℝ) - (nLo : ℝ)) / dep.rate)
          ≤ Real.exp maxClockLogRate * (5 / dep.rate) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn_span dep.rate_pos.le)
          (Real.exp_pos _).le
      linarith [show Real.exp maxClockLogRate * (5 / dep.rate)
        = 5 * Real.exp maxClockLogRate / dep.rate by ring]
    have hstep_loc : ∀ m : ℕ, nLo ≤ m → m < nHi →
        Real.exp (-(f0 + δc)) / dep.rate ≤ w.source.capture (m + 1) - w.source.capture m
        ∧ w.source.capture (m + 1) - w.source.capture m ≤ Real.exp (-(f0 - δc)) / dep.rate := by
      intro m hmlo hmhi
      have hloc : ∀ t ∈ Set.Icc
            (PathSample.devTimeOf θ ω dep none 0 ((m : ℝ) / dep.rate))
            (PathSample.devTimeOf θ ω dep none 0 (((m + 1 : ℕ) : ℝ) / dep.rate)),
            |PathSample.devLogRateAt θ ω dep none t - f0| ≤ δc := fun t ht => by
        have ht_ge : t0 ≤ t := (w.source.capture_strictMono.monotone hmlo).trans ht.1
        have ht_le : t ≤ t1 := ht.2.trans (w.source.capture_strictMono.monotone hmhi)
        calc |PathSample.devLogRateAt θ ω dep none t - f0|
            ≤ Lc * |t - t0| := unifiedWorld_devLogRate_lipschitz θ ω hreg dep none t0 t
          _ = Lc * (t - t0) := by rw [abs_of_nonneg (sub_nonneg.mpr ht_ge)]
          _ ≤ Lc * (t1 - t0) := mul_le_mul_of_nonneg_left (by linarith) hLc0
      have hb := devTimeOf_sub_local_bounds dep p none 0
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) dep.rate_pos.le) hloc
      have hc : (((m + 1 : ℕ) : ℝ) / dep.rate) - ((m : ℝ) / dep.rate) = 1 / dep.rate := by
        push_cast; ring
      rw [hc, mul_one_div, mul_one_div] at hb
      exact hb
    have hloc1 := captured_sub_local_bounds hstep_loc hx_lo hxy.1.le (hyz.1.le.trans hz_hi)
    have hloc2 := captured_sub_local_bounds hstep_loc (hx_lo.trans hxy.1.le) hyz.1.le hz_hi
    have hA1_loc : Real.exp (-(f0 + δc)) ≤ A_c1 ∧ A_c1 ≤ Real.exp (-(f0 - δc)) := by
      have hpos : 0 < (y - x) / dep.rate := div_pos hyx_pos dep.rate_pos
      have hr1 : Real.exp (-(f0 + δc)) / dep.rate * (y - x)
          = Real.exp (-(f0 + δc)) * ((y - x) / dep.rate) := by ring
      have hr2 : Real.exp (-(f0 - δc)) / dep.rate * (y - x)
          = Real.exp (-(f0 - δc)) * ((y - x) / dep.rate) := by ring
      rw [hr1] at hloc1; rw [hr2] at hloc1
      exact ⟨(le_div_iff₀ hpos).mpr hloc1.1, (div_le_iff₀ hpos).mpr hloc1.2⟩
    have hA2_loc : Real.exp (-(f0 + δc)) ≤ A_c2 ∧ A_c2 ≤ Real.exp (-(f0 - δc)) := by
      have hpos : 0 < (z - y) / dep.rate := div_pos hzy_pos dep.rate_pos
      have hr1 : Real.exp (-(f0 + δc)) / dep.rate * (z - y)
          = Real.exp (-(f0 + δc)) * ((z - y) / dep.rate) := by ring
      have hr2 : Real.exp (-(f0 - δc)) / dep.rate * (z - y)
          = Real.exp (-(f0 - δc)) * ((z - y) / dep.rate) := by ring
      rw [hr1] at hloc2; rw [hr2] at hloc2
      exact ⟨(le_div_iff₀ hpos).mpr hloc2.1, (div_le_iff₀ hpos).mpr hloc2.2⟩
    have hrat21 : A_c2 ≤ Real.exp (2 * δc) * A_c1 := by
      have heq : Real.exp (-(f0 - δc)) = Real.exp (2 * δc) * Real.exp (-(f0 + δc)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc A_c2 ≤ Real.exp (-(f0 - δc)) := hA2_loc.2
        _ = Real.exp (2 * δc) * Real.exp (-(f0 + δc)) := heq
        _ ≤ Real.exp (2 * δc) * A_c1 := mul_le_mul_of_nonneg_left hA1_loc.1 (Real.exp_pos _).le
    have hrat12 : A_c1 ≤ Real.exp (2 * δc) * A_c2 := by
      have heq : Real.exp (-(f0 - δc)) = Real.exp (2 * δc) * Real.exp (-(f0 + δc)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc A_c1 ≤ Real.exp (-(f0 - δc)) := hA1_loc.2
        _ = Real.exp (2 * δc) * Real.exp (-(f0 + δc)) := heq
        _ ≤ Real.exp (2 * δc) * A_c2 := mul_le_mul_of_nonneg_left hA2_loc.1 (Real.exp_pos _).le
    have habs := abs_sub_le_of_exp_ratio ((Real.exp_pos _).trans_le hAc1_bd.1)
      ((Real.exp_pos _).trans_le hAc2_bd.1) hAc1_bd.2 hAc2_bd.2 hrat21 hrat12
    calc |A_c2 - A_c1| ≤ 2 * Real.exp maxClockLogRate * (Lc * (t1 - t0)) := habs
      _ ≤ 2 * Real.exp maxClockLogRate * (Lc * (5 * Real.exp maxClockLogRate / dep.rate)) := by
            gcongr
      _ = 10 * Real.exp (2 * maxClockLogRate) * Lc / dep.rate := by
            rw [show 2 * maxClockLogRate = maxClockLogRate + maxClockLogRate by ring, Real.exp_add]
            ring
  -- Lipschitz bound on `|A_o2 - A_o1|`.
  have hAo_diff : |A_o2 - A_o1| ≤ 4 * Real.exp (2 * maxClockLogRate) * Lo / dep.rate := by
    set t0 := (w.speaker r).out k
    set t1 := (w.speaker r).out (k + 2)
    set f0 := PathSample.devLogRateAt θ ω dep (some (dep.device r)) t0
    set δo := Lo * (t1 - t0)
    have hspan_t : t1 - t0 ≤ 2 * Real.exp maxClockLogRate / dep.rate := by
      have hb := (unifiedWorld_out_sub_bounds dep p r (show k ≤ k + 2 by omega)).2
      have hc : (((k + 2 : ℕ) : ℝ) - (k : ℝ)) / dep.rate = 2 / dep.rate := by push_cast; ring
      rw [hc] at hb
      linarith [show Real.exp maxClockLogRate * (2 / dep.rate)
        = 2 * Real.exp maxClockLogRate / dep.rate by ring]
    have hstep_o : ∀ m : ℕ, k ≤ m → m < k + 2 →
        Real.exp (-(f0 + δo)) ≤ ((w.speaker r).out (m + 1) - (w.speaker r).out m) / (1 / dep.rate)
        ∧ ((w.speaker r).out (m + 1) - (w.speaker r).out m) / (1 / dep.rate)
          ≤ Real.exp (-(f0 - δo)) := by
      intro m hmlo hmhi
      have hloc : ∀ t ∈ Set.Icc
            (PathSample.devTimeOf θ ω dep (some (dep.device r))
              (PathSample.devStartTime ω (dep.device r)) ((m : ℝ) / dep.rate))
            (PathSample.devTimeOf θ ω dep (some (dep.device r))
              (PathSample.devStartTime ω (dep.device r)) (((m + 1 : ℕ) : ℝ) / dep.rate)),
            |PathSample.devLogRateAt θ ω dep (some (dep.device r)) t - f0| ≤ δo := fun t ht => by
        have ht_ge : t0 ≤ t := ((w.speaker r).out_strictMono.monotone hmlo).trans ht.1
        have ht_le : t ≤ t1 := ht.2.trans ((w.speaker r).out_strictMono.monotone hmhi)
        calc |PathSample.devLogRateAt θ ω dep (some (dep.device r)) t - f0|
            ≤ Lo * |t - t0| :=
              unifiedWorld_devLogRate_lipschitz θ ω hreg dep (some (dep.device r)) t0 t
          _ = Lo * (t - t0) := by rw [abs_of_nonneg (sub_nonneg.mpr ht_ge)]
          _ ≤ Lo * (t1 - t0) := mul_le_mul_of_nonneg_left (by linarith) hLo0
      have hb := devTimeOf_sub_local_bounds dep p (some (dep.device r))
        (PathSample.devStartTime ω (dep.device r))
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) dep.rate_pos.le) hloc
      have hc : (((m + 1 : ℕ) : ℝ) / dep.rate) - ((m : ℝ) / dep.rate) = 1 / dep.rate := by
        push_cast; ring
      rw [hc] at hb
      have hpos : 0 < 1 / dep.rate := one_div_pos.mpr dep.rate_pos
      exact ⟨(le_div_iff₀ hpos).mpr hb.1, (div_le_iff₀ hpos).mpr hb.2⟩
    have hA1_loc := hstep_o k le_rfl (by omega)
    have hA2_loc := hstep_o (k + 1) (by omega) (by omega)
    have hrat21 : A_o2 ≤ Real.exp (2 * δo) * A_o1 := by
      have heq : Real.exp (-(f0 - δo)) = Real.exp (2 * δo) * Real.exp (-(f0 + δo)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc A_o2 ≤ Real.exp (-(f0 - δo)) := hA2_loc.2
        _ = Real.exp (2 * δo) * Real.exp (-(f0 + δo)) := heq
        _ ≤ Real.exp (2 * δo) * A_o1 := mul_le_mul_of_nonneg_left hA1_loc.1 (Real.exp_pos _).le
    have hrat12 : A_o1 ≤ Real.exp (2 * δo) * A_o2 := by
      have heq : Real.exp (-(f0 - δo)) = Real.exp (2 * δo) * Real.exp (-(f0 + δo)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc A_o1 ≤ Real.exp (-(f0 - δo)) := hA1_loc.2
        _ = Real.exp (2 * δo) * Real.exp (-(f0 + δo)) := heq
        _ ≤ Real.exp (2 * δo) * A_o2 := mul_le_mul_of_nonneg_left hA2_loc.1 (Real.exp_pos _).le
    have habs := abs_sub_le_of_exp_ratio ((Real.exp_pos _).trans_le hAo1_bd.1)
      ((Real.exp_pos _).trans_le hAo2_bd.1) hAo1_bd.2 hAo2_bd.2 hrat21 hrat12
    calc |A_o2 - A_o1| ≤ 2 * Real.exp maxClockLogRate * (Lo * (t1 - t0)) := habs
      _ ≤ 2 * Real.exp maxClockLogRate * (Lo * (2 * Real.exp maxClockLogRate / dep.rate)) := by
            gcongr
      _ = 4 * Real.exp (2 * maxClockLogRate) * Lo / dep.rate := by
            rw [show 2 * maxClockLogRate = maxClockLogRate + maxClockLogRate by ring, Real.exp_add]
            ring
  -- Assemble `v' - v = q2 * ((z - y) - (y - x)) + (q2 - q1) * (y - x)`.
  set q1 := A_c1 / A_o1
  set q2 := A_c2 / A_o2
  have hAo1_pos : 0 < A_o1 := (Real.exp_pos _).trans_le hAo1_bd.1
  have hAo2_pos : 0 < A_o2 := (Real.exp_pos _).trans_le hAo2_bd.1
  have hv_eq : (w.captured y - w.captured x) / ((w.speaker r).out (k + 1) - (w.speaker r).out k)
      = q1 * (y - x) := by
    dsimp only [q1, A_c1, A_o1]
    field_simp [dep.rate_pos.ne', hyx_pos.ne', hdt1_pos.ne']
  have hv'_eq : (w.captured z - w.captured y)
        / ((w.speaker r).out (k + 2) - (w.speaker r).out (k + 1))
      = q2 * (z - y) := by
    dsimp only [q2, A_c2, A_o2]
    field_simp [dep.rate_pos.ne', hzy_pos.ne', hdt2_pos.ne']
  have hq2_le : q2 ≤ Real.exp (2 * maxClockLogRate) := by
    dsimp only [q2]
    rw [div_le_iff₀ hAo2_pos]
    calc A_c2 ≤ Real.exp maxClockLogRate := hAc2_bd.2
      _ = Real.exp (2 * maxClockLogRate) * Real.exp (-maxClockLogRate) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * maxClockLogRate) * A_o2 :=
            mul_le_mul_of_nonneg_left hAo2_bd.1 (Real.exp_pos _).le
  have hq2_pos : 0 < q2 := div_pos ((Real.exp_pos _).trans_le hAc2_bd.1) hAo2_pos
  have hqdiff_abs : |q2 - q1| ≤ 10 * Real.exp (5 * maxClockLogRate) * (Lc + Lo) / dep.rate := by
    have hsplit : q2 - q1 = (A_c2 - A_c1) / A_o2 + A_c1 * (A_o1 - A_o2) / (A_o1 * A_o2) := by
      dsimp only [q1, q2]; field_simp [hAo1_pos.ne', hAo2_pos.ne']; ring
    rw [hsplit]
    have ht1 : |(A_c2 - A_c1) / A_o2| ≤ 10 * Real.exp (3 * maxClockLogRate) * Lc / dep.rate := by
      rw [abs_div, abs_of_pos hAo2_pos]
      calc |A_c2 - A_c1| / A_o2
          ≤ |A_c2 - A_c1| / Real.exp (-maxClockLogRate) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos _) hAo2_bd.1
        _ ≤ (10 * Real.exp (2 * maxClockLogRate) * Lc / dep.rate) / Real.exp (-maxClockLogRate) :=
            div_le_div_of_nonneg_right hAc_diff (Real.exp_pos _).le
        _ = 10 * Real.exp (3 * maxClockLogRate) * Lc / dep.rate := by
            rw [div_eq_mul_inv (10 * Real.exp (2 * maxClockLogRate) * Lc / dep.rate),
              Real.exp_neg, inv_inv,
              show 3 * maxClockLogRate = 2 * maxClockLogRate + maxClockLogRate by ring,
              Real.exp_add]
            ring
    have ht2 : |A_c1 * (A_o1 - A_o2) / (A_o1 * A_o2)|
        ≤ 4 * Real.exp (5 * maxClockLogRate) * Lo / dep.rate := by
      rw [abs_div, abs_mul, abs_of_pos ((Real.exp_pos _).trans_le hAc1_bd.1),
        abs_of_pos (mul_pos hAo1_pos hAo2_pos), abs_sub_comm]
      have hden_ge : Real.exp (-2 * maxClockLogRate) ≤ A_o1 * A_o2 := by
        rw [show -2 * maxClockLogRate = -maxClockLogRate + -maxClockLogRate by ring, Real.exp_add]
        exact mul_le_mul hAo1_bd.1 hAo2_bd.1 (Real.exp_pos _).le hAo1_pos.le
      calc A_c1 * |A_o2 - A_o1| / (A_o1 * A_o2)
          ≤ Real.exp maxClockLogRate * |A_o2 - A_o1| / Real.exp (-2 * maxClockLogRate) :=
            (div_le_div_of_nonneg_left (mul_nonneg ((Real.exp_pos _).trans_le hAc1_bd.1).le
              (abs_nonneg _)) (Real.exp_pos _) hden_ge).trans
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hAc1_bd.2 (abs_nonneg _)) (Real.exp_pos _).le)
        _ ≤ Real.exp maxClockLogRate * (4 * Real.exp (2 * maxClockLogRate) * Lo / dep.rate)
              / Real.exp (-2 * maxClockLogRate) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAo_diff (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = 4 * Real.exp (5 * maxClockLogRate) * Lo / dep.rate := by
            rw [div_eq_mul_inv,
              show -2 * maxClockLogRate = -(2 * maxClockLogRate) by ring,
              Real.exp_neg, inv_inv,
              show 5 * maxClockLogRate = maxClockLogRate + 2 * maxClockLogRate + 2 * maxClockLogRate
                by ring, Real.exp_add, Real.exp_add]
            ring
    have he35 : Real.exp (3 * maxClockLogRate) ≤ Real.exp (5 * maxClockLogRate) :=
      Real.exp_le_exp.mpr (by linarith [maxClockLogRate_pos])
    have hrp : 0 < dep.rate := dep.rate_pos
    have ht1' : 10 * Real.exp (3 * maxClockLogRate) * Lc / dep.rate
        ≤ 10 * Real.exp (5 * maxClockLogRate) * Lc / dep.rate := by gcongr
    have ht2' : 4 * Real.exp (5 * maxClockLogRate) * Lo / dep.rate
        ≤ 10 * Real.exp (5 * maxClockLogRate) * Lo / dep.rate := by
      have : 0 ≤ Real.exp (5 * maxClockLogRate) * Lo / dep.rate := by positivity
      linarith [show 4 * Real.exp (5 * maxClockLogRate) * Lo / dep.rate
        = 4 * (Real.exp (5 * maxClockLogRate) * Lo / dep.rate) by ring,
        show 10 * Real.exp (5 * maxClockLogRate) * Lo / dep.rate
        = 10 * (Real.exp (5 * maxClockLogRate) * Lo / dep.rate) by ring]
    calc |(A_c2 - A_c1) / A_o2 + A_c1 * (A_o1 - A_o2) / (A_o1 * A_o2)|
        ≤ |(A_c2 - A_c1) / A_o2| + |A_c1 * (A_o1 - A_o2) / (A_o1 * A_o2)| := abs_add_le _ _
      _ ≤ 10 * Real.exp (5 * maxClockLogRate) * Lc / dep.rate
          + 10 * Real.exp (5 * maxClockLogRate) * Lo / dep.rate := add_le_add (ht1.trans ht1')
            (ht2.trans ht2')
      _ = 10 * Real.exp (5 * maxClockLogRate) * (Lc + Lo) / dep.rate := by ring
  -- Now bound `(v' - v) ^ 2 / Δt`.
  have hsq_diff : (q2 * (z - y) - q1 * (y - x)) ^ 2
      ≤ 2 * Real.exp (4 * maxClockLogRate) * ((z - y) - (y - x)) ^ 2
        + 200 * (1 + u) ^ 2 * Real.exp (10 * maxClockLogRate) * (Lc + Lo) ^ 2 / dep.rate ^ 2 := by
    have hrew : q2 * (z - y) - q1 * (y - x) = q2 * ((z - y) - (y - x)) + (q2 - q1) * (y - x) := by
      ring
    rw [hrew]
    have hcs : (q2 * ((z - y) - (y - x)) + (q2 - q1) * (y - x)) ^ 2
        ≤ 2 * ((q2 * ((z - y) - (y - x))) ^ 2 + ((q2 - q1) * (y - x)) ^ 2) := by
      nlinarith [sq_nonneg (q2 * ((z - y) - (y - x)) - (q2 - q1) * (y - x))]
    have h1 : (q2 * ((z - y) - (y - x))) ^ 2
        ≤ Real.exp (4 * maxClockLogRate) * ((z - y) - (y - x)) ^ 2 := by
      rw [mul_pow]
      have hq2sq : q2 ^ 2 ≤ Real.exp (4 * maxClockLogRate) := by
        rw [show 4 * maxClockLogRate = 2 * maxClockLogRate + 2 * maxClockLogRate by ring,
          Real.exp_add, ← sq]
        exact pow_le_pow_left₀ hq2_pos.le hq2_le 2
      exact mul_le_mul_of_nonneg_right hq2sq (sq_nonneg _)
    have h2 : ((q2 - q1) * (y - x)) ^ 2
        ≤ 100 * (1 + u) ^ 2 * Real.exp (10 * maxClockLogRate) * (Lc + Lo) ^ 2 / dep.rate ^ 2 := by
      rw [mul_pow]
      have hqdsq : (q2 - q1) ^ 2
          ≤ (10 * Real.exp (5 * maxClockLogRate) * (Lc + Lo) / dep.rate) ^ 2 := by
        rw [← sq_abs (q2 - q1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hqdiff_abs 2
      have hyxsq : (y - x) ^ 2 ≤ (1 + u) ^ 2 := by
        have := (abs_le.mp hstep1).2
        exact pow_le_pow_left₀ hyx_pos.le (by linarith) 2
      calc (q2 - q1) ^ 2 * (y - x) ^ 2
          ≤ (10 * Real.exp (5 * maxClockLogRate) * (Lc + Lo) / dep.rate) ^ 2 * (1 + u) ^ 2 :=
            mul_le_mul hqdsq hyxsq (sq_nonneg _) (sq_nonneg _)
        _ = 100 * (1 + u) ^ 2 * Real.exp (10 * maxClockLogRate) * (Lc + Lo) ^ 2 / dep.rate ^ 2 := by
            rw [div_pow, mul_pow, mul_pow,
              show 10 * maxClockLogRate = 5 * maxClockLogRate + 5 * maxClockLogRate by ring,
              Real.exp_add, ← sq]
            ring
    have h2mul : 2 * (100 * (1 + u) ^ 2 * Real.exp (10 * maxClockLogRate) * (Lc + Lo) ^ 2
          / dep.rate ^ 2)
        = 200 * (1 + u) ^ 2 * Real.exp (10 * maxClockLogRate) * (Lc + Lo) ^ 2 / dep.rate ^ 2 := by
      ring
    linarith [hcs, h1, h2, h2mul]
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
  rw [hv_eq, hv'_eq]
  calc (q2 * (z - y) - q1 * (y - x)) ^ 2
        / (((w.speaker r).out (k + 1) + (w.speaker r).out (k + 2)
          - (w.speaker r).out k - (w.speaker r).out (k + 1)) / 2)
      ≤ (2 * Real.exp (4 * maxClockLogRate) * ((z - y) - (y - x)) ^ 2
          + 200 * (1 + u) ^ 2 * Real.exp (10 * maxClockLogRate) * (Lc + Lo) ^ 2 / dep.rate ^ 2)
        / (Real.exp (-maxClockLogRate) / dep.rate) :=
          (div_le_div_of_nonneg_left (sq_nonneg _) hdt_pos hdt_ge).trans
            (div_le_div_of_nonneg_right hsq_diff hdt_pos.le)
    _ = 2 * dep.rate * Real.exp (5 * maxClockLogRate) * ((z - y) - (y - x)) ^ 2
          + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) * (Lc + Lo) ^ 2 / dep.rate := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, Real.exp_neg, inv_inv,
            show 5 * maxClockLogRate = 4 * maxClockLogRate + maxClockLogRate by ring,
            show 11 * maxClockLogRate = 10 * maxClockLogRate + maxClockLogRate by ring,
            Real.exp_add, Real.exp_add]
          field_simp [dep.rate_pos.ne']

/-- Squared pace change `((z - y) - (y - x))²` on a continuous triple `(k, k + 1, k + 2)`, and `0`
otherwise. -/
def paceChangeSq (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  match plays r k, plays r (k + 1), plays r (k + 2) with
  | some x, some y, some z => ENNReal.ofReal (((z - y) - (y - x)) ^ 2)
  | _, _, _ => 0

/-- Maximum squared combined oscillator-wander Lipschitz constant across all speakers of `dep`. -/
def maxDevWanderLipSq (dep : Deployment H R) (θ : HyperPaths H R) : ℝ :=
  ∑ r : Fin R, (devWanderLip θ dep none + devWanderLip θ dep (some (dep.device r))) ^ 2

omit [DecidableEq H] in
theorem maxDevWanderLipSq_nonneg (dep : Deployment H R) (θ : HyperPaths H R) :
    0 ≤ maxDevWanderLipSq dep θ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Three-way accrued roughness decomposition on `UnifiedWorld`:** splits `w.accruedOutputs
(w.roughnessCost plays) T` into:
1. Continuous-triple LQR pace-change squared sum (`2 * dep.rate * exp (5κ) * paceChangeSq`),
2. Smooth clock-wander Lipschitz term (`200 * (1 + u)² * exp (11κ) * maxDevWanderLipSq / dep.rate`),
3. Discontinuity-boundary jumps (`unifiedJumpRoughCap dep u * (discontinuities + 1)`). -/
theorem unifiedWorld_accruedOutputs_roughness_split_le (dep : Deployment H R) (p : UnifiedSpace H R)
    {plays : Fin R → ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hstep : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u)
    (hcont_of_some : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y →
      x < y ∧ y < x + 2)
    (hcausal : ∀ r k x, plays r k = some x → 0 ≤ x) (T : Time) :
    let w := unifiedWorld dep p
    let θ := extractHyper p.1
    w.accruedOutputs (w.roughnessCost plays) T
      ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
          * w.accruedOutputs (paceChangeSq plays) T
        + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
            * maxDevWanderLipSq dep θ / dep.rate)
          * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        + ENNReal.ofReal (unifiedJumpRoughCap dep u)
          * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1) := by
  intro w θ
  set cPace : ℝ≥0∞ := ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
  set cLip : ℝ≥0∞ := ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
    * maxDevWanderLipSq dep θ / dep.rate)
  set cJump : ℝ≥0∞ := ENNReal.ofReal (unifiedJumpRoughCap dep u)
  -- Pointwise bound at `(r, k)` using `discontinuityAt (plays r) (k + 1)` for jump boundaries.
  have hpt : ∀ r : Fin R, ∀ k : ℕ,
      w.roughnessCost plays r k
        ≤ cPace * paceChangeSq plays r k
          + cLip
          + cJump * (discontinuityAt (plays r) (k + 1) : ℝ≥0∞) := fun r k => by
    cases hk : plays r k with
    | none =>
        have h0 : w.roughnessCost plays r k = 0 := by
          unfold World.roughnessCost World.speed; simp [hk]
        rw [h0]; exact zero_le
    | some x =>
        cases hk1 : plays r (k + 1) with
        | none =>
            have h0 : w.roughnessCost plays r k = 0 := by
              unfold World.roughnessCost World.speed; simp [hk, hk1]
            rw [h0]; exact zero_le
        | some y =>
            cases hk2 : plays r (k + 2) with
            | none =>
                have hdisc1 : discontinuityAt (plays r) (k + 1) = 1 := by
                  unfold discontinuityAt
                  have h1 : (plays r (k + 1)).isSome := by simp [hk1]
                  have h2 : ¬ PlaysContinuously (plays r) (k + 1) := by
                    rintro ⟨_, _, _, h2', _, _⟩; rw [hk2] at h2'; cases h2'
                  simp [h1, h2]
                rw [hdisc1, Nat.cast_one, mul_one]
                refine (unifiedWorld_roughnessCost_le_jumpCap dep p hu0 hu1 hstep hcausal r k).trans
                  ?_
                exact le_add_left le_rfl
            | some z =>
                obtain ⟨hxy1, hxy2⟩ := hcont_of_some r k x y hk hk1
                obtain ⟨hyz1, hyz2⟩ := hcont_of_some r (k + 1) y z hk1 hk2
                have hs1 : |y - x - 1| ≤ u := hstep r k x y hk hk1 hxy1 hxy2
                have hs2 : |z - y - 1| ≤ u := hstep r (k + 1) y z hk1 hk2 hyz1 hyz2
                have hlip := unifiedWorld_roughnessCost_le_lipschitz dep p hu0 hu1
                  (hcausal r k x hk) hk hk1 hk2 hs1 hs2
                have hpc : paceChangeSq plays r k = ENNReal.ofReal (((z - y) - (y - x)) ^ 2) := by
                  simp [paceChangeSq, hk, hk1, hk2]
                have hle_sum : (devWanderLip θ dep none
                      + devWanderLip θ dep (some (dep.device r))) ^ 2
                    ≤ maxDevWanderLipSq dep θ :=
                  Finset.single_le_sum
                    (f := fun r' : Fin R => (devWanderLip θ dep none
                      + devWanderLip θ dep (some (dep.device r'))) ^ 2)
                    (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
                refine hlip.trans ?_
                have hrp : 0 < dep.rate := dep.rate_pos
                have hadd : ENNReal.ofReal (
                      2 * dep.rate * Real.exp (5 * maxClockLogRate) * ((z - y) - (y - x)) ^ 2
                      + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                        * (devWanderLip θ dep none
                            + devWanderLip θ dep (some (dep.device r))) ^ 2
                        / dep.rate)
                    ≤ cPace * paceChangeSq plays r k + cLip := by
                  rw [ENNReal.ofReal_add (by positivity) (by positivity), hpc]
                  refine add_le_add ?_ ?_
                  · rw [ENNReal.ofReal_mul (by positivity)]
                  · refine ENNReal.ofReal_le_ofReal ?_
                    gcongr
                exact hadd.trans (le_add_right le_rfl)
  -- Shift `discontinuityAt (plays r) (k + 1)` to `discontinuityAt (plays r) k + 1` on `out < T`.
  have hshift : ∀ r : Fin R,
      (∑' k : ℕ, if (w.speaker r).out k < T
          then (discontinuityAt (plays r) (k + 1) : ℝ≥0∞) else 0)
        ≤ (∑' k : ℕ, if (w.speaker r).out k < T
            then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) + 1 := fun r => by
    by_cases hex : ∃ k : ℕ, (w.speaker r).out k < T
    · set B : ℝ := dep.rate * Real.exp maxClockLogRate
        * (max 0 T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
      set K : ℕ := ⌈B⌉₊ + 1
      have hout_ge : ∀ k ≥ K, ¬ (w.speaker r).out k < T := fun k hk hlt => by
        have hlt' : (w.speaker r).out k < max 0 T := lt_of_lt_of_le hlt (le_max_right _ _)
        have hbd := unifiedWorld_out_lt_bound dep p r hlt'
        have h1 : max 0 T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
            ≤ max 0 T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
          linarith [le_max_right (0 : ℝ) (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
        have h2 : dep.rate * Real.exp maxClockLogRate
              * (max 0 T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
        have hK : B ≤ (K : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast Nat.le_succ _)
        have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have hsupp1 : ∀ k : ℕ, k ∉ Finset.range K →
          (if (w.speaker r).out k < T
            then (discontinuityAt (plays r) (k + 1) : ℝ≥0∞) else 0) = 0 := fun k hk =>
        ite_eq_right (hout_ge k (not_lt.mp (Finset.mem_range.not.mp hk)))
      have hsupp0 : ∀ k : ℕ, k ∉ Finset.range K →
          (if (w.speaker r).out k < T
            then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) = 0 := fun k hk =>
        ite_eq_right (hout_ge k (not_lt.mp (Finset.mem_range.not.mp hk)))
      rw [tsum_eq_sum hsupp1, tsum_eq_sum hsupp0]
      set S := (Finset.range K).filter fun k => (w.speaker r).out k < T
      have hS_ne : S.Nonempty := by
        obtain ⟨k₀, hk₀⟩ := hex
        have hk₀_lt : k₀ < K := by by_contra hge; exact hout_ge k₀ (not_lt.mp hge) hk₀
        exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀_lt, hk₀⟩⟩
      set M := S.max' hS_ne
      have hM_lt : (w.speaker r).out M < T := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hS_eq : S = Finset.range (M + 1) := by
        ext k; simp only [S, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hk
          exact Nat.lt_succ_of_le (Finset.le_max' S k
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hk.2⟩))
        · intro hk
          have hle : k ≤ M := Nat.lt_succ_iff.mp hk
          have hltT : (w.speaker r).out k < T :=
            ((w.speaker r).out_strictMono.monotone hle).trans_lt hM_lt
          have hM_ltK : M < K :=
            Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).1
          exact ⟨lt_of_le_of_lt hle hM_ltK, hltT⟩
      have hrew1 : ∑ k ∈ Finset.range K, (if (w.speaker r).out k < T
            then (discontinuityAt (plays r) (k + 1) : ℝ≥0∞) else 0)
          = ∑ k ∈ Finset.range (M + 1), (discontinuityAt (plays r) (k + 1) : ℝ≥0∞) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr hS_eq fun _ _ => rfl
      have hrew0 : ∑ k ∈ Finset.range K, (if (w.speaker r).out k < T
            then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
          = ∑ k ∈ Finset.range (M + 1), (discontinuityAt (plays r) k : ℝ≥0∞) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr hS_eq fun _ _ => rfl
      rw [hrew1, hrew0, Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast : (discontinuityAt (plays r) (M + 1) : ℝ≥0∞) ≤ 1 := by
        unfold discontinuityAt; split_ifs <;> simp
      have h0le : (0 : ℝ≥0∞) ≤ (discontinuityAt (plays r) 0 : ℝ≥0∞) := zero_le
      calc (∑ k ∈ Finset.range M, (discontinuityAt (plays r) (k + 1) : ℝ≥0∞))
              + (discontinuityAt (plays r) (M + 1) : ℝ≥0∞)
          ≤ (∑ k ∈ Finset.range M, (discontinuityAt (plays r) (k + 1) : ℝ≥0∞)) + 1 :=
            add_le_add le_rfl hlast
        _ ≤ (∑ k ∈ Finset.range M, (discontinuityAt (plays r) (k + 1) : ℝ≥0∞))
              + (discontinuityAt (plays r) 0 : ℝ≥0∞) + 1 := by
            rw [add_assoc]; exact add_le_add le_rfl (le_add_self)
    · push Not at hex
      have h0 : (∑' k : ℕ, if (w.speaker r).out k < T
          then (discontinuityAt (plays r) (k + 1) : ℝ≥0∞) else 0) = 0 :=
        tsum_eq_zero_iff.mpr fun k => ite_eq_right (not_lt.mpr (hex k))
      rw [h0]; exact zero_le
  by_cases hR : R = 0
  · subst hR; simp [World.accruedOutputs]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hper_r : ∀ r : Fin R,
        (∑' k : ℕ, if (w.speaker r).out k < T then w.roughnessCost plays r k else 0)
        ≤ cPace * (∑' k : ℕ, if (w.speaker r).out k < T then paceChangeSq plays r k else 0)
          + cLip * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
          + cJump * ((∑' k : ℕ, if (w.speaker r).out k < T
              then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) + 1) := fun r => by
      calc (∑' k : ℕ, if (w.speaker r).out k < T then w.roughnessCost plays r k else 0)
          ≤ ∑' k : ℕ, ((if (w.speaker r).out k < T then cPace * paceChangeSq plays r k else 0)
              + (if (w.speaker r).out k < T then cLip * 1 else 0)
              + (if (w.speaker r).out k < T
                  then cJump * (discontinuityAt (plays r) (k + 1) : ℝ≥0∞) else 0)) := by
              refine tsum_le_tsum fun k => ?_
              split_ifs
              · simpa [mul_one] using hpt r k
              · simp
        _ = (∑' k : ℕ, if (w.speaker r).out k < T then cPace * paceChangeSq plays r k else 0)
            + (∑' k : ℕ, if (w.speaker r).out k < T then cLip * 1 else 0)
            + (∑' k : ℕ, if (w.speaker r).out k < T
                then cJump * (discontinuityAt (plays r) (k + 1) : ℝ≥0∞) else 0) := by
              rw [tsum_add, tsum_add]
        _ = cPace * (∑' k : ℕ, if (w.speaker r).out k < T then paceChangeSq plays r k else 0)
            + cLip * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
            + cJump * (∑' k : ℕ, if (w.speaker r).out k < T
                then (discontinuityAt (plays r) (k + 1) : ℝ≥0∞) else 0) := by
              congr 1
              · congr 1
                · rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k => by split_ifs <;> simp
                · rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k => by split_ifs <;> simp
              · rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k => by split_ifs <;> simp
        _ ≤ _ := by gcongr; exact hshift r
    unfold World.accruedOutputs
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (∑' k : ℕ, if (w.speaker r).out k < T then w.roughnessCost plays r k else 0)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (cPace * (∑' k : ℕ, if (w.speaker r).out k < T then paceChangeSq plays r k else 0)
              + cLip * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
              + cJump * ((∑' k : ℕ, if (w.speaker r).out k < T
                  then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) + 1)) := by
            gcongr with r _; exact hper_r r
      _ = cPace * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ∑' k : ℕ, if (w.speaker r).out k < T then paceChangeSq plays r k else 0)
          + cLip * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
          + cJump * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (∑' k : ℕ, if (w.speaker r).out k < T
                then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) + 1) := by
            have hjump_sum : ∑ r : Fin R, ((∑' k : ℕ, if (w.speaker r).out k < T
                  then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) + 1)
                = (∑ r : Fin R, ∑' k : ℕ, if (w.speaker r).out k < T
                  then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) + (R : ℝ≥0∞) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hjump_sum, mul_add, mul_add, mul_add, mul_add]
            have hinv : (R : ℝ≥0∞)⁻¹ * (cJump * (R : ℝ≥0∞)) = cJump := by
              rw [mul_left_comm, ENNReal.inv_mul_cancel hR_ne0 hR_top, mul_one]
            rw [hinv]
            ring

end LipschitzRoughness

/-! ## Section 3: Closed-form hyperprior second moment of `devWanderLip` -/

section DevWanderMoment

private theorem lintegral_exp_gaussian_coord (s : ℝ) {g : HyperSpace H R → ℝ}
    (hm : Measurable g) (hlaw : Measure.map g hyperMeasure = gaussianReal 0 1) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (s * g θ)) ∂hyperMeasure
      = ENNReal.ofReal (Real.exp (s ^ 2 / 2)) := by
  have hfm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (s * x)) := by fun_prop
  have hmap := lintegral_map hfm hm (μ := hyperMeasure)
  rw [hlaw] at hmap
  rw [← hmap]
  have hint : Integrable (fun x : ℝ => Real.exp (s * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal s
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have hval := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) s
  unfold mgf at hval
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul, id_eq] at hval
  exact congrArg ENNReal.ofReal hval

private theorem lintegral_logNorm_ratio_sq {g₁ g₂ : HyperSpace H R → ℝ}
    (hm₁ : Measurable g₁) (hm₂ : Measurable g₂)
    (h1 : Measure.map g₁ hyperMeasure = gaussianReal 0 1)
    (h2 : Measure.map g₂ hyperMeasure = gaussianReal 0 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((2 * PathSample.logNorm (Real.log a) (2 / 5) (g₁ θ)
          / PathSample.logNorm (Real.log b) (2 / 5) (g₂ θ)) ^ 2) ∂hyperMeasure
      ≤ ENNReal.ofReal (4 * (a / b) ^ 2 * Real.exp (32 / 25)) := by
  have hpt : ∀ θ : HyperSpace H R,
      ENNReal.ofReal ((2 * PathSample.logNorm (Real.log a) (2 / 5) (g₁ θ)
          / PathSample.logNorm (Real.log b) (2 / 5) (g₂ θ)) ^ 2)
      ≤ ENNReal.ofReal (2 * (a / b) ^ 2) * (ENNReal.ofReal (Real.exp ((8 / 5) * g₁ θ))
          + ENNReal.ofReal (Real.exp (-(8 / 5) * g₂ θ))) := fun θ => by
    have hrew : (2 * PathSample.logNorm (Real.log a) (2 / 5) (g₁ θ)
          / PathSample.logNorm (Real.log b) (2 / 5) (g₂ θ)) ^ 2
        = 4 * (a / b) ^ 2 * (Real.exp ((4 / 5) * g₁ θ) * Real.exp (-(4 / 5) * g₂ θ)) := by
      unfold PathSample.logNorm
      rw [Real.exp_add, Real.exp_add, Real.exp_log ha, Real.exp_log hb, div_pow, mul_pow, mul_pow,
        mul_pow, div_eq_mul_inv, mul_inv, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        ← Real.exp_neg]
      push_cast
      rw [show (2 : ℝ) * (2 / 5 * g₁ θ) = 4 / 5 * g₁ θ by ring,
        show -(2 * (2 / 5 * g₂ θ)) = -(4 / 5) * g₂ θ by ring]
      ring
    have ham : 2 * (Real.exp ((4 / 5) * g₁ θ) * Real.exp (-(4 / 5) * g₂ θ))
        ≤ Real.exp ((8 / 5) * g₁ θ) + Real.exp (-(8 / 5) * g₂ θ) := by
      have hsq1 : (Real.exp ((4 / 5) * g₁ θ)) ^ 2 = Real.exp ((8 / 5) * g₁ θ) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq2 : (Real.exp (-(4 / 5) * g₂ θ)) ^ 2 = Real.exp (-(8 / 5) * g₂ θ) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith [sq_nonneg (Real.exp ((4 / 5) * g₁ θ) - Real.exp (-(4 / 5) * g₂ θ)), hsq1, hsq2]
    rw [hrew, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hab0 : 0 ≤ (a / b) ^ 2 := sq_nonneg _
    nlinarith
  have hm_e1 : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp ((8 / 5) * g₁ θ)) :=
    (Real.measurable_exp.comp (measurable_const.mul hm₁)).ennreal_ofReal
  have hm_e2 : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (-(8 / 5) * g₂ θ)) :=
    (Real.measurable_exp.comp (measurable_const.mul hm₂)).ennreal_ofReal
  calc ∫⁻ θ, ENNReal.ofReal ((2 * PathSample.logNorm (Real.log a) (2 / 5) (g₁ θ)
          / PathSample.logNorm (Real.log b) (2 / 5) (g₂ θ)) ^ 2) ∂hyperMeasure
      ≤ ∫⁻ θ, ENNReal.ofReal (2 * (a / b) ^ 2) * (ENNReal.ofReal (Real.exp ((8 / 5) * g₁ θ))
          + ENNReal.ofReal (Real.exp (-(8 / 5) * g₂ θ))) ∂hyperMeasure := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * (a / b) ^ 2)
          * ((∫⁻ θ, ENNReal.ofReal (Real.exp ((8 / 5) * g₁ θ)) ∂hyperMeasure)
            + (∫⁻ θ, ENNReal.ofReal (Real.exp (-(8 / 5) * g₂ θ)) ∂hyperMeasure)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm_e1]
    _ = ENNReal.ofReal (2 * (a / b) ^ 2)
          * (ENNReal.ofReal (Real.exp (32 / 25)) + ENNReal.ofReal (Real.exp (32 / 25))) := by
          rw [lintegral_exp_gaussian_coord (8 / 5) hm₁ h1,
            lintegral_exp_gaussian_coord (-(8 / 5)) hm₂ h2]
          congr 2 <;> norm_num
    _ = ENNReal.ofReal (4 * (a / b) ^ 2 * Real.exp (32 / 25)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- Explicit closed-form `hyperMeasure` second-moment bound for the combined oscillator-wander
Lipschitz constant of any pair of audio devices: `≤ 1 / 10 ^ 10`. -/
theorem lintegral_devWanderLip_pair_sq_le (dep : Deployment H R) (r : Fin R) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((devWanderLip (extractHyper θ) dep none
          + devWanderLip (extractHyper θ) dep (some (dep.device r))) ^ 2)
        ∂hyperMeasure
      ≤ ENNReal.ofReal (1 / 10 ^ 10) := by
  have hexp32 : Real.exp (32 / 25 : ℝ) ≤ 4 := by
    have hbd := Real.exp_bound (x := (16 / 25 : ℝ)) (n := 4) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hbd
    have habs := (abs_le.mp hbd).2
    norm_num [Nat.factorial] at habs
    have h16 : Real.exp (16 / 25 : ℝ) ≤ 2 := by linarith
    have hsq : Real.exp (32 / 25 : ℝ) = Real.exp (16 / 25 : ℝ) * Real.exp (16 / 25 : ℝ) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsq]; nlinarith [Real.exp_pos (16 / 25 : ℝ)]
  have hcs8 : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : ℝ,
      (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) ^ 2
        ≤ 8 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 + a8 ^ 2) := by
    intro a1 a2 a3 a4 a5 a6 a7 a8
    have h2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by
      nlinarith [sq_nonneg (x - y)]
    have h4 : ∀ x1 x2 x3 x4 : ℝ, (x1 + x2 + x3 + x4) ^ 2
        ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := fun x1 x2 x3 x4 => by
      have ha := h2 (x1 + x2) (x3 + x4)
      have hb := h2 x1 x2
      have hc := h2 x3 x4
      linarith
    have h1 := h2 (a1 + a2 + a3 + a4) (a5 + a6 + a7 + a8)
    have h3 := h4 a1 a2 a3 a4
    have h5 := h4 a5 a6 a7 a8
    linarith [show a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8
      = (a1 + a2 + a3 + a4) + (a5 + a6 + a7 + a8) by ring]
  set B0 : ℝ := 4 * ((1 / 200000 : ℝ) / 300) ^ 2 * 4
  have hterm_host : ∀ (h : H) (k : Fin 2),
      ∫⁻ θ : HyperSpace H R,
          ENNReal.ofReal ((2 * PathSample.hostWanderAmp (extractHyper θ) h k
            / PathSample.hostWanderTime (extractHyper θ) h k) ^ 2) ∂hyperMeasure
        ≤ ENNReal.ofReal B0 := fun h k => by
    have hlawA : Measure.map (fun θ : HyperSpace H R => θ (.hostWanderAmpG h k)) hyperMeasure
        = gaussianReal 0 1 :=
      (measurePreserving_eval_infinitePi hyperCoordLaw
        (HyperCoord.hostWanderAmpG (H := H) (R := R) h k)).map_eq
    have hlawT : Measure.map (fun θ : HyperSpace H R => θ (.hostWanderTimeG h k)) hyperMeasure
        = gaussianReal 0 1 :=
      (measurePreserving_eval_infinitePi hyperCoordLaw
        (HyperCoord.hostWanderTimeG (H := H) (R := R) h k)).map_eq
    fin_cases k
    · have h1 := lintegral_logNorm_ratio_sq
        (measurable_pi_apply (HyperCoord.hostWanderAmpG (H := H) (R := R) h 0))
        (measurable_pi_apply (HyperCoord.hostWanderTimeG (H := H) (R := R) h 0))
        hlawA hlawT (1 / 200000) 300 (by norm_num) (by norm_num)
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [B0]; nlinarith [hexp32]
    · have h1 := lintegral_logNorm_ratio_sq
        (measurable_pi_apply (HyperCoord.hostWanderAmpG (H := H) (R := R) h 1))
        (measurable_pi_apply (HyperCoord.hostWanderTimeG (H := H) (R := R) h 1))
        hlawA hlawT (1 / 200000) 1200 (by norm_num) (by norm_num)
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [B0]; nlinarith [hexp32]
  have hterm_dev : ∀ (x : Option (Fin R)) (k : Fin 2),
      ∫⁻ θ : HyperSpace H R,
          ENNReal.ofReal ((2 * PathSample.devWanderAmp (extractHyper θ) x k
            / PathSample.devWanderTime (extractHyper θ) x k) ^ 2) ∂hyperMeasure
        ≤ ENNReal.ofReal B0 := fun x k => by
    have hlawA : Measure.map (fun θ : HyperSpace H R => θ (.devWanderAmpG x k)) hyperMeasure
        = gaussianReal 0 1 :=
      (measurePreserving_eval_infinitePi hyperCoordLaw
        (HyperCoord.devWanderAmpG (H := H) (R := R) x k)).map_eq
    have hlawT : Measure.map (fun θ : HyperSpace H R => θ (.devWanderTimeG x k)) hyperMeasure
        = gaussianReal 0 1 :=
      (measurePreserving_eval_infinitePi hyperCoordLaw
        (HyperCoord.devWanderTimeG (H := H) (R := R) x k)).map_eq
    fin_cases k
    · have h1 := lintegral_logNorm_ratio_sq
        (measurable_pi_apply (HyperCoord.devWanderAmpG (H := H) (R := R) x 0))
        (measurable_pi_apply (HyperCoord.devWanderTimeG (H := H) (R := R) x 0))
        hlawA hlawT (1 / 200000) 300 (by norm_num) (by norm_num)
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [B0]; nlinarith [hexp32]
    · have h1 := lintegral_logNorm_ratio_sq
        (measurable_pi_apply (HyperCoord.devWanderAmpG (H := H) (R := R) x 1))
        (measurable_pi_apply (HyperCoord.devWanderTimeG (H := H) (R := R) x 1))
        hlawA hlawT (1 / 200000) 1200 (by norm_num) (by norm_num)
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [B0]; nlinarith [hexp32]
  set fH : H → Fin 2 → HyperSpace H R → ℝ := fun h k θ =>
    2 * PathSample.hostWanderAmp (extractHyper θ) h k
      / PathSample.hostWanderTime (extractHyper θ) h k
  set fD : Option (Fin R) → Fin 2 → HyperSpace H R → ℝ := fun x k θ =>
    2 * PathSample.devWanderAmp (extractHyper θ) x k
      / PathSample.devWanderTime (extractHyper θ) x k
  have hmH : ∀ h k, Measurable fun θ : HyperSpace H R => ENNReal.ofReal ((fH h k θ) ^ 2) := by
    intro h k
    change Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal ((2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
        / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
          + (2 / 5) * θ (.hostWanderTimeG h k))) ^ 2)
    fun_prop
  have hmD : ∀ x k, Measurable fun θ : HyperSpace H R => ENNReal.ofReal ((fD x k θ) ^ 2) := by
    intro x k
    change Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal ((2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
        / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
          + (2 / 5) * θ (.devWanderTimeG x k))) ^ 2)
    fun_prop
  have hpt : ∀ θ : HyperSpace H R,
      ENNReal.ofReal ((devWanderLip (extractHyper θ) dep none
          + devWanderLip (extractHyper θ) dep (some (dep.device r))) ^ 2)
      ≤ ENNReal.ofReal 8 * (
          ENNReal.ofReal ((fH dep.sender 0 θ) ^ 2)
          + ENNReal.ofReal ((fH dep.sender 1 θ) ^ 2)
          + ENNReal.ofReal ((fD none 0 θ) ^ 2)
          + ENNReal.ofReal ((fD none 1 θ) ^ 2)
          + ENNReal.ofReal ((fH (dep.host (dep.device r)) 0 θ) ^ 2)
          + ENNReal.ofReal ((fH (dep.host (dep.device r)) 1 θ) ^ 2)
          + ENNReal.ofReal ((fD (some (dep.device r)) 0 θ) ^ 2)
          + ENNReal.ofReal ((fD (some (dep.device r)) 1 θ) ^ 2)) := fun θ => by
    have hexp : devWanderLip (extractHyper θ) dep none
          + devWanderLip (extractHyper θ) dep (some (dep.device r))
        = fH dep.sender 0 θ + fH dep.sender 1 θ + fD none 0 θ + fD none 1 θ
          + fH (dep.host (dep.device r)) 0 θ + fH (dep.host (dep.device r)) 1 θ
          + fD (some (dep.device r)) 0 θ + fD (some (dep.device r)) 1 θ := by
      unfold devWanderLip hostWanderLip ownDevWanderLip PathSample.devHost
      simp only [Fin.sum_univ_two, fH, fD]; ring
    rw [hexp]
    refine (ENNReal.ofReal_le_ofReal (hcs8 _ _ _ _ _ _ _ _)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hsum_int : ∫⁻ θ : HyperSpace H R, (
          ENNReal.ofReal ((fH dep.sender 0 θ) ^ 2)
          + ENNReal.ofReal ((fH dep.sender 1 θ) ^ 2)
          + ENNReal.ofReal ((fD none 0 θ) ^ 2)
          + ENNReal.ofReal ((fD none 1 θ) ^ 2)
          + ENNReal.ofReal ((fH (dep.host (dep.device r)) 0 θ) ^ 2)
          + ENNReal.ofReal ((fH (dep.host (dep.device r)) 1 θ) ^ 2)
          + ENNReal.ofReal ((fD (some (dep.device r)) 0 θ) ^ 2)
          + ENNReal.ofReal ((fD (some (dep.device r)) 1 θ) ^ 2)) ∂hyperMeasure
      ≤ ENNReal.ofReal (8 * B0) := by
    rw [lintegral_add_right _ (hmD _ 1), lintegral_add_right _ (hmD _ 0),
      lintegral_add_right _ (hmH _ 1), lintegral_add_right _ (hmH _ 0),
      lintegral_add_right _ (hmD _ 1), lintegral_add_right _ (hmD _ 0),
      lintegral_add_right _ (hmH _ 1)]
    have h1 := hterm_host dep.sender 0
    have h2 := hterm_host dep.sender 1
    have h3 := hterm_dev none 0
    have h4 := hterm_dev none 1
    have h5 := hterm_host (dep.host (dep.device r)) 0
    have h6 := hterm_host (dep.host (dep.device r)) 1
    have h7 := hterm_dev (some (dep.device r)) 0
    have h8 := hterm_dev (some (dep.device r)) 1
    have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
    calc _ ≤ ENNReal.ofReal B0 + ENNReal.ofReal B0 + ENNReal.ofReal B0 + ENNReal.ofReal B0
            + ENNReal.ofReal B0 + ENNReal.ofReal B0 + ENNReal.ofReal B0 + ENNReal.ofReal B0 :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
              (add_le_add h1 h2) h3) h4) h5) h6) h7) h8
      _ = ENNReal.ofReal (8 * B0) := by
            repeat' rw [← ENNReal.ofReal_add (by positivity) hB0]
            congr 1; ring
  calc ∫⁻ θ, ENNReal.ofReal ((devWanderLip (extractHyper θ) dep none
          + devWanderLip (extractHyper θ) dep (some (dep.device r))) ^ 2) ∂hyperMeasure
      ≤ ∫⁻ θ, ENNReal.ofReal 8 * (
          ENNReal.ofReal ((fH dep.sender 0 θ) ^ 2)
          + ENNReal.ofReal ((fH dep.sender 1 θ) ^ 2)
          + ENNReal.ofReal ((fD none 0 θ) ^ 2)
          + ENNReal.ofReal ((fD none 1 θ) ^ 2)
          + ENNReal.ofReal ((fH (dep.host (dep.device r)) 0 θ) ^ 2)
          + ENNReal.ofReal ((fH (dep.host (dep.device r)) 1 θ) ^ 2)
          + ENNReal.ofReal ((fD (some (dep.device r)) 0 θ) ^ 2)
          + ENNReal.ofReal ((fD (some (dep.device r)) 1 θ) ^ 2)) ∂hyperMeasure :=
          lintegral_mono hpt
    _ = ENNReal.ofReal 8 * ∫⁻ θ, (
          ENNReal.ofReal ((fH dep.sender 0 θ) ^ 2)
          + ENNReal.ofReal ((fH dep.sender 1 θ) ^ 2)
          + ENNReal.ofReal ((fD none 0 θ) ^ 2)
          + ENNReal.ofReal ((fD none 1 θ) ^ 2)
          + ENNReal.ofReal ((fH (dep.host (dep.device r)) 0 θ) ^ 2)
          + ENNReal.ofReal ((fH (dep.host (dep.device r)) 1 θ) ^ 2)
          + ENNReal.ofReal ((fD (some (dep.device r)) 0 θ) ^ 2)
          + ENNReal.ofReal ((fD (some (dep.device r)) 1 θ) ^ 2)) ∂hyperMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (8 * B0) := by gcongr
    _ ≤ ENNReal.ofReal (1 / 10 ^ 10) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [B0]; norm_num

/-- Closed-form `hyperMeasure` expectation bound for `maxDevWanderLipSq dep`:
`≤ (R : ℝ) / 10 ^ 10`. -/
theorem lintegral_maxDevWanderLipSq_le (dep : Deployment H R) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂hyperMeasure
      ≤ ENNReal.ofReal ((R : ℝ) / 10 ^ 10) := by
  have hm : ∀ r : Fin R, Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal ((devWanderLip (extractHyper θ) dep none
        + devWanderLip (extractHyper θ) dep (some (dep.device r))) ^ 2) := fun r => by
    have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R => hostWanderLip (extractHyper θ) h := by
      intro h; unfold hostWanderLip PathSample.hostWanderAmp PathSample.hostWanderTime
        PathSample.logNorm
      refine Finset.measurable_sum Finset.univ fun k _ => ?_
      change Measurable fun θ : HyperSpace H R =>
        2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.hostWanderTimeG h k))
      fun_prop
    have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
        ownDevWanderLip (extractHyper θ) x := by
      intro x; unfold ownDevWanderLip PathSample.devWanderAmp PathSample.devWanderTime
        PathSample.logNorm
      refine Finset.measurable_sum Finset.univ fun k _ => ?_
      change Measurable fun θ : HyperSpace H R =>
        2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.devWanderTimeG x k))
      fun_prop
    unfold devWanderLip
    exact (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2 |>.ennreal_ofReal
  have hsum : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
      = ∑ r : Fin R, ENNReal.ofReal ((devWanderLip (extractHyper θ) dep none
          + devWanderLip (extractHyper θ) dep (some (dep.device r))) ^ 2) := fun θ =>
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  simp_rw [hsum]
  rw [lintegral_finsetSum _ fun r _ => hm r]
  calc ∑ r : Fin R, ∫⁻ θ, ENNReal.ofReal ((devWanderLip (extractHyper θ) dep none
          + devWanderLip (extractHyper θ) dep (some (dep.device r))) ^ 2) ∂hyperMeasure
      ≤ ∑ _r : Fin R, ENNReal.ofReal (1 / 10 ^ 10) :=
          Finset.sum_le_sum fun r _ => lintegral_devWanderLip_pair_sq_le dep r
    _ = ENNReal.ofReal ((R : ℝ) / 10 ^ 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
          congr 1; ring

end DevWanderMoment

/-! ## Section 4: LQR `playStep` pace-change bound and rate-independent gain scaling -/

section LqrPaceAndGains

/-- **Exact 1-Lipschitz pace-change bound for `playStep`:** whenever `|s.2| ≤ u`,
`|(playStep gE g u y s).2 - s.2| ≤ gE * |y - s.1| + g * u` (for all `0 ≤ gE, g, u`). -/
theorem abs_playStep_pace_sub_le {gE g u y : ℝ} {s : ℝ × ℝ}
    (hgE : 0 ≤ gE) (hg : 0 ≤ g) (hs : |s.2| ≤ u) :
    |(playStep gE g u y s).2 - s.2| ≤ gE * |y - s.1| + g * u := by
  dsimp only [playStep]
  have hcl : clampPace u s.2 = s.2 := clampPace_of_abs_le hs
  calc |clampPace u (s.2 + (gE * (y - s.1) - g * s.2)) - s.2|
      = |clampPace u (s.2 + (gE * (y - s.1) - g * s.2)) - clampPace u s.2| := by rw [hcl]
    _ ≤ |(s.2 + (gE * (y - s.1) - g * s.2)) - s.2| := abs_clampPace_sub_le u _ _
    _ = |gE * (y - s.1) + (-(g * s.2))| := by ring_nf
    _ ≤ |gE * (y - s.1)| + |-(g * s.2)| := abs_add_le _ _
    _ = gE * |y - s.1| + g * |s.2| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hgE, abs_of_nonneg hg]
    _ ≤ gE * |y - s.1| + g * u := by gcongr

/-- **Rate-independent upper bounds on `deriveLqrGains` when `0 < w.roughness` and `0 < rate`:**
both `gainE * rate²` and `gain * rate` are bounded purely by the weight ratio `a₀(w)` with ZERO
growth in `rate`, so `rate` cancels completely in `roughnessCost`! -/
theorem deriveLqrGains_rate_bounds {w : ObjectiveWeights ℝ} {rate : ℝ}
    (_hSync : 0 ≤ w.sync) (hLat : 0 ≤ w.latency) (_hTrk : 0 ≤ w.tracking)
    (hRough : 0 < w.roughness) (hRate : 0 < rate) :
    let g := deriveLqrGains Real.sqrt w rate
    let a0 : ℝ := Real.sqrt ((w.sync + w.tracking) / w.roughness)
      + w.latency / w.roughness + 1
    0 ≤ g.1 ∧ 0 ≤ g.2
      ∧ g.2 * rate ^ 2 ≤ a0 * (a0 / rate ^ 2 + 2)
      ∧ g.1 * rate ≤ Real.sqrt (a0 * (a0 / rate ^ 2 + 4)) * (a0 / rate ^ 2 + 2) := by
  intro g a0
  have ha0_ge1 : 1 ≤ a0 := by
    have h1 : 0 ≤ Real.sqrt ((w.sync + w.tracking) / w.roughness) := Real.sqrt_nonneg _
    have h2 : 0 ≤ w.latency / w.roughness := div_nonneg hLat hRough.le
    dsimp only [a0]; linarith
  have ha0_pos : 0 < a0 := by linarith
  set tw := w.sync + w.tracking
  set a2 := if 0 < w.roughness ∧ 0 < tw ∧ 0 < rate
    then Real.sqrt (tw / w.roughness) / (rate * rate)
    else if 0 < w.roughness ∧ 0 < rate
    then if 0 < w.latency then min 1 (w.latency / (w.roughness * rate * rate))
      else 1 / (rate * rate)
    else 1
  have ha2_nn : 0 ≤ a2 := by
    dsimp only [a2]
    split_ifs <;> positivity
  have ha2_le : a2 ≤ a0 / rate ^ 2 := by
    dsimp only [a2, a0]
    rw [show rate * rate = rate ^ 2 by ring]
    split_ifs with h1 h2 h3
    · refine div_le_div_of_nonneg_right ?_ (sq_nonneg rate)
      have : 0 ≤ w.latency / w.roughness := div_nonneg hLat hRough.le
      linarith
    · refine (min_le_right _ _).trans ?_
      rw [show w.roughness * rate * rate = w.roughness * rate ^ 2 by ring, ← div_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg rate)
      have : 0 ≤ Real.sqrt (tw / w.roughness) := Real.sqrt_nonneg _
      linarith
    · exact div_le_div_of_nonneg_right ha0_ge1 (sq_nonneg rate)
    · exfalso; exact h2 ⟨hRough, hRate⟩
  set y := (a2 + Real.sqrt (a2 * a2 + 16)) / 2
  set s := Real.sqrt (a2 * y)
  set d := (y - s) / 2
  have hg_eq : g = (d * s, a2 * d) := rfl
  have hy_ge2 : 2 ≤ y := by
    have hsq : 4 ≤ Real.sqrt (a2 * a2 + 16) := by
      have h16 : (4 : ℝ) ^ 2 ≤ a2 * a2 + 16 := by nlinarith
      calc (4 : ℝ) = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (a2 * a2 + 16) := Real.sqrt_le_sqrt h16
    dsimp only [y]; linarith
  have hy_le : y ≤ a2 + 2 := by
    have hsq : Real.sqrt (a2 * a2 + 16) ≤ a2 + 4 := by
      have hle : a2 * a2 + 16 ≤ (a2 + 4) ^ 2 := by nlinarith
      calc Real.sqrt (a2 * a2 + 16) ≤ Real.sqrt ((a2 + 4) ^ 2) := Real.sqrt_le_sqrt hle
        _ = a2 + 4 := Real.sqrt_sq (by linarith)
    dsimp only [y]; linarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le_y : s ≤ y := by
    have hsq : a2 * y ≤ y ^ 2 := by
      have ha2_le_y : a2 ≤ y := by
        have h1 : a2 ≤ Real.sqrt (a2 * a2 + 16) := by
          calc a2 = Real.sqrt (a2 ^ 2) := (Real.sqrt_sq ha2_nn).symm
            _ ≤ Real.sqrt (a2 * a2 + 16) := Real.sqrt_le_sqrt (by nlinarith)
        dsimp only [y]; linarith
      nlinarith
    calc s = Real.sqrt (a2 * y) := rfl
      _ ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt hsq
      _ = y := Real.sqrt_sq (by linarith)
  have hd_nn : 0 ≤ d := by dsimp only [d]; linarith
  have hd_le : d ≤ a0 / rate ^ 2 + 2 := by
    dsimp only [d]; linarith
  rw [hg_eq]
  refine ⟨mul_nonneg hd_nn hs_nn, mul_nonneg ha2_nn hd_nn, ?_, ?_⟩
  · have ha2r : a2 * rate ^ 2 ≤ a0 := by
      have := mul_le_mul_of_nonneg_right ha2_le (sq_nonneg rate)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hRate.ne')] at this
    calc (a2 * d) * rate ^ 2 = (a2 * rate ^ 2) * d := by ring
      _ ≤ a0 * (a0 / rate ^ 2 + 2) := mul_le_mul ha2r hd_le hd_nn ha0_pos.le
  · have hs_mul : s * rate ≤ Real.sqrt (a0 * (a0 / rate ^ 2 + 4)) := by
      have heq : s * rate = Real.sqrt (a2 * y * rate ^ 2) := by
        dsimp only [s]
        rw [Real.sqrt_mul (mul_nonneg ha2_nn (by linarith)), Real.sqrt_sq hRate.le]
      rw [heq]
      refine Real.sqrt_le_sqrt ?_
      have ha2r : a2 * rate ^ 2 ≤ a0 := by
        have := mul_le_mul_of_nonneg_right ha2_le (sq_nonneg rate)
        rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hRate.ne')] at this
      calc a2 * y * rate ^ 2 = (a2 * rate ^ 2) * y := by ring
        _ ≤ a0 * (a0 / rate ^ 2 + 4) := mul_le_mul ha2r (by linarith) (by linarith) ha0_pos.le
    calc (d * s) * rate = d * (s * rate) := by ring
      _ ≤ (a0 / rate ^ 2 + 2) * Real.sqrt (a0 * (a0 / rate ^ 2 + 4)) :=
          mul_le_mul hd_le hs_mul (mul_nonneg hs_nn hRate.le) (by positivity)
      _ = Real.sqrt (a0 * (a0 / rate ^ 2 + 4)) * (a0 / rate ^ 2 + 2) := mul_comm _ _

end LqrPaceAndGains

end Unisono.Solutions.Adaptive.Unified
