/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedCondLaw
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

/-! ## Section 5: Deterministic Anti-Windup Pace-Change Cap & Tight Long-Run Roughness Ceiling -/

section AntiWindupRoughness

/-- Maximum playback device block size across all speakers of `dep` (known deployment constant). -/
def depMaxOutBlock (dep : Deployment H R) : ℕ :=
  Finset.univ.sup fun r : Fin R => dep.devBlockSize (some (dep.device r))

theorem devBlockSize_le_depMaxOutBlock (dep : Deployment H R) (r : Fin R) :
    dep.devBlockSize (some (dep.device r)) ≤ depMaxOutBlock dep :=
  Finset.le_sup (f := fun r' : Fin R => dep.devBlockSize (some (dep.device r'))) (Finset.mem_univ r)

/-- Deterministic per-step LQR pace-change cap on every continuous triple `(k, k + 1, k + 2)` of
`unifiedSolution`, powered by `unifiedClampBlockTarget`'s `±rate / 2` anti-windup envelope. -/
def unifiedContPaceCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) : ℝ :=
  let p := (paramsOfDeployment dep lookahead c u knobs).base
  p.gainE * (2 * knobs.clampDur * dep.rate + 1 + (depMaxOutBlock dep : ℝ) * u) + p.gain * u

/-- Physically tight long-run roughness rate for `unifiedSolution` given mute rate `μ`:
combines the anti-windup continuous-triple pace-change bound (`O(1)` independent of sample rate),
the `hyperMeasure` second moment of oscillator wander (`10⁻¹⁰` factor), and the discontinuity-only
jump cap `unifiedJumpRoughCap dep u * (μ * rOut)`. -/
def unifiedTightRoughRate (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (μ : ℝ) : ℝ :=
  let rOut := dep.rate * Real.exp maxClockLogRate
  let cp := unifiedContPaceCap dep lookahead c u knobs
  (2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
    + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
        * ((R : ℝ) / 10 ^ 10) / dep.rate) * rOut
    + unifiedJumpRoughCap dep u * (μ * rOut)

private def blockTargetNotTooOld (rate maxLat ageSlack : ℝ) (capRef : Option (ℕ × ℝ × ℝ))
    (v : ℝ) : Prop :=
  ∃ ref a b, capRef = some (ref, a, b) ∧ (ref : ℝ) ≤ v + (maxLat + ageSlack) * rate

open Classical in
private def blockTargetAnchor (rate u maxLat ageSlack : ℝ) (capRef : Option (ℕ × ℝ × ℝ))
    (last : Option (ℕ × ℝ)) (first : ℕ) (rawTarget : ℕ → ℝ) : ℝ :=
  match last with
  | none => max 0 (rawTarget first)
  | some (kLast, xLast) =>
      if first = kLast + 1 ∧ blockTargetNotTooOld rate maxLat ageSlack capRef (xLast + 1 + u)
      then xLast + 1
      else max (xLast + 1 + u) (max 0 (rawTarget first))

private theorem unifiedClampBlockTarget_eq_max_min (rate u maxLat ageSlack clampDur : ℝ)
    (capRef : Option (ℕ × ℝ × ℝ)) (last : Option (ℕ × ℝ)) (first : ℕ) (rawTarget : ℕ → ℝ) (j : ℕ) :
    let pred := blockTargetAnchor rate u maxLat ageSlack capRef last first rawTarget
      + ((j : ℝ) - (first : ℝ))
    unifiedClampBlockTarget rate u maxLat ageSlack clampDur capRef last first rawTarget j
      = max (pred - clampDur * rate) (min (pred + clampDur * rate) (rawTarget j)) := by
  dsimp only
  unfold unifiedClampBlockTarget blockTargetAnchor blockTargetNotTooOld
  cases last with
  | none => rfl
  | some kx =>
      rcases kx with ⟨kLast, xLast⟩; dsimp only
      obtain hcap | ⟨ref, a, b, hcap⟩ :
          capRef = none ∨ ∃ ref a b, capRef = some (ref, a, b) := by
        cases capRef with
        | none => exact Or.inl rfl
        | some v => exact Or.inr ⟨v.1, v.2.1, v.2.2, rfl⟩
      · simp [hcap]
      · by_cases h1 : first = kLast + 1 <;>
          by_cases h2 : (ref : ℝ) ≤ xLast + 1 + u + (maxLat + ageSlack) * rate <;>
          simp [hcap, h1, h2]

private theorem unifiedClampBlockTarget_abs_sub_le (rate u maxLat ageSlack clampDur : ℝ)
    (capRef : Option (ℕ × ℝ × ℝ)) (last : Option (ℕ × ℝ)) (first : ℕ) (rawTarget : ℕ → ℝ)
    (hrate : 0 ≤ rate) (hclamp : 0 ≤ clampDur) (j : ℕ) :
    |unifiedClampBlockTarget rate u maxLat ageSlack clampDur capRef last first rawTarget j
        - (blockTargetAnchor rate u maxLat ageSlack capRef last first rawTarget
          + ((j : ℝ) - (first : ℝ)))| ≤ clampDur * rate := by
  rw [unifiedClampBlockTarget_eq_max_min]
  set pred := blockTargetAnchor rate u maxLat ageSlack capRef last first rawTarget
    + ((j : ℝ) - (first : ℝ))
  have hcap : 0 ≤ clampDur * rate := mul_nonneg hclamp hrate
  rw [abs_le]
  constructor
  · have h1 : pred - clampDur * rate
        ≤ max (pred - clampDur * rate) (min (pred + clampDur * rate) (rawTarget j)) :=
      le_max_left _ _
    linarith
  · have h1 : max (pred - clampDur * rate) (min (pred + clampDur * rate) (rawTarget j))
        ≤ pred + clampDur * rate :=
      max_le (by linarith) (min_le_left _ _)
    linarith

private theorem playBlockPreState_antiWindup_inv (p : ProtocolParams ℝ)
    (hu0 : 0 ≤ p.speedBound) (rate maxLat ageSlack clampDur : ℝ) (hrate : 0 ≤ rate)
    (hclamp : 0 ≤ clampDur)
    (capRef : Option (ℕ × ℝ × ℝ)) (guard : ℝ → Bool) (rawTarget : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (first : ℕ)
    (hlast : ∀ kL xL, last = some (kL, xL) → kL < first ∧ 0 ≤ xL)
    (hguard_old : ∀ x, guard x = true → blockTargetNotTooOld rate maxLat ageSlack capRef x) :
    let target := unifiedClampBlockTarget rate p.speedBound maxLat ageSlack clampDur capRef last
      first rawTarget
    let anchor := blockTargetAnchor rate p.speedBound maxLat ageSlack capRef last first rawTarget
    ∀ m : ℕ,
      let acc := playBlockPreState p guard target last lqr first (first + m)
      (∀ j' y, acc.1 = some (j', y) →
        (j' < first → acc.1 = last)
        ∧ (first ≤ j' → j' < first + m
            ∧ |y - (anchor + ((j' : ℝ) - (first : ℝ)))|
                ≤ clampDur * rate + ((j' - first + 1 : ℕ) : ℝ) * p.speedBound)) := by
  intro target anchor
  have hanch_nn : 0 ≤ anchor := by
    dsimp only [anchor]; unfold blockTargetAnchor
    obtain hlp | ⟨kL, xL, hlp⟩ : last = none ∨ ∃ kL xL, last = some (kL, xL) := by
      cases last with | none => exact Or.inl rfl | some q => exact Or.inr ⟨q.1, q.2, rfl⟩
    · rw [hlp]; exact le_max_left _ _
    · rw [hlp]; dsimp only
      have hx0 := (hlast kL xL hlp).2
      split_ifs
      · linarith
      · exact (le_max_left _ _).trans (le_max_right _ _)
  intro m; induction m with
  | zero =>
      intro acc j' y hy
      have heq : playBlockPreState p guard target last lqr first (first + 0)
          = (last, lqr, []) := by
        unfold playBlockPreState; simp
      have hy' : last = some (j', y) := by
        dsimp only [acc] at hy; rwa [heq] at hy
      have hlt := (hlast j' y hy').1
      exact ⟨fun _ => by dsimp only [acc]; rw [heq], fun hge => by omega⟩
  | succ m ih =>
      have hstep_eq : playBlockPreState p guard target last lqr first (first + (m + 1))
          = playSample p guard (target (first + m)) (first + m)
              (playBlockPreState p guard target last lqr first (first + m)) := by
        have h1 : first + (m + 1) = (first + m) + 1 := by omega
        rw [h1, playBlockPreState_succ p guard target last lqr (Nat.le_add_right first m)]
        rfl
      dsimp only; rw [hstep_eq]
      set acc := playBlockPreState p guard target last lqr first (first + m)
      set j := first + m
      unfold playSample; dsimp only
      split_ifs with hg
      · intro j' y hy
        simp only [Option.some.injEq, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, rfl⟩
        refine ⟨fun hlt => by omega, fun _ => ⟨by omega, ?_⟩⟩
        set pred := anchor + ((j : ℝ) - (first : ℝ))
        have hpred_nn : 0 ≤ pred := by
          have : (first : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show first ≤ j by omega)
          dsimp only [pred]; linarith
        have htgt_abs : |target j - pred| ≤ clampDur * rate :=
          unifiedClampBlockTarget_abs_sub_le rate p.speedBound maxLat ageSlack clampDur capRef
            last first rawTarget hrate hclamp j
        have hmax0_abs : |max 0 (target j) - pred| ≤ clampDur * rate := by
          rw [abs_le] at htgt_abs ⊢
          constructor
          · exact le_trans htgt_abs.1 (by linarith [le_max_right (0 : ℝ) (target j)])
          · rw [sub_le_iff_le_add]
            exact max_le (by linarith) (by linarith)
        have hu_mul_nn : 0 ≤ ((j - first + 1 : ℕ) : ℝ) * p.speedBound :=
          mul_nonneg (Nat.cast_nonneg _) hu0
        cases ha1 : acc.1 with
        | none =>
            dsimp only
            rw [abs_le] at hmax0_abs ⊢
            constructor <;> linarith
        | some prev =>
            rcases prev with ⟨k', y'⟩
            dsimp only
            split_ifs with hcont
            · unfold playStep; dsimp only
              have hcl := abs_le.mp (abs_clampPace_le hu0
                (acc.2.1.2 + (p.gainE * (target j - y') - p.gain * acc.2.1.2)))
              by_cases hkf : first ≤ k'
              · obtain ⟨_, hdev⟩ := (ih k' y' ha1).2 hkf
                have hj_cast : ((j : ℝ) - (first : ℝ)) = ((k' : ℝ) - (first : ℝ)) + 1 := by
                  rw [hcont]; push_cast; ring
                have hdiff_sub : ((j - first + 1 : ℕ) : ℝ) = ((k' - first + 1 : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show j - first + 1 = (k' - first + 1) + 1 by omega)
                rw [abs_le] at hdev ⊢
                rw [hdiff_sub]; dsimp only [pred] at *; rw [hj_cast]
                constructor <;> nlinarith
              · have hlt_f : k' < first := by omega
                have hlast_eq : last = some (k', y') := ((ih k' y' ha1).1 hlt_f).symm.trans ha1
                have hj_eq_first : j = first := by omega
                have hfirst_eq : first = k' + 1 := by omega
                have hcand_le : (playSampleCand p (target j) j acc).1 ≤ y' + 1 + p.speedBound := by
                  unfold playSampleCand; rw [ha1]; dsimp only
                  simp only [hcont, ↓reduceIte]; unfold playStep; dsimp only
                  rw [hcont] at hcl; linarith
                have hnto :
                    blockTargetNotTooOld rate maxLat ageSlack capRef (y' + 1 + p.speedBound) := by
                  obtain ⟨ref, a, b, hcr, href_le⟩ := hguard_old _ hg
                  rw [ha1] at href_le; dsimp only at href_le
                  simp only [hcont, ↓reduceIte] at href_le
                  unfold playStep at href_le; dsimp only at href_le
                  rw [hcont] at hcl
                  exact ⟨ref, a, b, hcr, by linarith⟩
                have hanch_eq : anchor = y' + 1 := by
                  dsimp only [anchor]; unfold blockTargetAnchor; rw [hlast_eq]; dsimp only
                  simp only [hfirst_eq, hnto, and_self, ↓reduceIte]
                have hpred_eq : pred = y' + 1 := by
                  dsimp only [pred]; rw [hj_eq_first, hanch_eq]; ring
                have hdiff1 : ((j - first + 1 : ℕ) : ℝ) = 1 := by
                  rw [hj_eq_first, Nat.sub_self]; norm_num
                have hcr_nn : 0 ≤ clampDur * rate := mul_nonneg hclamp hrate
                rw [hpred_eq, hdiff1, one_mul, abs_le]
                constructor <;> linarith
            · dsimp only
              have hlo : pred - (clampDur * rate + ((j - first + 1 : ℕ) : ℝ) * p.speedBound)
                  ≤ max (y' + 1 + p.speedBound) (max 0 (target j)) := by
                have := (abs_le.mp hmax0_abs).1
                have hmr := le_max_right (y' + 1 + p.speedBound) (max 0 (target j))
                linarith
              have hhi : max (y' + 1 + p.speedBound) (max 0 (target j))
                  ≤ pred + (clampDur * rate + ((j - first + 1 : ℕ) : ℝ) * p.speedBound) := by
                refine max_le ?_ (by linarith [(abs_le.mp hmax0_abs).2])
                by_cases hkf : first ≤ k'
                · obtain ⟨hk'_lt, hdev⟩ := (ih k' y' ha1).2 hkf
                  have hdev_hi := (abs_le.mp hdev).2
                  have hk'_le : ((k' : ℝ) - (first : ℝ)) + 1 ≤ (j : ℝ) - (first : ℝ) := by
                    have hnat : k' + 1 ≤ j := by omega
                    have hr : ((k' + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hnat
                    push_cast at hr; linarith
                  have hu_le : ((k' - first + 1 : ℕ) : ℝ) + 1 ≤ ((j - first + 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show (k' - first + 1) + 1 ≤ j - first + 1 by omega)
                  have hu_m := mul_le_mul_of_nonneg_right hu_le hu0
                  dsimp only [pred]; nlinarith
                · have hlt_f : k' < first := by omega
                  have hlast_eq : last = some (k', y') := ((ih k' y' ha1).1 hlt_f).symm.trans ha1
                  have hj_ge : (first : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show first ≤ j by omega)
                  have hu_ge1 : 1 ≤ ((j - first + 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show 1 ≤ j - first + 1 by omega)
                  have hanch_bound : y' + 1 + p.speedBound
                      ≤ anchor + ((j - first + 1 : ℕ) : ℝ) * p.speedBound := by
                    dsimp only [anchor]; unfold blockTargetAnchor; rw [hlast_eq]; dsimp only
                    split_ifs
                    · nlinarith
                    · have h1 := le_max_left (y' + 1 + p.speedBound) (max 0 (rawTarget first))
                      nlinarith
                  have hcr_nn : 0 ≤ clampDur * rate := mul_nonneg hclamp hrate
                  dsimp only [pred]; linarith
              rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · intro j' y hy
        obtain ⟨h1, h2⟩ := ih j' y hy
        exact ⟨h1, fun hge => let ⟨hlt, hdev⟩ := h2 hge; ⟨by omega, hdev⟩⟩

private theorem unifiedHostStateAt_lastPlayed_none_of_asked_zero [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ)
    (w : World H R) (la : ℕ+) (r : Fin R) :
    ∀ n : ℕ,
      ((unifiedSolution dep lookahead c u knobs).states w la n).askedNext r = 0 →
      (unifiedHostStateAt dep lookahead c u knobs w la (w.host r) n).lastPlayed r
        = none := by
  set σ := unifiedSolution dep lookahead c u knobs
  intro n; induction n with
  | zero => intro _; rfl
  | succ m ih =>
      intro h0
      have hm0 : (σ.states w la m).askedNext r = 0 := by
        have hle : (σ.states w la m).askedNext r ≤ (σ.states w la (m + 1)).askedNext r :=
          askedNext_monotone σ w la r (Nat.le_succ m)
        omega
      have hih := ih hm0
      obtain ⟨h, obs, hv, -, hobs⟩ := states_succ_cases σ w la m
      unfold unifiedHostStateAt; rw [hv]
      by_cases hh : h = w.host r
      · subst hh
        rw [Function.update_self, List.map_append, List.map_singleton]
        unfold runUnifiedHostStep
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) (w.host r)
          (unifiedHostStateAt dep lookahead c u knobs w la (w.host r) m)
          (toHostEvent ⟨(w.clock (w.host r)).read (σ.eventTime w la m), obs⟩)).1.lastPlayed r = none
        set st := unifiedHostStateAt dep lookahead c u knobs w la (w.host r) m
        set up := paramsOfDeployment dep lookahead c u knobs
        have hst_lp : st.lastPlayed r = none := hih
        unfold unifiedStepHost; dsimp only
        set now := (w.clock (w.host r)).read (σ.eventTime w la m)
        set st0 := if st.ticking then st else { st with epochStart := now }
        have hst0 : st0.lastPlayed r = none := by
          dsimp only [st0]; split_ifs <;> exact hst_lp
        cases obs with
        | handed _ _ => exact hst0
        | asked r' outs rep =>
            by_cases hrr : r' = r
            · subst hrr
              have he := (hobs r' outs rep rfl).2
              have := askedNext_succ_of_asked σ w la he
              omega
            · simp only [toHostEvent, toObs, unifiedStepAsked, Function.update_of_ne (Ne.symm hrr)]
              exact hst0
        | timer =>
            have hst_t : ∀ s : UnifiedState H R ℝ,
                (unifiedStepTimer (UnifiedConfig.ofDeployment dep) up
                  (w.host r) s now).state.lastPlayed = s.lastPlayed := fun s => by
              unfold unifiedStepTimer; dsimp only; split_ifs <;> rfl
            simp only [toHostEvent, toObs]
            change (unifiedStepTimer (UnifiedConfig.ofDeployment dep) up (w.host r)
              st0 now).state.lastPlayed r = none
            rw [hst_t]; exact hst0
        | received origin contents brought stamp =>
            have hrec : ∀ (s : UnifiedState H R ℝ) (cfg : UnifiedConfig H R ℝ)
                (kn : UnifiedKnobs ℝ) (p : ProtocolParams ℝ) (h0 o0 : H) (now0 : ℝ)
                (x0 : Optimal.ExactLaplacian.EdgeObs ℝ),
                (unifiedReceivePong cfg kn p h0 o0 s now0 x0).1.lastPlayed = s.lastPlayed := by
              intro s cfg kn p h0 o0 now0 x0; unfold unifiedReceivePong; dsimp only
              by_cases hh0 : h0 = cfg.sender
              · rw [ite_eq_left hh0]
                cases unifiedPeerEdge kn.slopeGridHalf kn.knotEnds kn.slopePenFrac p now0 _ <;> rfl
              · rw [ite_eq_right hh0]; dsimp only; split_ifs <;> rfl
            have happ : ∀ (s : UnifiedState H R ℝ) (info : SyncInfo R ℝ),
                (unifiedApplySync up.knobs.latGrid s info).lastPlayed
                  = s.lastPlayed := fun s info => by
              unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
            have hstep_r : ∀ (s : UnifiedState H R ℝ) (msg : Msg H R ℝ),
                (unifiedStepReceived (UnifiedConfig.ofDeployment dep) up (w.host r) s now origin msg
                  (brought.sort (· ≤ ·)) stamp).state.lastPlayed = s.lastPlayed := by
              intro s msg; unfold unifiedStepReceived; cases msg with
              | ping _ => dsimp only; split_ifs <;> rfl
              | pong _ _ _ => dsimp only; exact hrec _ _ _ _ _ _ _ _
              | edgeReport _ _ => dsimp only; split_ifs <;> rfl
              | sync info =>
                  dsimp only
                  by_cases hh : w.host r = (UnifiedConfig.ofDeployment dep).sender
                  · rw [ite_eq_left hh]
                  · rw [ite_eq_right hh]; exact happ _ _
              | audio _ _ _ _ _ info =>
                  dsimp only
                  by_cases hh : w.host r = (UnifiedConfig.ofDeployment dep).sender
                      ∨ origin ≠ (UnifiedConfig.ofDeployment dep).sender
                  · rw [ite_eq_left hh]
                  · rw [ite_eq_right hh]; unfold unifiedReceiveAudio; dsimp only; exact happ _ _
              | feedback _ _ _ => dsimp only; split_ifs <;> rfl
            simp only [toHostEvent, toObs]
            change (unifiedStepReceived (UnifiedConfig.ofDeployment dep) up (w.host r) st0 now
              origin contents.1 (brought.sort (· ≤ ·)) stamp).state.lastPlayed r = none
            rw [hstep_r]; exact hst0
      · rw [Function.update_of_ne (Ne.symm hh)]; exact hih

/-- **Deterministic anti-windup continuous-triple pace-change bound on `UnifiedWorld`:**
for EVERY finite `dep : Deployment H R`, every `lookahead`, `c`, `0 ≤ u`, `0 < adaptTime`,
`ermWindow`, every outcome `p : UnifiedSpace H R`, every speaker `r : Fin R`, and EVERY
continuous triple `plays r k = some x`, `plays r (k + 1) = some y`, `plays r (k + 2) = some z`:
`|(z - y) - (y - x)| ≤ unifiedContPaceCap dep lookahead c u knobs`. -/
theorem unifiedSolution_cont_paceChange_le [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (r : Fin R) {k : ℕ} {x y z : ℝ} :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u knobs).plays w lookahead
    plays r k = some x → plays r (k + 1) = some y → plays r (k + 2) = some z →
      |(z - y) - (y - x)| ≤ unifiedContPaceCap dep lookahead c u knobs := by
  intro w plays hxk hyk hzk
  set σ := unifiedSolution dep lookahead c u knobs
  set up := paramsOfDeployment dep lookahead c u knobs
  set Bs := dep.devBlockSize (some (dep.device r))
  have hBs_pos : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hB_mem : ∀ j : ℕ, j ∈ (w.speaker r).block (j / Bs) := fun j => by
    rw [mem_block_iff]
    change (j / Bs) * Bs ≤ j ∧ j < (j / Bs + 1) * Bs
    have h1 := Nat.div_add_mod j Bs; have h2 := Nat.mod_lt j hBs_pos
    rw [Nat.add_mul, one_mul, Nat.mul_comm (j / Bs) Bs]; omega
  have hex_step : ∀ b : ℕ, ∃ n, (σ.states w lookahead n).askedNext r = b
      ∧ earliest ((σ.states w lookahead n).toState.key w) ((σ.states w lookahead n).toState.due)
        = some (.asked r b) := fun b =>
    exists_asked_step_of_nonZeno σ w lookahead (fun T => by
      obtain ⟨m, hm⟩ := unifiedSolution_nonZeno dep lookahead c u hk.adaptTime_pos p lookahead T
      exact ⟨m, hm.le⟩) r b
  choose nOf hnOf using hex_step
  let B : ℕ → ℕ := fun j => j / Bs
  let n : ℕ → ℕ := fun j => nOf (B j)
  have hreq : ∀ j : ℕ, j ∈ (w.speaker r).block (B j)
      ∧ (σ.states w lookahead (n j)).askedNext r = B j
      ∧ earliest ((σ.states w lookahead (n j)).toState.key w)
          ((σ.states w lookahead (n j)).toState.due) = some (.asked r (B j)) := fun j =>
    ⟨hB_mem j, hnOf (B j)⟩
  let G : ℕ → ℝ → Bool := fun j =>
    unifiedAskedGuard dep lookahead c u knobs (w.host r)
      (unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) (n j))
      ((w.clock (w.host r)).read ((w.speaker r).asked (B j)))
  let tgt : ℕ → ℝ := fun j =>
    unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r (n j) (B j) j
  let pre : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ) := fun j =>
    unifiedStepAskedPre dep lookahead c u knobs w lookahead r (n j) (B j) j
  let post : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ) := fun j =>
    unifiedStepAskedPost dep lookahead c u knobs w lookahead r (n j) (B j) j
  have hgr : GapRun up.base.gainE up.base.gain up.base.speedBound G tgt post :=
    unifiedHostPlayback_gapRun dep lookahead c u knobs w lookahead r hreq
  have hpre_succ : ∀ j, pre (j + 1) = post j := fun j =>
    unifiedStepAskedPre_succ dep lookahead c u knobs w lookahead
      (hreq j).1 (hreq j).2.1 (hreq j).2.2 (hreq (j + 1)).1 (hreq (j + 1)).2.1 (hreq (j + 1)).2.2
  have hpost_step : ∀ j, post j = gapStep up.base.gainE up.base.gain up.base.speedBound
      (G j) (tgt j) j (pre j) := fun j =>
    unifiedStepAskedPost_eq_gapStep dep lookahead c u knobs w lookahead r
      (n j) (B j) j
  have hplays_some : ∀ j v, plays r j = some v →
      G j (gapCand up.base.gainE up.base.gain up.base.speedBound (tgt j) j (pre j)).1 = true
      ∧ (gapCand up.base.gainE up.base.gain up.base.speedBound (tgt j) j (pre j)).1 = v
      ∧ (post j).1 = some (j, v)
      ∧ (post j).2 = gapCand up.base.gainE up.base.gain up.base.speedBound (tgt j) j (pre j) := by
    intro j v hjv
    have hp := plays_eq_at_asked_step σ w lookahead (hreq j).1 (hreq j).2.1 (hreq j).2.2
    change plays r j = _ at hp
    rw [hjv] at hp
    split_ifs at hp with hask
    · set st := unifiedHostStateAt dep lookahead c u knobs
        w lookahead (w.host r) (n j)
      set now := (w.clock (w.host r)).read ((w.speaker r).asked (B j))
      have hact : (σ (w.host r) ((σ.states w lookahead (n j)).views (w.host r)
            ++ [⟨now, .asked r ((w.speaker r).block (B j))
              ((w.speaker r).reported (B j))⟩])).plays j
          = playAt (playBlock up.base (G j)
              (unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r
                ((w.speaker r).block (B j)) ((w.speaker r).reported (B j)))
              (st.lastPlayed r) (st.lqr r) ((w.speaker r).block (B j))).2.2 j := by
        have hstep1 : (σ (w.host r) ((σ.states w lookahead (n j)).views (w.host r)
              ++ [⟨now, .asked r ((w.speaker r).block (B j))
                ((w.speaker r).reported (B j))⟩])).plays j
            = playAt (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep) up
                (w.host r) st
                ⟨now, .asked r ((w.speaker r).block (B j))
                  ((w.speaker r).reported (B j))⟩).2.plays j := by
          dsimp only [σ, st]; unfold unifiedSolution unifiedHostStateAt
          rw [List.map_append, List.map_singleton]
          unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
        rw [hstep1]
        have heq_p : (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep) up
              (w.host r) st ⟨now, .asked r ((w.speaker r).block (B j))
                ((w.speaker r).reported (B j))⟩).2.plays
            = (playBlock up.base (G j)
                (unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r
                  ((w.speaker r).block (B j)) ((w.speaker r).reported (B j)))
                (st.lastPlayed r) (st.lqr r) ((w.speaker r).block (B j))).2.2 := by
          unfold unifiedStepHost; dsimp only; cases st.ticking <;>
            simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked,
              show ∀ t, unifiedOffsetFromSender (UnifiedConfig.ofDeployment dep) (w.host r)
                { st with ticking := false, epochStart := now } t
                = unifiedOffsetFromSender (UnifiedConfig.ofDeployment dep) (w.host r) st t
                from fun _ => rfl] <;>
            (apply congrArg (fun q : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => q.2.2); congr 1)
        rw [heq_p]
      have hmem := (mem_block_iff (w.speaker r) (B j) j).mp (hreq j).1
      have hpb := playBlock_playAt_eq_of_guard up.base (G j)
        (unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r
          ((w.speaker r).block (B j)) ((w.speaker r).reported (B j)))
        (st.lastPlayed r) (st.lqr r)
        (s := (w.speaker r).first (B j))
        (m := (w.speaker r).first (B j + 1) - (w.speaker r).first (B j))
        hmem.1 (by omega)
      have hcand_eq : (playSampleCand up.base
            (unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r
              ((w.speaker r).block (B j)) ((w.speaker r).reported (B j)) j) j
            (playBlockPreState up.base (G j)
              (unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r
                ((w.speaker r).block (B j)) ((w.speaker r).reported (B j)))
              (st.lastPlayed r) (st.lqr r) ((w.speaker r).first (B j)) j))
          = gapCand up.base.gainE up.base.gain up.base.speedBound (tgt j) j (pre j) := by
        dsimp only [pre, tgt, unifiedStepAskedPre, unifiedStepAskedTargetAt]
        unfold playSampleCand gapCand
        cases (playBlockPreState up.base (G j) _ _ _ _ j).1 with
        | none => rfl | some q => rcases q with ⟨_, _⟩; rfl
      rw [hact] at hp
      replace hp : playable lookahead ((σ.states w lookahead (n j)).held (w.host r))
        (playAt (playBlock up.base (G j)
          (unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r
            ((w.speaker r).block (B j)) ((w.speaker r).reported (B j)))
          (st.lastPlayed r) (st.lqr r)
          (List.range' ((w.speaker r).first (B j))
            ((w.speaker r).first (B j + 1) - (w.speaker r).first (B j)))).2.2 j) = some v :=
        hp.symm
      rw [hpb, hcand_eq] at hp
      by_cases hgt : G j (gapCand up.base.gainE up.base.gain up.base.speedBound
          (tgt j) j (pre j)).1 = true
      · simp only [hgt, ↓reduceIte, playable] at hp
        split_ifs at hp
        injection hp with hv
        have hpost_j := hpost_step j
        unfold gapStep at hpost_j; simp only [hgt, ↓reduceIte] at hpost_j
        exact ⟨hgt, hv, by rw [hpost_j, hv], by rw [hpost_j]⟩
      · simp only [hgt, playable] at hp; cases hp
  -- Extract exact `playStep` recurrence on `(k, k + 1, k + 2)`.
  obtain ⟨_, _, hpk1, _⟩ := hplays_some k x hxk
  obtain ⟨_, hcy, hpk2, hpk2_lqr⟩ := hplays_some (k + 1) y hyk
  obtain ⟨hgz, hcz, _, _⟩ := hplays_some (k + 2) z hzk
  have hpre1_1 : (pre (k + 1)).1 = some (k, x) := by rw [hpre_succ k]; exact hpk1
  have hpre2_1 : (pre (k + 2)).1 = some (k + 1, y) := by rw [hpre_succ (k + 1)]; exact hpk2
  have hpre2_lqr : (pre (k + 2)).2 = (y, y - x - 1) ∧ |y - x - 1| ≤ u := by
    rw [hpre_succ (k + 1), hpk2_lqr]
    unfold gapCand at hcy ⊢; rw [hpre1_1] at hcy ⊢; dsimp only at hcy ⊢
    simp only [↓reduceIte] at hcy ⊢
    unfold playStep at hcy ⊢; dsimp only at hcy ⊢
    have hsb : up.base.speedBound = u := rfl
    have hcl := abs_le.mp (abs_clampPace_le (hu := hu0)
      ((pre (k + 1)).2.2 + (up.base.gainE * (tgt (k + 1) - x) - up.base.gain * (pre (k + 1)).2.2)))
    rw [hsb] at hcy ⊢
    refine ⟨Prod.ext hcy (by linarith), abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hz_step : z = (playStep up.base.gainE up.base.gain u (tgt (k + 2)) (y, y - x - 1)).1
      ∧ z - y - 1 = (playStep up.base.gainE up.base.gain u (tgt (k + 2)) (y, y - x - 1)).2 := by
    have h1 := hcz
    unfold gapCand at h1; rw [hpre2_1, hpre2_lqr.1] at h1; dsimp only at h1
    simp only [↓reduceIte] at h1
    have hsb : up.base.speedBound = u := rfl
    rw [hsb] at h1
    unfold playStep at h1 ⊢; dsimp only at h1 ⊢
    exact ⟨h1.symm, by linarith⟩
  -- Prove `|tgt (k + 2) - y| ≤ dep.rate + 1 + (depMaxOutBlock dep : ℝ) * u` via anti-windup.
  set b2 := B (k + 2); set n2 := n (k + 2)
  set st2 := unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) n2
  set now2 := (w.clock (w.host r)).read ((w.speaker r).asked b2)
  set first2 := (w.speaker r).first b2
  have hfirst2_le : first2 ≤ k + 2 :=
    ((mem_block_iff (w.speaker r) b2 (k + 2)).mp (hreq (k + 2)).1).1
  have hfirst2_lt : k + 2 < first2 + Bs := by
    have h := ((mem_block_iff (w.speaker r) b2 (k + 2)).mp (hreq (k + 2)).1).2
    change k + 2 < (b2 + 1) * Bs at h
    change k + 2 < b2 * Bs + Bs
    rw [Nat.add_mul, one_mul] at h; exact h
  have hpost_bound : ∀ m a v, (post m).1 = some (a, v) → a ≤ m ∧ 0 ≤ v := by
    intro m; induction m with
    | zero =>
        intro a v hav
        obtain ⟨l0, h0⟩ := hgr.zero
        rw [h0] at hav; unfold gapStep at hav
        split_ifs at hav with hg0
        simp only [Option.some.injEq, Prod.mk.injEq] at hav
        rcases hav with ⟨rfl, rfl⟩
        exact ⟨le_rfl, hgr.nonneg 0 _ hg0⟩
    | succ m ih =>
        intro a v hav
        rw [hgr.succ m] at hav; unfold gapStep at hav
        split_ifs at hav with hgm
        · simp only [Option.some.injEq, Prod.mk.injEq] at hav
          rcases hav with ⟨rfl, rfl⟩
          exact ⟨le_rfl, hgr.nonneg (m + 1) _ hgm⟩
        · obtain ⟨h1, h2⟩ := ih a v hav
          exact ⟨by omega, h2⟩
  have hlast2 : ∀ kL xL, st2.lastPlayed r = some (kL, xL) → kL < first2 ∧ 0 ≤ xL := by
    intro kL xL hlp
    have hpre_f2 : (pre first2).1 = some (kL, xL) := by
      have hBf : B first2 = b2 := Nat.mul_div_cancel b2 hBs_pos
      have hnf : n first2 = n2 := by dsimp only [n, n2]; rw [hBf]
      dsimp only [pre, unifiedStepAskedPre, playBlockPreState]
      rw [hBf, hnf]
      change (List.foldl _ (st2.lastPlayed r, st2.lqr r, [])
        (List.range' first2 (first2 - first2))).1 = some (kL, xL)
      rw [Nat.sub_self, List.range'_zero, List.foldl_nil]; exact hlp
    cases hf0 : first2 with
    | zero =>
        have hb2_0 : b2 = 0 := by
          have : b2 * Bs = 0 := hf0; exact (Nat.mul_eq_zero.mp this).resolve_right hBs_pos.ne'
        have h2 : (σ.states w lookahead n2).askedNext r = b2 := (hreq (k + 2)).2.1
        rw [hb2_0] at h2
        have hnone := unifiedHostStateAt_lastPlayed_none_of_asked_zero dep lookahead c u knobs w
          lookahead r n2 h2
        rw [hnone] at hlp; cases hlp
    | succ m =>
        rw [hf0, hpre_succ m] at hpre_f2
        obtain ⟨h1, h2⟩ := hpost_bound m kL xL hpre_f2
        exact ⟨by omega, h2⟩
  have hguard_old2 : ∀ v, G (k + 2) v = true →
      blockTargetNotTooOld dep.rate up.base.maxLat knobs.ageSlack st2.capRef v := by
    intro v hv
    dsimp only [G, unifiedAskedGuard, unifiedAgeBounded] at hv
    simp only [Bool.and_eq_true] at hv
    have hage := hv.1.2
    obtain hcr | ⟨ref, a, b, hcr⟩ :
        st2.capRef = none ∨ ∃ ref a b, st2.capRef = some (ref, a, b) := by
      cases st2.capRef with
      | none => exact Or.inl rfl
      | some q => exact Or.inr ⟨q.1, q.2.1, q.2.2, rfl⟩
    · rw [hcr] at hage; simp at hage
    · rw [hcr] at hage; simp only [decide_eq_true_eq] at hage
      exact ⟨ref, a, b, hcr, hage.1⟩
  have hhead2 : ((w.speaker r).block b2).head?.getD 0 = first2 := by
    unfold PlaybackDevice.block
    have hsub : (w.speaker r).first (b2 + 1) - (w.speaker r).first b2 = Bs := by
      change (b2 + 1) * Bs - b2 * Bs = Bs; rw [Nat.succ_mul]; omega
    rw [hsub]; obtain ⟨q, hq⟩ : ∃ q, Bs = q + 1 := ⟨Bs - 1, by omega⟩
    rw [hq, List.range'_succ]; rfl
  set rawTgt2 : ℕ → ℝ := fun j =>
    let cfg := UnifiedConfig.ofDeployment dep
    let b0 := st2.outCount r
    let outD := cfg.outBlockDur r
    let safeRep := devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r)) (cfg.speakerLead r)
      now2 ((w.speaker r).reported b2)
      - ((first2 : ℝ) - ((b0 * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate
    let ring := pushBounded (2 * up.base.devWin) (b0, now2, safeRep) (st2.outRing r)
    let nextSpkEst := (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors
      up.base.devWin (devSlowStride Nat.floor up.knobs.slowStrideDur outD)
      (gateTol physRateBound up.base.devWin outD) outD ring (st2.outSlowRing r)).1.or
      (st2.lastSpkEst r)
    match st2.capRef with
    | none => 0
    | some (ref, refRead, tgtLat) =>
        let outRead := match nextSpkEst with
          | some e => e.readAt cfg.rate outD j
          | none => (j : ℝ) / cfg.rate
        let lvl := max 0 (min (unifiedBaseTarget up.base tgtLat + st2.excess r) up.base.maxLat)
        (ref : ℝ) + (outRead - unifiedOffsetFromSender cfg (w.host r) st2 outRead - refRead - lvl)
          * cfg.rate
  have htgt2_eq : unifiedAskedTarget dep lookahead c u knobs (w.host r) st2 now2 r
      ((w.speaker r).block b2) ((w.speaker r).reported b2)
      = unifiedClampBlockTarget dep.rate up.base.speedBound up.base.maxLat knobs.ageSlack
          knobs.clampDur st2.capRef
          (st2.lastPlayed r) first2 rawTgt2 := by
    funext j; unfold unifiedAskedTarget unifiedAskedTargetK; rw [hhead2]
    congr 1; funext j'; dsimp only [rawTgt2, up]
    cases st2.capRef with
    | none => rfl
    | some q =>
        rcases q with ⟨ref, refRead, tgtLat⟩
        cases (deviceFilterWithSlow (paramsOfDeployment dep lookahead c u knobs).knobs.devSlowCap
          (paramsOfDeployment dep lookahead c u knobs).knobs.slowMinAnchors
          (paramsOfDeployment dep lookahead c u knobs).base.devWin
          (devSlowStride Nat.floor (paramsOfDeployment dep lookahead c u knobs).knobs.slowStrideDur
            ((UnifiedConfig.ofDeployment dep).outBlockDur r))
          (gateTol physRateBound
            (paramsOfDeployment dep lookahead c u knobs).base.devWin
            ((UnifiedConfig.ofDeployment dep).outBlockDur r))
          ((UnifiedConfig.ofDeployment dep).outBlockDur r)
          (pushBounded
            (2 * (paramsOfDeployment dep lookahead c u knobs).base.devWin)
            (st2.outCount r, now2, devSafeReport
              (paramsOfDeployment dep lookahead c u knobs).knobs.cbJitterTol
              (devBiasTol (paramsOfDeployment dep lookahead c u knobs).knobs.biasTolFloor
                ((UnifiedConfig.ofDeployment dep).outBlockDur r)
                ((UnifiedConfig.ofDeployment dep).speakerLead r))
              ((UnifiedConfig.ofDeployment dep).speakerLead r) now2 ((w.speaker r).reported b2)
              - ((first2 : ℝ) - ((st2.outCount r * (UnifiedConfig.ofDeployment dep).outBlock r : ℕ)
                : ℝ)) / (UnifiedConfig.ofDeployment dep).rate)
            (st2.outRing r)) (st2.outSlowRing r)).1.or (st2.lastSpkEst r) <;> rfl
  have hdev_k2 : |tgt (k + 2) - y|
      ≤ 2 * knobs.clampDur * dep.rate + 1 + (depMaxOutBlock dep : ℝ) * u := by
    set anchor := blockTargetAnchor dep.rate up.base.speedBound up.base.maxLat knobs.ageSlack
      st2.capRef (st2.lastPlayed r) first2 rawTgt2
    have htgt_cl : |tgt (k + 2) - (anchor + (((k + 2 : ℕ) : ℝ) - (first2 : ℝ)))|
        ≤ knobs.clampDur * dep.rate := by
      have h := unifiedClampBlockTarget_abs_sub_le dep.rate up.base.speedBound up.base.maxLat
        knobs.ageSlack knobs.clampDur st2.capRef (st2.lastPlayed r) first2 rawTgt2
        dep.rate_pos.le hk.clampDur_nonneg (k + 2)
      simpa only [tgt, unifiedStepAskedTargetAt, b2, n2, st2, now2, htgt2_eq] using h
    have hinv2 := playBlockPreState_antiWindup_inv up.base hu0 dep.rate up.base.maxLat
      knobs.ageSlack knobs.clampDur dep.rate_pos.le hk.clampDur_nonneg st2.capRef (G (k + 2))
      rawTgt2 (st2.lastPlayed r) (st2.lqr r) first2
      hlast2 hguard_old2 (k + 2 - first2)
    have hadd_f : first2 + (k + 2 - first2) = k + 2 := by omega
    rw [hadd_f] at hinv2
    have hacc_eq : (playBlockPreState up.base (G (k + 2))
        (unifiedClampBlockTarget dep.rate up.base.speedBound up.base.maxLat knobs.ageSlack
          knobs.clampDur st2.capRef
          (st2.lastPlayed r) first2 rawTgt2)
        (st2.lastPlayed r) (st2.lqr r) first2 (k + 2)).1 = some (k + 1, y) := by
      rw [← htgt2_eq]; exact hpre2_1
    by_cases hkf : first2 ≤ k + 1
    · obtain ⟨_, hdev_y⟩ := (hinv2 (k + 1) y hacc_eq).2 hkf
      have hcast_k : (((k + 2 : ℕ) : ℝ) - (first2 : ℝ))
          = (((k + 1 : ℕ) : ℝ) - (first2 : ℝ)) + 1 := by push_cast; ring
      have hstep_le : (((k + 1 - first2 + 1 : ℕ) : ℝ)) ≤ (depMaxOutBlock dep : ℝ) := by
        exact_mod_cast (show k + 1 - first2 + 1 ≤ depMaxOutBlock dep by
          have := devBlockSize_le_depMaxOutBlock dep r; omega)
      change |y - (anchor + (((k + 1 : ℕ) : ℝ) - (first2 : ℝ)))|
        ≤ knobs.clampDur * dep.rate + (((k + 1 - first2 + 1 : ℕ) : ℝ)) * u at hdev_y
      have hu_m := mul_le_mul_of_nonneg_right hstep_le hu0
      rw [hcast_k] at htgt_cl
      rw [abs_le] at htgt_cl hdev_y ⊢
      constructor <;> linarith
    · have hlt_f : k + 1 < first2 := by omega
      have hlast_eq : st2.lastPlayed r = some (k + 1, y) :=
        ((hinv2 (k + 1) y hacc_eq).1 hlt_f).symm.trans hacc_eq
      have hfirst_eq : first2 = k + 2 := by omega
      have hcand_le : (gapCand up.base.gainE up.base.gain up.base.speedBound
          (tgt (k + 2)) (k + 2) (pre (k + 2))).1 ≤ y + 1 + u := by
        rw [hcz, hz_step.1]; unfold playStep; dsimp only
        have := (abs_le.mp (abs_clampPace_le hu0
          ((y - x - 1) + (up.base.gainE * (tgt (k + 2) - y) - up.base.gain * (y - x - 1))))).2
        linarith
      have hnto : blockTargetNotTooOld dep.rate up.base.maxLat knobs.ageSlack st2.capRef
          (y + 1 + up.base.speedBound) := by
        obtain ⟨ref, a, b, hcr, href_le⟩ := hguard_old2 _ hgz
        have hsb : up.base.speedBound = u := rfl
        exact ⟨ref, a, b, hcr, by rw [hsb]; linarith⟩
      have hanch_eq : anchor = y + 1 := by
        dsimp only [anchor]; unfold blockTargetAnchor; rw [hlast_eq]; dsimp only
        have h1 : first2 = k + 1 + 1 := by omega
        simp only [h1, hnto, and_self, ↓reduceIte]
      rw [hfirst_eq, sub_self, add_zero, hanch_eq] at htgt_cl
      have hnn1 : 0 ≤ knobs.clampDur * dep.rate := mul_nonneg hk.clampDur_nonneg dep.rate_pos.le
      have hnn2 : 0 ≤ (depMaxOutBlock dep : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu0
      rw [abs_le] at htgt_cl ⊢
      constructor <;> linarith
  -- Apply `abs_playStep_pace_sub_le` using nonnegativity of `up.base.gainE` and `up.base.gain`.
  have hg_nn : 0 ≤ up.base.gain ∧ 0 ≤ up.base.gainE := by
    dsimp only [up, paramsOfDeployment, deriveUnifiedParams,
      UnifiedConfig.ofDeployment, deriveLqrGains]
    set tw := (c.sync : ℝ) + (c.tracking : ℝ)
    set a2 := if 0 < (c.roughness : ℝ) ∧ 0 < tw ∧ 0 < dep.rate
      then Real.sqrt (tw / (c.roughness : ℝ)) / (dep.rate * dep.rate)
      else if 0 < (c.roughness : ℝ) ∧ 0 < dep.rate
      then if 0 < (c.latency : ℝ)
        then min 1 ((c.latency : ℝ) / ((c.roughness : ℝ) * dep.rate * dep.rate))
        else 1 / (dep.rate * dep.rate)
      else 1
    have hrp : 0 < dep.rate := dep.rate_pos
    have hcr_nn : 0 ≤ (c.roughness : ℝ) := c.roughness.coe_nonneg
    have hcl_nn : 0 ≤ (c.latency : ℝ) := c.latency.coe_nonneg
    have ha2 : 0 ≤ a2 := by dsimp only [a2]; split_ifs <;> positivity
    set y0 := (a2 + Real.sqrt (a2 * a2 + 16)) / 2
    set s0 := Real.sqrt (a2 * y0)
    have hy0 : 0 ≤ y0 := by dsimp only [y0]; positivity
    have hs0 : s0 ≤ y0 := by
      have ha2_le_y0 : a2 ≤ y0 := by
        have : a2 ≤ Real.sqrt (a2 * a2 + 16) := by
          calc a2 = Real.sqrt (a2 ^ 2) := (Real.sqrt_sq ha2).symm
            _ ≤ Real.sqrt (a2 * a2 + 16) := Real.sqrt_le_sqrt (by nlinarith)
        dsimp only [y0]; linarith
      calc s0 = Real.sqrt (a2 * y0) := rfl
        _ ≤ Real.sqrt (y0 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y0 := Real.sqrt_sq hy0
    have hd0 : 0 ≤ (y0 - s0) / 2 := by linarith
    exact ⟨mul_nonneg hd0 (Real.sqrt_nonneg _), mul_nonneg ha2 hd0⟩
  have hps := abs_playStep_pace_sub_le (gE := up.base.gainE) (g := up.base.gain) (u := u)
    (y := tgt (k + 2)) (s := (y, y - x - 1)) hg_nn.2 hg_nn.1 hpre2_lqr.2
  rw [← hz_step.2] at hps
  have heq_sub : (z - y) - (y - x) = (z - y - 1) - (y - x - 1) := by ring
  rw [heq_sub]
  calc |(z - y - 1) - (y - x - 1)|
      ≤ up.base.gainE * |tgt (k + 2) - y| + up.base.gain * u := hps
    _ ≤ up.base.gainE * (2 * knobs.clampDur * dep.rate + 1 + (depMaxOutBlock dep : ℝ) * u)
        + up.base.gain * u :=
        add_le_add (mul_le_mul_of_nonneg_left hdev_k2 hg_nn.2) le_rfl
    _ = unifiedContPaceCap dep lookahead c u knobs := rfl

/-- **Tight integrated long-run roughness bound for `unifiedSolution` on `UnifiedWorld`:**
given any long-run expected mute-rate bound `μ ≥ 0`, bounds the long-run expected roughness rate by
`unifiedTightRoughRate dep lookahead c u knobs μ` (tighter than the worst-case
`unifiedRoughCap` bound by ~`200M×`). -/
theorem unifiedSolution_roughness_longRun_le [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u knobs).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate))) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost
            ((unifiedSolution dep lookahead c u knobs).plays
              (unifiedWorld dep p) lookahead)) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u knobs μ) := by
  set σ := unifiedSolution dep lookahead c u knobs
  set rOut := dep.rate * Real.exp maxClockLogRate
  set cp := unifiedContPaceCap dep lookahead c u knobs
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hcp_nn : 0 ≤ cp := by
    have h1 := unifiedSolution_cont_paceChange_le dep lookahead c hu0 hk
    dsimp only [cp, unifiedContPaceCap]
    set up := paramsOfDeployment dep lookahead c u knobs
    have hg : 0 ≤ up.base.gain ∧ 0 ≤ up.base.gainE := by
      dsimp only [up, paramsOfDeployment, deriveUnifiedParams,
        UnifiedConfig.ofDeployment, deriveLqrGains]
      set tw := (c.sync : ℝ) + (c.tracking : ℝ)
      set a2 := if 0 < (c.roughness : ℝ) ∧ 0 < tw ∧ 0 < dep.rate
        then Real.sqrt (tw / (c.roughness : ℝ)) / (dep.rate * dep.rate)
        else if 0 < (c.roughness : ℝ) ∧ 0 < dep.rate
        then if 0 < (c.latency : ℝ)
          then min 1 ((c.latency : ℝ) / ((c.roughness : ℝ) * dep.rate * dep.rate))
          else 1 / (dep.rate * dep.rate)
        else 1
      have hrp : 0 < dep.rate := dep.rate_pos
      have hcr_nn : 0 ≤ (c.roughness : ℝ) := c.roughness.coe_nonneg
      have hcl_nn : 0 ≤ (c.latency : ℝ) := c.latency.coe_nonneg
      have ha2 : 0 ≤ a2 := by dsimp only [a2]; split_ifs <;> positivity
      set y0 := (a2 + Real.sqrt (a2 * a2 + 16)) / 2
      have hy0 : 0 ≤ y0 := by dsimp only [y0]; positivity
      have hs0 : Real.sqrt (a2 * y0) ≤ y0 := by
        have ha2_le_y0 : a2 ≤ y0 := by
          have : a2 ≤ Real.sqrt (a2 * a2 + 16) := by
            calc a2 = Real.sqrt (a2 ^ 2) := (Real.sqrt_sq ha2).symm
              _ ≤ Real.sqrt (a2 * a2 + 16) := Real.sqrt_le_sqrt (by nlinarith)
          dsimp only [y0]; linarith
        calc Real.sqrt (a2 * y0) ≤ Real.sqrt (y0 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = y0 := Real.sqrt_sq hy0
      have hd0 : 0 ≤ (y0 - Real.sqrt (a2 * y0)) / 2 := by linarith
      exact ⟨mul_nonneg hd0 (Real.sqrt_nonneg _), mul_nonneg ha2 hd0⟩
    exact add_nonneg (mul_nonneg hg.2 (add_nonneg (add_nonneg
      (by nlinarith [hk.clampDur_nonneg, dep.rate_pos]) zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) hu0))) (mul_nonneg hg.1 hu0)
  have hcont_of_some : ∀ (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) (x y : ℝ),
      σ.plays (unifiedWorld dep p) lookahead r k = some x →
      σ.plays (unifiedWorld dep p) lookahead r (k + 1) = some y →
      x < y ∧ y < x + 2 := fun p r k x y hx hy => by
    have hstep := unifiedSolution_adj_step dep lookahead c hu0 knobs
      (unifiedWorld dep p) lookahead r hx hy
    have h := abs_le.mp hstep
    exact ⟨by linarith, by linarith⟩
  set c1 : ℝ := 2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
  set c2 : ℝ := 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate
  set cJ : ℝ := unifiedJumpRoughCap dep u
  have hc1_nn : 0 ≤ c1 := by
    have hrp := dep.rate_pos; dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by
    have hrp := dep.rate_pos; dsimp only [c2]; positivity
  have hcJ_nn : 0 ≤ cJ := by
    dsimp only [cJ]; unfold unifiedJumpRoughCap
    exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le
  set gOut : Time → DynSpace H R → ℝ≥0∞ := fun T ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
  have hgOut_m : ∀ T, Measurable (gOut T) := fun T => by
    dsimp only [gOut]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
    fun_prop
  have hgOut_ge : ∀ T, 0 ≤ T → ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ≤ gOut T p.2 := fun T hT p => by
    by_cases hR : R = 0
    · subst hR; simp [World.accruedOutputs, gOut]
    · unfold World.accruedOutputs; dsimp only [gOut]; gcongr with r _
      simpa [max_eq_right hT] using unifiedWorld_outCount_le dep p r hT
  have hgOut_int : ∀ N : ℕ,
      ∫⁻ ω : DynSpace H R, gOut ((N : ℝ) + 1) ω ∂dynMeasure
        ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun N => by
    by_cases hR : R = 0
    · subst hR; simp [gOut]
    · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      have hT_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      dsimp only [gOut]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
        lintegral_finsetSum _ fun r _ => by
          change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
            + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
          fun_prop]
      have hper : ∀ r : Fin R,
          ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1) ∂dynMeasure
          ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun r => by
        rw [max_eq_right hT_nn]
        have hrew : ∀ ω : DynSpace H R,
            ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
            = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := fun ω => by
          have h1 : rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
              = rOut * (N : ℝ) + (rOut + 1)
                + rOut * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by ring
          rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
            ENNReal.ofReal_add (by positivity) (by linarith),
            ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
        simp_rw [hrew]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) ∂dynMeasure
            ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
          _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                  ← ENNReal.ofReal_add (by linarith) (by linarith)]
                congr 2; ring
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, _ ∂dynMeasure
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
              (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
              gcongr with r _; exact hper r
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
  have hlip_m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
    unfold maxDevWanderLipSq devWanderLip hostWanderLip ownDevWanderLip
      PathSample.hostWanderAmp PathSample.hostWanderTime
      PathSample.devWanderAmp PathSample.devWanderTime PathSample.logNorm
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun r _ => ?_)
    have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
        ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.hostWanderTimeG h k)) := fun h =>
      Finset.measurable_sum Finset.univ fun k _ => by fun_prop
    have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
        ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.devWanderTimeG x k)) := fun x =>
      Finset.measurable_sum Finset.univ fun k _ => by fun_prop
    exact (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2
  set fCont : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (ENNReal.ofReal c1 + ENNReal.ofReal c2
        * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1)))
      * gOut T p.2 ∂unifiedMeasure
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
    ∂unifiedMeasure
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
          ∂unifiedMeasure
        ≤ fCont T + ENNReal.ofReal cJ * fMute T + ENNReal.ofReal (2 * cJ) := fun T hT => by
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
            ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
          ≤ (ENNReal.ofReal c1 + ENNReal.ofReal c2
                * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal cJ * (unifiedWorld dep p).accruedOutputs
                (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                  then (1 : ℝ≥0∞) else 0) T
            + ENNReal.ofReal (2 * cJ) := fun p => by
      set w := unifiedWorld dep p; set plays := σ.plays w lookahead
      have hsplit := unifiedWorld_accruedOutputs_roughness_split_le dep p hu0 hu1
        (unifiedSolution_withinStep dep lookahead c hu0 knobs w lookahead)
        (hcont_of_some p) (fun r k x hx => codedSolution_plays_nonneg σ w lookahead r k hx) T
      have hpc_le : w.accruedOutputs (paceChangeSq plays) T
          ≤ ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
        unfold World.accruedOutputs
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (cp ^ 2)), mul_assoc]
        gcongr; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k => ?_
        split_ifs
        · rw [mul_one]; unfold paceChangeSq
          cases hx : plays r k with
          | none => exact zero_le
          | some x =>
              cases hy : plays r (k + 1) with
              | none => exact zero_le
              | some y =>
                  cases hz : plays r (k + 2) with
                  | none => exact zero_le
                  | some z =>
                      refine ENNReal.ofReal_le_ofReal ?_
                      rw [← sq_abs ((z - y) - (y - x))]
                      exact pow_le_pow_left₀ (abs_nonneg _)
                        (unifiedSolution_cont_paceChange_le dep lookahead c hu0 hk p r
                          hx hy hz) 2
        · simp
      have hdisc := unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 knobs p hT
      have h1 : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
            * w.accruedOutputs (paceChangeSq plays) T
          ≤ ENNReal.ofReal c1 * gOut T p.2 := by
        calc _ ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
              * (ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T) := by gcongr
          _ = ENNReal.ofReal c1 * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
              have hrp := dep.rate_pos
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal c1 * gOut T p.2 := by gcongr; exact hgOut_ge T hT p
      have h2 : ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
              * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          ≤ ENNReal.ofReal c2 * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * gOut T p.2 := by
        have heq : 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
              * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate
            = c2 * maxDevWanderLipSq dep (extractHyper p.1) := by dsimp only [c2]; ring
        rw [heq, ENNReal.ofReal_mul hc2_nn]
        gcongr; exact hgOut_ge T hT p
      have h3 : ENNReal.ofReal cJ
            * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1)
          ≤ ENNReal.ofReal cJ * w.accruedOutputs
              (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
            + ENNReal.ofReal (2 * cJ) := by
        have hstep : w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1
            ≤ w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 2 := by
          calc _ ≤ (w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 1)
                + 1 := add_le_add hdisc le_rfl
            _ = _ := by rw [add_assoc]; norm_num
        calc _ ≤ ENNReal.ofReal cJ * (w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 2) := by gcongr
          _ = ENNReal.ofReal cJ * w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
              + ENNReal.ofReal (2 * cJ) := by
                rw [mul_add, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
                  mul_comm (ENNReal.ofReal cJ) 2]
      calc w.accruedOutputs (w.roughnessCost plays) T
          ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
              * w.accruedOutputs (paceChangeSq plays) T
            + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal cJ
              * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1) := hsplit
        _ ≤ ENNReal.ofReal c1 * gOut T p.2
            + ENNReal.ofReal c2 * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
              * gOut T p.2
            + (ENNReal.ofReal cJ * w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
              + ENNReal.ofReal (2 * cJ)) := add_le_add (add_le_add h1 h2) h3
        _ = _ := by ring
    have hm_cont : Measurable fun p : UnifiedSpace H R =>
        (ENNReal.ofReal c1 + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2 :=
      (measurable_const.add (measurable_const.mul (hlip_m.comp measurable_fst))).mul
        ((hgOut_m T).comp measurable_snd)
    calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs
            ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
            ∂unifiedMeasure
        ≤ ∫⁻ p, ((ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal cJ * (unifiedWorld dep p).accruedOutputs
              (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                then (1 : ℝ≥0∞) else 0) T
            + ENNReal.ofReal (2 * cJ)) ∂unifiedMeasure := lintegral_mono hpt
      _ = fCont T + ENNReal.ofReal cJ * fMute T + ENNReal.ofReal (2 * cJ) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_left hm_cont, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hfCont_mono : Monotone fCont := fun T₁ T₂ h12 => lintegral_mono fun p => by
    gcongr; dsimp only [gOut]; gcongr with r _
  set C12 : ℝ := c1 + c2 * ((R : ℝ) / 10 ^ 10)
  have hC12_nn : 0 ≤ C12 := add_nonneg hc1_nn (mul_nonneg hc2_nn (by positivity))
  have hfCont_longRun : longRun fCont ≤ ENNReal.ofReal (C12 * rOut) := by
    refine longRun_le_of_nat_bound hfCont_mono
      (C := ENNReal.ofReal C12 * ENNReal.ofReal (11 * rOut + 1))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
    dsimp only [fCont]; unfold unifiedMeasure
    have hm_p : Measurable fun p : UnifiedSpace H R =>
        (ENNReal.ofReal c1 + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut ((N : ℝ) + 1) p.2 :=
      (measurable_const.add (measurable_const.mul (hlip_m.comp measurable_fst))).mul
        ((hgOut_m _).comp measurable_snd)
    rw [MeasureTheory.lintegral_prod _ hm_p.aemeasurable]
    have hfac : ∀ θ : HyperSpace H R,
        ∫⁻ ω : DynSpace H R,
            (ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
            * gOut ((N : ℝ) + 1) ω ∂dynMeasure
          ≤ (ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := fun θ => by
      rw [lintegral_const_mul' _ _ (ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)]
      gcongr; exact hgOut_int N
    have hθ_int : ∫⁻ θ : HyperSpace H R,
          (ENNReal.ofReal c1 + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂hyperMeasure
        ≤ ENNReal.ofReal C12 := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂hyperMeasure
          ≤ ENNReal.ofReal c1 + ENNReal.ofReal c2 * ENNReal.ofReal ((R : ℝ) / 10 ^ 10) := by
              gcongr; exact lintegral_maxDevWanderLipSq_le dep
        _ = ENNReal.ofReal C12 := by
              rw [← ENNReal.ofReal_mul hc2_nn, ← ENNReal.ofReal_add hc1_nn (by positivity)]
    calc ∫⁻ θ, ∫⁻ ω, _ ∂dynMeasure ∂hyperMeasure
        ≤ ∫⁻ θ, (ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1))
            ∂hyperMeasure := lintegral_mono hfac
      _ = (∫⁻ θ, (ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂hyperMeasure)
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) :=
          lintegral_mul_const _ (measurable_const.add (measurable_const.mul hlip_m))
      _ ≤ ENNReal.ofReal C12
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by gcongr
      _ = ENNReal.ofReal (C12 * rOut) * (N : ℝ≥0∞)
            + ENNReal.ofReal C12 * ENNReal.ofReal (11 * rOut + 1) := by
          rw [mul_add, ← mul_assoc, ENNReal.ofReal_mul hC12_nn]
  have hconst_zero : longRun (fun _ => ENNReal.ofReal (2 * cJ)) = 0 :=
    le_antisymm (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) (C := ENNReal.ofReal (2 * cJ))
      ENNReal.ofReal_ne_top fun _ => by simp) zero_le
  have hlr_le : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
        ∂unifiedMeasure)
      ≤ longRun (fun T => fCont T + ENNReal.ofReal cJ * fMute T + ENNReal.ofReal (2 * cJ)) := by
    unfold longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  calc _ ≤ longRun (fun T => fCont T + ENNReal.ofReal cJ * fMute T + ENNReal.ofReal (2 * cJ)) :=
          hlr_le
    _ ≤ longRun fCont + longRun (fun T => ENNReal.ofReal cJ * fMute T)
          + longRun (fun _ => ENNReal.ofReal (2 * cJ)) :=
          (longRun_add_le _ _).trans (add_le_add (longRun_add_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (C12 * rOut) + ENNReal.ofReal cJ * longRun fMute + 0 := by
          rw [hconst_zero]
          gcongr
          exact longRun_const_mul_le ENNReal.ofReal_ne_top fMute
    _ ≤ ENNReal.ofReal (C12 * rOut) + ENNReal.ofReal cJ * ENNReal.ofReal (μ * rOut) + 0 := by
          gcongr
    _ = ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u knobs μ) := by
          rw [add_zero, ← ENNReal.ofReal_mul hcJ_nn,
            ← ENNReal.ofReal_add (mul_nonneg hC12_nn hrOut_nn)
              (mul_nonneg hcJ_nn (mul_nonneg hμ0 hrOut_nn))]
          congr 1; unfold unifiedTightRoughRate; dsimp only [C12, c1, c2, cJ, cp, rOut]; ring

end AntiWindupRoughness

end Unisono.Solutions.Adaptive.Unified
