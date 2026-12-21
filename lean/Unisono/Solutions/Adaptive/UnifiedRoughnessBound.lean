-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedDeviceBounds
public import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
public import Unisono.Solutions.Adaptive.UnifiedFullPriorMoments
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel
public import Unisono.Spec.Models.UnifiedWorldKernelBridge

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Streaming
  (clockAdvance_tendsto_atTop_of_bdd clockAdvance_tendsto_atBot_of_bdd)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ]

section JumpRoughCap

variable [DecidableEq H]

/-- Tight per-jump roughness cap on `UnifiedWorld` using the exact `WithinStep u` speed interval
`[(1 - u) exp (-2κ), (1 + u) exp (2κ)]`. -/
def unifiedJumpRoughCap (dep : Deployment H R) (u : ℝ) : ℝ :=
  ((1 + u) * Real.exp (2 * maxClockLogRate)
      - (1 - u) * Real.exp (-2 * maxClockLogRate)) ^ 2
    * dep.rate * Real.exp maxClockLogRate

omit [DecidableEq H] pop in
theorem unifiedJumpRoughCap_nonneg (dep : Deployment H R) (u : ℝ) :
    0 ≤ unifiedJumpRoughCap dep u := by
  unfold unifiedJumpRoughCap
  exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le

/-- Every roughness step of any `WithinStep u` nonnegative playback on `UnifiedWorld` is bounded
by `unifiedJumpRoughCap dep u`. -/
theorem unifiedWorld_roughnessCost_le_jumpCap [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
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

section LipschitzRoughness

variable [DecidableEq H]

omit pop in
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
private theorem devTimeOf_sub_local_bounds [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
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

omit [DecidableEq H] pop in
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
theorem unifiedWorld_roughnessCost_le_lipschitz [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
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

/-- Sum of squared wander bounds over speakers. This dominates the maximum. -/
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
theorem unifiedWorld_accruedOutputs_roughness_split_le [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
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

section DevWanderMoment

open Unisono.Solutions.Adaptive.UnifiedBoundKernel

theorem wanderBandRms_real (d : Unisono.Spec.Scale ℝ) :
    wanderBandRms d = 2 * Real.exp ((Real.log pop.wander.median - Real.log d.median)
      + (pop.wander.logSd ^ 2 + d.logSd ^ 2)) := by
  have two : (UnifiedWorldKernel.sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  unfold wanderBandRms
  rw [two, sq, sq]
  rfl

theorem wanderBandRms_pos (d : Unisono.Spec.Scale ℝ) : 0 < wanderBandRms d := by
  rw [wanderBandRms_real]
  positivity

theorem wanderPairSq_real : (wanderPairSq : ℝ) =
    (4 * (wanderBandRms pop.shortBand + wanderBandRms pop.longBand)) ^ 2 := by
  have four : (UnifiedWorldKernel.sQ 4 1 : ℝ) = 4 := by
    change ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 4
    norm_num
  unfold wanderPairSq
  rw [four, sq]
  rfl

theorem wanderPairSq_nonneg : (0 : ℝ) ≤ wanderPairSq := by
  rw [wanderPairSq_real]
  exact sq_nonneg _

/-- The two marks within a band are independent. Integrate the square
of the ratio directly, including the negative tilt on the duration. -/
theorem lintegral_wanderBand_sq (d : Unisono.Spec.Scale ℝ)
    {X Y : HyperSpace H R → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 1) hyperMeasure) (hY : HasLaw Y (gaussianReal 0 1) hyperMeasure)
    (hi : IndepFun X Y hyperMeasure) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        ((2 * PathSample.logNorm (Real.log pop.wander.median) pop.wander.logSd (X θ)
          / PathSample.logNorm (Real.log d.median) d.logSd (Y θ)) ^ 2) ∂hyperMeasure
      = ENNReal.ofReal (wanderBandRms d ^ 2) := by
  let m := Real.log pop.wander.median - Real.log d.median
  let a := 2 * pop.wander.logSd
  let b := -2 * d.logSd
  let e (c x : ℝ) := ENNReal.ofReal (Real.exp (c * x))
  have hm (c : ℝ) : Measurable (e c) := by unfold e; fun_prop
  have heq (x y : ℝ) : ENNReal.ofReal
      ((2 * PathSample.logNorm (Real.log pop.wander.median) pop.wander.logSd x
        / PathSample.logNorm (Real.log d.median) d.logSd y) ^ 2) =
        ENNReal.ofReal ((2 * Real.exp m) ^ 2) * (e a x * e b y) := by
    unfold e PathSample.logNorm
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (sq_nonneg _),
      mul_div_assoc, ← Real.exp_sub, mul_pow, mul_pow, ← Real.exp_natCast_mul,
      ← Real.exp_natCast_mul, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    push_cast
    dsimp only [m, a, b]
    congr 3
    ring
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_of_indepFun (f := fun θ => e a (X θ)) (g := fun θ => e b (Y θ))
      ((hm a).comp hx) ((hm b).comp hy) (hi.comp (hm a) (hm b))]
  unfold e
  rw [lintegral_exp_of_hasLaw_gaussian hX, lintegral_exp_of_hasLaw_gaussian hY,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (sq_nonneg _),
    wanderBandRms_real, mul_pow 2 (Real.exp _), mul_pow 2 (Real.exp _),
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
    ← Real.exp_add, mul_assoc, ← Real.exp_add]
  push_cast
  dsimp only [a, b, m]
  congr 3
  ring

omit pop in
private theorem add_rms {f g : HyperSpace H R → ℝ} {a b : ℝ}
    (hm : Measurable f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∫⁻ θ, ENNReal.ofReal (f θ ^ 2) ∂hyperMeasure ≤ ENNReal.ofReal (a ^ 2))
    (hg : ∫⁻ θ, ENNReal.ofReal (g θ ^ 2) ∂hyperMeasure ≤ ENNReal.ofReal (b ^ 2)) :
    ∫⁻ θ, ENNReal.ofReal ((f θ + g θ) ^ 2) ∂hyperMeasure ≤ ENNReal.ofReal ((a + b) ^ 2) := by
  simpa only [Real.sqrt_sq ha, Real.sqrt_sq hb] using
    lintegral_sq_add_le_sqrt_add hm (sq_nonneg a) (sq_nonneg b) hf hg

private def oscillatorSlope : ℝ := wanderBandRms pop.shortBand + wanderBandRms pop.longBand

private theorem slope_nonneg : 0 ≤ oscillatorSlope :=
  add_nonneg (wanderBandRms_pos _).le (wanderBandRms_pos _).le

private theorem measurable_hostLip (h : H) :
    Measurable fun θ : HyperSpace H R => hostWanderLip (extractHyper θ) h := by
  unfold hostWanderLip PathSample.hostWanderAmp PathSample.hostWanderTime PathSample.logNorm
    extractHyper extractHyperCoord
  refine Finset.measurable_sum Finset.univ fun k _ => ?_
  dsimp only
  fun_prop

private theorem measurable_ownLip (x : Option (Fin R)) :
    Measurable fun θ : HyperSpace H R => ownDevWanderLip (extractHyper θ) x := by
  unfold ownDevWanderLip PathSample.devWanderAmp PathSample.devWanderTime PathSample.logNorm
    extractHyper extractHyperCoord
  refine Finset.measurable_sum Finset.univ fun k _ => ?_
  dsimp only
  fun_prop

private theorem measurable_deviceLip (dep : Deployment H R) (x : Option (Fin R)) :
    Measurable fun θ : HyperSpace H R => devWanderLip (extractHyper θ) dep x :=
  (measurable_hostLip _).add (measurable_ownLip _)

private theorem hostLip_sq (h : H) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (hostWanderLip (extractHyper θ) h ^ 2) ∂hyperMeasure
      ≤ ENNReal.ofReal (oscillatorSlope ^ 2) := by
  have band (k : Fin 2) := lintegral_wanderBand_sq
    (H := H) (R := R) (if k = 0 then pop.shortBand else pop.longBand)
    (X := fun θ => θ (.hostWanderAmpG h k)) (Y := fun θ => θ (.hostWanderTimeG h k))
    (measurable_pi_apply _) (measurable_pi_apply _) (hasLaw_hyperCoord_fp _) (hasLaw_hyperCoord_fp _)
    (iIndepFun_hyperCoords_fp.indepFun (show HyperCoord.hostWanderAmpG h k ≠ .hostWanderTimeG h k by simp))
  unfold hostWanderLip
  simp_rw [Fin.sum_univ_two]
  refine add_rms ?_ (wanderBandRms_pos pop.shortBand).le (wanderBandRms_pos pop.longBand).le
    (band 0).le (band 1).le
  unfold PathSample.hostWanderAmp PathSample.hostWanderTime PathSample.logNorm extractHyper extractHyperCoord
  dsimp only
  fun_prop

private theorem ownLip_sq (x : Option (Fin R)) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (ownDevWanderLip (extractHyper θ) x ^ 2) ∂hyperMeasure
      ≤ ENNReal.ofReal (oscillatorSlope ^ 2) := by
  have band (k : Fin 2) := lintegral_wanderBand_sq
    (H := H) (R := R) (if k = 0 then pop.shortBand else pop.longBand)
    (X := fun θ => θ (.devWanderAmpG x k)) (Y := fun θ => θ (.devWanderTimeG x k))
    (measurable_pi_apply _) (measurable_pi_apply _) (hasLaw_hyperCoord_fp _) (hasLaw_hyperCoord_fp _)
    (iIndepFun_hyperCoords_fp.indepFun (show HyperCoord.devWanderAmpG x k ≠ .devWanderTimeG x k by simp))
  unfold ownDevWanderLip
  simp_rw [Fin.sum_univ_two]
  refine add_rms ?_ (wanderBandRms_pos pop.shortBand).le (wanderBandRms_pos pop.longBand).le
    (band 0).le (band 1).le
  unfold PathSample.devWanderAmp PathSample.devWanderTime PathSample.logNorm extractHyper extractHyperCoord
  dsimp only
  fun_prop

private theorem deviceLip_sq (dep : Deployment H R) (x : Option (Fin R)) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (devWanderLip (extractHyper θ) dep x ^ 2) ∂hyperMeasure
      ≤ ENNReal.ofReal ((oscillatorSlope + oscillatorSlope) ^ 2) :=
  add_rms (measurable_hostLip _) slope_nonneg slope_nonneg (hostLip_sq (PathSample.devHost dep x))
    (ownLip_sq x)

/-- A capture and playback device may share a host. This step uses no
independence between the four oscillator envelopes. -/
theorem lintegral_devWanderLip_pair_sq_le (dep : Deployment H R) (r : Fin R) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((devWanderLip (extractHyper θ) dep none
          + devWanderLip (extractHyper θ) dep (some (dep.device r))) ^ 2) ∂hyperMeasure
      ≤ ENNReal.ofReal wanderPairSq := by
  have h := add_nonneg slope_nonneg slope_nonneg
  refine (add_rms (measurable_deviceLip dep none) h h (deviceLip_sq dep none)
    (deviceLip_sq dep (some (dep.device r)))).trans_eq ?_
  rw [wanderPairSq_real]
  unfold oscillatorSlope
  congr 1
  ring

theorem measurable_maxDevWanderLipSq (dep : Deployment H R) :
    Measurable fun θ : HyperSpace H R => ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) :=
  ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun r _ =>
    ((measurable_deviceLip dep none).add (measurable_deviceLip dep (some (dep.device r)))).pow_const 2)

theorem lintegral_maxDevWanderLipSq_le (dep : Deployment H R) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂hyperMeasure
      ≤ ENNReal.ofReal ((R : ℝ) * wanderPairSq) := by
  have hsum (θ : HyperSpace H R) : ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
      = ∑ r : Fin R, ENNReal.ofReal ((devWanderLip (extractHyper θ) dep none
          + devWanderLip (extractHyper θ) dep (some (dep.device r))) ^ 2) :=
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  simp_rw [hsum]
  have hm (r : Fin R) : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal ((devWanderLip (extractHyper θ) dep none
        + devWanderLip (extractHyper θ) dep (some (dep.device r))) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_deviceLip dep none).add (measurable_deviceLip dep (some (dep.device r)))).pow_const 2)
  rw [lintegral_finsetSum _ fun r _ => hm r]
  refine (Finset.sum_le_sum fun r _ => lintegral_devWanderLip_pair_sq_le dep r).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]

end DevWanderMoment

end Unisono.Solutions.Adaptive.Unified
