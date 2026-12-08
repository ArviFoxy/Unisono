/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
public import Unisono.Solutions.Adaptive.UnifiedErmBound
public import Unisono.Solutions.Adaptive.UnifiedRegimes
public import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Cost-Aggregation, Missed-Sample, and Optimality-Certification Bridge on `UnifiedWorld`

Connects the per-frame / per-output playout bounds (`UnifiedPlayoutBound`), hyperprior regime
moments (`UnifiedRegimes`), and Borel measurability (`UnifiedMeasurable`) directly to the
long-run average expected cost criterion (`CodedSolution.avgExpectedCost`,
`UnifiedConditionalOptimalWithin`, `UnifiedOptimalWithin`):

1. **Missed-sample bounds on `UnifiedWorld` (`Section 1`):**
   - `missedAt_eq_zero_of_continuous_withinStep`: every continuous step with `|y - x - 1| ≤ u < 1`
     incurs `missedAt = 0`.
   - `missedAt_resume_le_of_latency`: across ANY gap `j < k` between played samples `some x` and
     `some y` on `UnifiedWorld`, the resume jump missed-sample count is bounded directly by
     `1 + (exp (2 * maxClockLogRate) - 1) * (k - j) + dep.rate * exp maxClockLogRate * |L_j - L_k|`
     where `L_j = out j - captured x` and `L_k = out k - captured y` are the playout latencies.
2. **Output-sample counting & deterministic roughness / target accrued bounds (`Section 2`):**
   - `unifiedWorld_outCount_le` & `unifiedWorld_outCount_lintegral_le`: bounds the number of output
     samples leaving before `T` (accounting for negative Gaussian `devStartTime = 10 * G`), with
     explicit finite linear-in-`N` `dynMeasure` integral (`dep.rate * exp maxClockLogRate * N + C`).
   - `unifiedWorld_accruedOutputs_roughness_lintegral_le`: unconditional finite linear-in-`N`
     `dynMeasure` bound on `accruedOutputs roughnessCost (N + 1)` for ANY `WithinStep u` playback.
   - `unifiedWorld_accruedFrames_target_lintegral_le` & `_sq_lintegral_le`: unconditional finite
     linear-in-`N` `unifiedMeasure` bounds on accrued `w.target n` and `(w.target n)²`.
3. **Master Fubini-to-`longRun` & optimality-certification theorems (`Section 3`):**
   - `unified_cond_avgExpectedCost_le_of_linear` & `unified_avgExpectedCost_le_of_cond_linear`:
     turns conditional linear-in-`N` accrued-cost bounds `B θ * N + C θ` into BOTH conditional
     (`dynMeasure`) and integrated (`unifiedMeasure`) `avgExpectedCost` upper bounds.
   - `unifiedConditionalOptimalWithin_of_bounds` & `unifiedOptimalWithin_of_bounds`:
     certifies `UnifiedConditionalOptimalWithin` and `UnifiedOptimalWithin` from proved conditional
     upper bounds `U_cond θ` and proved Bayes lower-bound floors `F_cond θ`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld

variable {H : Type} {R : ℕ}

/-! ## Section 1: Continuous zero-miss and gap-resume latency missed-sample bounds -/

section MissedSampleBounds

/-- Every continuous playback step with `|y - x - 1| ≤ u < 1` incurs zero missed samples. -/
theorem missedAt_eq_zero_of_continuous_withinStep {plays : ℕ → Option ℝ} {k : ℕ} {x y u : ℝ}
    (hu : u < 1) (hx : plays k = some x) (hy : plays (k + 1) = some y)
    (hstep : |y - x - 1| ≤ u) :
    missedAt plays (k + 1) = 0 := by
  unfold missedAt
  rw [hy]
  dsimp only
  have hex : ∃ j < k + 1, (plays j).isSome := ⟨k, Nat.lt_succ_self k, by simp [hx]⟩
  rw [ite_eq_left hex]
  have hfg : Nat.findGreatest (fun j => (plays j).isSome) k = k := by
    refine le_antisymm (Nat.findGreatest_le k) ?_
    exact Nat.le_findGreatest (le_refl k) (by simp [hx])
  simp only [Nat.add_sub_cancel, hfg, hx, Nat.sub_self, Nat.cast_zero, sub_zero]
  have habs := abs_le.mp hstep
  have h1 : ⌊y - x - 1⌋ ≤ 0 := by
    have : y - x - 1 < 1 := by linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast (Int.floor_le (y - x - 1)).trans_lt this)
  have h2 : ⌊1 - (y - x)⌋ ≤ 0 := by
    have : 1 - (y - x) < 1 := by linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast (Int.floor_le (1 - (y - x))).trans_lt this)
  have ht1 : ⌊y - x - 1⌋.toNat = 0 := Int.toNat_eq_zero.mpr h1
  have ht2 : ⌊1 - (y - x)⌋.toNat = 0 := Int.toNat_eq_zero.mpr h2
  omega

/-- **Universal gap-resume missed-sample bound on `UnifiedWorld`:**
for ANY outcome `p : UnifiedSpace H R`, ANY speaker `r : Fin R`, ANY earlier played sample
`(j, x)` and resumed sample `(k, y)` (`j < k`, `0 ≤ x`, `0 ≤ y`), with playout latencies
`L_j = out j - captured x` and `L_k = out k - captured y`, the resume jump missed-sample count
satisfies:
`((⌊y - x - 1⌋ - (k - 1 - j)).toNat + ⌊1 - (y - x)⌋.toNat : ℝ)`
`≤ 1 + (exp (2 * maxClockLogRate) - 1) * (k - j) + dep.rate * exp maxClockLogRate * |L_j - L_k|`. -/
theorem missedAt_resume_le_of_latency [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) {j k : ℕ} (hjk : j < k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let w := unifiedWorld dep p
    let Lj := (w.speaker r).out j - w.captured x
    let Lk := (w.speaker r).out k - w.captured y
    (((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat + ⌊1 - (y - x)⌋.toNat : ℕ) : ℝ)
      ≤ 1 + (Real.exp (2 * maxClockLogRate) - 1) * ((k : ℝ) - (j : ℝ))
        + dep.rate * Real.exp maxClockLogRate * |Lj - Lk| := by
  set w := unifiedWorld dep p
  set Lj := (w.speaker r).out j - w.captured x
  set Lk := (w.speaker r).out k - w.captured y
  have hout := unifiedWorld_out_sub_bounds dep p r hjk.le
  have hkj_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    linarith
  have he_pos : 0 < Real.exp maxClockLogRate := Real.exp_pos _
  have he_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hmul_inv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
    rw [← Real.exp_add]; simp
  have he2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
      = Real.exp (2 * maxClockLogRate) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrate_ne : dep.rate ≠ 0 := dep.rate_pos.ne'
  -- Bound the two mutually-exclusive `.toNat` terms:
  by_cases hxy : x ≤ y
  · -- Forward jump (`x ≤ y`): backward term `⌊1 - (y - x)⌋.toNat ≤ 1`,
    -- and if `y - x ≥ 1` then backward term is `0`!
    have hcap := (unifiedWorld_captured_sub_bounds dep p hx hxy).1
    have hcap_eq : w.captured y - w.captured x = ((w.speaker r).out k - (w.speaker r).out j)
        + (Lj - Lk) := by dsimp only [Lj, Lk]; ring
    have hyx_le : y - x ≤ Real.exp (2 * maxClockLogRate) * ((k : ℝ) - (j : ℝ))
        + dep.rate * Real.exp maxClockLogRate * (Lj - Lk) := by
      have h1 : Real.exp (-maxClockLogRate) * ((y - x) / dep.rate)
          ≤ Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate) + (Lj - Lk) := by
        linarith [hcap, hcap_eq, hout.2]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg dep.rate_pos.le he_pos.le)
      have hlhs : dep.rate * Real.exp maxClockLogRate
          * (Real.exp (-maxClockLogRate) * ((y - x) / dep.rate)) = y - x := by
        calc dep.rate * Real.exp maxClockLogRate
              * (Real.exp (-maxClockLogRate) * ((y - x) / dep.rate))
            = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
              * (dep.rate * ((y - x) / dep.rate)) := by ring
          _ = 1 * (y - x) := by rw [hmul_inv, mul_div_cancel₀ _ hrate_ne]
          _ = y - x := one_mul _
      have hrhs : dep.rate * Real.exp maxClockLogRate
          * (Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate) + (Lj - Lk))
          = Real.exp (2 * maxClockLogRate) * ((k : ℝ) - (j : ℝ))
            + dep.rate * Real.exp maxClockLogRate * (Lj - Lk) := by
        have ht : dep.rate * Real.exp maxClockLogRate
            * (Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate))
            = Real.exp (2 * maxClockLogRate) * ((k : ℝ) - (j : ℝ)) := by
          calc dep.rate * Real.exp maxClockLogRate
                * (Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate))
              = (Real.exp maxClockLogRate * Real.exp maxClockLogRate)
                * (dep.rate * (((k : ℝ) - (j : ℝ)) / dep.rate)) := by ring
            _ = Real.exp (2 * maxClockLogRate) * ((k : ℝ) - (j : ℝ)) := by
                rw [he2, mul_div_cancel₀ _ hrate_ne]
        linarith [mul_add (dep.rate * Real.exp maxClockLogRate)
          (Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate)) (Lj - Lk)]
      linarith
    have hgap_cast : (((k - 1 - j : ℕ) : ℤ) : ℝ) = (k : ℝ) - (j : ℝ) - 1 := by
      have h1 : k - 1 - j + (j + 1) = k := by omega
      have h2 : ((k - 1 - j : ℕ) : ℝ) + ((j : ℝ) + 1) = (k : ℝ) := by exact_mod_cast h1
      simp only [Int.cast_natCast]; linarith
    by_cases hge1 : 1 ≤ y - x
    · -- `1 - (y - x) ≤ 0`, so the backward term is `0`!
      have hb0 : ⌊1 - (y - x)⌋.toNat = 0 :=
        Int.toNat_eq_zero.mpr (Int.floor_le_iff.mpr (by norm_num; linarith))
      rw [hb0, add_zero]
      have hf : ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℝ)
          ≤ max 0 (y - x - ((k : ℝ) - (j : ℝ))) := by
        by_cases hpos : 0 ≤ ⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)
        · have heq : ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℝ)
              = (⌊y - x - 1⌋ : ℝ) - (((k - 1 - j : ℕ) : ℤ) : ℝ) := by
            have := Int.toNat_of_nonneg hpos
            have hcast : (((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℤ) : ℝ)
                = ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)) : ℝ) := by exact_mod_cast this
            simpa only [Int.cast_natCast, Int.cast_sub] using hcast
          rw [heq, hgap_cast]
          have hfl : (⌊y - x - 1⌋ : ℝ) ≤ y - x - 1 := Int.floor_le _
          exact le_max_of_le_right (by linarith)
        · have h0 : (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat = 0 :=
            Int.toNat_eq_zero.mpr (by omega)
          rw [h0]; simp
      have hlj : Lj - Lk ≤ |Lj - Lk| := le_abs_self _
      have hrhs_nn : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((k : ℝ) - (j : ℝ))
          + dep.rate * Real.exp maxClockLogRate * |Lj - Lk| :=
        add_nonneg (mul_nonneg (by linarith) hkj_pos.le)
          (mul_nonneg (mul_nonneg dep.rate_pos.le he_pos.le) (abs_nonneg _))
      refine hf.trans (max_le (by linarith) ?_)
      have hmul_abs := mul_le_mul_of_nonneg_left hlj (mul_nonneg dep.rate_pos.le he_pos.le)
      linarith
    · -- `0 ≤ y - x < 1`: forward term is `0`, backward term is `≤ 1`!
      have hf0 : (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat = 0 := by
        have hfl : ⌊y - x - 1⌋ ≤ 0 :=
          Int.floor_le_iff.mpr (by norm_num; linarith)
        exact Int.toNat_eq_zero.mpr (by omega)
      have hb1 : ⌊1 - (y - x)⌋.toNat ≤ 1 := by
        have hfl : ⌊1 - (y - x)⌋ ≤ 1 :=
          Int.floor_le_iff.mpr (by norm_num; linarith)
        omega
      rw [hf0, zero_add]
      have hb1' : (⌊1 - (y - x)⌋.toNat : ℝ) ≤ 1 := by exact_mod_cast hb1
      have hrhs_nn : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((k : ℝ) - (j : ℝ))
          + dep.rate * Real.exp maxClockLogRate * |Lj - Lk| :=
        add_nonneg (mul_nonneg (by linarith) hkj_pos.le)
          (mul_nonneg (mul_nonneg dep.rate_pos.le he_pos.le) (abs_nonneg _))
      linarith
  · -- Backward jump (`y < x`): forward term is `0`, and `x - y ≤ dep.rate * exp κ * (Lk - Lj)`.
    have hyx : y ≤ x := le_of_not_ge hxy
    have hf0 : (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat = 0 := by
      have hfl : ⌊y - x - 1⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num; linarith)
      exact Int.toNat_eq_zero.mpr (by omega)
    rw [hf0, zero_add]
    have hcap := (unifiedWorld_captured_sub_bounds dep p hy hyx).1
    have hout_nn : 0 ≤ (w.speaker r).out k - (w.speaker r).out j :=
      (mul_nonneg (Real.exp_pos _).le (div_nonneg hkj_pos.le dep.rate_pos.le)).trans hout.1
    have hcap_le : w.captured x - w.captured y ≤ Lk - Lj := by
      dsimp only [Lj, Lk]; linarith
    have hxy_le : x - y ≤ dep.rate * Real.exp maxClockLogRate * |Lj - Lk| := by
      have h1 : Real.exp (-maxClockLogRate) * ((x - y) / dep.rate) ≤ Lk - Lj := hcap.trans hcap_le
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg dep.rate_pos.le he_pos.le)
      have hlhs : dep.rate * Real.exp maxClockLogRate
          * (Real.exp (-maxClockLogRate) * ((x - y) / dep.rate)) = x - y := by
        calc dep.rate * Real.exp maxClockLogRate
              * (Real.exp (-maxClockLogRate) * ((x - y) / dep.rate))
            = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
              * (dep.rate * ((x - y) / dep.rate)) := by ring
          _ = 1 * (x - y) := by rw [hmul_inv, mul_div_cancel₀ _ hrate_ne]
          _ = x - y := one_mul _
      have habs : Lk - Lj ≤ |Lj - Lk| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have h3 := mul_le_mul_of_nonneg_left habs (mul_nonneg dep.rate_pos.le he_pos.le)
      linarith
    have hb_le : (⌊1 - (y - x)⌋.toNat : ℝ) ≤ 1 + (x - y) := by
      by_cases hpos : 0 ≤ ⌊1 - (y - x)⌋
      · have hcast : (⌊1 - (y - x)⌋.toNat : ℝ) = (⌊1 - (y - x)⌋ : ℝ) := by
          have := Int.toNat_of_nonneg hpos
          have hc : ((⌊1 - (y - x)⌋.toNat : ℤ) : ℝ) = (⌊1 - (y - x)⌋ : ℝ) := by exact_mod_cast this
          simpa only [Int.cast_natCast] using hc
        rw [hcast]
        exact (Int.floor_le _).trans (by linarith)
      · have h0 : ⌊1 - (y - x)⌋.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
        rw [h0]; simp; linarith
    have hkj_nn : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((k : ℝ) - (j : ℝ)) :=
      mul_nonneg (by linarith) hkj_pos.le
    linarith

end MissedSampleBounds

/-! ## Section 2: Output-sample counting, roughness, and target-latency accrued bounds -/

section AccruedLinearBounds

/-- Deterministic count bound on output samples leaving before `T` on `UnifiedWorld`. -/
theorem unifiedWorld_outCount_le [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) {T : Time} (hT : 0 ≤ T) :
    (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0)
      ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
          * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1) := by
  set w := unifiedWorld dep p
  set B : ℝ := dep.rate * Real.exp maxClockLogRate
    * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
    (add_nonneg hT (le_max_left _ _))
  set K : ℕ := ⌈B⌉₊
  have hsupp : ∀ k : ℕ, k ∉ Finset.range K →
      (if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hge : ¬ (w.speaker r).out k < T := fun hlt => by
      have hbd := unifiedWorld_out_lt_bound dep p r hlt
      have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
          ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
        have := le_max_right (0 : ℝ) (-PathSample.devStartTime (extractDyn p.2) (dep.device r))
        linarith
      have h2 : dep.rate * Real.exp maxClockLogRate
            * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
      have hK : B ≤ (K : ℝ) := Nat.le_ceil B
      have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    simp [hge]
  rw [tsum_eq_sum hsupp]
  calc ∑ k ∈ Finset.range K, (if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _k ∈ Finset.range K, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
    _ = (K : ℝ≥0∞) := by simp
    _ = ENNReal.ofReal (K : ℝ) := (ENNReal.ofReal_natCast K).symm
    _ ≤ ENNReal.ofReal (B + 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact (Nat.ceil_lt_add_one hB0).le

/-- Expected `max 0 (-devStartTime)` under `dynMeasure` is finite (`≤ 10`). -/
theorem lintegral_neg_devStartTime_le (d : Fin R) :
    ∫⁻ ω : DynSpace H R, ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω) d))
        ∂dynMeasure ≤ ENNReal.ofReal 10 := by
  have hlaw : Measure.map (fun ω : DynSpace H R => ω (.devStartG d)) dynMeasure
      = gaussianReal 0 1 :=
    (measurePreserving_eval_infinitePi dynCoordLaw (.devStartG d)).map_eq
  have hpt : ∀ ω : DynSpace H R,
      max 0 (-PathSample.devStartTime (extractDyn ω) d)
        ≤ 10 * (1 + (ω (.devStartG d)) ^ 2) / 2 := by
    intro ω
    change max 0 (-((1 / 4 : ℝ) * ω (.devStartG d))) ≤ _
    refine max_le (by positivity) ?_
    nlinarith [sq_nonneg (ω (.devStartG d) + 1)]
  have hm : Measurable fun g : ℝ => ENNReal.ofReal (10 * (1 + g ^ 2) / 2) := by fun_prop
  have hmap := lintegral_map hm (measurable_pi_apply (DynCoord.devStartG (H := H) (R := R) d))
    (μ := dynMeasure)
  rw [hlaw] at hmap
  calc ∫⁻ ω, ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω) d)) ∂dynMeasure
      ≤ ∫⁻ ω, ENNReal.ofReal (10 * (1 + (ω (.devStartG d)) ^ 2) / 2) ∂dynMeasure :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ∫⁻ g, ENNReal.ofReal (10 * (1 + g ^ 2) / 2) ∂(gaussianReal 0 1) := hmap.symm
    _ = ENNReal.ofReal (∫ g, (10 * (1 + g ^ 2) / 2) ∂(gaussianReal 0 1)) := by
          have hint : Integrable (fun g : ℝ => 10 * (1 + g ^ 2) / 2) (gaussianReal 0 1) := by
            have hsq : Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1) := by
              simpa using integrable_sq_mul_exp_gaussianReal (a := 0)
            have h1 := ((integrable_const (1 : ℝ)).add hsq).const_mul (10 : ℝ)
            exact h1.div_const 2
          exact (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun g => by positivity)).symm
    _ = ENNReal.ofReal 10 := by
          congr 1
          have hrew : (fun g : ℝ => 10 * (1 + g ^ 2) / 2) = fun g => (5 : ℝ) + 5 * g ^ 2 := by
            funext g; ring
          rw [hrew, integral_add (integrable_const 5)
            ((by simpa using integrable_sq_mul_exp_gaussianReal (a := 0) :
              Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1)).const_mul 5),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_sq_gaussianReal]
          norm_num

/-- **Unconditional linear-in-`N` `dynMeasure` integral of the output-sample count before `N + 1`:**
handles negative Gaussian `devStartTime = 10 * G` cleanly inside the finite startup constant! -/
theorem unifiedWorld_outCount_lintegral_le [DecidableEq H] (dep : Deployment H R)
    (θ : HyperSpace H R) (r : Fin R) (N : ℕ) :
    ∫⁻ ω : DynSpace H R,
        (∑' k : ℕ, if ((Sample.buildWorld θ ω dep).speaker r).out k < (N : ℝ) + 1
          then (1 : ℝ≥0∞) else 0) ∂dynMeasure
      ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
        + ENNReal.ofReal (11 * dep.rate * Real.exp maxClockLogRate + 1) := by
  have hrp : 0 < dep.rate := dep.rate_pos
  have hpt : ∀ ω : DynSpace H R,
      (∑' k : ℕ, if ((Sample.buildWorld θ ω dep).speaker r).out k < (N : ℝ) + 1
          then (1 : ℝ≥0∞) else 0)
      ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
        + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate + 1)
        + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
          * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := by
    intro ω
    refine (unifiedWorld_outCount_le dep (θ, ω) r (by positivity)).trans ?_
    have hrew : dep.rate * Real.exp maxClockLogRate
          * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
        = (dep.rate * Real.exp maxClockLogRate) * (N : ℝ)
          + (dep.rate * Real.exp maxClockLogRate + 1)
          + (dep.rate * Real.exp maxClockLogRate)
            * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by ring
    have hm0 : 0 ≤ dep.rate * Real.exp maxClockLogRate := mul_nonneg hrp.le (Real.exp_pos _).le
    rw [hrew,
      ENNReal.ofReal_add (by positivity) (mul_nonneg hm0 (le_max_left _ _)),
      ENNReal.ofReal_add (by positivity) (by linarith),
      ENNReal.ofReal_mul hm0, ENNReal.ofReal_mul hm0, ENNReal.ofReal_natCast]
  calc ∫⁻ ω, (∑' k : ℕ, if ((Sample.buildWorld θ ω dep).speaker r).out k < (N : ℝ) + 1
          then (1 : ℝ≥0∞) else 0) ∂dynMeasure
      ≤ ∫⁻ ω, (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
          + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate + 1)
          + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
            * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))))
          ∂dynMeasure := lintegral_mono hpt
    _ = ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
          + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate + 1)
          + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
            * ∫⁻ ω, ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
              ∂dynMeasure := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
          + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate + 1)
          + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * ENNReal.ofReal 10 := by
          gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
    _ = ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
          + ENNReal.ofReal (11 * dep.rate * Real.exp maxClockLogRate + 1) := by
          have hm0 : 0 ≤ dep.rate * Real.exp maxClockLogRate :=
            mul_nonneg hrp.le (Real.exp_pos _).le
          rw [add_assoc, ← ENNReal.ofReal_mul hm0,
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 2; ring

/-- **Unconditional linear-in-`N` `dynMeasure` integral of accrued roughness** for ANY nonnegative
playback satisfying `WithinStep u` (`u < 1`), valid on EVERY outcome `θ : HyperSpace H R`. -/
theorem unifiedWorld_accruedOutputs_roughness_lintegral_le [DecidableEq H]
    (dep : Deployment H R) (θ : HyperSpace H R) (plays : DynSpace H R → Fin R → ℕ → Option ℝ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hstep : ∀ ω r k x y, plays ω r k = some x → plays ω r (k + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u)
    (hnn : ∀ ω r k x, plays ω r k = some x → 0 ≤ x)
    (N : ℕ) :
    let cr := unifiedRoughCap dep u
    ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          ((Sample.buildWorld θ ω dep).roughnessCost (plays ω)) ((N : ℝ) + 1) ∂dynMeasure
      ≤ ENNReal.ofReal (cr * dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
        + ENNReal.ofReal (cr * (11 * dep.rate * Real.exp maxClockLogRate + 1)) := by
  have hrp : 0 < dep.rate := dep.rate_pos
  set cr := unifiedRoughCap dep u
  have hcr0 : 0 ≤ cr := by
    dsimp only [cr]; unfold unifiedRoughCap; positivity
  by_cases hR : R = 0
  · subst hR
    simp [World.accruedOutputs]
  · have hRpos : (0 : ℝ≥0∞) < (R : ℝ≥0∞) := by exact_mod_cast Nat.pos_of_ne_zero hR
    have hRne0 : (R : ℝ≥0∞) ≠ 0 := hRpos.ne'
    have hRnetop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hpt : ∀ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          ((Sample.buildWorld θ ω dep).roughnessCost (plays ω)) ((N : ℝ) + 1)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal cr *
            ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
              * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
              + 1) := fun ω => by
      unfold World.accruedOutputs
      gcongr with r _
      calc ∑' k : ℕ, (if ((Sample.buildWorld θ ω dep).speaker r).out k < (N : ℝ) + 1
              then (Sample.buildWorld θ ω dep).roughnessCost (plays ω) r k else 0)
          ≤ ∑' k : ℕ, ENNReal.ofReal cr
              * (if ((Sample.buildWorld θ ω dep).speaker r).out k < (N : ℝ) + 1
                then (1 : ℝ≥0∞) else 0) :=
              tsum_le_tsum fun k => by
                split_ifs
                · rw [mul_one]
                  exact unifiedWorld_roughnessCost_le_const dep (θ, ω)
                    hu0 hu1 (hstep ω) (hnn ω) r k
                · simp
        _ = ENNReal.ofReal cr
              * ∑' k : ℕ, (if ((Sample.buildWorld θ ω dep).speaker r).out k < (N : ℝ) + 1
                then (1 : ℝ≥0∞) else 0) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal cr * ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
              * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
              + 1) := by
              gcongr; exact unifiedWorld_outCount_le dep (θ, ω) r (by positivity)
    have hfm : ∀ r : Fin R, Measurable fun ω : DynSpace H R =>
        ENNReal.ofReal cr * ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
          * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
          + 1) := fun r => by
      change Measurable fun ω : DynSpace H R =>
        ENNReal.ofReal cr * ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
          * ((N : ℝ) + 1 + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
      fun_prop
    have hr_int : ∀ r : Fin R,
        ∫⁻ ω : DynSpace H R, ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
          * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
          ∂dynMeasure
        ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
          + ENNReal.ofReal (11 * dep.rate * Real.exp maxClockLogRate + 1) := fun r => by
      have hm0 : 0 ≤ dep.rate * Real.exp maxClockLogRate := mul_nonneg hrp.le (Real.exp_pos _).le
      have hrew : ∀ ω : DynSpace H R,
          ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
            * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
          = ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
            + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate + 1)
            + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
              * ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := by
        intro ω
        have h1 : dep.rate * Real.exp maxClockLogRate
              * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
            = (dep.rate * Real.exp maxClockLogRate) * (N : ℝ)
              + (dep.rate * Real.exp maxClockLogRate + 1)
              + (dep.rate * Real.exp maxClockLogRate)
                * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by ring
        rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hm0 (le_max_left _ _)),
          ENNReal.ofReal_add (by positivity) (by linarith),
          ENNReal.ofReal_mul hm0, ENNReal.ofReal_mul hm0, ENNReal.ofReal_natCast]
      simp_rw [hrew]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
            + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate + 1)
            + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
              * ∫⁻ ω, ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
                ∂dynMeasure
          ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
            + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate + 1)
            + ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * ENNReal.ofReal 10 := by
              gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
        _ = ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
            + ENNReal.ofReal (11 * dep.rate * Real.exp maxClockLogRate + 1) := by
              rw [add_assoc, ← ENNReal.ofReal_mul hm0,
                ← ENNReal.ofReal_add (by linarith) (by linarith)]
              congr 2; ring
    have hsum_int : ∀ S : Finset (Fin R),
        ∫⁻ ω : DynSpace H R, (∑ r ∈ S, ENNReal.ofReal cr *
          ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
            * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
          ∂dynMeasure
        = ∑ r ∈ S, ENNReal.ofReal cr * ∫⁻ ω : DynSpace H R,
          ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
            * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
          ∂dynMeasure := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert r S hr ih =>
          simp_rw [Finset.sum_insert hr]
          rw [lintegral_add_left (hfm r), ih, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ ω, (Sample.buildWorld θ ω dep).accruedOutputs
            ((Sample.buildWorld θ ω dep).roughnessCost (plays ω)) ((N : ℝ) + 1) ∂dynMeasure
        ≤ ∫⁻ ω, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal cr *
            ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
              * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
              + 1)) ∂dynMeasure := lintegral_mono hpt
      _ = (R : ℝ≥0∞)⁻¹ * ∫⁻ ω, (∑ r : Fin R, ENNReal.ofReal cr *
            ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
              * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
              + 1)) ∂dynMeasure :=
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne0)
      _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal cr *
            ∫⁻ ω, ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
              * ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
              + 1) ∂dynMeasure := by rw [hsum_int Finset.univ]
      _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal cr *
            (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
              + ENNReal.ofReal (11 * dep.rate * Real.exp maxClockLogRate + 1)) := by
            gcongr with r _
            exact hr_int r
      _ = ENNReal.ofReal (cr * dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
            + ENNReal.ofReal (cr * (11 * dep.rate * Real.exp maxClockLogRate + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel hRne0 hRnetop, one_mul,
              mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hcr0, ← ENNReal.ofReal_mul hcr0,
              ← mul_assoc cr]

end AccruedLinearBounds

/-! ## Section 3: Master Fubini-to-`longRun` and optimality-certification theorems -/

section OptimalityBridge

/-- `World.accruedCost` is monotone in the horizon `T : Time`. -/
theorem world_accruedCost_monotone (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights) :
    Monotone fun T : Time => w.accruedCost plays c T := by
  intro T₁ T₂ h12
  dsimp only
  unfold World.accruedCost World.accruedFrames World.accruedOutputs
  have hite : ∀ (t : Time) (v : ℝ≥0∞),
      (if t < T₁ then v else 0) ≤ (if t < T₂ then v else 0) := fun t v => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_lt_of_le h1 h12))
    · exact zero_le
    · exact le_rfl
  gcongr
  · exact hite _ _
  · exact hite _ _
  · exact hite _ _
  · exact hite _ _
  · exact hite _ _
  · exact hite _ _

/-- **Conditional `avgExpectedCost` upper bound from linear-in-`N` accrued-cost bounds** on
`UnifiedWorld`. -/
theorem unified_cond_avgExpectedCost_le_of_linear [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {Msg : Type} (σ : CodedSolution H R Msg)
    (θ : HyperSpace H R) {B C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hlin : ∀ N : ℕ,
      ∫⁻ ω : DynSpace H R, (Sample.buildWorld θ ω dep).accruedCost
        (σ.plays (Sample.buildWorld θ ω dep) lookahead) c ((N : ℝ) + 1) ∂dynMeasure
        ≤ B * (N : ℝ≥0∞) + C) :
    σ.avgExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c ≤ B :=
  longRun_lintegral_le_of_nat
    (fun ω T => (Sample.buildWorld θ ω dep).accruedCost
      (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T)
    (fun _ => world_accruedCost_monotone _ _ _) hC hlin

/-- **Integrated `avgExpectedCost` upper bound from conditional linear-in-`N` bounds** on
`UnifiedWorld` via Fubini (`unified_accrued_eq_lintegral`) + `longRun_lintegral_le_of_nat`. -/
theorem unified_avgExpectedCost_le_of_cond_linear [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {Msg : Type} (σ : CodedSolution H R Msg)
    (hm : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T)
    {B C : HyperSpace H R → ℝ≥0∞} (hmB : Measurable B)
    (hC_int : ∫⁻ θ, C θ ∂hyperMeasure < ⊤)
    (hlin : ∀ N : ℕ, ∀ᵐ θ ∂hyperMeasure,
      ∫⁻ ω : DynSpace H R, (Sample.buildWorld θ ω dep).accruedCost
        (σ.plays (Sample.buildWorld θ ω dep) lookahead) c ((N : ℝ) + 1) ∂dynMeasure
        ≤ B θ * (N : ℝ≥0∞) + C θ) :
    σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ ∫⁻ θ, B θ ∂hyperMeasure := by
  refine longRun_lintegral_le_of_nat
    (fun p T => (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T)
    (fun _ => world_accruedCost_monotone _ _ _) hC_int.ne fun N => ?_
  rw [unified_accrued_eq_lintegral dep lookahead c ((N : ℝ) + 1) σ (hm ((N : ℝ) + 1))]
  calc ∫⁻ θ, (∫⁻ ω, (Sample.buildWorld θ ω dep).accruedCost
          (σ.plays (Sample.buildWorld θ ω dep) lookahead) c ((N : ℝ) + 1) ∂dynMeasure)
          ∂hyperMeasure
      ≤ ∫⁻ θ, (B θ * (N : ℝ≥0∞) + C θ) ∂hyperMeasure := lintegral_mono_ae (hlin N)
    _ = (∫⁻ θ, B θ * (N : ℝ≥0∞) ∂hyperMeasure) + ∫⁻ θ, C θ ∂hyperMeasure :=
          lintegral_add_left (hmB.mul_const _) _
    _ = (∫⁻ θ, B θ ∂hyperMeasure) * (N : ℝ≥0∞) + ∫⁻ θ, C θ ∂hyperMeasure := by
          rw [lintegral_mul_const _ hmB]

/-- **Per-hyperparameter conditional optimality certification helper on `UnifiedWorld`:**
combines `UnifiedCompared`, a proved conditional upper bound `U θ` on `σ`, and a proved conditional
lower-bound floor `F θ` valid for every `UnifiedCompared` solution `τ`, yielding
`UnifiedConditionalOptimalWithin` with explicit gap `ε θ` whenever `U θ ≤ F θ + ε θ`. -/
theorem unifiedConditionalOptimalWithin_of_bounds [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {S : Set (HyperSpace H R)}
    {Msg : Type} {σ : CodedSolution H R Msg}
    (hcmp : UnifiedCompared dep lookahead c u Msg σ)
    {U F ε : HyperSpace H R → ℝ≥0∞}
    (hupper : ∀ᵐ θ ∂hyperMeasure, θ ∈ S →
      σ.avgExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c ≤ U θ)
    (hlower : ∀ (Msg' : Type) (τ : CodedSolution H R Msg'),
      UnifiedCompared dep lookahead c u Msg' τ →
      ∀ᵐ θ ∂hyperMeasure, θ ∈ S →
        F θ ≤ τ.leastExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c)
    (hgap : ∀ θ ∈ S, U θ ≤ F θ + ε θ) :
    UnifiedConditionalOptimalWithin dep lookahead c u S ε σ := by
  refine ⟨hcmp, fun Msg' τ hτ => ?_⟩
  filter_upwards [hupper, hlower Msg' τ hτ] with θ hU hF hθ
  exact (hU hθ).trans ((hgap θ hθ).trans (add_le_add (hF hθ) le_rfl))

/-- **Integrated Bayes optimality certification helper on `UnifiedWorld`:**
combines `UnifiedCompared`, a proved integrated upper bound `U` on `σ`, and a proved integrated
Bayes lower-bound floor `F` valid for every `UnifiedCompared` solution `τ`, yielding
`UnifiedOptimalWithin` with explicit gap `ε` whenever `U ≤ F + ε`. -/
theorem unifiedOptimalWithin_of_bounds [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {Msg : Type} {σ : CodedSolution H R Msg}
    (hcmp : UnifiedCompared dep lookahead c u Msg σ)
    {U F ε : ℝ≥0∞}
    (hupper : σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U)
    (hlower : ∀ (Msg' : Type) (τ : CodedSolution H R Msg'),
      UnifiedCompared dep lookahead c u Msg' τ →
      F ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c)
    (hgap : U ≤ F + ε) :
    UnifiedOptimalWithin dep lookahead c u ε σ :=
  ⟨hcmp, fun Msg' τ hτ => hupper.trans (hgap.trans (add_le_add (hlower Msg' τ hτ) le_rfl))⟩

end OptimalityBridge

end Unisono.Solutions.Adaptive.Unified
