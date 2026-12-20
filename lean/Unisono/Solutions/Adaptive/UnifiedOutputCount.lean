/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
public import Unisono.Spec.Models.UnifiedWorldLaws

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld

variable {H : Type} {R : ℕ}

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

end AccruedLinearBounds

end Unisono.Solutions.Adaptive.Unified
