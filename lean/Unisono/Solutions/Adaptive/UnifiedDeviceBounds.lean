/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedClockBounds

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

section OscillatorLinearization

/-- Own-oscillator wander Lipschitz rate of audio device `x` given `θ`. -/
def ownDevWanderLip (θ : HyperPaths H R) (x : Option (Fin R)) : ℝ :=
  ∑ k : Fin 2, 2 * PathSample.devWanderAmp θ x k / PathSample.devWanderTime θ x k

theorem ownDevWanderLip_nonneg (θ : HyperPaths H R) (x : Option (Fin R)) :
    0 ≤ ownDevWanderLip θ x := by
  unfold ownDevWanderLip
  refine Finset.sum_nonneg fun k _ => div_nonneg ?_ (PathSample.logNorm_pos _ _ _).le
  exact mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le

/-- Total deterministic wander Lipschitz rate of audio device `x` on `UnifiedWorld` (combining
its host-coupled component and its own oscillator wander). -/
def devWanderLip (θ : HyperPaths H R) (dep : Deployment H R) (x : Option (Fin R)) : ℝ :=
  hostWanderLip θ (PathSample.devHost dep x) + ownDevWanderLip θ x

theorem devWanderLip_nonneg (θ : HyperPaths H R) (dep : Deployment H R) (x : Option (Fin R)) :
    0 ≤ devWanderLip θ dep x :=
  add_nonneg (hostWanderLip_nonneg θ _) (ownDevWanderLip_nonneg θ x)

/-- Deterministic oscillator-wander Lipschitz bound for audio device `x` on `UnifiedWorld`. -/
theorem unifiedWorld_devLogRate_lipschitz (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (t₁ t₂ : Time) :
    |PathSample.devLogRateAt θ ω dep x t₂ - PathSample.devLogRateAt θ ω dep x t₁|
      ≤ devWanderLip θ dep x * |t₂ - t₁| := by
  refine (abs_clampLogRate_sub_le _ _).trans ?_
  set α := sigmoid (θ (.devHostCouplingG x))
  have hα0 : 0 < α := sigmoid_pos _
  have hα1 : α < 1 := sigmoid_lt_one _
  have hrawH : |PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
        - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁|
      ≤ hostWanderLip θ (PathSample.devHost dep x) * |t₂ - t₁| := by
    unfold PathSample.rawHostLogRateAt
    have hsub : (PathSample.hostSkewScale θ (PathSample.devHost dep x)
            * ω (.hostLogRateG (PathSample.devHost dep x))
          + ∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ (PathSample.devHost dep x) k)
            (PathSample.hostWanderTime θ (PathSample.devHost dep x) k)
            (ω (.hostWanderGP (PathSample.devHost dep x) k)) t₂)
        - (PathSample.hostSkewScale θ (PathSample.devHost dep x)
            * ω (.hostLogRateG (PathSample.devHost dep x))
          + ∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ (PathSample.devHost dep x) k)
            (PathSample.hostWanderTime θ (PathSample.devHost dep x) k)
            (ω (.hostWanderGP (PathSample.devHost dep x) k)) t₁)
        = ∑ k : Fin 2, (scaledBand (PathSample.hostWanderAmp θ (PathSample.devHost dep x) k)
            (PathSample.hostWanderTime θ (PathSample.devHost dep x) k)
            (ω (.hostWanderGP (PathSample.devHost dep x) k)) t₂
          - scaledBand (PathSample.hostWanderAmp θ (PathSample.devHost dep x) k)
            (PathSample.hostWanderTime θ (PathSample.devHost dep x) k)
            (ω (.hostWanderGP (PathSample.devHost dep x) k)) t₁) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc |∑ k : Fin 2, _| ≤ ∑ k : Fin 2, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 2, (2 * PathSample.hostWanderAmp θ (PathSample.devHost dep x) k
            / PathSample.hostWanderTime θ (PathSample.devHost dep x) k) * |t₂ - t₁| := by
            refine Finset.sum_le_sum fun k _ => abs_scaledBand_sub_le
              (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _)
              (hreg.hostWander_cont _ k) t₁ t₂
      _ = hostWanderLip θ (PathSample.devHost dep x) * |t₂ - t₁| := by
            unfold hostWanderLip; rw [Finset.sum_mul]
  have hrawD : |PathSample.ownDevLogRateAt θ ω x t₂ - PathSample.ownDevLogRateAt θ ω x t₁|
      ≤ ownDevWanderLip θ x * |t₂ - t₁| := by
    unfold PathSample.ownDevLogRateAt
    have hsub : (PathSample.devSkewScale θ x * ω (.devLogRateG x)
          + ∑ k : Fin 2, scaledBand (PathSample.devWanderAmp θ x k)
            (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t₂)
        - (PathSample.devSkewScale θ x * ω (.devLogRateG x)
          + ∑ k : Fin 2, scaledBand (PathSample.devWanderAmp θ x k)
            (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t₁)
        = ∑ k : Fin 2, (scaledBand (PathSample.devWanderAmp θ x k)
            (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t₂
          - scaledBand (PathSample.devWanderAmp θ x k)
            (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t₁) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc |∑ k : Fin 2, _| ≤ ∑ k : Fin 2, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 2, (2 * PathSample.devWanderAmp θ x k
            / PathSample.devWanderTime θ x k) * |t₂ - t₁| := by
            refine Finset.sum_le_sum fun k _ => abs_scaledBand_sub_le
              (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _)
              (hreg.devWander_cont x k) t₁ t₂
      _ = ownDevWanderLip θ x * |t₂ - t₁| := by
            unfold ownDevWanderLip; rw [Finset.sum_mul]
  have hcomb : (α * PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
        + (1 - α) * PathSample.ownDevLogRateAt θ ω x t₂)
      - (α * PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁
        + (1 - α) * PathSample.ownDevLogRateAt θ ω x t₁)
      = α * (PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
          - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁)
        + (1 - α) * (PathSample.ownDevLogRateAt θ ω x t₂
          - PathSample.ownDevLogRateAt θ ω x t₁) := by ring
  rw [hcomb]
  calc |α * (PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
          - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁)
        + (1 - α) * (PathSample.ownDevLogRateAt θ ω x t₂
          - PathSample.ownDevLogRateAt θ ω x t₁)|
      ≤ |α * (PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
          - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁)|
        + |(1 - α) * (PathSample.ownDevLogRateAt θ ω x t₂
          - PathSample.ownDevLogRateAt θ ω x t₁)| := abs_add_le _ _
    _ = α * |PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
          - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁|
        + (1 - α) * |PathSample.ownDevLogRateAt θ ω x t₂
          - PathSample.ownDevLogRateAt θ ω x t₁| := by
          rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos (sub_pos.mpr hα1)]
    _ ≤ 1 * (hostWanderLip θ (PathSample.devHost dep x) * |t₂ - t₁|)
        + 1 * (ownDevWanderLip θ x * |t₂ - t₁|) := by
          have h1 : α * |PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
                - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁|
              ≤ 1 * (hostWanderLip θ (PathSample.devHost dep x) * |t₂ - t₁|) :=
            mul_le_mul hα1.le hrawH (abs_nonneg _) zero_le_one
          have h2 : (1 - α) * |PathSample.ownDevLogRateAt θ ω x t₂
                - PathSample.ownDevLogRateAt θ ω x t₁|
              ≤ 1 * (ownDevWanderLip θ x * |t₂ - t₁|) :=
            mul_le_mul (by linarith) hrawD (abs_nonneg _) zero_le_one
          linarith
    _ = devWanderLip θ dep x * |t₂ - t₁| := by unfold devWanderLip; ring

end OscillatorLinearization

end Unisono.Solutions.Adaptive.Unified
