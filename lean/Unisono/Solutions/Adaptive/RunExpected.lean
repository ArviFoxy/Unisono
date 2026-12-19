/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunStepRates

/-!
# The expected cost from rates that depend on the outcome

`run_cost_le_of_step_rates` of `Unisono.Solutions.Adaptive.RunStepRates` bounds the long-run
cost of one run by `runCostRate` at the rates of its counts. When the world is random the rates
depend on the outcome. `runCostRate` is affine in the rates `q`, `φ`, `μ`, `a₁`, `a₂`, so its
mean is `runCostRate` at the means of the rates.

* `integral_affine₃`: the mean of an affine function of three integrable functions.
* `integral_runCostRate`: the mean of `runCostRate` at integrable rates is `runCostRate` at
  their means.
* `coded_expectedCost_le_runCostRate`: if almost surely the cost of the run is at most
  `runCostRate` at rates that depend on the outcome, the expected cost is at most `runCostRate`
  at the means of the rates.

What this file does not show: the almost sure bound of the cost, which is the conclusion of
`run_cost_le_of_step_rates` for almost every outcome.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

/-- **The mean of an affine function of three integrable functions** (`integral_affine₃`) is
the function at their means, under a probability measure. -/
theorem integral_affine₃ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ x y z, F x y z
      = F 0 0 0 + (F 1 0 0 - F 0 0 0) * x + (F 0 1 0 - F 0 0 0) * y + (F 0 0 1 - F 0 0 0) * z)
    {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) :
    Integrable (fun ω => F (f ω) (g ω) (h ω)) P
      ∧ ∫ ω, F (f ω) (g ω) (h ω) ∂P = F (∫ ω, f ω ∂P) (∫ ω, g ω ∂P) (∫ ω, h ω ∂P) := by
  have i0 : Integrable (fun _ : Ω => F 0 0 0) P := integrable_const _
  have i1 : Integrable (fun ω => (F 1 0 0 - F 0 0 0) * f ω) P := hf.const_mul _
  have i2 : Integrable (fun ω => (F 0 1 0 - F 0 0 0) * g ω) P := hg.const_mul _
  have i3 : Integrable (fun ω => (F 0 0 1 - F 0 0 0) * h ω) P := hh.const_mul _
  have i01 : Integrable (fun ω => F 0 0 0 + (F 1 0 0 - F 0 0 0) * f ω) P := i0.add i1
  have i012 : Integrable
      (fun ω => F 0 0 0 + (F 1 0 0 - F 0 0 0) * f ω + (F 0 1 0 - F 0 0 0) * g ω) P := i01.add i2
  have e : (fun ω => F (f ω) (g ω) (h ω)) = fun ω => F 0 0 0 + (F 1 0 0 - F 0 0 0) * f ω
      + (F 0 1 0 - F 0 0 0) * g ω + (F 0 0 1 - F 0 0 0) * h ω := funext fun ω => hF _ _ _
  rw [e, hF (∫ ω, f ω ∂P)]
  refine ⟨i012.add i3, ?_⟩
  rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1, integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp

variable {H : Type} {R : ℕ}

/-- **The mean of the bound of the long-run cost at rates that depend on the outcome**
(`integral_runCostRate`): `runCostRate` at integrable rates is integrable, and its mean is
`runCostRate` at the means of the rates. -/
theorem integral_runCostRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ E ρ ε θ δ Λ : ℝ) (σ : Fin R → ℝ) (σ₀ : ℝ) (y : Decision R)
    (C amin βU βL ν : ℝ) {q φ μ a₁ a₂ : Fin R → Ω → ℝ} (hq : ∀ r, Integrable (q r) P)
    (hφ : ∀ r, Integrable (φ r) P) (hμ : ∀ r, Integrable (μ r) P)
    (ha₁ : ∀ r, Integrable (a₁ r) P) (ha₂ : ∀ r, Integrable (a₂ r) P) :
    Integrable (fun ω => runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin βU βL ν
        (fun r => q r ω) (fun r => φ r ω) (fun r => μ r ω) (fun r => a₁ r ω)
        (fun r => a₂ r ω)) P
      ∧ ∫ ω, runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin βU βL ν
          (fun r => q r ω) (fun r => φ r ω) (fun r => μ r ω) (fun r => a₁ r ω)
          (fun r => a₂ r ω) ∂P
        = runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin βU βL ν
          (fun r => ∫ ω, q r ω ∂P) (fun r => ∫ ω, φ r ω ∂P) (fun r => ∫ ω, μ r ω ∂P)
          (fun r => ∫ ω, a₁ r ω ∂P) (fun r => ∫ ω, a₂ r ω ∂P) := by
  have hSF := fun r => integral_affine₃ (P := P)
    (F := fun x y z => speakerFrameRate m la c u adaptTime Δ ρ ε Λ (σ r)
      (((ToldConfig.ofTold m).capBlock : ℝ) * βU)
      (outsideRate m la c u adaptTime Δ Λ (σ r) x y) z)
    (fun x y z => by
      simp only [speakerFrameRate, outsideRate]
      ring) (hφ r) (ha₁ r) (ha₂ r)
  have hSO := fun r => integral_affine₃ (P := P)
    (F := fun x y z => speakerOutputRate m la c u adaptTime Δ E ρ Λ (σ r) x y z ν)
    (fun x y z => by
      simp only [speakerOutputRate, outsideRate]
      ring) (hμ r) (hφ r) (ha₁ r)
  have key := integral_affine₃ (P := P)
    (F := fun x₁ x₂ x₃ => C * (2 * (holdCost (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) y * βU
        + ((paramsOfTold m la c u adaptTime).weights.missed
          + (paramsOfTold m la c u adaptTime).weights.discontinuities) * x₁) - amin * βL)
      + δ * ((1 + ε) * (((ToldConfig.ofTold m).capBlock : ℝ) * βU * shiftBound c θ σ σ₀)
        + (R : ℝ)⁻¹ * x₂) + (R : ℝ)⁻¹ * x₃)
    (fun x₁ x₂ x₃ => by ring)
    (integrable_finsetSum Finset.univ fun r _ => hq r)
    (integrable_finsetSum Finset.univ fun r _ => (hSF r).1)
    (integrable_finsetSum Finset.univ fun r _ => (hSO r).1)
  refine ⟨key.1, key.2.trans ?_⟩
  rw [integral_finsetSum _ fun r _ => hq r, integral_finsetSum _ fun r _ => (hSF r).1,
    integral_finsetSum _ fun r _ => (hSO r).1]
  simp only [fun r => (hSF r).2, fun r => (hSO r).2]
  rfl

/-- **The expected cost from rates that depend on the outcome**
(`coded_expectedCost_le_runCostRate`). If for almost every outcome the long-run cost of the
run of the algorithm is at most `runCostRate` at the rates of that outcome, and the rates are
integrable with `runCostRate` not negative, then the expected cost is at most `runCostRate` at
the means of the rates. -/
theorem coded_expectedCost_le_runCostRate [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {world : Ω → World H R} (m : Told H R) (la : ℕ+)
    (c : Weights) (u adaptTime Δ E ρ ε θ δ Λ : ℝ) (σ : Fin R → ℝ) (σ₀ : ℝ) (y : Decision R)
    (C amin βU βL ν : ℝ) {q φ μ a₁ a₂ : Fin R → Ω → ℝ} (hq : ∀ r, Integrable (q r) P)
    (hφ : ∀ r, Integrable (φ r) P) (hμ : ∀ r, Integrable (μ r) P)
    (ha₁ : ∀ r, Integrable (a₁ r) P) (ha₂ : ∀ r, Integrable (a₂ r) P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin βU βL ν
      (fun r => q r ω) (fun r => φ r ω) (fun r => μ r ω) (fun r => a₁ r ω) (fun r => a₂ r ω))
    (h : ∀ᵐ ω ∂P, (adaptiveCodedSolutionOfTold m la c u adaptTime).cost (world ω) la c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin βU βL ν
        (fun r => q r ω) (fun r => φ r ω) (fun r => μ r ω) (fun r => a₁ r ω)
        (fun r => a₂ r ω))) :
    (adaptiveCodedSolutionOfTold m la c u adaptTime).expectedCost P world la c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin βU βL ν
        (fun r => ∫ ω, q r ω ∂P) (fun r => ∫ ω, φ r ω ∂P) (fun r => ∫ ω, μ r ω ∂P)
        (fun r => ∫ ω, a₁ r ω ∂P) (fun r => ∫ ω, a₂ r ω ∂P)) := by
  obtain ⟨hint, heq⟩ := integral_runCostRate (P := P) m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C
    amin βU βL ν hq hφ hμ ha₁ ha₂
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint h0]
  exact coded_expectedCost_le_of_ae_cost_le _ la c h

end Unisono.Solutions.Adaptive
