/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Processes.GaussianLaw
public import Unisono.Spec.Processes.IncrementLaw
public import Unisono.Spec.World

@[expose] public noncomputable section

namespace Unisono.Spec.Processes

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **A stationary Gaussian path has the same law when it is read later.**
Let `W` be a real Gaussian process with continuous paths whose values have
one mean and whose covariance at two times depends only on the time between
them. Then the path read `ℓ` later has the law of the path. -/
theorem map_shift_of_isGaussianProcess {W : Time → Ω → ℝ} (hW : IsGaussianProcess W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {μ₀ : ℝ} (hmean : ∀ t, ∫ ω, W t ω ∂P = μ₀)
    {c : ℝ → ℝ} (hcov : ∀ s t, cov[W s, W t; P] = c (s - t)) (ℓ : ℝ) :
    P.map (fun ω (t : Time) => W (t + ℓ) ω) = P.map (fun ω (t : Time) => W t ω) := by
  have hWs : IsGaussianProcess (fun (t : Time) ω => W (t + ℓ) ω) P :=
    hW.comp_right fun t => t + ℓ
  refine map_eq_of_isGaussianProcess hWs hW ?_ ?_ (fun t => ?_) fun s t => ?_
  · exact aemeasurable_path (fun t => hW.aemeasurable (t + ℓ)) fun ω t =>
      ((hcont ω).comp (continuous_id.add continuous_const)).continuousWithinAt
  · exact aemeasurable_path (fun t => hW.aemeasurable t) fun ω t =>
      (hcont ω).continuousWithinAt
  · rw [hmean, hmean]
  · rw [hcov, hcov]
    congr 1
    ring

/-- **A path with independent increments whose laws depend only on the
length of the period has the same law when it is counted from a later
time.** -/
theorem map_shift_of_hasIncrementLaws {L : ℝ → ℝ → Measure ℝ} {X : ℝ → Ω → ℝ}
    [IsProbabilityMeasure P] (hX : HasIncrementLaws L X P)
    (hright : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t) (ℓ : ℝ)
    (hL : ∀ s t, L (s + ℓ) (t + ℓ) = L s t) :
    P.map (fun ω (t : ℝ) => X (t + ℓ) ω - X ℓ ω) = P.map (fun ω (t : ℝ) => X t ω) := by
  have hY : HasIncrementLaws L (fun t ω => X (t + ℓ) ω - X ℓ ω) P := by
    refine ⟨fun ω => ?_, ?_, fun s t hst => ?_⟩
    · show X (0 + ℓ) ω - X ℓ ω = 0
      rw [zero_add, sub_self]
    · intro n t ht
      have h1 := hX.indep n (fun i => t i + ℓ) fun i j hij => by
        have := ht hij
        linarith
      have h2 : (fun (i : Fin n) ω => (X (t i.succ + ℓ) ω - X ℓ ω)
            - (X (t i.castSucc + ℓ) ω - X ℓ ω))
          = fun (i : Fin n) ω => X (t i.succ + ℓ) ω - X (t i.castSucc + ℓ) ω := by
        funext i ω
        ring
      rw [h2]
      exact h1
    · have h1 := hX.law (s + ℓ) (t + ℓ) (by linarith)
      rw [hL s t] at h1
      have h2 : (fun ω => (X (t + ℓ) ω - X ℓ ω) - (X (s + ℓ) ω - X ℓ ω))
          = fun ω => X (t + ℓ) ω - X (s + ℓ) ω := by
        funext ω
        ring
      rw [h2]
      exact h1
  refine hY.map_path_eq hX ?_ ?_
  · refine aemeasurable_path (fun t => hY.aemeasurable t) fun ω t => ?_
    have h1 : ContinuousWithinAt (fun s => X (s + ℓ) ω) (Set.Ici t) t := by
      have h2 := hright ω (t + ℓ)
      refine ContinuousWithinAt.comp (g := fun s => X s ω) (f := fun s => s + ℓ)
        (t := Set.Ici (t + ℓ)) h2 ?_ ?_
      · exact (continuous_id.add continuous_const).continuousWithinAt
      · intro s hs
        exact add_le_add_left (Set.mem_Ici.mp hs) ℓ
    exact h1.sub continuousWithinAt_const
  · exact aemeasurable_path (fun t => hX.aemeasurable t) hright

end Unisono.Spec.Processes
