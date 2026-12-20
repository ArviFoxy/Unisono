/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Processes.PauseProcess

@[expose] public noncomputable section

namespace Unisono.Spec.Streaming

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω]

/-- Compound-Poisson episode path. -/
structure IsEpisodePath (rate : ℝ) (F : Measure ℝ) (X : Time → Ω → ℝ) (P : Measure Ω) :
    Prop where
  zero : ∀ ω, X 0 ω = 0
  monotone : ∀ ω, Monotone fun t => X t ω
  rightContinuous : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t
  increments : HasIndepIncrements X P
  law : ∀ s t, s ≤ t →
    HasLaw (fun ω => X t ω - X s ω)
      (Processes.pauseLaw (Real.toNNReal (rate * (t - s))) F) P

theorem sumLaw_dirac_one (n : ℕ) :
    Processes.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [Processes.sumLaw]
  | succ n ih =>
    simp only [Processes.sumLaw, ih]
    rw [Measure.dirac_conv_dirac]
    congr 1
    push_cast
    ring

theorem pauseLaw_dirac_one_compl_intRange (c : ℝ≥0) :
    Processes.pauseLaw c (Measure.dirac (1 : ℝ))
      (Set.range (Int.cast : ℤ → ℝ))ᶜ = 0 := by
  have hm : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
    (Set.countable_range _).measurableSet.compl
  rw [Processes.pauseLaw, Measure.sum_apply _ hm]
  refine (tsum_eq_zero_iff).mpr fun n => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, sumLaw_dirac_one,
    Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
  · simp
  · intro hmem
    exact hmem ⟨(n : ℤ), by simp⟩

/-- At any fixed true time `t`, a unit-jump episode path takes an integer value
almost surely. -/
theorem IsEpisodePath.ae_int_at_dirac_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} {X : Time → Ω → ℝ}
    (hX : IsEpisodePath r (Measure.dirac 1) X P) (t : Time) :
    ∀ᵐ ω ∂P, ∃ k : ℤ, X t ω = (k : ℝ) := by
  have hS : MeasurableSet (Set.range (Int.cast : ℤ → ℝ)) :=
    (Set.countable_range _).measurableSet
  by_cases ht : 0 ≤ t
  · have hlaw := hX.law 0 t ht
    have hfun : (fun ω => X t ω - X 0 ω) = X t := funext fun ω => by rw [hX.zero ω, sub_zero]
    rw [hfun] at hlaw
    rw [ae_iff]
    have hset : {a | ¬∃ k : ℤ, X t a = (k : ℝ)} = X t ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
      ext a; simp [eq_comm]
    rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS.compl, hlaw.map_eq]
    exact pauseLaw_dirac_one_compl_intRange _
  · have ht0 : t ≤ 0 := le_of_not_ge ht
    have hlaw := hX.law t 0 ht0
    have hfun : (fun ω => X 0 ω - X t ω) = fun ω => -X t ω :=
      funext fun ω => by rw [hX.zero ω, zero_sub]
    rw [hfun] at hlaw
    have hae : ∀ᵐ ω ∂P, ∃ k : ℤ, -X t ω = (k : ℝ) := by
      rw [ae_iff]
      have hset : {a | ¬∃ k : ℤ, -X t a = (k : ℝ)}
          = (fun ω => -X t ω) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
        ext a; simp [eq_comm]
      rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS.compl, hlaw.map_eq]
      exact pauseLaw_dirac_one_compl_intRange _
    filter_upwards [hae] with ω ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩

end Unisono.Spec.Streaming
