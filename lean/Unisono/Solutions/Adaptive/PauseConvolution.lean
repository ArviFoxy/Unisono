/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Processes.PauseProcess

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec.Processes (pauseLaw)

section ErlangAndPauseLaw

/-- **Exact two-phase `pauseLaw` splitting (`pauseLaw_twoPhase_eq_conv`):**
for `w ∈ [0, 1]` and probability measures `F₁, F₂`:
`pauseLaw c (ofReal w • F₁ + ofReal (1 - w) • F₂) = pauseLaw (c₁) F₁ ∗ pauseLaw (c₂) F₂`
with `c₁ = toNNReal (w * c)` and `c₂ = toNNReal ((1 - w) * c)`!
Proved cleanly via characteristic functions (`charFun_pauseLaw`). -/
theorem pauseLaw_twoPhase_eq_conv (c : ℝ≥0) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (F₁ F₂ : Measure ℝ) [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] :
    pauseLaw c (ENNReal.ofReal w • F₁ + ENNReal.ofReal (1 - w) • F₂)
      = pauseLaw (Real.toNNReal (w * (c : ℝ))) F₁
          ∗ pauseLaw (Real.toNNReal ((1 - w) * (c : ℝ))) F₂ := by
  let F : Measure ℝ := ENNReal.ofReal w • F₁ + ENNReal.ofReal (1 - w) • F₂
  have : IsProbabilityMeasure F := ⟨by
    simp only [F, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hw0 (sub_nonneg.2 hw1), add_sub_cancel, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure (pauseLaw c F) :=
    ⟨Unisono.Spec.Processes.pauseLaw_univ c F⟩
  have : IsProbabilityMeasure (pauseLaw (Real.toNNReal (w * (c : ℝ))) F₁) :=
    ⟨Unisono.Spec.Processes.pauseLaw_univ _ F₁⟩
  have : IsProbabilityMeasure (pauseLaw (Real.toNNReal ((1 - w) * (c : ℝ))) F₂) :=
    ⟨Unisono.Spec.Processes.pauseLaw_univ _ F₂⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [Unisono.Spec.Processes.charFun_pauseLaw c F t, charFun_conv,
    Unisono.Spec.Processes.charFun_pauseLaw _ F₁ t,
    Unisono.Spec.Processes.charFun_pauseLaw _ F₂ t, ← Complex.exp_add]
  congr 1
  have hcf : charFun F t = (w : ℂ) * charFun F₁ t + ((1 - w : ℝ) : ℂ) * charFun F₂ t := by
    simp only [charFun_apply_real, F]
    rw [integral_add_measure
      ((Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        simp [Complex.norm_exp])).smul_measure ENNReal.ofReal_ne_top)
      ((Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        simp [Complex.norm_exp])).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal (sub_nonneg.2 hw1)]
    simp only [Complex.real_smul]
  rw [hcf, Real.coe_toNNReal _ (mul_nonneg hw0 c.coe_nonneg),
    Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 hw1) c.coe_nonneg)]
  push_cast; ring

end ErlangAndPauseLaw

end Unisono.Solutions.Adaptive
