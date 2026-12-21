-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.ProofPrior
public import Unisono.Spec.Models.UnifiedWorld

/-! Numerical moment and performance theorems at the original population law.
A file must opt in explicitly. Importing the research API sets no default. -/

@[expose] public noncomputable section

namespace Unisono.Spec.ProofPrior

@[reducible] scoped instance law : WorldPrior ℝ := proofPrior ℝ

set_option maxHeartbeats 800000 in
scoped instance timing : UnifiedWorld.TimingSupport law := by
  constructor <;> norm_num +instances [WorldPrior.positiveInputs, WorldPrior.fractions,
    List.forall_mem_cons, law, proofPrior]

/-- Expansion used by the original four-retry integration proofs. -/
theorem backoff_eq (p u : ℝ) :
    UnifiedWorld.macRetryBackoff p u =
      if u < p ^ 4 then 8 else if u < p ^ 3 then 4 else if u < p ^ 2 then 2
      else if u < p then 1 else 0 := by
  norm_num +instances [UnifiedWorld.macRetryBackoff, UnifiedWorldKernel.retrySteps,
    law, proofPrior, pow_succ]
  change (if u < p * p * p * p then (8 : ℝ) else if u < p * p * p then 4
    else if u < p * p then 2 else if decide (u < p) then 1 else 0) = _
  simp only [decide_eq_true_eq]

/-- Evaluate projections of this particular prior inside a specialized proof. -/
scoped macro "prior_values" : tactic =>
  `(tactic| dsimp +instances only [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior])

end Unisono.Spec.ProofPrior
