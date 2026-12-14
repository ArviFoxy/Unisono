/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightDelivery

/-!
# Comparing delay decisions on the reported window

The empirical miss difference between two grid points is the mass in one
interval. The forecast can move that difference by at most one prior weight.
The comparison below keeps that term separate from the observed cost of
hysteresis. It says nothing about unreported blocks or future delay changes.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open Finset Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : ℕ} [DecidableEq H]

def windowBadBlocks (st : AlgSpeakerStats ℝ) (j : ℕ) : ℕ :=
  st.total - min st.total (∑ i ∈ Finset.range (j + 1), st.counts.getD i 0)

/-- Miss fraction before adding the forecast. Empty windows contribute zero. -/
def observedMiss (st : AlgSpeakerStats ℝ) (j : ℕ) : ℝ :=
  (windowBadBlocks st j : ℝ) / st.total

/-- Fraction of the effective sample size contributed by the forecast. -/
def priorShare (p : DerivedParams ℝ) (st : AlgSpeakerStats ℝ) : ℝ :=
  let k := max 1 p.knobs.priorBlocks
  (k : ℝ) / ((st.total + k : ℕ) : ℝ)

private theorem interval_shift (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ)
    (hmax : 0 < p.knobs.maxLat) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ max 1 p.knobs.latGrid) :
    let q := speakerCombMissProb cfg p edges tgt r st
    |(q.getD i 1 - q.getD j 1) - (observedMiss st i - observedMiss st j)| ≤ priorShare p st := by
  intro q
  let pred := speakerPredProbAt cfg p edges tgt r st
  have hbad : windowBadBlocks st j ≤ windowBadBlocks st i := by
    unfold windowBadBlocks
    exact Nat.sub_le_sub_left (min_le_min_left _ (Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.succ_le_succ hij)))) _
  have hcap : windowBadBlocks st i - windowBadBlocks st j ≤ st.total :=
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hpred : 0 ≤ pred i - pred j :=
    sub_nonneg.mpr (speakerPredProbAt_antitone cfg p edges tgt r st hmax hij)
  have hpred' : pred i - pred j ≤ priorShare p st :=
    (sub_le_self _ (speakerPredProbAt_nonneg cfg p edges tgt r st j)).trans
      (speakerPredProbAt_le cfg p edges tgt r st i)
  have h := (missMixture_bounds _ _ _ hcap
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) _ hpred hpred').2.2
  rw [Nat.cast_sub hbad, sub_div, sub_div] at h
  dsimp only [q, observedMiss]
  rw [speakerCombMissProb_getD_eq cfg p edges tgt r st (hij.trans hj),
      speakerCombMissProb_getD_eq cfg p edges tgt r st hj, add_sub_add_comm]
  exact h

theorem speakerCombMissProb_difference (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ)
    (hmax : 0 < p.knobs.maxLat) {i j : ℕ} (hi : i ≤ max 1 p.knobs.latGrid)
    (hj : j ≤ max 1 p.knobs.latGrid) :
    let q := speakerCombMissProb cfg p edges tgt r st
    observedMiss st i - observedMiss st j ≤ q.getD i 1 - q.getD j 1 + priorShare p st := by
  intro q
  rcases le_total i j with h | h
  · have hl := (abs_le.mp (interval_shift cfg p edges tgt r st hmax h hj)).1
    linarith only [hl]
  · have hu := (abs_le.mp (interval_shift cfg p edges tgt r st hmax h hi)).2
    linarith only [hu]

/-- Compare the applied level vector with any grid alternative on the
reported blocks, including the chosen sync anchor. The excess is the exact
hysteresis score increment plus one prior share per speaker, priced in
misses and discontinuities per second. The score excludes playout roughness. -/
theorem chooseLevelsHyst_observed_le (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (prev : List (Fin R × ℝ)) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (hp : 0 ≤ p.weights.missed * cfg.rate + p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) :
    let g := max 1 p.knobs.latGrid
    let G := gridPoint g p.knobs.maxLat
    let w := p.weights
    let pen := w.missed * cfg.rate + w.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))
    let q := fun r => speakerCombMissProb cfg p edges tgt r (win r)
    let score := evalBayesErmScore cfg p q tgt
    let chosen := chooseLevelsHyst cfg p edges tgt win prev
    let best := chooseBayesErm cfg p edges tgt win
    let cost := fun L a : ℝ => w.sync * (L - a)^2 + w.latency * L + w.tracking * (L - tgt)^2
    ∃ (i : Fin R → ℕ) (m : ℕ), (∀ r, chosen r = G (i r) ∧ i r ≤ g) ∧ m ≤ g ∧
      ∀ (j : Fin R → ℕ) (a : ℕ), (∀ r, j r ≤ g) → a ≤ g →
        ∑ r, (cost (chosen r) (G m) + pen * observedMiss (win r) (i r)) ≤
          (∑ r, (cost (G (j r)) (G a) + pen * observedMiss (win r) (j r))) +
          (score chosen - score best) + ∑ r, pen * priorShare p (win r) := by
  intro g G w pen q score chosen best cost
  obtain ⟨i, hi⟩ := chooseLevelsHyst_grid_mem cfg p edges tgt win prev hs
  obtain ⟨m, hm, heq, _⟩ := evalBayesErmScore_grid_eq cfg p q tgt hi hmax hs
  refine ⟨i, m, hi, hm, ?_⟩
  intro j a hj ha
  let x := fun r => cost (chosen r) (G m)
  let y := fun r => cost (G (j r)) (G a)
  have hchosen : score chosen = ∑ r, (x r + pen * (q r).getD (i r) 1) := heq
  have hbest : score best ≤ ∑ r, (y r + pen * (q r).getD (j r) 1) :=
    chooseBayesErm_le_any_grid cfg p edges tgt win ha hj hmax hs
  have hshift : (∑ r, (x r + pen * observedMiss (win r) (i r))) -
      (∑ r, (y r + pen * observedMiss (win r) (j r))) ≤
      (∑ r, (x r + pen * (q r).getD (i r) 1)) -
      (∑ r, (y r + pen * (q r).getD (j r) 1)) + ∑ r, pen * priorShare p (win r) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have h := speakerCombMissProb_difference cfg p edges tgt r (win r) hmax (hi r).2 (hj r)
    change observedMiss (win r) (i r) - observedMiss (win r) (j r) ≤
      (q r).getD (i r) 1 - (q r).getD (j r) 1 + priorShare p (win r) at h
    have hpen := mul_le_mul_of_nonneg_left h (show 0 ≤ pen from hp)
    linarith only [hpen]
  rw [← hchosen] at hshift
  exact (sub_le_iff_le_add.mp (hshift.trans (add_le_add
    (sub_le_sub_left hbest (score chosen)) le_rfl))).trans_eq (by rw [add_comm, ← add_assoc])

end Unisono.Solutions.Tight
