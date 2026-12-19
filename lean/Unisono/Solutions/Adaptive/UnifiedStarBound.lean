/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldGauge
public import Unisono.Solutions.Adaptive.UnifiedBaselines

/-!
# Strictly Stronger Star-Only Graph-Laplacian Asymmetry Lower Bound on `UnifiedWorld`

Establishes a strictly larger Graph-Laplacian asymmetry lower bound on `UnifiedWorld` for every
`Star` coded solution (`CodedSolution.IsStar dep.sender`, i.e., solutions whose messages only
travel to or from `dep.sender`), polymorphic over arbitrary finite deployments
`dep : Deployment H R` with zero `CarriesFramesOn` restriction:

1. **Star-only Graph-Laplacian information & floor (`Section 1`):**
   - `starLaplacianInfo dep θ u`: restricts the pair-split Graph-Laplacian sum of
     `gaugeLaplacianInfo` to sender-incident pairs (`dep.sender ∈ z.1`), proved strictly smaller
     (`starLaplacianInfo_lt_gaugeLaplacianInfo`) whenever two distinct non-sender hosts receive
     distinct shifts (`u h₁ ≠ u h₂`).
   - `starSplitCutoffMean dep θ`: equals `1` (matching `splitCutoffMean θ = 1` from the exact
     cutoff-free Hellinger–Fisher bound in `UnifiedWorldGauge`).
   - `starGaugeAsymLongRunFloor dep θ c uMax u`: dominates `gaugeAsymLongRunFloor` everywhere and
     strictly dominates it whenever `8 * gaugeLaplacianInfo` exceeds the skip-payment cap.
2. **Far-peers static deformation & `StarEq` invariance (`Section 2–3`):**
   - Deforming `pairBaseRttG z ↦ 10 * M` and `pairSplitSpreadG z ↦ -M` on non-sender pairs
     (`dep.sender ∉ z.1`) yields a `StarEq` world (`unifiedWorld_starEq_farPeersStatic`),
     preserving playback, `WithinStep`, and `accruedCost` for every `Star` coded solution.
   - Taking `M → +∞` drives every non-sender pair's Graph-Laplacian term to `0` and its split
     cutoff factor to `1`, transferring `UnifiedWorldGauge.cond_longRun_gaugeAsym_liminf` directly
     to the Star-only floor.
3. **Conditional, integrated, and strict-separation theorems (`Section 4–5`):**
   - `cond_star_longRun_gaugeAsym_lower` and `unified_star_longRun_gaugeAsym_lower`: conditional
     and integrated `leastExpectedCost` lower bounds for every path-measurable `WithinStep uMax`
     `Star` coded solution.
   - `unified_star_floor_strictly_gt_peer_floor` and `unifiedStarGaugeFloor_strictly_gt_peer_sup`:
     strict `<` separation between the universal peer-mesh floor and the Star-only floor on any
     deployment with two distinct remote speaker hosts.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (backlog pairOf refOrientation refOrientation_pairOf handledAt)
open Unisono.Solutions.Baseline (StarEq)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Star-only Graph-Laplacian information, cutoff mean, and long-run floor -/

section StarFloorDefs

/-- The finite set of unordered distinct host pairs incident to `dep.sender`. -/
def starPairs [Fintype H] [DecidableEq H] (dep : Deployment H R) : Finset (HostPair H) :=
  Finset.univ.filter fun z : HostPair H => dep.sender ∈ z.1

/-- Product split-cutoff mean restricted to sender-incident (star) host pairs. -/
def starSplitCutoffMean [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) : ℝ :=
  ∏ z ∈ starPairs dep, splitCutoffMean1D (edgeSpread θ z)

private theorem real_prod_le_one_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

theorem starSplitCutoffMean_eq_one [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) : starSplitCutoffMean dep θ = 1 := by
  unfold starSplitCutoffMean splitCutoffMean1D
  exact Finset.prod_const_one

theorem starSplitCutoffMean_pos [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) : 0 < starSplitCutoffMean dep θ := by
  rw [starSplitCutoffMean_eq_one]; norm_num

theorem starSplitCutoffMean_le_one [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) : starSplitCutoffMean dep θ ≤ 1 := by
  rw [starSplitCutoffMean_eq_one]

theorem splitCutoffMean_le_starSplitCutoffMean [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) : splitCutoffMean θ ≤ starSplitCutoffMean dep θ := by
  rw [starSplitCutoffMean_eq_one]
  exact splitCutoffMean_le_one θ

/-- **Star-only Graph-Laplacian gauge information functional `I^*_θ(u) ≥ 0`** for deployment
`dep : Deployment H R` and host-shift vector `u : H → ℝ`: identical to `gaugeLaplacianInfo`
except the pair-split Graph-Laplacian sum runs ONLY over sender-incident pairs `dep.sender ∈ z.1`.
-/
def starLaplacianInfo [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (u : H → ℝ) : ℝ :=
  (∑ z ∈ starPairs dep, (36 / (edgeSpread θ z) ^ 2) * (edgeShift θ u z) ^ 2)
    + (∑ h : H, (Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ h) ^ 2))
        * (u h) ^ 2)
    + (∑ d : Fin R, (2 : ℝ) * (u (dep.host d)) ^ 2)

theorem starLaplacianInfo_nonneg [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (u : H → ℝ) : 0 ≤ starLaplacianInfo dep θ u := by
  unfold starLaplacianInfo
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun z _ => by positivity
  · exact Finset.sum_nonneg fun h _ => by positivity
  · exact Finset.sum_nonneg fun d _ => by positivity

theorem starLaplacianInfo_pos_of_ne_zero [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) {u : H → ℝ} {h₀ : H} (hu : u h₀ ≠ 0) :
    0 < starLaplacianInfo dep θ u := by
  unfold starLaplacianInfo
  have h1 : 0 ≤ ∑ z ∈ starPairs dep, (36 / (edgeSpread θ z) ^ 2) * (edgeShift θ u z) ^ 2 :=
    Finset.sum_nonneg fun z _ => by positivity
  have h3 : 0 ≤ ∑ d : Fin R, (2 : ℝ) * (u (dep.host d)) ^ 2 :=
    Finset.sum_nonneg fun d _ => by positivity
  have hterm : 0 < (Real.exp (2 * maxClockLogRate)
      / (8 * (PathSample.hostOffsetScale θ h₀) ^ 2)) * (u h₀) ^ 2 := by
    have hsc : 0 < PathSample.hostOffsetScale θ h₀ := PathSample.logNorm_pos _ _ _
    have hu2 : 0 < (u h₀) ^ 2 := sq_pos_of_ne_zero hu
    positivity
  have h2 : (Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ h₀) ^ 2))
        * (u h₀) ^ 2
      ≤ ∑ h : H, (Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ h) ^ 2))
          * (u h) ^ 2 :=
    Finset.single_le_sum (f := fun h => (Real.exp (2 * maxClockLogRate)
      / (8 * (PathSample.hostOffsetScale θ h) ^ 2)) * (u h) ^ 2)
      (fun h _ => by positivity) (Finset.mem_univ h₀)
  linarith

theorem starLaplacianInfo_pos_of_shiftCost_pos [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) {c : Weights} {u : H → ℝ}
    (hpos : 0 < shiftCost c (fun r => u (dep.host r))) :
    0 < starLaplacianInfo dep θ u := by
  by_contra hle
  have hu0 : ∀ r : Fin R, u (dep.host r) = 0 := fun r => by
    by_contra hne
    exact hle (starLaplacianInfo_pos_of_ne_zero dep θ hne)
  have hsc0 : shiftCost c (fun r => u (dep.host r)) = 0 := by
    simp [shiftCost, varFin, meanFin, hu0]
  linarith

theorem starLaplacianInfo_le_gaugeLaplacianInfo [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ : HyperPaths H R) (u : H → ℝ) :
    starLaplacianInfo dep θ u ≤ gaugeLaplacianInfo dep θ u := by
  unfold starLaplacianInfo gaugeLaplacianInfo starPairs
  have hsub : Finset.univ.filter (fun z : HostPair H => dep.sender ∈ z.1) ⊆ Finset.univ :=
    Finset.filter_subset _ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun z : HostPair H => (36 / (edgeSpread θ z) ^ 2) * (edgeShift θ u z) ^ 2)
    (fun z _ _ => by positivity)
  linarith

theorem starLaplacianInfo_eq_zero_iff [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ : HyperPaths H R) (u : H → ℝ) :
    starLaplacianInfo dep θ u = 0 ↔ gaugeLaplacianInfo dep θ u = 0 := by
  constructor
  · intro h0
    have hu0 : ∀ h : H, u h = 0 := fun h => by
      by_contra hne
      linarith [starLaplacianInfo_pos_of_ne_zero dep θ hne]
    unfold gaugeLaplacianInfo edgeShift
    simp [hu0]
  · intro h0
    exact le_antisymm
      ((starLaplacianInfo_le_gaugeLaplacianInfo dep θ u).trans_eq h0)
      (starLaplacianInfo_nonneg dep θ u)

/-- **Strict Graph-Laplacian Fisher-information drop for Star solutions:** whenever two distinct
non-sender hosts receive distinct shifts (`u h₁ ≠ u h₂`), removing peer-to-peer edges strictly
reduces the Graph-Laplacian information (`starLaplacianInfo < gaugeLaplacianInfo`). -/
theorem starLaplacianInfo_lt_gaugeLaplacianInfo [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ : HyperPaths H R) (u : H → ℝ)
    (hpeer : ∃ h₁ h₂ : H, h₁ ≠ dep.sender ∧ h₂ ≠ dep.sender ∧ h₁ ≠ h₂ ∧ u h₁ ≠ u h₂) :
    starLaplacianInfo dep θ u < gaugeLaplacianInfo dep θ u := by
  obtain ⟨h₁, h₂, h₁s, h₂s, h₁₂, hu₁₂⟩ := hpeer
  let z₀ : HostPair H := pairOf h₁ h₂ h₁₂
  have hz₀_not : dep.sender ∉ z₀.1 := by
    intro hmem
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact h₁s rfl
    · exact h₂s rfl
  have hz₀_mem : z₀ ∈ Finset.univ.filter (fun z : HostPair H => dep.sender ∉ z.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀_not⟩
  have hdiff_ne : u (refOrientation H z₀).1.2 - u (refOrientation H z₀).1.1 ≠ 0 := by
    rcases refOrientation_pairOf h₁ h₂ h₁₂ with hp | hp
    · rw [hp]; exact sub_ne_zero.mpr (Ne.symm hu₁₂)
    · rw [hp]; exact sub_ne_zero.mpr hu₁₂
  have hshift_ne : edgeShift θ u z₀ ≠ 0 :=
    div_ne_zero hdiff_ne (edgeRtt_pos θ z₀).ne'
  have hterm_pos : 0 < (36 / (edgeSpread θ z₀) ^ 2) * (edgeShift θ u z₀) ^ 2 := by
    have hsp : 0 < edgeSpread θ z₀ := edgeSpread_pos θ z₀
    have hsq : 0 < (edgeShift θ u z₀) ^ 2 := sq_pos_of_ne_zero hshift_ne
    positivity
  have hrest_pos : 0 < ∑ z ∈ Finset.univ.filter (fun z : HostPair H => dep.sender ∉ z.1),
      (36 / (edgeSpread θ z) ^ 2) * (edgeShift θ u z) ^ 2 :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun z : HostPair H => (36 / (edgeSpread θ z) ^ 2) * (edgeShift θ u z) ^ 2)
      (fun z _ => by positivity) hz₀_mem)
  unfold starLaplacianInfo gaugeLaplacianInfo starPairs
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : HostPair H => dep.sender ∈ z.1)]
  linarith

/-- **Star-only long-run Graph-Laplacian scaling denominator**, balancing
`8 * starLaplacianInfo dep θ u` against the missed-sample skip-payment budget. -/
def starGaugeLongRunDenom [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (u : H → ℝ) : ℝ :=
  max (8 * starLaplacianInfo dep θ u)
    ((3 / 2) * (∑ r : Fin R, speakerShiftCost c (fun r' => u (dep.host r')) r)
      / ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate))))

/-- **Star-only long-run Graph-Laplacian Bayes asymmetry floor** at static hyperparameters `θ`
for weights `c`, speed bound `uMax < 1`, and host-shift direction `u : H → ℝ`. -/
def starGaugeAsymLongRunFloor [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (uMax : ℝ) (u : H → ℝ) : ℝ :=
  if (c.missed : ℝ) = 0 ∨ starLaplacianInfo dep θ u = 0 then 0
  else starSplitCutoffMean dep θ * shiftCost c (fun r => u (dep.host r)) * (1 - uMax)
    * Real.exp (-4 * maxClockLogRate) / (16 * starGaugeLongRunDenom dep θ c u)

theorem starGaugeLongRunDenom_pos [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (u : H → ℝ)
    (hI : 0 < starLaplacianInfo dep θ u) :
    0 < starGaugeLongRunDenom dep θ c u :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem starGaugeLongRunDenom_le_gaugeLongRunDenom [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ : HyperPaths H R) (c : Weights) (u : H → ℝ) :
    starGaugeLongRunDenom dep θ c u ≤ gaugeLongRunDenom dep θ c u :=
  max_le_max_right _ (mul_le_mul_of_nonneg_left
    (starLaplacianInfo_le_gaugeLaplacianInfo dep θ u) (by norm_num))

theorem starGaugeAsymLongRunFloor_nonneg [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) {uMax : ℝ} (hu1 : uMax ≤ 1) (u : H → ℝ) :
    0 ≤ starGaugeAsymLongRunFloor dep θ c uMax u := by
  unfold starGaugeAsymLongRunFloor
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hIpos : 0 < starLaplacianInfo dep θ u :=
      lt_of_le_of_ne (starLaplacianInfo_nonneg dep θ u) (Ne.symm h.2)
    have hDpos : 0 < starGaugeLongRunDenom dep θ c u := starGaugeLongRunDenom_pos dep θ c u hIpos
    have hsc0 : 0 ≤ shiftCost c (fun r => u (dep.host r)) := shiftCost_nonneg c _
    have hsm : 0 < starSplitCutoffMean dep θ := starSplitCutoffMean_pos dep θ
    have hs0 : 0 ≤ 1 - uMax := by linarith
    positivity

theorem starGaugeAsymLongRunFloor_pos [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) {uMax : ℝ} (hu1 : uMax < 1) (u : H → ℝ)
    (hcm : 0 < (c.missed : ℝ))
    (hpos : 0 < shiftCost c (fun r => u (dep.host r))) :
    0 < starGaugeAsymLongRunFloor dep θ c uMax u := by
  have hIpos : 0 < starLaplacianInfo dep θ u :=
    starLaplacianInfo_pos_of_shiftCost_pos dep θ hpos
  have hDpos : 0 < starGaugeLongRunDenom dep θ c u := starGaugeLongRunDenom_pos dep θ c u hIpos
  have hcond : ¬ ((c.missed : ℝ) = 0 ∨ starLaplacianInfo dep θ u = 0) :=
    not_or.mpr ⟨hcm.ne', hIpos.ne'⟩
  unfold starGaugeAsymLongRunFloor
  rw [ite_eq_right hcond]
  have hsm : 0 < starSplitCutoffMean dep θ := starSplitCutoffMean_pos dep θ
  have hs0 : 0 < 1 - uMax := sub_pos.mpr hu1
  positivity

theorem gaugeAsymLongRunFloor_le_starGaugeAsymLongRunFloor [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ : HyperPaths H R) (c : Weights) {uMax : ℝ} (hu1 : uMax ≤ 1)
    (u : H → ℝ) :
    gaugeAsymLongRunFloor dep θ c uMax u ≤ starGaugeAsymLongRunFloor dep θ c uMax u := by
  unfold gaugeAsymLongRunFloor starGaugeAsymLongRunFloor
  by_cases h : (c.missed : ℝ) = 0 ∨ gaugeLaplacianInfo dep θ u = 0
  · have h' : (c.missed : ℝ) = 0 ∨ starLaplacianInfo dep θ u = 0 :=
      h.imp id (starLaplacianInfo_eq_zero_iff dep θ u).mpr
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ ((c.missed : ℝ) = 0 ∨ starLaplacianInfo dep θ u = 0) := fun hs =>
      h (hs.imp id (starLaplacianInfo_eq_zero_iff dep θ u).mp)
    rw [ite_eq_right h, ite_eq_right h']
    push Not at h h'
    have hIstar : 0 < starLaplacianInfo dep θ u :=
      lt_of_le_of_ne (starLaplacianInfo_nonneg dep θ u) (Ne.symm h'.2)
    have hDstar_pos : 0 < starGaugeLongRunDenom dep θ c u :=
      starGaugeLongRunDenom_pos dep θ c u hIstar
    have hD_le := starGaugeLongRunDenom_le_gaugeLongRunDenom dep θ c u
    have hK_nn : 0 ≤ shiftCost c (fun r => u (dep.host r)) * (1 - uMax)
        * Real.exp (-4 * maxClockLogRate) := by
      have hsc := shiftCost_nonneg c (fun r => u (dep.host r))
      have hu : 0 ≤ 1 - uMax := by linarith
      positivity
    have hnum_le : splitCutoffMean θ * shiftCost c (fun r => u (dep.host r)) * (1 - uMax)
          * Real.exp (-4 * maxClockLogRate)
        ≤ starSplitCutoffMean dep θ * shiftCost c (fun r => u (dep.host r)) * (1 - uMax)
          * Real.exp (-4 * maxClockLogRate) := by
      have h1 := mul_le_mul_of_nonneg_right
        (splitCutoffMean_le_starSplitCutoffMean dep θ) hK_nn
      linarith
    have hnum_nn : 0 ≤ starSplitCutoffMean dep θ * shiftCost c (fun r => u (dep.host r))
        * (1 - uMax) * Real.exp (-4 * maxClockLogRate) := by
      have hsm := (starSplitCutoffMean_pos dep θ).le
      linarith [mul_nonneg hsm hK_nn]
    exact (div_le_div_of_nonneg_right hnum_le (by linarith [hDstar_pos, hD_le])).trans
      (div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith))

/-- **Pointwise strict dominance of the Star-only floor over the universal peer-mesh floor**
whenever `starGaugeLongRunDenom < gaugeLongRunDenom` (which holds whenever `8 * gaugeLaplacianInfo`
exceeds the missed-sample skip-payment budget and two non-sender hosts receive distinct shifts). -/
theorem gaugeAsymLongRunFloor_lt_starGaugeAsymLongRunFloor_of_denom_lt [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ : HyperPaths H R) (c : Weights) {uMax : ℝ} (hu1 : uMax < 1)
    (u : H → ℝ) (hcm : 0 < (c.missed : ℝ))
    (hpos : 0 < shiftCost c (fun r => u (dep.host r)))
    (hD_lt : starGaugeLongRunDenom dep θ c u < gaugeLongRunDenom dep θ c u) :
    gaugeAsymLongRunFloor dep θ c uMax u < starGaugeAsymLongRunFloor dep θ c uMax u := by
  have hIpos : 0 < gaugeLaplacianInfo dep θ u :=
    gaugeLaplacianInfo_pos_of_shiftCost_pos dep θ hpos
  have hIstar : 0 < starLaplacianInfo dep θ u :=
    starLaplacianInfo_pos_of_shiftCost_pos dep θ hpos
  have hDstar_pos : 0 < starGaugeLongRunDenom dep θ c u :=
    starGaugeLongRunDenom_pos dep θ c u hIstar
  have hc1 : ¬ ((c.missed : ℝ) = 0 ∨ gaugeLaplacianInfo dep θ u = 0) :=
    not_or.mpr ⟨hcm.ne', hIpos.ne'⟩
  have hc2 : ¬ ((c.missed : ℝ) = 0 ∨ starLaplacianInfo dep θ u = 0) :=
    not_or.mpr ⟨hcm.ne', hIstar.ne'⟩
  unfold gaugeAsymLongRunFloor starGaugeAsymLongRunFloor
  rw [ite_eq_right hc1, ite_eq_right hc2, starSplitCutoffMean_eq_one,
    show splitCutoffMean θ = 1 from rfl]
  have hK_pos : 0 < 1 * shiftCost c (fun r => u (dep.host r)) * (1 - uMax)
      * Real.exp (-4 * maxClockLogRate) := by
    have hu : 0 < 1 - uMax := sub_pos.mpr hu1
    positivity
  exact div_lt_div_of_pos_left hK_pos (by positivity) (by linarith)

/-! ### Measurability and uniform upper bound for integrated comparison -/

private theorem measurable_xiPairNet_aux (i j : H) :
    Measurable fun θ : HyperPaths H R => PathSample.xiPairNet θ i j := by
  unfold PathSample.xiPairNet PathSample.xiNet
  exact ((measurable_const.mul (measurable_pi_apply HyperCoord.xiGlobalNet)).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostNet i)))).max
    ((measurable_const.mul (measurable_pi_apply HyperCoord.xiGlobalNet)).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostNet j))))

private theorem measurable_edgeSpread_aux [DecidableEq H] (z : HostPair H) :
    Measurable fun θ : HyperPaths H R => edgeSpread θ z := by
  unfold edgeSpread PathSample.splitSpread
  split_ifs with h
  · exact measurable_const
  · refine measurable_const.mul (continuous_sigmoid.measurable.comp ?_)
    let i := (refOrientation H z).1.1
    let j := (refOrientation H z).1.2
    have hdrv : Measurable fun θ : HyperPaths H R =>
        PathSample.xiPairNet θ i j + (2 / 5) * θ (.xiPairRoute (pairOf i j h)) :=
      (measurable_xiPairNet_aux i j).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.xiPairRoute (pairOf i j h))))
    exact (measurable_const.add (measurable_const.mul hdrv)).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.pairSplitSpreadG (pairOf i j h))))

private theorem measurable_edgeRtt_aux [DecidableEq H] (z : HostPair H) :
    Measurable fun θ : HyperPaths H R => edgeRtt θ z := by
  unfold edgeRtt PathSample.baseRtt
  split_ifs with h
  · exact measurable_const
  · refine Real.continuous_exp.measurable.comp ?_
    let i := (refOrientation H z).1.1
    let j := (refOrientation H z).1.2
    have hdrv : Measurable fun θ : HyperPaths H R =>
        PathSample.xiPairNet θ i j + (7 / 20) * θ (.xiPairRoute (pairOf i j h)) :=
      (measurable_xiPairNet_aux i j).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.xiPairRoute (pairOf i j h))))
    exact (measurable_const.add (measurable_const.mul hdrv)).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.pairBaseRttG (pairOf i j h))))

private theorem measurable_edgeShift_aux [DecidableEq H] (u : H → ℝ) (z : HostPair H) :
    Measurable fun θ : HyperPaths H R => edgeShift θ u z :=
  measurable_const.div (measurable_edgeRtt_aux z)

private theorem measurable_hostOffsetScale_aux (h : H) :
    Measurable fun θ : HyperPaths H R => PathSample.hostOffsetScale θ h :=
  Real.continuous_exp.measurable.comp
    (measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.hostOffsetScaleG h))))

theorem measurable_starSplitCutoffMean [Fintype H] [DecidableEq H] (dep : Deployment H R) :
    Measurable fun θ : HyperPaths H R => starSplitCutoffMean dep θ := by
  simp only [starSplitCutoffMean_eq_one]
  exact measurable_const

theorem measurable_starLaplacianInfo [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (u : H → ℝ) : Measurable fun θ : HyperPaths H R => starLaplacianInfo dep θ u := by
  unfold starLaplacianInfo
  refine ((Finset.measurable_sum _ fun z _ => ?_).add
    (Finset.measurable_sum _ fun h _ => ?_)).add measurable_const
  · exact (measurable_const.div ((measurable_edgeSpread_aux z).pow_const 2)).mul
      ((measurable_edgeShift_aux u z).pow_const 2)
  · exact (measurable_const.div
      (measurable_const.mul ((measurable_hostOffsetScale_aux h).pow_const 2))).mul measurable_const

theorem measurable_starGaugeLongRunDenom [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : H → ℝ) :
    Measurable fun θ : HyperPaths H R => starGaugeLongRunDenom dep θ c u :=
  (measurable_const.mul (measurable_starLaplacianInfo dep u)).max measurable_const

theorem measurable_starGaugeAsymLongRunFloor [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (uMax : ℝ) (u : H → ℝ) :
    Measurable fun θ : HyperPaths H R => starGaugeAsymLongRunFloor dep θ c uMax u := by
  unfold starGaugeAsymLongRunFloor
  have hset : MeasurableSet
      {θ : HyperPaths H R | (c.missed : ℝ) = 0 ∨ starLaplacianInfo dep θ u = 0} :=
    (MeasurableSet.const ((c.missed : ℝ) = 0)).union
      ((measurableSet_singleton 0).preimage (measurable_starLaplacianInfo dep u))
  refine Measurable.ite hset measurable_const ?_
  exact (((measurable_starSplitCutoffMean dep |>.mul measurable_const).mul measurable_const).mul
    measurable_const).div (measurable_const.mul (measurable_starGaugeLongRunDenom dep c u))

/-- Uniform finite upper bound on `gaugeAsymLongRunFloor` independent of static hyperparameters `θ`
(ensuring its `staticHyperMeasure`-integral is strictly finite). -/
theorem gaugeAsymLongRunFloor_le_bound [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (uMax : ℝ) (u : H → ℝ) :
    gaugeAsymLongRunFloor dep θ c uMax u
      ≤ max 0 (1 - uMax) * ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate))) := by
  set ρ_lo : ℝ := dep.rate * Real.exp (-maxClockLogRate)
  have hρlo : 0 < ρ_lo := mul_pos dep.rate_pos (Real.exp_pos _)
  have hB_nn : 0 ≤ max 0 (1 - uMax) * ((c.missed : ℝ) * ρ_lo) :=
    mul_nonneg (le_max_left _ _) (mul_nonneg c.missed.coe_nonneg hρlo.le)
  unfold gaugeAsymLongRunFloor
  split_ifs with h
  · exact hB_nn
  · push Not at h
    have hcm : 0 < (c.missed : ℝ) := lt_of_le_of_ne c.missed.coe_nonneg (Ne.symm h.1)
    have hIpos : 0 < gaugeLaplacianInfo dep θ u :=
      lt_of_le_of_ne (gaugeLaplacianInfo_nonneg dep θ u) (Ne.symm h.2)
    have hDpos : 0 < gaugeLongRunDenom dep θ c u := gaugeLongRunDenom_pos dep θ c u hIpos
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · have hsc0 : shiftCost c (fun r : Fin 0 => u (dep.host r)) = 0 := by
        simp [shiftCost, varFin, meanFin]
      rw [hsc0]; simp only [mul_zero, zero_mul, zero_div]; exact hB_nn
    · set x : Fin R → ℝ := fun r => u (dep.host r)
      rcases eq_or_lt_of_le (shiftCost_nonneg c x) with hsc0 | hsc_pos
      · rw [← hsc0]; simp only [mul_zero, zero_mul, zero_div]; exact hB_nn
      · have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        have hsum_nn : 0 ≤ ∑ r : Fin R, speakerShiftCost c x r :=
          Finset.sum_nonneg fun r _ => speakerShiftCost_nonneg c x r
        have hsc_le : shiftCost c x ≤ ∑ r : Fin R, speakerShiftCost c x r := by
          have h1 := shiftCost_le_avg_speakerShiftCost c hR x
          have h2 : (∑ r : Fin R, speakerShiftCost c x r) / (R : ℝ)
              ≤ ∑ r : Fin R, speakerShiftCost c x r :=
            div_le_self hsum_nn hR1
          linarith
        have hsum_pos : 0 < ∑ r : Fin R, speakerShiftCost c x r := lt_of_lt_of_le hsc_pos hsc_le
        have hDge : (3 / 2) * (∑ r : Fin R, speakerShiftCost c x r) / ((c.missed : ℝ) * ρ_lo)
            ≤ gaugeLongRunDenom dep θ c u := le_max_right _ _
        have hfrac : shiftCost c x / (16 * gaugeLongRunDenom dep θ c u)
            ≤ (c.missed : ℝ) * ρ_lo := by
          rw [div_le_iff₀ (by positivity)]
          have hmul : (3 / 2) * (∑ r : Fin R, speakerShiftCost c x r)
              ≤ gaugeLongRunDenom dep θ c u * ((c.missed : ℝ) * ρ_lo) :=
            (div_le_iff₀ (mul_pos hcm hρlo)).mp hDge
          nlinarith
        have hsm1 : splitCutoffMean θ ≤ 1 := splitCutoffMean_le_one θ
        have hsm0 : 0 < splitCutoffMean θ := splitCutoffMean_pos θ
        have hexp1 : Real.exp (-4 * maxClockLogRate) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [maxClockLogRate_pos])
        have hexp0 : 0 < Real.exp (-4 * maxClockLogRate) := Real.exp_pos _
        have hrew : splitCutoffMean θ * shiftCost c x * (1 - uMax)
              * Real.exp (-4 * maxClockLogRate) / (16 * gaugeLongRunDenom dep θ c u)
            = (splitCutoffMean θ * Real.exp (-4 * maxClockLogRate))
              * (1 - uMax) * (shiftCost c x / (16 * gaugeLongRunDenom dep θ c u)) := by ring
        rw [hrew]
        rcases le_total (1 - uMax) 0 with hu_le | hu_ge
        · have hnonpos : (splitCutoffMean θ * Real.exp (-4 * maxClockLogRate))
              * (1 - uMax) * (shiftCost c x / (16 * gaugeLongRunDenom dep θ c u)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (mul_pos hsm0 hexp0).le hu_le)
              (div_nonneg hsc_pos.le (by positivity))
          exact hnonpos.trans hB_nn
        · have hprod1 : splitCutoffMean θ * Real.exp (-4 * maxClockLogRate) ≤ 1 := by nlinarith
          have h1 : (splitCutoffMean θ * Real.exp (-4 * maxClockLogRate)) * (1 - uMax)
              ≤ max 0 (1 - uMax) := by
            have hle1 : (splitCutoffMean θ * Real.exp (-4 * maxClockLogRate)) * (1 - uMax)
                ≤ 1 - uMax := mul_le_of_le_one_left hu_ge hprod1
            exact hle1.trans (le_max_right _ _)
          exact mul_le_mul h1 hfrac (div_nonneg hsc_pos.le (by positivity)) (le_max_left _ _)

theorem lintegral_gaugeAsymLongRunFloor_ne_top [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (c : Weights) (uMax : ℝ) (u : H → ℝ) :
    ∫⁻ θ_s, ENNReal.ofReal
        (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure ≠ ⊤ := by
  set B : ℝ := max 0 (1 - uMax) * ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
  have hle : ∫⁻ θ_s, ENNReal.ofReal
        (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure
      ≤ ENNReal.ofReal B := by
    calc ∫⁻ θ_s, ENNReal.ofReal
            (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
            ∂staticHyperMeasure
        ≤ ∫⁻ _ : StaticHyperSpace H R, ENNReal.ofReal B ∂staticHyperMeasure :=
            lintegral_mono fun θ_s => ENNReal.ofReal_le_ofReal
              (gaugeAsymLongRunFloor_le_bound dep _ c uMax u)
      _ = ENNReal.ofReal B := by rw [lintegral_const, measure_univ, mul_one]
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

end StarFloorDefs

/-! ## Section 2: Far-peers static deformation and `StarEq` invariance on `UnifiedWorld` -/

section FarPeersStarEq

/-- Two hyperparameter path tuples `(θ, θ')` agree everywhere except possibly on `pairBaseRttG z`
and `pairSplitSpreadG z` for non-sender peer pairs `z` (`sender ∉ z.1`). -/
def PeerHyperOnlyDiff (sender : H) (θ θ' : HyperPaths H R) : Prop :=
  ∀ c : HyperCoord H R,
    (∀ z : HostPair H, (c = .pairBaseRttG z ∨ c = .pairSplitSpreadG z) → sender ∈ z.1) →
    θ' c = θ c

private theorem PeerHyperOnlyDiff.non_peer {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (c : HyperCoord H R)
    (hc : ∀ z : HostPair H, c ≠ .pairBaseRttG z ∧ c ≠ .pairSplitSpreadG z) :
    θ' c = θ c :=
  h c fun z hz => False.elim (hz.elim (hc z).1 (hc z).2)

private theorem PeerHyperOnlyDiff.xiNet_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i : H) :
    PathSample.xiNet θ' i = PathSample.xiNet θ i := by
  unfold PathSample.xiNet
  rw [h.non_peer .xiGlobalNet (fun _ => ⟨by simp, by simp⟩),
    h.non_peer (.xiHostNet i) (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.xiPairNet_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i j : H) :
    PathSample.xiPairNet θ' i j = PathSample.xiPairNet θ i j := by
  unfold PathSample.xiPairNet; rw [h.xiNet_eq i, h.xiNet_eq j]

private theorem PeerHyperOnlyDiff.xiPair_eq [DecidableEq H] {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i j : H) :
    PathSample.xiPair θ' i j = PathSample.xiPair θ i j := by
  unfold PathSample.xiPair
  split_ifs with heq
  · rfl
  · exact h.non_peer (.xiPairRoute (pairOf i j heq)) (fun _ => ⟨by simp, by simp⟩)

private theorem PeerHyperOnlyDiff.baseRtt_eq [DecidableEq H] {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') {i j : H} (hij : i = sender ∨ j = sender) :
    PathSample.baseRtt θ' i j = PathSample.baseRtt θ i j := by
  unfold PathSample.baseRtt
  split_ifs with heq
  · rfl
  · dsimp only
    have hmem : sender ∈ (pairOf i j heq).1 := by
      rcases hij with rfl | rfl
      · exact Sym2.mem_mk_left i j
      · exact Sym2.mem_mk_right i j
    rw [h.xiPairNet_eq i j,
      h.non_peer (.xiPairRoute (pairOf i j heq)) (fun _ => ⟨by simp, by simp⟩),
      h (.pairBaseRttG (pairOf i j heq)) (fun z hz => by
        rcases hz with h1 | h2
        · cases HyperCoord.pairBaseRttG.inj h1; exact hmem
        · cases h2)]

private theorem PeerHyperOnlyDiff.splitSpread_eq [DecidableEq H] {sender : H}
    {θ θ' : HyperPaths H R} (h : PeerHyperOnlyDiff sender θ θ') {i j : H}
    (hij : i = sender ∨ j = sender) :
    PathSample.splitSpread θ' i j = PathSample.splitSpread θ i j := by
  unfold PathSample.splitSpread
  split_ifs with heq
  · rfl
  · dsimp only
    have hmem : sender ∈ (pairOf i j heq).1 := by
      rcases hij with rfl | rfl
      · exact Sym2.mem_mk_left i j
      · exact Sym2.mem_mk_right i j
    rw [h.xiPairNet_eq i j,
      h.non_peer (.xiPairRoute (pairOf i j heq)) (fun _ => ⟨by simp, by simp⟩),
      h (.pairSplitSpreadG (pairOf i j heq)) (fun z hz => by
        rcases hz with h1 | h2
        · cases h1
        · cases HyperCoord.pairSplitSpreadG.inj h2; exact hmem)]

private theorem PeerHyperOnlyDiff.baseSplit_eq [DecidableEq H] {sender : H}
    {θ θ' : HyperPaths H R} {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ')
    {i j : H} (hij : i = sender ∨ j = sender) :
    PathSample.baseSplit θ' ω i j = PathSample.baseSplit θ ω i j := by
  unfold PathSample.baseSplit
  split_ifs with heq
  · rfl
  · dsimp only; rw [h.splitSpread_eq hij]

private theorem PeerHyperOnlyDiff.hostRegime_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i : H) (t : Time) :
    PathSample.hostRegime θ' i t = PathSample.hostRegime θ i t := by
  unfold PathSample.hostRegime PathSample.hostSwRate
  rw [h.non_peer (.swHostCells i) (fun _ => ⟨by simp, by simp⟩),
    h.non_peer (.swHostRateG i) (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.linkRegime_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i j : H) (t : Time) :
    PathSample.linkRegime θ' i j t = PathSample.linkRegime θ i j t := by
  unfold PathSample.linkRegime PathSample.linkSwRate
  rw [h.non_peer (.swLinkCells i j) (fun _ => ⟨by simp, by simp⟩),
    h.non_peer (.swLinkRateG i j) (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.hostGP_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i : H) (idx : Fin 4) (t : Time) :
    PathSample.hostGP θ' i idx t = PathSample.hostGP θ i idx t := by
  unfold PathSample.hostGP
  rw [h.non_peer (.hostModGP i idx) (fun _ => ⟨by simp, by simp⟩),
    h.non_peer (.hostModTimeG i idx) (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.linkGP_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i j : H) (idx : Fin 7) (t : Time) :
    PathSample.linkGP θ' i j idx t = PathSample.linkGP θ i j idx t := by
  unfold PathSample.linkGP
  rw [h.non_peer (.linkModGP i j idx) (fun _ => ⟨by simp, by simp⟩),
    h.non_peer (.linkModTimeG i j idx) (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.devGP_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (x : Option (Fin R)) (idx : Fin 3) (t : Time) :
    PathSample.devGP θ' x idx t = PathSample.devGP θ x idx t := by
  unfold PathSample.devGP
  rw [h.non_peer (.devModGP x idx) (fun _ => ⟨by simp, by simp⟩),
    h.non_peer (.devModTimeG x idx) (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.chGP_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (t : Time) :
    PathSample.chGP θ' t = PathSample.chGP θ t := by
  unfold PathSample.chGP
  rw [h.non_peer .chModGP (fun _ => ⟨by simp, by simp⟩),
    h.non_peer .chModTimeG (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.pairGP_eq [DecidableEq H] {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i j : H) (t : Time) :
    PathSample.pairGP θ' i j t = PathSample.pairGP θ i j t := by
  unfold PathSample.pairGP
  split_ifs with heq
  · rfl
  · dsimp only
    rw [h.non_peer (.pairModGP (pairOf i j heq)) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.pairModTimeG (pairOf i j heq)) (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.hostBlockLoad_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i : H) (m : ℤ) (t : Time) (k : Fin 2) :
    PathSample.hostBlockLoad θ' i m t k = PathSample.hostBlockLoad θ i m t k := by
  unfold PathSample.hostBlockLoad PathSample.xiOs
  dsimp only; congr 1; congr 1; funext j; split_ifs
  · rw [h.non_peer (.xiHostOs i) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.hostRegimeParam i 0 m) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.hostRegimeParam i 1 m) (fun _ => ⟨by simp, by simp⟩), h.hostGP_eq]
  · rw [h.xiNet_eq i,
      h.non_peer (.hostRegimeParam i 2 m) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.hostRegimeParam i 3 m) (fun _ => ⟨by simp, by simp⟩), h.hostGP_eq]

private theorem PeerHyperOnlyDiff.linkBlockLoad_eq {sender : H} {θ θ' : HyperPaths H R}
    (h : PeerHyperOnlyDiff sender θ θ') (i j : H) (m : ℤ) (t : Time) (k : Fin 2) :
    PathSample.linkBlockLoad θ' i j m t k = PathSample.linkBlockLoad θ i j m t k := by
  unfold PathSample.linkBlockLoad
  dsimp only; congr 1; congr 1; funext l; split_ifs
  · rw [h.xiPairNet_eq i j,
      h.non_peer (.linkRegimeParam i j 0 m) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.linkRegimeParam i j 1 m) (fun _ => ⟨by simp, by simp⟩), h.linkGP_eq]
  · rw [h.xiPairNet_eq i j,
      h.non_peer (.linkRegimeParam i j 2 m) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.linkRegimeParam i j 3 m) (fun _ => ⟨by simp, by simp⟩), h.linkGP_eq]

private theorem PeerHyperOnlyDiff.hostPaused_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ') (i : H) :
    PathSample.hostPaused θ' ω i = PathSample.hostPaused θ ω i := by
  have hm1 : PathSample.hostPauseMean₁ θ' i = PathSample.hostPauseMean₁ θ i := funext fun m => by
    unfold PathSample.hostPauseMean₁ PathSample.xiOs
    rw [h.non_peer (.xiHostOs i) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.hostRegimeParam i 4 m) (fun _ => ⟨by simp, by simp⟩)]
  have hm2 : PathSample.hostPauseMean₂ θ' i = PathSample.hostPauseMean₂ θ i := funext fun m => by
    unfold PathSample.hostPauseMean₂ PathSample.xiOs
    rw [h.non_peer (.xiHostOs i) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.hostRegimeParam i 5 m) (fun _ => ⟨by simp, by simp⟩)]
  have hw : PathSample.hostPauseWeight θ' i = PathSample.hostPauseWeight θ i := funext fun m => by
    unfold PathSample.hostPauseWeight
    rw [h.non_peer (.hostRegimeParam i 6 m) (fun _ => ⟨by simp, by simp⟩)]
  have hsw : PathSample.hostSwRate θ' i = PathSample.hostSwRate θ i := by
    unfold PathSample.hostSwRate; rw [h.non_peer (.swHostRateG i) (fun _ => ⟨by simp, by simp⟩)]
  have hbl : PathSample.hostBlockLoad θ' i = PathSample.hostBlockLoad θ i :=
    funext fun m => funext fun t => funext fun k => h.hostBlockLoad_eq i m t k
  unfold PathSample.hostPaused
  rw [h.non_peer (.swHostCells i) (fun _ => ⟨by simp, by simp⟩), hsw, hm1, hm2, hw, hbl]

private theorem PeerHyperOnlyDiff.mediumStorm_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ') (i : H) :
    PathSample.mediumStorm θ' ω i = PathSample.mediumStorm θ ω i := by
  have hm1 : PathSample.hostStormMean₁ θ' i = PathSample.hostStormMean₁ θ i := funext fun m => by
    unfold PathSample.hostStormMean₁
    rw [h.xiNet_eq i, h.non_peer (.hostRegimeParam i 7 m) (fun _ => ⟨by simp, by simp⟩)]
  have hm2 : PathSample.hostStormMean₂ θ' i = PathSample.hostStormMean₂ θ i := funext fun m => by
    unfold PathSample.hostStormMean₂
    rw [h.xiNet_eq i, h.non_peer (.hostRegimeParam i 8 m) (fun _ => ⟨by simp, by simp⟩)]
  have hw : PathSample.hostStormWeight θ' i = PathSample.hostStormWeight θ i := funext fun m => by
    unfold PathSample.hostStormWeight
    rw [h.xiNet_eq i, h.non_peer (.hostRegimeParam i 9 m) (fun _ => ⟨by simp, by simp⟩)]
  have hsw : PathSample.hostSwRate θ' i = PathSample.hostSwRate θ i := by
    unfold PathSample.hostSwRate; rw [h.non_peer (.swHostRateG i) (fun _ => ⟨by simp, by simp⟩)]
  have hbl : PathSample.hostBlockLoad θ' i = PathSample.hostBlockLoad θ i :=
    funext fun m => funext fun t => funext fun k => h.hostBlockLoad_eq i m t k
  unfold PathSample.mediumStorm
  rw [h.non_peer (.swHostCells i) (fun _ => ⟨by simp, by simp⟩), hsw, hm1, hm2, hw, hbl]

private theorem PeerHyperOnlyDiff.linkPaused_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ') (i j : H) :
    PathSample.linkPaused θ' ω i j = PathSample.linkPaused θ ω i j := by
  have hm1 : PathSample.linkPauseMean₁ θ' i j = PathSample.linkPauseMean₁ θ i j :=
    funext fun m => by
      unfold PathSample.linkPauseMean₁
      rw [h.xiPairNet_eq i j, h.non_peer (.linkRegimeParam i j 4 m) (fun _ => ⟨by simp, by simp⟩)]
  have hm2 : PathSample.linkPauseMean₂ θ' i j = PathSample.linkPauseMean₂ θ i j :=
    funext fun m => by
      unfold PathSample.linkPauseMean₂
      rw [h.xiPairNet_eq i j, h.non_peer (.linkRegimeParam i j 5 m) (fun _ => ⟨by simp, by simp⟩)]
  have hw : PathSample.linkPauseWeight θ' i j = PathSample.linkPauseWeight θ i j :=
    funext fun m => by
      unfold PathSample.linkPauseWeight
      rw [h.non_peer (.linkRegimeParam i j 6 m) (fun _ => ⟨by simp, by simp⟩)]
  have hsw : PathSample.linkSwRate θ' i j = PathSample.linkSwRate θ i j := by
    unfold PathSample.linkSwRate; rw [h.non_peer (.swLinkRateG i j) (fun _ => ⟨by simp, by simp⟩)]
  have hbl : PathSample.linkBlockLoad θ' i j = PathSample.linkBlockLoad θ i j :=
    funext fun m => funext fun t => funext fun k => h.linkBlockLoad_eq i j m t k
  unfold PathSample.linkPaused
  rw [h.non_peer (.swLinkCells i j) (fun _ => ⟨by simp, by simp⟩), hsw, hm1, hm2, hw, hbl]

private theorem PeerHyperOnlyDiff.outage_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ') (i j : H) :
    PathSample.outage θ' ω i j = PathSample.outage θ ω i j := by
  have hm1 : PathSample.outageMean₁ θ' i j = PathSample.outageMean₁ θ i j :=
    funext fun m => by
      unfold PathSample.outageMean₁
      rw [h.xiPairNet_eq i j, h.non_peer (.linkRegimeParam i j 7 m) (fun _ => ⟨by simp, by simp⟩)]
  have hm2 : PathSample.outageMean₂ θ' i j = PathSample.outageMean₂ θ i j :=
    funext fun m => by
      unfold PathSample.outageMean₂
      rw [h.xiPairNet_eq i j, h.non_peer (.linkRegimeParam i j 8 m) (fun _ => ⟨by simp, by simp⟩)]
  have hw : PathSample.outageWeight θ' i j = PathSample.outageWeight θ i j :=
    funext fun m => by
      unfold PathSample.outageWeight
      rw [h.xiPairNet_eq i j, h.non_peer (.linkRegimeParam i j 9 m) (fun _ => ⟨by simp, by simp⟩)]
  have hsw : PathSample.linkSwRate θ' i j = PathSample.linkSwRate θ i j := by
    unfold PathSample.linkSwRate; rw [h.non_peer (.swLinkRateG i j) (fun _ => ⟨by simp, by simp⟩)]
  have hbl : PathSample.linkBlockLoad θ' i j = PathSample.linkBlockLoad θ i j :=
    funext fun m => funext fun t => funext fun k => h.linkBlockLoad_eq i j m t k
  unfold PathSample.outage
  rw [h.non_peer (.swLinkCells i j) (fun _ => ⟨by simp, by simp⟩), hsw, hm1, hm2, hw, hbl]

private theorem PeerHyperOnlyDiff.stormLoss_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ') (i j : H) :
    PathSample.stormLoss θ' ω i j = PathSample.stormLoss θ ω i j := by
  have hsw : PathSample.linkSwRate θ' i j = PathSample.linkSwRate θ i j := by
    unfold PathSample.linkSwRate; rw [h.non_peer (.swLinkRateG i j) (fun _ => ⟨by simp, by simp⟩)]
  have hlgp : ∀ t, PathSample.linkGP θ' i j 2 t = PathSample.linkGP θ i j 2 t :=
    fun t => h.linkGP_eq i j 2 t
  have hlp : ∀ idx m, θ' (.linkRegimeParam i j idx m) = θ (.linkRegimeParam i j idx m) :=
    fun idx m => h.non_peer _ (fun _ => ⟨by simp, by simp⟩)
  unfold PathSample.stormLoss
  simp only [h.non_peer (.swLinkCells i j) (fun _ => ⟨by simp, by simp⟩), hsw,
    h.xiPairNet_eq i j, hlgp, hlp]

private theorem PeerHyperOnlyDiff.channelStorm_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ') :
    PathSample.channelStorm θ' ω = PathSample.channelStorm θ ω := by
  have hch : PathSample.xiCh θ' = PathSample.xiCh θ := by
    unfold PathSample.xiCh; exact h.non_peer .xiChannel (fun _ => ⟨by simp, by simp⟩)
  have hsw : PathSample.chSwRate θ' = PathSample.chSwRate θ := by
    unfold PathSample.chSwRate; rw [h.non_peer .swChannelRateG (fun _ => ⟨by simp, by simp⟩)]
  have hgp : ∀ t, PathSample.chGP θ' t = PathSample.chGP θ t := h.chGP_eq
  have hcp : ∀ idx m, θ' (.chRegimeParam idx m) = θ (.chRegimeParam idx m) :=
    fun idx m => h.non_peer _ (fun _ => ⟨by simp, by simp⟩)
  unfold PathSample.channelStorm
  simp only [h.non_peer .swChannelCells (fun _ => ⟨by simp, by simp⟩), hsw, hch, hgp, hcp]

private theorem PeerHyperOnlyDiff.macHolPaused_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ') (i j : H) :
    PathSample.macHolPaused θ' ω i j = PathSample.macHolPaused θ ω i j := by
  have hsw : PathSample.linkSwRate θ' i j = PathSample.linkSwRate θ i j := by
    unfold PathSample.linkSwRate; rw [h.non_peer (.swLinkRateG i j) (fun _ => ⟨by simp, by simp⟩)]
  have hload : PathSample.macHolLoad θ' i j = PathSample.macHolLoad θ i j :=
    funext fun m => by
      unfold PathSample.macHolLoad
      rw [h.xiPairNet_eq i j, h.non_peer (.linkMacHolParam i j 0 m) (fun _ => ⟨by simp, by simp⟩)]
  have hmean : PathSample.macHolMean θ' i j = PathSample.macHolMean θ i j :=
    funext fun m => by
      unfold PathSample.macHolMean
      rw [h.non_peer (.linkMacHolParam i j 1 m) (fun _ => ⟨by simp, by simp⟩)]
  unfold PathSample.macHolPaused
  rw [h.non_peer (.swLinkCells i j) (fun _ => ⟨by simp, by simp⟩), hsw, hload, hmean]

private theorem PeerHyperOnlyDiff.beaconWait_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ') (i j : H) (t : Time) :
    PathSample.beaconWait θ' ω i j t = PathSample.beaconWait θ ω i j t := by
  unfold PathSample.beaconWait PathSample.beaconPeriod PathSample.beaconAmp
  dsimp only
  rw [h.non_peer (.linkBeaconPerG i j) (fun _ => ⟨by simp, by simp⟩), h.linkRegime_eq i j t,
    h.xiPairNet_eq i j, h.non_peer (.linkBeaconAmpParam i j _) (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.devBiasEp_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (dep : Deployment H R) (h : PeerHyperOnlyDiff sender θ θ')
    (x : Option (Fin R)) :
    PathSample.devBiasEp θ' ω dep x = PathSample.devBiasEp θ ω dep x := by
  set host := PathSample.devHost dep x
  have hsw : PathSample.hostSwRate θ' host = PathSample.hostSwRate θ host := by
    unfold PathSample.hostSwRate; rw [h.non_peer (.swHostRateG host) (fun _ => ⟨by simp, by simp⟩)]
  have hload : PathSample.devBiasLoad θ' dep x = PathSample.devBiasLoad θ dep x :=
    funext fun m => by
      unfold PathSample.devBiasLoad PathSample.xiOs; dsimp only
      rw [h.non_peer (.xiHostOs _) (fun _ => ⟨by simp, by simp⟩),
        h.non_peer (.devBiasParam x 0 m) (fun _ => ⟨by simp, by simp⟩)]
  have hmean : PathSample.devBiasMean θ' x = PathSample.devBiasMean θ x :=
    funext fun m => by
      unfold PathSample.devBiasMean
      rw [h.non_peer (.devBiasParam x 1 m) (fun _ => ⟨by simp, by simp⟩)]
  unfold PathSample.devBiasEp; dsimp only
  rw [h.non_peer (.swHostCells host) (fun _ => ⟨by simp, by simp⟩), hsw, hload, hmean]

private theorem PeerHyperOnlyDiff.devBiasStep_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (dep : Deployment H R) (h : PeerHyperOnlyDiff sender θ θ')
    (x : Option (Fin R)) (t : Time) :
    PathSample.devBiasStep θ' ω dep x t = PathSample.devBiasStep θ ω dep x t := by
  unfold PathSample.devBiasStep
  dsimp only
  rw [h.hostRegime_eq, h.non_peer (.devBiasParam x 2 _) (fun _ => ⟨by simp, by simp⟩),
    h.non_peer (.devBiasParam x 3 _) (fun _ => ⟨by simp, by simp⟩), h.devBiasEp_eq dep x]

private theorem PeerHyperOnlyDiff.clock_dev_target_eq {sender : H} {θ θ' : HyperPaths H R}
    {ω : DynPaths H R} (dep : Deployment H R) (h : PeerHyperOnlyDiff sender θ θ') :
    (∀ i t, PathSample.hostReading θ' ω i t = PathSample.hostReading θ ω i t)
      ∧ (∀ n, PathSample.captureAt θ' ω dep n = PathSample.captureAt θ ω dep n)
      ∧ (∀ r k, PathSample.outAt θ' ω dep r k = PathSample.outAt θ ω dep r k)
      ∧ (∀ r b, PathSample.requestAt θ' ω dep r b = PathSample.requestAt θ ω dep r b)
      ∧ (∀ x b t, PathSample.devCbJitter θ' ω dep x b t = PathSample.devCbJitter θ ω dep x b t)
      ∧ (∀ x b t q, PathSample.devTotalReportErr θ' ω dep x b t q
          = PathSample.devTotalReportErr θ ω dep x b t q)
      ∧ (∀ t, PathSample.targetLatencyAt θ' t = PathSample.targetLatencyAt θ t) := by
  have hraw : ∀ i t, PathSample.rawHostLogRateAt θ' ω i t = PathSample.rawHostLogRateAt θ ω i t :=
    fun i t => by
      unfold PathSample.rawHostLogRateAt PathSample.hostSkewScale PathSample.hostWanderAmp
        PathSample.hostWanderTime
      rw [h.non_peer (.hostSkewScaleG i) (fun _ => ⟨by simp, by simp⟩)]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [h.non_peer (.hostWanderAmpG i k) (fun _ => ⟨by simp, by simp⟩),
        h.non_peer (.hostWanderTimeG i k) (fun _ => ⟨by simp, by simp⟩)]
  have hdev : ∀ x t, PathSample.devLogRateAt θ' ω dep x t = PathSample.devLogRateAt θ ω dep x t :=
    fun x t => by
      unfold PathSample.devLogRateAt PathSample.ownDevLogRateAt PathSample.devSkewScale
        PathSample.devWanderAmp PathSample.devWanderTime
      dsimp only
      rw [h.non_peer (.devHostCouplingG x) (fun _ => ⟨by simp, by simp⟩), hraw,
        h.non_peer (.devSkewScaleG x) (fun _ => ⟨by simp, by simp⟩)]
      congr 1; congr 1; congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [h.non_peer (.devWanderAmpG x k) (fun _ => ⟨by simp, by simp⟩),
        h.non_peer (.devWanderTimeG x k) (fun _ => ⟨by simp, by simp⟩)]
  refine ⟨fun i t => ?_, fun n => ?_, fun r k => ?_, fun r b => ?_, fun x b t => ?_,
    fun x b t q => ?_, fun t => ?_⟩
  · unfold PathSample.hostReading PathSample.hostOffsetScale PathSample.hostLogRateAt
    rw [h.non_peer (.hostOffsetScaleG i) (fun _ => ⟨by simp, by simp⟩)]
    congr 1; congr 1; funext u; rw [hraw]
  · unfold PathSample.captureAt PathSample.devTimeOf
    have hfn : PathSample.devLogRateAt θ' ω dep none = PathSample.devLogRateAt θ ω dep none :=
      funext (hdev none)
    rw [hfn]
  · unfold PathSample.outAt PathSample.devTimeOf
    have hfn : PathSample.devLogRateAt θ' ω dep (some (dep.device r))
        = PathSample.devLogRateAt θ ω dep (some (dep.device r)) := funext (hdev _)
    rw [hfn]
  · unfold PathSample.requestAt PathSample.devTimeOf
    have hfn : PathSample.devLogRateAt θ' ω dep (some (dep.device r))
        = PathSample.devLogRateAt θ ω dep (some (dep.device r)) := funext (hdev _)
    rw [hfn]
  · unfold PathSample.devCbJitter PathSample.xiOs
    dsimp only
    rw [h.hostRegime_eq, h.non_peer (.xiHostOs _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devRegimeParam x 0 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devRegimeParam x 1 _) (fun _ => ⟨by simp, by simp⟩), h.devGP_eq]
  · unfold PathSample.devTotalReportErr PathSample.xiOs
    dsimp only
    rw [h.hostRegime_eq, h.non_peer (.xiHostOs _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devRegimeParam x 2 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devRegimeParam x 3 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devRegimeParam x 4 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devRegimeParam x 5 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devRegimeParam x 6 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devRegimeParam x 7 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devReportTimeG x) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.devQuantStepG x) (fun _ => ⟨by simp, by simp⟩),
      h.devGP_eq, h.devGP_eq, h.hostPaused_eq, h.devBiasStep_eq dep x]
  · unfold PathSample.targetLatencyAt PathSample.targetRegime PathSample.targetSwRate
    dsimp only
    rw [h.non_peer .swTargetCells (fun _ => ⟨by simp, by simp⟩),
      h.non_peer .swTargetRateG (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.targetRegimeParam 0 _) (fun _ => ⟨by simp, by simp⟩)]

private theorem PeerHyperOnlyDiff.link_delay_drop_eq [DecidableEq H] {sender : H}
    {θ θ' : HyperPaths H R} {ω : DynPaths H R} (h : PeerHyperOnlyDiff sender θ θ')
    (i j : H) (q : ℕ) :
    (∀ t, PathSample.txJitter θ' ω i t = PathSample.txJitter θ ω i t)
      ∧ (∀ t, PathSample.rxJitter θ' ω j t = PathSample.rxJitter θ ω j t)
      ∧ (∀ t, PathSample.ownJitter θ' ω i j t = PathSample.ownJitter θ ω i j t)
      ∧ (∀ t, PathSample.pktJitter θ' ω i j t q = PathSample.pktJitter θ ω i j t q)
      ∧ (∀ r1 c1, PathSample.dynBaseDelay θ' ω i j r1 c1 = PathSample.dynBaseDelay θ ω i j r1 c1)
      ∧ (∀ r1 c1 sb chb, PathSample.macFailProb θ' i j r1 c1 sb chb
          = PathSample.macFailProb θ i j r1 c1 sb chb)
      ∧ (∀ r1 c1 sb chb, PathSample.macRetryDelay θ' ω i j r1 c1 sb chb q
          = PathSample.macRetryDelay θ ω i j r1 c1 sb chb q)
      ∧ (∀ t, PathSample.dropProbAt θ' i j t = PathSample.dropProbAt θ i j t)
      ∧ (∀ t, PathSample.stormCouplingAt θ' i t = PathSample.stormCouplingAt θ i t)
      ∧ (∀ t, PathSample.stormJitterFactorAt θ' i t = PathSample.stormJitterFactorAt θ i t)
      ∧ (∀ r1 c1, PathSample.channelCouplingAt θ' i j r1 c1
          = PathSample.channelCouplingAt θ i j r1 c1)
      ∧ (∀ r1 c1, PathSample.channelJitterFactorAt θ' i j r1 c1
          = PathSample.channelJitterFactorAt θ i j r1 c1) := by
  have htxR : PathSample.txJitRate θ' i = PathSample.txJitRate θ i := funext fun m => by
    unfold PathSample.txJitRate
    rw [h.xiNet_eq i, h.non_peer (.hostRegimeParam i 10 m) (fun _ => ⟨by simp, by simp⟩)]
  have hrxR : PathSample.rxJitRate θ' j = PathSample.rxJitRate θ j := funext fun m => by
    unfold PathSample.rxJitRate
    rw [h.xiNet_eq j, h.non_peer (.hostRegimeParam j 13 m) (fun _ => ⟨by simp, by simp⟩)]
  have hownR : PathSample.ownJitRate θ' i j = PathSample.ownJitRate θ i j := funext fun m => by
    unfold PathSample.ownJitRate
    rw [h.xiPairNet_eq i j, h.non_peer (.linkRegimeParam i j 19 m) (fun _ => ⟨by simp, by simp⟩)]
  have hrtR : PathSample.routeJumpRate θ' i j = PathSample.routeJumpRate θ i j :=
    funext fun m => by
      unfold PathSample.routeJumpRate
      rw [h.non_peer (.linkRegimeParam i j 17 m) (fun _ => ⟨by simp, by simp⟩)]
  have hswH : ∀ k, PathSample.hostSwRate θ' k = PathSample.hostSwRate θ k := fun k => by
    unfold PathSample.hostSwRate; rw [h.non_peer (.swHostRateG k) (fun _ => ⟨by simp, by simp⟩)]
  have hswL : PathSample.linkSwRate θ' i j = PathSample.linkSwRate θ i j := by
    unfold PathSample.linkSwRate; rw [h.non_peer (.swLinkRateG i j) (fun _ => ⟨by simp, by simp⟩)]
  have hmacF : ∀ r1 c1 sb chb,
      PathSample.macFailProb θ' i j r1 c1 sb chb = PathSample.macFailProb θ i j r1 c1 sb chb :=
    fun r1 c1 sb chb => by
      unfold PathSample.macFailProb; dsimp only
      rw [h.linkRegime_eq, h.xiPairNet_eq,
        h.non_peer (.linkRegimeParam i j 28 _) (fun _ => ⟨by simp, by simp⟩),
        h.linkGP_eq, h.chGP_eq]
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun r1 c1 => ?_, hmacF,
    fun r1 c1 sb chb => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun r1 c1 => ?_,
    fun r1 c1 => ?_⟩
  · unfold PathSample.txJitter; dsimp only
    rw [h.hostRegime_eq, h.xiNet_eq i,
      h.non_peer (.hostRegimeParam i 11 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.hostRegimeParam i 12 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.swHostCells i) (fun _ => ⟨by simp, by simp⟩), hswH i, htxR, h.hostGP_eq]
  · unfold PathSample.rxJitter; dsimp only
    rw [h.hostRegime_eq, h.xiNet_eq j,
      h.non_peer (.hostRegimeParam j 14 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.hostRegimeParam j 15 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.swHostCells j) (fun _ => ⟨by simp, by simp⟩), hswH j, hrxR, h.hostGP_eq]
  · unfold PathSample.ownJitter; dsimp only
    rw [h.linkRegime_eq, h.xiPairNet_eq i j,
      h.non_peer (.linkRegimeParam i j 20 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.linkRegimeParam i j 21 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.swLinkCells i j) (fun _ => ⟨by simp, by simp⟩), hswL, hownR, h.linkGP_eq]
  · unfold PathSample.pktJitter; dsimp only
    rw [h.linkRegime_eq, h.xiPairNet_eq i j,
      h.non_peer (.linkRegimeParam i j 22 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.linkRegimeParam i j 23 _) (fun _ => ⟨by simp, by simp⟩), h.linkGP_eq]
  · unfold PathSample.dynBaseDelay; dsimp only
    rw [h.linkRegime_eq, h.xiPairNet_eq i j, h.xiPair_eq i j,
      h.non_peer (.linkRegimeParam i j 15 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.linkRegimeParam i j 16 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.linkRegimeParam i j 18 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.swLinkCells i j) (fun _ => ⟨by simp, by simp⟩), hswL, hrtR,
      h.pairGP_eq, h.linkGP_eq]
  · unfold PathSample.macRetryDelay PathSample.macRetrySlot; dsimp only
    rw [hmacF, h.linkRegime_eq, h.xiPairNet_eq i j,
      h.non_peer (.linkRegimeParam i j 29 _) (fun _ => ⟨by simp, by simp⟩)]
  · unfold PathSample.dropProbAt; dsimp only
    rw [h.linkRegime_eq, h.xiPairNet_eq i j,
      h.non_peer (.linkRegimeParam i j 26 _) (fun _ => ⟨by simp, by simp⟩),
      h.non_peer (.linkRegimeParam i j 27 _) (fun _ => ⟨by simp, by simp⟩), h.linkGP_eq]
  · unfold PathSample.stormCouplingAt; dsimp only
    rw [h.hostRegime_eq, h.xiNet_eq i,
      h.non_peer (.hostRegimeParam i 16 _) (fun _ => ⟨by simp, by simp⟩), h.hostGP_eq]
  · unfold PathSample.stormJitterFactorAt; dsimp only
    rw [h.hostRegime_eq, h.xiNet_eq i,
      h.non_peer (.hostRegimeParam i 17 _) (fun _ => ⟨by simp, by simp⟩), h.hostGP_eq]
  · unfold PathSample.channelCouplingAt; dsimp only
    rw [h.linkRegime_eq, h.xiPairNet_eq i j,
      h.non_peer (.linkRegimeParam i j 24 _) (fun _ => ⟨by simp, by simp⟩), h.chGP_eq]
  · unfold PathSample.channelJitterFactorAt; dsimp only
    rw [h.linkRegime_eq, h.xiPairNet_eq i j,
      h.non_peer (.linkRegimeParam i j 25 _) (fun _ => ⟨by simp, by simp⟩), h.chGP_eq]

/-- Altering `pairBaseRttG z` and `pairSplitSpreadG z` on non-sender peer pairs (`dep.sender ∉ z.1`)
produces a `StarEq` world on `UnifiedWorld`. -/
theorem buildWorld_starEq_of_peerHyper_change [DecidableEq H] (dep : Deployment H R)
    {θ θ' : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (hreg' : PathsRegular θ' ω) (h : PeerHyperOnlyDiff dep.sender θ θ') :
    StarEq (PathSample.buildWorld θ ω hreg dep) (PathSample.buildWorld θ' ω hreg' dep) := by
  obtain ⟨hclk, hcap, hout, hreq, hcb, hrep, htgt⟩ := h.clock_dev_target_eq dep
  have hcapPre : ∀ b, PathSample.capturePrePause θ' ω dep b
      = PathSample.capturePrePause θ ω dep b := fun b => by
    unfold PathSample.capturePrePause; congr 1; funext j; dsimp only; rw [hcap, hcb]
  have hspkPre : ∀ r b, PathSample.speakerPrePause θ' ω dep r b
      = PathSample.speakerPrePause θ ω dep r b := fun r b => by
    unfold PathSample.speakerPrePause; congr 1; funext j; dsimp only; rw [hreq, hcb]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    change Clock.mk (PathSample.hostReading θ' ω i) _ _
      = Clock.mk (PathSample.hostReading θ ω i) _ _
    congr 1; funext t; exact hclk i t
  · change CaptureDevice.mk (PathSample.captureAt θ' ω dep) _ _ _ _ _ _ _ _ _
      = CaptureDevice.mk (PathSample.captureAt θ ω dep) _ _ _ _ _ _ _ _ _
    congr 1
    · funext n; exact hcap n
    · funext b; rw [h.hostPaused_eq, hcapPre]
    · funext b; dsimp only; rw [hcap, hcapPre, hclk, hrep]
    · funext b; rw [h.hostPaused_eq, hcapPre, hcap]
  · funext r
    change PlaybackDevice.mk (PathSample.outAt θ' ω dep r) _ _ _ _ _ _ _
      = PlaybackDevice.mk (PathSample.outAt θ ω dep r) _ _ _ _ _ _ _
    congr 1
    · funext k; exact hout r k
    · funext b; rw [h.hostPaused_eq, hspkPre]
    · funext b; dsimp only; rw [hout, hspkPre, hclk, hrep]
  · funext n
    change PathSample.targetLatencyAt θ' (PathSample.captureAt θ' ω dep n)
      = PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep n)
    rw [hcap, htgt]
  · intro i j s q hij
    obtain ⟨htxJ, hrxJ, hownJ, hpktJ, hdynB, hmacF, hmacD, hdrop, hstC, hstJ, hchC, hchJ⟩ :=
      h.link_delay_drop_eq i j q
    have hlv : PathSample.leaves θ' ω i s = PathSample.leaves θ ω i s := by
      unfold PathSample.leaves; rw [h.hostPaused_eq]
    have hrel : PathSample.released θ' ω i j s = PathSample.released θ ω i j s := by
      unfold PathSample.released; rw [hlv, h.linkPaused_eq]
    have hct : PathSample.channelTime θ' ω dep i s = PathSample.channelTime θ ω dep i s := by
      unfold PathSample.channelTime
      rw [hlv, h.baseSplit_eq (Or.inr rfl), h.baseRtt_eq (Or.inr rfl)]
    have htxNic : PathSample.txNicBase θ' ω i = PathSample.txNicBase θ ω i := by
      unfold PathSample.txNicBase PathSample.hostNicScale
      rw [h.xiNet_eq i, h.non_peer (.hostNicScaleG i) (fun _ => ⟨by simp, by simp⟩)]
    have hrxNic : PathSample.rxNicBase θ' ω j = PathSample.rxNicBase θ ω j := by
      unfold PathSample.rxNicBase PathSample.hostNicScale
      rw [h.xiNet_eq j, h.non_peer (.hostNicScaleG j) (fun _ => ⟨by simp, by simp⟩)]
    have hlost : PathSample.lost θ' ω dep i j s q ↔ PathSample.lost θ ω dep i j s q := by
      unfold PathSample.lost; dsimp only
      rw [hlv, hrel, hct, h.mediumStorm_eq, h.channelStorm_eq, h.outage_eq, h.stormLoss_eq,
        hmacF, hdrop]
    have harr : PathSample.arrivesAtRx θ' ω dep i j s q
        = PathSample.arrivesAtRx θ ω dep i j s q := by
      unfold PathSample.arrivesAtRx; dsimp only
      rw [hlv, hrel, hct, h.macHolPaused_eq i j, h.beaconWait_eq i j,
        h.mediumStorm_eq, h.channelStorm_eq, htxNic, hstC, hchC, htxJ,
        h.baseSplit_eq hij, h.baseRtt_eq hij, hdynB, hmacD, hstJ, hchJ, hownJ, hpktJ]
    have hreach : PathSample.reaches θ' ω dep i j s q = PathSample.reaches θ ω dep i j s q := by
      unfold PathSample.reaches; rw [harr, hrxNic, hrxJ]
    have hobs : PathSample.observed θ' ω dep i j s q = PathSample.observed θ ω dep i j s q := by
      unfold PathSample.observed; rw [hreach, h.hostPaused_eq]
    constructor
    · change PathSample.delivery θ' ω dep i j s q = PathSample.delivery θ ω dep i j s q
      unfold PathSample.delivery
      by_cases hl : PathSample.lost θ ω dep i j s q
      · simp [hlost.mpr hl, hl]
      · simp [hlost.not.mpr hl, hl, hobs]
    · exact hreach

/-- Static hyperparameter deformation sending non-sender peer RTTs to `exp(… + 7M/2) → ∞` and
non-sender peer split spreads to `(9/10) * sigmoid(… - 3M/10) → 0`. -/
def farPeersStatic [DecidableEq H] (dep : Deployment H R) (M : ℝ)
    (θ_s : StaticHyperSpace H R) : StaticHyperSpace H R := fun ⟨c, hc⟩ =>
  match c, hc with
  | .pairBaseRttG z, hc => if dep.sender ∈ z.1 then θ_s ⟨.pairBaseRttG z, hc⟩ else 10 * M
  | .pairSplitSpreadG z, hc => if dep.sender ∈ z.1 then θ_s ⟨.pairSplitSpreadG z, hc⟩ else -M
  | c, hc => θ_s ⟨c, hc⟩

theorem unifiedWorld_starEq_farPeersStatic [DecidableEq H] (dep : Deployment H R)
    (M : ℝ) (θ_s : StaticHyperSpace H R) (q : DynHyperSpace H R × DynSpace H R) :
    StarEq (unifiedWorld dep (assembleRaw θ_s q))
      (unifiedWorld dep (assembleRaw (farPeersStatic dep M θ_s) q)) := by
  refine buildWorld_starEq_of_peerHyper_change dep
    (extractRegular (assembleRaw θ_s q).1 (assembleRaw θ_s q).2)
    (extractRegular (assembleRaw (farPeersStatic dep M θ_s) q).1
      (assembleRaw (farPeersStatic dep M θ_s) q).2)
    fun c hc => ?_
  simp only [extractHyper, assembleRaw, mergePi]
  split_ifs with hdyn
  · rfl
  · cases c with
    | pairBaseRttG z =>
      have hmem : dep.sender ∈ z.1 := hc z (Or.inl rfl)
      simp [farPeersStatic, hmem]
    | pairSplitSpreadG z =>
      have hmem : dep.sender ∈ z.1 := hc z (Or.inr rfl)
      simp [farPeersStatic, hmem]
    | _ => rfl

private theorem starEq_withinStep_iff [DecidableEq H] {Msg : Type} {τ : CodedSolution H R Msg}
    {w w' : World H R} (h : StarEq w w') (hstar : τ.IsStar w.sender) (lookahead : ℕ+)
    (uMax : ℝ) :
    τ.WithinStep w' lookahead uMax ↔ τ.WithinStep w lookahead uMax := by
  simp only [CodedSolution.WithinStep, (h.coded_run_eq lookahead hstar).2]

private theorem starEq_accruedCost_eq [DecidableEq H] {Msg : Type} {τ : CodedSolution H R Msg}
    {w w' : World H R} (h : StarEq w w') (hstar : τ.IsStar w.sender) (lookahead : ℕ+)
    (c : Weights) (T : Time) :
    w'.accruedCost (τ.plays w' lookahead) c T = w.accruedCost (τ.plays w lookahead) c T := by
  rw [(h.coded_run_eq lookahead hstar).2]
  obtain ⟨-, -, -, hsrc, hspk, htgt, -⟩ := h
  cases w; cases w'
  dsimp only at hsrc hspk htgt
  subst hsrc hspk htgt
  rfl

end FarPeersStarEq

/-! ## Section 3: Exact far-peers limit (`M → +∞`) -/

section FarPeersLimit

private theorem tendsto_splitCutoffMean1D_zero :
    Tendsto splitCutoffMean1D (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  unfold splitCutoffMean1D
  exact tendsto_const_nhds

private theorem farPeers_staticToHyper_other [DecidableEq H] (dep : Deployment H R) (M : ℝ)
    (θ_s : StaticHyperSpace H R) (c : HyperCoord H R)
    (hc : ∀ z : HostPair H, c ≠ .pairBaseRttG z ∧ c ≠ .pairSplitSpreadG z) :
    staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s)) c
      = staticToHyper (extractStaticHyper θ_s) c := by
  simp only [staticToHyper, assembleHyper, extractStaticHyper, mergePi]
  split_ifs with hdyn
  · rfl
  · congr 1
    cases c with
    | pairBaseRttG z => exact False.elim ((hc z).1 rfl)
    | pairSplitSpreadG z => exact False.elim ((hc z).2 rfl)
    | _ => rfl

private theorem farPeers_staticToHyper_pairBaseRttG [DecidableEq H] (dep : Deployment H R) (M : ℝ)
    (θ_s : StaticHyperSpace H R) (z : HostPair H) :
    staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s)) (.pairBaseRttG z)
      = if dep.sender ∈ z.1 then staticToHyper (extractStaticHyper θ_s) (.pairBaseRttG z)
        else 10 * M := by
  simp only [staticToHyper, assembleHyper, extractStaticHyper, mergePi, isDynHyper,
    farPeersStatic, extractHyperCoord, id_eq]
  split_ifs <;> rfl

private theorem farPeers_staticToHyper_pairSplitSpreadG [DecidableEq H] (dep : Deployment H R)
    (M : ℝ) (θ_s : StaticHyperSpace H R) (z : HostPair H) :
    staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s)) (.pairSplitSpreadG z)
      = if dep.sender ∈ z.1 then staticToHyper (extractStaticHyper θ_s) (.pairSplitSpreadG z)
        else -M := by
  simp only [staticToHyper, assembleHyper, extractStaticHyper, mergePi, isDynHyper,
    farPeersStatic, extractHyperCoord, id_eq]
  split_ifs <;> rfl

private theorem farPeers_peerHyperOnlyDiff [DecidableEq H] (dep : Deployment H R) (M : ℝ)
    (θ_s : StaticHyperSpace H R) :
    PeerHyperOnlyDiff dep.sender (staticToHyper (extractStaticHyper θ_s))
      (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) := fun c hc => by
  cases c with
  | pairBaseRttG z =>
    rw [farPeers_staticToHyper_pairBaseRttG, ite_eq_left (hc z (Or.inl rfl))]
  | pairSplitSpreadG z =>
    rw [farPeers_staticToHyper_pairSplitSpreadG, ite_eq_left (hc z (Or.inr rfl))]
  | _ => exact farPeers_staticToHyper_other dep M θ_s _ (fun _ => ⟨by simp, by simp⟩)

private theorem farPeers_star_edge_eq [DecidableEq H] (dep : Deployment H R) (M : ℝ)
    (θ_s : StaticHyperSpace H R) {z : HostPair H} (hz : dep.sender ∈ z.1) :
    edgeSpread (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z
        = edgeSpread (staticToHyper (extractStaticHyper θ_s)) z
      ∧ edgeRtt (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z
        = edgeRtt (staticToHyper (extractStaticHyper θ_s)) z := by
  have hdiff := farPeers_peerHyperOnlyDiff dep M θ_s
  have hmem : dep.sender = (refOrientation H z).1.1 ∨ dep.sender = (refOrientation H z).1.2 := by
    have h2 := (refOrientation H z).2
    rw [← h2] at hz
    exact Sym2.mem_iff.mp hz
  have hij : (refOrientation H z).1.1 = dep.sender ∨ (refOrientation H z).1.2 = dep.sender :=
    hmem.imp Eq.symm Eq.symm
  exact ⟨hdiff.splitSpread_eq hij, hdiff.baseRtt_eq hij⟩

private theorem farPeers_nonStar_pair_formulas [DecidableEq H] (dep : Deployment H R)
    (θ_s : StaticHyperSpace H R) {z : HostPair H} (hz : dep.sender ∉ z.1) :
    ∃ C₁ C₂ : ℝ, ∀ M : ℝ,
      edgeSpread (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z
          = (9 / 10) * sigmoid (C₁ - (3 / 10) * M)
        ∧ edgeRtt (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z
          = Real.exp (C₂ + (7 / 2) * M) := by
  set θ₀ := staticToHyper (extractStaticHyper θ_s)
  set i := (refOrientation H z).1.1
  set j := (refOrientation H z).1.2
  have hij : i ≠ j := by
    intro heq
    have hdiag : z.1.IsDiag := by
      rw [← (refOrientation H z).2]
      change (s(i, j) : Sym2 H).IsDiag
      rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl
    exact z.2 hdiag
  have hp : pairOf i j hij = z := Subtype.ext (refOrientation H z).2
  let drv₁ := PathSample.xiPairNet θ₀ i j + (2 / 5) * θ₀ (.xiPairRoute z)
  let drv₂ := PathSample.xiPairNet θ₀ i j + (7 / 20) * θ₀ (.xiPairRoute z)
  refine ⟨-6 / 5 + (7 / 5) * drv₁, Real.log (1 / 1000) + (7 / 5) * drv₂, fun M => ?_⟩
  have hdiff := farPeers_peerHyperOnlyDiff dep M θ_s
  have hxi : PathSample.xiPairNet
      (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) i j
      = PathSample.xiPairNet θ₀ i j := hdiff.xiPairNet_eq i j
  have hrt : staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s)) (.xiPairRoute z)
      = θ₀ (.xiPairRoute z) := hdiff.non_peer (.xiPairRoute z) (fun _ => ⟨by simp, by simp⟩)
  have hspG : staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s)) (.pairSplitSpreadG z)
      = -M := by rw [farPeers_staticToHyper_pairSplitSpreadG, ite_eq_right hz]
  have hbrG : staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s)) (.pairBaseRttG z)
      = 10 * M := by rw [farPeers_staticToHyper_pairBaseRttG, ite_eq_right hz]
  constructor
  · unfold edgeSpread PathSample.splitSpread
    rw [dite_eq_right hij]; dsimp only
    rw [hp, hxi, hrt, hspG]
    dsimp only [drv₁]; congr 2; ring
  · unfold edgeRtt PathSample.baseRtt PathSample.logNorm
    rw [dite_eq_right hij]; dsimp only
    rw [hp, hxi, hrt, hbrG]
    dsimp only [drv₂]; congr 1; ring

private theorem tendsto_neg_mul_atBot {a c : ℝ} (ha : 0 < a) :
    Tendsto (fun M : ℝ => c - a * M) atTop atBot := by
  have h1 : Tendsto (fun M : ℝ => a * M) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have h2 : Tendsto (fun M : ℝ => -(a * M)) atTop atBot := tendsto_neg_atTop_atBot.comp h1
  simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop c h2

private theorem tendsto_splitCutoffMean_farPeers [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ_s : StaticHyperSpace H R) :
    Tendsto (fun M : ℝ =>
        splitCutoffMean (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))))
      atTop (𝓝 (starSplitCutoffMean dep (staticToHyper (extractStaticHyper θ_s)))) := by
  simp only [show ∀ θ : HyperPaths H R, splitCutoffMean θ = 1 from fun _ => rfl,
    starSplitCutoffMean_eq_one]
  exact tendsto_const_nhds

private theorem tendsto_gaugeLaplacianInfo_farPeers [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ_s : StaticHyperSpace H R) (u : H → ℝ) :
    Tendsto (fun M : ℝ =>
        gaugeLaplacianInfo dep (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u)
      atTop (𝓝 (starLaplacianInfo dep (staticToHyper (extractStaticHyper θ_s)) u)) := by
  set θ₀ := staticToHyper (extractStaticHyper θ_s)
  have hrew : (fun M : ℝ =>
        gaugeLaplacianInfo dep (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u)
      = fun M => starLaplacianInfo dep θ₀ u
          + ∑ z ∈ Finset.univ.filter (fun z : HostPair H => dep.sender ∉ z.1),
              (36 / (edgeSpread
                (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z) ^ 2)
              * (edgeShift
                (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u z) ^ 2 := by
    funext M
    unfold gaugeLaplacianInfo starLaplacianInfo starPairs
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : HostPair H => dep.sender ∈ z.1)]
    have hstar : ∑ z ∈ Finset.univ.filter (fun z : HostPair H => dep.sender ∈ z.1),
          (36 / (edgeSpread
            (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z) ^ 2)
          * (edgeShift
            (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u z) ^ 2
        = ∑ z ∈ Finset.univ.filter (fun z : HostPair H => dep.sender ∈ z.1),
          (36 / (edgeSpread θ₀ z) ^ 2) * (edgeShift θ₀ u z) ^ 2 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hpair := farPeers_star_edge_eq dep M θ_s (Finset.mem_filter.mp hz).2
      unfold edgeShift
      rw [hpair.1, hpair.2]
    have hoff : ∀ h : H,
        PathSample.hostOffsetScale (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) h
        = PathSample.hostOffsetScale θ₀ h := fun h => by
      unfold PathSample.hostOffsetScale
      rw [farPeers_staticToHyper_other dep M θ_s (.hostOffsetScaleG h)
        (fun _ => ⟨by simp, by simp⟩)]
    simp_rw [hstar, hoff]
    ring
  rw [hrew]
  have hrest : Tendsto (fun M : ℝ =>
        ∑ z ∈ Finset.univ.filter (fun z : HostPair H => dep.sender ∉ z.1),
          (36 / (edgeSpread
            (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z) ^ 2)
          * (edgeShift
            (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u z) ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _z ∈ Finset.univ.filter (fun z : HostPair H => dep.sender ∉ z.1),
        (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun z hz => ?_
    obtain ⟨C₁, C₂, hform⟩ := farPeers_nonStar_pair_formulas dep θ_s (Finset.mem_filter.mp hz).2
    let du : ℝ := u (refOrientation H z).1.2 - u (refOrientation H z).1.1
    have hprod_inv : Tendsto (fun M : ℝ =>
        (edgeSpread (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z
          * edgeRtt (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z)⁻¹)
        atTop (𝓝 0) := by
      have heq : (fun M : ℝ =>
            (edgeSpread (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z
              * edgeRtt (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z)⁻¹)
          = fun M => (10 / 9) * (Real.exp (-C₂ - (7 / 2) * M)
              + Real.exp ((-C₁ - C₂) - (16 / 5) * M)) := by
        funext M
        rw [(hform M).1, (hform M).2]
        unfold sigmoid
        rw [mul_inv, mul_inv, inv_inv, ← Real.exp_neg]
        have h1 : Real.exp (-(C₁ - (3 / 10) * M)) * Real.exp (-(C₂ + (7 / 2) * M))
            = Real.exp ((-C₁ - C₂) - (16 / 5) * M) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-(C₂ + (7 / 2) * M)) = Real.exp (-C₂ - (7 / 2) * M) := by
          congr 1; ring
        calc ((9 / 10 : ℝ)⁻¹ * (1 + Real.exp (-(C₁ - 3 / 10 * M)))) * Real.exp (-(C₂ + 7 / 2 * M))
            = (10 / 9) * (Real.exp (-(C₂ + 7 / 2 * M))
                + Real.exp (-(C₁ - 3 / 10 * M)) * Real.exp (-(C₂ + 7 / 2 * M))) := by ring
          _ = (10 / 9) * (Real.exp (-C₂ - (7 / 2) * M)
                + Real.exp ((-C₁ - C₂) - (16 / 5) * M)) := by rw [h1, h2]
      rw [heq]
      have ht1 : Tendsto (fun M : ℝ => Real.exp (-C₂ - (7 / 2) * M)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_mul_atBot (by norm_num))
      have ht2 : Tendsto (fun M : ℝ => Real.exp ((-C₁ - C₂) - (16 / 5) * M)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_mul_atBot (by norm_num))
      simpa using (ht1.add ht2).const_mul (10 / 9 : ℝ)
    have hterm_eq : (fun M : ℝ =>
          (36 / (edgeSpread
            (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z) ^ 2)
          * (edgeShift
            (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u z) ^ 2)
        = fun M => (36 * du ^ 2)
            * ((edgeSpread (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z
              * edgeRtt (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z)⁻¹) ^ 2 :=
      funext fun M => by
        unfold edgeShift
        dsimp only [du]
        rw [div_pow, inv_pow, mul_pow]
        ring
    rw [hterm_eq]
    simpa using (hprod_inv.pow 2).const_mul (36 * du ^ 2)
  simpa using hrest.const_add (starLaplacianInfo dep θ₀ u)

private theorem tendsto_gaugeAsymLongRunFloor_farPeers [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ_s : StaticHyperSpace H R) (c : Weights) (uMax : ℝ) (u : H → ℝ)
    (hcm : (c.missed : ℝ) ≠ 0)
    (hI : starLaplacianInfo dep (staticToHyper (extractStaticHyper θ_s)) u ≠ 0) :
    Tendsto (fun M : ℝ =>
        gaugeAsymLongRunFloor dep
          (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) c uMax u)
      atTop (𝓝 (starGaugeAsymLongRunFloor dep
        (staticToHyper (extractStaticHyper θ_s)) c uMax u)) := by
  set θ₀ := staticToHyper (extractStaticHyper θ_s)
  have hIstar_pos : 0 < starLaplacianInfo dep θ₀ u :=
    lt_of_le_of_ne (starLaplacianInfo_nonneg dep θ₀ u) (Ne.symm hI)
  have hDstar_pos : 0 < starGaugeLongRunDenom dep θ₀ c u :=
    starGaugeLongRunDenom_pos dep θ₀ c u hIstar_pos
  have hcond_star : ¬ ((c.missed : ℝ) = 0 ∨ starLaplacianInfo dep θ₀ u = 0) :=
    not_or.mpr ⟨hcm, hI⟩
  have hcond_M : ∀ M : ℝ,
      ¬ ((c.missed : ℝ) = 0
        ∨ gaugeLaplacianInfo dep
          (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u = 0) := fun M => by
    have hI_M : 0 < gaugeLaplacianInfo dep
        (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u := by
      have hst_eq : starLaplacianInfo dep
          (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u
          = starLaplacianInfo dep θ₀ u := by
        unfold starLaplacianInfo starPairs
        have hs1 : ∑ z ∈ Finset.univ.filter (fun z : HostPair H => dep.sender ∈ z.1),
              (36 / (edgeSpread
                (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) z) ^ 2)
              * (edgeShift
                (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) u z) ^ 2
            = ∑ z ∈ Finset.univ.filter (fun z : HostPair H => dep.sender ∈ z.1),
              (36 / (edgeSpread θ₀ z) ^ 2) * (edgeShift θ₀ u z) ^ 2 :=
          Finset.sum_congr rfl fun z hz => by
            have hp := farPeers_star_edge_eq dep M θ_s (Finset.mem_filter.mp hz).2
            unfold edgeShift; rw [hp.1, hp.2]
        have hs2 : ∀ h : H, PathSample.hostOffsetScale
            (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) h
            = PathSample.hostOffsetScale θ₀ h := fun h => by
          unfold PathSample.hostOffsetScale
          rw [farPeers_staticToHyper_other dep M θ_s (.hostOffsetScaleG h)
            (fun _ => ⟨by simp, by simp⟩)]
        simp_rw [hs1, hs2]
      exact hIstar_pos.trans_le (hst_eq ▸ starLaplacianInfo_le_gaugeLaplacianInfo dep _ u)
    exact not_or.mpr ⟨hcm, hI_M.ne'⟩
  have hrew : (fun M : ℝ => gaugeAsymLongRunFloor dep
        (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) c uMax u)
      = fun M => splitCutoffMean (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s)))
          * shiftCost c (fun r => u (dep.host r)) * (1 - uMax)
          * Real.exp (-4 * maxClockLogRate)
          / (16 * gaugeLongRunDenom dep
              (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) c u) :=
    funext fun M => by unfold gaugeAsymLongRunFloor; rw [ite_eq_right (hcond_M M)]
  rw [hrew]
  unfold starGaugeAsymLongRunFloor
  rw [ite_eq_right hcond_star]
  have hnum : Tendsto (fun M : ℝ =>
        splitCutoffMean (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s)))
          * shiftCost c (fun r => u (dep.host r)) * (1 - uMax) * Real.exp (-4 * maxClockLogRate))
      atTop (𝓝 (starSplitCutoffMean dep θ₀ * shiftCost c (fun r => u (dep.host r))
        * (1 - uMax) * Real.exp (-4 * maxClockLogRate))) :=
    (((tendsto_splitCutoffMean_farPeers dep θ_s).mul_const _).mul_const _).mul_const _
  have hden : Tendsto (fun M : ℝ =>
        16 * gaugeLongRunDenom dep
          (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) c u)
      atTop (𝓝 (16 * starGaugeLongRunDenom dep θ₀ c u)) := by
    unfold gaugeLongRunDenom starGaugeLongRunDenom
    exact (((tendsto_gaugeLaplacianInfo_farPeers dep θ_s u).const_mul 8).max
      tendsto_const_nhds).const_mul 16
  exact hnum.div hden (by positivity)

end FarPeersLimit

/-! ## Section 4: Conditional and integrated Star-only Graph-Laplacian lower bounds -/

section StarLowerBounds

/-- **Conditional horizon `liminf` Star-only Graph-Laplacian Bayes asymmetry lower bound on
`UnifiedWorld`** for every `Star` coded solution `τ` (`τ.IsStar dep.sender`) at static
hyperparameter draw `θ_s : StaticHyperSpace H R`. -/
theorem cond_star_longRun_gaugeAsym_liminf [Fintype H] [DecidableEq H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (u : H → ℝ) (hu_s : u dep.sender = 0)
    (θ_s : StaticHyperSpace H R) (τ : CodedSolution H R Msg) (hstar : τ.IsStar dep.sender)
    (F : ℕ → PathSpace H R → ℝ≥0∞) (hFm : ∀ n, Measurable (F n))
    (hF_eq : ∀ (n : ℕ) (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
      (PathSample.buildWorld θ ω hreg dep).accruedCost
        (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F n (θ, ω))
    (hstep : ∀ᵐ q ∂condMeasure,
      τ.WithinStep (unifiedWorld dep (assembleRaw θ_s q)) lookahead uMax) :
    let M₀ := ENNReal.ofReal ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
    ENNReal.ofReal (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
      ≤ liminf (fun n : ℕ =>
          ∫⁻ q, min M₀ (F n (extractPaths (assembleRaw θ_s q))
              / ENNReal.ofReal ((n : ℝ) + 1)) ∂condMeasure) atTop := by
  dsimp only
  set θ₀ := staticToHyper (extractStaticHyper θ_s)
  set M₀ : ℝ≥0∞ := ENNReal.ofReal ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
  by_cases hzero : (c.missed : ℝ) = 0 ∨ starLaplacianInfo dep θ₀ u = 0
  · unfold starGaugeAsymLongRunFloor
    rw [ite_eq_left hzero, ENNReal.ofReal_zero]
    exact zero_le
  push Not at hzero
  have hle_M : ∀ M : ℝ,
      ENNReal.ofReal (gaugeAsymLongRunFloor dep
          (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) c uMax u)
        ≤ liminf (fun n : ℕ =>
            ∫⁻ q, min M₀ (F n (extractPaths (assembleRaw θ_s q))
                / ENNReal.ofReal ((n : ℝ) + 1)) ∂condMeasure) atTop := fun M => by
    have hstepM : ∀ᵐ q ∂condMeasure,
        τ.WithinStep (unifiedWorld dep (assembleRaw (farPeersStatic dep M θ_s) q)) lookahead uMax :=
      hstep.mono fun q hq =>
        (starEq_withinStep_iff (unifiedWorld_starEq_farPeersStatic dep M θ_s q)
          hstar lookahead uMax).mpr hq
    have hbase := cond_longRun_gaugeAsym_liminf dep hR lookahead c hu0 hu1 u hu_s
      (farPeersStatic dep M θ_s) τ F hFm hF_eq hstepM
    have hF_same : ∀ (n : ℕ) (q : DynHyperSpace H R × DynSpace H R),
        F n (extractPaths (assembleRaw (farPeersStatic dep M θ_s) q))
          = F n (extractPaths (assembleRaw θ_s q)) := fun n q => by
      have h1 := hF_eq n (extractHyper (assembleRaw (farPeersStatic dep M θ_s) q).1)
        (extractDyn (assembleRaw (farPeersStatic dep M θ_s) q).2) (extractRegular _ _)
      have h2 := hF_eq n (extractHyper (assembleRaw θ_s q).1)
        (extractDyn (assembleRaw θ_s q).2) (extractRegular _ _)
      unfold extractPaths
      rw [← h1, ← h2]
      exact starEq_accruedCost_eq (unifiedWorld_starEq_farPeersStatic dep M θ_s q)
        hstar lookahead c ((n : ℝ) + 1)
    simpa only [hF_same] using hbase
  have htend : Tendsto (fun M : ℝ => ENNReal.ofReal (gaugeAsymLongRunFloor dep
        (staticToHyper (extractStaticHyper (farPeersStatic dep M θ_s))) c uMax u))
      atTop (𝓝 (ENNReal.ofReal (starGaugeAsymLongRunFloor dep θ₀ c uMax u))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_gaugeAsymLongRunFloor_farPeers dep θ_s c uMax u hzero.1 hzero.2)
  exact le_of_tendsto htend (Eventually.of_forall hle_M)

/-- **Conditional long-run (`leastExpectedCost`) Star-only Graph-Laplacian asymmetry lower bound
on `UnifiedWorld`:** for every finite deployment `dep : Deployment H R` (`0 < R`), every static
hyperparameter draw `θ_s`, every host-shift direction `u` fixing `dep.sender`, and EVERY `Star`
coded solution `τ` (`τ.IsStar dep.sender`), `leastExpectedCost` under `condMeasure` is at least
`starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u`. -/
theorem cond_star_longRun_gaugeAsym_lower [Fintype H] [DecidableEq H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (u : H → ℝ) (hu_s : u dep.sender = 0)
    (θ_s : StaticHyperSpace H R) (τ : CodedSolution H R Msg) (hstar : τ.IsStar dep.sender)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ q ∂condMeasure,
      τ.WithinStep (unifiedWorld dep (assembleRaw θ_s q)) lookahead uMax) :
    ENNReal.ofReal
        (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
      ≤ τ.leastExpectedCost condMeasure
          (fun q => unifiedWorld dep (assembleRaw θ_s q)) lookahead c := by
  choose F hFm hF_eq using hacc
  set M₀ : ℝ≥0∞ := ENNReal.ofReal ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
  have hliminf := cond_star_longRun_gaugeAsym_liminf dep hR lookahead c hu0 hu1 u hu_s θ_s τ hstar
    F hFm hF_eq hstep
  have hle_sup : liminf (fun n : ℕ => ∫⁻ q, min M₀ (F n (extractPaths (assembleRaw θ_s q))
        / ENNReal.ofReal ((n : ℝ) + 1)) ∂condMeasure) atTop
      ≤ limsup (fun n : ℕ => ∫⁻ q, min M₀ (F n (extractPaths (assembleRaw θ_s q))
        / ENNReal.ofReal ((n : ℝ) + 1)) ∂condMeasure) atTop :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have hT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hleast := τ.limsup_lintegral_le_leastExpectedCost (P := condMeasure)
    (world := fun q => unifiedWorld dep (assembleRaw θ_s q)) (lookahead := lookahead) (c := c)
    hT (obs := fun n q => min M₀ (F n (extractPaths (assembleRaw θ_s q))
      / ENNReal.ofReal ((n : ℝ) + 1)))
    (M := M₀) ENNReal.ofReal_ne_top (fun _ _ => min_le_left _ _) (e := fun _ => 0)
    (Eventually.of_forall fun q n => by
      rw [add_zero]
      refine (min_le_right _ _).trans_eq ?_
      have h1 := hF_eq n (extractHyper (assembleRaw θ_s q).1) (extractDyn (assembleRaw θ_s q).2)
        (extractRegular _ _)
      change F n (extractHyper (assembleRaw θ_s q).1, extractDyn (assembleRaw θ_s q).2)
        / ENNReal.ofReal ((n : ℝ) + 1) = _
      rw [← h1]; rfl)
  rw [limsup_const, add_zero] at hleast
  exact hliminf.trans (hle_sup.trans hleast)

/-- **Integrated long-run (`leastExpectedCost`) Star-only Graph-Laplacian asymmetry lower bound on
`UnifiedWorld`:** for every finite deployment `dep : Deployment H R` (`0 < R`), every host-shift
direction `u` fixing `dep.sender`, and EVERY path-measurable `WithinStep uMax` `Star` coded
solution `τ` (`τ.IsStar dep.sender`), integrating `starGaugeAsymLongRunFloor` over
`staticHyperMeasure` lower-bounds `τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) ...`. -/
theorem unified_star_longRun_gaugeAsym_lower [Fintype H] [DecidableEq H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (u : H → ℝ) (hu_s : u dep.sender = 0)
    (τ : CodedSolution H R Msg) (hstar : τ.IsStar dep.sender)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead uMax) :
    ∫⁻ θ_s, ENNReal.ofReal
        (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  choose F hFm hF_eq using hacc
  set M₀ : ℝ≥0∞ := ENNReal.ofReal ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
  have hstep_ae : ∀ᵐ θ_s ∂staticHyperMeasure, ∀ᵐ q ∂condMeasure,
      τ.WithinStep (unifiedWorld dep (assembleRaw θ_s q)) lookahead uMax := by
    let S : Set (UnifiedSpace H R) :=
      {p : UnifiedSpace H R | ¬ τ.WithinStep (unifiedWorld dep p) lookahead uMax}
    let E : Set (UnifiedSpace H R) := toMeasurable unifiedMeasure S
    have hE_m : MeasurableSet E := measurableSet_toMeasurable unifiedMeasure S
    have hSE : S ⊆ E := subset_toMeasurable unifiedMeasure S
    have hE0 : unifiedMeasure E = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.mp hstep
    let A : Set (StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R)) :=
      (fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        assembleRaw a.1 a.2) ⁻¹' E
    have hA_m : MeasurableSet A := hE_m.preimage measurable_assembleRaw
    have hA0 : (staticHyperMeasure.prod condMeasure) A = 0 := by
      rw [← Measure.map_apply measurable_assembleRaw hE_m, map_assembleRaw_eq]
      exact hE0
    rw [Measure.prod_apply hA_m] at hA0
    have hae := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hA_m)).mp hA0
    refine hae.mono fun θ_s hθ => ?_
    rw [ae_iff]
    exact measure_mono_null (fun q hq => hSE hq) hθ
  let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    min M₀ (F n (extractPaths p) / ENNReal.ofReal ((n : ℝ) + 1))
  have hobs_m : ∀ n, Measurable (obs n) := fun n =>
    measurable_const.min (((hFm n).comp measurable_extractPaths).div_const _)
  have hobs_ass : ∀ n, Measurable
      fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        obs n (assembleRaw a.1 a.2) := fun n =>
    (hobs_m n).comp measurable_assembleRaw
  have hcond_ae : ∀ᵐ θ_s ∂staticHyperMeasure,
      ENNReal.ofReal
          (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ≤ liminf (fun n : ℕ => ∫⁻ q, obs n (assembleRaw θ_s q) ∂condMeasure) atTop :=
    hstep_ae.mono fun θ_s hst =>
      cond_star_longRun_gaugeAsym_liminf dep hR lookahead c hu0 hu1 u hu_s θ_s τ hstar
        F hFm hF_eq hst
  have hfatou : ∫⁻ θ_s, ENNReal.ofReal
        (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure
      ≤ liminf (fun n : ℕ => ∫⁻ p, obs n p ∂unifiedMeasure) atTop := by
    have h1 := (lintegral_mono_ae hcond_ae).trans
      (lintegral_liminf_le fun n => Measurable.lintegral_prod_right (hobs_ass n))
    have h2 : (fun n : ℕ =>
          ∫⁻ θ_s, (∫⁻ q, obs n (assembleRaw θ_s q) ∂condMeasure) ∂staticHyperMeasure)
        = fun n : ℕ => ∫⁻ p, obs n p ∂unifiedMeasure := funext fun n => by
      rw [← map_assembleRaw_eq, lintegral_map (hobs_m n) measurable_assembleRaw,
        MeasureTheory.lintegral_prod _ (hobs_ass n).aemeasurable]
    rwa [h2] at h1
  have hle_sup : liminf (fun n : ℕ => ∫⁻ p, obs n p ∂unifiedMeasure) atTop
      ≤ limsup (fun n : ℕ => ∫⁻ p, obs n p ∂unifiedMeasure) atTop :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have hT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hleast := τ.limsup_lintegral_le_leastExpectedCost (P := unifiedMeasure)
    (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
    hT (obs := obs) (M := M₀) ENNReal.ofReal_ne_top (fun _ _ => min_le_left _ _) (e := fun _ => 0)
    (Eventually.of_forall fun p n => by
      rw [add_zero]
      dsimp only [obs]
      refine (min_le_right _ _).trans_eq ?_
      have h1 := hF_eq n (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      change F n (extractHyper p.1, extractDyn p.2) / ENNReal.ofReal ((n : ℝ) + 1) = _
      rw [← h1]; rfl)
  rw [limsup_const, add_zero] at hleast
  exact hfatou.trans (hle_sup.trans hleast)

end StarLowerBounds

/-! ## Section 5: Integrated strict separation and canonical `unifiedStarGaugeFloor` -/

section StrictSeparation

/-- **Integrated strict separation between the Star-only floor and the universal peer-mesh floor:**
for any shift `u` with `0 < shiftCost c (u ∘ dep.host)` distinguishing two non-sender hosts
(`u h₁ ≠ u h₂`), the `staticHyperMeasure`-integrated Star-only Graph-Laplacian lower bound is
strictly larger than the universal peer-mesh Graph-Laplacian lower bound. -/
theorem unified_star_floor_strictly_gt_peer_floor [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (c : Weights) {uMax : ℝ} (hu1 : uMax < 1) (u : H → ℝ)
    (hcm : 0 < (c.missed : ℝ))
    (hpos : 0 < shiftCost c (fun r => u (dep.host r)))
    (hpeer : ∃ h₁ h₂ : H, h₁ ≠ dep.sender ∧ h₂ ≠ dep.sender ∧ h₁ ≠ h₂ ∧ u h₁ ≠ u h₂) :
    ∫⁻ θ_s, ENNReal.ofReal
        (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure
      < ∫⁻ θ_s, ENNReal.ofReal
        (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure := by
  let emb : StaticHyperSpace H R → HyperPaths H R := fun θ_s =>
    staticToHyper (extractStaticHyper θ_s)
  have hemb_m : Measurable emb :=
    (measurable_assembleHyper.comp (measurable_id.prodMk measurable_const)).comp
      measurable_extractStaticHyper
  let f : StaticHyperSpace H R → ℝ := fun θ_s => gaugeAsymLongRunFloor dep (emb θ_s) c uMax u
  let g : StaticHyperSpace H R → ℝ := fun θ_s => starGaugeAsymLongRunFloor dep (emb θ_s) c uMax u
  have hf_m : Measurable f := (measurable_gaugeAsymLongRunFloor dep c uMax u).comp hemb_m
  have hg_m : Measurable g := (measurable_starGaugeAsymLongRunFloor dep c uMax u).comp hemb_m
  have hdiff_nn : ∀ θ_s : StaticHyperSpace H R, 0 ≤ g θ_s - f θ_s := fun θ_s =>
    sub_nonneg.mpr (gaugeAsymLongRunFloor_le_starGaugeAsymLongRunFloor dep (emb θ_s) c hu1.le u)
  have hsplit : ∀ θ_s : StaticHyperSpace H R,
      ENNReal.ofReal (g θ_s) = ENNReal.ofReal (f θ_s) + ENNReal.ofReal (g θ_s - f θ_s) :=
    fun θ_s => by
    rw [← ENNReal.ofReal_add (gaugeAsymLongRunFloor_nonneg dep (emb θ_s) c hu1.le u)
      (hdiff_nn θ_s)]
    congr 1; ring
  have hsum : ∫⁻ θ_s, ENNReal.ofReal (g θ_s) ∂staticHyperMeasure
      = (∫⁻ θ_s, ENNReal.ofReal (f θ_s) ∂staticHyperMeasure)
        + ∫⁻ θ_s, ENNReal.ofReal (g θ_s - f θ_s) ∂staticHyperMeasure := by
    rw [← lintegral_add_left hf_m.ennreal_ofReal]
    exact lintegral_congr hsplit
  have hdiff_int_pos : 0 < ∫⁻ θ_s, ENNReal.ofReal (g θ_s - f θ_s) ∂staticHyperMeasure := by
    obtain ⟨h₁, h₂, h₁s, h₂s, h₁₂, hu₁₂⟩ := hpeer
    let z₀ : HostPair H := pairOf h₁ h₂ h₁₂
    set C_skip : ℝ := (3 / 2) * (∑ r : Fin R, speakerShiftCost c (fun r' => u (dep.host r')) r)
      / ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
    have hdu_pos : 0 < (u (refOrientation H z₀).1.2 - u (refOrientation H z₀).1.1) ^ 2 := by
      have hne : u (refOrientation H z₀).1.2 - u (refOrientation H z₀).1.1 ≠ 0 := by
        rcases refOrientation_pairOf h₁ h₂ h₁₂ with hp | hp
        · rw [hp]; exact sub_ne_zero.mpr (Ne.symm hu₁₂)
        · rw [hp]; exact sub_ne_zero.mpr hu₁₂
      exact sq_pos_of_ne_zero hne
    set B : ℝ := max 1 (|C_skip| / (288 * (u (refOrientation H z₀).1.2
      - u (refOrientation H z₀).1.1) ^ 2) + 1)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set M₀ : ℝ := -(10 / 7 : ℝ) * Real.log B - 1
    let S_box : Set (StaticHyperSpace H R) :=
      {θ_s | (θ_s ⟨.xiGlobalNet, rfl⟩ : ℝ) ∈ Set.Icc (-1 : ℝ) 0
        ∧ (θ_s ⟨.xiHostNet h₁, rfl⟩ : ℝ) ∈ Set.Icc (-1 : ℝ) 0
        ∧ (θ_s ⟨.xiHostNet h₂, rfl⟩ : ℝ) ∈ Set.Icc (-1 : ℝ) 0
        ∧ (θ_s ⟨.xiPairRoute z₀, rfl⟩ : ℝ) ∈ Set.Icc (-1 : ℝ) 0
        ∧ (θ_s ⟨.pairBaseRttG z₀, rfl⟩ : ℝ) ∈ Set.Icc (M₀ - 1) M₀}
    have hpos_gauss : ∀ a b : ℝ, a < b → 0 < gaussianReal 0 1 (Set.Icc a b) := fun a b hab => by
      set c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(max |a| |b|) ^ 2 / 2)
      have hc0 : 0 < c₀ := by positivity
      have hba : 0 < b - a := sub_pos.mpr hab
      have hlb : ENNReal.ofReal (c₀ * (b - a)) ≤ gaussianReal 0 1 (Set.Icc a b) := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ measurableSet_Icc]
        calc ENNReal.ofReal (c₀ * (b - a))
            = ENNReal.ofReal c₀ * ENNReal.ofReal (b - a) := ENNReal.ofReal_mul hc0.le
          _ = ∫⁻ _ in Set.Icc a b, ENNReal.ofReal c₀ ∂volume := by
                rw [setLIntegral_const, Real.volume_Icc]
          _ ≤ ∫⁻ x in Set.Icc a b, gaussianPDF 0 1 x ∂volume := by
                refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
                rw [gaussianPDF_def]
                refine ENNReal.ofReal_le_ofReal ?_
                unfold gaussianPDFReal; simp only [NNReal.coe_one, sub_zero, mul_one]
                have hx_le : |x| ≤ max |a| |b| := by
                  rcases le_total x 0 with hle | hge
                  · rw [abs_of_nonpos hle]
                    exact (show -x ≤ -a by linarith [hx.1]).trans
                      ((neg_le_abs a).trans (le_max_left _ _))
                  · rw [abs_of_nonneg hge]
                    exact hx.2.trans ((le_abs_self b).trans (le_max_right _ _))
                have hx2 : x ^ 2 ≤ (max |a| |b|) ^ 2 := by
                  rw [← sq_abs]
                  exact sq_le_sq' (by linarith [abs_nonneg x, le_max_left |a| |b|]) hx_le
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc0 hba)) hlb
    have hS_pos : 0 < staticHyperMeasure S_box := by
      classical
      let c1 : StaticHyperCoord H R := ⟨.xiGlobalNet, rfl⟩
      let c2 : StaticHyperCoord H R := ⟨.xiHostNet h₁, rfl⟩
      let c3 : StaticHyperCoord H R := ⟨.xiHostNet h₂, rfl⟩
      let c4 : StaticHyperCoord H R := ⟨.xiPairRoute z₀, rfl⟩
      let c5 : StaticHyperCoord H R := ⟨.pairBaseRttG z₀, rfl⟩
      let I : Finset (StaticHyperCoord H R) := {c1, c2, c3, c4, c5}
      let boxSet : (c : StaticHyperCoord H R) → Set c.1.Val := fun c =>
        if h : c = c5 then h ▸ Set.Icc (M₀ - 1) M₀
        else if h1 : c = c1 then h1 ▸ Set.Icc (-1 : ℝ) 0
        else if h2 : c = c2 then h2 ▸ Set.Icc (-1 : ℝ) 0
        else if h3 : c = c3 then h3 ▸ Set.Icc (-1 : ℝ) 0
        else if h4 : c = c4 then h4 ▸ Set.Icc (-1 : ℝ) 0
        else Set.univ
      have hsub : Set.pi (I : Set (StaticHyperCoord H R)) boxSet ⊆ S_box := by
        intro θ_s hθ
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hm := hθ c1 (by simp [I])
          have hne : c1 ≠ c5 := by intro h; exact absurd (congrArg Subtype.val h) (by simp [c1, c5])
          simpa [boxSet, hne] using hm
        · have hm := hθ c2 (by simp [I])
          have h15 : c2 ≠ c5 := by intro h; exact absurd (congrArg Subtype.val h) (by simp [c2, c5])
          have h11 : c2 ≠ c1 := by intro h; exact absurd (congrArg Subtype.val h) (by simp [c2, c1])
          simpa [boxSet, h15, h11] using hm
        · have hm := hθ c3 (by simp [I])
          have h5 : c3 ≠ c5 := by intro h; exact absurd (congrArg Subtype.val h) (by simp [c3, c5])
          have h1' : c3 ≠ c1 := by intro h; exact absurd (congrArg Subtype.val h) (by simp [c3, c1])
          have h2' : c3 ≠ c2 := by
            intro h; exact h₁₂ (HyperCoord.xiHostNet.inj (congrArg Subtype.val h)).symm
          simpa [boxSet, h5, h1', h2'] using hm
        · have hm := hθ c4 (by simp [I])
          have h5 : c4 ≠ c5 := by intro h; exact absurd (congrArg Subtype.val h) (by simp [c4, c5])
          have h1' : c4 ≠ c1 := by intro h; exact absurd (congrArg Subtype.val h) (by simp [c4, c1])
          have h2' : c4 ≠ c2 := by intro h; exact absurd (congrArg Subtype.val h) (by simp [c4, c2])
          have h3' : c4 ≠ c3 := by intro h; exact absurd (congrArg Subtype.val h) (by simp [c4, c3])
          simpa [boxSet, h5, h1', h2', h3'] using hm
        · have hm := hθ c5 (by simp [I])
          simpa [boxSet] using hm
      have hpi_pos : 0 < staticHyperMeasure (Set.pi (I : Set (StaticHyperCoord H R)) boxSet) := by
        unfold staticHyperMeasure
        rw [Measure.infinitePi_pi _ fun c _ => by
          dsimp only [boxSet]
          split_ifs with h5 h1 h2 h3 h4
          · subst h5; exact measurableSet_Icc
          · subst h1; exact measurableSet_Icc
          · subst h2; exact measurableSet_Icc
          · subst h3; exact measurableSet_Icc
          · subst h4; exact measurableSet_Icc
          · exact MeasurableSet.univ]
        refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun c _ => ne_of_gt ?_)
        dsimp only [boxSet]
        split_ifs with h5 h1 h2 h3 h4
        · subst h5; exact hpos_gauss (M₀ - 1) M₀ (by linarith)
        · subst h1; exact hpos_gauss (-1) 0 (by norm_num)
        · subst h2; exact hpos_gauss (-1) 0 (by norm_num)
        · subst h3; exact hpos_gauss (-1) 0 (by norm_num)
        · subst h4; exact hpos_gauss (-1) 0 (by norm_num)
        · simp [measure_univ]
      exact lt_of_lt_of_le hpi_pos (measure_mono hsub)
    have hpos_on_S : ∀ θ_s ∈ S_box, 0 < g θ_s - f θ_s := fun θ_s hθ => by
      obtain ⟨hg, hh1, hh2, hr, hb⟩ := hθ
      have hI_gt : C_skip < 8 * gaugeLaplacianInfo dep (emb θ_s) u := by
        have hI_ge_term : (36 / (edgeSpread (emb θ_s) z₀) ^ 2) * (edgeShift (emb θ_s) u z₀) ^ 2
            ≤ gaugeLaplacianInfo dep (emb θ_s) u := by
          unfold gaugeLaplacianInfo
          have h1 := Finset.single_le_sum
            (f := fun z : HostPair H =>
              (36 / (edgeSpread (emb θ_s) z) ^ 2) * (edgeShift (emb θ_s) u z) ^ 2)
            (fun z _ => by positivity) (Finset.mem_univ z₀)
          have h2 : 0 ≤ ∑ h : H, Real.exp (2 * maxClockLogRate)
              / (8 * (PathSample.hostOffsetScale (emb θ_s) h) ^ 2) * (u h) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h3 : 0 ≤ ∑ d : Fin R, (2 : ℝ) * (u (dep.host d)) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
        have hrtt_le : edgeRtt (emb θ_s) z₀ ≤ (1 / 1000) * Real.exp ((7 / 20 : ℝ) * M₀) := by
          unfold edgeRtt PathSample.baseRtt PathSample.logNorm
          set i := (refOrientation H z₀).1.1
          set j := (refOrientation H z₀).1.2
          have hmem_ij : (i = h₁ ∧ j = h₂) ∨ (i = h₂ ∧ j = h₁) := by
            rcases refOrientation_pairOf h₁ h₂ h₁₂ with hp | hp
            · exact Or.inl ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
            · exact Or.inr ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
          have hij : i ≠ j := by
            rcases hmem_ij with ⟨hi, hj⟩ | ⟨hi, hj⟩
            · rw [hi, hj]; exact h₁₂
            · rw [hi, hj]; exact h₁₂.symm
          rw [dite_eq_right hij]
          have hpair_eq : pairOf i j hij = z₀ := Subtype.ext (refOrientation H z₀).2
          have hxi_le : PathSample.xiPairNet (emb θ_s) i j ≤ 0 := by
            unfold PathSample.xiPairNet PathSample.xiNet
            have hg0 : emb θ_s .xiGlobalNet ≤ 0 := hg.2
            have hi0 : emb θ_s (.xiHostNet i) ≤ 0 := by
              rcases hmem_ij with ⟨hi, _⟩ | ⟨hi, _⟩ <;> rw [hi]
              · exact hh1.2
              · exact hh2.2
            have hj0 : emb θ_s (.xiHostNet j) ≤ 0 := by
              rcases hmem_ij with ⟨_, hj⟩ | ⟨_, hj⟩ <;> rw [hj]
              · exact hh2.2
              · exact hh1.2
            exact max_le (by linarith) (by linarith)
          have hr0 : emb θ_s (.xiPairRoute (pairOf i j hij)) ≤ 0 := by
            rw [hpair_eq]; exact hr.2
          have hb0 : emb θ_s (.pairBaseRttG (pairOf i j hij)) ≤ M₀ := by
            rw [hpair_eq]; exact hb.2
          dsimp only
          rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        have hsp_lt1 : edgeSpread (emb θ_s) z₀ < 1 := edgeSpread_lt_one (emb θ_s) z₀
        have hsp_pos : 0 < edgeSpread (emb θ_s) z₀ := edgeSpread_pos (emb θ_s) z₀
        have hterm_ge : 36 * (u (refOrientation H z₀).1.2 - u (refOrientation H z₀).1.1) ^ 2
              / ((1 / 1000) * Real.exp ((7 / 20 : ℝ) * M₀)) ^ 2
            ≤ (36 / (edgeSpread (emb θ_s) z₀) ^ 2) * (edgeShift (emb θ_s) u z₀) ^ 2 := by
          unfold edgeShift
          have hrtt_pos := edgeRtt_pos (emb θ_s) z₀
          have h1 : (edgeRtt (emb θ_s) z₀) ^ 2 ≤ ((1 / 1000) * Real.exp ((7 / 20 : ℝ) * M₀)) ^ 2 :=
            pow_le_pow_left₀ hrtt_pos.le hrtt_le 2
          have h2 : (edgeSpread (emb θ_s) z₀) ^ 2 ≤ 1 := by nlinarith
          have hden : (edgeSpread (emb θ_s) z₀) ^ 2 * (edgeRtt (emb θ_s) z₀) ^ 2
              ≤ 1 * ((1 / 1000) * Real.exp ((7 / 20 : ℝ) * M₀)) ^ 2 :=
            mul_le_mul h2 h1 (sq_nonneg _) zero_le_one
          rw [one_mul] at hden
          have hrew : (36 / (edgeSpread (emb θ_s) z₀) ^ 2)
                * ((u (refOrientation H z₀).1.2 - u (refOrientation H z₀).1.1)
                  / edgeRtt (emb θ_s) z₀) ^ 2
              = 36 * (u (refOrientation H z₀).1.2 - u (refOrientation H z₀).1.1) ^ 2
                / ((edgeSpread (emb θ_s) z₀) ^ 2 * (edgeRtt (emb θ_s) z₀) ^ 2) := by
            rw [div_pow]; ring
          rw [hrew]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have hexp_inv : B ≤ (((1 / 1000) * Real.exp ((7 / 20 : ℝ) * M₀)) ^ 2)⁻¹ := by
          have harg : 2 * ((7 / 20 : ℝ) * M₀) = -Real.log B - 7 / 10 := by
            dsimp only [M₀]; ring
          have hex : ((1 / 1000 : ℝ) * Real.exp ((7 / 20 : ℝ) * M₀)) ^ 2
              = (1 / 1000000 : ℝ) * (Real.exp (-Real.log B) * Real.exp (-(7 / 10 : ℝ))) := by
            rw [mul_pow, ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) = 2 by norm_num, harg,
              sub_eq_add_neg, Real.exp_add]
            norm_num
          rw [hex, Real.exp_neg, Real.exp_log hB_pos]
          have hle1 : (1 / 1000000 : ℝ) * (B⁻¹ * Real.exp (-(7 / 10 : ℝ))) ≤ B⁻¹ := by
            have he1 : Real.exp (-(7 / 10 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            have hbi : 0 < B⁻¹ := inv_pos.mpr hB_pos
            nlinarith
          have hinv := inv_anti₀ (by positivity) hle1
          simpa [inv_inv] using hinv
        have hB_ge : |C_skip| / (288 * (u (refOrientation H z₀).1.2
            - u (refOrientation H z₀).1.1) ^ 2) + 1 ≤ B := le_max_right _ _
        have hprod : |C_skip| < 288 * (u (refOrientation H z₀).1.2
            - u (refOrientation H z₀).1.1) ^ 2 * B := by
          have h288 : 0 < 288 * (u (refOrientation H z₀).1.2
              - u (refOrientation H z₀).1.1) ^ 2 := by positivity
          have hm := mul_le_mul_of_nonneg_left hB_ge h288.le
          rw [mul_add, mul_div_cancel₀ _ h288.ne', mul_one] at hm
          linarith
        have hprod2 : 288 * (u (refOrientation H z₀).1.2 - u (refOrientation H z₀).1.1) ^ 2 * B
            ≤ 8 * (36 * (u (refOrientation H z₀).1.2 - u (refOrientation H z₀).1.1) ^ 2
              / ((1 / 1000) * Real.exp ((7 / 20 : ℝ) * M₀)) ^ 2) := by
          rw [div_eq_mul_inv]
          have hm := mul_le_mul_of_nonneg_left hexp_inv
            (show 0 ≤ 288 * (u (refOrientation H z₀).1.2 - u (refOrientation H z₀).1.1) ^ 2 by
              positivity)
          linarith
        have hC_le_abs : C_skip ≤ |C_skip| := le_abs_self _
        linarith
      have hIstar_lt : starLaplacianInfo dep (emb θ_s) u < gaugeLaplacianInfo dep (emb θ_s) u :=
        starLaplacianInfo_lt_gaugeLaplacianInfo dep (emb θ_s) u ⟨h₁, h₂, h₁s, h₂s, h₁₂, hu₁₂⟩
      have hD_lt : starGaugeLongRunDenom dep (emb θ_s) c u
          < gaugeLongRunDenom dep (emb θ_s) c u := by
        unfold starGaugeLongRunDenom gaugeLongRunDenom
        exact max_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))
          (lt_of_lt_of_le hI_gt (le_max_left _ _))
      exact sub_pos.mpr (gaugeAsymLongRunFloor_lt_starGaugeAsymLongRunFloor_of_denom_lt
        dep (emb θ_s) c hu1 u hcm hpos hD_lt)
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    have hae := (lintegral_eq_zero_iff (hg_m.sub hf_m).ennreal_ofReal).mp h0
    have hsub : S_box ⊆ {θ_s : StaticHyperSpace H R | ENNReal.ofReal (g θ_s - f θ_s) ≠ 0} :=
      fun θ_s hθ => (ENNReal.ofReal_pos.mpr (hpos_on_S θ_s hθ)).ne'
    have hzero : staticHyperMeasure S_box = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    exact hS_pos.ne' hzero
  have hne_top : ∫⁻ θ_s, ENNReal.ofReal (f θ_s) ∂staticHyperMeasure ≠ ⊤ :=
    lintegral_gaugeAsymLongRunFloor_ne_top dep c uMax u
  change ∫⁻ θ_s, ENNReal.ofReal (f θ_s) ∂staticHyperMeasure
    < ∫⁻ θ_s, ENNReal.ofReal (g θ_s) ∂staticHyperMeasure
  rw [hsum]
  exact ENNReal.lt_add_right hne_top hdiff_int_pos.ne'

private theorem shiftCost_singleRemote_pos_of_tracking [DecidableEq H] (dep : Deployment H R)
    {c : Weights} (ht : 0 < (c.tracking : ℝ)) (r₀ : Fin R) :
    0 < shiftCost c (fun r => if dep.host r = dep.host r₀ then (1 : ℝ) else 0) := by
  unfold shiftCost
  have hsync_nn : 0 ≤ (c.sync : ℝ)
      * varFin (fun r => if dep.host r = dep.host r₀ then (1 : ℝ) else 0) := by
    refine mul_nonneg c.sync.coe_nonneg ?_
    unfold varFin
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Fin.pos r₀
  have hsum_ge : (1 : ℝ)
      ≤ ∑ r : Fin R, (if dep.host r = dep.host r₀ then (1 : ℝ) else 0) ^ 2 := by
    calc (1 : ℝ) = (if dep.host r₀ = dep.host r₀ then (1 : ℝ) else 0) ^ 2 := by simp
      _ ≤ ∑ r : Fin R, (if dep.host r = dep.host r₀ then (1 : ℝ) else 0) ^ 2 :=
            Finset.single_le_sum
              (f := fun r : Fin R => (if dep.host r = dep.host r₀ then (1 : ℝ) else 0) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ r₀)
  have htrk_pos : 0 < (c.tracking : ℝ)
      * ((∑ r : Fin R, (if dep.host r = dep.host r₀ then (1 : ℝ) else 0) ^ 2) / (R : ℝ)) :=
    mul_pos ht (div_pos (by linarith) hR_pos)
  linarith

private theorem shiftCost_singleRemote_pos_of_sync [DecidableEq H] (dep : Deployment H R)
    {c : Weights} (hs : 0 < (c.sync : ℝ)) {r₀ r₁ : Fin R} (hne : dep.host r₁ ≠ dep.host r₀) :
    0 < shiftCost c (fun r => if dep.host r = dep.host r₀ then (1 : ℝ) else 0) := by
  unfold shiftCost
  have htrk_nn : 0 ≤ (c.tracking : ℝ)
      * ((∑ r : Fin R, (if dep.host r = dep.host r₀ then (1 : ℝ) else 0) ^ 2) / (R : ℝ)) :=
    mul_nonneg c.tracking.coe_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Fin.pos r₀
  set x : Fin R → ℝ := fun r => if dep.host r = dep.host r₀ then (1 : ℝ) else 0
  have hx0 : x r₀ = 1 := by simp [x]
  have hx1 : x r₁ = 0 := by simp [x, hne]
  have hvar_pos : 0 < varFin x := by
    unfold varFin
    refine div_pos ?_ hR_pos
    have hne_r : r₀ ≠ r₁ := fun h => hne (by rw [h])
    have hpair : (x r₀ - meanFin x) ^ 2 + (x r₁ - meanFin x) ^ 2
        ≤ ∑ r : Fin R, (x r - meanFin x) ^ 2 := by
      calc (x r₀ - meanFin x) ^ 2 + (x r₁ - meanFin x) ^ 2
          = ∑ r ∈ ({r₀, r₁} : Finset (Fin R)), (x r - meanFin x) ^ 2 := by
              rw [Finset.sum_pair hne_r]
        _ ≤ ∑ r : Fin R, (x r - meanFin x) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hpos_pair : 0 < (x r₀ - meanFin x) ^ 2 + (x r₁ - meanFin x) ^ 2 := by
      rw [hx0, hx1]; nlinarith [sq_nonneg (2 * meanFin x - 1)]
    linarith
  linarith [mul_pos hs hvar_pos]

/-- **Integrated Star-only Graph-Laplacian asymmetry floor on `UnifiedWorld`:** supremum over all
remote speakers' canonical single-host gauge shifts (`h ↦ if h = dep.host r then 1 else 0`).
Holds for EVERY path-measurable `WithinStep u` `Star` coded solution (`τ.IsStar dep.sender`), and
strictly dominates the universal peer-mesh floor whenever two distinct remote speaker hosts exist.
-/
def unifiedStarGaugeFloor [Fintype H] [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (u : ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun r : Fin R =>
    if dep.host r ≠ dep.sender then
      ∫⁻ θ_s, ENNReal.ofReal
        (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c u
          (fun h => if h = dep.host r then 1 else 0)) ∂staticHyperMeasure
    else 0

/-- Strict positivity of the integrated Star-only long-run floor whenever `0 < c.missed`,
`uMax < 1`, and `0 < shiftCost c (u ∘ dep.host)`. -/
theorem unified_star_longRun_gaugeAsym_floor_pos [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (c : Weights) {uMax : ℝ} (hu1 : uMax < 1) (u : H → ℝ)
    (hcm : 0 < (c.missed : ℝ))
    (hpos : 0 < shiftCost c (fun r => u (dep.host r))) :
    0 < ∫⁻ θ_s, ENNReal.ofReal
      (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure := by
  have hm : Measurable fun θ_s : StaticHyperSpace H R => ENNReal.ofReal
      (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u) :=
    ((measurable_starGaugeAsymLongRunFloor dep c uMax u).comp
      ((measurable_assembleHyper.comp (measurable_id.prodMk measurable_const)).comp
        measurable_extractStaticHyper)).ennreal_ofReal
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  have hae := (lintegral_eq_zero_iff hm).mp h0
  have hne : ∀ᵐ θ_s : StaticHyperSpace H R ∂staticHyperMeasure, False :=
    hae.mono fun θ_s hθ => (ENNReal.ofReal_pos.mpr
      (starGaugeAsymLongRunFloor_pos dep _ c hu1 u hcm hpos)).ne' hθ
  have huniv : staticHyperMeasure (Set.univ : Set (StaticHyperSpace H R)) = 0 := by
    rw [ae_iff] at hne; simp at hne
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

private theorem le_unifiedStarGaugeFloor [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : ℝ) {r₀ : Fin R} (hrem : dep.host r₀ ≠ dep.sender) :
    ∫⁻ θ_s, ENNReal.ofReal
        (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c u
          (fun h => if h = dep.host r₀ then 1 else 0)) ∂staticHyperMeasure
      ≤ unifiedStarGaugeFloor dep c u := by
  unfold unifiedStarGaugeFloor
  have hle := Finset.le_sup (f := fun r : Fin R =>
    if dep.host r ≠ dep.sender then
      ∫⁻ θ_s, ENNReal.ofReal
        (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c u
          (fun h => if h = dep.host r then 1 else 0)) ∂staticHyperMeasure
    else 0) (Finset.mem_univ r₀)
  rwa [ite_eq_left hrem] at hle

theorem unifiedStarGaugeFloor_pos_of_tracking [Fintype H] [DecidableEq H] (dep : Deployment H R)
    {c : Weights} {u : ℝ} (hrem : ∃ r : Fin R, dep.host r ≠ dep.sender) (hu1 : u < 1)
    (hm : 0 < (c.missed : ℝ)) (ht : 0 < (c.tracking : ℝ)) :
    0 < unifiedStarGaugeFloor dep c u := by
  obtain ⟨r₀, hr₀⟩ := hrem
  exact lt_of_lt_of_le
    (unified_star_longRun_gaugeAsym_floor_pos dep c hu1
      (fun h => if h = dep.host r₀ then 1 else 0) hm
      (shiftCost_singleRemote_pos_of_tracking dep ht r₀))
    (le_unifiedStarGaugeFloor dep c u hr₀)

theorem unifiedStarGaugeFloor_pos_of_sync [Fintype H] [DecidableEq H] (dep : Deployment H R)
    {c : Weights} {u : ℝ} {r₀ r₁ : Fin R} (hrem : dep.host r₀ ≠ dep.sender)
    (hne : dep.host r₁ ≠ dep.host r₀) (hu1 : u < 1)
    (hm : 0 < (c.missed : ℝ)) (hs : 0 < (c.sync : ℝ)) :
    0 < unifiedStarGaugeFloor dep c u :=
  lt_of_lt_of_le
    (unified_star_longRun_gaugeAsym_floor_pos dep c hu1
      (fun h => if h = dep.host r₀ then 1 else 0) hm
      (shiftCost_singleRemote_pos_of_sync dep hs hne))
    (le_unifiedStarGaugeFloor dep c u hrem)

/-- **Star-only Graph-Laplacian asymmetry lower bound on `UnifiedWorld`:** valid for EVERY
path-measurable `WithinStep u` `Star` coded solution (`τ.IsStar dep.sender`). -/
theorem unifiedStarGaugeFloor_le_leastExpectedCost [Fintype H] [DecidableEq H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (τ : CodedSolution H R Msg) (hstar : τ.IsStar dep.sender)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) :
    unifiedStarGaugeFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  unfold unifiedStarGaugeFloor
  refine Finset.sup_le fun r _ => ?_
  split_ifs with hrem
  · exact unified_star_longRun_gaugeAsym_lower dep hR lookahead c hu0 hu1
      (fun h => if h = dep.host r then 1 else 0) (ite_eq_right (Ne.symm hrem)) τ hstar hacc hstep
  · exact zero_le

/-- **Canonical integrated strict dominance on any deployment with two distinct remote speaker
hosts:** the Star-only Graph-Laplacian floor `unifiedStarGaugeFloor dep c u` is strictly greater
than the universal peer-mesh sup (definitionally equal to `unifiedGaugeFloor dep c u`). -/
theorem unifiedStarGaugeFloor_strictly_gt_peer_sup [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (c : Weights) {u : ℝ} (hu1 : u < 1)
    (hm : 0 < (c.missed : ℝ)) (hwt : 0 < (c.sync : ℝ) ∨ 0 < (c.tracking : ℝ))
    {r₁ r₂ : Fin R} (hrem₁ : dep.host r₁ ≠ dep.sender) (hrem₂ : dep.host r₂ ≠ dep.sender)
    (hne : dep.host r₁ ≠ dep.host r₂) :
    (Finset.univ.sup fun r : Fin R =>
      if dep.host r ≠ dep.sender then
        ∫⁻ θ_s, ENNReal.ofReal
          (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c u
            (fun h => if h = dep.host r then 1 else 0)) ∂staticHyperMeasure
      else 0)
      < unifiedStarGaugeFloor dep c u := by
  have hstar_pos : 0 < unifiedStarGaugeFloor dep c u := by
    rcases hwt with hs | ht
    · exact unifiedStarGaugeFloor_pos_of_sync dep hrem₁ (Ne.symm hne) hu1 hm hs
    · exact unifiedStarGaugeFloor_pos_of_tracking dep ⟨r₁, hrem₁⟩ hu1 hm ht
  rw [Finset.sup_lt_iff hstar_pos]
  intro r _
  split_ifs with hrem
  · have hother : ∃ r' : Fin R, dep.host r' ≠ dep.sender ∧ dep.host r' ≠ dep.host r := by
      by_cases heq : dep.host r = dep.host r₁
      · exact ⟨r₂, hrem₂, by rw [heq]; exact Ne.symm hne⟩
      · exact ⟨r₁, hrem₁, Ne.symm heq⟩
    obtain ⟨r', hrem', hne'⟩ := hother
    have hsc_pos : 0 < shiftCost c (fun s => if dep.host s = dep.host r then (1 : ℝ) else 0) := by
      rcases hwt with hs | ht
      · exact shiftCost_singleRemote_pos_of_sync dep hs hne'
      · exact shiftCost_singleRemote_pos_of_tracking dep ht r
    have hpeer : ∃ h₁ h₂ : H, h₁ ≠ dep.sender ∧ h₂ ≠ dep.sender ∧ h₁ ≠ h₂
        ∧ (if h₁ = dep.host r then (1 : ℝ) else 0) ≠ (if h₂ = dep.host r then 1 else 0) :=
      ⟨dep.host r, dep.host r', hrem, hrem', Ne.symm hne', by simp [hne']⟩
    have hlt := unified_star_floor_strictly_gt_peer_floor dep c hu1
      (fun h => if h = dep.host r then 1 else 0) hm hsc_pos hpeer
    exact lt_of_lt_of_le hlt (le_unifiedStarGaugeFloor dep c u hrem)
  · exact hstar_pos

end StrictSeparation

end Unisono.Solutions.Adaptive.Unified
