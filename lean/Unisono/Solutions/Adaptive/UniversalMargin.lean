/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingCoupledLowerHeadline

/-!
# Universal all-weights lower bounds and multiplicative `(1 + δ)` optimality wrappers

Closes the weight-regime gap outside `CodedCoupledCond` / `UncodedCoupledCond` (where direct
coupled-floor packaging yields `ε = ⊤`) and adds multiplicative `(1 + δ)` optimality wrappers:

* **Section 1 — Universal All-Weights Lower Bounds:** defines `universalCodedFloor` and
  `universalUncodedFloor` as the pointwise `max` of the gated `coupledCodedE2ECombinedFloor` /
  `coupledE2ECombinedFloor` branch with the unconditional `universalCodedFallback` /
  `universalUncodedFallback` branch, dominating both `coupledCodedE2ECombinedFloor` /
  `coupledE2ECombinedFloor` (under `CodedCoupledCond` / `UncodedCoupledCond`) and every
  individually valid partial-regime floor (including `rxXrunFloor` and `interiorProb *
  bayesAsymRisk` without any `bridgeRateErr` deduction), with unconditional proofs
  `universalCodedFloor_le_expectedCost` and `universalUncodedFloor_le_expectedCost` for every
  `c : Weights`.
* **Section 2 — Finite-Margin `CodedOptimalWithin` and Multiplicative `(1 + δ)` Optimality:**
  proves `codedOptimalWithin_universal_of_upper` and `codedSolution_vs_uncoded_universal_of_upper`
  with strictly finite margins on every admissible member for every `c : Weights`, plus
  `coded_multiplicative_optimality_of_upper_le`, `coded_multiplicative_optimality_of_coupledE2E`,
  `codedSolution_vs_uncoded_multiplicative_of_upper_le`, and
  `codedSolution_vs_uncoded_multiplicative_of_coupledE2E`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld MeasureTheory
open scoped ENNReal

variable {H : Type} {R : ℕ}

private theorem holds_hosts_cover {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    (hW : Holds m f P world) : ∀ h : H, h = m.sender ∨ ∃ r : Fin R, m.host r = h := by
  obtain ⟨_, hD, hB⟩ := hW
  have : IsProbabilityMeasure P := hD.prob
  have hω0 : Nonempty Ω := by
    by_contra hne
    have : IsEmpty Ω := not_nonempty_iff.mp hne
    have h1 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    exact one_ne_zero (by rwa [measure_univ] at h1)
  exact hω0.elim fun ω h => (world ω).hosts h |>.elim
    (fun hs => Or.inl (hs.trans (hB ω).sender_eq))
    (fun ⟨r, hr⟩ => Or.inr ⟨r, by rw [← (hB ω).host_eq]; exact hr⟩)

private theorem ite_zero_le {P : Prop} [Decidable P] {v b : ℝ≥0∞} (h : P → v ≤ b) :
    (if P then v else 0) ≤ b := by
  split_ifs with hP <;> [exact h hP; exact zero_le]

private theorem le_ite_zero {P : Prop} [Decidable P] {v : ℝ≥0∞} (hP : P) :
    v ≤ if P then v else 0 := by rw [ite_eq_left hP]

/-! ## Section 1 — Universal all-weights lower bounds -/

section UniversalFloors

variable [Fintype H] [DecidableEq H]

/-- Missed-sample weight condition for the full-weight peer-graph Bayes asymmetry lower bound. -/
def AsymMissedCond (m : Told H R) (f : Member m) (c : Weights) (u : ℝ) : Prop :=
  12 * (R : ℝ) * maxAsymFrameCost m f c
    ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)

/-- Side-condition bundle under which `coupledCodedE2ECombinedFloor` holds for `CodedCompared`. -/
def CodedCoupledCond (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) : Prop :=
  0 < R ∧ 0 ≤ u ∧ u < 1 ∧ 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    ∧ 0 < effMissedWeightE2E m f c C_lvl u ∧ AsymMissedCond m f c u

/-- Side-condition bundle under which `coupledE2ECombinedFloor` holds for uncoded `Compared`. -/
def UncodedCoupledCond (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) : Prop :=
  0 < R ∧ 0 ≤ u ∧ u < 1 ∧ 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    ∧ 0 ≤ effMissedWeightE2E m f c C_lvl u ∧ AsymMissedCond m f c u

open Classical in
/-- Partial-regime fallback lower bound for `CodedCompared` outside `CodedCoupledCond`. -/
def universalCodedFallback (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (rxXrunFloor m f c) <| if 0 < R ∧ 0 ≤ u ∧ u < 1 then
    max (if AsymMissedCond m f c u then interiorProb m f * bayesAsymRisk m f c else 0) <|
    max (if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
            ∧ 0 < effMissedWeightE2E m f c C_lvl u then
          coupledCodedEndToEndFloor m f c u C_lvl
            - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) else 0) <|
    max (if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
            ∧ coupledFiberMissWeight m f c u C_lvl (fun _ => 0) ≤ effMissedWeight m c C_lvl u then
          coupledCodedBranch2Floor m f c u C_lvl
            - ENNReal.ofReal (bridgeRateErr m c C_lvl u) else 0) <|
    max (if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
            ∧ 0 < effMissedWeight m c C_lvl u then
          jointLevelAndRxFloor m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl
            - ENNReal.ofReal (bridgeRateErr m c C_lvl u) else 0) <|
      if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) then
        coupledCodedBranch3Floor m f c u C_lvl - ENNReal.ofReal (bridgeRateErr m c C_lvl u) else 0
  else 0

open Classical in
/-- **Universal all-weights lower bound for `CodedCompared` solutions:** takes the `max` of
`coupledCodedE2ECombinedFloor` (gated by `CodedCoupledCond`) and the unconditional partial-regime
floor `universalCodedFallback` (always `≥ rxXrunFloor` and valid for every `c : Weights`). -/
def universalCodedFloor (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (if CodedCoupledCond m f c u C_lvl then coupledCodedE2ECombinedFloor m f c u C_lvl else 0)
    (universalCodedFallback m f c u C_lvl)

open Classical in
/-- **The lower bound for `CodedCompared` solutions that holds under both cost criteria**
(`universalCodedHorizonFloor`): `universalCodedFallback` without the full-weight asymmetry term.
The proof of that term takes horizons that depend on the outcome, so it bounds the mean of the
long-run average only; the terms kept here are proved at horizons that do not depend on the
outcome, and bound the long-run average of the mean as well. -/
def universalCodedHorizonFloor (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) :
    ℝ≥0∞ :=
  max (rxXrunFloor m f c) <| if 0 < R ∧ 0 ≤ u ∧ u < 1 then
    max (if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
            ∧ 0 < effMissedWeightE2E m f c C_lvl u then
          coupledCodedEndToEndFloor m f c u C_lvl
            - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) else 0) <|
    max (if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
            ∧ coupledFiberMissWeight m f c u C_lvl (fun _ => 0) ≤ effMissedWeight m c C_lvl u then
          coupledCodedBranch2Floor m f c u C_lvl
            - ENNReal.ofReal (bridgeRateErr m c C_lvl u) else 0) <|
    max (if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
            ∧ 0 < effMissedWeight m c C_lvl u then
          jointLevelAndRxFloor m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl
            - ENNReal.ofReal (bridgeRateErr m c C_lvl u) else 0) <|
      if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) then
        coupledCodedBranch3Floor m f c u C_lvl - ENNReal.ofReal (bridgeRateErr m c C_lvl u) else 0
  else 0

open Classical in
/-- Partial-regime fallback lower bound for uncoded `Compared` outside `UncodedCoupledCond`. -/
def universalUncodedFallback (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (rxXrunFloor m f c) <| if 0 < R ∧ 0 ≤ u ∧ u < 1 then
    max (lossCapacityFloor m f c u) <|
    max (if AsymMissedCond m f c u then interiorProb m f * bayesAsymRisk m f c else 0) <|
    max (if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
            ∧ 0 ≤ effMissedWeightE2E m f c C_lvl u then
          coupledEndToEndFloor m f c u C_lvl
            - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) else 0) <|
    max (if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
            ∧ coupledFiberMissWeight m f c u C_lvl (fun _ => 0) ≤ effMissedWeight m c C_lvl u then
          coupledBranch2Floor m f c u C_lvl - ENNReal.ofReal (bridgeRateErr m c C_lvl u) else 0) <|
    max (if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
            ∧ 0 < effMissedWeight m c C_lvl u then
          jointLevelAndRxFloor m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl
            - ENNReal.ofReal (bridgeRateErr m c C_lvl u) else 0) <|
      if 0 ≤ C_lvl ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) then
        coupledBranch3Floor m f c u C_lvl - ENNReal.ofReal (bridgeRateErr m c C_lvl u) else 0
  else 0

open Classical in
/-- **Universal all-weights lower bound for uncoded `Compared` solutions:** takes the `max` of
`coupledE2ECombinedFloor` (gated by `UncodedCoupledCond`) and the unconditional partial-regime
floor `universalUncodedFallback` (always `≥ rxXrunFloor` and valid for every `c : Weights`). -/
def universalUncodedFloor (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (if UncodedCoupledCond m f c u C_lvl then coupledE2ECombinedFloor m f c u C_lvl else 0)
    (universalUncodedFallback m f c u C_lvl)

/-- Under `CodedCoupledCond`, `universalCodedFloor` dominates `coupledCodedE2ECombinedFloor`. -/
theorem coupledCodedE2ECombinedFloor_le_universalCodedFloor (m : Told H R) (f : Member m)
    (c : Weights) {u C_lvl : ℝ} (hcond : CodedCoupledCond m f c u C_lvl) :
    coupledCodedE2ECombinedFloor m f c u C_lvl ≤ universalCodedFloor m f c u C_lvl := by
  classical
  unfold universalCodedFloor
  exact (le_ite_zero hcond).trans (le_max_left _ _)

/-- Unconditionally, `universalCodedFloor` dominates `universalCodedFallback`. -/
theorem universalCodedFallback_le_universalCodedFloor (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) :
    universalCodedFallback m f c u C_lvl ≤ universalCodedFloor m f c u C_lvl :=
  le_max_right _ _

/-- Unconditionally, `universalCodedFloor` dominates `rxXrunFloor` with zero `bridgeRateErr`
deduction (both inside and outside `CodedCoupledCond`). -/
theorem rxXrunFloor_le_universalCodedFloor (m : Told H R) (f : Member m) (c : Weights)
    (u C_lvl : ℝ) :
    rxXrunFloor m f c ≤ universalCodedFloor m f c u C_lvl :=
  (le_max_left _ _).trans (universalCodedFallback_le_universalCodedFloor m f c u C_lvl)

/-- Outside `CodedCoupledCond`, `universalCodedFloor` dominates `rxXrunFloor`. -/
theorem rxXrunFloor_le_universalCodedFloor_of_not_cond (m : Told H R) (f : Member m) (c : Weights)
    {u C_lvl : ℝ} (_hnot : ¬ CodedCoupledCond m f c u C_lvl) :
    rxXrunFloor m f c ≤ universalCodedFloor m f c u C_lvl :=
  rxXrunFloor_le_universalCodedFloor m f c u C_lvl

/-- Whenever `0 < R`, `0 ≤ u < 1`, and `AsymMissedCond` hold, `universalCodedFloor` dominates
`interiorProb * bayesAsymRisk` with zero `bridgeRateErr` deduction. -/
theorem asym_le_universalCodedFloor (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hasym : AsymMissedCond m f c u) :
    interiorProb m f * bayesAsymRisk m f c ≤ universalCodedFloor m f c u C_lvl := by
  classical
  refine le_trans ?_ (universalCodedFallback_le_universalCodedFloor m f c u C_lvl)
  unfold universalCodedFallback
  exact (le_ite_zero hasym).trans <| (le_max_left _ _).trans <|
    (le_ite_zero ⟨hR, hu0, hu1⟩).trans (le_max_right _ _)

/-- Even without `AsymMissedCond`, `universalCodedFloor` dominates
`coupledCodedEndToEndFloor - bridgeRateErr`. -/
theorem coupledCodedEndToEndFloor_sub_le_universalCodedFloor (m : Told H R) (f : Member m)
    (c : Weights) {u C_lvl : ℝ} (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u) :
    coupledCodedEndToEndFloor m f c u C_lvl
      - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ universalCodedFloor m f c u C_lvl := by
  classical
  refine le_trans ?_ (universalCodedFallback_le_universalCodedFloor m f c u C_lvl)
  unfold universalCodedFallback
  exact (le_ite_zero ⟨hC, hpos, hwM_pos⟩).trans <| (le_max_left _ _).trans <|
    (le_max_right _ _).trans <| (le_ite_zero ⟨hR, hu0, hu1⟩).trans (le_max_right _ _)

/-- Under `UncodedCoupledCond`, `universalUncodedFloor` dominates `coupledE2ECombinedFloor`. -/
theorem coupledE2ECombinedFloor_le_universalUncodedFloor (m : Told H R) (f : Member m)
    (c : Weights) {u C_lvl : ℝ} (hcond : UncodedCoupledCond m f c u C_lvl) :
    coupledE2ECombinedFloor m f c u C_lvl ≤ universalUncodedFloor m f c u C_lvl := by
  classical
  unfold universalUncodedFloor
  exact (le_ite_zero hcond).trans (le_max_left _ _)

/-- Unconditionally, `universalUncodedFloor` dominates `universalUncodedFallback`. -/
theorem universalUncodedFallback_le_universalUncodedFloor (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) :
    universalUncodedFallback m f c u C_lvl ≤ universalUncodedFloor m f c u C_lvl :=
  le_max_right _ _

/-- Unconditionally, `universalUncodedFloor` dominates `rxXrunFloor` with zero `bridgeRateErr`
deduction (both inside and outside `UncodedCoupledCond`). -/
theorem rxXrunFloor_le_universalUncodedFloor (m : Told H R) (f : Member m) (c : Weights)
    (u C_lvl : ℝ) :
    rxXrunFloor m f c ≤ universalUncodedFloor m f c u C_lvl :=
  (le_max_left _ _).trans (universalUncodedFallback_le_universalUncodedFloor m f c u C_lvl)

/-- Whenever `0 < R`, `0 ≤ u < 1`, and `AsymMissedCond` hold, `universalUncodedFloor` dominates
`interiorProb * bayesAsymRisk` with zero `bridgeRateErr` deduction. -/
theorem asym_le_universalUncodedFloor (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hasym : AsymMissedCond m f c u) :
    interiorProb m f * bayesAsymRisk m f c ≤ universalUncodedFloor m f c u C_lvl := by
  classical
  refine le_trans ?_ (universalUncodedFallback_le_universalUncodedFloor m f c u C_lvl)
  unfold universalUncodedFallback
  exact (le_ite_zero hasym).trans <| (le_max_left _ _).trans <| (le_max_right _ _).trans <|
    (le_ite_zero ⟨hR, hu0, hu1⟩).trans (le_max_right _ _)

/-- Whenever `0 < R` and `0 ≤ u < 1`, `universalUncodedFloor` dominates `lossCapacityFloor` with
zero `bridgeRateErr` deduction. -/
theorem lossCapacityFloor_le_universalUncodedFloor (m : Told H R) (f : Member m) (c : Weights)
    {u C_lvl : ℝ} (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    lossCapacityFloor m f c u ≤ universalUncodedFloor m f c u C_lvl := by
  classical
  refine le_trans ?_ (universalUncodedFallback_le_universalUncodedFloor m f c u C_lvl)
  unfold universalUncodedFallback
  exact (le_max_left _ _).trans <| (le_ite_zero ⟨hR, hu0, hu1⟩).trans (le_max_right _ _)

/-- Even without `AsymMissedCond`, `universalUncodedFloor` dominates
`coupledEndToEndFloor - bridgeRateErr`. -/
theorem coupledEndToEndFloor_sub_le_universalUncodedFloor (m : Told H R) (f : Member m)
    (c : Weights) {u C_lvl : ℝ} (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 ≤ effMissedWeightE2E m f c C_lvl u) :
    coupledEndToEndFloor m f c u C_lvl
      - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ universalUncodedFloor m f c u C_lvl := by
  classical
  refine le_trans ?_ (universalUncodedFallback_le_universalUncodedFloor m f c u C_lvl)
  unfold universalUncodedFallback
  exact (le_ite_zero ⟨hC, hpos, hwM⟩).trans <| (le_max_left _ _).trans <|
    (le_max_right _ _).trans <| (le_max_right _ _).trans <|
    (le_ite_zero ⟨hR, hu0, hu1⟩).trans (le_max_right _ _)

private theorem coupledCodedBranch2Floor_le_coupledBranch2Floor (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) :
    coupledCodedBranch2Floor m f c u C_lvl ≤ coupledBranch2Floor m f c u C_lvl := by
  unfold coupledCodedBranch2Floor coupledBranch2Floor
  rw [mul_add, ENNReal.mul_iSup]
  refine add_le_add le_rfl (iSup_le fun p => ?_)
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hp => le_iSup₂_of_le p hp.2 ?_
  have hint_ne : interiorProb m f ≠ ⊤ := by
    unfold interiorProb; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hb0 : ∀ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r = 0 := fun r => by
    have hr0 : p.wBlind r = 0 := congrFun hp.1 r
    rw [hr0, blindBudgetRate_zero_weight]
  unfold coupledStage23ForParam coupledBranch2ExtraForParam
  dsimp only
  simp_rw [hb0, Finset.sum_const_zero, mul_zero, add_zero]
  rw [ENNReal.mul_sub fun _ _ => hint_ne]

private theorem coupledCodedBranch3Floor_le_coupledBranch3Floor (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) :
    coupledCodedBranch3Floor m f c u C_lvl ≤ coupledBranch3Floor m f c u C_lvl := by
  unfold coupledCodedBranch3Floor coupledBranch3Floor coupledLevelAndRxFloor coupledFloorWithDeduct
  exact iSup₂_le fun p hp => le_iSup₂_of_le p hp.2 le_rfl

/-- Unconditionally, `universalCodedFallback` is bounded above by `universalUncodedFallback`. -/
theorem universalCodedFallback_le_universalUncodedFallback (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) :
    universalCodedFallback m f c u C_lvl ≤ universalUncodedFallback m f c u C_lvl := by
  classical
  unfold universalCodedFallback universalUncodedFallback
  refine max_le_max le_rfl (ite_zero_le fun ⟨hR, hu0, hu1⟩ => ?_)
  refine (le_trans ?_ (le_ite_zero ⟨hR, hu0, hu1⟩))
  refine le_trans ?_ (le_max_right _ _)
  refine max_le_max le_rfl (max_le_max ?_ (max_le_max ?_ (max_le_max le_rfl ?_)))
  · exact ite_zero_le fun ⟨hC, hpos, hwM⟩ =>
      (tsub_le_tsub_right
        (coupledCodedEndToEndFloor_le_coupledEndToEndFloor m f c hu1 hC hpos hwM.le) _).trans
        (le_ite_zero ⟨hC, hpos, hwM.le⟩)
  · exact ite_zero_le fun h =>
      (tsub_le_tsub_right (coupledCodedBranch2Floor_le_coupledBranch2Floor m f c u C_lvl) _).trans
        (le_ite_zero h)
  · exact ite_zero_le fun h =>
      (tsub_le_tsub_right (coupledCodedBranch3Floor_le_coupledBranch3Floor m f c u C_lvl) _).trans
        (le_ite_zero h)

/-- Unconditionally, `universalCodedFloor` is bounded above by `universalUncodedFloor`. -/
theorem universalCodedFloor_le_universalUncodedFloor (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) :
    universalCodedFloor m f c u C_lvl ≤ universalUncodedFloor m f c u C_lvl := by
  classical
  unfold universalCodedFloor universalUncodedFloor
  refine max_le_max ?_ (universalCodedFallback_le_universalUncodedFallback m f c u C_lvl)
  exact ite_zero_le fun hcond =>
    (coupledCodedE2ECombinedFloor_le_coupledE2ECombinedFloor m f c
      hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2.1.le).trans
      (le_ite_zero ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1,
        hcond.2.2.2.2.2.1.le, hcond.2.2.2.2.2.2⟩)

/-- **The lower bound under both cost criteria**
(`universalCodedHorizonFloor_le_leastExpectedCost`): every `CodedCompared` solution `σ'` has an
expected cost and an average expected cost of at least `universalCodedHorizonFloor`, for every
`c : Weights` and every `u C_lvl : ℝ`. -/
theorem universalCodedHorizonFloor_le_leastExpectedCost {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+}
    {c : Weights} {u C_lvl : ℝ} {Msg : Type} {σ' : CodedSolution H R Msg}
    (hσ' : CodedCompared m f lookahead c u Msg σ') (hW : Holds m f P world) :
    universalCodedHorizonFloor m f c u C_lvl ≤ σ'.leastExpectedCost P world lookahead c := by
  classical
  have hex := holds_hosts_cover hW
  unfold universalCodedHorizonFloor
  refine max_le (hσ'.rxXrunFloor_le_leastExpectedCost hW) (ite_zero_le fun ⟨hR, hu0, hu1⟩ => ?_)
  refine max_le (ite_zero_le fun he => tsub_le_iff_right.mpr
      (hσ'.coupled_end_to_end_lower_bound hW hex hR hu0 hu1 he.1 he.2.1 he.2.2))
    (max_le (ite_zero_le fun hb2 => tsub_le_iff_right.mpr
      (hσ'.coupled_branch2_lower_bound hW hex hR hu0 hu1 hb2.1 hb2.2.1 hb2.2.2))
    (max_le (ite_zero_le fun hj => tsub_le_iff_right.mpr
      (hσ'.joint_level_lower_bound hW hex hR hu0 hu1 hj.1 hj.2.1 hj.2.2))
    (ite_zero_le fun hb3 => tsub_le_iff_right.mpr
      (hσ'.coupled_branch3_lower_bound hW hex hR hu0 hu1 hb3.1 hb3.2))))

/-- `universalCodedHorizonFloor` is at most `universalCodedFallback`: it is that maximum with one
term left out. -/
theorem universalCodedHorizonFloor_le_universalCodedFallback (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) :
    universalCodedHorizonFloor m f c u C_lvl ≤ universalCodedFallback m f c u C_lvl := by
  classical
  unfold universalCodedHorizonFloor universalCodedFallback
  refine max_le_max le_rfl ?_
  by_cases h : 0 < R ∧ 0 ≤ u ∧ u < 1
  · rw [ite_eq_left h, ite_eq_left h]; exact le_max_right _ _
  · rw [ite_eq_right h, ite_eq_right h]

/-- Unconditional partial-regime lower bound: `universalCodedFallback ≤ σ'.expectedCost` for every
`CodedCompared` solution `σ'`, every `c : Weights`, and every `u C_lvl : ℝ`. -/
theorem universalCodedFallback_le_expectedCost {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    {f : Member m} {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+} {c : Weights}
    {u C_lvl : ℝ} {Msg : Type} {σ' : CodedSolution H R Msg}
    (hσ' : CodedCompared m f lookahead c u Msg σ') (hW : Holds m f P world) :
    universalCodedFallback m f c u C_lvl ≤ σ'.expectedCost P world lookahead c := by
  classical
  have hex := holds_hosts_cover hW
  have hle := σ'.leastExpectedCost_le_expectedCost (P := P) (world := world)
    (lookahead := lookahead) (c := c)
  unfold universalCodedFallback
  refine max_le ((hσ'.rxXrunFloor_le_leastExpectedCost hW).trans hle)
    (ite_zero_le fun ⟨hR, hu0, hu1⟩ => ?_)
  refine max_le (ite_zero_le fun ha => hσ'.asymmetry_lower_bound hW hex hR hu0 hu1 ha)
    (max_le (ite_zero_le fun he => tsub_le_iff_right.mpr
      ((hσ'.coupled_end_to_end_lower_bound hW hex hR hu0 hu1 he.1 he.2.1 he.2.2).trans
        (add_le_add hle le_rfl)))
    (max_le (ite_zero_le fun hb2 => tsub_le_iff_right.mpr
      ((hσ'.coupled_branch2_lower_bound hW hex hR hu0 hu1 hb2.1 hb2.2.1 hb2.2.2).trans
        (add_le_add hle le_rfl)))
    (max_le (ite_zero_le fun hj => tsub_le_iff_right.mpr
      ((hσ'.joint_level_lower_bound hW hex hR hu0 hu1 hj.1 hj.2.1 hj.2.2).trans
        (add_le_add hle le_rfl)))
    (ite_zero_le fun hb3 => tsub_le_iff_right.mpr
      ((hσ'.coupled_branch3_lower_bound hW hex hR hu0 hu1 hb3.1 hb3.2).trans
        (add_le_add hle le_rfl))))))

/-- **Universal all-weights coded lower bound:** holds for **every** `c : Weights`, every
`u C_lvl : ℝ`, and every `CodedCompared` solution `σ'` without any side conditions. -/
theorem universalCodedFloor_le_expectedCost {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    {f : Member m} {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+} {c : Weights}
    {u C_lvl : ℝ} {Msg : Type} {σ' : CodedSolution H R Msg}
    (hσ' : CodedCompared m f lookahead c u Msg σ') (hW : Holds m f P world) :
    universalCodedFloor m f c u C_lvl ≤ σ'.expectedCost P world lookahead c := by
  classical
  have hex := holds_hosts_cover hW
  unfold universalCodedFloor
  refine max_le (ite_zero_le fun hcond => ?_) (universalCodedFallback_le_expectedCost hσ' hW)
  exact coupledCodedE2ECombinedFloor_le_coded_expectedCost hσ' hW hex
    hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2.1
    hcond.2.2.2.2.2.2

/-- Unconditional partial-regime lower bound: `universalUncodedFallback ≤ τ.expectedCost` for every
uncoded `Compared` solution `τ`, every `c : Weights`, and every `u C_lvl : ℝ`. -/
theorem universalUncodedFallback_le_expectedCost {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    {f : Member m} {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+} {c : Weights}
    {u C_lvl : ℝ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ) (hW : Holds m f P world) :
    universalUncodedFallback m f c u C_lvl ≤ τ.expectedCost P world lookahead c := by
  classical
  have hex := holds_hosts_cover hW
  have hle := τ.leastExpectedCost_le_expectedCost (P := P) (world := world)
    (lookahead := lookahead) (c := c)
  unfold universalUncodedFallback
  refine max_le ((rxXrunFloor_le_leastExpectedCost hW τ lookahead c).trans hle)
    (ite_zero_le fun ⟨hR, hu0, hu1⟩ => ?_)
  refine max_le ((hτ.loss_capacity_lower_bound hW hex hR hu0 hu1).trans hle)
    (max_le (ite_zero_le fun ha => hτ.asymmetry_lower_bound hW hex hR hu0 hu1 ha)
    (max_le (ite_zero_le fun he => tsub_le_iff_right.mpr
      ((hτ.coupled_end_to_end_lower_bound hW hex hR hu0 hu1 he.1 he.2.1 he.2.2).trans
        (add_le_add hle le_rfl)))
    (max_le (ite_zero_le fun hb2 => tsub_le_iff_right.mpr
      ((hτ.coupled_branch2_lower_bound hW hex hR hu0 hu1 hb2.1 hb2.2.1 hb2.2.2).trans
        (add_le_add hle le_rfl)))
    (max_le (ite_zero_le fun hj => tsub_le_iff_right.mpr
      ((hτ.joint_level_lower_bound hW hex hR hu0 hu1 hj.1 hj.2.1 hj.2.2).trans
        (add_le_add hle le_rfl)))
    (ite_zero_le fun hb3 => tsub_le_iff_right.mpr
      ((hτ.coupled_branch3_lower_bound hW hex hR hu0 hu1 hb3.1 hb3.2).trans
        (add_le_add hle le_rfl)))))))

/-- **Universal all-weights uncoded lower bound:** holds for **every** `c : Weights`, every
`u C_lvl : ℝ`, and every uncoded `Compared` solution `τ` without any side conditions. -/
theorem universalUncodedFloor_le_expectedCost {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    {f : Member m} {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+} {c : Weights}
    {u C_lvl : ℝ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ) (hW : Holds m f P world) :
    universalUncodedFloor m f c u C_lvl ≤ τ.expectedCost P world lookahead c := by
  classical
  have hex := holds_hosts_cover hW
  unfold universalUncodedFloor
  refine max_le (ite_zero_le fun hcond => ?_) (universalUncodedFallback_le_expectedCost hτ hW)
  exact coupledE2ECombinedFloor_le_expectedCost hτ hW hex
    hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2.1
    hcond.2.2.2.2.2.2

end UniversalFloors

/-! ## Section 2 — Finite-margin `CodedOptimalWithin` and multiplicative `(1 + δ)` optimality -/

section AllWeightsOptimalWithin

variable [Fintype H] [DecidableEq H]

/-- The universal coded margin is strictly finite (`< ⊤`) on `P_adm f` for every `c : Weights`. -/
theorem universalCodedMargin_lt_top (m : Told H R) (c : Weights) (u : ℝ) (U C_lvl : Member m → ℝ)
    (P_adm : Member m → Prop) [DecidablePred P_adm] {f : Member m} (hf : P_adm f) :
    (if P_adm f then ENNReal.ofReal (U f) - universalCodedFloor m f c u (C_lvl f) else ⊤) < ⊤ := by
  rw [ite_eq_left hf]; exact lt_of_le_of_lt tsub_le_self ENNReal.ofReal_lt_top

/-- **All-weights finite-margin `CodedOptimalWithin`:** holds for **every** `c : Weights` without
any weight-regime assumptions, with strictly finite margin on every admissible member `f`. -/
theorem codedOptimalWithin_universal_of_upper {m : Told H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {Msg : Type} {σ : CodedSolution H R Msg} (U C_lvl : Member m → ℝ)
    (P_adm : Member m → Prop) [DecidablePred P_adm]
    (hσ_ok : ∀ f, P_adm f → CodedCompared m f lookahead c u Msg σ)
    (hupper : ∀ f, P_adm f → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (world : Ω → World H R), Holds m f P world →
      σ.expectedCost P world lookahead c ≤ ENNReal.ofReal (U f)) :
    CodedOptimalWithin m (fun f => CodedCompared m f lookahead c u) lookahead c
      (fun f => if P_adm f then
        ENNReal.ofReal (U f) - universalCodedFloor m f c u (C_lvl f) else ⊤) σ := by
  refine ⟨fun f hfin => ?_, fun f Ω _ P world hW Msg' τ hτ => ?_⟩
  · by_cases hp : P_adm f
    · exact hσ_ok f hp
    · exact absurd (by dsimp only; rw [ite_eq_right hp]) hfin
  · by_cases hp : P_adm f
    · dsimp only; rw [ite_eq_left hp]
      exact (hupper f hp Ω P world hW).trans <| le_add_tsub.trans <|
        add_le_add (universalCodedFloor_le_expectedCost hτ hW) le_rfl
    · dsimp only; rw [ite_eq_right hp, add_top]; exact le_top

/-- **Optimality for the average expected cost from an upper bound of it**
(`codedOptimalWithinAvg_horizon_of_upper`), for every `c : Weights`: if the average expected cost
of `σ` is at most `U f` in every random world of every admissible member `f`, then `σ` is within
`U f - universalCodedHorizonFloor` of every `CodedCompared` solution there. -/
theorem codedOptimalWithinAvg_horizon_of_upper {m : Told H R} {lookahead : ℕ+} {c : Weights}
    {u : ℝ} {Msg : Type} {σ : CodedSolution H R Msg} (U C_lvl : Member m → ℝ)
    (P_adm : Member m → Prop) [DecidablePred P_adm]
    (hσ_ok : ∀ f, P_adm f → CodedCompared m f lookahead c u Msg σ)
    (hupper : ∀ f, P_adm f → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (world : Ω → World H R), Holds m f P world →
      σ.avgExpectedCost P world lookahead c ≤ ENNReal.ofReal (U f)) :
    CodedOptimalWithinAvg m (fun f => CodedCompared m f lookahead c u) lookahead c
      (fun f => if P_adm f then
        ENNReal.ofReal (U f) - universalCodedHorizonFloor m f c u (C_lvl f) else ⊤) σ := by
  refine ⟨fun f hfin => ?_, fun f Ω _ P world hW Msg' τ hτ => ?_⟩
  · by_cases hp : P_adm f
    · exact hσ_ok f hp
    · exact absurd (by dsimp only; rw [ite_eq_right hp]) hfin
  · by_cases hp : P_adm f
    · dsimp only; rw [ite_eq_left hp]
      exact (hupper f hp Ω P world hW).trans <| le_add_tsub.trans <|
        add_le_add ((universalCodedHorizonFloor_le_leastExpectedCost hτ hW).trans
          τ.leastExpectedCost_le_avgExpectedCost) le_rfl
    · dsimp only; rw [ite_eq_right hp, add_top]; exact le_top

/-- **All-weights coded-vs-uncoded comparison:** bounds a coded solution against every uncoded
`Compared` solution using `universalUncodedFloor`, for every `c : Weights`. -/
theorem codedSolution_vs_uncoded_universal_of_upper {m : Told H R} {lookahead : ℕ+} {c : Weights}
    {u : ℝ} {Msg : Type} {σ : CodedSolution H R Msg} (U C_lvl : Member m → ℝ)
    (P_adm : Member m → Prop) [DecidablePred P_adm]
    (hupper : ∀ f, P_adm f → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (world : Ω → World H R), Holds m f P world →
      σ.expectedCost P world lookahead c ≤ ENNReal.ofReal (U f)) :
    ∀ (f : Member m) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R),
      Holds m f P world → ∀ (Msg' : Type) (τ : Solution H R Msg'),
        Compared m f lookahead c u Msg' τ →
          σ.expectedCost P world lookahead c ≤ τ.expectedCost P world lookahead c
            + (if P_adm f then
                ENNReal.ofReal (U f) - universalUncodedFloor m f c u (C_lvl f) else ⊤) := by
  intro f Ω _ P world hW Msg' τ hτ
  by_cases hp : P_adm f
  · rw [ite_eq_left hp]
    exact (hupper f hp Ω P world hW).trans <| le_add_tsub.trans <|
      add_le_add (universalUncodedFloor_le_expectedCost hτ hW) le_rfl
  · rw [ite_eq_right hp, add_top]; exact le_top

end AllWeightsOptimalWithin

section MultiplicativeOptimality

private theorem mul_opt_core {U floor_real δ : ℝ} {C_σ F : ℝ≥0∞}
    (hδ : 0 ≤ δ) (hfloor0 : 0 ≤ floor_real) (hfloor_le : ENNReal.ofReal floor_real ≤ F)
    (hU_le : U ≤ (1 + δ) * floor_real) (hσ_le : C_σ ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - F ≤ ENNReal.ofReal (δ * floor_real))
      ∧ ∀ {C' : ℝ≥0∞}, F ≤ C' → C_σ ≤ ENNReal.ofReal (1 + δ) * C' := by
  refine ⟨?_, fun {C'} hF => ?_⟩
  · calc ENNReal.ofReal U - F
        ≤ ENNReal.ofReal ((1 + δ) * floor_real) - ENNReal.ofReal floor_real :=
          tsub_le_tsub (ENNReal.ofReal_le_ofReal hU_le) hfloor_le
      _ = ENNReal.ofReal ((1 + δ) * floor_real - floor_real) := (ENNReal.ofReal_sub _ hfloor0).symm
      _ = ENNReal.ofReal (δ * floor_real) := by congr 1; ring
  · calc C_σ ≤ ENNReal.ofReal U := hσ_le
      _ ≤ ENNReal.ofReal ((1 + δ) * floor_real) := ENNReal.ofReal_le_ofReal hU_le
      _ = ENNReal.ofReal (1 + δ) * ENNReal.ofReal floor_real := ENNReal.ofReal_mul (by linarith)
      _ ≤ ENNReal.ofReal (1 + δ) * C' := mul_le_mul_right (hfloor_le.trans hF) _

variable [Fintype H] [DecidableEq H] {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
  {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+} {c : Weights}
  {u C_lvl U floor_real δ : ℝ} {Msg : Type} {σ : CodedSolution H R Msg}

/-- **Multiplicative `(1 + δ)` optimality and additive margin bound for `CodedCompared` solutions**
against `universalCodedFloor`, valid for every `c : Weights`. -/
theorem coded_multiplicative_optimality_of_upper_le (hW : Holds m f P world) (hδ : 0 ≤ δ)
    (hfloor0 : 0 ≤ floor_real)
    (hfloor_le : ENNReal.ofReal floor_real ≤ universalCodedFloor m f c u C_lvl)
    (hU_le : U ≤ (1 + δ) * floor_real)
    (hσ_le : σ.expectedCost P world lookahead c ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - universalCodedFloor m f c u C_lvl ≤ ENNReal.ofReal (δ * floor_real))
      ∧ ∀ (Msg' : Type) (σ' : CodedSolution H R Msg'), CodedCompared m f lookahead c u Msg' σ' →
          σ.expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * σ'.expectedCost P world lookahead c := by
  have ⟨hadd, hmul⟩ := mul_opt_core hδ hfloor0 hfloor_le hU_le hσ_le
  exact ⟨hadd, fun _ _ hσ' => hmul (universalCodedFloor_le_expectedCost hσ' hW)⟩

/-- Multiplicative `(1 + δ)` optimality directly from `coupledCodedE2ECombinedFloor` under
`CodedCoupledCond`. -/
theorem coded_multiplicative_optimality_of_coupledE2E (hW : Holds m f P world)
    (hcond : CodedCoupledCond m f c u C_lvl) (hδ : 0 ≤ δ) (hfloor0 : 0 ≤ floor_real)
    (hfloor_le : ENNReal.ofReal floor_real ≤ coupledCodedE2ECombinedFloor m f c u C_lvl)
    (hU_le : U ≤ (1 + δ) * floor_real)
    (hσ_le : σ.expectedCost P world lookahead c ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - coupledCodedE2ECombinedFloor m f c u C_lvl
        ≤ ENNReal.ofReal (δ * floor_real))
      ∧ ∀ (Msg' : Type) (σ' : CodedSolution H R Msg'), CodedCompared m f lookahead c u Msg' σ' →
          σ.expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * σ'.expectedCost P world lookahead c := by
  have ⟨hadd, hmul⟩ := mul_opt_core hδ hfloor0 hfloor_le hU_le hσ_le
  exact ⟨hadd, fun _ _ hσ' => hmul <|
    (coupledCodedE2ECombinedFloor_le_universalCodedFloor m f c hcond).trans
      (universalCodedFloor_le_expectedCost hσ' hW)⟩

/-- **Multiplicative `(1 + δ)` comparison of a coded solution against every uncoded `Compared`
solution** using `universalUncodedFloor`, valid for every `c : Weights`. -/
theorem codedSolution_vs_uncoded_multiplicative_of_upper_le (hW : Holds m f P world) (hδ : 0 ≤ δ)
    (hfloor0 : 0 ≤ floor_real)
    (hfloor_le : ENNReal.ofReal floor_real ≤ universalUncodedFloor m f c u C_lvl)
    (hU_le : U ≤ (1 + δ) * floor_real)
    (hσ_le : σ.expectedCost P world lookahead c ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - universalUncodedFloor m f c u C_lvl ≤ ENNReal.ofReal (δ * floor_real))
      ∧ ∀ (Msg' : Type) (τ : Solution H R Msg'), Compared m f lookahead c u Msg' τ →
          σ.expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * τ.expectedCost P world lookahead c := by
  have ⟨hadd, hmul⟩ := mul_opt_core hδ hfloor0 hfloor_le hU_le hσ_le
  exact ⟨hadd, fun _ _ hτ => hmul (universalUncodedFloor_le_expectedCost hτ hW)⟩

/-- Multiplicative `(1 + δ)` comparison of a coded solution against every uncoded `Compared`
solution directly from `coupledE2ECombinedFloor` under `UncodedCoupledCond`. -/
theorem codedSolution_vs_uncoded_multiplicative_of_coupledE2E (hW : Holds m f P world)
    (hcond : UncodedCoupledCond m f c u C_lvl) (hδ : 0 ≤ δ) (hfloor0 : 0 ≤ floor_real)
    (hfloor_le : ENNReal.ofReal floor_real ≤ coupledE2ECombinedFloor m f c u C_lvl)
    (hU_le : U ≤ (1 + δ) * floor_real)
    (hσ_le : σ.expectedCost P world lookahead c ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - coupledE2ECombinedFloor m f c u C_lvl ≤ ENNReal.ofReal (δ * floor_real))
      ∧ ∀ (Msg' : Type) (τ : Solution H R Msg'), Compared m f lookahead c u Msg' τ →
          σ.expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * τ.expectedCost P world lookahead c := by
  have ⟨hadd, hmul⟩ := mul_opt_core hδ hfloor0 hfloor_le hU_le hσ_le
  exact ⟨hadd, fun _ _ hτ => hmul <|
    (coupledE2ECombinedFloor_le_universalUncodedFloor m f c hcond).trans
      (universalUncodedFloor_le_expectedCost hτ hW)⟩

end MultiplicativeOptimality

end Unisono.Solutions.Adaptive
