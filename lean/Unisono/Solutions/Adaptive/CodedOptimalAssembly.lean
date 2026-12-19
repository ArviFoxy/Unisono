/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmMeasurable
public import Unisono.Solutions.Adaptive.UniversalMargin

/-!
# Coded-optimality assembly for the adaptive coded solution

Connects `AlgorithmMeasurable.adaptiveCodedSolutionOfTold_codedCompared` to `UniversalMargin`
without any `Member`/`Draw`/`Part` struct literals or legacy concentration imports:

* **Section 1 — Host-cover-free measurability wrappers:** proves host-cover-free
  `codedMeasurableCost` and `codedMeasurablePlays` for `adaptiveCodedSolutionOfTold` via
  `prior_builds_hosts_cover`.
* **Section 2 — All-weights `CodedOptimalWithin` and multiplicative `(1 + δ)` wrappers:** wires
  `adaptiveCodedSolutionOfTold_codedCompared` into `UniversalMargin` for every `c : Weights` with
  finite margin on `P_adm`, dominates `coupledCodedE2ECombinedFloor` under `CodedCoupledCond`, and
  provides additive-margin and multiplicative `(1 + δ)` optimality against both `CodedCompared` and
  uncoded `Compared` competitors.
* **Section 3 — Direct `expectedCost` strict separations:** gives direct `ℝ≥0∞` strict separation
  against any uncoded baseline (`Silence`, `FixedDelay`, `Controller.combined`, `NoArqLowerBound`,
  `IsStar`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
  MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-! ## Section 1 — `CodedCompared` discharge for `adaptiveCodedSolutionOfTold` -/

section CodedComparedDischarge

variable {H : Type} {R : ℕ}

private theorem prior_builds_hosts_cover {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω)) :
    ∀ h : H, h = m.sender ∨ ∃ r : Fin R, m.host r = h := by
  have : IsProbabilityMeasure P := hD.prob
  have hω0 : Nonempty Ω := by
    by_contra hne
    have : IsEmpty Ω := not_nonempty_iff.mp hne
    have h1 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    exact one_ne_zero (by rwa [measure_univ] at h1)
  exact hω0.elim fun ω h => (world ω).hosts h |>.elim
    (fun hs => Or.inl (hs.trans (hB ω).sender_eq))
    (fun ⟨r, hr⟩ => Or.inr ⟨r, by rw [← (hB ω).host_eq]; exact hr⟩)

/-- Unconditional `codedMeasurableCost` for `adaptiveCodedSolutionOfTold` (no host-cover arg). -/
theorem adaptiveCodedSolutionOfTold_codedMeasurableCost [Countable H] [DecidableEq H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) :
    codedMeasurableCost m f lookahead c (Msg H R ℝ)
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) := by
  by_cases hex : ∀ h : H, h = m.sender ∨ ∃ r : Fin R, m.host r = h
  · exact adaptiveCodedSolutionOfTold_cost_measurable m f lookahead c u adaptTime hex
  · exact ⟨fun _ => 0, measurable_const, fun _ _ _ _ _ hD hB =>
      absurd (prior_builds_hosts_cover hD hB) hex⟩

/-- Unconditional `codedMeasurablePlays` for `adaptiveCodedSolutionOfTold` (no host-cover arg). -/
theorem adaptiveCodedSolutionOfTold_codedMeasurablePlays [Countable H] [DecidableEq H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) :
    codedMeasurablePlays m f lookahead (Msg H R ℝ)
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) := by
  by_cases hex : ∀ h : H, h = m.sender ∨ ∃ r : Fin R, m.host r = h
  · exact adaptiveCodedSolutionOfTold_plays_measurable m f lookahead c u adaptTime hex
  · exact ⟨fun _ _ => ∅, fun _ _ _ => 0, fun _ _ => MeasurableSet.empty,
      fun _ _ => measurable_const, fun _ _ _ _ _ hD hB =>
        absurd (prior_builds_hosts_cover hD hB) hex⟩

end CodedComparedDischarge

/-! ## Section 2 — All-weights `CodedOptimalWithin` and multiplicative `(1 + δ)` wrappers -/

section OptimalWithinWrappers

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H]
  {m : Told H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}

/-- **All-weights finite-margin `CodedOptimalWithin` for `adaptiveCodedSolutionOfTold`:** strictly
finite (`< ⊤`, via `universalCodedMargin_lt_top`) on `P_adm` for every `c : Weights`, dominating
`coupledCodedE2ECombinedFloor` under `CodedCoupledCond`. -/
theorem adaptiveCodedSolutionOfTold_codedOptimalWithin_universal_of_upper (hu0 : 0 ≤ u)
    (adaptTime : ℝ) (hex : ∀ h : H, h = m.sender ∨ ∃ r : Fin R, m.host r = h)
    (U C_lvl : Member m → ℝ) (P_adm : Member m → Prop) [DecidablePred P_adm]
    (hupper : ∀ f, P_adm f → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (world : Ω → World H R), Holds m f P world →
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
        ≤ ENNReal.ofReal (U f)) :
    CodedOptimalWithin m (fun f => CodedCompared m f lookahead c u) lookahead c
      (fun f => if P_adm f then
        ENNReal.ofReal (U f) - universalCodedFloor m f c u (C_lvl f) else ⊤)
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) :=
  codedOptimalWithin_universal_of_upper U C_lvl P_adm
    (fun f _ => adaptiveCodedSolutionOfTold_codedCompared m f lookahead c hu0 adaptTime hex) hupper

/-- Coupled end-to-end `CodedOptimalWithin` specialization for `adaptiveCodedSolutionOfTold`
yielding the `coupledCodedE2ECombinedFloor` margin on `P_adm` under `CodedCoupledCond`. -/
theorem adaptiveCodedSolutionOfTold_codedOptimalWithin_coupledE2E_of_upper (hu0 : 0 ≤ u)
    (adaptTime : ℝ) (hex : ∀ h : H, h = m.sender ∨ ∃ r : Fin R, m.host r = h)
    (U C_lvl : Member m → ℝ) (P_adm : Member m → Prop) [DecidablePred P_adm]
    (hcond : ∀ f, P_adm f → CodedCoupledCond m f c u (C_lvl f))
    (hupper : ∀ f, P_adm f → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (world : Ω → World H R), Holds m f P world →
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
        ≤ ENNReal.ofReal (U f)) :
    CodedOptimalWithin m (fun f => CodedCompared m f lookahead c u) lookahead c
      (fun f => if P_adm f then
        ENNReal.ofReal (U f) - coupledCodedE2ECombinedFloor m f c u (C_lvl f) else ⊤)
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) := by
  have huniv := adaptiveCodedSolutionOfTold_codedOptimalWithin_universal_of_upper hu0 adaptTime hex
    U C_lvl P_adm hupper
  refine ⟨fun f hfin => ?_, fun f Ω _ P world hW Msg' τ hτ => ?_⟩
  · by_cases hp : P_adm f
    · exact adaptiveCodedSolutionOfTold_codedCompared m f lookahead c hu0 adaptTime hex
    · exact absurd (by dsimp only; rw [ite_eq_right hp]) hfin
  · refine (huniv.2 f Ω P world hW Msg' τ hτ).trans (add_le_add le_rfl ?_)
    by_cases hp : P_adm f
    · simp only [hp, ↓reduceIte]
      exact tsub_le_tsub_left (coupledCodedE2ECombinedFloor_le_universalCodedFloor m f c
        (hcond f hp)) _
    · simp only [hp, ↓reduceIte, le_rfl]

end OptimalWithinWrappers

section MultiplicativeWrappers

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
  {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+}
  {c : Weights} {u C_lvl U floor_real δ : ℝ}

/-- All-weights additive margin and multiplicative `(1 + δ)` optimality for
`adaptiveCodedSolutionOfTold` against every `CodedCompared` solution via `universalCodedFloor`. -/
theorem adaptiveCodedSolutionOfTold_multiplicative_of_upper_le (adaptTime : ℝ)
    (hW : Holds m f P world) (hδ : 0 ≤ δ) (hfloor0 : 0 ≤ floor_real)
    (hfloor_le : ENNReal.ofReal floor_real ≤ universalCodedFloor m f c u C_lvl)
    (hU_le : U ≤ (1 + δ) * floor_real)
    (hσ_le : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world
        lookahead c ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - universalCodedFloor m f c u C_lvl ≤ ENNReal.ofReal (δ * floor_real))
      ∧ ∀ (Msg' : Type) (σ' : CodedSolution H R Msg'), CodedCompared m f lookahead c u Msg' σ' →
          (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * σ'.expectedCost P world lookahead c :=
  coded_multiplicative_optimality_of_upper_le hW hδ hfloor0 hfloor_le hU_le hσ_le

/-- Coupled end-to-end additive margin and multiplicative `(1 + δ)` optimality for
`adaptiveCodedSolutionOfTold` from `coupledCodedE2ECombinedFloor` under `CodedCoupledCond`. -/
theorem adaptiveCodedSolutionOfTold_multiplicative_of_coupledE2E (adaptTime : ℝ)
    (hW : Holds m f P world) (hcond : CodedCoupledCond m f c u C_lvl) (hδ : 0 ≤ δ)
    (hfloor0 : 0 ≤ floor_real)
    (hfloor_le : ENNReal.ofReal floor_real ≤ coupledCodedE2ECombinedFloor m f c u C_lvl)
    (hU_le : U ≤ (1 + δ) * floor_real)
    (hσ_le : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world
        lookahead c ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - coupledCodedE2ECombinedFloor m f c u C_lvl
        ≤ ENNReal.ofReal (δ * floor_real))
      ∧ ∀ (Msg' : Type) (σ' : CodedSolution H R Msg'), CodedCompared m f lookahead c u Msg' σ' →
          (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * σ'.expectedCost P world lookahead c :=
  coded_multiplicative_optimality_of_coupledE2E hW hcond hδ hfloor0 hfloor_le hU_le hσ_le

/-- All-weights additive margin and multiplicative `(1 + δ)` comparison of
`adaptiveCodedSolutionOfTold` against every uncoded `Compared` solution. -/
theorem adaptiveCodedSolutionOfTold_vs_uncoded_multiplicative_of_upper_le (adaptTime : ℝ)
    (hW : Holds m f P world) (hδ : 0 ≤ δ) (hfloor0 : 0 ≤ floor_real)
    (hfloor_le : ENNReal.ofReal floor_real ≤ universalUncodedFloor m f c u C_lvl)
    (hU_le : U ≤ (1 + δ) * floor_real)
    (hσ_le : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world
        lookahead c ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - universalUncodedFloor m f c u C_lvl ≤ ENNReal.ofReal (δ * floor_real))
      ∧ ∀ (Msg' : Type) (τ : Solution H R Msg'), Compared m f lookahead c u Msg' τ →
          (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * τ.expectedCost P world lookahead c :=
  codedSolution_vs_uncoded_multiplicative_of_upper_le hW hδ hfloor0 hfloor_le hU_le hσ_le

/-- Coupled end-to-end additive margin and multiplicative `(1 + δ)` comparison of
`adaptiveCodedSolutionOfTold` against every uncoded `Compared` solution under
`UncodedCoupledCond`. -/
theorem adaptiveCodedSolutionOfTold_vs_uncoded_multiplicative_of_coupledE2E (adaptTime : ℝ)
    (hW : Holds m f P world) (hcond : UncodedCoupledCond m f c u C_lvl) (hδ : 0 ≤ δ)
    (hfloor0 : 0 ≤ floor_real)
    (hfloor_le : ENNReal.ofReal floor_real ≤ coupledE2ECombinedFloor m f c u C_lvl)
    (hU_le : U ≤ (1 + δ) * floor_real)
    (hσ_le : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world
        lookahead c ≤ ENNReal.ofReal U) :
    (ENNReal.ofReal U - coupledE2ECombinedFloor m f c u C_lvl ≤ ENNReal.ofReal (δ * floor_real))
      ∧ ∀ (Msg' : Type) (τ : Solution H R Msg'), Compared m f lookahead c u Msg' τ →
          (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
            ≤ ENNReal.ofReal (1 + δ) * τ.expectedCost P world lookahead c :=
  codedSolution_vs_uncoded_multiplicative_of_coupledE2E hW hcond hδ hfloor0 hfloor_le hU_le hσ_le

end MultiplicativeWrappers

/-! ## Section 3 — Direct `expectedCost` strict separations -/

section StrictSeparations

variable {H : Type} {R : ℕ}

/-- Direct `ℝ≥0∞` strict `expectedCost` separation of `adaptiveCodedSolutionOfTold` against any
uncoded `Solution` (Silence, `FixedDelay`, `Controller.combined`, `NoArqLowerBound`, `IsStar`). -/
theorem adaptiveCodedSolutionOfTold_lt_uncoded_of_upper_lt_lower [DecidableEq H]
    {Msg' Ω : Type} [MeasurableSpace Ω] {m : Told H R} {P : Measure Ω} {world : Ω → World H R}
    {lookahead : ℕ+} {c : Weights} {u U L_base : ℝ} (adaptTime : ℝ) {τ : Solution H R Msg'}
    (hU0 : 0 ≤ U) (hlt : U < L_base)
    (hup : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      ≤ ENNReal.ofReal U)
    (hlo : ENNReal.ofReal L_base ≤ τ.expectedCost P world lookahead c) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).expectedCost P world lookahead c
      < τ.expectedCost P world lookahead c :=
  lt_of_le_of_lt hup
    (((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hU0 hlt)).mpr hlt).trans_le hlo)

end StrictSeparations

end Unisono.Solutions.Adaptive
