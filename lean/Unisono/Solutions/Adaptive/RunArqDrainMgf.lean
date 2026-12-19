/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainStep
public import Unisono.Solutions.Adaptive.ChosenMessages

/-!
# Three-Redrawn Jitter Differences, Hölder Stride MGFs, and `MaskInvariant` Coupling

Probability and moment-generating primitives layered on `RunArqDrainStep` and `ChosenMessages` to
assemble tight unconditional ARQ delivery bounds on `adaptiveCodedSolutionOfTold`:

* **Section 1 — Exponential Laplace moments and three-redrawn adjacent differences:**
  - `expMeasure_Ioi_eq`, `expMeasure_lintegral_exp_neg`, `expMeasure_lintegral_mul_exp_neg`:
    exact upper tail and Laplace moments of `expMeasure r`.
  - `exact_tail_exp2_le`: exact upper tail of `X₁ + X₂` (`Gamma(2, r)`).
  - `exact_diff_exp3_masked_le`: uniform upper bound
    `min (1 / 2) ((a^2 / (a^2 - b^2))^2 / 2 * exp (-b * d))` on
    `P {d < c₁(X₁ - Y₁) + c₂(X₂ - Y₂) + c₃(X₃ - Y₃)}` across all eight redraw masks
    `(c₁, c₂, c₃)` whenever `0 < 2 * b ≤ a` and `0 ≤ d`.
  - `stepWeight`, `lintegral_prod_redrawn3_diff_stride_le`: stride-separated product-MGF bound for
    any nondecreasing step weight of the adjacent differences `S₃(u m) - S₃(u (m + 1))` of three
    independent `Redrawn` exponentials, handling no-redraw ticks via a sub-product bound `p_nr`.
* **Section 2 — Variable-set `ChosenMessages`, `K`-fold Hölder, and `MaskInvariant` coupling:**
  - `measure_chosen_sentIn_vary_le`: variable-set `ChosenMessages` independence bound.
  - `lintegral_prod_rpow_inv_le`: `K`-fold Hölder inequality on `ℝ≥0∞`.
  - `lintegral_exp_sum_of_subproduct_le` and `lintegral_exp_sum_stride_holder_le`: exact binomial
    and `K`-fold Hölder stride MGF bounds.
  - `lintegral_set_exp_sum_of_maskInv_vary_le` and `lintegral_set_exp_sum_of_maskInv_bins_le`:
    set-restricted and finite-bin coupling of `MaskInvariant` events/bins with variable-set
    `ChosenMessages` counts.
  - `measure_add_count_gt_le`: summation-by-parts bound on `P {T < X + step * K}` combining an
    exponential tail on `X` with conditional exponential MGFs on `K`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Exponential Laplace Moments & Three-Exponential Adjacent Differences -/

section ExpDiffTails

/-- Exact upper tail of `expMeasure r`: for `0 < r` and `0 ≤ y`,
`expMeasure r (Set.Ioi y) = ofReal (exp (-r * y))`. -/
theorem expMeasure_Ioi_eq {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) :
    expMeasure r (Set.Ioi y) = ENNReal.ofReal (Real.exp (-r * y)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hic : expMeasure r (Set.Iic y) = ENNReal.ofReal (1 - Real.exp (-(r * y))) := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ z in Set.Iic y, exponentialPDF r z = _
    rw [lintegral_exponentialPDF_eq_antiDeriv hr y, ite_eq_left hy]
  have hle : Real.exp (-(r * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hic, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 hle), sub_sub_cancel, neg_mul]

/-- Exact Laplace transform of `expMeasure r` at `b ≥ 0`:
`∫⁻ x, ofReal (exp (-b * x)) ∂(expMeasure r) = ofReal (r / (r + b))`. -/
theorem expMeasure_lintegral_exp_neg {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-b * x)) ∂(expMeasure r)
      = ENNReal.ofReal (r / (r + b)) := by
  have hrb : 0 < r + b := by linarith
  have hm1 : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hm2 : Measurable (gammaPDF 1 (r + b)) := (measurable_gammaPDFReal 1 (r + b)).ennreal_ofReal
  have hmg : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-b * x)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm1 hmg]
  have hpt : ∀ x : ℝ, (gammaPDF 1 r * fun y => ENNReal.ofReal (Real.exp (-b * y))) x
      = ENNReal.ofReal (r / (r + b)) * gammaPDF 1 (r + b) x := fun x => by
    simp only [Pi.mul_apply]
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      have harg : -(r * x) + -b * x = -((r + b) * x) := by ring
      rw [harg]
      field_simp [hrb.ne']
    · have hlt := lt_of_not_ge hx
      rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp_rw [hpt]
  rw [lintegral_const_mul _ hm2, lintegral_gammaPDF_eq_one one_pos hrb, mul_one]

/-- Exact first derivative of the Laplace transform of `expMeasure r` at `b ≥ 0`:
`∫⁻ x, ofReal (x * exp (-b * x)) ∂(expMeasure r) = ofReal (r / (r + b) ^ 2)`. -/
theorem expMeasure_lintegral_mul_exp_neg {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    ∫⁻ x, ENNReal.ofReal (x * Real.exp (-b * x)) ∂(expMeasure r)
      = ENNReal.ofReal (r / (r + b) ^ 2) := by
  have hrb : 0 < r + b := by linarith
  have hm1 : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hm2 : Measurable (gammaPDF 2 (r + b)) := (measurable_gammaPDFReal 2 (r + b)).ennreal_ofReal
  have hmg : Measurable fun x : ℝ => ENNReal.ofReal (x * Real.exp (-b * x)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_id.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm1 hmg]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hpt : ∀ x : ℝ, (gammaPDF 1 r * fun y => ENNReal.ofReal (y * Real.exp (-b * y))) x
      = ENNReal.ofReal (r / (r + b) ^ 2) * gammaPDF 2 (r + b) x := fun x => by
    simp only [Pi.mul_apply]
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [Real.Gamma_one, hG2, div_one, sub_self, Real.rpow_zero, Real.rpow_one,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, mul_one]
      have harg : -(r * x) + -b * x = -((r + b) * x) := by ring
      calc r * Real.exp (-(r * x)) * (x * Real.exp (-b * x))
          = r * x * (Real.exp (-(r * x)) * Real.exp (-b * x)) := by ring
        _ = r * x * Real.exp (-((r + b) * x)) := by rw [← Real.exp_add, harg]
        _ = r / (r + b) ^ 2 * ((r + b) ^ 2 * x * Real.exp (-((r + b) * x))) := by
            field_simp [hrb.ne']
    · have hlt := lt_of_not_ge hx
      rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp_rw [hpt]
  rw [lintegral_const_mul _ hm2, lintegral_gammaPDF_eq_one (by norm_num) hrb, mul_one]

/-- Exact upper tail of `X₁ + X₂` for independent `Exp(r)` variables (`Gamma(2, r)`):
for `0 < r` and `0 ≤ x`, `P {x < X₁ + X₂} ≤ ofReal ((1 + r * x) * exp (-r * x))`. -/
theorem exact_tail_exp2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (h1 : HasLaw X₁ (expMeasure r) P) (h2 : HasLaw X₂ (expMeasure r) P)
    (hind : IndepFun X₁ X₂ P) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x < X₁ ω + X₂ ω} ≤ ENNReal.ofReal ((1 + r * x) * Real.exp (-r * x)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmap : P.map (fun ω => (X₁ ω, X₂ ω)) = (expMeasure r).prod (expMeasure r) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).1 hind,
      h1.map_eq, h2.map_eq]
  have hpre : {ω | x < X₁ ω + X₂ ω}
      = (fun ω => (X₁ ω, X₂ ω)) ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2} := rfl
  have hmSet : MeasurableSet {p : ℝ × ℝ | x < p.1 + p.2} :=
    measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  rw [hpre, ← Measure.map_apply_of_aemeasurable (h1.aemeasurable.prodMk h2.aemeasurable) hmSet,
    hmap, Measure.prod_apply hmSet]
  have hsec : ∀ u : ℝ, expMeasure r (Prod.mk u ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2})
      = if x < u then 1 else ENNReal.ofReal (Real.exp (-r * (x - u))) := fun u => by
    have heq : Prod.mk u ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2} = Set.Ioi (x - u) := by
      ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [heq]
    split_ifs with hu
    · have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (x - u) := fun v hv => by
        simp only [Set.mem_Ioi] at hv ⊢; linarith
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞) = expMeasure r (Set.Ioi 0) := by rw [expMeasure_Ioi_eq hr le_rfl]; simp
        _ ≤ expMeasure r (Set.Ioi (x - u)) := measure_mono hsub
    · exact expMeasure_Ioi_eq hr (by linarith)
  simp_rw [hsec]
  let fI : ℝ → ℝ≥0∞ := fun u => if x < u then 1 else ENNReal.ofReal (Real.exp (-r * (x - u)))
  have hsplit : ∫⁻ u, fI u ∂(expMeasure r)
      = expMeasure r (Set.Ioi x)
        + ∫⁻ u in Set.Iic x, ENNReal.ofReal (Real.exp (-r * (x - u))) ∂(expMeasure r) := by
    rw [← lintegral_add_compl fI (measurableSet_Iic (a := x)), Set.compl_Iic, add_comm]
    congr 1
    · rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (1 : ℝ≥0∞))
          (fun u (hu : x < u) => by dsimp only [fI]; exact ite_eq_left hu),
        setLIntegral_const, one_mul]
    · exact setLIntegral_congr_fun measurableSet_Iic
        (g := fun u => ENNReal.ofReal (Real.exp (-r * (x - u))))
        (fun u (hu : u ≤ x) => by dsimp only [fI]; exact ite_eq_right (not_lt.2 hu))
  change ∫⁻ u, fI u ∂(expMeasure r) ≤ _
  rw [hsplit, expMeasure_Ioi_eq hr hx]
  have hIic : ∫⁻ u in Set.Iic x, ENNReal.ofReal (Real.exp (-r * (x - u))) ∂(expMeasure r)
      ≤ ENNReal.ofReal (r * x * Real.exp (-r * x)) := by
    have hm1 : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
    have hmg : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (-r * (x - u))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.sub measurable_id)))
    rw [expMeasure, gammaMeasure,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hm1 hmg measurableSet_Iic]
    have hpt : ∀ u ∈ Set.Iic x,
        (gammaPDF 1 r * fun v => ENNReal.ofReal (Real.exp (-r * (x - v)))) u
          = Set.indicator (Set.Icc 0 x) (fun _ => ENNReal.ofReal (r * Real.exp (-r * x))) u := by
      intro u hu
      simp only [Pi.mul_apply]
      by_cases hu0 : 0 ≤ u
      · rw [Set.indicator_of_mem (show u ∈ Set.Icc 0 x from ⟨hu0, hu⟩), gammaPDF_of_nonneg hu0,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [Set.indicator_of_notMem (fun (h : u ∈ Set.Icc 0 x) => hu0 h.1),
          gammaPDF_of_neg (lt_of_not_ge hu0), zero_mul]
    calc ∫⁻ u in Set.Iic x, (gammaPDF 1 r * fun v => ENNReal.ofReal (Real.exp (-r * (x - v)))) u
          = ∫⁻ u in Set.Iic x,
              Set.indicator (Set.Icc 0 x) (fun _ => ENNReal.ofReal (r * Real.exp (-r * x))) u :=
            setLIntegral_congr_fun measurableSet_Iic hpt
      _ ≤ ∫⁻ u, Set.indicator (Set.Icc 0 x) (fun _ => ENNReal.ofReal (r * Real.exp (-r * x))) u :=
            setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (r * Real.exp (-r * x)) * volume (Set.Icc 0 x) :=
            lintegral_indicator_const measurableSet_Icc _
      _ = ENNReal.ofReal (r * x * Real.exp (-r * x)) := by
            rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  calc ENNReal.ofReal (Real.exp (-r * x))
        + ∫⁻ u in Set.Iic x, ENNReal.ofReal (Real.exp (-r * (x - u))) ∂(expMeasure r)
      ≤ ENNReal.ofReal (Real.exp (-r * x)) + ENNReal.ofReal (r * x * Real.exp (-r * x)) :=
        add_le_add le_rfl hIic
    _ = ENNReal.ofReal ((1 + r * x) * Real.exp (-r * x)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]; congr 1; ring

/-- Uniform upper bound on the tail of the masked adjacent difference of three independent
exponentials (`X₁, Y₁, X₃, Y₃ ~ Exp(a)`, `X₂, Y₂ ~ Exp(b)` with `0 < 2 * b ≤ a` and `0 ≤ d`):
`min (1 / 2) ((a^2 / (a^2 - b^2))^2 / 2 * exp (-b * d))`. -/
def diffExp3Bound (a b d : ℝ) : ℝ :=
  min (1 / 2) (((a ^ 2 / (a ^ 2 - b ^ 2)) ^ 2 / 2) * Real.exp (-b * d))

theorem diffExp3Bound_nonneg {a b d : ℝ} (hb : 0 < b) (hba : b < a) :
    0 ≤ diffExp3Bound a b d := by
  have h1 : 0 < a ^ 2 - b ^ 2 := by nlinarith
  unfold diffExp3Bound; exact le_min (by norm_num) (by positivity)

private theorem aemeasurable_bool_ite_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : Bool) {f : Ω → ℝ} (hf : AEMeasurable f P) :
    AEMeasurable (fun ω => if c then f ω else 0) P := by
  cases c <;> [exact aemeasurable_const; exact hf]

private theorem measurable_bool_ite_zero {α : Type*} [MeasurableSpace α]
    (c : Bool) {f : α → ℝ} (hf : Measurable f) :
    Measurable fun x => if c then f x else 0 := by
  cases c <;> [exact measurable_const; exact hf]

private theorem ae_nonneg_of_hasLaw_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hZ : HasLaw Z (expMeasure r) P) :
    ∀ᵐ ω ∂P, 0 ≤ Z ω := by
  have h0 := (expMeasure_subExp hr (half_pos hr) (half_lt_self hr)).nonneg
  rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iio] at h0
  rw [ae_iff, show {ω | ¬ 0 ≤ Z ω} = Z ⁻¹' Set.Iio 0 by ext ω; simp]
  exact h0

/-- Symmetry bound: for any two i.i.d. real random variables `U, V` and `0 ≤ d`,
`P {d < U - V} ≤ ofReal (1 / 2)`. -/
private theorem measure_sub_gt_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (heq : P.map U = P.map V) (hind : IndepFun U V P) {d : ℝ} (hd : 0 ≤ d) :
    P {ω | d < U ω - V ω} ≤ ENNReal.ofReal (1 / 2) := by
  have hsub1 : {ω | d < U ω - V ω} ⊆ {ω | 0 < U ω - V ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hsym : P {ω | 0 < U ω - V ω} = P {ω | 0 < V ω - U ω} := by
    have hmap1 : P.map (fun ω => (U ω, V ω)) = (P.map U).prod (P.map V) :=
      (indepFun_iff_map_prod_eq_prod_map_map hU hV).1 hind
    have hmap2 : P.map (fun ω => (V ω, U ω)) = (P.map V).prod (P.map U) :=
      (indepFun_iff_map_prod_eq_prod_map_map hV hU).1 hind.symm
    have hms : MeasurableSet {p : ℝ × ℝ | 0 < p.1 - p.2} :=
      measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)
    have h1 : {ω | 0 < U ω - V ω} = (fun ω => (U ω, V ω)) ⁻¹' {p : ℝ × ℝ | 0 < p.1 - p.2} := rfl
    have h2 : {ω | 0 < V ω - U ω} = (fun ω => (V ω, U ω)) ⁻¹' {p : ℝ × ℝ | 0 < p.1 - p.2} := rfl
    rw [h1, h2, ← Measure.map_apply_of_aemeasurable (hU.prodMk hV) hms,
      ← Measure.map_apply_of_aemeasurable (hV.prodMk hU) hms, hmap1, hmap2, heq]
  have hdisj : Disjoint {ω | 0 < U ω - V ω} {ω | 0 < V ω - U ω} :=
    Set.disjoint_left.2 fun ω h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  have hnm : NullMeasurableSet {ω | 0 < V ω - U ω} P :=
    (hV.sub hU).nullMeasurable (measurableSet_Ioi (a := (0 : ℝ)))
  have hsum : P {ω | 0 < U ω - V ω} + P {ω | 0 < V ω - U ω} ≤ 1 := by
    rw [← measure_union₀ hnm hdisj.aedisjoint]; exact prob_le_one
  rw [← hsym, ← two_mul] at hsum
  have hhalf : P {ω | 0 < U ω - V ω} ≤ ENNReal.ofReal (1 / 2) := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hhalf_eq : ENNReal.ofReal (1 / 2) = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf_eq, ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h2top), mul_comm]
    exact hsum
  exact (measure_mono hsub1).trans hhalf

private theorem map_triple_of_iIndep3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₁ Z₂ Z₃ : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : HasLaw Z₁ (expMeasure a) P) (h2 : HasLaw Z₂ (expMeasure b) P)
    (h3 : HasLaw Z₃ (expMeasure a) P)
    (hind : iIndepFun (fun i : Fin 3 => ![Z₁, Z₂, Z₃] i) P) :
    P.map (fun ω => (Z₁ ω, Z₂ ω, Z₃ ω))
      = (expMeasure a).prod ((expMeasure b).prod (expMeasure a)) := by
  have _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have _ : IsProbabilityMeasure (expMeasure b) := isProbabilityMeasure_expMeasure hb
  have h23 : IndepFun Z₂ Z₃ P := hind.indepFun (by decide : (1 : Fin 3) ≠ 2)
  have h1_23 : IndepFun Z₁ (fun ω => (Z₂ ω, Z₃ ω)) P := by
    have hdisj : Disjoint ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) := by decide
    have hm3 : ∀ i : Fin 3, AEMeasurable (![Z₁, Z₂, Z₃] i) P := fun i => by
      fin_cases i
      · exact h1.aemeasurable
      · exact h2.aemeasurable
      · exact h3.aemeasurable
    let g3 : Fin 3 → Ω → ℝ := fun i => (hm3 i).mk _
    have hind_mk : iIndepFun g3 P := hind.congr fun i => (hm3 i).ae_eq_mk
    have hraw := hind_mk.indepFun_finset ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) hdisj
      fun i => (hm3 i).measurable_mk
    have hm_f : Measurable fun p : ({0} : Finset (Fin 3)) → ℝ => p ⟨0, by decide⟩ :=
      measurable_pi_apply _
    have hm_g : Measurable fun p : ({1, 2} : Finset (Fin 3)) → ℝ =>
        (p ⟨1, by decide⟩, p ⟨2, by decide⟩) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hcomp := hraw.comp hm_f hm_g
    refine hcomp.congr (hm3 0).ae_eq_mk.symm ?_
    filter_upwards [(hm3 1).ae_eq_mk, (hm3 2).ae_eq_mk] with ω h2' h3'
    exact Prod.ext h2'.symm h3'.symm
  rw [(indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable
        (h2.aemeasurable.prodMk h3.aemeasurable)).1 h1_23,
    (indepFun_iff_map_prod_eq_prod_map_map h2.aemeasurable h3.aemeasurable).1 h23,
    h1.map_eq, h2.map_eq, h3.map_eq]

private theorem exact_diff_exp3_masked_c2_true {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → ℝ} {a b d : ℝ}
    (hb : 0 < b) (hba : b < a) (hd : 0 ≤ d)
    (hX1 : HasLaw X₁ (expMeasure a) P) (hX2 : HasLaw X₂ (expMeasure b) P)
    (hX3 : HasLaw X₃ (expMeasure a) P)
    (hY1 : HasLaw Y₁ (expMeasure a) P) (hY2 : HasLaw Y₂ (expMeasure b) P)
    (hY3 : HasLaw Y₃ (expMeasure a) P)
    (hindX : iIndepFun (fun i : Fin 3 => ![X₁, X₂, X₃] i) P)
    (hindY : iIndepFun (fun i : Fin 3 => ![Y₁, Y₂, Y₃] i) P)
    (c₁ c₃ : Bool) :
    let SX : Ω → ℝ := fun ω => (if c₁ then X₁ ω else 0) + X₂ ω + (if c₃ then X₃ ω else 0)
    let SY : Ω → ℝ := fun ω => (if c₁ then Y₁ ω else 0) + Y₂ ω + (if c₃ then Y₃ ω else 0)
    ∫⁻ y, (P.map SX) (Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2}) ∂(P.map SY)
      ≤ ENNReal.ofReal (((a ^ 2 / (a ^ 2 - b ^ 2)) ^ 2 / 2) * Real.exp (-b * d)) := by
  intro SX SY
  have ha : 0 < a := by linarith
  have hab : 0 < a + b := by linarith
  have _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have _ : IsProbabilityMeasure (expMeasure b) := isProbabilityMeasure_expMeasure hb
  have hSX_aem : AEMeasurable SX P :=
    ((aemeasurable_bool_ite_zero c₁ hX1.aemeasurable).add hX2.aemeasurable).add
      (aemeasurable_bool_ite_zero c₃ hX3.aemeasurable)
  have hSY_aem : AEMeasurable SY P :=
    ((aemeasurable_bool_ite_zero c₁ hY1.aemeasurable).add hY2.aemeasurable).add
      (aemeasurable_bool_ite_zero c₃ hY3.aemeasurable)
  have _ : IsProbabilityMeasure (P.map SX) :=
    (Measure.isProbabilityMeasure_map_iff hSX_aem).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map SY) :=
    (Measure.isProbabilityMeasure_map_iff hSY_aem).mpr inferInstance
  have hbase_ge : 1 ≤ a ^ 2 / (a ^ 2 - b ^ 2) := by
    rw [one_le_div (by nlinarith : 0 < a ^ 2 - b ^ 2)]; nlinarith
  set n_a : ℕ := (if c₁ then 1 else 0) + (if c₃ then 1 else 0)
  have hSX_tail : ∀ {x : ℝ}, 0 ≤ x →
      P {ω | x < SX ω} ≤ ENNReal.ofReal ((a / (a - b)) ^ n_a * Real.exp (-b * x)) := by
    intro x hx
    let U : Ω → ℝ := fun ω => (if c₁ then X₁ ω else 0) + (if c₃ then X₃ ω else 0)
    have hU_aem : AEMeasurable U P :=
      (aemeasurable_bool_ite_zero c₁ hX1.aemeasurable).add
        (aemeasurable_bool_ite_zero c₃ hX3.aemeasurable)
    have hindUX2 : IndepFun U X₂ P := by
      have hdisj : Disjoint ({0, 2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) := by decide
      have hm3 : ∀ i : Fin 3, AEMeasurable (![X₁, X₂, X₃] i) P := fun i => by
        fin_cases i
        · exact hX1.aemeasurable
        · exact hX2.aemeasurable
        · exact hX3.aemeasurable
      let g3 : Fin 3 → Ω → ℝ := fun i => (hm3 i).mk _
      have hind_mk : iIndepFun g3 P := hindX.congr fun i => (hm3 i).ae_eq_mk
      have hraw := hind_mk.indepFun_finset ({0, 2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) hdisj
        fun i => (hm3 i).measurable_mk
      have hm_f : Measurable fun p : ({0, 2} : Finset (Fin 3)) → ℝ =>
          (if c₁ then p ⟨0, by decide⟩ else 0) + (if c₃ then p ⟨2, by decide⟩ else 0) :=
        (measurable_bool_ite_zero c₁ (measurable_pi_apply _)).add
          (measurable_bool_ite_zero c₃ (measurable_pi_apply _))
      have hm_g : Measurable fun p : ({1} : Finset (Fin 3)) → ℝ => p ⟨1, by decide⟩ :=
        measurable_pi_apply _
      have hcomp := hraw.comp hm_f hm_g
      refine hcomp.congr ?_ (hm3 1).ae_eq_mk.symm
      filter_upwards [(hm3 0).ae_eq_mk, (hm3 2).ae_eq_mk] with ω h1 h3
      have h1' : X₁ ω = g3 0 ω := h1
      have h3' : X₃ ω = g3 2 ω := h3
      change (if c₁ then g3 0 ω else 0) + (if c₃ then g3 2 ω else 0) = U ω
      dsimp only [U]; rw [← h1', ← h3']
    have _ : IsProbabilityMeasure (P.map U) :=
      (Measure.isProbabilityMeasure_map_iff hU_aem).mpr inferInstance
    have hp1 : {ω | x < SX ω} = (fun ω => (U ω, X₂ ω)) ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SX, U]
      constructor <;> intro h <;> linarith
    have hmS : MeasurableSet {p : ℝ × ℝ | x < p.1 + p.2} :=
      measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
    rw [hp1, ← Measure.map_apply_of_aemeasurable (hU_aem.prodMk hX2.aemeasurable) hmS,
      (indepFun_iff_map_prod_eq_prod_map_map hU_aem hX2.aemeasurable).1 hindUX2,
      Measure.prod_apply hmS, hX2.map_eq]
    have hsecU : ∀ u : ℝ, expMeasure b (Prod.mk u ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2})
        ≤ ENNReal.ofReal (Real.exp (-b * x)) * ENNReal.ofReal (Real.exp (b * u)) := fun u => by
      have heq : Prod.mk u ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2} = Set.Ioi (x - u) := by
        ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      rw [heq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -b * x + b * u = -b * (x - u) by ring]
      by_cases hxu : x ≤ u
      · refine prob_le_one.trans ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
      · exact (expMeasure_Ioi_eq hb (by linarith)).le
    have hm_exp : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (b * z)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    have hU_mgf : ∫⁻ u, ENNReal.ofReal (Real.exp (b * u)) ∂(P.map U)
        ≤ ENNReal.ofReal ((a / (a - b)) ^ n_a) := by
      rw [lintegral_map' hm_exp.aemeasurable hU_aem]
      have hmul : (fun ω => ENNReal.ofReal (Real.exp (b * U ω)))
          = fun ω => ENNReal.ofReal (Real.exp (b * (if c₁ then X₁ ω else 0)))
              * ENNReal.ofReal (Real.exp (b * (if c₃ then X₃ ω else 0))) := by
        funext ω; dsimp only [U]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      rw [hmul]
      have h13 := hindX.indepFun (by decide : (0 : Fin 3) ≠ 2)
      let g₁ : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (b * (if c₁ then z else 0)))
      let g₃ : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (b * (if c₃ then z else 0)))
      have hmg₁ : Measurable g₁ := hm_exp.comp (measurable_bool_ite_zero c₁ measurable_id)
      have hmg₃ : Measurable g₃ := hm_exp.comp (measurable_bool_ite_zero c₃ measurable_id)
      have hmap13 : P.map (fun ω => (X₁ ω, X₃ ω)) = (expMeasure a).prod (expMeasure a) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hX1.aemeasurable hX3.aemeasurable).1 h13,
          hX1.map_eq, hX3.map_eq]
      have hprod_int : ∫⁻ ω, g₁ (X₁ ω) * g₃ (X₃ ω) ∂P
          = (∫⁻ z, g₁ z ∂expMeasure a) * (∫⁻ z, g₃ z ∂expMeasure a) := by
        have hm13 : Measurable fun p : ℝ × ℝ => g₁ p.1 * g₃ p.2 :=
          (hmg₁.comp measurable_fst).mul (hmg₃.comp measurable_snd)
        have h1 : ∫⁻ ω, g₁ (X₁ ω) * g₃ (X₃ ω) ∂P
            = ∫⁻ p, g₁ p.1 * g₃ p.2 ∂(P.map (fun ω => (X₁ ω, X₃ ω))) :=
          (lintegral_map' hm13.aemeasurable (hX1.aemeasurable.prodMk hX3.aemeasurable)).symm
        rw [h1, hmap13, lintegral_prod_mul hmg₁.aemeasurable hmg₃.aemeasurable]
      change ∫⁻ ω, g₁ (X₁ ω) * g₃ (X₃ ω) ∂P ≤ _
      rw [hprod_int]
      have hsub := expMeasure_subExp ha hb hba
      have hfac : ∀ (c : Bool),
          ∫⁻ z, ENNReal.ofReal (Real.exp (b * (if c then z else 0))) ∂expMeasure a
            ≤ ENNReal.ofReal ((a / (a - b)) ^ (if c then 1 else 0)) := fun c => by
        cases c with
        | false => simp
        | true => simpa using hsub.lintegral_exp_le
      calc _ ≤ ENNReal.ofReal ((a / (a - b)) ^ (if c₁ then 1 else 0))
              * ENNReal.ofReal ((a / (a - b)) ^ (if c₃ then 1 else 0)) :=
            mul_le_mul' (hfac c₁) (hfac c₃)
        _ = ENNReal.ofReal ((a / (a - b)) ^ n_a) := by
            rw [pow_add, ← ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ u, expMeasure b (Prod.mk u ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2}) ∂(P.map U)
        ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (-b * x))
            * ENNReal.ofReal (Real.exp (b * u)) ∂(P.map U) := lintegral_mono hsecU
      _ = ENNReal.ofReal (Real.exp (-b * x))
            * ∫⁻ u, ENNReal.ofReal (Real.exp (b * u)) ∂(P.map U) :=
          lintegral_const_mul _ hm_exp
      _ ≤ ENNReal.ofReal (Real.exp (-b * x)) * ENNReal.ofReal ((a / (a - b)) ^ n_a) :=
          mul_le_mul_right hU_mgf _
      _ = ENNReal.ofReal ((a / (a - b)) ^ n_a * Real.exp (-b * x)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have hY_lap : ∫⁻ y, ENNReal.ofReal (Real.exp (-b * y)) ∂(P.map SY)
      = ENNReal.ofReal ((a / (a + b)) ^ n_a * (1 / 2)) := by
    have hm_n : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-b * z)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    let f1 : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-b * (if c₁ then z else 0)))
    let f2 : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-b * z))
    let f3 : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-b * (if c₃ then z else 0)))
    have hmf1 : Measurable f1 :=
      hm_n.comp (measurable_bool_ite_zero c₁ measurable_id)
    have hmf3 : Measurable f3 :=
      hm_n.comp (measurable_bool_ite_zero c₃ measurable_id)
    rw [lintegral_map' hm_n.aemeasurable hSY_aem]
    have hprod : (fun ω => ENNReal.ofReal (Real.exp (-b * SY ω)))
        = (fun p : ℝ × ℝ × ℝ => f1 p.1 * (f2 p.2.1 * f3 p.2.2))
            ∘ fun ω => (Y₁ ω, Y₂ ω, Y₃ ω) := by
      funext ω; dsimp only [SY, f1, f2, f3, Function.comp_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hm23 : Measurable fun p : ℝ × ℝ => f2 p.1 * f3 p.2 :=
      (hm_n.comp measurable_fst).mul (hmf3.comp measurable_snd)
    have hm123 : Measurable fun p : ℝ × ℝ × ℝ => f1 p.1 * (f2 p.2.1 * f3 p.2.2) :=
      (hmf1.comp measurable_fst).mul (hm23.comp measurable_snd)
    have hmap_int : ∫⁻ ω, ENNReal.ofReal (Real.exp (-b * SY ω)) ∂P
        = ∫⁻ p, f1 p.1 * (f2 p.2.1 * f3 p.2.2) ∂(P.map (fun ω => (Y₁ ω, Y₂ ω, Y₃ ω))) := by
      rw [lintegral_map' hm123.aemeasurable
        (hY1.aemeasurable.prodMk (hY2.aemeasurable.prodMk hY3.aemeasurable))]
      exact lintegral_congr fun ω => congrFun hprod ω
    rw [hmap_int, map_triple_of_iIndep3 ha hb hY1 hY2 hY3 hindY,
      lintegral_prod_mul hmf1.aemeasurable hm23.aemeasurable,
      lintegral_prod_mul hm_n.aemeasurable hmf3.aemeasurable]
    have hfac_a : ∀ (c : Bool),
        ∫⁻ z, ENNReal.ofReal (Real.exp (-b * (if c then z else 0))) ∂expMeasure a
          = ENNReal.ofReal ((a / (a + b)) ^ (if c then 1 else 0)) := fun c => by
      cases c with
      | false => simp
      | true => simpa using expMeasure_lintegral_exp_neg ha hb.le
    have hfac_b : ∫⁻ z, f2 z ∂expMeasure b = ENNReal.ofReal (1 / 2) := by
      dsimp only [f2]; rw [expMeasure_lintegral_exp_neg hb hb.le]
      congr 1; field_simp [hb.ne']; ring
    rw [hfac_a c₁, hfac_b, hfac_a c₃, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [n_a]; cases c₁ <;> cases c₃ <;> simp <;> ring
  have hY_nn : ∀ᵐ ω ∂P, 0 ≤ SY ω := by
    filter_upwards [ae_nonneg_of_hasLaw_exp ha hY1, ae_nonneg_of_hasLaw_exp hb hY2,
      ae_nonneg_of_hasLaw_exp ha hY3] with ω h1 h2 h3
    dsimp only [SY]; split_ifs <;> linarith
  have hsec : ∀ᵐ y ∂(P.map SY),
      (P.map SX) (Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2})
        ≤ ENNReal.ofReal ((a / (a - b)) ^ n_a * Real.exp (-b * d))
            * ENNReal.ofReal (Real.exp (-b * y)) := by
    filter_upwards [(ae_map_iff hSY_aem measurableSet_Ici).2 hY_nn] with y hy
    have heq : Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2} = Set.Ioi (d + y) := by
      ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
    rw [heq, Measure.map_apply_of_aemeasurable hSX_aem measurableSet_Ioi]
    refine (hSX_tail (by linarith)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc ∫⁻ y, (P.map SX) (Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2}) ∂(P.map SY)
      ≤ ∫⁻ y, ENNReal.ofReal ((a / (a - b)) ^ n_a * Real.exp (-b * d))
          * ENNReal.ofReal (Real.exp (-b * y)) ∂(P.map SY) := lintegral_mono_ae hsec
    _ = ENNReal.ofReal ((a / (a - b)) ^ n_a * Real.exp (-b * d))
          * ∫⁻ y, ENNReal.ofReal (Real.exp (-b * y)) ∂(P.map SY) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
    _ = ENNReal.ofReal (((a ^ 2 / (a ^ 2 - b ^ 2)) ^ n_a / 2) * Real.exp (-b * d)) := by
        rw [hY_lap, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hrat : (a / (a - b)) * (a / (a + b)) = a ^ 2 / (a ^ 2 - b ^ 2) := by
          field_simp [(sub_pos.2 hba).ne', hab.ne', (show a ^ 2 - b ^ 2 ≠ 0 by nlinarith)]; ring
        rw [← hrat, mul_pow]; ring
    _ ≤ ENNReal.ofReal (((a ^ 2 / (a ^ 2 - b ^ 2)) ^ 2 / 2) * Real.exp (-b * d)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        have hna_le : n_a ≤ 2 := by dsimp only [n_a]; cases c₁ <;> cases c₃ <;> decide
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hbase_ge hna_le) (by norm_num)

private theorem exact_diff_exp3_masked_c2_false {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → ℝ} {a b d : ℝ}
    (hb : 0 < b) (h2ba : 2 * b ≤ a) (hd : 0 ≤ d)
    (hX1 : HasLaw X₁ (expMeasure a) P) (hX3 : HasLaw X₃ (expMeasure a) P)
    (hY1 : HasLaw Y₁ (expMeasure a) P) (hY3 : HasLaw Y₃ (expMeasure a) P)
    (hindX : iIndepFun (fun i : Fin 3 => ![X₁, X₂, X₃] i) P)
    (hindY : iIndepFun (fun i : Fin 3 => ![Y₁, Y₂, Y₃] i) P)
    (c₁ c₃ : Bool) :
    let SX : Ω → ℝ := fun ω => (if c₁ then X₁ ω else 0) + 0 + (if c₃ then X₃ ω else 0)
    let SY : Ω → ℝ := fun ω => (if c₁ then Y₁ ω else 0) + 0 + (if c₃ then Y₃ ω else 0)
    ∫⁻ y, (P.map SX) (Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2}) ∂(P.map SY)
      ≤ ENNReal.ofReal (((a ^ 2 / (a ^ 2 - b ^ 2)) ^ 2 / 2) * Real.exp (-b * d)) := by
  intro SX SY
  have hba : b < a := by linarith
  have ha : 0 < a := by linarith
  have _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have hSX_aem : AEMeasurable SX P :=
    ((aemeasurable_bool_ite_zero c₁ hX1.aemeasurable).add aemeasurable_const).add
      (aemeasurable_bool_ite_zero c₃ hX3.aemeasurable)
  have hSY_aem : AEMeasurable SY P :=
    ((aemeasurable_bool_ite_zero c₁ hY1.aemeasurable).add aemeasurable_const).add
      (aemeasurable_bool_ite_zero c₃ hY3.aemeasurable)
  have hbase_ge : 1 ≤ a ^ 2 / (a ^ 2 - b ^ 2) := by
    rw [one_le_div (by nlinarith : 0 < a ^ 2 - b ^ 2)]; nlinarith
  have hpow2_ge : (1 : ℝ) ≤ (a ^ 2 / (a ^ 2 - b ^ 2)) ^ 2 := one_le_pow₀ hbase_ge
  have hY_nn : ∀ᵐ ω ∂P, 0 ≤ SY ω := by
    filter_upwards [ae_nonneg_of_hasLaw_exp ha hY1, ae_nonneg_of_hasLaw_exp ha hY3] with ω h1 h3
    dsimp only [SY]; split_ifs <;> linarith
  have h13 : IndepFun X₁ X₃ P := hindX.indepFun (by decide : (0 : Fin 3) ≠ 2)
  have hSX_tail_a : ∀ {x : ℝ}, 0 ≤ x →
      P {ω | x < SX ω}
        ≤ ENNReal.ofReal (if c₁ || c₃ then (if c₁ && c₃ then 1 + a * x else 1)
            * Real.exp (-a * x) else 0) := by
    intro x hx
    cases c₁ <;> cases c₃
    · simp only [SX, Bool.false_eq_true, ↓reduceIte, add_zero, Bool.false_or]
      have hempty : {ω : Ω | x < (0 : ℝ)} = ∅ := Set.eq_empty_of_forall_notMem fun _ h => by
        simp only [Set.mem_ofPred_eq] at h; linarith
      rw [hempty, measure_empty]; simp
    · simp only [SX, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, Bool.false_or,
        Bool.false_and, one_mul]
      change P (X₃ ⁻¹' Set.Ioi x) ≤ _
      rw [← Measure.map_apply_of_aemeasurable hX3.aemeasurable measurableSet_Ioi, hX3.map_eq,
        expMeasure_Ioi_eq ha hx]
    · simp only [SX, Bool.false_eq_true, ↓reduceIte, add_zero, Bool.true_or, Bool.and_false,
        one_mul]
      change P (X₁ ⁻¹' Set.Ioi x) ≤ _
      rw [← Measure.map_apply_of_aemeasurable hX1.aemeasurable measurableSet_Ioi, hX1.map_eq,
        expMeasure_Ioi_eq ha hx]
    · simp only [SX, ↓reduceIte, add_zero, Bool.true_or, Bool.and_true]
      exact exact_tail_exp2_le ha hX1 hX3 h13 hx
  have hsec : ∀ᵐ y ∂(P.map SY),
      (P.map SX) (Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2})
        ≤ ENNReal.ofReal (if c₁ || c₃ then
            ((if c₁ && c₃ then 1 + a * d + a * y else 1) * Real.exp (-a * d))
              * Real.exp (-a * y) else 0) := by
    filter_upwards [(ae_map_iff hSY_aem measurableSet_Ici).2 hY_nn] with y hy
    have heq : Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2} = Set.Ioi (d + y) := by
      ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
    rw [heq, Measure.map_apply_of_aemeasurable hSX_aem measurableSet_Ioi]
    refine (hSX_tail_a (by linarith)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hexp : Real.exp (-a * (d + y)) = Real.exp (-a * d) * Real.exp (-a * y) := by
      rw [← Real.exp_add]; congr 1; ring
    cases c₁ <;> cases c₃
    · simp
    · simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, hexp]
    · simp only [Bool.true_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul, hexp]
    · simp only [Bool.true_or, Bool.and_true, ↓reduceIte, hexp]; ring
  have hsingle : ∀ (Z : Ω → ℝ), HasLaw Z (expMeasure a) P → SY = Z →
      (∀ᵐ y ∂(P.map SY), (P.map SX) (Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2})
        ≤ ENNReal.ofReal (Real.exp (-a * d) * Real.exp (-a * y))) →
      ∫⁻ y, (P.map SX) (Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2}) ∂(P.map SY)
        ≤ ENNReal.ofReal (((a ^ 2 / (a ^ 2 - b ^ 2)) ^ 2 / 2) * Real.exp (-b * d)) := by
    intro Z hZ hSY_eq hs1
    have hlap : ∫⁻ y, ENNReal.ofReal (Real.exp (-a * y)) ∂(P.map SY) = ENNReal.ofReal (1 / 2) := by
      rw [hSY_eq, hZ.map_eq, expMeasure_lintegral_exp_neg ha ha.le]
      congr 1; field_simp [ha.ne']; ring
    have hme : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-a * y)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    calc ∫⁻ y, (P.map SX) (Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2}) ∂(P.map SY)
        ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-a * d)) * ENNReal.ofReal (Real.exp (-a * y))
            ∂(P.map SY) :=
          lintegral_mono_ae (hs1.mono fun y hy =>
            hy.trans_eq (ENNReal.ofReal_mul (Real.exp_pos _).le))
      _ = ENNReal.ofReal (Real.exp (-a * d)) * ENNReal.ofReal (1 / 2) := by
          rw [lintegral_const_mul _ hme, hlap]
      _ = ENNReal.ofReal ((1 / 2) * Real.exp (-a * d)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      _ ≤ ENNReal.ofReal (((a ^ 2 / (a ^ 2 - b ^ 2)) ^ 2 / 2) * Real.exp (-b * d)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul (by linarith)
            (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity))
  cases c₁ <;> cases c₃
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_zero] at hsec
    exact (lintegral_mono_ae hsec).trans (by rw [lintegral_zero]; exact bot_le)
  · simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul] at hsec
    exact hsingle Y₃ hY3 (by funext ω; simp [SY]) hsec
  · simp only [Bool.true_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul] at hsec
    exact hsingle Y₁ hY1 (by funext ω; simp [SY]) hsec
  · simp only [Bool.true_or, Bool.and_true, ↓reduceIte] at hsec
    have hSY_eq : SY = fun ω => Y₁ ω + Y₃ ω := by funext ω; simp [SY]
    have h13Y : IndepFun Y₁ Y₃ P := hindY.indepFun (by decide : (0 : Fin 3) ≠ 2)
    have hmap13Y : P.map (fun ω => (Y₁ ω, Y₃ ω)) = (expMeasure a).prod (expMeasure a) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hY1.aemeasurable hY3.aemeasurable).1 h13Y,
        hY1.map_eq, hY3.map_eq]
    have hm_na : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-a * z)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    have hm_mna : Measurable fun z : ℝ => ENNReal.ofReal (z * Real.exp (-a * z)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
    have hE_e : ∫⁻ z, ENNReal.ofReal (Real.exp (-a * z)) ∂expMeasure a
        = ENNReal.ofReal (1 / 2) := by
      rw [expMeasure_lintegral_exp_neg ha ha.le]; congr 1; field_simp [ha.ne']; ring
    have hE_m : ∫⁻ z, ENNReal.ofReal (z * Real.exp (-a * z)) ∂expMeasure a
        = ENNReal.ofReal (1 / (4 * a)) := by
      rw [expMeasure_lintegral_mul_exp_neg ha ha.le]; congr 1; field_simp [ha.ne']; ring
    have hE_SY : ∫⁻ y, ENNReal.ofReal ((1 + a * d + a * y) * Real.exp (-a * y)) ∂(P.map SY)
        = ENNReal.ofReal ((2 + a * d) / 4) := by
      have hm_lin : Measurable fun y : ℝ =>
          ENNReal.ofReal ((1 + a * d + a * y) * Real.exp (-a * y)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_const.add (measurable_const.mul measurable_id)).mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      rw [lintegral_map' hm_lin.aemeasurable hSY_aem]
      have hdec : ∀ᵐ ω ∂P,
          ENNReal.ofReal ((1 + a * d + a * SY ω) * Real.exp (-a * SY ω))
            = ENNReal.ofReal (1 + a * d)
                * (ENNReal.ofReal (Real.exp (-a * Y₁ ω)) * ENNReal.ofReal (Real.exp (-a * Y₃ ω)))
              + ENNReal.ofReal a
                * (ENNReal.ofReal (Y₁ ω * Real.exp (-a * Y₁ ω))
                    * ENNReal.ofReal (Real.exp (-a * Y₃ ω)))
              + ENNReal.ofReal a
                * (ENNReal.ofReal (Real.exp (-a * Y₁ ω))
                    * ENNReal.ofReal (Y₃ ω * Real.exp (-a * Y₃ ω))) := by
        filter_upwards [ae_nonneg_of_hasLaw_exp ha hY1, ae_nonneg_of_hasLaw_exp ha hY3] with ω h1 h3
        rw [hSY_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have hexp : Real.exp (-a * (Y₁ ω + Y₃ ω))
            = Real.exp (-a * Y₁ ω) * Real.exp (-a * Y₃ ω) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      have hprod_eval : ∀ (f g : ℝ → ℝ≥0∞), Measurable f → Measurable g →
          ∫⁻ ω, f (Y₁ ω) * g (Y₃ ω) ∂P
            = (∫⁻ z, f z ∂expMeasure a) * (∫⁻ z, g z ∂expMeasure a) := fun f g hmf hmg => by
        have hmfg : Measurable fun p : ℝ × ℝ => f p.1 * g p.2 :=
          (hmf.comp measurable_fst).mul (hmg.comp measurable_snd)
        have h1 : ∫⁻ ω, f (Y₁ ω) * g (Y₃ ω) ∂P
            = ∫⁻ p, f p.1 * g p.2 ∂(P.map (fun ω => (Y₁ ω, Y₃ ω))) :=
          (lintegral_map' hmfg.aemeasurable (hY1.aemeasurable.prodMk hY3.aemeasurable)).symm
        rw [h1, hmap13Y, lintegral_prod_mul hmf.aemeasurable hmg.aemeasurable]
      rw [lintegral_congr_ae hdec]
      have haeA : AEMeasurable (fun ω => ENNReal.ofReal (1 + a * d)
          * (ENNReal.ofReal (Real.exp (-a * Y₁ ω)) * ENNReal.ofReal (Real.exp (-a * Y₃ ω)))) P :=
        aemeasurable_const.mul ((hm_na.comp_aemeasurable hY1.aemeasurable).mul
          (hm_na.comp_aemeasurable hY3.aemeasurable))
      have haeB : AEMeasurable (fun ω => ENNReal.ofReal a
          * (ENNReal.ofReal (Y₁ ω * Real.exp (-a * Y₁ ω))
              * ENNReal.ofReal (Real.exp (-a * Y₃ ω)))) P :=
        aemeasurable_const.mul ((hm_mna.comp_aemeasurable hY1.aemeasurable).mul
          (hm_na.comp_aemeasurable hY3.aemeasurable))
      have haeAB : AEMeasurable (fun ω =>
          ENNReal.ofReal (1 + a * d)
            * (ENNReal.ofReal (Real.exp (-a * Y₁ ω)) * ENNReal.ofReal (Real.exp (-a * Y₃ ω)))
          + ENNReal.ofReal a
            * (ENNReal.ofReal (Y₁ ω * Real.exp (-a * Y₁ ω))
                * ENNReal.ofReal (Real.exp (-a * Y₃ ω)))) P := haeA.add haeB
      have hae1 : AEMeasurable (fun ω =>
          ENNReal.ofReal (Real.exp (-a * Y₁ ω)) * ENNReal.ofReal (Real.exp (-a * Y₃ ω))) P :=
        (hm_na.comp_aemeasurable hY1.aemeasurable).mul (hm_na.comp_aemeasurable hY3.aemeasurable)
      have hae2 : AEMeasurable (fun ω =>
          ENNReal.ofReal (Y₁ ω * Real.exp (-a * Y₁ ω))
            * ENNReal.ofReal (Real.exp (-a * Y₃ ω))) P :=
        (hm_mna.comp_aemeasurable hY1.aemeasurable).mul (hm_na.comp_aemeasurable hY3.aemeasurable)
      have hae3 : AEMeasurable (fun ω =>
          ENNReal.ofReal (Real.exp (-a * Y₁ ω))
            * ENNReal.ofReal (Y₃ ω * Real.exp (-a * Y₃ ω))) P :=
        (hm_na.comp_aemeasurable hY1.aemeasurable).mul (hm_mna.comp_aemeasurable hY3.aemeasurable)
      rw [lintegral_add_left' haeAB, lintegral_add_left' haeA,
        lintegral_const_mul'' _ hae1, lintegral_const_mul'' _ hae2, lintegral_const_mul'' _ hae3,
        hprod_eval _ _ hm_na hm_na, hprod_eval _ _ hm_mna hm_na, hprod_eval _ _ hm_na hm_mna,
        hE_e, hE_m]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + a * d),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (4 * a)),
        ← ENNReal.ofReal_mul ha.le,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_mul ha.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp [ha.ne']; ring
    have hm_lin : Measurable fun y : ℝ =>
        ENNReal.ofReal ((1 + a * d + a * y) * Real.exp (-a * y)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.add (measurable_const.mul measurable_id)).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
    calc ∫⁻ y, (P.map SX) (Prod.mk y ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2}) ∂(P.map SY)
        ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-a * d))
            * ENNReal.ofReal ((1 + a * d + a * y) * Real.exp (-a * y)) ∂(P.map SY) := by
          refine lintegral_mono_ae ((hsec.and ((ae_map_iff hSY_aem measurableSet_Ici).2 hY_nn)).mono
            fun y ⟨hy1, hy0⟩ => hy1.trans_eq ?_)
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
      _ = ENNReal.ofReal (Real.exp (-a * d)) * ENNReal.ofReal ((2 + a * d) / 4) := by
          rw [lintegral_const_mul _ hm_lin, hE_SY]
      _ = ENNReal.ofReal (((2 + a * d) / 4) * Real.exp (-a * d)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      _ ≤ ENNReal.ofReal (((a ^ 2 / (a ^ 2 - b ^ 2)) ^ 2 / 2) * Real.exp (-b * d)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hlin : (2 + a * d) / 4 ≤ (1 / 2) * Real.exp ((a - b) * d) := by
            have h1 : 1 + (a / 2) * d ≤ Real.exp ((a / 2) * d) := by
              linarith [Real.add_one_le_exp ((a / 2) * d)]
            have h2 : Real.exp ((a / 2) * d) ≤ Real.exp ((a - b) * d) :=
              Real.exp_le_exp.2 (by nlinarith)
            linarith
          have h3 : ((2 + a * d) / 4) * Real.exp (-a * d) ≤ (1 / 2) * Real.exp (-b * d) := by
            calc ((2 + a * d) / 4) * Real.exp (-a * d)
                ≤ ((1 / 2) * Real.exp ((a - b) * d)) * Real.exp (-a * d) :=
                  mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
              _ = (1 / 2) * Real.exp (-b * d) := by
                  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- **Uniform masked three-exponential adjacent-difference bound (`exact_diff_exp3_masked_le`):**
for six mutually independent exponentials `X₁, Y₁, X₃, Y₃ ~ Exp(a)` and `X₂, Y₂ ~ Exp(b)` with
`0 < b`, `2 * b ≤ a`, and `0 ≤ d`, every redraw mask `(c₁, c₂, c₃) : Bool × Bool × Bool` satisfies
`P {d < c₁(X₁-Y₁) + c₂(X₂-Y₂) + c₃(X₃-Y₃)} ≤ ofReal (diffExp3Bound a b d)`. -/
theorem exact_diff_exp3_masked_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → ℝ} {a b : ℝ}
    (hb : 0 < b) (h2ba : 2 * b ≤ a)
    (hX1 : HasLaw X₁ (expMeasure a) P) (hX2 : HasLaw X₂ (expMeasure b) P)
    (hX3 : HasLaw X₃ (expMeasure a) P)
    (hY1 : HasLaw Y₁ (expMeasure a) P) (hY2 : HasLaw Y₂ (expMeasure b) P)
    (hY3 : HasLaw Y₃ (expMeasure a) P)
    (hind : iIndepFun (fun i : Fin 6 => ![X₁, X₂, X₃, Y₁, Y₂, Y₃] i) P)
    (c₁ c₂ c₃ : Bool) {d : ℝ} (hd : 0 ≤ d) :
    P {ω | d < (if c₁ then X₁ ω - Y₁ ω else 0) + (if c₂ then X₂ ω - Y₂ ω else 0)
        + (if c₃ then X₃ ω - Y₃ ω else 0)}
      ≤ ENNReal.ofReal (diffExp3Bound a b d) := by
  have hba : b < a := by linarith
  have ha : 0 < a := by linarith
  let f6 : Fin 6 → Ω → ℝ := fun i => ![X₁, X₂, X₃, Y₁, Y₂, Y₃] i
  have hm6 : ∀ i : Fin 6, AEMeasurable (f6 i) P := fun i => by
    fin_cases i
    · exact hX1.aemeasurable
    · exact hX2.aemeasurable
    · exact hX3.aemeasurable
    · exact hY1.aemeasurable
    · exact hY2.aemeasurable
    · exact hY3.aemeasurable
  let SX : Ω → ℝ := fun ω =>
    (if c₁ then X₁ ω else 0) + (if c₂ then X₂ ω else 0) + (if c₃ then X₃ ω else 0)
  let SY : Ω → ℝ := fun ω =>
    (if c₁ then Y₁ ω else 0) + (if c₂ then Y₂ ω else 0) + (if c₃ then Y₃ ω else 0)
  have hSX_aem : AEMeasurable SX P :=
    ((aemeasurable_bool_ite_zero c₁ hX1.aemeasurable).add
      (aemeasurable_bool_ite_zero c₂ hX2.aemeasurable)).add
      (aemeasurable_bool_ite_zero c₃ hX3.aemeasurable)
  have hSY_aem : AEMeasurable SY P :=
    ((aemeasurable_bool_ite_zero c₁ hY1.aemeasurable).add
      (aemeasurable_bool_ite_zero c₂ hY2.aemeasurable)).add
      (aemeasurable_bool_ite_zero c₃ hY3.aemeasurable)
  have hindX : iIndepFun (fun i : Fin 3 => ![X₁, X₂, X₃] i) P := by
    have h1 := hind.precomp (g := fun i : Fin 3 => Fin.castAdd 3 i) (fun i j h => by
      have := congrArg Fin.val h; exact Fin.ext this)
    convert h1 using 1; funext i; fin_cases i <;> rfl
  have hindY : iIndepFun (fun i : Fin 3 => ![Y₁, Y₂, Y₃] i) P := by
    have h1 := hind.precomp (g := fun i : Fin 3 => Fin.natAdd 3 i) (fun i j h => by
      have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; exact Fin.ext (by omega))
    convert h1 using 1; funext i; fin_cases i <;> rfl
  have hindXY : IndepFun SX SY P := by
    have hdisj : Disjoint ({0, 1, 2} : Finset (Fin 6)) ({3, 4, 5} : Finset (Fin 6)) := by decide
    let g6 : Fin 6 → Ω → ℝ := fun i => (hm6 i).mk _
    have hind_mk : iIndepFun g6 P := hind.congr fun i => (hm6 i).ae_eq_mk
    have hraw := hind_mk.indepFun_finset ({0, 1, 2} : Finset (Fin 6))
      ({3, 4, 5} : Finset (Fin 6)) hdisj fun i => (hm6 i).measurable_mk
    have hm_f : Measurable fun p : ({0, 1, 2} : Finset (Fin 6)) → ℝ =>
        (if c₁ then p ⟨0, by decide⟩ else 0) + (if c₂ then p ⟨1, by decide⟩ else 0)
        + (if c₃ then p ⟨2, by decide⟩ else 0) :=
      ((measurable_bool_ite_zero c₁ (measurable_pi_apply _)).add
        (measurable_bool_ite_zero c₂ (measurable_pi_apply _))).add
        (measurable_bool_ite_zero c₃ (measurable_pi_apply _))
    have hm_g : Measurable fun p : ({3, 4, 5} : Finset (Fin 6)) → ℝ =>
        (if c₁ then p ⟨3, by decide⟩ else 0) + (if c₂ then p ⟨4, by decide⟩ else 0)
        + (if c₃ then p ⟨5, by decide⟩ else 0) :=
      ((measurable_bool_ite_zero c₁ (measurable_pi_apply _)).add
        (measurable_bool_ite_zero c₂ (measurable_pi_apply _))).add
        (measurable_bool_ite_zero c₃ (measurable_pi_apply _))
    have hcomp := hraw.comp hm_f hm_g
    have haeX : (fun ω =>
        (if c₁ then g6 0 ω else 0) + (if c₂ then g6 1 ω else 0)
        + (if c₃ then g6 2 ω else 0)) =ᵐ[P] SX := by
      filter_upwards [(hm6 0).ae_eq_mk, (hm6 1).ae_eq_mk, (hm6 2).ae_eq_mk] with ω h0 h1 h2
      have h0' : X₁ ω = g6 0 ω := h0
      have h1' : X₂ ω = g6 1 ω := h1
      have h2' : X₃ ω = g6 2 ω := h2
      dsimp only [SX]; rw [h0', h1', h2']
    have haeY : (fun ω =>
        (if c₁ then g6 3 ω else 0) + (if c₂ then g6 4 ω else 0)
        + (if c₃ then g6 5 ω else 0)) =ᵐ[P] SY := by
      filter_upwards [(hm6 3).ae_eq_mk, (hm6 4).ae_eq_mk, (hm6 5).ae_eq_mk] with ω h3 h4 h5
      have h3' : Y₁ ω = g6 3 ω := h3
      have h4' : Y₂ ω = g6 4 ω := h4
      have h5' : Y₃ ω = g6 5 ω := h5
      dsimp only [SY]; rw [h3', h4', h5']
    exact hcomp.congr haeX haeY
  have hev_eq : {ω | d < (if c₁ then X₁ ω - Y₁ ω else 0) + (if c₂ then X₂ ω - Y₂ ω else 0)
        + (if c₃ then X₃ ω - Y₃ ω else 0)}
      = {ω | d < SX ω - SY ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, SX, SY]; split_ifs <;> constructor <;> intro h <;> linarith
  rw [hev_eq]
  have hlaw_eq : P.map SX = P.map SY := by
    let φ : ℝ × ℝ × ℝ → ℝ := fun p =>
      (if c₁ then p.1 else 0) + (if c₂ then p.2.1 else 0) + (if c₃ then p.2.2 else 0)
    have hmφ : Measurable φ :=
      ((measurable_bool_ite_zero c₁ measurable_fst).add
        (measurable_bool_ite_zero c₂ (measurable_fst.comp measurable_snd))).add
        (measurable_bool_ite_zero c₃ (measurable_snd.comp measurable_snd))
    have h1 : SX = φ ∘ fun ω => (X₁ ω, X₂ ω, X₃ ω) := rfl
    have h2 : SY = φ ∘ fun ω => (Y₁ ω, Y₂ ω, Y₃ ω) := rfl
    rw [h1, h2, ← AEMeasurable.map_map_of_aemeasurable hmφ.aemeasurable
        (hX1.aemeasurable.prodMk (hX2.aemeasurable.prodMk hX3.aemeasurable)),
      ← AEMeasurable.map_map_of_aemeasurable hmφ.aemeasurable
        (hY1.aemeasurable.prodMk (hY2.aemeasurable.prodMk hY3.aemeasurable)),
      map_triple_of_iIndep3 ha hb hX1 hX2 hX3 hindX,
      map_triple_of_iIndep3 ha hb hY1 hY2 hY3 hindY]
  rw [diffExp3Bound, ENNReal.ofReal_min]
  refine le_min (measure_sub_gt_le_half hSX_aem hSY_aem hlaw_eq hindXY hd) ?_
  have _ : IsProbabilityMeasure (P.map SX) :=
    (Measure.isProbabilityMeasure_map_iff hSX_aem).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map SY) :=
    (Measure.isProbabilityMeasure_map_iff hSY_aem).mpr inferInstance
  have hpre : {ω | d < SX ω - SY ω}
      = (fun ω => (SY ω, SX ω)) ⁻¹' {p : ℝ × ℝ | d + p.1 < p.2} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; constructor <;> intro h <;> linarith
  have hmSet : MeasurableSet {p : ℝ × ℝ | d + p.1 < p.2} :=
    measurableSet_lt (measurable_const.add measurable_fst) measurable_snd
  have hmap : P.map (fun ω => (SY ω, SX ω)) = (P.map SY).prod (P.map SX) :=
    (indepFun_iff_map_prod_eq_prod_map_map hSY_aem hSX_aem).1 hindXY.symm
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hSY_aem.prodMk hSX_aem) hmSet,
    hmap, Measure.prod_apply hmSet]
  cases c₂ with
  | true =>
    simpa only [SX, SY, ↓reduceIte] using
      exact_diff_exp3_masked_c2_true hb hba hd hX1 hX2 hX3 hY1 hY2 hY3 hindX hindY c₁ c₃
  | false =>
    simpa only [SX, SY, Bool.false_eq_true, ↓reduceIte] using
      exact_diff_exp3_masked_c2_false hb h2ba hd hX1 hX3 hY1 hY3 hindX hindY c₁ c₃

private theorem lintegral_finset_sum_aem {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left' (hf i (Finset.mem_insert_self i s)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem fin_telescoping_sum : ∀ (n : ℕ) (g : Fin (n + 1) → ℝ),
    g 0 + ∑ k : Fin n, (g k.succ - g k.castSucc) = g (Fin.last n)
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have h1 := fin_telescoping_sum n (fun i => g i.castSucc)
    have h0 : Fin.castSucc (0 : Fin (n + 1)) = (0 : Fin (n + 2)) := rfl
    have h2 : ∀ k : Fin n, g k.castSucc.succ - g k.castSucc.castSucc
        = g k.succ.castSucc - g k.castSucc.castSucc := fun _ => rfl
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [h0] at h1; simp_rw [h2]; rw [hlast]; linarith

/-- Nondecreasing step weight over `L` threshold cuts `c : Fin L → ℝ` and `L + 1` levels
`w : Fin (L + 1) → ℝ`: `w 0 + ∑ k : Fin L, if c k < x then w k.succ - w k.castSucc else 0`. -/
def stepWeight {L : ℕ} (c : Fin L → ℝ) (w : Fin (L + 1) → ℝ) (x : ℝ) : ℝ :=
  w 0 + ∑ k : Fin L, if c k < x then w k.succ - w k.castSucc else 0

theorem stepWeight_nonneg {L : ℕ} (c : Fin L → ℝ) {w : Fin (L + 1) → ℝ}
    (hw0 : 0 ≤ w 0) (hwm : Monotone w) (x : ℝ) : 0 ≤ stepWeight c w x := by
  unfold stepWeight
  refine add_nonneg hw0 (Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1)))
  · exact le_rfl

theorem stepWeight_le_last {L : ℕ} (c : Fin L → ℝ) {w : Fin (L + 1) → ℝ}
    (hwm : Monotone w) (x : ℝ) : stepWeight c w x ≤ w (Fin.last L) := by
  unfold stepWeight
  have hsum : ∑ k : Fin L, (if c k < x then w k.succ - w k.castSucc else 0)
      ≤ ∑ k : Fin L, (w k.succ - w k.castSucc) :=
    Finset.sum_le_sum fun k _ => by
      split_ifs
      · exact le_rfl
      · exact sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1)))
  linarith [fin_telescoping_sum L w]

theorem measurable_stepWeight {L : ℕ} (c : Fin L → ℝ) (w : Fin (L + 1) → ℝ) :
    Measurable (stepWeight c w) :=
  measurable_const.add (Finset.measurable_sum _ fun _ _ =>
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private theorem lintegral_stepWeight_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} {c : Fin L → ℝ} {w : Fin (L + 1) → ℝ}
    (hw0 : 0 ≤ w 0) (hwm : Monotone w) {Δ : Ω → ℝ} (hmΔ : Measurable Δ)
    {t : Fin L → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (htail : ∀ k, P {ω | c k < Δ ω} ≤ ENNReal.ofReal (t k)) :
    ∫⁻ ω, ENNReal.ofReal (stepWeight c w (Δ ω)) ∂P
      ≤ ENNReal.ofReal (w 0 + ∑ k : Fin L, (w k.succ - w k.castSucc) * t k) := by
  have hpt : ∀ ω, ENNReal.ofReal (stepWeight c w (Δ ω))
      = ENNReal.ofReal (w 0)
        + ∑ k : Fin L, ENNReal.ofReal (w k.succ - w k.castSucc)
            * {ω | c k < Δ ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
    unfold stepWeight
    have hnn : ∀ k : Fin L, 0 ≤ if c k < Δ ω then w k.succ - w k.castSucc else 0 := fun k => by
      split_ifs
      · exact sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1)))
      · exact le_rfl
    rw [ENNReal.ofReal_add hw0 (Finset.sum_nonneg fun k _ => hnn k),
      ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : c k < Δ ω
    · rw [ite_eq_left hk, Set.indicator_of_mem hk, mul_one]
    · rw [ite_eq_right hk, Set.indicator_of_notMem hk, mul_zero, ENNReal.ofReal_zero]
  simp_rw [hpt]
  have hm_ind : ∀ k : Fin L,
      Measurable fun ω => ENNReal.ofReal (w k.succ - w k.castSucc)
        * {ω | c k < Δ ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := fun k =>
    measurable_const.mul (measurable_const.indicator (measurableSet_lt measurable_const hmΔ))
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finset_sum_aem P Finset.univ _ fun k _ => (hm_ind k).aemeasurable]
  have hterm : ∀ k : Fin L,
      ∫⁻ ω, ENNReal.ofReal (w k.succ - w k.castSucc)
          * {ω | c k < Δ ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
        ≤ ENNReal.ofReal ((w k.succ - w k.castSucc) * t k) := fun k => by
    rw [lintegral_const_mul _ (measurable_const.indicator (measurableSet_lt measurable_const hmΔ)),
      lintegral_indicator_const (measurableSet_lt measurable_const hmΔ), one_mul]
    refine (mul_le_mul_right (htail k) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))]
  calc ENNReal.ofReal (w 0) + ∑ k : Fin L, ∫⁻ ω, ENNReal.ofReal (w k.succ - w k.castSucc)
          * {ω | c k < Δ ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
      ≤ ENNReal.ofReal (w 0) + ∑ k : Fin L, ENNReal.ofReal ((w k.succ - w k.castSucc) * t k) :=
        add_le_add le_rfl (Finset.sum_le_sum fun k _ => hterm k)
    _ = ENNReal.ofReal (w 0 + ∑ k : Fin L, (w k.succ - w k.castSucc) * t k) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
            mul_nonneg (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1)))) (ht0 k),
          ← ENNReal.ofReal_add hw0 (Finset.sum_nonneg fun k _ =>
            mul_nonneg (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1)))) (ht0 k))]

/-- **Stride-separated product-MGF bound for adjacent differences of three `Redrawn` exponentials**
(`lintegral_prod_redrawn3_diff_stride_le`):
given three independent count-level pairs `(C₁, L₁), (C₂, L₂), (C₃, L₃)` with `L₁, L₃ ~ Exp(a)`,
`L₂ ~ Exp(b)` (`0 < b`, `2 * b ≤ a`), monotone counts `Cᵢ`, monotone grid `u : ℤ → Time`, and a
finset `S : Finset ℤ` whose distinct elements satisfy `m₁ < m₂ → m₁ + gap + 1 ≤ m₂` (`1 ≤ gap`):
if the no-redraw events `¬ Fresh m := ∃ i, ⌊Cᵢ (u (m - gap))⌋ = ⌊Cᵢ (u m)⌋` satisfy the sub-product
bound `P (⋂ m ∈ U, (Fresh m)ᶜ) ≤ p_nr ^ U.card`, then for any nondecreasing `stepWeight c w`
(`0 ≤ c k`, `0 ≤ w 0`, `Monotone w`), with `M_fresh := w 0 + ∑ k, (w (k+1) - w k) * diffExp3Bound`:
`∫⁻ ω, ∏ m ∈ S, ofReal (stepWeight c w (S₃(u m) - S₃(u (m + 1)))) ∂P`
`≤ ofReal ((1 - p_nr) * M_fresh + p_nr * w (Fin.last L)) ^ S.card`. -/
theorem lintegral_prod_redrawn3_diff_stride_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {C₁ C₂ C₃ : Ω → Time → ℝ} {L₁ L₂ L₃ : Ω → ℤ → ℝ} {a b : ℝ}
    (hb : 0 < b) (h2ba : 2 * b ≤ a)
    (hmC₁ : Measurable C₁) (hmC₂ : Measurable C₂) (hmC₃ : Measurable C₃)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂) (hmL₃ : Measurable L₃)
    (hmonoC₁ : ∀ ω, Monotone (C₁ ω)) (hmonoC₂ : ∀ ω, Monotone (C₂ ω))
    (hmonoC₃ : ∀ ω, Monotone (C₃ ω))
    (hL₁_iid : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a) P)
    (hL₂_iid : iIndepFun (fun z ω => L₂ ω z) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure b) P)
    (hL₃_iid : iIndepFun (fun z ω => L₃ ω z) P)
    (hL₃_law : ∀ z, HasLaw (fun ω => L₃ ω z) (expMeasure a) P)
    (hind_C_L : IndepFun (fun ω => (C₁ ω, C₂ ω, C₃ ω)) (fun ω => (L₁ ω, L₂ ω, L₃ ω)) P)
    (hind_L₁_L₂₃ : IndepFun L₁ (fun ω => (L₂ ω, L₃ ω)) P)
    (hind_L₂_L₃ : IndepFun L₂ L₃ P)
    {u : ℤ → Time} (hu : Monotone u)
    {S : Finset ℤ} {gap : ℕ}
    (hsep : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ < m₂ → m₁ + (gap : ℤ) + 1 ≤ m₂)
    {p_nr : ℝ} (hpnr0 : 0 ≤ p_nr)
    (hnotFresh_sub : ∀ U ⊆ S,
      P (⋂ m ∈ U, {ω | ¬ (⌊C₁ ω (u (m - (gap : ℤ)))⌋ < ⌊C₁ ω (u m)⌋
          ∧ ⌊C₂ ω (u (m - (gap : ℤ)))⌋ < ⌊C₂ ω (u m)⌋
          ∧ ⌊C₃ ω (u (m - (gap : ℤ)))⌋ < ⌊C₃ ω (u m)⌋)})
        ≤ ENNReal.ofReal p_nr ^ U.card)
    {L : ℕ} {c : Fin L → ℝ} (hc0 : ∀ k, 0 ≤ c k)
    {w : Fin (L + 1) → ℝ} (hw0 : 0 ≤ w 0) (hwm : Monotone w) :
    let S3 : Ω → Time → ℝ := fun ω t =>
      L₁ ω ⌊C₁ ω t⌋ + L₂ ω ⌊C₂ ω t⌋ + L₃ ω ⌊C₃ ω t⌋
    let M_fresh : ℝ := w 0 + ∑ k : Fin L, (w k.succ - w k.castSucc) * diffExp3Bound a b (c k)
    ∫⁻ ω, (∏ m ∈ S, ENNReal.ofReal (stepWeight c w (S3 ω (u m) - S3 ω (u (m + 1))))) ∂P
      ≤ ENNReal.ofReal ((1 - p_nr) * M_fresh + p_nr * w (Fin.last L)) ^ S.card := by
  intro S3 M_fresh
  have hba : b < a := by linarith
  have ha : 0 < a := by linarith
  have hMf_nn : 0 ≤ M_fresh := add_nonneg hw0 (Finset.sum_nonneg fun k _ =>
    mul_nonneg (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))
      (diffExp3Bound_nonneg hb hba))
  have hMf_le : M_fresh ≤ w (Fin.last L) := by
    have hsum : ∑ k : Fin L, (w k.succ - w k.castSucc) * diffExp3Bound a b (c k)
        ≤ ∑ k : Fin L, (w k.succ - w k.castSucc) :=
      Finset.sum_le_sum fun k _ => by
        have hle1 : diffExp3Bound a b (c k) ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have hwk : w k.castSucc ≤ w k.succ := hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))
        nlinarith
    linarith [fin_telescoping_sum L w]
  -- Project `(C₁, C₂, C₃)` onto the discrete countable state `idx : Ω → S → ...`:
  let Fresh : ℤ → Set Ω := fun m => {ω | ⌊C₁ ω (u (m - (gap : ℤ)))⌋ < ⌊C₁ ω (u m)⌋
      ∧ ⌊C₂ ω (u (m - (gap : ℤ)))⌋ < ⌊C₂ ω (u m)⌋
      ∧ ⌊C₃ ω (u (m - (gap : ℤ)))⌋ < ⌊C₃ ω (u m)⌋}
  let idxType := S → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × Bool
  let idx : Ω → idxType := fun ω m =>
    ((⌊C₁ ω (u m.1)⌋, ⌊C₂ ω (u m.1)⌋, ⌊C₃ ω (u m.1)⌋),
     (⌊C₁ ω (u (m.1 + 1))⌋, ⌊C₂ ω (u (m.1 + 1))⌋, ⌊C₃ ω (u (m.1 + 1))⌋),
     decide (⌊C₁ ω (u (m.1 - (gap : ℤ)))⌋ < ⌊C₁ ω (u m.1)⌋
       ∧ ⌊C₂ ω (u (m.1 - (gap : ℤ)))⌋ < ⌊C₂ ω (u m.1)⌋
       ∧ ⌊C₃ ω (u (m.1 - (gap : ℤ)))⌋ < ⌊C₃ ω (u m.1)⌋))
  have hm_fl : ∀ {C : Ω → Time → ℝ}, Measurable C → ∀ t : Time, Measurable fun ω => ⌊C ω t⌋ :=
    fun hmC t => Int.measurable_floor.comp ((measurable_pi_apply t).comp hmC)
  have hm_Fresh : ∀ m : ℤ, MeasurableSet (Fresh m) := fun m =>
    (measurableSet_lt (hm_fl hmC₁ _) (hm_fl hmC₁ _)).inter
      ((measurableSet_lt (hm_fl hmC₂ _) (hm_fl hmC₂ _)).inter
        (measurableSet_lt (hm_fl hmC₃ _) (hm_fl hmC₃ _)))
  have hm_idx_of_C : Measurable fun (C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ)) =>
      (fun m : S =>
        ((⌊C.1 (u m.1)⌋, ⌊C.2.1 (u m.1)⌋, ⌊C.2.2 (u m.1)⌋),
         (⌊C.1 (u (m.1 + 1))⌋, ⌊C.2.1 (u (m.1 + 1))⌋, ⌊C.2.2 (u (m.1 + 1))⌋),
         decide (⌊C.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.1 (u m.1)⌋
           ∧ ⌊C.2.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.1 (u m.1)⌋
           ∧ ⌊C.2.2 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.2 (u m.1)⌋)) : idxType) := by
    refine measurable_pi_iff.2 fun m => ?_
    have hfl1 : ∀ t, Measurable fun C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) => ⌊C.1 t⌋ :=
      fun t => Int.measurable_floor.comp ((measurable_pi_apply t).comp measurable_fst)
    have hfl2 : ∀ t, Measurable fun C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) => ⌊C.2.1 t⌋ :=
      fun t => Int.measurable_floor.comp
        ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd))
    have hfl3 : ∀ t, Measurable fun C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) => ⌊C.2.2 t⌋ :=
      fun t => Int.measurable_floor.comp
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
    refine ((hfl1 _).prodMk ((hfl2 _).prodMk (hfl3 _))).prodMk
      (((hfl1 _).prodMk ((hfl2 _).prodMk (hfl3 _))).prodMk ?_)
    have hset : MeasurableSet {C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) |
        ⌊C.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.1 (u m.1)⌋
        ∧ ⌊C.2.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.1 (u m.1)⌋
        ∧ ⌊C.2.2 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.2 (u m.1)⌋} :=
      (measurableSet_lt (hfl1 _) (hfl1 _)).inter
        ((measurableSet_lt (hfl2 _) (hfl2 _)).inter (measurableSet_lt (hfl3 _) (hfl3 _)))
    have hdec : (fun C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
        decide (⌊C.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.1 (u m.1)⌋
          ∧ ⌊C.2.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.1 (u m.1)⌋
          ∧ ⌊C.2.2 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.2 (u m.1)⌋))
        = fun C => if ⌊C.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.1 (u m.1)⌋
            ∧ ⌊C.2.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.1 (u m.1)⌋
            ∧ ⌊C.2.2 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.2 (u m.1)⌋ then true else false := by
      funext C
      by_cases h : (⌊C.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.1 (u m.1)⌋
          ∧ ⌊C.2.1 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.1 (u m.1)⌋
          ∧ ⌊C.2.2 (u (m.1 - (gap : ℤ)))⌋ < ⌊C.2.2 (u m.1)⌋) <;> simp [h]
    rw [hdec]; exact Measurable.ite hset measurable_const measurable_const
  have hm_idx : Measurable idx := hm_idx_of_C.comp (hmC₁.prodMk (hmC₂.prodMk hmC₃))
  -- Validity predicate on `g : idxType`: monotone within ticks, separated across fresh ticks.
  let ValidG : idxType → Prop := fun g =>
    ∀ m₁ m₂ : S, m₁.1 < m₂.1 → (g m₂).2.2 = true →
      (g m₁).1.1 ≤ (g m₁).2.1.1 ∧ (g m₁).2.1.1 < (g m₂).1.1 ∧ (g m₂).1.1 ≤ (g m₂).2.1.1
      ∧ (g m₁).1.2.1 ≤ (g m₁).2.1.2.1 ∧ (g m₁).2.1.2.1 < (g m₂).1.2.1
      ∧ (g m₂).1.2.1 ≤ (g m₂).2.1.2.1
      ∧ (g m₁).1.2.2 ≤ (g m₁).2.1.2.2 ∧ (g m₁).2.1.2.2 < (g m₂).1.2.2
      ∧ (g m₂).1.2.2 ≤ (g m₂).2.1.2.2
  have hidx_valid : ∀ ω, ValidG (idx ω) := by
    intro ω m₁ m₂ hlt hfr
    have hfr' := of_decide_eq_true hfr
    have hmid : m₁.1 + 1 ≤ m₂.1 - (gap : ℤ) := by
      have := hsep m₁.1 m₁.2 m₂.1 m₂.2 hlt; omega
    have hm1 := fun {C : Time → ℝ} (hC : Monotone C) =>
      Int.floor_mono (hC (hu (show m₁.1 ≤ m₁.1 + 1 by omega)))
    have hm2 := fun {C : Time → ℝ} (hC : Monotone C) =>
      Int.floor_mono (hC (hu (show m₂.1 ≤ m₂.1 + 1 by omega)))
    have hbg := fun {C : Time → ℝ} (hC : Monotone C) =>
      Int.floor_mono (hC (hu hmid))
    refine ⟨hm1 (hmonoC₁ ω), lt_of_le_of_lt (hbg (hmonoC₁ ω)) hfr'.1, hm2 (hmonoC₁ ω),
      hm1 (hmonoC₂ ω), lt_of_le_of_lt (hbg (hmonoC₂ ω)) hfr'.2.1, hm2 (hmonoC₂ ω),
      hm1 (hmonoC₃ ω), lt_of_le_of_lt (hbg (hmonoC₃ ω)) hfr'.2.2, hm2 (hmonoC₃ ω)⟩
  -- For any valid `g : idxType`, bound the `L`-side product integral over fresh ticks `S_good g`!
  let valAt : idxType → S → Ω → ℝ≥0∞ := fun g m ω =>
    ENNReal.ofReal (stepWeight c w (
      (L₁ ω (g m).1.1 - L₁ ω (g m).2.1.1)
      + (L₂ ω (g m).1.2.1 - L₂ ω (g m).2.1.2.1)
      + (L₃ ω (g m).1.2.2 - L₃ ω (g m).2.1.2.2)))
  have hfixed_g : ∀ g : idxType, ValidG g →
      let S_good : Finset S := Finset.univ.filter fun m => (g m).2.2 = true
      ∫⁻ ω, (∏ m ∈ S_good, valAt g m ω) ∂P ≤ ENNReal.ofReal M_fresh ^ S_good.card := by
    intro g hg S_good
    have hdisj_pair : ∀ m₁ ∈ S_good, ∀ m₂ ∈ S_good, m₁ ≠ m₂ →
        Disjoint ({(g m₁).1.1, (g m₁).2.1.1} : Finset ℤ) ({(g m₂).1.1, (g m₂).2.1.1} : Finset ℤ)
        ∧ Disjoint ({(g m₁).1.2.1, (g m₁).2.1.2.1} : Finset ℤ)
            ({(g m₂).1.2.1, (g m₂).2.1.2.1} : Finset ℤ)
        ∧ Disjoint ({(g m₁).1.2.2, (g m₁).2.1.2.2} : Finset ℤ)
            ({(g m₂).1.2.2, (g m₂).2.1.2.2} : Finset ℤ) := by
      intro m₁ hm₁ m₂ hm₂ hne
      wlog hlt : m₁.1 < m₂.1 generalizing m₁ m₂
      · have hgt : m₂.1 < m₁.1 :=
          lt_of_le_of_ne (not_lt.1 hlt) (Subtype.coe_ne_coe.2 hne.symm)
        obtain ⟨d1, d2, d3⟩ := this m₂ hm₂ m₁ hm₁ hne.symm hgt
        exact ⟨d1.symm, d2.symm, d3.symm⟩
      have h := hg m₁ m₂ hlt (Finset.mem_filter.1 hm₂).2
      refine ⟨Finset.disjoint_left.2 fun z hz1 hz2 => ?_,
        Finset.disjoint_left.2 fun z hz1 hz2 => ?_,
        Finset.disjoint_left.2 fun z hz1 hz2 => ?_⟩ <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 <;> omega
    -- Prove mutual independence of `valAt g m` across `m ∈ S_good` via `iIndepFun` on `S_good`!
    let pairOf : S → (Ω → ℝ) → (Ω → ℝ) → Ω → ℝ × ℝ := fun _ f1 f2 ω => (f1 ω, f2 ω)
    have hm_val : ∀ m : S, Measurable (valAt g m) := fun m =>
      ENNReal.measurable_ofReal.comp ((measurable_stepWeight c w).comp
        (((((measurable_pi_apply _).comp hmL₁).sub ((measurable_pi_apply _).comp hmL₁)).add
          (((measurable_pi_apply _).comp hmL₂).sub ((measurable_pi_apply _).comp hmL₂))).add
          (((measurable_pi_apply _).comp hmL₃).sub ((measurable_pi_apply _).comp hmL₃))))
    have hL_pair_ind : ∀ {L : Ω → ℤ → ℝ} (hmL : Measurable L)
        (hL_iid : iIndepFun (fun z ω => L ω z) P) (idx0 idx1 : S → ℤ)
        (hd : ∀ m₁ ∈ S_good, ∀ m₂ ∈ S_good, m₁ ≠ m₂ →
          Disjoint ({idx0 m₁, idx1 m₁} : Finset ℤ) ({idx0 m₂, idx1 m₂} : Finset ℤ)),
        iIndepFun (fun m : S_good => fun ω => L ω (idx0 m.1) - L ω (idx1 m.1)) P := by
      intro L hmL hL_iid idx0 idx1 hd
      refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun U sets hsets => ?_
      -- Use `iIndepFun.indep_iSup_of_disjoint` via induction on `U`!
      induction U using Finset.induction_on with
      | empty => simp
      | @insert m U hmU ih =>
        rw [Finset.set_biInter_insert, Finset.prod_insert hmU]
        let A : Finset ℤ := {idx0 m.1, idx1 m.1}
        let B : Finset ℤ := U.biUnion fun k => {idx0 k.1, idx1 k.1}
        have hAB : Disjoint A B := (Finset.disjoint_biUnion_right A U _).2 fun k hk =>
          hd m.1 m.2 k.1 k.2 fun heq => hmU (by rwa [show m = k from Subtype.ext heq])
        have hraw := hL_iid.indepFun_finset A B hAB fun z => (measurable_pi_apply z).comp hmL
        have hm_f : Measurable fun p : A → ℝ =>
            p ⟨idx0 m.1, by simp [A]⟩ - p ⟨idx1 m.1, by simp [A]⟩ :=
          (measurable_pi_apply _).sub (measurable_pi_apply _)
        have hm_g : Measurable fun (p : B → ℝ) (k : U) =>
            p ⟨idx0 k.1.1, Finset.mem_biUnion.2 ⟨k, k.2, by simp⟩⟩
            - p ⟨idx1 k.1.1, Finset.mem_biUnion.2 ⟨k, k.2, by simp⟩⟩ :=
          measurable_pi_iff.2 fun k => (measurable_pi_apply _).sub (measurable_pi_apply _)
        have hstep : IndepFun (fun ω => L ω (idx0 m.1) - L ω (idx1 m.1))
            (fun ω (k : U) => L ω (idx0 k.1.1) - L ω (idx1 k.1.1)) P :=
          hraw.comp hm_f hm_g
        have hpreU : (⋂ k ∈ U, (fun ω => L ω (idx0 k.1) - L ω (idx1 k.1)) ⁻¹' sets k)
            = (fun ω (k : U) => L ω (idx0 k.1.1) - L ω (idx1 k.1.1)) ⁻¹'
                (Set.pi Set.univ fun k : U => sets k.1) := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
            forall_const, Subtype.forall]
        have hmU_set : MeasurableSet (Set.pi Set.univ fun k : U => sets k.1) :=
          MeasurableSet.univ_pi fun k => hsets k.1 (Finset.mem_insert_of_mem k.2)
        rw [hpreU, indepFun_iff_measure_inter_preimage_eq_mul.1 hstep _ _
          (hsets m (Finset.mem_insert_self m U)) hmU_set, ← hpreU,
          ih fun k hk => hsets k (Finset.mem_insert_of_mem hk)]
    have hD1 := hL_pair_ind hmL₁ hL₁_iid (fun m => (g m).1.1) (fun m => (g m).2.1.1)
      (fun m₁ hm₁ m₂ hm₂ hne => (hdisj_pair m₁ hm₁ m₂ hm₂ hne).1)
    have hD2 := hL_pair_ind hmL₂ hL₂_iid (fun m => (g m).1.2.1) (fun m => (g m).2.1.2.1)
      (fun m₁ hm₁ m₂ hm₂ hne => (hdisj_pair m₁ hm₁ m₂ hm₂ hne).2.1)
    have hD3 := hL_pair_ind hmL₃ hL₃_iid (fun m => (g m).1.2.2) (fun m => (g m).2.1.2.2)
      (fun m₁ hm₁ m₂ hm₂ hne => (hdisj_pair m₁ hm₁ m₂ hm₂ hne).2.2)
    have h23_ind : IndepFun (fun ω (m : S_good) => L₂ ω (g m.1).1.2.1 - L₂ ω (g m.1).2.1.2.1)
        (fun ω (m : S_good) => L₃ ω (g m.1).1.2.2 - L₃ ω (g m.1).2.1.2.2) P :=
      hind_L₂_L₃.comp
        (measurable_pi_iff.2 fun (m : S_good) =>
          (measurable_pi_apply (g m.1).1.2.1).sub (measurable_pi_apply (g m.1).2.1.2.1))
        (measurable_pi_iff.2 fun (m : S_good) =>
          (measurable_pi_apply (g m.1).1.2.2).sub (measurable_pi_apply (g m.1).2.1.2.2))
    have hD23 := iIndepFun_prodMk
      (fun (m : S_good) =>
        (((measurable_pi_apply _).comp hmL₂).sub ((measurable_pi_apply _).comp hmL₂)).aemeasurable)
      (fun (m : S_good) =>
        (((measurable_pi_apply _).comp hmL₃).sub ((measurable_pi_apply _).comp hmL₃)).aemeasurable)
      hD2 hD3 h23_ind
    have h1_23_ind : IndepFun (fun ω (m : S_good) => L₁ ω (g m.1).1.1 - L₁ ω (g m.1).2.1.1)
        (fun ω (m : S_good) =>
          (L₂ ω (g m.1).1.2.1 - L₂ ω (g m.1).2.1.2.1,
           L₃ ω (g m.1).1.2.2 - L₃ ω (g m.1).2.1.2.2)) P := by
      have hm1 : Measurable fun (f : ℤ → ℝ) (m : S_good) => f (g m.1).1.1 - f (g m.1).2.1.1 :=
        measurable_pi_iff.2 fun (m : S_good) =>
          (measurable_pi_apply (g m.1).1.1).sub (measurable_pi_apply (g m.1).2.1.1)
      have hm23 : Measurable fun (p : (ℤ → ℝ) × (ℤ → ℝ)) (m : S_good) =>
          (p.1 (g m.1).1.2.1 - p.1 (g m.1).2.1.2.1,
           p.2 (g m.1).1.2.2 - p.2 (g m.1).2.1.2.2) :=
        measurable_pi_iff.2 fun (m : S_good) =>
          (((measurable_pi_apply (g m.1).1.2.1).comp measurable_fst).sub
            ((measurable_pi_apply (g m.1).2.1.2.1).comp measurable_fst)).prodMk
          (((measurable_pi_apply (g m.1).1.2.2).comp measurable_snd).sub
            ((measurable_pi_apply (g m.1).2.1.2.2).comp measurable_snd))
      exact hind_L₁_L₂₃.comp hm1 hm23
    have hD123 := iIndepFun_prodMk
      (fun (m : S_good) =>
        (((measurable_pi_apply _).comp hmL₁).sub ((measurable_pi_apply _).comp hmL₁)).aemeasurable)
      (fun (m : S_good) =>
        ((((measurable_pi_apply _).comp hmL₂).sub ((measurable_pi_apply _).comp hmL₂)).prodMk
          (((measurable_pi_apply _).comp hmL₃).sub
            ((measurable_pi_apply _).comp hmL₃))).aemeasurable)
      hD1 hD23 h1_23_ind
    have hind_val : iIndepFun (fun m : S_good => valAt g m.1) P :=
      hD123.comp (fun _ (p : ℝ × ℝ × ℝ) => ENNReal.ofReal (stepWeight c w (p.1 + p.2.1 + p.2.2)))
        (fun _ => ENNReal.measurable_ofReal.comp ((measurable_stepWeight c w).comp
          ((measurable_fst.add (measurable_fst.comp measurable_snd)).add
            (measurable_snd.comp measurable_snd))))
    -- Bound each single-tick integral `∫⁻ ω, valAt g m.1 ω ∂P ≤ ofReal M_fresh`!
    have hsingle : ∀ m : S_good, ∫⁻ ω, valAt g m.1 ω ∂P ≤ ENNReal.ofReal M_fresh := fun m => by
      let c₁ : Bool := decide ((g m.1).1.1 ≠ (g m.1).2.1.1)
      let c₂ : Bool := decide ((g m.1).1.2.1 ≠ (g m.1).2.1.2.1)
      let c₃ : Bool := decide ((g m.1).1.2.2 ≠ (g m.1).2.1.2.2)
      let y₁ : ℤ := if c₁ then (g m.1).2.1.1 else (g m.1).1.1 + 1
      let y₂ : ℤ := if c₂ then (g m.1).2.1.2.1 else (g m.1).1.2.1 + 1
      let y₃ : ℤ := if c₃ then (g m.1).2.1.2.2 else (g m.1).1.2.2 + 1
      let X₁ : Ω → ℝ := fun ω => L₁ ω (g m.1).1.1
      let X₂ : Ω → ℝ := fun ω => L₂ ω (g m.1).1.2.1
      let X₃ : Ω → ℝ := fun ω => L₃ ω (g m.1).1.2.2
      let Y₁ : Ω → ℝ := fun ω => L₁ ω y₁
      let Y₂ : Ω → ℝ := fun ω => L₂ ω y₂
      let Y₃ : Ω → ℝ := fun ω => L₃ ω y₃
      have hne1 : (g m.1).1.1 ≠ y₁ := by
        dsimp only [y₁, c₁]; split_ifs with h <;> [exact of_decide_eq_true h; omega]
      have hne2 : (g m.1).1.2.1 ≠ y₂ := by
        dsimp only [y₂, c₂]; split_ifs with h <;> [exact of_decide_eq_true h; omega]
      have hne3 : (g m.1).1.2.2 ≠ y₃ := by
        dsimp only [y₃, c₃]; split_ifs with h <;> [exact of_decide_eq_true h; omega]
      have hind6 : iIndepFun (fun i : Fin 6 => ![X₁, X₂, X₃, Y₁, Y₂, Y₃] i) P := by
        have h1_ind : IndepFun X₁ Y₁ P := hL₁_iid.indepFun hne1
        have h2_ind : IndepFun X₂ Y₂ P := hL₂_iid.indepFun hne2
        have h3_ind : IndepFun X₃ Y₃ P := hL₃_iid.indepFun hne3
        have hm6 : ∀ i : Fin 6, Measurable (![X₁, X₂, X₃, Y₁, Y₂, Y₃] i) := fun i => by
          fin_cases i
          · exact (measurable_pi_apply _).comp hmL₁
          · exact (measurable_pi_apply _).comp hmL₂
          · exact (measurable_pi_apply _).comp hmL₃
          · exact (measurable_pi_apply _).comp hmL₁
          · exact (measurable_pi_apply _).comp hmL₂
          · exact (measurable_pi_apply _).comp hmL₃
        refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun U sets hsets => ?_
        -- Factor `U` across the 3 mutually independent families `L₁`, `L₂`, `L₃`.
        let f6 : Fin 6 → Ω → ℝ := fun i => ![X₁, X₂, X₃, Y₁, Y₂, Y₃] i
        let s : Fin 6 → Set ℝ := fun i => if i ∈ U then sets i else Set.univ
        have hms : ∀ i, MeasurableSet (s i) := fun i => by
          dsimp only [s]; split_ifs with hi
          · exact hsets i hi
          · exact MeasurableSet.univ
        have hEq_U : (⋂ i ∈ U, f6 i ⁻¹' sets i)
            = (X₁ ⁻¹' s 0 ∩ Y₁ ⁻¹' s 3)
              ∩ ((X₂ ⁻¹' s 1 ∩ Y₂ ⁻¹' s 4) ∩ (X₃ ⁻¹' s 2 ∩ Y₃ ⁻¹' s 5)) := by
          ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, s, f6]
          constructor
          · intro h
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (split_ifs with hi; exacts [h _ hi, trivial])
          · rintro ⟨⟨h0, h3⟩, ⟨h1, h4⟩, ⟨h2, h5⟩⟩ i hi
            fin_cases i
            · exact (by simpa using h0 : (0 : Fin 6) ∈ U → _) hi
            · exact (by simpa using h1 : (1 : Fin 6) ∈ U → _) hi
            · exact (by simpa using h2 : (2 : Fin 6) ∈ U → _) hi
            · exact (by simpa using h3 : (3 : Fin 6) ∈ U → _) hi
            · exact (by simpa using h4 : (4 : Fin 6) ∈ U → _) hi
            · exact (by simpa using h5 : (5 : Fin 6) ∈ U → _) hi
        have h1_23 : IndepFun (fun ω => (X₁ ω, Y₁ ω)) (fun ω => ((X₂ ω, Y₂ ω), (X₃ ω, Y₃ ω))) P :=
          hind_L₁_L₂₃.comp
            ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
            ((((measurable_pi_apply _).comp measurable_fst).prodMk
              ((measurable_pi_apply _).comp measurable_fst)).prodMk
            (((measurable_pi_apply _).comp measurable_snd).prodMk
              ((measurable_pi_apply _).comp measurable_snd)))
        have h2_3 : IndepFun (fun ω => (X₂ ω, Y₂ ω)) (fun ω => (X₃ ω, Y₃ ω)) P :=
          hind_L₂_L₃.comp
            ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
            ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
        rw [hEq_U]
        have hpre1 : X₁ ⁻¹' s 0 ∩ Y₁ ⁻¹' s 3 = (fun ω => (X₁ ω, Y₁ ω)) ⁻¹' (s 0 ×ˢ s 3) := rfl
        have hpre23 : (X₂ ⁻¹' s 1 ∩ Y₂ ⁻¹' s 4) ∩ (X₃ ⁻¹' s 2 ∩ Y₃ ⁻¹' s 5)
            = (fun ω => ((X₂ ω, Y₂ ω), (X₃ ω, Y₃ ω))) ⁻¹' ((s 1 ×ˢ s 4) ×ˢ (s 2 ×ˢ s 5)) := rfl
        have hpre2 : X₂ ⁻¹' s 1 ∩ Y₂ ⁻¹' s 4 = (fun ω => (X₂ ω, Y₂ ω)) ⁻¹' (s 1 ×ˢ s 4) := rfl
        have hpre3 : X₃ ⁻¹' s 2 ∩ Y₃ ⁻¹' s 5 = (fun ω => (X₃ ω, Y₃ ω)) ⁻¹' (s 2 ×ˢ s 5) := rfl
        rw [hpre1, hpre23, indepFun_iff_measure_inter_preimage_eq_mul.1 h1_23 _ _
            ((hms 0).prod (hms 3)) (((hms 1).prod (hms 4)).prod ((hms 2).prod (hms 5))),
          ← hpre23, hpre2, hpre3, indepFun_iff_measure_inter_preimage_eq_mul.1 h2_3 _ _
            ((hms 1).prod (hms 4)) ((hms 2).prod (hms 5)),
          ← hpre1, ← hpre2, ← hpre3,
          indepFun_iff_measure_inter_preimage_eq_mul.1 h1_ind _ _ (hms 0) (hms 3),
          indepFun_iff_measure_inter_preimage_eq_mul.1 h2_ind _ _ (hms 1) (hms 4),
          indepFun_iff_measure_inter_preimage_eq_mul.1 h3_ind _ _ (hms 2) (hms 5)]
        have hprod_all : ∏ i : Fin 6, P (f6 i ⁻¹' s i) = ∏ i ∈ U, P (f6 i ⁻¹' sets i) := by
          rw [← Finset.prod_subset (Finset.subset_univ U) fun i _ hi => by
            simp only [s, ite_eq_right hi, Set.preimage_univ, measure_univ]]
          refine Finset.prod_congr rfl fun i hi => by simp only [s, ite_eq_left hi]
        rw [← hprod_all, Fin.prod_univ_six]
        simp only [f6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have hdiff_eq : ∀ ω, (L₁ ω (g m.1).1.1 - L₁ ω (g m.1).2.1.1)
            + (L₂ ω (g m.1).1.2.1 - L₂ ω (g m.1).2.1.2.1)
            + (L₃ ω (g m.1).1.2.2 - L₃ ω (g m.1).2.1.2.2)
          = (if c₁ then X₁ ω - Y₁ ω else 0) + (if c₂ then X₂ ω - Y₂ ω else 0)
            + (if c₃ then X₃ ω - Y₃ ω else 0) := fun ω => by
        have h1 : L₁ ω (g m.1).1.1 - L₁ ω (g m.1).2.1.1 = if c₁ then X₁ ω - Y₁ ω else 0 := by
          dsimp only [c₁, X₁, Y₁, y₁]; by_cases h : (g m.1).1.1 ≠ (g m.1).2.1.1
          · simp [h]
          · push Not at h; simp [h]
        have h2 : L₂ ω (g m.1).1.2.1 - L₂ ω (g m.1).2.1.2.1 = if c₂ then X₂ ω - Y₂ ω else 0 := by
          dsimp only [c₂, X₂, Y₂, y₂]; by_cases h : (g m.1).1.2.1 ≠ (g m.1).2.1.2.1
          · simp [h]
          · push Not at h; simp [h]
        have h3 : L₃ ω (g m.1).1.2.2 - L₃ ω (g m.1).2.1.2.2 = if c₃ then X₃ ω - Y₃ ω else 0 := by
          dsimp only [c₃, X₃, Y₃, y₃]; by_cases h : (g m.1).1.2.2 ≠ (g m.1).2.1.2.2
          · simp [h]
          · push Not at h; simp [h]
        rw [h1, h2, h3]
      have hm_diff_m : Measurable fun ω => (L₁ ω (g m.1).1.1 - L₁ ω (g m.1).2.1.1)
            + (L₂ ω (g m.1).1.2.1 - L₂ ω (g m.1).2.1.2.1)
            + (L₃ ω (g m.1).1.2.2 - L₃ ω (g m.1).2.1.2.2) :=
        ((((measurable_pi_apply _).comp hmL₁).sub ((measurable_pi_apply _).comp hmL₁)).add
          (((measurable_pi_apply _).comp hmL₂).sub ((measurable_pi_apply _).comp hmL₂))).add
          (((measurable_pi_apply _).comp hmL₃).sub ((measurable_pi_apply _).comp hmL₃))
      refine lintegral_stepWeight_le hw0 hwm hm_diff_m
        (fun k => diffExp3Bound_nonneg hb hba) (fun k => ?_)
      have hset : {ω | c k < (L₁ ω (g m.1).1.1 - L₁ ω (g m.1).2.1.1)
            + (L₂ ω (g m.1).1.2.1 - L₂ ω (g m.1).2.1.2.1)
            + (L₃ ω (g m.1).1.2.2 - L₃ ω (g m.1).2.1.2.2)}
          = {ω | c k < (if c₁ then X₁ ω - Y₁ ω else 0) + (if c₂ then X₂ ω - Y₂ ω else 0)
            + (if c₃ then X₃ ω - Y₃ ω else 0)} := by
        ext ω; simp only [Set.mem_ofPred_eq, hdiff_eq ω]
      rw [hset]
      exact exact_diff_exp3_masked_le hb h2ba (hL₁_law _) (hL₂_law _) (hL₃_law _)
        (hL₁_law _) (hL₂_law _) (hL₃_law _) hind6 c₁ c₂ c₃ (hc0 k)
    have hprod_attach : ∀ ω, (∏ m ∈ S_good, valAt g m ω) = ∏ m : S_good, valAt g m.1 ω :=
      fun ω => (Finset.prod_coe_sort S_good (fun m => valAt g m ω)).symm
    simp_rw [hprod_attach]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_val fun m => hm_val m.1]
    calc ∏ m : S_good, ∫⁻ ω, valAt g m.1 ω ∂P
        ≤ ∏ _m : S_good, ENNReal.ofReal M_fresh := Finset.prod_le_prod fun m _ => hsingle m
      _ = ENNReal.ofReal M_fresh ^ S_good.card := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  -- Partition `Ω` over the countable type `idxType` (`idx ω = g`), use `hind_C_L` to factor!
  have hpart : ∀ ω, (∏ m ∈ S, ENNReal.ofReal (stepWeight c w (S3 ω (u m) - S3 ω (u (m + 1)))))
      ≤ ∑' g : idxType, (idx ⁻¹' {g}).indicator (fun ω =>
          ENNReal.ofReal (w (Fin.last L)) ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
          * ∏ m ∈ Finset.univ.filter fun m : S => (g m).2.2 = true, valAt g m ω) ω := by
    intro ω
    have htsum_eq : (∑' g : idxType, (idx ⁻¹' {g}).indicator (fun ω =>
          ENNReal.ofReal (w (Fin.last L)) ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
          * ∏ m ∈ Finset.univ.filter fun m : S => (g m).2.2 = true, valAt g m ω) ω)
        = ENNReal.ofReal (w (Fin.last L))
            ^ (Finset.univ.filter fun m : S => (idx ω m).2.2 = false).card
          * ∏ m ∈ Finset.univ.filter fun m : S => (idx ω m).2.2 = true, valAt (idx ω) m ω := by
      rw [tsum_eq_single (idx ω) fun g hg => Set.indicator_of_notMem (by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact Ne.symm hg) _,
        Set.indicator_of_mem (Set.mem_preimage.2 rfl)]
    rw [htsum_eq]
    have hprod_S : (∏ m ∈ S, ENNReal.ofReal (stepWeight c w (S3 ω (u m) - S3 ω (u (m + 1)))))
        = ∏ m : S, valAt (idx ω) m ω := by
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun m _ => ?_
      dsimp only [valAt, S3, idx]; congr 2; ring
    rw [hprod_S,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m : S => (idx ω m).2.2 = true)]
    have hflt_eq : (Finset.univ.filter fun m : S => ¬ (idx ω m).2.2 = true)
        = Finset.univ.filter fun m : S => (idx ω m).2.2 = false := by
      ext m; simp
    rw [hflt_eq, mul_comm]
    refine mul_le_mul' ?_ le_rfl
    calc ∏ m ∈ Finset.univ.filter fun m : S => (idx ω m).2.2 = false, valAt (idx ω) m ω
        ≤ ∏ _m ∈ Finset.univ.filter fun m : S => (idx ω m).2.2 = false,
            ENNReal.ofReal (w (Fin.last L)) :=
          Finset.prod_le_prod fun m _ => ENNReal.ofReal_le_ofReal (stepWeight_le_last c hwm _)
      _ = ENNReal.ofReal (w (Fin.last L))
            ^ (Finset.univ.filter fun m : S => (idx ω m).2.2 = false).card := by
          rw [Finset.prod_const]
  have hm_term : ∀ g : idxType, Measurable fun ω => (idx ⁻¹' {g}).indicator (fun ω =>
      ENNReal.ofReal (w (Fin.last L)) ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
      * ∏ m ∈ Finset.univ.filter fun m : S => (g m).2.2 = true, valAt g m ω) ω := fun g =>
    (measurable_const.mul (Finset.measurable_prod _ fun m _ =>
      ENNReal.measurable_ofReal.comp ((measurable_stepWeight c w).comp
        (((((measurable_pi_apply _).comp hmL₁).sub ((measurable_pi_apply _).comp hmL₁)).add
          (((measurable_pi_apply _).comp hmL₂).sub ((measurable_pi_apply _).comp hmL₂))).add
          (((measurable_pi_apply _).comp hmL₃).sub
            ((measurable_pi_apply _).comp hmL₃)))))).indicator
      (hm_idx (measurableSet_singleton g))
  have hterm_le : ∀ g : idxType,
      ∫⁻ ω, (idx ⁻¹' {g}).indicator (fun ω =>
          ENNReal.ofReal (w (Fin.last L)) ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
          * ∏ m ∈ Finset.univ.filter fun m : S => (g m).2.2 = true, valAt g m ω) ω ∂P
        ≤ P (idx ⁻¹' {g})
          * (ENNReal.ofReal (w (Fin.last L))
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
            * ENNReal.ofReal M_fresh
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = true).card) := fun g => by
    by_cases hval : ValidG g
    · let fL : (ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ) → ℝ≥0∞ := fun p =>
        ∏ m ∈ Finset.univ.filter fun m : S => (g m).2.2 = true,
          ENNReal.ofReal (stepWeight c w (
            (p.1 (g m).1.1 - p.1 (g m).2.1.1)
            + (p.2.1 (g m).1.2.1 - p.2.1 (g m).2.1.2.1)
            + (p.2.2 (g m).1.2.2 - p.2.2 (g m).2.1.2.2)))
      have hmfL : Measurable fL := Finset.measurable_prod _ fun m _ =>
        ENNReal.measurable_ofReal.comp ((measurable_stepWeight c w).comp (by
          have hp1 : Measurable fun p : (ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ) => p.1 := measurable_fst
          have hp2 : Measurable fun p : (ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ) => p.2.1 :=
            measurable_fst.comp measurable_snd
          have hp3 : Measurable fun p : (ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ) => p.2.2 :=
            measurable_snd.comp measurable_snd
          exact ((((measurable_pi_apply (g m).1.1).comp hp1).sub
              ((measurable_pi_apply (g m).2.1.1).comp hp1)).add
            (((measurable_pi_apply (g m).1.2.1).comp hp2).sub
              ((measurable_pi_apply (g m).2.1.2.1).comp hp2))).add
            (((measurable_pi_apply (g m).1.2.2).comp hp3).sub
              ((measurable_pi_apply (g m).2.1.2.2).comp hp3))))
      have hrew : ∀ ω, (idx ⁻¹' {g}).indicator (fun ω =>
            ENNReal.ofReal (w (Fin.last L))
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
            * ∏ m ∈ Finset.univ.filter fun m : S => (g m).2.2 = true, valAt g m ω) ω
          = ENNReal.ofReal (w (Fin.last L))
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
            * ((idx ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)) ω * fL (L₁ ω, L₂ ω, L₃ ω)) :=
        fun ω => by
          by_cases hω : ω ∈ idx ⁻¹' {g}
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, one_mul]
          · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul, mul_zero]
      simp_rw [hrew]
      have hind_g : IndepFun ((idx ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)))
          (fun ω => fL (L₁ ω, L₂ ω, L₃ ω)) P :=
        hind_C_L.comp
          (measurable_const.indicator (hm_idx_of_C (measurableSet_singleton g))) hmfL
      have hm_indg : Measurable ((idx ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞))) :=
        measurable_const.indicator (hm_idx (measurableSet_singleton g))
      have hm_fLω : Measurable (fun ω => fL (L₁ ω, L₂ ω, L₃ ω)) :=
        hmfL.comp (hmL₁.prodMk (hmL₂.prodMk hmL₃))
      have hm_prod_g : Measurable fun ω =>
          (idx ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)) ω * fL (L₁ ω, L₂ ω, L₃ ω) :=
        hm_indg.mul hm_fLω
      have hmul_ind := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm_indg hm_fLω hind_g
      rw [lintegral_const_mul _ hm_prod_g]
      have hmul_eq : ∫⁻ ω, (idx ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)) ω
            * fL (L₁ ω, L₂ ω, L₃ ω) ∂P
          = P (idx ⁻¹' {g}) * ∫⁻ ω, fL (L₁ ω, L₂ ω, L₃ ω) ∂P := by
        change ∫⁻ ω, (((idx ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)))
            * fun ω => fL (L₁ ω, L₂ ω, L₃ ω)) ω ∂P = _
        rw [hmul_ind, lintegral_indicator_const (hm_idx (measurableSet_singleton g)), one_mul]
      rw [hmul_eq]
      calc ENNReal.ofReal (w (Fin.last L))
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
            * (P (idx ⁻¹' {g}) * ∫⁻ ω, fL (L₁ ω, L₂ ω, L₃ ω) ∂P)
          = P (idx ⁻¹' {g}) * (ENNReal.ofReal (w (Fin.last L))
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
            * ∫⁻ ω, (∏ m ∈ Finset.univ.filter fun m : S => (g m).2.2 = true, valAt g m ω) ∂P) := by
            ring
        _ ≤ P (idx ⁻¹' {g}) * (ENNReal.ofReal (w (Fin.last L))
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
            * ENNReal.ofReal M_fresh ^ (Finset.univ.filter fun m : S => (g m).2.2 = true).card) :=
            mul_le_mul_right (mul_le_mul_right (hfixed_g g hval) _) _
    · have hempty : idx ⁻¹' {g} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω =>
        hval ((Set.mem_singleton_iff.1 hω) ▸ hidx_valid ω)
      rw [hempty, Set.indicator_empty, lintegral_zero]; exact bot_le
  -- Recombine the `tsum` into the `Fresh` product over `S`.
  have hrecomb : (∑' g : idxType, P (idx ⁻¹' {g})
        * (ENNReal.ofReal (w (Fin.last L))
            ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
          * ENNReal.ofReal M_fresh ^ (Finset.univ.filter fun m : S => (g m).2.2 = true).card))
      = ∫⁻ ω, ∏ m ∈ S, (if ω ∈ Fresh m then ENNReal.ofReal M_fresh
          else ENNReal.ofReal (w (Fin.last L))) ∂P := by
    have hpt : ∀ ω, (∏ m ∈ S, (if ω ∈ Fresh m then ENNReal.ofReal M_fresh
          else ENNReal.ofReal (w (Fin.last L))))
        = ∑' g : idxType, (idx ⁻¹' {g}).indicator (fun _ =>
            ENNReal.ofReal (w (Fin.last L))
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
            * ENNReal.ofReal M_fresh
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = true).card) ω := by
      intro ω
      rw [tsum_eq_single (idx ω) fun g hg => Set.indicator_of_notMem (by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact Ne.symm hg) _,
        Set.indicator_of_mem (Set.mem_preimage.2 rfl)]
      rw [← Finset.prod_coe_sort S,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m : S => (idx ω m).2.2 = true),
        mul_comm]
      have hflt_eq : (Finset.univ.filter fun m : S => ¬ (idx ω m).2.2 = true)
          = Finset.univ.filter fun m : S => (idx ω m).2.2 = false := by ext m; simp
      rw [hflt_eq]
      congr 1
      · calc ∏ m ∈ Finset.univ.filter fun m : S => (idx ω m).2.2 = false,
                (if ω ∈ Fresh m.1 then ENNReal.ofReal M_fresh else ENNReal.ofReal (w (Fin.last L)))
            = ∏ _m ∈ Finset.univ.filter fun m : S => (idx ω m).2.2 = false,
                ENNReal.ofReal (w (Fin.last L)) := by
              refine Finset.prod_congr rfl fun m hm => ?_
              have hnot : ω ∉ Fresh m.1 := by
                have hf := (Finset.mem_filter.1 hm).2
                dsimp only [idx] at hf; exact of_decide_eq_false hf
              exact ite_eq_right hnot
          _ = ENNReal.ofReal (w (Fin.last L))
                ^ (Finset.univ.filter fun m : S => (idx ω m).2.2 = false).card := by
              rw [Finset.prod_const]
      · calc ∏ m ∈ Finset.univ.filter fun m : S => (idx ω m).2.2 = true,
                (if ω ∈ Fresh m.1 then ENNReal.ofReal M_fresh else ENNReal.ofReal (w (Fin.last L)))
            = ∏ _m ∈ Finset.univ.filter fun m : S => (idx ω m).2.2 = true,
                ENNReal.ofReal M_fresh := by
              refine Finset.prod_congr rfl fun m hm => ?_
              have hmem : ω ∈ Fresh m.1 := by
                have ht := (Finset.mem_filter.1 hm).2
                dsimp only [idx] at ht; exact of_decide_eq_true ht
              exact ite_eq_left hmem
          _ = ENNReal.ofReal M_fresh
                ^ (Finset.univ.filter fun m : S => (idx ω m).2.2 = true).card := by
              rw [Finset.prod_const]
    simp_rw [hpt]
    rw [lintegral_tsum fun g =>
      (measurable_const.indicator (hm_idx (measurableSet_singleton g))).aemeasurable]
    refine tsum_congr fun g => ?_
    rw [lintegral_indicator_const (hm_idx (measurableSet_singleton g)), mul_comm]
  -- Expand the `Fresh` product via `Finset.prod_add` and apply `hnotFresh_sub`!
  have hfresh_bound : ∫⁻ ω, ∏ m ∈ S, (if ω ∈ Fresh m then ENNReal.ofReal M_fresh
        else ENNReal.ofReal (w (Fin.last L))) ∂P
      ≤ ENNReal.ofReal ((1 - p_nr) * M_fresh + p_nr * w (Fin.last L)) ^ S.card := by
    set aM : ℝ≥0∞ := ENNReal.ofReal M_fresh
    set dM : ℝ≥0∞ := ENNReal.ofReal (w (Fin.last L) - M_fresh)
    have hsplit : ∀ ω, (∏ m ∈ S, (if ω ∈ Fresh m then aM else ENNReal.ofReal (w (Fin.last L))))
        = ∑ U ∈ S.powerset, aM ^ (S \ U).card * dM ^ U.card
            * (⋂ m ∈ U, (Fresh m)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
      have h1 : (∏ m ∈ S, (if ω ∈ Fresh m then aM else ENNReal.ofReal (w (Fin.last L))))
          = ∏ m ∈ S, ((Fresh m)ᶜ.indicator (fun _ => dM) ω + aM) := by
        refine Finset.prod_congr rfl fun m _ => ?_
        by_cases hm : ω ∈ Fresh m
        · rw [ite_eq_left hm, Set.indicator_of_notMem (by simpa using hm), zero_add]
        · rw [ite_eq_right hm, Set.indicator_of_mem (by simpa using hm),
            ← ENNReal.ofReal_add (sub_nonneg.2 hMf_le) hMf_nn, sub_add_cancel]
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.prod_const]
      by_cases hU : ω ∈ ⋂ m ∈ U, (Fresh m)ᶜ
      · rw [Set.indicator_of_mem hU, mul_one]
        have hf : ∀ m ∈ U, (Fresh m)ᶜ.indicator (fun _ => dM) ω = dM := fun m hm =>
          Set.indicator_of_mem (Set.mem_iInter₂.1 hU m hm) _
        rw [Finset.prod_congr rfl hf, Finset.prod_const, mul_comm]
      · rw [Set.indicator_of_notMem hU, mul_zero]
        simp only [Set.mem_iInter, not_forall] at hU
        obtain ⟨m₀, hm₀, hnot⟩ := hU
        rw [Finset.prod_eq_zero hm₀ (Set.indicator_of_notMem hnot _), zero_mul]
    simp_rw [hsplit]
    have hm_U : ∀ U ∈ S.powerset, AEMeasurable (fun ω => aM ^ (S \ U).card * dM ^ U.card
        * (⋂ m ∈ U, (Fresh m)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω) P := fun U _ =>
      (measurable_const.mul (measurable_const.indicator
        (Finset.measurableSet_biInter U fun m _ => (hm_Fresh m).compl))).aemeasurable
    rw [lintegral_finset_sum_aem P S.powerset _ hm_U]
    calc ∑ U ∈ S.powerset, ∫⁻ ω, aM ^ (S \ U).card * dM ^ U.card
            * (⋂ m ∈ U, (Fresh m)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
        = ∑ U ∈ S.powerset, aM ^ (S \ U).card * dM ^ U.card * P (⋂ m ∈ U, (Fresh m)ᶜ) := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [lintegral_const_mul _ (measurable_const.indicator
                (Finset.measurableSet_biInter U fun m _ => (hm_Fresh m).compl)),
            lintegral_indicator_const
              (Finset.measurableSet_biInter U fun m _ => (hm_Fresh m).compl), one_mul]
      _ ≤ ∑ U ∈ S.powerset, aM ^ (S \ U).card * dM ^ U.card * ENNReal.ofReal p_nr ^ U.card :=
          Finset.sum_le_sum fun U hU =>
            mul_le_mul_right (hnotFresh_sub U (Finset.mem_powerset.1 hU)) _
      _ = ∑ U ∈ S.powerset, (∏ _m ∈ U, (dM * ENNReal.ofReal p_nr)) * (∏ _m ∈ S \ U, aM) := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.prod_const, Finset.prod_const, mul_pow]; ring
      _ = ∏ _m ∈ S, (dM * ENNReal.ofReal p_nr + aM) :=
          (Finset.prod_add (fun _ => dM * ENNReal.ofReal p_nr) (fun _ => aM) S).symm
      _ = ENNReal.ofReal ((1 - p_nr) * M_fresh + p_nr * w (Fin.last L)) ^ S.card := by
          rw [Finset.prod_const]; congr 1
          rw [← ENNReal.ofReal_mul (sub_nonneg.2 hMf_le),
            ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hMf_le) hpnr0) hMf_nn]
          congr 1; ring
  calc ∫⁻ ω, (∏ m ∈ S, ENNReal.ofReal (stepWeight c w (S3 ω (u m) - S3 ω (u (m + 1))))) ∂P
      ≤ ∫⁻ ω, ∑' g : idxType, (idx ⁻¹' {g}).indicator (fun ω =>
          ENNReal.ofReal (w (Fin.last L)) ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
          * ∏ m ∈ Finset.univ.filter fun m : S => (g m).2.2 = true, valAt g m ω) ω ∂P :=
        lintegral_mono hpart
    _ = ∑' g : idxType, ∫⁻ ω, (idx ⁻¹' {g}).indicator (fun ω =>
          ENNReal.ofReal (w (Fin.last L)) ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
          * ∏ m ∈ Finset.univ.filter fun m : S => (g m).2.2 = true, valAt g m ω) ω ∂P :=
        lintegral_tsum fun g => (hm_term g).aemeasurable
    _ ≤ ∑' g : idxType, P (idx ⁻¹' {g})
          * (ENNReal.ofReal (w (Fin.last L))
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = false).card
            * ENNReal.ofReal M_fresh
              ^ (Finset.univ.filter fun m : S => (g m).2.2 = true).card) :=
        tsum_le_tsum hterm_le
    _ = ∫⁻ ω, ∏ m ∈ S, (if ω ∈ Fresh m then ENNReal.ofReal M_fresh
          else ENNReal.ofReal (w (Fin.last L))) ∂P := hrecomb
    _ ≤ ENNReal.ofReal ((1 - p_nr) * M_fresh + p_nr * w (Fin.last L)) ^ S.card := hfresh_bound

end ExpDiffTails

/-! ## Section 2 — Variable-Set `ChosenMessages`, `K`-Fold Hölder, and `MaskInvariant` Coupling -/

section HolderAndMaskInv

variable {H : Type} {R : ℕ}

private theorem measure_chosen_sentIn_vary_le_aux [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {A : κ → Set (ℝ × Bool)} (hA : ∀ a, MeasurableSet (A a))
    {p : κ → ℝ≥0∞} (hp : ∀ a, drawLaw f (x a).link (A a) ≤ p a) :
    ∀ n (U : Finset κ) (S : Set T) (F : Set (Draw H R)),
      U.card = n → IsUpperSet S → MeasurableSet F → (∀ t ∈ S, KnownAt (q t) F) →
      P {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn S (A a)}
        ≤ P {ω | D ω ∈ F} * ∏ a ∈ U, p a
  | 0, U, _, F, hU, _, _, _ => by
      rw [Finset.card_eq_zero.1 hU, Finset.prod_empty, mul_one]
      exact measure_mono fun ω h => h.1
  | n + 1, U, S, F, hU, hS, _, hF => by
      let G : U × T → Set (Draw H R) := fun i =>
        {d | i.2 ∈ S} ∩ (F ∩ (x i.1).isAt i.2)
          ∩ ⋂ (b : U.erase i.1.1) (t' : {t' : T // t' ≤ i.2 ∧ t' ∈ S}), ((x b.1).isAt t'.1)ᶜ
      have hGknown : ∀ i : U × T, KnownAt (q i.2) (G i) := fun i => by
        by_cases hi : i.2 ∈ S
        · have huniv : {d : Draw H R | i.2 ∈ S} = Set.univ := Set.eq_univ_of_forall fun _ => hi
          simp only [G, huniv, Set.univ_inter]
          refine KnownAt.inter (hq _) (KnownAt.inter (hq _) (hF _ hi) ((x i.1).known i.2))
            (KnownAt.iInter (hq _) fun b => KnownAt.iInter (hq _) fun t' => KnownAt.compl (hq _) ?_)
          exact KnownAt.mono (fun d => hmono d t'.2.1) (hq _) (hq _) ((x b.1).known t'.1)
        · have hempty : G i = ∅ := Set.eq_empty_of_forall_notMem fun d hd => hi hd.1.1
          rw [hempty]; exact ⟨MeasurableSet.empty, fun _ _ => by simp⟩
      have hGx : ∀ i : U × T, G i ⊆ (x i.1).isAt i.2 := fun i d hd => hd.1.2.2
      have hGS : ∀ (i : U × T) d, d ∈ G i → i.2 ∈ S := fun i d hd => hd.1.1
      have hGF : ∀ i : U × T, G i ⊆ F := fun i d hd => hd.1.2.1
      have hGout : ∀ (i : U × T) d, d ∈ G i → ∀ b ∈ U, b ≠ i.1.1 → ∀ t' ≤ i.2, t' ∈ S →
          d ∉ (x b).isAt t' := fun i d hd b hb hbi t' ht' hS' =>
        Set.mem_iInter.1 (Set.mem_iInter.1 hd.2 ⟨b, Finset.mem_erase.2 ⟨hbi, hb⟩⟩) ⟨t', ht', hS'⟩
      have hdisj : Pairwise (Function.onFun Disjoint G) := by
        rintro ⟨a, t⟩ ⟨b, t'⟩ hne
        refine Set.disjoint_left.2 fun d hd hd' => ?_
        by_cases hab : a = b
        · subst hab
          have htt : t ≠ t' := fun h => hne (by rw [h])
          exact Set.disjoint_left.1 ((x a).unique t t' htt) (hGx _ hd) (hGx _ hd')
        · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          rcases le_total t t' with h | h
          · exact hGout (b, t') d hd' a.1 a.2 hab' t h (hGS _ _ hd) (hGx _ hd)
          · exact hGout (a, t) d hd b.1 b.2 hab'.symm t' h (hGS _ _ hd') (hGx _ hd')
      set B : U × T → Set (Draw H R) := fun i =>
        G i ∩ {d | drawOf (x i.1).link (q i.2 d (x i.1).link) d ∈ A i.1.1}
      have hcover : {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn S (A a)}
          ⊆ ⋃ i : U × T, {ω | D ω ∈ B i
            ∧ ∀ b ∈ U.erase i.1.1, D ω ∈ (x b).sentIn (S ∩ Set.Ioi i.2) (A b)} := by
        rintro ω ⟨hωF, hω⟩
        have hUne : U.Nonempty := Finset.card_pos.1 (by omega)
        have : Nonempty T := ⟨(hω _ hUne.choose_spec).choose⟩
        choose! τ hτS hτat hτA using hω
        obtain ⟨a, haU, hamin⟩ := U.exists_min_image τ hUne
        have hlt : ∀ b ∈ U, b ≠ a → τ a < τ b := fun b hb hba => by
          refine lt_of_le_of_ne (hamin b hb) fun heq => ?_
          have h1 := hτat a haU
          rw [heq] at h1
          exact Set.disjoint_left.1 (hdis a b (Ne.symm hba) (τ b)) h1 (hτat b hb)
        refine Set.mem_iUnion.2 ⟨(⟨a, haU⟩, τ a),
          ⟨⟨⟨hτS a haU, ⟨hωF, hτat a haU⟩⟩, ?_⟩, hτA a haU⟩, fun b hb => ?_⟩
        · refine Set.mem_iInter.2 fun b => Set.mem_iInter.2 fun t' hmem => ?_
          obtain ⟨hba, hbU⟩ := Finset.mem_erase.1 b.2
          have heq : t'.1 = τ b.1 := by
            by_contra hne
            exact Set.disjoint_left.1 ((x b.1).unique _ _ hne) hmem (hτat b.1 hbU)
          exact absurd t'.2.1 (not_le.2 (heq ▸ hlt b.1 hbU hba))
        · obtain ⟨hba, hbU⟩ := Finset.mem_erase.1 hb
          exact ⟨τ b, ⟨hτS b hbU, hlt b hbU hba⟩, hτat b hbU, hτA b hbU⟩
      have hone : ∀ i : U × T, P {ω | D ω ∈ B i
            ∧ ∀ b ∈ U.erase i.1.1, D ω ∈ (x b).sentIn (S ∩ Set.Ioi i.2) (A b)}
          ≤ P {ω | D ω ∈ G i} * ∏ a ∈ U, p a := fun i => by
        have hBm : MeasurableSet (B i) := by
          have h : Measurable fun d : Draw H R =>
              drawOf (x i.1).link (q i.2 d (x i.1).link) d :=
            (measurable_from_prod_countable_left (f := fun p : Draw H R × ℕ =>
              drawOf (x i.1).link p.2 p.1) fun n => measurable_drawOf (x i.1).link n).comp
              (measurable_id.prodMk ((measurable_pi_apply (x i.1).link).comp (hqm i.2)))
          exact (hGknown i).measurable.inter (h (hA i.1.1))
        have h1 := measure_chosen_sentIn_vary_le_aux hD hq hqm hmono x hdis hA hp n
          (U.erase i.1.1) (S ∩ Set.Ioi i.2) (B i)
          (by rw [Finset.card_erase_of_mem i.1.2, hU]; rfl) (hS.inter (IsUpperSet.Ioi i.2)) hBm
          fun t ht => (x i.1).knownAt_after hq hqm hmono ht.2 (hGknown i) (hGx i) (hA i.1.1)
        have h2 : P {ω | D ω ∈ B i} ≤ P {ω | D ω ∈ G i} * p i.1 := by
          have h := measure_known_inter_draw_eq hD (hGknown i) (hqm i.2) (x i.1).link (hA i.1.1)
          exact h.le.trans (mul_le_mul' le_rfl (hp i.1))
        refine h1.trans ((mul_le_mul' h2 le_rfl).trans_eq ?_)
        rw [mul_assoc, Finset.mul_prod_erase U p i.1.2]
      have hnull : ∀ i : U × T, NullMeasurableSet {ω | D ω ∈ G i} P := fun i =>
        hD.aemeasurable.nullMeasurable (hGknown i).measurable
      calc P {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn S (A a)}
          ≤ ∑' i : U × T, P {ω | D ω ∈ B i
              ∧ ∀ b ∈ U.erase i.1.1, D ω ∈ (x b).sentIn (S ∩ Set.Ioi i.2) (A b)} :=
            (measure_mono hcover).trans (measure_iUnion_le _)
        _ ≤ ∑' i : U × T, P {ω | D ω ∈ G i} * ∏ a ∈ U, p a := tsum_le_tsum hone
        _ = (∑' i : U × T, P {ω | D ω ∈ G i}) * ∏ a ∈ U, p a := ENNReal.tsum_mul_right
        _ ≤ P {ω | D ω ∈ F} * ∏ a ∈ U, p a := by
            refine mul_le_mul' ?_ le_rfl
            refine (tsum_meas_le_meas_iUnion_of_disjoint₀ P hnull fun i j hij =>
              ((hdisj hij).preimage D).aedisjoint).trans (measure_mono ?_)
            exact Set.iUnion_subset fun i ω hω => hGF i hω

/-- **Variable-set `ChosenMessages` independence (`measure_chosen_sentIn_vary_le`):**
generalizes `measure_chosen_sentIn_le` to allow a distinct measurable target set `A a` for each
chosen message `x a`. -/
theorem measure_chosen_sentIn_vary_le [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {A : κ → Set (ℝ × Bool)} (hA : ∀ a, MeasurableSet (A a))
    {p : κ → ℝ≥0∞} (hp : ∀ a, drawLaw f (x a).link (A a) ≤ p a)
    (U : Finset κ) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn Set.univ (A a)}
      ≤ P {ω | D ω ∈ F} * ∏ a ∈ U, p a :=
  measure_chosen_sentIn_vary_le_aux hD hq hqm hmono x hdis hA hp U.card U Set.univ F rfl
    isUpperSet_univ hF.1 fun t _ => hF.knownAt (hq t)

private theorem ennreal_finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

/-- **`K`-fold Hölder inequality on `ℝ≥0∞` (`lintegral_prod_rpow_inv_le`):**
for `1 ≤ K` and `K` `AEMeasurable` functions `f : Fin K → Ω → ℝ≥0∞`,
`∫⁻ ω, ∏ r : Fin K, f r ω ^ (K : ℝ)⁻¹ ∂P ≤ ∏ r : Fin K, (∫⁻ ω, f r ω ∂P) ^ (K : ℝ)⁻¹`. -/
theorem lintegral_prod_rpow_inv_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} :
    ∀ {K : ℕ}, 1 ≤ K → ∀ (f : Fin K → Ω → ℝ≥0∞), (∀ r, AEMeasurable (f r) P) →
      ∫⁻ ω, (∏ r : Fin K, f r ω ^ (K : ℝ)⁻¹) ∂P
        ≤ ∏ r : Fin K, (∫⁻ ω, f r ω ∂P) ^ (K : ℝ)⁻¹
  | 0, hK, _, _ => absurd hK (by omega)
  | 1, _, f, _ => by
      simp only [Nat.cast_one, inv_one, ENNReal.rpow_one, Fin.prod_univ_one]; exact le_rfl
  | k + 2, _, f, hf => by
      have hk1 : 1 ≤ k + 1 := by omega
      have hKpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      set p : ℝ := ((k + 2 : ℕ) : ℝ)
      set q : ℝ := ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
      have hpq : p.HolderConjugate q := by
        refine Real.holderConjugate_iff.2 ⟨by dsimp only [p]; push_cast; linarith, ?_⟩
        dsimp only [p, q]; field_simp [hKpos.ne', hkpos.ne']; push_cast; ring
      let g : Ω → ℝ≥0∞ := fun ω => f 0 ω ^ p⁻¹
      let h : Ω → ℝ≥0∞ := fun ω => ∏ r : Fin (k + 1), f r.succ ω ^ p⁻¹
      have hsplit : ∀ ω, (∏ r : Fin (k + 2), f r ω ^ p⁻¹) = g ω * h ω := fun ω => by
        rw [Fin.prod_univ_succ]
      simp_rw [hsplit]
      have hmg : AEMeasurable g P := (hf 0).pow_const _
      have hmh : AEMeasurable h P :=
        Finset.aemeasurable_fun_prod _ fun r _ => (hf r.succ).pow_const _
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hmg hmh
      have hg_eq : (∫⁻ ω, g ω ^ p ∂P) ^ (1 / p) = (∫⁻ ω, f 0 ω ∂P) ^ p⁻¹ := by
        have hgp : ∀ ω, g ω ^ p = f 0 ω := fun ω => by
          dsimp only [g]; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hKpos.ne', ENNReal.rpow_one]
        simp_rw [hgp, one_div]
      have hh_eq : ∀ ω, h ω ^ q = ∏ r : Fin (k + 1), f r.succ ω ^ ((k + 1 : ℕ) : ℝ)⁻¹ := fun ω => by
        dsimp only [h]
        rw [ennreal_finset_prod_rpow _ _ (by dsimp only [q]; positivity)]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← ENNReal.rpow_mul]; congr 1
        dsimp only [p, q]; field_simp [hKpos.ne', hkpos.ne']
      have hih := lintegral_prod_rpow_inv_le hk1 (fun r => f r.succ) (fun r => hf r.succ)
      have hq_pos : 0 ≤ 1 / q := by dsimp only [q]; positivity
      have hh_le : (∫⁻ ω, h ω ^ q ∂P) ^ (1 / q)
          ≤ ∏ r : Fin (k + 1), (∫⁻ ω, f r.succ ω ∂P) ^ p⁻¹ := by
        simp_rw [hh_eq]
        calc (∫⁻ ω, ∏ r : Fin (k + 1), f r.succ ω ^ ((k + 1 : ℕ) : ℝ)⁻¹ ∂P) ^ (1 / q)
            ≤ (∏ r : Fin (k + 1), (∫⁻ ω, f r.succ ω ∂P) ^ ((k + 1 : ℕ) : ℝ)⁻¹) ^ (1 / q) :=
              ENNReal.rpow_le_rpow hih hq_pos
          _ = ∏ r : Fin (k + 1), (∫⁻ ω, f r.succ ω ∂P) ^ p⁻¹ := by
              rw [ennreal_finset_prod_rpow _ _ hq_pos]
              refine Finset.prod_congr rfl fun r _ => ?_
              rw [← ENNReal.rpow_mul]; congr 1
              dsimp only [p, q]; field_simp [hKpos.ne', hkpos.ne']
      calc ∫⁻ ω, g ω * h ω ∂P
          ≤ (∫⁻ ω, g ω ^ p ∂P) ^ (1 / p) * (∫⁻ ω, h ω ^ q ∂P) ^ (1 / q) := hH
        _ ≤ (∫⁻ ω, f 0 ω ∂P) ^ p⁻¹ * ∏ r : Fin (k + 1), (∫⁻ ω, f r.succ ω ∂P) ^ p⁻¹ := by
            rw [hg_eq]; exact mul_le_mul_right hh_le _
        _ = ∏ r : Fin (k + 2), (∫⁻ ω, f r ω ∂P) ^ p⁻¹ :=
            (Fin.prod_univ_succ fun r : Fin (k + 2) => (∫⁻ ω, f r ω ∂P) ^ p⁻¹).symm

open Classical in
/-- **Exact binomial MGF bound for a sub-product sequence (`lintegral_exp_sum_of_subproduct_le`):**
if `P (⋂ i ∈ U, B i) ≤ ∏ i ∈ U, q i` for all `U ⊆ S`, then for every `θ ≥ 0`:
`∫⁻ ω, ofReal (exp (θ * ∑ i ∈ S, if ω ∈ B i then 1 else 0)) ∂P`
`≤ ∏ i ∈ S, (1 + q i * ofReal (exp θ - 1))`. -/
theorem lintegral_exp_sum_of_subproduct_le {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset ι} {B : ι → Set Ω}
    (hBm : ∀ i ∈ S, MeasurableSet (B i)) {q : ι → ℝ≥0∞}
    (hsub : ∀ U ⊆ S, P (⋂ i ∈ U, B i) ≤ ∏ i ∈ U, q i) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ∑ i ∈ S, if ω ∈ B i then (1 : ℝ) else 0)) ∂P
      ≤ ∏ i ∈ S, (1 + q i * ENNReal.ofReal (Real.exp θ - 1)) := by
  have he1 : 0 ≤ Real.exp θ - 1 := sub_nonneg.2 (Real.one_le_exp hθ)
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp θ - 1)
  have hprod_eq : ∀ ω, ENNReal.ofReal (Real.exp (θ * ∑ i ∈ S, if ω ∈ B i then (1 : ℝ) else 0))
      = ∑ U ∈ S.powerset, c ^ U.card * (⋂ i ∈ U, B i).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    have h1 : ENNReal.ofReal (Real.exp (θ * ∑ i ∈ S, if ω ∈ B i then (1 : ℝ) else 0))
        = ∏ i ∈ S, (1 + (B i).indicator (fun _ => c) ω) := by
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : ω ∈ B i
      · rw [ite_eq_left hi, Set.indicator_of_mem hi, mul_one, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one he1, add_sub_cancel]
      · rw [ite_eq_right hi, Set.indicator_of_notMem hi, mul_zero, Real.exp_zero,
          ENNReal.ofReal_one, add_zero]
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : ω ∈ ⋂ i ∈ U, B i
    · rw [Set.indicator_of_mem hU, mul_one]
      have hfac : ∀ i ∈ U, (B i).indicator (fun _ => c) ω = c := fun i hi =>
        Set.indicator_of_mem (Set.mem_iInter₂.1 hU i hi) _
      rw [Finset.prod_congr rfl hfac, Finset.prod_const]
    · rw [Set.indicator_of_notMem hU, mul_zero]
      simp only [Set.mem_iInter, not_forall] at hU
      obtain ⟨i₀, hi₀, hnot⟩ := hU
      exact Finset.prod_eq_zero hi₀ (Set.indicator_of_notMem hnot _)
  simp_rw [hprod_eq]
  have hm_term : ∀ U ∈ S.powerset, AEMeasurable (fun ω =>
      c ^ U.card * (⋂ i ∈ U, B i).indicator (fun _ => (1 : ℝ≥0∞)) ω) P := fun U hU =>
    (measurable_const.mul (measurable_const.indicator
      (Finset.measurableSet_biInter U fun i hi =>
        hBm i (Finset.mem_powerset.1 hU hi)))).aemeasurable
  rw [lintegral_finset_sum_aem P S.powerset _ hm_term]
  calc ∑ U ∈ S.powerset,
        ∫⁻ ω, c ^ U.card * (⋂ i ∈ U, B i).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
      = ∑ U ∈ S.powerset, c ^ U.card * P (⋂ i ∈ U, B i) := by
        refine Finset.sum_congr rfl fun U hU => ?_
        have hUm := Finset.measurableSet_biInter U fun i hi => hBm i (Finset.mem_powerset.1 hU hi)
        rw [lintegral_const_mul _ (measurable_const.indicator hUm),
          lintegral_indicator_const hUm, one_mul]
    _ ≤ ∑ U ∈ S.powerset, c ^ U.card * ∏ i ∈ U, q i :=
        Finset.sum_le_sum fun U hU => mul_le_mul_right (hsub U (Finset.mem_powerset.1 hU)) _
    _ = ∑ U ∈ S.powerset, ∏ i ∈ U, (q i * c) := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
    _ = ∏ i ∈ S, (1 + q i * c) :=
        (Finset.prod_one_add (f := fun i => q i * c) S).symm

open Classical in
/-- **`K`-fold Hölder stride MGF bound (`lintegral_exp_sum_stride_holder_le`):**
if `1 ≤ K` and each stride class `r : Fin K` of `Finset.range M` satisfies a sub-product bound
with uniform parameter `q` (`0 ≤ q ≤ 1`), then for every `θ ≥ 0`:
`∫⁻ ω, ofReal (exp (θ * ∑ i ∈ range M, if ω ∈ B i then 1 else 0)) ∂P`
`≤ ofReal ((1 - q + q * exp (K * θ)) ^ ((M : ℝ) / K))`. -/
theorem lintegral_exp_sum_stride_holder_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K M : ℕ} (hK : 1 ≤ K) {B : ℕ → Set Ω}
    (hBm : ∀ i < M, MeasurableSet (B i)) {q : ℝ} (hq0 : 0 ≤ q)
    (hsub : ∀ (r : Fin K) (U : Finset ℕ),
      U ⊆ (Finset.range M).filter (fun i => i % K = r.1) →
      P (⋂ i ∈ U, B i) ≤ (ENNReal.ofReal q) ^ U.card)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ∑ i ∈ Finset.range M, if ω ∈ B i then (1 : ℝ) else 0)) ∂P
      ≤ ENNReal.ofReal ((1 - q + q * Real.exp ((K : ℝ) * θ)) ^ ((M : ℝ) / (K : ℝ))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let S : Fin K → Finset ℕ := fun r => (Finset.range M).filter (fun i => i % K = r.1)
  let f : Fin K → Ω → ℝ≥0∞ := fun r ω =>
    ENNReal.ofReal (Real.exp ((K : ℝ) * θ * ∑ i ∈ S r, if ω ∈ B i then (1 : ℝ) else 0))
  have hpart : ∀ ω,
      ENNReal.ofReal (Real.exp (θ * ∑ i ∈ Finset.range M, if ω ∈ B i then (1 : ℝ) else 0))
        = ∏ r : Fin K, f r ω ^ (K : ℝ)⁻¹ := fun ω => by
    have hsum_part : ∑ i ∈ Finset.range M, (if ω ∈ B i then (1 : ℝ) else 0)
        = ∑ r : Fin K, ∑ i ∈ S r, (if ω ∈ B i then (1 : ℝ) else 0) := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) S := fun r₁ _ r₂ _ hne =>
        Finset.disjoint_filter.2 fun i _ h1 h2 => hne (Fin.ext (h1.symm.trans h2))
      have hunion : (Finset.univ : Finset (Fin K)).biUnion S = Finset.range M := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
        exact ⟨fun ⟨_, h, _⟩ => h, fun hi => ⟨⟨i % K, Nat.mod_lt i hK⟩, hi, rfl⟩⟩
      rw [← Finset.sum_biUnion hdisj, hunion]
    rw [hsum_part, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun r _ => ?_
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; field_simp [hKpos.ne']
  have hmf : ∀ r : Fin K, AEMeasurable (f r) P := fun r =>
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i hi =>
        measurable_const.ite (hBm i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1))
          measurable_const)))).aemeasurable
  have hbase_eq : 1 + ENNReal.ofReal q * ENNReal.ofReal (Real.exp ((K : ℝ) * θ) - 1)
      = ENNReal.ofReal (1 - q + q * Real.exp ((K : ℝ) * θ)) := by
    have he1 : 0 ≤ Real.exp ((K : ℝ) * θ) - 1 :=
      sub_nonneg.2 (Real.one_le_exp (mul_nonneg hKpos.le hθ))
    rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hq0 he1)]
    congr 1; ring
  have hbase_pos : 0 < 1 - q + q * Real.exp ((K : ℝ) * θ) := by
    have : 1 ≤ Real.exp ((K : ℝ) * θ) := Real.one_le_exp (mul_nonneg hKpos.le hθ)
    nlinarith
  have hSr : ∀ r : Fin K, ∫⁻ ω, f r ω ∂P
      ≤ ENNReal.ofReal (1 - q + q * Real.exp ((K : ℝ) * θ)) ^ (S r).card := fun r => by
    have h1 := lintegral_exp_sum_of_subproduct_le
      (fun i hi => hBm i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1))
      (q := fun _ => ENNReal.ofReal q)
      (fun U hU => by simpa [Finset.prod_const] using hsub r U hU)
      (mul_nonneg hKpos.le hθ)
    simpa [f, hbase_eq, Finset.prod_const] using h1
  have hcard_sum : ∑ r : Fin K, (S r).card = M := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) S := fun r₁ _ r₂ _ hne =>
      Finset.disjoint_filter.2 fun i _ h1 h2 => hne (Fin.ext (h1.symm.trans h2))
    have hunion : (Finset.univ : Finset (Fin K)).biUnion S = Finset.range M := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
      exact ⟨fun ⟨_, h, _⟩ => h, fun hi => ⟨⟨i % K, Nat.mod_lt i hK⟩, hi, rfl⟩⟩
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_range]
  simp_rw [hpart]
  calc ∫⁻ ω, ∏ r : Fin K, f r ω ^ (K : ℝ)⁻¹ ∂P
      ≤ ∏ r : Fin K, (∫⁻ ω, f r ω ∂P) ^ (K : ℝ)⁻¹ := lintegral_prod_rpow_inv_le hK f hmf
    _ ≤ ∏ r : Fin K, (ENNReal.ofReal (1 - q + q * Real.exp ((K : ℝ) * θ)) ^ (S r).card)
          ^ (K : ℝ)⁻¹ :=
        Finset.prod_le_prod fun r _ => ENNReal.rpow_le_rpow (hSr r) (inv_nonneg.2 hKpos.le)
    _ = ∏ r : Fin K, ENNReal.ofReal
          ((1 - q + q * Real.exp ((K : ℝ) * θ)) ^ (((S r).card : ℝ) / (K : ℝ))) := by
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← ENNReal.ofReal_pow hbase_pos.le,
          ENNReal.ofReal_rpow_of_pos (pow_pos hbase_pos _),
          ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le, div_eq_mul_inv]
    _ = ENNReal.ofReal ((1 - q + q * Real.exp ((K : ℝ) * θ)) ^ ((M : ℝ) / (K : ℝ))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.rpow_nonneg hbase_pos.le _,
          ← Real.rpow_sum_of_pos hbase_pos, ← Finset.sum_div, ← Nat.cast_sum, hcard_sum]

open Classical in
/-- **Set-restricted MGF coupling of a `MaskInvariant` event with variable-set `ChosenMessages`**
(`lintegral_set_exp_sum_of_maskInv_vary_le`):
for any `MaskInvariant` set `F`, finite `S`, disjoint `ChosenMessage`s `x`, and measurable target
sets `A a` of law `≤ p a`, for every `θ ≥ 0`:
`∫⁻ ω in D ⁻¹' F, ofReal (exp (θ * ∑ a ∈ S, 1_{sentIn (A a)})) ∂P`
`≤ P (D ⁻¹' F) * ∏ a ∈ S, (1 + p a * ofReal (exp θ - 1))`. -/
theorem lintegral_set_exp_sum_of_maskInv_vary_le [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {A : κ → Set (ℝ × Bool)} (hA : ∀ a, MeasurableSet (A a))
    {p : κ → ℝ≥0∞} (hp : ∀ a, drawLaw f (x a).link (A a) ≤ p a)
    {F : Set (Draw H R)} (hF : MaskInvariant F) (S : Finset κ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ω in D ⁻¹' F, ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
        if D ω ∈ (x a).sentIn Set.univ (A a) then (1 : ℝ) else 0)) ∂P
      ≤ P (D ⁻¹' F) * ∏ a ∈ S, (1 + p a * ENNReal.ofReal (Real.exp θ - 1)) := by
  have he1 : 0 ≤ Real.exp θ - 1 := sub_nonneg.2 (Real.one_le_exp hθ)
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp θ - 1)
  have hsentM : ∀ a, MeasurableSet ((x a).sentIn Set.univ (A a)) := fun a => by
    have heq : (x a).sentIn Set.univ (A a)
        = ⋃ t : T, (x a).isAt t ∩ {d | drawOf (x a).link (q t d (x a).link) d ∈ A a} := by
      ext d; simp [ChosenMessage.sentIn]
    rw [heq]
    refine MeasurableSet.iUnion fun t => ((x a).known t).measurable.inter ?_
    have hdraw : Measurable fun d : Draw H R => drawOf (x a).link (q t d (x a).link) d :=
      (measurable_from_prod_countable_left (f := fun z : Draw H R × ℕ =>
        drawOf (x a).link z.2 z.1) fun n => measurable_drawOf (x a).link n).comp
        (measurable_id.prodMk ((measurable_pi_apply (x a).link).comp (hqm t)))
    exact hdraw (hA a)
  have hprod_eq : ∀ ω, (D ⁻¹' F).indicator (fun ω => ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
          if D ω ∈ (x a).sentIn Set.univ (A a) then (1 : ℝ) else 0))) ω
      = ∑ U ∈ S.powerset, c ^ U.card
          * (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))).indicator
              (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
    have h1 : ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
          if D ω ∈ (x a).sentIn Set.univ (A a) then (1 : ℝ) else 0))
        = ∏ a ∈ S, (1 + (D ⁻¹' (x a).sentIn Set.univ (A a)).indicator (fun _ => c) ω) := by
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : D ω ∈ (x a).sentIn Set.univ (A a)
      · rw [ite_eq_left ha,
          Set.indicator_of_mem (show ω ∈ D ⁻¹' (x a).sentIn Set.univ (A a) from ha), mul_one,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one he1, add_sub_cancel]
      · rw [ite_eq_right ha,
          Set.indicator_of_notMem (show ω ∉ D ⁻¹' (x a).sentIn Set.univ (A a) from ha), mul_zero,
          Real.exp_zero, ENNReal.ofReal_one, add_zero]
    by_cases hωF : D ω ∈ F
    · rw [Set.indicator_of_mem (show ω ∈ D ⁻¹' F from hωF), h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hU : D ω ∈ ⋂ a ∈ U, (x a).sentIn Set.univ (A a)
      · have hmem : ω ∈ D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a)) := ⟨hωF, hU⟩
        rw [Set.indicator_of_mem hmem, mul_one]
        have hfac : ∀ a ∈ U,
            (D ⁻¹' (x a).sentIn Set.univ (A a)).indicator (fun _ => c) ω = c := fun a ha =>
          Set.indicator_of_mem
            (show ω ∈ D ⁻¹' (x a).sentIn Set.univ (A a) from Set.mem_iInter₂.1 hU a ha) _
        rw [Finset.prod_congr rfl hfac, Finset.prod_const]
      · have hnot : ω ∉ D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a)) := fun h => hU h.2
        rw [Set.indicator_of_notMem hnot, mul_zero]
        simp only [Set.mem_iInter, not_forall] at hU
        obtain ⟨a₀, ha₀, hna⟩ := hU
        exact Finset.prod_eq_zero ha₀
          (Set.indicator_of_notMem (show ω ∉ D ⁻¹' (x a₀).sentIn Set.univ (A a₀) from hna) _)
    · rw [Set.indicator_of_notMem (show ω ∉ D ⁻¹' F from hωF)]
      exact (Finset.sum_eq_zero fun U _ => by
        rw [Set.indicator_of_notMem (fun (h : ω ∈ D ⁻¹' (F ∩ _)) => hωF h.1), mul_zero]).symm
  have hF_nm : NullMeasurableSet (D ⁻¹' F) P := hD.aemeasurable.nullMeasurable hF.1
  rw [← lintegral_indicator₀ hF_nm]
  simp_rw [hprod_eq]
  have hUm : ∀ U : Finset κ,
      NullMeasurableSet (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))) P := fun U =>
    hD.aemeasurable.nullMeasurable
      (hF.1.inter (Finset.measurableSet_biInter U fun a _ => hsentM a))
  have hm_term : ∀ U ∈ S.powerset, AEMeasurable (fun ω => c ^ U.card
      * (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))).indicator
          (fun _ => (1 : ℝ≥0∞)) ω) P := fun U _ =>
    aemeasurable_const.mul (aemeasurable_const.indicator₀ (hUm U))
  rw [lintegral_finset_sum_aem P S.powerset _ hm_term]
  calc ∑ U ∈ S.powerset, ∫⁻ ω, c ^ U.card
          * (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))).indicator
              (fun _ => (1 : ℝ≥0∞)) ω ∂P
      = ∑ U ∈ S.powerset, c ^ U.card
          * P (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))) := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [lintegral_const_mul'' _ (aemeasurable_const.indicator₀ (hUm U)),
          lintegral_indicator₀ (hUm U), setLIntegral_one]
    _ ≤ ∑ U ∈ S.powerset, c ^ U.card * (P (D ⁻¹' F) * ∏ a ∈ U, p a) := by
        refine Finset.sum_le_sum fun U _ => mul_le_mul_right ?_ _
        have hset : D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))
            = {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn Set.univ (A a)} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        rw [hset]
        exact measure_chosen_sentIn_vary_le hD hq hqm hmono x hdis hA hp U hF
    _ = P (D ⁻¹' F) * ∑ U ∈ S.powerset, ∏ a ∈ U, (p a * c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
    _ = P (D ⁻¹' F) * ∏ a ∈ S, (1 + p a * c) := by
        rw [Finset.prod_one_add (f := fun a => p a * c) S]

open Classical in
/-- **Finite-bin `MaskInvariant` coupling with `ChosenMessages`**
(`lintegral_set_exp_sum_of_maskInv_bins_le`):
for any `MaskInvariant` set `G`, finite `S`, disjoint `ChosenMessage`s `x`, finite bin function
`bin : κ → Draw H R → β` with `MaskInvariant` fibers, and per-bin measurable target sets
`A : κ → β → Set (ℝ × Bool)` of law `≤ p a b`, for every `θ ≥ 0`:
`∫⁻ ω in D ⁻¹' G, ofReal (exp (θ * ∑ a ∈ S, 1_{sentIn (A a (bin a (D ω)))})) ∂P`
`≤ ∫⁻ ω in D ⁻¹' G, ∏ a ∈ S, (1 + p a (bin a (D ω)) * ofReal (exp θ - 1)) ∂P`. -/
theorem lintegral_set_exp_sum_of_maskInv_bins_le [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ β : Type} [DecidableEq κ] [Fintype β]
    [DecidableEq β] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {bin : κ → Draw H R → β} (hbinM : ∀ a b, MaskInvariant {d | bin a d = b})
    {A : κ → β → Set (ℝ × Bool)} (hA : ∀ a b, MeasurableSet (A a b))
    {p : κ → β → ℝ≥0∞} (hp : ∀ a b, drawLaw f (x a).link (A a b) ≤ p a b)
    {G : Set (Draw H R)} (hG : MaskInvariant G) (S : Finset κ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ω in D ⁻¹' G, ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
        if D ω ∈ (x a).sentIn Set.univ (A a (bin a (D ω))) then (1 : ℝ) else 0)) ∂P
      ≤ ∫⁻ ω in D ⁻¹' G,
          (∏ a ∈ S, (1 + p a (bin a (D ω)) * ENNReal.ofReal (Real.exp θ - 1))) ∂P := by
  let F : (S → β) → Set (Draw H R) := fun v => G ∩ ⋂ a : S, {d | bin a.1 d = v a}
  have hFM : ∀ v : S → β, MaskInvariant (F v) := fun v =>
    ⟨hG.1.inter (MeasurableSet.iInter fun a => (hbinM a.1 (v a)).1), fun c d => by
      simp only [F, Set.mem_inter_iff, Set.mem_iInter, hG.2 c d,
        fun a : S => (hbinM a.1 (v a)).2 c d]⟩
  have hG_nm : NullMeasurableSet (D ⁻¹' G) P := hD.aemeasurable.nullMeasurable hG.1
  rw [← lintegral_indicator₀ hG_nm, ← lintegral_indicator₀ hG_nm]
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, _⟩
  · simp
  · by_cases hΩ : Nonempty Ω
    · let b₀ : β := bin a₀ (D hΩ.some)
      let vExt : (S → β) → κ → β := fun v a => if ha : a ∈ S then v ⟨a, ha⟩ else b₀
      have hL_eq : ∀ ω, (D ⁻¹' G).indicator (fun ω => ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
            if D ω ∈ (x a).sentIn Set.univ (A a (bin a (D ω))) then (1 : ℝ) else 0))) ω
          = ∑ v : S → β, (D ⁻¹' F v).indicator (fun ω => ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
              if D ω ∈ (x a).sentIn Set.univ (A a (vExt v a)) then (1 : ℝ) else 0))) ω := by
        intro ω
        by_cases hωG : D ω ∈ G
        · rw [Set.indicator_of_mem (show ω ∈ D ⁻¹' G from hωG)]
          let v₀ : S → β := fun a => bin a.1 (D ω)
          rw [Finset.sum_eq_single v₀ (fun v _ hv => by
              have hnot : ω ∉ D ⁻¹' F v := fun hmem =>
                hv (funext fun a => (Set.mem_iInter.1 hmem.2 a).symm)
              rw [Set.indicator_of_notMem hnot]) (fun h => absurd (Finset.mem_univ v₀) h)]
          have hmem0 : ω ∈ D ⁻¹' F v₀ := ⟨hωG, Set.mem_iInter.2 fun _ => rfl⟩
          rw [Set.indicator_of_mem hmem0]
          congr 3; refine Finset.sum_congr rfl fun a ha => by simp only [vExt, dite_eq_left ha, v₀]
        · rw [Set.indicator_of_notMem (show ω ∉ D ⁻¹' G from hωG)]
          exact (Finset.sum_eq_zero fun v _ =>
            Set.indicator_of_notMem (fun (h : ω ∈ D ⁻¹' F v) => hωG h.1) _).symm
      have hR_eq : ∀ ω, (D ⁻¹' G).indicator (fun ω =>
            ∏ a ∈ S, (1 + p a (bin a (D ω)) * ENNReal.ofReal (Real.exp θ - 1))) ω
          = ∑ v : S → β, (D ⁻¹' F v).indicator (fun _ =>
              ∏ a ∈ S, (1 + p a (vExt v a) * ENNReal.ofReal (Real.exp θ - 1))) ω := fun ω => by
        by_cases hωG : D ω ∈ G
        · rw [Set.indicator_of_mem (show ω ∈ D ⁻¹' G from hωG)]
          let v₀ : S → β := fun a => bin a.1 (D ω)
          rw [Finset.sum_eq_single v₀ (fun v _ hv => by
              have hnot : ω ∉ D ⁻¹' F v := fun hmem =>
                hv (funext fun a => (Set.mem_iInter.1 hmem.2 a).symm)
              rw [Set.indicator_of_notMem hnot]) (fun h => absurd (Finset.mem_univ v₀) h)]
          have hmem0 : ω ∈ D ⁻¹' F v₀ := ⟨hωG, Set.mem_iInter.2 fun _ => rfl⟩
          rw [Set.indicator_of_mem hmem0]
          refine Finset.prod_congr rfl fun a ha => by simp only [vExt, dite_eq_left ha, v₀]
        · rw [Set.indicator_of_notMem (show ω ∉ D ⁻¹' G from hωG)]
          exact (Finset.sum_eq_zero fun v _ =>
            Set.indicator_of_notMem (fun (h : ω ∈ D ⁻¹' F v) => hωG h.1) _).symm
      simp_rw [hL_eq, hR_eq]
      have hsentM : ∀ (a : κ) (b : β), MeasurableSet ((x a).sentIn Set.univ (A a b)) :=
        fun a b => by
          have heq : (x a).sentIn Set.univ (A a b)
              = ⋃ t : T, (x a).isAt t ∩ {d | drawOf (x a).link (q t d (x a).link) d ∈ A a b} := by
            ext d; simp [ChosenMessage.sentIn]
          rw [heq]
          refine MeasurableSet.iUnion fun t => ((x a).known t).measurable.inter ?_
          have hdraw : Measurable fun d : Draw H R => drawOf (x a).link (q t d (x a).link) d :=
            (measurable_from_prod_countable_left (f := fun z : Draw H R × ℕ =>
              drawOf (x a).link z.2 z.1) fun n => measurable_drawOf (x a).link n).comp
              (measurable_id.prodMk ((measurable_pi_apply (x a).link).comp (hqm t)))
          exact hdraw (hA a b)
      have hmL_v : ∀ v ∈ (Finset.univ : Finset (S → β)), AEMeasurable (fun ω =>
          (D ⁻¹' F v).indicator (fun ω => ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
            if D ω ∈ (x a).sentIn Set.univ (A a (vExt v a)) then (1 : ℝ) else 0))) ω) P :=
        fun v _ =>
          ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (Finset.measurable_sum S fun a _ =>
              measurable_const.ite (hsentM a (vExt v a)) measurable_const)))).comp_aemeasurable
            hD.aemeasurable).indicator₀ (hD.aemeasurable.nullMeasurable (hFM v).1)
      have hmR_v : ∀ v ∈ (Finset.univ : Finset (S → β)), AEMeasurable (fun ω =>
          (D ⁻¹' F v).indicator (fun _ =>
            ∏ a ∈ S, (1 + p a (vExt v a) * ENNReal.ofReal (Real.exp θ - 1))) ω) P := fun v _ =>
        aemeasurable_const.indicator₀ (hD.aemeasurable.nullMeasurable (hFM v).1)
      rw [lintegral_finset_sum_aem P Finset.univ _ hmL_v,
        lintegral_finset_sum_aem P Finset.univ _ hmR_v]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [lintegral_indicator₀ (hD.aemeasurable.nullMeasurable (hFM v).1),
        lintegral_indicator₀ (hD.aemeasurable.nullMeasurable (hFM v).1),
        setLIntegral_const, mul_comm]
      exact lintegral_set_exp_sum_of_maskInv_vary_le hD hq hqm hmono x hdis
        (fun a => hA a (vExt v a)) (fun a => hp a (vExt v a)) (hFM v) S hθ
    · have : IsEmpty Ω := not_nonempty_iff.1 hΩ
      simp [lintegral_of_isEmpty]

/-- **Summation-by-parts coupling of an exponential tail with a discrete MGF count**
(`measure_add_count_gt_le`):
for any real variable `X : Ω → ℝ`, discrete count `K : Ω → ℕ`, step `step > 0`, tilts `0 < s` and
`θ > s * step`, and constant `M_K ≥ 0`, if:
- `∀ x, P {ω | x < X ω} ≤ ofReal (C_X * exp (-s * x))`, and
- for every `c : ℕ`, `∫⁻ ω in {ω | T - (c + 1) * step < X ω ∧ X ω ≤ T - c * step},
    ofReal (exp (θ * K ω)) ∂P ≤ P {ω | T - (c + 1) * step < X ω ∧ X ω ≤ T - c * step} * ofReal M_K`,
then `P {ω | T < X ω + step * (K ω : ℝ)}
  ≤ ofReal (C_X * exp (-s * T) * (1 + M_K * (1 - exp (-θ)) / (1 - exp (-(θ - s * step)))))`. -/
theorem measure_add_count_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {K : Ω → ℕ}
    (hmX : Measurable X) (hmK : Measurable K)
    {C_X s step θ M_K T : ℝ} (hCX : 0 ≤ C_X) (hs : 0 < s) (hstep : 0 < step)
    (hθ : s * step < θ) (hMK : 0 ≤ M_K)
    (hX_tail : ∀ x : ℝ, P {ω | x < X ω} ≤ ENNReal.ofReal (C_X * Real.exp (-s * x)))
    (hK_mgf : ∀ c : ℕ,
      ∫⁻ ω in {ω | T - ((c + 1 : ℕ) : ℝ) * step < X ω ∧ X ω ≤ T - (c : ℝ) * step},
        ENNReal.ofReal (Real.exp (θ * (K ω : ℝ))) ∂P
        ≤ P {ω | T - ((c + 1 : ℕ) : ℝ) * step < X ω ∧ X ω ≤ T - (c : ℝ) * step}
            * ENNReal.ofReal M_K) :
    P {ω | T < X ω + step * (K ω : ℝ)}
      ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
          * (1 + M_K * (1 - Real.exp (-θ)) / (1 - Real.exp (-(θ - s * step))))) := by
  have hθ0 : 0 < θ := lt_trans (mul_pos hs hstep) hθ
  have hgap : 0 < θ - s * step := sub_pos.2 hθ
  let A : ℕ → Set Ω := fun c => {ω | T - (c : ℝ) * step < X ω}
  let D : ℕ → Set Ω := fun c => {ω | T - ((c + 1 : ℕ) : ℝ) * step < X ω ∧ X ω ≤ T - (c : ℝ) * step}
  have hAm : ∀ c, MeasurableSet (A c) := fun c => measurableSet_lt measurable_const hmX
  have hA_mono : ∀ c, A c ⊆ A (c + 1) := fun c ω hω => by
    simp only [A, Set.mem_ofPred_eq] at hω ⊢; push_cast; linarith
  have hD_eq : ∀ c, D c = A (c + 1) \ A c := fun c => by
    ext ω; simp only [D, A, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  have hPD : ∀ c, P (D c) + P (A c) = P (A (c + 1)) := fun c => by
    rw [hD_eq c, measure_sdiff (hA_mono c) (hAm c).nullMeasurableSet (measure_ne_top P _),
      tsub_add_cancel_of_le (measure_mono (hA_mono c))]
  have hcov : {ω | T < X ω + step * (K ω : ℝ)}
      ⊆ A 0 ∪ ⋃ c : ℕ, D c ∩ {ω | c + 1 ≤ K ω} := by
    intro ω hω
    by_cases h0 : T < X ω
    · left; simpa [A] using h0
    · right
      push Not at h0
      have hK_pos : 0 < K ω := by
        by_contra hK0; push Not at hK0
        have : K ω = 0 := Nat.eq_zero_of_le_zero hK0
        simp only [Set.mem_ofPred_eq, this, Nat.cast_zero, mul_zero, add_zero] at hω
        linarith
      set c : ℕ := Nat.floor ((T - X ω) / step)
      have hnn : 0 ≤ (T - X ω) / step := div_nonneg (by linarith) hstep.le
      have hlo : (c : ℝ) ≤ (T - X ω) / step := Nat.floor_le hnn
      have hhi : (T - X ω) / step < (c : ℝ) + 1 := Nat.lt_floor_add_one _
      have hc1 : T - ((c + 1 : ℕ) : ℝ) * step < X ω := by
        have := (div_lt_iff₀ hstep).1 hhi; push_cast; linarith
      have hc2 : X ω ≤ T - (c : ℝ) * step := by
        have := (le_div_iff₀ hstep).1 hlo; linarith
      have hcK : c + 1 ≤ K ω := by
        have hlt : (T - X ω) / step < (K ω : ℝ) := (div_lt_iff₀ hstep).2 (by
          simp only [Set.mem_ofPred_eq] at hω; linarith)
        have : (c : ℝ) < (K ω : ℝ) := lt_of_le_of_lt hlo hlt
        exact_mod_cast (by exact_mod_cast this : c < K ω)
      exact Set.mem_iUnion.2 ⟨c, ⟨hc1, hc2⟩, hcK⟩
  have hterm : ∀ c : ℕ, P (D c ∩ {ω | c + 1 ≤ K ω})
      ≤ ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))) * P (D c) * ENNReal.ofReal M_K := by
    intro c
    have hmark : ENNReal.ofReal (Real.exp (θ * ((c + 1 : ℕ) : ℝ)))
          * P (D c ∩ {ω | c + 1 ≤ K ω})
        ≤ ∫⁻ ω in D c, ENNReal.ofReal (Real.exp (θ * (K ω : ℝ))) ∂P := by
      calc ENNReal.ofReal (Real.exp (θ * ((c + 1 : ℕ) : ℝ)))
              * P (D c ∩ {ω | c + 1 ≤ K ω})
          = ∫⁻ _ in D c ∩ {ω | c + 1 ≤ K ω},
              ENNReal.ofReal (Real.exp (θ * ((c + 1 : ℕ) : ℝ))) ∂P := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ ω in D c ∩ {ω | c + 1 ≤ K ω},
              ENNReal.ofReal (Real.exp (θ * (K ω : ℝ))) ∂P := by
            refine setLIntegral_mono_ae (ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp
                (measurable_const.mul (measurable_from_top.comp hmK)))).aemeasurable ?_
            exact ae_of_all _ fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hω.2) hθ0.le))
        _ ≤ ∫⁻ ω in D c, ENNReal.ofReal (Real.exp (θ * (K ω : ℝ))) ∂P :=
            lintegral_mono_set Set.inter_subset_left
    have hmul := mul_le_mul_right (hmark.trans (hK_mgf c))
      (ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))))
    have hcan : ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ)))
        * ENNReal.ofReal (Real.exp (θ * ((c + 1 : ℕ) : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have : -θ * ((c + 1 : ℕ) : ℝ) + θ * ((c + 1 : ℕ) : ℝ) = 0 := by ring
      rw [this, Real.exp_zero, ENNReal.ofReal_one]
    rw [← mul_assoc, hcan, one_mul, ← mul_assoc] at hmul
    exact hmul
  have hpart_sum : ∀ N : ℕ,
      ∑ c ∈ Finset.range N, ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))) * P (D c)
        ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
            * ((1 - Real.exp (-θ)) / (1 - Real.exp (-(θ - s * step))))) := by
    intro N
    have hsbp : ∀ n : ℕ,
        (∑ c ∈ Finset.range n, ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))) * P (D c))
            + ENNReal.ofReal (Real.exp (-θ)) * P (A 0)
          ≤ ENNReal.ofReal (Real.exp (-θ * (n : ℝ))) * P (A n)
            + ∑ c ∈ Finset.range n,
                ENNReal.ofReal (Real.exp (-θ * (c : ℝ)) - Real.exp (-θ * ((c + 1 : ℕ) : ℝ)))
                  * P (A c) := by
      intro n
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, mul_zero,
          Real.exp_zero, ENNReal.ofReal_one, one_mul, add_zero]
        exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith)))
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hstep_w : ENNReal.ofReal (Real.exp (-θ * (n : ℝ)))
            = ENNReal.ofReal (Real.exp (-θ * (n : ℝ)) - Real.exp (-θ * ((n + 1 : ℕ) : ℝ)))
              + ENNReal.ofReal (Real.exp (-θ * ((n + 1 : ℕ) : ℝ))) := by
          have hle : Real.exp (-θ * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-θ * (n : ℝ)) :=
            Real.exp_le_exp.2 (by push_cast; nlinarith)
          rw [← ENNReal.ofReal_add (sub_nonneg.2 hle) (Real.exp_pos _).le, sub_add_cancel]
        calc (∑ c ∈ Finset.range n, ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))) * P (D c))
                + ENNReal.ofReal (Real.exp (-θ * ((n + 1 : ℕ) : ℝ))) * P (D n)
                + ENNReal.ofReal (Real.exp (-θ)) * P (A 0)
            = ((∑ c ∈ Finset.range n, ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))) * P (D c))
                  + ENNReal.ofReal (Real.exp (-θ)) * P (A 0))
                + ENNReal.ofReal (Real.exp (-θ * ((n + 1 : ℕ) : ℝ))) * P (D n) := by ring
          _ ≤ (ENNReal.ofReal (Real.exp (-θ * (n : ℝ))) * P (A n)
                  + ∑ c ∈ Finset.range n,
                      ENNReal.ofReal (Real.exp (-θ * (c : ℝ)) - Real.exp (-θ * ((c + 1 : ℕ) : ℝ)))
                        * P (A c))
                + ENNReal.ofReal (Real.exp (-θ * ((n + 1 : ℕ) : ℝ))) * P (D n) :=
              add_le_add ih le_rfl
          _ = ENNReal.ofReal (Real.exp (-θ * ((n + 1 : ℕ) : ℝ))) * (P (D n) + P (A n))
                + (∑ c ∈ Finset.range n,
                    ENNReal.ofReal (Real.exp (-θ * (c : ℝ)) - Real.exp (-θ * ((c + 1 : ℕ) : ℝ)))
                      * P (A c)
                  + ENNReal.ofReal (Real.exp (-θ * (n : ℝ)) - Real.exp (-θ * ((n + 1 : ℕ) : ℝ)))
                      * P (A n)) := by rw [hstep_w]; ring
          _ = ENNReal.ofReal (Real.exp (-θ * ((n + 1 : ℕ) : ℝ))) * P (A (n + 1))
                + (∑ c ∈ Finset.range n,
                    ENNReal.ofReal (Real.exp (-θ * (c : ℝ)) - Real.exp (-θ * ((c + 1 : ℕ) : ℝ)))
                      * P (A c)
                  + ENNReal.ofReal (Real.exp (-θ * (n : ℝ)) - Real.exp (-θ * ((n + 1 : ℕ) : ℝ)))
                      * P (A n)) := by rw [hPD n]
    set r : ℝ := Real.exp (-(θ - s * step))
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h1mr : 0 < 1 - r := sub_pos.2 hr1
    have ha_ge : 1 - r ≤ 1 - Real.exp (-θ) := by
      have : Real.exp (-θ) ≤ r := Real.exp_le_exp.2 (by nlinarith)
      linarith
    have hPA_le : ∀ c : ℕ, P (A c)
        ≤ ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (s * step * (c : ℝ))) := fun c => by
      refine (hX_tail (T - (c : ℝ) * step)).trans_eq ?_
      congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h1 : ∑ c ∈ Finset.range N, ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))) * P (D c)
        ≤ ENNReal.ofReal (Real.exp (-θ * (N : ℝ))) * P (A N)
          + ∑ c ∈ Finset.range N,
              ENNReal.ofReal (Real.exp (-θ * (c : ℝ)) - Real.exp (-θ * ((c + 1 : ℕ) : ℝ)))
                * P (A c) :=
      le_self_add.trans (hsbp N)
    calc ∑ c ∈ Finset.range N, ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))) * P (D c)
        ≤ ENNReal.ofReal (Real.exp (-θ * (N : ℝ)))
              * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (s * step * (N : ℝ)))
          + ∑ c ∈ Finset.range N,
              ENNReal.ofReal (Real.exp (-θ * (c : ℝ)) - Real.exp (-θ * ((c + 1 : ℕ) : ℝ)))
                * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (s * step * (c : ℝ))) :=
          h1.trans (add_le_add (mul_le_mul_right (hPA_le N) _)
            (Finset.sum_le_sum fun c _ => mul_le_mul_right (hPA_le c) _))
      _ = ENNReal.ofReal (C_X * Real.exp (-s * T)
            * (r ^ N + (1 - Real.exp (-θ)) * ∑ c ∈ Finset.range N, r ^ c)) := by
          have hfirst : ENNReal.ofReal (Real.exp (-θ * (N : ℝ)))
              * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (s * step * (N : ℝ)))
              = ENNReal.ofReal (C_X * Real.exp (-s * T) * r ^ N) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1
            rw [show r ^ N = Real.exp (-(θ - s * step) * (N : ℝ)) by
              rw [← Real.exp_natCast_mul]; congr 1; ring]
            have : Real.exp (-θ * (N : ℝ)) * Real.exp (s * step * (N : ℝ))
                = Real.exp (-(θ - s * step) * (N : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-θ * (N : ℝ)) * (C_X * Real.exp (-s * T) * Real.exp (s * step * (N : ℝ)))
                = C_X * Real.exp (-s * T)
                    * (Real.exp (-θ * (N : ℝ)) * Real.exp (s * step * (N : ℝ))) := by ring
              _ = C_X * Real.exp (-s * T) * Real.exp (-(θ - s * step) * (N : ℝ)) := by rw [this]
          have hrest : ∑ c ∈ Finset.range N,
                ENNReal.ofReal (Real.exp (-θ * (c : ℝ)) - Real.exp (-θ * ((c + 1 : ℕ) : ℝ)))
                  * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (s * step * (c : ℝ)))
              = ENNReal.ofReal (C_X * Real.exp (-s * T)
                  * ((1 - Real.exp (-θ)) * ∑ c ∈ Finset.range N, r ^ c)) := by
            have hterm_eq : ∀ c ∈ Finset.range N,
                ENNReal.ofReal (Real.exp (-θ * (c : ℝ)) - Real.exp (-θ * ((c + 1 : ℕ) : ℝ)))
                  * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (s * step * (c : ℝ)))
                = ENNReal.ofReal (C_X * Real.exp (-s * T) * (1 - Real.exp (-θ)) * r ^ c) := by
              intro c _
              have hle : Real.exp (-θ * ((c + 1 : ℕ) : ℝ)) ≤ Real.exp (-θ * (c : ℝ)) :=
                Real.exp_le_exp.2 (by push_cast; nlinarith)
              rw [← ENNReal.ofReal_mul (sub_nonneg.2 hle)]
              congr 1
              have hdiff : Real.exp (-θ * (c : ℝ)) - Real.exp (-θ * ((c + 1 : ℕ) : ℝ))
                  = Real.exp (-θ * (c : ℝ)) * (1 - Real.exp (-θ)) := by
                have : Real.exp (-θ * ((c + 1 : ℕ) : ℝ))
                    = Real.exp (-θ * (c : ℝ)) * Real.exp (-θ) := by
                  rw [← Real.exp_add]; congr 1; push_cast; ring
                rw [this]; ring
              have hrc : r ^ c = Real.exp (-θ * (c : ℝ)) * Real.exp (s * step * (c : ℝ)) := by
                rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
              rw [hdiff, hrc]; ring
            rw [Finset.sum_congr rfl hterm_eq,
              ← ENNReal.ofReal_sum_of_nonneg fun c _ => by
                have : 0 ≤ 1 - Real.exp (-θ) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
                positivity,
              ← Finset.mul_sum]
            congr 1; ring
          rw [hfirst, hrest, ← ENNReal.ofReal_add (by positivity) (by
            have : 0 ≤ 1 - Real.exp (-θ) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
            exact mul_nonneg (by positivity) (mul_nonneg this
              (Finset.sum_nonneg fun _ _ => pow_nonneg hr0.le _)))]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
            * ((1 - Real.exp (-θ)) / (1 - r))) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have hgeom : (∑ c ∈ Finset.range N, r ^ c) = (1 - r ^ N) / (1 - r) := by
            rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          rw [hgeom, ← mul_div_assoc, le_div_iff₀ h1mr, add_mul, div_mul_cancel₀ _ h1mr.ne']
          have hrN_nn : 0 ≤ r ^ N := pow_nonneg hr0.le N
          nlinarith
  have htsum : ∑' c : ℕ, P (D c ∩ {ω | c + 1 ≤ K ω})
      ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
          * (M_K * (1 - Real.exp (-θ)) / (1 - Real.exp (-(θ - s * step))))) := by
    calc ∑' c : ℕ, P (D c ∩ {ω | c + 1 ≤ K ω})
        ≤ ∑' c : ℕ, ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))) * P (D c)
            * ENNReal.ofReal M_K := tsum_le_tsum hterm
      _ = (∑' c : ℕ, ENNReal.ofReal (Real.exp (-θ * ((c + 1 : ℕ) : ℝ))) * P (D c))
            * ENNReal.ofReal M_K := ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
              * ((1 - Real.exp (-θ)) / (1 - Real.exp (-(θ - s * step)))))
            * ENNReal.ofReal M_K := by
          refine mul_le_mul' ?_ le_rfl
          rw [ENNReal.tsum_eq_iSup_nat]
          exact iSup_le hpart_sum
      _ = ENNReal.ofReal (C_X * Real.exp (-s * T)
            * (M_K * (1 - Real.exp (-θ)) / (1 - Real.exp (-(θ - s * step))))) := by
          rw [← ENNReal.ofReal_mul (by
            have h1 : 0 ≤ 1 - Real.exp (-θ) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
            have h2 : 0 < 1 - Real.exp (-(θ - s * step)) :=
              sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
            positivity)]
          congr 1; ring
  have hA0 : P (A 0) ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)) := by
    simpa [A] using hX_tail T
  calc P {ω | T < X ω + step * (K ω : ℝ)}
      ≤ P (A 0 ∪ ⋃ c : ℕ, D c ∩ {ω | c + 1 ≤ K ω}) := measure_mono hcov
    _ ≤ P (A 0) + P (⋃ c : ℕ, D c ∩ {ω | c + 1 ≤ K ω}) := measure_union_le _ _
    _ ≤ P (A 0) + ∑' c : ℕ, P (D c ∩ {ω | c + 1 ≤ K ω}) :=
        add_le_add le_rfl (measure_iUnion_le _)
    _ ≤ ENNReal.ofReal (C_X * Real.exp (-s * T))
          + ENNReal.ofReal (C_X * Real.exp (-s * T)
              * (M_K * (1 - Real.exp (-θ)) / (1 - Real.exp (-(θ - s * step))))) :=
        add_le_add hA0 htsum
    _ = ENNReal.ofReal (C_X * Real.exp (-s * T)
          * (1 + M_K * (1 - Real.exp (-θ)) / (1 - Real.exp (-(θ - s * step))))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by
          have h1 : 0 ≤ 1 - Real.exp (-θ) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
          have h2 : 0 < 1 - Real.exp (-(θ - s * step)) :=
            sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
          positivity)]
        congr 1; ring

end HolderAndMaskInv

end Unisono.Solutions.Adaptive
