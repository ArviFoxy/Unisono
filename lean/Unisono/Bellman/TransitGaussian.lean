-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gaussian mass below the propagation cutoff

Independent standard normals give the difference and midpoint of the
two host scores after the change of coordinates. The sloping boundary
can point either way, for admission or its reflected complement.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Transit

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedBoundKernel

local notation "γ" => gaussianReal 0 1

theorem mass_reflect (x : ℝ) : standardNormalMass (-x) = 1 - standardNormalMass x := by
  have he := gaussianReal_Iic_eq_Ioi_neg (-x)
  rw [neg_neg, ← Set.compl_Iic] at he
  exact (congrArg ENNReal.toReal he).trans (probReal_compl_eq_one_sub measurableSet_Iic)

private theorem stripCdf_bound (x : ℝ) (pairs : ℕ) :
    standardNormalMass x ≤ stripCdfUpper Real.pi x pairs := by
  unfold stripCdfUpper
  split
  · refine le_min ((centralCdfUpper_bounds x pairs).1.trans (centralCdfUpper_bounds x pairs).2)
      (le_max_of_le_right ?_)
    have hn : 0 ≤ gaussTailPoly pairs (-x) :=
      (gaussTailTight_nonneg pairs (-x)).trans (min_le_right ..)
    have ht : standardNormalMass x ≤ gaussTailPoly pairs (-x) := by
      rw [← ENNReal.ofReal_le_ofReal_iff hn, standardNormalMass, ofReal_measureReal,
        gaussianReal_Iic_eq_Ioi_neg]
      exact gaussianReal_Ioi_le_gaussTailPoly pairs (-x)
    simp only [gaussTailPoly, neg_nonneg, neg_neg] at ht
    have he : AlgScalar.le x s0 = true ↔ x ≤ 0 :=
      ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
    simp only [he, normalIntegralStep_real, show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
    exact ht
  exact (centralCdfUpper_bounds ..).1

private theorem mass_split {l u : ℝ} (h : l ≤ u) :
    standardNormalMass u = standardNormalMass l + (γ).real (Set.Ioc l u) := by
  have hd : Disjoint (Set.Iic l) (Set.Ioc l u) :=
    Set.disjoint_left.mpr fun _ hl hu => hu.1.not_ge hl
  unfold standardNormalMass
  rw [← measureReal_union hd measurableSet_Ioc, Set.Iic_union_Ioc_eq_Iic h]

private theorem mass_lower (m : ℝ) (pairs : ℕ) :
    max 0 (1 - stripCdfUpper Real.pi (-m) pairs) ≤ standardNormalMass m := by
  have h := stripCdf_bound (-m) pairs
  rw [mass_reflect] at h
  exact max_le (standardNormalMass_nonneg _) (sub_le_comm.mp h)

private theorem width_lower {l u : ℝ} (h : l ≤ u) (pairs : ℕ) :
    max 0 (1 - stripCdfUpper Real.pi l pairs - stripCdfUpper Real.pi (-u) pairs) ≤
      (γ).real (Set.Ioc l u) := by
  have hu := stripCdf_bound (-u) pairs
  rw [mass_reflect, mass_split h] at hu
  refine max_le measureReal_nonneg ?_
  linarith only [hu, stripCdf_bound l pairs]

private theorem line_mem {l u d : ℝ} (h : d ∈ Set.Ioc l u) (z a b : ℝ) :
    stripLine z a b d ∈ Set.Icc (min (stripLine z a b l) (stripLine z a b u))
      (max (stripLine z a b l) (stripLine z a b u)) := by
  rcases le_total 0 b with hb|hb
  · have hm : Monotone (stripLine z a b) := fun _ _ h =>
      add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h z) hb) _
    exact ⟨(min_le_left ..).trans (hm h.1.le), (hm h.2).trans (le_max_right ..)⟩
  have hm : Antitone (stripLine z a b) := fun _ _ h =>
    add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_right h z) hb) _
  exact ⟨(min_le_right ..).trans (hm h.2), (hm h.1.le).trans (le_max_left ..)⟩

/-- Integrating the tangent to exp at -q gives the exact area times
exp(-q) when q is the mean squared radius divided by two. The tangent
may be negative near a vertex, so retain its sign through integration. -/
private theorem tangent (q d t : ℝ) :
    Real.exp (-q) / (2*Real.pi) * (1 + q - d^2/2 - t^2/2) ≤
      gaussianPDFReal 0 1 d * gaussianPDFReal 0 1 t := by
  have h := Real.add_one_le_exp (q - d^2/2 - t^2/2)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.exp (-q) / (2*Real.pi) by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add] at h'
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_add,
    ← div_eq_inv_mul]
  convert h' using 1 <;> ring_nf

/-- Vertical integral of the affine lower bound on the density ratio. -/
private def slice (q m d h : ℝ) : ℝ :=
  (1 + q - d^2/2) * (h-m) - (h^3-m^3)/6

private theorem slice_le (q m d h : ℝ) (hm : m ≤ h) :
    Real.exp (-q) / (2*Real.pi) * slice q m d h ≤
      gaussianPDFReal 0 1 d * (γ).real (Set.Ioc m h) := by
  let c := Real.exp (-q) / (2*Real.pi)
  let f := fun t : ℝ => c * (1 + q - d^2/2 - t^2/2)
  have hf : Continuous f := by unfold f; fun_prop
  have he : c * slice q m d h = ∫ t in m..h, f t := by
    unfold f slice
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, integral_pow]
    push_cast
    ring
  rw [he, intervalIntegral.integral_of_le hm, Measure.real,
    gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)), ← integral_const_mul]
  exact integral_mono (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((integrable_gaussianPDFReal _ _).restrict.const_mul _) (tangent q d)

/-- Simpson's identity is exact for a cubic. -/
private theorem cubic_integral (l u A B C D : ℝ) :
    let f := fun d : ℝ => A*d^3 + B*d^2 + C*d + D
    (∫ d in l..u, f d) = (u-l)/6 * (f l + 4 * f ((l+u)/2) + f u) := by
  dsimp only
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
        intervalIntegrable_const,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

private theorem slice_integral (l u z a b q m : ℝ) :
    let x := stripLine z a b l
    let y := stripLine z a b u
    (∫ d in l..u, slice q m d (stripLine z a b d)) =
      (u-l)/6 * (slice q m l x + 4 * slice q m ((l+u)/2) ((x+y)/2) + slice q m u y) := by
  intro x y
  let k := a-b*z
  let f := fun d : ℝ => slice q m d (stripLine z a b d)
  have mid : (x+y)/2 = stripLine z a b ((l+u)/2) := by
    change ((a + b*(l-z)) + (a + b*(u-z)))/2 = a + b*((l+u)/2-z)
    ring
  rw [mid]
  change (∫ d in l..u, f d) = (u-l)/6 * (f l + 4 * f ((l+u)/2) + f u)
  have he : f = fun d => (-b/2-b^3/6)*d^3 + ((m-k)/2-k*b^2/2)*d^2 +
      ((1+q)*b-k^2*b/2)*d + ((1+q)*(k-m)-(k^3-m^3)/6) := by
    funext d
    change slice q m d (a+b*(d-z)) = _
    unfold slice k
    ring
  rw [he]
  exact cubic_integral ..

private theorem mean_exponent (l u x y : ℝ) :
    let q := triangleExponent l u x y
    let m := min x y
    (u-l)/6 * (slice q m l x + 4 * slice q m ((l+u)/2) ((x+y)/2) + slice q m u y) =
      (u-l) * (max x y - m) / 2 := by
  have he : (AlgScalar.le x y = true) ↔ x ≤ y := decide_eq_true_iff
  simp only [triangleExponent, he]
  change let q := ((l+u)*(l+u) + (1+1)*((if x ≤ y then u else l)*(if x ≤ y then u else l)) +
      ((x+y)*(x+y) + (1+1)*(min x y * min x y))) / 12
    (u-l)/6 * (slice q (min x y) l x + 4 * slice q (min x y) ((l+u)/2) ((x+y)/2) +
      slice q (min x y) u y) = _
  unfold slice
  by_cases h : x ≤ y
  · rw [ite_eq_left h, min_eq_left h, max_eq_right h]
    ring
  rw [ite_eq_right h, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
  ring

private theorem triangle_lower {l u : ℝ} (h : l ≤ u) (z a b : ℝ) :
    let x := stripLine z a b l
    let y := stripLine z a b u
    let m := min x y
    ENNReal.ofReal (Real.exp (-(triangleExponent l u x y)) / (2*Real.pi) *
      ((u-l) * (max x y - m) / 2)) ≤
      ∫⁻ d in Set.Ioc l u, (γ) (Set.Ioc m (stripLine z a b d)) ∂γ := by
  intro x y m
  let q := triangleExponent l u x y
  let f := fun d => Real.exp (-q) / (2*Real.pi) * slice q m d (stripLine z a b d)
  have he : (∫ d in Set.Ioc l u, f d) =
      Real.exp (-q) / (2*Real.pi) * ((u-l) * (max x y - m) / 2) := by
    unfold f
    rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_const_mul,
      slice_integral, mean_exponent]
  have hc : Continuous f := by
    change Continuous fun d => Real.exp (-q) / (2*Real.pi) * slice q m d (a+b*(d-z))
    unfold slice
    fun_prop
  have hi : IntegrableOn f (Set.Ioc l u) := hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← he]
  refine le_trans (b := ∫⁻ d in Set.Ioc l u, ENNReal.ofReal (f d)) ?_ ?_
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    exact ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg)
  have hg (g : ℝ → ℝ≥0∞) :
      (∫⁻ d in Set.Ioc l u, g d ∂γ) =
        ∫⁻ d in Set.Ioc l u, gaussianPDF 0 1 d * g d := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
      (measurable_gaussianPDF 0 1) g measurableSet_Ioc (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
  rw [hg]
  refine setLIntegral_mono' measurableSet_Ioc fun d hd => ?_
  refine (ENNReal.ofReal_le_ofReal (slice_le q m d _ (line_mem hd z a b).1)).trans_eq ?_
  rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..), ofReal_measureReal]
  rfl

private theorem strip_lower {l u : ℝ} (h : l ≤ u) (z a b : ℝ) (pairs : ℕ) :
    let x := stripLine z a b l
    let y := stripLine z a b u
    ENNReal.ofReal (normalStrip Real.pi l u x y pairs) ≤
      ∫⁻ d in Set.Ioc l u, ENNReal.ofReal (standardNormalMass (stripLine z a b d)) ∂γ := by
  intro x y
  let m := min x y
  let height := max 0 (1 - stripCdfUpper Real.pi (-m) pairs)
  let width := max 0 (1 - stripCdfUpper Real.pi l pairs - stripCdfUpper Real.pi (-u) pairs)
  have hr : ENNReal.ofReal (width * height) ≤ ∫⁻ _d in Set.Ioc l u, ENNReal.ofReal height ∂γ := by
    rw [mul_comm, setLIntegral_const, ENNReal.ofReal_mul (le_max_left ..)]
    exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (width_lower h pairs)).trans_eq
      (ofReal_measureReal (measure_ne_top γ (Set.Ioc l u)))) _
  rw [normalStrip, show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  refine ENNReal.ofReal_add_le.trans ((add_le_add hr (triangle_lower h z a b)).trans ?_)
  rw [← lintegral_add_left measurable_const]
  refine setLIntegral_mono' measurableSet_Ioc fun d hd => ?_
  have hm := line_mem hd z a b
  rw [mass_split hm.1, ENNReal.ofReal_add (standardNormalMass_nonneg _) measureReal_nonneg,
    ofReal_measureReal]
  exact add_le_add (ENNReal.ofReal_le_ofReal (mass_lower _ _)) le_rfl

private theorem edge_mono (z : ℝ) (pairs : ℕ) : Monotone (stripEdge z pairs) := by
  intro i j h
  change z + (i : ℝ) / Real.sqrt (↑(max 1 pairs) : ℝ) ≤
    z + (j : ℝ) / Real.sqrt (↑(max 1 pairs) : ℝ)
  gcongr

private theorem edge_zero (z : ℝ) (pairs : ℕ) : stripEdge z pairs 0 = z := by
  change z + ((0:ℕ) : ℝ) / Real.sqrt (↑(max 1 pairs) : ℝ) = z
  rw [Nat.cast_zero,zero_div,add_zero]

/-- The finite strip sum omits only nonnegative mass, for either slope.
The boundaries belong to exactly one strip. -/
theorem normalStrips_lower (z a b : ℝ) (pairs n : ℕ) :
    ENNReal.ofReal (normalStrips Real.pi z a b pairs n) ≤
      ∫⁻ d, (if z ≤ d then ENNReal.ofReal (standardNormalMass (stripLine z a b d)) else 0) ∂γ := by
  let f := fun d => ENNReal.ofReal (standardNormalMass (stripLine z a b d))
  let edge := stripEdge z pairs
  have lo (k : ℕ) : z ≤ edge k := (edge_zero z pairs).symm.trans_le
    (edge_mono z pairs (Nat.zero_le k))
  have h : ENNReal.ofReal (normalStrips Real.pi z a b pairs n) ≤
      ∫⁻ d in Set.Ioc z (edge n), f d ∂γ := by
    induction n with
    | zero => rw [normalStrips, show (s0:ℝ) = 0 from rfl, ENNReal.ofReal_zero]; exact zero_le
    | succ i ih =>
      have he := edge_mono z pairs (Nat.le_succ i)
      rw [normalStrips]
      refine ENNReal.ofReal_add_le.trans ((add_le_add ih (strip_lower he z a b pairs)).trans ?_)
      rw [← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
        Set.Ioc_union_Ioc_eq_Ioc (lo i) he]
  change _ ≤ ∫⁻ d, (Set.Ici z).indicator f d ∂γ
  rw [lintegral_indicator measurableSet_Ici]
  exact h.trans (lintegral_mono_set fun _ hd => hd.1.le)

end Unisono.Solutions.Tight.Bellman.Transit
