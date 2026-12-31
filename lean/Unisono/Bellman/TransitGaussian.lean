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

private theorem floor_real (x y : ℝ) :
    densityFloor Real.pi x y =
      (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(max (x^2) (y^2) / 2)) := by
  rw [← div_eq_inv_mul, sq x, sq y, densityFloor,
    show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  rfl

private theorem floor_nonneg (x y : ℝ) : 0 ≤ densityFloor Real.pi x y := by
  rw [floor_real]
  positivity

private theorem floor_le {x y t : ℝ} (h : t ∈ Set.Icc (min x y) (max x y)) :
    densityFloor Real.pi x y ≤ gaussianPDFReal 0 1 t := by
  have hs : t^2 ≤ max (x^2) (y^2) := by
    rcases le_total 0 t with ht|ht
    · rcases le_max_iff.mp h.2 with hx|hy
      · exact le_max_of_le_left (pow_le_pow_left₀ ht hx _)
      · exact le_max_of_le_right (pow_le_pow_left₀ ht hy _)
    rcases min_le_iff.mp h.1 with hx|hy
    · have he := pow_le_pow_left₀ (neg_nonneg.mpr ht) (neg_le_neg hx) 2
      rw [neg_sq, neg_sq] at he
      exact le_max_of_le_left he
    · have he := pow_le_pow_left₀ (neg_nonneg.mpr ht) (neg_le_neg hy) 2
      rw [neg_sq, neg_sq] at he
      exact le_max_of_le_right he
  rw [floor_real, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  gcongr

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

private theorem vertical_lower {x y t : ℝ} (h : t ∈ Set.Icc (min x y) (max x y))
    (pairs : ℕ) :
    let m := min x y
    max 0 (1 - stripCdfUpper Real.pi (-m) pairs) + densityFloor Real.pi x y * (t-m) ≤
      standardNormalMass t := by
  intro m
  rw [mass_split h.1]
  refine add_le_add (mass_lower _ _) ?_
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ofReal_measureReal,
    ENNReal.ofReal_mul (floor_nonneg ..), ← Real.volume_Ioc, ← setLIntegral_const,
    gaussianReal_apply _ one_ne_zero]
  exact setLIntegral_mono' measurableSet_Ioc fun d hd =>
    ENNReal.ofReal_le_ofReal (floor_le ⟨hd.1.le,hd.2.trans h.2⟩)

private theorem line_cont (z a b m : ℝ) :
    Continuous fun d => stripLine z a b d - m := by
  change Continuous fun d => a + b * (d-z) - m
  fun_prop

private theorem triangle_area {l u : ℝ} (h : l ≤ u) (z a b : ℝ) :
    let x := stripLine z a b l
    let y := stripLine z a b u
    let m := min x y
    ENNReal.ofReal ((u-l) * (max x y - m) / 2) =
      ∫⁻ d in Set.Ioc l u, ENNReal.ofReal (stripLine z a b d - m) := by
  intro x y m
  have hc := line_cont z a b m
  have hn : ∀ᵐ d ∂volume.restrict (Set.Ioc l u), 0 ≤ stripLine z a b d - m :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hd => sub_nonneg.mpr (line_mem hd z a b).1
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hn,
    ← intervalIntegral.integral_of_le h]
  have hf : (fun d => stripLine z a b d - m) = fun d => b*d + (a - b*z - m) := by
    ext d
    change a + b*(d-z) - m = _
    ring
  rw [hf, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) ..) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  change (u-l) * (max x y - min x y) / 2 =
    b * ((u^2-l^2) / 2) + (u-l)*(a-b*z-min x y)
  rcases le_total x y with he|he
  · rw [min_eq_left he,max_eq_right he]
    change (u-l)*((a+b*(u-z)) - (a+b*(l-z))) / 2 =
      b * ((u^2-l^2)/2) + (u-l)*(a-b*z-(a+b*(l-z)))
    ring
  rw [min_eq_right he,max_eq_left he]
  change (u-l)*((a+b*(l-z)) - (a+b*(u-z))) / 2 =
    b * ((u^2-l^2)/2) + (u-l)*(a-b*z-(a+b*(u-z)))
  ring

private theorem triangle_lower {l u : ℝ} (h : l ≤ u) (z a b : ℝ) :
    let x := stripLine z a b l
    let y := stripLine z a b u
    let m := min x y
    ENNReal.ofReal (densityFloor Real.pi l u * densityFloor Real.pi x y *
      ((u-l) * (max x y - m) / 2)) ≤
      ∫⁻ d in Set.Ioc l u, ENNReal.ofReal (densityFloor Real.pi x y) *
        ENNReal.ofReal (stripLine z a b d - m) ∂γ := by
  intro x y m
  have hm := (line_cont z a b m).measurable.ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (densityFloor Real.pi l u),
    mul_assoc, ENNReal.ofReal_mul (floor_nonneg ..)]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_mul (floor_nonneg ..), triangle_area h z a b,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 1) hm measurableSet_Ioc]
  refine setLIntegral_mono' measurableSet_Ioc fun d hd => mul_le_mul_left ?_ _
  exact ENNReal.ofReal_le_ofReal (floor_le ⟨(min_le_left ..).trans hd.1.le,
    hd.2.trans (le_max_right ..)⟩)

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
  rw [← ENNReal.ofReal_mul (floor_nonneg ..),
    ← ENNReal.ofReal_add (le_max_left ..) (mul_nonneg (floor_nonneg ..) (sub_nonneg.mpr hm.1))]
  exact ENNReal.ofReal_le_ofReal (vertical_lower hm pairs)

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
