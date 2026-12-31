-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.TransitGaussian
import Unisono.Solutions.Adaptive.UnifiedQueueModulation

/-!
# Joint ordering and propagation cutoff for packet delay

Exponential weighting moves the mean of the shared and one private
network draw. In midpoint and difference coordinates the two Gaussian
variables remain independent. On either side of the comparison, larger
differences leave less of the round trip budget for the midpoint.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Transit

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified.QueueModulation (Reads)

set_option linter.concreteInstances false

private abbrev γ := gaussianReal 0 1

private theorem upper_tail (z : ℝ) (pairs : ℕ) :
    γ (Set.Ici z) ≤ ENNReal.ofReal (min 1 (centralCdfUpper Real.pi (-z) pairs)) := by
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have he := gaussianReal_Iic_eq_Ioi_neg (-z)
  rw [neg_neg] at he
  rw [← measure_congr Ioi_ae_eq_Ici, ← he, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (centralCdfUpper_bounds _ _).1

private theorem lower_tail (z : ℝ) (pairs : ℕ) :
    ENNReal.ofReal (max 0 (1 - centralCdfUpper Real.pi z pairs)) ≤
      ∫⁻ d, (if z < d then (1 : ℝ≥0∞) else 0) ∂γ := by
  change _ ≤ ∫⁻ d, (Set.Ioi z).indicator (1 : ℝ → ℝ≥0∞) d ∂γ
  rw [lintegral_indicator_one measurableSet_Ioi, ← ofReal_measureReal,
    ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  exact ENNReal.ofReal_le_ofReal (max_le (sub_nonneg.mpr measureReal_le_one)
    (sub_le_sub_left (centralCdfUpper_bounds _ _).1 _))

variable [pop : WorldPrior ℝ]

private theorem load_eq : (firstOrderZ : ℝ) = rttPrivateLoad / Real.sqrt 2 := by
  unfold firstOrderZ
  rw [show (sQ 2 1 : ℝ) = 2 by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num]
  rfl

private def threshold (t x : ℝ) := (t - firstOrderZ * x) / Real.sqrt rttMidVar

private def layer (t z cap d : ℝ) : ℝ≥0∞ :=
  if z ≤ d then ENNReal.ofReal (max cap (standardNormalMass (threshold t (d-z)))) else 0

private theorem pass_bound {t x y : ℝ} (hl : 0 ≤ (rttPrivateLoad : ℝ)) (h : x ≤ y)
    (pairs : ℕ) : standardNormalMass (threshold t y) ≤ midpointPass Real.pi t x pairs := by
  have hk : 0 ≤ (firstOrderZ : ℝ) := load_eq.symm ▸ div_nonneg hl (Real.sqrt_nonneg _)
  have he : threshold t y ≤ threshold t x :=
    div_le_div_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left h hk) _) (Real.sqrt_nonneg _)
  rw [midpointPass, midpointRttLogVariance_real]
  exact (measureReal_mono (μ := γ) (Set.Iic_subset_Iic.mpr he)).trans (centralCdfUpper_bounds ..).1

private theorem pass_nonneg (t x : ℝ) (pairs : ℕ) : 0 ≤ midpointPass Real.pi t x pairs := by
  rw [midpointPass, midpointRttLogVariance_real]
  exact (standardNormalMass_nonneg (threshold t x)).trans (centralCdfUpper_bounds ..).1

private theorem layer_drop (t z cap x : ℝ) (hl : 0 ≤ (rttPrivateLoad : ℝ)) (hx : 0 ≤ x)
    (pairs : ℕ) (d : ℝ) :
    let next := min cap (midpointPass Real.pi t x pairs)
    layer t z next d + ENNReal.ofReal (cap - next) * (if z+x < d then 1 else 0) ≤
      layer t z cap d := by
  intro next
  have hn : next ≤ cap := min_le_left ..
  unfold layer
  by_cases h : z+x < d
  · have hz := (le_add_of_nonneg_right hx).trans h.le
    rw [ite_eq_left h, ite_eq_left hz, ite_eq_left hz, mul_one,
      ← ENNReal.ofReal_add (le_max_of_le_right (standardNormalMass_nonneg _)) (sub_nonneg.mpr hn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he := pass_bound (t := t) hl (le_sub_iff_add_le'.mpr h.le) pairs
    rcases le_total cap (midpointPass Real.pi t x pairs) with hc | hc
    · simp only [next, min_eq_left hc, sub_self, add_zero, le_refl]
    rw [show next = _ from min_eq_right hc, max_eq_left he, add_sub_cancel]
    exact le_max_left ..
  rw [ite_eq_right h, mul_zero, add_zero]
  split
  · exact ENNReal.ofReal_le_ofReal (max_le_max hn le_rfl)
  exact le_rfl


private theorem layer_bound (t z : ℝ) (hl : 0 ≤ (rttPrivateLoad : ℝ)) (pairs n : ℕ) :
    let r := contrastSum Real.pi t z pairs n
    0 ≤ r.2 ∧ (∫⁻ d, layer t z r.1 d ∂γ) + ENNReal.ofReal r.2 ≤
      ENNReal.ofReal (midpointPass Real.pi t 0 pairs * min 1 (centralCdfUpper Real.pi (-z) pairs)) := by
  induction n with
  | zero =>
    let h := midpointPass Real.pi t 0 pairs
    refine ⟨le_rfl, ?_⟩
    change (∫⁻ d, layer t z h d ∂γ) + ENNReal.ofReal 0 ≤ _
    rw [ENNReal.ofReal_zero, add_zero, ENNReal.ofReal_mul (pass_nonneg ..)]
    refine le_trans ?_ (mul_le_mul_right (upper_tail z pairs) _)
    rw [← lintegral_indicator_one measurableSet_Ici,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun d => ?_
    by_cases hd : z ≤ d
    · rw [layer, ite_eq_left hd, max_eq_left (pass_bound hl (sub_nonneg.mpr hd) pairs),
        Set.indicator_of_mem (Set.mem_Ici.mpr hd), Pi.one_apply, mul_one]
    rw [layer, ite_eq_right hd]
    exact zero_le
  | succ n ih =>
    let r := contrastSum Real.pi t z pairs n
    let x := ((n+1 : ℕ) : ℝ) / Real.sqrt (↑(max 1 pairs) : ℝ)
    let cap := min r.1 (midpointPass Real.pi t x pairs)
    let inc := r.1 - cap
    let tail := max 0 (1 - centralCdfUpper Real.pi (z+x) pairs)
    have hx : 0 ≤ x := by unfold x; positivity
    have hi : 0 ≤ inc := sub_nonneg.mpr (min_le_left ..)
    have hp : 0 ≤ inc * tail := mul_nonneg hi (le_max_left ..)
    change 0 ≤ r.2 + inc * tail ∧
      (∫⁻ d, layer t z cap d ∂γ) + ENNReal.ofReal (r.2 + inc * tail) ≤ _
    refine ⟨add_nonneg ih.1 hp, le_trans ?_ ih.2⟩
    rw [add_comm r.2, ENNReal.ofReal_add hp ih.1, ← add_assoc, ENNReal.ofReal_mul hi]
    refine add_le_add_left (le_trans (add_le_add le_rfl
      (mul_le_mul_right (lower_tail (z+x) pairs) _)) ?_) _
    have hm : Measurable fun d => if z+x < d then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right _ (hm.const_mul (ENNReal.ofReal inc))]
    exact lintegral_mono (layer_drop t z r.1 x hl hx pairs)

private theorem stepPass_bound (t z : ℝ) (hl : 0 ≤ (rttPrivateLoad : ℝ)) (pairs : ℕ) :
    ∫⁻ d, (if z ≤ d then ENNReal.ofReal (standardNormalMass (threshold t (d-z))) else 0) ∂γ ≤
      ENNReal.ofReal (stepPass Real.pi t z pairs) := by
  have h := layer_bound t z hl pairs (2*pairs)
  unfold stepPass
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right ..))
  change _ ≤ ENNReal.ofReal (midpointPass Real.pi t 0 pairs *
    min 1 (centralCdfUpper Real.pi (-z) pairs) - (contrastSum Real.pi t z pairs (2*pairs)).2)
  rw [ENNReal.ofReal_sub _ h.1]
  refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
    (le_trans (add_le_add_left (lintegral_mono fun d => ?_) _) h.2)
  unfold layer
  split
  · exact ENNReal.ofReal_le_ofReal (le_max_right ..)
  exact le_rfl


private theorem reflected_bound (t z : ℝ) (pairs : ℕ) :
    let sd := Real.sqrt rttMidVar
    let fail := normalStrips Real.pi z (-t/sd) (firstOrderZ/sd) pairs (2*pairs)
    (∫⁻ d, (if z ≤ d then ENNReal.ofReal (standardNormalMass (threshold t (d-z))) else 0) ∂γ) +
      ENNReal.ofReal fail ≤ ENNReal.ofReal (min 1 (centralCdfUpper Real.pi (-z) pairs)) := by
  intro sd fail
  have h := normalStrips_lower z (-t/sd) (firstOrderZ/sd) pairs (2*pairs)
  have hm : Monotone standardNormalMass := fun _ _ he =>
    measureReal_mono (Set.Iic_subset_Iic.mpr he)
  have hf : Measurable fun d => if z ≤ d then
      ENNReal.ofReal (standardNormalMass (threshold t (d-z))) else 0 := by
    refine Measurable.ite measurableSet_Ici (hm.measurable.comp ?_).ennreal_ofReal measurable_const
    unfold threshold
    fun_prop
  refine le_trans (add_le_add le_rfl h) (le_trans ?_ (upper_tail z pairs))
  rw [← lintegral_add_left hf, ← lintegral_indicator_one measurableSet_Ici]
  refine lintegral_mono fun d => ?_
  by_cases hd : z ≤ d
  · have he : stripLine z (-t/sd) (firstOrderZ/sd) d = -threshold t (d-z) := by
      change -t/sd + firstOrderZ/sd * (d-z) = -((t - firstOrderZ*(d-z))/sd)
      ring
    have hk : standardNormalMass (threshold t (d-z)) ≤ 1 := measureReal_le_one
    rw [ite_eq_left hd, ite_eq_left hd, he, mass_reflect,
      ← ENNReal.ofReal_add (standardNormalMass_nonneg _) (sub_nonneg.mpr hk),
      add_sub_cancel, ENNReal.ofReal_one, Set.indicator_of_mem (Set.mem_Ici.mpr hd), Pi.one_apply]
  rw [ite_eq_right hd, ite_eq_right hd, add_zero]
  exact zero_le

private theorem orderedPass_bound (t z : ℝ) (hl : 0 ≤ (rttPrivateLoad : ℝ)) (pairs : ℕ) :
    ∫⁻ d, (if z ≤ d then ENNReal.ofReal (standardNormalMass (threshold t (d-z))) else 0) ∂γ ≤
      ENNReal.ofReal (orderedPass Real.pi t z pairs) := by
  let mass := min 1 (centralCdfUpper Real.pi (-z) pairs)
  let sd := Real.sqrt rttMidVar
  let fail := normalStrips Real.pi z (-t/sd) (firstOrderZ/sd) pairs (2*pairs)
  rw [orderedPass, midpointRttLogVariance_real]
  change _ ≤ ENNReal.ofReal (min (stepPass Real.pi t z pairs) (max 0 (mass-fail)))
  rw [ENNReal.ofReal_min]
  refine le_min (stepPass_bound t z hl pairs) ?_
  refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (reflected_bound t z pairs)).trans
    (tsub_le_iff_right.mpr ?_)
  calc
    ENNReal.ofReal mass = ENNReal.ofReal (mass - fail + fail) := by rw [sub_add_cancel]
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_le_ofReal
      (le_max_right ..)) _)

private def inGate (t z d m : ℝ) : ℝ≥0∞ :=
  if z ≤ d ∧ m ≤ threshold t (d-z) then 1 else 0

private theorem gate_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D M : Ω → ℝ} (hd : HasLaw D γ P) (hm : HasLaw M γ P)
    (hi : IndepFun D M P) (t z : ℝ) :
    (∫⁻ θ, inGate t z (D θ) (M θ) ∂P) =
      ∫⁻ d, (if z ≤ d then ENNReal.ofReal (standardNormalMass (threshold t (d-z))) else 0) ∂γ := by
  let f := fun p : ℝ × ℝ => inGate t z p.1 p.2
  have hf : Measurable f := by
    unfold f inGate threshold
    exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd (by fun_prop))) measurable_const measurable_const
  have he := (indepFun_iff_map_prod_eq_prod_map_map hd.aemeasurable hm.aemeasurable).mp hi
  change (∫⁻ θ, f (D θ, M θ) ∂P) = _
  rw [← lintegral_map' hf.aemeasurable (hd.aemeasurable.prodMk hm.aemeasurable), he,
    hd.map_eq, hm.map_eq, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun d => ?_
  by_cases hz : z ≤ d
  · rw [ite_eq_left hz, standardNormalMass, ofReal_measureReal, ← lintegral_indicator_one measurableSet_Iic]
    refine lintegral_congr fun m => ?_
    simp only [f, inGate, hz, true_and, Set.indicator, Set.mem_Iic, Pi.one_apply]
  simp only [f, inGate, hz, false_and, ↓reduceIte, lintegral_zero]

/-- A contribution from one ordering. Including ties in both directions
can only increase the bound. -/
private def winner (b w x y : ℝ) : ℝ≥0∞ :=
  if y ≤ x ∧ w + rttPrivateLoad * x ≤ b then 1 else 0

variable [support : TimingSupport pop]

private theorem win_eq (b u v r w x y : ℝ) :
    winner b (w+u) (x+v) (y+r) =
      inGate (b-u-rttPrivateLoad*((v+r)/2)) ((r-v)/Real.sqrt 2)
        (rttContrast x y) ((Real.sqrt rttMidVar)⁻¹ * rttMid w x y) := by
  have hs := Real.sqrt_pos.mpr rttMidVar_pos
  have ht : 0 < Real.sqrt 2 := by positivity
  have hd : (r-v)/Real.sqrt 2 ≤ rttContrast x y ↔ y+r ≤ x+v := by
    rw [rttContrast, ← div_eq_inv_mul, div_le_div_iff_of_pos_right ht]
    constructor <;> intro h <;> linarith only [h]
  have he : firstOrderZ * (rttContrast x y - (r-v)/Real.sqrt 2) =
      rttPrivateLoad * ((x-y)-(r-v)) / 2 := by
    rw [load_eq, rttContrast, ← div_eq_inv_mul, ← sub_div, div_mul_div_comm, ← sq,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold winner inGate threshold
  simp only [hd, he, ← div_eq_inv_mul, div_le_div_iff_of_pos_right hs, rttMid]
  split_ifs with h h' h'
  · rfl
  · exact (h' ⟨h.1, by linarith only [h.2]⟩).elim
  · exact (h ⟨h'.1, by linarith only [h'.2]⟩).elim
  · rfl

variable {H : Type} {R : ℕ} {i j : H}

private theorem win_bound (hij : i ≠ j) (p : {s : Sym2 H // ¬ s.IsDiag}) (b u v r : ℝ)
    (hl : 0 ≤ (rttPrivateLoad : ℝ)) (pairs : ℕ) :
    (∫⁻ θ : HyperSpace H R, winner b (sharedRttLog p θ + u)
      (θ (.xiHostNet i) + v) (θ (.xiHostNet j) + r) ∂hyperMeasure) ≤
      ENNReal.ofReal (orderedPass Real.pi (b-u-rttPrivateLoad*((v+r)/2))
        ((r-v)/Real.sqrt 2) pairs) := by
  obtain ⟨hm,hd,hi⟩ := rtt_mid_contrast_laws (R := R) hij p
  simp_rw [win_eq]
  exact (gate_integral hd hm (hi.symm.comp measurable_id (measurable_const_mul _)) _ _).trans_le
    (orderedPass_bound _ _ hl pairs)


omit pop support in
/-- Shift one normal while leaving an arbitrary independent collection
of other readings together, including the competing endpoint. -/
private theorem shift_test {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → A}
    (hx : HasLaw X γ P) (hy : Measurable Y) (hi : IndepFun X Y P) (a : ℝ)
    {f : A × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) * f (Y θ, X θ) ∂P) =
      ENNReal.ofReal (Real.exp (a^2/2)) * ∫⁻ θ, f (Y θ, X θ + a) ∂P := by
  let g := fun p : A × ℝ => ENNReal.ofReal (Real.exp (a * p.2)) * f p
  let k := fun p : A × ℝ => f (p.1, p.2 + a)
  have hg : Measurable g := Measurable.mul (by fun_prop) hf
  have hk : Measurable k := hf.comp (by fun_prop : Measurable (fun p : A × ℝ => (p.1,p.2+a)))
  have hj := hy.aemeasurable.prodMk hx.aemeasurable
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable hx.aemeasurable).mp hi.symm
  change (∫⁻ θ, g (Y θ, X θ) ∂P) = _ * ∫⁻ θ, k (Y θ, X θ) ∂P
  rw [← lintegral_map' hg.aemeasurable hj, ← lintegral_map' hk.aemeasurable hj, hm, hx.map_eq,
    lintegral_prod _ hg.aemeasurable, lintegral_prod _ hk.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun y => lintegral_normal_shift a (hf.comp (measurable_const.prodMk measurable_id))


omit support in
private theorem tilt_test (hij : i ≠ j) (p : {s : Sym2 H // ¬ s.IsDiag}) (α : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) :
    let a := α * pop.sharedNetwork
    let d := α * pop.privateNetwork
    let c := pop.rtt.slope * pop.sharedNetwork
    (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ) i)) *
      F (sharedRttLog p θ) (θ (.xiHostNet i)) (θ (.xiHostNet j)) ∂hyperMeasure) =
    ENNReal.ofReal (Real.exp (α^2 * scoreVariance / 2)) *
      ∫⁻ θ : HyperSpace H R, F (sharedRttLog p θ + c*a) (θ (.xiHostNet i) + d)
        (θ (.xiHostNet j)) ∂hyperMeasure := by
  intro a d c
  let Y := fun θ : HyperSpace H R =>
    (pop.rtt.slope * pop.routeRtt * θ (.xiPairRoute p) + pop.rtt.logSd * θ (.pairBaseRttG p),
      (θ (.xiHostNet i) : ℝ), (θ (.xiHostNet j) : ℝ))
  let Z := fun θ : HyperSpace H R => (sharedRttLog p θ, (θ (.xiHostNet j) : ℝ))
  have hy : Reads {HyperCoord.xiGlobalNet}ᶜ Y := by
    refine ⟨by unfold Y; fun_prop, fun θ θ' he => ?_⟩
    unfold Y
    rw [he (.xiHostNet i) (by simp), he (.xiHostNet j) (by simp),
      he (.xiPairRoute p) (by simp), he (.pairBaseRttG p) (by simp)]
  have hz : Reads {HyperCoord.xiHostNet i}ᶜ Z := by
    refine ⟨by unfold Z sharedRttLog; fun_prop, fun θ θ' he => ?_⟩
    unfold Z sharedRttLog
    rw [he .xiGlobalNet (by simp), he (.xiPairRoute p) (by simp),
      he (.pairBaseRttG p) (by simp), he (.xiHostNet j) (by simp [Ne.symm hij])]
  let f := fun q : (ℝ × ℝ × ℝ) × ℝ =>
    ENNReal.ofReal (Real.exp (d*q.1.2.1)) * F (c*q.2+q.1.1) q.1.2.1 q.1.2.2
  let g := fun q : (ℝ × ℝ) × ℝ => F (q.1.1+c*a) q.2 q.1.2
  have mf : Measurable f := Measurable.mul (by fun_prop)
    (hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => (c*q.2+q.1.1, q.1.2.1, q.1.2.2)))
  have mg : Measurable g := hf.comp
    (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1+c*a, q.2, q.1.2))
  have h₁ := shift_test (hasLaw_hyperCoord_fp .xiGlobalNet) hy.meas
    ((Reads.coord _).indep hy disjoint_compl_right) a mf
  have h₂ := shift_test (hasLaw_hyperCoord_fp (.xiHostNet i)) hz.meas
    ((Reads.coord _).indep hz disjoint_compl_right) d mg
  refine Eq.trans (lintegral_congr fun θ => ?_) (h₁.trans ?_)
  · dsimp only [PathSample.xiNet, extractHyper, extractHyperCoord, id_eq, Y, f, sharedRttLog, a, d, c]
    rw [mul_add, ← mul_assoc, ← mul_assoc α, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_assoc, ← add_assoc]
  rw [show Real.exp (α^2 * scoreVariance / 2) =
        Real.exp (a^2 / 2) * Real.exp (d^2 / 2) by
        rw [← Real.exp_add]; unfold scoreVariance a d; congr 1; ring,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  refine congrArg (ENNReal.ofReal (Real.exp (a^2/2)) * ·)
    (Eq.trans (lintegral_congr fun θ => ?_) h₂)
  dsimp only [f, g, Y, Z, sharedRttLog, c]
  rw [mul_add, add_right_comm, ← add_assoc]


private def side (other : Bool) (b w x y : ℝ) : ℝ≥0∞ :=
  if other then winner b w y x else winner b w x y

private def marked (p : {s : Sym2 H // ¬ s.IsDiag}) (i j : H) (b α : ℝ) (other : Bool)
    (θ : HyperSpace H R) :=
  ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ) i)) *
    side other b (sharedRttLog p θ) (θ (.xiHostNet i)) (θ (.xiHostNet j))

omit support in
private theorem side_meas (other : Bool) (b : ℝ) :
    Measurable fun v : ℝ × ℝ × ℝ => side other b v.1 v.2.1 v.2.2 := by
  cases other <;> simp only [side, Bool.false_eq_true, ↓reduceIte, winner] <;>
    refine Measurable.ite ?_ measurable_const measurable_const <;>
    rw [Set.ofPred_and] <;> apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

omit support in
private theorem marked_meas (p : {s : Sym2 H // ¬ s.IsDiag}) (i j : H) (b α : ℝ) :
    Measurable (marked (R := R) p i j b α false) := by
  unfold marked
  refine Measurable.mul ?_ ((side_meas false b).comp (show Measurable (fun θ : HyperSpace H R =>
    (sharedRttLog p θ, (θ (.xiHostNet i) : ℝ), (θ (.xiHostNet j) : ℝ))) from ?_))
  · unfold PathSample.xiNet extractHyper extractHyperCoord
    fun_prop
  unfold sharedRttLog
  fun_prop

private def sideMass (b α : ℝ) (pairs : ℕ) (other : Bool) : ℝ :=
  let t := b - pop.rtt.slope * (α * (pop.sharedNetwork^2 + pop.privateNetwork^2/2))
  let z := α * pop.privateNetwork / Real.sqrt 2
  Real.exp (α^2 * scoreVariance / 2) * orderedPass Real.pi t (if other then z else -z) pairs

omit support in
private theorem sideMass_nonneg (b α : ℝ) (pairs : ℕ) (other : Bool) :
    0 ≤ sideMass b α pairs other :=
  mul_nonneg (Real.exp_pos _).le (le_min (le_max_left ..) (le_max_left ..))

private theorem marked_le (hij : i ≠ j) (p : {s : Sym2 H // ¬ s.IsDiag}) (b α : ℝ)
    (hr : 0 ≤ pop.rtt.slope) (pairs : ℕ) (other : Bool) :
    (∫⁻ θ : HyperSpace H R, marked p i j b α other θ ∂hyperMeasure) ≤
      ENNReal.ofReal (sideMass b α pairs other) := by
  let u := pop.rtt.slope * pop.sharedNetwork * (α * pop.sharedNetwork)
  let v := α * pop.privateNetwork
  have hl : 0 ≤ (rttPrivateLoad : ℝ) := mul_nonneg hr
    (support.positive pop.privateNetwork (by simp [WorldPrior.positiveInputs])).le
  have ht : b-u-rttPrivateLoad*(v/2) =
      b-pop.rtt.slope*(α*(pop.sharedNetwork^2+pop.privateNetwork^2/2)) := by
    rw [rttPrivateLoad_eq]
    unfold u v
    ring
  unfold marked sideMass
  rw [tilt_test hij p α (side other b) (side_meas other b), ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  cases other
  · have he := win_bound (R := R) hij p b u v 0 hl pairs
    simp only [add_zero, zero_sub, neg_div, ht] at he
    exact he
  have he := win_bound (R := R) hij.symm p b u 0 v hl pairs
  simp only [add_zero, zero_add, sub_zero, ht] at he
  exact he

omit support in
private theorem orderedMoment_real (α B : ℝ) (pairs : ℕ) (link : Bool) :
    let b := Real.log (B / pop.rtt.median)
    orderedMoment Real.pi α B pairs link =
      sideMass b α pairs false + sideMass b α pairs (!link) := by
  have hv : (networkVariance : ℝ) = scoreVariance := by
    unfold scoreVariance
    simp only [sq]
    rfl
  have he : sMul inverseRttMedian B = B / pop.rtt.median := by
    change 1 / pop.rtt.median * B = _
    rw [one_div, ← div_eq_inv_mul]
  have hs (x : ℝ) : squared x = x^2 := (sq x).symm
  cases link <;> simp only [orderedMoment, hv, he, hs, sideMass, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two, ← mul_add] <;> rfl


/-- The same admission integral for a link (select the larger network
score) and a host (use the first score in both orderings). -/
theorem orderedMoment_bound [DecidableEq H] (hij : i ≠ j) (α B : ℝ)
    (hr : 0 ≤ pop.rtt.slope) (pairs : ℕ) (link : Bool) :
    0 ≤ orderedMoment Real.pi α B pairs link ∧
    (∫⁻ θ : HyperSpace H R, {q | PathSample.baseRtt (extractHyper q) i j ≤ B}.indicator
      (fun q => ENNReal.ofReal (Real.exp (α * (if link then PathSample.xiPairNet (extractHyper q) i j
        else PathSample.xiNet (extractHyper q) i)))) θ ∂hyperMeasure) ≤
      ENNReal.ofReal (orderedMoment Real.pi α B pairs link) := by
  let p := Processes.pairOf i j hij
  let b := Real.log (B / pop.rtt.median)
  let other := if link then marked (R := R) p j i b α false else marked p i j b α true
  have ho : (∫⁻ θ, other θ ∂hyperMeasure) ≤ ENNReal.ofReal (sideMass b α pairs (!link)) := by
    cases link
    · exact marked_le hij p b α hr pairs true
    exact marked_le hij.symm p b α hr pairs false
  rw [orderedMoment_real]
  refine ⟨add_nonneg (sideMass_nonneg ..) (sideMass_nonneg ..), ?_⟩
  rw [ENNReal.ofReal_add (sideMass_nonneg ..) (sideMass_nonneg ..)]
  refine le_trans ?_ (add_le_add (marked_le (R := R) hij p b α hr pairs false) ho)
  rw [← lintegral_add_left (marked_meas p i j b α)]
  refine lintegral_mono fun θ => ?_
  by_cases hg : PathSample.baseRtt (extractHyper θ) i j ≤ B
  case neg => rw [Set.indicator_of_notMem hg]; exact zero_le
  have hm := admitted_max_log hij θ hg
  rw [Set.indicator_of_mem hg]
  rcases le_total (θ (.xiHostNet j) : ℝ) (θ (.xiHostNet i)) with h|h
  · rw [max_eq_left h] at hm
    refine le_trans ?_ le_self_add
    cases link <;> simp only [network_max, max_eq_left h, marked, side, Bool.false_eq_true,
      ↓reduceIte, winner, h, hm, true_and, mul_one, p, b] <;> exact le_rfl
  rw [max_eq_right h] at hm
  refine le_trans ?_ le_add_self
  cases link <;> simp only [network_max, max_eq_right h, other, marked, side, Bool.false_eq_true,
    ↓reduceIte, winner, h, hm, true_and, mul_one, p, b] <;> exact le_rfl

private def passLower (b : ℝ) (pairs : ℕ) : ℝ :=
  normalStrips Real.pi 0 (b / Real.sqrt rttMidVar) (-firstOrderZ / Real.sqrt rttMidVar)
    pairs (2*pairs)

private theorem win_lower (hij : i ≠ j) (p : {s : Sym2 H // ¬ s.IsDiag}) (b : ℝ) (pairs : ℕ) :
    ENNReal.ofReal (passLower b pairs) ≤
      ∫⁻ θ : HyperSpace H R, winner b (sharedRttLog p θ)
        (θ (.xiHostNet i)) (θ (.xiHostNet j)) ∂hyperMeasure := by
  obtain ⟨hm,hd,hi⟩ := rtt_mid_contrast_laws (R := R) hij p
  have hw (w x y : ℝ) := win_eq b 0 0 0 w x y
  simp only [add_zero, sub_zero, zero_div, mul_zero] at hw
  simp_rw [hw]
  rw [gate_integral hd hm (hi.symm.comp measurable_id (measurable_const_mul _))]
  refine (normalStrips_lower 0 (b / Real.sqrt rttMidVar) (-firstOrderZ / Real.sqrt rttMidVar)
    pairs (2*pairs)).trans_eq (lintegral_congr fun d => ?_)
  have he : stripLine 0 (b / Real.sqrt rttMidVar) (-firstOrderZ / Real.sqrt rttMidVar) d =
      threshold b (d-0) := by
    change b / Real.sqrt rttMidVar + -firstOrderZ / Real.sqrt rttMidVar * (d-0) =
      (b-firstOrderZ*(d-0))/Real.sqrt rttMidVar
    ring
  rw [he]

omit support in
private theorem winner_meas (p : {s : Sym2 H // ¬ s.IsDiag}) (b : ℝ) (i j : H) :
    Measurable fun θ : HyperSpace H R => winner b (sharedRttLog p θ)
      (θ (.xiHostNet i)) (θ (.xiHostNet j)) := by
  unfold winner sharedRttLog
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [Set.ofPred_and]
  apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

private theorem unequal_ae (hij : i ≠ j) (p : {s : Sym2 H // ¬ s.IsDiag}) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, (θ (.xiHostNet i) : ℝ) ≠ θ (.xiHostNet j) := by
  obtain ⟨_,hd,_⟩ := rtt_mid_contrast_laws (R := R) hij p
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have he := hd.measure_eq (p := fun d => d = 0) (measurableSet_singleton 0)
  rw [ae_iff]
  refine measure_mono_null ?_ (he.trans (measure_singleton 0))
  intro θ h
  have hh : (θ (.xiHostNet i) : ℝ) = θ (.xiHostNet j) := not_ne_iff.mp h
  change rttContrast (θ (.xiHostNet i)) (θ (.xiHostNet j)) = 0
  rw [rttContrast,hh,sub_self,mul_zero]

private theorem both_lower [DecidableEq H] (hij : i ≠ j) {B : ℝ} (hb : 0 < B) (pairs : ℕ) :
    let q := passLower (Real.log (B / pop.rtt.median)) pairs
    ENNReal.ofReal (q+q) ≤
      hyperMeasure {θ : HyperSpace H R | PathSample.baseRtt (extractHyper θ) i j ≤ B} := by
  intro q
  let p := Processes.pairOf i j hij
  let b := Real.log (B / pop.rtt.median)
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  have hm := measurableSet_le (measurable_baseRtt_hyper (R := R) i j) (measurable_const (a := B))
  refine ENNReal.ofReal_add_le.trans ((add_le_add (win_lower (R := R) hij p b pairs)
    (win_lower (R := R) hij.symm p b pairs)).trans ?_)
  rw [← lintegral_add_left (winner_meas p b i j), ← lintegral_indicator_one hm]
  refine lintegral_mono_ae ((unequal_ae (R := R) hij p).mono fun θ h => ?_)
  have he : PathSample.baseRtt (extractHyper θ) i j ≤ B ↔
      sharedRttLog p θ + rttPrivateLoad * max (θ (.xiHostNet i)) (θ (.xiHostNet j)) ≤ b := by
    rw [baseRtt_private hij, ← rttPrivateLoad_eq, mul_comm, ← le_div_iff₀ hp,
      ← Real.le_log_iff_exp_le (div_pos hb hp)]
  simp only [Set.indicator, Set.mem_ofPred_eq, he, Pi.one_apply, winner]
  rcases lt_or_gt_of_ne h with lt|gt
  · rw [max_eq_right lt.le, ite_eq_right (fun h' => lt.not_ge h'.1), zero_add]
    simp only [lt.le, true_and, le_refl]
  rw [max_eq_left gt.le, ite_eq_right (show ¬ (_ ∧ _) from fun h' => gt.not_ge h'.1), add_zero]
  simp only [gt.le, true_and, le_refl]

/-- Full-prior tail of the base round trip on any remote route. The
two half-planes use the same unordered pair and are disjoint a.s. -/
theorem routeTail_bound [DecidableEq H] (hij : i ≠ j) {B : ℝ} (hb : 0 < B) (pairs : ℕ) :
    hyperMeasure {θ : HyperSpace H R | B < PathSample.baseRtt (extractHyper θ) i j} ≤
      ENNReal.ofReal (routeTail Real.pi B pairs) := by
  let s := {θ : HyperSpace H R | PathSample.baseRtt (extractHyper θ) i j ≤ B}
  let q := passLower (Real.log (B / pop.rtt.median)) pairs
  have hm : MeasurableSet s := measurableSet_le (measurable_baseRtt_hyper i j) measurable_const
  have he : sMul inverseRttMedian B = B / pop.rtt.median := by
    change 1 / pop.rtt.median * B = _
    rw [one_div, ← div_eq_inv_mul]
  rw [routeTail, ite_eq_left (show AlgScalar.lt s0 B = true from decide_eq_true hb),
    he, midpointRttLogVariance_real]
  change _ ≤ ENNReal.ofReal (min (forcedMuteProbUpper Real.pi B pairs) (max 0 (1 - (q+q))))
  rw [ENNReal.ofReal_min]
  refine le_min (baseRtt_gt_prob_le hij hb pairs) ?_
  rw [show {θ : HyperSpace H R | B < PathSample.baseRtt (extractHyper θ) i j} = sᶜ by
    ext; simp [s], measure_compl hm (measure_ne_top _ _), measure_univ]
  refine tsub_le_iff_right.mpr ?_
  calc
    1 = ENNReal.ofReal (1 - (q+q) + (q+q)) := by rw [sub_add_cancel, ENNReal.ofReal_one]
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal (le_max_right ..))
      (both_lower hij hb pairs))

end Unisono.Solutions.Tight.Bellman.Transit
