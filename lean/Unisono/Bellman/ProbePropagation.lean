-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeGrid
import Unisono.Bellman.Forward
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightStatic
import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission

/-!
# Common propagation in the probe estimate

Both directions of an exchange spend time in flight. The shorter leg
reduces the error of the midpoint estimate. Integrate the resulting
reduction at fixed path parameters first, so the directional split may
depend on the round trip. The receiver never needs either quantity.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt baseSplit)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

local notation "E" => Real.exp maxClockLogRate
local notation "D" => Real.exp (-maxClockLogRate)

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
local notation "U" => UnifiedSpace H R

private theorem squareLayer {i j : H} (hij : i ≠ j) {cap lo hi : ℝ}
    (hl : 0 ≤ lo) (h : lo ≤ hi) (hu : 0 < hi) (hc : hi ≤ cap) (pairs : ℕ) :
    ENNReal.ofReal ((hi^2 - lo^2) * longRttMass Real.pi hi pairs) +
      (∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        ((min cap (baseRtt (extractHyper θ) i j))^2 - hi^2) ∂hyperMeasure) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        ((min cap (baseRtt (extractHyper θ) i j))^2 - lo^2) ∂hyperMeasure := by
  have hp := pow_le_pow_left₀ hl h 2
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hp)]
  refine (add_le_add (mul_le_mul_right (longRttMass_le (R := R) hij hu pairs) _) le_rfl).trans ?_
  have hm : Measurable fun θ : HyperSpace H R =>
      if hi < baseRtt (extractHyper θ) i j then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_baseRtt_hyper ..))
      measurable_const measurable_const
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (hm.const_mul (ENNReal.ofReal (hi^2-lo^2)))]
  refine lintegral_mono fun θ => ?_
  by_cases hb : hi < baseRtt (extractHyper θ) i j
  · rw [ite_eq_left hb,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr hp)
      (sub_nonneg.mpr (pow_le_pow_left₀ hu.le (le_min hc hb.le) 2))]
    apply ENNReal.ofReal_le_ofReal
    linarith only
  rw [ite_eq_right hb,mul_zero,zero_add]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left hp _)

/-- Right endpoint sums bound the clipped second moment for arbitrary
lists of positive deadlines. -/
theorem squareLayers_lower {i j : H} (hij : i ≠ j) {cap lo : ℝ}
    (hc : 0 < cap) (hl : 0 ≤ lo) (h : lo ≤ cap) (pairs : ℕ) (ds : List ℝ)
    (hd : ∀ d ∈ ds, 0 < d) :
    ENNReal.ofReal (squareLayers Real.pi cap pairs lo ds) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        ((min cap (baseRtt (extractHyper θ) i j))^2 - lo^2) ∂hyperMeasure := by
  induction ds generalizing lo with
  | nil =>
    change ENNReal.ofReal ((cap*cap - lo*lo) * longRttMass Real.pi cap pairs) ≤ _
    rw [← sq,← sq]
    exact (le_add_of_nonneg_right zero_le).trans (squareLayer hij hl h hc le_rfl pairs)
  | cons d ds ih =>
    let hi := max lo (min d cap)
    have hu : 0 < hi := lt_of_lt_of_le (lt_min (hd d List.mem_cons_self) hc) (le_max_right ..)
    have hh : hi ≤ cap := max_le h (min_le_right ..)
    change ENNReal.ofReal ((hi*hi - lo*lo) * longRttMass Real.pi hi pairs +
      squareLayers Real.pi cap pairs hi ds) ≤ _
    rw [← sq,← sq]
    exact (ENNReal.ofReal_add_le ..).trans
      ((add_le_add le_rfl (ih hu.le hh fun x hx => hd x (List.mem_cons_of_mem d hx))).trans
        (squareLayer hij hl (le_max_left ..) hu hh pairs))

/-- Product of the directional shares times the clipped squared RTT. -/
def sharedSquare (i j : H) (cap : ℝ) (ω : U) : ℝ :=
  (1/4 - (baseSplit (extractHyper ω.1) (extractDyn ω.2) i j - 1/2)^2) *
    (min cap (baseRtt (extractHyper ω.1) i j))^2

omit support in
private theorem sharedSquare_nonneg (i j : H) (cap : ℝ) (ω : U) :
    0 ≤ sharedSquare i j cap ω := by
  refine mul_nonneg ?_ (sq_nonneg _)
  have ha := PathSample.baseSplit_pos (extractHyper ω.1) (extractDyn ω.2) i j
  have hb := PathSample.baseSplit_lt_one (extractHyper ω.1) (extractDyn ω.2) i j
  nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hb.le)]

omit support in
private theorem sharedSquare_measurable (i j : H) (cap : ℝ) :
    Measurable (sharedSquare (R := R) i j cap) := by
  have hb : Measurable fun ω : U => baseRtt (extractHyper ω.1) i j :=
    (measurable_baseRtt_hyper i j).comp measurable_fst
  have hs := measurable_baseSplit (R := R) i j
  exact (measurable_const.sub ((hs.sub_const _).pow_const (2:ℕ))).mul
    ((measurable_const.min hb).pow_const (2:ℕ))

/-- Once the admission test is impossible the receiver contributes
zero clock error. Use the whole clipped square and the slope square
on that event, replacing the directional share. -/
def creditedSquare (i j : H) (cap gate s : ℝ) (ω : U) : ℝ :=
  if gate < baseRtt (extractHyper ω.1) i j then 1/4 * cap^2 + s^2
  else sharedSquare i j cap ω

omit support in
private theorem creditedSquare_nonneg (i j : H) (cap gate s : ℝ) (ω : U) :
    0 ≤ creditedSquare i j cap gate s ω := by
  unfold creditedSquare
  split
  · exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  exact sharedSquare_nonneg ..

omit support in
private theorem creditedSquare_measurable (i j : H) (cap gate s : ℝ) :
    Measurable (creditedSquare (R := R) i j cap gate s) :=
  Measurable.ite (measurableSet_lt measurable_const
    ((measurable_baseRtt_hyper i j).comp measurable_fst))
    measurable_const (sharedSquare_measurable ..)

private theorem creditedSquare_lower {i j : H} (hij : i ≠ j) {cap gate : ℝ} (s : ℝ)
    (hc : 0 < cap) (hg : cap ≤ gate) (pairs : ℕ) (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) :
    ENNReal.ofReal (max 0 (1/4 - splitMomentCap pop.splitCap) *
      squareLayers Real.pi cap pairs 0 ds +
      (min (1/4) (splitMomentCap pop.splitCap) * cap^2 + s^2) * longRttMass Real.pi gate pairs) ≤
      ∫⁻ ω : U, ENNReal.ofReal (creditedSquare i j cap gate s ω) ∂unifiedMeasure := by
  have hm := (creditedSquare_measurable (R := R) i j cap gate s).ennreal_ofReal
  have h := squareLayers_lower (R := R) hij hc le_rfl hc.le pairs ds hd
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  let q := splitMomentCap pop.splitCap
  let extra := min (1/4) q * cap^2 + s^2
  have hn : 0 ≤ extra := add_nonneg (mul_nonneg
    (le_min (by norm_num) (splitMomentCap_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  refine (ENNReal.ofReal_add_le ..).trans ?_
  rw [ENNReal.ofReal_mul (le_max_left ..), ENNReal.ofReal_mul hn, unifiedMeasure,
    lintegral_prod _ hm.aemeasurable]
  refine (add_le_add (mul_le_mul_right h _)
    (mul_le_mul_right (longRttMass_le (R := R) hij (hc.trans_le hg) pairs) _)).trans ?_
  have ht : Measurable fun θ : HyperSpace H R =>
      if gate < baseRtt (extractHyper θ) i j then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_baseRtt_hyper ..))
      measurable_const measurable_const
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ (ht.const_mul (ENNReal.ofReal extra))]
  refine lintegral_mono fun θ => ?_
  by_cases hb : gate < baseRtt (extractHyper θ) i j
  · simp only [creditedSquare, hb, ↓reduceIte, min_eq_left (hg.trans hb.le),
      lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_mul (le_max_left ..),
      ← ENNReal.ofReal_add (mul_nonneg (le_max_left ..) (sq_nonneg _)) hn]
    apply ENNReal.ofReal_le_ofReal
    have he : max 0 (1/4-q) + min (1/4) q = 1/4 := by
      rcases le_total (1/4) q with ha | ha
      · rw [max_eq_left (sub_nonpos.mpr ha), min_eq_left ha, zero_add]
      rw [max_eq_right (sub_nonneg.mpr ha), min_eq_right ha, sub_add_cancel]
    dsimp only [extra]
    rw [← add_assoc, ← add_mul, he]
  simp only [creditedSquare, hb, ↓reduceIte, mul_zero, add_zero,
    sharedSquare, ENNReal.ofReal_mul' (sq_nonneg _)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (splitProduct_lower hij θ) _

variable (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "B" => DerivedParams.syncBudget tp
local notation "slope" => radius cfg tp r 0

variable (kn) in
/-- A time-independent deduction on this path. The same deduction
will be applied to each accrued frame, including paths with no replies. -/
def rebate (ω : U) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    ENNReal.ofReal ((slope + slope) * min B (propagationCredit dep ω (dep.host r)) +
      creditedSquare dep.sender (dep.host r) (B+B) (exclusionThreshold tp) slope ω)

omit support in
theorem rebate_measurable : Measurable (rebate dep la c kn r) := by
  unfold rebate
  split
  · exact measurable_const
  exact (((measurable_const.min (propagation_measurable dep (dep.host r))).const_mul _).add
    (creditedSquare_measurable ..)).ennreal_ofReal

include hk in
theorem propagationSaving_le (pairs : ℕ) (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) :
    ENNReal.ofReal (propagationSaving cfg tp r Real.pi pairs ds +
      excludedSaving cfg tp r Real.pi pairs) ≤
      ∫⁻ ω : U, rebate dep la c kn r ω ∂unifiedMeasure := by
  unfold propagationSaving excludedSaving
  by_cases hr : dep.host r = dep.sender
  · simp only [ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
    change ENNReal.ofReal (0+0) ≤ _
    rw [zero_add, ENNReal.ofReal_zero]
    exact zero_le
  simp only [ite_eq_right (show (cfg).host r ≠ (cfg).sender from hr)]
  have hB := tightParams_syncBudget_pos dep la c hk
  have hs := radius_nonneg dep la c hk r (le_refl (0 : ℝ))
  have hl := propagationMeanLower_le dep (dep.host r) hB.le (fun _ => Ne.symm hr) pairs
  have hq := creditedSquare_lower (R := R) (Ne.symm hr) slope (add_pos hB hB)
    (show B+B ≤ exclusionThreshold tp from le_max_left ..) pairs ds hd
  change ENNReal.ofReal (((slope+slope) * propagationMeanLower Real.pi B pairs +
    max 0 (((1/(1+1)) * (1/(1+1)) : ℝ) - splitMomentCap pop.splitCap) *
      squareLayers Real.pi (B+B) pairs 0 ds) +
    (min (((1/(1+1)) * (1/(1+1))) : ℝ) (splitMomentCap pop.splitCap) * ((B+B)*(B+B)) +
      slope*slope) * longRttMass Real.pi (exclusionThreshold tp) pairs) ≤ _
  have h₄ : ((1/(1+1)) * (1/(1+1)) : ℝ) = 1/4 := by
    norm_num
  rw [h₄, add_assoc, ← sq (B+B), ← sq slope]
  refine (ENNReal.ofReal_add_le ..).trans ?_
  rw [ENNReal.ofReal_mul (add_nonneg hs hs)]
  refine (add_le_add (mul_le_mul_right hl _) hq).trans ?_
  have hm : Measurable fun ω : U => ENNReal.ofReal (slope+slope) *
      ENNReal.ofReal (min B (propagationCredit dep ω (dep.host r))) :=
    (measurable_const.min (propagation_measurable dep _)).ennreal_ofReal.const_mul _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm]
  refine lintegral_mono fun ω => ?_
  rw [rebate,ite_eq_right hr, ENNReal.ofReal_add (mul_nonneg (add_nonneg hs hs)
    (le_min hB.le (propagationCredit_nonneg ..))) (creditedSquare_nonneg ..),
    ENNReal.ofReal_mul (add_nonneg hs hs)]

omit pop support in
/-- The product x(t-x) increases up to the midpoint. The shorter leg
has length at most t/2 after clipping, in worst-case clock units. -/
private theorem product_le {e t m d : ℝ} (he : 1 ≤ e) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hd : d ≤ t/2) (hx : t*m ≤ e*d) :
    m * (1-m) * t^2 ≤ e^2 * ((t-d)*d) := by
  have he' := zero_le_one.trans he
  have hi := mul_le_mul_of_nonneg_left hd he'
  have hm' : 0 ≤ e*t - (e*d+t*m) := by linarith only [hi,hx]
  have hg := mul_nonneg (sub_nonneg.mpr hx) hm'
  have hf := mul_nonneg (sub_nonneg.mpr (le_mul_of_one_le_left ht he)) (mul_nonneg ht hm)
  nlinarith only [hg,hf]

omit pop support in
private theorem deductSquare {e s t w v z d m : ℝ}
    (he : 1 ≤ e) (hs : 0 ≤ s) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (hdt : d ≤ t/2) (hx : t*m ≤ e*d)
    (hz : d ≤ z) (hw : w ≤ v) (hv : s + t/2 ≤ v) :
    (e * max 0 (w-z))^2 + ((s+s)*d + m*(1-m)*t^2) ≤ (e*v)^2 := by
  have h₁ : max 0 (w-z) ≤ v-d := max_le (by linarith only [hs,hv,hdt]) (sub_le_sub hw hz)
  have h₂ := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans he) (le_max_left 0 (w-z)))
    (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans he)) 2
  have h₃ := le_mul_of_one_le_left (mul_nonneg (add_nonneg hs hs) hd)
    (one_le_pow₀ he (n := 2))
  have h₄ := mul_le_mul_of_nonneg_right hv (mul_nonneg (sq_nonneg e) hd)
  nlinarith only [h₂,h₃,h₄,product_le he ht hm hdt hx]

/-! A second bound for the same paths uses the directional split on
each admissible draw. The grid is purely an analysis device. -/

omit pop support in
theorem gridSlope_ge (pairs : ℕ) : E / 2 ≤ (gridSlope pairs : ℝ) := by
  rw [gridSlope, maxClockLogRateK_eq]
  change _ ≤ (E + 1 / (↑(pairs + 1) : ℝ)) / (1+1)
  rw [one_add_one_eq_two]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by norm_num)

omit pop support in
theorem gridSlope_half (pairs : ℕ) : 1 / 2 ≤ (gridSlope pairs : ℝ) :=
  le_trans (div_le_div_of_nonneg_right (Real.one_le_exp maxClockLogRate_pos.le)
    (by norm_num)) (gridSlope_ge pairs)

omit pop support in
theorem gridIntercept_floor (pairs : ℕ) (ds : List ℝ) :
    E * slope ≤ gridIntercept cfg tp r pairs ds := by
  rw [gridIntercept,maxClockLogRateK_eq]
  exact le_max_left ..

def gatedRtt (i j : H) (g : ℝ) (ω : U) : ℝ :=
  if baseRtt (extractHyper ω.1) i j ≤ g then baseRtt (extractHyper ω.1) i j else 0

omit support in
private theorem gatedRtt_measurable (i j : H) (g : ℝ) :
    Measurable (gatedRtt (R := R) i j g) := by
  have h : Measurable fun ω : U => baseRtt (extractHyper ω.1) i j :=
    (measurable_baseRtt_hyper i j).comp measurable_fst
  exact Measurable.ite (measurableSet_le h measurable_const) h measurable_const

private theorem gatedRtt_bound {i j : H} (h : i ≠ j) {g : ℝ} (hg : 0 < g) (pairs : ℕ) :
    FrameBound dep (fun ω _ => gatedRtt i j g ω)
      (Real.sqrt (truncatedRttSqUpper Real.pi g pairs)) := by
  have hu := truncatedRttSqUpper_real g hg pairs
  refine FrameBound.static (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt ((fpBaseRttTruncSq_nonneg g).trans hu)]
  have hm := measurable_baseRtt_hyper (R := R) i j
  have hd := measurableSet_le hm (measurable_const (a := g))
  refine le_trans ?_ ((unified_baseRtt_sq_trunc_lintegral_le (R := R) h g).trans
    (ENNReal.ofReal_le_ofReal hu))
  rw [← lintegral_unified_fst (((hm.pow_const 2).ennreal_ofReal).indicator hd)]
  refine lintegral_mono fun ω => ?_
  simp only [gatedRtt, Set.indicator, Set.mem_ofPred_eq]
  split
  · exact le_rfl
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero, le_refl]

variable (kn) in
def directionalRadius (pairs : ℕ) (ds : List ℝ) (ω : U) : ℝ :=
  if dep.host r = dep.sender then 0 else
  let g := exclusionThreshold tp
  gridIntercept cfg tp r pairs ds +
    (gridSlope pairs - 1/2) * gatedRtt dep.sender (dep.host r) g ω +
    |staticOffset dep.sender (dep.host r) g ω|

omit support in
theorem directional_measurable (pairs : ℕ) (ds : List ℝ) :
    Measurable (directionalRadius dep la c kn r pairs ds) := by
  unfold directionalRadius
  split
  · exact measurable_const
  exact (measurable_const.add (measurable_const.mul (gatedRtt_measurable ..))).add
    (measurable_staticOffset ..).abs

include hk in
theorem directional_bound (pairs : ℕ) (ds : List ℝ) :
    FrameBound dep (fun ω _ => directionalRadius dep la c kn r pairs ds ω)
      (Real.sqrt (directionalEnergy cfg tp r Real.pi pairs ds)) := by
  by_cases hr : dep.host r = dep.sender
  · simp only [directionalRadius,ite_eq_left hr]
    exact FrameBound.static (Real.sqrt_nonneg _) (by simp)
  let g := exclusionThreshold tp
  let a := gridIntercept cfg tp r pairs ds
  have hg : 0 < g := lt_of_lt_of_le (add_pos (tightParams_syncBudget_pos dep la c hk)
    (tightParams_syncBudget_pos dep la c hk)) (le_max_left ..)
  have ha : 0 ≤ a := (mul_nonneg (Real.exp_pos _).le
    (radius_nonneg dep la c hk r le_rfl)).trans (gridIntercept_floor dep la c r pairs ds)
  have h₀ : FrameBound dep (fun _ _ => a) a :=
    FrameBound.static ha (by rw [lintegral_const,measure_univ,mul_one])
  have h₁ := (gatedRtt_bound dep (Ne.symm hr) hg pairs).scale (sub_nonneg.mpr (gridSlope_half pairs))
  have h₂ : FrameBound dep (fun ω _ => |staticOffset dep.sender (dep.host r) g ω|)
      (Real.sqrt (staticOffsetSqUpper Real.pi g pairs)) := by
    refine FrameBound.static (Real.sqrt_nonneg _) ?_
    simp only [sq_abs,Real.sq_sqrt (staticOffsetSqUpper_nonneg g pairs)]
    exact staticOffsetSqUpper_real _ _ g hg pairs
  have h := (h₀.add h₁ (fun _ => measurable_const)).add h₂
    (fun _ => measurable_const.add (measurable_const.mul (gatedRtt_measurable ..)))
  rw [directionalEnergy,ite_eq_right (show (cfg).host r ≠ (cfg).sender from hr)]
  simp only [directionalRadius,ite_eq_right hr]
  let v := a + (gridSlope pairs - 1 / (1+1)) * Real.sqrt (truncatedRttSqUpper Real.pi g pairs) +
    Real.sqrt (staticOffsetSqUpper Real.pi g pairs)
  change FrameBound dep _ (Real.sqrt (v*v))
  unfold v
  rw [one_add_one_eq_two, ← sq, Real.sqrt_sq h.1]
  exact h

omit support in
/-- The common part of the two legs cancels exactly on the same draw.
The uncertainty left over depends on their difference. -/
theorem directional_eq (hr : dep.host r ≠ dep.sender)
    (hg : baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (pairs : ℕ) (ds : List ℝ) :
    directionalRadius dep la c kn r pairs ds p + E * propagationCredit dep p (dep.host r) =
      gridIntercept cfg tp r pairs ds +
        gridSlope pairs * baseRtt (extractHyper p.1) dep.sender (dep.host r) := by
  simp only [directionalRadius,ite_eq_right hr,gatedRtt,staticOffset,ite_eq_left hg]
  let b := baseRtt (extractHyper p.1) dep.sender (dep.host r)
  let f := baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
  change _ + E * (D * (b/2 - |(f-1/2)*b|)) = _
  rw [← mul_assoc E, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [f,b]
  ring

omit support in
include hk in
theorem directional_nonneg (pairs : ℕ) (ds : List ℝ) :
    0 ≤ directionalRadius dep la c kn r pairs ds p := by
  unfold directionalRadius
  split
  · exact le_rfl
  refine add_nonneg (add_nonneg ((mul_nonneg (Real.exp_pos _).le
    (radius_nonneg dep la c hk r le_rfl)).trans (gridIntercept_floor dep la c r pairs ds))
    (mul_nonneg (sub_nonneg.mpr (gridSlope_half pairs)) ?_)) (abs_nonneg _)
  unfold gatedRtt
  split
  · exact PathSample.baseRtt_nonneg ..
  · exact le_rfl

variable (kn) in
/-- The capped half RTT plus the slope term is already covered by
the initial price and the path delays. It supplies a minimum amount
to deduct from even on frames with no covering endpoints. -/
def pathRadius (ω : U) : ℝ :=
  slope + min (B+B) (baseRtt (extractHyper ω.1) dep.sender (dep.host r)) / 2

include hk in
theorem rebate_le_difference (hr : dep.host r ≠ dep.sender)
    (hgate : baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp) {w v : ℝ}
    (hw : w ≤ v) (hv : pathRadius dep la c kn r p ≤ v) :
    ENNReal.ofReal ((E * max 0 (w - propagationCredit dep p (dep.host r)))^2) +
      rebate dep la c kn r p ≤ ENNReal.ofReal ((E*v)^2) := by
  let b := baseRtt (extractHyper p.1) dep.sender (dep.host r)
  let f := baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
  let m := 1/2 - |f-1/2|
  let t := min (B+B) b
  let z := propagationCredit dep p (dep.host r)
  let d := min B z
  have hb : 0 ≤ b := PathSample.baseRtt_nonneg ..
  have hf : 0 < f := PathSample.baseSplit_pos ..
  have hg : f < 1 := PathSample.baseSplit_lt_one ..
  have hm : 0 ≤ m := sub_nonneg.mpr (abs_le.mpr ⟨by linarith only [hf],by linarith only [hg]⟩)
  have hm' : m ≤ 1/2 := sub_le_self _ (abs_nonneg _)
  have hz : z = D * (b*m) := by
    change D * (b/2 - |(f-1/2)*b|) = _
    rw [abs_mul,abs_of_nonneg hb]
    dsimp only [m]
    ring
  have hB := (tightParams_syncBudget_pos dep la c hk).le
  have hs := radius_nonneg dep la c hk r (le_refl (0 : ℝ))
  have he := Real.one_le_exp maxClockLogRate_pos.le
  have ht : 0 ≤ t := le_min (add_nonneg hB hB) hb
  have hd : 0 ≤ d := le_min hB (propagationCredit_nonneg ..)
  have hdt : d ≤ t/2 := by
    have h₁ : d ≤ B := min_le_left ..
    have h₂ : d ≤ b/2 := calc
      d ≤ z := min_le_right ..
      _ = D * (b*m) := hz
      _ ≤ b*m := mul_le_of_le_one_left (mul_nonneg hb hm)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr maxClockLogRate_pos.le))
      _ ≤ b/2 := by linarith only [mul_le_mul_of_nonneg_left hm' hb]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact le_min (by linarith only [h₁]) (by linarith only [h₂])
  have hx : t*m ≤ E*d := by
    rw [show d = min B z from rfl, mul_min_of_nonneg _ _ (Real.exp_pos maxClockLogRate).le]
    refine le_min (le_trans ?_ (le_mul_of_one_le_left hB he)) ?_
    · have h₁ : t ≤ B+B := min_le_left ..
      linarith only [h₁, mul_le_mul_of_nonneg_left hm' ht]
    rw [hz,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    exact mul_le_mul_of_nonneg_right (min_le_right ..) hm
  have hfm : 1/4 - (f-1/2)^2 = m*(1-m) := by
    dsimp only [m]
    nlinarith only [sq_abs (f-1/2)]
  rw [rebate,ite_eq_right hr,creditedSquare,ite_eq_right (not_lt.mpr hgate),
    ← ENNReal.ofReal_add (sq_nonneg _)
    (add_nonneg (mul_nonneg (add_nonneg hs hs) hd) (sharedSquare_nonneg ..))]
  apply ENNReal.ofReal_le_ofReal
  change (E * max 0 (w-z))^2 + ((slope+slope)*d + (1/4 - (f-1/2)^2)*t^2) ≤ _
  rw [hfm]
  exact deductSquare he hs ht hm hd hdt hx (min_le_right ..) hw hv

include hk in
/-- Even when no plays are possible, the deduction fits in the
price charged for propagation alone. -/
theorem rebate_le_pathRadius (hr : dep.host r ≠ dep.sender) :
    rebate dep la c kn r p ≤ ENNReal.ofReal ((E * pathRadius dep la c kn r p)^2) := by
  by_cases h : baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp
  · exact (le_add_of_nonneg_left zero_le).trans
      (rebate_le_difference dep la c hk p r hr h (le_refl (pathRadius dep la c kn r p)) le_rfl)
  have hb : B+B ≤ baseRtt (extractHyper p.1) dep.sender (dep.host r) :=
    (show B+B ≤ exclusionThreshold tp from le_max_left ..).trans (lt_of_not_ge h).le
  rw [rebate, ite_eq_right hr, creditedSquare, ite_eq_left (lt_of_not_ge h), pathRadius, min_eq_left hb]
  apply ENNReal.ofReal_le_ofReal
  have hs := radius_nonneg dep la c hk r (le_refl (0 : ℝ))
  have hB := (tightParams_syncBudget_pos dep la c hk).le
  have hn : 0 ≤ slope + (B+B)/2 := add_nonneg hs (div_nonneg (add_nonneg hB hB) (by norm_num))
  refine le_trans ?_ (pow_le_pow_left₀ hn
    (le_mul_of_one_le_left hn (Real.one_le_exp maxClockLogRate_pos.le)) 2)
  linarith only [mul_le_mul_of_nonneg_left
    (min_le_left B (propagationCredit dep p (dep.host r))) (add_nonneg hs hs)]

variable (kn) in
/-- An excluded path cannot contribute a listener, even if its
overestimate of the clock radius happens to be zero. -/
theorem inactive_of_excluded (hr : dep.host r ≠ dep.sender)
    (hg : exclusionThreshold tp < baseRtt (extractHyper p.1) dep.sender (dep.host r)) (n : ℕ) :
    r ∉ active dep la c kn p n := by
  have hgate : syncBaseRttGate dep la c kn ≤ exclusionThreshold tp := by
    rw [← baseRttCeiling_real]
    exact le_max_right ..
  have hex : ¬ tightInGate dep la c kn r p.1 := fun h =>
    (not_le.mpr (hgate.trans_lt hg)) (((tightInGate_iff_rtt dep la c kn r p.1).mp h).resolve_left hr)
  rw [active, mem_listeners]
  rintro ⟨k, x, _, hpk, _⟩
  rw [unifiedTightSolution_plays_none_of_not_inGate dep la c kn p r hex k] at hpk
  cases hpk

variable (kn) in
/-- The sender never admits this remote. No continuous step can
cover the frame, hence its clock contribution is zero. -/
theorem width_eq_zero_of_excluded (hr : dep.host r ≠ dep.sender)
    (hg : exclusionThreshold tp < baseRtt (extractHyper p.1) dep.sender (dep.host r)) (n : ℕ) :
    width dep la c kn p r n = 0 := by
  apply uncovered_width dep la c p r
  rw [← mem_listeners (unifiedWorld dep p)]
  exact inactive_of_excluded dep la c kn p r hr hg n

end Unisono.Solutions.Tight.Bellman.ProbeGrid
