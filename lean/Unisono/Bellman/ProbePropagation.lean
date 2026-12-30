-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeGrid
import Unisono.Bellman.Forward
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightStatic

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

private theorem sharedSquare_lower {i j : H} (hij : i ≠ j) {cap : ℝ} (hc : 0 < cap)
    (pairs : ℕ) (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) :
    ENNReal.ofReal (max 0 (1/4 - splitMomentCap pop.splitCap) *
      squareLayers Real.pi cap pairs 0 ds) ≤
      ∫⁻ ω : U, ENNReal.ofReal (sharedSquare i j cap ω) ∂unifiedMeasure := by
  have hm := (sharedSquare_measurable (R := R) i j cap).ennreal_ofReal
  have h := squareLayers_lower (R := R) hij hc le_rfl hc.le pairs ds hd
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  rw [ENNReal.ofReal_mul (le_max_left ..),unifiedMeasure,lintegral_prod _ hm.aemeasurable]
  refine (mul_le_mul_right h _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  simp only [sharedSquare,ENNReal.ofReal_mul' (sq_nonneg _)]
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
      sharedSquare dep.sender (dep.host r) (B+B) ω)

omit support in
theorem rebate_measurable : Measurable (rebate dep la c kn r) := by
  unfold rebate
  split
  · exact measurable_const
  exact (((measurable_const.min (propagation_measurable dep (dep.host r))).const_mul _).add
    (sharedSquare_measurable ..)).ennreal_ofReal

include hk in
theorem propagationSaving_le (pairs : ℕ) (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) :
    ENNReal.ofReal (propagationSaving cfg tp r Real.pi pairs ds) ≤
      ∫⁻ ω : U, rebate dep la c kn r ω ∂unifiedMeasure := by
  unfold propagationSaving
  by_cases hr : dep.host r = dep.sender
  · rw [ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
    exact ENNReal.ofReal_zero.le.trans zero_le
  rw [ite_eq_right (show (cfg).host r ≠ (cfg).sender from hr)]
  have hB := tightParams_syncBudget_pos dep la c hk
  have hs := radius_nonneg dep la c hk r (le_refl (0 : ℝ))
  have hl := propagationMeanLower_le dep (dep.host r) hB.le (fun _ => Ne.symm hr) pairs
  have hq := sharedSquare_lower (R := R) (Ne.symm hr) (add_pos hB hB) pairs ds hd
  change ENNReal.ofReal ((slope+slope) * propagationMeanLower Real.pi B pairs +
    max 0 (((1/(1+1)) * (1/(1+1)) : ℝ) - splitMomentCap pop.splitCap) * squareLayers Real.pi (B+B) pairs 0 ds) ≤ _
  have h₄ : ((1/(1+1)) * (1/(1+1)) : ℝ) = 1/4 := by
    norm_num
  rw [h₄]
  refine (ENNReal.ofReal_add_le ..).trans ?_
  rw [ENNReal.ofReal_mul (add_nonneg hs hs)]
  refine (add_le_add (mul_le_mul_right hl _) hq).trans ?_
  have hm : Measurable fun ω : U => ENNReal.ofReal (slope+slope) *
      ENNReal.ofReal (min B (propagationCredit dep ω (dep.host r))) :=
    (measurable_const.min (propagation_measurable dep _)).ennreal_ofReal.const_mul _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm]
  refine lintegral_mono fun ω => ?_
  rw [rebate,ite_eq_right hr, ENNReal.ofReal_add (mul_nonneg (add_nonneg hs hs)
    (le_min hB.le (propagationCredit_nonneg ..))) (sharedSquare_nonneg ..),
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

variable (kn) in
/-- The capped half RTT plus the slope term is already covered by
the initial price and the path delays. It supplies a minimum amount
to deduct from even on frames with no covering endpoints. -/
def pathRadius (ω : U) : ℝ :=
  slope + min (B+B) (baseRtt (extractHyper ω.1) dep.sender (dep.host r)) / 2

include hk in
theorem rebate_le_difference (hr : dep.host r ≠ dep.sender) {w v : ℝ}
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
  rw [rebate,ite_eq_right hr,← ENNReal.ofReal_add (sq_nonneg _)
    (add_nonneg (mul_nonneg (add_nonneg hs hs) hd) (sharedSquare_nonneg ..))]
  apply ENNReal.ofReal_le_ofReal
  change (E * max 0 (w-z))^2 + ((slope+slope)*d + (1/4 - (f-1/2)^2)*t^2) ≤ _
  rw [hfm]
  exact deductSquare he hs ht hm hd hdt hx (min_le_right ..) hw hv

end Unisono.Solutions.Tight.Bellman.ProbeGrid
