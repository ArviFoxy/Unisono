-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightSyncDelay
public import Unisono.Bellman.TransitModulation
public import Unisono.Bellman.TransitOrder
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Mean delays at random packet times

The same base RTT gate applies to all parts of a packet's journey.
Integrals keep its probability mass. A switch may affect the time of
interest, provided the index at that time does not look at the selected
innovation. This avoids charging every redraw in the lifetime of the run.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Transit
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorld.PathSample Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedBoundKernel
open QueueModulation (tanhMeanGain_nonneg tanh_mean)

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}
local notation "U" => UnifiedSpace H R

/-- At a single packet time the mean multiplier is strictly smaller
than the envelope used for a supremum over a probe window. Either
term can disappear in the final cost if a later bound saturates. -/
theorem jitterMeanGain_lt_peak [pop : WorldPrior ℝ] [support : TimingSupport pop] :
    (jitterMeanGain : ℝ) < jitterVolatility 1 := by
  have hc : Real.cosh 1 - 1 ≤ 1 := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_one_lt_three, Real.exp_le_one_iff.mpr (neg_nonpos.mpr zero_le_one)]
  have hp : fpTanhSqBound ≤ 1/2 := by
    have hs : Real.sqrt 3 ≤ 2 := by
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    unfold fpTanhSqBound
    linarith only [one_div_le_one_div_of_le (show (0:ℝ) < Real.sqrt 3 by positivity) hs]
  have he : jitterExcess ≤ 1/2 :=
    (mul_le_mul hc hp fpTanhSqBound_pos.le zero_le_one).trans_eq (one_mul _)
  let s := sigmoid pop.volatilityCenter
  let w := pop.volatilityWidth
  have hw : 0 < w := support.positive _ (by simp [w, WorldPrior.positiveInputs])
  have hs : 0 < s := sigmoid_pos _
  have hm : jitterExcess * min 1 (s^2+w^2/12) ≤ 1/2 :=
    (mul_le_mul he (min_le_left _ _) (by positivity) (by norm_num)).trans_eq (mul_one _)
  rw [jitterMeanGain_real, jitterVolatility_real]
  simp only [fpVolExpPow, one_mul]
  refine lt_min ?_ ?_
  · change 1 + jitterExcess * min 1 (s^2+w^2/12) < Real.exp 1
    linarith only [hm, Real.add_one_le_exp 1]
  have hv : jitterExcess * min 1 (s^2+w^2/12) < s + ((w/4)^2/2 + w/4/2) := by
    rcases le_total 4 w with h|h
    · linarith only [h, hm, hs, sq_nonneg (w/4)]
    have hb := mul_le_mul he (min_le_right 1 (s^2+w^2/12)) (by positivity) (by norm_num)
    have ht : s ≤ 1 := (sigmoid_lt_one _).le
    nlinarith only [hb, hs, mul_le_of_le_one_right hs.le ht, hw, mul_le_mul_of_nonneg_left h hw.le]
  have hu := mul_le_mul (Real.add_one_le_exp s)
    (add_le_add_left (Real.add_one_le_exp ((w/4)^2/2)) (w/4/2)) (by positivity) (Real.exp_pos s).le
  refine lt_of_lt_of_le ?_ hu
  change 1 + jitterExcess * min 1 (s^2+w^2/12) < _
  linarith only [hv, mul_nonneg hs.le (show 0 ≤ (w/4)^2/2 + w/4/2 by positivity)]

/-- First moment on an event, without dividing by its probability. -/
structure Bound (S : Set U) (f : U → ℝ) (m : ℝ) : Prop where
  ms : MeasurableSet S
  meas : Measurable f
  pos : 0 ≤ m
  avg : (∫⁻ p, S.indicator (fun q => ENNReal.ofReal (f q)) p ∂unifiedMeasure) ≤ ENNReal.ofReal m

namespace Bound
variable {S : Set (UnifiedSpace H R)} {f g : UnifiedSpace H R → ℝ} {m n : ℝ}

theorem add (a : Bound S f m) (b : Bound S g n) :
    Bound S (fun p => f p + g p) (m+n) := by
  refine ⟨a.ms, a.meas.add b.meas, add_nonneg a.pos b.pos, ?_⟩
  rw [ENNReal.ofReal_add a.pos b.pos]
  refine le_trans ?_ (add_le_add a.avg b.avg)
  rw [← lintegral_add_left (a.meas.ennreal_ofReal.indicator a.ms)]
  apply lintegral_mono
  intro p
  simp only [Set.indicator]
  split
  · exact ENNReal.ofReal_add_le
  · simp only [add_zero, le_refl]

theorem scale (a : Bound S f m) {x : ℝ} (hx : 0 ≤ x) :
    Bound S (fun p => x * f p) (x*m) := by
  refine ⟨a.ms, measurable_const.mul a.meas, mul_nonneg hx a.pos, ?_⟩
  rw [ENNReal.ofReal_mul hx]
  refine le_trans ?_ (mul_le_mul_right a.avg (ENNReal.ofReal x))
  rw [← lintegral_const_mul _ (a.meas.ennreal_ofReal.indicator a.ms)]
  exact le_of_eq (lintegral_congr fun p => by
    simp only [Set.indicator, ENNReal.ofReal_mul hx]
    split <;> simp only [mul_zero])

theorem weaken (a : Bound S f m) (hg : Measurable g) (h : ∀ p, g p ≤ f p) :
    Bound S g m := by
  refine ⟨a.ms, hg, a.pos, le_trans (lintegral_mono ?_) a.avg⟩
  intro p
  simp only [Set.indicator]
  split
  · exact ENNReal.ofReal_le_ofReal (h p)
  · exact le_rfl

theorem restrict (a : Bound Set.univ f m) (hs : MeasurableSet S) : Bound S f m := by
  have ha := a.avg
  simp only [Set.indicator_univ] at ha
  refine ⟨hs, a.meas, a.pos, ?_⟩
  rw [lintegral_indicator hs]
  exact (setLIntegral_le_lintegral ..).trans ha

/-- The time, scale, active draw and RTT gate may depend on each
other. They must all be unchanged by replacing the sampled path.
This ensures the Gaussian law even with the event and scale attached. -/
theorem modulate (a : Bound S f m) {c : HyperCoord H R}
    (ev : c.Val → ℝ≥0 → ℝ) (hm : Measurable ev) (hv : Nonempty c.Val)
    (hl : Measure.map ev (hyperCoordLaw c) = stationaryLaw 1 1)
    {t z : U → ℝ} (ht : Measurable t) (hz : Measurable z)
    (off : ∀ (θ θ' : HyperSpace H R) ω, (∀ l ≠ c, θ l = θ' l) →
      ((θ,ω) ∈ S ↔ (θ',ω) ∈ S) ∧ f (θ,ω) = f (θ',ω) ∧
        z (θ,ω) = z (θ',ω) ∧ t (θ,ω) = t (θ',ω))
    {w : ℝ → ℝ → ℝ} {gain : ℝ → ℝ}
    (mw : Measurable (Function.uncurry w)) (mg : Measurable gain)
    (nw : ∀ g x, 0 ≤ w g x) (ng : ∀ x, 0 ≤ gain x)
    (limit : ∀ x, ∫⁻ g, ENNReal.ofReal (w g x) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (gain x))
    (b : Bound S (fun p => f p * gain (z p)) n) :
    Bound S (fun p => f p * w (stationaryPath 1 1 (ev (p.1 c)) (t p)) (z p)) n := by
  let Y (p : U) := ev (p.1 c)
  have my : Measurable Y := hm.comp ((measurable_pi_apply c).comp measurable_fst)
  have hy : HasLaw Y (stationaryLaw 1 1) unifiedMeasure :=
    (show HasLaw ev (stationaryLaw 1 1) (hyperCoordLaw c) from
      ⟨hm.aemeasurable, hl⟩).comp (hasLaw_unified_hyperCoord c)
  let X (p : U) := (S.indicator (fun q => ENNReal.ofReal (f q)) p, z p)
  have mx : Measurable X := (a.meas.ennreal_ofReal.indicator a.ms).prodMk hz
  have hx : HasLaw X (unifiedMeasure.map X) unifiedMeasure := ⟨mx.aemeasurable,rfl⟩
  have := (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure unifiedMeasure)
  have hi : IndepFun (fun p => (X p,t p)) Y unifiedMeasure := by
    refine (indepFun_unified_hyperCoord c hv (mx.prodMk ht) ?_).comp measurable_id hm
    intro θ θ' ω he
    obtain ⟨hs,hf,hz',ht'⟩ := off θ θ' ω he
    simp only [X, Set.indicator, hs, hf, hz', ht']
  have law := QueueModulation.sampled mx ht hx hy hi
  have ms := (measurable_stationaryPath_uncurry 1 1).comp (my.prodMk ht)
  refine ⟨a.ms, a.meas.mul (mw.comp (ms.prodMk hz)), b.pos, ?_⟩
  let F (q : ℝ × ℝ≥0∞ × ℝ) := q.2.1 * ENNReal.ofReal (w q.1 q.2.2)
  let G (q : ℝ≥0∞ × ℝ) := q.1 * ENNReal.ofReal (gain q.2)
  have mf : Measurable F := measurable_snd.fst.mul
    (mw.comp (measurable_fst.prodMk measurable_snd.snd)).ennreal_ofReal
  have mg' : Measurable G := measurable_fst.mul (mg.comp measurable_snd).ennreal_ofReal
  have h := law.lintegral_comp mf.aemeasurable
  rw [lintegral_prod_symm _ mf.aemeasurable] at h
  have step (q : ℝ≥0∞ × ℝ) : ∫⁻ g, F (g,q) ∂gaussianReal 0 1 ≤ G q := by
    dsimp only [F, G]
    have hw : Measurable (fun g => ENNReal.ofReal (w g q.2)) :=
      (mw.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [lintegral_const_mul _ hw]
    exact mul_le_mul_right (limit _) _
  have bound := h.trans_le ((lintegral_mono step).trans_eq
    (hx.lintegral_comp mg'.aemeasurable).symm)
  simp only [F, G, X, Y, Set.indicator, ite_mul, zero_mul] at bound
  have debt := b.avg
  simp only [Set.indicator, ENNReal.ofReal_mul' (nw _ _),
    ENNReal.ofReal_mul' (ng _)] at debt ⊢
  exact bound.trans debt

section Path
variable (a : Bound S f m) {c : HyperCoord H R}
    (ev : c.Val → ℝ≥0 → ℝ) (hm : Measurable ev) (hv : Nonempty c.Val)
    (hl : Measure.map ev (hyperCoordLaw c) = stationaryLaw 1 1)
    {t : UnifiedSpace H R → ℝ} (ht : Measurable t)
include a hm hv hl ht

theorem jitter [pop : WorldPrior ℝ] {z : U → ℝ} (hz : Measurable z)
    (off : ∀ (θ θ' : HyperSpace H R) ω, (∀ l ≠ c, θ l = θ' l) →
      ((θ,ω) ∈ S ↔ (θ',ω) ∈ S) ∧ f (θ,ω) = f (θ',ω) ∧
        z (θ,ω) = z (θ',ω) ∧ t (θ,ω) = t (θ',ω))
    (b : Bound S (fun p => f p * jitterGain (z p)) n) :
    Bound S (fun p => f p * Real.exp (volatilityAt (z p) *
      Real.tanh (stationaryPath 1 1 (ev (p.1 c)) (t p)))) n := by
  have mv : Measurable volatilityAt :=
    measurable_sigmoid.comp (measurable_const.add (measurable_const.mul measurable_id))
  exact a.modulate ev hm hv hl ht hz off (w := fun g x => Real.exp (volatilityAt x * Real.tanh g))
    (((mv.comp measurable_snd).mul (Streaming.continuous_tanh.measurable.comp measurable_fst)).exp)
    jitterGain_meas (fun _ _ => (Real.exp_pos _).le) jitterGain_nonneg jitter_path_mean b

/-- Average a fixed logit coupling while keeping the gate and the
other factors, including any previously sampled paths, unchanged. -/
theorem tanh (v : ℝ) (off : ∀ (θ θ' : HyperSpace H R) ω, (∀ l ≠ c, θ l = θ' l) →
      ((θ,ω) ∈ S ↔ (θ',ω) ∈ S) ∧ f (θ,ω) = f (θ',ω) ∧ t (θ,ω) = t (θ',ω)) :
    Bound S (fun p => f p * Real.exp (v * Real.tanh
      (stationaryPath 1 1 (ev (p.1 c)) (t p)))) (tanhMeanGain v * m) := by
  refine a.modulate ev hm hv hl ht (z := fun _ => 0) measurable_const ?_
    (w := fun g _ => Real.exp (v * Real.tanh g)) (gain := fun _ => tanhMeanGain v)
    ((Streaming.continuous_tanh.measurable.comp measurable_fst).const_mul v).exp measurable_const
    (fun _ _ => (Real.exp_pos _).le) (fun _ => tanhMeanGain_nonneg _) (fun _ => tanh_mean v) ?_
  · intro θ θ' ω he
    obtain ⟨hs,hf,hu⟩ := off θ θ' ω he
    exact ⟨hs, hf, rfl, hu⟩
  have h := a.scale (tanhMeanGain_nonneg v)
  simp only [mul_comm (tanhMeanGain v)] at h ⊢
  exact h

theorem wander (off : ∀ (θ θ' : HyperSpace H R) ω, (∀ l ≠ c, θ l = θ' l) →
      ((θ,ω) ∈ S ↔ (θ',ω) ∈ S) ∧ f (θ,ω) = f (θ',ω) ∧ t (θ,ω) = t (θ',ω)) :
    Bound S (fun p => f p * unitMod (stationaryPath 1 1 (ev (p.1 c)) (t p))) (1/2*m) := by
  refine a.modulate ev hm hv hl ht (z := fun _ => 0) measurable_const ?_
    (w := fun g _ => unitMod g) (gain := fun _ => 1/2)
    (continuous_unitMod.measurable.comp measurable_fst) measurable_const
    (fun _ _ => (unitMod_pos _).le) (by intro; norm_num) (fun _ => unit_mean) ?_
  · intro θ θ' ω he
    obtain ⟨hs,hf,hu⟩ := off θ θ' ω he
    exact ⟨hs, hf, rfl, hu⟩
  have h := a.scale (show (0:ℝ) ≤ 1/2 by norm_num)
  simp only [mul_comm (1/2:ℝ)] at h ⊢
  exact h

end Path

section Gaussian
variable (a : Bound S f m) {c : ℤ → HyperCoord H R}
    (ev : ∀ k, (c k).Val → ℝ) (hm : ∀ k, Measurable (ev k))
    (hv : ∀ k, Nonempty (c k).Val)
    (hl : ∀ k, Measure.map (ev k) (hyperCoordLaw (c k)) = gaussianReal 0 1)
    {M : UnifiedSpace H R → ℤ} (hM : Measurable M)
    (ho : ∀ k (θ θ' : HyperSpace H R) ω, (∀ l ≠ c k, θ l = θ' l) →
      ((θ,ω) ∈ S ↔ (θ',ω) ∈ S) ∧ f (θ,ω) = f (θ',ω) ∧ M (θ,ω) = M (θ',ω))
include a hm hv hl hM ho

/-- Integrate any nonnegative function of the selected Gaussian mark
against the amplitude and event that are unchanged by that draw. -/
private theorem selected {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (hc : 0 ≤ n)
    (hC : ∫⁻ z : ℝ, ENNReal.ofReal (w z) ∂gaussianReal 0 1 ≤ ENNReal.ofReal n) :
    Bound S (fun p => f p * w (ev (M p) (p.1 (c (M p))))) (n*m) := by
  have hG : Measurable fun p : U => ev (M p) (p.1 (c (M p))) :=
    measurable_int_lookup (f := fun (p : U) k => ev k (p.1 (c k)))
      (fun k => (hm k).comp ((measurable_pi_apply (c k)).comp measurable_fst)) hM
  refine ⟨a.ms, a.meas.mul (hw.comp hG), mul_nonneg hc a.pos, ?_⟩
  have h := lintegral_unified_regime_apply_le ev hm hv hl
    (a.meas.ennreal_ofReal.indicator a.ms) hM (by
      intro k θ θ' ω he
      obtain ⟨hs,hf,hi⟩ := ho k θ θ' ω he
      simp only [Set.indicator, hs, hf, hi]) hw.ennreal_ofReal hC
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (h.trans (mul_le_mul_right a.avg _))
  apply le_of_eq
  apply lintegral_congr
  intro p
  simp only [Set.indicator, ENNReal.ofReal_mul' (hn _)]
  split <;> simp only [zero_mul]

theorem gauss (σ : ℝ) :
    Bound S (fun p => f p * Real.exp (σ * ev (M p) (p.1 (c (M p))))) (m * Real.exp (σ^2/2)) := by
  rw [mul_comm m]
  refine a.selected ev hm hv hl hM ho (w := fun z => Real.exp (σ*z))
    (by fun_prop) (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le ?_
  exact (lintegral_exp_of_hasLaw_gaussian (Z := id)
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ σ).le

/-- Integrate the volatility draw of the selected regime. The time and
the amplitude can depend on other network marks. Only this innovation
must leave the event, amplitude, and regime selection unchanged. -/
theorem volatility [pop : WorldPrior ℝ] :
    Bound S (fun p => f p * jitterGain (ev (M p) (p.1 (c (M p))))) (jitterMeanGain * m) :=
  a.selected ev hm hv hl hM ho jitterGain_meas jitterGain_nonneg
    jitterMeanGain_nonneg jitter_gain_mean

end Gaussian

theorem mark (a : Bound S f m) {c : ℤ → DynCoord H R}
    (ev : ∀ k, (c k).Val → ℝ) (hm : ∀ k, Measurable (ev k))
    (hv : ∀ k, Nonempty (c k).Val)
    {M : U → ℤ} (hM : Measurable M)
    (ho : ∀ k θ (ω ω' : DynSpace H R), (∀ l ≠ c k, ω l = ω' l) →
      ((θ,ω) ∈ S ↔ (θ,ω') ∈ S) ∧ f (θ,ω) = f (θ,ω') ∧ M (θ,ω) = M (θ,ω'))
    {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (hc : 0 ≤ n)
    (hl : ∀ k, ∫⁻ x, ENNReal.ofReal (w (ev k x)) ∂dynCoordLaw (c k) ≤ ENNReal.ofReal n) :
    Bound S (fun p => f p * w (ev (M p) (p.2 (c (M p))))) (n*m) := by
  have hG : Measurable fun p : U => ev (M p) (p.2 (c (M p))) :=
    measurable_int_lookup (f := fun (p : U) k => ev k (p.2 (c k)))
      (fun k => (hm k).comp ((measurable_pi_apply (c k)).comp measurable_snd)) hM
  refine ⟨a.ms, a.meas.mul (hw.comp hG), mul_nonneg hc a.pos, ?_⟩
  have h := lintegral_unified_dynRegime_apply_le ev hm hv
    (a.meas.ennreal_ofReal.indicator a.ms) hM (by
      intro k θ ω ω' he
      obtain ⟨hs,hf,hi⟩ := ho k θ ω ω' he
      simp only [Set.indicator, hs, hf, hi]) hw.ennreal_ofReal hl
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (h.trans (mul_le_mul_right a.avg _))
  apply le_of_eq
  apply lintegral_congr
  intro p
  simp only [Set.indicator, ENNReal.ofReal_mul' (hn _)]
  split <;> simp only [zero_mul]

end Bound


variable [pop : WorldPrior ℝ] [DecidableEq H] {i j : H}

/-- Retain both endpoints and their common route in the admission event. -/
def gate (i j : H) (B : ℝ) : Set U := {p | baseRtt (extractHyper p.1) i j ≤ B}

theorem gate_ms (i j : H) (B : ℝ) : MeasurableSet (gate (R := R) i j B) :=
  measurableSet_le ((measurable_baseRtt_hyper i j).comp measurable_fst) measurable_const

theorem gated {B m : ℝ} {f : HyperSpace H R → ℝ} (hf : Measurable f)
    (hm : 0 ≤ m)
    (ha : (∫⁻ θ, {q : HyperSpace H R | baseRtt (extractHyper q) i j ≤ B}.indicator
      (fun q => ENNReal.ofReal (f q)) θ ∂hyperMeasure) ≤ ENNReal.ofReal m) :
    Bound (gate i j B) (fun p => f p.1) m := by
  refine ⟨gate_ms .., hf.comp measurable_fst, hm, ?_⟩
  exact le_trans (le_of_eq (lintegral_unified_fst (hf.ennreal_ofReal.indicator
    (measurableSet_le (measurable_baseRtt_hyper i j) (measurable_const (a := B)))))) ha

omit [DecidableEq H] in
private theorem host_meas (h : H) :
    Measurable fun θ : HyperSpace H R => xiNet (extractHyper θ) h := by
  simp only [xiNet, extractHyper, extractHyperCoord, id_eq]
  fun_prop

omit [DecidableEq H] in
private theorem pair_meas (i j : H) :
    Measurable fun θ : HyperSpace H R => xiPairNet (extractHyper θ) i j :=
  (host_meas i).max (host_meas j)

variable [support : TimingSupport pop]

private theorem score_with_order (hij : i ≠ j) (α B : ℝ) (pairs : ℕ) (link : Bool)
    (a : Bound (gate (R := R) i j B) (fun p => Real.exp (α * (if link then
      xiPairNet (extractHyper p.1) i j else xiNet (extractHyper p.1) i)))
      (if link then cutFactor Real.pi α pairs * admittedNetExpUpper Real.pi α B
       else admittedNetExpUpper Real.pi α B)) :
    Bound (gate (R := R) i j B) (fun p => Real.exp (α * (if link then
      xiPairNet (extractHyper p.1) i j else xiNet (extractHyper p.1) i)))
      (gatedMoment Real.pi α B pairs link) := by
  dsimp only [gatedMoment]
  by_cases h : (AlgScalar.lt s0 B && AlgScalar.le s0 pop.rtt.slope) = true
  · rw [ite_eq_left h]
    have hr : 0 ≤ pop.rtt.slope := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    obtain ⟨hp,ho⟩ := orderedMoment_bound (R := R) hij α B hr pairs link
    have hf : Measurable fun θ : HyperSpace H R => Real.exp (α * (if link then
        xiPairNet (extractHyper θ) i j else xiNet (extractHyper θ) i)) := by
      refine Real.measurable_exp.comp (measurable_const.mul ?_)
      cases link
      · exact host_meas i
      exact pair_meas i j
    have c := gated hf hp ho
    refine ⟨a.ms, a.meas, le_min a.pos c.pos, ?_⟩
    rw [show ∀ x y : ℝ, sMin x y = min x y from fun _ _ => rfl, ENNReal.ofReal_min]
    exact le_min a.avg c.avg
  rw [ite_eq_right h]
  exact a

private theorem first_score (hij : i ≠ j) (α B : ℝ) (pairs : ℕ) :
    Bound (gate (R := R) i j B) (fun p => Real.exp (α * xiNet (extractHyper p.1) i))
      (gatedMoment Real.pi α B pairs false) := by
  refine score_with_order hij α B pairs false ?_
  rw [admittedNetExpUpper_real]
  exact gated (Real.measurable_exp.comp (measurable_const.mul (host_meas i)))
    (fpTruncXiNetExp_nonneg ..) (unified_baseRtt_trunc_xiNet_exp_le hij (Or.inl rfl) α B)

theorem host_score (hij : i ≠ j) {h : H} (hh : h = i ∨ h = j) (α B : ℝ) (pairs : ℕ) :
    Bound (gate (R := R) i j B) (fun p => Real.exp (α * xiNet (extractHyper p.1) h))
      (gatedMoment Real.pi α B pairs false) := by
  rcases hh with rfl | rfl
  · exact first_score hij α B pairs
  rw [show gate (R := R) i h B = gate h i B by
    ext p
    exact congrArg (· ≤ B) (baseRtt_symm (extractHyper p.1) i h) |>.to_iff]
  exact first_score hij.symm α B pairs

omit support [DecidableEq H] in
/-- The two possible endpoints together cost at most two marginal
moments. At zero tilt their exact combined mass is one. -/
theorem orderFactor_bounds (α : ℝ) (pairs : ℕ) :
    2 * standardNormalMass (α * pop.privateNetwork / Real.sqrt 2) ≤ orderFactor Real.pi α pairs ∧
      orderFactor Real.pi α pairs ≤ 2 := by
  let x := α * pop.privateNetwork / Real.sqrt 2
  unfold orderFactor
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  change 2 * standardNormalMass x ≤ 2 * min 1 (centralCdfUpper Real.pi x pairs) ∧
    2 * min 1 (centralCdfUpper Real.pi x pairs) ≤ 2
  exact ⟨mul_le_mul_of_nonneg_left (le_min measureReal_le_one (centralCdfUpper_bounds ..).1)
    (by norm_num), mul_le_of_le_one_right (by norm_num) (min_le_left ..)⟩

omit support [DecidableEq H] in
private theorem order_nonneg (α : ℝ) (pairs : ℕ) : 0 ≤ orderFactor Real.pi α pairs :=
  (mul_nonneg (by norm_num) (standardNormalMass_nonneg _)).trans (orderFactor_bounds α pairs).1

/-- For each host the other host must lose the comparison. Keep that
event inside the RTT cutoff until both private normals are integrated. -/
private theorem admitted_max (hij : i ≠ j) (α B : ℝ) (hr : 0 ≤ pop.rtt.slope) :
    ∫⁻ θ : HyperSpace H R, {q | baseRtt (extractHyper q) i j ≤ B}.indicator
      (fun q => ENNReal.ofReal (Real.exp (α * xiPairNet (extractHyper q) i j))) θ ∂hyperMeasure ≤
    ENNReal.ofReal (2 * standardNormalMass (α * pop.privateNetwork / Real.sqrt 2) *
      fpTruncXiNetExp α B) := by
  by_cases hb : 0 < B
  case neg =>
    refine le_trans (b := 0) ?_ zero_le
    rw [← lintegral_zero (μ := (hyperMeasure (H := H) (R := R)))]
    exact lintegral_mono fun θ => le_of_eq (Set.indicator_of_notMem
      (fun h => hb ((baseRtt_pos (extractHyper θ) hij).trans_le h)) _)
  let z := Processes.pairOf i j hij
  let b := Real.log (B / pop.rtt.median)
  let m := standardNormalMass (α * pop.privateNetwork / Real.sqrt 2)
  let F := fun (u v : H) (θ : HyperSpace H R) =>
    if (θ (.xiHostNet v) : ℝ) ≤ θ (.xiHostNet u) then
      cutWeight b (sharedRttLog z θ) α (pop.sharedNetwork * θ .xiGlobalNet)
        pop.privateNetwork (θ (.xiHostNet u)) else 0
  have hf : Measurable (F i j) := by
    unfold F cutWeight sharedRttLog
    refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) ?_ measurable_const
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have hw (u v : H) (hne : u ≠ v) :
      ∫⁻ θ, F u v θ ∂hyperMeasure ≤ ENNReal.ofReal (m * fpTruncXiNetExp α B) := by
    have h := lintegral_orderedCut_le (R := R) hne z b α pop.privateNetwork measurable_snd
    have hload : 0 ≤ (rttPrivateLoad : ℝ) := mul_nonneg hr
      (support.positive pop.privateNetwork (by simp [WorldPrior.positiveInputs])).le
    rw [ite_eq_left hload] at h
    rw [ENNReal.ofReal_mul (show 0 ≤ m from standardNormalMass_nonneg _)]
    exact h.trans (mul_le_mul_right (lintegral_cutWeight_le z u α hb hr) _)
  refine le_trans (b := ∫⁻ θ, F i j θ + F j i θ ∂hyperMeasure) (lintegral_mono fun θ => ?_) ?_
  · by_cases hg : baseRtt (extractHyper θ) i j ≤ B
    · have hm := admitted_max_log hij θ hg
      rw [Set.indicator_of_mem hg, network_max]
      unfold F cutWeight
      rcases le_total (θ (.xiHostNet j) : ℝ) (θ (.xiHostNet i)) with h|h
      · rw [max_eq_left h] at hm ⊢
        rw [ite_eq_left h,ite_eq_left hm]
        exact le_self_add
      rw [max_eq_right h] at hm ⊢
      rw [ite_eq_left h,ite_eq_left hm]
      exact le_add_self
    rw [Set.indicator_of_notMem hg]
    exact zero_le
  have hn := mul_nonneg (show 0 ≤ m from standardNormalMass_nonneg _) (fpTruncXiNetExp_nonneg α B)
  rw [lintegral_add_left hf, mul_assoc, two_mul, ENNReal.ofReal_add hn hn]
  exact add_le_add (hw i j hij) (hw j i hij.symm)

theorem pair_score (hij : i ≠ j) (α B : ℝ) (pairs : ℕ) :
    Bound (gate (R := R) i j B) (fun p => Real.exp (α * xiPairNet (extractHyper p.1) i j))
      (gatedMoment Real.pi α B pairs true) := by
  refine score_with_order hij α B pairs true ?_
  change Bound (gate (R := R) i j B) (fun p => Real.exp (α * xiPairNet (extractHyper p.1) i j))
    (cutFactor Real.pi α pairs * admittedNetExpUpper Real.pi α B)
  rw [admittedNetExpUpper_real]
  have hm := Real.measurable_exp.comp ((measurable_const (a := α)).mul (pair_meas (R := R) i j))
  unfold cutFactor
  split
  · next hr =>
    refine gated hm (mul_nonneg (order_nonneg ..) (fpTruncXiNetExp_nonneg ..)) ?_
    exact (admitted_max hij α B (of_decide_eq_true hr)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (orderFactor_bounds ..).1 (fpTruncXiNetExp_nonneg ..)))
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  exact gated hm (mul_nonneg (by norm_num) (fpTruncXiNetExp_nonneg ..))
    (unified_baseRtt_trunc_xiPairNet_exp_le hij α B)

omit [DecidableEq H] in
/-- The unconditional endpoint order bound applies for either sign of the RTT slope. -/
theorem ungated_pair (hij : i ≠ j) (α : ℝ) (pairs : ℕ) :
    Bound (Set.univ : Set U) (fun p => Real.exp (α * xiPairNet (extractHyper p.1) i j))
      (orderFactor Real.pi α pairs * Real.exp (α^2 * scoreVariance / 2)) := by
  have h := Real.measurable_exp.comp ((measurable_const (a := α)).mul (pair_meas (R := R) i j))
  refine ⟨MeasurableSet.univ, h.comp measurable_fst, mul_nonneg (order_nonneg ..)
    (Real.exp_pos _).le, ?_⟩
  simp only [Set.indicator_univ]
  refine le_trans (le_of_eq (lintegral_unified_fst h.ennreal_ofReal)) ?_
  let z := Processes.pairOf i j hij
  have he := pairScore_exp (R := R) hij z (.pairBaseRttG z) (by simp) (by simp) (by simp)
    id measurable_id (hasLaw_hyperCoord_fp _) (α * pop.sharedNetwork) (α * pop.privateNetwork) 0 0
  simp only [zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0)] at he
  refine le_trans (le_of_eq ((lintegral_congr fun θ => ?_).trans he)) (ENNReal.ofReal_le_ofReal ?_)
  · dsimp only [Function.comp_apply,Pi.mul_apply]
    rw [network_max]
    simp only [mul_add,← mul_assoc]
  rw [mul_pow,mul_pow,← mul_add,mul_right_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (orderFactor_bounds ..).1 (Real.exp_pos _).le


theorem interfaces (hij : i ≠ j) (B : ℝ) :
    Bound (gate (R := R) i j B)
      (fun p => txNicBase (extractHyper p.1) (extractDyn p.2) i +
        rxNicBase (extractHyper p.1) (extractDyn p.2) j)
      (2 * (admittedNicMoments Real.pi B).1) := by
  rw [admittedNicMoments_real]
  have hm : 0 ≤ fpNicBasePairTruncL1 B := by
    have hm : 0 < pop.nic.median := support.positive _ (by simp [WorldPrior.positiveInputs])
    exact mul_nonneg (pow_nonneg (mul_pos support.nic hm).le _)
      (mul_nonneg (Real.exp_pos _).le (fpTruncXiNetExp_nonneg ..))
  let nic (i j : H) (p : U) :=
    txNicBase (extractHyper p.1) (extractDyn p.2) i + rxNicBase (extractHyper p.1) (extractDyn p.2) j
  have hn (i j : H) : Measurable (nic i j) := (measurable_txNicBase i).add (measurable_rxNicBase j)
  have ha : Bound (gate i j B) (fun p => (nic i j p + nic j i p) / 2) (fpNicBasePairTruncL1 B) :=
    ⟨gate_ms .., ((hn i j).add (hn j i)).div_const _, hm, unified_nicBasePair_trunc_L1_le hij B⟩
  apply (ha.scale (show (0:ℝ) ≤ 2 by norm_num)).weaken (hn i j)
  intro p
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_add_of_nonneg_right (add_nonneg (txNicBase_pos ..).le (rxNicBase_pos ..).le)

/-- These innovations and paths cannot influence the capture time,
the propagation gate or the switching clocks. -/
def scaleKey : HyperCoord H R → Prop
  | .hostModGP .. | .linkModGP .. | .pairModGP .. | .chModGP
  | .linkRegimeParam .. | .linkBeaconPerG .. | .linkBeaconAmpParam .. | .hostRegimeParam .. => True
  | _ => False

def delayKey : DynCoord H R → Prop
  | .pairSplitG .. | .txJitExp .. | .rxJitExp .. | .ownJitExp .. | .routeJumpExp ..
  | .pktJitExp .. | .pktMacU .. | .pktMacExp .. => True
  | _ => False

omit support [DecidableEq H] in
theorem capture_scale {c : HyperCoord H R} (hc : scaleKey c)
    (dep : Deployment H R) (b : ℕ) (θ θ' : HyperSpace H R) (ω : DynSpace H R)
    (he : ∀ l ≠ c, θ l = θ' l) :
    capturePrePause (extractHyper θ) (extractDyn ω) dep b =
      capturePrePause (extractHyper θ') (extractDyn ω) dep b := by
  have h (l : HyperCoord H R) (hl : ¬scaleKey l) :
      extractHyper θ l = extractHyper θ' l :=
    congrArg (extractHyperCoord l) (he l (fun eq => hl (eq.symm ▸ hc)))
  have hr : devLogRateAt (extractHyper θ) (extractDyn ω) dep none =
      devLogRateAt (extractHyper θ') (extractDyn ω) dep none := by
    funext t
    simp (disch := norm_num [scaleKey]) only [devLogRateAt, rawHostLogRateAt, ownDevLogRateAt,
      hostSkewScale, hostWanderAmp, hostWanderTime, devSkewScale, devWanderAmp, devWanderTime, h]
  have hj (n : ℕ) (t : Time) : devCbJitter (extractHyper θ) (extractDyn ω) dep none n t =
      devCbJitter (extractHyper θ') (extractDyn ω) dep none n t := by
    have hs : hostRegime (extractHyper θ) (devHost dep none) =
        hostRegime (extractHyper θ') (devHost dep none) := by
      funext u
      simp (disch := norm_num [scaleKey]) only [hostRegime, hostSwRate, h]
    unfold devCbJitter
    dsimp only
    rw [hs]
    simp (disch := norm_num [scaleKey]) only [xiOs, devGP, h]
  simp only [capturePrePause, captureAt, devTimeOf, hr, hj]

omit support [DecidableEq H] in
theorem capture_mark {c : DynCoord H R} (hc : delayKey c)
    (dep : Deployment H R) (b : ℕ) (θ : HyperSpace H R) (ω ω' : DynSpace H R)
    (he : ∀ l ≠ c, ω l = ω' l) :
    capturePrePause (extractHyper θ) (extractDyn ω) dep b =
      capturePrePause (extractHyper θ) (extractDyn ω') dep b := by
  have h (l : DynCoord H R) (hl : ¬delayKey l) :
      extractDyn ω l = extractDyn ω' l :=
    congrArg (extractDynCoord l) (he l (fun eq => hl (eq.symm ▸ hc)))
  have hr : devLogRateAt (extractHyper θ) (extractDyn ω) dep none =
      devLogRateAt (extractHyper θ) (extractDyn ω') dep none := by
    funext t
    simp (disch := norm_num [delayKey]) only [devLogRateAt, rawHostLogRateAt, ownDevLogRateAt, h]
  have hj (n : ℕ) (t : Time) : devCbJitter (extractHyper θ) (extractDyn ω) dep none n t =
      devCbJitter (extractHyper θ) (extractDyn ω') dep none n t := by
    simp (disch := norm_num [delayKey]) only [devCbJitter, h]
  simp only [capturePrePause, captureAt, devTimeOf, hr, hj]

omit support in
theorem stable_gate {c : HyperCoord H R} (hc : scaleKey c)
    (θ θ' : HyperSpace H R) (ω : DynSpace H R) (he : ∀ l ≠ c, θ l = θ' l) (B : ℝ) :
    ((θ,ω) ∈ gate i j B ↔ (θ',ω) ∈ gate i j B) ∧
    xiPairNet (extractHyper θ) i j = xiPairNet (extractHyper θ') i j ∧
    (∀ h, xiNet (extractHyper θ) h = xiNet (extractHyper θ') h) := by
  have h (l : HyperCoord H R) (hl : ¬scaleKey l) :
      extractHyper θ l = extractHyper θ' l :=
    congrArg (extractHyperCoord l) (he l (fun eq => hl (eq.symm ▸ hc)))
  simp (disch := norm_num [scaleKey]) only [gate, Set.mem_ofPred_eq, baseRtt, xiPairNet, xiNet, h,
    iff_self]
  exact ⟨trivial, trivial, fun _ => trivial⟩

omit support [DecidableEq H] in
theorem real_amplitude (B : ℝ) (pairs : ℕ) (link : Bool) (d : Unisono.Spec.Exposure ℝ) :
    amplitude Real.pi B pairs link d =
    d.median * gatedMoment Real.pi d.slope B pairs link * Real.exp (d.logSd^2 / 2) := by
  unfold amplitude
  rw [sq, show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  rfl


/-- The sender observes its callback jitter before it puts the block
on the network. This time contains no wire or network jitter mark. -/
def start (dep : Deployment H R) (b : ℕ) (p : U) :=
  capturePrePause (extractHyper p.1) (extractDyn p.2) dep b

omit support [DecidableEq H] in
theorem start_meas (dep : Deployment H R) (b : ℕ) : Measurable (start dep b) :=
  (measurable_captureQueue dep b).1

omit support [DecidableEq H] in
theorem start_regime (dep : Deployment H R) (j : H) (b : ℕ)
    {c : HyperCoord H R} (hc : scaleKey c) (θ θ' : HyperSpace H R) (ω : DynSpace H R)
    (he : ∀ l ≠ c, θ l = θ' l) :
    linkRegime (extractHyper θ) dep.sender j (start dep b (θ,ω)) =
      linkRegime (extractHyper θ') dep.sender j (start dep b (θ',ω)) := by
  have h (l : HyperCoord H R) (hl : ¬scaleKey l) :
      extractHyper θ l = extractHyper θ' l :=
    congrArg (extractHyperCoord l) (he l (fun eq => hl (eq.symm ▸ hc)))
  unfold start
  rw [capture_scale hc dep b θ θ' ω he]
  simp (disch := norm_num [scaleKey]) only [linkRegime, linkSwRate, h]

omit support [DecidableEq H] in
private theorem host_regime (h : H) {c : HyperCoord H R} (hc : scaleKey c)
    (θ θ' : HyperSpace H R) (he : ∀ l ≠ c, θ l = θ' l) :
    hostRegime (extractHyper θ) h = hostRegime (extractHyper θ') h := by
  have e (l : HyperCoord H R) (hl : ¬scaleKey l) :
      extractHyper θ l = extractHyper θ' l :=
    congrArg (extractHyperCoord l) (he l (fun eq => hl (eq.symm ▸ hc)))
  funext u
  simp (disch := norm_num [scaleKey]) only [hostRegime, hostSwRate, e]

def linkScale (dep : Deployment H R) (j : H) (b : ℕ) (k : LinkDraw)
    (d : Unisono.Spec.Exposure ℝ) (p : U) :=
  let θ := extractHyper p.1
  logNorm (Real.log d.median + d.slope * xiPairNet θ dep.sender j) d.logSd
    (θ (.linkRegimeParam dep.sender j k (linkRegime θ dep.sender j (start dep b p))))

theorem link_scale (dep : Deployment H R) (hj : dep.sender ≠ j) (b : ℕ) (B : ℝ)
    (pairs : ℕ)
    (k : LinkDraw) (d : Unisono.Spec.Exposure ℝ) (hd : 0 < d.median) :
    Bound (gate dep.sender j B) (linkScale dep j b k d) (linkAmplitude Real.pi B pairs d) := by
  have h := ((pair_score (R := R) hj d.slope B pairs).scale hd.le).gauss
    (c := fun n => .linkRegimeParam dep.sender j k n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (fp_measurable_linkRegime dep.sender j (start_meas dep b)) (by
      intro n θ θ' ω he
      obtain ⟨hs,hx,_⟩ := stable_gate (i := dep.sender) (j := j) (by trivial) θ θ' ω he B
      refine ⟨hs, by rw [hx], ?_⟩
      exact start_regime dep j b (by trivial) θ θ' ω he)
    d.logSd
  rw [linkAmplitude,real_amplitude]
  unfold linkScale
  simp only [logNorm, Real.exp_add, Real.exp_log hd]
  exact h

def hostScale (h : H) (t : U → ℝ) (k : HostDraw) (p : U) :=
  let θ := extractHyper p.1
  logNorm (Real.log pop.hostJitter.median + pop.hostJitter.slope * xiNet θ h)
    pop.hostJitter.logSd (θ (.hostRegimeParam h k (hostRegime θ h (t p))))

theorem host_scale (hij : i ≠ j) {h : H} (hh : h = i ∨ h = j) (B : ℝ)
    (pairs : ℕ) (k : HostDraw) {t : U → ℝ} (ht : Measurable t)
    (off : ∀ n (θ θ' : HyperSpace H R) ω,
      (∀ c ≠ HyperCoord.hostRegimeParam h k n, θ c = θ' c) → t (θ,ω) = t (θ',ω)) :
    Bound (gate i j B) (hostScale h t k) (amplitude Real.pi B pairs false pop.hostJitter) := by
  have hd : 0 < pop.hostJitter.median := support.positive _ (by simp [WorldPrior.positiveInputs])
  have a := ((host_score (R := R) hij hh pop.hostJitter.slope B pairs).scale hd.le).gauss
    (c := fun n => .hostRegimeParam h k n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (fp_measurable_hostRegime h ht) (by
      intro n θ θ' ω he
      obtain ⟨hs,_,hx⟩ := stable_gate (i := i) (j := j) (by trivial) θ θ' ω he B
      refine ⟨hs, by rw [hx h], ?_⟩
      rw [off n θ θ' ω he, host_regime h (by trivial) θ θ' he])
    pop.hostJitter.logSd
  rw [real_amplitude]
  unfold hostScale
  simp only [logNorm, Real.exp_add, Real.exp_log hd]
  exact a

omit support [DecidableEq H] pop in
theorem modulation_time_meas {t : U → ℝ} (ht : Measurable t)
    (d : Unisono.Spec.Scale ℝ) {g : U → ℝ} (hg : Measurable g) :
    Measurable (fun p => t p / logNorm (Real.log d.median) d.logSd (g p)) :=
  ht.div ((measurable_const.add (measurable_const.mul hg)).exp)

theorem link_jitter_scale (dep : Deployment H R) (hj : dep.sender ≠ j) (b : ℕ) (B : ℝ)
    (pairs : ℕ) (k v : LinkDraw) (driver : LinkGP) (hne : k ≠ v)
    (d : Unisono.Spec.Exposure ℝ) (hd : 0 < d.median) :
    Bound (gate dep.sender j B) (fun p : U =>
      let θ := extractHyper p.1
      let z := θ (.linkRegimeParam dep.sender j v (linkRegime θ dep.sender j (start dep b p)))
      linkScale dep j b k d p * Real.exp (volatilityAt z *
        Real.tanh (linkGP θ dep.sender j driver (start dep b p))))
      (jitterMeanGain * linkAmplitude Real.pi B pairs d) := by
  have a := link_scale dep hj b B pairs k d hd
  have ht := start_meas dep b
  have hr := fp_measurable_linkRegime dep.sender j ht
  have hz := measurable_int_lookup (f := fun (p : U) n =>
    p.1 (.linkRegimeParam dep.sender j v n)) (fun _ =>
      (measurable_pi_apply _).comp measurable_fst) hr
  have hu := modulation_time_meas ht pop.linkModulationTime
    (g := fun p => p.1 (.linkModTimeG dep.sender j driver))
    ((measurable_pi_apply _).comp measurable_fst)
  refine a.jitter (c := .linkModGP dep.sender j driver) id measurable_id
    ⟨fun _ => 0⟩ Measure.map_id hu hz ?_ ?_
  · intro θ θ' ω he
    obtain ⟨hs,hx,_⟩ := stable_gate (i := dep.sender) (j := j) (by trivial) θ θ' ω he B
    have et : start dep b (θ,ω) = start dep b (θ',ω) :=
      capture_scale (by trivial) dep b θ θ' ω he
    refine ⟨hs, ?_⟩
    dsimp only [linkScale]
    rw [start_regime dep j b (by trivial) θ θ' ω he, et, hx]
    simp (disch := simp) only [extractHyper, he, and_self]
  refine a.volatility
    (c := fun n => .linkRegimeParam dep.sender j v n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    hr ?_
  intro n θ θ' ω he
  obtain ⟨hs,hx,_⟩ := stable_gate (i := dep.sender) (j := j) (by trivial) θ θ' ω he B
  have hi := start_regime dep j b (by trivial) θ θ' ω he
  refine ⟨hs, ?_, hi⟩
  dsimp only [linkScale]
  rw [hx, hi]
  simp only [extractHyper, he (.linkRegimeParam dep.sender j k _) (by simp [hne])]

theorem host_jitter_scale (hij : i ≠ j) {h : H} (hh : h = i ∨ h = j) (B : ℝ)
    (pairs : ℕ) (k v : HostDraw) (driver : HostGP) (hne : k ≠ v) {t : U → ℝ} (ht : Measurable t)
    (off : ∀ w n (θ θ' : HyperSpace H R) ω,
      (∀ c ≠ HyperCoord.hostRegimeParam h w n, θ c = θ' c) → t (θ,ω) = t (θ',ω))
    (path : ∀ (θ θ' : HyperSpace H R) ω,
      (∀ c ≠ HyperCoord.hostModGP h driver, θ c = θ' c) → t (θ,ω) = t (θ',ω)) :
    Bound (gate i j B) (fun p : U =>
      let θ := extractHyper p.1
      let z := θ (.hostRegimeParam h v (hostRegime θ h (t p)))
      hostScale h t k p * Real.exp (volatilityAt z * Real.tanh (hostGP θ h driver (t p))))
      (jitterMeanGain * amplitude Real.pi B pairs false pop.hostJitter) := by
  have a := host_scale hij hh B pairs k ht (off k)
  have hr := fp_measurable_hostRegime h ht
  have hz := measurable_int_lookup (f := fun (p : U) n => p.1 (.hostRegimeParam h v n))
    (fun _ => (measurable_pi_apply _).comp measurable_fst) hr
  have hu := modulation_time_meas ht pop.hostModulationTime
    (g := fun p => p.1 (.hostModTimeG h driver))
    ((measurable_pi_apply _).comp measurable_fst)
  refine a.jitter (c := .hostModGP h driver) id measurable_id
    ⟨fun _ => 0⟩ Measure.map_id hu hz ?_ ?_
  · intro θ θ' ω he
    obtain ⟨hs,_,hx⟩ := stable_gate (i := i) (j := j) (by trivial) θ θ' ω he B
    refine ⟨hs, ?_⟩
    dsimp only [hostScale]
    rw [path θ θ' ω he, hx h, host_regime h (by trivial) θ θ' he]
    simp (disch := simp) only [extractHyper, he, and_self]
  refine a.volatility
    (c := fun n => .hostRegimeParam h v n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    hr ?_
  intro n θ θ' ω he
  obtain ⟨hs,_,hx⟩ := stable_gate (i := i) (j := j) (by trivial) θ θ' ω he B
  have hi : hostRegime (extractHyper θ) h (t (θ,ω)) =
      hostRegime (extractHyper θ') h (t (θ',ω)) := by
    rw [off v n θ θ' ω he, host_regime h (by trivial) θ θ' he]
  refine ⟨hs, ?_, hi⟩
  dsimp only [hostScale]
  rw [hx h, hi]
  simp only [extractHyper, he (.hostRegimeParam h k _) (by simp [hne])]

/-- Tilt the independent route coordinate inside the RTT event, then bound the
two endpoint scores at the shifted cutoff. Keep the earlier estimate as a cap. -/
private theorem route_score (hij : i ≠ j) (α t B : ℝ) (pairs : ℕ) :
    Bound (gate (R := R) i j B)
      (fun p => Real.exp (α * xiPairNet (extractHyper p.1) i j) *
        Real.exp (t * p.1 (.xiPairRoute (Processes.pairOf i j hij))))
      (min (orderFactor Real.pi α pairs * Real.exp (α^2 * scoreVariance / 2))
        (gatedMoment Real.pi α (directionGate B t) pairs true) * Real.exp (t^2/2)) := by
  let z := Processes.pairOf i j hij
  let S := fun q : HyperSpace H R => Real.exp (α * xiPairNet (extractHyper q) i j)
  let D := fun q : HyperSpace H R => S q * Real.exp (t * q (.xiPairRoute z))
  have hs : QueueModulation.Reads {HyperCoord.xiPairRoute z}ᶜ S :=
    (pairNet_without_route hij).comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hd : Measurable D := hs.meas.mul (by fun_prop)
  have shift := unified_route_moment_shift hij (D := D) t B hs (fun _ => mul_comm ..) 1
  simp only [Nat.cast_one, one_mul, pow_one] at shift
  have g := pair_score (R := R) hij α (directionGate B t) pairs
  have cut : Bound (gate i j B) (fun p => D p.1)
      (gatedMoment Real.pi α (directionGate B t) pairs true * Real.exp (t^2/2)) := by
    refine gated hd (mul_nonneg g.pos (Real.exp_pos _).le) ?_
    rw [shift, mul_comm (gatedMoment ..), ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hm := hs.meas.ennreal_ofReal.indicator
      (measurableSet_le (measurable_baseRtt_hyper i j) (measurable_const (a := directionGate B t)))
    exact mul_le_mul_of_nonneg_left ((lintegral_unified_fst hm).symm.le.trans g.avg) zero_le
  have all := (ungated_pair (R := R) hij α pairs).gauss
    (c := fun _ => .xiPairRoute z)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ θ' ω he
      exact ⟨iff_of_true trivial trivial, hs.agree θ θ' (fun c hc => he c hc), rfl⟩) t
  have old := all.restrict (gate_ms i j B)
  rw [min_mul_of_nonneg _ _ (Real.exp_pos _).le]
  refine ⟨cut.ms, cut.meas, le_min old.pos cut.pos, ?_⟩
  rw [ENNReal.ofReal_min]
  exact le_min old.avg cut.avg

/-- Weight the cutoff event by the round trip itself. Integrate out the
base RTT innovation first and then the common route coordinate. Both
tilts move the cutoff before integrating the two endpoint scores. -/
theorem gatedRttMean_bound (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    Bound (gate (R := R) i j B) (fun p => baseRtt (extractHyper p.1) i j)
      (gatedRttMean Real.pi B pairs) := by
  let z := Processes.pairOf i j hij
  let a := pop.rtt.slope
  let t := a * pop.routeRtt
  let u := pop.rtt.logSd
  let g := B * Real.exp (-(u*u))
  let T := fun θ : HyperSpace H R => baseRtt (extractHyper θ) i j
  let Q := fun θ : HyperSpace H R => pop.rtt.median *
    (Real.exp (a * xiPairNet (extractHyper θ) i j) * Real.exp (t * θ (.xiPairRoute z)))
  have hp : 0 < pop.rtt.median := support.positive _ (by simp [WorldPrior.positiveInputs])
  have hQ : QueueModulation.Reads {HyperCoord.pairBaseRttG z}ᶜ Q := by
    refine ⟨by have hm := pair_meas (R := R) i j; unfold Q; fun_prop, fun θ θ' he => ?_⟩
    simp only [Q,xiPairNet,xiNet,extractHyper,extractHyperCoord,id_eq]
    rw [he .xiGlobalNet (by simp), he (.xiHostNet i) (by simp),
      he (.xiHostNet j) (by simp), he (.xiPairRoute z) (by simp)]
  have hT (θ : HyperSpace H R) : T θ = Q θ * Real.exp (u * θ (.pairBaseRttG z)) := by
    simp only [T,baseRtt,dite_eq_right hij,logNorm,Q,z,u,t,a,mul_add,Real.exp_add,
      Real.exp_log hp,← mul_assoc]
    rfl
  have hQQ : QueueModulation.Reads {HyperCoord.pairBaseRttG z}ᶜ (fun θ => (Q θ,Q θ)) :=
    ⟨hQ.meas.prodMk hQ.meas, fun θ θ' he => by rw [hQ.agree θ θ' he]⟩
  have shift := route_moment_shift u u B (hasLaw_hyperCoord_fp (.pairBaseRttG z))
    hQQ.meas ((QueueModulation.Reads.coord _).indep hQQ disjoint_compl_right)
    hT (D := T) (fun θ => (hT θ).trans (mul_comm ..)) 1
  simp only [Nat.cast_one,one_mul,pow_one] at shift
  have h := (route_score (R := R) hij a t g pairs).scale hp.le
  let m := gatedMoment Real.pi a (directionGate g t) pairs true
  have hm : 0 ≤ m := (pair_score (R := R) hij a (directionGate g t) pairs).pos
  have he : gatedRttMean Real.pi B pairs =
      Real.exp (u^2/2) * (pop.rtt.median * (m * Real.exp (t^2/2))) := by
    change pop.rtt.median * Real.exp ((u*u + t*t) / (1+1)) * m = _
    rw [one_add_one_eq_two,add_div,Real.exp_add,← sq,← sq]
    ring
  rw [he]
  refine gated (measurable_baseRtt_hyper i j) (by positivity) ?_
  rw [shift, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  have hq := hQ.meas.ennreal_ofReal.indicator
    (measurableSet_le (measurable_baseRtt_hyper i j) (measurable_const (a := g)))
  refine (lintegral_unified_fst hq).symm.le.trans (h.avg.trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.exp_pos _).le) hp.le)

/-- At the random send time, the selected regime mark is still independent of
the directional score and the original admission event. -/
theorem direction_scale (dep : Deployment H R) (hj : dep.sender ≠ j) (b : ℕ) (B : ℝ)
    (pairs : ℕ) :
    Bound (gate dep.sender j B)
      (fun p : U =>
        let θ := extractHyper p.1
        let d := pop.directionWander
        logNorm (Real.log d.median + d.slope * (xiPairNet θ dep.sender j +
          pop.routeDirection * xiPair θ dep.sender j)) d.logSd
          (θ (.linkRegimeParam dep.sender j LinkDraw.directionWander
            (linkRegime θ dep.sender j (start dep b p))))) (direction Real.pi B pairs) := by
  let d := pop.directionWander
  have hd : 0 < d.median := support.positive _ (by simp [d, WorldPrior.positiveInputs])
  have a := route_score (R := R) hj d.slope (d.slope * pop.routeDirection) B pairs
  have a' := (a.scale hd.le).gauss
    (c := fun n => .linkRegimeParam dep.sender j LinkDraw.directionWander n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (fp_measurable_linkRegime dep.sender j (start_meas dep b)) (by
      intro n θ θ' ω he
      obtain ⟨hs,hx,_⟩ := stable_gate (i := dep.sender) (j := j) (by trivial) θ θ' ω he B
      refine ⟨hs, by simp only [hx, he (.xiPairRoute (Processes.pairOf dep.sender j hj)) (by nofun)], ?_⟩
      exact start_regime dep j b (by trivial) θ θ' ω he)
    d.logSd
  have hlog : 0 < pop.directionWander.median := hd
  unfold direction
  simp only [logNorm, xiPair, dite_eq_right hj, mul_add, ← mul_assoc, Real.exp_add,
    Real.exp_log hlog, show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  simp only [scoreVariance, sq, ← mul_assoc d.median (Real.exp _) _] at a'
  exact a'


theorem beacon_mean (dep : Deployment H R) (hj : dep.sender ≠ j) (b : ℕ) (B : ℝ)
    (pairs : ℕ) :
    Bound (gate dep.sender j B) (fun p => beaconWait (extractHyper p.1) (extractDyn p.2)
      dep.sender j (start dep b p)) (beacon Real.pi B pairs) := by
  let d := pop.beaconPeriod
  let l := pop.beaconLoad
  have hd : 0 < d.median := support.positive _ (by simp [d, WorldPrior.positiveInputs])
  have ha := ((pair_score (R := R) hj l.slope B pairs).scale
    (mul_pos (mul_pos support.beacon (Real.exp_pos l.intercept)) hd).le).gauss
    (c := fun _ => .linkBeaconPerG dep.sender j)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ θ' ω he
      obtain ⟨hs,hx,_⟩ := stable_gate (i := dep.sender) (j := j) (by trivial) θ θ' ω he B
      exact ⟨hs, by rw [hx], rfl⟩) d.logSd
  have ha' := ha.gauss (c := fun n => .linkBeaconAmpParam dep.sender j n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (fp_measurable_linkRegime dep.sender j (start_meas dep b)) (by
      intro n θ θ' ω he
      obtain ⟨hs,hx,_⟩ := stable_gate (i := dep.sender) (j := j) (by trivial) θ θ' ω he B
      refine ⟨hs, by simp only [hx, he (.linkBeaconPerG dep.sender j) (by nofun)], ?_⟩
      exact start_regime dep j b (by trivial) θ θ' ω he)
    l.sd
  unfold beacon
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  simp only [sq] at ha'
  apply ha'.weaken (measurable_beaconWait _ _ measurable_id (start_meas dep b))
  intro p
  unfold beaconWait beaconAmp beaconPeriod
  dsimp only
  refine (mul_le_of_le_one_right (mul_nonneg (mul_pos support.beacon (sigmoid_pos _)).le
    (logNorm_pos _ _ _).le) (sub_le_self _ (Int.fract_nonneg _))).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sigmoid_le_exp _)
    support.beacon.le) (logNorm_pos _ _ _).le).trans (le_of_eq ?_)
  have hd' : 0 < pop.beaconPeriod.median := hd
  simp only [logNorm, Real.exp_add, Real.exp_log hd', d, l, extractHyper, extractHyperCoord, id_eq]
  ring

omit support [DecidableEq H] pop in
theorem Bound.exponential {S : Set U} {f : U → ℝ} {m : ℝ}
    (a : Bound S f m) {c : ℤ → DynCoord H R}
    (ev : ∀ k, (c k).Val → ℝ) (hm : ∀ k, Measurable (ev k))
    (hv : ∀ k, Nonempty (c k).Val)
    {M : U → ℤ} (hM : Measurable M)
    (ho : ∀ k θ (ω ω' : DynSpace H R), (∀ l ≠ c k, ω l = ω' l) →
      ((θ,ω) ∈ S ↔ (θ,ω') ∈ S) ∧ f (θ,ω) = f (θ,ω') ∧ M (θ,ω) = M (θ,ω'))
    (hl : ∀ k, ∫⁻ x, ENNReal.ofReal (max 0 (ev k x)) ∂dynCoordLaw (c k) ≤ ENNReal.ofReal 1) :
    Bound S (fun p => f p * max 0 (ev (M p) (p.2 (c (M p))))) m := by
  simpa only [one_mul, id_eq] using a.mark ev hm hv hM ho
    (measurable_const.max measurable_id) (fun _ => le_max_left _ _) zero_le_one hl

omit support [DecidableEq H] pop in
theorem exponential_mean :
    ∫⁻ x, ENNReal.ofReal (max 0 x) ∂unitExp ≤ ENNReal.ofReal 1 := by
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one] using (unitExp_lintegral_pow 1).le

end Unisono.Solutions.Tight.Bellman.Transit
