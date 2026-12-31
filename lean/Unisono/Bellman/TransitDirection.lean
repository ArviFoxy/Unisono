-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.TransitMarks
import Unisono.Solutions.Adaptive.UnifiedMeasurable
public import Unisono.Bellman.Forward

/-!
# Forward transit at a receiver deadline

Integrate the actual directional normal draw of the host pair. Fixing
this draw changes the arrival that selects the receive jitter mark.
Keep that dependence when bounding the other wire delays.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Transit
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes (pairOf refOrientation)
open Unisono.Spec.UnifiedWorld.PathSample Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
local notation "γ" => gaussianReal 0 1

/-- A positive RTT cutoff with time left after the worst allowed
forward propagation, for each step and for the fallback. -/
def Gates.Valid [WorldPrior ℝ] (g : Gates ℝ) (τ : ℝ) : Prop :=
  g.fallback ∈ Set.Ioo 0 τ ∧ ∀ e ∈ g.steps, 0 < e.2 ∧ forwardShare e.1 * e.2 < τ

private theorem forwardShare_nonneg [pop : WorldPrior ℝ] (x : ℝ) : 0 ≤ forwardShare x := by
  change (0:ℝ) ≤ 1 / (1 + Real.exp (-(pop.splitCap * max 0 x)))
  exact div_nonneg zero_le_one (add_nonneg zero_le_one (Real.exp_pos _).le)

/-- A common positive cutoff can only increase the time left for
variable delay, including on the most asymmetric routes. -/
theorem Gates.Valid.clip [WorldPrior ℝ] {g : Gates ℝ} {τ t : ℝ} (hg : g.Valid τ) (ht : 0 < t) :
    (g.clip t).Valid τ := by
  refine ⟨⟨lt_min hg.1.1 ht,(min_le_left ..).trans_lt hg.1.2⟩,?_⟩
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨hb,hs⟩ := hg.2 v hv
  exact ⟨lt_min hb ht, (mul_le_mul_of_nonneg_left (min_le_left ..)
    (forwardShare_nonneg v.1)).trans_lt hs⟩

/-- Beyond the common cutoff the wire charge pays for an entire
block, so there is no second propagation band in the probe charge. -/
theorem Gates.longest_clip (g : Gates ℝ) (t : ℝ) :
    (g.clip t).longest = min g.longest t := by
  obtain ⟨b,steps⟩ := g
  induction steps with
  | nil => rfl
  | cons e es ih =>
    change max (min e.2 t) ((Gates.clip ⟨b,es⟩ t).longest) =
      min (max e.2 (Gates.longest ⟨b,es⟩)) t
    rw [ih]
    rcases le_total e.2 (Gates.longest ⟨b,es⟩) with h|h
    · rw [max_eq_right h, max_eq_right (min_le_min_right t h)]
    rw [max_eq_left h, max_eq_left (min_le_min_right t h)]

private theorem tail_bound (z : ℝ) (pairs : ℕ) :
    γ (Set.Ioi z) ≤ ENNReal.ofReal (min 1 (centralCdfUpper Real.pi (-z) pairs)) := by
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have he := gaussianReal_Iic_eq_Ioi_neg (-z)
  rw [neg_neg] at he
  rw [← he, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (centralCdfUpper_bounds _ _).1

/-- The part above a cheaper price is still covered by the previous
excess, plus the price difference on the excluded tail only. -/
private theorem tail_step {f : ℝ → ℝ≥0∞} {p d z : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hf : ∀ x ≤ z, f x ≤ ENNReal.ofReal d) (x : ℝ) :
    f x - ENNReal.ofReal (min p d) ≤
      (Set.Ioi z).indicator (fun _ => ENNReal.ofReal (p - min p d)) x +
      (f x - ENNReal.ofReal p) := by
  by_cases h : z < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), tsub_le_iff_right]
    have he : ENNReal.ofReal (p - min p d) + ENNReal.ofReal (min p d) = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (min_le_left ..)) (le_min hp hd), sub_add_cancel]
    rw [add_comm (ENNReal.ofReal (p - min p d)), add_assoc, he]
    exact le_tsub_add
  rcases le_total p d with hpd|hdp
  · rw [min_eq_left hpd]
    exact le_add_self
  rw [min_eq_right hdp, tsub_eq_zero_of_le (hf x (le_of_not_gt h))]
  exact zero_le

section Refinement
variable [pop : WorldPrior ℝ] {f : ℝ → ℝ≥0∞} {τ B : ℝ} {pairs : ℕ}

private theorem refine_bound (hB : 0 ≤ late Real.pi τ B pairs)
    (hf : ∀ x, f x ≤ ENNReal.ofReal (late Real.pi τ B pairs)) (xs : List (ℝ × ℝ))
    (hs : ∀ e ∈ xs,
      let d := leg Real.pi τ (forwardShare e.1) e.2 pairs
      0 ≤ d ∧ ∀ x ≤ e.1, f x ≤ ENNReal.ofReal d) :
    let r := refineLeg Real.pi τ B pairs xs
    0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 + r.2 ≤ late Real.pi τ B pairs ∧
      (∫⁻ x, f x - ENNReal.ofReal r.1 ∂γ) ≤ ENNReal.ofReal r.2 := by
  induction xs with
  | nil =>
    change 0 ≤ _ ∧ 0 ≤ (0:ℝ) ∧ late Real.pi τ B pairs + 0 ≤ _ ∧
      (∫⁻ x, f x - ENNReal.ofReal (late Real.pi τ B pairs) ∂γ) ≤ ENNReal.ofReal 0
    refine ⟨hB, le_rfl, (add_zero _).le, ?_⟩
    simp only [tsub_eq_zero_of_le (hf _), lintegral_zero, ENNReal.ofReal_zero, le_refl]
  | cons e xs ih =>
    obtain ⟨z,b⟩ := e
    obtain ⟨hp,ha,hpa,hi⟩ := ih fun e he => hs e (List.mem_cons_of_mem _ he)
    obtain ⟨hd,hf'⟩ := hs (z,b) (List.mem_cons_self ..)
    let r := refineLeg Real.pi τ B pairs xs
    let q := min r.1 (leg Real.pi τ (forwardShare z) b pairs)
    let t := min 1 (centralCdfUpper Real.pi (-z) pairs)
    have ht : 0 ≤ t :=
      le_min zero_le_one ((standardNormalMass_nonneg _).trans (centralCdfUpper_bounds _ _).1)
    have hq : 0 ≤ r.1 - q := sub_nonneg.mpr (min_le_left ..)
    have hw := mul_nonneg hq ht
    change 0 ≤ q ∧ 0 ≤ r.2 + (r.1 - q) * t ∧ q + (r.2 + (r.1 - q) * t) ≤ _ ∧
      (∫⁻ x, f x - ENNReal.ofReal q ∂γ) ≤ ENNReal.ofReal (r.2 + (r.1 - q) * t)
    refine ⟨le_min hp hd, add_nonneg ha hw, ?_, ?_⟩
    · have h := mul_le_of_le_one_right hq (show t ≤ 1 from min_le_left ..)
      exact le_trans (add_le_add le_rfl (add_le_add le_rfl h)) (by
        rw [add_left_comm, add_sub_cancel, add_comm]
        exact hpa)
    refine le_trans (lintegral_mono (μ := γ) (tail_step hp hd hf')) ?_
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioi),
      lintegral_indicator measurableSet_Ioi, setLIntegral_const, ENNReal.ofReal_add ha hw,
      ENNReal.ofReal_mul hq, add_comm]
    exact add_le_add hi (mul_le_mul_right (tail_bound z pairs) _)

private theorem directed_bound {g : Gates ℝ} (hB : 0 ≤ late Real.pi τ g.fallback pairs)
    (hf : ∀ x, f x ≤ ENNReal.ofReal (late Real.pi τ g.fallback pairs))
    (hs : ∀ e ∈ g.steps,
      let d := leg Real.pi τ (forwardShare e.1) e.2 pairs
      0 ≤ d ∧ ∀ x ≤ e.1, f x ≤ ENNReal.ofReal d) :
    (∫⁻ x, f x ∂γ) ≤ ENNReal.ofReal (directedLate Real.pi τ g pairs) ∧
      directedLate Real.pi τ g pairs ≤ late Real.pi τ g.fallback pairs := by
  obtain ⟨hp,ha,hpa,hi⟩ := refine_bound hB hf g.steps hs
  let r := refineLeg Real.pi τ g.fallback pairs g.steps
  refine ⟨?_, hpa⟩
  change _ ≤ ENNReal.ofReal (r.1 + r.2)
  rw [ENNReal.ofReal_add hp ha]
  refine le_trans (lintegral_mono (g := fun x => ENNReal.ofReal r.1 +
    (f x - ENNReal.ofReal r.1)) fun _ => le_add_tsub) ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add le_rfl hi

end Refinement

theorem Gates.le_longest (g : Gates ℝ) :
    g.fallback ≤ g.longest ∧ ∀ e ∈ g.steps, e.2 ≤ g.longest := by
  rcases g with ⟨b,xs⟩
  induction xs with
  | nil => exact ⟨le_rfl, by simp⟩
  | cons e xs ih =>
    refine ⟨ih.1.trans (le_max_right ..),fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hx
    · exact le_max_left ..
    exact (ih.2 d hx).trans (le_max_right ..)

theorem wireFraction_full {cut τ rtt f y : ℝ} (ht : τ ≤ f + y) :
    wireFraction cut τ rtt f y = 1 := by
  unfold wireFraction
  split
  · rfl
  split
  · next h =>
    have hd : f < τ := of_decide_eq_true h
    change max (0:ℝ) (min 1 (y / (τ - f))) = 1
    rw [min_eq_left ((one_le_div (sub_pos.mpr hd)).mpr (by linarith only [ht])),
      max_eq_right zero_le_one]
  rfl

/-- Inside the gate, a larger forward share can only reduce the
budget left for the same charged fraction. -/
private theorem wireFraction_fits {cut τ rtt f y z : ℝ} (hc : rtt ≤ cut)
    (hf : f ≤ z) (hz : z < τ) (hx : ENNReal.ofReal (wireFraction cut τ rtt f y) ≠ 0) :
    (τ - z) * (ENNReal.ofReal (wireFraction cut τ rtt f y)).toReal ≤ y := by
  have hu := (wireFraction_mem cut τ rtt f y).1
  rw [ENNReal.toReal_ofReal hu]
  have hd := sub_pos.mpr (hf.trans_lt hz)
  have he : wireFraction cut τ rtt f y ≤ y / (τ-f) := by
    have h₀ := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
    have h₁ : AlgScalar.lt cut rtt ≠ true := fun h => hc.not_gt (of_decide_eq_true h)
    have h₂ : AlgScalar.lt f τ = true := decide_eq_true (hf.trans_lt hz)
    rw [wireFraction,ite_eq_right h₁,ite_eq_left h₂] at h₀ ⊢
    exact le_trans (max_eq_right ((lt_max_iff.mp h₀).resolve_left (lt_irrefl _)).le).le
      (min_le_right ..)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hf τ) hu).trans ((le_div_iff₀ hd).mp he)

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [DecidableEq H] [support : TimingSupport pop]
  (dep : Deployment H R) {j : H} (hj : dep.sender ≠ j) (b : ℕ)
local notation "U" => UnifiedSpace H R
local notation "law" => (unifiedMeasure : Measure U)
local notation "i" => dep.sender
local notation "Θ" p => extractHyper (Prod.fst p)
local notation "Ω" p => extractDyn (Prod.snd p)
local notation "v" => DynCoord.pairSplitG (R := R) (pairOf dep.sender j hj)

/-- The free wire takes strictly longer than the receiver's budget.
Arrival exactly at the deadline succeeds. -/
def overrun (j : H) (τ : ℝ) (p : U) : ℝ≥0∞ :=
  if τ < baseSplit (Θ p) (Ω p) i j * baseRtt (Θ p) i j + extra dep b j p then 1 else 0

/-- Pathwise share of the transit estimate. This also covers the
entire free-wire overrun indicator, with the same expected allowance. -/
def useAt (j : H) (cut τ : ℝ) (p : U) :=
  ENNReal.ofReal (wireFraction cut τ (baseRtt (Θ p) i j)
    (forwardDelay dep p j) (extra dep b j p))

omit support in
theorem overrun_le (j : H) (cut τ : ℝ) (p : U) :
    overrun dep b j τ p ≤ useAt dep b j cut τ p := by
  unfold overrun useAt
  split
  · next h =>
    rw [forwardDelay,wireFraction_full h.le,ENNReal.ofReal_one]
  exact zero_le

include hj

theorem measurable_useAt (cut τ : ℝ) (pairs : ℕ) : Measurable (useAt dep b j cut τ) :=
  (wireFraction_meas cut τ ((measurable_baseRtt_hyper i j).comp measurable_fst)
    (forwardDelay_measurable dep j) (extra_mean dep hj b 0 pairs).meas).ennreal_ofReal

/-- The pair coordinate is shared by the path and its reverse.
Orient it so that positive draws increase the forward delay. -/
private def orient (x : ℝ) : ℝ :=
  if (refOrientation H (pairOf i j hj)).1 = (i,j) then x else -x

omit support in
private theorem split_eq (p : U) (x : ℝ) :
    let q := redrawCoordinate v p (orient dep hj x)
    baseSplit (Θ q) (Ω q) i j = sigmoid (splitSpread (Θ p) i j * x) := by
  simp only [baseSplit, hj, ↓reduceDIte, redrawCoordinate, extractDyn, extractDynCoord,
    Function.update_self, id_eq, orient]
  split <;> simp only [mul_neg, neg_neg]

private theorem split_le (p : U) {x z : ℝ} (hx : x ≤ z) :
    let q := redrawCoordinate v p (orient dep hj x)
    baseSplit (Θ q) (Ω q) i j ≤ forwardShare z := by
  dsimp only
  rw [split_eq]
  change Real.sigmoid _ ≤ 1 / (1 + Real.exp (-(pop.splitCap * max 0 z)))
  rw [one_div]
  exact Real.sigmoid_strictMono.monotone
    ((mul_le_mul_of_nonneg_left (hx.trans (le_max_right ..)) (splitSpread_pos (Θ p) hj).le).trans
      (mul_le_mul_of_nonneg_right (splitSpread_lt_cap (Θ p) i j).le (le_max_left ..)))

omit support in
private theorem extra_redraw (p : U) (x : ℝ) :
    extra dep b j (redrawCoordinate v p x) =
      extraAt dep b j (fun ω => Function.update ω v x) p := by
  obtain ⟨θ,ω⟩ := p
  let ω' := Function.update ω v x
  have he (l : DynCoord H R) (hl : l ≠ v) : ω' l = ω l := Function.update_of_ne hl _ _
  have e (l : DynCoord H R) (hl : l ≠ v) :
      extractDyn ω' l = extractDyn ω l := congrArg (extractDynCoord l) (he l hl)
  have ht := capture_mark (c := v) (by trivial) dep b θ ω' ω he
  change extra dep b j (θ,ω') = _
  simp only [extra, extraAt, start, id_eq, ht]
  simp (disch := simp) only [txNicBase, rxNicBase,
    beaconWait, dynBaseDelay, txJitter, rxJitter, ownJitter, pktJitter, macRetryDelay, e]
  rw [e (.routeJumpCount i j) (by nofun), e (.txJitCount i) (by nofun),
    e (.rxJitCount j) (by nofun), e (.ownJitCount i j) (by nofun)]

omit support pop [DecidableEq H] hj in
private theorem update_meas (c : DynCoord H R) :
    Measurable fun t : DynSpace H R × c.Val => Function.update t.1 c t.2 := by
  refine measurable_pi_iff.mpr fun l => ?_
  by_cases h : l = c
  · subst l
    simp only [Function.update_self]
    exact measurable_snd
  simp only [Function.update_of_ne h]
  exact (measurable_pi_apply _).comp measurable_fst

private def atSplit (cut τ : ℝ) (x : ℝ) :=
  ∫⁻ p, useAt dep b j cut τ (redrawCoordinate v p (orient dep hj x)) ∂law

private theorem atSplit_le {cut τ s B : ℝ} (hc : B ≤ cut) (hb : 0 < B) (hs : 0 ≤ s) (ht : s * B < τ)
    (pairs : ℕ) (x : ℝ) (hle : ∀ p : U,
      let q := redrawCoordinate v p (orient dep hj x)
      baseSplit (Θ q) (Ω q) i j ≤ s) :
    atSplit dep hj b cut τ x ≤ ENNReal.ofReal (leg Real.pi τ s B pairs) ∧
    leg Real.pi τ s B pairs ∈ Set.Icc (0 : ℝ) (min 1 (singleLeg Real.pi τ s B pairs)) := by
  let g (ω : DynSpace H R) := Function.update ω v (orient dep hj x)
  have hg : Measurable g := (update_meas v).comp (measurable_id.prodMk measurable_const)
  have hm := extraAt_mean dep hj b B pairs g hg (by
    intro n ω ω' h l hl
    by_cases he : l = v
    · subst l
      simp only [g, Function.update_self]
    simp only [g, Function.update_of_ne he, h l hl])
  unfold atSplit
  refine leg_mean dep hj B hb hs ht pairs hm (fun p => ?_) ?_
  · exact ENNReal.ofReal_le_one.mpr (wireFraction_mem ..).2
  intro p hp hv
  have hr := mul_le_mul_of_nonneg_right (hle p) (baseRtt_nonneg (Θ p) i j)
  refine (wireFraction_fits (hp.trans hc) hr ((mul_le_mul_of_nonneg_left hp hs).trans_lt ht)
    hv).trans_eq (extra_redraw dep hj b p _)

/-- Fubini on the full joint law. Negating the pair draw for the
opposite orientation preserves its standard normal distribution. -/
private theorem integral_atSplit (cut τ : ℝ) (pairs : ℕ) :
    (∫⁻ p, useAt dep b j cut τ p ∂law) = ∫⁻ x, atSplit dep hj b cut τ x ∂γ := by
  have hf := measurable_useAt dep hj b cut τ pairs
  have ho : Measurable (orient dep hj) := by
    unfold orient
    split <;> first | exact measurable_id | exact measurable_neg
  let F (p : U) (x : ℝ) := useAt dep b j cut τ (redrawCoordinate v p (orient dep hj x))
  have hF : Measurable (Function.uncurry F) := hf.comp
    ((measurable_fst.comp measurable_fst).prodMk ((update_meas v).comp
      ((measurable_snd.comp measurable_fst).prodMk (ho.comp measurable_snd))))
  rw [← lintegral_avg v hf]
  change _ = ∫⁻ x, ∫⁻ p, F p x ∂law ∂γ
  rw [← lintegral_lintegral_swap (f := F) hF.aemeasurable]
  refine lintegral_congr fun p => ?_
  let f (x : ℝ) := useAt dep b j cut τ (redrawCoordinate v p x)
  change (∫⁻ x, f x ∂γ) = ∫⁻ x, f (orient dep hj x) ∂γ
  by_cases h : (refOrientation H (pairOf i j hj)).1 = (i,j)
  · simp only [orient, ite_eq_left h]
  simp only [orient, ite_eq_right h]
  have hm : Measurable f := hf.comp (measurable_const.prodMk (measurable_update p.2))
  have he := lintegral_map (μ := γ) hm measurable_neg
  rw [gaussianReal_map_neg, neg_zero] at he
  exact he

/-- A full-prior bound for each ordinal on a remote path. The same
result compares it with both the layered and original RTT charges,
for any list of valid cutoffs, even with repeated thresholds. -/
theorem use_mean {τ : ℝ} {g : Gates ℝ} (hg : g.Valid τ) (pairs : ℕ) :
    (∫⁻ p, useAt dep b j g.longest τ p ∂law) ≤ ENNReal.ofReal (directedLate Real.pi τ g pairs) ∧
      directedLate Real.pi τ g pairs ≤ late Real.pi τ g.fallback pairs ∧
      late Real.pi τ g.fallback pairs ≤ min 1 (singleLeg Real.pi τ 1 g.fallback pairs) := by
  rw [integral_atSplit dep hj b g.longest τ pairs]
  have ht : 1 * g.fallback < τ := by rw [one_mul]; exact hg.1.2
  have full (x : ℝ) := atSplit_le dep hj b g.le_longest.1 hg.1.1 zero_le_one ht pairs x
    (fun _ => (baseSplit_lt_one ..).le)
  rw [← and_assoc]
  refine ⟨directed_bound (full 0).2.1 (fun x => (full x).1) ?_,(full 0).2.2⟩
  intro e he
  obtain ⟨hb,hs⟩ := hg.2 e he
  have hp := forwardShare_nonneg e.1
  have cut (x : ℝ) (hx : x ≤ e.1) := atSplit_le dep hj b (g.le_longest.2 e he) hb hp hs pairs x
    (fun p => split_le dep hj p hx)
  exact ⟨(cut e.1 le_rfl).2.1, fun x hx => (cut x hx).1⟩

theorem overrun_mean {τ : ℝ} {g : Gates ℝ} (hg : g.Valid τ) (pairs : ℕ) :
    (∫⁻ p, overrun dep b j τ p ∂law) ≤ ENNReal.ofReal (directedLate Real.pi τ g pairs) ∧
      directedLate Real.pi τ g pairs ≤ late Real.pi τ g.fallback pairs ∧
      late Real.pi τ g.fallback pairs ≤ min 1 (singleLeg Real.pi τ 1 g.fallback pairs) := by
  obtain ⟨h,hu⟩ := use_mean dep hj b hg pairs
  exact ⟨(lintegral_mono (overrun_le dep b j g.longest τ)).trans h,hu⟩

end Unisono.Solutions.Tight.Bellman.Transit
