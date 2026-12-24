-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
import Unisono.Solutions.Adaptive.UnifiedTightRisk
import Unisono.Solutions.Adaptive.UnifiedDeviceLaws

/-!
# Forward propagation in the arrival floor

Reflect the split innovation at fixed RTT. The sum of the two clipped
forward delays dominates the clipped RTT. At least one reflected path
has a forward delay above d whenever the RTT exceeds 2d. These are
statements about the whole law before a policy selects its crossings.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Processes (pairOf)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ}

/-- The two numerical branches use the same outer tail inequality.
Only the inner branch may use the polynomial improvement. -/
theorem endpointTailLower_bounds (x : ℝ) (pairs : ℕ) :
    endpointTailLower Real.pi x pairs ∈
      Set.Icc 0 ((gaussianReal 0 1).real (Set.Ioi x)) := by
  have ht : 1 - centralCdfUpper Real.pi x pairs ≤ (gaussianReal 0 1).real (Set.Ioi x) := by
    refine (sub_le_sub_left (centralCdfUpper_bounds x pairs).1 _).trans_eq ?_
    rw [standardNormalMass, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  unfold endpointTailLower
  dsimp only
  split
  next h =>
    have hx : AlgScalar.le (s0 : ℝ) x = true := (Bool.and_eq_true _ _ |>.mp h).1
    have hq := (sub_le_sub_left (centralCdfUpper_bounds x pairs).2 1).trans ht
    rw [normalCdfUpper, ite_eq_left hx] at hq
    change 1 - (1 - gaussianRatio Real.pi (sQ 4 1) x) ≤ _ at hq
    rw [sub_sub_cancel, show (sQ 4 1 : ℝ) = TraceObjectives.square (sAdd s1 s1) by
      change ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = (1 + 1) * (1 + 1)
      norm_num] at hq
    refine ⟨?_, hq⟩
    have hx' : 0 ≤ x := of_decide_eq_true hx
    change 0 ≤ Real.sqrt _ * Real.exp _ / (x + Real.sqrt _)
    positivity
  exact ⟨le_max_left .., max_le measureReal_nonneg ht⟩

variable [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]

private def longEndpoint (b w x : ℝ) : ℝ≥0∞ :=
  if Real.log (inverseRttMedian * b) < w + pop.rtt.slope * pop.privateNetwork * x then 1 else 0

omit [DecidableEq H] in
private theorem endpoint_mass {i j : H} (hi : i ≠ j) (b : ℝ) (pairs : ℕ) :
    ENNReal.ofReal (endpointTailLower Real.pi (rttZ b) pairs) ≤
      ∫⁻ θ : HyperSpace H R, longEndpoint b (sharedRttLog (pairOf i j hi) θ)
        (θ (.xiHostNet i)) ∂hyperMeasure := by
  refine (ENNReal.ofReal_le_ofReal (endpointTailLower_bounds _ _).2).trans_eq ?_
  have hs := Real.sqrt_pos.mpr (rttLogVariance_pos (pop := pop))
  have hz := hasLaw_rttEndpoint (R := R) (z := pairOf i j hi) i
  have hm : Measurable ((Set.Ioi (rttZ b)).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ioi
  rw [ofReal_measureReal, ← lintegral_indicator_one measurableSet_Ioi,
    ← hz.map_eq, lintegral_map' hm.aemeasurable hz.aemeasurable]
  refine lintegral_congr fun θ => ?_
  rw [show rttZ b = Real.log (inverseRttMedian * b) / Real.sqrt rttLogVariance from rfl]
  simp only [Set.indicator, Set.mem_Ioi, Pi.one_apply, div_lt_div_iff_of_pos_right hs, longEndpoint]

/-- Both signs of the private loading allow a lower tail probability
estimate. For a negative loading both endpoints must clear the cutoff. -/
theorem longRttMass_le {i j : H} (hi : i ≠ j) {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    ENNReal.ofReal (longRttMass Real.pi b pairs) ≤
      ∫⁻ θ : HyperSpace H R, (if b < PathSample.baseRtt (extractHyper θ) i j
        then (1 : ℝ≥0∞) else 0) ∂hyperMeasure := by
  let z := pairOf i j hi
  let a := pop.rtt.slope * pop.privateNetwork
  have gt (θ : HyperSpace H R) (h : Real.log (inverseRttMedian * b) <
      sharedRttLog z θ + a * max (θ (.xiHostNet i)) (θ (.xiHostNet j))) :
      b < PathSample.baseRtt (extractHyper θ) i j := by
    have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
    rw [show inverseRttMedian * b = b / pop.rtt.median from
      show 1 / pop.rtt.median * b = _ by ring] at h
    rw [baseRtt_private hi, mul_comm, ← div_lt_iff₀ hp]
    exact (Real.log_lt_iff_lt_exp (div_pos hb hp)).mp h
  have hm := endpoint_mass (R := R) hi b pairs
  unfold longRttMass
  dsimp only
  split
  next ha =>
    have ha' : 0 ≤ a := of_decide_eq_true ha
    refine hm.trans (lintegral_mono fun θ => ?_)
    unfold longEndpoint
    split
    next h =>
      rw [ite_eq_left (gt θ (h.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_max_left ..) ha'))))]
    exact zero_le
  have hf : Measurable fun p : ℝ × ℝ => longEndpoint b p.1 p.2 :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_fst.add
      (measurable_const.mul measurable_snd))) measurable_const measurable_const
  have h1 (w x) : longEndpoint b w x ≤ 1 := by unfold longEndpoint; split <;> simp
  refine (rtt_both_lower hi z (longEndpoint b) hf h1 (endpointTailLower_bounds _ _).1 hm).trans
    (lintegral_mono fun θ => ?_)
  unfold longEndpoint
  split
  next h =>
    split
    next h' =>
      have hmax : Real.log (inverseRttMedian * b) < sharedRttLog z θ +
          a * max (θ (.xiHostNet i)) (θ (.xiHostNet j)) := by
        rcases le_total (θ (.xiHostNet i)) (θ (.xiHostNet j)) with k|k
        · rw [max_eq_right k]; exact h'
        rw [max_eq_left k]; exact h
      rw [ite_eq_left (gt θ hmax), one_mul]
    rw [mul_zero]; exact zero_le
  rw [zero_mul]; exact zero_le

private theorem clippedRtt_lower {i j : H} (hi : i ≠ j) {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    ENNReal.ofReal (clippedRttMeanLower Real.pi b pairs) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (min b (PathSample.baseRtt (extractHyper θ) i j))
        ∂hyperMeasure := by
  unfold clippedRttMeanLower
  rw [ite_eq_right (show ¬ AlgScalar.le b s0 = true from fun h => hb.not_ge (of_decide_eq_true h))]
  change ENNReal.ofReal (admittedRttMeanLower Real.pi b pairs + b * longRttMass Real.pi b pairs) ≤ _
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul hb.le]
  refine (add_le_add (admittedRttMeanLower_real (R := R) hi hb pairs)
    (mul_le_mul_right (longRttMass_le (R := R) hi hb pairs) _)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left
    (measurable_admittedRtt _ _ _).ennreal_ofReal]
  refine le_of_eq (lintegral_congr fun θ => ?_)
  unfold admittedRtt
  dsimp only
  rcases le_or_gt (PathSample.baseRtt (extractHyper θ) i j) b with h|h
  · simp only [h, not_lt.mpr h, ite_true, ite_false, mul_zero, add_zero, min_eq_right h]
  simp only [not_le.mpr h, h, ite_false, ite_true, ENNReal.ofReal_zero, zero_add, mul_one,
    min_eq_left h.le]

variable (dep : Deployment H R) (p : UnifiedSpace H R)

/-- Static forward delay in physical seconds, including the zero local case. -/
def forwardDelay (i : H) : ℝ :=
  PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender i *
    PathSample.baseRtt (extractHyper p.1) dep.sender i

omit support in
theorem forwardDelay_nonneg (i : H) : 0 ≤ forwardDelay dep p i :=
  mul_nonneg (PathSample.baseSplit_pos ..).le (PathSample.baseRtt_nonneg ..)

omit support in
theorem forwardDelay_measurable (i : H) : Measurable (fun ω => forwardDelay dep ω i) :=
  (measurable_baseSplit dep.sender i).mul
    ((measurable_baseRtt_hyper dep.sender i).comp measurable_fst)

private def complementDelay (i : H) : ℝ :=
  PathSample.baseRtt (extractHyper p.1) dep.sender i - forwardDelay dep p i

omit support in
private theorem reflect_delay {i : H} (hi : dep.sender ≠ i) (x : ℝ) :
    let c : DynCoord H R := .pairSplitG (pairOf dep.sender i hi)
    forwardDelay dep (redrawCoordinate c p (-x)) i =
      complementDelay dep (redrawCoordinate c p x) i := by
  simp only [complementDelay, forwardDelay, redrawCoordinate, PathSample.baseSplit, hi,
    ↓reduceDIte, extractDyn, Function.update_self, extractDynCoord, id_eq, mul_neg, neg_neg]
  have h (z : ℝ) : sigmoid (-z) = 1 - sigmoid z := by linarith only [sigmoid_add_neg z]
  simp only [h]
  split <;> ring

omit support in
private theorem delay_pair {i : H} (hi : dep.sender ≠ i) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (g : HyperSpace H R → ℝ≥0∞) (hg : Measurable g)
    (hle : ∀ ω, g ω.1 ≤ f (forwardDelay dep ω i) + f (complementDelay dep ω i)) :
    (∫⁻ θ, g θ ∂hyperMeasure) ≤
      (∫⁻ ω, f (forwardDelay dep ω i) ∂unifiedMeasure) * 2 := by
  let c : DynCoord H R := .pairSplitG (pairOf dep.sender i hi)
  have h₁ : Measurable fun ω => f (forwardDelay dep ω i) := hf.comp (forwardDelay_measurable dep i)
  have h₂ : Measurable fun ω => f (complementDelay dep ω i) :=
    hf.comp (((measurable_baseRtt_hyper dep.sender i).comp measurable_fst).sub
      (forwardDelay_measurable dep i))
  have he : (∫⁻ ω, f (forwardDelay dep ω i) ∂unifiedMeasure) =
      ∫⁻ ω, f (complementDelay dep ω i) ∂unifiedMeasure := by
    rw [← lintegral_avg c h₁, ← lintegral_avg c h₂]
    refine lintegral_congr fun ω => ?_
    let v (x : ℝ) := f (forwardDelay dep (redrawCoordinate c ω x) i)
    have hu : Measurable (fun x : c.Val => Function.update ω.2 c x) := by
      refine measurable_pi_iff.mpr fun j => ?_
      by_cases hj : j = c
      · subst j; simp only [Function.update_self]; exact measurable_id
      simp only [Function.update_of_ne hj]; exact measurable_const
    have hm : Measurable v := h₁.comp (measurable_const.prodMk hu)
    change (∫⁻ x, v x ∂gaussianReal 0 1) =
      ∫⁻ x : ℝ, f (complementDelay dep (redrawCoordinate c ω x) i) ∂gaussianReal 0 1
    have hmap := lintegral_map (μ := gaussianReal 0 1) hm measurable_neg
    rw [gaussianReal_map_neg, neg_zero] at hmap
    rw [hmap]
    exact lintegral_congr fun x => congrArg f (reflect_delay dep ω hi x)
  rw [← lintegral_unified_fst hg, mul_two]
  conv_rhs => rhs; rw [he]
  rw [← lintegral_add_left h₁]
  exact lintegral_mono hle

/-- Long forward paths include at least half the mass with RTT above twice d.
The result concerns all paths, including links rejected by the sender. -/
theorem forwardMass_le {i : H} (hi : dep.sender ≠ i) {d : ℝ} (hd : 0 < d) (pairs : ℕ) :
    longRttMass Real.pi (d+d) pairs / 2 ≤
      (unifiedMeasure (H := H) (R := R)).real {ω | d ≤ forwardDelay dep ω i} := by
  let f := (Set.Ici d).indicator (1 : ℝ → ℝ≥0∞)
  let g (θ : HyperSpace H R) :=
    if d+d < PathSample.baseRtt (extractHyper θ) dep.sender i then (1 : ℝ≥0∞) else 0
  have hf : Measurable f := measurable_one.indicator measurableSet_Ici
  have hg : Measurable g := Measurable.ite
    (measurableSet_lt measurable_const (measurable_baseRtt_hyper dep.sender i))
    measurable_const measurable_const
  have hs : MeasurableSet {ω | d ≤ forwardDelay dep ω i} :=
    measurableSet_le measurable_const (forwardDelay_measurable dep i)
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ofReal_measureReal,
    ← lintegral_indicator_one hs, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    ENNReal.ofReal_ofNat, ENNReal.div_le_iff (by norm_num) (by norm_num)]
  refine (longRttMass_le (R := R) hi (add_pos hd hd) pairs).trans
    (delay_pair dep hi hf g hg ?_)
  intro ω
  simp only [g, f, Set.indicator, Set.mem_Ici, Pi.one_apply, complementDelay]
  split
  next h =>
    rcases le_total d (forwardDelay dep ω i) with k|k
    · rw [ite_eq_left k]; exact le_add_right le_rfl
    rw [ite_eq_left (show d ≤ PathSample.baseRtt (extractHyper ω.1) dep.sender i -
      forwardDelay dep ω i by linarith only [h,k])]
    exact le_add_left le_rfl
  exact zero_le

private theorem half_clipped_le {i : H} (hi : dep.sender ≠ i) {b : ℝ} (hb : 0 < b)
    (pairs : ℕ) :
    ENNReal.ofReal (clippedRttMeanLower Real.pi b pairs / 2)
      ≤ ∫⁻ ω, ENNReal.ofReal (min b (forwardDelay dep ω i)) ∂unifiedMeasure := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.div_le_iff (by norm_num) (by norm_num)]
  let f (x : ℝ) := ENNReal.ofReal (min b x)
  have hf : Measurable f := (measurable_const.min measurable_id).ennreal_ofReal
  refine (clippedRtt_lower (R := R) hi hb pairs).trans (delay_pair dep hi hf _
    (measurable_const.min (measurable_baseRtt_hyper _ _)).ennreal_ofReal ?_)
  intro ω
  let t := PathSample.baseRtt (extractHyper ω.1) dep.sender i
  have h : min b t ≤ min b (forwardDelay dep ω i) + min b (t - forwardDelay dep ω i) := by
    have hle : forwardDelay dep ω i ≤ t :=
      mul_le_of_le_one_left (PathSample.baseRtt_nonneg ..) (PathSample.baseSplit_lt_one ..).le
    have hfwd := forwardDelay_nonneg dep ω i
    rcases le_total b (forwardDelay dep ω i) with k|k
    · rw [min_eq_left k]
      exact (min_le_left ..).trans (le_add_of_nonneg_right (le_min hb.le (sub_nonneg.mpr hle)))
    rw [min_eq_right k]
    rcases le_total b (t - forwardDelay dep ω i) with h'|h'
    · rw [min_eq_left h']
      exact (min_le_left ..).trans (le_add_of_nonneg_left hfwd)
    rw [min_eq_right h', add_comm, sub_add_cancel]
    exact min_le_right ..
  exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

open Unisono.Solutions.Adaptive.Unified (measurable_baseSplit)

omit support in
theorem propagation_measurable (i : H) :
    Measurable fun ω : UnifiedSpace H R => propagationCredit dep ω i := by
  have h : Measurable fun ω : UnifiedSpace H R =>
      PathSample.baseRtt (extractHyper ω.1) dep.sender i :=
    (measurable_baseRtt_hyper dep.sender i).comp measurable_fst
  have hs := measurable_baseSplit (R := R) dep.sender i
  exact measurable_const.mul ((h.div_const _).sub ((hs.sub measurable_const).mul h).abs)

/-- Room is zero for local playback and whenever the entire fixed
allowance is needed for skips. The CDF resolution is arbitrary. -/
theorem propagationMeanLower_le (i : H) {room : ℝ} (hr : 0 ≤ room)
    (hi : 0 < room → dep.sender ≠ i) (pairs : ℕ) :
    ENNReal.ofReal (propagationMeanLower Real.pi room pairs) ≤
      ∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal (min room (propagationCredit dep ω i))
        ∂unifiedMeasure := by
  change ENNReal.ofReal (Real.exp (0 - maxClockLogRateK) *
    (clippedRttMeanLower Real.pi (room + room) pairs *
      max 0 (1/(1+1) - Real.sqrt (splitMomentCap pop.splitCap)))) ≤ _
  rw [zero_sub, maxClockLogRateK_eq, one_add_one_eq_two]
  rcases hr.eq_or_lt with h|h
  · subst room
    have hz : clippedRttMeanLower Real.pi (0 : ℝ) pairs = 0 := by
      unfold clippedRttMeanLower
      exact ite_eq_left (decide_eq_true (le_refl _))
    rw [zero_add, hz, zero_mul, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul' (le_max_left _ _)]
  exact (mul_le_mul_right (mul_le_mul_left
    (clippedRtt_lower (R := R) (hi h) (add_pos h h) pairs) _) _).trans
    (clippedPropagation_lower dep (hi h) hr)

open PathSample

omit support in
private theorem credit_le (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) :
    Real.exp (-maxClockLogRate) * (baseRtt θ i j / 2 -
      |(baseSplit θ ω i j - 1/2) * baseRtt θ i j|) ≤ baseSplit θ ω i j * baseRtt θ i j := by
  have h := mul_nonneg (baseSplit_pos θ ω i j).le (baseRtt_nonneg θ i j)
  refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left h (Real.exp_le_one_iff.mpr (neg_nonpos.mpr maxClockLogRate_pos.le)))
  linarith only [neg_le_abs ((baseSplit θ ω i j - 1/2) * baseRtt θ i j)]

/-- Keep the symmetric credit when it gives a better bound at small caps.
The clock proof still needs that credit in both directions. -/
theorem forwardMeanLower_le (i : H) {room : ℝ} (hr : 0 ≤ room)
    (hi : 0 < room → dep.sender ≠ i) (pairs : ℕ) :
    ENNReal.ofReal (forwardMeanLower Real.pi room pairs) ≤
      ∫⁻ ω, ENNReal.ofReal (min room (forwardDelay dep ω i)) ∂unifiedMeasure := by
  have he : forwardMeanLower Real.pi room pairs =
      if room ≤ 0 then 0 else max (propagationMeanLower Real.pi room pairs)
        (clippedRttMeanLower Real.pi room pairs / 2) := by
    unfold forwardMeanLower
    simp only [show (AlgScalar.le room s0 = true) ↔ room ≤ 0 from
      ⟨of_decide_eq_true, decide_eq_true⟩]
    rw [← one_add_one_eq_two]
    rfl
  rw [he]
  split
  · rw [ENNReal.ofReal_zero]; exact zero_le
  next h =>
    have hpos := lt_of_not_ge h
    rw [ENNReal.ofReal_max]
    refine max_le ((propagationMeanLower_le dep i hr hi pairs).trans ?_)
      (half_clipped_le dep (hi hpos) hpos pairs)
    exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
      (min_le_min le_rfl (credit_le (extractHyper ω.1) (extractDyn ω.2) dep.sender i))

/-! ## Squared clock allowance recovered from propagation -/

omit pop support in
private theorem clockArea_succ (h : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    clockArea h f (n+1) = clockArea h f n + h * (f (n*h) + f (n*h+h)) := by
  rw [clockArea]
  rfl

omit pop support in
/-- For exact clipped delays, only the interval containing the delay
can lose anything. Its interpolation error is at most h²/4. This does
not bound the separate error in the lower estimates of the means. -/
theorem clockArea_bounds {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) (n : ℕ) :
    let a := (n : ℝ)*h
    let d := min a t
    let v := clockArea h (fun x => min x t) n
    0 ≤ v ∧ v ≤ (a+a-d)*d ∧ (a+a-d)*d ≤ v + h^2/4 ∧ (a ≤ t → v = a^2) := by
  dsimp only
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, min_eq_left ht, show clockArea h (fun x => min x t) 0 = 0 by rfl]
    simpa only [zero_add, sub_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), le_refl,
      implies_true, and_true, true_and] using div_nonneg (sq_nonneg h) (by norm_num : (0:ℝ) ≤ 4)
  | succ n ih =>
    let a := (n : ℝ)*h
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh
    rw [Nat.cast_succ, add_mul, one_mul, clockArea_succ]
    obtain ⟨hv, hlo, hhi, hex⟩ := ih
    refine ⟨add_nonneg hv (mul_nonneg hh (add_nonneg (le_min ha ht)
      (le_min (add_nonneg ha hh) ht))), ?_⟩
    have hab : a ≤ a + h := le_add_of_nonneg_right hh
    rcases lt_or_ge t a with hta | hta
    · rw [min_eq_right hta.le] at hlo hhi
      rw [min_eq_right hta.le, min_eq_right (hta.le.trans hab)]
      exact ⟨by linarith only [hlo], by linarith only [hhi],
        fun hb => (hta.not_ge (hab.trans hb)).elim⟩
    rw [hex hta, min_eq_left hta]
    rcases lt_or_ge t (a+h) with ht' | ht'
    · rw [min_eq_right ht'.le]
      exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr ht'.le)],
        by nlinarith only [sq_nonneg (t-a-h/2)], fun hb => (ht'.not_ge hb).elim⟩
    rw [min_eq_left ht']
    exact ⟨by linarith only [], by linarith only [sq_nonneg h], fun _ => by ring⟩

private theorem clockArea_mean_le (i : H) {h : ℝ} (hh : 0 ≤ h) (pairs n : ℕ)
    (hi : 0 < (n:ℝ)*h → dep.sender ≠ i) :
    ENNReal.ofReal (clockArea h (fun x => propagationMeanLower Real.pi x pairs) n) ≤
      ∫⁻ ω, ENNReal.ofReal (clockArea h (fun x => min x (propagationCredit dep ω i)) n)
        ∂unifiedMeasure := by
  induction n with
  | zero =>
    change ENNReal.ofReal 0 ≤ _
    rw [ENNReal.ofReal_zero]
    exact zero_le
  | succ n ih =>
    let a := (n:ℝ)*h
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh
    rw [Nat.cast_succ, add_mul, one_mul] at hi
    have hi' : 0 < a → dep.sender ≠ i := fun hx => hi (add_pos_of_pos_of_nonneg hx hh)
    rw [clockArea_succ]
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul hh]
    refine (add_le_add (ih hi') (mul_le_mul_right (ENNReal.ofReal_add_le.trans (add_le_add
      (propagationMeanLower_le dep i ha hi' pairs)
      (propagationMeanLower_le dep i (add_nonneg ha hh) hi pairs))) _)).trans ?_
    have hm (x : ℝ) : Measurable fun ω => ENNReal.ofReal (min x (propagationCredit dep ω i)) :=
      (measurable_const.min (propagation_measurable dep i)).ennreal_ofReal
    have hg : Measurable fun ω => ENNReal.ofReal h *
        (ENNReal.ofReal (min a (propagationCredit dep ω i)) +
         ENNReal.ofReal (min (a+h) (propagationCredit dep ω i))) :=
      measurable_const.mul ((hm a).add (hm (a+h)))
    rw [← lintegral_add_left (hm a), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right _ hg]
    refine le_of_eq (lintegral_congr fun ω => ?_)
    have ht := propagationCredit_nonneg dep ω i
    have h₀ := le_min ha ht
    have h₁ := le_min (add_nonneg ha hh) ht
    rw [clockArea_succ, ← ENNReal.ofReal_add h₀ h₁, ← ENNReal.ofReal_mul hh,
      ← ENNReal.ofReal_add (clockArea_bounds hh ht n).1 (mul_nonneg hh (add_nonneg h₀ h₁))]

/-- Lower bound on the expected reduction of the squared clock allowance.
The single chord and the grid both charge the same clipped deduction. -/
theorem clockSaving_le (i : H) {s z : ℝ} (hz : 0 ≤ z) (hs : z ≤ s)
    (hi : 0 < s-z → dep.sender ≠ i) (pairs : ℕ) :
    ENNReal.ofReal (clockSaving s z pairs (fun x => propagationMeanLower Real.pi x pairs)) ≤
      ∫⁻ ω, (let d := min (s-z) (propagationCredit dep ω i)
             ENNReal.ofReal ((s+s-d)*d)) ∂unifiedMeasure := by
  let m := fun x => propagationMeanLower Real.pi x pairs
  let h := (s-z) / ((pairs+1 : ℕ) : ℝ)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg _)
  have htop : ((pairs+1 : ℕ) : ℝ)*h = s-z := mul_div_cancel₀ _ (by positivity)
  have hm := propagationMeanLower_le dep i (sub_nonneg.mpr hs) hi pairs
  change ENNReal.ofReal (max ((s+z)*m (s-z))
    ((z+z)*m (s-z) + clockArea h m (pairs+1))) ≤ _
  rw [ENNReal.ofReal_max]
  refine max_le ?_ ?_
  · have hsz := add_nonneg (hz.trans hs) hz
    rw [ENNReal.ofReal_mul hsz]
    refine (mul_le_mul_right hm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul hsz]
    have ht := propagationCredit_nonneg dep ω i
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith only [min_le_left (s-z) (propagationCredit dep ω i)])
      (le_min (sub_nonneg.mpr hs) ht))
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul (add_nonneg hz hz)]
  have ha := clockArea_mean_le dep i hh pairs (pairs+1) (by rw [htop]; exact hi)
  refine (add_le_add (mul_le_mul_right hm _) ha).trans ?_
  have hg : Measurable fun ω => ENNReal.ofReal (z+z) *
      ENNReal.ofReal (min (s-z) (propagationCredit dep ω i)) :=
    measurable_const.mul (measurable_const.min (propagation_measurable dep i)).ennreal_ofReal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hg]
  refine lintegral_mono fun ω => ?_
  have ht := propagationCredit_nonneg dep ω i
  obtain ⟨hv, hlo, _⟩ := clockArea_bounds hh ht (pairs+1)
  rw [htop] at hlo
  rw [← ENNReal.ofReal_mul (add_nonneg hz hz), ← ENNReal.ofReal_add
    (mul_nonneg (add_nonneg hz hz) (le_min (sub_nonneg.mpr hs) ht)) hv]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hlo])

/-! ## Target at a capture on a long link -/

def captureTargetRegime (n : ℕ) : ℤ :=
  targetRegime (extractHyper p.1) (captureAt (extractHyper p.1) (extractDyn p.2) dep n)

/-- A path event fixed before selecting any played frames. -/
def longForward (i : H) (d : ℝ) : Set (UnifiedSpace H R) :=
  {ω | d ≤ forwardDelay dep ω i}

/-- Keep a low target mark on the long path. The index varies with
the random capture clock and the target switch process. -/
def longLow (i : H) (d : ℝ) (n : ℕ) : Set (UnifiedSpace H R) :=
  longForward dep i d ∩ {ω | ω.1 (.targetRegimeParam (captureTargetRegime dep ω n)) ≤ (0 : ℝ)}

omit support in
theorem measurableSet_longForward (i : H) (d : ℝ) : MeasurableSet (longForward dep i d) :=
  measurableSet_le measurable_const (forwardDelay_measurable dep i)

theorem longLow_target (i : H) (d : ℝ) (n : ℕ) (h : p ∈ longLow dep i d n) :
    (unifiedWorld dep p).target n ≤ pop.target.median := by
  have hm := support.positive pop.target.median (by simp [WorldPrior.positiveInputs])
  have hs := support.positive pop.target.logSd (by simp [WorldPrior.positiveInputs])
  change Real.exp (Real.log pop.target.median + pop.target.logSd *
    p.1 (.targetRegimeParam (captureTargetRegime dep p n))) ≤ _
  exact (Real.exp_le_exp.mpr (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hs.le h.2))).trans_eq (Real.exp_log hm)

omit support in
private theorem forward_no_mark (i : H) (m : ℤ) (θ η : HyperSpace H R) (ω : DynSpace H R)
    (he : ∀ q ≠ .targetRegimeParam m, θ q = η q) :
    forwardDelay dep (θ,ω) i = forwardDelay dep (η,ω) i := by
  by_cases hi : dep.sender = i
  · simp only [forwardDelay, hi, baseRtt_self, mul_zero]
  simp only [forwardDelay, baseSplit, baseRtt, splitSpread, hi, ↓reduceDIte, xiPairNet,
    xiNet, extractHyper, extractHyperCoord, id_eq]
  rw [he .xiGlobalNet (by simp), he (.xiHostNet dep.sender) (by simp),
    he (.xiHostNet i) (by simp), he (.xiPairRoute _) (by simp),
    he (.pairSplitSpreadG _) (by simp), he (.pairBaseRttG _) (by simp)]

omit support in
private theorem active_indep (i : H) (n : ℕ) (m : ℤ) :
    IndepFun (fun ω => (forwardDelay dep ω i, captureTargetRegime dep ω n))
      (fun ω : UnifiedSpace H R => ω.1 (.targetRegimeParam m)) unifiedMeasure := by
  have hm : Measurable fun ω => captureTargetRegime dep ω n :=
    fp_measurable_targetRegime (measurable_captureAt dep n)
  refine indepFun_unified_hyperCoord (.targetRegimeParam m) ⟨0⟩
    ((forwardDelay_measurable dep i).prodMk hm) fun θ η ω he => ?_
  refine Prod.ext (forward_no_mark dep i m θ η ω he) ?_
  have ht : captureAt (extractHyper θ) (extractDyn ω) dep n =
      captureAt (extractHyper η) (extractDyn ω) dep n := by
    refine captureAt_clockDev_only dep n (p₁ := (θ,ω)) (p₂ := (η,ω)) ?_ (fun _ _ => rfl)
    intro q hq
    exact he q (by rintro rfl; exact hq)
  change captureTargetRegime dep (θ,ω) n = captureTargetRegime dep (η,ω) n
  unfold captureTargetRegime
  dsimp only
  rw [ht]
  unfold targetRegime targetSwRate extractHyper extractHyperCoord
  dsimp only
  rw [he .swTargetCells (by simp), he .swTargetRateG (by simp)]

omit [DecidableEq H] pop in
private theorem half_normal : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  have h : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ioi 0) := by
    unfold Measure.real
    rw [gaussianReal_Iic_eq_Ioi_neg, neg_zero]
  have h' := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0:ℝ)))
  rw [Set.compl_Iic] at h'
  linarith only [h,h']

omit support in
/-- Integrate the selected Gaussian mark jointly with the long-link
event. No independence between different capture times is needed. -/
theorem longLow_law (i : H) (d : ℝ) (n : ℕ) :
    MeasurableSet (longLow dep i d n) ∧
      unifiedMeasure.real (longLow dep i d n) = unifiedMeasure.real (longForward dep i d) / 2 := by
  let F (m : ℤ) := longForward dep i d ∩ {ω | captureTargetRegime dep ω n = m}
  let A (m : ℤ) := {ω : UnifiedSpace H R | ω.1 (.targetRegimeParam m) ≤ (0:ℝ)}
  have hM : Measurable fun ω => captureTargetRegime dep ω n :=
    fp_measurable_targetRegime (measurable_captureAt dep n)
  have hF (m) : MeasurableSet (F m) := (measurableSet_longForward dep i d).inter
    (hM (measurableSet_singleton m))
  have hz (m : ℤ) : Measurable fun ω : UnifiedSpace H R => ω.1 (.targetRegimeParam m) :=
    (measurable_pi_apply _).comp measurable_fst
  have hFA (m) : MeasurableSet (F m ∩ A m) := (hF m).inter (hz m measurableSet_Iic)
  have he : longLow dep i d n = ⋃ m, F m ∩ A m := by
    ext ω
    simp [longLow, F, A, and_assoc]
  have hdisj : Pairwise fun i j => Disjoint (F i) (F j) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (a.2.symm.trans b.2)
  have hd : Pairwise fun i j => Disjoint (F i ∩ A i) (F j ∩ A j) :=
    fun _ _ h => (hdisj h).mono Set.inter_subset_left Set.inter_subset_left
  have hterm (m : ℤ) : unifiedMeasure (F m ∩ A m) =
      unifiedMeasure (F m) * gaussianReal 0 1 (Set.Iic 0) := by
    have h := (active_indep dep i n m).measure_inter_preimage_eq_mul
      (Set.Ici d ×ˢ {m}) (Set.Iic 0) (measurableSet_Ici.prod (measurableSet_singleton _))
      measurableSet_Iic
    have hlaw : HasLaw (fun ω : UnifiedSpace H R => ω.1 (.targetRegimeParam m))
        (gaussianReal 0 1) unifiedMeasure := hasLaw_unified_hyperCoord (.targetRegimeParam m)
    rw [← Measure.map_apply (hz m) measurableSet_Iic, hlaw.map_eq] at h
    exact h
  rw [he]
  refine ⟨MeasurableSet.iUnion hFA, ?_⟩
  have hull : (⋃ m, F m) = longForward dep i d := by ext ω; simp [F]
  unfold Measure.real
  rw [measure_iUnion hd hFA, show (∑' m, unifiedMeasure (F m ∩ A m)) =
      ∑' m, unifiedMeasure (F m) * gaussianReal 0 1 (Set.Iic 0) from tsum_congr hterm,
    ENNReal.tsum_mul_right, ← measure_iUnion hdisj hF, hull, ENNReal.toReal_mul]
  rw [show (gaussianReal 0 1 (Set.Iic 0)).toReal = 1/2 from half_normal, mul_one_div]

end Unisono.Solutions.Tight.Bellman
