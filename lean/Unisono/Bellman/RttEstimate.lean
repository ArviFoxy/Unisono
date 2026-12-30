-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timer
public import Unisono.Solutions.Adaptive.UnifiedTightMoments

/-!
# Network information in a sender's round-trip measurements

The common part of the log round trip is a linear combination of three
independent Gaussian coordinates. Selecting the worse of the two endpoints
changes the signed law. Reflection exchanges the maximum and minimum, so
every even error statistic retains the single-endpoint law. The static
error is shared by all timers on the path. Count its tail only once.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.RttEstimate
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec.Processes Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
local notation "γ" => gaussianReal 0 1

section Symmetry
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W X Y : Ω → ℝ} {v : ℝ≥0} (hw : HasLaw W (gaussianReal 0 v) P)
  (hx : HasLaw X γ P) (hy : HasLaw Y γ P) (hp : IndepFun X Y P)
  (hi : IndepFun W (fun θ => (X θ, Y θ)) P)
  {f : ℝ → ℝ≥0∞} (hf : Measurable f) (he : ∀ x, f (-x) = f x)

omit [IsProbabilityMeasure P] in
private theorem neg_law {Z : Ω → ℝ} (h : HasLaw Z (gaussianReal 0 v) P) :
    HasLaw (fun θ => -Z θ) (gaussianReal 0 v) P := by
  simpa only [neg_zero,Pi.neg_def] using gaussianReal_neg h

include hw hx hy hp hi hf he in
private theorem reflect (b : ℝ) :
    ∫⁻ θ, f (W θ + b * max (X θ) (Y θ)) ∂P =
    ∫⁻ θ, f (W θ + b * min (X θ) (Y θ)) ∂P := by
  let F := fun t : ℝ × ℝ × ℝ => f (t.1 + b * max t.2.1 t.2.2)
  have hm : Measurable F := hf.comp (measurable_fst.add
    ((measurable_fst.comp measurable_snd).max (measurable_snd.comp measurable_snd) |>.const_mul b))
  have h := hi.hasLaw_prod hw (hp.hasLaw_prod hx hy)
  have hn := (hi.comp measurable_neg (measurable_fst.neg.prodMk measurable_snd.neg)).hasLaw_prod
    (neg_law hw) ((hp.comp measurable_neg measurable_neg).hasLaw_prod (neg_law hx) (neg_law hy))
  refine (h.lintegral_comp hm.aemeasurable).trans
    ((hn.lintegral_comp hm.aemeasurable).symm.trans (lintegral_congr fun θ => ?_))
  change f (-W θ + b * max (-X θ) (-Y θ)) = _
  have hx : max (-X θ) (-Y θ) = -min (X θ) (Y θ) := by
    rcases le_total (X θ) (Y θ) with h|h
    · rw [max_eq_left (neg_le_neg h), min_eq_left h]
    rw [max_eq_right (neg_le_neg h), min_eq_right h]
  rw [hx, mul_neg, ← neg_add, he]

include hw hx hy hp hi hf he in
private theorem even_law (b : ℝ) :
    ∫⁻ θ, f (W θ + b * max (X θ) (Y θ)) ∂P =
      ∫⁻ t, f t ∂gaussianReal 0 (v + NNReal.mk (b^2) (sq_nonneg b) * 1) := by
  have left := hasLaw_gaussian_add_indep hw (hasLaw_gaussian_const_mul hx b)
    (hi.comp measurable_id (measurable_fst.const_mul b))
  have right := hasLaw_gaussian_add_indep hw (hasLaw_gaussian_const_mul hy b)
    (hi.comp measurable_id (measurable_snd.const_mul b))
  have hm := hw.aemeasurable.add ((hx.aemeasurable.max hy.aemeasurable).const_mul b)
  apply (ENNReal.mul_right_inj two_ne_zero (by simp)).mp
  rw [two_mul, two_mul]
  nth_rw 2 [reflect hw hx hy hp hi hf he b]
  nth_rw 1 [← left.lintegral_comp hf.aemeasurable]
  have hm₁ : AEMeasurable (fun θ => f (W θ + b * max (X θ) (Y θ))) P :=
    hf.comp_aemeasurable hm
  have hm₂ : AEMeasurable (fun θ => f (W θ + b * X θ)) P :=
    hf.comp_aemeasurable left.aemeasurable
  rw [← right.lintegral_comp hf.aemeasurable, ← lintegral_add_left' hm₁, ← lintegral_add_left' hm₂]
  refine lintegral_congr fun θ => ?_
  rcases le_total (X θ) (Y θ) with h|h
  · rw [max_eq_right h,min_eq_left h,add_comm]
  rw [max_eq_left h,min_eq_right h]

end Symmetry


variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "Θ" => HyperSpace H R
local notation "g" => (rttScoreGain : ℝ)
local notation "V" => (networkVariance : ℝ)

omit [DecidableEq H] support in
private theorem risk_eq (a : ℝ) :
    rttScoreRisk a = ((1 - a * pop.rtt.slope) * pop.sharedNetwork)^2 +
      (-(a * pop.rtt.slope * pop.routeRtt))^2 + (-(a * pop.rtt.logSd))^2 +
      ((1 - a * pop.rtt.slope) * pop.privateNetwork)^2 := by
  change (1 - a * pop.rtt.slope) * (1 - a * pop.rtt.slope) *
    (pop.sharedNetwork * pop.sharedNetwork + pop.privateNetwork * pop.privateNetwork) +
    a * a * (pop.rtt.slope * pop.routeRtt * (pop.rtt.slope * pop.routeRtt) +
      pop.rtt.logSd * pop.rtt.logSd) = _
  ring

omit [DecidableEq H] in
theorem risk_pos (a : ℝ) : 0 < rttScoreRisk a := by
  rw [risk_eq]
  have hd := support.positive pop.rtt.logSd (by simp [WorldPrior.positiveInputs])
  have hv := support.positive pop.privateNetwork (by simp [WorldPrior.positiveInputs])
  by_cases ha : a = 0
  · rw [ha,zero_mul,sub_zero,one_mul]
    positivity
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero (neg_ne_zero.mpr
      (mul_ne_zero ha hd.ne')))) (sq_nonneg _)

omit [DecidableEq H] in
theorem risk_difference (a : ℝ) :
    rttScoreRisk a = rttScoreRisk g + rttLogVariance * (a - g)^2 := by
  have gain : g = pop.rtt.slope * V / rttLogVariance := by
    rw [rttScoreGain,ite_eq_left (show AlgScalar.lt (s0 : ℝ) rttLogVariance = true from
      decide_eq_true rttLogVariance_pos)]
    rfl
  have eq (x : ℝ) : rttScoreRisk x =
      V - 2 * pop.rtt.slope * V * x + rttLogVariance * x^2 := by
    rw [risk_eq,rttLogVariance_eq]
    change _ = pop.sharedNetwork * pop.sharedNetwork + pop.privateNetwork * pop.privateNetwork -
      2 * pop.rtt.slope * (pop.sharedNetwork * pop.sharedNetwork + pop.privateNetwork * pop.privateNetwork) * x + _
    ring
  have hn : g * rttLogVariance = pop.rtt.slope * V := by
    rw [gain,div_mul_cancel₀ _ rttLogVariance_pos.ne']
  rw [eq,eq]
  linear_combination 2 * (a - g) * hn

/-- Estimation error of a linear readout on the propagation component
only. No sampled value of this diagnostic is available to the sender. -/
def error (i j : H) (a : ℝ) (p : U) : ℝ :=
  let θ := extractHyper p.1
  PathSample.xiPairNet θ i j -
    a * (Real.log (PathSample.baseRtt θ i j) - Real.log pop.rtt.median)


/-- Common part of the error. The private host term uses the selected
endpoint. The route and base-delay innovations enter only once. -/
private def common (z : {p : Sym2 H // ¬ p.IsDiag}) (a : ℝ) (θ : Θ) : ℝ :=
  pop.sharedNetwork * θ .xiGlobalNet - a * sharedRttLog z θ

private def commonVar (a : ℝ) : ℝ≥0 :=
  ⟨((1 - a * pop.rtt.slope) * pop.sharedNetwork)^2 +
    (-(a * pop.rtt.slope * pop.routeRtt))^2 + (-(a * pop.rtt.logSd))^2, by positivity⟩

private def loading (a : ℝ) := (1 - a * pop.rtt.slope) * pop.privateNetwork

omit [DecidableEq H] support in
private theorem common_law (z : {p : Sym2 H // ¬ p.IsDiag}) (a : ℝ) :
    HasLaw (common (R := R) z a) (gaussianReal 0 (commonVar a)) hyperMeasure := by
  convert sharedRoute_law (R := R) z ((1 - a * pop.rtt.slope) * pop.sharedNetwork)
    (-(a * pop.rtt.slope * pop.routeRtt)) (-(a * pop.rtt.logSd)) using 1
  funext θ
  unfold common sharedRttLog
  ring
  rfl

private theorem error_eq {i j : H} (h : i ≠ j) (a : ℝ) (p : U) :
    error i j a p = common (pairOf i j h) a p.1 +
      loading a * max (p.1 (.xiHostNet i)) (p.1 (.xiHostNet j)) := by
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  simp only [error]
  rw [network_max,baseRtt_private h,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold common loading
  ring

omit [DecidableEq H] support in
private theorem common_measurable (z : {p : Sym2 H // ¬ p.IsDiag}) (a : ℝ) :
    Measurable (common (R := R) z a) := by
  unfold common sharedRttLog
  fun_prop

theorem error_measurable {i j : H} (h : i ≠ j) (a : ℝ) :
    Measurable (error (R := R) i j a) := by
  rw [funext (error_eq (R := R) h a)]
  refine ((common_measurable _ _).comp measurable_fst).add ?_
  fun_prop

omit [DecidableEq H] in
private theorem scale_law (a : ℝ) :
    HasLaw (fun x : ℝ => Real.sqrt (rttScoreRisk a) * x)
      (gaussianReal 0 (commonVar a + NNReal.mk ((loading a)^2) (sq_nonneg _) * 1)) γ := by
  have hl := hasLaw_gaussian_const_mul (HasLaw.id : HasLaw id γ γ) (Real.sqrt (rttScoreRisk a))
  convert hl using 2
  · rfl
  apply NNReal.eq
  simp only [NNReal.coe_add,mul_one,NNReal.coe_mk,
    Real.sq_sqrt (risk_pos a).le]
  exact (risk_eq a).symm

/-- The signed error need not be centered. Every even statistic has
the Gaussian integral at the shared kernel's scale under unifiedMeasure. -/
theorem error_even {i j : H} (h : i ≠ j) (a : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (he : ∀ x, f (-x) = f x) :
    ∫⁻ p : U, f (error i j a p) ∂μ =
      ∫⁻ x, f (Real.sqrt (rttScoreRisk a) * x) ∂γ := by
  let z := pairOf i j h
  let X (i : H) (θ : Θ) : ℝ := θ (.xiHostNet i)
  have hx (k : H) : HasLaw (X k) γ hyperMeasure := hasLaw_hyperCoord_fp (.xiHostNet k)
  have hp : IndepFun (X i) (X j) hyperMeasure :=
    iIndepFun_hyperCoords_fp.indepFun (show HyperCoord.xiHostNet i ≠ .xiHostNet j by simp [h])
  have hi : IndepFun (common z a) (fun θ => (X i θ, X j θ)) hyperMeasure :=
    (joint_private_indep (R := R) i j z).comp
      (measurable_snd.sub (measurable_fst.const_mul a)) measurable_id
  let F := fun θ : Θ => f (common z a θ + loading a * max (X i θ) (X j θ))
  have hm : Measurable F := by
    refine hf.comp ((common_measurable _ _).add ?_)
    unfold X
    fun_prop
  refine (lintegral_congr fun p => congrArg f (error_eq h a p)).trans ?_
  refine (lintegral_unified_fst hm).trans ?_
  exact (even_law (common_law z a) (hx i) (hx j) hp hi hf he (loading a)).trans
    ((scale_law a).lintegral_comp hf.aemeasurable).symm

/-- Exact population error for any zero-intercept linear gain, in
squared network-score units. This is independent of the timer's policy. -/
theorem mse {i j : H} (h : i ≠ j) (a : ℝ) :
    ∫⁻ p : U, ENNReal.ofReal ((error i j a p)^2) ∂μ =
      ENNReal.ofReal (rttScoreRisk a) := by
  rw [error_even h a (f := fun x => ENNReal.ofReal (x^2)) (by fun_prop)
    (fun x => by rw [neg_sq])]
  simp_rw [mul_pow,Real.sq_sqrt (risk_pos a).le, ENNReal.ofReal_mul (risk_pos a).le]
  have hl : MemLp (fun x : ℝ => x) 2 γ := memLp_id_gaussianReal 2
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hl.integrable_sq
      (Filter.Eventually.of_forall fun (x : ℝ) => sq_nonneg x), integral_sq_gaussianReal]
  norm_num


/-- The coefficient used by the sender minimizes squared error among
linear estimates of the form a times log(base RTT / prior median). -/
theorem best_linear {i j : H} (h : i ≠ j) (a : ℝ) :
    ∫⁻ p : U, ENNReal.ofReal ((error i j g p)^2) ∂μ ≤
      ∫⁻ p : U, ENNReal.ofReal ((error i j a p)^2) ∂μ := by
  rw [mse h g, mse h a, risk_difference a]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
    (mul_nonneg rttLogVariance_pos.le (sq_nonneg _)))

omit pop support in
private theorem outside_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (r : ℝ) {u : Ω → ℝ} (hu : Measurable u) :
    P {x | r < |u x|} = ∫⁻ x, (if r < |u x| then 1 else 0) ∂P := by
  rw [← setLIntegral_one, ← lintegral_indicator (measurableSet_lt measurable_const hu.abs)]
  exact lintegral_congr fun x => by simp only [Set.indicator, Set.mem_ofPred_eq]

omit pop support in
private theorem two_sided (r σ : ℝ) (hs : 0 < σ) :
    γ {x : ℝ | r < |σ * x|} ≤
      ENNReal.ofReal (normalCdfUpper Real.pi (-r / σ) + normalCdfUpper Real.pi (-r / σ)) := by
  let z := -r / σ
  have hn : HasLaw (fun x : ℝ => -x) γ γ := neg_law HasLaw.id
  have he : γ {x : ℝ | -x ≤ z} = γ (Set.Iic z) := by
    exact hn.measure_eq (p := fun x => x ≤ z) measurableSet_Iic
  have sub : {x : ℝ | r < |σ * x|} ⊆ Set.Iic z ∪ {x : ℝ | -x ≤ z} := by
    intro x hx
    change r < |σ * x| at hx
    rcases lt_abs.mp hx with h | h
    · right
      change -x ≤ -r / σ
      rw [le_div_iff₀ hs]
      linarith only [h]
    · left
      change x ≤ -r / σ
      rw [le_div_iff₀ hs]
      linarith only [h]
  refine (measure_mono sub).trans ((measure_union_le ..).trans ?_)
  rw [he, normalCdfUpper_real]
  have hh := standardNormalMass_le_komatsu z
  have hp := (standardNormalMass_nonneg z).trans hh
  have hu := ENNReal.ofReal_le_ofReal hh
  rw [standardNormalMass,ofReal_measureReal] at hu
  rw [ENNReal.ofReal_add hp hp]
  exact add_le_add hu hu

/-- A single prior draw fixes the route contribution for every later
decision on this path. Dynamic measurement error is accounted separately. -/
theorem error_tail {i j : H} (h : i ≠ j) (r : ℝ) :
    μ {p | r < |error i j g p|} ≤ ENNReal.ofReal (rttScoreTail Real.pi r) := by
  let σ := Real.sqrt (rttScoreRisk g)
  let u := normalCdfUpper Real.pi (-r / σ)
  let f := fun x : ℝ => if r < |x| then (1 : ℝ≥0∞) else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
    measurable_const measurable_const
  change _ ≤ ENNReal.ofReal (min 1 (u + u))
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  rw [outside_eq r (error_measurable h g)]
  refine (error_even h g hf (fun x => by simp only [f, abs_neg])).le.trans ?_
  exact (outside_eq r (measurable_id'.const_mul σ)).symm.le.trans
    (two_sided r σ (Real.sqrt_pos.mpr (risk_pos g)))

section Network
open Unisono.Spec.CodedTransport
variable (dep : Deployment H R)

/-- Count remote speakers. No independence between paths is required. -/
def remoteSpeakers : Finset (Fin R) :=
  univ.filter fun r => dep.host r ≠ dep.sender

def outside (radius : ℝ) : Set U :=
  ⋃ r ∈ remoteSpeakers dep, {p | radius < |error dep.sender (dep.host r) g p|}

def tail (radius : ℝ) : ℝ :=
  min 1 ((remoteSpeakers dep).card * rttScoreTail Real.pi radius)

omit pop support in
private theorem remote {r : Fin R} (hr : r ∈ remoteSpeakers dep) : dep.sender ≠ dep.host r :=
  ((mem_filter.mp hr).2).symm

theorem measurable_outside (radius : ℝ) : MeasurableSet (outside dep radius) := by
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun hr =>
    measurableSet_lt measurable_const (error_measurable (R := R) (remote dep hr) g).abs

/-- Simultaneous full-prior bound. A local speaker incurs zero route
charge. Multiple speakers can share a host, route or network innovation. -/
theorem outside_le (radius : ℝ) : μ (outside dep radius) ≤ ENNReal.ofReal (tail dep radius) := by
  rw [tail, ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine le_min prob_le_one ((measure_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun r hr => error_tail (R := R) (remote dep hr) radius

omit support in
/-- Transfer the population estimate to any measurement. This is a
pathwise statement, so obtaining the minimum by adaptive probing is allowed. -/
theorem observation_error (i j : H) (obs : ℝ) (p : U) :
    let θ := extractHyper p.1
    |PathSample.xiPairNet θ i j - rttNetworkScore obs| ≤
      |error i j g p| + |g| * |Real.log obs - Real.log (PathSample.baseRtt θ i j)| := by
  dsimp only
  rw [← abs_mul]
  have he : PathSample.xiPairNet (extractHyper p.1) i j - rttNetworkScore obs =
      error i j g p - g * (Real.log obs - Real.log (PathSample.baseRtt (extractHyper p.1) i j)) := by
    change _ - g * (Real.log obs - Real.log pop.rtt.median) = _
    simp only [error]
    ring
  rw [he]
  exact abs_sub _ _

open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
variable [Fintype H] (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

/-- Same post-step edge state and readout as timerRows, including the
population default when the sender has no observation of the host. -/
def timerRtt (b : ℕ) (r : Fin R) (p : U) : ℝ :=
  let st := Timer.retained dep la c (kn := kn) (Timer.view dep la c hk b p)
  forecastRtt kn st.2.edges (dep.host r)

theorem measurable_timerRtt (b : ℕ) (r : Fin R) : Measurable (timerRtt dep la c hk b r) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have ht := measurable_tightState (AlgConfig.ofDeployment dep)
    (tightParamsOfDeployment dep la c kn) dep.sender
  exact measurable_forecastRtt kn (ht.comp (Timer.measurable_view dep la c hk b).snd) (dep.host r)

/-- Only the propagation estimate is charged a fixed radius. Retain the
actual error of the logged measurement, including the fallback, on each
decision. This set is used in the analysis, never as controller input. -/
def covered (b : ℕ) (radius : ℝ) : Set U :=
  ⋂ r ∈ remoteSpeakers dep, {p |
    let θ := extractHyper p.1
    let obs := timerRtt dep la c hk b r p
    |PathSample.xiPairNet θ dep.sender (dep.host r) - rttNetworkScore obs| ≤
      radius + |g| * |Real.log obs - Real.log (PathSample.baseRtt θ dep.sender (dep.host r))|}

theorem measurable_covered (b : ℕ) (radius : ℝ) :
    MeasurableSet (covered dep la c hk b radius) := by
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
  have ho := Real.measurable_log.comp (measurable_timerRtt dep la c hk b r)
  have hb := Real.measurable_log.comp (measurable_baseRtt (R := R) dep.sender (dep.host r))
  have hx : Measurable (fun p : U =>
      PathSample.xiPairNet (extractHyper p.1) dep.sender (dep.host r)) := by
    simp_rw [network_max]
    fun_prop
  have hr : Measurable fun p => rttNetworkScore (timerRtt dep la c hk b r p) :=
    measurable_const.mul (ho.sub_const _)
  exact measurableSet_le (hx.sub hr).abs (measurable_const.add ((ho.sub hb).abs.const_mul _))

theorem covered_of_inside (radius : ℝ) {p : U} (hp : p ∉ outside dep radius) (b : ℕ) :
    p ∈ covered dep la c hk b radius := by
  refine Set.mem_iInter.mpr fun r => Set.mem_iInter.mpr fun hr => ?_
  have he : |error dep.sender (dep.host r) g p| ≤ radius :=
    le_of_not_gt fun h => hp (Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨hr,h⟩⟩)
  exact (observation_error dep.sender (dep.host r) (timerRtt dep la c hk b r p) p).trans
    (add_le_add he le_rfl)

/-- Simultaneous guarantee for the implemented readout at every timer
over an unbounded run. The observation contribution is left explicit. -/
theorem ever_uncovered (radius : ℝ) :
    μ {p | ∃ b, p ∉ covered dep la c hk b radius} ≤ ENNReal.ofReal (tail dep radius) := by
  refine (measure_mono ?_).trans (outside_le dep radius)
  rintro p ⟨b, hb⟩
  exact of_not_not fun hp => hb (covered_of_inside dep la c hk radius hp b)

/-- Same realized clipped allowances as Timer.risk, kept on decisions
where every remote score is within its measurement-dependent error bar. -/
def kept (B : ℕ) (α : ℝ≥0) (radius : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (∑ j ∈ range B, (covered dep la c hk j radius).indicator
    (Timer.allowance dep la c hk j (Timer.exposure dep kn B α)) p) ∂μ

/-- Isolate the timer price of inaccurate RTT estimates in the actual
Bellman calculation. The width is charged once for the entire listening
horizon, even for correlated paths and adaptive observation times. -/
theorem risk_bounds (B : ℕ) (α : ℝ≥0) (radius : ℝ) :
    ∑ j ∈ range B, Timer.risk dep la c hk j (Timer.exposure dep kn B α) ∈
      Set.Icc (kept dep la c hk B α radius) (kept dep la c hk B α radius +
        ENNReal.ofReal (α * ((c.missed : ℝ) * dep.rate)) * ENNReal.ofReal (tail dep radius)) := by
  let price := (c.missed : ℝ) * dep.rate
  let cap := ENNReal.ofReal (α * price)
  let f := (outside dep radius).indicator (fun _ => cap)
  let e := Timer.exposure dep kn B α
  have hf : Measurable f := measurable_const.indicator (measurable_outside dep radius)
  have hc : ∫⁻ p, f p ∂μ ≤ cap * ENNReal.ofReal (tail dep radius) := by
    unfold f
    rw [lintegral_indicator (measurable_outside dep radius), setLIntegral_const]
    exact mul_le_mul_right (outside_le dep radius) _
  rw [Timer.risk_sum_eq]
  constructor
  · refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ => ?_)
    exact Set.indicator_le_self' (fun _ _ => (Timer.allowance_bounds dep la c hk j e _).1) _
  refine le_trans ?_ (add_le_add le_rfl hc)
  unfold kept
  rw [← lintegral_add_right _ hf]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ outside dep radius
  · refine le_trans ?_ (le_add_self)
    change _ ≤ f p
    rw [show f p = cap from Set.indicator_of_mem hp _]
    exact ENNReal.ofReal_le_ofReal (Timer.exposed_sum dep la c hk p B α
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (fun j => (Timer.allowance_bounds dep la c hk j e p).2))
  refine le_trans ?_ le_self_add
  exact ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ =>
    (Set.indicator_of_mem (covered_of_inside dep la c hk radius hp j) _).symm.le)

variable (L : ℝ≥0) (n : ℕ)
local notation "B" => handoversThrough (AlgConfig.ofDeployment dep) n

/-- The allowance above enters precisely the timer part of betweenLoss.
The expected in-band margins and the continuation decisions remain. -/
theorem residual_le (α : ℝ≥0) (radius : ℝ) :
    Timer.residual dep la c hk L n α ≤ residualDecisions dep la c L n hk +
      (kept dep la c hk (B) α radius +
       ENNReal.ofReal (α * ((c.missed : ℝ) * dep.rate)) * ENNReal.ofReal (tail dep radius)) := by
  exact (Timer.residual_bounds_margins dep la c hk L n α).2.trans
    (add_le_add le_rfl (risk_bounds dep la c hk (B) α radius).2)

end Network
end Unisono.Solutions.Tight.Bellman.RttEstimate
