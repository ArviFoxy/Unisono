-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Mathlib.Probability.ConditionalExpectation
public import Unisono.Bellman.ChannelKernel
public import Unisono.Bellman.DeliveryEstimate
public import Unisono.Solutions.Adaptive.UnifiedTightDevBiasSharp

/-!
# Host pauses and the shared channel in the sender's deadline decision

Integrate each unobserved score jointly with its own regime marks.
The identities cover the odds before normalization and GP modulation.
Price the two host queues or the channel and its loss gate. Synchronization
uncertainty, competing loads and the rest of the forecast remain in the
replay error, evaluated on the same two commands and the same arrivals.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.HostPause

open MeasureTheory Finset Channel
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ]

section Gaussian
open ProbabilityTheory

/-- A standard normal input in the existing product law. Storing the
coordinate lets us check which factors share a score. -/
private structure Mark (H : Type) (R : ℕ) where
  key : HyperCoord H R
  read : key.Val → ℝ
  measurable : Measurable read
  law : HasLaw (fun θ : HyperSpace H R => read (θ key)) (gaussianReal 0 1) hyperMeasure

private def Mark.atDraw (x : Mark H R) (θ : HyperSpace H R) : ℝ := x.read (θ x.key)

omit pop in
private theorem Mark.meas (x : Mark H R) : Measurable x.atDraw :=
  x.measurable.comp (measurable_pi_apply _)

omit pop in
private theorem log_mean (x y : Mark H R) (hxy : x.key ≠ y.key) (a : Logit ℝ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (Real.exp (a.intercept +
      a.slope * x.atDraw p.1 + a.sd * y.atDraw p.1)) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp (logMeanOdds a)) := by
  have hx := x.meas
  have hy := y.meas
  refine (lintegral_unified_fst (f := fun θ : HyperSpace H R =>
    ENNReal.ofReal (Real.exp (a.intercept + a.slope * x.atDraw θ + a.sd * y.atDraw θ)))
      (by fun_prop)).trans ?_
  have e := hyper_exp2_lintegral (c1 := x.key) (c2 := y.key)
    x.read y.read x.measurable y.measurable
    x.law y.law hxy (a0 := a.intercept) (a1 := a.slope) (a2 := a.sd) zero_le_one
  simp only [one_mul] at e
  refine e.trans (congrArg ENNReal.ofReal (congrArg Real.exp ?_))
  change _ = a.intercept + (a.slope * a.slope + a.sd * a.sd) / (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))
  push_cast
  ring

omit pop in
private theorem weighted_phase (x y z : Mark H R) (hxy : x.key ≠ y.key)
    (hxz : x.key ≠ z.key) (hyz : y.key ≠ z.key) (a : Logit ℝ) (d : Durations ℝ) (q : ℝ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (Real.exp (a.intercept +
        a.slope * x.atDraw p.1 + a.sd * y.atDraw p.1) *
      Real.exp (Real.log q + d.slope * x.atDraw p.1 + d.logSd * z.atDraw p.1))
        ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp (logMeanOdds a) * weightedPhaseMean a d q) := by
  let F (θ : HyperSpace H R) := ENNReal.ofReal (Real.exp (a.intercept + Real.log q +
    (a.slope + d.slope) * x.atDraw θ + a.sd * y.atDraw θ + d.logSd * z.atDraw θ))
  have hm : Measurable F := by
    have hx := x.meas
    have hy := y.meas
    have hz := z.meas
    unfold F
    fun_prop
  refine (Eq.trans (b := ∫⁻ p : UnifiedSpace H R, F p.1 ∂unifiedMeasure) ?_
    ((lintegral_unified_fst hm).trans ?_))
  · refine lintegral_congr fun p => ?_
    unfold F
    rw [← Real.exp_add]
    exact congrArg ENNReal.ofReal (congrArg Real.exp (by ring))
  have e := hyper_exp3_lintegral (c1 := x.key) (c2 := y.key) (c3 := z.key)
    x.read y.read z.read x.measurable y.measurable z.measurable
    x.law y.law z.law hxy hxz hyz (a0 := a.intercept + Real.log q)
    (a1 := a.slope + d.slope) (a2 := a.sd) (a3 := d.logSd) zero_le_one
  simp only [one_mul] at e
  refine e.trans (congrArg ENNReal.ofReal ?_)
  change _ = Real.exp (a.intercept +
      (a.slope * a.slope + a.sd * a.sd) / (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))) *
    Real.exp (Real.log q + a.slope * d.slope +
      (d.slope * d.slope + d.logSd * d.logSd) * (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)))
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

end Gaussian

section Moments
variable (h : H) (m : ℤ)

private def os : Mark H R :=
  ⟨.xiHostOs h, id, measurable_id, hasLaw_hyperCoord_fp _⟩

private def hostDraw (j : HostDraw) : Mark H R :=
  ⟨.hostRegimeParam h j m, id, measurable_id, hasLaw_hyperCoord_fp _⟩

/-- Baseline odds relative to idle for the OS component of hostBlockLoad. -/
def odds (θ : HyperSpace H R) : ℝ :=
  Real.exp (pop.osLoad.intercept + pop.osLoad.slope * θ (.xiHostOs h) +
    pop.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m))

theorem mean_odds :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (odds h m p.1) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp (pauseLogOdds : ℝ)) :=
  log_mean (os h) (hostDraw h m .pauseLoad) (by simp [os, hostDraw]) pop.osLoad

private theorem phase (j : HostDraw) (hj : j ≠ HostDraw.pauseLoad) (q : ℝ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (odds h m p.1 *
      Real.exp (Real.log q + pop.osPause.slope * p.1 (.xiHostOs h) +
        pop.osPause.logSd * p.1 (.hostRegimeParam h j m))) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp (pauseLogOdds : ℝ) * pausePhaseMean q) :=
  weighted_phase (os h) (hostDraw h m .pauseLoad) (hostDraw h m j)
    (by simp [os, hostDraw]) (by simp [os, hostDraw]) (by simp [hostDraw, hj.symm])
    pop.osLoad pop.osPause q

/-- Both endpoints use the same odds-weighted phase means for any
network estimate. This is a fixed-regime marginal under the full law. -/
theorem phase_moments (z : ℝ) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (odds h m p.1 *
        PathSample.hostPauseMean₁ (extractHyper p.1) h m) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp pauseLogOdds * (linkForecast z).hostPauseM1S)) ∧
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (odds h m p.1 *
        PathSample.hostPauseMean₂ (extractHyper p.1) h m) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp pauseLogOdds * (linkForecast z).hostPauseM2R)) :=
  ⟨phase h m .pauseFirst (by decide) pop.osPause.first,
    phase h m .pauseSecond (by decide) pop.osPause.second⟩

private def channel : Mark H R :=
  ⟨.xiChannel, id, measurable_id, hasLaw_hyperCoord_fp _⟩

private def channelDraw (j : ChannelDraw) : Mark H R :=
  ⟨.chRegimeParam j m, id, measurable_id, hasLaw_hyperCoord_fp _⟩

/-- The channel's unnormalized baseline odds in regime m. -/
def channelOdds (θ : HyperSpace H R) : ℝ :=
  Real.exp (pop.channelLoad.intercept + pop.channelLoad.slope * θ .xiChannel +
    pop.channelLoad.sd * θ (.chRegimeParam ChannelDraw.load m))

theorem channel_mean_odds :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (channelOdds m p.1) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp (channelLogOdds : ℝ)) :=
  log_mean channel (channelDraw m .load) (by simp [channel, channelDraw]) pop.channelLoad

private theorem channel_phase (j : ChannelDraw) (hj : j ≠ ChannelDraw.load) (q : ℝ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (channelOdds m p.1 *
      Real.exp (Real.log q + pop.channelStorm.slope * p.1 .xiChannel +
        pop.channelStorm.logSd * p.1 (.chRegimeParam j m))) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp (channelLogOdds : ℝ) * channelPhaseMean q) :=
  weighted_phase channel (channelDraw m .load) (channelDraw m j)
    (by simp [channel, channelDraw]) (by simp [channel, channelDraw])
    (by simp [channelDraw, hj.symm]) pop.channelLoad pop.channelStorm q

/-- Odds and both durations share one channel score, so the load
weighting shifts both phase means by the corresponding covariance. -/
theorem channel_phase_moments (rc : LinkForecast ℝ) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (channelOdds m p.1 *
        PathSample.channelMean₁ (extractHyper p.1) m) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp channelLogOdds * (reference rc).chStormM1)) ∧
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (channelOdds m p.1 *
        PathSample.channelMean₂ (extractHyper p.1) m) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp channelLogOdds * (reference rc).chStormM2)) :=
  ⟨channel_phase m .firstDuration (by decide) pop.channelStorm.first,
    channel_phase m .secondDuration (by decide) pop.channelStorm.second⟩

end Moments

section Projection
open ProbabilityTheory

private def radio : Set (HyperCoord H R) := {c | match c with
  | .xiChannel | .chRegimeParam _ _ => True
  | _ => False}

private abbrev info (s : Set (HyperCoord H R)) : MeasurableSpace (UnifiedSpace H R) :=
  MeasurableSpace.comap (fun p : UnifiedSpace H R => fun c : s => p.1 c.1) inferInstance

omit pop in
private theorem info_le (s : Set (HyperCoord H R)) : info s ≤ (inferInstance : MeasurableSpace (UnifiedSpace H R)) :=
  (show Measurable (fun p : UnifiedSpace H R => fun c : s => p.1 c.1) from
    Measurable.of_eval fun c => (measurable_pi_apply c.1).comp measurable_fst).comap_le

omit pop in
private theorem coord {s : Set (HyperCoord H R)} (c : HyperCoord H R) (hc : c ∈ s) :
    Measurable[info s] (fun p : UnifiedSpace H R => p.1 c) :=
  (measurable_pi_apply (⟨c,hc⟩ : s)).comp
    (comap_measurable (fun p : UnifiedSpace H R => fun i : s => p.1 i.1))

omit pop in
private theorem independent (s : Set (HyperCoord H R)) :
    Indep (info s) (info sᶜ) unifiedMeasure := by
  have law : HasLaw (fun p : UnifiedSpace H R => p.1) hyperMeasure unifiedMeasure :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hi : iIndepFun (fun c : HyperCoord H R => fun p : UnifiedSpace H R => p.1 c)
      unifiedMeasure := by
    refine (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := hyperCoordLaw) ?_ ?_).mpr law
    · exact fun c => (hasLaw_hyperCoord_fp c).comp law
    · exact measurable_fst.aemeasurable
  exact hi.indepFun_set s sᶜ disjoint_compl_right
    (fun c => (measurable_pi_apply c).comp measurable_fst)

variable [DecidableEq H]

/-- Even knowing *every* propagation floor supplies no direct observation
of the shared channel. Actual probe delays also include queueing. -/
abbrev propagation : MeasurableSpace (UnifiedSpace H R) :=
  MeasurableSpace.comap (fun p : UnifiedSpace H R => PathSample.baseRtt (extractHyper p.1))
    inferInstance

private theorem propagation_le : propagation (H := H) (R := R) ≤ info radioᶜ := by
  let _ : MeasurableSpace (UnifiedSpace H R) := info radioᶜ
  refine Measurable.comap_le (Measurable.of_eval fun i =>
    Measurable.of_eval fun j => ?_)
  unfold PathSample.baseRtt
  split
  · exact measurable_const
  next h =>
    let z := Processes.pairOf i j h
    have hc (c : HyperCoord H R) (hc : c ∈ radioᶜ) := coord c hc
    have g := hc .xiGlobalNet (fun h => h)
    have l := hc (.xiPairRoute z) (fun h => h)
    have v := hc (.pairBaseRttG z) (fun h => h)
    change Measurable[info radioᶜ] (fun p : UnifiedSpace H R =>
      Real.exp (Real.log pop.rtt.median + pop.rtt.slope *
        (max (pop.sharedNetwork * p.1 .xiGlobalNet + pop.privateNetwork * p.1 (.xiHostNet i))
          (pop.sharedNetwork * p.1 .xiGlobalNet + pop.privateNetwork * p.1 (.xiHostNet j)) +
          pop.routeRtt * p.1 (.xiPairRoute z)) + pop.rtt.logSd * p.1 (.pairBaseRttG z)))
    have hs (u : H) : Measurable[info radioᶜ] (fun p : UnifiedSpace H R =>
        pop.sharedNetwork * p.1 .xiGlobalNet + pop.privateNetwork * p.1 (.xiHostNet u)) :=
      (measurable_const.mul g).add (measurable_const.mul (hc (.xiHostNet u) (fun h => h)))
    exact Real.measurable_exp.comp ((measurable_const.add (measurable_const.mul
      (((hs i).max (hs j)).add (measurable_const.mul l)))).add (measurable_const.mul v))

private theorem radio_projection {f : UnifiedSpace H R → ℝ} {v : ℝ}
    (hf : Measurable[info radio] f) (hn : ∀ p, 0 ≤ f p) (hv : 0 ≤ v)
    (he : ∫⁻ p, ENNReal.ofReal (f p) ∂unifiedMeasure = ENNReal.ofReal v) :
    unifiedMeasure[f | propagation] =ᵐ[unifiedMeasure] fun _ => v := by
  have hp := (propagation_le (H := H) (R := R)).trans (info_le _)
  have hind := indep_of_indep_of_le_right (independent radio) (propagation_le (H := H) (R := R))
  refine (condExp_indep_eq (info_le _) hp hf.stronglyMeasurable hind).trans ?_
  have hm := hf.mono (info_le _) le_rfl
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn) hm.aestronglyMeasurable,
    he, ENNReal.toReal_ofReal hv]

omit [DecidableEq H] in
private theorem odds_meas (m : ℤ) :
    Measurable[info radio] (fun p : UnifiedSpace H R => channelOdds m p.1) := by
  have x := coord (H := H) (R := R) (s := radio) .xiChannel trivial
  have y := coord (H := H) (R := R) (s := radio) (.chRegimeParam ChannelDraw.load m) trivial
  exact Real.measurable_exp.comp ((measurable_const.add (measurable_const.mul x)).add
    (measurable_const.mul y))

/-- Bayesian estimate of the baseline odds given all propagation
floors. Normalizing this mean and applying a queue formula still
introduce approximation error. -/
theorem channel_projection (m : ℤ) :
    unifiedMeasure[fun p : UnifiedSpace H R => channelOdds m p.1 | propagation]
      =ᵐ[unifiedMeasure] fun _ => Real.exp (channelLogOdds : ℝ) :=
  radio_projection (odds_meas m) (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    (channel_mean_odds m)

end Projection

section Queue

variable [support : TimingSupport pop]

private theorem host_cap : pop.hostLoadCap ∈ Set.Ioo (0 : ℝ) 1 :=
  support.fractions _ (by simp [WorldPrior.fractions])

def singleHostLimit : ℝ := pop.hostLoadCap * sigmoidK pauseLogOdds

private theorem load_bounds (z : ℝ) :
    forecastHostLoad z false ∈ Set.Icc 0 singleHostLimit ∧ singleHostLimit ≤ 1 := by
  let x : ℝ := pauseLogOdds
  let y := pop.mediumLoad.intercept + pop.mediumLoad.slope * z
  have he := Real.exp_pos x
  have hf := Real.exp_pos y
  have h : (sigmoidK x : ℝ) = Real.exp x / (1 + Real.exp x) := by
    change 1 / (1 + Real.exp (-x)) = _
    rw [Real.exp_neg]
    field_simp
    ring
  have hc := host_cap (pop := pop)
  change pop.hostLoadCap * (Real.exp x / (1 + (Real.exp x + Real.exp y))) ∈
    Set.Icc 0 (pop.hostLoadCap * sigmoidK x) ∧ pop.hostLoadCap * sigmoidK x ≤ 1
  rw [h]
  exact ⟨⟨mul_nonneg hc.1.le (div_nonneg he.le (by positivity)),
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left he.le (by positivity)
      (add_le_add_right (le_add_of_nonneg_right hf.le) _)) hc.1.le⟩,
    (mul_le_of_le_one_right hc.1.le ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left zero_le_one))).trans hc.2.le⟩

private theorem single_nonneg : 0 ≤ singleHostLimit :=
  (load_bounds (pop := pop) 0).1.1.trans (load_bounds (pop := pop) 0).1.2

theorem limit_nonneg : 0 ≤ (pauseRiskLimit : ℝ) :=
  le_min zero_le_one (add_nonneg single_nonneg single_nonneg)

omit [TimingSupport pop] pop in
private theorem phase_tail {ρ d e : ℝ} (h : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) : mh2Tail ρ d e h ∈ Set.Icc (0 : ℝ) ρ := by
  change min 1 (ρ * Real.exp (-((1 - ρ) / max d e * max 0 h))) ∈ Set.Icc 0 ρ
  refine ⟨le_min zero_le_one (mul_nonneg hρ.1 (Real.exp_pos _).le),
    (min_le_right ..).trans (mul_le_of_le_one_right hρ.1 (Real.exp_le_one_iff.mpr ?_))⟩
  exact neg_nonpos.mpr (mul_nonneg (div_nonneg (sub_nonneg.mpr hρ.2)
    (hd.trans (le_max_left ..))) (le_max_left ..))

omit [TimingSupport pop] pop in
private theorem queue_tail {ρ d e : ℝ} (w h : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) : queueForecast ρ w d e h ∈ Set.Icc (0 : ℝ) ρ := by
  obtain ⟨ha,hb⟩ := shortWorkShare_bounds ρ w d e
  have hs := phase_tail (e := min d e) h hρ (le_min hd he)
  have hl := phase_tail (e := e) h hρ hd
  refine ⟨add_nonneg (mul_nonneg ha hs.1) (mul_nonneg (sub_nonneg.mpr hb) hl.1), ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hs.2 ha)
    (mul_le_mul_of_nonneg_left hl.2 (sub_nonneg.mpr hb))).trans_eq ?_
  ring

private theorem host_tail (z w h : ℝ) :
    queueForecast (forecastHostLoad z false) w (pausePhaseMean pop.osPause.first)
      (pausePhaseMean pop.osPause.second) h ∈ Set.Icc (0 : ℝ) singleHostLimit := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := load_bounds z
  have hs (x : ℝ) : 0 ≤ pausePhaseMean x := (Real.exp_pos _).le
  have hq := queue_tail w h ⟨ha,hb.trans hc⟩ (hs pop.osPause.first) (hs pop.osPause.second)
  exact ⟨hq.1,hq.2.trans hb⟩

omit [TimingSupport pop] pop in
private theorem zero_tail (w d e h : ℝ) : queueForecast 0 w d e h = 0 := by
  have hz (x y : ℝ) : mh2Tail 0 x y h = 0 := by
    change min 1 (0 * Real.exp _) = (0 : ℝ)
    rw [zero_mul,min_eq_right zero_le_one]
  unfold queueForecast
  dsimp only
  rw [hz,hz]
  change (_ : ℝ) * 0 + _ * 0 = 0
  rw [mul_zero,mul_zero,add_zero]

private theorem loss_cap : pop.lossLoadCap ∈ Set.Ioo (0 : ℝ) 1 :=
  support.fractions _ (by simp [WorldPrior.fractions])

omit pop support in
private theorem load_le {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    a * sigmoidK x ∈ Set.Icc (0 : ℝ) a := by
  change a * (1 / (1 + Real.exp (-x))) ∈ Set.Icc (0 : ℝ) a
  exact ⟨mul_nonneg ha.1.le (by positivity), mul_le_of_le_one_right ha.1.le
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Real.exp_pos _).le))⟩

private theorem channel_cap : pop.channelLoadCap ∈ Set.Ioo (0 : ℝ) 1 :=
  support.fractions _ (by simp [WorldPrior.fractions])

theorem channel_bounds : forecastChannelLoad ∈ Set.Icc (0 : ℝ) 1 := by
  have r := load_le channel_cap channelLogOdds
  exact ⟨r.1, r.2.trans channel_cap.2.le⟩

omit support in
private theorem route_load (z : ℝ) :
    channelStormLoadK z 0 0 0 = pop.channelLoadCap *
      sigmoid (pop.channelLoad.intercept + pop.channelLoad.slope * z) := by
  change pop.channelLoadCap * (1 / (1 + Real.exp (-((pop.channelLoad.intercept +
    pop.channelLoad.slope * z + pop.channelLoad.sd * 0) + _ * Real.tanh 0)))) = _
  rw [Real.tanh_zero,mul_zero,mul_zero,add_zero,add_zero,one_div]
  rfl

private theorem route_bounds (z : ℝ) : channelStormLoadK z 0 0 0 ∈ Set.Icc (0 : ℝ) 1 := by
  have h : channelStormLoadK z 0 0 0 ∈ Set.Icc (0 : ℝ) pop.channelLoadCap := by
    unfold channelStormLoadK
    exact load_le channel_cap _
  exact ⟨h.1,h.2.trans channel_cap.2.le⟩

/-- Either slope sign is possible, and a reversed clamp fixes the score
at its lower endpoint. -/
theorem load_le_peak (k : TightKnobs ℝ) (z : ℝ)
    (hz : z ∈ Set.Icc k.bayesMinZ (max k.bayesMinZ k.bayesMaxZ)) :
    channelStormLoadK z 0 0 0 ≤ peakLoad k := by
  change _ ≤ max (channelStormLoadK k.bayesMinZ 0 0 0)
    (channelStormLoadK (max k.bayesMinZ k.bayesMaxZ) 0 0 0)
  rw [route_load,route_load,route_load]
  rcases le_total 0 pop.channelLoad.slope with h | h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 h))) channel_cap.1.le)
  exact le_max_of_le_left (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp
    (add_le_add le_rfl (mul_le_mul_of_nonpos_left hz.1 h))) channel_cap.1.le)

private theorem charge_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Channel.charge x :=
  add_nonneg hx (mul_nonneg hx loss_cap.1.le)

private theorem charge_mono {x y : ℝ} (h : x ≤ y) : Channel.charge x ≤ Channel.charge y :=
  add_le_add h (mul_le_mul_of_nonneg_right h loss_cap.1.le)

private theorem loss_tail (z w h : ℝ) :
    queueForecast (stormLossLoadK z 0 0 0) w (stormLossMean1K 0) (stormLossMean2K 0) h ∈
      Set.Icc (0 : ℝ) pop.lossLoadCap := by
  have hu : stormLossLoadK z 0 0 0 ∈ Set.Icc (0 : ℝ) pop.lossLoadCap := by
    unfold stormLossLoadK
    exact load_le loss_cap _
  have ht := queue_tail w h ⟨hu.1, hu.2.trans loss_cap.2.le⟩
    (show 0 ≤ (stormLossMean1K (0 : ℝ)) from (Real.exp_pos _).le)
    (show 0 ≤ (stormLossMean2K (0 : ℝ)) from (Real.exp_pos _).le)
  exact ⟨ht.1, ht.2.trans hu.2⟩

/-- Which terms to isolate in a decision already taken by the sender.
This index never enters the controller. -/
inductive Component
  | hosts
  | radio

def forward (kn : TightKnobs ℝ) : Component → ℝ
  | .hosts => singleHostLimit + singleHostLimit
  | .radio => Channel.charge (peakLoad kn)

def backward : Component → ℝ
  | .hosts => 0
  | .radio => Channel.charge forecastChannelLoad

variable (part : Component)

def riskLimit (kn : TightKnobs ℝ) : ℝ :=
  min 1 (forward kn part) + min 1 (backward part)

omit support in
theorem radio_limit (kn : TightKnobs ℝ) :
    riskLimit .radio kn = replacementLimit kn := rfl

omit support in
theorem host_limit (kn : TightKnobs ℝ) :
    riskLimit .hosts kn = pauseRiskLimit := by
  change (pauseRiskLimit : ℝ) + min 1 0 = _
  rw [min_eq_right zero_le_one,add_zero]

private theorem forward_nonneg (kn : TightKnobs ℝ) : 0 ≤ forward kn part := by
  cases part with
  | hosts => exact add_nonneg single_nonneg single_nonneg
  | radio =>
    exact charge_nonneg ((route_bounds kn.bayesMinZ).1.trans
      (load_le_peak kn _ ⟨le_rfl,le_max_left ..⟩))

private theorem backward_nonneg : 0 ≤ backward part := by
  cases part with
  | hosts => exact le_rfl
  | radio => exact charge_nonneg channel_bounds.1

theorem risk_nonneg (kn : TightKnobs ℝ) : 0 ≤ riskLimit part kn :=
  add_nonneg (le_min zero_le_one (forward_nonneg part kn)) (le_min zero_le_one (backward_nonneg part))

/-- Keep the actual synchronization margin, reports and both deadlines.
The radio comparison uses a propagation-only reference at the same route
coupling, including its effect on the storm loss gate. -/
def remainderAt (dep : EvalDep ℝ) (kn : EvalKnobs ℝ) (rc : LinkForecast ℝ)
    (L e q j : ℝ) : ℝ :=
  let rest := match part with
    | .hosts => {rc with hostPauseRhoS := 0, hostPauseRhoR := 0}
    | .radio => reference rc
  deliveryAt none dep kn rest L e q j

omit pop support in
private theorem clip {x y a : ℝ} (h : y ≤ x ∧ x ≤ y + a) :
    min 1 y ≤ min 1 x ∧ min 1 x ≤ min 1 y + a := by
  have ha : 0 ≤ a := by linarith only [h.1,h.2]
  rw [← min_add_add_right]
  exact ⟨min_le_min le_rfl h.1, le_min
    ((min_le_left ..).trans (le_add_of_nonneg_right ha)) ((min_le_right ..).trans h.2)⟩

omit support in
private theorem clipped (a b x y : ℝ)
    (ha : a ∈ Set.Icc 0 singleHostLimit) (hb : b ∈ Set.Icc 0 singleHostLimit) :
    min 1 ((0 + 0 + x) + y) ≤ min 1 ((a + b + x) + y) ∧
      min 1 ((a + b + x) + y) ≤ min 1 ((0 + 0 + x) + y) + (singleHostLimit + singleHostLimit) :=
  clip ⟨add_le_add (add_le_add (add_le_add ha.1 hb.1) le_rfl) le_rfl,
    by linarith only [ha.2,hb.2]⟩

/- Clipping the storm gate can only decrease its sensitivity. The
additional gated charge is at most load times the burst-loss cap. -/
omit pop support in
private theorem gated (x y z p m a b c d : ℝ)
    (ha : a ∈ Set.Icc 0 c) (hb : b ∈ Set.Icc 0 d) :
    let f := fun u v => min 1 (x + ((y + u) + ((z + min 1 (m + v) * b) + p)))
    f 0 0 ≤ f a c ∧ f a c ≤ f 0 0 + (c + c * d) := by
  have hc := ha.1.trans ha.2
  have hg := clip (x := m+c) (y := m+0) (a := c) ⟨by linarith only [hc], by rw [add_zero]⟩
  have lo := mul_le_mul_of_nonneg_right hg.1 hb.1
  have hi := mul_le_mul_of_nonneg_right hg.2 hb.1
  rw [add_mul] at hi
  have hu := mul_le_mul_of_nonneg_left hb.2 hc
  exact clip ⟨by linarith only [lo,ha.1], by linarith only [hi,hu,ha.2]⟩

/-- Both forecasts can be compared with exactly the same expression
after zeroing the direct and gated channel terms. -/
private def strip (rc : LinkForecast ℝ) : LinkForecast ℝ :=
  {rc with chStormRho := 0, chStormW := 0, chStormM1 := 0, chStormM2 := 0}

private theorem radio_tail (dep : EvalDep ℝ) (kn : EvalKnobs ℝ) (rc : LinkForecast ℝ)
    (L e q j : ℝ) (hc : rc.chStormRho ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ rc.chStormM1) (he : 0 ≤ rc.chStormM2)
    (hl : ∀ t, queueForecast rc.stormLossRho rc.stormLossW rc.stormLossM1 rc.stormLossM2 t ∈
      Set.Icc (0 : ℝ) pop.lossLoadCap) :
    let f := deliveryAt none dep kn rc L e q j
    let g := deliveryAt none dep kn (strip rc) L e q j
    g ≤ f ∧ f ≤ g + Channel.charge rc.chStormRho := by
  intro f g
  unfold g f deliveryAt
  dsimp only [queueWindow]
  have eq : deliveryBaseDelay dep (strip rc) = deliveryBaseDelay dep rc := rfl
  rw [eq]
  by_cases h : AlgScalar.le (sSub (sSub L (deliveryBaseDelay dep rc)) e) s0 = true
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨le_rfl,le_add_of_nonneg_right (charge_nonneg hc.1)⟩
  rw [ite_eq_right h,ite_eq_right h]
  have hz : (strip rc).chStormRho = 0 := rfl
  rw [hz,zero_tail]
  exact gated _ _ _ _ _ _ _ _ _ (queue_tail _ _ hc hd he) (hl _)

theorem deadline_bounds (k : TightKnobs ℝ) (dep : EvalDep ℝ) (kn : EvalKnobs ℝ)
    (z t L e q j : ℝ) (hz : z ∈ Set.Icc k.bayesMinZ (max k.bayesMinZ k.bayesMaxZ)) :
    let rc := {linkForecast z with baseRtt := t}
    let f := deliveryAt none dep kn rc L e q j
    let g := remainderAt part dep kn rc L e q j
    g ≤ f + backward part ∧ f ≤ g + forward k part := by
  intro rc f g
  cases part with
  | hosts =>
    change g ≤ f + 0 ∧ _
    rw [add_zero]
    unfold g f remainderAt deliveryAt
    dsimp only [queueWindow]
    have eq : deliveryBaseDelay dep {rc with hostPauseRhoS := 0, hostPauseRhoR := 0} =
        deliveryBaseDelay dep rc := rfl
    rw [eq]
    by_cases h : AlgScalar.le (sSub (sSub L (deliveryBaseDelay dep rc)) e) s0 = true
    · rw [ite_eq_left h,ite_eq_left h]
      exact ⟨le_rfl,le_add_of_nonneg_right (forward_nonneg .hosts k)⟩
    rw [ite_eq_right h,ite_eq_right h,zero_tail,zero_tail]
    exact clipped _ _ _ _ (host_tail z _ _) (host_tail z _ _)
  | radio =>
    have a := radio_tail dep kn rc L e q j (route_bounds z)
      (Real.exp_pos _).le (Real.exp_pos _).le (fun _ => loss_tail z _ _)
    have b := radio_tail dep kn (reference rc) L e q j channel_bounds
      (Real.exp_pos _).le (Real.exp_pos _).le (fun _ => loss_tail z _ _)
    exact ⟨b.2.trans (add_le_add a.1 le_rfl),
      a.2.trans (add_le_add b.1 (charge_mono (load_le_peak k z hz)))⟩

end Queue

variable (part : Component)

section Mixture
variable [TimingSupport pop] [DecidableEq H]

omit [TimingSupport pop] pop in
private theorem mix (k n : ℕ) (d L x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : y ≤ x + b ∧ x ≤ y + a) :
    let w := ((max 1 k : ℕ) : ℝ) / ((n + max 1 k : ℕ) : ℝ)
    let f := forecastContribution k n d L x / w
    let g := forecastContribution k n d L y / w
    g ≤ f + b ∧ f ≤ g + a := by
  have hk := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 k)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hk
  by_cases hn : n = 0
  · subst n
    simp only [forecastContribution,beq_self_eq_true,↓reduceIte,Nat.zero_add,
      div_self hp.ne',div_one]
    exact ⟨max_le ((le_max_left ..).trans (le_add_of_nonneg_right hb))
      (h.1.trans (add_le_add (le_max_right ..) le_rfl)), max_le
      ((le_max_left ..).trans (le_add_of_nonneg_right ha))
      (h.2.trans (add_le_add (le_max_right ..) le_rfl))⟩
  have hw : 0 < ((max 1 k : ℕ) : ℝ) / ((n + max 1 k : ℕ) : ℝ) :=
    div_pos hp (Nat.cast_pos.mpr (by omega))
  simp only [forecastContribution,beq_iff_eq,hn,↓reduceIte]
  let w := ((max 1 k : ℕ) : ℝ) / ((n + max 1 k : ℕ) : ℝ)
  change w * y / w ≤ w * x / w + b ∧ w * x / w ≤ w * y / w + _
  rwa [mul_div_cancel_left₀ _ hw.ne',mul_div_cancel_left₀ _ hw.ne']

variable (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ)

/-- The comparison forecast after changing the selected inputs, with
the original startup, local and admission gates. -/
def remainder (j : ℕ) : ℝ :=
  let q := projectForecast (remainderAt part) cfg p edges r st j
  let raw := if coldSyncBlocked cfg p edges r st then coldMissRisk p q else q
  min 1 (max 0 (raw / priorShare cfg p r st))

private theorem raw_bounds (j : ℕ) :
    let q := projectForecast (remainderAt part) cfg p edges r st j
    let g := (if coldSyncBlocked cfg p edges r st then coldMissRisk p q else q) / priorShare cfg p r st
    let f := modelFraction cfg p edges r st j
    g ≤ f + backward part ∧ f ≤ g + forward p.knobs part := by
  have hc := forward_nonneg (pop := pop) part p.knobs
  have hd := backward_nonneg (pop := pop) part
  let q := projectForecast (remainderAt part) cfg p edges r st j
  let y := deliveryPredProbAt cfg p edges r st j
  let w := priorShare cfg p r st
  have base : q / w ≤ y / w + backward part ∧ y / w ≤ q / w + forward p.knobs part := by
    unfold q y w deliveryPredProbAt deliveryPrediction projectedDelivery
    unfold projectForecast
    dsimp only
    refine mix _ _ _ _ _ _ _ _ hc hd ?_
    by_cases hl : cfg.host r = cfg.sender
    · simp only [decide_eq_true hl,↓reduceIte]
      exact ⟨le_add_of_nonneg_right hd,le_add_of_nonneg_right hc⟩
    simp only [decide_eq_false hl,Bool.false_eq_true,↓reduceIte]
    refine deadline_bounds part p.knobs _ _ _ _ _ _ _ _ ?_
    exact ⟨le_max_left ..,max_le (le_max_left ..) ((min_le_left ..).trans (le_max_right ..))⟩

  unfold modelFraction modelMissRisk
  dsimp only
  split
  · unfold coldMissRisk
    split
    · exact ⟨le_add_of_nonneg_right hd, le_add_of_nonneg_right hc⟩
    change ((1+q)/(1+1)) / w ≤ ((1+y)/(1+1)) / w + backward part ∧
      ((1+y)/(1+1)) / w ≤ ((1+q)/(1+1)) / w + forward p.knobs part
    rw [div_right_comm (1+q), div_right_comm (1+y), add_div 1 q w, add_div 1 y w]
    constructor
    · linarith only [hd,base.1]
    · linarith only [hc,base.2]
  exact base

/-- Keep the two directions separate, including when no reports arrived.
A recoverable rejection halves the change. The fixed rejection cancels it. -/
theorem model_bounds (j : ℕ) :
    let g := remainder part cfg p edges r st j
    let f := modelFraction cfg p edges r st j
    g ≤ f + min 1 (backward part) ∧ f ≤ g + min 1 (forward p.knobs part) := by
  intro g f
  obtain ⟨ha,hb⟩ := raw_bounds part cfg p edges r st j
  have hw := (Timer.share_bounds cfg p r st).1
  have h₀ : 0 ≤ f := div_nonneg (modelMissRisk_nonneg cfg p edges r st j) hw.le
  have h₁ : f ≤ 1 := (div_le_one hw).mpr (modelMissRisk_le cfg p edges r st j)
  have hg : 0 ≤ g := le_min zero_le_one (le_max_left ..)
  have hf := forward_nonneg part p.knobs
  have hr := backward_nonneg part
  rw [← min_add_add_left, ← min_add_add_left]
  refine ⟨le_min ((min_le_left ..).trans (le_add_of_nonneg_left h₀))
    ((min_le_right ..).trans (max_le (add_nonneg h₀ hr) ha)),
    le_min (h₁.trans (le_add_of_nonneg_left hg)) ?_⟩
  unfold g remainder
  rw [← min_add_add_right]
  exact le_min (h₁.trans (le_add_of_nonneg_right hf))
    (hb.trans (add_le_add (le_max_right ..) le_rfl))

end Mixture

section Pair
variable [TimingSupport pop] [DecidableEq H]

omit [DecidableEq H] [TimingSupport pop] pop in
/-- The middle interval can move by the sum of the two one-sided caps.
The same sum covers either endpoint. -/
private theorem variation_le {x y u v a b : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hx : u ≤ x + b ∧ x ≤ u + a)
    (hy : v ≤ y + b ∧ y ≤ v + a) :
    cellVariation x y ≤ cellVariation u v + (a+b) := by
  let m := max (max |u| |v|) |u - v|
  have ha := abs_le.mp (show |u| ≤ m from (le_max_left ..).trans (le_max_left ..))
  have hb := abs_le.mp (show |v| ≤ m from (le_max_right ..).trans (le_max_left ..))
  have hd := abs_le.mp (show |u - v| ≤ m from le_max_right ..)
  change max (max |x| |y|) |x-y| ≤ m + (a+b)
  refine max_le (max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩)) (abs_le.mpr ⟨?_,?_⟩)
  all_goals linarith only [ha,hb,hd,hx,hy,ha₀,hb₀]

variable (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (old st : AlgState H R ℝ) (proposal : List (Fin R × ℝ))

/-- Error at the same pair of bins after the selected change to the forecast. -/
def remainingError (ys : Fin R → Timer.Survival) : ℝ :=
  let f := fun r =>
    let i := Timer.bin p r st.levels
    let j := Timer.bin p r proposal
    let e := fun k => remainder part cfg p st.edges r (decisionStats p old st r) k - (ys r).late k
    if i = j then 0 else cellVariation (e i) (e j)
  sSup (insert 0 (Set.range f))

theorem pair_bound (h : 0 < p.knobs.maxLat) (ys : Fin R → Timer.Survival) :
    Timer.discrepancy cfg p old st proposal h ys ≤
      remainingError part cfg p old st proposal ys + riskLimit part p.knobs := by
  unfold Timer.discrepancy remainingError
  dsimp only
  apply csSup_le ⟨0,Set.mem_insert ..⟩
  rintro a (ha | ⟨r,rfl⟩)
  · exact ha.le.trans ((le_csSup ((Set.finite_range _).insert _).bddAbove
      (Set.mem_insert ..)).trans (le_add_of_nonneg_right (risk_nonneg part p.knobs)))
  dsimp only
  refine le_trans ?_ (add_le_add (le_csSup ((Set.finite_range _).insert _).bddAbove
    (Set.mem_insert_of_mem _ (Set.mem_range_self r))) le_rfl)
  split
  · exact le_add_of_nonneg_right (risk_nonneg part p.knobs)
  have he (k) :
      let y := (ys r).late k
      let u := remainder part cfg p st.edges r (decisionStats p old st r) k - y
      let x := modelFraction cfg p st.edges r (decisionStats p old st r) k - y
      u ≤ x + min 1 (backward part) ∧ x ≤ u + min 1 (forward p.knobs part) := by
    obtain ⟨ha,hb⟩ := model_bounds part cfg p st.edges r (decisionStats p old st r) k
    exact ⟨(sub_le_sub ha le_rfl).trans_eq (by ring),
      (sub_le_sub hb le_rfl).trans_eq (by ring)⟩
  exact variation_le (le_min zero_le_one (forward_nonneg part p.knobs))
    (le_min zero_le_one (backward_nonneg part)) (he _) (he _)

end Pair

section Replay
open Filter Timer
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel
variable [TimingSupport pop] [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (b d : ℕ)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn

/-- Keep any improvement caused by the selected inputs. Charge only
their positive incremental error, after applying the decision margin. -/
def remainingExcess (p : UnifiedSpace H R) : ℝ :=
  let u := retained dep la c (kn := kn) (view dep la c hk b p)
  let prop := timerProposal (cfg) (tp) u.1 u.2
  let y := fun r => observed dep la c hk b r d p
  let err := remainingError part (cfg) (tp) u.1 u.2 prop y
  let price := sensitivity dep la c hk b p * err
  min (switchCost dep la c hk b d p)
    (timerDecisionRounding (readout dep la c hk b p) price)

/-- At the actual report count, the cost scales with the forecast's
remaining weight, and is zero on an inactive decision. -/
theorem excess_bound (p : UnifiedSpace H R) :
    switchCost dep la c hk b d p ≤ remainingExcess part dep la c hk b d p +
      sensitivity dep la c hk b p * riskLimit part (tp).knobs := by
  let u := retained dep la c (kn := kn) (view dep la c hk b p)
  let prop := timerProposal (cfg) (tp) u.1 u.2
  let y := fun r => observed dep la c hk b r d p
  let err := remainingError part (cfg) (tp) u.1 u.2 prop y
  let s := sensitivity dep la c hk b p
  have hs : 0 ≤ s :=
    ((abs_nonneg _).trans (readout_error dep la c hk b d p).1).trans
      (readout_error dep la c hk b d p).2.1
  have hc := mul_nonneg hs (risk_nonneg part (tp).knobs)
  have he : observedCharge dep la c hk b d p ≤ s * err + s * riskLimit part (tp).knobs := by
    rw [← mul_add]
    by_cases ha : active dep la c hk b p
    · apply mul_le_mul_of_nonneg_left _ hs
      unfold observedError
      rw [ite_eq_left ha]
      exact pair_bound part (cfg) (tp) u.1 u.2 prop hk.maxLat_pos y
    simp only [observedCharge,s,sensitivity,ha,↓reduceIte,zero_mul,le_refl]
  let x := |readout dep la c hk b p|
  change _ ≤ min _ (max 0 (s * err - x)) + s * riskLimit part (tp).knobs
  rw [← min_add_add_right]
  refine le_min (le_add_of_nonneg_right hc) ?_
  obtain ⟨_,ha,hb⟩ := signed_bounds dep la c hk b d p
  refine (ha.trans hb).trans ?_
  change max 0 (observedCharge dep la c hk b d p - x) ≤ _
  exact max_le (add_nonneg (le_max_left ..) hc)
    (le_trans (by linarith only [he] : _ ≤ s * err - x + s * riskLimit part (tp).knobs)
      (add_le_add (le_max_right ..) le_rfl))

variable (N : ℕ) (α : ℝ≥0)

/-- Remaining replay error, under the full world law. -/
def remainingBill : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (∑ j ∈ range N, (exposure dep kn N α : ℝ) *
    remainingExcess part dep la c hk j d p) ∂unifiedMeasure

/-- The charge for the selected terms is independent of the number
of speakers and handovers, including under the full world prior. -/
theorem bill_bounds :
    deliveryBill dep (kn := kn) N α (fun j => switchCost dep la c hk j d) ∈
      Set.Icc (remainingBill part dep la c hk d N α)
        (remainingBill part dep la c hk d N α +
          ENNReal.ofReal (α * (gridPenalty (cfg) (tp) * riskLimit part (tp).knobs))) := by
  let e := exposure dep kn N α
  let g := fun j => switchCost dep la c hk j d
  let cap := gridPenalty (cfg) (tp) * riskLimit part (tp).knobs
  let full := fun p => ∑ j ∈ range N, (e : ℝ) * g j p
  have hi (j) (_ : j ∈ range N) : Integrable (fun p => (e : ℝ) * g j p) unifiedMeasure :=
    (switch_integrable dep la c hk j d).const_mul _
  have hn : 0 ≤ᵐ[unifiedMeasure] full := Eventually.of_forall fun p => sum_nonneg fun j _ =>
    mul_nonneg e.coe_nonneg (signed_bounds dep la c hk j d p).1
  have eq : (∫⁻ p, ENNReal.ofReal (full p) ∂unifiedMeasure) =
      deliveryBill dep (kn := kn) N α g := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ hi) hn,
      deliveryBill,integral_finsetSum _ hi]
    simp_rw [integral_const_mul]
    rfl
  rw [← eq]
  constructor
  · exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (min_le_left ..) e.coe_nonneg)
  have ht (p : UnifiedSpace H R) :
      ∑ j ∈ range N, (e : ℝ) * (sensitivity dep la c hk j p * riskLimit part (tp).knobs) ≤ α * cap := by
    apply exposure_sum dep la c hk p N α (mul_nonneg
      (penalty_nonneg dep la c (kn := kn)) (risk_nonneg part (tp).knobs))
    intro j
    refine (mul_le_mul_of_nonneg_right (readout_error dep la c hk j d p).2.2
      (risk_nonneg part (tp).knobs)).trans_eq ?_
    rw [ite_mul,zero_mul]
  have hconst : (∫⁻ _ : UnifiedSpace H R, ENNReal.ofReal (α * cap) ∂unifiedMeasure) =
      ENNReal.ofReal (α * cap) := by rw [lintegral_const,measure_univ,mul_one]
  unfold remainingBill
  rw [← hconst,← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun p => le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  refine le_trans ?_ (add_le_add le_rfl (ht p))
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (excess_bound part dep la c hk j d p) e.coe_nonneg

/-- Substitute into the existing comparison with any admissible
competitor. The residual is still open, including the synchronization
margin, posterior error and command continuation. -/
theorem excess_le {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => deliveryResidual dep la c hk l j α d +
      (remainingBill part dep la c hk d (handoversThrough (cfg) j) α +
        ENNReal.ofReal (α * (gridPenalty (cfg) (tp) * riskLimit part (tp).knobs)))) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        commandServiceRate dep la c hk)) atTop := by
  refine (excess_le_delivery dep la c hk hτ α d).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_ le_rfl))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    add_le_add le_rfl (bill_bounds part dep la c hk d (handoversThrough (cfg) j) α).2)

end Replay
end Unisono.Solutions.Tight.Bellman.HostPause
