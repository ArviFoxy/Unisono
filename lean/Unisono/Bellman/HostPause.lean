-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.DeliveryEstimate
public import Unisono.Solutions.Adaptive.UnifiedTightDevBiasSharp

/-!
# Host pauses in the sender's deadline decision

Integrate the unobserved host score jointly with each regime's marks.
The identities cover the odds before normalization and GP modulation.
The decision bound prices only the two direct queue terms. Synchronization
uncertainty, competing loads and the rest of the forecast remain in the
replay error, evaluated on the same two commands and the same arrivals.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.HostPause

open MeasureTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ]

section Moments
variable (h : H) (m : ℤ)

/-- Baseline odds relative to idle for the OS component of hostBlockLoad. -/
def odds (θ : HyperSpace H R) : ℝ :=
  Real.exp (pop.osLoad.intercept + pop.osLoad.slope * θ (.xiHostOs h) +
    pop.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m))

theorem mean_odds :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (odds h m p.1) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp (pauseLogOdds : ℝ)) := by
  have hm : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (odds h m θ) := by
    unfold odds
    fun_prop
  refine (lintegral_unified_fst hm).trans ?_
  have e := hyper_exp2_lintegral (H := H) (R := R)
    (c1 := .xiHostOs h) (c2 := .hostRegimeParam h HostDraw.pauseLoad m)
    (fun y => y) (fun y => y) measurable_id measurable_id
    (hasLaw_hyperCoord_fp _) (hasLaw_hyperCoord_fp _) (by simp)
    (a0 := pop.osLoad.intercept) (a1 := pop.osLoad.slope) (a2 := pop.osLoad.sd) zero_le_one
  simp only [one_mul] at e
  refine e.trans (congrArg ENNReal.ofReal (congrArg Real.exp ?_))
  change _ = pop.osLoad.intercept +
    (pop.osLoad.slope * pop.osLoad.slope + pop.osLoad.sd * pop.osLoad.sd) /
      (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))
  push_cast
  ring

private theorem phase (j : HostDraw) (hj : j ≠ HostDraw.pauseLoad) (q : ℝ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (odds h m p.1 *
      Real.exp (Real.log q + pop.osPause.slope * p.1 (.xiHostOs h) +
        pop.osPause.logSd * p.1 (.hostRegimeParam h j m))) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp (pauseLogOdds : ℝ) * pausePhaseMean q) := by
  let F (θ : HyperSpace H R) := ENNReal.ofReal (Real.exp (pop.osLoad.intercept + Real.log q +
    (pop.osLoad.slope + pop.osPause.slope) * θ (.xiHostOs h) +
      pop.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m)
      + pop.osPause.logSd * θ (.hostRegimeParam h j m)))
  have hm : Measurable F := by unfold F; fun_prop
  refine (Eq.trans (b := ∫⁻ p : UnifiedSpace H R, F p.1 ∂unifiedMeasure) ?_
    ((lintegral_unified_fst hm).trans ?_))
  · refine lintegral_congr fun p => ?_
    unfold odds F
    rw [← Real.exp_add]
    exact congrArg ENNReal.ofReal (congrArg Real.exp (by ring))
  have e := hyper_exp3_lintegral (H := H) (R := R)
    (c1 := .xiHostOs h) (c2 := .hostRegimeParam h HostDraw.pauseLoad m)
    (c3 := .hostRegimeParam h j m) (fun y => y) (fun y => y) (fun y => y)
    measurable_id measurable_id measurable_id
    (hasLaw_hyperCoord_fp _) (hasLaw_hyperCoord_fp _) (hasLaw_hyperCoord_fp _)
    (by simp) (by simp) (by simp [hj.symm]) (a0 := pop.osLoad.intercept + Real.log q)
    (a1 := pop.osLoad.slope + pop.osPause.slope) (a2 := pop.osLoad.sd)
    (a3 := pop.osPause.logSd) zero_le_one
  simp only [one_mul] at e
  refine e.trans (congrArg ENNReal.ofReal ?_)
  change _ = Real.exp (pop.osLoad.intercept +
      (pop.osLoad.slope * pop.osLoad.slope + pop.osLoad.sd * pop.osLoad.sd) /
        (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))) *
    Real.exp (Real.log q + pop.osLoad.slope * pop.osPause.slope +
      (pop.osPause.slope * pop.osPause.slope + pop.osPause.logSd * pop.osPause.logSd) *
        (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)))
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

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

end Moments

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

/-- Remove only the two additive host tails. In particular, the sync
margin is still the one computed with the full forecast. -/
def remainderAt (dep : EvalDep ℝ) (kn : EvalKnobs ℝ) (rc : LinkForecast ℝ)
    (L e q j : ℝ) : ℝ :=
  deliveryAt none dep kn {rc with hostPauseRhoS := 0, hostPauseRhoR := 0} L e q j

omit [TimingSupport pop] in
private theorem clipped (a b x y : ℝ) (ha : a ∈ Set.Icc 0 singleHostLimit) (hb : b ∈ Set.Icc 0 singleHostLimit) :
    min 1 ((0 + 0 + x) + y) ≤ min 1 ((a + b + x) + y) ∧
      min 1 ((a + b + x) + y) ≤ min 1 ((0 + 0 + x) + y) + (singleHostLimit + singleHostLimit) := by
  constructor
  · exact min_le_min le_rfl (add_le_add (add_le_add (add_le_add ha.1 hb.1) le_rfl) le_rfl)
  rw [← min_add_add_right]
  exact le_min ((min_le_left ..).trans
    (le_add_of_nonneg_right ((add_nonneg ha.1 hb.1).trans (add_le_add ha.2 hb.2))))
    ((min_le_right ..).trans (by linarith only [ha.2,hb.2]))

theorem deadline_bounds (dep : EvalDep ℝ) (kn : EvalKnobs ℝ) (z t L e q j : ℝ) :
    let rc := {linkForecast z with baseRtt := t}
    let f := deliveryAt none dep kn rc L e q j
    let g := remainderAt dep kn rc L e q j
    g ≤ f ∧ f ≤ g + (singleHostLimit + singleHostLimit) := by
  intro rc f g
  unfold g f remainderAt deliveryAt
  dsimp only [queueWindow]
  have eq : deliveryBaseDelay dep {rc with hostPauseRhoS := 0, hostPauseRhoR := 0} =
      deliveryBaseDelay dep rc := rfl
  rw [eq]
  by_cases h : AlgScalar.le (sSub (sSub L (deliveryBaseDelay dep rc)) e) s0 = true
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨le_rfl,le_add_of_nonneg_right (add_nonneg single_nonneg single_nonneg)⟩
  rw [ite_eq_right h,ite_eq_right h]
  rw [zero_tail,zero_tail]
  exact clipped _ _ _ _ (host_tail z _ _) (host_tail z _ _)

end Queue

section Mixture
variable [TimingSupport pop] [DecidableEq H]

private theorem mix (k n : ℕ) (d L x y : ℝ)
    (h : y ≤ x ∧ x ≤ y + (singleHostLimit + singleHostLimit)) :
    let w := ((max 1 k : ℕ) : ℝ) / ((n + max 1 k : ℕ) : ℝ)
    let f := forecastContribution k n d L x / w
    let g := forecastContribution k n d L y / w
    g ≤ f ∧ f ≤ g + (singleHostLimit + singleHostLimit) := by
  have hk := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 k)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hk
  by_cases hn : n = 0
  · subst n
    simp only [forecastContribution,beq_self_eq_true,↓reduceIte,Nat.zero_add,
      div_self hp.ne',div_one]
    have hc := add_nonneg (single_nonneg (pop := pop)) (single_nonneg (pop := pop))
    exact ⟨max_le_max le_rfl h.1, max_le
      ((le_max_left ..).trans (le_add_of_nonneg_right hc))
      (h.2.trans (add_le_add (le_max_right ..) le_rfl))⟩
  have hw : 0 < ((max 1 k : ℕ) : ℝ) / ((n + max 1 k : ℕ) : ℝ) :=
    div_pos hp (Nat.cast_pos.mpr (by omega))
  simp only [forecastContribution,beq_iff_eq,hn,↓reduceIte]
  let w := ((max 1 k : ℕ) : ℝ) / ((n + max 1 k : ℕ) : ℝ)
  change w * y / w ≤ w * x / w ∧ w * x / w ≤ w * y / w + _
  rwa [mul_div_cancel_left₀ _ hw.ne',mul_div_cancel_left₀ _ hw.ne']

variable (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ)

/-- The part left after removing the two direct host terms, including
the original startup, local and admission gates. -/
def remainder (j : ℕ) : ℝ :=
  let raw := if coldSyncBlocked cfg p edges r st then 1 else
    projectForecast remainderAt cfg p edges r st j
  max 0 (raw / priorShare cfg p r st)

private theorem raw_bounds (j : ℕ) :
    let g := (if coldSyncBlocked cfg p edges r st then 1 else
      projectForecast remainderAt cfg p edges r st j) / priorShare cfg p r st
    let f := modelFraction cfg p edges r st j
    g ≤ f ∧ f ≤ g + (singleHostLimit + singleHostLimit) := by
  have hc := add_nonneg (single_nonneg (pop := pop)) (single_nonneg (pop := pop))
  unfold modelFraction modelMissRisk deliveryPredProbAt deliveryPrediction projectedDelivery
  dsimp only
  split
  · exact ⟨le_rfl, le_add_of_nonneg_right hc⟩
  unfold projectForecast
  dsimp only
  refine mix _ _ _ _ _ _ ?_
  by_cases hl : cfg.host r = cfg.sender
  · simp only [decide_eq_true hl,↓reduceIte]
    exact ⟨le_rfl,le_add_of_nonneg_right hc⟩
  simp only [decide_eq_false hl,Bool.false_eq_true,↓reduceIte]
  exact deadline_bounds _ _ _ _ _ _ _ _

/-- The change is one-sided even with clipping and with no reports.
It vanishes for the local and blocked branches. -/
theorem model_bounds (j : ℕ) :
    let g := remainder cfg p edges r st j
    let f := modelFraction cfg p edges r st j
    g ≤ f ∧ f ≤ g + pauseRiskLimit := by
  intro g f
  obtain ⟨ha,hb⟩ := raw_bounds cfg p edges r st j
  have hw := (Timer.share_bounds cfg p r st).1
  have h₀ : 0 ≤ f := div_nonneg (modelMissRisk_nonneg cfg p edges r st j) hw.le
  have h₁ : f ≤ 1 := (div_le_one hw).mpr (modelMissRisk_le cfg p edges r st j)
  refine ⟨max_le h₀ ha, ?_⟩
  change f ≤ g + min 1 (singleHostLimit + singleHostLimit)
  rw [← min_add_add_left]
  exact le_min (h₁.trans (le_add_of_nonneg_left (le_max_left ..)))
    (hb.trans (add_le_add (le_max_right ..) le_rfl))

end Mixture

section Pair
variable [TimingSupport pop] [DecidableEq H]

omit [DecidableEq H] [TimingSupport pop] pop in
/-- A one-sided change in both probabilities costs at most one cap,
including in the cell between the two deadlines. -/
private theorem variation_le {x y u v c : ℝ} (hx : u ≤ x ∧ x ≤ u + c)
    (hy : v ≤ y ∧ y ≤ v + c) :
    cellVariation x y ≤ cellVariation u v + c := by
  let m := max (max |u| |v|) |u - v|
  have ha := abs_le.mp (show |u| ≤ m from (le_max_left ..).trans (le_max_left ..))
  have hb := abs_le.mp (show |v| ≤ m from (le_max_right ..).trans (le_max_left ..))
  have hd := abs_le.mp (show |u - v| ≤ m from le_max_right ..)
  change max (max |x| |y|) |x-y| ≤ m + c
  refine max_le (max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩)) (abs_le.mpr ⟨?_,?_⟩)
  all_goals linarith only [ha,hb,hd,hx,hy]

variable (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (old st : AlgState H R ℝ) (proposal : List (Fin R × ℝ))

/-- Error at the same pair of bins with the direct queue charge removed. -/
def remainingError (ys : Fin R → Timer.Survival) : ℝ :=
  let f := fun r =>
    let i := Timer.bin p r st.levels
    let j := Timer.bin p r proposal
    let e := fun k => remainder cfg p st.edges r (decisionStats p old st r) k - (ys r).late k
    if i = j then 0 else cellVariation (e i) (e j)
  sSup (insert 0 (Set.range f))

theorem pair_bound (h : 0 < p.knobs.maxLat) (ys : Fin R → Timer.Survival) :
    Timer.discrepancy cfg p old st proposal h ys ≤
      remainingError cfg p old st proposal ys + pauseRiskLimit := by
  unfold Timer.discrepancy remainingError
  dsimp only
  apply csSup_le ⟨0,Set.mem_insert ..⟩
  rintro a (ha | ⟨r,rfl⟩)
  · exact ha.le.trans ((le_csSup ((Set.finite_range _).insert _).bddAbove
      (Set.mem_insert ..)).trans (le_add_of_nonneg_right limit_nonneg))
  dsimp only
  refine le_trans ?_ (add_le_add (le_csSup ((Set.finite_range _).insert _).bddAbove
    (Set.mem_insert_of_mem _ (Set.mem_range_self r))) le_rfl)
  split
  · exact le_add_of_nonneg_right limit_nonneg
  have he (k) :
      let y := (ys r).late k
      let u := remainder cfg p st.edges r (decisionStats p old st r) k - y
      let x := modelFraction cfg p st.edges r (decisionStats p old st r) k - y
      u ≤ x ∧ x ≤ u + pauseRiskLimit := by
    obtain ⟨ha,hb⟩ := model_bounds cfg p st.edges r (decisionStats p old st r) k
    exact ⟨sub_le_sub ha le_rfl, (sub_le_sub hb le_rfl).trans_eq (by ring)⟩
  exact variation_le (he _) (he _)

end Pair

section Replay
open Filter Timer
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel
variable [TimingSupport pop] [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (b d : ℕ)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn

/-- Keep any improvement caused by the two queue terms. Charge only
their positive incremental error, after applying the decision margin. -/
def remainingExcess (p : UnifiedSpace H R) : ℝ :=
  let u := retained dep la c (kn := kn) (view dep la c hk b p)
  let prop := timerProposal (cfg) (tp) u.1 u.2
  let y := fun r => observed dep la c hk b r d p
  let err := remainingError (cfg) (tp) u.1 u.2 prop y
  let price := sensitivity dep la c hk b p * err
  min (observedExcess dep la c hk b d p)
    (timerDecisionRounding (readout dep la c hk b p) price)

/-- At the actual report count, the cost scales with the forecast's
remaining weight, and is zero on an inactive decision. -/
theorem excess_bound (p : UnifiedSpace H R) :
    observedExcess dep la c hk b d p ≤ remainingExcess dep la c hk b d p +
      sensitivity dep la c hk b p * pauseRiskLimit := by
  let u := retained dep la c (kn := kn) (view dep la c hk b p)
  let prop := timerProposal (cfg) (tp) u.1 u.2
  let y := fun r => observed dep la c hk b r d p
  let err := remainingError (cfg) (tp) u.1 u.2 prop y
  let s := sensitivity dep la c hk b p
  have hs : 0 ≤ s :=
    ((abs_nonneg _).trans (readout_error dep la c hk b d p).1).trans
      (readout_error dep la c hk b d p).2.1
  have hc := mul_nonneg hs limit_nonneg
  have he : observedCharge dep la c hk b d p ≤ s * err + s * pauseRiskLimit := by
    rw [← mul_add]
    by_cases ha : active dep la c hk b p
    · apply mul_le_mul_of_nonneg_left _ hs
      unfold observedError
      rw [ite_eq_left ha]
      exact pair_bound (cfg) (tp) u.1 u.2 prop hk.maxLat_pos y
    simp only [observedCharge,s,sensitivity,ha,↓reduceIte,zero_mul,le_refl]
  let x := |readout dep la c hk b p|
  change _ ≤ min _ (max 0 (s * err - x)) + s * pauseRiskLimit
  rw [← min_add_add_right]
  refine le_min (le_add_of_nonneg_right hc) ?_
  change max 0 (observedCharge dep la c hk b d p - x) ≤ _
  exact max_le (add_nonneg (le_max_left ..) hc)
    (le_trans (by linarith only [he] : _ ≤ s * err - x + s * pauseRiskLimit)
      (add_le_add (le_max_right ..) le_rfl))

variable (N : ℕ) (α : ℝ≥0)

/-- Remaining replay error, under the full world law. -/
def remainingBill : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (∑ j ∈ range N, (exposure dep kn N α : ℝ) *
    remainingExcess dep la c hk j d p) ∂unifiedMeasure

/-- A singleHostLimit horizon-independent charge for direct host tails at every
sender decision, regardless of the number of speakers or handovers. -/
theorem bill_bounds :
    deliveryBill dep (kn := kn) N α (fun j => observedExcess dep la c hk j d) ∈
      Set.Icc (remainingBill dep la c hk d N α)
        (remainingBill dep la c hk d N α +
          ENNReal.ofReal (α * (gridPenalty (cfg) (tp) * pauseRiskLimit))) := by
  let e := exposure dep kn N α
  let g := fun j => observedExcess dep la c hk j d
  let cap := gridPenalty (cfg) (tp) * pauseRiskLimit
  let full := fun p => ∑ j ∈ range N, (e : ℝ) * g j p
  have hi (j) (_ : j ∈ range N) : Integrable (fun p => (e : ℝ) * g j p) unifiedMeasure :=
    (excess_integrable dep la c hk j d).const_mul _
  have hn : 0 ≤ᵐ[unifiedMeasure] full := Eventually.of_forall fun p => sum_nonneg fun j _ =>
    mul_nonneg e.coe_nonneg (observed_bounds dep la c hk j d p).1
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
      ∑ j ∈ range N, (e : ℝ) * (sensitivity dep la c hk j p * pauseRiskLimit) ≤ α * cap := by
    apply exposure_sum dep la c hk p N α (mul_nonneg
      (penalty_nonneg dep la c (kn := kn)) limit_nonneg)
    intro j
    refine (mul_le_mul_of_nonneg_right (readout_error dep la c hk j d p).2.2
      limit_nonneg).trans_eq ?_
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
    exact mul_le_mul_of_nonneg_left (excess_bound dep la c hk j d p) e.coe_nonneg

/-- Substitute into the existing comparison with any admissible
competitor. The residual is still open, including the synchronization
margin, posterior error and command continuation. -/
theorem excess_le {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => deliveryResidual dep la c hk l j α d +
      (remainingBill dep la c hk d (handoversThrough (cfg) j) α +
        ENNReal.ofReal (α * (gridPenalty (cfg) (tp) * pauseRiskLimit)))) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        commandServiceRate dep la c hk)) atTop := by
  refine (excess_le_delivery dep la c hk hτ α d).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_ le_rfl))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    add_le_add le_rfl (bill_bounds dep la c hk d (handoversThrough (cfg) j) α).2)

end Replay
end Unisono.Solutions.Tight.Bellman.HostPause
