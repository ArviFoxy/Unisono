-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedDeviceLaws
public import Unisono.Solutions.Adaptive.UnifiedTightRenewal
public import Unisono.Solutions.Adaptive.UnifiedTightWindowRun

/-!
# Counting the sender's revisions

Only a completed round, the startup review or a changed target
can revise a nonempty command. Count each against a monotone quantity
in the actual sender state, including when a capture block was lost.
-/

@[expose] public noncomputable section

set_option linter.concreteInstances false
namespace Unisono.Solutions.Tight
open MeasureTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (states_succ_cases handle_views_eq)
open Unisono.Solutions.Adaptive.Unified (fpTargetSwRateMean unified_targetSw_count_lintegral_le)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable {H : Type} {R : ℕ} [DecidableEq H]

private theorem pathRenewalRate_nonneg [WorldPrior ℝ] : 0 ≤ (pathRenewalRate : ℝ) :=
  add_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

section Opening

omit [DecidableEq H] in
private theorem first_cap_compare [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (a b : ℝ) (best : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ) :
    let pick := fun r => (refineLevels cfg p r [] best best score).1
    let charge := fun lv => score lv + initialPrice cfg p a [] lv
    charge (pick a) ≤ charge (pick b) := by
  intro pick charge
  obtain ⟨he,hl⟩ := first_cap_le cfg p a best score
  have hbest : charge (pick a) ≤ charge best :=
    (le_add_of_nonneg_right (refineLevels_spec cfg p a [] best best score).1).trans_eq he
  let cost := capCost cfg p b [] best score
  have hcases : pick b = cappedLevels p [] best (cheapestCap (max 1 p.knobs.latGrid) cost).1 ∨
      pick b = best := by
    dsimp only [pick, refineLevels]
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hcases with h | h
  · rw [h]
    exact hl _ (cheapestCap_spec _ _).1
  · rwa [h]

omit [DecidableEq H] in
private theorem same_opening [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (a b : ℝ) (best : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ)
    (he : openingShare cfg p a = openingShare cfg p b) :
    refineLevels cfg p a [] best best score = refineLevels cfg p b [] best best score := by
  have hcost : capCost cfg p a [] best score = capCost cfg p b [] best score := by
    funext j
    simp only [capCost, pricedCap, capFee, recoveryPlan, List.isEmpty_nil, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, capPrice, initialPrice, he]
  unfold capCost at hcost
  simp only [refineLevels, proposalPrice, initialPrice, he, hcost, List.isEmpty_nil,
    Bool.true_or, ite_true]

omit [DecidableEq H] in
/-- Raising the effective opening share cannot increase nominal fill.
The forecast cost given up per unit saved lies between the two prices.
Both choices see exactly the same initial observations and candidate
levels. This controls a sender decision, not realized packet delivery. -/
theorem first_fill_tradeoff [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (a b : ℝ) (best : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ)
    (hab : openingShare cfg p a ≤ openingShare cfg p b) :
    let x := (refineLevels cfg p a [] best best score).1
    let y := (refineLevels cfg p b [] best best score).1
    let saved := max 0 (bufferCost cfg p [] x) - max 0 (bufferCost cfg p [] y)
    0 ≤ saved ∧ openingShare cfg p a * saved ≤ score y - score x ∧
      score y - score x ≤ openingShare cfg p b * saved := by
  intro x y saved
  rcases hab.eq_or_lt with he | hab
  · have heq : x = y := congrArg Prod.fst (same_opening cfg p a b best score he)
    simp only [saved, heq, sub_self, mul_zero, le_refl, and_self]
  let fill := fun lv => max 0 (bufferCost cfg p [] lv)
  have h : score x + openingShare cfg p a * fill x ≤ score y + openingShare cfg p a * fill y :=
    first_cap_compare cfg p a b best score
  have k : score y + openingShare cfg p b * fill y ≤ score x + openingShare cfg p b * fill x :=
    first_cap_compare cfg p b a best score
  have lo : openingShare cfg p a * saved ≤ score y - score x := by
    change openingShare cfg p a * (fill x - fill y) ≤ _
    rw [mul_sub]
    linarith only [h]
  have hi : score y - score x ≤ openingShare cfg p b * saved := by
    change _ ≤ openingShare cfg p b * (fill x - fill y)
    rw [mul_sub]
    linarith only [k]
  exact ⟨le_of_not_gt fun hu => (mul_lt_mul_of_neg_right hab hu).not_ge (lo.trans hi),lo,hi⟩

/-- Apply the price comparison to the levels actually stored by the
sender, against any smaller opening share on the same reports. -/
theorem sender_first_fill_tradeoff [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (w : World H R) (n : ℕ) (a : ℝ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    let win := decisionStats p s t
    let best := chooseBayesErm cfg p t.edges t.lastTarget win
    let score := evalBayesErmScore cfg p
      (fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r)) t.lastTarget
    let b := probeRenewal cfg p t.edges
    let x := (refineLevels cfg p a [] best best score).1
    let y := fun r => assocGet t.levels r 0
    let saved := max 0 (bufferCost cfg p [] x) - max 0 (bufferCost cfg p [] y)
    s.levels = [] → committed s t = true → openingShare cfg p a ≤ openingShare cfg p b →
      0 ≤ saved ∧ openingShare cfg p a * saved ≤ score y - score x ∧
      score y - score x ≤ openingShare cfg p b * saved := by
  intro cfg p s t win best score b x y saved hfirst hc hab
  have hy : y = chooseLevelsHyst cfg p t.edges t.lastTarget win s.levels :=
    sender_commit_eq dep la c kn w n hc
  dsimp only [saved]
  rw [hy,hfirst]
  exact first_fill_tradeoff cfg p a b best score hab

/-- A longer reference interval never discounts the initial price
more heavily. This also covers missing, duplicate and stale replies. -/
theorem probeRenewalAt_mono [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (edges : List (H × AlgEdgeEst ℝ))
    {d a b : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (hab : a ≤ b) :
    probeRenewalAt cfg d a edges ≤ probeRenewalAt cfg d b edges := by
  unfold probeRenewalAt
  cases speakerEdgesKnown cfg edges
  · exact le_rfl
  let step := fun (t : ℝ) (e : H × AlgEdgeEst ℝ) => max t e.2.minRtt
  have hfold (l : List (H × AlgEdgeEst ℝ)) (t : ℝ) :
      t ≤ l.foldl step t ∧ l.foldl step (max b t) = max b (l.foldl step t) := by
    induction l generalizing t with
    | nil => exact ⟨le_rfl, rfl⟩
    | cons e l ih =>
      obtain ⟨hl,he⟩ := ih (step t e)
      refine ⟨(le_max_left ..).trans hl, ?_⟩
      rw [List.foldl_cons, List.foldl_cons, ← he]
      exact congrArg (l.foldl step) (max_assoc b t e.2.minRtt)
  obtain ⟨hslow,he⟩ := hfold edges a
  rw [max_eq_left hab] at he
  have hr : 0 ≤ renewalShare d := by
    change 0 ≤ 1 - Real.exp (-((pathRenewalRate : ℝ) * d))
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg pathRenewalRate_nonneg hd)))
  change renewalShare d * (a / edges.foldl step a) ≤ renewalShare d * (b / edges.foldl step b)
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ hr
  have ht := ha.trans_le hslow
  rw [div_le_div_iff₀ ht (ht.trans_le (le_max_right ..))]
  rcases le_total b (edges.foldl step a) with h | h
  · rw [max_eq_right h]
    exact mul_le_mul_of_nonneg_right hab ht.le
  · rw [max_eq_left h, mul_comm a]
    exact mul_le_mul_of_nonneg_left hslow (ha.le.trans hab)

/-- The nominal probe price gives exactly the same command and credit
when a capture block or the remaining smooth range is short enough,
or the carrying and traversal terms already dominate renewal. -/
theorem opening_eq_nominal [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (best : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ)
    (hd : 0 ≤ p.knobs.ermRoundDur)
    (h : min cfg.blockDur (discountRoom p) ≤ baseRttK 0 0 0 ∨
      renewalShare p.knobs.ermRoundDur ≤ startupShare cfg p) :
    refineLevels cfg p (probeRenewal cfg p edges) [] best best score =
      refineLevels cfg p (probeRenewalAt cfg p.knobs.ermRoundDur (baseRttK 0 0 0) edges)
        [] best best score := by
  rcases h with h | h
  · have he : probeReference cfg p = baseRttK 0 0 0 := max_eq_left h
    rw [probeRenewal, he]
  have hm : 0 < baseRttK (0 : ℝ) 0 0 := Real.exp_pos _
  have hprice : probeRenewal cfg p edges ≤ startupShare cfg p :=
    (probeRenewal_le cfg p edges).trans (max_le (startupShare_bounds cfg p).1 h)
  have hnom := (probeRenewalAt_mono cfg edges hd hm
    (show baseRttK 0 0 0 ≤ probeReference cfg p from le_max_left ..)).trans hprice
  apply same_opening
  unfold openingShare
  exact (max_eq_left ((min_le_right ..).trans hprice)).trans
    (max_eq_left ((min_le_right ..).trans hnom)).symm

/-- The executable bound on total opening delay decreases weakly
with the price. When a slope first turns positive its grid point
can be ignored, since the horizon remains available. -/
theorem senderOpeningLimit_le_of_price [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (s t : AlgState H R ℝ)
    {reference : ℝ} (href : 0 < reference)
    (hle : reference ≤ probeReference (AlgConfig.ofDeployment dep)
      (tightParamsOfDeployment dep la c kn)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let q := fun r => speakerMissFactor cfg p t.edges t.lastTarget r (decisionStats p s t r)
    let a := probeRenewalAt cfg kn.ermRoundDur reference t.edges
    senderOpeningLimit cfg p s t ≤ openingLimit cfg p a t.lastTarget q := by
  intro cfg p q a
  let b := probeRenewal cfg p t.edges
  have hab : a ≤ b := probeRenewalAt_mono cfg t.edges hk.ermRoundDur_pos.le href hle
  have hm : 0 ≤ p.weights.missed * cfg.rate := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hp : 0 ≤ gridPenalty cfg p := add_nonneg hm
    (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  let g := max 1 p.knobs.latGrid
  let cost := openingLimitAt cfg p a t.lastTarget q
  obtain ⟨hj,he,_⟩ := cheapestCap_spec g cost
  let j := (cheapestCap g cost).1
  let L := gridPoint g p.knobs.maxLat j
  let slope := fun x => openingSlope cfg p x t.lastTarget L
  have hs : slope a ≤ slope b := add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (max_le_max le_rfl (min_le_min le_rfl hab)) (div_nonneg hm hk.ermRoundDur_pos.le)) le_rfl) le_rfl
  change openingLimit cfg p b t.lastTarget q ≤ (cheapestCap g cost).2
  rw [he]
  change _ ≤ openingLimitAt cfg p a t.lastTarget q j
  unfold openingLimitAt
  dsimp only
  split
  next ha =>
    have hpos : 0 < slope a := of_decide_eq_true ha
    refine ((cheapestCap_spec g (openingLimitAt cfg p b t.lastTarget q)).2.2 j hj).trans ?_
    unfold openingLimitAt
    dsimp only
    have hb : AlgScalar.lt s0 (slope b) = true := decide_eq_true (hpos.trans_le hs)
    rw [ite_eq_left hb, foldl_sum_finRange]
    change (R : ℝ) * L + gridPenalty cfg p *
      (∑ r, ((q r).getD j 1 - (q r).getD g 1)) / slope b ≤ _
    refine add_le_add le_rfl (div_le_div_of_nonneg_left
      (mul_nonneg hp (Finset.sum_nonneg fun r _ => sub_nonneg.mpr ?_)) hpos hs)
    dsimp only [q]
    exact speakerMissFactor_antitone cfg p t.edges t.lastTarget r _ hk.maxLat_pos hj (le_refl g)
  exact FirstFill.openingLimit_le cfg p b t.lastTarget q

/-- Compare two prices on the same first reports. Charge the entire
nominal fill, including the part left unpaid by the decision price.
Both entries vanish at every event except the first commitment. -/
def openingForecastCosts [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (w : World H R) (n : ℕ) : ℝ × ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  if s.levels.isEmpty && committed s t then
    let win := decisionStats p s t
    let best := chooseBayesErm cfg p t.edges t.lastTarget win
    let score := evalBayesErmScore cfg p
      (fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r)) t.lastTarget
    let a := probeRenewalAt cfg kn.ermRoundDur (baseRttK 0 0 0) t.edges
    let x := (refineLevels cfg p a [] best best score).1
    let y := fun r => assocGet t.levels r 0
    let cost := fun lv => score lv + max 0 (bufferCost cfg p [] lv)
    (cost y, cost x)
  else (0, 0)

theorem openingForecastCosts_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (w : World H R) (n : ℕ) :
    (openingForecastCosts dep la c kn w n).1 ≤ (openingForecastCosts dep la c kn w n).2 := by
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let t := senderAt dep la c kn w (n+1)
  let a := probeRenewalAt cfg kn.ermRoundDur (baseRttK 0 0 0) t.edges
  let b := probeRenewal cfg p t.edges
  have hab : a ≤ b := probeRenewalAt_mono cfg t.edges hk.ermRoundDur_pos.le
    (show 0 < baseRttK (0 : ℝ) 0 0 from Real.exp_pos _) (le_max_left ..)
  dsimp only [openingForecastCosts]
  split
  next h =>
    obtain ⟨hi,hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hs,_,hu⟩ := sender_first_fill_tradeoff dep la c kn w n a
      (List.isEmpty_iff.mp hi) hc (max_le_max le_rfl (min_le_min le_rfl hab))
    have hle := hu.trans (mul_le_of_le_one_left hs (openingShare_bounds cfg p b).2)
    have add_cost {x y u v : ℝ} (h : y - x ≤ u - v) : y + v ≤ x + u := by
      linarith only [h]
    exact add_cost hle
  exact le_rfl

/-- The increased opening price cannot worsen forecast cost plus
full nominal fill over any prefix of the unified prior. This uses
the sender's actual observations. Realized misses can still rise. -/
theorem unified_openingForecastCosts_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (N : UnifiedSpace H R → ℕ) :
    let cost := fun ω => openingForecastCosts dep la c kn (unifiedWorld dep ω)
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (cost ω n).1) ∂unifiedMeasure) ≤
      ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (cost ω n).2) ∂unifiedMeasure := by
  intro cost
  exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
    (Finset.sum_le_sum fun n _ => openingForecastCosts_le dep la c hk (unifiedWorld dep ω) n)

open ProbabilityTheory
open Unisono.Solutions.Adaptive.Unified (lintegral_exp_of_hasLaw_gaussian hasLaw_hyperCoord_fp)

section TargetLaw

variable [population : WorldPrior ℝ]

omit [DecidableEq H] in
/-- All target moments use the active regime at time t. Switching can occur
arbitrarily often before t. The expectation integrates the full world. -/
theorem lintegral_targetLatency_pow (t : Time) (n : ℕ) :
    (∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal
      (PathSample.targetLatencyAt (extractHyper ω.1) t ^ n) ∂unifiedMeasure) =
    ENNReal.ofReal (Real.exp ((n : ℝ) * Real.log population.target.median + (n * population.target.logSd) ^ 2 / 2)) := by
  exact Unisono.Solutions.Adaptive.Unified.targetMoment_at
    (τ := fun _ => t) measurable_const (fun _ _ _ _ _ => rfl) n

/-- The reference used in the sender's actual price is the length-weighted
mean of the target law, clipped to the available horizon. This is a pricing
identity. The realized excess delay can have a different distribution. -/
theorem carryReference_eq_target_ratio (H : Type) (R : ℕ) (t horizon : ℝ) :
    carryReference horizon = min horizon
      ((∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.targetLatencyAt (extractHyper ω.1) t ^ 2) ∂unifiedMeasure).toReal /
       (∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.targetLatencyAt (extractHyper ω.1) t ^ 1) ∂unifiedMeasure).toReal) := by
  rw [lintegral_targetLatency_pow, lintegral_targetLatency_pow,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_sub]
  change min horizon (Real.exp (Real.log population.target.median +
    population.target.logSd * ((((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * population.target.logSd))) = _
  congr 2
  norm_num
  ring

end TargetLaw

omit [DecidableEq H] in
private theorem switch_component (law : Unisono.Spec.Scale ℝ) (z : HyperSpace H R → ℝ)
    (hm : Measurable z) (hz : HasLaw z (gaussianReal 0 1) hyperMeasure) :
    let rate := fun ω : UnifiedSpace H R => PathSample.logNorm (Real.log law.median) law.logSd (z ω.1)
    Measurable rate ∧ (∀ ω, 0 ≤ rate ω) ∧
    ∫⁻ ω, ENNReal.ofReal (rate ω) ∂unifiedMeasure =
      ENNReal.ofReal (Real.exp (Real.log law.median + law.logSd * (law.logSd / (sQ 2 1 : ℝ)))) := by
  intro rate
  have hr : Measurable rate :=
    (measurable_const.add (measurable_const.mul (hm.comp measurable_fst))).exp
  refine ⟨hr, fun _ => (Real.exp_pos _).le, ?_⟩
  rw [unifiedMeasure, lintegral_prod _ hr.ennreal_ofReal.aemeasurable]
  simp only [rate,lintegral_const,measure_univ,mul_one,PathSample.logNorm]
  simp_rw [Real.exp_add (Real.log _), ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul _ (by fun_prop),lintegral_exp_of_hasLaw_gaussian hz]
  rw [show (sQ 2 1 : ℝ) = 2 by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num]
  rw [sq, mul_div_assoc]

omit [DecidableEq H] in
private theorem add_switch_means {f g : UnifiedSpace H R → ℝ} {a b : ℝ}
    (hf : Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧
      ∫⁻ ω, ENNReal.ofReal (f ω) ∂unifiedMeasure = ENNReal.ofReal a)
    (hg : Measurable g ∧ (∀ ω, 0 ≤ g ω) ∧
      ∫⁻ ω, ENNReal.ofReal (g ω) ∂unifiedMeasure = ENNReal.ofReal b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Measurable (fun ω => f ω + g ω) ∧ (∀ ω, 0 ≤ f ω + g ω) ∧
      ∫⁻ ω, ENNReal.ofReal (f ω + g ω) ∂unifiedMeasure = ENNReal.ofReal (a+b) := by
  refine ⟨hf.1.add hg.1,fun ω => add_nonneg (hf.2.1 ω) (hg.2.1 ω),?_⟩
  simp_rw [ENNReal.ofReal_add (hf.2.1 _) (hg.2.1 _)]
  rw [lintegral_add_left hf.1.ennreal_ofReal, hf.2.2, hg.2.2, ENNReal.ofReal_add ha hb]

omit [DecidableEq H] in
/-- The scalar in the opening price is the mean of the sum of the
four forward-path switch intensities. The mean is taken before any
probe or packet observations, and does not condition on steady links. -/
theorem pathRenewalRate_eq [population : WorldPrior ℝ] (i j : H) :
    ∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal (
      (PathSample.hostSwRate (extractHyper ω.1) i + PathSample.hostSwRate (extractHyper ω.1) j) +
      (PathSample.linkSwRate (extractHyper ω.1) i j + PathSample.chSwRate (extractHyper ω.1)))
      ∂unifiedMeasure = ENNReal.ofReal (pathRenewalRate : ℝ) := by
  have a := switch_component population.hostSwitchRate (fun θ : HyperSpace H R => (θ (.swHostRateG i) : ℝ))
    (measurable_pi_apply _) (hasLaw_hyperCoord_fp (.swHostRateG i))
  have b := switch_component population.hostSwitchRate (fun θ : HyperSpace H R => (θ (.swHostRateG j) : ℝ))
    (measurable_pi_apply _) (hasLaw_hyperCoord_fp (.swHostRateG j))
  have l := switch_component population.linkSwitchRate (fun θ : HyperSpace H R => (θ (.swLinkRateG i j) : ℝ))
    (measurable_pi_apply _) (hasLaw_hyperCoord_fp (.swLinkRateG i j))
  have d := switch_component population.channelSwitchRate (fun θ : HyperSpace H R => (θ (.swChannelRateG) : ℝ))
    (measurable_pi_apply _) (hasLaw_hyperCoord_fp (.swChannelRateG))
  have h : 0 ≤ (swRateHostK (sDiv population.hostSwitchRate.logSd (sQ 2 1)) : ℝ) := (Real.exp_pos _).le
  have hl : 0 ≤ (swRateLinkK (sDiv population.linkSwitchRate.logSd (sQ 2 1)) : ℝ) := (Real.exp_pos _).le
  have hd : 0 ≤ (swRateChannelK (sDiv population.channelSwitchRate.logSd (sQ 2 1)) : ℝ) := (Real.exp_pos _).le
  exact (add_switch_means (add_switch_means a b h h) (add_switch_means l d hl hd)
    (add_nonneg h h) (add_nonneg hl hd)).2.2

end Opening

namespace Revisions

/-- The unique startup opportunity is indexed by the first capture
outside cooldown. A handover advances capCount even for a lost block. -/
private def reviewed (cfg : AlgConfig H R ℝ) (kn : TightKnobs ℝ) (b : ℕ) : ℕ :=
  if levelSwitchCooldown cfg kn ≤ (b - 1) * cfg.capBlock then 1 else 0

omit [DecidableEq H] in
private theorem reviewed_mono (cfg : AlgConfig H R ℝ) (kn : TightKnobs ℝ) :
    Monotone (reviewed cfg kn) := by
  intro b d h
  unfold reviewed
  have hle := Nat.mul_le_mul_right cfg.capBlock (Nat.sub_le_sub_right h 1)
  split_ifs <;> omega

omit [DecidableEq H] in
private theorem reviewed_step (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s : AlgState H R ℝ) (h : firstReview cfg p s = true) :
    reviewed cfg p.knobs s.capCount < reviewed cfg p.knobs (s.capCount + 1) := by
  have hb := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  unfold reviewed
  rw [ite_eq_right (not_le.mpr hb.1), Nat.add_sub_cancel, ite_eq_left hb.2]
  exact Nat.zero_lt_one

/-- The guard on the operation that actually writes the switch frame. -/
private theorem update_frame [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s : AlgState H R ℝ) (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (hist : List (List (Fin R × AlgSpeakerStats ℝ))) :
    let u := updateSenderLevels cfg p s edges tgt hist
    revised s.levels u.2.1 = true →
      u.2.2 = s.capCount * cfg.capBlock ∧ s.levels.isEmpty ≠ true := by
  dsimp only [updateSenderLevels]
  split_ifs with hi hc
  · simp only [revised, hi, Bool.not_true, Bool.false_and, Bool.false_eq_true, false_implies]
  · exact fun _ => ⟨rfl,hi⟩
  simp only [revised, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, false_implies]

private structure Step (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (target : ℕ → Option ℝ)
    (s t : AlgState H R ℝ) : Prop where
  cap : s.capCount ≤ t.capCount ∧ t.capCount ≤ s.capCount + 1
  epoch : t.epochCap = s.epochCap ∨ t.epochCap = s.capCount
  last : (t.capCount = s.capCount ∧ t.lastTarget = s.lastTarget ∧
          (s.capCount = 0 → t.levels = s.levels)) ∨
    (t.capCount = s.capCount + 1 ∧ t.lastTarget = (target s.capCount).getD s.lastTarget)
  cause : revised s.levels t.levels = true →
    t.switchFrame = s.capCount * cfg.capBlock ∧
    (t.lastTarget ≠ s.lastTarget ∨
      reviewed cfg p.knobs s.capCount < reviewed cfg p.knobs t.capCount ∨
      (t.epochCap = s.capCount ∧
        p.knobs.ermRoundDur ≤ ((s.capCount - s.epochCap : ℕ) : ℝ) * cfg.blockDur))

omit [DecidableEq H] in
private theorem idle (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (target : ℕ → Option ℝ)
    (s t : AlgState H R ℝ) (hc : t.capCount = s.capCount) (he : t.epochCap = s.epochCap)
    (ht : t.lastTarget = s.lastTarget) (hl : t.levels = s.levels) :
    Step cfg p target s t := by
  refine ⟨by rw [hc]; exact ⟨le_rfl, Nat.le_succ _⟩, Or.inl he,
    Or.inl ⟨hc,ht,fun _ => hl⟩, ?_⟩
  simp only [hl, revised, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, false_implies]

private theorem timer [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (target : ℕ → Option ℝ)
    (s : AlgState H R ℝ) (now : ℝ) :
    Step cfg p target s (stepHost cfg p cfg.sender s ⟨now,.timer⟩).1 := by
  dsimp only [stepHost,stepTimer]
  simp only [↓reduceIte]
  split_ifs with h
  · have hpos : 0 < s.capCount - s.epochCap := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    refine ⟨⟨le_rfl,Nat.le_succ _⟩, Or.inr rfl,
      Or.inl ⟨rfl,rfl,fun hzero => (by omega : False).elim⟩, fun hr => ?_⟩
    exact ⟨(update_frame cfg p s _ _ _ hr).1, Or.inr (Or.inr ⟨rfl,
      of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩)⟩
  · exact idle cfg p target s _ rfl rfl rfl rfl

private theorem other [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (target : ℕ → Option ℝ)
    (s : AlgState H R ℝ) (ev : AlgEvent H R ℝ)
    (hc : (stepHost cfg p cfg.sender s ev).1.capCount = s.capCount) :
    Step cfg p target s (stepHost cfg p cfg.sender s ev).1 := by
  obtain ⟨now,obs⟩ := ev
  cases obs with
  | handed frames rep => exact (Nat.succ_ne_self _ hc).elim
  | asked => exact idle cfg p target s _ rfl rfl rfl rfl
  | timer => exact timer cfg p target s now
  | received origin msg brought stamp =>
    cases msg with
    | ping =>
      dsimp only [stepHost,stepReceived]
      split_ifs <;> exact idle cfg p target s _ rfl rfl rfl rfl
    | audio | sync | feedback =>
      simp only [stepHost,stepReceived, ↓reduceIte, decide_true, Bool.true_or]
      exact idle cfg p target s _ rfl rfl rfl rfl
    | pong =>
      dsimp only [stepHost,stepReceived]
      simp only [↓reduceIte]
      split
      next e he =>
        split
        next h =>
          have hp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2)
          have hpos : 0 < s.capCount := of_decide_eq_true hp.1
          have hempty : s.levels.isEmpty = true := (Bool.and_eq_true_iff.mp hp.2).1
          refine ⟨⟨le_rfl,Nat.le_succ _⟩, Or.inl rfl,
            Or.inl ⟨rfl,rfl,fun hz => (hpos.ne' hz).elim⟩, fun hr => ?_⟩
          simp only [revised,hempty,Bool.not_true,Bool.false_and,Bool.false_eq_true] at hr
        · exact idle cfg p target s _ rfl rfl rfl rfl
      · exact idle cfg p target s _ rfl rfl rfl rfl

private theorem target_or_review (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s : AlgState H R ℝ) (t : ℝ) (hm : 0 < p.knobs.maxLat)
    (hne : s.levels.isEmpty ≠ true) (h : handoverDecision cfg p s t = true) :
    t ≠ s.lastTarget ∨ reviewed cfg p.knobs s.capCount <
      reviewed cfg p.knobs (s.capCount + 1) := by
  unfold handoverDecision at h
  rw [ite_eq_right hne] at h
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with hr | ht
  · exact Or.inr (reviewed_step cfg p s hr)
  left
  have hl : gridPoint p.knobs.latGrid p.knobs.maxLat 1 < |t - s.lastTarget| :=
    of_decide_eq_true ht
  intro he
  rw [he, sub_self, abs_zero] at hl
  exact (not_lt.mpr (mul_nonneg hm.le (mul_self_nonneg _))) hl

private theorem handed [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (target : ℕ → Option ℝ)
    (s : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ)
    (hm : 0 < p.knobs.maxLat)
    (hf : frames.head?.map Prod.snd = target s.capCount) :
    Step cfg p target s (stepHost cfg p cfg.sender s ⟨now,.handed frames rep⟩).1 := by
  let t := (frames.head?.map Prod.snd).getD s.lastTarget
  have ht : t = (target s.capCount).getD s.lastTarget := by rw [← hf]
  refine ⟨⟨Nat.le_succ _,le_rfl⟩,Or.inl rfl,Or.inr ⟨rfl,ht⟩,?_⟩
  dsimp only [stepHost,stepHanded]
  simp only [decide_true,Bool.true_and]
  split
  next h =>
    intro hr
    have hu := update_frame cfg p s s.edges t _ hr
    exact ⟨hu.1, (target_or_review cfg p s t hm hu.2 h).imp_right Or.inl⟩
  · simp only [revised, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, false_implies]

variable (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (ω : UnifiedSpace H R)

private def blockTarget [population : WorldPrior ℝ] [TimingSupport population] (b : ℕ) : ℝ :=
  (unifiedWorld dep ω).target (b * (AlgConfig.ofDeployment dep).capBlock)

private def observedTarget [population : WorldPrior ℝ] [TimingSupport population] (b : ℕ) : Option ℝ :=
  if (unifiedWorld dep ω).source.kept b then some (blockTarget dep ω b) else none

include hk in
private theorem sender [population : WorldPrior ℝ] [TimingSupport population] (n : ℕ) :
    let w := unifiedWorld dep ω
    Step (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
      (observedTarget dep ω) (senderAt dep la c kn w n) (senderAt dep la c kn w (n+1)) := by
  intro w
  let σ := unifiedTightSolution dep la c kn
  let s := senderAt dep la c kn w n
  have hc : s.capCount = (σ.states w la n).handedNext :=
    (freshAudioLogInv_run dep la c kn ω la n).1
  rcases handedNext_succ σ w la n with hs | ⟨he,_⟩
  · have hcap : (senderAt dep la c kn w (n+1)).capCount = s.capCount :=
      (freshAudioLogInv_run dep la c kn ω la (n+1)).1.trans (hs.trans hc.symm)
    obtain ⟨h,obs,hv,_⟩ := states_succ_cases σ w la n
    unfold senderAt tightHostStateAt at hcap ⊢
    rw [hv] at hcap ⊢
    by_cases hh : dep.sender = h
    · subst h
      rw [Function.update_self, List.map_append, List.map_singleton, runTightHost_concat] at hcap ⊢
      exact other _ _ _ s _ hcap
    rw [Function.update_of_ne hh]
    exact idle _ _ _ s s rfl rfl rfl rfl
  let b := (σ.states w la n).handedNext
  let frames := (w.source.brings b).map fun i => (i,w.target i)
  let obs : Observation H R (AlgMsg H R ℝ × CodedSend) := .handed frames (w.source.reported b)
  have hv : (σ.states w la (n+1)).views dep.sender = (σ.states w la n).views dep.sender ++
      [⟨(w.clock dep.sender).read (w.source.handed b),obs⟩] := by
    rw [CodedSolution.states,CodedState.step,he]
    change ((σ.states w la n).handle σ w la dep.sender (w.source.handed b) obs).views _ = _
    rw [handle_views_eq, Function.update_self]
  unfold senderAt tightHostStateAt
  rw [hv, List.map_append, List.map_singleton, runTightHost_concat]
  refine handed _ _ _ s _ frames (w.source.reported b) hk.maxLat_pos ?_
  unfold frames observedTarget blockTarget
  rw [hc, List.head?_map]
  change _ = if w.source.kept b then some (w.target (b * (AlgConfig.ofDeployment dep).capBlock)) else none
  cases hb : w.source.kept b with
  | false => rw [CaptureDevice.brings_of_not_kept hb]; rfl
  | true =>
    rw [CaptureDevice.brings_of_kept hb, w.source.head?_block, capBlock_eq]
    rfl

include hk in
/-- Before the first handover there is no schedule. After any kept
handover the target is exact until the next handover, including across
arbitrary timer events and probe replies. -/
theorem sender_target_cases [population : WorldPrior ℝ] [TimingSupport population] (n : ℕ) :
    let w := unifiedWorld dep ω
    let s := senderAt dep la c kn w n
    (s.capCount = 0 ∧ s.levels = []) ∨
      ∃ b, s.capCount = b+1 ∧ (w.source.kept b = false ∨
        s.lastTarget = w.target (b * (AlgConfig.ofDeployment dep).capBlock)) := by
  let w := unifiedWorld dep ω
  let s := senderAt dep la c kn w
  induction n with
  | zero =>
    have hi : s 0 = AlgState.init kn.latGrid := by
      simp [s,senderAt,tightHostStateAt,CodedSolution.states,CodedState.start,State.start,
        runTightHost]; rfl
    exact Or.inl ⟨congrArg AlgState.capCount hi,congrArg AlgState.levels hi⟩
  | succ n ih =>
    rcases (sender dep la c hk ω n).last with ⟨hc,ht,hl⟩ | ⟨hc,ht⟩
    · rcases ih with ⟨hz,he⟩ | ⟨b,hb,h⟩
      · exact Or.inl ⟨hc.trans hz,(hl hz).trans he⟩
      · exact Or.inr ⟨b,hc.trans hb,h.imp_right ht.trans⟩
    · refine Or.inr ⟨(s n).capCount,hc,?_⟩
      cases hb : w.source.kept (s n).capCount with
      | false => exact Or.inl rfl
      | true =>
        have he : observedTarget dep ω (s n).capCount = some (blockTarget dep ω (s n).capCount) :=
          ite_eq_left hb
        exact Or.inr (ht.trans (congrArg (fun v => v.getD (s n).lastTarget) he))

include hk in
/-- Every commitment is associated with an actual handover. Unless the
device overwrote its latest block, the levels are exactly those obtained
by pricing the real source target on the sender's own reports. -/
theorem sender_commit_source [population : WorldPrior ℝ] [TimingSupport population] (n : ℕ) :
    let w := unifiedWorld dep ω
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    committed s t = true →
      ∃ b, t.capCount = b+1 ∧ (w.source.kept b = false ∨
        (t.lastTarget = w.target (b * cfg.capBlock) ∧
          (fun r => assocGet t.levels r 0) = chooseLevelsHyst cfg p t.edges
            (w.target (b * cfg.capBlock)) (decisionStats p s t) s.levels)) := by
  intro w s t cfg p h
  rcases sender_target_cases dep la c hk ω (n+1) with ⟨_,he⟩ | ⟨b,hb,hl⟩
  · change t.levels = [] at he
    simp only [committed,he,List.isEmpty_nil,Bool.not_true,Bool.false_and,
      Bool.false_eq_true] at h
  refine ⟨b,hb,hl.imp_right fun ht => ⟨ht,?_⟩⟩
  change t.lastTarget = w.target (b * cfg.capBlock) at ht
  rw [← ht]
  exact sender_commit_eq dep la c kn w n h

/-- Count distinct most-recent block indices with a mispriced target.
Multiple commitments between two handovers count at most once. -/
def staleTargetBlocks [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (N : ℕ) : Finset ℕ := by
  classical
  let w := unifiedWorld dep ω
  let s := senderAt dep la c kn w
  exact (Finset.range N).filter fun b => ∃ n, committed (s n) (s (n+1)) = true ∧
    (s (n+1)).capCount - 1 = b ∧ (s (n+1)).lastTarget ≠ w.target (b * (AlgConfig.ofDeployment dep).capBlock)

include hk in
/-- The full-prior block count is covered by the existing capture-overrun
term. This does not bound how long the command stays in effect. -/
theorem unified_staleTargetBlocks_le [population : WorldPrior ℝ] [TimingSupport population] (N : ℕ) :
    (∫⁻ x, ((staleTargetBlocks dep la c x kn N).card : ℝ≥0∞) ∂unifiedMeasure) ≤
      ∫⁻ x, (((Finset.range N).filter fun b =>
        (unifiedWorld dep x).source.kept b = false).card : ℝ≥0∞) ∂unifiedMeasure := by
  classical
  refine lintegral_mono fun x => Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro b hb
  obtain ⟨hr,n,hc,hb',hne⟩ := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨hr,?_⟩
  obtain ⟨k,hk',hl⟩ := sender_commit_source dep la c hk x n hc
  rw [hk',Nat.add_sub_cancel] at hb'
  subst b
  exact hl.resolve_right fun ht => hne ht.1

private def blockTime [population : WorldPrior ℝ] [TimingSupport population] (b : ℕ) : ℝ :=
  (unifiedWorld dep ω).source.capture (b * (AlgConfig.ofDeployment dep).capBlock)

private def switches [WorldPrior ℝ] (t : ℝ) : ℕ :=
  (PathSample.targetRegime (extractHyper ω.1) t -
    PathSample.targetRegime (extractHyper ω.1) 0).toNat

omit [DecidableEq H] in
private theorem regime_mono [WorldPrior ℝ] :
    Monotone (PathSample.targetRegime (extractHyper ω.1)) :=
  regimeIdx_mono (extractRegular ω.1 ω.2).swTarget_mono (PathSample.logNorm_pos _ _ _).le

omit [DecidableEq H] in
private theorem switches_mono [WorldPrior ℝ] : Monotone (switches ω) :=
  fun _ _ h => Int.toNat_le_toNat (sub_le_sub (regime_mono ω h) le_rfl)

private theorem time_zero [population : WorldPrior ℝ] [TimingSupport population] : blockTime dep ω 0 = 0 := by
  unfold blockTime
  rw [zero_mul]
  change PathSample.captureAt (extractHyper ω.1) (extractDyn ω.2) dep 0 = 0
  unfold PathSample.captureAt
  rw [Nat.cast_zero,zero_div,devTimeOf_zero _ _ (extractRegular ω.1 ω.2)]

private theorem time_mono [population : WorldPrior ℝ] [TimingSupport population] : Monotone (blockTime dep ω) := by
  intro a b h
  have hv := unifiedWorld_capture_sub_bounds dep ω
    (Nat.mul_le_mul_right (AlgConfig.ofDeployment dep).capBlock h)
  exact sub_nonneg.mp ((mul_nonneg (Real.exp_pos _).le
    (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.mul_le_mul_right _ h)))
      dep.rate_pos.le)).trans hv.1)

private theorem equal_target [population : WorldPrior ℝ] [TimingSupport population] {a b : ℕ}
    (h : switches ω (blockTime dep ω a) = switches ω (blockTime dep ω b)) :
    blockTarget dep ω a = blockTarget dep ω b := by
  let m := PathSample.targetRegime (extractHyper ω.1)
  have hn (n : ℕ) : m 0 ≤ m (blockTime dep ω n) :=
    regime_mono ω ((time_zero dep ω).symm.le.trans (time_mono dep ω (Nat.zero_le n)))
  have ha := hn a
  have hb := hn b
  change (m (blockTime dep ω a) - m 0).toNat = (m (blockTime dep ω b) - m 0).toNat at h
  have he : m (blockTime dep ω a) = m (blockTime dep ω b) := by omega
  change PathSample.targetLatencyAt (extractHyper ω.1) (blockTime dep ω a) =
    PathSample.targetLatencyAt (extractHyper ω.1) (blockTime dep ω b)
  unfold PathSample.targetLatencyAt
  unfold m at he
  rw [he]

/-- The extra unit records whether the sender already knows the target
of the next capture. A lost block preserves the sender's old value.
A change learned late still consumes a unit, even without a switch in
that particular capture interval. -/
private def targetCount [population : WorldPrior ℝ] [TimingSupport population] (s : AlgState H R ℝ) : ℕ :=
  switches ω (blockTime dep ω s.capCount) +
    if s.lastTarget = blockTarget dep ω s.capCount then 1 else 0

private theorem target_count_step [population : WorldPrior ℝ] [TimingSupport population] (s t : AlgState H R ℝ)
    (hc : s.capCount ≤ t.capCount)
    (hl : t.lastTarget = s.lastTarget ∨ t.lastTarget = blockTarget dep ω s.capCount) :
    targetCount dep ω s ≤ targetCount dep ω t ∧
      (t.lastTarget ≠ s.lastTarget → targetCount dep ω s < targetCount dep ω t) := by
  have h := switches_mono ω (time_mono dep ω hc)
  unfold targetCount
  rcases h.eq_or_lt with he | ht
  · rw [he, ← equal_target dep ω he]
    rcases hl with hl | hl
    · rw [hl]
      simp only [ne_eq,not_true_eq_false,false_implies,le_refl,and_self]
    rw [hl, ite_eq_left rfl]
    split
    · next hs => simp only [hs, ne_eq, not_true_eq_false, false_implies, le_refl, and_self]
    · simp
  rcases hl with hl | hl
  · refine ⟨?_,fun hn => (hn hl).elim⟩
    split_ifs <;> omega
  refine ⟨by split_ifs <;> omega, fun hn => ?_⟩
  rw [ite_eq_right (show s.lastTarget ≠ blockTarget dep ω s.capCount from
    fun he => hn (hl.trans he.symm))]
  split <;> omega

private def elapsed (cfg : AlgConfig H R ℝ) (s : AlgState H R ℝ) : ℝ :=
  ((min s.epochCap s.capCount : ℕ) : ℝ) * cfg.blockDur

omit [DecidableEq H] in
private theorem elapsed_step (cfg : AlgConfig H R ℝ) (s t : AlgState H R ℝ)
    (hb : 0 ≤ cfg.blockDur) (hc : s.capCount ≤ t.capCount)
    (he : t.epochCap = s.epochCap ∨ t.epochCap = s.capCount) :
    elapsed cfg s ≤ elapsed cfg t ∧ (t.epochCap = s.capCount →
      elapsed cfg t = elapsed cfg s + ((s.capCount - s.epochCap : ℕ) : ℝ) * cfg.blockDur) := by
  unfold elapsed
  constructor
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hb
  intro ht
  rw [← add_mul, ← Nat.cast_add]
  congr 2
  omega

private def potential [population : WorldPrior ℝ] [TimingSupport population] (settings : TightKnobs ℝ) (s : AlgState H R ℝ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  elapsed cfg s / settings.ermRoundDur + reviewed cfg settings s.capCount + targetCount dep ω s

omit [DecidableEq H] in
private theorem duration_nonneg : 0 ≤ (AlgConfig.ofDeployment dep).blockDur :=
  div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le

include hk in
private theorem potential_step [population : WorldPrior ℝ] [TimingSupport population] (n : ℕ) :
    let s := senderAt dep la c kn (unifiedWorld dep ω)
    potential dep ω kn (s n) +
        ((revised (s n).levels (s (n+1)).levels).toNat : ℝ) ≤
      potential dep ω kn (s (n+1)) := by
  intro s
  have h := sender dep la c hk ω n
  have hlast : (s (n+1)).lastTarget = (s n).lastTarget ∨
      (s (n+1)).lastTarget = blockTarget dep ω (s n).capCount := by
    rcases h.last with ⟨_,hl,_⟩ | ⟨_,hl⟩
    · exact Or.inl hl
    rw [hl]
    unfold observedTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have ht := target_count_step dep ω (s n) (s (n+1)) h.cap.1 hlast
  let cfg := AlgConfig.ofDeployment dep
  have he := elapsed_step cfg (s n) (s (n+1)) (duration_nonneg dep) h.cap.1 h.epoch
  have hr := div_le_div_of_nonneg_right he.1 hk.ermRoundDur_pos.le
  have hx := Nat.cast_le (α := ℝ) |>.mpr (reviewed_mono cfg kn h.cap.1)
  have hy := Nat.cast_le (α := ℝ) |>.mpr ht.1
  unfold potential
  cases hv : revised (s n).levels (s (n+1)).levels with
  | false =>
    rw [Bool.toNat_false,Nat.cast_zero,add_zero]
    exact add_le_add (add_le_add hr hx) hy
  | true =>
    rw [Bool.toNat_true,Nat.cast_one]
    rcases (h.cause hv).2 with hl | hp | ⟨ha,hd⟩
    · have hy' := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt (ht.2 hl))
      rw [Nat.cast_succ] at hy'
      rw [add_assoc]
      exact add_le_add (add_le_add hr hx) hy'
    · have hx' : (reviewed cfg kn (s n).capCount : ℝ) + 1 ≤
          reviewed cfg kn (s (n+1)).capCount := by
        rw [← Nat.cast_succ]
        exact Nat.cast_le.mpr hp
      rw [add_right_comm,add_assoc _ _ (1 : ℝ)]
      exact add_le_add (add_le_add hr hx') hy
    · have h1 : elapsed cfg (s n) / kn.ermRoundDur + 1 ≤ elapsed cfg (s (n+1)) / kn.ermRoundDur := by
        rw [he.2 ha,add_div]
        exact add_le_add le_rfl ((one_le_div hk.ermRoundDur_pos).mpr hd)
      rw [add_right_comm,add_right_comm (elapsed _ _ / _)]
      exact add_le_add (add_le_add h1 hx) hy

/-- Time by which the next capture block must start. Only an upper
limit in true time is needed, so no independence from capture is assumed. -/
private def horizon (T : ℝ) : ℝ :=
  Real.exp maxClockLogRate * (T + (AlgConfig.ofDeployment dep).blockDur)

private theorem block_bounds [population : WorldPrior ℝ] [TimingSupport population] {T : ℝ} (ht : 0 ≤ T) {b : ℕ}
    (hb : b * (AlgConfig.ofDeployment dep).capBlock ≤
      ⌊T * dep.rate⌋₊ + (AlgConfig.ofDeployment dep).capBlock) :
    (b : ℝ) * (AlgConfig.ofDeployment dep).blockDur ≤ T + (AlgConfig.ofDeployment dep).blockDur ∧
    blockTime dep ω b ≤ horizon dep T := by
  let cfg := AlgConfig.ofDeployment dep
  have h : ((b * cfg.capBlock : ℕ) : ℝ) / dep.rate ≤ T + cfg.blockDur := by
    rw [div_le_iff₀ dep.rate_pos, add_mul]
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hb
    rw [Nat.cast_add] at hcast
    refine hcast.trans (add_le_add (Nat.floor_le (mul_nonneg ht dep.rate_pos.le)) ?_)
    change (cfg.capBlock : ℝ) ≤ (cfg.capBlock : ℝ) / dep.rate * dep.rate
    rw [div_mul_cancel₀ _ dep.rate_pos.ne']
  constructor
  · rw [Nat.cast_mul,mul_div_assoc] at h
    exact h
  have hv := (unifiedWorld_capture_sub_bounds dep ω
    (Nat.zero_le (b * cfg.capBlock))).2
  have hz : (unifiedWorld dep ω).source.capture 0 = 0 := by
    simpa only [blockTime,zero_mul] using time_zero dep ω
  rw [hz,Nat.cast_zero,sub_zero,sub_zero] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)

private def fixedCount (d T : ℝ) : ℝ :=
  (T + (AlgConfig.ofDeployment dep).blockDur) / d + 1 + 1

include hk in
private theorem potential_limit [population : WorldPrior ℝ] [TimingSupport population] {T : ℝ} (ht : 0 ≤ T) (s : AlgState H R ℝ)
    (hb : s.capCount * (AlgConfig.ofDeployment dep).capBlock ≤
      ⌊T * dep.rate⌋₊ + (AlgConfig.ofDeployment dep).capBlock) :
    potential dep ω kn s ≤
      switches ω (horizon dep T) + fixedCount dep kn.ermRoundDur T := by
  obtain ⟨hen,hend⟩ := block_bounds dep ω ht hb
  have h1 := div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
      (min_le_right s.epochCap s.capCount)) (duration_nonneg dep)).trans hen) hk.ermRoundDur_pos.le
  have h2 : (reviewed (AlgConfig.ofDeployment dep) kn s.capCount : ℝ) ≤ 1 := by
    unfold reviewed
    split <;> norm_num
  have h3 : (targetCount dep ω s : ℝ) ≤ (switches ω (horizon dep T) : ℝ) + 1 := by
    rw [← Nat.cast_succ]
    apply Nat.cast_le.mpr
    unfold targetCount
    have hm := switches_mono ω hend
    split <;> omega
  unfold potential elapsed fixedCount
  linarith only [h1,h2,h3]

include hk in
/-- Count revisions through the requested source frame, for any event
horizon. An arbitrarily long drain cannot earn extra revisions. -/
private theorem count_bound [population : WorldPrior ℝ] [TimingSupport population] {T : ℝ} (ht : 0 ≤ T) (N : ℕ) :
    let w := unifiedWorld dep ω
    (revisionCount dep la c w kn N ⌊T * dep.rate⌋₊ : ℝ) ≤
      switches ω (horizon dep T) + fixedCount dep kn.ermRoundDur T := by
  intro w
  let cfg := AlgConfig.ofDeployment dep
  let s := senderAt dep la c kn w
  let d := kn.ermRoundDur
  let f := ⌊T * dep.rate⌋₊
  let count := fun n => revisionCount dep la c w kn n f
  let bound := (switches ω (horizon dep T) : ℝ) + fixedCount dep d T
  suffices ∀ n, (count n : ℝ) ≤ potential dep ω kn (s n) ∧ (count n : ℝ) ≤ bound from
    (this N).2
  intro n
  induction n with
  | zero =>
    have hd : 0 < d := hk.ermRoundDur_pos
    have hc := duration_nonneg dep
    have hz : count 0 = 0 := Finset.sum_range_zero _
    rw [hz,Nat.cast_zero]
    unfold potential elapsed bound fixedCount
    constructor <;> positivity
  | succ n ih =>
    let changed := revised (s n).levels (s (n+1)).levels
    have hs : count (n+1) = count n +
        if (s (n+1)).switchFrame ≤ f then changed.toNat else 0 := Finset.sum_range_succ _ _
    have hp : (count n : ℝ) + changed.toNat ≤ potential dep ω kn (s (n+1)) :=
      (add_le_add ih.1 le_rfl).trans (potential_step dep la c hk ω n)
    rw [hs,Nat.cast_add]
    split
    next hf =>
      refine ⟨hp,?_⟩
      by_cases hv : changed = true
      · have h := sender dep la c hk ω n
        have hframe : (s n).capCount * cfg.capBlock ≤ f := (h.cause hv).1.ge.trans hf
        refine hp.trans (potential_limit dep hk ω ht _ ?_)
        exact (Nat.mul_le_mul_right _ h.cap.2).trans
          (by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right hframe _)
      rw [Bool.eq_false_iff.mpr hv,Bool.toNat_false,Nat.cast_zero,add_zero]
      exact ih.2
    · rw [Nat.cast_zero,add_zero]
      exact ⟨(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hp,ih.2⟩

omit [DecidableEq H] in
private theorem horizon_nonneg {T : ℝ} (ht : 0 ≤ T) : 0 ≤ horizon dep T :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg ht (duration_nonneg dep))

omit [DecidableEq H] in
private theorem fixed_nonneg {T d : ℝ} (ht : 0 ≤ T) (hd : 0 < d) :
    0 ≤ fixedCount dep d T := by
  unfold fixedCount
  have hb := duration_nonneg dep
  positivity

private theorem mean_nonneg [WorldPrior ℝ] : 0 ≤ fpTargetSwRateMean := by
  unfold fpTargetSwRateMean
  positivity

omit [DecidableEq H] in
private theorem measurable_switches [WorldPrior ℝ] (t : ℝ) :
    Measurable (fun x : UnifiedSpace H R => switches x t) := by
  have hm (u : ℝ) : Measurable (fun x : UnifiedSpace H R =>
      PathSample.targetRegime (extractHyper x.1) u) :=
    Unisono.Solutions.Adaptive.Unified.fp_measurable_targetRegime
      (τ := fun _ => u) measurable_const
  exact (measurable_of_countable Int.toNat).comp ((hm t).sub (hm 0))

omit [DecidableEq H] in
private theorem switch_limit [WorldPrior ℝ] {T : ℝ} (ht : 0 ≤ T) (d : ℝ) (hd : 0 < d) :
    (∫⁻ x : UnifiedSpace H R, (switches x (horizon dep T) : ℝ≥0∞) +
      ENNReal.ofReal (fixedCount dep d T) ∂unifiedMeasure) =
    ENNReal.ofReal (fpTargetSwRateMean * horizon dep T + fixedCount dep d T) := by
  have hh := horizon_nonneg dep ht
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  unfold switches
  rw [unified_targetSw_count_lintegral_le hh, sub_zero,
    ENNReal.ofReal_add (mul_nonneg mean_nonneg hh) (fixed_nonneg dep ht hd)]

include hk in
private theorem expected_count [population : WorldPrior ℝ] [TimingSupport population] {T : ℝ} (ht : 0 ≤ T) (N : UnifiedSpace H R → ℕ) :
    (∫⁻ x, ENNReal.ofReal
      (revisionCount dep la c (unifiedWorld dep x) kn (N x) ⌊T * dep.rate⌋₊) ∂unifiedMeasure) ≤
    ENNReal.ofReal (fpTargetSwRateMean * horizon dep T + fixedCount dep kn.ermRoundDur T) := by
  have hf := fixed_nonneg dep ht hk.ermRoundDur_pos
  refine le_trans (b := ∫⁻ x : UnifiedSpace H R, (switches x (horizon dep T) : ℝ≥0∞) +
    ENNReal.ofReal (fixedCount dep kn.ermRoundDur T) ∂unifiedMeasure) ?_
    (switch_limit dep ht _ hk.ermRoundDur_pos).le
  · refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_natCast (switches _ _), ← ENNReal.ofReal_add (Nat.cast_nonneg _) hf]
    exact ENNReal.ofReal_le_ofReal (count_bound dep la c hk x ht (N x))

end Revisions

/-- Use the full lognormal mean and the physical ceiling on capture time
for a nominal second of source frames. -/
theorem targetRevisionRate_eq [population : WorldPrior ℝ] :
    (targetRevisionRate : ℝ) = Real.exp maxClockLogRate * fpTargetSwRateMean := by
  unfold targetRevisionRate
  rw [maxClockLogRateK_eq]
  refine congrArg (Real.exp maxClockLogRate * ·) ?_
  change Real.exp (Real.log population.targetSwitchRate.median + population.targetSwitchRate.logSd *
      (population.targetSwitchRate.logSd / (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)))) = _
  unfold fpTargetSwRateMean
  norm_num only [Int.cast_ofNat, Nat.cast_one, div_one]
  rw [← mul_div_assoc, ← sq]

omit [DecidableEq H] in
private theorem prefixRevisionLimit_eq [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (T : Time) :
    prefixRevisionLimit (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) T =
      fpTargetSwRateMean * Revisions.horizon dep T + Revisions.fixedCount dep kn.ermRoundDur T := by
  change (T + (AlgConfig.ofDeployment dep).blockDur) *
    (1 / kn.ermRoundDur + (targetRevisionRate : ℝ)) + (1 + 1) = _
  rw [targetRevisionRate_eq]
  unfold Revisions.horizon Revisions.fixedCount
  ring

/-- Expected number of actual changes after the opening, up to the
last source frame of the prefix. The event horizon may include an
arbitrary drain and may depend on the entire sample path. -/
theorem unified_revisionCount_prefix_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) {T : Time} (ht : 0 ≤ T)
    (N : UnifiedSpace H R → ℕ) :
    (∫⁻ ω, ENNReal.ofReal
      (revisionCount dep la c (unifiedWorld dep ω) kn (N ω) ⌊T * dep.rate⌋₊) ∂unifiedMeasure) ≤
      ENNReal.ofReal (prefixRevisionLimit (AlgConfig.ofDeployment dep)
        (tightParamsOfDeployment dep la c kn) T) := by
  rw [prefixRevisionLimit_eq]
  exact Revisions.expected_count dep la c hk ht N

/-- The same full-prior budget now covers both unpaid nominal fill
and a separate nonnegative credit for the unused opening reserve.
All sensor histories and arbitrary event horizons are included.
The credit is computed from the forecast and prices before playback. -/
theorem unified_cumulativeUnpriced_add_refund_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R) {T : Time} (ht : 0 ≤ T)
    (N : UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    (∫⁻ ω, ENNReal.ofReal
      (cumulativeUnpriced dep la c (unifiedWorld dep ω) kn (N ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) +
      (∫⁻ ω, ENNReal.ofReal
        (cumulativeRefund dep la c (unifiedWorld dep ω) kn (N ω) ⌊T * dep.rate⌋₊ / R)
        ∂unifiedMeasure) ≤ ENNReal.ofReal (prefixResidualLimit cfg p T) := by
  intro cfg p
  let F := ⌊T * dep.rate⌋₊
  let price := (c.missed : ℝ) * dep.rate
  let fee := price * residualStep cfg p
  let initial := price * residualCap cfg p 0
  let limit := prefixRevisionLimit cfg p T
  have hm : 0 ≤ price := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hf : 0 ≤ fee := mul_nonneg hm (residualStep_nonneg dep la c hk)
  have hi : 0 ≤ initial := mul_nonneg hm (residualCap_zero_nonneg dep la c hk)
  have hl : 0 ≤ limit := by
    unfold limit cfg p
    rw [prefixRevisionLimit_eq]
    exact add_nonneg (mul_nonneg Revisions.mean_nonneg (Revisions.horizon_nonneg dep ht))
      (Revisions.fixed_nonneg dep ht hk.ermRoundDur_pos)
  let due := fun ω => cumulativeResidual dep la c (unifiedWorld dep ω) kn (N ω) F
  let credit := fun ω => cumulativeRefund dep la c (unifiedWorld dep ω) kn (N ω) F
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine le_trans (b := ∫⁻ ω, ENNReal.ofReal ((due ω + credit ω) / R) ∂unifiedMeasure) ?_ ?_
  · refine (le_lintegral_add _ _).trans (lintegral_mono fun ω => ?_)
    let w := unifiedWorld dep ω
    rw [add_div, ENNReal.ofReal_add
      (div_nonneg (cumulativeResidual_nonneg dep la c hk w hR (N ω) F) hr.le)
      (div_nonneg (cumulativeRefund_nonneg dep la c w kn (N ω) F) hr.le)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (cumulativeUnpriced_le_revisions dep la c hk w hR (N ω) F).1 hr.le)) le_rfl
  change _ ≤ ENNReal.ofReal (min (price * residualCap cfg p F) (initial + fee * limit))
  rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · refine (lintegral_mono (g := fun _ => ENNReal.ofReal (price * residualCap cfg p F))
      fun ω => ENNReal.ofReal_le_ofReal ?_).trans_eq ?_
    · let w := unifiedWorld dep ω
      rw [div_le_iff₀ hr, mul_comm _ (R : ℝ)]
      exact (cumulativeResidual_add_refund_le dep la c hk w hR (N ω) F).trans
        (mul_le_mul_of_nonneg_left (revisionCap_le dep la c hk w hR (N ω) F) hr.le)
    · rw [lintegral_const, measure_univ, mul_one]
  · rw [ENNReal.ofReal_add hi (mul_nonneg hf hl), ENNReal.ofReal_mul hf]
    exact (revision_prefix_refund_le dep la c hk hR N F).trans
      (add_le_add le_rfl (mul_le_mul_right (unified_revisionCount_prefix_le dep la c hk ht N) _))

/-- Full-prior cost of unpaid nominal buffer increases per speaker
through source time T. Use both the pathwise frame budget and the
expected number of revision triggers. The opening is charged once. -/
theorem unified_cumulativeUnpriced_prefix_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R) {T : Time} (ht : 0 ≤ T)
    (N : UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    (∫⁻ ω, ENNReal.ofReal
      (cumulativeUnpriced dep la c (unifiedWorld dep ω) kn (N ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (prefixResidualLimit cfg p T) := by
  intro cfg p
  exact (le_add_right le_rfl).trans (unified_cumulativeUnpriced_add_refund_le dep la c hk hR ht N)

omit [DecidableEq H] in
/-- Exact improvement over the cooldown ceiling. The opening cancels.
A strict saving requires both a positive price per revision and fewer
expected triggers than the number of whole cooldowns in the prefix. -/
theorem prefixResidualLimit_saving [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (T : Time) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    let fee := price * residualStep cfg p
    let F := ⌊T * dep.rate⌋₊
    let slots : ℝ := ((F / levelSwitchCooldown cfg kn : ℕ) : ℝ)
    let triggers := prefixRevisionLimit cfg p T
    let old := price * residualCap cfg p F
    let new := prefixResidualLimit cfg p T
    old - new = fee * max 0 (slots - triggers) ∧
      (new < old ↔ 0 < fee ∧ triggers < slots) := by
  intro cfg p price fee F slots triggers old new
  let initial := price * residualCap cfg p 0
  have hf : 0 ≤ fee := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (residualStep_nonneg dep la c hk)
  have he : old = initial + fee * slots := by
    unfold old
    rw [residualCap_affine, mul_add, ← mul_assoc, add_comm]
    rfl
  have saving : old - new = fee * max 0 (slots - triggers) := by
    change old - min old (initial + fee * triggers) = _
    rw [he]
    rcases le_total slots triggers with h | h
    · rw [min_eq_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hf)),
        sub_self, max_eq_left (sub_nonpos.mpr h), mul_zero]
    · rw [min_eq_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hf)),
        add_sub_add_left_eq_sub, max_eq_right (sub_nonneg.mpr h), mul_sub]
  refine ⟨saving, ?_⟩
  rw [← sub_pos, saving]
  rcases hf.eq_or_lt with h | h
  · rw [← h, zero_mul]
    simp only [lt_self_iff_false, false_and]
  · rw [mul_pos_iff_of_pos_left h, lt_max_iff, sub_pos, lt_self_iff_false,
      false_or, and_iff_right h]

omit [DecidableEq H] in
/-- The earlier prefix allowance charged every first reply. With the
same cost per revision, the saving is exactly the price of the removed
host slots up to the remaining slack under the cooldown ceiling. -/
theorem prefixResidualLimit_consolidation [population : WorldPrior ℝ] [TimingSupport population] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (T : Time) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    let fee := price * residualStep cfg p
    let F := ⌊T * dep.rate⌋₊
    let slots : ℝ := ((F / levelSwitchCooldown cfg kn : ℕ) : ℝ)
    let triggers := prefixRevisionLimit cfg p T
    let earlier := (T + cfg.blockDur) * triggerRate p + (Fintype.card H + 1 : ℝ)
    let allowance := min (price * residualCap cfg p F)
      (price * residualCap cfg p 0 + fee * earlier)
    allowance - prefixResidualLimit cfg p T =
      fee * min ((Fintype.card H : ℝ) - 1) (max 0 (slots - triggers)) := by
  intro cfg p price fee F slots triggers earlier allowance
  have hfee : 0 ≤ fee := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (residualStep_nonneg dep la c hk)
  have hhost : 1 ≤ (Fintype.card H : ℝ) := by
    have : Nonempty H := ⟨dep.sender⟩
    exact_mod_cast (show 1 ≤ Fintype.card H from Fintype.card_pos)
  have hc : earlier = triggers + ((Fintype.card H : ℝ) - 1) := by
    change _ = (T + cfg.blockDur) * triggerRate p + (1 + 1) + _
    unfold earlier
    ring
  have hv : price * residualCap cfg p F = price * residualCap cfg p 0 + fee * slots := by
    rw [residualCap_affine, mul_add, ← mul_assoc, add_comm]
    rfl
  have hs := (prefixResidualLimit_saving dep la c hk T).1
  change price * residualCap cfg p F - prefixResidualLimit cfg p T =
    fee * max 0 (slots - triggers) at hs
  unfold allowance
  rw [← min_sub_sub_right, hs, mul_min_of_nonneg _ _ hfee, min_comm (fee * ((Fintype.card H : ℝ) - 1))]
  rcases le_total slots triggers with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), mul_zero] at hs ⊢
    rw [min_eq_left (mul_nonneg hfee (sub_nonneg.mpr hhost))]
    exact min_eq_left (by
      have hm := mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_right
        (sub_nonneg.mpr hhost))) hfee
      rw [hc]
      linarith only [hs,hv,hm])
  · rw [max_eq_right (sub_nonneg.mpr h)] at hs ⊢
    rw [hc, mul_add fee]
    congr 1
    linarith only [hs, hv, mul_sub fee slots triggers]

/-- Full-prior revision frequency, in nominal source seconds. The
event horizon may depend on all sampled paths. No delivery, learning,
tracking or playback hypotheses enter the count. -/
theorem revisionRate_le_triggers [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (N : Time → UnifiedSpace H R → ℕ) :
    revisionRate dep la c kn N ≤ ENNReal.ofReal (triggerRate (tightParamsOfDeployment dep la c kn)) := by
  let C := fpTargetSwRateMean * Revisions.horizon dep 0 + Revisions.fixedCount dep kn.ermRoundDur 0
  apply Unisono.Spec.longRun_le (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top 0
  intro T ht
  refine (Revisions.expected_count dep la c hk ht (N T)).trans_eq ?_
  have hc : 0 ≤ C := add_nonneg
    (mul_nonneg Revisions.mean_nonneg (Revisions.horizon_nonneg dep le_rfl))
    (Revisions.fixed_nonneg dep le_rfl hk.ermRoundDur_pos)
  change _ = ENNReal.ofReal (1 / kn.ermRoundDur + (targetRevisionRate : ℝ)) * _ + _
  rw [targetRevisionRate_eq, ← ENNReal.ofReal_mul' ht, ← ENNReal.ofReal_add _ hc]
  · congr 1
    unfold C Revisions.horizon Revisions.fixedCount
    ring
  exact mul_nonneg (add_nonneg (div_nonneg zero_le_one hk.ermRoundDur_pos.le)
    (mul_nonneg (Real.exp_pos _).le Revisions.mean_nonneg)) ht

/-- Recurring unpaid nominal fill per speaker, simultaneously capped
by the frame cooldown and by the full-prior rate of revision triggers. -/
theorem unified_cumulativeUnpriced_longRun_triggered_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+)
    (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : Time → UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    longRun (fun T => ∫⁻ ω, ENNReal.ofReal
      (cumulativeUnpriced dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (triggeredResidualRate cfg p) := by
  intro cfg p
  obtain ⟨hu,hb,hc⟩ := unified_cumulativeUnpriced_longRun_chain dep la c hk hR N
  let fee := (c.missed : ℝ) * dep.rate * residualStep cfg p
  change _ ≤ ENNReal.ofReal (min (residualRate cfg p) (fee * triggerRate p))
  rw [ENNReal.ofReal_min]
  refine (hu.trans hb).trans (le_min hc ?_)
  have h0 : 0 ≤ triggerRate p := by
    change 0 ≤ 1 / kn.ermRoundDur + (targetRevisionRate : ℝ)
    rw [targetRevisionRate_eq]
    exact add_nonneg (div_nonneg zero_le_one hk.ermRoundDur_pos.le)
      (mul_nonneg (Real.exp_pos _).le Revisions.mean_nonneg)
  rw [ENNReal.ofReal_mul' h0]
  exact mul_le_mul_right (revisionRate_le_triggers dep la c hk N) _

/-- A measurable upper bound on the number of changes, valid for every
event horizon. The count and the sender's prices need not be independent. -/
theorem revision_envelope [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R) {T : Time} (ht : 0 ≤ T) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let F := ⌊T * dep.rate⌋₊
    let k := levelSwitchCooldown cfg kn
    ∃ b : UnifiedSpace H R → ℝ≥0∞, Measurable b ∧
      (∀ ω N, ENNReal.ofReal (revisionCount dep la c (unifiedWorld dep ω) kn N F) ≤ b ω) ∧
      (∫⁻ ω, b ω ∂unifiedMeasure) ≤
        ENNReal.ofReal (min ((F / k : ℕ) : ℝ) (prefixRevisionLimit cfg p T)) := by
  intro cfg p F k
  let slots := ENNReal.ofReal ((F / k : ℕ) : ℝ)
  let fixed := Revisions.fixedCount dep kn.ermRoundDur T
  let count := fun ω : UnifiedSpace H R =>
    (Revisions.switches ω (Revisions.horizon dep T) : ℝ≥0∞) + ENNReal.ofReal fixed
  have hm : Measurable count :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (Revisions.measurable_switches _)).add measurable_const
  refine ⟨fun ω => min slots (count ω), measurable_const.min hm, ?_, ?_⟩
  · intro ω N
    refine le_min (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr
      (revisionCount_le dep la c hk (unifiedWorld dep ω) hR N F))) ?_
    unfold count
    rw [← ENNReal.ofReal_natCast (Revisions.switches _ _), ← ENNReal.ofReal_add
      (Nat.cast_nonneg _) (Revisions.fixed_nonneg dep ht hk.ermRoundDur_pos)]
    exact ENNReal.ofReal_le_ofReal (Revisions.count_bound dep la c hk ω ht N)
  · rw [ENNReal.ofReal_min]
    refine le_min ((lintegral_mono (fun ω => min_le_left slots (count ω))).trans_eq ?_)
      ((lintegral_mono (fun ω => min_le_right slots (count ω))).trans_eq ?_)
    · rw [lintegral_const, measure_univ, mul_one]
    · unfold cfg p
      rw [prefixRevisionLimit_eq]
      exact Revisions.switch_limit dep ht _ hk.ermRoundDur_pos

/-- Add the nominal cost to any signed pathwise comparison before clipping
at zero. Only the switch envelope must be measurable. -/
theorem unified_add_cumulativeFill_prefix_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R) {T : Time} (ht : 0 ≤ T)
    (N : UnifiedSpace H R → ℕ) (A : UnifiedSpace H R → ℝ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    (∫⁻ ω, ENNReal.ofReal (A ω +
      price * cumulativeFill dep la c (unifiedWorld dep ω) kn (N ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤
        (∫⁻ ω, ENNReal.ofReal (A ω) ∂unifiedMeasure) + ENNReal.ofReal (prefixFillLimit cfg p T) := by
  intro cfg p price
  let F := ⌊T * dep.rate⌋₊
  let k := levelSwitchCooldown cfg kn
  let fee := price * fillStep cfg p
  let initial := price * kn.maxLat
  have hm : 0 ≤ price := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hf : 0 ≤ fee := mul_nonneg hm (fillStep_bounds dep la c hk).1
  have hl : 0 ≤ prefixRevisionLimit cfg p T := by
    unfold cfg p
    rw [prefixRevisionLimit_eq]
    exact add_nonneg (mul_nonneg Revisions.mean_nonneg (Revisions.horizon_nonneg dep ht))
      (Revisions.fixed_nonneg dep ht hk.ermRoundDur_pos)
  obtain ⟨b, hb, hcount, hmean⟩ := revision_envelope dep la c hk hR ht
  let g := fun ω => ENNReal.ofReal initial + ENNReal.ofReal fee * b ω
  have hg : Measurable g := measurable_const.add (measurable_const.mul hb)
  refine (lintegral_mono (g := fun ω => ENNReal.ofReal (A ω) + g ω)
    fun ω => ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)).trans ?_
  · exact (cumulativeFill_charge_le dep la c hk (unifiedWorld dep ω) hR (N ω) F).trans
      (add_le_add le_rfl (mul_le_mul_right (hcount ω (N ω)) _))
  rw [lintegral_add_right _ hg]
  refine add_le_add le_rfl ?_
  unfold g
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change _ ≤ ENNReal.ofReal (initial + fee * min ((F / k : ℕ) : ℝ) (prefixRevisionLimit cfg p T))
  rw [ENNReal.ofReal_add (mul_nonneg hm hk.maxLat_pos.le)
    (mul_nonneg hf (le_min (Nat.cast_nonneg _) hl)), ENNReal.ofReal_mul hf]
  exact add_le_add le_rfl (mul_le_mul_right hmean _)

/-- Nominal missed-frame charge for every positive buffer command up to T,
averaged over speakers. Both revision counts cover the full prior. -/
theorem unified_cumulativeFill_prefix_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R) {T : Time} (ht : 0 ≤ T)
    (N : UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    (∫⁻ ω, ENNReal.ofReal
      (price * cumulativeFill dep la c (unifiedWorld dep ω) kn (N ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (prefixFillLimit cfg p T) := by
  simpa only [zero_add, ENNReal.ofReal_zero, lintegral_zero] using
    unified_add_cumulativeFill_prefix_le dep la c hk hR ht N (fun _ => 0)

/-- Joint full-prior sender comparison. Charge the delivery gap over T
nominal seconds plus every positive command through the corresponding
source frame, even if it never served a whole block. Signed delivery gains
offset nominal fill before clipping. The priced comparison still contains
the feedback error and drift. Receiver behavior is accounted for separately. -/
theorem unified_deliveryComparison_fill_prefix_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R) {T : Time} (ht : 0 ≤ T)
    (lo hi N : UnifiedSpace H R → ℕ) (j : UnifiedSpace H R → ℕ → Fin R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    let d := fun ω n =>
      deliveryComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)
    (∫⁻ ω, ENNReal.ofReal ((∑ n ∈ Finset.range (N ω), (d ω n).gap) * T +
      price * cumulativeFill dep la c (unifiedWorld dep ω) kn (N ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤
    (∫⁻ ω, ENNReal.ofReal ((∑ n ∈ Finset.range (N ω), (d ω n).pricedBound) * T)
      ∂unifiedMeasure) + ENNReal.ofReal (prefixFillLimit cfg p T) := by
  intro cfg p price d
  refine (unified_add_cumulativeFill_prefix_le dep la c hk hR ht N
    (fun ω => (∑ n ∈ Finset.range (N ω), (d ω n).gap) * T)).trans
    (add_le_add (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun n _ => ?_) ht)) le_rfl)
  let w := unifiedWorld dep ω
  exact (deliveryComparison_le dep la c kn w hk (lo ω) (hi ω) (N ω) n (j ω n)).trans
    (deliveryComparison_bound_le_priced dep la c kn w hk (lo ω) (hi ω) (N ω) n (j ω n))

/-- Long-run total nominal refill per speaker, including increases paid
in the objective at decision time. The one-time opening charge disappears. -/
theorem unified_cumulativeFill_longRun_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : Time → UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    longRun (fun T => ∫⁻ ω, ENNReal.ofReal
      (price * cumulativeFill dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (triggeredFillRate cfg p) := by
  intro cfg p price
  let fee := price * fillStep cfg p
  have hf : 0 ≤ fee := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (fillStep_bounds dep la c hk).1
  change _ ≤ ENNReal.ofReal (fee * min (dep.rate / levelSwitchCooldown cfg kn) (triggerRate p))
  rw [ENNReal.ofReal_mul hf, ENNReal.ofReal_min]
  refine le_trans (b := ENNReal.ofReal fee * revisionRate dep la c kn N) ?_
    (mul_le_mul_right (le_min (revisionRate_le dep la c hk hR N)
      (revisionRate_le_triggers dep la c hk N)) _)
  unfold revisionRate
  exact longRun_le_mul_add (C := ENNReal.ofReal (price * kn.maxLat)) ENNReal.ofReal_ne_top
    fee.toNNReal (fun T => fill_revision_prefix_le dep la c hk hR (N T) ⌊T * dep.rate⌋₊)

/-- Full-prior rate of the one-break reserves on actual sender changes,
per speaker and nominal source second. This prices exposure on the sender's
commands. The actual interruption count remains separate. The prefix
cost of using the initial delay range disappears in the long run. -/
theorem unified_cumulativeBridge_longRun_le [population : WorldPrior ℝ] [TimingSupport population]
    (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
    (hk : TightKnobsValid kn) (hR : 0 < R) (N : Time → UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    longRun (fun T => ∫⁻ ω, ENNReal.ofReal
      (cumulativeBridge dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (bridgeRate cfg p) := by
  intro cfg p
  let d := descentBudget cfg p
  let den := bridgeLimit cfg p + d
  let price := (c.discontinuities : ℝ) / den
  let initial := price * kn.maxLat
  let fee := (c.discontinuities : ℝ) * (d / den)
  obtain ⟨hp,hd⟩ := bridge_den_pos dep la c hk
  have hf : 0 ≤ fee := mul_nonneg c.discontinuities.coe_nonneg (div_nonneg hd hp.le)
  change _ ≤ ENNReal.ofReal (fee * min (dep.rate / levelSwitchCooldown cfg kn) (triggerRate p))
  rw [ENNReal.ofReal_mul hf, ENNReal.ofReal_min]
  refine le_trans (b := ENNReal.ofReal fee * revisionRate dep la c kn N) ?_
    (mul_le_mul_right (le_min (revisionRate_le dep la c hk hR N)
      (revisionRate_le_triggers dep la c hk N)) _)
  unfold revisionRate
  refine longRun_le_mul_add (C := ENNReal.ofReal initial) ENNReal.ofReal_ne_top fee.toNNReal ?_
  intro T
  let F := ⌊T * dep.rate⌋₊
  let count := fun ω => ENNReal.ofReal (revisionCount dep la c (unifiedWorld dep ω) kn (N T ω) F)
  refine (lintegral_mono (g := fun ω => ENNReal.ofReal initial + ENNReal.ofReal fee * count ω)
    fun ω => ?_).trans_eq ?_
  · dsimp only [count]
    rw [← ENNReal.ofReal_mul hf]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    rw [div_le_iff₀ (Nat.cast_pos.mpr hR), mul_comm _ (R : ℝ)]
    have he : fee = price * d := by unfold fee price; ring
    rw [he]
    exact cumulativeBridge_le_revisions dep la c hk (unifiedWorld dep ω) hR (N T ω) F
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

omit [DecidableEq H] in
/-- Worst absolute error over every fraction of the one-stop exposure.
Both endpoints matter, including a switch during an existing mute. -/
theorem bridgeReserve_minimax (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (old : List (Fin R × ℝ)) (x : Fin R → ℝ) :
    let b := bridgePrice cfg p old x
    let a := bridgeReserve cfg p old x
    (∀ z ∈ Set.Icc 0 b, |z-a| ≤ b/2) ∧
      ∀ y : ℝ, b/2 ≤ max |0-y| |b-y| := by
  intro b a
  have ha : a = b/2 := bridgeReserve_eq ..
  constructor
  · rintro z ⟨hl,hu⟩
    exact abs_le.mpr ⟨by linarith only [hl,ha], by linarith only [hu,ha]⟩
  intro y
  have hl := (neg_le_abs (0-y)).trans (le_max_left |0-y| |b-y|)
  have hu := (le_abs_self (b-y)).trans (le_max_right |0-y| |b-y|)
  linarith only [hl,hu]

/-- Absolute pricing error on the exposed portion of any stop bill.
Counts in excess of one per exposed speaker stay in the service cost.
The allocation can depend on the whole world and the horizon. -/
def bridgeError [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (w : World H R) (N F : ℕ) (bill : ℕ → ℝ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ F then
    let a := (s n).levels
    let b := (s (n+1)).levels
    let x := fun r => assocGet b r 0
    if revised a b then
      kn.ermRoundDur * |max 0 (min (bill n) (bridgePrice cfg p a x)) - bridgeReserve cfg p a x|
    else 0
  else 0

/-- A half-exposure error budget on actual revisions. This controls
the error of the reserve only. It does not upper bound all stops. -/
theorem unified_bridgeError_longRun_le [population : WorldPrior ℝ] [TimingSupport population]
    (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
    (hk : TightKnobsValid kn) (hR : 0 < R) (N : Time → UnifiedSpace H R → ℕ)
    (bill : Time → UnifiedSpace H R → ℕ → ℝ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    longRun (fun T => ∫⁻ ω, ENNReal.ofReal (bridgeError dep la c kn (unifiedWorld dep ω)
      (N T ω) ⌊T * dep.rate⌋₊ (bill T ω) / R) ∂unifiedMeasure) ≤
      ENNReal.ofReal (bridgeRate cfg p / 2) := by
  intro cfg p
  let k := Real.toNNReal (1/2)
  have he : (↑k : ℝ≥0∞) = ENNReal.ofReal (1/2) := rfl
  rw [show bridgeRate cfg p / 2 = 1/2 * bridgeRate cfg p by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2), ← he]
  refine le_trans ?_ (mul_le_mul_right (unified_cumulativeBridge_longRun_le dep la c hk hR N) _)
  refine longRun_le_mul_add (C := 0) ENNReal.zero_ne_top k fun T => ?_
  rw [zero_add,he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2), ← mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold bridgeError cumulativeBridge
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  simp only [committedBridge, mul_ite, mul_zero]
  split_ifs
  · rw [mul_left_comm,one_div,inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left ((bridgeReserve_minimax cfg p _ _).1 _
      ⟨le_max_left ..,max_le (bridgePrice_nonneg ..) (min_le_right ..)⟩) hk.ermRoundDur_pos.le
  all_goals exact le_rfl

omit [DecidableEq H] in
/-- The improved prefix allowance never exceeds the full cooldown
allowance, for all valid knobs and all weight choices. -/
theorem prefixFillLimit_le_cooldown [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (T : Time) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    prefixFillLimit cfg p T ≤ c.missed * dep.rate * fillCap cfg p ⌊T * dep.rate⌋₊ := by
  intro cfg p
  let slots : ℝ := (⌊T * dep.rate⌋₊ / levelSwitchCooldown cfg kn : ℕ)
  let price := (c.missed : ℝ) * dep.rate
  change price * kn.maxLat + price * fillStep cfg p * min slots (prefixRevisionLimit cfg p T) ≤
    price * (kn.maxLat + descentBudget cfg p * slots)
  rw [mul_add, mul_assoc price (fillStep cfg p)]
  obtain ⟨hn,hd⟩ := fillStep_bounds dep la c hk
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (min_le_left ..) hn).trans
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)))
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le))

omit [DecidableEq H] in
/-- The recurring bound can only improve on charging every cooldown
for a full descent. This includes the zero missed-frame weight. -/
theorem triggeredFillRate_le_cooldown [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    let rate := dep.rate / levelSwitchCooldown cfg kn
    0 ≤ triggeredFillRate cfg p ∧
      triggeredFillRate cfg p ≤ price * descentBudget cfg p * rate := by
  intro cfg p price rate
  have hp : 0 ≤ price := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hr : 0 ≤ rate := div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)
  have ht : 0 ≤ triggerRate p := by
    change 0 ≤ 1 / kn.ermRoundDur + (targetRevisionRate : ℝ)
    rw [targetRevisionRate_eq]
    exact add_nonneg (div_nonneg zero_le_one hk.ermRoundDur_pos.le)
      (mul_nonneg (Real.exp_pos _).le Revisions.mean_nonneg)
  obtain ⟨hn,hd⟩ := fillStep_bounds dep la c hk
  change 0 ≤ price * fillStep cfg p * min rate (triggerRate p) ∧
    price * fillStep cfg p * min rate (triggerRate p) ≤ _
  exact ⟨mul_nonneg (mul_nonneg hp hn) (le_min hr ht),
    (mul_le_mul_of_nonneg_left (min_le_left ..) (mul_nonneg hp hn)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hp) hr)⟩

omit [DecidableEq H] in
/-- Both the cooldown and the trigger count apply to the same revisions.
The fixed term is paid once per prefix. -/
theorem revisionLimit_linear [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) {T : ℝ} (ht : 0 ≤ T) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let k := levelSwitchCooldown cfg kn
    min ((⌊T * dep.rate⌋₊ / k : ℕ) : ℝ) (prefixRevisionLimit cfg p T) ≤
      min (dep.rate / k) (triggerRate p) * T + prefixRevisionLimit cfg p 0 := by
  intro cfg p k
  let extra := prefixRevisionLimit cfg p 0
  have he : 0 ≤ extra := by
    unfold extra cfg p
    rw [prefixRevisionLimit_eq]
    exact add_nonneg (mul_nonneg Revisions.mean_nonneg (Revisions.horizon_nonneg dep le_rfl))
      (Revisions.fixed_nonneg dep le_rfl hk.ermRoundDur_pos)
  let F := ⌊T * dep.rate⌋₊
  have hn : ((F / k : ℕ) : ℝ) ≤ dep.rate / k * T := by
    have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hkpos, mul_comm dep.rate]
    have hv := Nat.cast_le (α := ℝ) |>.mpr (Nat.div_mul_le_self F k)
    rw [Nat.cast_mul] at hv
    exact hv.trans (Nat.floor_le (mul_nonneg ht dep.rate_pos.le))
  have heq : prefixRevisionLimit cfg p T = triggerRate p * T + extra := by
    change (T + cfg.blockDur) * triggerRate p + (1 + 1) =
      triggerRate p * T + ((0 + cfg.blockDur) * triggerRate p + (1 + 1))
    ring
  rw [min_mul_of_nonneg _ _ ht, ← min_add_add_right]
  exact le_min ((min_le_left ..).trans (hn.trans (le_add_of_nonneg_right he)))
    ((min_le_right ..).trans_eq heq)

omit [DecidableEq H] in
private theorem prefixFillLimit_rate [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    longRun (fun T => ENNReal.ofReal (prefixFillLimit cfg p T)) ≤
      ENNReal.ofReal (triggeredFillRate cfg p) := by
  intro cfg p
  let k := levelSwitchCooldown cfg kn
  let price := (c.missed : ℝ) * dep.rate
  let fee := price * fillStep cfg p
  let extra := prefixRevisionLimit cfg p 0
  have hf : 0 ≤ fee := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (fillStep_bounds dep la c hk).1
  apply Unisono.Spec.longRun_le (C := ENNReal.ofReal (price * kn.maxLat + fee * extra))
    ENNReal.ofReal_ne_top 0
  intro T ht
  have hb := revisionLimit_linear dep la c hk ht
  rw [← ENNReal.ofReal_mul' ht]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  change price * kn.maxLat + fee * _ ≤ fee * min (dep.rate / k) (triggerRate p) * T + _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hf)).trans_eq ?_
  ring

/-- Long-run delivery comparison with the gross fill rate explicit.
Only the priced delivery term retains a trajectory expectation. -/
theorem unified_deliveryComparison_fill_longRun_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (lo hi N : Time → UnifiedSpace H R → ℕ)
    (j : Time → UnifiedSpace H R → ℕ → Fin R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    let d := fun T ω n => deliveryComparison dep la c kn (unifiedWorld dep ω)
      (lo T ω) (hi T ω) (N T ω) n (j T ω n)
    longRun (fun T => ∫⁻ ω, ENNReal.ofReal ((∑ n ∈ Finset.range (N T ω), (d T ω n).gap) * T +
      price * cumulativeFill dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤
    longRun (fun T => ∫⁻ ω, ENNReal.ofReal
      ((∑ n ∈ Finset.range (N T ω), (d T ω n).pricedBound) * T) ∂unifiedMeasure) +
        ENNReal.ofReal (triggeredFillRate cfg p) := by
  intro cfg p price d
  refine le_trans ?_ ((Unisono.Solutions.Adaptive.Unified.longRun_add_le _ _).trans
    (add_le_add le_rfl (prefixFillLimit_rate dep la c hk)))
  unfold longRun
  refine Filter.limsup_le_limsup ((Filter.eventually_ge_atTop 0).mono fun T ht =>
    ENNReal.div_le_div_right ?_ _)
  exact unified_deliveryComparison_fill_prefix_le dep la c hk hR ht (lo T) (hi T) (N T) (j T)

section Renewal

omit [DecidableEq H] in
/-- The fee uses the unconditional mean of the two endpoint intensities,
forward link, channel and target. At distinct endpoints each process
is counted once. This is a public price, not a posterior rate. -/
theorem decisionRenewalRate_eq [population : WorldPrior ℝ] (i j : H) :
    ∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal (
      ((PathSample.hostSwRate (extractHyper ω.1) i + PathSample.hostSwRate (extractHyper ω.1) j) +
      (PathSample.linkSwRate (extractHyper ω.1) i j + PathSample.chSwRate (extractHyper ω.1))) +
      PathSample.targetSwRate (extractHyper ω.1)) ∂unifiedMeasure =
      ENNReal.ofReal (decisionRenewalRate : ℝ) := by
  let path := fun ω : UnifiedSpace H R =>
    (PathSample.hostSwRate (extractHyper ω.1) i + PathSample.hostSwRate (extractHyper ω.1) j) +
      (PathSample.linkSwRate (extractHyper ω.1) i j + PathSample.chSwRate (extractHyper ω.1))
  let tgt := fun ω : UnifiedSpace H R => PathSample.targetSwRate (extractHyper ω.1)
  obtain ⟨hm, htn, ht⟩ := switch_component population.targetSwitchRate
    (fun θ : HyperSpace H R => (θ .swTargetRateG : ℝ))
    (measurable_pi_apply _) (Unisono.Solutions.Adaptive.Unified.hasLaw_hyperCoord_fp .swTargetRateG)
  have hn (ω) : 0 ≤ path ω := add_nonneg
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  change (∫⁻ ω, ENNReal.ofReal (path ω + tgt ω) ∂unifiedMeasure) = _
  have htn' (ω) : 0 ≤ tgt ω := htn ω
  simp_rw [ENNReal.ofReal_add (hn _) (htn' _)]
  have hr : 0 ≤ (pathRenewalRate : ℝ) := add_nonneg
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  change Measurable tgt at hm
  change (∫⁻ ω, ENNReal.ofReal (tgt ω) ∂unifiedMeasure) =
    ENNReal.ofReal (swRateTargetK (sDiv population.targetSwitchRate.logSd (sQ 2 1)) : ℝ) at ht
  rw [lintegral_add_right _ hm.ennreal_ofReal, ht, show (∫⁻ ω, ENNReal.ofReal (path ω)
    ∂unifiedMeasure) = _ from pathRenewalRate_eq i j,
    ← ENNReal.ofReal_add hr (show 0 ≤ (swRateTargetK (sDiv population.targetSwitchRate.logSd (sQ 2 1)) : ℝ) from (Real.exp_pos _).le)]
  rfl

omit [DecidableEq H] in
/-- The terminal balance is required at every finite horizon. This
normalizes the local price without assuming future delivery gains. -/
theorem retentionPrice_sum [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (best : Fin R → ℝ) (n : ℕ) (hd : 0 ≤ p.knobs.ermRoundDur) :
    let q := Real.exp (-(decisionRenewalRate * p.knobs.ermRoundDur))
    (∑ k ∈ Finset.range n, q ^ k * retentionPrice cfg p prev best) +
      q ^ n * retentionReserve cfg p prev best = retentionReserve cfg p prev best := by
  intro q
  have hr : 0 ≤ (decisionRenewalRate : ℝ) :=
    add_nonneg pathRenewalRate_nonneg (Real.exp_pos _).le
  have he : retentionShare p = 1 - q := max_eq_right
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hd))))
  induction n with
  | zero => rw [Finset.sum_range_zero, zero_add, pow_zero, one_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, add_assoc]
    refine Eq.trans ?_ ih
    rw [retentionPrice_eq, he]
    ring

/-- The working-group gate can pay the proposed transition and the
entire retained delay reserve at the prior duration of each remote
path. This prices a fixed sender forecast. It does not condition the
path law on reaching this history or predict realized future deliveries. -/
theorem working_recovery_prior_price [population : WorldPrior ℝ] [TimingSupport population]
    (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
    (hk : TightKnobsValid kn) (r : Fin R) (hr : dep.host r ≠ dep.sender)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let best := chooseBayesErm cfg p edges tgt win
    let score := evalBayesErmScore cfg p (fun k => speakerMissFactor cfg p edges tgt k (win k)) tgt
    let old := score (previousGrid p prev)
    old < groupSilence cfg p → recoveryOffer cfg p prev best score = true →
      ENNReal.ofReal (transitionPrice cfg p prev best + retentionReserve cfg p prev best) <
        ENNReal.ofReal (old - score best) *
        ∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal
          (Renewal.priorRounds kn.ermRoundDur dep.sender (dep.host r) ω) ∂unifiedMeasure := by
  intro cfg p best score old hl ha
  let gain := old - score best
  have hfee : fundedFee cfg p prev false best < gain :=
    lt_sub_iff_add_lt'.mpr (working_recovery_le dep la c hk edges tgt win prev hl ha).2
  have hmove : recoveryMotion cfg p prev best < gain :=
    (le_max_right ..).trans_lt ((le_add_of_nonneg_right (bridgeReserve_nonneg ..)).trans_lt hfee)
  have hg : 0 < gain := (le_max_left ..).trans_lt hmove
  have h := Renewal.price_horizon_le (R := R) p hk.ermRoundDur_pos hr.symm
  have hp := h.1.1
  have hs : retentionShare p * (transitionPrice cfg p prev best + retentionReserve cfg p prev best) <
      gain := by
    rw [mul_add]
    exact lt_of_le_of_lt (le_max_of_le_right (add_le_add (le_max_right ..) le_rfl)) hmove
  have hh : transitionPrice cfg p prev best + retentionReserve cfg p prev best <
      gain * (1 / retentionShare p) := by
    rw [mul_one_div, lt_div_iff₀ hp, mul_comm]
    exact hs
  have hz := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hg (one_div_pos.mpr hp))).mpr hh
  rw [ENNReal.ofReal_mul hg.le] at hz
  exact hz.trans_le (mul_le_mul_right ((ENNReal.ofReal_le_ofReal
    (le_max_left _ _)).trans h.2) _)

/-- Even when the guarded cap wins, only the unpaid fraction of the
posted price can be deferred. A smooth step has no debt. The opening
and the original incumbent cannot borrow from future rounds. -/
theorem recoveryShortfall_le_posted [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    recoveryShortfall cfg p edges tgt win prev ≤
      (1 - retentionShare p) * largeStepPrice cfg p (probeRenewal cfg p edges) prev raw := by
  intro cfg p raw
  let renewal := probeRenewal cfg p edges
  have h := recoveryShortfall_le dep la c hk edges tgt win prev
  dsimp only at h
  have hr := sub_nonneg.mpr (retentionShare_bounds p).2
  by_cases hl : isLargeStep p prev raw = true
  · rw [largeStepPrice, ite_eq_left hl]
    refine h.trans ?_
    split
    · exact le_rfl
    exact mul_nonneg hr (transitionPrice_nonneg cfg p prev raw (div_nonneg
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hk.ermRoundDur_pos.le))
  rw [largeStepPrice, ite_eq_right hl]
  by_cases he : prev.isEmpty = true
  · simp only [recoveryOffer, recoveryPlan, he, ↓reduceIte, Bool.false_eq_true, false_and] at h
    rw [initialPrice, ite_eq_left he]
    exact h.trans (mul_nonneg hr (mul_nonneg (openingShare_bounds cfg p renewal).1 (le_max_left ..)))
  let best := chooseBayesErm cfg p edges tgt win
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
  let fee := selectedFee (refinementCredit cfg p edges tgt win prev)
    (proposalPrice cfg p renewal prev best base score) (offerPrice cfg p renewal prev best score raw)
  have hf : 0 ≤ fee := by
    unfold fee selectedFee
    split
    · exact offerPrice_nonneg ..
    rw [proposalPrice, ite_eq_right he]
    unfold acceptedPrice
    split
    · exact le_max_left ..
    exact le_rfl
  change fillShortfall (largeStepPrice cfg p renewal prev raw) (paidRetention cfg p prev raw) fee ≤ _
  rw [largeStepPrice, paidRetention, ite_eq_right hl, ite_eq_right hl, initialPrice, ite_eq_right he]
  change max (0 : ℝ) (0 + 0 - fee) ≤ _ * 0
  rw [mul_zero,zero_add]
  exact max_le le_rfl (sub_nonpos.mpr hf)

/-- Restore one round of the correction in `switchAllowance` at each
actual commitment. This is separate from weighting a forecast by the
number of blocks for which it was in force. -/
def cumulativeDeferred [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (w : World H R) (kn : TightKnobs ℝ) (N F : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ F then
    if committed (s n) (s (n+1)) then kn.ermRoundDur *
      recoveryShortfall cfg p (s (n+1)).edges (s (n+1)).lastTarget
        (decisionStats p (s n) (s (n+1))) (s n).levels else 0
    else 0

/-- The residual and the amount restored for the winning fee cannot
both spend the full refill. Their sum has a single pathwise allowance. -/
theorem cumulativeDeferred_joint_le [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (w : World H R) (N F : ℕ) :
    let p := tightParamsOfDeployment dep la c kn
    let r := retentionShare p
    let price := (c.missed : ℝ) * dep.rate
    let unpaid := cumulativeUnpriced dep la c w kn N F
    unpaid + cumulativeDeferred dep la c w kn N F ≤
      r * unpaid + (1-r) * price * cumulativeFill dep la c w kn N F := by
  intro p r price unpaid
  let cfg := AlgConfig.ofDeployment dep
  let s := senderAt dep la c kn w
  unfold unpaid cumulativeUnpriced cumulativeDeferred cumulativeFill
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  let t := s (n+1)
  let added := addedDelay (s n).levels t.levels
  let posted := postedFill cfg p (s n) t
  let debt := if committed (s n) t then kn.ermRoundDur *
    recoveryShortfall cfg p t.edges t.lastTarget (decisionStats p (s n) t) (s n).levels else 0
  have hd : debt ≤ kn.ermRoundDur * ((1-r) * posted) := by
    unfold debt posted postedFill
    split
    · exact mul_le_mul_of_nonneg_left
        (recoveryShortfall_le_posted dep la c hk _ _ _ _) hk.ermRoundDur_pos.le
    rw [mul_zero, mul_zero]
  split
  · change price * added - kn.ermRoundDur * posted + debt ≤
      r * (price * added - kn.ermRoundDur * posted) + (1-r) * price * added
    exact (add_le_add le_rfl hd).trans_eq (by ring)
  simp only [mul_zero,add_zero,le_refl]

private theorem outstanding_prefix [population : WorldPrior ℝ] [TimingSupport population]
    (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
    (hk : TightKnobsValid kn) (hR : 0 < R) (w : World H R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let r := retentionShare p
    let price := (c.missed : ℝ) * dep.rate
    let start := r * residualCap cfg p 0 + (1-r) * kn.maxLat
    (cumulativeUnpriced dep la c w kn N F + cumulativeDeferred dep la c w kn N F) / R ≤
      price * start + price * outstandingFillStep cfg p * revisionCount dep la c w kn N F := by
  intro cfg p r price start
  have hprice : 0 ≤ price := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hr := retentionShare_bounds p
  obtain ⟨hu,hv⟩ := cumulativeUnpriced_le_revisions dep la c hk w hR N F
  rw [div_le_iff₀ (Nat.cast_pos.mpr hR)]
  refine (cumulativeDeferred_joint_le dep la c hk w N F).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (hu.trans hv) hr.1)
      (mul_le_mul_of_nonneg_left (cumulativeFill_le_revisions dep la c hk w hR N F)
        (mul_nonneg (sub_nonneg.mpr hr.2) hprice))).trans_eq ?_)
  let count := (revisionCount dep la c w kn N F : ℝ)
  change r * (R * (price * residualCap cfg p 0 + price * residualStep cfg p * count)) +
    (1-r) * price * (R * (kn.maxLat + fillStep cfg p * count)) =
    (price * start + price * (r * residualStep cfg p + (1-r) * fillStep cfg p) * count) * R
  unfold start
  ring

/-- Full-prior cost of the nominal buffer increases still outstanding
after one payment of the selected fee per commitment. The opening term
vanishes. The joint slope uses the tighter of the cooldown and the
expected revision count, allowing arbitrary event horizons. -/
theorem unified_outstandingFill_longRun_le [population : WorldPrior ℝ] [TimingSupport population]
    (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
    (hk : TightKnobsValid kn) (hR : 0 < R) (N : Time → UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    longRun (fun T => ∫⁻ ω, ENNReal.ofReal
      ((cumulativeUnpriced dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊ +
        cumulativeDeferred dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊) / R)
        ∂unifiedMeasure) ≤ ENNReal.ofReal (outstandingFillRate cfg p) := by
  intro cfg p
  let r := retentionShare p
  let price := (c.missed : ℝ) * dep.rate
  let initial := price * (r * residualCap cfg p 0 + (1-r) * kn.maxLat)
  let fee := price * outstandingFillStep cfg p
  have hr := retentionShare_bounds p
  have hf : 0 ≤ fee := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (add_nonneg (mul_nonneg hr.1 (residualStep_nonneg dep la c hk))
      (mul_nonneg (sub_nonneg.mpr hr.2) (fillStep_bounds dep la c hk).1))
  change _ ≤ ENNReal.ofReal (fee * min (dep.rate / levelSwitchCooldown cfg kn) (triggerRate p))
  rw [ENNReal.ofReal_mul hf, ENNReal.ofReal_min]
  refine le_trans (b := ENNReal.ofReal fee * revisionRate dep la c kn N) ?_
    (mul_le_mul_right (le_min (revisionRate_le dep la c hk hR N)
      (revisionRate_le_triggers dep la c hk N)) _)
  unfold revisionRate
  refine longRun_le_mul_add (C := ENNReal.ofReal initial) ENNReal.ofReal_ne_top fee.toNNReal ?_
  intro T
  let count := fun ω => ENNReal.ofReal
    (revisionCount dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊)
  refine (lintegral_mono (g := fun ω => ENNReal.ofReal initial + ENNReal.ofReal fee * count ω)
    fun ω => (ENNReal.ofReal_le_ofReal (outstanding_prefix dep la c hk hR
      (unifiedWorld dep ω) (N T ω) ⌊T * dep.rate⌋₊)).trans ?_).trans_eq ?_
  · exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_mul hf).le)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

omit [DecidableEq H] in
private theorem gain_saving (gain threshold saving : ℝ) (hs : 0 ≤ saving) :
    min gain threshold + min saving (max 0 (gain - threshold)) =
      min gain (threshold + saving) := by
  rcases le_total gain threshold with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), min_eq_right hs, add_zero,
      min_eq_left (h.trans (le_add_of_nonneg_right hs))]
  rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h), ← min_add_add_left,
    show threshold + (gain - threshold) = gain by ring, min_comm]

omit [DecidableEq H] in
/-- Only the part below the delay-balance cap reduces the refill
allowance. This saving is per commitment, including zero tenure. -/
theorem fillAllowance_add_credit (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (increase residual budget hold credit : ℝ) (hd : 0 ≤ p.knobs.ermRoundDur) (hc : 0 ≤ credit) :
    let saving := fillCredit cfg p increase residual budget hold credit
    0 ≤ saving ∧ saving ≤ p.knobs.ermRoundDur * credit ∧
      fillAllowance cfg p increase residual budget hold + saving =
        fillAllowance cfg p increase residual (budget + credit) hold := by
  let m := p.weights.missed * cfg.rate
  let cap := m * increase
  let charge := p.knobs.ermRoundDur * (budget - hold) + m * residual
  let refund := p.knobs.ermRoundDur * credit
  have hs : 0 ≤ refund := mul_nonneg hd hc
  have he : cap - min cap charge = max 0 (cap - charge) := by
    rcases le_total cap charge with h | h
    · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
    rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  change 0 ≤ min refund (cap - min cap charge) ∧ min refund (cap - min cap charge) ≤ refund ∧
    min cap charge + min refund (cap - min cap charge) =
      min cap (p.knobs.ermRoundDur * (budget + credit - hold) + m * residual)
  rw [he, gain_saving cap charge refund hs]
  refine ⟨le_min hs (le_max_left ..), min_le_left .., congrArg (min cap) ?_⟩
  unfold charge refund
  ring

omit [DecidableEq H] in
/-- For a fixed history and proposal the saving stops at the available
gain. No stability of playback or independence of reports is assumed. -/
theorem switchBudget_add_retentionCredit [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (best : Fin R → ℝ) (initial gain : ℝ) :
    let credit := retentionCredit cfg p prev best gain
    let threshold := jumpThreshold cfg p prev best
    let reserve := retentionReserve cfg p prev best
    let price := retentionPrice cfg p prev best
    0 ≤ credit ∧ credit ≤ reserve - price ∧
    switchBudget prev.isEmpty initial threshold gain + credit =
      switchBudget prev.isEmpty initial (threshold - price + reserve) gain := by
  intro credit threshold reserve price
  have hs : 0 ≤ (1 - retentionShare p) * reserve :=
    mul_nonneg (sub_nonneg.mpr (retentionShare_bounds p).2) (retentionReserve_nonneg ..)
  have he : reserve - price = (1 - retentionShare p) * reserve := by
    change reserve - retentionShare p * reserve = _
    ring
  rw [he]
  by_cases hp : prev.isEmpty = true
  · have h : credit = 0 := by unfold credit retentionCredit; rw [ite_eq_left hp]; rfl
    rw [h, add_zero]
    exact ⟨le_rfl,hs,by simp only [switchBudget,hp,↓reduceIte]⟩
  have hc : credit = min ((1 - retentionShare p) * reserve) (max 0 (gain - threshold)) := by
    unfold credit retentionCredit
    rw [ite_eq_right hp]
    rfl
  rw [hc]
  refine ⟨le_min hs (le_max_left ..), min_le_left .., ?_⟩
  unfold switchBudget
  rw [ite_eq_right hp, ite_eq_right hp]
  change min gain threshold + _ = min gain (threshold - price + reserve)
  rw [show threshold - price + reserve = threshold + (1 - retentionShare p) * reserve by
    rw [← he]; ring]
  exact gain_saving _ _ _ hs

/-- Hold the reports, selected commands, cap-search saving and paid
retention fixed. Change only the reserve in the gross switch allowance. -/
def reserveAllowance [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ × ℝ :=
  let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
  let best := chooseBayesErm cfg p edges tgt win
  let gain := score (previousGrid p prev) - score best
  let initial := initialPrice cfg p (probeRenewal cfg p edges) prev best
  let full := jumpThreshold cfg p prev best - retentionPrice cfg p prev best +
    retentionReserve cfg p prev best
  let raw := chooseLevelsHystRaw cfg p edges tgt win prev
  (switchBudget prev.isEmpty initial full gain - refinementCredit cfg p edges tgt win prev -
    paidRetention cfg p prev raw + recoveryShortfall cfg p edges tgt win prev,
    retentionCredit cfg p prev best gain)

theorem switchAllowance_add_credit [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let a := reserveAllowance cfg p edges tgt win prev
    0 ≤ a.2 ∧ switchAllowance cfg p edges tgt win prev + a.2 = a.1 := by
  let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
  let best := chooseBayesErm cfg p edges tgt win
  have hc := switchBudget_add_retentionCredit cfg p prev best
    (initialPrice cfg p (probeRenewal cfg p edges) prev best) (score (previousGrid p prev) - score best)
  refine ⟨hc.1, ?_⟩
  dsimp only [reserveAllowance, switchAllowance, baseSwitchAllowance]
  have transfer {a b d : ℝ} (credit fee short : ℝ) (h : a + b = d) :
      a - credit - fee + short + b = d - credit - fee + short := by
    rw [← h]
    ring
  exact transfer _ _ _ hc.2.2

/-- Gross comparison before amortizing the reserve, and the credit
earned by amortizing it on the same reported window. Both are weighted
by the fraction of source blocks actually served by this commitment. -/
def reserveComparison [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (w : World H R) (lo hi N n : ℕ) (j : Fin R → ℕ) : ℝ × ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  let a := reserveAllowance cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
  let d := deliveryComparison dep la c kn w lo hi N n j
  (d.pricedBound + d.weight * (a.1 - d.hold), d.weight * a.2)

theorem deliveryComparison_add_credit [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (w : World H R) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    let a := reserveComparison dep la c kn w lo hi N n j
    0 ≤ a.2 ∧ d.switchBound + a.2 = a.1 := by
  intro d a
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  let b := reserveAllowance cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
  obtain ⟨hb,he⟩ := switchAllowance_add_credit cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
  have hw : 0 ≤ d.weight := by
    dsimp only [d, deliveryComparison]
    split
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact le_rfl
  refine ⟨mul_nonneg hw hb, ?_⟩
  change d.pricedBound + d.weight * (d.switchCap - d.hold) + d.weight * b.2 =
    d.pricedBound + d.weight * (b.1 - d.hold)
  rw [add_assoc, ← mul_add, sub_add_eq_add_sub]
  by_cases h : d.weight = 0
  · rw [h, zero_mul, zero_mul]
  have hcap : d.switchCap =
      switchAllowance cfg p t.edges t.lastTarget (decisionStats p s t) s.levels := by
    dsimp only [d, deliveryComparison] at h ⊢
    split
    · rfl
    rename_i hx
    rw [ite_eq_right hx] at h
    exact (h rfl).elim
  rw [hcap, show _ + b.2 = b.1 from he]

/-- Unconditional joint comparison on the actual sender trajectory.
Subtract the capped, nonnegative credit before taking the positive part.
This uses no assumption about future delivery performance. -/
theorem unified_deliveryComparison_reserve_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lo hi N : UnifiedSpace H R → ℕ)
    (j : UnifiedSpace H R → ℕ → Fin R → ℕ) :
    let row := fun ω n =>
      deliveryComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)
    let a := fun ω n =>
      reserveComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)
    let net := ∫⁻ ω, ENNReal.ofReal ((∑ n ∈ Finset.range (N ω), (a ω n).1) -
      ∑ n ∈ Finset.range (N ω), (a ω n).2) ∂unifiedMeasure
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (row ω n).withBuffer) ∂unifiedMeasure) ≤ net ∧
    net ≤ ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (a ω n).1) ∂unifiedMeasure := by
  intro row a net
  have he (ω n) : 0 ≤ (a ω n).2 ∧ (row ω n).switchBound + (a ω n).2 = (a ω n).1 :=
    deliveryComparison_add_credit dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)
  constructor
  · refine (unified_deliveryComparison_withBuffer_le dep la c hk lo hi N j).trans
      (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun n _ => le_sub_iff_add_le.mpr (he ω n).2.le
  exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (sub_le_self _
    (Finset.sum_nonneg fun n _ => (he ω n).1))

end Renewal

end Unisono.Solutions.Tight
