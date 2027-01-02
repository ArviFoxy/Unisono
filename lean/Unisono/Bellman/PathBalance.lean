-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.RequestBuffer
public import Unisono.Bellman.ProbeDelivery
import Unisono.Bellman.Forward
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightStatic
import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
import Unisono.Solutions.Adaptive.UnifiedFullPriorDelays

/-!
# Propagation charged against received frames

Separate the propagation part of the receiver's synchronization allowance
from the excess on each frame. On routes already charged for all blocks,
first crossings can pay part of the allowance. Limit that transfer to the
value of a crossing at the slowest capture rate, and return the amount
spent to the joint service and timing comparison.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.PathBalance
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt baseSplit)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open Supply Supply.Deadline ProbeGrid

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (cuts : Fin R → Transit.Gates ℝ) (a : ℝ)
  (p : UnifiedSpace H R) (j : Fin R)

local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "W" => unifiedWorld dep
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "E" => Real.exp maxClockLogRate
local notation "gate" => exclusionThreshold tp
local notation "u₀" => ((E - 1) / 2)
local notation "a₀" r:max => (E * radius cfg tp r 0)
local notation "wide" r:max ω:max => covered dep r (Transit.Gates.longest (cuts r)) ω

def rate (c : Weights) (a : ℝ) : ℝ := c.sync * ProbeBand.receiverPart a 1
local notation "L" => rate c a
local notation "A" r:max => pathFunding cfg tp r L

omit pop support in
private theorem rate_nonneg (ha : 0 < a) : 0 ≤ L := by
  change 0 ≤ (c.sync : ℝ) * ((1 + 1 / a) * 1)
  positivity

omit pop support in
private theorem rate_eq : ENNReal.ofReal L = ProbeBand.clockPrice c a := by
  rw [rate,ENNReal.ofReal_mul c.sync.coe_nonneg,ENNReal.ofReal_coe_nnreal]
  rfl

omit pop support in
private theorem drift_nonneg : 0 ≤ u₀ :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp maxClockLogRate_pos.le)) zero_le_two

omit pop support in
include hk in
private theorem base_nonneg : 0 ≤ a₀ j :=
  mul_nonneg (Real.exp_pos _).le (radius_nonneg dep la c hk j le_rfl)

omit pop support in
private theorem funding_eq :
    A j = min (L * (a₀ j)^2) (c.missed / (1 + kn.speedBound) * (dep.rate / E)) := by
  rw [pathFunding, energy_eq, maxClockLogRateK_eq]
  rfl

omit pop support in
include hk in
private theorem funding_nonneg (ha : 0 < a) : 0 ≤ A j := by
  rw [funding_eq]
  exact le_min (mul_nonneg (rate_nonneg c a ha) (sq_nonneg _))
    (mul_nonneg (div_nonneg c.missed.coe_nonneg (add_nonneg zero_le_one hk.speedBound_nonneg))
      (div_nonneg dep.rate_pos.le (Real.exp_pos _).le))

variable (kn) in
/-- Midpoint error allowed by the base path, before any late replies. -/
def pathSize (r : Fin R) (ω : U) : ℝ :=
  if dep.host r = dep.sender then 0 else
    a₀ r + u₀ * gatedRtt dep.sender (dep.host r) gate ω +
      |staticOffset dep.sender (dep.host r) gate ω|

local notation "sizeAt" r:max ω:max => pathSize dep la c kn r ω

omit support in
private theorem size_measurable : Measurable (pathSize dep la c kn j) := by
  unfold pathSize
  split
  · exact measurable_const
  exact (measurable_const.add (measurable_const.mul
    ((measurable_admittedRtt ..).comp measurable_fst))).add (measurable_staticOffset ..).abs

omit support in
private theorem base_le_size : a₀ j ≤ sizeAt j p := by
  unfold pathSize
  split
  · next h =>
      rw [radius,ite_eq_left (show (cfg).host j = (cfg).sender from h)]
      exact (mul_zero E).le
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (mul_nonneg drift_nonneg (admittedRtt_nonneg ..))) (abs_nonneg _)

include hk in
private theorem credit_le {n : ℕ} (hj : j ∈ active dep la c kn p n) :
    pathCredit dep la c kn j p ≤ (sizeAt j p)^2 := by
  by_cases hr : dep.host j = dep.sender
  · rw [pathCredit,coveredPath,ite_eq_left (show (cfg).host j = (cfg).sender from hr)]
    exact sq_nonneg _
  have hg : baseRtt (extractHyper p.1) dep.sender (dep.host j) ≤ gate :=
    le_of_not_gt fun h => inactive_of_excluded dep la c kn p j hr h n hj
  have he : sizeAt j p + E * propagationCredit dep p (dep.host j) =
      a₀ j + E * (baseRtt (extractHyper p.1) dep.sender (dep.host j) / 2) := by
    simp only [pathSize,ite_eq_right hr,gatedRtt,admittedRtt,staticOffset,ite_eq_left hg]
    let t := baseRtt (extractHyper p.1) dep.sender (dep.host j)
    let f := baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host j)
    change _ + E * (Real.exp (-maxClockLogRate) * (t/2 - |(f-1/2)*t|)) = _
    rw [← mul_assoc E,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    dsimp only [t,f]
    ring
  rw [pathCredit,coveredPath,ite_eq_right (show (cfg).host j ≠ (cfg).sender from hr)]
  let f := ProbeBand.oneWay p dep.sender (dep.host j)
  let b := ProbeBand.oneWay p (dep.host j) dep.sender
  let x := max 0 (radius cfg tp j 0 + min ((tp).syncBudget+(tp).syncBudget) (f+b) / (1+1) -
    ProbeBand.travel (min f b))
  change ProbeBand.energy x x ≤ _
  rw [ProbeBand.energy,maxClockLogRateK_eq]
  change (E * max x x) * (E * max x x) ≤ _
  rw [max_self,← sq]
  refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (le_max_left ..)) ?_ 2
  unfold f b
  rw [ProbeBand.oneWay_add,ProbeBand.min_travel,one_add_one_eq_two,
    mul_max_of_nonneg _ _ (Real.exp_pos _).le,mul_zero,mul_sub,mul_add]
  refine max_le ((base_nonneg dep la c hk j).trans (base_le_size dep la c p j)) ?_
  rw [sub_le_iff_le_add,he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (min_le_right ..) zero_le_two) (Real.exp_pos _).le)

include hk in
theorem moment_bound (pairs : ℕ) :
    0 ≤ pathMoment cfg tp j Real.pi pairs ∧
    (∫⁻ ω, ENNReal.ofReal ((sizeAt j ω)^2) ∂μ) ≤
      ENNReal.ofReal (pathMoment cfg tp j Real.pi pairs) := by
  by_cases h : dep.host j = dep.sender
  · rw [pathMoment,ite_eq_left (show (cfg).host j = (cfg).sender from h)]
    refine ⟨le_rfl, ?_⟩
    simp only [pathSize,ite_eq_left h,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero,
      lintegral_zero,zero_le]
  have hg : 0 < gate := lt_of_lt_of_le (add_pos (tightParams_syncBudget_pos dep la c hk)
    (tightParams_syncBudget_pos dep la c hk)) (le_max_left ..)
  rw [pathMoment,ite_eq_right (show (cfg).host j ≠ (cfg).sender from h),maxClockLogRateK_eq,
    show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  simp only [pathSize,ite_eq_right h]
  exact directionalMoment_bound (R := R) (Ne.symm h) hg (base_nonneg dep la c hk j) drift_nonneg pairs

variable (kn) in
def funded (r : Fin R) (ω : U) : ℝ≥0∞ := if wide r ω then ENNReal.ofReal (A r) else 0

local notation "paid" r:max ω:max => funded dep la c kn cuts a r ω
local notation "gross" r:max ω:max => (ENNReal.ofReal L * ENNReal.ofReal ((sizeAt r ω)^2))

variable (kn) in
def net (r : Fin R) (ω : U) (_ : ℕ) : ℝ≥0∞ := gross r ω - paid r ω

omit support in
include hk in
private theorem funded_le (ha : 0 < a) : paid j p ≤ gross j p := by
  unfold funded
  split
  · have hl := rate_nonneg c a ha
    rw [← ENNReal.ofReal_mul hl,funding_eq]
    exact ENNReal.ofReal_le_ofReal ((min_le_left ..).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (base_nonneg dep la c hk j) (base_le_size dep la c p j) 2) hl))
  exact zero_le

include hk in
private theorem funding_mass (ha : 0 < a) (hc : 0 < (cuts j).longest) (pairs : ℕ) :
    ENNReal.ofReal (A j * longRttMass Real.pi (cuts j).longest pairs) ≤ ∫⁻ ω, paid j ω ∂μ := by
  have hn := funding_nonneg dep la c hk a j ha
  by_cases h : dep.host j = dep.sender
  · have hz : A j = 0 := by
      refine le_antisymm ?_ hn
      rw [funding_eq,radius,ite_eq_left (show (cfg).host j = (cfg).sender from h)]
      refine (min_le_left ..).trans ?_
      change L * (E * 0)^2 ≤ 0
      rw [mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    rw [hz,zero_mul,ENNReal.ofReal_zero]
    exact zero_le
  let hit (θ : HyperSpace H R) : ℝ≥0∞ :=
    if (cuts j).longest < baseRtt (extractHyper θ) dep.sender (dep.host j) then 1 else 0
  have hm : Measurable hit := Measurable.ite
    (measurableSet_lt measurable_const (measurable_baseRtt_hyper ..)) measurable_const measurable_const
  rw [ENNReal.ofReal_mul hn]
  refine (mul_le_mul_right (longRttMass_le (R := R) (Ne.symm h) hc pairs) _).trans ?_
  change ENNReal.ofReal (A j) * (∫⁻ θ, hit θ ∂hyperMeasure) ≤ _
  rw [← lintegral_unified_fst hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  simp only [hit,funded,covered,and_iff_right h,mul_ite,mul_one,mul_zero,le_refl]

include hk in
/-- A bound under the full law, with the path probability evaluated
before subtracting. This requires no independence between the length
of a route and the receiver's participation. -/
theorem net_charge (ha : 0 < a) (hc : 0 < (cuts j).longest) (pairs : ℕ) :
    Charge dep (net dep la c kn cuts a j)
      (pathBill cfg tp j Real.pi L (cuts j).longest pairs) := by
  obtain ⟨hm,hi⟩ := moment_bound dep la c hk j pairs
  have hl := rate_nonneg c a ha
  have hi' : (∫⁻ ω, gross j ω ∂μ) ≤ ENNReal.ofReal (L * pathMoment cfg tp j Real.pi pairs) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hl]
    exact mul_le_mul_right hi _
  have hf : Measurable (funded dep la c kn cuts a j) := Measurable.ite
    (covered_measurable dep j _) measurable_const measurable_const
  obtain ⟨hn,hb⟩ := deduct_integral (mul_nonneg hl hm) hi'
    (funding_mass dep la c hk cuts a j ha hc pairs) hf
    (fun ω => funded_le dep la c hk cuts a ω j ha)
  refine ⟨hn,fun _ => (measurable_const.mul
    ((size_measurable dep la c (kn := kn) j).pow_const 2).ennreal_ofReal).sub hf,?_⟩
  exact (longRun_accruedFrames_const_le dep (Z := fun ω => gross j ω - paid j ω)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)).trans hb

local notation "invR" => (R : ℝ≥0∞)⁻¹
local notation "live" ω:max n:max => active dep la c kn ω n
local notation "excess" ω:max n:max => jointExcess dep la c kn ω n
local notation "fixed" ω:max n:max => (invR * ∑ r, net dep la c kn cuts a r ω n)
local notation "transfer" ω:max n:max => (∑ r ∈ live ω n, paid r ω)

include hk in
private theorem price_cover (ha : 0 < a) (n : ℕ) :
    ENNReal.ofReal L * ENNReal.ofReal (∑ r ∈ live p n, pathCredit dep la c kn r p) ≤
      (∑ r, net dep la c kn cuts a r p n) + transfer p n := by
  refine (mul_le_mul_right (ofReal_sum_le _ _) _).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (add_le_add
    (sum_le_univ_sum_of_nonneg (s := live p n) (fun _ => zero_le)) le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  rw [net,tsub_add_cancel_of_le (funded_le dep la c hk cuts a p r ha)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (credit_le dep la c hk p r hr)) _

include hk in
private theorem frame_le (ha : 0 < a) (hR : 0 < R) (n : ℕ) :
    ProbeBand.clockPrice c a * ENNReal.ofReal (ProbeBand.jointEnergy dep la c kn p n) ≤
      fixed p n + (ENNReal.ofReal L * (invR * excess p n) + invR * transfer p n) := by
  let e := syncShare R (live p n).card * ∑ r ∈ live p n, receiverEnergy dep la c kn r p n
  let b := ∑ r ∈ live p n, pathCredit dep la c kn r p
  have he : ENNReal.ofReal e ≤ ENNReal.ofReal b + excess p n := by
    have h : e ≤ b + max 0 (e - b) := sub_le_iff_le_add'.mp (le_max_right ..)
    exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le ..)
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  rw [← rate_eq,ProbeBand.jointEnergy_eq,ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
    ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_natCast,mul_left_comm]
  refine (mul_le_mul_right (mul_le_mul_right he (ENNReal.ofReal L)) invR).trans ?_
  rw [mul_add]
  refine (mul_le_mul_right (add_le_add (price_cover dep la c hk cuts a p ha n) le_rfl) invR).trans ?_
  rw [mul_add,mul_add,mul_left_comm invR (ENNReal.ofReal L),add_assoc,add_comm (invR * transfer p n)]

variable (kn) in
/-- Count a source frame once per speaker, even across repeated restarts. -/
def spentBy (T : Time) (ω : U) (r : Fin R) : ℝ≥0∞ :=
  (heardFrames dep la c kn ω r T : ℝ≥0∞) * (paid r ω * ENNReal.ofReal (E / dep.rate))

variable (kn) in
def spent (T : Time) (ω : U) : ℝ≥0∞ := invR * ∑ r, spentBy dep la c kn cuts a T ω r

variable (kn) in
def overrun (T : Time) (ω : U) : ℝ≥0∞ :=
  ENNReal.ofReal L * (W ω).accruedFrames (fun n => invR * excess ω n) T

variable (kn) in
def residual (T : Time) (ω : U) : ℝ≥0∞ :=
  overrun dep la c kn a T ω + spent dep la c kn cuts a T ω

local notation "post" => residual dep la c kn cuts a
local notation "playsAt" ω:max r:max => CodedSolution.plays (unifiedTightSolution dep la c kn) (W ω) la r

private theorem heard_eq (T : Time) :
    ((range (Nat.find (capture_end dep p T))).filter fun n => j ∈ live p n).card =
      heardFrames dep la c kn p j T := by
  let N := Nat.find (capture_end dep p T)
  let f := playsAt p j
  have he : ((range N).filter fun n => j ∈ live p n) =
      (range N).filter fun n => PlaysFrame f n := by
    ext n
    rw [mem_filter,mem_filter,active,mem_listeners]
  change ((range N).filter fun n => j ∈ live p n).card = N - neverPlayed f N
  rw [he,neverPlayed]
  have hc : ((range N).filter fun n => PlaysFrame f n).card +
      ((range N).filter fun n => ¬ PlaysFrame f n).card = N :=
    (card_filter_add_card_filter_not (PlaysFrame f)).trans (card_range N)
  omega

private theorem transfer_le (T : Time) :
    invR * (W p).accruedFrames (fun n => transfer p n) T ≤ spent dep la c kn cuts a T p := by
  refine mul_le_mul_right ?_ invR
  rw [World.accruedFrames_eq_sum _ _ (capture_end dep p T)]
  let N := Nat.find (capture_end dep p T)
  calc
    _ ≤ ∑ n ∈ range N, ∑ r : Fin R,
        if r ∈ live p n then paid r p * ENNReal.ofReal (E / dep.rate) else 0 := by
      refine sum_le_sum fun n _ => ?_
      have ht := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
      rw [Nat.cast_succ,add_sub_cancel_left,mul_one_div] at ht
      rw [sum_ite_mem,univ_inter,← sum_mul]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ht) _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,heard_eq]
      rfl

include hk in
theorem prefix_le (ha : 0 < a) (hR : 0 < R) (T : Time) :
    ProbeBand.clockPrefix dep la c kn a T p ≤
      (W p).accruedFrames (fun n => fixed p n) T + post T p := by
  rw [residual,overrun]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl
    (transfer_le dep la c cuts a p T)))
  rw [ProbeBand.clockPrefix,World.accruedFrames_weighted,
    ← one_mul ((W p).accruedFrames (fun n => fixed p n) T),
    ← one_mul ((W p).accruedFrames (fun n =>
      ENNReal.ofReal L * (invR * excess p n) + invR * transfer p n) T),
    World.accruedFrames_weighted]
  rw [← zero_add (ProbeBand.clockPrice c a * _),← zero_mul
    ((W p).accruedFrames (fun _ => 0) T), World.accruedFrames_weighted]
  refine World.accruedFrames_mono _ (fun n => ?_) _
  simp only [zero_mul,zero_add,one_mul]
  exact frame_le dep la c hk cuts a p ha hR n

variable (kn) in
def allowance (pairs : ℕ) : ℝ≥0∞ := ENNReal.ofReal (speakerMean
  fun r => pathBill cfg tp r Real.pi L (cuts r).longest pairs)

include hk in
/-- Replace the receiver clock term in any of the playback timing
bounds. The only asymptotic step for the added path charge is the
rate bound on accrued frames with a constant price on each draw. -/
theorem split (ha : 0 < a) (hc : ∀ r, 0 < (cuts r).longest) (hR : 0 < R) (pairs : ℕ)
    {budget : ℝ≥0∞}
    (hs : Balance.TimingSplit dep la c kn (ProbeBand.clockPrefix dep la c kn a) budget) :
    Balance.TimingSplit dep la c kn post (budget + allowance dep la c kn cuts a pairs) := by
  obtain ⟨f,hf,hr,hb⟩ := hs
  have h := Charge.mean hR (fun r => net_charge dep la c hk cuts a r ha (hc r) pairs)
  refine ⟨fun t ω => f t ω + (W ω).accruedFrames (fun n => fixed ω n) t,
    fun t => (hf t).add (h.meas_acc t),?_,fun t ω => ?_⟩
  · simp only [lintegral_add_left (hf _)]
    exact (longRun_add_le _ _).trans (add_le_add hr h.bound)
  rw [add_assoc]
  exact (hb t ω).trans (add_le_add le_rfl (prefix_le dep la c hk cuts a ω ha hR t))

include hk in
private theorem spentBy_le (ha : 0 < a) (T : Time) :
    spentBy dep la c kn cuts a T p j ≤
      c.missed * RequestBuffer.heardCredit dep la c kn cuts T p j := by
  rw [spentBy, funded, RequestBuffer.heardCredit]
  split
  · have hA := funding_nonneg dep la c hk a j ha
    have hr : A j * (E / dep.rate) ≤ ↑c.missed / (1 + kn.speedBound) := by
      have hi : dep.rate / E * (E / dep.rate) = 1 := by
        rw [div_mul_div_comm,mul_comm E dep.rate,div_self (mul_pos dep.rate_pos (Real.exp_pos _)).ne']
      rw [funding_eq]
      refine (mul_le_mul_of_nonneg_right (min_le_right ..)
        (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)).trans_eq ?_
      rw [mul_assoc,hi,mul_one]
    rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul c.missed.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ (c.missed : ℝ) * ((heardFrames dep la c kn p j T : ℝ) / (1 + kn.speedBound))
    refine (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans_eq ?_
    rw [← mul_div_assoc,mul_comm _ (c.missed : ℝ),mul_div_assoc]
  · rw [zero_mul,mul_zero,mul_zero]

local notation "available" t:max ω:max => (Balance.unitPrice R c *
  ∑ r, RequestBuffer.heardCredit dep la c kn cuts t ω r)

include hk in
/-- The transfer cannot exhaust more than the first-crossing credit
on fully charged routes. This holds before taking any expectations. -/
theorem spent_le (ha : 0 < a) (T : Time) :
    spent dep la c kn cuts a T p ≤ available T p := by
  rw [spent,Balance.unitPrice,mul_comm (c.missed : ℝ≥0∞),mul_assoc,mul_sum _ _ (c.missed : ℝ≥0∞)]
  exact mul_le_mul_right (sum_le_sum fun r _ => spentBy_le dep la c hk cuts a p r ha T) _

variable [Fintype H] (τs : Fin R → ℝ) (hb : tightFreshAudioBudgetOk dep la c kn)

include hb in
/-- Only unpaid short-route service and excess after using the remaining
crossing credit are needed for the upper rate. The positive part stays
inside the integral, without assuming any service or clock success rate. -/
theorem cost_le (ha : 0 < a) :
    RequestBuffer.clockCost dep la c hk τs cuts post ≤ longRun fun t =>
      ∫⁻ ω, Balance.unitPrice R c * (∑ r,
        RequestBuffer.shortExposure dep la c hk τs cuts t ω r) +
        (overrun dep la c kn a t ω - (available t ω - spent dep la c kn cuts a t ω)) ∂μ := by
  refine (RequestBuffer.clockCost_le dep la c hk τs hb cuts post).trans ?_
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun ω => add_le_add le_rfl ?_
  have h := spent_le dep la c hk cuts a ω ha t
  rw [residual,tsub_le_iff_right]
  refine le_trans (add_le_add (le_tsub_add (b := overrun dep la c kn a t ω)
    (a := available t ω - spent dep la c kn cuts a t ω)) le_rfl) ?_
  rw [add_assoc,tsub_add_cancel_of_le h]

end Unisono.Solutions.Tight.Bellman.PathBalance
