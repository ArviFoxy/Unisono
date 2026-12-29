-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timer

/-!
# Positive value of an alternative timer command

The sender knows its signed forecast and the two possible refills. Price
the most it could gain from a nominal change of pace on those commands.
The remaining term charges only the part of the conditional advantage
above that estimate. It retains the effects of all future actions.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer.Refill

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ}

section Motion
variable [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)

private theorem room (z : ℝ) :
    (pacedFill cfg p z).room ∈ Set.Icc 0 (pacedFill cfg p (drainStep p)).room := by
  change (if allowDownwardJump cfg p then (0:ℝ) else max 0 (min z (drainStep p))) ∈
    Set.Icc 0 (if allowDownwardJump cfg p then 0 else max 0 (min (drainStep p) (drainStep p)))
  split
  · exact ⟨le_rfl,le_rfl⟩
  rw [min_self]
  exact ⟨le_max_left ..,max_le_max le_rfl (min_le_right ..)⟩

/-- In the two half-round calculation the best split between paced
motion and refill pays for both changes in velocity. The quadratic
remainder measures the loss from any other feasible split. -/
theorem best (z x : ℝ) (hx : x ∈ Set.Icc 0 (pacedFill cfg p z).room) :
    let a := pacedFill cfg p z
    let m := p.weights.missed * cfg.rate / p.knobs.ermRoundDur
    m*x - a.quadratic*x^2 + a.quadratic*(x-a.step)^2 ≤ refillCredit cfg p z := by
  intro a m
  have he : m*x - a.quadratic*x^2 = a.gain x := by
    change _ = -(x*(-m+x*a.quadratic))
    ring
  rw [he]
  exact Rise.best (q := a) (le_max_left ..) hx

local notation "C" => refillCredit cfg p (drainStep p)

theorem credit_bounds (z : ℝ) : refillCredit cfg p z ∈ Set.Icc 0 (C) := by
  let a := pacedFill cfg p z
  have h := room cfg p z
  have hx := Rise.step_mem (q := a) h.1
  have hq : 0 ≤ a.quadratic := le_max_left ..
  constructor
  · refine le_trans ?_ (best cfg p z 0 ⟨le_rfl,h.1⟩)
    rw [mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,zero_add]
    exact mul_nonneg hq (sq_nonneg _)
  have hy := Rise.best (q := pacedFill cfg p (drainStep p)) (x := a.step) hq
    ⟨hx.1,hx.2.trans h.2⟩
  exact (le_add_of_nonneg_right (mul_nonneg hq (sq_nonneg _))).trans hy

/-- One average over speakers. The opening schedule earns no credit,
and any rebate already posted by the controller is deducted. -/
theorem schedule_bounds (old lv : List (Fin R × ℝ)) : paceCredit cfg p old lv ∈ Set.Icc 0 (C) := by
  have hc : 0 ≤ (C) := (credit_bounds cfg p _).1
  unfold paceCredit
  split
  · exact ⟨le_rfl,hc⟩
  dsimp only
  rw [foldl_sum_finRange]
  let z := fun r => assocGet lv r 0 - assocGet old r 0
  let x := fun r => assocGet lv r (0 : ℝ)
  let d := max 0 (bufferCost cfg p old x - (jumpThreshold cfg p old x - retentionPrice cfg p old x))
  change max 0 ((∑ r, refillCredit cfg p (z r)) - d) / ((max 1 R : ℕ) : ℝ) ∈ _
  have hr : (0:ℝ) < ((max 1 R : ℕ) : ℝ) := by positivity
  refine ⟨div_nonneg (le_max_left ..) hr.le,(div_le_iff₀ hr).mpr ?_⟩
  refine max_le (mul_nonneg hc hr.le) ((sub_le_self _ (show 0 ≤ d from le_max_left ..)).trans ?_)
  refine (sum_le_sum fun r _ => (credit_bounds cfg p (z r)).2).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right ..)) hc

end Motion

/-- Exact maximum over a shared fraction of the two nominal credits.
The zero and full credits are themselves feasible choices of fraction. -/
theorem fractional (m y i a ρ : ℝ) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) :
    max 0 (min m (y + ρ * (a-i))) ≤ paceOpportunity m y i a ∧
    paceOpportunity m y i a =
      max (max 0 (min m y)) (max 0 (min m (y + (a-i)))) := by
  change _ ≤ max 0 (min m (y + max 0 (a-i))) ∧ max 0 (min m (y + max 0 (a-i))) = _
  rcases le_total (a-i) 0 with h|h
  · rw [max_eq_left h,add_zero]
    exact ⟨max_le_max le_rfl (min_le_min le_rfl (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hρ.1 h))), (max_eq_left (max_le_max le_rfl
        (min_le_min le_rfl (add_le_of_nonpos_right h)))).symm⟩
  rw [max_eq_right h]
  exact ⟨max_le_max le_rfl (min_le_min le_rfl (add_le_add le_rfl
    (mul_le_of_le_one_left h hρ.2))), (max_eq_right
      (max_le_max le_rfl (min_le_min le_rfl (le_add_of_nonneg_right h)))).symm⟩

/-- Net benefit of the proposal over the issued command. The same
fraction of pace applies to both commands. Either command's possible
additional break can be partially or wholly absorbed. -/
def gains (y i a : ℝ) (cuts : ℝ × ℝ) : Set ℝ :=
  {z | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc 0 cuts.1, ∃ t ∈ Set.Icc 0 cuts.2,
    z = y + ρ * (a-i) + s - t}

/-- The two endpoints are attained, including when the alternative
has less pace credit. The uncertainty set concerns the forecast only. -/
theorem timerRegrets_spec (y i a : ℝ) (cuts : ℝ × ℝ)
    (hi : 0 ≤ cuts.1) (ha : 0 ≤ cuts.2) :
    let r := timerRegrets y i a cuts
    IsGreatest ((fun z => max 0 z) '' gains y i a cuts) r.1 ∧
    IsGreatest ((fun z => max 0 (-z)) '' gains y i a cuts) r.2 := by
  let u := y + max 0 (a-i) + cuts.1
  let l := y + min 0 (a-i) - cuts.2
  have hb (z : ℝ) (hz : z ∈ gains y i a cuts) : z ∈ Set.Icc l u := by
    obtain ⟨ρ,hρ,s,hs,t,ht,rfl⟩ := hz
    unfold l u
    rcases le_total 0 (a-i) with h|h
    · rw [max_eq_right h,min_eq_left h,Set.mem_Icc]
      constructor <;> linarith only [mul_nonneg hρ.1 h,mul_le_of_le_one_left h hρ.2,
        hs.1,hs.2,ht.1,ht.2]
    rw [max_eq_left h,min_eq_right h,Set.mem_Icc]
    constructor <;> linarith only [mul_nonpos_of_nonneg_of_nonpos hρ.1 h,
      mul_le_mul_of_nonpos_right hρ.2 h,hs.1,hs.2,ht.1,ht.2]
  have hu : u ∈ gains y i a cuts := by
    refine ⟨if 0 ≤ a-i then 1 else 0, ?_,cuts.1,⟨hi,le_rfl⟩,0,⟨le_rfl,ha⟩,?_⟩
    · split <;> simp
    unfold u
    split
    next h => rw [max_eq_right h,one_mul,sub_zero]
    next h => rw [max_eq_left (le_of_not_ge h),zero_mul,sub_zero]
  have hl : l ∈ gains y i a cuts := by
    refine ⟨if a-i ≤ 0 then 1 else 0, ?_,0,⟨le_rfl,hi⟩,cuts.2,⟨ha,le_rfl⟩,?_⟩
    · split <;> simp
    unfold l
    split
    next h => rw [min_eq_right h,one_mul,add_zero]
    next h => rw [min_eq_left (le_of_not_ge h),zero_mul,add_zero,add_zero]
  refine ⟨⟨⟨u,hu,rfl⟩,?_⟩,⟨⟨l,hl,rfl⟩,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact max_le_max le_rfl (hb z hz).2
  rintro _ ⟨z,hz,rfl⟩
  exact max_le_max le_rfl (neg_le_neg (hb z hz).1)

/-- Exact minimax choice and excess worst regret of the issued
command among these two deterministic choices. Ties keep the issue. -/
theorem timerKeepGap_spec (r : ℝ × ℝ) :
    (if preferProposal r then r.2 else r.1) = min r.1 r.2 ∧
    r.1 = min r.1 r.2 + timerKeepGap r := by
  change (if decide (r.2 < r.1) then r.2 else r.1) = _ ∧
    r.1 = min r.1 r.2 + max 0 (r.1 - r.2)
  by_cases h : r.2 < r.1
  · rw [ite_eq_left (decide_eq_true h),min_eq_right h.le,max_eq_right (sub_nonneg.mpr h.le)]
    exact ⟨rfl,by ring⟩
  rw [ite_eq_right (mt of_decide_eq_true h),min_eq_left (le_of_not_gt h),
    max_eq_left (sub_nonpos.mpr (le_of_not_gt h)),add_zero]
  exact ⟨rfl,rfl⟩

/-- Transfer only the *nominal* positive opportunity. The issued
command's own break risk can only increase the reported gap. -/
private theorem regret_transfer {C d : ℝ} (m y i a : ℝ) (cuts : ℝ × ℝ)
    (hi : i ∈ Set.Icc 0 C) (ha : a ∈ Set.Icc 0 C)
    (hx : 0 ≤ cuts.1) (hb : cuts.2 ∈ Set.Icc 0 d) :
    paceOpportunity m y i a - timerKeepGap (timerRegrets y i a cuts) ≤ (C+d)/2 := by
  let x := y + max 0 (a-i)
  let z := y + min 0 (a-i)
  have hwidth : x-z ≤ C := by
    unfold x z
    rcases le_total 0 (a-i) with h|h
    · rw [max_eq_right h,min_eq_left h]
      linarith only [ha.2,hi.1]
    rw [max_eq_left h,min_eq_right h]
    linarith only [hi.2,ha.1]
  let k := max 0 (x+cuts.1)
  let s := max 0 (-(z-cuts.2))
  let gap := max 0 (k-s)
  have hg : 0 ≤ gap := le_max_left ..
  have hk : x+cuts.1 ≤ k := le_max_right ..
  have hgap : k-s ≤ gap := le_max_right ..
  have hC := hi.1.trans hi.2
  have hd := hb.1.trans hb.2
  change max 0 (min m x) - gap ≤ (C+d)/2
  refine sub_le_iff_le_add.mpr (max_le (by linarith only [hg,hC,hd]) ((min_le_right ..).trans ?_))
  rcases le_total (-(z-cuts.2)) 0 with h|h
  · have hs : s = 0 := max_eq_left h
    linarith only [hs,hgap,hk,hx,hC,hd]
  have hs : s = -(z-cuts.2) := max_eq_right h
  linarith only [hs,hgap,hk,hx,hwidth,hg,hb.2]

open Unisono.Solutions.Adaptive.UnifiedBoundKernel
variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  [Fintype H]

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate
local notation "C" => refillCredit (cfg) (params) (drainStep (params))

/-- Part of the gain assigned to the retained sender state. Only an actual
commitment can earn credit. No hypothesis on forecast accuracy is required. -/
structure Estimate where
  read : ℕ → UnifiedSpace H R → ℝ
  observable (j : ℕ) : Measurable[memory dep la c hk j] (read j)
  bounds (j : ℕ) (p : UnifiedSpace H R) :
    read j p ∈ Set.Icc 0 (if active dep la c hk j p then (M) else 0)

variable (q : Estimate dep la c hk)

section Sender
variable (j : ℕ)

def posted (p : UnifiedSpace H R) : ℝ := max 0 (min (M) (readout dep la c hk j p))

/-- Per speaker and per second, on precisely the two schedules seen
by the sender. A handover without a commitment contributes zero. -/
def forecast (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk j p then
    let u := retained dep la c (kn := kn) (view dep la c hk j p)
    let alt := timerProposal (cfg) (params) u.1 u.2
    paceOpportunity (M) (prediction dep la c (kn := kn) u)
      (paceCredit (cfg) (params) u.1.levels u.2.levels)
      (paceCredit (cfg) (params) u.1.levels alt)
  else 0

theorem forecast_observable :
    Measurable[memory dep la c hk j] (forecast dep la c hk j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let state := retained dep la c (kn := kn) ∘ view dep la c hk j
  have hm : Measurable[memory dep la c hk j] state := comap_measurable _
  have h := measurable_timerPrices (cfg) (params)
  exact Measurable.ite (active_observable dep la c hk j)
    (measurable_const.max (measurable_const.min ((h.1.comp hm).add
      (measurable_const.max ((h.2.2.comp hm).sub (h.2.1.comp hm)))))) measurable_const

theorem forecast_bounds (p : UnifiedSpace H R) :
    let f := forecast dep la c hk j p
    let y := posted dep la c hk j p
    f ∈ Set.Icc 0 (if active dep la c hk j p then (M) else 0) ∧
    f-y ∈ Set.Icc 0 (if active dep la c hk j p then (C) else 0) := by
  have hp : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  dsimp only [forecast,posted,readout]
  split
  · let u := retained dep la c (kn := kn) (view dep la c hk j p)
    let alt := timerProposal (cfg) (params) u.1 u.2
    let d := max 0 (paceCredit (cfg) (params) u.1.levels alt -
      paceCredit (cfg) (params) u.1.levels u.2.levels)
    let y := prediction dep la c (kn := kn) u
    have hc := schedule_bounds (cfg) (params) u.1.levels alt
    have hd : d ≤ (C) := max_le (hc.1.trans hc.2)
      ((sub_le_self _ (schedule_bounds (cfg) (params) u.1.levels u.2.levels).1).trans hc.2)
    change max 0 (min (M) (y+d)) ∈ _ ∧ max 0 (min (M) (y+d)) - max 0 (min (M) y) ∈ _
    refine ⟨⟨le_max_left ..,max_le hp (min_le_left ..)⟩,sub_nonneg.mpr
      (max_le_max le_rfl (min_le_min le_rfl (le_add_of_nonneg_right (le_max_left ..)))),
      le_trans ?_ hd⟩
    rw [sub_le_iff_le_add',← max_add_add_right,← min_add_add_right]
    exact max_le_max (le_add_of_nonneg_right (le_max_left ..))
      (min_le_min (le_add_of_nonneg_right (le_max_left ..)) le_rfl)
  simp only [min_eq_right hp,max_self,sub_zero,Set.mem_Icc,le_refl,and_self]

omit pop [Fintype H] [DecidableEq H] in
include hk in
private theorem bridge_mem (old lv : List (Fin R × ℝ)) :
    bridgePrice (cfg) (params) old (fun i => assocGet lv i 0) / (max 1 R : ℕ) ∈
      Set.Icc 0 ((c.discontinuities : ℝ) / kn.ermRoundDur) := by
  let fee := (c.discontinuities : ℝ) / kn.ermRoundDur
  have hf : 0 ≤ fee := div_nonneg c.discontinuities.coe_nonneg hk.ermRoundDur_pos.le
  let price := bridgePrice (cfg) (params) old (fun i => assocGet lv i 0)
  have hp : 0 ≤ price / (max 1 R : ℕ) := div_nonneg (bridgePrice_nonneg ..) (Nat.cast_nonneg _)
  refine ⟨hp,?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (max 1 R : ℕ))]
  rw [bridgePrice_eq]
  refine (sum_le_sum (g := fun _ => fee) fun i _ => ?_).trans ?_
  · split
    · exact max_le hf le_rfl
    exact hf
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right ..)) hf

omit pop [Fintype H] [DecidableEq H] in
include hk in
private theorem pair_bounds (old a b : List (Fin R × ℝ)) :
    let cuts := bridgePair (cfg) (params) old a b
    0 ≤ cuts.1 ∧ cuts.2 ∈ Set.Icc 0 ((c.discontinuities : ℝ) / kn.ermRoundDur) := by
  unfold bridgePair
  split
  · exact ⟨le_rfl,le_rfl,div_nonneg c.discontinuities.coe_nonneg hk.ermRoundDur_pos.le⟩
  exact ⟨(bridge_mem dep la c hk old a).1,bridge_mem dep la c hk old b⟩

/-- Extra worst forecast regret of the actual command on the sender's
two retained states. No future receiver information is read here. -/
def keepGap (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk j p then
    let u := retained dep la c (kn := kn) (view dep la c hk j p)
    let alt := timerProposal (cfg) (params) u.1 u.2
    timerKeepGap (timerRegrets (prediction dep la c (kn := kn) u)
      (paceCredit (cfg) (params) u.1.levels u.2.levels)
      (paceCredit (cfg) (params) u.1.levels alt)
      (bridgePair (cfg) (params) u.1.levels u.2.levels alt))
  else 0

/-- Both timing risks and the two refill credits are observable in
the very same memory as the Bayesian benchmark. -/
theorem keepGap_observable :
    Measurable[memory dep la c hk j] (keepGap dep la c hk j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let state := retained dep la c (kn := kn) ∘ view dep la c hk j
  have hm : Measurable[memory dep la c hk j] state := comap_measurable _
  have h := measurable_timerOffers (cfg) (params)
  have hy := h.1.comp hm
  have hd := (h.2.2.1.comp hm).sub (h.2.1.comp hm)
  have hc := h.2.2.2.comp hm
  have hu := (hy.add ((measurable_const (a := (0 : ℝ))).max hd)).add hc.fst
  have hl := (hy.add ((measurable_const (a := (0 : ℝ))).min hd)).sub hc.snd
  exact Measurable.ite (active_observable dep la c hk j)
    (measurable_const.max ((measurable_const.max hu).sub (measurable_const.max hl.neg)))
    measurable_const

theorem keepGap_error (p : UnifiedSpace H R) :
    forecast dep la c hk j p - keepGap dep la c hk j p ≤
      if active dep la c hk j p then timerGapAllowance (cfg) (params) else 0 := by
  unfold forecast keepGap
  split
  · let u := retained dep la c (kn := kn) (view dep la c hk j p)
    let alt := timerProposal (cfg) (params) u.1 u.2
    obtain ⟨hi,ha⟩ := pair_bounds dep la c hk u.1.levels u.2.levels alt
    change _ ≤ ((C) + max 0 ((c.discontinuities : ℝ) / kn.ermRoundDur)) / (1+1)
    rw [max_eq_right (div_nonneg c.discontinuities.coe_nonneg hk.ermRoundDur_pos.le),
      one_add_one_eq_two]
    exact regret_transfer _ _ _ _ _ (schedule_bounds (cfg) (params) _ _)
      (schedule_bounds (cfg) (params) _ _) hi ha
  exact (sub_self _).le

/-- Only the part of the excess needed to explain the positive
forecast enters the Bellman estimate. In particular, an arbitrarily
large negative alternative score cannot create an unbounded term. -/
def explained (p : UnifiedSpace H R) : ℝ :=
  min (forecast dep la c hk j p) (keepGap dep la c hk j p)

theorem explained_bounds (p : UnifiedSpace H R) :
    explained dep la c hk j p ∈ Set.Icc 0 (forecast dep la c hk j p) ∧
    forecast dep la c hk j p - explained dep la c hk j p ≤
      if active dep la c hk j p then timerGapAllowance (cfg) (params) else 0 := by
  have hn : 0 ≤ keepGap dep la c hk j p := by
    unfold keepGap
    split
    · exact le_max_left ..
    exact le_rfl
  refine ⟨⟨le_min (forecast_bounds dep la c hk j p).1.1 hn,min_le_left ..⟩,?_⟩
  unfold explained
  rw [sub_le_comm]
  refine le_min (sub_le_self _ ?_) (sub_le_comm.mp (keepGap_error dep la c hk j p))
  split
  · exact div_nonneg (add_nonneg (credit_bounds (cfg) (params) _).1 (le_max_left ..))
      (add_nonneg zero_le_one zero_le_one)
  exact le_rfl

def paced : Estimate dep la c hk where
  read := forecast dep la c hk
  observable := forecast_observable dep la c hk
  bounds j p := (forecast_bounds dep la c hk j p).1

def scaled (e : ℝ≥0) (p : UnifiedSpace H R) := (e : ℝ) * q.read j p

private theorem scaled_nonneg (e : ℝ≥0) (p : UnifiedSpace H R) : 0 ≤ scaled dep la c hk q j e p :=
  mul_nonneg e.coe_nonneg (q.bounds j p).1

theorem scaled_integrable (e : ℝ≥0) : Integrable (scaled dep la c hk q j e) unifiedMeasure := by
  have hu := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have h : Measurable (scaled dep la c hk q j e) :=
    measurable_const.mul ((q.observable j).mono hu le_rfl)
  refine (integrable_const ((e : ℝ) * (M))).mono' h.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (scaled_nonneg dep la c hk q j e p)]
  apply mul_le_mul_of_nonneg_left _ e.coe_nonneg
  refine (q.bounds j p).2.trans ?_
  split
  · exact le_rfl
  exact mul_nonneg c.missed.coe_nonneg dep.rate_pos.le

def predicted (e : ℝ≥0) := ENNReal.ofReal (∫ p, scaled dep la c hk q j e p ∂unifiedMeasure)
end Sender

omit [Fintype H] [TimingSupport pop] [DecidableEq H] in
include hk in
/-- Half a round of motion can replace at most u/2 of one round of
misses. Roughness and the synchronization gate can lower this ceiling. -/
theorem speed_cap : (C) ≤ (M) * (kn.speedBound / 2) := by
  let a := pacedFill (cfg) (params) (drainStep (params))
  have hm : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hq : 0 ≤ a.quadratic := le_max_left ..
  have hx := Rise.step_mem (q := a) (room (cfg) (params) _).1
  have hr : a.room ≤ kn.speedBound / 2 * kn.ermRoundDur := by
    have hp := mul_nonneg (div_nonneg hk.speedBound_nonneg (by norm_num : (0:ℝ) ≤ 2)) hk.ermRoundDur_pos.le
    change (if allowDownwardJump (cfg) (params) then (0:ℝ) else
      max 0 (min (drainStep (params)) (drainStep (params)))) ≤ _
    split
    · exact hp
    refine max_le hp ((min_le_left ..).trans ((min_le_right ..).trans ?_))
    change ((↑(1 : ℤ) : ℝ) / ↑(2 : ℕ)) * kn.speedBound * kn.ermRoundDur ≤ _
    norm_num
    linarith
  change -(a.step * (-((M) / kn.ermRoundDur) + a.step * a.quadratic)) ≤ _
  have h := mul_le_mul_of_nonneg_left (hx.2.trans hr) (div_nonneg hm hk.ermRoundDur_pos.le)
  rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hk.ermRoundDur_pos.ne'] at h
  linarith only [h,mul_nonneg hq (sq_nonneg a.step)]

section Accumulation
variable (B : ℕ) (α : ℝ≥0)

private theorem predicted_eq (e : ℝ≥0) :
    ∑ j ∈ range B, predicted dep la c hk q j e =
    ENNReal.ofReal (∫ p, ∑ j ∈ range B, scaled dep la c hk q j e p ∂unifiedMeasure) := by
  unfold predicted
  rw [integral_finsetSum _ (fun j _ => scaled_integrable dep la c hk q j e),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg (scaled_nonneg dep la c hk q j e))]

theorem predicted_uniform :
    ∑ j ∈ range B, predicted dep la c hk q j (exposure dep kn B α) ≤
    ENNReal.ofReal ((α : ℝ) * (M)) := by
  rw [predicted_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := integral_mono
    (integrable_finsetSum (range B) (fun j _ => scaled_integrable dep la c hk q j
      (exposure dep kn B α))) (integrable_const ((α : ℝ) * (M)))
    (fun p => exposure_sum dep la c hk p B α (err := fun j => q.read j p)
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (fun j => (q.bounds j p).2))
  rwa [integral_const,probReal_univ,one_smul] at h

/-- Integrate the positive posted margins exactly, including ties and
absent commitments. The additional allowance has no horizon factor. -/
theorem predicted_le_posted :
    let e := exposure dep kn B α
    ∑ j ∈ range B, predicted dep la c hk (paced dep la c hk) j e ≤
    ENNReal.ofReal (∫ p, ∑ j ∈ range B, (e : ℝ) * posted dep la c hk j p ∂unifiedMeasure) +
      ENNReal.ofReal ((α : ℝ) * (C)) := by
  intro e
  let y := fun j p => (e : ℝ) * posted dep la c hk j p
  have hy (j) : Integrable (y j) unifiedMeasure := by
    have hm := ((readout_observable dep la c hk j).mono
      ((memory_le dep la c hk j).trans (history_le dep la c hk j))).measurable
    have h : Measurable (y j) := measurable_const.mul
      (measurable_const.max (measurable_const.min hm))
    refine (scaled_integrable dep la c hk (paced dep la c hk) j e).mono' h.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ y j p from mul_nonneg e.coe_nonneg (le_max_left ..))]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (forecast_bounds dep la c hk j p).2.1) e.coe_nonneg
  have hi := integrable_finsetSum (range B) (fun j _ => hy j)
  rw [predicted_eq]
  refine le_trans ?_ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  have h := integral_mono (integrable_finsetSum (range B)
    (fun j _ => scaled_integrable dep la c hk (paced dep la c hk) j e))
    (hi.add (integrable_const ((α : ℝ) * (C)))) (fun p => ?_)
  · simp only [Pi.add_apply] at h
    rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at h
    exact h
  change (∑ j ∈ range B, (e : ℝ) * forecast dep la c hk j p) ≤
    (∑ j ∈ range B, (e : ℝ) * posted dep la c hk j p) + (α : ℝ) * (C)
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact exposure_sum dep la c hk p B α
    (err := fun j => forecast dep la c hk j p - posted dep la c hk j p)
    (credit_bounds (cfg) (params) _).1 (fun j => (forecast_bounds dep la c hk j p).2.2)

end Accumulation

section Continuations
variable (j : ℕ) (L : ℝ≥0) (n : ℕ) (e : ℝ≥0)

local notation "Mem" => memory dep la c hk j
local notation "Y" => scaled dep la c hk q j e
local notation "P" => predicted dep la c hk q j e
local notation "F" => fixed dep la c hk j
local notation "A" => menu dep la c hk j

/-- Conditional gain above the price, less the cost of harmful
alternatives. Both signs refer to the same pair of causal continuations.
The positive part is taken only after averaging the two terms. -/
def shortfall (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let d := difference dep la c L n π τ
  let r := unifiedMeasure[d | (Mem)]
  ENNReal.ofReal (opportunity (r - (Y)) - opportunity (-r))

/-- The signed residual cannot exceed the net gain of the alternative.
Restoring the predicted part covers that gain. A bad continuation may
be arbitrarily expensive, without causing a positive error charge. -/
theorem shortfall_bounds (π τ : Policy dep la c kn) :
    let s := shortfall dep la c hk q j L n e π τ
    price dep la c L n π.val - price dep la c L n τ.val ∈ Set.Icc s (s + (P)) := by
  let d := difference dep la c L n π τ
  let r := unifiedMeasure[d | (Mem)]
  have hu := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have hi : Integrable r unifiedMeasure := integrable_condExp
  have h := Rise.adjusted_bounds hi (scaled_integrable dep la c hk q j e)
    (scaled_nonneg dep la c hk q j e)
  intro s
  rw [price_sub, ← integral_condExp hu]
  unfold Rise.adjusted at h
  constructor
  · apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mpr (by linarith only [h.2])
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  linarith only [h.1]

/-- For a fixed pair, the positive replay residual bounds the posterior
one. The cost difference runs to the original horizon and includes
every receiver's response to the new schedule. -/
theorem shortfall_le_replay (π τ : Policy dep la c kn) :
    shortfall dep la c hk q j L n e π τ ≤
      ENNReal.ofReal (opportunity (difference dep la c L n π τ - (Y))) := by
  have hu := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have hm : Measurable[Mem] (Y) := measurable_const.mul (q.observable j)
  have hn (z : UnifiedSpace H R → ℝ) : 0 ≤ opportunity z :=
    integral_nonneg fun _ => le_max_left ..
  exact ENNReal.ofReal_le_ofReal ((sub_le_self _ (hn _)).trans
    (Rise.paired_shortfall hu ((difference_memLp dep la c L n π τ).integrable (by norm_num))
      (scaled_integrable dep la c hk q j e) hm))

/-- Optimize only after averaging the paired residual. No policy can
select which world to use or switch to a different past. -/
def posteriorTail : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (A) τ, ⨅ π, ⨅ _ : (F) π, shortfall dep la c hk q j L n e π τ

/-- This is the actual menu component of betweenLoss. Its unexplained
part is bounded by the component itself even when many continuation
pairs differ on histories with no timer. -/
theorem loss_bounds :
    let t := posteriorTail dep la c hk q j L n e
    loss dep la c hk j L n ∈ Set.Icc t (t + (P)) := by
  dsimp only [loss,posteriorTail,fullValue]
  rw [Set.mem_Icc]
  simp only [ENNReal.sub_iInf]
  have ht (τ : Policy dep la c kn) : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  constructor
  · refine iSup_mono fun τ => iSup_mono fun _ => ?_
    simp_rw [← iInf_sub_finite _ (ht τ)]
    exact iInf_mono fun π => iInf_mono fun _ => (shortfall_bounds dep la c hk q j L n e π τ).1
  refine iSup_le fun τ => iSup_le fun h => ?_
  refine le_trans ?_ (add_le_add (le_iSup_of_le τ (le_iSup_of_le h le_rfl)) le_rfl)
  simp_rw [← iInf_sub_finite _ (ht τ),ENNReal.iInf_add]
  exact iInf_mono fun π => iInf_mono fun _ => (shortfall_bounds dep la c hk q j L n e π τ).2

theorem parts_bounds :
    let t := parts dep la c hk j L n (posteriorTail dep la c hk q j L n e)
    residualBetween dep la c L n hk j ∈ Set.Icc t (t + (P)) := by
  rw [← parts_loss]
  exact parts_ineq (loss_bounds dep la c hk q j L n e) _ _ _ _

end Continuations

section Horizon
variable (L : ℝ≥0) (n : ℕ) (α : ℝ≥0)
local notation "B" => handoversThrough (cfg) n
local notation "e" => exposure dep kn (B) α

/-- Retain every decision outside the timer menu and its signed
settlement with the receiver. Inside the menu keep the unexplained
posterior advantage, with the two policies optimized in causal order. -/
def remaining : ℝ≥0∞ :=
  initialLoss dep la c L n hk + ∑ j ∈ range (B),
    (senderLoss dep la c L n hk j +
      parts dep la c hk j L n (posteriorTail dep la c hk q j L n (e)))

theorem residual_bounds :
    let t := remaining dep la c hk q L n α
    residualDecisions dep la c L n hk ∈
      Set.Icc t (t + ∑ j ∈ range (B), predicted dep la c hk q j (e)) := by
  dsimp only [remaining,residualDecisions]
  constructor
  · exact add_le_add le_rfl (sum_le_sum fun j _ => add_le_add le_rfl
      (parts_bounds dep la c hk q j L n (e)).1)
  rw [add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (parts_bounds dep la c hk q j L n (e)).2

def withPosted : ℝ≥0∞ :=
  remaining dep la c hk (paced dep la c hk) L n α +
    ENNReal.ofReal (∫ p, ∑ j ∈ range (B), ((e) : ℝ) * posted dep la c hk j p ∂unifiedMeasure)

theorem residual_le_posted :
    residualDecisions dep la c L n hk ≤
      withPosted dep la c hk L n α + ENNReal.ofReal ((α : ℝ) * (C)) := by
  unfold withPosted
  rw [add_assoc]
  exact (residual_bounds dep la c hk (paced dep la c hk) L n α).2.trans
    (add_le_add le_rfl (predicted_le_posted dep la c hk (B) α))

/-- The part assigned to controller choice has a finite mean. It
cannot exceed the original predicted part on any trajectory. -/
def choicePrice : ℝ≥0∞ :=
  ENNReal.ofReal (∫ p, ∑ j ∈ range (B), ((e) : ℝ) * explained dep la c hk j p ∂unifiedMeasure)

private theorem choice_integrable (j : ℕ) :
    Integrable (fun p => ((e) : ℝ) * explained dep la c hk j p) unifiedMeasure := by
  have hu := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have hm : Measurable (explained dep la c hk j) :=
    ((forecast_observable dep la c hk j).min (keepGap_observable dep la c hk j)).mono hu le_rfl
  refine (scaled_integrable dep la c hk (paced dep la c hk) j (e)).mono'
    (measurable_const.mul hm).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  obtain ⟨hn,hl⟩ := (explained_bounds dep la c hk j p).1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (e).coe_nonneg hn)]
  exact mul_le_mul_of_nonneg_left hl (e).coe_nonneg

theorem choicePrice_le :
    choicePrice dep la c hk n α ≤ ∑ j ∈ range (B), predicted dep la c hk (paced dep la c hk) j (e) := by
  rw [predicted_eq]
  exact ENNReal.ofReal_le_ofReal (integral_mono
    (integrable_finsetSum _ (fun j _ => choice_integrable dep la c hk n α j))
    (integrable_finsetSum _ (fun j _ => scaled_integrable dep la c hk (paced dep la c hk) j (e)))
    (fun p => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (explained_bounds dep la c hk j p).1.2 (e).coe_nonneg))

def withKeepGap : ℝ≥0∞ :=
  remaining dep la c hk (paced dep la c hk) L n α + choicePrice dep la c hk n α

/-- In the between-handover term replace the positive pace forecast
by the excess over the best of the two robust forecasts. The total
exposure is at most α regardless of the number of handovers. The
posterior continuation error still uses the original forecast. -/
theorem residual_le_keepGap :
    residualDecisions dep la c L n hk ≤ withKeepGap dep la c hk L n α +
      ENNReal.ofReal ((α : ℝ) * timerGapAllowance (cfg) (params)) := by
  unfold withKeepGap choicePrice
  rw [add_assoc]
  refine (residual_bounds dep la c hk (paced dep la c hk) L n α).2.trans (add_le_add le_rfl ?_)
  rw [predicted_eq]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [← sub_le_iff_le_add', ← integral_sub
    (integrable_finsetSum _ (fun j _ => scaled_integrable dep la c hk (paced dep la c hk) j (e)))
    (integrable_finsetSum _ (fun j _ => choice_integrable dep la c hk n α j))]
  have h : 0 ≤ timerGapAllowance (cfg) (params) :=
    div_nonneg (add_nonneg (credit_bounds (cfg) (params) _).1 (le_max_left ..))
      (add_nonneg zero_le_one zero_le_one)
  have hi := (integrable_finsetSum (range (B))
    (fun j _ => scaled_integrable dep la c hk (paced dep la c hk) j (e))).sub
    (integrable_finsetSum (range (B)) (fun j _ => choice_integrable dep la c hk n α j))
  have hx := integral_mono hi
    (integrable_const ((α : ℝ) * timerGapAllowance (cfg) (params))) (fun p => ?_)
  · rwa [integral_const,probReal_univ,one_smul] at hx
  simp only [Pi.sub_apply, ← sum_sub_distrib, scaled, paced, ← mul_sub]
  exact exposure_sum dep la c hk p (B) α h (fun j => (explained_bounds dep la c hk j p).2)

end Horizon

private theorem excess_transfer {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ)
    (g : ℝ≥0 → ℕ → ℝ≥0∞) (d : ℝ≥0∞)
    (hg : ∀ l j, residualDecisions dep la c l j hk ≤ g l j + d) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (g l) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop + d := by
  refine (excess_le_receiver_decisions dep la c hk hτ).trans ?_
  rw [← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf (Eventually.of_forall fun l => ?_)
  rw [add_right_comm _ _ d]
  refine add_le_add ?_ le_rfl
  refine (limsup_le_limsup (Eventually.of_forall (hg l))).trans ?_
  exact (limsup_add_le_of_nat _ _).trans_eq (by rw [limsup_const])

/-- The pace allowance is outside both limits. The posted gains,
unexplained conditional advantages and receiver terms remain inside.
All six objectives and all admissible network policies are retained. -/
theorem excess_le_refill {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => withPosted dep la c hk l j α) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop + ENNReal.ofReal ((α : ℝ) * (C)) :=
  excess_transfer dep la c hk hτ (fun l j => withPosted dep la c hk l j α) _
    (fun l j => residual_le_posted dep la c hk l j α)

/-- Only the price of transferring the two-command comparison is
outside the limits. This leaves all other decisions and errors of
predicting the six-objective continuation in the comparison. -/
theorem excess_le_keepGap {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => withKeepGap dep la c hk l j α) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop +
      ENNReal.ofReal ((α : ℝ) * timerGapAllowance (cfg) (params)) :=
  excess_transfer dep la c hk hτ (fun l j => withKeepGap dep la c hk l j α) _
    (fun l j => residual_le_keepGap dep la c hk l j α)

end Unisono.Solutions.Tight.Bellman.Timer.Refill
