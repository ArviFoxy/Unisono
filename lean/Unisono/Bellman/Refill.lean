-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timer
public import Unisono.Solutions.Adaptive.UnifiedTightWindowRun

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
  let d := max 0 (bufferCost cfg p old x - (motionPrice cfg p old x - retentionPrice cfg p old x))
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
  exact menu_envelope dep la c hk j L n (shortfall dep la c hk q j L n e) (P)
    (shortfall_bounds dep la c hk q j L n e)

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

/-! ## From the actual cap search to the timer comparison -/

section Caps

omit pop [TimingSupport pop] in
/-- The reserve on a pair of commands is the center of their signed
price interval. This holds for simultaneous exposures too. -/
theorem reserve_error (y : ℝ) (cuts : ℝ × ℝ) {i a : ℝ}
    (hi : i ∈ Set.Icc 0 cuts.1) (ha : a ∈ Set.Icc 0 cuts.2) :
    |y + i - a - reservedGain y cuts| ≤ (cuts.1 + cuts.2)/2 := by
  change |y + i - a - (y + (cuts.1 - cuts.2)/(1+1))| ≤ _
  exact abs_le.mpr ⟨by linarith only [hi.1, ha.2], by linarith only [hi.2,ha.1]⟩

omit [Fintype H] [TimingSupport pop] [DecidableEq H] in
private theorem reserve_price (config : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (old a b : List (Fin R × ℝ)) (h : old.isEmpty = false)
    (score : (Fin R → ℝ) → ℝ) :
    let x := fun r => assocGet a r (0 : ℝ)
    let y := fun r => assocGet b r (0 : ℝ)
    let n := ((max 1 R : ℕ) : ℝ)
    let cost := fun z => score z + motionPrice config p old z
    reservedGain ((cost x - cost y)/n) (bridgePair config p old a b) =
      (score x + jumpThreshold config p old x)/n -
      (score y + jumpThreshold config p old y)/n := by
  intro x y n cost
  have hc : (bridgePair config p old a b).1 - (bridgePair config p old a b).2 =
      bridgePrice config p old x / n - bridgePrice config p old y / n := by
    unfold bridgePair
    rw [h,Bool.false_or]
    split
    next he =>
      have hxy : x = y := by unfold x y; rw [beq_iff_eq.mp he]
      change (0:ℝ) - 0 = _
      simp only [hxy,sub_self]
    rfl
  change (cost x - cost y)/n +
    ((bridgePair config p old a b).1 - (bridgePair config p old a b).2)/(1+1) = _
  rw [hc]
  change (cost x - cost y)/n + _ =
    (score x + (motionPrice config p old x + bridgeReserve config p old x))/n -
    (score y + (motionPrice config p old y + bridgeReserve config p old y))/n
  rw [bridgeReserve_eq,bridgeReserve_eq]
  unfold cost
  ring

local notation "states" => AlgState H R ℝ × AlgState H R ℝ

/-- Reconstruct the two paid offers, including the incumbent's fee on
a tie. Keep the actual continuous commands for the second comparison. -/
def prices (u : states) : CapPrices ℝ × CapPrices ℝ :=
  let s := u.1
  let t := u.2
  let win := decisionStats (params) s t
  let prev := s.levels
  let best := chooseBayesErm (cfg) (params) t.edges t.lastTarget win
  let base := chooseLevelsHystBase (cfg) (params) t.edges t.lastTarget win prev
  let raw := chooseLevelsHystRaw (cfg) (params) t.edges t.lastTarget win prev
  let renew := probeRenewal (cfg) (params) t.edges
  let score := evalBayesErmScore (cfg) (params)
    (fun r => speakerMissFactor (cfg) (params) t.edges t.lastTarget r (win r)) t.lastTarget
  let credit := refinementCredit (cfg) (params) t.edges t.lastTarget win prev
  let inc := proposalPrice (cfg) (params) renew prev best base score
  let fee := offerPrice (cfg) (params) renew prev best score
  let alt := timerProposal (cfg) (params) s t
  let price := capPrices (cfg) (params) prev score
  (price raw (fun r => assocGet t.levels r 0) (selectedFee credit inc (fee raw)),
    price best (fun r => assocGet alt r 0) (fee best))

omit [Fintype H] [TimingSupport pop] in
include hk in
/-- The largest cap offers the unrestricted optimum. The actual
implementation attains a weakly lower price, including when the
early exit skips the entire cap scan. -/
theorem prices_order (u : states) :
    (prices dep la c (kn := kn) u).1.menu ≤ (prices dep la c (kn := kn) u).2.menu := by
  let edges := u.2.edges
  let tgt := u.2.lastTarget
  let win := decisionStats (params) u.1 u.2
  let prev := u.1.levels
  let best := chooseBayesErm (cfg) (params) edges tgt win
  let base := chooseLevelsHystBase (cfg) (params) edges tgt win prev
  let score := evalBayesErmScore (cfg) (params)
    (fun r => speakerMissFactor (cfg) (params) edges tgt r (win r)) tgt
  let g := max 1 (params).knobs.latGrid
  let renew := probeRenewal (cfg) (params) edges
  obtain ⟨_,_,hj,_⟩ := chooseBayesErm_total_le (cfg) (params) edges tgt win
    (j₀ := 0) (Nat.zero_le _) c.sync.coe_nonneg
  have he : cappedLevels (params) prev best g = best := by
    funext r
    exact min_eq_left (le_max_of_le_right
      ((hj r).1.le.trans (gridPoint_mono_real hk.maxLat_pos (hj r).2)))
  have h := (minimumOffer_isLeast (cfg) (params) renew prev best base score).2
    (Set.mem_insert_of_mem _ ⟨g,Set.mem_Iic.mpr (le_refl g),rfl⟩)
  change _ ≤ score (cappedLevels (params) prev best g) +
    offerPrice (cfg) (params) renew prev best score (cappedLevels (params) prev best g) at h
  rw [he] at h
  have hx := (chooseLevelsHystRaw_minimum (cfg) (params) edges tgt win prev hk.maxLat_pos
    c.sync.coe_nonneg).1
  exact div_le_div_of_nonneg_right (hx.le.trans h) (Nat.cast_nonneg (max 1 R))

/-- Use the same prices on the issued levels and the feasible
alternative. This equality includes the continuous descent limiter. -/
def pricedGain (u : states) : ℝ :=
  let alt := timerProposal (cfg) (params) u.1 u.2
  reservedGain (prediction dep la c (kn := kn) u)
    (bridgePair (cfg) (params) u.1.levels u.2.levels alt)

omit [Fintype H] [TimingSupport pop] in
theorem pricedGain_eq (u : states) (ho : u.1.levels.isEmpty = false) :
    let a := (prices dep la c (kn := kn) u).1
    let b := (prices dep la c (kn := kn) u).2
    pricedGain dep la c (kn := kn) u = a.limiter b + a.repricing b - (b.menu - a.menu) := by
  intro a b
  have he : pricedGain dep la c (kn := kn) u = a.applied - b.applied := by
    let win := decisionStats (params) u.1 u.2
    let score := evalBayesErmScore (cfg) (params)
      (fun r => speakerMissFactor (cfg) (params) u.2.edges u.2.lastTarget r (win r)) u.2.lastTarget
    unfold pricedGain prediction timerGain
    simp only [timerRows, evalBayesErmScoreList_eq]
    exact reserve_price (cfg) (params) u.1.levels u.2.levels _ ho score
  rw [he]
  change _ = (a.applied - a.full - (b.applied - b.full)) +
    (a.full - a.menu - (b.full - b.menu)) - _
  ring

local notation "stateAt" j:max p:max =>
  retained dep la c (kn := kn) (view dep la c hk j p)

/-- The midpoint comparison uses exactly the retained sender information.
A target change outside the timer menu contributes nothing. -/
def capPrediction : Estimate dep la c hk where
  read j p := if active dep la c hk j p then
    max 0 (min (M) (pricedGain dep la c (kn := kn) (stateAt j p))) else 0
  observable j := by
    let : MeasurableSpace H := ⊤
    let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
    let state := retained dep la c (kn := kn) ∘ view dep la c hk j
    have hm : Measurable[memory dep la c hk j] state := comap_measurable _
    have hs := measurable_timerOffers (cfg) (params)
    have hd := hs.2.2.2.comp hm
    have hz := (hs.1.comp hm).add ((hd.fst.sub hd.snd).div_const (1+1))
    exact Measurable.ite (active_observable dep la c hk j)
      (measurable_const.max (measurable_const.min hz)) measurable_const
  bounds j p := by
    split
    · exact ⟨le_max_left ..,max_le (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (min_le_left ..)⟩
    exact ⟨le_rfl,le_rfl⟩

/-- Only restoring a different fee or applying the descent limiter can
undo the selected offer's advantage. Negative effects offset positive ones.
The cost still belongs to the forecast, before repricing the continuation. -/
def capError (j : ℕ) (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk j p then
    let t := prices dep la c (kn := kn) (stateAt j p)
    t.1.allowance t.2 (M)
  else 0

theorem capPrediction_le (j : ℕ) (p : UnifiedSpace H R) :
    capError dep la c hk j p ∈ Set.Icc ((capPrediction dep la c hk).read j p)
      (if active dep la c hk j p then (M) else 0) := by
  simp only [capError,capPrediction]
  split
  next ha =>
    let u := stateAt j p
    have ho : u.1.levels.isEmpty = false := by
      unfold u
      rw [retained_eq dep la c hk j ha]
      simpa only [Bool.not_eq_true'] using
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cut_committed dep la c hk ha)).1).2
    rw [pricedGain_eq dep la c u ho]
    exact ⟨max_le_max le_rfl (min_le_min le_rfl (sub_le_self _
        (sub_nonneg.mpr (prices_order dep la c hk u)))),
      max_le (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (min_le_left ..)⟩
  exact ⟨le_rfl,le_rfl⟩

/-- When neither adjustment favors switching, all positive advantage
must come from the error of the forecast or from future decisions. -/
theorem no_cap_opportunity (j : ℕ) (p : UnifiedSpace H R) :
    let t := prices dep la c (kn := kn) (stateAt j p)
    t.1.limiter t.2 + t.1.repricing t.2 ≤ 0 →
      (capPrediction dep la c hk).read j p = 0 := by
  intro t h
  refine le_antisymm ((capPrediction_le dep la c hk j p).1.trans ?_)
    ((capPrediction dep la c hk).bounds j p).1
  unfold capError
  split
  · exact max_le le_rfl ((min_le_right ..).trans h)
  exact le_rfl

local notation "Q" => capPrediction dep la c hk

/-- Only the positive, clipped gain remaining after the two adjustments
is charged. No regularity of a minimizing continuation is assumed. -/
def capCharge (e : ℝ≥0) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal ((e : ℝ) * capError dep la c hk j p) ∂unifiedMeasure

private theorem prediction_le_charge (j : ℕ) (e : ℝ≥0) :
    predicted dep la c hk (Q) j e ≤ capCharge dep la c hk e j := by
  rw [predicted,ofReal_integral_eq_lintegral_ofReal (scaled_integrable dep la c hk (Q) j e)
    (Eventually.of_forall (scaled_nonneg dep la c hk (Q) j e))]
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (capPrediction_le dep la c hk j p).1 e.coe_nonneg)

/-- Remove the two-command component from the actual between-handover
loss. Keep the settled receiver debit, all off-menu decisions and the
posterior excess of the true six-objective continuation explicitly. -/
theorem between_le_caps (L : ℝ≥0) (n j : ℕ) (e : ℝ≥0) :
    let D := fun i => receiverDebit dep la c L n i (live dep la c hk)
    betweenLoss dep la c L n hk j ≤
      parts dep la c hk j L n (posteriorTail dep la c hk (Q) j L n e) +
      capCharge dep la c hk e j + (D (j+1) - D j) := by
  exact (betweenLoss_le_receiver dep la c L n hk j).trans (add_le_add
    ((parts_bounds dep la c hk (Q) j L n e).2.trans
      (add_le_add le_rfl (prediction_le_charge dep la c hk j e))) le_rfl)

/-- Keep the same posterior remainder as the pace comparison. An
alternative can recover at most its extra nominal pace credit and
the reserve on its own exposure. Identical schedules pay neither. -/
theorem paced_transfer (j : ℕ) (p : UnifiedSpace H R) :
    forecast dep la c hk j p - capError dep la c hk j p ≤
      if active dep la c hk j p then (C) + (c.discontinuities : ℝ) / kn.ermRoundDur / 2 else 0 := by
  refine (sub_le_sub le_rfl (capPrediction_le dep la c hk j p).1).trans ?_
  simp only [forecast,capPrediction,pricedGain]
  split
  next ha =>
    let u := stateAt j p
    let a := timerProposal (cfg) (params) u.1 u.2
    let x := prediction dep la c (kn := kn) u
    let i := paceCredit (cfg) (params) u.1.levels u.2.levels
    let y := paceCredit (cfg) (params) u.1.levels a
    let cuts := bridgePair (cfg) (params) u.1.levels u.2.levels a
    let d := (c.discontinuities : ℝ) / kn.ermRoundDur
    have hi : 0 ≤ i := (schedule_bounds (cfg) (params) _ _).1
    have h : y ≤ (C) := (schedule_bounds (cfg) (params) _ _).2
    have hy : 0 ≤ y := (schedule_bounds (cfg) (params) _ _).1
    have hb : 0 ≤ cuts.1 ∧ cuts.2 ∈ Set.Icc 0 d :=
      pair_bounds dep la c hk u.1.levels u.2.levels a
    have hd : 0 ≤ (C) + d/2 := add_nonneg (hy.trans h)
      (div_nonneg (hb.2.1.trans hb.2.2) zero_le_two)
    change max 0 (min (M) (x + max 0 (y-i))) -
      max 0 (min (M) (x + (cuts.1-cuts.2)/(1+1))) ≤ (C) + d/2
    rw [sub_le_iff_le_add',← max_add_add_right,← min_add_add_right]
    refine max_le_max (le_add_of_nonneg_right hd)
      (min_le_min (le_add_of_nonneg_right hd) ?_)
    have hp : max 0 (y-i) ≤ (C) := max_le (hy.trans h) ((sub_le_self _ hi).trans h)
    linarith only [hp,hb.1,hb.2.2]
  exact (sub_self _).le

/-- The cap allowance is bounded jointly across commitments. Its
horizon-independent ceiling is a finiteness check only. -/
def capBudget (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (∑ j ∈ range B,
    (exposure dep kn B α : ℝ) * capError dep la c hk j p) ∂unifiedMeasure

theorem capBudget_bounds (B : ℕ) (α : ℝ≥0) :
    capBudget dep la c hk B α ∈ Set.Icc
      (∑ j ∈ range B, predicted dep la c hk (Q) j (exposure dep kn B α))
      (ENNReal.ofReal ((α : ℝ) * (M))) := by
  let e := exposure dep kn B α
  constructor
  · have hi := integrable_finsetSum (range B)
      (fun j _ => scaled_integrable dep la c hk (Q) j e)
    rw [predicted_eq,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun p =>
      sum_nonneg (fun j _ => scaled_nonneg dep la c hk (Q) j e p))]
    exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (capPrediction_le dep la c hk j p).1 e.coe_nonneg)
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((α : ℝ) * (M))) fun p =>
    ENNReal.ofReal_le_ofReal (exposure_sum dep la c hk p B α
      (err := fun j => capError dep la c hk j p) (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (fun j => (capPrediction_le dep la c hk j p).2))).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one]

local notation "through" n:max => handoversThrough (cfg) n

/-- The clipping remainder, the off-menu comparisons and the full
conditional continuation discrepancy are retained. The only control
charge here is for the two changes of price after the grid search. -/
theorem excess_le_caps {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun n => remaining dep la c hk (Q) l n α +
        capBudget dep la c hk (through n) α) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  rw [← add_zero (liminf _ _)]
  refine excess_transfer dep la c hk hτ (fun l n => remaining dep la c hk (Q) l n α +
    capBudget dep la c hk (through n) α) 0 ?_
  intro l n
  rw [add_zero]
  exact (residual_bounds dep la c hk (Q) l n α).2.trans
    (add_le_add le_rfl (capBudget_bounds dep la c hk (through n) α).1)

/-- Repriced raw command. A hold can incur the nominal abrupt-descent
speed guard even though the selected menu charged no switching fee. -/
def rawCap (u : states) : Fin R → ℝ :=
  chooseLevelsHystRaw (cfg) (params) u.2.edges u.2.lastTarget
    (decisionStats (params) u.1 u.2) u.1.levels

omit [DecidableEq H] [TimingSupport pop] [Fintype H] in
include hk in
private theorem nonrise_price (prev : List (Fin R × ℝ)) (x : Fin R → ℝ)
    (hx : ∀ r, x r ≤ assocGet prev r 0) :
    jumpThreshold (cfg) (params) prev x / (max 1 R : ℕ) ≤
      if allowDownwardJump (cfg) (params) then (M)*kn.speedBound else 0 := by
  have h := jumpThreshold_le_fill (cfg) (params) prev x (div_nonneg
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hk.ermRoundDur_pos.le)
  have hf : bufferCost (cfg) (params) prev x = 0 := by
    rw [bufferCost_eq, sum_eq_zero (fun r _ => max_eq_left (sub_nonpos.mpr (hx r))),mul_zero]
  have hc : retentionPrice (cfg) (params) prev x = 0 := by
    rw [retentionPrice_eq,retentionReserve_eq,ite_eq_left (Or.inr hf.le),mul_zero]
  have hb : bridgeReserve (cfg) (params) prev x = 0 := by
    rw [bridgeReserve_eq,bridgePrice_eq,sum_eq_zero,zero_div]
    exact fun r _ => ite_eq_right (not_lt_of_ge
      ((sub_nonpos.mpr (hx r)).trans (bridgeLimit_pos dep la c hk).le))
  dsimp only at h
  rw [hf,hc,hb,add_zero,add_zero] at h
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (max 1 R : ℕ))]
  refine h.trans ?_
  split
  · change max ((max 1 (R : ℝ)) * c.missed * dep.rate * kn.speedBound) 0 ≤ _
    have hm := c.missed.coe_nonneg
    have hr := dep.rate_pos
    have hu := hk.speedBound_nonneg
    push_cast
    exact max_le (by apply le_of_eq; ring) (by positivity)
  rw [zero_mul]

omit [TimingSupport pop] [Fintype H] in
include hk in
theorem nonrise_repricing (u : states) (ho : u.1.levels.isEmpty = false)
    (hx : ∀ r, rawCap dep la c (kn := kn) u r ≤ assocGet u.1.levels r 0) :
    let t := prices dep la c (kn := kn) u
    t.1.repricing t.2 ≤ if allowDownwardJump (cfg) (params) then (M)*kn.speedBound else 0 := by
  let prev := u.1.levels
  let win := decisionStats (params) u.1 u.2
  let raw := rawCap dep la c (kn := kn) u
  let best := chooseBayesErm (cfg) (params) u.2.edges u.2.lastTarget win
  let base := chooseLevelsHystBase (cfg) (params) u.2.edges u.2.lastTarget win prev
  let score := evalBayesErmScore (cfg) (params)
    (fun r => speakerMissFactor (cfg) (params) u.2.edges u.2.lastTarget r (win r)) u.2.lastTarget
  let renew := probeRenewal (cfg) (params) u.2.edges
  let inc := proposalPrice (cfg) (params) renew prev best base score
  let fee := offerPrice (cfg) (params) renew prev best score
  let credit := refinementCredit (cfg) (params) u.2.edges u.2.lastTarget win prev
  let n := ((max 1 R : ℕ) : ℝ)
  have hp : 0 ≤ (params).weights.missed * (cfg).rate / (params).knobs.ermRoundDur :=
    div_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hk.ermRoundDur_pos.le
  have hi : 0 ≤ inc := by
    unfold inc proposalPrice
    rw [ite_eq_right (show ¬prev.isEmpty = true from by unfold prev; rw [ho]; decide)]
    unfold acceptedPrice
    split
    · exact le_max_left ..
    exact le_rfl
  have hf : 0 ≤ selectedFee credit inc (fee raw) := by
    unfold selectedFee
    split
    · exact offerPrice_nonneg ..
    exact hi
  have hb : fee best ≤ jumpThreshold (cfg) (params) prev best := by
    refine (offerPrice_bounds (cfg) (params) renew prev best score best hp).1.trans ?_
    unfold capPrice prev
    rw [ho,ite_eq_right Bool.false_ne_true]
    exact max_le (add_nonneg (add_nonneg
        (le_max_of_le_right (transitionPrice_nonneg _ _ _ _ hp)) (retentionPrice_nonneg ..))
      (bridgeReserve_nonneg ..)) le_rfl
  intro t
  change (score raw + jumpThreshold (cfg) (params) prev raw)/n -
    (score raw + selectedFee credit inc (fee raw))/n -
    ((score best + jumpThreshold (cfg) (params) prev best)/n - (score best + fee best)/n) ≤ _
  rw [← sub_div,← sub_div,← sub_div,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (nonrise_price dep la c hk prev raw hx)
  exact (sub_le_self _ (sub_nonneg.mpr hb)).trans (sub_le_self _ hf)

private theorem abrupt_limiter (j : ℕ) (p : UnifiedSpace H R) (ha : active dep la c hk j p)
    (hd : allowDownwardJump (cfg) (params) = true) :
    let t := prices dep la c (kn := kn) (stateAt j p)
    t.1.limiter t.2 = 0 := by
  let u := stateAt j p
  let best := chooseBayesErm (cfg) (params) u.2.edges u.2.lastTarget (decisionStats (params) u.1 u.2)
  have hi : (fun r => assocGet u.2.levels r (0:ℝ)) = rawCap dep la c (kn := kn) u := by
    unfold u
    rw [retained_eq dep la c hk j ha]
    have hc := (Bool.and_eq_true_iff.mp (cut_committed dep la c hk ha)).2
    have h := sender_commit_eq dep la c kn (unifiedWorld dep p) (cut dep la c hk j p) hc
    simp only [chooseLevelsHyst,hd,Bool.or_true,↓reduceIte] at h
    exact h
  have hb : (fun r => assocGet (timerProposal (cfg) (params) u.1 u.2) r (0:ℝ)) = best := by
    funext r
    simp only [timerProposal,timerRows,chooseBayesErmList_eq,finRange_map_getD,
      hd,Bool.or_true,↓reduceIte,assocGet_map_finRange]
    rfl
  change (prices dep la c (kn := kn) u).1.limiter (prices dep la c (kn := kn) u).2 = _
  unfold CapPrices.limiter prices
  dsimp only
  rw [hi,hb]
  change (_ - _ : ℝ) - (_ - _ : ℝ) = 0
  unfold capPrices
  dsimp only [rawCap,best]
  rw [sub_self,sub_self,sub_self]

/-- On the actual sender path a hold or descent needs no allowance
for a refill. The remaining control term comes from the speed guard
when dropping frames is allowed, and otherwise from the limiter alone. -/
theorem nonrise_control (j : ℕ) (p : UnifiedSpace H R) (ha : active dep la c hk j p) :
    let u := stateAt j p
    let t := prices dep la c (kn := kn) u
    (∀ r, rawCap dep la c (kn := kn) u r ≤ assocGet u.1.levels r 0) →
      capError dep la c hk j p ≤ if allowDownwardJump (cfg) (params) then (M)*kn.speedBound
        else max 0 (t.1.limiter t.2) := by
  intro u t hx
  have ho : u.1.levels.isEmpty = false := by
    unfold u
    rw [retained_eq dep la c hk j ha]
    simpa only [Bool.not_eq_true'] using
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cut_committed dep la c hk ha)).1).2
  have h := nonrise_repricing dep la c hk u ho hx
  rw [capError,ite_eq_left ha]
  change max 0 (min (M) (t.1.limiter t.2 + t.1.repricing t.2)) ≤ _
  split
  next hd =>
    rw [ite_eq_left hd] at h
    have he : t.1.limiter t.2 = 0 := abrupt_limiter dep la c hk j p ha hd
    rw [he,zero_add]
    exact max_le (mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      hk.speedBound_nonneg) ((min_le_right ..).trans h)
  next hd =>
    rw [ite_eq_right hd] at h
    exact max_le_max le_rfl ((min_le_right ..).trans (add_le_of_nonpos_right h))

end Caps
end Unisono.Solutions.Tight.Bellman.Timer.Refill
