-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timer
import Unisono.Solutions.Adaptive.UnifiedTightEpochCore
import Unisono.Solutions.Adaptive.UnifiedTightWindowRun

/-!
# The large change test in the sender's timer decision

Complete missing adjacency reports at the fixed grid proposal. The test
can lose only the part of the adverse price beyond its observed margin.
The smaller step, cap search, drain rule and later playback have separate
prices. In particular, a rejected jump need not issue the old command.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Timer.Jump
open MeasureTheory Filter Finset Selection
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ]

section Window
variable (g : AlgConfig H R ℝ) (p : DerivedParams ℝ) (old st : AlgState H R ℝ)
  (best : Fin R → ℝ)

def observed (r : Fin R) :=
  speakerMissFactor g p st.edges st.lastTarget r (decisionStats p old st r)

def restored (w : Fin R → List ℕ) (r : Fin R) :=
  completedRow g p st.edges st.lastTarget r (decisionStats p old st r) (w r)

def improvement : ℝ :=
  let score := evalBayesErmScore g p (observed g p old st) st.lastTarget
  score (previousGrid p old.levels) - score best

/-- The third component of the shared diagnostic, in loss per speaker-second. -/
def regret : ℝ := (jumpPairRisk g p old st best (improvement g p old st best)).2.2

private def levels (f : Fin R → ℝ) := (List.finRange R).map fun r => (r, f r)

private def holding := { st with levels := levels (previousGrid p old.levels) }

/-- The bridge reserve in the test differs from the motion prices in
the last comparison. All these fees cancel under a change of rows. -/
private theorem reprice (w : Fin R → List ℕ) :
    let n : ℝ := (max 1 R : ℕ)
    let fee := jumpThreshold g p old.levels best
    let score := evalBayesErmScore g p (restored g p old st w) st.lastTarget
    let y := (improvement g p old st best - fee) / n
    let x := score (previousGrid p old.levels) / n - (score best + fee) / n
    let s := holding p old st
    y - x = timerGain g p old s (levels best) -
      gainAtRows g p old s (levels best) (restored g p old st w) := by
  intro n fee score y x s
  have ht : timerGain g p old s (levels best) =
      gainAtRows g p old s (levels best) (observed g p old st) := by
    unfold timerGain timerRows
    dsimp only
    rw [evalBayesErmScoreList_eq,evalBayesErmScoreList_eq]
    rfl
  rw [ht]
  simp only [s,holding,gainAtRows,levels,assocGet_map_finRange,y,x,score,improvement,n]
  ring

omit [DecidableEq H] pop in
private theorem binary (o t y room : ℝ)
    (h : (if 0 < y then y - (o-t) else -(y - (o-t))) ≤ room) :
    (if 0 < y then t else o) - min o t ≤ timerDecisionRounding y room := by
  change _ ≤ max 0 (room - |y|)
  by_cases hy : 0 < y
  · rw [ite_eq_left hy] at h ⊢
    rw [abs_of_pos hy]
    rcases min_choice o t with e | e <;> rw [e]
    · exact le_trans (by linarith only [h] : t - o ≤ room - y) (le_max_right ..)
    rw [sub_self]; exact le_max_left ..
  rw [ite_eq_right hy] at h ⊢
  rw [abs_of_nonpos (le_of_not_gt hy)]
  rcases min_choice o t with e | e <;> rw [e]
  · rw [sub_self]; exact le_max_left ..
  exact le_trans (by linarith only [h] : o - t ≤ room - -y) (le_max_right ..)

theorem gate_bound (w : Fin R → List ℕ)
    (hs : 0 ≤ p.weights.sync) (hm : 0 ≤ p.weights.missed * g.rate)
    (hd : 0 ≤ p.weights.discontinuities * (g.rate / (g.capBlock : ℝ)))
    (hl : isLargeStep p old.levels best = true) :
    let n : ℝ := (max 1 R : ℕ)
    let fee := jumpThreshold g p old.levels best
    let score := evalBayesErmScore g p (restored g p old st w) st.lastTarget
    let o := score (previousGrid p old.levels) / n
    let t := (score best + fee) / n
    (if fee < improvement g p old st best then t else o) - min o t ≤ regret g p old st best := by
  intro n fee score o t
  let gain := improvement g p old st best
  have hn : 0 < n := Nat.cast_pos.mpr (by omega)
  have hy : 0 < (gain - fee) / n ↔ fee < gain := by rw [lt_div_iff₀ hn,zero_mul,sub_pos]
  have h := timerGain_pairs g p old (holding p old st) (levels best) w
    (decide (fee < gain)) hs hm hd
  have he := reprice g p old st best w
  let room := timerPairSide g p old (holding p old st) (levels best) (decide (fee < gain))
  have ha : (if 0 < (gain - fee) / n then (gain - fee) / n - (o-t)
      else -((gain - fee) / n - (o-t))) ≤ room := by
    rw [if_congr hy rfl rfl,show (gain - fee) / n - (o-t) = _ from he]
    simp only [decide_eq_true_eq] at h
    exact h
  have hb := binary o t _ room ha
  rw [if_congr hy rfl rfl] at hb
  unfold regret jumpPairRisk
  rw [ite_eq_left hl]
  exact hb

theorem regret_bounds (hd : 0 ≤ p.weights.discontinuities * (g.rate / (g.capBlock : ℝ))) :
    regret g p old st best ∈ Set.Icc 0
      (p.weights.discontinuities * (g.rate / (g.capBlock : ℝ))) := by
  unfold regret jumpPairRisk
  split
  · let fee := jumpThreshold g p old.levels best
    let gain := improvement g p old st best
    let room := timerPairSide g p old (holding p old st) (levels best) (decide (fee < gain))
    change max 0 (room - |(gain - fee) / ((max 1 R : ℕ) : ℝ)|) ∈ _
    exact ⟨le_max_left ..,max_le hd ((sub_le_self _ (abs_nonneg _)).trans
      (timerPairSide_bounds _ _ _ _ _ _ hd).2)⟩
  exact ⟨le_rfl,hd⟩

/-- A fixed comparison on the completed tables. Only the middle
term, between the two feasible command prices, uses the jump test. -/
structure Bill where
  gain : ℝ
  downstream : ℝ
  alternative : ℝ
  gate : ℝ

def Bill.valid (v : Bill) := v.gain ≤ v.downstream + v.alternative + v.gate

def bypass (gain : ℝ) : Bill := ⟨gain,gain,0,0⟩

def bill (proposal : List (Fin R × ℝ)) (w : Fin R → List ℕ) : Bill :=
  let n : ℝ := (max 1 R : ℕ)
  let rows := restored g p old st w
  let x := gainAtRows g p old st proposal rows
  if isLargeStep p old.levels best then
    let score := evalBayesErmScore g p rows st.lastTarget
    let pay (lv : List (Fin R × ℝ)) :=
      let f := fun r => assocGet lv r (0 : ℝ)
      (score f + motionPrice g p old.levels f) / n
    let fee := jumpThreshold g p old.levels best
    let o := score (previousGrid p old.levels) / n
    let t := (score best + fee) / n
    let picked := if fee < improvement g p old st best then t else o
    ⟨x,pay st.levels - picked,min o t - pay proposal,regret g p old st best⟩
  else bypass x

omit [DecidableEq H] pop in
private theorem bypass_valid (x : ℝ) : (bypass x).valid := by
  simp only [Bill.valid,bypass,add_zero,le_refl]

theorem bill_valid (proposal : List (Fin R × ℝ)) (w : Fin R → List ℕ)
    (hs : 0 ≤ p.weights.sync) (hm : 0 ≤ p.weights.missed * g.rate)
    (hd : 0 ≤ p.weights.discontinuities * (g.rate / (g.capBlock : ℝ))) :
    (bill g p old st best proposal w).valid := by
  unfold bill
  dsimp only
  split
  next hl =>
    have h := gate_bound g p old st best w hs hm hd hl
    dsimp only [Bill.valid,gainAtRows] at h ⊢
    rw [sub_div]
    linarith only [h]
  exact bypass_valid _

theorem bill_gate (proposal : List (Fin R × ℝ)) (w : Fin R → List ℕ) :
    (bill g p old st best proposal w).gate = regret g p old st best := by
  unfold bill
  dsimp only
  split
  · rfl
  next h =>
    unfold regret jumpPairRisk
    rw [ite_eq_right h]
    rfl

/-- Evaluate the diagnostic with the same lists used by the native
trace. This is a scalar identity on exact reals, with no Float error claim. -/
theorem trace_eq :
    let rows := timerRows g p old st
    let chosen := chooseBayesErmList g p rows st.lastTarget
    let score := evalBayesErmScoreList g p rows st.lastTarget
    let gain := score ((List.finRange R).map (previousGrid p old.levels)) - score chosen
    let candidate := chooseBayesErm g p st.edges st.lastTarget (decisionStats p old st)
    (jumpPairRisk g p old st (fun r => chosen.getD r.val s0) gain).2.2 =
      regret g p old st candidate := by
  dsimp only [timerRows]
  simp only [chooseBayesErmList_eq,finRange_map_getD,evalBayesErmScoreList_eq]
  rfl

end Window

omit [DecidableEq H] pop in
private theorem Bill.cover (v : Bill) (h : v.valid) (z : ℝ) (e : ℝ≥0) :
    z ≤ max 0 (z - e * v.gain) + e * (v.downstream + v.alternative) + e * v.gate := by
  have ht := mul_le_mul_of_nonneg_left h e.coe_nonneg
  linarith only [ht,le_max_right 0 (z - e * v.gain)]

section Network
variable [TimingSupport pop] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (j : ℕ)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn
local notation "F" => fixed dep la c hk j
local notation "M" => menu dep la c hk j

omit [Fintype H] [TimingSupport pop] in
include hk in
/-- On a large proposal, the first-stage vector is the unrestricted
one exactly when the trace passes the strict fee test. The issued
command can still differ, which is why the downstream term is needed. -/
theorem large_base (old st : AlgState H R ℝ) :
    let p := (params)
    let stats := decisionStats p old st
    let best := chooseBayesErm (cfg) p st.edges st.lastTarget stats
    let base := chooseLevelsHystBase (cfg) p st.edges st.lastTarget stats old.levels
    isLargeStep p old.levels best = true →
      (base = best ↔ jumpThreshold (cfg) p old.levels best < improvement (cfg) p old st best) := by
  intro p stats best base hl
  have hlarge := (isLargeStep_iff p old.levels best).mp hl
  have hn : ¬ old.levels.isEmpty := fun h => hlarge (Or.inl h)
  constructor
  · intro he
    have hg : 0 ≤ (1 / 2 : ℝ) * (p.knobs.lqrGateFrac * p.syncErrGate) :=
      mul_nonneg (by norm_num) (mul_nonneg hk.lqrGateFrac_pos.le
        (tightParams_syncErrGate_nonneg dep la c hk))
    rcases chooseLevelsHystBase_smooth_or_jump (cfg) p st.edges st.lastTarget stats old.levels
        (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hn)) hk.maxLat_pos hg
        hk.speedBound_nonneg hk.ermRoundDur_pos.le with hs | ⟨_,hj⟩
    · apply False.elim
      apply hlarge
      right
      rw [← he]
      exact hs
    exact hj
  intro hj
  have hj' : AlgScalar.lt (jumpThreshold (cfg) p old.levels best)
      (improvement (cfg) p old st best) = true := decide_eq_true hj
  unfold base chooseLevelsHystBase
  rw [ite_eq_right hn]
  dsimp only
  split
  · rfl
  split
  · rfl
  next h => exact (h hj').elim

/-- Only charge an alternative that changes the actual transport state.
For a member of the menu this forces the second command. The posterior
still pays for any difference between the continuations in all cases. -/
def review (w : RestoredPairs H R) (τ : Policy dep la c kn) (u : UnifiedSpace H R) : Bill :=
  if active dep la c hk j u ∧ ¬ sameStep dep la c hk j τ u then
    let v := retained dep la c (kn := kn) (view dep la c hk j u)
    let best := chooseBayesErm (cfg) (params) v.2.edges v.2.lastTarget (decisionStats (params) v.1 v.2)
    bill (cfg) (params) v.1 v.2 best (timerProposal (cfg) (params) v.1 v.2) (w j u)
  else bypass 0

omit [Fintype H] [DecidableEq H] pop in
private theorem break_nonneg : 0 ≤ breakRate dep c :=
  mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _))

variable (w : RestoredPairs H R)

theorem review_valid (τ : Policy dep la c kn) (u : UnifiedSpace H R) :
    (review dep la c hk j w τ u).valid := by
  unfold review
  split
  · exact bill_valid _ _ _ _ _ _ _ c.sync.coe_nonneg
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (break_nonneg dep c)
  exact bypass_valid _

theorem review_gate (τ : Policy dep la c kn) (u : UnifiedSpace H R) :
    (review dep la c hk j w τ u).gate ∈ Set.Icc 0
      (if active dep la c hk j u then breakRate dep c else 0) := by
  unfold review
  by_cases h : active dep la c hk j u ∧ ¬ sameStep dep la c hk j τ u
  · rw [ite_eq_left h,ite_eq_left h.1]
    dsimp only
    rw [bill_gate]
    exact regret_bounds _ _ _ _ _ (break_nonneg dep c)
  rw [ite_eq_right h]
  refine ⟨le_rfl,?_⟩
  split
  · exact break_nonneg dep c
  exact le_rfl

theorem review_gain (τ : Policy dep la c kn) (u : UnifiedSpace H R) :
    (review dep la c hk j w τ u).gain =
      if sameStep dep la c hk j τ u then 0 else completedReadout dep la c hk j w u := by
  by_cases ha : active dep la c hk j u
  · by_cases he : sameStep dep la c hk j τ u
    · simp only [review,he,not_true_eq_false,and_false,ite_false,ite_true,bypass]
    simp only [review,ha,he,not_false_eq_true,and_self,ite_true,ite_false,completedReadout,bill]
    split <;> rfl
  simp only [review,ha,false_and,ite_false,bypass,completedReadout,ite_self]

/-- A pathwise bound on just the extra charge for missing adjacency
reports, uniform in the horizon and all the continuation policies. -/
theorem gate_sum (B : ℕ) (α : ℝ≥0) (τ : ℕ → Policy dep la c kn) (u : UnifiedSpace H R) :
    ∑ i ∈ range B, (exposure dep kn B α : ℝ) * (review dep la c hk i w (τ i) u).gate ≤
      α * breakRate dep c :=
  exposure_sum dep la c hk u B α (break_nonneg dep c)
    (fun i => (review_gate dep la c hk i w (τ i) u).2)

def limit (e : ℝ≥0) (u : UnifiedSpace H R) : ℝ :=
  if active dep la c hk j u then (e : ℝ) * breakRate dep c else 0

private theorem limit_measurable (e : ℝ≥0) :
    Measurable (fun u => ENNReal.ofReal (limit dep la c hk j e u)) := by
  have hm := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  exact ENNReal.measurable_ofReal.comp
    (Measurable.ite (hm _ (active_observable dep la c hk j)) measurable_const measurable_const)

def ceiling (e : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (limit dep la c hk j e u) ∂unifiedMeasure

theorem ceiling_sum (B : ℕ) (α : ℝ≥0) :
    ∑ i ∈ range B, ceiling dep la c hk i (exposure dep kn B α) ≤
      ENNReal.ofReal (α * breakRate dep c) := by
  let e := exposure dep kn B α
  let f := fun i u => ENNReal.ofReal (limit dep la c hk i e u)
  unfold ceiling
  rw [← lintegral_finsetSum (f := f) _ (fun i _ => limit_measurable dep la c hk i e)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (α * breakRate dep c)) ?_).trans
    (by rw [lintegral_const, measure_univ, mul_one])
  intro u
  have hn (i) (_ : i ∈ range B) : 0 ≤ limit dep la c hk i e u := by
    unfold limit
    split
    · exact mul_nonneg e.coe_nonneg (break_nonneg dep c)
    exact le_rfl
  dsimp only [f]
  rw [← ENNReal.ofReal_sum_of_nonneg hn]
  exact ENNReal.ofReal_le_ofReal (exposed_sum dep la c hk u B α (break_nonneg dep c) fun _ => le_rfl)

variable (L : ℝ≥0) (n : ℕ) (e : ℝ≥0)

def posterior (π τ : Policy dep la c kn) :=
  unifiedMeasure[difference dep la c L n π τ | memory dep la c hk j]

/-- Keep both signs of the same posterior before optimizing over policies. -/
def credit (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (max 0 (-posterior dep la c hk j L n π τ u)) ∂unifiedMeasure

/-- Three open prices. Only an underestimate of the saving can hide
an improvement. The smaller step, cap and descent changes enter with
their signs, including any advantage over the two original prices. -/
def remaining (π τ : Policy dep la c kn) (u : UnifiedSpace H R) : ℝ :=
  let z := posterior dep la c hk j L n π τ u
  let v := review dep la c hk j w τ u
  if 0 < z then max 0 (z - e * v.gain) + e * (v.downstream + v.alternative) else 0

def debit (π τ : Policy dep la c kn) (u : UnifiedSpace H R) : ℝ :=
  if 0 < posterior dep la c hk j L n π τ u then e * (review dep la c hk j w τ u).gate else 0

def pair (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  (∫⁻ u, ENNReal.ofReal (remaining dep la c hk j w L n e π τ u +
    debit dep la c hk j w L n e π τ u) ∂unifiedMeasure) - credit dep la c hk j L n π τ

def rest (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  (∫⁻ u, ENNReal.ofReal (remaining dep la c hk j w L n e π τ u) ∂unifiedMeasure) -
    credit dep la c hk j L n π τ

theorem pair_bounds (π τ : Policy dep la c kn) :
    pair dep la c hk j w L n e π τ ∈ Set.Icc
      (price dep la c L n π.val - price dep la c L n τ.val)
      (rest dep la c hk j w L n e π τ + ceiling dep la c hk j e) := by
  constructor
  · have hu := (memory_le dep la c hk j).trans (history_le dep la c hk j)
    let z := posterior dep la c hk j L n π τ
    have hi : Integrable z unifiedMeasure := integrable_condExp
    rw [price_sub,← integral_condExp hu]
    refine (signed_mean hi).le.trans ?_
    refine tsub_le_tsub (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_) le_rfl
    dsimp only [remaining,debit]
    change max 0 (z u) ≤ (if 0 < z u then _ else _) + (if 0 < z u then _ else _)
    by_cases h : 0 < z u
    · rw [max_eq_right h.le,ite_eq_left h,ite_eq_left h]
      exact Bill.cover _ (review_valid dep la c hk j w τ u) (z u) e
    rw [max_eq_left (le_of_not_gt h),ite_eq_right h,ite_eq_right h,add_zero]
  unfold pair rest ceiling
  rw [tsub_le_iff_right,add_right_comm]
  refine le_trans ?_ (add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl)
  rw [← lintegral_add_right _ (limit_measurable dep la c hk j e)]
  refine lintegral_mono fun u => ENNReal.ofReal_add_le.trans (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal ?_))
  have h := mul_le_mul_of_nonneg_left (review_gate dep la c hk j w τ u).2 e.coe_nonneg
  rw [mul_ite,mul_zero] at h
  unfold debit
  split
  · exact h
  exact (mul_nonneg e.coe_nonneg (review_gate dep la c hk j w τ u).1).trans h

/-- Optimize only after evaluating a pair on the whole prior. -/
def estimate (f : Policy dep la c kn → Policy dep la c kn → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (M) τ, ⨅ π, ⨅ _ : (F) π, f π τ

local notation "eval" => estimate dep la c hk j
local notation "full" => pair dep la c hk j w L n e
local notation "unpaid" => rest dep la c hk j w L n e

theorem estimate_bounds :
    (eval) (full) ∈ Set.Icc (loss dep la c hk j L n)
      ((eval) (unpaid) + ceiling dep la c hk j e) := by
  unfold loss estimate
  rw [Set.mem_Icc]
  constructor
  · simp only [fullValue,ENNReal.sub_iInf]
    refine iSup_mono fun τ => iSup_mono fun _ => le_iInf fun π => le_iInf fun hπ => ?_
    exact (tsub_le_tsub (iInf_le_of_le π (iInf_le_of_le hπ le_rfl)) le_rfl).trans
      (pair_bounds dep la c hk j w L n e π τ).1
  refine iSup_le fun τ => iSup_le fun hτ => ?_
  refine le_trans ?_ (add_le_add (le_iSup_of_le τ (le_iSup_of_le hτ le_rfl)) le_rfl)
  simp_rw [ENNReal.iInf_add]
  exact iInf_mono fun π => iInf_mono fun _ => (pair_bounds dep la c hk j w L n e π τ).2

/-- Preserve the smaller bound if the signed timer comparison already
does better. Both prices refer to the same two sets of continuations. -/
def term : ℝ≥0∞ :=
  parts dep la c hk j L n (min (charge dep la c hk j L n e) ((eval) (full)))

def remainder : ℝ≥0∞ := parts dep la c hk j L n ((eval) (unpaid))

theorem term_bounds :
    term dep la c hk j w L n e ∈ Set.Icc (residualBetween dep la c L n hk j)
      (remainder dep la c hk j w L n e + ceiling dep la c hk j e) := by
  rw [← parts_loss]
  have h := estimate_bounds dep la c hk j w L n e
  have below := le_min (charge_bounds dep la c hk j L n e).1 h.1
  refine ⟨add_le_add (add_le_add le_rfl (tsub_le_tsub (add_le_add below le_rfl) le_rfl)) le_rfl,?_⟩
  have hi := (min_le_right (charge dep la c hk j L n e) _).trans h.2
  refine le_trans (b := parts dep la c hk j L n ((eval) (unpaid) + ceiling dep la c hk j e))
    (add_le_add (add_le_add le_rfl (tsub_le_tsub (add_le_add hi le_rfl) le_rfl)) le_rfl) ?_
  exact (parts_ineq (y := (eval) (unpaid)) (x := (eval) (unpaid) + ceiling dep la c hk j e)
    (r := ceiling dep la c hk j e) ⟨le_self_add,le_rfl⟩ _ _ _ _).2

theorem term_le :
    term dep la c hk j w L n e ≤ parts dep la c hk j L n (charge dep la c hk j L n e) :=
  add_le_add (add_le_add le_rfl (tsub_le_tsub (add_le_add (min_le_left ..) le_rfl) le_rfl)) le_rfl

local notation "B" => handoversThrough (cfg) n

def residual (α : ℝ≥0) : ℝ≥0∞ :=
  initialLoss dep la c L n hk + ∑ i ∈ range (B),
    (senderLoss dep la c L n hk i + term dep la c hk i w L n (exposure dep kn (B) α))

def otherCosts (α : ℝ≥0) : ℝ≥0∞ :=
  initialLoss dep la c L n hk + ∑ i ∈ range (B),
    (senderLoss dep la c L n hk i + remainder dep la c hk i w L n (exposure dep kn (B) α))

/-- The price of the early test replaces a part of betweenLoss after
the receiver charge. Both choices of estimate are available at each
handover. The error from missing pairs alone is uniform in both limits. -/
theorem residual_bounds (α : ℝ≥0) :
    residual dep la c hk w L n α ∈ Set.Icc (residualDecisions dep la c L n hk)
      (min (Timer.residual dep la c hk L n α)
        (otherCosts dep la c hk w L n α + ENNReal.ofReal (α * breakRate dep c))) := by
  refine ⟨add_le_add le_rfl (sum_le_sum fun i _ =>
    add_le_add le_rfl (term_bounds dep la c hk i w L n _).1), le_min ?_ ?_⟩
  · exact add_le_add le_rfl (sum_le_sum fun i _ =>
      add_le_add le_rfl (term_le dep la c hk i w L n _))
  refine le_trans ?_ (add_le_add le_rfl (ceiling_sum dep la c hk (B) α))
  unfold otherCosts
  rw [add_assoc,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (term_bounds dep la c hk i w L n _).2

/-- All six prices, arbitrary finite networks and any admissible
comparison policy. The signed posterior and receiver terms remain open. -/
theorem excess_le_jump {A : Type} {τ : CodedSolution H R A}
    (hτ : UnifiedCompared dep la c kn.speedBound A τ) (α : ℝ≥0 → ℕ → ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun i => residual dep la c hk w l i (α l i)) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        commandServiceRate dep la c hk)) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_
      (add_le_add le_rfl (commandServiceRate_eq dep la c hk).ge)))
  exact limsup_le_limsup (Eventually.of_forall fun i =>
    (residual_bounds dep la c hk w l i (α l i)).1)

end Network
end Unisono.Solutions.Tight.Bellman.Timer.Jump
