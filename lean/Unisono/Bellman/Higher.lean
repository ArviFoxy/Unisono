-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.RunEstimate
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable

/-!
# Higher deadlines at a sender commitment

Include the issued schedule and every strictly higher common grid
deadline. The sender cannot select the best deadline after observing
the next round. Project each signed saving onto its retained memory
before maximizing. Keep the change in future playback in the paired
continuation price.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Timer.Deadlines

open MeasureTheory Filter Finset Receipts
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

section Choice
variable {Ω : Type} {u : MeasurableSpace Ω} [v : MeasurableSpace Ω]
  {μ : Measure Ω} (g : ℕ)

/-- The same finite search as in the evaluator. -/
theorem best_spec (z : ℕ → ℝ) :
    Higher.best g z ≤ g ∧ ∀ j ≤ g, z j ≤ z (Higher.best g z) := by
  obtain ⟨hb,he,hl⟩ := cheapestCap_spec g (fun j => -z j)
  exact ⟨hb,fun j hj => neg_le_neg_iff.mp (he.ge.trans (hl j hj))⟩

omit v in
private theorem measurable_best {z : Ω → ℕ → ℝ}
    (hz : ∀ j, Measurable[u] fun p => z p j) :
    Measurable[u] fun p => Higher.best g (z p) := by
  let step := fun p (x : ℕ × ℝ) j =>
    if decide (-z p j < x.2) then (j,-z p j) else x
  have hs (j : ℕ) : Measurable[u.prod inferInstance] fun a : Ω × ℕ × ℝ =>
      step a.1 a.2 j := by
    simp only [step,decide_eq_true_eq]
    have h : Measurable[u.prod inferInstance] (fun a : Ω × ℕ × ℝ => -z a.1 j) :=
      (hz j).neg.comp measurable_fst
    exact Measurable.ite (measurableSet_lt h measurable_snd.snd)
      (measurable_const.prodMk h) measurable_snd
  exact (@measurable_list_foldl_const ℕ Ω (ℕ × ℝ) u _ step
    (fun p => (0,-z p 0)) (List.range (g+1)) hs
    (measurable_const.prodMk (hz 0).neg)).fst

omit v in
private theorem selected_sum (z : Ω → ℕ → ℝ) {x : Ω → ℕ} (hx : ∀ p, x p ≤ g) :
    (fun p => z p (x p)) = fun p =>
      ∑ j ∈ range (g+1), {a | x a = j}.indicator (fun a => z a j) p := by
  funext p
  simp only [Set.indicator,Set.mem_ofPred_eq]
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (hx p)))]

theorem selected_integrable {z : Ω → ℕ → ℝ}
    (hz : ∀ j, Integrable (fun p => z p j) μ)
    {x : Ω → ℕ} (hm : Measurable x) (hx : ∀ p, x p ≤ g) :
    Integrable (fun p => z p (x p)) μ := by
  rw [selected_sum g z hx]
  exact integrable_finsetSum _ fun j _ =>
    (hz j).indicator (measurableSet_eq_fun hm measurable_const)

private theorem selected_projection [IsFiniteMeasure μ] (hu : u ≤ v)
    {z : Ω → ℕ → ℝ} (hz : ∀ j, Integrable (fun p => z p j) μ)
    {x : Ω → ℕ} (hm : Measurable[u] x) (hx : ∀ p, x p ≤ g) :
    let q := fun p j => μ[fun a => z a j | u] p
    (∫ p, q p (x p) ∂μ) = ∫ p, z p (x p) ∂μ := by
  intro q
  have hs (j : ℕ) : MeasurableSet[u] {p | x p = j} :=
    measurableSet_eq_fun hm measurable_const
  have hi (j : ℕ) : Integrable (fun p => q p j) μ := integrable_condExp
  rw [selected_sum g q hx, selected_sum g z hx,
    integral_finsetSum _ (fun j _ => (hi j).indicator (hu _ (hs j))),
    integral_finsetSum _ (fun j _ => (hz j).indicator (hu _ (hs j)))]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_indicator (hu _ (hs j)),integral_indicator (hu _ (hs j))]
  exact setIntegral_condExp hu (hz j) (hs j)

/-- The ranking error is the change in the price difference minus
the forecast margin. A shared offset on all deadlines cancels. -/
theorem regret (f z : ℕ → ℝ) :
    let i := Higher.best g f
    let j := Higher.best g z
    0 ≤ f i - f j ∧ 0 ≤ z j - z i ∧
      z j - z i = (z j - f j) - (z i - f i) - (f i - f j) := by
  intro i j
  exact ⟨sub_nonneg.mpr ((best_spec g f).2 j (best_spec g z).1),
    sub_nonneg.mpr ((best_spec g z).2 i (best_spec g f).1),by ring⟩

end Choice

section Observable
variable {Ω H : Type} [MeasurableSpace Ω] {R : ℕ} [pop : WorldPrior ℝ]
  (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)

omit pop in
theorem measurable_levels {l : Ω → List (Fin R × ℝ)} (hl : Measurable l) (j : ℕ) :
    Measurable fun w => Higher.levels p (l w) j := by
  let g := max 1 p.knobs.latGrid
  let t := gridPoint g p.knobs.maxLat j
  have hi : MeasurableSet {w | Higher.eligible p (l w) j} := by
    simp only [Higher.eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_finRange,true_implies,AlgScalar.lt,Set.ofPred_and,Set.ofPred_forall]
    exact ((MeasurableSet.const _).inter (MeasurableSet.const _)).inter (MeasurableSet.iInter fun r =>
      measurableSet_lt (measurable_assocGet hl measurable_const measurable_const) measurable_const)
  refine Measurable.ite hi ?_ hl
  exact measurable_list_map (g := fun _ (z : Fin R × ℝ) => (z.1,t))
    (measurable_snd.fst.prodMk measurable_const) hl

omit pop in
private theorem measurable_acc {f : Ω → Fin R → ℝ}
    (h : ∀ r, Measurable fun w => f w r) :
    Measurable fun w => (List.finRange R).foldl (fun a r => a + f w r) (0 : ℝ) :=
  measurable_list_foldl_const (step := fun w a r => a + f w r) _
    (fun r => measurable_snd.add ((h r).comp measurable_fst)) measurable_const

omit pop in
private theorem measurable_mean {f : Ω → Fin R → ℝ}
    (h : ∀ r, Measurable fun w => f w r) :
    Measurable fun w => levelMean (f w) := by
  unfold levelMean
  by_cases hr : R = 0
  · simp only [hr,↓reduceIte]
    exact measurable_const
  simp only [hr,↓reduceIte]
  exact (measurable_acc h).div_const _

private theorem measurable_bill {old lv : Ω → List (Fin R × ℝ)} {t : Ω → ℝ}
    {a : Ω → Fin R → ℕ → ℝ} (ho : Measurable old) (hl : Measurable lv)
    (ht : Measurable t) (ha : ∀ r j, Measurable fun w => a w r j) :
    Measurable fun w => (Higher.bill cfg p (old w) (lv w) (t w) (a w)).total := by
  let x := fun w r => assocGet (lv w) r (0 : ℝ)
  have hx (r : Fin R) : Measurable fun w => x w r :=
    measurable_assocGet hl measurable_const measurable_const
  have hm : Measurable fun w => levelMean (x w) := measurable_mean hx
  have hs : Measurable fun w => levelSpread p (x w) :=
    measurable_acc (f := fun w r => p.weights.sync *
      ((x w r - levelMean (x w)) * (x w r - levelMean (x w)))) fun r =>
        measurable_const.mul (((hx r).sub hm).mul ((hx r).sub hm))
  have hb (r : Fin R) : Measurable fun w => timerBin p r (lv w) :=
    measurable_gridFloorIdx _ _ (hx r)
  have hc (r : Fin R) : Measurable fun w => a w r (timerBin p r (lv w)) :=
    (measurable_from_prod_countable_left (f := fun z : Ω × ℕ => a z.1 r z.2) (ha r)).comp
      (measurable_id.prodMk (hb r))
  have hd := measurable_motionPrice cfg p ho hx
  have hi := measurable_mean (f := fun w r => p.weights.latency * x w r +
    p.weights.tracking * ((x w r - t w) * (x w r - t w))) (fun r =>
      (measurable_const.mul (hx r)).add (measurable_const.mul
        (((hx r).sub ht).mul ((hx r).sub ht))))
  exact ((hi.add (hs.div_const _)).add (hd.div_const _)).add
    (measurable_mean (f := fun w r => a w r (timerBin p r (lv w))) hc)

end Observable

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate
local notation "U" => UnifiedSpace H R
local notation "G" => max 1 kn.latGrid

section One
variable (b n : ℕ)
local notation "F" => memory dep la c hk b
local notation "kept" => retained dep la c (kn := kn) ∘ view dep la c hk b

/-- Gain over the issued schedule, in objective units per speaker-second.
Only the unavailable-block bill changes between forecast and replay. -/
def saving (a : U → Fin R → ℕ → ℝ) (p : U) (j : ℕ) : ℝ :=
  let s := (kept) p
  let atIndex := fun k => Higher.bill (cfg) (tp) s.1.levels
    (Higher.levels (tp) s.2.levels k) s.2.lastTarget (a p)
  (atIndex 0).total - (atIndex j).total

def forecast (p : U) : ℕ → ℝ :=
  saving dep la c hk b (fun w r j =>
    let u := (kept) w
    let row := speakerMissFactor (cfg) (tp) u.2.edges u.2.lastTarget r (decisionStats (tp) u.1 u.2 r)
    forecastMissPrice (cfg) (tp) * row.getD j s1) p

def replay (p : U) : ℕ → ℝ :=
  saving dep la c hk b (fun w r j =>
    receiptScan (receiptPrice (cfg) (tp) ((kept) w).2.lastTarget j)
      (closed dep la c hk b w r j) n / ((max 1 n : ℕ) : ℝ)) p

/-- The analysis clips one opportunity, never a playback cost.
The paired error retains any excess beyond this scale. -/
def signal (p : U) (j : ℕ) : ℝ :=
  if active dep la c hk b p then receiptSignal (M) (replay dep la c hk b n p j) else 0

local notation "Y" => signal dep la c hk b n
local notation "f" => forecast dep la c hk b

theorem world_le : (F) ≤ inferInstanceAs (MeasurableSpace (U)) :=
  (memory_le dep la c hk b).trans (history_le dep la c hk b)

private theorem measurable_saving {u : MeasurableSpace (U)} (hu : (F) ≤ u)
    {a : U → Fin R → ℕ → ℝ} (ha : ∀ r j, Measurable[u] fun w => a w r j) (j : ℕ) :
    Measurable[u] fun w => saving dep la c hk b a w j := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have ho := (show Measurable[(F)] (kept) from comap_measurable _).mono hu le_rfl
  have hl := measurable_algState_g5.snd.snd.fst.comp ho.snd
  have hm (k : ℕ) := @measurable_bill (U) H u R pop (cfg) (tp) _ _ _
    a (measurable_algState_g5.snd.snd.fst.comp ho.fst)
    (@measurable_levels (U) u R (tp) _ hl k)
    (measurable_algState_g2.snd.snd.snd.snd.comp ho.snd) ha
  exact (hm 0).sub (hm j)

theorem forecast_observable (j : ℕ) : Measurable[(F)] fun p => (f) p j := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hs : Measurable[(F)] (kept) := comap_measurable _
  unfold forecast
  exact measurable_saving dep la c hk b le_rfl (fun r k =>
    measurable_const.mul ((measurable_timerEntry (cfg) (tp) r k).1.comp hs)) j

theorem replay_measurable (j : ℕ) : Measurable fun p => replay dep la c hk b n p j := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hs := (show Measurable[(F)] (kept) from comap_measurable _).mono
    (world_le dep la c hk b) le_rfl
  unfold replay
  refine measurable_saving dep la c hk b (world_le dep la c hk b) (fun r k => ?_) j
  refine (measurable_scan (measurable_const.mul
    ((measurable_timerEntry (cfg) (tp) r k).2.comp hs)) ?_ n).div_const _
  intro i
  simpa only [closed,ite_eq_right_iff,Bool.false_eq_true,imp_false,Set.compl_ofPred] using
    (available_measurable dep la c hk b r k i).compl

theorem signal_measurable (j : ℕ) : Measurable fun p => (Y) p j := by
  have hr := replay_measurable dep la c hk b n j
  exact Measurable.ite (measurable_active dep la c hk b)
    (measurable_const.max (measurable_const.min hr)) measurable_const

theorem signal_bound (p : U) (j : ℕ) :
    |(Y) p j| ≤ if active dep la c hk b p then (M) else 0 := by
  have hm : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  rw [signal]
  split
  · exact abs_le.mpr ⟨le_max_left ..,max_le ((neg_nonpos.mpr hm).trans hm) (min_le_left ..)⟩
  exact (abs_zero).le

theorem signal_integrable (j : ℕ) : Integrable (fun p => (Y) p j) unifiedMeasure := by
  refine (integrable_const (M)).mono' (signal_measurable dep la c hk b n j).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (signal_bound dep la c hk b n p j).trans ?_
  split
  · exact le_rfl
  exact mul_nonneg c.missed.coe_nonneg dep.rate_pos.le

/-- Conditional price for each action. The same observations must
select a single action on all indistinguishable histories. -/
def posterior (p : U) (j : ℕ) : ℝ := unifiedMeasure[fun a => (Y) a j | (F)] p

local notation "Q" => posterior dep la c hk b n
local notation "choose" => Higher.best (G)

def allowed (x : U → ℕ) := Measurable[(F)] x ∧ ∀ p, x p ≤ (G)

/-- Maximize the conditional mean, with the same retained state for
every deadline, for either the full signal or a restricted receipt window. -/
def fromSignal (z : U → ℕ → ℝ) (p : U) :=
  (choose) fun j => unifiedMeasure[fun a => z a j | (F)] p

theorem fromSignal_allowed (z : U → ℕ → ℝ) :
    allowed dep la c hk b (fromSignal dep la c hk b z) :=
  ⟨measurable_best _ (z := fun p j => unifiedMeasure[fun a => z a j | (F)] p)
    (fun _ => stronglyMeasurable_condExp.measurable),
    fun p => (best_spec _ (fun j => unifiedMeasure[fun a => z a j | (F)] p)).1⟩

theorem fromSignal_best {z : U → ℕ → ℝ}
    (hz : ∀ j, Integrable (fun p => z p j) unifiedMeasure)
    {x : U → ℕ} (hx : allowed dep la c hk b x) :
    (∫ p, z p (x p) ∂unifiedMeasure) ≤
      ∫ p, z p (fromSignal dep la c hk b z p) ∂unifiedMeasure := by
  let q := fun p j => unifiedMeasure[fun a => z a j | (F)] p
  have hu := world_le dep la c hk b
  have he {y : U → ℕ} (hy : allowed dep la c hk b y) :
      (∫ p, q p (y p) ∂unifiedMeasure) = ∫ p, z p (y p) ∂unifiedMeasure :=
    selected_projection (G) hu (z := z) hz hy.1 hy.2
  have hi {y : U → ℕ} (hy : allowed dep la c hk b y) :
      Integrable (fun p => q p (y p)) unifiedMeasure :=
    selected_integrable (G) (z := q) (fun _ => integrable_condExp)
      (hy.1.mono hu le_rfl) hy.2
  have ho := fromSignal_allowed dep la c hk b z
  rw [← he hx, ← he ho]
  exact integral_mono (hi hx) (hi ho) fun p => (best_spec _ (q p)).2 _ (hx.2 p)

def predicted (p : U) := (choose) ((f) p)
def optimal (p : U) := (choose) ((Q) p)
def hindsight (p : U) := (choose) ((Y) p)

local notation "i₀" => predicted dep la c hk b
local notation "i₁" => optimal dep la c hk b n
local notation "i₂" => hindsight dep la c hk b n

theorem predicted_allowed : allowed dep la c hk b (i₀) :=
  ⟨measurable_best _ (forecast_observable dep la c hk b),fun p => (best_spec _ ((f) p)).1⟩

theorem optimal_allowed : allowed dep la c hk b (i₁) :=
  fromSignal_allowed dep la c hk b (Y)

private theorem conditional {x : U → ℕ} (hx : allowed dep la c hk b x) :
    (∫ p, (Q) p (x p) ∂unifiedMeasure) = ∫ p, (Y) p (x p) ∂unifiedMeasure :=
  selected_projection (G) (world_le dep la c hk b) (z := (Y))
    (signal_integrable dep la c hk b n) hx.1 hx.2

private theorem integrable_posterior {x : U → ℕ} (hx : allowed dep la c hk b x) :
    Integrable (fun p => (Q) p (x p)) unifiedMeasure :=
  selected_integrable (G) (z := (Q)) (fun _ => integrable_condExp)
    (hx.1.mono (world_le dep la c hk b) le_rfl) hx.2

/-- The value of changing just this timer, measured on the original
requests with the one-round motion price. -/
def valueAt (x : U → ℕ) := ∫ p, (Y) p (x p) ∂unifiedMeasure

local notation "valOf" => valueAt dep la c hk b n

theorem best_allowed {x : U → ℕ} (hx : allowed dep la c hk b x) :
    (valOf) x ≤ (valOf) (i₁) :=
  fromSignal_best dep la c hk b (z := (Y)) (signal_integrable dep la c hk b n) hx

private theorem keep_nonneg (p : U) : 0 ≤ (Y) p 0 := by
  rw [signal]
  split
  · change 0 ≤ max (-(M)) (min (M) (replay dep la c hk b n p 0))
    unfold replay saving
    dsimp only
    rw [sub_self]
    exact le_sup_of_le_right (le_min (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) le_rfl)
  exact le_rfl

theorem optimal_nonneg : 0 ≤ (valOf) (i₁) := by
  have h := best_allowed dep la c hk b n (x := fun _ => 0) ⟨measurable_const,fun _ => Nat.zero_le _⟩
  refine le_trans ?_ h
  unfold valueAt
  apply integral_nonneg
  intro p
  exact keep_nonneg dep la c hk b n p

private theorem replay_integrable : Integrable (fun p => (Y) p ((i₂) p)) unifiedMeasure :=
  selected_integrable (G) (z := (Y)) (signal_integrable dep la c hk b n)
    (measurable_best _ (signal_measurable dep la c hk b n)) fun p => (best_spec _ ((Y) p)).1

/-- An infeasible hindsight choice gives a replay upper bound. -/
theorem optimal_le_replay : (valOf) (i₁) ≤ (valOf) (i₂) := by
  have ho := optimal_allowed dep la c hk b n
  have hi {x : U → ℕ} (hx : Measurable x) (hb : ∀ p, x p ≤ (G)) :=
    selected_integrable (G) (z := (Y)) (signal_integrable dep la c hk b n) hx hb
  exact integral_mono (hi (ho.1.mono (world_le dep la c hk b) le_rfl) ho.2)
    (replay_integrable dep la c hk b n) fun p => (best_spec _ ((Y) p)).2 _ (ho.2 p)

def estimation (p : U) := (Q) p ((i₁) p) - (Q) p ((i₀) p)
def future := (valOf) (i₂) - (valOf) (i₁)

/-- Only the error in the relative value of the two relevant
deadlines, beyond their forecast margin, enters the estimation bill. -/
theorem estimation_eq (p : U) :
    let i := (i₀) p
    let j := (i₁) p
    let margin := (f) p i - (f) p j
    let err := fun k => (Q) p k - (f) p k
    0 ≤ margin ∧ 0 ≤ estimation dep la c hk b n p ∧
      estimation dep la c hk b n p = err j - err i - margin :=
  regret (G) ((f) p) ((Q) p)

theorem price_eq :
    (valOf) (i₁) = (valOf) (i₀) + ∫ p, estimation dep la c hk b n p ∂unifiedMeasure := by
  have hi := predicted_allowed dep la c hk b
  have hj := optimal_allowed dep la c hk b n
  unfold valueAt estimation
  rw [integral_sub (integrable_posterior dep la c hk b n hj)
    (integrable_posterior dep la c hk b n hi),conditional dep la c hk b n hj,
    conditional dep la c hk b n hi,add_sub_cancel]

/-- Distinguish the avoidable memory-based forecast error from the
advantage of deciding after the packet and callback sequence. -/
theorem replay_split :
    0 ≤ future dep la c hk b n ∧
    (valOf) (i₂) - (valOf) (i₀) =
      (∫ p, estimation dep la c hk b n p ∂unifiedMeasure) + future dep la c hk b n := by
  unfold future
  refine ⟨sub_nonneg.mpr (optimal_le_replay dep la c hk b n),?_⟩
  rw [price_eq]
  ring

/-- The amount of estimated service that can be credited towards
an actual cost difference. Negative mean replay gains earn no credit. -/
def credit (e : ℝ≥0) (x : U → ℕ) := ENNReal.ofReal (e * (valOf) x)
def budget (e : ℝ≥0) := credit dep la c hk b n e (i₁)
def replayBudget (e : ℝ≥0) := credit dep la c hk b n e (i₂)

theorem budget_split (e : ℝ≥0) :
    replayBudget dep la c hk b n e = budget dep la c hk b n e +
      ENNReal.ofReal (e * future dep la c hk b n) := by
  have ho := optimal_nonneg dep la c hk b n
  have hu := (replay_split dep la c hk b n).1
  unfold replayBudget budget credit
  rw [← ENNReal.ofReal_add (mul_nonneg e.coe_nonneg ho) (mul_nonneg e.coe_nonneg hu),
    ← mul_add,future,add_sub_cancel]

local notation "S" => unifiedTightSolution dep la c kn
local notation "W" => unifiedWorld dep
local notation "HostLog" => List (Event H R (AlgMsg H R ℝ × CodedSend))

/-- The replay changes just the deadlines on the actual outgoing
timer action. A continuation is still a policy over the whole prior. -/
def command (v : HostLog) (j : ℕ) : CodedAction H (AlgMsg H R ℝ) :=
  let (t,a) := runHostStep (cfg) (tp) dep.sender (v.map toAlgEvent)
  let lv := Higher.levels (tp) t.levels j
  AlgAction.toCodedAction (DerivedParams.fecKPos (tp)) (cfg).capBlock
    (useTimerProposal lv t a).2

theorem actions {p : U} (h : active dep la c hk b p) :
    let v := (view dep la c hk b p).2
    let s := senderAt dep la c kn ((W) p) (cut dep la c hk b p)
    let enc := AlgAction.toCodedAction (DerivedParams.fecKPos (tp)) (cfg).capBlock
    ∃ now, let a := stepHost (cfg) (tp) dep.sender s ⟨now,.timer⟩
           (S) dep.sender v = enc a.2 ∧ (kept) p = (s,a.1) ∧
            ∀ j, command dep la c (kn := kn) v j =
              enc (useTimerProposal (Higher.levels (tp) a.1.levels j) a.1 a.2).2 := by
  obtain ⟨now,hnow⟩ := view_timer dep la c hk h
  refine ⟨now,?_⟩
  simp only [Function.comp_apply,view,h,↓reduceIte,senderViews] at hnow ⊢
  simp only [command,retained,hnow,unifiedTightSolution_append,List.map_append,
    List.map_singleton,runTightHost_concat,runHostStep,List.foldl_append,List.foldl_cons,
    List.foldl_nil]
  exact ⟨rfl,rfl,fun _ => rfl⟩

def realizes (τ : Policy dep la c kn) (x : U → ℕ) : Prop :=
  prior dep la c hk b τ ∧ allowed dep la c hk b x ∧
    ∀ p, active dep la c hk b p →
      (x p = 0 ∧ sameStep dep la c hk b τ p) ∨
      (Higher.eligible (tp) ((kept) p).2.levels (x p) ∧
        τ.val dep.sender (view dep la c hk b p).2 =
          command dep la c (kn := kn) (view dep la c hk b p).2 (x p))

def offers (τ : Policy dep la c kn) := ∃ x, realizes dep la c hk b τ x

local notation "Off" => offers dep la c hk b
local notation "Fix" => fixed dep la c hk b

private theorem fixed_offers (τ : Policy dep la c kn) (h : (Fix) τ) : (Off) τ :=
  ⟨fun _ => 0,h.1,⟨measurable_const,fun _ => Nat.zero_le _⟩,fun p ha => Or.inl ⟨rfl,h.2 p ha⟩⟩

private theorem offers_after (τ : Policy dep la c kn) (h : (Off) τ) :
    afterAction dep la c hk b (live dep la c hk) τ :=
  h.choose_spec.1.1

variable (L : ℝ≥0) (N : ℕ)
local notation "V" => fullValue dep la c (kn := kn) L N

def loss := (V) (Fix) - (V) (Off)

theorem loss_le_between :
    loss dep la c hk b L N ≤ betweenLoss dep la c L N hk b :=
  tsub_le_tsub
    (le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le (before_fixed dep la c hk b h) le_rfl))
    (le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le (offers_after dep la c hk b τ h) le_rfl))

/-- Unexplained gain after crediting the *same* deadline change.
This retains differences in future controls, true playback, motion
and the five costs, including any excess over the clip. -/
def continuation (e : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (Off) τ, ⨅ x, ⨅ _ : realizes dep la c hk b τ x,
    ((V) (Fix) - price dep la c L N τ.val) - credit dep la c hk b n e x

def charge (e : ℝ≥0) :=
  continuation dep la c hk b n L N e + budget dep la c hk b n e

theorem charge_bounds (e : ℝ≥0) :
    charge dep la c hk b n L N e ∈ Set.Icc (loss dep la c hk b L N)
      (loss dep la c hk b L N + budget dep la c hk b n e) := by
  unfold charge continuation loss
  have he : (V) (Fix) - (V) (Off) =
      ⨆ τ, ⨆ _ : (Off) τ, (V) (Fix) - price dep la c L N τ.val := by
    simp only [fullValue,ENNReal.sub_iInf]
  rw [he]
  constructor
  · refine iSup_le fun τ => iSup_le fun ho => ?_
    refine le_trans ?_ (add_le_add (le_iSup_of_le τ (le_iSup_of_le ho le_rfl)) le_rfl)
    rw [← tsub_le_iff_right]
    refine le_iInf fun x => le_iInf fun hx => tsub_le_tsub_left ?_ _
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (best_allowed dep la c hk b n hx.2.1) e.coe_nonneg)
  refine add_le_add (iSup_mono fun τ => iSup_mono fun h => ?_) le_rfl
  exact iInf_le_of_le h.choose (iInf_le_of_le h.choose_spec tsub_le_self)

theorem charge_split (e : ℝ≥0) :
    continuation dep la c hk b n L N e + replayBudget dep la c hk b n e =
      charge dep la c hk b n L N e + ENNReal.ofReal (e * future dep la c hk b n) := by
  rw [budget_split,charge,add_assoc]

def remainder (e : ℝ≥0) :=
  components dep la c hk b L N false (Off) (charge dep la c hk b n L N e)

theorem remainder_bounds (e : ℝ≥0) :
    remainder dep la c hk b n L N e ∈ Set.Icc (residualBetween dep la c L N hk b)
      (residualBetween dep la c L N hk b + budget dep la c hk b n e) := by
  rw [residualBetween,← components_eq dep la c hk b L N false (Off) (fixed_offers dep la c hk b)
    (offers_after dep la c hk b)]
  exact parts_ineq (charge_bounds dep la c hk b n L N e) _ _ _ _

theorem between_le_higher (e : ℝ≥0) :
    let D := fun i => receiverDebit dep la c L N i (live dep la c hk)
    betweenLoss dep la c L N hk b ≤ remainder dep la c hk b n L N e + (D (b+1) - D b) :=
  (betweenLoss_le_receiver dep la c L N hk b).trans
    (add_le_add (remainder_bounds dep la c hk b n L N e).1 le_rfl)

private theorem replay_nonneg (p : U) : 0 ≤ (Y) p ((i₂) p) := by
  refine le_trans ?_ ((best_spec (G) ((Y) p)).2 0 (Nat.zero_le _))
  exact keep_nonneg dep la c hk b n p

end One

section Horizon
variable (n : ℕ)

/-- The price of the best choice, even in hindsight, consumes at
most a single miss budget times the total exposure. There is no
factor for the number of deadlines, speakers or handovers. -/
theorem budget_bounds (B : ℕ) (α : ℝ≥0) :
    let e := exposure dep kn B α
    (∑ b ∈ range B, budget dep la c hk b n e) ≤
      (∑ b ∈ range B, replayBudget dep la c hk b n e) ∧
    (∑ b ∈ range B, replayBudget dep la c hk b n e) ≤ ENNReal.ofReal ((α : ℝ) * (M)) := by
  intro e
  constructor
  · refine sum_le_sum fun j _ => ?_
    rw [budget_split]
    exact le_self_add
  let y := fun j p => signal dep la c hk j n p (hindsight dep la c hk j n p)
  have h := integrate_exposure dep la c hk B α (f := y)
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (fun j => replay_integrable dep la c hk j n)
    (fun j => replay_nonneg dep la c hk j n)
    (fun j p => (le_abs_self _).trans (signal_bound dep la c hk j n p _))
  exact h.1.ge.trans h.2

/-- In the same units the replay regret pays for both avoidable
error and future information. This is a coarse ceiling even when a
forecast would actively recommend a harmful increase. -/
theorem regret_budget (B : ℕ) (α : ℝ≥0) :
    let e := exposure dep kn B α
    (∑ b ∈ range B, ENNReal.ofReal (e * ((∫ p, estimation dep la c hk b n p ∂unifiedMeasure)
      + future dep la c hk b n))) ≤ ENNReal.ofReal ((α : ℝ) * (2*(M))) := by
  intro e
  let x := fun b p => signal dep la c hk b n p (predicted dep la c hk b p)
  let y := fun b p => signal dep la c hk b n p (hindsight dep la c hk b n p)
  have hi (b : ℕ) : Integrable (x b) unifiedMeasure := by
    have h := predicted_allowed dep la c hk b
    exact selected_integrable (G) (z := signal dep la c hk b n)
      (signal_integrable dep la c hk b n) (h.1.mono (world_le dep la c hk b) le_rfl) h.2
  have hj (b : ℕ) : Integrable (y b) unifiedMeasure := replay_integrable dep la c hk b n
  have h := integrate_exposure dep la c hk B α (f := fun b p => y b p - x b p)
    (mul_nonneg zero_le_two (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le))
    (fun j => (hj j).sub (hi j))
    (fun j p => sub_nonneg.mpr ((best_spec (G) (signal dep la c hk j n p)).2 _
      ((predicted_allowed dep la c hk j).2 p))) (by
      intro j p
      have lo := (abs_le.mp (signal_bound dep la c hk j n p (predicted dep la c hk j p))).1
      have hu := (abs_le.mp (signal_bound dep la c hk j n p (hindsight dep la c hk j n p))).2
      apply le_trans (sub_le_sub hu lo)
      split <;> ring_nf <;> exact le_rfl)
  refine le_trans (le_of_eq ?_) (h.1.ge.trans h.2)
  refine sum_congr rfl fun b _ => ?_
  rw [← (replay_split dep la c hk b n).2,integral_sub (hj b) (hi b)]
  rfl

def residual (L : ℝ≥0) (N : ℕ) (α : ℝ≥0) :=
  let B := handoversThrough (cfg) N
  initialLoss dep la c L N hk + ∑ b ∈ range B, (senderLoss dep la c L N hk b +
    remainder dep la c hk b n L N (exposure dep kn B α))

theorem residual_bounds (L : ℝ≥0) (N : ℕ) (α : ℝ≥0) :
    residual dep la c hk n L N α ∈ Set.Icc (residualDecisions dep la c L N hk)
      (residualDecisions dep la c L N hk + ENNReal.ofReal ((α : ℝ) * (M))) := by
  unfold residual residualDecisions
  dsimp only
  constructor
  · exact add_le_add le_rfl (sum_le_sum fun j _ =>
      add_le_add le_rfl (remainder_bounds dep la c hk j n L N _).1)
  have hs := budget_bounds dep la c hk n (handoversThrough (cfg) N) α
  refine le_trans ?_ (add_le_add le_rfl (hs.1.trans hs.2))
  rw [add_assoc,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (remainder_bounds dep la c hk j n L N _).2

/-- All five objectives against every admissible comparator. The
unrestricted action difference and paired continuation still occur
in the residual. This does not certify a small gap. -/
theorem excess_le_higher {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun N => residual dep la c hk n l N α) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  refine (excess_le_receiver_decisions dep la c hk hτ).trans ?_
  exact liminf_le_liminf (Eventually.of_forall fun l => add_le_add (limsup_le_limsup
    (Eventually.of_forall fun N => (residual_bounds dep la c hk n l N α).1)) le_rfl)

end Horizon

end Unisono.Solutions.Tight.Bellman.Timer.Deadlines
