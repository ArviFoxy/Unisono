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

private theorem measurable_winner {z : Ω → ℕ → ℝ} (hz : ∀ j, Measurable fun p => z p j) :
    Measurable fun p => z p (Higher.best g (z p)) := by
  have h : Measurable (Function.uncurry z) := measurable_from_prod_countable_left hz
  exact h.comp (measurable_id.prodMk (measurable_best g hz))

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

/-- Corrections are computed on the common menu before clipping. -/
theorem correction_mem (f z : ℕ → ℝ) {i : ℕ} (hi : i ≤ g) :
    let d := Higher.corrections g f z
    z i - f i ∈ Set.Icc (-d.2) d.1 := by
  let a := Higher.correction f z
  change a i ∈ Set.Icc (- -a (Higher.best g fun j => -a j)) (a (Higher.best g a))
  rw [neg_neg]
  exact ⟨neg_le_neg_iff.mp ((best_spec g (fun j => -a j)).2 i hi), (best_spec g a).2 i hi⟩

private theorem correction_range (f z : ℕ → ℝ) {m : ℝ}
    (h : ∀ i j, (z i - f i) - (z j - f j) ≤ m) :
    let d := Higher.corrections g f z
    d.1 + d.2 ≤ m := by
  let a := Higher.correction f z
  change a (Higher.best g a) + -a (Higher.best g fun j => -a j) ≤ m
  rw [← sub_eq_add_neg]
  exact h _ _

/-- An additive common error has no effect on the ranking. Clipping
the realized prices cannot enlarge the regret of a forecast winner. -/
theorem correction_bound (f z : ℕ → ℝ) (m : ℝ) {i : ℕ} (hi : i ≤ g) :
    let d := Higher.corrections g f z
    receiptSignal m (z i) - receiptSignal m (z (Higher.best g f)) ≤ d.1 + d.2 := by
  intro d
  have hw := best_spec g f
  have hlo := (correction_mem g f z hw.1).1
  have hup := (correction_mem g f z hi).2
  have hd : 0 ≤ d.1 + d.2 := by linarith only [hlo, (correction_mem g f z hw.1).2]
  have hz : z i ≤ z (Higher.best g f) + (d.1 + d.2) := by linarith only [hlo,hup,hw.2 i hi]
  change max (-m) (min m (z i)) - max (-m) (min m (z (Higher.best g f))) ≤ _
  rw [sub_le_iff_le_add', ← max_add_add_right, ← min_add_add_right]
  exact max_le_max (le_add_of_nonneg_right hd) (min_le_min (le_add_of_nonneg_right hd) hz)

/-- The best forecast and the largest upward correction suffice to
bound an omitted increase. The zero action has zero replay saving. -/
theorem opportunity_bound (f z : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m) (hz : z 0 = 0)
    {i : ℕ} (hi : i ≤ g) :
    receiptSignal m (z i) ≤ Higher.opportunity g m f z := by
  let u := f (Higher.best g f) + (Higher.corrections g f z).1
  have hu (j : ℕ) (hj : j ≤ g) : z j ≤ u := by
    exact (sub_le_iff_le_add'.mp (correction_mem g f z hj).2).trans
      (add_le_add ((best_spec g f).2 _ hj) le_rfl)
  change max (-m) (min m (z i)) ≤ min m u
  exact max_le ((neg_nonpos.mpr hm).trans
    (le_min hm (hz ▸ hu 0 (Nat.zero_le g)))) (min_le_min le_rfl (hu i hi))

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
    (Measurable fun w => (Higher.bill cfg p (old w) (lv w) (t w) (a w)).total) ∧
    (Measurable fun w => (Higher.bill cfg p (old w) (lv w) (t w) (a w)).unavailable) := by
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
  have h := measurable_mean (f := fun w r => a w r (timerBin p r (lv w))) hc
  exact ⟨((hi.add (hs.div_const _)).add (hd.div_const _)).add h,h⟩

end Observable

/-- All ineligible indices reproduce the issued action. Assign
them the same place as the issued action in the deadline order. -/
private def rank {R : ℕ} (p : DerivedParams ℝ) (lv : List (Fin R × ℝ)) (j : ℕ) :=
  if Higher.eligible p lv j then j else 0

private theorem bin_eq {R : ℕ} (p : DerivedParams ℝ) (hm : 0 < p.knobs.maxLat)
    (lv : List (Fin R × ℝ)) (r : Fin R) (j : ℕ) :
    timerBin p r (Higher.levels p lv j) =
      if (lv.find? fun x => decide (x.1 = r)).isSome then max (timerBin p r lv) (rank p lv j)
      else timerBin p r lv := by
  unfold Higher.levels rank
  by_cases he : Higher.eligible p lv j
  · rw [ite_eq_left he,ite_eq_left he]
    simp only [Higher.eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_finRange,true_implies,AlgScalar.lt] at he
    have h : timerBin p r lv ≤ j := by
      have h' := (gridBucket_le_iff hm he.1.2).mpr (he.2 r).le
      unfold timerBin gridFloorIdx
      rw [max_eq_right (le_max_left 1 p.knobs.latGrid)]
      dsimp only
      split
      · exact min_le_of_right_le h'
      exact (Nat.sub_le _ _).trans (min_le_of_right_le h')
    rw [max_eq_right h]
    unfold timerBin assocGet
    rw [List.find?_map]
    simp only [Function.comp_def]
    cases lv.find? (fun x => decide (x.1 = r)) with
    | none => rfl
    | some x => exact gridFloorIdx_gridPoint hm he.1.2
  rw [ite_eq_right he,ite_eq_right he,Nat.max_zero,ite_self]

private theorem bin_mono {R : ℕ} (p : DerivedParams ℝ) (hm : 0 < p.knobs.maxLat)
    (lv : List (Fin R × ℝ)) {i j : ℕ} (h : rank p lv i ≤ rank p lv j) (r : Fin R) :
    timerBin p r (Higher.levels p lv i) ≤ timerBin p r (Higher.levels p lv j) := by
  rw [bin_eq p hm,bin_eq p hm]
  split
  · exact max_le_max le_rfl h
  exact le_rfl

/-- A later deadline cannot increase the unavailable-block price.
Only rows used by the grid matter, including index zero. -/
private def PriceCurve (g : ℕ) (m : ℝ) (a : ℕ → ℝ) : Prop :=
  (∀ i ≤ g, a i ∈ Set.Icc 0 m) ∧ ∀ ⦃i j⦄, i ≤ j → j ≤ g → a j ≤ a i

private theorem mean_eq {R : ℕ} (hr : R ≠ 0) (x : Fin R → ℝ) :
    levelMean x = (∑ r, x r) / (R : ℝ) := by
  rw [levelMean,ite_eq_right hr,foldl_sum_finRange]
  rfl

private theorem mean_mono {R : ℕ} {x y : Fin R → ℝ} (h : ∀ r, x r ≤ y r) :
    levelMean x ≤ levelMean y := by
  by_cases hr : R = 0
  · simp only [levelMean, hr, ↓reduceIte, le_refl]
  rw [mean_eq hr,mean_eq hr]
  exact div_le_div_of_nonneg_right (sum_le_sum fun r _ => h r) (Nat.cast_nonneg _)

private theorem mean_mem {R : ℕ} {m : ℝ} (hm : 0 ≤ m) {x : Fin R → ℝ}
    (h : ∀ r, x r ∈ Set.Icc 0 m) : levelMean x ∈ Set.Icc 0 m := by
  by_cases hr : R = 0
  · simp only [levelMean,hr,↓reduceIte]
    exact ⟨le_rfl,hm⟩
  rw [mean_eq hr]
  refine ⟨div_nonneg (sum_nonneg fun r _ => (h r).1) (Nat.cast_nonneg _),
    (div_le_iff₀ (by positivity : 0 < (R : ℝ))).mpr ?_⟩
  calc
    _ ≤ ∑ _r : Fin R, m := sum_le_sum fun r _ => (h r).2
    _ = m * (R : ℝ) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

private theorem receipt_curve {g n : ℕ} {m : ℝ} {x : ℕ → ℝ} (hx : PriceCurve g m x)
    (a : ℕ → ℕ → Bool) (ha : ∀ ⦃i j⦄, i ≤ j → ∀ k, a j k → a i k) :
    PriceCurve g m (fun j => receiptScan (x j) (a j) n / ((max 1 n : ℕ) : ℝ)) := by
  have hn : 0 < ((max 1 n : ℕ) : ℝ) := by positivity
  have hc (i : ℕ) : 0 ≤ Gap.occurrences n (a i) := by
    exact sum_nonneg fun k _ => by split <;> norm_num
  constructor
  · intro i hi
    dsimp only
    rw [scan_eq,Gap.optimum]
    refine ⟨div_nonneg (mul_nonneg (hx.1 i hi).1 (hc i)) hn.le,(div_le_iff₀ hn).mpr ?_⟩
    refine mul_le_mul (hx.1 i hi).2 ?_ (hc i) ((hx.1 i hi).1.trans (hx.1 i hi).2)
    calc
      _ ≤ ∑ _k ∈ range n, (1 : ℝ) := sum_le_sum fun k _ => by split <;> norm_num
      _ = (n : ℝ) := by simp
      _ ≤ _ := Nat.cast_le.mpr (le_max_right ..)
  intro i j hij hj
  dsimp only
  rw [scan_eq,scan_eq]
  exact div_le_div_of_nonneg_right ((Gap.optimum_mono n (hx.1 j hj).1 (ha hij)).trans
    (mul_le_mul_of_nonneg_right (hx.2 hij hj) (hc i))) hn.le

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

def forecastCosts (w : U) (r : Fin R) (j : ℕ) : ℝ :=
  let u := (kept) w
  let row := speakerMissFactor (cfg) (tp) u.2.edges u.2.lastTarget r (decisionStats (tp) u.1 u.2 r)
  forecastMissPrice (cfg) (tp) * row.getD j s1

def replayCosts (w : U) (r : Fin R) (j : ℕ) : ℝ :=
  receiptScan (receiptPrice (cfg) (tp) ((kept) w).2.lastTarget j)
    (closed dep la c hk b w r j) n / ((max 1 n : ℕ) : ℝ)

local notation "fc" => forecastCosts dep la c hk b
local notation "rc" => replayCosts dep la c hk b n

def forecast (p : U) : ℕ → ℝ := saving dep la c hk b (fc) p
def replay (p : U) : ℕ → ℝ := saving dep la c hk b (rc) p

def unavailable (a : U → Fin R → ℕ → ℝ) (p : U) (j : ℕ) : ℝ :=
  let s := (kept) p
  (Higher.bill (cfg) (tp) s.1.levels (Higher.levels (tp) s.2.levels j) s.2.lastTarget (a p)).unavailable

local notation "bill" => unavailable dep la c hk b

/-- Compare the two mean charges on the issued schedule. The replay
part needs future requests and never enters the algorithm. -/
def issuedRisk (p : U) : ℝ := max ((bill) (fc) p 0) ((bill) (rc) p 0)

/-- The analysis clips one opportunity, never a playback cost.
The paired error retains any excess beyond this scale. -/
def signal (p : U) (j : ℕ) : ℝ :=
  if active dep la c hk b p then receiptSignal (M) (replay dep la c hk b n p j) else 0

local notation "Y" => signal dep la c hk b n
local notation "f" => forecast dep la c hk b

private theorem forecast_curve (p : U) (r : Fin R) : PriceCurve (G) (M) ((fc) p r) := by
  have hm := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  let s := (kept) p
  let st := decisionStats (tp) s.1 s.2 r
  constructor
  · intro k hk'
    have h := speakerMissFactor_bounds (cfg) (tp) s.2.edges s.2.lastTarget r st hk'
    exact ⟨mul_nonneg hm h.1,mul_le_of_le_one_right hm h.2⟩
  intro u v huv hv
  exact mul_le_mul_of_nonneg_left
    (speakerMissFactor_antitone (cfg) (tp) s.2.edges s.2.lastTarget r st hk.maxLat_pos huv hv) hm

private theorem replay_curve (p : U) (r : Fin R) : PriceCurve (G) (M) ((rc) p r) := by
  have hm := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  let t := ((kept) p).2.lastTarget
  unfold replayCosts
  apply receipt_curve (x := receiptPrice (cfg) (tp) t)
  · constructor
    · intro k _
      have h := missPriceShare_bounds (cfg) (tp) t (gridPoint (G) kn.maxLat k)
      exact ⟨mul_nonneg hm h.1,mul_le_of_le_one_right hm h.2⟩
    intro u v huv _
    exact mul_le_mul_of_nonneg_left (gridShare_antitone (cfg) (tp) t hk.maxLat_pos huv) hm
  intro u v huv k
  simp only [closed,ite_eq_right_iff,Bool.false_eq_true,imp_false]
  exact mt (available_mono dep la c hk b p r k huv)

private theorem unavailable_mem (p : U) {a : U → Fin R → ℕ → ℝ}
    (ha : ∀ r, PriceCurve (G) (M) (a p r)) (j : ℕ) :
    (bill) a p j ∈ Set.Icc 0 (M) :=
  mean_mem (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (fun r => (ha r).1 (timerBin (tp) r (Higher.levels (tp) ((kept) p).2.levels j))
      (gridFloorIdx_bound (tp) _))

private theorem unavailable_anti (p : U) {a : U → Fin R → ℕ → ℝ}
    (ha : ∀ r, PriceCurve (G) (M) (a p r)) :
    let order := rank (tp) ((kept) p).2.levels
    ∀ ⦃i j⦄, order i ≤ order j → (bill) a p j ≤ (bill) a p i := by
  intro order i j h
  exact mean_mono (fun r => (ha r).2
    (bin_mono (tp) hk.maxLat_pos _ h r) (gridFloorIdx_bound (tp) _))

private theorem first_rank (p : U) (j : ℕ) :
    let order := rank (tp) ((kept) p).2.levels
    order 0 ≤ order j := by
  intro order
  have h : order 0 = 0 := by unfold order rank; exact ite_self _
  rw [h]
  exact Nat.zero_le _

/-- Extra timing and motion cost relative to the issued schedule.
Both the sender and the replay use the same premium. -/
def premium (p : U) (k : ℕ) : ℝ :=
  let s := (kept) p
  let q j := Higher.bill (cfg) (tp) s.1.levels (Higher.levels (tp) s.2.levels j)
    s.2.lastTarget ((fc) p)
  ((q k).timing + (q k).motion) - ((q 0).timing + (q 0).motion)

private theorem saving_eq (p : U) (a : U → Fin R → ℕ → ℝ) (k : ℕ) :
    saving dep la c hk b a p k = (bill) a p 0 - (bill) a p k - premium dep la c hk b p k := by
  let s := (kept) p
  let q j := Higher.bill (cfg) (tp) s.1.levels (Higher.levels (tp) s.2.levels j)
    s.2.lastTarget ((fc) p)
  let fee j := (q j).timing + (q j).motion
  change (fee 0 + (bill) a p 0) - (fee k + (bill) a p k) =
    (bill) a p 0 - (bill) a p k - (fee k - fee 0)
  ring

/-- Even perfect service at a longer deadline can refund at most
the entire unavailable-block charge on the issued schedule. -/
theorem service_credit (p : U) (j : ℕ) :
    let d := premium dep la c hk b p j
    (f) p j + d ∈ Set.Icc 0 ((bill) (fc) p 0) ∧
    replay dep la c hk b n p j + d ∈ Set.Icc 0 ((bill) (rc) p 0) := by
  have h {a : U → Fin R → ℕ → ℝ} (ha : ∀ r, PriceCurve (G) (M) (a p r)) :
      saving dep la c hk b a p j + premium dep la c hk b p j ∈ Set.Icc 0 ((bill) a p 0) := by
    rw [saving_eq,sub_add_cancel]
    exact ⟨sub_nonneg.mpr (unavailable_anti dep la c hk b p ha (first_rank dep la c hk b p j)),
      sub_le_self _ (unavailable_mem dep la c hk b p ha j).1⟩
  exact ⟨h (forecast_curve dep la c hk b p),h (replay_curve dep la c hk b n p)⟩

theorem correction_sides (p : U) :
    let d := Higher.corrections (G) ((f) p) (replay dep la c hk b n p)
    d.1 ≤ (bill) (rc) p 0 ∧ d.2 ≤ (bill) (fc) p 0 := by
  let z := replay dep la c hk b n p
  let a := Higher.correction ((f) p) z
  let i := Higher.best (G) a
  let j := Higher.best (G) fun k => -a k
  change z i - (f) p i ≤ _ ∧ -(z j - (f) p j) ≤ _
  have h := service_credit dep la c hk b n p i
  have h' := service_credit dep la c hk b n p j
  exact ⟨by linarith only [h.1.1,h.2.2],by linarith only [h'.1.2,h'.2.1]⟩

theorem issuedRisk_le (p : U) : issuedRisk dep la c hk b n p ≤ (M) :=
  max_le (unavailable_mem dep la c hk b p (forecast_curve dep la c hk b p) 0).2
    (unavailable_mem dep la c hk b p (replay_curve dep la c hk b n p) 0).2

/-- The two curves decrease in the same order. The difference of their
increments costs at most the larger issued charge, even for a fractional,
nonuniform schedule. Timing, motion and the common reference bill cancel. -/
theorem price_span (p : U) (i j : ℕ) :
    let z := replay dep la c hk b n p
    let a := (f) p
    (z i - a i) - (z j - a j) ≤ issuedRisk dep la c hk b n p := by
  let order := rank (tp) ((kept) p).2.levels
  have hzero := first_rank dep la c hk b p
  have ha := forecast_curve dep la c hk b p
  have hz := replay_curve dep la c hk b n p
  have hA := unavailable_anti dep la c hk b p ha
  have hZ := unavailable_anti dep la c hk b p hz
  dsimp only [forecast,replay]
  simp only [saving_eq]
  rcases le_total (order i) (order j) with h | h
  · refine le_trans ?_ (le_max_left ..)
    linarith only [hZ h,hA (hzero i),(unavailable_mem dep la c hk b p ha j).1]
  refine le_trans ?_ (le_max_right ..)
  linarith only [hA h,hZ (hzero j),(unavailable_mem dep la c hk b p hz i).1]

theorem world_le : (F) ≤ inferInstanceAs (MeasurableSpace (U)) :=
  (memory_le dep la c hk b).trans (history_le dep la c hk b)

private theorem measurable_saving {u : MeasurableSpace (U)} (hu : (F) ≤ u)
    {a : U → Fin R → ℕ → ℝ} (ha : ∀ r j, Measurable[u] fun w => a w r j) (j : ℕ) :
    (Measurable[u] fun w => saving dep la c hk b a w j) ∧
    (Measurable[u] fun w => (bill) a w j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have ho := (show Measurable[(F)] (kept) from comap_measurable _).mono hu le_rfl
  have hl := measurable_algState_g5.snd.snd.fst.comp ho.snd
  have hm (k : ℕ) := @measurable_bill (U) H u R pop (cfg) (tp) _ _ _
    a (measurable_algState_g5.snd.snd.fst.comp ho.fst)
    (@measurable_levels (U) u R (tp) _ hl k)
    (measurable_algState_g2.snd.snd.snd.snd.comp ho.snd) ha
  exact ⟨(hm 0).1.sub (hm j).1,(hm j).2⟩

private theorem forecast_table (j : ℕ) :
    (Measurable[(F)] fun p => (f) p j) ∧ (Measurable[(F)] fun p => (bill) (fc) p j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hs : Measurable[(F)] (kept) := comap_measurable _
  unfold forecast
  exact measurable_saving dep la c hk b le_rfl (fun r k =>
    measurable_const.mul ((measurable_timerEntry (cfg) (tp) r k).1.comp hs)) j

private theorem replay_table (j : ℕ) :
    (Measurable fun p => replay dep la c hk b n p j) ∧
    (Measurable fun p => (bill) (rc) p j) := by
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

theorem forecast_observable (j : ℕ) : Measurable[(F)] fun p => (f) p j :=
  (forecast_table dep la c hk b j).1

theorem replay_measurable (j : ℕ) : Measurable fun p => replay dep la c hk b n p j :=
  (replay_table dep la c hk b n j).1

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

/-- The two sides of the replay correction use the same issued bill.
A constant error on every schedule costs zero. -/
def correctionSpan (p : U) : ℝ :=
  if active dep la c hk b p then
    let d := Higher.corrections (G) ((f) p) (replay dep la c hk b n p)
    d.1 + d.2
  else 0

/-- The forecast winner's saving plus at most the largest upward
correction, capped at one second of entirely missed output. -/
def riseCeiling (p : U) : ℝ :=
  if active dep la c hk b p then
    Higher.opportunity (G) (M) ((f) p) (replay dep la c hk b n p)
  else 0

private theorem forecast_measurable (j : ℕ) : Measurable fun p => (f) p j :=
  (forecast_observable dep la c hk b j).mono (world_le dep la c hk b) le_rfl

private theorem correction_measurable (j : ℕ) :
    Measurable fun p => Higher.correction ((f) p) (replay dep la c hk b n p) j :=
  (replay_measurable dep la c hk b n j).sub (forecast_measurable dep la c hk b j)

def activeRisk (p : U) : ℝ :=
  if active dep la c hk b p then issuedRisk dep la c hk b n p else 0

private theorem activeRisk_le (p : U) :
    activeRisk dep la c hk b n p ≤ if active dep la c hk b p then (M) else 0 := by
  unfold activeRisk
  split
  · exact issuedRisk_le dep la c hk b n p
  exact le_rfl

theorem span_bounds (p : U) :
    correctionSpan dep la c hk b n p ∈ Set.Icc ((Y) p ((i₂) p) - (Y) p ((i₀) p))
      (activeRisk dep la c hk b n p) := by
  unfold correctionSpan signal activeRisk
  split
  · exact ⟨correction_bound (G) ((f) p) (replay dep la c hk b n p) (M)
      (best_spec (G) ((Y) p)).1,correction_range (G) _ _ (price_span dep la c hk b n p)⟩
  exact ⟨(sub_self _).le,le_rfl⟩

theorem ceiling_bounds (p : U) :
    riseCeiling dep la c hk b n p ∈ Set.Icc ((Y) p ((i₂) p))
      (if active dep la c hk b p then (M) else 0) := by
  unfold riseCeiling signal
  split
  · have hz : replay dep la c hk b n p 0 = 0 := sub_self _
    exact ⟨opportunity_bound (G) ((f) p) _ (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      hz (best_spec (G) ((Y) p)).1,min_le_left ..⟩
  exact ⟨le_rfl,le_rfl⟩

private theorem span_nonneg (p : U) : 0 ≤ correctionSpan dep la c hk b n p :=
  (sub_nonneg.mpr ((best_spec (G) ((Y) p)).2 _ (best_spec (G) ((f) p)).1)).trans
    (span_bounds dep la c hk b n p).1

private theorem replay_nonneg (p : U) : 0 ≤ (Y) p ((i₂) p) := by
  refine le_trans ?_ ((best_spec (G) ((Y) p)).2 0 (Nat.zero_le _))
  exact keep_nonneg dep la c hk b n p

private theorem ceiling_nonneg (p : U) : 0 ≤ riseCeiling dep la c hk b n p :=
  (replay_nonneg dep la c hk b n p).trans (ceiling_bounds dep la c hk b n p).1

private theorem cap_integrable {q : U → ℝ} (hq : Measurable q) (hp : ∀ p, 0 ≤ q p)
    (hu : ∀ p, q p ≤ if active dep la c hk b p then (M) else 0) :
    Integrable q unifiedMeasure := by
  refine (integrable_const (M)).mono' hq.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hp p)]
  refine (hu p).trans ?_
  split
  · exact le_rfl
  exact mul_nonneg c.missed.coe_nonneg dep.rate_pos.le

private theorem risk_integrable : Integrable (activeRisk dep la c hk b n) unifiedMeasure := by
  have hf := (forecast_table dep la c hk b 0).2.mono (world_le dep la c hk b) le_rfl
  have hz := (replay_table dep la c hk b n 0).2
  exact cap_integrable dep la c hk b
    (Measurable.ite (measurable_active dep la c hk b) (hf.max hz) measurable_const)
    (fun p => (span_nonneg dep la c hk b n p).trans (span_bounds dep la c hk b n p).2)
    (activeRisk_le dep la c hk b n)

private theorem span_integrable : Integrable (correctionSpan dep la c hk b n) unifiedMeasure := by
  have hd := correction_measurable dep la c hk b n
  exact cap_integrable dep la c hk b
    (Measurable.ite (measurable_active dep la c hk b) ((measurable_winner (G) hd).add
      (measurable_winner (G) (fun j => (hd j).neg))) measurable_const)
    (span_nonneg dep la c hk b n) (fun p => (span_bounds dep la c hk b n p).2.trans
      (activeRisk_le dep la c hk b n p))

private theorem ceiling_integrable : Integrable (riseCeiling dep la c hk b n) unifiedMeasure := by
  have h := (measurable_winner (G) (forecast_measurable dep la c hk b)).add
    (measurable_winner (G) (correction_measurable dep la c hk b n))
  exact cap_integrable dep la c hk b
    (Measurable.ite (measurable_active dep la c hk b) (measurable_const.min h) measurable_const)
    (ceiling_nonneg dep la c hk b n) (fun p => (ceiling_bounds dep la c hk b n p).2)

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

/-- Both the price of using the forecast and the value of future
information are paid from a single span on the original trajectory. -/
theorem regret_le_span :
    (∫ p, estimation dep la c hk b n p ∂unifiedMeasure) + future dep la c hk b n ≤
      ∫ p, correctionSpan dep la c hk b n p ∂unifiedMeasure := by
  have h := predicted_allowed dep la c hk b
  have hi := selected_integrable (G) (z := (Y)) (signal_integrable dep la c hk b n)
    (h.1.mono (world_le dep la c hk b) le_rfl) h.2
  have hj := replay_integrable dep la c hk b n
  rw [← (replay_split dep la c hk b n).2,valueAt,valueAt,← integral_sub hj hi]
  exact integral_mono (hj.sub hi) (span_integrable dep la c hk b n)
    (fun p => (span_bounds dep la c hk b n p).1)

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

def ceilingBudget (e : ℝ≥0) :=
  ENNReal.ofReal (e * ∫ p, riseCeiling dep la c hk b n p ∂unifiedMeasure)

theorem replay_le_ceiling (e : ℝ≥0) :
    replayBudget dep la c hk b n e ≤ ceilingBudget dep la c hk b n e :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (integral_mono (replay_integrable dep la c hk b n) (ceiling_integrable dep la c hk b n)
      (fun p => (ceiling_bounds dep la c hk b n p).1)) e.coe_nonneg)

theorem budget_le_ceiling (e : ℝ≥0) :
    budget dep la c hk b n e ≤ ceilingBudget dep la c hk b n e := by
  refine le_trans ?_ (replay_le_ceiling dep la c hk b n e)
  rw [budget_split]
  exact le_self_add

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

/-- Retain all effects on the later path and all actions outside the
menu. Only the causal credit for the higher deadlines is removed. -/
def outsideCredit (e : ℝ≥0) :=
  components dep la c hk b L N false (Off) (continuation dep la c hk b n L N e)

private theorem remainder_le_ceiling (e : ℝ≥0) :
    remainder dep la c hk b n L N e ≤
      outsideCredit dep la c hk b n L N e + ceilingBudget dep la c hk b n e := by
  have h : charge dep la c hk b n L N e ∈ Set.Icc (continuation dep la c hk b n L N e)
      (continuation dep la c hk b n L N e + ceilingBudget dep la c hk b n e) :=
    ⟨le_self_add,add_le_add le_rfl (budget_le_ceiling dep la c hk b n e)⟩
  exact (parts_ineq h _ _ _ _).2

theorem between_le_ceiling (e : ℝ≥0) :
    let D := fun i => receiverDebit dep la c L N i (live dep la c hk)
    betweenLoss dep la c L N hk b ≤ outsideCredit dep la c hk b n L N e +
      ceilingBudget dep la c hk b n e + (D (b+1) - D b) :=
  (between_le_higher dep la c hk b n L N e).trans
    (add_le_add (remainder_le_ceiling dep la c hk b n L N e) le_rfl)

end One

section Horizon
variable (n : ℕ)

/-- The ceiling charged in the actual Bellman comparison uses at most
one miss budget times the total exposure. -/
theorem ceiling_budget (B : ℕ) (α : ℝ≥0) :
    let e := exposure dep kn B α
    (∑ b ∈ range B, replayBudget dep la c hk b n e) ≤
      (∑ b ∈ range B, ceilingBudget dep la c hk b n e) ∧
    (∑ b ∈ range B, ceilingBudget dep la c hk b n e) ≤ ENNReal.ofReal ((α : ℝ) * (M)) := by
  intro e
  refine ⟨sum_le_sum fun j _ => replay_le_ceiling dep la c hk j n e,?_⟩
  have h := integrate_exposure dep la c hk B α (f := fun b => riseCeiling dep la c hk b n)
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (fun j => ceiling_integrable dep la c hk j n)
    (fun j => ceiling_nonneg dep la c hk j n) (fun j p => (ceiling_bounds dep la c hk j n p).2)
  exact h.1.ge.trans h.2

/-- The same bound holds for the causal and hindsight decisions. -/
theorem budget_bounds (B : ℕ) (α : ℝ≥0) :
    let e := exposure dep kn B α
    (∑ b ∈ range B, budget dep la c hk b n e) ≤
      (∑ b ∈ range B, replayBudget dep la c hk b n e) ∧
    (∑ b ∈ range B, replayBudget dep la c hk b n e) ≤ ENNReal.ofReal ((α : ℝ) * (M)) := by
  have h := ceiling_budget dep la c hk n B α
  refine ⟨sum_le_sum fun j _ => ?_,h.1.trans h.2⟩
  rw [budget_split]
  exact le_self_add

/-- Relative service prices bound the joint estimation and hindsight
debit even when a forecast would recommend a harmful increase. -/
theorem regret_budget (B : ℕ) (α : ℝ≥0) :
    let e := exposure dep kn B α
    let cost := ∑ b ∈ range B, ENNReal.ofReal
      (e * ∫ p, correctionSpan dep la c hk b n p ∂unifiedMeasure)
    let risk := ∑ b ∈ range B, ENNReal.ofReal
      (e * ∫ p, activeRisk dep la c hk b n p ∂unifiedMeasure)
    (∑ b ∈ range B, ENNReal.ofReal (e * ((∫ p, estimation dep la c hk b n p ∂unifiedMeasure)
      + future dep la c hk b n))) ≤ cost ∧ cost ≤ risk ∧ risk ≤ ENNReal.ofReal ((α : ℝ) * (M)) := by
  intro e cost risk
  refine ⟨sum_le_sum fun b _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (regret_le_span dep la c hk b n) e.coe_nonneg),?_⟩
  refine ⟨sum_le_sum fun b _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (integral_mono (span_integrable dep la c hk b n) (risk_integrable dep la c hk b n)
      (fun p => (span_bounds dep la c hk b n p).2)) e.coe_nonneg),?_⟩
  have h := integrate_exposure dep la c hk B α (f := fun b => activeRisk dep la c hk b n)
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (fun j => risk_integrable dep la c hk j n)
    (fun j p => (span_nonneg dep la c hk j n p).trans (span_bounds dep la c hk j n p).2)
    (fun j => activeRisk_le dep la c hk j n)
  exact h.1.ge.trans h.2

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

/-- The original continuation accounts for changes to the entire
closed loop after a deadline choice. Keep it in the residual. -/
def afterCredit (L : ℝ≥0) (N : ℕ) (α : ℝ≥0) :=
  let B := handoversThrough (cfg) N
  initialLoss dep la c L N hk + ∑ b ∈ range B, (senderLoss dep la c L N hk b +
    outsideCredit dep la c hk b n L N (exposure dep kn B α))

def riseDebit (B : ℕ) (α : ℝ≥0) :=
  ∑ b ∈ range B, ceilingBudget dep la c hk b n (exposure dep kn B α)

theorem residual_le_ceiling (L : ℝ≥0) (N : ℕ) (α : ℝ≥0) :
    residual dep la c hk n L N α ≤ afterCredit dep la c hk n L N α +
      riseDebit dep la c hk n (handoversThrough (cfg) N) α := by
  unfold residual afterCredit riseDebit
  dsimp only
  rw [add_assoc,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (remainder_le_ceiling dep la c hk b n L N _)

/-- Expose the forecast and the upward service correction in the
infinite-horizon comparison. This debit is at most αM even for
dependent speakers and history-dependent commitment times. -/
theorem excess_le_ceiling {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    let d := limsup (fun N : ℕ => riseDebit dep la c hk n (handoversThrough (cfg) N) α) atTop
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      liminf (fun l => limsup (fun N => afterCredit dep la c hk n l N α) atTop + d +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          Decision.rate dep la c hk)) atTop ∧ d ≤ ENNReal.ofReal ((α : ℝ) * (M)) := by
  intro d
  constructor
  · refine (excess_le_higher dep la c hk n hτ α).trans ?_
    refine liminf_le_liminf (Eventually.of_forall fun l => add_le_add ?_ le_rfl)
    exact (limsup_le_limsup (Eventually.of_forall fun N =>
      residual_le_ceiling dep la c hk n l N α)).trans (limsup_add_le_of_nat _ _)
  exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun N : ℕ =>
    (ceiling_budget dep la c hk n (handoversThrough (cfg) N) α).2)

end Horizon

end Unisono.Solutions.Tight.Bellman.Timer.Deadlines
