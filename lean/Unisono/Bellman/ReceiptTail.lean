-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Higher
public import Unisono.Bellman.Transit
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable

/-!
# Late receipts in the sender's deadline decision

Remove credit for blocks whose first receipt, including repair, is later
than a symbolic cutoff. Compare any two choices on the same path. Their
common reference bill cancels up to a single range after clipping. Count
each original at most once across the actual, history-dependent reviews.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Timer.Deadlines.Tail

open MeasureTheory Filter Finset Receipts
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld
  measurable_codedStates_of_world measurable_codedEventTime_of_world)
open Supply Supply.Deadline CleanWindows

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (τs : Fin R → ℝ)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "W" => unifiedWorld dep
local notation "M" => (c.missed : ℝ) * dep.rate
local notation "U" => UnifiedSpace H R
local notation "G" => max 1 kn.latGrid
local notation "K" => dep.devBlockSize none
local notation "fast" => Real.exp maxClockLogRate

section One
variable (b n : ℕ)
local notation "kept" => retained dep la c (kn := kn) ∘ view dep la c hk b

/-- A block already unusable at this deadline has no further credit to remove. -/
def withdrawn (p : U) (r : Fin R) (j k : ℕ) : ℝ :=
  if available dep la c hk b p r j k ∧ ¬ timely dep la c r (τs r) kn p (b+1+k)
  then receiptPrice (cfg) (tp) ((kept) p).2.lastTarget j else 0

def extra (p : U) (j : ℕ) : ℝ :=
  (∑ r : Fin R, ∑ k ∈ range n,
    withdrawn dep la c hk τs b p r
      (timerBin (tp) r (Higher.levels (tp) ((kept) p).2.levels j)) k) / R / n

def short (p : U) (j : ℕ) : ℝ :=
  if active dep la c hk b p then
    Higher.shortSignal (M) (replay dep la c hk b n p j)
      (extra dep la c hk τs b n p 0) (extra dep la c hk τs b n p j)
  else 0

local notation "Y" => signal dep la c hk b n
local notation "Z" => short dep la c hk τs b n

def failed (p : U) (r : Fin R) (i : ℕ) : ℝ :=
  if originalBy dep la c hk r (τs r) p i then 0 else 1

def allowance (p : U) : ℝ :=
  if active dep la c hk b p then
    (M) * (∑ r : Fin R, ∑ k ∈ range n, failed dep la c hk τs p r (b+1+k)) / R / n
  else 0

/-- The top bin contains every usable block from a smaller deadline.
A timely repair removes the charge even when the original failed. -/
def lateEligible (p : U) (r : Fin R) (k : ℕ) : ℝ :=
  if available dep la c hk b p r (G) k ∧ ¬ timely dep la c r (τs r) kn p (b+1+k)
  then 1 else 0

def tailCap (p : U) : ℝ :=
  if active dep la c hk b p then
    (M) * (∑ r : Fin R, ∑ k ∈ range n, lateEligible dep la c hk τs b p r k) / R / n
  else 0

theorem tailCap_le (p : U) :
    tailCap dep la c hk τs b n p ≤ allowance dep la c hk τs b n p := by
  unfold tailCap allowance
  split
  · refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => sum_le_sum fun k _ => ?_)
        (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    unfold lateEligible
    split
    next h =>
      rw [failed,ite_eq_right (mt (timely_of_originalBy dep la c hk r (τs r) p (b+1+k)) h.2)]
    unfold failed
    split <;> norm_num
  exact le_rfl

private theorem withdrawn_bounds (p : U) (r : Fin R) (k : ℕ) {j : ℕ} (hj : j ≤ (G)) :
    withdrawn dep la c hk τs b p r j k ∈
      Set.Icc 0 ((M) * lateEligible dep la c hk τs b p r k) := by
  have hm := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  unfold withdrawn
  split
  next h =>
    have ht := available_mono dep la c hk b p r k hj h.1
    rw [lateEligible,ite_eq_left (And.intro ht h.2),mul_one]
    have hs := missPriceShare_bounds (cfg) (tp) ((kept) p).2.lastTarget
      (gridPoint (max 1 kn.latGrid) kn.maxLat j)
    exact ⟨mul_nonneg hm hs.1, mul_le_of_le_one_right hm hs.2⟩
  refine ⟨le_rfl,mul_nonneg hm ?_⟩
  unfold lateEligible
  split <;> norm_num

private theorem extra_bounds (p : U) (ha : active dep la c hk b p) (j : ℕ) :
    extra dep la c hk τs b n p j ∈ Set.Icc 0 (tailCap dep la c hk τs b n p) := by
  have hj (r : Fin R) :
      timerBin (tp) r (Higher.levels (tp) ((kept) p).2.levels j) ≤ (G) :=
    gridFloorIdx_bound (tp) _
  have h (r : Fin R) (k : ℕ) := withdrawn_bounds dep la c hk τs b p r k (hj r)
  unfold extra tailCap
  rw [ite_eq_left ha]
  constructor
  · exact div_nonneg (div_nonneg (sum_nonneg fun r _ => sum_nonneg fun k _ =>
      (h r k).1) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  simp only [mul_sum]
  exact sum_le_sum fun r _ => sum_le_sum fun k _ => (h r k).2

omit pop in
private theorem clip_shift (m z d : ℝ) {a t : ℝ} (ha : a ≤ 0) (ht : 0 ≤ t)
    (h : a ≤ d) (h' : d ≤ t) :
    receiptSignal m z - receiptSignal m (z - d) ∈ Set.Icc a t := by
  change max (-m) (min m z) - max (-m) (min m (z-d)) ∈ Set.Icc a t
  constructor
  · rw [le_sub_iff_add_le, add_comm, ← max_add_add_right, ← min_add_add_right]
    exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))
  · rw [sub_le_iff_le_add', ← max_add_add_right, ← min_add_add_right]
    exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))

/-- All choices share the same removed credit on the issued schedule.
Consequently changing the best index costs at most one allowance. -/
theorem comparison (p : U) (i j : ℕ) :
    (Y) p i - (Y) p j ≤ (Z) p i - (Z) p j + tailCap dep la c hk τs b n p := by
  by_cases ha : active dep la c hk b p
  · let a := extra dep la c hk τs b n p
    let D := tailCap dep la c hk τs b n p
    have h₀ : a 0 ∈ Set.Icc 0 D := extra_bounds dep la c hk τs b n p ha 0
    have h (k : ℕ) : (Y) p k - (Z) p k ∈ Set.Icc (-(a 0)) (D - a 0) := by
      have hx : a k ∈ Set.Icc 0 D := extra_bounds dep la c hk τs b n p ha k
      rw [signal,short,ite_eq_left ha,ite_eq_left ha]
      let z := replay dep la c hk b n p k
      change receiptSignal (M) z - receiptSignal (M) (z + (a 0 - a k)) ∈ _
      rw [show z + (a 0 - a k) = z - (a k - a 0) by ring]
      exact clip_shift (M) z (a k - a 0) (neg_nonpos.mpr h₀.1) (sub_nonneg.mpr h₀.2)
        (by linarith only [hx.1])
        (sub_le_sub hx.2 le_rfl)
    change _ ≤ _ + D
    linarith only [(h i).2, (h j).1]
  simp only [signal,short,tailCap,ite_eq_right ha,sub_zero,add_zero,le_refl]

/-- What the trace checks with full future information. Repricing
every deadline costs at most the top bin's late credit once. -/
theorem replay_regret (p : U) :
    let i := Higher.best (G) ((Y) p)
    let j := Higher.best (G) ((Z) p)
    (Y) p i - (Y) p j ∈ Set.Icc 0 (tailCap dep la c hk τs b n p) := by
  intro i j
  have hi := best_spec (G) ((Y) p)
  have hj := best_spec (G) ((Z) p)
  exact ⟨sub_nonneg.mpr (hi.2 j hj.1), (comparison dep la c hk τs b n p i j).trans
    (add_le_of_nonpos_left (sub_nonpos.mpr (hj.2 i hi.1)))⟩

omit [Fintype H] in
private theorem timely_iff (r : Fin R) (i : ℕ) (p : U) :
    timely dep la c r (τs r) kn p i ↔
      ∃ m, i * (cfg).capBlock ∈ ((S).states ((W) p) la (m+1)).held (dep.host r) ∧
        (S).eventTime ((W) p) la m ≤ cutoff dep (τs r) p i := by
  unfold timely blockReceipt
  dsimp only
  split
  next ex =>
    simp only [Option.some.injEq,exists_eq_left']
    exact ⟨fun h => ⟨_,Nat.find_spec ex,h⟩, fun ⟨m,hm,ht⟩ =>
      ((S).eventTime_mono ((W) p) la (Nat.find_min' ex hm)).trans ht⟩
  next hx =>
    exact ⟨fun ⟨_,h,_⟩ => (by cases h), fun ⟨i,h,_⟩ => (hx ⟨i,h⟩).elim⟩

private theorem timely_measurable (r : Fin R) (i : ℕ) :
    MeasurableSet {p | timely dep la c r (τs r) kn p i} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  simp_rw [timely_iff]
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun m => ?_
  have hw := unifiedWorld_measurableWorld dep
  have hσ := unifiedTightSolution_codedMeasurable dep la c kn
  have hs := measurable_codedStates_of_world hw hσ la (m+1)
  have hh : Measurable fun p => ((S).states ((W) p) la (m+1)).held (dep.host r) :=
    (measurable_pi_apply _).comp (((comap_measurable _).snd.snd.snd.snd.snd.snd.fst).comp
      (measurable_codedState_toState.comp hs))
  rw [Set.ofPred_and]
  exact (hh (show MeasurableSet {s : Finset ℕ | i * (cfg).capBlock ∈ s} from trivial)).inter
    (measurableSet_le (measurable_codedEventTime_of_world hw hσ la m)
      (measurable_cutoff dep (τs r) i))

private theorem withdrawn_measurable (r : Fin R) (k l : ℕ) :
    Measurable fun p => withdrawn dep la c hk τs b p r l k := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hs := (show Measurable[memory dep la c hk b] (kept) from comap_measurable _).mono
    (world_le dep la c hk b) le_rfl
  have hp : Measurable fun p => receiptPrice (cfg) (tp) ((kept) p).2.lastTarget l :=
    measurable_const.mul ((measurable_timerEntry (cfg) (tp) r l).2.comp hs)
  have he : MeasurableSet {p | available dep la c hk b p r l k ∧
      ¬timely dep la c r (τs r) kn p (b+1+k)} :=
    (available_measurable dep la c hk b r l k).inter
      (timely_measurable dep la c (kn := kn) τs r (b+1+k)).compl
  exact Measurable.ite he hp measurable_const

private theorem bin_measurable (r : Fin R) (j : ℕ) :
    Measurable fun p => timerBin (tp) r (Higher.levels (tp) ((kept) p).2.levels j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hs := (show Measurable[memory dep la c hk b] (kept) from comap_measurable _).mono
    (world_le dep la c hk b) le_rfl
  have hl := measurable_levels (tp) (measurable_algState_g5.snd.snd.fst.comp hs.snd) j
  exact measurable_gridFloorIdx _ _ (measurable_assocGet hl measurable_const measurable_const)

omit pop in
private theorem sum_measurable {Ω : Type} [MeasurableSpace Ω]
    (a : Ω → Fin R → ℕ → ℕ → ℝ) (f : Ω → Fin R → ℕ)
    (ha : ∀ r k l, Measurable fun p => a p r l k) (hf : ∀ r, Measurable fun p => f p r) :
    Measurable fun p => (∑ r : Fin R, ∑ k ∈ range n, a p r (f p r) k) / R / n := by
  have h (r : Fin R) (k : ℕ) : Measurable fun p => a p r (f p r) k :=
    (measurable_from_prod_countable_left
      (f := fun z : Ω × ℕ => a z.1 r z.2 k) (ha r k)).comp (measurable_id.prodMk (hf r))
  exact ((Finset.measurable_sum univ fun r _ => Finset.measurable_sum (range n) fun k _ =>
    h r k).div_const (R : ℝ)).div_const (n : ℝ)

private theorem extra_measurable (j : ℕ) :
    Measurable fun p => extra dep la c hk τs b n p j :=
  sum_measurable n (withdrawn dep la c hk τs b)
    (fun p r => timerBin (tp) r (Higher.levels (tp) ((kept) p).2.levels j))
    (withdrawn_measurable dep la c hk τs b) (fun r => bin_measurable dep la c hk b r j)

theorem short_integrable (j : ℕ) : Integrable (fun p => (Z) p j) unifiedMeasure := by
  have he := extra_measurable dep la c hk τs b n
  have hm : Measurable fun p => (Z) p j :=
    Measurable.ite (measurable_active dep la c hk b) (measurable_const.max
      (measurable_const.min ((replay_measurable dep la c hk b n j).add
        ((he 0).sub (he j))))) measurable_const
  refine (integrable_const (M)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have hp := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  rw [Real.norm_eq_abs,short]
  split
  · exact abs_le.mpr ⟨le_max_left ..,max_le ((neg_nonpos.mpr hp).trans hp) (min_le_left ..)⟩
  exact (abs_zero).le.trans hp

/-- The same retained memory and grid as the full causal benchmark. -/
def shortValue (x : U → ℕ) : ℝ := ∫ p, (Z) p (x p) ∂unifiedMeasure

/-- The Bayes decision for the restricted receipt score uses only
the sender's retained memory. This is a benchmark for estimation. -/
def shortChoice := fromSignal dep la c hk b (Z)

local notation "choice" => shortChoice dep la c hk τs b n

theorem short_allowed : allowed dep la c hk b (choice) :=
  fromSignal_allowed dep la c hk b (Z)

theorem short_best {x : U → ℕ} (hx : allowed dep la c hk b x) :
    shortValue dep la c hk τs b n x ≤ shortValue dep la c hk τs b n (choice) :=
  fromSignal_best dep la c hk b (z := (Z)) (short_integrable dep la c hk τs b n) hx

def shortBudget (e : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (e * shortValue dep la c hk τs b n (choice))

private theorem allowance_nonneg (p : U) : 0 ≤ allowance dep la c hk τs b n p := by
  rw [allowance]
  split
  · exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold failed; split <;> norm_num))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact le_rfl

variable (hb : tightFreshAudioBudgetOk dep la c kn)
include hb

private theorem allowance_integrable :
    Integrable (allowance dep la c hk τs b n) unifiedMeasure := by
  have h (r : Fin R) (k : ℕ) : Integrable (fun p => failed dep la c hk τs p r k) unifiedMeasure :=
    by
      have hh := (integrable_const (μ := unifiedMeasure (H := H) (R := R)) (1 : ℝ)).indicator
        (Direct.originalBy_measurable dep la c hk r (τs r) k hb).compl
      refine hh.congr (Eventually.of_forall fun p => ?_)
      simp only [failed,Set.indicator,Set.mem_compl_iff,Set.mem_ofPred_eq,ite_not]
  have ha := ((((integrable_finsetSum univ fun r _ => integrable_finsetSum (range n) fun k _ =>
    h r (b+1+k)).const_mul (M)).div_const (R : ℝ)).div_const (n : ℝ)).indicator
    (measurable_active dep la c hk b)
  exact ha

def cost := ∫ p, allowance dep la c hk τs b n p ∂unifiedMeasure

theorem price_comparison {x y : U → ℕ} (hx : allowed dep la c hk b x)
    (hy : allowed dep la c hk b y) :
    valueAt dep la c hk b n x - valueAt dep la c hk b n y ≤
      shortValue dep la c hk τs b n x - shortValue dep la c hk τs b n y +
        cost dep la c hk τs b n := by
  have h {w : U → ℕ} (hw : allowed dep la c hk b w) :=
    selected_integrable (G) (z := (Y)) (signal_integrable dep la c hk b n)
      (hw.1.mono (world_le dep la c hk b) le_rfl) hw.2
  have h' {w : U → ℕ} (hw : allowed dep la c hk b w) :=
    selected_integrable (G) (z := (Z)) (short_integrable dep la c hk τs b n)
      (hw.1.mono (world_le dep la c hk b) le_rfl) hw.2
  have hd := allowance_integrable dep la c hk τs b n hb
  unfold valueAt shortValue cost
  rw [← integral_sub (h hx) (h hy), ← integral_sub (h' hx) (h' hy),
    ← integral_add (f := fun p => (Z) p (x p) - (Z) p (y p)) ((h' hx).sub (h' hy)) hd]
  exact integral_mono ((h hx).sub (h hy)) (((h' hx).sub (h' hy)).add hd)
    fun p => (comparison dep la c hk τs b n p (x p) (y p)).trans
      (add_le_add le_rfl (tailCap_le dep la c hk τs b n p))

/-- Loss from optimizing the truncated receipt score. The reference
decision conditions on exactly the same data. -/
def regret : ℝ :=
  valueAt dep la c hk b n (optimal dep la c hk b n) - valueAt dep la c hk b n (choice)

theorem regret_bounds :
    regret dep la c hk τs b n ∈ Set.Icc 0 (cost dep la c hk τs b n) := by
  have ho := optimal_allowed dep la c hk b n
  have hs := short_allowed dep la c hk τs b n
  refine ⟨sub_nonneg.mpr (best_allowed dep la c hk b n hs),?_⟩
  refine (price_comparison dep la c hk τs b n hb ho hs).trans ?_
  exact add_le_of_nonpos_left (sub_nonpos.mpr (short_best dep la c hk τs b n ho))

/-- For the sender's forecast, only the estimation error for the
restricted receipt problem and one delivery allowance are needed. -/
theorem estimation_le :
    (∫ p, estimation dep la c hk b n p ∂unifiedMeasure) ≤
      shortValue dep la c hk τs b n (choice) -
      shortValue dep la c hk τs b n (predicted dep la c hk b) + cost dep la c hk τs b n := by
  have ho := optimal_allowed dep la c hk b n
  have h := price_comparison dep la c hk τs b n hb ho (predicted_allowed dep la c hk b)
  rw [price_eq,add_sub_cancel_left] at h
  exact h.trans (add_le_add (sub_le_sub (short_best dep la c hk τs b n ho) le_rfl) le_rfl)

theorem budget_le (e : ℝ≥0) :
    budget dep la c hk b n e ≤ shortBudget dep la c hk τs b n e +
      ENNReal.ofReal (e * cost dep la c hk τs b n) := by
  have ho := optimal_allowed dep la c hk b n
  have h := price_comparison dep la c hk τs b n hb ho
    (y := fun _ => 0) ⟨measurable_const,fun _ => Nat.zero_le _⟩
  have hz : valueAt dep la c hk b n (fun _ => 0) =
      shortValue dep la c hk τs b n (fun _ => 0) := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change (Y) p 0 = (Z) p 0
    rw [signal,short]
    split
    · let a := extra dep la c hk τs b n p 0
      let z := replay dep la c hk b n p 0
      change receiptSignal (M) z = receiptSignal (M) (z + (a-a))
      rw [sub_self,add_zero]
    rfl
  rw [hz,sub_add_eq_add_sub] at h
  have hh : valueAt dep la c hk b n (optimal dep la c hk b n) ≤
      shortValue dep la c hk τs b n (optimal dep la c hk b n) + cost dep la c hk τs b n := by
    linarith only [h]
  have he := mul_le_mul_of_nonneg_left hh e.coe_nonneg
  rw [mul_add] at he
  refine (ENNReal.ofReal_le_ofReal he).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl))
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (short_best dep la c hk τs b n ho) e.coe_nonneg)

end One

omit [Fintype H] [DecidableEq H] pop in
include hk in
/-- The evaluator takes the entire first round, including its fractional
last block. Both window hypotheses follow from knob validity alone. -/
theorem review_size :
    let n := Higher.reviewBlocks (cfg) kn
    0 < n ∧ ((n-1 : ℕ) : ℝ) * (cfg).blockDur < kn.ermRoundDur := by
  have hd : 0 < (cfg).blockDur := by
    unfold AlgConfig.blockDur
    rw [capBlock_eq]
    exact div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos _)) dep.rate_pos
  have hp := div_pos hk.ermRoundDur_pos hd
  have h := Nat.ceil_pos.mpr hp
  rw [show Higher.reviewBlocks (cfg) kn = max 1 (ceilSlots (kn.ermRoundDur / (cfg).blockDur))
    from rfl]
  rw [ceilSlots_eq,max_eq_right h]
  refine ⟨h, (lt_div_iff₀ hd).mp ?_⟩
  rw [Nat.cast_sub h,Nat.cast_one]
  exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hp.le)

section Count
variable (n : ℕ)

/-- Disjointness is pathwise. No independence between the timer,
packet loss and the sender's estimates is needed. -/
theorem disjoint_sum (hf : ((n-1 : ℕ) : ℝ) * (cfg).blockDur < kn.ermRoundDur)
    (B : ℕ) (p : U) (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i) :
    (∑ b ∈ range B with active dep la c hk b p, ∑ k ∈ range n, f (b+1+k)) ≤
    ∑ i ∈ range (B+n), f i := by
  let s := (range B).filter fun b => active dep la c hk b p
  let index := fun a : ℕ × ℕ => a.1+1+a.2
  rw [← sum_product (f := fun a => f (index a)) s (range n)]
  refine sum_le_sum_of_injOn index ?_ ?_ (fun _ _ => le_rfl) (fun i _ _ => hp i)
  · rintro ⟨b,k⟩ hb ⟨d,l⟩ hd he
    simp only [s,mem_coe,mem_product,mem_filter,mem_range,index] at hb hd he
    have hr := active_rolled dep la c hk hb.1.2
    have hs := active_rolled dep la c hk hd.1.2
    rcases lt_trichotomy b d with h | h | h
    · have := rolled_separated dep la c hk hf hr hs h
      omega
    · exact Prod.ext h (show k = l by omega)
    · have := rolled_separated dep la c hk hf hs hr h
      omega
  · intro x hx
    obtain ⟨⟨b,k⟩,hm,rfl⟩ := mem_image.mp hx
    simp only [s,mem_product,mem_filter,mem_range,index] at hm ⊢
    omega

def count (B : ℕ) (p : U) : ℝ :=
  (∑ r : Fin R, ∑ i ∈ range (B+n), failed dep la c hk τs p r i) / R

theorem allowance_sum_le (hf : ((n-1 : ℕ) : ℝ) * (cfg).blockDur < kn.ermRoundDur)
    (B : ℕ) (p : U) :
    (∑ b ∈ range B, allowance dep la c hk τs b n p) ≤
      (M) * count dep la c hk τs n B p / n := by
  unfold allowance count
  rw [← sum_filter,← sum_div,← sum_div,← mul_sum,sum_comm,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_)
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact disjoint_sum dep la c hk n hf B p _ fun i => by unfold failed; split <;> norm_num

/-- Close the last review and allow for the capture buffer on the
slowest clock. The finite prefix and its normalizer use the same time. -/
def horizon (B : ℕ) : ℝ :=
  ((B+n+dep.captureBuffer : ℕ) : ℝ) / (dep.rate / fast / (K : ℝ))

def exposureAt (B : ℕ) (α : ℝ≥0) : ℝ≥0 :=
  ⟨α * (n : ℝ) / ((B+n+dep.captureBuffer : ℕ) : ℝ),by positivity⟩

omit [DecidableEq H] [Fintype H] pop in
private theorem exposure_eq (B : ℕ) (α : ℝ≥0) :
    (exposureAt dep n B α : ℝ) = α * (n : ℝ) / ((B+n+dep.captureBuffer : ℕ) : ℝ) := rfl

def debitAt (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((exposureAt dep n B α : ℝ) * ∑ b ∈ range B, cost dep la c hk τs b n)

omit [DecidableEq H] [Fintype H] pop in
private theorem horizon_blocks (B : ℕ) : blocks dep (horizon dep n B) = B+n := by
  have hq : 0 < dep.rate / fast / (K : ℝ) :=
    div_pos (div_pos dep.rate_pos (Real.exp_pos _)) (Nat.cast_pos.mpr (dep.devBlockSize_pos _))
  unfold blocks supplyPrefix
  rw [maxClockLogRateK_eq]
  change ⌊dep.rate / fast / (K : ℝ) * horizon dep n B⌋₊ - dep.captureBuffer = B+n
  rw [horizon,mul_div_cancel₀ _ hq.ne',Nat.floor_natCast,Nat.add_sub_cancel]

private theorem count_le (hR : 0 < R) (B : ℕ) (p : U) :
    count dep la c hk τs n B p ≤ ((B+n+dep.captureBuffer : ℕ) : ℝ) := by
  rw [count,div_le_iff₀ (Nat.cast_pos.mpr hR : (0:ℝ) < R)]
  have h (r : Fin R) : (∑ i ∈ range (B+n), failed dep la c hk τs p r i) ≤
      ((B+n+dep.captureBuffer : ℕ) : ℝ) := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ => ?_).trans ?_
    · unfold failed
      split <;> norm_num
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (Nat.cast_le (α := ℝ)).mpr (Nat.le_add_right (B+n) dep.captureBuffer)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
    (sum_le_sum fun r (_ : r ∈ univ) => h r)

local notation "late" => Direct.lateFrames dep la c hk τs

private theorem count_eq (hR : 0 < R) (B : ℕ) (p : U) :
    ENNReal.ofReal ((K : ℝ) * count dep la c hk τs n B p) =
      roomMean (fun r w => ((late) (horizon dep n B) r w : ℝ≥0∞)) p := by
  rw [count,← mul_div_assoc,ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hR),
    ENNReal.ofReal_natCast,ENNReal.div_eq_inv_mul,roomMean,mul_sum]
  have hf (r : Fin R) : (K : ℝ) * ∑ i ∈ range (B+n), failed dep la c hk τs p r i =
      ((late) (horizon dep n B) r p : ℝ) := by
    rw [Direct.lateFrames,horizon_blocks,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold failed
    split <;> simp
  simp only [hf]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast]

variable (hn : 0 < n)
  (hf : ((n-1 : ℕ) : ℝ) * (AlgConfig.ofDeployment dep).blockDur < kn.ermRoundDur) (hR : 0 < R)
include hn

omit [DecidableEq H] [Fintype H] pop in
private theorem horizon_pos (B : ℕ) : 0 < horizon dep n B := by
  have hr := dep.rate_pos
  have hK := dep.devBlockSize_pos none
  unfold horizon
  positivity

omit [DecidableEq H] [Fintype H] pop in
private theorem scale (B : ℕ) (α : ℝ≥0) (z : ℝ) :
    (exposureAt dep n B α : ℝ) * ((M) * z / n) =
      (α * (c.missed : ℝ) * fast / horizon dep n B) * ((K : ℝ) * z) := by
  have hr := dep.rate_pos
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (dep.devBlockSize_pos _)
  have hd : (0:ℝ) < ((B+n+dep.captureBuffer : ℕ) : ℝ) := by positivity
  have he := Real.exp_pos maxClockLogRate
  rw [exposure_eq,horizon]
  field_simp

include hf hR
private theorem pointwise (B : ℕ) (α : ℝ≥0) (p : U) :
    let x := (exposureAt dep n B α : ℝ) *
      ∑ b ∈ range B, allowance dep la c hk τs b n p
    x ≤ α * (M) ∧
    ENNReal.ofReal x ≤ ENNReal.ofReal (α * (c.missed : ℝ) * fast / horizon dep n B) *
      roomMean (fun r w => ((late) (horizon dep n B) r w : ℝ≥0∞)) p := by
  intro x
  have h := mul_le_mul_of_nonneg_left (allowance_sum_le dep la c hk τs n hf B p)
    (exposureAt dep n B α).coe_nonneg
  constructor
  · refine h.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (count_le dep la c hk τs n hR B p)
        (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)) (Nat.cast_nonneg n))
        (exposureAt dep n B α).coe_nonneg).trans_eq ?_)
    have hd : (0:ℝ) < ((B+n+dep.captureBuffer : ℕ) : ℝ) := by positivity
    rw [exposure_eq]
    field_simp
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  have ht := horizon_pos dep n hn B
  rw [scale dep c n hn,ENNReal.ofReal_mul (by positivity),count_eq dep la c hk τs n hR]

variable (hb : tightFreshAudioBudgetOk dep la c kn)
include hb

theorem debit_bounds (B : ℕ) (α : ℝ≥0) :
    debitAt dep la c hk τs n B α ≤ ENNReal.ofReal (α * (M)) ∧
    debitAt dep la c hk τs n B α ≤ ENNReal.ofReal (α * (c.missed : ℝ) * fast) *
      (Erasure.expectedCount ((late) (horizon dep n B)) / ENNReal.ofReal (horizon dep n B)) := by
  let f := fun p => (exposureAt dep n B α : ℝ) *
    ∑ b ∈ range B, allowance dep la c hk τs b n p
  have hi (b) (_ : b ∈ range B) := allowance_integrable dep la c hk τs b n hb
  have he : debitAt dep la c hk τs n B α = ENNReal.ofReal (∫ p, f p ∂unifiedMeasure) := by
    unfold debitAt cost f
    rw [integral_const_mul,integral_finsetSum _ hi]
  have hg : Integrable f unifiedMeasure := (integrable_finsetSum _ hi).const_mul _
  have h := pointwise dep la c hk τs n hn hf hR B α
  rw [he]
  constructor
  · refine ENNReal.ofReal_le_ofReal ((integral_mono hg (integrable_const _)
      (fun p => (h p).1)).trans_eq ?_)
    simp only [integral_const,probReal_univ,one_smul]
  have hn' : 0 ≤ᵐ[unifiedMeasure] f := Eventually.of_forall fun p =>
    mul_nonneg (exposureAt dep n B α).coe_nonneg (sum_nonneg fun b _ =>
      allowance_nonneg dep la c hk τs b n p)
  rw [ofReal_integral_eq_lintegral_ofReal hg hn']
  refine (lintegral_mono fun p => (h p).2).trans_eq ?_
  rw [lintegral_const_mul _ (Direct.late_measurable dep la c hk τs hb _),
    ENNReal.ofReal_div_of_pos (horizon_pos dep n hn B),ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul,mul_assoc,mul_left_comm,Erasure.expectedCount]

omit [DecidableEq H] [Fintype H] pop hn hf hR hb in
private theorem horizon_tendsto :
    Tendsto (fun N : ℕ => horizon dep n (handoversThrough (cfg) N)) atTop atTop := by
  have hr := dep.rate_pos
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (dep.devBlockSize_pos _)
  have he := Real.exp_pos maxClockLogRate
  have hz : Tendsto (fun N : ℕ => dep.rate * fast * (N : ℝ) / (K : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hr he)).atTop_div_const hK
  refine Tendsto.atTop_div_const (div_pos (div_pos hr he) hK) (tendsto_atTop_mono ?_ hz)
  intro N
  simp only [handoversThrough,ceilSlots_eq,maxClockLogRateK_eq,capBlock_eq]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ n |>.trans
    (Nat.le_add_right _ dep.captureBuffer)))

variable (cuts : Fin R → Transit.Gates ℝ) (hcut : ∀ r, (cuts r).Valid (τs r))
  (hc : 1 < dep.captureBuffer) (pairs : ℕ)
include hcut hc

/-- Every late receipt cost per unit of exposure is covered by the
physical delivery debit converted to nominal time, capped at silence. -/
theorem rate_le (α : ℝ≥0) :
    limsup (fun N : ℕ => debitAt dep la c hk τs n (handoversThrough (cfg) N) α) atTop ≤
      ENNReal.ofReal (α * Higher.tailRate (c.missed : ℝ) dep.rate
        (Transit.debit dep τs cuts pairs).toReal) := by
  let D := Transit.debit dep τs cuts pairs
  let t := fun N : ℕ => horizon dep n (handoversThrough (cfg) N)
  have h := debit_bounds dep la c hk τs n hn hf hR hb
  have hd : D ≠ ⊤ := Transit.debit_ne_top dep τs cuts hR pairs
  have hr : limsup (fun N => Erasure.expectedCount ((late) (t N)) /
      ENNReal.ofReal (t N)) atTop ≤ D :=
    (limsup_le_longRun _ (horizon_tendsto dep n)).trans ((Direct.late_rate dep la c hk τs hb).le.trans
      (Transit.fixedDebit_le dep τs cuts hcut hc hR pairs))
  unfold Higher.tailRate
  rw [maxClockLogRateK_eq]
  change _ ≤ ENNReal.ofReal (α * ((c.missed : ℝ) * min dep.rate (fast * D.toReal)))
  rw [mul_min_of_nonneg _ _ c.missed.coe_nonneg,mul_min_of_nonneg _ _ α.coe_nonneg,
    ENNReal.ofReal_min]
  refine le_min (limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall fun N : ℕ => (h (handoversThrough (cfg) N) α).1)) ?_
  refine (limsup_le_limsup (Eventually.of_forall fun N : ℕ =>
    (h (handoversThrough (cfg) N) α).2)).trans ?_
  rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top,← mul_assoc (c.missed : ℝ),
    ← mul_assoc (α : ℝ),← mul_assoc (α : ℝ) (c.missed : ℝ) fast,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (α : ℝ) * (c.missed : ℝ) * fast),
    ENNReal.ofReal_toReal hd]
  exact mul_le_mul_right hr _

/-- Optimize using the early receipts on each review. Evaluate the
resulting decision on the full signal. The aggregate regret bound has
no multiplicity factor for the grid, number of reviews or speakers. -/
theorem regret_rate_le (α : ℝ≥0) :
    limsup (fun N : ℕ =>
      let B := handoversThrough (cfg) N
      ENNReal.ofReal ((exposureAt dep n B α : ℝ) *
        ∑ b ∈ range B, regret dep la c hk τs b n)) atTop ≤
    ENNReal.ofReal (α * Higher.tailRate (c.missed : ℝ) dep.rate
      (Transit.debit dep τs cuts pairs).toReal) := by
  refine le_trans ?_ (rate_le dep la c hk τs n hn hf hR hb cuts hcut hc pairs α)
  refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (sum_le_sum fun b _ => (regret_bounds dep la c hk τs b n hb).2)
    (exposureAt dep n (handoversThrough (cfg) N) α).coe_nonneg)

end Count

section Playback
variable (n : ℕ) (L : ℝ≥0) (N : ℕ)

def remaining (b : ℕ) (e : ℝ≥0) :=
  components dep la c hk b L N false (offers dep la c hk b)
    (continuation dep la c hk b n L N e) + shortBudget dep la c hk τs b n e

/-- What remains after removing the late receipt debit. In particular
the paired error still uses the original receipt signal, so this does
not assume playback follows either replay. -/
def residual (α : ℝ≥0) :=
  let B := handoversThrough (cfg) N
  initialLoss dep la c L N hk + ∑ b ∈ range B, (senderLoss dep la c L N hk b +
    remaining dep la c hk τs n L N b (exposureAt dep n B α))

variable (hb : tightFreshAudioBudgetOk dep la c kn)
include hb

private theorem remainder_le (b : ℕ) (e : ℝ≥0) :
    remainder dep la c hk b n L N e ≤ remaining dep la c hk τs n L N b e +
      ENNReal.ofReal (e * cost dep la c hk τs b n) := by
  have h : charge dep la c hk b n L N e ∈ Set.Icc (continuation dep la c hk b n L N e)
      (continuation dep la c hk b n L N e + budget dep la c hk b n e) := ⟨le_self_add,le_rfl⟩
  rw [remaining,add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (budget_le dep la c hk τs b n hb e))
  exact (parts_ineq h _ _ _ _).2

theorem between_le (b : ℕ) (e : ℝ≥0) :
    let D := fun i => receiverDebit dep la c L N i (live dep la c hk)
    betweenLoss dep la c L N hk b ≤ remaining dep la c hk τs n L N b e +
      ENNReal.ofReal (e * cost dep la c hk τs b n) + (D (b+1) - D b) :=
  (between_le_higher dep la c hk b n L N e).trans
    (add_le_add (remainder_le dep la c hk τs n L N hb b e) le_rfl)

theorem residual_le (α : ℝ≥0) :
    residualDecisions dep la c L N hk ≤ residual dep la c hk τs n L N α +
      debitAt dep la c hk τs n (handoversThrough (cfg) N) α := by
  let B := handoversThrough (cfg) N
  let e := exposureAt dep n B α
  have h (b) (_ : b ∈ range B) : 0 ≤ (e : ℝ) * cost dep la c hk τs b n :=
    mul_nonneg e.coe_nonneg (integral_nonneg fun p => allowance_nonneg dep la c hk τs b n p)
  unfold residualDecisions residual debitAt
  dsimp only
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg h,add_assoc,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl ((remainder_bounds dep la c hk b n L N e).1.trans
    (remainder_le dep la c hk τs n L N hb b e))

/-- All five costs against any admissible comparator. The late receipt
term is external to the limits. The shorter causal decision, true
continuation and other actions remain in the residual. -/
theorem excess_le_receipts {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ)
    (hn : 0 < n) (hf : ((n-1 : ℕ) : ℝ) * (cfg).blockDur < kn.ermRoundDur)
    (hR : 0 < R) (cuts : Fin R → Transit.Gates ℝ) (hcut : ∀ r, (cuts r).Valid (τs r))
    (hc : 1 < dep.captureBuffer) (pairs : ℕ) (α : ℝ≥0) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => residual dep la c hk τs n l j α) atTop +
      ENNReal.ofReal (α * Higher.tailRate (c.missed : ℝ) dep.rate
        (Transit.debit dep τs cuts pairs).toReal) +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  refine (excess_le_receiver_decisions dep la c hk hτ).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun l => add_le_add ?_ le_rfl)
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    residual_le dep la c hk τs n l j hb α)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (rate_le dep la c hk τs n hn hf hR hb cuts hcut hc pairs α))

end Playback
end Unisono.Solutions.Tight.Bellman.Timer.Deadlines.Tail
