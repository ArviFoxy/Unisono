-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timer
import Unisono.Solutions.Adaptive.UnifiedTightDemand
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Delivery information at a sender timer

Change only the model contribution to the forecast of two fixed commands.
Reports, links between reports, the timing objective and the price of
switching all come from the actual commitment. Neither command gets
to look at a future arrival.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

/-- Probability of remaining unavailable at each successive deadline.
The last probability can be positive, even for a very long grid. -/
structure Survival where
  late : ℕ → ℝ
  mem : ∀ i, late i ∈ Set.Icc (0 : ℝ) 1
  decreasing : Antitone late

/-- Variation on the partition into arrivals by the earlier deadline,
between the deadlines, and after both. For three probabilities the
largest absolute cell discrepancy equals total variation. -/
def variation (x y : Survival) (i j : ℕ) : ℝ :=
  let e := fun k => x.late k - y.late k
  max (max |e i| |e j|) |e i - e j|

theorem variation_bounds (x y : Survival) (i j : ℕ) :
    variation x y i j ∈ Set.Icc (0 : ℝ) 1 := by
  have h (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      |a - b| ≤ 1 := abs_sub_le_iff.mpr
    ⟨(sub_le_self a hb.1).trans ha.2, (sub_le_self b ha.1).trans hb.2⟩
  have hm (z : Survival) {a b : ℕ} (hab : a ≤ b) :
      z.late a - z.late b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (z.decreasing hab), (sub_le_self _ (z.mem b).1).trans (z.mem a).2⟩
  refine ⟨(abs_nonneg _).trans (le_max_right ..), max_le (max_le
    (h _ _ (x.mem i) (y.mem i)) (h _ _ (x.mem j) (y.mem j))) ?_⟩
  rcases le_total i j with hij | hji
  · rw [sub_sub_sub_comm]
    exact h _ _ (hm x hij) (hm y hij)
  rw [abs_sub_comm,sub_sub_sub_comm]
  exact h _ _ (hm x hji) (hm y hji)

private theorem endpoint_price {a b u v d : ℝ} (hd : 0 ≤ d)
    (ha : a ≤ max 0 u) (hb : b ≤ max 0 v)
    (hu : u ≤ d) (hv : v ≤ d) (hs : u + v ≤ d) : a + b ≤ d := by
  refine (add_le_add ha hb).trans ?_
  rcases le_total u 0 with h | h <;> rcases le_total v 0 with k | k <;>
    simp only [max_eq_left, max_eq_right, h, k, zero_add, add_zero] <;> assumption

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]

section Prices
variable (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
  (edges : List (H × AlgEdgeEst ℝ)) (t : ℝ) (r : Fin R) (s : AlgSpeakerStats ℝ)

omit [TimingSupport pop] in
theorem share_bounds : priorShare cfg p r s ∈ Set.Ioc (0 : ℝ) 1 := by
  let k := max 1 (forecastBlocks cfg p r s.total)
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hd : 0 < ((s.total + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨div_pos (Nat.cast_pos.mpr hk) hd, (div_le_one hd).mpr (Nat.cast_le.mpr (by omega))⟩

/-- The distribution actually used by the implemented sender before
mixing it with its observed counts. -/
def estimated (h : 0 < p.knobs.maxLat) : Survival where
  late := modelFraction cfg p edges r s
  mem := fun i => by
    have hw := (share_bounds cfg p r s).1
    exact ⟨div_nonneg (modelMissRisk_nonneg cfg p edges r s i) hw.le,
      (div_le_one hw).mpr (modelMissRisk_le cfg p edges r s i)⟩
  decreasing := fun _ _ hij => div_le_div_of_nonneg_right
    (modelMissRisk_antitone cfg p edges r s h hij) (share_bounds cfg p r s).1.le

/-- Replace just the model estimate. Keep the observed histogram fixed. -/
def correctedEntry (y : Survival) (j : ℕ) : ℝ :=
  let seen := speakerEmpProbAt (forecastBlocks cfg p r s.total) s j
  (seen + priorShare cfg p r s * y.late j) * gridShare cfg p t j

private theorem entry_eq (h : 0 < p.knobs.maxLat) {i : ℕ} (hi : i ≤ max 1 p.knobs.latGrid) :
    (speakerMissFactor cfg p edges t r s).getD i 1 =
      correctedEntry cfg p t r s (estimated cfg p edges r s h) i := by
  rw [speakerMissFactor_eq cfg p edges t r s hi, speakerMissRisk_getD_eq cfg p edges r s hi]
  unfold correctedEntry estimated modelFraction
  dsimp only
  rw [mul_div_cancel₀ _ (share_bounds cfg p r s).1.ne']

omit [TimingSupport pop] in
private theorem one_side (x y : Survival) (i : ℕ) :
    correctedEntry cfg p t r s x i - correctedEntry cfg p t r s y i ≤
      max 0 (priorShare cfg p r s * (x.late i - y.late i)) := by
  have hb : gridShare cfg p t i ∈ Set.Icc (0 : ℝ) 1 := missPriceShare_bounds ..
  unfold correctedEntry
  rw [← sub_mul, add_sub_add_left_eq_sub, ← mul_sub]
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hb.1).trans
    (mul_le_of_le_one_right (le_max_left ..) hb.2)

omit [TimingSupport pop] in
private theorem price_two (x y : Survival) (i j : ℕ) :
    |(correctedEntry cfg p t r s x i - correctedEntry cfg p t r s y i) -
      (correctedEntry cfg p t r s x j - correctedEntry cfg p t r s y j)| ≤
      priorShare cfg p r s * variation x y i j := by
  have hw := (share_bounds cfg p r s).1.le
  have hn := mul_nonneg hw (variation_bounds x y i j).1
  have hi : |x.late i - y.late i| ≤ variation x y i j :=
    le_trans (le_max_left ..) (le_max_left ..)
  have hj : |x.late j - y.late j| ≤ variation x y i j :=
    le_trans (le_max_right ..) (le_max_left ..)
  have hd : |(x.late i - y.late i) - (x.late j - y.late j)| ≤ variation x y i j := le_max_right ..
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_eq_add_neg (_ - _), neg_sub]
    refine endpoint_price hn (one_side cfg p t r s x y i) (one_side cfg p t r s y x j)
      (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hi).1 hw)
      (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hj).2 hw) ?_
    rw [← mul_add, ← neg_sub (x.late j), ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hd).1 hw
  rw [sub_eq_add_neg (_ - _), neg_sub]
  refine endpoint_price hn (one_side cfg p t r s x y j) (one_side cfg p t r s y x i)
    (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hj).1 hw)
    (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hi).2 hw) ?_
  rw [← mul_add, ← neg_sub (x.late i), ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hd).2 hw

def correctedRow (y : Survival) : List ℝ :=
  (List.range (max 1 p.knobs.latGrid + 1)).map (correctedEntry cfg p t r s y)

omit [TimingSupport pop] in
private theorem row_eq (y : Survival) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    (correctedRow cfg p t r s y).getD j 1 = correctedEntry cfg p t r s y j := by
  rw [correctedRow, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hj)]
  rfl

variable (old st : AlgState H R ℝ) (proposal : List (Fin R × ℝ))

abbrev bin (lv : List (Fin R × ℝ)) : ℕ := timerBin p r lv

/-- The largest relevant probability error, including the mass strictly
between the two deadline tests. Identical tests need no forecast. -/
def discrepancy (h : 0 < p.knobs.maxLat) (ys : Fin R → Survival) : ℝ :=
  let f := fun r =>
    let i := bin p r st.levels
    let j := bin p r proposal
    let x := estimated cfg p st.edges r (decisionStats p old st r) h
    if i = j then 0 else variation x (ys r) i j
  sSup (insert 0 (Set.range f))

theorem discrepancy_bounds (h : 0 < p.knobs.maxLat) (ys : Fin R → Survival) :
    discrepancy cfg p old st proposal h ys ∈ Set.Icc (0 : ℝ) 1 := by
  unfold discrepancy
  dsimp only
  refine ⟨le_csSup ?_ (Set.mem_insert ..), csSup_le ⟨0,Set.mem_insert ..⟩ ?_⟩
  · exact ((Set.finite_range _).insert _).bddAbove
  rintro a (ha | ⟨j, rfl⟩)
  · exact ha.le.trans zero_le_one
  dsimp only
  split
  · exact zero_le_one
  exact (variation_bounds ..).2

omit pop in
private theorem fold_max {α : Type} (f : α → ℝ) (xs : List α) (a d : ℝ) :
    xs.foldl (fun z r => max z (f r)) a ≤ d ↔ a ≤ d ∧ ∀ r ∈ xs, f r ≤ d := by
  induction xs generalizing a with
  | nil => simp
  | cons r xs ih => simp only [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons, and_assoc]

/-- The shared native evaluator computes exactly this maximum, including
empty topologies and commands that happen to use the same bins. -/
theorem discrepancy_eq (h : 0 < p.knobs.maxLat) (ys : Fin R → Survival) :
    discrepancy cfg p old st proposal h ys =
      timerDiscrepancy cfg p old st proposal (fun r => (ys r).late) := by
  let f := fun r =>
    let i := bin p r st.levels
    let j := bin p r proposal
    let x := estimated cfg p st.edges r (decisionStats p old st r) h
    if i = j then 0 else variation x (ys r) i j
  have he : timerDiscrepancy cfg p old st proposal (fun r => (ys r).late) =
      (List.finRange R).foldl (fun z r => max z (f r)) 0 := by
    simp only [timerDiscrepancy,beq_iff_eq]
    rfl
  rw [he]
  change sSup (insert 0 (Set.range f)) = _
  have hb := ((Set.finite_range f).insert 0).bddAbove
  apply le_antisymm
  · have hm := (fold_max f (List.finRange R) 0 _).mp le_rfl
    refine csSup_le ⟨0,Set.mem_insert ..⟩ ?_
    rintro x (hx|⟨r,rfl⟩)
    · exact hx.trans_le hm.1
    exact hm.2 r (List.mem_finRange _)
  exact (fold_max ..).mpr ⟨le_csSup hb (Set.mem_insert ..),
    fun r _ => le_csSup hb (Set.mem_insert_of_mem _ ⟨r,rfl⟩)⟩

def correctedGain (ys : Fin R → Survival) : ℝ :=
  gainAtRows cfg p old st proposal (fun j =>
    correctedRow cfg p st.lastTarget j (decisionStats p old st j) (ys j))

private theorem bin_price (h : 0 < p.knobs.maxLat) (ys : Fin R → Survival)
    (hp : 0 ≤ gridPenalty cfg p) :
    let hist := decisionStats p old st r
    let raw := speakerMissFactor cfg p st.edges st.lastTarget r hist
    let alt := correctedRow cfg p st.lastTarget r hist (ys r)
    let cost := fun j => gridPenalty cfg p * (raw.getD j 1 - alt.getD j 1)
    let i := bin p r st.levels
    let j := bin p r proposal
    |cost i - cost j| ≤ (if i == j then 0 else priorCharge cfg p r hist) *
      discrepancy cfg p old st proposal h ys := by
  intro hist raw alt cost i j
  by_cases he : i = j
  · rw [he, beq_self_eq_true, ite_eq_left rfl, sub_self, abs_zero, zero_mul]
  let x := estimated cfg p st.edges r hist h
  have hd : variation x (ys r) i j ≤ discrepancy cfg p old st proposal h ys := by
    unfold discrepancy
    refine le_csSup ((Set.finite_range _).insert _).bddAbove (Set.mem_insert_of_mem _ ?_)
    exact ⟨r, ite_eq_right he⟩
  have hi : i ≤ max 1 p.knobs.latGrid := gridFloorIdx_bound p _
  have hj : j ≤ max 1 p.knobs.latGrid := gridFloorIdx_bound p _
  rw [ite_eq_right (mt beq_iff_eq.mp he)]
  dsimp only [cost, raw, alt]
  rw [← mul_sub,abs_mul,abs_of_nonneg hp,entry_eq cfg p _ _ _ _ h hi,
    entry_eq cfg p _ _ _ _ h hj,row_eq cfg p _ _ _ _ hi,row_eq cfg p _ _ _ _ hj]
  refine (mul_le_mul_of_nonneg_left (price_two cfg p st.lastTarget r hist x (ys r) i j) hp).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (mul_nonneg hp (share_bounds cfg p r hist).1.le)

/-- The estimated delivery component enters the gain just once, even
when the two errors have opposite signs. The search, chosen commands,
refill fee and subsequent controls are not optimized a second time. -/
theorem gain_error (h : 0 < p.knobs.maxLat) (ys : Fin R → Survival)
    (hs : 0 ≤ p.weights.sync) (hp : 0 ≤ gridPenalty cfg p) :
    |timerGain cfg p old st proposal - correctedGain cfg p old st proposal ys| ≤
      timerForecastScale cfg p old st proposal * discrepancy cfg p old st proposal h ys := by
  rw [correctedGain, timerGain_error _ _ _ _ _ _ hs, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (max 1 R) : (0 : ℝ) ≤ _)]
  unfold timerForecastScale
  dsimp only
  rw [foldl_sum_finRange]
  change _ ≤ (∑ r : Fin R, if bin p r st.levels == bin p r proposal then 0
    else priorCharge cfg p r (decisionStats p old st r)) / ((max 1 R : ℕ) : ℝ) * _
  rw [div_mul_eq_mul_div,sum_mul]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (Nat.cast_nonneg _)
  exact sum_le_sum fun r _ => bin_price cfg p r old st proposal h ys hp

omit [TimingSupport pop] in
theorem scale_bounds (hp : 0 ≤ gridPenalty cfg p) :
    timerForecastScale cfg p old st proposal ∈ Set.Icc 0 (gridPenalty cfg p) := by
  unfold timerForecastScale
  dsimp only
  rw [foldl_sum_finRange]
  have h (r : Fin R) (s : AlgSpeakerStats ℝ) :
      priorCharge cfg p r s ∈ Set.Icc 0 (gridPenalty cfg p) :=
    ⟨mul_nonneg hp (share_bounds cfg p r s).1.le,
      mul_le_of_le_one_right hp (share_bounds cfg p r s).2⟩
  refine ⟨div_nonneg (sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _),
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le (le_max_left ..)))).mpr ?_⟩
  · split
    · exact le_rfl
    exact (h i _).1
  refine le_trans (b := ∑ _ : Fin R, gridPenalty cfg p) (sum_le_sum fun i _ => ?_) ?_
  · split
    · exact hp
    exact (h i _).2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right ..)) hp

end Prices
open Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld
  measurable_codedStates_of_world measurable_codedEventTime_of_world)
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel

variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (b : ℕ)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "W" => unifiedWorld dep
local notation "M" => memory dep la c hk b

section Arrival
variable (kn) (r : Fin R)

/-- At a timer between handovers b and b+1, horizon zero predicts
authorization of the next block. A missing authorization is late at
every deadline. Includes every coded recovery on the actual path. -/
def ready (d j : ℕ) (p : UnifiedSpace H R) : Prop :=
  receiptReady dep la c kn p r (b+1+d)
    (gridPoint (max 1 kn.latGrid) kn.maxLat j)

omit [Fintype H] in
private theorem ready_iff (d j : ℕ) (p : UnifiedSpace H R) :
    let a := b+1+d
    let n := a * (cfg).capBlock
    ready dep la c kn b r d j p ↔
      ∃ m, n ∈ ((S).states ((W) p) la (m+1)).held (dep.host r) ∧
        physicalDelay (cfg) (tp) r (((W) p).source.capture n)
          ((S).eventTime ((W) p) la m) ≤ gridPoint (max 1 kn.latGrid) kn.maxLat j := by
  intro a n
  unfold ready receiptReady meetsGrid blockReceipt
  dsimp only
  split
  next ex =>
    simp only [Option.any_some,AlgScalar.le,decide_eq_true_eq]
    refine ⟨fun h => ⟨Nat.find ex, Nat.find_spec ex, h⟩, ?_⟩
    rintro ⟨m, hm, ht⟩
    have he := (S).eventTime_mono ((W) p) la (Nat.find_min' ex hm)
    refine le_trans ?_ ht
    exact add_le_add (add_le_add (add_le_add (sub_le_sub he le_rfl) le_rfl) le_rfl) le_rfl
  next no =>
    refine ⟨fun h => by contradiction, ?_⟩
    rintro ⟨m, hm, -⟩
    exact (no ⟨m,hm⟩).elim

theorem ready_measurable (d j : ℕ) :
    MeasurableSet {p | ready dep la c kn b r d j p} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let n := (b+1+d) * (cfg).capBlock
  simp_rw [ready_iff]
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have hw := unifiedWorld_measurableWorld dep
  have hσ := unifiedTightSolution_codedMeasurable dep la c kn
  have hs := measurable_codedStates_of_world hw hσ la (i+1)
  have hh : Measurable fun p => ((S).states ((W) p) la (i+1)).held (dep.host r) :=
    (measurable_pi_apply _).comp (((comap_measurable _).snd.snd.snd.snd.snd.snd.fst).comp
      (measurable_codedState_toState.comp hs))
  have ht := measurable_codedEventTime_of_world hw hσ la i
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (hh (show MeasurableSet {xs : Finset ℕ | n ∈ xs} from trivial)) ?_
  exact measurableSet_le ((((ht.sub (hw.capture n)).add_const _).add_const _).add_const _)
    measurable_const

omit [Fintype H] in
theorem ready_mono (d : ℕ) (p : UnifiedSpace H R) (hm : 0 ≤ kn.maxLat) {i j : ℕ}
    (h : i ≤ j) : ready dep la c kn b r d i p → ready dep la c kn b r d j p := by
  simp_rw [ready_iff]
  rintro ⟨m,hm',ht⟩
  exact ⟨m,hm',ht.trans (drain_grid_mono (tp) hm h)⟩

def label (d j : ℕ) : UnifiedSpace H R → ℝ :=
  {p | ready dep la c kn b r d j p}ᶜ.indicator (fun _ => 1)

theorem label_integrable (d j : ℕ) :
    Integrable (label dep la c kn b r d j) unifiedMeasure :=
  (integrable_const (1 : ℝ)).indicator (ready_measurable dep la c kn b r d j).compl

end Arrival

/-- Point mass at the actual receipt cell, including the possibility
of no authorization. This is available only on a completed replay. -/
def observed (r : Fin R) (d : ℕ) (p : UnifiedSpace H R) : Survival where
  late := fun j => label dep la c kn b r d j p
  mem := by
    intro j
    simp only [label,Set.indicator]
    split <;> exact ⟨by norm_num,by norm_num⟩
  decreasing := by
    intro i j hij
    have hb := ready_mono dep la c kn b r d p hk.maxLat_pos.le hij
    simp only [label, Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto

/-- Conditional probability on the timer's two retained states. This
is an analysis quantity. A real sender still uses the computable row. -/
def probability (r : Fin R) (d j : ℕ) : UnifiedSpace H R → ℝ :=
  unifiedMeasure[label dep la c kn b r d j | (M)]

private theorem prob_bounds (r : Fin R) (d j : ℕ) :
    ∀ᵐ p ∂unifiedMeasure, probability dep la c hk b r d j p ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have lo : (fun _ => (0 : ℝ)) ≤ᵐ[unifiedMeasure] label dep la c kn b r d j :=
    Eventually.of_forall fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) p
  have hi : label dep la c kn b r d j ≤ᵐ[unifiedMeasure] (fun _ => (1 : ℝ)) := by
    refine Eventually.of_forall fun p => ?_
    simp only [label,Set.indicator]
    split <;> first | exact le_rfl | exact zero_le_one
  have hi' := condExp_mono (m := M) (label_integrable dep la c kn b r d j)
    (integrable_const _) hi
  rw [condExp_const hm] at hi'
  exact (condExp_nonneg (m := M) lo).and hi'

private theorem prob_order (r : Fin R) (d i j : ℕ) (h : i ≤ j) :
    probability dep la c hk b r d j ≤ᵐ[unifiedMeasure] probability dep la c hk b r d i := by
  exact condExp_mono (label_integrable ..) (label_integrable ..)
    (Eventually.of_forall fun p => (observed dep la c hk b r d p).decreasing h)

/-- Choose one version simultaneously for every grid point. Values
outside the common conull set are irrelevant to the integral. -/
def posterior (r : Fin R) (d : ℕ) (p : UnifiedSpace H R) : Survival :=
  let f := fun j => probability dep la c hk b r d j p
  if h : (∀ j, f j ∈ Set.Icc (0 : ℝ) 1) ∧ Antitone f then ⟨f,h.1,h.2⟩
  else ⟨fun _ => 0, fun _ => ⟨le_rfl,zero_le_one⟩, fun _ _ _ => le_rfl⟩

theorem posterior_eq (r : Fin R) (d : ℕ) :
    ∀ᵐ p ∂unifiedMeasure, ∀ j, (posterior dep la c hk b r d p).late j =
      probability dep la c hk b r d j p := by
  have hmono (i j : ℕ) : ∀ᵐ p ∂unifiedMeasure, i ≤ j →
      probability dep la c hk b r d j p ≤ probability dep la c hk b r d i p := by
    by_cases h : i ≤ j
    · exact (prob_order dep la c hk b r d i j h).mono fun _ ht _ => ht
    exact Eventually.of_forall fun _ ht => (h ht).elim
  filter_upwards [ae_all_iff.mpr (prob_bounds dep la c hk b r d),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hmono i)] with p hp ha
  intro j
  unfold posterior
  dsimp only
  rw [dite_eq_left ⟨hp, fun i k => ha i k⟩]

open Selection
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

local notation "kept" => retained dep la c (kn := kn) ∘ view dep la c hk b

/-- Reprice the original two choices at the posterior for the block
at this offset, preserving empirical contributions and switching fees. -/
def revisedReadout (offset : ℕ) (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    correctedGain (cfg) (tp) u.1 u.2 (timerProposal (cfg) (tp) u.1 u.2)
      (fun r => posterior dep la c hk b r offset p)
  else 0

/-- This coefficient is computable before any future arrivals. -/
def sensitivity (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    timerForecastScale (cfg) (tp) u.1 u.2 (timerProposal (cfg) (tp) u.1 u.2)
  else 0

def modelError (offset : ℕ) (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    discrepancy (cfg) (tp) u.1 u.2 (timerProposal (cfg) (tp) u.1 u.2) hk.maxLat_pos
      (fun r => posterior dep la c hk b r offset p)
  else 0

def uncertainty (offset : ℕ) (p : UnifiedSpace H R) : ℝ :=
  sensitivity dep la c hk b p * modelError dep la c hk b offset p

theorem readout_error (offset : ℕ) (p : UnifiedSpace H R) :
    |readout dep la c hk b p - revisedReadout dep la c hk b offset p| ≤
      uncertainty dep la c hk b offset p ∧
    uncertainty dep la c hk b offset p ≤ sensitivity dep la c hk b p ∧
    sensitivity dep la c hk b p ≤ if active dep la c hk b p then gridPenalty (cfg) (tp) else 0 := by
  by_cases ha : active dep la c hk b p
  · simp only [readout,prediction,revisedReadout,uncertainty,sensitivity,modelError,ha,↓reduceIte]
    have hp := penalty_nonneg dep la c (kn := kn)
    exact ⟨gain_error _ _ _ _ _ hk.maxLat_pos _ c.sync.coe_nonneg hp,
      mul_le_of_le_one_right (scale_bounds _ _ _ _ _ hp).1 (discrepancy_bounds ..).2,
      (scale_bounds _ _ _ _ _ hp).2⟩
  simp only [readout,revisedReadout,uncertainty,sensitivity,ha,↓reduceIte,zero_mul,
    sub_self,abs_zero,le_refl,and_self]

/-- Equal tests give exact cancellation, including on a tie. For
distinct tests use the strict forecast margin to rule out a reversal. -/
theorem stable_delivery (offset : ℕ) (p : UnifiedSpace H R)
    (h : sensitivity dep la c hk b p = 0 ∨
      uncertainty dep la c hk b offset p < |readout dep la c hk b p|) :
    0 < revisedReadout dep la c hk b offset p ↔ 0 < readout dep la c hk b p := by
  obtain ⟨h₁,h₂,_⟩ := readout_error dep la c hk b offset p
  rcases h with he|he
  · rw [sub_eq_zero.mp (abs_nonpos_iff.mp (h₁.trans (h₂.trans he.le)))]
  obtain ⟨hl,hr⟩ := abs_lt.mp (h₁.trans_lt he)
  rcases le_or_gt (readout dep la c hk b p) 0 with ha|ha
  · rw [abs_of_nonpos ha] at hl
    exact iff_of_false (by linarith only [hl]) (not_lt.mpr ha)
  rw [abs_of_pos ha] at hr
  exact iff_of_true (by linarith only [hr]) ha

private theorem adverse (offset : ℕ) (p : UnifiedSpace H R) :
    let y := readout dep la c hk b p
    let x := revisedReadout dep la c hk b offset p
    (if 0 < y then y - x else -(y-x)) ≤ uncertainty dep la c hk b offset p := by
  intro y x
  refine le_trans ?_ (readout_error dep la c hk b offset p).1
  split
  · exact le_abs_self _
  exact neg_le_abs _

/-- Loss of choosing the continuation with the implemented sign, against
the better of the same two continuations given memory. In addition to
the delivery error beyond the margin, the discrepancy between the
repriced gain and the actual conditional cost difference remains. -/
theorem selection_delivery (L : ℝ≥0) (n B : ℕ) (α : ℝ≥0) (offset : ℕ)
    (π τ : ℕ → Policy dep la c kn) :
    let d := fun j => difference dep la c L n (π j) (τ j)
    let z := fun j => unifiedMeasure[d j | memory dep la c hk j]
    let y := fun j => readout dep la c hk j
    ENNReal.ofReal (∑ j ∈ range B, (opportunity (z j) - ∫ p in prefer (y j), d j p ∂unifiedMeasure)) ≤
      ∫⁻ p, ENNReal.ofReal (∑ j ∈ range B, (|z j p -
        exposure dep kn B α * revisedReadout dep la c hk j offset p| +
          exposure dep kn B α * timerDecisionRounding (y j p)
            (uncertainty dep la c hk j offset p))) ∂unifiedMeasure := by
  intro d z y
  rw [selection_cost dep la c hk L n B π τ]
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ =>
    prediction_regret (z j) (y j) (exposure dep kn B α) p (adverse dep la c hk j offset p))

/-- Both the full perturbation and its excess over the observed
margin have a horizon-independent cap, including on zero rounds.
The cap alone can be larger than the cost of silence. -/
theorem uncertainty_sum (p : UnifiedSpace H R) (B : ℕ) (α : ℝ≥0) (offset : ℕ) :
    let e := exposure dep kn B α
    let δ := fun j => uncertainty dep la c hk j offset p
    ∑ j ∈ range B, (e : ℝ) * timerDecisionRounding (readout dep la c hk j p) (δ j) ≤
      ∑ j ∈ range B, (e : ℝ) * δ j ∧
    ∑ j ∈ range B, (e : ℝ) * δ j ≤ α * gridPenalty (cfg) (tp) := by
  intro e δ
  constructor
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ e.coe_nonneg
    exact max_le ((abs_nonneg _).trans (readout_error dep la c hk j offset p).1)
      (sub_le_self _ (abs_nonneg _))
  apply exposure_sum dep la c hk p B α (penalty_nonneg dep la c (kn := kn))
  intro j
  obtain ⟨_,h,h'⟩ := readout_error dep la c hk j offset p
  exact h.trans h'

variable (L : ℝ≥0) (n : ℕ)
local notation "B" => handoversThrough (cfg) n

section Replay

def issuedBin (r : Fin R) (p : UnifiedSpace H R) : ℕ :=
  timerBin (tp) r ((kept) p).2.levels

def proposedBin (r : Fin R) (p : UnifiedSpace H R) : ℕ :=
  let u := (kept) p
  timerBin (tp) r (timerProposal (cfg) (tp) u.1 u.2)

def predictedLate (r : Fin R) (j : ℕ) (p : UnifiedSpace H R) : ℝ :=
  let u := (kept) p
  forecastLate (cfg) (tp) u.2.edges r (decisionStats (tp) u.1 u.2 r) j

theorem tests_observable (r : Fin R) :
    Measurable[(M)] (issuedBin dep la c hk b r) ∧
    Measurable[(M)] (proposedBin dep la c hk b r) ∧
    Measurable[(M)] (fun p => priorCharge (cfg) (tp) r
      (decisionStats (tp) ((kept) p).1 ((kept) p).2 r)) ∧
    ∀ j, Measurable[(M)] (predictedLate dep la c hk b r j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[(M)] (kept) := comap_measurable _
  obtain ⟨hi,hj,hs,hf⟩ := measurable_timerTests (cfg) (tp) r
  exact ⟨hi.comp hm,hj.comp hm,
    (measurable_const (a := gridPenalty (cfg) (tp))).mul (hs.comp hm),fun j => (hf j).comp hm⟩

theorem sensitivity_observable : Measurable[(M)] (sensitivity dep la c hk b) := by
  unfold sensitivity
  refine Measurable.ite (active_observable dep la c hk b) ?_ measurable_const
  simp only [timerForecastScale,foldl_sum_finRange,beq_iff_eq]
  refine Measurable.div_const (Finset.measurable_sum _ fun r _ => ?_) _
  obtain ⟨hi,hj,hs,_⟩ := tests_observable dep la c hk b r
  exact Measurable.ite (measurableSet_eq_fun hi hj) measurable_const hs

omit [Fintype H] [DecidableEq H] pop in
private theorem in_unit {f : UnifiedSpace H R → ℝ} (hf : Measurable f)
    (h : ∀ p, f p ∈ Set.Icc (0 : ℝ) 1) : MemLp f 2 unifiedMeasure := by
  refine MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (h p).1]
  exact (h p).2

theorem predicted_mem (r : Fin R) (j : ℕ) :
    MemLp (predictedLate dep la c hk b r j) 2 unifiedMeasure := by
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  refine in_unit (((tests_observable dep la c hk b r).2.2.2 j).mono hm le_rfl) fun p => ?_
  let u := (kept) p
  exact (estimated (cfg) (tp) u.2.edges r (decisionStats (tp) u.1 u.2 r) hk.maxLat_pos).mem j

/-- The observable squared prediction loss consists of the unavoidable
conditional variance plus the squared model error. This identity uses
the deployed probability, with no assumption about forecast accuracy. -/
theorem prediction_mse (r : Fin R) (d j : ℕ) :
    let y := label dep la c kn b r d j
    let q := probability dep la c hk b r d j
    let x := predictedLate dep la c hk b r j
    mse y x = mse y q + mse q x := by
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi : MemLp (label dep la c kn b r d j) 2 unifiedMeasure :=
    in_unit (measurable_const.indicator (ready_measurable dep la c kn b r d j).compl)
      fun p => (observed dep la c hk b r d p).mem j
  exact projection_mse hm hi ((tests_observable dep la c hk b r).2.2.2 j).stronglyMeasurable
    (predicted_mem dep la c hk b r j)

/-- Use receipts on the issued trajectory. Unlike a comparison between
counterfactual policies, this needs only a single transport replay. -/
def observedError (d : ℕ) (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    discrepancy (cfg) (tp) u.1 u.2 (timerProposal (cfg) (tp) u.1 u.2) hk.maxLat_pos
      (fun r => observed dep la c hk b r d p)
  else 0

theorem observed_eq (d : ℕ) (p : UnifiedSpace H R) :
    observedError dep la c hk b d p =
      if active dep la c hk b p then
        let u := (kept) p
        timerDiscrepancy (cfg) (tp) u.1 u.2 (timerProposal (cfg) (tp) u.1 u.2)
          (fun r j => label dep la c kn b r d j p)
      else 0 := by
  unfold observedError
  split
  · exact discrepancy_eq ..
  rfl

omit [Fintype H] [DecidableEq H] pop in
private theorem meas_fold {f : Fin R → UnifiedSpace H R → ℝ} (hf : ∀ r, Measurable (f r))
    (l : List (Fin R)) {a : UnifiedSpace H R → ℝ} (ha : Measurable a) :
    Measurable fun p => l.foldl (fun x r => max x (f r p)) (a p) := by
  induction l generalizing a with
  | nil => exact ha
  | cons r l ih => exact ih (ha.max (hf r))

theorem observed_mem (d : ℕ) : MemLp (observedError dep la c hk b d) 2 unifiedMeasure := by
  apply in_unit
  case h =>
    intro p
    unfold observedError
    split
    · exact discrepancy_bounds ..
    exact ⟨le_rfl,zero_le_one⟩
  let e := fun r p j => predictedLate dep la c hk b r j p - label dep la c kn b r d j p
  let f := fun r p =>
    let i := issuedBin dep la c hk b r p
    let j := proposedBin dep la c hk b r p
    if i = j then 0 else cellVariation (e r p i) (e r p j)
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hf (r : Fin R) : Measurable (f r) := by
    obtain ⟨hi,hj,_,hx⟩ := tests_observable dep la c hk b r
    have he : Measurable (Function.uncurry (e r)) := measurable_from_prod_countable_left fun i =>
      ((hx i).mono hm le_rfl).sub (measurable_const.indicator
        (ready_measurable dep la c kn b r d i).compl)
    have hi' := hi.mono hm le_rfl
    have hj' := hj.mono hm le_rfl
    have ha := he.comp (measurable_id.prodMk hi')
    have hb := he.comp (measurable_id.prodMk hj')
    exact Measurable.ite (measurableSet_eq_fun hi' hj') measurable_const
      ((ha.abs.max hb.abs).max (ha.sub hb).abs)
  simp only [funext (observed_eq dep la c hk b d),timerDiscrepancy,beq_iff_eq]
  exact Measurable.ite (measurable_active dep la c hk b)
    (meas_fold hf (List.finRange R) (measurable_const (a := (0 : ℝ)))) measurable_const

omit [Fintype H] [DecidableEq H] pop in
private theorem local_projection {m : MeasurableSpace (UnifiedSpace H R)}
    {s : Set (UnifiedSpace H R)} (hs : MeasurableSet[m] s)
    {f y : UnifiedSpace H R → ℝ} (hf : Integrable f unifiedMeasure)
    (hy : Integrable y unifiedMeasure) (h : ∀ p ∈ s, |f p| ≤ y p)
    (hm : m ≤ Prod.instMeasurableSpace) :
    ∀ᵐ p ∂unifiedMeasure, p ∈ s →
      |unifiedMeasure[f | m] p| ≤ unifiedMeasure[y | m] p := by
  have h' : s.indicator |f| ≤ᵐ[unifiedMeasure] s.indicator y := by
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ s
    · simpa only [Set.indicator_of_mem hp,Pi.abs_apply] using h p hp
    simp only [Set.indicator_of_notMem hp,le_refl]
  have he := condExp_mono (m := m) (hf.abs.indicator (hm s hs)) (hy.indicator (hm s hs)) h'
  filter_upwards [abs_condExp_ae_le_condExp_abs (μ := unifiedMeasure) (m := m) f,
    condExp_indicator hf.abs hs,condExp_indicator hy hs,he] with p hp ha hb hc hmem
  rw [ha,hb,Set.indicator_of_mem hmem,Set.indicator_of_mem hmem] at hc
  exact hp.trans hc

private def testCell (r : Fin R) (i j : ℕ) : Set (UnifiedSpace H R) :=
  {p | active dep la c hk b p ∧ issuedBin dep la c hk b r p = i ∧
    proposedBin dep la c hk b r p = j}

private theorem cell_observable (r : Fin R) (i j : ℕ) :
    MeasurableSet[(M)] (testCell dep la c hk b r i j) := by
  obtain ⟨hi,hj,_⟩ := tests_observable dep la c hk b r
  exact (active_observable dep la c hk b).inter
    ((measurableSet_eq_fun hi measurable_const).inter (measurableSet_eq_fun hj measurable_const))

private theorem realized_le (r : Fin R) (d i j : ℕ) (hne : i ≠ j)
    (p : UnifiedSpace H R) (hp : p ∈ testCell dep la c hk b r i j) :
    let e := fun k => predictedLate dep la c hk b r k p - label dep la c kn b r d k p
    cellVariation (e i) (e j) ≤ observedError dep la c hk b d p := by
  obtain ⟨ha,rfl,rfl⟩ := hp
  simp only [observedError,ha,↓reduceIte,discrepancy]
  refine le_csSup ((Set.finite_range _).insert _).bddAbove (Set.mem_insert_of_mem _ ?_)
  exact ⟨r,ite_eq_right hne⟩

private theorem projected_cell (r : Fin R) (d i j : ℕ) (hne : i ≠ j) :
    ∀ᵐ p ∂unifiedMeasure, p ∈ testCell dep la c hk b r i j →
      let e := fun k => predictedLate dep la c hk b r k p -
        (posterior dep la c hk b r d p).late k
      cellVariation (e i) (e j) ≤ unifiedMeasure[observedError dep la c hk b d | (M)] p := by
  let x := predictedLate dep la c hk b r
  let y := label dep la c kn b r d
  let f := fun k => x k - y k
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hx (k) : Integrable (x k) unifiedMeasure :=
    (predicted_mem dep la c hk b r k).integrable (by norm_num)
  have hy (k) : Integrable (y k) unifiedMeasure := label_integrable ..
  have hf (k) : Integrable (f k) unifiedMeasure := (hx k).sub (hy k)
  have ht (k) : ∀ᵐ p ∂unifiedMeasure, unifiedMeasure[f k | (M)] p =
      x k p - (posterior dep la c hk b r d p).late k := by
    have he := condExp_sub (hx k) (hy k) (M)
    have hs := ((tests_observable dep la c hk b r).2.2.2 k).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable hm hs (hx k)] at he
    filter_upwards [he,posterior_eq dep la c hk b r d] with p a h
    rw [h k]
    exact a
  have hs := cell_observable dep la c hk b r i j
  have ho := (observed_mem dep la c hk b d).integrable (by norm_num)
  have h := realized_le dep la c hk b r d i j hne
  have hi := local_projection hs (hf i) ho (fun p hp =>
    (le_max_left _ _).trans ((le_max_left _ _).trans (h p hp))) hm
  have hj := local_projection hs (hf j) ho (fun p hp =>
    (le_max_right _ _).trans ((le_max_left _ _).trans (h p hp))) hm
  have hd := local_projection hs ((hf i).sub (hf j)) ho
    (fun p hp => (le_max_right _ _).trans (h p hp)) hm
  filter_upwards [hi,hj,hd,ht i,ht j,condExp_sub (hf i) (hf j) (M)] with p a b' c' u v w hp
  specialize c' hp
  rw [w,Pi.sub_apply] at c'
  have h' := max_le (max_le (a hp) (b' hp)) c'
  rw [u,v] at h'
  exact h'

/-- No assumption of independent or unbiased reports. Condition on
the two retained states before taking a maximum over speakers. -/
theorem projected_error (d : ℕ) :
    modelError dep la c hk b d ≤ᵐ[unifiedMeasure]
      unifiedMeasure[observedError dep la c hk b d | (M)] := by
  have hn : (0 : UnifiedSpace H R → ℝ) ≤ᵐ[unifiedMeasure] observedError dep la c hk b d := by
    refine Eventually.of_forall fun p => ?_
    unfold observedError
    split
    · exact (discrepancy_bounds ..).1
    exact le_rfl
  have hc (r : Fin R) (i j : ℕ) : ∀ᵐ p ∂unifiedMeasure, i ≠ j →
      p ∈ testCell dep la c hk b r i j →
      let e := fun k => predictedLate dep la c hk b r k p -
        (posterior dep la c hk b r d p).late k
      cellVariation (e i) (e j) ≤ unifiedMeasure[observedError dep la c hk b d | (M)] p := by
    by_cases hij : i ≠ j
    · exact (projected_cell dep la c hk b r d i j hij).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [condExp_nonneg (m := M) hn,ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hc r i)] with p h0 h
  unfold modelError
  split
  next ha =>
    simp only [discrepancy]
    refine csSup_le ⟨0,Set.mem_insert ..⟩ ?_
    rintro a (he|⟨r,rfl⟩)
    · exact he.trans_le h0
    dsimp only
    split
    · exact h0
    next hne => exact h r _ _ hne ⟨ha,rfl,rfl⟩
  exact h0

def observedCharge (d : ℕ) (p : UnifiedSpace H R) : ℝ :=
  sensitivity dep la c hk b p * observedError dep la c hk b d p

def observedExcess (d : ℕ) (p : UnifiedSpace H R) : ℝ :=
  timerDecisionRounding (readout dep la c hk b p) (observedCharge dep la c hk b d p)

theorem observed_bounds (d : ℕ) (p : UnifiedSpace H R) :
    0 ≤ observedExcess dep la c hk b d p ∧
    observedExcess dep la c hk b d p ≤ observedCharge dep la c hk b d p ∧
    observedCharge dep la c hk b d p ≤ sensitivity dep la c hk b p := by
  obtain ⟨h,k,_⟩ := readout_error dep la c hk b d p
  have hs := ((abs_nonneg _).trans h).trans k
  have he : observedError dep la c hk b d p ∈ Set.Icc (0 : ℝ) 1 := by
    unfold observedError
    split
    · exact discrepancy_bounds ..
    exact ⟨le_rfl,zero_le_one⟩
  exact ⟨le_max_left .., max_le (mul_nonneg hs he.1) (sub_le_self _ (abs_nonneg _)),
    mul_le_of_le_one_right hs he.2⟩

private theorem sensitivity_mem : MemLp (sensitivity dep la c hk b) 2 unifiedMeasure := by
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hs := (sensitivity_observable dep la c hk b).mono hm le_rfl
  refine MemLp.of_bound hs.aestronglyMeasurable (gridPenalty (cfg) (tp))
    (Eventually.of_forall fun p => ?_)
  obtain ⟨h,k,t⟩ := readout_error dep la c hk b 0 p
  rw [Real.norm_eq_abs, abs_of_nonneg (((abs_nonneg _).trans h).trans k)]
  refine t.trans ?_
  split
  · exact le_rfl
  exact penalty_nonneg dep la c (kn := kn)

theorem observed_integrable (d : ℕ) : Integrable (observedCharge dep la c hk b d) unifiedMeasure :=
  (sensitivity_mem dep la c hk b).integrable_mul (observed_mem dep la c hk b d)

theorem projected_charge (d : ℕ) :
    uncertainty dep la c hk b d ≤ᵐ[unifiedMeasure]
      unifiedMeasure[observedCharge dep la c hk b d | (M)] := by
  have h := condExp_mul_of_stronglyMeasurable_left
    (sensitivity_observable dep la c hk b).stronglyMeasurable
    (observed_integrable dep la c hk b d) ((observed_mem dep la c hk b d).integrable (by norm_num))
  filter_upwards [h,projected_error dep la c hk b d] with p he hp
  change uncertainty dep la c hk b d p ≤
    unifiedMeasure[sensitivity dep la c hk b * observedError dep la c hk b d | (M)] p
  rw [he]
  obtain ⟨h₁,h₂,_⟩ := readout_error dep la c hk b d p
  exact mul_le_mul_of_nonneg_left hp (((abs_nonneg _).trans h₁).trans h₂)

theorem excess_integrable (d : ℕ) : Integrable (observedExcess dep la c hk b d) unifiedMeasure := by
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hy := ((readout_observable dep la c hk b).mono hm).measurable.abs
  have ha := (observed_integrable dep la c hk b d).aestronglyMeasurable.aemeasurable
  refine (observed_integrable dep la c hk b d).mono'
    (aemeasurable_const.max (ha.sub hy.aemeasurable)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  obtain ⟨hn,h,_⟩ := observed_bounds dep la c hk b d p
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact h

/-- Positive part after subtracting the observed decision margin.
Cap the subtracted margin by the sensitivity to avoid assuming an
integrable unbounded sender score. The cap does not affect the result. -/
theorem projected_excess (d : ℕ) :
    (fun p => timerDecisionRounding (readout dep la c hk b p) (uncertainty dep la c hk b d p))
      ≤ᵐ[unifiedMeasure] unifiedMeasure[observedExcess dep la c hk b d | (M)] := by
  let cap := fun p => min (sensitivity dep la c hk b p) |readout dep la c hk b p|
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hc : StronglyMeasurable[(M)] cap := by
    let : MeasurableSpace (UnifiedSpace H R) := M
    exact ((sensitivity_observable dep la c hk b).min
      (readout_observable dep la c hk b).measurable.abs).stronglyMeasurable
  have hi : Integrable cap unifiedMeasure := by
    refine ((sensitivity_mem dep la c hk b).integrable (by norm_num)).mono'
      (hc.mono hm).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    obtain ⟨h,k,_⟩ := readout_error dep la c hk b d p
    have hn : 0 ≤ cap p := le_min (((abs_nonneg _).trans h).trans k) (abs_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact min_le_left ..
  have he := excess_integrable dep la c hk b d
  have hn : (0 : UnifiedSpace H R → ℝ) ≤ᵐ[unifiedMeasure] observedExcess dep la c hk b d :=
    Eventually.of_forall fun p => (observed_bounds dep la c hk b d p).1
  have hd : observedCharge dep la c hk b d - cap ≤ᵐ[unifiedMeasure] observedExcess dep la c hk b d := by
    refine Eventually.of_forall fun p => ?_
    rw [Pi.sub_apply]
    unfold cap
    apply sub_le_comm.mp
    refine le_min ?_ (sub_le_comm.mp (le_max_right ..))
    exact (sub_le_self _ (observed_bounds dep la c hk b d p).1).trans
      (observed_bounds dep la c hk b d p).2.2
  have ht := observed_integrable dep la c hk b d
  have hb := condExp_mono (m := M) (ht.sub hi) he hd
  have hs := condExp_sub ht hi (M)
  rw [condExp_of_stronglyMeasurable hm hc hi] at hs
  filter_upwards [projected_charge dep la c hk b d,condExp_nonneg (m := M) hn,hb,hs]
    with p h h₀ h₁ h₂
  rw [h₂,Pi.sub_apply] at h₁
  exact max_le h₀ ((sub_le_sub h (min_le_right ..)).trans h₁)

/-- Full-prior price of a quantity recoverable from a single replay.
Exposure is normalized by the maximum number of committed rounds. -/
def deliveryBill (N : ℕ) (α : ℝ≥0) (g : ℕ → UnifiedSpace H R → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ j ∈ range N, (exposure dep kn N α : ℝ) * ∫ p, g j p ∂unifiedMeasure)

private theorem transfer (N : ℕ) (α : ℝ≥0) (rest : UnifiedSpace H R → ℝ)
    (f g : ℕ → UnifiedSpace H R → ℝ)
    (hn : ∀ j p, 0 ≤ g j p)
    (h : ∀ j, f j ≤ᵐ[unifiedMeasure] unifiedMeasure[g j | memory dep la c hk j]) :
    (∫⁻ p, ENNReal.ofReal (rest p +
      ∑ j ∈ range N, (exposure dep kn N α : ℝ) * f j p) ∂unifiedMeasure) ≤
    (∫⁻ p, ENNReal.ofReal (rest p) ∂unifiedMeasure) + deliveryBill dep (kn := kn) N α g := by
  let e := exposure dep kn N α
  let q := fun j => unifiedMeasure[g j | memory dep la c hk j]
  let bill := fun p => ∑ j ∈ range N, (e : ℝ) * q j p
  have hm (j) := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have hq (j) : Measurable (q j) := (stronglyMeasurable_condExp.mono (hm j)).measurable
  have hb : Measurable bill := Finset.measurable_sum _ fun j _ => (hq j).const_mul _
  have hu (j) (_ : j ∈ range N) : Integrable (fun p => (e : ℝ) * q j p) unifiedMeasure :=
    (show Integrable (q j) unifiedMeasure from integrable_condExp).const_mul _
  have hn' (j) : 0 ≤ᵐ[unifiedMeasure] q j := condExp_nonneg (Eventually.of_forall (hn j))
  have h0 : 0 ≤ᵐ[unifiedMeasure] bill := (ae_all_iff.mpr hn').mono fun p hp =>
    sum_nonneg fun j _ => mul_nonneg e.coe_nonneg (hp j)
  have he : (∫⁻ p, ENNReal.ofReal (bill p) ∂unifiedMeasure) =
      deliveryBill dep (kn := kn) N α g := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ hu) h0,
      deliveryBill,integral_finsetSum _ hu]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul,integral_condExp (hm j)]
  rw [← he,← lintegral_add_right _ hb.ennreal_ofReal]
  refine lintegral_mono_ae ((ae_all_iff.mpr h).mono fun p hp => ?_)
  exact (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hp j) e.coe_nonneg))).trans ENNReal.ofReal_add_le

/-- Use the signed continuation gap and the part of the observed
delivery charge exceeding the actual margin. This prices the two
issued tests, not the search over all possible future schedules. -/
theorem selection_replay (N : ℕ) (α : ℝ≥0) (d : ℕ)
    (π τ : ℕ → Policy dep la c kn) :
    let diff := fun j => difference dep la c L n (π j) (τ j)
    let z := fun j => unifiedMeasure[diff j | memory dep la c hk j]
    let y := fun j => readout dep la c hk j
    ENNReal.ofReal (∑ j ∈ range N,
      (opportunity (z j) - ∫ p in prefer (y j), diff j p ∂unifiedMeasure)) ≤
      (∫⁻ p, ENNReal.ofReal (∑ j ∈ range N, |z j p -
        exposure dep kn N α * revisedReadout dep la c hk j d p|) ∂unifiedMeasure) +
      deliveryBill dep (kn := kn) N α (fun j => observedExcess dep la c hk j d) := by
  intro diff z y
  refine (selection_delivery dep la c hk L n N α d π τ).trans ?_
  simp_rw [sum_add_distrib]
  exact transfer dep la c hk N α _ _ _ (fun j p => (observed_bounds dep la c hk j d p).1)
    (fun j => projected_excess dep la c hk j d)

/-- Bounds on both replay prices, jointly uniform in horizon and
clipping. The last inequality is a coarse cap. It need not be small. -/
theorem replay_uniform (N : ℕ) (α : ℝ≥0) (d : ℕ) :
    let a := fun j => observedExcess dep la c hk j d
    let g := fun j => observedCharge dep la c hk j d
    deliveryBill dep (kn := kn) N α a ≤ deliveryBill dep (kn := kn) N α g ∧
    deliveryBill dep (kn := kn) N α g ≤ ENNReal.ofReal (α * gridPenalty (cfg) (tp)) := by
  intro a g
  let e := exposure dep kn N α
  have hi (j) : Integrable (g j) unifiedMeasure := observed_integrable dep la c hk j d
  constructor
  · refine ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (integral_mono (excess_integrable dep la c hk j d) (hi j) ?_) e.coe_nonneg)
    exact fun p => (observed_bounds dep la c hk j d p).2.1
  have ht (p) : ∑ j ∈ range N, (e : ℝ) * g j p ≤ α * gridPenalty (cfg) (tp) := by
    apply exposure_sum dep la c hk p N α (penalty_nonneg dep la c (kn := kn))
    intro j
    exact (observed_bounds dep la c hk j d p).2.2.trans (readout_error dep la c hk j d p).2.2
  have he (j) (_ : j ∈ range N) : Integrable (fun p => (e : ℝ) * g j p) unifiedMeasure :=
    (hi j).const_mul _
  have h := integral_mono (integrable_finsetSum _ he) (integrable_const _) ht
  rw [integral_finsetSum _ he,integral_const,probReal_univ,one_smul] at h
  simp_rw [integral_const_mul] at h
  exact ENNReal.ofReal_le_ofReal h

/-- Delivery can reverse the sender's ranking only on commands the
sender did not prefer. Restore the part of the new score favorable
to the proposal on exactly these decisions. -/
def reversal (d : ℕ) (p : UnifiedSpace H R) : ℝ :=
  if 0 < readout dep la c hk b p then 0 else max 0 (revisedReadout dep la c hk b d p)

private theorem reversal_le (d : ℕ) (p : UnifiedSpace H R) :
    reversal dep la c hk b d p ≤
      timerDecisionRounding (readout dep la c hk b p) (uncertainty dep la c hk b d p) := by
  unfold reversal
  split
  · exact le_max_left ..
  next hy =>
    refine max_le (le_max_left ..) (le_trans ?_ (le_max_right 0 (uncertainty dep la c hk b d p -
      |readout dep la c hk b p|)))
    rw [abs_of_nonpos (not_lt.mp hy)]
    linarith only [(abs_sub_le_iff.mp (readout_error dep la c hk b d p).1).2]

/-- A negative forecast is evidence for retaining the current command.
Keep only the part supported by both scores. When the posterior favors
switching, the forecast contributes no such evidence. -/
def sharedMargin (e : ℝ≥0) (d : ℕ) (τ : Policy dep la c kn) (p : UnifiedSpace H R) : ℝ :=
  min (margin dep la c hk b e τ p)
    (e * timerMargin (c.missed * dep.rate) (revisedReadout dep la c hk b d p))

/-- Use the signed continuation price. On an adverse history charge
only the excess over the revised delivery advantage. Keep the entire
credit for histories on which the issued continuation wins. Dropping
that credit before summation would charge even inactive handovers. -/
def continuationBill (e : ℝ≥0) (d : ℕ) (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let z := unifiedMeasure[difference dep la c L n π τ | (M)]
  let m := sharedMargin dep la c hk b e d τ
  (∫⁻ p, ENNReal.ofReal (switchError (m p) (z p) -
    e * reversal dep la c hk b d p) ∂unifiedMeasure) -
    ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure

private theorem pair_replay (e : ℝ≥0) (d : ℕ) (π τ : Policy dep la c kn) :
    price dep la c L n π.val - price dep la c L n τ.val ≤
      continuationBill dep la c hk b L n e d π τ +
      ENNReal.ofReal (e * ∫ p, observedExcess dep la c hk b d p ∂unifiedMeasure) := by
  let z := unifiedMeasure[difference dep la c L n π τ | (M)]
  let m := sharedMargin dep la c hk b e d τ
  let g := observedExcess dep la c hk b d
  let q := unifiedMeasure[g | (M)]
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hq : Measurable q := (stronglyMeasurable_condExp.mono hm).measurable
  have hn : 0 ≤ᵐ[unifiedMeasure] q :=
    condExp_nonneg (Eventually.of_forall fun p => (observed_bounds dep la c hk b d p).1)
  have hi : Integrable (fun p => (e : ℝ) * q p) unifiedMeasure :=
    (show Integrable q unifiedMeasure from integrable_condExp).const_mul _
  have he : ENNReal.ofReal (e * ∫ p, g p ∂unifiedMeasure) =
      ∫⁻ p, ENNReal.ofReal (e * q p) ∂unifiedMeasure := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (hn.mono fun p h => mul_nonneg e.coe_nonneg h),
      integral_const_mul,integral_condExp hm]
  have hn' (p) : 0 ≤ m p := le_min (margin_mem dep la c hk b e τ p).1
    (mul_nonneg e.coe_nonneg (le_max_left ..))
  have hz : Integrable z unifiedMeasure := integrable_condExp
  rw [price_sub, ← integral_condExp hm]
  refine (switchCharge_bounds m z hn' hz).1.trans ?_
  unfold switchCharge continuationBill
  dsimp only
  rw [he,tsub_le_iff_right,add_right_comm]
  refine le_trans ?_ (add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl)
  rw [← lintegral_add_right _ (hq.const_mul (e : ℝ)).ennreal_ofReal]
  refine lintegral_mono_ae ((projected_excess dep la c hk b d).mono fun p hp => ?_)
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  exact (sub_add_cancel _ _).symm.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((reversal_le dep la c hk b d p).trans hp) e.coe_nonneg))

/-- Retain the available receiver reserve and opportunity bounds.
The replay price is independent of the continuation pair and will be
paid once outside this optimization. -/
def deliveryMenu (e : ℝ≥0) (d : ℕ) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : menu dep la c hk b τ, ⨅ π, ⨅ _ : fixed dep la c hk b π,
    min (pairCharge dep la c hk b L n e π τ) (continuationBill dep la c hk b L n e d π τ)

theorem loss_le_delivery (e : ℝ≥0) (d : ℕ) :
    loss dep la c hk b L n ≤ deliveryMenu dep la c hk b L n e d +
      ENNReal.ofReal (e * ∫ p, observedExcess dep la c hk b d p ∂unifiedMeasure) := by
  unfold loss fullValue
  simp only [ENNReal.sub_iInf]
  refine iSup_le fun τ => iSup_le fun ha => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  refine le_trans ?_ (add_le_add (le_iSup_of_le τ (le_iSup_of_le ha le_rfl)) le_rfl)
  simp_rw [← iInf_sub_finite _ ht,ENNReal.iInf_add]
  refine iInf_mono fun π => iInf_mono fun _ => ?_
  rw [← min_add_add_right]
  exact le_min (le_add_right (pair_bounds dep la c hk b L n e π τ).1)
    (pair_replay dep la c hk b L n e d π τ)

/-- The component replaced here is the value of the effective
commitment between successive handovers. Keep the receiver's previously
settled costs and all decisions outside the two-command menu. -/
theorem between_le_delivery (e : ℝ≥0) (d : ℕ) :
    residualBetween dep la c L n hk b ≤
      parts dep la c hk b L n (deliveryMenu dep la c hk b L n e d) +
        ENNReal.ofReal (e * ∫ p, observedExcess dep la c hk b d p ∂unifiedMeasure) := by
  rw [← parts_loss]
  have h := loss_le_delivery dep la c hk b L n e d
  refine le_trans (add_le_add (add_le_add le_rfl
    (tsub_le_tsub (add_le_add h le_rfl) le_rfl)) le_rfl) ?_
  exact (parts_ineq ⟨le_add_right le_rfl,le_rfl⟩ _ _ _ _).2

def deliveryResidual (α : ℝ≥0) (d : ℕ) : ℝ≥0∞ :=
  let e := exposure dep kn (B) α
  initialLoss dep la c L n hk + ∑ j ∈ range (B), (senderLoss dep la c L n hk j +
    parts dep la c hk j L n (deliveryMenu dep la c hk j L n e d))

theorem decisions_le_delivery (α : ℝ≥0) (d : ℕ) :
    residualDecisions dep la c L n hk ≤ deliveryResidual dep la c hk L n α d +
      deliveryBill dep (kn := kn) (B) α (fun j => observedExcess dep la c hk j d) := by
  let e := exposure dep kn (B) α
  have hn (j : ℕ) (_ : j ∈ range (B)) :
      0 ≤ (e : ℝ) * ∫ p, observedExcess dep la c hk j d p ∂unifiedMeasure :=
    mul_nonneg e.coe_nonneg (integral_nonneg fun p => (observed_bounds dep la c hk j d p).1)
  unfold residualDecisions deliveryResidual deliveryBill
  dsimp only
  rw [ENNReal.ofReal_sum_of_nonneg hn,add_assoc,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (between_le_delivery dep la c hk j L n e d)

/-- Repricing does not reintroduce a per-handover error. Signed credits
are retained before comparing policies. For fixed α, the additional
price is bounded independently of the number of handovers and clip.
The right-hand side describes slack, not the size of the control loss. -/
theorem delivery_uniform (α : ℝ≥0) (d : ℕ) :
    deliveryResidual dep la c hk L n α d +
        deliveryBill dep (kn := kn) (B) α (fun j => observedExcess dep la c hk j d) ∈
      Set.Icc (residualDecisions dep la c L n hk)
        (residualDecisions dep la c L n hk +
          α * c.missed * ENNReal.ofReal dep.rate + ENNReal.ofReal (α * gridPenalty (cfg) (tp))) := by
  refine ⟨decisions_le_delivery dep la c hk L n α d,?_⟩
  obtain ⟨h₁,h₂⟩ := replay_uniform dep la c hk (B) α d
  refine add_le_add (le_trans ?_ (residual_bounds dep la c hk L n α).2) (h₁.trans h₂)
  have hm (j : ℕ) (e : ℝ≥0) : deliveryMenu dep la c hk j L n e d ≤ charge dep la c hk j L n e :=
    iSup_mono fun τ => iSup_mono fun _ => iInf_mono fun π => iInf_mono fun _ => min_le_left ..
  exact add_le_add le_rfl (sum_le_sum fun j _ => add_le_add le_rfl (add_le_add
    (add_le_add le_rfl (tsub_le_tsub (add_le_add (hm j _) le_rfl) le_rfl)) le_rfl))

/-- An unconditional comparison over the full world law. The playback,
policy and continuation terms in this expression still need estimates.
The delivery part is an expectation of the replay statistic, uniformly
bounded as in replay_uniform. No choice of exposure changes stepHost. -/
theorem excess_le_delivery {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) (d : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => deliveryResidual dep la c hk l j α d +
      deliveryBill dep (kn := kn) (handoversThrough (cfg) j) α
        (fun t => observedExcess dep la c hk t d)) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        commandServiceRate dep la c hk)) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_
      (add_le_add le_rfl (commandServiceRate_eq dep la c hk).ge)))
  exact limsup_le_limsup (Eventually.of_forall fun j => decisions_le_delivery dep la c hk l j α d)

end Replay

end Unisono.Solutions.Tight.Bellman.Timer
