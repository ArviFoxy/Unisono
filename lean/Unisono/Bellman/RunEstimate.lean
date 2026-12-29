-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.DeliveryEstimate
public import Unisono.Bellman.Review
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable

/-!
# Price a timer decision with consecutive receipts

Count missed deadlines for both commands on the same sequence of
receipts. Compare the current round, the sender's frozen continuation
and the most any later value revision could explain. Condition on the
retained sender state and charge the residual against the five actual
playback costs, with subsequent actions free to change.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer.Receipts

open MeasureTheory Filter Finset Selection
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

section Receipts
variable {m : ℝ} (a : ℕ → Bool)

private theorem scan_succ (m : ℝ) (n : ℕ) :
    receiptScan m a (n+1) =
      if a n then receiptScan m a n + m else receiptScan m a n := by
  rw [receiptScan,List.range_succ,List.foldl_append]
  rfl

theorem scan_eq (m : ℝ) (n : ℕ) :
    receiptScan m a n = Gap.optimum m a n := by
  induction n with
  | zero =>
    rw [Gap.optimum,Gap.occurrences,range_zero,sum_empty,mul_zero]
    rfl
  | succ n ih =>
    rw [scan_succ,ih,Gap.optimum,Gap.optimum,Gap.occurrences,Gap.occurrences,sum_range_succ,mul_add]
    split <;> simp only [mul_one,mul_zero,add_zero]

/-- The forward scan attains the binary play/mute floor on the
given deadlines. -/
theorem scan_least (hm : 0 ≤ m) (n : ℕ) :
    IsLeast (Gap.paid m n '' {x | Gap.feasible a n x}) (receiptScan m a n) := by
  rw [scan_eq]
  exact Gap.isLeast a n hm

end Receipts

section Reconsideration

/-- z is the cost difference just before either side can change
commands at the next review. It may include arbitrary later evidence. -/
def reassessed (v : BufferReview ℝ) (m g z : ℝ) : ℝ :=
  receiptSignal m (g + v.survive * v.clip z)

private theorem signal_le {m : ℝ} (hm : 0 ≤ m) (x : ℝ) : receiptSignal m x ≤ m :=
  max_le ((neg_nonpos.mpr hm).trans hm) (min_le_left ..)

private theorem clip_at_price (v : BufferReview ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : v.toProposal.1 → a ≤ max 0 v.toProposal.2) : v.clip a = a := by
  have hu : (if v.toProposal.1 then min a (max 0 v.toProposal.2) else a) = a := by
    split
    · next ht => exact min_eq_left (h ht)
    rfl
  change (if v.toIssued.1 then max (if v.toProposal.1 then min a (max 0 v.toProposal.2)
    else a) (-max 0 v.toIssued.2) else _) = _
  rw [hu]
  split
  · exact max_eq_left ((neg_nonpos.mpr (le_max_left ..)).trans ha)
  exact hu

/-- Exact maximum over every possible future value difference. This
allows even a perfectly informed revision of the future forecast,
with the same survival probability, movement prices and feasible moves. -/
theorem greatest (v : BufferReview ℝ) (m g : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ v.additional) :
    IsGreatest (Set.range (reassessed v m g)) (reviewCeiling v m g) := by
  have hb := (Review.survival v ha).1
  change IsGreatest _ (if v.toProposal.1 then
    receiptSignal m (g + v.survive * max 0 v.toProposal.2)
    else if decide (0 < v.survive) then m else receiptSignal m g)
  by_cases hp : v.toProposal.1 = true
  · rw [ite_eq_left hp]
    let P := max 0 v.toProposal.2
    have hP : 0 ≤ P := le_max_left ..
    refine ⟨⟨P, ?_⟩, ?_⟩
    · rw [reassessed,clip_at_price v P hP (fun _ => le_rfl)]
    rintro _ ⟨z,rfl⟩
    have h : v.clip z ≤ P := by
      unfold BufferReview.clip
      simp only [hp,↓reduceIte]
      split
      · exact max_le (min_le_right ..) ((neg_nonpos.mpr (le_max_left ..)).trans hP)
      exact min_le_right ..
    exact max_le_max le_rfl (min_le_min le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hb)))
  simp only [ite_eq_right hp,decide_eq_true_eq]
  rcases hb.eq_or_lt with h|h
  · rw [ite_eq_right (not_lt.mpr h.ge)]
    have he (z) : reassessed v m g z = receiptSignal m g := by
      rw [reassessed,← h,zero_mul,add_zero]
    exact ⟨⟨0,he 0⟩,by rintro _ ⟨z,rfl⟩; exact (he z).le⟩
  rw [ite_eq_left h]
  let z := max 0 ((m-g)/v.survive)
  have hz : m ≤ g + v.survive * z := by
    rw [← sub_le_iff_le_add',mul_comm]
    exact (div_le_iff₀ h).mp (le_max_right ..)
  refine ⟨⟨z, ?_⟩, ?_⟩
  · rw [reassessed,clip_at_price v z (le_max_left ..) (fun ht => (hp ht).elim)]
    change max (-m) (min m (g + v.survive * z)) = m
    rw [min_eq_left hz,max_eq_right ((neg_nonpos.mpr hm).trans hm)]
  rintro _ ⟨x,rfl⟩
  exact signal_le hm _

/-- Least positive residual even if later values are chosen after
seeing the full paired gain d. Clipping to zero permits no credit for
a harmful proposal. The exposure converts round prices to horizon prices. -/
theorem least_shortfall (v : BufferReview ℝ) (m g d : ℝ) (e : ℝ≥0)
    (hm : 0 ≤ m) (ha : 0 ≤ v.additional) :
    IsLeast (Set.range fun z => max 0 (d - e * max 0 (reassessed v m g z)))
      (max 0 (d - e * max 0 (reviewCeiling v m g))) := by
  obtain ⟨⟨z,hz⟩,h⟩ := greatest v m g hm ha
  refine ⟨⟨z,by simp only [hz]⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact max_le_max le_rfl (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (h (Set.mem_range_self x))) e.coe_nonneg))

/-- Three ways of accounting for the same receipt comparison.
Keep both signs for a forecast. The ceiling bounds how much positive
credit *any* continuation forecast could explain. -/
inductive Pricing
  | immediate
  | frozen
  | ceiling

def Pricing.apply (mode : Pricing) (v : BufferReview ℝ) (m g : ℝ) : ℝ :=
  match mode with
  | .immediate => receiptSignal m g
  | .frozen => reviewSignal v m g
  | .ceiling => max 0 (reviewCeiling v m g)

/-- The forecast can assign zero to the comparison or use any
continuation value before applying the actual switch constraints. -/
def revisions (v : BufferReview ℝ) (m g : ℝ) : Set ℝ :=
  insert 0 (Set.range (reassessed v m g))

theorem ceiling_greatest (v : BufferReview ℝ) (m g : ℝ) (hm : 0 ≤ m)
    (ha : 0 ≤ v.additional) :
    IsGreatest (revisions v m g) (Pricing.ceiling.apply v m g) := by
  obtain ⟨mem,upper⟩ := greatest v m g hm ha
  constructor
  · change max 0 (reviewCeiling v m g) ∈ insert 0 _
    rcases le_total 0 (reviewCeiling v m g) with h|h
    · rw [max_eq_right h]
      exact Or.inr mem
    rw [max_eq_left h]
    exact Or.inl rfl
  rintro x (rfl|h)
  · exact le_max_left ..
  exact (upper h).trans (le_max_right ..)

theorem Pricing.mem (mode : Pricing) (v : BufferReview ℝ) (m g : ℝ)
    (hm : 0 ≤ m) (ha : 0 ≤ v.additional) :
    mode.apply v m g ∈ revisions v m g := by
  cases mode with
  | immediate =>
    refine Or.inr ⟨0, ?_⟩
    rw [reassessed,clip_at_price v 0 le_rfl (fun _ => le_max_left ..),mul_zero,add_zero]
    rfl
  | frozen => exact Or.inr ⟨(1 + v.additional) * v.flow, rfl⟩
  | ceiling => exact (ceiling_greatest v m g hm ha).1

end Reconsideration

section Prices
variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ]
  (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (old st : AlgState H R ℝ)
  (a : Fin R → ℕ → ℕ → Bool) (n : ℕ)

local notation "alt" => timerProposal cfg p old st
local notation "i" => fun r => timerBin p r st.levels
local notation "j" => fun r => timerBin p r (alt)

/-- The empty table charges the same default service fee to each
schedule. That fee cancels, leaving timing and motion costs. -/
def fixedGain : ℝ :=
  gainAtRows cfg p old st (alt) (fun _ => [])

omit [DecidableEq H] pop in
private theorem fold_change (u v : Fin R → ℕ) (f : Fin R → ℕ → ℝ) :
    (List.finRange R).foldl (fun x r => if u r == v r then x
      else sAdd x (sSub (f r (u r)) (f r (v r)))) s0 =
        ∑ r, (f r (u r) - f r (v r)) := by
  rw [← foldl_sum_finRange]
  congr 1
  funext x r
  by_cases h : u r = v r
  · simp only [h,beq_self_eq_true,↓reduceIte]
    exact (add_eq_left.mpr (sub_self _)).symm
  rw [ite_eq_right (by simpa only [beq_iff_eq] using h)]
  rfl

def blockPrice (r : Fin R) (k : ℕ) : ℝ :=
  receiptScan (receiptPrice cfg p st.lastTarget k) (a r k) n / ((max 1 n : ℕ) : ℝ)

/-- Exact cancellation of the two original service prices. At the
tested commands no empirical delivery charge or prior charge survives
in addition to the observed miss price. -/
theorem gain_eq (hs : 0 ≤ p.weights.sync) :
    receiptGain cfg p old st a n = fixedGain cfg p old st +
      (∑ r, (blockPrice cfg p st a n r ((i) r) - blockPrice cfg p st a n r ((j) r))) /
        ((max 1 R : ℕ) : ℝ) := by
  let f := fun r => speakerMissFactor cfg p st.edges st.lastTarget r (decisionStats p old st r)
  let raw := fun r k => gridPenalty cfg p * ((f r).getD k 1 - 1)
  let change := fun r k =>
    receiptAdjustment cfg p st.lastTarget k ((f r).getD k 1) (a r k) n
  let u := fun r => raw r ((i) r) - raw r ((j) r)
  let v := fun r => change r ((i) r) - change r ((j) r)
  let D := ((max 1 R : ℕ) : ℝ)
  have h : timerGain cfg p old st (alt) - gainAtRows cfg p old st (alt) (fun _ => []) =
      (∑ r, u r) / D := by
    have h₀ := timerGain_error cfg p old st (alt) (fun _ => []) hs
    simp only [List.getD_nil] at h₀
    exact h₀
  have hv (r : Fin R) : u r + v r =
      blockPrice cfg p st a n r ((i) r) - blockPrice cfg p st a n r ((j) r) := by
    let P := gridPenalty cfg p
    let T := blockPrice cfg p st a n r
    change P * ((f r).getD ((i) r) 1 - 1) - P * ((f r).getD ((j) r) 1 - 1) +
      ((T ((i) r) - P * (f r).getD ((i) r) 1) - (T ((j) r) - P * (f r).getD ((j) r) 1)) =
      T ((i) r) - T ((j) r)
    ring
  have hv' := fold_change (i) (j) change
  change _ = ∑ r, v r at hv'
  change timerGain cfg p old st (alt) +
    (List.finRange R).foldl (fun x r => if (i) r == (j) r then x
      else sAdd x (sSub (change r ((i) r)) (change r ((j) r)))) s0 / D =
    gainAtRows cfg p old st (alt) (fun _ => []) + _ / D
  simp_rw [hv',← hv]
  rw [sum_add_distrib,add_div,← h]
  abel

end Prices

private theorem measurable_scan {Ω : Type} [MeasurableSpace Ω] {m : Ω → ℝ}
    {a : Ω → ℕ → Bool} (hm : Measurable m) (ha : ∀ k, MeasurableSet {p | a p k}) (n : ℕ) :
    Measurable (fun p => receiptScan (m p) (a p) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp_rw [scan_succ]
    exact Measurable.ite (ha n) (ih.add hm) ih

private theorem measurable_accumulate {Ω : Type} [MeasurableSpace Ω] {R : ℕ}
    {i j : Fin R → Ω → ℕ} {f : Fin R → Ω → ℕ → ℝ}
    (h : ∀ r, Measurable (i r) ∧ Measurable (j r) ∧ ∀ k, Measurable fun p => f r p k)
    (l : List (Fin R)) {v : Ω → ℝ} (hv : Measurable v) :
    Measurable fun p => l.foldl (fun x r => if i r p == j r p then x else
      x + (f r p (i r p) - f r p (j r p))) (v p) := by
  induction l generalizing v with
  | nil => exact hv
  | cons r l ih =>
    obtain ⟨hi,hj,hf⟩ := h r
    have ha : Measurable (Function.uncurry (f r)) := measurable_from_prod_countable_left hf
    simp only [List.foldl_cons,beq_iff_eq] at ih ⊢
    exact ih (Measurable.ite (measurableSet_eq_fun hi hj) hv (hv.add
      ((ha.comp (measurable_id.prodMk hi)).sub (ha.comp (measurable_id.prodMk hj)))))

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate

variable (mode : Pricing)

section Replay
variable (b n : ℕ)
local notation "F" => memory dep la c hk b
local notation "kept" => retained dep la c (kn := kn) ∘ view dep la c hk b

/-- For each speaker and grid point, test the successive source blocks
after this handover against the first held copy, including repairs. -/
def closed (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) (j k : ℕ) : Bool :=
  if ready dep la c kn b r k j p then false else true

private def correction (r : Fin R) (p : UnifiedSpace H R) (j : ℕ) : ℝ :=
  let u := (kept) p
  let row := speakerMissFactor (cfg) (tp) u.2.edges u.2.lastTarget r (decisionStats (tp) u.1 u.2 r)
  receiptAdjustment (cfg) (tp) u.2.lastTarget j (row.getD j s1) (closed dep la c b kn p r j) n

private theorem correction_measurable (r : Fin R) (j : ℕ) :
    Measurable fun p => correction dep la c hk b n r p j := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[(F)] (kept) := comap_measurable _
  have ho := hm.mono ((memory_le dep la c hk b).trans (history_le dep la c hk b)) le_rfl
  obtain ⟨hr,hs⟩ := measurable_timerEntry (cfg) (tp) r j
  have ha (k : ℕ) : MeasurableSet {p | closed dep la c b kn p r j k} := by
    simpa only [closed,ite_eq_right_iff,Bool.false_eq_true,imp_false,Set.compl_ofPred] using
      (ready_measurable dep la c kn b r k j).compl
  have h := measurable_scan
    ((measurable_const (a := forecastMissPrice (cfg) (tp))).mul (hs.comp ho)) ha n
  exact (h.div_const _).sub (measurable_const.mul (hr.comp ho))

theorem posted_measurable :
    Measurable[(F)] fun p => Refill.pricedGain dep la c (kn := kn) ((kept) p) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[(F)] (kept) := comap_measurable _
  exact (measurable_timerGain (cfg) (tp)).comp hm

theorem gain_measurable :
    Measurable fun p => receiptGain (cfg) (tp) ((kept) p).1 ((kept) p).2
      (closed dep la c b kn p) n := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have ht (r : Fin R) := tests_observable dep la c hk b r
  have he := measurable_accumulate (i := issuedBin dep la c hk b) (j := proposedBin dep la c hk b)
    (f := correction dep la c hk b n) (fun r =>
      ⟨(ht r).1.mono hu le_rfl,(ht r).2.1.mono hu le_rfl,correction_measurable dep la c hk b n r⟩)
    (List.finRange R) (measurable_const (a := (0 : ℝ)))
  exact ((posted_measurable dep la c hk b).mono hu le_rfl).add (he.div_const _)

local notation "V" => Review.reviewAt dep la c hk b

private theorem measurable_price {u : MeasurableSpace (UnifiedSpace H R)}
    (hu : (F) ≤ u) {g : UnifiedSpace H R → ℝ} (hg : Measurable[u] g) :
    Measurable[u] fun p => mode.apply ((V) p) (M) (g p) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have state : Measurable[(F)] (kept) := comap_measurable _
  have hm := state.mono hu le_rfl
  have clip {x : UnifiedSpace H R → ℝ} (hx : Measurable[u] x) :
      Measurable[u] fun p => receiptSignal (M) (x p) :=
    measurable_const.max (measurable_const.min hx)
  cases mode with
  | immediate => exact clip hg
  | frozen =>
    have prior := (measurable_bufferReview (cfg) (tp)).comp hm
    have h : Measurable[u] fun p => ((V) p).survive * ((V) p).value := by
      let f := fun p => Refill.pricedGain dep la c (kn := kn) ((kept) p)
      have hf : Measurable[u] f := (posted_measurable dep la c hk b).mono hu le_rfl
      have he : (fun p => ((V) p).survive * ((V) p).value) =
          fun p => ((V) p).gain (f p) - f p := by
        funext p
        exact (add_sub_cancel_left (f p) _).symm
      rw [he]
      exact prior.sub hf
    exact clip (hg.add h)
  | ceiling =>
    have move : Measurable[u] (fun p => ((V) p).toProposal) :=
      (measurable_reviewMove (cfg) (tp)).comp hm
    let q := holdRounds (tp) / (1 + holdRounds (tp))
    have hq : Measurable[u] (fun _ : UnifiedSpace H R => q) := measurable_const
    have alive : Measurable[u] (fun _ : UnifiedSpace H R => AlgScalar.lt s0 q) := measurable_const
    exact measurable_const.max (Measurable.ite ((measurableSet_singleton true).preimage move.fst)
      (clip (hg.add (hq.mul (measurable_const.max move.snd))))
      (Measurable.ite ((measurableSet_singleton true).preimage alive) measurable_const (clip hg)))

/-- Only active commitments count. Keep the signs when scoring a
forecast and allow only positive credit for the ceiling. -/
def signal (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    mode.apply ((V) p) (M) (receiptGain (cfg) (tp) u.1 u.2 (closed dep la c b kn p) n)
  else 0

/-- Apply the same valuation to the sender's own delivery forecast. -/
def posted (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    mode.apply ((V) p) (M) (Refill.pricedGain dep la c (kn := kn) ((kept) p))
  else 0

def response : UnifiedSpace H R → ℝ := unifiedMeasure[signal dep la c hk mode b n | (F)]

omit [DecidableEq H] [Fintype H] pop in
private theorem limit_nonneg : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le

omit [DecidableEq H] [Fintype H] pop in
private theorem clip_bound (g : ℝ) : |receiptSignal (M) g| ≤ (M) := by
  have h := limit_nonneg dep c
  exact abs_le.mpr ⟨le_max_left ..,max_le ((neg_nonpos.mpr h).trans h) (min_le_left ..)⟩

omit [DecidableEq H] [Fintype H] pop in
private theorem price_bound (v : BufferReview ℝ) (g : ℝ) (ha : 0 ≤ v.additional) :
    |mode.apply v (M) g| ≤ (M) := by
  rcases mode.mem v (M) g (limit_nonneg dep c) ha with h|⟨z,h⟩
  · rw [h,abs_zero]
    exact limit_nonneg dep c
  rw [← h]
  exact clip_bound ..

theorem signal_bound (p : UnifiedSpace H R) :
    |signal dep la c hk mode b n p| ≤ if active dep la c hk b p then (M) else 0 := by
  unfold signal
  split
  · exact price_bound dep c mode _ _ (Review.hold_nonneg (tp))
  exact (abs_zero : |(0 : ℝ)| = 0).le

/-- The posted credit for the frozen valuation is exactly the one
used by the original sender review. -/
theorem posted_frozen (p : UnifiedSpace H R) :
    max 0 (posted dep la c hk .frozen b p) = (Review.estimate dep la c hk).read b p := by
  simp only [posted,Review.estimate,Review.score]
  split
  · let g := ((V) p).gain (prediction dep la c (kn := kn) ((kept) p))
    change max 0 (max (-(M)) (min (M) g)) = max 0 (min (M) g)
    rw [← max_assoc, max_eq_left (neg_nonpos.mpr (limit_nonneg dep c))]
  rw [min_eq_right (limit_nonneg dep c)]

theorem signal_mem : MemLp (signal dep la c hk mode b n) 2 unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm : Measurable (signal dep la c hk mode b n) :=
    Measurable.ite (hu _ (active_observable dep la c hk b))
      (measurable_price dep la c hk mode b hu (gain_measurable dep la c hk b n)) measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable (M) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (signal_bound dep la c hk mode b n p).trans ?_
  split
  · exact le_rfl
  exact limit_nonneg dep c

theorem posted_observable : Measurable[(F)] (posted dep la c hk mode b) :=
  Measurable.ite (active_observable dep la c hk b)
    (measurable_price dep la c hk mode b le_rfl (posted_measurable dep la c hk b)) measurable_const

theorem posted_mem : MemLp (posted dep la c hk mode b) 2 unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm := (posted_observable dep la c hk mode b).mono hu le_rfl
  refine MemLp.of_bound hm.aestronglyMeasurable (M) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  unfold posted
  split
  · exact price_bound dep c mode _ _ (Review.hold_nonneg (tp))
  rw [abs_zero]
  exact limit_nonneg dep c

/-- The first error is irreducible at this information level. The
second is the sender's excess error for this particular window. -/
theorem prediction_mse :
    let y := signal dep la c hk mode b n
    let q := response dep la c hk mode b n
    let x := posted dep la c hk mode b
    mse y x = mse y q + mse q x :=
  projection_mse ((memory_le dep la c hk b).trans (history_le dep la c hk b))
    (signal_mem dep la c hk mode b n) (posted_observable dep la c hk mode b).stronglyMeasurable
    (posted_mem dep la c hk mode b)

/-- Exact decision regret against the best deadline switch based on the
retained information. Ties keep the issued command. -/
theorem sign_regret :
    let y := signal dep la c hk mode b n
    let q := response dep la c hk mode b n
    let x := posted dep la c hk mode b
    (∀ A, MeasurableSet[(F)] A → (∫ p in A, y p ∂unifiedMeasure) ≤ opportunity q) ∧
      opportunity q - (∫ p in prefer x, y p ∂unifiedMeasure) =
        ∫ p, wrongSign q x p ∂unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi := (signal_mem dep la c hk mode b n).integrable (by norm_num)
  exact ⟨(best_selection hu hi).2,selection_error hu hi
    (posted_observable dep la c hk mode b).stronglyMeasurable⟩

theorem response_le : response dep la c hk mode b n ≤ᵐ[unifiedMeasure]
    (fun p => if active dep la c hk b p then (M) else 0) := by
  let cap := fun p => if active dep la c hk b p then (M) else 0
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm : Measurable[(F)] cap :=
    Measurable.ite (active_observable dep la c hk b) measurable_const measurable_const
  have hi : Integrable cap unifiedMeasure :=
    (integrable_const (M)).indicator (hu _ (active_observable dep la c hk b))
  have h := condExp_mono (m := F) ((signal_mem dep la c hk mode b n).integrable (by norm_num))
    hi (Eventually.of_forall fun p => (le_abs_self _).trans (signal_bound dep la c hk mode b n p))
  rw [condExp_of_stronglyMeasurable hu hm.stronglyMeasurable hi] at h
  exact h

end Replay

/-- Positive part after projection. Cap pointwise to avoid relying on a
choice of version on null histories. -/
def estimate (n : ℕ) : Refill.Estimate dep la c hk where
  read b p := max 0 (min (if active dep la c hk b p then (M) else 0)
    (response dep la c hk mode b n p))
  observable b := measurable_const.max ((Measurable.ite (active_observable dep la c hk b)
    measurable_const measurable_const).min stronglyMeasurable_condExp.measurable)
  bounds b p := by
    refine ⟨le_max_left .., max_le ?_ (min_le_left ..)⟩
    split
    · exact limit_nonneg dep c
    exact le_rfl

variable (n : ℕ)
local notation "Q" => estimate dep la c hk mode n

section SelectionCost
variable (b : ℕ) (e : ℝ≥0)
local notation "F" => memory dep la c hk b
local notation "y" => signal dep la c hk mode b n

theorem read_eq : (Q).read b =ᵐ[unifiedMeasure] fun p => max 0 (response dep la c hk mode b n p) := by
  filter_upwards [response_le dep la c hk mode b n] with p hp
  exact congrArg (max 0) (min_eq_right hp)

/-- The opportunity charged in the Bellman comparison is exactly the
best expected gain on the clipped replay label for this information. -/
theorem price_eq :
    Refill.predicted dep la c hk (Q) b e =
      ENNReal.ofReal ((e : ℝ) * opportunity (response dep la c hk mode b n)) := by
  unfold Refill.predicted Refill.scaled opportunity
  rw [integral_const_mul,integral_congr_ae (read_eq dep la c hk mode n b)]

/-- Bound the regret of the posted decision by a quantity observable
from one transport replay per world. The upper bound also pays for
hindsight about future receipts. -/
theorem sign_regret_le_replay :
    let observedGain := signal dep la c hk mode b n
    let q := response dep la c hk mode b n
    let x := posted dep la c hk mode b
    (∫ p, wrongSign q x p ∂unifiedMeasure) ≤ ∫ p, wrongSign observedGain x p ∂unifiedMeasure := by
  intro observedGain q x
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi := (signal_mem dep la c hk mode b n).integrable (by norm_num)
  have ha : MeasurableSet (prefer x) :=
    hu _ (prefer_measurable (posted_observable dep la c hk mode b).stronglyMeasurable)
  rw [← (sign_regret dep la c hk mode b n).2]
  simp_rw [error_eq (z := observedGain) (r := x)]
  rw [integral_sub (opportunity_integrable hi) (hi.indicator ha),integral_indicator ha]
  exact sub_le_sub (opportunity_le hu hi) le_rfl

/-- Price the optimal retained-state opportunity by the value of
following the posted sign and the cost of sign errors. A harmful
switch is a negative contribution to the first expectation. -/
theorem price_split :
    let observedGain := signal dep la c hk mode b n
    let q := response dep la c hk mode b n
    let x := posted dep la c hk mode b
    Refill.predicted dep la c hk (Q) b e =
      ENNReal.ofReal ((e : ℝ) * ((∫ p in prefer x, observedGain p ∂unifiedMeasure) +
        ∫ p, wrongSign q x p ∂unifiedMeasure)) := by
  rw [price_eq,sub_eq_iff_eq_add'.mp (sign_regret dep la c hk mode b n).2]

def replayCharge : ℝ≥0∞ := ENNReal.ofReal ((e : ℝ) * opportunity (y))

theorem price_le_replay :
    Refill.predicted dep la c hk (Q) b e ≤ replayCharge dep la c hk mode n b e := by
  rw [price_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (opportunity_le ((memory_le dep la c hk b).trans (history_le dep la c hk b))
      ((signal_mem dep la c hk mode b n).integrable (by norm_num))) e.coe_nonneg)

/-- Compare with the full five-objective continuation, allowing all
future decisions to change. Only positive residuals can defeat the
charge. No restriction is placed on those continuations' performance. -/
theorem shortfall_le_paired (L : ℝ≥0) (N : ℕ) (π τ : Policy dep la c kn) :
    Refill.shortfall dep la c hk (Q) b L N e π τ ≤
      ENNReal.ofReal (opportunity (difference dep la c L N π τ - (e : ℝ) • (y))) := by
  let d := difference dep la c L N π τ
  let r := unifiedMeasure[d | (F)]
  let s := Refill.scaled dep la c hk (Q) b e
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hd : Integrable d unifiedMeasure := (difference_memLp dep la c L N π τ).integrable (by norm_num)
  have hy : Integrable ((e : ℝ) • (y)) unifiedMeasure :=
    ((signal_mem dep la c hk mode b n).integrable (by norm_num)).const_mul _
  have hr : Integrable r unifiedMeasure := integrable_condExp
  have hs : Integrable s unifiedMeasure := Refill.scaled_integrable ..
  have hn : 0 ≤ opportunity (-r) := integral_nonneg fun _ => le_max_left ..
  refine ENNReal.ofReal_le_ofReal ((sub_le_self (opportunity (r - s)) hn).trans
    (le_trans ?_ (opportunity_le hu (hd.sub hy))))
  refine integral_mono_ae (opportunity_integrable (hr.sub hs))
    (opportunity_integrable integrable_condExp) ?_
  filter_upwards [condExp_sub hd hy (F),condExp_smul (μ := unifiedMeasure) (e : ℝ) (y) (F),
    read_eq dep la c hk mode n b] with p hsub hmul he
  apply max_le_max le_rfl
  rw [hsub,Pi.sub_apply,Pi.sub_apply,hmul]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ((le_max_right ..).trans_eq he.symm)
    e.coe_nonneg)

/-- Replace the two-command component of the actual between-handover
comparison. All decisions outside the menu, receiver settlement and
positive continuation error remain. -/
theorem between_le_receipts (L : ℝ≥0) (N : ℕ) :
    let D := fun i => receiverDebit dep la c L N i (live dep la c hk)
    betweenLoss dep la c L N hk b ≤
      parts dep la c hk b L N (Refill.posteriorTail dep la c hk (Q) b L N e) +
        replayCharge dep la c hk mode n b e + (D (b+1) - D b) := by
  exact (betweenLoss_le_receiver dep la c L N hk b).trans (add_le_add
    ((Refill.parts_bounds dep la c hk (Q) b L N e).2.trans
      (add_le_add le_rfl (price_le_replay dep la c hk mode n b e))) le_rfl)

end SelectionCost

section LaterValues
variable (b : ℕ) (e : ℝ≥0)
local notation "F" => memory dep la c hk b
local notation "Y" => signal dep la c hk Pricing.ceiling b n
local notation "C" => estimate dep la c hk Pricing.ceiling n

/-- Leave the observed round, transition charges and available moves
unchanged. A later revision is allowed to depend on the whole draw. -/
def possible (p : UnifiedSpace H R) : Set ℝ :=
  if active dep la c hk b p then
    let u := retained dep la c (kn := kn) (view dep la c hk b p)
    revisions (Review.reviewAt dep la c hk b p) (M)
      (receiptGain (cfg) (tp) u.1 u.2 (closed dep la c b kn p) n)
  else {0}

private theorem possible_greatest (p : UnifiedSpace H R) :
    IsGreatest (possible dep la c hk n b p) ((Y) p) := by
  unfold possible signal
  split
  · exact ceiling_greatest _ _ _ (limit_nonneg dep c) (Review.hold_nonneg (tp))
  exact isGreatest_singleton

/-- Only the posterior expectation given the original sender memory
may be used to assign credit. This class includes both the immediate
and frozen forecasts repriced on actual receipts. -/
def fromReceipts (q : Refill.Estimate dep la c hk) : Prop :=
  ∃ f : UnifiedSpace H R → ℝ, Integrable f unifiedMeasure ∧
    (∀ᵐ p ∂unifiedMeasure, f p ∈ possible dep la c hk n b p) ∧
    q.read b =ᵐ[unifiedMeasure] fun p => max 0 (unifiedMeasure[f | (F)] p)

theorem estimate_fromReceipts : fromReceipts dep la c hk n b (Q) := by
  refine ⟨signal dep la c hk mode b n,(signal_mem dep la c hk mode b n).integrable (by norm_num),
    Eventually.of_forall fun p => ?_,read_eq dep la c hk mode n b⟩
  unfold signal possible
  split
  · exact mode.mem _ _ _ (limit_nonneg dep c) (Review.hold_nonneg (tp))
  exact Set.mem_singleton _

private theorem ceiling_nonneg (p : UnifiedSpace H R) : 0 ≤ (Y) p := by
  unfold signal
  split
  · exact le_max_left ..
  exact le_rfl

/-- No Jensen loss in this particular charge. The positive credit cap
already includes the option of assigning zero. -/
theorem ceiling_price :
    Refill.predicted dep la c hk (C) b e = replayCharge dep la c hk .ceiling n b e := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hn : 0 ≤ᵐ[unifiedMeasure] response dep la c hk .ceiling b n :=
    condExp_nonneg (Eventually.of_forall (ceiling_nonneg dep la c hk n b))
  rw [price_eq,replayCharge]
  unfold opportunity
  have he : (fun p => max 0 (response dep la c hk .ceiling b n p)) =ᵐ[unifiedMeasure]
      response dep la c hk .ceiling b n := hn.mono fun _ h => max_eq_right h
  rw [integral_congr_ae he,response,integral_condExp hu]
  simp_rw [max_eq_right (ceiling_nonneg dep la c hk n b _)]

private theorem largest_read {q : Refill.Estimate dep la c hk}
    (hq : fromReceipts dep la c hk n b q) : q.read b ≤ᵐ[unifiedMeasure] (C).read b := by
  obtain ⟨f,hf,hp,he⟩ := hq
  have h : f ≤ᵐ[unifiedMeasure] (Y) :=
    hp.mono fun p h => (possible_greatest dep la c hk n b p).2 h
  have hc := condExp_mono (m := F) hf
    ((signal_mem dep la c hk .ceiling b n).integrable (by norm_num)) h
  filter_upwards [he,hc,read_eq dep la c hk .ceiling n b] with p h₁ h₂ h₃
  rw [h₁,h₃]
  exact max_le_max le_rfl h₂

variable (L : ℝ≥0) (N : ℕ)

private theorem shortfall_le {q : Refill.Estimate dep la c hk}
    (hq : fromReceipts dep la c hk n b q) (π τ : Policy dep la c kn) :
    Refill.shortfall dep la c hk (C) b L N e π τ ≤
      Refill.shortfall dep la c hk q b L N e π τ := by
  let r := unifiedMeasure[difference dep la c L N π τ | (F)]
  have hi : Integrable r unifiedMeasure := integrable_condExp
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ le_rfl)
  refine integral_mono_ae (opportunity_integrable (hi.sub (Refill.scaled_integrable
    dep la c hk (C) b e))) (opportunity_integrable (hi.sub (Refill.scaled_integrable
    dep la c hk q b e))) ?_
  filter_upwards [largest_read dep la c hk n b hq] with p hp
  exact max_le_max le_rfl (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hp e.coe_nonneg))

/-- Smallest unexplained part of the actual timer menu, over all
posterior credits obtainable by revising later values. The charge for
this credit is still due. The other choices and receiver settlement
in betweenLoss remain unchanged. -/
theorem least_posteriorTail :
    IsLeast ((fun q => Refill.posteriorTail dep la c hk q b L N e) ''
      {q | fromReceipts dep la c hk n b q})
      (Refill.posteriorTail dep la c hk (C) b L N e) := by
  refine ⟨⟨(C),estimate_fromReceipts dep la c hk .ceiling n b,rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact iSup_mono fun τ => iSup_mono fun _ => iInf_mono fun π => iInf_mono fun _ =>
    shortfall_le dep la c hk n b e L N hq π τ

end LaterValues

section Deferral
variable (L : ℝ≥0) (N : ℕ) (e : ℝ≥0) (b k : ℕ)
local notation "V" => fullValue dep la c (kn := kn) L N
local notation "offers" => menu dep la c hk
local notation "ctrl" => live dep la c hk
local notation "diff" => difference dep la c L N

/-- Keeping the earlier command leaves every later menu policy
available. The entire policy must share the earlier prefix on all
worlds, even when the two timers occur at different physical times. -/
theorem later_fixed (h : b < k) {π : Policy dep la c kn} (hπ : (offers) k π) :
    fixed dep la c hk b π := by
  have hp := hπ.1.1.1
  exact before_fixed dep la c hk b
    ⟨fun p j hj => hp.1 p j (hj.trans ((handover_strict dep la c hk p).monotone h)),
      fun i hi => hp.2 i (hi.trans_le h)⟩

/-- Subtract the gain still available from waiting on the *same*
draw. The first term retains both signs until after averaging.
The second term prices only the excess over the receipt allocation. -/
def deferredPair (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let d := (diff) (ctrl) τ - (diff) (ctrl) π
  min (ENNReal.ofReal (∫ p, d p ∂unifiedMeasure))
    (ENNReal.ofReal (opportunity (d - (e : ℝ) • signal dep la c hk mode b n)))

theorem deferredPair_mem (π τ : Policy dep la c kn) :
    deferredPair dep la c hk mode n L N e b π τ ∈ Set.Icc
      (Refill.shortfall dep la c hk (Q) b L N e π τ)
      (price dep la c L N π.val - price dep la c L N τ.val) := by
  have he : (diff) (ctrl) τ - (diff) (ctrl) π = (diff) π τ := by
    funext p
    simp only [Pi.sub_apply,difference,sub_sub_sub_cancel_left]
  have hl := (Refill.shortfall_bounds dep la c hk (Q) b L N e π τ).1
  rw [price_sub] at hl
  unfold deferredPair
  rw [he,price_sub]
  exact ⟨le_min hl (shortfall_le_paired dep la c hk mode n b e L N π τ),min_le_left ..⟩

/-- Optimize the two policies only after integrating. Waiting may
also choose the live continuation with no intervention. -/
def deferred : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (offers) b τ, ⨅ π, ⨅ _ : (offers) k π,
    deferredPair dep la c hk mode n L N e b π τ

theorem deferred_mem (h : b < k) :
    deferred dep la c hk mode n L N e b k ∈ Set.Icc
      (Refill.posteriorTail dep la c hk (Q) b L N e)
      ((V) ((offers) k) - (V) ((offers) b)) := by
  constructor
  · refine iSup_mono fun τ => iSup_mono fun _ => le_iInf fun π => le_iInf fun hπ => ?_
    exact iInf_le_of_le π (iInf_le_of_le (later_fixed dep la c hk b k h hπ)
      (deferredPair_mem dep la c hk mode n L N e b π τ).1)
  unfold fullValue
  simp only [ENNReal.sub_iInf]
  refine iSup_mono fun τ => iSup_mono fun _ => ?_
  have ht : price dep la c L N τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  simp_rw [← iInf_sub_finite _ ht]
  exact iInf_mono fun π => iInf_mono fun _ =>
    (deferredPair_mem dep la c hk mode n L N e b π τ).2

/-- Allowing a later action costs at most the same comparison
against an unchanged controller on all draws. -/
theorem deferred_le_live :
    deferred dep la c hk mode n L N e b k ≤
      ⨆ τ, ⨆ _ : (offers) b τ, deferredPair dep la c hk mode n L N e b (ctrl) τ := by
  have h := fixed_menu dep la c hk k
    (before_fixed dep la c hk k (live_before dep la c hk (k+1)))
  exact iSup_mono fun _ => iSup_mono fun _ => iInf_le_of_le (ctrl) (iInf_le_of_le h le_rfl)

/-- A sequence of deferrals pays only once for an advantage that
survives several decisions. This works for every horizon and every
strictly increasing sequence of handover indices. -/
theorem deferred_sum (j : ℕ → ℕ) (hj : StrictMono j) (B : ℕ) :
    (V) ((offers) (j 0)) +
      ∑ i ∈ range B, deferred dep la c hk mode n L N e (j i) (j (i+1)) ≤
        (V) ((offers) (j B)) := by
  induction B with
  | zero => rw [sum_range_zero,add_zero]
  | succ B ih =>
    have h := hj (Nat.lt_succ_self B)
    have ho : (V) ((offers) (j B)) ≤ (V) ((offers) (j (B+1))) :=
      le_iInf fun π => le_iInf fun hp => iInf_le_of_le π
        (iInf_le_of_le (fixed_menu dep la c hk _ (later_fixed dep la c hk _ _ h hp)) le_rfl)
    rw [sum_range_succ,← add_assoc]
    exact (add_le_add ih (deferred_mem dep la c hk mode n L N e _ _ h).2).trans_eq
      (add_tsub_cancel_of_le ho)

/-- Replace the timer component by whole-policy replays against
later moves. All other decisions still enter betweenLoss. -/
theorem between_le_deferred (h : b < k) :
    let D := fun i => receiverDebit dep la c L N i (ctrl)
    betweenLoss dep la c L N hk b ≤
      parts dep la c hk b L N (deferred dep la c hk mode n L N e b k) +
        replayCharge dep la c hk mode n b e + (D (b+1) - D b) := by
  refine (between_le_receipts dep la c hk mode n b e L N).trans ?_
  have ht := (deferred_mem dep la c hk mode n L N e b k h).1
  exact add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (tsub_le_tsub (add_le_add ht le_rfl) le_rfl)) le_rfl) le_rfl) le_rfl

end Deferral

/-- Total charge at the same exposure used by the continuation
comparison. Prefixes with no commitment contribute zero. -/
def budget (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∑ b ∈ range B, replayCharge dep la c hk mode n b (exposure dep kn B α)

theorem budget_le (B : ℕ) (α : ℝ≥0) :
    budget dep la c hk mode n B α ≤ ENNReal.ofReal ((α : ℝ) * (M)) := by
  let e := exposure dep kn B α
  let f := fun b p => max 0 (signal dep la c hk mode b n p)
  have hf (b : ℕ) : Integrable (fun p => (e : ℝ) * f b p) unifiedMeasure :=
    (opportunity_integrable ((signal_mem dep la c hk mode b n).integrable (by norm_num))).const_mul _
  have hp (b : ℕ) (p : UnifiedSpace H R) : 0 ≤ (e : ℝ) * f b p :=
    mul_nonneg e.coe_nonneg (le_max_left ..)
  have hs (p : UnifiedSpace H R) := exposure_sum dep la c hk p B α
    (err := fun b => f b p) (limit_nonneg dep c) (fun b => (max_le (abs_nonneg _)
      (le_abs_self _)).trans (signal_bound dep la c hk mode b n p))
  have h := integral_mono (integrable_finsetSum (range B) fun b _ => hf b)
    (integrable_const ((α : ℝ) * (M))) hs
  rw [integral_const,probReal_univ,one_smul] at h
  have he := ENNReal.ofReal_le_ofReal h
  rw [integral_finsetSum _ (fun b _ => hf b),
    ENNReal.ofReal_sum_of_nonneg (fun b _ => integral_nonneg (hp b))] at he
  simp_rw [integral_const_mul] at he
  exact he

/-- Every horizon uses its own receiver and continuation settlement.
The receipt budget is uniformly bounded before taking either limit. -/
theorem excess_le_receipts {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun N => Refill.remaining dep la c hk (Q) l N α +
        budget dep la c hk mode n (handoversThrough (cfg) N) α) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  refine (excess_le_receiver_decisions dep la c hk hτ).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun l => add_le_add ?_ le_rfl)
  refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
  exact (Refill.residual_bounds dep la c hk (Q) l N α).2.trans
    (add_le_add le_rfl (sum_le_sum fun b _ => price_le_replay dep la c hk mode n b _))

end Unisono.Solutions.Tight.Bellman.Timer.Receipts
