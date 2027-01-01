-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.RunEstimate
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# A sufficient statistic for the whole-round buffer comparison

The two service masks can be dependent across blocks and speakers. Only
the conditional mean of the signed net service enters the ranking. This
removes the value of seeing future receipts from the charge in betweenLoss
while retaining the error against the two true continuations.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer.Receipts.Round

open MeasureTheory Filter Finset Selection
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

section Scalar

private theorem rank_eq (l u x z : ℝ) :
    serviceRank l u x z = if 0 < u then (if l < 0 then x + z else u) else 0 := by
  simp only [serviceRank,AlgScalar.lt,decide_eq_true_eq]
  rfl

/-- A width of at most m makes the review affine wherever both
rankings are possible. This includes arbitrary signed move prices. -/
private theorem clip_inactive {l u y m : ℝ} (hm : 0 ≤ m)
    (hy : y ∈ Set.Icc l u) (hw : u-l ≤ m)
    (hl : receiptSignal m l < 0) (hu : 0 < receiptSignal m u) :
    receiptSignal m y = y := by
  have lo : l < 0 := by
    by_contra! h
    exact (not_le.mpr hl) (le_trans (le_min hm h) (le_max_right ..))
  have hi : 0 < u := by
    by_contra! h
    exact (not_le.mpr hu) (max_le (neg_nonpos.mpr hm) ((min_le_right ..).trans h))
  change max (-m) (min m y) = y
  rw [min_eq_right (by linarith only [lo,hw,hy.2]),max_eq_right (by linarith only [hi,hw,hy.1])]

/-- The two extreme rankings cost nothing to predict. In the
remaining case charge only a service error that crosses the margin. -/
private theorem rank_loss {l u x y z : ℝ} (hy : y ∈ Set.Icc l u)
    (he : l < 0 → 0 < u → y = x + z) (f : ℝ) :
    max 0 y - (if 0 < serviceRank l u x f then y else 0) = serviceRegret l u x f z := by
  rw [rank_eq]
  simp only [serviceRegret,Bool.and_eq_true,AlgScalar.lt,decide_eq_true_eq,
    show (s0 : ℝ) = 0 from rfl]
  by_cases hu : 0 < u
  · by_cases hl : l < 0
    · simp only [hu,hl,↓reduceIte,and_self]
      rw [he hl hu]
      simp only [deliveryRegret,AlgScalar.lt,decide_eq_true_eq,show (s0 : ℝ) = 0 from rfl]
      change _ = max 0 ((if 0 < x + f then -(z-f) else z-f) - |x+f|)
      by_cases h : 0 < x + f
      · rw [ite_eq_left h,ite_eq_left h,← max_sub_sub_right,sub_self,max_comm,zero_sub]
        rw [abs_of_pos h]
        congr 1
        ring
      rw [ite_eq_right h,ite_eq_right h,sub_zero]
      rw [abs_of_nonpos (not_lt.mp h)]
      congr 1
      ring
    simp only [hu,hl,↓reduceIte,and_false,max_eq_right ((not_lt.mp hl).trans hy.1),sub_self]
  simp only [hu,↓reduceIte,false_and,lt_self_iff_false,
    max_eq_left (hy.2.trans (not_lt.mp hu)),sub_zero]

end Scalar

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate
local notation "U" => UnifiedSpace H R

section OneRound
variable (b n : ℕ)
local notation "F" => memory dep la c hk b
local notation "kept" => retained dep la c (kn := kn) ∘ view dep la c hk b
local notation "V" => Review.reviewAt dep la c hk b
local notation "Y" => signal dep la c hk Pricing.frozen b n
local notation "Q" => response dep la c hk Pricing.frozen b n
local notation "endLo" => endpoint dep la c hk Pricing.frozen b false
local notation "endHi" => endpoint dep la c hk Pricing.frozen b true

/-- The value of the same two commands if neither can use a block.
This can be computed before any future receipt. -/
def emptyGain (p : U) : ℝ :=
  let u := (kept) p
  receiptGain (cfg) (tp) u.1 u.2 (fun _ _ _ => true) n

def emptyReview (p : U) : ℝ :=
  if active dep la c hk b p then
    reviewSignal ((V) p) (M) (emptyGain dep la c hk b n p)
  else 0

/-- The forecast used in the timer gain, in net service units. -/
def forecast (p : U) : ℝ :=
  Refill.pricedGain dep la c (kn := kn) ((kept) p) - emptyGain dep la c hk b n p

/-- Service credited to the proposal minus that credited to the
issued command, including the price change on shared blocks. -/
def net (p : U) : ℝ :=
  let u := (kept) p
  serviceValue (cfg) (tp) u.1 u.2 (closed dep la c hk b p) n

def mean : U → ℝ := unifiedMeasure[net dep la c hk b n | (F)]

local notation "a₀" => emptyReview dep la c hk b n
local notation "S" => net dep la c hk b n
local notation "qₛ" => mean dep la c hk b n

private theorem empty_measurable : Measurable[(F)] (emptyGain dep la c hk b n) := by
  apply masked_gain dep la c hk b n le_rfl (fun _ _ _ _ => true)
  exact fun _ _ _ => by simp

theorem empty_observable : Measurable[(F)] (a₀) :=
  Measurable.ite (active_observable dep la c hk b)
    (measurable_price dep la c hk Pricing.frozen b le_rfl (empty_measurable dep la c hk b n))
    measurable_const

theorem forecast_observable : Measurable[(F)] (forecast dep la c hk b n) :=
  (posted_measurable dep la c hk b).sub (empty_measurable dep la c hk b n)

private theorem raw_range (p : U) :
    let u := (kept) p
    let endAt := receiptEndpoint (cfg) (tp) u.1 u.2
    let base := emptyGain dep la c hk b n p
    base ∈ Set.Icc (endAt false) (endAt true) ∧
      base + (S) p ∈ Set.Icc (endAt false) (endAt true) ∧
      endAt true - endAt false ≤ (M) := by
  intro u endAt base
  have hm : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have ha (r : Fin R) (i j : ℕ) (h : i ≤ j) (k : ℕ) :
      closed dep la c hk b p r j k → closed dep la c hk b p r i k := by
    simp only [closed,ite_eq_right_iff,Bool.false_eq_true,imp_false]
    exact mt (available_mono dep la c hk b p r k h)
  have hr := gain_range (cfg) (tp) u.1 u.2 _ n c.sync.coe_nonneg hm hk.maxLat_pos ha
  rw [gain_split _ _ _ _ _ _ c.sync.coe_nonneg] at hr
  exact ⟨(gain_range (cfg) (tp) u.1 u.2 (fun _ _ _ => true) n c.sync.coe_nonneg hm
    hk.maxLat_pos (fun _ _ _ _ _ h => h)).1,hr⟩

theorem net_bound (p : U) : |(S) p| ≤ (M) := by
  obtain ⟨⟨hl,hu⟩,⟨ha,hb⟩,hw⟩ := raw_range dep la c hk b n p
  exact abs_le.mpr ⟨by linarith only [hu,ha,hw],by linarith only [hl,hb,hw]⟩

theorem net_mem : MemLp (S) 2 unifiedMeasure := by
  have hm := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have he : (S) = fun p => receiptGain (cfg) (tp) ((kept) p).1 ((kept) p).2
      (closed dep la c hk b p) n - emptyGain dep la c hk b n p := by
    funext p
    rw [gain_split (cfg) (tp) _ _ _ _ c.sync.coe_nonneg,emptyGain,add_sub_cancel_left]
    rfl
  have hs : Measurable (S) := by
    rw [he]
    exact (gain_measurable dep la c hk b n).sub ((empty_measurable dep la c hk b n).mono hm le_rfl)
  exact MemLp.of_bound hs.aestronglyMeasurable (M) (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact net_bound dep la c hk b n p)

section Marginals

/-- false is the issued bin, true is the proposed bin. Both are
selected from sender memory before the round being scored. -/
def deadline (r : Fin R) (t : Bool) : U → ℕ :=
  if t then proposedBin dep la c hk b r else issuedBin dep la c hk b r

local notation "bin" => deadline dep la c hk b

private theorem deadline_observable (r : Fin R) (t : Bool) :
    Measurable[(F)] ((bin) r t) := by
  obtain ⟨hi,hj,_⟩ := tests_observable dep la c hk b r
  cases t
  · exact hi
  exact hj

def price (r : Fin R) (t : Bool) (p : U) : ℝ :=
  receiptPrice (cfg) (tp) ((kept) p).2.lastTarget ((bin) r t p)

/-- Actual eligibility requires both the network receipt and a qualifying
request. Neither is available to the sender at its decision. -/
def eligible (r : Fin R) (t : Bool) (k : ℕ) (p : U) : ℝ :=
  if available dep la c hk b p r ((bin) r t p) k then 1 else 0

local notation "x" => price dep la c hk b
local notation "okAt" => eligible dep la c hk b

/-- Fraction of eligible blocks in a round of arbitrary length. -/
def fraction (r : Fin R) (t : Bool) : U → ℝ :=
  (((max 1 n : ℕ) : ℝ)⁻¹) • ∑ k ∈ range n, (okAt) r t k

/-- Mean of the individual eligibility probabilities conditional on
the sender's own memory. No joint probability table is needed. -/
def marginal (r : Fin R) (t : Bool) : U → ℝ :=
  (((max 1 n : ℕ) : ℝ)⁻¹) • ∑ k ∈ range n, unifiedMeasure[(okAt) r t k | (F)]

/-- Turn any pair of service fractions per speaker into signed net service. -/
def credit (f : Fin R → Bool → U → ℝ) : U → ℝ :=
  (((max 1 R : ℕ) : ℝ)⁻¹) • ∑ r, ((x) r true * f r true - (x) r false * f r false)

local notation "actual" => fraction dep la c hk b n
local notation "prob" => marginal dep la c hk b n
local notation "bill" => credit dep la c hk b

private theorem eligible_integrable (r : Fin R) (t : Bool) (k : ℕ) :
    Integrable ((okAt) r t k) unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  let f := fun (p : U) j => if available dep la c hk b p r j k then (1:ℝ) else 0
  have hm : Measurable (Function.uncurry f) := measurable_from_prod_countable_left fun j =>
    Measurable.ite (available_measurable dep la c hk b r j k) measurable_const measurable_const
  have hb := (deadline_observable dep la c hk b r t).mono hu le_rfl
  refine (integrable_const (1 : ℝ)).mono'
    (hm.comp (measurable_id.prodMk hb)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  change ‖(okAt) r t k p‖ ≤ 1
  rw [Real.norm_eq_abs,eligible]
  split <;> norm_num

omit [DecidableEq H] [Fintype H] pop in
private theorem measurable_entry {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℕ → ℝ}
    (hf : ∀ j, Measurable fun p => f p j) {k : Ω → ℕ} (hm : Measurable k) :
    Measurable fun p => f p (k p) :=
  (show Measurable (Function.uncurry f) from measurable_from_prod_countable_left hf).comp
    (measurable_id.prodMk hm)

private theorem price_measurable (r : Fin R) (t : Bool) :
    Measurable[(F)] ((x) r t) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let f := fun (p : U) j => receiptPrice (cfg) (tp) ((kept) p).2.lastTarget j
  have hs : Measurable[(F)] (kept) := comap_measurable _
  refine @measurable_entry (U) (F) f ?_ _ (deadline_observable dep la c hk b r t)
  exact fun j => (measurable_const (a := forecastMissPrice (cfg) (tp))).mul
    ((measurable_timerEntry (cfg) (tp) r j).2.comp hs)

theorem price_bounds (r : Fin R) (t : Bool) (p : U) : (x) r t p ∈ Set.Icc 0 (M) := by
  have hm : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hx := missPriceShare_bounds (cfg) (tp) ((kept) p).2.lastTarget
    (gridPoint (max 1 kn.latGrid) kn.maxLat ((bin) r t p))
  exact ⟨mul_nonneg hm hx.1,mul_le_of_le_one_right hm hx.2⟩

private theorem projected_price (r : Fin R) (t : Bool) :
    Integrable ((x) r t * (actual) r t) unifiedMeasure ∧
    unifiedMeasure[(x) r t * (actual) r t | (F)] =ᵐ[unifiedMeasure] (x) r t * (prob) r t := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi (k : ℕ) (_ : k ∈ range n) := eligible_integrable dep la c hk b r t k
  let a := (((max 1 n : ℕ) : ℝ)⁻¹)
  have hf : Integrable ((actual) r t) unifiedMeasure :=
    (integrable_finsetSum' (range n) hi).smul a
  have hx := price_measurable dep la c hk b r t
  have hp : Integrable ((x) r t * (actual) r t) unifiedMeasure := by
    refine (hf.norm.const_mul (M)).mono'
      (((hx.mono hu le_rfl).aestronglyMeasurable).mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    obtain ⟨hl,hh⟩ := price_bounds dep la c hk b r t p
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  refine ⟨hp,(condExp_mul_of_stronglyMeasurable_left hx.stronglyMeasurable hp hf).trans ?_⟩
  have hs := condExp_smul (μ := unifiedMeasure) a (∑ k ∈ range n, (okAt) r t k) (F)
  filter_upwards [hs,condExp_finsetSum hi (F)] with p he h
  rw [Pi.mul_apply,Pi.mul_apply,fraction,he,Pi.smul_apply,h]
  rfl

omit [DecidableEq H] [Fintype H] pop in
private theorem changes_by_deadline (i j : ℕ → Bool) (v w : ℝ) (m : ℕ) :
    let d := receiptChanges v w i j m
    d.1 - d.2.1 + d.2.2 =
      w * (∑ k ∈ range m, if !j k then 1 else 0) - v * (∑ k ∈ range m, if !i k then 1 else 0) := by
  simp only [receiptChanges,scan_eq,Gap.optimum,Gap.occurrences,sSub,AlgScalar.sub,
    mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rcases Bool.eq_false_or_eq_true (i k) with h|h <;>
    rcases Bool.eq_false_or_eq_true (j k) with g|g <;> simp [h,g]

private theorem fraction_eq (r : Fin R) (t : Bool) (p : U) :
    (actual) r t p = (∑ k ∈ range n, if !closed dep la c hk b p r ((bin) r t p) k
      then 1 else 0) / ((max 1 n : ℕ) : ℝ) := by
  rw [fraction,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,Finset.sum_apply]
  congr 1
  apply sum_congr rfl
  intro k _
  unfold eligible closed
  split <;> rfl

/-- The three-way split into added, lost and shared service admits an
exact reduction to just two counts per speaker, even for correlated failures. -/
theorem net_eq : (S) = (bill) (actual) := by
  funext p
  rw [net,credit,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,Finset.sum_apply]
  dsimp only [serviceValue]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,fraction_eq,fraction_eq,← mul_div_assoc,
    ← mul_div_assoc,← sub_div]
  exact congrArg (· / ((max 1 n : ℕ) : ℝ)) (changes_by_deadline
    (closed dep la c hk b p r ((bin) r false p)) (closed dep la c hk b p r ((bin) r true p))
    ((x) r false p) ((x) r true p) n)

/-- This is the exact sufficient estimation target from the receiver.
Only marginal probabilities at the two sender-selected deadlines enter. -/
theorem mean_eq : (qₛ) =ᵐ[unifiedMeasure] (bill) (prob) := by
  let f := fun r => (x) r true * (actual) r true - (x) r false * (actual) r false
  let g := fun r => (x) r true * (prob) r true - (x) r false * (prob) r false
  have h := projected_price dep la c hk b n
  have hi (r : Fin R) (_ : r ∈ univ) : Integrable (f r) unifiedMeasure :=
    (h r true).1.sub (h r false).1
  have he (r : Fin R) : unifiedMeasure[f r | (F)] =ᵐ[unifiedMeasure] g r :=
    (condExp_sub (h r true).1 (h r false).1 (F)).trans ((h r true).2.sub (h r false).2)
  rw [mean,net_eq]
  let a := (((max 1 R : ℕ) : ℝ)⁻¹)
  filter_upwards [condExp_smul (μ := unifiedMeasure) a (∑ r, f r) (F),
    condExp_finsetSum hi (F),ae_all_iff.mpr he] with p hp hs ht
  change unifiedMeasure[a • ∑ r, f r | (F)] p = (a • ∑ r, g r) p
  rw [hp,Pi.smul_apply,Pi.smul_apply,hs,Finset.sum_apply,Finset.sum_apply]
  exact congrArg (a • ·) (sum_congr rfl fun r _ => ht r)

/-- Fraction of usable service implied by the actual timer table, including
the empirical counts, prior and admission terms. -/
def predicted (r : Fin R) (t : Bool) (p : U) : ℝ :=
  let u := (kept) p
  let row := speakerMissRisk (cfg) (tp) u.2.edges r (decisionStats (tp) u.1 u.2 r)
  1 - row.getD ((bin) r t p) 1

local notation "est" => predicted dep la c hk b

private theorem deadline_le (r : Fin R) (t : Bool) (p : U) :
    (bin) r t p ≤ max 1 kn.latGrid := by
  cases t <;> exact gridFloorIdx_bound (tp) _

private theorem full (p : U) (r : Fin R) (t : Bool) (hn : 0 < n) :
    blockPrice (cfg) (tp) ((kept) p).2 (fun _ _ _ => true) n r ((bin) r t p) = (x) r t p := by
  change receiptScan ((x) r t p) (fun _ => true) n / ((max 1 n : ℕ) : ℝ) = _
  rw [scan_eq,Gap.optimum,Gap.occurrences,max_eq_right hn]
  simp only [↓reduceIte,sum_const,card_range,nsmul_eq_mul,mul_one,
    mul_div_cancel_right₀ _ (show (n : ℝ) ≠ 0 from (Nat.cast_pos.mpr hn).ne')]

/-- The computed forecast has exactly the same linear price map as the
posterior. All timing, synchronization and motion costs outside the
service credit stay in the known empty comparison. -/
theorem forecast_eq (hn : 0 < n) :
    forecast dep la c hk b n = (bill) (est) := by
  funext p
  let u := (kept) p
  let row := fun r => speakerMissFactor (cfg) (tp) u.2.edges u.2.lastTarget r
    (decisionStats (tp) u.1 u.2 r)
  let d := fun r t => (M) * ((row r).getD ((bin) r t p) 1 - 1)
  have hg : Refill.pricedGain dep la c (kn := kn) u - fixedGain (cfg) (tp) u.1 u.2 =
      (∑ r, (d r false - d r true)) / ((max 1 R : ℕ) : ℝ) := by
    have h := timerGain_error (cfg) (tp) u.1 u.2 (timerProposal (cfg) (tp) u.1 u.2)
      (fun _ => []) c.sync.coe_nonneg
    simp only [List.getD_nil] at h
    exact h
  have hd (r : Fin R) (t : Bool) :
      d r t = (x) r t p * (1 - (est) r t p) - (M) := by
    unfold d row
    rw [speakerMissFactor_eq (cfg) (tp) _ _ _ _ (deadline_le dep la c hk b r t p)]
    let z := (speakerMissRisk (cfg) (tp) u.2.edges r
      (decisionStats (tp) u.1 u.2 r)).getD ((bin) r t p) 1
    let w := gridShare (cfg) (tp) u.2.lastTarget ((bin) r t p)
    change (M) * (z*w - 1) = (M)*w * (1 - (1-z)) - (M)
    ring
  rw [forecast,emptyGain,gain_eq _ _ _ _ _ _ c.sync.coe_nonneg,
    sub_add_eq_sub_sub,hg,← sub_div,← sum_sub_distrib,credit,Pi.smul_apply,
    smul_eq_mul,← div_eq_inv_mul,Finset.sum_apply]
  congr 1
  apply sum_congr rfl
  intro r _
  let y := blockPrice (cfg) (tp) u.2 (fun _ _ _ => true) n r
  change d r false - d r true - (y ((bin) r false p) - y ((bin) r true p)) =
    (x) r true p * (est) r true p - (x) r false p * (est) r false p
  unfold y u
  rw [hd,hd,full dep la c hk b n p r false hn,full dep la c hk b n p r true hn]
  ring

theorem credit_sub (f g : Fin R → Bool → U → ℝ) :
    (bill) (f-g) = (bill) f - (bill) g := by
  unfold credit
  rw [← smul_sub,← sum_sub_distrib]
  refine congrArg (_ • ·) (sum_congr rfl fun r _ => ?_)
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,mul_sub,mul_sub,sub_sub_sub_comm]

/-- Signed price of the difference between the timer's service table
and the marginal probabilities that matter for this choice. -/
def correctionValue : U → ℝ := (bill) ((prob) - (est))

theorem correction_eq (hn : 0 < n) :
    correctionValue dep la c hk b n =ᵐ[unifiedMeasure] (qₛ) - forecast dep la c hk b n := by
  rw [correctionValue,credit_sub,forecast_eq dep la c hk b n hn]
  exact (mean_eq dep la c hk b n).symm.sub EventuallyEq.rfl

end Marginals

private theorem empty_mem : MemLp (a₀) 2 unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  refine MemLp.of_bound ((empty_observable dep la c hk b n).mono hu le_rfl).aestronglyMeasurable
    (M) (Eventually.of_forall fun p => ?_)
  have hm : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  rw [Real.norm_eq_abs,emptyReview]
  split
  · exact abs_le.mpr ⟨le_max_left ..,max_le ((neg_nonpos.mpr hm).trans hm) (min_le_left ..)⟩
  rwa [abs_zero]

/-- Even if the frozen continuation is large, when either sign is possible
the entire range fits inside the clipping window. -/
theorem affine (p : U) (hl : (endLo) p < 0) (hu : 0 < (endHi) p) :
    (Y) p = (a₀) p + (S) p ∧
    (a₀) p + forecast dep la c hk b n p = Review.score dep la c hk b p := by
  by_cases ha : active dep la c hk b p
  · let t := ((V) p).survive * ((V) p).value
    let u := (kept) p
    let e := receiptEndpoint (cfg) (tp) u.1 u.2
    let base := emptyGain dep la c hk b n p
    have hm : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
    obtain ⟨h₁,h₂,hw⟩ := raw_range dep la c hk b n p
    simp only [endpoint,ha,↓reduceIte] at hl hu
    have raw {x : ℝ} (hx : x ∈ Set.Icc (e false) (e true)) :
        reviewSignal ((V) p) (M) x = x + t := by
      exact clip_inactive (l := e false + t) (u := e true + t) (y := x + t) hm
        ⟨add_le_add hx.1 le_rfl,add_le_add hx.2 le_rfl⟩
        (by rw [add_sub_add_right_eq_sub]; exact hw) hl hu
    have he : (a₀) p = base + t := by
      rw [emptyReview,ite_eq_left ha]
      exact raw h₁
    rw [he]
    constructor
    · simp only [signal_split,ha,↓reduceIte]
      change reviewSignal ((V) p) (M) (base + (S) p) = base + t + (S) p
      exact (raw h₂).trans (add_right_comm ..)
    rw [Review.score,ite_eq_left ha]
    let g := Refill.pricedGain dep la c (kn := kn) u
    change base + t + (g-base) = g + t
    abel
  simp only [endpoint,ha,↓reduceIte,lt_self_iff_false] at hl

/-- Sender conditioning preserves the affine formula on the observable
set where a delivery forecast can matter. -/
theorem posterior :
    ∀ᵐ p ∂unifiedMeasure, (endLo) p < 0 → 0 < (endHi) p → (Q) p = (a₀) p + (qₛ) p := by
  let s := {p : U | (endLo) p < 0 ∧ 0 < (endHi) p}
  have hs : MeasurableSet[(F)] s := (measurableSet_lt
    (endpoint_observable dep la c hk .frozen b false) measurable_const).inter
    (measurableSet_lt measurable_const (endpoint_observable dep la c hk .frozen b true))
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hy := (signal_mem dep la c hk .frozen b n).integrable (by norm_num)
  have ha := (empty_mem dep la c hk b n).integrable (by norm_num)
  have hz := (net_mem dep la c hk b n).integrable (by norm_num)
  have he : s.indicator (Y) = s.indicator ((a₀) + (S)) :=
    Set.indicator_congr fun p hp => (affine dep la c hk b n p hp.1 hp.2).1
  have h₁ := condExp_indicator hy hs
  rw [he] at h₁
  have h₂ := condExp_add ha hz (F)
  rw [condExp_of_stronglyMeasurable hu
    (empty_observable dep la c hk b n).stronglyMeasurable ha] at h₂
  filter_upwards [h₁.symm.trans (condExp_indicator (ha.add hz) hs),h₂] with p hp hq hl hh
  have h : p ∈ s := ⟨hl,hh⟩
  rw [Set.indicator_of_mem h,Set.indicator_of_mem h,hq,Pi.add_apply] at hp
  exact hp

/-- Binary ranking of the two commands from an estimated service change.
A forecast at the threshold keeps the issued command. -/
def rank (f : U → ℝ) (p : U) : ℝ :=
  serviceRank ((endLo) p) ((endHi) p) ((a₀) p) (f p)

def cost (f z : U → ℝ) (p : U) : ℝ :=
  serviceRegret ((endLo) p) ((endHi) p) ((a₀) p) (f p) (z p)

local notation "pick" => rank dep la c hk b n
local notation "loss" => cost dep la c hk b n

/-- On a round where future delivery might change the decision, the
ranking from the timer's implied service is exactly its frozen review. -/
theorem forecast_rank (p : U) (hl : (endLo) p < 0) (hu : 0 < (endHi) p) :
    (pick) (forecast dep la c hk b n) p = Review.score dep la c hk b p := by
  rw [rank,rank_eq,ite_eq_left hu,ite_eq_left hl]
  exact (affine dep la c hk b n p hl hu).2

theorem rank_observable {f : U → ℝ} (hf : Measurable[(F)] f) : Measurable[(F)] ((pick) f) := by
  unfold rank
  simp only [rank_eq]
  have he := endpoint_observable dep la c hk .frozen b
  exact Measurable.ite (measurableSet_lt measurable_const (he true))
    (Measurable.ite (measurableSet_lt (he false) measurable_const)
      ((empty_observable dep la c hk b n).add hf) (he true)) measurable_const

/-- The replay test in the evaluator charges the exact lost frozen gain
if one could see which requests become eligible. -/
theorem replay_cost (f : U → ℝ) (p : U) :
    wrongSign (Y) ((pick) f) p = (loss) f (S) p := by
  rw [error_eq]
  exact rank_loss (signal_range dep la c hk .frozen b n p).1
    (fun hl hu => (affine dep la c hk b n p hl hu).1) (f p)

/-- The same kernel prices the genuine estimation error when the target
is the conditional mean, instead of the realized future service. -/
theorem posterior_cost (f : U → ℝ) :
    wrongSign (Q) ((pick) f) =ᵐ[unifiedMeasure] (loss) f (qₛ) := by
  filter_upwards [response_range dep la c hk .frozen b n,posterior dep la c hk b n]
    with p hp he
  rw [error_eq]
  exact rank_loss hp he (f p)


/-- Using the known endpoint signs weakly improves the raw frozen review
on every eligible replay. It agrees with that review when both signs are
possible. This compares rankings of the very same commands. -/
private theorem guard_le (z : U → ℝ) (p : U)
    (hz : z p ∈ Set.Icc ((endLo) p) ((endHi) p)) :
    wrongSign z ((pick) (forecast dep la c hk b n)) p ≤ wrongSign z (Review.score dep la c hk b) p := by
  have hp : 0 ≤ wrongSign z (Review.score dep la c hk b) p := by
    unfold wrongSign
    split
    · exact le_rfl
    exact abs_nonneg _
  by_cases h : (endLo) p < 0 ∧ 0 < (endHi) p
  · simp only [wrongSign,forecast_rank dep la c hk b n p h.1 h.2,le_refl]
  refine le_trans (le_of_eq ?_) hp
  rw [error_eq]
  change max 0 (z p) - (if 0 < (pick) (forecast dep la c hk b n) p then z p else 0) = 0
  rw [rank,rank_eq]
  by_cases hu : 0 < (endHi) p
  · have hl : ¬(endLo) p < 0 := fun hn => h ⟨hn,hu⟩
    simp only [hu,hl,↓reduceIte,max_eq_right ((not_lt.mp hl).trans hz.1),sub_self]
  simp only [hu,↓reduceIte,lt_self_iff_false,max_eq_left (hz.2.trans (not_lt.mp hu)),sub_zero]

/-- The sign guard weakly reduces regret both pointwise in hindsight and
in the genuine posterior comparison in the Bellman charge. -/
theorem guarded_regret :
    (∀ p, (loss) (forecast dep la c hk b n) (S) p ≤ wrongSign (Y) (Review.score dep la c hk b) p) ∧
    (∀ᵐ p ∂unifiedMeasure, (loss) (forecast dep la c hk b n) (qₛ) p ≤
        wrongSign (Q) (Review.score dep la c hk b) p) := by
  constructor
  · intro p
    rw [← replay_cost]
    exact guard_le dep la c hk b n (Y) p (signal_range dep la c hk .frozen b n p).1
  filter_upwards [posterior_cost dep la c hk b n (forecast dep la c hk b n),
    response_range dep la c hk .frozen b n] with p he hp
  rw [← he]
  exact guard_le dep la c hk b n (Q) p hp

/-- Errors smaller than the posted margin cannot change the decision.
The exact charge can be smaller still when the error favours that sign. -/
theorem cost_margin (f z : U → ℝ) (p : U) :
    (loss) f z p ∈ Set.Icc 0 (max 0 (|z p - f p| - |(a₀) p + f p|)) := by
  unfold cost serviceRegret
  split
  · unfold deliveryRegret
    refine ⟨le_max_left ..,max_le_max le_rfl (sub_le_sub ?_ le_rfl)⟩
    split
    · exact neg_le_abs _
    exact le_abs_self _
  exact ⟨le_rfl,le_max_left ..⟩

/-- The service-estimation part of the charge uses exactly the same price
map on the timer table and on the two marginal eligibility forecasts. -/
theorem estimation_eq (hn : 0 < n) :
    let table := predicted dep la c hk b
    let q := marginal dep la c hk b n
    let value := credit dep la c hk b
    wrongSign (Q) ((pick) (forecast dep la c hk b n)) =ᵐ[unifiedMeasure]
      (loss) (value table) (value q) := by
  intro table q value
  refine (posterior_cost dep la c hk b n _).trans ?_
  rw [forecast_eq dep la c hk b n hn]
  filter_upwards [mean_eq dep la c hk b n] with p hp
  unfold cost
  rw [hp]

/-- An upper bound valid for any service estimator. Uniformly in the
horizon it costs at most one nominal miss price times exposure. -/
theorem cost_bound (f : U → ℝ) :
    ∀ᵐ p ∂unifiedMeasure, (loss) f (qₛ) p ≤ if active dep la c hk b p then (M) else 0 := by
  filter_upwards [posterior_cost dep la c hk b n f,response_range dep la c hk .frozen b n]
    with p hp h
  have hl := (abs_le.mp (endpoint_bound dep la c hk .frozen b false p)).1
  have hu := (abs_le.mp (endpoint_bound dep la c hk .frozen b true p)).2
  have hx := abs_le.mpr ⟨hl.trans h.1,h.2.trans hu⟩
  rw [← hp,wrongSign]
  split
  · exact (abs_nonneg _).trans hx
  exact hx

/-- Concrete error bound for the implemented table. Keep the signs
across speakers and commands before comparing with the review margin. -/
theorem estimation_bound (hn : 0 < n) :
    ∀ᵐ p ∂unifiedMeasure, (loss) (forecast dep la c hk b n) (qₛ) p ≤
      min (if active dep la c hk b p then (M) else 0)
        (max 0 (|correctionValue dep la c hk b n p| - |Review.score dep la c hk b p|)) := by
  filter_upwards [cost_bound dep la c hk b n (forecast dep la c hk b n),
    correction_eq dep la c hk b n hn] with p hb he
  refine le_min hb ?_
  by_cases h : (endLo) p < 0 ∧ 0 < (endHi) p
  · rw [he,Pi.sub_apply,← (affine dep la c hk b n p h.1 h.2).2]
    exact (cost_margin dep la c hk b n _ _ p).2
  have h' : ¬(0 < (endHi) p ∧ (endLo) p < 0) := mt And.symm h
  simp only [cost,serviceRegret,AlgScalar.lt,Bool.and_eq_true,decide_eq_true_eq,
    show (s0 : ℝ) = 0 from rfl,h',↓reduceIte]
  exact le_max_left ..

/-- Expected gain of the best sender-memory sign, expressed using any
observable service forecast and its exact cost against the posterior. -/
theorem price_formula {f : U → ℝ} (hf : Measurable[(F)] f) :
    opportunity (Q) = (∫ p in prefer ((pick) f), (Y) p ∂unifiedMeasure) +
      ∫ p, (loss) f (qₛ) p ∂unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hy := (signal_mem dep la c hk .frozen b n).integrable (by norm_num)
  exact sub_eq_iff_eq_add'.mp ((selection_error hu hy
    (rank_observable dep la c hk b n hf).stronglyMeasurable).trans
    (integral_congr_ae (posterior_cost dep la c hk b n f)))

/-- The conditional mean of one signed quantity suffices among *all*
measurable choices between these commands with frozen continuation.
This does not optimize the menu or the continuation. -/
theorem best_rank :
    (∫ p in prefer ((pick) (qₛ)), (Y) p ∂unifiedMeasure) = opportunity (Q) ∧
    ∀ A, MeasurableSet[(F)] A → (∫ p in A, (Y) p ∂unifiedMeasure) ≤ opportunity (Q) := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hy := (signal_mem dep la c hk .frozen b n).integrable (by norm_num)
  refine ⟨?_,(best_selection hu hy).2⟩
  have hz (p : U) : (loss) (qₛ) (qₛ) p = 0 := by
    have h := cost_margin dep la c hk b n (qₛ) (qₛ) p
    rw [sub_self,abs_zero,zero_sub,max_eq_left (neg_nonpos.mpr (abs_nonneg _))] at h
    exact le_antisymm h.2 h.1
  have he := price_formula dep la c hk b n (f := qₛ) stronglyMeasurable_condExp.measurable
  simp only [hz,integral_zero,add_zero] at he
  exact he.symm

/-- Seeing the requests in advance would let one recover exactly the
replay regret of any sender ranking. -/
theorem replay_split (f : U → ℝ) (hf : Measurable[(F)] f) :
    opportunity (Y) = (∫ p in prefer ((pick) f), (Y) p ∂unifiedMeasure) +
      ∫ p, (loss) f (S) p ∂unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hy := (signal_mem dep la c hk .frozen b n).integrable (by norm_num)
  have ha := hu _ (prefer_measurable (rank_observable dep la c hk b n hf).stronglyMeasurable)
  simp_rw [← replay_cost,error_eq]
  rw [integral_sub (opportunity_integrable hy) (hy.indicator ha),integral_indicator ha,
    add_sub_cancel]
  rfl

theorem hindsight_eq :
    opportunity (Y) = opportunity (Q) + ∫ p, (loss) (qₛ) (S) p ∂unifiedMeasure := by
  rw [replay_split dep la c hk b n (qₛ) stronglyMeasurable_condExp.measurable,
    (best_rank dep la c hk b n).1]

/-- Disagreement with hindsight consists of estimation error plus
the same irreducible cost for every observable predictor. -/
theorem regret_split {f : U → ℝ} (hf : Measurable[(F)] f) :
    (∫ p, (loss) f (S) p ∂unifiedMeasure) =
      (∫ p, (loss) f (qₛ) p ∂unifiedMeasure) + ∫ p, (loss) (qₛ) (S) p ∂unifiedMeasure := by
  have h := hindsight_eq dep la c hk b n
  rw [replay_split dep la c hk b n f hf,price_formula dep la c hk b n hf,add_assoc] at h
  exact add_left_cancel h

local notation "postedNet" => forecast dep la c hk b n
local notation "plan" => estimate dep la c hk Pricing.frozen n

/-- The first expectation is signed. A harmful proposed switch must
cancel its share of the regret before scaling the positive opportunity. -/
def charge (e : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((e : ℝ) * ((∫ p in prefer ((pick) (postedNet)), (Y) p ∂unifiedMeasure) +
    ∫ p, (loss) (postedNet) (qₛ) p ∂unifiedMeasure))

def future (e : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((e : ℝ) * ∫ p, (loss) (qₛ) (S) p ∂unifiedMeasure)

theorem charge_eq (e : ℝ≥0) :
    charge dep la c hk b n e = Refill.predicted dep la c hk (plan) b e := by
  rw [charge,← price_formula dep la c hk b n (forecast_observable dep la c hk b n),price_eq]

theorem replay_eq (e : ℝ≥0) :
    replayCharge dep la c hk .frozen n b e =
      charge dep la c hk b n e + future dep la c hk b n e := by
  rw [replayCharge,hindsight_eq,charge_eq,price_eq,mul_add]
  exact ENNReal.ofReal_add
    (mul_nonneg e.coe_nonneg (integral_nonneg fun _ => le_max_left ..))
    (mul_nonneg e.coe_nonneg (integral_nonneg fun p => (cost_margin dep la c hk b n (qₛ) (S) p).1))

/-- Replace the receipt term in the actual handover inequality without
charging for the ability to choose with knowledge of the future. -/
theorem between_le_service (e L : ℝ≥0) (N : ℕ) :
    let D := fun i => receiverDebit dep la c L N i (live dep la c hk)
    betweenLoss dep la c L N hk b ≤
      parts dep la c hk b L N (Refill.posteriorTail dep la c hk (plan) b L N e) +
        charge dep la c hk b n e + (D (b+1) - D b) := by
  rw [charge_eq]
  exact (betweenLoss_le_receiver dep la c L N hk b).trans
    (add_le_add (Refill.parts_bounds dep la c hk (plan) b L N e).2 le_rfl)

end OneRound


variable (n : ℕ)
local notation "plan" => estimate dep la c hk Pricing.frozen n

/-- No independence or stationarity across decisions is needed. The
same conull set handles every horizon and exposure multiplier. -/
theorem cost_sum (f : ℕ → U → ℝ) :
    ∀ᵐ p ∂unifiedMeasure, ∀ (B : ℕ) (α : ℝ≥0),
      (∑ j ∈ range B, (exposure dep kn B α : ℝ) *
        cost dep la c hk j n (f j) (mean dep la c hk j n) p) ≤ (α : ℝ) * (M) := by
  filter_upwards [ae_all_iff.mpr fun j => cost_bound dep la c hk j n (f j)] with p h B α
  exact exposure_sum dep la c hk p B α (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) h

def serviceBudget (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∑ j ∈ range B, charge dep la c hk j n (exposure dep kn B α)

def futureBudget (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∑ j ∈ range B, future dep la c hk j n (exposure dep kn B α)

/-- The same continuation remainder is used on both sides of the
improvement. No part of the omitted future information moves into it. -/
theorem budget_split (B : ℕ) (α : ℝ≥0) :
    budget dep la c hk .frozen n B α =
      serviceBudget dep la c hk n B α + futureBudget dep la c hk n B α := by
  simp only [budget,replay_eq,serviceBudget,futureBudget,sum_add_distrib]

/-- Uniform in both the number of commitments and round length. Only the
first charge is needed in the comparison with the sender-memory oracle. -/
theorem budget_bounds (B : ℕ) (α : ℝ≥0) :
    serviceBudget dep la c hk n B α ≤ ENNReal.ofReal ((α : ℝ) * (M)) ∧
    futureBudget dep la c hk n B α ≤ ENNReal.ofReal ((α : ℝ) * ((M)/4)) := by
  have hs := budget_le dep la c hk .frozen n B α
  have hp := budget_le_projected dep la c hk .frozen n B α
  rw [budget_split] at hs hp
  have hu := le_trans le_self_add hs
  refine ⟨hu, (ENNReal.add_le_add_iff_left
    ((lt_of_le_of_lt hu ENNReal.ofReal_lt_top).ne)).mp ?_⟩
  simpa only [serviceBudget,charge_eq] using hp

/-- Full-prior comparison with the actual implemented policy. The
two-command test uses signed expected service, with the remaining menu,
receiver, continuation and motion costs still explicit. -/
theorem excess_le_service {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun N => Refill.remaining dep la c hk (plan) l N α +
        serviceBudget dep la c hk n (handoversThrough (cfg) N) α) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  refine (excess_le_receiver_decisions dep la c hk hτ).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun l => add_le_add ?_ le_rfl)
  refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
  simp only [serviceBudget,charge_eq]
  exact (Refill.residual_bounds dep la c hk (plan) l N α).2

end Unisono.Solutions.Tight.Bellman.Timer.Receipts.Round
