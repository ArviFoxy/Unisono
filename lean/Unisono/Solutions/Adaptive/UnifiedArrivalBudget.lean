-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedArrivalFloor
public import Unisono.Spec.Models.ProofPriorReal

/-!
# Searching the interruption budget

Fix the physical deadlines, shares and price caps produced by the
offline scan on each path. The grid keeps at least G/(G+1) of the
floor obtainable by varying the budget continuously for these offers.
Searching the cumulative loads removes this grid loss. After selecting
a budget the cap can be ranked again on the purchased offers. At a
common crossing each speaker may also buy its own intervals. Only
one price is earned per frame. The largest purchase sets the common
cap while each speaker pays its own price for interruption coverage.
All comparisons use the whole unified measure. Errors in choosing
the offers and in numerical integration remain separate.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Arrival
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open MeasureTheory Finset Filter
open scoped ENNReal Classical

/-- Prices for one reverse scan. Zero shares are always allowed. -/
structure DeadlineOffers (c : Weights) (u : ℝ) where
  cap : ℝ
  nonneg : 0 ≤ cap
  feasible : 0 ≤ advanceBudgetAfterHoles (holeLoss c u) c.missed cap
  plan : AdvancePlan (advanceBudgetAfterHoles (holeLoss c u) c.missed cap)
  /-- Budget used for the final rank calculation. An inadmissible
  choice gives no credit. No optimality hypothesis is required. -/
  purchase : ℝ := 0

def gridFactor (g : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + 1 / (↑(max 1 g) : ℝ))

private theorem one_le_gridFactor (g : ℕ) : 1 ≤ gridFactor g :=
  ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right (by positivity))

/-- The descending order statistic at zero-based rank ⌊deficit⌋,
clipped to the available price. Counting strictly more than the
deficit selects the lower endpoint when the rank is integral. -/
def rankCut (B : Finset ℕ) (price : ℕ → ℝ) (limit deficit : ℝ) : ℝ :=
  if deficit ≤ 0 then limit else
    (insert 0 ((B.image fun n => min limit (price n)).filter fun z =>
      deficit < ((B.filter fun n => z ≤ price n).card : ℝ))).max' (insert_nonempty ..)

/-- Both one-sided rank tests hold, including ties and zero prices.
If too many frames still pay strictly more, the cheapest of those
frames would itself supply a larger feasible cut. -/
theorem rankCut_spec (B : Finset ℕ) (price : ℕ → ℝ) {limit : ℝ} (hl : 0 ≤ limit)
    (deficit : ℝ) :
    let z := rankCut B price limit deficit
    0 ≤ z ∧ z ≤ limit ∧
      (z = limit ∨ ((B.filter fun n => z < price n).card : ℝ) ≤ deficit) ∧
      (z = 0 ∨ deficit ≤ ((B.filter fun n => z ≤ price n).card : ℝ)) := by
  unfold rankCut
  split
  next hd => exact ⟨hl, le_rfl, Or.inl rfl, Or.inr (hd.trans (Nat.cast_nonneg _))⟩
  next hd =>
    let S := insert 0 ((B.image fun n => min limit (price n)).filter fun z =>
      deficit < ((B.filter fun n => z ≤ price n).card : ℝ))
    have hs : S.Nonempty := insert_nonempty ..
    let z := S.max' hs
    have hm : z ∈ S := max'_mem S hs
    have hu : z ≤ limit := by
      rcases mem_insert.mp hm with h | h
      · exact h.le.trans hl
      obtain ⟨n,_,he⟩ := mem_image.mp (mem_filter.mp h).1
      exact he.ge.trans (min_le_left ..)
    refine ⟨le_max' S 0 (mem_insert_self ..), hu, ?_, ?_⟩
    · refine or_iff_not_imp_left.mpr fun hne => le_of_not_gt fun hmany => ?_
      let A := (B.filter fun n => z < price n).image price
      have ha : A.Nonempty := (card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
        ((not_le.mp hd).trans hmany))).image _
      let y := A.min' ha
      obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem A ha)
      have hzy : z < y := (mem_filter.mp hi).2.trans_le he.le
      have hc : ((B.filter fun n => z < price n).card : ℝ) ≤
          ((B.filter fun n => min limit y ≤ price n).card : ℝ) := by
        refine Nat.cast_le.mpr (card_le_card fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, ?_⟩)
        exact (min_le_right ..).trans (min'_le A _ (mem_image_of_mem _ hn))
      have hmem : min limit y ∈ S := mem_insert_of_mem (mem_filter.mpr
        ⟨mem_image.mpr ⟨i, (mem_filter.mp hi).1, congrArg (min limit) he⟩, hmany.trans_le hc⟩)
      exact (not_lt_of_ge (le_max' S _ hmem)) (lt_min (hu.lt_of_ne hne) hzy)
    · exact (mem_insert.mp hm).imp_right fun h => (mem_filter.mp h).2.le

theorem cappedFloor_eq_rankCut (B : Finset ℕ) (price : ℕ → ℝ) (fixed deficit : ℝ)
    {unitLoss cost : ℝ} (hp : 0 < unitLoss) (hc : 0 ≤ cost) :
    let z := rankCut B price (cost / unitLoss) deficit
    cappedFloor B price unitLoss cost fixed deficit =
      ENNReal.ofReal (fixed + max 0 ((∑ n ∈ B, min z (price n)) - z * deficit)) := by
  obtain ⟨hz,hu,hr,hl⟩ := rankCut_spec B price (div_nonneg hc hp.le) deficit
  exact cappedFloor_eq_of_rank B price fixed hp hz ((le_div_iff₀ hp).mp hu) hr hl

namespace DeadlineOffers

variable {c : Weights} {u : ℝ} (o : DeadlineOffers c u)
  (B : Finset ℕ) (base offer : ℕ → ℝ) (forced early deficit : ℝ)

/-- Budget points include zero. No grid means all affordable budgets. -/
def allowed (grid : Option ℕ) (v : ℝ) : Prop :=
  let b := advanceBudgetAfterHoles (holeLoss c u) c.missed o.cap
  0 ≤ v ∧ v ≤ b ∧ ∀ g, grid = some g → ∃ i ≤ max 1 g, v = advanceBudgetAt b g i

def value (v : ℝ) : ℝ :=
  cappedAdvanceValue c.missed forced early deficit o.cap v
    (o.plan.receipts B base offer o.cap v)

def best (grid : Option ℕ) : ℝ≥0∞ :=
  ⨆ v : {x // o.allowed grid x}, ENNReal.ofReal (o.value B base offer forced early deficit v.val)

private theorem best_mono (grid : Option ℕ) :
    o.best B base offer forced early deficit grid ≤ o.best B base offer forced early deficit none := by
  refine iSup_le fun v => le_iSup_of_le ⟨v.val,v.property.1,v.property.2.1,?_⟩ le_rfl
  intro _ h
  contradiction

private theorem zero_le_best (grid : Option ℕ) :
    ENNReal.ofReal (c.missed * forced) ≤ o.best B base offer forced early deficit grid := by
  have h0 : o.allowed grid 0 := by
    refine ⟨le_rfl,o.feasible,fun g _ => ⟨0, Nat.zero_le _, ?_⟩⟩
    change 0 = advanceBudgetAfterHoles (holeLoss c u) c.missed o.cap * (↑(0:ℕ) / (↑(max 1 g) : ℝ))
    rw [Nat.cast_zero,zero_div,mul_zero]
  refine le_iSup_of_le ⟨0,h0⟩ (ENNReal.ofReal_le_ofReal ?_)
  change (c.missed : ℝ) * forced ≤ ((c.missed : ℝ)-0)*forced + 0*early +
    max 0 (o.plan.receipts B base offer o.cap 0 - o.cap*deficit)
  rw [sub_zero,zero_mul,add_zero]
  exact le_add_of_nonneg_right (le_max_left ..)

private theorem best_grid (hu : u < 1) (he : 0 ≤ early) (hf : early ≤ forced) (g : ℕ) :
    o.best B base offer forced early deficit none ≤
      gridFactor g * o.best B base offer forced early deficit (some g) := by
  let b := advanceBudgetAfterHoles (holeLoss c u) c.missed o.cap
  let D := o.best B base offer forced early deficit (some g)
  let ratio := 1 / (↑(max 1 g) : ℝ)
  have hr : 0 ≤ ratio := by unfold ratio; positivity
  have hcost : b ≤ c.missed := by
    exact sub_le_self _ (mul_nonneg o.nonneg (holeLoss_pos c hu).le)
  have width : (forced-early) * advanceBudgetAt b g 1 ≤ ratio * (c.missed * forced) := by
    change (forced-early) * (b * (↑(1:ℕ) / (↑(max 1 g) : ℝ))) ≤ _
    rw [Nat.cast_one]
    have hmul := mul_le_mul (sub_le_self forced he) hcost o.feasible (he.trans hf)
    exact le_trans (le_of_eq (mul_assoc _ _ _).symm)
      ((mul_le_mul_of_nonneg_right hmul hr).trans_eq (by ring))
  refine iSup_le fun v => ?_
  obtain ⟨i,hi,hv,hb,hw⟩ := o.plan.grid_loss B base offer c.missed forced early deficit
    o.cap hf g v.property.1 v.property.2.1
  let x := advanceBudgetAt b g i
  have hx : o.allowed (some g) x := by
    refine ⟨v.property.1.trans hv,hb,fun p h => ?_⟩
    cases h
    exact ⟨i, hi, rfl⟩
  have hle : ENNReal.ofReal (o.value B base offer forced early deficit x) ≤ D :=
    le_iSup_of_le ⟨x,hx⟩ le_rfl
  change _ ≤ ENNReal.ofReal (1+ratio) * D
  rw [ENNReal.ofReal_add zero_le_one hr, ENNReal.ofReal_one, add_mul, one_mul]
  refine (ENNReal.ofReal_le_ofReal hw).trans (ENNReal.ofReal_add_le.trans (add_le_add hle ?_))
  refine (ENNReal.ofReal_le_ofReal width).trans ?_
  rw [ENNReal.ofReal_mul hr]
  exact mul_le_mul_right (o.zero_le_best B base offer forced early deficit (some g)) _

/-- Between two budgets the receipts can only grow, while the
guaranteed payment for forced outputs can only fall. This is the
upper bound used to skip a whole cell of the search. -/
theorem cell_upper (hf : early ≤ forced) {a v b : ℝ} (ha : a ≤ v) (hb : v ≤ b) :
    o.value B base offer forced early deficit v ≤
      cappedAdvanceValue (c.missed : ℝ) forced early deficit o.cap a
        (o.plan.receipts B base offer o.cap b) := by
  refine add_le_add ?_ (max_le_max le_rfl (sub_le_sub
    (o.plan.receipts_mono B base offer o.cap hb) le_rfl))
  change ((c.missed : ℝ) - v) * forced + v * early ≤ (c.missed - a) * forced + a * early
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hf)]

/-- The only budgets at which the affordable set can grow. -/
def thresholds : Finset ℝ :=
  insert 0 ((B.image o.plan.load).filter (o.allowed none))

private theorem threshold_allowed {v : ℝ} (hv : v ∈ o.thresholds B) : o.allowed none v := by
  rcases mem_insert.mp hv with rfl | hv
  · exact ⟨le_rfl, o.feasible, fun _ h => nomatch h⟩
  exact (mem_filter.mp hv).2

private theorem affordable_threshold {v : ℝ} (hv : o.allowed none v) :
    ∃ a ∈ o.thresholds B, a ≤ v ∧
      o.plan.receipts B base offer o.cap v = o.plan.receipts B base offer o.cap a := by
  let S := (o.thresholds B).filter (· ≤ v)
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_insert_self .., hv.1⟩⟩
  obtain ⟨hm,ha⟩ := mem_filter.mp (max'_mem S hS)
  refine ⟨S.max' hS, hm, ha, ?_⟩
  unfold AdvancePlan.receipts
  refine sum_congr rfl fun n hn => ?_
  have he : o.plan.load n ≤ v ↔ o.plan.load n ≤ S.max' hS := by
    refine ⟨fun h => le_max' S _ (mem_filter.mpr ⟨mem_insert_of_mem ?_, h⟩), fun h => h.trans ha⟩
    have h0 : 0 ≤ o.plan.load n := sum_nonneg (fun i _ => o.plan.nonneg i)
    exact mem_filter.mpr ⟨mem_image_of_mem _ hn, h0, h.trans hv.2.1, fun _ he => nomatch he⟩
  simp only [he]

def thresholdBest : ℝ≥0∞ :=
  (o.thresholds B).sup fun v => ENNReal.ofReal (o.value B base offer forced early deficit v)

/-- Exact finite maximization at the original cap. Rounding a budget
down to the largest affordable load preserves all prices and never
increases the amount reserved for interruptions. -/
theorem best_eq_thresholdBest (hf : early ≤ forced) :
    o.best B base offer forced early deficit none =
      o.thresholdBest B base offer forced early deficit := by
  refine le_antisymm (iSup_le fun v => ?_) (Finset.sup_le fun v hv =>
    le_iSup_of_le ⟨v, o.threshold_allowed B hv⟩ le_rfl)
  obtain ⟨a,hm,ha,he⟩ := o.affordable_threshold B base offer v.property
  have h := o.cell_upper B base offer forced early deficit hf ha le_rfl
  rw [he] at h
  exact (ENNReal.ofReal_le_ofReal h).trans (Finset.le_sup
    (f := fun v => ENNReal.ofReal (o.value B base offer forced early deficit v)) hm)

/-- Keep every base price. Recompute the cap on the actual accepted
prices before subtracting the uncovered crossing debit. -/
def purchasedPrice (n : ℕ) : ℝ :=
  if o.plan.load n ≤ o.purchase then max (base n) (offer n) else base n

def repriced : ℝ≥0∞ :=
  if o.allowed none o.purchase then
    let limit := ((c.missed : ℝ)-o.purchase) / holeLoss c u
    let z := rankCut B (o.purchasedPrice base offer) limit deficit
    ENNReal.ofReal (cappedAdvanceValue c.missed forced early deficit z o.purchase
      (o.plan.receipts B base offer z o.purchase))
  else 0

/-- The selected rank attains the supremum over all affordable caps.
Only the budget of the chosen intervals stays fixed in this step. -/
theorem repriced_eq_capped (hu : u < 1) (hv : o.allowed none o.purchase) :
    o.repriced B base offer forced early deficit =
      cappedFloor B (o.purchasedPrice base offer) (holeLoss c u) (c.missed-o.purchase)
        (forcedPrice c.missed o.purchase forced early) deficit := by
  have hn := (holeLoss_pos c hu).le
  have hc : o.purchase ≤ c.missed := hv.2.1.trans
    (sub_le_self _ (mul_nonneg o.nonneg hn))
  rw [repriced, ite_eq_left hv, cappedFloor_eq_rankCut B _ _ _ (holeLoss_pos c hu) (sub_nonneg.mpr hc)]
  rfl

/-- Every reranked cap is feasible with the same purchased intervals.
The load test is unchanged even if the cap moves below its original value. -/
private theorem repriced_le (hu : u < 1) {scale D : ℝ≥0∞}
    (h : ∀ z, 0 ≤ z → 0 ≤ o.purchase → o.purchase ≤ advanceBudgetAfterHoles (holeLoss c u) c.missed z →
      scale * ENNReal.ofReal (cappedAdvanceValue c.missed forced early deficit z o.purchase
        (o.plan.receipts B base offer z o.purchase)) ≤ D) :
    scale * o.repriced B base offer forced early deficit ≤ D := by
  by_cases hv : o.allowed none o.purchase
  · rw [o.repriced_eq_capped B base offer forced early deficit hu hv, cappedFloor, ENNReal.mul_iSup]
    refine iSup_le fun z => h z.val z.property.1 hv.1 ?_
    exact le_sub_comm.mp z.property.2
  rw [repriced, ite_eq_right hv, mul_zero]
  exact zero_le

theorem purchase_le_repriced (hu : u < 1) (hv : o.allowed none o.purchase) :
    ENNReal.ofReal (o.value B base offer forced early deficit o.purchase) ≤
      o.repriced B base offer forced early deficit := by
  rw [o.repriced_eq_capped B base offer forced early deficit hu hv]
  exact le_iSup_of_le ⟨o.cap, o.nonneg, le_sub_comm.mp hv.2.1⟩ le_rfl

def settled : ℝ≥0∞ :=
  max (o.thresholdBest B base offer forced early deficit)
    (o.repriced B base offer forced early deficit)

theorem best_le_settled (hf : early ≤ forced) (grid : Option ℕ) :
    o.best B base offer forced early deficit grid ≤ o.settled B base offer forced early deficit :=
  (o.best_mono B base offer forced early deficit grid).trans
    ((o.best_eq_thresholdBest B base offer forced early deficit hf).le.trans (le_max_left ..))

private theorem settled_le (hu : u < 1) {scale D : ℝ≥0∞}
    (h : ∀ z v, 0 ≤ z → 0 ≤ v → v ≤ advanceBudgetAfterHoles (holeLoss c u) c.missed z →
      scale * ENNReal.ofReal (cappedAdvanceValue c.missed forced early deficit z v
        (o.plan.receipts B base offer z v)) ≤ D) :
    scale * o.settled B base offer forced early deficit ≤ D := by
  rw [settled, mul_max_of_nonneg _ _ (show 0 ≤ scale from zero_le)]
  refine max_le ?_ (o.repriced_le B base offer forced early deficit hu (fun z => h z _))
  rw [thresholdBest, Finset.sup_eq_iSup, ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hv => ?_
  have ha := o.threshold_allowed B hv
  exact h o.cap v o.nonneg ha.1 ha.2.1

end DeadlineOffers

/-- Independently purchased future intervals at each speaker. The peak
is only an upper bound on each payment. No optimal purchase, order of
visiting speakers, or independence of the physical paths is assumed. -/
structure ReferenceScan (c : Weights) (R : ℕ) where
  peak : Set.Icc (0 : ℝ) c.missed
  spend : Fin R → Set.Icc (0 : ℝ) peak.val
  limit : ℝ
  offers : Fin R → AdvancePlan limit

/-- Retain both the shared scan and separate scans at the common crossings. -/
structure DeadlineScan (c : Weights) (u : ℝ) (R : ℕ) where
  speaker : Fin R → DeadlineOffers c u
  common : DeadlineOffers c u
  ref : ℕ → Fin R
  next : ℕ → Fin R
  speakerBase : Fin R → ℝ≥0∞ := fun _ => 0
  commonBase : ℝ≥0∞ := 0
  references : Option (ReferenceScan c R) := none

variable {H M : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R) (la : ℕ+)
  {c : Weights} {u : ℝ} (p : UnifiedSpace H R) (T : Time)

section PricedArrivals
set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [TimingSupport pop]

namespace ReferenceScan
variable (d : ReferenceScan c R) (ref : ℕ → Fin R)

def orders : ReferencePlan d.peak.val R :=
  ⟨d.spend, fun i => (d.offers i).atBudget (d.spend i).property.1⟩

def quote (speed : ℝ) (n : ℕ) (i : Fin R) : ℝ :=
  let base := jointFramePrice dep p la c T (ref n) n
  if (d.offers i).load n ≤ (d.spend i).val then
    max base (futurePrice dep p la c T speed (d.offers i) i n)
  else base

/-- The native scan keeps a running maximum in source-frame order.
A tie or an unaffordable offer cannot count the same frame twice. -/
def price (speed : ℝ) (n : ℕ) : ℝ :=
  univ.sup' ⟨ref n,mem_univ _⟩ (d.quote dep la p T ref speed n)

def fixed (speed : ℝ) : ℝ :=
  ∑ i, forcedPrice (c.missed : ℝ) (d.spend i).val (pricedSupply dep p la i c T speed)
    (earlyOutputs dep p la i T)

/-- Exact improvement in the fixed payment over spending the peak
everywhere. A speaker with only pre-source misses gets no increase. -/
theorem fixed_gain (hu : u < 1) :
    let forced := ∑ i : Fin R, pricedSupply dep p la i c T u
    let early := ∑ i : Fin R, earlyOutputs dep p la i T
    let gain := ∑ i, (d.peak.val - (d.spend i).val) *
      (pricedSupply dep p la i c T u - earlyOutputs dep p la i T)
    d.fixed dep la p T u = forcedPrice (c.missed : ℝ) d.peak.val forced early + gain ∧ 0 ≤ gain := by
  intro forced early gain
  constructor
  · change _ = ((c.missed-d.peak.val)*forced + d.peak.val*early) + gain
    unfold fixed forced early gain
    rw [Nat.cast_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change ((c.missed : ℝ) - (d.spend i).val) * _ + (d.spend i).val * _ = _
    ring
  · exact sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (d.spend i).property.2)
      (sub_nonneg.mpr (early_le_pricedSupply dep p la i c T hu))

/-- Only the final cap uses the peak. The deficit is paid once across
all references, even when their future intervals overlap. -/
def amount (speed : ℝ) : ℝ≥0∞ :=
  let B := captured dep p T
  let forced := ∑ i : Fin R, pricedSupply dep p la i c T speed
  let deficit := gapSum dep p la c T speed + holeLoss c speed * forced
  let prices := d.price dep la p T ref speed
  let z := rankCut B prices (((c.missed : ℝ)-d.peak.val) / holeLoss c speed) deficit
  (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (d.fixed dep la p T speed +
    max 0 ((∑ n ∈ B, min z (prices n)) - z * deficit))

theorem amount_le (hu : u < 1) :
    d.amount dep la p T ref u ≤ jointRecoveryPrefix dep p la c T u := by
  let past : RecoveryPlan := ⟨id, fun _ => le_rfl, fun _ => 0, fun _ => le_rfl⟩
  have hzero (B : Finset ℕ) (k : ℕ) : past.load B k = 0 := by
    simp [RecoveryPlan.load, past]
  choose next _ hnext using fun n => exists_mem_eq_sup'
    (show (univ : Finset (Fin R)).Nonempty from ⟨ref n,mem_univ _⟩) (d.quote dep la p T ref u n)
  unfold jointRecoveryPrefix
  refine le_iSup_of_le d.peak (le_iSup_of_le d.orders (le_iSup_of_le ref (le_iSup_of_le next
    (le_iSup_of_le past (le_iSup_of_le ref ?_)))))
  simp only [hzero, sum_const_zero, sub_zero, add_zero, referenceCredit_eq]
  unfold amount
  dsimp only
  rw [← cappedFloor_eq_rankCut _ _ _ _ (holeLoss_pos c hu) (sub_nonneg.mpr d.peak.property.2)]
  refine mul_le_mul_right ?_ _
  unfold cappedFloor
  refine iSup_mono fun z => ENNReal.ofReal_le_ofReal (add_le_add le_rfl
    (max_le_max le_rfl (sub_le_sub (sum_le_sum fun n _ => min_le_min_left _ ?_) le_rfl)))
  refine le_trans ?_ (le_max_left ..)
  rw [price,hnext n,quote]
  split
  · rename_i hn
    simp only [futurePrice, orders, AdvancePlan.atBudget, ite_eq_left hn, le_refl]
  · exact le_max_left ..

end ReferenceScan

namespace DeadlineScan
variable (d : DeadlineScan c u R)

abbrev Quote (c : Weights) (u : ℝ) :=
  DeadlineOffers c u → Finset ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ → ℝ≥0∞

def fromSpeaker (r : Fin R) (quote : Quote c u) : ℝ≥0∞ :=
  let o := d.speaker r
  let B := captured dep p T
  let K := speakerSampleCount dep p r T
  let forced := pricedSupply dep p la r c T u
  let deficit := crossingUnitGap (1-u) (holeLoss c u) B.card K (adjacentMisses (forcedAt dep p la r T) K) +
    holeLoss c u * forced
  quote o B (framePrice dep p la r c T) (intervalFramePrice dep p la r c T u o.plan)
    forced (earlyOutputs dep p la r T) deficit

def fromCommon (quote : Quote c u) : ℝ≥0∞ :=
  let forced := ∑ i : Fin R, pricedSupply dep p la i c T u
  let early := ∑ i : Fin R, earlyOutputs dep p la i T
  let deficit := gapSum dep p la c T u + holeLoss c u * forced
  quote d.common (captured dep p T) (fun n => jointFramePrice dep p la c T (d.ref n) n)
    (fun n => futurePrice dep p la c T u d.common.plan (d.next n) n) forced early deficit

def atGrid (grid : Option ℕ) : Quote c u :=
  fun o B x y f e D => o.best B x y f e D grid

def separate (r : Fin R) (grid : Option ℕ) : ℝ≥0∞ :=
  d.fromSpeaker dep la p T r (atGrid grid)

def together (grid : Option ℕ) : ℝ≥0∞ :=
  d.fromCommon dep la p T (atGrid grid)

/-- Retain the existing witnesses independently for each speaker. The
minimum makes the admissible range explicit even for an arbitrary book.
For any actual witness in this range the minimum leaves it unchanged. -/
def retained (r : Fin R) : ℝ≥0∞ :=
  min (d.speakerBase r)
    (max (max (speakerFloor dep p la r c T u) (recoveryFloor dep p la r c T u))
      (restartFloor dep p la r c T u))

/-- Common witnesses are already averaged across speakers. -/
def retainedCommon : ℝ≥0∞ :=
  min d.commonBase (max (jointPrefix dep p la c T u) (jointRecoveryPrefix dep p la c T u))

def distinctAmount : ℝ≥0∞ :=
  d.references.elim 0 fun scan => scan.amount dep la p T d.ref u

def amount (grid : Option ℕ) : ℝ≥0∞ :=
  max ((R : ℝ≥0∞)⁻¹ * ∑ i, max (d.retained dep la p T i) (d.separate dep la p T i grid))
    (max (d.retainedCommon dep la p T) ((R : ℝ≥0∞)⁻¹ * d.together dep la p T grid))

/-- Search the actual loads for each offer set, then rerank the cap
after purchasing intervals. Previously valid witnesses remain available. -/
def settledAmount : ℝ≥0∞ :=
  max ((R : ℝ≥0∞)⁻¹ * ∑ i, max (d.retained dep la p T i)
      (d.fromSpeaker dep la p T i DeadlineOffers.settled))
    (max (max (d.retainedCommon dep la p T) (d.distinctAmount dep la p T))
      ((R : ℝ≥0∞)⁻¹ * d.fromCommon dep la p T DeadlineOffers.settled))

theorem amount_le_settledAmount (hu : u < 1) (grid : Option ℕ) :
    d.amount dep la p T grid ≤ d.settledAmount dep la p T := by
  refine max_le_max (mul_le_mul_right (sum_le_sum fun i _ => max_le_max le_rfl ?_) _)
    (max_le_max (le_max_left ..) (mul_le_mul_right ?_ _))
  · exact (d.speaker i).best_le_settled _ _ _ _ _ _
      (early_le_pricedSupply dep p la i c T hu) grid
  · refine d.common.best_le_settled _ _ _ _ _ _ ?_ grid
    rw [Nat.cast_sum]
    exact sum_le_sum fun i _ => early_le_pricedSupply dep p la i c T hu

theorem settledAmount_le (hu : u < 1) :
    d.settledAmount dep la p T ≤ prefixCharge dep p la c T u := by
  unfold settledAmount prefixCharge
  refine max_le (le_trans ?_ ((le_max_left _ _).trans (le_max_left ..))) (max_le ?_
    (le_trans ?_ ((jointFuturePrefix_le_jointRecoveryPrefix dep p la c T u).trans (le_max_right ..))))
  · unfold independentPrefix
    refine mul_le_mul_right (sum_le_sum fun i _ => max_le (min_le_right ..) ?_) _
    refine le_trans ?_ (((advanceFloor_le_recoveryFloor dep p la i c T u).trans
      (le_max_right ..)).trans (le_max_left ..))
    rw [← one_mul (d.fromSpeaker dep la p T i DeadlineOffers.settled)]
    refine (d.speaker i).settled_le _ _ _ _ _ _ hu ?_
    intro z v hz hv he
    rw [one_mul]
    exact ranked_le_advanceFloor dep p la i c T hu (d.speaker i).plan hz hv he
  · refine max_le ((min_le_right ..).trans (max_le_max (le_max_right ..) le_rfl))
      (le_trans ?_ (le_max_right ..))
    unfold distinctAmount
    cases d.references with
    | none => exact zero_le
    | some scan => exact scan.amount_le dep la p T d.ref hu
  · exact d.common.settled_le _ _ _ _ _ _ hu fun _ _ hz hv he =>
      ranked_le_jointFuturePrefix dep p la c T hu d.common.plan d.ref d.next hz hv he

theorem amount_le (hu : u < 1) :
    d.amount dep la p T none ≤ prefixCharge dep p la c T u :=
  (d.amount_le_settledAmount dep la p T hu none).trans (d.settledAmount_le dep la p T hu)

private theorem amount_mono (grid : Option ℕ) :
    d.amount dep la p T grid ≤ d.amount dep la p T none :=
  max_le_max (mul_le_mul_right (sum_le_sum fun i _ =>
    max_le_max le_rfl ((d.speaker i).best_mono _ _ _ _ _ _ grid)) _)
    (max_le_max le_rfl (mul_le_mul_right (d.common.best_mono _ _ _ _ _ _ grid) _))

private theorem amount_grid (hu : u < 1) (g : ℕ) :
    d.amount dep la p T none ≤ gridFactor g * d.amount dep la p T (some g) := by
  have h0 : 0 ≤ gridFactor g := zero_le
  have keep (x : ℝ≥0∞) : x ≤ gridFactor g * x :=
    le_mul_of_one_le_left zero_le (one_le_gridFactor g)
  unfold amount
  rw [mul_max_of_nonneg _ _ h0, mul_left_comm (gridFactor g),
    mul_max_of_nonneg _ _ h0, mul_left_comm (gridFactor g) (R : ℝ≥0∞)⁻¹]
  refine max_le_max (mul_le_mul_right ?_ _)
    (max_le_max (keep _) (mul_le_mul_right ?_ _))
  · rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_max_of_nonneg _ _ h0]
    exact max_le_max (keep _) ((d.speaker i).best_grid _ _ _ _ _ _ hu (Nat.cast_nonneg _)
      (early_le_pricedSupply dep p la i c T hu) g)
  · have h : (↑(∑ i, earlyOutputs dep p la i T) : ℝ) ≤ ∑ i, pricedSupply dep p la i c T u := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun i _ => early_le_pricedSupply dep p la i c T hu
    exact d.common.best_grid _ _ _ _ _ _ hu (Nat.cast_nonneg _) h g

/-- Same bounded rate and horizon convention as the arrival floor. -/
def rate (grid : Option ℕ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate))
    (d.amount dep la p T grid / ENNReal.ofReal T)

private theorem rate_grid (hu : u < 1) (g : ℕ) :
    d.rate dep la p T none ≤ gridFactor g * d.rate dep la p T (some g) := by
  unfold rate
  rw [mul_min_of_nonneg _ _ zero_le, ← mul_div_assoc]
  refine min_le_min ?_ (ENNReal.div_le_div_right (d.amount_grid dep la p T hu g) _)
  exact le_mul_of_one_le_left zero_le (one_le_gridFactor g)

end DeadlineScan

/-- Full-prior lower limit using just the purchased arrival witnesses.
The finite scan is evaluated before integration. -/
def settledLimit (book : UnifiedSpace H R → ℕ → DeadlineScan c u R) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ∫⁻ p, min (ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate))
    ((book p n).settledAmount dep la p ((n:ℝ)+1) / ENNReal.ofReal ((n:ℝ)+1))
    ∂unifiedMeasure) atTop

theorem settledLimit_le_arrivalLimit (book : UnifiedSpace H R → ℕ → DeadlineScan c u R)
    (hu : u < 1) :
    settledLimit dep la book ≤ arrivalLimit dep la c u := by
  refine limsup_le_limsup (Eventually.of_forall fun n => lintegral_mono fun p => ?_)
  exact min_le_min le_rfl (ENNReal.div_le_div_right ((book p n).settledAmount_le dep la p _ hu) _)

end PricedArrivals

-- The following combinations also take the historical non-gauge floor.
open scoped Unisono.Spec.ProofPrior
variable (book : UnifiedSpace H R → ℕ → DeadlineScan c u R)

/-- The offers and caps can be chosen separately on every path and horizon.
Both budget searches use exactly the same choices. -/
def scanFloor (grid : Option ℕ) : ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u)
    (limsup (fun n : ℕ => ∫⁻ p, (book p n).rate dep la p ((n:ℝ)+1) grid ∂unifiedMeasure) atTop)

/-- The finite search dominates even the continuous budget search at
the initial caps. The additional rank calculations may use different
budgets on different speakers, paths and horizons. -/
def settledFloor : ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u) (settledLimit dep la book)

theorem scanFloor_le_settledFloor (hu : u < 1) (grid : Option ℕ) :
    scanFloor dep la book grid ≤ settledFloor dep la book := by
  refine max_le_max le_rfl (limsup_le_limsup (Eventually.of_forall fun n =>
    lintegral_mono fun p => ?_))
  exact min_le_min le_rfl (ENNReal.div_le_div_right
    ((book p n).amount_le_settledAmount dep la p _ hu grid) _)

/-- For any upper charge, retaining the individually purchased reference
offers cannot enlarge the full-prior gap, even against the reranked
shared scan. The two witness sets need not win on the same paths. -/
theorem referenceScan_gap_le_shared (upper : ℝ≥0∞) :
    upper - settledFloor dep la book ≤
      upper - settledFloor dep la (fun p n => {book p n with references := none}) := by
  refine tsub_le_tsub le_rfl (max_le_max le_rfl (limsup_le_limsup
    (Eventually.of_forall fun n => lintegral_mono fun p => min_le_min le_rfl
      (ENNReal.div_le_div_right ?_ _))))
  exact max_le_max le_rfl (max_le_max (max_le_max le_rfl zero_le) le_rfl)

theorem settledFloor_le_arrivalFloor (hu : u < 1) :
    settledFloor dep la book ≤ arrivalFloor dep la c u :=
  max_le_max le_rfl (settledLimit_le_arrivalLimit dep la book hu)

theorem scanFloor_le_arrivalFloor (hu : u < 1) :
    scanFloor dep la book none ≤ arrivalFloor dep la c u :=
  (scanFloor_le_settledFloor dep la book hu none).trans (settledFloor_le_arrivalFloor dep la book hu)

/-- Multiplicative loss from discretizing this one search, after the
speaker average, truncation, prior integration and long-run limit. -/
theorem scanFloor_grid (hu : u < 1) (g : ℕ) :
    scanFloor dep la book (some g) ≤ scanFloor dep la book none ∧
    scanFloor dep la book none ≤ gridFactor g * scanFloor dep la book (some g) := by
  unfold scanFloor
  constructor
  · refine max_le_max le_rfl (limsup_le_limsup (Eventually.of_forall fun n =>
      lintegral_mono fun p => ?_))
    exact min_le_min le_rfl (ENNReal.div_le_div_right ((book p n).amount_mono dep la p _ _) _)
  · rw [mul_max_of_nonneg _ _ zero_le]
    refine max_le_max (le_mul_of_one_le_left zero_le (one_le_gridFactor g)) ?_
    have hfinite : gridFactor g ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.limsup_const_mul_of_ne_top hfinite]
    refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    rw [← lintegral_const_mul' _ _ hfinite]
    exact lintegral_mono fun p => (book p n).rate_grid dep la p _ hu g

/-- The budget mesh contributes at most one grid step times the computed
floor to any upper-minus-floor gap. -/
theorem scanFloor_gap (hu : u < 1) (upper : ℝ≥0∞) (g : ℕ) :
    let disc := scanFloor dep la book (some g)
    let cont := scanFloor dep la book none
    upper - cont ≤ upper - disc ∧
      upper - disc ≤ upper - cont + ENNReal.ofReal (1 / (↑(max 1 g) : ℝ)) * disc := by
  obtain ⟨lo,hi⟩ := scanFloor_grid dep la book hu g
  rw [gridFactor, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, add_mul, one_mul] at hi
  refine ⟨tsub_le_tsub_left lo _, tsub_le_iff_right.mpr ?_⟩
  calc
    upper ≤ upper - scanFloor dep la book none + scanFloor dep la book none := le_tsub_add
    _ ≤ upper - scanFloor dep la book none + (scanFloor dep la book (some g) +
        ENNReal.ofReal (1 / (↑(max 1 g) : ℝ)) * scanFloor dep la book (some g)) :=
      add_le_add le_rfl hi
    _ = _ := by rw [add_comm (scanFloor dep la book (some g)), ← add_assoc]

theorem settledFloor_le_leastExpectedCost {τ : CodedSolution H R M}
    (hu : 0 ≤ u) (hu' : u < 1) (hτ : UnifiedCompared dep la c u M τ) :
    settledFloor dep la book ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c :=
  (settledFloor_le_arrivalFloor dep la book hu').trans
    (arrivalFloor_le_leastExpectedCost dep la τ c hu hu' hτ)

theorem scanFloor_le_leastExpectedCost (grid : Option ℕ) {τ : CodedSolution H R M}
    (hu : 0 ≤ u) (hu' : u < 1) (hτ : UnifiedCompared dep la c u M τ) :
    scanFloor dep la book grid ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c :=
  (scanFloor_le_settledFloor dep la book hu' grid).trans
    (settledFloor_le_leastExpectedCost dep la book hu hu' hτ)

end Unisono.Solutions.Tight.Arrival
