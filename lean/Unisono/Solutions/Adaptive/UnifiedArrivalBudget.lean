/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedArrivalFloor

/-!
# Cost of discretizing the interruption budget

Fix the physical deadlines, shares and price caps produced by the
offline scan on each path. The grid keeps at least G/(G+1) of the
floor obtainable by varying the budget continuously for these offers.
Both floors use the whole unified measure. Neither calculation lets a
controller inspect future requests. Errors in choosing the offers and
in numerical integration remain separate.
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
  feasible : 0 ≤ advanceBudget (1-u) c.missed cap
  plan : AdvancePlan (advanceBudget (1-u) c.missed cap)

def gridFactor (g : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + 1 / (↑(max 1 g) : ℝ))

private theorem one_le_gridFactor (g : ℕ) : 1 ≤ gridFactor g :=
  ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right (by positivity))

namespace DeadlineOffers

variable {c : Weights} {u : ℝ} (o : DeadlineOffers c u)
  (B : Finset ℕ) (base offer : ℕ → ℝ) (forced early deficit : ℝ)

/-- Budget points include zero. No grid means all affordable budgets. -/
def allowed (grid : Option ℕ) (v : ℝ) : Prop :=
  let b := advanceBudget (1-u) c.missed o.cap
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
    change 0 = advanceBudget (1-u) c.missed o.cap * (↑(0:ℕ) / (↑(max 1 g) : ℝ))
    rw [Nat.cast_zero,zero_div,mul_zero]
  refine le_iSup_of_le ⟨0,h0⟩ (ENNReal.ofReal_le_ofReal ?_)
  change (c.missed : ℝ) * forced ≤ ((c.missed : ℝ)-0)*forced + 0*early +
    max 0 (o.plan.receipts B base offer o.cap 0 - o.cap*deficit)
  rw [sub_zero,zero_mul,add_zero]
  exact le_add_of_nonneg_right (le_max_left ..)

private theorem best_grid (hu : u < 1) (he : 0 ≤ early) (hf : early ≤ forced) (g : ℕ) :
    o.best B base offer forced early deficit none ≤
      gridFactor g * o.best B base offer forced early deficit (some g) := by
  let b := advanceBudget (1-u) c.missed o.cap
  let D := o.best B base offer forced early deficit (some g)
  let ratio := 1 / (↑(max 1 g) : ℝ)
  have hr : 0 ≤ ratio := by unfold ratio; positivity
  have hcost : b ≤ c.missed := by
    have h := o.nonneg
    have hs := sub_nonneg.mpr hu.le
    change (c.missed : ℝ) - o.cap * (1+((1-u)+(1-u))) ≤ _
    exact sub_le_self _ (by positivity)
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

end DeadlineOffers


/-- Each speaker has its own scan. On the common crossings there is a
single scan whose reference speakers may change at every frame. -/
structure DeadlineScan (c : Weights) (u : ℝ) (R : ℕ) where
  speaker : Fin R → DeadlineOffers c u
  common : DeadlineOffers c u
  ref : ℕ → Fin R
  next : ℕ → Fin R
  speakerBase : Fin R → ℝ≥0∞ := fun _ => 0
  commonBase : ℝ≥0∞ := 0

variable {H M : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R) (la : ℕ+)
  {c : Weights} {u : ℝ} (p : UnifiedSpace H R) (T : Time)

namespace DeadlineScan
variable (d : DeadlineScan c u R)

def separate (r : Fin R) (grid : Option ℕ) : ℝ≥0∞ :=
  let o := d.speaker r
  let B := captured dep p T
  let K := speakerSampleCount dep p r T
  let forced := pricedSupply dep p la r c T u
  let deficit := crossingGap (1-u) B.card K (adjacentMisses (forcedAt dep p la r T) K) +
    crossingLoss (1-u) * forced
  o.best B (framePrice dep p la r c T) (intervalFramePrice dep p la r c T u o.plan)
    forced (earlyOutputs dep p la r T) deficit grid

def together (grid : Option ℕ) : ℝ≥0∞ :=
  let forced := ∑ i : Fin R, pricedSupply dep p la i c T u
  let early := ∑ i : Fin R, earlyOutputs dep p la i T
  let deficit := gapSum dep p la T u + crossingLoss (1-u) * forced
  d.common.best (captured dep p T) (fun n => jointFramePrice dep p la c T (d.ref n) n)
    (fun n => futurePrice dep p la c T u d.common.plan (d.next n) n) forced early deficit grid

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

def amount (grid : Option ℕ) : ℝ≥0∞ :=
  max ((R : ℝ≥0∞)⁻¹ * ∑ i, max (d.retained dep la p T i) (d.separate dep la p T i grid))
    (max (d.retainedCommon dep la p T) ((R : ℝ≥0∞)⁻¹ * d.together dep la p T grid))

theorem amount_le (hu : u < 1) :
    d.amount dep la p T none ≤ prefixCharge dep p la c T u := by
  unfold amount prefixCharge
  refine max_le (le_trans ?_ ((le_max_left _ _).trans (le_max_left ..))) (max_le ?_
    (le_trans ?_ ((jointFuturePrefix_le_jointRecoveryPrefix dep p la c T u).trans (le_max_right ..))))
  · unfold independentPrefix
    refine mul_le_mul_right (sum_le_sum fun i _ => max_le (min_le_right ..) ?_) _
    refine le_trans ?_ (((advanceFloor_le_recoveryFloor dep p la i c T u).trans
      (le_max_right ..)).trans (le_max_left ..))
    exact iSup_le fun v => ranked_le_advanceFloor dep p la i c T hu (d.speaker i).plan
      (d.speaker i).nonneg v.property.1 v.property.2.1
  · exact (min_le_right ..).trans (max_le_max (le_max_right ..) le_rfl)
  · unfold together DeadlineOffers.best
    dsimp only
    rw [ENNReal.mul_iSup]
    exact iSup_le fun v => ranked_le_jointFuturePrefix dep p la c T hu
      d.common.plan d.ref d.next d.common.nonneg v.property.1 v.property.2.1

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

variable (book : UnifiedSpace H R → ℕ → DeadlineScan c u R)

/-- The offers and caps can be chosen separately on every path and horizon.
Both budget searches use exactly the same choices. -/
def scanFloor (grid : Option ℕ) : ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u)
    (limsup (fun n : ℕ => ∫⁻ p, (book p n).rate dep la p ((n:ℝ)+1) grid ∂unifiedMeasure) atTop)

theorem scanFloor_le_arrivalFloor (hu : u < 1) :
    scanFloor dep la book none ≤ arrivalFloor dep la c u := by
  refine max_le_max le_rfl (limsup_le_limsup (Eventually.of_forall fun n =>
    lintegral_mono fun p => ?_))
  exact min_le_min le_rfl (ENNReal.div_le_div_right ((book p n).amount_le dep la p _ hu) _)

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

theorem scanFloor_le_leastExpectedCost (grid : Option ℕ) {τ : CodedSolution H R M}
    (hu : 0 ≤ u) (hu' : u < 1) (hτ : UnifiedCompared dep la c u M τ) :
    scanFloor dep la book grid ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
  have h := (scanFloor_le_arrivalFloor dep la book hu').trans
    (arrivalFloor_le_leastExpectedCost dep la τ c hu hu' hτ)
  cases grid with
  | none => exact h
  | some g => exact (scanFloor_grid dep la book hu' g).1.trans h

end Unisono.Solutions.Tight.Arrival
