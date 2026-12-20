/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedArrivalFloor
public import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
public import Unisono.Solutions.Adaptive.UnifiedTightRisk
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

/-!
# Admissible continuations at a sender handover

Take the infimum over complete local policies *outside* the expectation.
Fixing the next prescription restricts the continuation set. Its increase
in value is the decision loss. This keeps signaling, repairs, changes to
future observations and charges settled after the horizon in the objective.

A common finite cap lets the same comparison work for both long-run cost
conventions. Only the comparison is clipped. The playback excess is paid
in full. The values here are variational quantities, not numerical estimates.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (handle_views_eq)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

variable {H : Type} {R : ℕ} {M : Type} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (u : ℝ) (L : ℝ≥0) (n : ℕ)

/-- Raising the truncation above the physical miss cap is allowed even
when the missed-sample price is zero. -/
def cap : ℝ≥0∞ :=
  max (ENNReal.ofReal (playbackRateCap c.missed dep.rate)) L

omit [DecidableEq H] in
theorem cap_ne_top : cap dep c L ≠ ⊤ :=
  (max_lt ENNReal.ofReal_lt_top ENNReal.coe_lt_top).ne

def rate (τ : CodedSolution H R M) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  w.accruedCost (τ.plays w la) c n / ENNReal.ofReal (n : ℝ)

def clipped (τ : CodedSolution H R M) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  min (cap dep c L) (rate dep la c n τ p)

def price (τ : CodedSolution H R M) : ℝ≥0∞ :=
  ∫⁻ p, clipped dep la c L n τ p ∂unifiedMeasure

def excess (τ : CodedSolution H R M) : ℝ≥0∞ :=
  ∫⁻ p, rate dep la c n τ p - cap dep c L ∂unifiedMeasure

private theorem measurable_clipped {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c u M τ) :
    Measurable (clipped dep la c L n τ) :=
  measurable_const.min ((hτ.measurableAccrued n).div_const _)

theorem price_le_cap (τ : CodedSolution H R M) :
    price dep la c L n τ ≤ cap dep c L := by
  refine (lintegral_mono fun _ => min_le_left ..).trans ?_
  rw [lintegral_const,measure_univ,mul_one]

/-- The terminal price and overflow recover the original average
expected cost, including the full unbounded tail. -/
theorem avg_eq {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c u M τ) :
    τ.avgExpectedCost unifiedMeasure (unifiedWorld dep) la c =
      limsup (fun k => price dep la c L k τ + excess dep la c L k τ) atTop := by
  unfold CodedSolution.avgExpectedCost
  have hm : Monotone (fun T => ∫⁻ p, (unifiedWorld dep p).accruedCost
      (τ.plays (unifiedWorld dep p) la) c T ∂unifiedMeasure) :=
    fun _ _ h => lintegral_mono fun _ => World.accruedCost_monotone _ _ _ h
  rw [StreamingWorld.longRun_eq_nat hm]
  apply limsup_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have ht : (ENNReal.ofReal (k : ℝ))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by exact_mod_cast hk)).ne'
  unfold price excess
  rw [← lintegral_add_left (measurable_clipped dep la c u L k hτ),
    div_eq_mul_inv, ← lintegral_mul_const' _ _ ht]
  refine lintegral_congr fun p => ?_
  change rate dep la c k τ p = min _ _ + _
  rcases le_total (cap dep c L) (rate dep la c k τ p) with h|h
  · rw [min_eq_left h,add_tsub_cancel_of_le h]
  · rw [min_eq_right h,tsub_eq_zero_of_le h,add_zero]

/-- Leave the message type unrestricted, as in `UnifiedCompared`. -/
def root : ℝ≥0∞ :=
  ⨅ (A : Type) (τ : CodedSolution H R A) (_ : UnifiedCompared dep la c u A τ),
    price dep la c L n τ

theorem root_le {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c u M τ) :
    root dep la c u L n ≤ price dep la c L n τ :=
  iInf_le_of_le M (iInf_le_of_le τ (iInf_le_of_le hτ le_rfl))

theorem arrival_le_root (hu : 0 ≤ u) (hu' : u < 1) :
    (∫⁻ p, Arrival.prefixRate dep p la c n u ∂unifiedMeasure) ≤ root dep la c u L n := by
  refine le_iInf fun A => le_iInf fun τ => le_iInf fun hτ => lintegral_mono_ae ?_
  have hcap : ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate) ≤
      cap dep c L := by
    unfold cap
    rw [← maxClockLogRateK_eq]
    exact le_max_left ..
  filter_upwards [hτ.withinStep] with p hp
  exact min_le_min hcap (ENNReal.div_le_div_right
    (Arrival.prefixCharge_le dep p la τ hτ.carriesFrames c n hu hu' hp) _)

def floor : ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u) (limsup (root dep la c u L) atTop)

theorem arrivalFloor_le_floor (hu : 0 ≤ u) (hu' : u < 1) :
    Arrival.arrivalFloor dep la c u ≤ floor dep la c u L := by
  refine max_le_max le_rfl ?_
  have h : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  refine le_trans ?_ (h.limsup_comp_le_limsup (u := root dep la c u L))
  refine limsup_le_limsup ?_
  filter_upwards with k
  have hk := arrival_le_root dep la c u L (k+1) hu hu'
  rw [Nat.cast_add,Nat.cast_one] at hk
  exact hk

theorem floor_le_leastExpectedCost {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c u M τ) :
    floor dep la c u L ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
  refine max_le hτ.nonGaugeFloor_le_leastExpectedCost ?_
  refine (limsup_le_limsup (Eventually.of_forall fun k => root_le dep la c u L k hτ)).trans ?_
  exact τ.limsup_lintegral_le_leastExpectedCost_of_part tendsto_natCast_atTop_atTop
    (cap_ne_top dep c L) (fun _ _ => min_le_left ..) (fun _ _ => le_rfl)
    (Eventually.of_forall fun _ _ => min_le_right ..)

/-! ## One local prescription at a time -/

variable [Fintype H] {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

/-- Use the controller's message type only after the initial restriction.
The initial loss includes the price of that restriction. -/
abbrev Policy (kn : TightKnobs ℝ) :=
  {τ : CodedSolution H R (AlgMsg H R ℝ) // UnifiedCompared dep la c kn.speedBound _ τ}

def live : Policy dep la c kn :=
  ⟨unifiedTightSolution dep la c kn, unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg⟩

/-- A prescription is a function of a local history, fixed in advance.
Two prescriptions agree if they act alike on every input at this handover. -/
def agrees (b : ℕ) (τ π : Policy dep la c kn) : Prop :=
  ∀ p, τ.val dep.sender (handoverView dep la c hk b p) =
    π.val dep.sender (handoverView dep la c hk b p)

/-- All candidates share the actual run up to, but excluding, the next
handover. Requiring earlier prescriptions too records any action fields
ignored by the transition. This is a constraint on whole policies, never
an additional input to a node. -/
def before (b : ℕ) (τ : Policy dep la c kn) : Prop :=
  (∀ p j, j ≤ handoverStep dep la c hk p b →
    τ.val.states (unifiedWorld dep p) la j =
      (unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la j) ∧
  ∀ k < b, agrees dep la c hk k τ (live dep la c hk)

theorem live_before (b : ℕ) : before dep la c hk b (live dep la c hk) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

/-- The filter's input is actually common to all these continuations.
The event is appended before any outgoing action can affect the view. -/
theorem common_view (b : ℕ) {τ : Policy dep la c kn} (h : before dep la c hk b τ)
    (p : UnifiedSpace H R) :
    (τ.val.states (unifiedWorld dep p) la (handoverStep dep la c hk p b + 1)).views dep.sender =
      handoverView dep la c hk b p := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let j := handoverStep dep la c hk p b
  have he : earliest ((σ.states w la j).toState.key w) (σ.states w la j).toState.due =
      some (.handed b) :=
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).2
  change (τ.val.states w la (j+1)).views dep.sender = (σ.states w la (j+1)).views dep.sender
  rw [CodedSolution.states, h.1 p j le_rfl, CodedSolution.states]
  change ((σ.states w la j).step τ.val w la).views _ = _
  simp only [CodedState.step, he, handle_views_eq]

def afterAction (b : ℕ) (π τ : Policy dep la c kn) : Prop :=
  before dep la c hk b τ ∧ agrees dep la c hk b τ π

private theorem handover_strict (p : UnifiedSpace H R) :
    StrictMono (handoverStep dep la c hk p) := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  have mono : Monotone fun m => (σ.states w la m).handedNext := by
    refine monotone_nat_of_le_succ fun m => ?_
    rcases handedNext_succ σ w la m with he | ⟨_,he⟩
    · exact he.ge
    · exact (Nat.le_succ _).trans he.ge
  have eq (k) : (σ.states w la (handoverStep dep la c hk p k)).handedNext = k :=
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la k)).1
  exact fun _ _ hij => lt_of_not_ge fun h =>
    hij.not_ge ((eq _).ge.trans ((mono h).trans (eq _).le))

private theorem next_after (b : ℕ) {τ : Policy dep la c kn}
    (h : before dep la c hk (b+1) τ) :
    afterAction dep la c hk b (live dep la c hk) τ := by
  exact ⟨⟨fun p j hj => h.1 p j
    (hj.trans ((handover_strict dep la c hk p).monotone (Nat.le_succ b))),
    fun k hk' => h.2 k (Nat.lt_succ_of_lt hk')⟩,h.2 _ (Nat.lt_succ_self b)⟩

def value (b : ℕ) : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : before dep la c hk b τ, price dep la c L n τ.val

def actionValue (b : ℕ) (π : Policy dep la c kn) : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : afterAction dep la c hk b π τ, price dep la c L n τ.val

/-- Bellman minimization over feasible prescriptions with a new
continuation search for each. No measurable optimizer or pasting of
distributed policies on a hidden event is required. -/
theorem value_eq_iInf (b : ℕ) :
    value dep la c L n hk b =
      ⨅ π, ⨅ _ : before dep la c hk b π, actionValue dep la c L n hk b π := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le h.1 le_rfl)
  · exact le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h
      (iInf_le_of_le τ (iInf_le_of_le (show afterAction dep la c hk b τ τ from
        ⟨h,fun _ => rfl⟩) le_rfl)))

def chosenValue (b : ℕ) : ℝ≥0∞ :=
  actionValue dep la c L n hk b (live dep la c hk)

theorem value_order (b : ℕ) :
    root dep la c kn.speedBound L n ≤ value dep la c L n hk b ∧
    value dep la c L n hk b ≤ chosenValue dep la c L n hk b ∧
    chosenValue dep la c L n hk b ≤ value dep la c L n hk (b+1) ∧
    value dep la c L n hk b ≤ price dep la c L n (unifiedTightSolution dep la c kn) := by
  refine ⟨le_iInf fun τ => le_iInf fun _ => root_le dep la c _ L n τ.property,?_,?_,?_⟩
  · rw [value_eq_iInf]
    exact iInf_le_of_le (live dep la c hk) (iInf_le_of_le (live_before dep la c hk b) le_rfl)
  · exact le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le (next_after dep la c hk b h) le_rfl)
  · exact iInf_le_of_le (live dep la c hk) (iInf_le_of_le (live_before dep la c hk b) le_rfl)

/-- Loss from fixing the sender's rule with all subsequent choices
reoptimized. The next term fixes the rest of the block's history. -/
def senderLoss (b : ℕ) : ℝ≥0∞ :=
  chosenValue dep la c L n hk b - value dep la c L n hk b

def betweenLoss (b : ℕ) : ℝ≥0∞ :=
  value dep la c L n hk (b+1) - chosenValue dep la c L n hk b

def initialLoss : ℝ≥0∞ :=
  value dep la c L n hk 0 - root dep la c kn.speedBound L n

def remainingLoss (B : ℕ) : ℝ≥0∞ :=
  price dep la c L n (unifiedTightSolution dep la c kn) - value dep la c L n hk B

/-- Any replacement for the sender terms must still pay for the
unexamined earlier and later decisions. No terminal convergence is assumed. -/
def losses (B : ℕ) (sender : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    (∑ b ∈ range B, (sender b + betweenLoss dep la c L n hk b)) +
    remainingLoss dep la c L n hk B + excess dep la c L n (unifiedTightSolution dep la c kn)

private theorem telescope (B : ℕ) :
    root dep la c kn.speedBound L n + initialLoss dep la c L n hk +
      (∑ b ∈ range B, (senderLoss dep la c L n hk b + betweenLoss dep la c L n hk b)) =
        value dep la c L n hk B := by
  induction B with
  | zero =>
    rw [range_zero,sum_empty,add_zero,initialLoss,
      add_tsub_cancel_of_le (value_order dep la c L n hk 0).1]
  | succ b ih =>
    obtain ⟨_,h,h',_⟩ := value_order dep la c L n hk b
    rw [sum_range_succ,← add_assoc,ih,senderLoss,betweenLoss,← add_assoc,
      add_tsub_cancel_of_le h,add_tsub_cancel_of_le h']

/-- Exact finite-horizon accounting. The horizon determines which
frames and outputs accrue, never a truncation of the controller's run. -/
theorem price_balance (B : ℕ) :
    let σ := unifiedTightSolution dep la c kn
    price dep la c L n σ + excess dep la c L n σ =
      root dep la c kn.speedBound L n +
        losses dep la c L n hk B (senderLoss dep la c L n hk) := by
  dsimp only [losses]
  rw [← add_assoc,← add_assoc,← add_assoc,telescope,remainingLoss,
    add_tsub_cancel_of_le (value_order dep la c L n hk B).2.2.2]

/-- A bound against every admissible networked competitor and both
cost conventions. The cutoff may grow with the time horizon. -/
theorem excess_le_losses (B : ℕ → ℕ) {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    limsup (fun k => losses dep la c L k hk (B k) (senderLoss dep la c L k hk)) atTop := by
  rw [tsub_le_iff_left,avg_eq dep la c kn.speedBound L
    (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg)]
  have h := (le_max_right _ _).trans (floor_le_leastExpectedCost dep la c kn.speedBound L hτ)
  refine le_trans ?_ ((limsup_add_le_of_nat _ _).trans (add_le_add h le_rfl))
  exact (limsup_congr (Eventually.of_forall fun k => price_balance dep la c L k hk (B k))).le

/-! ## Estimation in units of the control objective -/

open Unisono.Spec.StreamingWorld.RunMeasurable

variable (b : ℕ)

/-- Only the sender's observed events. In particular, neither the global
event ordinal nor the time in the simulator is exposed by this map. -/
@[instance_reducible] def information : MeasurableSpace (UnifiedSpace H R) :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (handoverView dep la c hk b) inferInstance

theorem information_le :
    information dep la c hk b ≤ inferInstanceAs (MeasurableSpace (UnifiedSpace H R)) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (measurable_handoverView dep la c hk b).comap_le

/-- The same information is available under every candidate before
this decision, including those that change the sender's next action. -/
theorem information_eq {τ : Policy dep la c kn} (h : before dep la c hk b τ) :
    let : MeasurableSpace H := ⊤
    let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
    information dep la c hk b = MeasurableSpace.comap
      (fun p => (τ.val.states (unifiedWorld dep p) la
        (handoverStep dep la c hk p b + 1)).views dep.sender) inferInstance := by
  dsimp only
  rw [funext (common_view dep la c hk b h)]
  rfl

/-- Compare the two entire rollouts on the same draw. A positive value
means the first continuation costs more. Take real values *after*
clipping so that even infinite accrued costs are charged at the cap. -/
def difference (π τ : Policy dep la c kn) (p : UnifiedSpace H R) : ℝ :=
  (clipped dep la c L n π.val p).toReal - (clipped dep la c L n τ.val p).toReal

omit [Fintype H] in
/-- For finite rollouts this is the native score comparison. -/
theorem difference_eq (π τ : Policy dep la c kn) (p : UnifiedSpace H R)
    (hπ : rate dep la c n π.val p ≠ ⊤) (hτ : rate dep la c n τ.val p ≠ ⊤) :
    difference dep la c L n π τ p = clippedDifference (cap dep c L).toReal
      (rate dep la c n π.val p).toReal (rate dep la c n τ.val p).toReal := by
  unfold difference clipped
  rw [ENNReal.toReal_min (cap_ne_top dep c L) hπ,ENNReal.toReal_min (cap_ne_top dep c L) hτ]
  rfl

omit [Fintype H] in
private theorem clipped_memLp (τ : Policy dep la c kn) :
    MemLp (fun p => (clipped dep la c L n τ.val p).toReal) 2 unifiedMeasure := by
  have hm := (measurable_clipped dep la c _ L n τ.property).ennreal_toReal
  refine MemLp.of_bound hm.aestronglyMeasurable (cap dep c L).toReal
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (cap_ne_top dep c L) (min_le_left ..)

omit [Fintype H] in
theorem difference_memLp (π τ : Policy dep la c kn) :
    MemLp (difference dep la c L n π τ) 2 unifiedMeasure :=
  (clipped_memLp dep la c L n π).sub (clipped_memLp dep la c L n τ)

omit [Fintype H] in
theorem price_sub (π τ : Policy dep la c kn) :
    price dep la c L n π.val - price dep la c L n τ.val =
      ENNReal.ofReal (∫ p, difference dep la c L n π τ p ∂unifiedMeasure) := by
  have h (θ : Policy dep la c kn) :
      (∫ p, (clipped dep la c L n θ.val p).toReal ∂unifiedMeasure) =
        (price dep la c L n θ.val).toReal :=
    integral_toReal (measurable_clipped dep la c _ L n θ.property).aemeasurable
      (Eventually.of_forall fun _ => lt_of_le_of_lt (min_le_left ..) (lt_top_iff_ne_top.mpr
        (cap_ne_top dep c L)))
  have fin (θ : Policy dep la c kn) : price dep la c L n θ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  have hi (θ : Policy dep la c kn) := (clipped_memLp dep la c L n θ).integrable (by norm_num)
  unfold difference
  rw [integral_sub (hi π) (hi τ),h,h,ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (fin π),ENNReal.ofReal_toReal (fin τ)]

/-- Any square-integrable local prediction of a *difference*. An
action-independent offset in predicted values cancels before scoring. -/
structure Prediction where
  readout : UnifiedSpace H R → ℝ
  observable : StronglyMeasurable[information dep la c hk b] readout
  square : MemLp readout 2 unifiedMeasure

/-- Posterior prediction for the control-relevant observable. It is a
benchmark under the complete prior. Evaluating it requires inference. -/
def bayes (π τ : Policy dep la c kn) : Prediction dep la c hk b where
  readout := unifiedMeasure[difference dep la c L n π τ | information dep la c hk b]
  observable := stronglyMeasurable_condExp
  square := (difference_memLp dep la c L n π τ).condExp (by norm_num)

/-- Expected squared prediction error under the complete world law. -/
def mse (x y : UnifiedSpace H R → ℝ) : ℝ :=
  ∫ p, (x p - y p)^2 ∂unifiedMeasure

section Projection
omit [DecidableEq H] [Fintype H]
variable {m : MeasurableSpace (UnifiedSpace H R)}
  (hm₀ : m ≤ Prod.instMeasurableSpace)
  {d y : UnifiedSpace H R → ℝ} (hd : MemLp d 2 unifiedMeasure)
  (hobs : StronglyMeasurable[m] y) (hy : MemLp y 2 unifiedMeasure)

include hm₀ hd hobs hy in
private theorem projection :
    let z := unifiedMeasure[d | m]
    let g := z - y
    (∫ p, g p * d p ∂unifiedMeasure) = ∫ p, g p * z p ∂unifiedMeasure := by
  intro z g
  have hg : StronglyMeasurable[m] g := stronglyMeasurable_condExp.sub hobs
  have h₂ : MemLp g 2 unifiedMeasure := (hd.condExp (by norm_num)).sub hy
  have he := condExp_mul_of_stronglyMeasurable_left hg (h₂.integrable_mul hd)
    (hd.integrable (by norm_num))
  exact (integral_condExp hm₀ (f := g * d) (μ := unifiedMeasure)).symm.trans (integral_congr_ae he)

include hm₀ hd hobs hy in
private theorem projection_mse :
    let z := unifiedMeasure[d | m]
    mse d y = mse d z + mse z y := by
  intro z
  let g := z - y
  have hz : MemLp z 2 unifiedMeasure := hd.condExp (by norm_num)
  have hg := hz.sub hy
  have hm := hg.integrable_mul hd
  have hm' := hg.integrable_mul hz
  have e (p) : (d p - y p)^2 =
      ((d p - z p)^2 + (z p - y p)^2) +
        2 * ((g*d) p - (g*z) p) := by
    simp only [g,Pi.mul_apply,Pi.sub_apply]
    ring
  have cross : (∫ p, (g*d) p ∂unifiedMeasure) = ∫ p, (g*z) p ∂unifiedMeasure :=
    projection hm₀ hd hobs hy
  unfold mse
  simp_rw [e]
  have h₁ : Integrable (fun p => (d p - z p)^2 + (z p - y p)^2) unifiedMeasure :=
    (hd.sub hz).integrable_sq.add hg.integrable_sq
  have h₂ : Integrable (fun p => 2 * ((g*d) p - (g*z) p)) unifiedMeasure :=
    (hm.sub hm').const_mul 2
  rw [integral_add h₁ h₂,
    integral_add (f := fun p => (d p - z p)^2) (g := fun p => (z p - y p)^2)
      (hd.sub hz).integrable_sq hg.integrable_sq,integral_const_mul,
    integral_sub hm hm',cross,sub_self,mul_zero,add_zero]

end Projection

/-- Only the excess squared loss over the Bayes risk is estimation
error. The remaining conditional variance can be large even for an
exact filter. This identity uses the actual sender observation field. -/
theorem bayes_mse (π τ : Policy dep la c kn) (f : Prediction dep la c hk b) :
    let d := difference dep la c L n π τ
    let z := (bayes dep la c L n hk b π τ).readout
    mse d f.readout = mse d z + mse z f.readout :=
  projection_mse (information_le dep la c hk b) (difference_memLp dep la c L n π τ)
    f.observable f.square

/-- The state retained by the live controller after ingesting the
handover. This is one specific compression of its local history. -/
@[instance_reducible] def memory : MeasurableSpace (UnifiedSpace H R) :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (fun p => runTightHost (AlgConfig.ofDeployment dep)
    (tightParamsOfDeployment dep la c kn) dep.sender
    ((handoverView dep la c hk b p).map toAlgEvent)) inferInstance

theorem memory_le : memory dep la c hk b ≤ information dep la c hk b := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have e := (measurable_tightState (AlgConfig.ofDeployment dep)
    (tightParamsOfDeployment dep la c kn) dep.sender).comap_le
  have h := MeasurableSpace.comap_mono (g := handoverView dep la c hk b) e
  rw [MeasurableSpace.comap_comp] at h
  exact h

/-- A readout restricted to the controller state pays two separate
squared errors. The first measures information discarded by the state,
the second measures how well the readout uses what remains. -/
theorem memory_mse (π τ : Policy dep la c kn) (f : Prediction dep la c hk b)
    (hf : StronglyMeasurable[memory dep la c hk b] f.readout) :
    let d := difference dep la c L n π τ
    let z := (bayes dep la c L n hk b π τ).readout
    let r := unifiedMeasure[d | memory dep la c hk b]
    mse d f.readout - mse d z = mse z r + mse r f.readout := by
  intro d z r
  have hd := difference_memLp dep la c L n π τ
  have hm := memory_le dep la c hk b
  let g : Prediction dep la c hk b :=
    ⟨r,(show StronglyMeasurable[memory dep la c hk b] r from
      stronglyMeasurable_condExp).mono hm,hd.condExp (by norm_num)⟩
  have hp : mse d f.readout = mse d r + mse r f.readout :=
    projection_mse (hm.trans (information_le dep la c hk b)) hd hf f.square
  have he : mse d r = mse d z + mse z r := bayes_mse dep la c L n hk b π τ g
  rw [hp,he,add_assoc,add_sub_cancel_left]

omit [DecidableEq H] [Fintype H] in
private theorem mean_le_rms (x : UnifiedSpace H R → ℝ) (h : MemLp x 2 unifiedMeasure) :
    (∫ p, x p ∂unifiedMeasure) ≤ Real.sqrt (∫ p, x p ^ 2 ∂unifiedMeasure) := by
  let a := ∫ p, x p ∂unifiedMeasure
  have hx := h.integrable (by norm_num)
  have h0 : 0 ≤ ∫ p, (x p ^ 2 - (2*a) * x p) + a^2 ∂unifiedMeasure :=
    integral_nonneg fun p => by
      change 0 ≤ x p ^ 2 - 2*a*x p + a^2
      linarith only [sq_nonneg (x p - a)]
  have hi : Integrable (fun p => x p^2 - (2*a) * x p) unifiedMeasure :=
    h.integrable_sq.sub (hx.const_mul (2*a))
  rw [integral_add hi (integrable_const (a^2)),
    integral_sub h.integrable_sq (hx.const_mul _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at h0
  apply Real.le_sqrt_of_sq_le
  unfold a at h0
  linarith only [h0]

/-- A signed forecast of the effect of forcing the chosen action, plus
the root excess MSE of that forecast. Retain the sign until after the
expectation to credit decisions predicted to be better. -/
def forecastCharge (π τ : Policy dep la c kn) (f : Prediction dep la c hk b) : ℝ≥0∞ :=
  let d := difference dep la c L n π τ
  let z := (bayes dep la c L n hk b π τ).readout
  ENNReal.ofReal ((∫ p, f.readout p ∂unifiedMeasure) +
    Real.sqrt (mse d f.readout - mse d z))

theorem price_sub_le_forecast (π τ : Policy dep la c kn) (f : Prediction dep la c hk b) :
    price dep la c L n π.val - price dep la c L n τ.val ≤
      forecastCharge dep la c L n hk b π τ f := by
  let d := difference dep la c L n π τ
  let z := bayes dep la c L n hk b π τ
  have he : (∫ p, z.readout p ∂unifiedMeasure) = ∫ p, d p ∂unifiedMeasure :=
    integral_condExp (information_le dep la c hk b)
  have h := mean_le_rms (z.readout - f.readout) (z.square.sub f.square)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (z.square.integrable (by norm_num)) (f.square.integrable (by norm_num)),he] at h
  rw [price_sub]
  dsimp only [forecastCharge]
  rw [bayes_mse dep la c L n hk b π τ f,add_sub_cancel_left]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp h)

theorem forecastCharge_bayes (π τ : Policy dep la c kn) :
    forecastCharge dep la c L n hk b π τ (bayes dep la c L n hk b π τ) =
      price dep la c L n π.val - price dep la c L n τ.val := by
  rw [price_sub]
  dsimp only [forecastCharge,bayes]
  rw [sub_self,Real.sqrt_zero,add_zero,integral_condExp (information_le dep la c hk b)]

/-- For each possible alternative, compare against the best continuation
with our prescription fixed. There is no requirement that a best
continuation exist. Both optimizations are outside the expectation. -/
def senderCharge (f : Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk b) :
    ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : before dep la c hk b τ,
    ⨅ π, ⨅ _ : afterAction dep la c hk b (live dep la c hk) π,
      forecastCharge dep la c L n hk b π τ (f π τ)

theorem senderLoss_le_charge
    (f : Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk b) :
    senderLoss dep la c L n hk b ≤ senderCharge dep la c L n hk b f := by
  unfold senderLoss value senderCharge
  simp only [ENNReal.sub_iInf]
  refine iSup_mono fun τ => iSup_mono fun _ => le_iInf fun π => le_iInf fun hπ => ?_
  have hc : chosenValue dep la c L n hk b ≤ price dep la c L n π.val :=
    iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
  exact (tsub_le_tsub hc le_rfl).trans (price_sub_le_forecast dep la c L n hk b π τ (f π τ))

private theorem iInf_sub_finite {ι : Sort*} (f : ι → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (⨅ i, f i - a) = (⨅ i, f i) - a := by
  refine le_antisymm ?_ (le_iInf fun i => tsub_le_tsub (iInf_le _ i) le_rfl)
  by_cases h : a ≤ ⨅ i, f i
  · apply ENNReal.le_of_add_le_add_right ha
    rw [ENNReal.iInf_add,tsub_add_cancel_of_le h]
    exact le_iInf fun i => iInf_le_of_le i (tsub_add_cancel_of_le (h.trans (iInf_le f i))).le
  · rw [le_iInf_iff, not_forall] at h
    obtain ⟨i,hi⟩ := h
    exact iInf_le_of_le i ((tsub_eq_zero_of_le (le_of_not_ge hi)).trans_le bot_le)

/-- With exact conditional predictions, no relaxation is introduced
by this estimation and control split, even without attained infima. -/
theorem senderCharge_bayes :
    senderCharge dep la c L n hk b (bayes dep la c L n hk b) = senderLoss dep la c L n hk b := by
  unfold senderCharge senderLoss value
  simp only [forecastCharge_bayes,ENNReal.sub_iInf]
  refine iSup_congr fun τ => iSup_congr fun _ => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  simp_rw [iInf_sub_finite _ ht]
  rfl

/-- An unconditional end-to-end inequality for any family of local
predictions. Each label concerns a pair of closed loops, including all
six costs. The controller and forecasts receive no prior draw. Computing
or bounding the continuation searches and Bayes risks remains open. -/
theorem excess_le_forecasts (B : ℕ → ℕ)
    (f : ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j)
    {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    limsup (fun k => losses dep la c L k hk (B k)
      (fun j => senderCharge dep la c L k hk j (f k j))) atTop := by
  refine (excess_le_losses dep la c L hk B hτ).trans (limsup_le_limsup ?_)
  filter_upwards with k
  exact add_le_add (add_le_add (add_le_add le_rfl (sum_le_sum fun j _ =>
    add_le_add (senderLoss_le_charge dep la c L k hk j (f k j)) le_rfl)) le_rfl) le_rfl


/-! ## Recovering all charges as the common history grows -/

section Settlement
omit [DecidableEq H] [Fintype H]

private theorem first_eq {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∃ k, P k) (he : ∀ i ≤ Nat.find h, Q i ↔ P i) :
    ∃ h' : ∃ k, Q k, Nat.find h' = Nat.find h := by
  have hq := (he _ le_rfl).mpr (Nat.find_spec h)
  exact ⟨⟨_,hq⟩,(Nat.find_eq_iff _).mpr
    ⟨hq,fun i hi e => Nat.find_min h hi ((he i hi.le).mp e)⟩⟩

private theorem eventually_prefix {α : Type} {x : ℕ → α} {y : ℕ → ℕ → α}
    (h : ∀ k, ∀ᶠ i in atTop, y i k = x k) (N : ℕ) :
    ∀ᶠ i in atTop, ∀ j ≤ N, y i j = x j := by
  have e : ∀ᶠ i in atTop, ∀ j ∈ range (N+1), y i j = x j :=
    (eventually_all_finite (range (N+1)).finite_toSet).mpr fun j _ => h j
  exact e.mono fun i hi j hj => hi j (mem_range.mpr (Nat.lt_succ_of_le hj))

private theorem last_eq {x y : ℕ → Option ℝ} (N : ℕ) (h : ∀ k ≤ N, y k = x k) :
    Nat.findGreatest (fun j => (y j).isSome) N = Nat.findGreatest (fun j => (x j).isSome) N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Nat.findGreatest_succ,Nat.findGreatest_succ,h _ le_rfl,ih fun k hk => h k (by omega)]

private theorem missed_eq {x y : ℕ → Option ℝ} (k : ℕ) (h : ∀ j ≤ k, y j = x j) :
    missedAt y k = missedAt x k := by
  have e : (∃ j < k, (y j).isSome) ↔ ∃ j < k, (x j).isSome := by
    exact exists_congr fun j => and_congr_right fun hj => by rw [h j hj.le]
  have last := last_eq (x := x) (y := y) (k-1) fun j hj => h j (by omega)
  unfold missedAt
  rw [h k le_rfl]
  simp only [e,last,h _ ((Nat.findGreatest_le (k-1)).trans (Nat.sub_le k 1))]

private theorem playTime_stable (out : ℕ → Time) {x : ℕ → Option ℝ} {y : ℕ → ℕ → Option ℝ}
    (h : ∀ k, ∀ᶠ i in atTop, y i k = x k) (m : ℕ) (ht : playTime out x m ≠ none) :
    ∀ᶠ i in atTop, playTime out (y i) m = playTime out x m := by
  unfold playTime at ht ⊢
  split at ht
  next hx =>
    filter_upwards [eventually_prefix h (Nat.find hx + 1)] with i hi
    have e (j) (hj : j ≤ Nat.find hx) : Covers (y i) j m ↔ Covers x j m := by
      unfold Covers
      rw [hi j (by omega),hi (j+1) (by omega)]
    obtain ⟨hy,he⟩ := first_eq hx e
    rw [dite_eq_left hy,dite_eq_left hx,he,hi _ (Nat.le_succ _),hi _ le_rfl]
  next => exact False.elim (ht rfl)

variable (w : World H R) {x : Fin R → ℕ → Option ℝ}
  {y : ℕ → Fin R → ℕ → Option ℝ}
  (h : ∀ r k, ∀ᶠ i in atTop, y i r k = x r k)

include h in
private theorem roughness_stable (r : Fin R) (k : ℕ) :
    ∀ᶠ i in atTop, w.roughnessCost x r k ≤ w.roughnessCost (y i) r k := by
  by_cases hx : ∃ j, k < j ∧ PlaysContinuously (x r) j
  · filter_upwards [eventually_prefix (y := fun i => y i r) (h r) (Nat.find hx + 1),
      h r k,h r (k+1)] with i hi hk hk'
    have e (j) (hj : j ≤ Nat.find hx) :
        k < j ∧ PlaysContinuously (y i r) j ↔ k < j ∧ PlaysContinuously (x r) j := by
      unfold PlaysContinuously
      rw [hi j (by omega),hi (j+1) (by omega)]
    obtain ⟨hy,he⟩ := first_eq hx e
    unfold World.roughnessCost nextContinuous
    rw [dite_eq_left hy,dite_eq_left hx,he]
    have eq (j) (a : y i r j = x r j) (b : y i r (j+1) = x r (j+1)) :
        w.speed (y i) r j = w.speed x r j := by
      unfold World.speed
      rw [a,b]
    rw [eq k hk hk']
    cases w.speed x r k
    · exact le_rfl
    · simp only [eq (Nat.find hx) (hi _ (Nat.le_succ _)) (hi _ le_rfl),le_refl]
  · filter_upwards with i
    have he : nextContinuous (x r) k = none := dite_eq_right hx
    unfold World.roughnessCost
    rw [he]
    cases w.speed x r k <;> exact bot_le

include h in
private theorem outputs_stable (r : Fin R) (k : ℕ) :
    ∀ᶠ i in atTop, w.roughnessCost x r k ≤ w.roughnessCost (y i) r k ∧
      missedAt (y i r) k = missedAt (x r) k ∧
      discontinuityAt (y i r) k = discontinuityAt (x r) k := by
  filter_upwards [roughness_stable w h r k,
    eventually_prefix (y := fun i => y i r) (h r) k,h r (k+1)] with i hr he he'
  refine ⟨hr,missed_eq k he,?_⟩
  unfold discontinuityAt PlaysContinuously
  rw [he k le_rfl,he']

include h in
private theorem frames_stable (m : ℕ) :
    ∀ᶠ i in atTop, w.syncCost x m ≤ w.syncCost (y i) m ∧
      w.latencyCost x m ≤ w.latencyCost (y i) m ∧ w.trackingCost x m ≤ w.trackingCost (y i) m := by
  have ha : ∀ᶠ i in atTop, ∀ r, w.playTime x r m ≠ none →
      w.playTime (y i) r m = w.playTime x r m := by
    refine eventually_all.mpr fun r => ?_
    by_cases e : w.playTime x r m = none
    · exact Eventually.of_forall fun _ h' => False.elim (h' e)
    exact (playTime_stable _ (y := fun i => y i r) (h r) m e).mono fun _ he _ => he
  filter_upwards [ha] with i hi
  refine ⟨mul_le_mul_right (sum_le_sum fun q _ => ?_) _,
    mul_le_mul_right (sum_le_sum fun r _ => ?_) _,mul_le_mul_right (sum_le_sum fun r _ => ?_) _⟩
  · by_cases h₁ : w.playTime x q.1 m = none
    · rw [pairCost_eq_zero_of_playTime_none_left _ _ _ _ _ h₁]
      exact bot_le
    by_cases h₂ : w.playTime x q.2 m = none
    · rw [pairCost_eq_zero_of_playTime_none_right _ _ _ _ _ h₂]
      exact bot_le
    unfold World.pairCost
    rw [hi q.1 h₁,hi q.2 h₂]
  · by_cases e : w.playTime x r m = none
    · rw [latencyAt_eq_zero_of_playTime_none _ _ _ _ e]
      exact bot_le
    unfold World.latencyAt World.latency
    rw [hi r e]
  · by_cases e : w.playTime x r m = none
    · rw [trackingAt_eq_zero_of_playTime_none _ _ _ _ e]
      exact bot_le
    unfold World.trackingAt World.latency
    rw [hi r e]

end Settlement


omit [Fintype H] in
/-- Matching every fixed output eventually preserves every positive
charge in a fixed horizon. A previously absent crossing or smooth step
can add a charge, which is why only a lower inequality is asserted. -/
private theorem accrued_stable (p : UnifiedSpace H R) (T : Time)
    {x : Fin R → ℕ → Option ℝ} {y : ℕ → Fin R → ℕ → Option ℝ}
    (h : ∀ r k, ∀ᶠ i in atTop, y i r k = x r k) :
    ∀ᶠ i in atTop, (unifiedWorld dep p).accruedCost x c T ≤
      (unifiedWorld dep p).accruedCost (y i) c T := by
  let w := unifiedWorld dep p
  have hf : ∃ m, T ≤ (unifiedWorld dep p).source.capture m := by
    obtain ⟨m,hm⟩ := exists_nat_gt (dep.rate * Real.exp maxClockLogRate * T)
    exact ⟨m,le_of_not_gt fun ht => hm.not_ge
      (Adaptive.Unified.unifiedWorld_capture_lt_bound dep p ht).le⟩
  have ho := unifiedWorld_output_exists dep p T
  have f := (eventually_all_finite (range (Nat.find hf)).finite_toSet).mpr
    (fun m _ => frames_stable w h m)
  have o := eventually_all.mpr fun r => (eventually_all_finite
    (range (Nat.find (ho r))).finite_toSet).mpr (fun k _ => outputs_stable w h r k)
  filter_upwards [f,o] with i fi oi
  simp only [World.accruedCost,World.accruedFrames_eq_sum _ _ hf,
    World.accruedOutputs_eq_sum _ _ ho]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact mul_le_mul_right (sum_le_sum fun j hj => mul_le_mul_left (fi j hj).1 _) _
  · exact mul_le_mul_right (sum_le_sum fun j hj => mul_le_mul_left (fi j hj).2.1 _) _
  · exact mul_le_mul_right (sum_le_sum fun j hj => mul_le_mul_left (fi j hj).2.2 _) _
  · exact mul_le_mul_right (mul_le_mul_right (sum_le_sum fun r _ =>
      sum_le_sum fun k hk' => (oi r k hk').1) _) _
  · exact mul_le_mul_right (mul_le_mul_right (sum_le_sum fun r _ =>
      sum_le_sum fun k hk' => by rw [(oi r k hk').2.1]) _) _
  · exact mul_le_mul_right (mul_le_mul_right (sum_le_sum fun r _ =>
      sum_le_sum fun k hk' => by rw [(oi r k hk').2.2]) _) _

variable (seq : ℕ → Policy dep la c kn) (hs : ∀ j, before dep la c hk j (seq j))

include hs in
private theorem plays_stable (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    ∀ᶠ i in atTop, (seq i).val.plays (unifiedWorld dep p) la r k =
      (unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r k := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let request (τ : CodedSolution H R (AlgMsg H R ℝ)) (j : ℕ) :=
    k < (w.speaker r).first ((τ.states w la j).askedNext r)
  have h : ∃ j, request σ j := by
    obtain ⟨j,hj,_⟩ := unifiedTightSolution_exists_asked_step dep la c hk p la r (k+1)
    refine ⟨j,?_⟩
    unfold request σ w
    rw [hj]
    exact ((unifiedWorld dep p).speaker r).first_strictMono.id_le _
  filter_upwards [eventually_ge_atTop (Nat.find h)] with i hi
  have agree (j) (hj : j ≤ Nat.find h) : (seq i).val.states w la j = σ.states w la j :=
    (hs i).1 p j (hj.trans (hi.trans ((handover_strict dep la c hk p).id_le i)))
  have e (j) (hj : j ≤ Nat.find h) : request (seq i).val j ↔ request σ j := by
    unfold request
    rw [agree j hj]
  obtain ⟨h',eq⟩ := first_eq h e
  change (seq i).val.plays w la r k = σ.plays w la r k
  unfold CodedSolution.plays
  rw [dite_eq_left h',dite_eq_left h,eq,agree _ le_rfl]

include hs in
private theorem price_le_liminf :
    price dep la c L n (unifiedTightSolution dep la c kn) ≤
      liminf (fun j => price dep la c L n (seq j).val) atTop := by
  refine le_trans ?_ (lintegral_liminf_le fun j =>
    measurable_clipped dep la c _ L n (seq j).property)
  refine lintegral_mono fun p => le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [accrued_stable dep c p n (plays_stable dep la c hk seq hs p)] with j hj
  exact min_le_min le_rfl (ENNReal.div_le_div_right hj _)

/-- Even for charges settled after the horizon, the best continuation
value tends to the actual cost as the shared history grows. The
continuation may change with the cutoff. No uniform drain time is used. -/
theorem price_eq_iSup_value :
    price dep la c L n (unifiedTightSolution dep la c kn) =
      ⨆ i, value dep la c L n hk i := by
  refine le_antisymm ?_ (iSup_le fun i => (value_order dep la c L n hk i).2.2.2)
  by_contra! h
  obtain ⟨a,h₁,h₂⟩ := exists_between h
  have low (i) : ∃ π, before dep la c hk i π ∧ price dep la c L n π.val < a := by
    by_contra! hnone
    exact h₁.not_ge ((show a ≤ value dep la c L n hk i from
      le_iInf fun τ => le_iInf (hnone τ)).trans (le_iSup _ i))
  choose π hπ hp using low
  refine h₂.not_ge ((price_le_liminf dep la c L n hk π hπ).trans
    (liminf_le_of_le (by isBoundedDefault) fun z hz => ?_))
  obtain ⟨i,hi⟩ := hz.exists
  exact hi.trans (hp i).le


/-- The whole sequence of handover decisions for one accrual horizon.
Each term is a difference of *rates* with the same denominator. The
infinite sum is taken before the long-run limit. -/
def allLosses (sender : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    (∑' j, (sender j + betweenLoss dep la c L n hk j)) +
    excess dep la c L n (unifiedTightSolution dep la c kn)

/-- Exact full-prior identity with the terminal loss eliminated. -/
theorem allLosses_balance :
    let σ := unifiedTightSolution dep la c kn
    price dep la c L n σ + excess dep la c L n σ =
      root dep la c kn.speedBound L n +
        allLosses dep la c L n hk (senderLoss dep la c L n hk) := by
  dsimp only [allLosses]
  rw [← add_assoc,← add_assoc,ENNReal.tsum_eq_iSup_nat,ENNReal.add_iSup,
    price_eq_iSup_value dep la c L n hk]
  simp_rw [telescope]

/-- The exact comparison to the best admissible capped prefix is no
larger than the playback price minus the physical arrival bound. -/
theorem allLosses_le_arrival_gap :
    allLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      price dep la c L n (unifiedTightSolution dep la c kn) +
        excess dep la c L n (unifiedTightSolution dep la c kn) -
        (∫⁻ p, Arrival.prefixRate dep p la c n kn.speedBound ∂unifiedMeasure) := by
  have h := arrival_le_root dep la c kn.speedBound L n hk.speedBound_nonneg hk.speedBound_lt_one
  have fin : root dep la c kn.speedBound L n ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) ((root_le dep la c _ L n
      (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg)).trans (price_le_cap ..))
  rw [allLosses_balance dep la c L n hk]
  exact le_trans (ENNReal.add_sub_cancel_left fin).ge (tsub_le_tsub le_rfl h)

/-- Full-prior bound with no terminal remainder and no assumption
about a learned predictor's accuracy. The initial policy restriction,
intervening decisions, estimation errors and clipping tail remain
explicit. Use the paired Bayes readouts to recover the exact sender
terms by `senderCharge_bayes`. -/
theorem excess_le_all_forecasts
    (f : ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j)
    {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    limsup (fun k => allLosses dep la c L k hk
      (fun j => senderCharge dep la c L k hk j (f k j))) atTop := by
  rw [tsub_le_iff_left,avg_eq dep la c kn.speedBound L
    (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg)]
  have h := (le_max_right _ _).trans (floor_le_leastExpectedCost dep la c kn.speedBound L hτ)
  refine le_trans ?_ ((limsup_add_le_of_nat _ _).trans (add_le_add h le_rfl))
  refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
  rw [allLosses_balance dep la c L k hk]
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl
    (tsum_le_tsum fun j => add_le_add
      (senderLoss_le_charge dep la c L k hk j (f k j)) le_rfl)) le_rfl)

end Unisono.Solutions.Tight.Bellman
