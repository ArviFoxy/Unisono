-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Service

/-!
# First covers and timing on the same source frame

A continuous play step can cross more than one source frame. Discount
the credit for each distinct crossing by the maximum playback speed.
Charge the three timing costs on that frame against this credit before
integration. The comparison uses rendered output, so misses at late
callbacks are already included. Only a fixed number of crossings at
the end of the prefix can borrow credit from future output.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.CrossingBalance
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified
open CleanWindows

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn)

local notation "U" => UnifiedSpace H R
local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "M" => (c.missed : ℝ)
local notation "invR" => (R : ℝ≥0∞)⁻¹
local notation "frames" t:max p:max => range (Nat.find (capture_end dep p t))
local notation "live" p:max n:max => ProbeGrid.active dep la c kn p n

variable (kn) in
/-- A single credit per listener and source frame. The timing price is
weighted by capture duration. The credit is in output samples. -/
def value (p : U) (n : ℕ) : ℝ≥0∞ :=
  invR * ENNReal.ofReal (M * RequestBuffer.crossingSlots kn.speedBound (live p n).card)

local notation "credit" => value dep la c kn
local notation "unitCost" => ENNReal.ofReal (M / (1 + kn.speedBound))
local notation "tailCost" => ENNReal.ofReal (M * crossingEdge dep kn)
local notation "edge" => (invR * ∑ _j : Fin R, tailCost)

omit pop in
private theorem count_price (k : ℕ) :
    ENNReal.ofReal (M * RequestBuffer.crossingSlots kn.speedBound k) =
      k * unitCost := by
  change ENNReal.ofReal (M * ((k : ℝ) / (1 + kn.speedBound))) = _
  rw [show M * ((k : ℝ) / (1 + kn.speedBound)) = k * (M / (1 + kn.speedBound)) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

private theorem sum_value (t : Time) (p : U) :
    (∑ n ∈ frames t p, credit p n) =
      invR * ∑ j, ENNReal.ofReal (M * RequestBuffer.crossingSlots kn.speedBound
        (heardFrames dep la c kn p j t)) := by
  simp only [value,← mul_sum,count_price c]
  refine congrArg (invR * ·) ?_
  calc
    _ = ∑ n ∈ frames t p, ∑ j : Fin R, if j ∈ live p n then unitCost else 0 := by
      simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,Coverage.heard_eq]

variable [Fintype H]

/-- The shared crossing estimate can only exceed the value of actual
playback by a boundary independent of the number of gaps and of time. -/
theorem value_le_rendered (t : Time) (p : U) :
    (∑ n ∈ frames t p, credit p n) ≤ revenue dep la c hk false t p + edge := by
  rw [sum_value dep la c,revenue,← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  rw [Coverage.earned_plays dep la c hk]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (heardFrames_le_plays dep la c hk p j t) c.missed.coe_nonneg)).trans
      (by rw [mul_add]; exact ENNReal.ofReal_add_le)

variable (a b : ℝ)

def charge (p : U) (n : ℕ) : ℝ≥0∞ :=
  Readout.readingBill dep la c hk p a b n *
    ENNReal.ofReal ((W p).source.capture (n+1) - (W p).source.capture n)

local notation "price" => charge dep la c hk a b

/-- Sum only the part of the timing bound above the value of each frame. -/
def excess (t : Time) (p : U) : ℝ≥0∞ :=
  ∑ n ∈ frames t p, (price p n - credit p n)

/-- The part still available to pay for device errors, speed changes and skips. -/
def saved (t : Time) (p : U) : ℝ≥0∞ :=
  ∑ n ∈ frames t p, (credit p n - price p n)

local notation "due" => excess dep la c hk a b
local notation "spare" => saved dep la c hk a b
local notation "reading" => Readout.readingPrefix dep la c hk a b

theorem balance (t : Time) (p : U) :
    reading t p + spare t p = (∑ n ∈ frames t p, credit p n) + due t p := by
  rw [Readout.readingPrefix,World.accruedFrames_eq_sum _ _ (capture_end dep p t),
    saved,excess,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold charge
  rw [add_tsub_eq_max,add_tsub_eq_max,max_comm]

local notation "played" p:max => CodedSolution.plays (S) (W p) la
local notation "silent" p:max => CodedSolution.plays (Z) (W p) la
local notation "motion" t:max p:max =>
  (c.roughness * World.accruedOutputs (W p) (World.roughnessCost (W p) (played p)) t)
local notation "skips" => skipPrefix dep la c (kn := kn)
local notation "rough" => c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn)
local notation "jump" => Pace.jumpRate dep la c kn
local notation "μ" => (unifiedMeasure : Measure U)
local notation "mean" f:max => fun t => ∫⁻ p, f t p ∂μ

/-- Both positive parts are taken on each frame before taking expectations. -/
def excessRate : ℝ≥0∞ := longRun (mean due)

def savedRate : ℝ≥0∞ :=
  liminf (fun t => (∫⁻ p, spare t p ∂μ) / ENNReal.ofReal t) atTop

variable (kn) in
/-- Costs outside the per-frame balance. The receiver is credited only
after erasing late commands, so no further callback fee is needed. -/
def fixed : ℝ≥0∞ := Readout.deviceRate dep c kn a b + (rough + jump)

local notation "debits" => excessRate dep la c hk a b
local notation "savings" => savedRate dep la c hk a b
local notation "allowance" => fixed dep la c kn a b
local notation "total" => CodedSolution.avgExpectedCost unifiedMeasure (W) (S) la c
local notation "baseline" => CodedSolution.avgExpectedCost unifiedMeasure (W) (Z) la c

private theorem prefix_bound (hR : 0 < R) (t : Time) (p : U) {d : ℝ≥0∞}
    (h : frameBill c (W p) (played p) t ≤ d + reading t p) :
    (W p).accruedCost (played p) c t + spare t p ≤
    (W p).accruedCost (silent p) c t + (d + (motion t p + (skips t p + due t p))) + edge := by
  have hr : revenue dep la c hk false t p ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by positivity))
    (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  have hs : reading t p + spare t p ≤ revenue dep la c hk false t p + edge + due t p :=
    (balance dep la c hk a b t p).le.trans (add_le_add (value_le_rendered dep la c hk t p) le_rfl)
  apply (ENNReal.add_le_add_iff_right hr).mp
  rw [add_right_comm,cost_identity dep la c hk t p]
  change _ + (frameBill c (W p) (played p) t + motion t p + skips t p) + spare t p ≤ _
  refine (add_le_add (add_le_add le_rfl (add_le_add (add_le_add h le_rfl) le_rfl)) le_rfl).trans ?_
  calc
    _ = (W p).accruedCost (silent p) c t + (d + (motion t p + skips t p)) +
        (reading t p + spare t p) := by ac_rfl
    _ ≤ _ := (add_le_add le_rfl hs).trans_eq (by ac_rfl)

omit pop [Fintype H] in
private theorem edge_finite (hR : 0 < R) : edge ≠ ⊤ := ENNReal.mul_ne_top
  (ENNReal.inv_ne_top.mpr (by positivity))
  (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)

local notation "base" => silencePrefix dep la c
local notation "overrun" t:max => (∫⁻ p, due t p ∂μ)
local notation "unused" t:max => (∫⁻ p, spare t p ∂μ)

private theorem saved_le (t : Time) : unused t ≤ base t + edge := by
  refine le_trans ?_ (add_le_add (expected_le dep la c hk false t) le_rfl)
  rw [expected_eq]
  refine (lintegral_mono (g := fun p => revenue dep la c hk false t p + edge)
    (fun p => (sum_le_sum (fun _ _ => tsub_le_self ..)).trans
      (value_le_rendered dep la c hk t p))).trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]

/-- Match the expected loss and credit at the same horizon. An expensive
draw still counts in full even if other draws have a surplus. -/
def joint (t : Time) : ℝ≥0∞ := base t + overrun t - unused t

def jointRate : ℝ≥0∞ := longRun (joint dep la c hk a b)

local notation "matched" => jointRate dep la c hk a b

/-- Matching the horizons never worsens the estimate. The possible
overshoot of the credit past silence costs only the fixed boundary. -/
theorem jointRate_add_saved_le (hR : 0 < R) :
    matched + savings ≤ baseline + debits := by
  have hi (t : Time) : joint dep la c hk a b t +
      (0 * ENNReal.ofReal t + 1 * unused t) ≤ base t + overrun t + edge := by
    rw [zero_mul,zero_add,one_mul,joint,tsub_add_eq_max]
    exact max_le (le_add_right le_rfl) ((saved_le dep la c hk a b t).trans
      (add_le_add (le_add_right le_rfl) le_rfl))
  have hu := Service.sustain hi
  rw [one_mul,zero_add] at hu
  refine hu.trans ((Callback.drop_constant (edge_finite dep c (kn := kn) hR)
    (b := fun t => base t + overrun t) (fun _ => le_rfl)).trans (longRun_add_le _ _))

variable {a b}

private theorem price_prefix (hR : 0 < R)
    {f : Time → U → ℝ≥0∞} (hm : ∀ t, Measurable (f t))
    (ht : ∀ t p, frameBill c (W p) (played p) t ≤ f t p + reading t p) (t : Time) :
    spent dep la c (kn := kn) t ≤ joint dep la c hk a b t +
      (∫⁻ p, f t p + (motion t p + skips t p) ∂μ) + edge := by
  let cost := fun p => f t p + (motion t p + skips t p)
  have hc : Measurable cost := (hm t).add ((Pace.measurable_rough dep la c (kn := kn) t).add
    (SlotChoice.measurable_skips dep la c (kn := kn) t))
  have hs : unused t ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨silencePrefix_finite dep la c t,edge_finite dep c hR⟩)
    (saved_le dep la c hk a b t)
  apply (ENNReal.add_le_add_iff_right hs).mp
  refine (le_lintegral_add ..).trans ((lintegral_mono
    (fun p => prefix_bound dep la c hk a b hR t p (ht t p))).trans ?_)
  simp only [← add_assoc (motion t _), ← add_assoc (f t _) _ (due t _)]
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_add_left ((unified_silence_unifiedCompared dep la c
      kn.speedBound).measurableAccrued t),lintegral_add_left hc]
  change base t + ((∫⁻ p, cost p ∂μ) + overrun t) + edge ≤ _
  rw [← add_assoc,add_right_comm (base t),add_right_comm _ edge,add_right_comm _ _ (unused t)]
  exact add_le_add (add_le_add le_tsub_add le_rfl) le_rfl

/-- Full networked law. No separate charges for late delivery or
erased commands remain after using actual rendered output. -/
theorem controller_le_joint (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    total ≤ matched + allowance := by
  obtain ⟨f,hm,hr,ht⟩ := Readout.reading_split dep la c hk hR ha hb
  let cost := fun t p => f t p + (motion t p + skips t p)
  have hc : longRun (mean cost) ≤ allowance :=
    (Pace.bill_add_le dep la c hk hm hr skips).trans
      (add_le_add le_rfl (add_le_add le_rfl (Pace.skipRate_le dep la c hk)))
  refine (Callback.drop_constant (edge_finite dep c (kn := kn) hR)
    (a := spent dep la c (kn := kn)) (b := fun t => joint dep la c hk a b t + (mean cost) t)
    (price_prefix dep la c hk hR hm ht)).trans ?_
  exact (longRun_add_le _ _).trans (add_le_add le_rfl hc)

/-- Separate long-run estimates of the two rates also suffice. -/
theorem controller_add_saved_le (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    total + savings ≤ baseline + (allowance + debits) := by
  refine (add_le_add (controller_le_joint dep la c hk hR ha hb) le_rfl).trans ?_
  rw [add_right_comm,add_comm allowance,← add_assoc baseline]
  exact add_le_add (jointRate_add_saved_le dep la c hk a b hR) le_rfl

/-- This test still needs full-prior estimates of both rates. -/
theorem below_silence_of_saved (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (h : allowance + debits < savings) :
    total < (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  by_contra! hle
  exact (ENNReal.add_lt_add_of_le_of_lt
    (unified_silence_avgExpectedCost_lt_top dep la c).ne hle h).not_ge
    (controller_add_saved_le dep la c hk hR ha hb)

/-- The part of betweenLoss settled by the receiver at any handovers.
The same first covers and speed limit are used at every horizon. -/
theorem settledBetween_le_joint (clip : ℝ≥0) (n : ℕ → ℕ) (hR : 0 < R)
    (ha : 0 < a) (hb : 0 < b) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop ≤
      matched + allowance := by
  refine (settledBetween_le_receiver dep la c clip hk n).trans
    (le_trans ?_ (controller_le_joint dep la c hk hR ha hb))
  refine limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  change receiverPrefix dep la c (kn := kn) t p ≤ (W p).accruedCost (played p) c t
  rw [receiverPrefix,serviceExcess,World.accruedCost]
  exact add_le_add le_rfl (tsub_le_self ..)

/-- Charge the full sum of Bellman losses against silence after removing
the comparator floor, with no hypothesis about the rate of delivery. -/
theorem allLosses_le_joint (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R)
    (ha : 0 < a) (hb : 0 < b) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound z pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop ≤
      matched + allowance :=
  (deviceFloor_add_allLosses_le dep la c hk clip hR hz pairs).trans
    (controller_le_joint dep la c hk hR ha hb)

/-- The timing overrun is integrably controlled even if one ignores
every crossing. This fallback only proves finiteness. -/
theorem excessRate_le :
    debits ≤ longRun (mean reading) := by
  refine limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  rw [Readout.readingPrefix,World.accruedFrames_eq_sum _ _ (capture_end dep p t)]
  exact sum_le_sum fun _ _ => tsub_le_self ..

theorem excessRate_finite (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) : debits ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((excessRate_le dep la c hk).trans (Readout.reading_rate_le dep la c hk hR ha hb))

/-- Even the upper rate of unused credit cannot exceed silence.
This also controls the lower rate used for the Bellman comparison. -/
theorem saved_rate_le (hR : 0 < R) : longRun (mean spare) ≤ baseline :=
  Callback.drop_constant (edge_finite dep c (kn := kn) hR) (saved_le dep la c hk a b)

end Unisono.Solutions.Tight.Bellman.CrossingBalance
