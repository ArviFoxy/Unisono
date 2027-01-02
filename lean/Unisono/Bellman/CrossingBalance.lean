-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.RequestBuffer

/-!
# First covers and timing on the same source frame

A continuous play step can cross more than one source frame. Discount
the credit for each distinct crossing by the maximum playback speed.
Charge the three timing costs on that frame against this credit before
integration. The comparison uses rendered output, so misses at late
callbacks are already included. Only a fixed number of crossings at
the end of the prefix can borrow credit from future output.

Alternatively reserve a share of output credit for slots with fresh,
timely delivery. The same rendered slot cannot pay the timing bill
and count in full toward this reserve. The unpaid part is charged on
the frame on which it arises, before averaging over the network.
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

private theorem prefix_bound (hR : 0 < R) (t : Time) (p : U) {d gain loss : ℝ≥0∞}
    (h : frameBill c (W p) (played p) t ≤ d + reading t p)
    (hs : reading t p + gain ≤ revenue dep la c hk false t p + edge + loss) :
    (W p).accruedCost (played p) c t + gain ≤
    (W p).accruedCost (silent p) c t + (d + (motion t p + skips t p) + loss) + edge := by
  have hr : revenue dep la c hk false t p ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by positivity))
    (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  apply (ENNReal.add_le_add_iff_right hr).mp
  rw [add_right_comm,cost_identity dep la c hk t p]
  change _ + (frameBill c (W p) (played p) t + motion t p + skips t p) + gain ≤ _
  refine (add_le_add (add_le_add le_rfl (add_le_add (add_le_add h le_rfl) le_rfl)) le_rfl).trans ?_
  calc
    _ = (W p).accruedCost (silent p) c t + (d + (motion t p + skips t p)) +
        (reading t p + gain) := by ac_rfl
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

private theorem prefix_integral (hR : 0 < R) {f : Time → U → ℝ≥0∞}
    (hm : ∀ t, Measurable (f t))
    (ht : ∀ t p, frameBill c (W p) (played p) t ≤ f t p + reading t p)
    (t : Time) (gain loss : U → ℝ≥0∞)
    (hs : ∀ p, reading t p + gain p ≤ revenue dep la c hk false t p + edge + loss p) :
    spent dep la c (kn := kn) t + (∫⁻ p, gain p ∂μ) ≤ base t +
      ((∫⁻ p, f t p + (motion t p + skips t p) ∂μ) + ∫⁻ p, loss p ∂μ) + edge := by
  have hc : Measurable (fun p => f t p + (motion t p + skips t p)) :=
    (hm t).add ((Pace.measurable_rough dep la c (kn := kn) t).add
      (SlotChoice.measurable_skips dep la c (kn := kn) t))
  refine (le_lintegral_add ..).trans ((lintegral_mono
    (fun p => prefix_bound dep la c hk a b hR t p (ht t p) (hs p))).trans ?_)
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_add_left ((unified_silence_unifiedCompared dep la c
      kn.speedBound).measurableAccrued t),lintegral_add_left hc]
  exact le_rfl

private theorem price_prefix (hR : 0 < R)
    {f : Time → U → ℝ≥0∞} (hm : ∀ t, Measurable (f t))
    (ht : ∀ t p, frameBill c (W p) (played p) t ≤ f t p + reading t p) (t : Time) :
    spent dep la c (kn := kn) t ≤ joint dep la c hk a b t +
      (∫⁻ p, f t p + (motion t p + skips t p) ∂μ) + edge := by
  have hs : unused t ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨silencePrefix_finite dep la c t,edge_finite dep c hR⟩)
    (saved_le dep la c hk a b t)
  apply (ENNReal.add_le_add_iff_right hs).mp
  refine (prefix_integral dep la c hk hR hm ht t (spare t) (due t) (fun p =>
    (balance dep la c hk a b t p).le.trans
      (add_le_add (value_le_rendered dep la c hk t p) le_rfl))).trans ?_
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

/-- Loss at already closed callbacks is compulsory. Keep its lower
rate separate from receiver decisions in the Bellman comparison. -/
def closedRate : ℝ≥0∞ :=
  liminf (fun t => callbackMean dep c t / ENNReal.ofReal t) atTop

theorem settledBetween_add_closed_le (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop +
      closedRate dep c ≤ total := by
  refine (add_le_add (settledBetween_le_receiver dep la c clip hk n) le_rfl).trans ?_
  let rx := receiverPrefix dep la c (kn := kn)
  have h (t : Time) : (∫⁻ p, rx t p ∂μ) + (0 * ENNReal.ofReal t + 1 * callbackMean dep c t) ≤
      spent dep la c (kn := kn) t := by
    rw [zero_mul,zero_add,one_mul,callbackMean]
    refine (le_lintegral_add ..).trans (lintegral_mono fun p => ?_)
    change receiverPrefix dep la c (kn := kn) t p + callbackValue dep c t p ≤
      (W p).accruedCost (played p) c t
    rw [receiverPrefix,serviceExcess,add_assoc,
      tsub_add_cancel_of_le (callbackValue_le dep la c (S) t p)]
    exact le_rfl
  have hu := Service.sustain h
  rw [one_mul,zero_add] at hu
  exact hu

/-- The part of betweenLoss settled by the receiver at any handovers.
The same first covers and speed limit are used at every horizon. -/
theorem settledBetween_le_joint (clip : ℝ≥0) (n : ℕ → ℕ) (hR : 0 < R)
    (ha : 0 < a) (hb : 0 < b) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop ≤
      matched + allowance :=
  (le_add_right le_rfl).trans ((settledBetween_add_closed_le dep la c hk clip n).trans
    (controller_le_joint dep la c hk hR ha hb))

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

section Delivery

variable (τ : Fin R → ℝ)

local notation "M₊" => (c.missed : ℝ≥0∞)
local notation "opportunities" => RequestBuffer.selectedFresh dep la c hk τ
local notation "uncertain" => RequestBuffer.unconfirmedFresh dep la c hk τ
local notation "slots" f:max t:max p:max =>
  roomMean (fun j w => (f t j w : ℝ≥0∞)) p

/-- The qualifying slots use the same quota, freshness and deadline
tests as the network guarantee. The shortfall uses only feedback from
offers, so a slot that actually played can be charged conservatively. -/
theorem selected_le_rendered (t : Time) (p : U) :
    M₊ * slots opportunities t p ≤ revenue dep la c hk false t p +
      M₊ * slots uncertain t p := by
  rw [roomMean,revenue,roomMean,mul_left_comm M₊,mul_left_comm M₊,
    ← mul_add,mul_sum _ _ M₊,mul_sum _ _ M₊,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  have h := (RequestBuffer.selectedFresh_le_played dep la c hk τ t j p).trans
    (add_le_add le_rfl (Nat.cast_le.mpr (RequestBuffer.freshIdle_le dep la c hk τ t j p)))
  have hm := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h c.missed.coe_nonneg)
  rw [ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast,
    mul_add] at hm
  refine hm.trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
  rw [ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast]

variable (a b) (s : ℝ≥0∞)

/-- Leave fraction `s` of playback for delivery credit. The other
fraction can be spent only on the corresponding source frame. -/
def timingTail (t : Time) (p : U) : ℝ≥0∞ :=
  ∑ n ∈ frames t p, (price p n - (1 - s) * credit p n)

local notation "unpaid" => timingTail dep la c hk a b s

theorem timingTail_zero (t : Time) (p : U) :
    timingTail dep la c hk a b 0 t p = due t p := by
  simp only [timingTail,tsub_zero,one_mul,excess]

theorem timingTail_one (t : Time) (p : U) :
    timingTail dep la c hk a b 1 t p = reading t p := by
  rw [Readout.readingPrefix,World.accruedFrames_eq_sum _ _ (capture_end dep p t)]
  simp only [timingTail,tsub_self,zero_mul,tsub_zero,charge]

private theorem reading_le (t : Time) (p : U) :
    reading t p ≤ (1 - s) * revenue dep la c hk false t p + edge + unpaid t p := by
  have h : reading t p ≤ (1 - s) * (∑ n ∈ frames t p, credit p n) + unpaid t p := by
    rw [Readout.readingPrefix,World.accruedFrames_eq_sum _ _ (capture_end dep p t),
      timingTail,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => le_add_tsub
  refine h.trans (add_le_add ((mul_le_mul_right (value_le_rendered dep la c hk t p) _).trans ?_)
    le_rfl)
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_mul_left (tsub_le_self ..) edge).trans_eq (one_mul _))

/-- Both residuals use the same prefix. Missing confirmation need
not be independent of the timing error or the delivery history. -/
def reserveDebit (t : Time) (p : U) : ℝ≥0∞ :=
  unpaid t p + s * M₊ * slots uncertain t p

local notation "loss" => reserveDebit dep la c hk a b τ s

def reserveRate : ℝ≥0∞ := longRun (mean loss)

/-- Keep only slots beyond the device's initial cutoff. The offer
history still starts at the original first request, with no reset. -/
def afterStartup (t : Time) (j : Fin R) (p : U) : ℕ :=
  RequestBuffer.idleFor dep la c hk τ t p (fun r k =>
    Service.forcedAt dep la c hk p r k || decide (((W p).speaker r).out k <
      startupCutoff (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r)) j

local notation "recurring" => afterStartup dep la c hk τ

private theorem afterStartup_bounds (t : Time) (p : U) :
    slots uncertain t p ∈ Set.Icc (slots recurring t p)
      (slots recurring t p + startupAllowance dep la c kn p) := by
  unfold roomMean
  constructor
  · refine mul_le_mul_right (sum_le_sum fun j _ => Nat.cast_le.mpr ?_) _
    unfold afterStartup RequestBuffer.unconfirmedFresh RequestBuffer.idleFor
    refine sum_le_sum fun k _ => ?_
    split
    next h =>
      exact le_of_eq (ite_eq_left ⟨h.1,h.2.1,h.2.2.1,
        fun he => h.2.2.2 (Bool.or_eq_true_iff.mpr (.inl he))⟩).symm
    exact Nat.zero_le _
  rw [startupAllowance,← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun j _ =>
    le_trans ?_ (add_le_add le_rfl (sum_le_tsum (range (speakerSampleCount dep p j t))))) _
  unfold afterStartup RequestBuffer.unconfirmedFresh RequestBuffer.idleFor
  dsimp only
  rw [Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  split
  next h =>
    rw [Nat.cast_one]
    by_cases he : ((W p).speaker j).out k <
        startupCutoff (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) j
    · rw [ite_eq_left he]
      exact le_add_left le_rfl
    have ho : Service.forcedAt dep la c hk p j k = false := Bool.eq_false_iff.mpr h.2.2.2
    simp only [he,ho,decide_false,Bool.or_false,Bool.false_eq_true,not_false_eq_true,
      h.1,h.2.1,h.2.2.1,true_and,↓reduceIte,Nat.cast_one,add_zero,le_refl]
  rw [Nat.cast_zero]
  exact zero_le

def recurringDebit (t : Time) (p : U) : ℝ≥0∞ :=
  unpaid t p + s * M₊ * slots recurring t p

/-- Initial waiting can dominate short windows. Its entire contribution
to the feedback deficit fits in one integrable random prefix. This
does not discard any timing charges, even on the first heard frame. -/
theorem reserveRate_eq_recurring (hs : s ≤ 1) :
    reserveRate dep la c hk a b τ s =
      longRun (mean (recurringDebit dep la c hk a b τ s)) := by
  let fee := s * M₊
  have hf : fee ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hs)
    ENNReal.coe_ne_top
  apply le_antisymm
  · have he : (∫⁻ p, fee * startupAllowance dep la c kn p ∂μ) ≠ ⊤ := by
      rw [lintegral_const_mul' _ _ hf]
      exact ENNReal.mul_ne_top hf (startupAllowance_finite dep la c kn)
    apply Callback.drop_constant he
    intro t
    have hm : Measurable (fun p => fee * startupAllowance dep la c kn p) :=
      measurable_const.mul (measurable_startupAllowance dep la c kn)
    rw [← lintegral_add_right _ hm]
    refine lintegral_mono fun p => ?_
    rw [recurringDebit,add_assoc,← mul_add]
    exact add_le_add le_rfl (mul_le_mul_right (afterStartup_bounds dep la c hk τ t p).2 _)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => ?_) _)
  exact add_le_add le_rfl (mul_le_mul_right (afterStartup_bounds dep la c hk τ t p).1 _)

/-- The feedback deficit applies only to the retained share. The
crossing estimate spends the complementary share of the same plays. -/
theorem reserve_payment (hs : s ≤ 1) (t : Time) (p : U) :
    reading t p + s * M₊ * slots opportunities t p ≤
      revenue dep la c hk false t p + edge + loss t p := by
  have h := mul_le_mul_right (selected_le_rendered dep la c hk τ t p) s
  rw [mul_add,← mul_assoc,← mul_assoc s M₊] at h
  refine (add_le_add (reading_le dep la c hk a b s t p) h).trans_eq ?_
  let v := revenue dep la c hk false t p
  have he : (1 - s) * v + s * v = v := by rw [← add_mul,tsub_add_cancel_of_le hs,one_mul]
  unfold reserveDebit
  calc
    _ = ((1 - s) * v + s * v) + edge + (unpaid t p + s * M₊ * slots uncertain t p) := by
      rw [← add_assoc,add_right_comm _ (unpaid t p),add_right_comm _ edge,
        add_assoc _ (unpaid t p)]
    _ = _ := by rw [he]

local notation "residual" => reserveRate dep la c hk a b τ s
local notation "payment" => s * M₊ * Supply.frameRate opportunities

variable {a b s}

private theorem deficit_le_silence (hs : s ≤ 1) (t : Time) (p : U) :
    s * M₊ * slots uncertain t p ≤ (W p).accruedCost (silent p) c t := by
  refine (mul_le_mul_left ((mul_le_mul_left hs M₊).trans_eq (one_mul _)) _).trans ?_
  rw [silence_by_speaker,roomMean,mul_left_comm M₊,mul_sum _ _ M₊]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  rw [ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast]
  refine mul_le_mul_right (Nat.cast_le.mpr ?_) _
  unfold RequestBuffer.unconfirmedFresh RequestBuffer.idleFor
  exact (sum_le_sum fun k _ => show (if _ then 1 else 0 : ℕ) ≤ 1 by split <;> decide).trans_eq
    (by rw [sum_const,card_range,smul_eq_mul,mul_one])

/-- A coarse finiteness bound. Ignoring all payments against timing
and allowing every slot to lack confirmation cannot certify savings. -/
theorem reserveRate_le (hs : s ≤ 1) :
    residual ≤ longRun (mean reading) + baseline := by
  refine le_trans ?_ (longRun_add_le (mean reading) (base))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only [silencePrefix]
  rw [← lintegral_add_right _ ((unified_silence_unifiedCompared dep la c
    kn.speedBound).measurableAccrued t)]
  refine lintegral_mono fun p => add_le_add ?_ (deficit_le_silence dep la c hk τ hs t p)
  rw [Readout.readingPrefix,World.accruedFrames_eq_sum _ _ (capture_end dep p t)]
  exact sum_le_sum fun _ _ => tsub_le_self ..

theorem reserveRate_finite (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) (hs : s ≤ 1) :
    residual ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Readout.reading_rate_le dep la c hk hR ha hb),
        (unified_silence_avgExpectedCost_lt_top dep la c).ne⟩) (reserveRate_le dep la c hk τ hs)

/-- An unconditional comparison with the rate of eligible delivery.
No independence, successful playback rate or gap-length assumption is
used. The fixed crossing edge disappears even on paths with many gaps. -/
theorem controller_add_selected_le (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) (hs : s ≤ 1) :
    total + payment ≤ baseline + (allowance + residual) := by
  obtain ⟨f,hm,hr,ht⟩ := Readout.reading_split dep la c hk hR ha hb
  let cost := fun t p => f t p + (motion t p + skips t p)
  have hc : longRun (mean cost) ≤ allowance :=
    (Pace.bill_add_le dep la c hk hm hr skips).trans
      (add_le_add le_rfl (add_le_add le_rfl (Pace.skipRate_le dep la c hk)))
  let fees := fun t => (mean cost) t + (mean loss) t
  have hf : longRun fees ≤ allowance + residual :=
    (longRun_add_le _ _).trans (add_le_add hc le_rfl)
  let receipts := fun t => Erasure.expectedCount (opportunities t)
  have hs' : s * M₊ ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hs)
    ENNReal.coe_ne_top
  have h (t : Time) : spent dep la c (kn := kn) t +
      (0 * ENNReal.ofReal t + s * M₊ * receipts t) ≤ base t + fees t + edge := by
    rw [zero_mul,zero_add]
    unfold receipts Erasure.expectedCount
    rw [← lintegral_const_mul' _ _ hs']
    exact prefix_integral dep la c hk hR hm ht t _ _ (reserve_payment dep la c hk a b τ s hs t)
  have hu := Service.sustain h
  rw [zero_add] at hu
  refine hu.trans ((Callback.drop_constant (edge_finite dep c (kn := kn) hR)
    (b := fun t => base t + fees t) (fun _ => le_rfl)).trans ?_)
  exact (longRun_add_le _ _).trans (add_le_add le_rfl hf)

end Delivery

end Unisono.Solutions.Tight.Bellman.CrossingBalance
