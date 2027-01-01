-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Direct

/-!

Every late original is charged for its entire block. On-time originals
also spend a fraction of the same wire budget. Keep this allowance
on the same network draw as the commands. Take the positive
part once over the room before integrating. Output slots give an upper
bound on withheld commands. Source frames give a lower bound on issued
credit without a separate fast versus slow clock correction.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Supply.Deadline.Balance
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (switchRate)
open Unisono.Solutions.Adaptive.Unified
open CleanWindows

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (τs : Fin R → ℝ)

local notation "U" => UnifiedSpace H R
local notation "M" => (c.missed : ℝ≥0∞)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn

def unitPrice (R : ℕ) (c : Weights) := (c.missed : ℝ≥0∞) * (R : ℝ≥0∞)⁻¹
local notation "P" => unitPrice R c

def slots (t : Time) (p : U) : ℕ := ∑ j, speakerSampleCount dep p j t

def source (t : Time) (_ : U) : ℕ := ∑ _ : Fin R, blocks dep t * dep.devBlockSize none

def issued (t : Time) (p : U) : ℕ := ∑ j, commands dep la c hk t j p

def lost (t : Time) (p : U) : ℕ := ∑ j, Direct.lateFrames dep la c hk τs t j p

/-- Union of withheld slots freed by removing delay increases through
sender event n. Overlapping increases cannot free the same slot twice. -/
def opened (h t : Time) (p : U) (n : ℕ) : ℕ :=
  ∑ j, ((range (speakerSampleCount dep p j t)).filter fun k =>
    Switch.opened dep la c hk p j h ⌊Real.exp maxClockLogRate * t * dep.rate⌋₊ n k).card

local notation "I" => issued dep la c hk
local notation "L" => lost dep la c hk τs
local notation "O" => opened dep la c hk

variable (cuts : Fin R → Transit.Gates ℝ) (target : Time → UnifiedSpace H R → ℕ)

/-- The already priced part of the command deficit. Count late originals
in full and successful ones in proportion to their wire exposure. -/
def wireBill (t : Time) (p : U) :=
  M * roomMean (blockPrice dep (Direct.chosen dep la c hk τs cuts) t) p

local notation "D" => wireBill dep la c hk τs cuts

def beforeRises (t : Time) (p : U) :=
  P * (target t p : ℝ≥0∞) - P * (I t p : ℝ≥0∞) - D t p

/-- Service alone, with no deduction or separate price for buffer increases. -/
def beforeRate :=
  longRun fun t => ∫⁻ p, beforeRises dep la c hk τs cuts target t p ∂unifiedMeasure

def atPrefix (h t : Time) (p : U) (n : ℕ) : ℝ≥0∞ :=
  beforeRises dep la c hk τs cuts target t p - P * (O h t p n : ℝ≥0∞)

/-- Only the analysis can see the wire times and the prefix of sender
events. No fractional credit enters the playback decision. -/
def unserved (h t : Time) (p : U) :=
  ⨅ n, atPrefix dep la c hk τs cuts target h t p n

def rate (h : Time) :=
  longRun fun t => ∫⁻ p, unserved dep la c hk τs cuts target h t p ∂unifiedMeasure

variable (hR : 0 < R) (hb : tightFreshAudioBudgetOk dep la c kn)

omit pop [DecidableEq H] [Fintype H] in
theorem unitPrice_ne_top (hr : 0 < R) : P ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hr.ne'))

private theorem opened_le_credit (h t : Time) (p : U) (n : ℕ) :
    P * (O h t p n : ℝ≥0∞) ≤ Switch.credit dep la c hk h t p := by
  refine le_iSup_of_le n (le_of_eq ?_)
  simp only [Switch.released_eq, ENNReal.ofReal_mul c.missed.coe_nonneg,
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast,← Finset.mul_sum,opened,Nat.cast_sum,unitPrice]
  ac_rfl

include hR

private theorem release_rate (bill : Time → U → ℝ≥0∞) {h : Time} (hh : 0 ≤ h) :
    (longRun fun t => ∫⁻ p, bill t p ∂unifiedMeasure) ≤
      (longRun fun t => ∫⁻ p, ⨅ n, bill t p - P * (O h t p n : ℝ≥0∞) ∂unifiedMeasure) +
        ENNReal.ofReal (switchRate cfg tp h) := by
  refine (Switch.rate_le dep la c hk hR hh _).trans (add_le_add ?_ le_rfl)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => le_iInf fun n => ?_) _)
  exact tsub_le_tsub_left (opened_le_credit dep la c hk h t p n) _

theorem before_rate {h : Time} (hh : 0 ≤ h) :
    beforeRate dep la c hk τs cuts target ≤
      rate dep la c hk τs cuts target h + ENNReal.ofReal (switchRate cfg tp h) :=
  release_rate dep la c hk hR _ hh

omit hR in
private theorem slots_eq (t : Time) (p : U) :
    P * (slots dep t p : ℝ≥0∞) =
    P * (I t p : ℝ≥0∞) + M * Restart.withheld dep la c hk t p := by
  rw [unitPrice,Restart.withheld,← mul_assoc,slots,issued,Nat.cast_sum,Nat.cast_sum,← mul_add,
    ← sum_add_distrib]
  refine congrArg (P * ·) (sum_congr rfl fun j _ => ?_)
  let n := speakerSampleCount dep p j t
  have hs : (n : ℝ) = (commands dep la c hk t j p : ℝ) +
      Gap.paid 1 n (commandState dep la c hk p j) := by
    unfold Gap.paid commands
    rw [Nat.cast_sum,← sum_add_distrib]
    symm
    refine Eq.trans (sum_congr rfl (g := fun _ => 1) fun k _ => ?_) (by simp [n])
    cases commandState dep la c hk p j (k+1) <;> norm_num [Gap.charge]
  have hn : (0 : ℝ) ≤ Gap.paid 1 n (commandState dep la c hk p j) := by
    refine sum_nonneg fun k _ => ?_
    unfold Gap.charge
    split <;> norm_num
  simpa only [ENNReal.ofReal_add (Nat.cast_nonneg _) hn,ENNReal.ofReal_natCast] using
    congrArg ENNReal.ofReal hs

private theorem withheld_eq (t : Time) (p : U) :
    P * (slots dep t p : ℝ≥0∞) - P * (I t p : ℝ≥0∞) =
      M * Restart.withheld dep la c hk t p := by
  rw [slots_eq dep la c hk,ENNReal.add_sub_cancel_left]
  exact ENNReal.mul_ne_top (unitPrice_ne_top c hR) (ENNReal.natCast_ne_top _)

omit hR

private theorem bill_measurable (t : Time) : Measurable (D t) :=
  measurable_const.mul (Direct.measurable_wireBill dep la c hk τs cuts t)

include hb

private theorem bill_rate :
    (longRun fun t => ∫⁻ p, D t p ∂unifiedMeasure) = M * Direct.wireDebit dep τs cuts := by
  simp only [wireBill,lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [← Direct.wire_rate dep la c hk τs hb cuts]
  exact limsup_weighted c.missed (price dep (Direct.chosen dep la c hk τs cuts))

theorem late_le_bill (t : Time) (p : U) : P * (L t p : ℝ≥0∞) ≤ D t p := by
  rw [wireBill,roomMean,unitPrice,lost,Nat.cast_sum,mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (sum_le_sum fun j _ =>
    Direct.late_le_wire dep la c hk τs hb cuts t j p) _) _

include hR

/-- With the same commands, replacing full late blocks by the joint
wire price can only decrease the uncovered part on each prefix. -/
theorem atPrefix_le_deadlines (h t : Time) (p : U) (n : ℕ) :
    atPrefix dep la c hk τs cuts target h t p n ≤
      P * (deadlineDeficit (target t p) (I t p) (O h t p n) (L t p) : ℝ≥0∞) := by
  rw [atPrefix,beforeRises,deadlineDeficit,ENNReal.natCast_sub,
    ENNReal.mul_sub (fun _ _ => unitPrice_ne_top c hR)]
  refine le_trans (tsub_le_tsub_right
    (tsub_le_tsub_left (late_le_bill dep la c hk τs cuts hb t p) _) _) ?_
  simp only [Nat.cast_add,mul_add,← tsub_add_eq_tsub_tsub]
  rw [add_right_comm]

/-- For either target the old deadline-only shortfall bounds the new
one, even with adaptive commands and correlated service failures. -/
theorem rate_le_deadlines (h : Time) :
    rate dep la c hk τs cuts target h ≤ longRun fun t =>
      ∫⁻ p, ⨅ n, P * (deadlineDeficit (target t p) (I t p) (O h t p n) (L t p) : ℝ≥0∞)
        ∂unifiedMeasure :=
  limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => iInf_mono fun n =>
      atPrefix_le_deadlines dep la c hk τs cuts target hR hb h t p n) _)

omit hb in
/-- Only the uncharged fraction of timely blocks still needs commands.
A remote route beyond every cutoff contributes zero to this demand,
by `Direct.wireCharge_full`. All speakers share the same positive part. -/
theorem source_atPrefix (h t : Time) (p : U) (n : ℕ) :
    atPrefix dep la c hk τs cuts (source dep) h t p n =
      M * roomMean (blockPrice dep
        (fun j k q => 1 - Direct.chosen dep la c hk τs cuts j k q) t) p -
        P * ((I t p + O h t p n : ℕ) : ℝ≥0∞) := by
  let f := Direct.chosen dep la c hk τs cuts
  let demand := M * roomMean (blockPrice dep (fun j k q => 1 - f j k q) t) p
  have split : demand + D t p = P * (source dep t p : ℝ≥0∞) := by
    simp only [demand,wireBill,roomMean,unitPrice,source,Nat.cast_sum,← mul_add,
      mul_assoc,← sum_add_distrib]
    refine congrArg (M * ·) (congrArg ((R : ℝ≥0∞)⁻¹ * ·) (sum_congr rfl fun j _ => ?_))
    rw [blockPrice,blockPrice,← mul_add,← sum_add_distrib]
    have hsum (k : ℕ) : 1 - f j k p + f j k p = 1 :=
      tsub_add_cancel_of_le (Direct.wireCharge_le_one ..)
    simp only [f] at hsum
    simp only [f,hsum,sum_const,card_range,nsmul_eq_mul,one_mul,Nat.cast_mul,mul_comm]
  have fin : D t p ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (unitPrice_ne_top c hR) (ENNReal.natCast_ne_top _)) (split ▸ le_add_self)
  have he : demand + D t p - P * (I t p : ℝ≥0∞) - D t p = demand - P * (I t p : ℝ≥0∞) := by
    rw [tsub_right_comm,ENNReal.add_sub_cancel_right fin]
  rw [atPrefix,beforeRises,← split,he,Nat.cast_add,mul_add,tsub_add_eq_tsub_tsub]

/-- Replace the weighted mute forecast by one physical charge, the
remaining room shortfall, and the price of delay increases. -/
theorem prediction_le {h : Time} (hh : 0 ≤ h) :
    M * Restart.predictionRate dep la c hk ≤ M * Direct.wireDebit dep τs cuts +
      (rate dep la c hk τs cuts (slots dep) h + ENNReal.ofReal (switchRate cfg tp h)) := by
  rw [← Restart.withheld_rate dep la c hk,longRun,← limsup_weighted,
    ← bill_rate dep la c hk τs cuts hb]
  refine le_trans ?_ (add_le_add le_rfl (before_rate dep la c hk τs cuts (slots dep) hR hh))
  refine le_trans ?_ (longRun_add_le _ _)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    ← lintegral_add_left (bill_measurable dep la c hk τs cuts t)]
  refine lintegral_mono fun p => ?_
  rw [beforeRises,withheld_eq dep la c hk hR]
  exact le_add_tsub

open WindowService in
private theorem atPrefix_le (h t : Time) (p : U) (n : ℕ) :
    atPrefix dep la c hk τs cuts (slots dep) h t p n ≤ remainingBill dep la c hk τs h t p n := by
  refine (atPrefix_le_deadlines dep la c hk τs cuts (slots dep) hR hb h t p n).trans ?_
  rw [remainingBill,countedBill,roomMean,← mul_assoc,← Nat.cast_sum]
  refine mul_le_mul_right (Nat.cast_le.mpr (Nat.sub_le_iff_le_add.mpr ?_)) _
  unfold slots issued opened lost
  simp only [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he := partition dep la c hk τs t j p
  rw [offers,buffered_eq,add_assoc,add_assoc,← WindowService.residual] at he
  have hr := rise_partition dep la c hk τs h t p n j
  have hl := Direct.charged_le_late dep la c hk τs t j p (remaining dep la c hk h t p n j)
  change commands dep la c hk t j p +
    (chargedIn dep la c hk τs t j p (range (speakerSampleCount dep p j t)) +
    WindowService.residual dep la c hk τs t j p) = _ at he
  omega

/-- The output deficit can only reduce the previous residual. This
comparison holds before integration, for every network trajectory. -/
theorem unserved_le (h t : Time) (p : U) :
    unserved dep la c hk τs cuts (slots dep) h t p ≤ WindowService.afterRises dep la c hk τs h t p :=
  le_iInf fun n => (iInf_le _ n).trans (atPrefix_le dep la c hk τs cuts hR hb h t p n)

theorem rate_le (h : Time) :
    rate dep la c hk τs cuts (slots dep) h ≤ WindowService.afterRate dep la c hk τs h :=
  limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => unserved_le dep la c hk τs cuts hR hb h t p) _)

omit hR hb

private theorem issued_measurable (t : Time) :
    Measurable fun p => P * (I t p : ℝ≥0∞) := by
  suffices (fun p => P * (I t p : ℝ≥0∞)) = Callback.issuedCredit dep la c hk t by
    rw [this]
    exact Callback.measurable_issuedCredit dep la c hk t
  funext p
  rw [Callback.issuedCredit,World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),
    unitPrice,mul_assoc,issued,Nat.cast_sum]
  refine congrArg (M * ·) (congrArg ((R : ℝ≥0∞)⁻¹ * ·) (sum_congr rfl fun j _ => ?_))
  rw [commands,Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  cases commandState dep la c hk p j (k+1) <;> simp

omit pop [DecidableEq H] [Fintype H] in
private theorem price_rate (f : Time → Fin R → U → ℕ) :
    (liminf (fun t => (∫⁻ p, P * ((∑ j, f t j p : ℕ) : ℝ≥0∞) ∂unifiedMeasure) /
      ENNReal.ofReal t) atTop) = M * frameRate f := by
  unfold frameRate
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.coe_ne_top]
  simp only [Nat.cast_sum,unitPrice,mul_assoc,lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    mul_div_assoc,Erasure.expectedCount,roomMean]

include hb hR

/-- Source frames in the deterministic prefix are guaranteed on the
slowest supported clock. Charge a frame either to a command, to its
wire allowance, to a delay increase or to the remaining shortfall. -/
theorem source_le_issued_add {h : Time} (hh : 0 ≤ h) :
    M * ENNReal.ofReal (dep.rate / Real.exp maxClockLogRate) ≤ issuedCreditRate dep la c hk +
      (M * Direct.wireDebit dep τs cuts +
        (rate dep la c hk τs cuts (source dep) h + ENNReal.ofReal (switchRate cfg tp h))) := by
  let e := fun t => (∫⁻ p, D t p ∂unifiedMeasure) +
    ∫⁻ p, beforeRises dep la c hk τs cuts (source dep) t p ∂unifiedMeasure
  have he : longRun e ≤ M * Direct.wireDebit dep τs cuts +
      (rate dep la c hk τs cuts (source dep) h + ENNReal.ofReal (switchRate cfg tp h)) :=
    (longRun_add_le _ _).trans
      (add_le_add (bill_rate dep la c hk τs cuts hb).le (before_rate dep la c hk τs cuts (source dep) hR hh))
  refine (mul_le_mul_right (prefix_rate dep hR) M).trans ?_
  rw [← command_credit dep la c hk,← price_rate,← price_rate]
  by_cases hi : longRun e = ⊤
  · rw [hi] at he
    rw [top_unique he,add_top]
    exact le_top
  refine le_trans ?_ (add_le_add le_rfl he)
  refine transfer_margin hi (le_refl (longRun e)) fun t => ?_
  change (∫⁻ p, P * (source dep t p : ℝ≥0∞) ∂unifiedMeasure) ≤
    (∫⁻ p, P * (I t p : ℝ≥0∞) ∂unifiedMeasure) + e t
  dsimp only [e]
  rw [← lintegral_add_left (bill_measurable dep la c hk τs cuts t),
    ← lintegral_add_left (issued_measurable dep la c hk t)]
  refine lintegral_mono fun p => ?_
  exact le_add_tsub.trans (add_le_add le_rfl le_add_tsub)

omit hb hR

local notation "slow" => (Real.exp (-maxClockLogRate) * dep.rate)
local notation "B" => dep.devBlockSize none

/-- Before all devices have started the source may have more frames
than there are output slots. This difference has a fixed integrable cap. -/
private def startup (p : U) : ℝ := R * (slow * lateStart dep p + 1)

/-- A different speaker may have the larger count on each route.
Take each maximum before summing over the room. -/
def slotCapacity (t : Time) (p : U) : ℕ :=
  ∑ j, max (speakerSampleCount dep p j t) (blocks dep t * B)

omit [Fintype H] in
private theorem capacity_difference (t : Time) (p : U) :
    ((slotCapacity dep t p - slots dep t p : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (startup dep p) := by
  have hd := dep.rate_pos
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (dep.devBlockSize_pos _)
  have hb : (0 < t ∧ (blocks dep t : ℝ) ≤ dep.rate / Real.exp maxClockLogRate / (B : ℝ) * t) ∨
      blocks dep t = 0 := by
    let d := dep.rate / Real.exp maxClockLogRate / (B : ℝ) * t
    have he : blocks dep t = ⌊d⌋₊ - dep.captureBuffer := by
      unfold blocks supplyPrefix
      rw [maxClockLogRateK_eq]
      rfl
    rw [he]
    rcases lt_or_ge 0 t with ht | ht
    · exact Or.inl ⟨ht,(Nat.cast_le.mpr (Nat.sub_le ..)).trans (Nat.floor_le (by positivity))⟩
    have h₀ : d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
    exact Or.inr (by rw [Nat.floor_of_nonpos h₀,Nat.zero_sub])
  rcases hb with ⟨ht,hb⟩ | hb
  · have he : ((blocks dep t * B : ℕ) : ℝ) ≤ slow * t := by
      have hs := mul_le_mul_of_nonneg_right hb hB.le
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hB.ne'] at hs
      rw [Real.exp_neg]
      simpa only [Nat.cast_mul,div_eq_mul_inv,mul_comm (dep.rate : ℝ)] using hs
    have hl : 0 ≤ lateStart dep p := sum_nonneg fun _ _ => le_max_left ..
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hc : slots dep t p ≤ slotCapacity dep t p := sum_le_sum fun _ _ => le_max_left ..
    rw [Nat.cast_sub hc,sub_le_iff_le_add,slots,slotCapacity,Nat.cast_sum,Nat.cast_sum,startup,
      show ↑R * (slow * lateStart dep p + 1) = ∑ _ : Fin R, (slow * lateStart dep p + 1) from by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul],← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hK : slow * (t - lateStart dep p) - 1 ≤ (speakerSampleCount dep p j t : ℝ) := by
      refine le_trans ?_ (speakerSampleCount_bounds dep p j ht).1
      refine sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_) (by positivity)) le_rfl
      exact single_le_sum (f := fun i => max 0 (PathSample.devStartTime (extractDyn p.2)
        (dep.device i))) (fun _ _ => le_max_left ..) (mem_univ j)
    rw [Nat.cast_max]
    exact max_le (le_add_of_nonneg_left (by positivity)) (by linarith only [he,hK])
  simp [slotCapacity,slots,hb]

omit [Fintype H] in
private theorem capacity_price (t : Time) (p : U) :
    P * (slotCapacity dep t p : ℝ≥0∞) ≤ P * (slots dep t p : ℝ≥0∞) +
      P * ENNReal.ofReal (startup dep p) := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (capacity_difference dep t p) P))
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_right (Nat.cast_le.mpr (by omega)) _

omit pop in
private theorem subtract_le {a b e : ℝ≥0∞} (h : a ≤ b + e) (x : ℝ≥0∞) :
    a - x ≤ b - x + e := by
  rw [tsub_le_iff_right,add_right_comm]
  exact h.trans (add_le_add le_tsub_add le_rfl)

local notation "costFn" => Time → U → ℝ≥0∞
local notation "avg" f:max => longRun fun t => ∫⁻ p, f t p ∂unifiedMeasure

local notation "tar" t:max ω:max => P * (target t ω : ℝ≥0∞)

/-- Include the part of timing priced on this very path before
subtracting issued commands and the entire delivery credit. -/
def jointBefore (clock : costFn) (t : Time) (p : U) : ℝ≥0∞ :=
  tar t p + clock t p - P * (I t p : ℝ≥0∞) - D t p

def jointShortfall (clock : costFn) (h t : Time) (p : U) : ℝ≥0∞ :=
  ⨅ n, jointBefore dep la c hk τs cuts target clock t p - P * (O h t p n : ℝ≥0∞)

local notation "fromSource" => jointShortfall dep la c hk τs cuts (source dep)
local notation "fromSlots" => jointShortfall dep la c hk τs cuts (slots dep)

private theorem shortfall_le (v : costFn) (h t : Time) (p : U) :
    fromSource v h t p ≤ fromSlots v h t p + P * ENNReal.ofReal (startup dep p) := by
  unfold jointShortfall jointBefore
  rw [ENNReal.iInf_add]
  refine le_iInf fun n => iInf_le_of_le n ?_
  have he : P * (source dep t p : ℝ≥0∞) ≤
      P * (slots dep t p : ℝ≥0∞) + P * ENNReal.ofReal (startup dep p) := by
    refine le_trans ?_ (capacity_price dep c t p)
    exact mul_le_mul_right (Nat.cast_le.mpr (sum_le_sum fun _ _ => le_max_right ..)) _
  have ht := (add_le_add he (le_refl (v t p))).trans_eq (add_right_comm ..)
  exact subtract_le (subtract_le (subtract_le ht _) _) _

omit [TimingSupport pop] [DecidableEq H] [Fintype H] in
include hR in
private theorem drop_startup {f g : costFn}
    (hle : ∀ t p, f t p ≤ g t p + P * ENNReal.ofReal (startup dep p)) :
    (avg f) ≤ (avg g) := by
  have hi : Integrable (startup dep) unifiedMeasure := by
    have := lateStart_integrable dep
    unfold startup
    fun_prop
  let e := fun p => P * ENNReal.ofReal (startup dep p)
  have hm : AEMeasurable e unifiedMeasure := aemeasurable_const.mul
    (ENNReal.measurable_ofReal.comp_aemeasurable hi.aestronglyMeasurable.aemeasurable)
  have he : (∫⁻ p, e p ∂unifiedMeasure) ≠ ⊤ := by
    unfold e
    rw [lintegral_const_mul' _ _ (unitPrice_ne_top c hR)]
    exact ENNReal.mul_ne_top (unitPrice_ne_top c hR) hi.lintegral_lt_top.ne
  refine Callback.drop_constant he fun t => ?_
  exact (lintegral_mono (hle t)).trans_eq (lintegral_add_right' _ hm)

include hR in
private theorem source_rate (v : costFn) (h : Time) :
    (avg (fromSource v h)) ≤ (avg (fromSlots v h)) :=
  drop_startup dep c hR (shortfall_le dep la c hk τs cuts v h)

include hR in
/-- Output and source counts need not agree. The excess at startup has
finite expected cost, so the supply shortfall rate is no larger. -/
theorem source_rate_le (h : Time) :
    rate dep la c hk τs cuts (source dep) h ≤ rate dep la c hk τs cuts (slots dep) h := by
  simpa only [rate,jointShortfall,jointBefore,unserved,atPrefix,beforeRises,add_zero] using
    source_rate dep la c hk τs cuts hR (fun _ _ => 0) h

/-- Use the receiver's causal mute predictions in place of its withheld
commands. Subtract the same retrospective allowances on the same path. -/
def forecast (h t : Time) (p : U) :=
  ⨅ n, M * Restart.predicted dep la c hk t p -
    (D t p + P * (O h t p n : ℝ≥0∞))

private def predictedWith (v : costFn) (h t : Time) (p : U) :=
  ⨅ n, M * Restart.predicted dep la c hk t p + v t p -
    (D t p + P * (O h t p n : ℝ≥0∞))

include hR in
private theorem forecast_with (v : costFn) (h : Time) :
    (avg (predictedWith dep la c hk τs cuts v h)) = (avg (fromSlots v h)) := by
  let e := ENNReal.ofReal ((commandMass dep kn : ℝ) + 1)
  have he : M * e ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have step {a b : ℝ≥0∞} (hab : a ≤ b + e) (x y : ℝ≥0∞) :
      M * a + y - x ≤ M * b + y - x + M * e := by
    apply subtract_le
    rw [add_right_comm]
    exact add_le_add ((mul_le_mul_right hab M).trans_eq (mul_add ..)) le_rfl
  have hs (t : Time) (p : U) :
      P * (slots dep t p : ℝ≥0∞) + v t p - P * (I t p : ℝ≥0∞) =
        M * Restart.withheld dep la c hk t p + v t p := by
    rw [slots_eq dep la c hk,add_assoc,ENNReal.add_sub_cancel_left]
    exact ENNReal.mul_ne_top (unitPrice_ne_top c hR) (ENNReal.natCast_ne_top _)
  apply le_antisymm
  · refine rate_le_of_prefix he fun t p => ?_
    rw [jointShortfall,jointBefore,hs,ENNReal.iInf_add]
    refine le_iInf fun n => iInf_le_of_le n ?_
    rw [← tsub_add_eq_tsub_tsub]
    exact step (Restart.prediction_prefix dep la c hk t p).2 _ _
  · refine rate_le_of_prefix he fun t p => ?_
    rw [predictedWith,jointShortfall,jointBefore,hs,ENNReal.iInf_add]
    refine le_iInf fun n => iInf_le_of_le n ?_
    rw [← tsub_add_eq_tsub_tsub]
    exact step (Restart.prediction_prefix dep la c hk t p).1 _ _

include hR in
/-- The forecast reserve is independent of time. It vanishes from
the rate even after using correlated credits and a positive part. -/
theorem forecast_rate (h : Time) :
    (longRun fun t => ∫⁻ p, forecast dep la c hk τs cuts h t p ∂unifiedMeasure) =
      rate dep la c hk τs cuts (slots dep) h := by
  simpa only [rate,jointShortfall,jointBefore,predictedWith,unserved,atPrefix,beforeRises,forecast,add_zero] using
    forecast_with dep la c hk τs cuts hR (fun _ _ => 0) h

section Joint
variable (clock : Time → UnifiedSpace H R → ℝ≥0∞)
local notation "pending" => jointBefore dep la c hk τs cuts target clock

/-- A single expectation and horizon for timing uncertainty and
service. No independence of requests, availability or clocks. -/
def jointRate (h : Time) : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, jointShortfall dep la c hk τs cuts target clock h t p ∂unifiedMeasure

/-- When the whole timing bill is covered separately, only service
remains inside the positive part. -/
theorem jointRate_zero (h : Time) :
    jointRate dep la c hk τs cuts target (fun _ _ => 0) h =
      rate dep la c hk τs cuts target h := by
  simp only [jointRate,jointShortfall,jointBefore,rate,unserved,atPrefix,beforeRises,add_zero]

omit pop [DecidableEq H] [Fintype H] in
theorem split_rate (f g : Time → U → ℝ≥0∞) (removed : Time → Fin R → U → ℕ)
    (hm : ∀ t j, Measurable (removed t j))
    (hs : ∀ t p, f t p ≤ g t p + M * roomMean (fun j p => (removed t j p : ℝ≥0∞)) p) :
    (longRun fun t => ∫⁻ p, f t p ∂unifiedMeasure) ≤
      (longRun fun t => ∫⁻ p, g t p ∂unifiedMeasure) +
        M * longRun (fun t => Erasure.expectedCount (removed t)) := by
  let e (t : Time) (p : U) := roomMean (fun j p => (removed t j p : ℝ≥0∞)) p
  have hme (t : Time) : Measurable (e t) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (hm t j))
  refine le_trans ?_ ((longRun_add_le _ _).trans
    (add_le_add le_rfl (longRun_const_mul_le ENNReal.coe_ne_top _)))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  unfold Erasure.expectedCount
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have he' : Measurable fun p => M * e t p := measurable_const.mul (hme t)
  exact (lintegral_mono (hs t)).trans_eq (lintegral_add_right _ he')

private theorem before_split (smaller : Time → U → ℕ) (removed : Time → Fin R → U → ℕ)
    (he : ∀ t p, target t p ≤ smaller t p + ∑ j, removed t j p) (t : Time) (p : U) :
    pending t p ≤ jointBefore dep la c hk τs cuts smaller clock t p +
      M * roomMean (fun j p => (removed t j p : ℝ≥0∞)) p := by
  unfold jointBefore
  refine subtract_le (subtract_le ?_ _) _
  refine (add_le_add (mul_le_mul_right (Nat.cast_le.mpr (he t p)) _) le_rfl).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_sum,mul_add,add_right_comm]
  unfold roomMean unitPrice
  simp only [mul_assoc]

/-- Remove a measurable class of withheld slots from the joint
shortfall. The other slots still share all the original clock, delivery
and buffer credits before the positive part and the long-run average. -/
theorem jointRate_split (h : Time) (smaller : Time → U → ℕ)
    (removed : Time → Fin R → U → ℕ) (hm : ∀ t j, Measurable (removed t j))
    (he : ∀ t p, target t p ≤ smaller t p + ∑ j, removed t j p) :
    jointRate dep la c hk τs cuts target clock h ≤ jointRate dep la c hk τs cuts smaller clock h +
      M * longRun (fun t => Erasure.expectedCount (removed t)) := by
  refine split_rate c _ _ removed hm fun t p => ?_
  unfold jointShortfall
  rw [ENNReal.iInf_add]
  exact le_iInf fun n => iInf_le_of_le n (subtract_le
    (before_split dep la c hk τs cuts target clock smaller removed he t p) _)

/-- Split the same slots when keeping all service before buffer credits. -/
theorem beforeRate_split (smaller : Time → U → ℕ) (removed : Time → Fin R → U → ℕ)
    (hm : ∀ t j, Measurable (removed t j))
    (he : ∀ t p, target t p ≤ smaller t p + ∑ j, removed t j p) :
    beforeRate dep la c hk τs cuts target ≤ beforeRate dep la c hk τs cuts smaller +
      M * longRun (fun t => Erasure.expectedCount (removed t)) := by
  refine split_rate c _ _ removed hm fun t p => ?_
  simpa only [jointBefore,add_zero,beforeRises] using
    before_split dep la c hk τs cuts target (fun _ _ => 0) smaller removed he t p

include hR in
theorem joint_source_le (h : Time) :
    jointRate dep la c hk τs cuts (source dep) clock h ≤
      jointRate dep la c hk τs cuts (slots dep) clock h :=
  source_rate dep la c hk τs cuts hR clock h

include hR in
/-- The causal predictor replaces only withheld commands. Clock
uncertainty, network delay and released slots remain on the same
realization. Even after the positive part the forecast error vanishes. -/
theorem joint_forecast_rate (h : Time) :
    (longRun fun t => ∫⁻ p, ⨅ n, M * Restart.predicted dep la c hk t p + clock t p -
        (D t p + P * (O h t p n : ℝ≥0∞)) ∂unifiedMeasure) =
      jointRate dep la c hk τs cuts (slots dep) clock h :=
  forecast_with dep la c hk τs cuts hR clock h

omit pop in
private theorem positive_part {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    ENNReal.ofReal (ProbeBand.shortfall x y b) =
      ENNReal.ofReal x + ENNReal.ofReal y - ENNReal.ofReal b := by
  change ENNReal.ofReal (max 0 (x+y-b)) = _
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le, ENNReal.ofReal_sub _ hb,
    ENNReal.ofReal_add hx hy]

/-- The inspection formula in cost units, before time normalization. -/
theorem jointBefore_eq (h t : Time) (p : U) (n : ℕ) {x y b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (ht : ENNReal.ofReal x = tar t p) (hc : ENNReal.ofReal y = clock t p)
    (he : ENNReal.ofReal b =
      P * (I t p : ℝ≥0∞) + D t p + P * (O h t p n : ℝ≥0∞)) :
    pending t p - P * (O h t p n : ℝ≥0∞) = ENNReal.ofReal (ProbeBand.shortfall x y b) := by
  rw [positive_part hx hy hb,ht,hc,he,tsub_add_eq_tsub_tsub,tsub_add_eq_tsub_tsub]
  rfl

/-- At worst the whole clock price is additional. Only spare credit
on the same draw and horizon can reduce it. -/
theorem jointShortfall_mem (h t : Time) (p : U) :
    jointShortfall dep la c hk τs cuts target clock h t p ∈
      Set.Icc (unserved dep la c hk τs cuts target h t p)
        (unserved dep la c hk τs cuts target h t p + clock t p) := by
  unfold jointShortfall unserved
  rw [Set.mem_Icc,ENNReal.iInf_add]
  constructor
  · refine iInf_mono fun _ => ?_
    exact tsub_le_tsub_right (tsub_le_tsub_right (tsub_le_tsub_right le_self_add _) _) _
  · refine iInf_mono fun _ => ?_
    exact subtract_le (subtract_le (subtract_le le_rfl _) _) _

include hR in
private theorem jointBefore_rate {h : Time} (hh : 0 ≤ h) :
    (longRun fun t => ∫⁻ p, pending t p ∂unifiedMeasure) ≤
      jointRate dep la c hk τs cuts target clock h + ENNReal.ofReal (switchRate cfg tp h) :=
  release_rate dep la c hk hR _ hh

local notation "slot" t:max p:max => P * (slots dep t p : ℝ≥0∞)
local notation "skips" => skipPrefix dep la c (kn := kn)
local notation "service" => serviceExcess dep la c (kn := kn)
local notation "issuedCost" t:max p:max => P * (I t p : ℝ≥0∞)

/-- The output and source comparisons can charge every withheld command.
A receiver comparison may use the smaller cost after compulsory mutes. -/
private theorem pay_withheld (t : Time) (p : U) {due base : ℝ≥0∞}
    (h : slot t p + due ≤ base + tar t p) :
    service t p + issuedCost t p + due ≤ base + tar t p + skips t p := by
  rw [slots_eq dep la c hk t p] at h
  refine (add_le_add (add_le_add (serviceExcess_le_withheld dep la c hk t p) le_rfl) le_rfl).trans ?_
  exact le_trans (le_of_eq (by ac_rfl)) (add_le_add h (le_refl (skips t p)))

include hR in
/-- To use a supply target, add its value on the left and the cost
of silence on the right. For an output target both additions vanish. -/
private theorem service_clock (t : Time) (p : U) {due base : ℝ≥0∞}
    (h : service t p + issuedCost t p + due ≤ base + tar t p + skips t p) :
    serviceExcess dep la c (kn := kn) t p + clock t p + due ≤
      base + (skips t p + (D t p + pending t p)) := by
  have hi : P * (I t p : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (unitPrice_ne_top c hR) (ENNReal.natCast_ne_top _)
  apply (ENNReal.add_le_add_iff_left hi).mp
  calc
    _ = (service t p + issuedCost t p + due) + clock t p := by ac_rfl
    _ ≤ base + tar t p + skips t p + clock t p := add_le_add h le_rfl
    _ = base + (tar t p + clock t p) + skips t p := by ac_rfl
    _ ≤ base + (P * (I t p : ℝ≥0∞) + (D t p + pending t p)) + skips t p := by
      refine add_le_add (add_le_add le_rfl ?_) le_rfl
      exact le_add_tsub.trans (add_le_add le_rfl le_add_tsub)
    _ = _ := by ac_rfl

local notation "motion" => c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn)
local notation "jump" => Pace.jumpRate dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "W" p:max => unifiedWorld dep p
local notation "F" p:max => CodedSolution.plays (S) (W p) la
local notation "incurred" => receiverPrefixRate dep la c (kn := kn)
local notation "fixed" => splitTimingRate dep la c kn
local notation "rise" h:max => ENNReal.ofReal (switchRate cfg tp h)

variable (charge : Time → UnifiedSpace H R → ℝ≥0∞)

private def extraCost (t : Time) (p : U) := skips t p + (D t p + charge t p)
local notation "extra" => extraCost dep la c hk τs cuts charge

include hb in
private theorem extra_rate {q : ℝ≥0∞}
    (hq : (longRun fun t => ∫⁻ p, charge t p ∂unifiedMeasure) ≤ q) :
    (longRun fun t => ∫⁻ p, extra t p ∂unifiedMeasure) ≤
      jump + (M * Direct.wireDebit dep τs cuts + q) := by
  simp only [extraCost,lintegral_add_left (SlotChoice.measurable_skips dep la c (kn := kn) _),
    lintegral_add_left (bill_measurable dep la c hk τs cuts _)]
  exact (longRun_add_le _ _).trans (add_le_add (Pace.skipRate_le dep la c hk)
    ((longRun_add_le _ _).trans (add_le_add (bill_rate dep la c hk τs cuts hb).le hq)))

local notation "mean" f:max => fun t => ∫⁻ p, f t p ∂unifiedMeasure

private theorem prefix_cost {due base f : costFn}
    (h : ∀ t p, service t p + clock t p + due t p ≤ base t p + extra t p)
    (ht : ∀ t p, frameBill c (W p) (F p) t ≤ f t p + clock t p)
    (t : Time) (p : U) :
    receiverPrefix dep la c (kn := kn) t p + due t p ≤
      base t p + (f t p + (c.roughness * (W p).accruedOutputs ((W p).roughnessCost (F p)) t +
        extra t p)) := by
  let r := c.roughness * (W p).accruedOutputs ((W p).roughnessCost (F p)) t
  refine (add_le_add (add_le_add (add_le_add (ht t p) le_rfl) le_rfl) le_rfl).trans ?_
  calc
    _ = (f t p + r) + (serviceExcess dep la c (kn := kn) t p + clock t p + due t p) := by
      unfold r
      ac_rfl
    _ ≤ (f t p + r) + (base t p + extra t p) := add_le_add le_rfl (h t p)
    _ = _ := by unfold r; ac_rfl

variable (kn) in
/-- A measurable part of the frame bill with a prior rate bound.
The remaining charge stays on the same prefix as the service credits. -/
def TimingSplit (residual : costFn) (budget : ℝ≥0∞) : Prop :=
  ∃ f : costFn, (∀ t, Measurable (f t)) ∧ longRun (mean f) ≤ budget ∧
    ∀ t p, frameBill c (W p) (F p) t ≤ f t p + residual t p

include hb in
private theorem charge_rate {budget : ℝ≥0∞}
    (htime : TimingSplit dep la c kn clock budget) {q : ℝ≥0∞}
    (hq : longRun (mean charge) ≤ q)
    (due base : costFn) (hm : ∀ t, AEMeasurable (base t) unifiedMeasure)
    (hpay : ∀ t p, service t p + clock t p + due t p ≤ base t p + extra t p) :
    incurred + liminf (fun t => (mean due) t / ENNReal.ofReal t) atTop ≤
      longRun (mean base) + (budget + (motion +
        (jump + (M * Direct.wireDebit dep τs cuts + q)))) := by
  obtain ⟨f,hf,hr,ht⟩ := htime
  have ha' := (Pace.bill_add_le dep la c hk hf hr extra).trans
    (add_le_add le_rfl (add_le_add le_rfl (extra_rate dep la c hk τs cuts hb charge hq)))
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add le_rfl ha'))
  have hc := Service.sustain (q := 0) (a := 1)
    (f := mean (receiverPrefix dep la c (kn := kn))) (g := mean due)
    (h := fun t => (mean base) t +
      ∫⁻ p, f t p + (c.roughness * (W p).accruedOutputs ((W p).roughnessCost (F p)) t +
        extra t p) ∂unifiedMeasure) (fun t => by
          simp only [zero_mul,zero_add,one_mul]
          rw [← lintegral_add_left' (hm t)]
          exact (le_lintegral_add ..).trans
            (lintegral_mono (prefix_cost dep la c hk τs cuts clock charge (f := f) hpay ht t)))
  rwa [one_mul,zero_add] at hc

variable (kn) in
/-- Timing, speed changes and skips. The delivery debit and compulsory
device cost enter separately. -/
def fixedCost (pairs : ℕ) (ratio : ℝ) :=
  splitTimingRate dep la c kn pairs ratio + (motion + jump)

local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "gross" => M * ENNReal.ofReal (dep.rate / Real.exp maxClockLogRate)
local notation "cost" => fixedCost dep la c kn

omit [Fintype H] in
theorem slot_eq (t : Time) (p : U) :
    slot t p = (W p).accruedCost ((Z).plays (W p) la) c t := by
  rw [silence_by_speaker,unitPrice,slots,Nat.cast_sum,mul_assoc,mul_left_comm M]
  simp only [ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_natCast,Finset.mul_sum]

omit [Fintype H] in
include hR in
/-- Allow each route the larger of the source and output budgets.
The expected startup difference vanishes in the long run. -/
theorem slotCapacity_rate :
    (longRun fun t => ∫⁻ p, P * (slotCapacity dep t p : ℝ≥0∞) ∂unifiedMeasure) ≤
      (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
  refine drop_startup dep c hR (g := fun t p => (W p).accruedCost ((Z).plays (W p) la) c t) ?_
  intro t p
  rw [← slot_eq dep la c]
  exact capacity_price dep c t p

variable (a : ℝ)
local notation "clockAt" => ProbeBand.clockPrefix dep la c kn a
local notation "weight" => ProbeBand.clockPrice c a
local notation "energy" => ProbeBand.widthMoment dep (ProbeBand.shared dep la c kn)
local notation "waitCost" => M * Restart.predictionRate dep la c hk

omit pop in
private theorem weight_finite : weight ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

include hR in
/-- The separate forecast and covered-clock allowance is an upper
bound, even if all adverse events occur on exactly the same frames.
The joint comparison can additionally use already paid wire credit. -/
theorem jointRate_le (h : Time) :
    jointRate dep la c hk τs cuts (slots dep) clockAt h ≤ waitCost + weight * energy := by
  let y := fun t p => M * Restart.withheld dep la c hk t p
  have hm (t : Time) : Measurable (y t) := by
    unfold y
    simp_rw [← withheld_eq dep la c hk hR,slot_eq dep la c]
    exact ((unified_silence_unifiedCompared dep la c kn.speedBound).measurableAccrued t).sub
      (issued_measurable dep la c hk t)
  have hy : longRun (mean y) ≤ waitCost := by
    simp only [y,lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    rw [← Restart.withheld_rate dep la c hk]
    exact longRun_const_mul_le ENNReal.coe_ne_top _
  have hw : longRun (mean clockAt) ≤ weight * energy := by
    simp only [ProbeBand.clockPrefix,lintegral_const_mul' _ _ (weight_finite c a)]
    exact longRun_const_mul_le (weight_finite c a) _
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add hy hw))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_left (hm t)]
  refine lintegral_mono fun p => ?_
  refine (jointShortfall_mem dep la c hk τs cuts (slots dep) clockAt h t p).2.trans
    (add_le_add ?_ le_rfl)
  refine iInf_le_of_le 0 ?_
  rw [atPrefix,beforeRises,withheld_eq dep la c hk hR]
  exact (tsub_le_self ..).trans (tsub_le_self ..)

include hR in
/-- The controller's initial clock envelope and the cost of silence
bound both joint shortfalls uniformly in the horizon. This is a
finiteness check only. -/
theorem jointRate_finite (h : Time) :
    jointRate dep la c hk τs cuts (source dep) clockAt h ≤
      jointRate dep la c hk τs cuts (slots dep) clockAt h ∧
    jointRate dep la c hk τs cuts (slots dep) clockAt h < ⊤ := by
  have hv : waitCost ≤ (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
    rw [← Restart.withheld_rate dep la c hk, longRun, ← limsup_weighted]
    refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun p => ?_
    rw [← withheld_eq dep la c hk hR, slot_eq dep la c]
    exact tsub_le_self ..
  have he : energy ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ProbeBand.widthMoment_le dep
      (ceiling := fun j => max 0 (startupClockError cfg tp j)) ?_)
    intro ω j n
    have hn := ProbeBand.directedWidth_nonneg dep la c hk ω j n
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) hn,
      (mul_le_of_le_one_left hn (ProbeGrid.factor_le_one dep la c kn ω n)).trans
        ((ProbeBand.directedWidth_le dep la c hk ω j n).trans (ProbeBand.width_le dep la c ω j n))⟩
  exact ⟨joint_source_le dep la c hk τs cuts hR clockAt h,
    (jointRate_le dep la c hk τs cuts hR a h).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hv.trans_lt (unified_silence_avgExpectedCost_lt_top dep la c),
        lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (weight_finite c a) he)⟩)⟩

include hb hR in
theorem receiver_le (pairs : ℕ) (ha : 0 < a) {h : Time} (hh : 0 ≤ h) :
    incurred ≤ cost pairs a + (M * Direct.wireDebit dep τs cuts +
        (jointRate dep la c hk τs cuts (slots dep) clockAt h + rise h)) := by
  have he := charge_rate dep la c hk τs cuts hb clockAt
    (jointBefore dep la c hk τs cuts (slots dep) clockAt) (budget := fixed pairs a) (splitTiming_bounds dep la c hk pairs hR ha)
    (jointBefore_rate dep la c hk τs cuts (slots dep) hR clockAt hh)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => aemeasurable_const)
    (fun t p => service_clock dep la c hk τs cuts (slots dep) hR clockAt t p
      (pay_withheld dep la c hk (slots dep) t p (by simp)))
  simp only [lintegral_zero,ENNReal.zero_div,liminf_const,add_zero,longRun,limsup_const,zero_add] at he
  simpa only [fixedCost,add_assoc] using he

omit pop [DecidableEq H] [Fintype H] in
/-- The common prefix may deliver a fraction of a block's worth of slots.
The two endpoints of the observation period may lose an integrable
number of slots, independent of its length. -/
theorem fraction_rate (x : ℝ) (hr : 0 < R) :
    ENNReal.ofReal x * gross ≤
      liminf (fun t => (∫⁻ p, ENNReal.ofReal x * (P * (source dep t p : ℝ≥0∞))
        ∂unifiedMeasure) / ENNReal.ofReal t) atTop := by
  refine (mul_le_mul_right (mul_le_mul_right (prefix_rate dep hr) M) (ENNReal.ofReal x)).trans ?_
  rw [← price_rate,← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  simp only [source,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_div_assoc,le_refl]

/-- A lower rate of expected credit. It may be correlated with any
of the costs, including the positive part on the same trajectory. -/
def earnedRate (due : Time → U → ℝ≥0∞) :=
  liminf (fun t => (mean due) t / ENNReal.ofReal t) atTop

include hb hR in
private theorem receiver_add_earned {budget : ℝ≥0∞}
    (htime : TimingSplit dep la c kn clock budget) {q : ℝ≥0∞}
    (hq : longRun (mean charge) ≤ q)
    (due : costFn) {value : ℝ≥0∞} (hl : value ≤ earnedRate due)
    (edge : U → ℝ) (hi : Integrable edge unifiedMeasure)
    (hp : ∀ t p, service t p + clock t p + due t p ≤
      slot t p + P * ENNReal.ofReal (edge p) + (skips t p + (D t p + charge t p))) :
    incurred + value ≤ (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      ((budget + (motion + jump)) + (M * Direct.wireDebit dep τs cuts + q)) := by
  let e := fun p => P * ENNReal.ofReal (edge p)
  have hm : AEMeasurable e unifiedMeasure := aemeasurable_const.mul
    (ENNReal.measurable_ofReal.comp_aemeasurable hi.aestronglyMeasurable.aemeasurable)
  have hf : (∫⁻ p, e p ∂unifiedMeasure) ≠ ⊤ := by
    unfold e
    rw [lintegral_const_mul' _ _ (unitPrice_ne_top c hR)]
    exact ENNReal.mul_ne_top (unitPrice_ne_top c hR) hi.lintegral_lt_top.ne
  let base := fun t p => (W p).accruedCost ((Z).plays (W p) la) c t + e p
  have he := charge_rate dep la c hk τs cuts hb clock charge htime hq due base
    (fun t => ((unified_silence_unifiedCompared dep la c kn.speedBound).measurableAccrued t).aemeasurable.add hm)
    (fun t p => by
      have htp := hp t p
      rw [slot_eq dep la c t p] at htp
      exact htp)
  refine (add_le_add le_rfl hl).trans (he.trans ?_)
  rw [add_assoc budget,add_assoc motion]
  exact add_le_add (Callback.drop_constant hf fun t => (lintegral_add_right' _ hm).le) le_rfl

include hb hR in
private theorem receiver_add_fraction_of_split {budget : ℝ≥0∞}
    (htime : TimingSplit dep la c kn clock budget) {q : ℝ≥0∞}
    (hq : longRun (mean pending) ≤ q)
    (x : ℝ) (edge : U → ℝ) (hi : Integrable edge unifiedMeasure)
    (hp : ∀ t p, service t p + issuedCost t p +
      ENNReal.ofReal x * (P * (source dep t p : ℝ≥0∞)) ≤
        slot t p + P * ENNReal.ofReal (edge p) + tar t p + skips t p) :
    incurred + ENNReal.ofReal x * gross ≤ (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      ((budget + (motion + jump)) + (M * Direct.wireDebit dep τs cuts + q)) :=
  receiver_add_earned dep la c hk τs cuts hR hb clock pending htime hq _
    (fraction_rate dep c x hR) edge hi fun t p =>
      service_clock dep la c hk τs cuts target hR clock t p (hp t p)

include hb hR in
theorem receiver_add_fraction_le (pairs : ℕ) (ha : 0 < a) {h : Time} (hh : 0 ≤ h)
    (x : ℝ) (edge : U → ℝ) (hi : Integrable edge unifiedMeasure)
    (hp : ∀ t p, service t p + issuedCost t p +
      ENNReal.ofReal x * (P * (source dep t p : ℝ≥0∞)) ≤
        slot t p + P * ENNReal.ofReal (edge p) + tar t p + skips t p) :
    incurred + ENNReal.ofReal x * gross ≤ (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      (cost pairs a + (M * Direct.wireDebit dep τs cuts +
        (jointRate dep la c hk τs cuts target clockAt h + rise h))) :=
  receiver_add_fraction_of_split dep la c hk τs cuts target hR hb clockAt
    (budget := fixed pairs a) (splitTiming_bounds dep la c hk pairs hR ha)
    (jointBefore_rate dep la c hk τs cuts target hR clockAt hh) x edge hi hp

include hk hR in
private theorem probe_split (pairs : ℕ) :
    TimingSplit dep la c kn (fun _ _ => 0) (probeTimingRate dep la c kn pairs) := by
  obtain ⟨f,hm,hu,hr⟩ := probeTiming_bounds dep la c hk pairs hR
  refine ⟨f,hm,hr,fun t p => ?_⟩
  rw [add_zero]
  exact hu p t

omit pop [DecidableEq H] [Fintype H] in
private theorem earned_add (f g : Time → U → ℝ≥0∞) :
    earnedRate f + earnedRate g ≤ earnedRate (fun t p => f t p + g t p) := by
  have he : earnedRate f = ⨆ s : Time, ⨅ t ≥ s, (mean f) t / ENNReal.ofReal t := by
    rw [earnedRate,atTop_basis.liminf_eq_iSup_iInf]
    simp only [Set.mem_Ici,iSup_true]
  rw [he,ENNReal.iSup_add]
  refine iSup_le fun s => ?_
  rw [add_comm,earnedRate,← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  refine le_trans (add_le_add le_rfl (iInf₂_le t ht)) ?_
  rw [add_comm,← ENNReal.add_div]
  exact ENNReal.div_le_div_right (le_lintegral_add ..) _

include hR hb in
/-- Charge the positive part and retain the opposite part as a credit.
The lower credit rate and the upper charge rate can be dependent. -/
theorem receiver_add_balance {budget : ℝ≥0∞}
    (htime : TimingSplit dep la c kn clock budget) {q : ℝ≥0∞} (hq : longRun (mean charge) ≤ q)
    (spare : costFn) (edge : U → ℝ) (hi : Integrable edge unifiedMeasure)
    (hp : ∀ t p, service t p + clock t p + (P * (source dep t p : ℝ≥0∞) + spare t p) ≤
      slot t p + P * ENNReal.ofReal (edge p) + (skips t p + (D t p + charge t p))) :
    incurred + (gross + earnedRate spare) ≤ (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      ((budget + (motion + jump)) +
        (M * Direct.wireDebit dep τs cuts + q)) := by
  have hs : gross ≤ earnedRate (fun t p => P * (source dep t p : ℝ≥0∞)) := by
    simpa only [earnedRate,ENNReal.ofReal_one,one_mul] using fraction_rate dep c 1 hR
  exact receiver_add_earned dep la c hk τs cuts hR hb clock charge htime hq _
    ((add_le_add hs le_rfl).trans (earned_add _ spare)) edge hi hp

include hR hb in
/-- Charge the positive part and retain the opposite part as a credit.
The lower credit rate and the upper charge rate can be dependent. -/
theorem receiver_add_signed (pairs : ℕ) {q : ℝ≥0∞} (hq : longRun (mean charge) ≤ q)
    (spare : costFn) (edge : U → ℝ) (hi : Integrable edge unifiedMeasure)
    (hp : ∀ t p, service t p + (P * (source dep t p : ℝ≥0∞) + spare t p) ≤
      slot t p + P * ENNReal.ofReal (edge p) + (skips t p + (D t p + charge t p))) :
    incurred + (gross + earnedRate spare) ≤ (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      ((probeTimingRate dep la c kn pairs + (motion + jump)) +
        (M * Direct.wireDebit dep τs cuts + q)) := by
  refine receiver_add_balance dep la c hk τs cuts hR hb (fun _ _ => 0) charge
    (probe_split dep la c hk hR pairs) hq spare edge hi fun t p => ?_
  rw [add_zero]
  exact hp t p

include hR hb in
/-- Put the measured receiver interval on the same side as the service
charge before subtracting credit. Only the device and schedule allowance
is separated from that balance. -/
theorem receiver_add_clock (pairs : ℕ) (ha : 0 < a)
    {q : ℝ≥0∞} (hq : longRun (mean charge) ≤ q)
    (spare : costFn) (edge : U → ℝ) (hi : Integrable edge unifiedMeasure)
    (hp : ∀ t p, service t p + clockAt t p + (P * (source dep t p : ℝ≥0∞) + spare t p) ≤
      slot t p + P * ENNReal.ofReal (edge p) + (skips t p + (D t p + charge t p))) :
    incurred + (gross + earnedRate spare) ≤ (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      ((fixed pairs a + (motion + jump)) +
        (M * Direct.wireDebit dep τs cuts + q)) :=
  receiver_add_balance dep la c hk τs cuts hR hb clockAt charge
    (splitTiming_bounds dep la c hk pairs hR ha) hq spare edge hi hp

include hb hR in
/-- Use a bound on all three frame objectives independently of the
credit. Keep the actual shortfall without paying for potential
buffer increases and then deducting the slots they release. -/
theorem receiver_add_fraction_separate (pairs : ℕ)
    (x : ℝ) (edge : U → ℝ) (hi : Integrable edge unifiedMeasure)
    (hp : ∀ t p, service t p + issuedCost t p +
      ENNReal.ofReal x * (P * (source dep t p : ℝ≥0∞)) ≤
        slot t p + P * ENNReal.ofReal (edge p) + tar t p + skips t p) :
    incurred + ENNReal.ofReal x * gross ≤ (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      ((probeTimingRate dep la c kn pairs + (motion + jump)) + (M * Direct.wireDebit dep τs cuts +
        beforeRate dep la c hk τs cuts target)) := by
  refine receiver_add_fraction_of_split dep la c hk τs cuts target hR hb
    (fun _ _ => 0) (probe_split dep la c hk hR pairs) ?_ x edge hi hp
  simp only [beforeRate,beforeRises,jointBefore,add_zero,le_refl]

include hb hR in
/-- Source credit survives the common horizon limit. It uses the
slow capture rate, while the right hand side retains the actual
silence cost even when receiver clocks run faster. -/
theorem receiver_add_source_le (pairs : ℕ) (ha : 0 < a) {h : Time} (hh : 0 ≤ h) :
    incurred + gross ≤ (Z).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c +
      (cost pairs a + (M * Direct.wireDebit dep τs cuts +
        (jointRate dep la c hk τs cuts (source dep) clockAt h + rise h))) := by
  rw [← one_mul gross,← ENNReal.ofReal_one]
  apply receiver_add_fraction_le dep la c hk τs cuts (source dep) hR hb a pairs ha hh 1
    (fun _ => 0) (integrable_const _)
  intro t p
  simp only [ENNReal.ofReal_one,one_mul,ENNReal.ofReal_zero,mul_zero,add_zero]
  exact pay_withheld dep la c hk (source dep) t p le_rfl

end Joint

end Unisono.Solutions.Tight.Bellman.Supply.Deadline.Balance
