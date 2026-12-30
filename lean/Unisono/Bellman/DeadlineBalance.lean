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
private theorem unitPrice_ne_top (hr : 0 < R) : P ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hr.ne'))

private theorem opened_le_credit (h t : Time) (p : U) (n : ℕ) :
    P * (O h t p n : ℝ≥0∞) ≤ Switch.credit dep la c hk h t p := by
  refine le_iSup_of_le n (le_of_eq ?_)
  simp only [Switch.released_eq, ENNReal.ofReal_mul c.missed.coe_nonneg,
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast,← Finset.mul_sum,opened,Nat.cast_sum,unitPrice]
  ac_rfl

include hR

private theorem before_rate {h : Time} (hh : 0 ≤ h) :
    (longRun fun t => ∫⁻ p, beforeRises dep la c hk τs cuts target t p ∂unifiedMeasure) ≤
      rate dep la c hk τs cuts target h + ENNReal.ofReal (switchRate cfg tp h) := by
  refine (Switch.rate_le dep la c hk hR hh _).trans (add_le_add ?_ le_rfl)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => le_iInf fun n => ?_) _)
  exact tsub_le_tsub_left (opened_le_credit dep la c hk h t p n) _

private theorem withheld_eq (t : Time) (p : U) :
    P * (slots dep t p : ℝ≥0∞) - P * (I t p : ℝ≥0∞) =
      M * Restart.withheld dep la c hk t p := by
  have he : P * (slots dep t p : ℝ≥0∞) =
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
  rw [he,ENNReal.add_sub_cancel_left]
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

omit [Fintype H] in
private theorem frame_difference (t : Time) (p : U) :
    ((source dep t p - slots dep t p : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (startup dep p) := by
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
    have hs : 0 ≤ startup dep p := by unfold startup; positivity
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    by_cases hc : slots dep t p ≤ source dep t p
    · rw [Nat.cast_sub hc,sub_le_iff_le_add,slots,source,Nat.cast_sum,Nat.cast_sum,startup,
        show ↑R * (slow * lateStart dep p + 1) = ∑ _ : Fin R, (slow * lateStart dep p + 1) from by
          simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul],← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have hK : slow * (t - lateStart dep p) - 1 ≤ (speakerSampleCount dep p j t : ℝ) := by
        refine le_trans ?_ (speakerSampleCount_bounds dep p j ht).1
        refine sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_) (by positivity)) le_rfl
        exact single_le_sum (f := fun i => max 0 (PathSample.devStartTime (extractDyn p.2)
          (dep.device i))) (fun _ _ => le_max_left ..) (mem_univ j)
      linarith only [he,hK]
    rwa [Nat.sub_eq_zero_of_le (le_of_not_ge hc),Nat.cast_zero]
  simp [source,hb]

omit pop in
private theorem subtract_le {a b e : ℝ≥0∞} (h : a ≤ b + e) (x : ℝ≥0∞) :
    a - x ≤ b - x + e := by
  rw [tsub_le_iff_right,add_right_comm]
  exact h.trans (add_le_add le_tsub_add le_rfl)

private theorem shortfall_le (h t : Time) (p : U) :
    unserved dep la c hk τs cuts (source dep) h t p ≤
      unserved dep la c hk τs cuts (slots dep) h t p + P * ENNReal.ofReal (startup dep p) := by
  unfold unserved
  rw [ENNReal.iInf_add]
  refine le_iInf fun n => iInf_le_of_le n ?_
  have he : P * (source dep t p : ℝ≥0∞) ≤
      P * (slots dep t p : ℝ≥0∞) + P * ENNReal.ofReal (startup dep p) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (frame_difference dep t p) P))
    rw [← mul_add,← Nat.cast_add]
    exact mul_le_mul_right (Nat.cast_le.mpr (by omega)) _
  exact subtract_le (subtract_le (subtract_le he _) _) _

include hR in
/-- Output and source counts need not agree. The excess at startup has
finite expected cost, so the supply shortfall rate is no larger. -/
theorem source_rate_le (h : Time) :
    rate dep la c hk τs cuts (source dep) h ≤ rate dep la c hk τs cuts (slots dep) h := by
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
  exact (lintegral_mono (shortfall_le dep la c hk τs cuts h t)).trans_eq
    (lintegral_add_right' _ hm)

/-- Use the receiver's causal mute predictions in place of its withheld
commands. Subtract the same retrospective allowances on the same path. -/
def forecast (h t : Time) (p : U) :=
  ⨅ n, M * Restart.predicted dep la c hk t p -
    (D t p + P * (O h t p n : ℝ≥0∞))

include hR in
/-- The forecast reserve is independent of time. It vanishes from
the rate even after using correlated credits and a positive part. -/
theorem forecast_rate (h : Time) :
    (longRun fun t => ∫⁻ p, forecast dep la c hk τs cuts h t p ∂unifiedMeasure) =
      rate dep la c hk τs cuts (slots dep) h := by
  let e := ENNReal.ofReal ((commandMass dep kn : ℝ) + 1)
  have he : M * e ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have step {a b : ℝ≥0∞} (hab : a ≤ b + e) (x : ℝ≥0∞) : M * a - x ≤ M * b - x + M * e :=
    subtract_le ((mul_le_mul_right hab M).trans_eq (mul_add ..)) x
  have hs (t : Time) (p : U) (n : ℕ) :
      atPrefix dep la c hk τs cuts (slots dep) h t p n = M * Restart.withheld dep la c hk t p -
        (D t p + P * (O h t p n : ℝ≥0∞)) := by
    rw [atPrefix,beforeRises,withheld_eq dep la c hk hR,
      tsub_add_eq_tsub_tsub]
  unfold rate
  apply le_antisymm
  · refine rate_le_of_prefix he fun t p => ?_
    rw [unserved,ENNReal.iInf_add]
    refine le_iInf fun n => iInf_le_of_le n ?_
    rw [hs]
    exact step (Restart.prediction_prefix dep la c hk t p).2 _
  · refine rate_le_of_prefix he fun t p => ?_
    rw [forecast,ENNReal.iInf_add]
    refine le_iInf fun n => iInf_le_of_le n ?_
    rw [hs]
    exact step (Restart.prediction_prefix dep la c hk t p).1 _

end Unisono.Solutions.Tight.Bellman.Supply.Deadline.Balance
