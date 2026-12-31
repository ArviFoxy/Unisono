-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Forward
public import Unisono.Bellman.Service
public import Unisono.Bellman.ProbeDelivery
public import Unisono.Solutions.Adaptive.UnifiedTightDisruption
import Unisono.Solutions.Adaptive.UnifiedTightBlockLoss
import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
import Unisono.Solutions.Adaptive.UnifiedTightMutes
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

/-!
# From source blocks to guaranteed receiver service

Use at most one source block to justify each slot and at most one block's
worth of slots per original. The clocks, request fence, previous commands
and schedule are those of the implemented receiver throughout. A late but
intact original earns credit only when transport has already recovered it.
Only overwrites and wire losses are allowed through that test on credit.
For a receiver proposal after a fixed deadline, replace that visibility
test with full-prior charges on the two hosts and the emitted packet.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Supply
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open CleanWindows

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "B" => dep.devBlockSize none
local notation "U" => UnifiedSpace H R
local notation "W" => unifiedWorld dep
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "fast" => Real.exp maxClockLogRate
local notation "slow" => Real.exp (-maxClockLogRate)
local notation "M" => (c.missed : ℝ≥0∞)

section Capture

local notation "D" => ((B : ℝ) / dep.rate)
local notation "freq" => (dep.rate / fast / (B : ℝ))
local notation "tick" => (dep.rate * fast / (B : ℝ))
local notation "lead" => (slow * (((dep.captureBuffer-1 : ℕ) : ℝ) * D + 1/dep.rate))
local notation "pause" => min (D * fast) (lead / 2)
local notation "jitter" => (lead - pause)
local notation "busy" => min (pause) (D * slow)

def blocks (t : Time) := supplyPrefix dep.rate t B dep.captureBuffer

omit pop [DecidableEq H] [Fintype H] in
private theorem blocks_eq (t : Time) :
    blocks dep t = ⌊freq * t⌋₊ - dep.captureBuffer := by
  unfold blocks supplyPrefix
  rw [maxClockLogRateK_eq]
  rfl

omit pop [DecidableEq H] [Fintype H] in
private theorem blocks_le {t : Time} (ht : 0 ≤ t) :
    (blocks dep t : ℝ) ≤ tick * t := by
  rw [blocks_eq]
  have hp := dep.rate_pos
  have he := Real.one_le_exp maxClockLogRate_pos.le
  refine le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) ((Nat.floor_le
    (show 0 ≤ freq * t by positivity)).trans ?_)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((div_le_self hp.le he).trans (le_mul_of_one_le_right hp.le he)) (Nat.cast_nonneg _)) ht

omit [Fintype H] in
theorem kept_before (p : U) {t : Time} {b : ℕ} (hb : b < blocks dep t)
    (hk : (W p).source.kept b) : b ∈ handoversBefore dep p t := by
  rw [blocks_eq] at hb
  have hl : ((b+dep.captureBuffer : ℕ) : ℝ) < freq * t :=
    Nat.lt_of_lt_floor (by omega)
  have hf := Real.exp_pos maxClockLogRate
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (dep.devBlockSize_pos _)
  have h := (unifiedWorld_capture_sub_bounds dep p (Nat.zero_le ((b+dep.captureBuffer)*B))).2
  rw [unifiedWorld_capture_zero,sub_zero,Nat.cast_zero,sub_zero,Nat.cast_mul] at h
  rw [mem_handoversBefore]
  change decide ((W p).source.handed b <
    (W p).source.capture ((b+dep.captureBuffer)*B)) = true at hk
  refine (of_decide_eq_true hk).trans_le (h.trans ?_)
  rw [div_mul_eq_mul_div,lt_div_iff₀ hB,div_mul_eq_mul_div,lt_div_iff₀ hf] at hl
  rw [← mul_div_assoc,div_le_iff₀ dep.rate_pos]
  linarith only [hl]

def overwritten (t : Time) (p : U) : ℕ :=
  ((range (blocks dep t)).filter fun b => (W p).source.kept b = false).card

omit [Fintype H] in
private theorem measurable_overwritten (t : Time) :
    Measurable fun p => (overwritten dep t p : ℝ≥0∞) := by
  simp only [overwritten,← sum_boole]
  exact Finset.measurable_sum _ fun b _ => Measurable.ite
    (measurableSet_eq_fun ((unifiedWorld_measurableWorld dep).source_kept b) measurable_const)
    measurable_const measurable_const

private def initial (p : U) :=
  (W p).source.handed 0 - (W p).source.capture (B-1)

private def startup (s : ℝ) (t : Time) :=
  ∫⁻ p, ENNReal.ofReal (min (blocks dep t : ℝ) (initial dep p / s)) ∂unifiedMeasure

omit [Fintype H] in
private theorem startup_zero (s : ℝ) : longRun (startup dep s) = 0 := by
  have hi : Measurable (initial dep) := ((unifiedWorld_measurableWorld dep).handed 0).sub
    ((unifiedWorld_measurableWorld dep).capture _)
  have ht : 0 ≤ tick := div_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
    (Nat.cast_nonneg _)
  apply nonpos_iff_eq_zero.mp
  refine le_trans ?_ (longRun_min_linear_finite_eq_zero (P := unifiedMeasure)
    («B» := fun p => ENNReal.ofReal (initial dep p / s))
    (hi.div_const s).ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top) ht).le
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h
  refine ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _
  rw [ENNReal.ofReal_min]
  exact min_le_min (ENNReal.ofReal_le_ofReal (blocks_le dep h)) le_rfl

private def tail (δ : ℝ) :=
  callbackTailFourth / δ^4 + callbackTailFourth / (3 * (D * slow) * δ^3)

private def slope :=
  tail dep jitter + modulatedHostLoad * (fast * D) / busy

omit [DecidableEq H] [Fintype H] in
private theorem slope_nonneg : 0 ≤ slope dep := by
  have hr := dep.rate_pos
  have hd : 0 < D := div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos _)) hr
  have hl : 0 < lead := by positivity
  have hp : 0 < pause := lt_min (mul_pos hd (Real.exp_pos _)) (half_pos hl)
  have hδ : 0 < jitter := sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self hl))
  have hs : 0 < busy := lt_min hp (mul_pos hd (Real.exp_pos _))
  have hj := callbackTailFourth_nonneg (population := pop)
  have hm := modulatedHostLoad_nonneg (population := pop)
  unfold slope tail
  positivity

/-- Lost capture frames per second, in the same units as original loss. -/
def overwriteCap : ℝ≥0∞ :=
  let rates := overwriteRates dep.rate B dep.captureBuffer
  ENNReal.ofReal (rates.1 + rates.2)

omit [DecidableEq H] [Fintype H] [TimingSupport pop] in
private theorem cap_eq : overwriteCap dep = (B : ℝ≥0∞) * ENNReal.ofReal (tick * slope dep) := by
  have three : (AlgScalar.ofNat 3 : ℝ) = 3 := by
    change ((3 : ℕ) : ℝ) = 3
    norm_num
  have two : (sAdd s1 s1 : ℝ) = 2 := one_add_one_eq_two
  have hratio : (queueModulationRatio : ℝ) = QueueModulation.ratio :=
    QueueModulation.ratioAt_real _
  unfold overwriteCap overwriteRates firstLateRates
  rw [maxClockLogRateK_eq,three,hratio,two]
  let δ := jitter
  change ENNReal.ofReal ((B : ℝ) * (tick * (callbackTailFourth / (δ*δ*(δ*δ)) +
    callbackTailFourth / (3 * (D * slow) * (δ*δ*δ)))) +
    B * (tick * (modulatedHostLoad * (fast * D) / busy))) = _
  rw [show δ*δ*(δ*δ) = δ^4 by ring,show δ*δ*δ = δ^3 by ring,
    ← mul_add,← mul_add,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  rfl

def overwriteMean (t : Time) : ℝ≥0∞ :=
  (B : ℝ≥0∞) * ∫⁻ p, (overwritten dep t p : ℝ≥0∞) ∂unifiedMeasure

omit [Fintype H] in
/-- Host pauses can affect several captures. The initial queue contributes
zero asymptotic rate even when its mean is unknown. -/
theorem overwrite_le : longRun (overwriteMean dep) ≤ overwriteCap dep := by
  rw [cap_eq]
  refine (longRun_const_mul_le (ENNReal.natCast_ne_top B) _).trans (mul_le_mul_right ?_ _)
  let base := modulatedHostLoad * (jitter + busy) / busy
  let cost := fun t => ENNReal.ofReal (tick * slope dep * t + base)
  refine le_trans ?_ ((longRun_add_le (startup dep busy) cost).trans
    ((add_le_add (startup_zero dep busy).le
      (longRun_ofReal_linear_add_const_le _ _)).trans_eq (zero_add _)))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine ENNReal.div_le_div_right
    ((unified_source_unkept_count_lintegral_le dep (blocks dep t)).trans ?_) _
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have h := mul_le_mul_of_nonneg_right (blocks_le dep ht) (slope_nonneg dep)
  rw [mul_right_comm tick t] at h
  refine le_trans (le_of_eq ?_) (add_le_add h le_rfl)
  change (blocks dep t : ℝ) * tail dep jitter +
    modulatedHostLoad * (fast * ((blocks dep t : ℝ) * D) + jitter + busy) / busy =
    (blocks dep t : ℝ) * slope dep + base
  unfold slope base
  ring

end Capture

section Losses

/-- Deterministic debit for a prefix. Count original losses even when a
repair succeeds. The wire term already excludes unsent originals. -/
def debit (t : Time) (r : Fin R) (p : U) : ℕ :=
  B * overwritten dep t p + lostFrames dep la c hk r t p

def debitCap := overwriteCap dep + Exposure.analyticCap dep

omit [Fintype H] [TimingSupport pop] in
theorem debitCap_finite : debitCap dep ≠ ⊤ := by
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ?_⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)

private theorem measurable_debit (t : Time) (r : Fin R) :
    Measurable fun p => (debit dep la c hk t r p : ℝ≥0∞) := by
  simp only [debit,Nat.cast_add,Nat.cast_mul]
  exact (measurable_const.mul (measurable_overwritten dep t)).add
    (measurable_lostFrames dep la c hk r t)

omit pop [DecidableEq H] [Fintype H] in
private theorem common (hR : 0 < R) (f : U → ℕ) :
    Erasure.expectedCount (fun _ => f) = ∫⁻ p, (f p : ℝ≥0∞) ∂unifiedMeasure := by
  have hr : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  simp only [Erasure.expectedCount,roomMean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.inv_mul_cancel_left hr (ENNReal.natCast_ne_top _)]

theorem debit_le (hR : 0 < R) :
    longRun (fun t => Erasure.expectedCount (debit dep la c hk t)) ≤ debitCap dep := by
  refine le_trans ?_ ((longRun_add_le (overwriteMean dep) (Erasure.exposure dep la c hk)).trans
    (add_le_add (overwrite_le dep)
      ((Exposure.rate_le dep la c hk).trans (Exposure.rateCap_le_analytic dep la c hk))))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  have hm : ∀ _ : Fin R, Measurable fun p => ((B * overwritten dep t p : ℕ) : ℝ≥0∞) :=
    fun _ => by
      simp only [Nat.cast_mul]
      exact measurable_const.mul (measurable_overwritten dep t)
  refine le_trans (Erasure.expected_add (f := fun _ p => B * overwritten dep t p) hm
    (fun r => lostFrames dep la c hk r t)).le ?_
  dsimp only
  rw [Erasure.exposure_eq,common hR]
  simp only [Nat.cast_mul, overwriteMean,lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact le_rfl

/-- A block with no original loss and no capture overwrite must justify
each claim. Everything else can consume at most B units of credit. -/
private theorem charge_blocks (t : Time) (r : Fin R) (p : U) (f g : ℕ → ℕ)
    (hcap : ∀ b, f b ≤ B)
    (hgood : ∀ b, (W p).source.kept b → originalLost dep la c hk r b p = false → f b ≤ g b) :
    ∑ b ∈ range (blocks dep t), f b ≤ debit dep la c hk t r p +
      ∑ b ∈ range (blocks dep t), g b := by
  let wire := fun b => (originalLost dep la c hk r b p).toNat
  let sent := handoversBefore dep p t
  have hw : ∑ b ∈ range (blocks dep t), (if b ∈ sent then wire b else 0) ≤
      ∑ b ∈ sent, wire b := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset (fun b hb => (mem_filter.mp hb).2)
  simp only [debit,overwritten,lostFrames,capBlock_eq]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left B hw)) le_rfl)
  rw [← Nat.cast_id (Finset.card _),← sum_boole,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  by_cases hkept : (W p).source.kept b
  · have hm : b ∈ sent := kept_before dep p (mem_range.mp hb) hkept
    cases hl : originalLost dep la c hk r b p with
    | false => exact (hgood b hkept hl).trans (Nat.le_add_left _ _)
    | true =>
      simp only [hm,↓reduceIte,wire,hl,Bool.toNat_true,mul_one]
      exact (hcap b).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · rw [ite_eq_left (Bool.eq_false_iff.mpr hkept),mul_one]
    exact (hcap b).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end Losses

/-- Use a lower integral so that the service comparison also applies to
the full request history, without a measurability premise on that history. -/
def frameRate (f : Time → Fin R → U → ℕ) :=
  liminf (fun t => Erasure.expectedCount (f t) / ENNReal.ofReal t) atTop

private theorem transfer (hR : 0 < R) {f g : Time → Fin R → U → ℕ}
    (h : ∀ t r p, f t r p ≤ debit dep la c hk t r p + g t r p) :
    frameRate f ≤ frameRate g + debitCap dep := by
  apply transfer_margin (debitCap_finite dep) (debit_le dep la c hk hR)
  intro t
  exact (Erasure.count_mono (h t)).trans_eq
    ((Erasure.expected_add (f := debit dep la c hk t)
      (measurable_debit dep la c hk t) (g t)).trans (add_comm _ _))

section Transport
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel

private theorem delivered (hb : tightFreshAudioBudgetOk dep la c kn)
    (p : U) (r : Fin R) (b : ℕ) (hkeep : (W p).source.kept b)
    (hwire : originalLost dep la c hk r b p = false) :
    ∃ x y, originalPath dep la c hk p r b = .delivered x y := by
  unfold originalPath
  by_cases hr : dep.host r = dep.sender
  · rw [ite_eq_left hr]
    exact ⟨_,_,rfl⟩
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
    (originalIndex_of_budget dep la c hk p r b hb hr hkeep)
  have h : lossAtSend dep p dep.sender (dep.host r) ((W p).source.handed b) q = none := by
    simpa [originalLost,offsetLost,hr,hq] using hwire
  simp only [hr,↓reduceIte,hq,channelPacket,h]
  exact ⟨_,_,rfl⟩

private theorem receipt_by (p : U) (r : Fin R) (b : ℕ) (hkeep : (W p).source.kept b)
    {x y stop : Time} (hd : originalPath dep la c hk p r b = .delivered x y)
    (hu : (W p).source.handed b ≤ stop) (hy : y ≤ stop) :
    ∃ t, blockReceipt dep la c kn (W p) r b = some t ∧ t ≤ stop := by
  let delay := physicalDelay cfg tp r ((W p).source.capture (b * (cfg).capBlock))
  let L := delay stop
  have order (t : Time) : delay t ≤ L ↔ t ≤ stop := by
    let C := (W p).source.capture (b * (cfg).capBlock)
    let D := (sAdd (sDiv (AlgScalar.ofNat (tp).lookahead) (cfg).rate) kn.delayPad)
    change t - C + (cfg).speakerLead r + (cfg).outBlockDur r + D ≤
      stop - C + (cfg).speakerLead r + (cfg).outBlockDur r + D ↔ _
    simp only [add_le_add_iff_right,sub_le_sub_iff_right]
  have yes (t : ℝ) (h : t ≤ stop) : AlgScalar.le (delay t) L = true :=
    decide_eq_true ((order t).mpr h)
  have hf : originalFailure dep la c hk p r b L = none := by
    simp only [originalFailure,Adaptive.UnifiedTightPhysicalKernel.failure,hkeep,hd]
    rw [yes _ hu,yes _ hy]
    rfl
  have hr : receiptReady dep la c kn p r b L := by
    by_contra hm
    have hh := (Bool.and_eq_true_iff.mp (receipt_failure_le_physical dep la c hk p r b L hm)).1
    rw [hf] at hh
    contradiction
  dsimp only [receiptReady,meetsGrid] at hr
  cases h : blockReceipt dep la c kn (W p) r b with
  | some t =>
    rw [h, Option.any_some] at hr
    exact ⟨t,rfl,(order t).mp (of_decide_eq_true hr)⟩
  | none => rw [h] at hr; contradiction

/-- An intact original eventually authorizes its frames, possibly after playback. -/
theorem receipt_of_intact (hb : tightFreshAudioBudgetOk dep la c kn)
    (p : U) (r : Fin R) (b : ℕ) (hkeep : (W p).source.kept b)
    (hwire : originalLost dep la c hk r b p = false) :
    (blockReceipt dep la c kn (W p) r b).isSome := by
  obtain ⟨x,y,hd⟩ := delivered dep la c hk hb p r b hkeep hwire
  obtain ⟨t,ht,_⟩ := receipt_by dep la c hk p r b hkeep hd (le_max_left _ y) (le_max_right ..)
  rw [ht]
  rfl

/-- Count the frames of the deterministic prefix that the transport
ever authorizes at the speaker. This includes successful repairs. -/
def received (kn : TightKnobs ℝ) (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ b ∈ range (blocks dep t),
    if (blockReceipt dep la c kn (W p) r b).isSome then B else 0

private theorem prefix_received (hb : tightFreshAudioBudgetOk dep la c kn)
    (t : Time) (r : Fin R) (p : U) :
    blocks dep t * B ≤ debit dep la c hk t r p + received dep la c kn t r p := by
  unfold received
  rw [show blocks dep t * B = ∑ _b ∈ range (blocks dep t), B by simp]
  exact charge_blocks dep la c hk t r p (fun _ => B) _ (fun _ => le_rfl)
    (fun b hc hw => (ite_eq_left (receipt_of_intact dep la c hk hb p r b hc hw)).ge)

omit pop [DecidableEq H] [Fintype H] in
private theorem prefix_frames (t : Time) :
    dep.rate / fast * t ≤ (blocks dep t * B : ℕ) + (↑((dep.captureBuffer + 1) * B : ℕ) : ℝ) := by
  let v := dep.rate / fast / (B : ℝ) * t
  have h : ⌊v⌋₊ ≤ blocks dep t + dep.captureBuffer := by
    rw [blocks_eq]
    unfold v
    omega
  have hv := (Nat.lt_floor_add_one v).le.trans
    (add_le_add (Nat.cast_le.mpr h) le_rfl)
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (dep.devBlockSize_pos _)
  have hn := mul_le_mul_of_nonneg_right hv hB.le
  unfold v at hn
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hB.ne',Nat.cast_add] at hn
  push_cast
  linarith only [hn]

omit pop [DecidableEq H] [Fintype H] in
theorem prefix_rate (hR : 0 < R) :
    ENNReal.ofReal (dep.rate / fast) ≤ frameRate (H := H) (R := R)
      (fun t _ _ => blocks dep t * B) := by
  let a := ENNReal.ofReal (dep.rate / fast)
  let f := fun t => a * ENNReal.ofReal t
  let g := fun t => Erasure.expectedCount (H := H) (R := R) (fun _ _ => blocks dep t * B)
  let n := (dep.captureBuffer + 1) * B
  have h0 : longRun (fun _ => (n : ℝ≥0∞)) ≤ 0 := by
    simpa only [zero_mul,zero_add,ENNReal.ofReal_zero,ENNReal.ofReal_natCast] using
      longRun_ofReal_linear_add_const_le 0 n
  have hp (t : Time) : f t ≤ g t + n := by
    unfold f a g
    rw [← ENNReal.ofReal_mul (div_nonneg dep.rate_pos.le (Real.exp_pos _).le),common hR]
    simpa only [lintegral_const,measure_univ,mul_one,← Nat.cast_add,
      ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (prefix_frames dep t)
  have h := transfer_margin ENNReal.zero_ne_top h0 hp
  rw [add_zero] at h
  refine le_trans ?_ h
  change a ≤ _
  rw [← liminf_const (f := (atTop : Filter Time)) (b := a)]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr ht).ne'
    ENNReal.ofReal_ne_top).ge

include hk in
/-- With a sufficient fresh-audio lane, bound eventual transport supply
per second under the full prior. The rate is indexed by source time,
not receipt time. It gives no latency or playback guarantee on its own. -/
theorem received_rate (hR : 0 < R) (hb : tightFreshAudioBudgetOk dep la c kn) :
    ENNReal.ofReal (dep.rate / fast) - debitCap dep ≤ frameRate (received dep la c kn) := by
  rw [tsub_le_iff_right]
  exact (prefix_rate dep hR).trans (transfer dep la c hk hR (prefix_received dep la c hk hb))

end Transport

section Cache

omit pop in
/-- Holding the first frame of an aligned block gives a single interval
containing the entire block. The lookahead test needs that interval. -/
private theorem full_block {xs : List (ℕ × ℕ)} {b n : ℕ}
    (ha : AlignedSepHeld n xs) (hf : frameHeld xs (b*n)) :
    ∃ iv ∈ xs, iv.1 ≤ b*n ∧ (b+1)*n ≤ iv.2 := by
  obtain ⟨iv,hi,h⟩ := List.any_eq_true.mp hf
  obtain ⟨hl,hr⟩ := of_decide_eq_true h
  obtain ⟨j,hj⟩ := (ha.mem_props iv hi).2.1
  rw [hj,mul_comm n j] at hr
  refine ⟨iv,hi,hl,?_⟩
  rw [hj,mul_comm n j]
  exact Nat.mul_le_mul_right n (Nat.lt_of_mul_lt_mul_right hr)

omit pop in
/-- Consecutive visible blocks occupy one interval because the
controller merges adjacent intervals and stores whole blocks. -/
theorem full_window {xs : List (ℕ × ℕ)} {i j n : ℕ}
    (hn : 0 < n) (ha : AlignedSepHeld n xs) (hij : i ≤ j)
    (hf : ∀ b, i ≤ b → b ≤ j → frameHeld xs (b*n)) :
    ∃ iv ∈ xs, iv.1 ≤ i*n ∧ (j+1)*n ≤ iv.2 := by
  induction j, hij using Nat.le_induction with
  | base => exact full_block ha (hf i le_rfl le_rfl)
  | succ j hij ih =>
    obtain ⟨iv,hiv,hl,hr⟩ := ih (fun b hb hb' => hf b hb (Nat.le_succ_of_le hb'))
    obtain ⟨w,hw,hwl,hwr⟩ := full_block ha (hf (j+1) (Nat.le_succ_of_le hij) le_rfl)
    have he : iv = w := by
      have hi := Nat.mul_le_mul_right n (show i ≤ j+1+1 by omega)
      rcases Position.separated hn ha hiv hw with he | hgap | hgap
      · exact he
      · exact False.elim (by omega)
      exact False.elim (by omega)
    exact ⟨iv,hiv,hl,he.symm ▸ hwr⟩

private def wider (a b : ServiceBand ℝ) : Prop :=
  b.left ≤ a.left ∧ a.right ≤ b.right ∧ a.cut = b.cut

omit pop in
private theorem wider_band (la sw : ℕ) (old : Bool) (timing : ℝ × ℝ)
    {i j : ℕ × ℕ} (hl : j.1 ≤ i.1) (hr : i.2 ≤ j.2) :
    wider (serviceBand la sw old timing i) (serviceBand la sw old timing j) := by
  have hl' : (positionSpan (K := ℝ) la j).1 ≤ (positionSpan (K := ℝ) la i).1 := by
    unfold positionSpan
    apply Nat.cast_le.mpr
    simp only [beq_iff_eq]
    split_ifs <;> omega
  have hr' : (positionSpan (K := ℝ) la i).2 ≤ (positionSpan (K := ℝ) la j).2 :=
    sub_le_sub (Nat.cast_le.mpr hr) le_rfl
  refine ⟨max_le_max le_rfl hl',?_,rfl⟩
  cases old
  · exact min_le_min le_rfl hr'
  · exact min_le_min (min_le_min le_rfl hr') le_rfl

omit pop in
private theorem range_mono {a b : ServiceOffer ℝ} {x : ℝ × ℝ}
    (hw : ∀ v ∈ a.bands, ∃ w ∈ b.bands, wider v w) (hx : a.containsRange x) :
    b.containsRange x := by
  obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨v,hv,h⟩ := List.any_eq_true.mp hs
  obtain ⟨w,hw',hl,hr,hc⟩ := hw v hv
  obtain ⟨hy,hz⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl',hr'⟩ := Bool.and_eq_true_iff.mp hy
  rw [hc] at hz
  refine Bool.and_eq_true_iff.mpr ⟨hn,List.any_eq_true.mpr ⟨w,hw',?_⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (hl.trans (of_decide_eq_true hl')),
     decide_eq_true ((of_decide_eq_true hr').trans hr)⟩,hz⟩

omit pop [Fintype H] in
theorem widen_cache (a : AlgConfig H R ℝ) (params : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (orig : ℝ) (k : ℕ)
    {i : ℕ × ℕ} (hi : ∃ j ∈ st.held, j.1 ≤ i.1 ∧ i.2 ≤ j.2)
    {x : ℝ × ℝ} (hx : (serviceOffer a params h {st with held := [i]} now r orig k).containsRange x) :
    (serviceOffer a params h st now r orig k).containsRange x := by
  obtain ⟨j,hj,hl,hr⟩ := hi
  refine range_mono ?_ hx
  intro v hv
  have fresh : syncIsFresh a params.knobs h {st with held := [i]} now =
      syncIsFresh a params.knobs h st now := rfl
  have fence : stepAskedFenceOk a params h {st with held := [i]} now =
      stepAskedFenceOk a params h st now := rfl
  simp only [serviceOffer,fresh,fence] at hv ⊢
  split
  · next hyes =>
    rw [ite_eq_left hyes] at hv
    cases he : st.capRef with
    | none => simp [he] at hv
    | some y =>
      obtain ⟨ref,read,tgt⟩ := y
      simp only [he,List.mem_append,List.mem_map,List.mem_singleton,exists_eq_left] at hv
      rcases hv with rfl | rfl
      · exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,hj,rfl⟩)),
          wider_band _ _ true _ hl hr⟩
      · exact ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,hj,rfl⟩)),
          wider_band _ _ false _ hl hr⟩
  · next hno => simp [hno] at hv

end Cache

section Requests

local notation "offers" => Position.offerAt dep la c hk
local notation "u" => kn.speedBound
local notation "ctrl" => DerivedParams.playout tp

def request (p : U) (r : Fin R) (k : ℕ) :=
  requestStep dep la c hk p r (((W p).speaker r).blockOf k)

/-- Memory just before the slot. The initial state and the recurrence
in `Pace.offer_run` fix this history, including on muted callbacks. -/
def memory (p : U) (r : Fin R) : ℕ → Option (PlayMemory ℝ) :=
  Classical.choose (Pace.offer_run dep la c hk p r)

/-- Ask the regulator for its first candidate with an open guard.
The speed bound can put it in a different block from the target. -/
def attempt (p : U) (r : Fin R) (k : ℕ) :=
  firstSourceRequest tp (cfg).capBlock k (offers p r k).target (memory dep la c hk p r k)

/-- A block is visible when the transport has authorized it before
the request step, including exact ties in the event loop. -/
def visible (p : U) (r : Fin R) (b k : ℕ) : Prop :=
  b * (cfg).capBlock ∈ ((S).states (W p) la (request dep la c hk p r k)).held (dep.host r)

def offered (p : U) (r : Fin R) (b k : ℕ) (x : ℝ) : Bool :=
  let w := W p
  let d := w.speaker r
  let q := d.blockOf k
  let n := request dep la c hk p r k
  let h := dep.host r
  let st := tightHostStateAt dep la c kn w la h n
  let now := (w.clock h).read (d.asked q)
  let orig := stepAskedOrig1 cfg tp st now r (d.block q) (d.reported q)
  serviceFromBlock cfg tp h st now r orig k ((S).states w la n).handedNext b x

omit pop in
theorem permits_point {o : ServiceOffer ℝ} {x : ℝ}
    (h : o.containsRange (x,x)) : Position.permits o x := by
  obtain ⟨b,hb,hx⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h₁
  refine (Position.permits_iff ..).mpr
    ⟨b,hb,of_decide_eq_true hl,of_decide_eq_true hr,fun y hy => ?_⟩
  rw [hy] at h₂
  exact of_decide_eq_true h₂

omit pop in
theorem first_accepted (speed : ℝ) (playout : Playout ℝ)
    (guard : ℝ → Bool) (target : ℝ) (last : Option (PlayMemory ℝ)) (k : ℕ) {x : ℝ}
    (ha : availablePosition speed playout target last k (fun _ => true) = some x)
    (hg : guard x) :
    (playSampleStep speed playout guard target last k).2 = some x := by
  rcases last with _ | ⟨i,y,v,s⟩
  · simp only [availablePosition,playSampleStep] at ha ⊢
    split at ha
    · contradiction
    · next hn =>
      obtain rfl := Option.some.inj ha
      rw [ite_eq_right hn,ite_eq_left hg]
  · simp only [availablePosition,playSampleStep] at ha ⊢
    split <;> rename_i h
    · rw [ite_eq_left h] at ha
      obtain rfl := Option.some.inj ha
      rw [ite_eq_left hg]
    · rw [ite_eq_right h] at ha
      obtain rfl := Option.some.inj ha
      rw [ite_eq_left hg]

/-- If the first attempt fits one visible source block and passes
timing, the receiver issues exactly that position at this slot. -/
theorem visible_forces (p : U) (r : Fin R) (b k : ℕ) {x : ℝ}
    (ha : attempt dep la c hk p r k = some (b,x))
    (ho : offered dep la c hk p r b k x) (hv : visible dep la c hk p r b k) :
    commandPosition dep la c hk p r k = some x := by
  let n := request dep la c hk p r k
  have hi := tightHeldInv_run dep la c hk p la (Nat.zero_lt_of_lt r.isLt) n
  unfold offered serviceFromBlock at ho
  obtain ⟨hp,hx⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨_,he⟩ := Bool.and_eq_true_iff.mp hp
  have hb : 0 < (cfg).capBlock := by rw [capBlock_eq]; exact dep.devBlockSize_pos _
  have hf := hi.held_nonEvict (dep.host r) (b*(cfg).capBlock) hv
    (by rw [Nat.mul_div_cancel _ hb]; exact of_decide_eq_true he)
  have hg : Position.permits (offers p r k) x :=
    permits_point (widen_cache _ _ _ _ _ _ _ _ (full_block (hi.held_aligned _) hf) hx)
  obtain ⟨y,hy,heq⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨_,rfl⟩ := Prod.mk.inj heq
  have hr := (Classical.choose_spec (Pace.offer_run dep la c hk p r)).2 k
  have hl := first_accepted u ctrl (Position.permits (offers p r k))
    (offers p r k).target (memory dep la c hk p r k) k hy hg
  unfold memory at hl
  rw [hr] at hl
  exact hl

def proposal (p : U) (r : Fin R) (b k : ℕ) : Prop :=
  ∃ x, attempt dep la c hk p r k = some (b,x) ∧ offered dep la c hk p r b k x

/-- Require visibility for every intact original. Include the rest in
the gross count and debit them in full, even if repaired in time. -/
def eligible (p : U) (r : Fin R) (b k : ℕ) : Prop :=
  proposal dep la c hk p r b k ∧
    ((W p).source.kept b → originalLost dep la c hk r b p = false → visible dep la c hk p r b k)

def claims (p : U) (r : Fin R) (n b : ℕ) : ℕ :=
  min B ((range n).filter (eligible dep la c hk p r b)).card

def gross (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ b ∈ range (blocks dep t), claims dep la c hk p r (speakerSampleCount dep p r t) b

def assigned (p : U) (r : Fin R) (n b : ℕ) : ℕ :=
  ∑ k ∈ range n, if b = ((attempt dep la c hk p r k).getD (0,0)).1 then
    (commandState dep la c hk p r (k+1)).toNat else 0

private theorem intact (p : U) (r : Fin R) (n b : ℕ) (hc : (W p).source.kept b)
    (hw : originalLost dep la c hk r b p = false) :
    claims dep la c hk p r n b ≤ assigned dep la c hk p r n b := by
  refine (min_le_right _ _).trans ?_
  rw [← Nat.cast_id (Finset.card _),← sum_boole]
  refine sum_le_sum fun k _ => ?_
  split
  · next h =>
    obtain ⟨x,ha,ho⟩ := h.1
    rw [ha,commandState,visible_forces dep la c hk p r b k ha ho (h.2 hc hw)]
    simp
  · exact Nat.zero_le _

def commands (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ k ∈ range (speakerSampleCount dep p r t), (commandState dep la c hk p r (k+1)).toNat

theorem assigned_le (t : Time) (p : U) (r : Fin R) (N : ℕ) :
    ∑ b ∈ range N, assigned dep la c hk p r (speakerSampleCount dep p r t) b ≤
      commands dep la c hk t r p := by
  unfold assigned commands
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact Nat.zero_le _

/-- Per prefix, per speaker and per trajectory. A single overwritten
or lost original can cancel at most one block of opportunities, even
when repeated requests are correlated with the packet loss. -/
theorem gross_le (t : Time) (r : Fin R) (p : U) :
    gross dep la c hk t r p ≤ debit dep la c hk t r p + commands dep la c hk t r p := by
  let n := speakerSampleCount dep p r t
  exact (charge_blocks dep la c hk t r p (claims dep la c hk p r n) _
    (fun _ => min_le_left _ _) (intact dep la c hk p r n)).trans
    (add_le_add le_rfl (assigned_le dep la c hk t p r _))

theorem gross_rate_le (hR : 0 < R) :
    frameRate (gross dep la c hk) ≤ frameRate (commands dep la c hk) + debitCap dep :=
  transfer dep la c hk hR (gross_le dep la c hk)

theorem command_credit :
    M * frameRate (commands dep la c hk) = issuedCreditRate dep la c hk := by
  have he (t : Time) :
      expected dep la c hk true t = M * Erasure.expectedCount (commands dep la c hk t) := by
    rw [expected_eq,Erasure.expectedCount,← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun p => ?_
    have hq (r : Fin R) : covered (mask dep la c hk true p r) (speakerSampleCount dep p r t) =
        (commands dep la c hk t r p : ℝ) := by
      simp only [covered,Gap.occurrences,commands,mask,↓reduceIte,Bool.not_not,Nat.cast_sum]
      refine sum_congr rfl fun k _ => ?_
      cases commandState dep la c hk p r (k+1) <;> simp
    simp only [revenue,earnedAt,hq,roomMean,ENNReal.ofReal_mul c.missed.coe_nonneg,
      ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast]
    rw [mul_left_comm M,← Finset.mul_sum]
  unfold frameRate issuedCreditRate
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.coe_ne_top]
  simp_rw [he]
  exact congrArg (fun f : Time → ℝ≥0∞ => liminf f atTop)
    (funext fun t => (mul_assoc M (Erasure.expectedCount (commands dep la c hk t))
      (ENNReal.ofReal t)⁻¹).symm)

/-- The open quantity now counts single-block opportunities with clock,
timing, retention and arrival checks. There is no assumed delivery rate. -/
def netCredit : ℝ≥0∞ :=
  M * (frameRate (gross dep la c hk) - debitCap dep)

theorem netCredit_le (hR : 0 < R) : netCredit dep la c hk ≤ issuedCreditRate dep la c hk := by
  rw [← command_credit]
  exact mul_le_mul_right (tsub_le_iff_right.mpr (gross_rate_le dep la c hk hR)) _

end Requests

section Comparison
local notation "u" => kn.speedBound
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "motion" => c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn)
local notation "jump" => Pace.jumpRate dep la c kn
local notation "credit" => netCredit dep la c hk

/-- Charge this credit directly to the service component of the
between-update loss. Callback erasures are accounted for separately. -/
theorem service_add_net_le (hR : 0 < R) :
    serviceExcessRate dep la c (kn := kn) + credit ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + jump :=
  (add_le_add le_rfl (netCredit_le dep la c hk hR)).trans (Service.service_add_credit_le dep la c hk)

theorem settledBetween_add_net_le (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R) (n : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop + credit ≤
      settledTiming dep la c hk pairs +
        (motion + ((Z).avgExpectedCost unifiedMeasure (W) la c + jump)) :=
  (add_le_add le_rfl (netCredit_le dep la c hk hR)).trans
    (Service.settledBetween_le dep la c hk pairs clip hR n)

variable {x : ℝ × ℝ} {a : Fin R → ℝ}
  (hp : ∀ i, a i ∈ Set.Ioo 0 (slow * dep.speakerLead i))
local notation "room" => unplayedRoom cfg tp (EvalWeights.ofWeights c)
local notation "ret" => ENNReal.ofReal (Coverage.retained u x)
local notation "refund" => ENNReal.ofReal (Prod.fst x * (c.missed : ℝ) * (dep.rate / fast))
local notation "late" => ENNReal.ofReal (Callback.creditLimit dep c a)
local notation "fixed" => Coverage.net dep la c kn x

variable (kn) in
/-- Price the timing of covered frames, playback motion, extra skips and
device erasures. Each commanded slot earns its full missed-sample weight. -/
def probeAllowance (pairs : ℕ) (pauses : Fin R → ℝ) : ℝ≥0∞ :=
  probeTimingRate dep la c kn pairs + (motion + jump) +
    ENNReal.ofReal (Callback.creditLimit dep c pauses)

include hp in
/-- Charge only the better of the two clock histories, subject to the
admission cap. The receiver credit and probe prices are unconditional
prior functionals, not finite replay statistics. -/
theorem controller_add_probe_le (pairs : ℕ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c + credit ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + probeAllowance dep la c kn pairs a :=
  (add_le_add le_rfl (netCredit_le dep la c hk hR)).trans
    (Service.controller_add_issued_with dep la c hk hp hR (probeTiming_bounds dep la c hk pairs hR))

include hp in
theorem allLosses_add_probe_le (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u (EvalWeights.ofWeights c))) :
    deviceFloor dep la c u z pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        credit ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + probeAllowance dep la c kn pairs a :=
  (add_le_add (deviceFloor_add_allLosses_le dep la c hk clip hR hz pairs) le_rfl).trans
    (controller_add_probe_le dep la c hk hp pairs hR)

variable (kn) in
/-- Substitute an upper bound on the second moment of the probe
width. The prices of motion, skips and device erasures stay fixed. -/
def clockAllowance (pairs : ℕ) (pauses : Fin R → ℝ) (m : ℝ) : ℝ≥0∞ :=
  senderTimingRate dep la c kn pairs m + (motion + jump) +
    ENNReal.ofReal (Callback.creditLimit dep c pauses)

omit [Fintype H] in
theorem probeAllowance_le_clock (pairs : ℕ) {m : ℝ}
    (hm : (ProbeGrid.moment dep la c kn).toReal ≤ m) :
    probeAllowance dep la c kn pairs a ≤ clockAllowance dep la c kn pairs a m :=
  add_le_add (add_le_add (probeTimingRate_le_sender dep la c pairs hm) le_rfl) le_rfl

variable (kn) in
/-- Price timing from actual packet failures. In the comparison against
silence the other open rate is the receiver's gross service credit. -/
def deliveryAllowance (pairs : ℕ) (pauses δ : Fin R → ℝ) : ℝ≥0∞ :=
  clockAllowance dep la c kn pairs pauses (ProbeGrid.deliveryMoment dep la c kn δ)

variable {δ : Fin R → ℝ}

include hk in
theorem probeAllowance_le_delivery (hf : ∀ j, ProbeGrid.Fits tp (δ j)) (pairs : ℕ) (hR : 0 < R) :
    probeAllowance dep la c kn pairs a ≤ deliveryAllowance dep la c kn pairs a δ :=
  probeAllowance_le_clock dep la c pairs (ProbeGrid.moment_le_delivery dep la c hk hR hf)

include hp in
theorem controller_add_delivery_le (hf : ∀ j, ProbeGrid.Fits tp (δ j)) (pairs : ℕ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c + credit ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + deliveryAllowance dep la c kn pairs a δ :=
  (controller_add_probe_le dep la c hk hp pairs hR).trans
    (add_le_add le_rfl (probeAllowance_le_delivery dep la c hk hf pairs hR))

include hp in
theorem allLosses_add_delivery_le (hf : ∀ j, ProbeGrid.Fits tp (δ j)) (pairs : ℕ)
    (clip : ℝ≥0) (hR : 0 < R) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u (EvalWeights.ofWeights c))) :
    deviceFloor dep la c u z pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        credit ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + deliveryAllowance dep la c kn pairs a δ :=
  (allLosses_add_probe_le dep la c hk hp pairs clip hR hz).trans
    (add_le_add le_rfl (probeAllowance_le_delivery dep la c hk hf pairs hR))

include hp in
/-- Sufficient condition. A positive margin needs both probe coverage
and receiver opportunities under the full prior. -/
theorem below_silence_of_probes (pairs : ℕ) (hR : 0 < R)
    (h : probeAllowance dep la c kn pairs a < credit) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  by_contra! hle
  exact (ENNReal.add_lt_add_of_le_of_lt
    (unified_silence_avgExpectedCost_lt_top dep la c).ne hle h).not_ge
      (controller_add_probe_le dep la c hk hp pairs hR)

include hp in
/-- The full-prior controller comparison. The physical debit is explicit.
The rate of opportunities that meet the remaining tests is still open. -/
theorem controller_add_net_le (pairs : ℕ) (hR : 0 < R) (hx : Coverage.Feasible u room x) :
    (S).avgExpectedCost unifiedMeasure (W) la c + (refund + ret * credit) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + (fixed pairs + ret * late) :=
  (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_right (netCredit_le dep la c hk hR) _))).trans
      (Service.controller_add_issued_share_le dep la c hk hp pairs hR hx)

include hp in
/-- The same bound applies to the device floor plus the accumulated
Bellman losses for every permitted clipping level and floor parameter. -/
theorem allLosses_add_net_le (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R)
    (hx : Coverage.Feasible u room x) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u (EvalWeights.ofWeights c))) :
    deviceFloor dep la c u z pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        (refund + ret * credit) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + (fixed pairs + ret * late) :=
  (add_le_add (deviceFloor_add_allLosses_le dep la c hk clip hR hz pairs) le_rfl).trans
    (controller_add_net_le dep la c hk hp pairs hR hx)

include hp in
/-- Sufficient condition only. A finite simulation cannot prove its premise. -/
theorem below_silence_of_gross (pairs : ℕ) (hR : 0 < R) (hx : Coverage.Feasible u room x)
    (h : fixed pairs + ret * late < refund + ret * credit) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  Coverage.below_silence_of_issued_credit dep la c hk hp pairs hR hx
    (h.trans_le (add_le_add le_rfl (mul_le_mul_right
      (netCredit_le dep la c hk hR) _)))

end Comparison
namespace Deadline
open Exposure.Queue (hostGuard guardRate)
open Unisono.Spec.Streaming.RunMeasurable

variable (r : Fin R) (τ : ℝ)

omit [Fintype H] [DecidableEq H] [TimingSupport pop] in
theorem guardRate_eq :
    guardRate dep = (supplyHostRates dep.rate B).1 + (supplyHostRates dep.rate B).2.1 +
      (supplyHostRates dep.rate B).2.2 := by
  have two : (sAdd s1 s1 : ℝ) = 2 := one_add_one_eq_two
  unfold supplyHostRates sampledQueueRate disruptionRates disruptionRatesAt callbackMomentRate
  rw [Exposure.Queue.disruptionMoments_real, maxClockLogRateK_eq, two,
    Exposure.Queue.queueModulationRatio_real]
  let g := Exposure.Queue.gap dep
  change guardRate dep = dep.rate * fast * (fpDevCbJitterPow4Mean / (g*g*(g*g))) *
    callbackMomentRatio + Exposure.Queue.hostRate dep + Exposure.Queue.receiverRate dep
  rw [show g*g*(g*g) = g^4 by ring]
  rfl

def cutoff (p : U) (b : ℕ) :=
  supplyDeadline dep.rate B (Exposure.Queue.stamp dep p b) τ

/-- The application has authorized this block by the cutoff, including repairs. -/
def timely (kn : TightKnobs ℝ) (p : U) (b : ℕ) : Prop :=
  ∃ t, blockReceipt dep la c kn (W p) r b = some t ∧ t ≤ cutoff dep τ p b

omit [Fintype H] in
theorem measurable_cutoff (b : ℕ) : Measurable fun p => cutoff dep τ p b := by
  have he : (fun p => cutoff dep τ p b) =
      fun p => Exposure.Queue.stamp dep p b + Exposure.Queue.gap dep + τ := by
    funext p
    rw [cutoff,supplyDeadline,maxClockLogRateK_eq]
    rfl
  rw [he]
  exact (((unifiedWorld_measurableWorld dep).capture _).add_const _).add_const _

/-- A delivered original reaches the destination kernel after the
capture-based cutoff. Losses are already in the wire debit. -/
def kernelLate (b : ℕ) (p : U) : Prop :=
  let w := W p
  let u := w.source.handed b
  let i := originalIndex dep la c hk p r b
  dep.host r ≠ dep.sender ∧ i.isSome ∧
    (w.network.deliver dep.sender (dep.host r) u (i.getD 0)).isSome ∧
    cutoff dep τ p b < w.network.reach dep.sender (dep.host r) u (i.getD 0)

theorem measurableSet_kernelLate (b : ℕ) :
    MeasurableSet {p | kernelLate dep la c hk r τ b p} := by
  have hw := unifiedWorld_measurableWorld dep
  have hi := measurable_originalIndex dep la c hk r b
  have hx := (measurable_id.prodMk (hw.handed b)).prodMk
    (measurable_option_getD (measurable_const (a := 0)) hi)
  have hd := (hw.deliver dep.sender (dep.host r)).comp hx
  have hr := (hw.reach dep.sender (dep.host r)).comp hx
  exact (MeasurableSet.const _).inter ((measurableSet_option_isSome hi).inter
    ((measurableSet_option_isSome hd).inter (measurableSet_lt (measurable_cutoff dep τ b) hr)))

/-- The original itself reaches the application by the cutoff.
A successful repair alone can justify `timely` but cannot justify this. -/
def originalBy (p : U) (b : ℕ) : Prop :=
  (W p).source.kept b ∧ (W p).source.handed b ≤ cutoff dep τ p b ∧
  ∃ x y, originalPath dep la c hk p r b = .delivered x y ∧ y ≤ cutoff dep τ p b

theorem timely_of_originalBy (p : U) (b : ℕ) (ho : originalBy dep la c hk r τ p b) :
    timely dep la c r τ kn p b := by
  obtain ⟨hc,hu,_,_,hd,hy⟩ := ho
  exact receipt_by dep la c hk p r b hc hd hu hy

private theorem originalBy_of_clear (hb : tightFreshAudioBudgetOk dep la c kn) (hτ : 0 ≤ τ)
    (b : ℕ) (p : U) (hc : (W p).source.kept b) (hw : originalLost dep la c hk r b p = false)
    (hg : hostGuard dep r τ b p < 1) (hl : ¬ kernelLate dep la c hk r τ b p) :
    originalBy dep la c hk r τ p b := by
  have h := Exposure.Queue.hostGuard_clear dep r hg
  let u := (W p).source.handed b
  have hcut : u + τ ≤ cutoff dep τ p b := by
    rw [cutoff,supplyDeadline,maxClockLogRateK_eq]
    exact add_le_add h.1 le_rfl
  have hu : u ≤ cutoff dep τ p b := (le_add_of_nonneg_right hτ).trans hcut
  obtain ⟨x,y,hd⟩ := delivered dep la c hk hb p r b hc hw
  refine ⟨hc,hu,x,y,hd,?_⟩
  by_cases hr : dep.host r = dep.sender
  · simp only [originalPath,hr,↓reduceIte] at hd
    cases hd
    exact hu
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
    (originalIndex_of_budget dep la c hk p r b hb hr hc)
  simp only [originalPath,hr,↓reduceIte,hq] at hd
  have hv := channelPacket_delivered dep p dep.sender (dep.host r) u q hd
  have hs : (W p).network.reach dep.sender (dep.host r) u q ≤ cutoff dep τ p b := by
    refine le_of_not_gt fun he => hl ?_
    simp only [kernelLate,hq,Option.isSome_some,Option.getD_some,true_and]
    exact ⟨hr,Option.isSome_iff_exists.mpr ⟨y,hv⟩,he⟩
  unfold channelPacket at hd
  split at hd
  · contradiction
  cases hd
  rw [cutoff,supplyDeadline,maxClockLogRateK_eq] at hs ⊢
  exact h.2 _ hs

/-- A timely kernel arrival forces application authorization by the
cutoff unless the capture FIFO or one of the host queues is charged. -/
theorem timely_of_clear (hb : tightFreshAudioBudgetOk dep la c kn) (hτ : 0 ≤ τ)
    (b : ℕ) (p : U) (hc : (W p).source.kept b) (hw : originalLost dep la c hk r b p = false)
    (hg : hostGuard dep r τ b p < 1) (hl : ¬ kernelLate dep la c hk r τ b p) :
    timely dep la c r τ kn p b :=
  timely_of_originalBy dep la c hk r τ p b
    (originalBy_of_clear dep la c hk r τ hb hτ b p hc hw hg hl)

theorem visible_of_timely (p : U) (b k : ℕ) (ht : timely dep la c r τ kn p b)
    (hm : cutoff dep τ p b < ((W p).speaker r).asked (((W p).speaker r).blockOf k)) :
    visible dep la c hk p r b k := by
  let q := ((W p).speaker r).blockOf k
  let i := request dep la c hk p r k
  have hq := Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r q)
  have he : (S).eventTime (W p) la i = ((W p).speaker r).asked q := by
    unfold CodedSolution.eventTime
    rw [show earliest (((S).states (W p) la i).toState.key (W p))
      ((S).states (W p) la i).toState.due = some (.asked r q) from hq.2]
    rfl
  have hs : ((S).states (W p) la i).askedNext r = q := hq.1
  apply (blockReceipt_bounds dep la c r kn (W p) b i (by rw [hs,he])).1
  obtain ⟨t,ht,hle⟩ := ht
  rw [ht,Option.any_some,he]
  exact decide_eq_true (hle.trans_lt hm)

section Rates

local notation "Charge" => Fin R → ℕ → U → ℝ≥0∞

/-- A block can finance at most B attempts, even if it is requested
many times. Use the deterministic prefix in all three physical terms. -/
def blockPrice (f : Charge) (t : Time) (j : Fin R) (p : U) : ℝ≥0∞ :=
  (B : ℝ≥0∞) * ∑ b ∈ range (blocks dep t), f j b p

def price (f : Charge) (t : Time) : ℝ≥0∞ :=
  ∫⁻ p, roomMean (blockPrice dep f t) p ∂unifiedMeasure

variable {f g : Fin R → ℕ → UnifiedSpace H R → ℝ≥0∞}

omit pop [Fintype H] [DecidableEq H] in
theorem measurable_prefix (hf : ∀ j b, Measurable (f j b)) (t : Time) (j : Fin R) :
    Measurable (blockPrice dep f t j) :=
  measurable_const.mul (Finset.measurable_sum _ fun b _ => hf j b)

omit pop [Fintype H] [DecidableEq H] in
private theorem measurable_room (hf : ∀ j b, Measurable (f j b)) (t : Time) :
    Measurable (roomMean (blockPrice dep f t)) :=
  measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_prefix dep hf t j)

omit pop [Fintype H] [DecidableEq H] in
theorem price_add (hf : ∀ j b, Measurable (f j b)) (g : Charge) :
    price dep (fun j b p => f j b p + g j b p) = fun t => price dep f t + price dep g t := by
  funext t
  rw [price,price,price,← lintegral_add_left (measurable_room dep hf t)]
  simp only [roomMean,blockPrice,sum_add_distrib,mul_add]

omit pop [Fintype H] [DecidableEq H] in
theorem price_mono (h : ∀ j b p, f j b p ≤ g j b p) (t : Time) :
    price dep f t ≤ price dep g t := by
  exact lintegral_mono fun p => mul_le_mul_right
    (sum_le_sum fun j _ => mul_le_mul_right (sum_le_sum fun b _ => h j b p) _) _

omit pop [Fintype H] [DecidableEq H] in
private theorem subrange {t : Time} (ht : 0 ≤ t) :
    range (blocks dep t) ⊆ range (Exposure.Queue.blocks dep t) := by
  apply Finset.range_mono
  apply (Nat.le_div_iff_mul_le (dep.devBlockSize_pos none)).mpr
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr (dep.devBlockSize_pos none)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  refine le_trans ?_ (Nat.le_ceil _)
  rw [← le_div_iff₀ hb, mul_div_right_comm]
  exact blocks_le dep ht

omit pop [Fintype H] [DecidableEq H] in
theorem price_le (hR : 0 < R) (hf : ∀ j b, Measurable (f j b)) (d : Fin R → ℝ≥0∞)
    (hd : ∀ j, longRun (Exposure.Queue.bill dep (f j)) ≤ d j) :
    longRun (price dep f) ≤ (R : ℝ≥0∞)⁻¹ * ∑ j, d j := by
  let F (j : Fin R) := Exposure.Queue.bill dep (f j)
  have h (s : Finset (Fin R)) : longRun (fun t => ∑ j ∈ s, F j t) ≤ ∑ j ∈ s, d j := by
    induction s using Finset.induction_on with
    | empty => simp [longRun]
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact (longRun_add_le _ _).trans (add_le_add (hd i) ih)
  have hz : (R : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')
  refine le_trans ?_ ((longRun_const_mul_le hz _).trans (mul_le_mul_right (h univ) _))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  apply ENNReal.div_le_div_right
  rw [price, lintegral_mean (measurable_prefix dep hf t)]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  unfold F Exposure.Queue.bill
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun p => mul_le_mul_right (sum_le_sum_of_subset (subrange dep ht)) _

variable (τs : Fin R → ℝ)

def hosts (j : Fin R) := hostGuard dep j (τs j)

omit [Fintype H] in
theorem hosts_le (hR : 0 < R) (hτ : ∀ j, 0 ≤ τs j) :
    longRun (price dep (hosts dep τs)) ≤ ENNReal.ofReal (guardRate dep) := by
  refine (price_le dep hR (fun j => Exposure.Queue.measurable_hostGuard dep j (hτ j))
    (fun _ => ENNReal.ofReal (guardRate dep))
    (fun j => Exposure.Queue.hostGuard_rate dep j (hτ j))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top _)]

/-- Physical kernel lateness counts only delivered originals, regardless
of whether the receiver will use them or an earlier repair. -/
def lag (j : Fin R) (b : ℕ) (p : U) : ℝ≥0∞ :=
  if kernelLate dep la c hk j (τs j) b p then 1 else 0

private theorem measurable_lag (j : Fin R) (b : ℕ) :
    Measurable (lag dep la c hk τs j b) :=
  Measurable.ite (measurableSet_kernelLate dep la c hk j (τs j) b)
    measurable_const measurable_const

def kernelRate := longRun (price dep (lag dep la c hk τs))

/-- A persistent path event is charged on the deterministic source
prefix. Use its actual limiting frame rate, even when the capture clock
is faster. The event and all playback decisions can be dependent. -/
private def persistent (A : Fin R → Set U) (j : Fin R) (_ : ℕ) : U → ℝ≥0∞ :=
  (A j).indicator 1

variable {A : Fin R → Set (UnifiedSpace H R)}

omit pop [DecidableEq H] [Fintype H] in
private theorem measurable_persistent (hm : ∀ j, MeasurableSet (A j)) (j : Fin R) (b : ℕ) :
    Measurable (persistent A j b) :=
  measurable_one.indicator (hm j)

omit pop [DecidableEq H] [Fintype H] in
/-- The common source prefix contains at most the slow-clock frame count. -/
theorem prefix_upper {t : Time} (ht : 0 ≤ t) :
    (B : ℝ≥0∞) * (blocks dep t : ℝ≥0∞) ≤ ENNReal.ofReal (dep.rate / fast * t + 0) := by
  have hp := dep.rate_pos
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr (dep.devBlockSize_pos _)
  have hn : (blocks dep t : ℝ) ≤ dep.rate / fast / (B : ℝ) * t := by
    rw [blocks_eq]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have h := mul_le_mul_of_nonneg_right hn hb.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hb.ne'] at h
  rw [mul_comm, ← Nat.cast_mul, ← ENNReal.ofReal_natCast, add_zero]
  exact ENNReal.ofReal_le_ofReal (by rwa [Nat.cast_mul])

omit pop [DecidableEq H] [Fintype H] in
private theorem persistent_rate (hR : 0 < R) (hm : ∀ j, MeasurableSet (A j)) :
    longRun (price dep (persistent A)) ≤
      (R : ℝ≥0∞)⁻¹ * ∑ j, unifiedMeasure (A j) * ENNReal.ofReal (dep.rate / fast) := by
  have hn : (R : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')
  have hq : (R : ℝ≥0∞)⁻¹ * ∑ j, unifiedMeasure (A j) ≠ ⊤ :=
    ENNReal.mul_ne_top hn (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
  rw [← sum_mul, ← mul_assoc]
  refine le_trans ?_ ((longRun_const_mul_le hq _).trans (mul_le_mul_right
    (longRun_ofReal_linear_add_const_le (dep.rate / fast) 0) _))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply ENNReal.div_le_div_right
  rw [price, lintegral_mean (measurable_prefix dep (measurable_persistent hm) t), mul_assoc, sum_mul]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  simp only [blockPrice, persistent, sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_indicator_one (hm j), mul_comm]
  exact mul_le_mul_right (prefix_upper dep ht) _

private theorem lag_le (j : Fin R) (b : ℕ) (p : U) : lag dep la c hk τs j b p ≤ 1 := by
  unfold lag
  split <;> first | exact zero_le | exact le_rfl

theorem kernelRate_le_capture (hR : 0 < R) :
    kernelRate dep la c hk τs ≤ ENNReal.ofReal (dep.rate / fast) := by
  let all := fun _ : Fin R => (Set.univ : Set U)
  refine le_trans ?_ ((persistent_rate dep (A := all) hR (fun _ => MeasurableSet.univ)).trans_eq ?_)
  · refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
      (price_mono dep (fun j b p => ?_) t) _)
    rw [persistent,Set.indicator_of_mem (Set.mem_univ _)]
    exact lag_le dep la c hk τs j b p
  simp only [all, measure_univ, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top _)]

/-- Keep every late original on paths outside the static allowance. -/
def residual (events : Fin R → Set U) (j : Fin R) (b : ℕ) (p : U) : ℝ≥0∞ :=
  if p ∈ events j then 0 else lag dep la c hk τs j b p

private theorem split_by_path (hR : 0 < R) (hm : ∀ j, MeasurableSet (A j)) (cap : Fin R → ℝ≥0∞)
    (h : ∀ j, unifiedMeasure (A j) * ENNReal.ofReal (dep.rate / fast) ≤ cap j) :
    kernelRate dep la c hk τs ≤ (R : ℝ≥0∞)⁻¹ * (∑ j, cap j) +
      longRun (price dep (residual dep la c hk τs A)) := by
  let rem := residual dep la c hk τs A
  have hp (t : Time) : price dep (lag dep la c hk τs) t ≤
      price dep (persistent A) t + price dep rem t := by
    refine le_trans ?_ (congrFun (price_add dep (measurable_persistent hm) rem) t).le
    refine price_mono dep (fun j b p => ?_) t
    by_cases he : p ∈ A j
    · rw [persistent,Set.indicator_of_mem he]
      exact le_add_right (lag_le dep la c hk τs j b p)
    rw [show rem j b p = lag dep la c hk τs j b p from ite_eq_right he]
    exact le_add_self
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (hp t) _)) ?_
  exact (longRun_add_le _ _).trans (add_le_add ((persistent_rate dep hR hm).trans
    (mul_le_mul_right (sum_le_sum fun j _ => h j) _)) le_rfl)

/-- A local speaker has no network propagation charge. -/
def tailCap (pairs : ℕ) (j : Fin R) :=
  if dep.host j = dep.sender then 0 else
    ENNReal.ofReal (forcedMuteProbUpper Real.pi (τs j) pairs) * ENNReal.ofReal (dep.rate / fast)

def far (j : Fin R) := {p : U |
  τs j < PathSample.baseRtt (extractHyper p.1) dep.sender (dep.host j)}

def shortLag := residual dep la c hk τs (far dep τs)

/-- The residual counts only late delivered originals on links with
base round trip within the budget. -/
def splitRate (pairs : ℕ) :=
  (R : ℝ≥0∞)⁻¹ * (∑ j, tailCap dep τs pairs j) +
    longRun (price dep (shortLag dep la c hk τs))

theorem kernelRate_le_split (hR : 0 < R) (hτ : ∀ j, 0 < τs j) (pairs : ℕ) :
    kernelRate dep la c hk τs ≤ splitRate dep la c hk τs pairs := by
  have hm (j : Fin R) : MeasurableSet (far dep τs j) :=
    measurableSet_lt measurable_const ((measurable_baseRtt_hyper ..).comp measurable_fst)
  refine split_by_path dep la c hk τs hR hm _ fun j => ?_
  by_cases he : dep.sender = dep.host j
  · have h0 : far dep τs j = ∅ := Set.eq_empty_of_forall_notMem fun p h => by
      change τs j < PathSample.baseRtt _ _ _ at h
      rw [he,PathSample.baseRtt_self] at h
      exact (hτ j).not_gt h
    rw [h0,measure_empty,zero_mul]
    exact zero_le
  rw [tailCap, ite_eq_right (Ne.symm he)]
  refine mul_le_mul_left (le_trans ?_ (baseRtt_gt_prob_le (R := R) he (hτ j) pairs)) _
  have ha : MeasurableSet {θ : HyperSpace H R |
      τs j < PathSample.baseRtt (extractHyper θ) dep.sender (dep.host j)} :=
    measurableSet_lt measurable_const (measurable_baseRtt_hyper ..)
  rw [← lintegral_indicator_one (hm j), ← lintegral_indicator_one ha]
  exact (lintegral_unified_fst (measurable_one.indicator ha)).le

def forwardCap (z : ℝ) (pairs : ℕ) (j : Fin R) :=
  if dep.host j = dep.sender then 0 else
    ENNReal.ofReal (forwardTailUpper Real.pi (τs j) z pairs) * ENNReal.ofReal (dep.rate / fast)

def exceeds (j : Fin R) := {p : U | τs j < forwardDelay dep p (dep.host j)}

/-- The return path does not deliver audio. Late packets with a short
forward path still count here even when the round trip is long. -/
def forwardRate (z : ℝ) (pairs : ℕ) :=
  (R : ℝ≥0∞)⁻¹ * (∑ j, forwardCap dep τs z pairs j) +
    longRun (price dep (residual dep la c hk τs (exceeds dep τs)))

omit [Fintype H] [TimingSupport pop] in
private theorem measurable_exceeds (j : Fin R) : MeasurableSet (exceeds dep τs j) :=
  measurableSet_lt measurable_const (forwardDelay_measurable dep _)

omit [Fintype H] in
private theorem forward_cap (hτ : ∀ j, 0 < τs j) {z : ℝ} (hz : 0 ≤ z) (pairs : ℕ) (j : Fin R) :
    unifiedMeasure (exceeds dep τs j) * ENNReal.ofReal (dep.rate / fast) ≤ forwardCap dep τs z pairs j := by
  by_cases he : dep.sender = dep.host j
  · have h0 : exceeds dep τs j = ∅ := Set.eq_empty_of_forall_notMem fun p h => by
      change τs j < forwardDelay dep p (dep.host j) at h
      rw [forwardDelay,he,PathSample.baseRtt_self,mul_zero] at h
      exact (hτ j).not_gt h
    rw [h0,measure_empty,zero_mul]
    exact zero_le
  rw [forwardCap, ite_eq_right (Ne.symm he)]
  exact mul_le_mul_left (forward_gt_prob_le dep he (hτ j) hz pairs) _

theorem kernelRate_le_forward (hR : 0 < R) (hτ : ∀ j, 0 < τs j) {z : ℝ} (hz : 0 ≤ z) (pairs : ℕ) :
    kernelRate dep la c hk τs ≤ forwardRate dep la c hk τs z pairs :=
  split_by_path dep la c hk τs hR (measurable_exceeds dep τs) _ (forward_cap dep τs hτ hz pairs)

/-- The extra price beyond eventual transport supply. -/
def surcharge := ENNReal.ofReal (guardRate dep) + kernelRate dep la c hk τs

private def extra (j : Fin R) (b : ℕ) (p : U) :=
  hosts dep τs j b p + lag dep la c hk τs j b p

private theorem measurable_extra (hτ : ∀ j, 0 ≤ τs j) (j : Fin R) (b : ℕ) :
    Measurable (extra dep la c hk τs j b) :=
  (Exposure.Queue.measurable_hostGuard dep j (hτ j) b).add (measurable_lag dep la c hk τs j b)

private theorem extra_le (hR : 0 < R) (hτ : ∀ j, 0 ≤ τs j) :
    longRun (price dep (extra dep la c hk τs)) ≤ surcharge dep la c hk τs := by
  have hm (j : Fin R) (b : ℕ) : Measurable (hosts dep τs j b) :=
    Exposure.Queue.measurable_hostGuard dep j (hτ j) b
  unfold extra
  rw [price_add dep hm]
  exact (longRun_add_le _ _).trans (add_le_add (hosts_le dep τs hR hτ) le_rfl)

private def intactBy (j : Fin R) (p : U) (b : ℕ) : Prop :=
  (W p).source.kept b → originalLost dep la c hk j b p = false → timely dep la c j (τs j) kn p b

private theorem intactBy_of_clear (hb : tightFreshAudioBudgetOk dep la c kn)
    (hτ : ∀ j, 0 ≤ τs j) (j : Fin R) (b : ℕ) (p : U)
    (h : extra dep la c hk τs j b p < 1) : intactBy dep la c hk τs j p b := by
  intro hc hw
  apply timely_of_clear dep la c hk j (τs j) hb (hτ j) b p hc hw (lt_of_le_of_lt le_self_add h)
  intro hl
  exact h.not_ge (le_add_left (by rw [lag,ite_eq_left hl]))

omit pop [Fintype H] [DecidableEq H] in
/-- Move a prefix charge through the lower integral. Only the charge
has to be measurable. The receiver counts may use the entire history. -/
theorem transfer_charged (pay : Time → Charge) (upper : ℝ≥0∞)
    (hm : ∀ t j b, Measurable (pay t j b))
    (hr : longRun (fun t => price dep (pay t) t) ≤ upper)
    {x y : Time → Fin R → U → ℕ}
    (h : ∀ t j p, (x t j p : ℝ≥0∞) ≤ blockPrice dep (pay t) t j p + y t j p) :
    frameRate x ≤ frameRate y + upper := by
  by_cases hd : upper = ⊤
  · rw [hd]
    exact le_add_left le_top
  apply transfer_margin hd hr
  intro t
  rw [add_comm,price,Erasure.expectedCount,Erasure.expectedCount,
    ← lintegral_add_left (measurable_room dep (hm t) t)]
  refine lintegral_mono fun p => ?_
  simp only [roomMean,← mul_add,← sum_add_distrib]
  exact mul_le_mul_right (sum_le_sum fun j _ => h t j p) _

omit pop [Fintype H] [DecidableEq H] in
/-- Each failed deadline can cost at most B proposals. The charge
may depend on the prefix, including its transmission horizon. -/
private theorem move_charged (pay : Time → Charge) (upper : ℝ≥0∞)
    (hm : ∀ t j b, Measurable (pay t j b))
    (hr : longRun (fun t => price dep (pay t) t) ≤ upper)
    (x y : Time → Fin R → U → ℕ → ℕ)
    (hcap : ∀ t j p b, x t j p b ≤ B)
    (hgood : ∀ t j p b, b < blocks dep t → pay t j b p < 1 → x t j p b ≤ y t j p b) :
    frameRate (fun t j p => ∑ b ∈ range (blocks dep t), x t j p b) ≤
      frameRate (fun t j p => ∑ b ∈ range (blocks dep t), y t j p b) + upper := by
  refine transfer_charged dep pay upper hm hr fun t j p => ?_
  simp only [blockPrice,Nat.cast_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  by_cases hl : pay t j b p < 1
  · exact le_add_left (Nat.cast_le.mpr (hgood t j p b (mem_range.mp hb) hl))
  exact le_add_right ((Nat.cast_le.mpr (hcap t j p b)).trans
    (le_mul_of_one_le_right zero_le (not_lt.mp hl)))

/-- Transfer at most B slots per block to the physical bill. The
proposals may be correlated with delays, losses and repairs. -/
private theorem move (hb : tightFreshAudioBudgetOk dep la c kn)
    (hR : 0 < R) (hτ : ∀ j, 0 ≤ τs j)
    (x y : Time → Fin R → U → ℕ → ℕ)
    (hcap : ∀ t j p b, x t j p b ≤ B)
    (hgood : ∀ t j p b, intactBy dep la c hk τs j p b → x t j p b ≤ y t j p b) :
    frameRate (fun t j p => ∑ b ∈ range (blocks dep t), x t j p b) ≤
      frameRate (fun t j p => ∑ b ∈ range (blocks dep t), y t j p b) +
        surcharge dep la c hk τs := by
  exact move_charged dep (fun _ => extra dep la c hk τs) _ (fun _ => measurable_extra dep la c hk τs hτ)
    (extra_le dep la c hk τs hR hτ) x y hcap fun t j p b _ hl =>
      hgood t j p b (intactBy_of_clear dep la c hk τs hb hτ j b p hl)

def authorized (kn : TightKnobs ℝ) (t : Time) (j : Fin R) (p : U) :=
  ∑ b ∈ range (blocks dep t), if timely dep la c j (τs j) kn p b then B else 0

private def exceptLoss (t : Time) (j : Fin R) (p : U) :=
  ∑ b ∈ range (blocks dep t), if intactBy dep la c hk τs j p b then B else 0

private theorem exceptLoss_le (hR : 0 < R) :
    frameRate (exceptLoss dep la c hk τs) ≤
      frameRate (authorized dep la c τs kn) + debitCap dep := by
  refine transfer dep la c hk hR fun t j p => ?_
  unfold exceptLoss authorized
  refine charge_blocks dep la c hk t j p _ _
    (fun _ => by split <;> first | exact le_rfl | exact Nat.zero_le _) ?_
  intro b hc hw
  split
  · next h => rw [ite_eq_left (h hc hw)]
  · exact Nat.zero_le _

def totalDebit := surcharge dep la c hk τs + debitCap dep

/-- Each static allowance must pay its own residual before comparing
the two bounds. The prefix cap also applies when both sums exceed it. -/
def separateDebit (z : ℝ) (pairs : ℕ) :=
  ENNReal.ofReal (guardRate dep) + min (ENNReal.ofReal (dep.rate / fast))
    (min (splitRate dep la c hk τs pairs) (forwardRate dep la c hk τs z pairs)) + debitCap dep

theorem totalDebit_le (hR : 0 < R) (hτ : ∀ j, 0 < τs j) {z : ℝ} (hz : 0 ≤ z) (pairs : ℕ) :
    totalDebit dep la c hk τs ≤ separateDebit dep la c hk τs z pairs :=
  add_le_add (add_le_add le_rfl (le_min (kernelRate_le_capture dep la c hk τs hR)
    (le_min (kernelRate_le_split dep la c hk τs hR hτ pairs)
      (kernelRate_le_forward dep la c hk τs hR hτ hz pairs)))) le_rfl

include hk in
/-- Lower bound for actual authorization by a finite deadline, indexed
by source time. The remaining transit risk is a full-prior integral on
emitted originals, counted whether or not a position uses them. -/
theorem authorized_rate (hb : tightFreshAudioBudgetOk dep la c kn) (hR : 0 < R)
    (hτ : ∀ j, 0 ≤ τs j) :
    ENNReal.ofReal (dep.rate / fast) - totalDebit dep la c hk τs ≤
      frameRate (authorized dep la c τs kn) := by
  have h := move dep la c hk τs hb hR hτ (fun _ _ _ _ => B)
    (fun _ j p b => if intactBy dep la c hk τs j p b then B else 0)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ he => (ite_eq_left he).ge)
  simp only [sum_const,card_range,smul_eq_mul] at h
  rw [tsub_le_iff_right,totalDebit,add_comm (surcharge ..),← add_assoc]
  exact (prefix_rate dep hR).trans (h.trans (add_le_add (exceptLoss_le dep la c hk τs hR) le_rfl))

/-- A first proposal meeting the receiver's timing, buffer retention
and single-block checks after the deadline. No receipt test is used. -/
def mature (p : U) (j : Fin R) (b k : ℕ) : Prop :=
  proposal dep la c hk p j b k ∧
    cutoff dep (τs j) p b < ((W p).speaker j).asked (((W p).speaker j).blockOf k)

def offersByBlock (t : Time) (j : Fin R) (p : U) (b : ℕ) :=
  min B ((range (speakerSampleCount dep p j t)).filter (mature dep la c hk τs p j b)).card

def offersAfter (t : Time) (j : Fin R) (p : U) :=
  ∑ b ∈ range (blocks dep t), offersByBlock dep la c hk τs t j p b

/-- The same surcharge covers all late requests for the block. No
independence between the chosen position and past availability. -/
theorem offersAfter_le (hb : tightFreshAudioBudgetOk dep la c kn) (hR : 0 < R)
    (hτ : ∀ j, 0 ≤ τs j) :
    frameRate (offersAfter dep la c hk τs) ≤
      frameRate (gross dep la c hk) + surcharge dep la c hk τs := by
  refine move dep la c hk τs hb hR hτ (offersByBlock dep la c hk τs)
    (fun t j p => claims dep la c hk p j (speakerSampleCount dep p j t))
    (fun _ _ _ _ => min_le_left ..) ?_
  intro t j p b hint
  refine min_le_min le_rfl (card_le_card fun k h => ?_)
  obtain ⟨hk',ha,ht⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hk',ha,fun hc hw =>
    visible_of_timely dep la c hk j (τs j) p b k (hint hc hw) ht⟩

def credit := M * (frameRate (offersAfter dep la c hk τs) - totalDebit dep la c hk τs)

theorem credit_le (hb : tightFreshAudioBudgetOk dep la c kn) (hR : 0 < R)
    (hτ : ∀ j, 0 ≤ τs j) :
    credit dep la c hk τs ≤ netCredit dep la c hk := by
  rw [credit,netCredit,totalDebit,tsub_add_eq_tsub_tsub]
  exact mul_le_mul_right (tsub_le_tsub_right
    (tsub_le_iff_right.mpr (offersAfter_le dep la c hk τs hb hR hτ)) _) _

section Joint
open Exposure.Queue (deadlineQueues deadlineQueueRate clearWire allowance)

omit [Fintype H] in
/-- A clear block cannot be overwritten if the capture device holds
at least two blocks. The extra sample after the stamp makes the
inequality strict even at the slowest capture rate. -/
theorem kept_of_clear (hc : 1 < dep.captureBuffer) {j : Fin R} {p : U} {b : ℕ}
    (h : deadlineQueues dep j (τs j) b p < 1) : (W p).source.kept b := by
  have hh := (Exposure.Queue.hostGuard_clear dep j
    (lt_of_le_of_lt (Exposure.Queue.hostGuard_le_deadlineQueues dep j _ _ _) h)).1
  have hB := dep.devBlockSize_pos none
  have hmul := Nat.mul_le_mul_right B (show b + 1 + 1 ≤ b + dep.captureBuffer by omega)
  rw [Nat.succ_mul (b+1)] at hmul
  have hn : (b+1)*B - 1 + B < (b + dep.captureBuffer)*B := by
    have : 0 < (b+1)*B := Nat.mul_pos (Nat.succ_pos b) hB
    omega
  have ht := (unifiedWorld_capture_sub_bounds dep p
    (show (b+1)*B-1 ≤ (b+dep.captureBuffer)*B by omega)).1
  change decide ((W p).source.handed b < (W p).source.capture ((b+dep.captureBuffer)*B)) = true
  refine decide_eq_true (hh.trans_lt (lt_sub_iff_add_lt'.mp (lt_of_lt_of_le ?_ ht)))
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  apply div_lt_div_of_pos_right _ dep.rate_pos
  rw [lt_sub_iff_add_lt',← Nat.cast_add]
  exact Nat.cast_lt.mpr hn

omit [Fintype H] [TimingSupport pop] in
theorem deadlineQueueRate_eq (j : Fin R) :
    deadlineQueueRate dep j = supplyQueueRate dep.rate B (decide (dep.host j = dep.sender)) := by
  unfold deadlineQueueRate supplyQueueRate
  by_cases he : dep.host j = dep.sender
  · simp only [he, ↓reduceIte, decide_true]
    exact guardRate_eq dep
  simp only [he, ↓reduceIte, decide_false, Bool.false_eq_true]
  have two : (sAdd s1 s1 : ℝ) = 2 := one_add_one_eq_two
  change Exposure.Queue.perRemote dep + Exposure.Queue.receiverRate dep =
    Exposure.Queue.perRemote dep + (supplyHostRates dep.rate B).2.2
  unfold supplyHostRates sampledQueueRate
  rw [maxClockLogRateK_eq,two,Exposure.Queue.queueModulationRatio_real]
  rfl

/-- Wire losses on original packets outside the charge for sender
pauses, FIFO spill, link pauses, outages and the two storm queues. -/
def quietLoss (t : Time) (j : Fin R) (b : ℕ) (p : U) :=
  clearWire dep j b p * Erasure.hit dep la c hk j t (fun _ => 0) b p

private theorem measurable_quietLoss (t : Time) (j : Fin R) (b : ℕ) :
    Measurable (quietLoss dep la c hk t j b) :=
  (Exposure.Queue.measurable_clearWire dep j b).mul
    (Measurable.tsum fun q => measurable_offsetLoss dep la c hk j b q t 0)

private theorem quietLoss_eq (t : Time) (j : Fin R) (b : ℕ) (p : U) :
    quietLoss dep la c hk t j b p = clearWire dep j b p *
      (if b ∈ handoversBefore dep p t then ((originalLost dep la c hk j b p).toNat : ℝ≥0∞)
       else 0) :=
  congrArg (clearWire dep j b p * ·) (sum_slotLoss dep la c hk j b t p)

/-- The decision to emit a packet may depend on earlier losses.
Only its own two independent uniforms are integrated out here. -/
theorem quietLoss_le (t : Time) (j : Fin R) (b : ℕ) :
    (∫⁻ p, quietLoss dep la c hk t j b p ∂unifiedMeasure) ≤
      if dep.host j = dep.sender then 0 else Exposure.background := by
  have hw : ∀ p, clearWire dep j b p ≤ 1 := fun p => by
    unfold clearWire
    split <;> first | exact le_rfl | exact zero_le
  refine (Erasure.weighted_hit dep la c hk j t (fun _ => 0)
    (Exposure.Queue.measurable_clearWire dep j b) hw b
    (fun q p _ u v => Exposure.Queue.clearWire_fixed dep j b p q u v)).le.trans ?_
  by_cases he : dep.host j = dep.sender
  · simp only [Erasure.price,sum_slotRisk,originalRisk,ite_eq_left he,ite_self,mul_zero,lintegral_zero]
    exact le_rfl
  rw [ite_eq_right he]
  obtain ⟨f,_,hf,hx⟩ := Exposure.block_envelope dep j b
  refine le_trans (lintegral_mono fun p => ?_) hf
  rw [Erasure.price,sum_slotRisk,clearWire]
  split
  · next h =>
    rw [one_mul]
    have ha := hx p
    rw [Exposure.Queue.disruption_eq_zero dep j p b h, ENNReal.ofReal_zero,add_zero] at ha
    unfold originalRisk
    split_ifs <;> first | exact zero_le | exact ha
  rw [zero_mul]
  exact zero_le

omit pop [Fintype H] [DecidableEq H] in
/-- Any per-block mean bound applies at the slow source rate for this
prefix. The charges may be dependent across blocks and speakers. -/
theorem price_per_block {pay : Time → Fin R → ℕ → UnifiedSpace H R → ℝ≥0∞}
    (hf : ∀ t j b, Measurable (pay t j b)) (d : Fin R → ℝ≥0∞)
    (hd : (R : ℝ≥0∞)⁻¹ * ∑ j, d j ≠ ⊤)
    (h : ∀ t j b, (∫⁻ p, pay t j b p ∂unifiedMeasure) ≤ d j) :
    longRun (fun t => price dep (pay t) t) ≤
      ((R : ℝ≥0∞)⁻¹ * ∑ j, d j) * ENNReal.ofReal (dep.rate / fast) := by
  refine le_trans ?_ ((longRun_const_mul_le hd _).trans
    (mul_le_mul_right (longRun_ofReal_linear_add_const_le (dep.rate / fast) 0) _))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply ENNReal.div_le_div_right
  rw [price,lintegral_mean (measurable_prefix dep (hf t) t),
    mul_assoc,sum_mul]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  have hm := hf t j
  unfold blockPrice
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_finsetSum _ (fun b _ => hm b)]
  refine (mul_le_mul_right (sum_le_sum fun b _ => h t j b) _).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,mul_comm]
  exact mul_le_mul_right (prefix_upper dep ht) _

theorem quietLoss_rate :
    longRun (fun t => price dep (quietLoss dep la c hk t) t) ≤
      Exposure.backgroundShare dep * ENNReal.ofReal (dep.rate / fast) := by
  exact price_per_block dep (measurable_quietLoss dep la c hk) _
    (Exposure.backgroundShare_ne_top dep) (quietLoss_le dep la c hk)

/-- The remaining lateness is measured only on blocks whose queues
are clear and whose forward propagation fits the chosen deadline. -/
def quietLag (j : Fin R) (b : ℕ) (p : U) :=
  if deadlineQueues dep j (τs j) b p < 1 then
    residual dep la c hk τs (exceeds dep τs) j b p
  else 0

theorem quietLag_rate_le :
    longRun (price dep (quietLag dep la c hk τs)) ≤
      longRun (price dep (residual dep la c hk τs (exceeds dep τs))) := by
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (price_mono dep (fun j b p => ?_) t) _)
  unfold quietLag
  split <;> first | exact le_rfl | exact zero_le

omit [Fintype H] [TimingSupport pop] in
theorem stallCap_eq (j : Fin R) : Exposure.Queue.stallCap dep j =
    if dep.host j = dep.sender then 0 else stallRate dep.rate B := by
  unfold Exposure.Queue.stallCap
  by_cases he : dep.host j = dep.sender
  · rw [ite_eq_left he,ite_eq_left he]
  rw [ite_eq_right he,ite_eq_right he]
  have two : (sAdd s1 s1 : ℝ) = 2 := one_add_one_eq_two
  have hm : (stallMoments : ℝ × ℝ) = (fpStallLoad,fpStallRate) := by
    unfold stallMoments responseVariance squared fpStallRate fpStallLoad
    rw [two]
    simp only [sq]
    let l := pop.stallLoad
    let d := pop.stallDuration
    let x := l.intercept + (l.slope*l.slope*networkVariance + l.sd*l.sd) / 2
    let y := d.logSd*d.logSd / 2
    refine Prod.ext rfl ?_
    change pop.stallCap * 2 * (1/d.median) * Real.exp (x+y) =
      pop.stallCap * 2 * Real.exp x * ((1/d.median) * Real.exp y)
    rw [Real.exp_add]
    ring
  unfold stallRate
  rw [hm]
  unfold sampledQueueRate
  rw [two,maxClockLogRateK_eq]
  rfl

/-- Speaker average of the remote stall allowances. No local link is
charged. Only packets still late on a free MAC queue remain open. -/
def stallAllowance :=
  (R : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal (if dep.host j = dep.sender then 0 else stallRate dep.rate B)

omit [Fintype H] in
theorem stall_price_le (hR : 0 < R) :
    longRun (price dep (fun j b => Exposure.Queue.stall dep j b)) ≤ stallAllowance dep := by
  refine price_le dep hR (fun j b => Exposure.Queue.measurable_stall dep j b) _ fun j => ?_
  rw [← stallCap_eq]
  exact Exposure.Queue.stall_rate dep j

/-- Residual delay only on packets whose actual MAC queue is free at
release. The other queue and propagation exclusions are unchanged. -/
def unblockedLag (j : Fin R) (b : ℕ) (p : U) : ℝ≥0∞ :=
  let rel := PathSample.released (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host j)
    ((W p).source.handed b)
  if 0 < Processes.backlog (PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2)
    dep.sender (dep.host j)) rel then 0 else quietLag dep la c hk τs j b p

private theorem quietLag_le (j : Fin R) (b : ℕ) (p : U) :
    quietLag dep la c hk τs j b p ≤
      Exposure.Queue.stall dep j b p + unblockedLag dep la c hk τs j b p := by
  unfold unblockedLag
  dsimp only
  split
  · next hm =>
    rw [add_zero]
    unfold quietLag residual lag
    split
    · next hq =>
      split
      · exact zero_le
      split
      · next hl =>
        have hr : dep.host j ≠ dep.sender := hl.1
        rw [deadlineQueues,ite_eq_right hr] at hq
        rw [Exposure.Queue.stall_at_release dep j p b hr (lt_of_le_of_lt le_self_add hq),
          ite_eq_left hm]
      exact zero_le
    exact zero_le
  exact le_add_self

theorem quietLag_le_stall_add_unblocked (hR : 0 < R) :
    longRun (price dep (quietLag dep la c hk τs)) ≤ stallAllowance dep +
      longRun (price dep (unblockedLag dep la c hk τs)) := by
  have h := price_mono dep (quietLag_le dep la c hk τs)
  rw [price_add dep (fun j b => Exposure.Queue.measurable_stall dep j b)] at h
  exact (limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (h t) _)).trans
    ((longRun_add_le _ _).trans (add_le_add (stall_price_le dep hR) le_rfl))

def requestDebit (z : ℝ) (pairs : ℕ) :=
  (R : ℝ≥0∞)⁻¹ * (∑ j, ENNReal.ofReal (supplyQueueRate dep.rate B (decide (dep.host j = dep.sender)))) +
    (Exposure.backgroundShare dep * ENNReal.ofReal (dep.rate / fast) +
    (R : ℝ≥0∞)⁻¹ * ∑ j, forwardCap dep τs z pairs j)

def jointDebit (z : ℝ) (pairs : ℕ) :=
  requestDebit dep τs z pairs + longRun (price dep (quietLag dep la c hk τs))

private def physicalCharge (t : Time) (j : Fin R) (b : ℕ) (p : U) :=
  deadlineQueues dep j (τs j) b p + (quietLoss dep la c hk t j b p +
    persistent (exceeds dep τs) j b p)

private theorem measurable_physical (hτ : ∀ j, 0 < τs j) (t : Time) (j : Fin R) (b : ℕ) :
    Measurable (physicalCharge dep la c hk τs t j b) :=
  (Exposure.Queue.measurable_deadlineQueues dep j (hτ j).le b).add
    ((measurable_quietLoss dep la c hk t j b).add
      (measurable_persistent (measurable_exceeds dep τs) j b))

private theorem measurable_quietLag (hτ : ∀ j, 0 < τs j) (j : Fin R) (b : ℕ) :
    Measurable (quietLag dep la c hk τs j b) :=
  Measurable.ite
    (measurableSet_lt (Exposure.Queue.measurable_deadlineQueues dep j (hτ j).le b) measurable_const)
    (Measurable.ite (measurable_exceeds dep τs j) measurable_const (measurable_lag dep la c hk τs j b))
    measurable_const

private theorem physicalCharge_rate (hR : 0 < R) (hτ : ∀ j, 0 < τs j) {z : ℝ}
    (hz : 0 ≤ z) (pairs : ℕ) :
    longRun (fun t => price dep (physicalCharge dep la c hk τs t) t) ≤ requestDebit dep τs z pairs := by
  let q := fun j => deadlineQueues dep j (τs j)
  have hq : ∀ j b, Measurable (q j b) :=
    fun j => Exposure.Queue.measurable_deadlineQueues dep j (hτ j).le
  let wire := quietLoss dep la c hk
  let path := persistent (exceeds dep τs)
  have ha (t : Time) : price dep (physicalCharge dep la c hk τs t) t =
      price dep q t + (price dep (wire t) t + price dep path t) := by
    rw [← congrFun (price_add dep (measurable_quietLoss dep la c hk t) path) t,
      ← congrFun (price_add dep hq _) t]
    rfl
  simp_rw [ha]
  refine (longRun_add_le _ _).trans (add_le_add (price_le dep hR hq _ ?_)
    ((longRun_add_le _ _).trans (add_le_add (quietLoss_rate dep la c hk) ?_)))
  · intro j
    rw [← deadlineQueueRate_eq]
    exact Exposure.Queue.deadlineQueues_rate dep j (hτ j).le
  exact (persistent_rate dep hR (measurable_exceeds dep τs)).trans
    (mul_le_mul_right (sum_le_sum fun j _ => forward_cap dep τs hτ hz pairs j) _)

private def jointCharge (t : Time) (j : Fin R) (b : ℕ) (p : U) :=
  physicalCharge dep la c hk τs t j b p + quietLag dep la c hk τs j b p

private theorem measurable_joint (hτ : ∀ j, 0 < τs j) (t : Time) (j : Fin R) (b : ℕ) :
    Measurable (jointCharge dep la c hk τs t j b) :=
  (measurable_physical dep la c hk τs hτ t j b).add (measurable_quietLag dep la c hk τs hτ j b)

private theorem jointCharge_rate (hR : 0 < R) (hτ : ∀ j, 0 < τs j) {z : ℝ}
    (hz : 0 ≤ z) (pairs : ℕ) :
    longRun (fun t => price dep (jointCharge dep la c hk τs t) t) ≤ jointDebit dep la c hk τs z pairs := by
  have ha (t : Time) : price dep (jointCharge dep la c hk τs t) t =
      price dep (physicalCharge dep la c hk τs t) t + price dep (quietLag dep la c hk τs) t :=
    congrFun (price_add dep (measurable_physical dep la c hk τs hτ t) _) t
  simp_rw [ha]
  exact (longRun_add_le _ _).trans (add_le_add
    (physicalCharge_rate dep la c hk τs hR hτ hz pairs) le_rfl)

/-- A charge below one guarantees the original was retained, sent,
delivered and processed by the cutoff. All events use the same block. -/
private theorem joint_clear (hc : 1 < dep.captureBuffer) (hb : tightFreshAudioBudgetOk dep la c kn)
    (hτ : ∀ j, 0 < τs j) {t : Time} {b : ℕ} (hr : b < blocks dep t) (j : Fin R) (p : U)
    (h : jointCharge dep la c hk τs t j b p < 1) :
    originalBy dep la c hk j (τs j) p b := by
  simp only [jointCharge,physicalCharge,add_assoc] at h
  have hq : deadlineQueues dep j (τs j) b p < 1 := lt_of_le_of_lt le_self_add h
  have kept := kept_of_clear dep τs hc hq
  have hw : originalLost dep la c hk j b p = false := by
    by_cases he : dep.host j = dep.sender
    · simp only [originalLost,offsetLost,ite_eq_left he]
    have ha : allowance dep j b p < 1 := by
      rw [deadlineQueues,ite_eq_right he] at hq
      exact lt_of_le_of_lt le_self_add hq
    have hl : quietLoss dep la c hk t j b p < 1 :=
      lt_of_le_of_lt (le_self_add.trans le_add_self) h
    rw [quietLoss_eq,ite_eq_left (kept_before dep p hr kept),clearWire,ite_eq_left ha,one_mul] at hl
    cases hw : originalLost dep la c hk j b p
    · rfl
    rw [hw,Bool.toNat_true,Nat.cast_one] at hl
    exact (lt_irrefl _ hl).elim
  refine originalBy_of_clear dep la c hk j (τs j) hb (hτ j).le b p kept hw
    (lt_of_le_of_lt (Exposure.Queue.hostGuard_le_deadlineQueues dep j _ _ _) hq) ?_
  intro hl
  apply h.not_ge
  refine le_add_left (le_add_left ?_)
  by_cases he : p ∈ exceeds dep τs j
  · rw [persistent,Set.indicator_of_mem he]
    exact le_self_add
  rw [quietLag,ite_eq_left hq,residual,ite_eq_right he,lag,ite_eq_left hl]
  exact le_add_self

/-- The joint charges cover any unit debit that vanishes when the
original arrives by the cutoff. In particular, a failure is paid once
even if several physical causes apply to the same original. -/
theorem debit_le_joint (hc : 1 < dep.captureBuffer) (hb : tightFreshAudioBudgetOk dep la c kn)
    (hR : 0 < R) (hτ : ∀ j, 0 < τs j) {z : ℝ} (hz : 0 ≤ z) (pairs : ℕ) (pay : Charge)
    (h₁ : ∀ j b p, pay j b p ≤ 1)
    (h₀ : ∀ j b p, originalBy dep la c hk j (τs j) p b → pay j b p = 0) :
    longRun (price dep pay) ≤ jointDebit dep la c hk τs z pairs := by
  refine le_trans ?_ (jointCharge_rate dep la c hk τs hR hτ hz pairs)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun j _ => mul_le_mul_right
      (sum_le_sum fun b hm => ?_) _) _) _)
  rcases lt_or_ge (jointCharge dep la c hk τs t j b p) 1 with h|h
  · rw [h₀ j b p (joint_clear dep la c hk τs hc hb hτ (mem_range.mp hm) j p h)]
    exact zero_le
  exact (h₁ j b p).trans h

section Requests

/-- Count proposals whose source block the transport had actually
authorized when the receiver asked. This includes repaired originals. -/
def visibleClaims (t : Time) (j : Fin R) (p : U) (b : ℕ) : ℕ :=
  min B ((range (speakerSampleCount dep p j t)).filter fun k =>
    proposal dep la c hk p j b k ∧ visible dep la c hk p j b k).card

/-- Outside the physical debit, take the better count unless the kernel
was late. Then use the slots that actually had the block. Never add two
credits for the same slot. -/
def atRequest (t : Time) (j : Fin R) (p : U) (b : ℕ) : ℕ :=
  requestClaims (decide (quietLag dep la c hk τs j b p ≠ 0))
    (offersByBlock dep la c hk τs t j p b) (visibleClaims dep la c hk t j p b)

def opportunities (t : Time) (j : Fin R) (p : U) :=
  ∑ b ∈ range (blocks dep t), atRequest dep la c hk τs t j p b

private theorem request_cap (t : Time) (j : Fin R) (p : U) (b : ℕ) :
    atRequest dep la c hk τs t j p b ≤ B := by
  unfold atRequest requestClaims
  split
  · exact min_le_left ..
  exact max_le (min_le_left ..) (min_le_left ..)

private theorem visibleClaims_le (t : Time) (j : Fin R) (p : U) (b : ℕ) :
    visibleClaims dep la c hk t j p b ≤
      assigned dep la c hk p j (speakerSampleCount dep p j t) b := by
  refine (min_le_right _ _).trans ?_
  rw [← Nat.cast_id (Finset.card _),← sum_boole]
  refine sum_le_sum fun k _ => ?_
  split
  · next h =>
    obtain ⟨⟨x,ha,ho⟩,hv⟩ := h
    rw [ha,commandState,visible_forces dep la c hk p j b k ha ho hv]
    simp
  exact Nat.zero_le _

/-- Only an actual shortfall in visible proposals on a quiet late
block can reduce the old proposal count. This bound is valid even if
the receiver keeps retrying the same unavailable block. -/
theorem mature_le_requests (t : Time) (j : Fin R) (p : U) (b : ℕ) :
    offersByBlock dep la c hk τs t j p b ≤ atRequest dep la c hk τs t j p b +
      if quietLag dep la c hk τs j b p = 0 then 0 else B := by
  unfold atRequest requestClaims
  by_cases h : quietLag dep la c hk τs j b p = 0
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, add_zero, le_max_iff, true_or, le_refl]
  rw [ite_eq_right h]
  exact le_add_left (min_le_left ..)

private theorem quietLag_zero (j : Fin R) (b : ℕ) (p : U)
    (h : quietLag dep la c hk τs j b p < 1) : quietLag dep la c hk τs j b p = 0 := by
  unfold quietLag residual lag at h ⊢
  split_ifs at h ⊢ <;> first | rfl | exact (lt_irrefl _ h).elim

theorem offersAfter_le_opportunities (hτ : ∀ j, 0 < τs j) :
    frameRate (offersAfter dep la c hk τs) ≤ frameRate (opportunities dep la c hk τs) +
      longRun (price dep (quietLag dep la c hk τs)) := by
  refine move_charged dep (fun _ => quietLag dep la c hk τs) _
    (fun _ => measurable_quietLag dep la c hk τs hτ) le_rfl
    (offersByBlock dep la c hk τs) (atRequest dep la c hk τs) (fun _ _ _ _ => min_le_left ..) ?_
  intro t j p b _ h
  simpa only [ite_eq_left (quietLag_zero dep la c hk τs j b p h),add_zero] using
    mature_le_requests dep la c hk τs t j p b

/-- No separate late-packet rate enters this comparison. The open
receiver term counts capped proposals at the actual request times. -/
def requestCredit (z : ℝ) (pairs : ℕ) :=
  M * (frameRate (opportunities dep la c hk τs) - requestDebit dep τs z pairs)

theorem joint_le_requestCredit (hτ : ∀ j, 0 < τs j) (z : ℝ) (pairs : ℕ) :
    M * (frameRate (offersAfter dep la c hk τs) - jointDebit dep la c hk τs z pairs) ≤
      requestCredit dep la c hk τs z pairs := by
  rw [jointDebit,add_comm,tsub_add_eq_tsub_tsub]
  exact mul_le_mul_right (tsub_le_tsub_right
    (tsub_le_iff_right.mpr (offersAfter_le_opportunities dep la c hk τs hτ)) _) _

/-- An uncharged block was either visible when requested, or the
original reached the application before every mature proposal. -/
private theorem request_assigned (hc : 1 < dep.captureBuffer)
    (hb : tightFreshAudioBudgetOk dep la c kn) (hτ : ∀ j, 0 < τs j)
    (t : Time) (j : Fin R) (p : U) (b : ℕ) (hr : b < blocks dep t)
    (h : physicalCharge dep la c hk τs t j b p < 1) :
    atRequest dep la c hk τs t j p b ≤
      assigned dep la c hk p j (speakerSampleCount dep p j t) b := by
  have hv := visibleClaims_le dep la c hk t j p b
  unfold atRequest requestClaims
  split
  · exact hv
  next hn =>
    have hz : quietLag dep la c hk τs j b p = 0 := by simpa only [decide_eq_true_eq, ne_eq, not_not] using hn
    have hj : jointCharge dep la c hk τs t j b p < 1 := by
      rw [jointCharge,hz,add_zero]
      exact h
    have ht := timely_of_originalBy dep la c hk j (τs j) p b
      (joint_clear dep la c hk τs hc hb hτ hr j p hj)
    refine max_le (le_trans ?_ hv) hv
    refine min_le_min le_rfl (card_le_card fun k hmem => ?_)
    obtain ⟨hi,ha,hm⟩ := mem_filter.mp hmem
    exact mem_filter.mpr ⟨hi,ha,visible_of_timely dep la c hk j (τs j) p b k ht hm⟩

theorem requestCredit_le (hc : 1 < dep.captureBuffer) (hb : tightFreshAudioBudgetOk dep la c kn)
    (hR : 0 < R) (hτ : ∀ j, 0 < τs j) {z : ℝ} (hz : 0 ≤ z) (pairs : ℕ) :
    requestCredit dep la c hk τs z pairs ≤ issuedCreditRate dep la c hk := by
  rw [requestCredit,← command_credit]
  refine mul_le_mul_right (tsub_le_iff_right.mpr ?_) _
  refine (move_charged dep (physicalCharge dep la c hk τs) _
    (measurable_physical dep la c hk τs hτ) (physicalCharge_rate dep la c hk τs hR hτ hz pairs)
    (atRequest dep la c hk τs)
    (fun t j p b => assigned dep la c hk p j (speakerSampleCount dep p j t) b)
    (request_cap dep la c hk τs) (request_assigned dep la c hk τs hc hb hτ)).trans (add_le_add ?_ le_rfl)
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  exact Erasure.count_mono fun j p => assigned_le dep la c hk t p j _

end Requests

/-- Choose between complete charges. For one capture block, an
overwrite is possible even when the callback delay is below one block. -/
def networkDebit (z : ℝ) (pairs : ℕ) :=
  let separate := separateDebit dep la c hk τs z pairs
  if 1 < dep.captureBuffer then min separate (jointDebit dep la c hk τs z pairs) else separate

private theorem networkDebit_cases (z : ℝ) (pairs : ℕ) :
    networkDebit dep la c hk τs z pairs = separateDebit dep la c hk τs z pairs ∨
    1 < dep.captureBuffer ∧ networkDebit dep la c hk τs z pairs = jointDebit dep la c hk τs z pairs := by
  simp only [networkDebit]
  split
  · next hc =>
    exact (min_choice _ _).imp_right fun h => ⟨hc,h⟩
  exact Or.inl rfl

/-- Preserve the deadline comparison where the capture ring has only
one block. For larger rings the request count dominates the joint
deadline credit and can also take advantage of repairs. -/
def networkCredit (z : ℝ) (pairs : ℕ) :=
  let separate := M * (frameRate (offersAfter dep la c hk τs) - separateDebit dep la c hk τs z pairs)
  if 1 < dep.captureBuffer then max separate (requestCredit dep la c hk τs z pairs) else separate

theorem deadline_le_networkCredit (hτ : ∀ j, 0 < τs j) (z : ℝ) (pairs : ℕ) :
    M * (frameRate (offersAfter dep la c hk τs) - networkDebit dep la c hk τs z pairs) ≤
      networkCredit dep la c hk τs z pairs := by
  unfold networkCredit
  rcases networkDebit_cases dep la c hk τs z pairs with he | ⟨hc,he⟩
  · rw [he]
    split
    · exact le_max_left ..
    exact le_rfl
  rw [he, ite_eq_left hc]
  exact (joint_le_requestCredit dep la c hk τs hτ z pairs).trans (le_max_right ..)

theorem requestCredit_le_networkCredit (hc : 1 < dep.captureBuffer) (z : ℝ) (pairs : ℕ) :
    requestCredit dep la c hk τs z pairs ≤ networkCredit dep la c hk τs z pairs := by
  unfold networkCredit
  rw [ite_eq_left hc]
  exact le_max_right ..

/-- A timely original supplies every mature proposal. Also retain any
larger count already visible to the receiver, for example on a link
where playout often precedes the analysis deadline. -/
def deadlineClaims (t : Time) (j : Fin R) (p : U) (b : ℕ) : ℕ :=
  max (offersByBlock dep la c hk τs t j p b) (visibleClaims dep la c hk t j p b)

def deadlineOffers (t : Time) (j : Fin R) (p : U) : ℕ :=
  ∑ b ∈ range (blocks dep t), deadlineClaims dep la c hk τs t j p b

theorem offersAfter_le_deadlineOffers :
    frameRate (offersAfter dep la c hk τs) ≤ frameRate (deadlineOffers dep la c hk τs) := by
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  exact Erasure.count_mono fun _ _ => sum_le_sum fun _ _ => le_max_left ..

theorem opportunities_le_deadlineOffers :
    frameRate (opportunities dep la c hk τs) ≤ frameRate (deadlineOffers dep la c hk τs) := by
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  refine Erasure.count_mono fun j p => sum_le_sum fun b _ => ?_
  unfold atRequest requestClaims
  split
  · exact le_max_right ..
  exact le_rfl

/-- Convert an upper bound on the cost of failed deadlines into both
a guarantee at the application and a credit for issued playback. The
packet charge can depend on the whole prefix. Once the deadline holds,
every mature proposal also passes the request visibility test. -/
theorem service_of_deadlines (hR : 0 < R) (pay : Time → Charge) (upper : ℝ≥0∞)
    (hm : ∀ t j b, Measurable (pay t j b))
    (hr : longRun (fun t => price dep (pay t) t) ≤ upper)
    (hgood : ∀ t j p b, b < blocks dep t → pay t j b p < 1 → timely dep la c j (τs j) kn p b) :
    ENNReal.ofReal (dep.rate / fast) - upper ≤ frameRate (authorized dep la c τs kn) ∧
    frameRate (deadlineOffers dep la c hk τs) ≤ frameRate (commands dep la c hk) + upper := by
  constructor
  · have h := move_charged dep pay upper hm hr (fun _ _ _ _ => B)
      (fun _ j p b => if timely dep la c j (τs j) kn p b then B else 0)
      (fun _ _ _ _ => le_rfl) (fun t j p b hb hp => (ite_eq_left (hgood t j p b hb hp)).ge)
    simp only [sum_const,card_range,smul_eq_mul] at h
    exact tsub_le_iff_right.mpr ((prefix_rate dep hR).trans h)
  refine le_trans (move_charged dep pay upper hm hr (deadlineClaims dep la c hk τs)
    (fun t j p => assigned dep la c hk p j (speakerSampleCount dep p j t))
    (fun _ _ _ _ => max_le (min_le_left ..) (min_le_left ..)) ?_) (add_le_add ?_ le_rfl)
  · intro t j p b hb hp
    refine le_trans (max_le ?_ le_rfl) (visibleClaims_le dep la c hk t j p b)
    refine min_le_min le_rfl (card_le_card fun k h => ?_)
    obtain ⟨hk',ha,hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hk',ha,visible_of_timely dep la c hk j (τs j) p b k
      (hgood t j p b hb hp) hd⟩
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  exact Erasure.count_mono fun j p => assigned_le dep la c hk t p j _

variable (hb : tightFreshAudioBudgetOk dep la c kn) (hR : 0 < R) (hτ : ∀ j, 0 < τs j)
  {z : ℝ} (hz : 0 ≤ z)
include hb hR hτ hz

private theorem joint_service (pairs : ℕ) (hc : 1 < dep.captureBuffer) :
    ENNReal.ofReal (dep.rate / fast) - jointDebit dep la c hk τs z pairs ≤
      frameRate (authorized dep la c τs kn) ∧
    frameRate (offersAfter dep la c hk τs) ≤
      frameRate (commands dep la c hk) + jointDebit dep la c hk τs z pairs :=
  (service_of_deadlines dep la c hk τs hR _ _ (measurable_joint dep la c hk τs hτ)
    (jointCharge_rate dep la c hk τs hR hτ hz pairs)
    (fun _ j p b hr h => timely_of_originalBy dep la c hk j (τs j) p b
      (joint_clear dep la c hk τs hc hb hτ hr j p h))).imp_right
      ((offersAfter_le_deadlineOffers dep la c hk τs).trans ·)

/-- Service at the application, before pricing playback decisions. -/
theorem authorized_network_rate (pairs : ℕ) :
    ENNReal.ofReal (dep.rate / fast) - networkDebit dep la c hk τs z pairs ≤
      frameRate (authorized dep la c τs kn) := by
  rcases networkDebit_cases dep la c hk τs z pairs with he | ⟨hc,he⟩
  · rw [he]
    exact (tsub_le_tsub_left (totalDebit_le dep la c hk τs hR hτ hz pairs) _).trans
      (authorized_rate dep la c hk τs hb hR (fun j => (hτ j).le))
  rw [he]
  exact (joint_service dep la c hk τs hb hR hτ hz pairs hc).1

/-- After a clear deadline, every eligible first proposal forces a
command. A slot belongs to at most one source block. -/
theorem offersAfter_le_commands (pairs : ℕ) (hc : 1 < dep.captureBuffer) :
    frameRate (offersAfter dep la c hk τs) ≤
      frameRate (commands dep la c hk) + jointDebit dep la c hk τs z pairs := by
  exact (joint_service dep la c hk τs hb hR hτ hz pairs hc).2

theorem networkCredit_le (pairs : ℕ) :
    networkCredit dep la c hk τs z pairs ≤ issuedCreditRate dep la c hk := by
  have hs : M * (frameRate (offersAfter dep la c hk τs) - separateDebit dep la c hk τs z pairs) ≤
      issuedCreditRate dep la c hk :=
    (mul_le_mul_right (tsub_le_tsub_left (totalDebit_le dep la c hk τs hR hτ hz pairs) _) _).trans
      ((credit_le dep la c hk τs hb hR (fun j => (hτ j).le)).trans (netCredit_le dep la c hk hR))
  unfold networkCredit
  split
  · next hc => exact max_le hs (requestCredit_le dep la c hk τs hc hb hR hτ hz pairs)
  exact hs

end Joint

end Rates

section Comparison

variable (τs : Fin R → ℝ)
  (hb : tightFreshAudioBudgetOk dep la c kn) (hR : 0 < R) (hτ : ∀ j, 0 ≤ τs j)
local notation "payment" => credit dep la c hk τs
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "jump" => Pace.jumpRate dep la c kn
local notation "motion" => c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn)
include hb hR hτ

theorem settledBetween_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop + payment ≤
      settledTiming dep la c hk pairs +
        (motion + ((Z).avgExpectedCost unifiedMeasure (W) la c + jump)) :=
  (add_le_add le_rfl (credit_le dep la c hk τs hb hR hτ)).trans
    (settledBetween_add_net_le dep la c hk pairs clip hR n)

variable {a δ : Fin R → ℝ}
  (hp : ∀ i, a i ∈ Set.Ioo 0 (slow * dep.speakerLead i))
  (hf : ∀ j, ProbeGrid.Fits (tightParamsOfDeployment dep la c kn) (δ j))
include hp hf

/-- The probe and audio transit budgets are independent analysis
parameters. Neither affects the receiver's commands. -/
theorem controller_le (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c + payment ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + deliveryAllowance dep la c kn pairs a δ :=
  (add_le_add le_rfl (credit_le dep la c hk τs hb hR hτ)).trans
    (controller_add_delivery_le dep la c hk hp hf pairs hR)

theorem allLosses_le (pairs : ℕ) (clip : ℝ≥0) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound z pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        payment ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + deliveryAllowance dep la c kn pairs a δ :=
  (add_le_add le_rfl (credit_le dep la c hk τs hb hR hτ)).trans
    (allLosses_add_delivery_le dep la c hk hp hf pairs clip hR hz)

/-- Sufficient symbolic test only. The offer and packet rates are
properties of the full law that still require quantitative bounds. -/
theorem below_silence (pairs : ℕ)
    (h : deliveryAllowance dep la c kn pairs a δ + M * totalDebit dep la c hk τs <
      M * frameRate (offersAfter dep la c hk τs)) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  refine below_silence_of_probes dep la c hk hp pairs hR
    (lt_of_le_of_lt (probeAllowance_le_delivery dep la c hk hf pairs hR)
      (lt_of_lt_of_le ?_ (credit_le dep la c hk τs hb hR hτ)))
  by_contra! hsmall
  let v := frameRate (offersAfter dep la c hk τs)
  let d := totalDebit dep la c hk τs
  have hr := mul_le_mul_right (show v ≤ v - d + d from le_tsub_add) M
  rw [mul_add] at hr
  exact h.not_ge (hr.trans (add_le_add hsmall le_rfl))

end Comparison

section Network

/-- Timing is the better of the probe bound and the pair-aware
first-cover comparison. The remaining terms pay for speed changes,
source jumps and erased commands. -/
def networkAllowance (pairs : ℕ) (pauses : Fin R → ℝ) : ℝ≥0∞ :=
  settledTiming dep la c hk pairs +
    (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) + Pace.jumpRate dep la c kn) +
    ENNReal.ofReal (Callback.creditLimit dep c pauses)

theorem networkAllowance_le_probe (pairs : ℕ) (pauses : Fin R → ℝ) :
    networkAllowance dep la c hk pairs pauses ≤ probeAllowance dep la c kn pairs pauses :=
  add_le_add (add_le_add (min_le_left ..) le_rfl) le_rfl

variable (τs : Fin R → ℝ)
  (hb : tightFreshAudioBudgetOk dep la c kn) (hR : 0 < R) (hτ : ∀ j, 0 < τs j)
  {z : ℝ} (hz : 0 ≤ z)
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
include hb hR hτ hz

/-- Charge the actual receiver's settled loss between updates for
late audio using the smaller complete packet bound. -/
theorem settledBetween_network_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop +
        networkCredit dep la c hk τs z pairs ≤
      settledTiming dep la c hk pairs +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          ((Z).avgExpectedCost unifiedMeasure (W) la c + Pace.jumpRate dep la c kn)) :=
  (add_le_add le_rfl (networkCredit_le dep la c hk τs hb hR hτ hz pairs)).trans
    (Service.settledBetween_le dep la c hk pairs clip hR n)

variable {a : Fin R → ℝ} (hp : ∀ i, a i ∈ Set.Ioo 0 (slow * dep.speakerLead i))
include hp

/-- Joint comparison for the implemented policy. Both the timing price
and the earned credit are over the original prior. -/
theorem controller_network_timing_le (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c + networkCredit dep la c hk τs z pairs ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + networkAllowance dep la c hk pairs a :=
  (add_le_add le_rfl (networkCredit_le dep la c hk τs hb hR hτ hz pairs)).trans
    (Service.controller_add_issued_with dep la c hk hp hR (settledTiming_bounds dep la c hk pairs hR))

/-- Combine the better packet charge with the sender's clock history.
The two physical budgets for probes and audio need not agree. -/
theorem controller_network_probe_le (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c + networkCredit dep la c hk τs z pairs ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + probeAllowance dep la c kn pairs a :=
  (controller_network_timing_le dep la c hk τs hb hR hτ hz hp pairs).trans
    (add_le_add le_rfl (networkAllowance_le_probe dep la c hk pairs a))

/-- Use the explicit admission ceiling when there is no useful estimate
of the clock probe failure rate. Only the receiver offers and residual
packet delays enter the comparison through unknown long-run rates. -/
theorem controller_network_le (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c + networkCredit dep la c hk τs z pairs ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + jumpAllowance dep la c (kn := kn) pairs a := by
  refine (controller_network_probe_le dep la c hk τs hb hR hτ hz hp pairs).trans ?_
  unfold probeAllowance jumpAllowance
  rw [← add_assoc (probeTimingRate ..)]
  exact add_le_add le_rfl (add_le_add (add_le_add (add_le_add
    (probeTimingRate_le dep la c kn pairs) le_rfl) le_rfl) le_rfl)

theorem allLosses_network_le (pairs : ℕ) (clip : ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound x pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        networkCredit dep la c hk τs z pairs ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + jumpAllowance dep la c (kn := kn) pairs a :=
  (add_le_add (deviceFloor_add_allLosses_le dep la c hk clip hR hx pairs) le_rfl).trans
    (controller_network_le dep la c hk τs hb hR hτ hz hp pairs)

/-- Direct test for a receiver with room for two capture blocks. The
opportunity rate already accounts for late originals and repairs. -/
theorem allLosses_request_le (hc : 1 < dep.captureBuffer) (pairs : ℕ) (clip : ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound x pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        requestCredit dep la c hk τs z pairs ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + networkAllowance dep la c hk pairs a :=
  (add_le_add (deviceFloor_add_allLosses_le dep la c hk clip hR hx pairs)
    (requestCredit_le_networkCredit dep la c hk τs hc z pairs)).trans
      (controller_network_timing_le dep la c hk τs hb hR hτ hz hp pairs)

/-- The hypothesis on the long-run rate of actual receiver proposals
is still open. A finite trace cannot discharge it. -/
theorem below_silence_of_requests (hc : 1 < dep.captureBuffer) (pairs : ℕ)
    (h : networkAllowance dep la c hk pairs a < requestCredit dep la c hk τs z pairs) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  by_contra! hle
  exact (ENNReal.add_lt_add_of_le_of_lt (unified_silence_avgExpectedCost_lt_top dep la c).ne
    hle (h.trans_le (requestCredit_le_networkCredit dep la c hk τs hc z pairs))).not_ge
      (controller_network_timing_le dep la c hk τs hb hR hτ hz hp pairs)

/-- Sufficient service test using only an explicit allowance on the
cost side. The positive lower bound on net service remains open. -/
theorem below_silence_of_network (pairs : ℕ)
    (h : jumpAllowance dep la c (kn := kn) pairs a < networkCredit dep la c hk τs z pairs) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  by_contra! hle
  exact (ENNReal.add_lt_add_of_le_of_lt
    (unified_silence_avgExpectedCost_lt_top dep la c).ne hle h).not_ge
      (controller_network_le dep la c hk τs hb hR hτ hz hp pairs)

end Network

end Deadline

end Unisono.Solutions.Tight.Bellman.Supply
