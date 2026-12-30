-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Service
public import Unisono.Bellman.ProbeDelivery
public import Unisono.Solutions.Adaptive.UnifiedTightDisruption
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

/-- An intact original eventually authorizes its frames, possibly after playback. -/
theorem receipt_of_intact (hb : tightFreshAudioBudgetOk dep la c kn)
    (p : U) (r : Fin R) (b : ℕ) (hkeep : (W p).source.kept b)
    (hwire : originalLost dep la c hk r b p = false) :
    (blockReceipt dep la c kn (W p) r b).isSome := by
  obtain ⟨x,y,hd⟩ := delivered dep la c hk hb p r b hkeep hwire
  let delay := physicalDelay cfg tp r ((W p).source.capture (b * (cfg).capBlock))
  let L := max (delay ((W p).source.handed b)) (delay y)
  have yes (t : ℝ) (h : delay t ≤ L) : AlgScalar.le (delay t) L = true := decide_eq_true h
  have hf : originalFailure dep la c hk p r b L = none := by
    simp only [originalFailure,Adaptive.UnifiedTightPhysicalKernel.failure,hkeep,hd]
    rw [yes _ (le_max_left _ _),yes _ (le_max_right _ _)]
    rfl
  have hr : receiptReady dep la c kn p r b L := by
    by_contra hm
    have hh := (Bool.and_eq_true_iff.mp (receipt_failure_le_physical dep la c hk p r b L hm)).1
    rw [hf] at hh
    contradiction
  dsimp only [receiptReady,meetsGrid] at hr
  cases h : blockReceipt dep la c kn (W p) r b with
  | some _ => rfl
  | none => rw [h] at hr; contradiction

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
private theorem prefix_rate (hR : 0 < R) :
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
private theorem widen_cache (a : AlgConfig H R ℝ) (params : DerivedParams ℝ)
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
private theorem permits_point {o : ServiceOffer ℝ} {x : ℝ}
    (h : o.containsRange (x,x)) : Position.permits o x := by
  obtain ⟨b,hb,hx⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h₁
  refine (Position.permits_iff ..).mpr
    ⟨b,hb,of_decide_eq_true hl,of_decide_eq_true hr,fun y hy => ?_⟩
  rw [hy] at h₂
  exact of_decide_eq_true h₂

omit pop in
private theorem first_accepted (speed : ℝ) (playout : Playout ℝ)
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

/-- Require visibility for every intact original. Include the rest in
the gross count and debit them in full, even if repaired in time. -/
def eligible (p : U) (r : Fin R) (b k : ℕ) : Prop :=
  (∃ x, attempt dep la c hk p r k = some (b,x) ∧ offered dep la c hk p r b k x) ∧
    ((W p).source.kept b → originalLost dep la c hk r b p = false → visible dep la c hk p r b k)

def claims (p : U) (r : Fin R) (n b : ℕ) : ℕ :=
  min B ((range n).filter (eligible dep la c hk p r b)).card

def gross (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ b ∈ range (blocks dep t), claims dep la c hk p r (speakerSampleCount dep p r t) b

private def assigned (p : U) (r : Fin R) (n b : ℕ) : ℕ :=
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

private theorem assigned_le (t : Time) (p : U) (r : Fin R) (N : ℕ) :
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

private theorem command_credit :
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
      min (probeTimingRate dep la c kn pairs) (Readout.timingRate dep la c hk) +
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
/-- Price timing from actual packet failures. In the comparison against
silence the other open rate is the receiver's gross service credit. -/
def deliveryAllowance (pairs : ℕ) (pauses δ : Fin R → ℝ) : ℝ≥0∞ :=
  senderTimingRate dep la c kn pairs (ProbeGrid.deliveryMoment dep la c kn δ pairs) +
    (motion + jump) + ENNReal.ofReal (Callback.creditLimit dep c pauses)

variable {δ : Fin R → ℝ}

include hk in
theorem probeAllowance_le_delivery (hf : ∀ j, ProbeGrid.Fits tp (δ j)) (pairs : ℕ) (hR : 0 < R) :
    probeAllowance dep la c kn pairs a ≤ deliveryAllowance dep la c kn pairs a δ := by
  have hm := ProbeGrid.moment_le_delivery dep la c hk hR hf pairs
  unfold probeAllowance deliveryAllowance
  exact add_le_add (add_le_add (probeTimingRate_le_sender dep la c pairs hm) le_rfl) le_rfl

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
end Unisono.Solutions.Tight.Bellman.Supply
