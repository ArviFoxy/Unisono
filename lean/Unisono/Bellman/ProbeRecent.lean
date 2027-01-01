-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeJitter
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Queue exposure for the history actually used by a header

If the sender still needs an early part of its history, no later
valid observation has displaced it. Test that second gap in place of
the early slots. The slots must be distinct within each test. Different
tests can reuse slots, so a queue need only be charged on their union.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.Streaming.RunMeasurable
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

def recentSet (n shift j : ℕ) : Finset ℕ :=
  (Ico j (j+n)).image (recentSlot n shift)

private theorem recentSet_card {n shift : ℕ} (h : n ≤ shift) (j : ℕ) :
    (recentSet n shift j).card = n := by
  unfold recentSet
  rw [card_image_of_injOn, Nat.card_Ico, Nat.add_sub_cancel_left]
  simp only [Set.InjOn,mem_coe,mem_Ico,recentSlot]
  intro a ha b hb
  split_ifs <;> omega

private theorem shift_ge {w P W : ℝ} (hw : 0 < w) (hp : w < P) (h : P ≤ W) :
    ⌊P/w⌋₊ - 1 ≤ ⌈W/w⌉₊ := by
  refine (Nat.sub_le _ _).trans ?_
  exact_mod_cast (Nat.floor_le (div_nonneg (hw.trans hp).le hw.le)).trans
    ((div_le_div_of_nonneg_right h hw.le).trans (Nat.le_ceil _))

/-- Rounding up moves the start at least W forward. Losing one
attempt to alignment leaves room for the rounding error at the end. -/
private theorem shifted_end {w P W : ℝ} (hw : 0 < w) (hp : w < P) (hW : 0 < W)
    {i : ℕ} (hi : i < ⌊P/w⌋₊ - 1) :
    W ≤ (⌈W/w⌉₊ : ℝ)*w ∧ (↑(i + ⌈W/w⌉₊ : ℕ) : ℝ)*w + w < W + P := by
  refine ⟨(div_le_iff₀ hw).mp (Nat.le_ceil _),?_⟩
  have h : (i : ℝ) + 1 + 1 ≤ ⌊P/w⌋₊ := by
    exact_mod_cast (show i+1+1 ≤ ⌊P/w⌋₊ by omega)
  have h₁ := (le_div_iff₀ hw).mp (h.trans (Nat.floor_le (div_nonneg (hw.trans hp).le hw.le)))
  have h₂ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hW.le hw.le)) hw
  rw [add_mul,div_mul_cancel₀ _ hw.ne',one_mul] at h₂
  rw [Nat.cast_add,add_mul]
  linarith only [h₁,h₂]

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) (hk : TightKnobsValid kn)
  (r : Fin R) (τ : ℝ)
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "i₀" => dep.sender
local notation "j₀" => dep.host r
local notation "now" p:max n:max =>
  Clock.read (World.clock (unifiedWorld dep p) i₀) (CaptureDevice.capture (World.source (unifiedWorld dep p)) n)
local notation "w" d:max => attemptSpan tp d
local notation "P" => probeWindow tp
local notation "back" => headerLookback tp
local notation "N" d:max => attempts tp d
local notation "J" d:max => ⌈kn.syncWin / w d⌉₊
local notation "S" d:max => headerSlots cfg tp d τ
local notation "pos" d:max i:max => offsetAt dep la c kn (some τ) d i
local notation "leftAt" t:max => searchLeft dep la c kn r (ProbeUse.handover τ) t
local notation "rightAt" t:max => searchRight dep la c kn r (ProbeUse.handover τ) t

omit pop support [DecidableEq H] in
include hk in
private theorem shift_large {d : ℝ} (hw : 0 < w d) (hf : Fits tp d) : N d ≤ J d := by
  have hp : P ≤ 1/2 * kn.syncWin := probeWindow_le_half tp hk.syncWin_pos
  exact shift_ge hw hf.room (by linarith only [hp,hk.syncWin_pos] : P ≤ kn.syncWin)

include hk in
private theorem recent_failed {d : ℝ} {p : U} {n : ℕ} (hw : 0 < w d) (hf : Fits tp d)
    (ho : headerOutage dep la c kn r τ d p n) :
    ∃ j ∈ range (S d - N d + 1), leftAt (now p n) + P ≤ rightAt (now p n) ∧
      ∀ i ∈ recentSet (N d) (J d) j, i ∈ Ico (N d) (S d) ∧
        leftAt (now p n) ≤ now p n + pos d i ∧ now p n + pos d i + w d < rightAt (now p n) ∧
        failed dep la c kn p r d (now p n + pos d i) := by
  obtain ⟨l,hl,hu,first,ht,last⟩ := ho
  obtain ⟨j,hj,hmem,hfit⟩ := aligned_admission dep la c kn r (some τ) hw hf hl hu
  change j < S d at hj
  change ∀ q < N d, j+q < S d at hmem
  have hend : j + N d ≤ S d := by
    by_cases zero : N d = 0
    · omega
    have h := hmem (N d - 1) (by omega)
    omega
  refine ⟨j,mem_range.mpr (by omega), (add_le_add_left hl _).trans hu,?_⟩
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h₁
  have hq : q < N d := Nat.lt_of_add_lt_add_left h₂
  obtain ⟨hlo,hhi⟩ := hfit q hq
  have he : pos d j + q * w d = pos d (j+q) := by
    unfold offsetAt
    rw [Nat.cast_add,add_mul,add_assoc]
  rw [he] at hlo hhi
  unfold recentSlot
  split
  · next h =>
    obtain ⟨hs,hu'⟩ := shifted_end hw hf.room hk.syncWin_pos (i := j+q) h
    have hstart : l + kn.syncWin ≤ now p n + pos d (j+q+J d) := by
      unfold offsetAt at hlo ⊢
      rw [Nat.cast_add (j+q),add_mul]
      linarith only [hs,hlo]
    have hback : back = kn.syncWin + P := rfl
    have hstop : now p n + pos d (j+q+J d) + w d < now p n := by
      change now p n + (-back + ↑(j+q+J d : ℕ) * w d) + w d < _
      rw [hback]
      linarith only [hu']
    have hslot : j+q+J d < S d := by
      have ha : now p n ≤ now p n + headerAhead cfg tp τ := ht.trans (min_le_right _ _)
      refine Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hw).mpr ?_))
      change ↑(j+q+J d : ℕ)*w d ≤ back + headerAhead cfg tp τ
      rw [hback]
      linarith only [hu',hw,ha]
    have hJ := shift_large dep la c kn hk hw hf
    exact ⟨mem_Ico.mpr ⟨by omega,hslot⟩,
      hl.trans ((le_add_of_nonneg_right hk.syncWin_pos.le).trans hstart),
      hstop.trans_le ht,last _ hstart hstop⟩
  · next h =>
    exact ⟨mem_Ico.mpr ⟨le_of_not_gt h,hmem q hq⟩,hl.trans hlo,hhi.trans_le hu,first _ hlo hhi⟩

/-- Set the mask before inspecting packet draws. Outside the gate the
mask is empty, so the baseline packet allowance suffices. -/
def recentMask (d B : ℝ) (p : U) (n : ℕ) : Finset ℕ :=
  if p ∈ Transit.gate i₀ j₀ B then
    hitSet dep la c kn r (some τ) .storms d p n ∩ Ico (N d) (S d)
  else ∅

variable (mac : Option ℝ)

def recentRun (d z : ℝ) (A : Finset ℕ) (p : U) (n : ℕ) : Prop :=
  ∃ j ∈ range (S d - N d + 1), (quietIn dep la c kn p r n (-back) (w d) (.screen z mac)
    (recentSet (N d) (J d) j \ A)).card ≤ 0

def recentPaid (d B z : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if recentRun dep la c kn r τ mac d z (recentMask dep la c kn r τ d B p n) p n
  then 1 else 0

include hk in
/-- A single clear quiet attempt suffices for the remaining physical
delay test. Fit it into the search range even when the test used
slots from both missing pieces of history. -/
private theorem recent_others {p : U} {d cut z : ℝ} {n : ℕ}
    (hr : j₀ ≠ i₀) (hg : baseRtt (extractHyper p.1) i₀ j₀ ≤ min d cut) (hf : Fits tp d)
    (ho : headerOutage dep la c kn r τ d p n)
    (hn : recentPaid dep la c kn r τ mac d cut z p n < 1)
    (hd : dropPaid dep la c kn r d cut z p n < 1) :
    otherFailures dep la c kn r p d cut z 1 n .storms (.handover τ) mac := by
  have hw := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le
    (span_ge dep la c kn hk hf.nonneg)
  obtain ⟨j,hj,hroom,hslots⟩ := recent_failed dep la c kn hk r τ hw hf ho
  let A := recentMask dep la c kn r τ d cut p n
  have hcount : 0 < (quietIn dep la c kn p r n (-back) (w d) (.screen z mac)
      (recentSet (N d) (J d) j \ A)).card := by
    by_contra! h
    rw [recentPaid,ite_eq_left ⟨j,hj,h⟩] at hn
    exact hn.false
  obtain ⟨i,hi⟩ := card_pos.mp hcount
  obtain ⟨hi',hquiet⟩ := mem_filter.mp hi
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hi'
  obtain ⟨hi,hlo,hhi,hfail⟩ := hslots i hin
  have hclear : ¬affected dep la c kn r (some τ) .storms d p n i := by
    intro h
    apply hout
    have hgate : p ∈ Transit.gate i₀ j₀ cut := hg.trans (min_le_right ..)
    unfold A recentMask
    rw [ite_eq_left hgate]
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hi).2,h⟩,hi⟩
  let x := now p n + pos d i
  let l := min x (rightAt (now p n) - P)
  refine ⟨hr,hg,fun forward hfwd => ⟨l,{x},le_min hlo (le_sub_iff_add_le.mpr hroom),
    le_sub_iff_add_le.mp (min_le_right ..),by rw [card_singleton],?_,?_⟩⟩
  · simp only [mem_singleton,forall_eq,lt_self_iff_false,false_implies]
  simp only [mem_singleton,forall_eq]
  refine ⟨min_le_left ..,?_,clear_attempt dep la c kn hk r (some τ) .storms mac
    hr hg hf hd hfwd hclear hquiet hfail hlo hhi.le⟩
  change x + w d < min x (rightAt (now p n) - P) + P
  rw [← min_add_add_right,sub_add_cancel]
  exact lt_min (add_lt_add_right hf.room _) hhi

variable [Fintype H]

omit [Fintype H] in
private theorem mask_meas (d B : ℝ) (n : ℕ) :
    Measurable fun p => recentMask dep la c kn r τ d B p n :=
  Measurable.ite (Transit.gate_ms i₀ j₀ B)
    ((measurable_of_countable fun A : Finset ℕ => A ∩ Ico (N d) (S d)).comp
      (hitSet_meas dep la c kn r (some τ) .storms d n)) measurable_const

private theorem run_meas (d z : ℝ) (A : Finset ℕ) (n : ℕ) :
    MeasurableSet {p | recentRun dep la c kn r τ mac d z A p n} := by
  simp only [recentRun,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun _ => (MeasurableSet.const _).inter
    (measurableSet_le (measurable_quietIn dep la c kn r n (-back) (w d) (.screen z mac) _)
      measurable_const)

private theorem recent_meas (d B z : ℝ) (n : ℕ) :
    Measurable fun p => recentPaid dep la c kn r τ mac d B z p n := by
  apply Measurable.ite _ measurable_const measurable_const
  rw [show {p | recentRun dep la c kn r τ mac d z (recentMask dep la c kn r τ d B p n) p n} =
      ⋃ A, {p | recentMask dep la c kn r τ d B p n = A} ∩
        {p | recentRun dep la c kn r τ mac d z A p n} by ext; simp]
  exact .iUnion fun A => (measurableSet_eq_fun (mask_meas dep la c kn r τ d B n)
    measurable_const).inter (run_meas dep la c kn r τ mac d z A n)

local notation "testCount" d:max => S d - N d + 1
local notation "price" d:max z:max => recentLine tp d z (S d) mac

include hk in
/-- For a fixed mask, take a union bound over possible starts. We
never assume that different windows or queue slots are independent. -/
private theorem run_bound {d z : ℝ} (hf : Fits tp d) (hz : 0 ≤ z) (n : ℕ) (A : Finset ℕ)
    (B : Set U) (hb : MeasurableSet B)
    (hp : ∀ (p p' : U) (i j : H) (Q : ℕ), p.1 = p'.1 →
      (∀ v, ¬isLinkPktCoordGe i j Q v → p.2 v = p'.2 v) → p ∈ B → p' ∈ B) :
    μ (B ∩ {p | recentRun dep la c kn r τ mac d z A p n}) ≤
      μ B * ENNReal.ofReal ((price d z).cost (min (N d) A.card)) := by
  let a := min (N d) A.card
  let risk := fun k => intervalRisk (testCount d) (N d) z k 0 mac none
  have hr : risk a ≤ (price d z).cost a :=
    coverSlope_bound (f := risk) (le_max_right _ _) (min_le_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hr) zero_le)
  let m := MarkBudget.screen z mac
  let tail := quietTail (trialRisk m) (N d - a) 0
  change _ ≤ μ B * ENNReal.ofReal (min 1 ((testCount d : ℕ) * tail))
  rw [ENNReal.ofReal_min,ENNReal.ofReal_one,mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min (measure_mono Set.inter_subset_left) ?_
  let trials (j) := recentSet (N d) (J d) j \ A
  let F (j) := B ∩ {p | (quietIn dep la c kn p r n (-back) (w d) m (trials j)).card ≤ 0}
  have hl := span_ge dep la c kn hk hf.nonneg
  have hw := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le hl
  have hcard (j) : N d - a ≤ (trials j).card := by
    have he := card_sdiff_add_card_inter (recentSet (N d) (J d) j) A
    rw [recentSet_card (shift_large dep la c kn hk hw hf)] at he
    have ht := card_le_card (show recentSet (N d) (J d) j ∩ A ⊆ A from inter_subset_right ..)
    unfold a trials
    omega
  calc
    _ ≤ μ (⋃ j ∈ range (testCount d), F j) := by
      apply measure_mono
      rintro p ⟨h,j,hj,hq⟩
      exact Set.mem_iUnion₂.mpr ⟨j,hj,h,hq⟩
    _ ≤ ∑ j ∈ range (testCount d), μ (F j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ range (testCount d), μ B * ENNReal.ofReal tail := by
      refine sum_le_sum fun j _ =>
        (quietIn_bound dep la c kn hk r n (-back) (w d) m B hb hp hl hz (trials j) 0).trans ?_
      exact mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (quietTail_antitone m 0 (hcard j))) zero_le
    _ = _ := by
      rw [← mul_sum,sum_const,card_range,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

local notation "mask" d:max B:max p:max n:max => recentMask dep la c kn r τ d B p n
local notation "bills" d:max B:max p:max n:max =>
  ∑ i ∈ Ico (N d) (S d), slotBill dep la c kn r (some τ) ProbeScreen.storms d B i p n

omit [Fintype H] in
private theorem mask_bill (d B : ℝ) (p : U) (n : ℕ) :
    (min (N d) (mask d B p n).card : ℕ) ≤ (bills d B p n : ℝ≥0∞) := by
  unfold recentMask
  split
  · next hg =>
    let A := hitSet dep la c kn r (some τ) .storms d p n ∩ Ico (N d) (S d)
    let f := fun l => slotBill dep la c kn r (some τ) .storms d B l p n
    calc
      _ ≤ (A.card : ℝ≥0∞) := Nat.cast_le.mpr (min_le_right ..)
      _ = ∑ _ ∈ A, (1 : ℝ≥0∞) := by rw [sum_const,nsmul_eq_mul,mul_one]
      _ ≤ ∑ l ∈ A, f l := sum_le_sum fun _ hl => slotBill_ge dep la c kn r (some τ) .storms
        hg (mem_filter.mp (mem_inter.mp hl).1).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) fun _ _ _ => zero_le
  simp only [card_empty,Nat.min_zero,Nat.cast_zero,zero_le]

include hk in
private theorem recent_bound {d z : ℝ} (hf : Fits tp d) (hz : 0 ≤ z) (B : ℝ)
    (n : ℕ) (D : Set U) (hd : MeasurableSet D)
    (hp : ∀ p p' : U, p.1 = p'.1 → (unifiedWorld dep p).source = (unifiedWorld dep p').source →
      p ∈ D → p' ∈ D) :
    (∫⁻ p in D, recentPaid dep la c kn r τ mac d B z p n ∂μ) ≤
      ∫⁻ p in D, min 1 (ENNReal.ofReal ((price d z).cost (min (N d) (mask d B p n).card))) ∂μ := by
  let C (A : Finset ℕ) := D ∩ {p | mask d B p n = A}
  have hm (A) : MeasurableSet (C A) :=
    hd.inter (measurableSet_eq_fun (mask_meas dep la c kn r τ d B n) measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint C) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ ha hb => h (ha.2.symm.trans hb.2)
  have hu : D = ⋃ A, C A := Set.Subset.antisymm
    (fun _ h => Set.mem_iUnion.mpr ⟨_,h,rfl⟩) (Set.iUnion_subset fun _ => Set.inter_subset_left)
  rw [hu,lintegral_iUnion hm hdis,lintegral_iUnion hm hdis]
  refine tsum_le_tsum fun A => ?_
  let bad := {p | recentRun dep la c kn r τ mac d z A p n}
  have hbad : MeasurableSet bad := run_meas dep la c kn r τ mac d z A n
  have he : Set.EqOn (fun p => recentPaid dep la c kn r τ mac d B z p n)
      (bad.indicator 1) (C A) := by
    intro p h
    simp only [recentPaid,show mask d B p n = A from h.2,Set.indicator,bad,Set.mem_ofPred_eq,Pi.one_apply]
  have hc : Set.EqOn (fun p => min 1 (ENNReal.ofReal
      ((price d z).cost (min (N d) (mask d B p n).card))))
      (fun _ => min 1 (ENNReal.ofReal ((price d z).cost (min (N d) A.card)))) (C A) := by
    intro p h
    dsimp only
    rw [show mask d B p n = A from h.2]
  rw [setLIntegral_congr_fun (hm A) he,setLIntegral_congr_fun (hm A) hc,
    lintegral_indicator_one hbad,Measure.restrict_apply hbad,Set.inter_comm,setLIntegral_const,
    mul_comm,mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min (measure_mono Set.inter_subset_left)
    (run_bound dep la c kn hk r τ mac hf hz n A (C A) (hm A) ?_)
  rintro ⟨θ,ω⟩ ⟨θ',ω'⟩ i j Q hθ hω ⟨h,hA⟩
  change θ = θ' at hθ
  subst θ'
  refine ⟨hp (θ,ω) (θ,ω') rfl (unifiedWorld_eq_off_pktGe dep θ i j Q hω).2.1 h,?_⟩
  have hm' := hitSet_stable dep la c kn r (some τ) .storms (a := i) (b := j) (Q := Q)
    (p := (θ,ω)) (p' := (θ,ω')) rfl hω d n
  change mask d B (θ,ω) n = A at hA
  change mask d B (θ,ω') n = A
  unfold recentMask at hA ⊢
  rw [hm'] at hA
  exact hA

include hk in
/-- Cost over the entire prior, with only S−N slots billed for queues. -/
theorem recentPaid_rate (hr : j₀ ≠ i₀) {d z : ℝ} (hf : Fits tp d) (hz : 0 ≤ z) (B : ℝ) (pairs : ℕ) :
    Charge dep (recentPaid dep la c kn r τ mac d B z)
      (recentShare tp d z (S d) mac (meanPrice dep la c kn .storms d B pairs)) := by
  have hb : 0 ≤ (price d z).base :=
    le_max_of_le_left (risk_nonneg z (testCount d) (N d) 0 mac)
  have hs : 0 ≤ (price d z).slope := coverSlope_nonneg _ _ _
  have hc : Charge dep (fun _ _ => 1) 1 := by
    simpa only [ENNReal.ofReal_one] using (Charge.const (dep := dep) zero_le_one)
  have ht := slotSet_rate dep la c kn hk r (some τ) .storms hr hf.nonneg B pairs (Ico (N d) (S d))
  rw [Nat.card_Ico] at ht
  refine charge_on_source dep (recent_meas dep la c kn r τ mac d B z)
    (hc.min ((Charge.const hb).add (ht.scale hs))) ?_
  intro n D hm hp
  refine (recent_bound dep la c kn hk r τ mac hf hz B n D hm hp).trans
    (lintegral_mono fun p => min_le_min le_rfl ?_)
  change ENNReal.ofReal ((price d z).base + (price d z).slope *
    (min (N d) (mask d B p n).card : ℕ)) ≤ _
  rw [ENNReal.ofReal_add hb (mul_nonneg hs (Nat.cast_nonneg _)),ENNReal.ofReal_mul hs,
    ENNReal.ofReal_natCast]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mask_bill dep la c kn r τ d B p n) zero_le)

/-- Only the queue and private-packet allowance changes. The same
cutoff applies to every physical component of the delay. -/
def recentWindowAllowance (d cut z β : ℝ) (pairs : ℕ) (b : BeaconBudget d) : ℝ :=
  let q := min cut b.gate
  earlyAllowance dep r cut b.gate pairs + dropShare cfg tp r Real.pi d q z β +
    (if j₀ = i₀ then 0 else
      recentShare tp d z (S d) b.retry.floor (meanPrice dep la c kn .storms d q pairs)) +
    fixedAllowance dep r q b.toInterfaceBudget pairs +
    (beaconAllowance dep la c kn r (min b.gate (min d q)) d b.allowance +
      failureAllowance dep la c kn r (min b.gate (min d q)) d b.retry.ceiling)

def recentWindowPaid (d cut z : ℝ) (b : BeaconBudget d) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let q := min cut b.gate
  earlyPaid dep r cut b.gate p n + dropPaid dep la c kn r d q z p n +
    (if j₀ = i₀ then 0 else recentPaid dep la c kn r τ b.retry.floor d q z p n) +
    fixedPaidAt dep r q b.toInterfaceBudget p n +
    (beaconPaid dep la c kn r (min b.gate (min d q)) d b.allowance p n +
      failurePaid dep la c kn r (min b.gate (min d q)) d b.retry.ceiling p n)

include hk in
theorem recentWindowPaid_rate {d z β : ℝ} (hf : Fits tp d) (cut : ℝ)
    (hz : 0 ≤ z) (hβ : 0 ≤ β) (pairs : ℕ) (b : BeaconBudget d) :
    Charge dep (recentWindowPaid dep la c kn r τ d cut z b)
      (recentWindowAllowance dep la c kn r τ d cut z β pairs b) := by
  let q := min cut b.gate
  have h : Charge dep (fun p n => if j₀ = i₀ then 0 else
      recentPaid dep la c kn r τ b.retry.floor d q z p n)
      (if j₀ = i₀ then 0 else
        recentShare tp d z (S d) b.retry.floor (meanPrice dep la c kn .storms d q pairs)) := by
    by_cases hr : j₀ = i₀
    · simp only [ite_eq_left hr]
      simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
    simp only [ite_eq_right hr]
    exact recentPaid_rate dep la c kn hk r τ b.retry.floor hr hf hz q pairs
  exact ((((earlyPaid_rate dep r cut b.positive pairs).add
    (dropPaid_rate dep la c kn hk r hf.nonneg q z hβ)).add h).add
    (fixedPaidAt_rate dep r q b.toInterfaceBudget pairs)).add
    ((beaconPaid_rate dep la c kn hk r (min b.gate (min d q)) hf.nonneg b.allowance).add
      (failurePaid_rate dep la c kn hk r (min b.gate (min d q)) hf.nonneg b.retry.ceiling))

omit [Fintype H] in
include hk in
private theorem recent_split {d x z : ℝ} (cut : ℝ) (b : BeaconBudget d)
    (hf : Fits tp d) (hd : 0 < d) (hx : 0 ≤ x) (hz : 0 ≤ z) (p : U) (n : ℕ) :
    (if covered dep r cut p then 0 else admissionOutage dep la c kn r d p n (.handover τ)) ≤
      recentWindowPaid dep la c kn r τ d cut z b p n +
      windowDelay dep la c kn r d cut x z b p n := by
  let q := min cut b.gate
  unfold recentWindowPaid
  dsimp only
  rw [add_assoc,add_assoc,add_assoc,add_assoc]
  refine (earlier_cut dep la c kn r (some τ) d cut b.gate p n).trans (add_le_add le_rfl ?_)
  split
  · exact zero_le
  next hc =>
    unfold admissionOutage
    split
    · next h =>
      obtain ⟨hr,ho⟩ := h
      have hq : baseRtt (extractHyper p.1) i₀ j₀ ≤ q := le_of_not_gt fun he => hc ⟨hr,he⟩
      have hb : q ≤ d := (min_le_right ..).trans
        (sub_nonneg.mp ((add_nonneg b.pos.le b.pos.le).trans (sub_nonneg.mp b.fit)))
      rw [ite_eq_right hr]
      by_cases hdrop : 1 ≤ dropPaid dep la c kn r d q z p n
      · exact le_add_right hdrop
      refine le_add_left ?_
      by_cases hpaid : 1 ≤ recentPaid dep la c kn r τ b.retry.floor d q z p n
      · exact le_add_right hpaid
      refine le_add_left ?_
      have hf' := recent_others dep la c kn hk r τ b.retry.floor hr (le_min (hq.trans hb) hq)
        hf ho (lt_of_not_ge hpaid) (lt_of_not_ge hdrop)
      rcases fixed_or_varying dep la c kn r p b.toInterfaceBudget hz hf' with hfixed|hv
      · exact le_add_right hfixed
      refine le_add_left ?_
      rcases beacon_or_jitter dep la c kn r hk p b hd.le (handover_subset dep la c kn r τ) hv
        with hbeacon|hj
      · exact le_add_right hbeacon
      refine le_add_left (le_iInf fun s => le_iInf fun hs => ?_)
      have h := joint_of_failures dep la c kn hk r p (n := n) (τ := τ)
        (a := s - Real.exp maxClockLogRate / dep.rate - Real.exp maxClockLogRate * span tp)
        (b := s + (Real.exp maxClockLogRate * kn.syncWin + d)) (cut := min cut b.gate)
        hd hx hz b (by linarith only [hs.2,frame_duration_le dep p n])
        (add_le_add_left hs.1.le _) zero_lt_one hj
      rw [min_assoc,min_self] at h
      rw [ite_eq_left h]
    exact zero_le

/-- The sender and receiver make exactly the same decisions for both
proofs. Select the smaller price separately for every speaker. -/
def historyAllowance (d cut z β : ℝ) (m k pairs : ℕ) (b : BeaconBudget d) : ℝ :=
  min (beaconWindowAllowance dep la c kn r (some τ) d cut z β m k pairs b)
      (recentWindowAllowance dep la c kn r τ d cut z β pairs b)

omit support [Fintype H] in
/-- For a remote speaker the minimum is exactly the smaller of the
two queue prices used by the evaluator. All other charges coincide. -/
theorem historyAllowance_eq (hr : j₀ ≠ i₀) (d cut z β : ℝ) (m k pairs : ℕ)
    (b : BeaconBudget d) :
    historyAllowance dep la c kn r τ d cut z β m k pairs b =
      let q := min cut b.gate
      let leg := meanPrice dep la c kn .storms d q pairs
      pathBand Real.pi b.gate cut pairs +
        dropShare cfg tp r Real.pi d q z β +
        min (combinedShare (S d) leg (exposureLine tp d z (S d) m k b.retry.floor b.trim))
          (recentShare tp d z (S d) b.retry.floor leg) +
        interfaceRisk Real.pi q b.reserve b.order +
        beaconRisk Real.pi q (releaseWindow cfg tp d) b.allowance +
        failureRisk Real.pi q (releaseWindow cfg tp d) b.retry.ceiling := by
  have hd : min cut b.gate ≤ d := (min_le_right ..).trans
    (sub_nonneg.mp ((add_nonneg b.pos.le b.pos.le).trans (sub_nonneg.mp b.fit)))
  have hg : min cut b.gate ≤ b.gate := min_le_right ..
  have empty : pathBand Real.pi b.gate (min cut b.gate) pairs = 0 := by
    rw [pathBand,ite_eq_right (show ¬ AlgScalar.lt b.gate (min cut b.gate) = true from
      Bool.eq_false_iff.mp (decide_eq_false hg.not_gt))]
    rfl
  rw [historyAllowance,beaconWindowAllowance_eq dep la c kn r (some τ) hr]
  simp only [recentWindowAllowance,earlyAllowance,fixedAllowance,beaconAllowance,failureAllowance,
    ite_eq_right hr,min_eq_right hd,min_eq_right hg,empty,zero_add,← add_assoc,
    min_add_add_right,min_add_add_left]
  rfl

omit [Fintype H] in
include hk in
private theorem history_split {d x z : ℝ} (cut : ℝ) (m k : ℕ) (b : BeaconBudget d)
    (hf : Fits tp d) (hd : 0 < d) (hx : 0 ≤ x) (hz : 0 ≤ z) (p : U) (n : ℕ) :
    (if covered dep r cut p then 0 else admissionOutage dep la c kn r d p n (.handover τ)) ≤
      min (beaconWindowPaid dep la c kn r (some τ) d cut z m k b p n)
        (recentWindowPaid dep la c kn r τ d cut z b p n) +
      windowDelay dep la c kn r d cut x z b p n := by
  rw [← min_add_add_right]
  refine le_min ?_ (recent_split dep la c kn hk r τ cut b hf hd hx hz p n)
  refine (beacon_window_split dep la c kn hk r (some τ) cut m k b hf hd.le hz p n).trans
    (add_le_add le_rfl (le_iInf fun s => le_iInf fun hs => ?_))
  have h := unpaidJitter_le_joint dep la c kn hk r hd hx hz (min cut b.gate) τ m k b p n hs
  rwa [min_assoc,min_self] at h

variable (τs δ cut z β x : Fin R → ℝ) (m k : Fin R → ℕ)

include hk in
/-- The two prices share the entire remaining window-delay test.
Only one such event is charged, even with data-dependent probe times. -/
theorem admissionOutage_le_historyAllowance (hR : 0 < R) (hf : ∀ j, Fits tp (δ j))
    (hd : ∀ j, 0 < δ j) (hx : ∀ j, 0 ≤ x j) (hz : ∀ j, 0 ≤ z j) (hβ : ∀ j, 0 ≤ β j)
    (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :
    frameRate dep (fun j p n => if covered dep j (cut j) p then 0 else
      admissionOutage dep la c kn j (δ j) p n (.handover (τs j))) ≤
    ENNReal.ofReal (speakerMean fun j => historyAllowance dep la c kn j (τs j)
      (δ j) (cut j) (z j) (β j) (m j) (k j) pairs (b j)) +
    frameRate dep (fun j => windowDelay dep la c kn j (δ j) (cut j) (x j) (z j) (b j)) := by
  have hb := Charge.mean hR fun j =>
    (beaconWindowPaid_rate dep la c kn hk j (some (τs j)) (hd j) (cut j) (hz j) (hβ j)
      (m j) (k j) pairs (b j)).min
    (recentWindowPaid_rate dep la c kn hk j (τs j) (hf j) (cut j) (hz j) (hβ j) pairs (b j))
  refine Charge.split_rate (g := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, windowDelay dep la c kn j (δ j) (cut j) (x j) (z j) (b j) p n)
    (y := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, if covered dep j (cut j) p then 0 else
        admissionOutage dep la c kn j (δ j) p n (.handover (τs j))) hb ?_
  intro p n
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    history_split dep la c kn hk j (τs j) (cut j) (m j) (k j) (b j)
      (hf j) (hd j) (hx j) (hz j) p n) zero_le

end Unisono.Solutions.Tight.Bellman.ProbeGrid
