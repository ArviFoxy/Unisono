-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Overflow
public import Unisono.Bellman.Forward
public import Unisono.Solutions.Adaptive.UnifiedTightService
public import Unisono.Solutions.Adaptive.UnifiedTightInputLoss

/-!
# Expected credit for accepted playback

Charge every output to silence once. Return its price if the receiver's
checks accept it. Before passing to a rate, deduct the whole-frame
restart allowance and the four timing and roughness costs on the same prefix.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "S" => unifiedTightSolution dep la c kn
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "W" => unifiedWorld dep

omit pop in
/-- A finite additive bound on every positive horizon has zero long-run cost. -/
theorem longRun_le_of_boundary {f g : Time → ℝ≥0∞} {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : ∀ t, 0 < t → f t ≤ g t + b) : longRun f ≤ longRun g := by
  have h₀ : longRun (fun _ => b) = 0 := by
    simpa only [longRun, ENNReal.div_top] using (ENNReal.Tendsto.const_div
      ENNReal.tendsto_ofReal_atTop (Or.inr hb)).limsup_eq
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le g (fun _ => b)).trans_eq (by rw [h₀, add_zero]))
  exact limsup_le_limsup ((eventually_gt_atTop (0 : Time)).mono
    fun t ht => ENNReal.div_le_div_right (h t ht) _)

namespace Gate
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified (lintegral_unified_fst)
open ProbabilityTheory

local notation "U" => UnifiedSpace H R
local notation "low" => Real.exp (-maxClockLogRate) * dep.rate
local notation "high" => Real.exp maxClockLogRate * dep.rate

def rejected (kn : TightKnobs ℝ) (r : Fin R) : HyperSpace H R → ℝ≥0∞ :=
  {θ | ¬ tightInGate dep la c kn r θ}.indicator (fun _ => 1)

omit [Fintype H] [TimingSupport pop] in
private theorem rejected_meas (kn : TightKnobs ℝ) (r : Fin R) :
    Measurable (rejected dep la c kn r) :=
  measurable_const.indicator (measurableSet_tightInGate dep la c kn r).compl

omit [Fintype H] in
include hk in
/-- Each remote speaker can lose its entire stream to the propagation
ceiling. Local speakers always pass this particular check. -/
theorem rejection (pairs : ℕ) (r : Fin R) :
    (∫⁻ p : U, rejected dep la c kn r p.1 ∂unifiedMeasure) ∈ Set.Icc
      (if dep.host r = dep.sender then 0 else
        ENNReal.ofReal (longRttMass Real.pi (syncBaseRttGate dep la c kn) pairs))
      (if dep.host r = dep.sender then 0 else
        ENNReal.ofReal (forcedMuteProbUpper Real.pi (syncBaseRttGate dep la c kn) pairs)) := by
  rw [lintegral_unified_fst (rejected_meas dep la c kn r)]
  by_cases he : dep.host r = dep.sender
  · simp [rejected, tightInGate_iff_rtt, he]
  have hg := syncBaseRttGate_pos dep la c hk
  rw [ite_eq_right he, ite_eq_right he]
  constructor
  · refine (longRttMass_le (R := R) (Ne.symm he) hg pairs).trans_eq ?_
    refine lintegral_congr fun θ => ?_
    simp only [rejected, Set.indicator, Set.mem_ofPred_eq, tightInGate_iff_rtt, he,
      false_or, not_le]
  · refine le_trans (lintegral_indicator_one (μ := hyperMeasure)
      (measurableSet_tightInGate dep la c kn r).compl).le ?_
    refine (measure_mono ?_).trans (baseRtt_gt_prob_le (Ne.symm he) hg pairs)
    intro θ h
    exact lt_of_not_ge fun hle => h ((tightInGate_iff_rtt dep la c kn r θ).mpr (.inr hle))

/-- The actual missed-sample charge on rejected paths through time T. -/
def missPrefix (kn : TightKnobs ℝ) (r : Fin R) (T : Time) (p : U) : ℝ≥0∞ :=
  ∑' k, if ((W p).speaker r).out k < T then forcedMiss dep la c kn p r k else 0

omit [Fintype H] in
private theorem missPrefix_eq (r : Fin R) (T : Time) (p : U) :
    missPrefix dep la c kn r T p =
      rejected dep la c kn r p.1 * (speakerSampleCount dep p r T : ℝ≥0∞) := by
  by_cases hg : tightInGate dep la c kn r p.1
  · simp [missPrefix, forcedMiss, rejected, Set.indicator, hg]
  simp only [missPrefix, forcedMiss, rejected, Set.indicator, Set.mem_ofPred_eq, hg,
    not_false_eq_true, ↓reduceIte, one_mul, speakerSampleCount_eq_tsum,
    unifiedTightSolution_missedAt_eq_one_of_not_inGate dep la c kn p r hg, Nat.cast_one]

private def boundary (r : Fin R) (p : U) : ℝ :=
  (low + high) * |PathSample.devStartTime (extractDyn p.2) (dep.device r)| + 1

omit [DecidableEq H] [Fintype H] [TimingSupport pop] in
private theorem boundary_integrable (r : Fin R) :
    Integrable (boundary dep r) unifiedMeasure := by
  have hs : MeasurePreserving (Prod.snd : U → DynSpace H R)
      unifiedMeasure dynMeasure := measurePreserving_snd
  have hg : MeasurePreserving (fun ω : DynSpace H R => ω (.devStartG (dep.device r)))
      dynMeasure (gaussianReal 0 1) := measurePreserving_eval_infinitePi dynCoordLaw _
  have hi := (hg.comp hs).integrable_comp_of_integrable
    ((memLp_id_gaussianReal 1).integrable (by simp))
  exact ((hi.const_mul pop.startupStd).abs.const_mul (low + high)).add (integrable_const 1)

omit [Fintype H] in
private theorem missPrefix_bounds (r : Fin R) {T : Time} (hT : 0 < T) (p : U) :
    let q := rejected dep la c kn r p.1
    let e := ENNReal.ofReal (boundary dep r p)
    q * ENNReal.ofReal low * ENNReal.ofReal T ≤ missPrefix dep la c kn r T p + e ∧
      missPrefix dep la c kn r T p ≤ q * ENNReal.ofReal high * ENNReal.ofReal T + e := by
  dsimp only
  rw [missPrefix_eq]
  by_cases hg : tightInGate dep la c kn r p.1
  · simp [rejected, Set.indicator, hg]
  have h₁ : 0 ≤ low := mul_nonneg (Real.exp_pos _).le dep.rate_pos.le
  have h₂ : 0 ≤ high := mul_nonneg (Real.exp_pos _).le dep.rate_pos.le
  let s := PathSample.devStartTime (extractDyn p.2) (dep.device r)
  have he : 0 ≤ boundary dep r p :=
    add_nonneg (mul_nonneg (add_nonneg h₁ h₂) (abs_nonneg s)) zero_le_one
  simp only [rejected, Set.indicator, Set.mem_ofPred_eq, hg, not_false_eq_true, ↓reduceIte,
    one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂,
    ← ENNReal.ofReal_add (Nat.cast_nonneg _) he, ← ENNReal.ofReal_add (mul_nonneg h₂ hT.le) he]
  obtain ⟨hl,hu⟩ := speakerSampleCount_bounds dep p r hT
  unfold boundary
  constructor
  · apply ENNReal.ofReal_le_ofReal
    linarith only [hl, mul_le_mul_of_nonneg_left
      (max_le (abs_nonneg s) (le_abs_self s)) h₁, mul_nonneg h₂ (abs_nonneg s)]
  · apply ENNReal.ofReal_le_ofReal
    linarith only [hu, mul_le_mul_of_nonneg_left
      (max_le (abs_nonneg s) (neg_le_abs s)) h₂, mul_nonneg h₁ (abs_nonneg s)]

omit pop in
private theorem linear_rate (a : ℝ≥0∞) : longRun (fun t => a * ENNReal.ofReal t) = a := by
  unfold longRun
  refine (limsup_congr (v := fun _ => a) ?_).trans (limsup_const a)
  filter_upwards [eventually_gt_atTop (0 : Time)] with t ht
  exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top

omit [DecidableEq H] [Fintype H] [TimingSupport pop] in
private theorem finite_edge {w : Fin R → ℝ≥0∞} (hw : ∀ r, w r ≠ ⊤) :
    let e := fun p : U => ∑ r, w r * ENNReal.ofReal (boundary dep r p)
    AEMeasurable e unifiedMeasure ∧ (∫⁻ p, e p ∂unifiedMeasure) ≠ ⊤ := by
  have hm (r : Fin R) : AEMeasurable
      (fun p => w r * ENNReal.ofReal (boundary dep r p)) unifiedMeasure :=
    aemeasurable_const.mul (ENNReal.measurable_ofReal.comp_aemeasurable
      (boundary_integrable dep r).aestronglyMeasurable.aemeasurable)
  refine ⟨Finset.aemeasurable_fun_sum _ fun r _ => hm r, ?_⟩
  dsimp only
  rw [lintegral_finsetSum' _ (fun r _ => hm r)]
  refine ENNReal.sum_ne_top.mpr fun r _ => ?_
  rw [lintegral_const_mul' _ _ (hw r)]
  exact ENNReal.mul_ne_top (hw r) (boundary_integrable dep r).lintegral_lt_top.ne

omit [Fintype H] in
private theorem weighted_rate {w : Fin R → ℝ≥0∞} (hw : ∀ r, w r ≠ ⊤) :
    let m := ∑ r, w r * ∫⁻ p : U, rejected dep la c kn r p.1 ∂unifiedMeasure
    longRun (fun t => ∫⁻ p, ∑ r, w r * missPrefix dep la c kn r t p ∂unifiedMeasure) ∈
      Set.Icc (m * ENNReal.ofReal low) (m * ENNReal.ofReal high) := by
  obtain ⟨hm, he⟩ := finite_edge dep hw
  let m := ∑ r, w r * ∫⁻ p : U, rejected dep la c kn r p.1 ∂unifiedMeasure
  have scale (a t : ℝ≥0∞) : m * a * t =
      ∫⁻ p : U, ∑ r, w r * (rejected dep la c kn r p.1 * a * t) ∂unifiedMeasure := by
    have hq (r : Fin R) : Measurable fun p : U => rejected dep la c kn r p.1 :=
      (rejected_meas dep la c kn r).comp measurable_fst
    have hm' (r : Fin R) : Measurable (fun p : U => w r * (rejected dep la c kn r p.1 * a * t)) :=
      measurable_const.mul (((hq r).mul_const a).mul_const t)
    rw [lintegral_finsetSum _ (fun r _ => hm' r)]
    simp only [m, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [lintegral_const_mul' _ _ (hw r), lintegral_mul_const _ ((hq r).mul_const _),
      lintegral_mul_const _ (hq r), mul_assoc, mul_assoc, mul_assoc]
  constructor
  · refine (linear_rate (m * ENNReal.ofReal low)).symm.le.trans (longRun_le_of_boundary he ?_)
    intro t ht
    rw [scale, ← lintegral_add_right' _ hm]
    apply lintegral_mono
    intro p
    dsimp only
    rw [← sum_add_distrib]
    exact sum_le_sum fun r _ => by
      rw [← mul_add]
      exact mul_le_mul_right (missPrefix_bounds dep la c (kn := kn) r ht p).1 _
  · refine (longRun_le_of_boundary he ?_).trans_eq (linear_rate (m * ENNReal.ofReal high))
    intro t ht
    rw [scale, ← lintegral_add_right' _ hm]
    apply lintegral_mono
    intro p
    dsimp only
    rw [← sum_add_distrib]
    exact sum_le_sum fun r _ => by
      rw [← mul_add]
      exact mul_le_mul_right (missPrefix_bounds dep la c (kn := kn) r ht p).2 _

omit [Fintype H] in
include hk in
/-- Sum simultaneous horizons before taking the long-run rate. This also
allows dependent routes and speakers on the same host. -/
theorem price_interval (pairs : ℕ) {w : Fin R → ℝ≥0∞} (hw : ∀ r, w r ≠ ⊤) :
    let price := ∑ r, if dep.host r = dep.sender then 0 else w r
    let g := syncBaseRttGate dep la c kn
    longRun (fun t => ∫⁻ p, ∑ r, w r * missPrefix dep la c kn r t p ∂unifiedMeasure) ∈
      Set.Icc (price * ENNReal.ofReal (longRttMass Real.pi g pairs) * ENNReal.ofReal low)
        (price * ENNReal.ofReal (forcedMuteProbUpper Real.pi g pairs) * ENNReal.ofReal high) := by
  have h := weighted_rate dep la c (kn := kn) hw
  refine ⟨le_trans (mul_le_mul_left ?_ _) h.1, h.2.trans (mul_le_mul_left ?_ _)⟩
  · rw [sum_mul]
    refine sum_le_sum fun r _ => ?_
    have hr := mul_le_mul_right (rejection dep la c hk pairs r).1 (w r)
    simpa only [ite_mul, mul_ite, zero_mul, mul_zero] using hr
  · rw [sum_mul]
    refine sum_le_sum fun r _ => ?_
    have hr := mul_le_mul_right (rejection dep la c hk pairs r).2 (w r)
    simpa only [ite_mul, mul_ite, zero_mul, mul_zero] using hr

omit [Fintype H] in
include hk in
/-- Rate on one remote speaker, counting only permanent rejection.
The clock envelopes allow any dependence of output times on rejection. -/
theorem remote_rate (pairs : ℕ) {r : Fin R} (hr : dep.host r ≠ dep.sender) :
    let g := syncBaseRttGate dep la c kn
    longRun (fun t => ∫⁻ p, missPrefix dep la c kn r t p ∂unifiedMeasure) ∈
      Set.Icc (ENNReal.ofReal (longRttMass Real.pi g pairs) * ENNReal.ofReal low)
        (ENNReal.ofReal (forcedMuteProbUpper Real.pi g pairs) * ENNReal.ofReal high) := by
  let w := fun j : Fin R => if j = r then (1 : ℝ≥0∞) else 0
  have hw (j) : w j ≠ ⊤ := by
    by_cases hj : j = r <;> simp [w, hj]
  have hs : (∑ j, if dep.host j = dep.sender then 0 else w j) = 1 := by
    rw [sum_eq_single r]
    · simp [hr, w]
    · intro j _ hj
      simp [w, hj]
    · simp
  have h := price_interval dep la c hk pairs hw
  dsimp only at h
  rw [hs] at h
  simpa [w, ite_mul] using h

/-- Missed-sample weight for the remote fraction of the room. Each
speaker counts, including speakers sharing a host or device. -/
def roomPrice : ℝ≥0∞ :=
  ∑ r : Fin R, if dep.host r = dep.sender then 0 else (c.missed : ℝ≥0∞) * (R : ℝ≥0∞)⁻¹

omit [Fintype H] in
include hk in
/-- This part of the implemented controller's cost is incurred even
if every request inside the propagation ceiling succeeds. -/
theorem controller_lower (pairs : ℕ) (hR : 0 < R) :
    roomPrice dep c * ENNReal.ofReal (longRttMass Real.pi (syncBaseRttGate dep la c kn) pairs) *
      ENNReal.ofReal low ≤ (S).avgExpectedCost unifiedMeasure (W) la c := by
  let w := fun _ : Fin R => (c.missed : ℝ≥0∞) * (R : ℝ≥0∞)⁻¹
  have hw (r) : w r ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hR.ne'))
  refine (price_interval dep la c hk pairs hw).1.trans ?_
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun p => ?_
  dsimp only [w, World.accruedCost, World.accruedOutputs, missPrefix]
  rw [← mul_sum, mul_assoc]
  refine le_trans (mul_le_mul_right (mul_le_mul_right (sum_le_sum fun r _ =>
    tsum_le_tsum fun k => ?_) _) _) le_add_self
  unfold forcedMiss
  split_ifs <;> first | exact le_rfl | exact zero_le

end Gate

/-- Only accepted requests earn credit, even following a gap. -/
def acceptedCredit (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  c.missed * (W p).accruedOutputs
    (fun r k => ((1 - (outputCheck dep la c hk p r k).minimum : ℕ) : ℝ≥0∞)) T

/-- A completed gap can skip more source frames than the number of
silent outputs. Account for the integer cap only at the restart. -/
def playbackDebit (kn : TightKnobs ℝ) (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let w := W p
  nonMissPrefix dep la c T p kn + c.missed * w.accruedOutputs
    (fun r k => extraCapAt dep w r ((unifiedTightSolution dep la c kn).plays w la r) k) T

omit [Fintype H] in
theorem silence_eq (T : Time) (p : UnifiedSpace H R) :
    (W p).accruedCost ((Z).plays (W p) la) c T =
      c.missed * (W p).accruedOutputs (fun _ _ => 1) T := by
  have h : (Z).plays (W p) la = fun _ _ => none :=
    funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
  rw [h,world_accruedCost_none_eq]

theorem cost_add_credit_le (T : Time) (p : UnifiedSpace H R) :
    (W p).accruedCost ((S).plays (W p) la) c T + acceptedCredit dep la c hk T p ≤
      (W p).accruedCost ((Z).plays (W p) la) c T + playbackDebit dep la c kn T p := by
  let w := W p
  let f := (S).plays w la
  have h : w.accruedCost f c T = nonMissPrefix dep la c T p kn +
      c.missed * w.accruedOutputs (fun r k => missedAt (f r) k) T := rfl
  rw [h,silence_eq,playbackDebit,acceptedCredit,add_assoc,add_left_comm
    ((c.missed : ℝ≥0∞) * _), ← mul_add, ← mul_add]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  have ho := unifiedWorld_output_exists dep p T
  simp only [w, World.accruedOutputs_eq_sum _ _ ho, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => sum_le_sum fun k _ => ?_) _
  have hm := (missedAt_input_bounds dep la c hk p r k).2
  change missedAt (f r) k ≤ (outputCheck dep la c hk p r k).minimum +
    extraCapAt dep (W p) r (f r) k at hm
  have ht := InputCheck.mute_eq (outputCheck_agrees dep la c hk p r k)
  norm_cast
  dsimp only [f, w] at hm ⊢
  split at ht <;> omega

def silencePrefix (T : Time) : ℝ≥0∞ :=
  ∫⁻ p, (W p).accruedCost ((Z).plays (W p) la) c T ∂unifiedMeasure

def earned (T : Time) : ℝ≥0∞ :=
  ∫⁻ p, acceptedCredit dep la c hk T p ∂unifiedMeasure

def charged (kn : TightKnobs ℝ) (T : Time) : ℝ≥0∞ :=
  ∫⁻ p, playbackDebit dep la c kn T p ∂unifiedMeasure

omit [Fintype H] in
theorem silencePrefix_finite (T : Time) : silencePrefix dep la c T ≠ ⊤ := by
  intro ht
  apply (unified_silence_avgExpectedCost_lt_top dep la c).ne
  change limsup (fun t => silencePrefix dep la c t / ENNReal.ofReal t) atTop = ⊤
  refine (limsup_congr (v := fun _ => ⊤) ?_).trans (limsup_const ⊤)
  filter_upwards [eventually_ge_atTop T] with t h
  have hle : silencePrefix dep la c T ≤ silencePrefix dep la c t :=
    lintegral_mono fun p => (W p).accruedCost_monotone _ c h
  rw [ht] at hle
  rw [top_unique hle, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

theorem earned_le (T : Time) :
    earned dep la c hk T ≤ silencePrefix dep la c T := by
  refine lintegral_mono fun p => ?_
  rw [silence_eq]
  have ho := unifiedWorld_output_exists dep p T
  simp only [acceptedCredit, World.accruedOutputs_eq_sum _ _ ho]
  refine mul_le_mul_right (mul_le_mul_right (sum_le_sum fun r _ =>
    sum_le_sum fun k _ => ?_) _) _
  exact_mod_cast Nat.sub_le 1 _

/-- One full-prior upper rate. The three expectations always use
the same horizon. The difference is nonnegative before truncation. -/
def jointRate : ℝ≥0∞ :=
  longRun fun T => silencePrefix dep la c T + charged dep la c kn T - earned dep la c hk T

theorem controller_le_jointRate :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ jointRate dep la c hk := by
  unfold CodedSolution.avgExpectedCost jointRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  apply ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top
    (silencePrefix_finite dep la c t) (earned_le dep la c hk t))
  unfold earned silencePrefix charged
  rw [← lintegral_add_left ((unifiedTightSolution_unifiedCompared dep la c
    hk.speedBound_nonneg).measurableAccrued t),
    ← lintegral_add_left ((unified_silence_unifiedCompared dep la c
      kn.speedBound).measurableAccrued t)]
  exact lintegral_mono (cost_add_credit_le dep la c hk t)

/-- Only sustained net gains count. The charge includes skipped
samples, synchronization, latency, tracking and roughness. -/
def savingsMargin : ℝ≥0∞ :=
  liminf (fun t => (earned dep la c hk t - charged dep la c kn t) /
    ENNReal.ofReal t) atTop

omit pop in
private theorem restored {s p d : ℝ≥0∞} (hp : p ≤ s) (hd : d ≤ p) :
    (s + d - p) + (p - d) ≤ s := by
  have h : s + d = (s - (p - d)) + p := by
    calc
      _ = (s - (p - d) + (p - d)) + d := by
        rw [tsub_add_cancel_of_le ((tsub_le_self ..).trans hp)]
      _ = _ := by rw [add_assoc, tsub_add_cancel_of_le hd]
  rw [h]
  exact (add_le_add (tsub_le_iff_right.mpr le_rfl) le_rfl).trans
    (tsub_add_cancel_of_le ((tsub_le_self ..).trans hp)).le

/-- Every strictly smaller rate than the net margin can be deducted
from average silence. This requires neither convergence of the
individual costs nor exchanging the time limit and prior integral. -/
theorem jointRate_add_le {q : ℝ≥0∞} (hq : q < savingsMargin dep la c hk) :
    jointRate dep la c hk + q ≤ (Z).avgExpectedCost unifiedMeasure (W) la c := by
  unfold jointRate CodedSolution.avgExpectedCost longRun
  rw [← limsup_add_const atTop _ _ (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))]
  have he : ∀ᶠ t in atTop,
      q < (earned dep la c hk t - charged dep la c kn t) / ENNReal.ofReal t :=
    (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mp le_rfl q hq
  refine limsup_le_limsup ?_
  filter_upwards [he] with t ht
  have hd : charged dep la c kn t ≤ earned dep la c hk t := by
    by_contra! h
    rw [tsub_eq_zero_of_le h.le, ENNReal.zero_div] at ht
    exact (not_lt_of_ge zero_le) ht
  refine (add_le_add le_rfl ht.le).trans ?_
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (restored (earned_le dep la c hk t) hd) _

omit [Fintype H] in
private theorem silence_accrued_le (p : UnifiedSpace H R) (T : Time) :
    (W p).accruedCost ((Z).plays (W p) la) c T ≤
      c.missed * sampleBudget dep T + preCaptureCost dep c p := by
  rw [silence_eq, preCaptureCost, ← mul_add]
  refine mul_le_mul_right ?_ _
  unfold World.accruedOutputs
  simp_rw [← speakerSampleCount_eq_tsum]
  refine le_trans (b := (R : ℝ≥0∞)⁻¹ *
    ∑ r, ((sampleBudget dep T : ℝ≥0∞) + speakerSampleCount dep p r 0)) ?_ ?_
  · refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
    rw [add_comm, ← Nat.cast_add]
    exact Nat.cast_le.mpr (speaker_count_le_budget dep p r T)
  · rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_add, ← mul_assoc]
    exact add_le_add (mul_le_of_le_one_left zero_le (ENNReal.inv_mul_le_one _)) le_rfl

omit [Fintype H] in
/-- The clip at the maximum physical output rate leaves at most the
pre-capture slots and one sample of rounding. Keep the actual integral
of startup, which has no uniform pathwise ceiling. -/
theorem silence_excess_le (L : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    excess dep la c L n (Z) ≤ (preCaptureMean dep c + c.missed) / n := by
  have hc : ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * c.missed ≤
      cap dep c L := by
    refine le_trans ?_ (le_max_left _ _)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (mul_pos dep.rate_pos (Real.exp_pos _)).le,
      ← maxClockLogRateK_eq, mul_comm _ (c.missed : ℝ), ← mul_assoc]
    exact le_rfl
  have hi : (n : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  refine le_trans (b := ∫⁻ p, (preCaptureCost dep c p + c.missed) / n ∂unifiedMeasure) ?_ ?_
  · refine lintegral_mono fun p => ?_
    unfold rate
    rw [ENNReal.ofReal_natCast]
    exact (tsub_le_tsub_right (ENNReal.div_le_div_right (silence_accrued_le dep la c p n) _) _).trans
      (excess_le_of_budget _ _ _ _ _ n hn (budget_le dep n) hc)
  · simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ hi, lintegral_add_right _ measurable_const,
      lintegral_const, measure_univ, mul_one, preCaptureMean]

omit [Fintype H] in
/-- The average expected cost of silence is already the smaller of the
two comparison costs. Use bounded observations at integer horizons and
remove the vanishing excess. No convergence of individual clocks or
exchange of expectation and limsup is required. -/
theorem silence_least_eq_avg :
    (Z).leastExpectedCost unifiedMeasure (W) la c =
      (Z).avgExpectedCost unifiedMeasure (W) la c := by
  refine le_antisymm (min_le_right ..) ?_
  have hcap : limsup (fun n => price dep la c 0 n (Z)) atTop ≤
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
    (Z).limsup_lintegral_le_leastExpectedCost_of_part tendsto_natCast_atTop_atTop
      (cap_ne_top dep c 0) (fun _ _ => min_le_left ..) (fun _ _ => le_rfl)
      (Eventually.of_forall fun _ _ => min_le_right ..)
  have hn : Tendsto (fun n : ℕ => (n : ℝ≥0∞)) atTop (𝓝 ⊤) := by
    simpa only [Function.comp_def, ENNReal.ofReal_natCast] using
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hfin : preCaptureMean dep c + c.missed ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨preCaptureMean_ne_top dep c, ENNReal.coe_ne_top⟩
  have ht : Tendsto (fun n : ℕ => (preCaptureMean dep c + c.missed) / n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div hn (a := preCaptureMean dep c + c.missed) (Or.inr hfin)
  have he : limsup (fun n => excess dep la c 0 n (Z)) atTop ≤ 0 :=
    (limsup_le_limsup ((eventually_gt_atTop (0 : ℕ)).mono fun n h =>
      silence_excess_le dep la c 0 n h)).trans_eq ht.limsup_eq
  rw [avg_eq dep la c 0 0 (unified_silence_unifiedCompared dep la c 0)]
  exact (limsup_add_le_of_nat _ _).trans ((add_le_add hcap he).trans_eq (add_zero _))

/-- Deduct the entire sustained margin, including its endpoint. The
positive-margin hypothesis remains an open full-prior service obligation. -/
theorem controller_add_margin_le_silence (h : 0 < savingsMargin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c + savingsMargin dep la c hk ≤
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  have hb := jointRate_add_le dep la c hk h
  rw [add_zero] at hb
  have hf := ne_top_of_le_ne_top (unified_silence_avgExpectedCost_lt_top dep la c).ne hb
  have hle : savingsMargin dep la c hk ≤ (Z).avgExpectedCost unifiedMeasure (W) la c -
      jointRate dep la c hk := by
    by_contra! hh
    obtain ⟨q, hq, hq'⟩ := exists_between hh
    exact hq.not_ge (ENNReal.le_sub_of_add_le_right hf (by
      rw [add_comm]
      exact jointRate_add_le dep la c hk hq'))
  rw [add_comm]
  exact (add_le_add hle (controller_le_jointRate dep la c hk)).trans (tsub_add_cancel_of_le hb).le

/-- Strictly positive joint savings suffice. There is no extra charge
for comparing envelopes obtained at opposite oscillator extremes. -/
theorem below_silence_of_margin (h : 0 < savingsMargin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  have hle := controller_add_margin_le_silence dep la c hk h
  have hf := ne_top_of_le_ne_top (unified_silence_avgExpectedCost_lt_top dep la c).ne
    (((le_add_right le_rfl).trans hle).trans (min_le_right ..))
  exact lt_of_lt_of_le (ENNReal.lt_add_right hf h.ne') hle


section Restart

open Unisono.Solutions.Adaptive.Unified (unifiedWorld_captured_sub_bounds
  codedSolution_plays_capture_lt_out unifiedWorld_measurableWorld measurable_accruedCost_of_world)
open Unisono.Spec.TraceObjectives (clockExcess resumeDrift resumeDrop resumeCap)

omit pop in
private theorem excess_nonneg : 0 ≤ (clockExcess : ℝ) := by
  rw [clockExcess_real]
  exact sub_nonneg.mpr (Real.one_le_exp (by norm_num [maxClockLogRate]))

omit [Fintype H] in
/-- Rounding the physical restart allowance costs at most one frame
per completed gap, plus clock stretch on skips and the gap itself. -/
private theorem restart_rounding (p : UnifiedSpace H R) (r : Fin R)
    {i j : ℕ} (hij : i ≤ j) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    let w := W p
    let g := j-i
    let a := (clockExcess : ℝ)
    let m := (⌊y-x-1⌋ - (g : ℤ)).toNat
    let drop := resumeDrop dep.rate w.source.capture x y ((w.speaker r).out i) ((w.speaker r).out (j+1))
    (resumeCap (resumeDrift g) drop : ℝ) ≤
      (1+a) * m + 2*a*g + (1+3*a) := by
  intro w g a m drop
  let v := dep.rate * Real.exp maxClockLogRate
  have hv := mul_nonneg dep.rate_pos.le (Real.exp_pos maxClockLogRate).le
  have hr := dep.rate_pos.ne'
  have ha : 0 ≤ a := excess_nonneg
  have hc : v * (w.captured y - w.captured x) ≤ (1+a)*(y-x) := by
    refine (mul_le_mul_of_nonneg_left (unifiedWorld_captured_sub_bounds dep p hx hxy).2 hv).trans_eq ?_
    unfold a
    rw [clockExcess_real, two_mul, Real.exp_add]
    field_simp
    ring
  have ho : (g : ℝ)+1 ≤ v * (((W p).speaker r).out (j+1) - ((W p).speaker r).out i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Adaptive.Unified.unifiedWorld_out_sub_bounds dep p r (Nat.le_succ_of_le hij)).1 hv)
    unfold v g
    rw [Nat.cast_sub hij, Nat.cast_succ, Real.exp_neg]
    apply le_of_eq
    field_simp
    ring
  have hmi : ⌊y-x-1⌋ ≤ (m : ℤ) + (g : ℤ) := by unfold m; omega
  have hmr : (⌊y-x-1⌋ : ℝ) ≤ (m : ℝ) + g := by exact_mod_cast hmi
  have hm : y-x ≤ (m : ℝ) + g + 2 := by linarith only [hmr,Int.lt_floor_add_one (y-x-1)]
  have hd : drop ≤ (1+a)*(m : ℝ) + a*g + (1+2*a) := by
    change dep.rate * Real.exp maxClockLogRateK *
      max 0 ((_ - w.captured x) - (_ - w.captured y)) ≤ _
    rw [maxClockLogRateK_eq,mul_max_of_nonneg _ _ hv, mul_zero]
    refine max_le (by positivity) ?_
    change v * ((_ - w.captured x) - (_ - w.captured y)) ≤ _
    change (g : ℝ)+1 ≤ v * ((w.speaker r).out (j+1) - (w.speaker r).out i) at ho
    linarith only [ho,hc,mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+a by positivity)]
  have hd0 : 0 ≤ drop := mul_nonneg hv (le_max_left _ _)
  change (⌊a * ((g+1 : ℕ) : ℝ) + drop⌋₊ : ℝ) ≤ _
  refine (Nat.floor_le (by positivity)).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hd]

omit pop in
private theorem nonempty_resume (f : ℕ → Option ℝ) (j : ℕ)
    (hg : resumeGap f (j+1) ≠ 0) :
    IsResumeStep f (j+1) ∧ (f (priorPlay f (j+1))).isSome := by
  have hp : (f (j+1)).isSome ∧ (f (priorPlay f (j+1))).isSome := by
    by_contra hn
    exact hg (ite_eq_right hn)
  have hi : priorPlay f (j+1) ≤ j := Nat.findGreatest_le j
  refine ⟨⟨hp.1,Nat.succ_pos _,⟨_,Nat.lt_succ_of_le hi,hp.2⟩,?_⟩,hp.2⟩
  rintro ⟨x,y,hx,-⟩
  change f j = some x at hx
  have hj : j ≤ priorPlay f (j+1) := Nat.le_findGreatest le_rfl (by rw [hx]; rfl)
  rw [resumeGap,ite_eq_left hp] at hg
  omega

private theorem slot_rounding (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    let f := (S).plays (W p) la r
    let a := (clockExcess : ℝ)
    let z := (outputCheck dep la c hk p r k).minimum
    (1 : ℝ) + extraCapAt dep (W p) r f k ≤
      ((1-z : ℕ) : ℝ) + (1+a)*missedAt f k + 2*a*resumeGap f k +
        (if resumeGap f k ≠ 0 then 1+3*a else 0) := by
  intro f a z
  have ha : 0 ≤ a := excess_nonneg
  by_cases hg : resumeGap f k = 0
  · have ht : z ≤ missedAt f k := (missedAt_input_bounds dep la c hk p r k).1
    have hz : (1 : ℝ) ≤ ((1-z : ℕ) : ℝ) + missedAt f k := by
      exact_mod_cast (show 1 ≤ (1-z) + missedAt f k by omega)
    rw [extraCapAt,ite_eq_left hg, Nat.cast_zero,add_zero]
    refine hz.trans (le_trans ?_ (le_add_of_nonneg_right (by split <;> positivity)))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact add_le_add le_rfl (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right ha))
  cases k with
  | zero => exact (hg (by simp [resumeGap])).elim
  | succ j =>
    obtain ⟨hr,hi⟩ := nonempty_resume f j hg
    let i := priorPlay f (j+1)
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hr.1
    have hij : i ≤ j := Nat.findGreatest_le j
    have hmono : ∀ t < j+1, ∀ x, f t = some x → x < y :=
      fun t ht _ hx => unifiedTightSolution_plays_strictMono dep la c kn
        hk.speedBound_nonneg hk.speedBound_lt_one (W p) la r ht hx hy
    have hgap : resumeGap f (j+1) = j-i := ite_eq_left ⟨hr.1,hi⟩
    have hz : z = 0 := by
      have h := InputCheck.mute_eq (outputCheck_agrees dep la c hk p r (j+1))
      change z = if f (j+1) = none then 1 else 0 at h
      simpa only [hy,reduceCtorEq,↓reduceIte] using h
    change f i = some x at hx
    have hx0 := (codedSolution_plays_capture_lt_out (S) (W p) la r i hx).1
    have h := restart_rounding dep p r hij hx0 (hmono i (by omega) x hx).le
    rw [ite_eq_left hg,hz,Nat.sub_zero,Nat.cast_one,add_assoc,add_assoc]
    refine add_le_add le_rfl ?_
    rw [missedAt_succ_of_prev_lt hy hmono,ite_eq_left hr.2.2.1]
    have hne : j-i ≠ 0 := hgap ▸ hg
    simp only [extraCapAt,resumeDropAt,hgap,ite_eq_right hne,
      show priorPlay f (j+1) = i from rfl,
      show Nat.findGreatest (fun t => (f t).isSome = true) j = i from rfl,
      hx,hy,Option.getD_some]
    rw [← add_assoc]
    exact h

/-- Each nonempty completed gap contains a distinct missed sample.
This pays for rounding the skipped distance once per such gap. -/
def restartFactor : ℝ≥0 := ⟨(1 + 3 * clockExcess) * 2, by have := excess_nonneg; positivity⟩

private theorem sum_rounding (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let w := W p
    let f := (S).plays w la r
    let z := fun k => (outputCheck dep la c hk p r k).minimum
    (∑ _ ∈ range K, (1 : ℝ≥0∞)) + (∑ k ∈ range K, (extraCapAt dep w r f k : ℝ≥0∞)) ≤
      (∑ k ∈ range K, ((1-z k : ℕ) : ℝ≥0∞)) + restartFactor *
        (∑ k ∈ range K, (missedAt f k : ℝ≥0∞)) := by
  intro w f z
  let a := (clockExcess : ℝ)
  let M := ∑ k ∈ range K, missedAt f k
  let N := ((range K).filter (fun k => resumeGap f k ≠ 0)).card
  let G := ∑ k ∈ range K, resumeGap f k
  have hg : G ≤ M := by
    refine (sum_resumeGap_le f K).trans (sum_le_sum fun k _ => ?_)
    split
    · rename_i hy
      exact (missedAt_of_none hy).ge
    · exact Nat.zero_le _
  have hn : N ≤ M := by
    refine le_trans (b := G) ?_ hg
    have h : N = ∑ k ∈ range K, (if resumeGap f k ≠ 0 then (1 : ℕ) else 0) := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [h]
    exact sum_le_sum fun k _ => by split <;> omega
  have ha : 0 ≤ a := excess_nonneg
  have h := sum_le_sum (s := range K) (fun k _ => slot_rounding dep la c hk p r k)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
  have h' : (K : ℝ) + ↑(∑ k ∈ range K, extraCapAt dep w r f k) ≤
      ↑(∑ k ∈ range K, (1-z k)) + (1+3*a)*2*(M : ℝ) := by
    have hb : (1+a)*(M : ℝ) + 2*a*G + N*(1+3*a) ≤ (1+3*a)*2*(M : ℝ) := by
      have hr := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg : (G : ℝ) ≤ M)
        (show (0 : ℝ) ≤ 2*a by positivity)
      have hs := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (N : ℝ) ≤ M)
        (show (0 : ℝ) ≤ 1+3*a by positivity)
      linarith only [hr,hs]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_sum] at h
    rw [add_assoc,add_assoc] at h
    exact h.trans (add_le_add le_rfl (by rw [← add_assoc]; exact hb))
  have hs := ENNReal.ofReal_le_ofReal h'
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),
    show ENNReal.ofReal ((1+3*a)*2) = (restartFactor : ℝ≥0∞) from
      @ENNReal.ofReal_coe_nnreal restartFactor] at hs
  simp only [ENNReal.ofReal_natCast] at hs
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_sum]
  exact hs

/-- Inflate the miss price only for the comparison with the same trajectory. -/
def restartPrices (c : Weights) : Weights :=
  { c with missed := c.missed * restartFactor }

private theorem prefix_rounding (T : Time) (p : UnifiedSpace H R) :
    (W p).accruedCost ((Z).plays (W p) la) c T + playbackDebit dep la c kn T p ≤
      (W p).accruedCost ((S).plays (W p) la) (restartPrices c) T + acceptedCredit dep la c hk T p := by
  let w := W p
  let f := (S).plays w la
  let z := fun r k => (outputCheck dep la c hk p r k).minimum
  have h : w.accruedOutputs (fun _ _ => 1) T +
        w.accruedOutputs (fun r k => extraCapAt dep w r (f r) k) T ≤
      w.accruedOutputs (fun r k => ((1-z r k : ℕ) : ℝ≥0∞)) T + restartFactor *
        w.accruedOutputs (fun r k => missedAt (f r) k) T := by
    have ho := unifiedWorld_output_exists dep p T
    simp only [w, World.accruedOutputs_eq_sum _ _ ho]
    rw [← mul_add,mul_left_comm (restartFactor : ℝ≥0∞),← mul_add]
    apply mul_le_mul_right
    rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun r _ => sum_rounding dep la c hk p r _
  rw [silence_eq,playbackDebit,add_left_comm,← mul_add]
  refine (add_le_add le_rfl (mul_le_mul_right h _)).trans_eq ?_
  simp only [World.accruedCost,nonMissPrefix,acceptedCredit,restartPrices,
    ENNReal.coe_mul,mul_add,mul_assoc,z,f,w]
  ring

/-- The full-prior joint upper rate is bounded by repricing missed samples
of the same controller. No forecast or service assumption is needed. -/
theorem jointRate_le_repriced :
    jointRate dep la c hk ≤ (S).avgExpectedCost unifiedMeasure (W) la (restartPrices c) := by
  unfold CodedSolution.avgExpectedCost jointRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (tsub_le_iff_right.mpr ?_) _)
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm := measurable_accruedCost_of_world (unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep la c kn) la (restartPrices c) t
  unfold earned silencePrefix charged
  rw [← lintegral_add_left ((unified_silence_unifiedCompared dep la c
      kn.speedBound).measurableAccrued t),← lintegral_add_left hm]
  exact lintegral_mono (prefix_rounding dep la c hk t)

/-- Relative error of the accounting bound for the same controller. -/
theorem jointRate_le_ratio :
    jointRate dep la c hk ≤ (restartFactor : ℝ≥0∞) *
      (S).avgExpectedCost unifiedMeasure (W) la c := by
  let ρ := restartFactor
  have h1 : 1 ≤ ρ := by
    change (1 : ℝ) ≤ (1 + 3 * clockExcess) * 2
    linarith only [excess_nonneg]
  have hm : (restartPrices c).missed ≤ ρ * c.missed := (mul_comm c.missed ρ).le
  refine (jointRate_le_repriced dep la c hk).trans ?_
  unfold CodedSolution.avgExpectedCost
  refine le_trans ?_ (Adaptive.Unified.longRun_const_mul_le ENNReal.coe_ne_top _)
  unfold longRun
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun p => ?_
  have scale (x : ℝ≥0) (y : ℝ≥0∞) :
      (x : ℝ≥0∞) * y ≤ (ρ : ℝ≥0∞) * ((x : ℝ≥0∞) * y) :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast h1)
  simp only [World.accruedCost,mul_add]
  have h (a b : ℝ≥0) (h : a ≤ ρ * b) (y : ℝ≥0∞) :
      (a : ℝ≥0∞) * y ≤ (ρ : ℝ≥0∞) * ((b : ℝ≥0∞) * y) := by
    rw [← mul_assoc,← ENNReal.coe_mul]
    exact mul_le_mul_left (ENNReal.coe_le_coe.mpr h) _
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (scale _ _) (scale _ _)) (scale _ _)) (scale _ _)) (h _ _ hm _)

end Restart
end Unisono.Solutions.Tight.Bellman
