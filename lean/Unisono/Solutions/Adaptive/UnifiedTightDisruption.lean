-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.ExponentialTail
public import Unisono.Solutions.Adaptive.UnifiedTightExposure
public import Unisono.Solutions.Adaptive.UnifiedTightMoments

/-!
# Disruption at release

A packet released in a storm or outage must encounter one of five busy
queues, possibly the sender or link pause which changed its release time.
Count them at clipped capture callbacks. Sum the exponential tail over
all later blocks a callback can delay before using the fourth moment.
A busy clipped callback requires backlog at capture or new work before
the next capture. The capture clock pays the workload charge once.
-/
@[expose] public noncomputable section

set_option linter.concreteInstances false

namespace Unisono.Solutions.Tight.Exposure
open MeasureTheory Finset Filter Topology ProbabilityTheory
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Spec.Processes (Tame backlog)
open Unisono.Spec.Streaming (fifoMax le_fifoMax)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Solutions.Adaptive.Unified

open QueueModulation (ratio ratio_mem)

namespace Queue

section PopulationMoments
variable [population : WorldPrior ℝ]

theorem queueModulationRatio_real : (queueModulationRatio : ℝ) = ratio :=
  QueueModulation.ratioAt_real _

def load : ℝ :=
  fpHostPausedLoad + fpLinkPausedLoad + fpOutageLoad + fpMediumStormLoad + fpChannelStormLoad

def jumps : ℝ :=
  fpHostPausedRate + fpLinkPausedRate + fpOutageRate + fpMediumStormRate + fpChannelStormRate

theorem disruptionMoments_real :
    (disruptionMoments : ℝ × ℝ × ℝ) = (load, jumps, fpDevCbJitterPow4Mean) := by
  have two : (sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  unfold disruptionMoments
  simp only [two]
  rfl

end PopulationMoments

private def normalizer : ℝ :=
  1 + 2 * (Real.sqrt (4/5) + Real.sqrt (2/5) + Real.sqrt (4/35))

private theorem normalizer_pos : 0 < normalizer := by unfold normalizer; positivity

private theorem ratio_eq : (callbackMomentRatio : ℝ) = 1 / normalizer := by
  have h (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl
  change 1 / (1 + (sQ 2 1 : ℝ) * (Real.sqrt (sQ 4 5) + Real.sqrt (sQ 2 5) +
    Real.sqrt (sQ 4 35))) = _
  norm_num [h, normalizer]

theorem callbackMomentRatio_mem : (callbackMomentRatio : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ratio_eq]
  refine ⟨div_pos one_pos normalizer_pos, (div_lt_one normalizer_pos).mpr ?_⟩
  unfold normalizer
  exact lt_add_of_pos_right _ (by positivity)

private theorem symmetric_terms (x l r q : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hp : l * r = q * x ^ 8) : 2 * Real.sqrt q * x ^ 4 ≤ l + r := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hq, ← pow_mul, show (4:ℕ)*2 = 8 by rfl,
    mul_assoc, ← hp]
  nlinarith only [sq_nonneg (l - r)]

private theorem exp_gap {x : ℝ} (hx : 0 ≤ x) :
    normalizer * x ^ 4 ≤ 24 * (Real.exp x - 1) := by
  have ht := Real.sum_le_exp_of_nonneg hx 8
  norm_num [sum_range_succ, Nat.factorial] at ht
  have h1 := symmetric_terms x (4*x^3) (x^5/5) (4/5)
    (by positivity) (by positivity) (by norm_num) (by ring)
  have h2 := symmetric_terms x (12*x^2) (x^6/30) (2/5)
    (by positivity) (by positivity) (by norm_num) (by ring)
  have h3 := symmetric_terms x (24*x) (x^7/210) (4/35)
    (by positivity) (by positivity) (by norm_num) (by ring)
  unfold normalizer
  linarith only [ht,h1,h2,h3]

/-- Number of block spacings strictly exceeded by one jitter value. -/
private def overruns (d y : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, if ((k : ℝ)+1)*d < y then 1 else 0

private theorem measurable_overruns (d : ℝ) : Measurable (overruns d) :=
  Measurable.tsum fun _ => Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

private theorem overruns_mono (d : ℝ) : Monotone (overruns d) := by
  intro x y h
  refine tsum_le_tsum fun k => ?_
  split
  · rename_i h1
    exact le_of_eq (ite_eq_left (h1.trans_le h)).symm
  · exact zero_le

private theorem overruns_step (d y : ℝ) :
    (if d < y then 1 else 0) + overruns d (y-d) = overruns d y := by
  unfold overruns
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_add, one_mul]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [lt_sub_iff_add_lt, Nat.cast_add, Nat.cast_one, add_mul ((k:ℝ)+1), one_mul]

private theorem unit_tail {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (k : ℕ) :
    (∫⁻ z : ℝ, if ((k : ℝ)+1)*d < a * max 0 z then (1 : ℝ≥0∞) else 0 ∂unitExp) =
      ENNReal.ofReal (Real.exp (-(d/a))) ^ (k+1) := by
  let t := ((k : ℝ)+1) * d / a
  have ht : 0 ≤ t := by unfold t; positivity
  have hi : (fun z : ℝ => if ((k : ℝ)+1)*d < a * max 0 z then (1 : ℝ≥0∞) else 0) =
      (Set.Ioi t).indicator (fun _ => 1) := by
    funext z
    simp only [Set.indicator, Set.mem_Ioi, ← div_lt_iff₀' ha]
    change (if t < max 0 z then (1 : ℝ≥0∞) else 0) = _
    simp only [lt_max_iff, not_lt_of_ge ht, false_or]
  rw [hi, lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul, unitExp_Ioi_eq ht,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  congr 2
  unfold t
  push_cast
  ring

private theorem mean_overruns {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∫⁻ z : ℝ, overruns d (a * max 0 z) ∂unitExp) =
      ENNReal.ofReal ((Real.exp (d/a) - 1)⁻¹) := by
  have ht := div_pos hd ha
  have hm (k : ℕ) : Measurable fun z : ℝ =>
      if ((k : ℝ)+1)*d < a * max 0 z then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const
  unfold overruns
  rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
  simp_rw [unit_tail ha hd]
  have h1 : 0 < 1 - Real.exp (-(d/a)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  rw [ENNReal.tsum_geometric_add_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ← ENNReal.ofReal_inv_of_pos h1,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have h2 : 0 < Real.exp (d/a) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  field_simp
  rw [Real.exp_neg]
  field_simp

private theorem overrun_moment (a : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫⁻ z : ℝ, overruns d (a * max 0 z) ∂unitExp) ≤
      (∫⁻ z : ℝ, ENNReal.ofReal ((a * max 0 z) ^ 4) ∂unitExp) *
        ENNReal.ofReal (callbackMomentRatio / d^4) := by
  by_cases ha : 0 < a
  · have h1 := normalizer_pos
    have h2 := div_pos hd ha
    have h3 : 0 < Real.exp (d/a) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr h2)
    have hv := callbackMomentRatio_mem.1.le
    rw [mean_overruns ha hd]
    simp_rw [mul_pow a, ENNReal.ofReal_mul (pow_nonneg ha.le 4)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, unitExp_lintegral_pow,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [ratio_eq]
    norm_num [Nat.factorial]
    have h := exp_gap h2.le
    rw [div_pow] at h
    field_simp at h ⊢
    linarith only [h]
  · have hz (z : ℝ) : overruns d (a * max 0 z) = 0 := by
      have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) (le_max_left (0 : ℝ) z)
      unfold overruns
      exact (tsum_congr (g := fun _ => 0) fun k =>
        ite_eq_right (not_lt_of_ge (h.trans (by positivity)))).trans tsum_zero
    simp only [hz, lintegral_zero, zero_le]

/-- A late callback can delay a run of blocks. Charge one spacing for
the current spill and carry only the remaining whole overruns forward. -/
private theorem fifo_overruns (t j : ℕ → ℝ) (d : ℝ) (step : ∀ b, t b + d ≤ t (b+1)) (n : ℕ) :
    let f := fifoMax fun b => t b + j b
    (∑ b ∈ range n, if t b + d < f b then (1 : ℝ≥0∞) else 0) ≤
      ∑ b ∈ range n, overruns d (j b) := by
  intro f
  let rem (b : ℕ) := overruns d (f b - t b - d)
  have pay (b : ℕ) : (if t b + d < f b then 1 else 0) + rem b = overruns d (f b - t b) := by
    simpa only [lt_sub_iff_add_lt'] using overruns_step d (f b - t b)
  suffices h : ∀ k, (∑ b ∈ range (k+1), if t b + d < f b then (1 : ℝ≥0∞) else 0) +
      rem k ≤ ∑ b ∈ range (k+1), overruns d (j b) by
    cases n with
    | zero => simp
    | succ k => exact le_self_add.trans (h k)
  intro k
  induction k with
  | zero =>
    have h0 : f 0 = t 0 + j 0 := by simp [f, fifoMax]
    simpa only [zero_add, sum_range_one, h0, add_sub_cancel_left] using (pay 0).le
  | succ k ih =>
    have hx : f (k+1) ≤ max (f k) (t (k+1) + j (k+1)) := by
      refine sup'_le _ _ fun i hi => ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with h|rfl
      · exact (le_sup' (fun b => t b + j b) (mem_range.mpr h)).trans (le_max_left _ _)
      · exact le_max_right _ _
    have hstep : overruns d (f (k+1) - t (k+1)) ≤ rem k + overruns d (j (k+1)) := by
      rcases le_max_iff.mp hx with h|h
      · exact le_trans (overruns_mono d (show f (k+1) - t (k+1) ≤ f k - t k - d by
          linarith only [h,step k])) le_self_add
      · exact le_trans (overruns_mono d (show f (k+1) - t (k+1) ≤ j (k+1) by
          linarith only [h])) le_add_self
    conv_lhs => rw [sum_range_succ, add_assoc, pay]
    conv_rhs => rw [sum_range_succ]
    exact (add_le_add le_rfl hstep).trans (by rw [← add_assoc]; exact add_le_add ih le_rfl)

variable {H : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R)

abbrev B := dep.devBlockSize none
abbrev speed := Real.exp maxClockLogRate
def gap := Real.exp (-maxClockLogRate) * ((B dep : ℝ) / dep.rate)
def frames (T : Time) := ⌈dep.rate * speed * T⌉₊
def blocks (T : Time) := frames dep T / B dep

variable (r : Fin R)
section PopulationDisruption
variable [population : WorldPrior ℝ] [support : TimingSupport population]

def stamp (p : UnifiedSpace H R) (b : ℕ) :=
  (unifiedWorld dep p).source.capture ((b+1) * B dep - 1)
def pre (p : UnifiedSpace H R) (b : ℕ) :=
  capturePrePause (extractHyper p.1) (extractDyn p.2) dep b
private def jitter (p : UnifiedSpace H R) (b : ℕ) :=
  devCbJitter (extractHyper p.1) (extractDyn p.2) dep none b (stamp dep p b)
def clipped (p : UnifiedSpace H R) (b : ℕ) :=
  min (pre dep p b) (stamp dep p b + gap dep)

omit [DecidableEq H] population support in
private theorem gap_pos : 0 < gap dep :=
  mul_pos (Real.exp_pos _) (div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos none)) dep.rate_pos)

private theorem stamp_step (p : UnifiedSpace H R) (b : ℕ) :
    stamp dep p b + gap dep ≤ stamp dep p (b+1) := by
  have h : 1 ≤ (b+1)*B dep := Nat.mul_pos (Nat.succ_pos b) (dep.devBlockSize_pos none)
  have hi : (b+1+1)*B dep - 1 = ((b+1)*B dep - 1) + B dep := by rw [Nat.succ_mul]; omega
  unfold stamp gap
  rw [hi]
  have h0 := (Adaptive.Unified.unifiedWorld_capture_sub_bounds dep p
    (Nat.le_add_right ((b+1)*B dep-1) (B dep))).1
  rw [Nat.cast_add, add_sub_cancel_left] at h0
  exact (add_comm _ _).le.trans (le_sub_iff_add_le.mp h0)

private theorem stamp_bounds (p : UnifiedSpace H R) (b : ℕ) :
    0 ≤ stamp dep p b ∧ stamp dep p b ≤ speed * (((b:ℝ)+1) * B dep / dep.rate) := by
  have h := Adaptive.Unified.unifiedWorld_capture_sub_bounds dep p (Nat.zero_le ((b+1)*B dep-1))
  rw [unifiedWorld_capture_zero, Nat.cast_zero, sub_zero, sub_zero] at h
  refine ⟨le_trans (by have := dep.rate_pos; positivity) h.1,h.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ dep.rate_pos.le
  simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ((b+1)*B dep) 1)

private theorem pre_ge (p : UnifiedSpace H R) (b : ℕ) : stamp dep p b ≤ pre dep p b :=
  (le_add_of_nonneg_right (devCbJitter_nonneg _ _ dep none b (stamp dep p b))).trans
    (le_fifoMax (fun i => stamp dep p i + jitter dep p i) b)

def bill (f : ℕ → UnifiedSpace H R → ℝ≥0∞) (T : Time) :=
  (B dep : ℝ≥0∞) * ∫⁻ p, ∑ b ∈ range (blocks dep T), f b p ∂unifiedMeasure

private structure Rated (f : ℕ → UnifiedSpace H R → ℝ≥0∞) (x : ℝ) : Prop where
  meas : ∀ b, Measurable (f b)
  nn : 0 ≤ x
  bound : longRun (bill dep f) ≤ ENNReal.ofReal x

omit [DecidableEq H] population support in
private theorem Rated.add {f g : ℕ → UnifiedSpace H R → ℝ≥0∞} {x y : ℝ}
    (a : Rated dep f x) (b : Rated dep g y) :
    Rated dep (fun i p => f i p + g i p) (x+y) := by
  refine ⟨fun i => (a.meas i).add (b.meas i), add_nonneg a.nn b.nn, ?_⟩
  have he : bill dep (fun i p => f i p + g i p) = fun t => bill dep f t + bill dep g t := by
    funext t
    have hm : Measurable fun p => ∑ i ∈ range (blocks dep t), f i p :=
      Finset.measurable_sum _ fun i _ => a.meas i
    unfold bill
    simp only [sum_add_distrib, lintegral_add_left hm, mul_add]
  rw [he, ENNReal.ofReal_add a.nn b.nn]
  exact (longRun_add_le _ _).trans (add_le_add a.bound b.bound)

def spill (b : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if stamp dep p b + gap dep < pre dep p b then 1 else 0

private theorem stamp_meas (b : ℕ) : Measurable fun p => stamp dep p b :=
  (unifiedWorld_measurableWorld dep).capture _

private theorem fourth (b : ℕ) :
    (∫⁻ p, ENNReal.ofReal (jitter dep p b ^ 4) ∂unifiedMeasure) ≤ ENNReal.ofReal fpDevCbJitterPow4Mean :=
  callbackFourth_capture dep b ((b+1) * B dep-1)

/-- Set just the current unit-exponential draw to one. Capture time is
determined by the clocks, so this recovers the random multiplier of that draw. -/
private def jitterScale (b : ℕ) (p : UnifiedSpace H R) : ℝ :=
  jitter dep (p.1, Function.update p.2 (.devCbExp none b) (1 : ℝ)) b

private theorem jitter_factor (b : ℕ) (p : UnifiedSpace H R) :
    jitter dep p b = jitterScale dep b p * max 0 (p.2 (.devCbExp none b)) := by
  let q : UnifiedSpace H R := (p.1, Function.update p.2 (.devCbExp none b) (1 : ℝ))
  have ht : stamp dep q b = stamp dep p b := by
    refine captureAt_clockDev_only dep ((b+1)*B dep-1)
      (p₁ := q) (p₂ := p) (fun _ _ => rfl) ?_
    intro c hc
    exact Function.update_of_ne (by cases c <;> simp [isClockDevDynCoord] at hc ⊢) _ _
  change jitter dep p b = jitter dep q b * _
  unfold jitter
  rw [ht]
  simp only [devCbJitter, q, extractDyn, extractDynCoord, Function.update_self, id_eq,
    max_eq_right zero_le_one, mul_one]

private theorem jitter_integral (b : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (jitter dep p b) ∂unifiedMeasure) =
      ∫⁻ a, ∫⁻ z, f (a * max 0 z) ∂unitExp ∂unifiedMeasure.map (jitterScale dep b) := by
  let z := fun p : UnifiedSpace H R => (p.2 (.devCbExp none b) : ℝ)
  have hz : Measurable z := (measurable_pi_apply _).comp measurable_snd
  have ha : Measurable (jitterScale dep b) :=
    (measurable_captureQueue dep b).2.comp
      (measurable_fst.prodMk (measurable_update_left.comp measurable_snd))
  have hi : IndepFun (jitterScale dep b) z unifiedMeasure := by
    refine indepFun_unified_dynCoord (.devCbExp none b) ⟨0⟩ ha ?_
    intro θ ω ω' he
    have hup : Function.update ω (.devCbExp none b) (1 : ℝ) =
        Function.update ω' (.devCbExp none b) (1 : ℝ) := by
      funext i
      by_cases hi : i = .devCbExp none b
      · subst i; simp only [Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, he i hi]
    unfold jitterScale
    rw [hup]
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hz.aemeasurable).mp hi
  have hz' : unifiedMeasure.map z = unitExp :=
    (hasLaw_unified_dynCoord (H := H) (R := R) (.devCbExp none b)).map_eq
  rw [hz'] at hmap
  have hg : Measurable fun u : ℝ × ℝ => f (u.1 * max 0 u.2) := hf.comp (by fun_prop)
  rw [← lintegral_prod _ hg.aemeasurable, ← hmap, lintegral_map hg (ha.prodMk hz)]
  exact lintegral_congr fun p => congrArg f (jitter_factor dep b p)

private theorem expected_overruns (b : ℕ) :
    (∫⁻ p, overruns (gap dep) (jitter dep p b) ∂unifiedMeasure) ≤
      ENNReal.ofReal (fpDevCbJitterPow4Mean / gap dep ^ 4 * callbackMomentRatio) := by
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (z^4) := by fun_prop
  have hg := gap_pos dep
  have hv := fpDevCbJitterPow4Mean_nonneg
  rw [jitter_integral dep b (measurable_overruns _)]
  refine (lintegral_mono (fun a => overrun_moment a hg)).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← jitter_integral dep b hm]
  refine (mul_le_mul_left (fourth dep b) _).trans ?_
  rw [← ENNReal.ofReal_mul hv, ← mul_div_assoc, div_mul_eq_mul_div]

private theorem spill_rated : Rated dep (spill dep)
    (dep.rate * speed * (fpDevCbJitterPow4Mean / gap dep ^ 4) * callbackMomentRatio) := by
  have hm (b : ℕ) : Measurable (spill dep b) :=
    Measurable.ite (measurableSet_lt ((stamp_meas dep b).add_const _) (measurable_captureQueue dep b).1)
      measurable_const measurable_const
  have hj (b : ℕ) : Measurable fun p => overruns (gap dep) (jitter dep p b) :=
    (measurable_overruns _).comp (measurable_captureQueue dep b).2
  have hg := gap_pos dep
  have hv := fpDevCbJitterPow4Mean_nonneg
  have hr := dep.rate_pos
  have hrat := callbackMomentRatio_mem.1
  let v := ENNReal.ofReal (fpDevCbJitterPow4Mean / gap dep ^ 4 * callbackMomentRatio)
  have h (T : Time) : bill dep (spill dep) T ≤ v * frames dep T := by
    let N := blocks dep T
    have hb : (∫⁻ p, ∑ b ∈ range N, spill dep b p ∂unifiedMeasure) ≤ (N : ℝ≥0∞) * v := by
      refine (lintegral_mono fun p => fifo_overruns (stamp dep p) (jitter dep p)
        (gap dep) (stamp_step dep p) N).trans ?_
      rw [lintegral_finsetSum _ (fun i _ => hj i)]
      exact (sum_le_sum (fun b _ => expected_overruns dep b)).trans_eq (by
        rw [sum_const,card_range,nsmul_eq_mul])
    refine (mul_le_mul_right hb (B dep : ℝ≥0∞)).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul, mul_comm]
    exact mul_le_mul_right (Nat.cast_le.mpr (Nat.mul_div_le _ _)) _
  refine ⟨hm, by unfold speed; positivity, ?_⟩
  rw [mul_assoc (dep.rate * speed), mul_comm, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ ((longRun_const_mul_le (show v ≠ ⊤ from ENNReal.ofReal_ne_top) _).trans
    (mul_le_mul_right (captureRate_le dep) _))
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (h t) _)

omit [DecidableEq H] population support in
private theorem frame_bound (T : Time) (ht : 0 ≤ T) :
    (frames dep T : ℝ) ≤ dep.rate * speed * T + 1 :=
  (Nat.ceil_lt_add_one (by unfold speed; have := dep.rate_pos; positivity :
    0 ≤ dep.rate * speed * T)).le

omit [DecidableEq H] population support in
private theorem blocks_bound (T : Time) (ht : 0 ≤ T) :
    (blocks dep T : ℝ) ≤ dep.rate * speed * T + 1 :=
  (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (frame_bound dep T ht)

private def sample (s : ℝ) (p : UnifiedSpace H R) (b : ℕ) :=
  stamp dep p b + s

private def initial (s : ℝ) :=
  speed * ((1 + (B dep:ℝ)) / dep.rate) + s

private theorem sample_hi (s : ℝ) (p : UnifiedSpace H R)
    {T : Time} (hT : 0 ≤ T) (k : ℕ) (hk : k ≤ blocks dep T) :
    sample dep s p k ≤ Real.exp (2*maxClockLogRate) * T + initial dep s := by
  have hb : k * B dep ≤ frames dep T :=
    (Nat.mul_le_mul_right _ hk).trans (Nat.div_mul_le_self _ _)
  have hx : ((k:ℝ)+1)*B dep ≤ dep.rate * speed * T + 1 + B dep := by
    rw [add_mul, one_mul]
    have hy : (k:ℝ)*B dep ≤ (frames dep T : ℝ) := by exact_mod_cast hb
    exact add_le_add (hy.trans (frame_bound dep T hT)) le_rfl
  have hr := dep.rate_pos
  have he : 0 ≤ speed := (Real.exp_pos _).le
  refine (add_le_add (stamp_bounds dep p k).2 (le_refl s)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hx hr.le) he) (le_refl s)).trans_eq ?_
  unfold initial speed
  rw [two_mul, Real.exp_add]
  field_simp
  ring

private theorem sample_step (s : ℝ) (p : UnifiedSpace H R) (b : ℕ) :
    sample dep s p b + gap dep ≤ sample dep s p (b+1) := by
  unfold sample
  rw [add_right_comm]
  exact add_le_add (stamp_step dep p b) le_rfl

def busy (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if 0 < backlog (X p) (clipped dep p b + s) then 1 else 0

private def atCapture (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (T : Time) :=
  ∫⁻ p, (((range (blocks dep T)).filter fun b =>
    0 < backlog (X p) (sample dep s p b)).card : ℝ≥0∞) ∂unifiedMeasure

private def jumpsAt (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (T : Time) :=
  ∫⁻ p, (((range (blocks dep T)).filter fun b =>
    X p (sample dep s p b) < X p (sample dep s p (b+1))).card : ℝ≥0∞) ∂unifiedMeasure

section Grid
omit population support

/-- Disjoint index intervals with strict net growth each contain a
distinct grid increment. Equal rounded endpoints are harmless. -/
private theorem count_grid (Y : ℕ → ℝ) (g : ℕ → ℕ) (hg : Monotone g) {M N : ℕ}
    (hN : g M ≤ N) (S : Finset ℕ) (hs : S ⊆ range M)
    (h : ∀ b ∈ S, Y (g b) < Y (g (b+1))) :
    S.card ≤ ((range N).filter fun k => Y k < Y (k+1)).card := by
  have step (b : ℕ) (hb : b ∈ S) :
      ∃ k, g b ≤ k ∧ k < g (b+1) ∧ Y k < Y (k+1) := by
    by_contra! hn
    have aux (k : ℕ) (lo : g b ≤ k) (hi : k ≤ g (b+1)) : Y k ≤ Y (g b) := by
      induction k, lo using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (hn k hk hi).trans (ih (Nat.le_of_succ_le hi))
    exact (h b hb).not_ge (aux _ (hg (Nat.le_succ b)) le_rfl)
  choose! f hf using step
  have ordered {b c : ℕ} (hb : b ∈ S) (hc : c ∈ S) (lt : b < c) : f b < f c :=
    (hf b hb).2.1.trans_le ((hg (show b+1 ≤ c from lt)).trans (hf c hc).1)
  refine card_le_card_of_injOn f (fun b hb => ?_) fun b hb c hc he => ?_
  · have hlim : b+1 ≤ M := mem_range.mp (hs hb)
    exact mem_filter.mpr ⟨mem_range.mpr ((hf b hb).2.1.trans_le
      ((hg hlim).trans hN)), (hf b hb).2.2⟩
  · exact le_antisymm (le_of_not_gt fun h => (ordered hc hb h).ne he.symm)
      (le_of_not_gt fun h => (ordered hb hc h).ne he)

private def mesh (u : ℝ) (n : ℕ) := u / ((n+1 : ℕ) : ℝ)
private def slot (u : ℝ) (n : ℕ) (x : ℝ) := ⌈x / mesh u n⌉₊
private def tick (u : ℝ) (n k : ℕ) := (k : ℝ) * mesh u n

private theorem mesh_pos {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < mesh u n := by
  unfold mesh
  positivity

private theorem tick_ge {u : ℝ} (hu : 0 < u) (x : ℝ) (n : ℕ) :
    x ≤ tick u n (slot u n x) :=
  (div_le_iff₀ (mesh_pos hu n)).mp (Nat.le_ceil _)

private theorem tick_limit {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    Tendsto (fun n => tick u n (slot u n x)) atTop (𝓝[Set.Ici x] x) := by
  have hm : Tendsto (mesh u) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat u).comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun n => x + mesh u n) atTop (𝓝 x) := by
    simpa only [add_zero] using hm.const_add x
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hi (tick_ge hu x) ?_, Eventually.of_forall (tick_ge hu x)⟩
  intro n
  have hp := mesh_pos hu n
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hx hp.le)) hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
  exact h.le

/-- A finite family of strict increases survives all sufficiently fine
right roundings. The required precision can depend on the whole path. -/
private theorem jumps_eventually (X : ℝ → ℝ) (hm : Monotone X)
    (hr : ∀ x, ContinuousWithinAt X (Set.Ici x) x)
    (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0) {u : ℝ} (hu : 0 < u)
    {M : ℕ} (hM : t M ≤ u) :
    ∀ᶠ n in atTop, ((range M).filter fun b => X (t b) < X (t (b+1))).card ≤
      ((range (n+1)).filter fun k => X (tick u n k) < X (tick u n (k+1))).card := by
  let S := (range M).filter fun b => X (t b) < X (t (b+1))
  have hev : ∀ᶠ n in atTop, ∀ b ∈ S,
      X (tick u n (slot u n (t b))) < X (tick u n (slot u n (t (b+1)))) := by
    refine (eventually_all_finset S).mpr fun b hb => ?_
    have h := (hr (t b)).tendsto.comp (tick_limit hu (h0.trans (ht (Nat.zero_le b))))
    filter_upwards [h.eventually (Iio_mem_nhds (mem_filter.mp hb).2)] with n hn
    exact lt_of_lt_of_le hn (hm (tick_ge hu _ n))
  filter_upwards [hev] with n hn
  have hg : Monotone (fun b => slot u n (t b)) := fun _ _ h =>
    Nat.ceil_mono (div_le_div_of_nonneg_right (ht h) (mesh_pos hu n).le)
  refine count_grid (fun k => X (tick u n k)) _ hg ?_ S (filter_subset _ _) hn
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (mesh_pos hu n), mesh, mul_div_cancel₀ _ (by positivity : ((n+1:ℕ) : ℝ) ≠ 0)]
  exact hM

end Grid

/-- Integrate on deterministic grids first. Fatou permits each path
to need a different resolution, with no independence of clock and work. -/
private theorem jump_grid (X : UnifiedSpace H R → Time → ℝ)
    (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s j : ℝ} (hs : 0 ≤ s)
    (hinc : ∀ u v : Time, u ≤ v →
      unifiedMeasure {p | X p u < X p v} ≤ ENNReal.ofReal (j * (v-u)))
    (T : Time) {u : ℝ} (hu : 0 < u)
    (hk : ∀ p, sample dep s p (blocks dep T) ≤ u) :
    jumpsAt dep X s T ≤ ENNReal.ofReal (j * u) := by
  let event := fun n k : ℕ => {p | X p (tick u n k) < X p (tick u n (k+1))}
  let fee := fun n k : ℕ => (event n k).indicator (fun _ => (1 : ℝ≥0∞))
  let count := fun n p => ∑ k ∈ range (n+1), fee n k p
  have hmeas (t : Time) : Measurable fun p => X p t := (measurable_pi_apply t).comp hx.path
  have hset (n k : ℕ) : MeasurableSet (event n k) := measurableSet_lt (hmeas _) (hmeas _)
  have hfee (n k : ℕ) : Measurable (fee n k) := measurable_const.indicator (hset n k)
  have hc (n : ℕ) : Measurable (count n) := Finset.measurable_sum _ fun k _ => hfee n k
  have hint (n : ℕ) : (∫⁻ p, count n p ∂unifiedMeasure) ≤ ENNReal.ofReal (j*u) := by
    have hterm (k : ℕ) : (∫⁻ p, fee n k p ∂unifiedMeasure) ≤ ENNReal.ofReal (j * mesh u n) := by
      unfold fee
      rw [lintegral_indicator_const (hset n k), one_mul]
      have he : tick u n (k+1) - tick u n k = mesh u n := by unfold tick; push_cast; ring
      have hle := sub_nonneg.mp ((mesh_pos hu n).le.trans he.ge)
      exact (hinc _ _ hle).trans_eq (by rw [he])
    unfold count
    rw [lintegral_finsetSum _ (fun k _ => hfee n k)]
    refine (sum_le_sum fun k _ => hterm k).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_left_comm, mesh,
      mul_div_cancel₀ _ (by positivity : ((n+1:ℕ) : ℝ) ≠ 0)]
  refine le_trans ?_ ((lintegral_liminf_le (u := atTop) hc).trans
    (liminf_le_of_le (by isBoundedDefault) fun _ h => let ⟨n,hn⟩ := h.exists; hn.trans (hint n)))
  refine lintegral_mono fun p => le_liminf_of_le (by isBoundedDefault) ?_
  have hm' : Monotone (sample dep s p) := monotone_nat_of_le_succ fun b =>
    (le_add_of_nonneg_right (gap_pos dep).le).trans (sample_step dep s p b)
  filter_upwards [jumps_eventually _ (hm p) (hx.right p) _ hm'
    (add_nonneg (stamp_bounds dep p 0).1 hs) hu (hk p)] with n hn
  have he : count n p = (((range (n+1)).filter fun k =>
      X p (tick u n k) < X p (tick u n (k+1))).card : ℝ≥0∞) := by
    simp only [count,fee,Set.indicator,event,Set.mem_ofPred_eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  exact Nat.cast_le.mpr hn

private theorem jump_bound (X : UnifiedSpace H R → Time → ℝ)
    (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s j : ℝ} (hs : 0 ≤ s)
    (hinc : ∀ u v : Time, u ≤ v →
      unifiedMeasure {p | X p u < X p v} ≤ ENNReal.ofReal (j * (v-u))) :
    longRun (jumpsAt dep X s) ≤ ENNReal.ofReal (Real.exp (2*maxClockLogRate) * j) := by
  have hr := dep.rate_pos
  let a := Real.exp (2*maxClockLogRate)
  have ha : 0 < a := Real.exp_pos _
  have hi : 0 ≤ initial dep s := by unfold initial speed; positivity
  refine le_trans ?_ (longRun_ofReal_linear_add_const_le (a*j) (j * initial dep s))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  refine ENNReal.div_le_div_right (le_trans (jump_grid dep X hm hx hs hinc T
    (show 0 < a*T + initial dep s by positivity) (fun p => sample_hi dep s p hT.le _ le_rfl)) ?_) _
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private def opening (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (p : UnifiedSpace H R) :=
  ENNReal.ofReal (backlog (X p) (sample dep s p 0) / gap dep)

private def transient (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (T : Time) :=
  ∫⁻ p, min (ENNReal.ofReal ((dep.rate * speed + 1)*T)) (opening dep X s p) ∂unifiedMeasure

private theorem opening_meas (X : UnifiedSpace H R → Time → ℝ) (hx : WorkMeasurable X) (s : ℝ) :
    Measurable (opening dep X s) :=
  ((hx.busy ((stamp_meas dep 0).add_const s)).div_const _).ennreal_ofReal

/-- Use the actual jump count in the discrete backlog inequality. Only
the work term is enlarged to the full deterministic time interval. -/
private theorem capture_prefix (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s l : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l)
    (hinc : ∀ u : Time, 0 ≤ u →
      (∫⁻ p, ENNReal.ofReal (X p u - X p 0) ∂unifiedMeasure) ≤ ENNReal.ofReal (l * u))
    (T : Time) (hT : 1 ≤ T) :
    atCapture dep X s T ≤ transient dep X s T +
      ENNReal.ofReal (l * (Real.exp (2*maxClockLogRate) * T + initial dep s) / gap dep + 1) +
      jumpsAt dep X s T := by
  let u := Real.exp (2*maxClockLogRate) * T + initial dep s
  let c := dep.rate * speed + 1
  have hr := dep.rate_pos
  have hg := gap_pos dep
  have ht0 : 0 ≤ T := zero_le_one.trans hT
  have hu : 0 ≤ u := by unfold u initial speed; positivity
  let f := fun p => min (ENNReal.ofReal (c*T)) (opening dep X s p)
  let w := fun p => ENNReal.ofReal ((gap dep)⁻¹) * ENNReal.ofReal (X p u - X p 0)
  let j := fun p => (((range (blocks dep T)).filter fun b =>
    X p (sample dep s p b) < X p (sample dep s p (b+1))).card : ℝ≥0∞)
  have mf : Measurable f := measurable_const.min (opening_meas dep X hx s)
  have mx (v : Time) : Measurable fun p => X p v := (measurable_pi_apply v).comp hx.path
  have mw : Measurable w := measurable_const.mul ((mx u).sub (mx 0)).ennreal_ofReal
  have hc : (blocks dep T : ℝ) ≤ c*T := by
    unfold c
    rw [add_mul, one_mul]
    exact (blocks_bound dep T ht0).trans (add_le_add le_rfl hT)
  have hp : atCapture dep X s T ≤ ∫⁻ p, f p + w p + 1 + j p ∂unifiedMeasure := by
    refine lintegral_mono fun p => ?_
    have hlo : 0 ≤ sample dep s p 0 := add_nonneg (stamp_bounds dep p 0).1 hs
    have hhi : sample dep s p (blocks dep T) ≤ u := sample_hi dep s p ht0 _ le_rfl
    have h := (discrete_backlog_pos_card_le (ht p) (hm p) hg (sample_step dep s p)
      (blocks dep T)).trans (add_le_add (add_le_add (add_le_add (min_le_min hc le_rfl)
        (div_le_div_of_nonneg_right (sub_le_sub (hm p hhi) (hm p hlo)) hg.le)) le_rfl) le_rfl)
    rw [← ENNReal.ofReal_natCast]
    refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans (add_le_add
      (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans_eq ?_) ?_)) ?_))
    · rw [ENNReal.ofReal_min, div_eq_inv_mul (X p u - _),
        ENNReal.ofReal_mul (inv_nonneg.mpr hg.le)]
      rfl
    · exact ENNReal.ofReal_one.le
    · exact (ENNReal.ofReal_natCast _).le
  have mfw : Measurable (fun p => f p + w p) := mf.add mw
  have mf1 : Measurable (fun p => f p + w p + 1) := mfw.add measurable_const
  rw [lintegral_add_left mf1, lintegral_add_left mfw,
    lintegral_add_left mf, lintegral_const, measure_univ, mul_one] at hp
  have hw : (∫⁻ p, w p ∂unifiedMeasure) ≤ ENNReal.ofReal (l*u / gap dep) := by
    unfold w
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hg.le)]
    exact mul_le_mul_right (hinc u hu) _
  rw [ENNReal.ofReal_add (show 0 ≤ l * u / gap dep by positivity) zero_le_one,
    ENNReal.ofReal_one, ← add_assoc]
  exact hp.trans (add_le_add (add_le_add (add_le_add le_rfl hw) le_rfl) le_rfl)

private theorem capture_bound (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s l j : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hj0 : 0 ≤ j)
    (hinc : ∀ u : Time, 0 ≤ u →
      (∫⁻ p, ENNReal.ofReal (X p u - X p 0) ∂unifiedMeasure) ≤ ENNReal.ofReal (l * u))
    (hj : longRun (jumpsAt dep X s) ≤ ENNReal.ofReal (Real.exp (2*maxClockLogRate) * j)) :
    longRun (atCapture dep X s) ≤ ENNReal.ofReal (Real.exp (2*maxClockLogRate) * (l / gap dep + j)) := by
  let a := Real.exp (2*maxClockLogRate)
  let work := fun T => ENNReal.ofReal (l * (a * T + initial dep s) / gap dep + 1)
  have hc : longRun (transient dep X s) = 0 := by
    have hr := dep.rate_pos
    exact longRun_min_linear_finite_eq_zero (P := unifiedMeasure)
      (opening_meas dep X hx s) (fun _ => ENNReal.ofReal_ne_top) (by unfold speed; positivity)
  have hw : longRun work ≤ ENNReal.ofReal (a * (l / gap dep)) := by
    have he : work = fun T => ENNReal.ofReal (a * (l / gap dep) * T + (l * initial dep s / gap dep + 1)) := by
      funext T; unfold work; congr 1; ring
    rw [he]
    exact longRun_ofReal_linear_add_const_le _ _
  refine le_trans ?_ ((longRun_add_le (fun t => transient dep X s t + work t)
    (jumpsAt dep X s)).trans ((add_le_add
      ((longRun_add_le _ _).trans (add_le_add hc.le hw)) hj).trans_eq ?_))
  · refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact ENNReal.div_le_div_right (capture_prefix dep X ht hm hx hs hl hinc T hT) _
  · have := gap_pos dep
    rw [zero_add, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]

/-- A busy callback no later than the next capture needs either backlog
at this capture or a new increment before the next one. No independence
between the callback and the queue is required. -/
private theorem busy_le (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    (s : ℝ) (T : Time) :
    bill dep (busy dep X s) T ≤ (B dep : ℝ≥0∞) * (atCapture dep X s T + jumpsAt dep X s T) := by
  let t := sample dep s
  let f := fun p b => if 0 < backlog (X p) (t p b) then (1:ℝ≥0∞) else 0
  let g := fun p b => if X p (t p b) < X p (t p (b+1)) then (1:ℝ≥0∞) else 0
  have hf : Measurable fun p => ∑ b ∈ range (blocks dep T), f p b :=
    Finset.measurable_sum _ fun b _ => Measurable.ite
      (measurableSet_lt measurable_const (hx.busy ((stamp_meas dep b).add_const s)))
      measurable_const measurable_const
  have he (p : UnifiedSpace H R) (b : ℕ) : busy dep X s b p ≤ f p b + g p b := by
    unfold busy f g
    split
    case isFalse => exact zero_le
    next h =>
      by_cases h₁ : 0 < backlog (X p) (t p b)
      · rw [ite_eq_left h₁]; exact le_self_add
      by_cases h₂ : X p (t p b) < X p (t p (b+1))
      · rw [ite_eq_left h₂]; exact le_add_self
      have hlo : t p b ≤ clipped dep p b + s := add_le_add
        (le_min (pre_ge dep p b) (le_add_of_nonneg_right (gap_pos dep).le)) le_rfl
      have hhi : clipped dep p b + s ≤ t p (b+1) :=
        add_le_add ((min_le_right _ _).trans (stamp_step dep p b)) le_rfl
      have hi := (hm p hhi).trans (not_lt.mp h₂)
      have hx' := backlog_step_le (ht p) (hm p) hlo
      rw [max_eq_left (sub_nonpos.mpr ((not_lt.mp h₁).trans (sub_nonneg.mpr hlo)))] at hx'
      exact (h.not_ge (hx'.trans (by rw [zero_add]; exact sub_nonpos.mpr hi))).elim
  have h : (∫⁻ p, ∑ b ∈ range (blocks dep T), busy dep X s b p ∂unifiedMeasure) ≤
      (∫⁻ p, ∑ b ∈ range (blocks dep T), f p b ∂unifiedMeasure) +
      ∫⁻ p, ∑ b ∈ range (blocks dep T), g p b ∂unifiedMeasure := by
    rw [← lintegral_add_left hf]
    refine lintegral_mono fun p => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun b _ => he p b
  refine mul_le_mul_right (h.trans_eq ?_) _
  simp only [f,g,t,atCapture,jumpsAt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- The capture clock pays once for work. Both the initial busy count
and the additional increments use a single charge per change. -/
def queueRate (l j : ℝ) := (B dep:ℝ) * Real.exp (2*maxClockLogRate) *
    (l / gap dep + 2*j)

private theorem busy_rated (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s l j : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hj : 0 ≤ j)
    (hinc : ∀ u v : Time, u ≤ v →
      (∫⁻ p, ENNReal.ofReal (X p v - X p u) ∂unifiedMeasure ≤ ENNReal.ofReal (l * (v-u))) ∧
      unifiedMeasure {p | X p u < X p v} ≤ ENNReal.ofReal (j * (v-u))) :
    Rated dep (busy dep X s) (queueRate dep l j) := by
  have hg := gap_pos dep
  have hb : ∀ b, Measurable (busy dep X s b) := by
    intro b
    have hc : Measurable (fun p => clipped dep p b) :=
      (measurable_captureQueue dep b).1.min ((stamp_meas dep b).add_const _)
    exact Measurable.ite (measurableSet_lt measurable_const (hx.busy (hc.add_const s)))
      measurable_const measurable_const
  have h := busy_le dep X ht hm hx s
  have hjump := jump_bound dep X hm hx hs fun u v huv => (hinc u v huv).2
  have hc := capture_bound dep X ht hm hx hs hl hj
    (fun u hu => by simpa only [sub_zero] using (hinc 0 u hu).1) hjump
  refine ⟨hb,by unfold queueRate; positivity,?_⟩
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (h t) _)) ?_
  refine (longRun_const_mul_le (ENNReal.natCast_ne_top _) _).trans
    ((mul_le_mul_right ((longRun_add_le (atCapture dep X s) (jumpsAt dep X s)).trans
      (add_le_add hc hjump)) _).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  unfold queueRate
  ring

abbrev hostQ (p : UnifiedSpace H R) :=
  hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender
abbrev linkQ (p : UnifiedSpace H R) :=
  linkPaused (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
abbrev outageQ (p : UnifiedSpace H R) :=
  outage (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
abbrev mediumQ (p : UnifiedSpace H R) :=
  mediumStorm (extractHyper p.1) (extractDyn p.2) dep.sender
abbrev channelQ (p : UnifiedSpace H R) :=
  channelStorm (extractHyper p.1) (extractDyn p.2)

def allowance (b : ℕ) (p : UnifiedSpace H R) :=
  busy dep (hostQ dep) 0 b p + busy dep (linkQ dep r) 0 b p +
    busy dep (outageQ dep r) 0 b p + busy dep (mediumQ dep) 0 b p +
    busy dep channelQ 0 b p + spill dep b p

/-- Exposure in frames per second. The rate for the delayed capture
callbacks is independent of the factor on the five network queues. -/
def perRemoteAt (a : ℝ) :=
  let z := disruptionRatesAt a dep.rate (B dep)
  z.1 + z.2.1 + z.2.2

def perRemote :=
  let z := disruptionRates dep.rate (B dep)
  z.1 + z.2.1 + z.2.2

omit [DecidableEq H] support in
theorem perRemoteAt_eq (a : ℝ) :
    perRemoteAt dep a = a * queueRate dep load jumps +
      dep.rate * speed * (fpDevCbJitterPow4Mean / (gap dep)^4) * callbackMomentRatio := by
  unfold perRemoteAt disruptionRatesAt callbackMomentRate
  rw [disruptionMoments_real, maxClockLogRateK_eq]
  have h (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl
  have two : (sQ 2 1 : ℝ) = 2 := (h 2 1).trans (by norm_num)
  simp only [two]
  let scale := (B dep:ℝ) * Real.exp (2 * maxClockLogRate)
  change a * (scale * (load / gap dep)) + a * (scale * (2*jumps)) +
    dep.rate * speed * (fpDevCbJitterPow4Mean / (gap dep * gap dep * (gap dep * gap dep))) * callbackMomentRatio = _
  rw [← mul_add, ← mul_add, show gap dep * gap dep * (gap dep * gap dep) = (gap dep)^4 by ring]
  rfl

omit [DecidableEq H] support in
theorem perRemote_eq :
    perRemote dep = ratio * queueRate dep load jumps +
      dep.rate * speed * (fpDevCbJitterPow4Mean / (gap dep)^4) * callbackMomentRatio := by
  change perRemoteAt dep queueModulationRatio = _
  rw [queueModulationRatio_real, perRemoteAt_eq]

/-- Exposure to one host pause queue at a fixed offset from the
clipped callback. No independence between the queue and callback. -/
def hostRate := queueRate dep (ratio * fpHostPausedLoad) (ratio * fpHostPausedRate)

abbrev atHost (i : H) (p : UnifiedSpace H R) :=
  hostPaused (extractHyper p.1) (extractDyn p.2) i

private theorem host_rated (i : H) {s : ℝ} (hs : 0 ≤ s) :
    Rated dep (busy dep (atHost i) s) (hostRate dep) :=
  busy_rated dep (atHost i) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_hostPaused i) hs
    (mul_nonneg ratio_mem.1.le fpHostPausedLoad_nonneg)
    (mul_nonneg ratio_mem.1.le fpHostPausedRate_nonneg)
    (fun _ _ => unified_hostPaused_inc_and_jump_le_modulated i)

/-- A cutoff is a fixed translate of the capture stamp. Unlike a
clipped callback this sample cannot move across another work arrival. -/
def receiverBusy (s : ℝ) (b : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if 0 < backlog (atHost (dep.host r) p) (stamp dep p b + gap dep + s) then 1 else 0

def receiverRate := (B dep:ℝ) * Real.exp (2*maxClockLogRate) *
  (ratio * fpHostPausedLoad / gap dep + ratio * fpHostPausedRate)

private theorem receiver_rated {s : ℝ} (hs : 0 ≤ s) :
    Rated dep (receiverBusy dep r s) (receiverRate dep) := by
  let X := atHost (dep.host r) (R := R)
  have hx : WorkMeasurable X := workMeasurable_hostPaused _
  have hm : ∀ p, Monotone (X p) := fun _ => switchedCox_monotone ..
  have htime := add_nonneg (gap_pos dep).le hs
  have hl := mul_nonneg ratio_mem.1.le fpHostPausedLoad_nonneg
  have hj := mul_nonneg ratio_mem.1.le fpHostPausedRate_nonneg
  have hg := gap_pos dep
  have hjump := jump_bound dep X hm hx htime fun u v huv =>
    (unified_hostPaused_inc_and_jump_le_modulated (dep.host r) huv).2
  have hc := capture_bound dep X (fun _ => switchedCox_tame ..) hm hx htime hl hj
    (fun u hu => by simpa only [sub_zero] using
      (unified_hostPaused_inc_and_jump_le_modulated (R := R) (dep.host r) hu).1) hjump
  refine ⟨fun b => Measurable.ite (measurableSet_lt measurable_const
    (hx.busy (((stamp_meas dep b).add_const _).add_const _))) measurable_const measurable_const,
    mul_nonneg (by positivity) (add_nonneg (div_nonneg hl hg.le) hj),?_⟩
  have he : bill dep (receiverBusy dep r s) =
      fun T => (B dep : ℝ≥0∞) * atCapture dep X (gap dep + s) T := by
    funext T
    simp only [bill,receiverBusy,atCapture,sample,X,add_assoc,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he]
  refine (longRun_const_mul_le (ENNReal.natCast_ne_top _) _).trans
    ((mul_le_mul_right hc _).trans_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),receiverRate,mul_assoc]

/-- MAC blocking affects time to delivery, even for packets that
cannot be dropped. Count only remote links. -/
def stall (b : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    busy dep (fun q => macHolPaused (extractHyper q.1) (extractDyn q.2)
      dep.sender (dep.host r)) 0 b p

def stallCap := if dep.host r = dep.sender then 0 else queueRate dep fpStallLoad fpStallRate

private theorem stall_rated : Rated dep (stall dep r) (stallCap dep r) := by
  unfold stall stallCap
  by_cases he : dep.host r = dep.sender
  · simp only [ite_eq_left he]
    refine ⟨fun _ => measurable_const,le_rfl,?_⟩
    simp [bill,longRun]
  simp only [ite_eq_right he]
  exact busy_rated dep _ (fun _ => switchedCox_tame ..) (fun _ => switchedCox_monotone ..)
    (workMeasurable_macHolPaused dep.sender (dep.host r)) le_rfl
    fpStallLoad_nonneg fpStallRate_nonneg
    (fun _ _ => unified_macHolPaused_inc_and_jump_le dep.sender (dep.host r))

theorem measurable_stall (b : ℕ) : Measurable (stall dep r b) := (stall_rated dep r).meas b

theorem stall_rate : longRun (bill dep (stall dep r)) ≤ ENNReal.ofReal (stallCap dep r) :=
  (stall_rated dep r).bound

/-- Pay for the sender at release and the destination at the cutoff.
The latter covers every arrival up to that cutoff by FIFO order. -/
def hostGuard (s : ℝ) (b : ℕ) (p : UnifiedSpace H R) :=
  spill dep b p + busy dep (hostQ dep) 0 b p + receiverBusy dep r s b p

def guardRate :=
  dep.rate * speed * (fpDevCbJitterPow4Mean / gap dep ^ 4) * callbackMomentRatio +
    hostRate dep + receiverRate dep

private theorem guard_rated {s : ℝ} (hs : 0 ≤ s) : Rated dep (hostGuard dep r s) (guardRate dep) :=
  Rated.add dep (Rated.add dep (spill_rated dep) (host_rated dep dep.sender le_rfl))
    (receiver_rated dep r hs)

theorem measurable_hostGuard {s : ℝ} (hs : 0 ≤ s) (b : ℕ) :
    Measurable (hostGuard dep r s b) := (guard_rated dep r hs).meas b

theorem hostGuard_rate {s : ℝ} (hs : 0 ≤ s) :
    longRun (bill dep (hostGuard dep r s)) ≤ ENNReal.ofReal (guardRate dep) :=
  (guard_rated dep r hs).bound

/-- The receiver processes all arrivals through the cutoff. Early
handovers can use the entire remaining interval for transport. -/
theorem hostGuard_clear {s : ℝ} {b : ℕ} {p : UnifiedSpace H R}
    (h : hostGuard dep r s b p < 1) :
    let u := (unifiedWorld dep p).source.handed b
    u ≤ stamp dep p b + gap dep ∧
    ∀ t, t ≤ stamp dep p b + gap dep + s →
      Processes.handledAt (atHost (dep.host r) p) t ≤ stamp dep p b + gap dep + s := by
  intro u
  have hp : pre dep p b ≤ stamp dep p b + gap dep := by
    by_contra! ha
    exact h.not_ge ((show 1 ≤ spill dep b p by simp [spill,ha]).trans
      (le_self_add.trans le_self_add))
  have he : clipped dep p b = pre dep p b := min_eq_left hp
  have hu : u ≤ pre dep p b := by
    apply add_le_of_nonpos_right
    refine le_of_not_gt fun hb => h.not_ge ?_
    change 0 < backlog (hostQ dep p) (pre dep p b) at hb
    have hq : 1 ≤ busy dep (hostQ dep) 0 b p := by rw [busy,he,add_zero,ite_eq_left hb]
    exact hq.trans (le_add_self.trans le_self_add)
  refine ⟨hu.trans hp,fun t ht => ?_⟩
  refine (Processes.handledAt_mono (switchedCox_tame ..)
    (switchedCox_monotone ..) ht).trans (add_le_of_nonpos_right ?_)
  refine le_of_not_gt fun hb => h.not_ge ?_
  change 0 < backlog (atHost (dep.host r) p) (stamp dep p b + gap dep + s) at hb
  exact (show 1 ≤ receiverBusy dep r s b p by rw [receiverBusy,ite_eq_left hb]).trans le_add_self

private theorem allowance_rated : Rated dep (allowance dep r) (perRemote dep) := by
  have h := host_rated dep dep.sender le_rfl
  have l := busy_rated dep (linkQ dep r) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_linkPaused dep.sender (dep.host r))
    (s := 0) le_rfl
    (mul_nonneg ratio_mem.1.le fpLinkPausedLoad_nonneg)
    (mul_nonneg ratio_mem.1.le fpLinkPausedRate_nonneg)
    (fun _ _ => unified_linkPaused_inc_and_jump_le_modulated dep.sender (dep.host r))
  have o := busy_rated dep (outageQ dep r) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_outage dep.sender (dep.host r))
    (s := 0) le_rfl
    (mul_nonneg ratio_mem.1.le fpOutageLoad_nonneg)
    (mul_nonneg ratio_mem.1.le fpOutageRate_nonneg)
    (fun _ _ => unified_outage_inc_and_jump_le_modulated dep.sender (dep.host r))
  have m := busy_rated dep (mediumQ dep) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_mediumStorm dep.sender)
    (s := 0) le_rfl
    (mul_nonneg ratio_mem.1.le fpMediumStormLoad_nonneg)
    (mul_nonneg ratio_mem.1.le fpMediumStormRate_nonneg)
    (fun _ _ => unified_mediumStorm_inc_and_jump_le_modulated dep.sender)
  have c := busy_rated dep channelQ (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) workMeasurable_channelStorm
    (s := 0) le_rfl
    (mul_nonneg ratio_mem.1.le fpChannelStormLoad_nonneg)
    (mul_nonneg ratio_mem.1.le fpChannelStormRate_nonneg)
    (fun _ _ => unified_channelStorm_inc_and_jump_le_modulated)
  rw [perRemote_eq]
  have hsum := Rated.add dep (Rated.add dep (Rated.add dep (Rated.add dep h l) o) m) c
  refine Rated.add dep ?_ (spill_rated dep)
  convert hsum using 1
  unfold hostRate queueRate load jumps
  ring

/-- Queue exposure through handover and the receiver deadline. For a
remote, the wire allowance includes the sender and the FIFO already. -/
def deadlineQueues (s : ℝ) (b : ℕ) (p : UnifiedSpace H R) :=
  if dep.host r = dep.sender then hostGuard dep r s b p
  else allowance dep r b p + receiverBusy dep r s b p

def deadlineQueueRate :=
  if dep.host r = dep.sender then guardRate dep else perRemote dep + receiverRate dep

private theorem deadline_rated {s : ℝ} (hs : 0 ≤ s) :
    Rated dep (deadlineQueues dep r s) (deadlineQueueRate dep r) := by
  unfold deadlineQueues deadlineQueueRate
  by_cases he : dep.host r = dep.sender
  · simp only [ite_eq_left he]
    exact guard_rated dep r hs
  simp only [ite_eq_right he]
  exact Rated.add dep (allowance_rated dep r) (receiver_rated dep r hs)

theorem measurable_deadlineQueues {s : ℝ} (hs : 0 ≤ s) (b : ℕ) :
    Measurable (deadlineQueues dep r s b) := (deadline_rated dep r hs).meas b

theorem deadlineQueues_rate {s : ℝ} (hs : 0 ≤ s) :
    longRun (bill dep (deadlineQueues dep r s)) ≤ ENNReal.ofReal (deadlineQueueRate dep r) :=
  (deadline_rated dep r hs).bound

theorem hostGuard_le_deadlineQueues (s : ℝ) (b : ℕ) (p : UnifiedSpace H R) :
    hostGuard dep r s b p ≤ deadlineQueues dep r s b p := by
  unfold deadlineQueues
  split
  · exact le_rfl
  refine add_le_add ?_ le_rfl
  rw [add_comm]
  exact add_le_add (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))) le_rfl

/-- Select blocks outside the wire queue charge. This weight cannot
depend on the selected packet's independent retry and drop draws. -/
def clearWire (b : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if allowance dep r b p < 1 then 1 else 0

theorem measurable_clearWire (b : ℕ) : Measurable (clearWire dep r b) :=
  Measurable.ite (measurableSet_lt ((allowance_rated dep r).meas b) measurable_const)
    measurable_const measurable_const

private theorem allowance_unchanged (b q : ℕ) (θ : HyperSpace H R) {ω ω' : DynSpace H R}
    (he : ∀ d, ¬ isLinkPktCoordGe dep.sender (dep.host r) q d → ω d = ω' d) :
    allowance dep r b (θ,ω) = allowance dep r b (θ,ω') := by
  have hs := (unifiedWorld_eq_off_pktGe dep θ dep.sender (dep.host r) q he).2.1
  have hc : captureAt (extractHyper θ) (extractDyn ω) dep =
      captureAt (extractHyper θ) (extractDyn ω') dep := congrArg (·.capture) hs
  have h (d : DynCoord H R) (hd : ¬ isLinkPktCoordGe dep.sender (dep.host r) q d) :
      extractDyn ω d = extractDyn ω' d := by unfold extractDyn; rw [he d hd]
  have hp : pre dep (θ,ω) b = pre dep (θ,ω') b := by
    simp only [pre,capturePrePause,hc]
    simp only [devCbJitter,h (.devCbExp none _) id]
  have ht : stamp dep (θ,ω) b = stamp dep (θ,ω') b := by rw [stamp,stamp,hs]
  have hl : clipped dep (θ,ω) b = clipped dep (θ,ω') b := by rw [clipped,clipped,hp,ht]
  simp only [allowance,busy,spill,hl,hp,ht,hostQ,linkQ,outageQ,mediumQ,channelQ,
    hostPaused,linkPaused,outage,mediumStorm,channelStorm,
    h (.hostPauseCells _ _ _) id,h (.linkPauseCells _ _ _ _) id,
    h (.outageCells _ _ _ _) id,h (.hostStormCells _ _ _) id,h (.chStormCells _ _) id]
  rfl

theorem clearWire_fixed (b : ℕ) : Erasure.Fixed dep r (clearWire dep r b) := by
  intro p q u v
  unfold clearWire
  have he := redraw_off p dep.sender (dep.host r) q u v le_rfl
  rw [show allowance dep r b p = allowance dep r b
    (redrawPacket p dep.sender (dep.host r) q u v) from allowance_unchanged dep r b q p.1 he]

/-- Expected number of frames charged to a busy queue at a clipped
capture callback or to callback spill. Each block may pay for more
than one source. This covers all blocks before testing admission. -/
def expectedAllowance (T : Time) := bill dep (allowance dep r) T

/-- Full-prior long-run rate of the five queue and callback charges,
in frames per second for one destination. -/
theorem longRun_allowance_le :
    longRun (expectedAllowance dep r) ≤ ENNReal.ofReal (perRemote dep) :=
  (allowance_rated dep r).bound

private theorem disruption_unit (p : UnifiedSpace H R) (b : ℕ) :
    ENNReal.ofReal (packet dep r b p).disruption ≤ 1 := by
  let x := packet dep r b p
  have hd : x.drop ∈ Set.Icc (0:ℝ) 1 := (inputs_valid dep p dep.sender (dep.host r) _).2
  have hc := support.fractions population.failureCap (by simp [WorldPrior.fractions])
  have hq : 0 ≤ x.quietMac := pow_nonneg (mul_nonneg hc.1.le (sigmoid_pos _).le) _
  have hquiet : 0 ≤ x.quietMac + (1-x.quietMac)*x.drop := by
    linarith only [hd.1,mul_nonneg hq (sub_nonneg.mpr hd.2)]
  have hr : x.risk ≤ 1 := ENNReal.ofReal_le_one.mp (packet_unit dep r b p)
  apply ENNReal.ofReal_le_one.mpr
  change max 0 (x.risk - (x.quietMac + (1-x.quietMac)*x.drop)) ≤ 1
  exact max_le zero_le_one ((sub_le_self _ hquiet).trans hr)

private theorem quiet (p : UnifiedSpace H R) (b : ℕ)
    (hh : backlog (hostQ dep p) (pre dep p b) = 0)
    (hl : backlog (linkQ dep r p) (pre dep p b) = 0)
    (ho : backlog (outageQ dep r p) (pre dep p b) = 0)
    (hm : backlog (mediumQ dep p) (pre dep p b) = 0)
    (hc : backlog (channelQ p) (pre dep p b) = 0) :
    (packet dep r b p).disruption = 0 := by
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let u := pre dep p b
  have ha : (unifiedWorld dep p).source.handed b = u := by
    change u + backlog (hostQ dep p) u = u
    rw [hh,add_zero]
  have hv : leaves θ ω dep.sender u = u := by unfold leaves; rw [hh,add_zero]
  have he : released θ ω dep.sender (dep.host r) u = u := by unfold released; rw [hv,hl,add_zero]
  have ht : channelTime θ ω dep dep.sender u = u := by rw [channelTime_sender, hv]
  let x := packet dep r b p
  have hr : x.risk = x.quietMac + (1-x.quietMac)*x.drop := by
    dsimp only [x,packet,lossInputsAt]
    rw [ha]
    dsimp only [θ,ω,u] at hv he ht
    dsimp only [outageQ, mediumQ, channelQ] at ho hm hc
    dsimp only [u]
    simp only [hv,he,ht,ho,hm,hc,LossInputs.risk,lt_self_iff_false,decide_false,
      false_or,false_and,Bool.false_or,Bool.false_eq_true,ite_false]
    rfl
  change max 0 (x.risk - (x.quietMac + (1-x.quietMac)*x.drop)) = 0
  rw [hr, sub_self, max_self]

omit population support in
private theorem parts (a b c d e f : ℝ≥0∞) :
    let u := a+b+c+d+e+f
    a ≤ u ∧ b ≤ u ∧ c ≤ u ∧ d ≤ u ∧ e ≤ u ∧ f ≤ u := by
  intro u
  have h5 : a+b+c+d+e ≤ u := le_self_add
  have h4 : a+b+c+d ≤ u := le_self_add.trans h5
  have h3 : a+b+c ≤ u := le_self_add.trans h4
  have h2 : a+b ≤ u := le_self_add.trans h3
  exact ⟨le_self_add.trans h2, le_add_self.trans h2, le_add_self.trans h3,
    le_add_self.trans h4,le_add_self.trans h5,le_add_self⟩

private theorem clear_parts (p : UnifiedSpace H R) (b : ℕ)
    (h : allowance dep r b p < 1) :
    let u := pre dep p b
    clipped dep p b = u ∧ backlog (hostQ dep p) u = 0 ∧
      backlog (linkQ dep r p) u = 0 ∧ backlog (outageQ dep r p) u = 0 ∧
      backlog (mediumQ dep p) u = 0 ∧ backlog (channelQ p) u = 0 := by
  have hu := h.not_ge
  have hs : ¬ stamp dep p b + gap dep < pre dep p b := by
    intro h
    exact hu (le_trans (show 1 ≤ spill dep b p by simp [spill,h]) le_add_self)
  have he : clipped dep p b = pre dep p b := min_eq_left (le_of_not_gt hs)
  have clear (X : UnifiedSpace H R → Time → ℝ) (s : ℝ)
      (ht : Tame (X p)) (hm : Monotone (X p)) (hle : busy dep X s b p ≤ allowance dep r b p) :
      backlog (X p) (pre dep p b + s) = 0 := by
    have hn := (Processes.isBacklog_backlog ht hm (pre dep p b + s)).nonneg
    refine le_antisymm (le_of_not_gt fun h => ?_) hn
    exact hu ((show 1 ≤ busy dep X s b p by simp [busy,he,h]).trans hle)
  have c0 (X : UnifiedSpace H R → Time → ℝ) (ht : Tame (X p)) (hm : Monotone (X p))
      (hle : busy dep X 0 b p ≤ allowance dep r b p) :
      backlog (X p) (pre dep p b) = 0 := by simpa only [add_zero] using clear X 0 ht hm hle
  obtain ⟨h,l,o,m,c,_⟩ := parts (busy dep (hostQ dep) 0 b p) (busy dep (linkQ dep r) 0 b p)
    (busy dep (outageQ dep r) 0 b p) (busy dep (mediumQ dep) 0 b p)
    (busy dep channelQ 0 b p) (spill dep b p)
  exact ⟨he,
    c0 (hostQ dep) (switchedCox_tame ..) (switchedCox_monotone ..) h,
    c0 (linkQ dep r) (switchedCox_tame ..) (switchedCox_monotone ..) l,
    c0 (outageQ dep r) (switchedCox_tame ..) (switchedCox_monotone ..) o,
    c0 (mediumQ dep) (switchedCox_tame ..) (switchedCox_monotone ..) m,
    c0 channelQ (switchedCox_tame ..) (switchedCox_monotone ..) c⟩

theorem disruption_eq_zero (p : UnifiedSpace H R) (b : ℕ)
    (h : allowance dep r b p < 1) : (packet dep r b p).disruption = 0 := by
  obtain ⟨_,hh,hl,ho,hm,hc⟩ := clear_parts dep r p b h
  exact quiet dep r p b hh hl ho hm hc

/-- On the part of the trace still charged for kernel delay, the
clipped callback used for the rate proof is the true MAC release time. -/
theorem stall_at_release (p : UnifiedSpace H R) (b : ℕ) (hr : dep.host r ≠ dep.sender)
    (h : allowance dep r b p < 1) :
    let rel := released (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
      ((unifiedWorld dep p).source.handed b)
    stall dep r b p = if 0 < backlog (macHolPaused (extractHyper p.1) (extractDyn p.2)
      dep.sender (dep.host r)) rel then 1 else 0 := by
  obtain ⟨he,hh,hl,_⟩ := clear_parts dep r p b h
  have hu : (unifiedWorld dep p).source.handed b = pre dep p b := by
    change pre dep p b + backlog (hostQ dep p) (pre dep p b) = _
    rw [hh,add_zero]
  dsimp only
  rw [stall,ite_eq_right hr,busy,he,add_zero,hu,released,leaves,hh,add_zero,hl,add_zero]

private theorem packet_le (p : UnifiedSpace H R) (b : ℕ) :
    ENNReal.ofReal (packet dep r b p).disruption ≤ allowance dep r b p := by
  by_cases hu : 1 ≤ allowance dep r b p
  · exact (disruption_unit dep r p b).trans hu
  rw [disruption_eq_zero dep r p b (lt_of_not_ge hu), ENNReal.ofReal_zero]
  exact zero_le

/-- Unadjusted fourth-moment allowance for all delayed capture callbacks. -/
def callbackRate := callbackMomentRate dep.rate (gap dep) fpDevCbJitterPow4Mean

def callbackSaving := callbackRate dep * (1 - (callbackMomentRatio : ℝ))

omit [DecidableEq H] support in
private theorem callbackRate_eq : callbackRate dep =
    dep.rate * speed * (fpDevCbJitterPow4Mean / gap dep ^ 4) := by
  unfold callbackRate callbackMomentRate
  rw [maxClockLogRateK_eq]
  change dep.rate * speed * (fpDevCbJitterPow4Mean / (gap dep * gap dep * (gap dep * gap dep))) = _
  rw [show gap dep * gap dep * (gap dep * gap dep) = (gap dep)^4 by ring]

omit [DecidableEq H] in
theorem callbackSaving_pos : 0 < callbackSaving dep := by
  unfold callbackSaving
  rw [callbackRate_eq]
  have hg := gap_pos dep
  have h := sub_pos.mpr callbackMomentRatio_mem.2
  have hr := dep.rate_pos
  have hm := support.positive population.callback.median (by simp [WorldPrior.positiveInputs])
  rw [callbackFourth_real]
  unfold speed
  positivity

def queueSaving := (1 - ratio) * queueRate dep load jumps

omit [DecidableEq H] in
theorem queueSaving_pos : 0 < queueSaving dep := by
  have hb : 0 < B dep := dep.devBlockSize_pos _
  have hg := gap_pos dep
  have hl : 0 < load := add_pos (add_pos (add_pos (add_pos
    fpHostPaused_pos.1 fpLinkPaused_pos.1) fpOutage_pos.1) fpMediumStorm_pos.1) fpChannelStorm_pos.1
  have hj : 0 < jumps := add_pos (add_pos (add_pos (add_pos
    fpHostPaused_pos.2 fpLinkPaused_pos.2) fpOutage_pos.2) fpMediumStorm_pos.2) fpChannelStorm_pos.2
  exact mul_pos (sub_pos.mpr ratio_mem.2) (by unfold queueRate; positivity)

private theorem recover_peak (i : Fin R) :
    ENNReal.ofReal (perRemote dep) + ENNReal.ofReal (queueSaving dep) =
      ENNReal.ofReal (perRemoteAt dep 1) := by
  rw [← ENNReal.ofReal_add (allowance_rated dep i).nn (queueSaving_pos dep).le,
    perRemote_eq, perRemoteAt_eq, queueSaving]
  congr 1
  ring

private theorem recover_moment (i : Fin R) :
    ENNReal.ofReal (perRemote dep) + ENNReal.ofReal (callbackSaving dep) =
      ENNReal.ofReal (ratio * queueRate dep load jumps + callbackRate dep) := by
  rw [← ENNReal.ofReal_add (allowance_rated dep i).nn (callbackSaving_pos dep).le,
    perRemote_eq, callbackSaving, callbackRate_eq]
  congr 1
  ring

variable (admit : Fin R → ℕ → UnifiedSpace H R → Bool)

private theorem speaker_rate :
    (longRun fun T => ∫⁻ p, chargeFrames dep admit r T LossInputs.disruption p ∂unifiedMeasure) ≤
      if dep.host r = dep.sender then 0 else ENNReal.ofReal (perRemote dep) := by
  split
  · rename_i h
    simp [chargeFrames,chargeAt,h,longRun]
  refine le_trans ?_ (longRun_allowance_le dep r)
  have hb : (AlgConfig.ofDeployment dep).capBlock = B dep := Nat.max_eq_right (dep.devBlockSize_pos none)
  have he (T : Time) : (∫⁻ p, chargeFrames dep admit r T LossInputs.disruption p ∂unifiedMeasure) ≤
      bill dep (allowance dep r) T := by
    unfold bill
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    refine lintegral_mono fun p => ?_
    have h := handoverFrames_le dep T p
    rw [hb, handoversBefore, card_range, mul_comm] at h
    have hsub : handoversBefore dep p T ⊆ range (blocks dep T) :=
      range_mono ((Nat.le_div_iff_mul_le (dep.devBlockSize_pos none)).mpr h)
    unfold chargeFrames
    rw [hb]
    apply mul_le_mul_right
    refine le_trans (sum_le_sum fun b _ => ?_) (sum_le_sum_of_subset hsub)
    unfold chargeAt
    split_ifs <;> first | exact zero_le | exact packet_le dep r p b
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (he t) _)

end PopulationDisruption

end Queue

section Population
variable [population : WorldPrior ℝ] [support : TimingSupport population]
variable {H : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R)

/-- A common rate per remote speaker, averaged across the entire deployment. -/
def remoteShare (x : ℝ) :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, if dep.host r = dep.sender then 0 else ENNReal.ofReal x

/-- Per-speaker upper allowance from explicit moments. Local speakers
have no network exposure. -/
def disruptionCap : ℝ≥0∞ :=
  remoteShare dep (Queue.perRemote dep)

/-- Analytic ceiling on the cutoff coefficient, including FIFO spill. -/
def analyticCap : ℝ≥0∞ :=
  let C := ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
  min C (backgroundShare dep * C + disruptionCap dep)

/-- Upper allowance before integrating the five log-load amplitudes.
Hold the callback estimate and capture ceiling fixed. -/
def peakModulationCap : ℝ≥0∞ :=
  let C := ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
  min C (backgroundShare dep * C + remoteShare dep (Queue.perRemoteAt dep 1))

def modulationReduction : ℝ≥0∞ :=
  min (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) - analyticCap dep)
    (remoteShare dep (Queue.queueSaving dep))

/-- Fourth-moment coefficient, with the same work, jump and capture limits. -/
def fourthMomentCap : ℝ≥0∞ :=
  let C := ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
  min C (backgroundShare dep * C +
    remoteShare dep (ratio * Queue.queueRate dep Queue.load Queue.jumps + Queue.callbackRate dep))

/-- Only remote speakers count, and no more can be saved than the distance
from the new coefficient to the physical ceiling. -/
def callbackReduction : ℝ≥0∞ :=
  min (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) - analyticCap dep)
    (remoteShare dep (Queue.callbackSaving dep))

omit population support in
private theorem cap_add (C x y : ℝ≥0∞) :
    min C x + min (C - min C x) y = min C (x+y) := by
  rw [← min_add_add_left, add_tsub_cancel_of_le (min_le_left ..)]
  rcases le_total x C with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h, min_eq_left le_self_add, min_eq_left (h.trans le_self_add)]

omit support in
private theorem recovery {x y : ℝ} (h : ∀ _ : Fin R,
    ENNReal.ofReal (Queue.perRemote dep) + ENNReal.ofReal x = ENNReal.ofReal y) :
    disruptionCap dep + remoteShare dep x = remoteShare dep y := by
  unfold disruptionCap remoteShare
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  split
  · exact zero_add _
  · exact h r

theorem analyticCap_add_callbackReduction :
    analyticCap dep + callbackReduction dep = fourthMomentCap dep := by
  unfold callbackReduction analyticCap fourthMomentCap
  dsimp only
  rw [cap_add, add_assoc, recovery dep (Queue.recover_moment dep)]

theorem analyticCap_add_modulationReduction :
    analyticCap dep + modulationReduction dep = peakModulationCap dep := by
  unfold modulationReduction analyticCap peakModulationCap
  dsimp only
  rw [cap_add, add_assoc, recovery dep (Queue.recover_peak dep)]

omit support in
private theorem reduction_pos_iff {x : ℝ} (hx : 0 < x) :
    0 < min (ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) - analyticCap dep)
      (remoteShare dep x) ↔ (∃ r, dep.host r ≠ dep.sender) ∧
      analyticCap dep < ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) := by
  rw [lt_min_iff, tsub_pos_iff_lt, and_comm]
  refine and_congr_left fun _ => ⟨fun h => ?_, ?_⟩
  · by_contra! hnone
    simp [remoteShare, hnone] at h
  · rintro ⟨i, hi⟩
    unfold remoteShare
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun r =>
      if dep.host r = dep.sender then (0 : ℝ≥0∞) else ENNReal.ofReal x)
      (fun _ _ => zero_le) (mem_univ i))
    rw [ite_eq_right hi]
    exact ENNReal.ofReal_pos.mpr hx

theorem callbackReduction_pos_iff :
    0 < callbackReduction dep ↔ (∃ r, dep.host r ≠ dep.sender) ∧
      analyticCap dep < ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) :=
  reduction_pos_iff dep (Queue.callbackSaving_pos dep)

/-- The two reductions have the same strictness criterion, including
an empty deployment or an allowance already at the capture ceiling. -/
theorem modulationReduction_pos_iff :
    0 < modulationReduction dep ↔ (∃ r, dep.host r ≠ dep.sender) ∧
      analyticCap dep < ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) :=
  reduction_pos_iff dep (Queue.queueSaving_pos dep)

variable (admit : Fin R → ℕ → UnifiedSpace H R → Bool)

theorem disruption_le : longRun (fun t => charge dep admit t LossInputs.disruption) ≤ disruptionCap dep := by
  by_cases hr : R = 0
  · subst R
    simp [charge, longRun]
  let f (r : Fin R) (T : Time) := ∫⁻ p, chargeFrames dep admit r T LossInputs.disruption p ∂unifiedMeasure
  have h (s : Finset (Fin R)) : (longRun fun T => ∑ r ∈ s, f r T) ≤
      ∑ r ∈ s, if dep.host r = dep.sender then 0 else ENNReal.ofReal (Queue.perRemote dep) := by
    induction s using Finset.induction_on with
    | empty => simp [longRun]
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      exact (longRun_add_le _ _).trans (add_le_add (Queue.speaker_rate dep a admit) ih)
  exact (longRun_const_mul_le (ENNReal.inv_ne_top.mpr (by exact_mod_cast hr :
    (R:ℝ≥0∞) ≠ 0)) _).trans (mul_le_mul_right (h univ) _)

theorem releaseRate_le_analytic : releaseRate dep admit ≤ analyticCap dep :=
  min_le_min le_rfl (add_le_add le_rfl (disruption_le dep admit))

/-- Expected packet risk in frames per second, averaged over speakers
and all physical draws. No hypothesis about admission, loss or recovery
is required. Use a measurable selector for an ordinary expectation. -/
theorem longRun_release_le :
    longRun (fun t => charge dep admit t LossInputs.risk) ≤ analyticCap dep :=
  (release_le dep admit).trans (releaseRate_le_analytic dep admit)

end Population

variable [pop : WorldPrior ℝ] [TimingSupport pop]
variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H] (dep : Deployment H R)
  (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

theorem rateCap_le_analytic : rateCap dep la c hk ≤ analyticCap dep :=
  releaseRate_le_analytic dep (originals dep la c hk)

end Unisono.Solutions.Tight.Exposure
