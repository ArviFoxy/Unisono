-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.FirstLate
public import Unisono.Bellman.Capture
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
import Unisono.Solutions.Adaptive.MeasurableOutputCost

/-!
# Charging restarts to the available source advance

A later play consumes at least 1 − u frames even after a device erasure.
Subtract this progress before pricing skipped frames. A silent output
can release at most that much progress. No restriction on jump length,
synchronization or packet delivery enters the receiver.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Restart
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

section Advance
variable {u : ℝ} {f : ℕ → Option ℝ}

private theorem move (hu : 0 ≤ u) (hu' : u < 1) {k : ℕ} {x y : ℝ}
    (hx : lastPlayed f k = some x) (hy : f k = some y) (ha : x + (1-u) ≤ y) :
    (missedAt f k : ℝ) + (1-u) ≤ y-x := by
  have hz : ⌊1 - (y-x)⌋.toNat = 0 := by
    have hlt : ⌊1 - (y-x)⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith only [ha,hu'])
    omega
  rw [missedAt_of_lastPlayed hy hx,hz,add_zero]
  let m := (⌊y-x-1⌋ - (trailing f k : ℤ)).toNat
  by_cases h : m = 0
  · rw [show (⌊y-x-1⌋ - (trailing f k : ℤ)).toNat = 0 from h,Nat.cast_zero]
    linarith only [ha]
  have he : (m : ℤ) ≤ ⌊y-x-1⌋ := by unfold m at *; omega
  have hb : (m : ℝ) ≤ y-x-1 := le_trans (by exact_mod_cast he) (Int.floor_le _)
  change (m : ℝ) + _ ≤ _
  linarith only [hb,hu]

private theorem advance (hu : 0 ≤ u) (hu' : u < 1)
    (hn : ∀ k y, f k = some y → 0 ≤ y)
    (hm : ∀ ⦃i k x y⦄, i < k → f i = some x → f k = some y → x + (1-u) ≤ y)
    (K : ℕ) :
    Gap.skips K f + (1-u) * (K - Gap.mutes K f - 1) ≤ (lastPlayed f K).getD 0 := by
  induction K with
  | zero =>
    simp only [Gap.skips,Gap.mutes,range_zero,sum_empty,Nat.cast_zero,lastPlayed,Option.getD_none]
    linarith only [hu']
  | succ k ih =>
    simp only [Gap.skips,Gap.mutes,Gap.mute,sum_range_succ,Nat.cast_succ] at ih ⊢
    cases hy : f k with
    | none =>
      rw [lastPlayed_succ_none hy]
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      linarith only [ih]
    | some y =>
      rw [lastPlayed_succ_some hy]
      simp only [Option.getD_some,Option.isSome_some,↓reduceIte,add_zero]
      cases hx : lastPlayed f k with
      | some x =>
        obtain ⟨ht,h⟩ := lastPlayed_some hx
        have he := move hu hu' hx hy (hm (by omega) h hy)
        rw [hx,Option.getD_some] at ih
        linarith only [ih,he]
      | none =>
        have he : ¬ ∃ i < k, (f i).isSome := by
          rintro ⟨i,hi,hs⟩
          simp [eq_none_of_lastPlayed_none hx i hi] at hs
        have h (i : ℕ) (hi : i ∈ range k) : (f i).isSome ≠ true :=
          fun hs => he ⟨i,mem_range.mp hi,hs⟩
        rw [sum_eq_zero (fun i hi => ite_eq_right (h i hi)),
          sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => ite_eq_right (h i hi))]
        simpa [missedAt,hy,he] using hn k y hy

end Advance

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "u" => kn.speedBound
local notation "S" => unifiedTightSolution dep la c kn
local notation "W" p:max => unifiedWorld dep p
local notation "F" p:max r:max => CodedSolution.plays (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la r
local notation "K" p:max r:max t:max => speakerSampleCount dep p r t
local notation "slow" => Real.exp (-maxClockLogRate) * dep.rate
local notation "fast" => Real.exp maxClockLogRate * dep.rate
local notation "M" => (c.missed : ℝ)

include hk in
/-- The whole-prefix check in the evaluator includes every physical
play, even before warm-up. It excludes slots after the scoring cutoff. -/
theorem advance_le (p : UnifiedSpace H R) (r : Fin R) (n : ℕ) :
    Gap.skips n (F p r) + (1-u) * (n - Gap.mutes n (F p r) - 1) ≤
      (lastPlayed (F p r) n).getD 0 :=
  advance hk.speedBound_nonneg hk.speedBound_lt_one
    (fun _ _ h => (S).nonneg_of_plays (W p) la h)
    (fun {_ _ _ _} => unifiedTightSolution_plays_advance dep la c kn
      hk.speedBound_nonneg hk.speedBound_lt_one (W p) la r) n

private theorem last_le (p : UnifiedSpace H R) (r : Fin R) {t : Time} (ht : 0 < t) :
    (lastPlayed (F p r) (K p r t)).getD 0 ≤ fast * t + 1 := by
  cases hx : lastPlayed (F p r) (K p r t) with
  | none =>
    have := dep.rate_pos
    simp only [Option.getD_none]
    positivity
  | some x =>
    obtain ⟨h,hx'⟩ := lastPlayed_some hx
    have hc := (codedSolution_plays_capture_lt_out (S) (W p) la r _ hx').2
    have ho := not_le.mp (Nat.find_min (exists_out_ge dep p r t)
      (show (K p r t) - 1 - trailing (F p r) (K p r t) < (K p r t) by omega))
    rw [Int.floor_toNat] at hc
    have hn := unifiedWorld_capture_lt_bound dep p (hc.trans ho)
    rw [mul_comm dep.rate] at hn
    exact (Nat.lt_floor_add_one x).le.trans (add_le_add hn.le le_rfl)

def initial (bound : ℝ) (p : UnifiedSpace H R) : ℝ :=
  1 + (1-bound) * (Real.exp (-maxClockLogRate) * dep.rate * lateStart dep p + 2)

include hk in
/-- Source advance and output counts refer to the same physical horizon. -/
theorem skips_le (p : UnifiedSpace H R) (r : Fin R) {t : Time} (ht : 0 < t) :
    Gap.skips (K p r t) (F p r) ≤ captureDeficit dep.rate u * t +
      initial dep u p + (1-u) * Gap.mutes (K p r t) (F p r) := by
  have hK : slow * (t - lateStart dep p) - 1 ≤ ((K p r t) : ℝ) := by
    refine le_trans ?_ (speakerSampleCount_bounds dep p r ht).1
    refine sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_)
      (mul_pos (Real.exp_pos _) dep.rate_pos).le) le_rfl
    exact single_le_sum (f := fun j => max 0 (PathSample.devStartTime (extractDyn p.2)
      (dep.device j))) (fun _ _ => le_max_left ..) (mem_univ r)
  have he := (advance_le dep la c hk p r (K p r t)).trans (last_le dep la c (kn := kn) p r ht)
  rw [deficit_eq,initial]
  linarith only [he,mul_le_mul_of_nonneg_left hK (sub_pos.mpr hk.speedBound_lt_one).le]

local notation "q" => skipPerMute u M
local notation "D" => restartSkipRate dep.rate u M

variable (kn) in
/-- Muted device samples, averaged across speakers, including both
a missing command and commands that fail to reach the device. -/
def mutes (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (W p).accruedOutputs (fun r k => if ¬Gap.state (F p r) (k+1) then 1 else 0) t

variable (kn) in
def muteRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, mutes dep la c kn t p ∂unifiedMeasure

variable (kn) in
def skipBudget : ℝ≥0∞ :=
  ENNReal.ofReal D + ENNReal.ofReal q * muteRate dep la c kn

private theorem mutes_eq (t : Time) (p : UnifiedSpace H R) :
    mutes dep la c kn t p =
    (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (Gap.mutes (K p r t) (F p r)) := by
  rw [mutes,World.accruedOutputs_eq_sum _ _ (fun r => exists_out_ge dep p r t)]
  refine congrArg _ (sum_congr rfl fun r _ => ?_)
  rw [Gap.mutes,ENNReal.ofReal_sum_of_nonneg
    (fun k _ => by unfold Gap.mute; split <;> norm_num)]
  refine sum_congr rfl fun k _ => ?_
  cases hx : (F p r) k <;> simp [Gap.mute,Gap.state,hx]

variable (kn) in
def debit (price : ℝ) (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ENNReal.ofReal (D * t) + ENNReal.ofReal (M * initial dep u p) +
    ENNReal.ofReal price * mutes dep la c kn t p

omit [TimingSupport pop] [DecidableEq H] in
private theorem integrable_initial :
    Integrable (fun p => M * initial dep u p) unifiedMeasure := by
  have := lateStart_integrable dep
  unfold initial
  fun_prop

theorem measurable_mutes [Fintype H] (t : Time) : Measurable (mutes dep la c kn t) :=
  measurable_accruedOutputs_indicator dep _ (fun i k =>
    (state_true dep la c (kn := kn) i (k+1)).compl) t

theorem debit_aemeasurable [Fintype H] (price : ℝ) (t : Time) :
    AEMeasurable (debit dep la c kn price t) unifiedMeasure := by
  have hm := measurable_mutes dep la c (kn := kn) t
  have hi := (integrable_initial dep c (kn := kn)).aestronglyMeasurable.aemeasurable
  exact (aemeasurable_const.add (ENNReal.measurable_ofReal.comp_aemeasurable hi)).add
    (measurable_const.mul hm).aemeasurable

theorem debit_rate (price : ℝ) :
    longRun (fun t => ∫⁻ p, debit dep la c kn price t p ∂unifiedMeasure) ≤
      ENNReal.ofReal D + ENNReal.ofReal price * muteRate dep la c kn := by
  have hi := integrable_initial dep c (kn := kn)
  have hm : AEMeasurable (fun p => ENNReal.ofReal (M * initial dep u p)) unifiedMeasure := ENNReal.measurable_ofReal.comp_aemeasurable hi.aestronglyMeasurable.aemeasurable
  simp only [debit,add_assoc,lintegral_add_left measurable_const,lintegral_const,
    measure_univ,mul_one,lintegral_add_left' hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [← add_assoc]
  refine (longRun_add_le _ _).trans (add_le_add ?_ (longRun_const_mul_le ENNReal.ofReal_ne_top _))
  refine (Callback.drop_constant (b := fun t => ENNReal.ofReal (D * t))
    hi.lintegral_lt_top.ne (fun _ => le_rfl)).trans ?_
  simpa only [add_zero] using longRun_ofReal_linear_add_const_le D 0

private theorem early (p : UnifiedSpace H R) (r : Fin R) {t : Time} (ht : ¬0 < t) :
    Gap.skips (K p r t) (F p r) = 0 := by
  refine sum_eq_zero fun i hi => ite_eq_right ?_
  intro he
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp he
  have hc := (codedSolution_plays_capture_lt_out (S) (W p) la r _ hx).2
  have ho := not_le.mp (Nat.find_min (exists_out_ge dep p r t) (mem_range.mp hi))
  apply ht
  refine lt_of_le_of_lt ?_ (hc.trans ho)
  exact (unifiedWorld_capture_zero dep p).symm.le.trans
    ((W p).source.capture_strictMono.monotone (Nat.zero_le _))

local notation "base" t:max p:max =>
  ENNReal.ofReal (D * t) + ENNReal.ofReal (M * initial dep u p)
local notation "count" t:max p:max r:max => Gap.mutes (K p r t) (F p r)

include hk in
private theorem skip_charge (p : UnifiedSpace H R) (r : Fin R) (t : Time) :
    ENNReal.ofReal (M * Gap.skips (K p r t) (F p r)) ≤
      base t p + ENNReal.ofReal q * ENNReal.ofReal (count t p r) := by
  by_cases ht : 0 < t
  · refine (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (skips_le dep la c hk p r ht) c.missed.coe_nonneg)).trans ?_
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc M (1-u)]
    refine ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le ?_)
    exact (ENNReal.ofReal_mul (mul_nonneg c.missed.coe_nonneg
      (sub_pos.mpr hk.speedBound_lt_one).le)).le
  · rw [early dep la c p r ht,mul_zero,ENNReal.ofReal_zero]
    exact bot_le

private theorem average (p : UnifiedSpace H R) (t : Time)
    (fixed price : ℝ≥0∞) {b : Fin R → ℝ≥0∞}
    (h : ∀ r, b r ≤ fixed + price * ENNReal.ofReal (count t p r)) :
    (R : ℝ≥0∞)⁻¹ * ∑ r, b r ≤ fixed + price * mutes dep la c kn t p := by
  refine (mul_le_mul_right (sum_le_sum fun i _ => h i) _).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,
    ← mul_assoc,← mul_sum,mutes_eq]
  exact add_le_add ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le)
    (mul_left_comm _ _ _).le

include hk in
theorem skipPrefix_le (t : Time) (p : UnifiedSpace H R) :
    skipPrefix dep la c (kn := kn) t p ≤ debit dep la c kn q t p :=
  average dep la c (kn := kn) p t (base t p) (ENNReal.ofReal q)
    (fun r => skip_charge dep la c hk p r t)

include hk in
/-- No maximum restart distance is imposed on the algorithm. -/
theorem skipRate_le :
    longRun (fun t => ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure) ≤
      skipBudget dep la c kn := by
  refine le_trans ?_ (debit_rate dep la c (kn := kn) q)
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono (skipPrefix_le dep la c hk t)) _)

local notation "C" => EvalWeights.ofWeights c
local notation "E" => (M + c.discontinuities + stepPrice dep.rate u C / 3)
local notation "P" => mutePrice dep.rate u C

include hk in
private theorem total_charge (p : UnifiedSpace H R) (r : Fin R) (t : Time) :
    ENNReal.ofReal (M * Gap.skips (K p r t) (F p r) + E * (count t p r + 2)) ≤
    (ENNReal.ofReal (E * 2) + (base t p)) +
      ENNReal.ofReal P * ENNReal.ofReal (count t p r) := by
  have he := add_nonneg (add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg)
    (div_nonneg (step_nonneg dep c u) (by norm_num : (0:ℝ) ≤ 3))
  have hq : 0 ≤ q := mul_nonneg c.missed.coe_nonneg (sub_pos.mpr hk.speedBound_lt_one).le
  have hp : P = E + q := by
    change M + c.discontinuities + stepPrice dep.rate u C / (1+1+1) + q = _
    norm_num
  rw [hp,ENNReal.ofReal_add he hq,add_mul (ENNReal.ofReal E),mul_add E (count t p r)]
  refine ENNReal.ofReal_add_le.trans ((add_le_add (skip_charge dep la c hk p r t)
    ENNReal.ofReal_add_le).trans ?_)
  rw [ENNReal.ofReal_mul he]
  exact le_of_eq (by ac_rfl)

include hk in
/-- The two boundary slots share one fixed charge across speakers. -/
theorem outputs_le (t : Time) (p : UnifiedSpace H R) :
    c.roughness * (W p).accruedOutputs (billedRoughness true (W p) ((S).plays (W p) la)) t +
      c.missed * (W p).accruedOutputs (fun r k => (missedAt (F p r) k : ℝ≥0∞)) t +
      c.discontinuities * (W p).accruedOutputs (fun r k => (discontinuityAt (F p r) k : ℝ≥0∞)) t ≤
    ENNReal.ofReal (E * 2) + debit dep la c kn P t p := by
  simp only [World.accruedOutputs_eq_sum _ _ (fun r => exists_out_ge dep p r t)]
  rw [mul_left_comm (c.roughness : ℝ≥0∞),mul_left_comm (c.missed : ℝ≥0∞),
    mul_left_comm (c.discontinuities : ℝ≥0∞),← mul_add,← mul_add]
  rw [mul_sum _ _ (c.roughness : ℝ≥0∞),mul_sum _ _ (c.missed : ℝ≥0∞),
    mul_sum _ _ (c.discontinuities : ℝ≥0∞),← sum_add_distrib,← sum_add_distrib,
    debit,← add_assoc (ENNReal.ofReal (E * 2))]
  exact average dep la c (kn := kn) p t _ _ fun r =>
    (mute_outputs_le dep la c hk p r (K p r t)).trans (total_charge dep la c hk p r t)

section Prediction

variable [Fintype H]
local notation "x" p:max i:max => commandState dep la c hk p i
local notation "mass" => commandMass dep kn
local notation "invR" => (R : ℝ≥0∞)⁻¹

/-- Count commanded mutes before late requests erase any positions.
The unit charge only counts slots. The commands still use all six weights. -/
def withheld (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  invR * ∑ i, ENNReal.ofReal (Gap.paid 1 0 (K p i t) (x p i))

/-- Each term is computed before the corresponding command. The
physical prefix selects which terms are scored, never the prediction. -/
def predicted (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  invR * ∑ i, ENNReal.ofReal (∑ k ∈ range (K p i t), commandPrediction dep la c hk i k p)

def predictionRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, predicted dep la c hk t p ∂unifiedMeasure

private theorem forecast_eq (p : UnifiedSpace H R) (i : Fin R) (n : ℕ) :
    CommandRisk.forecast mass (x p i) 1 0 n =
      ∑ k ∈ range n, commandPrediction dep la c hk i k p := by
  refine sum_congr rfl fun k _ => ?_
  let qk := CommandRisk.history mass (x p i) k
  change (if (x p i) k then (1:ℝ)+0 else 1) * qk.read ((x p i) k) = qk.read ((x p i) k)
  simp only [add_zero,ite_self,one_mul]

/-- The prefix error for predicting commanded mutes does not grow
with the number of callbacks or the number of interruptions. -/
theorem prediction_prefix (t : Time) (p : UnifiedSpace H R) :
    let e := ENNReal.ofReal ((mass : ℝ) + 1)
    withheld dep la c hk t p ≤ predicted dep la c hk t p + e ∧
    predicted dep la c hk t p ≤ withheld dep la c hk t p + e := by
  have h (i : Fin R) := CommandRisk.bounds mass (x p i) zero_le_one
    (le_refl (0:ℝ)) (K p i t)
  have he : commandReserve (1:ℝ) 0 mass = (mass : ℝ) + 1 := by
    change (↑(mass + 1 : ℕ) : ℝ) * (1+0) = _
    rw [Nat.cast_add,Nat.cast_one,add_zero,mul_one]
  simp only [forecast_eq dep la c hk,he,mul_one,Set.mem_Icc] at h
  constructor
  · exact command_average_le (fun i => sub_le_iff_le_add'.mp (h i).2)
  · exact command_average_le (fun i =>
      sub_le_iff_le_add'.mp ((neg_sub _ _).symm.le.trans (neg_le.mp (h i).1)))

theorem mutes_eq_withheld (t : Time) (p : UnifiedSpace H R) :
    mutes dep la c kn t p =
      withheld dep la c hk t p + Callback.erasures dep la c hk t p := by
  simp only [mutes,withheld,Callback.erasures,
    World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),← mul_add,
    ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have hn (k : ℕ) : 0 ≤ Gap.charge 1 0 ((x p i) k) ((x p i) (k+1)) := by
    unfold Gap.charge
    split_ifs <;> norm_num
  rw [Gap.paid,ENNReal.ofReal_sum_of_nonneg (fun k _ => hn k),speakerSampleCount,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [commandState_played dep la c hk p i]
  simp only [Callback.erased,Gap.charge,timelyState,Gap.previous,ite_self,add_zero]
  by_cases hx : (x p i) (k+1) = true <;>
    by_cases hy : callbackClosed ((W p).speaker i) k = true <;> simp [hx,hy]

/-- The two-state predictor misses only the device erasures in the
long-run rate, even when its one-step errors are correlated with them. -/
theorem muteRate_bounds (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    muteRate dep la c kn ∈ Set.Icc (predictionRate dep la c hk)
      (predictionRate dep la c hk + ENNReal.ofReal (Callback.erasureLimit dep a)) := by
  let e := ENNReal.ofReal ((mass : ℝ) + 1)
  constructor
  · refine rate_le_of_prefix (e := e) ENNReal.ofReal_ne_top fun t p => ?_
    rw [mutes_eq_withheld dep la c hk t p]
    exact (prediction_prefix dep la c hk t p).2.trans (add_le_add (le_add_right le_rfl) le_rfl)
  have h := rate_le_of_prefix (f := mutes dep la c kn)
    (g := fun t p => predicted dep la c hk t p + Callback.erasures dep la c hk t p)
    (e := e) ENNReal.ofReal_ne_top (fun t p => by
      rw [mutes_eq_withheld dep la c hk t p,add_right_comm _ (Callback.erasures dep la c hk t p)]
      exact add_le_add (prediction_prefix dep la c hk t p).1 le_rfl)
  simp only [lintegral_add_right _ (Callback.measurable_erasures dep la c hk _)] at h
  exact h.trans ((longRun_add_le _ _).trans (add_le_add le_rfl
    (Callback.erasure_rate dep la c hk ha hR)))

end Prediction

local notation "step" => stepPrice dep.rate u (EvalWeights.ofWeights c) / 3

include hk in
theorem rough_le (t : Time) (p : UnifiedSpace H R) :
    c.roughness * (W p).accruedOutputs (billedRoughness true (W p) ((S).plays (W p) la)) t ≤
    ENNReal.ofReal (step * 2) + ENNReal.ofReal step * mutes dep la c kn t p := by
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),
    mul_left_comm,mul_sum _ _ (c.roughness : ℝ≥0∞)]
  exact average dep la c (kn := kn) p t _ _ fun i => rough_mutes_le dep la c hk p i (K p i t)

end Unisono.Solutions.Tight.Bellman.Restart
