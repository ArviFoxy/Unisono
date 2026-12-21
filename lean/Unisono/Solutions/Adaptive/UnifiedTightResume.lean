-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.CodedPlaybackPosition
public import Unisono.Solutions.Adaptive.UnifiedTightClosedLoop
public import Unisono.Spec.CaptureIntervals
public import Unisono.Spec.TraceObjectives

/-!
A mute costs one sample. Extra whole frames can be lost only on resumption.
Use the change of interpolated physical latency across that particular gap
and charge relative clock drift only for the elapsed output intervals.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.TraceObjectives (clockExcess resumeDrift resumeDrop resumeCap)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (longRun_add_le longRun_const_mul_le
  codedSolution_plays_capture_lt_out unifiedWorld_out_lt_bound)

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false

theorem clockExcess_real :
    (clockExcess : ℝ) = Real.exp (2 * maxClockLogRate) - 1 := by
  change Real.exp ((((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) * maxClockLogRateK) - 1 = _
  rw [maxClockLogRateK_eq]
  norm_num

private theorem excess_nn : 0 ≤ (clockExcess : ℝ) := by
  rw [clockExcess_real]
  exact sub_nonneg.mpr (Real.one_le_exp (by norm_num [maxClockLogRate]))

private theorem drop_real (w : World H R) (rate x y a b : ℝ) :
    resumeDrop rate w.source.capture x y a b =
      rate * Real.exp maxClockLogRate * max 0 ((a - w.captured x) - (b - w.captured y)) := by
  change rate * Real.exp maxClockLogRateK * max 0 ((a - w.captured x) - (b - w.captured y)) = _
  rw [maxClockLogRateK_eq]

private theorem drop_nn (w : World H R) (rate x y a b : ℝ) (hr : 0 ≤ rate) :
    0 ≤ resumeDrop rate w.source.capture x y a b := by
  rw [drop_real]
  exact mul_nonneg (mul_nonneg hr (Real.exp_pos _).le) (le_max_left _ _)

private theorem advance_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
    {i j : ℕ} (hi : i ≤ j) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    let w := unifiedWorld dep p
    let out := (w.speaker r).out
    y - x ≤ ((j + 1 - i : ℕ) : ℝ) + (resumeDrift (j - i) +
      resumeDrop dep.rate w.source.capture x y (out i) (out (j+1))) := by
  intro w out
  let v := dep.rate * Real.exp maxClockLogRate
  have hv := mul_nonneg dep.rate_pos.le (Real.exp_pos maxClockLogRate).le
  have hc := w.mul_le_captured_sub (p := Real.exp (-maxClockLogRate) / dep.rate)
    hx hxy (fun n _ _ => by
      have h := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).1
      simpa [div_eq_mul_inv, mul_assoc] using h)
  have hr := dep.rate_pos.ne'
  have hsrc : y - x ≤ v * (w.captured y - w.captured x) := by
    calc
      _ = v * (Real.exp (-maxClockLogRate) / dep.rate * (y - x)) := by
        unfold v
        rw [Real.exp_neg]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hv
  have hij : i ≤ j+1 := by omega
  have hout : v * (out (j+1) - out i) ≤
      Real.exp (2 * maxClockLogRate) * ((j+1-i : ℕ) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (unifiedWorld_out_sub_bounds dep p r hij).2 hv).trans_eq ?_
    rw [two_mul, Real.exp_add, Nat.cast_sub hij]
    field_simp
  have hlag := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ)
    ((out i - w.captured x) - (out (j+1) - w.captured y))) hv
  rw [drop_real, show (resumeDrift (j - i) : ℝ) =
    clockExcess * ((j - i + 1 : ℕ) : ℝ) from rfl, clockExcess_real,
    show j - i + 1 = j+1-i by omega]
  unfold v at hsrc hout
  linarith only [hsrc, hout, hlag]

/-- Last played output before k, with zero as the fallback index. -/
def priorPlay (f : ℕ → Option ℝ) (k : ℕ) : ℕ :=
  Nat.findGreatest (fun i => (f i).isSome) (k-1)

/-- Number of mutes in a completed gap. Startup and trailing silence
do not count as resumptions. -/
def resumeGap (f : ℕ → Option ℝ) (k : ℕ) : ℕ :=
  if (f k).isSome ∧ (f (priorPlay f k)).isSome then k-1-priorPlay f k else 0

def resumeDropAt (dep : Deployment H R) (w : World H R) (r : Fin R)
    (f : ℕ → Option ℝ) (k : ℕ) : ℝ :=
  if resumeGap f k = 0 then 0 else
    let i := priorPlay f k
    resumeDrop dep.rate w.source.capture ((f i).getD 0) ((f k).getD 0)
      ((w.speaker r).out i) ((w.speaker r).out k)

def extraCapAt (dep : Deployment H R) (w : World H R) (r : Fin R)
    (f : ℕ → Option ℝ) (k : ℕ) : ℕ :=
  if resumeGap f k = 0 then 0 else
    resumeCap (resumeDrift (resumeGap f k)) (resumeDropAt dep w r f k)

/-- Only completed gaps incur drift and each silent output can belong to at most one. -/
theorem sum_resumeGap_le (f : ℕ → Option ℝ) (K : ℕ) :
    ∑ k ∈ range K, resumeGap f k ≤ ∑ k ∈ range K, if f k = none then 1 else (0 : ℕ) := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    cases K with
    | zero => simp
    | succ k =>
      rw [sum_range_succ, sum_range_succ]
      by_cases hz : resumeGap f k = 0
      · rw [hz, add_zero]
        exact (ih k (Nat.lt_succ_self _)).trans (Nat.le_add_right _ _)
      let i := priorPlay f k
      have hg : resumeGap f k = k-1-i := by
        unfold resumeGap at hz ⊢
        split
        · rfl
        · rename_i hfalse
          exact (hz (ite_eq_right hfalse)).elim
      have hi : i + 1 ≤ k := by omega
      have hn (j : ℕ) (hj : j ∈ Ico (i+1) k) : f j = none := by
        rw [mem_Ico] at hj
        by_contra hne
        have hs : (f j).isSome := Option.isSome_iff_ne_none.mpr hne
        have hji : j ≤ i := Nat.le_findGreatest (P := fun n => (f n).isSome = true)
          (by omega : j ≤ k-1) hs
        omega
      have he : ∑ j ∈ Ico (i+1) k, resumeGap f j = 0 :=
        sum_eq_zero fun j hj => by simp [resumeGap, hn j hj]
      have hm : (∑ j ∈ Ico (i+1) k, if f j = none then 1 else (0 : ℕ)) = k-(i+1) := by
        calc
          _ = ∑ _j ∈ Ico (i+1) k, (1 : ℕ) := sum_congr rfl fun j hj => ite_eq_left (hn j hj)
          _ = _ := by simp
      rw [← sum_range_add_sum_Ico _ hi, he, ← sum_range_add_sum_Ico
        (fun j => if f j = none then 1 else (0 : ℕ)) hi, hm]
      have := ih (i+1) (by omega)
      omega

variable [DecidableEq H]

/-- The whole-frame cap used by the evaluator holds for each actual output. -/
theorem unifiedTightSolution_missedAt_le_resume [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R)
    (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la r
    missedAt f k ≤ (if f k = none then 1 else 0) + extraCapAt dep w r f k := by
  intro w f
  cases k with
  | zero =>
    rw [missedAt_zero]
    cases h : f 0 <;> simp [extraCapAt, resumeGap, h]
  | succ j =>
    cases hy : f (j+1) with
    | none => simp [missedAt_of_none hy]
    | some y =>
      have hmono : ∀ i < j+1, ∀ x, f i = some x → x < y :=
        fun i hi _ hx => unifiedTightSolution_plays_strictMono dep la c kn
          hk.speedBound_nonneg hk.speedBound_lt_one w la r hi hx hy
      by_cases hadj : (f j).isSome
      · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hadj
        have hs := (abs_le.mp (unifiedTightSolution_adj_step dep la c kn
          hk.speedBound_nonneg w la r hx hy)).2
        rw [missedAt_succ_eq_zero_of_playsContinuously (plays := f) (k := j)
          ⟨x,y,hx,hy,hmono j (by omega) x hx,by linarith only [hs,hk.speedBound_lt_one]⟩]
        exact Nat.zero_le _
      rw [missedAt_succ_of_prev_lt hy hmono]
      split
      case isFalse => exact Nat.zero_le _
      let i := priorPlay f (j+1)
      have hij : i ≤ j := Nat.findGreatest_le j
      change (match f i with
        | some x => (⌊y - x - 1⌋ - ((j - i : ℕ) : ℤ)).toNat
        | none => 0) ≤ _
      cases hx : f i with
      | none => exact Nat.zero_le _
      | some x =>
        have hne : j-i ≠ 0 := by
          intro he
          rw [show i = j by omega] at hx
          exact hadj (by simp [hx])
        have hg : resumeGap f (j+1) = j-i := by
          unfold resumeGap
          rw [ite_eq_left ⟨by simp [hy], show (f i).isSome from by simp [hx]⟩]
          rfl
        have hx0 := (codedSolution_plays_capture_lt_out
          (unifiedTightSolution dep la c kn) w la r i hx).1
        have hb := advance_le dep p r hij hx0 (hmono i (by omega) x hx).le
        have hnn : 0 ≤ (resumeDrift (j-i) : ℝ) :=
          mul_nonneg excess_nn (Nat.cast_nonneg (j-i+1))
        have hs := resume_skip_le hij (add_nonneg hnn
          (drop_nn w dep.rate x y _ _ dep.rate_pos.le)) hb
        rw [Int.floor_toNat] at hs
        simp only [extraCapAt, resumeDropAt, hg, hne, ↓reduceIte, show priorPlay f (j+1) = i from rfl,
          hx, hy, Option.getD_some, reduceCtorEq, zero_add]
        exact hs

omit [DecidableEq H] in
private theorem extraCapAt_le (dep : Deployment H R) (w : World H R) (r : Fin R)
    (f : ℕ → Option ℝ) (k : ℕ) :
    (extraCapAt dep w r f k : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * clockExcess) * (resumeGap f k : ℝ≥0∞) +
        ENNReal.ofReal (resumeDropAt dep w r f k) := by
  by_cases hz : resumeGap f k = 0
  · simp [extraCapAt, hz]
  have hd : 0 ≤ resumeDropAt dep w r f k := by
    rw [resumeDropAt, ite_eq_right hz]
    exact drop_nn w _ _ _ _ _ dep.rate_pos.le
  have hx := excess_nn
  have hn : 0 ≤ 2 * (clockExcess : ℝ) := by positivity
  have h : (extraCapAt dep w r f k : ℝ) ≤
      2 * clockExcess * resumeGap f k + resumeDropAt dep w r f k := by
    rw [extraCapAt, ite_eq_right hz]
    change (⌊clockExcess * ((resumeGap f k + 1 : ℕ) : ℝ) + resumeDropAt dep w r f k⌋₊ : ℝ) ≤ _
    refine (Nat.floor_le (add_nonneg (mul_nonneg hx (Nat.cast_nonneg _)) hd)).trans
      (add_le_add_left ?_ _)
    rw [mul_comm (2 : ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hx
    exact_mod_cast (show resumeGap f k + 1 ≤ 2 * resumeGap f k by omega)
  have hb := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_add (mul_nonneg hn (Nat.cast_nonneg _)) hd,
    ENNReal.ofReal_mul hn, ENNReal.ofReal_natCast] at hb

omit [DecidableEq H] in
private theorem sum_cap_le (dep : Deployment H R) (w : World H R) (r : Fin R)
    (f : ℕ → Option ℝ) (K : ℕ) :
    ∑ k ∈ range K, ((if f k = none then (1 : ℝ≥0∞) else 0) + extraCapAt dep w r f k) ≤
      (1 + ENNReal.ofReal (2 * clockExcess)) *
        (∑ k ∈ range K, if f k = none then (1 : ℝ≥0∞) else 0) +
        ∑ k ∈ range K, ENNReal.ofReal (resumeDropAt dep w r f k) := by
  have hg : ∑ k ∈ range K, (resumeGap f k : ℝ≥0∞) ≤
      ∑ k ∈ range K, if f k = none then (1 : ℝ≥0∞) else 0 := by
    exact_mod_cast sum_resumeGap_le f K
  have hs := sum_le_sum (s := range K) (fun k _ => extraCapAt_le dep w r f k)
  rw [sum_add_distrib, ← mul_sum] at hs
  rw [sum_add_distrib, add_mul, one_mul, add_assoc]
  exact add_le_add le_rfl (hs.trans (add_le_add (mul_le_mul_right hg _) le_rfl))

theorem unifiedWorld_output_exists [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
    (T : Time) (r : Fin R) : ∃ k, T ≤ ((unifiedWorld dep p).speaker r).out k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (dep.rate * Real.exp maxClockLogRate *
    (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)))
  exact ⟨k, le_of_not_gt fun h => (not_lt.mpr hk.le) (unifiedWorld_out_lt_bound dep p r h)⟩

/-- Long-run prior cost of an output charge on the actual adaptive trace. -/
def tightOutputRate [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (charge : World H R → Fin R → (ℕ → Option ℝ) → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs (fun r =>
      charge (unifiedWorld dep p) r
        ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r)) T ∂unifiedMeasure

/-- Full-prior bound with each completed gap rounded down separately. -/
theorem unifiedTightSolution_longRun_missed_le_resume [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R)
    (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      tightOutputRate dep la c kn (fun w r f k =>
        (if f k = none then (1 : ℝ≥0∞) else 0) + extraCapAt dep w r f k) := by
  unfold tightOutputRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T),
    World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T)]
  refine mul_le_mul_right (sum_le_sum fun r _ => sum_le_sum fun k _ => ?_) _
  have h := unifiedTightSolution_missedAt_le_resume dep la c hk p r k
  dsimp only at h ⊢
  exact_mod_cast h

private theorem accrued_cap_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R) (T : Time)
    (f : Fin R → ℕ → Option ℝ) :
    let w := unifiedWorld dep p
    w.accruedOutputs (fun r k =>
      (if f r k = none then (1 : ℝ≥0∞) else 0) + extraCapAt dep w r (f r) k) T ≤
      (1 + ENNReal.ofReal (2 * clockExcess)) *
        w.accruedOutputs (fun r k => if f r k = none then 1 else 0) T +
        w.accruedOutputs (fun r k => ENNReal.ofReal (resumeDropAt dep w r (f r) k)) T := by
  intro w
  have ho := unifiedWorld_output_exists dep p T
  rw [w.accruedOutputs_eq_sum _ ho, w.accruedOutputs_eq_sum _ ho, w.accruedOutputs_eq_sum _ ho,
    mul_left_comm, ← mul_add]
  apply mul_le_mul_right
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun r _ => sum_cap_le dep w r (f r) _

/-- Over the full prior, charge silence once, drift on completed gaps only,
and the positive part of physical delay decreases when playback resumes.
Both rates on the right are observables of this controller, with no
assumption about their values. -/
theorem unifiedTightSolution_longRun_resume_le [pop : WorldPrior ℝ] [TimingSupport pop] [Countable H] (dep : Deployment H R)
    (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) :
    tightOutputRate dep la c kn (fun w r f k =>
      (if f k = none then (1 : ℝ≥0∞) else 0) + extraCapAt dep w r f k) ≤
      (1 + ENNReal.ofReal (2 * clockExcess)) *
        tightOutputRate dep la c kn (fun _ _ f k => if f k = none then 1 else 0) +
        tightOutputRate dep la c kn (fun w r f k => ENNReal.ofReal (resumeDropAt dep w r f k)) := by
  let a : ℝ≥0∞ := 1 + ENNReal.ofReal (2 * clockExcess)
  have ha : a ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  unfold tightOutputRate
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add (longRun_const_mul_le ha _) le_rfl))
  unfold longRun
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  have hm := unifiedTightSolution_accruedOutputs_muted_measurable dep la c kn T
  dsimp only
  rw [← lintegral_const_mul a hm, ← lintegral_add_left (hm.const_mul a)]
  exact lintegral_mono fun p => accrued_cap_le dep p T
    ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la)

/-- Long-run missed samples per second, averaged over all speakers and
the entire unified prior. No per-output speed or clock penalty survives. -/
theorem unifiedTightSolution_longRun_missed_le_mutes_drop [pop : WorldPrior ℝ] [TimingSupport pop] [Countable H] (dep : Deployment H R)
    (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      (1 + ENNReal.ofReal (2 * (Real.exp (2 * maxClockLogRate) - 1))) *
        tightOutputRate dep la c kn (fun _ _ f k => if f k = none then 1 else 0) +
        tightOutputRate dep la c kn (fun w r f k => ENNReal.ofReal (resumeDropAt dep w r f k)) := by
  rw [← clockExcess_real]
  exact (unifiedTightSolution_longRun_missed_le_resume dep la c hk).trans
    (unifiedTightSolution_longRun_resume_le dep la c kn)

/-- Scored continuous steps with no later continuous step completely
visible by the drain. A final step with no successor is included. -/
def unresolvedSteps (out : ℕ → Time) (f : ℕ → Option ℝ)
    (T D : Time) (I : Finset ℕ) : Finset ℕ :=
  I.filter fun k => out k < T ∧ PlaysContinuously f k ∧
    ∀ j, k < j → PlaysContinuously f j → T + D ≤ out (j+1)

theorem drain_cap_real (rate u D : ℝ) :
    TraceObjectives.roughnessDrainCap rate u D =
      ((1 + u) * Real.exp (2 * maxClockLogRate) -
        (1 - u) * Real.exp (-2 * maxClockLogRate)) ^ 2 /
          (D - Real.exp maxClockLogRate / rate) := by
  let e : ℝ := (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) * maxClockLogRateK
  let x := (1 + u) * Real.exp e - (1 - u) * Real.exp (-e)
  change x * x / (D - Real.exp maxClockLogRateK / rate) = _
  unfold x e
  rw [maxClockLogRateK_eq, ← sq]
  norm_num [neg_mul]

theorem output_period_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (k : ℕ) :
    let out := ((unifiedWorld dep p).speaker r).out
    out (k+1) - out k ≤ Real.exp maxClockLogRate / dep.rate := by
  simpa only [Nat.cast_succ, add_sub_cancel_left, mul_one_div] using
    (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)).2

/-- At most one roughness term per speaker can be unresolved at a cut
more than one output period after the scoring window. -/
theorem unresolvedSteps_card_le_one [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (f : ℕ → Option ℝ) (T D : Time) (I : Finset ℕ)
    (hd : Real.exp maxClockLogRate / dep.rate < D) :
    (unresolvedSteps ((unifiedWorld dep p).speaker r).out f T D I).card ≤ 1 := by
  let out := ((unifiedWorld dep p).speaker r).out
  have hle (i j : ℕ) (hi : i ∈ unresolvedSteps out f T D I)
      (hj : j ∈ unresolvedSteps out f T D I) : j ≤ i := by
    by_contra! hij
    have ht := (mem_filter.mp hj).2
    have hcut := (mem_filter.mp hi).2.2.2 j hij ht.2.1
    have hper : out (j+1) - out j ≤ Real.exp maxClockLogRate / dep.rate :=
      output_period_le dep p r j
    linarith only [hd, ht.1, hcut, hper]
  exact card_le_one.mpr fun i hi j hj => le_antisymm (hle j i hj hi) (hle i j hi hj)

open Unisono.Solutions.Adaptive.Unified (unifiedWorld_speed_bounds codedSolution_plays_nonneg) in
private theorem roughness_at_cut_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R)
    (r : Fin R) (T D : Time) (I : Finset ℕ)
    (hd : Real.exp maxClockLogRate / dep.rate < D) (k : ℕ) :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    k ∈ unresolvedSteps (w.speaker r).out (f r) T D I →
      w.roughnessCost f r k ≤ ENNReal.ofReal
        (TraceObjectives.roughnessDrainCap dep.rate kn.speedBound D) := by
  intro w f h
  obtain ⟨_, hstart, _, hcut⟩ := mem_filter.mp h
  let out := (w.speaker r).out
  have bounds {i : ℕ} {v : ℝ} (hv : w.speed f r i = some v) :=
    unifiedWorld_speed_bounds dep p hk.speedBound_nonneg hk.speedBound_lt_one
      (unifiedTightSolution_withinStep dep la c kn hk.speedBound_nonneg w la)
      (fun r' k' _ hx => codedSolution_plays_nonneg (unifiedTightSolution dep la c kn) w la r' k' hx) hv
  unfold World.roughnessCost
  cases hv : w.speed f r k with
  | none => exact zero_le
  | some v =>
    cases hn : nextContinuous (f r) k with
    | none => exact zero_le
    | some j =>
      dsimp only
      cases hv' : w.speed f r j with
      | none => exact zero_le
      | some v' =>
        have hj : k < j ∧ PlaysContinuously (f r) j := by
          unfold nextContinuous at hn
          split_ifs at hn with hex
          injection hn with he
          rw [← he]
          exact Nat.find_spec hex
        have step (i : ℕ) : out (i+1) - out i ≤ Real.exp maxClockLogRate / dep.rate :=
          output_period_le dep p r i
        have dt : D - Real.exp maxClockLogRate / dep.rate ≤
            (out j + out (j+1) - out k - out (k+1)) / 2 := by
          linarith only [hstart, hcut j hj.1 hj.2, step k, step j]
        have dv : |v' - v| ≤ (1 + kn.speedBound) * Real.exp (2 * maxClockLogRate) -
            (1 - kn.speedBound) * Real.exp (-2 * maxClockLogRate) := by
          rw [abs_sub_le_iff]
          exact ⟨sub_le_sub (bounds hv').2 (bounds hv).1, sub_le_sub (bounds hv).2 (bounds hv').1⟩
        rw [drain_cap_real]
        refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_left (sq_nonneg (v'-v))
          (sub_pos.mpr hd) dt).trans (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hd).le))
        rw [← sq_abs (v' - v)]
        exact pow_le_pow_left₀ (abs_nonneg _) dv 2

/-- The complete roughness sum over any scored set is bounded by the
resolved sum and one speed-range allowance if there is a pending step.
The denominator grows with the drain even across an arbitrarily long outage. -/
theorem unifiedTightSolution_roughness_le_drain [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R)
    (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
    (p : UnifiedSpace H R) (r : Fin R) (T D : Time) (I : Finset ℕ)
    (hd : Real.exp maxClockLogRate / dep.rate < D) :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    let pending := unresolvedSteps (w.speaker r).out (f r) T D I
    (∑ k ∈ I, w.roughnessCost f r k) ≤ (∑ k ∈ I \ pending, w.roughnessCost f r k) +
      if pending.Nonempty then ENNReal.ofReal (TraceObjectives.roughnessDrainCap dep.rate
        kn.speedBound D) else 0 := by
  intro w f pending
  have hsub : pending ⊆ I := filter_subset _ _
  rw [← sum_sdiff hsub (f := w.roughnessCost f r)]
  refine add_le_add le_rfl ?_
  split
  next h =>
    obtain ⟨k, hk'⟩ := h
    have huniq := card_le_one.mp (unresolvedSteps_card_le_one dep p r (f r) T D I hd)
    have he : pending = {k} := eq_singleton_iff_unique_mem.mpr ⟨hk', fun j hj => huniq j hj k hk'⟩
    rw [he, sum_singleton]
    exact roughness_at_cut_le dep la c hk p r T D I hd k hk'
  next h =>
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty]

end Unisono.Solutions.Tight
