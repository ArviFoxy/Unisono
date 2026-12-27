-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Overflow
public import Unisono.Solutions.Adaptive.UnifiedTightService
public import Unisono.Solutions.Adaptive.UnifiedTightInputLoss

/-!
# Expected credit for accepted playback

Charge every output to silence once. Return its price if the receiver's
checks accept it. Before passing to a rate, deduct the whole-frame
restart allowance and all five remaining costs on the same prefix.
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
private theorem silence_eq (T : Time) (p : UnifiedSpace H R) :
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
      c.missed * w.accruedOutputs (fun r k => missedAt (f r) k) T := by
    dsimp only [World.accruedCost, nonMissPrefix, w, f]
    rw [add_right_comm]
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
private theorem silencePrefix_finite (T : Time) : silencePrefix dep la c T ≠ ⊤ := by
  intro ht
  apply (unified_silence_avgExpectedCost_lt_top dep la c).ne
  change limsup (fun t => silencePrefix dep la c t / ENNReal.ofReal t) atTop = ⊤
  refine (limsup_congr (v := fun _ => ⊤) ?_).trans (limsup_const ⊤)
  filter_upwards [eventually_ge_atTop T] with t h
  have hle : silencePrefix dep la c T ≤ silencePrefix dep la c t :=
    lintegral_mono fun p => (W p).accruedCost_monotone _ c h
  rw [ht] at hle
  rw [top_unique hle, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

private theorem earned_le (T : Time) :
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
samples, interruptions, synchronization, latency, tracking and roughness. -/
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
from average silence. No convergence assumption on any of the six
components, nor interchange of time limit and prior integral. -/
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
per completed break, plus clock stretch on skips and the gap itself. -/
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
        (if IsResumeStep f k then 1+3*a else 0) := by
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
    rw [ite_eq_left hr,hz,Nat.sub_zero,Nat.cast_one,add_assoc,add_assoc]
    refine add_le_add le_rfl ?_
    rw [missedAt_succ_of_prev_lt hy hmono,ite_eq_left hr.2.2.1]
    have hne : j-i ≠ 0 := hgap ▸ hg
    simp only [extraCapAt,resumeDropAt,hgap,ite_eq_right hne,
      show priorPlay f (j+1) = i from rfl,
      show Nat.findGreatest (fun t => (f t).isSome = true) j = i from rfl,
      hx,hy,Option.getD_some]
    rw [← add_assoc]
    exact h

/-- The clock stretch on the unknown skipped distance contributes a
single excess. Two more excesses cover the elapsed silent intervals. -/
def restartFactor : ℝ≥0 := ⟨1 + 3 * clockExcess, by have := excess_nonneg; positivity⟩

private theorem sum_rounding (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let w := W p
    let f := (S).plays w la r
    let z := fun k => (outputCheck dep la c hk p r k).minimum
    (∑ _ ∈ range K, (1 : ℝ≥0∞)) + (∑ k ∈ range K, (extraCapAt dep w r f k : ℝ≥0∞)) ≤
      (∑ k ∈ range K, ((1-z k : ℕ) : ℝ≥0∞)) + restartFactor *
        ((∑ k ∈ range K, (missedAt f k : ℝ≥0∞)) + ∑ k ∈ range K, (discontinuityAt f k : ℝ≥0∞)) := by
  intro w f z
  let a := (clockExcess : ℝ)
  let M := ∑ k ∈ range K, missedAt f k
  let D := ∑ k ∈ range K, discontinuityAt f k
  let N := ((range K).filter (fun k => IsResumeStep f k)).card
  let G := ∑ k ∈ range K, resumeGap f k
  have hg : G ≤ M := by
    refine (sum_resumeGap_le f K).trans (sum_le_sum fun k _ => ?_)
    split
    · rename_i hy
      exact (missedAt_of_none hy).ge
    · exact Nat.zero_le _
  have hn : N ≤ D := card_resumeSteps_le_sum_discontinuityAt f K
  have ha : 0 ≤ a := excess_nonneg
  have h := sum_le_sum (s := range K) (fun k _ => slot_rounding dep la c hk p r k)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
  have h' : (K : ℝ) + ↑(∑ k ∈ range K, extraCapAt dep w r f k) ≤
      ↑(∑ k ∈ range K, (1-z k)) + (1+3*a)*((M : ℝ)+D) := by
    have hb : (1+a)*(M : ℝ) + 2*a*G + N*(1+3*a) ≤ (1+3*a)*((M : ℝ)+D) := by
      have hr := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg : (G : ℝ) ≤ M)
        (show (0 : ℝ) ≤ 2*a by positivity)
      have hs := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (N : ℝ) ≤ D)
        (show (0 : ℝ) ≤ 1+3*a by positivity)
      linarith only [hr,hs]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_sum] at h
    rw [add_assoc,add_assoc] at h
    exact h.trans (add_le_add le_rfl (by rw [← add_assoc]; exact hb))
  have hs := ENNReal.ofReal_le_ofReal h'
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (Nat.cast_nonneg M) (Nat.cast_nonneg D),
    show ENNReal.ofReal (1+3*a) = (restartFactor : ℝ≥0∞) from
      @ENNReal.ofReal_coe_nnreal restartFactor] at hs
  simp only [ENNReal.ofReal_natCast] at hs
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_sum]
  exact hs

/-- Reprice exactly the same trajectory. This changes no decisions
and remains defined when either of the event prices is zero. -/
def restartPrices (c : Weights) : Weights :=
  { c with
    missed := c.missed * restartFactor
    discontinuities := c.discontinuities + c.missed * restartFactor }

private theorem prefix_rounding (T : Time) (p : UnifiedSpace H R) :
    (W p).accruedCost ((Z).plays (W p) la) c T + playbackDebit dep la c kn T p ≤
      (W p).accruedCost ((S).plays (W p) la) (restartPrices c) T + acceptedCredit dep la c hk T p := by
  let w := W p
  let f := (S).plays w la
  let z := fun r k => (outputCheck dep la c hk p r k).minimum
  have h : w.accruedOutputs (fun _ _ => 1) T +
        w.accruedOutputs (fun r k => extraCapAt dep w r (f r) k) T ≤
      w.accruedOutputs (fun r k => ((1-z r k : ℕ) : ℝ≥0∞)) T + restartFactor *
        (w.accruedOutputs (fun r k => missedAt (f r) k) T +
          w.accruedOutputs (fun r k => discontinuityAt (f r) k) T) := by
    have ho := unifiedWorld_output_exists dep p T
    simp only [w, World.accruedOutputs_eq_sum _ _ ho]
    rw [← mul_add,← mul_add,mul_left_comm (restartFactor : ℝ≥0∞),← mul_add]
    apply mul_le_mul_right
    rw [← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun r _ => sum_rounding dep la c hk p r _
  rw [silence_eq,playbackDebit,add_left_comm,← mul_add]
  refine (add_le_add le_rfl (mul_le_mul_right h _)).trans_eq ?_
  simp only [World.accruedCost,nonMissPrefix,acceptedCredit,restartPrices,ENNReal.coe_add,
    ENNReal.coe_mul,mul_add,add_mul,mul_assoc,z,f,w]
  ring

/-- The full-prior joint upper rate never exceeds the actual cost
repriced by the clock stretch on missed samples and at most that
same price on each break. This bounds the pessimism of the restart
calculation, independently of any forecast or service hypothesis. -/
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

/-- Relative loss of precision for positive break price. This compares
the upper rate with the *same controller*, not with the Bayes optimum. -/
def restartRatio (c : Weights) : ℝ≥0 :=
  max restartFactor (1 + c.missed * restartFactor / c.discontinuities)

theorem jointRate_le_ratio (hd : 0 < c.discontinuities) :
    jointRate dep la c hk ≤ (restartRatio c : ℝ≥0∞) *
      (S).avgExpectedCost unifiedMeasure (W) la c := by
  let ρ := restartRatio c
  have h1 : 1 ≤ ρ := le_max_of_le_right (le_add_of_nonneg_right zero_le)
  have hm : (restartPrices c).missed ≤ ρ * c.missed :=
    (mul_comm c.missed restartFactor).le.trans (mul_le_mul_left (le_max_left ..) _)
  have hb : (restartPrices c).discontinuities ≤ ρ * c.discontinuities := by
    rw [← div_le_iff₀ hd,restartPrices,add_div,div_self hd.ne']
    exact le_max_right ..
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
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (scale _ _) (scale _ _)) (scale _ _)) (scale _ _)) (h _ _ hm _)) (h _ _ hb _)

end Restart
end Unisono.Solutions.Tight.Bellman
