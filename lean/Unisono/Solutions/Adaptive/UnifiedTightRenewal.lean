-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedAlgKernel
public import Unisono.Solutions.Adaptive.UnifiedFullPriorMoments
public import Unisono.Solutions.Adaptive.UnifiedFullPriorTail

/-!
# Pricing a retained command when switch intensities vary

The renewal price multiplies the sender's reserve in the coordination
and outstanding fill bounds. The five hazards are those of the two
distinct endpoint hosts, the forward link, the channel and the target.
Only the supplied population enters the price. The comparison integrates
over the actual hyperprior and makes no claim of independence between
a committed command and the network that generated its feedback.
-/

@[expose] public noncomputable section

set_option linter.concreteInstances false
namespace Unisono.Solutions.Tight.Renewal
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : ℕ}

private def coord (i j : H) : Fin 5 → HyperCoord H R :=
  ![.swHostRateG i, .swHostRateG j, .swLinkRateG i j, .swChannelRateG, .swTargetRateG]

private def draw (i j : H) : Fin 5 → HyperSpace H R → ℝ :=
  ![fun θ => θ (.swHostRateG i), fun θ => θ (.swHostRateG j),
    fun θ => θ (.swLinkRateG i j), fun θ => θ .swChannelRateG, fun θ => θ .swTargetRateG]

private theorem draw_measurable (i j : H) (k : Fin 5) :
    Measurable (draw (R := R) i j k) := by
  fin_cases k <;> exact measurable_pi_apply _

private theorem draw_law (i j : H) (k : Fin 5) :
    HasLaw (draw (R := R) i j k) (gaussianReal 0 1) hyperMeasure := by
  fin_cases k <;> exact hasLaw_hyperCoord_fp _

private theorem draw_independent {i j : H} (h : i ≠ j) :
    iIndepFun (draw (R := R) i j) hyperMeasure := by
  have hi : Function.Injective (coord (R := R) i j) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [coord, h, h.symm]
  let read : (k : Fin 5) → (coord (R := R) i j k).Val → ℝ :=
    fun k => match k with
    | 0 => fun x => x
    | 1 => fun x => x
    | 2 => fun x => x
    | 3 => fun x => x
    | 4 => fun x => x
  have hm (k : Fin 5) : Measurable (read k) := by fin_cases k <;> exact measurable_id
  have he : draw (R := R) i j = fun k θ => read k (θ (coord i j k)) := by
    funext k θ
    fin_cases k <;> rfl
  rw [he]
  exact (iIndepFun_hyperCoords_fp.precomp hi).comp read hm

private theorem exp_sum {i j : H} (h : i ≠ j) (a : Fin 5 → ℝ) (b : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
      (Real.exp (b + ∑ k, a k * draw i j k θ)) ∂hyperMeasure =
      ENNReal.ofReal (Real.exp (b + ∑ k, (a k)^2 / 2)) := by
  let Y (k : Fin 5) (θ : HyperSpace H R) :=
    ENNReal.ofReal (Real.exp (a k * draw i j k θ))
  have hm (k) : Measurable (Y k) :=
    (measurable_const.mul (draw_measurable i j k)).exp.ennreal_ofReal
  have hind : iIndepFun Y hyperMeasure :=
    (draw_independent h).comp (fun k x => ENNReal.ofReal (Real.exp (a k * x)))
      (fun _ => (measurable_const.mul measurable_id).exp.ennreal_ofReal)
  have hp (f : Fin 5 → ℝ) :
      ENNReal.ofReal (Real.exp (b + ∑ k, f k)) =
      ENNReal.ofReal (Real.exp b) * ∏ k, ENNReal.ofReal (Real.exp (f k)) := by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le)]
  simp_rw [hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finset_prod_of_iIndepFun_tail (fun k => (hm k).aemeasurable) hind]
  exact congrArg (_ * ·) (prod_congr rfl fun k _ => lintegral_exp_of_hasLaw_gaussian
    (draw_law (R := R) i j k) (a k))

variable [pop : WorldPrior ℝ]

def law : Fin 5 → Scale ℝ :=
  ![pop.hostSwitchRate, pop.hostSwitchRate, pop.linkSwitchRate,
    pop.channelSwitchRate, pop.targetSwitchRate]

def sigma (k : Fin 5) := (law k).logSd
/-- Variance of the common Gaussian component of the five log intensities. -/
def renewalVariance : ℝ := 1 / ∑ k, 1 / ((sigma k)^2)

private def shift (k : Fin 5) : ℝ := -renewalVariance / sigma k
private def mu (k : Fin 5) := Real.log (law k).median
private def mean (k : Fin 5) := Real.exp (mu k + (sigma k)^2 / 2)

private theorem sum_mean : ∑ k, mean k = (decisionRenewalRate : ℝ) := by
  have h : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  change mean 0 + (mean 1 + (mean 2 + (mean 3 + mean 4))) =
    ((Real.exp (mu 0 + sigma 0 * (sigma 0 / (sQ 2 1 : ℝ))) +
      Real.exp (mu 1 + sigma 1 * (sigma 1 / (sQ 2 1 : ℝ)))) +
      (Real.exp (mu 2 + sigma 2 * (sigma 2 / (sQ 2 1 : ℝ))) +
       Real.exp (mu 3 + sigma 3 * (sigma 3 / (sQ 2 1 : ℝ))))) +
       Real.exp (mu 4 + sigma 4 * (sigma 4 / (sQ 2 1 : ℝ)))
  simp only [h, mean, sq, mul_div_assoc, add_assoc]

private theorem sigma_pos [support : TimingSupport pop] (k : Fin 5) : 0 < sigma k := by
  apply support.positive
  fin_cases k <;> simp [sigma, law, WorldPrior.positiveInputs]

private theorem shift_sq [TimingSupport pop] : ∑ k, (shift k)^2 = (renewalVariance : ℝ) := by
  have h (k) : shift k ^ 2 = (renewalVariance : ℝ)^2 * (1 / ((sigma k)^2)) := by
    rw [shift, div_pow, neg_sq, mul_one_div]
  simp_rw [h]
  rw [← mul_sum, renewalVariance]
  have hpos : 0 < ∑ k, 1 / sigma k ^ 2 :=
    sum_pos (fun k _ => one_div_pos.mpr (pow_pos (sigma_pos k) _)) univ_nonempty
  field_simp

private def tilt (i j : H) (θ : HyperSpace H R) :=
  Real.exp (-(renewalVariance : ℝ) / 2 + ∑ k, shift k * draw i j k θ)

private theorem tilt_mean [TimingSupport pop] {i j : H} (h : i ≠ j) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (tilt i j θ) ∂hyperMeasure = 1 := by
  unfold tilt
  rw [exp_sum h, ← sum_div, shift_sq, neg_div, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

private def switched (i j : H) (k : Fin 5) (θ : HyperSpace H R) :=
  Real.exp (mu k + sigma k * draw i j k θ)

private def total (i j : H) (θ : HyperSpace H R) := ∑ k, switched i j k θ

private theorem tilted_moment [TimingSupport pop] {i j : H} (h : i ≠ j) (k : Fin 5) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (switched i j k θ * tilt i j θ ^ 2) ∂hyperMeasure =
      ENNReal.ofReal (mean k * Real.exp (-renewalVariance)) := by
  let a := fun l => 2 * shift l + if l = k then sigma k else 0
  have hx (θ : HyperSpace H R) : switched i j k θ * tilt i j θ ^ 2 =
      Real.exp (mu k - renewalVariance + ∑ l, a l * draw i j l θ) := by
    have hy (l) : a l * draw i j l θ = 2 * (shift l * draw i j l θ) +
        if l = k then sigma k * draw i j k θ else 0 := by
      by_cases hl : l = k <;> simp only [a, hl, ↓reduceIte] <;> ring
    simp_rw [hy]
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum, switched, tilt,
      ← Real.exp_natCast_mul, ← Real.exp_add, Nat.cast_ofNat]
    congr 1
    ring
  have ha (l) : a l ^ 2 = 4 * (shift l)^2 +
      if l = k then (sigma k)^2 - 4 * (renewalVariance : ℝ) else 0 := by
    by_cases hl : l = k
    · have he : shift k * sigma k = -(renewalVariance : ℝ) :=
        div_mul_cancel₀ _ (sigma_pos k).ne'
      simp only [hl, a, ↓reduceIte]
      nlinarith only [he]
    simp only [a, hl, ↓reduceIte]
    ring
  simp_rw [hx]
  rw [exp_sum h, ← sum_div]
  simp_rw [ha]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum, shift_sq, mean,
    ← Real.exp_add]
  congr 2
  ring

private theorem tilt_measurable (i j : H) :
    Measurable (tilt (R := R) i j) :=
  (measurable_const.add (Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (draw_measurable i j k))).exp

private theorem switched_measurable (i j : H) (k : Fin 5) :
    Measurable (switched (R := R) i j k) :=
  (measurable_const.add (measurable_const.mul (draw_measurable i j k))).exp

private theorem total_moment {i j : H} (w : HyperSpace H R → ℝ) (b : ℝ)
    (hw : Measurable w) (hn : ∀ θ, 0 ≤ w θ) (hb : 0 ≤ b)
    (h : ∀ k, ∫⁻ θ, ENNReal.ofReal (switched i j k θ * w θ) ∂hyperMeasure =
      ENNReal.ofReal (mean k * b)) :
    ∫⁻ θ, ENNReal.ofReal (total i j θ * w θ) ∂hyperMeasure =
      ENNReal.ofReal (decisionRenewalRate * b) := by
  have hx (θ) (k) (_ : k ∈ univ) : 0 ≤ switched i j k θ * w θ :=
    mul_nonneg (Real.exp_pos _).le (hn θ)
  unfold total
  simp_rw [sum_mul, ENNReal.ofReal_sum_of_nonneg (hx _)]
  rw [lintegral_finsetSum (f := fun k θ => ENNReal.ofReal (switched i j k θ * w θ))
    _ fun k _ => ((switched_measurable i j k).mul hw).ennreal_ofReal]
  simp_rw [h]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg
    (show 0 ≤ mean k from (Real.exp_pos _).le) hb), ← sum_mul, sum_mean]

private theorem total_mean (i j : H) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (total i j θ) ∂hyperMeasure =
      ENNReal.ofReal decisionRenewalRate := by
  have he (k) : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (switched i j k θ) ∂hyperMeasure =
      ENNReal.ofReal (mean k) := by
    unfold switched mean
    simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exp_of_hasLaw_gaussian (draw_law i j k)]
  simpa only [mul_one] using total_moment (i := i) (j := j)
    (fun _ : HyperSpace H R => 1) 1 measurable_const (fun _ => zero_le_one) zero_le_one
      (fun k => by simpa only [mul_one] using he k)

omit pop in
private theorem half_step {x : ℝ} (hx : 0 < x) :
    1 / 2 + 1 / x ≤ 1 / (1 - Real.exp (-x)) := by
  have h : Monotone (fun y : ℝ => y - 2 + (y + 2) * Real.exp (-y)) := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun y => ?_
    erw [(((hasDerivAt_id' y).sub_const 2).add
      (((hasDerivAt_id' y).add_const 2).mul (hasDerivAt_id' y).neg.exp)).deriv]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) (Real.exp_pos (-y)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
    simp only [Pi.neg_apply]
    linarith only [he]
  have he := h hx.le
  simp only [neg_zero, Real.exp_zero] at he
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  field_simp
  linarith only [he]

omit pop in
private theorem odds_eq {x : ℝ} (hx : 0 < x) :
    renewalOdds x = x / (1 - Real.exp (-x)) - 1 := by
  have ha := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hl := mul_le_mul_of_nonneg_left (half_step hx) hx.le
  rw [mul_add, ← mul_div_assoc x 1 x, mul_one, div_self hx.ne', ← mul_div_assoc x 1 (1-Real.exp (-x)),
    mul_one, mul_comm x (1/2)] at hl
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at ht
  have hu : x / (1 - Real.exp (-x)) ≤ x+1 :=
    (div_le_iff₀ ha).mpr (by linarith only [ht])
  have hh : (sQ 1 2 : ℝ) = 1 / 2 := by
    change ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = _
    norm_num
  change (if decide (0 < 1 - Real.exp (-x)) then
    min x (max (sQ 1 2 * x) (x / (1 - Real.exp (-x)) - 1)) else _) = _
  rw [ite_eq_left (decide_eq_true ha), hh, max_eq_right (le_sub_iff_add_le.mpr hl),
    min_eq_right (sub_le_iff_le_add.mpr hu)]

private theorem path_pos : 0 < (pathRenewalRate : ℝ) :=
  add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- Report weight before conversion to an integer count. The
survival factor averages over the next round at the mean path
intensity. It does not condition on a sampled intensity or history. -/
theorem forecastWeight_eq (p : DerivedParams ℝ) (hd : 0 < p.knobs.ermRoundDur) (n : ℕ) :
    let x := (pathRenewalRate : ℝ) * p.knobs.ermRoundDur
    forecastWeight p n =
      (n : ℝ) / ((n + max 1 p.knobs.priorBlocks : ℕ) : ℝ) * ((1 - Real.exp (-x)) / x) := by
  intro x
  let v := (n : ℝ) / ((n + max 1 p.knobs.priorBlocks : ℕ) : ℝ)
  have hx : 0 < x := mul_pos path_pos hd
  change v / (1 + renewalOdds x) = _
  rw [odds_eq hx, add_sub_cancel, div_div_eq_mul_div, mul_div_assoc v]

private theorem weight_interval (p : DerivedParams ℝ)
    (hd : 0 < p.knobs.ermRoundDur) {n : ℕ} (hn : 0 < n) :
    forecastWeight p n ∈ Set.Ioc 0 ((n : ℝ) / ((n + max 1 p.knobs.priorBlocks : ℕ) : ℝ)) := by
  let x := (pathRenewalRate : ℝ) * p.knobs.ermRoundDur
  let v := (n : ℝ) / ((n + max 1 p.knobs.priorBlocks : ℕ) : ℝ)
  have hx : 0 < x := mul_pos path_pos hd
  have hv : 0 < v := by unfold v; positivity
  rw [forecastWeight_eq p hd]
  exact ⟨mul_pos hv (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))) hx),
    mul_le_of_le_one_right hv.le ((div_le_one hx).mpr (by linarith only [Real.add_one_le_exp (-x)]))⟩

omit pop in
private theorem count_interval {n k : ℕ} (hn : 0 < n) {w : ℝ}
    (hw : w ∈ Set.Ioc 0 ((n : ℝ) / ((n+k : ℕ) : ℝ))) :
    let d := ((n + lowerModelCount k n w : ℕ) : ℝ)
    n / (d+1) ≤ w ∧ w ≤ n / d := by
  intro d
  let b := ((n+k : ℕ) : ℝ)
  let z := (n : ℝ) / w
  have hb : 0 < b := by unfold b; positivity
  have hz : b ≤ z := (le_div_iff₀ hw.1).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ hb).mp hw.2)
  have he : d = b + ⌊z-b⌋₊ := by
    change ((n + (k + ⌊max 0 (z-b)⌋₊) : ℕ) : ℝ) = _
    rw [max_eq_right (sub_nonneg.mpr hz), ← Nat.add_assoc, Nat.cast_add]
  have hlo : d ≤ z := by rw [he]; linarith only [Nat.floor_le (sub_nonneg.mpr hz)]
  have hhi : z ≤ d+1 := by rw [he]; linarith only [Nat.lt_floor_add_one (z-b)]
  have hp : 0 < d := Nat.cast_pos.mpr (by omega)
  have h₀ := (le_div_iff₀ hw.1).mp hlo
  have h₁ := (div_le_iff₀ hw.1).mp hhi
  rw [mul_comm] at h₀
  rw [mul_comm] at h₁
  exact ⟨(div_le_iff₀ (by positivity)).mpr h₁, (le_div_iff₀ hp).mpr h₀⟩

omit pop in
private theorem nearest_error {n k : ℕ} (hn : 0 < n) {w : ℝ}
    (hw : w ∈ Set.Ioc 0 ((n : ℝ) / ((n+k : ℕ) : ℝ))) :
    let l := lowerModelCount k n w
    let d := ((n+l : ℕ) : ℝ)
    let y := (n : ℝ) / ((n + nearestModelCount k n w : ℕ) : ℝ)
    |y-w| ≤ n/(2*(d*(d+1))) ∧
      ∀ m : ℕ, |y-w| ≤ |(n : ℝ) / ((n+m : ℕ) : ℝ) - w| := by
  intro l d y
  have hp : 0 < d := Nat.cast_pos.mpr (by omega)
  have hstep : (n : ℝ) / d - n / (d+1) = n / (d*(d+1)) := by field_simp; ring
  have hl : ((n + (l+1) : ℕ) : ℝ) = d+1 := by rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
  have hi : n / (d+1) ≤ w ∧ w ≤ n / d := count_interval hn hw
  have heq : y = if w+w < n/d + n/(d+1) then n/(d+1) else n/d := by
    change (n : ℝ) / ((n + (if decide (w+w < n/d + n/((n + (l+1) : ℕ) : ℝ)) then
      l+1 else l) : ℕ) : ℝ) = _
    simp only [hl, decide_eq_true_eq]
    split
    · rw [hl]
    · rfl
  have he : |y-w| ≤ (n : ℝ)/d-w ∧ |y-w| ≤ w-n/(d+1) := by
    rw [heq]
    split
    next h =>
      rw [abs_of_nonpos (sub_nonpos.mpr hi.1)]
      constructor <;> linarith only [h]
    next h =>
      rw [abs_of_nonneg (sub_nonneg.mpr hi.2)]
      constructor <;> linarith only [h]
  constructor
  · rw [mul_comm (2 : ℝ), ← div_div, ← hstep]
    linarith only [he.1,he.2]
  intro m
  rcases Nat.lt_or_ge l m with hm | hm
  · have h : d+1 ≤ ((n+m : ℕ) : ℝ) := by
      rw [← hl]; exact Nat.cast_le.mpr (Nat.add_le_add_left hm n)
    have h' := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) h
    rw [abs_sub_comm ((n : ℝ) / ((n+m : ℕ) : ℝ)) w]
    exact he.2.trans ((sub_le_sub_left h' _).trans (le_abs_self _))
  · have h : ((n+m : ℕ) : ℝ) ≤ d := Nat.cast_le.mpr (Nat.add_le_add_left hm n)
    have h' := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) h
    exact he.1.trans ((sub_le_sub_right h' _).trans (le_abs_self _))

private theorem effective_count [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) (hr : cfg.host r ≠ cfg.sender) {n : ℕ} (hn : 0 < n) :
    max 1 (forecastBlocks cfg p r n) =
      nearestModelCount (max 1 p.knobs.priorBlocks) n (forecastWeight p n) := by
  simp only [forecastBlocks,decide_eq_false hr,beq_eq_false_iff_ne.mpr hn.ne',
    Bool.false_or,Bool.false_eq_true,↓reduceIte]
  apply max_eq_right
  unfold nearestModelCount lowerModelCount
  dsimp only
  split <;> omega

/-- The implemented weight is within half a reciprocal step of the
fractional weight at each nonempty remote decision. -/
theorem forecastBlocks_weight [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) (hr : cfg.host r ≠ cfg.sender) (hd : 0 < p.knobs.ermRoundDur)
    {n : ℕ} (hn : 0 < n) :
    let d := ((n + lowerModelCount (max 1 p.knobs.priorBlocks) n (forecastWeight p n) : ℕ) : ℝ)
    |(n : ℝ) / ((n + max 1 (forecastBlocks cfg p r n) : ℕ) : ℝ) - forecastWeight p n| ≤
      n / (2*(d*(d+1))) := by
  rw [effective_count cfg p r hr hn]
  exact (nearest_error hn (weight_interval p hd hn)).1

/-- For the sender's forecast, no other integer model count gives
a smaller absolute error in the share assigned to the reports. -/
theorem forecastBlocks_nearest [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) (hr : cfg.host r ≠ cfg.sender) (hd : 0 < p.knobs.ermRoundDur)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    |(n : ℝ) / ((n + max 1 (forecastBlocks cfg p r n) : ℕ) : ℝ) - forecastWeight p n| ≤
      |(n : ℝ) / ((n+m : ℕ) : ℝ) - forecastWeight p n| := by
  rw [effective_count cfg p r hr hn]
  exact (nearest_error hn (weight_interval p hd hn)).2 m

omit pop in
/-- Integrate an affine lower estimate without requiring any upper
moment of the duration being bounded. -/
private theorem affine {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f w z : Ω → ℝ} {b a c m : ℝ}
    (hf : ∀ θ, 0 ≤ f θ) (hw : ∀ θ, 0 ≤ w θ) (hz : ∀ θ, 0 ≤ z θ)
    (hm : Measurable z) (hb : 0 ≤ b) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ew : ∫⁻ θ, ENNReal.ofReal (w θ) ∂P = 1)
    (ez : ∫⁻ θ, ENNReal.ofReal (z θ) ∂P = ENNReal.ofReal m)
    (h : ∀ θ, b + a * w θ ≤ f θ + c * z θ) :
    ENNReal.ofReal (b + a) ≤ (∫⁻ θ, ENNReal.ofReal (f θ) ∂P) +
      ENNReal.ofReal c * ENNReal.ofReal m := by
  have hh := lintegral_mono (μ := P)
    (f := fun θ => ENNReal.ofReal (b + a * w θ))
    (g := fun θ => ENNReal.ofReal (f θ + c * z θ))
    (fun θ => ENNReal.ofReal_le_ofReal (h θ))
  simp_rw [ENNReal.ofReal_add hb (mul_nonneg ha (hw _)),
    ENNReal.ofReal_add (hf _) (mul_nonneg hc (hz _)),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hc] at hh
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ew, mul_one,
    lintegral_add_right _ (show Measurable (fun θ => ENNReal.ofReal c * ENNReal.ofReal (z θ))
      from measurable_const.mul hm.ennreal_ofReal),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ez] at hh
  rwa [ENNReal.ofReal_add hb ha]

private def duration (d : ℝ) (i j : H) (θ : HyperSpace H R) : ℝ :=
  1 / (1 - Real.exp (-(d * total i j θ)))

private theorem total_pos (i j : H) (θ : HyperSpace H R) : 0 < total i j θ :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

private theorem rate_pos : 0 < (decisionRenewalRate : ℝ) := by
  rw [← sum_mean]
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

private theorem duration_pos {d : ℝ} (hd : 0 < d) (i j : H) (θ : HyperSpace H R) :
    0 < duration d i j θ :=
  one_div_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos hd (total_pos i j θ)))))

private theorem mixed_rounds [TimingSupport pop] {i j : H} (h : i ≠ j)
    {d : ℝ} (hd : 0 < d) :
    let m := decisionRenewalRate * Real.exp (-renewalVariance)
    ENNReal.ofReal (1/2 + 1/(d*m)) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (duration d i j θ) ∂hyperMeasure := by
  intro m
  have hm : 0 < m := mul_pos rate_pos (Real.exp_pos _)
  let z (θ : HyperSpace H R) := total i j θ * tilt i j θ ^ 2
  have hz (θ) : 0 ≤ z θ := mul_nonneg (total_pos i j θ).le (sq_nonneg _)
  have hzm : Measurable z :=
    (Finset.measurable_sum _ fun k _ => switched_measurable i j k).mul
      ((tilt_measurable i j).pow_const 2)
  have ez : ∫⁻ θ, ENNReal.ofReal (z θ) ∂hyperMeasure = ENNReal.ofReal m :=
    total_moment _ _ ((tilt_measurable i j).pow_const 2) (fun _ => sq_nonneg _)
      (Real.exp_pos _).le (tilted_moment h)
  let A := 1 / (d*m)
  have ha : 0 < A := by unfold A; positivity
  have hp (θ : HyperSpace H R) :
      1/2 + 2*A*tilt i j θ ≤ duration d i j θ + (A/m) * z θ := by
    have hl := total_pos i j θ
    refine le_trans ?_ (add_le_add (half_step (mul_pos hd hl)) le_rfl)
    unfold A z
    field_simp
    nlinarith only [sq_nonneg (total i j θ * tilt i j θ - m)]
  have he := affine (fun θ => (duration_pos hd i j θ).le) (fun _ => (Real.exp_pos _).le)
    hz hzm (by norm_num) (by positivity) (div_nonneg ha.le hm.le) (tilt_mean h) ez hp
  rw [← ENNReal.ofReal_mul (div_nonneg ha.le hm.le), div_mul_cancel₀ _ hm.ne',
    show 1/2 + 2*A = (1/2 + A) + A by ring, ENNReal.ofReal_add (by positivity) ha.le] at he
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp he

omit pop in
private theorem mean_tangent {d x y : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    let r := 1 - Real.exp (-(d*x))
    let k := d * Real.exp (-(d*x)) / r^2
    1/r + k*x ≤ 1/(1 - Real.exp (-(d*y))) + k*y := by
  intro r k
  let t := 1 - Real.exp (-(d*y))
  have hr : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hd hx)))
  have ht : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hd hy)))
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(d*y) - -(d*x)))
    (Real.exp_pos (-(d*x))).le
  rw [← Real.exp_add, add_sub_cancel] at h
  have hu : t ≤ r + d * Real.exp (-(d*x)) * (y-x) := by
    unfold r t
    linarith only [h]
  change 1/r + k*x ≤ 1/t + k*y
  unfold k
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hu ht.le, sq_nonneg (t-r)]

private theorem mean_rounds (i j : H) {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (1 / (1 - Real.exp (-(d*decisionRenewalRate)))) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (duration d i j θ) ∂hyperMeasure := by
  let m : ℝ := decisionRenewalRate
  let r := 1 - Real.exp (-(d*m))
  let k := d * Real.exp (-(d*m)) / r^2
  have hm : 0 < m := rate_pos
  have hr : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hd hm)))
  have hk : 0 < k := by unfold k; positivity
  have hp (θ : HyperSpace H R) :
      1/r + k*m*(1 : ℝ) ≤ duration d i j θ + k*total i j θ := by
    rw [mul_one]
    exact mean_tangent hd hm (total_pos i j θ)
  have he := affine (fun θ => (duration_pos hd i j θ).le) (fun _ => zero_le_one)
    (fun θ => (total_pos i j θ).le)
    (Finset.measurable_sum _ fun k _ => switched_measurable i j k)
    (one_div_pos.mpr hr).le (mul_pos hk hm).le hk.le (by simp) (total_mean i j) hp
  rw [← ENNReal.ofReal_mul hk.le,
    ENNReal.ofReal_add (one_div_pos.mpr hr).le (mul_pos hk hm).le] at he
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp he

/-- Independent Poisson switches with conditional total intensity Λ
give 1/(1-exp(-d Λ)) expected round starts before the next switch,
including the current one. This is a prior duration at a fixed time,
not a posterior duration after seeing an alarm or feedback. -/
def priorRounds (d : ℝ) (i j : H) (ω : UnifiedSpace H R) : ℝ :=
  let θ := extractHyper ω.1
  let rate := PathSample.hostSwRate θ i + PathSample.hostSwRate θ j +
    PathSample.linkSwRate θ i j + PathSample.chSwRate θ + PathSample.targetSwRate θ
  1 / (1 - Real.exp (-(d * rate)))

/-- The sender uses the mean-rate horizon. The second lower bound
quantifies how much longer the prior duration can be when rates vary.
Both estimates use only public parameters, even on a remote path. -/
theorem price_horizon_le [TimingSupport pop] (p : DerivedParams ℝ)
    (hd : 0 < p.knobs.ermRoundDur) {i j : H} (h : i ≠ j) :
    retentionShare p ∈ Set.Ioo (0 : ℝ) 1 ∧
      ENNReal.ofReal (max (1 / retentionShare p)
        (1/2 + 1 / (p.knobs.ermRoundDur * (decisionRenewalRate * Real.exp (-renewalVariance))))) ≤
        ∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal (priorRounds p.knobs.ermRoundDur i j ω)
          ∂unifiedMeasure := by
  let d := p.knobs.ermRoundDur
  let a : ℝ := decisionRenewalRate
  have hu := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hd rate_pos)))
  have he : retentionShare p = 1 - Real.exp (-(d*a)) := by
    rw [mul_comm d a]
    exact max_eq_right (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg rate_pos.le hd.le))))
  refine ⟨?_, ?_⟩
  · rw [he]
    exact ⟨hu, sub_lt_self _ (Real.exp_pos _)⟩
  have eq (ω : UnifiedSpace H R) : priorRounds d i j ω = duration d i j ω.1 := by
    unfold duration total
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    change 1 / (1 - Real.exp (-(d * (switched i j 0 ω.1 + switched i j 1 ω.1 +
      switched i j 2 ω.1 + switched i j 3 ω.1 + switched i j 4 ω.1)))) = _
    simp only [add_assoc]
    rfl
  have ht : Measurable (total (R := R) i j) :=
    Finset.measurable_sum _ fun k _ => switched_measurable i j k
  have hm : Measurable (duration (R := R) d i j) := by unfold duration; fun_prop
  change _ ≤ ∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal (priorRounds d i j ω) ∂unifiedMeasure
  simp_rw [eq]
  rw [unifiedMeasure, lintegral_prod (fun ω : UnifiedSpace H R => ENNReal.ofReal (duration d i j ω.1))
    (hm.comp measurable_fst).ennreal_ofReal.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [he, ENNReal.ofReal_max]
  exact max_le (mean_rounds i j hd) (mixed_rounds h hd)

end Unisono.Solutions.Tight.Renewal
