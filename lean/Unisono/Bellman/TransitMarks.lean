-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.TransitMoments
public import Unisono.Solutions.Adaptive.UnifiedTightRisk
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Bellman.Forward

/-!
# Wire delay before a block deadline

Account for just one draw at each random clock. Release and kernel
arrival can depend on all earlier draws. The retry count and loss
indicator need no independence from each other.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Transit
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorld.PathSample Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}
local notation "U" => UnifiedSpace H R

section Backoff

/-- Each failure increments the previous backoff, it does not add a
second copy of the whole slot multiplier. -/
private def slots (p : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, u => slots p n u + if u < p^(n+1) then 2^(n-1) else 0

private theorem slots_meas (p : ℝ) (n : ℕ) : Measurable (slots p n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)

private theorem slots_nonneg (p : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ slots p n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [slots]
    exact add_nonneg ih (by split <;> positivity)

private theorem slots_full {p u : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ)
    (hu : u < p^(n+1)) : slots p (n+1) u = 2^n := by
  induction n with
  | zero => simp only [slots, ite_eq_left hu, zero_add, Nat.zero_sub]
  | succ n ih =>
    rw [slots, ite_eq_left hu, ih (hu.trans_le (pow_le_pow_of_le_one hp hp' (Nat.le_succ _))),
      Nat.add_sub_cancel, pow_succ (2:ℝ) n, mul_two]

private theorem slots_dominate {p v : ℝ} (hp : 0 ≤ p) (hv : p ≤ v) (hv' : v ≤ 1)
    (n : ℕ) (u : ℝ) : (macSteps p u n).2.2 ≤ slots v n u := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [macSteps_next]
    split
    · next hu =>
      exact (slots_full (hp.trans hv) hv' n
        (hu.trans_le (pow_le_pow_left₀ hp hv _))).symm.le
    rw [slots]
    exact ih.trans (le_add_of_nonneg_right (by split <;> positivity))

private theorem mean_step (p : ℝ) (n : ℕ) :
    (retryMean p n).1 = p^n ∧
    (retryMean p (n+1)).2 = (retryMean p n).2 + 2^(n-1) * p^(n+1) := by
  have hp (k : ℕ) : (retryMean p k).1 = p^k := by
    induction k with
    | zero => exact (pow_zero p).symm
    | succ k ih =>
      change (retryMean p k).1 * p = _
      rw [ih, pow_succ]
  refine ⟨hp n, ?_⟩
  change (retryMean p n).2 + (↑((2:ℕ)^(n-1)) : ℝ) * ((retryMean p n).1 * p) = _
  rw [hp n, Nat.cast_pow, Nat.cast_ofNat, pow_succ]

private theorem mean_slots {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    0 ≤ (retryMean p n).2 ∧
    (∫⁻ u, ENNReal.ofReal (slots p n u) ∂unitUniform) ≤ ENNReal.ofReal (retryMean p n).2 := by
  induction n with
  | zero =>
    change 0 ≤ (0:ℝ) ∧ (∫⁻ _ : ℝ, ENNReal.ofReal 0 ∂unitUniform) ≤ ENNReal.ofReal 0
    simp
  | succ n ih =>
    rw [(mean_step p n).2]
    have hx : (0:ℝ) ≤ 2^(n-1) := by positivity
    have hv := pow_nonneg hp (n+1)
    refine ⟨add_nonneg ih.1 (mul_nonneg hx hv), ?_⟩
    rw [ENNReal.ofReal_add ih.1 (mul_nonneg hx hv), ENNReal.ofReal_mul hx]
    refine le_trans ?_ (add_le_add ih.2 (mul_le_mul_right (unitUniform_Iio_le_fp (p^(n+1))) _))
    rw [← setLIntegral_const, ← lintegral_indicator measurableSet_Iio,
      ← lintegral_add_left (slots_meas p n).ennreal_ofReal]
    apply lintegral_mono
    intro u
    simp only [slots, Set.indicator, Set.mem_Iio]
    split
    · exact ENNReal.ofReal_add_le
    · simp only [add_zero, le_refl]

/-- A run of n+1 failed attempts contributes a factor p^(n+1).
The last quantity in the geometric sum is its smallest. -/
private theorem geometric_last {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℕ) :
    ((n:ℝ)+1) * p^n * (1-p) ≤ 1-p^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, pow_succ p (n+1)]
    refine (add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hu (Nat.le_succ n)) (by positivity))
        (sub_nonneg.mpr hu)) le_rfl).trans ?_
    linarith only [ih]

/-- Squaring and removing the odds leaves a quantity bounded by
p^(n+1) (1-p^(n+1)), which is at most a quarter. -/
private theorem sigmoid_run (z : ℝ) (n : ℕ) :
    Real.sigmoid z ^ (n+1) ≤ Real.exp (z/2) / (2 * Real.sqrt (n+1)) := by
  let p := Real.sigmoid z
  have hp := Real.sigmoid_nonneg z
  have h : ((n:ℝ)+1) * (p^(n+1))^2 * Real.exp (-z) ≤ 1/4 := by
    calc
      _ = p^(n+1) * (((n:ℝ)+1) * p^n * (1-p)) := by
        have he : p * Real.exp (-z) = 1-p :=
          (Real.sigmoid_mul_rexp_neg z).trans (Real.sigmoid_neg z)
        rw [← he, pow_succ p]
        ring
      _ ≤ p^(n+1) * (1-p^(n+1)) := mul_le_mul_of_nonneg_left
        (geometric_last hp (Real.sigmoid_le_one z) _) (pow_nonneg hp _)
      _ ≤ _ := by nlinarith only [sq_nonneg (p^(n+1) - 1/2)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt ((n:ℝ)+1))]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), pow_two (Real.exp _),
    ← Real.exp_add, add_halves]
  change (p^(n+1))^2 * _ ≤ _
  linarith only [h]

private theorem factor_step (p : ℝ) (n : ℕ) :
    (retryFactor p (n+1)).2 = (retryFactor p n).2 +
      2^(n-1) * (p^(n+1) / (2 * Real.sqrt ((n:ℝ)+1))) := by
  have hp (k : ℕ) : (retryFactor p k).1 = p^k := by
    induction k with
    | zero => exact (pow_zero p).symm
    | succ k ih =>
      change (retryFactor p k).1 * p = _
      rw [ih,pow_succ]
  change (retryFactor p n).2 + (↑((2:ℕ)^(n-1)) : ℝ) *
    (((retryFactor p n).1 * p) / ((1 + 1) * Real.sqrt ↑(n+1))) = _
  rw [hp n, Nat.cast_pow, Nat.cast_ofNat, pow_succ p, Nat.cast_succ, one_add_one_eq_two]

private theorem factor_nonneg {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : 0 ≤ (retryFactor p n).2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [factor_step]
    exact add_nonneg ih (by positivity)

private theorem mean_le_factor {p : ℝ} (hp : 0 ≤ p) (z : ℝ) (n : ℕ) :
    (retryMean (p * Real.sigmoid z) n).2 ≤ (retryFactor p n).2 * Real.exp (z/2) := by
  induction n with
  | zero => exact (zero_mul _).symm.le
  | succ n ih =>
    rw [(mean_step ..).2,factor_step,add_mul,mul_pow,mul_assoc (2^(n-1) : ℝ)]
    refine add_le_add ih (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sigmoid_run z n) (pow_nonneg hp _)

/-- Integrate the uniform retry mark with the slot and the attempt
probability held fixed. Loss and backoff can use the same mark. -/
private theorem retry_uniform [pop : WorldPrior ℝ] {p v : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hv : 0 ≤ v) :
    (∫⁻ u, ENNReal.ofReal (macRetryBackoff p u * v) ∂unitUniform) ≤
      ENNReal.ofReal ((retryMean p pop.retryLimit).2 * v) := by
  simp_rw [ENNReal.ofReal_mul' hv]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left ((lintegral_mono fun u => ENNReal.ofReal_le_ofReal
    (slots_dominate hp le_rfl hu pop.retryLimit u)).trans (mean_slots hp _).2) _

private theorem mod_cap (a x : ℝ) : a * Real.tanh x ≤ |a| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Streaming.abs_tanh_le_one _)

/-- Use the same network score in the two exponentials, without
assuming independence between the failure probability and slot length. -/
private theorem slot_product (a b d x y u v w z t l m : ℝ) :
    Real.exp ((a + b*x + d*y + u*Real.tanh v + w*Real.tanh z)/2) *
        Real.exp (l + t*x + m) ≤
    Real.exp ((a + |u| + |w|)/2) *
      (Real.exp (l + (t+b/2)*x + m) * Real.exp (d/2*y)) := by
  simp only [← Real.exp_add, Real.exp_le_exp]
  linarith only [mod_cap u v, mod_cap w z]

end Backoff

variable [pop : WorldPrior ℝ] [DecidableEq H] [support : TimingSupport pop]
  (dep : Deployment H R) {j : H} (hj : dep.sender ≠ j) (b : ℕ) (B : ℝ)
local notation "i" => dep.sender
local notation "T" => start dep b
local notation "Θ" p => extractHyper (Prod.fst p)
local notation "Ω" p => extractDyn (Prod.snd p)
local notation "S" => gate (R := R) dep.sender j B

include hj

private theorem worst_mean (pairs : ℕ) :
    Bound S (fun p => macRetryDelay (Θ p) (Ω p) i j (T p) (T p) 0 0 b)
      ((retryMean pop.failureCap pop.retryLimit).2 * linkAmplitude Real.pi B pairs pop.retrySlot) := by
  have hc := support.fractions pop.failureCap (by simp [WorldPrior.fractions])
  have ha := link_scale dep hj b B pairs LinkDraw.retrySlot pop.retrySlot
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  have he := ha.exponential (c := fun _ => .pktMacExp i j b)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ ω ω' h
      refine ⟨Iff.rfl, ?_, rfl⟩
      dsimp only [linkScale, start]
      rw [capture_mark (by trivial) dep b θ ω ω' h])
    (fun _ => exponential_mean)
  have hu := he.mark (c := fun _ => .pktMacU i j b)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ ω ω' h
      refine ⟨Iff.rfl, ?_, rfl⟩
      dsimp only [linkScale, start]
      rw [capture_mark (by trivial) dep b θ ω ω' h,
        h (.pktMacExp i j b) (by nofun)])
    (slots_meas pop.failureCap pop.retryLimit) (slots_nonneg _ _)
    (mean_slots hc.1.le _).1 (fun _ => (mean_slots hc.1.le _).2)
  have ht := start_meas dep b
  refine hu.weaken (measurable_macRetryDelay _ _ _ measurable_id ht ht
    measurable_const measurable_const) fun p => ?_
  unfold macRetryDelay
  rw [mul_assoc, mul_comm (macRetryBackoff ..)]
  exact mul_le_mul_of_nonneg_left (slots_dominate (mul_nonneg hc.1.le (sigmoid_pos _).le)
    (mul_le_of_le_one_right hc.1.le (sigmoid_lt_one _).le) hc.2.le _ _)
    (mul_nonneg (logNorm_pos _ _ _).le (le_max_left _ _))

private def adjustedSlot (j : H) (p : U) :=
  linkScale dep j b LinkDraw.retrySlot retryExposure p *
    Real.exp (pop.failure.sd / 2 * (Θ p) (.linkRegimeParam i j LinkDraw.failure
      (linkRegime (Θ p) i j (T p))))

/-- Tilt the common network score just once. The draw for the failure
logit is separate from the slot draw even after selecting the current
regime at the sender's callback time. -/
private theorem adjusted_slot_mean (pairs : ℕ) :
    Bound S (adjustedSlot dep b j)
      (linkAmplitude Real.pi B pairs retryExposure * Real.exp ((pop.failure.sd/2)^2/2)) := by
  have ha := link_scale dep hj b B pairs LinkDraw.retrySlot retryExposure
    (support.positive pop.retrySlot.median (by simp [WorldPrior.positiveInputs]))
  refine ha.gauss (c := fun m => .linkRegimeParam i j LinkDraw.failure m)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (fp_measurable_linkRegime i j (start_meas dep b)) ?_ (pop.failure.sd/2)
  intro m θ θ' ω he
  obtain ⟨hs,hx,_⟩ := @stable_gate H R pop _ i j _ (by trivial) θ θ' ω he B
  have ht : start dep b (θ,ω) = start dep b (θ',ω) :=
    capture_scale (by trivial) dep b θ θ' ω he
  have hr : linkRegime (extractHyper θ) i j (start dep b (θ,ω)) =
      linkRegime (extractHyper θ') i j (start dep b (θ',ω)) := by
    rw [ht]
    simp only [linkRegime,linkSwRate,extractHyper,
      he (.swLinkCells i j) (by nofun),he (.swLinkRateG i j) (by nofun)]
  refine ⟨hs,?_,hr⟩
  dsimp only [linkScale]
  rw [hx,hr]
  simp only [extractHyper, he (.linkRegimeParam i j LinkDraw.retrySlot _) (by
    simp [LinkDraw.retrySlot,LinkDraw.failure])]

private def priceSlot (j : H) (p : U) :=
  (retryFactor pop.failureCap pop.retryLimit).2 *
    (Real.exp (retryIntercept / 2) * (adjustedSlot dep b j p * max 0 (p.2 (.pktMacExp i j b))))

private theorem price_mean (pairs : ℕ) :
    Bound S (priceSlot dep b j) (retryAdjusted Real.pi B pairs) := by
  have he := (adjusted_slot_mean dep hj b B pairs).exponential (c := fun _ => .pktMacExp i j b)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ ω ω' h
      refine ⟨Iff.rfl, ?_, rfl⟩
      dsimp only [adjustedSlot,linkScale,start]
      rw [capture_mark (by trivial) dep b θ ω ω' h])
    (fun _ => exponential_mean)
  have hc := support.fractions pop.failureCap (by simp [WorldPrior.fractions])
  have h := (he.scale (Real.exp_pos (retryIntercept/2)).le).scale
    (factor_nonneg hc.1.le pop.retryLimit)
  unfold retryAdjusted
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  dsimp only
  rw [show squared (sDiv pop.failure.sd (2:ℝ)) = (pop.failure.sd/2)^2 from (sq _).symm]
  change Bound _ _ ((retryFactor pop.failureCap pop.retryLimit).2 * (linkAmplitude Real.pi B pairs retryExposure *
    (Real.exp (retryIntercept/2) * Real.exp ((pop.failure.sd/2)^2/2))))
  rw [mul_left_comm (linkAmplitude ..)]
  exact h

omit hj [DecidableEq H] in
private theorem slot_at (p : U) :
    (retryMean (macFailProb (Θ p) i j (T p) (T p) 0 0) pop.retryLimit).2 *
        macRetrySlot (Θ p) i j (T p) ≤
      (retryFactor pop.failureCap pop.retryLimit).2 * (Real.exp (retryIntercept / 2) * adjustedSlot dep b j p) := by
  have hc := (support.fractions pop.failureCap (by simp [WorldPrior.fractions])).1.le
  simp only [macFailProb, lt_self_iff_false, ↓reduceIte, add_zero, mul_zero]
  refine le_trans (mul_le_mul_of_nonneg_right (mean_le_factor hc _ _) (logNorm_pos ..).le) ?_
  rw [mul_assoc]
  unfold adjustedSlot retryExposure
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  exact mul_le_mul_of_nonneg_left (slot_product ..) (factor_nonneg hc _)

omit hj support [DecidableEq H] in
/-- Refresh only the uniform draw. The packet time, all modulations,
the slot size and its exponential jitter mark are already fixed. -/
private theorem uniform_refresh (p : U) (u : ℝ) :
    let q := redrawCoordinate (.pktMacU i j b) p u
    macRetryDelay (Θ q) (Ω q) i j (T q) (T q) 0 0 b =
      macRetryBackoff (macFailProb (Θ p) i j (T p) (T p) 0 0) u *
        macRetrySlot (Θ p) i j (T p) * max 0 (p.2 (.pktMacExp i j b)) := by
  intro q
  have ht : T q = T p :=
    capture_mark (c := .pktMacU i j b) (by trivial) dep b p.1 q.2 p.2
      (fun _ hl => Function.update_of_ne hl ..)
  rw [ht, macRetryDelay]
  have hu : (Ω q) (.pktMacU i j b) = u := Function.update_self ..
  have he : (Ω q) (.pktMacExp i j b) = p.2 (.pktMacExp i j b) :=
    Function.update_of_ne (show DynCoord.pktMacExp (R := R) i j b ≠ .pktMacU i j b by nofun) ..
  rw [hu,he]
  rfl

omit hj [DecidableEq H] in
private theorem conditional_slot (p : U) :
    (∫⁻ u, ENNReal.ofReal
      (macRetryBackoff (macFailProb (Θ p) i j (T p) (T p) 0 0) u *
       macRetrySlot (Θ p) i j (T p) * max 0 (p.2 (.pktMacExp i j b))) ∂unitUniform)
      ≤ ENNReal.ofReal (priceSlot dep b j p) := by
  have hc := support.fractions pop.failureCap (by simp [WorldPrior.fractions])
  have h := slot_at dep (j := j) b p
  have hm := le_max_left (0:ℝ) (p.2 (.pktMacExp i j b))
  simp_rw [mul_assoc]
  refine le_trans (retry_uniform (mul_nonneg hc.1.le (sigmoid_pos _).le)
    ((mul_le_of_le_one_right hc.1.le (sigmoid_lt_one _).le).trans hc.2.le)
      (mul_nonneg (logNorm_pos ..).le hm)) (ENNReal.ofReal_le_ofReal ?_)
  simp only [priceSlot, ← mul_assoc]
  rw [mul_assoc (retryFactor pop.failureCap pop.retryLimit).2 (Real.exp _)]
  exact mul_le_mul_of_nonneg_right h hm

private theorem adjusted_mean (pairs : ℕ) :
    Bound S (fun p => macRetryDelay (Θ p) (Ω p) i j (T p) (T p) 0 0 b)
      (retryAdjusted Real.pi B pairs) := by
  have h := price_mean dep hj b B pairs
  have ht := start_meas dep b
  have hm : Measurable fun p : U => macRetryDelay (Θ p) (Ω p) i j (T p) (T p) 0 0 b :=
    measurable_macRetryDelay i j b measurable_id ht ht measurable_const measurable_const
  refine ⟨h.ms,hm,h.pos,?_⟩
  rw [← lintegral_avg (.pktMacU i j b) (hm.ennreal_ofReal.indicator h.ms)]
  refine le_trans (lintegral_mono fun p => ?_) h.avg
  unfold averageCoordinate
  by_cases hp : p ∈ S
  · have hs (u : ℝ) : redrawCoordinate (.pktMacU i j b) p u ∈ S := hp
    simp_rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hs _), uniform_refresh]
    exact conditional_slot dep b p
  have hs (u : ℝ) : redrawCoordinate (.pktMacU i j b) p u ∉ S := hp
  simp_rw [Set.indicator_of_notMem (hs _), lintegral_zero]
  exact zero_le

/-- Either upper bound applies to the same joint law and the same
transmission cutoff, for arbitrary failure odds and retry limits. -/
theorem retry_mean (pairs : ℕ) :
    Bound S (fun p => macRetryDelay (Θ p) (Ω p) i j (T p) (T p) 0 0 b)
      (min (retryWorst Real.pi B pairs) (retryAdjusted Real.pi B pairs)) := by
  rcases min_choice (retryWorst Real.pi B pairs) (retryAdjusted Real.pi B pairs) with h|h
  · rw [h, retryWorst]
    exact worst_mean dep hj b B pairs
  rw [h]
  exact adjusted_mean dep hj b B pairs

theorem route_mean (pairs : ℕ) :
    Bound S (fun p => dynBaseDelay (Θ p) (Ω p) i j (T p) (T p))
      (linkAmplitude Real.pi B pairs pop.pairWander + direction Real.pi pairs + linkAmplitude Real.pi B pairs pop.routeJump) := by
  have ha := link_scale dep hj b B pairs LinkDraw.routeJump pop.routeJump
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  have ht := start_meas dep b
  have he := ha.exponential (c := fun n => .routeJumpExp i j n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_routeJumpIndex i j measurable_id ht) (by
      intro n θ ω ω' h
      refine ⟨Iff.rfl, ?_, ?_⟩
      · dsimp only [linkScale, start]
        rw [capture_mark (by trivial) dep b θ ω ω' h]
      dsimp only [start]
      rw [capture_mark (by trivial) dep b θ ω ω' h]
      simp only [id_eq, extractDyn, h (.routeJumpCount i j) (by nofun)])
    (fun _ => exponential_mean)
  have hp := link_scale dep hj b B pairs LinkDraw.pairWander pop.pairWander
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  apply ((hp.add (direction_scale dep hj b B pairs)).add he).weaken
    (measurable_dynBaseDelay _ _ measurable_id ht ht)
  intro p
  unfold dynBaseDelay
  exact add_le_add (add_le_add
    (mul_le_of_le_one_right (logNorm_pos _ _ _).le (unitMod_lt_one _).le)
    (mul_le_of_le_one_right (logNorm_pos _ _ _).le (unitMod_lt_one _).le)) le_rfl

theorem tx_mean :
    Bound S (fun p => txJitter (Θ p) (Ω p) i (T p))
      (jitterVolatility 1 * amplitude Real.pi B 1 pop.hostJitter) := by
  have ht := start_meas dep b
  have ha := host_jitter_scale hj (Or.inl rfl) B HostDraw.txScale HostDraw.txVolatility
    (by decide) ht (fun _ _ θ θ' ω h => capture_scale (by trivial) dep b θ θ' ω h)
  have he := ha.exponential (c := fun n => .txJitExp i n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_txJitIndex i measurable_id ht) (by
      intro n θ ω ω' h
      refine ⟨Iff.rfl, ?_, ?_⟩
      · dsimp only [hostScale, start]
        rw [capture_mark (by trivial) dep b θ ω ω' h]
      dsimp only [start]
      rw [capture_mark (by trivial) dep b θ ω ω' h]
      simp only [id_eq, extractDyn, h (.txJitCount i) (by nofun)])
    (fun _ => exponential_mean)
  exact he.weaken (measurable_txJitter _ measurable_id ht)
    (fun _ => jitter_cap (logNorm_pos _ _ _).le _ _ _)

theorem link_mean (pairs : ℕ) :
    Bound S (fun p => ownJitter (Θ p) (Ω p) i j (T p) + pktJitter (Θ p) (Ω p) i j (T p) b)
      (jitterVolatility 1 * (linkAmplitude Real.pi B pairs pop.linkJitter + linkAmplitude Real.pi B pairs pop.packetJitter)) := by
  have ht := start_meas dep b
  have ha := link_jitter_scale dep hj b B pairs LinkDraw.jitterScale LinkDraw.jitterVolatility
    (by decide) pop.linkJitter
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  have he := ha.exponential (c := fun n => .ownJitExp i j n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_ownJitIndex i j measurable_id ht) (by
      intro n θ ω ω' h
      refine ⟨Iff.rfl, ?_, ?_⟩
      · dsimp only [linkScale, start]
        rw [capture_mark (by trivial) dep b θ ω ω' h]
      dsimp only [start]
      rw [capture_mark (by trivial) dep b θ ω ω' h]
      simp only [id_eq, extractDyn, h (.ownJitCount i j) (by nofun)])
    (fun _ => exponential_mean)
  have hp := link_jitter_scale dep hj b B pairs LinkDraw.packetScale LinkDraw.packetVolatility
    (by decide) pop.packetJitter
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  have hq := hp.exponential (c := fun _ => .pktJitExp i j b)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ ω ω' h
      refine ⟨Iff.rfl, ?_, rfl⟩
      dsimp only [linkScale, start]
      rw [capture_mark (by trivial) dep b θ ω ω' h]) (fun _ => exponential_mean)
  rw [mul_add]
  apply (he.add hq).weaken
    ((measurable_ownJitter _ _ measurable_id ht).add (measurable_pktJitter _ _ b measurable_id ht))
  intro p
  exact add_le_add (jitter_cap (logNorm_pos _ _ _).le _ _ _) (jitter_cap (logNorm_pos _ _ _).le _ _ _)

/-- The receive-side jitter clock is evaluated at the actual arrival
time. Its scale, volatility and level cannot change that time. -/
def inbound (dep : Deployment H R) (j : H) (b : ℕ) (p : U) :=
  arrivesAtRx (Θ p) (Ω p) dep dep.sender j (start dep b p) b

omit support in
private theorem inbound_scale (k : HostDraw) (n : ℤ) (θ θ' : HyperSpace H R) (ω : DynSpace H R)
    (he : ∀ l ≠ HyperCoord.hostRegimeParam j k n, θ l = θ' l) :
    inbound dep j b (θ,ω) = inbound dep j b (θ',ω) := by
  have e (l : HyperCoord H R) (hl : l ≠ .hostRegimeParam j k n) :
      extractHyper θ l = extractHyper θ' l := congrArg (extractHyperCoord l) (he l hl)
  let X := extractHyper θ
  let Y := extractHyper θ'
  let w := extractDyn ω
  have hh : hostPaused X w i = hostPaused Y w i := by
    unfold hostPaused hostPauseMean₁ hostPauseMean₂
    simp (disch := simp [hj]) only [X, Y, hostSwRate, hostBlockLoad, hostPauseWeight,
      xiNet, xiOs, hostGP, e]
  have hm : mediumStorm X w i = mediumStorm Y w i := by
    unfold mediumStorm hostStormMean₁ hostStormMean₂
    simp (disch := simp [hj]) only [X, Y, hostSwRate, hostBlockLoad, hostStormWeight,
      xiNet, xiOs, hostGP, e]
  have hl : linkPaused X w i j = linkPaused Y w i j := by
    unfold linkPaused linkPauseMean₁ linkPauseMean₂
    simp (disch := simp) only [X, Y, linkSwRate, linkBlockLoad, linkPauseWeight,
      xiPairNet, xiNet, linkGP, e]
  have hc : channelStorm X w = channelStorm Y w := by
    unfold channelStorm channelLoadAt channelMean₁ channelMean₂ channelWeight
    simp (disch := simp) only [X, Y, chSwRate, xiCh, chGP, e]
  have ha : macHolPaused X w i j = macHolPaused Y w i j := by
    unfold macHolPaused macHolMean
    simp (disch := simp) only [X, Y, linkSwRate, macHolLoad, xiPairNet, xiNet, e]
  have hr : hostRegime X i = hostRegime Y i := by
    funext s
    simp (disch := simp) only [X, Y, hostRegime, hostSwRate, e]
  have hk : linkRegime X i j = linkRegime Y i j := by
    funext s
    simp (disch := simp) only [X, Y, linkRegime, linkSwRate, e]
  have hd : routeJumpRate X i j = routeJumpRate Y i j := by
    funext m
    simp (disch := simp) only [X, Y, routeJumpRate, e]
  have ht : txJitRate X i = txJitRate Y i := by
    funext m
    simp (disch := simp [hj]) only [X, Y, txJitRate, xiNet, e]
  have ho : ownJitRate X i j = ownJitRate Y i j := by
    funext m
    simp (disch := simp) only [X, Y, ownJitRate, xiPairNet, xiNet, e]
  dsimp only [inbound, start]
  rw [capture_scale (by trivial) dep b θ θ' ω he]
  unfold X Y w at *
  dsimp only [arrivesAtRx]
  rw [channelTime_sender, channelTime_sender]
  unfold released leaves
  rw [hh, hm, hl, hc, ha]
  simp only [beaconWait, txNicBase, stormCouplingAt, channelCouplingAt, txJitter, dynBaseDelay,
    macRetryDelay, macRetrySlot, macFailProb, ownJitter, pktJitter, stormJitterFactorAt,
    channelJitterFactorAt]
  have hs : hostSwRate (extractHyper θ) i = hostSwRate (extractHyper θ') i := by
    simp (disch := simp) only [hostSwRate, e]
  have hlr : linkSwRate (extractHyper θ) i j = linkSwRate (extractHyper θ') i j := by
    simp (disch := simp) only [linkSwRate, e]
  rw [hr, hk, hd, ht, ho, hs, hlr, e (.swHostCells i) (by nofun), e (.swLinkCells i j) (by nofun)]
  simp (disch := simp [hj]) only [beaconPeriod, beaconAmp, hostNicScale, baseSplit, baseRtt,
    splitSpread, xiPair, xiPairNet, xiNet, hostGP, linkGP, pairGP, chGP, dite_eq_right hj, e]

omit hj support in
private theorem inbound_mark (n : ℤ) (θ : HyperSpace H R) (ω ω' : DynSpace H R)
    (he : ∀ l ≠ DynCoord.rxJitExp j n, ω l = ω' l) :
    inbound dep j b (θ,ω) = inbound dep j b (θ,ω') := by
  have e (l : DynCoord H R) (hl : l ≠ .rxJitExp j n) :
      extractDyn ω l = extractDyn ω' l := congrArg (extractDynCoord l) (he l hl)
  dsimp only [inbound, start]
  rw [capture_mark (by trivial) dep b θ ω ω' he]
  have eq (s : ℝ) : txJitter (extractHyper θ) (extractDyn ω) i s =
      txJitter (extractHyper θ) (extractDyn ω') i s := by
    unfold txJitter
    rw [e (.txJitCount i) (by nofun)]
    simp (disch := simp) only [e]
  have own (s : ℝ) : ownJitter (extractHyper θ) (extractDyn ω) i j s =
      ownJitter (extractHyper θ) (extractDyn ω') i j s := by
    unfold ownJitter
    rw [e (.ownJitCount i j) (by nofun)]
    simp (disch := simp) only [e]
  have route (s t : ℝ) : dynBaseDelay (extractHyper θ) (extractDyn ω) i j s t =
      dynBaseDelay (extractHyper θ) (extractDyn ω') i j s t := by
    unfold dynBaseDelay
    rw [e (.routeJumpCount i j) (by nofun)]
    simp (disch := simp) only [e]
  have hh : hostPaused (extractHyper θ) (extractDyn ω) i =
      hostPaused (extractHyper θ) (extractDyn ω') i := by
    unfold hostPaused
    simp (disch := simp) only [e]
  have hl : linkPaused (extractHyper θ) (extractDyn ω) i j =
      linkPaused (extractHyper θ) (extractDyn ω') i j := by
    unfold linkPaused
    simp (disch := simp) only [e]
  have hm : mediumStorm (extractHyper θ) (extractDyn ω) i =
      mediumStorm (extractHyper θ) (extractDyn ω') i := by
    unfold mediumStorm
    simp (disch := simp) only [e]
  have hc : channelStorm (extractHyper θ) (extractDyn ω) =
      channelStorm (extractHyper θ) (extractDyn ω') := by
    unfold channelStorm
    simp (disch := simp) only [e]
  have ha : macHolPaused (extractHyper θ) (extractDyn ω) i j =
      macHolPaused (extractHyper θ) (extractDyn ω') i j := by
    unfold macHolPaused
    simp (disch := simp) only [e]
  dsimp only [arrivesAtRx]
  rw [channelTime_sender, channelTime_sender]
  unfold released leaves
  rw [hh, hl, hm, hc, ha, eq, route, own]
  simp (disch := simp) only [beaconWait, txNicBase, macRetryDelay, pktJitter, baseSplit, e]

/-- A transformation of the private network draws can move the arrival.
The selected RX mark still has its original mean if that mark cannot
affect the transformed arrival. -/
theorem rx_mean (g : DynSpace H R → DynSpace H R) (hg : Measurable g)
    (hoff : ∀ (n : ℤ) (ω ω' : DynSpace H R), (∀ l ≠ DynCoord.rxJitExp j n, ω l = ω' l) →
      ∀ l ≠ DynCoord.rxJitExp j n, g ω l = g ω' l) :
    Bound S (fun p => rxJitter (Θ p) (Ω p) j (inbound dep j b (p.1,g p.2)))
      (jitterVolatility 1 * amplitude Real.pi B 1 pop.hostJitter) := by
  have ht : Measurable fun p : U => inbound dep j b (p.1,g p.2) := by
    have hm := (measurable_arrivesAtRx_fixed dep i j b).comp
      (measurable_id.prodMk (start_meas dep b))
    simp only [Function.comp_def, id_eq] at hm
    have hin : Measurable (inbound dep j b) := hm
    exact hin.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  have ha := host_jitter_scale hj (Or.inr rfl) B HostDraw.rxScale HostDraw.rxVolatility
    (by decide) ht (fun k n θ θ' ω he => inbound_scale dep hj b k n θ θ' (g ω) he)
  have he := ha.exponential (c := fun n => .rxJitExp j n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_rxJitIndex j measurable_id ht) (by
      intro n θ ω ω' h
      have ht' := inbound_mark dep b n θ (g ω) (g ω') (hoff n ω ω' h)
      refine ⟨Iff.rfl, ?_, ?_⟩
      · dsimp only [hostScale]
        rw [ht']
      rw [ht']
      simp only [id_eq, extractDyn, h (.rxJitCount j) (by nofun)])
    (fun _ => exponential_mean)
  exact he.weaken (measurable_rxJitter _ measurable_id ht)
    (fun _ => jitter_cap (logNorm_pos _ _ _).le _ _ _)

/-- Time on the wire in addition to the forward propagation floor
when all queues are clear. The receive mark uses the actual arrival. -/
def extraAt (j : H) (g : DynSpace H R → DynSpace H R) (p : U) : ℝ :=
  (txNicBase (Θ p) (Ω p) i + rxNicBase (Θ p) (Ω p) j)
  + beaconWait (Θ p) (Ω p) i j (T p)
  + dynBaseDelay (Θ p) (Ω p) i j (T p) (T p)
  + (txJitter (Θ p) (Ω p) i (T p) + rxJitter (Θ p) (Ω p) j (inbound dep j b (p.1,g p.2)))
  + (ownJitter (Θ p) (Ω p) i j (T p) + pktJitter (Θ p) (Ω p) i j (T p) b)
  + macRetryDelay (Θ p) (Ω p) i j (T p) (T p) 0 0 b

theorem extraAt_mean (pairs : ℕ) (g : DynSpace H R → DynSpace H R) (hg : Measurable g)
    (hoff : ∀ (n : ℤ) (ω ω' : DynSpace H R), (∀ l ≠ DynCoord.rxJitExp j n, ω l = ω' l) →
      ∀ l ≠ DynCoord.rxJitExp j n, g ω l = g ω' l) :
    Bound S (extraAt dep b j g) (means Real.pi B pairs).total := by
  have h := (((((interfaces (R := R) hj B).add (beacon_mean dep hj b B pairs)).add
    (route_mean dep hj b B pairs)).add ((tx_mean dep hj b B).add (rx_mean dep hj b B g hg hoff))).add
    (link_mean dep hj b B pairs)).add (retry_mean dep hj b B pairs)
  unfold means
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  exact h

def extra (j : H) : U → ℝ := extraAt dep b j id

theorem extra_mean (pairs : ℕ) :
    Bound S (extra dep b j) (means Real.pi B pairs).total :=
  extraAt_mean dep hj b B pairs id measurable_id fun _ _ _ h => h

/-- Charge a late event on a leg with forward share at most `s`. On the
RTT gate the other delays must exceed the remaining budget. Their first
moment already includes the gate, even for correlated delays. -/
theorem leg_mean {τ s : ℝ} (hb : 0 < B) (hs : 0 ≤ s) (ht : s * B < τ) (pairs : ℕ)
    {Y : U → ℝ} (hy : Bound S Y (means Real.pi B pairs).total)
    {F : U → ℝ≥0∞} (h : ∀ p, F p ≤ 1)
    (hl : ∀ p, F p ≠ 0 → τ < s * baseRtt (Θ p) i j + Y p) :
    (∫⁻ p, F p ∂unifiedMeasure) ≤ ENNReal.ofReal (leg Real.pi τ s B pairs) := by
  have ha := hy.scale (inv_nonneg.mpr (sub_nonneg.mpr ht.le))
  have he : leg Real.pi τ s B pairs =
      forcedMuteProbUpper Real.pi B pairs + (τ - s * B)⁻¹ * (means Real.pi B pairs).total := by
    rw [mul_comm, ← div_eq_mul_inv]
    rfl
  rw [he, ENNReal.ofReal_add (rttTail_nonneg B pairs) ha.pos]
  have hF : (∫⁻ p, F p ∂unifiedMeasure) ≤
      (∫⁻ p, Sᶜ.indicator (fun _ => (1:ℝ≥0∞)) p ∂unifiedMeasure) +
      ∫⁻ p, (S).indicator (fun q => ENNReal.ofReal ((τ - s * B)⁻¹ * Y q)) p ∂unifiedMeasure := by
    rw [← lintegral_add_left (measurable_const.indicator hy.ms.compl)]
    refine lintegral_mono fun p => ?_
    by_cases h0 : F p = 0
    · exact h0.le.trans bot_le
    by_cases hx : p ∈ S
    · rw [Set.indicator_of_mem hx]
      refine (h p).trans (le_add_left (ENNReal.one_le_ofReal.mpr ?_))
      rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr ht), one_mul]
      have hp := mul_le_mul_of_nonneg_left (show baseRtt (Θ p) i j ≤ B from hx) hs
      exact sub_le_iff_le_add'.mpr ((hl p h0).le.trans (add_le_add hp le_rfl))
    rw [Set.indicator_of_mem (Set.mem_compl hx)]
    exact le_add_right (h p)
  refine hF.trans (add_le_add ?_ ha.avg)
  let A := {θ : HyperSpace H R | B < baseRtt (extractHyper θ) i j}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (measurable_baseRtt_hyper _ _)
  have hA : Sᶜ = Prod.fst ⁻¹' A := by
    ext p
    simp only [gate, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, A, not_le]
  rw [hA]
  refine le_trans (le_of_eq (lintegral_unified_fst
    ((measurable_const (a := (1:ℝ≥0∞))).indicator hm))) ?_
  rw [lintegral_indicator hm, setLIntegral_const, one_mul]
  exact baseRtt_gt_prob_le hj hb pairs

end Unisono.Solutions.Tight.Bellman.Transit
