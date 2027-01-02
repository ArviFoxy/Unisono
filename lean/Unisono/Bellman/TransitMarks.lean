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

/-- The tangent to x^(m+1) at p, evaluated at m/(m+1), gives the
maximum of p^m (1−p). The result does not require p < 1. -/
private theorem peak_power {p : ℝ} (hp : 0 ≤ p) {m : ℕ} (hm : 0 < m) :
    p^m * (1-p) ≤ ((m:ℝ) / (m+1))^m / (m+1) := by
  let x := (m:ℝ) / (m+1)
  have hx : 0 ≤ x := by positivity
  have he : ((m:ℝ)+1) * x = m := mul_div_cancel₀ _ (by positivity)
  have h := pow_add_mul_le_add_pow hp (show 0 ≤ 2*p + (x-p) by linarith only [hp,hx]) (m+1)
  rw [Nat.add_sub_cancel, Nat.cast_succ, show p + (x-p) = x by ring, pow_succ, pow_succ x] at h
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ) < m by positivity)).mp
  rw [← mul_div_assoc, mul_comm (m:ℝ) (_ ^ m), mul_div_assoc]
  change _ ≤ x^m * x
  linarith only [h, congrArg (fun y => p^m * y) he]

private theorem retryWeight_real (k : ℕ) :
    let m := 2*k - 1
    retryWeight k = Real.sqrt (((m:ℝ) / (m+1))^m / (m+1)) := by
  have he (t : ℝ) (n : ℕ) : Nat.repeat (sMul t) n s1 = t^n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [Nat.repeat, ih, pow_succ']
      rfl
  unfold retryWeight
  dsimp only
  rw [he]
  change Real.sqrt (((↑(2*k-1) : ℝ) / ↑(2*k-1+1))^(2*k-1) / ↑(2*k-1+1)) = _
  rw [Nat.cast_succ]

/-- Remove the half-logit exponential before maximizing the remaining
power. This leaves the slot scale under one common Gaussian tilt. -/
theorem sigmoid_run (z : ℝ) (n : ℕ) :
    Real.sigmoid z ^ (n+1) ≤ retryWeight (n+1) * Real.exp (z/2) := by
  let p := Real.sigmoid z
  let m := 2*(n+1)-1
  have h := peak_power (Real.sigmoid_nonneg z) (m := m) (by unfold m; omega)
  have he : p * Real.exp (-z) = 1-p :=
    (Real.sigmoid_mul_rexp_neg z).trans (Real.sigmoid_neg z)
  have hs : (p^(n+1))^2 * Real.exp (-z) = p^m * (1-p) := by
    rw [← he, ← mul_assoc, ← pow_succ, ← pow_mul,
      show m+1 = (n+1)*2 by unfold m; omega]
  have hh := hs.trans_le h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hh
  rw [retryWeight_real]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), pow_two (Real.exp _), ← Real.exp_add, add_halves]
  exact hh

private theorem factor_step (p : ℝ) (n : ℕ) :
    (retryFactor p (n+1)).2 = (retryFactor p n).2 +
      2^(n-1) * (p^(n+1) * retryWeight (n+1)) := by
  have hp (k : ℕ) : (retryFactor p k).1 = p^k := by
    induction k with
    | zero => exact (pow_zero p).symm
    | succ k ih =>
      change (retryFactor p k).1 * p = _
      rw [ih,pow_succ]
  change (retryFactor p n).2 + (↑((2:ℕ)^(n-1)) : ℝ) *
    (((retryFactor p n).1 * p) * retryWeight (n+1)) = _
  rw [hp n, Nat.cast_pow, Nat.cast_ofNat, pow_succ p]

private theorem factor_nonneg {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : 0 ≤ (retryFactor p n).2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [factor_step, retryWeight_real]
    exact add_nonneg ih (by positivity)

private theorem mean_le_factor {p : ℝ} (hp : 0 ≤ p) (z : ℝ) (n : ℕ) :
    (retryMean (p * Real.sigmoid z) n).2 ≤ (retryFactor p n).2 * Real.exp (z/2) := by
  induction n with
  | zero => exact (zero_mul _).symm.le
  | succ n ih =>
    rw [(mean_step ..).2,factor_step,add_mul,mul_pow,mul_assoc (2^(n-1) : ℝ)]
    refine add_le_add ih (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_assoc]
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

/-- Keep the network score shared and both time-dependent terms
inside the product with the active slot. -/
private theorem slot_product (a b d x y u v w z t l m : ℝ) :
    Real.exp ((a + b*x + d*y + u*Real.tanh v + w*Real.tanh z)/2) *
        Real.exp (l + t*x + m) =
    Real.exp (a/2) * (Real.exp (l + (t+b/2)*x + m) * Real.exp (d/2*y) *
      Real.exp (w/2 * Real.tanh z) * Real.exp (u/2 * Real.tanh v)) := by
  simp only [← Real.exp_add]
  congr 1
  ring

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
  have hr := start_regime dep j b (by trivial) θ θ' ω he
  refine ⟨hs,?_,hr⟩
  dsimp only [linkScale]
  rw [hx,hr]
  simp only [extractHyper, he (.linkRegimeParam i j LinkDraw.retrySlot _) (by
    simp [LinkDraw.retrySlot,LinkDraw.failure])]

private def driverSlot (j : H) (p : U) :=
  adjustedSlot dep b j p *
    Real.exp (pop.channelFailureMod/2 * Real.tanh (chGP (Θ p) (T p))) *
    Real.exp (pop.linkFailureMod/2 * Real.tanh (linkGP (Θ p) i j .failureAndDrop (T p)))

/-- Both path evaluations use the capture callback before any pause.
Resampling either path leaves that time, the active regime and the
gate unchanged. The second calculation keeps the first path fixed. -/
private theorem driver_slot_mean (pairs : ℕ) :
    Bound S (driverSlot dep b j) (retryDrivers *
      (linkAmplitude Real.pi B pairs retryExposure * Real.exp ((pop.failure.sd/2)^2/2))) := by
  have ht := start_meas dep b
  have h := adjusted_slot_mean dep hj b B pairs
  have hc := h.tanh (c := .chModGP) id measurable_id ⟨fun _ => 0⟩ Measure.map_id
    (modulation_time_meas ht pop.channelModulationTime (g := fun p => p.1 .chModTimeG)
      ((measurable_pi_apply _).comp measurable_fst)) (pop.channelFailureMod/2) (by
      intro θ θ' ω he
      obtain ⟨hs,hx,_⟩ := @stable_gate H R pop _ i j _ (by trivial) θ θ' ω he B
      refine ⟨hs, ?_⟩
      dsimp only [adjustedSlot,linkScale]
      rw [start_regime dep j b (by trivial) θ θ' ω he, hx]
      dsimp only [start]
      rw [capture_scale (by trivial) dep b θ θ' ω he]
      simp (disch := simp) only [extractHyper, he, and_self])
  have hl := hc.tanh (c := .linkModGP i j .failureAndDrop)
    id measurable_id ⟨fun _ => 0⟩ Measure.map_id
    (modulation_time_meas ht pop.linkModulationTime
      (g := fun p => p.1 (.linkModTimeG i j .failureAndDrop))
      ((measurable_pi_apply _).comp measurable_fst)) (pop.linkFailureMod/2) (by
      intro θ θ' ω he
      obtain ⟨hs,hx,_⟩ := @stable_gate H R pop _ i j _ (by trivial) θ θ' ω he B
      refine ⟨hs, ?_⟩
      dsimp only [adjustedSlot,linkScale]
      rw [start_regime dep j b (by trivial) θ θ' ω he, hx]
      dsimp only [start]
      rw [capture_scale (by trivial) dep b θ θ' ω he]
      simp (disch := simp) only [extractHyper, he, and_self])
  rw [← mul_assoc (tanhMeanGain _)] at hl
  unfold retryDrivers
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  exact hl

private def priceSlot (j : H) (p : U) :=
  (retryFactor pop.failureCap pop.retryLimit).2 *
    (Real.exp (pop.failure.intercept / 2) * (driverSlot dep b j p * max 0 (p.2 (.pktMacExp i j b))))

private theorem price_mean (pairs : ℕ) :
    Bound S (priceSlot dep b j) (retryAdjusted Real.pi B pairs) := by
  have he := (driver_slot_mean dep hj b B pairs).exponential (c := fun _ => .pktMacExp i j b)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ ω ω' h
      refine ⟨Iff.rfl, ?_, rfl⟩
      dsimp only [driverSlot,adjustedSlot,linkScale,start]
      rw [capture_mark (by trivial) dep b θ ω ω' h])
    (fun _ => exponential_mean)
  have hc := support.fractions pop.failureCap (by simp [WorldPrior.fractions])
  have h := (he.scale (Real.exp_pos (pop.failure.intercept/2)).le).scale
    (factor_nonneg hc.1.le pop.retryLimit)
  unfold retryAdjusted
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  dsimp only
  rw [show squared (sDiv pop.failure.sd (2:ℝ)) = (pop.failure.sd/2)^2 from (sq _).symm]
  exact h

omit hj [DecidableEq H] in
private theorem slot_at (p : U) :
    (retryMean (macFailProb (Θ p) i j (T p) (T p) 0 0) pop.retryLimit).2 *
        macRetrySlot (Θ p) i j (T p) ≤
      (retryFactor pop.failureCap pop.retryLimit).2 * (Real.exp (pop.failure.intercept / 2) * driverSlot dep b j p) := by
  have hc := (support.fractions pop.failureCap (by simp [WorldPrior.fractions])).1.le
  simp only [macFailProb, lt_self_iff_false, ↓reduceIte, add_zero, mul_zero]
  refine le_trans (mul_le_mul_of_nonneg_right (mean_le_factor hc _ _) (logNorm_pos ..).le) ?_
  rw [mul_assoc]
  unfold driverSlot adjustedSlot retryExposure
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  exact le_of_eq (congrArg ((retryFactor pop.failureCap pop.retryLimit).2 * ·) (slot_product ..))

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
      (1/2 * linkAmplitude Real.pi B pairs pop.pairWander + 1/2 * direction Real.pi B pairs +
        linkAmplitude Real.pi B pairs pop.routeJump) := by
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
  let z := Processes.pairOf i j hj
  have hp' := hp.wander (c := .pairModGP z) id measurable_id ⟨fun _ => 0⟩ Measure.map_id
    (modulation_time_meas ht pop.pairTime (g := fun p => p.1 (.pairModTimeG z))
      ((measurable_pi_apply _).comp measurable_fst)) (by
      intro θ θ' ω h
      obtain ⟨hs,hx,_⟩ := @stable_gate H R pop _ i j _ (by trivial) θ θ' ω h B
      refine ⟨hs, ?_⟩
      dsimp only [linkScale]
      rw [start_regime dep j b (by trivial) θ θ' ω h, hx]
      dsimp only [start]
      rw [capture_scale (by trivial) dep b θ θ' ω h]
      simp (disch := simp) only [extractHyper, h, and_self])
  have hd := (direction_scale dep hj b B pairs).wander
    (c := .linkModGP i j .direction) id measurable_id ⟨fun _ => 0⟩ Measure.map_id
    (modulation_time_meas ht pop.linkModulationTime
      (g := fun p => p.1 (.linkModTimeG i j .direction))
      ((measurable_pi_apply _).comp measurable_fst)) (by
      intro θ θ' ω h
      obtain ⟨hs,hx,_⟩ := @stable_gate H R pop _ i j _ (by trivial) θ θ' ω h B
      refine ⟨hs, ?_⟩
      dsimp only
      rw [start_regime dep j b (by trivial) θ θ' ω h, hx]
      dsimp only [start]
      rw [capture_scale (by trivial) dep b θ θ' ω h]
      simp (disch := simp) only [xiPair, dite_eq_right hj, extractHyper, h, and_self])
  simp only [dynBaseDelay, pairGP, dite_eq_right hj]
  exact (hp'.add hd).add he

theorem tx_mean (pairs : ℕ) :
    Bound S (fun p => txJitter (Θ p) (Ω p) i (T p))
      (jitterMeanGain * amplitude Real.pi B pairs false pop.hostJitter) := by
  have ht := start_meas dep b
  have ha := host_jitter_scale hj (Or.inl rfl) B pairs HostDraw.txScale HostDraw.txVolatility
    .txJitter (by decide) ht (fun _ _ θ θ' ω h => capture_scale (by trivial) dep b θ θ' ω h)
    (fun θ θ' ω h => capture_scale (by trivial) dep b θ θ' ω h)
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
  exact he

theorem link_mean (pairs : ℕ) :
    Bound S (fun p => ownJitter (Θ p) (Ω p) i j (T p) + pktJitter (Θ p) (Ω p) i j (T p) b)
      (jitterMeanGain * (linkAmplitude Real.pi B pairs pop.linkJitter + linkAmplitude Real.pi B pairs pop.packetJitter)) := by
  have ht := start_meas dep b
  have ha := link_jitter_scale dep hj b B pairs LinkDraw.jitterScale LinkDraw.jitterVolatility
    .jitter (by decide) pop.linkJitter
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
    .packet (by decide) pop.packetJitter
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  have hq := hp.exponential (c := fun _ => .pktJitExp i j b)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ ω ω' h
      refine ⟨Iff.rfl, ?_, rfl⟩
      dsimp only [linkScale, start]
      rw [capture_mark (by trivial) dep b θ ω ω' h]) (fun _ => exponential_mean)
  rw [mul_add]
  exact he.add hq

/-- The receive-side jitter clock is evaluated at the actual arrival
time. Its scale, volatility, path and level cannot change that time. -/
def inbound (dep : Deployment H R) (j : H) (b : ℕ) (p : U) :=
  arrivesAtRx (Θ p) (Ω p) dep dep.sender j (start dep b p) b

private def receiveKey (j : H) : HyperCoord H R → Prop
  | .hostRegimeParam h .. | .hostModGP h _ => h = j
  | _ => False

omit support in
private theorem inbound_scale {c : HyperCoord H R} (key : receiveKey j c)
    (θ θ' : HyperSpace H R) (ω : DynSpace H R) (he : ∀ l ≠ c, θ l = θ' l) :
    inbound dep j b (θ,ω) = inbound dep j b (θ',ω) := by
  have hs : scaleKey c := by cases c <;> simp only [receiveKey, scaleKey] at key ⊢
  have e (l : HyperCoord H R) (hl : ¬receiveKey j l) :
      extractHyper θ l = extractHyper θ' l :=
    congrArg (extractHyperCoord l) (he l (fun eq => hl (eq.symm ▸ key)))
  let X := extractHyper θ
  let Y := extractHyper θ'
  let w := extractDyn ω
  have hh : hostPaused X w i = hostPaused Y w i := by
    unfold hostPaused hostPauseMean₁ hostPauseMean₂
    simp (disch := norm_num [receiveKey, hj]) only [X, Y, hostSwRate, hostBlockLoad, hostPauseWeight,
      xiNet, xiOs, hostGP, e]
  have hm : mediumStorm X w i = mediumStorm Y w i := by
    unfold mediumStorm hostStormMean₁ hostStormMean₂
    simp (disch := norm_num [receiveKey, hj]) only [X, Y, hostSwRate, hostBlockLoad, hostStormWeight,
      xiNet, xiOs, hostGP, e]
  have hl : linkPaused X w i j = linkPaused Y w i j := by
    unfold linkPaused linkPauseMean₁ linkPauseMean₂
    simp (disch := norm_num [receiveKey]) only [X, Y, linkSwRate, linkBlockLoad, linkPauseWeight,
      xiPairNet, xiNet, linkGP, e]
  have hc : channelStorm X w = channelStorm Y w := by
    unfold channelStorm channelLoadAt channelMean₁ channelMean₂ channelWeight
    simp (disch := norm_num [receiveKey]) only [X, Y, chSwRate, xiCh, chGP, e]
  have ha : macHolPaused X w i j = macHolPaused Y w i j := by
    unfold macHolPaused macHolMean
    simp (disch := norm_num [receiveKey]) only [X, Y, linkSwRate, macHolLoad, xiPairNet, xiNet, e]
  have hr : hostRegime X i = hostRegime Y i := by
    funext s
    simp (disch := norm_num [receiveKey]) only [X, Y, hostRegime, hostSwRate, e]
  have hk : linkRegime X i j = linkRegime Y i j := by
    funext s
    simp (disch := norm_num [receiveKey]) only [X, Y, linkRegime, linkSwRate, e]
  have hd : routeJumpRate X i j = routeJumpRate Y i j := by
    funext m
    simp (disch := norm_num [receiveKey]) only [X, Y, routeJumpRate, e]
  have ht : txJitRate X i = txJitRate Y i := by
    funext m
    simp (disch := norm_num [receiveKey, hj]) only [X, Y, txJitRate, xiNet, e]
  have ho : ownJitRate X i j = ownJitRate Y i j := by
    funext m
    simp (disch := norm_num [receiveKey]) only [X, Y, ownJitRate, xiPairNet, xiNet, e]
  dsimp only [inbound, start]
  rw [capture_scale hs dep b θ θ' ω he]
  unfold X Y w at *
  dsimp only [arrivesAtRx]
  rw [channelTime_sender, channelTime_sender]
  unfold released leaves
  rw [hh, hm, hl, hc, ha]
  simp only [beaconWait, txNicBase, stormCouplingAt, channelCouplingAt, txJitter, dynBaseDelay,
    macRetryDelay, macRetrySlot, macFailProb, ownJitter, pktJitter, stormJitterFactorAt,
    channelJitterFactorAt]
  have hs : hostSwRate (extractHyper θ) i = hostSwRate (extractHyper θ') i := by
    simp (disch := norm_num [receiveKey]) only [hostSwRate, e]
  have hlr : linkSwRate (extractHyper θ) i j = linkSwRate (extractHyper θ') i j := by
    simp (disch := norm_num [receiveKey]) only [linkSwRate, e]
  rw [hr, hk, hd, ht, ho, hs, hlr, e (.swHostCells i) (by simp [receiveKey]), e (.swLinkCells i j) (by simp [receiveKey])]
  simp (disch := norm_num [receiveKey, hj]) only [beaconPeriod, beaconAmp, hostNicScale, baseSplit, baseRtt,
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
theorem rx_mean (pairs : ℕ) (g : DynSpace H R → DynSpace H R) (hg : Measurable g)
    (hoff : ∀ (n : ℤ) (ω ω' : DynSpace H R), (∀ l ≠ DynCoord.rxJitExp j n, ω l = ω' l) →
      ∀ l ≠ DynCoord.rxJitExp j n, g ω l = g ω' l) :
    Bound S (fun p => rxJitter (Θ p) (Ω p) j (inbound dep j b (p.1,g p.2)))
      (jitterMeanGain * amplitude Real.pi B pairs false pop.hostJitter) := by
  have ht : Measurable fun p : U => inbound dep j b (p.1,g p.2) := by
    have hm := (measurable_arrivesAtRx_fixed dep i j b).comp
      (measurable_id.prodMk (start_meas dep b))
    simp only [Function.comp_def, id_eq] at hm
    have hin : Measurable (inbound dep j b) := hm
    exact hin.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  have ha := host_jitter_scale hj (Or.inr rfl) B pairs HostDraw.rxScale HostDraw.rxVolatility
    .rxJitter (by decide) ht
    (fun _ _ θ θ' ω he => inbound_scale dep hj b (by rfl) θ θ' (g ω) he)
    (fun θ θ' ω he => inbound_scale dep hj b (by rfl) θ θ' (g ω) he)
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
  exact he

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
    (route_mean dep hj b B pairs)).add ((tx_mean dep hj b B pairs).add
      (rx_mean dep hj b B pairs g hg hoff))).add
    (link_mean dep hj b B pairs)).add (retry_mean dep hj b B pairs)
  unfold means
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  exact h

def extra (j : H) : U → ℝ := extraAt dep b j id

theorem extra_mean (pairs : ℕ) :
    Bound S (extra dep b j) (means Real.pi B pairs).total :=
  extraAt_mean dep hj b B pairs id measurable_id fun _ _ _ h => h

section Propagation

/-- Keep the original gate B for every other delay. With a reference a
inside the gate, only the part of the propagation above a needs a bill.
Outside the gate pay for the entire remaining budget. -/
private def legCost (τ s a : ℝ) (Y : U → ℝ) (p : U) : ℝ≥0∞ :=
  if p ∈ S then ENNReal.ofReal (Y p + s * max 0 (baseRtt (Θ p) i j - a))
  else ENNReal.ofReal (τ - s*a)

local notation "law" => (unifiedMeasure : Measure U)
local notation "cost" => legCost dep (j := j) B
local notation "tail" => routeTail Real.pi

private theorem initial_mean {τ s : ℝ} (hb : 0 < B) (ht : s*B < τ) (pairs : ℕ)
    {Y : U → ℝ} (hy : Bound S Y (means Real.pi B pairs).total) :
    (∫⁻ p, cost τ s B Y p ∂law) ≤
      ENNReal.ofReal ((τ-s*B) * singleLeg Real.pi τ s B pairs) := by
  have hd := sub_pos.mpr ht
  have he : (τ-s*B) * singleLeg Real.pi τ s B pairs =
      (τ-s*B) * tail B pairs + (means Real.pi B pairs).total := by
    change (τ-s*B) * (tail B pairs + (means Real.pi B pairs).total / (τ-s*B)) = _
    rw [mul_add,mul_div_cancel₀ _ hd.ne']
  rw [he, ENNReal.ofReal_add (mul_nonneg hd.le (routeTail_nonneg B pairs)) hy.pos]
  have h (p : U) : cost τ s B Y p =
      rttLayer dep j B (τ-s*B) p.1 + (S).indicator (fun q => ENNReal.ofReal (Y q)) p := by
    unfold legCost rttLayer
    by_cases hp : p ∈ S
    · have hr : baseRtt (Θ p) i j ≤ B := hp
      rw [ite_eq_left hp, ite_eq_right (not_lt.mpr hr), Set.indicator_of_mem hp,
        max_eq_left (sub_nonpos.mpr hr), mul_zero, add_zero, zero_add]
    have hr : B < baseRtt (Θ p) i j := lt_of_not_ge hp
    rw [ite_eq_right hp, ite_eq_left hr, Set.indicator_of_notMem hp,add_zero]
  simp_rw [h]
  have hm : Measurable fun p : U => rttLayer dep j B (τ-s*B) p.1 :=
    (measurable_rttLayer dep j B (τ-s*B)).comp measurable_fst
  rw [lintegral_add_left hm,
    lintegral_unified_fst (measurable_rttLayer dep j B (τ-s*B))]
  exact add_le_add (rttLayer_mass_le dep hd.le (routeTail_bound hj hb pairs)) hy.avg

omit hj support in
private theorem legCost_step {τ s a b : ℝ} (hs : 0 ≤ s) (hab : a ≤ b) (ha : a ≤ B)
    (Y : U → ℝ) (p : U) :
    cost τ s a Y p ≤ rttLayer dep j a (s*(b-a)) p.1 + cost τ s b Y p := by
  unfold legCost rttLayer
  by_cases hx : a < baseRtt (Θ p) i j
  · rw [ite_eq_left hx]
    split
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      rw [max_eq_right (sub_nonneg.mpr hx.le)]
      have hl := mul_le_mul_of_nonneg_left (le_max_right 0 (baseRtt (Θ p) i j - b)) hs
      linarith only [hl]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    exact le_of_eq (by ring)
  have hl := le_of_not_gt hx
  have hp : p ∈ S := hl.trans ha
  rw [ite_eq_left hp,ite_eq_left hp,ite_eq_right hx,zero_add,
    max_eq_left (sub_nonpos.mpr hl),max_eq_left (sub_nonpos.mpr (hl.trans hab))]

omit hj support in
private theorem cost_covers {τ s a : ℝ} (hs : 0 ≤ s) (ht : s*a < τ)
    {Y : U → ℝ} {F : U → ℝ≥0∞} (h : ∀ p, F p ≤ 1)
    (hl : ∀ p ∈ S, F p ≠ 0 → (τ - s * baseRtt (Θ p) i j) * (F p).toReal ≤ Y p)
    {q : ℝ} (hx : (∫⁻ p, cost τ s a Y p ∂law) ≤ ENNReal.ofReal ((τ-s*a)*q)) :
    (∫⁻ p, F p ∂law) ≤ ENNReal.ofReal q := by
  have hd := sub_pos.mpr ht
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hd.le]
  refine le_trans (lintegral_mono fun p => ?_) hx
  by_cases hp : F p = 0
  · rw [hp,mul_zero]
    exact zero_le
  unfold legCost
  split
  · next hm =>
    have hu := ENNReal.toReal_mono ENNReal.one_ne_top (h p)
    rw [ENNReal.toReal_one] at hu
    have hn := ne_top_of_le_ne_top ENNReal.one_ne_top (h p)
    have he : s * (baseRtt (Θ p) i j - a) * (F p).toReal ≤
        s * max 0 (baseRtt (Θ p) i j - a) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right ..) hs)
        ENNReal.toReal_nonneg).trans (mul_le_of_le_one_right (mul_nonneg hs (le_max_left ..)) hu)
    nth_rw 1 [← ENNReal.ofReal_toReal hn]
    rw [← ENNReal.ofReal_mul hd.le]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hl p hm hp, he]
  exact mul_le_of_le_one_right zero_le (h p)

/-- The charge at a shorter reference needs one more RTT tail but
the same unnormalized moment for Y. -/
private theorem lower_reference {τ s a δ q : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (ht : s*a < τ) (ha : a ≤ B) (hd : 0 < a-δ) (hq : 0 ≤ q) (pairs : ℕ)
    {Y : U → ℝ} (hx : (∫⁻ p, cost τ s a Y p ∂law) ≤ ENNReal.ofReal ((τ-s*a)*q)) :
    (∫⁻ p, cost τ s (a-δ) Y p ∂law) ≤
      ENNReal.ofReal ((τ-s*a)*q + s*δ*tail (a-δ) pairs) := by
  have hu := mul_nonneg hs hδ
  have he (p : U) := legCost_step dep (j := j) B (τ := τ) hs (sub_le_self a hδ)
    ((sub_le_self a hδ).trans ha) Y p
  simp only [sub_sub_cancel] at he
  have hm : Measurable fun p : U => rttLayer dep j (a-δ) (s*δ) p.1 :=
    (measurable_rttLayer dep j (a-δ) (s*δ)).comp measurable_fst
  refine le_trans (lintegral_mono he) ?_
  rw [lintegral_add_left hm, lintegral_unified_fst (measurable_rttLayer dep j (a-δ) (s*δ)),
    add_comm, ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.le) hq)
      (mul_nonneg hu (routeTail_nonneg _ _))]
  exact add_le_add hx (rttLayer_mass_le dep hu (routeTail_bound hj hd pairs))

private theorem layer_mean {τ s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) (pairs : ℕ)
    {Y : U → ℝ} {F : U → ℝ≥0∞} (h : ∀ p, F p ≤ 1)
    (hl : ∀ p ∈ S, F p ≠ 0 → (τ - s * baseRtt (Θ p) i j) * (F p).toReal ≤ Y p)
    (n : ℕ) {a q : ℝ} (ha : a ≤ B) (ht : s*a < τ) (hq : 0 ≤ q)
    (hx : (∫⁻ p, cost τ s a Y p ∂law) ≤ ENNReal.ofReal ((τ-s*a)*q)) :
    let v := layerLeg Real.pi τ s δ pairs n a q
    v ∈ Set.Icc (0 : ℝ) q ∧ (∫⁻ p, F p ∂law) ≤ ENNReal.ofReal v := by
  induction n generalizing a q with
  | zero => exact ⟨⟨hq,le_rfl⟩, cost_covers dep B hs ht h hl hx⟩
  | succ n ih =>
    rw [layerLeg]
    dsimp only
    split
    · next hd =>
      have he : 0 < a-δ := of_decide_eq_true hd
      have ha' := sub_le_self a hδ
      have hp := sub_pos.mpr ((mul_le_mul_of_nonneg_left ha' hs).trans_lt ht)
      let t := (τ - s*a)*q + s*δ*tail (a-δ) pairs
      have hn : 0 ≤ t := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) hq)
        (mul_nonneg (mul_nonneg hs hδ) (routeTail_nonneg _ _))
      have hq' := lower_reference dep hj B hs hδ ht ha he hq pairs hx
      obtain ⟨hv,hv'⟩ := ih (ha'.trans ha) (sub_pos.mp hp) (div_nonneg hn hp.le)
        (by rw [mul_div_cancel₀ _ hp.ne']; exact hq')
      refine ⟨⟨le_min hq hv.1,min_le_left ..⟩,?_⟩
      change _ ≤ ENNReal.ofReal (min q (layerLeg Real.pi τ s δ pairs n (a-δ) (t / (τ-s*(a-δ)))))
      rw [ENNReal.ofReal_min]
      exact le_min (cost_covers dep B hs ht h hl hx) hv'
    · exact ⟨⟨hq,le_rfl⟩, cost_covers dep B hs ht h hl hx⟩

/-- Bound one forward direction for an arbitrary nonnegative delay
allowance at the original RTT cutoff. A charge up to one is free
outside the gate. Inside, its share of the remaining budget must be
covered by the actual extra wire time. The same charge works at every
lower reference because the price of the extra time scales by at most one. -/
theorem leg_mean {τ s : ℝ} (hb : 0 < B) (hs : 0 ≤ s) (ht : s * B < τ) (pairs : ℕ)
    {Y : U → ℝ} (hy : Bound S Y (means Real.pi B pairs).total)
    {F : U → ℝ≥0∞} (h : ∀ p, F p ≤ 1)
    (hl : ∀ p ∈ S, F p ≠ 0 → (τ - s * baseRtt (Θ p) i j) * (F p).toReal ≤ Y p) :
    (∫⁻ p, F p ∂law) ≤ ENNReal.ofReal (leg Real.pi τ s B pairs) ∧
    leg Real.pi τ s B pairs ∈ Set.Icc (0 : ℝ) (min 1 (singleLeg Real.pi τ s B pairs)) := by
  have hq : 0 ≤ singleLeg Real.pi τ s B pairs :=
    add_nonneg (routeTail_nonneg B pairs) (div_nonneg hy.pos (sub_nonneg.mpr ht.le))
  have hδ := div_nonneg hb.le (Nat.cast_nonneg (α := ℝ) (pairs+1))
  obtain ⟨hv,hw⟩ := layer_mean dep hj B hs hδ pairs h hl pairs le_rfl ht hq
    (initial_mean dep hj B hb ht pairs hy)
  refine ⟨?_,le_min zero_le_one hv.1,min_le_min le_rfl hv.2⟩
  change _ ≤ ENNReal.ofReal (min 1 (layerLeg Real.pi τ s (B / ↑(pairs+1)) pairs pairs B
    (singleLeg Real.pi τ s B pairs)))
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min ?_ hw
  exact (lintegral_mono h).trans (by rw [lintegral_const,measure_univ,mul_one])

end Propagation

end Unisono.Solutions.Tight.Bellman.Transit
