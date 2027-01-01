-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeRedraw
public import Unisono.Bellman.ProbeRecent

/-!
# Delay charge at the receiver

A measurable majorant on each deterministic interval covers the
receiver's joint failure event throughout each source frame. The
result is a scalar cost over the whole population, without a
remaining charge on the receiver history.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open Transit (gate gate_ms)
open Redraw (priceLeg leg_meas)

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [support : TimingSupport pop]
  [DecidableEq H]

local notation "U" => UnifiedSpace H R

section Joint

variable (i j : H) (B room x z : ℝ) (test : RetryScreen ℝ)

private def jointCharge (a b : Time) (p : U) : ℝ≥0∞ :=
  let f := fun q : U => delayEnvelope i j a b x z (test.backoff z) q +
    delayEnvelope j i a b x z (test.backoff z) q
  priceLeg i j a b x p + priceLeg j i a b x p +
    min (ENNReal.ofReal room⁻¹ * (gate i j B).indicator (fun q => ENNReal.ofReal (f q)) p)
      (ENNReal.ofReal (room⁻¹ ^ 2) * (gate i j B).indicator (fun q => ENNReal.ofReal ((f q)^2)) p)

private def cappedCharge (a b : Time) (p : U) : ℝ≥0∞ :=
  if i = j then 0 else if 0 < room then min 1 (jointCharge i j B room x z test a b p) else 1

private def estimate (pairs : ℕ) (width : ℝ) : ℝ :=
  if i = j then 0 else (delayWindow Real.pi B width pairs).risk room x z (test.backoff z)

omit support in
private theorem estimate_eq (pairs : ℕ) (w : ℝ) :
    estimate i j B room x z test pairs w = if i = j then 0 else if 0 < room then
      min 1 ((delayWindow Real.pi B w pairs).markRisk x +
        min ((delayWindow Real.pi B w pairs).first.total x z (test.backoff z) / room)
          (((delayWindow Real.pi B w pairs).rms.total x z (test.backoff z) / room)^2)) else 1 := by
  unfold estimate DelayWindow.risk
  simp only [show (AlgScalar.lt s0 room = true) ↔ 0 < room from decide_eq_true_iff, sq]
  rfl

omit support in
private theorem cost_meas {Ω : Type} [MeasurableSpace Ω] {q : Ω → U} {a b : Ω → Time}
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun u => cappedCharge i j B room x z test (a u) (b u) (q u) := by
  unfold cappedCharge
  split_ifs <;> try exact measurable_const
  have hm := (leg_meas i j hq ha hb x).add (leg_meas j i hq ha hb x)
  have hd := (envelope_meas i j x z (test.backoff z) hq ha hb).add
    (envelope_meas j i x z (test.backoff z) hq ha hb)
  simp only [jointCharge,Set.indicator]
  have hB := (gate_ms i j B).preimage hq
  exact measurable_const.min (hm.add
    ((measurable_const.mul (hd.ennreal_ofReal.ite hB measurable_const)).min
      (measurable_const.mul ((hd.pow_const 2).ennreal_ofReal.ite hB measurable_const))))

omit support in
private theorem joint_le {a b : Time} (p : U) :
    (if jointDelay i j a b B room x z test p then (1 : ℝ≥0∞) else 0) ≤
      cappedCharge i j B room x z test a b p := by
  split
  · next h =>
    obtain ⟨hij,hB,h⟩ := h
    rw [cappedCharge,ite_eq_right hij]
    split
    · next hr =>
      refine le_min le_rfl ?_
      simp only [jointCharge]
      by_cases hf : 1 ≤ priceLeg i j a b x p
      · exact hf.trans ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
      by_cases hg : 1 ≤ priceLeg j i a b x p
      · exact hg.trans ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le))
      have hd := h (Redraw.quiet i j a b x p (lt_of_not_ge hf))
        (Redraw.quiet j i a b x p (lt_of_not_ge hg))
      refine le_trans (le_min ?_ ?_) (le_add_of_nonneg_left zero_le)
      · rw [Set.indicator_of_mem (show p ∈ gate i j B from hB),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_inv_mul₀ hr).mpr hd.le)
      rw [Set.indicator_of_mem (show p ∈ gate i j B from hB),
        ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ ((one_le_inv_mul₀ hr).mpr hd.le))
    exact le_rfl
  exact zero_le

private theorem jointCharge_mean (pairs : ℕ) {a b : Time} (hab : a ≤ b) (hij : i ≠ j) (hr : 0 < room)
    (hx : 0 ≤ x) (hz : 0 ≤ z) :
    ∫⁻ p : U, jointCharge i j B room x z test a b p ∂unifiedMeasure ≤
      ENNReal.ofReal ((delayWindow Real.pi B (b-a) pairs).markRisk x +
        min ((delayWindow Real.pi B (b-a) pairs).first.total x z (test.backoff z) / room)
          (((delayWindow Real.pi B (b-a) pairs).rms.total x z (test.backoff z) / room)^2)) := by
  have hd := joint_envelope_mean (R := R) hij hab B pairs hx hz test
  have hm := Redraw.mark_mean (R := R) i j hab hx B pairs
  have hf : Measurable fun p : U => priceLeg i j a b x p + priceLeg j i a b x p :=
    (leg_meas i j measurable_id measurable_const measurable_const x).add
      (leg_meas j i measurable_id measurable_const measurable_const x)
  simp only [jointCharge]
  rw [lintegral_add_left hf, ENNReal.ofReal_add (Redraw.mark_risk_nn _ _ pairs
    (sub_nonneg.mpr hab)) (le_min (div_nonneg hd.pos hr.le) (sq_nonneg _)), ENNReal.ofReal_min]
  refine add_le_add hm (le_min ?_ ?_)
  · refine (lintegral_mono fun _ => min_le_left ..).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
    exact mul_le_mul_right hd.avg _
  refine (lintegral_mono fun _ => min_le_right ..).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_inv_mul, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_right hd.second _

private theorem cost_mean (pairs : ℕ) {a b : Time} (hab : a ≤ b) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 ≤ estimate i j B room x z test pairs (b-a) ∧
      ∫⁻ p : U, cappedCharge i j B room x z test a b p ∂unifiedMeasure ≤
      ENNReal.ofReal (estimate i j B room x z test pairs (b-a)) := by
  rw [estimate_eq]
  unfold cappedCharge
  by_cases hij : i = j
  · simp [hij]
  simp only [ite_eq_right hij]
  by_cases hr : 0 < room
  · have hd := joint_envelope_mean (R := R) hij hab B pairs hx hz test
    simp only [ite_eq_left hr,ENNReal.ofReal_min,ENNReal.ofReal_one]
    refine ⟨le_min zero_le_one (add_nonneg (Redraw.mark_risk_nn _ _ pairs (sub_nonneg.mpr hab))
      (le_min (div_nonneg hd.pos hr.le) (sq_nonneg _))),le_min ?_ ?_⟩
    · exact (lintegral_mono fun _ => min_le_left ..).trans (by simp)
    exact (lintegral_mono fun _ => min_le_right ..).trans
      (jointCharge_mean i j B room x z test pairs hab hij hr hx hz)
  simp [hr]

end Joint

variable (dep : Deployment H R)

private theorem rate_mean {f : Fin R → U → ℕ → ℝ≥0∞} (hR : 0 < R)
    (g : Fin R → U → Time → ℝ≥0∞) (v : Fin R → ℝ)
    (hm : ∀ j, Measurable (Function.uncurry (g j)))
    (hc : ∀ j s, 0 ≤ v j ∧ (∫⁻ p, g j p s ∂unifiedMeasure) ≤ ENNReal.ofReal (v j))
    (hf : ∀ j p n, ∀ s ∈ Set.Ioc ((unifiedWorld dep p).source.capture n)
      ((unifiedWorld dep p).source.capture (n+1)), f j p n ≤ g j p s) :
    frameRate dep f ≤ ENNReal.ofReal (speakerMean v) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hv : ∀ j, 0 ≤ v j := fun j => (hc j 0).1
  unfold speakerMean
  rw [foldl_sum_finRange]
  change frameRate dep f ≤ ENNReal.ofReal ((∑ j, v j) / (R : ℝ))
  rw [div_eq_inv_mul]
  refine rate_le_of_trueTime dep (f := fun p n => (R : ℝ≥0∞)⁻¹ * ∑ j, f j p n)
    (mul_nonneg (inv_nonneg.mpr hr.le) (sum_nonneg fun j _ => hv j))
    (fun p s => (R : ℝ≥0∞)⁻¹ * ∑ j, g j p s)
    (measurable_const.mul (Finset.measurable_sum _ (fun j _ => hm j))) ?_ (fun p n s hs =>
      mul_le_mul_right (sum_le_sum fun j _ => hf j p n s hs) _)
  intro s
  have h : ∀ j, Measurable fun p => g j p s :=
    fun j => (hm j).comp (measurable_id.prodMk measurable_const)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => h j),
    lintegral_finsetSum _ (fun j _ => h j), ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
    ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun j _ => hv j]
  exact mul_le_mul_right (sum_le_sum fun j _ => (hc j s).2) _

variable (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) (hk : TightKnobsValid kn)
  (τs δ cut z β x : Fin R → ℝ) (m k : Fin R → ℕ)
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "E" => Real.exp maxClockLogRate
local notation "L" => E * span tp
local notation "V" => E * kn.syncWin

def probeDelayRisk (pairs : ℕ) (j : Fin R) (d cut x z : ℝ) (b : BeaconBudget d) : ℝ :=
  if dep.sender = dep.host j then 0 else
    (delayWindow Real.pi (min cut b.gate) (releaseWindow cfg tp d) pairs).risk
      (afterBeacons d b.gate b.reserve b.allowance) x z (b.retry.backoff z)

def evaluatedShare (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :=
  ENNReal.ofReal (speakerMean fun j =>
    beaconWindowAllowance dep la c kn j (some (τs j)) (δ j) (cut j) (z j) (β j) (m j) (k j) pairs (b j)) +
    ENNReal.ofReal (speakerMean fun j => probeDelayRisk dep la c kn pairs j (δ j) (cut j) (x j) (z j) (b j))

include hk in
private theorem windowDelay_rate (hR : 0 < R) (hd : ∀ j, 0 < δ j)
    (hx : ∀ j, 0 ≤ x j) (hz : ∀ j, 0 ≤ z j) (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :
    frameRate dep (fun j => windowDelay dep la c kn j (δ j) (cut j) (x j) (z j) (b j)) ≤
      ENNReal.ofReal (speakerMean fun j => probeDelayRisk dep la c kn pairs j (δ j) (cut j) (x j) (z j) (b j)) := by
  let g := fun j (p : U) (s : Time) => cappedCharge dep.sender (dep.host j) (min (cut j) (b j).gate)
    (afterBeacons (δ j) (b j).gate (b j).reserve (b j).allowance)
    (x j) (z j) (b j).retry (s - E/dep.rate - L) (s + (V + δ j)) p
  refine rate_mean dep hR g _ (fun j => cost_meas _ _ _ _ _ _ _ measurable_fst
    ((measurable_snd.sub measurable_const).sub measurable_const) (measurable_snd.add measurable_const))
    ?_ ?_
  · intro j s
    have he := (Real.exp_pos maxClockLogRate).le
    have hl := mul_nonneg he (span_nonneg dep la c kn hk)
    have hu := add_nonneg (mul_nonneg he hk.syncWin_pos.le) (hd j).le
    have hp := div_nonneg he dep.rate_pos.le
    have hab : s - E/dep.rate - L ≤ s + (V + δ j) := by linarith only [hl,hu,hp]
    have e : s + (V + δ j) - (s - E/dep.rate - L) = releaseWindow cfg tp (δ j) := by
      rw [releaseWindow_eq dep la c kn]
      ring
    have h := cost_mean (R := R) dep.sender (dep.host j) (min (cut j) (b j).gate)
      (afterBeacons (δ j) (b j).gate (b j).reserve (b j).allowance) _ _ (b j).retry pairs hab (hx j) (hz j)
    rw [e] at h
    exact h
  intro j p n s hs
  exact iInf_le_of_le s (iInf_le_of_le hs (joint_le ..))

include hk in
/-- The entire delay charge is a function of the law, the deployment,
the algorithm inputs and symbolic probe budgets. No statistic of
clock successes or cache use is needed on the right-hand side. -/
theorem beaconShare_le_evaluated (hR : 0 < R) (hd : ∀ j, 0 < δ j)
    (hx : ∀ j, 0 ≤ x j) (hz : ∀ j, 0 ≤ z j) (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :
    beaconShare dep la c kn τs δ cut z β m k pairs b ≤
      evaluatedShare dep la c kn τs δ cut z β x m k pairs b := by
  refine (beaconShare_le_window dep la c kn hk τs δ cut z β x m k hd hx hz pairs b).trans
    (add_le_add le_rfl (windowDelay_rate dep la c kn hk δ cut z x hR hd hx hz pairs b))

def recentEvaluatedShare (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :=
  ENNReal.ofReal (speakerMean fun j =>
    historyAllowance dep la c kn j (τs j) (δ j) (cut j) (z j) (β j) (m j) (k j) pairs (b j)) +
    ENNReal.ofReal (speakerMean fun j => probeDelayRisk dep la c kn pairs j (δ j) (cut j) (x j) (z j) (b j))

include hk in
/-- Both history tests bound the actual header failures on the full
prior. Use the smaller queue charge before averaging over speakers. -/
theorem admissionOutage_le_recent [Fintype H] (hR : 0 < R) (hf : ∀ j, Fits tp (δ j))
    (hd : ∀ j, 0 < δ j) (hx : ∀ j, 0 ≤ x j) (hz : ∀ j, 0 ≤ z j) (hβ : ∀ j, 0 ≤ β j)
    (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :
    frameRate dep (fun j p n => if covered dep j (cut j) p then 0 else
      admissionOutage dep la c kn j (δ j) p n (.handover (τs j))) ≤
      recentEvaluatedShare dep la c kn τs δ cut z β x m k pairs b :=
  (admissionOutage_le_historyAllowance dep la c kn hk τs δ cut z β x m k hR hf hd hx hz hβ pairs b).trans
    (add_le_add le_rfl (windowDelay_rate dep la c kn hk δ cut z x hR hd hx hz pairs b))

end Unisono.Solutions.Tight.Bellman.ProbeGrid
