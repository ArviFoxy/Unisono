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
open MeasureTheory Finset Filter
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
  (gate i j B).indicator (fun q => priceLeg i j a b x q + priceLeg j i a b x q) p +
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
  exact measurable_const.min ((hm.ite hB measurable_const).add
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
      rw [Set.indicator_of_mem (show p ∈ gate i j B from hB)]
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
  have hm := Redraw.mark_mean (R := R) i j hij hab hx B pairs
  have hf : Measurable fun p : U => priceLeg i j a b x p + priceLeg j i a b x p :=
    (leg_meas i j measurable_id measurable_const measurable_const x).add
      (leg_meas j i measurable_id measurable_const measurable_const x)
  simp only [jointCharge]
  rw [lintegral_add_left (hf.indicator (gate_ms i j B)),
    ENNReal.ofReal_add (Redraw.mark_risk_nn R hij _ _ pairs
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
    refine ⟨le_min zero_le_one (add_nonneg (Redraw.mark_risk_nn R hij _ _ pairs (sub_nonneg.mpr hab))
      (le_min (div_nonneg hd.pos hr.le) (sq_nonneg _))),le_min ?_ ?_⟩
    · exact (lintegral_mono fun _ => min_le_left ..).trans (by simp)
    exact (lintegral_mono fun _ => min_le_right ..).trans
      (jointCharge_mean i j B room x z test pairs hab hij hr hx hz)
  simp [hr]

end Joint

variable (dep : Deployment H R)

/-- A measurable upper bound on the accumulated cost at each horizon.
The underlying frame test can involve an arbitrary choice of a time
inside the capture interval. Summing the upper bounds keeps the
expectation valid without any measurability or independence of those choices. -/
structure PrefixCharge (f : U → ℕ → ℝ≥0∞) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  majorant : ∃ a : Time → U → ℝ≥0∞, (∀ t, Measurable (a t)) ∧
    (∀ t p, (unifiedWorld dep p).accruedFrames (f p) t ≤ a t p) ∧
    longRun (fun t => ∫⁻ p, a t p ∂unifiedMeasure) ≤ ENNReal.ofReal x

namespace PrefixCharge
variable {dep} {f g : UnifiedSpace H R → ℕ → ℝ≥0∞} {x y : ℝ}

theorem ofCharge (h : Charge dep f x) : PrefixCharge dep f x :=
  ⟨h.nonneg,_,h.meas_acc,fun _ _ => le_rfl,h.bound⟩

theorem bound (h : PrefixCharge dep f x) :
    longRun (fun t => ∫⁻ p, (unifiedWorld dep p).accruedFrames (f p) t ∂unifiedMeasure) ≤
      ENNReal.ofReal x := by
  obtain ⟨_,_,hle,hb⟩ := h.majorant
  exact le_trans (limsup_le_limsup (Filter.Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono (hle t)) _)) hb

theorem mono (h : PrefixCharge dep f x) (hle : ∀ p n, g p n ≤ f p n) : PrefixCharge dep g x := by
  obtain ⟨a,hm,hf,hb⟩ := h.majorant
  exact ⟨h.nonneg,a,hm,fun t p =>
    ((unifiedWorld dep p).accruedFrames_mono (hle p) t).trans (hf t p),hb⟩

theorem add (h : PrefixCharge dep f x) (k : PrefixCharge dep g y) :
    PrefixCharge dep (fun p n => f p n + g p n) (x+y) := by
  obtain ⟨a,ha,hf,hu⟩ := h.majorant
  obtain ⟨b,hb,hg,hv⟩ := k.majorant
  refine ⟨add_nonneg h.nonneg k.nonneg,fun t p => a t p + b t p,
    fun t => (ha t).add (hb t),?_,?_⟩
  · intro t p
    have he := (unifiedWorld dep p).accruedFrames_weighted 1 1 (f p) (g p) t
    simp only [one_mul] at he
    exact he.ge.trans (add_le_add (hf t p) (hg t p))
  simp_rw [lintegral_add_left (ha _)]
  rw [ENNReal.ofReal_add h.nonneg k.nonneg]
  exact (longRun_add_le _ _).trans (add_le_add hu hv)

theorem scale_le (h : PrefixCharge dep f x) (hy : 0 ≤ y)
    (hle : ∀ t p, (unifiedWorld dep p).accruedFrames (g p) t ≤
      ENNReal.ofReal y * (unifiedWorld dep p).accruedFrames (f p) t) :
    PrefixCharge dep g (y*x) := by
  obtain ⟨a,hm,hf,hb⟩ := h.majorant
  refine ⟨mul_nonneg hy h.nonneg,fun t p => ENNReal.ofReal y * a t p,
    fun t => measurable_const.mul (hm t),fun t p =>
    (hle t p).trans (mul_le_mul_of_nonneg_left (hf t p) zero_le),?_⟩
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal_mul hy]
  exact (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_of_nonneg_left hb zero_le)

theorem scale (h : PrefixCharge dep f x) (hy : 0 ≤ y) :
    PrefixCharge dep (fun p n => ENNReal.ofReal y * f p n) (y*x) := by
  refine h.scale_le hy fun t p => ?_
  simpa only [zero_mul,add_zero] using
    ((unifiedWorld dep p).accruedFrames_weighted (ENNReal.ofReal y) 0 (f p) (f p) t).ge

theorem mean (hR : 0 < R) {b : Fin R → U → ℕ → ℝ≥0∞} {a : Fin R → ℝ}
    (hb : ∀ j, PrefixCharge dep (b j) (a j)) :
    PrefixCharge dep (fun p n => (R : ℝ≥0∞)⁻¹ * ∑ j, b j p n) (speakerMean a) := by
  have hs (s : Finset (Fin R)) :
      PrefixCharge dep (fun p n => ∑ j ∈ s, b j p n) (∑ j ∈ s, a j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      simpa only [ENNReal.ofReal_zero] using (ofCharge (Charge.const (dep := dep) (le_refl (0 : ℝ))))
    | @insert j s hj ih =>
      simp only [sum_insert hj]
      exact (hb j).add ih
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  have h := (hs univ).scale (inv_nonneg.mpr hp.le)
  rw [ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_natCast] at h
  unfold speakerMean
  rw [foldl_sum_finRange]
  change PrefixCharge dep _ ((∑ j, a j) / (R : ℝ))
  rwa [div_eq_inv_mul]

private theorem of_trueTime (g : U → Time → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (hc : ∀ s, 0 ≤ x ∧ (∫⁻ p, g p s ∂unifiedMeasure) ≤ ENNReal.ofReal x)
    (hf : ∀ p n, ∀ s ∈ Set.Ioc ((unifiedWorld dep p).source.capture n)
      ((unifiedWorld dep p).source.capture (n+1)), f p n ≤ g p s) :
    PrefixCharge dep f x := by
  let step := Real.exp maxClockLogRate / dep.rate
  refine ⟨(hc 0).1,fun t p => ∫⁻ s in Set.Ioc 0 (t+step), g p s,
    fun _ => hg.lintegral_prod_right,fun t p => accrued_le_integral dep p t _ _ (hf p),?_⟩
  refine le_trans ?_ (longRun_ofReal_linear_add_const_le x (x*step))
  refine limsup_le_limsup (Filter.Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [lintegral_lintegral_swap (f := g) hg.aemeasurable]
  refine le_trans (lintegral_mono fun s => (hc s).2) ?_
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (hc 0).1,mul_add]

end PrefixCharge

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
    beaconWindowAllowance dep la c kn j (.handover (τs j)) (δ j) (cut j) (z j) (β j) (m j) (k j) pairs (b j)) +
    ENNReal.ofReal (speakerMean fun j => probeDelayRisk dep la c kn pairs j (δ j) (cut j) (x j) (z j) (b j))

include hk in
theorem windowDelay_charge (hd : ∀ j, 0 < δ j) (hx : ∀ j, 0 ≤ x j)
    (hz : ∀ j, 0 ≤ z j) (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) (j : Fin R) :
    PrefixCharge dep (windowDelay dep la c kn j (δ j) (cut j) (x j) (z j) (b j))
      (probeDelayRisk dep la c kn pairs j (δ j) (cut j) (x j) (z j) (b j)) := by
  let g := fun j (p : U) (s : Time) => cappedCharge dep.sender (dep.host j) (min (cut j) (b j).gate)
    (afterBeacons (δ j) (b j).gate (b j).reserve (b j).allowance)
    (x j) (z j) (b j).retry (s - E/dep.rate - L) (s + (V + δ j)) p
  refine PrefixCharge.of_trueTime (g j) (cost_meas _ _ _ _ _ _ _ measurable_fst
    ((measurable_snd.sub measurable_const).sub measurable_const) (measurable_snd.add measurable_const))
    ?_ ?_
  · intro s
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
  intro p n s hs
  exact iInf_le_of_le s (iInf_le_of_le hs (joint_le ..))

include hk in
theorem windowDelay_rate (hR : 0 < R) (hd : ∀ j, 0 < δ j)
    (hx : ∀ j, 0 ≤ x j) (hz : ∀ j, 0 ≤ z j) (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :
    frameRate dep (fun j => windowDelay dep la c kn j (δ j) (cut j) (x j) (z j) (b j)) ≤
      ENNReal.ofReal (speakerMean fun j => probeDelayRisk dep la c kn pairs j (δ j) (cut j) (x j) (z j) (b j)) := by
  exact (PrefixCharge.mean hR (windowDelay_charge dep la c kn hk δ cut z x hd hx hz pairs b)).bound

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
