-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Mathlib.Probability.StrongLaw
public import Unisono.Spec.CrossingCount
public import Unisono.Spec.MeasurableTime
public import Unisono.Spec.Models.UnifiedWorld
public import Unisono.Spec.Processes.MeasurableDelay
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

/-!
# Core non-gauge Bayes lower bounds and anti-vacuity on `UnifiedWorld`

Establishes foundational anti-vacuity, baseline, and non-gauge Bayes lower bounds for
`Unisono.Spec.Models.UnifiedWorld` over arbitrary finite topologies `dep : Deployment H R`:

1. **Deterministic sample-count bounds & anti-vacuity (`CodedSolution.silence`):**
   - `speakerSampleCount_bounds`: deterministic two-sided bounds on the number of output samples
     of speaker `r` before horizon `T > 0` for every outcome `p : UnifiedSpace H R`.
   - `unified_silence_cost_bounds`, `unified_silence_avgExpectedCost_le`,
     `unified_silence_avgExpectedCost_lt_top`, `unified_silence_leastExpectedCost_ge`, and
     `unified_silence_unifiedCompared`: proves `UnifiedOptimalWithin` is strictly non-vacuous and
     pins the silence baseline cost inside `c.missed * dep.rate * exp (±maxClockLogRate)`.
2. **Irreducible receiver hardware xrun floor (`unified_rxXrun_lower_bound`):**
   - Pathwise trigger (`unified_outAt_le_asked_of_cbJitter`, `unified_plays_none_of_cbJitter`)
     and strictly positive floor `unifiedRxXrunFloor dep c` holding for **every**
     `CodedSolution H R Msg` (without `UnifiedCompared`, `CarriesFramesOn`, `WithinStep`, or
     `WithinBudget`), in both conditional-on-macro-fields and unconditional forms.
3. **Causal remote-delivery outage/pause frontier (`unified_remoteDelivery_lower_bound`):**
   - Exact pathwise causal trade-off (`unified_remote_causal_tradeoff`,
     `unified_remote_newGround_latency_ge`) for any `CodedSolution` with `CarriesFramesOn` on
     sender-incident links, covering link outages, link FIFO pauses, and sender/receiver host
     pauses.
   - Almost-sure tameness of `outage` and strictly positive `unifiedRemoteDeliveryFloor dep c u`
     bounding `τ.leastExpectedCost` whenever `τ.WithinStep` holds a.s. with `u < 1`, in both
     conditional-on-macro-fields and unconditional forms.
4. **Combined non-gauge floor (`unifiedNonGaugeFloor_le_leastExpectedCost`):**
   - Per-speaker maximum `unifiedNonGaugeFloor dep c u` combining receiver xruns and remote
     outage/pause delivery without double-counting, plus a composable horizon-observable theorem
     (`unifiedNonGauge_horizon_obs`) using only `c.latency` and `c.missed` so downstream
     optimality theorems can add the gauge-asymmetry floor cleanly.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.UnifiedWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport
open Unisono.Spec.Processes (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub Tame backlog isBacklog_backlog handledAt le_handledAt handledAt_mono valueAfter valueAfter_eq measurable_valueAfter hasSum_natCast_poisson)
open Unisono.Spec.Streaming (fifoMax le_fifoMax backlog_nonneg clockAdvance_sub_bounds
  clockAdvance_tendsto_atTop_of_bdd clockAdvance_tendsto_atBot_of_bdd riemannSum integralM
  integralM_eq invMonoM invMonoM_eq measurable_invMonoM longRun_eq_nat GoodStep
  card_not_goodStep_le)

variable {H : Type} {R : ℕ}

/-! ## 0. Shared measurability, product-space splitting, and elementary probability laws -/

section Helpers

private theorem measurable_pausedPath_pi : Measurable pausedPath :=
  measurable_pi_iff.mpr measurable_pausedPath

private theorem measurable_pausedPath_uncurry :
    Measurable fun p : Cells × Time => pausedPath p.1 p.2 := by
  have h : (fun p : Cells × Time => pausedPath p.1 p.2)
      = (fun q : (Time → ℝ) × ℝ => valueAfter q.1 q.2) ∘
          fun p : Cells × Time => (pausedPath p.1, p.2) := by
    funext ⟨ω, t⟩
    exact (valueAfter_eq (pausedPath_rightContinuous ω t)).symm
  rw [h]
  exact measurable_valueAfter.comp
    ((measurable_pausedPath_pi.comp measurable_fst).prodMk measurable_snd)

private theorem measurable_stationaryPath_uncurry :
    Measurable fun p : (ℝ≥0 → ℝ) × Time => stationaryPath 1 1 p.1 p.2 := by
  have h : (fun p : (ℝ≥0 → ℝ) × Time => stationaryPath 1 1 p.1 p.2)
      = (fun q : (Time → ℝ) × ℝ => valueAfter q.1 q.2) ∘
          fun p : (ℝ≥0 → ℝ) × Time => (stationaryPath 1 1 p.1, p.2) := by
    funext ⟨y, t⟩
    exact (valueAfter_eq (continuous_stationaryPath 1 1 y).continuousAt.continuousWithinAt).symm
  rw [h]
  exact measurable_valueAfter.comp
    (((measurable_stationaryPath 1 1).comp measurable_fst).prodMk measurable_snd)

private theorem measurable_riemannSum_var {α : Type*} [MeasurableSpace α]
    {g : α → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) (N : ℕ) :
    Measurable fun ω => riemannSum (g ω) (a ω) (b ω) N := by
  unfold riemannSum
  refine ((hb.sub ha).div_const _).mul (Finset.measurable_sum _ fun j _ => ?_)
  have hpt : Measurable fun ω => a ω + (j : ℝ) * (b ω - a ω) / ((N : ℝ) + 1) :=
    ha.add ((measurable_const.mul (hb.sub ha)).div_const _)
  exact hg.comp (measurable_id.prodMk hpt)

private theorem measurable_integralM_var {α : Type*} [MeasurableSpace α]
    {g : α → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun ω => integralM (g ω) (a ω) (b ω) := by
  unfold integralM
  refine Measurable.ite (measurableSet_le ha hb)
    (Measurable.limsup fun N => measurable_riemannSum_var hg ha hb N)
    (Measurable.limsup fun N => measurable_riemannSum_var hg hb ha N).neg

private theorem measurable_scaledBand_uncurry {α : Type*} [MeasurableSpace α]
    {ν τ : α → ℝ} (hν : Measurable ν) (hτ : Measurable τ)
    {Z : α → ℝ≥0 → ℝ} (hZ : Measurable Z) :
    Measurable fun p : α × Time =>
      scaledBand (ν p.1) (τ p.1) (stationaryPath 1 1 (Z p.1)) p.2 := by
  have heq : (fun p : α × Time =>
        scaledBand (ν p.1) (τ p.1) (stationaryPath 1 1 (Z p.1)) p.2)
      = fun p : α × Time =>
        (ν p.1 / τ p.1) * integralM
          (fun u => Real.tanh (stationaryPath 1 1 (Z p.1) (u / τ p.1)))
          (p.2 - τ p.1) p.2 := by
    funext ⟨a, t⟩
    unfold scaledBand Streaming.smoothBand
    congr 1
    have hcont : Continuous fun u => Real.tanh (stationaryPath 1 1 (Z a) (u / τ a)) :=
      Streaming.continuous_tanh.comp
        ((continuous_stationaryPath 1 1 (Z a)).comp (continuous_id.div_const _))
    exact (integralM_eq hcont (t - τ a) t).symm
  rw [heq]
  refine ((hν.comp measurable_fst).div (hτ.comp measurable_fst)).mul ?_
  have hg : Measurable (Function.uncurry fun (p : α × Time) (u : ℝ) =>
      Real.tanh (stationaryPath 1 1 (Z p.1) (u / τ p.1))) := by
    have hst : Measurable fun q : (α × Time) × ℝ =>
        stationaryPath 1 1 (Z q.1.1) (q.2 / τ q.1.1) :=
      measurable_stationaryPath_uncurry.comp (f := fun q : (α × Time) × ℝ =>
        (Z q.1.1, q.2 / τ q.1.1))
        ((hZ.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.div (hτ.comp (measurable_fst.comp measurable_fst))))
    exact Streaming.continuous_tanh.measurable.comp hst
  exact measurable_integralM_var hg (measurable_snd.sub (hτ.comp measurable_fst)) measurable_snd

section ClockLaw
set_option linter.concreteInstances false
variable [population : WorldPrior ℝ]

private theorem measurable_rawHostLogRateAt_uncurry (h : H) :
    Measurable fun p : UnifiedSpace H R × Time =>
      PathSample.rawHostLogRateAt (extractHyper p.1.1) (extractDyn p.1.2) h p.2 := by
  unfold PathSample.rawHostLogRateAt PathSample.hostSkewScale PathSample.hostWanderAmp
    PathSample.hostWanderTime PathSample.logNorm
  have h1 : Measurable fun p : UnifiedSpace H R × Time =>
      Real.exp (Real.log population.skew.median + population.skew.logSd * p.1.1 (.hostSkewScaleG h))
        * p.1.2 (.hostLogRateG h) := by
    have ha : Measurable fun p : UnifiedSpace H R × Time => p.1.1 (.hostSkewScaleG h) :=
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    have hb : Measurable fun p : UnifiedSpace H R × Time => p.1.2 (.hostLogRateG h) :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    exact (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul ha))).mul hb
  refine h1.add (Finset.measurable_sum _ fun k _ => ?_)
  refine measurable_scaledBand_uncurry (α := UnifiedSpace H R)
    (ν := fun q => Real.exp (Real.log population.wander.median + population.wander.logSd * q.1 (.hostWanderAmpG h k)))
    (τ := fun q => Real.exp (Real.log (if k = 0 then WorldPrior.shortBand else WorldPrior.longBand).median
      + (if k = 0 then WorldPrior.shortBand else WorldPrior.longBand).logSd * q.1 (.hostWanderTimeG h k)))
    (Z := fun q => q.2 (.hostWanderGP h k)) ?_ ?_ ?_
  · exact Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)))
  · exact (measurable_pi_apply _).comp measurable_snd

private theorem measurable_ownDevLogRateAt_uncurry (x : Option (Fin R)) :
    Measurable fun p : UnifiedSpace H R × Time =>
      PathSample.ownDevLogRateAt (extractHyper p.1.1) (extractDyn p.1.2) x p.2 := by
  unfold PathSample.ownDevLogRateAt PathSample.devSkewScale PathSample.devWanderAmp
    PathSample.devWanderTime PathSample.logNorm
  have h1 : Measurable fun p : UnifiedSpace H R × Time =>
      Real.exp (Real.log population.skew.median + population.skew.logSd * p.1.1 (.devSkewScaleG x))
        * p.1.2 (.devLogRateG x) := by
    have ha : Measurable fun p : UnifiedSpace H R × Time => p.1.1 (.devSkewScaleG x) :=
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    have hb : Measurable fun p : UnifiedSpace H R × Time => p.1.2 (.devLogRateG x) :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    exact (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul ha))).mul hb
  refine h1.add (Finset.measurable_sum _ fun k _ => ?_)
  refine measurable_scaledBand_uncurry (α := UnifiedSpace H R)
    (ν := fun q => Real.exp (Real.log population.wander.median + population.wander.logSd * q.1 (.devWanderAmpG x k)))
    (τ := fun q => Real.exp (Real.log (if k = 0 then WorldPrior.shortBand else WorldPrior.longBand).median
      + (if k = 0 then WorldPrior.shortBand else WorldPrior.longBand).logSd * q.1 (.devWanderTimeG x k)))
    (Z := fun q => q.2 (.devWanderGP x k)) ?_ ?_ ?_
  · exact Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)))
  · exact (measurable_pi_apply _).comp measurable_snd

private theorem measurable_devLogRateAt_uncurry (dep : Deployment H R) (x : Option (Fin R)) :
    Measurable fun p : UnifiedSpace H R × Time =>
      PathSample.devLogRateAt (extractHyper p.1.1) (extractDyn p.1.2) dep x p.2 := by
  unfold PathSample.devLogRateAt
  have hα : Measurable fun p : UnifiedSpace H R × Time =>
      sigmoid (population.deviceCouplingWidth * p.1.1 (.devHostCouplingG x)) :=
    measurable_sigmoid.comp (measurable_const.mul
      ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)))
  exact continuous_clampLogRate.measurable.comp
    ((hα.mul (measurable_rawHostLogRateAt_uncurry (PathSample.devHost dep x))).add
      ((measurable_const.sub hα).mul (measurable_ownDevLogRateAt_uncurry x)))

private theorem measurable_clockAdvance_dev_uncurry (dep : Deployment H R) (x : Option (Fin R)) :
    Measurable fun p : UnifiedSpace H R × Time =>
      clockAdvance (PathSample.devLogRateAt (extractHyper p.1.1) (extractDyn p.1.2) dep x) p.2 := by
  let g0 : UnifiedSpace H R × Time → ℝ := fun q =>
    PathSample.devLogRateAt (extractHyper q.1.1) (extractDyn q.1.2) dep x q.2
  have hg0 : Measurable g0 := measurable_devLogRateAt_uncurry dep x
  have heq : (fun p : UnifiedSpace H R × Time =>
        clockAdvance (PathSample.devLogRateAt (extractHyper p.1.1) (extractDyn p.1.2) dep x) p.2)
      = fun p : UnifiedSpace H R × Time =>
        integralM (fun u => Real.exp (g0 (p.1, u))) 0 p.2 := by
    funext ⟨q, t⟩
    unfold clockAdvance
    have hcont : Continuous fun u => Real.exp (g0 (q, u)) :=
      Real.continuous_exp.comp
        (PathSample.continuous_devLogRateAt _ _ (extractRegular q.1 q.2) dep x)
    exact (integralM_eq hcont 0 t).symm
  rw [heq]
  have hg : Measurable (Function.uncurry fun (p : UnifiedSpace H R × Time) (u : ℝ) =>
      Real.exp (g0 (p.1, u))) := by
    have hmap : Measurable fun q : (UnifiedSpace H R × Time) × ℝ => (q.1.1, q.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact Real.continuous_exp.measurable.comp (hg0.comp hmap)
  exact measurable_integralM_var hg measurable_const measurable_snd

private theorem devClockAdvance_surjective (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) :
    Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep x)) :=
  clockAdvance_surjective (PathSample.continuous_devLogRateAt θ ω hreg dep x)
    (clockAdvance_tendsto_atTop_of_bdd (PathSample.continuous_devLogRateAt θ ω hreg dep x)
      (PathSample.abs_devLogRateAt_le θ ω dep x))
    (clockAdvance_tendsto_atBot_of_bdd (PathSample.continuous_devLogRateAt θ ω hreg dep x)
      (PathSample.abs_devLogRateAt_le θ ω dep x))

private theorem measurable_devTimeOf (dep : Deployment H R) (x : Option (Fin R))
    {t₀ : UnifiedSpace H R → Time} (ht₀ : Measurable t₀) (a : ℝ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x (t₀ p) a := by
  let ca : UnifiedSpace H R × Time → ℝ := fun q =>
    clockAdvance (PathSample.devLogRateAt (extractHyper q.1.1) (extractDyn q.1.2) dep x) q.2
  have hca : Measurable ca := measurable_clockAdvance_dev_uncurry dep x
  have heq : (fun p : UnifiedSpace H R =>
        PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x (t₀ p) a)
      = fun p : UnifiedSpace H R => invMonoM (fun u => ca (p, u)) (ca (p, t₀ p) + a) := by
    funext p
    unfold PathSample.devTimeOf
    have hreg := extractRegular p.1 p.2
    have hmono := clockAdvance_strictMono (PathSample.continuous_devLogRateAt _ _ hreg dep x)
    have hsurj := devClockAdvance_surjective _ _ hreg dep x
    exact (invMonoM_eq hmono (clockAdvance_clockAdvanceTime hsurj _)).symm
  rw [heq]
  exact measurable_invMonoM
    (fun q => hca.comp (measurable_id.prodMk measurable_const))
    ((hca.comp (measurable_id.prodMk ht₀)).add measurable_const)

theorem measurable_outAt (dep : Deployment H R) (r : Fin R) (k : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k :=
  measurable_devTimeOf dep (some (dep.device r))
    (measurable_const.mul
      ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp measurable_snd))
    ((k : ℝ) / dep.rate)

theorem measurable_requestAt (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b :=
  measurable_devTimeOf dep (some (dep.device r))
    (measurable_const.mul
      ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp measurable_snd))
    (((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r)

theorem measurable_captureAt (dep : Deployment H R) (n : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep n :=
  measurable_devTimeOf dep none measurable_const ((n : ℝ) / dep.rate)

end ClockLaw

/-! ### Splitting `Measure.infinitePi` and factoring out the macro fields -/

/-- Measurable equivalence splitting a dependent function space along a decidable predicate `P`. -/
def splitPiEquiv {ι : Type*} (P : ι → Prop) [DecidablePred P] (α : ι → Type*)
    [∀ i, MeasurableSpace (α i)] :
    ((i : ι) → α i) ≃ᵐ ((i : {i // P i}) → α i.1) × ((i : {i // ¬ P i}) → α i.1) where
  toFun f := (fun i => f i.1, fun i => f i.1)
  invFun p i := if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv f := funext fun i => by by_cases h : P i <;> simp [h]
  right_inv p := Prod.ext
    (funext fun i => by dsimp; rw [dite_eq_left i.2])
    (funext fun i => by dsimp; rw [dite_eq_right i.2])
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1)
  measurable_invFun := measurable_pi_iff.mpr fun i => by
    by_cases h : P i
    · convert (measurable_pi_apply (a := (⟨i, h⟩ : {j // P j}))).comp measurable_fst using 1
      funext p
      exact dite_eq_left h
    · convert (measurable_pi_apply (a := (⟨i, h⟩ : {j // ¬ P j}))).comp measurable_snd using 1
      funext p
      exact dite_eq_right h

private theorem map_restrict_infinitePi {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (S : Set ι) :
    (Measure.infinitePi μ).map (fun f (i : S) => f i.1)
      = Measure.infinitePi (fun i : S => μ i.1) := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable fun f : (i : ι) → α i => fun i : S => f i.1 :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let s' : Finset ι := s.map ⟨Subtype.val, Subtype.val_injective⟩
  let t' : (i : ι) → Set (α i) := fun i => if h : i ∈ S then t ⟨i, h⟩ else Set.univ
  have hpre : (fun f : (i : ι) → α i => fun i : S => f i.1) ⁻¹' Set.pi (↑s) t
      = Set.pi (↑s') t' := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_map,
      Function.Embedding.coeFn_mk, t']
    constructor
    · rintro hf i ⟨⟨j, hj⟩, hjs, rfl⟩
      simp only [hj, ↓reduceDIte]
      exact hf ⟨j, hj⟩ hjs
    · intro hf ⟨j, hj⟩ hjs
      have h1 := hf j ⟨⟨j, hj⟩, hjs, rfl⟩
      simpa [hj] using h1
  rw [hpre, Measure.infinitePi_pi _ fun i hi => ?_]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [t', i.2]
  · obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_map.mp hi
    simpa [t', hj] using ht ⟨j, hj⟩

/-- Splitting `Measure.infinitePi μ` along any decidable predicate `P` is measure-preserving. -/
theorem measurePreserving_splitPiEquiv {ι : Type*} (P : ι → Prop) [DecidablePred P]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (splitPiEquiv P α) (Measure.infinitePi μ)
      ((Measure.infinitePi fun i : {i // P i} => μ i.1).prod
        (Measure.infinitePi fun i : {i // ¬ P i} => μ i.1)) := by
  refine ⟨(splitPiEquiv P α).measurable, ?_⟩
  let e₁ : ((i : ι) → α i) → ((i : {i // P i}) → α i.1) := fun f i => f i.1
  let e₂ : ((i : ι) → α i) → ((i : {i // ¬ P i}) → α i.1) := fun f i => f i.1
  have hm₁ : Measurable e₁ := measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have hm₂ : Measurable e₂ := measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have hind_all := iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have hdisj : Disjoint {i : ι | P i} {i : ι | ¬ P i} :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2 h1
  have hind : IndepFun e₁ e₂ (Measure.infinitePi μ) :=
    hind_all.indepFun_set _ _ hdisj (fun i => measurable_pi_apply i)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable).mp hind
  change (Measure.infinitePi μ).map (fun f => (e₁ f, e₂ f)) = _
  rw [hmap]
  congr 1
  · exact map_restrict_infinitePi μ {i | P i}
  · exact map_restrict_infinitePi μ {i | ¬ P i}

/-- The five macro latent environment coordinates of `HyperCoord H R`. -/
def isMacroCoord : HyperCoord H R → Prop
  | .xiGlobalNet | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel => True
  | _ => False

instance instDecidablePredIsMacroCoord : DecidablePred (isMacroCoord (H := H) (R := R)) := by
  intro c
  cases c <;> simp only [isMacroCoord] <;> infer_instance

/-- Space of macro latent environment fields (`xiGlobalNet`, `xiHostNet`, `xiHostOs`,
`xiPairRoute`, `xiChannel`). -/
abbrev MacroSpace (H : Type) (R : ℕ) :=
  (c : {c : HyperCoord H R // isMacroCoord c}) → c.1.Val

/-- Space of all non-macro hyperparameter, switching, and modulating-GP coordinates. -/
abbrev NonMacroHyperSpace (H : Type) (R : ℕ) :=
  (c : {c : HyperCoord H R // ¬ isMacroCoord c}) → c.1.Val

/-- Non-macro coordinates of `UnifiedSpace H R` (`NonMacroHyperSpace × DynSpace`). -/
abbrev NonMacroSpace (H : Type) (R : ℕ) := NonMacroHyperSpace H R × DynSpace H R

def macroMeasure : Measure (MacroSpace H R) :=
  Measure.infinitePi fun c : {c : HyperCoord H R // isMacroCoord c} => hyperCoordLaw c.1

def nonMacroHyperMeasure : Measure (NonMacroHyperSpace H R) :=
  Measure.infinitePi fun c : {c : HyperCoord H R // ¬ isMacroCoord c} => hyperCoordLaw c.1

def nonMacroMeasure : Measure (NonMacroSpace H R) :=
  nonMacroHyperMeasure.prod dynMeasure

instance isProbabilityMeasure_macroMeasure :
    IsProbabilityMeasure (macroMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

instance isProbabilityMeasure_nonMacroHyperMeasure :
    IsProbabilityMeasure (nonMacroHyperMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

instance isProbabilityMeasure_nonMacroMeasure :
    IsProbabilityMeasure (nonMacroMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (nonMacroHyperMeasure.prod dynMeasure))

/-- Measurable equivalence factoring `UnifiedSpace` into `MacroSpace × NonMacroSpace`. -/
def splitUnified : UnifiedSpace H R ≃ᵐ MacroSpace H R × NonMacroSpace H R :=
  ((splitPiEquiv (isMacroCoord (H := H) (R := R)) HyperCoord.Val).prodCongr
    (MeasurableEquiv.refl (DynSpace H R))).trans (MeasurableEquiv.prodAssoc ..)

theorem measurePreserving_splitUnified :
    MeasurePreserving (splitUnified (H := H) (R := R)) unifiedMeasure
      (macroMeasure.prod nonMacroMeasure) := by
  unfold splitUnified unifiedMeasure hyperMeasure nonMacroMeasure nonMacroHyperMeasure macroMeasure
  have h1 := (measurePreserving_splitPiEquiv (isMacroCoord (H := H) (R := R))
    (hyperCoordLaw (H := H) (R := R))).prod (MeasurePreserving.id (dynMeasure (H := H) (R := R)))
  have h2 := MeasureTheory.measurePreserving_prodAssoc
    (Measure.infinitePi fun c : {c : HyperCoord H R // isMacroCoord c} => hyperCoordLaw c.1)
    (Measure.infinitePi fun c : {c : HyperCoord H R // ¬ isMacroCoord c} => hyperCoordLaw c.1)
    (dynMeasure (H := H) (R := R))
  exact h2.comp h1

theorem measurePreserving_splitUnified_symm :
    MeasurePreserving (splitUnified (H := H) (R := R)).symm
      (macroMeasure.prod nonMacroMeasure) unifiedMeasure :=
  measurePreserving_splitUnified.symm

/-- Recombine a fixed macro field assignment with a non-macro outcome into `UnifiedSpace H R`. -/
abbrev combineMacro (mc : MacroSpace H R) (rem : NonMacroSpace H R) : UnifiedSpace H R :=
  splitUnified.symm (mc, rem)

theorem combineMacro_fst_of_macro (mc : MacroSpace H R) (rem : NonMacroSpace H R)
    {c : HyperCoord H R} (hc : isMacroCoord c) :
    (combineMacro mc rem).1 c = mc ⟨c, hc⟩ := by
  change (if h : isMacroCoord c then mc ⟨c, h⟩ else rem.1 ⟨c, h⟩) = mc ⟨c, hc⟩
  exact dite_eq_left hc

theorem combineMacro_fst_of_not_macro (mc : MacroSpace H R) (rem : NonMacroSpace H R)
    {c : HyperCoord H R} (hc : ¬ isMacroCoord c) :
    (combineMacro mc rem).1 c = rem.1 ⟨c, hc⟩ := by
  change (if h : isMacroCoord c then mc ⟨c, h⟩ else rem.1 ⟨c, h⟩) = rem.1 ⟨c, hc⟩
  exact dite_eq_right hc

theorem combineMacro_snd (mc : MacroSpace H R) (rem : NonMacroSpace H R) :
    (combineMacro mc rem).2 = rem.2 := rfl

private theorem mul_liminf_le (a : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    a * liminf u atTop ≤ liminf (fun n => a * u n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  exact iSup_mono fun n => le_iInf fun m => le_iInf fun hm => mul_le_mul_right (iInf₂_le m hm) _

private theorem sum_liminf_le {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, liminf (u i) atTop ≤ liminf (fun n => ∑ i ∈ s, u i n) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    refine (add_le_add le_rfl ih).trans ?_
    rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
      Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
    refine iSup_le fun n₁ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun n₂ => le_iSup_of_le (max n₁ n₂) (le_iInf fun m => le_iInf fun hm =>
      add_le_add (iInf₂_le m ((le_max_left _ _).trans hm))
        (iInf₂_le m ((le_max_right _ _).trans hm)))

/-! ### Elementary `unitExp`, `gaussianReal`, and `pauseLaw` tail bounds -/

private theorem unitExp_Iic_zero : unitExp (Set.Iic 0) = 0 := by
  unfold unitExp expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic]
  have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one 0
  simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self,
    ENNReal.ofReal_zero] at h
  exact h

private theorem unitExp_ae_nonneg : ∀ᵐ x ∂unitExp, 0 ≤ x := by
  have hpos : ∀ᵐ x ∂unitExp, 0 < x := by
    rw [ae_iff]; simpa [Set.Iic] using unitExp_Iic_zero
  exact hpos.mono fun _ hx => hx.le

private theorem unitExp_Ioi {a : ℝ} (ha : 0 ≤ a) :
    unitExp (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic]
  have hIic : unitExp (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
    unfold unitExp expMeasure gammaMeasure
    rw [withDensity_apply _ measurableSet_Iic]
    have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one a
    simp only [ha, ↓reduceIte, one_mul] at h
    exact h
  rw [hIic, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  congr 1; ring

private theorem unitExp_Ici_ge {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (Real.exp (-a)) ≤ unitExp (Set.Ici a) :=
  (unitExp_Ioi ha).symm.le.trans (measure_mono Set.Ioi_subset_Ici_self)

private theorem gaussianReal_Icc_neg_one_one_pos :
    0 < gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  have hpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-1 / 2)) ≤ gaussianPDF 0 1 x := by
    intro x hx
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ?_
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hle : ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-1 / 2)) * volume (Set.Icc (-1 : ℝ) 1)
      ≤ ∫⁻ x in Set.Icc (-1 : ℝ) 1, gaussianPDF 0 1 x := by
    calc _ = ∫⁻ _ in Set.Icc (-1 : ℝ) 1,
            ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-1 / 2)) := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc hpos
  refine lt_of_lt_of_le ?_ hle
  rw [Real.volume_Icc]
  have hc : 0 < (√(2 * Real.pi))⁻¹ * Real.exp (-1 / 2) :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

private theorem pauseLaw_unitExp_Ioi_ge (c : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal ((c : ℝ) * Real.exp (-(c : ℝ) - a)) ≤ pauseLaw c unitExp (Set.Ioi a) := by
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Ioi]
  have h1 : (poissonMeasure c {1} • sumLaw unitExp 1) (Set.Ioi a)
      ≤ ∑' n : ℕ, (poissonMeasure c {n} • sumLaw unitExp n) (Set.Ioi a) :=
    le_tsum (f := fun n : ℕ => (poissonMeasure c {n} • sumLaw unitExp n) (Set.Ioi a)) 1
  refine le_trans ?_ h1
  have hsum1 : sumLaw unitExp 1 = unitExp := by simp [sumLaw]
  rw [smul_apply, hsum1, smul_eq_mul, poissonMeasure_singleton, unitExp_Ioi ha,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [show -(c : ℝ) - a = -(c : ℝ) + (-a) by ring, Real.exp_add]
  ring

private theorem pauseLaw_dirac_one_zero_ge (c : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c (Measure.dirac (1 : ℝ)) {0} := by
  unfold pauseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  have h0 : (poissonMeasure c {0} • sumLaw (Measure.dirac (1 : ℝ)) 0) {0}
      ≤ ∑' n : ℕ, (poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0} :=
    le_tsum (f := fun n : ℕ => (poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0}) 0
  refine le_trans ?_ h0
  rw [smul_apply, smul_eq_mul, sumLaw, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)),
    mul_one, poissonMeasure_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, le_refl]

end Helpers

/-! ## 1. Deterministic clock/sample-count bounds & anti-vacuity (`CodedSolution.silence`) -/

section SilenceAndCounts

/-- The trivial silence coded solution: sends no messages, sets no timers, and plays `none`
(silence) at every output sample. -/
def _root_.Unisono.Spec.CodedTransport.CodedSolution.silence : CodedSolution H R Unit :=
  fun _ _ => { sends := [], timers := [], plays := fun _ => none }

private theorem silence_handle_inv [DecidableEq H] (w : World H R) (lookahead : ℕ+)
    {st : CodedState H R Unit} (hp : st.plays = fun _ _ => none) (hs : st.sent = [])
    (h : H) (t : Time) (obs : Observation H R (Unit × CodedSend)) :
    (st.handle CodedSolution.silence w lookahead h t obs).plays = (fun _ _ => none)
      ∧ (st.handle CodedSolution.silence w lookahead h t obs).sent = [] := by
  refine ⟨?_, by simp [CodedState.handle, CodedSolution.silence, CodedState.sendAll,
    CodedState.observe, hs]⟩
  funext r' k
  dsimp only [CodedState.handle, CodedSolution.silence, CodedState.sendAll, CodedState.observe,
    List.foldl_nil]
  cases obs with
  | asked r outputs _ =>
      dsimp only
      split_ifs <;> simp [playable, hp]
  | _ => exact congrFun (congrFun hp r') k

private theorem silence_states_inv [DecidableEq H] (w : World H R) (lookahead : ℕ+) :
    ∀ n : ℕ, (CodedSolution.silence.states w lookahead n).plays = (fun _ _ => none)
      ∧ (CodedSolution.silence.states w lookahead n).sent = []
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨hp, hs⟩ := silence_states_inv w lookahead n
    dsimp only [CodedSolution.states, CodedState.step]
    cases earliest ((CodedSolution.silence.states w lookahead n).toState.key w)
        (CodedSolution.silence.states w lookahead n).toState.due with
    | none => exact ⟨hp, hs⟩
    | some e =>
      cases e with
      | handed b => dsimp only; exact silence_handle_inv w lookahead hp hs _ _ _
      | asked r b => dsimp only; exact silence_handle_inv w lookahead hp hs _ _ _
      | arrival p =>
        dsimp only
        cases (CodedSolution.silence.states w lookahead n).inFlight[p]? with
        | none => exact ⟨hp, hs⟩
        | some m => dsimp only; apply silence_handle_inv <;> assumption
      | timer p =>
        dsimp only
        cases (CodedSolution.silence.states w lookahead n).timers[p]? with
        | none => exact ⟨hp, hs⟩
        | some u => dsimp only; apply silence_handle_inv <;> assumption

/-- `CodedSolution.silence` plays `none` at every speaker and output sample in every world. -/
theorem CodedSolution.silence_plays_eq_none [DecidableEq H] (w : World H R) (lookahead : ℕ+)
    (r : Fin R) (k : ℕ) :
    (CodedSolution.silence : CodedSolution H R Unit).plays w lookahead r k = none := by
  unfold CodedSolution.plays
  split_ifs with h
  · rw [(silence_states_inv w lookahead (Nat.find h)).1]
  · rfl

/-- For an all-`none` playback, `accruedCost` reduces to `c.missed` times the output count. -/
theorem world_accruedCost_none_eq (w : World H R) (c : Weights) (T : Time) :
    w.accruedCost (fun _ _ => none) c T
      = (c.missed : ℝ≥0∞) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
  have hpt : ∀ r n, w.playTime (fun _ _ => none) r n = none := fun r n => by
    unfold World.playTime Spec.playTime
    exact dite_eq_right fun ⟨_, _, _, hx, _⟩ => by cases hx
  have hsync : w.syncCost (fun _ _ => none) = fun _ => 0 :=
    funext fun n => by simp [World.syncCost, World.pairCost, hpt]
  have hlat : w.latencyCost (fun _ _ => none) = fun _ => 0 :=
    funext fun n => by simp [World.latencyCost, World.latencyAt, World.latency, hpt]
  have htrk : w.trackingCost (fun _ _ => none) = fun _ => 0 :=
    funext fun n => by simp [World.trackingCost, World.trackingAt, World.latency, hpt]
  have hrough : w.roughnessCost (fun _ _ => none) = fun _ _ => 0 :=
    funext fun r => funext fun k => by simp [World.roughnessCost, World.speed]
  have hdisc : ∀ k, discontinuityAt (fun _ => none) k = 0 := fun k => by simp [discontinuityAt]
  have hmiss : ∀ k, missedAt (fun _ => none) k = 1 := fun k => by simp [missedAt]
  unfold World.accruedCost
  simp [hsync, hlat, htrk, hrough, hdisc, hmiss, World.accruedFrames, World.accruedOutputs]

/-- Deterministic true-time interval bounds for audio-device oscillator advance `b - a ≥ 0`. -/
theorem devTimeOf_sub_bounds (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω)
    (dep : Deployment H R) (x : Option (Fin R)) (t₀ : Time) {a b : ℝ} (hab : a ≤ b) :
    Real.exp (-maxClockLogRate) * (b - a)
        ≤ PathSample.devTimeOf θ ω dep x t₀ b - PathSample.devTimeOf θ ω dep x t₀ a
      ∧ PathSample.devTimeOf θ ω dep x t₀ b - PathSample.devTimeOf θ ω dep x t₀ a
        ≤ Real.exp maxClockLogRate * (b - a) := by
  have hcont := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hbdd := PathSample.abs_devLogRateAt_le θ ω dep x
  have hsurj := devClockAdvance_surjective θ ω hreg dep x
  have hmono : StrictMono (clockAdvanceTime (PathSample.devLogRateAt θ ω dep x)) :=
    clockAdvanceTime_strictMono hcont hsurj
  have hle : PathSample.devTimeOf θ ω dep x t₀ a ≤ PathSample.devTimeOf θ ω dep x t₀ b :=
    hmono.monotone (by linarith)
  have hsub := clockAdvance_sub_bounds hcont hbdd hle
  have hdiff : clockAdvance (PathSample.devLogRateAt θ ω dep x)
        (PathSample.devTimeOf θ ω dep x t₀ b)
      - clockAdvance (PathSample.devLogRateAt θ ω dep x)
        (PathSample.devTimeOf θ ω dep x t₀ a) = b - a := by
    unfold PathSample.devTimeOf
    rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]
    ring
  rw [hdiff] at hsub
  have hexp_pos : 0 < Real.exp maxClockLogRate := Real.exp_pos _
  have hexpn_pos : 0 < Real.exp (-maxClockLogRate) := Real.exp_pos _
  have hinv1 : (Real.exp maxClockLogRate)⁻¹ = Real.exp (-maxClockLogRate) :=
    (Real.exp_neg _).symm
  have hinv2 : (Real.exp (-maxClockLogRate))⁻¹ = Real.exp maxClockLogRate := by
    rw [Real.exp_neg, inv_inv]
  constructor
  · have h1 := (div_le_iff₀' hexp_pos).mpr hsub.2
    rw [div_eq_inv_mul, hinv1] at h1
    exact h1
  · have h1 := (le_div_iff₀' hexpn_pos).mpr hsub.1
    rw [div_eq_inv_mul, hinv2] at h1
    exact h1

theorem devTimeOf_zero (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω)
    (dep : Deployment H R) (x : Option (Fin R)) (t₀ : Time) :
    PathSample.devTimeOf θ ω dep x t₀ 0 = t₀ := by
  unfold PathSample.devTimeOf
  rw [add_zero, clockAdvanceTime_clockAdvance (PathSample.continuous_devLogRateAt θ ω hreg dep x)]

theorem outAt_zero (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω)
    (dep : Deployment H R) (r : Fin R) :
    PathSample.outAt θ ω dep r 0 = PathSample.devStartTime ω (dep.device r) := by
  unfold PathSample.outAt
  rw [Nat.cast_zero, zero_div]
  exact devTimeOf_zero θ ω hreg dep (some (dep.device r)) _

theorem outAt_sub_bounds (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω)
    (dep : Deployment H R) (r : Fin R) (k : ℕ) :
    Real.exp (-maxClockLogRate) * ((k : ℝ) / dep.rate)
        ≤ PathSample.outAt θ ω dep r k - PathSample.devStartTime ω (dep.device r)
      ∧ PathSample.outAt θ ω dep r k - PathSample.devStartTime ω (dep.device r)
        ≤ Real.exp maxClockLogRate * ((k : ℝ) / dep.rate) := by
  have h := devTimeOf_sub_bounds θ ω hreg dep (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r))
    (div_nonneg (Nat.cast_nonneg k) dep.rate_pos.le)
  rw [devTimeOf_zero θ ω hreg dep (some (dep.device r)), sub_zero] at h
  exact h

theorem outAt_succ_sub_bounds (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω)
    (dep : Deployment H R) (r : Fin R) (k : ℕ) :
    Real.exp (-maxClockLogRate) / dep.rate
        ≤ PathSample.outAt θ ω dep r (k + 1) - PathSample.outAt θ ω dep r k
      ∧ PathSample.outAt θ ω dep r (k + 1) - PathSample.outAt θ ω dep r k
        ≤ Real.exp maxClockLogRate / dep.rate := by
  have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have h := devTimeOf_sub_bounds θ ω hreg dep (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r)) (div_le_div_of_nonneg_right hk dep.rate_pos.le)
  have hdiff : ((k + 1 : ℕ) : ℝ) / dep.rate - (k : ℝ) / dep.rate = 1 / dep.rate := by
    push_cast; ring
  rw [hdiff, mul_one_div, mul_one_div] at h
  exact h

theorem captureAt_succ_sub_bounds (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω)
    (dep : Deployment H R) (n : ℕ) :
    Real.exp (-maxClockLogRate) / dep.rate
        ≤ PathSample.captureAt θ ω dep (n + 1) - PathSample.captureAt θ ω dep n
      ∧ PathSample.captureAt θ ω dep (n + 1) - PathSample.captureAt θ ω dep n
        ≤ Real.exp maxClockLogRate / dep.rate := by
  have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have h := devTimeOf_sub_bounds θ ω hreg dep none 0 (div_le_div_of_nonneg_right hn dep.rate_pos.le)
  have hdiff : ((n + 1 : ℕ) : ℝ) / dep.rate - (n : ℝ) / dep.rate = 1 / dep.rate := by
    push_cast; ring
  rw [hdiff, mul_one_div, mul_one_div] at h
  exact h

theorem outAt_sub_requestAt_le (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω)
    (dep : Deployment H R) (r : Fin R) (b j : ℕ) :
    PathSample.outAt θ ω dep r (b * dep.devBlockSize (some (dep.device r)) + j)
        - PathSample.requestAt θ ω dep r b
      ≤ Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate) := by
  have ha_le : ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate
        - dep.speakerLead r
      ≤ ((b * dep.devBlockSize (some (dep.device r)) + j : ℕ) : ℝ) / dep.rate := by
    have hj : (0 : ℝ) ≤ (j : ℝ) / dep.rate := div_nonneg (Nat.cast_nonneg j) dep.rate_pos.le
    push_cast; rw [add_div]; linarith [dep.speakerLead_pos r]
  have h := (devTimeOf_sub_bounds θ ω hreg dep (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r)) ha_le).2
  have hdiff : ((b * dep.devBlockSize (some (dep.device r)) + j : ℕ) : ℝ) / dep.rate
      - (((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
      = dep.speakerLead r + (j : ℝ) / dep.rate := by
    push_cast; rw [add_div]; ring
  rw [hdiff] at h
  exact h

theorem exists_out_ge [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (T : Time) : ∃ k : ℕ, T ≤ ((unifiedWorld dep p).speaker r).out k := by
  set t₀ := PathSample.devStartTime (extractDyn p.2) (dep.device r)
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp maxClockLogRate * dep.rate * (T - t₀))
  refine ⟨k, ?_⟩
  have hlo := (outAt_sub_bounds (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep r k).1
  have hmul : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : T - t₀ < Real.exp (-maxClockLogRate) * ((k : ℝ) / dep.rate) := by
    have hk' := mul_lt_mul_of_pos_left hk (div_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos)
    have hlhs : Real.exp (-maxClockLogRate) / dep.rate
        * (Real.exp maxClockLogRate * dep.rate * (T - t₀)) = T - t₀ := by
      field_simp [dep.rate_pos.ne']
      linear_combination (T - t₀) * hmul
    have hrhs : Real.exp (-maxClockLogRate) / dep.rate * (k : ℝ)
        = Real.exp (-maxClockLogRate) * ((k : ℝ) / dep.rate) := by ring
    linarith
  change T ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k
  linarith

/-- Number of output samples of speaker `r` leaving strictly before true time `T`. -/
def speakerSampleCount [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (T : Time) : ℕ := by
  classical
  exact Nat.find (exists_out_ge dep p r T)

theorem speakerSampleCount_eq_tsum [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (T : Time) :
    (speakerSampleCount dep p r T : ℝ≥0∞)
      = ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0 := by
  classical
  unfold speakerSampleCount
  set N := Nat.find (exists_out_ge dep p r T)
  have hge : T ≤ ((unifiedWorld dep p).speaker r).out N := Nat.find_spec (exists_out_ge dep p r T)
  have hlt : ∀ k < N, ((unifiedWorld dep p).speaker r).out k < T :=
    fun k hk => not_le.mp (Nat.find_min (exists_out_ge dep p r T) hk)
  have hsupp : ∀ k ∉ Finset.range N,
      (if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    refine ite_eq_right fun hc => ?_
    have hm := ((unifiedWorld dep p).speaker r).out_strictMono.monotone hk
    linarith
  rw [tsum_eq_sum hsupp]
  calc (N : ℝ≥0∞) = ∑ _k ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
    _ = ∑ k ∈ Finset.range N, if ((unifiedWorld dep p).speaker r).out k < T then 1 else 0 :=
      Finset.sum_congr rfl fun k hk => (ite_eq_left (hlt k (Finset.mem_range.mp hk))).symm

/-- **Deterministic two-sided sample-count bounds** on `UnifiedWorld`: for every outcome
`p : UnifiedSpace H R`, every speaker `r : Fin R`, and every `T > 0`, the number of output
samples leaving before `T` lies between the `±maxClockLogRate` linear envelopes shifted by
`devStartTime`. -/
theorem speakerSampleCount_bounds [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) {T : Time} (hT : 0 < T) :
    Real.exp (-maxClockLogRate) * dep.rate
          * (T - max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))) - 1
        ≤ (speakerSampleCount dep p r T : ℝ)
      ∧ (speakerSampleCount dep p r T : ℝ)
        ≤ Real.exp maxClockLogRate * dep.rate
            * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1 := by
  classical
  set t₀ := PathSample.devStartTime (extractDyn p.2) (dep.device r)
  unfold speakerSampleCount
  set N := Nat.find (exists_out_ge dep p r T)
  have hge : T ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r N :=
    Nat.find_spec (exists_out_ge dep p r T)
  have hlt : ∀ k < N, PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k < T :=
    fun k hk => not_le.mp (Nat.find_min (exists_out_ge dep p r T) hk)
  have hmul : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  constructor
  · have hub := (outAt_sub_bounds (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep r N).2
    have h1 : T - max 0 t₀ ≤ Real.exp maxClockLogRate * ((N : ℝ) / dep.rate) := by
      have : t₀ ≤ max 0 t₀ := le_max_right 0 t₀
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le)
    have hrhs : Real.exp (-maxClockLogRate) * dep.rate
        * (Real.exp maxClockLogRate * ((N : ℝ) / dep.rate)) = (N : ℝ) := by
      field_simp [dep.rate_pos.ne']
      linear_combination (N : ℝ) * hmul
    linarith
  · rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0, Nat.cast_zero]
      have hnn : 0 ≤ Real.exp maxClockLogRate * dep.rate * (T + max 0 (-t₀)) :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le dep.rate_pos.le)
          (add_nonneg hT.le (le_max_left 0 (-t₀)))
      linarith
    · have hprev := hlt (N - 1) (Nat.sub_lt hNpos Nat.one_pos)
      have hlb := (outAt_sub_bounds (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r (N - 1)).1
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hNpos, Nat.cast_one]
      rw [hcast] at hlb
      have h1 : Real.exp (-maxClockLogRate) * (((N : ℝ) - 1) / dep.rate)
          < T + max 0 (-t₀) := by
        have : -t₀ ≤ max 0 (-t₀) := le_max_right 0 (-t₀)
        linarith
      have h2 := mul_lt_mul_of_pos_left h1 (mul_pos (Real.exp_pos maxClockLogRate) dep.rate_pos)
      have hlhs : Real.exp maxClockLogRate * dep.rate
          * (Real.exp (-maxClockLogRate) * (((N : ℝ) - 1) / dep.rate)) = (N : ℝ) - 1 := by
        field_simp [dep.rate_pos.ne']
        linear_combination ((N : ℝ) - 1) * hmul
      linarith

private theorem avg_fin_const (hR : 0 < R) (v : ℝ≥0∞) :
    (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, v = v := by
  have hR0 : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
  simp [← mul_assoc, ENNReal.inv_mul_cancel hR0 (ENNReal.natCast_ne_top R)]

private theorem tendsto_ofReal_mul_shift (a ρ b : ℝ) :
    Tendsto (fun T : Time => ENNReal.ofReal (a * (ρ + b / T))) atTop
      (𝓝 (ENNReal.ofReal (a * ρ))) := by
  have h1 : Tendsto (fun T : Time => b / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 := (tendsto_const_nhds (x := ρ)).add h1
  rw [add_zero] at h2
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h2.const_mul a)

/-- Deterministic upper bound on `CodedSolution.silence.cost` for every outcome `p` (all `R`). -/
theorem unified_silence_cost_le [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (lookahead : ℕ+) (c : Weights) :
    (CodedSolution.silence : CodedSolution H R Unit).cost (unifiedWorld dep p) lookahead c
      ≤ ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate) := by
  have hpeq : (CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead
      = fun _ _ => none :=
    funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
  rw [CodedSolution.cost, World.cost_eq_longRun_accruedCost, hpeq]
  unfold longRun
  simp_rw [world_accruedCost_none_eq]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [World.accruedOutputs]
  set ρ := dep.rate * Real.exp maxClockLogRate
  set B₀ : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    fun r => max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))
  have hB₀_nn : 0 ≤ B₀ :=
    (le_max_left 0 _).trans (Finset.le_sup'
      (f := fun r => max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
      (Finset.mem_univ ⟨0, hR⟩))
  have hle : (fun T : Time => (c.missed : ℝ≥0∞)
        * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T / ENNReal.ofReal T)
      ≤ᶠ[atTop] fun T : Time => ENNReal.ofReal ((c.missed : ℝ) * (ρ + (ρ * B₀ + 1) / T)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hacc : (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        ≤ ENNReal.ofReal (ρ * (T + B₀) + 1) := by
      unfold World.accruedOutputs
      rw [← avg_fin_const hR (ENNReal.ofReal (ρ * (T + B₀) + 1))]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      rw [← speakerSampleCount_eq_tsum, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := (speakerSampleCount_bounds dep p r hT).2
      have hsup : max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B₀ :=
        Finset.le_sup' (f := fun r => max 0 (-PathSample.devStartTime (extractDyn p.2)
          (dep.device r))) (Finset.mem_univ r)
      have hρpos : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
      have : Real.exp maxClockLogRate * dep.rate
          * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
          ≤ ρ * (T + B₀) := by
        simp only [ρ]; nlinarith
      linarith
    have hnum_nn : 0 ≤ ρ * (T + B₀) + 1 := by
      have : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
      nlinarith
    calc (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs (fun _ _ => 1) T / ENNReal.ofReal T
        ≤ (c.missed : ℝ≥0∞) * ENNReal.ofReal (ρ * (T + B₀) + 1) / ENNReal.ofReal T :=
          ENNReal.div_le_div_right (mul_le_mul_right hacc _) _
      _ = ENNReal.ofReal ((c.missed : ℝ) * ((ρ * (T + B₀) + 1) / T)) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.missed.coe_nonneg,
            ← ENNReal.ofReal_div_of_pos hT, mul_div_assoc]
      _ = ENNReal.ofReal ((c.missed : ℝ) * (ρ + (ρ * B₀ + 1) / T)) := by
          congr 2; field_simp [hT.ne']; ring
  have hlim := tendsto_ofReal_mul_shift (c.missed : ℝ) ρ (ρ * B₀ + 1)
  rw [show (c.missed : ℝ) * ρ = (c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate by
    simp only [ρ, mul_assoc]] at hlim
  exact (Filter.limsup_le_limsup hle).trans hlim.limsup_eq.le

/-- Deterministic lower bound on `CodedSolution.silence.cost` for every outcome `p` (`0 < R`). -/
theorem unified_silence_cost_ge [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (lookahead : ℕ+) (c : Weights) (hR : 0 < R) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ (CodedSolution.silence : CodedSolution H R Unit).cost (unifiedWorld dep p) lookahead c := by
  have hpeq : (CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead
      = fun _ _ => none :=
    funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
  rw [CodedSolution.cost, World.cost_eq_longRun_accruedCost, hpeq]
  unfold longRun
  simp_rw [world_accruedCost_none_eq]
  set ρ := dep.rate * Real.exp (-maxClockLogRate)
  set M₀ : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    fun r => max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))
  have hle : (fun T : Time => ENNReal.ofReal ((c.missed : ℝ) * (ρ + -(ρ * M₀ + 1) / T)))
      ≤ᶠ[atTop] fun T : Time => (c.missed : ℝ≥0∞)
        * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T / ENNReal.ofReal T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hacc : ENNReal.ofReal (ρ * (T - M₀) - 1)
        ≤ (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      rw [← avg_fin_const hR (ENNReal.ofReal (ρ * (T - M₀) - 1))]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      rw [← speakerSampleCount_eq_tsum, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := (speakerSampleCount_bounds dep p r hT).1
      have hsup : max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ M₀ :=
        Finset.le_sup' (f := fun r => max 0 (PathSample.devStartTime (extractDyn p.2)
          (dep.device r))) (Finset.mem_univ r)
      have hρpos : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
      have : ρ * (T - M₀) ≤ Real.exp (-maxClockLogRate) * dep.rate
          * (T - max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))) := by
        simp only [ρ]; nlinarith
      linarith
    have heq_rhs : (c.missed : ℝ) * (ρ + -(ρ * M₀ + 1) / T)
        = (c.missed : ℝ) * ((ρ * (T - M₀) - 1) / T) := by
      congr 1; field_simp [hT.ne']; ring
    rw [heq_rhs, ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_div_of_pos hT, mul_div_assoc]
    exact mul_le_mul_right (ENNReal.div_le_div_right hacc _) _
  have hlim := tendsto_ofReal_mul_shift (c.missed : ℝ) ρ (-(ρ * M₀ + 1))
  rw [show (c.missed : ℝ) * ρ = (c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate) by
    simp only [ρ, mul_assoc]] at hlim
  exact hlim.limsup_eq.symm.le.trans (Filter.limsup_le_limsup hle)

/-- **Two-sided deterministic cost bounds for `CodedSolution.silence` on `UnifiedWorld`**
(speaker-averaged, matching `World.accruedOutputs`). -/
theorem unified_silence_cost_bounds [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (lookahead : ℕ+) (c : Weights) (hR : 0 < R) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ (CodedSolution.silence : CodedSolution H R Unit).cost (unifiedWorld dep p) lookahead c
      ∧ (CodedSolution.silence : CodedSolution H R Unit).cost (unifiedWorld dep p) lookahead c
        ≤ ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate) :=
  ⟨unified_silence_cost_ge dep p lookahead c hR, unified_silence_cost_le dep p lookahead c⟩

private theorem lintegral_max_neg_devStartTime_lt_top (d : Fin R) :
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) d))
        ∂unifiedMeasure < ⊤ := by
  have hmp : MeasurePreserving (fun p : UnifiedSpace H R => p.2 (.devStartG d))
      unifiedMeasure (gaussianReal 0 1) :=
    (measurePreserving_eval_infinitePi dynCoordLaw (.devStartG d)).comp
      (MeasureTheory.measurePreserving_snd (μ := hyperMeasure) (ν := dynMeasure))
  have hm : Measurable fun g : ℝ => ENNReal.ofReal (max 0 (-((1 / 4 : ℝ) * g))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_const.mul measurable_id).neg)
  have heq : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) d)) ∂unifiedMeasure
      = ∫⁻ g : ℝ, ENNReal.ofReal (max 0 (-((1 / 4 : ℝ) * g))) ∂(gaussianReal 0 1) := by
    rw [← hmp.lintegral_comp hm]
    rfl
  rw [heq]
  have hint : Integrable (fun g : ℝ => g) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hfin : ∫⁻ g : ℝ, ‖g‖ₑ ∂(gaussianReal 0 1) < ⊤ := hint.2
  have hle : ∫⁻ g : ℝ, ENNReal.ofReal (max 0 (-((1 / 4 : ℝ) * g))) ∂(gaussianReal 0 1)
      ≤ 10 * ∫⁻ g : ℝ, ‖g‖ₑ ∂(gaussianReal 0 1) := by
    rw [← lintegral_const_mul' (10 : ℝ≥0∞) _ (by simp)]
    refine lintegral_mono fun g => ?_
    rw [Real.eNorm_eq_ofReal_abs, show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have habs : -g ≤ |g| := neg_le_abs g
    exact max_le (by positivity) (by linarith [abs_nonneg g])
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (by simp) hfin)

/-- **Upper bound on `CodedSolution.silence.avgExpectedCost`** on `UnifiedWorld` (all `R`). -/
theorem unified_silence_avgExpectedCost_le [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) :
    (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
        (unifiedWorld dep) lookahead c
      ≤ ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate) := by
  unfold CodedSolution.avgExpectedCost
  have hpeq : ∀ p : UnifiedSpace H R,
      (CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead
        = fun _ _ => none :=
    fun p => funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
  simp_rw [hpeq, world_accruedCost_none_eq]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [World.accruedOutputs, longRun]
  set ρ := dep.rate * Real.exp maxClockLogRate
  have hρpos : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
  set C₀ : ℝ≥0∞ := (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    (ENNReal.ofReal ρ * ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
        ∂unifiedMeasure
      + 1)
  have hC₀_lt : C₀ < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast hR)) ?_
    refine ENNReal.sum_lt_top.mpr fun r _ => ENNReal.add_lt_top.mpr ⟨?_, ENNReal.one_lt_top⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_max_neg_devStartTime_lt_top (dep.device r))
  have hmono : ∀ p : UnifiedSpace H R, Monotone fun T =>
      (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T :=
    fun p s t hst => mul_le_mul_right ((unifiedWorld dep p).accruedOutputs_monotone _ hst) _
  refine (longRun_lintegral_le_of_nat _ hmono
    (B := ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate))
    (C := (c.missed : ℝ≥0∞) * (ENNReal.ofReal ρ + C₀))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hC₀_lt.ne⟩)) ?_)
  intro N
  have hT : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) ((N : ℝ) + 1)
        ≤ ENNReal.ofReal ρ * ((N : ℝ≥0∞) + 1)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (ENNReal.ofReal ρ * ENNReal.ofReal
                  (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1) := by
    intro p
    unfold World.accruedOutputs
    rw [← avg_fin_const hR (ENNReal.ofReal ρ * ((N : ℝ≥0∞) + 1)), ← mul_add,
      ← Finset.sum_add_distrib]
    refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
    rw [← speakerSampleCount_eq_tsum, ← ENNReal.ofReal_natCast]
    have hb := (speakerSampleCount_bounds dep p r hT).2
    have hnn1 : 0 ≤ ρ * ((N : ℝ) + 1) := by positivity
    have hnn2 : 0 ≤ ρ * max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) :=
      mul_nonneg hρpos.le (le_max_left 0 _)
    have hrew : Real.exp maxClockLogRate * dep.rate
          * (((N : ℝ) + 1) + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1
        = ρ * ((N : ℝ) + 1)
          + (ρ * max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) + 1) := by
      simp only [ρ]; ring
    rw [hrew] at hb
    refine (ENNReal.ofReal_le_ofReal hb).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add hnn1 (by linarith), ENNReal.ofReal_add hnn2 zero_le_one,
      ENNReal.ofReal_mul hρpos.le, ENNReal.ofReal_mul hρpos.le,
      ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have h1 : ∫⁻ p, (c.missed : ℝ≥0∞)
        * (unifiedWorld dep p).accruedOutputs (fun _ _ => 1) ((N : ℝ) + 1) ∂unifiedMeasure
      ≤ (c.missed : ℝ≥0∞) * (ENNReal.ofReal ρ * ((N : ℝ≥0∞) + 1) + C₀) := by
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine mul_le_mul_right ?_ _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    refine add_le_add le_rfl ?_
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))]
    refine mul_le_mul_right ?_ _
    have hm_r : ∀ r : Fin R, Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ρ * ENNReal.ofReal
          (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1 := fun r => by
      have hg : Measurable fun p : UnifiedSpace H R =>
          p.2 (DynCoord.devStartG (dep.device r)) :=
        (measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp measurable_snd
      exact (measurable_const.mul (ENNReal.measurable_ofReal.comp
        (measurable_const.max (measurable_const.mul hg).neg))).add measurable_const
    rw [lintegral_finsetSum _ fun r _ => hm_r r]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
  refine h1.trans (le_of_eq ?_)
  rw [show (c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate = (c.missed : ℝ) * ρ by
    simp only [ρ, mul_assoc],
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  ring

/-- **Anti-vacuity of `UnifiedOptimalWithin`:** `CodedSolution.silence` has strictly finite
`avgExpectedCost` (`< ⊤`) on `UnifiedWorld`. -/
theorem unified_silence_avgExpectedCost_lt_top [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) :
    (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
        (unifiedWorld dep) lookahead c < ⊤ :=
  lt_of_le_of_lt (unified_silence_avgExpectedCost_le dep lookahead c) ENNReal.ofReal_lt_top

/-- **Lower bound on `CodedSolution.silence.leastExpectedCost`** on `UnifiedWorld` (`0 < R`),
holding simultaneously under both `expectedCost` and `avgExpectedCost`. -/
theorem unified_silence_leastExpectedCost_ge [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (hR : 0 < R) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost unifiedMeasure
          (unifiedWorld dep) lookahead c := by
  set ρ := dep.rate * Real.exp (-maxClockLogRate)
  have hρpos : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT_pos : ∀ n, 0 < T n := fun n => by positivity
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let M_p : UnifiedSpace H R → ℝ := fun p =>
    Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
      fun r => max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))
  have hM_nn : ∀ p, 0 ≤ M_p p := fun p =>
    (le_max_left 0 _).trans (Finset.le_sup'
      (f := fun r => max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r)))
      (Finset.mem_univ ⟨0, hR⟩))
  let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    ENNReal.ofReal ((c.missed : ℝ) * ((ρ * (T n - M_p p) - 1) / T n))
  have hobs_bdd : ∀ n p, obs n p ≤ ENNReal.ofReal ((c.missed : ℝ) * ρ) := fun n p => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c.missed.coe_nonneg)
    rw [div_le_iff₀ (hT_pos n)]
    nlinarith [hM_nn p, hρpos]
  have hpath : ∀ᵐ p ∂unifiedMeasure, ∀ n, obs n p
      ≤ (unifiedWorld dep p).accruedCost
          ((CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead)
          c (T n) / ENNReal.ofReal (T n) + 0 := by
    refine Eventually.of_forall fun p n => ?_
    rw [add_zero]
    have hpeq : (CodedSolution.silence : CodedSolution H R Unit).plays
        (unifiedWorld dep p) lookahead = fun _ _ => none :=
      funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
    rw [hpeq, world_accruedCost_none_eq]
    have hacc : ENNReal.ofReal (ρ * (T n - M_p p) - 1)
        ≤ (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) (T n) := by
      unfold World.accruedOutputs
      rw [← avg_fin_const hR (ENNReal.ofReal (ρ * (T n - M_p p) - 1))]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      rw [← speakerSampleCount_eq_tsum, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := (speakerSampleCount_bounds dep p r (hT_pos n)).1
      have hsup : max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ M_p p :=
        Finset.le_sup' (f := fun r => max 0 (PathSample.devStartTime (extractDyn p.2)
          (dep.device r))) (Finset.mem_univ r)
      have : ρ * (T n - M_p p) ≤ Real.exp (-maxClockLogRate) * dep.rate
          * (T n - max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))) := by
        simp only [ρ]; nlinarith
      linarith
    dsimp only [obs]
    rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_div_of_pos (hT_pos n), mul_div_assoc]
    exact mul_le_mul_right (ENNReal.div_le_div_right hacc _) _
  have hobs_meas : ∀ n, Measurable (obs n) := by
    intro n
    have hMm : Measurable M_p := by
      let f_r : Fin R → UnifiedSpace H R → ℝ := fun r p =>
        max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))
      have hfm : ∀ r, Measurable (f_r r) := fun r =>
        measurable_const.max (measurable_const.mul
          ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp measurable_snd))
      have hfold_eq : ∀ p, M_p p = Finset.univ.fold max 0 (fun r => f_r r p) := by
        intro p
        have hge : ∀ (s : Finset (Fin R)) (r : Fin R), r ∈ s →
            f_r r p ≤ s.fold max 0 (fun j => f_r j p) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro r hr; exact absurd hr (Finset.notMem_empty r)
          | insert a s ha ih =>
            intro r hr
            rw [Finset.fold_insert ha]
            rcases Finset.mem_insert.mp hr with rfl | hrs
            · exact le_max_left _ _
            · exact (ih r hrs).trans (le_max_right _ _)
        have hle : ∀ s : Finset (Fin R),
            s.fold max 0 (fun j => f_r j p) ≤ M_p p := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp only [Finset.fold_empty]; exact hM_nn p
          | insert a s ha ih =>
            rw [Finset.fold_insert ha]
            exact max_le (Finset.le_sup' (f := fun j => f_r j p) (Finset.mem_univ a)) ih
        exact le_antisymm (Finset.sup'_le _ _ fun r hr => hge Finset.univ r hr) (hle Finset.univ)
      have hfold_m : ∀ s : Finset (Fin R),
          Measurable fun p : UnifiedSpace H R => s.fold max 0 (fun j => f_r j p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.fold_empty]; exact measurable_const
        | insert a s ha ih =>
          have hstep : (fun p : UnifiedSpace H R =>
              (insert a s).fold max 0 (fun j => f_r j p))
              = fun p => max (f_r a p) (s.fold max 0 (fun j => f_r j p)) :=
            funext fun _ => Finset.fold_insert ha
          rw [hstep]
          exact (hfm a).max ih
      rw [show M_p = fun p => Finset.univ.fold max 0 (fun j => f_r j p) from funext hfold_eq]
      exact hfold_m Finset.univ
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul
      (((measurable_const.mul (measurable_const.sub hMm)).sub measurable_const).div_const _))
  have hlim_pt : ∀ p, Tendsto (fun n => obs n p) atTop
      (𝓝 (ENNReal.ofReal ((c.missed : ℝ) * ρ))) := by
    intro p
    have h1 := (tendsto_ofReal_mul_shift (c.missed : ℝ) ρ (-(ρ * M_p p + 1))).comp hT_top
    refine h1.congr fun n => ?_
    dsimp only [obs, Function.comp_apply]
    congr 2
    field_simp [(hT_pos n).ne']; ring
  have hfatou : ENNReal.ofReal ((c.missed : ℝ) * ρ)
      ≤ liminf (fun n => ∫⁻ p, obs n p ∂unifiedMeasure) atTop := by
    calc ENNReal.ofReal ((c.missed : ℝ) * ρ)
        = ∫⁻ _p : UnifiedSpace H R, ENNReal.ofReal ((c.missed : ℝ) * ρ) ∂unifiedMeasure := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ p, liminf (fun n => obs n p) atTop ∂unifiedMeasure := by
          refine lintegral_congr fun p => (hlim_pt p).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ p, obs n p ∂unifiedMeasure) atTop :=
          lintegral_liminf_le hobs_meas
  have hls := (CodedSolution.silence : CodedSolution H R Unit).limsup_lintegral_le_leastExpectedCost
    (P := unifiedMeasure) (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
    hT_top ENNReal.ofReal_ne_top hobs_bdd hpath
  rw [limsup_const, add_zero] at hls
  have hgoal : (c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate) = (c.missed : ℝ) * ρ := by
    simp only [ρ, mul_assoc]
  rw [hgoal]
  exact hfatou.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hls)

/-- **`CodedSolution.silence` belongs to `UnifiedCompared` unconditionally** (for any `u : ℝ`,
proving the comparison class of `UnifiedOptimalWithin` is non-empty with finite cost). -/
theorem unified_silence_unifiedCompared [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) :
    UnifiedCompared dep lookahead c u Unit CodedSolution.silence := by
  have hpeq : ∀ p : UnifiedSpace H R,
      (CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead
        = fun _ _ => none :=
    fun p => funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
  have hmAcc : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost
        ((CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead)
        c T := by
    intro T
    simp_rw [hpeq, world_accruedCost_none_eq]
    unfold World.accruedOutputs
    refine measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_))
    have htsum : (fun p : UnifiedSpace H R =>
          ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0)
        = fun p => ⨆ N : ℕ, ∑ k ∈ Finset.range N,
            if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0 :=
      funext fun _ => ENNReal.tsum_eq_iSup_nat
    rw [htsum]
    refine Measurable.iSup fun N => Finset.measurable_sum _ fun k _ => ?_
    have hlt : MeasurableSet {p : UnifiedSpace H R |
        PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k < T} :=
      measurableSet_lt (measurable_outAt dep r k) measurable_const
    exact measurable_const.ite hlt measurable_const
  have hmCost : Measurable fun p : UnifiedSpace H R =>
      (CodedSolution.silence : CodedSolution H R Unit).cost (unifiedWorld dep p) lookahead c := by
    have heq : (fun p : UnifiedSpace H R =>
          (CodedSolution.silence : CodedSolution H R Unit).cost (unifiedWorld dep p) lookahead c)
        = fun p => limsup (fun n : ℕ => (unifiedWorld dep p).accruedCost
            ((CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead)
            c (n : ℝ) / ENNReal.ofReal (n : ℝ)) atTop := by
      funext p
      exact longRun_eq_nat ((unifiedWorld dep p).accruedCost_monotone _ c)
    rw [heq]
    exact Measurable.limsup fun n => (hmAcc (n : ℝ)).div_const _
  exact
    { measurableCost := hmCost
      measurableAccrued := hmAcc
      withinStep := Eventually.of_forall fun p r k x y hx => by
        rw [hpeq p] at hx; cases hx
      withinBudget := Eventually.of_forall fun p n i j t => by
        simp [(silence_states_inv (unifiedWorld dep p) lookahead n).2]
      carriesFrames := fun _ _ _ _ _ hm => by cases hm }

end SilenceAndCounts

/-! ## 2. Irreducible receiver hardware xrun floor on `UnifiedWorld` -/

section ReceiverXruns

/-- Pathwise receiver hardware xrun trigger: if speaker `r`'s device callback jitter on block `b`
reaches `exp maxClockLogRate * (speakerLead r + j / rate)`, then sample `b * B + j` leaves at or
before block `b` is handled by the host. -/
theorem unified_outAt_le_asked_of_cbJitter [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (r : Fin R) (b j : ℕ)
    (hjit : Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate)
      ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) b
          (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b)) :
    ((unifiedWorld dep p).speaker r).out (b * dep.devBlockSize (some (dep.device r)) + j)
      ≤ ((unifiedWorld dep p).speaker r).asked b := by
  change PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
      (b * dep.devBlockSize (some (dep.device r)) + j)
    ≤ handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r))
        (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b)
  have hout := outAt_sub_requestAt_le (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep r b j
  have hfm : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) b
            (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b)
      ≤ PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b := by
    unfold PathSample.speakerPrePause
    exact le_fifoMax (fun b' =>
      let req := PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
      req + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep
        (some (dep.device r)) b' req) b
  have hha : PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b
      ≤ handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r))
          (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b) := by
    unfold PathSample.hostPaused
    exact le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _
  linarith

/-- Any `CodedSolution` (with no comparison, routing, step, or budget assumptions) must output
`none` at sample `b * B + j` (`j < B`) whenever the receiver callback jitter hits the xrun
threshold. -/
theorem unified_plays_none_of_cbJitter [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (r : Fin R) (b j : ℕ) (hj : j < dep.devBlockSize (some (dep.device r)))
    (hjit : Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate)
      ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) b
          (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b)) :
    τ.plays (unifiedWorld dep p) lookahead r (b * dep.devBlockSize (some (dep.device r)) + j)
      = none := by
  set B := dep.devBlockSize (some (dep.device r))
  have hmem : b * B + j ∈ ((unifiedWorld dep p).speaker r).block b := by
    unfold PlaybackDevice.block
    rw [List.mem_range'_1]
    change b * B ≤ b * B + j ∧ b * B + j < b * B + ((b + 1) * B - b * B)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact τ.plays_eq_none_of_out_le (unifiedWorld dep p) lookahead hmem
    (unified_outAt_le_asked_of_cbJitter dep p r b j hjit)

/-- Deterministic lower envelope on the callback-jitter scale factor at OS macro field `xi`
and standard-Normal regime parameter `g`. -/
def rxCbScaleLo (xi g : ℝ) : ℝ :=
  (1 / 10000) * Real.exp ((1 / 2) * xi + (2 / 5) * g - 1)

theorem rxCbScaleLo_pos (xi g : ℝ) : 0 < rxCbScaleLo xi g :=
  mul_pos (by norm_num) (Real.exp_pos _)

/-- Lower bound on the single-sample hardware xrun probability given OS macro field `xi` and
latency threshold `thr`, integrating over the regime scale parameter `g ~ N(0, 1)` and the
independent `Exp(1)` callback jitter draw. -/
def rxSampleMissProbAt (xi thr : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (Real.exp (-(thr / rxCbScaleLo xi g))) ∂(gaussianReal 0 1)

theorem measurable_rxSampleMissProbAt (thr : ℝ) :
    Measurable fun xi : ℝ => rxSampleMissProbAt xi thr := by
  have hjoint : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-(thr / rxCbScaleLo q.1 q.2))) := by
    unfold rxCbScaleLo
    have hcont : Continuous fun q : ℝ × ℝ =>
        Real.exp (-(thr / ((1 / 10000) * Real.exp ((1 / 2) * q.1 + (2 / 5) * q.2 - 1)))) := by
      refine Real.continuous_exp.comp (Continuous.neg (continuous_const.div ?_ ?_))
      · exact continuous_const.mul (Real.continuous_exp.comp
          (((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd)).sub continuous_const))
      · intro q; exact (mul_pos (by norm_num) (Real.exp_pos _)).ne'
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  exact Measurable.lintegral_prod_right' hjoint

theorem rxSampleMissProbAt_pos (xi thr : ℝ) : 0 < rxSampleMissProbAt xi thr := by
  unfold rxSampleMissProbAt
  set c₀ : ℝ := Real.exp (-(max 0 thr / rxCbScaleLo xi (-1)))
  have hc₀ : 0 < c₀ := Real.exp_pos _
  have hle : ∀ g ∈ Set.Icc (-1 : ℝ) 1,
      ENNReal.ofReal c₀ ≤ ENNReal.ofReal (Real.exp (-(thr / rxCbScaleLo xi g))) := by
    intro g hg
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsc : rxCbScaleLo xi (-1) ≤ rxCbScaleLo xi g := by
      unfold rxCbScaleLo
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hg.1])) (by norm_num)
    have h1 : thr / rxCbScaleLo xi g ≤ max 0 thr / rxCbScaleLo xi g :=
      div_le_div_of_nonneg_right (le_max_right 0 thr) (rxCbScaleLo_pos xi g).le
    have h2 : max 0 thr / rxCbScaleLo xi g ≤ max 0 thr / rxCbScaleLo xi (-1) :=
      div_le_div_of_nonneg_left (le_max_left 0 thr) (rxCbScaleLo_pos xi (-1)) hsc
    linarith
  have hsub : ENNReal.ofReal c₀ * gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)
      ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (-(thr / rxCbScaleLo xi g))) ∂(gaussianReal 0 1) := by
    calc ENNReal.ofReal c₀ * gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)
        = ∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal c₀ ∂(gaussianReal 0 1) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ g in Set.Icc (-1 : ℝ) 1,
            ENNReal.ofReal (Real.exp (-(thr / rxCbScaleLo xi g))) ∂(gaussianReal 0 1) :=
          setLIntegral_mono' measurableSet_Icc hle
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀).ne' gaussianReal_Icc_neg_one_one_pos.ne') hsub

theorem rxSampleMissProbAt_le_one (xi : ℝ) {thr : ℝ} (hthr : 0 ≤ thr) :
    rxSampleMissProbAt xi thr ≤ 1 := by
  calc rxSampleMissProbAt xi thr
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(gaussianReal 0 1) := lintegral_mono fun g => by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
        have hpos : 0 ≤ thr / rxCbScaleLo xi g := div_nonneg hthr (rxCbScaleLo_pos xi g).le
        linarith
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

/-- Conditional-on-macro-fields irreducible receiver-xrun sample miss rate (in samples/s) for
speaker `r` given its host's OS impairment field `xi`. -/
def unifiedRxRateAt (dep : Deployment H R) (r : Fin R) (xi : ℝ) : ℝ≥0∞ :=
  let B := dep.devBlockSize (some (dep.device r))
  ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate) / (B : ℝ))
    * ∑ j ∈ Finset.range B,
        rxSampleMissProbAt xi
          (Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate))

/-- Conditional-on-macro-fields per-speaker receiver-xrun cost floor. -/
def unifiedRxSpeakerFloorAt (dep : Deployment H R) (c : Weights) (r : Fin R) (xi : ℝ) : ℝ≥0∞ :=
  (c.missed : ℝ≥0∞) * unifiedRxRateAt dep r xi

/-- Conditional-on-macro-fields speaker-averaged receiver-xrun cost floor. -/
def unifiedRxXrunFloorAt (dep : Deployment H R) (c : Weights) (xiOs : H → ℝ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, unifiedRxSpeakerFloorAt dep c r (xiOs (dep.host r))

/-- Unconditional per-speaker receiver-xrun cost floor integrated over `hyperMeasure`. -/
def unifiedRxSpeakerFloor (dep : Deployment H R) (c : Weights) (r : Fin R) : ℝ≥0∞ :=
  ∫⁻ θ : HyperSpace H R, unifiedRxSpeakerFloorAt dep c r (θ (.xiHostOs (dep.host r))) ∂hyperMeasure

/-- **Unconditional irreducible receiver hardware xrun floor on `UnifiedWorld`** (averaged over
all speakers and integrated over the hierarchical hyperprior). -/
def unifiedRxXrunFloor (dep : Deployment H R) (c : Weights) : ℝ≥0∞ :=
  ∫⁻ θ : HyperSpace H R, unifiedRxXrunFloorAt dep c (fun h => θ (.xiHostOs h)) ∂hyperMeasure

theorem measurable_unifiedRxRateAt (dep : Deployment H R) (r : Fin R) :
    Measurable (unifiedRxRateAt dep r) :=
  measurable_const.mul (Finset.measurable_sum _ fun _ _ => measurable_rxSampleMissProbAt _)

theorem measurable_unifiedRxSpeakerFloorAt (dep : Deployment H R) (c : Weights) (r : Fin R) :
    Measurable (unifiedRxSpeakerFloorAt dep c r) :=
  measurable_const.mul (measurable_unifiedRxRateAt dep r)

theorem unifiedRxXrunFloor_eq_avg (dep : Deployment H R) (c : Weights) :
    unifiedRxXrunFloor dep c = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, unifiedRxSpeakerFloor dep c r := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedRxXrunFloor, unifiedRxXrunFloorAt]
  unfold unifiedRxXrunFloor unifiedRxXrunFloorAt unifiedRxSpeakerFloor
  dsimp only
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))]
  congr 1
  exact lintegral_finsetSum Finset.univ fun r _ =>
    (measurable_unifiedRxSpeakerFloorAt dep c r).comp
      (measurable_pi_apply (HyperCoord.xiHostOs (dep.host r)))

theorem unifiedRxSpeakerFloorAt_pos (dep : Deployment H R) {c : Weights} (hm : 0 < c.missed)
    (r : Fin R) (xi : ℝ) : 0 < unifiedRxSpeakerFloorAt dep c r xi := by
  unfold unifiedRxSpeakerFloorAt unifiedRxRateAt
  have hB : 0 < dep.devBlockSize (some (dep.device r)) := dep.devBlockSize_pos _
  have hcoeff : 0 < dep.rate * Real.exp (-maxClockLogRate)
      / (dep.devBlockSize (some (dep.device r)) : ℝ) :=
    div_pos (mul_pos dep.rate_pos (Real.exp_pos _)) (by exact_mod_cast hB)
  have hsum : 0 < ∑ j ∈ Finset.range (dep.devBlockSize (some (dep.device r))),
      rxSampleMissProbAt xi
        (Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate)) := by
    have h0 : 0 ∈ Finset.range (dep.devBlockSize (some (dep.device r))) :=
      Finset.mem_range.mpr hB
    exact lt_of_lt_of_le (rxSampleMissProbAt_pos xi
        (Real.exp maxClockLogRate * (dep.speakerLead r + ((0 : ℕ) : ℝ) / dep.rate)))
      (Finset.single_le_sum
        (f := fun j : ℕ => rxSampleMissProbAt xi
          (Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate)))
        (fun _ _ => zero_le) h0)
  exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hm).ne'
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hcoeff).ne' hsum.ne').ne'

theorem unifiedRxXrunFloorAt_pos (dep : Deployment H R) {c : Weights} (hR : 0 < R)
    (hm : 0 < c.missed) (xiOs : H → ℝ) : 0 < unifiedRxXrunFloorAt dep c xiOs := by
  unfold unifiedRxXrunFloorAt
  have h0 : Fin R := ⟨0, hR⟩
  have hsum : 0 < ∑ r : Fin R, unifiedRxSpeakerFloorAt dep c r (xiOs (dep.host r)) :=
    lt_of_lt_of_le (unifiedRxSpeakerFloorAt_pos dep hm h0 (xiOs (dep.host h0)))
      (Finset.single_le_sum (f := fun r => unifiedRxSpeakerFloorAt dep c r (xiOs (dep.host r)))
        (fun _ _ => zero_le) (Finset.mem_univ h0))
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top R)) hsum.ne'

theorem unifiedRxXrunFloor_pos (dep : Deployment H R) {c : Weights} (hR : 0 < R)
    (hm : 0 < c.missed) : 0 < unifiedRxXrunFloor dep c := by
  unfold unifiedRxXrunFloor
  have hpos : ∀ θ : HyperSpace H R,
      unifiedRxXrunFloorAt dep c (fun h => θ (.xiHostOs h)) ≠ 0 :=
    fun θ => (unifiedRxXrunFloorAt_pos dep hR hm _).ne'
  have hmeas : Measurable fun θ : HyperSpace H R =>
      unifiedRxXrunFloorAt dep c (fun h => θ (.xiHostOs h)) :=
    measurable_const.mul (Finset.measurable_sum _ fun r _ =>
      (measurable_unifiedRxSpeakerFloorAt dep c r).comp
        (measurable_pi_apply (HyperCoord.xiHostOs (dep.host r))))
  rw [lintegral_pos_iff_support hmeas]
  have hsupp : Function.support (fun θ : HyperSpace H R =>
      unifiedRxXrunFloorAt dep c (fun h => θ (.xiHostOs h))) = Set.univ := by
    ext θ; simp [Function.mem_support, hpos θ]
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-! ### Independence helper on `NonMacroSpace` and probability of the xrun trigger -/

/-- Event that every speaker's playback device starts at or before `M₀`. -/
def startGoodSet (dep : Deployment H R) (M₀ : ℝ) : Set (UnifiedSpace H R) :=
  {p | ∀ r : Fin R, PathSample.devStartTime (extractDyn p.2) (dep.device r) ≤ M₀}

/-- Same startup cutoff event on `NonMacroSpace H R`. -/
def startGoodRem (dep : Deployment H R) (M₀ : ℝ) : Set (NonMacroSpace H R) :=
  {rem | ∀ r : Fin R, PathSample.devStartTime (extractDyn rem.2) (dep.device r) ≤ M₀}

theorem measurableSet_startGoodSet (dep : Deployment H R) (M₀ : ℝ) :
    MeasurableSet (startGoodSet dep M₀) := by
  have heq : startGoodSet dep M₀ = ⋂ r : Fin R,
      {p : UnifiedSpace H R | (1 / 4 : ℝ) * p.2 (DynCoord.devStartG (dep.device r)) ≤ M₀} := by
    ext p; simp +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior, startGoodSet, PathSample.devStartTime, extractDyn, extractDynCoord]
  rw [heq]
  exact MeasurableSet.iInter fun r => measurableSet_le
    (measurable_const.mul ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp
      measurable_snd)) measurable_const

theorem measurableSet_startGoodRem (dep : Deployment H R) (M₀ : ℝ) :
    MeasurableSet (startGoodRem dep M₀) := by
  have heq : startGoodRem dep M₀ = ⋂ r : Fin R,
      {rem : NonMacroSpace H R | (1 / 4 : ℝ) * rem.2 (DynCoord.devStartG (dep.device r)) ≤ M₀} := by
    ext rem; simp +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior, startGoodRem, PathSample.devStartTime, extractDyn, extractDynCoord]
  rw [heq]
  exact MeasurableSet.iInter fun r => measurableSet_le
    (measurable_const.mul ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp
      measurable_snd)) measurable_const

theorem tendsto_nonMacroMeasure_startGoodRem (dep : Deployment H R) :
    Tendsto (fun M₀ : ℕ => nonMacroMeasure (startGoodRem dep (M₀ : ℝ))) atTop (𝓝 1) := by
  have hmono : Monotone fun M₀ : ℕ => startGoodRem dep (M₀ : ℝ) := fun a b hab rem hrem r =>
    (hrem r).trans (by exact_mod_cast hab)
  have hunion : (⋃ M₀ : ℕ, startGoodRem dep (M₀ : ℝ)) = Set.univ := by
    ext rem
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, startGoodRem, Set.mem_ofPred_eq]
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · exact ⟨0, fun r => Fin.elim0 r⟩
    · set M := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
        fun r => PathSample.devStartTime (extractDyn rem.2) (dep.device r)
      obtain ⟨N, hN⟩ := exists_nat_ge M
      exact ⟨N, fun r => (Finset.le_sup'
        (f := fun r => PathSample.devStartTime (extractDyn rem.2) (dep.device r))
        (Finset.mem_univ r)).trans hN⟩
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := nonMacroMeasure) hmono
  rw [hunion, measure_univ] at hlim
  exact hlim

private def prodSwap23 {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] :
    (α × β) × (γ × δ) ≃ᵐ (β × δ) × (α × γ) where
  toFun p := ((p.1.2, p.2.2), (p.1.1, p.2.1))
  invFun q := ((q.2.1, q.1.1), (q.2.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))

private theorem measurePreserving_prodSwap23 {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) (σ : Measure δ)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving (prodSwap23 (α := α) (β := β) (γ := γ) (δ := δ))
      ((μ.prod ν).prod (ρ.prod σ)) ((ν.prod σ).prod (μ.prod ρ)) := by
  have h1 := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod
    (Measure.measurePreserving_swap (μ := ρ) (ν := σ))
  have h2 := MeasureTheory.measurePreserving_prodAssoc ν μ (σ.prod ρ)
  have h3a := (MeasureTheory.measurePreserving_prodAssoc μ σ ρ).symm
  have h3b := (Measure.measurePreserving_swap (μ := μ) (ν := σ)).prod (MeasurePreserving.id ρ)
  have h3c := MeasureTheory.measurePreserving_prodAssoc σ μ ρ
  have h3 := (MeasurePreserving.id ν).prod (h3c.comp (h3b.comp h3a))
  have h4 := (MeasureTheory.measurePreserving_prodAssoc ν σ (μ.prod ρ)).symm
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  convert hcomp using 1
  funext ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

/-- General coordinate-partition independence lemma on `NonMacroSpace`: if measurable sets `A` and
`B` depend only on complementary coordinate subsets `(¬ P₁, ¬ P₂)` and `(P₁, P₂)`, then
`nonMacroMeasure (A ∩ B) = nonMacroMeasure A * nonMacroMeasure B`. -/
private theorem nonMacroMeasure_inter_indep_pred
    (P₁ : {c : HyperCoord H R // ¬ isMacroCoord c} → Prop)
    (P₂ : DynCoord H R → Prop)
    {A : Set (NonMacroSpace H R)} (hAm : MeasurableSet A)
    (hAinv : ∀ rem rem' : NonMacroSpace H R,
      (∀ c, ¬ P₁ c → rem'.1 c = rem.1 c) → (∀ c, ¬ P₂ c → rem'.2 c = rem.2 c) →
      (rem' ∈ A ↔ rem ∈ A))
    {B : Set (NonMacroSpace H R)} (hBm : MeasurableSet B)
    (hBinv : ∀ rem rem' : NonMacroSpace H R,
      (∀ c, P₁ c → rem'.1 c = rem.1 c) → (∀ c, P₂ c → rem'.2 c = rem.2 c) →
      (rem' ∈ B ↔ rem ∈ B)) :
    nonMacroMeasure (A ∩ B) = nonMacroMeasure A * nonMacroMeasure B := by
  classical
  let e₁ := splitPiEquiv P₁ (fun c : {c : HyperCoord H R // ¬ isMacroCoord c} => c.1.Val)
  let e₂ := splitPiEquiv P₂ (DynCoord.Val (H := H) (R := R))
  have hmp₁ := measurePreserving_splitPiEquiv P₁
    (fun c : {c : HyperCoord H R // ¬ isMacroCoord c} => hyperCoordLaw c.1)
  have hmp₂ := measurePreserving_splitPiEquiv P₂ (dynCoordLaw (H := H) (R := R))
  let hlaw₁ : Measure ((c : {c : {c : HyperCoord H R // ¬ isMacroCoord c} // P₁ c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  let hlaw₁' :
      Measure ((c : {c : {c : HyperCoord H R // ¬ isMacroCoord c} // ¬ P₁ c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  let dlaw₂ : Measure ((c : {c : DynCoord H R // P₂ c}) → c.1.Val) :=
    Measure.infinitePi fun c => dynCoordLaw c.1
  let dlaw₂' : Measure ((c : {c : DynCoord H R // ¬ P₂ c}) → c.1.Val) :=
    Measure.infinitePi fun c => dynCoordLaw c.1
  have _ : IsProbabilityMeasure hlaw₁ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure hlaw₁' :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure dlaw₂ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure dlaw₂' :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let φ : NonMacroSpace H R ≃ᵐ
      ((((c : {c // ¬ P₁ c}) → c.1.1.Val) × ((c : {c // ¬ P₂ c}) → c.1.Val))
        × (((c : {c // P₁ c}) → c.1.1.Val) × ((c : {c // P₂ c}) → c.1.Val))) :=
    (e₁.prodCongr e₂).trans prodSwap23
  have hmp_φ : MeasurePreserving φ nonMacroMeasure
      ((hlaw₁'.prod dlaw₂').prod (hlaw₁.prod dlaw₂)) :=
    (measurePreserving_prodSwap23 hlaw₁ hlaw₁' dlaw₂ dlaw₂').comp (hmp₁.prod hmp₂)
  have hne : Nonempty (NonMacroSpace H R) := by
    by_contra h
    have he : IsEmpty (NonMacroSpace H R) := not_nonempty_iff.mp h
    have h0 : nonMacroMeasure (H := H) (R := R) Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr he, measure_empty]
    rw [measure_univ] at h0; exact one_ne_zero h0
  let rem₀ : NonMacroSpace H R := Classical.arbitrary (NonMacroSpace H R)
  let A' : Set (((c : {c // ¬ P₁ c}) → c.1.1.Val) × ((c : {c // ¬ P₂ c}) → c.1.Val)) :=
    {x | φ.symm (x, (φ rem₀).2) ∈ A}
  let B' : Set (((c : {c // P₁ c}) → c.1.1.Val) × ((c : {c // P₂ c}) → c.1.Val)) :=
    {y | φ.symm ((φ rem₀).1, y) ∈ B}
  have hA'm : MeasurableSet A' :=
    hAm.preimage (φ.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hB'm : MeasurableSet B' :=
    hBm.preimage (φ.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hpreA : φ ⁻¹' (A' ×ˢ Set.univ) = A := by
    ext rem
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A', Set.mem_ofPred_eq]
    refine hAinv rem (φ.symm ((φ rem).1, (φ rem₀).2)) ?_ ?_
    · intro c hc
      change (if h : P₁ c then rem₀.1 c else rem.1 c) = rem.1 c
      exact dite_eq_right hc
    · intro c hc
      change (if h : P₂ c then rem₀.2 c else rem.2 c) = rem.2 c
      exact dite_eq_right hc
  have hpreB : φ ⁻¹' (Set.univ ×ˢ B') = B := by
    ext rem
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, B', Set.mem_ofPred_eq]
    refine hBinv rem (φ.symm ((φ rem₀).1, (φ rem).2)) ?_ ?_
    · intro c hc
      change (if h : P₁ c then rem.1 c else rem₀.1 c) = rem.1 c
      exact dite_eq_left hc
    · intro c hc
      change (if h : P₂ c then rem.2 c else rem₀.2 c) = rem.2 c
      exact dite_eq_left hc
  have hpreAB : φ ⁻¹' (A' ×ˢ B') = A ∩ B := by
    have hAB : A' ×ˢ B' = (A' ×ˢ Set.univ) ∩ (Set.univ ×ˢ B') := by
      rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
    rw [hAB, Set.preimage_inter, hpreA, hpreB]
  rw [← hpreAB, hmp_φ.measure_preimage (hA'm.prod hB'm).nullMeasurableSet, Measure.prod_prod]
  have hA_eq : (hlaw₁'.prod dlaw₂') A' = nonMacroMeasure A := by
    rw [← hpreA, hmp_φ.measure_preimage (hA'm.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one]
  have hB_eq : (hlaw₁.prod dlaw₂) B' = nonMacroMeasure B := by
    rw [← hpreB, hmp_φ.measure_preimage (MeasurableSet.univ.prod hB'm).nullMeasurableSet,
      Measure.prod_prod, measure_univ, one_mul]
  rw [hA_eq, hB_eq]

/-- Two-coordinate independence lemma on `NonMacroSpace`: if a measurable set `A` is invariant
under changing a single non-macro hyper-coordinate `c₁` and a single dynamic coordinate `c₂`,
then `A` is independent of `(rem.1 c₁, rem.2 c₂)`. -/
private theorem nonMacroMeasure_inter_indep_two
    (c₁ : {c : HyperCoord H R // ¬ isMacroCoord c}) (c₂ : DynCoord H R)
    {A : Set (NonMacroSpace H R)} (hAm : MeasurableSet A)
    (hAinv : ∀ rem rem' : NonMacroSpace H R,
      (∀ c, c ≠ c₁ → rem'.1 c = rem.1 c) → (∀ c, c ≠ c₂ → rem'.2 c = rem.2 c) →
      (rem' ∈ A ↔ rem ∈ A))
    {B : Set (c₁.1.Val × c₂.Val)} (hBm : MeasurableSet B) :
    nonMacroMeasure (A ∩ {rem | (rem.1 c₁, rem.2 c₂) ∈ B})
      = nonMacroMeasure A * ((hyperCoordLaw c₁.1).prod (dynCoordLaw c₂)) B := by
  let Bfull : Set (NonMacroSpace H R) := {rem | (rem.1 c₁, rem.2 c₂) ∈ B}
  have hBfm : MeasurableSet Bfull :=
    hBm.preimage (((measurable_pi_apply c₁).comp measurable_fst).prodMk
      ((measurable_pi_apply c₂).comp measurable_snd))
  have hind := nonMacroMeasure_inter_indep_pred (fun c => c = c₁) (fun c => c = c₂) hAm hAinv
    hBfm (fun rem rem' h1 h2 => by
      simp only [Bfull, Set.mem_ofPred_eq, h1 c₁ rfl, h2 c₂ rfl])
  rw [hind]
  congr 1
  have hev : MeasurePreserving (fun rem : NonMacroSpace H R => (rem.1 c₁, rem.2 c₂))
      nonMacroMeasure ((hyperCoordLaw c₁.1).prod (dynCoordLaw c₂)) :=
    (measurePreserving_eval_infinitePi
      (fun c : {c : HyperCoord H R // ¬ isMacroCoord c} => hyperCoordLaw c.1) c₁).prod
      (measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) c₂)
  exact hev.measure_preimage hBm.nullMeasurableSet

private theorem measurable_hostRegime_comp {α : Type*} [MeasurableSpace α]
    {θ : α → HyperSpace H R} (hθ : Measurable θ) (h : H)
    {t : α → Time} (ht : Measurable t) :
    Measurable fun a => PathSample.hostRegime (extractHyper (θ a)) h (t a) := by
  unfold PathSample.hostRegime regimeIdx PathSample.hostSwRate PathSample.logNorm
  have hsw : Measurable fun a => θ a (.swHostCells h) :=
    (measurable_pi_apply (HyperCoord.swHostCells h)).comp hθ
  have hrate : Measurable fun a =>
      Real.exp (Real.log (1 / 300) + 1 * θ a (.swHostRateG h)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.swHostRateG h)).comp hθ)))
  exact Int.measurable_floor.comp
    (measurable_pausedPath_uncurry.comp (hsw.prodMk (hrate.mul ht)))

/-- Measurable sufficient event for a receiver hardware xrun at block `b`, offset `j` of
speaker `r`, using the deterministic lower envelope `rxCbScaleLo`. -/
def rxSuffEvent (dep : Deployment H R) (r : Fin R) (b j : ℕ) : Set (UnifiedSpace H R) :=
  {p | let x := some (dep.device r)
       let h := dep.host r
       let m := PathSample.hostRegime (extractHyper p.1) h
         (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b)
       let thr := Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate)
       thr ≤ rxCbScaleLo (p.1 (.xiHostOs h)) (p.1 (.devRegimeParam x 0 m))
         * max 0 (p.2 (.devCbExp x b))}

theorem measurableSet_rxSuffEvent (dep : Deployment H R) (r : Fin R) (b j : ℕ) :
    MeasurableSet (rxSuffEvent dep r b j) := by
  set x := some (dep.device r)
  set h := dep.host r
  set thr := Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate)
  have hM : Measurable fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) h
        (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b) :=
    measurable_hostRegime_comp measurable_fst h (measurable_requestAt dep r b)
  have hunion : rxSuffEvent dep r b j = ⋃ m : ℤ,
      ({p : UnifiedSpace H R | PathSample.hostRegime (extractHyper p.1) h
          (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b) = m}
        ∩ {p : UnifiedSpace H R |
          thr ≤ rxCbScaleLo (p.1 (.xiHostOs h)) (p.1 (.devRegimeParam x 0 m))
            * max 0 (p.2 (.devCbExp x b))}) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, rxSuffEvent, Set.mem_ofPred_eq, x, h, thr]
    constructor
    · intro hp; exact ⟨_, rfl, hp⟩
    · rintro ⟨m, rfl, hp⟩; exact hp
  rw [hunion]
  refine MeasurableSet.iUnion fun m => (hM (measurableSet_singleton m)).inter ?_
  have hxi : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h)).comp measurable_fst
  have hg : Measurable fun p : UnifiedSpace H R => p.1 (.devRegimeParam x 0 m) :=
    (measurable_pi_apply (HyperCoord.devRegimeParam x 0 m)).comp measurable_fst
  have he : Measurable fun p : UnifiedSpace H R => p.2 (.devCbExp x b) :=
    (measurable_pi_apply (DynCoord.devCbExp x b)).comp measurable_snd
  have hrhs : Measurable fun p : UnifiedSpace H R =>
      rxCbScaleLo (p.1 (.xiHostOs h)) (p.1 (.devRegimeParam x 0 m))
        * max 0 (p.2 (.devCbExp x b)) := by
    unfold rxCbScaleLo
    exact (measurable_const.mul (Real.continuous_exp.measurable.comp
      (((measurable_const.mul hxi).add (measurable_const.mul hg)).sub measurable_const))).mul
      (measurable_const.max he)
  exact measurableSet_le measurable_const hrhs

theorem cbJitter_ge_of_mem_rxSuffEvent (dep : Deployment H R) {p : UnifiedSpace H R}
    {r : Fin R} {b j : ℕ} (hp : p ∈ rxSuffEvent dep r b j) :
    Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate)
      ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) b
          (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b) := by
  have hhost : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  unfold PathSample.devCbJitter
  dsimp only
  rw [hhost]
  set x := some (dep.device r)
  set h := dep.host r
  set t := PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
  set m := PathSample.hostRegime (extractHyper p.1) h t
  have hvol_pos : 0 < sigmoid (-1 / 2 + 1 / 2 * extractHyper p.1 (.devRegimeParam x 1 m)) :=
    sigmoid_pos _
  have hvol_lt : sigmoid (-1 / 2 + 1 / 2 * extractHyper p.1 (.devRegimeParam x 1 m)) < 1 :=
    sigmoid_lt_one _
  have htanh : -1 ≤ Real.tanh (PathSample.devGP (extractHyper p.1) x 0 t) :=
    (abs_le.mp (Streaming.abs_tanh_le_one _)).1
  have hexp_ge : Real.exp (-1)
      ≤ Real.exp (sigmoid (-1 / 2 + 1 / 2 * extractHyper p.1 (.devRegimeParam x 1 m))
          * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 t)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsc_eq : rxCbScaleLo (p.1 (.xiHostOs h)) (p.1 (.devRegimeParam x 0 m))
      = PathSample.logNorm (Real.log (1 / 10000) + 1 / 2 * PathSample.xiOs (extractHyper p.1) h)
          (2 / 5) (extractHyper p.1 (.devRegimeParam x 0 m)) * Real.exp (-1) := by
    unfold rxCbScaleLo PathSample.logNorm PathSample.xiOs
    change (1 / 10000) * Real.exp (1 / 2 * p.1 (.xiHostOs h)
        + 2 / 5 * p.1 (.devRegimeParam x 0 m) - 1)
      = Real.exp (Real.log (1 / 10000) + 1 / 2 * p.1 (.xiHostOs h)
        + 2 / 5 * p.1 (.devRegimeParam x 0 m)) * Real.exp (-1)
    rw [← Real.exp_add, show Real.log (1 / 10000) + 1 / 2 * p.1 (.xiHostOs h)
        + 2 / 5 * p.1 (.devRegimeParam x 0 m) + -1
      = Real.log (1 / 10000) + (1 / 2 * p.1 (.xiHostOs h)
        + 2 / 5 * p.1 (.devRegimeParam x 0 m) - 1) by ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  have hscale_le : rxCbScaleLo (p.1 (.xiHostOs h)) (p.1 (.devRegimeParam x 0 m))
      ≤ PathSample.logNorm (Real.log (1 / 10000) + 1 / 2 * PathSample.xiOs (extractHyper p.1) h)
          (2 / 5) (extractHyper p.1 (.devRegimeParam x 0 m))
        * Real.exp (sigmoid (-1 / 2 + 1 / 2 * extractHyper p.1 (.devRegimeParam x 1 m))
            * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 t)) := by
    rw [hsc_eq]
    exact mul_le_mul_of_nonneg_left hexp_ge (PathSample.logNorm_pos _ _ _).le
  exact hp.trans (mul_le_mul_of_nonneg_right hscale_le (le_max_left 0 _))

private theorem devLogRateAt_eq_of_eq_clock_coords {θ₁ θ₂ : HyperSpace H R} {ω₁ ω₂ : DynSpace H R}
    (dep : Deployment H R) (x : Option (Fin R))
    (h1 : θ₁ (.devHostCouplingG x) = θ₂ (.devHostCouplingG x))
    (h2 : θ₁ (.hostSkewScaleG (PathSample.devHost dep x))
      = θ₂ (.hostSkewScaleG (PathSample.devHost dep x)))
    (h3 : ∀ k, θ₁ (.hostWanderAmpG (PathSample.devHost dep x) k)
      = θ₂ (.hostWanderAmpG (PathSample.devHost dep x) k))
    (h4 : ∀ k, θ₁ (.hostWanderTimeG (PathSample.devHost dep x) k)
      = θ₂ (.hostWanderTimeG (PathSample.devHost dep x) k))
    (h5 : θ₁ (.devSkewScaleG x) = θ₂ (.devSkewScaleG x))
    (h6 : ∀ k, θ₁ (.devWanderAmpG x k) = θ₂ (.devWanderAmpG x k))
    (h7 : ∀ k, θ₁ (.devWanderTimeG x k) = θ₂ (.devWanderTimeG x k))
    (h8 : ω₁ (.hostLogRateG (PathSample.devHost dep x))
      = ω₂ (.hostLogRateG (PathSample.devHost dep x)))
    (h9 : ∀ k, ω₁ (.hostWanderGP (PathSample.devHost dep x) k)
      = ω₂ (.hostWanderGP (PathSample.devHost dep x) k))
    (h10 : ω₁ (.devLogRateG x) = ω₂ (.devLogRateG x))
    (h11 : ∀ k, ω₁ (.devWanderGP x k) = ω₂ (.devWanderGP x k)) :
    PathSample.devLogRateAt (extractHyper θ₁) (extractDyn ω₁) dep x
      = PathSample.devLogRateAt (extractHyper θ₂) (extractDyn ω₂) dep x := by
  funext t
  unfold PathSample.devLogRateAt PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
    PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.hostWanderTime
    PathSample.devSkewScale PathSample.devWanderAmp PathSample.devWanderTime
  have heH : ∀ c, extractHyper θ₁ c = extractHyperCoord c (θ₁ c) := fun _ => rfl
  have heD : ∀ c, extractDyn ω₁ c = extractDynCoord c (ω₁ c) := fun _ => rfl
  simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- Exact conditional-on-macro-fields probability lower bound for `startGoodRem ∩ rxSuffEvent`. -/
theorem nonMacroMeasure_startGood_inter_rxSuffEvent [DecidableEq H] (dep : Deployment H R)
    (mc : MacroSpace H R) (M₀ : ℝ) (r : Fin R) (b j : ℕ) :
    nonMacroMeasure (startGoodRem dep M₀)
        * rxSampleMissProbAt (mc ⟨.xiHostOs (dep.host r), trivial⟩)
            (Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate))
      ≤ nonMacroMeasure (startGoodRem dep M₀ ∩
          {rem | combineMacro mc rem ∈ rxSuffEvent dep r b j}) := by
  set x := some (dep.device r)
  set h := dep.host r
  set xi := mc ⟨.xiHostOs h, trivial⟩
  set thr := Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate)
  have hthr_nn : 0 ≤ thr :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (dep.speakerLead_pos r).le
      (div_nonneg (Nat.cast_nonneg j) dep.rate_pos.le))
  let M_host : NonMacroSpace H R → ℤ := fun rem =>
    PathSample.hostRegime (extractHyper (combineMacro mc rem).1) h
      (PathSample.requestAt (extractHyper (combineMacro mc rem).1)
        (extractDyn (combineMacro mc rem).2) dep r b)
  have hcomb_m : Measurable (combineMacro mc) :=
    splitUnified.symm.measurable.comp (measurable_const.prodMk measurable_id)
  have hMm : Measurable M_host :=
    measurable_hostRegime_comp (measurable_fst.comp hcomb_m) h
      ((measurable_requestAt dep r b).comp hcomb_m)
  -- Partition the event by the active host regime `m : ℤ`.
  let E_m : ℤ → Set (NonMacroSpace H R) := fun m =>
    (startGoodRem dep M₀ ∩ {rem | M_host rem = m}) ∩
      {rem | thr ≤ rxCbScaleLo xi
        (rem.1 ⟨.devRegimeParam x 0 m, by simp [isMacroCoord]⟩) * max 0 (rem.2 (.devCbExp x b))}
  have hxi_eq : ∀ rem : NonMacroSpace H R, (combineMacro mc rem).1 (.xiHostOs h) = xi := by
    intro rem
    change (if h' : isMacroCoord (HyperCoord.xiHostOs h) then mc ⟨.xiHostOs h, h'⟩
      else rem.1 ⟨.xiHostOs h, h'⟩) = xi
    exact dite_eq_left trivial
  have hgp_eq : ∀ (m : ℤ) (rem : NonMacroSpace H R),
      (combineMacro mc rem).1 (.devRegimeParam x 0 m)
        = rem.1 ⟨.devRegimeParam x 0 m, by simp [isMacroCoord]⟩ := by
    intro m rem
    change (if h' : isMacroCoord (HyperCoord.devRegimeParam x 0 m) then
      mc ⟨.devRegimeParam x 0 m, h'⟩ else rem.1 ⟨.devRegimeParam x 0 m, h'⟩) = _
    exact dite_eq_right (by simp [isMacroCoord])
  have hEq : startGoodRem dep M₀ ∩ {rem | combineMacro mc rem ∈ rxSuffEvent dep r b j}
      = ⋃ m : ℤ, E_m m := by
    ext rem
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, E_m, rxSuffEvent]
    constructor
    · rintro ⟨hsg, hrx⟩
      refine ⟨M_host rem, ⟨hsg, rfl⟩, ?_⟩
      change thr ≤ rxCbScaleLo ((combineMacro mc rem).1 (.xiHostOs h))
        ((combineMacro mc rem).1 (.devRegimeParam x 0 (M_host rem)))
        * max 0 (rem.2 (.devCbExp x b)) at hrx
      rw [hxi_eq rem, hgp_eq (M_host rem) rem] at hrx
      exact hrx
    · rintro ⟨m, ⟨hsg, hm⟩, hrx⟩
      refine ⟨hsg, ?_⟩
      change thr ≤ rxCbScaleLo ((combineMacro mc rem).1 (.xiHostOs h))
        ((combineMacro mc rem).1 (.devRegimeParam x 0 (M_host rem)))
        * max 0 (rem.2 (.devCbExp x b))
      rw [hxi_eq rem, hm, hgp_eq m rem]
      exact hrx
  have hdisj : Pairwise fun m₁ m₂ => Disjoint (E_m m₁) (E_m m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    rintro rem ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
    exact hne (h1.symm.trans h2)
  have hEm_meas : ∀ m : ℤ, MeasurableSet (E_m m) := by
    intro m
    refine ((measurableSet_startGoodRem dep M₀).inter (hMm (measurableSet_singleton m))).inter ?_
    have hg : Measurable fun rem : NonMacroSpace H R =>
        rem.1 ⟨.devRegimeParam x 0 m, by simp [isMacroCoord]⟩ :=
      (measurable_pi_apply _).comp measurable_fst
    have he : Measurable fun rem : NonMacroSpace H R => rem.2 (.devCbExp x b) :=
      (measurable_pi_apply (DynCoord.devCbExp x b)).comp measurable_snd
    unfold rxCbScaleLo
    exact measurableSet_le measurable_const
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
        ((measurable_const.add (measurable_const.mul hg)).sub measurable_const))).mul
        (measurable_const.max he))
  rw [hEq, measure_iUnion hdisj hEm_meas]
  -- Evaluate each `nonMacroMeasure (E_m m)` using `nonMacroMeasure_inter_indep_two`.
  have hterm : ∀ m : ℤ,
      nonMacroMeasure (startGoodRem dep M₀ ∩ {rem | M_host rem = m}) * rxSampleMissProbAt xi thr
        ≤ nonMacroMeasure (E_m m) := by
    intro m
    let c₁ : {c : HyperCoord H R // ¬ isMacroCoord c} :=
      ⟨.devRegimeParam x 0 m, by simp [isMacroCoord]⟩
    let c₂ : DynCoord H R := .devCbExp x b
    let B_set : Set (ℝ × ℝ) := {q | thr ≤ rxCbScaleLo xi q.1 * max 0 q.2}
    have hBm : MeasurableSet B_set := by
      dsimp only [B_set]
      unfold rxCbScaleLo
      exact measurableSet_le measurable_const
        ((measurable_const.mul (Real.continuous_exp.measurable.comp
          ((measurable_const.add (measurable_const.mul measurable_fst)).sub
            measurable_const))).mul (measurable_const.max measurable_snd))
    have hAinv : ∀ rem rem' : NonMacroSpace H R,
        (∀ c, c ≠ c₁ → rem'.1 c = rem.1 c) → (∀ c, c ≠ c₂ → rem'.2 c = rem.2 c) →
        (rem' ∈ startGoodRem dep M₀ ∩ {rem | M_host rem = m}
          ↔ rem ∈ startGoodRem dep M₀ ∩ {rem | M_host rem = m}) := by
      intro rem rem' h1eq h2eq
      have hH_ne : ∀ (c : HyperCoord H R), c ≠ .devRegimeParam x 0 m →
          (combineMacro mc rem').1 c = (combineMacro mc rem).1 c := by
        intro c hc
        by_cases hmc : isMacroCoord c
        · rw [combineMacro_fst_of_macro mc rem' hmc, combineMacro_fst_of_macro mc rem hmc]
        · rw [combineMacro_fst_of_not_macro mc rem' hmc, combineMacro_fst_of_not_macro mc rem hmc]
          exact h1eq ⟨c, hmc⟩ (fun heq => hc (congrArg Subtype.val heq))
      have hD_ne : ∀ (c : DynCoord H R), c ≠ .devCbExp x b →
          (combineMacro mc rem').2 c = (combineMacro mc rem).2 c := h2eq
      have hlr : PathSample.devLogRateAt (extractHyper (combineMacro mc rem').1)
            (extractDyn (combineMacro mc rem').2) dep x
          = PathSample.devLogRateAt (extractHyper (combineMacro mc rem).1)
            (extractDyn (combineMacro mc rem).2) dep x :=
        devLogRateAt_eq_of_eq_clock_coords dep x
          (hH_ne _ (by simp)) (hH_ne _ (by simp)) (fun _ => hH_ne _ (by simp))
          (fun _ => hH_ne _ (by simp)) (hH_ne _ (by simp)) (fun _ => hH_ne _ (by simp))
          (fun _ => hH_ne _ (by simp)) (hD_ne _ (by simp)) (fun _ => hD_ne _ (by simp))
          (hD_ne _ (by simp)) (fun _ => hD_ne _ (by simp))
      have hst : ∀ d : Fin R, PathSample.devStartTime (extractDyn rem'.2) d
          = PathSample.devStartTime (extractDyn rem.2) d := fun d => by
        unfold PathSample.devStartTime
        change (1 / 4 : ℝ) * rem'.2 (.devStartG d) = (1 / 4 : ℝ) * rem.2 (.devStartG d)
        rw [h2eq (.devStartG d) (by simp)]
      have hreq : PathSample.requestAt (extractHyper (combineMacro mc rem').1)
            (extractDyn (combineMacro mc rem').2) dep r b
          = PathSample.requestAt (extractHyper (combineMacro mc rem).1)
            (extractDyn (combineMacro mc rem).2) dep r b := by
        unfold PathSample.requestAt PathSample.devTimeOf
        rw [hlr, combineMacro_snd, combineMacro_snd, hst (dep.device r)]
      have hM_eq : M_host rem' = M_host rem := by
        dsimp only [M_host]
        unfold PathSample.hostRegime regimeIdx PathSample.hostSwRate PathSample.logNorm
        rw [hreq]
        have hs1 := hH_ne (.swHostCells h) (by simp)
        have hs2 := hH_ne (.swHostRateG h) (by simp)
        simp only [extractHyper, extractHyperCoord, id_eq, hs1, hs2]
      have hsg_iff : rem' ∈ startGoodRem dep M₀ ↔ rem ∈ startGoodRem dep M₀ := by
        simp only [startGoodRem, Set.mem_ofPred_eq, hst]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hsg_iff, hM_eq]
    have hprod := nonMacroMeasure_inter_indep_two c₁ c₂
      (A := startGoodRem dep M₀ ∩ {rem | M_host rem = m})
      ((measurableSet_startGoodRem dep M₀).inter (hMm (measurableSet_singleton m)))
      hAinv hBm
    change _ ≤ nonMacroMeasure
      ((startGoodRem dep M₀ ∩ {rem | M_host rem = m}) ∩ {rem | (rem.1 c₁, rem.2 c₂) ∈ B_set})
    rw [hprod]
    refine mul_le_mul_right ?_ _
    change rxSampleMissProbAt xi thr ≤ ((gaussianReal 0 1).prod unitExp) B_set
    rw [Measure.prod_apply hBm]
    unfold rxSampleMissProbAt
    refine lintegral_mono fun g => ?_
    have hsub : Set.Ici (thr / rxCbScaleLo xi g) ⊆ Prod.mk g ⁻¹' B_set := by
      intro e he
      simp only [Set.mem_preimage, B_set, Set.mem_ofPred_eq]
      have hge : thr / rxCbScaleLo xi g ≤ e := he
      have he0 : 0 ≤ e := (div_nonneg hthr_nn (rxCbScaleLo_pos xi g).le).trans hge
      rw [max_eq_right he0]
      exact (div_le_iff₀' (rxCbScaleLo_pos xi g)).mp hge
    exact (unitExp_Ici_ge (div_nonneg hthr_nn (rxCbScaleLo_pos xi g).le)).trans
      (measure_mono hsub)
  have hpart : ∑' m : ℤ, nonMacroMeasure (startGoodRem dep M₀ ∩ {rem | M_host rem = m})
      = nonMacroMeasure (startGoodRem dep M₀) := by
    have hdisjA : Pairwise fun m₁ m₂ : ℤ =>
        Disjoint (startGoodRem dep M₀ ∩ {rem | M_host rem = m₁})
          (startGoodRem dep M₀ ∩ {rem | M_host rem = m₂}) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_left]
      rintro rem ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    rw [← measure_iUnion hdisjA fun m =>
      (measurableSet_startGoodRem dep M₀).inter (hMm (measurableSet_singleton m))]
    congr 1
    ext rem
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨M_host rem, h, rfl⟩⟩
  calc nonMacroMeasure (startGoodRem dep M₀) * rxSampleMissProbAt xi thr
      = (∑' m : ℤ, nonMacroMeasure (startGoodRem dep M₀ ∩ {rem | M_host rem = m}))
          * rxSampleMissProbAt xi thr := by rw [hpart]
    _ = ∑' m : ℤ, nonMacroMeasure (startGoodRem dep M₀ ∩ {rem | M_host rem = m})
          * rxSampleMissProbAt xi thr := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' m : ℤ, nonMacroMeasure (E_m m) := tsum_le_tsum hterm

/-! ### Composable per-speaker horizon observable and receiver-xrun lower bounds -/

/-- Number of complete playback blocks of speaker `r` guaranteed to leave before `T n`
on `startGoodSet dep M₀`. -/
def rxBlockCount (dep : Deployment H R) (M₀ : ℝ) (T : ℕ → ℝ) (n : ℕ) (r : Fin R) : ℕ :=
  ⌊max 0 (T n - M₀ - 1) * (dep.rate * Real.exp (-maxClockLogRate))⌋₊
    / dep.devBlockSize (some (dep.device r))

/-- Per-speaker horizon observable for irreducible receiver hardware xruns at any horizon
sequence `T`. -/
def rxSpeakerObs (dep : Deployment H R) (c : Weights) (M₀ : ℝ) (T : ℕ → ℝ)
    (r : Fin R) (n : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (startGoodSet dep M₀).indicator
    (fun p => (c.missed : ℝ≥0∞)
      * (∑ b ∈ Finset.range (rxBlockCount dep M₀ T n r),
          ∑ j ∈ Finset.range (dep.devBlockSize (some (dep.device r))),
            (rxSuffEvent dep r b j).indicator (fun _ => (1 : ℝ≥0∞)) p)
      / ENNReal.ofReal (T n)) p

theorem measurable_rxSpeakerObs (dep : Deployment H R) (c : Weights) (M₀ : ℝ) (T : ℕ → ℝ)
    (r : Fin R) (n : ℕ) : Measurable (rxSpeakerObs dep c M₀ T r n) := by
  refine Measurable.indicator ?_ (measurableSet_startGoodSet dep M₀)
  refine (measurable_const.mul (Finset.measurable_sum _ fun b _ =>
    Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (measurableSet_rxSuffEvent dep r b j))).div_const _

theorem rxSpeakerObs_le_bound (dep : Deployment H R) (c : Weights) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {T : ℕ → ℝ} (hTpos : ∀ n, 0 < T n) (r : Fin R) (n : ℕ) (p : UnifiedSpace H R) :
    rxSpeakerObs dep c M₀ T r n p
      ≤ (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)) := by
  unfold rxSpeakerObs
  by_cases hp : p ∈ startGoodSet dep M₀
  · rw [Set.indicator_of_mem hp]
    set ρ := dep.rate * Real.exp (-maxClockLogRate)
    have hρ : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
    set B := dep.devBlockSize (some (dep.device r))
    have hsum : ∑ b ∈ Finset.range (rxBlockCount dep M₀ T n r),
          ∑ j ∈ Finset.range B, (rxSuffEvent dep r b j).indicator (fun _ => (1 : ℝ≥0∞)) p
        ≤ (rxBlockCount dep M₀ T n r * B : ℕ) := by
      have h1 : ∑ b ∈ Finset.range (rxBlockCount dep M₀ T n r),
            ∑ j ∈ Finset.range B, (rxSuffEvent dep r b j).indicator (fun _ => (1 : ℝ≥0∞)) p
          ≤ ∑ _b ∈ Finset.range (rxBlockCount dep M₀ T n r), ∑ _j ∈ Finset.range B, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Set.indicator_le_self' (fun _ _ => zero_le) _
      refine h1.trans (le_of_eq ?_)
      simp [Nat.cast_mul]
    have hcnt : ((rxBlockCount dep M₀ T n r * B : ℕ) : ℝ≥0∞)
        ≤ ENNReal.ofReal ρ * ENNReal.ofReal (T n) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hρ.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : rxBlockCount dep M₀ T n r * B ≤ ⌊max 0 (T n - M₀ - 1) * ρ⌋₊ :=
        Nat.div_mul_le_self _ B
      have h2 : ((rxBlockCount dep M₀ T n r * B : ℕ) : ℝ) ≤ max 0 (T n - M₀ - 1) * ρ :=
        (by exact_mod_cast h1 : ((rxBlockCount dep M₀ T n r * B : ℕ) : ℝ)
          ≤ (⌊max 0 (T n - M₀ - 1) * ρ⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have h3 : max 0 (T n - M₀ - 1) ≤ T n := max_le (hTpos n).le (by linarith)
      nlinarith
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hTpos n)).ne' ENNReal.ofReal_ne_top]
    have hm1 := mul_le_mul_right hsum (c.missed : ℝ≥0∞)
    have hm2 := mul_le_mul_right hcnt (c.missed : ℝ≥0∞)
    exact (hm1.trans hm2).trans (le_of_eq (by ring))
  · rw [Set.indicator_of_notMem hp]; exact zero_le

/-- Pathwise per-speaker bound: `rxSpeakerObs` is at most speaker `r`'s missed-sample cost
accrued before `T n`, divided by `T n`, for EVERY `CodedSolution` `τ` and EVERY outcome `p`. -/
theorem rxSpeakerObs_le_speaker_missed [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (M₀ : ℝ) (T : ℕ → ℝ) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (r : Fin R) (n : ℕ) (p : UnifiedSpace H R) :
    rxSpeakerObs dep c M₀ T r n p
      ≤ (c.missed : ℝ≥0∞)
        * (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T n
            then (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
        / ENNReal.ofReal (T n) := by
  unfold rxSpeakerObs
  by_cases hp : p ∈ startGoodSet dep M₀
  · rw [Set.indicator_of_mem hp]
    refine ENNReal.div_le_div_right (mul_le_mul_right ?_ _) _
    set B := dep.devBlockSize (some (dep.device r))
    have hB : 0 < B := dep.devBlockSize_pos _
    set N := rxBlockCount dep M₀ T n r
    set ρ := dep.rate * Real.exp (-maxClockLogRate)
    have hρ : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
    -- Re-index `(b, j) ∈ range N × range B` to `k = b * B + j ∈ range (N * B)`.
    have hsum_eq : ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range B,
          (rxSuffEvent dep r b j).indicator (fun _ => (1 : ℝ≥0∞)) p
        = ∑ k ∈ Finset.range (N * B),
          (rxSuffEvent dep r (k / B) (k % B)).indicator (fun _ => (1 : ℝ≥0∞)) p := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun q => q.1 * B + q.2) (fun k => (k / B, k % B))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨b, j⟩ hq
        simp only [Finset.mem_product, Finset.mem_range] at hq ⊢
        nlinarith
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_product] at hk ⊢
        exact ⟨(Nat.div_lt_iff_lt_mul hB).mpr hk, Nat.mod_lt k hB⟩
      · rintro ⟨b, j⟩ hq
        simp only [Finset.mem_product, Finset.mem_range] at hq
        ext
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hq.2, Nat.zero_add]
        · dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq.2]
      · intro k _; exact Nat.div_add_mod' k B
      · rintro ⟨b, j⟩ hq
        simp only [Finset.mem_product, Finset.mem_range] at hq
        have hd : (b * B + j) / B = b := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hq.2, Nat.zero_add]
        have hm : (b * B + j) % B = j := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq.2]
        rw [hd, hm]
    rw [hsum_eq]
    have hout_lt : ∀ k ∈ Finset.range (N * B), ((unifiedWorld dep p).speaker r).out k < T n := by
      intro k hk
      have hk_lt : k < N * B := Finset.mem_range.mp hk
      have hNB_le : N * B ≤ ⌊max 0 (T n - M₀ - 1) * ρ⌋₊ := Nat.div_mul_le_self _ B
      have hk_fl : (k : ℝ) < max 0 (T n - M₀ - 1) * ρ :=
        (by exact_mod_cast (lt_of_lt_of_le hk_lt hNB_le) : (k : ℝ)
          < (⌊max 0 (T n - M₀ - 1) * ρ⌋₊ : ℝ)).trans_le (Nat.floor_le (by positivity))
      have hmax_pos : 0 < max 0 (T n - M₀ - 1) := by
        by_contra hle; push Not at hle
        have : max 0 (T n - M₀ - 1) * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hρ.le
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hmax_eq : max 0 (T n - M₀ - 1) = T n - M₀ - 1 := by
        rcases le_total 0 (T n - M₀ - 1) with h0 | h0
        · exact max_eq_right h0
        · rw [max_eq_left h0] at hmax_pos; exact absurd hmax_pos (lt_irrefl 0)
      rw [hmax_eq] at hk_fl
      have hub := (outAt_sub_bounds (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r k).2
      have hmul : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1 : Real.exp maxClockLogRate * ((k : ℝ) / dep.rate) < T n - M₀ - 1 := by
        have hk' := mul_lt_mul_of_pos_left hk_fl
          (div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos)
        have hrhs : Real.exp maxClockLogRate / dep.rate * ((T n - M₀ - 1) * ρ) = T n - M₀ - 1 := by
          simp only [ρ]; field_simp [dep.rate_pos.ne']
          linear_combination (T n - M₀ - 1) * hmul
        have hlhs : Real.exp maxClockLogRate / dep.rate * (k : ℝ)
            = Real.exp maxClockLogRate * ((k : ℝ) / dep.rate) := by ring
        linarith
      have hstart : PathSample.devStartTime (extractDyn p.2) (dep.device r) ≤ M₀ := hp r
      change PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k < T n
      linarith
    calc ∑ k ∈ Finset.range (N * B),
            (rxSuffEvent dep r (k / B) (k % B)).indicator (fun _ => (1 : ℝ≥0∞)) p
        ≤ ∑ k ∈ Finset.range (N * B),
            if ((unifiedWorld dep p).speaker r).out k < T n
            then (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0 := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [ite_eq_left (hout_lt k hk)]
          by_cases hmem : p ∈ rxSuffEvent dep r (k / B) (k % B)
          · rw [Set.indicator_of_mem hmem]
            have hnone := unified_plays_none_of_cbJitter dep p τ lookahead r (k / B) (k % B)
              (Nat.mod_lt k hB) (cbJitter_ge_of_mem_rxSuffEvent dep hmem)
            rw [Nat.div_add_mod' k B] at hnone
            unfold missedAt; rw [hnone]; simp
          · rw [Set.indicator_of_notMem hmem]; exact zero_le
      _ ≤ _ := sum_le_tsum _
  · rw [Set.indicator_of_notMem hp]; exact zero_le

private theorem tendsto_floor_div_nat {ρ M₀ : ℝ} {B : ℕ} (hρ : 0 < ρ) (hB : 0 < B)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n : ℕ =>
        ((⌊max 0 (T n - M₀ - 1) * ρ⌋₊ / B : ℕ) : ℝ≥0∞) / ENNReal.ofReal (T n))
      atTop (𝓝 (ENNReal.ofReal (ρ / (B : ℝ)))) := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hreal : Tendsto (fun n : ℕ => ((⌊max 0 (T n - M₀ - 1) * ρ⌋₊ / B : ℕ) : ℝ) / T n)
      atTop (𝓝 (ρ / (B : ℝ))) := by
    have hlo : Tendsto (fun n : ℕ =>
        (((T n - M₀ - 1) * ρ - 1) / (B : ℝ) - 1) / T n) atTop (𝓝 (ρ / (B : ℝ))) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          (((T n - M₀ - 1) * ρ - 1) / (B : ℝ) - 1) / T n
            = ρ / (B : ℝ) + (-(M₀ + 1) * ρ - 1 - (B : ℝ)) / ((B : ℝ) * T n) := by
        filter_upwards [hT.eventually_gt_atTop 0] with n hn
        field_simp [hBR.ne', hn.ne']; ring
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have h1 : Tendsto (fun n : ℕ => (-(M₀ + 1) * ρ - 1 - (B : ℝ)) / ((B : ℝ) * T n))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hBR hT)
      simpa using (tendsto_const_nhds (x := ρ / (B : ℝ))).add h1
    have hhi : Tendsto (fun n : ℕ => ((T n - M₀ - 1) * ρ / (B : ℝ)) / T n)
        atTop (𝓝 (ρ / (B : ℝ))) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          ((T n - M₀ - 1) * ρ / (B : ℝ)) / T n
            = ρ / (B : ℝ) + (-(M₀ + 1) * ρ) / ((B : ℝ) * T n) := by
        filter_upwards [hT.eventually_gt_atTop 0] with n hn
        field_simp [hBR.ne', hn.ne']; ring
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have h1 : Tendsto (fun n : ℕ => (-(M₀ + 1) * ρ) / ((B : ℝ) * T n)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hBR hT)
      simpa using (tendsto_const_nhds (x := ρ / (B : ℝ))).add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hT.eventually_gt_atTop (max 0 (M₀ + 1))] with n hn
      have hTpos : 0 < T n := (le_max_left _ _).trans_lt hn
      have hTm : 0 ≤ T n - M₀ - 1 := by linarith [(le_max_right _ _).trans_lt hn]
      refine div_le_div_of_nonneg_right ?_ hTpos.le
      have hfl : (T n - M₀ - 1) * ρ - 1 < (⌊max 0 (T n - M₀ - 1) * ρ⌋₊ : ℝ) := by
        rw [max_eq_right hTm]; exact Nat.sub_one_lt_floor _
      have hdiv : (⌊max 0 (T n - M₀ - 1) * ρ⌋₊ : ℝ) - (B : ℝ)
          ≤ ((⌊max 0 (T n - M₀ - 1) * ρ⌋₊ / B : ℕ) : ℝ) * (B : ℝ) := by
        have hlt : ⌊max 0 (T n - M₀ - 1) * ρ⌋₊
            < (⌊max 0 (T n - M₀ - 1) * ρ⌋₊ / B) * B + B := Nat.lt_div_mul_add hB
        have hltR : (⌊max 0 (T n - M₀ - 1) * ρ⌋₊ : ℝ)
            < ((⌊max 0 (T n - M₀ - 1) * ρ⌋₊ / B : ℕ) : ℝ) * (B : ℝ) + (B : ℝ) := by
          exact_mod_cast hlt
        linarith
      have h1 : ((T n - M₀ - 1) * ρ - 1) / (B : ℝ) - 1
          = ((T n - M₀ - 1) * ρ - 1 - (B : ℝ)) / (B : ℝ) := by field_simp [hBR.ne']
      rw [h1, div_le_iff₀ hBR]; linarith
    · filter_upwards [hT.eventually_gt_atTop (max 0 (M₀ + 1))] with n hn
      have hTpos : 0 < T n := (le_max_left _ _).trans_lt hn
      have hTm : 0 ≤ T n - M₀ - 1 := by linarith [(le_max_right _ _).trans_lt hn]
      refine div_le_div_of_nonneg_right ?_ hTpos.le
      rw [le_div_iff₀ hBR]
      have h1 : ((⌊max 0 (T n - M₀ - 1) * ρ⌋₊ / B : ℕ) : ℝ) * (B : ℝ)
          ≤ (⌊max 0 (T n - M₀ - 1) * ρ⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self _ B
      have h2 : (⌊max 0 (T n - M₀ - 1) * ρ⌋₊ : ℝ) ≤ (T n - M₀ - 1) * ρ := by
        rw [max_eq_right hTm]; exact Nat.floor_le (by positivity)
      linarith
  refine ((ENNReal.continuous_ofReal.tendsto _).comp hreal).congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast]

/-- Conditional-on-macro-fields liminf lower bound for `rxSpeakerObs` at any horizon `T`. -/
theorem rxSpeakerObs_liminf_ge_cond [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (mc : MacroSpace H R) (M₀ : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hTpos : ∀ n, 0 < T n) (r : Fin R) :
    nonMacroMeasure (startGoodRem dep M₀)
        * unifiedRxSpeakerFloorAt dep c r (mc ⟨.xiHostOs (dep.host r), trivial⟩)
      ≤ liminf (fun n => ∫⁻ rem, rxSpeakerObs dep c M₀ T r n (combineMacro mc rem)
          ∂nonMacroMeasure) atTop := by
  set B := dep.devBlockSize (some (dep.device r))
  set xi := mc ⟨.xiHostOs (dep.host r), trivial⟩
  set S_r : ℝ≥0∞ := ∑ j ∈ Finset.range B,
    rxSampleMissProbAt xi (Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate))
  have hS_ne_top : S_r ≠ ⊤ := ENNReal.sum_ne_top.mpr fun j _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (rxSampleMissProbAt_le_one xi
      (mul_nonneg (Real.exp_pos _).le (add_nonneg (dep.speakerLead_pos r).le
        (div_nonneg (Nat.cast_nonneg j) dep.rate_pos.le))))
  have hstep : ∀ n,
      ((rxBlockCount dep M₀ T n r : ℝ≥0∞) / ENNReal.ofReal (T n))
        * (nonMacroMeasure (startGoodRem dep M₀) * ((c.missed : ℝ≥0∞) * S_r))
      ≤ ∫⁻ rem, rxSpeakerObs dep c M₀ T r n (combineMacro mc rem) ∂nonMacroMeasure := by
    intro n
    have hcomb_m : Measurable (combineMacro mc) :=
      splitUnified.symm.measurable.comp (measurable_const.prodMk measurable_id)
    let Ebj (b j : ℕ) : Set (NonMacroSpace H R) :=
      startGoodRem dep M₀ ∩ (combineMacro mc ⁻¹' rxSuffEvent dep r b j)
    have hEbj_m : ∀ b j, MeasurableSet (Ebj b j) := fun b j =>
      (measurableSet_startGoodRem dep M₀).inter
        ((measurableSet_rxSuffEvent dep r b j).preimage hcomb_m)
    have hind_m : ∀ b j, Measurable fun rem : NonMacroSpace H R =>
        (Ebj b j).indicator (fun _ => (1 : ℝ≥0∞)) rem := fun b j =>
      measurable_const.indicator (hEbj_m b j)
    have hrew : (fun rem : NonMacroSpace H R => rxSpeakerObs dep c M₀ T r n (combineMacro mc rem))
        = fun rem => ((c.missed : ℝ≥0∞) * (ENNReal.ofReal (T n))⁻¹)
          * ∑ b ∈ Finset.range (rxBlockCount dep M₀ T n r), ∑ j ∈ Finset.range B,
              (Ebj b j).indicator (fun _ => (1 : ℝ≥0∞)) rem := by
      funext rem
      unfold rxSpeakerObs
      by_cases hs : rem ∈ startGoodRem dep M₀
      · have hs' : combineMacro mc rem ∈ startGoodSet dep M₀ := hs
        rw [Set.indicator_of_mem hs', div_eq_mul_inv]
        have hsum : ∑ b ∈ Finset.range (rxBlockCount dep M₀ T n r), ∑ j ∈ Finset.range B,
              (rxSuffEvent dep r b j).indicator (fun _ => (1 : ℝ≥0∞)) (combineMacro mc rem)
            = ∑ b ∈ Finset.range (rxBlockCount dep M₀ T n r), ∑ j ∈ Finset.range B,
              (Ebj b j).indicator (fun _ => (1 : ℝ≥0∞)) rem := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hrx : combineMacro mc rem ∈ rxSuffEvent dep r b j
          · have hmem : rem ∈ Ebj b j := ⟨hs, hrx⟩
            rw [Set.indicator_of_mem hrx, Set.indicator_of_mem hmem]
          · have hnot : rem ∉ Ebj b j := fun h => hrx h.2
            rw [Set.indicator_of_notMem hrx, Set.indicator_of_notMem hnot]
        rw [hsum]; ring
      · have hs' : combineMacro mc rem ∉ startGoodSet dep M₀ := hs
        rw [Set.indicator_of_notMem hs']
        have hzero : ∑ b ∈ Finset.range (rxBlockCount dep M₀ T n r), ∑ j ∈ Finset.range B,
            (Ebj b j).indicator (fun _ => (1 : ℝ≥0∞)) rem = 0 :=
          Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ =>
            Set.indicator_of_notMem (fun h : rem ∈ Ebj b j => hs h.1) _
        rw [hzero, mul_zero]
    rw [hrew, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hTpos n)).ne')),
      lintegral_finsetSum _ fun b _ => Finset.measurable_sum _ fun j _ => hind_m b j]
    have hge_sum : (rxBlockCount dep M₀ T n r : ℝ≥0∞)
          * (nonMacroMeasure (startGoodRem dep M₀) * S_r)
        ≤ ∑ b ∈ Finset.range (rxBlockCount dep M₀ T n r),
            ∫⁻ rem, ∑ j ∈ Finset.range B,
              (Ebj b j).indicator (fun _ => (1 : ℝ≥0∞)) rem ∂nonMacroMeasure := by
      have hterm_b : ∀ b, nonMacroMeasure (startGoodRem dep M₀) * S_r
          ≤ ∫⁻ rem, ∑ j ∈ Finset.range B,
              (Ebj b j).indicator (fun _ => (1 : ℝ≥0∞)) rem ∂nonMacroMeasure := by
        intro b
        rw [lintegral_finsetSum _ fun j _ => hind_m b j, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [lintegral_indicator_const (hEbj_m b j), one_mul]
        exact nonMacroMeasure_startGood_inter_rxSuffEvent dep mc M₀ r b j
      calc (rxBlockCount dep M₀ T n r : ℝ≥0∞) * (nonMacroMeasure (startGoodRem dep M₀) * S_r)
          = ∑ _b ∈ Finset.range (rxBlockCount dep M₀ T n r),
              (nonMacroMeasure (startGoodRem dep M₀) * S_r) := by simp
        _ ≤ _ := Finset.sum_le_sum fun b _ => hterm_b b
    calc ((rxBlockCount dep M₀ T n r : ℝ≥0∞) / ENNReal.ofReal (T n))
            * (nonMacroMeasure (startGoodRem dep M₀) * ((c.missed : ℝ≥0∞) * S_r))
        = ((c.missed : ℝ≥0∞) * (ENNReal.ofReal (T n))⁻¹)
            * ((rxBlockCount dep M₀ T n r : ℝ≥0∞)
                * (nonMacroMeasure (startGoodRem dep M₀) * S_r)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_right hge_sum _
  have hlim := ENNReal.Tendsto.mul_const
    (tendsto_floor_div_nat (M₀ := M₀) (mul_pos dep.rate_pos (Real.exp_pos (-maxClockLogRate)))
      (dep.devBlockSize_pos (some (dep.device r))) hT)
    (b := nonMacroMeasure (startGoodRem dep M₀) * ((c.missed : ℝ≥0∞) * S_r))
    (Or.inr (ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hS_ne_top)))
  have hlim_eq : ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate) / (B : ℝ))
        * (nonMacroMeasure (startGoodRem dep M₀) * ((c.missed : ℝ≥0∞) * S_r))
      = nonMacroMeasure (startGoodRem dep M₀) * unifiedRxSpeakerFloorAt dep c r xi := by
    unfold unifiedRxSpeakerFloorAt unifiedRxRateAt; ring
  rw [hlim_eq] at hlim
  exact hlim.liminf_eq.symm.le.trans (liminf_le_liminf (Eventually.of_forall hstep))

/-- Unconditional liminf lower bound for `rxSpeakerObs` at any horizon sequence `T`. -/
theorem rxSpeakerObs_liminf_ge [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (M₀ : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hTpos : ∀ n, 0 < T n) (r : Fin R) :
    nonMacroMeasure (startGoodRem dep M₀) * unifiedRxSpeakerFloor dep c r
      ≤ liminf (fun n => ∫⁻ p, rxSpeakerObs dep c M₀ T r n p ∂unifiedMeasure) atTop := by
  have hfl_eq : unifiedRxSpeakerFloor dep c r
      = ∫⁻ mc : MacroSpace H R,
          unifiedRxSpeakerFloorAt dep c r (mc ⟨.xiHostOs (dep.host r), trivial⟩) ∂macroMeasure := by
    unfold unifiedRxSpeakerFloor
    have hmp : MeasurePreserving (fun θ : HyperSpace H R => θ (.xiHostOs (dep.host r)))
        hyperMeasure (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi hyperCoordLaw (.xiHostOs (dep.host r))
    have hmp' : MeasurePreserving
        (fun mc : MacroSpace H R => mc ⟨.xiHostOs (dep.host r), trivial⟩)
        macroMeasure (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi
        (fun c : {c : HyperCoord H R // isMacroCoord c} => hyperCoordLaw c.1)
        ⟨.xiHostOs (dep.host r), trivial⟩
    have h1 : ∫⁻ θ : HyperSpace H R,
          unifiedRxSpeakerFloorAt dep c r (θ (.xiHostOs (dep.host r))) ∂hyperMeasure
        = ∫⁻ x : ℝ, unifiedRxSpeakerFloorAt dep c r x ∂(gaussianReal 0 1) :=
      hmp.lintegral_comp (measurable_unifiedRxSpeakerFloorAt dep c r)
    have h2 : ∫⁻ mc : MacroSpace H R,
          unifiedRxSpeakerFloorAt dep c r (mc ⟨.xiHostOs (dep.host r), trivial⟩) ∂macroMeasure
        = ∫⁻ x : ℝ, unifiedRxSpeakerFloorAt dep c r x ∂(gaussianReal 0 1) :=
      hmp'.lintegral_comp (measurable_unifiedRxSpeakerFloorAt dep c r)
    exact h1.trans h2.symm
  have hint_eq : ∀ n, ∫⁻ p, rxSpeakerObs dep c M₀ T r n p ∂unifiedMeasure
      = ∫⁻ mc : MacroSpace H R, ∫⁻ rem : NonMacroSpace H R,
          rxSpeakerObs dep c M₀ T r n (combineMacro mc rem) ∂nonMacroMeasure ∂macroMeasure := by
    intro n
    have hmp_s := measurePreserving_splitUnified_symm (H := H) (R := R)
    rw [← hmp_s.lintegral_comp (measurable_rxSpeakerObs dep c M₀ T r n)]
    exact MeasureTheory.lintegral_prod _
      ((measurable_rxSpeakerObs dep c M₀ T r n).comp splitUnified.symm.measurable).aemeasurable
  simp_rw [hint_eq]
  rw [hfl_eq, ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine (lintegral_mono fun mc => rxSpeakerObs_liminf_ge_cond dep c mc M₀ hT hTpos r).trans ?_
  exact lintegral_liminf_le fun n =>
    Measurable.lintegral_prod_right
      ((measurable_rxSpeakerObs dep c M₀ T r n).comp splitUnified.symm.measurable)

/-- **Conditional-on-macro-fields receiver hardware xrun lower bound on `UnifiedWorld`:**
for EVERY macro field assignment `mc : MacroSpace H R` and EVERY `CodedSolution H R Msg` `τ`
(no `UnifiedCompared`, `CarriesFramesOn`, `WithinStep`, or `WithinBudget` required),
`unifiedRxXrunFloorAt dep c xiOs ≤ τ.leastExpectedCost nonMacroMeasure ...`. -/
theorem unified_rxXrun_lower_bound_cond [DecidableEq H] (dep : Deployment H R)
    (mc : MacroSpace H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) :
    unifiedRxXrunFloorAt dep c (fun h => mc ⟨.xiHostOs h, trivial⟩)
      ≤ τ.leastExpectedCost nonMacroMeasure (fun rem => unifiedWorld dep (combineMacro mc rem))
          lookahead c := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedRxXrunFloorAt]
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hTpos : ∀ n, 0 < T n := fun n => by positivity
  have hM₀_bound : ∀ M₀ : ℕ,
      nonMacroMeasure (startGoodRem dep (M₀ : ℝ))
          * unifiedRxXrunFloorAt dep c (fun h => mc ⟨.xiHostOs h, trivial⟩)
        ≤ τ.leastExpectedCost nonMacroMeasure (fun rem => unifiedWorld dep (combineMacro mc rem))
            lookahead c := by
    intro M₀
    let obs : ℕ → NonMacroSpace H R → ℝ≥0∞ := fun n rem =>
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n (combineMacro mc rem)
    have hbdd : ∀ n rem, obs n rem
        ≤ (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)) := by
      intro n rem
      dsimp only [obs]
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n (combineMacro mc rem)
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
              ((c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate))) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              rxSpeakerObs_le_bound dep c (Nat.cast_nonneg M₀) hTpos r n _) _
        _ = _ := avg_fin_const hR _
    have hpath : ∀ᵐ rem ∂nonMacroMeasure, ∀ n, obs n rem
        ≤ ((c.missed : ℝ≥0∞) * (unifiedWorld dep (combineMacro mc rem)).accruedOutputs
            (fun r k => (missedAt (τ.plays (unifiedWorld dep (combineMacro mc rem)) lookahead r) k
              : ℝ≥0∞)) (T n)) / ENNReal.ofReal (T n) := by
      refine Eventually.of_forall fun rem n => ?_
      dsimp only [obs]
      unfold World.accruedOutputs
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n (combineMacro mc rem)
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ((c.missed : ℝ≥0∞) * (∑' k : ℕ,
              if ((unifiedWorld dep (combineMacro mc rem)).speaker r).out k < T n
              then (missedAt (τ.plays (unifiedWorld dep (combineMacro mc rem)) lookahead r) k
                : ℝ≥0∞) else 0) / ENNReal.ofReal (T n)) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              rxSpeakerObs_le_speaker_missed dep c (M₀ : ℝ) T τ lookahead r n _) _
        _ = (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k : ℕ,
              if ((unifiedWorld dep (combineMacro mc rem)).speaker r).out k < T n
              then (missedAt (τ.plays (unifiedWorld dep (combineMacro mc rem)) lookahead r) k
                : ℝ≥0∞) else 0) / ENNReal.ofReal (T n) := by
            simp_rw [div_eq_mul_inv, mul_assoc]
            rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hcomb_m : Measurable (combineMacro mc) :=
      splitUnified.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have hliminf : nonMacroMeasure (startGoodRem dep (M₀ : ℝ))
          * unifiedRxXrunFloorAt dep c (fun h => mc ⟨.xiHostOs h, trivial⟩)
        ≤ liminf (fun n => ∫⁻ rem, obs n rem ∂nonMacroMeasure) atTop := by
      have hint_obs : ∀ n, ∫⁻ rem, obs n rem ∂nonMacroMeasure
          = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ∫⁻ rem, rxSpeakerObs dep c (M₀ : ℝ) T r n (combineMacro mc rem) ∂nonMacroMeasure := by
        intro n
        dsimp only [obs]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
          lintegral_finsetSum (f := fun r rem =>
            rxSpeakerObs dep c (M₀ : ℝ) T r n (combineMacro mc rem)) _ fun r _ =>
            (measurable_rxSpeakerObs dep c (M₀ : ℝ) T r n).comp hcomb_m]
      simp_rw [hint_obs]
      unfold unifiedRxXrunFloorAt
      rw [← mul_assoc, mul_comm (nonMacroMeasure _), mul_assoc, Finset.mul_sum]
      exact (mul_le_mul_right ((Finset.sum_le_sum fun r _ =>
        rxSpeakerObs_liminf_ge_cond dep c mc (M₀ : ℝ) hT hTpos r).trans
        (sum_liminf_le Finset.univ _)) _).trans (mul_liminf_le _ _)
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := nonMacroMeasure)
      (world := fun rem => unifiedWorld dep (combineMacro mc rem)) (lookahead := lookahead) (c := c)
      hT (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hbdd
      (fun _ _ => by unfold World.accruedCost; exact le_add_right le_add_self) hpath
    exact hliminf.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)
  have hfl_ne_top : unifiedRxXrunFloorAt dep c (fun h => mc ⟨.xiHostOs h, trivial⟩) ≠ ⊤ := by
    unfold unifiedRxXrunFloorAt unifiedRxSpeakerFloorAt unifiedRxRateAt
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
      (ENNReal.sum_ne_top.mpr fun r _ => ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun j _ =>
          ne_top_of_le_ne_top ENNReal.one_ne_top (rxSampleMissProbAt_le_one _
            (mul_nonneg (Real.exp_pos _).le (add_nonneg (dep.speakerLead_pos r).le
              (div_nonneg (Nat.cast_nonneg j) dep.rate_pos.le)))))))
  have hlim := ENNReal.Tendsto.mul_const (tendsto_nonMacroMeasure_startGoodRem dep)
    (b := unifiedRxXrunFloorAt dep c (fun h => mc ⟨.xiHostOs h, trivial⟩)) (Or.inr hfl_ne_top)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM₀_bound)

/-- **Unconditional irreducible receiver hardware xrun lower bound on `UnifiedWorld`:**
for EVERY `CodedSolution H R Msg` `τ` (no `UnifiedCompared`, `CarriesFramesOn`, `WithinStep`,
or `WithinBudget` required), `unifiedRxXrunFloor dep c ≤ τ.leastExpectedCost ...`. -/
theorem unified_rxXrun_lower_bound [DecidableEq H] (dep : Deployment H R)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) :
    unifiedRxXrunFloor dep c
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedRxXrunFloor, unifiedRxXrunFloorAt]
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hTpos : ∀ n, 0 < T n := fun n => by positivity
  have hM₀_bound : ∀ M₀ : ℕ,
      nonMacroMeasure (startGoodRem dep (M₀ : ℝ)) * unifiedRxXrunFloor dep c
        ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
    intro M₀
    let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n p
    have hbdd : ∀ n p, obs n p
        ≤ (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)) := by
      intro n p
      dsimp only [obs]
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n p
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
              ((c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate))) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              rxSpeakerObs_le_bound dep c (Nat.cast_nonneg M₀) hTpos r n p) _
        _ = _ := avg_fin_const hR _
    have hpath : ∀ᵐ p ∂unifiedMeasure, ∀ n, obs n p
        ≤ ((c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
            (fun r k => (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) (T n))
          / ENNReal.ofReal (T n) := by
      refine Eventually.of_forall fun p n => ?_
      dsimp only [obs]
      unfold World.accruedOutputs
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n p
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ((c.missed : ℝ≥0∞) * (∑' k : ℕ,
              if ((unifiedWorld dep p).speaker r).out k < T n
              then (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
              / ENNReal.ofReal (T n)) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              rxSpeakerObs_le_speaker_missed dep c (M₀ : ℝ) T τ lookahead r n p) _
        _ = (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k : ℕ,
              if ((unifiedWorld dep p).speaker r).out k < T n
              then (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
            / ENNReal.ofReal (T n) := by
            simp_rw [div_eq_mul_inv, mul_assoc]
            rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hliminf : nonMacroMeasure (startGoodRem dep (M₀ : ℝ)) * unifiedRxXrunFloor dep c
        ≤ liminf (fun n => ∫⁻ p, obs n p ∂unifiedMeasure) atTop := by
      have hint_obs : ∀ n, ∫⁻ p, obs n p ∂unifiedMeasure
          = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ∫⁻ p, rxSpeakerObs dep c (M₀ : ℝ) T r n p ∂unifiedMeasure := by
        intro n
        dsimp only [obs]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
          lintegral_finsetSum _ fun r _ => measurable_rxSpeakerObs dep c (M₀ : ℝ) T r n]
      simp_rw [hint_obs]
      rw [unifiedRxXrunFloor_eq_avg, ← mul_assoc, mul_comm (nonMacroMeasure _), mul_assoc,
        Finset.mul_sum]
      exact (mul_le_mul_right ((Finset.sum_le_sum fun r _ =>
        rxSpeakerObs_liminf_ge dep c (M₀ : ℝ) hT hTpos r).trans
        (sum_liminf_le Finset.univ _)) _).trans (mul_liminf_le _ _)
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := unifiedMeasure)
      (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
      hT (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hbdd
      (fun _ _ => by unfold World.accruedCost; exact le_add_right le_add_self) hpath
    exact hliminf.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)
  have hfl_ne_top : unifiedRxXrunFloor dep c ≠ ⊤ := by
    rw [unifiedRxXrunFloor_eq_avg]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
      (ENNReal.sum_ne_top.mpr fun r _ => ?_)
    unfold unifiedRxSpeakerFloor unifiedRxSpeakerFloorAt unifiedRxRateAt
    have hle : ∀ θ : HyperSpace H R,
        (c.missed : ℝ≥0∞) * (ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)
          / (dep.devBlockSize (some (dep.device r)) : ℝ)) * ∑ j ∈ Finset.range
            (dep.devBlockSize (some (dep.device r))),
            rxSampleMissProbAt (θ (.xiHostOs (dep.host r)))
              (Real.exp maxClockLogRate * (dep.speakerLead r + (j : ℝ) / dep.rate)))
        ≤ (c.missed : ℝ≥0∞) * (ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)
          / (dep.devBlockSize (some (dep.device r)) : ℝ))
          * (dep.devBlockSize (some (dep.device r)) : ℝ≥0∞)) := fun θ =>
      mul_le_mul_right (mul_le_mul_right ((Finset.sum_le_sum fun j _ =>
        rxSampleMissProbAt_le_one _ (mul_nonneg (Real.exp_pos _).le
          (add_nonneg (dep.speakerLead_pos r).le
            (div_nonneg (Nat.cast_nonneg j) dep.rate_pos.le)))).trans (by simp)) _) _
    refine ne_top_of_le_ne_top ?_ ((lintegral_mono hle).trans (by rw [lintegral_const, measure_univ,
      mul_one]))
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.natCast_ne_top _))
  have hlim := ENNReal.Tendsto.mul_const (tendsto_nonMacroMeasure_startGoodRem dep)
    (b := unifiedRxXrunFloor dep c) (Or.inr hfl_ne_top)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM₀_bound)

end ReceiverXruns

/-! ## 3. Causal remote-delivery outage/pause frontier on `UnifiedWorld` -/

section RemoteDelivery

/-! ### 3a. Pathwise causal delivery trade-offs (no `WithinStep` required) -/

/-- The sender-to-speaker link `(dep.sender, dep.host r)` is causally blocked across
`[t_cut, t_end]`: every packet sent at or after `t_cut` that is delivered arrives at or after
`t_end`. -/
def RemoteBlocked [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (t_cut t_end : Time) : Prop :=
  ∀ s q a, t_cut ≤ s →
    (unifiedWorld dep p).network.deliver dep.sender (dep.host r) s q = some a → t_end ≤ a

theorem RemoteBlocked.mono [DecidableEq H] {dep : Deployment H R} {p : UnifiedSpace H R}
    {r : Fin R} {t₁ t₁' t₂ t₂' : Time} (h : RemoteBlocked dep p r t₁ t₂)
    (h1 : t₁ ≤ t₁') (h2 : t₂' ≤ t₂) :
    RemoteBlocked dep p r t₁' t₂' :=
  fun s q a hs hdel => h2.trans (h s q a (h1.trans hs) hdel)

private theorem released_le_reaches [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    PathSample.released θ ω i j s ≤ PathSample.reaches θ ω dep i j s q := by
  set lv := PathSample.leaves θ ω i s
  set rel := PathSample.released θ ω i j s
  set ct := PathSample.channelTime θ ω dep i s
  set sb := backlog (PathSample.mediumStorm θ ω i) lv
  set chb := backlog (PathSample.channelStorm θ ω) ct
  have htxb : 0 < PathSample.txNicBase θ ω i := PathSample.txNicBase_pos θ ω i
  have hrxb : 0 < PathSample.rxNicBase θ ω j := PathSample.rxNicBase_pos θ ω j
  have h3 : 0 ≤ PathSample.stormCouplingAt θ i lv * sb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
  have h4 : 0 ≤ PathSample.channelCouplingAt θ i j rel ct * chb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
  have h5 : 0 ≤ PathSample.txJitter θ ω i lv := PathSample.txJitter_nonneg θ ω i lv
  have h6 : 0 < PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j :=
    mul_pos (PathSample.baseSplit_pos θ ω i j) (PathSample.baseRtt_pos θ i j)
  have h7 : 0 ≤ PathSample.dynBaseDelay θ ω i j rel ct :=
    PathSample.dynBaseDelay_nonneg θ ω i j rel ct
  have hmac : 0 ≤ PathSample.macRetryDelay θ ω i j rel ct sb chb q :=
    PathSample.macRetryDelay_nonneg θ ω i j rel ct sb chb q
  have hsc1 : 0 ≤ if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have hsc2 : 0 ≤ if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have h8 : 0 ≤ (1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
        + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
      * PathSample.ownJitter θ ω i j rel :=
    mul_nonneg (by linarith) (PathSample.ownJitter_nonneg θ ω i j rel)
  have h9 : 0 ≤ PathSample.pktJitter θ ω i j rel q := PathSample.pktJitter_nonneg θ ω i j rel q
  have h10 : 0 ≤ PathSample.rxJitter θ ω j (PathSample.arrivesAtRx θ ω dep i j s q) :=
    PathSample.rxJitter_nonneg θ ω j _
  have hhol : 0 ≤ backlog (PathSample.macHolPaused θ ω i j) rel := backlog_nonneg _ _
  have hbc : 0 ≤ PathSample.beaconWait θ ω i j
      (rel + backlog (PathSample.macHolPaused θ ω i j) rel) :=
    PathSample.beaconWait_nonneg θ ω i j _
  have hre : PathSample.reaches θ ω dep i j s q
      = rel + backlog (PathSample.macHolPaused θ ω i j) rel
        + PathSample.beaconWait θ ω i j (rel + backlog (PathSample.macHolPaused θ ω i j) rel)
        + PathSample.txNicBase θ ω i + PathSample.stormCouplingAt θ i lv * sb
        + PathSample.channelCouplingAt θ i j rel ct * chb
        + PathSample.txJitter θ ω i lv + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
        + PathSample.dynBaseDelay θ ω i j rel ct
        + PathSample.macRetryDelay θ ω i j rel ct sb chb q
        + (1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
          + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
          * PathSample.ownJitter θ ω i j rel
        + PathSample.pktJitter θ ω i j rel q + PathSample.rxNicBase θ ω j
        + PathSample.rxJitter θ ω j (PathSample.arrivesAtRx θ ω dep i j s q) := by
    unfold PathSample.reaches PathSample.arrivesAtRx; rfl
  rw [hre]
  linarith

private theorem deliver_some_iff_not_lost [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) {i j : H} {s a : Time} {q : ℕ}
    (hdel : (unifiedWorld dep p).network.deliver i j s q = some a) :
    ¬ PathSample.lost (extractHyper p.1) (extractDyn p.2) dep i j s q
      ∧ a = PathSample.observed (extractHyper p.1) (extractDyn p.2) dep i j s q := by
  change PathSample.delivery (extractHyper p.1) (extractDyn p.2) dep i j s q = some a at hdel
  unfold PathSample.delivery at hdel
  classical
  by_cases hl : PathSample.lost (extractHyper p.1) (extractDyn p.2) dep i j s q
  · rw [ite_eq_left hl] at hdel; exact absurd hdel (by simp)
  · rw [ite_eq_right hl, Option.some.injEq] at hdel
    exact ⟨hl, hdel.symm⟩

/-- Physical trigger 1: a link burst outage backlog at `t_cut` reaching `t_end` blocks delivery. -/
theorem remoteBlocked_of_outage_backlog [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (r : Fin R) {t_cut t_end : Time}
    (h : t_end - t_cut ≤ backlog (PathSample.outage (extractHyper p.1) (extractDyn p.2)
        dep.sender (dep.host r)) t_cut) :
    RemoteBlocked dep p r t_cut t_end := by
  intro s q a hs hdel
  obtain ⟨hnl, rfl⟩ := deliver_some_iff_not_lost dep p hdel
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  have hrel_ge : t_cut ≤ PathSample.released θ ω dep.sender (dep.host r) s := by
    have h1 : s ≤ PathSample.leaves θ ω dep.sender s :=
      le_add_of_nonneg_right (backlog_nonneg _ _)
    have h2 : PathSample.leaves θ ω dep.sender s
        ≤ PathSample.released θ ω dep.sender (dep.host r) s :=
      le_add_of_nonneg_right (backlog_nonneg _ _)
    linarith
  have hhm : handledAt (PathSample.outage θ ω dep.sender (dep.host r)) t_cut
      ≤ handledAt (PathSample.outage θ ω dep.sender (dep.host r))
          (PathSample.released θ ω dep.sender (dep.host r) s) := by
    unfold PathSample.outage
    exact handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hrel_ge
  have hbl0 : backlog (PathSample.outage θ ω dep.sender (dep.host r))
      (PathSample.released θ ω dep.sender (dep.host r) s) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hnl (Or.inl hpos)
  have hro : PathSample.released θ ω dep.sender (dep.host r) s
      ≤ PathSample.observed θ ω dep dep.sender (dep.host r) s q :=
    (released_le_reaches θ ω dep dep.sender (dep.host r) s q).trans
      (PathSample.reaches_le_observed θ ω dep dep.sender (dep.host r) s q)
  unfold handledAt at hhm
  linarith

/-- Physical trigger 2: a FIFO link pause backlog at `t_cut` reaching `t_end` blocks delivery. -/
theorem remoteBlocked_of_linkPaused_backlog [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (r : Fin R) {t_cut t_end : Time}
    (h : t_end - t_cut ≤ backlog (PathSample.linkPaused (extractHyper p.1) (extractDyn p.2)
        dep.sender (dep.host r)) t_cut) :
    RemoteBlocked dep p r t_cut t_end := by
  intro s q a hs hdel
  obtain ⟨_, rfl⟩ := deliver_some_iff_not_lost dep p hdel
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  have hlv : t_cut ≤ PathSample.leaves θ ω dep.sender s :=
    hs.trans (le_add_of_nonneg_right (backlog_nonneg _ _))
  have hhm : handledAt (PathSample.linkPaused θ ω dep.sender (dep.host r)) t_cut
      ≤ handledAt (PathSample.linkPaused θ ω dep.sender (dep.host r))
          (PathSample.leaves θ ω dep.sender s) := by
    unfold PathSample.linkPaused
    exact handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hlv
  have hro : PathSample.released θ ω dep.sender (dep.host r) s
      ≤ PathSample.observed θ ω dep dep.sender (dep.host r) s q :=
    (released_le_reaches θ ω dep dep.sender (dep.host r) s q).trans
      (PathSample.reaches_le_observed θ ω dep dep.sender (dep.host r) s q)
  change t_cut + backlog (PathSample.linkPaused θ ω dep.sender (dep.host r)) t_cut
    ≤ PathSample.released θ ω dep.sender (dep.host r) s at hhm
  linarith

/-- Physical trigger 3: a sender host OS pause backlog at `t_cut` reaching `t_end` blocks
delivery. -/
theorem remoteBlocked_of_sender_hostPaused_backlog [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (r : Fin R) {t_cut t_end : Time}
    (h : t_end - t_cut ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
        dep.sender) t_cut) :
    RemoteBlocked dep p r t_cut t_end := by
  intro s q a hs hdel
  obtain ⟨_, rfl⟩ := deliver_some_iff_not_lost dep p hdel
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  have hhm : handledAt (PathSample.hostPaused θ ω dep.sender) t_cut
      ≤ handledAt (PathSample.hostPaused θ ω dep.sender) s := by
    unfold PathSample.hostPaused
    exact handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hs
  have hlo : PathSample.leaves θ ω dep.sender s
      ≤ PathSample.observed θ ω dep dep.sender (dep.host r) s q :=
    (le_add_of_nonneg_right (backlog_nonneg _ _)).trans
      ((released_le_reaches θ ω dep dep.sender (dep.host r) s q).trans
        (PathSample.reaches_le_observed θ ω dep dep.sender (dep.host r) s q))
  change t_cut + backlog (PathSample.hostPaused θ ω dep.sender) t_cut
    ≤ PathSample.leaves θ ω dep.sender s at hhm
  linarith

/-- Physical trigger 4: a receiver host OS pause backlog at `t_cut` reaching `t_end` blocks
delivery. -/
theorem remoteBlocked_of_rx_hostPaused_backlog [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (r : Fin R) {t_cut t_end : Time}
    (h : t_end - t_cut ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
        (dep.host r)) t_cut) :
    RemoteBlocked dep p r t_cut t_end := by
  intro s q a hs hdel
  obtain ⟨_, rfl⟩ := deliver_some_iff_not_lost dep p hdel
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  have hsr : t_cut ≤ PathSample.reaches θ ω dep dep.sender (dep.host r) s q :=
    hs.trans (PathSample.s_lt_reaches θ ω dep dep.sender (dep.host r) s q).le
  have hhm : handledAt (PathSample.hostPaused θ ω (dep.host r)) t_cut
      ≤ handledAt (PathSample.hostPaused θ ω (dep.host r))
          (PathSample.reaches θ ω dep dep.sender (dep.host r) s q) := by
    unfold PathSample.hostPaused
    exact handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hsr
  change t_cut + backlog (PathSample.hostPaused θ ω (dep.host r)) t_cut
    ≤ PathSample.observed θ ω dep dep.sender (dep.host r) s q at hhm
  linarith

/-- Physical trigger 5: strictly positive outage backlog across `[t_cut, t_end)` blocks
delivery. -/
theorem remoteBlocked_of_outage_window [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (r : Fin R) {t_cut t_end : Time}
    (h : ∀ u, t_cut ≤ u → u < t_end →
      0 < backlog (PathSample.outage (extractHyper p.1) (extractDyn p.2)
        dep.sender (dep.host r)) u) :
    RemoteBlocked dep p r t_cut t_end := by
  intro s q a hs hdel
  obtain ⟨hnl, rfl⟩ := deliver_some_iff_not_lost dep p hdel
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  by_contra hlt
  push Not at hlt
  have hrel_ge : t_cut ≤ PathSample.released θ ω dep.sender (dep.host r) s :=
    hs.trans ((le_add_of_nonneg_right (backlog_nonneg _ _)).trans
      (le_add_of_nonneg_right (backlog_nonneg _ _)))
  have hrel_le : PathSample.released θ ω dep.sender (dep.host r) s
      ≤ PathSample.observed θ ω dep dep.sender (dep.host r) s q :=
    (released_le_reaches θ ω dep dep.sender (dep.host r) s q).trans
      (PathSample.reaches_le_observed θ ω dep dep.sender (dep.host r) s q)
  exact hnl (Or.inl (h _ hrel_ge (lt_of_le_of_lt hrel_le hlt)))

/-- **Pathwise causal trade-off on `UnifiedWorld` (no `WithinStep` required):**
for any `CodedSolution` carrying frames only on sender-incident links, at any remote speaker `r`
(`dep.host r ≠ dep.sender`) and output sample `k`, if the sender link is causally blocked across
`[t_cut, out k]`, then `τ` must either mute sample `k` (`none`) or play a position `x ≥ 0` whose
floor frame `⌊x⌋₊` was captured strictly before `t_cut`. -/
theorem unified_remote_causal_tradeoff [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    {r : Fin R} (hr : dep.host r ≠ dep.sender) (k : ℕ) {t_cut : Time}
    (hblk : RemoteBlocked dep p r t_cut (((unifiedWorld dep p).speaker r).out k)) :
    τ.plays (unifiedWorld dep p) lookahead r k = none ∨
      ∃ x, τ.plays (unifiedWorld dep p) lookahead r k = some x
        ∧ 0 ≤ x ∧ (unifiedWorld dep p).source.capture ⌊x⌋₊ < t_cut := by
  cases hplay : τ.plays (unifiedWorld dep p) lookahead r k with
  | none => exact Or.inl rfl
  | some x =>
    right
    obtain ⟨hx0, b_play, _, hlt_out, hreach⟩ :=
      τ.coded_plays_implies_causal_arrival (unifiedWorld dep p) lookahead hframes hr hplay
    refine ⟨x, rfl, hx0, ?_⟩
    set B := dep.devBlockSize none
    set b_cap := ⌊x⌋₊ / B
    have hB : 0 < B := dep.devBlockSize_pos none
    have hnear : |(⌊x⌋₊ : ℝ) - x| < (lookahead : ℕ) := by
      have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
      have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h3 : (1 : ℝ) ≤ (lookahead : ℕ) := by exact_mod_cast lookahead.pos
      rw [abs_lt]
      constructor <;> linarith
    have hmem : ⌊x⌋₊ ∈ (unifiedWorld dep p).source.block b_cap := by
      unfold CaptureDevice.block
      rw [List.mem_range'_1]
      change b_cap * B ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ < b_cap * B + ((b_cap + 1) * B - b_cap * B)
      have hdiv1 : b_cap * B ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ B
      have hdiv2 : ⌊x⌋₊ < b_cap * B + B := Nat.lt_div_mul_add hB
      have hmul : (b_cap + 1) * B = b_cap * B + B := by ring
      omega
    obtain ⟨s, q, a, hhand, hdel, ha_lt⟩ := hreach ⌊x⌋₊ b_cap hnear hmem
    have hcap_le_hand : (unifiedWorld dep p).source.capture ⌊x⌋₊
        ≤ (unifiedWorld dep p).source.handed b_cap := by
      have hle_last : ⌊x⌋₊ ≤ (b_cap + 1) * B - 1 := by
        have hdiv2 : ⌊x⌋₊ < b_cap * B + B := Nat.lt_div_mul_add hB
        have hmul : (b_cap + 1) * B = b_cap * B + B := by ring
        omega
      exact ((unifiedWorld dep p).source.capture_strictMono.monotone hle_last).trans
        ((unifiedWorld dep p).source.handed_after b_cap)
    by_contra hge
    push Not at hge
    have ha_ge := hblk s q a (hge.trans (hcap_le_hand.trans hhand)) hdel
    linarith

/-- Latency-threshold form of `unified_remote_causal_tradeoff`: if the sender link is causally
blocked across `[out k - L, out k]`, then `τ` either mutes sample `k` or plays a frame captured
more than `L` seconds earlier. -/
theorem unified_remote_causal_tradeoff_lag [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    {r : Fin R} (hr : dep.host r ≠ dep.sender) (k : ℕ) (L : ℝ)
    (hblk : RemoteBlocked dep p r (((unifiedWorld dep p).speaker r).out k - L)
        (((unifiedWorld dep p).speaker r).out k)) :
    τ.plays (unifiedWorld dep p) lookahead r k = none ∨
      ∃ x, τ.plays (unifiedWorld dep p) lookahead r k = some x
        ∧ 0 ≤ x
        ∧ L < ((unifiedWorld dep p).speaker r).out k
            - (unifiedWorld dep p).source.capture ⌊x⌋₊ := by
  rcases unified_remote_causal_tradeoff dep p τ lookahead hframes hr k hblk with
    h | ⟨x, hx, hx0, hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, hx0, by linarith⟩

/-- **Exact frame-latency lower bound on a `NewGround` step during causal remote blockage:**
if step `k` breaks new ground to `some y`, frame `n ∈ (maxPlayed (k + 1), y]`, and the sender
link is causally blocked across `[out (k + 1) - (L + exp(κ) / rate), out (k + 1)]`, then frame
`n` is captured strictly before `out (k + 1) - (L + exp(κ) / rate)` and incurs frame latency at
least `L`. -/
theorem unified_remote_newGround_latency_ge [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    {r : Fin R} (hr : dep.host r ≠ dep.sender) {k n : ℕ} {y L : ℝ}
    (hng : NewGround (τ.plays (unifiedWorld dep p) lookahead r) k)
    (hy : τ.plays (unifiedWorld dep p) lookahead r (k + 1) = some y)
    (hlo : maxPlayed (τ.plays (unifiedWorld dep p) lookahead r) (k + 1) < (n : ℝ))
    (hhi : (n : ℝ) ≤ y)
    (hblk : RemoteBlocked dep p r
        (((unifiedWorld dep p).speaker r).out (k + 1) - (L + Real.exp maxClockLogRate / dep.rate))
        (((unifiedWorld dep p).speaker r).out (k + 1))) :
    (∃ l, (unifiedWorld dep p).latency (τ.plays (unifiedWorld dep p) lookahead) r n = some l
        ∧ L ≤ l)
      ∧ (unifiedWorld dep p).source.capture n
          < ((unifiedWorld dep p).speaker r).out (k + 1)
              - (L + Real.exp maxClockLogRate / dep.rate) := by
  have htr := unified_remote_causal_tradeoff dep p τ lookahead hframes hr (k + 1) hblk
  rcases htr with hnone | ⟨y', hy', hy0, hcap_lt⟩
  · rw [hy] at hnone; exact absurd hnone (by simp)
  · rw [hy, Option.some.injEq] at hy'
    subst hy'
    have hn_le : n ≤ ⌊y⌋₊ := Nat.le_floor hhi
    have hcap_n : (unifiedWorld dep p).source.capture n
        < ((unifiedWorld dep p).speaker r).out (k + 1)
            - (L + Real.exp maxClockLogRate / dep.rate) :=
      lt_of_le_of_lt ((unifiedWorld dep p).source.capture_strictMono.monotone hn_le) hcap_lt
    obtain ⟨l, hl, hle⟩ := (unifiedWorld dep p).le_latency_of_newGround
      (τ.plays (unifiedWorld dep p) lookahead) hng hy hlo hhi
    have hstep : ((unifiedWorld dep p).speaker r).out (k + 1)
        - ((unifiedWorld dep p).speaker r).out k ≤ Real.exp maxClockLogRate / dep.rate :=
      (outAt_succ_sub_bounds (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r k).2
    exact ⟨⟨l, hl, by linarith⟩, hcap_n⟩

/-! ### 3b. Pathwise window trade-off under `WithinStep u` (`u < 1`) -/

/-- Window length (in output samples) guaranteeing at least one new integer frame is crossed
whenever every step in the window is a `GoodStep` with `WithinStep u` (`u < 1`). -/
def remWinSize (u : ℝ) : ℕ :=
  if u < 1 then ⌈1 / (1 - u)⌉₊ + 1 else 1

theorem remWinSize_pos (u : ℝ) : 0 < remWinSize u := by
  unfold remWinSize; split_ifs <;> omega

/-- Fixed causal outage latency threshold `L = 1/10 s` used in `unifiedRemoteDeliveryFloor`. -/
def remoteLatencyThreshold : ℝ := 1 / 10

/-- Pathwise per-window cost conversion constant `α > 0` (when `0 < c.missed`, `0 < c.latency`,
`u < 1`) trading off missed-sample cost on bad-step windows against frame-latency cost on
all-`GoodStep` windows. -/
def remoteUnitCost (dep : Deployment H R) (c : Weights) (u : ℝ) : ℝ :=
  min ((c.missed : ℝ) / (2 * (2 + 1 / (1 - u))))
      ((c.latency : ℝ) * remoteLatencyThreshold * Real.exp (-maxClockLogRate) / dep.rate)

theorem remoteUnitCost_nonneg (dep : Deployment H R) (c : Weights) {u : ℝ} (hu : u < 1) :
    0 ≤ remoteUnitCost dep c u := by
  unfold remoteUnitCost remoteLatencyThreshold
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  refine le_min (div_nonneg (NNReal.coe_nonneg _) (by positivity))
    (div_nonneg (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (by norm_num))
      (Real.exp_pos _).le) dep.rate_pos.le)

theorem remoteUnitCost_pos (dep : Deployment H R) {c : Weights} {u : ℝ}
    (hm : 0 < c.missed) (hl : 0 < c.latency) (hu : u < 1) :
    0 < remoteUnitCost dep c u := by
  unfold remoteUnitCost remoteLatencyThreshold
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  have hmR : (0 : ℝ) < (c.missed : ℝ) := by exact_mod_cast hm
  have hlR : (0 : ℝ) < (c.latency : ℝ) := by exact_mod_cast hl
  refine lt_min (div_pos hmR (by positivity))
    (div_pos (mul_pos (mul_pos hlR (by norm_num)) (Real.exp_pos _)) dep.rate_pos)

/-- Causal window lookback margin `L₀ = 1/10 + exp(κ) / dep.rate`. -/
def remoteLookback (dep : Deployment H R) : ℝ :=
  remoteLatencyThreshold + Real.exp maxClockLogRate / dep.rate

/-- Required outage backlog duration `D_W` to causally block an entire `remWinSize u` window. -/
def remoteBlockDur (dep : Deployment H R) (u : ℝ) : ℝ :=
  remoteLookback dep + Real.exp maxClockLogRate * (remWinSize u : ℝ) / dep.rate

theorem remoteBlockDur_pos (dep : Deployment H R) (u : ℝ) : 0 < remoteBlockDur dep u := by
  unfold remoteBlockDur remoteLookback remoteLatencyThreshold
  have h1 : 0 < Real.exp maxClockLogRate / dep.rate := div_pos (Real.exp_pos _) dep.rate_pos
  have h2 : 0 < Real.exp maxClockLogRate * (remWinSize u : ℝ) / dep.rate :=
    div_pos (mul_pos (Real.exp_pos _) (by exact_mod_cast remWinSize_pos u)) dep.rate_pos
  linarith

private theorem maxPlayed_nonneg (plays : ℕ → Option ℝ) (K : ℕ) : 0 ≤ maxPlayed plays K := by
  induction K with
  | zero => simp [maxPlayed]
  | succ K ih =>
    cases h : plays K with
    | none => rw [maxPlayed_succ_none h]; exact ih
    | some x => rw [maxPlayed_succ_some h]; exact le_max_of_le_right ih

private theorem maxPlayed_step_of_goodStep {plays : ℕ → Option ℝ} {s : ℝ}
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 → x + s ≤ y)
    {k : ℕ} (hgk : GoodStep plays k) :
    maxPlayed plays (k + 1) + s ≤ maxPlayed plays (k + 2) := by
  obtain ⟨hk1, hng_prev, hng⟩ := hgk
  obtain ⟨x, y, hx, hy, hxy, hxy2, hmy⟩ := hng
  obtain ⟨_, x', _, hx', _, _, hmx'⟩ := hng_prev
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  rw [hk_eq] at hx' hmx'
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  have hmp1 : maxPlayed plays (k + 1) = x := by
    rw [maxPlayed_succ_some hx, max_eq_left hmx'.le]
  have hmp2 : maxPlayed plays (k + 2) = y := by
    rw [maxPlayed_succ_some hy, max_eq_left hmy.le]
  rw [hmp1, hmp2]
  exact hslow k x y hx hy hxy hxy2

private theorem exists_newGround_frame_in_good_window [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    {u : ℝ} (hu : u < 1) (hstep : τ.WithinStep (unifiedWorld dep p) lookahead u)
    {r : Fin R} (hr : dep.host r ≠ dep.sender) (m : ℕ)
    (hgood : ∀ k ∈ Finset.Ico (m * remWinSize u) ((m + 1) * remWinSize u),
      GoodStep (τ.plays (unifiedWorld dep p) lookahead r) k)
    (hblk : RemoteBlocked dep p r
      (((unifiedWorld dep p).speaker r).out (m * remWinSize u) - remoteLookback dep)
      (((unifiedWorld dep p).speaker r).out ((m + 1) * remWinSize u))) :
    ∃ n : ℕ,
      ⌊maxPlayed (τ.plays (unifiedWorld dep p) lookahead r) (m * remWinSize u + 1)⌋₊ < n
      ∧ n ≤ ⌊maxPlayed (τ.plays (unifiedWorld dep p) lookahead r) ((m + 1) * remWinSize u + 1)⌋₊
      ∧ ENNReal.ofReal remoteLatencyThreshold
          ≤ (unifiedWorld dep p).latencyAt (τ.plays (unifiedWorld dep p) lookahead) r n
      ∧ (unifiedWorld dep p).source.capture n
          < ((unifiedWorld dep p).speaker r).out ((m + 1) * remWinSize u) := by
  set plays := τ.plays (unifiedWorld dep p) lookahead r
  set W := remWinSize u
  set s := 1 - u
  have hs : 0 < s := sub_pos.mpr hu
  have hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
      x + s ≤ y := by
    intro k x y hx hy h1 h2
    have hws := hstep r k x y hx hy h1 h2
    rw [abs_le] at hws
    linarith
  -- Telescoping `maxPlayed` across the `W` good steps in `[m * W, (m + 1) * W)`.
  have htele : ∀ d ≤ W,
      maxPlayed plays (m * W + 1) + (d : ℝ) * s ≤ maxPlayed plays (m * W + d + 1) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hd_le : d ≤ W := Nat.le_of_succ_le hd
      have hk_mem : m * W + d ∈ Finset.Ico (m * W) ((m + 1) * W) := by
        rw [Finset.mem_Ico]
        have hmul : (m + 1) * W = m * W + W := by ring
        omega
      have hst := maxPlayed_step_of_goodStep hslow (hgood (m * W + d) hk_mem)
      have hih := ih hd_le
      have heq1 : m * W + (d + 1) + 1 = m * W + d + 2 := by omega
      rw [heq1]
      push_cast
      linarith
  have hjump : maxPlayed plays (m * W + 1) + (W : ℝ) * s
      ≤ maxPlayed plays ((m + 1) * W + 1) := by
    have h := htele W le_rfl
    have heq : m * W + W + 1 = (m + 1) * W + 1 := by ring
    rwa [heq] at h
  have hWs : 1 < (W : ℝ) * s := by
    have hW_eq : W = ⌈1 / s⌉₊ + 1 := by unfold W remWinSize; exact ite_eq_left hu
    rw [hW_eq]
    have hceil : 1 / s ≤ (⌈1 / s⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ (⌈1 / s⌉₊ : ℝ) * s := by
      have := mul_le_mul_of_nonneg_right hceil hs.le
      rwa [div_mul_cancel₀ _ hs.ne'] at this
    push_cast
    linarith
  set n₀ := ⌊maxPlayed plays (m * W + 1)⌋₊ + 1
  have hn₀_gt : maxPlayed plays (m * W + 1) < (n₀ : ℝ) := by
    dsimp only [n₀]; push_cast; exact Nat.lt_floor_add_one _
  have hn₀_le_mp : (n₀ : ℝ) ≤ maxPlayed plays ((m + 1) * W + 1) := by
    have hfl : (⌊maxPlayed plays (m * W + 1)⌋₊ : ℝ) ≤ maxPlayed plays (m * W + 1) :=
      Nat.floor_le (maxPlayed_nonneg plays _)
    dsimp only [n₀]; push_cast; linarith
  have hex : ∃ d : ℕ, (n₀ : ℝ) ≤ maxPlayed plays (m * W + d + 2) := by
    refine ⟨W - 1, ?_⟩
    have hW1 : 1 ≤ W := remWinSize_pos u
    have heq : m * W + (W - 1) + 2 = (m + 1) * W + 1 := by
      have : (m + 1) * W = m * W + W := by ring
      omega
    rwa [heq]
  classical
  set d₀ := Nat.find hex
  have hd₀_spec : (n₀ : ℝ) ≤ maxPlayed plays (m * W + d₀ + 2) := Nat.find_spec hex
  have hd₀_lt : d₀ < W := by
    by_contra hge
    push Not at hge
    have hW1 : 1 ≤ W := remWinSize_pos u
    have hle_W1 : W - 1 < d₀ := by omega
    have hnot := Nat.find_min hex hle_W1
    have heq : m * W + (W - 1) + 2 = (m + 1) * W + 1 := by
      have : (m + 1) * W = m * W + W := by ring
      omega
    rw [heq] at hnot
    exact hnot hn₀_le_mp
  set k := m * W + d₀
  have hk_mem : k ∈ Finset.Ico (m * W) ((m + 1) * W) := by
    rw [Finset.mem_Ico]
    have : (m + 1) * W = m * W + W := by ring
    omega
  have hlo : maxPlayed plays (k + 1) < (n₀ : ℝ) := by
    cases hd₀ : d₀ with
    | zero =>
      have hk_eq : k = m * W := by simp [k, hd₀]
      rw [hk_eq]; exact hn₀_gt
    | succ d =>
      have hlt : d < Nat.find hex := by omega
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      have heq : k + 1 = m * W + d + 2 := by dsimp only [k]; omega
      rwa [heq]
  have hng_k : NewGround plays k := (hgood k hk_mem).2.2
  rcases hng_k with ⟨x_ng, y, hx_ng, hy, h1_ng, h2_ng, hmy⟩
  have hmp2 : maxPlayed plays (k + 2) = y := by
    rw [maxPlayed_succ_some hy, max_eq_left hmy.le]
  have hhi : (n₀ : ℝ) ≤ y := by rwa [← hmp2]
  have hblk_k : RemoteBlocked dep p r
      (((unifiedWorld dep p).speaker r).out (k + 1) - remoteLookback dep)
      (((unifiedWorld dep p).speaker r).out (k + 1)) := by
    refine hblk.mono ?_ ?_
    · have hle : ((unifiedWorld dep p).speaker r).out (m * W)
          ≤ ((unifiedWorld dep p).speaker r).out (k + 1) :=
        ((unifiedWorld dep p).speaker r).out_strictMono.monotone (by omega)
      linarith
    · exact ((unifiedWorld dep p).speaker r).out_strictMono.monotone (by
        have : (m + 1) * W = m * W + W := by ring
        omega)
  obtain ⟨⟨l, hl, hge_l⟩, hcap_lt⟩ := unified_remote_newGround_latency_ge dep p τ lookahead
    hframes hr ⟨x_ng, y, hx_ng, hy, h1_ng, h2_ng, hmy⟩ hy hlo hhi hblk_k
  refine ⟨n₀, Nat.lt_succ_self _, Nat.le_floor hn₀_le_mp, ?_, ?_⟩
  · unfold World.latencyAt
    rw [hl]
    exact ENNReal.ofReal_le_ofReal hge_l
  · have hlb_pos : 0 < remoteLatencyThreshold + Real.exp maxClockLogRate / dep.rate := by
      unfold remoteLatencyThreshold
      have := div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos
      linarith
    have hout_le : ((unifiedWorld dep p).speaker r).out (k + 1)
        ≤ ((unifiedWorld dep p).speaker r).out ((m + 1) * W) :=
      ((unifiedWorld dep p).speaker r).out_strictMono.monotone (by
        have : (m + 1) * W = m * W + W := by ring
        omega)
    linarith

/-- **Pathwise window trade-off on `[0, M)`:**
if `out r (M * W) < T`, `u < 1`, and `S ⊆ Finset.range M` is any set of windows on which
`RemoteBlocked` holds across `[out (m * W) - remoteLookback, out ((m + 1) * W)]`, then
`(S.card - 1) * remoteUnitCost ≤ c.missed * missed_r(T) + c.latency * latency_r(T)`. -/
theorem pathwise_blocked_windows_le_cost [DecidableEq H] (dep : Deployment H R)
    (c : Weights) {u : ℝ} (hu : u < 1) (p : UnifiedSpace H R) {Msg : Type}
    (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    (hstep : τ.WithinStep (unifiedWorld dep p) lookahead u)
    {r : Fin R} (hr : dep.host r ≠ dep.sender) {M : ℕ} {T : Time}
    (hMT : ((unifiedWorld dep p).speaker r).out (M * remWinSize u) < T)
    {S : Finset ℕ} (hSM : S ⊆ Finset.range M)
    (hSblk : ∀ m ∈ S, RemoteBlocked dep p r
      (((unifiedWorld dep p).speaker r).out (m * remWinSize u) - remoteLookback dep)
      (((unifiedWorld dep p).speaker r).out ((m + 1) * remWinSize u))) :
    ENNReal.ofReal (remoteUnitCost dep c u) * ((S.card - 1 : ℕ) : ℝ≥0∞)
      ≤ (c.missed : ℝ≥0∞) * (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
          then (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
        + (c.latency : ℝ≥0∞) * (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T
          then (unifiedWorld dep p).latencyAt (τ.plays (unifiedWorld dep p) lookahead) r n
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                - (unifiedWorld dep p).source.capture n) else 0) := by
  classical
  rcases Nat.eq_zero_or_pos S.card with hcard0 | hcard_pos
  · rw [hcard0]; simp
  set W := remWinSize u
  set plays := τ.plays (unifiedWorld dep p) lookahead r
  set α := remoteUnitCost dep c u
  have hα_nn : 0 ≤ α := remoteUnitCost_nonneg dep c hu
  let Pgood : ℕ → Prop := fun m => ∀ k ∈ Finset.Ico (m * W) ((m + 1) * W), GoodStep plays k
  set Sgood := S.filter Pgood
  set Sbad := S.filter fun m => ¬ Pgood m
  have hcard_split : S.card = Sgood.card + Sbad.card := by
    have hdisj : Disjoint Sgood Sbad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Sgood ∪ Sbad = S := by
      ext m; simp only [Finset.mem_union, Finset.mem_filter, Sgood, Sbad]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- 1. Bound `Sbad.card` via `card_not_goodStep_le`.
  have hbad_le : (Sbad.card : ℝ)
      ≤ 1 + 2 * (2 + 1 / (1 - u)) * (missedBefore plays (M * W + 1) : ℝ) := by
    set BadSteps := (Finset.range (M * W)).filter fun k => ¬ GoodStep plays k
    have hinj : Sbad.card ≤ BadSteps.card := by
      have hex : ∀ m ∈ Sbad, ∃ k ∈ BadSteps, k / W = m := by
        intro m hm
        have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
        have hmM : m < M := Finset.mem_range.mp (hSM hmS)
        have hnot : ¬ Pgood m := (Finset.mem_filter.mp hm).2
        dsimp only [Pgood] at hnot
        push Not at hnot
        obtain ⟨k, hk_ico, hk_ng⟩ := hnot
        rw [Finset.mem_Ico] at hk_ico
        have hk_lt : k < M * W :=
          lt_of_lt_of_le hk_ico.2 (Nat.mul_le_mul_right W hmM)
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk_ng⟩, ?_⟩
        have hW : 0 < W := remWinSize_pos u
        have h1 : m ≤ k / W := by
          rw [Nat.le_div_iff_mul_le hW]; exact hk_ico.1
        have h2 : k / W < m + 1 := by
          rw [Nat.div_lt_iff_lt_mul hW]; exact hk_ico.2
        omega
      choose f hf using hex
      refine Finset.card_le_card_of_injOn (fun m => if h : m ∈ Sbad then f m h else 0)
        (fun m hm => by
          have hm' : m ∈ Sbad := Finset.mem_coe.mp hm
          dsimp only; rw [dite_eq_left hm']; exact Finset.mem_coe.mpr (hf m hm').1) ?_
      intro m₁ hm₁ m₂ hm₂ heq
      have hm₁' : m₁ ∈ Sbad := Finset.mem_coe.mp hm₁
      have hm₂' : m₂ ∈ Sbad := Finset.mem_coe.mp hm₂
      dsimp only at heq
      rw [dite_eq_left hm₁', dite_eq_left hm₂'] at heq
      calc m₁ = f m₁ hm₁' / W := (hf m₁ hm₁').2.symm
        _ = f m₂ hm₂' / W := by rw [heq]
        _ = m₂ := (hf m₂ hm₂').2
    have hcard_R : (Sbad.card : ℝ) ≤ (BadSteps.card : ℝ) := by exact_mod_cast hinj
    have hpos : ∀ k x, plays k = some x → 0 ≤ x := fun k x hx =>
      τ.nonneg_of_plays (unifiedWorld dep p) lookahead hx
    have hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
        x + (1 - u) ≤ y := by
      intro k x y hx hy h1 h2
      have hws := hstep r k x y hx hy h1 h2
      rw [abs_le] at hws
      linarith
    exact hcard_R.trans (card_not_goodStep_le (sub_pos.mpr hu) hpos hslow (M * W))
  have hbad_cost : ENNReal.ofReal α * (Sbad.card : ℝ≥0∞)
      ≤ ENNReal.ofReal α
        + (c.missed : ℝ≥0∞) * (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
            then (missedAt plays k : ℝ≥0∞) else 0) := by
    have h1u : 0 < 1 - u := sub_pos.mpr hu
    have hfac_pos : 0 < 2 * (2 + 1 / (1 - u)) := by positivity
    have hα_le : α ≤ (c.missed : ℝ) / (2 * (2 + 1 / (1 - u))) := min_le_left _ _
    have hα_mul : α * (2 * (2 + 1 / (1 - u))) ≤ (c.missed : ℝ) :=
      (le_div_iff₀ hfac_pos).mp hα_le
    have hreal : α * (Sbad.card : ℝ)
        ≤ α + (c.missed : ℝ) * (missedBefore plays (M * W + 1) : ℝ) := by
      calc α * (Sbad.card : ℝ)
          ≤ α * (1 + 2 * (2 + 1 / (1 - u)) * (missedBefore plays (M * W + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbad_le hα_nn
        _ = α + (α * (2 * (2 + 1 / (1 - u)))) * (missedBefore plays (M * W + 1) : ℝ) := by ring
        _ ≤ α + (c.missed : ℝ) * (missedBefore plays (M * W + 1) : ℝ) := by
            gcongr
    have hmb_le : (missedBefore plays (M * W + 1) : ℝ≥0∞)
        ≤ ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
            then (missedAt plays k : ℝ≥0∞) else 0 := by
      have hmb_eq : missedBefore plays (M * W + 1)
          = ∑ k ∈ Finset.range (M * W + 1), missedAt plays k := by
        clear hbad_le hreal hcard_split
        induction (M * W + 1) with
        | zero => simp [missedBefore]
        | succ K ih => rw [missedBefore_succ, Finset.sum_range_succ, ih]
      rw [hmb_eq, Nat.cast_sum]
      calc ∑ k ∈ Finset.range (M * W + 1), (missedAt plays k : ℝ≥0∞)
          = ∑ k ∈ Finset.range (M * W + 1),
              if ((unifiedWorld dep p).speaker r).out k < T then (missedAt plays k : ℝ≥0∞)
              else 0 := Finset.sum_congr rfl fun k hk => by
                have hk_le : k ≤ M * W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hout : ((unifiedWorld dep p).speaker r).out k < T :=
                  lt_of_le_of_lt
                    (((unifiedWorld dep p).speaker r).out_strictMono.monotone hk_le) hMT
                rw [ite_eq_left hout]
        _ ≤ ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
              then (missedAt plays k : ℝ≥0∞) else 0 :=
            sum_le_tsum (Finset.range (M * W + 1))
    calc ENNReal.ofReal α * (Sbad.card : ℝ≥0∞)
        = ENNReal.ofReal (α * (Sbad.card : ℝ)) := by
          rw [ENNReal.ofReal_mul hα_nn, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (α + (c.missed : ℝ) * (missedBefore plays (M * W + 1) : ℝ)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal α
            + (c.missed : ℝ≥0∞) * (missedBefore plays (M * W + 1) : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hα_nn (by positivity),
            ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal α
            + (c.missed : ℝ≥0∞) * (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
                then (missedAt plays k : ℝ≥0∞) else 0) :=
          add_le_add le_rfl (mul_le_mul_right hmb_le _)
  -- 2. Bound `Sgood.card` via disjoint new-ground frames and frame-latency cost.
  have hgood_cost : ENNReal.ofReal α * (Sgood.card : ℝ≥0∞)
      ≤ (c.latency : ℝ≥0∞) * (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T
          then (unifiedWorld dep p).latencyAt (τ.plays (unifiedWorld dep p) lookahead) r n
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                - (unifiedWorld dep p).source.capture n) else 0) := by
    have hα_lat : α ≤ (c.latency : ℝ) * remoteLatencyThreshold * Real.exp (-maxClockLogRate)
        / dep.rate := min_le_right _ _
    have hex_n : ∀ m ∈ Sgood, ∃ n : ℕ,
        ⌊maxPlayed plays (m * W + 1)⌋₊ < n
        ∧ n ≤ ⌊maxPlayed plays ((m + 1) * W + 1)⌋₊
        ∧ ENNReal.ofReal remoteLatencyThreshold
            ≤ (unifiedWorld dep p).latencyAt (τ.plays (unifiedWorld dep p) lookahead) r n
        ∧ (unifiedWorld dep p).source.capture n < T := by
      intro m hm
      have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
      have hmM : m < M := Finset.mem_range.mp (hSM hmS)
      obtain ⟨n, h1, h2, h3, h4⟩ := exists_newGround_frame_in_good_window dep p τ lookahead
        hframes hu hstep hr m (Finset.mem_filter.mp hm).2 (hSblk m hmS)
      have hout : ((unifiedWorld dep p).speaker r).out ((m + 1) * W) < T :=
        lt_of_le_of_lt (((unifiedWorld dep p).speaker r).out_strictMono.monotone
          (Nat.mul_le_mul_right W hmM)) hMT
      exact ⟨n, h1, h2, h3, h4.trans hout⟩
    choose fn hfn using hex_n
    let f : ℕ → ℕ := fun m => if h : m ∈ Sgood then fn m h else 0
    have hfinj : Set.InjOn f Sgood := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hm₁' : m₁ ∈ Sgood := Finset.mem_coe.mp hm₁
      have hm₂' : m₂ ∈ Sgood := Finset.mem_coe.mp hm₂
      dsimp only [f] at heq
      rw [dite_eq_left hm₁', dite_eq_left hm₂'] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : (m₁ + 1) * W + 1 ≤ m₂ * W + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right W hlt) 1
        have hmp : ⌊maxPlayed plays ((m₁ + 1) * W + 1)⌋₊ ≤ ⌊maxPlayed plays (m₂ * W + 1)⌋₊ :=
          Nat.floor_mono (maxPlayed_mono plays hle)
        have h1 := (hfn m₁ hm₁').2.1
        have h2 := (hfn m₂ hm₂').1
        omega
      · have hle : (m₂ + 1) * W + 1 ≤ m₁ * W + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right W hlt) 1
        have hmp : ⌊maxPlayed plays ((m₂ + 1) * W + 1)⌋₊ ≤ ⌊maxPlayed plays (m₁ * W + 1)⌋₊ :=
          Nat.floor_mono (maxPlayed_mono plays hle)
        have h1 := (hfn m₂ hm₂').2.1
        have h2 := (hfn m₁ hm₁').1
        omega
    let term : ℕ → ℝ≥0∞ := fun n =>
      if (unifiedWorld dep p).source.capture n < T
      then (unifiedWorld dep p).latencyAt (τ.plays (unifiedWorld dep p) lookahead) r n
        * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
            - (unifiedWorld dep p).source.capture n) else 0
    have hper : ∀ m ∈ Sgood,
        ENNReal.ofReal α ≤ (c.latency : ℝ≥0∞) * term (f m) := by
      intro m hm
      have hfm : f m = fn m hm := dite_eq_left hm
      obtain ⟨_, _, hlat, hcap⟩ := hfn m hm
      have hdt : Real.exp (-maxClockLogRate) / dep.rate
          ≤ (unifiedWorld dep p).source.capture (fn m hm + 1)
            - (unifiedWorld dep p).source.capture (fn m hm) :=
        (captureAt_succ_sub_bounds (extractHyper p.1) (extractDyn p.2)
          (extractRegular p.1 p.2) dep (fn m hm)).1
      dsimp only [term]
      rw [hfm, ite_eq_left hcap]
      calc ENNReal.ofReal α
          ≤ ENNReal.ofReal ((c.latency : ℝ) * remoteLatencyThreshold
              * Real.exp (-maxClockLogRate) / dep.rate) := ENNReal.ofReal_le_ofReal hα_lat
        _ = (c.latency : ℝ≥0∞) * (ENNReal.ofReal remoteLatencyThreshold
              * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)) := by
            rw [mul_div_assoc, mul_assoc, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
              ENNReal.ofReal_mul (by unfold remoteLatencyThreshold; norm_num),
              ENNReal.ofReal_coe_nnreal]
        _ ≤ (c.latency : ℝ≥0∞)
              * ((unifiedWorld dep p).latencyAt (τ.plays (unifiedWorld dep p) lookahead) r (fn m hm)
                * ENNReal.ofReal ((unifiedWorld dep p).source.capture (fn m hm + 1)
                    - (unifiedWorld dep p).source.capture (fn m hm))) :=
            mul_le_mul_right (mul_le_mul' hlat (ENNReal.ofReal_le_ofReal hdt)) _
    calc ENNReal.ofReal α * (Sgood.card : ℝ≥0∞)
        = ∑ _m ∈ Sgood, ENNReal.ofReal α := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ m ∈ Sgood, (c.latency : ℝ≥0∞) * term (f m) := Finset.sum_le_sum hper
      _ = (c.latency : ℝ≥0∞) * ∑ m ∈ Sgood, term (f m) := by rw [← Finset.mul_sum]
      _ = (c.latency : ℝ≥0∞) * ∑ n ∈ Sgood.image f, term n := by
          rw [Finset.sum_image hfinj]
      _ ≤ (c.latency : ℝ≥0∞) * ∑' n : ℕ, term n :=
          mul_le_mul_right (sum_le_tsum _) _
  -- 3. Combine and cancel the single additive constant `ENNReal.ofReal α`.
  have hsum : ENNReal.ofReal α + ENNReal.ofReal α * ((S.card - 1 : ℕ) : ℝ≥0∞)
      ≤ ENNReal.ofReal α
        + ((c.missed : ℝ≥0∞) * (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
            then (missedAt plays k : ℝ≥0∞) else 0)
          + (c.latency : ℝ≥0∞) * (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T
            then (unifiedWorld dep p).latencyAt (τ.plays (unifiedWorld dep p) lookahead) r n
              * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                  - (unifiedWorld dep p).source.capture n) else 0)) := by
    have hcard_eq : (S.card : ℝ≥0∞) = 1 + ((S.card - 1 : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
    have hlhs : ENNReal.ofReal α + ENNReal.ofReal α * ((S.card - 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal α * (Sgood.card : ℝ≥0∞) + ENNReal.ofReal α * (Sbad.card : ℝ≥0∞) := by
      rw [← mul_add, ← Nat.cast_add, ← hcard_split, hcard_eq, mul_add, mul_one]
    rw [hlhs]
    calc ENNReal.ofReal α * (Sgood.card : ℝ≥0∞) + ENNReal.ofReal α * (Sbad.card : ℝ≥0∞)
        ≤ ((c.latency : ℝ≥0∞) * (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T
            then (unifiedWorld dep p).latencyAt (τ.plays (unifiedWorld dep p) lookahead) r n
              * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                  - (unifiedWorld dep p).source.capture n) else 0))
          + (ENNReal.ofReal α + (c.missed : ℝ≥0∞) * (∑' k : ℕ,
              if ((unifiedWorld dep p).speaker r).out k < T
              then (missedAt plays k : ℝ≥0∞) else 0)) := add_le_add hgood_cost hbad_cost
      _ = _ := by ring
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum

/-! ### 3c. Moments, measurability, and almost-sure tameness of `outRaw` -/

/-- Phase-1 instantaneous outage arrival intensity on link `(i, j)` in regime `m`. -/
def outageRate₁ (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.outageWeight θ i j m
  let μ := w * PathSample.outageMean₁ θ i j m + (1 - w) * PathSample.outageMean₂ θ i j m
  w * PathSample.linkBlockLoad θ i j m t 1 / μ

/-- Phase-2 instantaneous outage arrival intensity on link `(i, j)` in regime `m`. -/
def outageRate₂ (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.outageWeight θ i j m
  let μ := w * PathSample.outageMean₁ θ i j m + (1 - w) * PathSample.outageMean₂ θ i j m
  (1 - w) * PathSample.linkBlockLoad θ i j m t 1 / μ

/-- Raw (untamed) regime-switched GP-modulated burst-outage work path on link `(i, j)`. -/
def outRaw (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) : Time → ℝ :=
  switchedCoxRaw (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
    (outageRate₁ θ i j) (outageRate₂ θ i j)
    (PathSample.outageMean₁ θ i j) (PathSample.outageMean₂ θ i j)
    (fun m => ω (.outageCells i j 0 m)) (fun m => ω (.outageCells i j 1 m))

private theorem outageDenom_pos (θ : HyperPaths H R) (i j : H) (m : ℤ) :
    0 < PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
        + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m := by
  have hw0 : 0 < PathSample.outageWeight θ i j m := sigmoid_pos _
  have hw1 : PathSample.outageWeight θ i j m < 1 := sigmoid_lt_one _
  have hd1 : 0 < PathSample.outageMean₁ θ i j m := PathSample.logNorm_pos _ _ _
  have hd2 : 0 < PathSample.outageMean₂ θ i j m := PathSample.logNorm_pos _ _ _
  nlinarith

private theorem linkBlockLoad_nonneg (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) (k : Fin 2) :
    0 ≤ PathSample.linkBlockLoad θ i j m t k :=
  mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (softmaxLoad_pos _ _).le

private theorem linkBlockLoad_le_quarter (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time)
    (k : Fin 2) : PathSample.linkBlockLoad θ i j m t k ≤ 1 / 4 := by
  unfold PathSample.linkBlockLoad
  have h := softmaxLoad_lt_one
    (fun l : Fin 2 =>
      if l = 0 then
        (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP θ i j 0 t)
      else
        (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP θ i j 1 t)) k
  prior_values
  linarith

private theorem outageRate₁_nonneg (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) :
    0 ≤ outageRate₁ θ i j m t :=
  div_nonneg (mul_nonneg (sigmoid_pos _).le (linkBlockLoad_nonneg θ i j m t 1))
    (outageDenom_pos θ i j m).le

private theorem outageRate₂_nonneg (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) :
    0 ≤ outageRate₂ θ i j m t :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (sigmoid_lt_one _).le)
    (linkBlockLoad_nonneg θ i j m t 1)) (outageDenom_pos θ i j m).le

private theorem outageRate₁_le (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) :
    outageRate₁ θ i j m t
      ≤ 1 / (4 * (PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
          + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m)) := by
  unfold outageRate₁
  set μ := PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
    + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m
  have hden : 0 < μ := outageDenom_pos θ i j m
  have hw1 : PathSample.outageWeight θ i j m ≤ 1 := (sigmoid_lt_one _).le
  have hbl := linkBlockLoad_le_quarter θ i j m t 1
  have hnum : PathSample.outageWeight θ i j m * PathSample.linkBlockLoad θ i j m t 1 ≤ 1 / 4 := by
    calc PathSample.outageWeight θ i j m * PathSample.linkBlockLoad θ i j m t 1
        ≤ 1 * (1 / 4) := mul_le_mul hw1 hbl (linkBlockLoad_nonneg θ i j m t 1) zero_le_one
      _ = 1 / 4 := one_mul _
  rw [div_le_iff₀ hden]
  calc PathSample.outageWeight θ i j m * PathSample.linkBlockLoad θ i j m t 1
      ≤ 1 / 4 := hnum
    _ = 1 / (4 * μ) * μ := by field_simp [hden.ne']

private theorem outageRate₂_le (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) :
    outageRate₂ θ i j m t
      ≤ 1 / (4 * (PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
          + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m)) := by
  unfold outageRate₂
  set μ := PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
    + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m
  have hden : 0 < μ := outageDenom_pos θ i j m
  have hw0 : 0 ≤ PathSample.outageWeight θ i j m := (sigmoid_pos _).le
  have hbl := linkBlockLoad_le_quarter θ i j m t 1
  have hnum : (1 - PathSample.outageWeight θ i j m) * PathSample.linkBlockLoad θ i j m t 1
      ≤ 1 / 4 := by
    calc (1 - PathSample.outageWeight θ i j m) * PathSample.linkBlockLoad θ i j m t 1
        ≤ 1 * (1 / 4) := mul_le_mul (by linarith) hbl (linkBlockLoad_nonneg θ i j m t 1) zero_le_one
      _ = 1 / 4 := one_mul _
  rw [div_le_iff₀ hden]
  calc (1 - PathSample.outageWeight θ i j m) * PathSample.linkBlockLoad θ i j m t 1
      ≤ 1 / 4 := hnum
    _ = 1 / (4 * μ) * μ := by field_simp [hden.ne']

private theorem continuous_linkGP_of_reg {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) (idx : Fin 7) :
    Continuous (PathSample.linkGP θ i j idx) :=
  (hreg.linkMod_cont i j idx).comp (continuous_id.div_const _)

private theorem continuous_linkBlockLoad_of_reg {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) (m : ℤ) (k : Fin 2) :
    Continuous fun t => PathSample.linkBlockLoad θ i j m t k := by
  unfold PathSample.linkBlockLoad softmaxLoad
  have ha : ∀ l : Fin 2, Continuous fun t =>
      if l = 0 then
        (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP θ i j 0 t)
      else
        (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
          + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP θ i j 1 t) := fun l => by
    split_ifs
    · exact continuous_const.add (continuous_const.mul
        (Streaming.continuous_tanh.comp (continuous_linkGP_of_reg hreg i j 0)))
    · exact continuous_const.add (continuous_const.mul
        (Streaming.continuous_tanh.comp (continuous_linkGP_of_reg hreg i j 1)))
  refine continuous_const.mul ((Real.continuous_exp.comp (ha k)).div ?_ ?_)
  · simp_rw [Fin.sum_univ_two]
    exact continuous_const.add
      ((Real.continuous_exp.comp (ha 0)).add (Real.continuous_exp.comp (ha 1)))
  · intro t; exact (softmaxLoad_denom_pos _).ne'

private theorem continuous_outageRate₁ {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) (m : ℤ) : Continuous (outageRate₁ θ i j m) :=
  (continuous_const.mul (continuous_linkBlockLoad_of_reg hreg i j m 1)).div_const _

private theorem continuous_outageRate₂ {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) (m : ℤ) : Continuous (outageRate₂ θ i j m) :=
  (continuous_const.mul (continuous_linkBlockLoad_of_reg hreg i j m 1)).div_const _

private theorem outageRaw_monotone (p : UnifiedSpace H R) (i j : H) :
    Monotone (outRaw (extractHyper p.1) (extractDyn p.2) i j) := by
  have hreg := extractRegular p.1 p.2
  exact switchedCoxRaw_monotone (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le
    (fun m => continuous_outageRate₁ hreg i j m)
    (fun m => continuous_outageRate₂ hreg i j m)
    (outageRate₁_nonneg _ i j) (outageRate₂_nonneg _ i j)
    (outageRate₁_le _ i j) (outageRate₂_le _ i j)
    (fun m => (PathSample.logNorm_pos _ _ _).le)
    (fun m => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.outage_zero i j 0 m) (fun m => hreg.outage_zero i j 1 m)
    (fun m => hreg.outage_mono i j 0 m) (fun m => hreg.outage_mono i j 1 m)

private theorem outage_eq_outageRaw_of_tame (p : UnifiedSpace H R) (i j : H)
    (ht : Tame (outRaw (extractHyper p.1) (extractDyn p.2) i j)) :
    PathSample.outage (extractHyper p.1) (extractDyn p.2) i j
      = outRaw (extractHyper p.1) (extractDyn p.2) i j :=
  switchedCox_eq_raw ht (outageRaw_monotone p i j)

/-! #### Measurability of `regimeCumIntensity` and `outRaw` -/

private theorem measurable_intervalIntegral_nonneg {α : Type*} [MeasurableSpace α]
    {f : α × ℝ → ℝ} (hf : Measurable f) (hnn : ∀ a u, 0 ≤ f (a, u)) :
    Measurable fun q : α × ℝ => ∫ u in (0 : ℝ)..q.2, f (q.1, u) := by
  let gpos : (α × ℝ) × ℝ → ℝ≥0∞ := fun z =>
    if 0 < z.2 ∧ z.2 ≤ z.1.2 then ENNReal.ofReal (f (z.1.1, z.2)) else 0
  have hgpos : Measurable gpos := by
    have hset : MeasurableSet {z : (α × ℝ) × ℝ | 0 < z.2 ∧ z.2 ≤ z.1.2} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    exact Measurable.ite hset
      (ENNReal.measurable_ofReal.comp
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
      measurable_const
  let gneg : (α × ℝ) × ℝ → ℝ≥0∞ := fun z =>
    if z.1.2 < z.2 ∧ z.2 ≤ 0 then ENNReal.ofReal (f (z.1.1, z.2)) else 0
  have hgneg : Measurable gneg := by
    have hset : MeasurableSet {z : (α × ℝ) × ℝ | z.1.2 < z.2 ∧ z.2 ≤ 0} :=
      (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    exact Measurable.ite hset
      (ENNReal.measurable_ofReal.comp
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
      measurable_const
  have hpos : Measurable fun q : α × ℝ => (∫⁻ u : ℝ, gpos (q, u) ∂volume).toReal :=
    ENNReal.measurable_toReal.comp (Measurable.lintegral_prod_right' hgpos)
  have hneg : Measurable fun q : α × ℝ => -(∫⁻ u : ℝ, gneg (q, u) ∂volume).toReal :=
    Measurable.neg (ENNReal.measurable_toReal.comp (Measurable.lintegral_prod_right' hgneg))
  have heq : (fun q : α × ℝ => ∫ u in (0 : ℝ)..q.2, f (q.1, u))
      = fun q : α × ℝ =>
        if 0 ≤ q.2 then (∫⁻ u : ℝ, gpos (q, u) ∂volume).toReal
        else -(∫⁻ u : ℝ, gneg (q, u) ∂volume).toReal := by
    funext ⟨a, t⟩
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, intervalIntegral.integral_of_le ht]
      have hf_m : Measurable fun u => f (a, u) := hf.comp (measurable_const.prodMk measurable_id)
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnn a))
        hf_m.aestronglyMeasurable, ← lintegral_indicator measurableSet_Ioc]
      congr 1; refine lintegral_congr fun u => ?_
      dsimp only [gpos]
      by_cases hu : u ∈ Set.Ioc 0 t
      · simp [hu.1, hu.2]
      · have hnot : ¬ (0 < u ∧ u ≤ t) := fun h => hu h
        simp [hnot]
    · rw [ite_eq_right ht, intervalIntegral.integral_of_ge (le_of_not_ge ht)]
      have hf_m : Measurable fun u => f (a, u) := hf.comp (measurable_const.prodMk measurable_id)
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnn a))
        hf_m.aestronglyMeasurable, ← lintegral_indicator measurableSet_Ioc]
      congr 2; refine lintegral_congr fun u => ?_
      dsimp only [gneg]
      by_cases hu : u ∈ Set.Ioc t 0
      · simp [hu.1, hu.2]
      · have hnot : ¬ (t < u ∧ u ≤ 0) := fun h => hu h
        simp [hnot]
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd) hpos hneg

private theorem measurable_linkRegime_uncurry (i j : H) :
    Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.linkRegime (extractHyper q.1.1) i j q.2 := by
  have hrate : Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.linkSwRate (extractHyper q.1.1) i j := by
    unfold PathSample.linkSwRate PathSample.logNorm
    exact Real.continuous_exp.measurable.comp (measurable_const.add
      (measurable_const.mul ((measurable_pi_apply (HyperCoord.swLinkRateG i j)).comp
        (measurable_fst.comp measurable_fst))))
  have hsw : Measurable fun q : UnifiedSpace H R × Time =>
      pausedPath (q.1.1 (HyperCoord.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper q.1.1) i j * q.2) :=
    measurable_pausedPath_uncurry.comp
      (((measurable_pi_apply (HyperCoord.swLinkCells i j)).comp
        (measurable_fst.comp measurable_fst)).prodMk (hrate.mul measurable_snd))
  exact Int.measurable_floor.comp hsw

private theorem measurable_linkGP_uncurry (i j : H) (idx : Fin 7) :
    Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.linkGP (extractHyper q.1.1) i j idx q.2 := by
  have hτ : Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.logNorm (Real.log 120) (3 / 5) (q.1.1 (.linkModTimeG i j idx)) := by
    unfold PathSample.logNorm
    exact Real.continuous_exp.measurable.comp (measurable_const.add
      (measurable_const.mul ((measurable_pi_apply (HyperCoord.linkModTimeG i j idx)).comp
        (measurable_fst.comp measurable_fst))))
  exact measurable_stationaryPath_uncurry.comp
    (((measurable_pi_apply (HyperCoord.linkModGP i j idx)).comp
      (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.div hτ))

private theorem measurable_xiPairNet (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.xiPairNet (extractHyper p.1) i j := by
  show Measurable fun p : UnifiedSpace H R =>
    max ((4 / 5) * p.1 .xiGlobalNet + (3 / 5) * p.1 (.xiHostNet i))
      ((4 / 5) * p.1 .xiGlobalNet + (3 / 5) * p.1 (.xiHostNet j))
  have hg : Measurable fun p : UnifiedSpace H R => (4 / 5 : ℝ) * p.1 .xiGlobalNet :=
    measurable_const.mul ((measurable_pi_apply HyperCoord.xiGlobalNet).comp measurable_fst)
  exact (hg.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.xiHostNet i)).comp measurable_fst))).max
    (hg.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.xiHostNet j)).comp measurable_fst)))

private theorem measurable_outageRate₁_uncurry (i j : H) (m : ℤ) :
    Measurable fun q : UnifiedSpace H R × Time =>
      outageRate₁ (extractHyper q.1.1) i j m q.2 := by
  have hwn : Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.xiPairNet (extractHyper q.1.1) i j :=
    (measurable_xiPairNet i j).comp measurable_fst
  have hp : ∀ k : Fin 30, Measurable fun q : UnifiedSpace H R × Time =>
      q.1.1 (.linkRegimeParam i j k m) := fun k =>
    (measurable_pi_apply (HyperCoord.linkRegimeParam i j k m)).comp
      (measurable_fst.comp measurable_fst)
  have hw : Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.outageWeight (extractHyper q.1.1) i j m :=
    measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul hwn)).add
      (measurable_const.mul (hp 9)))
  have hd1 : Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.outageMean₁ (extractHyper q.1.1) i j m :=
    Real.continuous_exp.measurable.comp ((measurable_const.add (measurable_const.mul hwn)).add
      (measurable_const.mul (hp 7)))
  have hd2 : Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.outageMean₂ (extractHyper q.1.1) i j m :=
    Real.continuous_exp.measurable.comp ((measurable_const.add (measurable_const.mul hwn)).add
      (measurable_const.mul (hp 8)))
  have hload : Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.linkBlockLoad (extractHyper q.1.1) i j m q.2 1 := by
    have ha0 : Measurable fun q : UnifiedSpace H R × Time =>
        (-6 + (7 / 5) * PathSample.xiPairNet (extractHyper q.1.1) i j
            + (2 / 5) * q.1.1 (.linkRegimeParam i j 0 m))
          + sigmoid ((1 / 2) * q.1.1 (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP (extractHyper q.1.1) i j 0 q.2) :=
      ((measurable_const.add (measurable_const.mul hwn)).add (measurable_const.mul (hp 0))).add
        ((measurable_sigmoid.comp (measurable_const.mul (hp 1))).mul
          (Streaming.continuous_tanh.measurable.comp (measurable_linkGP_uncurry i j 0)))
    have ha1 : Measurable fun q : UnifiedSpace H R × Time =>
        (-7 + 2 * PathSample.xiPairNet (extractHyper q.1.1) i j
            + (2 / 5) * q.1.1 (.linkRegimeParam i j 2 m))
          + sigmoid ((1 / 2) * q.1.1 (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP (extractHyper q.1.1) i j 1 q.2) :=
      ((measurable_const.add (measurable_const.mul hwn)).add (measurable_const.mul (hp 2))).add
        ((measurable_sigmoid.comp (measurable_const.mul (hp 3))).mul
          (Streaming.continuous_tanh.measurable.comp (measurable_linkGP_uncurry i j 1)))
    have hsm : (fun q : UnifiedSpace H R × Time =>
          PathSample.linkBlockLoad (extractHyper q.1.1) i j m q.2 1)
        = fun q => (1 / 4) * (Real.exp (
            (-7 + 2 * PathSample.xiPairNet (extractHyper q.1.1) i j
                + (2 / 5) * q.1.1 (.linkRegimeParam i j 2 m))
              + sigmoid ((1 / 2) * q.1.1 (.linkRegimeParam i j 3 m))
                  * Real.tanh (PathSample.linkGP (extractHyper q.1.1) i j 1 q.2))
          / (1 + (Real.exp (
              (-6 + (7 / 5) * PathSample.xiPairNet (extractHyper q.1.1) i j
                  + (2 / 5) * q.1.1 (.linkRegimeParam i j 0 m))
                + sigmoid ((1 / 2) * q.1.1 (.linkRegimeParam i j 1 m))
                    * Real.tanh (PathSample.linkGP (extractHyper q.1.1) i j 0 q.2))
            + Real.exp (
              (-7 + 2 * PathSample.xiPairNet (extractHyper q.1.1) i j
                  + (2 / 5) * q.1.1 (.linkRegimeParam i j 2 m))
                + sigmoid ((1 / 2) * q.1.1 (.linkRegimeParam i j 3 m))
                    * Real.tanh (PathSample.linkGP (extractHyper q.1.1) i j 1 q.2))))) := by
      funext q
      unfold PathSample.linkBlockLoad softmaxLoad
      simp +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior, Fin.sum_univ_two, extractHyper, extractHyperCoord]
    rw [hsm]
    exact measurable_const.mul ((Real.continuous_exp.measurable.comp ha1).div
      (measurable_const.add ((Real.continuous_exp.measurable.comp ha0).add
        (Real.continuous_exp.measurable.comp ha1))))
  exact (hw.mul hload).div ((hw.mul hd1).add ((measurable_const.sub hw).mul hd2))

private theorem measurable_outageRate₂_uncurry (i j : H) (m : ℤ) :
    Measurable fun q : UnifiedSpace H R × Time =>
      outageRate₂ (extractHyper q.1.1) i j m q.2 := by
  have hwn : Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.xiPairNet (extractHyper q.1.1) i j :=
    (measurable_xiPairNet i j).comp measurable_fst
  have hp9 : Measurable fun q : UnifiedSpace H R × Time => q.1.1 (.linkRegimeParam i j 9 m) :=
    (measurable_pi_apply (HyperCoord.linkRegimeParam i j 9 m)).comp
      (measurable_fst.comp measurable_fst)
  have hw : Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.outageWeight (extractHyper q.1.1) i j m :=
    measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul hwn)).add
      (measurable_const.mul hp9))
  have heq : (fun q : UnifiedSpace H R × Time => outageRate₂ (extractHyper q.1.1) i j m q.2)
      = fun q => (1 - PathSample.outageWeight (extractHyper q.1.1) i j m)
          / PathSample.outageWeight (extractHyper q.1.1) i j m
          * outageRate₁ (extractHyper q.1.1) i j m q.2 := by
    funext q
    unfold outageRate₁ outageRate₂
    have hw0 : PathSample.outageWeight (extractHyper q.1.1) i j m ≠ 0 := (sigmoid_pos _).ne'
    field_simp [hw0]
  rw [heq]
  exact ((measurable_const.sub hw).div hw).mul (measurable_outageRate₁_uncurry i j m)

private theorem measurable_outageCumIntensity₁_uncurry (i j : H) (m : ℤ) :
    Measurable fun q : UnifiedSpace H R × Time =>
      regimeCumIntensity (extractHyper q.1.1 (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper q.1.1) i j)
        (outageRate₁ (extractHyper q.1.1) i j) m q.2 := by
  let F : UnifiedSpace H R × Time → ℝ := fun q =>
    if PathSample.linkRegime (extractHyper q.1.1) i j q.2 = m
    then outageRate₁ (extractHyper q.1.1) i j m q.2 else 0
  have hFm : Measurable F :=
    Measurable.ite ((measurable_linkRegime_uncurry i j) (measurableSet_singleton m))
      (measurable_outageRate₁_uncurry i j m) measurable_const
  have hFnn : ∀ p u, 0 ≤ F (p, u) := fun p u => by
    dsimp only [F]; split_ifs; exact outageRate₁_nonneg _ i j m u; exact le_rfl
  exact measurable_intervalIntegral_nonneg hFm hFnn

private theorem measurable_outageCumIntensity₂_uncurry (i j : H) (m : ℤ) :
    Measurable fun q : UnifiedSpace H R × Time =>
      regimeCumIntensity (extractHyper q.1.1 (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper q.1.1) i j)
        (outageRate₂ (extractHyper q.1.1) i j) m q.2 := by
  let F : UnifiedSpace H R × Time → ℝ := fun q =>
    if PathSample.linkRegime (extractHyper q.1.1) i j q.2 = m
    then outageRate₂ (extractHyper q.1.1) i j m q.2 else 0
  have hFm : Measurable F :=
    Measurable.ite ((measurable_linkRegime_uncurry i j) (measurableSet_singleton m))
      (measurable_outageRate₂_uncurry i j m) measurable_const
  have hFnn : ∀ p u, 0 ≤ F (p, u) := fun p u => by
    dsimp only [F]; split_ifs; exact outageRate₂_nonneg _ i j m u; exact le_rfl
  exact measurable_intervalIntegral_nonneg hFm hFnn

private theorem extractDyn_outageCells_eq (ω : DynSpace H R) (i j : H) (ph : Fin 2) (m : ℤ) :
    extractDyn ω (.outageCells i j ph m) = pausedPath (ω (.outageCells i j ph m)) := rfl

private theorem measurable_outageRaw_term (i j : H) (m : ℤ) (t : Time) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.outageMean₁ (extractHyper p.1) i j m
          * extractDyn p.2 (.outageCells i j 0 m)
              (regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
                (PathSample.linkSwRate (extractHyper p.1) i j)
                (outageRate₁ (extractHyper p.1) i j) m t)
        + PathSample.outageMean₂ (extractHyper p.1) i j m
          * extractDyn p.2 (.outageCells i j 1 m)
              (regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
                (PathSample.linkSwRate (extractHyper p.1) i j)
                (outageRate₂ (extractHyper p.1) i j) m t) := by
  have hwn : Measurable fun p : UnifiedSpace H R =>
      PathSample.xiPairNet (extractHyper p.1) i j :=
    measurable_xiPairNet (H := H) (R := R) i j
  have hd1 : Measurable fun p : UnifiedSpace H R =>
      PathSample.outageMean₁ (extractHyper p.1) i j m := by
    have heq : (fun p : UnifiedSpace H R => PathSample.outageMean₁ (extractHyper p.1) i j m)
        = fun p => Real.exp ((Real.log (30 / 1000)
            + (2 / 5) * PathSample.xiPairNet (extractHyper p.1) i j)
            + (2 / 5) * p.1 (.linkRegimeParam i j 7 m)) := funext fun _ => rfl
    rw [heq]
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul hwn)).add
        (measurable_const.mul ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 7 m)).comp
          measurable_fst)))
  have hd2 : Measurable fun p : UnifiedSpace H R =>
      PathSample.outageMean₂ (extractHyper p.1) i j m := by
    have heq : (fun p : UnifiedSpace H R => PathSample.outageMean₂ (extractHyper p.1) i j m)
        = fun p => Real.exp ((Real.log (220 / 1000)
            + (2 / 5) * PathSample.xiPairNet (extractHyper p.1) i j)
            + (2 / 5) * p.1 (.linkRegimeParam i j 8 m)) := funext fun _ => rfl
    rw [heq]
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul hwn)).add
        (measurable_const.mul ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 8 m)).comp
          measurable_fst)))
  have hI1 := (measurable_outageCumIntensity₁_uncurry (H := H) (R := R) i j m).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : UnifiedSpace H R => t))
  have hI2 := (measurable_outageCumIntensity₂_uncurry (H := H) (R := R) i j m).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : UnifiedSpace H R => t))
  simp_rw [extractDyn_outageCells_eq]
  have hp1 := measurable_pausedPath_uncurry.comp
    (((measurable_pi_apply (DynCoord.outageCells (R := R) i j 0 m)).comp measurable_snd).prodMk hI1)
  have hp2 := measurable_pausedPath_uncurry.comp
    (((measurable_pi_apply (DynCoord.outageCells (R := R) i j 1 m)).comp measurable_snd).prodMk hI2)
  exact (hd1.mul hp1).add (hd2.mul hp2)

private theorem outageRaw_eq_sum_idx (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) (t : Time) :
    outRaw θ ω i j t
      = ∑ m ∈ Finset.Icc (min 0 (PathSample.linkRegime θ i j t))
          (max 0 (PathSample.linkRegime θ i j t)),
          (PathSample.outageMean₁ θ i j m
              * ω (.outageCells i j 0 m)
                  (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
                    (outageRate₁ θ i j) m t)
            + PathSample.outageMean₂ θ i j m
              * ω (.outageCells i j 1 m)
                  (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
                    (outageRate₂ θ i j) m t)) := rfl

private theorem measurable_of_int_indexed {α : Type*} [MeasurableSpace α]
    {idx : α → ℤ} (hidx : Measurable idx)
    {g : ℤ → α → ℝ} (hg : ∀ k, Measurable (g k)) :
    Measurable fun a => g (idx a) a := by
  have hg_prod : Measurable fun q : ℤ × α => g q.1 q.2 := by
    intro s hs
    have hpre : (fun q : ℤ × α => g q.1 q.2) ⁻¹' s = ⋃ k : ℤ, ({k} : Set ℤ) ×ˢ (g k ⁻¹' s) := by
      ext ⟨k, a⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun k => (measurableSet_singleton k).prod (hg k hs)
  exact hg_prod.comp (hidx.prodMk measurable_id)

private theorem measurable_linkRegime_comp (i j : H) {t : UnifiedSpace H R → Time}
    (ht : Measurable t) :
    Measurable fun p : UnifiedSpace H R => PathSample.linkRegime (extractHyper p.1) i j (t p) := by
  have hrate : Measurable fun p : UnifiedSpace H R =>
      PathSample.linkSwRate (extractHyper p.1) i j := by
    unfold PathSample.linkSwRate PathSample.logNorm
    exact Real.continuous_exp.measurable.comp (measurable_const.add
      (measurable_const.mul ((measurable_pi_apply (HyperCoord.swLinkRateG i j)).comp
        measurable_fst)))
  exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
    (((measurable_pi_apply (HyperCoord.swLinkCells i j)).comp measurable_fst).prodMk
      (hrate.mul ht)))

private theorem measurable_outageRaw_at (i j : H) (t : Time) :
    Measurable fun p : UnifiedSpace H R => outRaw (extractHyper p.1) (extractDyn p.2) i j t := by
  have hidx : Measurable fun p : UnifiedSpace H R =>
      PathSample.linkRegime (extractHyper p.1) i j t :=
    measurable_linkRegime_comp i j measurable_const
  have heq : (fun p : UnifiedSpace H R => outRaw (extractHyper p.1) (extractDyn p.2) i j t)
      = fun p => ∑ m ∈ Finset.Icc (min 0 (PathSample.linkRegime (extractHyper p.1) i j t))
          (max 0 (PathSample.linkRegime (extractHyper p.1) i j t)),
          (PathSample.outageMean₁ (extractHyper p.1) i j m
              * extractDyn p.2 (.outageCells i j 0 m)
                  (regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
                    (PathSample.linkSwRate (extractHyper p.1) i j)
                    (outageRate₁ (extractHyper p.1) i j) m t)
            + PathSample.outageMean₂ (extractHyper p.1) i j m
              * extractDyn p.2 (.outageCells i j 1 m)
                  (regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
                    (PathSample.linkSwRate (extractHyper p.1) i j)
                    (outageRate₂ (extractHyper p.1) i j) m t)) :=
    funext fun p => outageRaw_eq_sum_idx (extractHyper p.1) (extractDyn p.2) i j t
  rw [heq]
  exact measurable_of_int_indexed hidx fun k =>
    Finset.measurable_sum (Finset.Icc (min 0 k) (max 0 k)) fun m _ =>
      measurable_outageRaw_term i j m t

private theorem measurableSet_tame_outageRaw (i j : H) :
    MeasurableSet {p : UnifiedSpace H R |
      Tame (outRaw (extractHyper p.1) (extractDyn p.2) i j)} := by
  have heq : {p : UnifiedSpace H R |
        Tame (outRaw (extractHyper p.1) (extractDyn p.2) i j)}
      = ⋃ B : ℕ, ⋂ n : ℕ, {p : UnifiedSpace H R |
          outRaw (extractHyper p.1) (extractDyn p.2) i j 0
            - outRaw (extractHyper p.1) (extractDyn p.2) i j (-(n : ℝ)) - (n : ℝ)
            ≤ (B : ℝ)} := by
    ext p; simp [Tame]
  rw [heq]
  exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
    measurableSet_le
      (((measurable_outageRaw_at i j 0).sub (measurable_outageRaw_at i j (-(n : ℝ)))).sub
        measurable_const) measurable_const

/-! #### Exact moments of `unitExp` and `pauseLaw c unitExp` -/

private theorem unitExp_lintegral_pow (p : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((max 0 x) ^ p) ∂unitExp = ENNReal.ofReal (p.factorial : ℝ) := by
  unfold unitExp expMeasure gammaMeasure
  have hm1 : AEMeasurable (gammaPDF 1 1) volume :=
    ((measurable_gammaPDFReal 1 1).ennreal_ofReal : Measurable (gammaPDF 1 1)).aemeasurable
  have hm2 : AEMeasurable (fun x : ℝ => ENNReal.ofReal ((max 0 x) ^ p)) volume :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.max measurable_id).pow_const p)).aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hm1 hm2]
  have hpt : ∀ x : ℝ, gammaPDF 1 1 x * ENNReal.ofReal ((max 0 x) ^ p)
      = ENNReal.ofReal (p.factorial : ℝ) * gammaPDF ((p : ℝ) + 1) 1 x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [max_eq_right hx, Real.Gamma_nat_eq_factorial p]
      simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul,
        add_sub_cancel_right, Real.rpow_natCast]
      have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      field_simp [hfac]
    · have hlt : x < 0 := not_le.mp hx
      rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp only [Pi.mul_apply, hpt]
  have hm3 : Measurable (gammaPDF ((p : ℝ) + 1) 1) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [lintegral_const_mul _ hm3, lintegral_gammaPDF_eq_one (by positivity) zero_lt_one, mul_one]

private theorem sumLaw_isProbabilityMeasure (F : Measure ℝ) [IsProbabilityMeasure F] (n : ℕ) :
    IsProbabilityMeasure (sumLaw F n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  | succ n ih =>
    have : IsProbabilityMeasure (sumLaw F n) := ih
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
    refine ⟨?_⟩
    change (((sumLaw F n).prod F).map fun p : ℝ × ℝ => p.1 + p.2) Set.univ = 1
    rw [Measure.map_apply hadd MeasurableSet.univ, Set.preimage_univ, measure_univ]

private theorem pauseLaw_isProbabilityMeasure (c : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (pauseLaw c F) := by
  refine ⟨?_⟩
  unfold pauseLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ, (poissonMeasure c {n} • sumLaw F n) Set.univ
      = ENNReal.ofReal (Real.exp (-c) * (c : ℝ) ^ n / (n.factorial : ℝ)) := by
    intro n
    have : IsProbabilityMeasure (sumLaw F n) := sumLaw_isProbabilityMeasure F n
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one, poissonMeasure_singleton]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (hasSum_one_poissonMeasure c).summable,
    (hasSum_one_poissonMeasure c).tsum_eq, ENNReal.ofReal_one]

private theorem sumLaw_unitExp_ae_nonneg (n : ℕ) : ∀ᵐ x ∂sumLaw unitExp n, 0 ≤ x := by
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
    have : IsProbabilityMeasure (sumLaw unitExp n) := sumLaw_isProbabilityMeasure unitExp n
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
    change ∀ᵐ x ∂((sumLaw unitExp n).prod unitExp).map (fun p : ℝ × ℝ => p.1 + p.2), 0 ≤ x
    rw [ae_map_iff hadd.aemeasurable (measurableSet_Ici : MeasurableSet {x : ℝ | 0 ≤ x})]
    have hprod : ∀ᵐ p : ℝ × ℝ ∂(sumLaw unitExp n).prod unitExp, 0 ≤ p.1 ∧ 0 ≤ p.2 :=
      (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => 0 ≤ p.1 ∧ 0 ≤ p.2)
        ((measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_const measurable_snd))).mpr
        (ih.mono fun x hx => unitExp_ae_nonneg.mono fun y hy => ⟨hx, hy⟩)
    exact hprod.mono fun p hp => add_nonneg hp.1 hp.2

private theorem sumLaw_unitExp_lintegral_id (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal x ∂sumLaw unitExp n = ENNReal.ofReal (n : ℝ) := by
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
    have : IsProbabilityMeasure (sumLaw unitExp n) := sumLaw_isProbabilityMeasure unitExp n
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
    have h1 : ∫⁻ y, ENNReal.ofReal y ∂unitExp = ENNReal.ofReal 1 := by
      have hc : (fun y : ℝ => ENNReal.ofReal y) =ᵐ[unitExp]
          fun y => ENNReal.ofReal ((max 0 y) ^ 1) :=
        unitExp_ae_nonneg.mono fun y hy => by dsimp only; rw [pow_one, max_eq_right hy]
      rw [lintegral_congr_ae hc, unitExp_lintegral_pow 1]; simp
    change ∫⁻ z, ENNReal.ofReal z
      ∂((sumLaw unitExp n).prod unitExp).map (fun p : ℝ × ℝ => p.1 + p.2) = _
    rw [lintegral_map ENNReal.measurable_ofReal hadd,
      lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + p.2))
        (ENNReal.measurable_ofReal.comp hadd).aemeasurable]
    have hinner : ∀ᵐ x ∂sumLaw unitExp n,
        ∫⁻ y, ENNReal.ofReal (x + y) ∂unitExp = ENNReal.ofReal x + ENNReal.ofReal 1 := by
      filter_upwards [sumLaw_unitExp_ae_nonneg n] with x hx
      have hadd' : (fun y : ℝ => ENNReal.ofReal (x + y))
          =ᵐ[unitExp] fun y => ENNReal.ofReal x + ENNReal.ofReal y :=
        unitExp_ae_nonneg.mono fun y hy => ENNReal.ofReal_add hx hy
      rw [lintegral_congr_ae hadd', lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one, h1]
    rw [lintegral_congr_ae hinner, lintegral_add_right _ measurable_const, ih, lintegral_const,
      measure_univ, mul_one, ← ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]
    push_cast; rfl

private theorem sumLaw_unitExp_lintegral_sq (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂sumLaw unitExp n
      = ENNReal.ofReal ((n : ℝ) * ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
    have : IsProbabilityMeasure (sumLaw unitExp n) := sumLaw_isProbabilityMeasure unitExp n
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
    have hsq_m : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 2) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
    have h1 : ∫⁻ y, ENNReal.ofReal y ∂unitExp = ENNReal.ofReal 1 := by
      have hc : (fun y : ℝ => ENNReal.ofReal y) =ᵐ[unitExp]
          fun y => ENNReal.ofReal ((max 0 y) ^ 1) :=
        unitExp_ae_nonneg.mono fun y hy => by dsimp only; rw [pow_one, max_eq_right hy]
      rw [lintegral_congr_ae hc, unitExp_lintegral_pow 1]; simp
    have h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂unitExp = ENNReal.ofReal 2 := by
      have hc : (fun y : ℝ => ENNReal.ofReal (y ^ 2)) =ᵐ[unitExp]
          fun y => ENNReal.ofReal ((max 0 y) ^ 2) :=
        unitExp_ae_nonneg.mono fun y hy => by dsimp only; rw [max_eq_right hy]
      rw [lintegral_congr_ae hc, unitExp_lintegral_pow 2]; norm_num [Nat.factorial]
    change ∫⁻ z, ENNReal.ofReal (z ^ 2)
      ∂((sumLaw unitExp n).prod unitExp).map (fun p : ℝ × ℝ => p.1 + p.2) = _
    rw [lintegral_map hsq_m hadd,
      lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 + p.2) ^ 2))
        (hsq_m.comp hadd).aemeasurable]
    have hinner : ∀ᵐ x ∂sumLaw unitExp n,
        ∫⁻ y, ENNReal.ofReal ((x + y) ^ 2) ∂unitExp
          = ENNReal.ofReal (x ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal x + ENNReal.ofReal 2 := by
      filter_upwards [sumLaw_unitExp_ae_nonneg n] with x hx
      have hsq : (fun y : ℝ => ENNReal.ofReal ((x + y) ^ 2))
          =ᵐ[unitExp] fun y => ENNReal.ofReal (x ^ 2)
            + (ENNReal.ofReal 2 * ENNReal.ofReal x * ENNReal.ofReal y
              + ENNReal.ofReal (y ^ 2)) := by
        filter_upwards [unitExp_ae_nonneg] with y hy
        rw [show (x + y) ^ 2 = x ^ 2 + (2 * x * y + y ^ 2) by ring,
          ENNReal.ofReal_add (sq_nonneg x) (by positivity),
          ENNReal.ofReal_add (by positivity) (sq_nonneg y),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
      have hm_lin :
          Measurable fun y : ℝ => ENNReal.ofReal 2 * ENNReal.ofReal x * ENNReal.ofReal y :=
        measurable_const.mul ENNReal.measurable_ofReal
      rw [lintegral_congr_ae hsq, lintegral_add_left measurable_const,
        lintegral_add_left hm_lin,
        lintegral_const, lintegral_const_mul _ ENNReal.measurable_ofReal, measure_univ, mul_one,
        h1, h2, ENNReal.ofReal_one, mul_one, add_assoc]
    rw [lintegral_congr_ae hinner, lintegral_add_right _ measurable_const, lintegral_add_left hsq_m,
      lintegral_const_mul _ ENNReal.measurable_ofReal, ih, sumLaw_unitExp_lintegral_id n,
      lintegral_const, measure_univ, mul_one,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    congr 1; push_cast; ring

private theorem hasSum_mul_succ_poisson (c : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-c) * (c : ℝ) ^ n / (n.factorial : ℝ)
      * ((n : ℝ) * ((n : ℝ) + 1))) ((c : ℝ) ^ 2 + 2 * (c : ℝ)) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  have h1 := hasSum_natCast_poisson c
  have h2 := (hasSum_one_poissonMeasure c).mul_right (2 : ℝ)
  have h3 := (h1.add h2).mul_left (c : ℝ)
  convert h3 using 1
  · funext k; rw [Nat.factorial_succ]; push_cast; field_simp; ring
  · simp; ring

private theorem pauseLaw_unitExp_ae_nonneg (c : ℝ≥0) : ∀ᵐ x ∂pauseLaw c unitExp, 0 ≤ x := by
  unfold pauseLaw
  have hmeas : MeasurableSet {a : ℝ | ¬ 0 ≤ a} :=
    (measurableSet_le measurable_const measurable_id).compl
  rw [ae_iff, Measure.sum_apply _ hmeas]
  refine tsum_eq_zero_iff.mpr fun n => ?_
  simp only [smul_apply, smul_eq_mul]
  have h0 : sumLaw unitExp n {a : ℝ | ¬ 0 ≤ a} = 0 := ae_iff.mp (sumLaw_unitExp_ae_nonneg n)
  rw [h0, mul_zero]

private theorem pauseLaw_unitExp_lintegral_id (c : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal x ∂pauseLaw c unitExp = ENNReal.ofReal (c : ℝ) := by
  unfold pauseLaw
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, sumLaw_unitExp_lintegral_id]
  have hterm : ∀ n : ℕ, poissonMeasure c {n} * ENNReal.ofReal (n : ℝ)
      = ENNReal.ofReal (Real.exp (-c) * (c : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)) := fun n => by
    rw [poissonMeasure_singleton, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hasSum_natCast_poisson c).summable,
    (hasSum_natCast_poisson c).tsum_eq]

private theorem pauseLaw_unitExp_lintegral_sq (c : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂pauseLaw c unitExp
      = ENNReal.ofReal ((c : ℝ) ^ 2 + 2 * (c : ℝ)) := by
  unfold pauseLaw
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, sumLaw_unitExp_lintegral_sq]
  have hterm : ∀ n : ℕ,
      poissonMeasure c {n} * ENNReal.ofReal ((n : ℝ) * ((n : ℝ) + 1))
      = ENNReal.ofReal (Real.exp (-c) * (c : ℝ) ^ n / (n.factorial : ℝ)
          * ((n : ℝ) * ((n : ℝ) + 1))) := fun n => by
    rw [poissonMeasure_singleton, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (hasSum_mul_succ_poisson c).summable,
    (hasSum_mul_succ_poisson c).tsum_eq]

private theorem pauseLaw_unitExp_integrable_id (c : ℝ≥0) :
    Integrable (fun x : ℝ => x) (pauseLaw c unitExp) := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (pauseLaw_unitExp_ae_nonneg c),
    pauseLaw_unitExp_lintegral_id c]
  exact ENNReal.ofReal_lt_top

private theorem pauseLaw_unitExp_integrable_sq (c : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (pauseLaw c unitExp) := by
  refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall sq_nonneg),
    pauseLaw_unitExp_lintegral_sq c]
  exact ENNReal.ofReal_lt_top

private theorem pauseLaw_unitExp_integral_id (c : ℝ≥0) :
    ∫ x, x ∂pauseLaw c unitExp = (c : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (pauseLaw_unitExp_ae_nonneg c)
      measurable_id.aestronglyMeasurable,
    pauseLaw_unitExp_lintegral_id c, ENNReal.toReal_ofReal c.coe_nonneg]

private theorem pauseLaw_unitExp_integral_sq (c : ℝ≥0) :
    ∫ x, x ^ 2 ∂pauseLaw c unitExp = (c : ℝ) ^ 2 + 2 * (c : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall sq_nonneg)
      (measurable_id.pow_const 2).aestronglyMeasurable,
    pauseLaw_unitExp_lintegral_sq c, ENNReal.toReal_ofReal (by positivity)]

private theorem pauseLaw_unitExp_integral_sq_sub (c : ℝ≥0) :
    ∫ x, (x - (c : ℝ)) ^ 2 ∂pauseLaw c unitExp = 2 * (c : ℝ) := by
  have _ : IsProbabilityMeasure (pauseLaw c unitExp) := pauseLaw_isProbabilityMeasure c unitExp
  have h1 := pauseLaw_unitExp_integrable_id c
  have h2 := pauseLaw_unitExp_integrable_sq c
  have hsub : Integrable (fun x : ℝ => x ^ 2 - (2 * (c : ℝ)) * x) (pauseLaw c unitExp) :=
    h2.sub (h1.const_mul _)
  have hexp : (fun x : ℝ => (x - (c : ℝ)) ^ 2)
      = fun x => (x ^ 2 - (2 * (c : ℝ)) * x) + (c : ℝ) ^ 2 := by
    funext x; ring
  rw [hexp, integral_add hsub (integrable_const _),
    integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const,
    pauseLaw_unitExp_integral_sq, pauseLaw_unitExp_integral_id]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  ring

private theorem summable_one_div_succ_sq :
    Summable fun m : ℕ => (1 : ℝ) / (((m : ℝ) + 1) ^ 2) := by
  have hstep : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), (1 : ℝ) / (((m : ℝ) + 1) ^ 2)
      ≤ 2 - 1 / ((k : ℝ) + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2
          ≤ 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        have hp1 : 0 < (k : ℝ) + 1 := by positivity
        have hp2 : 0 < (k : ℝ) + 1 + 1 := by positivity
        rw [div_sub_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  refine summable_of_sum_range_le (c := (2 : ℝ)) (fun m => by positivity) fun n => ?_
  cases n with
  | zero => norm_num
  | succ k =>
    have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith [hstep k]

/-! #### Variance of finite independent sums on `Measure.infinitePi` and `ae_tame_outageRaw` -/

private theorem integral_sq_sum_indep_infinitePi {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ι) (f : (i : ι) → α i → ℝ)
    (hf_m : ∀ i ∈ S, Measurable (f i))
    (hf_sq : ∀ i ∈ S, Integrable (fun x => (f i x) ^ 2) (μ i))
    (hf_mean : ∀ i ∈ S, ∫ x, f i x ∂(μ i) = 0) :
    ∫ ω, (∑ i ∈ S, f i (ω i)) ^ 2 ∂(Measure.infinitePi μ)
      = ∑ i ∈ S, ∫ x, (f i x) ^ 2 ∂(μ i) := by
  have hlp : ∀ i ∈ S, MemLp (fun ω : (j : ι) → α j => f i (ω i)) 2 (Measure.infinitePi μ) := by
    intro i hi
    have hmp := measurePreserving_eval_infinitePi μ i
    have hsq' : Integrable (fun ω : (j : ι) → α j => (f i (ω i)) ^ 2) (Measure.infinitePi μ) :=
      hmp.integrable_comp_of_integrable (hf_sq i hi)
    exact (memLp_two_iff_integrable_sq
      ((hf_m i hi).comp (measurable_pi_apply i)).aestronglyMeasurable).mpr hsq'
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa_m := hf_m a (Finset.mem_insert_self a s)
    have hfa_sq := hf_sq a (Finset.mem_insert_self a s)
    have hfa_mean := hf_mean a (Finset.mem_insert_self a s)
    have hU_lp : MemLp (fun ω : (j : ι) → α j => f a (ω a)) 2 (Measure.infinitePi μ) :=
      hlp a (Finset.mem_insert_self a s)
    have hV_lp : MemLp (fun ω : (j : ι) → α j => ∑ i ∈ s, f i (ω i)) 2 (Measure.infinitePi μ) := by
      have := memLp_finsetSum' s fun i hi => hlp i (Finset.mem_insert_of_mem hi)
      convert this using 1; funext ω; simp [Finset.sum_apply]
    have hU2_int : Integrable (fun ω : (j : ι) → α j => (f a (ω a)) ^ 2) (Measure.infinitePi μ) :=
      hU_lp.integrable_sq
    have hV2_int : Integrable (fun ω : (j : ι) → α j => (∑ i ∈ s, f i (ω i)) ^ 2)
        (Measure.infinitePi μ) := hV_lp.integrable_sq
    have hUV_int : Integrable (fun ω : (j : ι) → α j =>
        f a (ω a) * ∑ i ∈ s, f i (ω i)) (Measure.infinitePi μ) := hU_lp.integrable_mul hV_lp
    have hcross : ∫ ω, f a (ω a) * ∑ i ∈ s, f i (ω i) ∂(Measure.infinitePi μ) = 0 := by
      let P : ι → Prop := fun i => i = a
      let e := splitPiEquiv P α
      have hmp := measurePreserving_splitPiEquiv P μ
      let μ₁ := Measure.infinitePi fun i : {i // P i} => μ i.1
      let μ₂ := Measure.infinitePi fun i : {i // ¬ P i} => μ i.1
      have _ : IsProbabilityMeasure μ₁ :=
        inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
      have _ : IsProbabilityMeasure μ₂ :=
        inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
      have hcomp := hmp.symm.integral_comp' (g := fun ω : (j : ι) → α j =>
        f a (ω a) * ∑ i ∈ s, f i (ω i))
      rw [← hcomp]
      let g₁ : ((i : {i // P i}) → α i.1) → ℝ := fun x => f a (x ⟨a, rfl⟩)
      let g₂ : ((i : {i // ¬ P i}) → α i.1) → ℝ :=
        fun y => ∑ i ∈ s.attach, f i.1 (y ⟨i.1, fun h => ha (h ▸ i.2)⟩)
      have hsep : (fun q : ((i : {i // P i}) → α i.1) × ((i : {i // ¬ P i}) → α i.1) =>
            f a ((e.symm q) a) * ∑ i ∈ s, f i ((e.symm q) i))
          = fun q => g₁ q.1 * g₂ q.2 := by
        funext ⟨x, y⟩
        have h1 : (e.symm (x, y)) a = x ⟨a, rfl⟩ := dite_eq_left rfl
        have h2 : ∑ i ∈ s, f i ((e.symm (x, y)) i) = g₂ y := by
          rw [← Finset.sum_attach s fun i => f i ((e.symm (x, y)) i)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
          have hval : (e.symm (x, y)) i.1 = y ⟨i.1, hne⟩ := dite_eq_right hne
          rw [hval]
        rw [h1, h2]
      rw [hsep, integral_prod_mul (μ := μ₁) (ν := μ₂) (f := g₁) (g := g₂)]
      have h1_zero : ∫ x, g₁ x ∂μ₁ = 0 := by
        have hev := measurePreserving_eval_infinitePi (fun i : {i // P i} => μ i.1) ⟨a, rfl⟩
        have hmap := integral_map (μ := μ₁) hev.measurable.aemeasurable hfa_m.aestronglyMeasurable
        rw [hev.map_eq] at hmap
        exact hmap.symm.trans hfa_mean
      rw [h1_zero, zero_mul]
    simp_rw [Finset.sum_insert ha]
    have hUV2_int : Integrable (fun ω : (j : ι) → α j =>
        (f a (ω a)) ^ 2 + 2 * (f a (ω a) * ∑ i ∈ s, f i (ω i))) (Measure.infinitePi μ) :=
      hU2_int.add (hUV_int.const_mul 2)
    have hexp : (fun ω : (j : ι) → α j => (f a (ω a) + ∑ i ∈ s, f i (ω i)) ^ 2)
        = fun ω => ((f a (ω a)) ^ 2 + 2 * (f a (ω a) * ∑ i ∈ s, f i (ω i)))
            + (∑ i ∈ s, f i (ω i)) ^ 2 := by
      funext ω; ring
    rw [hexp, integral_add hUV2_int hV2_int,
      integral_add hU2_int (hUV_int.const_mul 2), integral_const_mul, hcross, mul_zero, add_zero]
    have hU2_eq : ∫ ω, (f a (ω a)) ^ 2 ∂(Measure.infinitePi μ) = ∫ x, (f a x) ^ 2 ∂(μ a) := by
      have hev := measurePreserving_eval_infinitePi μ a
      have hmap := integral_map (μ := Measure.infinitePi μ) hev.measurable.aemeasurable
        (hfa_m.pow_const 2).aestronglyMeasurable
      rw [hev.map_eq] at hmap
      exact hmap.symm
    rw [hU2_eq, ih (fun i hi => hf_m i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf_sq i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf_mean i (Finset.mem_insert_of_mem hi))
      (fun i hi => hlp i (Finset.mem_insert_of_mem hi))]

private theorem ae_switch_linear_bound :
    ∀ᵐ sw ∂cellsLaw 1 (Measure.dirac (1 : ℝ)),
      ∃ C : ℕ, ∀ n : ℕ, pausedPath sw 0 - pausedPath sw (-(n : ℝ)) ≤ 2 * (n : ℝ) + C := by
  let Y : ℕ → Cells → ℝ := fun k sw => Processes.cellTotal (sw (-(k : ℤ)))
  have hmeasY : ∀ k, Measurable (Y k) := fun k =>
    Processes.measurable_cellTotal.comp (measurable_pi_apply _)
  have heval : ∀ k : ℕ, (cellsLaw 1 (Measure.dirac (1 : ℝ))).map (fun sw : Cells => sw (-(k : ℤ)))
      = Processes.cellLaw 1 (Measure.dirac (1 : ℝ)) := fun k =>
    Measure.infinitePi_map_eval (fun _ : ℤ => Processes.cellLaw 1 (Measure.dirac (1 : ℝ)))
      (-(k : ℤ))
  have hmap : ∀ k, (cellsLaw 1 (Measure.dirac (1 : ℝ))).map (Y k)
      = (Processes.cellLaw 1 (Measure.dirac (1 : ℝ))).map
          Processes.cellTotal := fun k => by
    change (cellsLaw 1 (Measure.dirac (1 : ℝ))).map
        (Processes.cellTotal ∘ fun sw : Cells => sw (-(k : ℤ))) = _
    rw [← Measure.map_map Processes.measurable_cellTotal (measurable_pi_apply _), heval k]
  have hF0 : Measure.dirac (1 : ℝ) (Set.Iic 0) = 0 := by simp
  have hmean : Integrable (fun x : ℝ => x) (Measure.dirac (1 : ℝ)) :=
    ⟨measurable_id.aestronglyMeasurable, by simp [HasFiniteIntegral]⟩
  have hint : Integrable (Y 0) (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
    have h := Processes.integrable_cellTotal 1 (Measure.dirac (1 : ℝ)) hF0 hmean
    rw [← heval 0] at h
    exact (integrable_map_measure Processes.measurable_cellTotal.aestronglyMeasurable
      (measurable_pi_apply _).aemeasurable).mp h
  have hmeanY : ∫ sw, Y 0 sw ∂cellsLaw 1 (Measure.dirac (1 : ℝ)) = 1 := by
    have h1 := Processes.integral_cellTotal 1 (Measure.dirac (1 : ℝ)) hF0 hmean
    simp only [NNReal.coe_one, one_mul, integral_dirac] at h1
    calc ∫ sw, Y 0 sw ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
        = ∫ cell, Processes.cellTotal cell
            ∂(cellsLaw 1 (Measure.dirac (1 : ℝ))).map fun sw : Cells => sw (-((0 : ℕ) : ℤ)) :=
          (integral_map (φ := fun sw : Cells => sw (-((0 : ℕ) : ℤ)))
            (measurable_pi_apply _).aemeasurable
            Processes.measurable_cellTotal.aestronglyMeasurable).symm
      _ = ∫ cell, Processes.cellTotal cell
            ∂Processes.cellLaw 1 (Measure.dirac (1 : ℝ)) := by rw [heval 0]
      _ = 1 := h1
  have hind : iIndepFun Y (cellsLaw 1 (Measure.dirac (1 : ℝ))) :=
    (iIndepFun_infinitePi (P := fun _ : ℤ => Processes.cellLaw 1 (Measure.dirac (1 : ℝ)))
      (X := fun _ => Processes.cellTotal)
      (fun _ => Processes.measurable_cellTotal)).precomp
        (g := fun k : ℕ => -(k : ℤ)) fun a b h => by simpa using h
  have hpair : Pairwise (Function.onFun
      (fun X₁ X₂ => IndepFun X₁ X₂ (cellsLaw 1 (Measure.dirac (1 : ℝ)))) Y) :=
    fun i j hij => hind.indepFun hij
  have hident : ∀ k, IdentDistrib (Y k) (Y 0)
      (cellsLaw 1 (Measure.dirac (1 : ℝ))) (cellsLaw 1 (Measure.dirac (1 : ℝ))) := fun k =>
    ⟨(hmeasY k).aemeasurable, (hmeasY 0).aemeasurable, by rw [hmap k, hmap 0]⟩
  filter_upwards [strong_law_ae_real Y hint hpair hident] with sw hsw
  rw [hmeanY] at hsw
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hsw).2 2 one_lt_two)
  refine ⟨⌈∑ k ∈ Finset.range (N + 1), Y k sw⌉₊ + 2, fun n => ?_⟩
  have hsub := Processes.pausedPath_sub (show -(n : ℝ) ≤ 0 by simp) sw
  have hle := Processes.pausedBetween_neg_le n sw
  have hceil := Nat.le_ceil (∑ k ∈ Finset.range (N + 1), Y k sw)
  push_cast
  rcases le_or_gt N (n + 1) with hNn | hNn
  · have h1 := hN (n + 1) hNn
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos] at h1
    push_cast at h1
    have hc0 : (0 : ℝ) ≤ ⌈∑ k ∈ Finset.range (N + 1), Y k sw⌉₊ := Nat.cast_nonneg _
    linarith
  · have h1 : ∑ k ∈ Finset.range (n + 1), Y k sw ≤ ∑ k ∈ Finset.range (N + 1), Y k sw :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun k _ _ => Processes.cellTotal_nonneg _
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

private theorem ae_gaussian_exp_fourth_growth (i j : H) (idx : Fin 30) :
    ∀ᵐ θ_nm ∂(nonMacroHyperMeasure (H := H) (R := R)),
      ∃ B : ℝ, 1 ≤ B ∧ ∀ m : ℕ,
        (Real.exp ((2 / 5) * θ_nm ⟨.linkRegimeParam i j idx (-(m : ℤ)), by
          simp [isMacroCoord]⟩)) ^ 4 ≤ B ^ 4 * ((m : ℝ) + 1) := by
  have hint_exp : Integrable (fun x : ℝ => Real.exp ((16 / 5) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (16 / 5)
  set Cg : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp ((16 / 5) * x)) ∂(gaussianReal 0 1)
  have hCg_lt : Cg < ⊤ := by
    have h := hint_exp.hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at h
  let E : ℕ → Set (NonMacroHyperSpace H R) := fun m =>
    {θ_nm | (((m : ℝ) + 1) ^ 2 : ℝ)
      ≤ Real.exp ((16 / 5) * θ_nm ⟨.linkRegimeParam i j idx (-(m : ℤ)), by
          simp [isMacroCoord]⟩)}
  have hEm : ∀ m, nonMacroHyperMeasure (E m)
      ≤ Cg * ENNReal.ofReal (1 / (((m : ℝ) + 1) ^ 2)) := by
    intro m
    let c : {c : HyperCoord H R // ¬ isMacroCoord c} :=
      ⟨.linkRegimeParam i j idx (-(m : ℤ)), by simp [isMacroCoord]⟩
    have hmp : MeasurePreserving (fun θ_nm : NonMacroHyperSpace H R => θ_nm c)
        nonMacroHyperMeasure (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (fun c : {c // ¬ isMacroCoord c} => hyperCoordLaw c.1) c
    have hS_m : MeasurableSet {x : ℝ | (((m : ℝ) + 1) ^ 2 : ℝ) ≤ Real.exp ((16 / 5) * x)} :=
      measurableSet_le measurable_const
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    change nonMacroHyperMeasure ((fun θ_nm : NonMacroHyperSpace H R => θ_nm c) ⁻¹'
      {x : ℝ | (((m : ℝ) + 1) ^ 2 : ℝ) ≤ Real.exp ((16 / 5) * x)}) ≤ _
    rw [hmp.measure_preimage hS_m.nullMeasurableSet]
    have hpos : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
    have hmark := mul_meas_ge_le_lintegral₀ (μ := gaussianReal 0 1)
      (f := fun x : ℝ => ENNReal.ofReal (Real.exp ((16 / 5) * x)))
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aemeasurable
      (ENNReal.ofReal (((m : ℝ) + 1) ^ 2))
    have hsub : {x : ℝ | (((m : ℝ) + 1) ^ 2 : ℝ) ≤ Real.exp ((16 / 5) * x)}
        ⊆ {x : ℝ | ENNReal.ofReal (((m : ℝ) + 1) ^ 2)
            ≤ ENNReal.ofReal (Real.exp ((16 / 5) * x))} :=
      fun x hx => ENNReal.ofReal_le_ofReal hx
    have hle1 := (mul_le_mul_right (measure_mono hsub) _).trans hmark
    have hne0 : ENNReal.ofReal (((m : ℝ) + 1) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hinv : ENNReal.ofReal (1 / (((m : ℝ) + 1) ^ 2))
        = (ENNReal.ofReal (((m : ℝ) + 1) ^ 2))⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hpos]
    rw [hinv, mul_comm Cg, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hne0)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hle1
  have hsum_ne_top : ∑' m : ℕ, nonMacroHyperMeasure (E m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hEm)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top hCg_lt.ne ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_one_div_succ_sq]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum_ne_top] with θ_nm hθ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hθ
  let B := max 1 (∑ m ∈ Finset.range N₀,
    Real.exp ((2 / 5) * θ_nm ⟨.linkRegimeParam i j idx (-(m : ℤ)), by simp [isMacroCoord]⟩))
  refine ⟨B, le_max_left _ _, fun m => ?_⟩
  set x := Real.exp ((2 / 5) * θ_nm ⟨.linkRegimeParam i j idx (-(m : ℤ)), by simp [isMacroCoord]⟩)
  have hx_pos : 0 < x := Real.exp_pos _
  by_cases hm : N₀ ≤ m
  · have hnot : ¬ (((m : ℝ) + 1) ^ 2 : ℝ) ≤ Real.exp ((16 / 5) *
        θ_nm ⟨.linkRegimeParam i j idx (-(m : ℤ)), by simp [isMacroCoord]⟩) := hN₀ m hm
    push Not at hnot
    have hpow8 : Real.exp ((16 / 5) *
        θ_nm ⟨.linkRegimeParam i j idx (-(m : ℤ)), by simp [isMacroCoord]⟩) = (x ^ 4) ^ 2 := by
      dsimp only [x]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hpow8] at hnot
    have hx4 : x ^ 4 ≤ (m : ℝ) + 1 := by
      nlinarith [pow_nonneg hx_pos.le 4]
    have hB1 : (1 : ℝ) ≤ B ^ 4 := one_le_pow₀ (le_max_left _ _)
    nlinarith
  · have hm_lt : m < N₀ := not_le.mp hm
    have hxB : x ≤ B :=
      (Finset.single_le_sum (f := fun k : ℕ => Real.exp ((2 / 5) *
          θ_nm ⟨.linkRegimeParam i j idx (-(k : ℤ)), by simp [isMacroCoord]⟩))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_range.mpr hm_lt)).trans (le_max_right _ _)
    have hpow : x ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ hx_pos.le hxB 4
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hB0 : (0 : ℝ) ≤ B := le_trans zero_le_one (le_max_left _ _)
    nlinarith [pow_nonneg hB0 4]

/-- **Conditional-on-macro-fields almost-sure tameness of `outRaw`:**
for every fixed macro-field assignment `mc : MacroSpace H R` and every directed link `(i, j)`,
the raw regime-switched GP-modulated burst-outage path is almost surely tame under
`nonMacroMeasure`, so `PathSample.outage = outRaw` a.s. -/
theorem ae_tame_outageRaw_cond (mc : MacroSpace H R) (i j : H) :
    ∀ᵐ rem ∂(nonMacroMeasure (H := H) (R := R)),
      Tame (outRaw (extractHyper (combineMacro mc rem).1)
        (extractDyn (combineMacro mc rem).2) i j) := by
  classical
  have hcomb_m : Measurable (combineMacro mc) :=
    splitUnified.symm.measurable.comp (measurable_const.prodMk measurable_id)
  have hmeas_set : MeasurableSet {rem : NonMacroSpace H R |
      Tame (outRaw (extractHyper (combineMacro mc rem).1)
        (extractDyn (combineMacro mc rem).2) i j)} :=
    (measurableSet_tame_outageRaw i j).preimage hcomb_m
  rw [nonMacroMeasure, Measure.ae_prod_iff_ae_ae hmeas_set]
  -- Pull back the a.e. switch-count linear bound onto `NonMacroHyperSpace`.
  have hsw_ae : ∀ᵐ θ_nm ∂(nonMacroHyperMeasure (H := H) (R := R)),
      ∃ C : ℕ, ∀ n : ℕ,
        pausedPath (θ_nm ⟨.swLinkCells i j, by simp [isMacroCoord]⟩) 0
          - pausedPath (θ_nm ⟨.swLinkCells i j, by simp [isMacroCoord]⟩) (-(n : ℝ))
        ≤ 2 * (n : ℝ) + C := by
    let c : {c : HyperCoord H R // ¬ isMacroCoord c} :=
      ⟨.swLinkCells i j, by simp [isMacroCoord]⟩
    have hmp : MeasurePreserving (fun θ_nm : NonMacroHyperSpace H R => θ_nm c)
        nonMacroHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) :=
      measurePreserving_eval_infinitePi (fun c : {c // ¬ isMacroCoord c} => hyperCoordLaw c.1) c
    have hset_m : MeasurableSet {sw : Cells | ∃ C : ℕ, ∀ n : ℕ,
        pausedPath sw 0 - pausedPath sw (-(n : ℝ)) ≤ 2 * (n : ℝ) + C} := by
      have heq : {sw : Cells | ∃ C : ℕ, ∀ n : ℕ,
            pausedPath sw 0 - pausedPath sw (-(n : ℝ)) ≤ 2 * (n : ℝ) + C}
          = ⋃ C : ℕ, ⋂ n : ℕ, {sw : Cells |
            pausedPath sw 0 - pausedPath sw (-(n : ℝ)) ≤ 2 * (n : ℝ) + C} := by
        ext sw; simp
      rw [heq]
      exact MeasurableSet.iUnion fun C => MeasurableSet.iInter fun n =>
        measurableSet_le ((measurable_pausedPath 0).sub (measurable_pausedPath (-(n : ℝ))))
          measurable_const
    exact (ae_map_iff hmp.measurable.aemeasurable hset_m).mp (by
      rw [hmp.map_eq]; exact ae_switch_linear_bound)
  filter_upwards [hsw_ae, ae_gaussian_exp_fourth_growth (H := H) (R := R) i j 7,
    ae_gaussian_exp_fourth_growth (H := H) (R := R) i j 8] with
      θ_nm hsw ⟨B₇, hB₇1, hB₇⟩ ⟨B₈, hB₈1, hB₈⟩
  obtain ⟨C_sw, hC_sw⟩ := hsw
  -- Extract the fixed hyper-path `θ` determined by `(mc, θ_nm)` (independent of `ω`).
  have hne_dyn : Nonempty (DynSpace H R) := by
    by_contra h
    have he : IsEmpty (DynSpace H R) := not_nonempty_iff.mp h
    have h0 : dynMeasure (H := H) (R := R) Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr he, measure_empty]
    rw [measure_univ] at h0; exact one_ne_zero h0
  let ω₀ : DynSpace H R := Classical.arbitrary (DynSpace H R)
  let θ_raw : HyperSpace H R := (combineMacro mc (θ_nm, ω₀)).1
  have hθ_eq : ∀ ω : DynSpace H R, (combineMacro mc (θ_nm, ω)).1 = θ_raw := fun _ => rfl
  let θ := extractHyper θ_raw
  set sw := θ (.swLinkCells i j)
  set lamSw := PathSample.linkSwRate θ i j
  have hlamSw : 0 < lamSw := PathSample.logNorm_pos _ _ _
  have hreg₀ := extractRegular θ_raw ω₀
  have hsw0 : sw 0 = 0 := hreg₀.swLink_zero i j
  have hsw_m : Monotone sw := hreg₀.swLink_mono i j
  -- Linear bound on visited regime index at `-(k ^ 4)` for all `k ≥ 1`.
  set C_reg : ℕ := ⌈2 * lamSw⌉₊ + C_sw + 4
  have hreg_bound : ∀ k : ℕ, 1 ≤ k →
      ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (-((k ^ 4 : ℕ) : ℝ))) 0,
        (-m).toNat ≤ C_reg * k ^ 4 := by
    intro k hk1 m hm
    rw [Finset.mem_Icc] at hm
    set N : ℕ := k ^ 4
    have hN1 : 1 ≤ N := one_le_pow₀ hk1
    set t_ceil : ℕ := ⌈lamSw * (N : ℝ)⌉₊
    have htle : -(t_ceil : ℝ) ≤ lamSw * (-(N : ℝ)) := by
      have := Nat.le_ceil (lamSw * (N : ℝ)); linarith
    have hsw_bd : -sw (lamSw * (-(N : ℝ))) ≤ 2 * (t_ceil : ℝ) + C_sw := by
      have hmono := hsw_m htle
      have hbd := hC_sw t_ceil
      have hsw_val : sw 0 = pausedPath (θ_nm ⟨.swLinkCells i j, by simp [isMacroCoord]⟩) 0 := by
        dsimp only [sw, θ, θ_raw, extractHyper, extractHyperCoord]
        rw [combineMacro_fst_of_not_macro mc (θ_nm, ω₀) (by simp [isMacroCoord])]
      have hsw_val2 : sw (-(t_ceil : ℝ))
          = pausedPath (θ_nm ⟨.swLinkCells i j, by simp [isMacroCoord]⟩) (-(t_ceil : ℝ)) := by
        dsimp only [sw, θ, θ_raw, extractHyper, extractHyperCoord]
        rw [combineMacro_fst_of_not_macro mc (θ_nm, ω₀) (by simp [isMacroCoord])]
      rw [hsw0] at hsw_val
      linarith
    have ht_lt : (t_ceil : ℝ) < lamSw * (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hlamSw.le (Nat.cast_nonneg N))
    have hfl : (regimeIdx sw lamSw (-(N : ℝ)) : ℝ) > sw (lamSw * (-(N : ℝ))) - 1 := by
      unfold regimeIdx
      linarith [Int.lt_floor_add_one (sw (lamSw * (-(N : ℝ))))]
    have hm_ge : (m : ℝ) ≥ -(2 * lamSw * (N : ℝ) + (C_sw : ℝ) + 3) := by
      have hm1 : (regimeIdx sw lamSw (-(N : ℝ)) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      linarith
    have hC1 : 2 * lamSw ≤ (⌈2 * lamSw⌉₊ : ℝ) := Nat.le_ceil _
    have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hneg_m : (-m : ℝ) ≤ (C_reg : ℝ) * (N : ℝ) := by
      dsimp only [C_reg]; push_cast; nlinarith
    have hneg_m_Z : (-m : ℤ) ≤ ((C_reg * N : ℕ) : ℤ) := by
      have : ((-m : ℤ) : ℝ) ≤ (((C_reg * N : ℕ) : ℤ) : ℝ) := by push_cast; exact hneg_m
      exact_mod_cast this
    omega
  -- Growth bound on `outageMean₁` and `outageMean₂` across regimes visited up to `-(k ^ 4)`.
  set wn := PathSample.xiPairNet θ i j
  set B_d : ℝ := max B₇ B₈ * ((C_reg : ℝ) + 1) * Real.exp ((2 / 5) * wn)
  have hBd_pos : 0 < B_d := by
    have h1 : 0 < max B₇ B₈ := lt_of_lt_of_le zero_lt_one (le_max_of_le_left hB₇1)
    have h2 : 0 < (C_reg : ℝ) + 1 := by positivity
    exact mul_pos (mul_pos h1 h2) (Real.exp_pos _)
  have hmean_bound : ∀ k : ℕ, 1 ≤ k →
      ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (-((k ^ 4 : ℕ) : ℝ))) 0,
        PathSample.outageMean₁ θ i j m ≤ B_d * (k : ℝ)
        ∧ PathSample.outageMean₂ θ i j m ≤ B_d * (k : ℝ) := by
    intro k hk1 m hm
    have hm_le0 : m ≤ 0 := (Finset.mem_Icc.mp hm).2
    set q := (-m).toNat
    have hmq : m = -(q : ℤ) := by omega
    have hq_le : q ≤ C_reg * k ^ 4 := hreg_bound k hk1 m hm
    have hq1 : (q : ℝ) + 1 ≤ ((C_reg : ℝ) + 1) * (k : ℝ) ^ 4 := by
      have hqR : (q : ℝ) ≤ (C_reg : ℝ) * (k : ℝ) ^ 4 := by exact_mod_cast hq_le
      have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast one_le_pow₀ hk1
      nlinarith
    have hpow4_step : ∀ {g B : ℝ}, 1 ≤ B →
        (Real.exp ((2 / 5) * g)) ^ 4 ≤ B ^ 4 * ((q : ℝ) + 1) →
        Real.exp ((2 / 5) * g) ≤ B * ((C_reg : ℝ) + 1) * (k : ℝ) := by
      intro g B hB1 h4
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
      have hC1 : (1 : ℝ) ≤ (C_reg : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) C_reg]
      have hC4 : (C_reg : ℝ) + 1 ≤ ((C_reg : ℝ) + 1) ^ 4 := by
        calc (C_reg : ℝ) + 1 = ((C_reg : ℝ) + 1) ^ 1 := (pow_one _).symm
          _ ≤ ((C_reg : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hC1 (by omega)
      have hrhs : (Real.exp ((2 / 5) * g)) ^ 4 ≤ (B * ((C_reg : ℝ) + 1) * (k : ℝ)) ^ 4 := by
        calc (Real.exp ((2 / 5) * g)) ^ 4
            ≤ B ^ 4 * ((q : ℝ) + 1) := h4
          _ ≤ B ^ 4 * (((C_reg : ℝ) + 1) * (k : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_left hq1 (pow_nonneg hB_pos.le 4)
          _ ≤ B ^ 4 * (((C_reg : ℝ) + 1) ^ 4 * (k : ℝ) ^ 4) := by
              gcongr
          _ = (B * ((C_reg : ℝ) + 1) * (k : ℝ)) ^ 4 := by ring
      by_contra hlt
      push Not at hlt
      have hpos_r : 0 ≤ B * ((C_reg : ℝ) + 1) * (k : ℝ) := by positivity
      have hstrict : (B * ((C_reg : ℝ) + 1) * (k : ℝ)) ^ 4 < (Real.exp ((2 / 5) * g)) ^ 4 :=
        pow_lt_pow_left₀ hlt hpos_r (by omega)
      linarith
    have hg7 : Real.exp ((2 / 5) * θ (.linkRegimeParam i j 7 m))
        ≤ B₇ * ((C_reg : ℝ) + 1) * (k : ℝ) := by
      refine hpow4_step hB₇1 ?_
      have heq : θ (.linkRegimeParam i j 7 m)
          = θ_nm ⟨.linkRegimeParam i j 7 (-(q : ℤ)), by simp [isMacroCoord]⟩ := by
        rw [hmq]
        dsimp only [θ, θ_raw, extractHyper, extractHyperCoord, id_eq]
        exact combineMacro_fst_of_not_macro mc (θ_nm, ω₀) (by simp [isMacroCoord])
      rw [heq]; exact hB₇ q
    have hg8 : Real.exp ((2 / 5) * θ (.linkRegimeParam i j 8 m))
        ≤ B₈ * ((C_reg : ℝ) + 1) * (k : ℝ) := by
      refine hpow4_step hB₈1 ?_
      have heq : θ (.linkRegimeParam i j 8 m)
          = θ_nm ⟨.linkRegimeParam i j 8 (-(q : ℤ)), by simp [isMacroCoord]⟩ := by
        rw [hmq]
        dsimp only [θ, θ_raw, extractHyper, extractHyperCoord, id_eq]
        exact combineMacro_fst_of_not_macro mc (θ_nm, ω₀) (by simp [isMacroCoord])
      rw [heq]; exact hB₈ q
    constructor
    · unfold PathSample.outageMean₁ PathSample.logNorm
      rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]), Real.exp_add]
      have h1 : (30 / 1000 : ℝ) ≤ 1 := by norm_num
      have h2 : B₇ ≤ max B₇ B₈ := le_max_left _ _
      calc (30 / 1000 : ℝ) * (Real.exp ((2 / 5) * wn)
              * Real.exp ((2 / 5) * θ (.linkRegimeParam i j 7 m)))
          ≤ 1 * (Real.exp ((2 / 5) * wn) * (B₇ * ((C_reg : ℝ) + 1) * (k : ℝ))) := by
            gcongr
        _ = B₇ * ((C_reg : ℝ) + 1) * Real.exp ((2 / 5) * wn) * (k : ℝ) := by ring
        _ ≤ B_d * (k : ℝ) := by dsimp only [B_d]; gcongr
    · unfold PathSample.outageMean₂ PathSample.logNorm
      rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]), Real.exp_add]
      have h1 : (220 / 1000 : ℝ) ≤ 1 := by norm_num
      have h2 : B₈ ≤ max B₇ B₈ := le_max_right _ _
      calc (220 / 1000 : ℝ) * (Real.exp ((2 / 5) * wn)
              * Real.exp ((2 / 5) * θ (.linkRegimeParam i j 8 m)))
          ≤ 1 * (Real.exp ((2 / 5) * wn) * (B₈ * ((C_reg : ℝ) + 1) * (k : ℝ))) := by
            gcongr
        _ = B₈ * ((C_reg : ℝ) + 1) * Real.exp ((2 / 5) * wn) * (k : ℝ) := by ring
        _ ≤ B_d * (k : ℝ) := by dsimp only [B_d]; gcongr
  -- Step B: Chebyshev + Borel–Cantelli over `dynMeasure` along `n = k ^ 4`.
  let BadK : ℕ → Set (DynSpace H R) := fun k =>
    {ω | ((k ^ 4 : ℕ) : ℝ) / 2
      < outRaw θ (extractDyn ω) i j 0 - outRaw θ (extractDyn ω) i j (-((k ^ 4 : ℕ) : ℝ))}
  have hBadK_le : ∀ k : ℕ, 1 ≤ k →
      dynMeasure (BadK k) ≤ ENNReal.ofReal (8 * B_d / (k : ℝ) ^ 3) := by
    intro k hk1
    set N : ℕ := k ^ 4
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast one_le_pow₀ hk1
    set S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw (-(N : ℝ))) 0
    have hreg_le0 : regimeIdx sw lamSw (-(N : ℝ)) ≤ 0 := by
      rw [← regimeIdx_zero hsw0 lamSw]
      exact regimeIdx_mono hsw_m hlamSw.le (by linarith)
    set a₁ : ℤ → ℝ := fun m =>
      -regimeCumIntensity sw lamSw (outageRate₁ θ i j) m (-(N : ℝ))
    set a₂ : ℤ → ℝ := fun m =>
      -regimeCumIntensity sw lamSw (outageRate₂ θ i j) m (-(N : ℝ))
    have ha₁_nn : ∀ m, 0 ≤ a₁ m := fun m => by
      dsimp only [a₁]
      have hm := regimeCumIntensity_mono hsw_m hlamSw.le m
        (continuous_outageRate₁ hreg₀ i j m) (outageRate₁_nonneg θ i j m)
        (outageRate₁_le θ i j m) (show -(N : ℝ) ≤ 0 by linarith)
      rw [regimeCumIntensity_zero] at hm; linarith
    have ha₂_nn : ∀ m, 0 ≤ a₂ m := fun m => by
      dsimp only [a₂]
      have hm := regimeCumIntensity_mono hsw_m hlamSw.le m
        (continuous_outageRate₂ hreg₀ i j m) (outageRate₂_nonneg θ i j m)
        (outageRate₂_le θ i j m) (show -(N : ℝ) ≤ 0 by linarith)
      rw [regimeCumIntensity_zero] at hm; linarith
    set μk : ℝ := ∑ m ∈ S, (PathSample.outageMean₁ θ i j m * a₁ m
      + PathSample.outageMean₂ θ i j m * a₂ m)
    -- Mean bound `μk ≤ N / 4`.
    have hμk_le : μk ≤ (N : ℝ) / 4 := by
      have hterm : ∀ m ∈ S,
          PathSample.outageMean₁ θ i j m * a₁ m + PathSample.outageMean₂ θ i j m * a₂ m
          = ∫ u in (-(N : ℝ))..(0 : ℝ),
              if regimeIdx sw lamSw u = m then PathSample.linkBlockLoad θ i j m u 1 else 0 := by
        intro m _
        have h1 : a₁ m = ∫ u in (-(N : ℝ))..(0 : ℝ),
            if regimeIdx sw lamSw u = m then outageRate₁ θ i j m u else 0 := by
          dsimp only [a₁]
          have hs := regimeCumIntensity_sub hsw_m hlamSw.le m
            (continuous_outageRate₁ hreg₀ i j m) (outageRate₁_nonneg θ i j m)
            (outageRate₁_le θ i j m) (-(N : ℝ)) 0
          rw [regimeCumIntensity_zero] at hs; linarith
        have h2 : a₂ m = ∫ u in (-(N : ℝ))..(0 : ℝ),
            if regimeIdx sw lamSw u = m then outageRate₂ θ i j m u else 0 := by
          dsimp only [a₂]
          have hs := regimeCumIntensity_sub hsw_m hlamSw.le m
            (continuous_outageRate₂ hreg₀ i j m) (outageRate₂_nonneg θ i j m)
            (outageRate₂_le θ i j m) (-(N : ℝ)) 0
          rw [regimeCumIntensity_zero] at hs; linarith
        have hi1 := intervalIntegrable_regimeRate hsw_m hlamSw.le m
          (continuous_outageRate₁ hreg₀ i j m) (outageRate₁_nonneg θ i j m)
          (outageRate₁_le θ i j m) (-(N : ℝ)) 0
        have hi2 := intervalIntegrable_regimeRate hsw_m hlamSw.le m
          (continuous_outageRate₂ hreg₀ i j m) (outageRate₂_nonneg θ i j m)
          (outageRate₂_le θ i j m) (-(N : ℝ)) 0
        rw [h1, h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
        refine intervalIntegral.integral_congr fun u _ => ?_
        split_ifs
        · unfold outageRate₁ outageRate₂
          dsimp only
          have hden := (outageDenom_pos θ i j m).ne'
          set w := PathSample.outageWeight θ i j m
          set d₁ := PathSample.outageMean₁ θ i j m
          set d₂ := PathSample.outageMean₂ θ i j m
          set bl := PathSample.linkBlockLoad θ i j m u 1
          calc d₁ * (w * bl / (w * d₁ + (1 - w) * d₂))
                + d₂ * ((1 - w) * bl / (w * d₁ + (1 - w) * d₂))
              = (w * d₁ + (1 - w) * d₂) * bl / (w * d₁ + (1 - w) * d₂) := by ring
            _ = bl := mul_div_cancel_left₀ bl hden
        · ring
      have hint_bl : ∀ m ∈ S, IntervalIntegrable (fun u =>
          if regimeIdx sw lamSw u = m then PathSample.linkBlockLoad θ i j m u 1 else 0)
          volume (-(N : ℝ)) 0 := fun m _ =>
        intervalIntegrable_regimeRate (phaseRate := fun m u => PathSample.linkBlockLoad θ i j m u 1)
          hsw_m hlamSw.le m (continuous_linkBlockLoad_of_reg hreg₀ i j m 1)
          (fun u => linkBlockLoad_nonneg θ i j m u 1)
          (fun u => linkBlockLoad_le_quarter θ i j m u 1) (-(N : ℝ)) 0
      dsimp only [μk]
      rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_bl]
      calc ∫ u in (-(N : ℝ))..(0 : ℝ),
            ∑ m ∈ S, (if regimeIdx sw lamSw u = m then PathSample.linkBlockLoad θ i j m u 1 else 0)
          ≤ ∫ _u in (-(N : ℝ))..(0 : ℝ), (1 / 4 : ℝ) := by
            have hsum_int : IntervalIntegrable (fun u => ∑ m ∈ S,
                if regimeIdx sw lamSw u = m then PathSample.linkBlockLoad θ i j m u 1 else 0)
                volume (-(N : ℝ)) 0 := by
              convert IntervalIntegrable.sum S hint_bl
              simp [Finset.sum_apply]
            refine intervalIntegral.integral_mono_on (by linarith)
              hsum_int intervalIntegrable_const fun u hu => ?_
            have hu_mem : regimeIdx sw lamSw u ∈ S := by
              rw [Finset.mem_Icc]
              refine ⟨regimeIdx_mono hsw_m hlamSw.le hu.1, ?_⟩
              rw [← regimeIdx_zero hsw0 lamSw]
              exact regimeIdx_mono hsw_m hlamSw.le hu.2
            rw [Finset.sum_eq_single (regimeIdx sw lamSw u)]
            · rw [ite_eq_left rfl]; exact linkBlockLoad_le_quarter θ i j _ u 1
            · intro m _ hmne; rw [ite_eq_right (Ne.symm hmne)]
            · intro h; exact absurd hu_mem h
        _ = (N : ℝ) / 4 := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    -- Express `X_k ω - μk` as a finite sum over distinct `DynCoord`s.
    let coords : Finset (DynCoord H R) :=
      (S.image fun m => DynCoord.outageCells i j 0 m) ∪
      (S.image fun m => DynCoord.outageCells i j 1 m)
    let f : (c : DynCoord H R) → c.Val → ℝ := fun c v =>
      match c with
      | .outageCells _ _ ph m =>
        if ph = 0 then
          PathSample.outageMean₁ θ i j m * (pausedPath v 0 - pausedPath v (-a₁ m) - a₁ m)
        else
          PathSample.outageMean₂ θ i j m * (pausedPath v 0 - pausedPath v (-a₂ m) - a₂ m)
      | _ => 0
    have hX_eq : ∀ ω : DynSpace H R,
        outRaw θ (extractDyn ω) i j 0 - outRaw θ (extractDyn ω) i j (-(N : ℝ)) - μk
        = ∑ c ∈ coords, f c (ω c) := by
      intro ω
      have h0 : outRaw θ (extractDyn ω) i j 0 = 0 :=
        switchedCoxRaw_zero _ _ _ _ _ (fun m => pausedPath_zero _) (fun m => pausedPath_zero _)
      have hN_eq : outRaw θ (extractDyn ω) i j (-(N : ℝ))
          = ∑ m ∈ S, (PathSample.outageMean₁ θ i j m
                * pausedPath (ω (.outageCells i j 0 m)) (-a₁ m)
              + PathSample.outageMean₂ θ i j m
                * pausedPath (ω (.outageCells i j 1 m)) (-a₂ m)) := by
        unfold outRaw switchedCoxRaw
        have hI : Finset.Icc (min 0 (regimeIdx sw lamSw (-(N : ℝ))))
            (max 0 (regimeIdx sw lamSw (-(N : ℝ)))) = S := by
          rw [min_eq_right hreg_le0, max_eq_left hreg_le0]
        rw [hI]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [a₁, a₂, neg_neg, extractDyn, extractDynCoord, sw, lamSw]
      have hdisj : Disjoint (S.image fun m => DynCoord.outageCells (R := R) i j 0 m)
          (S.image fun m => DynCoord.outageCells (R := R) i j 1 m) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hc1
        obtain ⟨m₂, _, h2⟩ := Finset.mem_image.mp hc2
        cases h2
      have hsum_coords : ∑ c ∈ coords, f c (ω c)
          = ∑ m ∈ S, (PathSample.outageMean₁ θ i j m
                * (pausedPath (ω (.outageCells i j 0 m)) 0
                  - pausedPath (ω (.outageCells i j 0 m)) (-a₁ m) - a₁ m)
              + PathSample.outageMean₂ θ i j m
                * (pausedPath (ω (.outageCells i j 1 m)) 0
                  - pausedPath (ω (.outageCells i j 1 m)) (-a₂ m) - a₂ m)) := by
        dsimp only [coords]
        rw [Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
          Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by simp [f]
      rw [hsum_coords, h0, hN_eq, zero_sub]
      dsimp only [μk]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pausedPath_zero, pausedPath_zero]; ring
    -- Apply `integral_sq_sum_indep_infinitePi` to compute the exact variance.
    have hlaw_cell : ∀ (a : ℝ), 0 ≤ a →
        HasLaw (fun v : Cells => pausedPath v 0 - pausedPath v (-a))
          (pauseLaw (Real.toNNReal a) unitExp) (cellsLaw 1 unitExp) := fun a ha => by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero (s := -a) (t := 0) (by linarith)
      simpa [NNReal.coe_one, one_mul, sub_neg_eq_add, zero_add] using h
    have hf_m : ∀ c ∈ coords, Measurable (f c) := fun c hc => by
      rcases Finset.mem_union.mp hc with hc0 | hc1
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc0
        exact measurable_const.mul
          (((measurable_pausedPath 0).sub (measurable_pausedPath (-a₁ m))).sub measurable_const)
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc1
        exact measurable_const.mul
          (((measurable_pausedPath 0).sub (measurable_pausedPath (-a₂ m))).sub measurable_const)
    have hf_mean_sq : ∀ c ∈ coords,
        Integrable (fun v => (f c v) ^ 2) (dynCoordLaw c)
        ∧ ∫ v, f c v ∂(dynCoordLaw c) = 0
        ∧ (∀ m, c = .outageCells i j 0 m →
            ∫ v, (f c v) ^ 2 ∂(dynCoordLaw c) = PathSample.outageMean₁ θ i j m ^ 2 * (2 * a₁ m))
        ∧ (∀ m, c = .outageCells i j 1 m →
            ∫ v, (f c v) ^ 2 ∂(dynCoordLaw c)
              = PathSample.outageMean₂ θ i j m ^ 2 * (2 * a₂ m)) := by
      have hcell_aux : ∀ (d a : ℝ), 0 ≤ a →
          Integrable (fun v : Cells => (d * (pausedPath v 0 - pausedPath v (-a) - a)) ^ 2)
              (cellsLaw 1 unitExp)
          ∧ ∫ v : Cells, d * (pausedPath v 0 - pausedPath v (-a) - a) ∂(cellsLaw 1 unitExp) = 0
          ∧ ∫ v : Cells, (d * (pausedPath v 0 - pausedPath v (-a) - a)) ^ 2 ∂(cellsLaw 1 unitExp)
              = d ^ 2 * (2 * a) := by
        intro d a ha
        set ca := Real.toNNReal a
        have hca : (ca : ℝ) = a := Real.coe_toNNReal a ha
        have hl := hlaw_cell a ha
        have hmp : MeasurePreserving (fun v : Cells => pausedPath v 0 - pausedPath v (-a))
            (cellsLaw 1 unitExp) (pauseLaw ca unitExp) :=
          ⟨(measurable_pausedPath 0).sub (measurable_pausedPath (-a)), hl.map_eq⟩
        have hsq_pl : Integrable (fun x : ℝ => (d * (x - a)) ^ 2) (pauseLaw ca unitExp) := by
          have heq : (fun x : ℝ => (d * (x - a)) ^ 2)
              = fun x => d ^ 2 * (x ^ 2 - 2 * a * x + a ^ 2) := by funext x; ring
          rw [heq]
          exact (((pauseLaw_unitExp_integrable_sq ca).sub
            ((pauseLaw_unitExp_integrable_id ca).const_mul _)).add
              (integrable_const _)).const_mul _
        have _ : IsProbabilityMeasure (pauseLaw ca unitExp) :=
          pauseLaw_isProbabilityMeasure ca unitExp
        refine ⟨hmp.integrable_comp_of_integrable hsq_pl, ?_, ?_⟩
        · have hmap := integral_map (μ := cellsLaw 1 unitExp) (f := fun x : ℝ => d * (x - a))
            hmp.measurable.aemeasurable
            (measurable_const.mul (measurable_id.sub measurable_const)).aestronglyMeasurable
          rw [hmp.map_eq] at hmap
          rw [← hmap, integral_const_mul,
            integral_sub (pauseLaw_unitExp_integrable_id ca) (integrable_const _),
            pauseLaw_unitExp_integral_id ca, integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, hca,
            sub_self, mul_zero]
        · have hmap := integral_map (μ := cellsLaw 1 unitExp) (f := fun x : ℝ => (d * (x - a)) ^ 2)
            hmp.measurable.aemeasurable
            ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const
              2).aestronglyMeasurable
          rw [hmp.map_eq] at hmap
          rw [← hmap]
          have hpull : (fun x : ℝ => (d * (x - a)) ^ 2) = fun x => d ^ 2 * (x - (ca : ℝ)) ^ 2 := by
            funext x; rw [hca]; ring
          rw [hpull, integral_const_mul, pauseLaw_unitExp_integral_sq_sub ca, hca]
      intro c hc
      rcases Finset.mem_union.mp hc with hc0 | hc1
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc0
        obtain ⟨h1, h2, h3⟩ := hcell_aux (PathSample.outageMean₁ θ i j m) (a₁ m) (ha₁_nn m)
        exact ⟨h1, h2,
          fun m' hm' => by
            simp only [DynCoord.outageCells.injEq, true_and] at hm'; subst hm'; exact h3,
          fun m' h => by simp at h⟩
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc1
        obtain ⟨h1, h2, h3⟩ := hcell_aux (PathSample.outageMean₂ θ i j m) (a₂ m) (ha₂_nn m)
        exact ⟨h1, h2,
          fun m' h => by simp at h,
          fun m' hm' => by
            simp only [DynCoord.outageCells.injEq, true_and] at hm'; subst hm'; exact h3⟩
    have hvar : ∫ ω, (∑ c ∈ coords, f c (ω c)) ^ 2 ∂dynMeasure
        ≤ (1 / 2) * B_d * (k : ℝ) ^ 5 := by
      rw [dynMeasure, integral_sq_sum_indep_infinitePi dynCoordLaw coords f hf_m
        (fun c hc => (hf_mean_sq c hc).1) (fun c hc => (hf_mean_sq c hc).2.1)]
      have hdisj : Disjoint (S.image fun m => DynCoord.outageCells (R := R) i j 0 m)
          (S.image fun m => DynCoord.outageCells (R := R) i j 1 m) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hc1
        obtain ⟨m₂, _, h2⟩ := Finset.mem_image.mp hc2
        cases h2
      dsimp only [coords]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
        Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
        ← Finset.sum_add_distrib]
      have hterm_le : ∀ m ∈ S,
          ∫ x, (f (.outageCells i j 0 m) x) ^ 2 ∂dynCoordLaw (.outageCells i j 0 m)
            + ∫ x, (f (.outageCells i j 1 m) x) ^ 2 ∂dynCoordLaw (.outageCells i j 1 m)
          ≤ (2 * B_d * (k : ℝ)) * (PathSample.outageMean₁ θ i j m * a₁ m
              + PathSample.outageMean₂ θ i j m * a₂ m) := by
        intro m hm
        have hc0 : DynCoord.outageCells i j 0 m ∈ coords :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
        have hc1 : DynCoord.outageCells i j 1 m ∈ coords :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
        rw [(hf_mean_sq _ hc0).2.2.1 m rfl, (hf_mean_sq _ hc1).2.2.2 m rfl]
        obtain ⟨hd1_le, hd2_le⟩ := hmean_bound k hk1 m hm
        have hd1_nn : 0 ≤ PathSample.outageMean₁ θ i j m := (PathSample.logNorm_pos _ _ _).le
        have hd2_nn : 0 ≤ PathSample.outageMean₂ θ i j m := (PathSample.logNorm_pos _ _ _).le
        have ha1 := ha₁_nn m
        have ha2 := ha₂_nn m
        nlinarith [mul_nonneg hd1_nn ha1, mul_nonneg hd2_nn ha2]
      calc ∑ m ∈ S, (∫ x, (f (.outageCells i j 0 m) x) ^ 2 ∂dynCoordLaw (.outageCells i j 0 m)
              + ∫ x, (f (.outageCells i j 1 m) x) ^ 2 ∂dynCoordLaw (.outageCells i j 1 m))
          ≤ ∑ m ∈ S, (2 * B_d * (k : ℝ)) * (PathSample.outageMean₁ θ i j m * a₁ m
              + PathSample.outageMean₂ θ i j m * a₂ m) := Finset.sum_le_sum hterm_le
        _ = (2 * B_d * (k : ℝ)) * μk := by rw [← Finset.mul_sum]
        _ ≤ (2 * B_d * (k : ℝ)) * ((N : ℝ) / 4) := by
            gcongr
        _ = (1 / 2) * B_d * (k : ℝ) ^ 5 := by
            dsimp only [N]; push_cast; ring
    -- Chebyshev's inequality.
    have hsum_m : Measurable fun ω : DynSpace H R => ∑ c ∈ coords, f c (ω c) :=
      Finset.measurable_sum _ fun c hc => (hf_m c hc).comp (measurable_pi_apply c)
    have hsub : BadK k ⊆ {ω : DynSpace H R | ENNReal.ofReal (((N : ℝ) / 4) ^ 2)
        ≤ ENNReal.ofReal ((∑ c ∈ coords, f c (ω c)) ^ 2)} := by
      intro ω hω
      simp only [BadK, Set.mem_ofPred_eq] at hω ⊢
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← hX_eq ω]
      have hdiff : (N : ℝ) / 4 < outRaw θ (extractDyn ω) i j 0
          - outRaw θ (extractDyn ω) i j (-(N : ℝ)) - μk := by linarith
      nlinarith
    have hmark := mul_meas_ge_le_lintegral₀ (μ := dynMeasure)
      (f := fun ω : DynSpace H R => ENNReal.ofReal ((∑ c ∈ coords, f c (ω c)) ^ 2))
      (ENNReal.measurable_ofReal.comp (hsum_m.pow_const 2)).aemeasurable
      (ENNReal.ofReal (((N : ℝ) / 4) ^ 2))
    have hlint_eq : ∫⁻ ω, ENNReal.ofReal ((∑ c ∈ coords, f c (ω c)) ^ 2) ∂dynMeasure
        = ENNReal.ofReal (∫ ω, (∑ c ∈ coords, f c (ω c)) ^ 2 ∂dynMeasure) := by
      have hsq_int : Integrable (fun ω : DynSpace H R => (∑ c ∈ coords, f c (ω c)) ^ 2)
          dynMeasure := by
        have hlp : ∀ c ∈ coords,
            MemLp (fun ω : DynSpace H R => f c (ω c)) 2 dynMeasure := fun c hc =>
          (memLp_two_iff_integrable_sq
            ((hf_m c hc).comp (measurable_pi_apply c)).aestronglyMeasurable).mpr
            ((measurePreserving_eval_infinitePi dynCoordLaw c).integrable_comp_of_integrable
              (hf_mean_sq c hc).1)
        have hsum_lp : MemLp (fun ω : DynSpace H R => ∑ c ∈ coords, f c (ω c)) 2 dynMeasure := by
          have := memLp_finsetSum' coords hlp
          convert this using 1; funext ω; simp [Finset.sum_apply]
        exact hsum_lp.integrable_sq
      exact (ofReal_integral_eq_lintegral_ofReal hsq_int
        (Eventually.of_forall fun _ => sq_nonneg _)).symm
    have hle1 : ENNReal.ofReal (((N : ℝ) / 4) ^ 2) * dynMeasure (BadK k)
        ≤ ENNReal.ofReal ((1 / 2) * B_d * (k : ℝ) ^ 5) :=
      ((mul_le_mul_right (measure_mono hsub) _).trans hmark).trans
        (by rw [hlint_eq]; exact ENNReal.ofReal_le_ofReal hvar)
    have hden_pos : 0 < ((N : ℝ) / 4) ^ 2 := by positivity
    have hne0 : ENNReal.ofReal (((N : ℝ) / 4) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hden_pos).ne'
    have hratio : ((1 / 2) * B_d * (k : ℝ) ^ 5) / (((N : ℝ) / 4) ^ 2)
        = 8 * B_d / (k : ℝ) ^ 3 := by
      dsimp only [N]; push_cast
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp [hk_ne]; ring
    rw [← hratio, ENNReal.ofReal_div_of_pos hden_pos,
      ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hle1
  have htsum_ne_top : ∑' k : ℕ, dynMeasure (BadK k) ≠ ⊤ := by
    have hbd : ∀ k : ℕ, dynMeasure (BadK k)
        ≤ (if k = 0 then 1 else ENNReal.ofReal (8 * B_d / (k : ℝ) ^ 2)) := fun k => by
      by_cases hk0 : k = 0
      · rw [ite_eq_left hk0]; exact prob_le_one
      · rw [ite_eq_right hk0]
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hle : 8 * B_d / (k : ℝ) ^ 3 ≤ 8 * B_d / (k : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          nlinarith
        exact (hBadK_le k hk1).trans (ENNReal.ofReal_le_ofReal hle)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbd)
    have htail : Summable fun k : ℕ => 8 * B_d / (k : ℝ) ^ 2 := by
      have h1 : Summable fun m : ℕ => 8 * B_d / (((m : ℝ) + 1) ^ 2) := by
        convert summable_one_div_succ_sq.mul_left (8 * B_d) using 1
        funext m; ring
      exact (summable_nat_add_iff 1).mp (by simpa using h1)
    have hsplit : ∑' k : ℕ, (if k = 0 then (1 : ℝ≥0∞) else ENNReal.ofReal (8 * B_d / (k : ℝ) ^ 2))
        ≤ 1 + ∑' k : ℕ, ENNReal.ofReal (8 * B_d / (k : ℝ) ^ 2) := by
      calc ∑' k : ℕ, (if k = 0 then (1 : ℝ≥0∞) else ENNReal.ofReal (8 * B_d / (k : ℝ) ^ 2))
          ≤ ∑' k : ℕ, ((if k = 0 then (1 : ℝ≥0∞) else 0)
              + ENNReal.ofReal (8 * B_d / (k : ℝ) ^ 2)) :=
            tsum_le_tsum fun k => by by_cases hk : k = 0 <;> simp [hk]
        _ = (∑' k : ℕ, if k = 0 then (1 : ℝ≥0∞) else 0)
              + ∑' k : ℕ, ENNReal.ofReal (8 * B_d / (k : ℝ) ^ 2) := tsum_add
        _ = 1 + ∑' k : ℕ, ENNReal.ofReal (8 * B_d / (k : ℝ) ^ 2) := by rw [tsum_ite_eq]
    refine ne_top_of_le_ne_top ?_ hsplit
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) htail]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hω
  set K₁ : ℕ := max K₀ 6
  have hraw_mono : Monotone (outRaw θ (extractDyn ω) i j) :=
    outageRaw_monotone (combineMacro mc (θ_nm, ω)) i j
  set B : ℕ := ⌈max 0 (outRaw θ (extractDyn ω) i j 0
    - outRaw θ (extractDyn ω) i j (-((K₁ ^ 4 : ℕ) : ℝ)))⌉₊
  refine ⟨B, fun n => ?_⟩
  rw [hθ_eq ω, combineMacro_snd]
  change outRaw θ (extractDyn ω) i j 0 - outRaw θ (extractDyn ω) i j (-(n : ℝ)) - (n : ℝ)
    ≤ (B : ℝ)
  by_cases hn : n < K₁ ^ 4
  · have hle : -((K₁ ^ 4 : ℕ) : ℝ) ≤ -(n : ℝ) := by
      have : (n : ℝ) ≤ ((K₁ ^ 4 : ℕ) : ℝ) := by exact_mod_cast hn.le
      linarith
    have hm := hraw_mono hle
    have hB : outRaw θ (extractDyn ω) i j 0
        - outRaw θ (extractDyn ω) i j (-((K₁ ^ 4 : ℕ) : ℝ)) ≤ (B : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil _)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · push Not at hn
    have hex_k : ∃ m : ℕ, n < (m + 1) ^ 4 := by
      refine ⟨n, ?_⟩
      have h1 : n + 1 ≤ (n + 1) ^ 4 := by
        calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
          _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    classical
    set k := Nat.find hex_k
    have hk_lt : n < (k + 1) ^ 4 := Nat.find_spec hex_k
    have hk_ge : k ^ 4 ≤ n := by
      cases hk : k with
      | zero => simp
      | succ k' =>
        have hlt : k' < Nat.find hex_k := by omega
        have hnot := Nat.find_min hex_k hlt
        exact not_lt.mp hnot
    have hk_ge_K₁ : K₁ ≤ k := by
      by_contra hlt
      push Not at hlt
      have : (k + 1) ^ 4 ≤ K₁ ^ 4 := Nat.pow_le_pow_left hlt 4
      omega
    have hk6 : 6 ≤ k := (le_max_right K₀ 6).trans hk_ge_K₁
    have hk1_K₀ : K₀ ≤ k + 1 := ((le_max_left K₀ 6).trans hk_ge_K₁).trans (Nat.le_succ k)
    have hgood_k1 : outRaw θ (extractDyn ω) i j 0
        - outRaw θ (extractDyn ω) i j (-(((k + 1) ^ 4 : ℕ) : ℝ))
        ≤ (((k + 1) ^ 4 : ℕ) : ℝ) / 2 := not_lt.mp (hK₀ (k + 1) hk1_K₀)
    have hmono_k1 : outRaw θ (extractDyn ω) i j (-(((k + 1) ^ 4 : ℕ) : ℝ))
        ≤ outRaw θ (extractDyn ω) i j (-(n : ℝ)) := by
      refine hraw_mono ?_
      have : (n : ℝ) ≤ (((k + 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hk_lt.le
      linarith
    have hpoly : (((k + 1) ^ 4 : ℕ) : ℝ) ≤ 2 * ((k ^ 4 : ℕ) : ℝ) := by
      set d : ℝ := (k : ℝ) - 6
      have hd : 0 ≤ d := by
        have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
        linarith
      have hkd : (k : ℝ) = d + 6 := by dsimp only [d]; ring
      push_cast
      rw [hkd]
      have hdiff : 2 * (d + 6) ^ 4 - (d + 6 + 1) ^ 4
          = d ^ 4 + 20 * d ^ 3 + 138 * d ^ 2 + 356 * d + 191 := by ring
      have hpos : 0 ≤ d ^ 4 + 20 * d ^ 3 + 138 * d ^ 2 + 356 * d + 191 := by positivity
      linarith
    have hkn : ((k ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_ge
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith

/-- **Unconditional almost-sure tameness of `outRaw` on `UnifiedSpace H R`.** -/
theorem ae_tame_outageRaw (i j : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (outRaw (extractHyper p.1) (extractDyn p.2) i j) := by
  have hmp := measurePreserving_splitUnified_symm (H := H) (R := R)
  have hmeas := measurableSet_tame_outageRaw (H := H) (R := R) i j
  rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hmeas]
  exact (Measure.ae_prod_iff_ae_ae (p := fun x : MacroSpace H R × NonMacroSpace H R =>
      Tame (outRaw (extractHyper (splitUnified.symm x).1)
        (extractDyn (splitUnified.symm x).2) i j))
    (hmeas.preimage hmp.measurable)).mpr
      (Eventually.of_forall fun mc => ae_tame_outageRaw_cond mc i j)

/-! ### 3d. Explicit positive outage probability and `unified_remoteDelivery_lower_bound` -/

/-- Macro-level network impairment `xiPairNet` read directly from `MacroSpace H R`. -/
def xiPairNetMc (mc : MacroSpace H R) (i j : H) : ℝ :=
  max ((4 / 5) * mc ⟨.xiGlobalNet, trivial⟩ + (3 / 5) * mc ⟨.xiHostNet i, trivial⟩)
      ((4 / 5) * mc ⟨.xiGlobalNet, trivial⟩ + (3 / 5) * mc ⟨.xiHostNet j, trivial⟩)

private theorem xiPairNet_combineMacro (mc : MacroSpace H R) (rem : NonMacroSpace H R) (i j : H) :
    PathSample.xiPairNet (extractHyper (combineMacro mc rem).1) i j = xiPairNetMc mc i j := by
  unfold PathSample.xiPairNet PathSample.xiNet xiPairNetMc
  prior_values
  simp only [extractHyper, extractHyperCoord, id_eq]
  rw [combineMacro_fst_of_macro mc rem (c := .xiGlobalNet) trivial,
    combineMacro_fst_of_macro mc rem (c := .xiHostNet i) trivial,
    combineMacro_fst_of_macro mc rem (c := .xiHostNet j) trivial]

private theorem measurable_xiPairNetMc (i j : H) :
    Measurable fun mc : MacroSpace H R => xiPairNetMc mc i j := by
  unfold xiPairNetMc
  let cG : {c : HyperCoord H R // isMacroCoord c} := ⟨HyperCoord.xiGlobalNet, trivial⟩
  let cI : {c : HyperCoord H R // isMacroCoord c} := ⟨HyperCoord.xiHostNet i, trivial⟩
  let cJ : {c : HyperCoord H R // isMacroCoord c} := ⟨HyperCoord.xiHostNet j, trivial⟩
  have hg : Measurable fun mc : MacroSpace H R => (4 / 5 : ℝ) * mc cG :=
    measurable_const.mul (measurable_pi_apply cG)
  exact (hg.add (measurable_const.mul (measurable_pi_apply cI))).max
    (hg.add (measurable_const.mul (measurable_pi_apply cJ)))

/-- Deterministic lower envelope on `linkBlockLoad θ i j m u 1` when regime parameters `0, 2` lie
in `[-1, 1]`. -/
def outageLoadLo (wn : ℝ) : ℝ :=
  (1 / 4) * (Real.exp (-42 / 5 + 2 * wn)
    / (1 + Real.exp (-23 / 5 + (7 / 5) * wn) + Real.exp (-42 / 5 + 2 * wn)))

/-- Deterministic lower envelope on `outageMean₁` when regime parameter `7` lies in `[-1, 1]`. -/
def outageD1Lo (wn : ℝ) : ℝ :=
  PathSample.logNorm (Real.log (30 / 1000) + (2 / 5) * wn) (2 / 5) (-1)

/-- Deterministic upper envelope on `outageMean₁` and `outageMean₂` when regime parameters `7, 8`
lie in `[-1, 1]`. -/
def outageD2Hi (wn : ℝ) : ℝ :=
  PathSample.logNorm (Real.log (220 / 1000) + (2 / 5) * wn) (2 / 5) 1

/-- Deterministic lower envelope on `outageWeight` when regime parameter `9` lies in `[-1, 1]`. -/
def outageWLo (wn : ℝ) : ℝ :=
  sigmoid (3 / 2 - (1 / 3) * wn - 1 / 2)

/-- Deterministic lower envelope on the phase-1 outage intensity `outageRate₁` when regime
parameters `0, 2, 7, 8, 9` lie in `[-1, 1]`. -/
def outageLamLo (wn : ℝ) : ℝ :=
  outageWLo wn * outageLoadLo wn / outageD2Hi wn

/-- Deterministic upper envelope on `linkSwRate` when `swLinkRateG ∈ [-1, 1]`. -/
def outageSwRateHi : ℝ :=
  PathSample.logNorm (Real.log (1 / 300)) 1 1

theorem outageLoadLo_pos (wn : ℝ) : 0 < outageLoadLo wn := by
  unfold outageLoadLo
  have h1 : 0 < Real.exp (-42 / 5 + 2 * wn) := Real.exp_pos _
  have h2 : 0 < Real.exp (-23 / 5 + (7 / 5) * wn) := Real.exp_pos _
  exact mul_pos (by norm_num) (div_pos h1 (by linarith))

theorem outageD1Lo_pos (wn : ℝ) : 0 < outageD1Lo wn := PathSample.logNorm_pos _ _ _
theorem outageD2Hi_pos (wn : ℝ) : 0 < outageD2Hi wn := PathSample.logNorm_pos _ _ _
theorem outageWLo_pos (wn : ℝ) : 0 < outageWLo wn := sigmoid_pos _
theorem outageLamLo_pos (wn : ℝ) : 0 < outageLamLo wn :=
  div_pos (mul_pos (outageWLo_pos wn) (outageLoadLo_pos wn)) (outageD2Hi_pos wn)
theorem outageSwRateHi_pos : 0 < outageSwRateHi := PathSample.logNorm_pos _ _ _

private theorem sigmoid_mono : Monotone sigmoid := by
  intro a b hab
  unfold sigmoid
  have h1 : 0 < 1 + Real.exp (-b) := by linarith [Real.exp_pos (-b)]
  exact inv_anti₀ h1 (add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hab)) 1)

private theorem outageLoadLo_le_linkBlockLoad (θ : HyperPaths H R) (i j : H) (m : ℤ) (u : Time)
    (hp0 : θ (.linkRegimeParam i j 0 m) ∈ Set.Icc (-1 : ℝ) 1)
    (hp2 : θ (.linkRegimeParam i j 2 m) ∈ Set.Icc (-1 : ℝ) 1) :
    outageLoadLo (PathSample.xiPairNet θ i j) ≤ PathSample.linkBlockLoad θ i j m u 1 := by
  set wn := PathSample.xiPairNet θ i j
  unfold outageLoadLo PathSample.linkBlockLoad softmaxLoad
  simp only [Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]
  prior_values
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set a0 := (-6 + (7 / 5) * wn + (2 / 5) * θ (.linkRegimeParam i j 0 m))
    + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m)) * Real.tanh (PathSample.linkGP θ i j 0 u)
  set a1 := (-7 + 2 * wn + (2 / 5) * θ (.linkRegimeParam i j 2 m))
    + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m)) * Real.tanh (PathSample.linkGP θ i j 1 u)
  have hst0 : sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
      * Real.tanh (PathSample.linkGP θ i j 0 u) ≤ 1 := by
    have h1 := (abs_lt.mp (Streaming.abs_tanh_lt_one (PathSample.linkGP θ i j 0 u))).2
    have h2 := sigmoid_pos ((1 / 2) * θ (.linkRegimeParam i j 1 m))
    have h3 := sigmoid_lt_one ((1 / 2) * θ (.linkRegimeParam i j 1 m))
    nlinarith
  have hst1 : -1 ≤ sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
      * Real.tanh (PathSample.linkGP θ i j 1 u) := by
    have h1 := (abs_lt.mp (Streaming.abs_tanh_lt_one (PathSample.linkGP θ i j 1 u))).1
    have h2 := sigmoid_pos ((1 / 2) * θ (.linkRegimeParam i j 3 m))
    have h3 := sigmoid_lt_one ((1 / 2) * θ (.linkRegimeParam i j 3 m))
    nlinarith
  have ha0_le : a0 ≤ -23 / 5 + (7 / 5) * wn := by dsimp only [a0]; linarith [hp0.2]
  have ha1_ge : -42 / 5 + 2 * wn ≤ a1 := by dsimp only [a1]; linarith [hp2.1]
  have he0 : Real.exp a0 ≤ Real.exp (-23 / 5 + (7 / 5) * wn) := Real.exp_le_exp.mpr ha0_le
  have he1 : Real.exp (-42 / 5 + 2 * wn) ≤ Real.exp a1 := Real.exp_le_exp.mpr ha1_ge
  have hden1 : 0 < 1 + Real.exp (-23 / 5 + (7 / 5) * wn) + Real.exp (-42 / 5 + 2 * wn) := by
    linarith [Real.exp_pos (-23 / 5 + (7 / 5) * wn), Real.exp_pos (-42 / 5 + 2 * wn)]
  have hden2 : 0 < 1 + (Real.exp a0 + Real.exp a1) := by
    linarith [Real.exp_pos a0, Real.exp_pos a1]
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith [Real.exp_pos (-23 / 5 + (7 / 5) * wn), Real.exp_pos (-42 / 5 + 2 * wn),
    Real.exp_pos a0, Real.exp_pos a1]

private theorem outageLamLo_le_outageRate₁ (θ : HyperPaths H R) (i j : H) (m : ℤ) (u : Time)
    (hp0 : θ (.linkRegimeParam i j 0 m) ∈ Set.Icc (-1 : ℝ) 1)
    (hp2 : θ (.linkRegimeParam i j 2 m) ∈ Set.Icc (-1 : ℝ) 1)
    (hp7 : θ (.linkRegimeParam i j 7 m) ∈ Set.Icc (-1 : ℝ) 1)
    (hp8 : θ (.linkRegimeParam i j 8 m) ∈ Set.Icc (-1 : ℝ) 1)
    (hp9 : θ (.linkRegimeParam i j 9 m) ∈ Set.Icc (-1 : ℝ) 1) :
    outageLamLo (PathSample.xiPairNet θ i j) ≤ outageRate₁ θ i j m u := by
  set wn := PathSample.xiPairNet θ i j
  unfold outageLamLo outageRate₁
  dsimp only
  have hw_ge : outageWLo wn ≤ PathSample.outageWeight θ i j m := by
    unfold outageWLo PathSample.outageWeight
    prior_values
    exact sigmoid_mono (by linarith [hp9.1])
  have hload_ge : outageLoadLo wn ≤ PathSample.linkBlockLoad θ i j m u 1 :=
    outageLoadLo_le_linkBlockLoad θ i j m u hp0 hp2
  have hd1_le : PathSample.outageMean₁ θ i j m ≤ outageD2Hi wn := by
    unfold PathSample.outageMean₁ outageD2Hi PathSample.logNorm
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log (30 / 1000) ≤ Real.log (220 / 1000) :=
      Real.log_le_log (by norm_num) (by norm_num)
    prior_values
    linarith [hp7.2]
  have hd2_le : PathSample.outageMean₂ θ i j m ≤ outageD2Hi wn := by
    unfold PathSample.outageMean₂ outageD2Hi PathSample.logNorm
    prior_values
    exact Real.exp_le_exp.mpr (by linarith [hp8.2])
  have hden_le : PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
      + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m
      ≤ outageD2Hi wn := by
    have hw0 : 0 ≤ PathSample.outageWeight θ i j m := (sigmoid_pos _).le
    have hw1 : 0 ≤ 1 - PathSample.outageWeight θ i j m := sub_nonneg.mpr (sigmoid_lt_one _).le
    calc PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
          + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m
        ≤ PathSample.outageWeight θ i j m * outageD2Hi wn
          + (1 - PathSample.outageWeight θ i j m) * outageD2Hi wn :=
            add_le_add (mul_le_mul_of_nonneg_left hd1_le hw0)
              (mul_le_mul_of_nonneg_left hd2_le hw1)
      _ = outageD2Hi wn := by ring
  have hnum_le : outageWLo wn * outageLoadLo wn
      ≤ PathSample.outageWeight θ i j m * PathSample.linkBlockLoad θ i j m u 1 :=
    mul_le_mul hw_ge hload_ge (outageLoadLo_pos wn).le (sigmoid_pos _).le
  exact div_le_div₀ (mul_nonneg (sigmoid_pos _).le (linkBlockLoad_nonneg θ i j m u 1)) hnum_le
    (outageDenom_pos θ i j m) hden_le

private theorem outageD1Lo_le_outageMean₁ (θ : HyperPaths H R) (i j : H) (m : ℤ)
    (hp7 : θ (.linkRegimeParam i j 7 m) ∈ Set.Icc (-1 : ℝ) 1) :
    outageD1Lo (PathSample.xiPairNet θ i j) ≤ PathSample.outageMean₁ θ i j m := by
  unfold outageD1Lo PathSample.outageMean₁ PathSample.logNorm
  prior_values
  exact Real.exp_le_exp.mpr (by linarith [hp7.1])

/-- Explicit strictly positive lower bound on the per-window causal burst-outage probability given
macro network field `wn = xiPairNet` and step tolerance `u`. -/
def outageWinProbAt (dep : Deployment H R) (u : ℝ) (wn : ℝ) : ℝ≥0∞ :=
  (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 6
    * ENNReal.ofReal (Real.exp (-outageSwRateHi))
    * ENNReal.ofReal (outageLamLo wn
        * Real.exp (-outageLamLo wn - (remoteBlockDur dep u + 1) / outageD1Lo wn))

theorem outageWinProbAt_pos (dep : Deployment H R) (u wn : ℝ) : 0 < outageWinProbAt dep u wn := by
  unfold outageWinProbAt
  have h1 : (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 6 ≠ 0 :=
    pow_ne_zero 6 gaussianReal_Icc_neg_one_one_pos.ne'
  have h2 : ENNReal.ofReal (Real.exp (-outageSwRateHi)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have h3 : ENNReal.ofReal (outageLamLo wn
      * Real.exp (-outageLamLo wn - (remoteBlockDur dep u + 1) / outageD1Lo wn)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (outageLamLo_pos wn) (Real.exp_pos _))).ne'
  exact ENNReal.mul_pos (ENNReal.mul_pos h1 h2).ne' h3

theorem outageWinProbAt_le_one (dep : Deployment H R) (u wn : ℝ) :
    outageWinProbAt dep u wn ≤ 1 := by
  unfold outageWinProbAt
  have h1 : (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 6 ≤ 1 := by
    calc (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 6
        ≤ (1 : ℝ≥0∞) ^ 6 := pow_le_pow_left' prob_le_one 6
      _ = 1 := one_pow 6
  have h2 : ENNReal.ofReal (Real.exp (-outageSwRateHi)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith [outageSwRateHi_pos]))
  have h3 : ENNReal.ofReal (outageLamLo wn
      * Real.exp (-outageLamLo wn - (remoteBlockDur dep u + 1) / outageD1Lo wn)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    set x := outageLamLo wn
    set z := (remoteBlockDur dep u + 1) / outageD1Lo wn
    have hx : 0 < x := outageLamLo_pos wn
    have hz : 0 ≤ z := div_nonneg (by linarith [remoteBlockDur_pos dep u]) (outageD1Lo_pos wn).le
    have hex : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hxe : x * Real.exp (-x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hex (Real.exp_pos (-x)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have hez : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc x * Real.exp (-x - z)
        = (x * Real.exp (-x)) * Real.exp (-z) := by rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      _ ≤ 1 * 1 := mul_le_mul hxe hez (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' h1 h2) h3
    _ = 1 := by simp

theorem measurable_outageWinProbAt (dep : Deployment H R) (u : ℝ) :
    Measurable (outageWinProbAt dep u) := by
  have hc_load : Continuous outageLoadLo := by
    unfold outageLoadLo
    refine continuous_const.mul ((Real.continuous_exp.comp
      (continuous_const.add (continuous_const.mul continuous_id))).div ?_ ?_)
    · exact (continuous_const.add (Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).add
        (Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id)))
    · intro wn; linarith [Real.exp_pos (-23 / 5 + (7 / 5) * wn), Real.exp_pos (-42 / 5 + 2 * wn)]
  have hc_d1 : Continuous outageD1Lo := by
    unfold outageD1Lo PathSample.logNorm
    exact Real.continuous_exp.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const)
  have hc_d2 : Continuous outageD2Hi := by
    unfold outageD2Hi PathSample.logNorm
    exact Real.continuous_exp.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const)
  have hc_w : Continuous outageWLo := by
    unfold outageWLo
    exact continuous_sigmoid.comp
      ((continuous_const.sub (continuous_const.mul continuous_id)).sub continuous_const)
  have hc_lam : Continuous outageLamLo := by
    unfold outageLamLo
    exact (hc_w.mul hc_load).div hc_d2 fun wn => (outageD2Hi_pos wn).ne'
  have hc_prod : Continuous fun wn =>
      outageLamLo wn * Real.exp (-outageLamLo wn - (remoteBlockDur dep u + 1) / outageD1Lo wn) :=
    hc_lam.mul (Real.continuous_exp.comp
      (hc_lam.neg.sub (continuous_const.div hc_d1 fun wn => (outageD1Lo_pos wn).ne')))
  unfold outageWinProbAt
  exact measurable_const.mul (ENNReal.measurable_ofReal.comp hc_prod.measurable)

/-- Conditional-on-macro-fields per-speaker remote-delivery cost floor (zero for local speakers
or when `¬ u < 1`). -/
def unifiedRemoteSpeakerFloorAt [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (r : Fin R) (mc : MacroSpace H R) : ℝ≥0∞ :=
  if dep.host r ≠ dep.sender ∧ u < 1 then
    ENNReal.ofReal (remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate)
      / (remWinSize u : ℝ))
      * outageWinProbAt dep u (xiPairNetMc mc dep.sender (dep.host r))
  else 0

/-- Conditional-on-macro-fields speaker-averaged remote-delivery cost floor. -/
def unifiedRemoteDeliveryFloorAt [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (mc : MacroSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, unifiedRemoteSpeakerFloorAt dep c u r mc

/-- Unconditional per-speaker remote-delivery cost floor integrated over `macroMeasure`. -/
def unifiedRemoteSpeakerFloor [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (r : Fin R) : ℝ≥0∞ :=
  ∫⁻ mc : MacroSpace H R, unifiedRemoteSpeakerFloorAt dep c u r mc ∂macroMeasure

/-- **Unconditional remote-delivery outage/pause cost floor on `UnifiedWorld`**. -/
def unifiedRemoteDeliveryFloor [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ mc : MacroSpace H R, unifiedRemoteDeliveryFloorAt dep c u mc ∂macroMeasure

theorem measurable_unifiedRemoteSpeakerFloorAt [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : ℝ) (r : Fin R) :
    Measurable (unifiedRemoteSpeakerFloorAt dep c u r) := by
  by_cases h : dep.host r ≠ dep.sender ∧ u < 1
  · have heq : unifiedRemoteSpeakerFloorAt dep c u r
        = fun mc => ENNReal.ofReal (remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate)
            / (remWinSize u : ℝ))
          * outageWinProbAt dep u (xiPairNetMc mc dep.sender (dep.host r)) :=
      funext fun mc => by unfold unifiedRemoteSpeakerFloorAt; exact ite_eq_left h
    rw [heq]
    exact measurable_const.mul
      ((measurable_outageWinProbAt dep u).comp (measurable_xiPairNetMc dep.sender (dep.host r)))
  · have heq : unifiedRemoteSpeakerFloorAt dep c u r = fun _ => 0 :=
      funext fun mc => by unfold unifiedRemoteSpeakerFloorAt; exact ite_eq_right h
    rw [heq]; exact measurable_const

theorem unifiedRemoteDeliveryFloor_eq_avg [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (u : ℝ) :
    unifiedRemoteDeliveryFloor dep c u
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, unifiedRemoteSpeakerFloor dep c u r := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedRemoteDeliveryFloor, unifiedRemoteDeliveryFloorAt]
  unfold unifiedRemoteDeliveryFloor unifiedRemoteDeliveryFloorAt unifiedRemoteSpeakerFloor
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))]
  congr 1
  exact lintegral_finsetSum Finset.univ fun r _ =>
    measurable_unifiedRemoteSpeakerFloorAt dep c u r

theorem unifiedRemoteSpeakerFloorAt_pos [DecidableEq H] (dep : Deployment H R) {c : Weights}
    {u : ℝ} {r : Fin R} (hr : dep.host r ≠ dep.sender) (hm : 0 < c.missed) (hl : 0 < c.latency)
    (hu : u < 1) (mc : MacroSpace H R) :
    0 < unifiedRemoteSpeakerFloorAt dep c u r mc := by
  unfold unifiedRemoteSpeakerFloorAt
  rw [ite_eq_left ⟨hr, hu⟩]
  have hcoeff : 0 < remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate)
      / (remWinSize u : ℝ) :=
    div_pos (mul_pos (mul_pos (remoteUnitCost_pos dep hm hl hu) dep.rate_pos) (Real.exp_pos _))
      (by exact_mod_cast remWinSize_pos u)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hcoeff).ne' (outageWinProbAt_pos dep u _).ne'

theorem unifiedRemoteDeliveryFloorAt_pos [DecidableEq H] (dep : Deployment H R) {c : Weights}
    {u : ℝ} (hrem : ∃ r : Fin R, dep.host r ≠ dep.sender) (hm : 0 < c.missed) (hl : 0 < c.latency)
    (hu : u < 1) (mc : MacroSpace H R) :
    0 < unifiedRemoteDeliveryFloorAt dep c u mc := by
  obtain ⟨r₀, hr₀⟩ := hrem
  unfold unifiedRemoteDeliveryFloorAt
  have hsum : 0 < ∑ r : Fin R, unifiedRemoteSpeakerFloorAt dep c u r mc :=
    lt_of_lt_of_le (unifiedRemoteSpeakerFloorAt_pos dep hr₀ hm hl hu mc)
      (Finset.single_le_sum (f := fun r => unifiedRemoteSpeakerFloorAt dep c u r mc)
        (fun _ _ => zero_le) (Finset.mem_univ r₀))
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top R)) hsum.ne'

theorem unifiedRemoteDeliveryFloor_pos [DecidableEq H] (dep : Deployment H R) {c : Weights}
    {u : ℝ} (hrem : ∃ r : Fin R, dep.host r ≠ dep.sender) (hm : 0 < c.missed) (hl : 0 < c.latency)
    (hu : u < 1) :
    0 < unifiedRemoteDeliveryFloor dep c u := by
  unfold unifiedRemoteDeliveryFloor
  have hmeas : Measurable (unifiedRemoteDeliveryFloorAt dep c u) :=
    measurable_const.mul (Finset.measurable_sum _ fun r _ =>
      measurable_unifiedRemoteSpeakerFloorAt dep c u r)
  rw [lintegral_pos_iff_support hmeas]
  have hsupp : Function.support (unifiedRemoteDeliveryFloorAt dep c u) = Set.univ := by
    ext mc; simp [Function.mem_support, (unifiedRemoteDeliveryFloorAt_pos dep hrem hm hl hu mc).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-! #### Conditional-measure Fubini helper and probability of the outage window trigger -/

private theorem nonMacroMeasure_inter_cond_pred
    (P₁ : {c : HyperCoord H R // ¬ isMacroCoord c} → Prop)
    (P₂ : DynCoord H R → Prop) [DecidablePred P₁] [DecidablePred P₂]
    {A E : Set (NonMacroSpace H R)} (hAm : MeasurableSet A) (hEm : MeasurableSet E)
    (hAinv : ∀ rem rem' : NonMacroSpace H R,
      (∀ c, ¬ P₁ c → rem'.1 c = rem.1 c) → (∀ c, ¬ P₂ c → rem'.2 c = rem.2 c) →
      (rem' ∈ A ↔ rem ∈ A))
    (q : ℝ≥0∞)
    (hfiber : ∀ rem ∈ A, q ≤
      ((Measure.infinitePi fun c : {c : {c : HyperCoord H R // ¬ isMacroCoord c} // P₁ c} =>
          hyperCoordLaw c.1.1).prod
       (Measure.infinitePi fun c : {c : DynCoord H R // P₂ c} => dynCoordLaw c.1))
        {y | ((fun c => if h : P₁ c then y.1 ⟨c, h⟩ else rem.1 c),
              (fun c => if h : P₂ c then y.2 ⟨c, h⟩ else rem.2 c)) ∈ E}) :
    nonMacroMeasure A * q ≤ nonMacroMeasure (A ∩ E) := by
  let e₁ := splitPiEquiv P₁ (fun c : {c : HyperCoord H R // ¬ isMacroCoord c} => c.1.Val)
  let e₂ := splitPiEquiv P₂ (DynCoord.Val (H := H) (R := R))
  have hmp₁ := measurePreserving_splitPiEquiv P₁
    (fun c : {c : HyperCoord H R // ¬ isMacroCoord c} => hyperCoordLaw c.1)
  have hmp₂ := measurePreserving_splitPiEquiv P₂ (dynCoordLaw (H := H) (R := R))
  let hlaw₁ : Measure ((c : {c : {c : HyperCoord H R // ¬ isMacroCoord c} // P₁ c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  let hlaw₁' :
      Measure ((c : {c : {c : HyperCoord H R // ¬ isMacroCoord c} // ¬ P₁ c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  let dlaw₂ : Measure ((c : {c : DynCoord H R // P₂ c}) → c.1.Val) :=
    Measure.infinitePi fun c => dynCoordLaw c.1
  let dlaw₂' : Measure ((c : {c : DynCoord H R // ¬ P₂ c}) → c.1.Val) :=
    Measure.infinitePi fun c => dynCoordLaw c.1
  have _ : IsProbabilityMeasure hlaw₁ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure hlaw₁' :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure dlaw₂ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure dlaw₂' :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let φ : NonMacroSpace H R ≃ᵐ
      ((((c : {c // ¬ P₁ c}) → c.1.1.Val) × ((c : {c // ¬ P₂ c}) → c.1.Val))
        × (((c : {c // P₁ c}) → c.1.1.Val) × ((c : {c // P₂ c}) → c.1.Val))) :=
    (e₁.prodCongr e₂).trans prodSwap23
  have hmp_φ : MeasurePreserving φ nonMacroMeasure
      ((hlaw₁'.prod dlaw₂').prod (hlaw₁.prod dlaw₂)) :=
    (measurePreserving_prodSwap23 hlaw₁ hlaw₁' dlaw₂ dlaw₂').comp (hmp₁.prod hmp₂)
  have hne : Nonempty (NonMacroSpace H R) := by
    by_contra h
    have he : IsEmpty (NonMacroSpace H R) := not_nonempty_iff.mp h
    have h0 : nonMacroMeasure (H := H) (R := R) Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr he, measure_empty]
    rw [measure_univ] at h0; exact one_ne_zero h0
  let rem₀ : NonMacroSpace H R := Classical.arbitrary (NonMacroSpace H R)
  let A' : Set (((c : {c // ¬ P₁ c}) → c.1.1.Val) × ((c : {c // ¬ P₂ c}) → c.1.Val)) :=
    {x | φ.symm (x, (φ rem₀).2) ∈ A}
  have hA'm : MeasurableSet A' :=
    hAm.preimage (φ.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hpreA : φ ⁻¹' (A' ×ˢ Set.univ) = A := by
    ext rem
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A', Set.mem_ofPred_eq]
    refine hAinv rem (φ.symm ((φ rem).1, (φ rem₀).2)) ?_ ?_
    · intro c hc
      change (if h : P₁ c then rem₀.1 c else rem.1 c) = rem.1 c
      exact dite_eq_right hc
    · intro c hc
      change (if h : P₂ c then rem₀.2 c else rem.2 c) = rem.2 c
      exact dite_eq_right hc
  have hA_eq : (hlaw₁'.prod dlaw₂') A' = nonMacroMeasure A := by
    rw [← hpreA, hmp_φ.measure_preimage (hA'm.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one]
  let AE' := φ.symm ⁻¹' (A ∩ E)
  have hAE'm : MeasurableSet AE' := (hAm.inter hEm).preimage φ.symm.measurable
  have hpreAE : φ ⁻¹' AE' = A ∩ E := by ext rem; simp [AE']
  rw [← hpreAE, hmp_φ.measure_preimage hAE'm.nullMeasurableSet, Measure.prod_apply hAE'm, ← hA_eq]
  calc (hlaw₁'.prod dlaw₂') A' * q
      = ∫⁻ _x in A', q ∂(hlaw₁'.prod dlaw₂') := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in A', (hlaw₁.prod dlaw₂) (Prod.mk x ⁻¹' AE') ∂(hlaw₁'.prod dlaw₂') := by
        refine setLIntegral_mono' hA'm fun x hx => ?_
        have hrem_in : φ.symm (x, (φ rem₀).2) ∈ A := hx
        refine (hfiber (φ.symm (x, (φ rem₀).2)) hrem_in).trans (measure_mono fun y hy => ?_)
        have hpt : φ.symm (x, y)
            = ((fun c => if h : P₁ c then y.1 ⟨c, h⟩
                  else (φ.symm (x, (φ rem₀).2)).1 c),
               (fun c => if h : P₂ c then y.2 ⟨c, h⟩
                  else (φ.symm (x, (φ rem₀).2)).2 c)) := by
          refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
          · by_cases h : P₁ c
            · have h1 : (φ.symm (x, y)).1 c = y.1 ⟨c, h⟩ := by
                change (if h' : P₁ c then y.1 ⟨c, h'⟩ else x.1 ⟨c, h'⟩) = y.1 ⟨c, h⟩
                exact dite_eq_left h
              dsimp only; rw [h1, dite_eq_left h]
            · have h1 : (φ.symm (x, y)).1 c = x.1 ⟨c, h⟩ := by
                change (if h' : P₁ c then y.1 ⟨c, h'⟩ else x.1 ⟨c, h'⟩) = x.1 ⟨c, h⟩
                exact dite_eq_right h
              have h2 : (φ.symm (x, (φ rem₀).2)).1 c = x.1 ⟨c, h⟩ := by
                change (if h' : P₁ c then (φ rem₀).2.1 ⟨c, h'⟩ else x.1 ⟨c, h'⟩) = x.1 ⟨c, h⟩
                exact dite_eq_right h
              dsimp only; rw [h1, dite_eq_right h, h2]
          · by_cases h : P₂ c
            · have h1 : (φ.symm (x, y)).2 c = y.2 ⟨c, h⟩ := by
                change (if h' : P₂ c then y.2 ⟨c, h'⟩ else x.2 ⟨c, h'⟩) = y.2 ⟨c, h⟩
                exact dite_eq_left h
              dsimp only; rw [h1, dite_eq_left h]
            · have h1 : (φ.symm (x, y)).2 c = x.2 ⟨c, h⟩ := by
                change (if h' : P₂ c then y.2 ⟨c, h'⟩ else x.2 ⟨c, h'⟩) = x.2 ⟨c, h⟩
                exact dite_eq_right h
              have h2 : (φ.symm (x, (φ rem₀).2)).2 c = x.2 ⟨c, h⟩ := by
                change (if h' : P₂ c then (φ rem₀).2.2 ⟨c, h'⟩ else x.2 ⟨c, h'⟩) = x.2 ⟨c, h⟩
                exact dite_eq_right h
              dsimp only; rw [h1, dite_eq_right h, h2]
        have hA_xy : φ.symm (x, y) ∈ A := (hAinv (φ.symm (x, (φ rem₀).2)) (φ.symm (x, y))
          (fun c hc => by rw [hpt]; exact dite_eq_right hc)
          (fun c hc => by rw [hpt]; exact dite_eq_right hc)).mpr hrem_in
        have hE_xy : φ.symm (x, y) ∈ E := by rw [hpt]; exact hy
        exact ⟨hA_xy, hE_xy⟩
    _ ≤ ∫⁻ x, (hlaw₁.prod dlaw₂) (Prod.mk x ⁻¹' AE') ∂(hlaw₁'.prod dlaw₂') :=
        setLIntegral_le_lintegral _ _

/-- Sufficient measurable burst-outage event on window `m` of speaker `r`, forcing
`RemoteBlocked` across `[outAt r (m * W) - remoteLookback, outAt r ((m + 1) * W)]` whenever
`Tame (outRaw ...)` holds. -/
def outageSuffEvent (dep : Deployment H R) (u : ℝ) (r : Fin R) (m : ℕ) : Set (UnifiedSpace H R) :=
  let i := dep.sender
  let j := dep.host r
  {p | let t_m := PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (m * remWinSize u)
          - remoteLookback dep
       let m₀ := PathSample.linkRegime (extractHyper p.1) i j (t_m - 1)
       let wn := PathSample.xiPairNet (extractHyper p.1) i j
       let lamSw := PathSample.linkSwRate (extractHyper p.1) i j
       let a₁ := regimeCumIntensity (extractHyper p.1 (.swLinkCells i j)) lamSw
         (outageRate₁ (extractHyper p.1) i j) m₀ (t_m - 1)
       p.1 (.swLinkRateG i j) ∈ Set.Icc (-1 : ℝ) 1
       ∧ pausedPath (p.1 (.swLinkCells i j)) (lamSw * t_m)
           - pausedPath (p.1 (.swLinkCells i j)) (lamSw * (t_m - 1)) = 0
       ∧ p.1 (.linkRegimeParam i j 0 m₀) ∈ Set.Icc (-1 : ℝ) 1
       ∧ p.1 (.linkRegimeParam i j 2 m₀) ∈ Set.Icc (-1 : ℝ) 1
       ∧ p.1 (.linkRegimeParam i j 7 m₀) ∈ Set.Icc (-1 : ℝ) 1
       ∧ p.1 (.linkRegimeParam i j 8 m₀) ∈ Set.Icc (-1 : ℝ) 1
       ∧ p.1 (.linkRegimeParam i j 9 m₀) ∈ Set.Icc (-1 : ℝ) 1
       ∧ (remoteBlockDur dep u + 1) / outageD1Lo wn
           < pausedPath (p.2 (.outageCells i j 0 m₀)) (a₁ + outageLamLo wn)
             - pausedPath (p.2 (.outageCells i j 0 m₀)) a₁}

private theorem measurable_outageCumIntensity₁_comp (i j : H) (m : ℤ)
    {t : UnifiedSpace H R → Time} (ht : Measurable t) :
    Measurable fun p : UnifiedSpace H R =>
      regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper p.1) i j)
        (outageRate₁ (extractHyper p.1) i j) m (t p) := by
  have heq : (fun p : UnifiedSpace H R =>
      regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper p.1) i j)
        (outageRate₁ (extractHyper p.1) i j) m (t p))
      = (fun q : UnifiedSpace H R × Time =>
          regimeCumIntensity (extractHyper q.1.1 (.swLinkCells i j))
            (PathSample.linkSwRate (extractHyper q.1.1) i j)
            (outageRate₁ (extractHyper q.1.1) i j) m q.2) ∘ fun p => (id p, t p) := rfl
  rw [heq]
  exact (measurable_outageCumIntensity₁_uncurry (H := H) (R := R) i j m).comp
    (measurable_id.prodMk ht)

theorem measurableSet_outageSuffEvent (dep : Deployment H R) (u : ℝ) (r : Fin R) (m : ℕ) :
    MeasurableSet (outageSuffEvent dep u r m) := by
  set i := dep.sender
  set j := dep.host r
  let tm : UnifiedSpace H R → Time := fun p =>
    PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (m * remWinSize u)
      - remoteLookback dep
  have htm : Measurable tm := (measurable_outAt dep r (m * remWinSize u)).sub measurable_const
  let Mlink : UnifiedSpace H R → ℤ := fun p =>
    PathSample.linkRegime (extractHyper p.1) i j (tm p - 1)
  have hMl : Measurable Mlink := measurable_linkRegime_comp i j (htm.sub measurable_const)
  have hrate : Measurable fun p : UnifiedSpace H R =>
      PathSample.linkSwRate (extractHyper p.1) i j := by
    unfold PathSample.linkSwRate PathSample.logNorm
    exact Real.continuous_exp.measurable.comp (measurable_const.add
      (measurable_const.mul ((measurable_pi_apply (HyperCoord.swLinkRateG i j)).comp
        measurable_fst)))
  have hsw_m : Measurable fun p : UnifiedSpace H R =>
      pausedPath (p.1 (.swLinkCells i j)) (PathSample.linkSwRate (extractHyper p.1) i j * tm p)
        - pausedPath (p.1 (.swLinkCells i j))
            (PathSample.linkSwRate (extractHyper p.1) i j * (tm p - 1)) :=
    (measurable_pausedPath_uncurry.comp
      (((measurable_pi_apply (HyperCoord.swLinkCells i j)).comp measurable_fst).prodMk
        (hrate.mul htm))).sub
    (measurable_pausedPath_uncurry.comp
      (((measurable_pi_apply (HyperCoord.swLinkCells i j)).comp measurable_fst).prodMk
        (hrate.mul (htm.sub measurable_const))))
  have hwn : Measurable fun p : UnifiedSpace H R => PathSample.xiPairNet (extractHyper p.1) i j :=
    measurable_xiPairNet (H := H) (R := R) i j
  have hd1 : Measurable fun p : UnifiedSpace H R =>
      outageD1Lo (PathSample.xiPairNet (extractHyper p.1) i j) := by
    unfold outageD1Lo PathSample.logNorm
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul hwn)).add measurable_const)
  have hlam : Measurable fun p : UnifiedSpace H R =>
      outageLamLo (PathSample.xiPairNet (extractHyper p.1) i j) := by
    have hload : Measurable fun p : UnifiedSpace H R =>
        outageLoadLo (PathSample.xiPairNet (extractHyper p.1) i j) := by
      unfold outageLoadLo
      exact measurable_const.mul ((Real.continuous_exp.measurable.comp
        (measurable_const.add (measurable_const.mul hwn))).div
        ((measurable_const.add (Real.continuous_exp.measurable.comp
          (measurable_const.add (measurable_const.mul hwn)))).add
          (Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul hwn)))))
    have hd2 : Measurable fun p : UnifiedSpace H R =>
        outageD2Hi (PathSample.xiPairNet (extractHyper p.1) i j) := by
      unfold outageD2Hi PathSample.logNorm
      exact Real.continuous_exp.measurable.comp
        ((measurable_const.add (measurable_const.mul hwn)).add measurable_const)
    have hw : Measurable fun p : UnifiedSpace H R =>
        outageWLo (PathSample.xiPairNet (extractHyper p.1) i j) := by
      unfold outageWLo
      exact measurable_sigmoid.comp
        ((measurable_const.sub (measurable_const.mul hwn)).sub measurable_const)
    exact (hw.mul hload).div hd2
  have hunion : outageSuffEvent dep u r m = ⋃ k : ℤ,
      ({p | Mlink p = k}
        ∩ {p | p.1 (.swLinkRateG i j) ∈ Set.Icc (-1 : ℝ) 1}
        ∩ {p | pausedPath (p.1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper p.1) i j * tm p)
            - pausedPath (p.1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper p.1) i j * (tm p - 1)) = 0}
        ∩ {p | p.1 (.linkRegimeParam i j 0 k) ∈ Set.Icc (-1 : ℝ) 1}
        ∩ {p | p.1 (.linkRegimeParam i j 2 k) ∈ Set.Icc (-1 : ℝ) 1}
        ∩ {p | p.1 (.linkRegimeParam i j 7 k) ∈ Set.Icc (-1 : ℝ) 1}
        ∩ {p | p.1 (.linkRegimeParam i j 8 k) ∈ Set.Icc (-1 : ℝ) 1}
        ∩ {p | p.1 (.linkRegimeParam i j 9 k) ∈ Set.Icc (-1 : ℝ) 1}
        ∩ {p | (remoteBlockDur dep u + 1)
              / outageD1Lo (PathSample.xiPairNet (extractHyper p.1) i j)
            < pausedPath (p.2 (.outageCells i j 0 k))
                (regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
                  (PathSample.linkSwRate (extractHyper p.1) i j)
                  (outageRate₁ (extractHyper p.1) i j) k (tm p - 1)
                  + outageLamLo (PathSample.xiPairNet (extractHyper p.1) i j))
              - pausedPath (p.2 (.outageCells i j 0 k))
                (regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
                  (PathSample.linkSwRate (extractHyper p.1) i j)
                  (outageRate₁ (extractHyper p.1) i j) k (tm p - 1))}) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, outageSuffEvent, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨Mlink p, ⟨⟨⟨⟨⟨⟨⟨⟨rfl, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩,
        h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2⟩⟩
    · rintro ⟨k, ⟨⟨⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun k => ?_
  have hI : Measurable fun p : UnifiedSpace H R =>
      regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper p.1) i j)
        (outageRate₁ (extractHyper p.1) i j) k (tm p - 1) :=
    measurable_outageCumIntensity₁_comp i j k (htm.sub measurable_const)
  have hpp : Measurable fun p : UnifiedSpace H R =>
      pausedPath (p.2 (.outageCells i j 0 k))
          (regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
            (PathSample.linkSwRate (extractHyper p.1) i j)
            (outageRate₁ (extractHyper p.1) i j) k (tm p - 1)
            + outageLamLo (PathSample.xiPairNet (extractHyper p.1) i j))
        - pausedPath (p.2 (.outageCells i j 0 k))
          (regimeCumIntensity (extractHyper p.1 (.swLinkCells i j))
            (PathSample.linkSwRate (extractHyper p.1) i j)
            (outageRate₁ (extractHyper p.1) i j) k (tm p - 1)) :=
    (measurable_pausedPath_uncurry.comp
      (((measurable_pi_apply (DynCoord.outageCells (R := R) i j 0 k)).comp measurable_snd).prodMk
        (hI.add hlam))).sub
    (measurable_pausedPath_uncurry.comp
      (((measurable_pi_apply (DynCoord.outageCells (R := R) i j 0 k)).comp measurable_snd).prodMk
        hI))
  have hparam : ∀ idx : Fin 30, MeasurableSet
      {p : UnifiedSpace H R | p.1 (.linkRegimeParam i j idx k) ∈ Set.Icc (-1 : ℝ) 1} :=
    fun idx => measurableSet_Icc.preimage
      ((measurable_pi_apply (HyperCoord.linkRegimeParam i j idx k)).comp measurable_fst)
  exact ((((((((hMl (measurableSet_singleton k)).inter
    (measurableSet_Icc.preimage ((measurable_pi_apply (HyperCoord.swLinkRateG i j)).comp
      measurable_fst))).inter
    (hsw_m (measurableSet_singleton 0))).inter
    (hparam 0)).inter (hparam 2)).inter (hparam 7)).inter (hparam 8)).inter (hparam 9)).inter
    (measurableSet_lt (measurable_const.div hd1) hpp)

/-- Whenever `Tame (outRaw ...)` holds, membership in `outageSuffEvent dep u r m` guarantees
`RemoteBlocked` across `[outAt r (m * W) - remoteLookback, outAt r ((m + 1) * W)]`. -/
theorem remoteBlocked_of_mem_outageSuffEvent [DecidableEq H] (dep : Deployment H R) (u : ℝ)
    (r : Fin R) (m : ℕ) (p : UnifiedSpace H R)
    (htame : Tame (outRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)))
    (hmem : p ∈ outageSuffEvent dep u r m) :
    RemoteBlocked dep p r
      (((unifiedWorld dep p).speaker r).out (m * remWinSize u) - remoteLookback dep)
      (((unifiedWorld dep p).speaker r).out ((m + 1) * remWinSize u)) := by
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  set i := dep.sender
  set j := dep.host r
  set W := remWinSize u
  set t_m := PathSample.outAt θ ω dep r (m * W) - remoteLookback dep
  set m₀ := PathSample.linkRegime θ i j (t_m - 1)
  set wn := PathSample.xiPairNet θ i j
  set lamSw := PathSample.linkSwRate θ i j
  set a₁ := regimeCumIntensity (θ (.swLinkCells i j)) lamSw (outageRate₁ θ i j) m₀ (t_m - 1)
  set b₁ := regimeCumIntensity (θ (.swLinkCells i j)) lamSw (outageRate₁ θ i j) m₀ t_m
  set a₂ := regimeCumIntensity (θ (.swLinkCells i j)) lamSw (outageRate₂ θ i j) m₀ (t_m - 1)
  set b₂ := regimeCumIntensity (θ (.swLinkCells i j)) lamSw (outageRate₂ θ i j) m₀ t_m
  obtain ⟨_, hsw0, hp0, hp2, hp7, hp8, hp9, hjump⟩ := hmem
  have hreg := extractRegular p.1 p.2
  have hsw_eq : θ (.swLinkCells i j) (lamSw * t_m) = θ (.swLinkCells i j) (lamSw * (t_m - 1)) := by
    have : pausedPath (p.1 (.swLinkCells i j)) (lamSw * t_m)
        = pausedPath (p.1 (.swLinkCells i j)) (lamSw * (t_m - 1)) := sub_eq_zero.mp hsw0
    exact this
  have hreg_tm : regimeIdx (θ (.swLinkCells i j)) lamSw t_m = m₀ := by
    unfold m₀ PathSample.linkRegime regimeIdx
    rw [hsw_eq]
  have hlam_nn : 0 ≤ lamSw := (PathSample.logNorm_pos _ _ _).le
  have hsub := switchedCoxRaw_sub_single_regime (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    hlam_nn (mean₁ := PathSample.outageMean₁ θ i j) (mean₂ := PathSample.outageMean₂ θ i j)
    (fun k => continuous_outageRate₁ hreg i j k) (fun k => continuous_outageRate₂ hreg i j k)
    (outageRate₁_nonneg θ i j) (outageRate₂_nonneg θ i j)
    (outageRate₁_le θ i j) (outageRate₂_le θ i j)
    (fun k => hreg.outage_zero i j 0 k) (fun k => hreg.outage_zero i j 1 k)
    (show t_m - 1 ≤ t_m by linarith) rfl hreg_tm
  have hlam_int : outageLamLo wn ≤ b₁ - a₁ := by
    have hdiff := regimeCumIntensity_sub (hreg.swLink_mono i j) hlam_nn
      m₀ (continuous_outageRate₁ hreg i j m₀) (outageRate₁_nonneg θ i j m₀)
      (outageRate₁_le θ i j m₀) (t_m - 1) t_m
    rw [hdiff]
    calc outageLamLo wn
        = ∫ _v in (t_m - 1)..t_m, outageLamLo wn := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ v in (t_m - 1)..t_m,
            if regimeIdx (θ (.swLinkCells i j)) lamSw v = m₀
            then outageRate₁ θ i j m₀ v else 0 := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (intervalIntegrable_regimeRate (hreg.swLink_mono i j) hlam_nn
              m₀ (continuous_outageRate₁ hreg i j m₀) (outageRate₁_nonneg θ i j m₀)
              (outageRate₁_le θ i j m₀) (t_m - 1) t_m) fun v hv => ?_
          have h1 : m₀ ≤ regimeIdx (θ (.swLinkCells i j)) lamSw v :=
            regimeIdx_mono (hreg.swLink_mono i j) hlam_nn hv.1
          have h2 : regimeIdx (θ (.swLinkCells i j)) lamSw v ≤ m₀ := by
            rw [← hreg_tm]
            exact regimeIdx_mono (hreg.swLink_mono i j) hlam_nn hv.2
          rw [ite_eq_left (le_antisymm h2 h1)]
          exact outageLamLo_le_outageRate₁ θ i j m₀ v hp0 hp2 hp7 hp8 hp9
  have hp1_ge : ω (.outageCells i j 0 m₀) (a₁ + outageLamLo wn)
      ≤ ω (.outageCells i j 0 m₀) b₁ :=
    hreg.outage_mono i j 0 m₀ (by linarith)
  have hp2_nn : 0 ≤ PathSample.outageMean₂ θ i j m₀
      * (ω (.outageCells i j 1 m₀) b₂ - ω (.outageCells i j 1 m₀) a₂) :=
    mul_nonneg (PathSample.logNorm_pos _ _ _).le (sub_nonneg.mpr
      (hreg.outage_mono i j 1 m₀ (regimeCumIntensity_mono (hreg.swLink_mono i j)
        hlam_nn m₀ (continuous_outageRate₂ hreg i j m₀)
        (outageRate₂_nonneg θ i j m₀) (outageRate₂_le θ i j m₀) (by linarith))))
  have hd1_ge : outageD1Lo wn ≤ PathSample.outageMean₁ θ i j m₀ :=
    outageD1Lo_le_outageMean₁ θ i j m₀ hp7
  have hjump_mul : remoteBlockDur dep u + 1
      < outageD1Lo wn * (ω (.outageCells i j 0 m₀) (a₁ + outageLamLo wn)
          - ω (.outageCells i j 0 m₀) a₁) := by
    have hjump' : (remoteBlockDur dep u + 1) / outageD1Lo wn
        < ω (.outageCells i j 0 m₀) (a₁ + outageLamLo wn) - ω (.outageCells i j 0 m₀) a₁ := hjump
    have hlt := (div_lt_iff₀ (outageD1Lo_pos wn)).mp hjump'
    linarith
  have hraw_jump : remoteBlockDur dep u + 1
      < outRaw θ ω i j t_m - outRaw θ ω i j (t_m - 1) := by
    have h1 : 0 ≤ ω (.outageCells i j 0 m₀) (a₁ + outageLamLo wn) - ω (.outageCells i j 0 m₀) a₁ :=
      sub_nonneg.mpr (hreg.outage_mono i j 0 m₀ (by linarith [outageLamLo_pos wn]))
    have h2 : outageD1Lo wn * (ω (.outageCells i j 0 m₀) (a₁ + outageLamLo wn)
          - ω (.outageCells i j 0 m₀) a₁)
        ≤ PathSample.outageMean₁ θ i j m₀ * (ω (.outageCells i j 0 m₀) b₁
          - ω (.outageCells i j 0 m₀) a₁) :=
      mul_le_mul hd1_ge (by linarith) h1 (PathSample.logNorm_pos _ _ _).le
    have hsub' : outRaw θ ω i j t_m - outRaw θ ω i j (t_m - 1)
        = PathSample.outageMean₁ θ i j m₀
            * (ω (.outageCells i j 0 m₀) b₁ - ω (.outageCells i j 0 m₀) a₁)
          + PathSample.outageMean₂ θ i j m₀
            * (ω (.outageCells i j 1 m₀) b₂ - ω (.outageCells i j 1 m₀) a₂) := hsub
    linarith [hsub', hjump_mul, h2, hp2_nn]
  have hout_eq : PathSample.outage θ ω i j = outRaw θ ω i j :=
    outage_eq_outageRaw_of_tame p i j htame
  have hbl_ge : remoteBlockDur dep u ≤ backlog (PathSample.outage θ ω i j) t_m := by
    rw [hout_eq]
    have his := isBacklog_backlog htame (outageRaw_monotone p i j) t_m
    have hle : outRaw θ ω i j t_m - outRaw θ ω i j (t_m - 1) - (t_m - (t_m - 1))
        ≤ backlog (outRaw θ ω i j) t_m :=
      his.1 ⟨t_m - 1, by linarith, rfl⟩
    linarith
  have hout_span : PathSample.outAt θ ω dep r ((m + 1) * W) - t_m ≤ remoteBlockDur dep u := by
    have hstep := (devTimeOf_sub_bounds θ ω hreg dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r))
      (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.mul_le_mul_right W (Nat.le_succ m) :
          ((m * W : ℕ) : ℝ) ≤ (((m + 1) * W : ℕ) : ℝ)) dep.rate_pos.le)).2
    have hcast : (((m + 1) * W : ℕ) : ℝ) / dep.rate - ((m * W : ℕ) : ℝ) / dep.rate
        = (W : ℝ) / dep.rate := by
      have hmn : ((m + 1) * W : ℕ) = m * W + W := by ring
      rw [hmn]; push_cast; ring
    rw [hcast, ← mul_div_assoc] at hstep
    change PathSample.devTimeOf θ ω dep (some (dep.device r))
        (PathSample.devStartTime ω (dep.device r)) (((m + 1) * W : ℕ) / dep.rate)
      - (PathSample.devTimeOf θ ω dep (some (dep.device r))
        (PathSample.devStartTime ω (dep.device r)) ((m * W : ℕ) / dep.rate) - remoteLookback dep)
      ≤ remoteLookback dep + Real.exp maxClockLogRate * (W : ℝ) / dep.rate
    linarith
  exact remoteBlocked_of_outage_backlog dep p r (hout_span.trans hbl_ge)

/-- Conditional-on-macro-fields probability lower bound for `startGoodRem ∩ outageSuffEvent`. -/
theorem nonMacroMeasure_startGood_inter_outageSuffEvent (dep : Deployment H R)
    (mc : MacroSpace H R) (M₀ u : ℝ) (r : Fin R) (m : ℕ) :
    nonMacroMeasure (startGoodRem dep M₀)
        * outageWinProbAt dep u (xiPairNetMc mc dep.sender (dep.host r))
      ≤ nonMacroMeasure (startGoodRem dep M₀
          ∩ {rem | combineMacro mc rem ∈ outageSuffEvent dep u r m}) := by
  classical
  set i := dep.sender
  set j := dep.host r
  set wn := xiPairNetMc mc i j
  have hcomb_m : Measurable (combineMacro mc) :=
    splitUnified.symm.measurable.comp (measurable_const.prodMk measurable_id)
  let tm : NonMacroSpace H R → Time := fun rem =>
    PathSample.outAt (extractHyper (combineMacro mc rem).1) (extractDyn (combineMacro mc rem).2)
      dep r (m * remWinSize u) - remoteLookback dep
  have htm_m : Measurable tm :=
    ((measurable_outAt dep r (m * remWinSize u)).sub measurable_const).comp hcomb_m
  let Mlink : NonMacroSpace H R → ℤ := fun rem =>
    PathSample.linkRegime (extractHyper (combineMacro mc rem).1) i j (tm rem - 1)
  have hMl_m : Measurable Mlink :=
    (measurable_linkRegime_comp i j
      ((measurable_outAt dep r (m * remWinSize u)).sub measurable_const |>.sub
        measurable_const)).comp hcomb_m
  have hrate_m : Measurable fun rem : NonMacroSpace H R =>
      PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j := by
    have hm : Measurable fun p : UnifiedSpace H R =>
        PathSample.linkSwRate (extractHyper p.1) i j := by
      unfold PathSample.linkSwRate PathSample.logNorm
      exact Real.continuous_exp.measurable.comp (measurable_const.add
        (measurable_const.mul ((measurable_pi_apply (HyperCoord.swLinkRateG i j)).comp
          measurable_fst)))
    exact hm.comp hcomb_m
  -- Clock & startup invariance helper: `tm` is independent of link coords and `outageCells`.
  have htm_eq_of_clock : ∀ rem rem' : NonMacroSpace H R,
      (∀ c : HyperCoord H R,
        c ≠ .swLinkRateG i j → c ≠ .swLinkCells i j →
        (∀ idx k, c ≠ .linkRegimeParam i j idx k) →
        (combineMacro mc rem').1 c = (combineMacro mc rem).1 c) →
      (∀ c : DynCoord H R, (∀ ph k, c ≠ .outageCells i j ph k) → rem'.2 c = rem.2 c) →
      tm rem' = tm rem := by
    intro rem rem' hH' hD
    have hlr := devLogRateAt_eq_of_eq_clock_coords dep (some (dep.device r))
      (hH' _ (by simp) (by simp) (fun _ _ => by simp))
      (hH' _ (by simp) (by simp) (fun _ _ => by simp))
      (fun _ => hH' _ (by simp) (by simp) (fun _ _ => by simp))
      (fun _ => hH' _ (by simp) (by simp) (fun _ _ => by simp))
      (hH' _ (by simp) (by simp) (fun _ _ => by simp))
      (fun _ => hH' _ (by simp) (by simp) (fun _ _ => by simp))
      (fun _ => hH' _ (by simp) (by simp) (fun _ _ => by simp))
      (hD _ (fun _ _ => by simp)) (fun _ => hD _ (fun _ _ => by simp))
      (hD _ (fun _ _ => by simp)) (fun _ => hD _ (fun _ _ => by simp))
    have hst : PathSample.devStartTime (extractDyn rem'.2) (dep.device r)
        = PathSample.devStartTime (extractDyn rem.2) (dep.device r) := by
      unfold PathSample.devStartTime
      change (1 / 4 : ℝ) * rem'.2 (.devStartG (dep.device r))
        = (1 / 4 : ℝ) * rem.2 (.devStartG (dep.device r))
      rw [hD _ (fun _ _ => by simp)]
    dsimp only [tm]
    unfold PathSample.outAt PathSample.devTimeOf
    rw [combineMacro_snd, combineMacro_snd, hlr, hst]
  -- Event `Esw`: `swLinkRateG ∈ [-1, 1]` and no link regime switch on `[tm - 1, tm]`.
  let cSwG : {c : HyperCoord H R // ¬ isMacroCoord c} := ⟨.swLinkRateG i j, by simp [isMacroCoord]⟩
  let cSwC : {c : HyperCoord H R // ¬ isMacroCoord c} := ⟨.swLinkCells i j, by simp [isMacroCoord]⟩
  let Esw : Set (NonMacroSpace H R) :=
    {rem | rem.1 cSwG ∈ Set.Icc (-1 : ℝ) 1
      ∧ pausedPath (rem.1 cSwC)
            (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j * tm rem)
          - pausedPath (rem.1 cSwC)
            (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j * (tm rem - 1)) = 0}
  have hEsw_m : MeasurableSet Esw := by
    have hm1 : MeasurableSet {rem : NonMacroSpace H R | rem.1 cSwG ∈ Set.Icc (-1 : ℝ) 1} :=
      measurableSet_Icc.preimage ((measurable_pi_apply cSwG).comp measurable_fst)
    have hcells_m : Measurable fun rem : NonMacroSpace H R => rem.1 cSwC :=
      (measurable_pi_apply cSwC).comp measurable_fst
    have hdiff_m : Measurable fun rem : NonMacroSpace H R =>
        pausedPath (rem.1 cSwC)
            (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j * tm rem)
          - pausedPath (rem.1 cSwC)
            (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j * (tm rem - 1)) :=
      (measurable_pausedPath_uncurry.comp (hcells_m.prodMk (hrate_m.mul htm_m))).sub
      (measurable_pausedPath_uncurry.comp
        (hcells_m.prodMk (hrate_m.mul (htm_m.sub measurable_const))))
    exact hm1.inter (hdiff_m (measurableSet_singleton 0))
  -- Step 4 (switch event given `startGoodRem`):
  have hsw_bound : nonMacroMeasure (startGoodRem dep M₀)
        * (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) * ENNReal.ofReal (Real.exp (-outageSwRateHi)))
      ≤ nonMacroMeasure (startGoodRem dep M₀ ∩ Esw) := by
    let cG : {c : HyperCoord H R // ¬ isMacroCoord c} := ⟨.swLinkRateG i j, by simp [isMacroCoord]⟩
    let cC : {c : HyperCoord H R // ¬ isMacroCoord c} := ⟨.swLinkCells i j, by simp [isMacroCoord]⟩
    let P₁ : {c : HyperCoord H R // ¬ isMacroCoord c} → Prop := fun c => c = cG ∨ c = cC
    let P₂ : DynCoord H R → Prop := fun _ => False
    refine nonMacroMeasure_inter_cond_pred P₁ P₂ (measurableSet_startGoodRem dep M₀) hEsw_m
      (fun rem rem' _ h2 => by
        simp only [startGoodRem, Set.mem_ofPred_eq, PathSample.devStartTime]
        have hst : ∀ d : Fin R,
            extractDyn rem'.2 (.devStartG d) = extractDyn rem.2 (.devStartG d) :=
          fun d => by
            change rem'.2 (.devStartG d) = rem.2 (.devStartG d)
            exact h2 (.devStartG d) id
        simp_rw [hst])
      (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) * ENNReal.ofReal (Real.exp (-outageSwRateHi))) ?_
    intro rem _
    set t₀ := tm rem
    let μG := Measure.infinitePi fun c : {c : {c : HyperCoord H R // ¬ isMacroCoord c} // P₁ c} =>
      hyperCoordLaw c.1.1
    let μD := Measure.infinitePi fun c : {c : DynCoord H R // P₂ c} => dynCoordLaw c.1
    have _ : IsProbabilityMeasure μG :=
      inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
    have _ : IsProbabilityMeasure μD :=
      inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
    have hc_ne : cG ≠ cC := fun h => by
      have := congrArg Subtype.val h; cases this
    let evPair : ((c : {c // P₁ c}) → c.1.1.Val) × ((c : {c // P₂ c}) → c.1.Val) → ℝ × Cells :=
      fun y => (y.1 ⟨cG, Or.inl rfl⟩, y.1 ⟨cC, Or.inr rfl⟩)
    have hmp_pair : MeasurePreserving evPair (μG.prod μD)
        ((gaussianReal 0 1).prod (cellsLaw 1 (Measure.dirac (1 : ℝ)))) := by
      -- Split `μG` along `· = ⟨cG, _⟩` to get independence of `cG` and `cC`.
      let eG := splitPiEquiv (fun c : {c // P₁ c} => c = ⟨cG, Or.inl rfl⟩)
        (fun c : {c // P₁ c} => c.1.1.Val)
      have hmpG := measurePreserving_splitPiEquiv (fun c : {c // P₁ c} => c = ⟨cG, Or.inl rfl⟩)
        (fun c : {c // P₁ c} => hyperCoordLaw c.1.1)
      let cG1 : {c : {c // P₁ c} // c = ⟨cG, Or.inl rfl⟩} := ⟨⟨cG, Or.inl rfl⟩, rfl⟩
      have hev1 : MeasurePreserving
          (fun x : (c : {c : {c // P₁ c} // c = ⟨cG, Or.inl rfl⟩}) → c.1.1.1.Val => x cG1)
          (Measure.infinitePi fun c : {c : {c // P₁ c} // c = ⟨cG, Or.inl rfl⟩} =>
            hyperCoordLaw c.1.1.1) (gaussianReal 0 1) :=
        measurePreserving_eval_infinitePi _ cG1
      have hne_sub : (⟨cC, Or.inr rfl⟩ : {c // P₁ c}) ≠ ⟨cG, Or.inl rfl⟩ :=
        fun h => hc_ne (congrArg Subtype.val h).symm
      let cC1 : {c : {c // P₁ c} // c ≠ ⟨cG, Or.inl rfl⟩} := ⟨⟨cC, Or.inr rfl⟩, hne_sub⟩
      have hev2 : MeasurePreserving
          (fun x : (c : {c : {c // P₁ c} // c ≠ ⟨cG, Or.inl rfl⟩}) → c.1.1.1.Val => x cC1)
          (Measure.infinitePi fun c : {c : {c // P₁ c} // c ≠ ⟨cG, Or.inl rfl⟩} =>
            hyperCoordLaw c.1.1.1) (cellsLaw 1 (Measure.dirac (1 : ℝ))) :=
        measurePreserving_eval_infinitePi _ cC1
      exact ((hev1.prod hev2).comp hmpG).comp MeasureTheory.measurePreserving_fst
    let S_sw : Set (ℝ × Cells) :=
      {q | q.1 ∈ Set.Icc (-1 : ℝ) 1
        ∧ pausedPath q.2 (PathSample.logNorm (Real.log (1 / 300)) 1 q.1 * t₀)
          - pausedPath q.2 (PathSample.logNorm (Real.log (1 / 300)) 1 q.1 * (t₀ - 1)) = 0}
    have hS_sw_m : MeasurableSet S_sw := by
      have hln : Measurable fun q : ℝ × Cells =>
          PathSample.logNorm (Real.log (1 / 300)) 1 q.1 := by
        unfold PathSample.logNorm
        exact Real.continuous_exp.measurable.comp
          (measurable_const.add (measurable_const.mul measurable_fst))
      have hd : Measurable fun q : ℝ × Cells =>
          pausedPath q.2 (PathSample.logNorm (Real.log (1 / 300)) 1 q.1 * t₀)
            - pausedPath q.2 (PathSample.logNorm (Real.log (1 / 300)) 1 q.1 * (t₀ - 1)) :=
        (measurable_pausedPath_uncurry.comp
          (measurable_snd.prodMk (hln.mul measurable_const))).sub
        (measurable_pausedPath_uncurry.comp
          (measurable_snd.prodMk (hln.mul measurable_const)))
      exact (measurableSet_Icc.preimage measurable_fst).inter (hd (measurableSet_singleton 0))
    have hsub : evPair ⁻¹' S_sw ⊆
        {y | ((fun c => if h : P₁ c then y.1 ⟨c, h⟩ else rem.1 c),
              (fun c => if h : P₂ c then y.2 ⟨c, h⟩ else rem.2 c)) ∈ Esw} := by
      intro y hy
      let rem' : NonMacroSpace H R :=
        ((fun c => if h : P₁ c then y.1 ⟨c, h⟩ else rem.1 c),
         (fun c => if h : P₂ c then y.2 ⟨c, h⟩ else rem.2 c))
      have htm' : tm rem' = t₀ := by
        refine htm_eq_of_clock rem rem' ?_ (fun c _ => by dsimp only [rem']; exact dite_eq_right id)
        intro c h1 h2 _
        by_cases hmc : isMacroCoord c
        · rw [combineMacro_fst_of_macro mc rem' hmc, combineMacro_fst_of_macro mc rem hmc]
        · rw [combineMacro_fst_of_not_macro mc rem' hmc, combineMacro_fst_of_not_macro mc rem hmc]
          have hnotP : ¬ P₁ ⟨c, hmc⟩ := by
            rintro (he | he)
            · exact h1 (congrArg Subtype.val he)
            · exact h2 (congrArg Subtype.val he)
          exact dite_eq_right hnotP
      have hg_val : rem'.1 cG = y.1 ⟨cG, Or.inl rfl⟩ := dite_eq_left (Or.inl rfl)
      have hc_val : rem'.1 cC = y.1 ⟨cC, Or.inr rfl⟩ := dite_eq_left (Or.inr rfl)
      have hrate_val : PathSample.linkSwRate (extractHyper (combineMacro mc rem').1) i j
          = PathSample.logNorm (Real.log (1 / 300)) 1 (y.1 ⟨cG, Or.inl rfl⟩) := by
        unfold PathSample.linkSwRate
        dsimp only [extractHyper, extractHyperCoord, id_eq]
        rw [combineMacro_fst_of_not_macro mc rem' (by simp [isMacroCoord])]
        exact congrArg (PathSample.logNorm (Real.log (1 / 300)) 1) hg_val
      change rem'.1 cG ∈ Set.Icc (-1 : ℝ) 1
        ∧ pausedPath (rem'.1 cC)
              (PathSample.linkSwRate (extractHyper (combineMacro mc rem').1) i j * tm rem')
          - pausedPath (rem'.1 cC)
              (PathSample.linkSwRate (extractHyper (combineMacro mc rem').1) i j * (tm rem' - 1))
          = 0
      rw [hg_val, hc_val, htm', hrate_val]
      exact hy
    calc gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) * ENNReal.ofReal (Real.exp (-outageSwRateHi))
        = ∫⁻ _g in Set.Icc (-1 : ℝ) 1,
            ENNReal.ofReal (Real.exp (-outageSwRateHi)) ∂(gaussianReal 0 1) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ g in Set.Icc (-1 : ℝ) 1,
            cellsLaw 1 (Measure.dirac (1 : ℝ)) (Prod.mk g ⁻¹' S_sw) ∂(gaussianReal 0 1) := by
          refine setLIntegral_mono' measurableSet_Icc fun g hg => ?_
          set lam := PathSample.logNorm (Real.log (1 / 300)) 1 g
          have hlam_pos : 0 < lam := PathSample.logNorm_pos _ _ _
          have hlam_le : lam ≤ outageSwRateHi := by
            unfold lam outageSwRateHi PathSample.logNorm
            exact Real.exp_le_exp.mpr (by linarith [hg.2])
          have hF0 : Measure.dirac (1 : ℝ) (Set.Iic 0) = 0 := by simp
          have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hF0
            (s := lam * (t₀ - 1)) (t := lam * t₀) (by nlinarith)
          have hspan : (1 : ℝ≥0) * (lam * t₀ - lam * (t₀ - 1)) = lam := by
            simp only [NNReal.coe_one, one_mul]; ring
          rw [hspan] at hlaw
          have hmp_sub : MeasurePreserving
              (fun sw : Cells => pausedPath sw (lam * t₀) - pausedPath sw (lam * (t₀ - 1)))
              (cellsLaw 1 (Measure.dirac (1 : ℝ)))
              (pauseLaw (Real.toNNReal lam) (Measure.dirac (1 : ℝ))) :=
            ⟨(measurable_pausedPath _).sub (measurable_pausedPath _), hlaw.map_eq⟩
          have hpre0 : (fun sw : Cells =>
                pausedPath sw (lam * t₀) - pausedPath sw (lam * (t₀ - 1))) ⁻¹' {0}
              = Prod.mk g ⁻¹' S_sw := by
            ext sw
            simp only [Set.mem_preimage, Set.mem_singleton_iff, S_sw, Set.mem_ofPred_eq, hg,
              true_and, lam]
          rw [← hpre0, hmp_sub.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
          have hge := pauseLaw_dirac_one_zero_ge (Real.toNNReal lam)
          rw [Real.coe_toNNReal lam hlam_pos.le] at hge
          exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hlam_le))).trans hge
      _ ≤ ∫⁻ g, cellsLaw 1 (Measure.dirac (1 : ℝ)) (Prod.mk g ⁻¹' S_sw) ∂(gaussianReal 0 1) :=
          setLIntegral_le_lintegral _ _
      _ = ((gaussianReal 0 1).prod (cellsLaw 1 (Measure.dirac (1 : ℝ)))) S_sw :=
          (Measure.prod_apply hS_sw_m).symm
      _ = (μG.prod μD) (evPair ⁻¹' S_sw) :=
          (hmp_pair.measure_preimage hS_sw_m.nullMeasurableSet).symm
      _ ≤ _ := measure_mono hsub
  -- Partition `startGoodRem ∩ outageSuffEvent` over `m₀ = Mlink rem : ℤ`.
  let A₁ : ℤ → Set (NonMacroSpace H R) := fun m₀ =>
    startGoodRem dep M₀ ∩ Esw ∩ {rem | Mlink rem = m₀}
  let Pset : ℤ → Fin 30 → Set (NonMacroSpace H R) := fun m₀ idx =>
    {rem | rem.1 ⟨.linkRegimeParam i j idx m₀, by simp [isMacroCoord]⟩ ∈ Set.Icc (-1 : ℝ) 1}
  let A₂ : ℤ → Set (NonMacroSpace H R) := fun m₀ =>
    A₁ m₀ ∩ Pset m₀ 0 ∩ Pset m₀ 2 ∩ Pset m₀ 7 ∩ Pset m₀ 8 ∩ Pset m₀ 9
  let A₃ : ℤ → Set (NonMacroSpace H R) := fun m₀ =>
    A₂ m₀ ∩ {rem |
      (remoteBlockDur dep u + 1) / outageD1Lo wn
        < pausedPath (rem.2 (.outageCells i j 0 m₀))
            (regimeCumIntensity (extractHyper (combineMacro mc rem).1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j)
              (outageRate₁ (extractHyper (combineMacro mc rem).1) i j) m₀ (tm rem - 1)
              + outageLamLo wn)
          - pausedPath (rem.2 (.outageCells i j 0 m₀))
            (regimeCumIntensity (extractHyper (combineMacro mc rem).1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j)
              (outageRate₁ (extractHyper (combineMacro mc rem).1) i j) m₀ (tm rem - 1))}
  have hPset_m : ∀ m₀ idx, MeasurableSet (Pset m₀ idx) := fun m₀ idx => by
    let cP : {c : HyperCoord H R // ¬ isMacroCoord c} :=
      ⟨HyperCoord.linkRegimeParam i j idx m₀, by simp [isMacroCoord]⟩
    exact measurableSet_Icc.preimage ((measurable_pi_apply cP).comp measurable_fst)
  have hA₁_m : ∀ m₀, MeasurableSet (A₁ m₀) := fun m₀ =>
    ((measurableSet_startGoodRem dep M₀).inter hEsw_m).inter (hMl_m (measurableSet_singleton m₀))
  have hA₂_m : ∀ m₀, MeasurableSet (A₂ m₀) := fun m₀ =>
    (((((hA₁_m m₀).inter (hPset_m m₀ 0)).inter (hPset_m m₀ 2)).inter (hPset_m m₀ 7)).inter
      (hPset_m m₀ 8)).inter (hPset_m m₀ 9)
  have hA₃_sub : (⋃ m₀ : ℤ, A₃ m₀)
      ⊆ startGoodRem dep M₀ ∩ {rem | combineMacro mc rem ∈ outageSuffEvent dep u r m} := by
    intro rem hrem
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hrem
    rcases hm₀ with ⟨⟨⟨⟨⟨⟨⟨⟨hsg, hsw⟩, hMl⟩, hp0⟩, hp2⟩, hp7⟩, hp8⟩, hp9⟩, hjmp⟩
    refine ⟨hsg, ?_⟩
    have hwn_eq : PathSample.xiPairNet (extractHyper (combineMacro mc rem).1) i j = wn :=
      xiPairNet_combineMacro mc rem i j
    have hrg : (combineMacro mc rem).1 (.swLinkRateG i j) = rem.1 cSwG :=
      combineMacro_fst_of_not_macro mc rem (by simp [isMacroCoord])
    have hrc : (combineMacro mc rem).1 (.swLinkCells i j) = rem.1 cSwC :=
      combineMacro_fst_of_not_macro mc rem (by simp [isMacroCoord])
    have hrp : ∀ idx : Fin 30, (combineMacro mc rem).1 (.linkRegimeParam i j idx m₀)
        = rem.1 ⟨.linkRegimeParam i j idx m₀, by simp [isMacroCoord]⟩ := fun idx =>
      combineMacro_fst_of_not_macro mc rem (by simp [isMacroCoord])
    change (combineMacro mc rem).1 (.swLinkRateG i j) ∈ Set.Icc (-1 : ℝ) 1
      ∧ pausedPath ((combineMacro mc rem).1 (.swLinkCells i j))
            (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j * tm rem)
        - pausedPath ((combineMacro mc rem).1 (.swLinkCells i j))
            (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j * (tm rem - 1)) = 0
      ∧ (combineMacro mc rem).1 (.linkRegimeParam i j 0 (Mlink rem)) ∈ Set.Icc (-1 : ℝ) 1
      ∧ (combineMacro mc rem).1 (.linkRegimeParam i j 2 (Mlink rem)) ∈ Set.Icc (-1 : ℝ) 1
      ∧ (combineMacro mc rem).1 (.linkRegimeParam i j 7 (Mlink rem)) ∈ Set.Icc (-1 : ℝ) 1
      ∧ (combineMacro mc rem).1 (.linkRegimeParam i j 8 (Mlink rem)) ∈ Set.Icc (-1 : ℝ) 1
      ∧ (combineMacro mc rem).1 (.linkRegimeParam i j 9 (Mlink rem)) ∈ Set.Icc (-1 : ℝ) 1
      ∧ (remoteBlockDur dep u + 1)
            / outageD1Lo (PathSample.xiPairNet (extractHyper (combineMacro mc rem).1) i j)
          < pausedPath ((combineMacro mc rem).2 (.outageCells i j 0 (Mlink rem)))
              (regimeCumIntensity (extractHyper (combineMacro mc rem).1 (.swLinkCells i j))
                (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j)
                (outageRate₁ (extractHyper (combineMacro mc rem).1) i j) (Mlink rem) (tm rem - 1)
                + outageLamLo (PathSample.xiPairNet (extractHyper (combineMacro mc rem).1) i j))
            - pausedPath ((combineMacro mc rem).2 (.outageCells i j 0 (Mlink rem)))
              (regimeCumIntensity (extractHyper (combineMacro mc rem).1 (.swLinkCells i j))
                (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j)
                (outageRate₁ (extractHyper (combineMacro mc rem).1) i j) (Mlink rem) (tm rem - 1))
    rw [hMl, hwn_eq, hrg, hrc, hrp 0, hrp 2, hrp 7, hrp 8, hrp 9, combineMacro_snd]
    exact ⟨hsw.1, hsw.2, hp0, hp2, hp7, hp8, hp9, hjmp⟩
  -- Step 1 + Step 2 for each fixed `m₀ : ℤ`.
  set p_jmp : ℝ≥0∞ := ENNReal.ofReal (outageLamLo wn
    * Real.exp (-outageLamLo wn - (remoteBlockDur dep u + 1) / outageD1Lo wn))
  have hterm : ∀ m₀ : ℤ,
      nonMacroMeasure (A₁ m₀) * ((gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 5 * p_jmp)
        ≤ nonMacroMeasure (A₃ m₀) := by
    intro m₀
    -- Step 2: peel off the 5 independent Gaussian regime parameters `0, 2, 7, 8, 9`.
    have hA₁_inv_param : ∀ (idx : Fin 30) (rem rem' : NonMacroSpace H R),
        (∀ c, c ≠ ⟨.linkRegimeParam i j idx m₀, by simp [isMacroCoord]⟩ → rem'.1 c = rem.1 c) →
        (∀ c, rem'.2 c = rem.2 c) → (rem' ∈ A₁ m₀ ↔ rem ∈ A₁ m₀) := by
      intro idx rem rem' h1 h2
      have hH : ∀ c : HyperCoord H R, c ≠ .linkRegimeParam i j idx m₀ →
          (combineMacro mc rem').1 c = (combineMacro mc rem).1 c := by
        intro c hc
        by_cases hmc : isMacroCoord c
        · rw [combineMacro_fst_of_macro mc rem' hmc, combineMacro_fst_of_macro mc rem hmc]
        · rw [combineMacro_fst_of_not_macro mc rem' hmc, combineMacro_fst_of_not_macro mc rem hmc]
          exact h1 ⟨c, hmc⟩ fun h => hc (congrArg Subtype.val h)
      have htm' : tm rem' = tm rem := by
        refine htm_eq_of_clock rem rem' (fun c _ _ h3' => hH c (h3' idx m₀))
          (fun c _ => h2 c)
      have hsg : rem' ∈ startGoodRem dep M₀ ↔ rem ∈ startGoodRem dep M₀ := by
        have h2' : rem'.2 = rem.2 := funext h2
        simp [startGoodRem, h2']
      have hrate' : PathSample.linkSwRate (extractHyper (combineMacro mc rem').1) i j
          = PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j := by
        unfold PathSample.linkSwRate
        dsimp only [extractHyper, extractHyperCoord, id_eq]
        rw [hH (.swLinkRateG i j) (by simp)]
      have hcells' : rem'.1 cSwC = rem.1 cSwC :=
        h1 _ (fun h => by have := congrArg Subtype.val h; cases this)
      have hrateG' : rem'.1 cSwG = rem.1 cSwG :=
        h1 _ (fun h => by have := congrArg Subtype.val h; cases this)
      have hsw_iff : rem' ∈ Esw ↔ rem ∈ Esw := by
        simp only [Esw, Set.mem_ofPred_eq, hrateG', hcells', hrate', htm']
      have hMl' : Mlink rem' = Mlink rem := by
        dsimp only [Mlink]
        unfold PathSample.linkRegime regimeIdx
        rw [hrate', htm']
        have hc : extractHyper (combineMacro mc rem').1 (.swLinkCells i j)
            = extractHyper (combineMacro mc rem).1 (.swLinkCells i j) := by
          dsimp only [extractHyper, extractHyperCoord]
          rw [hH (.swLinkCells i j) (by simp)]
        rw [hc]
      simp only [A₁, Set.mem_inter_iff, Set.mem_ofPred_eq, hsg, hsw_iff, hMl']
    have hpeel : ∀ (S : Set (NonMacroSpace H R)) (idx : Fin 30),
        MeasurableSet S →
        (∀ rem rem' : NonMacroSpace H R,
          (∀ c, c ≠ ⟨.linkRegimeParam i j idx m₀, by simp [isMacroCoord]⟩ → rem'.1 c = rem.1 c) →
          (∀ c, rem'.2 c = rem.2 c) → (rem' ∈ S ↔ rem ∈ S)) →
        nonMacroMeasure (S ∩ Pset m₀ idx)
          = nonMacroMeasure S * gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) := by
      intro S idx hSm hSinv
      let c₀ : {c : HyperCoord H R // ¬ isMacroCoord c} :=
        ⟨.linkRegimeParam i j idx m₀, by simp [isMacroCoord]⟩
      have hind := nonMacroMeasure_inter_indep_pred (fun c => c = c₀) (fun _ => False) hSm
        (fun rem rem' h1 h2 => hSinv rem rem' h1 (fun c => h2 c id))
        (hPset_m m₀ idx)
        (fun rem rem' h1 _ => by
          have heq : rem'.1 ⟨.linkRegimeParam i j idx m₀, by simp [isMacroCoord]⟩
              = rem.1 ⟨.linkRegimeParam i j idx m₀, by simp [isMacroCoord]⟩ := h1 c₀ rfl
          simp only [Pset, Set.mem_ofPred_eq, heq])
      rw [hind]
      congr 1
      have hmp : MeasurePreserving (fun rem : NonMacroSpace H R => rem.1 c₀)
          nonMacroMeasure (gaussianReal 0 1) :=
        (measurePreserving_eval_infinitePi
          (fun c : {c : HyperCoord H R // ¬ isMacroCoord c} => hyperCoordLaw c.1) c₀).comp
          (MeasureTheory.measurePreserving_fst (μ := nonMacroHyperMeasure (H := H) (R := R))
            (ν := dynMeasure (H := H) (R := R)))
      exact hmp.measure_preimage measurableSet_Icc.nullMeasurableSet
    have hPinv : ∀ (idx₁ idx₂ : Fin 30), idx₁ ≠ idx₂ → ∀ rem rem' : NonMacroSpace H R,
        (∀ c, c ≠ ⟨.linkRegimeParam i j idx₂ m₀, by simp [isMacroCoord]⟩ → rem'.1 c = rem.1 c) →
        (rem' ∈ Pset m₀ idx₁ ↔ rem ∈ Pset m₀ idx₁) := by
      intro idx₁ idx₂ hne rem rem' h1
      have hcne : (⟨.linkRegimeParam i j idx₁ m₀, by simp [isMacroCoord]⟩ :
            {c : HyperCoord H R // ¬ isMacroCoord c})
          ≠ ⟨.linkRegimeParam i j idx₂ m₀, by simp [isMacroCoord]⟩ := fun h => by
        have := congrArg Subtype.val h
        simp only [HyperCoord.linkRegimeParam.injEq, true_and, and_true] at this
        exact hne this
      simp only [Pset, Set.mem_ofPred_eq, h1 _ hcne]
    have hA₂_eq : nonMacroMeasure (A₂ m₀)
        = nonMacroMeasure (A₁ m₀) * (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 5 := by
      dsimp only [A₂]
      rw [hpeel _ 9 (((((hA₁_m m₀).inter (hPset_m m₀ 0)).inter (hPset_m m₀ 2)).inter
            (hPset_m m₀ 7)).inter (hPset_m m₀ 8))
          (fun rem rem' h1 h2 => by
            simp only [Set.mem_inter_iff, hA₁_inv_param 9 rem rem' h1 h2,
              hPinv 0 9 (by decide) rem rem' h1, hPinv 2 9 (by decide) rem rem' h1,
              hPinv 7 9 (by decide) rem rem' h1, hPinv 8 9 (by decide) rem rem' h1]),
        hpeel _ 8 ((((hA₁_m m₀).inter (hPset_m m₀ 0)).inter (hPset_m m₀ 2)).inter (hPset_m m₀ 7))
          (fun rem rem' h1 h2 => by
            simp only [Set.mem_inter_iff, hA₁_inv_param 8 rem rem' h1 h2,
              hPinv 0 8 (by decide) rem rem' h1, hPinv 2 8 (by decide) rem rem' h1,
              hPinv 7 8 (by decide) rem rem' h1]),
        hpeel _ 7 (((hA₁_m m₀).inter (hPset_m m₀ 0)).inter (hPset_m m₀ 2))
          (fun rem rem' h1 h2 => by
            simp only [Set.mem_inter_iff, hA₁_inv_param 7 rem rem' h1 h2,
              hPinv 0 7 (by decide) rem rem' h1, hPinv 2 7 (by decide) rem rem' h1]),
        hpeel _ 2 ((hA₁_m m₀).inter (hPset_m m₀ 0))
          (fun rem rem' h1 h2 => by
            simp only [Set.mem_inter_iff, hA₁_inv_param 2 rem rem' h1 h2,
              hPinv 0 2 (by decide) rem rem' h1]),
        hpeel _ 0 (hA₁_m m₀) (hA₁_inv_param 0)]
      ring
    -- Step 1: condition on all coordinates except `DynCoord.outageCells i j 0 m₀`.
    let cOut : DynCoord H R := .outageCells i j 0 m₀
    let Ejmp : Set (NonMacroSpace H R) := {rem |
      (remoteBlockDur dep u + 1) / outageD1Lo wn
        < pausedPath (rem.2 cOut)
            (regimeCumIntensity (extractHyper (combineMacro mc rem).1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j)
              (outageRate₁ (extractHyper (combineMacro mc rem).1) i j) m₀ (tm rem - 1)
              + outageLamLo wn)
          - pausedPath (rem.2 cOut)
            (regimeCumIntensity (extractHyper (combineMacro mc rem).1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j)
              (outageRate₁ (extractHyper (combineMacro mc rem).1) i j) m₀ (tm rem - 1))}
    have hEjmp_m : MeasurableSet Ejmp := by
      have hI : Measurable fun rem : NonMacroSpace H R =>
          regimeCumIntensity (extractHyper (combineMacro mc rem).1 (.swLinkCells i j))
            (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j)
            (outageRate₁ (extractHyper (combineMacro mc rem).1) i j) m₀ (tm rem - 1) :=
        (measurable_outageCumIntensity₁_comp i j m₀
          (((measurable_outAt dep r (m * remWinSize u)).sub measurable_const).sub
            measurable_const)).comp hcomb_m
      have hc_m : Measurable fun rem : NonMacroSpace H R => rem.2 cOut :=
        (measurable_pi_apply cOut).comp measurable_snd
      exact measurableSet_lt measurable_const
        ((measurable_pausedPath_uncurry.comp (hc_m.prodMk (hI.add measurable_const))).sub
          (measurable_pausedPath_uncurry.comp (hc_m.prodMk hI)))
    have hA₂_inv : ∀ rem rem' : NonMacroSpace H R,
        (∀ c, rem'.1 c = rem.1 c) → (∀ c, c ≠ cOut → rem'.2 c = rem.2 c) →
        (rem' ∈ A₂ m₀ ↔ rem ∈ A₂ m₀) := by
      intro rem rem' h1 h2
      have h1' : rem'.1 = rem.1 := funext h1
      have htm' : tm rem' = tm rem := by
        refine htm_eq_of_clock rem rem' (fun c _ _ _ => by
          by_cases hmc : isMacroCoord c
          · rw [combineMacro_fst_of_macro mc rem' hmc, combineMacro_fst_of_macro mc rem hmc]
          · rw [combineMacro_fst_of_not_macro mc rem' hmc,
              combineMacro_fst_of_not_macro mc rem hmc, h1'])
          (fun c hne => h2 c (hne 0 m₀))
      have hsg : rem' ∈ startGoodRem dep M₀ ↔ rem ∈ startGoodRem dep M₀ := by
        have hst : ∀ d : Fin R, rem'.2 (.devStartG d) = rem.2 (.devStartG d) :=
          fun d => h2 (.devStartG d) (by simp [cOut])
        simp only [startGoodRem, Set.mem_ofPred_eq, PathSample.devStartTime,
          extractDyn, extractDynCoord, id_eq, hst]
      have hH_eq : (combineMacro mc rem').1 = (combineMacro mc rem).1 := by
        ext c
        by_cases hmc : isMacroCoord c
        · rw [combineMacro_fst_of_macro mc rem' hmc, combineMacro_fst_of_macro mc rem hmc]
        · rw [combineMacro_fst_of_not_macro mc rem' hmc,
            combineMacro_fst_of_not_macro mc rem hmc, h1']
      simp only [A₂, A₁, Esw, Pset, Mlink, Set.mem_inter_iff, Set.mem_ofPred_eq, hsg, h1', hH_eq,
        htm']
    have hcond := nonMacroMeasure_inter_cond_pred (fun _ => False) (fun c => c = cOut)
      (hA₂_m m₀) hEjmp_m (fun rem rem' h1 h2 => hA₂_inv rem rem' (fun c => h1 c id) h2) p_jmp ?_
    · rw [← mul_assoc, ← hA₂_eq]; exact hcond
    · intro rem _
      set a₀ := regimeCumIntensity (extractHyper (combineMacro mc rem).1 (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j)
        (outageRate₁ (extractHyper (combineMacro mc rem).1) i j) m₀ (tm rem - 1)
      let YH := (c : {c : {c : HyperCoord H R // ¬ isMacroCoord c} // False}) → c.1.1.Val
      let YC := (c : {c : DynCoord H R // c = cOut}) → c.1.Val
      let μH : Measure YH := Measure.infinitePi
        fun c : {c : {c : HyperCoord H R // ¬ isMacroCoord c} // False} => hyperCoordLaw c.1.1
      let μC : Measure YC := Measure.infinitePi
        fun c : {c : DynCoord H R // c = cOut} => dynCoordLaw c.1
      have _ : IsProbabilityMeasure μH :=
        inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
      have _ : IsProbabilityMeasure μC :=
        inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
      have hev : MeasurePreserving (fun y : YH × YC => y.2 ⟨cOut, rfl⟩)
          (μH.prod μC) (cellsLaw 1 unitExp) :=
        (measurePreserving_eval_infinitePi (fun c : {c : DynCoord H R // c = cOut} =>
          dynCoordLaw c.1) ⟨cOut, rfl⟩).comp MeasureTheory.measurePreserving_snd
      have hlaw := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero
        (s := a₀) (t := a₀ + outageLamLo wn) (by linarith [outageLamLo_pos wn])
      have hspan : (1 : ℝ≥0) * (a₀ + outageLamLo wn - a₀) = outageLamLo wn := by
        simp only [NNReal.coe_one, one_mul]; ring
      rw [hspan] at hlaw
      have hmp_sub : MeasurePreserving
          (fun sw : Cells => pausedPath sw (a₀ + outageLamLo wn) - pausedPath sw a₀)
          (cellsLaw 1 unitExp) (pauseLaw (Real.toNNReal (outageLamLo wn)) unitExp) :=
        ⟨(measurable_pausedPath _).sub (measurable_pausedPath _), hlaw.map_eq⟩
      set z := (remoteBlockDur dep u + 1) / outageD1Lo wn
      have hz_nn : 0 ≤ z :=
        div_nonneg (by linarith [remoteBlockDur_pos dep u]) (outageD1Lo_pos wn).le
      have hge := pauseLaw_unitExp_Ioi_ge (Real.toNNReal (outageLamLo wn)) hz_nn
      rw [Real.coe_toNNReal _ (outageLamLo_pos wn).le] at hge
      have hsub : (fun y : YH × YC =>
            pausedPath (y.2 ⟨cOut, rfl⟩) (a₀ + outageLamLo wn) - pausedPath (y.2 ⟨cOut, rfl⟩) a₀)
            ⁻¹' Set.Ioi z
          ⊆ {y : YH × YC | ((fun c => if h : False then y.1 ⟨c, h⟩ else rem.1 c),
                  (fun c => if h : c = cOut then y.2 ⟨c, h⟩ else rem.2 c)) ∈ Ejmp} := by
        intro y hy
        let rem' : NonMacroSpace H R :=
          ((fun c => if h : False then y.1 ⟨c, h⟩ else rem.1 c),
           (fun c => if h : c = cOut then y.2 ⟨c, h⟩ else rem.2 c))
        have h1' : rem'.1 = rem.1 := funext fun c => by dsimp only [rem']; exact dite_eq_right id
        have htm' : tm rem' = tm rem := by
          refine htm_eq_of_clock rem rem' (fun c _ _ _ => by
            by_cases hmc : isMacroCoord c
            · rw [combineMacro_fst_of_macro mc rem' hmc, combineMacro_fst_of_macro mc rem hmc]
            · rw [combineMacro_fst_of_not_macro mc rem' hmc,
                combineMacro_fst_of_not_macro mc rem hmc, h1'])
            (fun c hne => by dsimp only [rem']; exact dite_eq_right (hne 0 m₀))
        have hH_eq : (combineMacro mc rem').1 = (combineMacro mc rem).1 := by
          ext c
          by_cases hmc : isMacroCoord c
          · rw [combineMacro_fst_of_macro mc rem' hmc, combineMacro_fst_of_macro mc rem hmc]
          · rw [combineMacro_fst_of_not_macro mc rem' hmc,
              combineMacro_fst_of_not_macro mc rem hmc, h1']
        have hc_eq : rem'.2 cOut = y.2 ⟨cOut, rfl⟩ := by dsimp only [rem']; exact dite_eq_left rfl
        change z < pausedPath (rem'.2 cOut)
              (regimeCumIntensity (extractHyper (combineMacro mc rem').1 (.swLinkCells i j))
                (PathSample.linkSwRate (extractHyper (combineMacro mc rem').1) i j)
                (outageRate₁ (extractHyper (combineMacro mc rem').1) i j) m₀ (tm rem' - 1)
                + outageLamLo wn)
            - pausedPath (rem'.2 cOut)
              (regimeCumIntensity (extractHyper (combineMacro mc rem').1 (.swLinkCells i j))
                (PathSample.linkSwRate (extractHyper (combineMacro mc rem').1) i j)
                (outageRate₁ (extractHyper (combineMacro mc rem').1) i j) m₀ (tm rem' - 1))
        rw [hc_eq, hH_eq, htm']
        exact hy
      calc p_jmp
          ≤ pauseLaw (Real.toNNReal (outageLamLo wn)) unitExp (Set.Ioi z) := hge
        _ = (μH.prod μC) ((fun y =>
              pausedPath (y.2 ⟨cOut, rfl⟩) (a₀ + outageLamLo wn)
                - pausedPath (y.2 ⟨cOut, rfl⟩) a₀) ⁻¹' Set.Ioi z) :=
            ((hmp_sub.comp hev).measure_preimage measurableSet_Ioi.nullMeasurableSet).symm
        _ ≤ _ := measure_mono hsub
  -- Combine Step 3 (sum over `m₀ : ℤ`) and Step 4 (`hsw_bound`).
  have hA₃_disj : Pairwise fun m₁ m₂ : ℤ => Disjoint (A₃ m₁) (A₃ m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    rintro rem ⟨⟨⟨⟨⟨⟨⟨_, h1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ ⟨⟨⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hne (h1.symm.trans h2)
  have hA₃_m : ∀ m₀ : ℤ, MeasurableSet (A₃ m₀) := fun m₀ => by
    refine (hA₂_m m₀).inter ?_
    have hI : Measurable fun rem : NonMacroSpace H R =>
        regimeCumIntensity (extractHyper (combineMacro mc rem).1 (.swLinkCells i j))
          (PathSample.linkSwRate (extractHyper (combineMacro mc rem).1) i j)
          (outageRate₁ (extractHyper (combineMacro mc rem).1) i j) m₀ (tm rem - 1) :=
      (measurable_outageCumIntensity₁_comp i j m₀
        (((measurable_outAt dep r (m * remWinSize u)).sub measurable_const).sub
          measurable_const)).comp hcomb_m
    have hc_m : Measurable fun rem : NonMacroSpace H R => rem.2 (.outageCells i j 0 m₀) :=
      (measurable_pi_apply (DynCoord.outageCells (R := R) i j 0 m₀)).comp measurable_snd
    exact measurableSet_lt measurable_const
      ((measurable_pausedPath_uncurry.comp (hc_m.prodMk (hI.add measurable_const))).sub
        (measurable_pausedPath_uncurry.comp (hc_m.prodMk hI)))
  have hpart :
      ∑' m₀ : ℤ, nonMacroMeasure (A₁ m₀) = nonMacroMeasure (startGoodRem dep M₀ ∩ Esw) := by
    have hdisj : Pairwise fun m₁ m₂ : ℤ => Disjoint (A₁ m₁) (A₁ m₂) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_left]
      rintro rem ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    rw [← measure_iUnion hdisj hA₁_m]
    congr 1; ext rem
    simp only [A₁, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨Mlink rem, h, rfl⟩⟩
  have hprob_eq : outageWinProbAt dep u wn
      = (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) * ENNReal.ofReal (Real.exp (-outageSwRateHi)))
        * ((gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 5 * p_jmp) := by
    unfold outageWinProbAt; dsimp only [p_jmp]; ring
  calc nonMacroMeasure (startGoodRem dep M₀) * outageWinProbAt dep u wn
      = (nonMacroMeasure (startGoodRem dep M₀)
          * (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) * ENNReal.ofReal (Real.exp (-outageSwRateHi))))
        * ((gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 5 * p_jmp) := by rw [hprob_eq]; ring
    _ ≤ nonMacroMeasure (startGoodRem dep M₀ ∩ Esw)
          * ((gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 5 * p_jmp) := mul_le_mul_left hsw_bound _
    _ = (∑' m₀ : ℤ, nonMacroMeasure (A₁ m₀))
          * ((gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 5 * p_jmp) := by rw [hpart]
    _ = ∑' m₀ : ℤ, nonMacroMeasure (A₁ m₀)
          * ((gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ 5 * p_jmp) := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' m₀ : ℤ, nonMacroMeasure (A₃ m₀) := tsum_le_tsum hterm
    _ = nonMacroMeasure (⋃ m₀ : ℤ, A₃ m₀) := (measure_iUnion hA₃_disj hA₃_m).symm
    _ ≤ nonMacroMeasure (startGoodRem dep M₀
          ∩ {rem | combineMacro mc rem ∈ outageSuffEvent dep u r m}) := measure_mono hA₃_sub

/-! #### Composable per-speaker remote-delivery horizon observable and lower bounds -/

/-- Number of complete `remWinSize u` windows guaranteed before `T n` on `startGoodSet`. -/
def remWinCount (dep : Deployment H R) (u : ℝ) (M₀ : ℝ) (T : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌊max 0 (T n - M₀ - 1) * (dep.rate * Real.exp (-maxClockLogRate))⌋₊ / remWinSize u

/-- Composable per-speaker horizon observable for remote burst-outage causal delivery loss at any
horizon sequence `T`. Uses the `(S - 1)` count so the pathwise bound into `c.missed + c.latency`
has zero additive residual. -/
def remoteSpeakerObs [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ) (M₀ : ℝ)
    (T : ℕ → ℝ) (r : Fin R) (n : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r ≠ dep.sender ∧ u < 1 then
    (startGoodSet dep M₀).indicator
      (fun p => ENNReal.ofReal (remoteUnitCost dep c u)
        * (((∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
              (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℕ)) p) - 1 : ℕ) : ℝ≥0∞)
        / ENNReal.ofReal (T n)) p
  else 0

theorem measurable_remoteSpeakerObs [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (M₀ : ℝ) (T : ℕ → ℝ) (r : Fin R) (n : ℕ) :
    Measurable (remoteSpeakerObs dep c u M₀ T r n) := by
  by_cases h : dep.host r ≠ dep.sender ∧ u < 1
  · have heq : remoteSpeakerObs dep c u M₀ T r n
        = (startGoodSet dep M₀).indicator
            (fun p => ENNReal.ofReal (remoteUnitCost dep c u)
              * (((∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                    (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℕ)) p) - 1 : ℕ) : ℝ≥0∞)
              / ENNReal.ofReal (T n)) :=
      funext fun p => by unfold remoteSpeakerObs; exact ite_eq_left h
    rw [heq]
    have hcnt : Measurable fun p : UnifiedSpace H R =>
        ∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
          (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℕ)) p :=
      Finset.measurable_sum _ fun m _ =>
        measurable_const.indicator (measurableSet_outageSuffEvent dep u r m)
    have hsub : Measurable fun k : ℕ => ((k - 1 : ℕ) : ℝ≥0∞) := measurable_of_countable _
    exact ((measurable_const.mul (hsub.comp hcnt)).div_const _).indicator
      (measurableSet_startGoodSet dep M₀)
  · have heq : remoteSpeakerObs dep c u M₀ T r n = fun _ => 0 :=
      funext fun p => by unfold remoteSpeakerObs; exact ite_eq_right h
    rw [heq]; exact measurable_const

theorem remoteSpeakerObs_le_bound [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {T : ℕ → ℝ} (hTpos : ∀ n, 0 < T n) (r : Fin R) (n : ℕ)
    (p : UnifiedSpace H R) :
    remoteSpeakerObs dep c u M₀ T r n p
      ≤ ENNReal.ofReal (max 0 (remoteUnitCost dep c u) * dep.rate * Real.exp (-maxClockLogRate)
          / (remWinSize u : ℝ)) := by
  unfold remoteSpeakerObs
  by_cases h : dep.host r ≠ dep.sender ∧ u < 1
  · rw [ite_eq_left h]
    have hα_nn : 0 ≤ remoteUnitCost dep c u := remoteUnitCost_nonneg dep c h.2
    rw [max_eq_right hα_nn]
    by_cases hp : p ∈ startGoodSet dep M₀
    · rw [Set.indicator_of_mem hp]
      have hsum_le : (∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
            (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℕ)) p) - 1
          ≤ remWinCount dep u M₀ T n := by
        have h1 : ∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
              (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℕ)) p
            ≤ remWinCount dep u M₀ T n := by
          calc _ ≤ ∑ _m ∈ Finset.range (remWinCount dep u M₀ T n), (1 : ℕ) :=
                Finset.sum_le_sum fun m _ => by
                  by_cases hm : p ∈ outageSuffEvent dep u r m
                  · rw [Set.indicator_of_mem hm]
                  · rw [Set.indicator_of_notMem hm]; omega
            _ = remWinCount dep u M₀ T n := by simp
        omega
      have hcnt_le : (remWinCount dep u M₀ T n : ℝ)
          ≤ T n * (dep.rate * Real.exp (-maxClockLogRate)) / (remWinSize u : ℝ) := by
        have hW : (0 : ℝ) < (remWinSize u : ℝ) := by exact_mod_cast remWinSize_pos u
        have hmul : (remWinCount dep u M₀ T n : ℝ) * (remWinSize u : ℝ)
            ≤ T n * (dep.rate * Real.exp (-maxClockLogRate)) := by
          have h1 : ((remWinCount dep u M₀ T n * remWinSize u : ℕ) : ℝ)
              ≤ (⌊max 0 (T n - M₀ - 1) * (dep.rate * Real.exp (-maxClockLogRate))⌋₊ : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self _ _
          have h2 : (⌊max 0 (T n - M₀ - 1) * (dep.rate * Real.exp (-maxClockLogRate))⌋₊ : ℝ)
              ≤ max 0 (T n - M₀ - 1) * (dep.rate * Real.exp (-maxClockLogRate)) :=
            Nat.floor_le (mul_nonneg (le_max_left _ _)
              (mul_nonneg dep.rate_pos.le (Real.exp_pos (-maxClockLogRate)).le))
          have h3 : max 0 (T n - M₀ - 1) ≤ T n := max_le (hTpos n).le (by linarith)
          have h4 := mul_le_mul_of_nonneg_right h3
            (mul_nonneg dep.rate_pos.le (Real.exp_pos (-maxClockLogRate)).le)
          push_cast at h1; linarith
        exact (le_div_iff₀ hW).mpr hmul
      have h1 : ENNReal.ofReal (remoteUnitCost dep c u)
            * (((∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                  (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℕ)) p) - 1 : ℕ) : ℝ≥0∞)
            / ENNReal.ofReal (T n)
          ≤ ENNReal.ofReal (remoteUnitCost dep c u) * (remWinCount dep u M₀ T n : ℝ≥0∞)
            / ENNReal.ofReal (T n) :=
        ENNReal.div_le_div_right (mul_le_mul_right (by exact_mod_cast hsum_le) _) _
      have h2 : ENNReal.ofReal (remoteUnitCost dep c u) * (remWinCount dep u M₀ T n : ℝ≥0∞)
            / ENNReal.ofReal (T n)
          ≤ ENNReal.ofReal (remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate)
              / (remWinSize u : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hα_nn,
          ← ENNReal.ofReal_div_of_pos (hTpos n)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (hTpos n)]
        calc remoteUnitCost dep c u * (remWinCount dep u M₀ T n : ℝ)
            ≤ remoteUnitCost dep c u
                * (T n * (dep.rate * Real.exp (-maxClockLogRate)) / (remWinSize u : ℝ)) :=
              mul_le_mul_of_nonneg_left hcnt_le hα_nn
          _ = remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate)
                / (remWinSize u : ℝ) * T n := by ring
      exact h1.trans h2
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  · rw [ite_eq_right h]; exact zero_le

theorem remoteSpeakerObs_le_speaker_cost [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (u M₀ : ℝ) (T : ℕ → ℝ) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    (r : Fin R) (n : ℕ) (p : UnifiedSpace H R)
    (htame : Tame (outRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)))
    (hstep : τ.WithinStep (unifiedWorld dep p) lookahead u) :
    remoteSpeakerObs dep c u M₀ T r n p
      ≤ ((c.missed : ℝ≥0∞) * (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T n
            then (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
          + (c.latency : ℝ≥0∞) * (∑' m : ℕ, if (unifiedWorld dep p).source.capture m < T n
            then (unifiedWorld dep p).latencyAt (τ.plays (unifiedWorld dep p) lookahead) r m
              * ENNReal.ofReal ((unifiedWorld dep p).source.capture (m + 1)
                  - (unifiedWorld dep p).source.capture m) else 0))
        / ENNReal.ofReal (T n) := by
  classical
  unfold remoteSpeakerObs
  by_cases h : dep.host r ≠ dep.sender ∧ u < 1
  · rw [ite_eq_left h]
    by_cases hp : p ∈ startGoodSet dep M₀
    · rw [Set.indicator_of_mem hp]
      set M := remWinCount dep u M₀ T n
      set S := (Finset.range M).filter fun m => p ∈ outageSuffEvent dep u r m
      have hcard_eq : (∑ m ∈ Finset.range M,
            (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℕ)) p) = S.card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : p ∈ outageSuffEvent dep u r m
        · rw [Set.indicator_of_mem hm, ite_eq_left hm]
        · rw [Set.indicator_of_notMem hm, ite_eq_right hm]
      rw [hcard_eq]
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · have hS0 : S.card = 0 := by simp [S, hM0]
        rw [hS0]; simp
      · have hKpos : 0 < ⌊max 0 (T n - M₀ - 1) * (dep.rate * Real.exp (-maxClockLogRate))⌋₊ := by
          by_contra h0; push Not at h0
          have : M = 0 := by unfold M remWinCount; rw [Nat.le_zero.mp h0, Nat.zero_div]
          omega
        have hTgt : M₀ + 1 < T n := by
          by_contra hle; push Not at hle
          have hmax : max 0 (T n - M₀ - 1) = 0 := max_eq_left (by linarith)
          rw [hmax, zero_mul, Nat.floor_zero] at hKpos; omega
        have hMW_lt : ((unifiedWorld dep p).speaker r).out (M * remWinSize u) < T n := by
          have hst : PathSample.devStartTime (extractDyn p.2) (dep.device r) ≤ M₀ := hp r
          have hsub := (outAt_sub_bounds (extractHyper p.1) (extractDyn p.2)
            (extractRegular p.1 p.2) dep r (M * remWinSize u)).2
          have hMW_le : ((M * remWinSize u : ℕ) : ℝ)
              ≤ (T n - M₀ - 1) * (dep.rate * Real.exp (-maxClockLogRate)) := by
            have h1 : ((M * remWinSize u : ℕ) : ℝ)
                ≤ (⌊max 0 (T n - M₀ - 1) * (dep.rate * Real.exp (-maxClockLogRate))⌋₊ : ℝ) := by
              exact_mod_cast Nat.div_mul_le_self _ _
            have h2 := Nat.floor_le (mul_nonneg (le_max_left (0 : ℝ) (T n - M₀ - 1))
              (mul_nonneg dep.rate_pos.le (Real.exp_pos (-maxClockLogRate)).le))
            rw [max_eq_right (by linarith)] at h1 h2
            linarith
          have hdt : Real.exp maxClockLogRate * (((M * remWinSize u : ℕ) : ℝ) / dep.rate)
              ≤ T n - M₀ - 1 := by
            have h1 := mul_le_mul_of_nonneg_left hMW_le (Real.exp_pos maxClockLogRate).le
            have hexp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have h2 : Real.exp maxClockLogRate * ((M * remWinSize u : ℕ) : ℝ)
                ≤ (T n - M₀ - 1) * dep.rate := by
              calc Real.exp maxClockLogRate * ((M * remWinSize u : ℕ) : ℝ)
                  ≤ Real.exp maxClockLogRate
                      * ((T n - M₀ - 1) * (dep.rate * Real.exp (-maxClockLogRate))) := h1
                _ = (T n - M₀ - 1) * dep.rate
                      * (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate)) := by ring
                _ = (T n - M₀ - 1) * dep.rate := by rw [hexp, mul_one]
            rw [mul_div_assoc']
            exact (div_le_iff₀ dep.rate_pos).mpr h2
          change PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (M * remWinSize u) < T n
          linarith
        refine ENNReal.div_le_div_right ?_ _
        exact pathwise_blocked_windows_le_cost dep c h.2 p τ lookahead hframes hstep h.1 hMW_lt
          (Finset.filter_subset _ _) fun m hm =>
            remoteBlocked_of_mem_outageSuffEvent dep u r m p htame (Finset.mem_filter.mp hm).2
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  · rw [ite_eq_right h]; exact zero_le

private theorem liminf_le_of_le_add_tendsto_zero {a b e : ℕ → ℝ≥0∞}
    (hle : ∀ n, a n ≤ b n + e n) (he : Tendsto e atTop (𝓝 0)) :
    liminf a atTop ≤ liminf b atTop := by
  by_cases hb : liminf b atTop = ⊤
  · rw [hb]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε0 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp he).2 (ε : ℝ≥0∞) hε0)
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup_le fun N => ?_
  set M := max N N₀
  have h1 : ⨅ n, ⨅ (_ : N ≤ n), a n ≤ ⨅ n, ⨅ (_ : M ≤ n), a n :=
    le_iInf fun n => le_iInf fun hn => iInf₂_le n ((le_max_left N N₀).trans hn)
  have h2 : ⨅ n, ⨅ (_ : M ≤ n), a n ≤ (⨅ n, ⨅ (_ : M ≤ n), b n) + (ε : ℝ≥0∞) := by
    have hne : Nonempty {n : ℕ // M ≤ n} := ⟨⟨M, le_rfl⟩⟩
    have hinf_eq : (⨅ n, ⨅ (_ : M ≤ n), b n) + (ε : ℝ≥0∞)
        = ⨅ x : {n : ℕ // M ≤ n}, (b x.1 + (ε : ℝ≥0∞)) := by
      have hb_sub : (⨅ n, ⨅ (_ : M ≤ n), b n) = ⨅ x : {n : ℕ // M ≤ n}, b x.1 :=
        iInf_subtype' (p := fun n : ℕ => M ≤ n) (f := fun n _ => b n)
      rw [hb_sub, ENNReal.iInf_add]
    rw [hinf_eq]
    refine le_iInf fun x => ?_
    exact (iInf₂_le x.1 x.2).trans ((hle x.1).trans
      (add_le_add le_rfl (hN₀ x.1 ((le_max_right N N₀).trans x.2)).le))
  have h3 : ⨅ n, ⨅ (_ : M ≤ n), b n ≤ liminf b atTop := by
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    exact le_iSup (fun n => ⨅ i, ⨅ (_ : i ≥ n), b i) M
  exact h1.trans (h2.trans (add_le_add h3 le_rfl))

theorem remoteSpeakerObs_liminf_ge_cond [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (u : ℝ) (mc : MacroSpace H R) (M₀ : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hTpos : ∀ n, 0 < T n) (r : Fin R) :
    nonMacroMeasure (startGoodRem dep M₀) * unifiedRemoteSpeakerFloorAt dep c u r mc
      ≤ liminf (fun n => ∫⁻ rem, remoteSpeakerObs dep c u M₀ T r n (combineMacro mc rem)
          ∂nonMacroMeasure) atTop := by
  classical
  unfold unifiedRemoteSpeakerFloorAt
  by_cases h : dep.host r ≠ dep.sender ∧ u < 1
  · rw [ite_eq_left h]
    have hα_nn : 0 ≤ remoteUnitCost dep c u := remoteUnitCost_nonneg dep c h.2
    have hcomb_m : Measurable (combineMacro mc) :=
      splitUnified.symm.measurable.comp (measurable_const.prodMk measurable_id)
    set wn := xiPairNetMc mc dep.sender (dep.host r)
    let a : ℕ → ℝ≥0∞ := fun n =>
      ENNReal.ofReal (remoteUnitCost dep c u) * (remWinCount dep u M₀ T n : ℝ≥0∞)
        * (nonMacroMeasure (startGoodRem dep M₀) * outageWinProbAt dep u wn)
        / ENNReal.ofReal (T n)
    let e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (remoteUnitCost dep c u) / ENNReal.ofReal (T n)
    let E_m (m : ℕ) : Set (NonMacroSpace H R) :=
      startGoodRem dep M₀ ∩ (combineMacro mc ⁻¹' outageSuffEvent dep u r m)
    have hE_m : ∀ m, MeasurableSet (E_m m) := fun m =>
      (measurableSet_startGoodRem dep M₀).inter
        ((measurableSet_outageSuffEvent dep u r m).preimage hcomb_m)
    have hle_n : ∀ n, a n
        ≤ (∫⁻ rem, remoteSpeakerObs dep c u M₀ T r n (combineMacro mc rem) ∂nonMacroMeasure)
          + e n := by
      intro n
      have hsum_int : ENNReal.ofReal (remoteUnitCost dep c u) * (remWinCount dep u M₀ T n : ℝ≥0∞)
            * (nonMacroMeasure (startGoodRem dep M₀) * outageWinProbAt dep u wn)
            / ENNReal.ofReal (T n)
          ≤ ∫⁻ rem, (startGoodRem dep M₀).indicator
              (fun rem => ENNReal.ofReal (remoteUnitCost dep c u)
                * (∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                    (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℝ≥0∞))
                      (combineMacro mc rem))
                / ENNReal.ofReal (T n)) rem ∂nonMacroMeasure := by
        have hpull : ∫⁻ rem, (startGoodRem dep M₀).indicator
              (fun rem => ENNReal.ofReal (remoteUnitCost dep c u)
                * (∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                    (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℝ≥0∞))
                      (combineMacro mc rem))
                / ENNReal.ofReal (T n)) rem ∂nonMacroMeasure
            = ENNReal.ofReal (remoteUnitCost dep c u) / ENNReal.ofReal (T n)
              * ∑ m ∈ Finset.range (remWinCount dep u M₀ T n), nonMacroMeasure (E_m m) := by
          have hrew : ∀ rem : NonMacroSpace H R,
              (startGoodRem dep M₀).indicator
                (fun rem => ENNReal.ofReal (remoteUnitCost dep c u)
                  * (∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                      (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℝ≥0∞))
                        (combineMacro mc rem))
                  / ENNReal.ofReal (T n)) rem
              = ENNReal.ofReal (remoteUnitCost dep c u) / ENNReal.ofReal (T n)
                * ∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                    (E_m m).indicator (fun _ => (1 : ℝ≥0∞)) rem := fun rem => by
            by_cases hsg : rem ∈ startGoodRem dep M₀
            · rw [Set.indicator_of_mem hsg, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
              congr 1; refine Finset.sum_congr rfl fun m _ => ?_
              by_cases hm : combineMacro mc rem ∈ outageSuffEvent dep u r m
              · have hmem : rem ∈ E_m m := ⟨hsg, hm⟩
                rw [Set.indicator_of_mem hm, Set.indicator_of_mem hmem]
              · have hnot : rem ∉ E_m m := fun h' => hm h'.2
                rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hnot]
            · rw [Set.indicator_of_notMem hsg]
              have h0 : ∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                    (E_m m).indicator (fun _ => (1 : ℝ≥0∞)) rem = 0 :=
                Finset.sum_eq_zero fun m _ =>
                  Set.indicator_of_notMem (fun h' : rem ∈ E_m m => hsg h'.1) _
              rw [h0, mul_zero]
          simp_rw [hrew]
          rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top ENNReal.ofReal_ne_top
                (ENNReal.ofReal_pos.mpr (hTpos n)).ne'),
            lintegral_finsetSum (f := fun m rem => (E_m m).indicator (fun _ => (1 : ℝ≥0∞)) rem)
              _ fun m _ => measurable_const.indicator (hE_m m)]
          congr 1; refine Finset.sum_congr rfl fun m _ => ?_
          rw [lintegral_indicator_const (hE_m m), one_mul]
        rw [hpull]
        calc ENNReal.ofReal (remoteUnitCost dep c u) * (remWinCount dep u M₀ T n : ℝ≥0∞)
              * (nonMacroMeasure (startGoodRem dep M₀) * outageWinProbAt dep u wn)
              / ENNReal.ofReal (T n)
            = ENNReal.ofReal (remoteUnitCost dep c u) / ENNReal.ofReal (T n)
              * ∑ _m ∈ Finset.range (remWinCount dep u M₀ T n),
                  (nonMacroMeasure (startGoodRem dep M₀) * outageWinProbAt dep u wn) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv,
                div_eq_mul_inv]; ring
          _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun m _ =>
              nonMacroMeasure_startGood_inter_outageSuffEvent dep mc M₀ u r m) _
      have hpt : ∀ rem : NonMacroSpace H R,
          (startGoodRem dep M₀).indicator
            (fun rem => ENNReal.ofReal (remoteUnitCost dep c u)
              * (∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                  (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℝ≥0∞))
                    (combineMacro mc rem))
              / ENNReal.ofReal (T n)) rem
          ≤ remoteSpeakerObs dep c u M₀ T r n (combineMacro mc rem) + e n := fun rem => by
        unfold remoteSpeakerObs
        rw [ite_eq_left h]
        by_cases hsg : rem ∈ startGoodRem dep M₀
        · have hsg' : combineMacro mc rem ∈ startGoodSet dep M₀ := hsg
          rw [Set.indicator_of_mem hsg, Set.indicator_of_mem hsg']
          set Snat : ℕ := ∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
            (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℕ)) (combineMacro mc rem)
          have hSnat_eq : (∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℝ≥0∞)) (combineMacro mc rem))
              = (Snat : ℝ≥0∞) := by
            dsimp only [Snat]; rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm : combineMacro mc rem ∈ outageSuffEvent dep u r m
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Nat.cast_one]
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, Nat.cast_zero]
          rw [hSnat_eq]
          have hS_le : (Snat : ℝ≥0∞) ≤ ((Snat - 1 : ℕ) : ℝ≥0∞) + 1 := by
            exact_mod_cast (by omega : Snat ≤ (Snat - 1) + 1)
          calc ENNReal.ofReal (remoteUnitCost dep c u) * (Snat : ℝ≥0∞) / ENNReal.ofReal (T n)
              ≤ ENNReal.ofReal (remoteUnitCost dep c u) * (((Snat - 1 : ℕ) : ℝ≥0∞) + 1)
                / ENNReal.ofReal (T n) :=
                ENNReal.div_le_div_right (mul_le_mul_right hS_le _) _
            _ = ENNReal.ofReal (remoteUnitCost dep c u) * ((Snat - 1 : ℕ) : ℝ≥0∞)
                  / ENNReal.ofReal (T n) + e n := by
                dsimp only [e]; rw [mul_add, mul_one, ENNReal.add_div]
        · rw [Set.indicator_of_notMem hsg]; exact zero_le
      calc a n
          ≤ ∫⁻ rem, (startGoodRem dep M₀).indicator
              (fun rem => ENNReal.ofReal (remoteUnitCost dep c u)
                * (∑ m ∈ Finset.range (remWinCount dep u M₀ T n),
                    (outageSuffEvent dep u r m).indicator (fun _ => (1 : ℝ≥0∞))
                      (combineMacro mc rem))
                / ENNReal.ofReal (T n)) rem ∂nonMacroMeasure := hsum_int
        _ ≤ ∫⁻ rem, (remoteSpeakerObs dep c u M₀ T r n (combineMacro mc rem) + e n)
              ∂nonMacroMeasure := lintegral_mono hpt
        _ = (∫⁻ rem, remoteSpeakerObs dep c u M₀ T r n (combineMacro mc rem) ∂nonMacroMeasure)
              + e n := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have he_tend : Tendsto e atTop (𝓝 0) := by
      have hreal : Tendsto (fun n => remoteUnitCost dep c u / T n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hT
      have hof : Tendsto (fun n => ENNReal.ofReal (remoteUnitCost dep c u / T n)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hreal
      refine hof.congr fun n => ?_
      dsimp only [e]; exact ENNReal.ofReal_div_of_pos (hTpos n)
    have ha_tend : Tendsto a atTop
        (𝓝 (nonMacroMeasure (startGoodRem dep M₀)
          * (ENNReal.ofReal (remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate)
              / (remWinSize u : ℝ))
            * outageWinProbAt dep u wn))) := by
      have hcnt_tend : Tendsto (fun n => (remWinCount dep u M₀ T n : ℝ≥0∞) / ENNReal.ofReal (T n))
          atTop (𝓝 (ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)
            / (remWinSize u : ℝ)))) :=
        tendsto_floor_div_nat (M₀ := M₀)
          (mul_pos dep.rate_pos (Real.exp_pos (-maxClockLogRate))) (remWinSize_pos u) hT
      have hconst_ne : ENNReal.ofReal (remoteUnitCost dep c u)
          * (nonMacroMeasure (startGoodRem dep M₀) * outageWinProbAt dep u wn) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (measure_ne_top _ _)
            (ne_top_of_le_ne_top ENNReal.one_ne_top (outageWinProbAt_le_one dep u wn)))
      have hlim := ENNReal.Tendsto.mul_const hcnt_tend (Or.inr hconst_ne)
      refine hlim.congr' (Eventually.of_forall fun n => ?_) |> fun h' => by
        convert h' using 2
        have hmul_ofReal : ENNReal.ofReal (remoteUnitCost dep c u * dep.rate
              * Real.exp (-maxClockLogRate) / (remWinSize u : ℝ))
            = ENNReal.ofReal (remoteUnitCost dep c u)
              * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate) / (remWinSize u : ℝ)) := by
          rw [← ENNReal.ofReal_mul hα_nn]; congr 1; ring
        rw [hmul_ofReal]; ring
      dsimp only [a]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    exact ha_tend.liminf_eq.symm.le.trans (liminf_le_of_le_add_tendsto_zero hle_n he_tend)
  · rw [ite_eq_right h, mul_zero]; exact zero_le

theorem remoteSpeakerObs_liminf_ge [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (M₀ : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hTpos : ∀ n, 0 < T n) (r : Fin R) :
    nonMacroMeasure (startGoodRem dep M₀) * unifiedRemoteSpeakerFloor dep c u r
      ≤ liminf (fun n => ∫⁻ p, remoteSpeakerObs dep c u M₀ T r n p ∂unifiedMeasure) atTop := by
  have hint_eq : ∀ n, ∫⁻ p, remoteSpeakerObs dep c u M₀ T r n p ∂unifiedMeasure
      = ∫⁻ mc : MacroSpace H R, ∫⁻ rem : NonMacroSpace H R,
          remoteSpeakerObs dep c u M₀ T r n (combineMacro mc rem)
            ∂nonMacroMeasure ∂macroMeasure := by
    intro n
    have hmp_s := measurePreserving_splitUnified_symm (H := H) (R := R)
    rw [← hmp_s.lintegral_comp (measurable_remoteSpeakerObs dep c u M₀ T r n)]
    exact MeasureTheory.lintegral_prod _
      ((measurable_remoteSpeakerObs dep c u M₀ T r n).comp
        splitUnified.symm.measurable).aemeasurable
  simp_rw [hint_eq]
  unfold unifiedRemoteSpeakerFloor
  rw [← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine (lintegral_mono fun mc =>
    remoteSpeakerObs_liminf_ge_cond dep c u mc M₀ hT hTpos r).trans ?_
  exact lintegral_liminf_le fun n =>
    Measurable.lintegral_prod_right
      ((measurable_remoteSpeakerObs dep c u M₀ T r n).comp splitUnified.symm.measurable)

private theorem accruedFrames_latencyCost_eq_avg (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (T : Time) :
    (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.latency : ℝ≥0∞) * ∑' n : ℕ,
          if w.source.capture n < T then
            w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0 := by
  unfold World.accruedFrames World.latencyCost
  have hterm : ∀ n : ℕ,
      (if w.source.capture n < T then
          ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.latencyAt plays r n)
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if w.source.capture n < T then
            w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0 := fun n => by
    by_cases h : w.source.capture n < T
    · simp only [h, ↓reduceIte, mul_assoc, Finset.sum_mul]
    · simp [h]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, mul_comm (c.latency : ℝ≥0∞), mul_assoc,
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), Finset.mul_sum]

private theorem accruedOutputs_missed_eq_avg (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (T : Time) :
    (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * ∑' k : ℕ,
          if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
  unfold World.accruedOutputs
  rw [← mul_assoc, mul_comm (c.missed : ℝ≥0∞), mul_assoc, Finset.mul_sum]

private theorem latency_add_missed_le_accruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (T : Time) :
    (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
      ≤ w.accruedCost plays c T := by
  unfold World.accruedCost
  calc (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
      ≤ ((c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
          + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
          + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
          + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T)
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T := by
          refine add_le_add ?_ le_rfl
          exact le_add_self.trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
    _ ≤ _ := le_add_right le_rfl

/-- **Conditional-on-macro-fields remote-delivery outage/pause lower bound on `UnifiedWorld`:**
for every macro-field assignment `mc : MacroSpace H R` and every `CodedSolution` `τ` carrying
frames on sender-incident links with `WithinStep u` (`u < 1`) a.s.,
`unifiedRemoteDeliveryFloorAt dep c u mc ≤ τ.leastExpectedCost nonMacroMeasure ...`. -/
theorem unified_remoteDelivery_lower_bound_cond [DecidableEq H] (dep : Deployment H R)
    (mc : MacroSpace H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    (hstep : ∀ᵐ rem ∂nonMacroMeasure,
      τ.WithinStep (unifiedWorld dep (combineMacro mc rem)) lookahead u) :
    unifiedRemoteDeliveryFloorAt dep c u mc
      ≤ τ.leastExpectedCost nonMacroMeasure (fun rem => unifiedWorld dep (combineMacro mc rem))
          lookahead c := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedRemoteDeliveryFloorAt]
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hTpos : ∀ n, 0 < T n := fun n => by positivity
  have htame_all : ∀ᵐ rem ∂nonMacroMeasure, ∀ r : Fin R,
      Tame (outRaw (extractHyper (combineMacro mc rem).1)
        (extractDyn (combineMacro mc rem).2) dep.sender (dep.host r)) :=
    ae_all_iff.mpr fun r => ae_tame_outageRaw_cond mc dep.sender (dep.host r)
  have hM₀_bound : ∀ M₀ : ℕ,
      nonMacroMeasure (startGoodRem dep (M₀ : ℝ)) * unifiedRemoteDeliveryFloorAt dep c u mc
        ≤ τ.leastExpectedCost nonMacroMeasure (fun rem => unifiedWorld dep (combineMacro mc rem))
            lookahead c := by
    intro M₀
    let obs : ℕ → NonMacroSpace H R → ℝ≥0∞ := fun n rem =>
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, remoteSpeakerObs dep c u (M₀ : ℝ) T r n (combineMacro mc rem)
    set B : ℝ≥0∞ := ENNReal.ofReal (max 0 (remoteUnitCost dep c u) * dep.rate
      * Real.exp (-maxClockLogRate) / (remWinSize u : ℝ))
    have hbdd : ∀ n rem, obs n rem ≤ B := fun n rem => by
      dsimp only [obs]
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, remoteSpeakerObs dep c u (M₀ : ℝ) T r n (combineMacro mc rem)
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, B :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              remoteSpeakerObs_le_bound dep c u (Nat.cast_nonneg M₀) hTpos r n _) _
        _ = B := avg_fin_const hR B
    have hpath : ∀ᵐ rem ∂nonMacroMeasure, ∀ n, obs n rem
        ≤ ((c.latency : ℝ≥0∞) * (unifiedWorld dep (combineMacro mc rem)).accruedFrames
              ((unifiedWorld dep (combineMacro mc rem)).latencyCost
                (τ.plays (unifiedWorld dep (combineMacro mc rem)) lookahead)) (T n)
            + (c.missed : ℝ≥0∞) * (unifiedWorld dep (combineMacro mc rem)).accruedOutputs
              (fun r k => (missedAt (τ.plays (unifiedWorld dep (combineMacro mc rem)) lookahead r) k
                : ℝ≥0∞)) (T n))
          / ENNReal.ofReal (T n) := by
      filter_upwards [htame_all, hstep] with rem ht hs n
      set w := unifiedWorld dep (combineMacro mc rem)
      set plays := τ.plays w lookahead
      dsimp only [obs]
      rw [accruedFrames_latencyCost_eq_avg w plays c (T n),
        accruedOutputs_missed_eq_avg w plays c (T n), ← mul_add, ← Finset.sum_add_distrib]
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, remoteSpeakerObs dep c u (M₀ : ℝ) T r n (combineMacro mc rem)
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (((c.missed : ℝ≥0∞) * ∑' k : ℕ, if (w.speaker r).out k < T n
                  then (missedAt (plays r) k : ℝ≥0∞) else 0)
                + (c.latency : ℝ≥0∞) * ∑' m : ℕ, if w.source.capture m < T n
                  then w.latencyAt plays r m
                    * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
              / ENNReal.ofReal (T n) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              remoteSpeakerObs_le_speaker_cost dep c u (M₀ : ℝ) T τ lookahead hframes r n _
                (ht r) hs) _
        _ = _ := by
            simp_rw [div_eq_mul_inv, add_comm ((c.missed : ℝ≥0∞) * _)]
            rw [← Finset.sum_mul, mul_assoc]
    have hcomb_m : Measurable (combineMacro mc) :=
      splitUnified.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have hliminf : nonMacroMeasure (startGoodRem dep (M₀ : ℝ))
          * unifiedRemoteDeliveryFloorAt dep c u mc
        ≤ liminf (fun n => ∫⁻ rem, obs n rem ∂nonMacroMeasure) atTop := by
      have hint_obs : ∀ n, ∫⁻ rem, obs n rem ∂nonMacroMeasure
          = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ∫⁻ rem, remoteSpeakerObs dep c u (M₀ : ℝ) T r n (combineMacro mc rem)
                ∂nonMacroMeasure := fun n => by
        dsimp only [obs]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
          lintegral_finsetSum (f := fun r rem =>
            remoteSpeakerObs dep c u (M₀ : ℝ) T r n (combineMacro mc rem)) _ fun r _ =>
            (measurable_remoteSpeakerObs dep c u (M₀ : ℝ) T r n).comp hcomb_m]
      simp_rw [hint_obs]
      unfold unifiedRemoteDeliveryFloorAt
      rw [← mul_assoc, mul_comm (nonMacroMeasure _), mul_assoc, Finset.mul_sum]
      exact (mul_le_mul_right ((Finset.sum_le_sum fun r _ =>
        remoteSpeakerObs_liminf_ge_cond dep c u mc (M₀ : ℝ) hT hTpos r).trans
        (sum_liminf_le Finset.univ _)) _).trans (mul_liminf_le _ _)
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := nonMacroMeasure)
      (world := fun rem => unifiedWorld dep (combineMacro mc rem)) (lookahead := lookahead) (c := c)
      hT ENNReal.ofReal_ne_top hbdd
      (fun rem tn => latency_add_missed_le_accruedCost _ _ c tn) hpath
    exact hliminf.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)
  have hfl_ne_top : unifiedRemoteDeliveryFloorAt dep c u mc ≠ ⊤ := by
    unfold unifiedRemoteDeliveryFloorAt unifiedRemoteSpeakerFloorAt
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
      (ENNReal.sum_ne_top.mpr fun r _ => ?_)
    split_ifs
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (outageWinProbAt_le_one dep u _))
    · exact ENNReal.zero_ne_top
  have hlim := ENNReal.Tendsto.mul_const (tendsto_nonMacroMeasure_startGoodRem dep)
    (b := unifiedRemoteDeliveryFloorAt dep c u mc) (Or.inr hfl_ne_top)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM₀_bound)

/-- **Unconditional remote-delivery outage/pause lower bound on `UnifiedWorld`:**
for any `CodedSolution` `τ` carrying frames on sender-incident links with `WithinStep u` a.s.,
`unifiedRemoteDeliveryFloor dep c u ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) ...`.
Strictly positive whenever `∃ r, dep.host r ≠ dep.sender`, `0 < c.missed`, `0 < c.latency`,
and `u < 1`. -/
theorem unified_remoteDelivery_lower_bound [DecidableEq H] (dep : Deployment H R)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) :
    unifiedRemoteDeliveryFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedRemoteDeliveryFloor, unifiedRemoteDeliveryFloorAt]
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hTpos : ∀ n, 0 < T n := fun n => by positivity
  have htame_all : ∀ᵐ p ∂unifiedMeasure, ∀ r : Fin R,
      Tame (outRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)) :=
    ae_all_iff.mpr fun r => ae_tame_outageRaw (H := H) (R := R) dep.sender (dep.host r)
  have hM₀_bound : ∀ M₀ : ℕ,
      nonMacroMeasure (startGoodRem dep (M₀ : ℝ)) * unifiedRemoteDeliveryFloor dep c u
        ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
    intro M₀
    let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, remoteSpeakerObs dep c u (M₀ : ℝ) T r n p
    set B : ℝ≥0∞ := ENNReal.ofReal (max 0 (remoteUnitCost dep c u) * dep.rate
      * Real.exp (-maxClockLogRate) / (remWinSize u : ℝ))
    have hbdd : ∀ n p, obs n p ≤ B := fun n p => by
      dsimp only [obs]
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, remoteSpeakerObs dep c u (M₀ : ℝ) T r n p
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, B :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              remoteSpeakerObs_le_bound dep c u (Nat.cast_nonneg M₀) hTpos r n p) _
        _ = B := avg_fin_const hR B
    have hpath : ∀ᵐ p ∂unifiedMeasure, ∀ n, obs n p
        ≤ ((c.latency : ℝ≥0∞) * (unifiedWorld dep p).accruedFrames
              ((unifiedWorld dep p).latencyCost (τ.plays (unifiedWorld dep p) lookahead)) (T n)
            + (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
              (fun r k => (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) (T n))
          / ENNReal.ofReal (T n) := by
      filter_upwards [htame_all, hstep] with p ht hs n
      set w := unifiedWorld dep p
      set plays := τ.plays w lookahead
      dsimp only [obs]
      rw [accruedFrames_latencyCost_eq_avg w plays c (T n),
        accruedOutputs_missed_eq_avg w plays c (T n), ← mul_add, ← Finset.sum_add_distrib]
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, remoteSpeakerObs dep c u (M₀ : ℝ) T r n p
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (((c.missed : ℝ≥0∞) * ∑' k : ℕ, if (w.speaker r).out k < T n
                  then (missedAt (plays r) k : ℝ≥0∞) else 0)
                + (c.latency : ℝ≥0∞) * ∑' m : ℕ, if w.source.capture m < T n
                  then w.latencyAt plays r m
                    * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
              / ENNReal.ofReal (T n) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              remoteSpeakerObs_le_speaker_cost dep c u (M₀ : ℝ) T τ lookahead hframes r n p
                (ht r) hs) _
        _ = _ := by
            simp_rw [div_eq_mul_inv, add_comm ((c.missed : ℝ≥0∞) * _)]
            rw [← Finset.sum_mul, mul_assoc]
    have hliminf : nonMacroMeasure (startGoodRem dep (M₀ : ℝ)) * unifiedRemoteDeliveryFloor dep c u
        ≤ liminf (fun n => ∫⁻ p, obs n p ∂unifiedMeasure) atTop := by
      have hint_obs : ∀ n, ∫⁻ p, obs n p ∂unifiedMeasure
          = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ∫⁻ p, remoteSpeakerObs dep c u (M₀ : ℝ) T r n p ∂unifiedMeasure := fun n => by
        dsimp only [obs]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
          lintegral_finsetSum _ fun r _ => measurable_remoteSpeakerObs dep c u (M₀ : ℝ) T r n]
      simp_rw [hint_obs]
      rw [unifiedRemoteDeliveryFloor_eq_avg, ← mul_assoc, mul_comm (nonMacroMeasure _), mul_assoc,
        Finset.mul_sum]
      exact (mul_le_mul_right ((Finset.sum_le_sum fun r _ =>
        remoteSpeakerObs_liminf_ge dep c u (M₀ : ℝ) hT hTpos r).trans
        (sum_liminf_le Finset.univ _)) _).trans (mul_liminf_le _ _)
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := unifiedMeasure)
      (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
      hT ENNReal.ofReal_ne_top hbdd
      (fun p tn => latency_add_missed_le_accruedCost _ _ c tn) hpath
    exact hliminf.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)
  have hfl_ne_top : unifiedRemoteDeliveryFloor dep c u ≠ ⊤ := by
    rw [unifiedRemoteDeliveryFloor_eq_avg]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
      (ENNReal.sum_ne_top.mpr fun r _ => ?_)
    unfold unifiedRemoteSpeakerFloor
    by_cases h : dep.host r ≠ dep.sender ∧ u < 1
    · have hle : ∀ mc : MacroSpace H R, unifiedRemoteSpeakerFloorAt dep c u r mc
          ≤ ENNReal.ofReal (remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate)
              / (remWinSize u : ℝ)) := fun mc => by
        unfold unifiedRemoteSpeakerFloorAt; rw [ite_eq_left h]
        calc _ ≤ _ * 1 := mul_le_mul_right (outageWinProbAt_le_one dep u _) _
          _ = _ := mul_one _
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono hle).trans
        (by rw [lintegral_const, measure_univ (μ := macroMeasure), mul_one]))
    · have hzero : ∀ mc : MacroSpace H R, unifiedRemoteSpeakerFloorAt dep c u r mc = 0 :=
        fun mc => by unfold unifiedRemoteSpeakerFloorAt; exact ite_eq_right h
      simp_rw [hzero]; simp
  have hlim := ENNReal.Tendsto.mul_const (tendsto_nonMacroMeasure_startGoodRem dep)
    (b := unifiedRemoteDeliveryFloor dep c u) (Or.inr hfl_ne_top)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM₀_bound)

end RemoteDelivery

/-! ## 4. Combined non-gauge floor and composable horizon observable -/

section CombinedNonGauge

/-- Conditional-on-macro-fields per-speaker combined non-gauge floor: pointwise maximum of the
irreducible receiver hardware xrun floor and the causal remote-delivery outage/pause floor. -/
def unifiedNonGaugeSpeakerFloorAt [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (r : Fin R) (mc : MacroSpace H R) : ℝ≥0∞ :=
  max (unifiedRxSpeakerFloorAt dep c r (mc ⟨.xiHostOs (dep.host r), trivial⟩))
      (unifiedRemoteSpeakerFloorAt dep c u r mc)

/-- Conditional-on-macro-fields speaker-averaged combined non-gauge floor. -/
def unifiedNonGaugeFloorAt [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (mc : MacroSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, unifiedNonGaugeSpeakerFloorAt dep c u r mc

/-- Unconditional per-speaker combined non-gauge floor integrated over `macroMeasure`. -/
def unifiedNonGaugeSpeakerFloor [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (r : Fin R) : ℝ≥0∞ :=
  ∫⁻ mc : MacroSpace H R, unifiedNonGaugeSpeakerFloorAt dep c u r mc ∂macroMeasure

/-- **Combined non-gauge Bayes cost floor on `UnifiedWorld`**: dominates both
`unifiedRxXrunFloor` and `unifiedRemoteDeliveryFloor` while using only the `c.latency` and
`c.missed` objectives, so downstream optimality theorems can add the gauge asymmetry floor on
`c.sync` / `c.tracking` / `c.roughness` / `c.discontinuities` cleanly. -/
def unifiedNonGaugeFloor [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ mc : MacroSpace H R, unifiedNonGaugeFloorAt dep c u mc ∂macroMeasure

theorem measurable_unifiedNonGaugeSpeakerFloorAt [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : ℝ) (r : Fin R) :
    Measurable (unifiedNonGaugeSpeakerFloorAt dep c u r) := by
  let cOs : {c : HyperCoord H R // isMacroCoord c} := ⟨HyperCoord.xiHostOs (dep.host r), trivial⟩
  exact ((measurable_unifiedRxSpeakerFloorAt dep c r).comp
    (measurable_pi_apply cOs)).max
    (measurable_unifiedRemoteSpeakerFloorAt dep c u r)

theorem unifiedNonGaugeFloor_eq_avg [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ) :
    unifiedNonGaugeFloor dep c u
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, unifiedNonGaugeSpeakerFloor dep c u r := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedNonGaugeFloor, unifiedNonGaugeFloorAt]
  unfold unifiedNonGaugeFloor unifiedNonGaugeFloorAt unifiedNonGaugeSpeakerFloor
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))]
  congr 1
  exact lintegral_finsetSum Finset.univ fun r _ =>
    measurable_unifiedNonGaugeSpeakerFloorAt dep c u r

theorem unifiedRxXrunFloorAt_le_unifiedNonGaugeFloorAt [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : ℝ) (mc : MacroSpace H R) :
    unifiedRxXrunFloorAt dep c (fun h => mc ⟨.xiHostOs h, trivial⟩)
      ≤ unifiedNonGaugeFloorAt dep c u mc :=
  mul_le_mul_right (Finset.sum_le_sum fun _ _ => le_max_left _ _) _

theorem unifiedRemoteDeliveryFloorAt_le_unifiedNonGaugeFloorAt [DecidableEq H]
    (dep : Deployment H R) (c : Weights) (u : ℝ) (mc : MacroSpace H R) :
    unifiedRemoteDeliveryFloorAt dep c u mc ≤ unifiedNonGaugeFloorAt dep c u mc :=
  mul_le_mul_right (Finset.sum_le_sum fun _ _ => le_max_right _ _) _

theorem unifiedRxXrunFloor_le_unifiedNonGaugeFloor [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : ℝ) :
    unifiedRxXrunFloor dep c ≤ unifiedNonGaugeFloor dep c u := by
  rw [unifiedRxXrunFloor_eq_avg, unifiedNonGaugeFloor_eq_avg]
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
  have h1 : unifiedRxSpeakerFloor dep c r
      = ∫⁻ mc : MacroSpace H R,
          unifiedRxSpeakerFloorAt dep c r (mc ⟨.xiHostOs (dep.host r), trivial⟩) ∂macroMeasure := by
    unfold unifiedRxSpeakerFloor
    have hmp : MeasurePreserving (fun θ : HyperSpace H R => θ (.xiHostOs (dep.host r)))
        hyperMeasure (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi hyperCoordLaw (.xiHostOs (dep.host r))
    have hmp' : MeasurePreserving
        (fun mc : MacroSpace H R => mc ⟨.xiHostOs (dep.host r), trivial⟩)
        macroMeasure (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi
        (fun c : {c : HyperCoord H R // isMacroCoord c} => hyperCoordLaw c.1)
        ⟨.xiHostOs (dep.host r), trivial⟩
    have ha : ∫⁻ θ : HyperSpace H R,
          unifiedRxSpeakerFloorAt dep c r (θ (.xiHostOs (dep.host r))) ∂hyperMeasure
        = ∫⁻ x : ℝ, unifiedRxSpeakerFloorAt dep c r x ∂(gaussianReal 0 1) :=
      hmp.lintegral_comp (measurable_unifiedRxSpeakerFloorAt dep c r)
    have hb : ∫⁻ mc : MacroSpace H R,
          unifiedRxSpeakerFloorAt dep c r (mc ⟨.xiHostOs (dep.host r), trivial⟩) ∂macroMeasure
        = ∫⁻ x : ℝ, unifiedRxSpeakerFloorAt dep c r x ∂(gaussianReal 0 1) :=
      hmp'.lintegral_comp (measurable_unifiedRxSpeakerFloorAt dep c r)
    exact ha.trans hb.symm
  rw [h1]
  exact lintegral_mono fun mc => le_max_left _ _

theorem unifiedRemoteDeliveryFloor_le_unifiedNonGaugeFloor [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : ℝ) :
    unifiedRemoteDeliveryFloor dep c u ≤ unifiedNonGaugeFloor dep c u :=
  lintegral_mono fun mc => unifiedRemoteDeliveryFloorAt_le_unifiedNonGaugeFloorAt dep c u mc

theorem unifiedNonGaugeFloor_pos [DecidableEq H] (dep : Deployment H R) {c : Weights} (u : ℝ)
    (hR : 0 < R) (hm : 0 < c.missed) : 0 < unifiedNonGaugeFloor dep c u :=
  lt_of_lt_of_le (unifiedRxXrunFloor_pos dep hR hm)
    (unifiedRxXrunFloor_le_unifiedNonGaugeFloor dep c u)

/-- Composable per-speaker combined non-gauge horizon observable: selects per speaker and per macro
environment `mc = (splitUnified p).1` whichever of `rxSpeakerObs` or `remoteSpeakerObs` attains the
larger conditional floor. -/
def nonGaugeSpeakerObs [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ) (M₀ : ℝ)
    (T : ℕ → ℝ) (r : Fin R) (n : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if unifiedRemoteSpeakerFloorAt dep c u r (splitUnified p).1
      ≤ unifiedRxSpeakerFloorAt dep c r (p.1 (.xiHostOs (dep.host r)))
  then rxSpeakerObs dep c M₀ T r n p
  else remoteSpeakerObs dep c u M₀ T r n p

/-- Composable speaker-averaged combined non-gauge horizon observable. -/
def nonGaugeObs [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ) (M₀ : ℝ)
    (T : ℕ → ℝ) (n : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, nonGaugeSpeakerObs dep c u M₀ T r n p

theorem measurable_nonGaugeSpeakerObs [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (M₀ : ℝ) (T : ℕ → ℝ) (r : Fin R) (n : ℕ) :
    Measurable (nonGaugeSpeakerObs dep c u M₀ T r n) := by
  unfold nonGaugeSpeakerObs
  have hm1 : Measurable fun p : UnifiedSpace H R =>
      unifiedRemoteSpeakerFloorAt dep c u r (splitUnified p).1 :=
    (measurable_unifiedRemoteSpeakerFloorAt dep c u r).comp
      (measurable_fst.comp splitUnified.measurable)
  have hm2 : Measurable fun p : UnifiedSpace H R =>
      unifiedRxSpeakerFloorAt dep c r (p.1 (.xiHostOs (dep.host r))) :=
    (measurable_unifiedRxSpeakerFloorAt dep c r).comp
      ((measurable_pi_apply (HyperCoord.xiHostOs (dep.host r))).comp measurable_fst)
  exact Measurable.ite (measurableSet_le hm1 hm2)
    (measurable_rxSpeakerObs dep c M₀ T r n) (measurable_remoteSpeakerObs dep c u M₀ T r n)

theorem measurable_nonGaugeObs [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (M₀ : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measurable (nonGaugeObs dep c u M₀ T n) :=
  measurable_const.mul (Finset.measurable_sum _ fun r _ =>
    measurable_nonGaugeSpeakerObs dep c u M₀ T r n)

theorem nonGaugeSpeakerObs_liminf_ge_cond [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (u : ℝ) (mc : MacroSpace H R) (M₀ : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hTpos : ∀ n, 0 < T n) (r : Fin R) :
    nonMacroMeasure (startGoodRem dep M₀) * unifiedNonGaugeSpeakerFloorAt dep c u r mc
      ≤ liminf (fun n => ∫⁻ rem, nonGaugeSpeakerObs dep c u M₀ T r n (combineMacro mc rem)
          ∂nonMacroMeasure) atTop := by
  have hmc_eq : ∀ rem : NonMacroSpace H R, (splitUnified (combineMacro mc rem)).1 = mc :=
    fun rem => by simp [combineMacro]
  have hxi_eq : ∀ rem : NonMacroSpace H R,
      (combineMacro mc rem).1 (.xiHostOs (dep.host r)) = mc ⟨.xiHostOs (dep.host r), trivial⟩ :=
    fun rem => combineMacro_fst_of_macro mc rem (c := .xiHostOs (dep.host r)) trivial
  unfold unifiedNonGaugeSpeakerFloorAt nonGaugeSpeakerObs
  simp_rw [hmc_eq, hxi_eq]
  by_cases hle : unifiedRemoteSpeakerFloorAt dep c u r mc
      ≤ unifiedRxSpeakerFloorAt dep c r (mc ⟨.xiHostOs (dep.host r), trivial⟩)
  · rw [max_eq_left hle]
    simp_rw [ite_eq_left hle]
    exact rxSpeakerObs_liminf_ge_cond dep c mc M₀ hT hTpos r
  · rw [max_eq_right (le_of_not_ge hle)]
    simp_rw [ite_eq_right hle]
    exact remoteSpeakerObs_liminf_ge_cond dep c u mc M₀ hT hTpos r

theorem nonGaugeSpeakerObs_liminf_ge [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    (M₀ : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hTpos : ∀ n, 0 < T n) (r : Fin R) :
    nonMacroMeasure (startGoodRem dep M₀) * unifiedNonGaugeSpeakerFloor dep c u r
      ≤ liminf (fun n => ∫⁻ p, nonGaugeSpeakerObs dep c u M₀ T r n p ∂unifiedMeasure) atTop := by
  have hint_eq : ∀ n, ∫⁻ p, nonGaugeSpeakerObs dep c u M₀ T r n p ∂unifiedMeasure
      = ∫⁻ mc : MacroSpace H R, ∫⁻ rem : NonMacroSpace H R,
          nonGaugeSpeakerObs dep c u M₀ T r n (combineMacro mc rem)
            ∂nonMacroMeasure ∂macroMeasure := fun n => by
    have hmp_s := measurePreserving_splitUnified_symm (H := H) (R := R)
    rw [← hmp_s.lintegral_comp (measurable_nonGaugeSpeakerObs dep c u M₀ T r n)]
    exact MeasureTheory.lintegral_prod _
      ((measurable_nonGaugeSpeakerObs dep c u M₀ T r n).comp
        splitUnified.symm.measurable).aemeasurable
  simp_rw [hint_eq]
  unfold unifiedNonGaugeSpeakerFloor
  rw [← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine (lintegral_mono fun mc =>
    nonGaugeSpeakerObs_liminf_ge_cond dep c u mc M₀ hT hTpos r).trans ?_
  exact lintegral_liminf_le fun n =>
    Measurable.lintegral_prod_right
      ((measurable_nonGaugeSpeakerObs dep c u M₀ T r n).comp splitUnified.symm.measurable)

/-- **Composable non-gauge horizon-observable package (`c.latency` + `c.missed` only):**
for ANY cutoff `M₀ ≥ 0`, ANY horizon sequence `T → ∞` (`∀ n, 0 < T n`), and ANY `CodedSolution`
`τ` carrying frames on sender-incident links with `WithinStep u` a.s., `nonGaugeObs` is measurable,
uniformly bounded by a finite constant `B ≠ ⊤`, pathwise bounded by the `c.latency + c.missed`
part of `World.accruedCost` divided by `T n`, and has expected `liminf` at least
`nonMacroMeasure (startGoodRem dep M₀) * unifiedNonGaugeFloor dep c u`.
Downstream `UnifiedOptimal.lean` can add this observable directly to a gauge-asymmetry observable
on `c.sync`, `c.tracking`, `c.roughness`, `c.discontinuities` without double-counting. -/
theorem unifiedNonGauge_horizon_obs [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hTpos : ∀ n, 0 < T n)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) :
    (∀ n, Measurable (nonGaugeObs dep c u M₀ T n))
    ∧ (∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n p, nonGaugeObs dep c u M₀ T n p ≤ B)
    ∧ (∀ᵐ p ∂unifiedMeasure, ∀ n, nonGaugeObs dep c u M₀ T n p
        ≤ ((c.latency : ℝ≥0∞) * (unifiedWorld dep p).accruedFrames
              ((unifiedWorld dep p).latencyCost (τ.plays (unifiedWorld dep p) lookahead)) (T n)
            + (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
              (fun r k => (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) (T n))
          / ENNReal.ofReal (T n))
    ∧ nonMacroMeasure (startGoodRem dep M₀) * unifiedNonGaugeFloor dep c u
        ≤ liminf (fun n => ∫⁻ p, nonGaugeObs dep c u M₀ T n p ∂unifiedMeasure) atTop := by
  refine ⟨fun n => measurable_nonGaugeObs dep c u M₀ T n, ?_, ?_, ?_⟩
  · -- Uniform finite upper bound.
    let B₁ : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate))
    let B₂ : ℝ≥0∞ := ENNReal.ofReal (max 0 (remoteUnitCost dep c u) * dep.rate
      * Real.exp (-maxClockLogRate) / (remWinSize u : ℝ))
    refine ⟨max B₁ B₂, max_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top, fun n p => ?_⟩
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [nonGaugeObs]
    unfold nonGaugeObs
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, nonGaugeSpeakerObs dep c u M₀ T r n p
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, max B₁ B₂ := by
          refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
          unfold nonGaugeSpeakerObs
          split_ifs
          · exact (rxSpeakerObs_le_bound dep c hM₀ hTpos r n p).trans (le_max_left _ _)
          · exact (remoteSpeakerObs_le_bound dep c u hM₀ hTpos r n p).trans (le_max_right _ _)
      _ = max B₁ B₂ := avg_fin_const hR _
  · -- Pathwise bound into `c.latency + c.missed`.
    have htame_all : ∀ᵐ p ∂unifiedMeasure, ∀ r : Fin R,
        Tame (outRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)) :=
      ae_all_iff.mpr fun r => ae_tame_outageRaw (H := H) (R := R) dep.sender (dep.host r)
    filter_upwards [htame_all, hstep] with p ht hs n
    set w := unifiedWorld dep p
    set plays := τ.plays w lookahead
    unfold nonGaugeObs
    rw [accruedFrames_latencyCost_eq_avg w plays c (T n),
      accruedOutputs_missed_eq_avg w plays c (T n), ← mul_add, ← Finset.sum_add_distrib]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, nonGaugeSpeakerObs dep c u M₀ T r n p
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (((c.missed : ℝ≥0∞) * ∑' k : ℕ, if (w.speaker r).out k < T n
                then (missedAt (plays r) k : ℝ≥0∞) else 0)
              + (c.latency : ℝ≥0∞) * ∑' m : ℕ, if w.source.capture m < T n
                then w.latencyAt plays r m
                  * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
            / ENNReal.ofReal (T n) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
          unfold nonGaugeSpeakerObs
          split_ifs
          · exact (rxSpeakerObs_le_speaker_missed dep c M₀ T τ lookahead r n p).trans
              (ENNReal.div_le_div_right (le_add_right le_rfl) _)
          · exact remoteSpeakerObs_le_speaker_cost dep c u M₀ T τ lookahead hframes r n p
              (ht r) hs
      _ = _ := by
          simp_rw [div_eq_mul_inv, add_comm ((c.missed : ℝ≥0∞) * _)]
          rw [← Finset.sum_mul, mul_assoc]
  · -- Expected `liminf` lower bound.
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [unifiedNonGaugeFloor, unifiedNonGaugeFloorAt]
    have hint_obs : ∀ n, ∫⁻ p, nonGaugeObs dep c u M₀ T n p ∂unifiedMeasure
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ∫⁻ p, nonGaugeSpeakerObs dep c u M₀ T r n p ∂unifiedMeasure := fun n => by
      unfold nonGaugeObs
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
        lintegral_finsetSum _ fun r _ => measurable_nonGaugeSpeakerObs dep c u M₀ T r n]
    simp_rw [hint_obs]
    rw [unifiedNonGaugeFloor_eq_avg, ← mul_assoc, mul_comm (nonMacroMeasure _), mul_assoc,
      Finset.mul_sum]
    exact (mul_le_mul_right ((Finset.sum_le_sum fun r _ =>
      nonGaugeSpeakerObs_liminf_ge dep c u M₀ hT hTpos r).trans
      (sum_liminf_le Finset.univ _)) _).trans (mul_liminf_le _ _)

private theorem unifiedNonGaugeFloorAt_ne_top [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : ℝ) (mc : MacroSpace H R) (hR : 0 < R) :
    unifiedNonGaugeFloorAt dep c u mc ≠ ⊤ := by
  unfold unifiedNonGaugeFloorAt unifiedNonGaugeSpeakerFloorAt
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
    (ENNReal.sum_ne_top.mpr fun r _ => max_ne_top ?_ ?_)
  · unfold unifiedRxSpeakerFloorAt unifiedRxRateAt
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun j _ =>
        ne_top_of_le_ne_top ENNReal.one_ne_top (rxSampleMissProbAt_le_one _
          (mul_nonneg (Real.exp_pos _).le (add_nonneg (dep.speakerLead_pos r).le
            (div_nonneg (Nat.cast_nonneg j) dep.rate_pos.le))))))
  · unfold unifiedRemoteSpeakerFloorAt
    split_ifs
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (outageWinProbAt_le_one dep u _))
    · exact ENNReal.zero_ne_top

private theorem unifiedNonGaugeFloor_ne_top [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : ℝ) (hR : 0 < R) :
    unifiedNonGaugeFloor dep c u ≠ ⊤ := by
  rw [unifiedNonGaugeFloor_eq_avg]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
    (ENNReal.sum_ne_top.mpr fun r _ => ?_)
  unfold unifiedNonGaugeSpeakerFloor unifiedNonGaugeSpeakerFloorAt
  let C₁ : ℝ≥0∞ := (c.missed : ℝ≥0∞) * (ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)
    / (dep.devBlockSize (some (dep.device r)) : ℝ))
    * (dep.devBlockSize (some (dep.device r)) : ℝ≥0∞))
  let C₂ : ℝ≥0∞ := ENNReal.ofReal (max 0 (remoteUnitCost dep c u) * dep.rate
    * Real.exp (-maxClockLogRate) / (remWinSize u : ℝ))
  have hle : ∀ mc : MacroSpace H R,
      max (unifiedRxSpeakerFloorAt dep c r (mc ⟨.xiHostOs (dep.host r), trivial⟩))
        (unifiedRemoteSpeakerFloorAt dep c u r mc) ≤ max C₁ C₂ := fun mc => by
    refine max_le ?_ ?_
    · refine le_trans ?_ (le_max_left C₁ C₂)
      unfold unifiedRxSpeakerFloorAt unifiedRxRateAt
      exact mul_le_mul_right (mul_le_mul_right ((Finset.sum_le_sum fun j _ =>
        rxSampleMissProbAt_le_one _ (mul_nonneg (Real.exp_pos _).le
          (add_nonneg (dep.speakerLead_pos r).le
            (div_nonneg (Nat.cast_nonneg j) dep.rate_pos.le)))).trans (by simp)) _) _
    · refine le_trans ?_ (le_max_right C₁ C₂)
      unfold unifiedRemoteSpeakerFloorAt
      split_ifs with h
      · calc _ ≤ ENNReal.ofReal (remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate)
                / (remWinSize u : ℝ)) * 1 := mul_le_mul_right (outageWinProbAt_le_one dep u _) _
          _ = ENNReal.ofReal (remoteUnitCost dep c u * dep.rate * Real.exp (-maxClockLogRate)
                / (remWinSize u : ℝ)) := mul_one _
          _ ≤ C₂ := ENNReal.ofReal_le_ofReal (by
              have hα := remoteUnitCost_nonneg dep c h.2
              rw [max_eq_right hα])
      · exact zero_le
  refine ne_top_of_le_ne_top (max_ne_top ?_ ENNReal.ofReal_ne_top)
    ((lintegral_mono hle).trans (by rw [lintegral_const, measure_univ, mul_one]))
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.natCast_ne_top _))

/-- **Conditional-on-macro-fields combined non-gauge lower bound on `UnifiedWorld`**. -/
theorem unifiedNonGaugeFloor_le_leastExpectedCost_cond [DecidableEq H] (dep : Deployment H R)
    (mc : MacroSpace H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    (hstep : ∀ᵐ rem ∂nonMacroMeasure,
      τ.WithinStep (unifiedWorld dep (combineMacro mc rem)) lookahead u) :
    unifiedNonGaugeFloorAt dep c u mc
      ≤ τ.leastExpectedCost nonMacroMeasure (fun rem => unifiedWorld dep (combineMacro mc rem))
          lookahead c := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedNonGaugeFloorAt]
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hTpos : ∀ n, 0 < T n := fun n => by positivity
  have htame_all : ∀ᵐ rem ∂nonMacroMeasure, ∀ r : Fin R,
      Tame (outRaw (extractHyper (combineMacro mc rem).1)
        (extractDyn (combineMacro mc rem).2) dep.sender (dep.host r)) :=
    ae_all_iff.mpr fun r => ae_tame_outageRaw_cond mc dep.sender (dep.host r)
  have hM₀_bound : ∀ M₀ : ℕ,
      nonMacroMeasure (startGoodRem dep (M₀ : ℝ)) * unifiedNonGaugeFloorAt dep c u mc
        ≤ τ.leastExpectedCost nonMacroMeasure (fun rem => unifiedWorld dep (combineMacro mc rem))
            lookahead c := by
    intro M₀
    let obs : ℕ → NonMacroSpace H R → ℝ≥0∞ := fun n rem =>
      nonGaugeObs dep c u (M₀ : ℝ) T n (combineMacro mc rem)
    let B₁ : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate))
    let B₂ : ℝ≥0∞ := ENNReal.ofReal (max 0 (remoteUnitCost dep c u) * dep.rate
      * Real.exp (-maxClockLogRate) / (remWinSize u : ℝ))
    have hbdd : ∀ n rem, obs n rem ≤ max B₁ B₂ := fun n rem => by
      dsimp only [obs]; unfold nonGaugeObs
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, nonGaugeSpeakerObs dep c u (M₀ : ℝ) T r n
              (combineMacro mc rem)
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, max B₁ B₂ := by
            refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
            unfold nonGaugeSpeakerObs
            split_ifs
            · exact (rxSpeakerObs_le_bound dep c (Nat.cast_nonneg M₀) hTpos r n _).trans
                (le_max_left _ _)
            · exact (remoteSpeakerObs_le_bound dep c u (Nat.cast_nonneg M₀) hTpos r n _).trans
                (le_max_right _ _)
        _ = max B₁ B₂ := avg_fin_const hR _
    have hpath : ∀ᵐ rem ∂nonMacroMeasure, ∀ n, obs n rem
        ≤ ((c.latency : ℝ≥0∞) * (unifiedWorld dep (combineMacro mc rem)).accruedFrames
              ((unifiedWorld dep (combineMacro mc rem)).latencyCost
                (τ.plays (unifiedWorld dep (combineMacro mc rem)) lookahead)) (T n)
            + (c.missed : ℝ≥0∞) * (unifiedWorld dep (combineMacro mc rem)).accruedOutputs
              (fun r k => (missedAt (τ.plays (unifiedWorld dep (combineMacro mc rem)) lookahead r) k
                : ℝ≥0∞)) (T n))
          / ENNReal.ofReal (T n) := by
      filter_upwards [htame_all, hstep] with rem ht hs n
      set w := unifiedWorld dep (combineMacro mc rem)
      set plays := τ.plays w lookahead
      dsimp only [obs]; unfold nonGaugeObs
      rw [accruedFrames_latencyCost_eq_avg w plays c (T n),
        accruedOutputs_missed_eq_avg w plays c (T n), ← mul_add, ← Finset.sum_add_distrib]
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, nonGaugeSpeakerObs dep c u (M₀ : ℝ) T r n
              (combineMacro mc rem)
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (((c.missed : ℝ≥0∞) * ∑' k : ℕ, if (w.speaker r).out k < T n
                  then (missedAt (plays r) k : ℝ≥0∞) else 0)
                + (c.latency : ℝ≥0∞) * ∑' m : ℕ, if w.source.capture m < T n
                  then w.latencyAt plays r m
                    * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
              / ENNReal.ofReal (T n) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
            unfold nonGaugeSpeakerObs
            split_ifs
            · exact (rxSpeakerObs_le_speaker_missed dep c (M₀ : ℝ) T τ lookahead r n _).trans
                (ENNReal.div_le_div_right (le_add_right le_rfl) _)
            · exact remoteSpeakerObs_le_speaker_cost dep c u (M₀ : ℝ) T τ lookahead hframes r n _
                (ht r) hs
        _ = _ := by
            simp_rw [div_eq_mul_inv, add_comm ((c.missed : ℝ≥0∞) * _)]
            rw [← Finset.sum_mul, mul_assoc]
    have hcomb_m : Measurable (combineMacro mc) :=
      splitUnified.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have hliminf : nonMacroMeasure (startGoodRem dep (M₀ : ℝ)) * unifiedNonGaugeFloorAt dep c u mc
        ≤ liminf (fun n => ∫⁻ rem, obs n rem ∂nonMacroMeasure) atTop := by
      have hint_obs : ∀ n, ∫⁻ rem, obs n rem ∂nonMacroMeasure
          = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ∫⁻ rem, nonGaugeSpeakerObs dep c u (M₀ : ℝ) T r n (combineMacro mc rem)
                ∂nonMacroMeasure := fun n => by
        dsimp only [obs]; unfold nonGaugeObs
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
          lintegral_finsetSum (f := fun r rem =>
            nonGaugeSpeakerObs dep c u (M₀ : ℝ) T r n (combineMacro mc rem)) _ fun r _ =>
            (measurable_nonGaugeSpeakerObs dep c u (M₀ : ℝ) T r n).comp hcomb_m]
      simp_rw [hint_obs]
      unfold unifiedNonGaugeFloorAt
      rw [← mul_assoc, mul_comm (nonMacroMeasure _), mul_assoc, Finset.mul_sum]
      exact (mul_le_mul_right ((Finset.sum_le_sum fun r _ =>
        nonGaugeSpeakerObs_liminf_ge_cond dep c u mc (M₀ : ℝ) hT hTpos r).trans
        (sum_liminf_le Finset.univ _)) _).trans (mul_liminf_le _ _)
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := nonMacroMeasure)
      (world := fun rem => unifiedWorld dep (combineMacro mc rem)) (lookahead := lookahead) (c := c)
      hT (max_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) hbdd
      (fun rem tn => latency_add_missed_le_accruedCost _ _ c tn) hpath
    exact hliminf.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)
  have hlim := ENNReal.Tendsto.mul_const (tendsto_nonMacroMeasure_startGoodRem dep)
    (b := unifiedNonGaugeFloorAt dep c u mc)
    (Or.inr (unifiedNonGaugeFloorAt_ne_top dep c u mc hR))
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM₀_bound)

/-- **Combined non-gauge Bayes lower bound on `UnifiedWorld`:**
for any `CodedSolution` `τ` carrying frames on sender-incident links with `WithinStep u` a.s.,
`unifiedNonGaugeFloor dep c u ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) ...`. -/
theorem unifiedNonGaugeFloor_le_leastExpectedCost [DecidableEq H] (dep : Deployment H R)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hframes : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender)
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) :
    unifiedNonGaugeFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedNonGaugeFloor, unifiedNonGaugeFloorAt]
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hTpos : ∀ n, 0 < T n := fun n => by positivity
  have hM₀_bound : ∀ M₀ : ℕ,
      nonMacroMeasure (startGoodRem dep (M₀ : ℝ)) * unifiedNonGaugeFloor dep c u
        ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
    intro M₀
    obtain ⟨_, ⟨B, hB_top, hbdd⟩, hpath, hliminf⟩ :=
      unifiedNonGauge_horizon_obs dep c u (Nat.cast_nonneg M₀) hT hTpos τ lookahead hframes hstep
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := unifiedMeasure)
      (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
      hT hB_top hbdd (fun p tn => latency_add_missed_le_accruedCost _ _ c tn) hpath
    exact hliminf.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)
  have hlim := ENNReal.Tendsto.mul_const (tendsto_nonMacroMeasure_startGoodRem dep)
    (b := unifiedNonGaugeFloor dep c u) (Or.inr (unifiedNonGaugeFloor_ne_top dep c u hR))
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM₀_bound)

/-- Direct corollary of `unifiedNonGaugeFloor_le_leastExpectedCost` for any `UnifiedCompared`
solution. -/
theorem UnifiedCompared.nonGaugeFloor_le_leastExpectedCost [DecidableEq H] {dep : Deployment H R}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : CodedSolution H R Msg}
    (hcmp : UnifiedCompared dep lookahead c u Msg τ) :
    unifiedNonGaugeFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c :=
  unifiedNonGaugeFloor_le_leastExpectedCost dep τ lookahead c hcmp.carriesFrames hcmp.withinStep

end CombinedNonGauge

end Unisono.Spec.UnifiedWorld
