/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.GenerativeWorld
public import Unisono.Spec.Models.PauseProcess
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Continuous sub-exponential queueing bounds, Fast ARQ, and Hybrid MDS FEC/ARQ

Self-contained continuous-distribution queueing tail bounds and budget-aware erasure recovery
analysis (zero dependency on `StreamingWorld.lean`, zero Dirac overfitting, zero periodic hacks).

## Sections
1. **Measurable Lindley backlog and compound-Poisson episode processes**: `backlogM`, `Tame`,
   `EpisodeProcess`, constructors from `PauseProcess.pausedPath` and `GenerativeWorld.Prior`.
2. **Sub-exponential moment generating function (MGF) laws (`SubExpLaw`)**: continuous gamma,
   (including Weibull shape `≥ 1`), general densities, bounded/Dirac laws, finite mixtures,
   convolution and compound-Poisson closures, and cluster bursts (`clusteredBurstLaw_subExp`).
3. **General continuous Lindley backlog and increment tails**: `measure_inc_gt_le_of_subExp`,
   `ae_tame_of_subExp`, `doob_max_prod_le`, `measure_backlogM_gt_le_of_subExp`,
   `indepFun_backlogM_increment`, and `measure_backlog_add_inc_gt_le_of_subExp`. The law of the
   backlog does not depend on time (`identDistrib_backlogM`), and the backlog is independent of all
   later increments (`indepFun_backlogM_later_increment`). Its tail with the load as prefactor
   (`measure_backlogM_gt_le_lintegral`, `measure_backlogM_pos_le_load`,
   `measure_backlogM_gt_le_of_load`, `measure_backlogM_gt_le_add_of_load`), and a positive backlog
   at two times (`measure_two_backlogM_pos_le`).
4. **Budget-aware urgency-driven Fast ARQ (`FastArqDrain`)**: computable scheduler
   (`fastArqNextBatch`, `fastArqStep`, `fastArqIter`), deterministic outage-drain theorem
   (`fastArq_drain_time_le`, `fastArq_drain_time_le_of_ceil`), multi-round recovery bound
   (`fastArq_miss_prob_le`, `fastArq_miss_prob_le_of_subExp`), and zero-RTT proactive repetition
   (`proactive_repeat_miss_le`).
5. **Maximum Distance Separable (MDS) Block FEC and Hybrid FEC/ARQ**: `(k, p)` MDS recovery
   (`MdsFecConfig`, `MdsFecRecoverable`), `mdsFec_block_unrecovered_le`,
   `mdsFec_unrecovered_le_two_pow`, `mdsFec_unrecovered_tendsto_zero`, `hybridFecArq_miss_prob_le`,
   `hybridFecArq_miss_prob_le_of_indep`, `hybridFecArq_miss_prob_le_of_subExp`, and strict
   domination lemmas over pure FEC and pure ARQ.
6. **Repeated attempts under drops, outages, and storm-gated burst losses**: the union bound over
   the first and the last attempt that fail at their times (`attempts_fail_le`), with a systematic
   code block (`fecArq_block_miss_le`) and as a sum over the distances of the attempts
   (`attemptsBound`, `all_attempts_fail_le`, `fecArq_block_miss_le_attemptsBound`); the loss of one
   and of two messages to outages and to bursts of losses during storms (`EpisodeLoss`,
   `measure_two_episodeLoss_le`), also at independent random times (`measure_mem_le_of_indepFun`);
   and closed forms for two-phase lengths (`TwoPhaseEpisodes`, `lossBound`,
   `attempts_miss_le_of_episodes`, `fecArq_block_miss_le_of_episodes`) with rational upper bounds
   of the exponentials (`expNegUpper`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Optimal.V2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec
open Unisono.Spec.GenerativeWorld (IsBacklog sumLaw pauseLaw)

/-! ## Section 1 — Measurable Lindley backlog and compound-Poisson episode processes -/

section BacklogAndProcess

/-- Rational approximation strictly above `t`, within `1 / (n + 1)` of `t`. -/
def ratAfter (n : ℕ) (t : ℝ) : ℚ :=
  ((⌊t * ((n : ℝ) + 1)⌋ : ℚ) + 1) / ((n : ℚ) + 1)

private theorem measurable_ratAfter (n : ℕ) : Measurable (ratAfter n) :=
  (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
    (Int.measurable_floor.comp (measurable_id.mul_const _))

private theorem tendsto_ratAfter (t : ℝ) :
    Tendsto (fun n : ℕ => (ratAfter n t : ℝ)) atTop (𝓝[Set.Ici t] t) := by
  have hlt : ∀ n : ℕ, t < (ratAfter n t : ℝ) := fun n => by
    unfold ratAfter; push_cast
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (Int.lt_floor_add_one _)
  have hle : ∀ n : ℕ, (ratAfter n t : ℝ) ≤ t + 1 / ((n : ℝ) + 1) := fun n => by
    unfold ratAfter; push_cast
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hn, add_mul, one_div, inv_mul_cancel₀ hn.ne']
    linarith [Int.floor_le (t * ((n : ℝ) + 1))]
  have hlim : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => (hlt n).le) hle, Eventually.of_forall fun n => (hlt n).le⟩

/-- Right-limit evaluation of a path `X` at `t` via rational approximations from above. -/
def valueAfter (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  limsup (fun n : ℕ => X (ratAfter n t)) atTop

/-- On a right-continuous path, `valueAfter X t = X t`. -/
theorem valueAfter_eq {X : ℝ → ℝ} {t : ℝ} (h : ContinuousWithinAt X (Set.Ici t) t) :
    valueAfter X t = X t :=
  (h.tendsto.comp (tendsto_ratAfter t)).limsup_eq

/-- Measurable Lindley backlog of a cumulative pause/outage path `X` at time `t`,
definitionally matching `GenerativeWorld.backlogM`. -/
def backlogM (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨆ q : {q : ℚ // 0 ≤ q}, valueAfter X t - valueAfter X (t - (q : ℚ)) - (q : ℚ)

/-- Joint measurability of `backlogM`. -/
theorem measurable_backlogM : Measurable fun p : (ℝ → ℝ) × ℝ => backlogM p.1 p.2 := by
  have hva : Measurable fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2 := by
    refine Measurable.limsup fun n => ?_
    have h : Measurable fun p : (ℝ → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
      measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
    exact h.comp (measurable_fst.prodMk ((measurable_ratAfter n).comp measurable_snd))
  exact Measurable.iSup fun _ =>
    (hva.sub (hva.comp (measurable_fst.prodMk (measurable_snd.sub_const _)))).sub_const _

/-- Right-continuous expression for `backlogM` as a supremum over nonnegative rationals. -/
theorem backlogM_eq_iSup {X : ℝ → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (t : ℝ) :
    backlogM X t = ⨆ q : {q : ℚ // 0 ≤ q}, X t - X (t - (q : ℚ)) - (q : ℚ) := by
  unfold backlogM; simp only [valueAfter_eq (hright _)]

/-- On a monotone right-continuous path, `backlogM X t` equals any `GenerativeWorld.IsBacklog`. -/
theorem backlogM_eq {X : ℝ → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {t v : ℝ} (h : IsBacklog X t v) :
    backlogM X t = v := by
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  rw [backlogM_eq_iSup hright]
  refine IsLUB.ciSup_eq ⟨?_, ?_⟩
  · rintro x ⟨q, rfl⟩
    have hq : (0 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2
    exact h.1 ⟨t - (q : ℚ), by linarith, by ring⟩
  · intro y hy; refine h.2 ?_
    rintro x ⟨s, hs, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + ε by linarith)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.mpr hs).trans hq1.le
    linarith [hy ⟨⟨q, hq0⟩, rfl⟩, hmono (show t - (q : ℝ) ≤ s by linarith)]

/-- The measurable Lindley backlog of any right-continuous path is nonnegative. -/
theorem backlogM_nonneg {X : ℝ → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (t : ℝ) : 0 ≤ backlogM X t := by
  rw [backlogM_eq_iSup hright]
  by_cases hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} => X t - X (t - (q : ℚ)) - (q : ℚ))
  · simpa using le_ciSup hbdd ⟨0, le_rfl⟩
  · rw [Real.iSup_of_not_bddAbove hbdd]

/-- Tameness of a cumulative pause/outage path `X`: backward drift before time `0` is bounded. -/
def Tame (X : ℝ → ℝ) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, X 0 - X (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)

/-- A compound-Poisson episode process `X : Ω → ℝ → ℝ` with arrival rate `rate ≥ 0`
and jump-length law `μ` under probability measure `P`. -/
structure EpisodeProcess {Ω : Type*} [MeasurableSpace Ω] (rate : ℝ) (μ : Measure ℝ)
    (X : Ω → ℝ → ℝ) (P : Measure Ω) : Prop where
  /-- `P` is a probability measure. -/
  prob : IsProbabilityMeasure P
  /-- Arrival rate is nonnegative. -/
  rate_nonneg : 0 ≤ rate
  /-- Paths start at zero at true time zero. -/
  zero : ∀ ω, X ω 0 = 0
  /-- Paths are nondecreasing. -/
  monotone : ∀ ω, Monotone (X ω)
  /-- Paths are right-continuous at every time. -/
  rightContinuous : ∀ ω t, ContinuousWithinAt (X ω) (Set.Ici t) t
  /-- Increments over disjoint time intervals are independent. -/
  increments : HasIndepIncrements (fun t ω => X ω t) P
  /-- Forward increments `X ω t - X ω s` (`s ≤ t`) have compound-Poisson law `pauseLaw`. -/
  law : ∀ s t, s ≤ t →
    HasLaw (fun ω => X ω t - X ω s) (pauseLaw (Real.toNNReal (rate * (t - s))) μ) P

/-- Every coordinate `X · t` of an `EpisodeProcess` is a.e.-measurable. -/
theorem EpisodeProcess.aemeasurable_eval {Ω : Type*} [MeasurableSpace Ω]
    {rate : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ} {P : Measure Ω}
    (hX : EpisodeProcess rate μ X P) (t : ℝ) : AEMeasurable (fun ω => X ω t) P := by
  rcases le_total 0 t with ht | ht
  · have h := (hX.law 0 t ht).aemeasurable
    rwa [show (fun ω => X ω t - X ω 0) = fun ω => X ω t from
      funext fun ω => by rw [hX.zero ω, sub_zero]] at h
  · have h := (hX.law t 0 ht).aemeasurable.neg
    rwa [show (-fun ω => X ω 0 - X ω t) = fun ω => X ω t from
      funext fun ω => by simp [hX.zero ω]] at h

/-- `PauseProcess.pausedPath` forms an `EpisodeProcess` under `cellsLaw`. -/
theorem EpisodeProcess.of_pausedPath (rate : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iic 0) = 0) :
    EpisodeProcess (rate : ℝ) μ GenerativeWorld.pausedPath (GenerativeWorld.cellsLaw rate μ) :=
  ⟨inferInstance, rate.coe_nonneg, GenerativeWorld.pausedPath_zero,
    GenerativeWorld.pausedPath_monotone, GenerativeWorld.pausedPath_rightContinuous,
    GenerativeWorld.hasIndepIncrements_pausedPath rate μ hμ,
    fun _ _ hst => GenerativeWorld.hasLaw_pausedPath_sub rate μ hμ hst⟩

/-- Any directed link pause process in `GenerativeWorld.Prior` is an `EpisodeProcess`. -/
theorem EpisodeProcess.of_linkPaused {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : GenerativeWorld H R} {f : GenerativeWorld.Member H R} {P : Measure Ω}
    {D : Ω → GenerativeWorld.Draw H R} (hP : m.Prior f P D) (i j : H) :
    EpisodeProcess (f.linkPauseRate i j) (f.linkPauseLength i j)
      (fun ω => (D ω).linkPaused i j) P :=
  ⟨hP.prob, f.linkPauseRate_nonneg i j, fun ω => hP.linkPaused_zero ω i j,
    fun ω => hP.linkPaused_monotone ω i j, fun ω => hP.linkPaused_rightContinuous ω i j,
    hP.linkPaused_increments i j, hP.linkPaused_law i j⟩

/-- Any host pause process in `GenerativeWorld.Prior` is an `EpisodeProcess`. -/
theorem EpisodeProcess.of_hostPaused {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : GenerativeWorld H R} {f : GenerativeWorld.Member H R} {P : Measure Ω}
    {D : Ω → GenerativeWorld.Draw H R} (hP : m.Prior f P D) (h : H) :
    EpisodeProcess (f.hostPauseRate h) (f.hostPauseLength h) (fun ω => (D ω).hostPaused h) P :=
  ⟨hP.prob, f.hostPauseRate_nonneg h, fun ω => hP.hostPaused_zero ω h,
    fun ω => hP.hostPaused_monotone ω h, fun ω => hP.hostPaused_rightContinuous ω h,
    hP.hostPaused_increments h, hP.hostPaused_law h⟩

end BacklogAndProcess

/-! ## Section 2 — General continuous sub-exponential laws and cluster-burst MGFs -/

section SubExpLaws

variable {μ ν : Measure ℝ} {θ M : ℝ}

/-- A probability law `μ` on `ℝ` supported on `[0, ∞)` satisfies a sub-exponential
moment generating function (MGF) bound `(θ, M)` when `0 < θ`, `exp (θ * x)` is
`μ`-integrable, and `∫ x, exp (θ * x) ∂μ ≤ M`. -/
structure SubExpLaw (μ : Measure ℝ) (θ M : ℝ) : Prop where
  /-- `μ` is a probability measure. -/
  prob : IsProbabilityMeasure μ
  /-- `μ` assigns zero mass to negative lengths. -/
  nonneg : μ (Set.Iio 0) = 0
  /-- Exponential tilt parameter is strictly positive. -/
  θ_pos : 0 < θ
  /-- `exp (θ * x)` is `μ`-integrable. -/
  integrable : Integrable (fun x : ℝ => Real.exp (θ * x)) μ
  /-- MGF upper bound at `θ`. -/
  mgf_le : ∫ x, Real.exp (θ * x) ∂μ ≤ M

/-- Every `SubExpLaw` satisfies `1 ≤ M`. -/
theorem SubExpLaw.one_le_M (h : SubExpLaw μ θ M) : 1 ≤ M := by
  have : IsProbabilityMeasure μ := h.prob
  have hae : ∀ᵐ x ∂μ, (1 : ℝ) ≤ Real.exp (θ * x) := by
    have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using h.nonneg
    filter_upwards [hnn] with x hx using Real.one_le_exp (mul_nonneg h.θ_pos.le hx)
  exact ((by simp : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂μ).trans_le
    (integral_mono_ae (integrable_const 1) h.integrable hae)).trans h.mgf_le

/-- `SubExpLaw` expressed via the Lebesgue integral `∫⁻`. -/
theorem SubExpLaw.lintegral_exp_le (h : SubExpLaw μ θ M) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂μ ≤ ENNReal.ofReal M := by
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h.mgf_le

/-- Construct `SubExpLaw` directly from a Lebesgue integral (`∫⁻`) MGF bound. -/
theorem SubExpLaw.of_lintegral_le [IsProbabilityMeasure μ]
    (hnn : μ (Set.Iio 0) = 0) (hθ : 0 < θ)
    (hlin : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂μ ≤ ENNReal.ofReal M) :
    SubExpLaw μ θ M := by
  have hint : Integrable (fun x : ℝ => Real.exp (θ * x)) μ :=
    ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top⟩
  have hM0 : 0 ≤ M := by
    have h0 : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using hnn
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M :=
      ((by simp : (1 : ℝ≥0∞) = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ).trans_le (lintegral_mono_ae
        (g := fun x => ENNReal.ofReal (Real.exp (θ * x))) (by
          filter_upwards [h0] with x hx
          simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hθ.le hx))))).trans
        hlin
    by_contra hneg
    rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hneg)] at h1; exact not_le_of_gt zero_lt_one h1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hlin
  exact ⟨inferInstance, hnn, hθ, hint, (ENNReal.ofReal_le_ofReal_iff hM0).mp hlin⟩

/-- Monotonicity of `SubExpLaw` in `M`. -/
theorem SubExpLaw.mono_M {M' : ℝ} (h : SubExpLaw μ θ M) (hMM : M ≤ M') : SubExpLaw μ θ M' :=
  ⟨h.prob, h.nonneg, h.θ_pos, h.integrable, h.mgf_le.trans hMM⟩

/-- Monotonicity of `SubExpLaw` toward smaller positive tilt parameters `0 < θ' ≤ θ`. -/
theorem SubExpLaw.mono_theta {θ' : ℝ} (h : SubExpLaw μ θ M) (hθ' : 0 < θ') (hle : θ' ≤ θ) :
    SubExpLaw μ θ' M := by
  have : IsProbabilityMeasure μ := h.prob
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using h.nonneg
  refine SubExpLaw.of_lintegral_le h.nonneg hθ' ((lintegral_mono_ae ?_).trans h.lintegral_exp_le)
  filter_upwards [hnn] with x hx using
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hx))

/-- Any Dirac mass at `ℓ ≥ 0` satisfies `SubExpLaw` for every `θ > 0` with `M = exp (θ * ℓ)`. -/
theorem dirac_subExp {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hθ : 0 < θ) :
    SubExpLaw (Measure.dirac ℓ) θ (Real.exp (θ * ℓ)) :=
  SubExpLaw.of_lintegral_le
    (by rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [not_lt.mpr hℓ])
    hθ (by rw [lintegral_dirac' ℓ (by fun_prop)])

/-- Any probability law supported on `[0, b]` satisfies `SubExpLaw` with `M = exp (θ * b)`. -/
theorem bounded_subExp [IsProbabilityMeasure μ] (hnn : μ (Set.Iio 0) = 0)
    {b : ℝ} (hb : μ (Set.Ioi b) = 0) (hθ : 0 < θ) :
    SubExpLaw μ θ (Real.exp (θ * b)) := by
  have hle : ∀ᵐ x ∂μ, x ≤ b := by rw [ae_iff]; simpa [Set.Ioi] using hb
  refine SubExpLaw.of_lintegral_le hnn hθ ((lintegral_mono_ae ?_).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one]))
  filter_upwards [hle] with x hx using
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hθ.le))

/-- Every continuous `Gamma(a, r)` distribution (`a > 0`, rate `r > 0`) satisfies `SubExpLaw`
for every `0 < θ < r` with exact closed-form MGF `(r / (r - θ)) ^ a`. -/
theorem gammaMeasure_subExp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hθ : 0 < θ) (hθr : θ < r) :
    SubExpLaw (gammaMeasure a r) θ ((r / (r - θ)) ^ a) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hrt : 0 < r - θ := sub_pos.mpr hθr
  refine SubExpLaw.of_lintegral_le
    (by
      rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
      exact lintegral_gammaPDF_of_nonpos le_rfl)
    hθ ?_
  have hm1 : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hm2 : Measurable (gammaPDF a (r - θ)) := (measurable_gammaPDFReal a (r - θ)).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm1 (by fun_prop)]
  have hpt : ∀ x : ℝ, (gammaPDF a r * fun y => ENNReal.ofReal (Real.exp (θ * y))) x
      = ENNReal.ofReal ((r / (r - θ)) ^ a) * gammaPDF a (r - θ) x := fun x => by
    simp only [Pi.mul_apply]
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Real.div_rpow hr.le hrt.le, mul_assoc _ (Real.exp (-(r * x))), ← Real.exp_add,
        show -(r * x) + θ * x = -((r - θ) * x) by ring]
      field_simp [(Real.rpow_pos_of_pos hrt a).ne']
    · have hlt := lt_of_not_ge hx
      rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp_rw [hpt]; rw [lintegral_const_mul _ hm2, lintegral_gammaPDF_eq_one ha hrt, mul_one]

/-- Every continuous exponential distribution `Exp(r)` (`r > 0`) satisfies `SubExpLaw`
for every `0 < θ < r` with exact MGF `r / (r - θ)`. -/
theorem expMeasure_subExp {r : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hθr : θ < r) :
    SubExpLaw (expMeasure r) θ (r / (r - θ)) := by
  simpa [expMeasure, Real.rpow_one] using gammaMeasure_subExp zero_lt_one hr hθ hθr

/-- Any probability law given by a density `f` on `[0, ∞)` with tilted integral at most `M`
satisfies `SubExpLaw`. -/
theorem density_subExp {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_neg : ∀ x < 0, f x = 0) (hf_prob : ∫⁻ x, ENNReal.ofReal (f x) = 1) (hθ : 0 < θ)
    (hbound : ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (θ * x) * f x) ≤ ENNReal.ofReal M) :
    SubExpLaw (volume.withDensity fun x => ENNReal.ofReal (f x)) θ M := by
  have : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf_prob]⟩
  refine SubExpLaw.of_lintegral_le (by
    rw [withDensity_apply _ measurableSet_Iio,
      setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0) fun x hx => by simp [hf_neg x hx]]
    simp) hθ ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hf_meas.ennreal_ofReal (by fun_prop)]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0 : ℝ))), Set.compl_Ici,
    setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0) fun x hx => by simp [hf_neg x hx],
    lintegral_zero, add_zero]
  refine (lintegral_mono_ae (ae_of_all _ fun x => ?_)).trans hbound
  by_cases hfx : 0 ≤ f x
  · rw [← ENNReal.ofReal_mul hfx, mul_comm]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hfx), zero_mul]; exact zero_le

/-- Elementary sub-exponential domination for Weibull tails (`α ≥ 1`, scale `s > 0`):
`θ * x - (x / s) ^ α ≤ -((1 / s - θ) * x) + 1` for every `x ≥ 0`. -/
theorem weibull_exp_le_of_shape_ge_one {α s x : ℝ} (hα : 1 ≤ α) (hs : 0 < s) (hx : 0 ≤ x) :
    θ * x - (x / s) ^ α ≤ -((1 / s - θ) * x) + 1 := by
  have hpow : x / s - 1 ≤ (x / s) ^ α := by
    rcases le_total (x / s) 1 with hle1 | hge1
    · linarith [Real.rpow_nonneg (div_nonneg hx hs.le) α]
    · have h1 := Real.rpow_le_rpow_of_exponent_le hge1 hα; rw [Real.rpow_one] at h1; linarith
  linarith [show 1 / s * x = x / s by ring]

/-- Probability density of the continuous Weibull distribution (`α > 0`, scale `s > 0`). -/
def weibullPDFReal (α s x : ℝ) : ℝ :=
  if 0 < x then (α / s) * (x / s) ^ (α - 1) * Real.exp (-((x / s) ^ α)) else 0

/-- Continuous Weibull probability measure with shape `α` and scale `s`. -/
def weibullMeasure (α s : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (weibullPDFReal α s x)

/-- Every continuous `Weibull(α, s)` distribution (`α ≥ 1`, `s > 0`) satisfies `SubExpLaw`
for every `0 < θ < 1 / s` with closed-form MGF bound `exp 1 * Gamma (α + 1) / (1 - s * θ) ^ α`. -/
theorem weibullMeasure_subExp {α s : ℝ} (hα : 1 ≤ α) (hs : 0 < s) (hθ : 0 < θ) (hθs : s * θ < 1) :
    SubExpLaw (weibullMeasure α s) θ (Real.exp 1 * Real.Gamma (α + 1) / (1 - s * θ) ^ α) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have h1st : 0 < 1 - s * θ := sub_pos.mpr hθs
  set r : ℝ := 1 / s - θ
  have hr : 0 < r := by
    rw [show r = (1 - s * θ) / s by dsimp [r]; field_simp [hs.ne']]; positivity
  have hf_meas : Measurable (weibullPDFReal α s) :=
    Measurable.ite measurableSet_Ioi
      ((((measurable_id.div_const s).pow_const (α - 1)).const_mul (α / s)).mul
        (((measurable_id.div_const s).pow_const α).neg.exp)) measurable_const
  have hf_prob : ∫⁻ x, ENNReal.ofReal (weibullPDFReal α s x) = 1 := by
    let F : ℝ → ℝ := fun x => -Real.exp (-((x / s) ^ α))
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (weibullPDFReal α s x) x := fun x hx => by
      have hx0 : 0 < x := hx
      exact (((hasDerivAt_id x).div_const s).rpow_const (p := α)
        (Or.inl (div_pos hx0 hs).ne')).neg.exp.neg.congr_deriv
        (by simp only [weibullPDFReal, ite_eq_left hx0, Pi.neg_apply, id_eq]; ring)
    have hcont : ContinuousWithinAt F (Set.Ici (0 : ℝ)) 0 :=
      ((Real.continuous_exp.comp (((continuous_id.div_const s).rpow_const
        fun _ => Or.inr hα0.le).neg)).neg).continuousWithinAt
    have hlimT : Tendsto F atTop (𝓝 0) := by
      simpa [F] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_rpow_atTop hα0).comp (Filter.Tendsto.atTop_div_const hs tendsto_id))).neg
    have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ weibullPDFReal α s x := fun x hx => by
      have hx0 : 0 < x := hx; unfold weibullPDFReal; rw [ite_eq_left hx0]; positivity
    rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), Set.compl_Ioi,
      setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)
        fun x hx => by simp [weibullPDFReal, not_lt.mpr hx], lintegral_zero, add_zero,
      ← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlimT)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)),
      integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlimT]
    simp [F, Real.zero_rpow hα0.ne']
  refine density_subExp hf_meas (fun x hx => by simp [weibullPDFReal, not_lt.mpr hx.le])
    hf_prob hθ ?_
  set C : ℝ := Real.exp 1 * Real.Gamma (α + 1) / (1 - s * θ) ^ α
  have hpt : ∀ x ∈ Set.Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (θ * x) * weibullPDFReal α s x)
        ≤ ENNReal.ofReal C * gammaPDF α r x := fun x hx => by
    by_cases hpos : 0 < x
    · rw [gammaPDF_of_nonneg hx, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [weibullPDFReal, ite_eq_left hpos]
      have hexp : Real.exp (θ * x) * Real.exp (-((x / s) ^ α))
          ≤ Real.exp (-(r * x)) * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          dsimp only [r]; linarith [weibull_exp_le_of_shape_ge_one (θ := θ) hα hs hpos.le])
      have hsr : s ^ α * r ^ α = (1 - s * θ) ^ α := by
        rw [← Real.mul_rpow hs.le hr.le, show s * r = 1 - s * θ by dsimp [r]; field_simp [hs.ne']]
      have hsp : s * s ^ (α - 1) = s ^ α := by
        rw [← Real.rpow_one_add' hs.le (by linarith : (1 : ℝ) + (α - 1) ≠ 0), add_sub_cancel]
      refine ((show Real.exp (θ * x) * ((α / s) * (x / s) ^ (α - 1) * Real.exp (-((x / s) ^ α)))
          = (α / s) * (x / s) ^ (α - 1) * (Real.exp (θ * x) * Real.exp (-((x / s) ^ α))) by ring)
        ▸ mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq ?_
      rw [Real.div_rpow hpos.le hs.le]; dsimp only [C]
      rw [Real.Gamma_add_one hα0.ne', ← hsr]
      field_simp [hs.ne', (Real.Gamma_pos_of_pos hα0).ne', (Real.rpow_pos_of_pos hr α).ne',
        (Real.rpow_pos_of_pos hs α).ne', (Real.rpow_pos_of_pos hs (α - 1)).ne']
      exact hsp.symm
    · simp [weibullPDFReal, hpos]
  have hm_gam : Measurable (gammaPDF α r) := (measurable_gammaPDFReal α r).ennreal_ofReal
  exact ((setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ hpt)).trans
    (setLIntegral_le_lintegral _ _)).trans_eq
    (by rw [lintegral_const_mul _ hm_gam, lintegral_gammaPDF_eq_one hα0 hr, mul_one])

/-- Any finite convex mixture of `SubExpLaw`s with tilt `θ` satisfies `SubExpLaw`
with MGF bound `∑ i ∈ s, w i * M i`. -/
theorem convexMixture_subExp {ι : Type*} (s : Finset ι) (w : ι → ℝ) (μs : ι → Measure ℝ)
    (Ms : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : ∀ i ∈ s, SubExpLaw (μs i) θ (Ms i)) (hθ : 0 < θ) :
    SubExpLaw (Measure.sum fun i : s => ENNReal.ofReal (w i) • μs i) θ (∑ i ∈ s, w i * Ms i) := by
  have : IsProbabilityMeasure (Measure.sum fun i : s => ENNReal.ofReal (w i) • μs i) := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul]
    simp_rw [fun i : s => (hμ i i.2).prob.measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i.1 i.2),
      Finset.sum_coe_sort s w, hw1, ENNReal.ofReal_one]⟩
  refine SubExpLaw.of_lintegral_le (by
    rw [Measure.sum_apply _ measurableSet_Iio, tsum_fintype]
    exact Finset.sum_eq_zero fun i _ => by simp [(hμ i i.2).nonneg]) hθ ?_
  rw [lintegral_sum_measure, tsum_fintype]
  exact (Finset.sum_le_sum (g := fun i : s => ENNReal.ofReal (w i * Ms i)) fun i _ => by
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (hw0 i i.2)]
    gcongr; exact (hμ i i.2).lintegral_exp_le).trans_eq (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (hw0 i.1 i.2) (zero_le_one.trans (hμ i.1 i.2).one_le_M),
      Finset.sum_coe_sort s fun i => w i * Ms i])

/-! ### Convolution, compound-Poisson, and random-cluster burst MGF closures -/

/-- `sumLaw μ n` assigns zero mass to negative numbers when `μ` does. -/
theorem sumLaw_Iio_zero [IsProbabilityMeasure μ] (hnn : μ (Set.Iio 0) = 0) (n : ℕ) :
    sumLaw μ n (Set.Iio 0) = 0 := by
  induction n with
  | zero => simp [sumLaw, Measure.dirac_apply' _ measurableSet_Iio]
  | succ n ih =>
    rw [sumLaw, Measure.conv, Measure.map_apply measurable_add measurableSet_Iio]
    have hsub : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iio (0 : ℝ)
        ⊆ (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0) := fun ⟨x, y⟩ hxy => by
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_prod, Set.mem_univ,
        and_true, true_and] at hxy ⊢
      exact if hx : x < 0 then Or.inl hx else Or.inr (by linarith)
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by simp [Measure.prod_prod, ih, hnn]))) zero_le

/-- For `n ≥ 1`, `sumLaw μ n` assigns zero mass to `(-∞, 0]` when `μ` does. -/
theorem sumLaw_Iic_zero [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    {n : ℕ} (hn : 1 ≤ n) : sumLaw μ n (Set.Iic 0) = 0 := by
  have hnn : μ (Set.Iio 0) = 0 :=
    le_antisymm ((measure_mono Set.Iio_subset_Iic_self).trans_eq hpos) zero_le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sumLaw, Measure.conv, Measure.map_apply measurable_add measurableSet_Iic]
  have hsub : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic (0 : ℝ)
      ⊆ (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic 0) := fun ⟨x, y⟩ hxy => by
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_prod, Set.mem_Iio,
      Set.mem_univ, and_true, true_and] at hxy ⊢
    exact if hx : x < 0 then Or.inl hx else Or.inr (by linarith)
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by simp [Measure.prod_prod, sumLaw_Iio_zero hnn m, hpos]))) zero_le

/-- Multiplicativity of the exponential Lebesgue integral under additive convolution. -/
theorem lintegral_exp_conv [SFinite μ] [SFinite ν] (θ : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂(μ ∗ ν)
      = (∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂μ)
        * (∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂ν) := by
  rw [Measure.lintegral_conv (by fun_prop)]
  simp_rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    lintegral_const_mul _ (by fun_prop : Measurable fun y => ENNReal.ofReal (Real.exp (θ * y)))]
  exact lintegral_mul_const _ (by fun_prop)

/-- Exponential MGF bound for the `n`-fold independent sum `sumLaw μ n`. -/
theorem sumLaw_lintegral_exp_le (hμ : SubExpLaw μ θ M) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(sumLaw μ n) ≤ ENNReal.ofReal (M ^ n) := by
  have : IsProbabilityMeasure μ := hμ.prob
  have hM0 : 0 ≤ M := zero_le_one.trans hμ.one_le_M
  induction n with
  | zero => rw [sumLaw, pow_zero, lintegral_dirac' (0 : ℝ) (by fun_prop)]; simp
  | succ n ih =>
    rw [sumLaw, lintegral_exp_conv, pow_succ, ENNReal.ofReal_mul (pow_nonneg hM0 n)]
    exact mul_le_mul' ih hμ.lintegral_exp_le

/-- Closure of `SubExpLaw` under `n`-fold independent convolution `sumLaw μ n`. -/
theorem sumLaw_subExp (hμ : SubExpLaw μ θ M) (n : ℕ) : SubExpLaw (sumLaw μ n) θ (M ^ n) := by
  have : IsProbabilityMeasure μ := hμ.prob
  exact SubExpLaw.of_lintegral_le (sumLaw_Iio_zero hμ.nonneg n) hμ.θ_pos
    (sumLaw_lintegral_exp_le hμ n)

/-- Compound-Poisson exponential MGF upper bound: for `SubExpLaw μ θ M`,
`∫⁻ x, ofReal (exp (θ * x)) ∂(pauseLaw count μ) ≤ ofReal (exp (count * (M - 1)))`. -/
theorem pauseLaw_lintegral_exp_le (count : ℝ≥0) (hμ : SubExpLaw μ θ M) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(pauseLaw count μ)
      ≤ ENNReal.ofReal (Real.exp ((count : ℝ) * (M - 1))) := by
  have : IsProbabilityMeasure μ := hμ.prob
  have hM0 : 0 ≤ M := zero_le_one.trans hμ.one_le_M
  rw [pauseLaw, lintegral_sum_measure]
  have hsum : HasSum
      (fun n : ℕ => Real.exp (-(count : ℝ)) * (((count : ℝ) * M) ^ n / (n.factorial : ℝ)))
      (Real.exp ((count : ℝ) * (M - 1))) := by
    have h1 := (NormedSpace.expSeries_div_hasSum_exp ((count : ℝ) * M)).mul_left
      (Real.exp (-(count : ℝ)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,
      show -(count : ℝ) + (count : ℝ) * M = (count : ℝ) * (M - 1) by ring] at h1
    exact h1
  refine (tsum_le_tsum fun n => ?_).trans_eq (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq])
  rw [lintegral_smul_measure, smul_eq_mul, poissonMeasure_singleton]
  refine (mul_le_mul_right (sumLaw_lintegral_exp_le hμ n) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_pow]; ring

/-- Closure of `SubExpLaw` under `pauseLaw count μ`. -/
theorem pauseLaw_subExp (count : ℝ≥0) (hμ : SubExpLaw μ θ M) :
    SubExpLaw (pauseLaw count μ) θ (Real.exp ((count : ℝ) * (M - 1))) := by
  have : IsProbabilityMeasure μ := hμ.prob
  exact SubExpLaw.of_lintegral_le (by
    rw [pauseLaw, Measure.sum_apply _ measurableSet_Iio]
    exact tsum_eq_zero_iff.mpr fun n => by simp [sumLaw_Iio_zero hμ.nonneg n])
    hμ.θ_pos (pauseLaw_lintegral_exp_le count hμ)

/-- Random-cluster burst law: sum of `N` independent pauses/outages each having law `μ`,
where the random cluster size `N : ℕ` has probability law `ν_N`. -/
def clusteredBurstLaw (ν_N : Measure ℕ) (μ : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ => ν_N {n} • sumLaw μ n

/-- Shifted geometric cluster-size distribution on `{1, 2, ...}` with termination probability
`p ∈ (0, 1]`: `P(N = n + 1) = p * (1 - p) ^ n` (mean cluster size `1 / p`). -/
def geomClusterLaw (p : ℝ) : Measure ℕ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (p * (1 - p) ^ n) • Measure.dirac (n + 1)

/-- Point mass of `geomClusterLaw p` at `0` is zero. -/
theorem geomClusterLaw_zero (p : ℝ) : geomClusterLaw p {0} = 0 := by
  rw [geomClusterLaw, Measure.sum_apply _ (measurableSet_singleton 0)]
  exact tsum_eq_zero_iff.mpr fun _ => by simp [Measure.dirac_apply' _ (measurableSet_singleton 0)]

/-- Point mass of `geomClusterLaw p` at `n + 1` is `ofReal (p * (1 - p) ^ n)`. -/
theorem geomClusterLaw_singleton_succ (p : ℝ) (n : ℕ) :
    geomClusterLaw p {n + 1} = ENNReal.ofReal (p * (1 - p) ^ n) := by
  rw [geomClusterLaw, Measure.sum_apply _ (measurableSet_singleton (n + 1)), tsum_eq_single n]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton (n + 1))]
  · intro m hm; simp [Measure.dirac_apply' _ (measurableSet_singleton (n + 1)), hm]

/-- `geomClusterLaw p` is a probability measure on `ℕ` for every `p ∈ (0, 1]`. -/
theorem geomClusterLaw_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (geomClusterLaw p) := ⟨by
  rw [geomClusterLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hsum : HasSum (fun n : ℕ => p * (1 - p) ^ n) 1 := by
    have hg := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1) (by linarith)).mul_left p
    rwa [show p * (1 - (1 - p))⁻¹ = 1 by rw [sub_sub_cancel, mul_inv_cancel₀ hp0.ne']] at hg
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]⟩

/-- `clusteredBurstLaw ν_N μ` is a probability measure whenever `ν_N` and `μ` are. -/
theorem clusteredBurstLaw_prob (ν_N : Measure ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure ν_N] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (clusteredBurstLaw ν_N μ) := ⟨by
  rw [clusteredBurstLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← measure_iUnion (fun _ _ hij => Set.disjoint_singleton.mpr hij)
    (fun n => measurableSet_singleton n),
    show (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ from Set.iUnion_of_singleton ℕ, measure_univ]⟩

/-- If `ν_N {0} = 0` and `μ (Set.Iic 0) = 0`, then `clusteredBurstLaw ν_N μ` gives zero mass
to nonpositive lengths (directly admissible in `GenerativeWorld.Member`). -/
theorem clusteredBurstLaw_Iic_zero {ν_N : Measure ℕ} [IsProbabilityMeasure μ]
    (hν0 : ν_N {0} = 0) (hμpos : μ (Set.Iic 0) = 0) :
    clusteredBurstLaw ν_N μ (Set.Iic 0) = 0 := by
  rw [clusteredBurstLaw, Measure.sum_apply _ measurableSet_Iic]
  refine tsum_eq_zero_iff.mpr fun n => ?_
  cases n with | zero => simp [hν0] | succ m => simp [sumLaw_Iic_zero hμpos (Nat.succ_pos m)]

/-- General light-tailed cluster-burst MGF theorem: if `SubExpLaw μ θ M` and the cluster-size
law `ν_N` satisfies `∑' n, ν_N {n} * ofReal (M ^ n) ≤ ofReal M_cl`, then `clusteredBurstLaw ν_N μ`
satisfies `SubExpLaw` with parameters `(θ, M_cl)`. -/
theorem clusteredBurstLaw_subExp_of_pgf {ν_N : Measure ℕ} [IsProbabilityMeasure ν_N] {M_cl : ℝ}
    (hμ : SubExpLaw μ θ M)
    (hpgf : ∑' n : ℕ, ν_N {n} * ENNReal.ofReal (M ^ n) ≤ ENNReal.ofReal M_cl) :
    SubExpLaw (clusteredBurstLaw ν_N μ) θ M_cl := by
  have : IsProbabilityMeasure μ := hμ.prob
  have : IsProbabilityMeasure (clusteredBurstLaw ν_N μ) := clusteredBurstLaw_prob ν_N μ
  refine SubExpLaw.of_lintegral_le (by
    rw [clusteredBurstLaw, Measure.sum_apply _ measurableSet_Iio]
    exact tsum_eq_zero_iff.mpr fun n => by simp [sumLaw_Iio_zero hμ.nonneg n]) hμ.θ_pos ?_
  rw [clusteredBurstLaw, lintegral_sum_measure]
  exact (tsum_le_tsum fun n => by
    rw [lintegral_smul_measure, smul_eq_mul]; gcongr; exact sumLaw_lintegral_exp_le hμ n).trans hpgf

/-- **Compound-Poisson geometric cluster-burst MGF theorem (`clusteredBurstLaw_subExp`):**
a random cluster of `N ~ Geom(p)` (`p ∈ (0, 1]`, mean `1 / p`) i.i.d. pauses/outages each
satisfying `SubExpLaw μ θ M` with `(1 - p) * M < 1` satisfies `SubExpLaw` with explicit
closed-form MGF bound `p * M / (1 - (1 - p) * M)`. -/
theorem clusteredBurstLaw_subExp {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : SubExpLaw μ θ M) (hconv : (1 - p) * M < 1) :
    SubExpLaw (clusteredBurstLaw (geomClusterLaw p) μ) θ (p * M / (1 - (1 - p) * M)) := by
  have : IsProbabilityMeasure (geomClusterLaw p) := geomClusterLaw_prob hp0 hp1
  have hM0 : 0 ≤ M := zero_le_one.trans hμ.one_le_M
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hr0 : 0 ≤ (1 - p) * M := mul_nonneg h1p0 hM0
  refine clusteredBurstLaw_subExp_of_pgf hμ ?_
  have hsum : HasSum (fun n : ℕ => p * M * ((1 - p) * M) ^ n) (p * M / (1 - (1 - p) * M)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hconv).mul_left (p * M)
  have hnn : ∀ n : ℕ, 0 ≤ p * M * ((1 - p) * M) ^ n := fun n => by positivity
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', geomClusterLaw_zero, zero_mul, add_zero]
    simp_rw [fun n : ℕ => show geomClusterLaw p {n + 1} * ENNReal.ofReal (M ^ (n + 1))
        = ENNReal.ofReal (p * M * ((1 - p) * M) ^ n) by
      rw [geomClusterLaw_singleton_succ, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_pow, pow_succ]; ring]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hnn n]
    exact ENNReal.ofReal_le_ofReal (hsum.tsum_eq ▸
      hsum.summable.sum_le_tsum (Finset.range N) fun n _ => hnn n)

end SubExpLaws

/-! ## Section 3 — General continuous Lindley backlog and window-increment tail bounds -/

section QueueTailBounds

variable {Ω : Type*} [MeasurableSpace Ω] {rate θ M : ℝ} {μ : Measure ℝ}
  {X : Ω → ℝ → ℝ} {P : Measure Ω}

/-- **Chernoff tail bound for `pauseLaw` under arbitrary `SubExpLaw`.** -/
theorem pauseLaw_Ici_le_of_subExp (count : ℝ≥0) (hμ : SubExpLaw μ θ M) (B : ℝ) :
    pauseLaw count μ (Set.Ici B)
      ≤ ENNReal.ofReal (Real.exp ((count : ℝ) * (M - 1) - θ * B)) := by
  have hsub : Set.Ici B ⊆ {x | ENNReal.ofReal (Real.exp (θ * B))
      ≤ ENNReal.ofReal (Real.exp (θ * x))} := fun _ hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hμ.θ_pos.le))
  have hle : ENNReal.ofReal (Real.exp (θ * B)) * pauseLaw count μ (Set.Ici B)
      ≤ ENNReal.ofReal (Real.exp ((count : ℝ) * (M - 1))) :=
    (by gcongr : ENNReal.ofReal (Real.exp (θ * B)) * pauseLaw count μ (Set.Ici B) ≤ _).trans
      ((mul_meas_ge_le_lintegral₀ (by fun_prop) _).trans (pauseLaw_lintegral_exp_le count hμ))
  rw [show pauseLaw count μ (Set.Ici B) = (ENNReal.ofReal (Real.exp (θ * B)))⁻¹
      * (ENNReal.ofReal (Real.exp (θ * B)) * pauseLaw count μ (Set.Ici B)) by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top, one_mul]]
  exact (mul_le_mul_right hle _).trans_eq (by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le), ← Real.exp_neg,
      ← Real.exp_add]; congr 2; ring)

/-- **General continuous window-increment tail bound (`≤`).** -/
theorem measure_inc_ge_le_of_subExp (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (t : ℝ) {W : ℝ} (hW : 0 ≤ W) (B : ℝ) :
    P {ω | B ≤ X ω (t + W) - X ω t}
      ≤ ENNReal.ofReal (Real.exp (rate * W * (M - 1) - θ * B)) := by
  have hlaw := hX.law t (t + W) (by linarith)
  change P ((fun ω => X ω (t + W) - X ω t) ⁻¹' Set.Ici B) ≤ _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici, hlaw.map_eq]
  have hb := pauseLaw_Ici_le_of_subExp (Real.toNNReal (rate * (t + W - t))) hμ B
  rwa [show ((Real.toNNReal (rate * (t + W - t)) : ℝ≥0) : ℝ) = rate * W by
    rw [add_sub_cancel_left, Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hW)]] at hb

/-- **General continuous window-increment tail bound (`measure_inc_gt_le_of_subExp`):**
`P {ω | B < X ω (t + W) - X ω t} ≤ ofReal (exp (rate * W * (M - 1) - θ * B))`. -/
theorem measure_inc_gt_le_of_subExp (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (t : ℝ) {W : ℝ} (hW : 0 ≤ W) (B : ℝ) :
    P {ω | B < X ω (t + W) - X ω t}
      ≤ ENNReal.ofReal (Real.exp (rate * W * (M - 1) - θ * B)) :=
  (measure_mono fun _ h => le_of_lt (show B < _ from h)).trans
    (measure_inc_ge_le_of_subExp hX hμ t hW B)

/-- Under strict Cramér stability `rate * (M - 1) < θ`, every `EpisodeProcess` with
`SubExpLaw μ θ M` is almost surely tame (`Tame (X ω)`). -/
theorem ae_tame_of_subExp (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hstab : rate * (M - 1) < θ) : ∀ᵐ ω ∂P, Tame (X ω) := by
  let E : ℕ → Set Ω := fun n => {ω | (n : ℝ) < X ω 0 - X ω (-(n : ℝ))}
  have hsum : ∑' n : ℕ, P (E n) ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (Real.exp_pos _).le n)
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))]
    exact ENNReal.ofReal_ne_top) (tsum_le_tsum
      (g := fun n : ℕ => ENNReal.ofReal ((Real.exp (-(θ - rate * (M - 1)))) ^ n)) fun n => by
        have hinc := measure_inc_gt_le_of_subExp hX hμ (-(n : ℝ)) (Nat.cast_nonneg n) (n : ℝ)
        rw [neg_add_cancel] at hinc
        exact hinc.trans_eq (by congr 1; rw [← Real.exp_natCast_mul]; congr 1; ring))
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
    rw [ae_iff, show {ω | ¬ ω ∉ limsup E atTop} = limsup E atTop from Set.ext fun _ => not_not]
    exact measure_limsup_atTop_eq_zero hsum
  filter_upwards [hae] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists] at hω
  obtain ⟨N, hN⟩ := hω
  let C : ℝ := ∑ n ∈ Finset.range N, max (X ω 0 - X ω (-(n : ℝ)) - (n : ℝ)) 0
  refine ⟨⌈max C 0⌉₊, fun n => ?_⟩
  by_cases hn : n < N
  · exact ((le_max_left _ 0).trans (Finset.single_le_sum
      (f := fun k : ℕ => max (X ω 0 - X ω (-(k : ℝ)) - (k : ℝ)) 0)
      (fun _ _ => le_max_right _ 0) (Finset.mem_range.mpr hn))).trans
      ((le_max_left C 0).trans (Nat.le_ceil _))
  · exact (sub_nonpos.mpr (not_lt.mp (show ¬ (n : ℝ) < X ω 0 - X ω (-(n : ℝ)) from
      hN n (not_lt.mp hn)))).trans ((le_max_right C 0).trans (Nat.le_ceil _))

private theorem fin_filter_lt_succ {N k : ℕ} (hk : k < N) :
    Finset.univ.filter (fun j : Fin N => j.val < k + 1)
      = insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin N => j.val < k)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private def stopProd {N : ℕ} (a : ℝ≥0∞) : ℕ → (Fin N → ℝ≥0∞) → ℝ≥0∞
  | 0, _ => 1
  | k + 1, v => if h : k < N then
      if a < stopProd a k v then stopProd a k v else stopProd a k v * v ⟨k, h⟩
    else stopProd a k v

private theorem measurable_stopProd {N : ℕ} (a : ℝ≥0∞) (k : ℕ) :
    Measurable (stopProd (N := N) a k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    change Measurable fun v : Fin N → ℝ≥0∞ =>
      if h : k < N then if a < stopProd a k v then stopProd a k v else stopProd a k v * v ⟨k, h⟩
      else stopProd a k v
    split_ifs with h
    · exact Measurable.ite (measurableSet_lt measurable_const ih) ih
        (ih.mul (measurable_pi_apply (⟨k, h⟩ : Fin N)))
    · exact ih

private theorem stopProd_congr {N : ℕ} (a : ℝ≥0∞) (k : ℕ) {v w : Fin N → ℝ≥0∞}
    (hvw : ∀ j : Fin N, j.val < k → v j = w j) : stopProd a k v = stopProd a k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold stopProd; have hp := ih fun j hj => hvw j (Nat.lt_succ_of_lt hj)
    by_cases h : k < N
    · simp only [dite_eq_left h, hp, hvw ⟨k, h⟩ (Nat.lt_succ_self k)]
    · simp only [dite_eq_right h, hp]

/-- **Doob maximal inequality for products of independent nonnegative random variables:**
if `Y 0, ..., Y (N - 1) : Ω → ℝ≥0∞` are mutually independent a.e.-measurable random variables
with `∫⁻ ω, Y j ω ∂P ≤ 1` for every `j`, then for every threshold `a > 0` (`a ≠ ⊤`),
`P {ω | ∃ k ≤ N, a < ∏ j ∈ {j | j.val < k}, Y j ω} ≤ a⁻¹`. -/
theorem doob_max_prod_le [IsProbabilityMeasure P] {N : ℕ} {Y : Fin N → Ω → ℝ≥0∞}
    (hind : iIndepFun Y P) (hmeas : ∀ j : Fin N, AEMeasurable (Y j) P)
    (hmean : ∀ j : Fin N, ∫⁻ ω, Y j ω ∂P ≤ 1) {a : ℝ≥0∞} (ha0 : a ≠ 0) (haT : a ≠ ⊤) :
    P {ω | ∃ k : ℕ, ∃ _ : k ≤ N,
        a < ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), Y j ω} ≤ a⁻¹ := by
  let Z : ℕ → Ω → ℝ≥0∞ := fun k ω => ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), Y j ω
  have hY_pi : AEMeasurable (fun ω j => Y j ω) P := AEMeasurable.of_eval hmeas
  have hmean_stop : ∀ k : ℕ, k ≤ N → ∫⁻ ω, stopProd a k (fun j => Y j ω) ∂P ≤ 1 := by
    intro k; induction k with
    | zero => intro _; simp [stopProd]
    | succ k ih =>
      intro hkN; have hk : k < N := Nat.lt_of_succ_le hkN
      let W : Ω → ℝ≥0∞ := fun ω => stopProd a k (fun j => Y j ω)
      let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.val < k)
      have hST := hind.indepFun_finset₀ S ({⟨k, hk⟩} : Finset (Fin N))
        (by rw [Finset.disjoint_singleton_right]; simp [S]) hmeas
      let extS : (S → ℝ≥0∞) → (Fin N → ℝ≥0∞) := fun u j => if h : j ∈ S then u ⟨j, h⟩ else 0
      have hextS : Measurable extS := measurable_pi_iff.mpr fun j => by
        dsimp only [extS]; split_ifs with h
        · exact measurable_pi_apply _
        · exact measurable_const
      let φ : (S → ℝ≥0∞) → ℝ≥0∞ := fun u =>
        if a < stopProd a k (extS u) then 0 else stopProd a k (extS u)
      have hφ : Measurable φ :=
        Measurable.ite (measurableSet_lt measurable_const ((measurable_stopProd a k).comp hextS))
          measurable_const ((measurable_stopProd a k).comp hextS)
      have hind_step : IndepFun (fun ω => if a < W ω then 0 else W ω) (Y ⟨k, hk⟩) P := by
        have hcomp := hST.comp hφ (measurable_pi_apply ⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩)
        rwa [show (φ ∘ fun ω (j : S) => Y j ω) = fun ω => if a < W ω then 0 else W ω from
          funext fun ω => by
            simp only [Function.comp_apply, φ, W]
            rw [stopProd_congr (w := fun j => Y j ω) a k fun j hj => by
              have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩; simp [extS, hm]]]
          at hcomp
      have hW_aem : AEMeasurable W P := (measurable_stopProd a k).comp_aemeasurable hY_pi
      have hp1 : AEMeasurable (fun ω => if a < W ω then W ω else 0) P :=
        (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_id measurable_const).comp_aemeasurable hW_aem
      have hp2 : AEMeasurable (fun ω => if a < W ω then 0 else W ω) P :=
        (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_const measurable_id).comp_aemeasurable hW_aem
      have hdec : ∀ ω, stopProd a (k + 1) (fun j => Y j ω)
          = (if a < W ω then W ω else 0) + (if a < W ω then 0 else W ω) * Y ⟨k, hk⟩ ω := fun ω => by
        simp only [stopProd, dite_eq_left hk, W]; split_ifs <;> simp
      have hpm : ∫⁻ ω, (if a < W ω then 0 else W ω) * Y ⟨k, hk⟩ ω ∂P
          = (∫⁻ ω, (if a < W ω then 0 else W ω) ∂P) * (∫⁻ ω, Y ⟨k, hk⟩ ω ∂P) := by
        simpa [Pi.mul_apply] using
          lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' hp2 (hmeas ⟨k, hk⟩) hind_step
      calc ∫⁻ ω, stopProd a (k + 1) (fun j => Y j ω) ∂P
          = (∫⁻ ω, (if a < W ω then W ω else 0) ∂P)
            + (∫⁻ ω, (if a < W ω then 0 else W ω) ∂P) * (∫⁻ ω, Y ⟨k, hk⟩ ω ∂P) := by
            simp_rw [hdec]; rw [lintegral_add_left' hp1, hpm]
        _ ≤ (∫⁻ ω, (if a < W ω then W ω else 0) ∂P)
            + (∫⁻ ω, (if a < W ω then 0 else W ω) ∂P) * 1 := by gcongr; exact hmean ⟨k, hk⟩
        _ = ∫⁻ ω, W ω ∂P := by
            rw [mul_one, ← lintegral_add_left' hp1]
            exact lintegral_congr fun ω => by split_ifs <;> simp
        _ ≤ 1 := ih (Nat.le_of_succ_le hkN)
  have hsub : {ω | ∃ k : ℕ, ∃ _ : k ≤ N, a < Z k ω}
      ⊆ {ω | a ≤ stopProd a N (fun j => Y j ω)} := by
    rintro ω ⟨k, hkN, hgt⟩
    classical
    have hex : ∃ m, a < Z m ω := ⟨k, hgt⟩
    let k₀ := Nat.find hex
    have hk₀_gt : a < Z k₀ ω := Nat.find_spec hex
    have hk₀_le : k₀ ≤ N := (Nat.find_min' hex hgt).trans hkN
    have heq_lt : ∀ m ≤ k₀, stopProd a m (fun j => Y j ω) = Z m ω := by
      intro m; induction m with
      | zero => intro _; simp [stopProd, Z]
      | succ m ih =>
        intro hm; have hm' : m < k₀ := Nat.lt_of_succ_le hm
        have hnotgt : ¬ a < stopProd a m (fun j => Y j ω) := by
          rw [ih hm'.le]; exact Nat.find_min hex hm'
        have hmN : m < N := lt_of_lt_of_le hm' hk₀_le
        rw [stopProd, dite_eq_left hmN, ite_eq_right hnotgt, ih hm'.le]
        dsimp only [Z]; rw [fin_filter_lt_succ hmN, Finset.prod_insert (by simp), mul_comm]
    have hgt0 : a < stopProd a k₀ (fun j => Y j ω) := by rwa [heq_lt k₀ le_rfl]
    have hstay : ∀ d, stopProd a (k₀ + d) (fun j => Y j ω) = stopProd a k₀ (fun j => Y j ω) := by
      intro d; induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, stopProd]; split_ifs with hk hgt'
        · exact ih
        · exact absurd (by rwa [ih]) hgt'
        · exact ih
    have hN : stopProd a N (fun j => Y j ω) = stopProd a k₀ (fun j => Y j ω) := by
      simpa [Nat.add_sub_of_le hk₀_le] using hstay (N - k₀)
    show a ≤ stopProd a N (fun j => Y j ω); rw [hN]; exact hgt0.le
  have hle1 : a * P {ω | ∃ k : ℕ, ∃ _ : k ≤ N, a < Z k ω} ≤ 1 :=
    (mul_le_mul_right (measure_mono hsub) a).trans
      ((mul_meas_ge_le_lintegral₀ ((measurable_stopProd a N).comp_aemeasurable hY_pi) a).trans
        (hmean_stop N le_rfl))
  rw [show P {ω | ∃ k : ℕ, ∃ _ : k ≤ N, a < Z k ω}
      = a⁻¹ * (a * P {ω | ∃ k : ℕ, ∃ _ : k ≤ N, a < Z k ω}) by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 haT, one_mul]]
  exact (mul_le_mul_right hle1 a⁻¹).trans_eq (mul_one _)

/-- **General continuous Lindley backlog Cramér–Lundberg tail bound
(`measure_backlogM_gt_le_of_subExp`):**
for ANY compound-Poisson episode process `X` with `SubExpLaw μ θ M` and Cramér stability
`rate * (M - 1) ≤ θ`, and for every `t : ℝ` and `B ≥ 0`,
`P {ω | B < backlogM (X ω) t} ≤ ENNReal.ofReal (Real.exp (-θ * B))`. -/
theorem measure_backlogM_gt_le_of_subExp (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) ≤ θ) (t : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | B < backlogM (X ω) t} ≤ ENNReal.ofReal (Real.exp (-θ * B)) := by
  have : IsProbabilityMeasure P := hX.prob
  have hfin : ∀ F : Finset ℝ, (0 : ℝ) ∈ F → (∀ u ∈ F, 0 ≤ u) →
      P {ω | ∃ u ∈ F, B < X ω t - X ω (t - u) - u} ≤ ENNReal.ofReal (Real.exp (-θ * B)) := by
    intro F h0F hnnF
    set N : ℕ := F.card - 1
    have hcard : F.card = N + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0F⟩)).symm
    let emb : Fin (N + 1) ↪o ℝ := F.orderEmbOfFin hcard
    have hemb0 : emb 0 = 0 := by
      have h0r : (0 : ℝ) ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact h0F
      obtain ⟨i₀, hi₀⟩ := h0r
      linarith [emb.monotone (Fin.zero_le i₀), hnnF (emb 0) (Finset.orderEmbOfFin_mem F hcard 0)]
    let τ : Fin (N + 1) → ℝ := fun i => t - emb i.rev
    have hτ_mono : Monotone τ := fun i j hij => by
      dsimp only [τ]; linarith [emb.monotone (Fin.rev_le_rev.mpr hij)]
    let Δ : Fin N → Ω → ℝ := fun j ω =>
      (X ω (t - emb j.castSucc) - X ω (t - emb j.succ)) - (emb j.succ - emb j.castSucc)
    have hΔ_eq : ∀ j : Fin N, ∀ ω,
        Δ j ω = (X ω (τ j.rev.succ) - X ω (τ j.rev.castSucc))
          - (emb j.succ - emb j.castSucc) := fun j ω => by
      have h1 : j.rev.succ.rev = j.castSucc := by ext; simp; omega
      have h2 : j.rev.castSucc.rev = j.succ := by ext; simp; omega
      simp only [Δ, τ, h1, h2]
    let Y : Fin N → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (Real.exp (θ * Δ j ω))
    have hY_ind : iIndepFun Y P :=
      ((((hX.increments N τ hτ_mono).precomp Fin.rev_injective).comp
        (fun j x => x - (emb j.succ - emb j.castSucc))
        (fun _ => measurable_id.sub measurable_const)).congr fun j =>
          ae_of_all _ fun ω => (hΔ_eq j ω).symm).comp
        (fun _ x => ENNReal.ofReal (Real.exp (θ * x))) (fun _ => by fun_prop)
    have hY_meas : ∀ j : Fin N, AEMeasurable (Y j) P := fun j =>
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x))).comp_aemeasurable
        (((hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)).sub_const _)
    have hY_mean : ∀ j : Fin N, ∫⁻ ω, Y j ω ∂P ≤ 1 := fun j => by
      set h : ℝ := emb j.succ - emb j.castSucc
      have hh0 : 0 ≤ h := sub_nonneg.mpr (emb.monotone (Fin.castSucc_le_succ j))
      have hlaw := hX.law (t - emb j.succ) (t - emb j.castSucc) (by linarith)
      have hinc_aem : AEMeasurable
          (fun ω => ENNReal.ofReal (Real.exp (θ * (X ω (t - emb j.castSucc)
            - X ω (t - emb j.succ))))) P :=
        (by fun_prop : Measurable fun x : ℝ =>
          ENNReal.ofReal (Real.exp (θ * x))).comp_aemeasurable hlaw.aemeasurable
      simp_rw [fun ω => show Y j ω = ENNReal.ofReal (Real.exp (-(θ * h)))
          * ENNReal.ofReal (Real.exp (θ * (X ω (t - emb j.castSucc) - X ω (t - emb j.succ)))) by
        dsimp only [Y, Δ, h]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring]
      rw [lintegral_const_mul'' _ hinc_aem,
        show ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (X ω (t - emb j.castSucc)
              - X ω (t - emb j.succ)))) ∂P
            = ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x))
                ∂(pauseLaw (Real.toNNReal (rate * h)) μ) by
          rw [show h = (t - emb j.castSucc) - (t - emb j.succ) by ring, ← hlaw.map_eq,
            lintegral_map' (by fun_prop) hlaw.aemeasurable]]
      have hbound := pauseLaw_lintegral_exp_le (Real.toNNReal (rate * h)) hμ
      rw [Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hh0)] at hbound
      exact ((mul_le_mul_right hbound _).trans_eq (by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring)).trans
        ((ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hh0 (sub_nonpos.mpr hstab)))).trans_eq ENNReal.ofReal_one)
    have hprod : ∀ (k : ℕ) (hk : k ≤ N) (ω : Ω),
        ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), Y j ω
          = ENNReal.ofReal (Real.exp (θ * (X ω t - X ω (t - emb ⟨k, Nat.lt_succ_of_le hk⟩)
              - emb ⟨k, Nat.lt_succ_of_le hk⟩))) := by
      intro k hk ω; induction k with
      | zero => simp [hemb0]
      | succ k ih =>
        have hkN : k < N := Nat.lt_of_succ_le hk
        rw [fin_filter_lt_succ hkN, Finset.prod_insert (by simp), ih (Nat.le_of_succ_le hk)]
        dsimp only [Y, Δ]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        change θ * ((X ω (t - emb ⟨k, _⟩) - X ω (t - emb ⟨k + 1, _⟩))
          - (emb ⟨k + 1, _⟩ - emb ⟨k, _⟩)) + _ = _
        ring
    set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * B))
    have hsub : {ω | ∃ u ∈ F, B < X ω t - X ω (t - u) - u}
        ⊆ {ω | ∃ k : ℕ, ∃ _ : k ≤ N,
            a < ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), Y j ω} := by
      rintro ω ⟨u, huF, hlt⟩
      have hur : u ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact huF
      obtain ⟨i, rfl⟩ := hur
      refine ⟨i.val, Nat.le_of_lt_succ i.isLt, ?_⟩
      rw [hprod i.val (Nat.le_of_lt_succ i.isLt) ω]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hμ.θ_pos))
    exact ((measure_mono hsub).trans (doob_max_prod_le hY_ind hY_meas hY_mean
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top)).trans_eq
      (by rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul])
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {q : ℚ // 0 ≤ q}
  let F : ℕ → Finset ℝ := fun n =>
    insert (0 : ℝ) ((Finset.range (n + 1)).image fun i => ((e i : ℚ) : ℝ))
  let E : ℕ → Set Ω := fun n => {ω | ∃ u ∈ F n, B < X ω t - X ω (t - u) - u}
  have hE_mono : Monotone E := fun m n hmn ω ⟨u, hu, hlt⟩ =>
    ⟨u, Finset.insert_subset_insert _ (Finset.image_subset_image
      (Finset.range_mono (Nat.add_le_add_right hmn 1))) hu, hlt⟩
  have hcover : {ω | B < backlogM (X ω) t} ⊆ ⋃ n : ℕ, E n := fun ω hlt => by
    rw [Set.mem_ofPred_eq, backlogM_eq_iSup (hX.rightContinuous ω) t] at hlt
    have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
        X ω t - X ω (t - (q : ℚ)) - (q : ℚ)) := by
      by_contra hnot; rw [Real.iSup_of_not_bddAbove hnot] at hlt; linarith
    obtain ⟨q, hq⟩ := (lt_ciSup_iff hbdd).mp hlt
    obtain ⟨n, hn⟩ := he q
    exact Set.mem_iUnion.mpr ⟨n, ((q : ℚ) : ℝ), Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), by rw [hn]⟩), hq⟩
  refine ((measure_mono hcover).trans_eq hE_mono.measure_iUnion).trans (iSup_le fun n =>
    hfin (F n) (Finset.mem_insert_self 0 _) fun u hu => ?_)
  rcases Finset.mem_insert.mp hu with rfl | himg
  · exact le_rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp himg; exact_mod_cast (e i).2

/-- **Independence of Lindley backlog and future increment (`indepFun_backlogM_increment`):**
`backlogM (X ω) t` is independent of `X ω (t + W) - X ω t` for every `t : ℝ` and `W ≥ 0`. -/
theorem indepFun_backlogM_increment (hX : EpisodeProcess rate μ X P) (t : ℝ)
    {W : ℝ} (hW : 0 ≤ W) :
    IndepFun (fun ω => backlogM (X ω) t) (fun ω => X ω (t + W) - X ω t) P := by
  have : IsProbabilityMeasure P := hX.prob
  let Past : {q : ℚ // 0 ≤ q} → Ω → ℝ := fun q ω => X ω t - X ω (t - ((q : ℚ) : ℝ))
  let Fut : Unit → Ω → ℝ := fun _ ω => X ω (t + W) - X ω t
  have hPast_aem : ∀ q, AEMeasurable (Past q) P := fun q =>
    (hX.aemeasurable_eval t).sub (hX.aemeasurable_eval _)
  have hFut_aem : ∀ _ : Unit, AEMeasurable (Fut ()) P := fun _ =>
    (hX.aemeasurable_eval (t + W)).sub (hX.aemeasurable_eval t)
  have hfin_ind : ∀ (I : Finset {q : ℚ // 0 ≤ q}) (J : Finset Unit),
      IndepFun (fun ω (q : I) => Past q ω) (fun ω (u : J) => Fut u ω) P := by
    intro I J
    let S : Finset ℝ := insert t (I.image fun q : {q : ℚ // 0 ≤ q} => t - ((q : ℚ) : ℝ))
    have htS : t ∈ S := Finset.mem_insert_self t _
    have hleS : ∀ x ∈ S, x ≤ t := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | himg
      · exact le_rfl
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp himg
        linarith [show (0 : ℝ) ≤ ((q : ℚ) : ℝ) by exact_mod_cast q.2]
    set m : ℕ := S.card - 1
    have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨t, htS⟩)).symm
    let emb : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hcard
    have hlast : emb (Fin.last m) = t := by
      have htr : t ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact htS
      obtain ⟨i₀, hi₀⟩ := htr
      exact le_antisymm (hleS _ (Finset.orderEmbOfFin_mem S hcard _))
        (hi₀ ▸ emb.monotone (Fin.le_last i₀))
    let τ : Fin (m + 2) → ℝ := Fin.snoc (fun i => emb i) (t + W)
    have hτ_cast : ∀ i : Fin (m + 1), τ i.castSucc = emb i :=
      Fin.snoc_castSucc (α := fun _ => ℝ) (t + W) (fun i => emb i)
    have hτ_last : τ (Fin.last (m + 1)) = t + W :=
      Fin.snoc_last (α := fun _ => ℝ) (t + W) (fun i => emb i)
    have hτ_mono : Monotone τ := fun i j =>
      Fin.lastCases (fun hij => by rw [le_antisymm (Fin.le_last j) hij]) (fun i' hij =>
        Fin.lastCases (fun _ => by
          rw [hτ_cast, hτ_last]
          exact (hleS _ (Finset.orderEmbOfFin_mem S hcard i')).trans (by linarith))
          (fun j' hij' => by
            rw [hτ_cast, hτ_cast]; exact emb.monotone (Fin.castSucc_le_castSucc_iff.mp hij')) j hij)
        i
    let Δ : Fin (m + 1) → Ω → ℝ := fun j ω => X ω (τ j.succ) - X ω (τ j.castSucc)
    let Aset : Finset (Fin (m + 1)) := Finset.univ.erase (Fin.last m)
    have hAB := (hX.increments (m + 1) τ hτ_mono).indepFun_finset₀ Aset {Fin.last m}
      (by rw [Finset.disjoint_singleton_right]; exact Finset.notMem_erase _ _)
      (fun _ => (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _))
    have hidx : ∀ q : I, ∃ k : Fin (m + 1), emb k = t - ((q.1 : ℚ) : ℝ) := fun q => by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩)
    let idxOf : I → Fin (m + 1) := fun q => Classical.choose (hidx q)
    let extA : (Aset → ℝ) → Fin (m + 1) → ℝ := fun v j => if h : j ∈ Aset then v ⟨j, h⟩ else 0
    have hextA : ∀ j : Fin (m + 1), Measurable fun v : Aset → ℝ => extA v j := fun j => by
      dsimp only [extA]; split_ifs with h
      · exact measurable_pi_apply _
      · exact measurable_const
    let φ : (Aset → ℝ) → (I → ℝ) := fun v q =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (idxOf q).val ≤ j.val ∧ j.val < m),
        extA v j
    let ψ : (({Fin.last m} : Finset (Fin (m + 1))) → ℝ) → (J → ℝ) :=
      fun v _ => v ⟨Fin.last m, Finset.mem_singleton_self _⟩
    have hφ : Measurable φ :=
      measurable_pi_iff.mpr fun _ => Finset.measurable_sum _ fun j _ => hextA j
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hcomp := hAB.comp hφ hψ
    have heq1 : (φ ∘ fun ω (j : Aset) => Δ j ω) = fun ω (q : I) => Past q ω := funext fun ω =>
      funext fun q => by
        simp only [Function.comp_apply, φ, Past]
        have hstep : ∀ d r : ℕ, ∀ hr : r ≤ m, r + d = m →
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => r ≤ j.val ∧ j.val < m),
                extA (fun j : Aset => Δ j ω) j
              = X ω (emb (Fin.last m)) - X ω (emb ⟨r, Nat.lt_succ_of_le hr⟩) := by
          intro d; induction d with
          | zero =>
            intro r hr hr0; obtain rfl : r = m := by omega
            rw [show Finset.univ.filter (fun j : Fin (m + 1) => m ≤ j.val ∧ j.val < m) = ∅ by
              ext j; simp, Finset.sum_empty]; exact (sub_self _).symm
          | succ d ih =>
            intro r hr hrd; have hr1 : r + 1 ≤ m := by omega
            let j0 : Fin (m + 1) := ⟨r, Nat.lt_succ_of_lt (by omega)⟩
            have hj0 : j0 ∈ Aset := Finset.mem_erase.mpr
              ⟨fun h => by have := congrArg Fin.val h; simp [j0] at this; omega, Finset.mem_univ _⟩
            rw [show Finset.univ.filter (fun j : Fin (m + 1) => r ≤ j.val ∧ j.val < m)
                = insert j0 (Finset.univ.filter
                    (fun j : Fin (m + 1) => r + 1 ≤ j.val ∧ j.val < m)) by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, j0, Fin.ext_iff]; omega,
              Finset.sum_insert (by simp [j0]), ih (r + 1) hr1 (by omega)]
            simp only [extA, dite_eq_left hj0, Δ]
            have hsc : j0.succ = (⟨r + 1, Nat.lt_succ_of_le hr1⟩ : Fin (m + 1)).castSucc := by
              ext; simp [j0]
            rw [hsc, hτ_cast, hτ_cast]; ring
        have hle_m : (idxOf q).val ≤ m := Nat.le_of_lt_succ (idxOf q).isLt
        rw [hstep (m - (idxOf q).val) (idxOf q).val hle_m (Nat.add_sub_of_le hle_m),
          hlast, Fin.eta, Classical.choose_spec (hidx q)]
    have heq2 : (ψ ∘ fun ω (j : ({Fin.last m} : Finset (Fin (m + 1)))) => Δ j ω)
        = fun ω (u : J) => Fut u ω := funext fun ω => funext fun u => by
      simp only [Function.comp_apply, ψ, Δ, Fut]
      rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, hτ_last, hτ_cast, hlast]
    rwa [heq1, heq2] at hcomp
  let supFn : ({q : ℚ // 0 ≤ q} → ℝ) → ℝ := fun g => ⨆ q : {q : ℚ // 0 ≤ q}, g q - ((q : ℚ) : ℝ)
  have hsup : Measurable supFn :=
    Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const
  have hcomp := (IndepFun.process_indepFun_process₀ hPast_aem hFut_aem hfin_ind).comp
    hsup (measurable_pi_apply ())
  have hleft : (supFn ∘ fun ω q => Past q ω) = fun ω => backlogM (X ω) t := funext fun ω =>
    (backlogM_eq_iSup (hX.rightContinuous ω) t).symm
  rwa [hleft] at hcomp

/-- **General continuous combined backlog + future window-increment tail bound
(`measure_backlog_add_inc_gt_le_of_subExp`):**
for ANY compound-Poisson episode process `X` with `SubExpLaw μ θ M` and Cramér stability
`rate * (M - 1) ≤ θ`, any `t : ℝ`, `W ≥ 0`, and any threshold `B : ℝ`,
`P {ω | B < backlogM (X ω) t + (X ω (t + W) - X ω t)} ≤ ofReal (exp (rate * W * (M - 1) - θ * B))`.
-/
theorem measure_backlog_add_inc_gt_le_of_subExp (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) ≤ θ) (t : ℝ) {W : ℝ} (hW : 0 ≤ W) (B : ℝ) :
    P {ω | B < backlogM (X ω) t + (X ω (t + W) - X ω t)}
      ≤ ENNReal.ofReal (Real.exp (rate * W * (M - 1) - θ * B)) := by
  have : IsProbabilityMeasure P := hX.prob
  let V : Ω → ℝ := fun ω => backlogM (X ω) t
  let U : Ω → ℝ := fun ω => X ω (t + W) - X ω t
  have hV_aem : AEMeasurable V P := by
    rw [show V = fun ω => ⨆ q : {q : ℚ // 0 ≤ q}, X ω t - X ω (t - (q : ℚ)) - (q : ℚ) from
      funext fun ω => backlogM_eq_iSup (hX.rightContinuous ω) t]
    exact AEMeasurable.iSup fun _ =>
      ((hX.aemeasurable_eval t).sub (hX.aemeasurable_eval _)).sub_const _
  have hlaw := hX.law t (t + W) (by linarith)
  have hU_aem : AEMeasurable U P := hlaw.aemeasurable
  have hS_meas : MeasurableSet {p : ℝ × ℝ | B < p.1 + p.2} :=
    measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have : IsProbabilityMeasure (P.map V) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hV_aem MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU_aem MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hslice : ∀ u : ℝ, (P.map V) ((fun x => (x, u)) ⁻¹' {p : ℝ × ℝ | B < p.1 + p.2})
      ≤ ENNReal.ofReal (Real.exp (-θ * B)) * ENNReal.ofReal (Real.exp (θ * u)) := fun u => by
    rw [show (fun x => (x, u)) ⁻¹' {p : ℝ × ℝ | B < p.1 + p.2} = Set.Ioi (B - u) by
      ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun h => by linarith, fun h => by linarith⟩,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -θ * B + θ * u = -θ * (B - u) by ring]
    by_cases hBu : 0 ≤ B - u
    · rw [Measure.map_apply_of_aemeasurable hV_aem measurableSet_Ioi]
      exact measure_backlogM_gt_le_of_subExp hX hμ hstab t hBu
    · exact ((measure_mono (Set.subset_univ _)).trans_eq
        (by rw [measure_univ, ← ENNReal.ofReal_one])).trans
        (ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith [hμ.θ_pos, lt_of_not_ge hBu])))
  have hU_mgf : ∫⁻ u, ENNReal.ofReal (Real.exp (θ * u)) ∂(P.map U)
      ≤ ENNReal.ofReal (Real.exp (rate * W * (M - 1))) := by
    rw [show P.map U = pauseLaw (Real.toNNReal (rate * W)) μ by
      rw [hlaw.map_eq, add_sub_cancel_left]]
    have hb := pauseLaw_lintegral_exp_le (Real.toNNReal (rate * W)) hμ
    rwa [Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hW)] at hb
  change P ((fun ω => (V ω, U ω)) ⁻¹' {p : ℝ × ℝ | B < p.1 + p.2}) ≤ _
  rw [← Measure.map_apply_of_aemeasurable (hV_aem.prodMk hU_aem) hS_meas,
    (indepFun_backlogM_increment hX t hW).map_prod_eq_prod_map_map hV_aem hU_aem,
    Measure.prod_apply_symm hS_meas]
  exact (((lintegral_mono hslice).trans_eq (lintegral_const_mul _ (by fun_prop))).trans
    (mul_le_mul_right hU_mgf _)).trans_eq (by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring)

end QueueTailBounds

/-! ### The law of the backlog: one step, shifts in time, and later increments -/

section BacklogLaw

variable {Ω : Type*} [MeasurableSpace Ω] {rate : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ} {P : Measure Ω}

/-- Where the backlog at `t` is positive, the backward differences at `t` are bounded by it, for
real and not only rational ages `u ≥ 0`. -/
private theorem sub_sub_le_backlogM {x : ℝ → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) {t : ℝ} (hpos : 0 < backlogM x t) {u : ℝ}
    (hu : 0 ≤ u) : x t - x (t - u) - u ≤ backlogM x t := by
  rw [backlogM_eq_iSup hright] at hpos ⊢
  have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} => x t - x (t - (q : ℚ)) - (q : ℚ)) := by
    by_contra hnot
    rw [Real.iSup_of_not_bddAbove hnot] at hpos
    exact lt_irrefl _ hpos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show u < u + ε by linarith)
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hu.trans hq₁.le
  have hle := le_ciSup hbdd ⟨q, hq0⟩
  dsimp only at hle
  linarith [hmono (show t - (q : ℝ) ≤ t - u by linarith)]

/-- **One step of the backlog** (`backlogM_add_le`): the backlog at `t + s` is at most the increment
over `(t, t + s]` plus what the backlog at `t` leaves after `s`. -/
theorem backlogM_add_le {x : ℝ → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    backlogM x (t + s) ≤ x (t + s) - x t + max 0 (backlogM x t - s) := by
  have hI : 0 ≤ x (t + s) - x t := sub_nonneg.2 (hmono (by linarith))
  by_cases hpos : 0 < backlogM x (t + s)
  swap
  · exact (not_lt.1 hpos).trans (add_nonneg hI (le_max_left _ _))
  have hstep : ∀ v : ℝ, 0 ≤ v → x t - x (t - v) - v ≤ backlogM x (t + s) + s := fun v hv => by
    have h := sub_sub_le_backlogM hmono hright hpos (add_nonneg hs hv)
    rw [show t + s - (s + v) = t - v by ring] at h
    linarith
  have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} => x t - x (t - (q : ℚ)) - (q : ℚ)) :=
    ⟨backlogM x (t + s) + s, by rintro _ ⟨q, rfl⟩; exact hstep _ (by exact_mod_cast q.2)⟩
  have hreal : ∀ v : ℝ, 0 ≤ v → x t - x (t - v) - v ≤ backlogM x t := fun v hv => by
    rw [backlogM_eq_iSup hright t]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show v < v + ε by linarith)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hv.trans hq₁.le
    have hle := le_ciSup hbdd ⟨q, hq0⟩
    dsimp only at hle
    linarith [hmono (show t - (q : ℝ) ≤ t - v by linarith)]
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  rw [backlogM_eq_iSup hright (t + s)]
  refine ciSup_le fun q => ?_
  have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
  rcases le_total ((q : ℚ) : ℝ) s with hle | hle
  · linarith [hmono (show t ≤ t + s - ((q : ℚ) : ℝ) by linarith),
      le_max_left 0 (backlogM x t - s)]
  · have h := hreal (((q : ℚ) : ℝ) - s) (by linarith)
    rw [show t - (((q : ℚ) : ℝ) - s) = t + s - (q : ℚ) by ring] at h
    linarith [le_max_right 0 (backlogM x t - s)]

/-- The times `t - (L - i) / N` for `i ≤ L`, a grid of mesh `1 / N` up to `t`, then `u` and
`u + W`. -/
private def gridTime (t u W : ℝ) (N L i : ℕ) : ℝ :=
  if i ≤ L then t - ((L : ℝ) - i) / N else if i = L + 1 then u else u + W

private theorem gridTime_monotone {t u W : ℝ} (htu : t ≤ u) (hW : 0 ≤ W) (N L : ℕ) :
    Monotone (gridTime t u W N L) := by
  refine monotone_nat_of_le_succ fun i => ?_
  unfold gridTime
  rcases lt_trichotomy i L with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
    have : ((L : ℝ) - ((i + 1 : ℕ) : ℝ)) / N ≤ ((L : ℝ) - i) / N :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)
    linarith
  · rw [ite_eq_left le_rfl, ite_eq_right (show ¬ i + 1 ≤ i by omega), ite_eq_left rfl]
    simpa using htu
  · rw [ite_eq_right (show ¬ i ≤ L by omega), ite_eq_right (show ¬ i + 1 ≤ L by omega),
      ite_eq_right (show ¬ i + 1 = L + 1 by omega)]
    split_ifs
    · linarith
    · exact le_rfl

/-- The increment of the path over the `i`-th step of the grid. -/
private def gridInc (X : Ω → ℝ → ℝ) (t u W : ℝ) (N L i : ℕ) (ω : Ω) : ℝ :=
  X ω (gridTime t u W N L (i + 1)) - X ω (gridTime t u W N L i)

private theorem aemeasurable_gridInc (hX : EpisodeProcess rate μ X P) (t u W : ℝ) (N L i : ℕ) :
    AEMeasurable (gridInc X t u W N L i) P :=
  (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)

private theorem iIndepFun_gridInc (hX : EpisodeProcess rate μ X P) {t u W : ℝ} (htu : t ≤ u)
    (hW : 0 ≤ W) (N L : ℕ) : iIndepFun (gridInc X t u W N L) P :=
  hX.increments.nat (gridTime_monotone htu hW N L)

/-- The sum of the last `a` of `L` numbers. -/
private def lastSum (L a : ℕ) (v : Finset.range L → ℝ) : ℝ :=
  ∑ i : Finset.range L, if L - a ≤ (i : ℕ) then v i else 0

private theorem measurable_lastSum (L a : ℕ) : Measurable (lastSum L a) :=
  Finset.measurable_sum _ fun i _ => by
    split_ifs
    · exact measurable_pi_apply i
    · exact measurable_const

omit [MeasurableSpace Ω] in
/-- The increment over the last `a / N` before `t` is the sum of the last `a` steps of the grid. -/
private theorem lastSum_gridInc (X : Ω → ℝ → ℝ) (t u W : ℝ) (N : ℕ) {L a : ℕ} (ha : a ≤ L) (ω : Ω) :
    lastSum L a (fun i => gridInc X t u W N L i ω) = X ω t - X ω (t - a / N) := by
  have hset : (Finset.range L).filter (fun i => L - a ≤ i) = Finset.Ico (L - a) L := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  unfold lastSum
  rw [Finset.sum_coe_sort (Finset.range L)
      (fun i => if L - a ≤ i then gridInc X t u W N L i ω else 0), ← Finset.sum_filter, hset]
  unfold gridInc
  rw [Finset.sum_Ico_sub (fun i => X ω (gridTime t u W N L i)) (Nat.sub_le L a)]
  unfold gridTime
  rw [ite_eq_left le_rfl, ite_eq_left (Nat.sub_le L a), Nat.cast_sub ha, sub_self, zero_div,
    sub_zero, sub_sub_cancel]

/-- Finitely many nonnegative rational numbers have a common denominator. -/
private theorem exists_common_denominator (I : Finset {q : ℚ // 0 ≤ q}) :
    ∃ (N : ℕ) (a : {q : ℚ // 0 ≤ q} → ℕ), ∀ q ∈ I, ((q : ℚ) : ℝ) = a q / N := by
  refine ⟨∏ q ∈ I, q.1.den, fun q => q.1.num.toNat * ((∏ q ∈ I, q.1.den) / q.1.den),
    fun q hq => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q : {q : ℚ // 0 ≤ q} => q.1.den) hq
  have hpos : 0 < ∏ q ∈ I, q.1.den := Finset.prod_pos fun q _ => q.1.pos
  have hk0 : (k : ℝ) ≠ 0 := by
    rintro h
    have : k = 0 := by exact_mod_cast h
    rw [hk, this, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hden : ((q.1.den : ℕ) : ℝ) ≠ 0 := by exact_mod_cast q.1.pos.ne'
  have hnum : ((q.1.num.toNat : ℕ) : ℝ) = ((q.1.num : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg (Rat.num_nonneg.2 q.2))
  dsimp only
  rw [hk, Nat.mul_div_cancel_left _ q.1.pos, Rat.cast_def]
  push_cast
  rw [hnum]
  field_simp

omit [MeasurableSpace Ω] in
/-- The last step of the grid is the increment over `(u, u + W]`. -/
private theorem gridInc_last (X : Ω → ℝ → ℝ) (t u W : ℝ) (N L : ℕ) (ω : Ω) :
    gridInc X t u W N L (L + 1) ω = X ω (u + W) - X ω u := by
  unfold gridInc gridTime
  rw [ite_eq_right (show ¬ L + 1 + 1 ≤ L by omega),
    ite_eq_right (show ¬ L + 1 + 1 = L + 1 by omega), ite_eq_right (show ¬ L + 1 ≤ L by omega),
    ite_eq_left rfl]

/-- The backlog as a function of the backward differences of the path. -/
private def backlogOf (g : {q : ℚ // 0 ≤ q} → ℝ) : ℝ :=
  ⨆ q : {q : ℚ // 0 ≤ q}, g q - ((q : ℚ) : ℝ)

private theorem measurable_backlogOf : Measurable backlogOf :=
  Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const

/-- The backward differences of the path at `t`. -/
private def backDiff (X : Ω → ℝ → ℝ) (t : ℝ) (q : {q : ℚ // 0 ≤ q}) (ω : Ω) : ℝ :=
  X ω t - X ω (t - ((q : ℚ) : ℝ))

private theorem aemeasurable_backDiff (hX : EpisodeProcess rate μ X P) (t : ℝ)
    (q : {q : ℚ // 0 ≤ q}) : AEMeasurable (backDiff X t q) P :=
  (hX.aemeasurable_eval t).sub (hX.aemeasurable_eval _)

private theorem backlogOf_backDiff (hX : EpisodeProcess rate μ X P) (t : ℝ) (ω : Ω) :
    backlogOf (fun q => backDiff X t q ω) = backlogM (X ω) t :=
  (backlogM_eq_iSup (hX.rightContinuous ω) t).symm

/-- **The backlog is measurable**, up to a null set, at every time. -/
theorem EpisodeProcess.aemeasurable_backlogM (hX : EpisodeProcess rate μ X P) (t : ℝ) :
    AEMeasurable (fun ω => backlogM (X ω) t) P := by
  rw [show (fun ω => backlogM (X ω) t) = fun ω => backlogOf fun q => backDiff X t q ω from
    funext fun ω => (backlogOf_backDiff hX t ω).symm]
  exact measurable_backlogOf.comp_aemeasurable (aemeasurable_pi_iff.2 (aemeasurable_backDiff hX t))

/-- **The backlog is independent of later increments** (`indepFun_backlogM_later_increment`):
`backlogM (X ω) t` is independent of `X ω (u + W) - X ω u` for every `u ≥ t` and `W ≥ 0`. -/
theorem indepFun_backlogM_later_increment (hX : EpisodeProcess rate μ X P) {t u : ℝ} (htu : t ≤ u)
    {W : ℝ} (hW : 0 ≤ W) :
    IndepFun (fun ω => backlogM (X ω) t) (fun ω => X ω (u + W) - X ω u) P := by
  have : IsProbabilityMeasure P := hX.prob
  let Fut : Unit → Ω → ℝ := fun _ ω => X ω (u + W) - X ω u
  have hFut : ∀ j, AEMeasurable (Fut j) P := fun _ =>
    (hX.aemeasurable_eval (u + W)).sub (hX.aemeasurable_eval u)
  have hfin : ∀ (I : Finset {q : ℚ // 0 ≤ q}) (J : Finset Unit),
      IndepFun (fun ω (q : I) => backDiff X t q ω) (fun ω (j : J) => Fut j ω) P := fun I J => by
    obtain ⟨N, a, ha⟩ := exists_common_denominator I
    have h := (iIndepFun_gridInc hX htu hW N (I.sup a)).indepFun_finset₀ (Finset.range (I.sup a))
      {I.sup a + 1} (Finset.disjoint_singleton_right.2 fun hmem => by
        have := Finset.mem_range.1 hmem
        omega) (aemeasurable_gridInc hX t u W N (I.sup a))
    have hcomp := h.comp (φ := fun v (q : I) => lastSum (I.sup a) (a q) v)
      (ψ := fun v (_ : J) => v ⟨I.sup a + 1, Finset.mem_singleton_self _⟩)
      (measurable_pi_iff.2 fun q => measurable_lastSum _ _)
      (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
    have hleft : ((fun v (q : I) => lastSum (I.sup a) (a q) v)
          ∘ fun ω (i : Finset.range (I.sup a)) => gridInc X t u W N (I.sup a) i ω)
        = fun ω (q : I) => backDiff X t q ω := by
      funext ω q
      have h := lastSum_gridInc X t u W N (Finset.le_sup (f := a) q.2) ω
      rw [← ha q q.2] at h
      exact h
    have hright : ((fun v (_ : J) => v ⟨I.sup a + 1, Finset.mem_singleton_self _⟩)
          ∘ fun ω (i : ({I.sup a + 1} : Finset ℕ)) => gridInc X t u W N (I.sup a) i ω)
        = fun ω (j : J) => Fut j ω := by
      funext ω j
      exact gridInc_last X t u W N (I.sup a) ω
    rwa [hleft, hright] at hcomp
  have hcomp := (IndepFun.process_indepFun_process₀ (aemeasurable_backDiff hX t) hFut hfin).comp
    measurable_backlogOf (measurable_pi_apply ())
  have hleft : (backlogOf ∘ fun ω q => backDiff X t q ω) = fun ω => backlogM (X ω) t :=
    funext fun ω => backlogOf_backDiff hX t ω
  rwa [hleft] at hcomp

/-- **The law of the backlog does not depend on time** (`identDistrib_backlogM`). -/
theorem identDistrib_backlogM (hX : EpisodeProcess rate μ X P) (t t' : ℝ) :
    IdentDistrib (fun ω => backlogM (X ω) t) (fun ω => backlogM (X ω) t') P P := by
  have : IsProbabilityMeasure P := hX.prob
  have hmeas : ∀ t, AEMeasurable (fun ω => (backDiff X t · ω)) P := fun t =>
    aemeasurable_pi_iff.2 (aemeasurable_backDiff hX t)
  have hproc : IdentDistrib (fun ω => (backDiff X t · ω)) (fun ω => (backDiff X t' · ω)) P P := by
    refine (identDistrib_iff_forall_finset_identDistrib (hmeas t) (hmeas t')).2 fun I => ?_
    obtain ⟨N, a, ha⟩ := exists_common_denominator I
    -- The steps of the grid have a law that does not depend on the time.
    have hlaw : ∀ t, P.map (fun ω (i : Finset.range (I.sup a)) => gridInc X t t 0 N (I.sup a) i ω)
        = Measure.pi fun _ => pauseLaw (Real.toNNReal (rate * (1 / N))) μ := fun t => by
      have hind := (iIndepFun_gridInc hX le_rfl le_rfl N (I.sup a) (t := t) (u := t)
        (W := 0)).precomp (g := ((↑) : Finset.range (I.sup a) → ℕ)) Subtype.val_injective
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => aemeasurable_gridInc hX t t 0 N _ _).1 hind]
      congr 1
      funext i
      have hi := Finset.mem_range.1 i.2
      have hstep : gridTime t t 0 N (I.sup a) (i + 1) - gridTime t t 0 N (I.sup a) i = 1 / N := by
        unfold gridTime
        rw [ite_eq_left hi.le, ite_eq_left (Nat.succ_le_of_lt hi)]
        push_cast
        ring
      have h := (hX.law _ _ (gridTime_monotone (t := t) (u := t) (W := 0) le_rfl le_rfl N (I.sup a)
        (Nat.le_succ (i : ℕ)))).map_eq
      rw [hstep] at h
      exact h
    have hvec : ∀ t, AEMeasurable
        (fun ω (i : Finset.range (I.sup a)) => gridInc X t t 0 N (I.sup a) i ω) P := fun t =>
      aemeasurable_pi_iff.2 fun i => aemeasurable_gridInc hX t t 0 N _ _
    have hid : IdentDistrib
        (fun ω (i : Finset.range (I.sup a)) => gridInc X t t 0 N (I.sup a) i ω)
        (fun ω (i : Finset.range (I.sup a)) => gridInc X t' t' 0 N (I.sup a) i ω) P P :=
      ⟨hvec t, hvec t', (hlaw t).trans (hlaw t').symm⟩
    have hcomp := hid.comp (u := fun v (q : I) => lastSum (I.sup a) (a q) v)
      (measurable_pi_iff.2 fun q => measurable_lastSum _ _)
    have heq : ∀ t, ((fun v (q : I) => lastSum (I.sup a) (a q) v)
          ∘ fun ω (i : Finset.range (I.sup a)) => gridInc X t t 0 N (I.sup a) i ω)
        = fun ω => I.restrict (backDiff X t · ω) := fun t => by
      funext ω q
      have h := lastSum_gridInc X t t 0 N (Finset.le_sup (f := a) q.2) ω
      rw [← ha q q.2] at h
      exact h
    rwa [heq t, heq t'] at hcomp
  have hcomp := hproc.comp measurable_backlogOf
  have heq : ∀ t, (backlogOf ∘ fun ω => (backDiff X t · ω)) = fun ω => backlogM (X ω) t := fun t =>
    funext fun ω => backlogOf_backDiff hX t ω
  rwa [heq t, heq t'] at hcomp

end BacklogLaw

/-! ### Backlog tails with the load as prefactor -/

section LoadTails

variable {Ω : Type*} [MeasurableSpace Ω] {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}
  {P : Measure Ω}

/-- **First order in the number of episodes**: the integral of `f` against the compound-Poisson law
with mean number `c` is at most `c` times its integral against the law of one length, plus a term of
order `c²`, when `f 0 = 0` and `f` grows at most like `C e^(θ x)`. -/
private theorem pauseLaw_lintegral_le (c : ℝ≥0) (hμ : SubExpLaw μ θ M) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hf0 : f 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ x, f x ≤ ENNReal.ofReal (C * Real.exp (θ * x))) :
    ∫⁻ x, f x ∂(pauseLaw c μ) ≤ c * (∫⁻ x, f x ∂μ)
      + ENNReal.ofReal (C * ((c * M) ^ 2 / 2 * Real.exp (c * (M - 1)))) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hμ.one_le_M
  have hc0 : (0 : ℝ) ≤ c := c.coe_nonneg
  set a : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, f x ∂(sumLaw μ n)
  have ha0 : a 0 = 0 := by
    dsimp only [a]
    rw [sumLaw, lintegral_dirac' _ hf, hf0]
  have ha1 : a 1 = ∫⁻ x, f x ∂μ := by
    have := hμ.prob
    dsimp only [a]
    rw [sumLaw, sumLaw, Measure.dirac_zero_conv]
  have ha2 : ∀ n, a n ≤ ENNReal.ofReal C * ENNReal.ofReal (M ^ n) := fun n => by
    dsimp only [a]
    refine (lintegral_mono hfC).trans ?_
    simp_rw [ENNReal.ofReal_mul hC]
    rw [lintegral_const_mul _ (by fun_prop)]
    exact mul_le_mul' le_rfl (sumLaw_lintegral_exp_le hμ n)
  rw [pauseLaw, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]
  change ∑' n, poissonMeasure c {n} * a n ≤ _
  have hpois : ∀ n, poissonMeasure c {n}
      = ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ) ^ n / n.factorial) := fun n => by
    rw [poissonMeasure_singleton]
  rw [tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' CompleteLattice.summable, ha0,
    mul_zero, zero_add, zero_add, ha1]
  refine add_le_add (mul_le_mul' ?_ le_rfl) ?_
  · rw [hpois, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact mul_le_of_le_one_left hc0 (Real.exp_le_one_iff.2 (neg_nonpos.2 hc0))
  · have hsum : HasSum (fun n : ℕ => C * ((c * M) ^ 2 / 2 * Real.exp (-(c : ℝ)))
          * ((c * M) ^ n / (n.factorial : ℝ)))
        (C * ((c * M) ^ 2 / 2 * Real.exp (c * (M - 1)))) := by
      have h1 := (NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) * M)).mul_left
        (C * ((c * M) ^ 2 / 2 * Real.exp (-(c : ℝ))))
      have e : C * ((c * M) ^ 2 / 2 * Real.exp (-(c : ℝ))) * Real.exp (c * M)
          = C * ((c * M) ^ 2 / 2 * Real.exp (c * (M - 1))) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]
        congr 3
        ring
      rwa [← Real.exp_eq_exp_ℝ, e] at h1
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable]
    refine tsum_le_tsum fun n => ?_
    refine (mul_le_mul' (hpois (n + 1 + 1)).le (ha2 (n + 1 + 1))).trans ?_
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfac : (2 : ℝ) * n.factorial ≤ (n + 1 + 1).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have hf : (0 : ℝ) < n.factorial := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hf.le]
    have hf : (0 : ℝ) < n.factorial := by positivity
    rw [show Real.exp (-(c : ℝ)) * (c : ℝ) ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ)
          * (C * M ^ (n + 1 + 1))
        = Real.exp (-(c : ℝ)) * C * (c * M) ^ (n + 1 + 1)
          * (1 / ((n + 1 + 1).factorial : ℝ)) by rw [mul_pow]; ring,
      show C * ((c * M) ^ 2 / 2 * Real.exp (-(c : ℝ))) * ((c * M) ^ n / (n.factorial : ℝ))
        = Real.exp (-(c : ℝ)) * C * (c * M) ^ (n + 1 + 1)
          * (1 / (2 * (n.factorial : ℝ))) by rw [pow_add, pow_add]; field_simp]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hfac) ?_
    positivity

/-- The integral of `e^(-θ x)` over `x > B` is `e^(-θ B) / θ`. -/
private theorem lintegral_Ioi_exp_neg (hθ : 0 < θ) (B : ℝ) :
    ∫⁻ x in Set.Ioi B, ENNReal.ofReal (Real.exp (-θ * x))
      = ENNReal.ofReal (Real.exp (-θ * B) / θ) := by
  have hneg : -θ < 0 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hneg B)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi hneg B, neg_div_neg_eq]

/-- The mean backlog is finite. -/
private theorem lintegral_backlogM_lt_top (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hstab : rate * (M - 1) ≤ θ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (backlogM (X ω) t) ∂P ≠ ∞ := by
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun ω =>
    backlogM_nonneg (hX.rightContinuous ω) t) (hX.aemeasurable_backlogM t)]
  refine (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun z hz =>
    measure_backlogM_gt_le_of_subExp hX hμ hstab t (le_of_lt hz)) ?_).ne
  rw [lintegral_Ioi_exp_neg hμ.θ_pos]
  exact ENNReal.ofReal_lt_top

/-- **The growth of the excess over one step**: where the path grows by `I` over `(t, t + s]`, the
excess of the backlog over `B` at `t + s` is at most its excess over `B + s` at `t`, plus the part
of `I` that lies above `B`. -/
private theorem ofReal_backlogM_sub_le {x : ℝ → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (t : ℝ) {s B : ℝ} (hs : 0 ≤ s)
    (hB : 0 ≤ B) :
    ENNReal.ofReal (backlogM x (t + s) - B) ≤ ENNReal.ofReal (backlogM x t - (B + s))
      + ENNReal.ofReal (min B (backlogM x t) - (B - (x (t + s) - x t))) := by
  have hle := backlogM_add_le hmono hright t hs
  have hV := backlogM_nonneg hright t
  set V := backlogM x t
  set I := x (t + s) - x t
  rcases le_total s V with hsV | hsV
  · rw [max_eq_right (sub_nonneg.2 hsV)] at hle
    rcases le_total B (V - s) with hBW | hBW
    · refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      rw [min_eq_left (by linarith)]
      linarith
    · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      have : V - s ≤ min B V := le_min hBW (by linarith)
      linarith
  · rw [max_eq_left (sub_nonpos.2 hsV)] at hle
    refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ min B V := le_min hB hV
    linarith

/-- **The tail of the backlog over one short step**: `s` times the tail above `B + s` is at most
`rate s` times the mean part of one length that lies above `B`, plus a term of order `s²`. -/
private theorem step_tail_le (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hstab : rate * (M - 1) ≤ θ) (t : ℝ) {s B : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B) :
    ENNReal.ofReal s * P {ω | B + s < backlogM (X ω) t}
      ≤ ENNReal.ofReal (rate * s)
          * (∫⁻ y, ∫⁻ ω, ENNReal.ofReal (min B (backlogM (X ω) t) - (B - y)) ∂P ∂μ)
        + ENNReal.ofReal (1 / θ * ((rate * s * M) ^ 2 / 2 * Real.exp (rate * s * (M - 1)))) := by
  have : IsProbabilityMeasure P := hX.prob
  have hθ := hμ.θ_pos
  have hrs : 0 ≤ rate * s := mul_nonneg hX.rate_nonneg hs
  set V : Ω → ℝ := fun ω => backlogM (X ω) t
  set I : Ω → ℝ := fun ω => X ω (t + s) - X ω t
  have hV : AEMeasurable V P := hX.aemeasurable_backlogM t
  have hlaw := hX.law t (t + s) (by linarith)
  rw [add_sub_cancel_left] at hlaw
  have hI : AEMeasurable I P := hlaw.aemeasurable
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (min B q.1 - (B - q.2))
  have hF : Measurable F := by fun_prop
  set Ψ : ℝ → ℝ≥0∞ := fun y => ∫⁻ ω, ENNReal.ofReal (min B (V ω) - (B - y)) ∂P
  have hΨm : Measurable Ψ := (show Monotone Ψ from fun y y' hy =>
    lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (by linarith)).measurable
  have hΨ0 : Ψ 0 = 0 := by
    dsimp only [Ψ]
    rw [lintegral_congr fun ω => ENNReal.ofReal_of_nonpos
      (show min B (V ω) - (B - 0) ≤ 0 by linarith [min_le_left B (V ω)]), lintegral_zero]
  have hΨexp : ∀ y, Ψ y ≤ ENNReal.ofReal (1 / θ * Real.exp (θ * y)) := fun y => by
    have hle : y ≤ 1 / θ * Real.exp (θ * y) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hθ]
      linarith [Real.add_one_le_exp (θ * y)]
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
      (show min B (V ω) - (B - y) ≤ 1 / θ * Real.exp (θ * y) by
        linarith [min_le_left B (V ω)])).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  -- The mean excess does not change over the step.
  have hstat : ∫⁻ ω, ENNReal.ofReal (backlogM (X ω) (t + s) - B) ∂P
      = ∫⁻ ω, ENNReal.ofReal (V ω - B) ∂P :=
    ((identDistrib_backlogM hX (t + s) t).comp
      (show Measurable fun v : ℝ => ENNReal.ofReal (v - B) by fun_prop)).lintegral_eq
  have hmixed : ∫⁻ ω, F (V ω, I ω) ∂P = ∫⁻ y, Ψ y ∂(pauseLaw (Real.toNNReal (rate * s)) μ) := by
    have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV).mpr hX.prob
    have : IsProbabilityMeasure (P.map I) := (Measure.isProbabilityMeasure_map_iff hI).mpr hX.prob
    rw [← lintegral_map' hF.aemeasurable (hV.prodMk hI),
      (indepFun_backlogM_increment hX t hs).map_prod_eq_prod_map_map hV hI,
      lintegral_prod_symm' _ hF, hlaw.map_eq]
    refine lintegral_congr fun y => ?_
    exact lintegral_map' (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable hV
  have hgrow : ∫⁻ ω, ENNReal.ofReal (V ω - B) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (V ω - (B + s)) ∂P
        + ∫⁻ y, Ψ y ∂(pauseLaw (Real.toNNReal (rate * s)) μ) := by
    rw [← hstat, ← hmixed, ← lintegral_add_left' (by fun_prop)]
    exact lintegral_mono fun ω =>
      ofReal_backlogM_sub_le (hX.monotone ω) (hX.rightContinuous ω) t hs hB
  have hshrink : ∫⁻ ω, ENNReal.ofReal (V ω - (B + s)) ∂P
        + ENNReal.ofReal s * P {ω | B + s < V ω}
      ≤ ∫⁻ ω, ENNReal.ofReal (V ω - B) ∂P := by
    have hset : NullMeasurableSet {ω | B + s < V ω} P := nullMeasurableSet_lt aemeasurable_const hV
    rw [← lintegral_indicator_const₀ hset, ← lintegral_add_left' (by fun_prop)]
    refine lintegral_mono fun ω => ?_
    by_cases hω : B + s < V ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | B + s < V ω} from hω),
        ← ENNReal.ofReal_add (by linarith) hs]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | B + s < V ω} from hω), add_zero]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfin : ∫⁻ ω, ENNReal.ofReal (V ω - (B + s)) ∂P ≠ ∞ :=
    (lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (by linarith))
      (lt_top_iff_ne_top.2 (lintegral_backlogM_lt_top hX hμ hstab t))).ne
  have hcancel := (ENNReal.add_le_add_iff_left hfin).1 (hshrink.trans hgrow)
  refine hcancel.trans ((pauseLaw_lintegral_le _ hμ hΨm hΨ0 (by positivity) hΨexp).trans ?_)
  rw [Real.coe_toNNReal _ hrs]
  exact le_rfl

/-- **The renewal bound of the backlog tail** (`measure_backlogM_gt_le_lintegral`): the probability
of a backlog above `B ≥ 0` is at most `rate` times the mean part of one length that lies above `B`
when the length is added to an independent backlog, `E max(0, min(B, V) - (B - Y))` for the backlog
`V` and a length `Y`. -/
theorem measure_backlogM_gt_le_lintegral (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hstab : rate * (M - 1) ≤ θ) (t : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | B < backlogM (X ω) t} ≤ ENNReal.ofReal rate
      * ∫⁻ y, ∫⁻ ω, ENNReal.ofReal (min B (backlogM (X ω) t) - (B - y)) ∂P ∂μ := by
  have hθ := hμ.θ_pos
  set K : ℝ≥0∞ := ∫⁻ y, ∫⁻ ω, ENNReal.ofReal (min B (backlogM (X ω) t) - (B - y)) ∂P ∂μ
  set err : ℝ → ℝ := fun s =>
    1 / θ * ((rate * M) ^ 2 * s / 2 * Real.exp (rate * s * (M - 1)))
  -- The bound for one step length, divided by it.
  have hstep : ∀ s, 0 < s → P {ω | B + s < backlogM (X ω) t}
      ≤ ENNReal.ofReal rate * K + ENNReal.ofReal (err s) := fun s hs => by
    have h := step_tail_le hX hμ hstab t hs.le hB
    have herr : 1 / θ * ((rate * s * M) ^ 2 / 2 * Real.exp (rate * s * (M - 1))) = s * err s := by
      dsimp only [err]
      ring
    rw [mul_comm rate s, ENNReal.ofReal_mul hs.le, mul_assoc, mul_comm s rate, herr,
      ENNReal.ofReal_mul hs.le, ← mul_add] at h
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top).1 h
  have hmono : Monotone fun n : ℕ => {ω | B + 1 / ((n : ℝ) + 1) < backlogM (X ω) t} :=
    fun n m hnm ω hω => by
      have hcast : (n : ℝ) ≤ m := by exact_mod_cast hnm
      have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hlt : B + 1 / ((n : ℝ) + 1) < backlogM (X ω) t := hω
      exact lt_of_le_of_lt (by linarith) hlt
  have hunion : (⋃ n : ℕ, {ω | B + 1 / ((n : ℝ) + 1) < backlogM (X ω) t})
      = {ω | B < backlogM (X ω) t} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ => lt_trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]) hn,
      fun h => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact ⟨n, by linarith⟩
  have hleft := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion] at hleft
  have herr : Tendsto (fun n : ℕ => err (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hc : Continuous err := by fun_prop
    have h0 := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have : err 0 = 0 := by simp [err]
    rwa [this] at h0
  have hright : Tendsto (fun n : ℕ => ENNReal.ofReal rate * K
      + ENNReal.ofReal (err (1 / ((n : ℝ) + 1)))) atTop (𝓝 (ENNReal.ofReal rate * K + 0)) := by
    refine Tendsto.add tendsto_const_nhds ?_
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal herr
  rw [add_zero] at hright
  exact le_of_tendsto_of_tendsto' hleft hright fun n => hstep _ Nat.one_div_pos_of_nat

/-- **The fraction of time with a backlog** (`measure_backlogM_pos_le_load`): the probability of a
positive backlog is at most the load, `rate` times the mean length. -/
theorem measure_backlogM_pos_le_load (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hstab : rate * (M - 1) ≤ θ) (t : ℝ) :
    P {ω | 0 < backlogM (X ω) t} ≤ ENNReal.ofReal rate * ∫⁻ y, ENNReal.ofReal y ∂μ := by
  have : IsProbabilityMeasure P := hX.prob
  refine (measure_backlogM_gt_le_lintegral hX hμ hstab t le_rfl).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun y => ?_
  rw [lintegral_congr fun ω => by rw [min_eq_left (backlogM_nonneg (hX.rightContinuous ω) t)],
    lintegral_const, measure_univ, mul_one]
  congr 1
  ring

/-- The mean of a variable between `c` and `B` from its exponential tail. -/
private theorem lintegral_min_sub_le {V : Ω → ℝ} (hV : AEMeasurable V P) (hθ : 0 < θ) {A : ℝ}
    (hA0 : 0 ≤ A)
    (hA : ∀ z, 0 ≤ z → P {ω | z < V ω} ≤ ENNReal.ofReal (A * Real.exp (-θ * z))) {c B : ℝ}
    (hc : 0 ≤ c) (hcB : c ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (min B (V ω) - c) ∂P
      ≤ ENNReal.ofReal (A / θ * (Real.exp (-θ * c) - Real.exp (-θ * B))) := by
  have hmax : ∀ ω, ENNReal.ofReal (min B (V ω) - c)
      = ENNReal.ofReal (max 0 (min B (V ω) - c)) := fun ω => by
    rcases le_total 0 (min B (V ω) - c) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  have htail : ∀ z ∈ Set.Ioi (0 : ℝ), P {ω | z < max 0 (min B (V ω) - c)}
      ≤ (Set.Ioc 0 (B - c)).indicator (fun z => ENNReal.ofReal (A * Real.exp (-θ * (c + z)))) z :=
    fun z hz => by
      have hz0 : 0 < z := hz
      by_cases hzB : z ≤ B - c
      · rw [Set.indicator_of_mem (show z ∈ Set.Ioc 0 (B - c) from ⟨hz0, hzB⟩)]
        refine (measure_mono fun ω hω => ?_).trans (hA (c + z) (by linarith))
        have hlt : z < max 0 (min B (V ω) - c) := hω
        rcases lt_max_iff.1 hlt with h | h
        · exact absurd h (not_lt.2 hz0.le)
        · exact lt_of_lt_of_le (by linarith) (min_le_right B (V ω))
      · have hempty : {ω | z < max 0 (min B (V ω) - c)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω hω => by
            have hlt : z < max 0 (min B (V ω) - c) := hω
            rcases lt_max_iff.1 hlt with h | h
            · exact absurd h (not_lt.2 hz0.le)
            · linarith [min_le_left B (V ω)]
        rw [hempty, measure_empty]
        exact zero_le
  have hcalc : ∫ z in Set.Ioc 0 (B - c), A * Real.exp (-θ * (c + z))
      = A / θ * (Real.exp (-θ * c) - Real.exp (-θ * B)) := by
    have hderiv : ∀ z ∈ Set.uIcc 0 (B - c),
        HasDerivAt (fun z => -(A / θ) * Real.exp (-θ * (c + z))) (A * Real.exp (-θ * (c + z))) z :=
      fun z _ => by
        have h1 : HasDerivAt (fun z : ℝ => -θ * (c + z)) (-θ * 1) z :=
          ((hasDerivAt_id z).const_add c).const_mul (-θ)
        refine (h1.exp.const_mul (-(A / θ))).congr_deriv ?_
        field_simp
    rw [← intervalIntegral.integral_of_le (sub_nonneg.2 hcB),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _), add_zero, add_sub_cancel]
    ring
  rw [lintegral_congr hmax, lintegral_eq_lintegral_meas_lt P
    (f := fun ω => max 0 (min B (V ω) - c)) (ae_of_all _ fun _ => le_max_left _ _)
    (aemeasurable_const.max ((aemeasurable_const.min hV).sub_const c))]
  refine (setLIntegral_mono' measurableSet_Ioi htail).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator measurableSet_Ioc, ← hcalc, ← ofReal_integral_eq_lintegral_ofReal
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self)
    (ae_of_all _ fun _ => mul_nonneg hA0 (Real.exp_pos _).le)]

/-- **The backlog tail from an exponential one** (`measure_backlogM_gt_le_of_tail`): if the tail of
the backlog is at most `A e^(-θ z)` for `z ≥ 0`, it is at most `rate` times the mean excess of one
length over `B`, plus `A (rate (M - 1) / θ) e^(-θ B)`. -/
theorem measure_backlogM_gt_le_of_tail (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hstab : rate * (M - 1) ≤ θ) (t : ℝ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ z, 0 ≤ z → P {ω | z < backlogM (X ω) t} ≤ ENNReal.ofReal (A * Real.exp (-θ * z)))
    {B : ℝ} (hB : 0 ≤ B) :
    P {ω | B < backlogM (X ω) t} ≤ ENNReal.ofReal rate * (∫⁻ y, ENNReal.ofReal (y - B) ∂μ)
      + ENNReal.ofReal (A * (rate * (M - 1) / θ) * Real.exp (-θ * B)) := by
  have : IsProbabilityMeasure P := hX.prob
  have : IsProbabilityMeasure μ := hμ.prob
  have hθ := hμ.θ_pos
  have hM1 : 0 ≤ M - 1 := sub_nonneg.2 hμ.one_le_M
  have hAe : 0 ≤ A / θ * Real.exp (-θ * B) :=
    mul_nonneg (div_nonneg hA0 hθ.le) (Real.exp_pos _).le
  have hnn : ∀ᵐ y ∂μ, 0 ≤ y := by
    rw [ae_iff]
    simpa [Set.Iio] using hμ.nonneg
  -- The part of a length `y` that lies above `B`.
  have hpart : ∀ y, 0 ≤ y → ∫⁻ ω, ENNReal.ofReal (min B (backlogM (X ω) t) - (B - y)) ∂P
      ≤ ENNReal.ofReal (y - B)
        + ENNReal.ofReal (A / θ * Real.exp (-θ * B)) * ENNReal.ofReal (Real.exp (θ * y) - 1) :=
    fun y hy => by
      have hc : max 0 (B - y) ≤ B := max_le hB (by linarith)
      have hsplit : ∀ ω, ENNReal.ofReal (min B (backlogM (X ω) t) - (B - y))
          ≤ ENNReal.ofReal (y - B)
            + ENNReal.ofReal (min B (backlogM (X ω) t) - max 0 (B - y)) := fun ω => by
        rcases le_total 0 (B - y) with h | h
        · rw [max_eq_right h]
          exact le_add_self
        · rw [max_eq_left h]
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
          linarith
      refine (lintegral_mono hsplit).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      refine add_le_add le_rfl ((lintegral_min_sub_le (hX.aemeasurable_backlogM t) hθ hA0 hA
        (le_max_left _ _) hc).trans ?_)
      rw [← ENNReal.ofReal_mul hAe]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-θ * max 0 (B - y)) ≤ Real.exp (-θ * B) * Real.exp (θ * y) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [le_max_right 0 (B - y)])
      rw [mul_assoc, mul_sub (Real.exp (-θ * B)), mul_one]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hexp _) (div_nonneg hA0 hθ.le)
  have hmgf : ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y) - 1) ∂μ ≤ ENNReal.ofReal (M - 1) := by
    have hint : Integrable (fun y => Real.exp (θ * y) - 1) μ :=
      hμ.integrable.sub (integrable_const 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (by
      filter_upwards [hnn] with y hy
      exact sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le hy)))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_sub hμ.integrable (integrable_const 1), integral_const, probReal_univ, one_smul]
    linarith [hμ.mgf_le]
  refine (measure_backlogM_gt_le_lintegral hX hμ hstab t hB).trans ?_
  calc ENNReal.ofReal rate
        * ∫⁻ y, ∫⁻ ω, ENNReal.ofReal (min B (backlogM (X ω) t) - (B - y)) ∂P ∂μ
      ≤ ENNReal.ofReal rate * ∫⁻ y, (ENNReal.ofReal (y - B)
          + ENNReal.ofReal (A / θ * Real.exp (-θ * B))
            * ENNReal.ofReal (Real.exp (θ * y) - 1)) ∂μ :=
        mul_le_mul' le_rfl (lintegral_mono_ae (hnn.mono hpart))
    _ ≤ ENNReal.ofReal rate * ((∫⁻ y, ENNReal.ofReal (y - B) ∂μ)
          + ENNReal.ofReal (A / θ * Real.exp (-θ * B)) * ENNReal.ofReal (M - 1)) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
        exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hmgf))
    _ = _ := by
        rw [mul_add, ← ENNReal.ofReal_mul hAe, ← ENNReal.ofReal_mul hX.rate_nonneg]
        congr 2
        ring

/-- **The backlog tail with the load as prefactor** (`measure_backlogM_gt_le_of_load`): if the mean
excess of one length over every `B ≥ 0` is at most `τ e^(-θ B)` and `rate (M - 1) < θ`, the
probability of a backlog above `B` is at most `ρ / (1 - b) · e^(-θ B)` for `ρ = rate τ` and
`b = rate (M - 1) / θ`. For lengths of exponentials and `τ` their mean, `ρ` is the load. -/
theorem measure_backlogM_gt_le_of_load (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hT : ∀ B, 0 ≤ B → ∫⁻ y, ENNReal.ofReal (y - B) ∂μ ≤ ENNReal.ofReal (τ * Real.exp (-θ * B)))
    (hload : rate * (M - 1) < θ) (t : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | B < backlogM (X ω) t}
      ≤ ENNReal.ofReal (rate * τ / (1 - rate * (M - 1) / θ) * Real.exp (-θ * B)) := by
  have hr := hX.rate_nonneg
  have hθ := hμ.θ_pos
  have hM1 : 0 ≤ M - 1 := sub_nonneg.2 hμ.one_le_M
  set a := rate * τ with ha
  set b := rate * (M - 1) / θ with hb
  have ha0 : 0 ≤ a := mul_nonneg hr hτ0
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg hr hM1) hθ.le
  have hb1 : b < 1 := by rwa [hb, div_lt_one hθ]
  have hden : 0 < 1 - b := by linarith
  set Z := a / (1 - b) with hZ
  have hZ0 : 0 ≤ Z := div_nonneg ha0 hden.le
  have hZfix : a + Z * b = Z := by
    rw [hZ]
    field_simp
    ring
  have hpow : ∀ n : ℕ, 0 ≤ b ^ n ∧ b ^ n ≤ 1 := fun n =>
    ⟨pow_nonneg hb0 n, pow_le_one₀ hb0 hb1.le⟩
  -- The prefactors `Z + b^n (1 - Z)` from the Cramér–Lundberg bound on.
  have hiter : ∀ n : ℕ, ∀ z, 0 ≤ z → P {ω | z < backlogM (X ω) t}
      ≤ ENNReal.ofReal ((Z + b ^ n * (1 - Z)) * Real.exp (-θ * z)) := fun n => by
    induction n with
    | zero =>
      intro z hz
      simpa using measure_backlogM_gt_le_of_subExp hX hμ hload.le t hz
    | succ n ih =>
      intro z hz
      have hA0 : 0 ≤ Z + b ^ n * (1 - Z) := by nlinarith [(hpow n).1, (hpow n).2]
      refine (measure_backlogM_gt_le_of_tail hX hμ hload.le t hA0 ih hz).trans ?_
      refine (add_le_add (mul_le_mul' le_rfl (hT z hz)) le_rfl).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add
        (mul_nonneg hr (mul_nonneg hτ0 (Real.exp_pos _).le))
        (mul_nonneg (mul_nonneg hA0 hb0) (Real.exp_pos _).le)]
      congr 1
      rw [← mul_assoc, ← ha, ← add_mul]
      congr 1
      rw [pow_succ]
      linear_combination hZfix
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((Z + b ^ n * (1 - Z)) * Real.exp (-θ * B)))
      atTop (𝓝 (ENNReal.ofReal ((Z + 0 * (1 - Z)) * Real.exp (-θ * B)))) :=
    ENNReal.tendsto_ofReal ((tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).mul_const _)).mul_const _)
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => hiter n B hB

/-- **The backlog tail from the mean excess of one length** (`measure_backlogM_gt_le_add_of_load`):
under the conditions of `measure_backlogM_gt_le_of_load`, the probability of a backlog above `B ≥ 0`
is at most `rate` times the mean excess of one length over `B`, the case of one episode, plus
`ρ / (1 - b) · b e^(-θ B)` for two or more. -/
theorem measure_backlogM_gt_le_add_of_load (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hT : ∀ B, 0 ≤ B → ∫⁻ y, ENNReal.ofReal (y - B) ∂μ ≤ ENNReal.ofReal (τ * Real.exp (-θ * B)))
    (hload : rate * (M - 1) < θ) (t : ℝ) {B T : ℝ} (hB : 0 ≤ B) (hT0 : 0 ≤ T)
    (hTB : ∫⁻ y, ENNReal.ofReal (y - B) ∂μ ≤ ENNReal.ofReal T) :
    P {ω | B < backlogM (X ω) t} ≤ ENNReal.ofReal (rate * T
      + rate * τ / (1 - rate * (M - 1) / θ) * (rate * (M - 1) / θ) * Real.exp (-θ * B)) := by
  have hr := hX.rate_nonneg
  have hθ := hμ.θ_pos
  have hM1 : 0 ≤ M - 1 := sub_nonneg.2 hμ.one_le_M
  have hb1 : rate * (M - 1) / θ < 1 := by rwa [div_lt_one hθ]
  have hZ0 : 0 ≤ rate * τ / (1 - rate * (M - 1) / θ) :=
    div_nonneg (mul_nonneg hr hτ0) (by linarith)
  refine (measure_backlogM_gt_le_of_tail hX hμ hload.le t hZ0
    (fun z hz => measure_backlogM_gt_le_of_load hX hμ hτ0 hT hload t hz) hB).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hr hT0) (mul_nonneg (mul_nonneg hZ0
    (div_nonneg (mul_nonneg hr hM1) hθ.le)) (Real.exp_pos _).le), ENNReal.ofReal_mul (q := T) hr]
  exact add_le_add (mul_le_mul' le_rfl hTB) le_rfl

/-- **The mean excess of a law with a tail of exponentials** (`lintegral_excess_le_of_exp_sum`): if
`μ (x, ∞) ≤ ∑ w i e^(-lam i x)` for `x ≥ 0`, the mean excess over `B ≥ 0` is at most
`∑ w i / lam i · e^(-lam i B)`. -/
theorem lintegral_excess_le_of_exp_sum {ι : Type*} (s : Finset ι) {w lam : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hlam : ∀ i ∈ s, 0 < lam i)
    (hμ : ∀ x, 0 ≤ x → μ (Set.Ioi x) ≤ ENNReal.ofReal (∑ i ∈ s, w i * Real.exp (-lam i * x)))
    {B : ℝ} (hB : 0 ≤ B) :
    ∫⁻ y, ENNReal.ofReal (y - B) ∂μ
      ≤ ENNReal.ofReal (∑ i ∈ s, w i / lam i * Real.exp (-lam i * B)) := by
  have hmax : ∀ y : ℝ, ENNReal.ofReal (y - B) = ENNReal.ofReal (max 0 (y - B)) := fun y => by
    rcases le_total 0 (y - B) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  have hw0 : ∀ i ∈ s, 0 ≤ w i * Real.exp (-lam i * B) := fun i hi =>
    mul_nonneg (hw i hi) (Real.exp_pos _).le
  have htail : ∀ z ∈ Set.Ioi (0 : ℝ), μ {y | z < max 0 (y - B)}
      ≤ ∑ i ∈ s, ENNReal.ofReal (w i * Real.exp (-lam i * B))
        * ENNReal.ofReal (Real.exp (-lam i * z)) := fun z hz => by
    have hz0 : 0 < z := hz
    have hset : {y : ℝ | z < max 0 (y - B)} ⊆ Set.Ioi (B + z) := fun y hy => by
      rcases lt_max_iff.1 (show z < max 0 (y - B) from hy) with h | h
      · exact absurd h (not_lt.2 hz0.le)
      · exact Set.mem_Ioi.2 (by linarith)
    refine (measure_mono hset).trans ((hμ (B + z) (by linarith)).trans_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg (hw i hi) (Real.exp_pos _).le]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← ENNReal.ofReal_mul (hw0 i hi), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  rw [lintegral_congr hmax, lintegral_eq_lintegral_meas_lt μ (f := fun y => max 0 (y - B))
    (ae_of_all _ fun _ => le_max_left _ _) (by fun_prop)]
  refine (setLIntegral_mono' measurableSet_Ioi htail).trans ?_
  rw [lintegral_finsetSum _ fun i _ => by fun_prop, ENNReal.ofReal_sum_of_nonneg fun i hi =>
    mul_nonneg (div_nonneg (hw i hi) (hlam i hi).le) (Real.exp_pos _).le]
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioi_exp_neg (hlam i hi),
    ← ENNReal.ofReal_mul (hw0 i hi), mul_zero, Real.exp_zero]
  congr 1
  ring

end LoadTails

/-! ### A positive backlog at two times -/

section TwoTimes

variable {Ω : Type*} [MeasurableSpace Ω] {rate : ℝ} {μ : Measure ℝ}
  {X : Ω → ℝ → ℝ} {P : Measure Ω}

/-- **An episode begins in an interval** (`measure_increment_pos_le`): the path grows over
`(t, t + s]` with probability at most `1 - e^(-rate s)`. -/
theorem measure_increment_pos_le (hX : EpisodeProcess rate μ X P) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P {ω | 0 < X ω (t + s) - X ω t} ≤ ENNReal.ofReal (1 - Real.exp (-(rate * s))) := by
  have := hX.prob
  have hlaw := hX.law t (t + s) (by linarith)
  rw [add_sub_cancel_left] at hlaw
  have hzero : ENNReal.ofReal (Real.exp (-(rate * s))) ≤ P {ω | X ω (t + s) - X ω t = 0} := by
    rw [show {ω | X ω (t + s) - X ω t = 0} = (fun ω => X ω (t + s) - X ω t) ⁻¹' ({0} : Set ℝ)
          from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
      hlaw.map_eq, pauseLaw, Measure.sum_apply _ (measurableSet_singleton 0)]
    refine le_trans ?_ (le_tsum _ 0)
    rw [smul_apply, smul_eq_mul, poissonMeasure_singleton, sumLaw,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, mul_one,
      Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hs)]
    simp
  have hsub : {ω | 0 < X ω (t + s) - X ω t} ⊆ {ω | X ω (t + s) - X ω t = 0}ᶜ :=
    fun _ h => ne_of_gt h
  have hnm : NullMeasurableSet {ω | X ω (t + s) - X ω t = 0} P :=
    hlaw.aemeasurable.nullMeasurable (measurableSet_singleton 0)
  calc P {ω | 0 < X ω (t + s) - X ω t}
      ≤ P {ω | X ω (t + s) - X ω t = 0}ᶜ := measure_mono hsub
    _ = 1 - P {ω | X ω (t + s) - X ω t = 0} := prob_compl_eq_one_sub₀ hnm
    _ ≤ 1 - ENNReal.ofReal (Real.exp (-(rate * s))) := tsub_le_tsub_left hzero 1
    _ = ENNReal.ofReal (1 - Real.exp (-(rate * s))) := by
        rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]

/-- **A positive backlog at two times** (`measure_two_backlogM_pos_le`): the backlog is positive at
`t` and at `t' ≥ t + s` with probability at most that of a backlog above `s`, plus that of a
positive backlog times `1 - e^(-rate s)`, the probability that an episode begins in the last `s`
before `t'`. The second term also covers an episode that begins while an earlier one still runs: the
lengths add up, so the backlog at `t + s` can be positive although the backlog at `t` is below `s`
and the episodes that begin after `t` would by themselves be over by then. -/
theorem measure_two_backlogM_pos_le (hX : EpisodeProcess rate μ X P) {t t' s : ℝ} (hs : 0 ≤ s)
    (ht : t + s ≤ t') :
    P {ω | 0 < backlogM (X ω) t ∧ 0 < backlogM (X ω) t'}
      ≤ P {ω | s < backlogM (X ω) t}
        + P {ω | 0 < backlogM (X ω) t} * ENNReal.ofReal (1 - Real.exp (-(rate * s))) := by
  have hcover : {ω | 0 < backlogM (X ω) t ∧ 0 < backlogM (X ω) t'}
      ⊆ {ω | s < backlogM (X ω) (t' - s)} ∪ ((fun ω => backlogM (X ω) t) ⁻¹' Set.Ioi 0
        ∩ (fun ω => X ω (t' - s + s) - X ω (t' - s)) ⁻¹' Set.Ioi 0) := fun ω ⟨h₀, h₁⟩ => by
    have hle := backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω) (t' - s) hs
    have hI : 0 ≤ X ω (t' - s + s) - X ω (t' - s) := sub_nonneg.2 (hX.monotone ω (by linarith))
    rcases hI.eq_or_lt with h | h
    · refine Or.inl ?_
      by_contra hnot
      have hV : backlogM (X ω) (t' - s) ≤ s := not_lt.1 hnot
      rw [← h, max_eq_left (by linarith), sub_add_cancel] at hle
      linarith
    · exact Or.inr ⟨h₀, h⟩
  have hshift : P {ω | s < backlogM (X ω) (t' - s)} = P {ω | s < backlogM (X ω) t} :=
    (identDistrib_backlogM hX (t' - s) t).measure_mem_eq (s := Set.Ioi s) measurableSet_Ioi
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add hshift.le ?_))
  rw [(indepFun_backlogM_later_increment hX (show t ≤ t' - s by linarith)
    hs).measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi]
  exact mul_le_mul' le_rfl (measure_increment_pos_le hX (t' - s) hs)

/-- **A positive backlog at all attempts** (`measure_forall_backlogM_pos_le`): the backlog is
positive at all of `K ≥ 1` times, the last at least `s` after the first, with at most the
probability of `measure_two_backlogM_pos_le` for the first and the last. -/
theorem measure_forall_backlogM_pos_le (hX : EpisodeProcess rate μ X P) {K : ℕ} (hK : 1 ≤ K)
    {t : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s) (ht : t 0 + s ≤ t (K - 1)) :
    P {ω | ∀ i < K, 0 < backlogM (X ω) (t i)}
      ≤ P {ω | s < backlogM (X ω) (t 0)}
        + P {ω | 0 < backlogM (X ω) (t 0)} * ENNReal.ofReal (1 - Real.exp (-(rate * s))) := by
  have hsub : {ω | ∀ i < K, 0 < backlogM (X ω) (t i)}
      ⊆ {ω | 0 < backlogM (X ω) (t 0) ∧ 0 < backlogM (X ω) (t (K - 1))} := fun ω hω =>
    ⟨hω 0 (by omega), hω (K - 1) (by omega)⟩
  exact (measure_mono hsub).trans (measure_two_backlogM_pos_le hX hs ht)

end TwoTimes

/-! ## Section 4 — Budget-aware urgency-driven Fast ARQ recovery (`FastArqDrain`) -/

section FastArqDrain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Configuration of a budget-aware, urgency-driven Fast Automatic Repeat reQuest (ARQ)
transport policy piggybacking up to `retxPerHandover ≥ 1` oldest missing blocks per
handover under negative acknowledgment (NACK) bitmaps every `nackPeriod ≥ 1` blocks. -/
structure FastArqConfig where
  /-- Capture block period `Δ_blk = blockSize / rate` (seconds). -/
  blockPeriod : ℝ
  blockPeriod_pos : 0 < blockPeriod
  /-- Retransmitted blocks piggybacked per handover (`K_retx ≥ 1`). -/
  retxPerHandover : ℕ
  retxPerHandover_pos : 0 < retxPerHandover
  /-- Receiver NACK bitmap cadence in blocks (`nackPeriod ≥ 1`). -/
  nackPeriod : ℕ
  nackPeriod_pos : 0 < nackPeriod
  /-- Round-trip propagation and feedback turn-around time `RTT` (seconds). -/
  rtt : ℝ
  rtt_nonneg : 0 ≤ rtt

/-- Computable urgency-driven Fast ARQ batch selector: emits up to `K` oldest missing blocks. -/
def fastArqNextBatch (K : ℕ) (missing : List ℕ) : List ℕ := missing.take K

/-- One handover step of the urgency-driven Fast ARQ queue: removes the transmitted batch. -/
def fastArqStep (K : ℕ) (missing : List ℕ) : List ℕ := missing.drop K

/-- Queue state after `steps` consecutive handovers under `K` retransmissions per handover. -/
def fastArqIter (K : ℕ) (missing : List ℕ) : ℕ → List ℕ
  | 0 => missing
  | s + 1 => fastArqStep K (fastArqIter K missing s)

/-- Iterating `fastArqStep K` for `steps` handovers drops `steps * K` blocks from the queue. -/
theorem fastArqIter_eq (K : ℕ) (missing : List ℕ) (steps : ℕ) :
    fastArqIter K missing steps = missing.drop (steps * K) := by
  induction steps with
  | zero => simp [fastArqIter]
  | succ s ih => simp only [fastArqIter, fastArqStep, ih, List.drop_drop, Nat.succ_mul]

/-- Each Fast ARQ handover transmits at most `K` retransmitted blocks. -/
theorem fastArq_batch_size_le (K : ℕ) (missing : List ℕ) :
    (fastArqNextBatch K missing).length ≤ K := by simp [fastArqNextBatch]

/-- **Frame-budget admission:** if `(1 + K_retx) * rate ≤ framesBudget`, then one fresh block
plus `fastArqNextBatch K_retx` stays within `framesBudget` frames per second. -/
theorem fastArq_frames_per_sec_le (cfg : FastArqConfig) {rate framesBudget : ℝ}
    (hrate : 0 ≤ rate) (missing : List ℕ)
    (hbudget : (1 + (cfg.retxPerHandover : ℝ)) * rate ≤ framesBudget) :
    (1 + ((fastArqNextBatch cfg.retxPerHandover missing).length : ℝ)) * rate ≤ framesBudget := by
  have hlen : ((fastArqNextBatch cfg.retxPerHandover missing).length : ℝ)
      ≤ (cfg.retxPerHandover : ℝ) := by
    exact_mod_cast fastArq_batch_size_le cfg.retxPerHandover missing
  exact (mul_le_mul_of_nonneg_right (by linarith) hrate).trans hbudget

/-- **Exact scheduling step:** for `K ≥ 1` and `i < missing.length`, `missing[i]` is transmitted
in the Fast ARQ batch at handover step `i / K`. -/
theorem fastArq_sched_in_batch {K : ℕ} (hK : 0 < K) (missing : List ℕ) {i : ℕ}
    (hi : i < missing.length) :
    missing[i] ∈ fastArqNextBatch K (fastArqIter K missing (i / K)) := by
  rw [fastArqIter_eq, fastArqNextBatch]
  have hdiv : i / K * K + i % K = i := by rw [mul_comm]; exact Nat.div_add_mod i K
  have hlt : i % K < ((missing.drop (i / K * K)).take K).length := by
    rw [List.length_take, List.length_drop]; exact lt_min (Nat.mod_lt i hK) (by omega)
  rw [show missing[i] = ((missing.drop (i / K * K)).take K)[i % K]'hlt by
    rw [List.getElem_take, List.getElem_drop]; congr 1; exact hdiv.symm]
  exact List.getElem_mem hlt

/-- **Complete queue drain:** after `steps` handovers with `missing.length ≤ steps * K`,
every missing block has been scheduled (`fastArqIter K missing steps = []`). -/
theorem fastArq_drain_complete (K : ℕ) (missing : List ℕ) {steps : ℕ}
    (hsteps : missing.length ≤ steps * K) :
    fastArqIter K missing steps = [] := by
  rw [fastArqIter_eq]; exact List.drop_eq_nil_of_le hsteps

/-- Total deterministic drain time for `N_drop` consecutive blocks dropped during an outage
of duration `D`: `D + nackPeriod * Δ_blk + RTT + (N_drop / K_retx) * Δ_blk`. -/
def fastArqDrainTime (cfg : FastArqConfig) (D : ℝ) (N_drop : ℕ) : ℝ :=
  D + (cfg.nackPeriod : ℝ) * cfg.blockPeriod + cfg.rtt
    + (N_drop : ℝ) / (cfg.retxPerHandover : ℝ) * cfg.blockPeriod

/-- **Deterministic Outage-Drain Theorem (`fastArq_drain_time_le`):**
every dropped block `i < N_drop` is scheduled on handover `i / K_retx` and delivered within
`D + nackPeriod * Δ_blk + RTT + (N_drop / K_retx) * Δ_blk`. -/
theorem fastArq_drain_time_le (cfg : FastArqConfig) {D nackWait d_rev d_fwd : ℝ}
    {N_drop i : ℕ} (hi : i < N_drop)
    (hnack : nackWait ≤ (cfg.nackPeriod : ℝ) * cfg.blockPeriod)
    (hrtt : d_rev + d_fwd ≤ cfg.rtt) :
    D + nackWait + d_rev + ((i / cfg.retxPerHandover : ℕ) : ℝ) * cfg.blockPeriod + d_fwd
      ≤ fastArqDrainTime cfg D N_drop := by
  have hKpos : (0 : ℝ) < (cfg.retxPerHandover : ℝ) := by exact_mod_cast cfg.retxPerHandover_pos
  have hdiv : ((i / cfg.retxPerHandover : ℕ) : ℝ) ≤ (N_drop : ℝ) / (cfg.retxPerHandover : ℝ) := by
    rw [le_div_iff₀ hKpos]; exact_mod_cast (Nat.div_mul_le_self i cfg.retxPerHandover).trans hi.le
  unfold fastArqDrainTime; linarith [mul_le_mul_of_nonneg_right hdiv cfg.blockPeriod_pos.le]

/-- **Duration-only outage-drain corollary (`fastArq_drain_time_le_of_ceil`):**
when `N_drop ≤ ⌈D / Δ_blk⌉₊`,
`fastArqDrainTime cfg D N_drop ≤ D * (1 + 1 / K_retx) + RTT + (nackPeriod + 1 / K_retx) * Δ_blk`. -/
theorem fastArq_drain_time_le_of_ceil (cfg : FastArqConfig) {D : ℝ} (hD : 0 ≤ D)
    {N_drop : ℕ} (hN : N_drop ≤ ⌈D / cfg.blockPeriod⌉₊) :
    fastArqDrainTime cfg D N_drop
      ≤ D * (1 + 1 / (cfg.retxPerHandover : ℝ)) + cfg.rtt
        + ((cfg.nackPeriod : ℝ) + 1 / (cfg.retxPerHandover : ℝ)) * cfg.blockPeriod := by
  have hKpos : (0 : ℝ) < (cfg.retxPerHandover : ℝ) := by exact_mod_cast cfg.retxPerHandover_pos
  have hNreal : (N_drop : ℝ) ≤ D / cfg.blockPeriod + 1 :=
    (show (N_drop : ℝ) ≤ (⌈D / cfg.blockPeriod⌉₊ : ℝ) by exact_mod_cast hN).trans
      (Nat.ceil_lt_add_one (div_nonneg hD cfg.blockPeriod_pos.le)).le
  have hdrain := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hNreal hKpos.le) cfg.blockPeriod_pos.le
  rw [show (D / cfg.blockPeriod + 1) / (cfg.retxPerHandover : ℝ) * cfg.blockPeriod
      = D * (1 / (cfg.retxPerHandover : ℝ)) + (1 / (cfg.retxPerHandover : ℝ)) * cfg.blockPeriod by
        field_simp [cfg.blockPeriod_pos.ne', hKpos.ne']] at hdrain
  unfold fastArqDrainTime; linarith

/-- Increasing `retxPerHandover` monotonically reduces `fastArqDrainTime`. -/
theorem fastArq_drain_time_mono_retx (cfg₁ cfg₂ : FastArqConfig) (D : ℝ) (N_drop : ℕ)
    (hblk : cfg₁.blockPeriod = cfg₂.blockPeriod) (hnack : cfg₁.nackPeriod = cfg₂.nackPeriod)
    (hrtt : cfg₁.rtt = cfg₂.rtt) (hK : cfg₁.retxPerHandover ≤ cfg₂.retxPerHandover) :
    fastArqDrainTime cfg₂ D N_drop ≤ fastArqDrainTime cfg₁ D N_drop := by
  unfold fastArqDrainTime; rw [hblk, hnack, hrtt]
  have hK1 : (0 : ℝ) < (cfg₁.retxPerHandover : ℝ) := by exact_mod_cast cfg₁.retxPerHandover_pos
  have hKle : (cfg₁.retxPerHandover : ℝ) ≤ (cfg₂.retxPerHandover : ℝ) := by exact_mod_cast hK
  linarith [mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N_drop) hK1 hKle) cfg₂.blockPeriod_pos.le]

/-- As the retransmission frame budget `K_retx → ∞`, the Fast ARQ drain overhead vanishes. -/
theorem fastArq_drain_overhead_tendsto_zero (N_drop : ℕ) (Δ_blk : ℝ) :
    Tendsto (fun K : ℕ => (N_drop : ℝ) / (K : ℝ) * Δ_blk) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (N_drop : ℝ)).mul_const
      Δ_blk

/-- Duration of one Fast ARQ retransmission round: `RTT + nackPeriod * Δ_blk + drainSlack`. -/
def fastArqRoundTime (cfg : FastArqConfig) (drainSlack : ℝ) : ℝ :=
  cfg.rtt + (cfg.nackPeriod : ℝ) * cfg.blockPeriod + drainSlack

/-- Number of independent Fast ARQ attempts `R_att := ⌊δ / Δ_round⌋₊` fitting inside slack `δ`. -/
def fastArqRounds (δ Δ_round : ℝ) : ℕ := ⌊δ / Δ_round⌋₊

/-- Every attempt `i < fastArqRounds δ Δ_round` arrives within playout deadline `B_causal + δ`. -/
theorem fastArq_attempt_arrival_le {B_causal causalDelay δ Δ_round : ℝ}
    (hδ : 0 ≤ δ) (hΔ : 0 < Δ_round) (hc : causalDelay ≤ B_causal)
    {i : ℕ} (hi : i < fastArqRounds δ Δ_round) :
    causalDelay + ((i + 1 : ℕ) : ℝ) * Δ_round ≤ B_causal + δ := by
  linarith [(le_div_iff₀ hΔ).mp ((Nat.cast_le.mpr hi).trans (Nat.floor_le (div_nonneg hδ hΔ.le)))]

/-- Joint probability that `m` mutually independent Bernoulli(`q`) attempts all fail is
at most `ofReal (q ^ m)`. -/
theorem indep_all_drops_le [IsProbabilityMeasure P] {m : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {drop : Fin m → Ω → Bool} (hind : iIndepFun drop P)
    (hdrop : ∀ i : Fin m, P {ω | drop i ω = true} ≤ ENNReal.ofReal q) :
    P (⋂ i : Fin m, {ω | drop i ω = true}) ≤ ENNReal.ofReal (q ^ m) := by
  rw [show (⋂ i : Fin m, {ω | drop i ω = true})
      = ⋂ i ∈ (Finset.univ : Finset (Fin m)), drop i ⁻¹' {true} by ext ω; simp,
    hind.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_singleton true)]
  exact (Finset.prod_le_prod fun i _ => hdrop i).trans_eq (by simp [ENNReal.ofReal_pow hq])

/-- **Multi-Attempt Bernoulli-Loss + Outage Recovery Tail Bound (`fastArq_miss_prob_le`):**
for playout buffer `L_buf = B_causal + δ` and `R_att := fastArqRounds δ Δ_round` independent
Bernoulli(`q`) rounds,
`P missed ≤ P {ω | B_causal < causalDelay ω} + ofReal (q ^ R_att) + P retxBlocked`. -/
theorem fastArq_miss_prob_le [IsProbabilityMeasure P] {B_causal δ Δ_round q : ℝ} (hq : 0 ≤ q)
    {causalDelay : Ω → ℝ} {missed retxBlocked : Set Ω}
    {drop : Fin (fastArqRounds δ Δ_round) → Ω → Bool}
    (hind : iIndepFun drop P)
    (hdrop : ∀ i, P {ω | drop i ω = true} ≤ ENNReal.ofReal q)
    (hrec : ∀ ω, causalDelay ω ≤ B_causal → ω ∉ retxBlocked →
      (∃ i : Fin (fastArqRounds δ Δ_round), drop i ω = false) → ω ∉ missed) :
    P missed ≤ P {ω | B_causal < causalDelay ω}
      + ENNReal.ofReal (q ^ fastArqRounds δ Δ_round) + P retxBlocked := by
  have hcover : missed ⊆ {ω | B_causal < causalDelay ω}
      ∪ (⋂ i : Fin (fastArqRounds δ Δ_round), {ω | drop i ω = true}) ∪ retxBlocked := fun ω hω => by
    by_cases hc : B_causal < causalDelay ω
    · exact Or.inl (Or.inl hc)
    · by_cases hb : ω ∈ retxBlocked
      · exact Or.inr hb
      · exact Or.inl (Or.inr (Set.mem_iInter.mpr fun i => by
          by_contra hne; exact hrec ω (not_lt.mp hc) hb ⟨i, by cases h : drop i ω <;> simp_all⟩ hω))
  refine ((measure_mono hcover).trans (measure_union_le _ _)).trans ?_
  gcongr; exact (measure_union_le _ _).trans (by gcongr; exact indep_all_drops_le hq hind hdrop)

/-- **End-to-end continuous sub-exponential Fast ARQ miss bound
(`fastArq_miss_prob_le_of_subExp`):** instantiates `fastArq_miss_prob_le` with an
`EpisodeProcess` satisfying `SubExpLaw μ θ M`. -/
theorem fastArq_miss_prob_le_of_subExp {rate θ M B_causal B_retx δ Δ_round q : ℝ} {μ : Measure ℝ}
    {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hstab : rate * (M - 1) ≤ θ) (t : ℝ) (hB : 0 ≤ B_causal) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    {missed : Set Ω} {drop : Fin (fastArqRounds δ Δ_round) → Ω → Bool}
    (hind : iIndepFun drop P) (hdrop : ∀ i, P {ω | drop i ω = true} ≤ ENNReal.ofReal q)
    (hrec : ∀ ω, backlogM (X ω) t ≤ B_causal → X ω (t + δ) - X ω t ≤ B_retx →
      (∃ i : Fin (fastArqRounds δ Δ_round), drop i ω = false) → ω ∉ missed) :
    P missed ≤ ENNReal.ofReal (Real.exp (-θ * B_causal))
      + ENNReal.ofReal (q ^ fastArqRounds δ Δ_round)
      + ENNReal.ofReal (Real.exp (rate * δ * (M - 1) - θ * B_retx)) := by
  have : IsProbabilityMeasure P := hX.prob
  refine (fastArq_miss_prob_le (B_causal := B_causal) (δ := δ) (Δ_round := Δ_round) hq
    (causalDelay := fun ω => backlogM (X ω) t) (retxBlocked := {ω | B_retx < X ω (t + δ) - X ω t})
    hind hdrop fun ω hc hb hex => hrec ω hc (not_lt.mp hb) hex).trans ?_
  gcongr
  · exact measure_backlogM_gt_le_of_subExp hX hμ hstab t hB
  · exact measure_inc_gt_le_of_subExp hX hμ t hδ B_retx

/-- **Budget monotonicity of Fast ARQ:** increasing `K_retx` (smaller `drainSlack`) or
tightening `nackPeriod` increases `fastArqRounds` and shrinks `q ^ fastArqRounds`. -/
theorem fastArq_rounds_mono_budget {cfg₁ cfg₂ : FastArqConfig} {drain₁ drain₂ δ q : ℝ}
    (hblk : cfg₁.blockPeriod = cfg₂.blockPeriod) (hrtt : cfg₁.rtt = cfg₂.rtt)
    (hnack : cfg₂.nackPeriod ≤ cfg₁.nackPeriod) (hdrain : drain₂ ≤ drain₁)
    (hΔ₂ : 0 < fastArqRoundTime cfg₂ drain₂) (hδ : 0 ≤ δ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    fastArqRounds δ (fastArqRoundTime cfg₁ drain₁)
      ≤ fastArqRounds δ (fastArqRoundTime cfg₂ drain₂)
    ∧ q ^ fastArqRounds δ (fastArqRoundTime cfg₂ drain₂)
      ≤ q ^ fastArqRounds δ (fastArqRoundTime cfg₁ drain₁) := by
  have hfl := Nat.floor_mono (div_le_div_of_nonneg_left hδ hΔ₂
    (show fastArqRoundTime cfg₂ drain₂ ≤ fastArqRoundTime cfg₁ drain₁ by
      unfold fastArqRoundTime; rw [hblk, hrtt]
      have hn : (cfg₂.nackPeriod : ℝ) ≤ (cfg₁.nackPeriod : ℝ) := by exact_mod_cast hnack
      linarith [mul_le_mul_of_nonneg_right hn cfg₂.blockPeriod_pos.le]))
  exact ⟨hfl, pow_le_pow_of_le_one hq0 hq1 hfl⟩

/-- **Proactive repetition budget admission:** `k_rep` immediate copies use `k_rep * rate`
frames/sec, fitting inside any budget `(k_rep + 1) * rate ≤ framesBudget`. -/
theorem proactive_repeat_budget_ok {k_rep : ℕ} {rate framesBudget : ℝ}
    (hrate : 0 ≤ rate) (hbudget : ((k_rep : ℝ) + 1) * rate ≤ framesBudget) :
    (k_rep : ℝ) * rate ≤ framesBudget :=
  (mul_le_mul_of_nonneg_right (by linarith) hrate).trans hbudget

/-- **Proactive Repetition Helper (`proactive_repeat_miss_le`):**
sending `k_rep` independent copies immediately reduces single-packet drop probability
from `q` to `q ^ k_rep` with zero RTT wait (usable even when `L < RTT`). -/
theorem proactive_repeat_miss_le [IsProbabilityMeasure P] {k_rep : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {drop : Fin k_rep → Ω → Bool} (hind : iIndepFun drop P)
    (hdrop : ∀ i : Fin k_rep, P {ω | drop i ω = true} ≤ ENNReal.ofReal q) :
    P (⋂ i : Fin k_rep, {ω | drop i ω = true}) ≤ ENNReal.ofReal (q ^ k_rep) :=
  indep_all_drops_le hq hind hdrop

/-- **Zero-RTT proactive repetition delivery miss bound:**
for any latency budget `L` (even `L < RTT`),
`P missed ≤ P {ω | L < causalDelay ω} + ofReal (q ^ k_rep)`. -/
theorem proactive_repeat_delivery_miss_le [IsProbabilityMeasure P] {k_rep : ℕ} {L q : ℝ}
    (hq : 0 ≤ q) {causalDelay : Ω → ℝ} {missed : Set Ω} {drop : Fin k_rep → Ω → Bool}
    (hind : iIndepFun drop P)
    (hdrop : ∀ i : Fin k_rep, P {ω | drop i ω = true} ≤ ENNReal.ofReal q)
    (hrec : ∀ ω, causalDelay ω ≤ L → (∃ i : Fin k_rep, drop i ω = false) → ω ∉ missed) :
    P missed ≤ P {ω | L < causalDelay ω} + ENNReal.ofReal (q ^ k_rep) := by
  have hcover : missed ⊆ {ω | L < causalDelay ω} ∪ (⋂ i : Fin k_rep, {ω | drop i ω = true}) :=
    fun ω hω => if hc : L < causalDelay ω then Or.inl hc else Or.inr (Set.mem_iInter.mpr fun i => by
      by_contra hne; exact hrec ω (not_lt.mp hc) ⟨i, by cases h : drop i ω <;> simp_all⟩ hω)
  exact ((measure_mono hcover).trans (measure_union_le _ _)).trans
    (by gcongr; exact proactive_repeat_miss_le hq hind hdrop)

end FastArqDrain

/-! ## Section 5 — `(k, p)` MDS Block FEC and Hybrid FEC/ARQ -/

section MdsFecAndHybrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Configuration for a `(k, p)` Maximum Distance Separable (MDS) block erasure code:
each group of `k ≥ 1` source blocks is encoded with `p` parity packets (`k + p` total). -/
structure MdsFecConfig where
  /-- Number of source blocks per FEC coding group (`k ≥ 1`). -/
  k : ℕ
  k_pos : 0 < k
  /-- Number of parity packets per FEC coding group (`p ≥ 0`). -/
  p : ℕ

/-- Total codeword length `k + p` of a `(k, p)` MDS block erasure code. -/
def MdsFecConfig.codewordLen (cfg : MdsFecConfig) : ℕ := cfg.k + cfg.p

/-- Bandwidth expansion factor `(k + p) / k` of a `(k, p)` MDS block erasure code. -/
def MdsFecConfig.bandwidthFactor (cfg : MdsFecConfig) : ℝ :=
  ((cfg.k + cfg.p : ℕ) : ℝ) / (cfg.k : ℝ)

/-- Number of erased packets among the `k + p` packets of a `(k, p)` MDS codeword. -/
def mdsErasureCount {k p : ℕ} (dropped : Fin (k + p) → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin (k + p) => dropped i = true).card

/-- The `(k, p)` MDS block erasure recovery predicate: all `k` source blocks in the group
are recovered with zero RTT wait whenever at most `p` of the `k + p` packets are erased. -/
def MdsFecRecoverable {k p : ℕ} (dropped : Fin (k + p) → Bool) : Prop :=
  mdsErasureCount dropped ≤ p

/-- Equivalent MDS recovery characterization: at least `k` of the `k + p` packets arrive. -/
theorem mdsFecRecoverable_iff_received_ge {k p : ℕ} (dropped : Fin (k + p) → Bool) :
    MdsFecRecoverable dropped
      ↔ k ≤ (Finset.univ.filter fun i : Fin (k + p) => dropped i = false).card := by
  have hsum : (Finset.univ.filter fun i : Fin (k + p) => dropped i = true).card
      + (Finset.univ.filter fun i : Fin (k + p) => dropped i = false).card = k + p := by
    rw [show (Finset.univ.filter fun i : Fin (k + p) => dropped i = false)
        = (Finset.univ.filter fun i : Fin (k + p) => ¬ dropped i = true) by
          ext i; cases dropped i <;> simp,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  unfold MdsFecRecoverable mdsErasureCount; omega

/-- Bandwidth factor identity: `(k + p) / k = 1 + p / k`. -/
theorem mdsFec_bandwidthFactor_eq (cfg : MdsFecConfig) :
    cfg.bandwidthFactor = 1 + (cfg.p : ℝ) / (cfg.k : ℝ) := by
  unfold MdsFecConfig.bandwidthFactor
  push_cast
  field_simp [show (cfg.k : ℝ) ≠ 0 by exact_mod_cast cfg.k_pos.ne']

/-- **Bandwidth efficiency of MDS FEC over repetition:** for `k ≥ 2` and `p ≥ 1`,
`(k + p) / k = 1 + p / k < p + 1` (strictly cheaper than `(p + 1)`-fold repetition). -/
theorem mdsFec_bandwidthFactor_lt_repeat (cfg : MdsFecConfig) (hk : 2 ≤ cfg.k) (hp : 1 ≤ cfg.p) :
    cfg.bandwidthFactor < (cfg.p : ℝ) + 1 := by
  rw [mdsFec_bandwidthFactor_eq]
  have hkpos : (0 : ℝ) < (cfg.k : ℝ) := by exact_mod_cast cfg.k_pos
  have hk1 : (1 : ℝ) < (cfg.k : ℝ) := by exact_mod_cast (show 1 < cfg.k by omega)
  have hppos : (0 : ℝ) < (cfg.p : ℝ) := by exact_mod_cast hp
  linarith [(div_lt_iff₀ hkpos).mpr (by nlinarith : (cfg.p : ℝ) < (cfg.p : ℝ) * (cfg.k : ℝ))]

omit [MeasurableSpace Ω] in
/-- Powerset characterization of the MDS unrecovered event (`≥ p + 1` erasures). -/
theorem mdsFec_unrecovered_eq_biUnion {k p : ℕ} (drop : Fin (k + p) → Ω → Bool) :
    {ω | ¬ MdsFecRecoverable (fun i => drop i ω)}
      = ⋃ S ∈ (Finset.univ : Finset (Fin (k + p))).powersetCard (p + 1),
          ⋂ i ∈ S, {ω | drop i ω = true} := by
  ext ω
  simp only [Set.mem_ofPred_eq, MdsFecRecoverable, mdsErasureCount, not_le, Set.mem_iUnion,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, Set.mem_iInter]
  constructor
  · intro hlt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    exact ⟨S, hScard, fun i hi => (Finset.mem_filter.mp (hSsub hi)).2⟩
  · rintro ⟨S, hScard, hall⟩
    have hle := Finset.card_le_card (show S ⊆ Finset.univ.filter
      fun i : Fin (k + p) => drop i ω = true from
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩)
    omega

/-- **Zero-RTT `(k, p)` MDS Block FEC Unrecovered Probability Bound
(`mdsFec_block_unrecovered_le`):** under independent Bernoulli(`q`) erasures,
`P(group unrecovered) ≤ Nat.choose (k + p) (p + 1) * q ^ (p + 1)`. -/
theorem mdsFec_block_unrecovered_le [IsProbabilityMeasure P] {k p : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {drop : Fin (k + p) → Ω → Bool} (hind : iIndepFun drop P)
    (hdrop : ∀ i : Fin (k + p), P {ω | drop i ω = true} ≤ ENNReal.ofReal q) :
    P {ω | ¬ MdsFecRecoverable (fun i => drop i ω)}
      ≤ ENNReal.ofReal ((Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1)) := by
  rw [mdsFec_unrecovered_eq_biUnion]
  set PCard := (Finset.univ : Finset (Fin (k + p))).powersetCard (p + 1)
  refine ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun S hS => ?_)).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])
  rw [show (⋂ i ∈ S, {ω | drop i ω = true}) = ⋂ i ∈ S, drop i ⁻¹' {true} from rfl,
    hind.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_singleton true)]
  exact (Finset.prod_le_prod fun i _ => hdrop i).trans_eq
    (by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2, ENNReal.ofReal_pow hq])

/-- Explicit geometric bound: `Nat.choose (k + p) (p + 1) * q ^ (p + 1) ≤ 2 ^ k * q * (2 * q) ^ p`,
decaying exponentially in parity `p` whenever `q < 1 / 2`. -/
theorem mdsFec_unrecovered_le_two_pow (k p : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1) ≤ (2 : ℝ) ^ k * q * (2 * q) ^ p := by
  have hch_nat : Nat.choose (k + p) (p + 1) ≤ 2 ^ (k + p) :=
    if hle : p + 1 ≤ k + p then (Finset.single_le_sum (f := fun m => Nat.choose (k + p) m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans_eq
      (Nat.sum_range_choose (k + p))
    else by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  exact (mul_le_mul_of_nonneg_right
    (show (Nat.choose (k + p) (p + 1) : ℝ) ≤ (2 : ℝ) ^ (k + p) by exact_mod_cast hch_nat)
    (pow_nonneg hq _)).trans_eq (by rw [pow_add, pow_succ, mul_pow]; ring)

/-- For any fixed `k ≥ 1` and any `0 ≤ q < 1`, the zero-RTT `(k, p)` MDS FEC unrecovered
bound vanishes as parity `p → ∞`. -/
theorem mdsFec_unrecovered_tendsto_zero {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun p : ℕ => (Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1)) atTop (𝓝 0) := by
  have hbound : ∀ p : ℕ, (Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1)
      ≤ ((k + p : ℕ) : ℝ) ^ (k - 1) * q ^ (p + 1) := fun p => by
    have hch : Nat.choose (k + p) (p + 1) ≤ (k + p) ^ (k - 1) := by
      rw [show Nat.choose (k + p) (p + 1) = Nat.choose (k + p) (k - 1) by
        rw [← show k + p - (p + 1) = k - 1 by omega]; exact (Nat.choose_symm (by omega)).symm]
      exact (Nat.choose_le_descFactorial (k + p) (k - 1)).trans (Nat.descFactorial_le_pow _ _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (pow_nonneg hq0 _)
  refine squeeze_zero (fun p => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) hbound ?_
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · exact tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 0] with p _; simp)
  · have hscale := ((tendsto_pow_const_mul_const_pow_of_lt_one (k - 1) hq0 hq1).comp
      (tendsto_add_atTop_nat k)).mul_const (q ^ (k - 1))⁻¹
    rw [zero_mul] at hscale
    refine hscale.congr fun p => ?_
    dsimp only [Function.comp_apply]
    rw [Nat.add_comm k p, show p + k = (p + 1) + (k - 1) by omega, pow_add, mul_assoc,
      mul_inv_cancel_right₀ (pow_pos hqpos (k - 1)).ne']

/-- **Hybrid `(k, p)` MDS Block FEC + Fast ARQ Miss Probability Bound
(`hybridFecArq_miss_prob_le`):**
combines zero-RTT `(k, p)` MDS FEC with `R_att := fastArqRounds δ Δ_round` independent
Fast ARQ rounds:
`P missed ≤ P {ω | B_causal < causalDelay ω} + ofReal (choose (k + p) (p + 1) * q ^ (p + 1 + R_att))
 + P ({ω | ¬ MdsFecRecoverable (fun i => dropFec i ω)} ∩ retxBlocked)`. -/
theorem hybridFecArq_miss_prob_le [IsProbabilityMeasure P] {k p : ℕ} {B_causal δ Δ_round q : ℝ}
    (hq : 0 ≤ q) {causalDelay : Ω → ℝ} {missed retxBlocked : Set Ω}
    {dropFec : Fin (k + p) → Ω → Bool} {dropArq : Fin (fastArqRounds δ Δ_round) → Ω → Bool}
    (hind : iIndepFun (Sum.elim dropFec dropArq) P)
    (hdropFec : ∀ i : Fin (k + p), P {ω | dropFec i ω = true} ≤ ENNReal.ofReal q)
    (hdropArq : ∀ j : Fin (fastArqRounds δ Δ_round),
      P {ω | dropArq j ω = true} ≤ ENNReal.ofReal q)
    (hrecFec : ∀ ω, causalDelay ω ≤ B_causal →
      MdsFecRecoverable (fun i => dropFec i ω) → ω ∉ missed)
    (hrecArq : ∀ ω, causalDelay ω ≤ B_causal → ω ∉ retxBlocked →
      (∃ j : Fin (fastArqRounds δ Δ_round), dropArq j ω = false) → ω ∉ missed) :
    P missed ≤ P {ω | B_causal < causalDelay ω}
      + ENNReal.ofReal ((Nat.choose (k + p) (p + 1) : ℝ)
          * q ^ (p + 1 + fastArqRounds δ Δ_round))
      + P ({ω | ¬ MdsFecRecoverable (fun i => dropFec i ω)} ∩ retxBlocked) := by
  let R_att : ℕ := fastArqRounds δ Δ_round
  let E_fec : Set Ω := {ω | ¬ MdsFecRecoverable (fun i => dropFec i ω)}
  let E_arq : Set Ω := ⋂ j : Fin R_att, {ω | dropArq j ω = true}
  have hcover : missed ⊆ {ω | B_causal < causalDelay ω}
      ∪ (E_fec ∩ E_arq) ∪ (E_fec ∩ retxBlocked) := fun ω hω => by
    by_cases hc : B_causal < causalDelay ω
    · exact Or.inl (Or.inl hc)
    · have hnotfec : ω ∈ E_fec := fun hfec => hrecFec ω (not_lt.mp hc) hfec hω
      by_cases hb : ω ∈ retxBlocked
      · exact Or.inr ⟨hnotfec, hb⟩
      · exact Or.inl (Or.inr ⟨hnotfec, Set.mem_iInter.mpr fun j => by
          by_contra hne
          exact hrecArq ω (not_lt.mp hc) hb ⟨j, by cases h : dropArq j ω <;> simp_all⟩ hω⟩)
  let inlE : Fin (k + p) ↪ Fin (k + p) ⊕ Fin R_att := ⟨Sum.inl, Sum.inl_injective⟩
  let inrE : Fin R_att ↪ Fin (k + p) ⊕ Fin R_att := ⟨Sum.inr, Sum.inr_injective⟩
  let PCard := (Finset.univ : Finset (Fin (k + p))).powersetCard (p + 1)
  let U : Finset (Fin (k + p)) → Finset (Fin (k + p) ⊕ Fin R_att) :=
    fun S => S.map inlE ∪ Finset.univ.map inrE
  have hEF_eq : E_fec ∩ E_arq
      = ⋃ S ∈ PCard, ⋂ x ∈ U S, (Sum.elim dropFec dropArq x) ⁻¹' {true} := by
    ext ω
    simp only [Set.mem_inter_iff, E_fec, E_arq, mdsFec_unrecovered_eq_biUnion, Set.mem_iUnion,
      Set.mem_iInter, PCard, U, Finset.mem_union, Finset.mem_map, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨S, hS, hF⟩, hA⟩ => ⟨S, hS, fun x hx => by
        rcases hx with ⟨i, hi, rfl⟩ | ⟨j, -, rfl⟩
        · exact hF i hi
        · exact hA j⟩,
      fun ⟨S, hS, hall⟩ => ⟨⟨S, hS, fun i hi => hall (Sum.inl i) (Or.inl ⟨i, hi, rfl⟩)⟩,
        fun j => hall (Sum.inr j) (Or.inr ⟨j, Finset.mem_univ j, rfl⟩)⟩⟩
  have hjoint : P (E_fec ∩ E_arq)
      ≤ ENNReal.ofReal ((Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1 + R_att)) := by
    rw [hEF_eq]
    refine ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun S hS => ?_)).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])
    rw [hind.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_singleton true)]
    have hdisj : Disjoint (S.map inlE) (Finset.univ.map inrE) := Finset.disjoint_left.mpr
      fun _ h1 h2 => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨j, -, hj⟩ := Finset.mem_map.mp h2
        dsimp only [inlE, inrE, Function.Embedding.coeFn_mk] at hj; cases hj
    have hcard : (U S).card = p + 1 + R_att := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        (Finset.mem_powersetCard.mp hS).2, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_le_prod (g := fun _ => ENNReal.ofReal q) fun x _ => by
      cases x with | inl i => exact hdropFec i | inr j => exact hdropArq j).trans_eq
      (by rw [Finset.prod_const, hcard, ENNReal.ofReal_pow hq])
  refine ((measure_mono hcover).trans (measure_union_le _ _)).trans ?_
  gcongr; exact (measure_union_le _ _).trans (by gcongr)

/-- **Hybrid FEC/ARQ bound when Layer 1 FEC drops are independent of `retxBlocked`:**
factorizes the secondary-outage term by `Nat.choose (k + p) (p + 1) * q ^ (p + 1)`. -/
theorem hybridFecArq_miss_prob_le_of_indep [IsProbabilityMeasure P] {k p : ℕ}
    {B_causal δ Δ_round q : ℝ} (hq : 0 ≤ q) {causalDelay : Ω → ℝ} {missed retxBlocked : Set Ω}
    {dropFec : Fin (k + p) → Ω → Bool} {dropArq : Fin (fastArqRounds δ Δ_round) → Ω → Bool}
    (hind : iIndepFun (Sum.elim dropFec dropArq) P)
    (hdropFec : ∀ i : Fin (k + p), P {ω | dropFec i ω = true} ≤ ENNReal.ofReal q)
    (hdropArq : ∀ j : Fin (fastArqRounds δ Δ_round),
      P {ω | dropArq j ω = true} ≤ ENNReal.ofReal q)
    (hind_blk : P ({ω | ¬ MdsFecRecoverable (fun i => dropFec i ω)} ∩ retxBlocked)
      = P {ω | ¬ MdsFecRecoverable (fun i => dropFec i ω)} * P retxBlocked)
    (hrecFec : ∀ ω, causalDelay ω ≤ B_causal →
      MdsFecRecoverable (fun i => dropFec i ω) → ω ∉ missed)
    (hrecArq : ∀ ω, causalDelay ω ≤ B_causal → ω ∉ retxBlocked →
      (∃ j : Fin (fastArqRounds δ Δ_round), dropArq j ω = false) → ω ∉ missed) :
    P missed ≤ P {ω | B_causal < causalDelay ω}
      + ENNReal.ofReal ((Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1))
          * (ENNReal.ofReal (q ^ fastArqRounds δ Δ_round) + P retxBlocked) := by
  have hbase := hybridFecArq_miss_prob_le hq hind hdropFec hdropArq hrecFec hrecArq
  have hfec : P {ω | ¬ MdsFecRecoverable (fun i => dropFec i ω)}
      ≤ ENNReal.ofReal ((Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1)) :=
    mdsFec_block_unrecovered_le hq (hind.precomp (g := Sum.inl) Sum.inl_injective) hdropFec
  rw [hind_blk, show ENNReal.ofReal ((Nat.choose (k + p) (p + 1) : ℝ)
        * q ^ (p + 1 + fastArqRounds δ Δ_round))
      = ENNReal.ofReal ((Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1))
          * ENNReal.ofReal (q ^ fastArqRounds δ Δ_round) by
        rw [← ENNReal.ofReal_mul (by positivity), pow_add]; congr 1; ring] at hbase
  rw [mul_add, ← add_assoc]; exact hbase.trans (by gcongr)

/-- **End-to-end continuous sub-exponential Hybrid FEC/ARQ miss bound
(`hybridFecArq_miss_prob_le_of_subExp`):** instantiates `hybridFecArq_miss_prob_le` with an
`EpisodeProcess` satisfying `SubExpLaw μ θ M`. -/
theorem hybridFecArq_miss_prob_le_of_subExp {rate θ M B_causal B_retx δ Δ_round q : ℝ} {k p : ℕ}
    {μ : Measure ℝ} {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hstab : rate * (M - 1) ≤ θ) (t : ℝ) (hB : 0 ≤ B_causal) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    {missed : Set Ω} {dropFec : Fin (k + p) → Ω → Bool}
    {dropArq : Fin (fastArqRounds δ Δ_round) → Ω → Bool}
    (hind : iIndepFun (Sum.elim dropFec dropArq) P)
    (hdropFec : ∀ i : Fin (k + p), P {ω | dropFec i ω = true} ≤ ENNReal.ofReal q)
    (hdropArq : ∀ j : Fin (fastArqRounds δ Δ_round),
      P {ω | dropArq j ω = true} ≤ ENNReal.ofReal q)
    (hrecFec : ∀ ω, backlogM (X ω) t ≤ B_causal →
      MdsFecRecoverable (fun i => dropFec i ω) → ω ∉ missed)
    (hrecArq : ∀ ω, backlogM (X ω) t ≤ B_causal → X ω (t + δ) - X ω t ≤ B_retx →
      (∃ j : Fin (fastArqRounds δ Δ_round), dropArq j ω = false) → ω ∉ missed) :
    P missed ≤ ENNReal.ofReal (Real.exp (-θ * B_causal))
      + ENNReal.ofReal ((Nat.choose (k + p) (p + 1) : ℝ)
          * q ^ (p + 1 + fastArqRounds δ Δ_round))
      + ENNReal.ofReal (Real.exp (rate * δ * (M - 1) - θ * B_retx)) := by
  have : IsProbabilityMeasure P := hX.prob
  refine (hybridFecArq_miss_prob_le (B_causal := B_causal) (δ := δ) (Δ_round := Δ_round) hq
    (causalDelay := fun ω => backlogM (X ω) t) (retxBlocked := {ω | B_retx < X ω (t + δ) - X ω t})
    hind hdropFec hdropArq hrecFec fun ω hc hb hex => hrecArq ω hc (not_lt.mp hb) hex).trans ?_
  gcongr
  · exact measure_backlogM_gt_le_of_subExp hX hμ hstab t hB
  · exact (measure_mono Set.inter_subset_right).trans
      (measure_inc_gt_le_of_subExp hX hμ t hδ B_retx)

/-- **Hybrid FEC/ARQ strictly improves over pure non-ARQ `(k, p)` MDS FEC** whenever
`0 < q < 1`, `k ≥ 1`, and at least one Fast ARQ round fits (`1 ≤ R_att`). -/
theorem hybridFecArq_drop_lt_pureFec {k p R_att : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R_att)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1 + R_att)
      < (Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1) :=
  mul_lt_mul_of_pos_left (by
    rw [pow_add]; nlinarith [pow_lt_one₀ hq0.le hq1 (by omega : R_att ≠ 0), pow_pos hq0 (p + 1)])
    (by exact_mod_cast Nat.choose_pos (show p + 1 ≤ k + p by omega))

/-- **Hybrid FEC/ARQ strictly improves over pure ARQ** whenever `0 < q` and
`Nat.choose (k + p) (p + 1) * q ^ (p + 1) < 1`. -/
theorem hybridFecArq_drop_lt_pureArq {k p R_att : ℕ} {q : ℝ} (hq0 : 0 < q)
    (hfec : (Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1) < 1) :
    (Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1 + R_att) < q ^ R_att := by
  rw [pow_add, ← mul_assoc]; simpa using mul_lt_mul_of_pos_right hfec (pow_pos hq0 R_att)

/-- **Hybrid FEC/ARQ strictly improves over pure ARQ under tight lip-sync latency (`R_att = 0`):**
pure ARQ gets zero retries and suffers loss `q`, while `(k, p)` MDS FEC/ARQ achieves
`Nat.choose (k + p) (p + 1) * q ^ (p + 1) < q` whenever `Nat.choose (k + p) (p + 1) * q ^ p < 1`. -/
theorem hybridFecArq_tightLatency_lt_pureArq {k p : ℕ} {q : ℝ} (hq0 : 0 < q)
    (hfec : (Nat.choose (k + p) (p + 1) : ℝ) * q ^ p < 1) :
    (Nat.choose (k + p) (p + 1) : ℝ) * q ^ (p + 1) < q := by
  rw [pow_succ, ← mul_assoc]; simpa using mul_lt_mul_of_pos_right hfec hq0

end MdsFecAndHybrid

/-! ## Section 6 — Repeated attempts under drops, outages, and storm-gated burst losses

A message fails *at its time* when something that depends on when it is sent makes it fail: an
outage of the link, a burst of losses during a storm, an arrival after the deadline. It is *dropped*
with a fixed probability, independently of everything else. A new copy of a message has a new drop,
so drops are overcome by repetition alone, while two copies sent shortly after each other can fail
in the same outage: what counts is the distance in time between the copies. -/

section RepeatedAttempts

variable {Ω ι γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] {P : Measure Ω}
  {W : Ω → γ} {drop : ι → Ω → Bool} {T : ι → Set γ} {p : ℝ}

/-- **Given messages all dropped** (`measure_mem_and_drops_le`): for drop flags that are independent
of each other and of `W`, each set with probability at most `p`, the probability that `W ∈ A` and
all messages of `U` are dropped is at most `p ^ |U| · P(W ∈ A)`. -/
theorem measure_mem_and_drops_le (hW : IndepFun W (fun ω x => drop x ω) P)
    (hdrop : iIndepFun drop P) (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) {A : Set γ} (hA : MeasurableSet A)
    (U : Finset ι) :
    P {ω | W ω ∈ A ∧ ∀ x ∈ U, drop x ω = true} ≤ ENNReal.ofReal (p ^ U.card) * P (W ⁻¹' A) := by
  have hset : {ω | W ω ∈ A ∧ ∀ x ∈ U, drop x ω = true}
      = W ⁻¹' A ∩ (fun ω x => drop x ω) ⁻¹' (⋂ x ∈ U, {b : ι → Bool | b x = true}) := by
    ext ω
    simp
  have hm : MeasurableSet (⋂ x ∈ U, {b : ι → Bool | b x = true}) :=
    Finset.measurableSet_biInter U fun x _ =>
      show MeasurableSet ((fun b : ι → Bool => b x) ⁻¹' {true}) from
        measurable_pi_apply x (measurableSet_singleton true)
  have hpre : (fun ω x => drop x ω) ⁻¹' (⋂ x ∈ U, {b : ι → Bool | b x = true})
      = ⋂ x ∈ U, drop x ⁻¹' {true} := by
    ext ω
    simp
  rw [hset, hW.measure_inter_preimage_eq_mul _ _ hA hm, mul_comm, hpre,
    hdrop.measure_inter_preimage_eq_mul U fun _ _ => measurableSet_singleton true]
  exact mul_le_mul' ((Finset.prod_le_prod fun x _ => hp x).trans_eq
    (by rw [Finset.prod_const, ENNReal.ofReal_pow hp0])) le_rfl

/-- The attempts before `a` and after `a + s`, of `K` attempts. -/
private def otherAttempts [DecidableEq ι] (att : ℕ → ι) (K a s : ℕ) : Finset ι :=
  ((Finset.range K).filter fun i => i < a ∨ a + s < i).image att

private theorem card_otherAttempts [DecidableEq ι] {att : ℕ → ι} {K a s : ℕ}
    (hatt : Set.InjOn att (Set.Iio K)) (h : a + s < K) :
    (otherAttempts att K a s).card = K - 1 - s := by
  have hset : ((Finset.range K).filter fun i => i < a ∨ a + s < i)
      = Finset.range a ∪ Finset.Ico (a + s + 1) K := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [otherAttempts, Finset.card_image_of_injOn (hatt.mono fun i hi => by
      simpa using (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1), hset,
    Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i hi hi' => by
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico] at hi'
      omega), Finset.card_range, Nat.card_Ico]
  omega

/-- **The first and the last attempt that fail at their times**: when all `K` attempts and `r` other
messages fail, either no attempt fails at its time and all are dropped, and then all `r` other
messages are dropped or one of them fails at its time; or there are a first attempt `a` and a last
attempt `a + s` that fail at their times, and all attempts before and after them are dropped. -/
private theorem attempts_fail_cases [DecidableEq ι] {timed dropped : ι → Prop} {K r : ℕ}
    {att : ℕ → ι} {O S : Finset ι} (hall : ∀ i < K, timed (att i) ∨ dropped (att i)) (hSO : S ⊆ O)
    (hSr : S.card = r) (hS : ∀ x ∈ S, timed x ∨ dropped x) :
    ((∃ S ∈ O.powersetCard r, ∀ x ∈ (Finset.range K).image att ∪ S, dropped x)
      ∨ ∃ x ∈ O, timed x ∧ ∀ y ∈ (Finset.range K).image att, dropped y)
      ∨ ∃ a ∈ Finset.range K, ∃ s ∈ Finset.range (K - a),
        (timed (att a) ∧ timed (att (a + s))) ∧ ∀ y ∈ otherAttempts att K a s, dropped y := by
  classical
  set N : Finset ℕ := (Finset.range K).filter fun i => timed (att i)
  rcases N.eq_empty_or_nonempty with hN | hN
  · have hU : ∀ y ∈ (Finset.range K).image att, dropped y := fun y hy => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact (hall i (Finset.mem_range.1 hi)).resolve_left fun h =>
        Finset.notMem_empty i (hN ▸ Finset.mem_filter.2 ⟨hi, h⟩)
    refine Or.inl ?_
    by_cases hx : ∃ x ∈ S, timed x
    · obtain ⟨x, hxS, hxT⟩ := hx
      exact Or.inr ⟨x, hSO hxS, hxT, hU⟩
    · refine Or.inl ⟨S, Finset.mem_powersetCard.2 ⟨hSO, hSr⟩, fun y hy => ?_⟩
      rcases Finset.mem_union.1 hy with hy | hy
      · exact hU y hy
      · exact (hS y hy).resolve_left fun hyT => hx ⟨y, hy, hyT⟩
  · have ha := Finset.mem_filter.1 (N.min'_mem hN)
    have hb := Finset.mem_filter.1 (N.max'_mem hN)
    have hle : N.min' hN ≤ N.max' hN := N.min'_le_max' hN
    have hbK := Finset.mem_range.1 hb.1
    refine Or.inr ⟨N.min' hN, ha.1, N.max' hN - N.min' hN, Finset.mem_range.2 (by omega),
      ⟨ha.2, ?_⟩, fun y hy => ?_⟩
    · rw [Nat.add_sub_cancel' hle]
      exact hb.2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hiK, hout⟩ := Finset.mem_filter.1 hi
      refine (hall i (Finset.mem_range.1 hiK)).resolve_left fun hmem => ?_
      have hiN : i ∈ N := Finset.mem_filter.2 ⟨hiK, hmem⟩
      have h₁ := N.min'_le i hiN
      have h₂ := N.le_max' i hiN
      omega

/-- **All attempts and the code block fail** (`attempts_fail_le`). Message `x` fails when `W ∈ T x`,
a failure at its time, or when its drop flag is set; the flags are independent of each other and of
`W`, each set with probability at most `p`. The attempts are the messages `att 0, …, att (K - 1)`,
and `O` are other messages of which at least `r` must fail too. The probability is at most
`p^K (C(|O|, r) p^r + ∑ P(W ∈ T x))` over `x ∈ O`, when no attempt fails at its time, plus the sum
over the first attempt `a` and the last attempt `a + s` that fail at their times of
`p^(K - 1 - s) P(W ∈ T (att a) ∩ T (att (a + s)))`: the `K - 1 - s` attempts before and after them
are dropped. With `O = ∅` and `r = 0` the first term is `p^K`. -/
theorem attempts_fail_le [IsProbabilityMeasure P] (hW : IndepFun W (fun ω x => drop x ω) P)
    (hdrop : iIndepFun drop P) (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) (hT : ∀ x, MeasurableSet (T x))
    {K r : ℕ} {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio K)) {O : Finset ι}
    (hO : ∀ i < K, att i ∉ O) :
    P {ω | (∀ i < K, W ω ∈ T (att i) ∨ drop (att i) ω = true)
        ∧ ∃ S ⊆ O, S.card = r ∧ ∀ x ∈ S, W ω ∈ T x ∨ drop x ω = true}
      ≤ ENNReal.ofReal (p ^ K)
          * (ENNReal.ofReal ((O.card.choose r : ℝ) * p ^ r) + ∑ x ∈ O, P (W ⁻¹' T x))
        + ∑ a ∈ Finset.range K, ∑ s ∈ Finset.range (K - a),
            ENNReal.ofReal (p ^ (K - 1 - s)) * P (W ⁻¹' (T (att a) ∩ T (att (a + s)))) := by
  classical
  set U : Finset ι := (Finset.range K).image att
  set F₁ : Finset ι → Set Ω := fun S => {ω | W ω ∈ Set.univ ∧ ∀ x ∈ U ∪ S, drop x ω = true}
  set F₂ : ι → Set Ω := fun x => {ω | W ω ∈ T x ∧ ∀ y ∈ U, drop y ω = true}
  set F₃ : ℕ → ℕ → Set Ω := fun a s =>
    {ω | W ω ∈ T (att a) ∩ T (att (a + s)) ∧ ∀ y ∈ otherAttempts att K a s, drop y ω = true}
  have hcardU : U.card = K := by
    rw [Finset.card_image_of_injOn (by simpa using hatt), Finset.card_range]
  have hcover : {ω | (∀ i < K, W ω ∈ T (att i) ∨ drop (att i) ω = true)
        ∧ ∃ S ⊆ O, S.card = r ∧ ∀ x ∈ S, W ω ∈ T x ∨ drop x ω = true}
      ⊆ ((⋃ S ∈ O.powersetCard r, F₁ S) ∪ ⋃ x ∈ O, F₂ x)
        ∪ ⋃ a ∈ Finset.range K, ⋃ s ∈ Finset.range (K - a), F₃ a s := by
    rintro ω ⟨hall, S, hSO, hSr, hS⟩
    rcases attempts_fail_cases (timed := fun x => W ω ∈ T x) (dropped := fun x => drop x ω = true)
      hall hSO hSr hS with (⟨S, hSO, h⟩ | ⟨x, hx, h⟩) | ⟨a, ha, s, hs, h⟩
    · exact Or.inl (Or.inl (Set.mem_biUnion hSO ⟨Set.mem_univ _, h⟩))
    · exact Or.inl (Or.inr (Set.mem_biUnion hx h))
    · exact Or.inr (Set.mem_biUnion ha (Set.mem_biUnion hs h))
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans ?_) ?_))
  · rw [mul_add]
    refine add_le_add ?_ ?_
    · calc P (⋃ S ∈ O.powersetCard r, F₁ S)
          ≤ ∑ S ∈ O.powersetCard r, P (F₁ S) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _S ∈ O.powersetCard r, ENNReal.ofReal (p ^ (K + r)) :=
            Finset.sum_le_sum fun S hS => by
              obtain ⟨hSO, hSr⟩ := Finset.mem_powersetCard.1 hS
              have hdisj : Disjoint U S := Finset.disjoint_left.2 fun y hy hyS => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
                exact hO i (Finset.mem_range.1 hi) (hSO hyS)
              have h := measure_mem_and_drops_le hW hdrop hp0 hp MeasurableSet.univ (U ∪ S)
              rwa [Finset.card_union_of_disjoint hdisj, hcardU, hSr, Set.preimage_univ,
                measure_univ, mul_one] at h
        _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hp0 _)]
            congr 1
            ring
    · rw [Finset.mul_sum]
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      have h := measure_mem_and_drops_le hW hdrop hp0 hp (hT x) U
      rwa [hcardU] at h
  · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
    have h := measure_mem_and_drops_le hW hdrop hp0 hp ((hT (att a)).inter (hT (att (a + s))))
      (otherAttempts att K a s)
    rw [Finset.mem_range] at ha hs
    rwa [card_otherAttempts hatt (by omega)] at h

/-- **The bound for repeated attempts** (`attemptsBound`): for `K` attempts, `n` other symbols of
the code block of which `r` must be lost too, the drop probability `p`, and a bound `d s` of the
probability that two attempts `s` apart both fail at their times (`d 0` for one), the number
`p^K (C(n, r) p^r + n d 0) + ∑_{s < K} (K - s) p^(K - 1 - s) d s`. Without a code, `n = r = 0`, its
first term is `p^K`. -/
def attemptsBound (K n r : ℕ) (p : ℝ) (d : ℕ → ℝ) : ℝ :=
  p ^ K * ((n.choose r : ℝ) * p ^ r + n * d 0)
    + ∑ s ∈ Finset.range K, ((K - s : ℕ) : ℝ) * p ^ (K - 1 - s) * d s

/-- `attemptsBound` grows with the drop probability and with the bounds of the failures at their
times. -/
theorem attemptsBound_mono (K n r : ℕ) {p' : ℝ} (hp0 : 0 ≤ p) (hpp : p ≤ p') {d d' : ℕ → ℝ}
    (hd : ∀ s, 0 ≤ d s) (hdd : ∀ s, d s ≤ d' s) :
    attemptsBound K n r p d ≤ attemptsBound K n r p' d' := by
  have hpow : ∀ m, p ^ m ≤ p' ^ m := fun m => pow_le_pow_left₀ hp0 hpp m
  have hp0' : 0 ≤ p' := hp0.trans hpp
  refine add_le_add (mul_le_mul (hpow K) (add_le_add
    (mul_le_mul_of_nonneg_left (hpow r) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (hdd 0) (Nat.cast_nonneg _))) ?_ (pow_nonneg hp0' _))
    (Finset.sum_le_sum fun s _ => mul_le_mul
      (mul_le_mul_of_nonneg_left (hpow _) (Nat.cast_nonneg _)) (hdd s) (hd s)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0' _)))
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (mul_nonneg (Nat.cast_nonneg _) (hd 0))

/-- The sum over the first and the last attempt that fail at their times, by their distance. -/
private theorem attempts_sum_le {κ : Type*} {O : Finset κ} {q : κ → ℝ≥0∞} {D : ℕ → ℕ → ℝ≥0∞}
    {K r : ℕ} (hp0 : 0 ≤ p) {d : ℕ → ℝ} (hd0 : ∀ s, 0 ≤ d s)
    (hd : ∀ a s, a + s < K → D a s ≤ ENNReal.ofReal (d s))
    (hq : ∀ x ∈ O, q x ≤ ENNReal.ofReal (d 0)) :
    ENNReal.ofReal (p ^ K) * (ENNReal.ofReal ((O.card.choose r : ℝ) * p ^ r) + ∑ x ∈ O, q x)
        + ∑ a ∈ Finset.range K, ∑ s ∈ Finset.range (K - a), ENNReal.ofReal (p ^ (K - 1 - s)) * D a s
      ≤ ENNReal.ofReal (attemptsBound K O.card r p d) := by
  have hterm : ∀ s, 0 ≤ p ^ (K - 1 - s) * d s := fun s => mul_nonneg (pow_nonneg hp0 _) (hd0 s)
  have hpairs : ∑ a ∈ Finset.range K, ∑ s ∈ Finset.range (K - a),
        ENNReal.ofReal (p ^ (K - 1 - s)) * D a s
      ≤ ENNReal.ofReal (∑ s ∈ Finset.range K, ((K - s : ℕ) : ℝ) * p ^ (K - 1 - s) * d s) := by
    calc ∑ a ∈ Finset.range K, ∑ s ∈ Finset.range (K - a),
          ENNReal.ofReal (p ^ (K - 1 - s)) * D a s
        ≤ ∑ a ∈ Finset.range K, ∑ s ∈ Finset.range (K - a),
            ENNReal.ofReal (p ^ (K - 1 - s) * d s) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun s hs => by
            rw [Finset.mem_range] at ha hs
            rw [ENNReal.ofReal_mul (pow_nonneg hp0 _)]
            exact mul_le_mul' le_rfl (hd a s (by omega))
      _ = ∑ s ∈ Finset.range K, ∑ _a ∈ Finset.range (K - s),
            ENNReal.ofReal (p ^ (K - 1 - s) * d s) :=
          Finset.sum_comm' fun a s => by
            simp only [Finset.mem_range]
            omega
      _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun s _ => by
            rw [mul_assoc]
            exact mul_nonneg (Nat.cast_nonneg _) (hterm s)]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hcode : ENNReal.ofReal (p ^ K)
        * (ENNReal.ofReal ((O.card.choose r : ℝ) * p ^ r) + ∑ x ∈ O, q x)
      ≤ ENNReal.ofReal (p ^ K * ((O.card.choose r : ℝ) * p ^ r + O.card * d 0)) := by
    rw [ENNReal.ofReal_mul (pow_nonneg hp0 _), ENNReal.ofReal_add
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (mul_nonneg (Nat.cast_nonneg _) (hd0 0))]
    refine mul_le_mul' le_rfl (add_le_add le_rfl ((Finset.sum_le_sum hq).trans_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine (add_le_add hcode hpairs).trans (le_of_eq ?_)
  rw [attemptsBound, ENNReal.ofReal_add]
  · exact mul_nonneg (pow_nonneg hp0 _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hp0 _)) (mul_nonneg (Nat.cast_nonneg _) (hd0 0)))
  · exact Finset.sum_nonneg fun s _ => by
      rw [mul_assoc]
      exact mul_nonneg (Nat.cast_nonneg _) (hterm s)

/-- **All attempts and the code block fail, by the distance of the attempts**
(`attempts_fail_le_attemptsBound`): `attempts_fail_le` with a bound `d s` of the probability that
two attempts `s` apart both fail at their times, and `d 0` for the other messages. -/
theorem attempts_fail_le_attemptsBound [IsProbabilityMeasure P]
    (hW : IndepFun W (fun ω x => drop x ω) P) (hdrop : iIndepFun drop P) (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) (hT : ∀ x, MeasurableSet (T x))
    {K r : ℕ} {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio K)) {O : Finset ι}
    (hO : ∀ i < K, att i ∉ O) {d : ℕ → ℝ} (hd0 : ∀ s, 0 ≤ d s)
    (hd : ∀ a s, a + s < K → P (W ⁻¹' (T (att a) ∩ T (att (a + s)))) ≤ ENNReal.ofReal (d s))
    (hdO : ∀ x ∈ O, P (W ⁻¹' T x) ≤ ENNReal.ofReal (d 0)) :
    P {ω | (∀ i < K, W ω ∈ T (att i) ∨ drop (att i) ω = true)
        ∧ ∃ S ⊆ O, S.card = r ∧ ∀ x ∈ S, W ω ∈ T x ∨ drop x ω = true}
      ≤ ENNReal.ofReal (attemptsBound K O.card r p d) :=
  (attempts_fail_le hW hdrop hp0 hp hT hatt hO).trans (attempts_sum_le hp0 hd0 hd hdO)

/-- **All attempts fail** (`all_attempts_fail_le`): `attempts_fail_le_attemptsBound` without a code
block. The probability is at most `p^K + ∑_{s < K} (K - s) p^(K - 1 - s) d s`, for a bound `d s` of
the probability that two attempts `s` apart both fail at their times (`d 0`: that one does). -/
theorem all_attempts_fail_le [IsProbabilityMeasure P] (hW : IndepFun W (fun ω x => drop x ω) P)
    (hdrop : iIndepFun drop P) (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) (hT : ∀ x, MeasurableSet (T x))
    {K : ℕ} {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio K)) {d : ℕ → ℝ} (hd0 : ∀ s, 0 ≤ d s)
    (hd : ∀ a s, a + s < K → P (W ⁻¹' (T (att a) ∩ T (att (a + s)))) ≤ ENNReal.ofReal (d s)) :
    P {ω | ∀ i < K, W ω ∈ T (att i) ∨ drop (att i) ω = true}
      ≤ ENNReal.ofReal (attemptsBound K 0 0 p d) := by
  have h := attempts_fail_le_attemptsBound hW hdrop hp0 hp hT (r := 0) (O := ∅) hatt
    (fun i _ => Finset.notMem_empty _) hd0 hd fun x hx => absurd hx (Finset.notMem_empty x)
  rw [Finset.card_empty] at h
  refine (measure_mono ?_).trans h
  intro ω hω
  exact ⟨hω, ∅, Finset.Subset.refl _, Finset.card_empty, fun x hx =>
    absurd hx (Finset.notMem_empty x)⟩

/-- **The failures of a message at its time** (`failsBy`): it is lost (`w ∈ lost x`), or its delay
is above the deadline `L`. -/
def failsBy (lost : ι → Set γ) (delay : ι → γ → ℝ) (L : ℝ) (x : ι) : Set γ :=
  lost x ∪ {w | L < delay x w}

/-- The failures of a message at its time form a measurable set. -/
theorem measurableSet_failsBy {lost : ι → Set γ} (hlost : ∀ x, MeasurableSet (lost x))
    {delay : ι → γ → ℝ} (hdelay : ∀ x, Measurable (delay x)) (L : ℝ) (x : ι) :
    MeasurableSet (failsBy lost delay L x) :=
  (hlost x).union (measurableSet_lt measurable_const (hdelay x))

/-- **An unrecovered code block has `r` other lost symbols**: if more than `r` of the `k + r`
symbols are erased, `r` symbols other than `ℓ` are. -/
private theorem exists_other_symbols [DecidableEq ι] {k r : ℕ} {sym : Fin (k + r) → ι}
    (hsym : Function.Injective sym) (ℓ : Fin (k + r)) {erased : Fin (k + r) → Bool}
    (h : ¬ MdsFecRecoverable erased) {fails : ι → Prop}
    (hfails : ∀ j, erased j = true → fails (sym j)) :
    ∃ S ⊆ (Finset.univ.erase ℓ).image sym, S.card = r ∧ ∀ x ∈ S, fails x := by
  have hlt : r < (Finset.univ.filter fun j : Fin (k + r) => erased j = true).card := not_le.1 h
  have hle : r ≤ ((Finset.univ.filter fun j : Fin (k + r) => erased j = true).erase ℓ).card := by
    have := Finset.pred_card_le_card_erase
      (s := Finset.univ.filter fun j : Fin (k + r) => erased j = true) (a := ℓ)
    omega
  obtain ⟨S, hS, hSr⟩ := Finset.exists_subset_card_eq hle
  refine ⟨S.image sym, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.2
      ⟨(Finset.mem_erase.1 (hS hj)).1, Finset.mem_univ _⟩)
  · rw [Finset.card_image_of_injective _ hsym, hSr]
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact hfails j (Finset.mem_filter.1 (Finset.mem_erase.1 (hS hj)).2).2

/-- **A block fails in spite of the code and of the retransmissions** (`fecArq_block_miss_le`).
The `k + r` symbols of a systematic code block are the distinct messages `sym j`, and the block of
audio carried by symbol `ℓ` is sent as `att 0 = sym ℓ` and again as `att 1, …, att (K - 1)`.
Message `x` fails when `W ∈ T x`, a failure at its time (`T = failsBy lost delay L` for a deadline
`L`: lost, or later than `L`), or when its drop flag is set; the flags are independent of each other
and of `W`, each set with probability at most `p`. If the block is missed only when all its `K`
messages fail and more than `r` symbols of the code block fail, its probability is at most
`p^K (C(k + r - 1, r) p^r + ∑ P(W ∈ T (sym j)))` over the other symbols `j`, plus the sum over the
first attempt `a` and the last attempt `a + s` that fail at their times of
`p^(K - 1 - s) P(W ∈ T (att a) ∩ T (att (a + s)))`. -/
theorem fecArq_block_miss_le [IsProbabilityMeasure P] (hW : IndepFun W (fun ω x => drop x ω) P)
    (hdrop : iIndepFun drop P) (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) (hT : ∀ x, MeasurableSet (T x))
    {k r K : ℕ} {sym : Fin (k + r) → ι} (hsym : Function.Injective sym) {ℓ : Fin (k + r)}
    {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio K)) (hown : att 0 = sym ℓ)
    (hnew : ∀ i, 1 ≤ i → i < K → ∀ j, att i ≠ sym j) {missed : Set Ω}
    (harq : ∀ ω ∈ missed, ∀ i < K, W ω ∈ T (att i) ∨ drop (att i) ω = true)
    (hfec : ∀ ω ∈ missed, ∃ erased : Fin (k + r) → Bool, ¬ MdsFecRecoverable erased
      ∧ ∀ j, erased j = true → W ω ∈ T (sym j) ∨ drop (sym j) ω = true) :
    P missed ≤ ENNReal.ofReal (p ^ K) * (ENNReal.ofReal (((k + r - 1).choose r : ℝ) * p ^ r)
          + ∑ j ∈ Finset.univ.erase ℓ, P (W ⁻¹' T (sym j)))
      + ∑ a ∈ Finset.range K, ∑ s ∈ Finset.range (K - a),
          ENNReal.ofReal (p ^ (K - 1 - s)) * P (W ⁻¹' (T (att a) ∩ T (att (a + s)))) := by
  classical
  have hO : ∀ i < K, att i ∉ (Finset.univ.erase ℓ).image sym := fun i hi hmem => by
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmem
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact (Finset.mem_erase.1 hj).1 (hsym (hji.trans hown))
    · exact hnew i hi0 hi j hji.symm
  have h := attempts_fail_le hW hdrop hp0 hp hT (r := r) hatt hO
  rw [Finset.card_image_of_injective _ hsym, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.sum_image fun j _ j' _ hjj => hsym hjj] at h
  refine (measure_mono ?_).trans h
  intro ω hω
  obtain ⟨erased, hnot, herased⟩ := hfec ω hω
  exact ⟨harq ω hω, exists_other_symbols hsym ℓ hnot herased⟩

/-- **A block fails in spite of the code and of the retransmissions, by the distance of the
attempts** (`fecArq_block_miss_le_attemptsBound`): `fecArq_block_miss_le` with a bound `d s` of the
probability that two attempts `s` apart both fail at their times, and `d 0` for the other
symbols. -/
theorem fecArq_block_miss_le_attemptsBound [IsProbabilityMeasure P]
    (hW : IndepFun W (fun ω x => drop x ω) P) (hdrop : iIndepFun drop P) (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) (hT : ∀ x, MeasurableSet (T x))
    {k r K : ℕ} {sym : Fin (k + r) → ι} (hsym : Function.Injective sym) {ℓ : Fin (k + r)}
    {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio K)) (hown : att 0 = sym ℓ)
    (hnew : ∀ i, 1 ≤ i → i < K → ∀ j, att i ≠ sym j) {missed : Set Ω}
    (harq : ∀ ω ∈ missed, ∀ i < K, W ω ∈ T (att i) ∨ drop (att i) ω = true)
    (hfec : ∀ ω ∈ missed, ∃ erased : Fin (k + r) → Bool, ¬ MdsFecRecoverable erased
      ∧ ∀ j, erased j = true → W ω ∈ T (sym j) ∨ drop (sym j) ω = true)
    {d : ℕ → ℝ} (hd0 : ∀ s, 0 ≤ d s)
    (hd : ∀ a s, a + s < K → P (W ⁻¹' (T (att a) ∩ T (att (a + s)))) ≤ ENNReal.ofReal (d s))
    (hdsym : ∀ j ≠ ℓ, P (W ⁻¹' T (sym j)) ≤ ENNReal.ofReal (d 0)) :
    P missed ≤ ENNReal.ofReal (attemptsBound K (k + r - 1) r p d) := by
  have hcard : (Finset.univ.erase ℓ).card = k + r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h := attempts_sum_le (O := Finset.univ.erase ℓ) (q := fun j => P (W ⁻¹' T (sym j))) (r := r)
    hp0 hd0 hd fun j hj => hdsym j (Finset.mem_erase.1 hj).1
  rw [hcard] at h
  exact (fecArq_block_miss_le hW hdrop hp0 hp hT hsym hatt hown hnew harq hfec).trans h

end RepeatedAttempts

/-! ### The loss of messages to outages and to bursts of losses during storms -/

section EpisodeLosses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Independent random times** (`measure_mem_le_of_indepFun`): a bound of the probability of an
event of `Y` that holds for every fixed value of `τ` holds for a random `τ` independent of `Y`. -/
theorem measure_mem_le_of_indepFun {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
    [IsProbabilityMeasure P] {τ : Ω → γ} {Y : Ω → β} (hτ : AEMeasurable τ P)
    (hY : AEMeasurable Y P) (hind : IndepFun τ Y P) {S : Set (γ × β)} (hS : MeasurableSet S)
    {b : ℝ≥0∞} (hb : ∀ s, P {ω | (s, Y ω) ∈ S} ≤ b) : P {ω | (τ ω, Y ω) ∈ S} ≤ b := by
  have : IsProbabilityMeasure (P.map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have heq : P {ω | (τ ω, Y ω) ∈ S} = ∫⁻ s, P {ω | (s, Y ω) ∈ S} ∂(P.map τ) := by
    change P ((fun ω => (τ ω, Y ω)) ⁻¹' S) = _
    rw [← Measure.map_apply_of_aemeasurable (hτ.prodMk hY) hS,
      (indepFun_iff_map_prod_eq_prod_map_map hτ hY).mp hind, Measure.prod_apply hS]
    refine lintegral_congr fun s => ?_
    rw [Measure.map_apply_of_aemeasurable hY (measurable_prodMk_left hS)]
    rfl
  rw [heq]
  exact (lintegral_mono hb).trans (by simp)

/-- **The paths of the episodes that lose messages on a link** (`LossPaths`): the cumulative lengths
of the link's outages; of the storms on the medium of the sending host and on the shared channel;
and of the bursts of losses, which take effect only during a storm. -/
abbrev LossPaths := (ℝ → ℝ) × ((ℝ → ℝ) × (ℝ → ℝ)) × (ℝ → ℝ)

/-- **The times of a message** (`MessageTimes`): its release onto the link, its departure from the
sending host, and its access to the shared channel. -/
abbrev MessageTimes := ℝ × ℝ × ℝ

/-- **A message is lost to an episode** (`EpisodeLoss`): the link is in an outage at its release, or
a storm, on the medium of the sending host at its departure or on the shared channel at its access,
coincides with a burst of losses at its departure. -/
def EpisodeLoss (x : LossPaths) (τ : MessageTimes) : Prop :=
  0 < backlogM x.1 τ.1
    ∨ ((0 < backlogM x.2.1.1 τ.2.1 ∨ 0 < backlogM x.2.1.2 τ.2.2) ∧ 0 < backlogM x.2.2 τ.2.1)

/-- A positive backlog of a measurable path at a measurable time is a measurable event. -/
private theorem measurableSet_backlogM_pos {α : Type*} [MeasurableSpace α] {x : α → ℝ → ℝ}
    {t : α → ℝ} (hx : Measurable x) (ht : Measurable t) :
    MeasurableSet {a | 0 < backlogM (x a) (t a)} := by
  have h : Measurable fun a => backlogM (x a) (t a) :=
    Measurable.comp (g := fun q : (ℝ → ℝ) × ℝ => backlogM q.1 q.2) (f := fun a => (x a, t a))
      measurable_backlogM (hx.prodMk ht)
  exact measurableSet_lt measurable_const h

/-- The loss of a message to an episode is a measurable event of its times and the paths. -/
theorem measurableSet_episodeLoss :
    MeasurableSet {q : MessageTimes × LossPaths | EpisodeLoss q.2 q.1} := by
  have ho : MeasurableSet {q : MessageTimes × LossPaths | 0 < backlogM q.2.1 q.1.1} :=
    measurableSet_backlogM_pos (by fun_prop) (by fun_prop)
  have hm : MeasurableSet {q : MessageTimes × LossPaths | 0 < backlogM q.2.2.1.1 q.1.2.1} :=
    measurableSet_backlogM_pos (by fun_prop) (by fun_prop)
  have hc : MeasurableSet {q : MessageTimes × LossPaths | 0 < backlogM q.2.2.1.2 q.1.2.2} :=
    measurableSet_backlogM_pos (by fun_prop) (by fun_prop)
  have hl : MeasurableSet {q : MessageTimes × LossPaths | 0 < backlogM q.2.2.2 q.1.2.1} :=
    measurableSet_backlogM_pos (by fun_prop) (by fun_prop)
  exact ho.union ((hm.union hc).inter hl)

variable {Y : Ω → LossPaths}

/-- The outage of the link at the time `t`, as a set of paths. -/
private theorem measurableSet_pathPos (t : ℝ) : MeasurableSet {x : ℝ → ℝ | 0 < backlogM x t} :=
  measurableSet_backlogM_pos (x := fun x : ℝ → ℝ => x) measurable_id measurable_const

/-- The storms at the times `τ`, on either medium, as a set of paths. -/
private def stormAt (τ : MessageTimes) : Set ((ℝ → ℝ) × (ℝ → ℝ)) :=
  {x | 0 < backlogM x.1 τ.2.1 ∨ 0 < backlogM x.2 τ.2.2}

private theorem measurableSet_stormAt (τ : MessageTimes) : MeasurableSet (stormAt τ) :=
  (measurable_fst (measurableSet_pathPos τ.2.1)).union
    (measurable_snd (measurableSet_pathPos τ.2.2))

/-- The storms at the times `τ` that coincide with a burst of losses, as a set of paths. -/
private def gatedAt (τ : MessageTimes) : Set (((ℝ → ℝ) × (ℝ → ℝ)) × (ℝ → ℝ)) :=
  {y | y.1 ∈ stormAt τ ∧ 0 < backlogM y.2 τ.2.1}

private theorem measurableSet_gatedAt (τ : MessageTimes) : MeasurableSet (gatedAt τ) :=
  (measurable_fst (measurableSet_stormAt τ)).inter (measurable_snd (measurableSet_pathPos τ.2.1))

/-- A storm that coincides with a burst of losses has probability at most `(m + c) l`. -/
private theorem measure_gatedAt_le (hgate : IndepFun (fun ω => (Y ω).2.1) (fun ω => (Y ω).2.2) P)
    {m c l : ℝ≥0∞} (hm : ∀ t, P {ω | 0 < backlogM (Y ω).2.1.1 t} ≤ m)
    (hc : ∀ t, P {ω | 0 < backlogM (Y ω).2.1.2 t} ≤ c)
    (hl : ∀ t, P {ω | 0 < backlogM (Y ω).2.2 t} ≤ l) (τ : MessageTimes) :
    P ((fun ω => (Y ω).2) ⁻¹' gatedAt τ) ≤ (m + c) * l := by
  have hset : (fun ω => (Y ω).2) ⁻¹' gatedAt τ = (fun ω => (Y ω).2.1) ⁻¹' stormAt τ
      ∩ (fun ω => (Y ω).2.2) ⁻¹' {x | 0 < backlogM x τ.2.1} := rfl
  rw [hset, hgate.measure_inter_preimage_eq_mul _ _ (measurableSet_stormAt τ)
    (measurableSet_pathPos τ.2.1)]
  exact mul_le_mul' ((measure_union_le _ _).trans (add_le_add (hm _) (hc _))) (hl _)

/-- **A message is lost to an episode** (`measure_episodeLoss_le`): with the bounds `o` of the
probability of an outage, `m` and `c` of that of a storm on either medium, and `l` of that of a
burst of losses, and the bursts independent of the storms, a message is lost to an episode with
probability at most `o + (m + c) l`. -/
theorem measure_episodeLoss_le (hgate : IndepFun (fun ω => (Y ω).2.1) (fun ω => (Y ω).2.2) P)
    {o m c l : ℝ≥0∞} (ho : ∀ t, P {ω | 0 < backlogM (Y ω).1 t} ≤ o)
    (hm : ∀ t, P {ω | 0 < backlogM (Y ω).2.1.1 t} ≤ m)
    (hc : ∀ t, P {ω | 0 < backlogM (Y ω).2.1.2 t} ≤ c)
    (hl : ∀ t, P {ω | 0 < backlogM (Y ω).2.2 t} ≤ l) (τ : MessageTimes) :
    P {ω | EpisodeLoss (Y ω) τ} ≤ o + (m + c) * l :=
  (measure_union_le _ _).trans (add_le_add (ho _) (measure_gatedAt_le hgate hm hc hl τ))

/-- **Two messages are both lost to episodes** (`measure_two_episodeLoss_le`): with `o`, `m`, `c`,
`l` as in `measure_episodeLoss_le` and the bounds `o₂`, `m₂`, `c₂`, `l₂` of the probability that
each process is in an episode at the times of both messages, the outages independent of the rest,
the bursts of the storms, and the two storms of each other, both messages are lost to episodes with
probability at most `o₂ + (m₂ + c₂ + 2 m c) l₂ + 2 o (m + c) l`. -/
theorem measure_two_episodeLoss_le
    (hout : IndepFun (fun ω => (Y ω).1) (fun ω => (Y ω).2) P)
    (hgate : IndepFun (fun ω => (Y ω).2.1) (fun ω => (Y ω).2.2) P)
    (hstorm : IndepFun (fun ω => (Y ω).2.1.1) (fun ω => (Y ω).2.1.2) P)
    {o m c l o₂ m₂ c₂ l₂ : ℝ≥0∞} (ho : ∀ t, P {ω | 0 < backlogM (Y ω).1 t} ≤ o)
    (hm : ∀ t, P {ω | 0 < backlogM (Y ω).2.1.1 t} ≤ m)
    (hc : ∀ t, P {ω | 0 < backlogM (Y ω).2.1.2 t} ≤ c)
    (hl : ∀ t, P {ω | 0 < backlogM (Y ω).2.2 t} ≤ l) {τ τ' : MessageTimes}
    (ho₂ : P {ω | 0 < backlogM (Y ω).1 τ.1 ∧ 0 < backlogM (Y ω).1 τ'.1} ≤ o₂)
    (hm₂ : P {ω | 0 < backlogM (Y ω).2.1.1 τ.2.1 ∧ 0 < backlogM (Y ω).2.1.1 τ'.2.1} ≤ m₂)
    (hc₂ : P {ω | 0 < backlogM (Y ω).2.1.2 τ.2.2 ∧ 0 < backlogM (Y ω).2.1.2 τ'.2.2} ≤ c₂)
    (hl₂ : P {ω | 0 < backlogM (Y ω).2.2 τ.2.1 ∧ 0 < backlogM (Y ω).2.2 τ'.2.1} ≤ l₂) :
    P {ω | EpisodeLoss (Y ω) τ ∧ EpisodeLoss (Y ω) τ'}
      ≤ o₂ + (m₂ + c₂ + 2 * (m * c)) * l₂ + 2 * (o * ((m + c) * l)) := by
  set G : MessageTimes → Set Ω := fun s => (fun ω => (Y ω).2) ⁻¹' gatedAt s
  set O : MessageTimes → Set Ω := fun s => (fun ω => (Y ω).1) ⁻¹' {x | 0 < backlogM x s.1}
  have hcover : {ω | EpisodeLoss (Y ω) τ ∧ EpisodeLoss (Y ω) τ'}
      ⊆ (O τ ∩ O τ' ∪ G τ ∩ G τ') ∪ (O τ ∩ G τ' ∪ O τ' ∩ G τ) := by
    rintro ω ⟨h | h, h' | h'⟩
    · exact Or.inl (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h', h⟩)
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  have hmixed : ∀ s s', P (O s ∩ G s') ≤ o * ((m + c) * l) := fun s s' => by
    rw [hout.measure_inter_preimage_eq_mul _ _ (measurableSet_pathPos s.1)
      (measurableSet_gatedAt s')]
    exact mul_le_mul' (ho _) (measure_gatedAt_le hgate hm hc hl s')
  have hstorms : P ((fun ω => (Y ω).2.1) ⁻¹' (stormAt τ ∩ stormAt τ'))
      ≤ m₂ + c₂ + 2 * (m * c) := by
    set A : MessageTimes → Set Ω := fun s => (fun ω => (Y ω).2.1.1) ⁻¹' {x | 0 < backlogM x s.2.1}
    set B : MessageTimes → Set Ω := fun s => (fun ω => (Y ω).2.1.2) ⁻¹' {x | 0 < backlogM x s.2.2}
    have hcov : (fun ω => (Y ω).2.1) ⁻¹' (stormAt τ ∩ stormAt τ')
        ⊆ (A τ ∩ A τ' ∪ B τ ∩ B τ') ∪ (A τ ∩ B τ' ∪ A τ' ∩ B τ) := by
      rintro ω ⟨h | h, h' | h'⟩
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h', h⟩)
      · exact Or.inl (Or.inr ⟨h, h'⟩)
    have hone : ∀ s s', P (A s ∩ B s') ≤ m * c := fun s s' => by
      rw [hstorm.measure_inter_preimage_eq_mul _ _ (measurableSet_pathPos s.2.1)
        (measurableSet_pathPos s'.2.2)]
      exact mul_le_mul' (hm _) (hc _)
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hm₂ hc₂)) ((measure_union_le _ _).trans
      ((add_le_add (hone _ _) (hone _ _)).trans_eq (two_mul _).symm))))
  have hboth : P (G τ ∩ G τ') ≤ (m₂ + c₂ + 2 * (m * c)) * l₂ := by
    have hset : G τ ∩ G τ' = (fun ω => (Y ω).2.1) ⁻¹' (stormAt τ ∩ stormAt τ')
        ∩ (fun ω => (Y ω).2.2) ⁻¹' ({x | 0 < backlogM x τ.2.1} ∩ {x | 0 < backlogM x τ'.2.1}) := by
      ext ω
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
    rw [hset, hgate.measure_inter_preimage_eq_mul _ _
      ((measurableSet_stormAt τ).inter (measurableSet_stormAt τ'))
      ((measurableSet_pathPos τ.2.1).inter (measurableSet_pathPos τ'.2.1))]
    exact mul_le_mul' hstorms hl₂
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ho₂ hboth)) ((measure_union_le _ _).trans
    ((add_le_add (hmixed _ _) (hmixed _ _)).trans_eq (two_mul _).symm))))

end EpisodeLosses

/-! ### Closed forms for episodes with two-phase lengths -/

section TwoPhase

/-- The exponential law of rate `r > 0` gives `(x, ∞)` the mass `e^(-r x)`, for `x ≥ 0`. -/
theorem expMeasure_Ioi {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Set.Ioi x) = ENNReal.ofReal (Real.exp (-r * x)) := by
  have := isProbabilityMeasure_expMeasure hr
  have hIic : expMeasure r (Set.Iic x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ y in Set.Iic x, exponentialPDF r y = _
    rw [lintegral_exponentialPDF_eq_antiDeriv hr x, ite_eq_left hx]
  have hle : Real.exp (-(r * x)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hIic, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 hle), sub_sub_cancel, neg_mul]

/-- **Episodes with two-phase lengths** (`TwoPhaseEpisodes`): `rate` onsets per second; a length has
the exponential law of rate `rate₁` with probability `weight`, and that of rate `rate₂` otherwise.
An exponential law is the case `weight = 1`. `tilt` and `span` are free parameters of the bounds:
the exponent at which the exponential moment of a length is taken, and the largest distance of two
times that the bound `twice` uses. -/
structure TwoPhaseEpisodes where
  /-- Onsets per second. -/
  rate : ℝ
  /-- Probability of the first phase. -/
  weight : ℝ
  /-- Rate of the first phase, per second. -/
  rate₁ : ℝ
  /-- Rate of the second phase, per second. -/
  rate₂ : ℝ
  /-- Exponent of the exponential moment, per second. -/
  tilt : ℝ
  /-- Largest distance of two times that `twice` uses, in seconds. -/
  span : ℝ

namespace TwoPhaseEpisodes

variable (e : TwoPhaseEpisodes)

/-- The law of the lengths. -/
def law : Measure ℝ :=
  ENNReal.ofReal e.weight • expMeasure e.rate₁ + ENNReal.ofReal (1 - e.weight) • expMeasure e.rate₂

/-- The mean length, `weight / rate₁ + (1 - weight) / rate₂`. -/
def mean : ℝ := e.weight / e.rate₁ + (1 - e.weight) / e.rate₂

/-- The exponential moment of a length at the exponent `tilt`. -/
def mgf : ℝ :=
  e.weight * (e.rate₁ / (e.rate₁ - e.tilt)) + (1 - e.weight) * (e.rate₂ / (e.rate₂ - e.tilt))

/-- **The load** (`load`), `rate · mean`, which bounds the probability of a positive backlog. -/
def load : ℝ := e.rate * e.mean

/-- The factor `rate (mgf - 1) / tilt` of the bound for each further episode. -/
def ratio : ℝ := e.rate * (e.mgf - 1) / e.tilt

/-- **The bound of the probability of a backlog above `s`** (`longer`), with an upper bound `E x` of
`e^(-x)`: one episode that covers `s`, or two and more. -/
def longer (E : ℝ → ℝ) (s : ℝ) : ℝ :=
  e.rate * (e.weight / e.rate₁ * E (e.rate₁ * s) + (1 - e.weight) / e.rate₂ * E (e.rate₂ * s))
    + e.load / (1 - e.ratio) * e.ratio * E (e.tilt * s)

/-- The distance that `twice` uses for two times at least `s` apart: the smaller of `s` and
`span`. -/
def used (s : ℝ) : ℝ := if s ≤ e.span then s else e.span

/-- **The bound of the probability of a positive backlog at two times** (`twice`) at least `s`
apart: the backlog before the second is above the distance used, or an episode begins within it. -/
def twice (E : ℝ → ℝ) (s : ℝ) : ℝ := e.longer E (e.used s) + e.load * (e.rate * e.used s)

/-- **Admissible parameters** (`Valid`): a rate, a law, an exponent at which the law has an
exponential moment and the backlog is stable, and a distance. -/
structure Valid : Prop where
  /-- `0 ≤ rate`. -/
  rate_nonneg : 0 ≤ e.rate
  /-- `0 ≤ weight`. -/
  weight_nonneg : 0 ≤ e.weight
  /-- `weight ≤ 1`. -/
  weight_le_one : e.weight ≤ 1
  /-- `0 < tilt`. -/
  tilt_pos : 0 < e.tilt
  /-- `tilt < rate₁`. -/
  tilt_lt₁ : e.tilt < e.rate₁
  /-- `tilt < rate₂`. -/
  tilt_lt₂ : e.tilt < e.rate₂
  /-- `rate (mgf - 1) < tilt`. -/
  stable : e.rate * (e.mgf - 1) < e.tilt
  /-- `0 ≤ span`. -/
  span_nonneg : 0 ≤ e.span

variable {e} (hv : e.Valid)
include hv

/-- The rate of the first phase is positive. -/
theorem Valid.rate₁_pos : 0 < e.rate₁ := hv.tilt_pos.trans hv.tilt_lt₁

/-- The rate of the second phase is positive. -/
theorem Valid.rate₂_pos : 0 < e.rate₂ := hv.tilt_pos.trans hv.tilt_lt₂

/-- The second phase has a nonnegative probability. -/
theorem Valid.one_sub_weight_nonneg : 0 ≤ 1 - e.weight := sub_nonneg.2 hv.weight_le_one

/-- The lengths have an exponential moment. -/
theorem Valid.subExp : SubExpLaw e.law e.tilt e.mgf := by
  have h₁ := expMeasure_subExp hv.rate₁_pos hv.tilt_pos hv.tilt_lt₁
  have h₂ := expMeasure_subExp hv.rate₂_pos hv.tilt_pos hv.tilt_lt₂
  have hw := hv.one_sub_weight_nonneg
  have hM₁ : 0 ≤ e.rate₁ / (e.rate₁ - e.tilt) := zero_le_one.trans h₁.one_le_M
  have hM₂ : 0 ≤ e.rate₂ / (e.rate₂ - e.tilt) := zero_le_one.trans h₂.one_le_M
  have : IsProbabilityMeasure e.law := ⟨by
    have := h₁.prob
    have := h₂.prob
    simp only [law, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hv.weight_nonneg hw, add_sub_cancel, ENNReal.ofReal_one]⟩
  refine SubExpLaw.of_lintegral_le (by simp [law, h₁.nonneg, h₂.nonneg]) hv.tilt_pos ?_
  rw [law, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul, mgf, ENNReal.ofReal_add (mul_nonneg hv.weight_nonneg hM₁) (mul_nonneg hw hM₂),
    ENNReal.ofReal_mul hv.weight_nonneg, ENNReal.ofReal_mul hw]
  exact add_le_add (mul_le_mul' le_rfl h₁.lintegral_exp_le)
    (mul_le_mul' le_rfl h₂.lintegral_exp_le)

/-- **The mean excess of a length** over `B ≥ 0`. -/
theorem Valid.lintegral_excess_le {B : ℝ} (hB : 0 ≤ B) :
    ∫⁻ y, ENNReal.ofReal (y - B) ∂e.law
      ≤ ENNReal.ofReal (e.weight / e.rate₁ * Real.exp (-e.rate₁ * B)
        + (1 - e.weight) / e.rate₂ * Real.exp (-e.rate₂ * B)) := by
  have hw := hv.one_sub_weight_nonneg
  have h := lintegral_excess_le_of_exp_sum (μ := e.law) (Finset.univ : Finset (Fin 2))
    (w := ![e.weight, 1 - e.weight]) (lam := ![e.rate₁, e.rate₂])
    (fun i _ => by fin_cases i <;> simp [hv.weight_nonneg, hv.weight_le_one])
    (fun i _ => by fin_cases i <;> simp [hv.rate₁_pos, hv.rate₂_pos]) (fun x hx => by
      simp only [law, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [expMeasure_Ioi hv.rate₁_pos hx, expMeasure_Ioi hv.rate₂_pos hx, ENNReal.ofReal_add
        (mul_nonneg hv.weight_nonneg (Real.exp_pos _).le) (mul_nonneg hw (Real.exp_pos _).le),
        ENNReal.ofReal_mul hv.weight_nonneg, ENNReal.ofReal_mul hw]) hB
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- The mean length is nonnegative. -/
theorem Valid.mean_nonneg : 0 ≤ e.mean :=
  add_nonneg (div_nonneg hv.weight_nonneg hv.rate₁_pos.le)
    (div_nonneg hv.one_sub_weight_nonneg hv.rate₂_pos.le)

/-- The load is nonnegative. -/
theorem Valid.load_nonneg : 0 ≤ e.load := mul_nonneg hv.rate_nonneg hv.mean_nonneg

/-- The factor for a further episode is nonnegative. -/
theorem Valid.ratio_nonneg : 0 ≤ e.ratio :=
  div_nonneg (mul_nonneg hv.rate_nonneg (sub_nonneg.2 hv.subExp.one_le_M)) hv.tilt_pos.le

/-- The factor for a further episode is below one. -/
theorem Valid.ratio_lt_one : e.ratio < 1 := (div_lt_one hv.tilt_pos).2 hv.stable

/-- The distance used is nonnegative. -/
theorem Valid.used_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ e.used s := by
  unfold used
  split_ifs
  · exact hs
  · exact hv.span_nonneg

omit hv in
/-- The distance used is at most the distance. -/
theorem used_le (s : ℝ) : e.used s ≤ s := by
  unfold used
  split_ifs with h
  · exact le_rfl
  · exact (not_le.1 h).le

/-- The mean excess decays at the exponent `tilt` from the mean length. -/
private theorem Valid.lintegral_excess_le_exp {B : ℝ} (hB : 0 ≤ B) :
    ∫⁻ y, ENNReal.ofReal (y - B) ∂e.law ≤ ENNReal.ofReal (e.mean * Real.exp (-e.tilt * B)) := by
  refine (hv.lintegral_excess_le hB).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mean, add_mul]
  have h₁ : Real.exp (-e.rate₁ * B) ≤ Real.exp (-e.tilt * B) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hv.tilt_lt₁.le) hB)
  have h₂ : Real.exp (-e.rate₂ * B) ≤ Real.exp (-e.tilt * B) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hv.tilt_lt₂.le) hB)
  exact add_le_add
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg hv.weight_nonneg hv.rate₁_pos.le))
    (mul_le_mul_of_nonneg_left h₂ (div_nonneg hv.one_sub_weight_nonneg hv.rate₂_pos.le))

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ → ℝ} {P : Measure Ω}

/-- **A positive backlog** (`Valid.measure_pos_le`): its probability is at most the load. -/
theorem Valid.measure_pos_le (hX : EpisodeProcess e.rate e.law X P) (t : ℝ) :
    P {ω | 0 < backlogM (X ω) t} ≤ ENNReal.ofReal e.load := by
  refine (measure_backlogM_pos_le_load hX hv.subExp hv.stable.le t).trans ?_
  rw [load, ENNReal.ofReal_mul hv.rate_nonneg]
  have h := hv.lintegral_excess_le_exp le_rfl
  simp only [sub_zero, mul_zero, Real.exp_zero, mul_one] at h
  exact mul_le_mul' le_rfl h

variable {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
include hE

/-- `longer E s` is nonnegative. -/
theorem Valid.longer_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ e.longer E s := by
  have hE0 : ∀ x, 0 ≤ x → 0 ≤ E x := fun x hx => (Real.exp_pos _).le.trans (hE x hx)
  exact add_nonneg (mul_nonneg hv.rate_nonneg (add_nonneg
    (mul_nonneg (div_nonneg hv.weight_nonneg hv.rate₁_pos.le)
      (hE0 _ (mul_nonneg hv.rate₁_pos.le hs)))
    (mul_nonneg (div_nonneg hv.one_sub_weight_nonneg hv.rate₂_pos.le)
      (hE0 _ (mul_nonneg hv.rate₂_pos.le hs)))))
    (mul_nonneg (mul_nonneg (div_nonneg hv.load_nonneg (sub_nonneg.2 hv.ratio_lt_one.le))
      hv.ratio_nonneg) (hE0 _ (mul_nonneg hv.tilt_pos.le hs)))

/-- `twice E s` is nonnegative. -/
theorem Valid.twice_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ e.twice E s :=
  add_nonneg (hv.longer_nonneg hE (hv.used_nonneg hs))
    (mul_nonneg hv.load_nonneg (mul_nonneg hv.rate_nonneg (hv.used_nonneg hs)))

/-- **A backlog above `s`** (`Valid.measure_gt_le`): its probability is at most `longer E s`. -/
theorem Valid.measure_gt_le (hX : EpisodeProcess e.rate e.law X P) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P {ω | s < backlogM (X ω) t} ≤ ENNReal.ofReal (e.longer E s) := by
  have hr₁ := hv.rate₁_pos.le
  have hr₂ := hv.rate₂_pos.le
  have hw := hv.one_sub_weight_nonneg
  have hT0 : 0 ≤ e.weight / e.rate₁ * Real.exp (-e.rate₁ * s)
      + (1 - e.weight) / e.rate₂ * Real.exp (-e.rate₂ * s) :=
    add_nonneg (mul_nonneg (div_nonneg hv.weight_nonneg hr₁) (Real.exp_pos _).le)
      (mul_nonneg (div_nonneg hw hr₂) (Real.exp_pos _).le)
  refine (measure_backlogM_gt_le_add_of_load hX hv.subExp hv.mean_nonneg
    (fun B hB => hv.lintegral_excess_le_exp hB) hv.stable t hs hT0
    (hv.lintegral_excess_le hs)).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [neg_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hE _ (mul_nonneg hr₁ hs)) (div_nonneg hv.weight_nonneg hr₁))
    (mul_le_mul_of_nonneg_left (hE _ (mul_nonneg hr₂ hs)) (div_nonneg hw hr₂))) hv.rate_nonneg)
    (mul_le_mul_of_nonneg_left (hE _ (mul_nonneg hv.tilt_pos.le hs))
      (mul_nonneg (div_nonneg hv.load_nonneg (sub_nonneg.2 hv.ratio_lt_one.le)) hv.ratio_nonneg))

/-- **A positive backlog at two times** (`Valid.measure_two_le`): its probability is at most
`twice E s` for two times at least `s` apart. -/
theorem Valid.measure_two_le (hX : EpisodeProcess e.rate e.law X P) {t t' s : ℝ} (hs : 0 ≤ s)
    (ht : t + s ≤ t') :
    P {ω | 0 < backlogM (X ω) t ∧ 0 < backlogM (X ω) t'} ≤ ENNReal.ofReal (e.twice E s) := by
  have hu := hv.used_nonneg hs
  have hexp : 1 - Real.exp (-(e.rate * e.used s)) ≤ e.rate * e.used s := by
    linarith [Real.add_one_le_exp (-(e.rate * e.used s))]
  refine (measure_two_backlogM_pos_le hX hu
    ((add_le_add le_rfl (used_le (e := e) s)).trans ht)).trans ?_
  rw [twice, ENNReal.ofReal_add (hv.longer_nonneg hE hu)
    (mul_nonneg hv.load_nonneg (mul_nonneg hv.rate_nonneg hu)), ENNReal.ofReal_mul hv.load_nonneg]
  exact add_le_add (hv.measure_gt_le hE hX t hu)
    (mul_le_mul' (hv.measure_pos_le hX t) (ENNReal.ofReal_le_ofReal hexp))

end TwoPhaseEpisodes

/-- **A rational upper bound of `e^(-x)`** (`expNegUpper`): the reciprocal of the first `n` terms of
the series of `e^x`. -/
def expNegUpper (n : ℕ) (x : ℝ) : ℝ := (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ))⁻¹

/-- `expNegUpper n x` bounds `e^(-x)` from above for `x ≥ 0` and `n ≥ 1` terms. -/
theorem exp_neg_le_expNegUpper {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ expNegUpper n x := by
  have hpos : (0 : ℝ) < ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) := by
    refine lt_of_lt_of_le one_pos ?_
    have h := Finset.single_le_sum (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) (Finset.mem_range.2 hn)
    simpa using h
  rw [Real.exp_neg, expNegUpper]
  exact inv_anti₀ hpos (Real.sum_le_exp_of_nonneg hx n)

end TwoPhase

/-! ### The closed form of the probability that a block fails -/

section LossModel

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {o m c l : TwoPhaseEpisodes}
  {Y : Ω → LossPaths}

/-- **The episodes that lose messages on a link** (`LossModel`): the outages `o`, the storms `m` on
the medium of the sending host and `c` on the shared channel, and the bursts of losses `l` are
processes of episodes with two-phase lengths; the outages are independent of the rest, the bursts of
the storms, and the two storms of each other. -/
structure LossModel (o m c l : TwoPhaseEpisodes) (Y : Ω → LossPaths) (P : Measure Ω) : Prop where
  /-- The parameters of the outages are admissible. -/
  outage_valid : o.Valid
  /-- The parameters of the storms on the medium of the sending host are admissible. -/
  medium_valid : m.Valid
  /-- The parameters of the storms on the shared channel are admissible. -/
  channel_valid : c.Valid
  /-- The parameters of the bursts of losses are admissible. -/
  burst_valid : l.Valid
  /-- The outages. -/
  outage : EpisodeProcess o.rate o.law (fun ω => (Y ω).1) P
  /-- The storms on the medium of the sending host. -/
  medium : EpisodeProcess m.rate m.law (fun ω => (Y ω).2.1.1) P
  /-- The storms on the shared channel. -/
  channel : EpisodeProcess c.rate c.law (fun ω => (Y ω).2.1.2) P
  /-- The bursts of losses. -/
  burst : EpisodeProcess l.rate l.law (fun ω => (Y ω).2.2) P
  /-- The outages are independent of the storms and the bursts. -/
  indep_outage : IndepFun (fun ω => (Y ω).1) (fun ω => (Y ω).2) P
  /-- The bursts are independent of the storms. -/
  indep_burst : IndepFun (fun ω => (Y ω).2.1) (fun ω => (Y ω).2.2) P
  /-- The storms on the two media are independent. -/
  indep_storm : IndepFun (fun ω => (Y ω).2.1.1) (fun ω => (Y ω).2.1.2) P

/-- **The bound of the probability that a message is lost to an episode** (`lossOnce`): an outage,
or a storm on either medium together with a burst of losses. -/
def lossOnce (o m c l : TwoPhaseEpisodes) : ℝ := o.load + (m.load + c.load) * l.load

/-- **The bound of the probability that two messages are both lost to episodes** (`lossTwice`), at
times at least `s` apart. -/
def lossTwice (E : ℝ → ℝ) (o m c l : TwoPhaseEpisodes) (s : ℝ) : ℝ :=
  o.twice E s + (m.twice E s + c.twice E s + 2 * (m.load * c.load)) * l.twice E s
    + 2 * (o.load * ((m.load + c.load) * l.load))

/-- **The bound of the probability that two attempts are lost to episodes** (`lossBound`), for
attempts `s` apart whose times are at least `gap s` apart; for `s = 0`, that one attempt is. -/
def lossBound (E : ℝ → ℝ) (o m c l : TwoPhaseEpisodes) (gap : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s = 0 then lossOnce o m c l else lossTwice E o m c l (gap s)

/-- **The times of two messages are at least `s` apart** (`SpacedBy`): their releases, their
departures, and their accesses to the shared channel. -/
def SpacedBy (τ τ' : MessageTimes) (s : ℝ) : Prop :=
  τ.1 + s ≤ τ'.1 ∧ τ.2.1 + s ≤ τ'.2.1 ∧ τ.2.2 + s ≤ τ'.2.2

/-- `SpacedBy` is a measurable condition of the times. -/
theorem measurableSet_spacedBy (s : ℝ) :
    MeasurableSet {q : MessageTimes × MessageTimes | SpacedBy q.1 q.2 s} := by
  have h₁ : MeasurableSet {q : MessageTimes × MessageTimes | q.1.1 + s ≤ q.2.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h₂ : MeasurableSet {q : MessageTimes × MessageTimes | q.1.2.1 + s ≤ q.2.2.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h₃ : MeasurableSet {q : MessageTimes × MessageTimes | q.1.2.2 + s ≤ q.2.2.2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact h₁.inter (h₂.inter h₃)

namespace LossModel

variable (hY : LossModel o m c l Y P)
include hY

/-- `lossOnce` is nonnegative. -/
theorem lossOnce_nonneg : 0 ≤ lossOnce o m c l :=
  add_nonneg hY.outage_valid.load_nonneg (mul_nonneg
    (add_nonneg hY.medium_valid.load_nonneg hY.channel_valid.load_nonneg)
    hY.burst_valid.load_nonneg)

/-- **One message is lost to an episode**, at any times. -/
theorem measure_episodeLoss_le (τ : MessageTimes) :
    P {ω | EpisodeLoss (Y ω) τ} ≤ ENNReal.ofReal (lossOnce o m c l) := by
  have hm := hY.medium_valid.load_nonneg
  have hc := hY.channel_valid.load_nonneg
  have hl := hY.burst_valid.load_nonneg
  rw [lossOnce, ENNReal.ofReal_add hY.outage_valid.load_nonneg (mul_nonneg (add_nonneg hm hc) hl),
    ENNReal.ofReal_mul (add_nonneg hm hc), ENNReal.ofReal_add hm hc]
  exact V2.measure_episodeLoss_le hY.indep_burst
    (fun t => hY.outage_valid.measure_pos_le hY.outage t)
    (fun t => hY.medium_valid.measure_pos_le hY.medium t)
    (fun t => hY.channel_valid.measure_pos_le hY.channel t)
    (fun t => hY.burst_valid.measure_pos_le hY.burst t) τ

/-- **One message is lost to an episode at independent random times.** -/
theorem measure_episodeLoss_at_le [IsProbabilityMeasure P] (hYm : AEMeasurable Y P)
    {τ : Ω → MessageTimes} (hτ : AEMeasurable τ P) (hind : IndepFun τ Y P) :
    P {ω | EpisodeLoss (Y ω) (τ ω)} ≤ ENNReal.ofReal (lossOnce o m c l) :=
  measure_mem_le_of_indepFun hτ hYm hind measurableSet_episodeLoss hY.measure_episodeLoss_le

variable {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
include hE

/-- `lossTwice` is nonnegative. -/
theorem lossTwice_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ lossTwice E o m c l s := by
  have ho := hY.outage_valid.load_nonneg
  have hm := hY.medium_valid.load_nonneg
  have hc := hY.channel_valid.load_nonneg
  have hl := hY.burst_valid.load_nonneg
  have ho₂ := hY.outage_valid.twice_nonneg hE hs
  have hm₂ := hY.medium_valid.twice_nonneg hE hs
  have hc₂ := hY.channel_valid.twice_nonneg hE hs
  have hl₂ := hY.burst_valid.twice_nonneg hE hs
  unfold lossTwice
  positivity

/-- `lossBound` is nonnegative. -/
theorem lossBound_nonneg {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s) (s : ℕ) :
    0 ≤ lossBound E o m c l gap s := by
  unfold lossBound
  split_ifs
  · exact hY.lossOnce_nonneg
  · exact hY.lossTwice_nonneg hE (hgap s)

/-- **Two messages are both lost to episodes**, at times at least `s` apart. -/
theorem measure_two_episodeLoss_le {τ τ' : MessageTimes} {s : ℝ} (hs : 0 ≤ s)
    (h : SpacedBy τ τ' s) :
    P {ω | EpisodeLoss (Y ω) τ ∧ EpisodeLoss (Y ω) τ'}
      ≤ ENNReal.ofReal (lossTwice E o m c l s) := by
  have ho := hY.outage_valid.load_nonneg
  have hm := hY.medium_valid.load_nonneg
  have hc := hY.channel_valid.load_nonneg
  have hl := hY.burst_valid.load_nonneg
  have ho₂ := hY.outage_valid.twice_nonneg hE hs
  have hm₂ := hY.medium_valid.twice_nonneg hE hs
  have hc₂ := hY.channel_valid.twice_nonneg hE hs
  have hl₂ := hY.burst_valid.twice_nonneg hE hs
  have htwo : ENNReal.ofReal 2 = 2 := by simp
  rw [lossTwice, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add ho₂ (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hm₂ hc₂,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hm, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul ho, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hm hc, htwo]
  exact V2.measure_two_episodeLoss_le hY.indep_outage hY.indep_burst hY.indep_storm
    (fun t => hY.outage_valid.measure_pos_le hY.outage t)
    (fun t => hY.medium_valid.measure_pos_le hY.medium t)
    (fun t => hY.channel_valid.measure_pos_le hY.channel t)
    (fun t => hY.burst_valid.measure_pos_le hY.burst t)
    (hY.outage_valid.measure_two_le hE hY.outage hs h.1)
    (hY.medium_valid.measure_two_le hE hY.medium hs h.2.1)
    (hY.channel_valid.measure_two_le hE hY.channel hs h.2.2)
    (hY.burst_valid.measure_two_le hE hY.burst hs h.2.1)

/-- **Two messages are both lost to episodes at independent random times**, when the times are at
least `s` apart. -/
theorem measure_two_episodeLoss_at_le [IsProbabilityMeasure P] (hYm : AEMeasurable Y P)
    {τ τ' : Ω → MessageTimes} (hτ : AEMeasurable τ P) (hτ' : AEMeasurable τ' P)
    (hind : IndepFun (fun ω => (τ ω, τ' ω)) Y P) {s : ℝ} (hs : 0 ≤ s) :
    P {ω | SpacedBy (τ ω) (τ' ω) s ∧ EpisodeLoss (Y ω) (τ ω) ∧ EpisodeLoss (Y ω) (τ' ω)}
      ≤ ENNReal.ofReal (lossTwice E o m c l s) := by
  have hS : MeasurableSet {q : (MessageTimes × MessageTimes) × LossPaths |
      SpacedBy q.1.1 q.1.2 s ∧ EpisodeLoss q.2 q.1.1 ∧ EpisodeLoss q.2 q.1.2} := by
    have h₁ : MeasurableSet {q : (MessageTimes × MessageTimes) × LossPaths |
        SpacedBy q.1.1 q.1.2 s} := measurable_fst (measurableSet_spacedBy s)
    have h₂ : MeasurableSet {q : (MessageTimes × MessageTimes) × LossPaths |
        EpisodeLoss q.2 q.1.1} :=
      (show Measurable fun q : (MessageTimes × MessageTimes) × LossPaths => (q.1.1, q.2) by
        fun_prop) measurableSet_episodeLoss
    have h₃ : MeasurableSet {q : (MessageTimes × MessageTimes) × LossPaths |
        EpisodeLoss q.2 q.1.2} :=
      (show Measurable fun q : (MessageTimes × MessageTimes) × LossPaths => (q.1.2, q.2) by
        fun_prop) measurableSet_episodeLoss
    exact h₁.inter (h₂.inter h₃)
  refine measure_mem_le_of_indepFun (hτ.prodMk hτ') hYm hind hS fun q => ?_
  by_cases hq : SpacedBy q.1 q.2 s
  · refine (measure_mono fun ω hω => ?_).trans (hY.measure_two_episodeLoss_le hE hs hq)
    exact hω.2
  · have hempty : {ω | (q, Y ω) ∈ {q : (MessageTimes × MessageTimes) × LossPaths |
        SpacedBy q.1.1 q.1.2 s ∧ EpisodeLoss q.2 q.1.1 ∧ EpisodeLoss q.2 q.1.2}} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hq hω.1
    rw [hempty, measure_empty]
    exact zero_le

/-- **A block fails in spite of the code and of the retransmissions, in closed form**
(`fecArq_block_miss_le_of_episodes`): the setting of `fecArq_block_miss_le`, where message `x` has
the times `times ω x`, independent of the episodes `Y` (`LossModel`), and is lost to an episode or,
with probability at most `p`, dropped; the drops are independent of each other and of the times and
the episodes. Outside an event `irregular`, the times of attempts `s` apart are at least `gap s`
apart, and the block is missed only when all its `K` messages are lost and more than `r` symbols of
the code block are; what else makes it miss its deadline, such as a late arrival of a message that
is not lost, belongs to `irregular`. The probability that the block is missed is at most that of
`irregular` plus `attemptsBound K (k + r - 1) r p (lossBound E o m c l gap)`, where `E x` is an
upper bound of `e^(-x)`. -/
theorem fecArq_block_miss_le_of_episodes [IsProbabilityMeasure P] (hYm : AEMeasurable Y P)
    {times : Ω → ι → MessageTimes} (htimes : AEMeasurable times P) (hind : IndepFun times Y P)
    {drop : ι → Ω → Bool} (hW : IndepFun (fun ω => (times ω, Y ω)) (fun ω x => drop x ω) P)
    (hdrop : iIndepFun drop P) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) {k r K : ℕ} {sym : Fin (k + r) → ι}
    (hsym : Function.Injective sym) {ℓ : Fin (k + r)} {att : ℕ → ι}
    (hatt : Set.InjOn att (Set.Iio K)) (hown : att 0 = sym ℓ)
    (hnew : ∀ i, 1 ≤ i → i < K → ∀ j, att i ≠ sym j) {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s)
    {missed irregular : Set Ω}
    (hreg : ∀ ω ∉ irregular, ∀ a s, 1 ≤ s → a + s < K →
      SpacedBy (times ω (att a)) (times ω (att (a + s))) (gap s))
    (harq : ∀ ω ∈ missed, ω ∉ irregular → ∀ i < K,
      EpisodeLoss (Y ω) (times ω (att i)) ∨ drop (att i) ω = true)
    (hfec : ∀ ω ∈ missed, ω ∉ irregular → ∃ erased : Fin (k + r) → Bool,
      ¬ MdsFecRecoverable erased
        ∧ ∀ j, erased j = true → EpisodeLoss (Y ω) (times ω (sym j)) ∨ drop (sym j) ω = true) :
    P missed ≤ P irregular
      + ENNReal.ofReal (attemptsBound K (k + r - 1) r p (lossBound E o m c l gap)) := by
  -- The failures at their times: lost to an episode, with regular spacing.
  set Reg : Set ((ι → MessageTimes) × LossPaths) := ⋂ a, ⋂ s, ⋂ (_ : 1 ≤ s), ⋂ (_ : a + s < K),
    {w | SpacedBy (w.1 (att a)) (w.1 (att (a + s))) (gap s)}
  set T : ι → Set ((ι → MessageTimes) × LossPaths) := fun x =>
    {w | EpisodeLoss w.2 (w.1 x)} ∩ Reg
  have hT : ∀ x, MeasurableSet (T x) := fun x => by
    have h₁ : MeasurableSet {w : (ι → MessageTimes) × LossPaths | EpisodeLoss w.2 (w.1 x)} :=
      (show Measurable fun w : (ι → MessageTimes) × LossPaths => (w.1 x, w.2) by fun_prop)
        measurableSet_episodeLoss
    refine h₁.inter (MeasurableSet.iInter fun a => MeasurableSet.iInter fun s =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
    exact (show Measurable fun w : (ι → MessageTimes) × LossPaths =>
      (w.1 (att a), w.1 (att (a + s))) by fun_prop) (measurableSet_spacedBy (gap s))
  have hone : ∀ x, P ((fun ω => (times ω, Y ω)) ⁻¹' T x)
      ≤ ENNReal.ofReal (lossBound E o m c l gap 0) := fun x => by
    rw [lossBound, ite_eq_left rfl]
    refine (measure_mono ?_).trans (hY.measure_episodeLoss_at_le hYm (τ := fun ω => times ω x)
      ((measurable_pi_apply x).comp_aemeasurable htimes)
      (hind.comp (measurable_pi_apply x) measurable_id))
    intro ω hω
    exact hω.1
  have hpair : ∀ a s, a + s < K →
      P ((fun ω => (times ω, Y ω)) ⁻¹' (T (att a) ∩ T (att (a + s))))
        ≤ ENNReal.ofReal (lossBound E o m c l gap s) := fun a s has => by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact (measure_mono (Set.preimage_mono Set.inter_subset_left)).trans (hone (att a))
    · rw [lossBound, ite_eq_right hs.ne']
      refine (measure_mono ?_).trans (hY.measure_two_episodeLoss_at_le hE hYm
        (τ := fun ω => times ω (att a)) (τ' := fun ω => times ω (att (a + s)))
        ((measurable_pi_apply _).comp_aemeasurable htimes)
        ((measurable_pi_apply _).comp_aemeasurable htimes)
        (hind.comp ((measurable_pi_apply (att a)).prodMk (measurable_pi_apply (att (a + s))))
          measurable_id) (hgap s))
      intro ω hω
      have hReg := hω.1.2
      simp only [Reg, Set.mem_iInter] at hReg
      exact ⟨hReg a s hs has, hω.1.1, hω.2.1⟩
  have hin : ∀ ω ∉ irregular, (times ω, Y ω) ∈ Reg := fun ω hω => by
    simp only [Reg, Set.mem_iInter]
    exact fun a s hs has => hreg ω hω a s hs has
  have hmain := fecArq_block_miss_le_attemptsBound hW hdrop hp0 hp hT hsym hatt hown hnew
    (missed := missed \ irregular)
    (fun ω hω i hi => (harq ω hω.1 hω.2 i hi).imp_left fun h => ⟨h, hin ω hω.2⟩)
    (fun ω hω => by
      obtain ⟨erased, hnot, herased⟩ := hfec ω hω.1 hω.2
      exact ⟨erased, hnot, fun j hj => (herased j hj).imp_left fun h => ⟨h, hin ω hω.2⟩⟩)
    (hY.lossBound_nonneg hE hgap) hpair (fun j _ => hone (sym j))
  refine (measure_mono (fun ω hω => ?_)).trans
    ((measure_union_le irregular (missed \ irregular)).trans (add_le_add le_rfl hmain))
  by_cases h : ω ∈ irregular
  · exact Or.inl h
  · exact Or.inr ⟨hω, h⟩

/-- **All attempts fail, in closed form** (`attempts_miss_le_of_episodes`):
`fecArq_block_miss_le_of_episodes` without a code, for `K ≥ 1` attempts. -/
theorem attempts_miss_le_of_episodes [IsProbabilityMeasure P] (hYm : AEMeasurable Y P)
    {times : Ω → ι → MessageTimes} (htimes : AEMeasurable times P) (hind : IndepFun times Y P)
    {drop : ι → Ω → Bool} (hW : IndepFun (fun ω => (times ω, Y ω)) (fun ω x => drop x ω) P)
    (hdrop : iIndepFun drop P) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) {K : ℕ} (hK : 1 ≤ K) {att : ℕ → ι}
    (hatt : Set.InjOn att (Set.Iio K)) {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s)
    {missed irregular : Set Ω}
    (hreg : ∀ ω ∉ irregular, ∀ a s, 1 ≤ s → a + s < K →
      SpacedBy (times ω (att a)) (times ω (att (a + s))) (gap s))
    (harq : ∀ ω ∈ missed, ω ∉ irregular → ∀ i < K,
      EpisodeLoss (Y ω) (times ω (att i)) ∨ drop (att i) ω = true) :
    P missed ≤ P irregular
      + ENNReal.ofReal (attemptsBound K 0 0 p (lossBound E o m c l gap)) :=
  hY.fecArq_block_miss_le_of_episodes hE hYm htimes hind hW hdrop hp0 hp (k := 1) (r := 0)
    (sym := fun _ => att 0) (fun i j _ => Fin.ext (by omega)) (ℓ := ⟨0, by omega⟩) hatt rfl
    (fun i hi hiK _ h => by
      have := hatt (Set.mem_Iio.2 hiK) (Set.mem_Iio.2 (by omega : 0 < K)) h
      omega) hgap hreg harq
    fun ω hω hin => ⟨fun _ => true, by simp [MdsFecRecoverable, mdsErasureCount],
      fun _ _ => harq ω hω hin 0 (by omega)⟩

end LossModel

end LossModel

end Unisono.Solutions.Optimal.V2
