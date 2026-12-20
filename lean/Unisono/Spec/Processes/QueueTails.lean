/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Processes.Backlog
public import Unisono.Spec.Processes.PauseLaw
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
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

@[expose] public noncomputable section

namespace Unisono.Spec.QueueTails

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec
open Unisono.Spec.Processes (IsBacklog sumLaw pauseLaw)

section BacklogAndProcess

/-- Rational approximation strictly above `t`, within `1 / (n + 1)` of `t`. -/
def ratAfter (n : ℕ) (t : ℝ) : ℚ :=
  ((⌊t * ((n : ℝ) + 1)⌋ : ℚ) + 1) / ((n : ℚ) + 1)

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
definitionally matching `Processes.backlogM`. -/
def backlogM (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨆ q : {q : ℚ // 0 ≤ q}, valueAfter X t - valueAfter X (t - (q : ℚ)) - (q : ℚ)

/-- Right-continuous expression for `backlogM` as a supremum over nonnegative rationals. -/
theorem backlogM_eq_iSup {X : ℝ → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (t : ℝ) :
    backlogM X t = ⨆ q : {q : ℚ // 0 ≤ q}, X t - X (t - (q : ℚ)) - (q : ℚ) := by
  unfold backlogM; simp only [valueAfter_eq (hright _)]

/-- On a monotone right-continuous path, `backlogM X t` equals any `Processes.IsBacklog`. -/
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

end BacklogAndProcess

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

end SubExpLaws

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

end QueueTailBounds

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

variable {Ω : Type*} [MeasurableSpace Ω] {rate : ℝ} {μ : Measure ℝ}
  {X : Ω → ℝ → ℝ} {P : Measure Ω}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

variable {Ω ι γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] {P : Measure Ω}
  {W : Ω → γ} {drop : ι → Ω → Bool} {T : ι → Set γ} {p : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}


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

variable {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
include hE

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

end TwoPhaseEpisodes

end TwoPhase

end Unisono.Spec.QueueTails
