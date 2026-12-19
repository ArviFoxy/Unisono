/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.FastArqBounds
public import Unisono.Solutions.Optimal.DependentConcentrationV2
public import Unisono.Solutions.Optimal.ErgodicBridgesV2
public import Unisono.Spec.Models.StreamingWorld

/-!
# Constructive Sub-Exponential Witnesses, Stability, and Numerical Tail Evaluators

Compact, closed-form witness builders so `OptimalWithinV3` and regime-evaluation
theorems can instantiate `SubExpLaw`, `MemberSubExp`, `JitterSubExp`, `MemberStable`,
`AdmissiblePause`, positive lower bounds on `backlogHDecay`, `norm_num`-friendly
exponential tail bounds, and `vanTreesFactor` upper bounds across wired, Wi-Fi,
hybrid, and asymmetric regimes in single-line calls:

1. **Constructive `SubExpLaw`, `MemberSubExp`, `JitterSubExp` & `ClusteredBurstLaw`
   builders:** `subExpLaw_dirac_zero`, `subExpLaw_dirac_const`, `subExpLaw_bounded`,
   `subExpLaw_expMeasure`, `subExpLaw_expMeasure_half`, `subExpLaw_clusteredBurst`,
   `subExpLaw_clusteredBurst_exp`, `clusteredBurstLaw_of_exp`, and uniform
   `MemberSubExp` / `JitterSubExp` assembly lemmas.
2. **Constructive `AdmissiblePause`, `backlogHDecay` & `MemberStable` witnesses:**
   self-contained rational bounds `2 / 3 < Real.log 2 < 7 / 10`, rational lower bounds
   on `backlogHDecay`, `AdmissiblePause` constructors free of transcendental terms,
   and `MemberStable` / combined stability builders.
3. **Closed-form numerical tail & `vanTreesFactor` evaluators:** `norm_num`-friendly
   rational upper bounds on `Real.exp (-x)` (`1 / (1 + x + x^2 / 2)`, `(1 / 2)^n`,
   `(2 / 5)^n`, `(3 / 8)^n`, power-split bounds), `backlogWindowTail` /
   `redrawnWindowTail` evaluators, and closed-form `vanTreesFactor m` bounds at
   general `k_min > 2` as well as `k_min = 50`, `20`, `10`, and `3`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory ProbabilityTheory
open Unisono.Solutions.Optimal.V2
open scoped ENNReal NNReal

/-! ## Section 1 — Constructive `SubExpLaw`, `ClusteredBurstLaw`, `MemberSubExp` & `JitterSubExp` -/

section SubExpBuilders

/-- **Dirac at zero:** `Measure.dirac (0 : ℝ)` satisfies `SubExpLaw` with `M = 1`
for every `θ > 0`. -/
theorem subExpLaw_dirac_zero {θ : ℝ} (hθ : 0 < θ) :
    SubExpLaw (Measure.dirac (0 : ℝ)) θ 1 := by
  simpa using dirac_subExp (ℓ := (0 : ℝ)) le_rfl hθ

/-- **Dirac at a nonnegative constant:** `Measure.dirac a` (`0 ≤ a`) satisfies
`SubExpLaw` with `M = Real.exp (θ * a)` for every `θ > 0`. -/
theorem subExpLaw_dirac_const {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) :
    SubExpLaw (Measure.dirac a) θ (Real.exp (θ * a)) :=
  dirac_subExp ha hθ

/-- `Measure.dirac a` (`0 ≤ a`) satisfies `SubExpLaw` with any upper bound
`M ≥ Real.exp (θ * a)`. -/
theorem subExpLaw_dirac_const_le {a θ M : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ)
    (hM : Real.exp (θ * a) ≤ M) :
    SubExpLaw (Measure.dirac a) θ M :=
  (subExpLaw_dirac_const ha hθ).mono_M hM

/-- Elementary rational upper bound on `Real.exp x` for `x < 1`:
`Real.exp x ≤ 1 / (1 - x)`. -/
theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx
  have h2 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have h3 : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ h1 h2
  rw [Real.exp_neg, inv_inv] at h3
  rwa [one_div]

/-- Purely rational `SubExpLaw` witness for `Measure.dirac a` (`0 ≤ a`) whenever
`θ * a < 1`: `M = 1 / (1 - θ * a)`. -/
theorem subExpLaw_dirac_const_rational {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ)
    (hsmall : θ * a < 1) :
    SubExpLaw (Measure.dirac a) θ (1 / (1 - θ * a)) :=
  subExpLaw_dirac_const_le ha hθ (exp_le_inv_one_sub hsmall)

/-- Any probability law supported on `[0, b]` satisfies `SubExpLaw` with
`M = Real.exp (θ * b)` for every `θ > 0`. -/
theorem subExpLaw_bounded {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : μ (Set.Iio 0) = 0) {b θ : ℝ} (hb : μ (Set.Ioi b) = 0) (hθ : 0 < θ) :
    SubExpLaw μ θ (Real.exp (θ * b)) :=
  bounded_subExp hnn hb hθ

/-- Bounded-support `SubExpLaw` witness with any upper bound `M ≥ Real.exp (θ * b)`. -/
theorem subExpLaw_bounded_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : μ (Set.Iio 0) = 0) {b θ M : ℝ} (hb : μ (Set.Ioi b) = 0)
    (hθ : 0 < θ) (hM : Real.exp (θ * b) ≤ M) :
    SubExpLaw μ θ M :=
  (bounded_subExp hnn hb hθ).mono_M hM

/-- Purely rational `SubExpLaw` witness for a law supported on `[0, b]` whenever
`θ * b < 1`: `M = 1 / (1 - θ * b)`. -/
theorem subExpLaw_bounded_rational {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : μ (Set.Iio 0) = 0) {b θ : ℝ} (hb : μ (Set.Ioi b) = 0)
    (hθ : 0 < θ) (hsmall : θ * b < 1) :
    SubExpLaw μ θ (1 / (1 - θ * b)) :=
  subExpLaw_bounded_le hnn hb hθ (exp_le_inv_one_sub hsmall)

/-- **Exponential law `expMeasure rate` (`rate > 0`, mean `1 / rate`):**
satisfies `SubExpLaw` for every `0 < θ < rate` with exact closed-form MGF
`M = rate / (rate - θ)`. -/
theorem subExpLaw_expMeasure {rate θ : ℝ} (hr : 0 < rate) (hθ : 0 < θ) (hθr : θ < rate) :
    SubExpLaw (expMeasure rate) θ (rate / (rate - θ)) :=
  expMeasure_subExp hr hθ hθr

/-- **Canonical half-rate exponential witness:** `expMeasure rate` (`rate > 0`)
satisfies `SubExpLaw` with `θ = rate / 2` and `M = 2`. -/
theorem subExpLaw_expMeasure_half {rate : ℝ} (hr : 0 < rate) :
    SubExpLaw (expMeasure rate) (rate / 2) 2 := by
  have h := subExpLaw_expMeasure hr (half_pos hr) (half_lt_self hr)
  have hEq : rate / (rate - rate / 2) = 2 := by
    have hrne : rate ≠ 0 := hr.ne'
    field_simp [hrne]
    ring
  rwa [hEq] at h

/-- Exponential `SubExpLaw` with an explicit upper bound `M ≥ rate / (rate - θ)`. -/
theorem subExpLaw_expMeasure_le {rate θ M : ℝ} (hr : 0 < rate) (hθ : 0 < θ)
    (hθr : θ < rate) (hM : rate / (rate - θ) ≤ M) :
    SubExpLaw (expMeasure rate) θ M :=
  (subExpLaw_expMeasure hr hθ hθr).mono_M hM

/-- Uniform-floor exponential `SubExpLaw`: if `0 < rate₀ ≤ rate` and `0 < θ < rate₀`,
then `expMeasure rate` satisfies `SubExpLaw` with `M = rate₀ / (rate₀ - θ)`
(monotonicity in the exponential rate). -/
theorem subExpLaw_expMeasure_of_rate_ge {rate rate₀ θ : ℝ}
    (hr₀ : 0 < rate₀) (hr : rate₀ ≤ rate) (hθ : 0 < θ) (hθr : θ < rate₀) :
    SubExpLaw (expMeasure rate) θ (rate₀ / (rate₀ - θ)) := by
  have hrpos : 0 < rate := lt_of_lt_of_le hr₀ hr
  have hθr' : θ < rate := lt_of_lt_of_le hθr hr
  refine subExpLaw_expMeasure_le hrpos hθ hθr' ?_
  have h1 : 0 < rate - θ := sub_pos.mpr hθr'
  have h2 : 0 < rate₀ - θ := sub_pos.mpr hθr
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- Uniform-floor half-rate exponential witness: if `0 < rate₀ ≤ rate`, then
`expMeasure rate` satisfies `SubExpLaw` with `(θ = rate₀ / 2, M = 2)`. -/
theorem subExpLaw_expMeasure_half_of_rate_ge {rate rate₀ : ℝ}
    (hr₀ : 0 < rate₀) (hr : rate₀ ≤ rate) :
    SubExpLaw (expMeasure rate) (rate₀ / 2) 2 := by
  have h := subExpLaw_expMeasure_of_rate_ge hr₀ hr (half_pos hr₀) (half_lt_self hr₀)
  have hEq : rate₀ / (rate₀ - rate₀ / 2) = 2 := by
    have hne : rate₀ ≠ 0 := hr₀.ne'
    field_simp [hne]
    ring
  rwa [hEq] at h

/-- Gamma law `gammaMeasure a rate` (`a > 0`, `rate > 0`) with explicit MGF bound `M`. -/
theorem subExpLaw_gammaMeasure_le {a rate θ M : ℝ} (ha : 0 < a) (hr : 0 < rate)
    (hθ : 0 < θ) (hθr : θ < rate) (hM : (rate / (rate - θ)) ^ a ≤ M) :
    SubExpLaw (gammaMeasure a rate) θ M :=
  (gammaMeasure_subExp ha hr hθ hθr).mono_M hM

/-- Weibull law `weibullMeasure α s` (`α ≥ 1`, `s > 0`, `s * θ < 1`) with explicit bound `M`. -/
theorem subExpLaw_weibullMeasure_le {α s θ M : ℝ} (hα : 1 ≤ α) (hs : 0 < s)
    (hθ : 0 < θ) (hθs : s * θ < 1)
    (hM : Real.exp 1 * Real.Gamma (α + 1) / (1 - s * θ) ^ α ≤ M) :
    SubExpLaw (weibullMeasure α s) θ M :=
  (weibullMeasure_subExp hα hs hθ hθs).mono_M hM

/-- Every `SubExpLaw` has an integrable identity function (finite mean). -/
theorem subExpLaw_integrable_id {μ : Measure ℝ} {θ M : ℝ} (h : SubExpLaw μ θ M) :
    Integrable (fun x : ℝ => x) μ := by
  have hdom : Integrable (fun x : ℝ => Real.exp (θ * x) / θ) μ := h.integrable.div_const θ
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    simpa [Set.Iio] using h.nonneg
  refine hdom.mono' aestronglyMeasurable_id ?_
  filter_upwards [hnn] with x hx
  rw [Real.norm_of_nonneg hx, le_div_iff₀ h.θ_pos, mul_comm]
  have := Real.add_one_le_exp (θ * x)
  linarith

/-- `expMeasure rate` assigns zero mass to `(-∞, 0]`. -/
theorem expMeasure_Iic_zero (rate : ℝ) :
    expMeasure rate (Set.Iic 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
  have hae : (Set.Iic (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Iio (0 : ℝ) := Iio_ae_eq_Iic.symm
  rw [Measure.restrict_congr_set hae]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- Constructive `StreamingWorld.ClusteredBurstLaw` with `Exp(rate)` sub-episodes
and geometric termination probability `stopProb ∈ (0, 1]`. -/
def clusteredBurstLaw_of_exp (stopProb rate : ℝ)
    (hp0 : 0 < stopProb) (hp1 : stopProb ≤ 1) (hr : 0 < rate) :
    ClusteredBurstLaw where
  stopProb := stopProb
  stopProb_pos := hp0
  stopProb_le_one := hp1
  subLaw := expMeasure rate
  subLaw_prob := isProbabilityMeasure_expMeasure hr
  subLaw_pos := expMeasure_Iic_zero rate
  subLaw_mean := subExpLaw_integrable_id (subExpLaw_expMeasure_half hr)

/-- Exact measure equality linking `StreamingWorld.ClusteredBurstLaw.measure` to
`FastArqBounds.clusteredBurstLaw (geomClusterLaw b.stopProb) b.subLaw`. -/
theorem clusteredBurstLaw_measure_eq (b : ClusteredBurstLaw) :
    b.measure = clusteredBurstLaw (geomClusterLaw b.stopProb) b.subLaw := by
  ext s hs
  rw [ClusteredBurstLaw.measure, clusteredBurstLaw,
    Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun N => le_iSup_of_le (N + 1) ?_
    rw [Finset.sum_range_succ', geomClusterLaw_zero, zero_mul, add_zero]
    simp only [geomClusterLaw_singleton_succ, le_rfl]
  · refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ N =>
      refine le_iSup_of_le N ?_
      rw [Finset.sum_range_succ', geomClusterLaw_zero, zero_mul, add_zero]
      simp only [geomClusterLaw_singleton_succ, le_rfl]

/-- **Geometric cluster-burst `SubExpLaw` witness (`subExpLaw_clusteredBurst`):**
whenever `b.subLaw` satisfies `SubExpLaw b.subLaw θ M_sub` with
`(1 - b.stopProb) * M_sub < 1`, `b.measure` satisfies `SubExpLaw` with explicit
closed-form MGF `M_clust = b.stopProb * M_sub / (1 - (1 - b.stopProb) * M_sub)`. -/
theorem subExpLaw_clusteredBurst (b : ClusteredBurstLaw) {θ M_sub : ℝ}
    (hsub : SubExpLaw b.subLaw θ M_sub)
    (hconv : (1 - b.stopProb) * M_sub < 1) :
    SubExpLaw b.measure θ (b.stopProb * M_sub / (1 - (1 - b.stopProb) * M_sub)) := by
  rw [clusteredBurstLaw_measure_eq b]
  exact clusteredBurstLaw_subExp b.stopProb_pos b.stopProb_le_one hsub hconv

/-- `subExpLaw_clusteredBurst` with an explicit upper bound `M_clust`. -/
theorem subExpLaw_clusteredBurst_le (b : ClusteredBurstLaw) {θ M_sub M_clust : ℝ}
    (hsub : SubExpLaw b.subLaw θ M_sub)
    (hconv : (1 - b.stopProb) * M_sub < 1)
    (hM : b.stopProb * M_sub / (1 - (1 - b.stopProb) * M_sub) ≤ M_clust) :
    SubExpLaw b.measure θ M_clust :=
  (subExpLaw_clusteredBurst b hsub hconv).mono_M hM

/-- **Closed-form exponential cluster-burst witness (`subExpLaw_clusteredBurst_exp`):**
a geometric cluster burst of `Exp(rate)` sub-episodes with termination probability
`p = b.stopProb` satisfies `SubExpLaw` for every `0 < θ < p * rate` with exact MGF
`(p * rate) / (p * rate - θ)`. -/
theorem subExpLaw_clusteredBurst_exp (b : ClusteredBurstLaw) {rate θ : ℝ}
    (hsub_eq : b.subLaw = expMeasure rate) (hr : 0 < rate)
    (hθ : 0 < θ) (hθpr : θ < b.stopProb * rate) :
    SubExpLaw b.measure θ ((b.stopProb * rate) / (b.stopProb * rate - θ)) := by
  have hp0 : 0 < b.stopProb := b.stopProb_pos
  have hp1 : b.stopProb ≤ 1 := b.stopProb_le_one
  have hθr : θ < rate := by nlinarith
  have hrt : 0 < rate - θ := sub_pos.mpr hθr
  have hsub : SubExpLaw b.subLaw θ (rate / (rate - θ)) := by
    rw [hsub_eq]; exact subExpLaw_expMeasure hr hθ hθr
  have hconv : (1 - b.stopProb) * (rate / (rate - θ)) < 1 := by
    rw [← mul_div_assoc, div_lt_one hrt]
    linarith
  have hEq : b.stopProb * (rate / (rate - θ))
      / (1 - (1 - b.stopProb) * (rate / (rate - θ)))
      = (b.stopProb * rate) / (b.stopProb * rate - θ) := by
    have hne1 : rate - θ ≠ 0 := hrt.ne'
    have hne2 : b.stopProb * rate - θ ≠ 0 := (sub_pos.mpr hθpr).ne'
    have hne3 : 1 - (1 - b.stopProb) * (rate / (rate - θ)) ≠ 0 := by linarith
    rw [div_eq_div_iff hne3 hne2]
    field_simp [hne1]
    ring
  simpa only [hEq] using subExpLaw_clusteredBurst b hsub hconv

/-- Canonical half-rate witness for an exponential cluster burst:
`(θ = b.stopProb * rate / 2, M = 2)`. -/
theorem subExpLaw_clusteredBurst_exp_half (b : ClusteredBurstLaw) {rate : ℝ}
    (hsub_eq : b.subLaw = expMeasure rate) (hr : 0 < rate) :
    SubExpLaw b.measure (b.stopProb * rate / 2) 2 := by
  have hpr : 0 < b.stopProb * rate := mul_pos b.stopProb_pos hr
  have h := subExpLaw_clusteredBurst_exp b hsub_eq hr (half_pos hpr) (half_lt_self hpr)
  have hEq : (b.stopProb * rate) / (b.stopProb * rate - b.stopProb * rate / 2) = 2 := by
    rw [show b.stopProb * rate - b.stopProb * rate / 2 = (b.stopProb * rate) / 2 by ring,
      div_div_eq_mul_div, mul_div_cancel_left₀ 2 hpr.ne']
  rwa [hEq] at h

/-- Assemble `MemberSubExp f θ M` from potentially distinct per-family `(θᵢ, Mᵢ)`
witnesses by lowering tilt to `θ ≤ min θh (min θl θo)` and raising bound to
`M ≥ max Mh (max Ml Mo)`. -/
theorem memberSubExp_of_common_bound {H : Type} {R : ℕ} {m : Told H R}
    {f : Member m} {θ M θh Mh θl Ml θo Mo : ℝ}
    (hθ : 0 < θ) (hθh : θ ≤ θh) (hθl : θ ≤ θl) (hθo : θ ≤ θo)
    (hMh : Mh ≤ M) (hMl : Ml ≤ M) (hMo : Mo ≤ M)
    (hh : ∀ h, SubExpLaw (f.hostPauseLength h) θh Mh)
    (hl : ∀ i j, SubExpLaw (f.linkPauseLength i j) θl Ml)
    (ho : ∀ i j, SubExpLaw (f.outageLength i j) θo Mo) :
    MemberSubExp f θ M :=
  ⟨fun h => ((hh h).mono_theta hθ hθh).mono_M hMh,
   fun i j => ((hl i j).mono_theta hθ hθl).mono_M hMl,
   fun i j => ((ho i j).mono_theta hθ hθo).mono_M hMo⟩

/-- Upgrading a member's link pause laws with `Member.withClusteredLinkPause`
preserves `MemberSubExp f θ M` whenever each cluster burst law satisfies
`SubExpLaw (b i j).measure θ M`. -/
theorem memberSubExp_withClusteredLinkPause {H : Type} {R : ℕ} {m : Told H R}
    {f : Member m} {θ M : ℝ} (hsub : MemberSubExp f θ M)
    (rate : H → H → ℝ) (hrate : ∀ i j, 0 ≤ rate i j)
    (b : H → H → ClusteredBurstLaw)
    (hload : ∀ i j, rate i j * ((∫ x, x ∂(b i j).subLaw) / (b i j).stopProb) < 1)
    (hb : ∀ i j, SubExpLaw (b i j).measure θ M) :
    MemberSubExp (f.withClusteredLinkPause rate hrate b hload) θ M :=
  ⟨hsub.host, hb, hsub.outage⟩

/-- Upgrading a member's outage laws with `Member.withClusteredOutage` preserves
`MemberSubExp f θ M`. -/
theorem memberSubExp_withClusteredOutage {H : Type} {R : ℕ} {m : Told H R}
    {f : Member m} {θ M : ℝ} (hsub : MemberSubExp f θ M)
    (rate : H → H → ℝ) (hrate : ∀ i j, 0 ≤ rate i j)
    (b : H → H → ClusteredBurstLaw)
    (hload : ∀ i j, rate i j * ((∫ x, x ∂(b i j).subLaw) / (b i j).stopProb) < 1)
    (hb : ∀ i j, SubExpLaw (b i j).measure θ M) :
    MemberSubExp (f.withClusteredOutage rate hrate b hload) θ M :=
  ⟨hsub.host, hsub.link, hb⟩

/-- Upgrading a member's host pause laws with `Member.withClusteredHostPause`
preserves `MemberSubExp f θ M`. -/
theorem memberSubExp_withClusteredHostPause {H : Type} {R : ℕ} {m : Told H R}
    {f : Member m} {θ M : ℝ} (hsub : MemberSubExp f θ M)
    (rate : H → ℝ) (hrate : ∀ h, 0 ≤ rate h)
    (b : H → ClusteredBurstLaw)
    (hload : ∀ h, rate h * ((∫ x, x ∂(b h).subLaw) / (b h).stopProb) < 1)
    (hb : ∀ h, SubExpLaw (b h).measure θ M) :
    MemberSubExp (f.withClusteredHostPause rate hrate b hload) θ M :=
  ⟨hb, hsub.link, hsub.outage⟩

/-- Assemble `JitterSubExp f θ M` from potentially distinct per-family `(θᵢ, Mᵢ)`
witnesses (supporting exponential, Dirac-const, Dirac-zero, or bounded jitter laws). -/
theorem jitterSubExp_of_common_bound {H : Type} {R : ℕ} {m : Told H R}
    {f : Member m} {θ M θt Mt θr Mr θl Ml θp Mp : ℝ}
    (hθ : 0 < θ) (hθt : θ ≤ θt) (hθr : θ ≤ θr) (hθl : θ ≤ θl) (hθp : θ ≤ θp)
    (hMt : Mt ≤ M) (hMr : Mr ≤ M) (hMl : Ml ≤ M) (hMp : Mp ≤ M)
    (ht : ∀ h, SubExpLaw (f.txJitterLaw h) θt Mt)
    (hr : ∀ h, SubExpLaw (f.rxJitterLaw h) θr Mr)
    (hl : ∀ i j, SubExpLaw (f.jitterLaw i j) θl Ml)
    (hp : ∀ i j, SubExpLaw (f.pktJitterLaw i j) θp Mp) :
    JitterSubExp f θ M :=
  ⟨fun h => ((ht h).mono_theta hθ hθt).mono_M hMt,
   fun h => ((hr h).mono_theta hθ hθr).mono_M hMr,
   fun i j => ((hl i j).mono_theta hθ hθl).mono_M hMl,
   fun i j => ((hp i j).mono_theta hθ hθp).mono_M hMp⟩

end SubExpBuilders

/-! ## Section 2 — Constructive `AdmissiblePause`, `backlogHDecay` & `MemberStable` Witnesses -/

section AdmissibleAndStable

/-- Self-contained rational lower bound `2 / 3 < Real.log 2` (from
`exp (1 / 30) ≤ 30 / 29` and `(30 / 29) ^ 20 < 2`). -/
theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have hstep : Real.exp (1 / 30 : ℝ) ≤ 30 / 29 := by
    have h := exp_le_inv_one_sub (x := (1 / 30 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have hpow : Real.exp (2 / 3 : ℝ) = Real.exp (1 / 30 : ℝ) ^ (20 : ℕ) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [hpow]
  calc Real.exp (1 / 30 : ℝ) ^ (20 : ℕ)
      ≤ (30 / 29 : ℝ) ^ (20 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hstep 20
    _ < 2 := by norm_num

/-- Self-contained rational lower bound `1 / 2 < Real.log 2`. -/
theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) two_thirds_lt_log_two

/-- Self-contained rational upper bound `Real.log 2 < 7 / 10` (from the degree-3
Maclaurin lower bound `1 + x + x^2 / 2 + x^3 / 6 ≤ exp x` at `x = 7 / 10`). -/
theorem log_two_lt_seven_tenths : Real.log 2 < (7 / 10 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp two_pos]
  have h := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- Factor `Real.log 2` out of `backlogHDecay`:
`backlogHDecay rate θ M = (1 - rate * (M - 1) / θ) / 4 * Real.log 2 * min (θ / rate) 1`. -/
theorem backlogHDecay_eq_mul_log_two (rate θ M : ℝ) :
    backlogHDecay rate θ M
      = (1 - rate * (M - 1) / θ) / 4 * Real.log 2 * min (θ / rate) 1 := by
  unfold backlogHDecay
  have hlog0 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hmin : min (θ * Real.log 2 / rate) (Real.log 2) = Real.log 2 * min (θ / rate) 1 := by
    rw [mul_min_of_nonneg _ _ hlog0, mul_one]
    congr 1
    ring
  rw [hmin, mul_assoc]

/-- **Strict rational lower bound on `backlogHDecay`:**
for any `rate > 0`, `θ > 0`, and strict Cramér stability `rate * (M - 1) < θ`,
`(1 - rate * (M - 1) / θ) / 6 * min (θ / rate) 1 < backlogHDecay rate θ M`. -/
theorem backlogHDecay_gt_rational {rate θ M : ℝ}
    (hrate : 0 < rate) (hθ : 0 < θ) (hstab : rate * (M - 1) < θ) :
    (1 - rate * (M - 1) / θ) / 6 * min (θ / rate) 1 < backlogHDecay rate θ M := by
  rw [backlogHDecay_eq_mul_log_two]
  have hρ : rate * (M - 1) / θ < 1 := (div_lt_one hθ).mpr hstab
  have h1 : 0 < 1 - rate * (M - 1) / θ := sub_pos.mpr hρ
  have hmin : 0 < min (θ / rate) 1 := lt_min (div_pos hθ hrate) one_pos
  have hmul : (1 - rate * (M - 1) / θ) / 6 < (1 - rate * (M - 1) / θ) / 4 * Real.log 2 := by
    have := mul_lt_mul_of_pos_left two_thirds_lt_log_two (show 0 < (1 - rate * (M - 1) / θ) / 4 by
      linarith)
    linarith
  exact mul_lt_mul_of_pos_right hmul hmin

/-- Simplified lower bound on `backlogHDecay` when `rate ≤ θ` (so `min (θ / rate) 1 = 1`):
`(1 - rate * (M - 1) / θ) / 6 ≤ backlogHDecay rate θ M`. -/
theorem backlogHDecay_ge_of_rate_le_theta {rate θ M : ℝ}
    (hrate : 0 < rate) (hle : rate ≤ θ) (hstab : rate * (M - 1) < θ) :
    (1 - rate * (M - 1) / θ) / 6 ≤ backlogHDecay rate θ M := by
  have hθ : 0 < θ := lt_of_lt_of_le hrate hle
  have hmin : min (θ / rate) 1 = 1 := min_eq_right ((one_le_div hrate).mpr hle)
  have h := backlogHDecay_gt_rational hrate hθ hstab
  rw [hmin, mul_one] at h
  exact h.le

/-- Lower bound on `backlogHDecay` under an explicit load cap `rate * (M - 1) ≤ η * θ`
(`η < 1`) and `rate ≤ θ`: `(1 - η) / 6 ≤ backlogHDecay rate θ M`. -/
theorem backlogHDecay_ge_of_load_le {rate θ M η : ℝ}
    (hrate : 0 < rate) (hle : rate ≤ θ) (hη : η < 1)
    (hload : rate * (M - 1) ≤ η * θ) :
    (1 - η) / 6 ≤ backlogHDecay rate θ M := by
  have hθ : 0 < θ := lt_of_lt_of_le hrate hle
  have hstab : rate * (M - 1) < θ := lt_of_le_of_lt hload (by nlinarith)
  have hdiv : rate * (M - 1) / θ ≤ η := (div_le_iff₀ hθ).mpr hload
  exact le_trans (by linarith) (backlogHDecay_ge_of_rate_le_theta hrate hle hstab)

/-- One-line `backlogHDecay` bound at `≤ 50%` Cramér load (`rate * (M - 1) ≤ θ / 2`):
`1 / 12 ≤ backlogHDecay rate θ M`. -/
theorem backlogHDecay_ge_half_load {rate θ M : ℝ}
    (hrate : 0 < rate) (hle : rate ≤ θ) (hload : rate * (M - 1) ≤ θ / 2) :
    (1 / 12 : ℝ) ≤ backlogHDecay rate θ M := by
  have h := backlogHDecay_ge_of_load_le (M := M) hrate hle (η := (1 / 2 : ℝ))
    (by norm_num) (by linarith)
  norm_num at h
  exact h

/-- One-line `backlogHDecay` bound at `≤ 25%` Cramér load (`rate * (M - 1) ≤ θ / 4`):
`1 / 8 ≤ backlogHDecay rate θ M`. -/
theorem backlogHDecay_ge_quarter_load {rate θ M : ℝ}
    (hrate : 0 < rate) (hle : rate ≤ θ) (hload : rate * (M - 1) ≤ θ / 4) :
    (1 / 8 : ℝ) ≤ backlogHDecay rate θ M := by
  have h := backlogHDecay_ge_of_load_le (M := M) hrate hle (η := (1 / 4 : ℝ))
    (by norm_num) (by linarith)
  norm_num at h
  exact h

/-- **Purely rational `AdmissiblePause` constructor (no `Real.log 2` in caller):**
from `0 < ρ`, `0 < θ`, `ρ * (M - 1) < θ`, `(N : ℝ) * (7 / (10 * ρ)) ≤ W`, and
`γ ≤ (1 - ρ * (M - 1) / θ) / 6 * min (θ / ρ) 1`, constructs
`DependentConcentrationV2.AdmissiblePause ρ θ M W γ N`. -/
theorem admissiblePause_mk {ρ θ M W γ : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hθ : 0 < θ) (hstab : ρ * (M - 1) < θ)
    (hW : (N : ℝ) * (7 / (10 * ρ)) ≤ W)
    (hγ : γ ≤ (1 - ρ * (M - 1) / θ) / 6 * min (θ / ρ) 1) :
    AdmissiblePause ρ θ M W γ N := by
  refine ⟨hρ, hstab, ?_, hγ.trans (backlogHDecay_gt_rational hρ hθ hstab).le⟩
  have hlog : Real.log 2 / ρ ≤ 7 / (10 * ρ) := by
    rw [div_le_div_iff₀ hρ (by positivity)]
    linarith [mul_lt_mul_of_pos_right log_two_lt_seven_tenths hρ]
  exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)).trans hW

/-- One-line `AdmissiblePause` constructor when `0 < ρ ≤ θ` and `ρ * (M - 1) ≤ η * θ`. -/
theorem admissiblePause_of_load_le {ρ θ M W γ η : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hle : ρ ≤ θ) (hη : η < 1)
    (hload : ρ * (M - 1) ≤ η * θ)
    (hW : (N : ℝ) * (7 / (10 * ρ)) ≤ W)
    (hγ : γ ≤ (1 - η) / 6) :
    AdmissiblePause ρ θ M W γ N := by
  have hθ : 0 < θ := lt_of_lt_of_le hρ hle
  have hstab : ρ * (M - 1) < θ := lt_of_le_of_lt hload (by nlinarith)
  refine ⟨hρ, hstab, ?_, hγ.trans (backlogHDecay_ge_of_load_le hρ hle hη hload)⟩
  have hlog : Real.log 2 / ρ ≤ 7 / (10 * ρ) := by
    rw [div_le_div_iff₀ hρ (by positivity)]
    linarith [mul_lt_mul_of_pos_right log_two_lt_seven_tenths hρ]
  exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)).trans hW

/-- Uniform rate-band `AdmissiblePause` constructor: works simultaneously for any
pause rate `ρ ∈ [ρ_min, ρ_max]` with `0 < ρ_min ≤ ρ ≤ ρ_max ≤ θ` and `1 ≤ M`. -/
theorem admissiblePause_of_rate_band {ρ ρ_min ρ_max θ M W γ η : ℝ} {N : ℕ}
    (hmin_pos : 0 < ρ_min) (hlo : ρ_min ≤ ρ) (hhi : ρ ≤ ρ_max) (hmax_le : ρ_max ≤ θ)
    (hM : 1 ≤ M) (hη : η < 1) (hload : ρ_max * (M - 1) ≤ η * θ)
    (hW : (N : ℝ) * (7 / (10 * ρ_min)) ≤ W)
    (hγ : γ ≤ (1 - η) / 6) :
    AdmissiblePause ρ θ M W γ N := by
  have hρ : 0 < ρ := lt_of_lt_of_le hmin_pos hlo
  have hload_ρ : ρ * (M - 1) ≤ η * θ :=
    (mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr hM)).trans hload
  have hW_ρ : (N : ℝ) * (7 / (10 * ρ)) ≤ W := by
    have hdiv : 7 / (10 * ρ) ≤ 7 / (10 * ρ_min) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg N)).trans hW
  exact admissiblePause_of_load_le hρ (hhi.trans hmax_le) hη hload_ρ hW_ρ hγ

/-- Construct all four `AdmissiblePause` hypotheses required by
`DependentConcentrationV2.streaming_cappedDelayAt_coupledGridOpt_excess_le` across
every speaker `r` from a uniform rate band `[ρ_min, ρ_max]`. -/
theorem admissiblePause_for_member {H : Type} {R : ℕ} {m : Told H R} (f : Member m)
    {ρ_min ρ_max θ M W γ η : ℝ} {N : ℕ}
    (hmin_pos : 0 < ρ_min) (hmax_le : ρ_max ≤ θ) (hM : 1 ≤ M) (hη : η < 1)
    (hload : ρ_max * (M - 1) ≤ η * θ)
    (hW : (N : ℝ) * (7 / (10 * ρ_min)) ≤ W) (hγ : γ ≤ (1 - η) / 6)
    (hhost : ∀ h, ρ_min ≤ f.hostPauseRate h ∧ f.hostPauseRate h ≤ ρ_max)
    (hlink : ∀ i j, ρ_min ≤ f.linkPauseRate i j ∧ f.linkPauseRate i j ≤ ρ_max)
    (hout : ∀ i j, ρ_min ≤ f.outageRate i j ∧ f.outageRate i j ≤ ρ_max)
    (snd : H) (rcv : Fin R → H) (r : Fin R) :
    AdmissiblePause (f.hostPauseRate snd) θ M W γ N
      ∧ AdmissiblePause (f.linkPauseRate snd (rcv r)) θ M W γ N
      ∧ AdmissiblePause (f.outageRate snd (rcv r)) θ M W γ N
      ∧ AdmissiblePause (f.hostPauseRate (rcv r)) θ M W γ N :=
  ⟨admissiblePause_of_rate_band hmin_pos (hhost snd).1 (hhost snd).2 hmax_le hM hη hload hW hγ,
   admissiblePause_of_rate_band hmin_pos (hlink snd (rcv r)).1 (hlink snd (rcv r)).2
     hmax_le hM hη hload hW hγ,
   admissiblePause_of_rate_band hmin_pos (hout snd (rcv r)).1 (hout snd (rcv r)).2
     hmax_le hM hη hload hW hγ,
   admissiblePause_of_rate_band hmin_pos (hhost (rcv r)).1 (hhost (rcv r)).2
     hmax_le hM hη hload hW hγ⟩

/-- Uniform `MemberStable` builder from a single upper rate cap `ρ_max`:
if all host pause, link pause, and outage rates are at most `ρ_max`, `1 ≤ M`, and
`ρ_max * (M - 1) ≤ θ`, then `MemberStable f θ M`. -/
theorem memberStable_of_rate_max {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    {ρ_max θ M : ℝ} (hM : 1 ≤ M) (hstab : ρ_max * (M - 1) ≤ θ)
    (hhost : ∀ h, f.hostPauseRate h ≤ ρ_max)
    (hlink : ∀ i j, f.linkPauseRate i j ≤ ρ_max)
    (hout : ∀ i j, f.outageRate i j ≤ ρ_max) :
    MemberStable f θ M :=
  ⟨fun h => (mul_le_mul_of_nonneg_right (hhost h) (sub_nonneg.mpr hM)).trans hstab,
   fun i j => (mul_le_mul_of_nonneg_right (hlink i j) (sub_nonneg.mpr hM)).trans hstab,
   fun i j => (mul_le_mul_of_nonneg_right (hout i j) (sub_nonneg.mpr hM)).trans hstab⟩

/-- Combined `MemberSubExp f θ M ∧ MemberStable f θ M` builder from per-family
sub-exponential witnesses and a single upper rate cap `ρ_max`. -/
theorem memberSubExp_and_stable_of_rate_max {H : Type} {R : ℕ} {m : Told H R}
    {f : Member m} {ρ_max θ M : ℝ}
    (hh_sub : ∀ h, SubExpLaw (f.hostPauseLength h) θ M)
    (hl_sub : ∀ i j, SubExpLaw (f.linkPauseLength i j) θ M)
    (ho_sub : ∀ i j, SubExpLaw (f.outageLength i j) θ M)
    (hM : 1 ≤ M) (hstab : ρ_max * (M - 1) ≤ θ)
    (hhost : ∀ h, f.hostPauseRate h ≤ ρ_max)
    (hlink : ∀ i j, f.linkPauseRate i j ≤ ρ_max)
    (hout : ∀ i j, f.outageRate i j ≤ ρ_max) :
    MemberSubExp f θ M ∧ MemberStable f θ M :=
  ⟨⟨hh_sub, hl_sub, ho_sub⟩, memberStable_of_rate_max hM hstab hhost hlink hout⟩

end AdmissibleAndStable

/-! ## Section 3 — Closed-Form Numerical Tail & `vanTreesFactor` Evaluators -/

section NumericalEvaluators

/-- Degree-1 rational upper bound: `Real.exp (-x) ≤ 1 / (1 + x)` for `x ≥ 0`. -/
theorem exp_neg_le_inv_poly1 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

/-- **Degree-2 rational upper bound:** `Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2)`
for every `x ≥ 0` (`norm_num`-friendly). -/
theorem exp_neg_le_inv_poly2 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by nlinarith) (by linarith)

/-- Degree-3 rational upper bound:
`Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6)` for `x ≥ 0`. -/
theorem exp_neg_le_inv_poly3 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  rw [Real.exp_neg, one_div]
  have hpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  exact inv_anti₀ hpos (by linarith)

/-- Degree-4 rational upper bound:
`Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)` for `x ≥ 0`. -/
theorem exp_neg_le_inv_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) := by
  have hsum := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  rw [Real.exp_neg, one_div]
  have hpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
  exact inv_anti₀ hpos (by linarith)

/-- **Power-split rational upper bound:** for any `x ≥ 0` and integer `m ≥ 1`,
`Real.exp (-x) ≤ (1 / (1 + x / m + (x / m) ^ 2 / 2)) ^ m`, enabling rapid
arbitrary-precision `norm_num` evaluation of exponential tails. -/
theorem exp_neg_le_pow_inv_poly2 {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    Real.exp (-x) ≤ (1 / (1 + x / (m : ℝ) + (x / (m : ℝ)) ^ 2 / 2)) ^ m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsplit : Real.exp (-x) = Real.exp (-(x / (m : ℝ))) ^ m := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp [hm0.ne']
  rw [hsplit]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_inv_poly2 (div_nonneg hx hm0.le)) m

/-- `5 / 2 ≤ Real.exp 1` (from `1 + 1 + 1 / 2 ≤ exp 1`). -/
theorem five_halves_le_exp_one : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- `8 / 3 ≤ Real.exp 1` (from `1 + 1 + 1 / 2 + 1 / 6 ≤ exp 1`). -/
theorem eight_thirds_le_exp_one : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- `2 < Real.exp 1`. -/
theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 :=
  lt_of_lt_of_le (by norm_num) five_halves_le_exp_one

/-- `Real.exp (-(n : ℝ)) ≤ (1 / 2) ^ n` for every `n : ℕ`. -/
theorem exp_neg_nat_le_half_pow (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos two_lt_exp_one.le
  rw [show -(n : ℝ) = (n : ℝ) * (-1 : ℝ) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 n

/-- Tighter geometric decay `Real.exp (-(n : ℝ)) ≤ (2 / 5) ^ n` for every `n : ℕ`. -/
theorem exp_neg_nat_le_two_fifths_pow (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (2 / 5 : ℝ) ^ n := by
  have h1 : Real.exp (-1 : ℝ) ≤ 2 / 5 := by
    rw [Real.exp_neg, show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) five_halves_le_exp_one
  rw [show -(n : ℝ) = (n : ℝ) * (-1 : ℝ) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 n

/-- Tightest single-step geometric decay `Real.exp (-(n : ℝ)) ≤ (3 / 8) ^ n` for `n : ℕ`. -/
theorem exp_neg_nat_le_three_eighths_pow (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (3 / 8 : ℝ) ^ n := by
  have h1 : Real.exp (-1 : ℝ) ≤ 3 / 8 := by
    rw [Real.exp_neg, show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) eight_thirds_le_exp_one
  rw [show -(n : ℝ) = (n : ℝ) * (-1 : ℝ) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 n

/-- Monotone real-exponent wrapper: `(n : ℝ) ≤ x → Real.exp (-x) ≤ (1 / 2) ^ n`. -/
theorem exp_neg_le_half_pow_of_le {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (1 / 2 : ℝ) ^ n :=
  (Real.exp_le_exp.mpr (neg_le_neg h)).trans (exp_neg_nat_le_half_pow n)

/-- Monotone real-exponent wrapper: `(n : ℝ) ≤ x → Real.exp (-x) ≤ (2 / 5) ^ n`. -/
theorem exp_neg_le_two_fifths_pow_of_le {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (2 / 5 : ℝ) ^ n :=
  (Real.exp_le_exp.mpr (neg_le_neg h)).trans (exp_neg_nat_le_two_fifths_pow n)

/-- Monotone real-exponent wrapper: `(n : ℝ) ≤ x → Real.exp (-x) ≤ (3 / 8) ^ n`. -/
theorem exp_neg_le_three_eighths_pow_of_le {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (3 / 8 : ℝ) ^ n :=
  (Real.exp_le_exp.mpr (neg_le_neg h)).trans (exp_neg_nat_le_three_eighths_pow n)

/-- Rational upper bound on `Real.exp x - 1` for `x < 1` (useful in
`redrawnWindowTail` where `Real.exp θc - 1` enters the exponent). -/
theorem exp_sub_one_le {x : ℝ} (hx : x < 1) :
    Real.exp x - 1 ≤ x / (1 - x) := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx
  have h := exp_le_inv_one_sub hx
  have heq : 1 / (1 - x) - 1 = x / (1 - x) := by
    field_simp [h1.ne']
    ring
  linarith

/-- Evaluate `backlogWindowTail` directly into a single `ENNReal.ofReal` rational
upper bound from two `norm_num`-friendly real upper bounds `p₁, p₂`. -/
theorem backlogWindowTail_le_of_bounds {rate θ M W B B' p₁ p₂ : ℝ}
    (h1 : Real.exp (-θ * B) ≤ p₁)
    (h2 : Real.exp (rate * W * (M - 1) - θ * B') ≤ p₂) :
    backlogWindowTail rate θ M W B B' ≤ ENNReal.ofReal (p₁ + p₂) := by
  unfold backlogWindowTail
  have hp1 : 0 ≤ p₁ := (Real.exp_pos _).le.trans h1
  have hp2 : 0 ≤ p₂ := (Real.exp_pos _).le.trans h2
  rw [ENNReal.ofReal_add hp1 hp2]
  exact add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)

/-- Evaluate `redrawnWindowTail` directly into a single `ENNReal.ofReal` rational
upper bound from two `norm_num`-friendly real upper bounds `p₁, p₂`. -/
theorem redrawnWindowTail_le_of_bounds {rate θc W θj Mj J p₁ p₂ : ℝ} {N : ℕ}
    (hMj : 0 ≤ Mj)
    (h1 : Real.exp (rate * W * (Real.exp θc - 1) - θc * (N : ℝ)) ≤ p₁)
    (h2 : Mj * Real.exp (-θj * J) ≤ p₂) :
    redrawnWindowTail rate θc W N θj Mj J
      ≤ ENNReal.ofReal (p₁ + ((N : ℝ) + 1) * p₂) := by
  unfold redrawnWindowTail
  have hp1 : 0 ≤ p₁ := (Real.exp_pos _).le.trans h1
  have hp2 : 0 ≤ p₂ := (mul_nonneg hMj (Real.exp_pos _).le).trans h2
  have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  rw [ENNReal.ofReal_add hp1 (mul_nonneg hN hp2), ENNReal.ofReal_mul hN,
    ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]
  gcongr

/-! ### 3.1 Closed-Form `vanTreesFactor` Upper Bounds -/

section VanTreesBounds

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H]

/-- **General closed-form `vanTreesFactor` upper bound:** whenever every edge
shape satisfies `k_min ≤ m.edgeShape z` with `2 < k_min`,
`vanTreesFactor m ≤ 1 + 3 / ((k_min - 2) * (2 * k_min + 1))`. -/
theorem vanTreesFactor_le_of_min_shape (m : Told H R) {k_min : ℝ}
    (hk2 : 2 < k_min) (hshape : ∀ z : Edge H, k_min ≤ m.edgeShape z) :
    vanTreesFactor m ≤ 1 + 3 / ((k_min - 2) * (2 * k_min + 1)) := by
  unfold vanTreesFactor
  split_ifs with hne
  · have hinf : k_min ≤ (Finset.univ : Finset (Edge H)).inf' hne m.edgeShape :=
      Finset.le_inf' hne m.edgeShape fun z _ => hshape z
    exact (betaFisherRatio_anti hk2 hinf).trans_eq (betaFisherRatio_eq hk2)
  · have hpos : 0 ≤ 3 / ((k_min - 2) * (2 * k_min + 1)) := by
      have h1 : 0 < k_min - 2 := by linarith
      have h2 : 0 < 2 * k_min + 1 := by linarith
      positivity
    linarith

/-- Excess above `1` of `vanTreesFactor m`:
`vanTreesFactor m - 1 ≤ 3 / ((k_min - 2) * (2 * k_min + 1))`. -/
theorem vanTreesFactor_sub_one_le (m : Told H R) {k_min : ℝ}
    (hk2 : 2 < k_min) (hshape : ∀ z : Edge H, k_min ≤ m.edgeShape z) :
    vanTreesFactor m - 1 ≤ 3 / ((k_min - 2) * (2 * k_min + 1)) := by
  linarith [vanTreesFactor_le_of_min_shape m hk2 hshape]

/-- High-symmetry regime (`k_min = 50`):
`vanTreesFactor m ≤ 1 + 3 / (48 * 101) < 1001 / 1000` (`< 0.062%` excess). -/
theorem vanTreesFactor_le_of_shape_ge_50 (m : Told H R)
    (hshape : ∀ z : Edge H, (50 : ℝ) ≤ m.edgeShape z) :
    vanTreesFactor m ≤ 1 + 3 / (48 * 101 : ℝ)
      ∧ vanTreesFactor m < (1001 / 1000 : ℝ) := by
  have h := vanTreesFactor_le_of_min_shape m (k_min := 50) (by norm_num) hshape
  norm_num at h
  refine ⟨by norm_num; exact h, lt_of_le_of_lt h (by norm_num)⟩

/-- Moderate-high symmetry regime (`k_min = 20`):
`vanTreesFactor m ≤ 1 + 3 / (18 * 41) < 1005 / 1000` (`< 0.41%` excess). -/
theorem vanTreesFactor_le_of_shape_ge_20 (m : Told H R)
    (hshape : ∀ z : Edge H, (20 : ℝ) ≤ m.edgeShape z) :
    vanTreesFactor m ≤ 1 + 3 / (18 * 41 : ℝ)
      ∧ vanTreesFactor m < (1005 / 1000 : ℝ) := by
  have h := vanTreesFactor_le_of_min_shape m (k_min := 20) (by norm_num) hshape
  norm_num at h
  refine ⟨by norm_num; exact h, lt_of_le_of_lt h (by norm_num)⟩

/-- Asymmetric regime (`k_min = 10`):
`vanTreesFactor m ≤ 1 + 3 / (8 * 21) = 57 / 56`. -/
theorem vanTreesFactor_le_of_shape_ge_10 (m : Told H R)
    (hshape : ∀ z : Edge H, (10 : ℝ) ≤ m.edgeShape z) :
    vanTreesFactor m ≤ 1 + 3 / (8 * 21 : ℝ)
      ∧ vanTreesFactor m ≤ (57 / 56 : ℝ) := by
  have h := vanTreesFactor_le_of_min_shape m (k_min := 10) (by norm_num) hshape
  norm_num at h
  exact ⟨by norm_num; exact h, h⟩

/-- Extreme-asymmetry regime (`k_min = 3`):
`vanTreesFactor m ≤ 1 + 3 / 7 = 10 / 7`. -/
theorem vanTreesFactor_le_of_shape_ge_3 (m : Told H R)
    (hshape : ∀ z : Edge H, (3 : ℝ) ≤ m.edgeShape z) :
    vanTreesFactor m ≤ 1 + 3 / (7 : ℝ)
      ∧ vanTreesFactor m ≤ (10 / 7 : ℝ) := by
  have h := vanTreesFactor_le_of_min_shape m (k_min := 3) (by norm_num) hshape
  norm_num at h
  exact ⟨by norm_num; exact h, h⟩

end VanTreesBounds

end NumericalEvaluators

end Unisono.Solutions.Adaptive
