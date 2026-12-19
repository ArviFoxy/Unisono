/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedEstProb
public import Unisono.Solutions.Adaptive.UnifiedTransportBound
public import Unisono.Solutions.Adaptive.UnifiedNoArqSlice
public import Unisono.Solutions.Adaptive.UnifiedIndepWindow

/-!
# Quantitative Tail & Static-Slice Probability Bounds on `UnifiedWorld`

Provides reusable, elementary, zero-sorry probability upper bounds on `UnifiedWorld` needed for
end-to-end window-split optimality and baseline separations on positive-mass static slices:
1. **Gaussian, switching-process, and device-outlier Chernoff bounds:**
   - `gaussianReal_Ioi_le_exp`, `gaussianReal_Ici_le_exp`, `gaussianReal_Iio_neg_le_exp`,
     `gaussianReal_abs_gt_le_exp`.
   - `pauseLaw_dirac_one_ne_zero_le`, `swCells_ne_zero_le`.
   - `devOutlier_all_prob_le` (`< (1/2)^131 < 10⁻³⁹` deterministic all-outlier bound) and
     `devOutlier_half_cond_le` (`< 1 / 10 ^ 10` unconditional `condMeasure` half-window outlier
     bound for `131 ≤ |S|` integrated over `devRegimeParam x 4 m ~ N(0, 1)`).
2. **Linear-in-load finite-window Cramér–Lundberg tail**
   (`switchedCoxRaw_window_sup_linearLoad_le`): for any `switchedCoxRaw` with load `≤ ρ ≤ 1/64`
   and per-regime mean `≤ M` on `[t - T₁ - M, t]`, bounds
   `P(∃ s ∈ [t - T₁, t], a < raw t - raw s - (t - s)) ≤ 75 * ρ * exp(-(7/8) * a / M)`.
3. **Regime-weighted Chebyshev increment & dyadic past-cutoff (`switchedCoxRaw_sub_chebyshev_le`,
   `monotone_past_sup_pos_exists_dyadic`):** bounds `P((t - s) / 2 < raw t - raw s)` with **zero**
   past-regime boundedness assumptions, and reduces `∃ s ≤ t - T₁, 0 < X t - X s - (t - s)` to a
   countable dyadic union over `k : ℕ` with `L_k = 2^(k + 1) * T₁`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone measurable_pausedPath hasLaw_pausedPath_sub backlog)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Elementary Gaussian, switching, and device-outlier tail bounds -/

section ElementaryTails

/-- Standard-Gaussian upper tail: `P(Z > z) ≤ exp (-(z² / 2))` for `0 ≤ z`. -/
theorem gaussianReal_Ioi_le_exp {z : ℝ} (hz : 0 ≤ z) :
    gaussianReal 0 1 (Set.Ioi z) ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := by
  rcases hz.eq_or_lt with rfl | hzp
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one]
    exact prob_le_one
  have hint : Integrable (fun x : ℝ => Real.exp (z * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal _
  have hmgf : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (z * x)) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (Real.exp (z ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_gaussianReal]
  have hsub : Set.Ioi z ⊆ {x : ℝ | ENNReal.ofReal (Real.exp (z ^ 2))
      ≤ ENNReal.ofReal (Real.exp (z * x))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hx]))
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (z * x)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := gaussianReal 0 1) hm.aemeasurable
    (ENNReal.ofReal (Real.exp (z ^ 2)))
  have hmul : gaussianReal 0 1 (Set.Ioi z) * ENNReal.ofReal (Real.exp (z ^ 2))
      ≤ ENNReal.ofReal (Real.exp (z ^ 2 / 2)) := by
    rw [mul_comm]
    exact (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hmgf.le)
  have hpos : ENNReal.ofReal (Real.exp (z ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)] at hmul
  refine hmul.trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  congr 2; ring

/-- Standard-Gaussian closed upper tail: `P(Z ≥ z) ≤ exp (-(z² / 2))` for `0 ≤ z`. -/
theorem gaussianReal_Ici_le_exp {z : ℝ} (hz : 0 ≤ z) :
    gaussianReal 0 1 (Set.Ici z) ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := by
  have hsub : Set.Ici z ⊆ {x : ℝ | ENNReal.ofReal (Real.exp (z ^ 2))
      ≤ ENNReal.ofReal (Real.exp (z * x))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hx]))
  have hint : Integrable (fun x : ℝ => Real.exp (z * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal _
  have hmgf : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (z * x)) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (Real.exp (z ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_gaussianReal]
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (z * x)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := gaussianReal 0 1) hm.aemeasurable
    (ENNReal.ofReal (Real.exp (z ^ 2)))
  have hmul : gaussianReal 0 1 (Set.Ici z) * ENNReal.ofReal (Real.exp (z ^ 2))
      ≤ ENNReal.ofReal (Real.exp (z ^ 2 / 2)) := by
    rw [mul_comm]
    exact (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hmgf.le)
  have hpos : ENNReal.ofReal (Real.exp (z ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)] at hmul
  refine hmul.trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  congr 2; ring

/-- Standard-Gaussian lower tail: `P(Z < -z) ≤ exp (-(z² / 2))` for `0 ≤ z`. -/
theorem gaussianReal_Iio_neg_le_exp {z : ℝ} (hz : 0 ≤ z) :
    gaussianReal 0 1 (Set.Iio (-z)) ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := by
  have hsym : Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi z = Set.Iio (-z) := by ext x; simp
  rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi, hsym]
  exact gaussianReal_Ioi_le_exp hz

/-- Standard-Gaussian two-sided tail: `P(|Z| > z) ≤ 2 * exp (-(z² / 2))` for `0 ≤ z`. -/
theorem gaussianReal_abs_gt_le_exp {z : ℝ} (hz : 0 ≤ z) :
    gaussianReal 0 1 {x : ℝ | z < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(z ^ 2 / 2))) := by
  have hsub : {x : ℝ | z < |x|} ⊆ Set.Ioi z ∪ Set.Iio (-z) := fun x hx => by
    have hx' : z < |x| := hx
    rcases lt_abs.mp hx' with h | h
    · exact Or.inl h
    · exact Or.inr (show x < -z by linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (gaussianReal_Ioi_le_exp hz) (gaussianReal_Iio_neg_le_exp hz)).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  congr 1; ring

/-- Probability that a Poisson(`c`) counting increment is nonzero is at most `c`. -/
theorem pauseLaw_dirac_one_ne_zero_le (c : ℝ≥0) :
    pauseLaw c (Measure.dirac (1 : ℝ)) {x : ℝ | x ≠ 0} ≤ ENNReal.ofReal (c : ℝ) := by
  have hzero : ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c (Measure.dirac (1 : ℝ)) {0} := by
    unfold pauseLaw
    rw [Measure.sum_apply _ (measurableSet_singleton 0)]
    refine le_trans ?_ (le_tsum (f := fun n : ℕ =>
      (poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0}) 0)
    simp [poissonMeasure_singleton, sumLaw, Real.exp_neg]
  have hcompl : {x : ℝ | x ≠ 0} = ({0} : Set ℝ)ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton 0)]
  have hexp : 1 - (c : ℝ) ≤ Real.exp (-(c : ℝ)) := by
    linarith [Real.add_one_le_exp (-(c : ℝ))]
  have h1 : ENNReal.ofReal (1 - (c : ℝ)) ≤ pauseLaw c (Measure.dirac (1 : ℝ)) {0} :=
    (ENNReal.ofReal_le_ofReal hexp).trans hzero
  refine (tsub_le_tsub_left h1 1).trans ?_
  by_cases hc : (c : ℝ) ≤ 1
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hc
    have h0 : ENNReal.ofReal (1 - (c : ℝ)) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [h0, tsub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc.le

/-- Any `MeasurePreserving` switching coordinate into `cellsLaw 1 (Measure.dirac 1)` has
nonzero increment over `[a, b]` (`a ≤ b`) with probability at most `b - a`. -/
theorem swCells_ne_zero_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Cells} (hmp : MeasurePreserving f P (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {a b : Time} (hab : a ≤ b) :
    P {ω : Ω | pausedPath (f ω) b - pausedPath (f ω) a ≠ 0}
      ≤ ENNReal.ofReal (b - a) := by
  have hlaw_sub := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp) hab
  have hdiff_m : Measurable fun x : Cells => pausedPath x b - pausedPath x a :=
    (measurable_pausedPath b).sub (measurable_pausedPath a)
  have hne_m : MeasurableSet ({x : ℝ | x ≠ 0} : Set ℝ) := (measurableSet_singleton (0 : ℝ)).compl
  have hpre : {ω : Ω | pausedPath (f ω) b - pausedPath (f ω) a ≠ 0}
      = f ⁻¹' ((fun x : Cells => pausedPath x b - pausedPath x a) ⁻¹' {x : ℝ | x ≠ 0}) := rfl
  rw [hpre, hmp.measure_preimage (hne_m.preimage hdiff_m).nullMeasurableSet,
    ← Measure.map_apply hdiff_m hne_m, hlaw_sub.map_eq]
  refine (pauseLaw_dirac_one_ne_zero_le _).trans_eq ?_
  rw [NNReal.coe_one, one_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]

/-- All-outlier event over any finite set `S : Finset ℕ` has `dynMeasure` probability at most
`p ^ S.card` (for `p = 1/2` and `|S| = 131`, `< 10⁻³⁹`!). -/
theorem devOutlier_all_prob_le (x : Option (Fin R)) (S : Finset ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dynMeasure {ω : DynSpace H R | ∀ b ∈ S, ω (.devOutU x b) < p}
      ≤ ENNReal.ofReal (p ^ S.card) := by
  have hsub : {ω : DynSpace H R | ∀ b ∈ S, ω (.devOutU x b) < p}
      = ⋂ b ∈ S, (fun ω : DynSpace H R => ω (.devOutU x b)) ⁻¹' Set.Iio p := by
    ext ω; simp
  rw [hsub, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (dynMeasure_iIndepFun_devOutU x)) S
    (sets := fun _ => Set.Iio p) (fun _ _ => measurableSet_Iio)]
  have hterm : ∀ b ∈ S,
      dynMeasure ((fun ω : DynSpace H R => ω (.devOutU x b)) ⁻¹' Set.Iio p) = ENNReal.ofReal p :=
    fun b _ => dynMeasure_devOutU_lt x b hp1
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, ← ENNReal.ofReal_pow hp0]

/-- General half-window Chernoff bound on `DynCoord.devOutU x`: for any `0 ≤ p ≤ 1` and `1 < a`,
`P(∑_{b ∈ S} 1_{devOutU x b < p} ≥ |S| / 2) ≤ ((1 - p + p * a²) / a) ^ |S|`. -/
theorem devOutlier_half_prob_le_of_p (x : Option (Fin R)) (S : Finset ℕ)
    {p a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 1 < a) :
    dynMeasure {ω : DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' : DynSpace H R | ω' (.devOutU x b) < p}).indicator (fun _ => (1 : ℝ)) ω}
      ≤ ENNReal.ofReal (((1 - p + p * a ^ 2) / a) ^ S.card) := by
  let E : ℕ → Set (DynSpace H R) := fun b => {ω | ω (.devOutU x b) < p}
  have hm : ∀ b, MeasurableSet (E b) := fun b =>
    measurableSet_Iio.preimage (measurable_pi_apply (DynCoord.devOutU x b))
  have hind : iIndepFun (fun b ω => (E b).indicator (fun _ => (1 : ℝ)) ω) dynMeasure :=
    (dynMeasure_iIndepFun_devOutU x).comp
      (fun _ u => (Set.Iio p).indicator (fun _ => (1 : ℝ)) u)
      fun _ => measurable_const.indicator measurableSet_Iio
  have ht : 0 < 2 * Real.log a := mul_pos two_pos (Real.log_pos ha)
  have hchern := indep_bernoulli_tail_le (P := dynMeasure) S hm hind ht (p := p) (q := 1 / 2)
    (fun b _ => (dynMeasure_devOutU_lt x b hp1).le) hp0
  refine hchern.trans_eq ?_
  congr 1
  have ha_pos : 0 < a := by linarith
  have hexp_t : Real.exp (2 * Real.log a) = a ^ 2 := by
    rw [show (2 : ℝ) * Real.log a = ((2 : ℕ) : ℝ) * Real.log a by norm_num,
      Real.exp_natCast_mul, Real.exp_log ha_pos]
  have hexp_neg : Real.exp (-(2 * Real.log a) * (1 / 2) * (S.card : ℝ)) = (a⁻¹) ^ S.card := by
    rw [show -(2 * Real.log a) * (1 / 2) * (S.card : ℝ)
        = (S.card : ℝ) * (-Real.log a) by ring,
      Real.exp_natCast_mul, Real.exp_neg, Real.exp_log ha_pos]
  rw [hexp_t, hexp_neg, ← mul_pow, inv_mul_eq_div]

private theorem exp_neg_18_le : Real.exp (-18 : ℝ) ≤ 2 / 10 ^ 8 := by
  have h2 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hq := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
    simp [Finset.sum_range_succ, Nat.factorial] at hq
    linarith
  have hpow : (65 / 24 : ℝ) ^ 18 ≤ Real.exp 18 := by
    calc (65 / 24 : ℝ) ^ 18 ≤ (Real.exp 1) ^ 18 := pow_le_pow_left₀ (by norm_num) h2 18
      _ = Real.exp 18 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 18) (by norm_num)]
  have hnum : (10 ^ 8 / 2 : ℝ) ≤ (65 / 24 : ℝ) ^ 18 := by norm_num
  linarith

private theorem exp_neg_32_le : Real.exp (-32 : ℝ) ≤ 1 / 10 ^ 13 := by
  have h2 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hq := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
    simp [Finset.sum_range_succ, Nat.factorial] at hq
    linarith
  have hpow : (65 / 24 : ℝ) ^ 32 ≤ Real.exp 32 := by
    calc (65 / 24 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2 32
      _ = Real.exp 32 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 32) (by norm_num)]
  have hnum : (10 ^ 13 : ℝ) ≤ (65 / 24 : ℝ) ^ 32 := by norm_num
  linarith

/-- **Unconditional single-regime half-window device-outlier bound (`< 1 / 10 ^ 10`):**
for ANY device `x`, ANY regime `m : ℤ`, and ANY window `S : Finset ℕ` with `131 ≤ S.card`,
integrating over the unconstrained `devRegimeParam x 4 m ~ N(0, 1)` under `condMeasure` gives
`P(∑_{b ∈ S} 1_{devOutU x b < (1/2) * sigmoid (-7/2 + (1/2) * Z_4)} ≥ |S| / 2) ≤ 1 / 10 ^ 10`. -/
theorem devOutlier_half_cond_le (x : Option (Fin R)) (m : ℤ) (S : Finset ℕ)
    (hS : 131 ≤ S.card) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' : DynSpace H R |
            ω' (.devOutU x b)
              < (1 / 2 : ℝ) * sigmoid (-7 / 2 + (1 / 2 : ℝ) * q.1 ⟨.devRegimeParam x 4 m, rfl⟩)}
          ).indicator (fun _ => (1 : ℝ)) q.2}
      ≤ ENNReal.ofReal (1 / 10 ^ 10) := by
  let c4 : DynHyperCoord H R := ⟨.devRegimeParam x 4 m, rfl⟩
  let Z : DynHyperSpace H R → ℝ := fun θ_d => θ_d c4
  have hZ_mp : MeasurePreserving Z dynHyperMeasure (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun c : DynHyperCoord H R => hyperCoordLaw c.1) c4
  let p_of : ℝ → ℝ := fun z => (1 / 2 : ℝ) * sigmoid (-7 / 2 + (1 / 2 : ℝ) * z)
  let A : Set (DynHyperSpace H R × DynSpace H R) := {q | (1 / 2 : ℝ) * (S.card : ℝ)
    ≤ ∑ b ∈ S, ({ω' : DynSpace H R | ω' (.devOutU x b) < p_of (Z q.1)}
      ).indicator (fun _ => (1 : ℝ)) q.2}
  have hA_sub : A ⊆ (Set.univ ×ˢ {ω : DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' | ω' (.devOutU x b) < (1 / 5 : ℝ)}).indicator (fun _ => (1 : ℝ)) ω})
      ∪ ({θ_d | (6 : ℝ) < Z θ_d} ×ˢ {ω : DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' | ω' (.devOutU x b) < (1 / 3 : ℝ)}).indicator (fun _ => (1 : ℝ)) ω})
      ∪ ({θ_d | (8 : ℝ) < Z θ_d} ×ˢ Set.univ) := by
    intro ⟨θ_d, ω⟩ hq
    have hq' : (1 / 2 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' : DynSpace H R | ω' (.devOutU x b) < p_of (Z θ_d)}
          ).indicator (fun _ => (1 : ℝ)) ω := hq
    by_cases h8 : (8 : ℝ) < Z θ_d
    · exact Or.inr ⟨h8, trivial⟩
    · push Not at h8
      by_cases h6 : (6 : ℝ) < Z θ_d
      · refine Or.inl (Or.inr ⟨h6, ?_⟩)
        have hp_le : p_of (Z θ_d) ≤ 1 / 3 := by
          have harg : -7 / 2 + (1 / 2 : ℝ) * Z θ_d ≤ 1 / 2 := by linarith
          have hsig : sigmoid (-7 / 2 + (1 / 2 : ℝ) * Z θ_d) ≤ sigmoid (1 / 2) :=
            sigmoid_strictMono.monotone harg
          have hs_ub : sigmoid (1 / 2) ≤ 2 / 3 := by
            unfold sigmoid
            have he : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            linarith
          dsimp only [p_of]; linarith
        refine le_trans hq' (Finset.sum_le_sum fun b _ => ?_)
        by_cases hb : ω (.devOutU x b) < p_of (Z θ_d)
        · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (lt_of_lt_of_le hb hp_le)]
        · rw [Set.indicator_of_notMem hb]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · push Not at h6
        refine Or.inl (Or.inl ⟨trivial, ?_⟩)
        have hp_le : p_of (Z θ_d) ≤ 1 / 5 := by
          have harg : -7 / 2 + (1 / 2 : ℝ) * Z θ_d ≤ -1 / 2 := by linarith
          have hsig : sigmoid (-7 / 2 + (1 / 2 : ℝ) * Z θ_d) ≤ sigmoid (-1 / 2) :=
            sigmoid_strictMono.monotone harg
          have hs_ub : sigmoid (-1 / 2) ≤ 2 / 5 := by
            unfold sigmoid
            have he : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
              linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
            rw [show -(-1 / 2 : ℝ) = 1 / 2 by ring, inv_le_comm₀ (by positivity) (by norm_num)]
            linarith
          dsimp only [p_of]; linarith
        refine le_trans hq' (Finset.sum_le_sum fun b _ => ?_)
        by_cases hb : ω (.devOutU x b) < p_of (Z θ_d)
        · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (lt_of_lt_of_le hb hp_le)]
        · rw [Set.indicator_of_notMem hb]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hb0 : dynMeasure {ω : DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' | ω' (.devOutU x b) < (1 / 5 : ℝ)}).indicator (fun _ => (1 : ℝ)) ω}
      ≤ ENNReal.ofReal ((4 / 5 : ℝ) ^ 131) := by
    have h := devOutlier_half_prob_le_of_p (H := H) x S (p := 1 / 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (1 - 1 / 5 + 1 / 5 * (2 : ℝ) ^ 2) / 2 = 4 / 5 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hS
  have hb1 : dynMeasure {ω : DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' | ω' (.devOutU x b) < (1 / 3 : ℝ)}).indicator (fun _ => (1 : ℝ)) ω}
      ≤ ENNReal.ofReal ((17 / 18 : ℝ) ^ 131) := by
    have h := devOutlier_half_prob_le_of_p (H := H) x S (p := 1 / 3) (a := 4 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (1 - 1 / 3 + 1 / 3 * (4 / 3 : ℝ) ^ 2) / (4 / 3) = 17 / 18 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hS
  have hz6 : dynHyperMeasure {θ_d | (6 : ℝ) < Z θ_d} ≤ ENNReal.ofReal (Real.exp (-18)) := by
    rw [show {θ_d : DynHyperSpace H R | (6 : ℝ) < Z θ_d} = Z ⁻¹' Set.Ioi 6 from rfl,
      hZ_mp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    simpa [show -((6 : ℝ) ^ 2 / 2) = -18 by norm_num] using
      gaussianReal_Ioi_le_exp (z := 6) (by norm_num)
  have hz8 : dynHyperMeasure {θ_d | (8 : ℝ) < Z θ_d} ≤ ENNReal.ofReal (Real.exp (-32)) := by
    rw [show {θ_d : DynHyperSpace H R | (8 : ℝ) < Z θ_d} = Z ⁻¹' Set.Ioi 8 from rfl,
      hZ_mp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    simpa [show -((8 : ℝ) ^ 2 / 2) = -32 by norm_num] using
      gaussianReal_Ioi_le_exp (z := 8) (by norm_num)
  have hprod0 : condMeasure (Set.univ ×ˢ {ω : DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' | ω' (.devOutU x b) < (1 / 5 : ℝ)}).indicator (fun _ => (1 : ℝ)) ω})
      ≤ ENNReal.ofReal ((4 / 5 : ℝ) ^ 131) := by
    unfold condMeasure
    rw [Measure.prod_prod, measure_univ, one_mul]; exact hb0
  have hprod1 : condMeasure ({θ_d | (6 : ℝ) < Z θ_d}
        ×ˢ {ω : DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' | ω' (.devOutU x b) < (1 / 3 : ℝ)}).indicator (fun _ => (1 : ℝ)) ω})
      ≤ ENNReal.ofReal ((2 / 10 ^ 8) * (17 / 18 : ℝ) ^ 131) := by
    unfold condMeasure
    rw [Measure.prod_prod, ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul' (hz6.trans (ENNReal.ofReal_le_ofReal exp_neg_18_le)) hb1
  have hprod2 : condMeasure ({θ_d | (8 : ℝ) < Z θ_d} ×ˢ Set.univ)
      ≤ ENNReal.ofReal (1 / 10 ^ 13) := by
    unfold condMeasure
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact hz8.trans (ENNReal.ofReal_le_ofReal exp_neg_32_le)
  calc condMeasure A
      ≤ condMeasure (Set.univ ×ˢ {ω : DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
            ≤ ∑ b ∈ S, ({ω' | ω' (.devOutU x b) < (1 / 5 : ℝ)}).indicator (fun _ => (1 : ℝ)) ω})
          + condMeasure ({θ_d | (6 : ℝ) < Z θ_d} ×ˢ {ω : DynSpace H R | (1 / 2 : ℝ) * (S.card : ℝ)
            ≤ ∑ b ∈ S, ({ω' | ω' (.devOutU x b) < (1 / 3 : ℝ)}).indicator (fun _ => (1 : ℝ)) ω})
          + condMeasure ({θ_d | (8 : ℝ) < Z θ_d} ×ˢ Set.univ) :=
        (measure_mono hA_sub).trans
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal ((4 / 5 : ℝ) ^ 131)
          + ENNReal.ofReal ((2 / 10 ^ 8) * (17 / 18 : ℝ) ^ 131)
          + ENNReal.ofReal (1 / 10 ^ 13) := add_le_add (add_le_add hprod0 hprod1) hprod2
    _ = ENNReal.ofReal ((4 / 5 : ℝ) ^ 131 + (2 / 10 ^ 8) * (17 / 18 : ℝ) ^ 131 + 1 / 10 ^ 13) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (1 / 10 ^ 10) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (4 / 5 : ℝ) ^ 131 ≤ 1 / 10 ^ 12 := by
            have h10 : (4 / 5 : ℝ) ^ 10 ≤ 11 / 100 := by norm_num
            have h130 : (4 / 5 : ℝ) ^ 130 ≤ (11 / 100 : ℝ) ^ 13 := by
              rw [show (130 : ℕ) = 10 * 13 by norm_num, pow_mul]
              exact pow_le_pow_left₀ (by positivity) h10 13
            have h131 : (4 / 5 : ℝ) ^ 131 ≤ (4 / 5 : ℝ) ^ 130 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            have hnum : (11 / 100 : ℝ) ^ 13 ≤ 1 / 10 ^ 12 := by norm_num
            linarith
          have h2 : (17 / 18 : ℝ) ^ 131 ≤ 1 / 1000 := by
            have h12 : (17 / 18 : ℝ) ^ 12 ≤ 51 / 100 := by norm_num
            have h120 : (17 / 18 : ℝ) ^ 120 ≤ (51 / 100 : ℝ) ^ 10 := by
              rw [show (120 : ℕ) = 12 * 10 by norm_num, pow_mul]
              exact pow_le_pow_left₀ (by positivity) h12 10
            have h131 : (17 / 18 : ℝ) ^ 131 ≤ (17 / 18 : ℝ) ^ 120 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            have hnum : (51 / 100 : ℝ) ^ 10 ≤ 12 / 10000 := by norm_num
            have h11 : (17 / 18 : ℝ) ^ 11 ≤ 6 / 10 := by norm_num
            have hfull : (17 / 18 : ℝ) ^ 131 ≤ (12 / 10000) * (6 / 10) := by
              rw [show (131 : ℕ) = 120 + 11 by norm_num, pow_add]
              exact mul_le_mul (h120.trans hnum) h11 (by positivity) (by norm_num)
            linarith
          linarith

end ElementaryTails

/-! ## Section 2: Linear-in-load finite-window Cramér–Lundberg tail for `switchedCoxRaw` -/

section CoxLinearLoadTail

private theorem exp_sub_one_le_mul_exp (x : ℝ) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at h2
  linarith

private theorem exp_neg_three_fourths_le_half : Real.exp (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
  have hq := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hq
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private theorem exp_one_eighth_le : Real.exp (1 / 8 : ℝ) ≤ 4 / 3 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 8 : ℝ)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  linarith

private theorem sum_succ_mul_half_pow_le (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k ≤ 4 := by
  have hclosed : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k
      = 4 - (2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      ring
  rw [hclosed N]
  have hnn : 0 ≤ (2 * (N : ℝ) + 4) * (1 / 2 : ℝ) ^ N := by positivity
  linarith

private theorem switchedCoxRaw_sub_eq_sum_sp {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    {s t : Time} (hst : s ≤ t) {S : Finset ℤ}
    (hS : Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t) ⊆ S) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ t
      - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ s
      = ∑ m ∈ S,
          (mean₁ m * (path₁ m (regimeCumIntensity sw lamSw rate₁ m t)
              - path₁ m (regimeCumIntensity sw lamSw rate₁ m s))
            + mean₂ m * (path₂ m (regimeCumIntensity sw lamSw rate₂ m t)
              - path₂ m (regimeCumIntensity sw lamSw rate₂ m s))) := by
  let Is := Finset.Icc (min 0 (regimeIdx sw lamSw s)) (max 0 (regimeIdx sw lamSw s))
  let It := Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t))
  let Sbig := S ∪ Is ∪ It
  rw [switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Sbig) Finset.subset_union_right,
    switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Sbig) (Finset.subset_union_right.trans Finset.subset_union_left),
    ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      fun m _ hmS => ?_).trans (Finset.sum_congr rfl fun _ _ => by ring)
  have hzero : ∀ (r : ℤ → Time → ℝ), Continuous (r m) → (∀ u, 0 ≤ r m u) →
      (∃ M, ∀ u, r m u ≤ M) →
      regimeCumIntensity sw lamSw r m t - regimeCumIntensity sw lamSw r m s = 0 := by
    intro r hcr hnn ⟨M, hMb⟩
    rw [regimeCumIntensity_sub hswm hlam m hcr hnn hMb s t,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · exact intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hst] at hu
    rw [ite_eq_right]
    intro heq
    exact hmS (hS (Finset.mem_Icc.mpr (heq ▸ ⟨regimeIdx_mono hswm hlam hu.1,
      regimeIdx_mono hswm hlam hu.2⟩)))
  rw [sub_eq_zero.mp (hzero rate₁ (hcont₁ m) (hnn₁ m) ⟨M₁ m, hbdd₁ m⟩),
    sub_eq_zero.mp (hzero rate₂ (hcont₂ m) (hnn₂ m) ⟨M₂ m, hbdd₂ m⟩)]
  ring

/-- **Shifted exponential MGF bound (`e^{α Δ} - 1`) for any `switchedCoxRaw` increment:**
preserves the linear factor `ρ` in the upper bound! -/
theorem switchedCoxRaw_sub_exp_sub_one_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {a b M ρ α : ℝ} (hab : a ≤ b) (hα : 0 < α) (hαM : α * M < 1)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
      mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (raw ω b - raw ω a)) - 1) ∂μΩ
      ≤ ENNReal.ofReal (Real.exp ((α * ρ / (1 - α * M)) * (b - a)) - 1) := by
  intro raw
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hmgf := switchedCoxRaw_sub_lintegral_exp_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
    hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂ hab hα hαM hmean_le hload
  have hadd : ∀ ω, ENNReal.ofReal (Real.exp (α * (raw ω b - raw ω a)))
      = ENNReal.ofReal (Real.exp (α * (raw ω b - raw ω a)) - 1) + 1 := fun ω => by
    have hge : 1 ≤ Real.exp (α * (raw ω b - raw ω a)) :=
      Real.one_le_exp (mul_nonneg hα.le (sub_nonneg.mpr (hraw_mono ω hab)))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hge) zero_le_one, sub_add_cancel]
  have hsum : (∫⁻ ω, ENNReal.ofReal (Real.exp (α * (raw ω b - raw ω a)) - 1) ∂μΩ) + 1
      ≤ ENNReal.ofReal (Real.exp ((α * ρ / (1 - α * M)) * (b - a)) - 1) + 1 := by
    have hL : (∫⁻ ω, ENNReal.ofReal (Real.exp (α * (raw ω b - raw ω a)) - 1) ∂μΩ) + 1
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (raw ω b - raw ω a))) ∂μΩ := by
      simp_rw [hadd]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    rw [hL]
    refine hmgf.trans_eq ?_
    have hρ_nn : 0 ≤ ρ := by
      have h0 := hload 0 0
      have h1 : 0 ≤ mean₁ 0 * rate₁ 0 0 + mean₂ 0 * rate₂ 0 0 :=
        add_nonneg (mul_nonneg (hm₁ 0) (hnn₁ 0 0)) (mul_nonneg (hm₂ 0) (hnn₂ 0 0))
      linarith
    have hge : 1 ≤ Real.exp ((α * ρ / (1 - α * M)) * (b - a)) :=
      Real.one_le_exp (mul_nonneg (div_nonneg (mul_nonneg hα.le hρ_nn) (sub_pos.mpr hαM).le)
        (sub_nonneg.mpr hab))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hge) zero_le_one, sub_add_cancel]
  exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top hsum

/-- **Linear-in-load finite-window Cramér–Lundberg tail**
(`switchedCoxRaw_window_sup_linearLoad_le`): if load `≤ ρ ≤ 1/64`, per-regime means `≤ M` across
`[t - T₁ - M, t]`, and `(7/8) * (a / M) ≥ 1`, then
`P(∃ s ∈ [t - T₁, t], a < raw t - raw s - (t - s)) ≤ 75 * ρ * exp (-(7/8) * a / M)`.
Zero past-regime assumptions outside `[t - T₁ - M, t]`! -/
theorem switchedCoxRaw_window_sup_linearLoad_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {t T₁ M ρ a : ℝ} (hT₁ : 0 ≤ T₁) (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρ64 : ρ ≤ 1 / 64)
    (haM : 8 / 7 * M ≤ a)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t - T₁ - M)) (regimeIdx sw lamSw t),
      mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | ∃ s ∈ Set.Icc (t - T₁) t, a < raw ω t - raw ω s - (t - s)}
      ≤ ENNReal.ofReal (75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := by
  intro raw
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  set N : ℕ := ⌊T₁ / M⌋₊ + 1
  set α : ℝ := (7 / 8 : ℝ) / M
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hαM : α * M = 7 / 8 := by dsimp only [α]; field_simp [hM.ne']
  have hαM_lt : α * M < 1 := by linarith
  set β : ℝ := α * ρ / (1 - α * M)
  have hβ_eq : β = 7 * ρ / M := by
    dsimp only [β]; rw [hαM]; dsimp only [α]; field_simp [hM.ne']; ring
  have hβM : β * M = 7 * ρ := by rw [hβ_eq]; field_simp [hM.ne']
  have hβM_le : β * M ≤ 1 / 8 := by linarith
  have hsub : {ω | ∃ s ∈ Set.Icc (t - T₁) t, a < raw ω t - raw ω s - (t - s)}
      ⊆ ⋃ k ∈ Finset.range N,
          {ω | (k : ℝ) * M + a < raw ω t - raw ω (t - ((k : ℝ) + 1) * M)} := by
    intro ω ⟨s, hs, hlt⟩
    set k : ℕ := ⌊(t - s) / M⌋₊
    have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hts_le : t - s ≤ T₁ := by linarith [hs.1]
    have hk_lt_N : k < N := by
      have h1 : ⌊(t - s) / M⌋₊ ≤ ⌊T₁ / M⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right hts_le hM.le)
      omega
    refine Set.mem_biUnion (Finset.mem_range.mpr hk_lt_N) ?_
    have hk_le : (k : ℝ) * M ≤ t - s := by
      have h1 : (k : ℝ) ≤ (t - s) / M := Nat.floor_le (div_nonneg hts_nn hM.le)
      exact (le_div_iff₀ hM).mp h1
    have hlt_k1 : t - s < ((k : ℝ) + 1) * M := by
      have h1 : (t - s) / M < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hM).mp h1
    have hmono := hraw_mono ω (show t - ((k : ℝ) + 1) * M ≤ s by linarith)
    change (k : ℝ) * M + a < raw ω t - raw ω (t - ((k : ℝ) + 1) * M)
    linarith
  have hterm : ∀ k ∈ Finset.range N,
      μΩ {ω | (k : ℝ) * M + a < raw ω t - raw ω (t - ((k : ℝ) + 1) * M)}
        ≤ ENNReal.ofReal (14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
            * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := fun k hk => by
    have hk_le_floor : k ≤ ⌊T₁ / M⌋₊ := by
      have := Finset.mem_range.mp hk; omega
    have hkM_le_T1 : (k : ℝ) * M ≤ T₁ := by
      have h1 : (k : ℝ) ≤ (⌊T₁ / M⌋₊ : ℝ) := Nat.cast_le.mpr hk_le_floor
      have h2 : (⌊T₁ / M⌋₊ : ℝ) ≤ T₁ / M := Nat.floor_le (div_nonneg hT₁ hM.le)
      exact (le_div_iff₀ hM).mp (h1.trans h2)
    set t_lo : Time := t - ((k : ℝ) + 1) * M
    have htlo_ge : t - T₁ - M ≤ t_lo := by dsimp only [t_lo]; linarith
    have htlo_le : t_lo ≤ t := by dsimp only [t_lo]; nlinarith
    have hmean_k : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw t_lo) (regimeIdx sw lamSw t),
        mean₁ m ≤ M ∧ mean₂ m ≤ M := fun m hm =>
      hmean_le m (Finset.mem_Icc.mpr ⟨(regimeIdx_mono hswm hlam htlo_ge).trans
        (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩)
    have hmgf := switchedCoxRaw_sub_exp_sub_one_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
      hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂ htlo_le hα_pos hαM_lt hmean_k hload
    have hdiff_t : t - t_lo = ((k : ℝ) + 1) * M := by dsimp only [t_lo]; ring
    set thr : ℝ := Real.exp (α * ((k : ℝ) * M + a)) - 1
    have hα_arg : 1 ≤ α * ((k : ℝ) * M + a) := by
      have h1 : 1 ≤ α * a := by
        have := mul_le_mul_of_nonneg_left haM hα_pos.le
        have h78 : α * (8 / 7 * M) = 1 := by dsimp only [α]; field_simp [hM.ne']
        linarith
      have h2 : 0 ≤ α * ((k : ℝ) * M) := by positivity
      linarith
    have hthr_ge : (1 / 2 : ℝ) * Real.exp (α * ((k : ℝ) * M + a)) ≤ thr := by
      have he2 : (2 : ℝ) ≤ Real.exp (α * ((k : ℝ) * M + a)) :=
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr hα_arg)
      dsimp only [thr]; linarith
    have hthr_pos : 0 < thr := lt_of_lt_of_le (by positivity) hthr_ge
    have hinc : {ω | (k : ℝ) * M + a < raw ω t - raw ω t_lo}
        ⊆ {ω | ENNReal.ofReal thr
            ≤ ENNReal.ofReal (Real.exp (α * (raw ω t - raw ω t_lo)) - 1)} := by
      intro ω hω
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [thr]
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hα_pos.le)]
    have hmarkov : ENNReal.ofReal thr * μΩ {ω | (k : ℝ) * M + a < raw ω t - raw ω t_lo}
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (raw ω t - raw ω t_lo)) - 1) ∂μΩ := by
      have hS_eq : ∀ ω, raw ω t - raw ω t_lo = ∑ m ∈ Finset.Icc (regimeIdx sw lamSw t_lo)
            (regimeIdx sw lamSw t),
          (mean₁ m * (pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m t)
            - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m t_lo))
          + mean₂ m * (pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m t)
            - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m t_lo))) := fun ω =>
        switchedCoxRaw_sub_eq_sum_sp hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
          (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) htlo_le Finset.Subset.rfl
      have hae : AEMeasurable (fun ω =>
          ENNReal.ofReal (Real.exp (α * (raw ω t - raw ω t_lo)) - 1)) μΩ := by
        have hae0 : AEMeasurable (fun ω => raw ω t - raw ω t_lo) μΩ := by
          simp_rw [hS_eq]
          refine Finset.aemeasurable_fun_sum _ fun m _ => AEMeasurable.add ?_ ?_
          · exact (((measurable_pausedPath _).sub
              (measurable_pausedPath _)).const_mul _).comp_aemeasurable (hlaw₁ m).aemeasurable
          · exact (((measurable_pausedPath _).sub
              (measurable_pausedPath _)).const_mul _).comp_aemeasurable (hlaw₂ m).aemeasurable
        exact (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub
          measurable_const).ennreal_ofReal).comp_aemeasurable hae0
      exact (mul_le_mul_right (measure_mono hinc) _).trans
        (mul_meas_ge_le_lintegral₀ hae (ENNReal.ofReal thr))
    have hdiv : μΩ {ω | (k : ℝ) * M + a < raw ω t - raw ω t_lo} * ENNReal.ofReal thr
        ≤ ENNReal.ofReal (Real.exp (β * (t - t_lo)) - 1) := by
      rw [mul_comm]; exact hmarkov.trans hmgf
    have hthr_ne0 : ENNReal.ofReal thr ≠ 0 := (ENNReal.ofReal_pos.mpr hthr_pos).ne'
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hthr_ne0) (Or.inl ENNReal.ofReal_ne_top)] at hdiv
    refine hdiv.trans ?_
    rw [← ENNReal.ofReal_div_of_pos hthr_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnum_le : Real.exp (β * (t - t_lo)) - 1
        ≤ (7 * ρ * ((k : ℝ) + 1)) * Real.exp (β * ((k : ℝ) + 1) * M) := by
      have harg_eq : β * (t - t_lo) = 7 * ρ * ((k : ℝ) + 1) := by
        rw [hdiff_t]; calc β * (((k : ℝ) + 1) * M) = (β * M) * ((k : ℝ) + 1) := by ring
          _ = 7 * ρ * ((k : ℝ) + 1) := by rw [hβM]
      have harg_eq2 : β * (t - t_lo) = β * ((k : ℝ) + 1) * M := by rw [hdiff_t]; ring
      calc Real.exp (β * (t - t_lo)) - 1
          ≤ (β * (t - t_lo)) * Real.exp (β * (t - t_lo)) := exp_sub_one_le_mul_exp _
        _ = (7 * ρ * ((k : ℝ) + 1)) * Real.exp (β * ((k : ℝ) + 1) * M) := by
            rw [← harg_eq2, harg_eq]
    have hexp_split : Real.exp (β * ((k : ℝ) + 1) * M) / Real.exp (α * ((k : ℝ) * M + a))
        ≤ (4 / 3 : ℝ) * Real.exp (-(7 / 8 : ℝ) * a / M) * (1 / 2 : ℝ) ^ k := by
      rw [← Real.exp_sub]
      have hsub_le : β * ((k : ℝ) + 1) * M - α * ((k : ℝ) * M + a)
          ≤ (1 / 8 : ℝ) + (-(7 / 8 : ℝ) * a / M) + (k : ℝ) * (-(3 / 4 : ℝ)) := by
        have h1 : β * ((k : ℝ) + 1) * M = (β * M) * (k : ℝ) + β * M := by ring
        have h2 : α * ((k : ℝ) * M + a) = (α * M) * (k : ℝ) + (7 / 8 : ℝ) * a / M := by
          dsimp only [α]; field_simp [hM.ne']
        have h3 : -(7 / 8 : ℝ) * a / M = -((7 / 8 : ℝ) * a / M) := by ring
        rw [h1, h2, hαM, h3]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [hβM_le]
      calc Real.exp (β * ((k : ℝ) + 1) * M - α * ((k : ℝ) * M + a))
          ≤ Real.exp ((1 / 8 : ℝ) + (-(7 / 8 : ℝ) * a / M) + (k : ℝ) * (-(3 / 4 : ℝ))) :=
            Real.exp_le_exp.mpr hsub_le
        _ = Real.exp (1 / 8 : ℝ) * Real.exp (-(7 / 8 : ℝ) * a / M)
              * (Real.exp (-(3 / 4 : ℝ))) ^ k := by
            rw [Real.exp_add, Real.exp_add, Real.exp_natCast_mul]
        _ ≤ (4 / 3 : ℝ) * Real.exp (-(7 / 8 : ℝ) * a / M) * (1 / 2 : ℝ) ^ k := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right exp_one_eighth_le (Real.exp_pos _).le)
              (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_fourths_le_half k)
              (by positivity) (by positivity)
    calc (Real.exp (β * (t - t_lo)) - 1) / thr
        ≤ ((7 * ρ * ((k : ℝ) + 1)) * Real.exp (β * ((k : ℝ) + 1) * M))
            / ((1 / 2 : ℝ) * Real.exp (α * ((k : ℝ) * M + a))) := by
          exact div_le_div₀ (by positivity) hnum_le (by positivity) hthr_ge
      _ = 14 * ρ * ((k : ℝ) + 1)
            * (Real.exp (β * ((k : ℝ) + 1) * M) / Real.exp (α * ((k : ℝ) * M + a))) := by ring
      _ ≤ 14 * ρ * ((k : ℝ) + 1)
            * ((4 / 3 : ℝ) * Real.exp (-(7 / 8 : ℝ) * a / M) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hexp_split (by positivity)
      _ = 14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
            * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by ring
  calc μΩ {ω | ∃ s ∈ Set.Icc (t - T₁) t, a < raw ω t - raw ω s - (t - s)}
      ≤ μΩ (⋃ k ∈ Finset.range N,
            {ω | (k : ℝ) * M + a < raw ω t - raw ω (t - ((k : ℝ) + 1) * M)}) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range N,
          μΩ {ω | (k : ℝ) * M + a < raw ω t - raw ω (t - ((k : ℝ) + 1) * M)} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range N,
          ENNReal.ofReal (14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
            * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ k ∈ Finset.range N,
          14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
            * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
    _ = ENNReal.ofReal (14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
          * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
        rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum4 := sum_succ_mul_half_pow_le N
        have hc : 14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M) * 4
            ≤ 75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M) := by
          have : 0 ≤ ρ * Real.exp (-(7 / 8 : ℝ) * a / M) := by positivity
          nlinarith
        exact (mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans hc

end CoxLinearLoadTail

/-! ## Section 3: Universal dyadic Chebyshev past-cutoff for any sub-1/4-load Cox process -/

section DyadicCoxPastCutoff

private theorem pausedPath_sub_moments_sp {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {cell : Ω → Cells} (hcell : HasLaw cell (cellsLaw 1 unitExp) μΩ)
    {a b μ : ℝ} (hab : a ≤ b) :
    let V : Ω → ℝ := fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a)
    MemLp V 2 μΩ ∧ (∫ ω, V ω ∂μΩ = μ * (b - a)) ∧ Var[V; μΩ] = 2 * μ ^ 2 * (b - a) := by
  intro V
  have hsub_law : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
      (pauseLaw (Real.toNNReal (b - a)) unitExp) μΩ := by
    have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
    rw [NNReal.coe_one, one_mul] at h; exact h.comp hcell
  have hmem0 : MemLp (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a) 2 μΩ := by
    have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (b - a))
    rw [← hsub_law.map_eq] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable hsub_law.aemeasurable).mp h
  have hint0 : ∫ ω, (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = b - a := by
    have h := hsub_law.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    dsimp only [Function.comp_apply] at h
    rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  have hvar0 : Var[fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a; μΩ] = 2 * (b - a) := by
    rw [← variance_id_map hsub_law.aemeasurable, hsub_law.map_eq]
    show Var[fun x : ℝ => x; pauseLaw (Real.toNNReal (b - a)) unitExp] = 2 * (b - a)
    rw [variance_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  refine ⟨hmem0.const_mul μ, ?_, ?_⟩
  · show ∫ ω, μ * (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = μ * (b - a)
    rw [integral_const_mul, hint0]
  · show Var[fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a); μΩ] = _
    rw [variance_const_mul, hvar0]; ring

/-- Exact variance bound for a single `switchedCoxRaw` increment `raw ω t - raw ω s` (`s ≤ t`)
expressed directly as a finite sum over the regimes `m ∈ Icc (regimeIdx s) (regimeIdx t)`
weighted by each regime's active time `∫_s^t (if regime u = m then 1 else 0) du`. -/
theorem switchedCoxRaw_sub_chebyshev_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {s t ρ : ℝ} (hst : s < t) (_hρ0 : 0 ≤ ρ) (hρ4 : ρ ≤ 1 / 4)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
    let len : ℤ → ℝ := fun m =>
      ∫ u in s..t, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0
    μΩ {ω | (t - s) / 2 < raw ω t - raw ω s}
      ≤ ENNReal.ofReal (32 * ρ * (∑ m ∈ S, (mean₁ m + mean₂ m) * len m) / (t - s) ^ 2) := by
  intro raw S len
  have hst_le : s ≤ t := hst.le
  let I₁ : ℤ → ℝ := fun m =>
    regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s
  let I₂ : ℤ → ℝ := fun m =>
    regimeCumIntensity sw lamSw rate₂ m t - regimeCumIntensity sw lamSw rate₂ m s
  let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
  let g : (k : Fin 2 × ℤ) → Cells → ℝ := fun k c =>
    if k.1 = 0 then mean₁ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 t)
      - pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 s))
    else mean₂ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 t)
      - pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 s))
  let Z : Fin 2 × ℤ → Ω → ℝ := fun k ω => g k (if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hraw_eq : ∀ ω, raw ω t - raw ω s = ∑ k ∈ K, Z k ω := fun ω => by
    dsimp only [raw]
    rw [switchedCoxRaw_sub_eq_sum_sp hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst_le Finset.Subset.rfl,
      Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by simp only [Z, g, ↓reduceIte, h10]
  have hmean_sum_le : ∑ m ∈ S, (mean₁ m * I₁ m + mean₂ m * I₂ m) ≤ ρ * (t - s) := by
    have hterm : ∀ m ∈ S, mean₁ m * I₁ m + mean₂ m * I₂ m
        = ∫ u in s..t, if regimeIdx sw lamSw u = m
            then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0 := fun m _ => by
      have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
        s t).const_mul (mean₁ m)
      have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
        s t).const_mul (mean₂ m)
      dsimp only [I₁, I₂]
      rw [regimeCumIntensity_sub hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) s t,
        regimeCumIntensity_sub hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) s t,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun u _ => by split_ifs <;> ring
    have hint_m : ∀ m ∈ S, IntervalIntegrable
        (fun u => if regimeIdx sw lamSw u = m
          then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume s t := fun m _ => by
      have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
        s t).const_mul (mean₁ m)
      have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
        s t).const_mul (mean₂ m)
      exact (hi1.add hi2).congr fun _ _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_m]
    have hsum_int : IntervalIntegrable (fun u => ∑ m ∈ S, if regimeIdx sw lamSw u = m
        then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume s t := by
      convert IntervalIntegrable.sum S hint_m using 1; funext u; rw [Finset.sum_apply]
    refine (intervalIntegral.integral_mono_on hst_le hsum_int intervalIntegrable_const
      fun u hu => ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    have hmem : regimeIdx sw lamSw u ∈ S :=
      Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
    rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u), ite_eq_left hmem]
    exact hload _ u
  have hlen_int : ∀ m, IntervalIntegrable
      (fun u => if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) volume s t :=
    fun m => intervalIntegrable_regimeRate hswm hlam (phaseRate := fun _ _ => (1 : ℝ)) m
      continuous_const (fun _ => zero_le_one) (M := 1) (fun _ => le_rfl) s t
  have hvar_m_le : ∀ m, mean₁ m ^ 2 * I₁ m + mean₂ m ^ 2 * I₂ m
      ≤ ρ * (mean₁ m + mean₂ m) * len m := fun m => by
    have h1 : mean₁ m ^ 2 * I₁ m ≤ ρ * mean₁ m * len m := by
      dsimp only [I₁, len]
      rw [regimeCumIntensity_sub hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) s t,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hst_le
        ((intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m)
          (hbdd₁ m) s t).const_mul _) ((hlen_int m).const_mul _) fun u _ => ?_
      split_ifs with hu
      · have hlu : mean₁ m * rate₁ m u ≤ ρ := by
          have h2 : 0 ≤ mean₂ m * rate₂ m u := mul_nonneg (hm₂ m) (hnn₂ m u)
          linarith [hload m u]
        nlinarith [hm₁ m]
      · simp
    have h2 : mean₂ m ^ 2 * I₂ m ≤ ρ * mean₂ m * len m := by
      dsimp only [I₂, len]
      rw [regimeCumIntensity_sub hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) s t,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hst_le
        ((intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m)
          (hbdd₂ m) s t).const_mul _) ((hlen_int m).const_mul _) fun u _ => ?_
      split_ifs with hu
      · have hlu : mean₂ m * rate₂ m u ≤ ρ := by
          have h1' : 0 ≤ mean₁ m * rate₁ m u := mul_nonneg (hm₁ m) (hnn₁ m u)
          linarith [hload m u]
        nlinarith [hm₂ m]
      · simp
    linarith
  have hZ_ind : iIndepFun Z μΩ := hind.comp g fun ⟨ph, _⟩ => by
    fin_cases ph <;>
      exact measurable_const.mul ((measurable_pausedPath _).sub (measurable_pausedPath _))
  have hZ_mom : ∀ k : Fin 2 × ℤ, MemLp (Z k) 2 μΩ
      ∧ (∫ ω, Z k ω ∂μΩ = if k.1 = 0 then mean₁ k.2 * I₁ k.2 else mean₂ k.2 * I₂ k.2)
      ∧ Var[Z k; μΩ] = if k.1 = 0 then 2 * mean₁ k.2 ^ 2 * I₁ k.2
          else 2 * mean₂ k.2 ^ 2 * I₂ k.2 := fun ⟨ph, m⟩ => by
    fin_cases ph
    · simpa [Z, g, I₁] using pausedPath_sub_moments_sp (hlaw₁ m)
        (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst_le) (μ := mean₁ m)
    · simpa [Z, g, I₂] using pausedPath_sub_moments_sp (hlaw₂ m)
        (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst_le) (μ := mean₂ m)
  let Y : Ω → ℝ := ∑ k ∈ K, Z k
  have hY_eq : ∀ ω, raw ω t - raw ω s = Y ω := fun ω => by
    simpa [Y, Finset.sum_apply] using hraw_eq ω
  have hY_mem : MemLp Y 2 μΩ := memLp_finsetSum' K fun k _ => (hZ_mom k).1
  have hY_mean : ∫ ω, Y ω ∂μΩ ≤ (t - s) / 4 := by
    have h1 : ∫ ω, Y ω ∂μΩ = ∑ k ∈ K, ∫ ω, Z k ω ∂μΩ := by
      simp_rw [Y, Finset.sum_apply]
      exact integral_finsetSum K fun k _ => ((hZ_mom k).1).integrable one_le_two
    rw [h1]
    have h2 : ∑ k ∈ K, ∫ ω, Z k ω ∂μΩ = ∑ m ∈ S, (mean₁ m * I₁ m + mean₂ m * I₂ m) := by
      rw [Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 := (hZ_mom (0, m)).2.1; have h1' := (hZ_mom (1, m)).2.1
      simp only [↓reduceIte, h10] at h0 h1'; rw [h0, h1']
    rw [h2]
    exact hmean_sum_le.trans (by nlinarith)
  have hY_var : Var[Y; μΩ] ≤ 2 * ρ * ∑ m ∈ S, (mean₁ m + mean₂ m) * len m := by
    rw [IndepFun.variance_sum (s := K) (fun k _ => (hZ_mom k).1)
      (fun a _ b _ hne => hZ_ind.indepFun hne), Finset.sum_product, Fin.sum_univ_two,
      ← Finset.sum_add_distrib]
    have h2 : ∑ m ∈ S, (Var[Z (0, m); μΩ] + Var[Z (1, m); μΩ])
        = ∑ m ∈ S, 2 * (mean₁ m ^ 2 * I₁ m + mean₂ m ^ 2 * I₂ m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 := (hZ_mom (0, m)).2.2; have h1' := (hZ_mom (1, m)).2.2
      simp only [↓reduceIte, h10] at h0 h1'; rw [h0, h1']; ring
    rw [h2]
    calc ∑ m ∈ S, 2 * (mean₁ m ^ 2 * I₁ m + mean₂ m ^ 2 * I₂ m)
        ≤ ∑ m ∈ S, 2 * (ρ * (mean₁ m + mean₂ m) * len m) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hvar_m_le m) zero_le_two
      _ = 2 * ρ * ∑ m ∈ S, (mean₁ m + mean₂ m) * len m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have hsub : {ω | (t - s) / 2 < raw ω t - raw ω s}
      ⊆ {ω | (t - s) / 4 ≤ |Y ω - ∫ ω', Y ω' ∂μΩ|} := fun ω hω => by
    have hlt : (t - s) / 2 < Y ω := by rwa [← hY_eq ω]
    have hpos : (t - s) / 4 ≤ Y ω - ∫ ω', Y ω' ∂μΩ := by linarith
    exact hpos.trans (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hY_mem (c := (t - s) / 4) (by linarith)
  refine (measure_mono hsub).trans (hcheb.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  calc Var[Y; μΩ] / ((t - s) / 4) ^ 2
      ≤ (2 * ρ * ∑ m ∈ S, (mean₁ m + mean₂ m) * len m) / ((t - s) / 4) ^ 2 :=
        div_le_div_of_nonneg_right hY_var (sq_nonneg _)
    _ = 32 * ρ * (∑ m ∈ S, (mean₁ m + mean₂ m) * len m) / (t - s) ^ 2 := by
        have hts : t - s ≠ 0 := (sub_pos.mpr hst).ne'
        field_simp [hts]; ring

/-- **Dyadic reduction of past backlog positivity:** for ANY monotone path `X : Time → ℝ` and
`T₁ > 0`, if `∃ s ≤ t - T₁, 0 < X t - X s - (t - s)`, then for some `k : ℕ`,
`(L_k / 2) < X t - X (t - L_k)` with `L_k = 2^(k + 1) * T₁`. -/
theorem monotone_past_sup_pos_exists_dyadic {X : Time → ℝ} (hm : Monotone X) {t T₁ : ℝ}
    (hT₁ : 0 < T₁) (h : ∃ s : Time, s ≤ t - T₁ ∧ 0 < X t - X s - (t - s)) :
    ∃ k : ℕ, ((2 : ℝ) ^ (k + 1) * T₁) / 2 < X t - X (t - (2 : ℝ) ^ (k + 1) * T₁) := by
  obtain ⟨s, hs_le, hpos⟩ := h
  have hts_ge : 1 ≤ (t - s) / T₁ := (one_le_div hT₁).mpr (by linarith)
  -- Find the unique `k : ℕ` with `2^k ≤ (t - s) / T₁ < 2^(k + 1)`.
  have hex : ∀ N : ℕ, (1 : ℝ) ≤ (t - s) / T₁ → (t - s) / T₁ < (2 : ℝ) ^ N →
      ∃ k : ℕ, (2 : ℝ) ^ k ≤ (t - s) / T₁ ∧ (t - s) / T₁ < (2 : ℝ) ^ (k + 1) := by
    intro N
    induction N with
    | zero => intro h1 hlt; simp at hlt; linarith
    | succ m ih =>
      intro h1 hlt
      by_cases hle : (2 : ℝ) ^ m ≤ (t - s) / T₁
      · exact ⟨m, hle, hlt⟩
      · exact ih h1 (lt_of_not_ge hle)
  have hbound : (t - s) / T₁ < (2 : ℝ) ^ (⌈(t - s) / T₁⌉₊ + 1) := by
    have h1 : (t - s) / T₁ ≤ (⌈(t - s) / T₁⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(t - s) / T₁⌉₊ : ℝ) < (2 : ℝ) ^ (⌈(t - s) / T₁⌉₊ + 1) := by
      have hn : ⌈(t - s) / T₁⌉₊ < 2 ^ (⌈(t - s) / T₁⌉₊ + 1) :=
        Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
      exact_mod_cast hn
    linarith
  obtain ⟨k, hk_lo, hk_hi⟩ := hex (⌈(t - s) / T₁⌉₊ + 1) hts_ge hbound
  refine ⟨k, ?_⟩
  have hlo : (2 : ℝ) ^ k * T₁ ≤ t - s := (le_div_iff₀ hT₁).mp hk_lo
  have hhi : t - s < (2 : ℝ) ^ (k + 1) * T₁ := (div_lt_iff₀ hT₁).mp hk_hi
  have hmono := hm (show t - (2 : ℝ) ^ (k + 1) * T₁ ≤ s by linarith)
  have hhalf : ((2 : ℝ) ^ (k + 1) * T₁) / 2 = (2 : ℝ) ^ k * T₁ := by rw [pow_succ]; ring
  rw [hhalf]
  linarith

end DyadicCoxPastCutoff

end Unisono.Solutions.Adaptive.Unified
