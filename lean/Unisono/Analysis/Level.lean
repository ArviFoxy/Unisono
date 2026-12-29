-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Playout latency margin under a continuous-time Campbell pause model

> **Status (supplementary component / oracle analysis):** This module proves
> algebraic and stochastic properties in a simplified component or oracle
> setting as a supplement to `Unisono.Spec`. Per `PRINCIPLES.md`, results
> here do **not** replace end-to-end proofs on `Unisono.Spec.Solution` and
> `Unisono.Spec.Objectives` under a named model class in `Unisono.Spec.Models`.


This module analyzes a standalone continuous-time approximation to the playout
buffer-level problem. It does not import `Unisono.Spec.Objectives`; its
objective `J(m)` is a continuous-time Campbell-formula model with the following
simplifications relative to the discrete specification:

* **Pauses versus outages.** A **pause** of duration `h` holds packets on a
  link for `h` seconds before delivering them, so a safety margin of `m`
  seconds above baseline path and processing delays absorbs up to `m` seconds
  and leaves `(h - m)⁺ = max (h - m) 0` seconds of missed audio.
  A margin does not shorten an outage that drops packets.
* **Unit conversion.** `J(m)` measures missed audio in **seconds per second**
  (`∫ (h - m)⁺ dν`), whereas `Unisono.Spec.Objectives.World.missed` counts
  missed **output samples per second**. Converting a specification missed-sample
  weight `c_M` to `wM` multiplies by the audio sample rate `ρ`: `wM = ρ * c_M`.
* **Discrete effects omitted.** This continuous-time model omits discrete
  device block-request boundaries, resampler lookahead, background jitter
  tails, and overlapping pauses.

Under Campbell's formula for a stationary marked point process with pause
intensity measure `ν = λ μ` (arrival rate `λ` per second times duration
distribution `μ`), a playout margin `m` incurs steady-state per-second cost:

    J(m) = wΛ · m + wΘ · (m - m₀)² + wM · ∫ (h - m)⁺ dν

where `wΛ` prices mean latency, `wΘ` prices quadratic deviation from a target
lip-sync margin `m₀` (determined by the target latency minus baseline path and
processing delay), and `wM` prices missed seconds per second.

## Main results

* **Missed-fraction quantile rule (`margin_best_missed`).** When `wΘ = 0`,
  any margin `m` satisfying `wM · ν {h > m} ≤ wΛ ≤ wM · ν {h ≥ m}`
  globally minimizes `wΛ · m + wM · ∫ (h - m)⁺ dν`.
* **Tracking + missed-fraction minimum (`margin_best_tracking`).** With
  quadratic tracking penalty `wΘ ≥ 0` around target margin `m₀`,
  any margin `m` satisfying
  `wM · ν {h > m} ≤ wΛ + 2 wΘ (m - m₀) ≤ wM · ν {h ≥ m}` globally minimizes
  `wΛ · m + wΘ · (m - m₀)² + wM · ∫ (h - m)⁺ dν`.
* **Linearity over fleet-averaged pause measures
  (`fleet_average_missed_cost`).** Averaging the Campbell missed-audio cost
  across `R` speakers with pause measures `ν r` at a shared margin `m` equals
  the single-measure cost under `ν̄ = (1 / R) ∑ r, ν r`. (This is an integral
  linearity identity for the Campbell model, not a theorem about
  `World.missed`.)
* **Exponential minimum (`margin_best_exponential`).** For exponential
  durations of mean `hBar > 0`, positive arrival rate and positive prices
  for misses and latency, the best nonnegative margin without tracking is
  `max 0 (hBar * log (λ * wM / wΛ))`. A zero miss price gives margin zero.
-/

@[expose] public noncomputable section

namespace Unisono.Analysis

open MeasureTheory Finset

/-- **The quantile minimizes the missed-fraction cost.** For a finite pause measure `ν`
with finite first moment, `wM ≥ 0`, and any `m` satisfying the quantile bracket
`wM · ν {h > m} ≤ wΛ ≤ wM · ν {h ≥ m}`, `m` globally minimizes
`x ↦ wΛ · x + wM · ∫ max (h - x) 0 dν` over `x : ℝ`. -/
theorem margin_best_missed (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hint : Integrable (fun h => h) ν)
    {wΛ wM m : ℝ} (hwM : 0 ≤ wM)
    (hlow : wM * ν.real {h | m < h} ≤ wΛ)
    (hhigh : wΛ ≤ wM * ν.real {h | m ≤ h}) (x : ℝ) :
    wΛ * m + wM * ∫ h, max (h - m) 0 ∂ν ≤ wΛ * x + wM * ∫ h, max (h - x) 0 ∂ν := by
  have hpos : ∀ y : ℝ, Integrable (fun h => max (h - y) 0) ν :=
    fun y => (hint.sub (integrable_const y)).pos_part
  rcases le_total m x with hmx | hxm
  · have hs : MeasurableSet {h : ℝ | m < h} := measurableSet_Ioi
    have hind : Integrable ({h : ℝ | m < h}.indicator 1) ν :=
      (integrable_const (1 : ℝ)).indicator hs
    have hpt : ∀ h, max (h - m) 0 - (x - m) * {h : ℝ | m < h}.indicator 1 h
        ≤ max (h - x) 0 := by
      intro h
      by_cases hh : m < h
      · rw [Set.indicator_of_mem (show h ∈ {h : ℝ | m < h} from hh), Pi.one_apply,
          max_eq_left (by linarith)]
        linarith [le_max_left (h - x) 0]
      · rw [Set.indicator_of_notMem (show h ∉ {h : ℝ | m < h} from hh),
          max_eq_right (by linarith)]
        linarith [le_max_right (h - x) 0]
    have hmono : ∫ h, (max (h - m) 0 - (x - m) * {h : ℝ | m < h}.indicator 1 h) ∂ν
        ≤ ∫ h, max (h - x) 0 ∂ν :=
      integral_mono ((hpos m).sub (hind.const_mul (x - m))) (hpos x) hpt
    rw [integral_sub (hpos m) (hind.const_mul (x - m)), integral_const_mul,
      integral_indicator_one hs] at hmono
    nlinarith [mul_le_mul_of_nonneg_left hmono hwM,
      mul_nonneg (sub_nonneg.2 hmx) (sub_nonneg.2 hlow)]
  · have hs : MeasurableSet {h : ℝ | m ≤ h} := measurableSet_Ici
    have hind : Integrable ({h : ℝ | m ≤ h}.indicator 1) ν :=
      (integrable_const (1 : ℝ)).indicator hs
    have hpt : ∀ h, max (h - m) 0 + (m - x) * {h : ℝ | m ≤ h}.indicator 1 h
        ≤ max (h - x) 0 := by
      intro h
      by_cases hh : m ≤ h
      · rw [Set.indicator_of_mem (show h ∈ {h : ℝ | m ≤ h} from hh), Pi.one_apply,
          max_eq_left (by linarith)]
        linarith [le_max_left (h - x) 0]
      · rw [Set.indicator_of_notMem (show h ∉ {h : ℝ | m ≤ h} from hh),
          max_eq_right (by linarith)]
        linarith [le_max_right (h - x) 0]
    have hmono : ∫ h, (max (h - m) 0 + (m - x) * {h : ℝ | m ≤ h}.indicator 1 h) ∂ν
        ≤ ∫ h, max (h - x) 0 ∂ν :=
      integral_mono ((hpos m).add (hind.const_mul (m - x))) (hpos x) hpt
    rw [integral_add (hpos m) (hind.const_mul (m - x)), integral_const_mul,
      integral_indicator_one hs] at hmono
    nlinarith [mul_le_mul_of_nonneg_left hmono hwM,
      mul_nonneg (sub_nonneg.2 hxm) (sub_nonneg.2 hhigh)]

/-- **The minimizer with tracking and missed fraction.** With latency weight `wΛ`,
quadratic tracking penalty `wΘ ≥ 0` around target margin `m₀`, missed-audio
weight `wM ≥ 0`, any margin `m` satisfying the subgradient bracket
`wM · ν {h > m} ≤ wΛ + 2 wΘ (m - m₀) ≤ wM · ν {h ≥ m}` globally minimizes
`x ↦ wΛ · x + wΘ · (x - m₀)² + wM · ∫ max (h - x) 0 dν`. -/
theorem margin_best_tracking (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hint : Integrable (fun h => h) ν)
    {wΛ wΘ wM m₀ m : ℝ} (hwΘ : 0 ≤ wΘ) (hwM : 0 ≤ wM)
    (hlow : wM * ν.real {h | m < h} ≤ wΛ + 2 * wΘ * (m - m₀))
    (hhigh : wΛ + 2 * wΘ * (m - m₀) ≤ wM * ν.real {h | m ≤ h}) (x : ℝ) :
    wΛ * m + wΘ * (m - m₀) ^ 2 + wM * ∫ h, max (h - m) 0 ∂ν
      ≤ wΛ * x + wΘ * (x - m₀) ^ 2 + wM * ∫ h, max (h - x) 0 ∂ν := by
  have hlin := margin_best_missed ν hint hwM hlow hhigh x
  have hquad : wΘ * (x - m₀) ^ 2 - wΘ * (m - m₀) ^ 2
      = 2 * wΘ * (m - m₀) * (x - m) + wΘ * (x - m) ^ 2 := by ring
  have hsq : 0 ≤ wΘ * (x - m) ^ 2 := mul_nonneg hwΘ (sq_nonneg _)
  linarith

/-- **Linearity of the Campbell missed-audio cost over fleet-averaged pause
measures.** For `R > 0` speakers with finite pause measures `ν r`, averaging
the Campbell missed-audio cost across `r` at a shared margin `m` equals the
single-measure cost under `ν̄ = (R : ℝ≥0∞)⁻¹ • ∑ r, ν r`. -/
theorem fleet_average_missed_cost {R : ℕ} (hR : 0 < R) (ν : Fin R → Measure ℝ)
    [∀ r, IsFiniteMeasure (ν r)]
    (hint : ∀ r, Integrable (fun h => h) (ν r)) (wΛ wM m : ℝ) :
    let νBar : Measure ℝ := ((R : ENNReal)⁻¹) • ∑ r : Fin R, ν r
    (∑ r : Fin R, (wΛ * m + wM * ∫ h, max (h - m) 0 ∂(ν r))) / R
      = wΛ * m + wM * ∫ h, max (h - m) 0 ∂νBar := by
  intro νBar
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hpos : ∀ r : Fin R, Integrable (fun h => max (h - m) 0) (ν r) :=
    fun r => ((hint r).sub (integrable_const m)).pos_part
  have hsum_int : ∫ h, max (h - m) 0 ∂(∑ r : Fin R, ν r)
      = ∑ r : Fin R, ∫ h, max (h - m) 0 ∂(ν r) :=
    integral_finsetSum_measure fun r _ => hpos r
  have hbar_int : ∫ h, max (h - m) 0 ∂νBar
      = (∑ r : Fin R, ∫ h, max (h - m) 0 ∂(ν r)) / R := by
    simp only [νBar, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, hsum_int, div_eq_inv_mul]
  rw [hbar_int, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- For exponential pauses of mean `hBar` arriving at rate `lam`,
the missed time per second at margin `x ≥ 0` is `lam * hBar * exp (-x / hBar)`.
This minimizes the resulting linear latency plus missed-time cost. -/
theorem margin_best_exponential {wΛ wM lam hBar : ℝ}
    (hwΛ : 0 < wΛ) (hlam : 0 < lam) (hhBar : 0 < hBar) (hwM : 0 ≤ wM)
    {x : ℝ} (hx : 0 ≤ x) :
    let mStar : ℝ := max 0 (hBar * Real.log (lam * wM / wΛ))
    wΛ * mStar + wM * (lam * hBar * Real.exp (-(mStar / hBar)))
      ≤ wΛ * x + wM * (lam * hBar * Real.exp (-(x / hBar))) := by
  rcases hwM.eq_or_lt with h | h
  · subst wM
    simpa using mul_nonneg hwΛ.le hx
  intro mStar
  set C : ℝ := lam * wM * hBar
  have hC : 0 < C := mul_pos (mul_pos hlam h) hhBar
  have hC_ratio : lam * wM / wΛ = C / (wΛ * hBar) := by
    unfold C
    rw [mul_div_mul_right _ _ hhBar.ne']
  have hrew : ∀ y : ℝ,
      wΛ * y + wM * (lam * hBar * Real.exp (-(y / hBar)))
        = wΛ * y + C * Real.exp (-(y / hBar)) := fun y => by
    unfold C
    ring
  rw [hrew mStar, hrew x]
  have hexp_bound : ∀ y : ℝ,
      Real.exp (-(mStar / hBar)) * (1 - (y - mStar) / hBar) ≤ Real.exp (-(y / hBar)) := by
    intro y
    have h1 := Real.add_one_le_exp (-((y - mStar) / hBar))
    have h2 : Real.exp (-(y / hBar))
        = Real.exp (-(mStar / hBar)) * Real.exp (-((y - mStar) / hBar)) := by
      rw [← Real.exp_add]
      congr 1
      have hh : hBar ≠ 0 := hhBar.ne'
      field_simp
      ring
    rw [h2]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(mStar / hBar))).le
    linarith
  have hstep : C * Real.exp (-(mStar / hBar)) * (1 - (x - mStar) / hBar)
      ≤ C * Real.exp (-(x / hBar)) := by
    have := mul_le_mul_of_nonneg_left (hexp_bound x) hC.le
    linarith
  by_cases hge : wΛ * hBar ≤ C
  · have hlog_nonneg : 0 ≤ Real.log (C / (wΛ * hBar)) := by
      apply Real.log_nonneg
      rw [one_le_div (mul_pos hwΛ hhBar)]
      exact hge
    have hm_eq : mStar = hBar * Real.log (C / (wΛ * hBar)) := by
      simp only [mStar, hC_ratio]
      exact max_eq_right (mul_nonneg hhBar.le hlog_nonneg)
    have hCe : C * Real.exp (-(mStar / hBar)) = wΛ * hBar := by
      rw [hm_eq]
      have hh : hBar ≠ 0 := hhBar.ne'
      have hdiv : hBar * Real.log (C / (wΛ * hBar)) / hBar = Real.log (C / (wΛ * hBar)) := by
        field_simp
      rw [hdiv, Real.exp_neg, Real.exp_log (div_pos hC (mul_pos hwΛ hhBar))]
      have hCne : C ≠ 0 := hC.ne'
      field_simp
    have hcalc : C * Real.exp (-(mStar / hBar)) * (1 - (x - mStar) / hBar)
        = wΛ * hBar - wΛ * (x - mStar) := by
      rw [hCe]
      have hh : hBar ≠ 0 := hhBar.ne'
      field_simp
    linarith
  · push Not at hge
    have hlog_neg : Real.log (C / (wΛ * hBar)) < 0 := by
      apply Real.log_neg (div_pos hC (mul_pos hwΛ hhBar))
      rw [div_lt_one (mul_pos hwΛ hhBar)]
      exact hge
    have hm_eq : mStar = 0 := by
      simp only [mStar, hC_ratio]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hhBar.le hlog_neg.le)
    rw [hm_eq] at hstep ⊢
    simp only [zero_div, neg_zero, Real.exp_zero, mul_one, mul_zero, zero_add, sub_zero] at hstep ⊢
    have hslope : 0 ≤ (wΛ - C / hBar) * x := by
      apply mul_nonneg _ hx
      rw [sub_nonneg, div_le_iff₀ hhBar]
      linarith
    have halg : C * (1 - x / hBar) = C - (C / hBar) * x := by ring
    linarith

end Unisono.Analysis
