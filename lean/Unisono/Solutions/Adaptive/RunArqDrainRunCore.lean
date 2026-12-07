/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainAct
public import Unisono.Solutions.Adaptive.RunArqDrainSup

/-!
# Pure `EpisodeProcess` Probability Engine for Unconditional Wi-Fi / Hybrid ARQ Bounds

Provides the five self-contained, pure-`EpisodeProcess` (`HasIndepIncrements` + `pauseLaw`)
probability primitives used by `RunArqDrainRunPiece0` and `RunArqDrainRun` to prove unconditional
block-delivery bounds directly on runs of `adaptiveCodedSolutionOfTold`:

1. **Exact Erlang, compound-Poisson (`pauseLaw`), and two-phase mixture tails**
   (`erlangTail`, `sumLaw_expMeasure_Ioi`, `measure_sum_erlang_Ioi_le`,
   `pauseLaw_twoPhase_eq_conv`, `measure_pauseLaw_exp_gt_le`,
   `lintegral_pauseLaw_exp_thinned_le`, `lintegral_pauseLaw_storm_thinned_le`).
2. **Exact 1D discrete Abel grid convolution** (`abelGridConv`, `abelGridConv_sound`,
   `abelGridConv_restricted_sound`, `subprobAbel_sound`) and subset convolution
   (`subsetConv`, `subsetConv_sound`).
3. **Pure-`EpisodeProcess` multi-checkpoint renewal DP** (`backlogM_add_eq_max`,
   `epStepGap`, `epStepGap_sound`, `epStepHit`, `epStepHit_sound`, `epMultiHitBound`,
   `epMultiHitBound_sound`).
4. **Crossing-`0` backlog absorption and Last-Zero-Grid decomposition**
   (`backlogM_le_shift_of_le`, `activeCellDur_sum_post_E0_le`, `lastZero_exists_bin`,
   `measure_lastZero_bin_exp_le`, `measure_lastZero_bin_twoPhase_le`).
5. **Delay-threshold active-cell potential, ungated Lyapunov contraction, and sequential
   `ChosenMessage` Geometric MGF** (`remAct_pos_imp_activeCellDur_eq`, `activeCellDurD_step_le`,
   `lyapunov_exp_rec_le`, `lyapunov_step_disjoint_le`, `measure_ebChain_mgf_le`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (sumLaw pauseLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Exact Erlang, `pauseLaw`, and Two-Phase Mixture Bounds -/

section ErlangAndPauseLaw

/-- Closed-form Erlang upper tail: `exp (-μ * x) * ∑ j ∈ range k, (μ * x)^j / j!` for `x ≥ 0`,
and `1` for `x < 0` (when `k ≥ 1`; `0` when `k = 0` and `x ≥ 0`). -/
def erlangTail (k : ℕ) (μ x : ℝ) : ℝ :=
  if x < 0 then 1
  else Real.exp (-μ * x) * ∑ j ∈ Finset.range k, (μ * x) ^ j / (j.factorial : ℝ)

theorem erlangTail_zero_of_nonneg (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) : erlangTail 0 μ x = 0 := by
  simp [erlangTail, not_lt.2 hx]

theorem erlangTail_one_of_nonneg (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    erlangTail 1 μ x = Real.exp (-μ * x) := by
  simp [erlangTail, not_lt.2 hx]

theorem erlangTail_nonneg {k : ℕ} {μ x : ℝ} (hμ : 0 ≤ μ) : 0 ≤ erlangTail k μ x := by
  unfold erlangTail
  split_ifs with hx
  · exact zero_le_one
  · have hx' : 0 ≤ x := not_lt.1 hx
    refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => ?_)
    exact div_nonneg (pow_nonneg (mul_nonneg hμ hx') j) (Nat.cast_nonneg _)

theorem erlangTail_le_one {k : ℕ} {μ x : ℝ} (hμ : 0 ≤ μ) : erlangTail k μ x ≤ 1 := by
  unfold erlangTail
  split_ifs with hx
  · exact le_rfl
  · have hx' : 0 ≤ x := not_lt.1 hx
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hμ hx') k
    calc Real.exp (-μ * x) * ∑ j ∈ Finset.range k, (μ * x) ^ j / (j.factorial : ℝ)
        ≤ Real.exp (-μ * x) * Real.exp (μ * x) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp

theorem erlangTail_antitone {k : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    Antitone (fun x => erlangTail k μ x) := by
  intro x y hxy
  dsimp only
  by_cases hx : x < 0
  · have h1 : erlangTail k μ x = 1 := by simp [erlangTail, hx]
    rw [h1]; exact erlangTail_le_one hμ.le
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hx0 : 0 ≤ x := not_lt.1 hx
      have hy0 : 0 ≤ y := hx0.trans hxy
      simp [erlangTail, not_lt.2 hx0, not_lt.2 hy0]
    · have hx0 : 0 ≤ x := not_lt.1 hx
      have hy0 : 0 ≤ y := hx0.trans hxy
      simp only [erlangTail, not_lt.2 hx0, not_lt.2 hy0, ↓reduceIte]
      have hderiv : ∀ t : ℝ, HasDerivAt
          (fun u => Real.exp (-μ * u) * ∑ j ∈ Finset.range k, (μ * u) ^ j / (j.factorial : ℝ))
          (-μ * Real.exp (-μ * t) * ((μ * t) ^ (k - 1) / ((k - 1).factorial : ℝ))) t := by
        intro t
        have h1 : HasDerivAt (fun u => Real.exp (-μ * u)) (-μ * Real.exp (-μ * t)) t := by
          have h0 := (hasDerivAt_id t).const_mul (-μ)
          simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-μ * t)).comp t h0
        have h2 : HasDerivAt
            (fun u => ∑ j ∈ Finset.range k, (μ * u) ^ j / (j.factorial : ℝ))
            (∑ j ∈ Finset.range k,
              (j : ℝ) * (μ * t) ^ (j - 1) * μ / (j.factorial : ℝ)) t := by
          refine HasDerivAt.fun_sum fun j _ => ?_
          have hp : HasDerivAt (fun u => (μ * u) ^ j)
              ((j : ℝ) * (μ * t) ^ (j - 1) * μ) t := by
            have := ((hasDerivAt_id t).const_mul μ).fun_pow j
            simpa [mul_assoc, mul_comm, mul_left_comm] using this
          exact hp.div_const _
        have hprod := h1.fun_mul h2
        have hteles : -μ * Real.exp (-μ * t)
              * (∑ j ∈ Finset.range k, (μ * t) ^ j / (j.factorial : ℝ))
            + Real.exp (-μ * t)
              * (∑ j ∈ Finset.range k, (j : ℝ) * (μ * t) ^ (j - 1) * μ / (j.factorial : ℝ))
            = -μ * Real.exp (-μ * t) * ((μ * t) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
          have hshift : ∑ j ∈ Finset.range (m + 1),
                (j : ℝ) * (μ * t) ^ (j - 1) * μ / (j.factorial : ℝ)
              = μ * ∑ j ∈ Finset.range m, (μ * t) ^ j / (j.factorial : ℝ) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
            have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
            field_simp [hj1]
          rw [hshift, Finset.sum_range_succ, Nat.succ_sub_one]; ring
        convert hprod using 1; exact hteles.symm
      exact antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t).deriv]
          have ht0 : 0 ≤ t := by simp only [interior_Ici] at ht; exact ht.le
          have hnn : 0 ≤ Real.exp (-μ * t) * ((μ * t) ^ (k - 1) / ((k - 1).factorial : ℝ)) :=
            mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hμ.le ht0) _)
              (Nat.cast_nonneg _))
          nlinarith)
        hx0 hy0 hxy

/-- Polynomial integral helper for the Erlang induction:
`∫ y in Icc 0 x, μ * (μ * (x - y))^j = (μ * x)^(j + 1) / (j + 1)`. -/
private theorem lintegral_Icc_exp_poly {μ x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) (j : ℕ) :
    ∫⁻ y in Set.Icc 0 x, ENNReal.ofReal (μ * ((μ * (x - y)) ^ j / (j.factorial : ℝ)))
      = ENNReal.ofReal ((μ * x) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
  have hcont : Continuous fun y : ℝ => μ * ((μ * (x - y)) ^ j / (j.factorial : ℝ)) := by fun_prop
  have hnn : ∀ y ∈ Set.Icc (0 : ℝ) x,
      0 ≤ μ * ((μ * (x - y)) ^ j / (j.factorial : ℝ)) := fun y hy =>
    mul_nonneg hμ.le (div_nonneg (pow_nonneg (mul_nonneg hμ.le (sub_nonneg.2 hy.2)) j)
      (Nat.cast_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hnn)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  congr 1
  let F : ℝ → ℝ := fun y => -((μ * (x - y)) ^ (j + 1) / ((j + 1).factorial : ℝ))
  have hF : ∀ y ∈ Set.uIcc 0 x, HasDerivAt F
      (μ * ((μ * (x - y)) ^ j / (j.factorial : ℝ))) y := fun y _ => by
    have h1 : HasDerivAt (fun u => μ * (x - u)) (-μ) y := by
      have := ((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul μ
      simpa using this
    have h2 : HasDerivAt (fun u => (μ * (x - u)) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * (μ * (x - y)) ^ j * (-μ)) y := by
      simpa [Nat.add_sub_cancel] using h1.fun_pow (j + 1)
    have h3 : HasDerivAt F (-((((j + 1 : ℕ) : ℝ) * (μ * (x - y)) ^ j * (-μ))
        / ((j + 1).factorial : ℝ))) y := (h2.div_const _).neg
    convert h3 using 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    field_simp [hj1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 x)]
  simp [F]

theorem isProb_sumLaw {F : Measure ℝ} [IsProbabilityMeasure F] :
    ∀ k : ℕ, IsProbabilityMeasure (sumLaw F k)
  | 0 => by simp [sumLaw]; infer_instance
  | k + 1 => by
    have := isProb_sumLaw (F := F) k
    simp only [sumLaw]; infer_instance

theorem conv_Ioi_eq_lintegral (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (x : ℝ) :
    (μ ∗ ν) (Set.Ioi x) = ∫⁻ a, ν (Set.Ioi (x - a)) ∂μ := by
  rw [← lintegral_indicator_one measurableSet_Ioi,
    Measure.lintegral_conv (f := (Set.Ioi x).indicator 1)
      ((measurable_const : Measurable (fun _ : ℝ => (1 : ℝ≥0∞))).indicator measurableSet_Ioi)]
  refine lintegral_congr fun a => ?_
  have hind : (fun b => (Set.Ioi x).indicator (1 : ℝ → ℝ≥0∞) (a + b))
      = (Set.Ioi (x - a)).indicator (1 : ℝ → ℝ≥0∞) := by
    ext b; by_cases h : x < a + b
    · have h' : x - a < b := by linarith
      simp [Set.indicator_of_mem, h, h']
    · have h' : ¬ (x - a < b) := by linarith
      simp [Set.indicator_of_notMem, h, h']
  rw [hind, lintegral_indicator_one measurableSet_Ioi]

private theorem measurable_erlangTail (k : ℕ) (μ : ℝ) : Measurable (fun x => erlangTail k μ x) := by
  unfold erlangTail
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  exact (measurable_const.mul measurable_id).exp.mul
    (Finset.measurable_sum _ fun j _ => ((measurable_const.mul measurable_id).pow_const j).div_const _)

theorem lintegral_finset_sum_m {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Exact Erlang tail formula for `sumLaw (expMeasure μ) k (Set.Ioi x)` for all `k : ℕ`, `x ≥ 0`. -/
theorem sumLaw_expMeasure_Ioi {μ : ℝ} (hμ : 0 < μ) :
    ∀ (k : ℕ) {x : ℝ}, 0 ≤ x →
      sumLaw (expMeasure μ) k (Set.Ioi x) = ENNReal.ofReal (erlangTail k μ x)
  | 0, x, hx => by
    simp [sumLaw, Measure.dirac_apply' _ measurableSet_Ioi, erlangTail, not_lt.2 hx]
  | k + 1, x, hx => by
    have := isProbabilityMeasure_expMeasure hμ
    have := isProb_sumLaw (F := expMeasure μ) k
    have hconv : sumLaw (expMeasure μ) (k + 1) (Set.Ioi x)
        = ∫⁻ y, sumLaw (expMeasure μ) k (Set.Ioi (x - y)) ∂(expMeasure μ) := by
      simp only [sumLaw]
      rw [Measure.conv_comm, conv_Ioi_eq_lintegral]
    have hIio0 : expMeasure μ (Set.Iio 0) = 0 := by
      have h1 : expMeasure μ (Set.Iic 0) = 0 := by
        rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
        change ∫⁻ y in Set.Iic 0, exponentialPDF μ y = 0
        rw [lintegral_exponentialPDF_eq_antiDeriv hμ 0]; simp
      exact measure_mono_null Set.Iio_subset_Iic_self h1
    have hsplit : ∫⁻ y, sumLaw (expMeasure μ) k (Set.Ioi (x - y)) ∂(expMeasure μ)
        = (∫⁻ y in Set.Ioi x, sumLaw (expMeasure μ) k (Set.Ioi (x - y)) ∂(expMeasure μ))
          + ∫⁻ y in Set.Icc 0 x, sumLaw (expMeasure μ) k (Set.Ioi (x - y)) ∂(expMeasure μ) := by
      have hunion : Set.Ioi x ∪ Set.Icc 0 x = Set.Ici 0 := by
        ext y; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ici]
        constructor
        · rintro (h | ⟨h, _⟩); exact hx.trans h.le; exact h
        · intro hy; rcases lt_or_ge x y with h | h; exact Or.inl h; exact Or.inr ⟨hy, h⟩
      have hdisj : Disjoint (Set.Ioi x) (Set.Icc 0 x) :=
        Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2.2 h1
      have hae : ∀ᵐ y ∂(expMeasure μ), y ∈ Set.Ici 0 := by
        rw [ae_iff]
        have hset : {a : ℝ | a ∉ Set.Ici 0} = Set.Iio 0 := by ext a; simp
        rw [hset]; exact hIio0
      rw [← lintegral_union measurableSet_Icc hdisj, hunion,
        Measure.restrict_eq_self_of_ae_mem hae]
    have hpart1 : ∫⁻ y in Set.Ioi x, sumLaw (expMeasure μ) k (Set.Ioi (x - y)) ∂(expMeasure μ)
        = ENNReal.ofReal (Real.exp (-μ * x)) := by
      have h1 : ∀ y ∈ Set.Ioi x, sumLaw (expMeasure μ) k (Set.Ioi (x - y)) = 1 := fun y hy => by
        have hlt : x - y < 0 := sub_neg.2 hy
        have hnull : sumLaw (expMeasure μ) k (Set.Iio 0) = 0 := sumLaw_Iio_zero hIio0 k
        have hsub : Set.Ici 0 ⊆ Set.Ioi (x - y) := fun z hz => hlt.trans_le hz
        have hcompl : sumLaw (expMeasure μ) k (Set.Ici 0) = 1 := by
          rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hnull, tsub_zero]
        exact le_antisymm prob_le_one (hcompl ▸ measure_mono hsub)
      rw [setLIntegral_congr_fun measurableSet_Ioi h1, setLIntegral_const, one_mul,
        expMeasure_Ioi hμ hx]
    have hpart2 : ∫⁻ y in Set.Icc 0 x, sumLaw (expMeasure μ) k (Set.Ioi (x - y)) ∂(expMeasure μ)
        = ENNReal.ofReal (Real.exp (-μ * x)
            * ∑ j ∈ Finset.range k, (μ * x) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
      have hcongr : ∀ y ∈ Set.Icc 0 x,
          sumLaw (expMeasure μ) k (Set.Ioi (x - y)) = ENNReal.ofReal (erlangTail k μ (x - y)) :=
        fun y hy => sumLaw_expMeasure_Ioi hμ k (sub_nonneg.2 hy.2)
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
      have hm_pdf : Measurable (exponentialPDF μ) := by
        unfold exponentialPDF exponentialPDFReal; fun_prop
      have hm_et : Measurable (fun y => ENNReal.ofReal (erlangTail k μ (x - y))) :=
        ((measurable_erlangTail k μ).comp (measurable_const.sub measurable_id)).ennreal_ofReal
      have hexp_eq : expMeasure μ = volume.withDensity (exponentialPDF μ) := by
        rw [expMeasure, gammaMeasure]; rfl
      rw [hexp_eq, setLIntegral_withDensity_eq_setLIntegral_mul _
        hm_pdf hm_et measurableSet_Icc]
      have hdens : ∀ y ∈ Set.Icc 0 x,
          exponentialPDF μ y * ENNReal.ofReal (erlangTail k μ (x - y))
            = ∑ j ∈ Finset.range k,
                ENNReal.ofReal (Real.exp (-μ * x))
                  * ENNReal.ofReal (μ * ((μ * (x - y)) ^ j / (j.factorial : ℝ))) := fun y hy => by
        have hxy : 0 ≤ x - y := sub_nonneg.2 hy.2
        have hpdf : exponentialPDF μ y = ENNReal.ofReal (μ * Real.exp (-μ * y)) := by
          unfold exponentialPDF exponentialPDFReal gammaPDFReal
          simp [hy.1, Real.Gamma_one, neg_mul]
        rw [hpdf, erlangTail, ite_eq_right (not_lt.2 hxy), ← ENNReal.ofReal_mul (by positivity)]
        have hmul : μ * Real.exp (-μ * y)
              * (Real.exp (-μ * (x - y)) * ∑ j ∈ Finset.range k,
                  (μ * (x - y)) ^ j / (j.factorial : ℝ))
            = ∑ j ∈ Finset.range k,
                Real.exp (-μ * x) * (μ * ((μ * (x - y)) ^ j / (j.factorial : ℝ))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hexp : Real.exp (-μ * y) * Real.exp (-μ * (x - y)) = Real.exp (-μ * x) := by
            rw [← Real.exp_add]; congr 1; ring
          calc μ * Real.exp (-μ * y) * (Real.exp (-μ * (x - y)) * ∑ j ∈ Finset.range k,
                  (μ * (x - y)) ^ j / (j.factorial : ℝ))
              = (Real.exp (-μ * y) * Real.exp (-μ * (x - y)))
                  * (μ * ∑ j ∈ Finset.range k, (μ * (x - y)) ^ j / (j.factorial : ℝ)) := by ring
            _ = Real.exp (-μ * x) * (μ * ∑ j ∈ Finset.range k,
                  (μ * (x - y)) ^ j / (j.factorial : ℝ)) := by rw [hexp]
        rw [hmul, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
          mul_nonneg (Real.exp_pos _).le (mul_nonneg hμ.le
            (div_nonneg (pow_nonneg (mul_nonneg hμ.le hxy) j) (Nat.cast_nonneg _))))]
        refine Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (Real.exp_pos _).le
      rw [setLIntegral_congr_fun measurableSet_Icc (fun y hy => by
            simpa only [Pi.mul_apply] using hdens y hy),
        lintegral_finset_sum_m _ _ _ (fun j _ => by fun_prop)]
      have hterm_int : ∀ j ∈ Finset.range k,
          ∫⁻ y in Set.Icc 0 x, ENNReal.ofReal (Real.exp (-μ * x))
              * ENNReal.ofReal (μ * ((μ * (x - y)) ^ j / (j.factorial : ℝ)))
            = ENNReal.ofReal (Real.exp (-μ * x)
                * ((μ * x) ^ (j + 1) / ((j + 1).factorial : ℝ))) := fun j _ => by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_Icc_exp_poly hμ hx j,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [Finset.sum_congr rfl hterm_int,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
          mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hμ.le hx) _)
            (Nat.cast_nonneg _))), ← Finset.mul_sum]
    rw [hconv, hsplit, hpart1, hpart2, ← ENNReal.ofReal_add (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ =>
        div_nonneg (pow_nonneg (mul_nonneg hμ.le hx) _) (Nat.cast_nonneg _)))]
    congr 1
    simp only [erlangTail, not_lt.2 hx, ↓reduceIte, Finset.sum_range_succ', Nat.factorial_zero,
      Nat.cast_one, pow_zero, div_one, mul_add, mul_one, add_comm]

/-- **1-line exact bound on the sum of two independent Erlang laws (`measure_sum_erlang_Ioi_le`):**
for `μ_f > μ_s > 0`, `nf, ns : ℕ`, `u ≥ 0`:
`(sumLaw (expMeasure μ_f) nf ∗ sumLaw (expMeasure μ_s) ns) (Ioi u) ≤`
`min 1 (erlangTail nf μ_f u + (μ_f / (μ_f - μ_s))^nf * erlangTail ns μ_s u)`. -/
theorem measure_sum_erlang_Ioi_le {μ_f μ_s u : ℝ} (hμs : 0 < μ_s) (hμlt : μ_s < μ_f)
    (hu : 0 ≤ u) (nf ns : ℕ) :
    (sumLaw (expMeasure μ_f) nf ∗ sumLaw (expMeasure μ_s) ns) (Set.Ioi u)
      ≤ ENNReal.ofReal (min 1 (erlangTail nf μ_f u
          + (μ_f / (μ_f - μ_s)) ^ nf * erlangTail ns μ_s u)) := by
  have hμf : 0 < μ_f := hμs.trans hμlt
  have := isProbabilityMeasure_expMeasure hμf
  have := isProbabilityMeasure_expMeasure hμs
  have := isProb_sumLaw (F := expMeasure μ_f) nf
  have := isProb_sumLaw (F := expMeasure μ_s) ns
  rcases le_total 1 (erlangTail nf μ_f u + (μ_f / (μ_f - μ_s)) ^ nf * erlangTail ns μ_s u) with
    hge | hle
  · rw [min_eq_left hge, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hle, conv_Ioi_eq_lintegral]
  have hIio0_f : expMeasure μ_f (Set.Iio 0) = 0 := by
    have h1 : expMeasure μ_f (Set.Iic 0) = 0 := by
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
      change ∫⁻ y in Set.Iic 0, exponentialPDF μ_f y = 0
      rw [lintegral_exponentialPDF_eq_antiDeriv hμf 0]; simp
    exact measure_mono_null Set.Iio_subset_Iic_self h1
  have hae_nn : ∀ᵐ x ∂(sumLaw (expMeasure μ_f) nf), 0 ≤ x := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp
    rw [hset]; exact sumLaw_Iio_zero hIio0_f nf
  have hpt : ∀ᵐ x ∂(sumLaw (expMeasure μ_f) nf),
      sumLaw (expMeasure μ_s) ns (Set.Ioi (u - x))
        ≤ (Set.Ioi u).indicator (1 : ℝ → ℝ≥0∞) x
          + ENNReal.ofReal (Real.exp (μ_s * x) * erlangTail ns μ_s u) :=
    hae_nn.mono fun x hx0 => by
      by_cases hxu : u < x
      · rw [Set.indicator_of_mem hxu]; exact prob_le_one.trans le_self_add
      · rw [Set.indicator_of_notMem hxu, zero_add]
        have hux : 0 ≤ u - x := sub_nonneg.2 (not_lt.1 hxu)
        rw [sumLaw_expMeasure_Ioi hμs ns hux]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [erlangTail, not_lt.2 hux, not_lt.2 hu, ↓reduceIte]
        have hsum : ∑ j ∈ Finset.range ns, (μ_s * (u - x)) ^ j / (j.factorial : ℝ)
            ≤ ∑ j ∈ Finset.range ns, (μ_s * u) ^ j / (j.factorial : ℝ) :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg hμs.le hux) (by nlinarith) j) (Nat.cast_nonneg _)
        calc Real.exp (-μ_s * (u - x))
              * ∑ j ∈ Finset.range ns, (μ_s * (u - x)) ^ j / (j.factorial : ℝ)
            ≤ Real.exp (-μ_s * (u - x))
              * ∑ j ∈ Finset.range ns, (μ_s * u) ^ j / (j.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
          _ = Real.exp (μ_s * x) * (Real.exp (-μ_s * u)
                * ∑ j ∈ Finset.range ns, (μ_s * u) ^ j / (j.factorial : ℝ)) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsub : SubExpLaw (expMeasure μ_f) μ_s (μ_f / (μ_f - μ_s)) :=
    expMeasure_subExp hμf hμs hμlt
  have hmgf : ∫⁻ x, ENNReal.ofReal (Real.exp (μ_s * x)) ∂(sumLaw (expMeasure μ_f) nf)
      ≤ ENNReal.ofReal ((μ_f / (μ_f - μ_s)) ^ nf) := sumLaw_lintegral_exp_le hsub nf
  have hmul_int : ∫⁻ x, ENNReal.ofReal (Real.exp (μ_s * x) * erlangTail ns μ_s u)
        ∂(sumLaw (expMeasure μ_f) nf)
      ≤ ENNReal.ofReal ((μ_f / (μ_f - μ_s)) ^ nf * erlangTail ns μ_s u) := by
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_mul_const _ (by fun_prop),
      ENNReal.ofReal_mul (pow_nonneg (div_nonneg hμf.le (sub_nonneg.2 hμlt.le)) nf)]
    exact mul_le_mul_left hmgf _
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left (f := (Set.Ioi u).indicator (1 : ℝ → ℝ≥0∞))
      ((measurable_const : Measurable (1 : ℝ → ℝ≥0∞)).indicator measurableSet_Ioi),
    lintegral_indicator_one measurableSet_Ioi, sumLaw_expMeasure_Ioi hμf nf hu,
    ENNReal.ofReal_add (erlangTail_nonneg hμf.le)
      (mul_nonneg (pow_nonneg (div_nonneg hμf.le (sub_nonneg.2 hμlt.le)) nf)
        (erlangTail_nonneg hμs.le))]
  exact add_le_add le_rfl hmul_int

/-- Exact `pauseLaw` Poisson-Erlang tail for `sumLaw (expMeasure μ)` with optional per-jump
padding `pad ≥ 0` (bounding `X + pad * N > x` on `N` jumps via `erlangTail k μ (x - k * pad)`). -/
def poisErlangTail (M μ pad x : ℝ) (kmax : ℕ) : ℝ :=
  min 1 ((∑ k ∈ Finset.Ico 1 (kmax + 1),
      (Real.exp (-M) * M ^ k / (k.factorial : ℝ)) * erlangTail k μ (x - (k : ℝ) * pad))
    + (1 - ∑ k ∈ Finset.range (kmax + 1), Real.exp (-M) * M ^ k / (k.factorial : ℝ)))

theorem poisErlangTail_nonneg {M μ pad x : ℝ} (hM : 0 ≤ M) (hμ : 0 ≤ μ) (kmax : ℕ) :
    0 ≤ poisErlangTail M μ pad x kmax := by
  unfold poisErlangTail
  refine le_min zero_le_one (add_nonneg (Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (erlangTail_nonneg hμ)) ?_)
  have hsum : ∑ k ∈ Finset.range (kmax + 1), Real.exp (-M) * M ^ k / (k.factorial : ℝ)
      = Real.exp (-M) * ∑ k ∈ Finset.range (kmax + 1), M ^ k / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have hle : Real.exp (-M) * ∑ k ∈ Finset.range (kmax + 1), M ^ k / (k.factorial : ℝ) ≤ 1 := by
    calc Real.exp (-M) * ∑ k ∈ Finset.range (kmax + 1), M ^ k / (k.factorial : ℝ)
        ≤ Real.exp (-M) * Real.exp M :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hM _) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  linarith

theorem ennreal_tsum_split (f : ℕ → ℝ≥0∞) :
    ∀ k : ℕ, ∑' n : ℕ, f n = (∑ i ∈ Finset.range k, f i) + ∑' i : ℕ, f (i + k)
  | 0 => by simp
  | k + 1 => by
    rw [ennreal_tsum_split f k, tsum_eq_zero_add' CompleteLattice.summable, Finset.sum_range_succ,
      add_assoc, zero_add]
    exact congrArg ((∑ i ∈ Finset.range k, f i) + ·)
      (congrArg (f k + ·) (tsum_congr fun i => congrArg f (Nat.add_right_comm i 1 k)))

/-- For `S ~ pauseLaw c (expMeasure μ)` (`c : ℝ≥0`, `μ > 0`), `P(S > x) ≤ poisErlangTail c μ 0 x kmax`
for all `x ≥ 0` and any truncation `kmax : ℕ`. -/
theorem pauseLaw_expMeasure_Ioi_le {c : ℝ≥0} {μ x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) (kmax : ℕ) :
    pauseLaw c (expMeasure μ) (Set.Ioi x)
      ≤ ENNReal.ofReal (poisErlangTail (c : ℝ) μ 0 x kmax) := by
  have := isProbabilityMeasure_expMeasure hμ
  have : IsProbabilityMeasure (pauseLaw c (expMeasure μ)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c (expMeasure μ)⟩
  unfold poisErlangTail
  rcases le_total 1 ((∑ k ∈ Finset.Ico 1 (kmax + 1),
      (Real.exp (-(c : ℝ)) * (c : ℝ) ^ k / (k.factorial : ℝ))
        * erlangTail k μ (x - (k : ℝ) * 0))
    + (1 - ∑ k ∈ Finset.range (kmax + 1),
        Real.exp (-(c : ℝ)) * (c : ℝ) ^ k / (k.factorial : ℝ))) with hge | hle
  · rw [min_eq_left hge, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hle]
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Ioi]
  let pw : ℕ → ℝ := fun n => Real.exp (-(c : ℝ)) * (c : ℝ) ^ n / (n.factorial : ℝ)
  have hpw_nn : ∀ n, 0 ≤ pw n := fun n => by dsimp only [pw]; positivity
  have hS_le : ∑ k ∈ Finset.range (kmax + 1), pw k ≤ 1 := by
    have heq : ∑ k ∈ Finset.range (kmax + 1), pw k
        = Real.exp (-(c : ℝ)) * ∑ k ∈ Finset.range (kmax + 1), (c : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [pw]; ring
    rw [heq]
    calc Real.exp (-(c : ℝ)) * ∑ k ∈ Finset.range (kmax + 1), (c : ℝ) ^ k / (k.factorial : ℝ)
        ≤ Real.exp (-(c : ℝ)) * Real.exp (c : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg c.coe_nonneg _)
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hterm : ∀ n : ℕ, (poissonMeasure c {n} • sumLaw (expMeasure μ) n) (Set.Ioi x)
      = ENNReal.ofReal (pw n * erlangTail n μ x) := fun n => by
    rw [smul_apply, smul_eq_mul, poissonMeasure_singleton, sumLaw_expMeasure_Ioi hμ n hx,
      ← ENNReal.ofReal_mul (hpw_nn n)]
  simp_rw [hterm]
  rw [ennreal_tsum_split (fun n => ENNReal.ofReal (pw n * erlangTail n μ x)) (kmax + 1)]
  have h0 : pw 0 * erlangTail 0 μ x = 0 := by rw [erlangTail_zero_of_nonneg μ hx, mul_zero]
  have hhead : ∑ i ∈ Finset.range (kmax + 1), ENNReal.ofReal (pw i * erlangTail i μ x)
      = ENNReal.ofReal (∑ k ∈ Finset.Ico 1 (kmax + 1), pw k * erlangTail k μ (x - (k : ℝ) * 0)) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos kmax), h0, ENNReal.ofReal_zero, zero_add]
    simp_rw [mul_zero, sub_zero]
    exact (ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (hpw_nn k) (erlangTail_nonneg hμ.le)).symm
  have htail : ∑' i : ℕ, ENNReal.ofReal (pw (i + (kmax + 1)) * erlangTail (i + (kmax + 1)) μ x)
      ≤ ENNReal.ofReal (1 - ∑ k ∈ Finset.range (kmax + 1), pw k) := by
    have hle_p : ∀ i : ℕ,
        ENNReal.ofReal (pw (i + (kmax + 1)) * erlangTail (i + (kmax + 1)) μ x)
          ≤ ENNReal.ofReal (pw (i + (kmax + 1))) := fun i =>
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hpw_nn _) (erlangTail_le_one hμ.le))
    refine (tsum_le_tsum hle_p).trans ?_
    have hsum1 : ∑' n : ℕ, ENNReal.ofReal (pw n) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hpw_nn (hasSum_one_poissonMeasure c).summable,
        (hasSum_one_poissonMeasure c).tsum_eq, ENNReal.ofReal_one]
    have hsplit1 : (∑ i ∈ Finset.range (kmax + 1), ENNReal.ofReal (pw i))
        + ∑' i : ℕ, ENNReal.ofReal (pw (i + (kmax + 1))) = 1 :=
      (ennreal_tsum_split (fun n => ENNReal.ofReal (pw n)) (kmax + 1)).symm.trans hsum1
    have hfin : ∑ i ∈ Finset.range (kmax + 1), ENNReal.ofReal (pw i)
        = ENNReal.ofReal (∑ k ∈ Finset.range (kmax + 1), pw k) :=
      (ENNReal.ofReal_sum_of_nonneg fun k _ => hpw_nn k).symm
    rw [hfin] at hsplit1
    have hsub_eq : ∑' i : ℕ, ENNReal.ofReal (pw (i + (kmax + 1)))
        = ENNReal.ofReal (1 - ∑ k ∈ Finset.range (kmax + 1), pw k) := by
      rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun k _ => hpw_nn k), ENNReal.ofReal_one]
      rw [add_comm] at hsplit1
      exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsplit1
    exact le_of_eq hsub_eq
  rw [hhead, ENNReal.ofReal_add (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hpw_nn k) (erlangTail_nonneg hμ.le)) (sub_nonneg.2 hS_le)]
  exact add_le_add le_rfl htail

/-- **Exact two-phase `pauseLaw` splitting (`pauseLaw_twoPhase_eq_conv`):**
for `w ∈ [0, 1]` and probability measures `F₁, F₂`:
`pauseLaw c (ofReal w • F₁ + ofReal (1 - w) • F₂) = pauseLaw (c₁) F₁ ∗ pauseLaw (c₂) F₂`
with `c₁ = toNNReal (w * c)` and `c₂ = toNNReal ((1 - w) * c)`!
Proved cleanly via characteristic functions (`charFun_pauseLaw`). -/
theorem pauseLaw_twoPhase_eq_conv (c : ℝ≥0) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (F₁ F₂ : Measure ℝ) [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] :
    pauseLaw c (ENNReal.ofReal w • F₁ + ENNReal.ofReal (1 - w) • F₂)
      = pauseLaw (Real.toNNReal (w * (c : ℝ))) F₁
          ∗ pauseLaw (Real.toNNReal ((1 - w) * (c : ℝ))) F₂ := by
  let F : Measure ℝ := ENNReal.ofReal w • F₁ + ENNReal.ofReal (1 - w) • F₂
  have : IsProbabilityMeasure F := ⟨by
    simp only [F, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hw0 (sub_nonneg.2 hw1), add_sub_cancel, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure (pauseLaw c F) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c F⟩
  have : IsProbabilityMeasure (pauseLaw (Real.toNNReal (w * (c : ℝ))) F₁) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ F₁⟩
  have : IsProbabilityMeasure (pauseLaw (Real.toNNReal ((1 - w) * (c : ℝ))) F₂) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ F₂⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [Unisono.Spec.GenerativeWorld.charFun_pauseLaw c F t, charFun_conv,
    Unisono.Spec.GenerativeWorld.charFun_pauseLaw _ F₁ t,
    Unisono.Spec.GenerativeWorld.charFun_pauseLaw _ F₂ t, ← Complex.exp_add]
  congr 1
  have hcf : charFun F t = (w : ℂ) * charFun F₁ t + ((1 - w : ℝ) : ℂ) * charFun F₂ t := by
    simp only [charFun_apply_real, F]
    rw [integral_add_measure
      ((Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        simp [Complex.norm_exp])).smul_measure ENNReal.ofReal_ne_top)
      ((Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        simp [Complex.norm_exp])).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal (sub_nonneg.2 hw1)]
    simp only [Complex.real_smul]
  rw [hcf, Real.coe_toNNReal _ (mul_nonneg hw0 c.coe_nonneg),
    Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 hw1) c.coe_nonneg)]
  push_cast; ring

theorem poisErlangTail_le_one {M μ pad x : ℝ} (kmax : ℕ) :
    poisErlangTail M μ pad x kmax ≤ 1 :=
  min_le_left _ _

theorem poisErlangTail_antitone {M μ pad : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ) (kmax : ℕ) :
    Antitone (fun x => poisErlangTail M μ pad x kmax) := by
  intro x y hxy
  unfold poisErlangTail
  refine min_le_min le_rfl (add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl)
  exact mul_le_mul_of_nonneg_left (erlangTail_antitone hμ (by linarith)) (by positivity)

theorem pauseLaw_expMeasure_Ioi_zero {c : ℝ≥0} {μ : ℝ} (hμ : 0 < μ) :
    pauseLaw c (expMeasure μ) (Set.Ioi 0) = ENNReal.ofReal (1 - Real.exp (-(c : ℝ))) := by
  have := isProbabilityMeasure_expMeasure hμ
  have : IsProbabilityMeasure (pauseLaw c (expMeasure μ)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c (expMeasure μ)⟩
  have hIic0 : expMeasure μ (Set.Iic 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ y in Set.Iic 0, exponentialPDF μ y = 0
    rw [lintegral_exponentialPDF_eq_antiDeriv hμ 0]; simp
  have hcompl : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic]
  have hzero : pauseLaw c (expMeasure μ) (Set.Iic 0) = ENNReal.ofReal (Real.exp (-(c : ℝ))) := by
    unfold pauseLaw
    rw [Measure.sum_apply _ measurableSet_Iic, tsum_eq_single 0]
    · simp [smul_apply, smul_eq_mul, poissonMeasure_singleton, sumLaw,
        Measure.dirac_apply' _ measurableSet_Iic]
    · intro n hn
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have := isProb_sumLaw (F := expMeasure μ) m
      have hsub_eq : sumLaw (expMeasure μ) (m + 1) (Set.Iic 0) = 0 := by
        have h1 : sumLaw (expMeasure μ) (m + 1) (Set.Ioi 0) = 1 := by
          rw [sumLaw_expMeasure_Ioi hμ (m + 1) le_rfl]
          simp [erlangTail, Finset.sum_range_succ']
        have h2 : Set.Iic (0 : ℝ) = (Set.Ioi 0)ᶜ := by ext x; simp
        rw [h2, prob_compl_eq_one_sub measurableSet_Ioi, h1, tsub_self]
      simp [smul_apply, smul_eq_mul, hsub_eq]
  rw [hzero, ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]

theorem sumLaw_expMeasure_Ioi_all {μ : ℝ} (hμ : 0 < μ) (k : ℕ) (x : ℝ) :
    sumLaw (expMeasure μ) k (Set.Ioi x) = ENNReal.ofReal (erlangTail k μ x) := by
  rcases le_or_gt 0 x with hx | hx
  · exact sumLaw_expMeasure_Ioi hμ k hx
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hmem : (0 : ℝ) ∈ Set.Ioi x := hx
      simp [sumLaw, Measure.dirac_apply' _ measurableSet_Ioi, hmem, erlangTail, hx]
    · have := isProbabilityMeasure_expMeasure hμ
      have := isProb_sumLaw (F := expMeasure μ) k
      have hIio0 : expMeasure μ (Set.Iio 0) = 0 := by
        have h1 : expMeasure μ (Set.Iic 0) = 0 := by
          rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
          change ∫⁻ y in Set.Iic 0, exponentialPDF μ y = 0
          rw [lintegral_exponentialPDF_eq_antiDeriv hμ 0]; simp
        exact measure_mono_null Set.Iio_subset_Iic_self h1
      have hcompl : sumLaw (expMeasure μ) k (Set.Ici 0) = 1 := by
        rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio,
          sumLaw_Iio_zero hIio0 k, tsub_zero]
      have h1 : sumLaw (expMeasure μ) k (Set.Ioi x) = 1 :=
        le_antisymm prob_le_one (hcompl ▸ measure_mono fun z hz => hx.trans_le hz)
      rw [h1, erlangTail, ite_eq_left hx, ENNReal.ofReal_one]

/-- Stochastic dominance on upper tails (`Ioi x`) is preserved by convolution of probability
measures on `ℝ`. -/
private theorem conv_Ioi_mono {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ : ∀ x : ℝ, μ₁ (Set.Ioi x) ≤ μ₂ (Set.Ioi x))
    (hν : ∀ x : ℝ, ν₁ (Set.Ioi x) ≤ ν₂ (Set.Ioi x)) (x : ℝ) :
    (μ₁ ∗ ν₁) (Set.Ioi x) ≤ (μ₂ ∗ ν₂) (Set.Ioi x) := by
  have h1 : (μ₁ ∗ ν₁) (Set.Ioi x) ≤ (μ₁ ∗ ν₂) (Set.Ioi x) := by
    rw [conv_Ioi_eq_lintegral, conv_Ioi_eq_lintegral]
    exact lintegral_mono fun a => hν (x - a)
  have h2 : (μ₁ ∗ ν₂) (Set.Ioi x) ≤ (μ₂ ∗ ν₂) (Set.Ioi x) := by
    rw [Measure.conv_comm μ₁ ν₂, Measure.conv_comm μ₂ ν₂, conv_Ioi_eq_lintegral, conv_Ioi_eq_lintegral]
    exact lintegral_mono fun a => hμ (x - a)
  exact h1.trans h2

/-- Shifted exponential law `expMeasure μ ∗ dirac pad`. -/
private def padExpMeasure (μ pad : ℝ) : Measure ℝ :=
  expMeasure μ ∗ Measure.dirac pad

private theorem sumLaw_padExpMeasure (μ pad : ℝ) (hμ : 0 < μ) :
    ∀ n : ℕ, sumLaw (padExpMeasure μ pad) n = sumLaw (expMeasure μ) n ∗ Measure.dirac ((n : ℝ) * pad)
  | 0 => by simp [sumLaw]
  | n + 1 => by
    have := isProbabilityMeasure_expMeasure hμ
    have := isProb_sumLaw (F := expMeasure μ) n
    change sumLaw (padExpMeasure μ pad) n ∗ padExpMeasure μ pad
      = (sumLaw (expMeasure μ) n ∗ expMeasure μ) ∗ Measure.dirac (((n + 1 : ℕ) : ℝ) * pad)
    rw [sumLaw_padExpMeasure μ pad hμ n]
    unfold padExpMeasure
    have hd : Measure.dirac ((n : ℝ) * pad) ∗ Measure.dirac pad
        = Measure.dirac (((n + 1 : ℕ) : ℝ) * pad) := by
      rw [Measure.dirac_conv_dirac]; congr 1; push_cast; ring
    calc (sumLaw (expMeasure μ) n ∗ Measure.dirac ((n : ℝ) * pad)) ∗ (expMeasure μ ∗ Measure.dirac pad)
        = sumLaw (expMeasure μ) n ∗ (Measure.dirac ((n : ℝ) * pad) ∗ (expMeasure μ ∗ Measure.dirac pad)) :=
          Measure.conv_assoc _ _ _
      _ = sumLaw (expMeasure μ) n ∗ ((Measure.dirac ((n : ℝ) * pad) ∗ expMeasure μ) ∗ Measure.dirac pad) := by
          rw [Measure.conv_assoc]
      _ = sumLaw (expMeasure μ) n ∗ ((expMeasure μ ∗ Measure.dirac ((n : ℝ) * pad)) ∗ Measure.dirac pad) := by
          rw [Measure.conv_comm (Measure.dirac ((n : ℝ) * pad)) (expMeasure μ)]
      _ = sumLaw (expMeasure μ) n ∗ (expMeasure μ ∗ (Measure.dirac ((n : ℝ) * pad) ∗ Measure.dirac pad)) := by
          rw [Measure.conv_assoc]
      _ = (sumLaw (expMeasure μ) n ∗ expMeasure μ) ∗ Measure.dirac (((n + 1 : ℕ) : ℝ) * pad) := by
          rw [hd, ← Measure.conv_assoc]

private theorem conv_dirac_Ioi (ν : Measure ℝ) [IsProbabilityMeasure ν] (a u : ℝ) :
    (ν ∗ Measure.dirac a) (Set.Ioi u) = ν (Set.Ioi (u - a)) := by
  rw [Measure.conv_comm, conv_Ioi_eq_lintegral]
  have hm : Measurable (fun b : ℝ => ν (Set.Ioi (u - b))) := by
    have h1 : (fun b : ℝ => ν (Set.Ioi (u - b)))
        = fun b => ∫⁻ y, (Set.Ioi (u - b)).indicator (1 : ℝ → ℝ≥0∞) y ∂ν := by
      funext b; rw [lintegral_indicator_one measurableSet_Ioi]
    rw [h1]
    have h2 : Measurable (Function.uncurry fun b y : ℝ =>
        (Set.Ioi (u - b)).indicator (1 : ℝ → ℝ≥0∞) y) := by
      have hset : MeasurableSet {p : ℝ × ℝ | u - p.1 < p.2} :=
        measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd
      have heq : (Function.uncurry fun b y : ℝ => (Set.Ioi (u - b)).indicator (1 : ℝ → ℝ≥0∞) y)
          = {p : ℝ × ℝ | u - p.1 < p.2}.indicator 1 := by
        ext ⟨b, y⟩; by_cases h : u - b < y <;> simp [Set.indicator, h]
      rw [heq]; exact measurable_const.indicator hset
    exact h2.lintegral_prod_right'
  exact lintegral_dirac' a hm

theorem pauseLaw_add_eq_conv (c₁ c₂ : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F] :
    pauseLaw (c₁ + c₂) F = pauseLaw c₁ F ∗ pauseLaw c₂ F := by
  have : IsProbabilityMeasure (pauseLaw (c₁ + c₂) F) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ F⟩
  have : IsProbabilityMeasure (pauseLaw c₁ F) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ F⟩
  have : IsProbabilityMeasure (pauseLaw c₂ F) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ F⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [Unisono.Spec.GenerativeWorld.charFun_pauseLaw, charFun_conv,
    Unisono.Spec.GenerativeWorld.charFun_pauseLaw, Unisono.Spec.GenerativeWorld.charFun_pauseLaw,
    ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Exact `K`-fold padded compound-Poisson tail (`pauseLaw_padded_sum_Ioi_le`):**
if `Y : Fin K → Ω → ℝ` are mutually independent with `Y i ~ pauseLaw (c i) (expMeasure μ)` and
`Z i ω := if 0 < Y i ω then Y i ω + pad else 0` (`pad ≥ 0`), then for every `x ≥ 0` and `kmax : ℕ`:
`P {ω | x < ∑ i, Z i ω} ≤ ofReal (poisErlangTail (∑ i, (c i : ℝ)) μ pad x kmax)`! -/
theorem pauseLaw_padded_sum_Ioi_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {c : Fin K → ℝ≥0} {μ pad : ℝ} (hμ : 0 < μ) (hpad : 0 ≤ pad)
    {Y : Fin K → Ω → ℝ} (hYm : ∀ i, Measurable (Y i))
    (hYind : iIndepFun Y P)
    (hYlaw : ∀ i, Measure.map (Y i) P = pauseLaw (c i) (expMeasure μ))
    {x : ℝ} (hx : 0 ≤ x) (kmax : ℕ) :
    P {ω | x < ∑ i : Fin K, if 0 < Y i ω then Y i ω + pad else 0}
      ≤ ENNReal.ofReal (poisErlangTail (∑ i : Fin K, (c i : ℝ)) μ pad x kmax) := by
  have := isProbabilityMeasure_expMeasure hμ
  have hpe_prob : IsProbabilityMeasure (padExpMeasure μ pad) := by
    unfold padExpMeasure; infer_instance
  let fpad : ℝ → ℝ := fun y => if 0 < y then y + pad else 0
  have hfpad_m : Measurable fpad :=
    Measurable.ite measurableSet_Ioi (measurable_id.add measurable_const) measurable_const
  have h1step_dom : ∀ (ci : ℝ≥0) (u : ℝ),
      Measure.map fpad (pauseLaw ci (expMeasure μ)) (Set.Ioi u)
        ≤ pauseLaw ci (padExpMeasure μ pad) (Set.Ioi u) := fun ci u => by
    have : IsProbabilityMeasure (pauseLaw ci (expMeasure μ)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ ci (expMeasure μ)⟩
    have : IsProbabilityMeasure (pauseLaw ci (padExpMeasure μ pad)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ ci (padExpMeasure μ pad)⟩
    rw [Measure.map_apply hfpad_m measurableSet_Ioi]
    unfold pauseLaw
    rw [Measure.sum_apply _ (hfpad_m measurableSet_Ioi), Measure.sum_apply _ measurableSet_Ioi]
    refine tsum_le_tsum fun n => ?_
    simp only [smul_apply, smul_eq_mul]
    refine mul_le_mul_right ?_ _
    have := isProb_sumLaw (F := expMeasure μ) n
    rw [sumLaw_padExpMeasure μ pad hμ n, conv_dirac_Ioi]
    cases n with
    | zero =>
      simp only [sumLaw, Nat.cast_zero, zero_mul, sub_zero,
        Measure.dirac_apply' _ (hfpad_m measurableSet_Ioi), Measure.dirac_apply' _ measurableSet_Ioi]
      by_cases hu : u < 0 <;> simp [Set.indicator, fpad, hu]
    | succ m =>
      have hIic0 : sumLaw (expMeasure μ) (m + 1) (Set.Iic 0) = 0 := by
        have h1 : sumLaw (expMeasure μ) (m + 1) (Set.Ioi 0) = 1 := by
          rw [sumLaw_expMeasure_Ioi hμ (m + 1) le_rfl]; simp [erlangTail, Finset.sum_range_succ']
        rw [show Set.Iic (0 : ℝ) = (Set.Ioi 0)ᶜ from by ext z; simp,
          prob_compl_eq_one_sub measurableSet_Ioi, h1, tsub_self]
      have hae : ∀ᵐ y ∂(sumLaw (expMeasure μ) (m + 1)),
          y ∈ fpad ⁻¹' Set.Ioi u → y ∈ Set.Ioi (u - ((m + 1 : ℕ) : ℝ) * pad) := by
        have hpos : ∀ᵐ y ∂(sumLaw (expMeasure μ) (m + 1)), 0 < y := by
          rw [ae_iff]
          have hset : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext y; simp
          rw [hset]; exact hIic0
        refine hpos.mono fun y hy hmem => ?_
        simp only [Set.mem_preimage, Set.mem_Ioi, fpad, ite_eq_left hy] at hmem
        simp only [Set.mem_Ioi]
        have hmp : pad ≤ ((m + 1 : ℕ) : ℝ) * pad := by
          have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
        linarith
      exact measure_mono_ae hae
  have hZind : iIndepFun (fun i ω => fpad (Y i ω)) P := hYind.comp (fun _ => fpad) (fun _ => hfpad_m)
  have hZm : ∀ i, Measurable (fun ω => fpad (Y i ω)) := fun i => hfpad_m.comp (hYm i)
  have hsum_dom : ∀ (s : Finset (Fin K)) (u : ℝ),
      Measure.map (fun ω => ∑ i ∈ s, fpad (Y i ω)) P (Set.Ioi u)
        ≤ pauseLaw (∑ i ∈ s, c i) (padExpMeasure μ pad) (Set.Ioi u) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u
      simp only [Finset.sum_empty, Measure.map_const, measure_univ, one_smul, pauseLaw]
      rw [Measure.sum_apply _ measurableSet_Ioi, tsum_eq_single 0]
      · simp [poissonMeasure_singleton, sumLaw]
      · intro n hn; simp [poissonMeasure_singleton, zero_pow hn]
    | @insert a s ha ih =>
      intro u
      have hms : Measurable (fun ω => ∑ i ∈ s, fpad (Y i ω)) :=
        Finset.measurable_sum s fun i _ => hZm i
      have hind_as : IndepFun (fun ω => fpad (Y a ω)) (fun ω => ∑ i ∈ s, fpad (Y i ω)) P := by
        have hdisj : Disjoint ({a} : Finset (Fin K)) s := Finset.disjoint_singleton_left.2 ha
        have h1 := hZind.indepFun_finset ({a} : Finset (Fin K)) s hdisj hZm
        have hm1 : Measurable (fun g : ({a} : Finset (Fin K)) → ℝ =>
            g ⟨a, Finset.mem_singleton_self a⟩) :=
          measurable_pi_apply (a := (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset (Fin K))))
        have hm2 : Measurable (fun g : s → ℝ => ∑ i : s, g i) :=
          Finset.measurable_sum _ fun i _ => measurable_pi_apply (a := i)
        have hcomp := h1.comp hm1 hm2
        have heq1 : (fun ω => fpad (Y a ω))
            = (fun g : ({a} : Finset (Fin K)) → ℝ => g ⟨a, Finset.mem_singleton_self a⟩)
              ∘ fun ω (i : ({a} : Finset (Fin K))) => fpad (Y i.1 ω) := rfl
        have heq2 : (fun ω => ∑ i ∈ s, fpad (Y i ω))
            = (fun g : s → ℝ => ∑ i : s, g i)
              ∘ fun ω (i : s) => fpad (Y i.1 ω) :=
          funext fun ω => (Finset.sum_attach s (fun i => fpad (Y i ω))).symm
        rw [heq1, heq2]; exact hcomp
      have hmap_add : Measure.map (fun ω => ∑ i ∈ insert a s, fpad (Y i ω)) P
          = Measure.map (fun ω => fpad (Y a ω)) P
            ∗ Measure.map (fun ω => ∑ i ∈ s, fpad (Y i ω)) P := by
        have heq : (fun ω => ∑ i ∈ insert a s, fpad (Y i ω))
            = (fun ω => fpad (Y a ω)) + (fun ω => ∑ i ∈ s, fpad (Y i ω)) := by
          funext ω; exact Finset.sum_insert ha
        have hconv := hind_as.map_add_eq_map_conv_map (hZm a) hms
        rw [heq]; exact hconv
      have hmap_a : Measure.map (fun ω => fpad (Y a ω)) P
          = Measure.map fpad (pauseLaw (c a) (expMeasure μ)) := by
        rw [← hYlaw a, Measure.map_map hfpad_m (hYm a)]; rfl
      have : IsProbabilityMeasure (Measure.map (fun ω => fpad (Y a ω)) P) :=
        ⟨by rw [Measure.map_apply (hZm a) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (Measure.map (fun ω => ∑ i ∈ s, fpad (Y i ω)) P) :=
        ⟨by rw [Measure.map_apply hms MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (pauseLaw (c a) (padExpMeasure μ pad)) :=
        ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
      have : IsProbabilityMeasure (pauseLaw (∑ i ∈ s, c i) (padExpMeasure μ pad)) :=
        ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
      rw [hmap_add, Finset.sum_insert ha, pauseLaw_add_eq_conv]
      refine conv_Ioi_mono (fun v => ?_) ih u
      rw [hmap_a]; exact h1step_dom (c a) v
  have hm_all : Measurable (fun ω => ∑ i : Fin K, fpad (Y i ω)) :=
    Finset.measurable_sum _ fun i _ => hZm i
  have hstep1 : P {ω | x < ∑ i : Fin K, fpad (Y i ω)}
      ≤ pauseLaw (∑ i : Fin K, c i) (padExpMeasure μ pad) (Set.Ioi x) := by
    have hmap := Measure.map_apply hm_all (measurableSet_Ioi (a := x)) (μ := P)
    change P ((fun ω => ∑ i : Fin K, fpad (Y i ω)) ⁻¹' Set.Ioi x) ≤ _
    rw [← hmap]; exact hsum_dom Finset.univ x
  refine hstep1.trans ?_
  set C : ℝ≥0 := ∑ i : Fin K, c i
  have hC_coe : (C : ℝ) = ∑ i : Fin K, (c i : ℝ) := by simp [C]
  rw [← hC_coe]
  have : IsProbabilityMeasure (pauseLaw C (padExpMeasure μ pad)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ C (padExpMeasure μ pad)⟩
  unfold poisErlangTail
  let pw : ℕ → ℝ := fun n => Real.exp (-(C : ℝ)) * (C : ℝ) ^ n / (n.factorial : ℝ)
  have hpw_nn : ∀ n, 0 ≤ pw n := fun n => by dsimp only [pw]; positivity
  rcases le_total 1 ((∑ k ∈ Finset.Ico 1 (kmax + 1), pw k * erlangTail k μ (x - (k : ℝ) * pad))
      + (1 - ∑ k ∈ Finset.range (kmax + 1), pw k)) with hge | hle
  · rw [min_eq_left hge, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hle]
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Ioi]
  have hterm : ∀ n : ℕ, (poissonMeasure C {n} • sumLaw (padExpMeasure μ pad) n) (Set.Ioi x)
      = ENNReal.ofReal (pw n * erlangTail n μ (x - (n : ℝ) * pad)) := fun n => by
    have := isProb_sumLaw (F := expMeasure μ) n
    rw [smul_apply, smul_eq_mul, poissonMeasure_singleton, sumLaw_padExpMeasure μ pad hμ n,
      conv_dirac_Ioi, sumLaw_expMeasure_Ioi_all hμ n, ← ENNReal.ofReal_mul (hpw_nn n)]
  simp_rw [hterm]
  rw [ennreal_tsum_split (fun n => ENNReal.ofReal (pw n * erlangTail n μ (x - (n : ℝ) * pad)))
    (kmax + 1)]
  have h0 : pw 0 * erlangTail 0 μ (x - ((0 : ℕ) : ℝ) * pad) = 0 := by
    simp [erlangTail_zero_of_nonneg μ hx]
  have hhead : ∑ i ∈ Finset.range (kmax + 1), ENNReal.ofReal (pw i * erlangTail i μ (x - (i : ℝ) * pad))
      = ENNReal.ofReal (∑ k ∈ Finset.Ico 1 (kmax + 1), pw k * erlangTail k μ (x - (k : ℝ) * pad)) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos kmax), h0, ENNReal.ofReal_zero, zero_add]
    exact (ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (hpw_nn k) (erlangTail_nonneg hμ.le)).symm
  have hS_le : ∑ k ∈ Finset.range (kmax + 1), pw k ≤ 1 := by
    have heq : ∑ k ∈ Finset.range (kmax + 1), pw k
        = Real.exp (-(C : ℝ)) * ∑ k ∈ Finset.range (kmax + 1), (C : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [pw]; ring
    rw [heq]
    calc Real.exp (-(C : ℝ)) * ∑ k ∈ Finset.range (kmax + 1), (C : ℝ) ^ k / (k.factorial : ℝ)
        ≤ Real.exp (-(C : ℝ)) * Real.exp (C : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg C.coe_nonneg _) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have htail : ∑' i : ℕ, ENNReal.ofReal (pw (i + (kmax + 1))
        * erlangTail (i + (kmax + 1)) μ (x - ((i + (kmax + 1) : ℕ) : ℝ) * pad))
      ≤ ENNReal.ofReal (1 - ∑ k ∈ Finset.range (kmax + 1), pw k) := by
    refine (tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (hpw_nn _) (erlangTail_le_one hμ.le))).trans ?_
    have hsum1 : ∑' n : ℕ, ENNReal.ofReal (pw n) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hpw_nn (hasSum_one_poissonMeasure C).summable,
        (hasSum_one_poissonMeasure C).tsum_eq, ENNReal.ofReal_one]
    have hsplit1 : ENNReal.ofReal (∑ k ∈ Finset.range (kmax + 1), pw k)
        + ∑' i : ℕ, ENNReal.ofReal (pw (i + (kmax + 1))) = 1 := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hpw_nn k]
      exact (ennreal_tsum_split (fun n => ENNReal.ofReal (pw n)) (kmax + 1)).symm.trans hsum1
    rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun k _ => hpw_nn k), ENNReal.ofReal_one]
    rw [add_comm] at hsplit1
    exact le_of_eq (ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsplit1)
  rw [hhead, ENNReal.ofReal_add (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hpw_nn k) (erlangTail_nonneg hμ.le)) (sub_nonneg.2 hS_le)]
  exact add_le_add le_rfl htail

end ErlangAndPauseLaw

/-! ## Section 2 — Exact 1D Discrete Abel Grid Convolution & Subset Convolution -/

section AbelAndSubsetConv

/-- Restricted 1D discrete Abel grid convolution for `P (E ∩ {k * h < X + Y})` when `P E ≤ pE`,
`P (E ∩ {j * h < X}) ≤ A j`, `P {j * h < Y} ≤ B j`, with `(E, X)` independent of `Y`.
Setting `pE = 1` and `E = Set.univ` recovers standard convolution `abelGridConv`. -/
def abelGridConvRestr (pE : ℝ) (A B : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then min pE (A 0 + pE * B 0)
  else min pE (pE * B k + (1 - B 0) * A k
    + ∑ j ∈ Finset.range k, max 0 (B j - B (j + 1)) * A (k - 1 - j))

/-- Standard 1D discrete Abel grid convolution (`pE = 1`). -/
def abelGridConv (A B : ℕ → ℝ) (k : ℕ) : ℝ :=
  abelGridConvRestr 1 A B k

theorem abelGridConvRestr_nonneg {pE : ℝ} {A B : ℕ → ℝ} {N k : ℕ} (hk : k ≤ N)
    (hpE : 0 ≤ pE) (hA : ∀ j ≤ N, 0 ≤ A j) (hB0 : 0 ≤ B 0) (hB1 : B 0 ≤ 1) (hBk : 0 ≤ B k) :
    0 ≤ abelGridConvRestr pE A B k := by
  unfold abelGridConvRestr
  split_ifs with h0
  · exact le_min hpE (add_nonneg (hA 0 (Nat.zero_le N)) (mul_nonneg hpE hB0))
  · refine le_min hpE (add_nonneg (add_nonneg (mul_nonneg hpE hBk)
      (mul_nonneg (sub_nonneg.2 hB1) (hA k hk))) (Finset.sum_nonneg fun j hj => ?_))
    exact mul_nonneg (le_max_left _ _) (hA _ (by have := Finset.mem_range.1 hj; omega))

theorem abelGridConvRestr_le {pE : ℝ} {A B : ℕ → ℝ} (k : ℕ) :
    abelGridConvRestr pE A B k ≤ pE := by
  unfold abelGridConvRestr; split_ifs <;> exact min_le_left _ _

/-- Exact algebraic Abel summation identity for 1D discrete convolution (`k = m + 1`). -/
private theorem abel_conv_sum_eq (pE : ℝ) (A q : ℕ → ℝ) (m : ℕ) :
    pE * q (m + 1) + (1 - q 0) * A (m + 1)
        + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * A (m - j)
      = A (m + 1) + q (m + 1) * (pE - A 0)
        + ∑ j ∈ Finset.range (m + 1), q j * (A (m - j) - A (m + 1 - j)) := by
  have h1 : ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * A (m - j)
      = (∑ j ∈ Finset.range (m + 1), q j * A (m - j))
        - ∑ j ∈ Finset.range (m + 1), q (j + 1) * A (m - j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j ∈ Finset.range (m + 1), q j * (A (m - j) - A (m + 1 - j))
      = (∑ j ∈ Finset.range (m + 1), q j * A (m - j))
        - ∑ j ∈ Finset.range (m + 1), q j * A (m + 1 - j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (∑ j ∈ Finset.range (m + 1), q (j + 1) * A (m - j)) + q 0 * A (m + 1)
      = (∑ j ∈ Finset.range (m + 1), q j * A (m + 1 - j)) + q (m + 1) * A 0 := by
    rw [Finset.sum_range_succ (fun j => q (j + 1) * A (m - j)) m,
      Finset.sum_range_succ' (fun j => q j * A (m + 1 - j)) m]
    have heq : ∑ j ∈ Finset.range m, q (j + 1) * A (m - j)
        = ∑ j ∈ Finset.range m, q (j + 1) * A (m + 1 - (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by congr 2; omega
    simp only [Nat.sub_self, Nat.sub_zero] at *
    linarith
  linarith

/-- Exact algebraic Abel summation identity for non-uniform sub-probability bounds (`N = m + 1`). -/
private theorem subprob_abel_sum_eq (q c : ℕ → ℝ) (m : ℕ) :
    q (m + 1) * c (m + 1) + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)
      = q 0 * c 1 + ∑ j ∈ Finset.range m, q (j + 1) * (c (j + 2) - c (j + 1)) := by
  have h1 : ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)
      = (∑ j ∈ Finset.range (m + 1), q j * c (j + 1))
        - ∑ j ∈ Finset.range (m + 1), q (j + 1) * c (j + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j ∈ Finset.range m, q (j + 1) * (c (j + 2) - c (j + 1))
      = (∑ j ∈ Finset.range m, q (j + 1) * c (j + 2))
        - ∑ j ∈ Finset.range m, q (j + 1) * c (j + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ j ∈ Finset.range (m + 1), q j * c (j + 1)
      = q 0 * c 1 + ∑ j ∈ Finset.range m, q (j + 1) * c (j + 2) := by
    rw [Finset.sum_range_succ' (fun j => q j * c (j + 1)) m]; ring
  have h4 : ∑ j ∈ Finset.range (m + 1), q (j + 1) * c (j + 1)
      = (∑ j ∈ Finset.range m, q (j + 1) * c (j + 1)) + q (m + 1) * c (m + 1) :=
    Finset.sum_range_succ (fun j => q (j + 1) * c (j + 1)) m
  linarith

/-- **Soundness of restricted 1D discrete Abel grid convolution (`abelGridConvRestr_sound`):**
for independent `(E, X)` and `Y` (`X, Y ≥ 0` a.e.), uniform step `h > 0`, and antitone upper
bounds `A j ≥ P (E ∩ {j * h < X})`, `B j ≥ P {j * h < Y}` with `A j ≤ pE`, `P E ≤ pE`:
`P (E ∩ {k * h < X + Y}) ≤ ofReal (abelGridConvRestr pE A B k)` for all `k ≤ N`. -/
theorem abelGridConvRestr_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω}
    {X Y : Ω → ℝ} (hYm : Measurable Y)
    (hXnn : ∀ᵐ ω ∂P, 0 ≤ X ω) (hYnn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hind : ∀ (S₁ S₂ : Set ℝ), MeasurableSet S₁ → MeasurableSet S₂ →
      P ((E ∩ X ⁻¹' S₁) ∩ Y ⁻¹' S₂) = P (E ∩ X ⁻¹' S₁) * P (Y ⁻¹' S₂))
    {h pE : ℝ} (hh : 0 < h) (hpE0 : 0 ≤ pE) (hPE : P E ≤ ENNReal.ofReal pE)
    {N : ℕ} {A B : ℕ → ℝ}
    (hA_nn : ∀ j ≤ N, 0 ≤ A j) (hA_le : ∀ j ≤ N, A j ≤ pE)
    (hA_anti : ∀ i j, i ≤ j → j ≤ N → A j ≤ A i)
    (hB_nn : ∀ j ≤ N, 0 ≤ B j)
    (hX_tail : ∀ j ≤ N, P (E ∩ {ω | (j : ℝ) * h < X ω}) ≤ ENNReal.ofReal (A j))
    (hY_tail : ∀ j ≤ N, P {ω | (j : ℝ) * h < Y ω} ≤ ENNReal.ofReal (B j))
    {k : ℕ} (hk : k ≤ N) :
    P (E ∩ {ω | (k : ℝ) * h < X ω + Y ω}) ≤ ENNReal.ofReal (abelGridConvRestr pE A B k) := by
  have hle_pE : P (E ∩ {ω | (k : ℝ) * h < X ω + Y ω}) ≤ ENNReal.ofReal pE :=
    (measure_mono Set.inter_subset_left).trans hPE
  cases k with
  | zero =>
    unfold abelGridConvRestr; simp only [↓reduceIte]
    rcases le_total pE (A 0 + pE * B 0) with hmin | hmin
    · rw [min_eq_left hmin]; exact hle_pE
    · rw [min_eq_right hmin]
      have hsub : ∀ᵐ ω ∂P, ω ∈ E ∩ {ω | ((0 : ℕ) : ℝ) * h < X ω + Y ω} →
          ω ∈ (E ∩ {ω | ((0 : ℕ) : ℝ) * h < X ω}) ∪ (E ∩ {ω | ((0 : ℕ) : ℝ) * h < Y ω}) :=
        (hXnn.and hYnn).mono fun ω ⟨hX0, hY0⟩ ⟨hE, hgt⟩ => by
          have hgt' : 0 < X ω + Y ω := by simpa using hgt
          by_cases hXpos : 0 < X ω
          · exact Or.inl ⟨hE, by show ((0 : ℕ) : ℝ) * h < X ω; simpa using hXpos⟩
          · exact Or.inr ⟨hE, by show ((0 : ℕ) : ℝ) * h < Y ω; simp only [Nat.cast_zero, zero_mul]; linarith⟩
      have h1 : P (E ∩ {ω | ((0 : ℕ) : ℝ) * h < X ω + Y ω})
          ≤ P (E ∩ {ω | ((0 : ℕ) : ℝ) * h < X ω}) + P (E ∩ {ω | ((0 : ℕ) : ℝ) * h < Y ω}) :=
        (measure_mono_ae hsub).trans (measure_union_le _ _)
      have h2 : P (E ∩ {ω | ((0 : ℕ) : ℝ) * h < Y ω}) ≤ ENNReal.ofReal (pE * B 0) := by
        have heq : E ∩ {ω | ((0 : ℕ) : ℝ) * h < Y ω}
            = (E ∩ X ⁻¹' Set.univ) ∩ Y ⁻¹' Set.Ioi (((0 : ℕ) : ℝ) * h) := by ext ω; simp
        rw [heq, hind _ _ MeasurableSet.univ measurableSet_Ioi, Set.preimage_univ, Set.inter_univ,
          ENNReal.ofReal_mul hpE0]
        exact mul_le_mul' hPE (hY_tail 0 (Nat.zero_le N))
      refine h1.trans ?_
      rw [ENNReal.ofReal_add (hA_nn 0 (Nat.zero_le N)) (mul_nonneg hpE0 (hB_nn 0 (Nat.zero_le N)))]
      exact add_le_add (hX_tail 0 (Nat.zero_le N)) h2
  | succ m =>
    unfold abelGridConvRestr; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set rhs := pE * B (m + 1) + (1 - B 0) * A (m + 1)
      + ∑ j ∈ Finset.range (m + 1), max 0 (B j - B (j + 1)) * A (m - j) with hrhs
    rcases le_total pE rhs with hmin | hmin
    · rw [min_eq_left hmin]; exact hle_pE
    · rw [min_eq_right hmin]
      let q : ℕ → ℝ := fun j => (P {ω | (j : ℝ) * h < Y ω}).toReal
      have hq_nn : ∀ j, 0 ≤ q j := fun _ => ENNReal.toReal_nonneg
      have hq_le1 : ∀ j, q j ≤ 1 := fun j => by
        dsimp only [q]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have hq_le_B : ∀ j ≤ N, q j ≤ B j := fun j hj => by
        dsimp only [q]
        exact ENNReal.toReal_le_of_le_ofReal (hB_nn j hj) (hY_tail j hj)
      have hq_ofReal : ∀ j, ENNReal.ofReal (q j) = P (Y ⁻¹' Set.Ioi ((j : ℝ) * h)) := fun j =>
        ENNReal.ofReal_toReal (measure_ne_top P _)
      have hq_anti : ∀ j : ℕ, q (j + 1) ≤ q j := fun j =>
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω (hω : ((j + 1 : ℕ) : ℝ) * h < Y ω) =>
          lt_trans (by push_cast; linarith) hω)
      have hY_Iic0 : P {ω | Y ω ≤ 0} = ENNReal.ofReal (1 - q 0) := by
        have hcompl : {ω | Y ω ≤ 0} = (Y ⁻¹' Set.Ioi (((0 : ℕ) : ℝ) * h))ᶜ := by
          ext ω; simp [not_lt]
        rw [hcompl, prob_compl_eq_one_sub (hYm measurableSet_Ioi), ← hq_ofReal 0,
          ENNReal.ofReal_sub 1 (hq_nn 0), ENNReal.ofReal_one]
      have hY_slice : ∀ j : ℕ,
          P (Y ⁻¹' Set.Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h))
            = ENNReal.ofReal (q j - q (j + 1)) := fun j => by
        have hsub : Y ⁻¹' Set.Ioi (((j + 1 : ℕ) : ℝ) * h) ⊆ Y ⁻¹' Set.Ioi ((j : ℝ) * h) :=
          fun ω hω => lt_trans (by push_cast; linarith) hω
        have hdiff : Y ⁻¹' Set.Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)
            = Y ⁻¹' Set.Ioi ((j : ℝ) * h) \ Y ⁻¹' Set.Ioi (((j + 1 : ℕ) : ℝ) * h) := by
          ext ω; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Ioi, not_lt]
        rw [hdiff, measure_sdiff hsub (hYm measurableSet_Ioi).nullMeasurableSet (measure_ne_top P _),
          ← hq_ofReal j, ← hq_ofReal (j + 1), ENNReal.ofReal_sub _ (hq_nn (j + 1))]
      have hcov : E ∩ {ω | ((m + 1 : ℕ) : ℝ) * h < X ω + Y ω}
          ⊆ ((E ∩ X ⁻¹' Set.univ) ∩ Y ⁻¹' Set.Ioi (((m + 1 : ℕ) : ℝ) * h))
            ∪ ((E ∩ X ⁻¹' Set.Ioi (((m + 1 : ℕ) : ℝ) * h)) ∩ Y ⁻¹' Set.Iic 0)
            ∪ ⋃ j ∈ Finset.range (m + 1),
                ((E ∩ X ⁻¹' Set.Ioi (((m - j : ℕ) : ℝ) * h))
                  ∩ Y ⁻¹' Set.Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) := by
        intro ω ⟨hE, hgt⟩
        change ((m + 1 : ℕ) : ℝ) * h < X ω + Y ω at hgt
        by_cases hYhi : ((m + 1 : ℕ) : ℝ) * h < Y ω
        · exact Or.inl (Or.inl ⟨⟨hE, trivial⟩, hYhi⟩)
        · by_cases hY0 : Y ω ≤ 0
          · exact Or.inl (Or.inr ⟨⟨hE, by simp only [Set.mem_preimage, Set.mem_Ioi]; linarith⟩, hY0⟩)
          · push Not at hYhi hY0
            right
            have hj_lt : ∃ j ∈ Finset.range (m + 1),
                (j : ℝ) * h < Y ω ∧ Y ω ≤ ((j + 1 : ℕ) : ℝ) * h := by
              let j := Nat.ceil (Y ω / h) - 1
              have hpos : 0 < Y ω / h := div_pos hY0 hh
              have hceil_pos : 1 ≤ Nat.ceil (Y ω / h) := Nat.succ_le_of_lt (Nat.ceil_pos.2 hpos)
              have hceil_le : Nat.ceil (Y ω / h) ≤ m + 1 :=
                Nat.ceil_le.2 ((div_le_iff₀ hh).2 hYhi)
              have hj_lt_m1 : j < m + 1 := by omega
              have hjp1 : j + 1 = Nat.ceil (Y ω / h) := by omega
              have hlt_y : (j : ℝ) < Y ω / h := by
                have h1 : j < Nat.ceil (Y ω / h) := by omega
                exact Nat.lt_ceil.1 h1
              have hy_le : Y ω / h ≤ ((j + 1 : ℕ) : ℝ) := by
                rw [hjp1]; exact Nat.le_ceil _
              exact ⟨j, Finset.mem_range.2 hj_lt_m1, (lt_div_iff₀ hh).1 hlt_y,
                (div_le_iff₀ hh).1 hy_le⟩
            obtain ⟨j, hj, hlo, hhi⟩ := hj_lt
            refine Set.mem_iUnion₂.2 ⟨j, hj, ⟨hE, ?_⟩, hlo, hhi⟩
            simp only [Set.mem_preimage, Set.mem_Ioi]
            have hm_eq : ((m - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
              have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
              exact_mod_cast (by omega : (m - j) + (j + 1) = m + 1)
            nlinarith
      have hmeas_union : P (E ∩ {ω | ((m + 1 : ℕ) : ℝ) * h < X ω + Y ω})
          ≤ ENNReal.ofReal (pE * q (m + 1))
            + ENNReal.ofReal ((1 - q 0) * A (m + 1))
            + ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal ((q j - q (j + 1)) * A (m - j)) := by
        refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
        refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
        · rw [hind _ _ MeasurableSet.univ measurableSet_Ioi, Set.preimage_univ, Set.inter_univ,
            ← hq_ofReal (m + 1), ENNReal.ofReal_mul hpE0]
          exact mul_le_mul_left hPE _
        · rw [hind _ _ measurableSet_Ioi measurableSet_Iic, show Y ⁻¹' Set.Iic 0 = {ω | Y ω ≤ 0}
            from rfl, hY_Iic0, mul_comm, ENNReal.ofReal_mul (sub_nonneg.2 (hq_le1 0))]
          exact mul_le_mul_right (hX_tail (m + 1) hk) _
        · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          rw [hind _ _ measurableSet_Ioi measurableSet_Ioc, hY_slice j, mul_comm,
            ENNReal.ofReal_mul (sub_nonneg.2 (hq_anti j))]
          exact mul_le_mul_right (hX_tail (m - j) (by omega)) _
      have hreal_le : pE * q (m + 1) + (1 - q 0) * A (m + 1)
            + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * A (m - j) ≤ rhs := by
        rw [abel_conv_sum_eq pE A q m]
        have hstep : A (m + 1) + q (m + 1) * (pE - A 0)
              + ∑ j ∈ Finset.range (m + 1), q j * (A (m - j) - A (m + 1 - j))
            ≤ A (m + 1) + B (m + 1) * (pE - A 0)
              + ∑ j ∈ Finset.range (m + 1), B j * (A (m - j) - A (m + 1 - j)) := by
          refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hq_le_B (m + 1) hk)
            (sub_nonneg.2 (hA_le 0 (Nat.zero_le N))))) (Finset.sum_le_sum fun j hj => ?_)
          have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          exact mul_le_mul_of_nonneg_right (hq_le_B j (by omega))
            (sub_nonneg.2 (hA_anti (m - j) (m + 1 - j) (by omega) (by omega)))
        refine hstep.trans ?_
        rw [← abel_conv_sum_eq pE A B m, hrhs]
        refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
        have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hA_nn (m - j) (by omega))
      refine hmeas_union.trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => by
          have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          exact mul_nonneg (sub_nonneg.2 (hq_anti j)) (hA_nn (m - j) (by omega))),
        ← ENNReal.ofReal_add (mul_nonneg hpE0 (hq_nn (m + 1)))
          (mul_nonneg (sub_nonneg.2 (hq_le1 0)) (hA_nn (m + 1) hk)),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hpE0 (hq_nn (m + 1)))
          (mul_nonneg (sub_nonneg.2 (hq_le1 0)) (hA_nn (m + 1) hk)))
          (Finset.sum_nonneg fun j hj => by
            have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            exact mul_nonneg (sub_nonneg.2 (hq_anti j)) (hA_nn (m - j) (by omega)))]
      exact ENNReal.ofReal_le_ofReal hreal_le

/-- Standard (unrestricted) 1D discrete Abel grid convolution soundness (`E = Set.univ`, `pE = 1`).
-/
theorem abelGridConv_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hYm : Measurable Y)
    (hXnn : ∀ᵐ ω ∂P, 0 ≤ X ω) (hYnn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hind : IndepFun X Y P)
    {h : ℝ} (hh : 0 < h) {N : ℕ} {A B : ℕ → ℝ}
    (hA_nn : ∀ j ≤ N, 0 ≤ A j) (hA_le : ∀ j ≤ N, A j ≤ 1)
    (hA_anti : ∀ i j, i ≤ j → j ≤ N → A j ≤ A i)
    (hB_nn : ∀ j ≤ N, 0 ≤ B j)
    (hX_tail : ∀ j ≤ N, P {ω | (j : ℝ) * h < X ω} ≤ ENNReal.ofReal (A j))
    (hY_tail : ∀ j ≤ N, P {ω | (j : ℝ) * h < Y ω} ≤ ENNReal.ofReal (B j))
    {k : ℕ} (hk : k ≤ N) :
    P {ω | (k : ℝ) * h < X ω + Y ω} ≤ ENNReal.ofReal (abelGridConv A B k) := by
  have h1 := abelGridConvRestr_sound (E := Set.univ) hYm hXnn hYnn
    (fun S₁ S₂ hS₁ hS₂ => by
      simp only [Set.univ_inter]
      exact hind.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂)
    hh zero_le_one (by simp) hA_nn hA_le hA_anti hB_nn
    (fun j hj => by simpa using hX_tail j hj) hY_tail hk
  simpa [abelGridConv] using h1

/-- Non-uniform Abel bound for integrating a monotone-increasing conditional probability bound `c`
against a sub-probability upper tail `Fe` (`e 0 = 0 ≤ e 1 ≤ ... ≤ e N`). -/
def subprobAbel (N : ℕ) (Fe c : ℕ → ℝ) : ℝ :=
  min 1 (Fe N * c N + ∑ j ∈ Finset.range N, max 0 (Fe j - Fe (j + 1)) * c (j + 1))

theorem subprobAbel_nonneg {N : ℕ} {Fe c : ℕ → ℝ} (hFeN : 0 ≤ Fe N)
    (hc : ∀ j ≤ N, 0 ≤ c j) : 0 ≤ subprobAbel N Fe c := by
  unfold subprobAbel
  exact le_min zero_le_one (add_nonneg (mul_nonneg hFeN (hc N le_rfl))
    (Finset.sum_nonneg fun j hj =>
      mul_nonneg (le_max_left _ _) (hc (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))))

private theorem exists_bin_of_mono {e : ℕ → ℝ} {x : ℝ} :
    ∀ {N : ℕ}, e 0 < x → x ≤ e N → ∃ j < N, e j < x ∧ x ≤ e (j + 1)
  | 0, hlt, hle => by linarith
  | m + 1, hlt, hle => by
    by_cases hm : e m < x
    · exact ⟨m, Nat.lt_succ_self m, hm, hle⟩
    · obtain ⟨j, hj, h1, h2⟩ := exists_bin_of_mono hlt (not_lt.1 hm)
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩

/-- **Soundness of non-uniform sub-probability Abel integration (`subprobAbel_sound`):**
for `0 = e 0 ≤ e 1 ≤ ... ≤ e N`, an event `H` covered on `E ∩ {e j < X ≤ e (j + 1)}` by `G (j + 1)`
and on `E ∩ {e N < X}` by `G N`, with each `G j` independent of `(E, X)` and `P (G j) ≤ c j`
(monotone increasing in `j`) and `P (E ∩ {e j < X}) ≤ Fe j`:
`P (H ∩ E ∩ {0 < X}) ≤ ofReal (subprobAbel N Fe c)`. -/
theorem subprobAbel_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E H : Set Ω} (hEm : MeasurableSet E)
    {X : Ω → ℝ} (hXm : Measurable X)
    {N : ℕ} {e Fe c : ℕ → ℝ} (he0 : e 0 = 0) (he_mono : ∀ i j, i ≤ j → j ≤ N → e i ≤ e j)
    {G : ℕ → Set Ω}
    (hind : ∀ (S : Set ℝ) (j : ℕ), MeasurableSet S → j ≤ N →
      P ((E ∩ X ⁻¹' S) ∩ G j) = P (E ∩ X ⁻¹' S) * P (G j))
    (hcov_hi : ∀ ω, ω ∈ H → ω ∈ E → e N < X ω → ω ∈ G N)
    (hcov_bin : ∀ j < N, ∀ ω, ω ∈ H → ω ∈ E → e j < X ω → X ω ≤ e (j + 1) → ω ∈ G (j + 1))
    (hFe_nn : ∀ j ≤ N, 0 ≤ Fe j)
    (hc_nn : ∀ j ≤ N, 0 ≤ c j) (hc_mono : ∀ i j, i ≤ j → j ≤ N → c i ≤ c j)
    (hX_tail : ∀ j ≤ N, P (E ∩ {ω | e j < X ω}) ≤ ENNReal.ofReal (Fe j))
    (hG_le : ∀ j ≤ N, P (G j) ≤ ENNReal.ofReal (c j)) :
    P (H ∩ E ∩ {ω | 0 < X ω}) ≤ ENNReal.ofReal (subprobAbel N Fe c) := by
  unfold subprobAbel
  set rhs := Fe N * c N + ∑ j ∈ Finset.range N, max 0 (Fe j - Fe (j + 1)) * c (j + 1) with hrhs
  rcases le_total 1 rhs with hmin | hmin
  · rw [min_eq_left hmin, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hmin]
  let q : ℕ → ℝ := fun j => (P (E ∩ {ω | e j < X ω})).toReal
  have hq_nn : ∀ j, 0 ≤ q j := fun _ => ENNReal.toReal_nonneg
  have hq_le_Fe : ∀ j ≤ N, q j ≤ Fe j := fun j hj =>
    ENNReal.toReal_le_of_le_ofReal (hFe_nn j hj) (hX_tail j hj)
  have hq_ofReal : ∀ j, ENNReal.ofReal (q j) = P (E ∩ {ω | e j < X ω}) := fun j =>
    ENNReal.ofReal_toReal (measure_ne_top P _)
  have hq_anti : ∀ j < N, q (j + 1) ≤ q j := fun j hj =>
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω ⟨hE, hgt⟩ =>
      ⟨hE, lt_of_le_of_lt (he_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)) hgt⟩)
  have hslice : ∀ j < N,
      P (E ∩ X ⁻¹' Set.Ioc (e j) (e (j + 1))) = ENNReal.ofReal (q j - q (j + 1)) := fun j hj => by
    have hsub : E ∩ {ω | e (j + 1) < X ω} ⊆ E ∩ {ω | e j < X ω} := fun ω ⟨hE, hgt⟩ =>
      ⟨hE, lt_of_le_of_lt (he_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)) hgt⟩
    have heq : E ∩ X ⁻¹' Set.Ioc (e j) (e (j + 1))
        = (E ∩ {ω | e j < X ω}) \ (E ∩ {ω | e (j + 1) < X ω}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_sdiff,
        Set.mem_ofPred_eq, not_and, not_lt]
      constructor
      · rintro ⟨hE, h1, h2⟩; exact ⟨⟨hE, h1⟩, fun _ => h2⟩
      · rintro ⟨⟨hE, h1⟩, h2⟩; exact ⟨hE, h1, h2 hE⟩
    have hm1 : MeasurableSet (E ∩ {ω | e (j + 1) < X ω}) :=
      hEm.inter (hXm measurableSet_Ioi)
    rw [heq, measure_sdiff hsub hm1.nullMeasurableSet (measure_ne_top P _),
      ← hq_ofReal j, ← hq_ofReal (j + 1), ENNReal.ofReal_sub _ (hq_nn (j + 1))]
  have hcov : H ∩ E ∩ {ω | 0 < X ω}
      ⊆ ((E ∩ X ⁻¹' Set.Ioi (e N)) ∩ G N)
        ∪ ⋃ j ∈ Finset.range N, ((E ∩ X ⁻¹' Set.Ioc (e j) (e (j + 1))) ∩ G (j + 1)) := by
    intro ω ⟨⟨hH, hE⟩, hX0⟩
    by_cases hhi : e N < X ω
    · exact Or.inl ⟨⟨hE, hhi⟩, hcov_hi ω hH hE hhi⟩
    · push Not at hhi
      right
      obtain ⟨j, hj, hlo, hhi'⟩ := exists_bin_of_mono (by rw [he0]; exact hX0) hhi
      exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, ⟨hE, hlo, hhi'⟩,
        hcov_bin j hj ω hH hE hlo hhi'⟩
  have hmeas_u : P (H ∩ E ∩ {ω | 0 < X ω})
      ≤ ENNReal.ofReal (q N * c N)
        + ∑ j ∈ Finset.range N, ENNReal.ofReal ((q j - q (j + 1)) * c (j + 1)) := by
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · rw [hind _ N measurableSet_Ioi le_rfl, show X ⁻¹' Set.Ioi (e N) = {ω | e N < X ω} from rfl,
        ← hq_ofReal N, ENNReal.ofReal_mul (hq_nn N)]
      exact mul_le_mul_right (hG_le N le_rfl) _
    · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjN : j < N := Finset.mem_range.1 hj
      rw [hind _ (j + 1) measurableSet_Ioc (Nat.succ_le_of_lt hjN), hslice j hjN,
        ENNReal.ofReal_mul (sub_nonneg.2 (hq_anti j hjN))]
      exact mul_le_mul_right (hG_le (j + 1) (Nat.succ_le_of_lt hjN)) _
  have hreal_le : q N * c N + ∑ j ∈ Finset.range N, (q j - q (j + 1)) * c (j + 1) ≤ rhs := by
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, hrhs]
      exact mul_le_mul_of_nonneg_right (hq_le_Fe 0 le_rfl) (hc_nn 0 le_rfl)
    | succ m =>
      rw [subprob_abel_sum_eq q c m]
      have hstep : q 0 * c 1 + ∑ j ∈ Finset.range m, q (j + 1) * (c (j + 2) - c (j + 1))
          ≤ Fe 0 * c 1 + ∑ j ∈ Finset.range m, Fe (j + 1) * (c (j + 2) - c (j + 1)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (hq_le_Fe 0 (Nat.zero_le _))
          (hc_nn 1 (Nat.succ_le_succ (Nat.zero_le _)))) (Finset.sum_le_sum fun j hj => ?_)
        have hjm : j < m := Finset.mem_range.1 hj
        exact mul_le_mul_of_nonneg_right (hq_le_Fe (j + 1) (by omega))
          (sub_nonneg.2 (hc_mono (j + 1) (j + 2) (Nat.le_succ _) (by omega)))
      refine hstep.trans ?_
      rw [← subprob_abel_sum_eq Fe c m, hrhs]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (hc_nn (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))
  refine hmeas_u.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj =>
      mul_nonneg (sub_nonneg.2 (hq_anti j (Finset.mem_range.1 hj)))
        (hc_nn (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))),
    ← ENNReal.ofReal_add (mul_nonneg (hq_nn N) (hc_nn N le_rfl))
      (Finset.sum_nonneg fun j hj =>
        mul_nonneg (sub_nonneg.2 (hq_anti j (Finset.mem_range.1 hj)))
          (hc_nn (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.1 hj))))]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Exact subset convolution on `Finset (Fin k)`: `min 1 (∑ T ∈ S.powerset, pA T * pB (S \ T))`. -/
def subsetConv {k : ℕ} (pA pB : Finset (Fin k) → ℝ) (S : Finset (Fin k)) : ℝ :=
  min 1 (∑ T ∈ S.powerset, pA T * pB (S \ T))

theorem subsetConv_nonneg {k : ℕ} {pA pB : Finset (Fin k) → ℝ}
    (hA : ∀ T, 0 ≤ pA T) (hB : ∀ T, 0 ≤ pB T) (S : Finset (Fin k)) :
    0 ≤ subsetConv pA pB S :=
  le_min zero_le_one (Finset.sum_nonneg fun T _ => mul_nonneg (hA T) (hB (S \ T)))

theorem subsetConv_le_one {k : ℕ} (pA pB : Finset (Fin k) → ℝ) (S : Finset (Fin k)) :
    subsetConv pA pB S ≤ 1 :=
  min_le_left _ _

/-- **Soundness of subset convolution (`subsetConv_sound`):**
for two independent families of events `A, B : Fin k → Set Ω`,
`P (⋂ i ∈ S, (A i ∪ B i)) ≤ ofReal (subsetConv pA pB S)`. -/
theorem subsetConv_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {A B : Fin k → Set Ω} {pA pB : Finset (Fin k) → ℝ}
    (hind : ∀ S₁ S₂ : Finset (Fin k),
      P ((⋂ i ∈ S₁, A i) ∩ (⋂ i ∈ S₂, B i)) = P (⋂ i ∈ S₁, A i) * P (⋂ i ∈ S₂, B i))
    (hA_nn : ∀ T, 0 ≤ pA T) (hB_nn : ∀ T, 0 ≤ pB T)
    (hA : ∀ T, P (⋂ i ∈ T, A i) ≤ ENNReal.ofReal (pA T))
    (hB : ∀ T, P (⋂ i ∈ T, B i) ≤ ENNReal.ofReal (pB T))
    (S : Finset (Fin k)) :
    P (⋂ i ∈ S, (A i ∪ B i)) ≤ ENNReal.ofReal (subsetConv pA pB S) := by
  unfold subsetConv
  rcases le_total 1 (∑ T ∈ S.powerset, pA T * pB (S \ T)) with hmin | hmin
  · rw [min_eq_left hmin, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hmin]
  have hcov : (⋂ i ∈ S, (A i ∪ B i))
      ⊆ ⋃ T ∈ S.powerset, ((⋂ i ∈ T, A i) ∩ (⋂ i ∈ S \ T, B i)) := by
    classical
    intro ω hω
    let T : Finset (Fin k) := S.filter fun i => ω ∈ A i
    refine Set.mem_iUnion₂.2 ⟨T, Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_, ?_⟩
    · exact Set.mem_iInter₂.2 fun i hi => (Finset.mem_filter.1 hi).2
    · refine Set.mem_iInter₂.2 fun i hi => ?_
      obtain ⟨hiS, hinT⟩ := Finset.mem_sdiff.1 hi
      have hAB := Set.mem_iInter₂.1 hω i hiS
      exact hAB.resolve_left fun hAi => hinT (Finset.mem_filter.2 ⟨hiS, hAi⟩)
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun T _ => mul_nonneg (hA_nn T) (hB_nn (S \ T)))]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [hind T (S \ T), ENNReal.ofReal_mul (hA_nn T)]
  exact mul_le_mul' (hA T) (hB (S \ T))

end AbelAndSubsetConv

/-! ## Section 3 — Pure-`EpisodeProcess` Multi-Checkpoint Renewal DP -/

section RenewalDP

/-- Local backlog built exclusively from jumps of `X` in `(b, b + g]`, defined over rational
offsets `q ∈ [0, g]` so it is manifestly measurable with respect to increments on `[b, b + g]`. -/
def backlogOn (X : Time → ℝ) (b g : ℝ) : ℝ :=
  ⨆ q : {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g},
    valueAfter X (b + g) - valueAfter X (b + g - (q : ℚ)) - (q : ℚ)

private theorem measurable_backlogOn_path (b g : ℝ) :
    Measurable fun x : Time → ℝ => backlogOn x b g := by
  unfold backlogOn
  refine Measurable.iSup fun q => ?_
  have h1 : Measurable fun x : Time → ℝ => valueAfter x (b + g) :=
    measurable_valueAfter.comp (measurable_id.prodMk measurable_const)
  have h2 : Measurable fun x : Time → ℝ => valueAfter x (b + g - (q.1 : ℝ)) :=
    measurable_valueAfter.comp (measurable_id.prodMk measurable_const)
  exact (h1.sub h2).sub_const _

theorem measurable_backlogOn {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Time → ℝ}
    (hX : Measurable X) (b g : ℝ) :
    Measurable fun ω => backlogOn (X ω) b g :=
  (measurable_backlogOn_path b g).comp hX

theorem backlogOn_eq_iSup {X : Time → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (b g : ℝ) :
    backlogOn X b g = ⨆ q : {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g},
      X (b + g) - X (b + g - (q : ℚ)) - (q : ℚ) := by
  unfold backlogOn
  simp only [valueAfter_eq (hright _)]

theorem backlogOn_nonneg {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (b : Time) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ backlogOn X b g := by
  rw [backlogOn_eq_iSup hright]
  have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g} =>
      X (b + g) - X (b + g - (q.1 : ℝ)) - (q.1 : ℝ)) := ⟨X (b + g) - X b, by
    rintro _ ⟨q, rfl⟩
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
    have hle := hmono (show b ≤ b + g - (q.1 : ℝ) by linarith [q.2.2])
    linarith⟩
  have h0 := le_ciSup hbdd ⟨0, le_rfl, by simpa using hg⟩
  simpa using h0

theorem backlogOn_le_sub {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (b : Time) {g : ℝ} (hg : 0 ≤ g) :
    backlogOn X b g ≤ X (b + g) - X b := by
  rw [backlogOn_eq_iSup hright]
  have : Nonempty {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g} := ⟨⟨0, le_rfl, by simpa using hg⟩⟩
  refine ciSup_le fun q => ?_
  have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
  have hle := hmono (show b ≤ b + g - (q.1 : ℝ) by linarith [q.2.2])
  linarith

theorem backlogOn_le_backlogM {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    (b : Time) {g : ℝ} (hg : 0 ≤ g) :
    backlogOn X b g ≤ backlogM X (b + g) := by
  rw [backlogOn_eq_iSup hright, backlogM_eq_iSup hright]
  have : Nonempty {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g} := ⟨⟨0, le_rfl, by simpa using hg⟩⟩
  have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      X (b + g) - X (b + g - (q.1 : ℝ)) - (q.1 : ℝ)) := by
    obtain ⟨M, hM⟩ := htame.bddAbove hmono (b + g)
    refine ⟨M, ?_⟩
    rintro _ ⟨q, rfl⟩
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
    exact hM ⟨b + g - (q.1 : ℝ), by linarith, by ring⟩
  exact ciSup_le fun q => le_ciSup hbdd ⟨q.1, q.2.1⟩

/-- **Exact 1-step Lindley identity for `backlogM` (`backlogM_add_eq_max`):**
for monotone, right-continuous, tame `X`, any `b : Time` and `g ≥ 0`:
`backlogM X (b + g) = max (backlogM X b + (X (b + g) - X b) - g) (backlogOn X b g)`. -/
theorem backlogM_add_eq_max {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    (b : Time) {g : ℝ} (hg : 0 ≤ g) :
    backlogM X (b + g) = max (backlogM X b + (X (b + g) - X b) - g) (backlogOn X b g) := by
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  have : Nonempty {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g} := ⟨⟨0, le_rfl, by simpa using hg⟩⟩
  have hbdd_on : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g} =>
      X (b + g) - X (b + g - (q.1 : ℝ)) - (q.1 : ℝ)) := ⟨X (b + g) - X b, by
    rintro _ ⟨q, rfl⟩
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
    have hle := hmono (show b ≤ b + g - (q.1 : ℝ) by linarith [q.2.2])
    linarith⟩
  have hbdd_b : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      X b - X (b - (q.1 : ℝ)) - (q.1 : ℝ)) := by
    obtain ⟨M, hM⟩ := htame.bddAbove hmono b
    refine ⟨M, ?_⟩; rintro _ ⟨q, rfl⟩
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
    exact hM ⟨b - (q.1 : ℝ), by linarith, by ring⟩
  have hle_b : ∀ s ≤ b, X b - X s - (b - s) ≤ backlogM X b := fun s hs => by
    rw [← backlog_eq_backlogM hmono hright]
    exact le_csSup (htame.bddAbove hmono b) ⟨s, hs, rfl⟩
  have hle_bg : ∀ s ≤ b + g, X (b + g) - X s - (b + g - s) ≤ backlogM X (b + g) := fun s hs => by
    rw [← backlog_eq_backlogM hmono hright]
    exact le_csSup (htame.bddAbove hmono (b + g)) ⟨s, hs, rfl⟩
  refine le_antisymm ?_ (max_le ?_ (backlogOn_le_backlogM hmono hright htame b hg))
  · rw [backlogM_eq_iSup hright]
    refine ciSup_le fun q => ?_
    by_cases hqg : ((q.1 : ℚ) : ℝ) ≤ g
    · refine le_trans ?_ (le_max_right _ _)
      rw [backlogOn_eq_iSup hright]
      exact le_ciSup hbdd_on ⟨q.1, q.2, hqg⟩
    · push Not at hqg
      refine le_trans ?_ (le_max_left _ _)
      have h1 := hle_b (b + g - (q.1 : ℝ)) (by linarith)
      linarith
  · have hstep : backlogM X b ≤ backlogM X (b + g) - (X (b + g) - X b) + g := by
      rw [backlogM_eq_iSup hright]
      refine ciSup_le fun q => ?_
      have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
      have h1 := hle_bg (b - (q.1 : ℝ)) (by linarith)
      linarith
    linarith

/-- One-step `backlogOn` tail bound on a gap of width `g`:
`min (poisErlangTail (lam * g) μ 0 v kmax) ((lam / μ) * exp (-(μ - lam) * v))` for `g > 0`. -/
def epByTail (lam μ g v : ℝ) (kmax : ℕ) : ℝ :=
  if g ≤ 0 then 0
  else min (poisErlangTail (lam * g) μ 0 v kmax) ((lam / μ) * Real.exp (-(μ - lam) * v))

theorem epByTail_nonneg {lam μ g v : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) (kmax : ℕ) :
    0 ≤ epByTail lam μ g v kmax := by
  unfold epByTail
  split_ifs with hg
  · exact le_rfl
  · exact le_min (poisErlangTail_nonneg (mul_nonneg hlam (not_le.1 hg).le) hμ.le kmax)
      (mul_nonneg (div_nonneg hlam hμ.le) (Real.exp_pos _).le)

theorem epByTail_le_one {lam μ g v : ℝ} (kmax : ℕ) : epByTail lam μ g v kmax ≤ 1 := by
  unfold epByTail
  split_ifs
  · exact zero_le_one
  · exact (min_le_left _ _).trans (poisErlangTail_le_one kmax)

/-- Conditional transition kernel `q(v, x_hi)` across a gap of width `g` given `B_b ≤ x_hi`. -/
def epStepQ (lam μ g v x_hi : ℝ) (kmax : ℕ) : ℝ :=
  if v + g < x_hi then 1
  else if g < x_hi then poisErlangTail (lam * g) μ 0 (v + g - x_hi) kmax
  else min (poisErlangTail (lam * g) μ 0 v kmax)
    (epByTail lam μ g v kmax + poisErlangTail (lam * g) μ 0 (v + g - x_hi) kmax)

theorem epStepQ_le_one {lam μ g v x_hi : ℝ} (kmax : ℕ) : epStepQ lam μ g v x_hi kmax ≤ 1 := by
  unfold epStepQ
  split_ifs
  · exact le_rfl
  · exact poisErlangTail_le_one kmax
  · exact (min_le_left _ _).trans (poisErlangTail_le_one kmax)

theorem epByTail_le_epStepQ {lam μ g v x_hi : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ)
    (hg : 0 < g) (kmax : ℕ) :
    epByTail lam μ g v kmax ≤ epStepQ lam μ g v x_hi kmax := by
  unfold epStepQ
  split_ifs with h1 h2
  · exact epByTail_le_one kmax
  · have hmono := poisErlangTail_antitone (pad := 0) (mul_nonneg hlam hg.le) hμ kmax
      (show v + g - x_hi ≤ v by linarith)
    have hpb : epByTail lam μ g v kmax ≤ poisErlangTail (lam * g) μ 0 v kmax := by
      unfold epByTail; rw [ite_eq_right (not_le.2 hg)]; exact min_le_left _ _
    exact hpb.trans hmono
  · refine le_min ?_ ?_
    · unfold epByTail; rw [ite_eq_right (not_le.2 hg)]; exact min_le_left _ _
    · linarith [poisErlangTail_nonneg (mul_nonneg hlam hg.le) hμ.le kmax (pad := 0) (x := v + g - x_hi)]

theorem epStepQ_mono {lam μ g v : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) (hg : 0 < g) (kmax : ℕ) :
    Monotone (fun x_hi => epStepQ lam μ g v x_hi kmax) := by
  intro x₁ x₂ hx
  dsimp only; unfold epStepQ
  have hanti := poisErlangTail_antitone (pad := 0) (mul_nonneg hlam hg.le) hμ kmax
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · linarith
  · linarith
  · exact poisErlangTail_le_one kmax
  · exact hanti (by linarith)
  · linarith
  · exact (min_le_left _ _).trans (poisErlangTail_le_one kmax)
  · exact (min_le_left _ _).trans (hanti (by linarith))
  · exact min_le_min le_rfl (add_le_add le_rfl (hanti (by linarith)))

/-- Single-step pure-`IsEpisodePath` gap propagation on grid `vs : ℕ → ℝ` (`vs 0 = 0`). -/
def epStepGap (M : ℕ) (vs : ℕ → ℝ) (lam μ g : ℝ) (kmax : ℕ)
    (p_tot : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  if g ≤ 0 then f r
  else
    let pb := epByTail lam μ g (vs r) kmax
    min p_tot (p_tot * pb + f M * (1 - pb)
      + ∑ j ∈ Finset.range M, max 0 (f j - f (j + 1))
          * max 0 (epStepQ lam μ g (vs r) (vs (j + 1)) kmax - pb))

/-- **Soundness of 1-step pure-`IsEpisodePath` gap propagation (`epStepGap_sound`):**
propagates `P(E) ≤ p_tot` and `∀ j ≤ M, P(E ∩ {vs j < B_b}) ≤ f j` across an independent gap of
width `g ≥ 0` to `P(E ∩ {vs r < B_{b+g}}) ≤ epStepGap M vs lam μ g kmax p_tot f r`. -/
theorem epStepGap_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hEm : MeasurableSet E)
    {X : Ω → Time → ℝ} {b g lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) (hg : 0 ≤ g)
    (hX_path : ∀ᵐ ω ∂P, Monotone (X ω) ∧ (∀ t, ContinuousWithinAt (X ω) (Set.Ici t) t)
      ∧ GenerativeWorld.Tame (X ω))
    (hBm : Measurable fun ω => backlogM (X ω) b)
    (hYm : Measurable fun ω => X ω (b + g) - X ω b)
    (hOnm : Measurable fun ω => backlogOn (X ω) b g)
    (hind : ∀ (S₁ : Set ℝ) (S₂ : Set (ℝ × ℝ)), MeasurableSet S₁ → MeasurableSet S₂ →
      P ((E ∩ (fun ω => backlogM (X ω) b) ⁻¹' S₁)
          ∩ (fun ω => (X ω (b + g) - X ω b, backlogOn (X ω) b g)) ⁻¹' S₂)
        = P (E ∩ (fun ω => backlogM (X ω) b) ⁻¹' S₁)
          * P ((fun ω => (X ω (b + g) - X ω b, backlogOn (X ω) b g)) ⁻¹' S₂))
    (hYlaw : Measure.map (fun ω => X ω (b + g) - X ω b) P
      = pauseLaw (Real.toNNReal (lam * g)) (expMeasure μ))
    {M kmax : ℕ} {vs f : ℕ → ℝ} (hvs0 : vs 0 = 0)
    (hvs_mono : ∀ i j, i ≤ j → j ≤ M → vs i ≤ vs j)
    {p_tot : ℝ} (hp0 : 0 ≤ p_tot) (hPE : P E ≤ ENNReal.ofReal p_tot)
    (hf_nn : ∀ j ≤ M, 0 ≤ f j) (hf_le : ∀ j ≤ M, f j ≤ p_tot)
    (hB_tail : ∀ j ≤ M, P (E ∩ {ω | vs j < backlogM (X ω) b}) ≤ ENNReal.ofReal (f j))
    (hOn_tail : ∀ r ≤ M, P {ω | vs r < backlogOn (X ω) b g}
      ≤ ENNReal.ofReal (epByTail lam μ g (vs r) kmax))
    {r : ℕ} (hr : r ≤ M) :
    P (E ∩ {ω | vs r < backlogM (X ω) (b + g)})
      ≤ ENNReal.ofReal (epStepGap M vs lam μ g kmax p_tot f r) := by
  rcases hg.eq_or_lt with rfl | hgpos
  · simp only [epStepGap, le_rfl, ↓reduceIte, add_zero]
    exact hB_tail r hr
  unfold epStepGap; rw [ite_eq_right (not_le.2 hgpos)]
  set v := vs r
  have hv0 : 0 ≤ v := hvs0 ▸ hvs_mono 0 r (Nat.zero_le r) hr
  set pb := epByTail lam μ g v kmax
  set rhs := p_tot * pb + f M * (1 - pb)
    + ∑ j ∈ Finset.range M, max 0 (f j - f (j + 1)) * max 0 (epStepQ lam μ g v (vs (j + 1)) kmax - pb)
    with hrhs
  rcases le_total p_tot rhs with hmin | hmin
  · rw [min_eq_left hmin]; exact (measure_mono Set.inter_subset_left).trans hPE
  rw [min_eq_right hmin]
  have hY_tail : ∀ u ≥ 0, P {ω | u < X ω (b + g) - X ω b}
      ≤ ENNReal.ofReal (poisErlangTail (lam * g) μ 0 u kmax) := fun u hu => by
    have hmap := Measure.map_apply hYm (measurableSet_Ioi (a := u)) (μ := P)
    change P ((fun ω => X ω (b + g) - X ω b) ⁻¹' Set.Ioi u) ≤ _
    rw [← hmap, hYlaw]
    have h1 := pauseLaw_expMeasure_Ioi_le (c := Real.toNNReal (lam * g)) hμ hu kmax
    rwa [Real.coe_toNNReal _ (mul_nonneg hlam hgpos.le)] at h1
  let B : Ω → ℝ := fun ω => backlogM (X ω) b
  let Y : Ω → ℝ := fun ω => X ω (b + g) - X ω b
  let Z : Ω → ℝ := fun ω => backlogOn (X ω) b g
  let qB : ℕ → ℝ := fun j => (P (E ∩ {ω | vs j < B ω})).toReal
  have hqB_nn : ∀ j, 0 ≤ qB j := fun _ => ENNReal.toReal_nonneg
  have hqB_le_f : ∀ j ≤ M, qB j ≤ f j := fun j hj =>
    ENNReal.toReal_le_of_le_ofReal (hf_nn j hj) (hB_tail j hj)
  have hqB_ofReal : ∀ j, ENNReal.ofReal (qB j) = P (E ∩ {ω | vs j < B ω}) := fun j =>
    ENNReal.ofReal_toReal (measure_ne_top P _)
  have hqB_anti : ∀ j < M, qB (j + 1) ≤ qB j := fun j hj =>
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω ⟨hE, hgt⟩ =>
      ⟨hE, lt_of_le_of_lt (hvs_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)) hgt⟩)
  have hpE_ofReal : ENNReal.ofReal (P E).toReal = P E := ENNReal.ofReal_toReal (measure_ne_top P _)
  have hpE_le : (P E).toReal ≤ p_tot := ENNReal.toReal_le_of_le_ofReal hp0 hPE
  have hB0_eq : P (E ∩ B ⁻¹' Set.Iic 0) = ENNReal.ofReal ((P E).toReal - qB 0) := by
    have hsub : E ∩ {ω | vs 0 < B ω} ⊆ E := Set.inter_subset_left
    have hdiff : E ∩ B ⁻¹' Set.Iic 0 = E \ (E ∩ {ω | vs 0 < B ω}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_sdiff,
        Set.mem_ofPred_eq, hvs0, not_and, not_lt]
      exact ⟨fun ⟨hE, h0⟩ => ⟨hE, fun _ => h0⟩, fun ⟨hE, h0⟩ => ⟨hE, h0 hE⟩⟩
    have hm1 : MeasurableSet (E ∩ {ω | vs 0 < B ω}) := hEm.inter (hBm measurableSet_Ioi)
    rw [hdiff, measure_sdiff hsub hm1.nullMeasurableSet (measure_ne_top P _),
      ENNReal.ofReal_sub _ (hqB_nn 0), hpE_ofReal, hqB_ofReal 0]
  have hB_slice : ∀ j < M, P (E ∩ B ⁻¹' Set.Ioc (vs j) (vs (j + 1)))
      = ENNReal.ofReal (qB j - qB (j + 1)) := fun j hj => by
    have hsub : E ∩ {ω | vs (j + 1) < B ω} ⊆ E ∩ {ω | vs j < B ω} := fun ω ⟨hE, hgt⟩ =>
      ⟨hE, lt_of_le_of_lt (hvs_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)) hgt⟩
    have hdiff : E ∩ B ⁻¹' Set.Ioc (vs j) (vs (j + 1))
        = (E ∩ {ω | vs j < B ω}) \ (E ∩ {ω | vs (j + 1) < B ω}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_sdiff,
        Set.mem_ofPred_eq, not_and, not_lt]
      exact ⟨fun ⟨hE, h1, h2⟩ => ⟨⟨hE, h1⟩, fun _ => h2⟩, fun ⟨⟨hE, h1⟩, h2⟩ => ⟨hE, h1, h2 hE⟩⟩
    have hm1 : MeasurableSet (E ∩ {ω | vs (j + 1) < B ω}) := hEm.inter (hBm measurableSet_Ioi)
    rw [hdiff, measure_sdiff hsub hm1.nullMeasurableSet (measure_ne_top P _),
      ← hqB_ofReal j, ← hqB_ofReal (j + 1), ENNReal.ofReal_sub _ (hqB_nn (j + 1))]
  have hS_bin : ∀ j < M,
      P ((fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g - vs (j + 1) < p.1})
        ≤ ENNReal.ofReal (epStepQ lam μ g v (vs (j + 1)) kmax) := by
    intro j hj
    set x_hi := vs (j + 1)
    unfold epStepQ
    split_ifs with h1 h2
    · rw [ENNReal.ofReal_one]; exact prob_le_one
    · have hsub : ∀ᵐ ω ∂P,
          ω ∈ (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g - x_hi < p.1} →
          ω ∈ {ω | v + g - x_hi < Y ω} := hX_path.mono fun ω ⟨hm, hrc, _⟩ h => by
        rcases h with hZ | hY
        · have hle := backlogOn_le_sub hm hrc b hgpos.le
          have : v + g - x_hi < v := by linarith
          exact lt_of_lt_of_le (this.trans hZ) hle
        · exact hY
      exact (measure_mono_ae hsub).trans (hY_tail (v + g - x_hi) (by linarith))
    · have hnn : 0 ≤ v + g - x_hi := by linarith
      rcases le_total (poisErlangTail (lam * g) μ 0 v kmax)
          (pb + poisErlangTail (lam * g) μ 0 (v + g - x_hi) kmax) with hmin' | hmin'
      · rw [min_eq_left hmin']
        have hsub : ∀ᵐ ω ∂P,
            ω ∈ (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g - x_hi < p.1} →
            ω ∈ {ω | v < Y ω} := hX_path.mono fun ω ⟨hm, hrc, _⟩ h => by
          rcases h with hZ | hY
          · exact lt_of_lt_of_le hZ (backlogOn_le_sub hm hrc b hgpos.le)
          · exact show v < Y ω by dsimp only at hY; linarith
        exact (measure_mono_ae hsub).trans (hY_tail v hv0)
      · rw [min_eq_right hmin']
        have hun : (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g - x_hi < p.1}
            = {ω | v < Z ω} ∪ {ω | v + g - x_hi < Y ω} := by ext ω; simp
        rw [hun, ENNReal.ofReal_add (epByTail_nonneg hlam hμ kmax)
          (poisErlangTail_nonneg (mul_nonneg hlam hgpos.le) hμ.le kmax)]
        exact (measure_union_le _ _).trans (add_le_add (hOn_tail r hr) (hY_tail _ hnn))
  have hcov : ∀ᵐ ω ∂P, ω ∈ E ∩ {ω | v < backlogM (X ω) (b + g)} →
      ω ∈ ((E ∩ B ⁻¹' Set.Ioi (vs M)) ∩ (fun ω => (Y ω, Z ω)) ⁻¹' Set.univ)
        ∪ ((E ∩ B ⁻¹' Set.Iic 0) ∩ (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2})
        ∪ ⋃ j ∈ Finset.range M,
            ((E ∩ B ⁻¹' Set.Ioc (vs j) (vs (j + 1)))
              ∩ (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g - vs (j + 1) < p.1}) :=
    hX_path.mono fun ω ⟨hm, hrc, htm⟩ ⟨hE, hgt⟩ => by
      have hmax := backlogM_add_eq_max hm hrc htm b hgpos.le
      change v < backlogM (X ω) (b + g) at hgt
      rw [hmax, lt_max_iff] at hgt
      by_cases hhi : vs M < B ω
      · exact Or.inl (Or.inl ⟨⟨hE, hhi⟩, trivial⟩)
      · by_cases h0 : B ω ≤ 0
        · refine Or.inl (Or.inr ⟨⟨hE, h0⟩, ?_⟩)
          rcases hgt with hlin | hZ
          · have hle_on : Y ω - g ≤ Z ω := by
              have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g} =>
                  X ω (b + g) - X ω (b + g - (q.1 : ℝ)) - (q.1 : ℝ)) := ⟨X ω (b + g) - X ω b, by
                rintro _ ⟨q, rfl⟩
                have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
                linarith [hm (show b ≤ b + g - (q.1 : ℝ) by linarith [q.2.2])]⟩
              have hle_ep : ∀ ε > 0, Y ω - g - ε ≤ Z ω := fun ε hε => by
                obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hrc b) (ε / 2) (by linarith)
                obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (g - min (ε / 2) δ) < g from
                  max_lt hgpos (by linarith [lt_min (show (0 : ℝ) < ε / 2 by linarith) hδ_pos]))
                have hq0 : (0 : ℚ) ≤ q := by
                  have : (0 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq1.le
                  exact_mod_cast this
                have h1 : X ω (b + g) - X ω (b + g - (q : ℝ)) - (q : ℝ) ≤ Z ω := by
                  dsimp only [Z]; rw [backlogOn_eq_iSup hrc]
                  exact le_ciSup hbdd ⟨q, hq0, hq2.le⟩
                have hdist : dist (b + g - (q : ℝ)) b < δ := by
                  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
                  have hq_lo : g - min (ε / 2) δ < (q : ℝ) := (le_max_right _ _).trans_lt hq1
                  linarith [min_le_right (ε / 2) δ]
                have hrc_b := hδ (show b + g - (q : ℝ) ∈ Set.Ici b by simp; linarith) hdist
                rw [Real.dist_eq] at hrc_b
                have hX_close : X ω (b + g - (q : ℝ)) - X ω b < ε / 2 := (abs_lt.1 hrc_b).2
                have hq_eps : g - (q : ℝ) < ε / 2 := by
                  have hq_lo : g - min (ε / 2) δ < (q : ℝ) := (le_max_right _ _).trans_lt hq1
                  linarith [min_le_left (ε / 2) δ]
                dsimp only [Y]; linarith
              exact le_of_forall_pos_le_add fun ε hε => by linarith [hle_ep ε hε]
            exact lt_of_lt_of_le (by linarith) hle_on
          · exact hZ
        · push Not at hhi h0
          right
          obtain ⟨j, hj, hlo, hhi'⟩ := exists_bin_of_mono (by rw [hvs0]; exact h0) hhi
          refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, ⟨hE, hlo, hhi'⟩, ?_⟩
          rcases hgt with hlin | hZ
          · exact Or.inr (by change v < B ω + Y ω - g at hlin; linarith)
          · exact Or.inl hZ
  have hmeas_u : P (E ∩ {ω | v < backlogM (X ω) (b + g)})
      ≤ ENNReal.ofReal (qB M)
        + ENNReal.ofReal (((P E).toReal - qB 0) * pb)
        + ∑ j ∈ Finset.range M, ENNReal.ofReal ((qB j - qB (j + 1))
            * epStepQ lam μ g v (vs (j + 1)) kmax) := by
    refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans ?_)
    refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [Set.preimage_univ, Set.inter_univ]; exact le_of_eq (hqB_ofReal M).symm
    · have hmZ : MeasurableSet {p : ℝ × ℝ | v < p.2} := measurable_snd measurableSet_Ioi
      rw [hind _ _ measurableSet_Iic hmZ, hB0_eq,
        show (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2} = {ω | v < Z ω} from rfl,
        ENNReal.ofReal_mul (sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top P _)
          (measure_mono Set.inter_subset_left)))]
      exact mul_le_mul_right (hOn_tail r hr) _
    · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjM : j < M := Finset.mem_range.1 hj
      have hmS : MeasurableSet {p : ℝ × ℝ | v < p.2 ∨ v + g - vs (j + 1) < p.1} :=
        (measurable_snd measurableSet_Ioi).union (measurable_fst measurableSet_Ioi)
      rw [hind _ _ measurableSet_Ioc hmS, hB_slice j hjM,
        ENNReal.ofReal_mul (sub_nonneg.2 (hqB_anti j hjM))]
      exact mul_le_mul_right (hS_bin j hjM) _
  let w : ℕ → ℝ := fun j =>
    if j = 0 then 0
    else if j ≤ M then epStepQ lam μ g v (vs j) kmax - pb
    else 1 - pb
  -- Rewrite the real sum via Abel summation on `qB` with monotone weights `w_j = epStepQ - pb`!
  have hreal_le : qB M + ((P E).toReal - qB 0) * pb
        + ∑ j ∈ Finset.range M, (qB j - qB (j + 1)) * epStepQ lam μ g v (vs (j + 1)) kmax
      ≤ rhs := by
    have hsplit : ∀ (pE_v : ℝ) (q : ℕ → ℝ),
        q M + (pE_v - q 0) * pb
          + ∑ j ∈ Finset.range M, (q j - q (j + 1)) * epStepQ lam μ g v (vs (j + 1)) kmax
        = pE_v * pb + q M * (1 - pb)
          + ∑ j ∈ Finset.range M, (q j - q (j + 1)) * (epStepQ lam μ g v (vs (j + 1)) kmax - pb) := by
      intro pE_v q
      have htel : ∑ j ∈ Finset.range M, (q j - q (j + 1)) = q 0 - q M := by
        have h1 := Finset.sum_range_sub' q M
        linarith
      have hsum : ∑ j ∈ Finset.range M, (q j - q (j + 1)) * (epStepQ lam μ g v (vs (j + 1)) kmax - pb)
          = (∑ j ∈ Finset.range M, (q j - q (j + 1)) * epStepQ lam μ g v (vs (j + 1)) kmax)
            - (∑ j ∈ Finset.range M, (q j - q (j + 1))) * pb := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, htel]; ring
    rw [hsplit (P E).toReal qB]
    have hc_def : ∀ (c : ℕ → ℝ),
        (∀ j, c j = if j ≤ M then (if j = 0 then 0 else epStepQ lam μ g v (vs j) kmax - pb) else 1 - pb) →
        True := fun _ _ => trivial
    let c : ℕ → ℝ := fun j =>
      if j = 0 then 0
      else if j ≤ M then epStepQ lam μ g v (vs j) kmax - pb
      else 1 - pb
    have hc_nn : ∀ j, 0 ≤ c j := fun j => by
      dsimp only [c]; split_ifs
      · exact le_rfl
      · exact sub_nonneg.2 (epByTail_le_epStepQ hlam hμ hgpos kmax)
      · exact sub_nonneg.2 (epByTail_le_one kmax)
    have hc_mono : ∀ j < M, c (j + 1) ≤ c (j + 2) := fun j hj => by
      dsimp only [c]
      have h1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have h2 : j + 2 ≠ 0 := Nat.succ_ne_zero (j + 1)
      have h3 : j + 1 ≤ M := Nat.succ_le_of_lt hj
      simp only [h1, h2, h3, ↓reduceIte]
      split_ifs with h4
      · exact sub_le_sub_right (epStepQ_mono hlam hμ hgpos kmax
          (hvs_mono (j + 1) (j + 2) (Nat.le_succ _) h4)) pb
      · exact sub_le_sub_right (epStepQ_le_one kmax) pb
    have hq_le_f_step : p_tot * pb + qB M * (1 - pb)
          + ∑ j ∈ Finset.range M, (qB j - qB (j + 1)) * (epStepQ lam μ g v (vs (j + 1)) kmax - pb)
        ≤ p_tot * pb + f M * (1 - pb)
          + ∑ j ∈ Finset.range M, (f j - f (j + 1)) * (epStepQ lam μ g v (vs (j + 1)) kmax - pb) := by
      cases M with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hqB_le_f 0 le_rfl)
          (sub_nonneg.2 (epByTail_le_one kmax)))
      | succ m =>
        have hrew : ∀ q : ℕ → ℝ,
            q (m + 1) * (1 - pb)
              + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * (epStepQ lam μ g v (vs (j + 1)) kmax - pb)
            = q (m + 1) * (1 - epStepQ lam μ g v (vs (m + 1)) kmax)
              + (q (m + 1) * c (m + 1) + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)) := by
          intro q
          have hcm : c (m + 1) = epStepQ lam μ g v (vs (m + 1)) kmax - pb := by
            dsimp only [c]; simp
          have hcsum : ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)
              = ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * (epStepQ lam μ g v (vs (j + 1)) kmax - pb) :=
            Finset.sum_congr rfl fun j hj => by
              have hle : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
              dsimp only [c]; simp [hle]
          rw [hcm, hcsum]; ring
        have hL := hrew qB; have hR := hrew f
        rw [subprob_abel_sum_eq qB c m] at hL
        rw [subprob_abel_sum_eq f c m] at hR
        have hdiff_le : qB (m + 1) * (1 - epStepQ lam μ g v (vs (m + 1)) kmax)
              + (qB 0 * c 1 + ∑ j ∈ Finset.range m, qB (j + 1) * (c (j + 2) - c (j + 1)))
            ≤ f (m + 1) * (1 - epStepQ lam μ g v (vs (m + 1)) kmax)
              + (f 0 * c 1 + ∑ j ∈ Finset.range m, f (j + 1) * (c (j + 2) - c (j + 1))) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (hqB_le_f (m + 1) le_rfl)
            (sub_nonneg.2 (epStepQ_le_one kmax)))
            (add_le_add (mul_le_mul_of_nonneg_right (hqB_le_f 0 (Nat.zero_le _)) (hc_nn 1))
              (Finset.sum_le_sum fun j hj => ?_))
          have hjm : j < m := Finset.mem_range.1 hj
          exact mul_le_mul_of_nonneg_right (hqB_le_f (j + 1) (by omega))
            (sub_nonneg.2 (hc_mono j (by omega)))
        linarith
    have hpE_step : (P E).toReal * pb ≤ p_tot * pb :=
      mul_le_mul_of_nonneg_right hpE_le (epByTail_nonneg hlam hμ kmax)
    have hmax_step : p_tot * pb + f M * (1 - pb)
          + ∑ j ∈ Finset.range M, (f j - f (j + 1)) * (epStepQ lam μ g v (vs (j + 1)) kmax - pb)
        ≤ rhs := by
      rw [hrhs]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      have hq_nn : 0 ≤ epStepQ lam μ g v (vs (j + 1)) kmax - pb :=
        sub_nonneg.2 (epByTail_le_epStepQ hlam hμ hgpos kmax)
      rw [max_eq_right hq_nn]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq_nn
    linarith
  refine hmeas_u.trans ?_
  have h1_nn : 0 ≤ ((P E).toReal - qB 0) * pb :=
    mul_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono Set.inter_subset_left))) (epByTail_nonneg hlam hμ kmax)
  have h2_nn : ∀ j ∈ Finset.range M,
      0 ≤ (qB j - qB (j + 1)) * epStepQ lam μ g v (vs (j + 1)) kmax := fun j hj =>
    mul_nonneg (sub_nonneg.2 (hqB_anti j (Finset.mem_range.1 hj)))
      ((epByTail_nonneg hlam hμ kmax).trans (epByTail_le_epStepQ hlam hμ hgpos kmax))
  rw [← ENNReal.ofReal_sum_of_nonneg h2_nn, ← ENNReal.ofReal_add (hqB_nn M) h1_nn,
    ← ENNReal.ofReal_add (add_nonneg (hqB_nn M) h1_nn) (Finset.sum_nonneg h2_nn)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Point-threshold checkpoint hit (`d > 0` with `vs idx ≤ d`):
returns `(f idx, fun r => f (max idx r))`. -/
theorem epStepHit_pos_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {B : Ω → ℝ} {M idx : ℕ} {vs f : ℕ → ℝ} {d : ℝ}
    (hidx : idx ≤ M) (hvs_d : vs idx ≤ d)
    (hB_tail : ∀ j ≤ M, P (E ∩ {ω | vs j < B ω}) ≤ ENNReal.ofReal (f j)) :
    P (E ∩ {ω | d < B ω}) ≤ ENNReal.ofReal (f idx)
      ∧ ∀ r ≤ M, P ((E ∩ {ω | d < B ω}) ∩ {ω | vs r < B ω})
          ≤ ENNReal.ofReal (f (max idx r)) := by
  have hsub1 : E ∩ {ω | d < B ω} ⊆ E ∩ {ω | vs idx < B ω} :=
    fun ω ⟨hE, hd⟩ => ⟨hE, lt_of_le_of_lt hvs_d hd⟩
  refine ⟨(measure_mono hsub1).trans (hB_tail idx hidx), fun r hr => ?_⟩
  have hsub2 : (E ∩ {ω | d < B ω}) ∩ {ω | vs r < B ω} ⊆ E ∩ {ω | vs (max idx r) < B ω} := by
    intro ω ⟨⟨hE, hd⟩, hvr⟩
    refine ⟨hE, ?_⟩
    rcases le_total idx r with hle | hle
    · rw [max_eq_right hle]; exact hvr
    · rw [max_eq_left hle]; exact lt_of_le_of_lt hvs_d hd
  exact (measure_mono hsub2).trans (hB_tail (max idx r) (max_le hidx hr))

/-- Window-overlap checkpoint hit (`d = 0`, interval `[a, a + w]`):
`hit := {0 < backlogM X a} ∪ {0 < X (a + w) - X a}`. -/
def epStepHitZeroP (lam w p_tot f0 : ℝ) : ℝ :=
  min p_tot (p_tot * (1 - Real.exp (-lam * w)) + f0 * Real.exp (-lam * w))

theorem epStepHit_zero_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {X : Ω → Time → ℝ} {a w lam μ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 < μ) (hw : 0 ≤ w)
    (hYm : Measurable fun ω => X ω (a + w) - X ω a)
    (hind : ∀ (S₁ S₂ : Set ℝ), MeasurableSet S₁ → MeasurableSet S₂ →
      P ((E ∩ (fun ω => backlogM (X ω) a) ⁻¹' S₁)
          ∩ (fun ω => X ω (a + w) - X ω a) ⁻¹' S₂)
        = P (E ∩ (fun ω => backlogM (X ω) a) ⁻¹' S₁)
          * P ((fun ω => X ω (a + w) - X ω a) ⁻¹' S₂))
    (hYlaw : Measure.map (fun ω => X ω (a + w) - X ω a) P
      = pauseLaw (Real.toNNReal (lam * w)) (expMeasure μ))
    {p_tot f0 : ℝ} (hp0 : 0 ≤ p_tot) (hf0_nn : 0 ≤ f0)
    (hPE : P E ≤ ENNReal.ofReal p_tot)
    (hB0 : P (E ∩ {ω | 0 < backlogM (X ω) a}) ≤ ENNReal.ofReal f0) :
    P (E ∩ ({ω | 0 < backlogM (X ω) a} ∪ {ω | 0 < X ω (a + w) - X ω a}))
      ≤ ENNReal.ofReal (epStepHitZeroP lam w p_tot f0) := by
  unfold epStepHitZeroP
  set rhs := p_tot * (1 - Real.exp (-lam * w)) + f0 * Real.exp (-lam * w)
  rcases le_total p_tot rhs with hmin | hmin
  · rw [min_eq_left hmin]; exact (measure_mono Set.inter_subset_left).trans hPE
  rw [min_eq_right hmin]
  have hY_pos : P {ω | 0 < X ω (a + w) - X ω a} = ENNReal.ofReal (1 - Real.exp (-lam * w)) := by
    have hmap := Measure.map_apply hYm (measurableSet_Ioi (a := (0 : ℝ))) (μ := P)
    change P ((fun ω => X ω (a + w) - X ω a) ⁻¹' Set.Ioi 0) = _
    rw [← hmap, hYlaw, pauseLaw_expMeasure_Ioi_zero hμ,
      Real.coe_toNNReal _ (mul_nonneg hlam hw), neg_mul]
  have hY_le0 : P {ω | X ω (a + w) - X ω a ≤ 0} = ENNReal.ofReal (Real.exp (-lam * w)) := by
    have hcompl : {ω | X ω (a + w) - X ω a ≤ 0}
        = ((fun ω => X ω (a + w) - X ω a) ⁻¹' Set.Ioi 0)ᶜ := by ext ω; simp
    rw [hcompl, prob_compl_eq_one_sub (hYm measurableSet_Ioi)]
    change 1 - P {ω | 0 < X ω (a + w) - X ω a} = _
    rw [hY_pos, ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by nlinarith)))]
  have hcov : E ∩ ({ω | 0 < backlogM (X ω) a} ∪ {ω | 0 < X ω (a + w) - X ω a})
      ⊆ ((E ∩ (fun ω => backlogM (X ω) a) ⁻¹' Set.univ)
            ∩ (fun ω => X ω (a + w) - X ω a) ⁻¹' Set.Ioi 0)
        ∪ ((E ∩ (fun ω => backlogM (X ω) a) ⁻¹' Set.Ioi 0)
            ∩ (fun ω => X ω (a + w) - X ω a) ⁻¹' Set.Iic 0) := by
    intro ω ⟨hE, h⟩
    by_cases hY : 0 < X ω (a + w) - X ω a
    · exact Or.inl ⟨⟨hE, trivial⟩, hY⟩
    · exact Or.inr ⟨⟨hE, h.resolve_right hY⟩, not_lt.1 hY⟩
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  rw [hind _ _ MeasurableSet.univ measurableSet_Ioi, Set.preimage_univ, Set.inter_univ,
    hind _ _ measurableSet_Ioi measurableSet_Iic,
    show (fun ω => X ω (a + w) - X ω a) ⁻¹' Set.Ioi 0 = {ω | 0 < X ω (a + w) - X ω a} from rfl,
    show (fun ω => X ω (a + w) - X ω a) ⁻¹' Set.Iic 0 = {ω | X ω (a + w) - X ω a ≤ 0} from rfl,
    hY_pos, hY_le0,
    ENNReal.ofReal_add (mul_nonneg hp0 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))))
      (mul_nonneg hf0_nn (Real.exp_pos _).le),
    ENNReal.ofReal_mul hp0, ENNReal.ofReal_mul hf0_nn]
  exact add_le_add (mul_le_mul_left hPE _) (mul_le_mul_left hB0 _)

end RenewalDP

end Unisono.Solutions.Adaptive

