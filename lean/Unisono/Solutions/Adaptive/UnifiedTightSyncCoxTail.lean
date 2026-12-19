/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightSyncDelay
public import Unisono.Solutions.Adaptive.UnifiedFullPriorCoxTail

/-!
# Sharp Compound-Poisson Tails, Cox Dirty-Slot Convolution & 11-Queue Quiet-Slot Bounds (`UnifiedTightSyncCoxTail`)

Provides sharp, 100%-parametric full-prior bounds for quiet probe slots across all 11 active
bidirectional Cox disturbance queues on `UnifiedWorld` (zero hardcoded magic constants, zero
macro-box saturation):

1. **Section 1 (`PauseLawExactTail`):**
   - `sumLaw_unitExp_Ioi_eq`: exact Erlang survival function
     `sumLaw (m + 1) unitExp (Ioi u) = ofReal (exp (-u) * ∑ k ≤ m, u^k / k!)`,
   - `pauseLaw_add_eq_conv`: exact compound-Poisson convolution additivity via `charFun_pauseLaw`,
   - `pauseLaw_unitExp_Ioi_le_exp_half`, `pauseLaw_unitExp_Ioi_le_chernoff`,
     `pauseLaw_unitExp_Ioi_le_self`, and unified `fpPauseTail` (exact to ~1.5% on rare-long
     queues where `c * u` is small, and standard optimal Chernoff when `c` is moderate),
   - `switchedCoxRaw_sub_twoPhase_tail_le` and `switchedCox_backlog_gt_bessel_hybrid_le`:
     two-phase `fpPauseTail` increment and hybrid dyadic backlog tails with per-shell intervals
     (zero `E_load` floor, zero single-regime assumption).
2. **Section 2 (`CoxDirtySlotsAndIndepConv`):**
   - `backlog_eq_zero_on_Icc_of_start_and_no_jump`: exact quiet-slot characterization,
   - `cox_carryover_card_mul_le`: deterministic carryover telescoping inequality,
   - `cox_dirty_slots_le`: exact 3-way dirty-slot decomposition `D(X) ≤ D_past(X) + D_fut(X)`,
   - `indep_add_ge_prob_le` and `convTailVec`: exact `ℕ`-valued independent tail convolution,
   - `switchedCoxRaw_pastBacklog_indep_future` and `switchedCox_dirtySlots_tail_le`: single-queue
     `DynSpace`-conditional dirty-slot tail combining past backlog and future arrivals/work by
     exact convolution.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog hasLaw_pausedPath_sub hasIndepIncrements_pausedPath charFun_pauseLaw
  pauseLaw_univ pauseLaw_zero)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one)
open Unisono.Solutions.Adaptive.Unified (
  komatsuTail gaussianReal_Ioi_le_komatsuTail lintegral_le_abel_sum
  pauseLaw_unitExp_lintegral_exp_mul switchedCoxRaw_sub_eq_sum_tail
  switchedCoxRaw_slot_jumps_chernoff_le switchedCox_backlog_gt_dyadic_noLoad_le
  tsum_dyadic_chebyshev_tail_le backlog_pos_imp_past_or_inc_or_window
  lintegral_exp_of_hasLaw_gaussian hasLaw_hyperCoord_fp hasLaw_dynCoord_fp
  indepFun_hyper_of_disjoint indepFun_dyn_of_disjoint_fp lintegral_unified_fst
  hyperMeasure_regime_weighted_sum_le switchedCoxRaw_hasIndepIncrements)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Exact Erlang / Compound-Poisson `pauseLaw` Tail & Two-Phase Cox Tails -/

section PauseLawExactTail

private theorem ofReal_min_eq (a b : ℝ) :
    ENNReal.ofReal (min a b) = min (ENNReal.ofReal a) (ENNReal.ofReal b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal h)]
  · rw [min_eq_right h, min_eq_right (ENNReal.ofReal_le_ofReal h)]

private theorem isProb_sumLaw_unitExp (n : ℕ) : IsProbabilityMeasure (sumLaw unitExp n) := by
  induction n with
  | zero => simp only [sumLaw]; infer_instance
  | succ n ih => simp only [sumLaw]; infer_instance

/-- Exact Erlang survival function for `sumLaw unitExp n` at any `u ≥ 0`:
`sumLaw unitExp 0 (Ioi u) = 0`, and
`sumLaw unitExp (m + 1) (Ioi u) = ofReal (exp (-u) * ∑ k ∈ range (m + 1), u^k / k!)`. -/
theorem sumLaw_unitExp_Ioi_eq :
    ∀ (n : ℕ) {u : ℝ}, 0 ≤ u →
      sumLaw unitExp n (Set.Ioi u) =
        match n with
        | 0 => 0
        | m + 1 => ENNReal.ofReal
            (Real.exp (-u) * ∑ k ∈ Finset.range (m + 1), u ^ k / (k.factorial : ℝ))
  | 0, u, hu => by
      simp only [sumLaw, Measure.dirac_apply' _ measurableSet_Ioi]
      have hnot : (0 : ℝ) ∉ Set.Ioi u := by simp only [Set.mem_Ioi, not_lt]; exact hu
      simp [Set.indicator_of_notMem hnot]
  | 1, u, hu => by
      have h1 : sumLaw unitExp 1 = unitExp := by
        simp only [sumLaw, Measure.dirac_zero_conv]
      rw [h1, unitExp_Ioi hu]
      simp
  | m + 2, u, hu => by
      have ih := fun {v : ℝ} (hv : 0 ≤ v) => sumLaw_unitExp_Ioi_eq (m + 1) hv
      have : IsProbabilityMeasure (sumLaw unitExp (m + 1)) := isProb_sumLaw_unitExp (m + 1)
      have hconv : sumLaw unitExp (m + 2) (Set.Ioi u)
          = ∫⁻ t : ℝ, sumLaw unitExp (m + 1) (Set.Ioi (u - t)) ∂unitExp := by
        change (sumLaw unitExp (m + 1) ∗ unitExp) (Set.Ioi u) = _
        rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ioi]
        have hpre : ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ioi u)
            = {p : ℝ × ℝ | u - p.2 < p.1} := by ext ⟨x, t⟩; simp [sub_lt_iff_lt_add]
        rw [hpre, Measure.prod_apply_symm (measurableSet_lt (by fun_prop) (by fun_prop))]
        refine lintegral_congr fun t => ?_
        congr 1
      rw [hconv]
      have hnn_ae : ∀ᵐ t ∂unitExp, (0 : ℝ) < t := by
        rw [ae_iff]; simpa [Set.Iic] using unitExp_Iic_zero
      have hsum_nn : ∀ (k : ℕ), sumLaw unitExp k (Set.Iic 0) = 0 ∨ k = 0 := by
        intro k
        cases k with
        | zero => exact Or.inr rfl
        | succ k' =>
            left
            induction k' with
            | zero =>
                have h1 : sumLaw unitExp 1 = unitExp := by simp [sumLaw]
                rw [h1]; exact unitExp_Iic_zero
            | succ k'' ihk =>
                have : IsProbabilityMeasure (sumLaw unitExp (k'' + 1)) :=
                  isProb_sumLaw_unitExp (k'' + 1)
                change (sumLaw unitExp (k'' + 1) ∗ unitExp) (Set.Iic 0) = 0
                rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic,
                  Measure.prod_apply_symm ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2) measurableSet_Iic)]
                have hae0 : ∀ᵐ t ∂unitExp,
                    sumLaw unitExp (k'' + 1) ((fun x => (x, t)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic 0)) = 0 := by
                  filter_upwards [hnn_ae] with t ht
                  have hsub : ((fun x => (x, t)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic 0))
                      ⊆ Set.Iic 0 := fun x hx => by
                    change x + t ≤ 0 at hx; change x ≤ 0; linarith
                  exact measure_mono_null hsub ihk
                rw [lintegral_congr_ae hae0, lintegral_zero]
      have hsum_Iic0 : sumLaw unitExp (m + 1) (Set.Iic 0) = 0 :=
        (hsum_nn (m + 1)).resolve_right (Nat.succ_ne_zero m)
      have hge_one : ∀ t, u < t → sumLaw unitExp (m + 1) (Set.Ioi (u - t)) = 1 := fun t htu => by
        have hcompl : (Set.Ioi (u - t))ᶜ ⊆ Set.Iic 0 := fun x hx => by
          simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
          change x ≤ 0; linarith
        have h0 : sumLaw unitExp (m + 1) (Set.Ioi (u - t))ᶜ = 0 :=
          measure_mono_null hcompl hsum_Iic0
        have hsum_eq := measure_add_measure_compl (μ := sumLaw unitExp (m + 1))
          (s := Set.Ioi (u - t)) measurableSet_Ioi
        rw [h0, add_zero, measure_univ] at hsum_eq
        exact hsum_eq
      have hsplit : ∫⁻ t : ℝ, sumLaw unitExp (m + 1) (Set.Ioi (u - t)) ∂unitExp
          = (∫⁻ t in Set.Ioc 0 u, sumLaw unitExp (m + 1) (Set.Ioi (u - t)) ∂unitExp)
            + (∫⁻ t in Set.Ioi u, sumLaw unitExp (m + 1) (Set.Ioi (u - t)) ∂unitExp) := by
        have hdisj : Disjoint (Set.Ioc 0 u) (Set.Ioi u) :=
          Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2
        rw [← lintegral_union measurableSet_Ioi hdisj, Set.Ioc_union_Ioi_eq_Ioi hu,
          ← lintegral_indicator measurableSet_Ioi]
        exact lintegral_congr_ae (by
          filter_upwards [hnn_ae] with t ht
          exact (Set.indicator_of_mem (f := fun a => sumLaw unitExp (m + 1) (Set.Ioi (u - a)))
            (show t ∈ Set.Ioi (0 : ℝ) from ht)).symm)
      rw [hsplit]
      have hpart2 : ∫⁻ t in Set.Ioi u, sumLaw unitExp (m + 1) (Set.Ioi (u - t)) ∂unitExp
          = ENNReal.ofReal (Real.exp (-u)) := by
        rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hge_one t ht),
          setLIntegral_const, one_mul, unitExp_Ioi hu]
      have hpart1 : ∫⁻ t in Set.Ioc 0 u, sumLaw unitExp (m + 1) (Set.Ioi (u - t)) ∂unitExp
          = ENNReal.ofReal (Real.exp (-u) * ∑ k ∈ Finset.range (m + 1),
              u ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht => ih (sub_nonneg.mpr ht.2)]
        have hunit : unitExp = volume.withDensity (gammaPDF 1 1) := rfl
        have hgp_aem : AEMeasurable (gammaPDF 1 1) volume :=
          ((measurable_gammaPDFReal 1 1).ennreal_ofReal : Measurable (gammaPDF 1 1)).aemeasurable
        rw [hunit, ← lintegral_indicator measurableSet_Ioc,
          lintegral_withDensity_eq_lintegral_mul₀ hgp_aem
            ((by fun_prop : Measurable fun t => ENNReal.ofReal
              (Real.exp (-(u - t)) * ∑ k ∈ Finset.range (m + 1), (u - t) ^ k / (k.factorial : ℝ))).indicator
              measurableSet_Ioc).aemeasurable]
        have hmul_ind : ∀ t, (gammaPDF 1 1 * (Set.Ioc 0 u).indicator (fun t => ENNReal.ofReal
              (Real.exp (-(u - t)) * ∑ k ∈ Finset.range (m + 1), (u - t) ^ k / (k.factorial : ℝ)))) t
            = (Set.Ioc 0 u).indicator (fun t => gammaPDF 1 1 t * ENNReal.ofReal
              (Real.exp (-(u - t)) * ∑ k ∈ Finset.range (m + 1), (u - t) ^ k / (k.factorial : ℝ))) t := by
          intro t; simp only [Pi.mul_apply]; by_cases ht : t ∈ Set.Ioc 0 u
          · simp [Set.indicator_of_mem ht]
          · simp [Set.indicator_of_notMem ht]
        rw [lintegral_congr hmul_ind, lintegral_indicator measurableSet_Ioc]
        have hcongr : ∀ t ∈ Set.Ioc 0 u,
            gammaPDF 1 1 t
              * ENNReal.ofReal (Real.exp (-(u - t))
                  * ∑ k ∈ Finset.range (m + 1), (u - t) ^ k / (k.factorial : ℝ))
            = ENNReal.ofReal (Real.exp (-u))
              * ∑ k ∈ Finset.range (m + 1),
                  ENNReal.ofReal ((u - t) ^ k / (k.factorial : ℝ)) := fun t ht => by
          have hpdf : gammaPDF 1 1 t = ENNReal.ofReal (Real.exp (-t)) := by
            unfold gammaPDF gammaPDFReal
            rw [ite_eq_left (show 0 ≤ t from ht.1.le)]; simp
          rw [hpdf, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            show Real.exp (-t) * (Real.exp (-(u - t))
                * ∑ k ∈ Finset.range (m + 1), (u - t) ^ k / (k.factorial : ℝ))
              = Real.exp (-u) * ∑ k ∈ Finset.range (m + 1), (u - t) ^ k / (k.factorial : ℝ) from by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring,
            ENNReal.ofReal_mul (Real.exp_pos _).le,
            ENNReal.ofReal_sum_of_nonneg fun k _ =>
              div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) (Nat.cast_nonneg _)]
        rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
          lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => by fun_prop)]
        have hlin_sum : ∀ S : Finset ℕ,
            ∫⁻ t in Set.Ioc 0 u, (∑ k ∈ S, ENNReal.ofReal ((u - t) ^ k / (k.factorial : ℝ))) ∂volume
              = ∑ k ∈ S, ∫⁻ t in Set.Ioc 0 u, ENNReal.ofReal ((u - t) ^ k / (k.factorial : ℝ)) ∂volume := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              rw [lintegral_add_left (by fun_prop), ih]
        rw [hlin_sum]
        have hterm : ∀ k ∈ Finset.range (m + 1),
            ∫⁻ t in Set.Ioc 0 u, ENNReal.ofReal ((u - t) ^ k / (k.factorial : ℝ)) ∂volume
              = ENNReal.ofReal (u ^ (k + 1) / ((k + 1).factorial : ℝ)) := fun k _ => by
          have hint : IntervalIntegrable (fun t : ℝ => (u - t) ^ k / (k.factorial : ℝ)) volume 0 u :=
            (Continuous.intervalIntegrable (by fun_prop) 0 u)
          have hnn : ∀ t ∈ Set.Ioc 0 u, 0 ≤ (u - t) ^ k / (k.factorial : ℝ) := fun t ht =>
            div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) (Nat.cast_nonneg _)
          rw [← ofReal_integral_eq_lintegral_ofReal
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp hint)
              ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnn)),
            ← intervalIntegral.integral_of_le hu]
          have hderiv : ∀ t ∈ Set.uIcc 0 u,
              HasDerivAt (fun s : ℝ => -((u - s) ^ (k + 1) / ((k + 1).factorial : ℝ)))
                ((u - t) ^ k / (k.factorial : ℝ)) t := fun t _ => by
            have h1 : HasDerivAt (fun s : ℝ => u - s) (-1) t := by
              simpa using (hasDerivAt_id' t).const_sub u
            have h2 := h1.pow (k + 1)
            have h3 := (h2.div_const ((k + 1).factorial : ℝ)).neg
            refine h3.congr_deriv ?_
            have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
              rw [Nat.factorial_succ]; push_cast; ring
            have hkp : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            rw [Nat.add_sub_cancel, hfac]; field_simp [hkp, hkf]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
          simp only [sub_self, zero_pow (Nat.succ_ne_zero k), zero_div, neg_zero, sub_zero,
            zero_sub, neg_neg]
        rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun k _ =>
            div_nonneg (pow_nonneg hu _) (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [hpart1, hpart2, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
      congr 1
      rw [Finset.sum_range_succ' (fun k => u ^ k / (k.factorial : ℝ)) (m + 1)]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      ring

/-- Exact compound-Poisson convolution additivity (`pauseLaw_add_eq_conv`). -/
theorem pauseLaw_add_eq_conv (c₁ c₂ : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F] :
    pauseLaw (c₁ + c₂) F = pauseLaw c₁ F ∗ pauseLaw c₂ F := by
  have : IsProbabilityMeasure (pauseLaw (c₁ + c₂) F) := ⟨pauseLaw_univ _ F⟩
  have : IsProbabilityMeasure (pauseLaw c₁ F) := ⟨pauseLaw_univ _ F⟩
  have : IsProbabilityMeasure (pauseLaw c₂ F) := ⟨pauseLaw_univ _ F⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_pauseLaw, charFun_conv, charFun_pauseLaw, charFun_pauseLaw, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Exact compound-Poisson tail bound via Erlang expansion and `(k + 1)! ≥ 2^k`
(`pauseLaw_unitExp_Ioi_le_exp_half`): for all `c : ℝ≥0` and `0 ≤ u`,
`pauseLaw c unitExp (Ioi u) ≤ ofReal (c * exp (-u + c * u / 2))`.
Accurate to ~1.5% whenever `c * u` is small (eliminating the `O(e * u)` Chernoff pole loss on
rare-long Cox processes). -/
theorem pauseLaw_unitExp_Ioi_le_exp_half (c : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    pauseLaw c unitExp (Set.Ioi u)
      ≤ ENNReal.ofReal ((c : ℝ) * Real.exp (-u + (c : ℝ) * u / 2)) := by
  rw [pauseLaw, Measure.sum_apply _ measurableSet_Ioi]
  have h0 : poissonMeasure c {0} * sumLaw unitExp 0 (Set.Ioi u) = 0 := by
    rw [sumLaw_unitExp_Ioi_eq 0 hu, mul_zero]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [smul_apply, smul_eq_mul, h0, zero_add]
  have hterm : ∀ m : ℕ,
      poissonMeasure c {m + 1} * sumLaw unitExp (m + 1) (Set.Ioi u)
        = ENNReal.ofReal (Real.exp (-(c : ℝ)) * Real.exp (-u))
          * ∑' k : ℕ, if k ≤ m then
              ENNReal.ofReal ((c : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)
                * (u ^ k / (k.factorial : ℝ)))
            else 0 := fun m => by
    rw [poissonMeasure_singleton, sumLaw_unitExp_Ioi_eq (m + 1) hu,
      ← ENNReal.ofReal_mul (by positivity)]
    have hfin : ∑' k : ℕ, (if k ≤ m then
          ENNReal.ofReal ((c : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)
            * (u ^ k / (k.factorial : ℝ)))
        else 0)
        = ∑ k ∈ Finset.range (m + 1),
          ENNReal.ofReal ((c : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)
            * (u ^ k / (k.factorial : ℝ))) := by
      rw [tsum_eq_sum (s := Finset.range (m + 1))]
      · exact Finset.sum_congr rfl fun k hk => ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      · intro k hk; rw [Finset.mem_range, not_lt] at hk; exact ite_eq_right (by omega)
    rw [hfin, ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Finset.mul_sum]; ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, tsum_comm]
  have h2pow_all : ∀ n : ℕ, (2 : ℕ) ^ n ≤ (n + 1).factorial := fun n => by
    induction n with
    | zero => decide
    | succ n ihn =>
        rw [pow_succ, Nat.factorial_succ]
        have h2le : 2 ≤ n + 2 := by omega
        exact (Nat.mul_le_mul ihn h2le).trans_eq (mul_comm _ _)
  have hinner : ∀ k : ℕ,
      (∑' m : ℕ, if k ≤ m then
          ENNReal.ofReal ((c : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)
            * (u ^ k / (k.factorial : ℝ)))
        else 0)
        ≤ ENNReal.ofReal ((c : ℝ) * Real.exp (c : ℝ))
          * ENNReal.ofReal (((c : ℝ) * u / 2) ^ k / (k.factorial : ℝ)) := fun k => by
    have hshift : (∑' m : ℕ, if k ≤ m then
          ENNReal.ofReal ((c : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)
            * (u ^ k / (k.factorial : ℝ)))
        else 0)
        = ∑' j : ℕ, ENNReal.ofReal ((c : ℝ) ^ (k + 1 + j) / ((k + 1 + j).factorial : ℝ)
            * (u ^ k / (k.factorial : ℝ))) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun j => k + j.1)
        (fun a b h => Subtype.ext (Nat.add_left_cancel h))
        (fun m hm => by
          have hkm : k ≤ m := by
            by_contra hlt; apply hm; exact ite_eq_right hlt
          refine ⟨⟨m - k, fun h0 => ?_⟩, Nat.add_sub_cancel' hkm⟩
          apply hm
          change (if k ≤ m then _ else 0) = 0
          rw [ite_eq_left hkm]
          dsimp only at h0
          rw [show k + 1 + (m - k) = m + 1 by omega] at h0
          exact h0)
        (fun j => by
          rw [ite_eq_left (Nat.le_add_right k j.1), show k + j.1 + 1 = k + 1 + j.1 by omega])
    rw [hshift]
    have hfac_mul : ∀ j : ℕ, (k + 1).factorial * j.factorial ≤ (k + 1 + j).factorial := fun j => by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (k + 1) j)
      have hpos : 1 ≤ (k + 1 + j).choose (k + 1) :=
        Nat.choose_pos (Nat.le_add_right (k + 1) j)
      rw [Nat.add_sub_cancel_left] at hch
      nlinarith
    have h2pow : (2 : ℕ) ^ k ≤ (k + 1).factorial := h2pow_all k
    have hle_j : ∀ j : ℕ,
        ENNReal.ofReal ((c : ℝ) ^ (k + 1 + j) / ((k + 1 + j).factorial : ℝ)
            * (u ^ k / (k.factorial : ℝ)))
          ≤ ENNReal.ofReal ((c : ℝ) * (((c : ℝ) * u / 2) ^ k / (k.factorial : ℝ)))
            * ENNReal.ofReal ((c : ℝ) ^ j / (j.factorial : ℝ)) := fun j => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfacR : ((k + 1).factorial : ℝ) * (j.factorial : ℝ)
          ≤ ((k + 1 + j).factorial : ℝ) := by exact_mod_cast hfac_mul j
      have h2R : (2 : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast h2pow
      have hdiv1 : (c : ℝ) ^ (k + 1 + j) / ((k + 1 + j).factorial : ℝ)
          ≤ (c : ℝ) ^ (k + 1 + j) / (((k + 1).factorial : ℝ) * (j.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfacR
      have hdiv2 : (c : ℝ) ^ (k + 1 + j) / (((k + 1).factorial : ℝ) * (j.factorial : ℝ))
          ≤ (c : ℝ) ^ (k + 1 + j) / ((2 : ℝ) ^ k * (j.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right h2R (by positivity))
      calc (c : ℝ) ^ (k + 1 + j) / ((k + 1 + j).factorial : ℝ) * (u ^ k / (k.factorial : ℝ))
          ≤ (c : ℝ) ^ (k + 1 + j) / ((2 : ℝ) ^ k * (j.factorial : ℝ))
              * (u ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right (hdiv1.trans hdiv2) (by positivity)
        _ = (c : ℝ) * (((c : ℝ) * u / 2) ^ k / (k.factorial : ℝ))
              * ((c : ℝ) ^ j / (j.factorial : ℝ)) := by
            rw [pow_add, pow_succ, div_pow, mul_pow]; ring
    refine (tsum_le_tsum hle_j).trans ?_
    rw [ENNReal.tsum_mul_left]
    have hexp_sum : (∑' j : ℕ, ENNReal.ofReal ((c : ℝ) ^ j / (j.factorial : ℝ)))
        = ENNReal.ofReal (Real.exp (c : ℝ)) := by
      have hs : HasSum (fun j : ℕ => (c : ℝ) ^ j / (j.factorial : ℝ)) (Real.exp (c : ℝ)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (c : ℝ)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs.summable, hs.tsum_eq]
    rw [hexp_sum, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  calc ENNReal.ofReal (Real.exp (-(c : ℝ)) * Real.exp (-u))
        * ∑' k : ℕ, ∑' m : ℕ, (if k ≤ m then
            ENNReal.ofReal ((c : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)
              * (u ^ k / (k.factorial : ℝ)))
          else 0)
      ≤ ENNReal.ofReal (Real.exp (-(c : ℝ)) * Real.exp (-u))
        * ∑' k : ℕ, ENNReal.ofReal ((c : ℝ) * Real.exp (c : ℝ))
            * ENNReal.ofReal (((c : ℝ) * u / 2) ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_right (tsum_le_tsum hinner) _
    _ = ENNReal.ofReal (Real.exp (-(c : ℝ)) * Real.exp (-u))
        * ENNReal.ofReal ((c : ℝ) * Real.exp (c : ℝ))
        * ∑' k : ℕ, ENNReal.ofReal (((c : ℝ) * u / 2) ^ k / (k.factorial : ℝ)) := by
        rw [ENNReal.tsum_mul_left, mul_assoc]
    _ = ENNReal.ofReal ((c : ℝ) * Real.exp (-u + (c : ℝ) * u / 2)) := by
        have hs : HasSum (fun k : ℕ => ((c : ℝ) * u / 2) ^ k / (k.factorial : ℝ))
            (Real.exp ((c : ℝ) * u / 2)) := by
          simpa [Real.exp_eq_exp_ℝ] using
            NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) * u / 2)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hcc : Real.exp (-(c : ℝ)) * Real.exp (c : ℝ) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [Real.exp_add]
        calc Real.exp (-(c : ℝ)) * Real.exp (-u) * ((c : ℝ) * Real.exp (c : ℝ))
              * Real.exp ((c : ℝ) * u / 2)
            = (Real.exp (-(c : ℝ)) * Real.exp (c : ℝ))
              * ((c : ℝ) * (Real.exp (-u) * Real.exp ((c : ℝ) * u / 2))) := by ring
          _ = (c : ℝ) * (Real.exp (-u) * Real.exp ((c : ℝ) * u / 2)) := by rw [hcc, one_mul]

/-- Optimal Chernoff tail for `pauseLaw c unitExp (Ioi u)` whenever `(c : ℝ) < u`. -/
theorem pauseLaw_unitExp_Ioi_le_chernoff (c : ℝ≥0) {u : ℝ} (hcu : (c : ℝ) < u) :
    pauseLaw c unitExp (Set.Ioi u)
      ≤ ENNReal.ofReal (Real.exp (-(Real.sqrt u - Real.sqrt (c : ℝ)) ^ 2)) := by
  have hu_pos : 0 < u := lt_of_le_of_lt c.2 hcu
  by_cases hc0 : (c : ℝ) = 0
  · have hcz : c = 0 := NNReal.eq hc0
    subst hcz; rw [pauseLaw_zero, Measure.dirac_apply' _ measurableSet_Ioi]
    have hnot : (0 : ℝ) ∉ Set.Ioi u := by simp only [Set.mem_Ioi, not_lt]; exact hu_pos.le
    rw [Set.indicator_of_notMem hnot]; exact zero_le
  · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.2 (Ne.symm hc0)
    set r : ℝ := Real.sqrt ((c : ℝ) / u)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hc_pos hu_pos)
    have hr_lt1 : r < 1 := by
      dsimp only [r]; rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hu_pos]; exact hcu
    set θ : ℝ := 1 - r
    have hθ_pos : 0 < θ := sub_pos.mpr hr_lt1
    have hθ_lt1 : θ < 1 := by linarith
    have hmark := mul_meas_ge_le_lintegral₀
      (f := fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x)))
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x))).aemeasurable
      (ENNReal.ofReal (Real.exp (θ * u))) (μ := pauseLaw c unitExp)
    have hsub : Set.Ioi u ⊆ {x : ℝ | ENNReal.ofReal (Real.exp (θ * u))
        ≤ ENNReal.ofReal (Real.exp (θ * x))} := fun x hx =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hθ_pos.le))
    have h1 := (mul_le_mul_right (measure_mono hsub) _).trans hmark
    rw [pauseLaw_unitExp_lintegral_exp_mul c hθ_lt1] at h1
    have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (θ * u)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hdiv : pauseLaw c unitExp (Set.Ioi u)
        ≤ ENNReal.ofReal (Real.exp ((c : ℝ) * θ / (1 - θ)))
          / ENNReal.ofReal (Real.exp (θ * u)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos_e.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rw [mul_comm]; exact h1)
    refine hdiv.trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    congr 2
    have h1mθ : 1 - θ = r := by dsimp only [θ]; ring
    have hr_eq : r = Real.sqrt (c : ℝ) / Real.sqrt u := Real.sqrt_div c.2 u
    have hsu_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hsc_ne : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    rw [h1mθ, show θ = 1 - Real.sqrt (c : ℝ) / Real.sqrt u from by dsimp only [θ]; rw [hr_eq], hr_eq]
    have hsc2 : Real.sqrt (c : ℝ) ^ 2 = (c : ℝ) := Real.sq_sqrt c.2
    have hsu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
    field_simp [hsu_ne, hsc_ne]
    nlinarith [hsc2, hsu2]

/-- Elementary arrival-probability cap `pauseLaw c unitExp (Ioi u) ≤ ofReal c` for all `u ≥ 0`. -/
theorem pauseLaw_unitExp_Ioi_le_self (c : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    pauseLaw c unitExp (Set.Ioi u) ≤ ENNReal.ofReal (c : ℝ) := by
  have : IsProbabilityMeasure (pauseLaw c unitExp) := ⟨pauseLaw_univ c unitExp⟩
  have h0 : pauseLaw c unitExp {0} ≥ ENNReal.ofReal (Real.exp (-(c : ℝ))) := by
    rw [pauseLaw, Measure.sum_apply _ (measurableSet_singleton 0)]
    refine le_trans ?_ (le_tsum (fun n : ℕ => (poissonMeasure c {n} • sumLaw unitExp n) {0}) (0 : ℕ))
    simp [sumLaw, poissonMeasure_singleton]
  have hsub : Set.Ioi u ⊆ ({0} : Set ℝ)ᶜ := fun x hx => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt (lt_of_le_of_lt hu hx)
  have hcompl : pauseLaw c unitExp ({0} : Set ℝ)ᶜ = 1 - pauseLaw c unitExp {0} := by
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]
  calc pauseLaw c unitExp (Set.Ioi u)
      ≤ pauseLaw c unitExp ({0} : Set ℝ)ᶜ := measure_mono hsub
    _ = 1 - pauseLaw c unitExp {0} := hcompl
    _ ≤ 1 - ENNReal.ofReal (Real.exp (-(c : ℝ))) := tsub_le_tsub_left h0 1
    _ = ENNReal.ofReal (1 - Real.exp (-(c : ℝ))) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (c : ℝ) := ENNReal.ofReal_le_ofReal (by
        have h := Real.add_one_le_exp (-(c : ℝ)); linarith)

/-- Unified closed-form survival bound for `pauseLaw c unitExp (Ioi u)` combining the Erlang
small-`c*u` bound (`c * exp(-u + c*u/2)`), optimal Chernoff (`exp(-(√u - √c)²)`), `c`, and `1`. -/
def fpPauseTail (c u : ℝ) : ℝ :=
  min 1 (min c (min (c * Real.exp (-u + c * u / 2))
    (if c < u then Real.exp (-(Real.sqrt u - Real.sqrt c) ^ 2) else 1)))

theorem fpPauseTail_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : 0 ≤ fpPauseTail c u := by
  unfold fpPauseTail
  refine le_min zero_le_one (le_min hc (le_min (mul_nonneg hc (Real.exp_pos _).le) ?_))
  split_ifs
  · exact (Real.exp_pos _).le
  · exact zero_le_one

theorem fpPauseTail_le_one (c u : ℝ) : fpPauseTail c u ≤ 1 := min_le_left _ _

theorem fpPauseTail_mono_c {c₁ c₂ u : ℝ} (hc₁ : 0 ≤ c₁) (h12 : c₁ ≤ c₂) (hu : 0 ≤ u) :
    fpPauseTail c₁ u ≤ fpPauseTail c₂ u := by
  unfold fpPauseTail
  refine min_le_min le_rfl (min_le_min h12 (min_le_min ?_ ?_))
  · refine mul_le_mul h12 (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (hc₁.trans h12)
  · split_ifs with h1 h2
    · refine Real.exp_le_exp.mpr ?_
      have hsq : Real.sqrt c₁ ≤ Real.sqrt c₂ := Real.sqrt_le_sqrt h12
      have hsub1 : 0 ≤ Real.sqrt u - Real.sqrt c₂ := sub_nonneg.mpr (Real.sqrt_le_sqrt h2.le)
      have hsub2 : Real.sqrt u - Real.sqrt c₂ ≤ Real.sqrt u - Real.sqrt c₁ := by linarith
      nlinarith
    · exact Real.exp_le_one_iff.mpr (by nlinarith)
    · exfalso; linarith
    · exact le_rfl

theorem fpPauseTail_anti_u {c u₁ u₂ : ℝ} (hc : 0 ≤ c) (hu₁ : 0 ≤ u₁) (h12 : u₁ ≤ u₂) :
    fpPauseTail c u₂ ≤ fpPauseTail c u₁ := by
  by_cases hc2 : c ≤ 2
  · unfold fpPauseTail
    refine min_le_min le_rfl (min_le_min le_rfl (min_le_min ?_ ?_))
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc
    · split_ifs with h2 h1
      · refine Real.exp_le_exp.mpr ?_
        have hsq : Real.sqrt u₁ ≤ Real.sqrt u₂ := Real.sqrt_le_sqrt h12
        have hsub1 : 0 ≤ Real.sqrt u₁ - Real.sqrt c := sub_nonneg.mpr (Real.sqrt_le_sqrt h1.le)
        nlinarith
      · exact Real.exp_le_one_iff.mpr (by nlinarith)
      · exfalso; linarith
      · exact le_rfl
  · push Not at hc2
    -- When `c > 2`, `1 < c` and `1 < c * exp(-u + c*u/2)` for all `u ≥ 0`, so `fpPauseTail` is
    -- just `min 1 (if c < u then exp(-(√u - √c)²) else 1)`.
    have hgt1 : ∀ {u : ℝ}, 0 ≤ u → 1 ≤ c * Real.exp (-u + c * u / 2) := fun {u} hu => by
      have hexp : 1 ≤ Real.exp (-u + c * u / 2) := Real.one_le_exp (by nlinarith)
      nlinarith
    have hrew : ∀ {u : ℝ}, 0 ≤ u →
        fpPauseTail c u = if c < u then Real.exp (-(Real.sqrt u - Real.sqrt c) ^ 2) else 1 := fun {u} hu => by
      unfold fpPauseTail
      have h1 : min (c * Real.exp (-u + c * u / 2))
          (if c < u then Real.exp (-(Real.sqrt u - Real.sqrt c) ^ 2) else 1)
          = if c < u then Real.exp (-(Real.sqrt u - Real.sqrt c) ^ 2) else 1 := by
        refine min_eq_right ?_
        split_ifs
        · exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (hgt1 hu)
        · exact hgt1 hu
      rw [h1]
      have hle1 : (if c < u then Real.exp (-(Real.sqrt u - Real.sqrt c) ^ 2) else 1) ≤ 1 := by
        split_ifs
        · exact Real.exp_le_one_iff.mpr (by nlinarith)
        · exact le_rfl
      rw [min_eq_right (hle1.trans (by linarith)), min_eq_right hle1]
    rw [hrew hu₁, hrew (hu₁.trans h12)]
    split_ifs with h2 h1
    · refine Real.exp_le_exp.mpr ?_
      have hsq : Real.sqrt u₁ ≤ Real.sqrt u₂ := Real.sqrt_le_sqrt h12
      have hsub1 : 0 ≤ Real.sqrt u₁ - Real.sqrt c := sub_nonneg.mpr (Real.sqrt_le_sqrt h1.le)
      nlinarith
    · exact Real.exp_le_one_iff.mpr (by nlinarith)
    · exfalso; linarith
    · exact le_rfl

/-- Master survival bound for `pauseLaw c unitExp (Ioi u)` using `fpPauseTail`. -/
theorem pauseLaw_unitExp_Ioi_le_fpPauseTail (c : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    pauseLaw c unitExp (Set.Ioi u) ≤ ENNReal.ofReal (fpPauseTail (c : ℝ) u) := by
  have : IsProbabilityMeasure (pauseLaw c unitExp) := ⟨pauseLaw_univ c unitExp⟩
  unfold fpPauseTail
  simp only [ofReal_min_eq]
  refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    (le_min (pauseLaw_unitExp_Ioi_le_self c hu)
      (le_min (pauseLaw_unitExp_Ioi_le_exp_half c hu) ?_))
  split_ifs with hcu
  · exact pauseLaw_unitExp_Ioi_le_chernoff c hcu
  · rw [ENNReal.ofReal_one]; exact prob_le_one

/-- Continuity of `fpPauseTail c` in `u` for any `0 ≤ c`. -/
theorem continuous_fpPauseTail_u {c : ℝ} (_hc : 0 ≤ c) : Continuous (fpPauseTail c) := by
  have hrew : (fun v : ℝ => if c < v then Real.exp (-(Real.sqrt v - Real.sqrt c) ^ 2) else 1)
      = fun v => Real.exp (-(max 0 (Real.sqrt v - Real.sqrt c)) ^ 2) := by
    funext v
    by_cases hcv : c < v
    · rw [ite_eq_left hcv, max_eq_right (sub_nonneg.mpr (Real.sqrt_le_sqrt hcv.le))]
    · rw [ite_eq_right hcv, max_eq_left (sub_nonpos.mpr (Real.sqrt_le_sqrt (not_lt.mp hcv)))]; simp
  have hfp : fpPauseTail c = fun v =>
      min 1 (min c (min (c * Real.exp (-v + c * v / 2))
        (Real.exp (-(max 0 (Real.sqrt v - Real.sqrt c)) ^ 2)))) := by
    funext v; unfold fpPauseTail; rw [congrFun hrew v]
  rw [hfp]; fun_prop

/-- Closed-interval survival bound `pauseLaw c unitExp (Ici u) ≤ ofReal (fpPauseTail c u)` for all
`0 < u`. -/
theorem pauseLaw_unitExp_Ici_le_fpPauseTail (c : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    pauseLaw c unitExp (Set.Ici u) ≤ ENNReal.ofReal (fpPauseTail (c : ℝ) u) := by
  have hcont : Continuous fun v : ℝ => ENNReal.ofReal (fpPauseTail (c : ℝ) v) :=
    ENNReal.continuous_ofReal.comp (continuous_fpPauseTail_u c.2)
  have htend : Tendsto (fun n : ℕ => u * ((n : ℝ) / ((n : ℝ) + 1))) atTop (nhds u) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : (fun n : ℕ => u * ((n : ℝ) / ((n : ℝ) + 1)))
        = fun n : ℕ => u * (1 - 1 / ((n : ℝ) + 1)) := by
      funext n; have hp : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp]; ring
    rw [h2]; simpa [sub_zero, mul_one] using tendsto_const_nhds.mul h1
  refine ge_of_tendsto (hcont.tendsto u |>.comp htend) (Eventually.of_forall fun n => ?_)
  have hlt : u * ((n : ℝ) / ((n : ℝ) + 1)) < u := by
    have h1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  exact (measure_mono (Set.Ici_subset_Ioi.mpr hlt)).trans
    (pauseLaw_unitExp_Ioi_le_fpPauseTail c (by positivity))

/-- Helper: sum of independent `pauseLaw (c m) unitExp` variables over a `Finset` has law
`pauseLaw (∑ m ∈ S, c m) unitExp`. -/
private theorem hasLaw_finset_sum_pauseLaw {Ω ι : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] [DecidableEq ι] (S : Finset ι)
    {Y : ι → Ω → ℝ} {c : ι → ℝ≥0}
    (hY_ind : iIndepFun Y μΩ)
    (hY_m : ∀ m, Measurable (Y m))
    (hY_law : ∀ m ∈ S, HasLaw (Y m) (pauseLaw (c m) unitExp) μΩ) :
    HasLaw (fun ω => ∑ m ∈ S, Y m ω) (pauseLaw (∑ m ∈ S, c m) unitExp) μΩ := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, pauseLaw_zero]
      refine ⟨aemeasurable_const, ?_⟩
      rw [Measure.map_const, measure_univ, one_smul]
  | @insert a s ha ih =>
      have hih := ih (fun m hm => hY_law m (Finset.mem_insert_of_mem hm))
      have ha_law := hY_law a (Finset.mem_insert_self a s)
      have hms : Measurable fun ω => ∑ m ∈ s, Y m ω := Finset.measurable_sum s fun m _ => hY_m m
      have hind_as : IndepFun (Y a) (fun ω => ∑ m ∈ s, Y m ω) μΩ := by
        have h1 := hY_ind.indepFun_finset {a} s (Finset.disjoint_singleton_left.mpr ha) hY_m
        have hm1 : Measurable (fun g : ({a} : Finset ι) → ℝ => g ⟨a, Finset.mem_singleton_self a⟩) :=
          measurable_pi_apply _
        have hm2 : Measurable (fun g : s → ℝ => ∑ i : s, g i) :=
          Finset.measurable_sum _ fun i _ => measurable_pi_apply i
        have hcomp := h1.comp hm1 hm2
        have heq1 : Y a = (fun g : ({a} : Finset ι) → ℝ => g ⟨a, Finset.mem_singleton_self a⟩)
            ∘ fun ω (i : ({a} : Finset ι)) => Y i.1 ω := rfl
        have heq2 : (fun ω => ∑ m ∈ s, Y m ω)
            = (fun g : s → ℝ => ∑ i : s, g i) ∘ fun ω (i : s) => Y i.1 ω :=
          funext fun ω => (Finset.sum_attach s (fun i => Y i ω)).symm
        rw [heq1, heq2]; exact hcomp
      refine ⟨(Finset.measurable_sum _ fun m _ => hY_m m).aemeasurable, ?_⟩
      have heq : (fun ω => ∑ m ∈ insert a s, Y m ω) = Y a + (fun ω => ∑ m ∈ s, Y m ω) := by
        funext ω; exact Finset.sum_insert ha
      rw [heq, hind_as.map_add_eq_map_conv_map (hY_m a) hms, ha_law.map_eq, hih.map_eq,
        Finset.sum_insert ha, pauseLaw_add_eq_conv]

/-- **Two-phase `fpPauseTail` tail bound for `switchedCoxRaw` increments
(`switchedCoxRaw_sub_twoPhase_tail_le`):**
splits `raw ω t - raw ω s` with arbitrary weight `α ∈ (0, 1)` into fast phase (`≤ m₁_max * P₁`)
and slow phase (`≤ m₂_max * P₂`) and applies `fpPauseTail` to each phase independently! -/
theorem switchedCoxRaw_sub_twoPhase_tail_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (_hm₁ : ∀ m, 0 ≤ mean₁ m) (_hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {s t B α m₁_max m₂_max Λ₁_cap Λ₂_cap : ℝ}
    (hst : s ≤ t) (hB : 0 ≤ B) (hα0 : 0 < α) (hα1 : α < 1)
    (hm₁_max : 0 < m₁_max) (hm₂_max : 0 < m₂_max)
    (hΛ₁_nn : 0 ≤ Λ₁_cap) (hΛ₂_nn : 0 ≤ Λ₂_cap)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      mean₁ m ≤ m₁_max ∧ mean₂ m ≤ m₂_max)
    (hΛ₁_le : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
        (regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s) ≤ Λ₁_cap)
    (hΛ₂_le : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
        (regimeCumIntensity sw lamSw rate₂ m t - regimeCumIntensity sw lamSw rate₂ m s) ≤ Λ₂_cap) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | B < raw ω t - raw ω s}
      ≤ ENNReal.ofReal (fpPauseTail Λ₁_cap ((1 - α) * B / m₁_max)
          + fpPauseTail Λ₂_cap (α * B / m₂_max)) := by
  intro raw
  set S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
  let I₁ := regimeCumIntensity sw lamSw rate₁
  let I₂ := regimeCumIntensity sw lamSw rate₂
  let P₁ : ℤ → Ω → ℝ := fun m ω => pausedPath (cell₁ ω m) (I₁ m t) - pausedPath (cell₁ ω m) (I₁ m s)
  let P₂ : ℤ → Ω → ℝ := fun m ω => pausedPath (cell₂ ω m) (I₂ m t) - pausedPath (cell₂ ω m) (I₂ m s)
  have hI₁_le : ∀ m, I₁ m s ≤ I₁ m t := fun m =>
    regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst
  have hI₂_le : ∀ m, I₂ m s ≤ I₂ m t := fun m =>
    regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst
  have hP₁_nn : ∀ m ω, 0 ≤ P₁ m ω := fun m ω =>
    sub_nonneg.mpr (pausedPath_monotone _ (hI₁_le m))
  have hP₂_nn : ∀ m ω, 0 ≤ P₂ m ω := fun m ω =>
    sub_nonneg.mpr (pausedPath_monotone _ (hI₂_le m))
  have hcov : {ω | B < raw ω t - raw ω s}
      ⊆ {ω | (1 - α) * B / m₁_max < ∑ m ∈ S, P₁ m ω}
        ∪ {ω | α * B / m₂_max < ∑ m ∈ S, P₂ m ω} := fun ω hgt => by
    change B < raw ω t - raw ω s at hgt
    rw [switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl] at hgt
    have hle : ∑ m ∈ S, (mean₁ m * P₁ m ω + mean₂ m * P₂ m ω)
        ≤ m₁_max * (∑ m ∈ S, P₁ m ω) + m₂_max * (∑ m ∈ S, P₂ m ω) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      exact add_le_add
        (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hmean_le m hm).1 (hP₁_nn m ω))
        (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hmean_le m hm).2 (hP₂_nn m ω))
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have h1 := (le_div_iff₀ hm₁_max).mp hnot.1
    have h2 := (le_div_iff₀ hm₂_max).mp hnot.2
    linarith [show (1 - α) * B + α * B = B by ring]
  have hP₁_ind : iIndepFun P₁ μΩ := by
    have h0 := hind.precomp (g := fun m : ℤ => ((0 : Fin 2), m)) (fun _ _ h => (Prod.mk.inj h).2)
    have h1 := h0.comp (fun m (c : Cells) => pausedPath c (I₁ m t) - pausedPath c (I₁ m s))
      (fun m => (measurable_pausedPath _).sub (measurable_pausedPath _))
    exact h1.congr fun m => Eventually.of_forall fun ω => by simp [P₁]
  have hP₂_ind : iIndepFun P₂ μΩ := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h0 := hind.precomp (g := fun m : ℤ => ((1 : Fin 2), m)) (fun _ _ h => (Prod.mk.inj h).2)
    have h1 := h0.comp (fun m (c : Cells) => pausedPath c (I₂ m t) - pausedPath c (I₂ m s))
      (fun m => (measurable_pausedPath _).sub (measurable_pausedPath _))
    exact h1.congr fun m => Eventually.of_forall fun ω => by simp [P₂, h10]
  have hP₁_law : ∀ m ∈ S, HasLaw (P₁ m) (pauseLaw (Real.toNNReal (I₁ m t - I₁ m s)) unitExp) μΩ :=
    fun m _ => by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero (hI₁_le m)
      rw [NNReal.coe_one, one_mul] at h; exact h.comp (hlaw₁ m)
  have hP₂_law : ∀ m ∈ S, HasLaw (P₂ m) (pauseLaw (Real.toNNReal (I₂ m t - I₂ m s)) unitExp) μΩ :=
    fun m _ => by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero (hI₂_le m)
      rw [NNReal.coe_one, one_mul] at h; exact h.comp (hlaw₂ m)
  have hP₁_m : ∀ m, Measurable (P₁ m) := fun m =>
    ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp (hcell₁_m m)
  have hP₂_m : ∀ m, Measurable (P₂ m) := fun m =>
    ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp (hcell₂_m m)
  have hsum₁_law := hasLaw_finset_sum_pauseLaw S hP₁_ind hP₁_m hP₁_law
  have hsum₂_law := hasLaw_finset_sum_pauseLaw S hP₂_ind hP₂_m hP₂_law
  have hc₁_le : ((∑ m ∈ S, Real.toNNReal (I₁ m t - I₁ m s) : ℝ≥0) : ℝ) ≤ Λ₁_cap := by
    push_cast
    have heq : ∑ m ∈ S, (Real.toNNReal (I₁ m t - I₁ m s) : ℝ) = ∑ m ∈ S, (I₁ m t - I₁ m s) :=
      Finset.sum_congr rfl fun m _ => Real.coe_toNNReal _ (sub_nonneg.mpr (hI₁_le m))
    rw [heq]; exact hΛ₁_le
  have hc₂_le : ((∑ m ∈ S, Real.toNNReal (I₂ m t - I₂ m s) : ℝ≥0) : ℝ) ≤ Λ₂_cap := by
    push_cast
    have heq : ∑ m ∈ S, (Real.toNNReal (I₂ m t - I₂ m s) : ℝ) = ∑ m ∈ S, (I₂ m t - I₂ m s) :=
      Finset.sum_congr rfl fun m _ => Real.coe_toNNReal _ (sub_nonneg.mpr (hI₂_le m))
    rw [heq]; exact hΛ₂_le
  have hu₁_nn : 0 ≤ (1 - α) * B / m₁_max := div_nonneg (mul_nonneg (by linarith) hB) hm₁_max.le
  have hu₂_nn : 0 ≤ α * B / m₂_max := div_nonneg (mul_nonneg hα0.le hB) hm₂_max.le
  refine (measure_mono hcov).trans ((measure_union_le (μ := μΩ) _ _).trans ?_)
  have h1 : μΩ {ω | (1 - α) * B / m₁_max < ∑ m ∈ S, P₁ m ω}
      ≤ ENNReal.ofReal (fpPauseTail Λ₁_cap ((1 - α) * B / m₁_max)) := by
    have hpre : {ω | (1 - α) * B / m₁_max < ∑ m ∈ S, P₁ m ω}
        = (fun ω => ∑ m ∈ S, P₁ m ω) ⁻¹' Set.Ioi ((1 - α) * B / m₁_max) := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hsum₁_law.aemeasurable measurableSet_Ioi,
      hsum₁_law.map_eq]
    exact (pauseLaw_unitExp_Ioi_le_fpPauseTail _ hu₁_nn).trans
      (ENNReal.ofReal_le_ofReal (fpPauseTail_mono_c (NNReal.coe_nonneg _) hc₁_le hu₁_nn))
  have h2 : μΩ {ω | α * B / m₂_max < ∑ m ∈ S, P₂ m ω}
      ≤ ENNReal.ofReal (fpPauseTail Λ₂_cap (α * B / m₂_max)) := by
    have hpre : {ω | α * B / m₂_max < ∑ m ∈ S, P₂ m ω}
        = (fun ω => ∑ m ∈ S, P₂ m ω) ⁻¹' Set.Ioi (α * B / m₂_max) := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hsum₂_law.aemeasurable measurableSet_Ioi,
      hsum₂_law.map_eq]
    exact (pauseLaw_unitExp_Ioi_le_fpPauseTail _ hu₂_nn).trans
      (ENNReal.ofReal_le_ofReal (fpPauseTail_mono_c (NNReal.coe_nonneg _) hc₂_le hu₂_nn))
  rw [ENNReal.ofReal_add (fpPauseTail_nonneg hΛ₁_nn _) (fpPauseTail_nonneg hΛ₂_nn _)]
  exact add_le_add h1 h2

/-- Closed-threshold (`B ≤ raw t - raw s`) version of `switchedCoxRaw_sub_twoPhase_tail_le`
for any `0 < B`. -/
theorem switchedCoxRaw_sub_twoPhase_tail_le_ge {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {s t B α m₁_max m₂_max Λ₁_cap Λ₂_cap : ℝ}
    (hst : s ≤ t) (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1)
    (hm₁_max : 0 < m₁_max) (hm₂_max : 0 < m₂_max)
    (hΛ₁_nn : 0 ≤ Λ₁_cap) (hΛ₂_nn : 0 ≤ Λ₂_cap)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      mean₁ m ≤ m₁_max ∧ mean₂ m ≤ m₂_max)
    (hΛ₁_le : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
        (regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s) ≤ Λ₁_cap)
    (hΛ₂_le : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
        (regimeCumIntensity sw lamSw rate₂ m t - regimeCumIntensity sw lamSw rate₂ m s) ≤ Λ₂_cap) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | B ≤ raw ω t - raw ω s}
      ≤ ENNReal.ofReal (fpPauseTail Λ₁_cap ((1 - α) * B / m₁_max)
          + fpPauseTail Λ₂_cap (α * B / m₂_max)) := by
  intro raw
  have hcont : Continuous fun B' : ℝ => ENNReal.ofReal
      (fpPauseTail Λ₁_cap ((1 - α) * B' / m₁_max) + fpPauseTail Λ₂_cap (α * B' / m₂_max)) :=
    ENNReal.continuous_ofReal.comp
      (((continuous_fpPauseTail_u hΛ₁_nn).comp (by fun_prop)).add
        ((continuous_fpPauseTail_u hΛ₂_nn).comp (by fun_prop)))
  have htend : Tendsto (fun n : ℕ => B * ((n : ℝ) / ((n : ℝ) + 1))) atTop (nhds B) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : (fun n : ℕ => B * ((n : ℝ) / ((n : ℝ) + 1)))
        = fun n : ℕ => B * (1 - 1 / ((n : ℝ) + 1)) := by
      funext n; have hp : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp]; ring
    rw [h2]; simpa [sub_zero, mul_one] using tendsto_const_nhds.mul h1
  refine ge_of_tendsto (hcont.tendsto B |>.comp htend) (Eventually.of_forall fun n => ?_)
  have hlt : B * ((n : ℝ) / ((n : ℝ) + 1)) < B := by
    have h1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  refine (measure_mono (show {ω | B ≤ raw ω t - raw ω s}
      ⊆ {ω | B * ((n : ℝ) / ((n : ℝ) + 1)) < raw ω t - raw ω s} from
      fun ω hω => lt_of_lt_of_le hlt hω)).trans ?_
  exact switchedCoxRaw_sub_twoPhase_tail_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
    hm₁ hm₂ hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ hst (by positivity) hα0 hα1 hm₁_max hm₂_max
    hΛ₁_nn hΛ₂_nn hmean_le hΛ₁_le hΛ₂_le

end PauseLawExactTail

/-! ## Section 2: Deterministic Cox Dirty-Slot Decomposition & Independent Tail Convolution -/

section CoxDirtySlotsAndIndepConv

/-- Sufficient condition for a Cox-quiet closed interval `[t₀, t₁]`:
if `backlog X t₀ = 0` and `X t₁ = X t₀`, then `backlog X u = 0` for all `u ∈ [t₀, t₁]`. -/
theorem backlog_eq_zero_on_Icc_of_start_and_no_jump {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    {t₀ t₁ : Time} (_h01 : t₀ ≤ t₁) (hbl0 : backlog X t₀ = 0) (hno : X t₁ = X t₀) :
    ∀ u ∈ Set.Icc t₀ t₁, backlog X u = 0 := by
  intro u ⟨h0u, hu1⟩
  have hXu : X u = X t₀ := le_antisymm ((hm hu1).trans_eq hno) (hm h0u)
  have hbl_u := isBacklog_backlog ht hm u
  have hbl_0 := isBacklog_backlog ht hm t₀
  refine le_antisymm ?_ (backlog_nonneg X u)
  refine hbl_u.2 fun y ⟨s, hsu, hy⟩ => ?_
  rw [hy]
  by_cases hs0 : t₀ ≤ s
  · have hXs : X s = X t₀ := le_antisymm ((hm (hsu.trans hu1)).trans_eq hno) (hm hs0)
    linarith
  · push Not at hs0
    have h0s : X t₀ - X s - (t₀ - s) ≤ backlog X t₀ := hbl_0.1 ⟨s, hs0.le, rfl⟩
    linarith

/-- One-step Lindley recursion upper bound for any monotone tame path `X` and `s₁ ≤ s₂`:
`backlog X s₂ ≤ max 0 (backlog X s₁ - (s₂ - s₁)) + (X s₂ - X s₁)`. -/
theorem cox_backlog_step_le {X : Time → ℝ} (ht : Tame X) (hm : Monotone X) {s₁ s₂ : Time} (_h12 : s₁ ≤ s₂) :
    backlog X s₂ ≤ max 0 (backlog X s₁ - (s₂ - s₁)) + (X s₂ - X s₁) := by
  have hbl1 := isBacklog_backlog ht hm s₁
  have hbl2 := isBacklog_backlog ht hm s₂
  refine hbl2.2 fun y ⟨u, hu2, hy⟩ => ?_
  rw [hy]
  by_cases hu1 : s₁ ≤ u
  · have h1 : X s₂ - X u - (s₂ - u) ≤ X s₂ - X s₁ := by linarith [hm hu1]
    linarith [le_max_left (0 : ℝ) (backlog X s₁ - (s₂ - s₁))]
  · push Not at hu1
    have h1 : X s₁ - X u - (s₁ - u) ≤ backlog X s₁ := hbl1.1 ⟨u, hu1.le, rfl⟩
    have h2 : backlog X s₁ - (s₂ - s₁) ≤ max 0 (backlog X s₁ - (s₂ - s₁)) := le_max_right _ _
    linarith

/-- **Deterministic carryover telescoping inequality (`cox_carryover_card_mul_le`):**
for any monotone tame `X`, `K : ℕ`, grid `s : ℕ → Time` with `α ≤ s (k + 1) - s k` (`0 < α`),
`#{k < K | α < backlog X (s k)} * α ≤ backlog X (s 0) + (X (s K) - X (s 0))`. -/
theorem cox_carryover_card_mul_le {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    {s : ℕ → Time} {α : ℝ} (hα : 0 < α) :
    ∀ K : ℕ, (∀ k < K, α ≤ s (k + 1) - s k) →
      (((Finset.range K).filter fun k => α < backlog X (s k)).card : ℝ) * α
        + backlog X (s K) ≤ backlog X (s 0) + (X (s K) - X (s 0))
  | 0, _ => by simp
  | K + 1, hstep => by
      have ih := cox_carryover_card_mul_le ht hm hα K (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
      have hK := hstep K (Nat.lt_succ_self K)
      have hle : s K ≤ s (K + 1) := by linarith
      have hst := cox_backlog_step_le ht hm hle
      have hfil : ((Finset.range (K + 1)).filter fun k => α < backlog X (s k)).card
          = ((Finset.range K).filter fun k => α < backlog X (s k)).card
            + if α < backlog X (s K) then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp)]
        · simp
      rw [hfil]; push_cast
      by_cases hgt : α < backlog X (s K)
      · rw [ite_eq_left hgt]
        have hmax : max 0 (backlog X (s K) - (s (K + 1) - s K)) ≤ backlog X (s K) - α :=
          max_le (by linarith) (by linarith)
        linarith
      · rw [ite_eq_right hgt]
        have hmax : max 0 (backlog X (s K) - (s (K + 1) - s K)) ≤ backlog X (s K) :=
          max_le (backlog_nonneg X _) (by linarith)
        linarith

/-- **Exact 3-way dirty-slot decomposition (`cox_dirty_slots_le`):**
for any monotone tame `X`, `M : ℕ`, `a : Time`, `0 < Δ`, and grid `t k = a + k * Δ`, the number of
slots `k < M` with `0 < backlog X (t k) ∨ 0 < X (t (k + 1)) - X (t k)` is bounded by
`D_past + D_fut`, where:
- `D_past = (if 0 < backlog X a then 1 else 0) + ⌈backlog X a / Δ⌉₊` (depends ONLY on `(-∞, a]`),
- `D_fut = 2 * #{k < M | 0 < X (t (k + 1)) - X (t k)} + ⌊(X (t M) - X a) / Δ⌋₊`
  (depends ONLY on `(a, a + M * Δ]`). -/
theorem cox_dirty_slots_le {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    (a : Time) {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) :
    let t : ℕ → Time := fun k => a + (k : ℝ) * Δ
    let S_dirty := (Finset.range M).filter fun k => 0 < backlog X (t k) ∨ 0 < X (t (k + 1)) - X (t k)
    let S_arr := (Finset.range M).filter fun k => 0 < X (t (k + 1)) - X (t k)
    S_dirty.card
      ≤ ((if 0 < backlog X a then 1 else 0) + ⌈backlog X a / Δ⌉₊)
        + (2 * S_arr.card + ⌊(X (t M) - X a) / Δ⌋₊) := by
  intro t S_dirty S_arr
  let S_carry := (Finset.range M).filter fun k => X (t (k + 1)) = X (t k) ∧ Δ < backlog X (t k)
  let S_drain := (Finset.range M).filter fun k =>
    X (t (k + 1)) = X (t k) ∧ 0 < backlog X (t k) ∧ backlog X (t k) ≤ Δ
  have hsub_union : S_dirty ⊆ S_arr ∪ (S_carry ∪ S_drain) := fun k hk => by
    obtain ⟨hkM, hdir⟩ := Finset.mem_filter.mp hk
    have hle : t k ≤ t (k + 1) := by dsimp only [t]; push_cast; linarith
    by_cases harr : 0 < X (t (k + 1)) - X (t k)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkM, harr⟩)
    · have hxeq : X (t (k + 1)) = X (t k) := le_antisymm (by linarith) (hm hle)
      have hbl_pos : 0 < backlog X (t k) := hdir.resolve_right harr
      refine Finset.mem_union_right _ ?_
      by_cases hgt : Δ < backlog X (t k)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkM, hxeq, hgt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkM, hxeq, hbl_pos, not_lt.mp hgt⟩)
  have hcard_le : S_dirty.card ≤ S_arr.card + S_carry.card + S_drain.card := by
    calc S_dirty.card
        ≤ (S_arr ∪ (S_carry ∪ S_drain)).card := Finset.card_le_card hsub_union
      _ ≤ S_arr.card + (S_carry ∪ S_drain).card := Finset.card_union_le _ _
      _ ≤ S_arr.card + (S_carry.card + S_drain.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S_arr.card + S_carry.card + S_drain.card := by omega
  -- Potential-function induction for `S_drain.card`:
  have hdrain_ind : ∀ n : ℕ,
      ((Finset.range n).filter fun k =>
          X (t (k + 1)) = X (t k) ∧ 0 < backlog X (t k) ∧ backlog X (t k) ≤ Δ).card
        + (if 0 < backlog X (t n) then 1 else 0)
      ≤ (if 0 < backlog X (t 0) then 1 else 0)
        + ((Finset.range n).filter fun k => 0 < X (t (k + 1)) - X (t k)).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hle : t n ≤ t (n + 1) := by dsimp only [t]; push_cast; linarith
        have hdt : t (n + 1) - t n = Δ := by dsimp only [t]; push_cast; ring
        have hstep := cox_backlog_step_le ht hm hle
        rw [hdt] at hstep
        have hd_step : ((Finset.range (n + 1)).filter fun k =>
              X (t (k + 1)) = X (t k) ∧ 0 < backlog X (t k) ∧ backlog X (t k) ≤ Δ).card
            = ((Finset.range n).filter fun k =>
                X (t (k + 1)) = X (t k) ∧ 0 < backlog X (t k) ∧ backlog X (t k) ≤ Δ).card
              + if X (t (n + 1)) = X (t n) ∧ 0 < backlog X (t n) ∧ backlog X (t n) ≤ Δ
                then 1 else 0 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with h
          · rw [Finset.card_insert_of_notMem (by simp)]
          · simp
        have ha_step : ((Finset.range (n + 1)).filter fun k => 0 < X (t (k + 1)) - X (t n)).card
            = ((Finset.range (n + 1)).filter fun k => 0 < X (t (k + 1)) - X (t n)).card := rfl
        have ha_step' : ((Finset.range (n + 1)).filter fun k => 0 < X (t (k + 1)) - X (t k)).card
            = ((Finset.range n).filter fun k => 0 < X (t (k + 1)) - X (t k)).card
              + if 0 < X (t (n + 1)) - X (t n) then 1 else 0 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with h
          · rw [Finset.card_insert_of_notMem (by simp)]
          · simp
        rw [hd_step, ha_step']
        set cd := ((Finset.range n).filter fun k =>
          X (t (k + 1)) = X (t k) ∧ 0 < backlog X (t k) ∧ backlog X (t k) ≤ Δ).card
        set ca := ((Finset.range n).filter fun k => 0 < X (t (k + 1)) - X (t k)).card
        set i0 := if 0 < backlog X (t 0) then (1 : ℕ) else 0
        change cd + (if 0 < backlog X (t n) then 1 else 0) ≤ i0 + ca at ih
        by_cases harr : 0 < X (t (n + 1)) - X (t n)
        · have hnotd : ¬ (X (t (n + 1)) = X (t n) ∧ 0 < backlog X (t n) ∧ backlog X (t n) ≤ Δ) :=
            fun h => by linarith [h.1]
          rw [ite_eq_right hnotd, ite_eq_left harr]
          split_ifs at ih ⊢ <;> omega
        · have hxeq : X (t (n + 1)) = X (t n) := le_antisymm (by linarith) (hm hle)
          rw [ite_eq_right harr]
          by_cases hbl0 : 0 < backlog X (t n)
          · by_cases hleD : backlog X (t n) ≤ Δ
            · have hbl1 : ¬ 0 < backlog X (t (n + 1)) := by
                have hmax : max 0 (backlog X (t n) - Δ) = 0 := max_eq_left (by linarith)
                rw [hmax, hxeq, sub_self, add_zero] at hstep; linarith
              rw [ite_eq_left ⟨hxeq, hbl0, hleD⟩, ite_eq_right hbl1]
              rw [ite_eq_left hbl0] at ih; omega
            · have hnotd : ¬ (X (t (n + 1)) = X (t n) ∧ 0 < backlog X (t n) ∧ backlog X (t n) ≤ Δ) :=
                fun h => hleD h.2.2
              rw [ite_eq_right hnotd]; rw [ite_eq_left hbl0] at ih
              split_ifs <;> omega
          · have hnotd : ¬ (X (t (n + 1)) = X (t n) ∧ 0 < backlog X (t n) ∧ backlog X (t n) ≤ Δ) :=
              fun h => hbl0 h.2.1
            have hbl1 : ¬ 0 < backlog X (t (n + 1)) := by
              have hbn : backlog X (t n) = 0 := le_antisymm (not_lt.mp hbl0) (backlog_nonneg X _)
              have hmax : max 0 (backlog X (t n) - Δ) = 0 := max_eq_left (by linarith)
              rw [hmax, hxeq, sub_self, add_zero] at hstep; linarith
            rw [ite_eq_right hnotd, ite_eq_right hbl1]; rw [ite_eq_right hbl0] at ih; omega
  have hdrain_le : S_drain.card ≤ (if 0 < backlog X a then 1 else 0) + S_arr.card := by
    have h1 := hdrain_ind M
    have ht0 : t 0 = a := by dsimp only [t]; simp
    rw [ht0] at h1
    exact le_trans (Nat.le_add_right _ _) h1
  -- Carryover count bound via `cox_carryover_card_mul_le`:
  have hcarry_le : S_carry.card ≤ ⌈backlog X a / Δ⌉₊ + ⌊(X (t M) - X a) / Δ⌋₊ := by
    have hsub_c : S_carry ⊆ (Finset.range M).filter fun k => Δ < backlog X (t k) := fun k hk => by
      obtain ⟨hkM, _, hgt⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hkM, hgt⟩
    have htel := cox_carryover_card_mul_le ht hm hΔ M (s := t) (fun k _ => by
      dsimp only [t]; push_cast; linarith)
    have ht0 : t 0 = a := by dsimp only [t]; simp
    rw [ht0] at htel
    have hcard_c : (S_carry.card : ℝ) * Δ ≤ backlog X a + (X (t M) - X a) := by
      have h1 : (S_carry.card : ℝ) ≤ (((Finset.range M).filter fun k => Δ < backlog X (t k)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_c
      have h2 := mul_le_mul_of_nonneg_right h1 hΔ.le
      linarith [backlog_nonneg X (t M)]
    have hdiv : (S_carry.card : ℝ) ≤ backlog X a / Δ + (X (t M) - X a) / Δ := by
      rw [← add_div, le_div_iff₀ hΔ]; exact hcard_c
    have hceil : backlog X a / Δ ≤ (⌈backlog X a / Δ⌉₊ : ℝ) := Nat.le_ceil _
    have hle_sum : (S_carry.card : ℝ) ≤ (⌈backlog X a / Δ⌉₊ : ℝ) + (X (t M) - X a) / Δ := by
      linarith
    have hnn_rhs : 0 ≤ (X (t M) - X a) / Δ :=
      div_nonneg (sub_nonneg.mpr (hm (by dsimp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) M]))) hΔ.le
    by_cases hlt_c : S_carry.card ≤ ⌈backlog X a / Δ⌉₊
    · exact le_trans hlt_c (Nat.le_add_right _ _)
    · push Not at hlt_c
      have hdiff : ((S_carry.card - ⌈backlog X a / Δ⌉₊ : ℕ) : ℝ) ≤ (X (t M) - X a) / Δ := by
        rw [Nat.cast_sub hlt_c.le]; linarith
      have hfl : S_carry.card - ⌈backlog X a / Δ⌉₊ ≤ ⌊(X (t M) - X a) / Δ⌋₊ :=
        Nat.le_floor hdiff
      omega
  omega

/-- **Exact `ℕ`-valued independent tail convolution (`indep_add_ge_prob_le`):**
for any independent measurable `U, V : Ω → ℕ` and threshold `B : ℕ`,
`P {B ≤ U + V} ≤ P {B ≤ U} + ∑ j ∈ Icc 1 (B - 1), P {B - j ≤ U} * P {j ≤ V} + P {B ≤ V}`. -/
theorem indep_add_ge_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℕ} (hind : IndepFun U V P) (_hUm : Measurable U) (_hVm : Measurable V) (B : ℕ) :
    P {ω | B ≤ U ω + V ω}
      ≤ P {ω | B ≤ U ω}
        + (∑ j ∈ Finset.Icc 1 (B - 1), P {ω | B - j ≤ U ω} * P {ω | j ≤ V ω})
        + P {ω | B ≤ V ω} := by
  have hcov : {ω | B ≤ U ω + V ω}
      ⊆ {ω | B ≤ U ω}
        ∪ (⋃ j ∈ Finset.Icc 1 (B - 1), ({ω | B - j ≤ U ω} ∩ {ω | j ≤ V ω}))
        ∪ {ω | B ≤ V ω} := fun ω hω => by
    change B ≤ U ω + V ω at hω
    by_cases hV0 : V ω = 0
    · left; left; change B ≤ U ω; omega
    · by_cases hVB : B ≤ V ω
      · right; exact hVB
      · left; right
        refine Set.mem_biUnion (x := V ω) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
        exact ⟨show B - V ω ≤ U ω by omega, show V ω ≤ V ω from le_rfl⟩
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl ?_)) le_rfl))
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 : {ω | B - j ≤ U ω} = U ⁻¹' Set.Ici (B - j) := rfl
  have h2 : {ω | j ≤ V ω} = V ⁻¹' Set.Ici j := rfl
  rw [h1, h2, hind.measure_inter_preimage_eq_mul _ _ (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)]

/-- Tail-vector convolution operator for independent `ℕ`-valued dirty-slot bounds (capped at `1`). -/
def convTailVec (f g : ℕ → ℝ) (B : ℕ) : ℝ :=
  if B = 0 then 1
  else min 1 (f B + (∑ j ∈ Finset.Icc 1 (B - 1), f (B - j) * g j) + g B)

theorem convTailVec_nonneg {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) (B : ℕ) :
    0 ≤ convTailVec f g B := by
  unfold convTailVec
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (add_nonneg (add_nonneg (hf B)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hf _) (hg _))) (hg B))

theorem convTailVec_le_one (f g : ℕ → ℝ) (B : ℕ) : convTailVec f g B ≤ 1 := by
  unfold convTailVec; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem convTailVec_mono {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hf₁ : ∀ j, 0 ≤ f₁ j) (hg₁ : ∀ j, 0 ≤ g₁ j)
    (hf : ∀ j, f₁ j ≤ f₂ j) (hg : ∀ j, g₁ j ≤ g₂ j) (B : ℕ) :
    convTailVec f₁ g₁ B ≤ convTailVec f₂ g₂ B := by
  unfold convTailVec
  split_ifs
  · exact le_rfl
  · refine min_le_min le_rfl (add_le_add (add_le_add (hf B)
      (Finset.sum_le_sum fun j _ => mul_le_mul (hf _) (hg _) (hg₁ _) ((hf₁ _).trans (hf _)))) (hg B))

/-- Soundness of `convTailVec` for any independent `U, V : Ω → ℕ`. -/
theorem indep_add_ge_prob_le_convTailVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℕ}
    (hind : IndepFun U V P) (hUm : Measurable U) (hVm : Measurable V)
    {f g : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hg_nn : ∀ j, 0 ≤ g j)
    (hf : ∀ j, P {ω | j ≤ U ω} ≤ ENNReal.ofReal (f j))
    (hg : ∀ j, P {ω | j ≤ V ω} ≤ ENNReal.ofReal (g j)) (B : ℕ) :
    P {ω | B ≤ U ω + V ω} ≤ ENNReal.ofReal (convTailVec f g B) := by
  unfold convTailVec
  split_ifs with hB0
  · rw [ENNReal.ofReal_one]; exact prob_le_one
  · rw [ofReal_min_eq]
    refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
    refine (indep_add_ge_prob_le hind hUm hVm B).trans ?_
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (B - 1), f (B - j) * g j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hf_nn _) (hg_nn _)
    rw [ENNReal.ofReal_add (add_nonneg (hf_nn B) hsum_nn) (hg_nn B),
      ENNReal.ofReal_add (hf_nn B) hsum_nn,
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hf_nn _) (hg_nn _)]
    refine add_le_add (add_le_add (hf B) (Finset.sum_le_sum fun j _ => ?_)) (hg B)
    rw [ENNReal.ofReal_mul (hf_nn _)]
    exact mul_le_mul' (hf _) (hg _)

/-- Raw backlog exceedance predicate (`rawBacklogGt raw t b`): `∃ s ≤ t, b < raw t - raw s - (t - s)`.
Implied by `b < backlog X t` for any tame monotone `X` dominated in increments by `raw`, without
requiring `Tame raw` everywhere. -/
def rawBacklogGt (raw : Time → ℝ) (t b : ℝ) : Prop :=
  ∃ s ≤ t, b < raw t - raw s - (t - s)

theorem rawBacklogGt_of_backlog_gt {X raw : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    (hdom : ∀ a b, a ≤ b → X b - X a ≤ raw b - raw a) {t b : ℝ} (hgt : b < backlog X t) :
    rawBacklogGt raw t b := by
  have hbl := isBacklog_backlog ht hm t
  by_contra hnot; unfold rawBacklogGt at hnot; push Not at hnot
  have hle : backlog X t ≤ b := hbl.2 fun y ⟨s, hst, hy⟩ => by
    rw [hy]; linarith [hdom s t hst, hnot s hst]
  linarith

theorem rawBacklogGt_zero_imp_past_or_inc {raw : Time → ℝ} (hm : Monotone raw) {a H : ℝ}
    (hH : 0 < H) (h0 : rawBacklogGt raw a 0) :
    rawBacklogGt raw (a - H) H ∨ 0 < raw a - raw (a - H) := by
  obtain ⟨s, hsa, hsgt⟩ := h0
  by_cases hinc : 0 < raw a - raw (a - H)
  · exact Or.inr hinc
  · left
    have heq : raw a = raw (a - H) := le_antisymm (by linarith) (hm (by linarith))
    have hlt : s < a - H := by
      by_contra hge; push Not at hge
      have h1 : raw a - raw s ≤ raw a - raw (a - H) := by linarith [hm hge]
      linarith
    exact ⟨s, hlt.le, by linarith⟩

/-- Monotone countable dyadic characterization of `rawBacklogGt raw t b` for monotone `raw` and
`0 ≤ b`. -/
theorem rawBacklogGt_iff_exists_dyadic {raw : Time → ℝ} (hm : Monotone raw) {t b : ℝ} (hb : 0 ≤ b) :
    rawBacklogGt raw t b ↔
      ∃ n : ℕ, ∃ r ∈ Finset.Icc (1 : ℕ) (4 ^ n),
        b + (r : ℝ) / (2 : ℝ) ^ n < raw t - raw (t - (r : ℝ) / (2 : ℝ) ^ n) := by
  constructor
  · rintro ⟨s, hst, hsgt⟩
    have hslt : s < t := by
      rcases eq_or_lt_of_le hst with rfl | h
      · linarith
      · exact h
    set δ : ℝ := (raw t - raw s - (t - s)) - b
    have hδ : 0 < δ := sub_pos.mpr hsgt
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / δ)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (t - s)
    set n : ℕ := max n₁ n₂
    have h2n_gt1 : 1 / δ < (2 : ℝ) ^ n := by
      have hle : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n₁ n₂
      exact hn₁.trans_le (hle.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le))
    have h2n_gt2 : t - s < (2 : ℝ) ^ n := by
      have hle : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
      exact hn₂.trans_le (hle.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le))
    have hstep_lt : 1 / (2 : ℝ) ^ n < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hδ).mp h2n_gt1
      linarith
    set r : ℕ := ⌈(t - s) * (2 : ℝ) ^ n⌉₊
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by
      intro hr0; rw [Nat.ceil_eq_zero] at hr0
      have : 0 < (t - s) * (2 : ℝ) ^ n := mul_pos (sub_pos.mpr hslt) (by positivity)
      linarith)
    have hr_le : r ≤ 4 ^ n := by
      refine Nat.ceil_le.mpr ?_
      have h4 : ((4 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        push_cast; rw [← mul_pow]; norm_num
      rw [h4]
      exact mul_le_mul_of_nonneg_right h2n_gt2.le (by positivity)
    have hle_s : t - (r : ℝ) / (2 : ℝ) ^ n ≤ s := by
      have h1 : (t - s) * (2 : ℝ) ^ n ≤ (r : ℝ) := Nat.le_ceil _
      have h2 : t - s ≤ (r : ℝ) / (2 : ℝ) ^ n := (le_div_iff₀ (by positivity)).mpr h1
      linarith
    have hlt_r : (r : ℝ) / (2 : ℝ) ^ n < (t - s) + 1 / (2 : ℝ) ^ n := by
      have h1 : (r : ℝ) < (t - s) * (2 : ℝ) ^ n + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hst) (by positivity))
      rw [div_lt_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
      linarith
    refine ⟨n, r, Finset.mem_Icc.mpr ⟨hr1, hr_le⟩, ?_⟩
    linarith [hm hle_s]
  · rintro ⟨n, r, hr, hlt⟩
    refine ⟨t - (r : ℝ) / (2 : ℝ) ^ n, by linarith [show (0 : ℝ) ≤ (r : ℝ) / (2 : ℝ) ^ n by positivity], ?_⟩
    linarith

/-- **Independence of `rawBacklogGt (raw ω) (τ 0) b` and future increments `(raw ω (τ k.succ) - raw ω (τ k.castSucc))`:**
exact product measure under `μΩ` for any `0 ≤ b` and measurable future-increment event `B_fut`. -/
theorem switchedCoxRaw_rawBacklogGt_inter_future_eq {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {M : ℕ} {τ : Fin (M + 1) → Time} (hτ : Monotone τ)
    {B_fut : Set (Fin M → ℝ)} (hBf_m : MeasurableSet B_fut)
    {b : ℝ} (hb : 0 ≤ b) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let inc : Ω → Fin M → ℝ := fun ω k => raw ω (τ k.succ) - raw ω (τ k.castSucc)
    μΩ ({ω | rawBacklogGt (raw ω) (τ 0) b} ∩ inc ⁻¹' B_fut)
      = μΩ {ω | rawBacklogGt (raw ω) (τ 0) b} * μΩ (inc ⁻¹' B_fut) := by
  intro raw inc
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hraw_m : ∀ u : Time, Measurable (fun ω => raw ω u) := fun u =>
    Finset.measurable_sum _ fun m _ =>
      (((measurable_pausedPath _).const_mul (mean₁ m)).comp (hcell₁_m m)).add
        (((measurable_pausedPath _).const_mul (mean₂ m)).comp (hcell₂_m m))
  let En : ℕ → Set Ω := fun n =>
    {ω | ∃ r ∈ Finset.Icc (1 : ℕ) (4 ^ n),
      b + (r : ℝ) / (2 : ℝ) ^ n < raw ω (τ 0) - raw ω (τ 0 - (r : ℝ) / (2 : ℝ) ^ n)}
  have hEn_mono : Monotone En := by
    intro n₁ n₂ hn ω ⟨r, hr, hlt⟩
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    set d : ℕ := n₂ - n₁
    refine ⟨r * 2 ^ d, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩, ?_⟩
    · have h2le4 : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) d
      calc r * 2 ^ d ≤ 4 ^ n₁ * 4 ^ d := Nat.mul_le_mul hr2 h2le4
        _ = 4 ^ n₂ := by rw [← pow_add, Nat.add_sub_cancel' hn]
    · have hrew : ((r * 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ n₂ = (r : ℝ) / (2 : ℝ) ^ n₁ := by
        have hpow : (2 : ℝ) ^ n₂ = (2 : ℝ) ^ n₁ * (2 : ℝ) ^ d := by
          rw [← pow_add, Nat.add_sub_cancel' hn]
        push_cast; rw [hpow]; field_simp
      rwa [hrew]
  have hEq_iUnion : {ω | rawBacklogGt (raw ω) (τ 0) b} = ⋃ n : ℕ, En n := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, En]
    exact rawBacklogGt_iff_exists_dyadic (hraw_mono ω) hb
  have hEq_inter : {ω | rawBacklogGt (raw ω) (τ 0) b} ∩ inc ⁻¹' B_fut
      = ⋃ n : ℕ, (En n ∩ inc ⁻¹' B_fut) := by
    rw [hEq_iUnion, Set.iUnion_inter]
  have hstep : ∀ n : ℕ, μΩ (En n ∩ inc ⁻¹' B_fut) = μΩ (En n) * μΩ (inc ⁻¹' B_fut) := fun n => by
    set L : ℕ := 4 ^ n
    let pts : Fin (L + M + 1) → Time := fun j =>
      if h : j.val ≤ L then τ 0 - ((L - j.val : ℕ) : ℝ) / (2 : ℝ) ^ n
      else τ ⟨j.val - L, by omega⟩
    have hpts_mono : Monotone pts := by
      intro i j hij
      dsimp only [pts]
      split_ifs with hi hj hj
      · have hle : ((L - j.val : ℕ) : ℝ) ≤ ((L - i.val : ℕ) : ℝ) := by exact_mod_cast (by omega : L - j.val ≤ L - i.val)
        have hdiv : ((L - j.val : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ ((L - i.val : ℕ) : ℝ) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hle (by positivity)
        linarith
      · have h1 : τ 0 - ((L - i.val : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ τ 0 := by
          linarith [show (0 : ℝ) ≤ ((L - i.val : ℕ) : ℝ) / (2 : ℝ) ^ n by positivity]
        exact h1.trans (hτ (Fin.zero_le _))
      · omega
      · exact hτ (Fin.mk_le_mk.mpr (by omega))
    have hind_pts := switchedCoxRaw_hasIndepIncrements hsw0 hswm hlam
      (mean₁ := mean₁) (mean₂ := mean₂) hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hind hlaw₁ hlaw₂
      (L + M) pts hpts_mono
    let Z : Fin (L + M) → Ω → ℝ := fun j ω => raw ω (pts j.succ) - raw ω (pts j.castSucc)
    let S₁ : Finset (Fin (L + M)) := Finset.univ.filter fun j => j.val < L
    let S₂ : Finset (Fin (L + M)) := Finset.univ.filter fun j => L ≤ j.val
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    have hZ_m : ∀ j : Fin (L + M), Measurable (Z j) := fun j =>
      (hraw_m _).sub (hraw_m _)
    have hind_blk : IndepFun (fun ω (j : S₁) => Z j.1 ω) (fun ω (j : S₂) => Z j.1 ω) μΩ :=
      hind_pts.indepFun_finset S₁ S₂ hdisj (fun j => hZ_m j)
    -- Express `En n` as preimage of `fun ω (j : S₁) => Z j.1 ω`, and `inc` as a function of `S₂`!
    let A_past : Set ((j : S₁) → ℝ) :=
      {v | ∃ r ∈ Finset.Icc (1 : ℕ) L,
        b + (r : ℝ) / (2 : ℝ) ^ n
          < ∑ j ∈ Finset.Ico (L - r) L,
              if hj : j < L then v ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩ else 0}
    have hAp_m : MeasurableSet A_past := by
      have heq : A_past = ⋃ r ∈ Finset.Icc (1 : ℕ) L,
          {v : (j : S₁) → ℝ | b + (r : ℝ) / (2 : ℝ) ^ n
            < ∑ j ∈ Finset.Ico (L - r) L,
                if hj : j < L then v ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
                else 0} := by ext v; simp [A_past]
      rw [heq]
      exact MeasurableSet.biUnion (Set.to_countable _) fun r _ =>
        measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ => by
          by_cases hj : j < L
          · simp only [dite_eq_left hj]; exact measurable_pi_apply _
          · simp only [dite_eq_right hj]; exact measurable_const)
    have hEn_eq : En n = (fun ω (j : S₁) => Z j.1 ω) ⁻¹' A_past := by
      ext ω; simp only [En, Set.mem_preimage, Set.mem_ofPred_eq, A_past]
      refine exists_congr fun r => and_congr_right fun hr => ?_
      obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
      have htel : ∑ j ∈ Finset.Ico (L - r) L,
            (if hj : j < L then Z ⟨j, by omega⟩ ω else 0)
          = raw ω (τ 0) - raw ω (τ 0 - (r : ℝ) / (2 : ℝ) ^ n) := by
        have h1 : ∑ j ∈ Finset.Ico (L - r) L, (if hj : j < L then Z ⟨j, by omega⟩ ω else 0)
            = ∑ j ∈ Finset.Ico (L - r) L,
                (raw ω (pts ⟨min (j + 1) L, by omega⟩) - raw ω (pts ⟨min j L, by omega⟩)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjL : j < L := (Finset.mem_Ico.mp hj).2
          rw [dite_eq_left hjL]
          have h1' : min (j + 1) L = j + 1 := Nat.min_eq_left (by omega)
          have h2' : min j L = j := Nat.min_eq_left (by omega)
          simp only [Z, h1', h2']
          rfl
        rw [h1]
        have hsum_tel : ∀ m ≤ L, ∀ k ≤ m,
            ∑ j ∈ Finset.Ico k m,
                (raw ω (pts ⟨min (j + 1) L, by omega⟩) - raw ω (pts ⟨min j L, by omega⟩))
              = raw ω (pts ⟨min m L, by omega⟩) - raw ω (pts ⟨min k L, by omega⟩) := by
          intro m
          induction m with
          | zero =>
              intro _ k hk
              have hk0 : k = 0 := by omega
              subst hk0; simp
          | succ m ih =>
              intro hm k hk
              by_cases hkm : k = m + 1
              · subst hkm; simp
              · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega) k (by omega)]; ring
        have htel' := hsum_tel L le_rfl (L - r) (Nat.sub_le L r)
        simp only [min_self, Nat.min_eq_left (Nat.sub_le L r)] at htel'
        rw [htel']
        have hpL : pts ⟨L, by omega⟩ = τ 0 := by dsimp only [pts]; simp
        have hpLr : pts ⟨L - r, by omega⟩ = τ 0 - (r : ℝ) / (2 : ℝ) ^ n := by
          dsimp only [pts]
          rw [dite_eq_left (Nat.sub_le L r), Nat.sub_sub_self hr2]
        rw [hpL, hpLr]
      rw [htel]
    let g_fut : ((j : S₂) → ℝ) → (Fin M → ℝ) := fun v k =>
      v ⟨⟨L + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right L k.val⟩⟩
    have hgf_m : Measurable g_fut := measurable_pi_iff.mpr fun k => measurable_pi_apply _
    have hinc_eq : inc = g_fut ∘ (fun ω (j : S₂) => Z j.1 ω) := by
      funext ω k; dsimp only [Function.comp_apply, g_fut, Z, inc, pts]
      simp only [Fin.val_succ, Fin.val_castSucc]
      have h1 : ¬ (L + k.val + 1 ≤ L) := by omega
      rw [dite_eq_right h1]
      have hidx1 : (⟨L + k.val + 1 - L, by omega⟩ : Fin (M + 1)) = k.succ := Fin.ext (by simp; omega)
      rw [hidx1]
      by_cases hk0 : k.val = 0
      · have hle : L + k.val ≤ L := by omega
        rw [dite_eq_left hle]
        have hsub0 : L - (L + k.val) = 0 := by omega
        rw [hsub0]; simp only [Nat.cast_zero, zero_div, sub_zero]
        have hk_eq : k.castSucc = 0 := Fin.ext (by simp [hk0])
        rw [hk_eq]
      · have hgt : ¬ (L + k.val ≤ L) := by omega
        rw [dite_eq_right hgt]
        have hidx0 : (⟨L + k.val - L, by omega⟩ : Fin (M + 1)) = k.castSucc := Fin.ext (by simp)
        rw [hidx0]
    rw [hEn_eq, hinc_eq, Set.preimage_comp]
    exact hind_blk.measure_inter_preimage_eq_mul A_past (g_fut ⁻¹' B_fut) hAp_m (hgf_m hBf_m)
  rw [hEq_inter, hEq_iUnion,
    Monotone.measure_iUnion (fun n₁ n₂ h => Set.inter_subset_inter_left _ (hEn_mono h)),
    Monotone.measure_iUnion hEn_mono]
  simp_rw [hstep]
  rw [ENNReal.iSup_mul]

/-- Two-phase `fpPauseTail` + dyadic Chebyshev hybrid tail for `rawBacklogGt (raw ω) t x`
(identical proof to `switchedCox_backlog_gt_bessel_hybrid_le` but stated directly on `rawBacklogGt`,
ready to combine with `switchedCoxRaw_rawBacklogGt_inter_future_eq`). -/
theorem switchedCoxRaw_rawBacklogGt_bessel_hybrid_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    (hload4 : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ 1 / 4)
    (K₀ : ℕ) {t x α m₁_max m₂_max r₁_max r₂_max : ℝ}
    (hx : 0 < x) (hα0 : 0 < α) (hα1 : α < 1)
    (hm₁_max : 0 < m₁_max) (hm₂_max : 0 < m₂_max)
    (hr₁_nn : 0 ≤ r₁_max) (hr₂_nn : 0 ≤ r₂_max)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t - 2 ^ K₀ * x)) (regimeIdx sw lamSw t),
      mean₁ m ≤ m₁_max ∧ mean₂ m ≤ m₂_max)
    (hrate_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t - 2 ^ K₀ * x)) (regimeIdx sw lamSw t),
      ∀ u ∈ Set.Icc (t - 2 ^ K₀ * x) t, rate₁ m u ≤ r₁_max ∧ rate₂ m u ≤ r₂_max) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let Ivar : ℝ → ℝ → ℝ := fun a b =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (2 * mean₁ m ^ 2 * (regimeCumIntensity sw lamSw rate₁ m b
            - regimeCumIntensity sw lamSw rate₁ m a)
          + 2 * mean₂ m ^ 2 * (regimeCumIntensity sw lamSw rate₂ m b
            - regimeCumIntensity sw lamSw rate₂ m a))
    μΩ {ω | rawBacklogGt (raw ω) t x}
      ≤ ENNReal.ofReal (fpPauseTail (r₁_max * x) ((1 - α) * x / m₁_max)
          + fpPauseTail (r₂_max * x) (α * x / m₂_max))
        + ∑ k ∈ Finset.range K₀, ENNReal.ofReal
            (fpPauseTail (r₁_max * (2 ^ (k + 1) * x)) ((1 - α) * (((2 : ℝ) ^ k + 1) * x) / m₁_max)
              + fpPauseTail (r₂_max * (2 ^ (k + 1) * x)) (α * (((2 : ℝ) ^ k + 1) * x) / m₂_max))
        + ∑' k : ℕ, ENNReal.ofReal (Ivar (t - 2 ^ (k + K₀ + 1) * x) t
            / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * x) ^ 2) := by
  intro raw Ivar
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hcov : {ω | rawBacklogGt (raw ω) t x}
      ⊆ {ω | x < raw ω t - raw ω (t - x)}
        ∪ (⋃ k ∈ Finset.range K₀,
            {ω | ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x)})
        ∪ ⋃ k : ℕ,
            {ω | ((2 : ℝ) ^ (k + K₀) + 1) * x < raw ω t - raw ω (t - 2 ^ (k + K₀ + 1) * x)} := by
    rintro ω ⟨s, hst, hsgt⟩
    by_cases hrec : t - x ≤ s
    · left; left; show x < raw ω t - raw ω (t - x)
      linarith [hraw_mono ω hrec]
    · have hdx : x < t - s := by linarith
      obtain ⟨k, hklo, hkhi⟩ :
          ∃ k : ℕ, (2 : ℝ) ^ k * x ≤ t - s ∧ t - s < (2 : ℝ) ^ (k + 1) * x := by
        obtain ⟨k, hk⟩ := exists_nat_gt ((t - s) / x)
        have hmem : ∃ m : ℕ, (t - s) / x < (2 : ℝ) ^ m :=
          ⟨k, hk.trans (by exact_mod_cast Nat.lt_two_pow_self (n := k))⟩
        let m := Nat.find hmem
        have hm_gt : (t - s) / x < (2 : ℝ) ^ m := Nat.find_spec hmem
        have hm_pos : 0 < m := by
          by_contra hm0; push Not at hm0
          have : m = 0 := by omega
          rw [this, pow_zero] at hm_gt
          linarith [(one_le_div hx).mpr hdx.le]
        refine ⟨m - 1, ?_, ?_⟩
        · have hle : (2 : ℝ) ^ (m - 1) ≤ (t - s) / x := by
            by_contra hlt; push Not at hlt; exact Nat.find_min hmem (by omega) hlt
          exact (le_div_iff₀ hx).mp hle
        · rw [show m - 1 + 1 = m by omega]; exact (div_lt_iff₀ hx).mp hm_gt
      have hsh : ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x) := by
        linarith [hraw_mono ω (show t - 2 ^ (k + 1) * x ≤ s by linarith)]
      by_cases hk : k < K₀
      · left; right; exact Set.mem_biUnion (Finset.mem_range.mpr hk) hsh
      · right; refine Set.mem_iUnion.mpr ⟨k - K₀, ?_⟩
        change ((2 : ℝ) ^ (k - K₀ + K₀) + 1) * x < raw ω t - raw ω (t - 2 ^ (k - K₀ + K₀ + 1) * x)
        have hadd : k - K₀ + K₀ = k := Nat.sub_add_cancel (Nat.le_of_not_lt hk)
        rwa [hadd]
  have hsum_rate : ∀ {rate M : ℤ → Time → ℝ} {r_max : ℝ},
      (∀ m, Continuous (rate m)) → (∀ m u, 0 ≤ rate m u) → (∀ m u, rate m u ≤ M m 0) →
      (∀ {a : Time}, t - 2 ^ K₀ * x ≤ a → a ≤ t →
        (∀ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw t),
          ∀ u ∈ Set.Icc a t, rate m u ≤ r_max) →
        ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw t),
          (regimeCumIntensity sw lamSw rate m t - regimeCumIntensity sw lamSw rate m a)
            ≤ r_max * (t - a)) := fun {rate M r_max} hc hnn hb {a} hge hat hr => by
    have h1 := Unisono.Solutions.Adaptive.Unified.sum_mean_mul_regimeCumIntensity_le_Icc
      (sw := sw) (lamSw := lamSw) (rate₁ := rate) (rate₂ := fun _ _ => 0)
      (mean₁ := fun _ => 1) (mean₂ := fun _ => 0) (M₁ := fun m => M m 0) (M₂ := fun _ => 0)
      hswm hlam hc (fun _ => continuous_const) hnn (fun _ _ => le_rfl) hb (fun _ _ => le_rfl) hat
      (fun m hm u hu => by simpa using hr m hm u hu)
    simpa using h1
  have hsub_Icc : ∀ {a : Time}, t - 2 ^ K₀ * x ≤ a → a ≤ t →
      Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw t)
        ⊆ Finset.Icc (regimeIdx sw lamSw (t - 2 ^ K₀ * x)) (regimeIdx sw lamSw t) :=
    fun ha _ => Finset.Icc_subset_Icc_left (regimeIdx_mono hswm hlam ha)
  refine (measure_mono hcov).trans ((measure_union_le (μ := μΩ) _ _).trans
    (add_le_add ((measure_union_le (μ := μΩ) _ _).trans (add_le_add ?_ ?_)) ?_))
  · have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ K₀ := by exact_mod_cast Nat.one_le_two_pow
    have hge : t - 2 ^ K₀ * x ≤ t - x := by nlinarith
    have hΛ₁ := hsum_rate (M := fun m _ => M₁ m) hcont₁ hnn₁ hbdd₁ hge (by linarith)
      (fun m hm u hu => (hrate_le m (hsub_Icc hge (by linarith) hm) u ⟨by linarith [hu.1], hu.2⟩).1)
    have hΛ₂ := hsum_rate (M := fun m _ => M₂ m) hcont₂ hnn₂ hbdd₂ hge (by linarith)
      (fun m hm u hu => (hrate_le m (hsub_Icc hge (by linarith) hm) u ⟨by linarith [hu.1], hu.2⟩).2)
    rw [sub_sub_cancel] at hΛ₁ hΛ₂
    exact switchedCoxRaw_sub_twoPhase_tail_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hm₁ hm₂ hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ (by linarith) hx.le hα0 hα1 hm₁_max hm₂_max
      (mul_nonneg hr₁_nn hx.le) (mul_nonneg hr₂_nn hx.le)
      (fun m hm => hmean_le m (hsub_Icc hge (by linarith) hm)) hΛ₁ hΛ₂
  · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk_lt : k < K₀ := Finset.mem_range.mp hk
    have h2le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K₀ := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hk_lt
    have hge : t - 2 ^ K₀ * x ≤ t - 2 ^ (k + 1) * x := by nlinarith
    have hle_t : t - 2 ^ (k + 1) * x ≤ t := by
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k + 1)]
    have hΛ₁ := hsum_rate (M := fun m _ => M₁ m) hcont₁ hnn₁ hbdd₁ hge hle_t
      (fun m hm u hu => (hrate_le m (hsub_Icc hge hle_t hm) u ⟨by linarith [hu.1], hu.2⟩).1)
    have hΛ₂ := hsum_rate (M := fun m _ => M₂ m) hcont₂ hnn₂ hbdd₂ hge hle_t
      (fun m hm u hu => (hrate_le m (hsub_Icc hge hle_t hm) u ⟨by linarith [hu.1], hu.2⟩).2)
    rw [sub_sub_cancel] at hΛ₁ hΛ₂
    exact switchedCoxRaw_sub_twoPhase_tail_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hm₁ hm₂ hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ hle_t (by positivity) hα0 hα1 hm₁_max hm₂_max
      (by positivity) (by positivity)
      (fun m hm => hmean_le m (hsub_Icc hge hle_t hm)) hΛ₁ hΛ₂
  · refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
    -- Delegate Chebyshev tail directly via the exact same variance bound:
    set a := t - 2 ^ (k + K₀ + 1) * x
    set B := ((2 : ℝ) ^ (k + K₀) + 1) * x
    set δ := ((2 : ℝ) ^ (k + K₀) / 2 + 1) * x
    have hab : a ≤ t := by
      dsimp only [a]; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k + K₀ + 1)]
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hgap : δ ≤ B - (1 / 4) * (t - a) := by
      dsimp only [a, B, δ]
      have hpow : (2 : ℝ) ^ (k + K₀ + 1) = 2 * (2 : ℝ) ^ (k + K₀) := by ring
      rw [sub_sub_cancel, hpow]; ring_nf; linarith
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    let S := Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw t)
    let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
    let g : (p : Fin 2 × ℤ) → Cells → ℝ := fun p c =>
      if p.1 = 0 then mean₁ p.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₁ p.2 t)
        - pausedPath c (regimeCumIntensity sw lamSw rate₁ p.2 a))
      else mean₂ p.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₂ p.2 t)
        - pausedPath c (regimeCumIntensity sw lamSw rate₂ p.2 a))
    let Z : Fin 2 × ℤ → Ω → ℝ := fun p ω => g p (if p.1 = 0 then cell₁ ω p.2 else cell₂ ω p.2)
    have hZ_ind : iIndepFun Z μΩ := hind.comp g fun ⟨ph, m⟩ => by
      fin_cases ph <;> exact measurable_const.mul
        ((measurable_pausedPath _).sub (measurable_pausedPath _))
    have hcell_mom : ∀ (cell : Ω → Cells) (hl : HasLaw cell (cellsLaw 1 unitExp) μΩ)
        {u v μ : ℝ}, u ≤ v →
        MemLp (fun ω => μ * (pausedPath (cell ω) v - pausedPath (cell ω) u)) 2 μΩ
          ∧ (∫ ω, μ * (pausedPath (cell ω) v - pausedPath (cell ω) u) ∂μΩ = μ * (v - u))
          ∧ Var[fun ω => μ * (pausedPath (cell ω) v - pausedPath (cell ω) u); μΩ]
              = 2 * μ ^ 2 * (v - u) := fun cell hl u v μ huv => by
      have hls : HasLaw (fun ω => pausedPath (cell ω) v - pausedPath (cell ω) u)
          (pauseLaw (Real.toNNReal (v - u)) unitExp) μΩ := by
        have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero huv
        rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
      have hmem0 : MemLp (fun ω => pausedPath (cell ω) v - pausedPath (cell ω) u) 2 μΩ := by
        have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (v - u))
        rw [← hls.map_eq] at h
        exact (memLp_map_measure_iff h.aestronglyMeasurable hls.aemeasurable).mp h
      have hint0 : ∫ ω, (pausedPath (cell ω) v - pausedPath (cell ω) u) ∂μΩ = v - u := by
        have h := hls.integral_comp (f := fun y : ℝ => y) measurable_id.aestronglyMeasurable
        dsimp only [Function.comp_apply] at h
        rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr huv)]
      have hvar0 : Var[fun ω => pausedPath (cell ω) v - pausedPath (cell ω) u; μΩ] = 2 * (v - u) := by
        rw [← variance_id_map hls.aemeasurable, hls.map_eq]
        show Var[fun y : ℝ => y; pauseLaw (Real.toNNReal (v - u)) unitExp] = 2 * (v - u)
        rw [variance_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr huv)]
      refine ⟨hmem0.const_mul μ, ?_, ?_⟩
      · show ∫ ω, μ * (pausedPath (cell ω) v - pausedPath (cell ω) u) ∂μΩ = μ * (v - u)
        rw [integral_const_mul, hint0]
      · show Var[fun ω => μ * (pausedPath (cell ω) v - pausedPath (cell ω) u); μΩ] = _
        rw [variance_const_mul, hvar0]; ring
    have hZ_mom : ∀ p ∈ K, MemLp (Z p) 2 μΩ
        ∧ (∫ ω, Z p ω ∂μΩ = if p.1 = 0 then
            mean₁ p.2 * (regimeCumIntensity sw lamSw rate₁ p.2 t
              - regimeCumIntensity sw lamSw rate₁ p.2 a)
          else mean₂ p.2 * (regimeCumIntensity sw lamSw rate₂ p.2 t
              - regimeCumIntensity sw lamSw rate₂ p.2 a))
        ∧ Var[Z p; μΩ] = if p.1 = 0 then
            2 * mean₁ p.2 ^ 2 * (regimeCumIntensity sw lamSw rate₁ p.2 t
              - regimeCumIntensity sw lamSw rate₁ p.2 a)
          else 2 * mean₂ p.2 ^ 2 * (regimeCumIntensity sw lamSw rate₂ p.2 t
              - regimeCumIntensity sw lamSw rate₂ p.2 a) := fun ⟨ph, m⟩ _ => by
      fin_cases ph
      · simpa [Z, g] using hcell_mom (fun ω => cell₁ ω m) (hlaw₁ m)
          (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hab)
      · simpa [Z, g, h10] using hcell_mom (fun ω => cell₂ ω m) (hlaw₂ m)
          (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hab)
    have hrew : (fun ω => raw ω t - raw ω a) = ∑ p ∈ K, Z p := by
      funext ω; rw [Finset.sum_apply]; dsimp only [raw]
      rw [switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hab Finset.Subset.rfl,
        Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by simp only [Z, g, ↓reduceIte, h10]
    have hmem : MemLp (fun ω => raw ω t - raw ω a) 2 μΩ := by
      rw [hrew]; exact memLp_finsetSum' K fun p hp => (hZ_mom p hp).1
    have hmean_le : ∫ ω, (raw ω t - raw ω a) ∂μΩ ≤ (1 / 4) * (t - a) := by
      rw [hrew, show ∫ ω, (∑ p ∈ K, Z p) ω ∂μΩ = ∫ ω, ∑ p ∈ K, Z p ω ∂μΩ from by
            congr 1; funext ω; exact Finset.sum_apply ω K Z,
        integral_finsetSum K fun p hp => (hZ_mom p hp).1.integrable one_le_two,
        Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      have heq : ∑ m ∈ S, (∫ ω, Z (0, m) ω ∂μΩ + ∫ ω, Z (1, m) ω ∂μΩ)
          = ∑ m ∈ S, (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m t
                - regimeCumIntensity sw lamSw rate₁ m a)
              + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m t
                - regimeCumIntensity sw lamSw rate₂ m a)) :=
        Finset.sum_congr rfl fun m hm => by
          rw [(hZ_mom (0, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)).2.1,
            (hZ_mom (1, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)).2.1]
          simp [h10]
      rw [heq]
      exact Unisono.Solutions.Adaptive.Unified.sum_mean_mul_regimeCumIntensity_le_Icc
        hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hab (fun m _ u _ => hload4 m u)
    have hvar : Var[fun ω => raw ω t - raw ω a; μΩ] = Ivar a t := by
      rw [hrew, IndepFun.variance_sum (s := K) (fun p hp => (hZ_mom p hp).1)
          (fun i _ j _ hij => hZ_ind.indepFun hij),
        Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m hm => by
        rw [(hZ_mom (0, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)).2.2,
          (hZ_mom (1, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)).2.2]
        simp [h10]
    have hsub : {ω | B < raw ω t - raw ω a}
        ⊆ {ω | δ ≤ |(raw ω t - raw ω a) - ∫ ω', (raw ω' t - raw ω' a) ∂μΩ|} := fun ω hω => by
      have h1 : B < raw ω t - raw ω a := hω
      exact le_trans (by linarith [h1, hgap, hmean_le])
        (le_abs_self ((raw ω t - raw ω a) - ∫ ω', (raw ω' t - raw ω' a) ∂μΩ))
    refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hmem hδ).trans ?_)
    rw [hvar, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hδ)]

/-- Poisson-Chernoff upper bound on `P(k ≤ #{slot jumps})` with `Λ_cap ≥ 0` (capped at `1`). -/
def fpSlotJumpTail (Λ_cap : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1
  else if k = 1 then min 1 Λ_cap
  else if 0 < Λ_cap ∧ Λ_cap < (k : ℝ) then
    min 1 (Real.exp (Λ_cap * ((k : ℝ) / Λ_cap - 1) - (k : ℝ) * Real.log ((k : ℝ) / Λ_cap)))
  else if Λ_cap ≤ 0 then 0
  else 1

theorem fpSlotJumpTail_nonneg {Λ_cap : ℝ} (hΛ : 0 ≤ Λ_cap) (k : ℕ) : 0 ≤ fpSlotJumpTail Λ_cap k := by
  unfold fpSlotJumpTail
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one hΛ
  · exact le_min zero_le_one (Real.exp_pos _).le
  · exact le_rfl
  · exact zero_le_one

/-- Future dirty-slot tail `fpCoxFutTail` for `D_fut(raw) = 2 * S_arr + ⌊ΔX / Δ⌋₊ ≥ j`:
takes the tightest `k_a ∈ {1, ..., ⌈j / 2⌉}` splitting `{j ≤ D_fut}` into
`{k_a ≤ S_arr} ∪ {(j - 2 * (k_a - 1)) * Δ ≤ ΔX}` (using `fpSlotJumpTail` + `fpPauseTail`!). -/
def fpCoxFutTail (W Δ α m₁ m₂ r₁ r₂ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1
  else if j ≤ 2 then min 1 ((r₁ + r₂) * W)
  else
    let splits := Finset.Icc 1 ((j + 1) / 2)
    splits.fold min 1 fun k_a =>
      let rem : ℕ := j - 2 * (k_a - 1)
      let B : ℝ := (rem : ℝ) * Δ
      let pJ := fpSlotJumpTail ((r₁ + r₂) * W) k_a
      let pW := if rem = 0 then 0
        else fpPauseTail (r₁ * W) ((1 - α) * B / m₁) + fpPauseTail (r₂ * W) (α * B / m₂)
      min 1 (pJ + pW)

theorem fpCoxFutTail_nonneg {W Δ α m₁ m₂ r₁ r₂ : ℝ} (hW : 0 ≤ W) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (j : ℕ) :
    0 ≤ fpCoxFutTail W Δ α m₁ m₂ r₁ r₂ j := by
  unfold fpCoxFutTail
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (mul_nonneg (add_nonneg hr₁ hr₂) hW)
  · have hfold : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ k ∈ S, 0 ≤ f k) →
        0 ≤ S.fold min (1 : ℝ) f := fun S f hf => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.fold_insert ha]
          exact le_min (hf a (Finset.mem_insert_self a s))
            (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    refine hfold _ _ fun k_a _ => le_min zero_le_one (add_nonneg
      (fpSlotJumpTail_nonneg (mul_nonneg (add_nonneg hr₁ hr₂) hW) k_a) ?_)
    split_ifs
    · exact le_rfl
    · exact add_nonneg (fpPauseTail_nonneg (mul_nonneg hr₁ hW) _)
        (fpPauseTail_nonneg (mul_nonneg hr₂ hW) _)

/-- Future dirty-slot probability bound for `D_fut(raw) = 2 * S_arr + ⌊ΔX / Δ⌋₊` on `M` slots of
width `Δ` (`W = M * Δ`). -/
theorem switchedCoxRaw_futDirty_tail_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    (a : Time) {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ)
    {α m₁_max m₂_max r₁_max r₂_max : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm₁_max : 0 < m₁_max) (hm₂_max : 0 < m₂_max)
    (hr₁_nn : 0 ≤ r₁_max) (hr₂_nn : 0 ≤ r₂_max)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw (a + (M : ℝ) * Δ)),
      mean₁ m ≤ m₁_max ∧ mean₂ m ≤ m₂_max)
    (hrate_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw (a + (M : ℝ) * Δ)),
      ∀ u ∈ Set.Icc a (a + (M : ℝ) * Δ), rate₁ m u ≤ r₁_max ∧ rate₂ m u ≤ r₂_max) (j : ℕ) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let t : ℕ → Time := fun k => a + (k : ℝ) * Δ
    let D_fut : Ω → ℕ := fun ω =>
      2 * ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card
        + ⌊(raw ω (t M) - raw ω a) / Δ⌋₊
    μΩ {ω | j ≤ D_fut ω}
      ≤ ENNReal.ofReal (fpCoxFutTail ((M : ℝ) * Δ) Δ α m₁_max m₂_max r₁_max r₂_max j) := by
  intro raw t D_fut
  set W : ℝ := (M : ℝ) * Δ
  have hW_nn : 0 ≤ W := mul_nonneg (Nat.cast_nonneg M) hΔ.le
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hΛ₁ : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw (a + W)),
      (regimeCumIntensity sw lamSw rate₁ m (a + W) - regimeCumIntensity sw lamSw rate₁ m a)
      ≤ r₁_max * W := by
    have h1 := Unisono.Solutions.Adaptive.Unified.sum_mean_mul_regimeCumIntensity_le_Icc
      (sw := sw) (lamSw := lamSw) (rate₁ := rate₁) (rate₂ := fun _ _ => 0)
      (mean₁ := fun _ => 1) (mean₂ := fun _ => 0) (M₁ := M₁) (M₂ := fun _ => 0)
      (a := a) (b := a + W) (ρ := r₁_max)
      hswm hlam hcont₁ (fun _ => continuous_const) hnn₁ (fun _ _ => le_rfl) hbdd₁ (fun _ _ => le_rfl)
      (by linarith) (fun m hm u hu => by
        simpa [one_mul, zero_mul, add_zero] using (hrate_le m hm u hu).1)
    simpa [one_mul, zero_mul, add_zero, add_sub_cancel_left] using h1
  have hΛ₂ : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw (a + W)),
      (regimeCumIntensity sw lamSw rate₂ m (a + W) - regimeCumIntensity sw lamSw rate₂ m a)
      ≤ r₂_max * W := by
    have h1 := Unisono.Solutions.Adaptive.Unified.sum_mean_mul_regimeCumIntensity_le_Icc
      (sw := sw) (lamSw := lamSw) (rate₁ := rate₂) (rate₂ := fun _ _ => 0)
      (mean₁ := fun _ => 1) (mean₂ := fun _ => 0) (M₁ := M₂) (M₂ := fun _ => 0)
      (a := a) (b := a + W) (ρ := r₂_max)
      hswm hlam hcont₂ (fun _ => continuous_const) hnn₂ (fun _ _ => le_rfl) hbdd₂ (fun _ _ => le_rfl)
      (by linarith) (fun m hm u hu => by
        simpa [one_mul, zero_mul, add_zero] using (hrate_le m hm u hu).2)
    simpa [one_mul, zero_mul, add_zero, add_sub_cancel_left] using h1
  have hjump1 : μΩ {ω | 0 < raw ω (a + W) - raw ω a}
      ≤ ENNReal.ofReal ((r₁_max + r₂_max) * W) := by
    -- `{0 < Δraw} ⊆ ⋃ m, ({0 < ΔP₁ m} ∪ {0 < ΔP₂ m})` bounded by `∑ (ΔI₁ + ΔI₂)` via `pauseLaw_unitExp_Ioi_le_self`!
    set S := Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw (a + W))
    let I₁ := regimeCumIntensity sw lamSw rate₁
    let I₂ := regimeCumIntensity sw lamSw rate₂
    have hcov : {ω | 0 < raw ω (a + W) - raw ω a}
        ⊆ ⋃ m ∈ S, ({ω | 0 < pausedPath (cell₁ ω m) (I₁ m (a + W)) - pausedPath (cell₁ ω m) (I₁ m a)}
          ∪ {ω | 0 < pausedPath (cell₂ ω m) (I₂ m (a + W)) - pausedPath (cell₂ ω m) (I₂ m a)}) := by
      intro ω hpos
      change 0 < raw ω (a + W) - raw ω a at hpos
      rw [switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) (by linarith) Finset.Subset.rfl] at hpos
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_lt] at hnot
      have h0 : ∑ m ∈ S, (mean₁ m * (pausedPath (cell₁ ω m) (I₁ m (a + W)) - pausedPath (cell₁ ω m) (I₁ m a))
            + mean₂ m * (pausedPath (cell₂ ω m) (I₂ m (a + W)) - pausedPath (cell₂ ω m) (I₂ m a))) ≤ 0 :=
        Finset.sum_nonpos fun m hm => by
          have h1 := (hnot m hm).1; have h2 := (hnot m hm).2
          have h1' : pausedPath (cell₁ ω m) (I₁ m (a + W)) - pausedPath (cell₁ ω m) (I₁ m a) = 0 :=
            le_antisymm h1 (sub_nonneg.mpr (pausedPath_monotone _ (regimeCumIntensity_mono hswm hlam m
              (hcont₁ m) (hnn₁ m) (hbdd₁ m) (by linarith))))
          have h2' : pausedPath (cell₂ ω m) (I₂ m (a + W)) - pausedPath (cell₂ ω m) (I₂ m a) = 0 :=
            le_antisymm h2 (sub_nonneg.mpr (pausedPath_monotone _ (regimeCumIntensity_mono hswm hlam m
              (hcont₂ m) (hnn₂ m) (hbdd₂ m) (by linarith))))
          rw [h1', h2']; simp
      linarith
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hterm : ∀ m ∈ S,
        μΩ ({ω | 0 < pausedPath (cell₁ ω m) (I₁ m (a + W)) - pausedPath (cell₁ ω m) (I₁ m a)}
          ∪ {ω | 0 < pausedPath (cell₂ ω m) (I₂ m (a + W)) - pausedPath (cell₂ ω m) (I₂ m a)})
        ≤ ENNReal.ofReal (I₁ m (a + W) - I₁ m a) + ENNReal.ofReal (I₂ m (a + W) - I₂ m a) := fun m _ => by
      refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
      · have hle := regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) (by linarith : a ≤ a + W)
        have hlaw := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hle
        rw [NNReal.coe_one, one_mul] at hlaw
        have hcomp := hlaw.comp (hlaw₁ m)
        have hpre : {ω | 0 < pausedPath (cell₁ ω m) (I₁ m (a + W)) - pausedPath (cell₁ ω m) (I₁ m a)}
            = ((fun c => pausedPath c (I₁ m (a + W)) - pausedPath c (I₁ m a)) ∘ fun ω => cell₁ ω m) ⁻¹' Set.Ioi 0 := rfl
        rw [hpre, ← Measure.map_apply_of_aemeasurable hcomp.aemeasurable measurableSet_Ioi, hcomp.map_eq]
        exact (pauseLaw_unitExp_Ioi_le_self _ le_rfl).trans_eq
          (congrArg ENNReal.ofReal (Real.coe_toNNReal _ (sub_nonneg.mpr hle)))
      · have hle := regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) (by linarith : a ≤ a + W)
        have hlaw := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hle
        rw [NNReal.coe_one, one_mul] at hlaw
        have hcomp := hlaw.comp (hlaw₂ m)
        have hpre : {ω | 0 < pausedPath (cell₂ ω m) (I₂ m (a + W)) - pausedPath (cell₂ ω m) (I₂ m a)}
            = ((fun c => pausedPath c (I₂ m (a + W)) - pausedPath c (I₂ m a)) ∘ fun ω => cell₂ ω m) ⁻¹' Set.Ioi 0 := rfl
        rw [hpre, ← Measure.map_apply_of_aemeasurable hcomp.aemeasurable measurableSet_Ioi, hcomp.map_eq]
        exact (pauseLaw_unitExp_Ioi_le_self _ le_rfl).trans_eq
          (congrArg ENNReal.ofReal (Real.coe_toNNReal _ (sub_nonneg.mpr hle)))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib,
      ← ENNReal.ofReal_sum_of_nonneg fun m _ => sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m
        (hcont₁ m) (hnn₁ m) (hbdd₁ m) (by linarith : a ≤ a + W)),
      ← ENNReal.ofReal_sum_of_nonneg fun m _ => sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m
        (hcont₂ m) (hnn₂ m) (hbdd₂ m) (by linarith : a ≤ a + W)),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun m _ => sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m
        (hcont₁ m) (hnn₁ m) (hbdd₁ m) (by linarith : a ≤ a + W)))
        (Finset.sum_nonneg fun m _ => sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m
        (hcont₂ m) (hnn₂ m) (hbdd₂ m) (by linarith : a ≤ a + W)))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold fpCoxFutTail
  split_ifs with hj0 hj2
  · rw [ENNReal.ofReal_one]; exact prob_le_one
  · rw [ofReal_min_eq]
    refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
    refine (measure_mono ?_).trans hjump1
    intro ω hge
    change 0 < raw ω (a + W) - raw ω a
    by_contra hnot; push Not at hnot
    have heq : raw ω (a + W) = raw ω a := le_antisymm (by linarith) (hraw_mono ω (by linarith))
    have hfl0 : ⌊(raw ω (t M) - raw ω a) / Δ⌋₊ = 0 := by
      have : t M = a + W := rfl
      rw [this, heq, sub_self, zero_div]; simp
    have hcard0 : ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk
      have hkM : k < M := Finset.mem_range.mp hk
      have h1 : raw ω (t (k + 1)) ≤ raw ω (a + W) := hraw_mono ω (by
        dsimp only [t, W]; have : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
        nlinarith)
      have h2 : raw ω a ≤ raw ω (t k) := hraw_mono ω (by
        dsimp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    change j ≤ 2 * _ + _ at hge
    rw [hcard0, hfl0] at hge; omega
  · have hfold_le : ∀ (S : Finset ℕ) (f : ℕ → ℝ) (y : ℝ≥0∞),
        y ≤ ENNReal.ofReal 1 → (∀ k ∈ S, y ≤ ENNReal.ofReal (f k)) →
        y ≤ ENNReal.ofReal (S.fold min 1 f) := fun S f y hy1 hS => by
      induction S using Finset.induction_on with
      | empty => simpa using hy1
      | @insert x s hx ih =>
          rw [Finset.fold_insert hx]
          by_cases hfx : f x ≤ s.fold min 1 f
          · rw [min_eq_left hfx]; exact hS x (Finset.mem_insert_self x s)
          · rw [min_eq_right (le_of_not_ge hfx)]
            exact ih fun k hk => hS k (Finset.mem_insert_of_mem hk)
    refine hfold_le _ _ _ (by rw [ENNReal.ofReal_one]; exact prob_le_one) fun k_a hka => ?_
    obtain ⟨hka1, hka2⟩ := Finset.mem_Icc.mp hka
    set rem : ℕ := j - 2 * (k_a - 1)
    set B : ℝ := (rem : ℝ) * Δ
    set pJ := fpSlotJumpTail ((r₁_max + r₂_max) * W) k_a
    set pW := if rem = 0 then (0 : ℝ)
      else fpPauseTail (r₁_max * W) ((1 - α) * B / m₁_max)
        + fpPauseTail (r₂_max * W) (α * B / m₂_max)
    rw [ofReal_min_eq]
    refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
    have hcov : {ω | j ≤ D_fut ω}
        ⊆ {ω | k_a ≤ ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card}
          ∪ (if rem = 0 then ∅ else {ω | B ≤ raw ω (a + W) - raw ω a}) := by
      intro ω hge
      by_cases hka_le : k_a ≤ ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card
      · exact Or.inl hka_le
      · right
        have hlt_ka : ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card ≤ k_a - 1 := by
          omega
        have hfl_ge : rem ≤ ⌊(raw ω (t M) - raw ω a) / Δ⌋₊ := by
          change j ≤ 2 * _ + _ at hge; dsimp only [rem]; omega
        have hrem_ne : rem ≠ 0 := by dsimp only [rem]; omega
        rw [ite_eq_right hrem_ne]
        have hdiv : (rem : ℝ) ≤ (raw ω (a + W) - raw ω a) / Δ := by
          have htM : t M = a + W := rfl
          rw [← htM]
          exact le_trans (by exact_mod_cast hfl_ge)
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hraw_mono ω (by dsimp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) M]))) hΔ.le))
        exact (le_div_iff₀ hΔ).mp hdiv
    have hpJ_nn : 0 ≤ pJ := fpSlotJumpTail_nonneg (mul_nonneg (add_nonneg hr₁_nn hr₂_nn) hW_nn) k_a
    have hpW_nn : 0 ≤ pW := by
      dsimp only [pW]; split_ifs
      · exact le_rfl
      · exact add_nonneg (fpPauseTail_nonneg (mul_nonneg hr₁_nn hW_nn) _)
          (fpPauseTail_nonneg (mul_nonneg hr₂_nn hW_nn) _)
    refine (measure_mono hcov).trans ((measure_union_le (μ := μΩ) _ _).trans ?_)
    rw [ENNReal.ofReal_add hpJ_nn hpW_nn]
    refine add_le_add ?_ ?_
    · dsimp only [pJ]; unfold fpSlotJumpTail
      have hk_ne0 : k_a ≠ 0 := by omega
      rw [ite_eq_right hk_ne0]
      split_ifs with hka_eq1 hΛ_in hΛ_le0
      · rw [ofReal_min_eq]
        refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
        refine (measure_mono fun ω hge => ?_).trans hjump1
        subst hka_eq1
        change 1 ≤ ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card at hge
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card)
        obtain ⟨hkM, hpos⟩ := Finset.mem_filter.mp hk
        have hkM' : k < M := Finset.mem_range.mp hkM
        have h1 : raw ω (t (k + 1)) ≤ raw ω (a + W) := hraw_mono ω (by
          dsimp only [t, W]; have : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM'
          nlinarith)
        have h2 : raw ω a ≤ raw ω (t k) := hraw_mono ω (by dsimp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
        change 0 < raw ω (a + W) - raw ω a; linarith
      · rw [ofReal_min_eq]
        refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
        let τ : Fin (M + 1) → Time := fun i => a + (i.val : ℝ) * Δ
        have hτ_mono : Monotone τ := fun i₁ i₂ h => by
          dsimp only [τ]; have : (i₁.val : ℝ) ≤ (i₂.val : ℝ) := by exact_mod_cast h
          nlinarith
        have hτ0 : τ 0 = a := by dsimp only [τ]; simp
        have hτM : τ (Fin.last M) = a + W := by dsimp only [τ, W]; simp
        have hΛ_tot : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw (τ 0)) (regimeIdx sw lamSw (τ (Fin.last M))),
            ((regimeCumIntensity sw lamSw rate₁ m (τ (Fin.last M))
                - regimeCumIntensity sw lamSw rate₁ m (τ 0))
              + (regimeCumIntensity sw lamSw rate₂ m (τ (Fin.last M))
                - regimeCumIntensity sw lamSw rate₂ m (τ 0)))
            ≤ (r₁_max + r₂_max) * W := by
          rw [hτ0, hτM, Finset.sum_add_distrib]; linarith
        have hsub_ch : {ω | k_a ≤ ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card}
            ⊆ {ω | (k_a : ℝ) ≤ ∑ k : Fin M, if 0 < raw ω (τ k.succ) - raw ω (τ k.castSucc) then (1 : ℝ) else 0} := by
          intro ω hge
          have hsum_eq : (∑ k : Fin M, if 0 < raw ω (τ k.succ) - raw ω (τ k.castSucc) then (1 : ℝ) else 0)
              = (((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card : ℝ) := by
            have h1 : (∑ k : Fin M, if 0 < raw ω (τ k.succ) - raw ω (τ k.castSucc) then (1 : ℝ) else 0)
                = ∑ k ∈ Finset.range M, if 0 < raw ω (t (k + 1)) - raw ω (t k) then (1 : ℝ) else 0 := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hs1 : τ k.succ = t (k.val + 1) := by dsimp only [τ, t]; simp
              have hs0 : τ k.castSucc = t k.val := by dsimp only [τ, t]; simp
              rw [hs1, hs0]
            rw [h1, Finset.sum_boole]
          change (k_a : ℝ) ≤ _
          rw [hsum_eq]; exact_mod_cast hge
        exact (measure_mono hsub_ch).trans
          (switchedCoxRaw_slot_jumps_chernoff_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
            hm₁ hm₂ hind hlaw₁ hlaw₂ hτ_mono hΛ_in.1 hΛ_in.2 hΛ_tot)
      · have h0 : μΩ {ω | 0 < raw ω (a + W) - raw ω a} = 0 :=
          le_antisymm (hjump1.trans (by rw [ENNReal.ofReal_eq_zero.mpr hΛ_le0])) zero_le
        have hsub0 : {ω | k_a ≤ ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card}
            ⊆ {ω | 0 < raw ω (a + W) - raw ω a} := fun ω hge => by
          change k_a ≤ ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card at hge
          obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card)
          obtain ⟨hkM, hpos⟩ := Finset.mem_filter.mp hk
          have hkM' : k < M := Finset.mem_range.mp hkM
          have h1 : raw ω (t (k + 1)) ≤ raw ω (a + W) := hraw_mono ω (by
            dsimp only [t, W]; have : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM'
            nlinarith)
          have h2 : raw ω a ≤ raw ω (t k) := hraw_mono ω (by dsimp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
          change 0 < raw ω (a + W) - raw ω a; linarith
        rw [measure_mono_null hsub0 h0]; exact zero_le
      · rw [ENNReal.ofReal_one]; exact prob_le_one
    · dsimp only [pW]
      split_ifs with hrem0
      · simp
      · have hB_pos : 0 < B := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrem0)) hΔ
        exact switchedCoxRaw_sub_twoPhase_tail_le_ge hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
          hbdd₁ hbdd₂ hm₁ hm₂ hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ (by linarith) hB_pos hα0 hα1
          hm₁_max hm₂_max (mul_nonneg hr₁_nn hW_nn) (mul_nonneg hr₂_nn hW_nn) hmean_le hΛ₁ hΛ₂

/-- Base (non-Chebyshev) hybrid dyadic backlog exceedance bound for threshold `x > 0`. -/
def fpCoxBacklogBase (K₀ : ℕ) (x α m₁ m₂ r₁ r₂ : ℝ) : ℝ :=
  min 1 ((fpPauseTail (r₁ * x) ((1 - α) * x / m₁) + fpPauseTail (r₂ * x) (α * x / m₂))
    + ∑ k ∈ Finset.range K₀,
        (fpPauseTail (r₁ * (2 ^ (k + 1) * x)) ((1 - α) * (((2 : ℝ) ^ k + 1) * x) / m₁)
          + fpPauseTail (r₂ * (2 ^ (k + 1) * x)) (α * (((2 : ℝ) ^ k + 1) * x) / m₂)))

theorem fpCoxBacklogBase_nonneg (K₀ : ℕ) {x : ℝ} (hx : 0 ≤ x) (α m₁ m₂ : ℝ)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    0 ≤ fpCoxBacklogBase K₀ x α m₁ m₂ r₁ r₂ := by
  unfold fpCoxBacklogBase
  refine le_min zero_le_one (add_nonneg
    (add_nonneg (fpPauseTail_nonneg (mul_nonneg hr₁ hx) _) (fpPauseTail_nonneg (mul_nonneg hr₂ hx) _))
    (Finset.sum_nonneg fun k _ => add_nonneg
      (fpPauseTail_nonneg (by positivity) _) (fpPauseTail_nonneg (by positivity) _)))

/-- Past dirty-slot threshold `pastThresh Δ k`: `0` for `k ≤ 2`, `(k - 2) * Δ` for `k ≥ 3`. -/
def pastThresh (Δ : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 2 then 0 else ((k - 2 : ℕ) : ℝ) * Δ

/-- Base (non-Chebyshev) past dirty-slot tail `fpCoxPastBase` for `D_past(X) ≥ k`:
uses `rawBacklogGt_zero_imp_past_or_inc` with lookback `H > 0` for `k = 1, 2`, and
`fpCoxBacklogBase` at `x = (k - 2) * Δ` for `k ≥ 3`. -/
def fpCoxPastBase (K₀ : ℕ) (Δ H α m₁ m₂ r₁ r₂ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1
  else if k ≤ 2 then min 1 (fpCoxBacklogBase K₀ H α m₁ m₂ r₁ r₂ + (r₁ + r₂) * H)
  else fpCoxBacklogBase K₀ (((k - 2 : ℕ) : ℝ) * Δ) α m₁ m₂ r₁ r₂

theorem fpCoxPastBase_nonneg (K₀ : ℕ) {Δ H : ℝ} (hΔ : 0 ≤ Δ) (hH : 0 ≤ H) (α m₁ m₂ : ℝ)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (k : ℕ) :
    0 ≤ fpCoxPastBase K₀ Δ H α m₁ m₂ r₁ r₂ k := by
  unfold fpCoxPastBase
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (add_nonneg (fpCoxBacklogBase_nonneg K₀ hH α m₁ m₂ hr₁ hr₂)
      (mul_nonneg (add_nonneg hr₁ hr₂) hH))
  · exact fpCoxBacklogBase_nonneg K₀ (mul_nonneg (Nat.cast_nonneg _) hΔ) α m₁ m₂ hr₁ hr₂

/-- **Master single-Cox-queue `DynSpace`-conditional dirty-slot tail (`switchedCox_dirtySlots_tail_le`):**
for ANY `switchedCox` queue `X` over `M` slots `[a + k * Δ, a + (k + 1) * Δ]` (`Δ > 0`),
ANY dirty-slot threshold `B : ℕ`, lookback `H > 0`, and dyadic cutoff `K₀ : ℕ`:
`μΩ {ω | B ≤ #{k < M | 0 < backlog (X ω) (t k) ∨ 0 < X ω (t (k + 1)) - X ω (t k)}}`
is bounded by the pure closed-form convolution `ofReal (convTailVec fpPast fpFut B)` PLUS the
explicit linear-in-`Ivar` `k ≥ K₀` dyadic Chebyshev remainder! -/
theorem switchedCox_dirtySlots_tail_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    (hload4 : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ 1 / 4)
    (a : Time) {Δ H : ℝ} (hΔ : 0 < Δ) (hH : 0 < H) (M K₀ B : ℕ)
    {α m₁_max m₂_max r₁_max r₂_max : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm₁_max : 0 < m₁_max) (hm₂_max : 0 < m₂_max)
    (hr₁_nn : 0 ≤ r₁_max) (hr₂_nn : 0 ≤ r₂_max)
    (hmean_le : ∀ m ∈ Finset.Icc
        (regimeIdx sw lamSw (a - max ((2 ^ K₀ + 1) * H) (2 ^ K₀ * ((B : ℝ) * Δ))))
        (regimeIdx sw lamSw (a + (M : ℝ) * Δ)),
      mean₁ m ≤ m₁_max ∧ mean₂ m ≤ m₂_max)
    (hrate_le : ∀ m ∈ Finset.Icc
        (regimeIdx sw lamSw (a - max ((2 ^ K₀ + 1) * H) (2 ^ K₀ * ((B : ℝ) * Δ))))
        (regimeIdx sw lamSw (a + (M : ℝ) * Δ)),
      ∀ u ∈ Set.Icc (a - max ((2 ^ K₀ + 1) * H) (2 ^ K₀ * ((B : ℝ) * Δ))) (a + (M : ℝ) * Δ),
        rate₁ m u ≤ r₁_max ∧ rate₂ m u ≤ r₂_max) :
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let t : ℕ → Time := fun k => a + (k : ℝ) * Δ
    let Ivar : ℝ → ℝ → ℝ := fun s₁ s₂ =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s₁) (regimeIdx sw lamSw s₂),
        (2 * mean₁ m ^ 2 * (regimeCumIntensity sw lamSw rate₁ m s₂
            - regimeCumIntensity sw lamSw rate₁ m s₁)
          + 2 * mean₂ m ^ 2 * (regimeCumIntensity sw lamSw rate₂ m s₂
            - regimeCumIntensity sw lamSw rate₂ m s₁))
    let chebAt : Time → ℝ → ℝ≥0∞ := fun t₀ x =>
      ∑' k : ℕ, ENNReal.ofReal (Ivar (t₀ - 2 ^ (k + K₀ + 1) * x) t₀
        / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * x) ^ 2)
    let chebPast : ℕ → ℝ≥0∞ := fun k =>
      if k = 0 then 0 else if k ≤ 2 then chebAt (a - H) H else chebAt a (((k - 2 : ℕ) : ℝ) * Δ)
    let fpPast := fpCoxPastBase K₀ Δ H α m₁_max m₂_max r₁_max r₂_max
    let fpFut := fpCoxFutTail ((M : ℝ) * Δ) Δ α m₁_max m₂_max r₁_max r₂_max
    μΩ {ω | B ≤ ((Finset.range M).filter fun k =>
        0 < backlog (X ω) (t k) ∨ 0 < X ω (t (k + 1)) - X ω (t k)).card}
      ≤ ENNReal.ofReal (convTailVec fpPast fpFut B)
        + chebPast B
        + ∑ j ∈ Finset.Icc 1 (B - 1), chebPast (B - j) * ENNReal.ofReal (fpFut j) := by
  intro X t Ivar chebAt chebPast fpPast fpFut
  by_cases hB0 : B = 0
  · subst hB0; simp only [convTailVec, ↓reduceIte, ENNReal.ofReal_one]
    exact prob_le_one.trans (le_add_right (le_add_right le_rfl))
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_le : ∀ ω s₁ s₂, s₁ ≤ s₂ → X ω s₂ - X ω s₁ ≤ raw ω s₂ - raw ω s₁ := fun ω s₁ s₂ h12 => by
    by_cases ht : Tame (raw ω)
    · rw [show X ω = raw ω from switchedCox_eq_raw ht (hraw_mono ω)]
    · have h0 : X ω = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono ω h12)
  let D_fut : Ω → ℕ := fun ω =>
    2 * ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card
      + ⌊(raw ω (t M) - raw ω a) / Δ⌋₊
  set L_lo : Time := a - max ((2 ^ K₀ + 1) * H) (2 ^ K₀ * ((B : ℝ) * Δ))
  have hL_le_a : L_lo ≤ a := by
    dsimp only [L_lo]; have : 0 ≤ max ((2 ^ K₀ + 1) * H) (2 ^ K₀ * ((B : ℝ) * Δ)) := by positivity
    linarith
  have ha_le_R : a ≤ a + (M : ℝ) * Δ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hΔ.le]
  have hpast_le : ∀ k : ℕ, 1 ≤ k → k ≤ B →
      μΩ {ω | rawBacklogGt (raw ω) a (pastThresh Δ k)}
        ≤ ENNReal.ofReal (fpPast k) + chebPast k := fun k hk1 hkB => by
    have hk0 : k ≠ 0 := by omega
    by_cases hk2 : k ≤ 2
    · have hth : pastThresh Δ k = 0 := by unfold pastThresh; rw [ite_eq_left hk2]
      rw [hth]
      have hcov0 : {ω | rawBacklogGt (raw ω) a 0}
          ⊆ {ω | rawBacklogGt (raw ω) (a - H) H} ∪ {ω | 0 < raw ω a - raw ω (a - H)} :=
        fun ω hω => rawBacklogGt_zero_imp_past_or_inc (hraw_mono ω) hH hω
      have hge_H : L_lo ≤ (a - H) - 2 ^ K₀ * H := by
        dsimp only [L_lo]
        have h1 : (2 ^ K₀ + 1) * H ≤ max ((2 ^ K₀ + 1) * H) (2 ^ K₀ * ((B : ℝ) * Δ)) :=
          le_max_left _ _
        linarith
      have hsub_H : Finset.Icc (regimeIdx sw lamSw ((a - H) - 2 ^ K₀ * H)) (regimeIdx sw lamSw (a - H))
          ⊆ Finset.Icc (regimeIdx sw lamSw L_lo) (regimeIdx sw lamSw (a + (M : ℝ) * Δ)) :=
        Finset.Icc_subset_Icc (regimeIdx_mono hswm hlam hge_H)
          (regimeIdx_mono hswm hlam (by linarith))
      have hbl_H := switchedCoxRaw_rawBacklogGt_bessel_hybrid_le hsw0 hswm hlam hcont₁ hcont₂
        hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂ hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ hload4 K₀ (t := a - H)
        (x := H) hH hα0 hα1 hm₁_max hm₂_max hr₁_nn hr₂_nn
        (fun m hm => hmean_le m (hsub_H hm))
        (fun m hm u hu => hrate_le m (hsub_H hm) u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hbl_H' : μΩ {ω | rawBacklogGt (raw ω) (a - H) H}
          ≤ ENNReal.ofReal (fpCoxBacklogBase K₀ H α m₁_max m₂_max r₁_max r₂_max) + chebAt (a - H) H := by
        unfold fpCoxBacklogBase
        rw [ofReal_min_eq]
        by_cases hle1 : (fpPauseTail (r₁_max * H) ((1 - α) * H / m₁_max)
              + fpPauseTail (r₂_max * H) (α * H / m₂_max))
            + ∑ k ∈ Finset.range K₀,
                (fpPauseTail (r₁_max * (2 ^ (k + 1) * H)) ((1 - α) * (((2 : ℝ) ^ k + 1) * H) / m₁_max)
                  + fpPauseTail (r₂_max * (2 ^ (k + 1) * H)) (α * (((2 : ℝ) ^ k + 1) * H) / m₂_max)) ≤ 1
        · rw [min_eq_right (ENNReal.ofReal_le_ofReal hle1)]
          refine hbl_H.trans ?_
          rw [ENNReal.ofReal_add (add_nonneg (fpPauseTail_nonneg (by positivity) _) (fpPauseTail_nonneg (by positivity) _))
              (Finset.sum_nonneg fun k _ => add_nonneg (fpPauseTail_nonneg (by positivity) _) (fpPauseTail_nonneg (by positivity) _)),
            ENNReal.ofReal_sum_of_nonneg fun k _ => add_nonneg (fpPauseTail_nonneg (by positivity) _) (fpPauseTail_nonneg (by positivity) _)]
        · rw [min_eq_left (ENNReal.ofReal_le_ofReal (le_of_not_ge hle1)), ENNReal.ofReal_one]
          exact prob_le_one.trans (le_add_right le_rfl)
      have hge_aH : L_lo ≤ a - H := by
        dsimp only [L_lo]
        have h1 : (2 ^ K₀ + 1) * H ≤ max ((2 ^ K₀ + 1) * H) (2 ^ K₀ * ((B : ℝ) * Δ)) := le_max_left _ _
        have h2 : H ≤ (2 ^ K₀ + 1) * H := by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) K₀]
        linarith
      have hsub_aH : Finset.Icc (regimeIdx sw lamSw (a - H)) (regimeIdx sw lamSw a)
          ⊆ Finset.Icc (regimeIdx sw lamSw L_lo) (regimeIdx sw lamSw (a + (M : ℝ) * Δ)) :=
        Finset.Icc_subset_Icc (regimeIdx_mono hswm hlam hge_aH) (regimeIdx_mono hswm hlam ha_le_R)
      have hinc_H : μΩ {ω | 0 < raw ω a - raw ω (a - H)} ≤ ENNReal.ofReal ((r₁_max + r₂_max) * H) := by
        have hΛ₁ : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw (a - H)) (regimeIdx sw lamSw a),
            (regimeCumIntensity sw lamSw rate₁ m a - regimeCumIntensity sw lamSw rate₁ m (a - H))
            ≤ r₁_max * H := by
          have h1 := Unisono.Solutions.Adaptive.Unified.sum_mean_mul_regimeCumIntensity_le_Icc
            (sw := sw) (lamSw := lamSw) (rate₁ := rate₁) (rate₂ := fun _ _ => 0)
            (mean₁ := fun _ => 1) (mean₂ := fun _ => 0) (M₁ := M₁) (M₂ := fun _ => 0)
            (a := a - H) (b := a) (ρ := r₁_max)
            hswm hlam hcont₁ (fun _ => continuous_const) hnn₁ (fun _ _ => le_rfl) hbdd₁ (fun _ _ => le_rfl)
            (by linarith) (fun m hm u hu => by
              simpa [one_mul, zero_mul, add_zero] using (hrate_le m (hsub_aH hm) u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1)
          simpa [one_mul, zero_mul, add_zero, sub_sub_cancel] using h1
        have hΛ₂ : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw (a - H)) (regimeIdx sw lamSw a),
            (regimeCumIntensity sw lamSw rate₂ m a - regimeCumIntensity sw lamSw rate₂ m (a - H))
            ≤ r₂_max * H := by
          have h1 := Unisono.Solutions.Adaptive.Unified.sum_mean_mul_regimeCumIntensity_le_Icc
            (sw := sw) (lamSw := lamSw) (rate₁ := rate₂) (rate₂ := fun _ _ => 0)
            (mean₁ := fun _ => 1) (mean₂ := fun _ => 0) (M₁ := M₂) (M₂ := fun _ => 0)
            (a := a - H) (b := a) (ρ := r₂_max)
            hswm hlam hcont₂ (fun _ => continuous_const) hnn₂ (fun _ _ => le_rfl) hbdd₂ (fun _ _ => le_rfl)
            (by linarith) (fun m hm u hu => by
              simpa [one_mul, zero_mul, add_zero] using (hrate_le m (hsub_aH hm) u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2)
          simpa [one_mul, zero_mul, add_zero, sub_sub_cancel] using h1
        have h2p := switchedCoxRaw_sub_twoPhase_tail_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
          hbdd₁ hbdd₂ hm₁ hm₂ hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ (by linarith : a - H ≤ a) le_rfl
          hα0 hα1 hm₁_max hm₂_max (mul_nonneg hr₁_nn hH.le) (mul_nonneg hr₂_nn hH.le)
          (fun m hm => hmean_le m (hsub_aH hm)) hΛ₁ hΛ₂
        refine h2p.trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : fpPauseTail (r₁_max * H) ((1 - α) * 0 / m₁_max) ≤ r₁_max * H :=
          (min_le_right _ _).trans (min_le_left _ _)
        have h2 : fpPauseTail (r₂_max * H) (α * 0 / m₂_max) ≤ r₂_max * H :=
          (min_le_right _ _).trans (min_le_left _ _)
        linarith
      dsimp only [fpPast, chebPast, fpCoxPastBase]
      rw [ite_eq_right hk0, ite_eq_left hk2, ite_eq_right hk0, ite_eq_left hk2,
        ofReal_min_eq]
      by_cases hle1 : fpCoxBacklogBase K₀ H α m₁_max m₂_max r₁_max r₂_max + (r₁_max + r₂_max) * H ≤ 1
      · rw [min_eq_right (ENNReal.ofReal_le_ofReal hle1),
          ENNReal.ofReal_add (fpCoxBacklogBase_nonneg K₀ hH.le α m₁_max m₂_max hr₁_nn hr₂_nn)
            (mul_nonneg (add_nonneg hr₁_nn hr₂_nn) hH.le)]
        calc μΩ {ω | rawBacklogGt (raw ω) a 0}
            ≤ μΩ {ω | rawBacklogGt (raw ω) (a - H) H} + μΩ {ω | 0 < raw ω a - raw ω (a - H)} :=
              (measure_mono hcov0).trans (measure_union_le _ _)
          _ ≤ (ENNReal.ofReal (fpCoxBacklogBase K₀ H α m₁_max m₂_max r₁_max r₂_max) + chebAt (a - H) H)
              + ENNReal.ofReal ((r₁_max + r₂_max) * H) := add_le_add hbl_H' hinc_H
          _ = ENNReal.ofReal (fpCoxBacklogBase K₀ H α m₁_max m₂_max r₁_max r₂_max)
              + ENNReal.ofReal ((r₁_max + r₂_max) * H) + chebAt (a - H) H := by ac_rfl
      · rw [min_eq_left (ENNReal.ofReal_le_ofReal (le_of_not_ge hle1)), ENNReal.ofReal_one]
        exact prob_le_one.trans (le_add_right le_rfl)
    · set x : ℝ := ((k - 2 : ℕ) : ℝ) * Δ
      have hx : 0 < x := mul_pos (Nat.cast_pos.mpr (by omega)) hΔ
      have hth : pastThresh Δ k = x := by unfold pastThresh; rw [ite_eq_right hk2]
      rw [hth]
      have hge_x : L_lo ≤ a - 2 ^ K₀ * x := by
        dsimp only [L_lo, x]
        have hk_le : ((k - 2 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : k - 2 ≤ B)
        have h1 : 2 ^ K₀ * (((k - 2 : ℕ) : ℝ) * Δ) ≤ 2 ^ K₀ * ((B : ℝ) * Δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_le hΔ.le) (by positivity)
        have h2 : 2 ^ K₀ * ((B : ℝ) * Δ) ≤ max ((2 ^ K₀ + 1) * H) (2 ^ K₀ * ((B : ℝ) * Δ)) :=
          le_max_right _ _
        linarith
      have hsub_x : Finset.Icc (regimeIdx sw lamSw (a - 2 ^ K₀ * x)) (regimeIdx sw lamSw a)
          ⊆ Finset.Icc (regimeIdx sw lamSw L_lo) (regimeIdx sw lamSw (a + (M : ℝ) * Δ)) :=
        Finset.Icc_subset_Icc (regimeIdx_mono hswm hlam hge_x) (regimeIdx_mono hswm hlam ha_le_R)
      have hbl_x := switchedCoxRaw_rawBacklogGt_bessel_hybrid_le hsw0 hswm hlam hcont₁ hcont₂
        hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂ hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ hload4 K₀ (t := a)
        (x := x) hx hα0 hα1 hm₁_max hm₂_max hr₁_nn hr₂_nn
        (fun m hm => hmean_le m (hsub_x hm))
        (fun m hm u hu => hrate_le m (hsub_x hm) u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      dsimp only [fpPast, chebPast, fpCoxPastBase]
      rw [ite_eq_right hk0, ite_eq_right hk2, ite_eq_right hk0, ite_eq_right hk2]
      unfold fpCoxBacklogBase
      rw [ofReal_min_eq]
      by_cases hle1 : (fpPauseTail (r₁_max * x) ((1 - α) * x / m₁_max)
            + fpPauseTail (r₂_max * x) (α * x / m₂_max))
          + ∑ r ∈ Finset.range K₀,
              (fpPauseTail (r₁_max * (2 ^ (r + 1) * x)) ((1 - α) * (((2 : ℝ) ^ r + 1) * x) / m₁_max)
                + fpPauseTail (r₂_max * (2 ^ (r + 1) * x)) (α * (((2 : ℝ) ^ r + 1) * x) / m₂_max)) ≤ 1
      · rw [min_eq_right (ENNReal.ofReal_le_ofReal hle1)]
        refine hbl_x.trans ?_
        rw [ENNReal.ofReal_add (add_nonneg (fpPauseTail_nonneg (by positivity) _) (fpPauseTail_nonneg (by positivity) _))
            (Finset.sum_nonneg fun r _ => add_nonneg (fpPauseTail_nonneg (by positivity) _) (fpPauseTail_nonneg (by positivity) _)),
          ENNReal.ofReal_sum_of_nonneg fun r _ => add_nonneg (fpPauseTail_nonneg (by positivity) _) (fpPauseTail_nonneg (by positivity) _)]
      · rw [min_eq_left (ENNReal.ofReal_le_ofReal (le_of_not_ge hle1)), ENNReal.ofReal_one]
        exact prob_le_one.trans (le_add_right le_rfl)
  have hsub_fut : Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw (a + (M : ℝ) * Δ))
      ⊆ Finset.Icc (regimeIdx sw lamSw L_lo) (regimeIdx sw lamSw (a + (M : ℝ) * Δ)) :=
    Finset.Icc_subset_Icc_left (regimeIdx_mono hswm hlam hL_le_a)
  have hfut_le : ∀ j : ℕ, μΩ {ω | j ≤ D_fut ω} ≤ ENNReal.ofReal (fpFut j) := fun j =>
    switchedCoxRaw_futDirty_tail_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ a hΔ M hα0 hα1 hm₁_max hm₂_max hr₁_nn hr₂_nn
      (fun m hm => hmean_le m (hsub_fut hm))
      (fun m hm u hu => hrate_le m (hsub_fut hm) u ⟨by linarith [hu.1], hu.2⟩) j
  have hcov : {ω | B ≤ ((Finset.range M).filter fun k =>
        0 < backlog (X ω) (t k) ∨ 0 < X ω (t (k + 1)) - X ω (t k)).card}
      ⊆ {ω | rawBacklogGt (raw ω) a (pastThresh Δ B)}
        ∪ (⋃ j ∈ Finset.Icc 1 (B - 1),
            ({ω | rawBacklogGt (raw ω) a (pastThresh Δ (B - j))} ∩ {ω | j ≤ D_fut ω}))
        ∪ {ω | B ≤ D_fut ω} := by
    intro ω hge
    have hXt : Tame (X ω) := switchedCox_tame ..
    have hXm : Monotone (X ω) := switchedCox_monotone ..
    have hdir : ((Finset.range M).filter fun k =>
          0 < backlog (X ω) (t k) ∨ 0 < X ω (t (k + 1)) - X ω (t k)).card
        ≤ ((if 0 < backlog (X ω) a then 1 else 0) + ⌈backlog (X ω) a / Δ⌉₊)
          + (2 * ((Finset.range M).filter fun k => 0 < X ω (t (k + 1)) - X ω (t k)).card
            + ⌊(X ω (t M) - X ω a) / Δ⌋₊) :=
      cox_dirty_slots_le hXt hXm a hΔ M
    have hDfut_mono : 2 * ((Finset.range M).filter fun k => 0 < X ω (t (k + 1)) - X ω (t k)).card
          + ⌊(X ω (t M) - X ω a) / Δ⌋₊ ≤ D_fut ω := by
      refine Nat.add_le_add (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_)) ?_
      · obtain ⟨hkM, hpos⟩ := Finset.mem_filter.mp hk
        refine Finset.mem_filter.mpr ⟨hkM, lt_of_lt_of_le hpos (hX_le ω _ _ (by
          dsimp only [t]; push_cast; linarith))⟩
      · refine Nat.floor_mono (div_le_div_of_nonneg_right (hX_le ω a (t M) (by
          dsimp only [t]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hΔ.le])) hΔ.le)
    set dp : ℕ := (if 0 < backlog (X ω) a then 1 else 0) + ⌈backlog (X ω) a / Δ⌉₊
    have hsum_ge : B ≤ dp + D_fut ω := by
      change B ≤ _ at hge; omega
    have hdp_imp : ∀ k : ℕ, 1 ≤ k → k ≤ dp → rawBacklogGt (raw ω) a (pastThresh Δ k) := fun k hk1 hkdp => by
      have hbl_pos : 0 < backlog (X ω) a := by
        by_contra h0; push Not at h0
        have heq0 : backlog (X ω) a = 0 := le_antisymm h0 (backlog_nonneg _ _)
        have hdp0 : dp = 0 := by dsimp only [dp]; rw [heq0]; simp
        omega
      by_cases hk2 : k ≤ 2
      · unfold pastThresh; rw [ite_eq_left hk2]
        exact rawBacklogGt_of_backlog_gt hXt hXm (hX_le ω) hbl_pos
      · unfold pastThresh; rw [ite_eq_right hk2]
        have hceil_ge : k - 1 ≤ ⌈backlog (X ω) a / Δ⌉₊ := by
          dsimp only [dp] at hkdp; rw [ite_eq_left hbl_pos] at hkdp; omega
        have hgt : ((k - 2 : ℕ) : ℝ) < backlog (X ω) a / Δ := by
          by_contra hle; push Not at hle
          have hcl : ⌈backlog (X ω) a / Δ⌉₊ ≤ k - 2 := Nat.ceil_le.mpr hle
          omega
        exact rawBacklogGt_of_backlog_gt hXt hXm (hX_le ω) ((lt_div_iff₀ hΔ).mp hgt)
    by_cases hF0 : D_fut ω = 0
    · left; left; exact hdp_imp B (by omega) (by omega)
    · by_cases hFB : B ≤ D_fut ω
      · right; exact hFB
      · left; right
        refine Set.mem_biUnion (x := D_fut ω) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
        exact ⟨hdp_imp (B - D_fut ω) (by omega) (by omega), show D_fut ω ≤ D_fut ω from le_rfl⟩
  let τ : Fin (M + 1) → Time := fun i => a + (i.val : ℝ) * Δ
  have hτ_mono : Monotone τ := fun i₁ i₂ h => by
    dsimp only [τ]; have : (i₁.val : ℝ) ≤ (i₂.val : ℝ) := by exact_mod_cast h
    nlinarith
  have hτ0 : τ 0 = a := by dsimp only [τ]; simp
  let inc : Ω → Fin M → ℝ := fun ω k => raw ω (τ k.succ) - raw ω (τ k.castSucc)
  have hDfut_pre : ∀ j : ℕ, ∃ B_fut : Set (Fin M → ℝ),
      MeasurableSet B_fut ∧ {ω | j ≤ D_fut ω} = inc ⁻¹' B_fut := fun j => by
    let f : (Fin M → ℝ) → ℕ := fun v =>
      2 * (Finset.univ.filter fun k : Fin M => 0 < v k).card + ⌊(∑ k : Fin M, v k) / Δ⌋₊
    have hf_m : Measurable f := by
      have hm1 : Measurable fun v : Fin M → ℝ =>
          (Finset.univ.filter fun k : Fin M => 0 < v k).card := by
        have heq : (fun v : Fin M → ℝ => (Finset.univ.filter fun k : Fin M => 0 < v k).card)
            = fun v => ∑ k : Fin M, if 0 < v k then (1 : ℕ) else 0 := by
          funext v; rw [Finset.sum_boole]; simp
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun k _ =>
          measurable_const.ite (measurableSet_lt measurable_const (measurable_pi_apply k)) measurable_const
      have hm2 : Measurable fun v : Fin M → ℝ => ⌊(∑ k : Fin M, v k) / Δ⌋₊ :=
        Nat.measurable_floor.comp ((Finset.measurable_sum Finset.univ fun k _ => measurable_pi_apply k).div_const Δ)
      exact (measurable_const.mul hm1).add hm2
    refine ⟨f ⁻¹' Set.Ici j, hf_m MeasurableSet.of_discrete, ?_⟩
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, f, D_fut]
    have hcard_eq : (Finset.univ.filter fun k : Fin M => 0 < inc ω k).card
        = ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card := by
      have h1 : (Finset.univ.filter fun k : Fin M => 0 < inc ω k).card
          = ∑ k : Fin M, if 0 < inc ω k then (1 : ℕ) else 0 := by simp
      have h2 : ((Finset.range M).filter fun k => 0 < raw ω (t (k + 1)) - raw ω (t k)).card
          = ∑ k ∈ Finset.range M, if 0 < raw ω (t (k + 1)) - raw ω (t k) then (1 : ℕ) else 0 := by simp
      rw [h1, h2, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hs1 : τ k.succ = t (k.val + 1) := by dsimp only [τ, t]; simp
      have hs0 : τ k.castSucc = t k.val := by dsimp only [τ, t]; simp
      simp only [inc, hs1, hs0]
    have hsum_eq : ∑ k : Fin M, inc ω k = raw ω (t M) - raw ω a := by
      have h1 := Unisono.Solutions.Adaptive.Unified.fin_sum_univ_sub (fun i : Fin (M + 1) => raw ω (τ i))
      have hlast : τ (Fin.last M) = t M := by dsimp only [τ, t]; simp
      simpa only [inc, hlast, hτ0] using h1
    rw [hcard_eq, hsum_eq]
  have hfpPast_nn : ∀ k, 0 ≤ fpPast k := fpCoxPastBase_nonneg K₀ hΔ.le hH.le α m₁_max m₂_max hr₁_nn hr₂_nn
  have hfpFut_nn : ∀ k, 0 ≤ fpFut k := fpCoxFutTail_nonneg (mul_nonneg (Nat.cast_nonneg M) hΔ.le) hr₁_nn hr₂_nn
  unfold convTailVec
  rw [ite_eq_right hB0, ofReal_min_eq]
  by_cases hle1 : fpPast B + (∑ j ∈ Finset.Icc 1 (B - 1), fpPast (B - j) * fpFut j) + fpFut B ≤ 1
  · rw [min_eq_right (ENNReal.ofReal_le_ofReal hle1)]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (B - 1), fpPast (B - j) * fpFut j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hfpPast_nn _) (hfpFut_nn _)
    rw [ENNReal.ofReal_add (add_nonneg (hfpPast_nn B) hsum_nn) (hfpFut_nn B),
      ENNReal.ofReal_add (hfpPast_nn B) hsum_nn,
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hfpPast_nn _) (hfpFut_nn _)]
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    have h1 := measure_union_le (μ := μΩ) {ω | rawBacklogGt (raw ω) a (pastThresh Δ B)}
      (⋃ j ∈ Finset.Icc 1 (B - 1), ({ω | rawBacklogGt (raw ω) a (pastThresh Δ (B - j))} ∩ {ω | j ≤ D_fut ω}))
    have h2 : μΩ (⋃ j ∈ Finset.Icc 1 (B - 1),
          ({ω | rawBacklogGt (raw ω) a (pastThresh Δ (B - j))} ∩ {ω | j ≤ D_fut ω}))
        ≤ (∑ j ∈ Finset.Icc 1 (B - 1), ENNReal.ofReal (fpPast (B - j) * fpFut j))
          + ∑ j ∈ Finset.Icc 1 (B - 1), chebPast (B - j) * ENNReal.ofReal (fpFut j) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      obtain ⟨Bf, hBf_m, hBf_eq⟩ := hDfut_pre j
      have hth_nn : 0 ≤ pastThresh Δ (B - j) := by
        unfold pastThresh; split_ifs
        · exact le_rfl
        · exact mul_nonneg (Nat.cast_nonneg _) hΔ.le
      rw [hBf_eq, ← hτ0, switchedCoxRaw_rawBacklogGt_inter_future_eq hsw0 hswm hlam hcont₁ hcont₂
        hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂ hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ hτ_mono hBf_m hth_nn,
        hτ0, ← hBf_eq]
      have hp := hpast_le (B - j) (by omega) (by omega)
      have hf := hfut_le j
      rw [ENNReal.ofReal_mul (hfpPast_nn _), ← add_mul]
      exact mul_le_mul' hp hf
    have hpB := hpast_le B (by omega) le_rfl
    have hfB := hfut_le B
    calc μΩ ({ω | rawBacklogGt (raw ω) a (pastThresh Δ B)}
            ∪ ⋃ j ∈ Finset.Icc 1 (B - 1),
                ({ω | rawBacklogGt (raw ω) a (pastThresh Δ (B - j))} ∩ {ω | j ≤ D_fut ω}))
            + μΩ {ω | B ≤ D_fut ω}
        ≤ (μΩ {ω | rawBacklogGt (raw ω) a (pastThresh Δ B)}
            + μΩ (⋃ j ∈ Finset.Icc 1 (B - 1),
                ({ω | rawBacklogGt (raw ω) a (pastThresh Δ (B - j))} ∩ {ω | j ≤ D_fut ω})))
          + μΩ {ω | B ≤ D_fut ω} := add_le_add h1 le_rfl
      _ ≤ ((ENNReal.ofReal (fpPast B) + chebPast B)
            + ((∑ j ∈ Finset.Icc 1 (B - 1), ENNReal.ofReal (fpPast (B - j) * fpFut j))
              + ∑ j ∈ Finset.Icc 1 (B - 1), chebPast (B - j) * ENNReal.ofReal (fpFut j)))
          + ENNReal.ofReal (fpFut B) := add_le_add (add_le_add hpB h2) hfB
      _ = ENNReal.ofReal (fpPast B)
          + (∑ j ∈ Finset.Icc 1 (B - 1), ENNReal.ofReal (fpPast (B - j) * fpFut j))
          + ENNReal.ofReal (fpFut B)
          + chebPast B
          + ∑ j ∈ Finset.Icc 1 (B - 1), chebPast (B - j) * ENNReal.ofReal (fpFut j) := by ac_rfl
  · rw [min_eq_left (ENNReal.ofReal_le_ofReal (le_of_not_ge hle1)), ENNReal.ofReal_one]
    exact prob_le_one.trans (le_add_right (le_add_right le_rfl))

end CoxDirtySlotsAndIndepConv

end Unisono.Solutions.Tight


