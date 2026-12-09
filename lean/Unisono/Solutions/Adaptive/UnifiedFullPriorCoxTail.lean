/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedFullPriorTail

/-!
# Hybrid Dyadic-Chernoff Cox Backlog Tails & Single-Regime Ballot Bounds (`UnifiedFullPriorCoxTail`)

Provides sharp Cox backlog tail and multi-point reset primitives built on `UnifiedFullPriorTail`:
1. **Section 1 (`HybridDyadicChernoff`):** no-`E_load` dyadic Chebyshev
   `switchedCox_backlog_gt_dyadic_noLoad_le`, geometric tail `tsum_dyadic_chebyshev_tail_le`,
   and the hybrid dyadic-Chernoff backlog tail `switchedCox_backlog_gt_hybrid_le`.
2. **Section 2 (`ExactCoxResetAndBallot`):** exact Cox reset dichotomies
   `backlog_pos_imp_past_or_inc_or_window` and `windowBacklog_pos_imp_past_or_inc_or_window`,
   product independence `measure_iInter_inc_or_windowBacklog_eq_prod`, discrete Takács cyclic ballot
   `cyclic_ballot_card_mul_le`, and exact finite-horizon single-regime busy probability
   `switchedCoxRaw_singleRegime_windowBacklog_pos_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog hasLaw_pausedPath_sub hasIndepIncrements_pausedPath)
open Unisono.Spec.StreamingWorld (backlog_nonneg)

/-! ## Section 3: No-Load Dyadic Chebyshev & Hybrid Dyadic-Chernoff Cox Backlog Tails -/

section HybridDyadicChernoff

private theorem switchedCoxRaw_sub_stats {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {a b : Time} (hab : a ≤ b) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b)
    MemLp (fun ω => raw ω b - raw ω a) 2 μΩ
      ∧ (∫ ω, (raw ω b - raw ω a) ∂μΩ
          = ∑ m ∈ S, (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m b
              - regimeCumIntensity sw lamSw rate₁ m a)
            + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m b
              - regimeCumIntensity sw lamSw rate₂ m a)))
      ∧ Var[fun ω => raw ω b - raw ω a; μΩ]
          = ∑ m ∈ S, (2 * mean₁ m ^ 2 * (regimeCumIntensity sw lamSw rate₁ m b
              - regimeCumIntensity sw lamSw rate₁ m a)
            + 2 * mean₂ m ^ 2 * (regimeCumIntensity sw lamSw rate₂ m b
              - regimeCumIntensity sw lamSw rate₂ m a)) := by
  intro raw S
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hcell_mom : ∀ (cell : Ω → Cells) (hl : HasLaw cell (cellsLaw 1 unitExp) μΩ)
      {u v μ : ℝ}, u ≤ v →
      MemLp (fun ω => μ * (pausedPath (cell ω) v - pausedPath (cell ω) u)) 2 μΩ
        ∧ (∫ ω, μ * (pausedPath (cell ω) v - pausedPath (cell ω) u) ∂μΩ = μ * (v - u))
        ∧ Var[fun ω => μ * (pausedPath (cell ω) v - pausedPath (cell ω) u); μΩ]
            = 2 * μ ^ 2 * (v - u) := fun cell hl u v μ huv => by
    have hlaw_sub : HasLaw (fun ω => pausedPath (cell ω) v - pausedPath (cell ω) u)
        (pauseLaw (Real.toNNReal (v - u)) unitExp) μΩ := by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero huv
      rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
    have hmem0 : MemLp (fun ω => pausedPath (cell ω) v - pausedPath (cell ω) u) 2 μΩ := by
      have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (v - u))
      rw [← hlaw_sub.map_eq] at h
      exact (memLp_map_measure_iff h.aestronglyMeasurable hlaw_sub.aemeasurable).mp h
    have hint0 : ∫ ω, (pausedPath (cell ω) v - pausedPath (cell ω) u) ∂μΩ = v - u := by
      have h := hlaw_sub.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      dsimp only [Function.comp_apply] at h
      rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr huv)]
    have hvar0 : Var[fun ω => pausedPath (cell ω) v - pausedPath (cell ω) u; μΩ]
        = 2 * (v - u) := by
      rw [← variance_id_map hlaw_sub.aemeasurable, hlaw_sub.map_eq]
      show Var[fun x : ℝ => x; pauseLaw (Real.toNNReal (v - u)) unitExp] = 2 * (v - u)
      rw [variance_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr huv)]
    refine ⟨hmem0.const_mul μ, ?_, ?_⟩
    · show ∫ ω, μ * (pausedPath (cell ω) v - pausedPath (cell ω) u) ∂μΩ = μ * (v - u)
      rw [integral_const_mul, hint0]
    · show Var[fun ω => μ * (pausedPath (cell ω) v - pausedPath (cell ω) u); μΩ] = _
      rw [variance_const_mul, hvar0]; ring
  let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
  let g : (k : Fin 2 × ℤ) → Cells → ℝ := fun k c =>
    if k.1 = 0 then mean₁ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 b)
      - pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 a))
    else mean₂ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 b)
      - pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 a))
  let Z : Fin 2 × ℤ → Ω → ℝ := fun k ω => g k (if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
  have hZ_ind : iIndepFun Z μΩ := hind.comp g fun ⟨ph, m⟩ => by
    fin_cases ph <;> exact measurable_const.mul
      ((measurable_pausedPath _).sub (measurable_pausedPath _))
  have hZ_mom : ∀ k ∈ K, MemLp (Z k) 2 μΩ
      ∧ (∫ ω, Z k ω ∂μΩ = if k.1 = 0 then
          mean₁ k.2 * (regimeCumIntensity sw lamSw rate₁ k.2 b
            - regimeCumIntensity sw lamSw rate₁ k.2 a)
        else mean₂ k.2 * (regimeCumIntensity sw lamSw rate₂ k.2 b
            - regimeCumIntensity sw lamSw rate₂ k.2 a))
      ∧ Var[Z k; μΩ] = if k.1 = 0 then
          2 * mean₁ k.2 ^ 2 * (regimeCumIntensity sw lamSw rate₁ k.2 b
            - regimeCumIntensity sw lamSw rate₁ k.2 a)
        else 2 * mean₂ k.2 ^ 2 * (regimeCumIntensity sw lamSw rate₂ k.2 b
            - regimeCumIntensity sw lamSw rate₂ k.2 a) := fun ⟨ph, m⟩ _ => by
    fin_cases ph
    · simpa [Z, g] using hcell_mom (fun ω => cell₁ ω m) (hlaw₁ m)
        (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hab)
    · simpa [Z, g, h10] using hcell_mom (fun ω => cell₂ ω m) (hlaw₂ m)
        (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hab)
  have hrew : (fun ω => raw ω b - raw ω a) = ∑ k ∈ K, Z k := by
    funext ω; rw [Finset.sum_apply]; dsimp only [raw]
    rw [switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hab Finset.Subset.rfl,
      Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by simp only [Z, g, ↓reduceIte, h10]
  rw [hrew]
  refine ⟨memLp_finsetSum' K fun k hk => (hZ_mom k hk).1, ?_, ?_⟩
  · rw [show ∫ ω, (∑ k ∈ K, Z k) ω ∂μΩ = ∫ ω, ∑ k ∈ K, Z k ω ∂μΩ from by
        congr 1; funext ω; exact Finset.sum_apply ω K Z,
      integral_finsetSum K fun k hk => (hZ_mom k hk).1.integrable one_le_two,
      Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(hZ_mom (0, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)).2.1,
      (hZ_mom (1, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)).2.1]
    simp [h10]
  · rw [IndepFun.variance_sum (s := K) (fun k hk => (hZ_mom k hk).1)
        (fun i _ j _ hij => hZ_ind.indepFun hij),
      Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(hZ_mom (0, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)).2.2,
      (hZ_mom (1, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)).2.2]
    simp [h10]

private theorem switchedCoxRaw_sub_chebyshev_of_gap {Ω : Type*} [MeasurableSpace Ω]
    {μΩ : Measure Ω} [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0)
    (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    (hload4 : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ 1 / 4)
    {a b B δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hgap : δ ≤ B - (1 / 4) * (b - a)) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let Ivar : ℝ :=
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (2 * mean₁ m ^ 2 * (regimeCumIntensity sw lamSw rate₁ m b
            - regimeCumIntensity sw lamSw rate₁ m a)
          + 2 * mean₂ m ^ 2 * (regimeCumIntensity sw lamSw rate₂ m b
            - regimeCumIntensity sw lamSw rate₂ m a))
    μΩ {ω | B < raw ω b - raw ω a} ≤ ENNReal.ofReal (Ivar / δ ^ 2) := by
  intro raw Ivar
  obtain ⟨hmem, hmean, hvar⟩ := switchedCoxRaw_sub_stats hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
    hbdd₁ hbdd₂ hind hlaw₁ hlaw₂ hab
  have hmean_le : ∫ ω', (raw ω' b - raw ω' a) ∂μΩ ≤ (1 / 4) * (b - a) := by
    rw [hmean]
    exact sum_mean_mul_regimeCumIntensity_le_Icc hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hab (fun m _ u _ => hload4 m u)
  have hsub : {ω | B < raw ω b - raw ω a}
      ⊆ {ω | δ ≤ |(raw ω b - raw ω a) - ∫ ω', (raw ω' b - raw ω' a) ∂μΩ|} := fun ω hω => by
    have h1 : B < raw ω b - raw ω a := hω
    exact le_trans (by linarith [h1, hgap, hmean_le])
      (le_abs_self ((raw ω b - raw ω a) - ∫ ω', (raw ω' b - raw ω' a) ∂μΩ))
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hmem hδ).trans ?_)
  rw [hvar, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hδ)]

/-- **No-`E_load` dyadic Chebyshev tail for `backlog (switchedCox ...) t > x`:**
uses Chebyshev on `[t - x, t]` AND every dyadic shell `k : ℕ`, giving pure `O(C_var / x)`
(`(118 / 9) * C_var / x` after integration) with zero additive `E_load` floor! -/
theorem switchedCox_backlog_gt_dyadic_noLoad_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    (hload4 : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ 1 / 4)
    {t x : ℝ} (hx : 0 < x) :
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let Ivar : ℝ → ℝ → ℝ := fun a b =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (2 * mean₁ m ^ 2 * (regimeCumIntensity sw lamSw rate₁ m b
            - regimeCumIntensity sw lamSw rate₁ m a)
          + 2 * mean₂ m ^ 2 * (regimeCumIntensity sw lamSw rate₂ m b
            - regimeCumIntensity sw lamSw rate₂ m a))
    μΩ {ω | x < backlog (X ω) t}
      ≤ ENNReal.ofReal ((16 / 9) * Ivar (t - x) t / x ^ 2)
        + ∑' k : ℕ, ENNReal.ofReal (Ivar (t - 2 ^ (k + 1) * x) t
            / (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2) := by
  intro X Ivar
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_le : ∀ ω a b, a ≤ b → X ω b - X ω a ≤ raw ω b - raw ω a := fun ω a b hab => by
    by_cases ht : Tame (raw ω)
    · rw [show X ω = raw ω from switchedCox_eq_raw ht (hraw_mono ω)]
    · have h0 : X ω = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono ω hab)
  have hcov : {ω | x < backlog (X ω) t}
      ⊆ {ω | x < raw ω t - raw ω (t - x)}
        ∪ ⋃ k : ℕ, {ω | ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x)} := by
    intro ω hgt
    have hXt : Tame (X ω) := switchedCox_tame ..
    have hXm : Monotone (X ω) := switchedCox_monotone ..
    have hbl := isBacklog_backlog hXt hXm t
    have hex : ∃ s ≤ t, x < X ω t - X ω s - (t - s) := by
      by_contra hall; push Not at hall
      have hle : backlog (X ω) t ≤ x := hbl.2 fun y ⟨s, hst, hy⟩ => hy ▸ hall s hst
      linarith [show x < backlog (X ω) t from hgt]
    obtain ⟨s, hst, hsgt⟩ := hex
    by_cases hrec : t - x ≤ s
    · left; show x < raw ω t - raw ω (t - x)
      linarith [hX_le ω s t hst, hraw_mono ω hrec]
    · right
      have hdx : x < t - s := by linarith
      have hexk : ∃ k : ℕ, (2 : ℝ) ^ k * x ≤ t - s ∧ t - s < (2 : ℝ) ^ (k + 1) * x := by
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
      obtain ⟨k, hklo, hkhi⟩ := hexk
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      show ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x)
      linarith [hraw_mono ω (show t - 2 ^ (k + 1) * x ≤ s by linarith), hX_le ω s t hst]
  refine (measure_mono hcov).trans ((measure_union_le (μ := μΩ) _ _).trans (add_le_add ?_ ?_))
  · have h0 := switchedCoxRaw_sub_chebyshev_of_gap hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
      hbdd₁ hbdd₂ hind hlaw₁ hlaw₂ hload4 (a := t - x) (b := t) (B := x) (δ := (3 / 4) * x)
      (by linarith) (by positivity) (by linarith)
    refine h0.trans_eq (congrArg ENNReal.ofReal ?_); ring
  · refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
    have hk_pos : (0 : ℝ) < ((2 : ℝ) ^ k / 2 + 1) * x := by positivity
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    exact switchedCoxRaw_sub_chebyshev_of_gap hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
      hbdd₁ hbdd₂ hind hlaw₁ hlaw₂ hload4 (a := t - 2 ^ (k + 1) * x) (b := t)
      (B := ((2 : ℝ) ^ k + 1) * x) (δ := ((2 : ℝ) ^ k / 2 + 1) * x)
      (by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k + 1)]) hk_pos
      (by rw [hpow]; ring_nf; linarith)

/-- Geometric Chebyshev tail constant for dyadic shells `k ≥ K₀`:
`∑' k, 4 * 2 ^ (k + K₀) / (2 ^ (k + K₀) / 2 + 1) ^ 2 ≤ 32 / 2 ^ K₀`. -/
theorem tsum_dyadic_chebyshev_tail_le (K₀ : ℕ) :
    ∑' k : ℕ, (4 : ℝ) * (2 : ℝ) ^ (k + K₀) / ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2
      ≤ 32 / (2 : ℝ) ^ K₀ := by
  have hterm : ∀ k : ℕ, (4 : ℝ) * (2 : ℝ) ^ (k + K₀) / ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2
      ≤ (16 / (2 : ℝ) ^ K₀) * (1 / 2 : ℝ) ^ k := fun k => by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (k + K₀) := by positivity
    have hden1 : (2 : ℝ) ^ (k + K₀) / 2 < (2 : ℝ) ^ (k + K₀) / 2 + 1 := by linarith
    have hden2 : ((2 : ℝ) ^ (k + K₀) / 2) ^ 2 ≤ ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2 := by
      nlinarith
    have h1 : (4 : ℝ) * (2 : ℝ) ^ (k + K₀) / ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2
        ≤ (4 : ℝ) * (2 : ℝ) ^ (k + K₀) / ((2 : ℝ) ^ (k + K₀) / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
    refine h1.trans_eq ?_
    rw [pow_add, one_div, inv_pow]; field_simp [h2.ne']; ring
  have hsum_geom : HasSum (fun k : ℕ => (16 / (2 : ℝ) ^ K₀) * (1 / 2 : ℝ) ^ k)
      (32 / (2 : ℝ) ^ K₀) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (16 / (2 : ℝ) ^ K₀)
    convert hg using 1; ring
  have hsumm : Summable fun k : ℕ =>
      (4 : ℝ) * (2 : ℝ) ^ (k + K₀) / ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm hsum_geom.summable
  exact (hsumm.tsum_le_tsum hterm hsum_geom.summable).trans_eq hsum_geom.tsum_eq

/-- **Hybrid dyadic-Chernoff backlog tail (`switchedCox_backlog_gt_hybrid_le`):**
uses exponential compound-Poisson Chernoff (`switchedCoxRaw_sub_chernoff_le`) on `[t - x, t]` and
the first `K₀` dyadic shells (requiring `hmean_le`, `hload_le` ONLY on `[t - 2 ^ K₀ * x, t]`),
and dyadic Chebyshev for `k ≥ K₀` (zero past-regime assumptions before `t - 2 ^ K₀ * x`!). -/
theorem switchedCox_backlog_gt_hybrid_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    (hload4 : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ 1 / 4)
    (K₀ : ℕ) {t x m_max load_max : ℝ} (hx : 0 < x) (hm_max : 0 < m_max)
    (hload0 : 0 ≤ load_max) (hload_half : load_max < 1 / 2)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t - 2 ^ K₀ * x)) (regimeIdx sw lamSw t),
      mean₁ m ≤ m_max ∧ mean₂ m ≤ m_max)
    (hload_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t - 2 ^ K₀ * x)) (regimeIdx sw lamSw t),
      ∀ u ∈ Set.Icc (t - 2 ^ K₀ * x) t, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ load_max) :
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let Ivar : ℝ → ℝ → ℝ := fun a b =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (2 * mean₁ m ^ 2 * (regimeCumIntensity sw lamSw rate₁ m b
            - regimeCumIntensity sw lamSw rate₁ m a)
          + 2 * mean₂ m ^ 2 * (regimeCumIntensity sw lamSw rate₂ m b
            - regimeCumIntensity sw lamSw rate₂ m a))
    μΩ {ω | x < backlog (X ω) t}
      ≤ ENNReal.ofReal (Real.exp (-(x / m_max) * (1 - Real.sqrt load_max) ^ 2))
        + ∑ k ∈ Finset.range K₀, ENNReal.ofReal (Real.exp
            (-(((2 : ℝ) ^ k + 1) * x / m_max)
              * (1 - Real.sqrt (load_max * (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k + 1))) ^ 2))
        + ∑' k : ℕ, ENNReal.ofReal (Ivar (t - 2 ^ (k + K₀ + 1) * x) t
            / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * x) ^ 2) := by
  intro X Ivar
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_le : ∀ ω a b, a ≤ b → X ω b - X ω a ≤ raw ω b - raw ω a := fun ω a b hab => by
    by_cases ht : Tame (raw ω)
    · rw [show X ω = raw ω from switchedCox_eq_raw ht (hraw_mono ω)]
    · have h0 : X ω = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono ω hab)
  have hcov : {ω | x < backlog (X ω) t}
      ⊆ {ω | x < raw ω t - raw ω (t - x)}
        ∪ (⋃ k ∈ Finset.range K₀,
            {ω | ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x)})
        ∪ ⋃ k : ℕ,
            {ω | ((2 : ℝ) ^ (k + K₀) + 1) * x < raw ω t - raw ω (t - 2 ^ (k + K₀ + 1) * x)} := by
    intro ω hgt
    have hXt : Tame (X ω) := switchedCox_tame ..
    have hXm : Monotone (X ω) := switchedCox_monotone ..
    have hbl := isBacklog_backlog hXt hXm t
    have hex : ∃ s ≤ t, x < X ω t - X ω s - (t - s) := by
      by_contra hall; push Not at hall
      have hle : backlog (X ω) t ≤ x := hbl.2 fun y ⟨s, hst, hy⟩ => hy ▸ hall s hst
      linarith [show x < backlog (X ω) t from hgt]
    obtain ⟨s, hst, hsgt⟩ := hex
    by_cases hrec : t - x ≤ s
    · left; left; show x < raw ω t - raw ω (t - x)
      linarith [hX_le ω s t hst, hraw_mono ω hrec]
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
        linarith [hraw_mono ω (show t - 2 ^ (k + 1) * x ≤ s by linarith), hX_le ω s t hst]
      by_cases hk : k < K₀
      · left; right; exact Set.mem_biUnion (Finset.mem_range.mpr hk) hsh
      · right; refine Set.mem_iUnion.mpr ⟨k - K₀, ?_⟩
        change ((2 : ℝ) ^ (k - K₀ + K₀) + 1) * x < raw ω t - raw ω (t - 2 ^ (k - K₀ + K₀ + 1) * x)
        have hadd : k - K₀ + K₀ = k := Nat.sub_add_cancel (Nat.le_of_not_lt hk)
        rwa [hadd]
  have h_sub_Icc : ∀ {a : Time}, t - 2 ^ K₀ * x ≤ a → a ≤ t →
      Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw t)
        ⊆ Finset.Icc (regimeIdx sw lamSw (t - 2 ^ K₀ * x)) (regimeIdx sw lamSw t) :=
    fun ha _ => Finset.Icc_subset_Icc_left (regimeIdx_mono hswm hlam ha)
  refine (measure_mono hcov).trans ((measure_union_le (μ := μΩ) _ _).trans
    (add_le_add ((measure_union_le (μ := μΩ) _ _).trans (add_le_add ?_ ?_)) ?_))
  · have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ K₀ := by exact_mod_cast Nat.one_le_two_pow
    have hge : t - 2 ^ K₀ * x ≤ t - x := by nlinarith
    have hc := switchedCoxRaw_sub_chernoff_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
      hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂ (s := t - x) (t := t) (m_max := m_max)
      (load_max := load_max) (B := x) (by linarith) hm_max hload0 hx (by nlinarith)
      (fun m hm => hmean_le m (h_sub_Icc hge (by linarith) hm))
      (fun m hm u hu => hload_le m (h_sub_Icc hge (by linarith) hm) u ⟨by linarith [hu.1], hu.2⟩)
    refine hc.trans_eq (congrArg ENNReal.ofReal ?_)
    have hrew : load_max * (t - (t - x)) / x = load_max := by field_simp [hx.ne']; ring
    rw [hrew]
  · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk_lt : k < K₀ := Finset.mem_range.mp hk
    have h2le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K₀ := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hk_lt
    have hge : t - 2 ^ K₀ * x ≤ t - 2 ^ (k + 1) * x := by nlinarith
    have hB_pos : 0 < ((2 : ℝ) ^ k + 1) * x := by positivity
    have hρ_lt : load_max * (t - (t - 2 ^ (k + 1) * x)) < ((2 : ℝ) ^ k + 1) * x := by
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      rw [sub_sub_cancel, hpow]
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k]
    have hc := switchedCoxRaw_sub_chernoff_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
      hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂ (s := t - 2 ^ (k + 1) * x) (t := t) (m_max := m_max)
      (load_max := load_max) (B := ((2 : ℝ) ^ k + 1) * x)
      (by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k + 1)]) hm_max hload0 hB_pos hρ_lt
      (fun m hm => hmean_le m (h_sub_Icc hge
        (by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k + 1)]) hm))
      (fun m hm u hu => hload_le m (h_sub_Icc hge
        (by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k + 1)]) hm)
        u ⟨by linarith [hu.1], hu.2⟩)
    refine hc.trans_eq (congrArg ENNReal.ofReal ?_)
    have hrew : load_max * (t - (t - 2 ^ (k + 1) * x)) / (((2 : ℝ) ^ k + 1) * x)
        = load_max * (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k + 1) := by
      rw [sub_sub_cancel]; field_simp [hx.ne', (show (0 : ℝ) < (2 : ℝ) ^ k + 1 by positivity).ne']
    rw [hrew]
  · refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
    have hk_pos : (0 : ℝ) < ((2 : ℝ) ^ (k + K₀) / 2 + 1) * x := by positivity
    have hpow : (2 : ℝ) ^ (k + K₀ + 1) = 2 * (2 : ℝ) ^ (k + K₀) := by ring
    exact switchedCoxRaw_sub_chebyshev_of_gap hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
      hbdd₁ hbdd₂ hind hlaw₁ hlaw₂ hload4 (a := t - 2 ^ (k + K₀ + 1) * x) (b := t)
      (B := ((2 : ℝ) ^ (k + K₀) + 1) * x) (δ := ((2 : ℝ) ^ (k + K₀) / 2 + 1) * x)
      (by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k + K₀ + 1)]) hk_pos
      (by rw [hpow]; ring_nf; linarith)

end HybridDyadicChernoff

/-! ## Section 4: Exact Cox Reset, Window-Backlog Independence, & Single-Regime Ballot Bound -/

section ExactCoxResetAndBallot

/-- **Exact Cox reset dichotomy (`backlog_pos_imp_past_or_inc_or_window`):**
for any tame monotone `X`, `t₁ ≤ t₂`, and split `α : ℝ`, if `0 < backlog X t₂`, then either
`α < backlog X t₁`, or `(t₂ - t₁) - α < X t₂ - X t₁`, or `0 < windowBacklog X (t₂ - t₁) t₂`. -/
theorem backlog_pos_imp_past_or_inc_or_window {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    {t₁ t₂ α : Time} (_h12 : t₁ ≤ t₂) (hpos : 0 < backlog X t₂) :
    α < backlog X t₁ ∨ (t₂ - t₁) - α < X t₂ - X t₁ ∨ 0 < windowBacklog X (t₂ - t₁) t₂ := by
  by_contra hnot; push Not at hnot
  obtain ⟨h1, h2, h3⟩ := hnot
  have hbl2 := isBacklog_backlog ht hm t₂
  have hbl1 := isBacklog_backlog ht hm t₁
  have hwb_bdd : BddAbove {x : ℝ | ∃ s, t₂ - (t₂ - t₁) ≤ s ∧ s ≤ t₂
      ∧ x = X t₂ - X s - (t₂ - s)} :=
    ⟨X t₂ - X t₁, fun _ ⟨s, hlo, _, hx⟩ => by rw [hx]; linarith [hm (show t₁ ≤ s by linarith)]⟩
  have hle0 : backlog X t₂ ≤ 0 := hbl2.2 fun y ⟨s, hst2, hy⟩ => by
    rw [hy]
    by_cases hs1 : t₁ ≤ s
    · exact (le_csSup hwb_bdd ⟨s, by linarith, hst2, rfl⟩).trans h3
    · push Not at hs1
      have hp1 : X t₁ - X s - (t₁ - s) ≤ backlog X t₁ := hbl1.1 ⟨s, hs1.le, rfl⟩
      linarith
  linarith

/-- **Exact window-backlog reset dichotomy (`windowBacklog_pos_imp_past_or_inc_or_window`):**
for monotone `X`, `t₀ ≤ t₁ ≤ t₂`, and split `α : ℝ`, if `0 < windowBacklog X (t₂ - t₀) t₂`,
then either `α < windowBacklog X (t₁ - t₀) t₁`, or `(t₂ - t₁) - α < X t₂ - X t₁`, or
`0 < windowBacklog X (t₂ - t₁) t₂`. -/
theorem windowBacklog_pos_imp_past_or_inc_or_window {X : Time → ℝ} (hm : Monotone X)
    {t₀ t₁ t₂ α : Time} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (hpos : 0 < windowBacklog X (t₂ - t₀) t₂) :
    α < windowBacklog X (t₁ - t₀) t₁ ∨ (t₂ - t₁) - α < X t₂ - X t₁
      ∨ 0 < windowBacklog X (t₂ - t₁) t₂ := by
  by_contra hnot; push Not at hnot
  obtain ⟨h1, h2, h3⟩ := hnot
  have hbdd1 : BddAbove {x : ℝ | ∃ s, t₁ - (t₁ - t₀) ≤ s ∧ s ≤ t₁
      ∧ x = X t₁ - X s - (t₁ - s)} :=
    ⟨X t₁ - X t₀, fun _ ⟨s, hlo, _, hx⟩ => by rw [hx]; linarith [hm (show t₀ ≤ s by linarith)]⟩
  have hbdd2 : BddAbove {x : ℝ | ∃ s, t₂ - (t₂ - t₁) ≤ s ∧ s ≤ t₂
      ∧ x = X t₂ - X s - (t₂ - s)} :=
    ⟨X t₂ - X t₁, fun _ ⟨s, hlo, _, hx⟩ => by rw [hx]; linarith [hm (show t₁ ≤ s by linarith)]⟩
  have hne : ({x : ℝ | ∃ s, t₂ - (t₂ - t₀) ≤ s ∧ s ≤ t₂
      ∧ x = X t₂ - X s - (t₂ - s)} : Set ℝ).Nonempty :=
    ⟨0, t₂, by linarith, le_rfl, by simp⟩
  have hle0 : windowBacklog X (t₂ - t₀) t₂ ≤ 0 := csSup_le hne fun y ⟨s, hlo, hhi, hy⟩ => by
    rw [hy]
    by_cases hs1 : t₁ ≤ s
    · exact (le_csSup hbdd2 ⟨s, by linarith, hhi, rfl⟩).trans h3
    · push Not at hs1
      have hp1 : X t₁ - X s - (t₁ - s) ≤ windowBacklog X (t₁ - t₀) t₁ :=
        le_csSup hbdd1 ⟨s, by linarith, hs1.le, rfl⟩
      linarith
  linarith

private theorem iIndepFun_blocks_cox {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Countable ι] {κ : ι → Type*} [∀ i, Countable (κ i)]
    {β : Type*} [MeasurableSpace β] {X : (i : ι) → κ i → Ω → β}
    (hX : ∀ i j, AEMeasurable (X i j) P)
    (h : iIndepFun (fun p : (Σ i, κ i) => X p.1 p.2) P) :
    iIndepFun (fun i ω (j : κ i) => X i j ω) P := by
  have hblock : ∀ i, AEMeasurable (fun ω (j : κ i) => X i j ω) P := fun i =>
    aemeasurable_pi_iff.mpr fun j => hX i j
  have hpairs : AEMeasurable (fun ω (p : Σ i, κ i) => X p.1 p.2 ω) P :=
    aemeasurable_pi_iff.mpr fun p => hX p.1 p.2
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hblock]
  have hlaw := (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
    (fun p : (Σ i, κ i) => hX p.1 p.2)).mp h
  have hcurry : (fun ω (i : ι) (j : κ i) => X i j ω)
      = (MeasurableEquiv.piCurry (fun _ _ => β)) ∘ (fun ω (p : Σ i, κ i) => X p.1 p.2 ω) := rfl
  have hin : ∀ i, P.map (fun ω (j : κ i) => X i j ω)
      = Measure.infinitePi fun j => P.map (X i j) := fun i =>
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀' (hX i)).mp
      (h.precomp (g := fun j : κ i => (⟨i, j⟩ : Σ i, κ i)) sigma_mk_injective)
  rw [hcurry, ← AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.piCurry (fun _ _ => β)).measurable.aemeasurable hpairs, hlaw,
    Measure.infinitePi_map_piCurry (X := fun _ _ => β) (fun i j => P.map (X i j))]
  simp only [hin]

/-- Dyadic-grid monotone approximation of `{B < windowBacklog X (b - a) b}` for monotone `X` and
`a < b`. -/
private theorem windowBacklog_gt_eq_iUnion_dyadic {X : Time → ℝ} (hm : Monotone X)
    {a b B : ℝ} (hab : a < b) (hB : 0 ≤ B) :
    {_s : Unit | B < windowBacklog X (b - a) b}
      = ⋃ q : ℕ, {_s : Unit | ∃ r ∈ Finset.Icc (1 : ℕ) (2 ^ q),
          B + (r : ℝ) * ((b - a) / (2 : ℝ) ^ q)
            < X b - X (b - (r : ℝ) * ((b - a) / (2 : ℝ) ^ q))} := by
  ext ⟨⟩
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  have hL : 0 < b - a := sub_pos.mpr hab
  have hbdd : BddAbove {x : ℝ | ∃ s, b - (b - a) ≤ s ∧ s ≤ b ∧ x = X b - X s - (b - s)} :=
    ⟨X b - X a, fun _ ⟨s, hlo, _, hx⟩ => by rw [hx]; linarith [hm (show a ≤ s by linarith)]⟩
  have hne : ({x : ℝ | ∃ s, b - (b - a) ≤ s ∧ s ≤ b ∧ x = X b - X s - (b - s)} : Set ℝ).Nonempty :=
    ⟨0, b, by linarith, le_rfl, by simp⟩
  constructor
  · intro hlt
    obtain ⟨_, ⟨s, hlo, hhi, rfl⟩, hs_lt⟩ := (lt_csSup_iff hbdd hne).mp hlt
    have hs_lt_b : s < b := by
      rcases eq_or_lt_of_le hhi with rfl | h
      · linarith
      · exact h
    set δ : ℝ := (X b - X s - (b - s)) - B
    have hδ : 0 < δ := sub_pos.mpr hs_lt
    obtain ⟨q, hq⟩ := exists_nat_gt ((b - a) / δ)
    have h2q_gt : (b - a) / δ < (2 : ℝ) ^ q :=
      hq.trans (by exact_mod_cast Nat.lt_two_pow_self (n := q))
    have hstep_lt : (b - a) / (2 : ℝ) ^ q < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hδ).mp h2q_gt
      linarith
    set h : ℝ := (b - a) / (2 : ℝ) ^ q
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    set r : ℕ := ⌈(b - s) / h⌉₊
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by
      intro hr0; rw [Nat.ceil_eq_zero] at hr0
      have : 0 < (b - s) / h := div_pos (sub_pos.mpr hs_lt_b) hh_pos
      linarith)
    have hr_le : r ≤ 2 ^ q := by
      refine Nat.ceil_le.mpr ?_
      have h1 : b - s ≤ b - a := by linarith
      calc (b - s) / h ≤ (b - a) / h := div_le_div_of_nonneg_right h1 hh_pos.le
        _ = ((2 ^ q : ℕ) : ℝ) := by dsimp only [h]; push_cast; field_simp
    have hle_s : b - (r : ℝ) * h ≤ s := by
      have h1 : (b - s) / h ≤ (r : ℝ) := Nat.le_ceil _
      have h2 := (div_le_iff₀ hh_pos).mp h1
      linarith
    have hlt_rh : (r : ℝ) * h < (b - s) + h := by
      have h1 : (r : ℝ) < (b - s) / h + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hhi) hh_pos.le)
      have h2 := mul_lt_mul_of_pos_right h1 hh_pos
      rw [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at h2
      exact h2
    refine ⟨q, r, Finset.mem_Icc.mpr ⟨hr1, hr_le⟩, ?_⟩
    have hmono := hm hle_s
    linarith
  · rintro ⟨q, r, hr, hlt⟩
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    set h : ℝ := (b - a) / (2 : ℝ) ^ q
    have hr_le_L : (r : ℝ) * h ≤ b - a := by
      have hrR : (r : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast hr2
      calc (r : ℝ) * h ≤ (2 : ℝ) ^ q * ((b - a) / (2 : ℝ) ^ q) :=
            mul_le_mul_of_nonneg_right hrR (by dsimp only [h]; positivity)
        _ = b - a := mul_div_cancel₀ _ (by positivity)
    have hmem : X b - X (b - (r : ℝ) * h) - (b - (b - (r : ℝ) * h))
        ∈ {x : ℝ | ∃ s, b - (b - a) ≤ s ∧ s ≤ b ∧ x = X b - X s - (b - s)} :=
      ⟨b - (r : ℝ) * h, by linarith, by nlinarith [show (0 : ℝ) ≤ (r : ℝ) * h by positivity], rfl⟩
    have hle := le_csSup hbdd hmem
    dsimp only [windowBacklog]
    linarith

/-- **Product independence of disjoint-window `(inc ∨ windowBacklog)` events for `switchedCoxRaw`:**
for any strictly increasing `τ : Fin (K + 1) → Time` and thresholds `B, C : Fin K → ℝ` (`0 ≤ B k`),
the `K` disjoint-interval events
`{ω | C k < raw ω (τ k.succ) - raw ω (τ k.castSucc)`
`     ∨ B k < windowBacklog (raw ω) (τ k.succ - τ k.castSucc) (τ k.succ)}`
have exact product measure under `μΩ`. -/
theorem measure_iInter_inc_or_windowBacklog_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    {μΩ : Measure Ω} [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0)
    (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {K : ℕ} {τ : Fin (K + 1) → Time} (hτ : StrictMono τ)
    (B C : Fin K → ℝ) (hB : ∀ k, 0 ≤ B k) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ (⋂ k : Fin K, {ω | C k < raw ω (τ k.succ) - raw ω (τ k.castSucc)
        ∨ B k < windowBacklog (raw ω) (τ k.succ - τ k.castSucc) (τ k.succ)})
      = ∏ k : Fin K, μΩ {ω | C k < raw ω (τ k.succ) - raw ω (τ k.castSucc)
        ∨ B k < windowBacklog (raw ω) (τ k.succ - τ k.castSucc) (τ k.succ)} := by
  intro raw
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hraw_ind := switchedCoxRaw_hasIndepIncrements hsw0 hswm hlam
    (mean₁ := mean₁) (mean₂ := mean₂) hcont₁ hcont₂ hnn₁ hnn₂
    hbdd₁ hbdd₂ hind hlaw₁ hlaw₂
  have hraw_aem : ∀ u : Time, AEMeasurable (fun ω => raw ω u) μΩ := fun u =>
    Finset.aemeasurable_fun_sum _ fun m _ =>
      (((measurable_pausedPath _).const_mul (mean₁ m)).comp_aemeasurable (hlaw₁ m).aemeasurable).add
        (((measurable_pausedPath _).const_mul (mean₂ m)).comp_aemeasurable (hlaw₂ m).aemeasurable)
  let E : Fin K → Set Ω := fun k =>
    {ω | C k < raw ω (τ k.succ) - raw ω (τ k.castSucc)
      ∨ B k < windowBacklog (raw ω) (τ k.succ - τ k.castSucc) (τ k.succ)}
  let En : Fin K → ℕ → Set Ω := fun k q =>
    {ω | C k < raw ω (τ k.succ) - raw ω (τ k.castSucc)
      ∨ ∃ r ∈ Finset.Icc (1 : ℕ) (2 ^ q),
          B k + (r : ℝ) * ((τ k.succ - τ k.castSucc) / (2 : ℝ) ^ q)
            < raw ω (τ k.succ)
              - raw ω (τ k.succ - (r : ℝ) * ((τ k.succ - τ k.castSucc) / (2 : ℝ) ^ q))}
  have hEn_mono : ∀ k : Fin K, Monotone (En k) := fun k q₁ q₂ hq ω hω => by
    rcases hω with hC | ⟨r, hr, hlt⟩
    · exact Or.inl hC
    · right
      obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
      set d : ℕ := q₂ - q₁
      refine ⟨r * 2 ^ d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      · calc r * 2 ^ d ≤ 2 ^ q₁ * 2 ^ d := Nat.mul_le_mul_right _ hr2
          _ = 2 ^ q₂ := by rw [← pow_add, Nat.add_sub_cancel' hq]
      · have hrew : ((r * 2 ^ d : ℕ) : ℝ) * ((τ k.succ - τ k.castSucc) / (2 : ℝ) ^ q₂)
            = (r : ℝ) * ((τ k.succ - τ k.castSucc) / (2 : ℝ) ^ q₁) := by
          have hpow : (2 : ℝ) ^ q₂ = (2 : ℝ) ^ q₁ * (2 : ℝ) ^ d := by
            rw [← pow_add, Nat.add_sub_cancel' hq]
          push_cast; rw [hpow]; field_simp
        rwa [hrew]
  have hE_eq : ∀ k : Fin K, E k = ⋃ q : ℕ, En k q := fun k => by
    ext ω; simp only [E, En, Set.mem_ofPred_eq, Set.mem_iUnion]
    have hsub := congrArg (fun S : Set Unit => () ∈ S)
      (windowBacklog_gt_eq_iUnion_dyadic (hraw_mono ω) (hτ (Fin.castSucc_lt_succ (i := k))) (hB k))
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hsub
    rw [hsub]
    exact ⟨fun h => h.elim (fun hC => ⟨0, Or.inl hC⟩) (fun ⟨q, hq⟩ => ⟨q, Or.inr hq⟩),
      fun ⟨q, hq⟩ => hq.elim Or.inl (fun h => Or.inr ⟨q, h⟩)⟩
  have hInter_eq : (⋂ k : Fin K, E k) = ⋃ q : ℕ, ⋂ k : Fin K, En k q := by
    ext ω; simp only [Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h
      have hex : ∀ k : Fin K, ∃ q, ω ∈ En k q := fun k => Set.mem_iUnion.mp ((hE_eq k) ▸ h k)
      choose qs hqs using hex
      refine ⟨Finset.univ.sup qs, fun k => hEn_mono k (Finset.le_sup (Finset.mem_univ k)) (hqs k)⟩
    · rintro ⟨q, hq⟩ k; rw [hE_eq k]; exact Set.mem_iUnion.mpr ⟨q, hq k⟩
  -- For each fixed `q : ℕ`, prove `μΩ (⋂ k, En k q) = ∏ k, μΩ (En k q)` via refined grid!
  have hprod_q : ∀ q : ℕ, μΩ (⋂ k : Fin K, En k q) = ∏ k : Fin K, μΩ (En k q) := fun q => by
    set m : ℕ := 2 ^ q
    have hm_pos : 0 < m := by positivity
    let grid : Fin (K * m + 1) → Time := fun idx =>
      if hlt : idx.val < K * m then
        let k : Fin K := ⟨idx.val / m, Nat.div_lt_of_lt_mul (by linarith [mul_comm K m, hlt])⟩
        let j : ℕ := idx.val % m
        τ k.castSucc + (j : ℝ) * ((τ k.succ - τ k.castSucc) / (m : ℝ))
      else τ (Fin.last K)
    have hgrid_step : ∀ (k : Fin K) (j : ℕ) (hj : j ≤ m),
        grid ⟨k.val * m + j, by nlinarith [k.isLt]⟩
          = τ k.castSucc + (j : ℝ) * ((τ k.succ - τ k.castSucc) / (m : ℝ)) := fun k j hj => by
      rcases eq_or_lt_of_le hj with rfl | hj_lt
      · have hval : k.val * m + m = (k.val + 1) * m := by ring
        have hstep_end : τ k.castSucc + (m : ℝ) * ((τ k.succ - τ k.castSucc) / (m : ℝ))
            = τ k.succ := by
          rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne']; ring
        rw [hstep_end]
        by_cases hlt : k.val * m + m < K * m
        · simp only [grid, hlt, ↓reduceDIte]
          have hdiv : (k.val * m + m) / m = k.val + 1 := by
            rw [hval, Nat.mul_div_cancel _ hm_pos]
          have hmod : (k.val * m + m) % m = 0 := by
            rw [hval, Nat.mul_mod_left]
          simp only [hdiv, hmod, Nat.cast_zero, zero_mul, add_zero]
          congr 1
        · simp only [grid, hlt, ↓reduceDIte]
          have hk1 : k.val + 1 = K := by nlinarith [k.isLt]
          congr 1; ext; exact hk1.symm
      · have hlt : k.val * m + j < K * m := by nlinarith [k.isLt]
        simp only [grid, hlt, ↓reduceDIte]
        have hdiv : (k.val * m + j) / m = k.val := by
          rw [add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hj_lt, zero_add]
        have hmod : (k.val * m + j) % m = j := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
        simp only [hdiv, hmod]
    have hgrid_mono : Monotone grid := by
      refine Fin.monotone_iff_le_succ.mpr fun i => ?_
      have hi_lt : i.val < K * m := i.isLt
      let k : Fin K := ⟨i.val / m, Nat.div_lt_of_lt_mul (by linarith [mul_comm K m, hi_lt])⟩
      let j : ℕ := i.val % m
      have hij : i.val = k.val * m + j := by
        dsimp only [k, j]; linarith [Nat.div_add_mod i.val m, mul_comm m (i.val / m)]
      have hj_lt : j < m := Nat.mod_lt _ hm_pos
      have h1 : grid i.castSucc = grid ⟨k.val * m + j, by omega⟩ := by
        congr 1; ext; exact hij
      have h2 : grid i.succ = grid ⟨k.val * m + (j + 1), by omega⟩ := by
        congr 1; ext; simp [hij, add_assoc]
      rw [h1, h2, hgrid_step k j hj_lt.le, hgrid_step k (j + 1) hj_lt]
      have hdiff : 0 ≤ (τ k.succ - τ k.castSucc) / (m : ℝ) :=
        div_nonneg (sub_nonneg.mpr (hτ (Fin.castSucc_lt_succ)).le) (Nat.cast_nonneg m)
      push_cast; nlinarith
    have hind_all := hraw_ind (K * m) grid hgrid_mono
    let idxOf : Fin K → Fin m → Fin (K * m) := fun k j =>
      ⟨k.val * m + j.val, by nlinarith [k.isLt, j.isLt]⟩
    let blk : Fin K → Ω → (Fin m → ℝ) := fun k ω j =>
      raw ω (grid (idxOf k j).succ) - raw ω (grid (idxOf k j).castSucc)
    have hblk_ind : iIndepFun blk μΩ := by
      have hinj : Function.Injective (fun p : (Σ _ : Fin K, Fin m) => idxOf p.1 p.2) := by
        intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
        have hval : k₁.val * m + j₁.val = k₂.val * m + j₂.val := congrArg Fin.val heq
        have hd1 : (k₁.val * m + j₁.val) / m = k₁.val := by
          rw [add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j₁.isLt, zero_add]
        have hd2 : (k₂.val * m + j₂.val) / m = k₂.val := by
          rw [add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j₂.isLt, zero_add]
        have hm1 : (k₁.val * m + j₁.val) % m = j₁.val := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₁.isLt]
        have hm2 : (k₂.val * m + j₂.val) % m = j₂.val := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₂.isLt]
        have hk_eq : k₁ = k₂ := Fin.ext (by rw [← hd1, hval, hd2])
        have hj_eq : j₁ = j₂ := Fin.ext (by rw [← hm1, hval, hm2])
        subst hk_eq; subst hj_eq; rfl
      have hpre := hind_all.precomp hinj
      exact iIndepFun_blocks_cox (X := fun (k : Fin K) (j : Fin m) ω =>
          raw ω (grid (idxOf k j).succ) - raw ω (grid (idxOf k j).castSucc))
        (fun k j => (hraw_aem _).sub (hraw_aem _)) hpre
    -- Express `En k q` as `(blk k) ⁻¹' A_k` for measurable `A_k : Set (Fin m → ℝ)`:
    let A_k : Fin K → Set (Fin m → ℝ) := fun k =>
      {v : Fin m → ℝ | C k < ∑ j : Fin m, v j
        ∨ ∃ r ∈ Finset.Icc (1 : ℕ) m,
            B k + (r : ℝ) * ((τ k.succ - τ k.castSucc) / (m : ℝ))
              < ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - r ≤ j.val), v j}
    have hA_m : ∀ k, MeasurableSet (A_k k) := fun k => by
      have heq : A_k k = {v : Fin m → ℝ | C k < ∑ j : Fin m, v j}
          ∪ ⋃ r ∈ Finset.Icc (1 : ℕ) m,
              {v : Fin m → ℝ | B k + (r : ℝ) * ((τ k.succ - τ k.castSucc) / (m : ℝ))
                < ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - r ≤ j.val), v j} := by
        ext v; simp [A_k]
      rw [heq]
      exact (measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ =>
        measurable_pi_apply j)).union
        (MeasurableSet.biUnion (Set.to_countable _) fun r _ =>
          measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ =>
            measurable_pi_apply j))
    have hEn_pre : ∀ k, En k q = (blk k) ⁻¹' (A_k k) := fun k => by
      ext ω; simp only [En, A_k, Set.mem_preimage, Set.mem_ofPred_eq]
      have hsum_tail : ∀ r ≤ m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - r ≤ j.val), blk k ω j
            = raw ω (grid ⟨k.val * m + m, by nlinarith [k.isLt]⟩)
              - raw ω (grid ⟨k.val * m + (m - r), by nlinarith [k.isLt, Nat.sub_le m r]⟩) :=
        fun r hr => by
        induction r with
        | zero =>
          have hempty : Finset.univ.filter (fun j : Fin m => m - 0 ≤ j.val) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, Nat.sub_zero, not_le]; exact j.isLt
          rw [hempty, Finset.sum_empty]
          have heq : (⟨k.val * m + (m - 0),
                by nlinarith [k.isLt, Nat.sub_le m 0]⟩ : Fin (K * m + 1))
              = ⟨k.val * m + m, by nlinarith [k.isLt]⟩ := by ext; simp
          rw [heq, sub_self]
        | succ r ih =>
          have hidx_lt : m - (r + 1) < m := by omega
          let j₀ : Fin m := ⟨m - (r + 1), hidx_lt⟩
          have hfilt : Finset.univ.filter (fun j : Fin m => m - (r + 1) ≤ j.val)
              = insert j₀ (Finset.univ.filter (fun j : Fin m => m - r ≤ j.val)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, j₀]; omega
          have hnot : j₀ ∉ Finset.univ.filter (fun j : Fin m => m - r ≤ j.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, j₀]; omega
          rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
          dsimp only [blk, idxOf, j₀]
          have h1 : (⟨k.val * m + (m - (r + 1)), by nlinarith [k.isLt]⟩ : Fin (K * m)).succ
              = ⟨k.val * m + (m - r), by nlinarith [k.isLt, Nat.sub_le m r]⟩ := by
            ext; simp; omega
          have h2 : (⟨k.val * m + (m - (r + 1)), by nlinarith [k.isLt]⟩ : Fin (K * m)).castSucc
              = ⟨k.val * m + (m - (r + 1)), by nlinarith [k.isLt]⟩ := rfl
          rw [h1, h2]; ring
      have hfull : ∑ j : Fin m, blk k ω j = raw ω (τ k.succ) - raw ω (τ k.castSucc) := by
        have hf : (Finset.univ : Finset (Fin m))
            = Finset.univ.filter (fun j : Fin m => m - m ≤ j.val) := by
          ext j; simp
        rw [hf, hsum_tail m le_rfl, hgrid_step k m le_rfl, hgrid_step k (m - m) (Nat.sub_le m m)]
        have hstep_end :
            τ k.castSucc + (m : ℝ) * ((τ k.succ - τ k.castSucc) / (m : ℝ)) = τ k.succ := by
          rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne']; ring
        rw [hstep_end, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      rw [hfull]
      refine or_congr Iff.rfl (exists_congr fun r => and_congr_right fun hr => ?_)
      have hr2 : r ≤ m := (Finset.mem_Icc.mp hr).2
      rw [hsum_tail r hr2, hgrid_step k m le_rfl, hgrid_step k (m - r) (Nat.sub_le m r)]
      have hstep_end :
          τ k.castSucc + (m : ℝ) * ((τ k.succ - τ k.castSucc) / (m : ℝ)) = τ k.succ := by
        rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne']; ring
      have hstep_r : τ k.castSucc + ((m - r : ℕ) : ℝ) * ((τ k.succ - τ k.castSucc) / (m : ℝ))
          = τ k.succ - (r : ℝ) * ((τ k.succ - τ k.castSucc) / (m : ℝ)) := by
        rw [Nat.cast_sub hr2, sub_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne']; ring
      have hm_cast : (m : ℝ) = (2 : ℝ) ^ q := by dsimp only [m]; push_cast; rfl
      rw [hstep_end, hstep_r, hm_cast]
    simp_rw [hEn_pre]
    have hprod_fin := hblk_ind.measure_inter_preimage_eq_mul Finset.univ fun k _ => hA_m k
    simpa only [Finset.mem_univ, Set.iInter_true] using hprod_fin
  have hInter_mono : Monotone fun q : ℕ => ⋂ k : Fin K, En k q := fun q₁ q₂ hq =>
    Set.iInter_mono fun k => hEn_mono k hq
  rw [hInter_eq, hInter_mono.measure_iUnion]
  have hlim_lhs : Tendsto (fun q : ℕ => μΩ (⋂ k : Fin K, En k q)) atTop
      (𝓝 (⨆ q : ℕ, μΩ (⋂ k : Fin K, En k q))) :=
    tendsto_atTop_iSup fun _ _ hq => measure_mono (hInter_mono hq)
  have hlim_rhs : Tendsto (fun q : ℕ => ∏ k : Fin K, μΩ (En k q)) atTop
      (𝓝 (∏ k : Fin K, μΩ (E k))) := by
    have hlim_k : ∀ k : Fin K, Tendsto (fun q : ℕ => μΩ (En k q)) atTop (𝓝 (μΩ (E k))) :=
      fun k => by
      rw [hE_eq k, (hEn_mono k).measure_iUnion]
      exact tendsto_atTop_iSup fun _ _ hq => measure_mono (hEn_mono k hq)
    have hprod_tend : ∀ S : Finset (Fin K),
        Tendsto (fun q : ℕ => ∏ k ∈ S, μΩ (En k q)) atTop (𝓝 (∏ k ∈ S, μΩ (E k))) := fun S => by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        have hne1 : μΩ (E a) ≠ ⊤ := measure_ne_top μΩ (E a)
        have hne2 : ∏ k ∈ s, μΩ (E k) ≠ ⊤ :=
          ENNReal.prod_ne_top fun k _ => measure_ne_top μΩ (E k)
        exact ENNReal.Tendsto.mul (hlim_k a) (Or.inr hne2) ih (Or.inr hne1)
    exact hprod_tend Finset.univ
  have hlim_lhs' : Tendsto (fun q : ℕ => ∏ k : Fin K, μΩ (En k q)) atTop
      (𝓝 (⨆ q : ℕ, μΩ (⋂ k : Fin K, En k q))) := by
    simpa only [hprod_q] using hlim_lhs
  exact tendsto_nhds_unique hlim_lhs' hlim_rhs

open Classical in
/-- **Discrete Takács cyclic ballot lemma (`cyclic_ballot_card_mul_le`):**
for any `n ≥ 1`, `h > 0`, and nonnegative sequence `z : Fin n → ℝ`, the number of cyclically busy
indices `k : Fin n` (where some trailing cyclic window of `r ∈ 1..n` steps has sum `≥ r * h`)
satisfies `(B.card : ℝ) * h ≤ ∑ j : Fin n, z j`. -/
theorem cyclic_ballot_card_mul_le {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (z : Fin n → ℝ) (hz : ∀ j, 0 ≤ z j) :
    let B : Finset (Fin n) := Finset.univ.filter fun k =>
      ∃ r ∈ Finset.Icc (1 : ℕ) n,
        (r : ℝ) * h ≤ ∑ j ∈ Finset.range r, z ⟨(k.val + n - j) % n, Nat.mod_lt _ hn⟩
    (B.card : ℝ) * h ≤ ∑ j : Fin n, z j := by
  classical
  intro B
  by_cases hsum_ge : (n : ℝ) * h ≤ ∑ j : Fin n, z j
  · calc (B.card : ℝ) * h ≤ (n : ℝ) * h :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)) hh.le
      _ ≤ ∑ j : Fin n, z j := hsum_ge
  · push Not at hsum_ge
    set D : ℝ := (n : ℝ) * h - ∑ j : Fin n, z j
    have hD_pos : 0 < D := sub_pos.mpr hsum_ge
    let a : ℕ → ℝ := fun i => h - z ⟨i % n, Nat.mod_lt _ hn⟩
    let P : ℕ → ℝ := fun m => ∑ i ∈ Finset.range m, a i
    let R : ℕ → ℝ := fun m =>
      (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ P
    have ha_per : ∀ i, a (i + n) = a i := fun i => by dsimp only [a]; simp [Nat.add_mod_right]
    have hsum_a_n : ∑ i ∈ Finset.range n, a i = D := by
      have h1 : ∑ i ∈ Finset.range n, z ⟨i % n, Nat.mod_lt _ hn⟩ = ∑ j : Fin n, z j := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => z ⟨i % n, Nat.mod_lt _ hn⟩) n]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; ext; exact Nat.mod_eq_of_lt j.isLt
      dsimp only [a, D]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h1]
    have hP_shift : ∀ m, P (m + n) = P m + D := fun m => by
      dsimp only [P]
      rw [Finset.sum_range_add]
      have h2 : ∑ i ∈ Finset.range n, a (m + i) = ∑ i ∈ Finset.range n, a i := by
        induction m with
        | zero => simp
        | succ m ih =>
          have hstep : ∑ i ∈ Finset.range n, a (m + 1 + i)
              = (∑ i ∈ Finset.range n, a (m + i)) + a (m + n) - a m := by
            have h1 := Finset.sum_range_succ (fun i => a (m + i)) n
            have h2 := Finset.sum_range_succ' (fun i => a (m + i)) n
            have h3 : ∑ i ∈ Finset.range n, a (m + (i + 1))
                = ∑ i ∈ Finset.range n, a (m + 1 + i) :=
              Finset.sum_congr rfl fun i _ => by congr 1; omega
            rw [h3, add_zero] at h2; linarith
          rw [hstep, ha_per m, add_sub_cancel_right, ih]
      rw [h2, hsum_a_n]
    have hR_mono : Monotone R := fun m₁ m₂ hm =>
      Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hm 1)) _
    have hR_succ : ∀ m, R (m + 1) = max (R m) (P (m + 1)) := fun m => by
      refine le_antisymm ?_ (max_le (hR_mono (Nat.le_succ m))
        (Finset.le_sup' P (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1)))))
      refine Finset.sup'_le _ _ fun j hj => ?_
      have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · exact le_max_right _ _
      · exact le_max_of_le_left (Finset.le_sup' P (Finset.mem_range.mpr hlt))
    have hR_2n : R (n + n) = R n + D := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun j hj => ?_
        have hj_le : j ≤ n + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjn : j ≤ n
        · have h1 : P j ≤ R n :=
            Finset.le_sup' P (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
          linarith
        · push Not at hjn
          have hj_eq : j = (j - n) + n := (Nat.sub_add_cancel hjn.le).symm
          rw [hj_eq, hP_shift]
          have h1 : P (j - n) ≤ R n :=
            Finset.le_sup' P (Finset.mem_range.mpr (by omega))
          linarith
      · obtain ⟨j, hj, hRj⟩ :=
          Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ P
        dsimp only [R] at hRj ⊢
        rw [hRj, ← hP_shift j]
        exact Finset.le_sup' P (Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj; omega))
    let G : Finset (Fin n) := Finset.univ \ B
    have htel : ∑ k ∈ Finset.range n, (R (n + k + 1) - R (n + k)) = D := by
      have h1 : ∑ k ∈ Finset.range n, (R (n + (k + 1)) - R (n + k)) = R (n + n) - R (n + 0) :=
        Finset.sum_range_sub (fun k => R (n + k)) n
      rw [add_zero, hR_2n, add_sub_cancel_left] at h1
      simpa only [add_assoc] using h1
    have hstep_le : ∀ k : Fin n,
        R (n + k.val + 1) - R (n + k.val) ≤ if k ∈ G then h else 0 := fun k => by
      by_cases hgt : R (n + k.val) < P (n + k.val + 1)
      · have hkG : k ∈ G := by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ k, fun hkB => ?_⟩
          obtain ⟨r, hr, hsum_ge_r⟩ := (Finset.mem_filter.mp hkB).2
          obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
          have hle_R : P (n + k.val + 1 - r) ≤ R (n + k.val) :=
            Finset.le_sup' P (Finset.mem_range.mpr (by omega))
          have hdiff : P (n + k.val + 1) - P (n + k.val + 1 - r)
              = (r : ℝ) * h - ∑ j ∈ Finset.range r, z ⟨(k.val + n - j) % n, Nat.mod_lt _ hn⟩ := by
            have hadd : n + k.val + 1 - r + r = n + k.val + 1 := by omega
            have hsplit : P (n + k.val + 1) - P (n + k.val + 1 - r)
                = ∑ i ∈ Finset.range r, a (n + k.val + 1 - r + i) := by
              dsimp only [P]
              conv_lhs => arg 1; rw [← hadd]
              rw [Finset.sum_range_add]; ring
            rw [hsplit]
            have hrev : ∑ i ∈ Finset.range r, a (n + k.val + 1 - r + i)
                = ∑ j ∈ Finset.range r, a (n + k.val - j) := by
              refine Finset.sum_bij (fun i _ => r - 1 - i) (fun i hi => ?_)
                (fun i₁ hi₁ i₂ hi₂ heq => ?_)
                (fun j hj => ⟨r - 1 - j, ?_, ?_⟩) (fun i hi => ?_)
              · rw [Finset.mem_range] at hi ⊢; omega
              · rw [Finset.mem_range] at hi₁ hi₂; omega
              · rw [Finset.mem_range] at hj ⊢; omega
              · rw [Finset.mem_range] at hj; omega
              · rw [Finset.mem_range] at hi; congr 1; omega
            rw [hrev]
            dsimp only [a]
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            have hidx_eq : n + k.val - j = k.val + n - j := by omega
            congr 1; ext; rw [hidx_eq]
          linarith
        rw [ite_eq_left hkG, hR_succ, max_eq_right hgt.le]
        have hP_le_R : P (n + k.val) ≤ R (n + k.val) :=
          Finset.le_sup' P (Finset.mem_range.mpr (Nat.lt_succ_self _))
        have hP_step : P (n + k.val + 1) - P (n + k.val) = a (n + k.val) := by
          dsimp only [P]; rw [Finset.sum_range_succ]; ring
        have ha_le : a (n + k.val) ≤ h := by
          dsimp only [a]; linarith [hz ⟨(n + k.val) % n, Nat.mod_lt _ hn⟩]
        linarith
      · push Not at hgt
        rw [hR_succ, max_eq_left hgt, sub_self]
        split_ifs <;> linarith
    have hD_le : D ≤ (G.card : ℝ) * h := by
      calc D = ∑ k ∈ Finset.range n, (R (n + k + 1) - R (n + k)) := htel.symm
        _ = ∑ k : Fin n, (R (n + k.val + 1) - R (n + k.val)) :=
            (Fin.sum_univ_eq_sum_range (fun k => R (n + k + 1) - R (n + k)) n).symm
        _ ≤ ∑ k : Fin n, if k ∈ G then h else 0 := Finset.sum_le_sum fun k _ => hstep_le k
        _ = (G.card : ℝ) * h := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hG_card : (G.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by
      have h1 : G.card + B.card = n := by
        dsimp only [G]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_univ,
          Fintype.card_fin]
        exact Nat.sub_add_cancel ((Finset.card_le_univ B).trans_eq (Fintype.card_fin n))
      exact_mod_cast h1
    dsimp only [D] at hD_le
    nlinarith

/-- **Exact single-regime busy probability (`switchedCoxRaw_singleRegime_windowBacklog_pos_le`):**
when `regimeIdx sw lamSw t₀ = regimeIdx sw lamSw t₁` (`= m₀`) and on `[t₀, t₁]` the two phase
intensities satisfy `rate₁ m₀ u ≤ r₁_cap` and `rate₂ m₀ u ≤ r₂_cap`, then
`μΩ {ω | 0 < windowBacklog (raw ω) (t₁ - t₀) t₁} ≤ ofReal (mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap)`.
Zero `O(h)` discretization error, zero infinite-horizon stationarity required! -/
theorem switchedCoxRaw_singleRegime_windowBacklog_pos_le {Ω : Type*} [MeasurableSpace Ω]
    {μΩ : Measure Ω} [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0)
    (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {t₀ t₁ r₁_cap r₂_cap : ℝ} (h01 : t₀ ≤ t₁) (hr₁ : 0 ≤ r₁_cap) (hr₂ : 0 ≤ r₂_cap)
    (hreg : regimeIdx sw lamSw t₀ = regimeIdx sw lamSw t₁)
    (hrate₁ : ∀ u ∈ Set.Icc t₀ t₁, rate₁ (regimeIdx sw lamSw t₀) u ≤ r₁_cap)
    (hrate₂ : ∀ u ∈ Set.Icc t₀ t₁, rate₂ (regimeIdx sw lamSw t₀) u ≤ r₂_cap) :
    let m₀ := regimeIdx sw lamSw t₀
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | 0 < windowBacklog (raw ω) (t₁ - t₀) t₁}
      ≤ ENNReal.ofReal (mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap) := by
  intro m₀ raw
  rcases eq_or_lt_of_le h01 with rfl | h01_lt
  · have hemp : {ω | 0 < windowBacklog (raw ω) (t₀ - t₀) t₀} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, sub_self]
      exact csSup_le ⟨0, t₀, by linarith, le_rfl, by simp⟩
        fun _ ⟨s, hlo, hhi, hx⟩ => by rw [hx, show s = t₀ by linarith]; simp
    rw [hemp, measure_empty]; exact bot_le
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  set L : ℝ := t₁ - t₀
  have hL_pos : 0 < L := sub_pos.mpr h01_lt
  let En : ℕ → Set Ω := fun q =>
    {ω | ∃ r ∈ Finset.Icc (1 : ℕ) (2 ^ q),
      (r : ℝ) * (L / (2 : ℝ) ^ q) < raw ω t₁ - raw ω (t₁ - (r : ℝ) * (L / (2 : ℝ) ^ q))}
  have hEn_mono : Monotone En := fun q₁ q₂ hq ω ⟨r, hr, hlt⟩ => by
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    set d := q₂ - q₁
    refine ⟨r * 2 ^ d, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩, ?_⟩
    · calc r * 2 ^ d ≤ 2 ^ q₁ * 2 ^ d := Nat.mul_le_mul_right _ hr2
        _ = 2 ^ q₂ := by rw [← pow_add, Nat.add_sub_cancel' hq]
    · have hrew : ((r * 2 ^ d : ℕ) : ℝ) * (L / (2 : ℝ) ^ q₂) = (r : ℝ) * (L / (2 : ℝ) ^ q₁) := by
        have hpow : (2 : ℝ) ^ q₂ = (2 : ℝ) ^ q₁ * (2 : ℝ) ^ d := by
          rw [← pow_add, Nat.add_sub_cancel' hq]
        push_cast; rw [hpow]; field_simp
      rwa [hrew]
  have hEq_iUnion : {ω | 0 < windowBacklog (raw ω) L t₁} = ⋃ q : ℕ, En q := by
    ext ω; simp only [En, Set.mem_ofPred_eq, Set.mem_iUnion]
    have hsub := congrArg (fun S : Set Unit => () ∈ S)
      (windowBacklog_gt_eq_iUnion_dyadic (hraw_mono ω) h01_lt le_rfl)
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion, zero_add, eq_iff_iff] using hsub
  rw [hEq_iUnion, hEn_mono.measure_iUnion]
  refine iSup_le fun q => ?_
  -- Fix `n = 2 ^ q`, `h = L / n`, couple `Z` on `Ω` to i.i.d. `V` on `Cells × Cells`!
  set n : ℕ := 2 ^ q
  have hn_pos : 0 < n := by positivity
  set h : ℝ := L / (n : ℝ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  let τ : Fin (n + 1) → Time := fun j => t₀ + (j.val : ℝ) * h
  have hτ_mono : Monotone τ := fun i j hij => by
    dsimp only [τ]; nlinarith [show (i.val : ℝ) ≤ (j.val : ℝ) from Nat.cast_le.mpr hij]
  have hτ0 : τ 0 = t₀ := by simp [τ]
  have hτn : τ (Fin.last n) = t₁ := by
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
    simp only [τ, Fin.val_last, h, mul_div_cancel₀ L hn_ne, L]; ring
  let I₁ : Time → ℝ := regimeCumIntensity sw lamSw rate₁ m₀
  let I₂ : Time → ℝ := regimeCumIntensity sw lamSw rate₂ m₀
  have hI₁_mono : Monotone I₁ := fun a b hab =>
    regimeCumIntensity_mono hswm hlam m₀ (hcont₁ m₀) (hnn₁ m₀) (hbdd₁ m₀) hab
  have hI₂_mono : Monotone I₂ := fun a b hab =>
    regimeCumIntensity_mono hswm hlam m₀ (hcont₂ m₀) (hnn₂ m₀) (hbdd₂ m₀) hab
  let a₁ : Fin n → ℝ := fun j => I₁ (τ j.succ) - I₁ (τ j.castSucc)
  let a₂ : Fin n → ℝ := fun j => I₂ (τ j.succ) - I₂ (τ j.castSucc)
  have ha₁_bounds : ∀ j : Fin n, 0 ≤ a₁ j ∧ a₁ j ≤ r₁_cap * h := fun j => by
    have hj_le : τ j.castSucc ≤ τ j.succ := hτ_mono (Fin.castSucc_le_succ j)
    refine ⟨sub_nonneg.mpr (hI₁_mono hj_le), ?_⟩
    dsimp only [a₁, I₁]
    rw [regimeCumIntensity_sub hswm hlam m₀ (hcont₁ m₀) (hnn₁ m₀) (hbdd₁ m₀)]
    have hi := intervalIntegrable_regimeRate hswm hlam m₀ (hcont₁ m₀) (hnn₁ m₀) (hbdd₁ m₀)
      (τ j.castSucc) (τ j.succ)
    refine (intervalIntegral.integral_mono_on (g := fun _ => r₁_cap) hj_le hi
      intervalIntegrable_const fun u hu => ?_).trans_eq ?_
    · split_ifs
      · exact hrate₁ u ⟨(hτ0 ▸ hτ_mono (Fin.zero_le j.castSucc)).trans hu.1,
          hu.2.trans (hτn ▸ hτ_mono (Fin.le_last j.succ))⟩
      · exact hr₁
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      congr 1; simp only [τ, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  have ha₂_bounds : ∀ j : Fin n, 0 ≤ a₂ j ∧ a₂ j ≤ r₂_cap * h := fun j => by
    have hj_le : τ j.castSucc ≤ τ j.succ := hτ_mono (Fin.castSucc_le_succ j)
    refine ⟨sub_nonneg.mpr (hI₂_mono hj_le), ?_⟩
    dsimp only [a₂, I₂]
    rw [regimeCumIntensity_sub hswm hlam m₀ (hcont₂ m₀) (hnn₂ m₀) (hbdd₂ m₀)]
    have hi := intervalIntegrable_regimeRate hswm hlam m₀ (hcont₂ m₀) (hnn₂ m₀) (hbdd₂ m₀)
      (τ j.castSucc) (τ j.succ)
    refine (intervalIntegral.integral_mono_on (g := fun _ => r₂_cap) hj_le hi
      intervalIntegrable_const fun u hu => ?_).trans_eq ?_
    · split_ifs
      · exact hrate₂ u ⟨(hτ0 ▸ hτ_mono (Fin.zero_le j.castSucc)).trans hu.1,
          hu.2.trans (hτn ▸ hτ_mono (Fin.le_last j.succ))⟩
      · exact hr₂
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      congr 1; simp only [τ, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  -- Single-regime increment formula for `Z j ω = raw ω (τ j.succ) - raw ω (τ j.castSucc)`:
  let X₁ : Ω → Fin n → ℝ := fun ω j =>
    pausedPath (cell₁ ω m₀) (I₁ (τ j.succ)) - pausedPath (cell₁ ω m₀) (I₁ (τ j.castSucc))
  let X₂ : Ω → Fin n → ℝ := fun ω j =>
    pausedPath (cell₂ ω m₀) (I₂ (τ j.succ)) - pausedPath (cell₂ ω m₀) (I₂ (τ j.castSucc))
  let Z : Ω → Fin n → ℝ := fun ω j => mean₁ m₀ * X₁ ω j + mean₂ m₀ * X₂ ω j
  have hZ_eq : ∀ ω (j : Fin n), raw ω (τ j.succ) - raw ω (τ j.castSucc) = Z ω j := fun ω j => by
    have hreg_j1 : regimeIdx sw lamSw (τ j.castSucc) = m₀ := le_antisymm
      ((regimeIdx_mono hswm hlam (hτn ▸ hτ_mono (Fin.le_last _))).trans hreg.symm.le)
      (regimeIdx_mono hswm hlam (hτ0 ▸ hτ_mono (Fin.zero_le _)))
    have hreg_j2 : regimeIdx sw lamSw (τ j.succ) = m₀ := le_antisymm
      ((regimeIdx_mono hswm hlam (hτn ▸ hτ_mono (Fin.le_last _))).trans hreg.symm.le)
      (regimeIdx_mono hswm hlam (hτ0 ▸ hτ_mono (Fin.zero_le _)))
    dsimp only [raw, Z, X₁, X₂, I₁, I₂]
    rw [switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) (hτ_mono (Fin.castSucc_le_succ j))
      Finset.Subset.rfl, hreg_j1, hreg_j2, Finset.Icc_self, Finset.sum_singleton]
  -- Coupled processes `U ≤ V` on `Cells × Cells` with `μP = μC.prod μC`:
  let μC : Measure Cells := cellsLaw 1 unitExp
  let μP : Measure (Cells × Cells) := μC.prod μC
  let U₁ : Cells → Fin n → ℝ := fun c j =>
    pausedPath c ((j.val : ℝ) * (r₁_cap * h) + a₁ j) - pausedPath c ((j.val : ℝ) * (r₁_cap * h))
  let U₂ : Cells → Fin n → ℝ := fun c j =>
    pausedPath c ((j.val : ℝ) * (r₂_cap * h) + a₂ j) - pausedPath c ((j.val : ℝ) * (r₂_cap * h))
  let V₁ : Cells → Fin n → ℝ := fun c j =>
    pausedPath c (((j.val : ℝ) + 1) * (r₁_cap * h)) - pausedPath c ((j.val : ℝ) * (r₁_cap * h))
  let V₂ : Cells → Fin n → ℝ := fun c j =>
    pausedPath c (((j.val : ℝ) + 1) * (r₂_cap * h)) - pausedPath c ((j.val : ℝ) * (r₂_cap * h))
  let U : Cells × Cells → Fin n → ℝ := fun p j => mean₁ m₀ * U₁ p.1 j + mean₂ m₀ * U₂ p.2 j
  let V : Cells × Cells → Fin n → ℝ := fun p j => mean₁ m₀ * V₁ p.1 j + mean₂ m₀ * V₂ p.2 j
  have hU_le_V : ∀ p j, U p j ≤ V p j := fun p j => by
    dsimp only [U, V, U₁, U₂, V₁, V₂]
    have h1 := pausedPath_monotone p.1 (show (j.val : ℝ) * (r₁_cap * h) + a₁ j
        ≤ ((j.val : ℝ) + 1) * (r₁_cap * h) by linarith [(ha₁_bounds j).2])
    have h2 := pausedPath_monotone p.2 (show (j.val : ℝ) * (r₂_cap * h) + a₂ j
        ≤ ((j.val : ℝ) + 1) * (r₂_cap * h) by linarith [(ha₂_bounds j).2])
    have h1' : pausedPath p.1 ((j.val : ℝ) * (r₁_cap * h) + a₁ j)
          - pausedPath p.1 ((j.val : ℝ) * (r₁_cap * h))
        ≤ pausedPath p.1 (((j.val : ℝ) + 1) * (r₁_cap * h))
          - pausedPath p.1 ((j.val : ℝ) * (r₁_cap * h)) := by linarith
    have h2' : pausedPath p.2 ((j.val : ℝ) * (r₂_cap * h) + a₂ j)
          - pausedPath p.2 ((j.val : ℝ) * (r₂_cap * h))
        ≤ pausedPath p.2 (((j.val : ℝ) + 1) * (r₂_cap * h))
          - pausedPath p.2 ((j.val : ℝ) * (r₂_cap * h)) := by linarith
    exact add_le_add (mul_le_mul_of_nonneg_left h1' (hm₁ m₀))
      (mul_le_mul_of_nonneg_left h2' (hm₂ m₀))
  have hV_nn : ∀ p j, 0 ≤ V p j := fun p j => add_nonneg
    (mul_nonneg (hm₁ m₀) (sub_nonneg.mpr (pausedPath_monotone p.1 (by nlinarith))))
    (mul_nonneg (hm₂ m₀) (sub_nonneg.mpr (pausedPath_monotone p.2 (by nlinarith))))
  -- Show `μΩ.map X₁ = μC.map U₁ = Measure.pi (fun j => pauseLaw (toNNReal (a₁ j)) unitExp)`!
  have hU_disj_law : ∀ {r_cap : ℝ} (_hrc : 0 ≤ r_cap) {a : Fin n → ℝ}
      (ha : ∀ j, 0 ≤ a j ∧ a j ≤ r_cap * h),
      μC.map (fun c (j : Fin n) => pausedPath c ((j.val : ℝ) * (r_cap * h) + a j)
          - pausedPath c ((j.val : ℝ) * (r_cap * h)))
        = Measure.pi fun j => pauseLaw (Real.toNNReal (a j)) unitExp := by
    intro r_cap _hrc a ha
    let pts : Fin (2 * n + 1) → ℝ := fun idx =>
      if hlt : idx.val < 2 * n then
        let j : Fin n := ⟨idx.val / 2, by omega⟩
        if idx.val % 2 = 0 then (j.val : ℝ) * (r_cap * h)
        else (j.val : ℝ) * (r_cap * h) + a j
      else (n : ℝ) * (r_cap * h)
    have hpts_mono : Monotone pts := by
      refine Fin.monotone_iff_le_succ.mpr fun i => ?_
      have hi : i.val < 2 * n := i.isLt
      let j : Fin n := ⟨i.val / 2, by omega⟩
      by_cases hev : i.val % 2 = 0
      · have hi1 : i.val + 1 < 2 * n := by omega
        have hd1 : (i.val + 1) / 2 = i.val / 2 := by omega
        have hm1 : (i.val + 1) % 2 ≠ 0 := by omega
        simp only [pts, Fin.val_castSucc, Fin.val_succ, hi, hi1, hev, hm1, ↓reduceDIte, ↓reduceIte]
        have hjeq : (⟨(i.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext hd1
        rw [hjeq]; simp only [hd1]; linarith [(ha j).1]
      · simp only [pts, Fin.val_castSucc, Fin.val_succ, hi, hev, ↓reduceDIte, ↓reduceIte]
        by_cases hi1 : i.val + 1 < 2 * n
        · have hm1 : (i.val + 1) % 2 = 0 := by omega
          have hd1 : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
          simp only [hi1, hm1, ↓reduceDIte, ↓reduceIte, hd1, Nat.cast_add, Nat.cast_one]
          have hjeq0 : (⟨i.val / 2, by omega⟩ : Fin n) = j := rfl
          rw [hjeq0]; nlinarith [(ha j).2]
        · simp only [hi1, ↓reduceDIte]
          have hj_last : i.val / 2 + 1 = n := by omega
          have hjeq0 : (⟨i.val / 2, by omega⟩ : Fin n) = j := rfl
          have hjR : ((i.val / 2 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hj_last
          have hmul : ((i.val / 2 : ℕ) : ℝ) * (r_cap * h) + r_cap * h = (n : ℝ) * (r_cap * h) := by
            rw [← hjR]; ring
          rw [hjeq0]; linarith [(ha j).2, hmul]
    have hind_pts := hasIndepIncrements_pausedPath 1 unitExp unitExp_Iic_zero (2 * n) pts hpts_mono
    have hind_even : iIndepFun (fun (j : Fin n) (c : Cells) =>
        pausedPath c ((j.val : ℝ) * (r_cap * h) + a j)
          - pausedPath c ((j.val : ℝ) * (r_cap * h))) μC := by
      have hinj : Function.Injective (fun j : Fin n => (⟨2 * j.val, by omega⟩ : Fin (2 * n))) :=
        fun j₁ j₂ heq => Fin.ext (by have h := congrArg Fin.val heq; dsimp only at h; omega)
      refine (hind_pts.precomp hinj).congr fun j => Eventually.of_forall fun c => ?_
      have h0 : pts (⟨2 * j.val, by omega⟩ : Fin (2 * n)).castSucc = (j.val : ℝ) * (r_cap * h) := by
        simp [pts, show 2 * j.val < 2 * n by omega]
      have h1 : pts (⟨2 * j.val, by omega⟩ : Fin (2 * n)).succ
          = (j.val : ℝ) * (r_cap * h) + a j := by
        simp only [pts, Fin.val_succ, show 2 * j.val + 1 < 2 * n by omega, ↓reduceDIte,
          show (2 * j.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
        have hd : (2 * j.val + 1) / 2 = j.val := by omega
        have hjeq : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext hd
        rw [hjeq]; simp only [hd]
      rw [h0, h1]
    refine ((iIndepFun_iff_map_fun_eq_pi_map (fun j =>
      ((measurable_pausedPath _).sub
        (measurable_pausedPath _)).aemeasurable)).mp hind_even).trans ?_
    refine congrArg Measure.pi (funext fun j => ?_)
    have hlaw := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero
      (show (j.val : ℝ) * (r_cap * h) ≤ (j.val : ℝ) * (r_cap * h) + a j by linarith [(ha j).1])
    change Measure.map (fun ω => pausedPath ω ((j.val : ℝ) * (r_cap * h) + a j)
        - pausedPath ω ((j.val : ℝ) * (r_cap * h))) (cellsLaw 1 unitExp) = _
    simpa only [NNReal.coe_one, one_mul, add_sub_cancel_left] using hlaw.map_eq
  -- Show `μΩ.map Z = μP.map U`:
  have hmap_Z_eq_U : μΩ.map Z = μP.map U := by
    have hX₁_law : μΩ.map X₁ = Measure.pi fun j => pauseLaw (Real.toNNReal (a₁ j)) unitExp := by
      have hind1 : iIndepFun (fun (j : Fin n) ω => X₁ ω j) μΩ := by
        have h1 := hasIndepIncrements_pausedPath 1 unitExp unitExp_Iic_zero n
          (fun i => I₁ (τ i)) (hI₁_mono.comp hτ_mono)
        refine (iIndepFun_iff_map_fun_eq_pi_map (fun j =>
          ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp_aemeasurable
            (hlaw₁ m₀).aemeasurable)).mpr ?_
        have hmF : Measurable (fun c (j : Fin n) =>
            pausedPath c (I₁ (τ j.succ)) - pausedPath c (I₁ (τ j.castSucc))) :=
          measurable_pi_iff.mpr fun j => (measurable_pausedPath _).sub (measurable_pausedPath _)
        change μΩ.map ((fun c (j : Fin n) =>
            pausedPath c (I₁ (τ j.succ)) - pausedPath c (I₁ (τ j.castSucc))) ∘ fun ω => cell₁ ω m₀)
          = _
        rw [← AEMeasurable.map_map_of_aemeasurable hmF.aemeasurable (hlaw₁ m₀).aemeasurable,
          (hlaw₁ m₀).map_eq]
        refine ((iIndepFun_iff_map_fun_eq_pi_map (fun j =>
          ((measurable_pausedPath _).sub (measurable_pausedPath _)).aemeasurable)).mp h1).trans ?_
        refine congrArg Measure.pi (funext fun j => ?_)
        have hmj : Measurable
            fun c => pausedPath c (I₁ (τ j.succ)) - pausedPath c (I₁ (τ j.castSucc)) :=
          (measurable_pausedPath _).sub (measurable_pausedPath _)
        change Measure.map
            (fun c => pausedPath c (I₁ (τ j.succ)) - pausedPath c (I₁ (τ j.castSucc)))
            (cellsLaw 1 unitExp) = _
        rw [← (hlaw₁ m₀).map_eq,
          AEMeasurable.map_map_of_aemeasurable hmj.aemeasurable (hlaw₁ m₀).aemeasurable]
        rfl
      refine ((iIndepFun_iff_map_fun_eq_pi_map (fun j =>
        ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp_aemeasurable
          (hlaw₁ m₀).aemeasurable)).mp hind1).trans ?_
      refine congrArg Measure.pi (funext fun j => ?_)
      have h1 := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero
        (hI₁_mono (hτ_mono (Fin.castSucc_le_succ j)))
      rw [NNReal.coe_one, one_mul] at h1
      exact (h1.comp (hlaw₁ m₀)).map_eq
    have hX₂_law : μΩ.map X₂ = Measure.pi fun j => pauseLaw (Real.toNNReal (a₂ j)) unitExp := by
      have hind2 : iIndepFun (fun (j : Fin n) ω => X₂ ω j) μΩ := by
        have h1 := hasIndepIncrements_pausedPath 1 unitExp unitExp_Iic_zero n
          (fun i => I₂ (τ i)) (hI₂_mono.comp hτ_mono)
        refine (iIndepFun_iff_map_fun_eq_pi_map (fun j =>
          ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp_aemeasurable
            (hlaw₂ m₀).aemeasurable)).mpr ?_
        have hmF : Measurable (fun c (j : Fin n) =>
            pausedPath c (I₂ (τ j.succ)) - pausedPath c (I₂ (τ j.castSucc))) :=
          measurable_pi_iff.mpr fun j => (measurable_pausedPath _).sub (measurable_pausedPath _)
        change μΩ.map ((fun c (j : Fin n) =>
            pausedPath c (I₂ (τ j.succ)) - pausedPath c (I₂ (τ j.castSucc))) ∘ fun ω => cell₂ ω m₀)
          = _
        rw [← AEMeasurable.map_map_of_aemeasurable hmF.aemeasurable (hlaw₂ m₀).aemeasurable,
          (hlaw₂ m₀).map_eq]
        refine ((iIndepFun_iff_map_fun_eq_pi_map (fun j =>
          ((measurable_pausedPath _).sub (measurable_pausedPath _)).aemeasurable)).mp h1).trans ?_
        refine congrArg Measure.pi (funext fun j => ?_)
        have hmj : Measurable
            fun c => pausedPath c (I₂ (τ j.succ)) - pausedPath c (I₂ (τ j.castSucc)) :=
          (measurable_pausedPath _).sub (measurable_pausedPath _)
        change Measure.map
            (fun c => pausedPath c (I₂ (τ j.succ)) - pausedPath c (I₂ (τ j.castSucc)))
            (cellsLaw 1 unitExp) = _
        rw [← (hlaw₂ m₀).map_eq,
          AEMeasurable.map_map_of_aemeasurable hmj.aemeasurable (hlaw₂ m₀).aemeasurable]
        rfl
      refine ((iIndepFun_iff_map_fun_eq_pi_map (fun j =>
        ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp_aemeasurable
          (hlaw₂ m₀).aemeasurable)).mp hind2).trans ?_
      refine congrArg Measure.pi (funext fun j => ?_)
      have h1 := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero
        (hI₂_mono (hτ_mono (Fin.castSucc_le_succ j)))
      rw [NNReal.coe_one, one_mul] at h1
      exact (h1.comp (hlaw₂ m₀)).map_eq
    have h10 : ((0 : Fin 2), m₀) ≠ ((1 : Fin 2), m₀) := by simp
    have hind_c12 : IndepFun (fun ω => cell₁ ω m₀) (fun ω => cell₂ ω m₀) μΩ := by
      have h := hind.indepFun h10
      simpa using h
    have hX₁_aem : AEMeasurable X₁ μΩ :=
      aemeasurable_pi_iff.mpr fun j =>
        ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp_aemeasurable
          (hlaw₁ m₀).aemeasurable
    have hX₂_aem : AEMeasurable X₂ μΩ :=
      aemeasurable_pi_iff.mpr fun j =>
        ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp_aemeasurable
          (hlaw₂ m₀).aemeasurable
    have hind_X12 : IndepFun X₁ X₂ μΩ := hind_c12.comp
      (measurable_pi_iff.mpr fun j => (measurable_pausedPath _).sub (measurable_pausedPath _))
      (measurable_pi_iff.mpr fun j => (measurable_pausedPath _).sub (measurable_pausedPath _))
    let comb : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun q j =>
      mean₁ m₀ * q.1 j + mean₂ m₀ * q.2 j
    have hcomb_m : Measurable comb := measurable_pi_iff.mpr fun j =>
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
    have hU₁_m : Measurable U₁ := measurable_pi_iff.mpr fun j =>
      (measurable_pausedPath _).sub (measurable_pausedPath _)
    have hU₂_m : Measurable U₂ := measurable_pi_iff.mpr fun j =>
      (measurable_pausedPath _).sub (measurable_pausedPath _)
    have hZ_comp : Z = comb ∘ fun ω => (X₁ ω, X₂ ω) := rfl
    have hU_comp : U = comb ∘ Prod.map U₁ U₂ := rfl
    dsimp only [μP]
    rw [hZ_comp, hU_comp,
      ← AEMeasurable.map_map_of_aemeasurable hcomb_m.aemeasurable (hX₁_aem.prodMk hX₂_aem),
      ← Measure.map_map hcomb_m (hU₁_m.prodMap hU₂_m),
      hind_X12.map_prod_eq_prod_map_map hX₁_aem hX₂_aem,
      ← Measure.map_prod_map μC μC hU₁_m hU₂_m,
      hX₁_law, hX₂_law, hU_disj_law hr₁ ha₁_bounds, hU_disj_law hr₂ ha₂_bounds]
  -- Show `μP.map V = Measure.pi (fun _ : Fin n => ν_step)` (i.i.d. coordinates!):
  let ν_step : Measure ℝ :=
    ((pauseLaw (Real.toNNReal (r₁_cap * h)) unitExp).prod
      (pauseLaw (Real.toNNReal (r₂_cap * h)) unitExp)).map
        fun q : ℝ × ℝ => mean₁ m₀ * q.1 + mean₂ m₀ * q.2
  have : IsProbabilityMeasure ν_step :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun q : ℝ × ℝ =>
      mean₁ m₀ * q.1 + mean₂ m₀ * q.2).aemeasurable).mpr inferInstance
  have hmap_V_iid : μP.map V = Measure.pi (fun _ : Fin n => ν_step) := by
    have hV₁_ind : iIndepFun (fun (j : Fin n) c => V₁ c j) μC := by
      have h1 := hasIndepIncrements_pausedPath 1 unitExp unitExp_Iic_zero n
        (fun i : Fin (n + 1) => (i.val : ℝ) * (r₁_cap * h))
        (fun i j hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity))
      exact h1.congr fun j => Eventually.of_forall fun c => by
        dsimp only [V₁]; congr 1; simp [Nat.cast_add]
    have hV₂_ind : iIndepFun (fun (j : Fin n) c => V₂ c j) μC := by
      have h1 := hasIndepIncrements_pausedPath 1 unitExp unitExp_Iic_zero n
        (fun i : Fin (n + 1) => (i.val : ℝ) * (r₂_cap * h))
        (fun i j hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity))
      exact h1.congr fun j => Eventually.of_forall fun c => by
        dsimp only [V₂]; congr 1; simp [Nat.cast_add]
    have hV₁_law : ∀ j : Fin n, HasLaw (fun c => V₁ c j)
        (pauseLaw (Real.toNNReal (r₁_cap * h)) unitExp) μC := fun j => by
      have h1 := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero
        (show (j.val : ℝ) * (r₁_cap * h) ≤ ((j.val : ℝ) + 1) * (r₁_cap * h) by nlinarith)
      simpa only [NNReal.coe_one, one_mul, show ((j.val : ℝ) + 1) * (r₁_cap * h)
        - (j.val : ℝ) * (r₁_cap * h) = r₁_cap * h by ring] using h1
    have hV₂_law : ∀ j : Fin n, HasLaw (fun c => V₂ c j)
        (pauseLaw (Real.toNNReal (r₂_cap * h)) unitExp) μC := fun j => by
      have h1 := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero
        (show (j.val : ℝ) * (r₂_cap * h) ≤ ((j.val : ℝ) + 1) * (r₂_cap * h) by nlinarith)
      simpa only [NNReal.coe_one, one_mul, show ((j.val : ℝ) + 1) * (r₂_cap * h)
        - (j.val : ℝ) * (r₂_cap * h) = r₂_cap * h by ring] using h1
    let G : Fin 2 × Fin n → Cells × Cells → ℝ := fun k p =>
      if k.1 = 0 then V₁ p.1 k.2 else V₂ p.2 k.2
    have hG_m : ∀ k, Measurable (G k) := fun ⟨ph, j⟩ => by
      fin_cases ph
      · exact ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp measurable_fst
      · exact ((measurable_pausedPath _).sub (measurable_pausedPath _)).comp measurable_snd
    have hG_ind : iIndepFun G μP := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let S₀ : Finset (Fin n) := (S.filter fun k => k.1 = 0).image Prod.snd
      let S₁ : Finset (Fin n) := (S.filter fun k => k.1 = 1).image Prod.snd
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hrect : (⋂ k ∈ S, G k ⁻¹' sets k)
          = (⋂ j ∈ S₀, (fun c => V₁ c j) ⁻¹' sets (0, j))
            ×ˢ (⋂ j ∈ S₁, (fun c => V₂ c j) ⁻¹' sets (1, j)) := by
        ext ⟨c₁, c₂⟩
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₀, S₁, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · intro h
          refine ⟨fun j ⟨⟨ph, j'⟩, ⟨hkS, hph⟩, hj⟩ => ?_, fun j ⟨⟨ph, j'⟩, ⟨hkS, hph⟩, hj⟩ => ?_⟩
          · subst hj; subst hph; simpa [G] using h (0, j') hkS
          · subst hj; subst hph; simpa [G, h10] using h (1, j') hkS
        · rintro ⟨h0, h1⟩ ⟨ph, j⟩ hkS
          fin_cases ph
          · simpa [G] using h0 j ⟨(0, j), ⟨hkS, rfl⟩, rfl⟩
          · simpa [G, h10] using h1 j ⟨(1, j), ⟨hkS, rfl⟩, rfl⟩
      have hsets0 : ∀ j ∈ S₀, MeasurableSet (sets (0, j)) := fun j hj => by
        obtain ⟨⟨ph, j'⟩, hk_f, hjeq⟩ := Finset.mem_image.mp hj
        obtain ⟨hkS, hph⟩ := Finset.mem_filter.mp hk_f
        subst hph; subst hjeq; exact hsets (0, j') hkS
      have hsets1 : ∀ j ∈ S₁, MeasurableSet (sets (1, j)) := fun j hj => by
        obtain ⟨⟨ph, j'⟩, hk_f, hjeq⟩ := Finset.mem_image.mp hj
        obtain ⟨hkS, hph⟩ := Finset.mem_filter.mp hk_f
        subst hph; subst hjeq; exact hsets (1, j') hkS
      rw [hrect, Measure.prod_prod,
        hV₁_ind.measure_inter_preimage_eq_mul S₀ hsets0,
        hV₂_ind.measure_inter_preimage_eq_mul S₁ hsets1]
      have hpre0 : ∀ j ∈ S₀, μC ((fun c => V₁ c j) ⁻¹' sets (0, j))
          = μP (G (0, j) ⁻¹' sets (0, j)) := fun j _ => by
        have h : G (0, j) ⁻¹' sets (0, j) = ((fun c => V₁ c j) ⁻¹' sets (0, j)) ×ˢ Set.univ := by
          ext ⟨c₁, c₂⟩; simp [G]
        rw [h, Measure.prod_prod, measure_univ, mul_one]
      have hpre1 : ∀ j ∈ S₁, μC ((fun c => V₂ c j) ⁻¹' sets (1, j))
          = μP (G (1, j) ⁻¹' sets (1, j)) := fun j _ => by
        have h : G (1, j) ⁻¹' sets (1, j) = Set.univ ×ˢ ((fun c => V₂ c j) ⁻¹' sets (1, j)) := by
          ext ⟨c₁, c₂⟩; simp [G, h10]
        rw [h, Measure.prod_prod, measure_univ, one_mul]
      rw [Finset.prod_congr rfl hpre0, Finset.prod_congr rfl hpre1]
      have hS0_eq : ∏ j ∈ S₀, μP (G (0, j) ⁻¹' sets (0, j))
          = ∏ k ∈ S.filter (fun k => k.1 = 0), μP (G k ⁻¹' sets k) := by
        dsimp only [S₀]
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun ⟨ph, j⟩ hk => ?_
          have hph : ph = 0 := (Finset.mem_filter.mp hk).2; subst hph; rfl
        · intro ⟨p₁, j₁⟩ h1 ⟨p₂, j₂⟩ h2 heq
          have hp1 := (Finset.mem_filter.mp h1).2
          have hp2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext (hp1.trans hp2.symm) heq
      have hS1_eq : ∏ j ∈ S₁, μP (G (1, j) ⁻¹' sets (1, j))
          = ∏ k ∈ S.filter (fun k => k.1 = 1), μP (G k ⁻¹' sets k) := by
        dsimp only [S₁]
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun ⟨ph, j⟩ hk => ?_
          have hph : ph = 1 := (Finset.mem_filter.mp hk).2; subst hph; rfl
        · intro ⟨p₁, j₁⟩ h1 ⟨p₂, j₂⟩ h2 heq
          have hp1 := (Finset.mem_filter.mp h1).2
          have hp2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext (hp1.trans hp2.symm) heq
      rw [hS0_eq, hS1_eq, ← Finset.prod_union]
      · congr 1; ext ⟨ph, j⟩
        simp only [Finset.mem_union, Finset.mem_filter]
        fin_cases ph <;> simp
      · rw [Finset.disjoint_filter]; intro ⟨ph, _⟩ _ h0 h1; rw [h0] at h1; exact h10 h1.symm
    have hV_ind : iIndepFun (fun (j : Fin n) p => V p j) μP := by
      have hinj : Function.Injective (fun p : (Σ _ : Fin n, Fin 2) => (p.2, p.1)) :=
        fun ⟨j₁, ph₁⟩ ⟨j₂, ph₂⟩ heq => by
          have h1 : ph₁ = ph₂ := congrArg Prod.fst heq
          have h2 : j₁ = j₂ := congrArg Prod.snd heq
          subst h1; subst h2; rfl
      have hblk := iIndepFun_blocks_cox (X := fun (j : Fin n) (ph : Fin 2) p => G (ph, j) p)
        (fun j ph => (hG_m (ph, j)).aemeasurable) (hG_ind.precomp hinj)
      let f_comb : (j : Fin n) → (Fin 2 → ℝ) → ℝ := fun _ v => mean₁ m₀ * v 0 + mean₂ m₀ * v 1
      have hf_m : ∀ j, Measurable (f_comb j) := fun _ =>
        (measurable_const.mul (measurable_pi_apply 0)).add
          (measurable_const.mul (measurable_pi_apply 1))
      exact (hblk.comp f_comb hf_m).congr fun j => Eventually.of_forall fun p => by
        simp [f_comb, V, G]
    have hV_m : ∀ j, Measurable (fun p : Cells × Cells => V p j) := fun j =>
      (measurable_const.mul
        (((measurable_pausedPath _).sub (measurable_pausedPath _)).comp measurable_fst)).add
      (measurable_const.mul
        (((measurable_pausedPath _).sub (measurable_pausedPath _)).comp measurable_snd))
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j => (hV_m j).aemeasurable).mp hV_ind]
    refine congrArg Measure.pi (funext fun j => ?_)
    have h1 : Measurable fun q : ℝ × ℝ => mean₁ m₀ * q.1 + mean₂ m₀ * q.2 := by fun_prop
    have hm1 : Measurable fun c : Cells => V₁ c j :=
      (measurable_pausedPath _).sub (measurable_pausedPath _)
    have hm2 : Measurable fun c : Cells => V₂ c j :=
      (measurable_pausedPath _).sub (measurable_pausedPath _)
    have hcomp : (fun p : Cells × Cells => V p j)
        = (fun q : ℝ × ℝ => mean₁ m₀ * q.1 + mean₂ m₀ * q.2)
          ∘ Prod.map (fun c => V₁ c j) (fun c => V₂ c j) := rfl
    dsimp only [μP]
    rw [hcomp, ← Measure.map_map h1 (hm1.prodMap hm2), ← Measure.map_prod_map μC μC hm1 hm2,
      (hV₁_law j).map_eq, (hV₂_law j).map_eq]
  -- Final step: cyclic ballot inequality on `Measure.pi (fun _ : Fin n => ν_step)`!
  let bad : Fin n → Set (Fin n → ℝ) := fun k =>
    {x : Fin n → ℝ | ∃ r ∈ Finset.Icc (1 : ℕ) n,
      (r : ℝ) * h < ∑ j ∈ Finset.range r, x ⟨(k.val + n - j) % n, Nat.mod_lt _ hn_pos⟩}
  have hbad_m : ∀ k, MeasurableSet (bad k) := fun k => by
    have heq : bad k = ⋃ r ∈ Finset.Icc (1 : ℕ) n,
        {x : Fin n → ℝ | (r : ℝ) * h
          < ∑ j ∈ Finset.range r, x ⟨(k.val + n - j) % n, Nat.mod_lt _ hn_pos⟩} := by
      ext x; simp [bad]
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun r _ =>
      measurableSet_lt measurable_const
        (Finset.measurable_sum (Finset.range r) fun j _ => measurable_pi_apply _)
  let kLast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
  have hEn_sub : En q ⊆ Z ⁻¹' (bad kLast) := fun ω ⟨r, hr, hlt⟩ => by
    refine ⟨r, hr, ?_⟩
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    have hsum_eq : ∑ j ∈ Finset.range r, Z ω ⟨(kLast.val + n - j) % n, Nat.mod_lt _ hn_pos⟩
        = raw ω t₁ - raw ω (t₁ - (r : ℝ) * h) := by
      have hidx : ∀ j ∈ Finset.range r,
          (kLast.val + n - j) % n = n - 1 - j := fun j hj => by
        have hjr : j < r := Finset.mem_range.mp hj
        have h1 : kLast.val + n - j = (n - 1 - j) + n := by dsimp only [kLast]; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h1 : ∑ j ∈ Finset.range r, Z ω ⟨(kLast.val + n - j) % n, Nat.mod_lt _ hn_pos⟩
          = ∑ j ∈ Finset.range r,
              (raw ω (τ ⟨n - j, by omega⟩) - raw ω (τ ⟨n - 1 - j, by omega⟩)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        have heq : (⟨(kLast.val + n - j) % n, Nat.mod_lt _ hn_pos⟩ : Fin n)
            = ⟨n - 1 - j, by omega⟩ := Fin.ext (hidx j hj)
        rw [heq, ← hZ_eq]
        congr 2; congr 1; apply Fin.ext; simp; omega
      rw [h1]
      have htel : ∀ m ≤ n, ∑ j ∈ Finset.range m,
          (raw ω (τ ⟨n - j, by omega⟩) - raw ω (τ ⟨n - 1 - j, by omega⟩))
          = raw ω (τ ⟨n, Nat.lt_succ_self n⟩) - raw ω (τ ⟨n - m, by omega⟩) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have hsub_eq : (⟨n - (m + 1), by omega⟩ : Fin (n + 1)) = ⟨n - 1 - m, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hsub_eq]; ring
      rw [htel r hr2, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hτn]
      congr 2
      dsimp only [τ]
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
      rw [Nat.cast_sub hr2, sub_mul, show (n : ℝ) * h = t₁ - t₀ by
        dsimp only [h, L]; rw [mul_div_cancel₀ L hn_ne]]
      ring
    have hh_eq : h = L / (2 : ℝ) ^ q := by dsimp only [h, n]; push_cast; rfl
    rw [hsum_eq, hh_eq]; exact hlt
  have hbad_mono : U ⁻¹' (bad kLast) ⊆ V ⁻¹' (bad kLast) := fun p ⟨r, hr, hlt⟩ =>
    ⟨r, hr, lt_of_lt_of_le hlt (Finset.sum_le_sum fun j _ => hU_le_V p _)⟩
  have hZ_aem : AEMeasurable Z μΩ := aemeasurable_pi_iff.mpr fun j =>
    (((measurable_pausedPath _).sub (measurable_pausedPath _)).const_mul (mean₁ m₀)
      |>.comp_aemeasurable (hlaw₁ m₀).aemeasurable).add
    (((measurable_pausedPath _).sub (measurable_pausedPath _)).const_mul (mean₂ m₀)
      |>.comp_aemeasurable (hlaw₂ m₀).aemeasurable)
  have hU_m : Measurable U := measurable_pi_iff.mpr fun j =>
    (measurable_const.mul
      (((measurable_pausedPath _).sub (measurable_pausedPath _)).comp measurable_fst)).add
    (measurable_const.mul
      (((measurable_pausedPath _).sub (measurable_pausedPath _)).comp measurable_snd))
  have hV_m : Measurable V := measurable_pi_iff.mpr fun j =>
    (measurable_const.mul
      (((measurable_pausedPath _).sub (measurable_pausedPath _)).comp measurable_fst)).add
    (measurable_const.mul
      (((measurable_pausedPath _).sub (measurable_pausedPath _)).comp measurable_snd))
  have hstep1 : μΩ (En q) ≤ Measure.pi (fun _ : Fin n => ν_step) (bad kLast) := by
    calc μΩ (En q) ≤ μΩ (Z ⁻¹' bad kLast) := measure_mono hEn_sub
      _ = (μΩ.map Z) (bad kLast) := (Measure.map_apply_of_aemeasurable hZ_aem (hbad_m kLast)).symm
      _ = (μP.map U) (bad kLast) := by rw [hmap_Z_eq_U]
      _ = μP (U ⁻¹' bad kLast) := Measure.map_apply hU_m (hbad_m kLast)
      _ ≤ μP (V ⁻¹' bad kLast) := measure_mono hbad_mono
      _ = (μP.map V) (bad kLast) := (Measure.map_apply hV_m (hbad_m kLast)).symm
      _ = Measure.pi (fun _ : Fin n => ν_step) (bad kLast) := by rw [hmap_V_iid]
  -- Cyclic invariance + `cyclic_ballot_card_mul_le`:
  let μI : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => ν_step
  have hbad_eq : ∀ k : Fin n, μI (bad k) = μI (bad kLast) := fun k => by
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun j => ⟨(j.val + (n - 1 - k.val + n)) % n, Nat.mod_lt _ hn_pos⟩
        invFun := fun j => ⟨(j.val + (k.val + 1)) % n, Nat.mod_lt _ hn_pos⟩
        left_inv := fun j => Fin.ext (by
          have h1 : (j.val + (n - 1 - k.val + n)) % n + (k.val + 1)
              ≡ j.val + (n - 1 - k.val + n) + (k.val + 1) [MOD n] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
          have h2 : j.val + (n - 1 - k.val + n) + (k.val + 1) = j.val + 2 * n := by omega
          show ((j.val + (n - 1 - k.val + n)) % n + (k.val + 1)) % n = j.val
          change _ ≡ _ [MOD n] at h1
          rw [h1, h2, show j.val + 2 * n = j.val + n * 2 by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt j.isLt])
        right_inv := fun j => Fin.ext (by
          have h1 : (j.val + (k.val + 1)) % n + (n - 1 - k.val + n)
              ≡ j.val + (k.val + 1) + (n - 1 - k.val + n) [MOD n] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
          have h2 : j.val + (k.val + 1) + (n - 1 - k.val + n) = j.val + 2 * n := by omega
          show ((j.val + (k.val + 1)) % n + (n - 1 - k.val + n)) % n = j.val
          change _ ≡ _ [MOD n] at h1
          rw [h1, h2, show j.val + 2 * n = j.val + n * 2 by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt j.isLt]) }
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => ν_step) σ
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ) ⁻¹' bad kLast = bad k := by
      ext x; simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq]
      refine exists_congr fun r => and_congr_right fun hr =>
        iff_of_eq (congrArg ((r : ℝ) * h < ·) ?_)
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eqRec_eq_cast, cast_eq]
      congr 1; apply Fin.ext
      show ((kLast.val + n - j) % n + (k.val + 1)) % n = (k.val + n - j) % n
      have h1 : (kLast.val + n - j) % n + (k.val + 1)
          ≡ (kLast.val + n - j) + (k.val + 1) [MOD n] :=
        Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
      have hj_lt : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (Finset.mem_Icc.mp hr).2
      have h2 : kLast.val + n - j + (k.val + 1) = (k.val + n - j) + n := by
        dsimp only [kLast]; omega
      change _ ≡ _ [MOD n] at h1
      rw [h1, h2, Nat.add_mod_right]
    rw [← hpre, hmp.measure_preimage (hbad_m kLast).nullMeasurableSet]
  have hmean_step : ∫⁻ x : ℝ, ENNReal.ofReal x ∂ν_step
      = ENNReal.ofReal ((mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap) * h) := by
    have hpl_nn : ∀ c : ℝ≥0, ∀ᵐ x ∂pauseLaw c unitExp, 0 ≤ x := fun c => by
      have h1 := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero (show (0 : ℝ) ≤ (c : ℝ) from c.2)
      rw [NNReal.coe_one, one_mul, sub_zero, Real.toNNReal_coe] at h1
      rw [← h1.map_eq, ae_map_iff h1.aemeasurable measurableSet_Ici]
      exact Eventually.of_forall fun p => sub_nonneg.mpr (pausedPath_monotone p c.2)
    have hpl_lint : ∀ c : ℝ≥0,
        ∫⁻ x : ℝ, ENNReal.ofReal x ∂pauseLaw c unitExp = ENNReal.ofReal (c : ℝ) := fun c => by
      rw [← ofReal_integral_eq_lintegral_ofReal
            ((memLp_two_id_pauseLaw_unitExp c).integrable one_le_two) (hpl_nn c),
        integral_id_pauseLaw_unitExp]
    have h1 : Measurable fun q : ℝ × ℝ => mean₁ m₀ * q.1 + mean₂ m₀ * q.2 := by fun_prop
    rw [lintegral_map ENNReal.measurable_ofReal h1]
    set μ1 := pauseLaw (Real.toNNReal (r₁_cap * h)) unitExp
    set μ2 := pauseLaw (Real.toNNReal (r₂_cap * h)) unitExp
    have h_ae : ∀ᵐ q : ℝ × ℝ ∂(μ1.prod μ2),
        ENNReal.ofReal (mean₁ m₀ * q.1 + mean₂ m₀ * q.2)
          = ENNReal.ofReal (mean₁ m₀) * ENNReal.ofReal q.1
            + ENNReal.ofReal (mean₂ m₀) * ENNReal.ofReal q.2 := by
      have h1_ae : ∀ᵐ q : ℝ × ℝ ∂(μ1.prod μ2), 0 ≤ q.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (hpl_nn _)
      have h2_ae : ∀ᵐ q : ℝ × ℝ ∂(μ1.prod μ2), 0 ≤ q.2 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hpl_nn _)
      filter_upwards [h1_ae, h2_ae] with q hq1 hq2
      rw [ENNReal.ofReal_add (mul_nonneg (hm₁ m₀) hq1) (mul_nonneg (hm₂ m₀) hq2),
        ENNReal.ofReal_mul (hm₁ m₀), ENNReal.ofReal_mul (hm₂ m₀)]
    rw [lintegral_congr_ae h_ae, lintegral_add_left (by fun_prop),
      lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_prod _ (by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1).aemeasurable,
      lintegral_prod _ (by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.2).aemeasurable]
    dsimp only [μ1, μ2]
    simp only [lintegral_const, measure_univ, mul_one, hpl_lint,
      Real.coe_toNNReal _ (mul_nonneg hr₁ hh_pos.le),
      Real.coe_toNNReal _ (mul_nonneg hr₂ hh_pos.le)]
    rw [← ENNReal.ofReal_mul (hm₁ m₀), ← ENNReal.ofReal_mul (hm₂ m₀),
      ← ENNReal.ofReal_add (mul_nonneg (hm₁ m₀) (mul_nonneg hr₁ hh_pos.le))
        (mul_nonneg (hm₂ m₀) (mul_nonneg hr₂ hh_pos.le))]
    congr 1; ring
  have hballot_ae : ∀ᵐ x ∂μI,
      ENNReal.ofReal h * (∑ k : Fin n, (bad k).indicator (fun _ => (1 : ℝ≥0∞)) x)
        ≤ ∑ j : Fin n, ENNReal.ofReal (x j) := by
    have hnn_ae : ∀ᵐ x ∂μI, ∀ j : Fin n, 0 ≤ x j := by
      have hpt : ∀ p : Cells × Cells, ∀ j : Fin n, 0 ≤ V p j := hV_nn
      have hset_m : MeasurableSet {x : Fin n → ℝ | ∀ j : Fin n, 0 ≤ x j} := by
        have heq : {x : Fin n → ℝ | ∀ j : Fin n, 0 ≤ x j} = ⋂ j : Fin n, {x | 0 ≤ x j} := by
          ext x; simp
        rw [heq]
        exact MeasurableSet.iInter fun j =>
          measurableSet_le measurable_const (measurable_pi_apply j)
      rw [show μI = μP.map V from hmap_V_iid.symm, ae_map_iff hV_m.aemeasurable hset_m]
      exact Eventually.of_forall hpt
    filter_upwards [hnn_ae] with x hx
    classical
    have hcb := cyclic_ballot_card_mul_le hn_pos hh_pos x hx
    let B : Finset (Fin n) := Finset.univ.filter fun k : Fin n =>
      ∃ r ∈ Finset.Icc (1 : ℕ) n,
        (r : ℝ) * h ≤ ∑ j ∈ Finset.range r, x ⟨(k.val + n - j) % n, Nat.mod_lt _ hn_pos⟩
    have hle_B : ∑ k : Fin n, (bad k).indicator (fun _ => (1 : ℝ≥0∞)) x
        ≤ ENNReal.ofReal (B.card : ℝ) := by
      have h1 : ∀ k : Fin n, (bad k).indicator (fun _ => (1 : ℝ≥0∞)) x
          ≤ if k ∈ B then (1 : ℝ≥0∞) else 0 := fun k => by
        by_cases hbk : x ∈ bad k
        · have ⟨r, hr, hlt⟩ := hbk
          have hkB : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ k, r, hr, hlt.le⟩
          simp [Set.indicator_of_mem hbk, hkB]
        · simp [Set.indicator_of_notMem hbk]
      refine (Finset.sum_le_sum fun k _ => h1 k).trans_eq ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        ENNReal.ofReal_natCast]
    calc ENNReal.ofReal h * (∑ k : Fin n, (bad k).indicator (fun _ => (1 : ℝ≥0∞)) x)
        ≤ ENNReal.ofReal h * ENNReal.ofReal (B.card : ℝ) := mul_le_mul_right hle_B _
      _ = ENNReal.ofReal ((B.card : ℝ) * h) := by
          rw [← ENNReal.ofReal_mul hh_pos.le, mul_comm]
      _ ≤ ENNReal.ofReal (∑ j : Fin n, x j) := ENNReal.ofReal_le_ofReal hcb
      _ = ∑ j : Fin n, ENNReal.ofReal (x j) := ENNReal.ofReal_sum_of_nonneg fun j _ => hx j
  have hint_ballot := lintegral_mono_ae hballot_ae
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finset_sum_tail μI Finset.univ (fun k x => (bad k).indicator (fun _ => (1 : ℝ≥0∞)) x)
      (fun k _ => measurable_const.indicator (hbad_m k)),
    lintegral_finset_sum_tail μI Finset.univ (fun j x => ENNReal.ofReal (x j))
      (fun j _ => ENNReal.measurable_ofReal.comp (measurable_pi_apply j))] at hint_ballot
  have hlhs_eq : ENNReal.ofReal h * ∑ k : Fin n, ∫⁻ x, (bad k).indicator (fun _ => 1) x ∂μI
      = ENNReal.ofReal ((n : ℝ) * h) * μI (bad kLast) := by
    have h1 : ∀ k : Fin n, ∫⁻ x, (bad k).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μI = μI (bad kLast) :=
      fun k => by rw [lintegral_indicator (hbad_m k), setLIntegral_const, one_mul, hbad_eq k]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hh_pos.le, mul_comm h]
  have hrhs_eq : ∑ j : Fin n, ∫⁻ x, ENNReal.ofReal (x j) ∂μI
      = ENNReal.ofReal ((n : ℝ) * h) * ENNReal.ofReal (mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap) := by
    have h1 : ∀ j : Fin n, ∫⁻ x, ENNReal.ofReal (x j) ∂μI
        = ENNReal.ofReal ((mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap) * h) := fun j => by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν_step) j
      rw [← lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply j), hmp.map_eq, hmean_step]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hlhs_eq, hrhs_eq] at hint_ballot
  have hnh_ne0 : ENNReal.ofReal ((n : ℝ) * h) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (Nat.cast_pos.mpr hn_pos) hh_pos)).ne'
  exact hstep1.trans ((ENNReal.mul_le_mul_iff_right hnh_ne0 ENNReal.ofReal_ne_top).mp hint_ballot)

end ExactCoxResetAndBallot

end Unisono.Solutions.Adaptive.Unified
