/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedFullPriorTail

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes (Cells cellsLaw pauseLaw pausedPath pausedPath_zero pausedPath_monotone measurable_pausedPath Tame backlog isBacklog_backlog hasLaw_pausedPath_sub)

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

end HybridDyadicChernoff

end Unisono.Solutions.Adaptive.Unified
