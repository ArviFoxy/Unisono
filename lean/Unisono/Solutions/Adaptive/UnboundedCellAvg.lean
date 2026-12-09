/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmEstClosure
public import Unisono.Solutions.Adaptive.QueueErgodicRate
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.BorelCantelli

/-!
# Almost-sure cell-average bounds under sub-product dependence

Provides the almost-sure Cesàro `limsup` laws that bypass `LongRunWitness.converges` for long-run
`World.cost` bounds directly on `adaptiveCodedSolution` with `ChosenMessages` packet-drop coupling:

* **Section 1 — Sub-product `e²`-Chernoff MGF and tail bounds (`subproduct_mgf_le`,
  `subproduct_chernoff_le`):** if every subset `J ⊆ range N` satisfies
  `P(∀ m ∈ J, A m = true) ≤ q ^ J.card`, then `P(#{m < N | A m = true} ≥ 4 q N + 2 log n) ≤ 1/n⁴`.
* **Section 2 — `d`-spaced sub-product SLLN (`ae_limsup_avg_subproduct_le`) and unbounded
  run-length SLLN (`ae_limsup_avg_subproduct_runs_le`):** combines `subproduct_chernoff_le`,
  First Borel–Cantelli, and `n²`-monotonicity (`limsup_avg_le_of_sq_subseq`) to prove:
  - for any `d`-spaced sub-product indicator sequence (`q ≥ 0`), a.s.
    `limsup (1/M) ∑_{e < M} 1_{A e} ≤ 4 q`;
  - for any unbounded run-length tail sum `Y ω e = ∑_{k ∈ [K₀, e]} (a + b k) · 1_{R e k ω}`
    whose residue classes satisfy a sub-product bound with `0 ≤ q ≤ 1/2`, a.s.
    `limsup (1/M) ∑_{e < M} Y ω e ≤ 4 q^{K₀} ((a + b K₀) / (1 - q) + b q / (1 - q)²)`.
* **Section 3 — Master `expectedCost` combiner (`expectedCost_le_of_ae_cell_limsup`):**
  combines `cost_le_limsup_cells` with a finite sum of almost-sure Cesàro `limsup` bounds (one
  random constant-in-`e` bound for static levels + asymmetry shift, plus deterministic a.s. rates
  from spaced mixing, `FullCellsWitness`, and Section 2) directly into `σ.expectedCost`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## Section 1 — Sub-Product `e²`-Chernoff MGF and Tail Bounds -/

section SubProductChernoff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem exp_two_sub_one_le_seven : Real.exp 2 - 1 ≤ 7 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [hsq]
  have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  nlinarith

/-- **Sub-product `e²`-Chernoff MGF bound (`subproduct_mgf_le`):** if every subset `J ⊆ range N`
satisfies `P(∀ m ∈ J, A m = true) ≤ q ^ J.card`, then for any `α ≥ 0`,
`∫⁻ (1 + α) ^ (#{m < N | A m = true}) ≤ exp (α q N)`. -/
theorem subproduct_mgf_le {A : ℕ → Ω → Bool} (hAm : ∀ m, MeasurableSet {ω | A m ω = true})
    {N : ℕ} {q α : ℝ} (hq : 0 ≤ q) (hα : 0 ≤ α)
    (hsub : ∀ J ⊆ Finset.range N,
      P {ω | ∀ m ∈ J, A m ω = true} ≤ ENNReal.ofReal (q ^ J.card)) :
    ∫⁻ ω, ENNReal.ofReal ((1 + α) ^ ((Finset.range N).filter fun m => A m ω = true).card) ∂P
      ≤ ENNReal.ofReal (Real.exp (α * q * (N : ℝ))) := by
  have hpt : ∀ ω : Ω,
      ENNReal.ofReal ((1 + α) ^ ((Finset.range N).filter fun m => A m ω = true).card)
        = ∑ J ∈ (Finset.range N).powerset,
            ENNReal.ofReal (α ^ J.card) * ({ω' | ∀ m ∈ J, A m ω' = true}.indicator 1 ω) := by
    intro ω
    have hprod : (1 + α) ^ ((Finset.range N).filter fun m => A m ω = true).card
        = ∏ m ∈ Finset.range N, (1 + if A m ω = true then α else 0) := by
      have hsplit : ∀ m ∈ Finset.range N,
          (1 + if A m ω = true then α else 0)
            = if A m ω = true then (1 + α) else 1 := fun m _ => by split_ifs <;> ring
      rw [Finset.prod_congr rfl hsplit, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
    rw [hprod, Finset.prod_one_add]
    have hnn : ∀ J ∈ (Finset.range N).powerset,
        0 ≤ ∏ m ∈ J, (if A m ω = true then α else 0) := fun J _ =>
      Finset.prod_nonneg fun m _ => by split_ifs <;> linarith
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hJ : ∀ m ∈ J, A m ω = true
    · have hp : ∏ m ∈ J, (if A m ω = true then α else 0) = α ^ J.card := by
        calc ∏ m ∈ J, (if A m ω = true then α else 0)
            = ∏ _m ∈ J, α := Finset.prod_congr rfl fun m hm => ite_eq_left (hJ m hm)
          _ = α ^ J.card := by simp
      rw [hp, Set.indicator_of_mem hJ, Pi.one_apply, mul_one]
    · have hex : ∃ m₀ ∈ J, ¬ A m₀ ω = true := by simpa [not_forall] using hJ
      obtain ⟨m₀, hm₀, hne⟩ := hex
      have hp : ∏ m ∈ J, (if A m ω = true then α else 0) = 0 :=
        Finset.prod_eq_zero hm₀ (ite_eq_right hne)
      rw [hp, ENNReal.ofReal_zero, Set.indicator_of_notMem hJ, mul_zero]
  simp_rw [hpt]
  have hmeas_J : ∀ J : Finset ℕ, MeasurableSet {ω | ∀ m ∈ J, A m ω = true} := fun J => by
    have heq : {ω | ∀ m ∈ J, A m ω = true} = ⋂ m ∈ J, {ω | A m ω = true} := by ext ω; simp
    rw [heq]
    exact Finset.measurableSet_biInter J fun m _ => hAm m
  have hsum_int : ∫⁻ ω, ∑ J ∈ (Finset.range N).powerset,
        ENNReal.ofReal (α ^ J.card) * ({ω' | ∀ m ∈ J, A m ω' = true}.indicator 1 ω) ∂P
      = ∑ J ∈ (Finset.range N).powerset,
          ∫⁻ ω, ENNReal.ofReal (α ^ J.card) * ({ω' | ∀ m ∈ J, A m ω' = true}.indicator 1 ω) ∂P :=
    lintegral_finsetSum (f := fun J ω =>
      ENNReal.ofReal (α ^ J.card) * {ω' | ∀ m ∈ J, A m ω' = true}.indicator 1 ω)
      (Finset.range N).powerset fun J _ =>
        measurable_const.mul (measurable_const.indicator (hmeas_J J))
  rw [hsum_int]
  have hterm : ∀ J ∈ (Finset.range N).powerset,
      ∫⁻ ω, ENNReal.ofReal (α ^ J.card) * ({ω' | ∀ m ∈ J, A m ω' = true}.indicator 1 ω) ∂P
        ≤ ENNReal.ofReal ((α * q) ^ J.card) := fun J hJ => by
    rw [lintegral_const_mul _ (measurable_one.indicator (hmeas_J J)),
      lintegral_indicator_one (hmeas_J J)]
    calc ENNReal.ofReal (α ^ J.card) * P {ω | ∀ m ∈ J, A m ω = true}
        ≤ ENNReal.ofReal (α ^ J.card) * ENNReal.ofReal (q ^ J.card) :=
          mul_le_mul_right (hsub J (Finset.mem_powerset.1 hJ)) _
      _ = ENNReal.ofReal ((α * q) ^ J.card) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hα _), ← mul_pow]
  calc ∑ J ∈ (Finset.range N).powerset,
          ∫⁻ ω, ENNReal.ofReal (α ^ J.card) * ({ω' | ∀ m ∈ J, A m ω' = true}.indicator 1 ω) ∂P
      ≤ ∑ J ∈ (Finset.range N).powerset, ENNReal.ofReal ((α * q) ^ J.card) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ J ∈ (Finset.range N).powerset, (α * q) ^ J.card) :=
        (ENNReal.ofReal_sum_of_nonneg fun J _ => pow_nonneg (mul_nonneg hα hq) _).symm
    _ = ENNReal.ofReal ((1 + α * q) ^ N) := by
        congr 1
        have h1 : (1 + α * q) ^ N = ∏ _m ∈ Finset.range N, (1 + α * q) := by simp
        rw [h1, Finset.prod_one_add]
        refine Finset.sum_congr rfl fun J _ => by simp
    _ ≤ ENNReal.ofReal (Real.exp (α * q * (N : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 + α * q) ^ N ≤ (Real.exp (α * q)) ^ N :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (α * q)]) N
          _ = Real.exp (α * q * (N : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- **Sub-product `e²`-Chernoff tail (`subproduct_chernoff_le`):** under the same sub-product
assumption, `P(#{m < N | A m = true} ≥ 4 q N + 2 log n) ≤ 1 / n^4` for every `n ≥ 1`. -/
theorem subproduct_chernoff_le {A : ℕ → Ω → Bool} (hAm : ∀ m, MeasurableSet {ω | A m ω = true})
    {N n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 ≤ q)
    (hsub : ∀ J ⊆ Finset.range N,
      P {ω | ∀ m ∈ J, A m ω = true} ≤ ENNReal.ofReal (q ^ J.card)) :
    P {ω | 4 * q * (N : ℝ) + 2 * Real.log (n : ℝ)
        ≤ (((Finset.range N).filter fun m => A m ω = true).card : ℝ)}
      ≤ ENNReal.ofReal (1 / ((n : ℝ) ^ 4)) := by
  set α : ℝ := Real.exp 2 - 1 with hα_def
  have hα0 : 0 ≤ α := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    linarith
  have hα7 : α ≤ 7 := exp_two_sub_one_le_seven
  set S : Ω → ℕ := fun ω => ((Finset.range N).filter fun m => A m ω = true).card
  set T : ℝ := 4 * q * (N : ℝ) + 2 * Real.log (n : ℝ)
  have hmgf := subproduct_mgf_le hAm hq hα0 hsub
  have hmarkov : ENNReal.ofReal (Real.exp (2 * T)) * P {ω | T ≤ (S ω : ℝ)}
      ≤ ∫⁻ ω, ENNReal.ofReal ((1 + α) ^ S ω) ∂P := by
    have hle : ∀ ω, {ω' | T ≤ (S ω' : ℝ)}.indicator (fun _ => ENNReal.ofReal (Real.exp (2 * T))) ω
        ≤ ENNReal.ofReal ((1 + α) ^ S ω) := fun ω => by
      by_cases hω : T ≤ (S ω : ℝ)
      · rw [Set.indicator_of_mem hω]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1α : 1 + α = Real.exp 2 := by rw [hα_def]; ring
        rw [h1α, ← Real.exp_natCast_mul]
        exact Real.exp_le_exp.2 (by linarith)
      · rw [Set.indicator_of_notMem hω]; exact zero_le
    have hS_meas : Measurable S := by
      have hS_eq : S = fun ω => ∑ m ∈ Finset.range N, if A m ω = true then 1 else 0 :=
        funext fun ω => by dsimp only [S]; rw [Finset.card_filter]
      rw [hS_eq]
      exact Finset.measurable_sum _ fun m _ =>
        Measurable.ite (hAm m) measurable_const measurable_const
    have hset : MeasurableSet {ω | T ≤ (S ω : ℝ)} :=
      measurableSet_le measurable_const (measurable_from_top.comp hS_meas)
    calc ENNReal.ofReal (Real.exp (2 * T)) * P {ω | T ≤ (S ω : ℝ)}
        = ∫⁻ ω, {ω' | T ≤ (S ω' : ℝ)}.indicator
            (fun _ => ENNReal.ofReal (Real.exp (2 * T))) ω ∂P := by
          rw [lintegral_indicator_const hset]
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 + α) ^ S ω) ∂P := lintegral_mono hle
  have hprod := hmarkov.trans hmgf
  have hexp_pos : 0 < Real.exp (2 * T) := Real.exp_pos _
  have hdiv : P {ω | T ≤ (S ω : ℝ)}
      ≤ ENNReal.ofReal (Real.exp (α * q * (N : ℝ))) / ENNReal.ofReal (Real.exp (2 * T)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hexp_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact hprod)
  refine hdiv.trans ?_
  rw [← ENNReal.ofReal_div_of_pos hexp_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.exp (-(4 * Real.log (n : ℝ))) = 1 / ((n : ℝ) ^ 4) := by
    have h4 : (4 : ℝ) * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) := by norm_num
    rw [Real.exp_neg, h4, Real.exp_natCast_mul, Real.exp_log hn_pos, one_div]
  rw [← Real.exp_sub, ← hlog]
  refine Real.exp_le_exp.2 ?_
  have hqN : 0 ≤ q * (N : ℝ) := mul_nonneg hq (Nat.cast_nonneg N)
  dsimp only [T]
  nlinarith

end SubProductChernoff

/-! ## Section 2 — Spaced Sub-Product SLLN and Unbounded Run-Length SLLN -/

section SubProductRuns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem sum_geom_weight_le {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (K₀ M : ℕ) :
    ∑ k ∈ Finset.Icc K₀ M, (a + b * (k : ℝ)) * q ^ k
      ≤ q ^ K₀ * ((a + b * (K₀ : ℝ)) / (1 - q) + b * q / (1 - q) ^ 2) := by
  by_cases hKM : K₀ ≤ M
  · have hshift : ∑ k ∈ Finset.Icc K₀ M, (a + b * (k : ℝ)) * q ^ k
        = q ^ K₀ * ∑ j ∈ Finset.range (M - K₀ + 1),
            ((a + b * (K₀ : ℝ)) * q ^ j + b * ((j : ℝ) * q ^ j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k => k - K₀) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        dsimp only at heq; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨K₀ + j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hadd : K₀ + (k - K₀) = k := by omega
        have hpow : q ^ k = q ^ K₀ * q ^ (k - K₀) := by rw [← pow_add, hadd]
        have hcast : (k : ℝ) = (K₀ : ℝ) + ((k - K₀ : ℕ) : ℝ) := by exact_mod_cast hadd.symm
        rw [hpow, hcast]; ring
    rw [hshift, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hu : 0 < 1 - q := by linarith
    have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) := fun n => by
      rw [geom_sum_eq hq1.ne]
      have h1 : 0 ≤ q ^ n := pow_nonneg hq0 n
      have hq_ne : q - 1 ≠ 0 := by linarith
      have heq : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
        field_simp [hu.ne', hq_ne]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hu.le
    have hlin : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) * q ^ j ≤ q / (1 - q) ^ 2 := fun n => by
      have hid_eq : ∀ m : ℕ, (1 - q) * ∑ j ∈ Finset.range m, (j : ℝ) * q ^ j
          = (∑ j ∈ Finset.range m, q ^ (j + 1)) - (m : ℝ) * q ^ m := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ]
          push_cast; ring
      have hid : (1 - q) * ∑ j ∈ Finset.range n, (j : ℝ) * q ^ j
          ≤ ∑ j ∈ Finset.range n, q ^ (j + 1) := by
        rw [hid_eq n]
        have : 0 ≤ (n : ℝ) * q ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq0 n)
        linarith
      have hsum_q : ∑ j ∈ Finset.range n, q ^ (j + 1) ≤ q / (1 - q) := by
        have : ∑ j ∈ Finset.range n, q ^ (j + 1) = q * ∑ j ∈ Finset.range n, q ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_comm]
        rw [this]
        calc q * ∑ j ∈ Finset.range n, q ^ j ≤ q * (1 / (1 - q)) :=
              mul_le_mul_of_nonneg_left (hgeom n) hq0
          _ = q / (1 - q) := by ring
      have h2 := hid.trans hsum_q
      rw [le_div_iff₀ (sq_pos_of_pos hu)]
      have : (∑ j ∈ Finset.range n, (j : ℝ) * q ^ j) * (1 - q) ^ 2
          = (1 - q) * ((1 - q) * ∑ j ∈ Finset.range n, (j : ℝ) * q ^ j) := by ring
      rw [this]
      calc (1 - q) * ((1 - q) * ∑ j ∈ Finset.range n, (j : ℝ) * q ^ j)
          ≤ (1 - q) * (q / (1 - q)) := mul_le_mul_of_nonneg_left h2 hu.le
        _ = q := by field_simp [hu.ne']
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 K₀)
    have h1 := mul_le_mul_of_nonneg_left (hgeom (M - K₀ + 1)) (by positivity : 0 ≤ a + b * K₀)
    have h2 := mul_le_mul_of_nonneg_left (hlin (M - K₀ + 1)) hb
    have h1' : (a + b * (K₀ : ℝ)) * (1 / (1 - q)) = (a + b * (K₀ : ℝ)) / (1 - q) := by ring
    have h2' : b * (q / (1 - q) ^ 2) = b * q / (1 - q) ^ 2 := by ring
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hu : 0 < 1 - q := by linarith
    positivity

private theorem pow_four_le_mul_two_pow (m : ℕ) : m ^ 4 ≤ 32 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m < 6
    · interval_cases m <;> norm_num
    · have h6 : 6 ≤ m := by omega
      have hstep : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
        have h1 : 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 ≤ m ^ 4 := by
          have : m ^ 3 * 6 ≤ m ^ 3 * m := Nat.mul_le_mul_left _ h6
          have : m ^ 2 * 6 ≤ m ^ 2 * m := Nat.mul_le_mul_left _ h6
          have : m * 6 ≤ m * m := Nat.mul_le_mul_left _ h6
          nlinarith
        nlinarith
      calc (m + 1) ^ 4 ≤ 2 * m ^ 4 := hstep
        _ ≤ 2 * (32 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 32 * 2 ^ (m + 1) := by ring

private theorem log2_add_one_pow_four_le {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log2 N + 1) ^ 4 ≤ 528 * N := by
  have h1 : (Nat.log2 N + 1) ^ 4 ≤ 16 * (Nat.log2 N ^ 4 + 1) := by
    rcases le_total (Nat.log2 N) 1 with h | h
    · interval_cases (Nat.log2 N) <;> norm_num
    · have h2 : Nat.log2 N + 1 ≤ 2 * Nat.log2 N := by omega
      calc (Nat.log2 N + 1) ^ 4 ≤ (2 * Nat.log2 N) ^ 4 := Nat.pow_le_pow_left h2 4
        _ = 16 * Nat.log2 N ^ 4 := by ring
        _ ≤ 16 * (Nat.log2 N ^ 4 + 1) := by omega
  have h2 := pow_four_le_mul_two_pow (Nat.log2 N)
  have h3 : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by omega)
  have h4 : Nat.log2 N ^ 4 ≤ 32 * N := h2.trans (Nat.mul_le_mul_left 32 h3)
  omega

private theorem log_le_log2_add_one {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ (Nat.log2 N + 1 : ℕ) := by
  have hlt : N < 2 ^ (Nat.log2 N + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    rwa [← Nat.log2_eq_log_two] at this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hle : (N : ℝ) ≤ Real.exp ((Nat.log2 N + 1 : ℕ) : ℝ) := by
    calc (N : ℝ) ≤ ((2 ^ (Nat.log2 N + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
      _ = (2 : ℝ) ^ (Nat.log2 N + 1) := by push_cast; rfl
      _ ≤ (Real.exp 1) ^ (Nat.log2 N + 1) := pow_le_pow_left₀ (by norm_num) h2le _
      _ = Real.exp ((Nat.log2 N + 1 : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  exact (Real.log_le_iff_le_exp hNpos).2 hle

private theorem sum_range_le_sum_residues {k M : ℕ} (hk : 1 ≤ k) {f : ℕ → ℝ}
    (hf : ∀ e, 0 ≤ f e) :
    ∑ e ∈ Finset.range M, f e
      ≤ ∑ r : Fin k, ∑ m ∈ Finset.range (M / k + 1), f (m * k + r.1) := by
  have hk0 : 0 < k := hk
  have hinj : ∀ e ∈ Finset.range M,
      ((⟨e % k, Nat.mod_lt e hk0⟩ : Fin k), e / k)
        ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.range (M / k + 1) := fun e he => by
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 ?_⟩
    have hlt : e < M := Finset.mem_range.1 he
    have hdiv : e / k ≤ M / k := Nat.div_le_div_right hlt.le
    omega
  rw [← Finset.sum_product']
  have himg : ∑ e ∈ Finset.range M, f e
      = ∑ p ∈ (Finset.range M).image (fun e => ((⟨e % k, Nat.mod_lt e hk0⟩ : Fin k), e / k)),
          f (p.2 * k + p.1.1) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun e _ => ?_
      have hdm := Nat.div_add_mod e k
      rw [Nat.mul_comm] at hdm; rw [hdm]
    · intro a _ b _ heq
      have h1 : a % k = b % k := congrArg (fun p : Fin k × ℕ => p.1.1) heq
      have h2 : a / k = b / k := congrArg Prod.snd heq
      have ha := Nat.div_add_mod a k
      have hb := Nat.div_add_mod b k
      rw [h1, h2] at ha
      exact ha.symm.trans hb
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hinj) fun p _ _ => hf _

/-- Shift invariance of `limsup` on `ℕ → ℝ≥0∞`: `limsup (n ↦ f n) = limsup (n ↦ f (n + k))`. -/
private theorem limsup_eq_shift_nat (f : ℕ → ℝ≥0∞) (k : ℕ) :
    limsup f atTop = limsup (fun n => f (n + k)) atTop := by
  simp only [limsup_eq]
  congr 1; ext a
  simp only [eventually_atTop, Set.mem_ofPred_eq]
  exact ⟨fun ⟨N, hN⟩ => ⟨N, fun n hn => hN (n + k) (by omega)⟩,
    fun ⟨N, hN⟩ => ⟨N + k, fun n hn => by
      have := hN (n - k) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this⟩⟩

/-- **Spaced sub-product SLLN (`ae_limsup_avg_subproduct_le`):**
if every `d`-spaced residue class (`d ≥ 1`) of boolean indicators `A e ω` satisfies the sub-product
bound `P(∀ m ∈ J, A (m * d + r) = true) ≤ q ^ J.card` (`0 ≤ q`), then almost surely
`limsup (1 / M) ∑_{e < M} 1_{A e} ≤ 4 * q`. Works directly with `ChosenMessages` packet drops. -/
theorem ae_limsup_avg_subproduct_le {A : ℕ → Ω → Bool}
    (hAm : ∀ e, MeasurableSet {ω | A e ω = true})
    {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 0 ≤ q)
    (hsub : ∀ r : Fin d, ∀ J : Finset ℕ,
      P {ω | ∀ m ∈ J, A (m * d + r.1) ω = true} ≤ ENNReal.ofReal (q ^ J.card)) :
    ∀ᵐ ω ∂P,
      limsup (fun M : ℕ =>
        (∑ e ∈ Finset.range M, if A e ω = true then (1 : ℝ≥0∞) else 0) / (M : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal (4 * q) := by
  let M : ℕ → ℕ := fun n => (n + 2) ^ 2
  let Bad : ℕ → Set Ω := fun n =>
    ⋃ r : Fin d,
      {ω | 4 * q * ((M n / d + 1 : ℕ) : ℝ) + 2 * Real.log ((n + 2 : ℕ) : ℝ)
        ≤ (((Finset.range (M n / d + 1)).filter fun m => A (m * d + r.1) ω = true).card : ℝ)}
  have hsum : ∑' n, P (Bad n) ≠ ⊤ := by
    have hbd : ∀ n, P (Bad n) ≤ ENNReal.ofReal ((d : ℝ) * (1 / (((n + 2 : ℕ) : ℝ) ^ 2))) := by
      intro n
      have h1 : P (Bad n) ≤ ∑ r : Fin d, P {ω | 4 * q * ((M n / d + 1 : ℕ) : ℝ)
          + 2 * Real.log ((n + 2 : ℕ) : ℝ)
          ≤ (((Finset.range (M n / d + 1)).filter fun m => A (m * d + r.1) ω = true).card : ℝ)} :=
        measure_iUnion_fintype_le _ _
      refine h1.trans ?_
      have h2 : ∑ r : Fin d, P {ω | 4 * q * ((M n / d + 1 : ℕ) : ℝ)
            + 2 * Real.log ((n + 2 : ℕ) : ℝ)
            ≤ (((Finset.range (M n / d + 1)).filter fun m =>
                A (m * d + r.1) ω = true).card : ℝ)}
          ≤ ∑ _r : Fin d, ENNReal.ofReal (1 / (((n + 2 : ℕ) : ℝ) ^ 4)) :=
        Finset.sum_le_sum fun (r : Fin d) _ =>
          subproduct_chernoff_le (fun m => hAm (m * d + r.1)) (N := M n / d + 1) (n := n + 2)
            (by omega) hq (fun J _ => hsub r J)
      refine h2.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
      have hN1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      have hN2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hN4 : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 4 := by
        calc ((n + 2 : ℕ) : ℝ) ^ 2 = ((n + 2 : ℕ) : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ ((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hN2 (sq_nonneg _)
          _ = ((n + 2 : ℕ) : ℝ) ^ 4 := by ring
      exact one_div_le_one_div_of_le (by positivity) hN4
    have hts : Summable fun n : ℕ => (d : ℝ) * (1 / (((n + 2 : ℕ) : ℝ) ^ 2)) :=
      (summable_one_div_sq.comp_injective (add_left_injective 2)).mul_left (d : ℝ)
    have hne : ∑' n : ℕ, ENNReal.ofReal ((d : ℝ) * (1 / (((n + 2 : ℕ) : ℝ) ^ 2))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hts]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne (tsum_le_tsum hbd)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  let err : ℕ → ℝ := fun n =>
    (4 * q * (d : ℝ) + 2 * (d : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) / (M n : ℝ)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hdom : ∀ n, 0 ≤ err n ∧ err n ≤ (4 * q * (d : ℝ) + 2 * (d : ℝ)) / ((n + 2 : ℕ) : ℝ) := by
      intro n
      have hN1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      have hNpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by linarith
      have hlog0 : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_nonneg hN1
      have hlog_le : Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) :=
        (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
      constructor
      · dsimp only [err, M]; positivity
      · dsimp only [err, M]
        have hMcast : (((n + 2) ^ 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) ^ 2 := by push_cast; rfl
        rw [hMcast]
        have hnum : 4 * q * (d : ℝ) + 2 * (d : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)
            ≤ (4 * q * (d : ℝ) + 2 * (d : ℝ)) * ((n + 2 : ℕ) : ℝ) := by
          have hqd : 0 ≤ 4 * q * (d : ℝ) := by positivity
          have h2d : 0 ≤ 2 * (d : ℝ) := by positivity
          nlinarith
        calc _ ≤ ((4 * q * (d : ℝ) + 2 * (d : ℝ)) * ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (4 * q * (d : ℝ) + 2 * (d : ℝ)) / ((n + 2 : ℕ) : ℝ) := by field_simp [hNpos.ne']
    have hzero : Tendsto (fun n : ℕ => (4 * q * (d : ℝ) + 2 * (d : ℝ)) / ((n + 2 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
          (tendsto_add_atTop_nat 2))
      simpa [div_eq_mul_inv] using h1.const_mul (4 * q * (d : ℝ) + 2 * (d : ℝ))
    exact squeeze_zero (fun n => (hdom n).1) (fun n => (hdom n).2) hzero
  have hsq_le : ∀ᶠ n in atTop,
      (∑ e ∈ Finset.range (M n), if A e ω = true then (1 : ℝ≥0∞) else 0) / (M n : ℝ≥0∞)
        ≤ ENNReal.ofReal (4 * q + err n) := by
    filter_upwards [hω] with n hn
    have hMpos : (0 : ℝ) < (M n : ℝ) := by dsimp only [M]; positivity
    have hconv : (∑ e ∈ Finset.range (M n), if A e ω = true then (1 : ℝ≥0∞) else 0)
        = ENNReal.ofReal (∑ e ∈ Finset.range (M n), if A e ω = true then (1 : ℝ) else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> norm_num]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [hconv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hMpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hMpos]
    have hres := sum_range_le_sum_residues (M := M n) hd
      (f := fun e => if A e ω = true then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
    refine hres.trans ?_
    have hr_bd : ∀ r : Fin d,
        ∑ m ∈ Finset.range (M n / d + 1), (if A (m * d + r.1) ω = true then (1 : ℝ) else 0)
          ≤ 4 * q * ((M n / d + 1 : ℕ) : ℝ) + 2 * Real.log ((n + 2 : ℕ) : ℝ) := fun r => by
      have hc : ∑ m ∈ Finset.range (M n / d + 1), (if A (m * d + r.1) ω = true then (1 : ℝ) else 0)
          = (((Finset.range (M n / d + 1)).filter fun m => A (m * d + r.1) ω = true).card : ℝ) := by
        simp [Finset.sum_boole]
      rw [hc]
      by_contra hlt; push Not at hlt
      exact hn (Set.mem_iUnion.2 ⟨r, hlt.le⟩)
    refine (Finset.sum_le_sum fun (r : Fin d) _ => hr_bd r).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiv_le : (d : ℝ) * ((M n / d : ℕ) : ℝ) ≤ (M n : ℝ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self (M n) d)
    have hdmul : (d : ℝ) * ((M n / d + 1 : ℕ) : ℝ) ≤ (M n : ℝ) + (d : ℝ) := by push_cast; linarith
    have herr_mul : err n * (M n : ℝ)
        = 4 * q * (d : ℝ) + 2 * (d : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) := by
      dsimp only [err]; field_simp [hMpos.ne']
    rw [add_mul, herr_mul]
    nlinarith
  have hsq_lim : limsup (fun m : ℕ =>
      (∑ e ∈ Finset.range (m * m), if A e ω = true then (1 : ℝ≥0∞) else 0) / ((m * m : ℕ) : ℝ≥0∞))
      atTop ≤ ENNReal.ofReal (4 * q) := by
    rw [limsup_eq_shift_nat _ 2]
    have hfun : (fun n : ℕ =>
        (∑ e ∈ Finset.range ((n + 2) * (n + 2)), if A e ω = true then (1 : ℝ≥0∞) else 0)
          / (((n + 2) * (n + 2) : ℕ) : ℝ≥0∞))
        = fun n => (∑ e ∈ Finset.range (M n), if A e ω = true then (1 : ℝ≥0∞) else 0)
            / (M n : ℝ≥0∞) := by
      funext n; simp [M, sq]
    rw [hfun]
    have htend : Tendsto (fun n => ENNReal.ofReal (4 * q + err n)) atTop
        (𝓝 (ENNReal.ofReal (4 * q))) := by
      have h1 := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := 4 * q)).add herr_tend)
      rwa [add_zero] at h1
    exact (limsup_le_limsup hsq_le).trans htend.limsup_eq.le
  exact limsup_avg_le_of_sq_subseq (fun e => if A e ω = true then (1 : ℝ≥0∞) else 0) hsq_lim

/-- **Unbounded sub-product run-length SLLN (`ae_limsup_avg_subproduct_runs_le`):**
for any boolean indicators `R e k ω` (`k ≥ K₀ ≥ 1`) whose residue classes satisfy the sub-product
bound `P(∀ m ∈ J, R (m k + r) k = true) ≤ (q ^ k) ^ J.card` with `0 ≤ q ≤ 1 / 2`, the Cesàro
averages of the unbounded weighted run-length sum `Y ω e = ∑_{k ∈ [K₀, e]} (a + b k) · 1_{R e k ω}`
satisfy almost surely
`limsup (1 / M) ∑_{e < M} Y ω e ≤ 4 q^{K₀} ((a + b K₀) / (1 - q) + b q / (1 - q)²)`. -/
theorem ae_limsup_avg_subproduct_runs_le {R : ℕ → ℕ → Ω → Bool}
    (hRm : ∀ e k, MeasurableSet {ω | R e k ω = true})
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {q a b : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsub : ∀ k, K₀ ≤ k → ∀ r : Fin k, ∀ J : Finset ℕ,
      P {ω | ∀ m ∈ J, R (m * k + r.1) k ω = true} ≤ ENNReal.ofReal ((q ^ k) ^ J.card)) :
    let Y : Ω → ℕ → ℝ := fun ω e =>
      ∑ k ∈ Finset.Icc K₀ e, if R e k ω = true then a + b * (k : ℝ) else 0
    let μ : ℝ := 4 * (q ^ K₀ * ((a + b * (K₀ : ℝ)) / (1 - q) + b * q / (1 - q) ^ 2))
    ∀ᵐ ω ∂P,
      limsup (fun M : ℕ => (∑ e ∈ Finset.range M, ENNReal.ofReal (Y ω e)) / (M : ℝ≥0∞)) atTop
        ≤ ENNReal.ofReal μ := by
  intro Y μ
  have hq1 : q < 1 := by linarith
  have hY0 : ∀ ω e, 0 ≤ Y ω e := fun ω e =>
    Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  let M : ℕ → ℕ := fun n => (n + 2) ^ 2
  let K : ℕ → ℕ := fun n => max K₀ (6 * (Nat.log2 (n + 2) + 1))
  let BadHi : ℕ → Set Ω := fun n =>
    ⋃ e ∈ Finset.range (M n), ⋃ k ∈ Finset.Icc (K n + 1) (M n), {ω | R e k ω = true}
  let BadLo : ℕ → Set Ω := fun n =>
    ⋃ k ∈ Finset.Icc K₀ (K n), ⋃ r : Fin k,
      {ω | 4 * q ^ k * ((M n / k + 1 : ℕ) : ℝ) + 2 * Real.log ((n + 2 : ℕ) : ℝ)
        ≤ (((Finset.range (M n / k + 1)).filter fun m => R (m * k + r.1) k ω = true).card : ℝ)}
  have hP_hi : ∀ n, P (BadHi n) ≤ ENNReal.ofReal (2 / (((n + 2 : ℕ) : ℝ) ^ 4)) := fun n => by
    have h1 : P (BadHi n) ≤ ∑ e ∈ Finset.range (M n), ∑ k ∈ Finset.Icc (K n + 1) (M n),
        P {ω | R e k ω = true} :=
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun e _ =>
        measure_biUnion_finset_le _ _)
    have hsingle : ∀ e k, K₀ ≤ k → P {ω | R e k ω = true} ≤ ENNReal.ofReal (q ^ k) :=
      fun e k hk => by
        have hk0 : 0 < k := lt_of_lt_of_le (by omega) hk
        have hsp := hsub k hk ⟨e % k, Nat.mod_lt e hk0⟩ {e / k}
        have hdm : e / k * k + e % k = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod e k
        simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, hdm] at hsp
        exact hsp
    have hinner : ∀ e, ∑ k ∈ Finset.Icc (K n + 1) (M n), P {ω | R e k ω = true}
        ≤ ENNReal.ofReal (2 * q ^ (K n + 1)) := fun e => by
      have hle : ∑ k ∈ Finset.Icc (K n + 1) (M n), P {ω | R e k ω = true}
          ≤ ∑ k ∈ Finset.Icc (K n + 1) (M n), ENNReal.ofReal (q ^ k) :=
        Finset.sum_le_sum fun k hk => hsingle e k (by
          have := (Finset.mem_Icc.1 hk).1; have : K₀ ≤ K n := le_max_left _ _; omega)
      refine hle.trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => pow_nonneg hq0 k]
      refine ENNReal.ofReal_le_ofReal ?_
      have hg := sum_geom_weight_le hq0 hq1 (a := 1) (b := 0) zero_le_one le_rfl (K n + 1) (M n)
      simp only [zero_mul, add_zero, zero_div, one_mul] at hg
      have hinv : 1 / (1 - q) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact hg.trans (mul_le_mul_of_nonneg_left hinv (pow_nonneg hq0 _) |>.trans_eq (mul_comm _ _))
    have hqK : q ^ (K n + 1) ≤ 1 / (((n + 2 : ℕ) : ℝ) ^ 6) := by
      have hK_ge : 6 * (Nat.log2 (n + 2) + 1) ≤ K n + 1 := by
        have hmr : 6 * (Nat.log2 (n + 2) + 1) ≤ K n := le_max_right _ _
        exact hmr.trans (Nat.le_succ _)
      have h2lt : (n + 2 : ℕ) < 2 ^ (Nat.log2 (n + 2) + 1) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
        rwa [← Nat.log2_eq_log_two] at this
      have hhalf : (1 / 2 : ℝ) ^ (Nat.log2 (n + 2) + 1) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h2lt.le)
      calc q ^ (K n + 1) ≤ (1 / 2 : ℝ) ^ (K n + 1) := pow_le_pow_left₀ hq0 hq _
        _ ≤ (1 / 2 : ℝ) ^ (6 * (Nat.log2 (n + 2) + 1)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_ge
        _ = ((1 / 2 : ℝ) ^ (Nat.log2 (n + 2) + 1)) ^ 6 := by rw [← pow_mul, mul_comm]
        _ ≤ (1 / ((n + 2 : ℕ) : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) hhalf 6
        _ = 1 / (((n + 2 : ℕ) : ℝ) ^ 6) := by rw [one_div_pow]
    refine h1.trans ((Finset.sum_le_sum fun e _ => hinner e).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hMcast : (M n : ℝ) = (((n + 2 : ℕ) : ℝ)) ^ 2 := by dsimp only [M]; push_cast; rfl
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    calc (M n : ℝ) * (2 * q ^ (K n + 1))
        ≤ (((n + 2 : ℕ) : ℝ) ^ 2) * (2 * (1 / (((n + 2 : ℕ) : ℝ) ^ 6))) := by
          rw [hMcast]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqK (by norm_num))
            (by positivity)
      _ = 2 / (((n + 2 : ℕ) : ℝ) ^ 4) := by field_simp [hpos.ne']
  have hP_lo : ∀ n, P (BadLo n) ≤ ENNReal.ofReal (((K n : ℝ) ^ 2) / (((n + 2 : ℕ) : ℝ) ^ 4)) := by
    intro n
    have h1 : P (BadLo n) ≤ ∑ k ∈ Finset.Icc K₀ (K n), ∑ r : Fin k,
        P {ω | 4 * q ^ k * ((M n / k + 1 : ℕ) : ℝ) + 2 * Real.log ((n + 2 : ℕ) : ℝ)
          ≤ (((Finset.range (M n / k + 1)).filter fun m =>
              R (m * k + r.1) k ω = true).card : ℝ)} :=
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ =>
        measure_iUnion_fintype_le _ _)
    refine h1.trans ?_
    have hterm : ∀ k ∈ Finset.Icc K₀ (K n), ∀ r : Fin k,
        P {ω | 4 * q ^ k * ((M n / k + 1 : ℕ) : ℝ) + 2 * Real.log ((n + 2 : ℕ) : ℝ)
          ≤ (((Finset.range (M n / k + 1)).filter fun m =>
              R (m * k + r.1) k ω = true).card : ℝ)}
          ≤ ENNReal.ofReal (1 / (((n + 2 : ℕ) : ℝ) ^ 4)) := fun k hk r =>
      subproduct_chernoff_le (fun m => hRm (m * k + r.1) k) (by omega) (pow_nonneg hq0 k)
        (fun J _ => hsub k (Finset.mem_Icc.1 hk).1 r J)
    calc ∑ k ∈ Finset.Icc K₀ (K n), ∑ r : Fin k, _
        ≤ ∑ k ∈ Finset.Icc K₀ (K n), ∑ _r : Fin k, ENNReal.ofReal (1 / (((n + 2 : ℕ) : ℝ) ^ 4)) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun r _ => hterm k hk r
      _ = ENNReal.ofReal ((∑ k ∈ Finset.Icc K₀ (K n), (k : ℝ)) / (((n + 2 : ℕ) : ℝ) ^ 4)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.sum_mul]
          have hcast : (∑ i ∈ Finset.Icc K₀ (K n), (i : ℝ≥0∞))
              = ENNReal.ofReal (∑ k ∈ Finset.Icc K₀ (K n), (k : ℝ)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
            exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_natCast k).symm
          rw [hcast, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (((K n : ℝ) ^ 2) / (((n + 2 : ℕ) : ℝ) ^ 4)) := by
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
          calc ∑ k ∈ Finset.Icc K₀ (K n), (k : ℝ)
              ≤ ∑ _k ∈ Finset.Icc K₀ (K n), (K n : ℝ) :=
                Finset.sum_le_sum fun k hk => by exact_mod_cast (Finset.mem_Icc.1 hk).2
            _ = ((Finset.Icc K₀ (K n)).card : ℝ) * (K n : ℝ) := by simp
            _ ≤ (K n : ℝ) * (K n : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                have hcard : (Finset.Icc K₀ (K n)).card ≤ K n := by rw [Nat.card_Icc]; omega
                exact_mod_cast hcard
            _ = (K n : ℝ) ^ 2 := by ring
  have hK_le : ∀ n, (K n : ℝ) ≤ (K₀ : ℝ) + 6 * ((Nat.log2 (n + 2) + 1 : ℕ) : ℝ) := fun n => by
    dsimp only [K]
    rcases le_total K₀ (6 * (Nat.log2 (n + 2) + 1)) with h | h
    · rw [max_eq_right h]; push_cast; linarith
    · rw [max_eq_left h]; push_cast; linarith
  have hK_pow4 : ∀ n, (K n : ℝ) ^ 4 ≤ 8 * ((K₀ : ℝ) ^ 4 + 1296 * 528 * ((n + 2 : ℕ) : ℝ)) := by
    intro n
    have hlR : (((Nat.log2 (n + 2) + 1 : ℕ) : ℝ)) ^ 4 ≤ 528 * ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast log2_add_one_pow_four_le (N := n + 2) (by omega)
    have hxy : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := fun x y hx hy => by
      have : 0 ≤ (x - y) ^ 2 * (7 * x ^ 2 + 10 * x * y + 7 * y ^ 2) := by positivity
      linarith
    have h3 := hxy (K₀ : ℝ) (6 * ((Nat.log2 (n + 2) + 1 : ℕ) : ℝ))
      (Nat.cast_nonneg _) (by positivity)
    calc (K n : ℝ) ^ 4 ≤ ((K₀ : ℝ) + 6 * ((Nat.log2 (n + 2) + 1 : ℕ) : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hK_le n) 4
      _ ≤ 8 * ((K₀ : ℝ) ^ 4 + (6 * ((Nat.log2 (n + 2) + 1 : ℕ) : ℝ)) ^ 4) := h3
      _ = 8 * ((K₀ : ℝ) ^ 4 + 1296 * (((Nat.log2 (n + 2) + 1 : ℕ) : ℝ)) ^ 4) := by ring
      _ ≤ 8 * ((K₀ : ℝ) ^ 4 + 1296 * (528 * ((n + 2 : ℕ) : ℝ))) := by nlinarith
      _ = 8 * ((K₀ : ℝ) ^ 4 + 1296 * 528 * ((n + 2 : ℕ) : ℝ)) := by ring
  set C_K : ℝ := 8 * ((K₀ : ℝ) ^ 4 + 1296 * 528) with hCK_def
  have hCK0 : 0 ≤ C_K := by positivity
  have hK4_le : ∀ n, (K n : ℝ) ^ 4 ≤ C_K * ((n + 2 : ℕ) : ℝ) := fun n => by
    have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
    have := hK_pow4 n
    have hK04 : 0 ≤ (K₀ : ℝ) ^ 4 := by positivity
    nlinarith
  have hsum_bad : ∑' n, P (BadHi n ∪ BadLo n) ≠ ⊤ := by
    have hbound : ∀ n, P (BadHi n ∪ BadLo n)
        ≤ ENNReal.ofReal ((2 + C_K) * (1 / (((n + 2 : ℕ) : ℝ) ^ 2))) := fun n => by
      have hu := (measure_union_le (BadHi n) (BadLo n)).trans (add_le_add (hP_hi n) (hP_lo n))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hu
      refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
      have hN1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      have hNpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by linarith
      have hK1 : (1 : ℝ) ≤ (K n : ℝ) := by
        have : 1 ≤ K n := hK₀.trans (le_max_left _ _); exact_mod_cast this
      have hK24 : (K n : ℝ) ^ 2 ≤ (K n : ℝ) ^ 4 := by
        have hsq : (1 : ℝ) ≤ (K n : ℝ) ^ 2 := by nlinarith
        calc (K n : ℝ) ^ 2 = (K n : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (K n : ℝ) ^ 2 * (K n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          _ = (K n : ℝ) ^ 4 := by ring
      have hNle : ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hK2 : (K n : ℝ) ^ 2 ≤ C_K * ((n + 2 : ℕ) : ℝ) ^ 2 :=
        hK24.trans ((hK4_le n).trans (mul_le_mul_of_nonneg_left hNle hCK0))
      have h2N : (2 : ℝ) ≤ 2 * ((n + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      rw [← add_div]
      calc (2 + (K n : ℝ) ^ 2) / ((n + 2 : ℕ) : ℝ) ^ 4
          ≤ (2 * ((n + 2 : ℕ) : ℝ) ^ 2 + C_K * ((n + 2 : ℕ) : ℝ) ^ 2) / ((n + 2 : ℕ) : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (2 + C_K) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by field_simp [hNpos.ne']
    have htsum_real : Summable fun n : ℕ => (2 + C_K) * (1 / (((n + 2 : ℕ) : ℝ) ^ 2)) :=
      (summable_one_div_sq.comp_injective (add_left_injective 2)).mul_left (2 + C_K)
    have htsum_e : ∑' n : ℕ, ENNReal.ofReal ((2 + C_K) * (1 / (((n + 2 : ℕ) : ℝ) ^ 2))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) htsum_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_e (tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem hsum_bad] with ω hω
  let err : ℕ → ℝ := fun n =>
    (a + b * (K n : ℝ)) * (K n : ℝ) * (4 * (K n : ℝ) + 2 * (K n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))
      / ((M n : ℝ))
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hdom : ∀ n, 0 ≤ err n ∧ err n ≤ (a + b) * (6 * C_K) / ((n + 2 : ℕ) : ℝ) := fun n => by
      have hN1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      have hNpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by linarith
      have hK1 : (1 : ℝ) ≤ (K n : ℝ) := by
        have : 1 ≤ K n := hK₀.trans (le_max_left _ _); exact_mod_cast this
      have hlog : Real.log ((n + 2 : ℕ) : ℝ) ≤ (K n : ℝ) := by
        have hl := log_le_log2_add_one (N := n + 2) (by omega)
        have hKge : Nat.log2 (n + 2) + 1 ≤ K n := by
          have hmr : 6 * (Nat.log2 (n + 2) + 1) ≤ K n := le_max_right _ _
          omega
        exact hl.trans (by exact_mod_cast hKge)
      have hlog0 : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_nonneg hN1
      constructor
      · dsimp only [err]; positivity
      · dsimp only [err, M]
        have hab : a + b * (K n : ℝ) ≤ (a + b) * (K n : ℝ) := by nlinarith
        have hfac : 4 * (K n : ℝ) + 2 * (K n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)
            ≤ 6 * (K n : ℝ) ^ 2 := by nlinarith
        have hnum : (a + b * (K n : ℝ)) * (K n : ℝ)
              * (4 * (K n : ℝ) + 2 * (K n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))
            ≤ (a + b) * 6 * (K n : ℝ) ^ 4 := by
          have h1 : (a + b * (K n : ℝ)) * (K n : ℝ) ≤ (a + b) * (K n : ℝ) ^ 2 := by nlinarith
          have h2 : ((a + b) * (K n : ℝ) ^ 2) * (6 * (K n : ℝ) ^ 2) = (a + b) * 6 * (K n : ℝ) ^ 4 :=
            by ring
          calc (a + b * (K n : ℝ)) * (K n : ℝ)
                * (4 * (K n : ℝ) + 2 * (K n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))
              ≤ ((a + b) * (K n : ℝ) ^ 2) * (6 * (K n : ℝ) ^ 2) :=
                mul_le_mul h1 hfac (by positivity) (by positivity)
            _ = (a + b) * 6 * (K n : ℝ) ^ 4 := h2
        have hnum2 : (a + b) * 6 * (K n : ℝ) ^ 4 ≤ (a + b) * (6 * C_K) * ((n + 2 : ℕ) : ℝ) := by
          have := hK4_le n; nlinarith
        have hMcast : (((n + 2) ^ 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) ^ 2 := by push_cast; rfl
        rw [hMcast]
        calc _ ≤ ((a + b) * (6 * C_K) * ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (hnum.trans hnum2) (by positivity)
          _ = (a + b) * (6 * C_K) / ((n + 2 : ℕ) : ℝ) := by field_simp [hNpos.ne']
    have hzero : Tendsto (fun n : ℕ => (a + b) * (6 * C_K) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
          (tendsto_add_atTop_nat 2))
      simpa [div_eq_mul_inv] using h1.const_mul ((a + b) * (6 * C_K))
    exact squeeze_zero (fun n => (hdom n).1) (fun n => (hdom n).2) hzero
  have hsq_le : ∀ᶠ n in atTop,
      (∑ e ∈ Finset.range (M n), ENNReal.ofReal (Y ω e)) / (M n : ℝ≥0∞)
        ≤ ENNReal.ofReal (μ + err n) := by
    filter_upwards [hω] with n hn
    have hnotHi : ω ∉ BadHi n := fun h => hn (Or.inl h)
    have hnotLo : ω ∉ BadLo n := fun h => hn (Or.inr h)
    have hMpos : (0 : ℝ) < (M n : ℝ) := by dsimp only [M]; positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => hY0 ω e,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hMpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hMpos]
    have hY_trunc : ∀ e ∈ Finset.range (M n),
        Y ω e ≤ ∑ k ∈ Finset.Icc K₀ (K n), if R e k ω = true then a + b * (k : ℝ) else 0 := by
      intro e he
      have he_lt : e < M n := Finset.mem_range.1 he
      dsimp only [Y]
      have hsub_le : ∑ k ∈ Finset.Icc K₀ e, (if R e k ω = true then a + b * (k : ℝ) else 0)
          ≤ ∑ k ∈ Finset.Icc K₀ (M n), (if R e k ω = true then a + b * (k : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right he_lt.le)
          fun _ _ _ => by split_ifs <;> positivity
      refine hsub_le.trans ?_
      have hzero_hi : ∀ k ∈ Finset.Icc K₀ (M n), k ∉ Finset.Icc K₀ (K n) →
          (if R e k ω = true then a + b * (k : ℝ) else 0) = 0 := fun k hk hnk => by
        rw [Finset.mem_Icc] at hk hnk
        have hkgt : K n + 1 ≤ k := by omega
        have hfalse : R e k ω ≠ true := fun ht => hnotHi <|
          Set.mem_iUnion₂.2 ⟨e, he, Set.mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 ⟨hkgt, hk.2⟩, ht⟩⟩
        rw [ite_eq_right hfalse]
      have heq : ∑ k ∈ Finset.Icc K₀ (M n), (if R e k ω = true then a + b * (k : ℝ) else 0)
          = ∑ k ∈ (Finset.Icc K₀ (M n)) ∩ Finset.Icc K₀ (K n),
              (if R e k ω = true then a + b * (k : ℝ) else 0) :=
        (Finset.sum_subset Finset.inter_subset_left fun k hk hni =>
          hzero_hi k hk fun hmem => hni (Finset.mem_inter.2 ⟨hk, hmem⟩)).symm
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => by split_ifs <;> positivity
    have hswap : ∑ e ∈ Finset.range (M n), Y ω e
        ≤ ∑ k ∈ Finset.Icc K₀ (K n), (a + b * (k : ℝ))
            * ∑ e ∈ Finset.range (M n), (if R e k ω = true then (1 : ℝ) else 0) := by
      calc ∑ e ∈ Finset.range (M n), Y ω e
          ≤ ∑ e ∈ Finset.range (M n), ∑ k ∈ Finset.Icc K₀ (K n),
              (if R e k ω = true then a + b * (k : ℝ) else 0) := Finset.sum_le_sum hY_trunc
        _ = ∑ k ∈ Finset.Icc K₀ (K n), ∑ e ∈ Finset.range (M n),
              (if R e k ω = true then a + b * (k : ℝ) else 0) := Finset.sum_comm
        _ = ∑ k ∈ Finset.Icc K₀ (K n), (a + b * (k : ℝ))
              * ∑ e ∈ Finset.range (M n), (if R e k ω = true then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    have hcount_k : ∀ k ∈ Finset.Icc K₀ (K n),
        ∑ e ∈ Finset.range (M n), (if R e k ω = true then (1 : ℝ) else 0)
          ≤ 4 * q ^ k * (M n : ℝ) + 4 * (k : ℝ) + 2 * (k : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := hK₀.trans (Finset.mem_Icc.1 hk).1
      have hres := sum_range_le_sum_residues (M := M n) hk1
        (f := fun e => if R e k ω = true then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
      refine hres.trans ?_
      have hr_bd : ∀ r : Fin k,
          ∑ m ∈ Finset.range (M n / k + 1), (if R (m * k + r.1) k ω = true then (1 : ℝ) else 0)
            ≤ 4 * q ^ k * ((M n / k + 1 : ℕ) : ℝ) + 2 * Real.log ((n + 2 : ℕ) : ℝ) := fun r => by
        have hcard_eq : ∑ m ∈ Finset.range (M n / k + 1),
              (if R (m * k + r.1) k ω = true then (1 : ℝ) else 0)
            = (((Finset.range (M n / k + 1)).filter fun m =>
                R (m * k + r.1) k ω = true).card : ℝ) := by
          simp [Finset.sum_boole]
        rw [hcard_eq]
        by_contra hlt; push Not at hlt
        exact hnotLo (Set.mem_iUnion₂.2 ⟨k, hk, Set.mem_iUnion.2 ⟨r, hlt.le⟩⟩)
      have hsum_r := Finset.sum_le_sum (s := Finset.univ) fun (r : Fin k) _ => hr_bd r
      refine hsum_r.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdiv_le : (k : ℝ) * ((M n / k : ℕ) : ℝ) ≤ (M n : ℝ) := by
        exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self (M n) k)
      have hq1_le : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1.le
      have hkmul : (k : ℝ) * ((M n / k + 1 : ℕ) : ℝ) ≤ (M n : ℝ) + (k : ℝ) := by
        push_cast; linarith
      have h4q : 4 * q ^ k * ((k : ℝ) * ((M n / k + 1 : ℕ) : ℝ))
          ≤ 4 * q ^ k * (M n : ℝ) + 4 * (k : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hkmul (by positivity : 0 ≤ 4 * q ^ k)
        have h2 : 4 * q ^ k * (k : ℝ) ≤ 4 * 1 * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1_le (by norm_num))
            (Nat.cast_nonneg k)
        linarith
      nlinarith
    have htot := hswap.trans (Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hcount_k k hk) (by positivity))
    refine htot.trans ?_
    have hsplit : ∑ k ∈ Finset.Icc K₀ (K n), (a + b * (k : ℝ))
          * (4 * q ^ k * (M n : ℝ) + 4 * (k : ℝ) + 2 * (k : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))
        = (4 * ∑ k ∈ Finset.Icc K₀ (K n), (a + b * (k : ℝ)) * q ^ k) * (M n : ℝ)
          + ∑ k ∈ Finset.Icc K₀ (K n), (a + b * (k : ℝ))
              * (4 * (k : ℝ) + 2 * (k : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, add_mul]
    have hmain_le : 4 * ∑ k ∈ Finset.Icc K₀ (K n), (a + b * (k : ℝ)) * q ^ k ≤ μ :=
      mul_le_mul_of_nonneg_left (sum_geom_weight_le hq0 hq1 ha hb K₀ (K n)) (by norm_num)
    have herr_le : ∑ k ∈ Finset.Icc K₀ (K n), (a + b * (k : ℝ))
          * (4 * (k : ℝ) + 2 * (k : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ≤ err n * (M n : ℝ) := by
      have hterm_le : ∀ k ∈ Finset.Icc K₀ (K n),
          (a + b * (k : ℝ)) * (4 * (k : ℝ) + 2 * (k : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))
            ≤ (a + b * (K n : ℝ))
                * (4 * (K n : ℝ) + 2 * (K n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) := fun k hk => by
        have hkK : (k : ℝ) ≤ (K n : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).2
        have hlog0 : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))
        exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
      calc ∑ k ∈ Finset.Icc K₀ (K n), _
          ≤ ∑ _k ∈ Finset.Icc K₀ (K n), (a + b * (K n : ℝ))
              * (4 * (K n : ℝ) + 2 * (K n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = ((Finset.Icc K₀ (K n)).card : ℝ) * ((a + b * (K n : ℝ))
              * (4 * (K n : ℝ) + 2 * (K n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))) := by simp
        _ ≤ (K n : ℝ) * ((a + b * (K n : ℝ))
              * (4 * (K n : ℝ) + 2 * (K n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))) := by
            have hcard : (Finset.Icc K₀ (K n)).card ≤ K n := by rw [Nat.card_Icc]; omega
            have hlog0 : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = err n * (M n : ℝ) := by dsimp only [err]; field_simp [hMpos.ne']
    exact add_le_add (mul_le_mul_of_nonneg_right hmain_le hMpos.le) herr_le
  have hsq_lim : limsup (fun m : ℕ =>
      (∑ e ∈ Finset.range (m * m), ENNReal.ofReal (Y ω e)) / ((m * m : ℕ) : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal μ := by
    rw [limsup_eq_shift_nat _ 2]
    have hfun : (fun n : ℕ =>
        (∑ e ∈ Finset.range ((n + 2) * (n + 2)), ENNReal.ofReal (Y ω e))
          / (((n + 2) * (n + 2) : ℕ) : ℝ≥0∞))
        = fun n => (∑ e ∈ Finset.range (M n), ENNReal.ofReal (Y ω e)) / (M n : ℝ≥0∞) := by
      funext n; simp [M, sq]
    rw [hfun]
    have htend : Tendsto (fun n => ENNReal.ofReal (μ + err n)) atTop (𝓝 (ENNReal.ofReal μ)) := by
      simpa [add_zero] using ENNReal.tendsto_ofReal (tendsto_const_nhds.add herr_tend)
    exact (limsup_le_limsup hsq_le).trans htend.limsup_eq.le
  exact limsup_avg_le_of_sq_subseq (fun e => ENNReal.ofReal (Y ω e)) hsq_lim

end SubProductRuns

/-! ## Section 3 — Master Unconditional `expectedCost` Combiner -/

section MasterCombiner

variable {H : Type} [DecidableEq H] {R : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **Eventually constant-in-`e` cell averages (`limsup_avg_eventually_le`):** if `X e ≤ c` for all
`e ≥ e₀` and `X e < ⊤` for all `e < e₀`, then `limsup (1/M) ∑_{e < M} X e ≤ c`. -/
theorem limsup_avg_eventually_le {X : ℕ → ℝ≥0∞} {c : ℝ≥0∞} {e₀ : ℕ}
    (hfin : ∀ e < e₀, X e ≠ ⊤) (hev : ∀ e, e₀ ≤ e → X e ≤ c) :
    limsup (fun M : ℕ => (∑ e ∈ Finset.range M, X e) / (M : ℝ≥0∞)) atTop ≤ c := by
  set B : ℝ≥0∞ := ∑ e ∈ Finset.range e₀, X e
  have hB : B ≠ ⊤ := ne_top_of_lt (ENNReal.sum_lt_top.2 fun e he =>
    (hfin e (Finset.mem_range.1 he)).lt_top)
  have hbd : ∀ᶠ M : ℕ in atTop,
      (∑ e ∈ Finset.range M, X e) / (M : ℝ≥0∞) ≤ B / (M : ℝ≥0∞) + c := by
    filter_upwards [eventually_ge_atTop (max e₀ 1)] with M hM
    have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 0 < M by omega).ne'
    have hle : ∑ e ∈ Finset.range M, X e ≤ B + c * (M : ℝ≥0∞) := by
      have hsplit : ∑ e ∈ Finset.range M, X e
          = ∑ e ∈ Finset.range e₀, X e + ∑ e ∈ Finset.Ico e₀ M, X e := by
        rw [Finset.sum_range_add_sum_Ico _ (le_trans (le_max_left _ _) hM)]
      rw [hsplit]
      refine add_le_add le_rfl ?_
      calc ∑ e ∈ Finset.Ico e₀ M, X e
          ≤ ∑ _e ∈ Finset.Ico e₀ M, c :=
            Finset.sum_le_sum fun e he => hev e (Finset.mem_Ico.1 he).1
        _ = ((M - e₀ : ℕ) : ℝ≥0∞) * c := by simp [Nat.card_Ico]
        _ ≤ (M : ℝ≥0∞) * c := mul_le_mul_left (by exact_mod_cast Nat.sub_le M e₀) c
        _ = c * (M : ℝ≥0∞) := mul_comm _ _
    calc (∑ e ∈ Finset.range M, X e) / (M : ℝ≥0∞)
        ≤ (B + c * (M : ℝ≥0∞)) / (M : ℝ≥0∞) := ENNReal.div_le_div_right hle _
      _ = B / (M : ℝ≥0∞) + c * (M : ℝ≥0∞) / (M : ℝ≥0∞) := ENNReal.add_div
      _ = B / (M : ℝ≥0∞) + c := by
          rw [ENNReal.mul_div_cancel_right hM0 (ENNReal.natCast_ne_top M)]
  have htend : Tendsto (fun M : ℕ => B / (M : ℝ≥0∞) + c) atTop (𝓝 c) := by
    have h0 : Tendsto (fun M : ℕ => B / (M : ℝ≥0∞)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun M : ℕ => B.toReal / (M : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using h1.const_mul B.toReal
      have hev_eq : ∀ᶠ M : ℕ in atTop, B / (M : ℝ≥0∞) = ENNReal.ofReal (B.toReal / (M : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        rw [ENNReal.ofReal_div_of_pos hMpos, ENNReal.ofReal_toReal hB, ENNReal.ofReal_natCast]
      have hof : Tendsto (fun M : ℕ => ENNReal.ofReal (B.toReal / (M : ℝ))) atTop (𝓝 0) := by
        simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
      exact hof.congr' (hev_eq.mono fun _ h => h.symm)
    simpa [zero_add] using h0.add tendsto_const_nhds
  exact (limsup_le_limsup hbd).trans htend.limsup_eq.le

/-- **Master unconditional `expectedCost` combiner (`expectedCost_le_of_ae_cell_limsup`):**
combines `cost_le_limsup_cells` with a random a.s. `limsup` cell-average upper bound `G ω`
(e.g. a sum of an eventually-constant random bound `g ω` on static levels + BLUE asymmetry shift,
plus deterministic a.s. rates from spaced mixing, `FullCellsWitness`, and Section 2) directly into
`σ.expectedCost P world la c ≤ ∫⁻ ω, G ω ∂P`. Requires zero `LongRunWitness.converges`. -/
theorem expectedCost_le_of_ae_cell_limsup {Msg : Type} {P : Measure Ω}
    {world : Ω → World H R} (σ : CodedSolution H R Msg) (la : ℕ+) (c : Weights)
    {t₀ : Ω → Time} {W : ℝ} (hW : 0 < W)
    (hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (σ.plays (world ω) la) c (t₀ ω) ≠ ⊤)
    {X : Ω → ℕ → ℝ≥0∞} {G : Ω → ℝ≥0∞}
    (hacc : ∀ᵐ ω ∂P, ∃ B₀ : ℝ≥0∞, B₀ ≠ ⊤ ∧ ∀ M : ℕ,
      (world ω).alignedAccruedCost (σ.plays (world ω) la) c (t₀ ω) ((M : ℝ) * W)
        ≤ (∑ e ∈ Finset.range M, X ω e) * ENNReal.ofReal W + B₀)
    (hlim : ∀ᵐ ω ∂P,
      limsup (fun M : ℕ => (∑ e ∈ Finset.range M, X ω e) / (M : ℝ≥0∞)) atTop ≤ G ω) :
    σ.expectedCost P world la c ≤ ∫⁻ ω, G ω ∂P := by
  have hpath : ∀ᵐ ω ∂P, (world ω).cost (σ.plays (world ω) la) c ≤ G ω := by
    filter_upwards [hfin, hacc, hlim] with ω hf ⟨B₀, hB₀, hM⟩ hl
    exact (cost_le_limsup_cells (world ω) (σ.plays (world ω) la) c hW hf (X ω) hB₀ hM).trans hl
  exact lintegral_mono_ae hpath

end MasterCombiner

end Unisono.Solutions.Adaptive
