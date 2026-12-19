/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.MomentTailBridgeV3

/-!
# Almost sure long-run averages from second moments, and the rates they give

`HasHybridRate` bounds the expectation of the limit superior of a long-run average. A bound on
the expectation of every term does not give that, since Fatou's lemma goes the other way. This
file bounds the limit superior almost surely, from second moments, so that its expectation is at
most the same constant.

* `integral_sq_sum_le_of_orthog_mod`, `integral_sq_sum_le_of_orthog`: the second moment of a sum
  of square-integrable terms that are orthogonal (`∫ D i * D j = 0` for `i ≠ j`), or orthogonal
  within each residue class modulo `L`, grows linearly in the number of terms.
* `ae_tendsto_zero_avg_of_integral_sq_le`, `ae_tendsto_zero_avg_of_orthog_L2`: then the averages
  over the first `m²` terms tend to zero almost surely. The squared averages have second moments
  of order `1/m²`, which are summable; this is Chebyshev's inequality with the Borel–Cantelli
  lemma.
* `limsup_avg_le_of_sq_subseq`: for nonnegative terms, a bound on the limit superior of the
  averages over the first `m²` terms bounds the limit superior over all `N`.
* `ae_limsup_avg_exp_queue_le`, `ae_limsup_avg_exp_queue_le_of_iIndepFun`: a queue `Q` with
  `Q (n + 1) ≤ max 0 (Q n + X n)` and increments with `∫ exp (α X n) ≤ ρ < 1`, each independent
  of the past, has long-run average of `exp (α Q n)` at most `1 / (1 - ρ)` almost surely.
* `ae_limsup_avg_le_of_spaced_L2`, `ae_limsup_avg_le_of_spaced_indep_L2`: the strong law for
  square-integrable nonnegative terms that are independent within residue classes, or
  independent at distance more than `L`.
* `hasHybridRate_of_ae_limsup_le`, `hasHybridRate_queue_quad_tail`,
  `hasHybridRate_sum_queues_quad_tail`: the `HasHybridRate` bounds, in particular for costs
  `a q + b q²` charged when a queue, or a sum of queues, exceeds a level `q₀`; the rate decays as
  `exp (-(α / 2) q₀)`, and as `exp (-(α / 2) q₀ / J)` for a sum of `J` queues that may depend on
  each other.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Unisono.Solutions.Adaptive

/-! ## Second moments of sums -/

section SecondMoment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The product of two square-integrable real functions is integrable. -/
theorem integrable_mul_of_memLp_two {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine (hf.integrable_sq.add hg.integrable_sq).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω), abs_nonneg (f ω),
    abs_nonneg (g ω)]

/-- **Orthogonal sums** (`integral_sq_sum_eq_of_orthog`): for square-integrable `D n` that are
pairwise orthogonal on a finite set `A`, the second moment of the sum over `A` is the sum of the
second moments. -/
theorem integral_sq_sum_eq_of_orthog {D : ℕ → Ω → ℝ} (hD : ∀ n, MemLp (D n) 2 μ)
    (A : Finset ℕ) (horth : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∫ ω, D i ω * D j ω ∂μ = 0) :
    ∫ ω, (∑ n ∈ A, D n ω) ^ 2 ∂μ = ∑ n ∈ A, ∫ ω, D n ω ^ 2 ∂μ := by
  have hexp : ∀ ω, (∑ n ∈ A, D n ω) ^ 2 = ∑ i ∈ A, ∑ j ∈ A, D i ω * D j ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_mul_of_memLp_two (hD i) (hD j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => integrable_mul_of_memLp_two (hD i) (hD j),
    Finset.sum_eq_single_of_mem i hi fun j hj hji => horth i hi j hj (Ne.symm hji)]
  simp_rw [sq]

/-- **Second moment of a sum orthogonal within residue classes**
(`integral_sq_sum_le_of_orthog_mod`): if square-integrable `D n` with `∫ D n ^ 2 ≤ C₂` are
orthogonal whenever `i ≠ j` and `i ≡ j (mod L)`, then `∫ (∑_{n<N} D n)² ≤ L C₂ N`. Terms in
different residue classes may be correlated: the sum splits into `L` sums, one per class, and
`(∑_{r<L} s_r)² ≤ L ∑_{r<L} s_r²`. -/
theorem integral_sq_sum_le_of_orthog_mod {D : ℕ → Ω → ℝ} (hD : ∀ n, MemLp (D n) 2 μ)
    {L : ℕ} (hL : 0 < L) {C₂ : ℝ} (hC₂ : ∀ n, ∫ ω, D n ω ^ 2 ∂μ ≤ C₂)
    (horth : ∀ i j, i ≠ j → i % L = j % L → ∫ ω, D i ω * D j ω ∂μ = 0) (N : ℕ) :
    ∫ ω, (∑ n ∈ range N, D n ω) ^ 2 ∂μ ≤ L * C₂ * N := by
  have hmaps : ∀ n ∈ range N, n % L ∈ range L := fun n _ => mem_range.2 (Nat.mod_lt n hL)
  have hsplit : ∀ ω, ∑ n ∈ range N, D n ω
      = ∑ r ∈ range L, ∑ n ∈ range N with n % L = r, D n ω := fun ω =>
    (sum_fiberwise_of_maps_to hmaps _).symm
  have hfib : ∑ r ∈ range L, ∑ n ∈ range N with n % L = r, C₂ = ∑ n ∈ range N, C₂ :=
    sum_fiberwise_of_maps_to hmaps fun _ => C₂
  have hint : ∀ r, Integrable (fun ω => (∑ n ∈ range N with n % L = r, D n ω) ^ 2) μ :=
    fun r => (memLp_finsetSum _ fun n _ => hD n).integrable_sq
  calc ∫ ω, (∑ n ∈ range N, D n ω) ^ 2 ∂μ
      ≤ ∫ ω, (L : ℝ) * ∑ r ∈ range L, (∑ n ∈ range N with n % L = r, D n ω) ^ 2 ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
          ((integrable_finsetSum _ fun r _ => hint r).const_mul _) (ae_of_all _ fun ω => ?_)
        simp only [hsplit ω]
        simpa only [card_range] using sq_sum_le_card_mul_sum_sq (s := range L)
          (f := fun r => ∑ n ∈ range N with n % L = r, D n ω)
    _ = L * ∑ r ∈ range L, ∑ n ∈ range N with n % L = r, ∫ ω, D n ω ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun r _ => hint r]
        congr 1
        refine sum_congr rfl fun r _ => integral_sq_sum_eq_of_orthog hD _ ?_
        intro i hi j hj hij
        exact horth i j hij ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
    _ ≤ L * ∑ r ∈ range L, ∑ n ∈ range N with n % L = r, C₂ := by
        gcongr with r _ n _
        exact hC₂ n
    _ = L * C₂ * N := by
        rw [hfib, sum_const, card_range, nsmul_eq_mul]
        ring

/-- **Second moment of an orthogonal sum** (`integral_sq_sum_le_of_orthog`): if
square-integrable `D n` with `∫ D n ^ 2 ≤ C₂` are pairwise orthogonal, then
`∫ (∑_{n<N} D n)² ≤ C₂ N`. -/
theorem integral_sq_sum_le_of_orthog {D : ℕ → Ω → ℝ} (hD : ∀ n, MemLp (D n) 2 μ) {C₂ : ℝ}
    (hC₂ : ∀ n, ∫ ω, D n ω ^ 2 ∂μ ≤ C₂) (horth : ∀ i j, i ≠ j → ∫ ω, D i ω * D j ω ∂μ = 0)
    (N : ℕ) : ∫ ω, (∑ n ∈ range N, D n ω) ^ 2 ∂μ ≤ C₂ * N := by
  simpa only [Nat.cast_one, one_mul] using
    integral_sq_sum_le_of_orthog_mod hD one_pos hC₂ (fun i j h _ => horth i j h) N

/-- `∑ 1 / m²` converges: for `n ≥ 1`, `∑_{i ≤ n} 1 / i² ≤ 2 - 1 / n`, since
`1 / (n + 1)² ≤ 1 / n - 1 / (n + 1)`. -/
theorem summable_one_div_sq : Summable fun m : ℕ => 1 / (m : ℝ) ^ 2 := by
  have key : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ range (n + 1), 1 / (i : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, Nat.cast_one]
    | succ n hn ih =>
      rw [sum_range_succ]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hstep : 1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hn']
      push_cast at hstep ⊢
      linarith only [ih, hstep]
  refine summable_of_sum_range_le (c := 2) (fun m => by positivity) fun n => ?_
  rcases n with _ | n
  · simp only [range_zero, sum_empty]
    norm_num
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num only [zero_add, range_one, sum_singleton, Nat.cast_zero]
    · have h := key n hn
      have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith only [h, this]

/-- **Averages over the squares tend to zero** (`ae_tendsto_zero_avg_of_integral_sq_le`): if
`∫ (∑_{n<N} D n)² ≤ C N` for every `N`, then `(1 / m²) ∑_{n<m²} D n → 0` almost surely. The
squared averages have `∫ ((1 / m²) ∑_{n<m²} D n)² ≤ C / m²`, which is summable in `m`, so the
sum over `m` of the squared averages has finite integral and is finite almost surely. -/
theorem ae_tendsto_zero_avg_of_integral_sq_le {D : ℕ → Ω → ℝ} (hD : ∀ n, MemLp (D n) 2 μ)
    {C : ℝ} (hC : ∀ N, ∫ ω, (∑ n ∈ range N, D n ω) ^ 2 ∂μ ≤ C * N) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => (1 / ((m * m : ℕ) : ℝ)) * ∑ n ∈ range (m * m), D n ω)
      atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    have h1 := hC 1
    simp only [range_one, sum_singleton, Nat.cast_one, mul_one] at h1
    exact (integral_nonneg fun ω => sq_nonneg (D 0 ω)).trans h1
  have hS : ∀ N, MemLp (fun ω => ∑ n ∈ range N, D n ω) 2 μ := fun N =>
    memLp_finsetSum _ fun n _ => hD n
  set a : ℕ → Ω → ℝ := fun m ω => (1 / ((m * m : ℕ) : ℝ)) * ∑ n ∈ range (m * m), D n ω
    with ha
  have hmeas : ∀ m, AEMeasurable (fun ω => ENNReal.ofReal (a m ω ^ 2)) μ := fun m =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hS (m * m)).aemeasurable.const_mul _).pow_const 2)
  have hlin : ∀ m, ∫⁻ ω, ENNReal.ofReal (a m ω ^ 2) ∂μ
      ≤ ENNReal.ofReal (C * (1 / (m : ℝ) ^ 2)) := by
    intro m
    have hint : Integrable (fun ω => a m ω ^ 2) μ := ((hS (m * m)).const_mul _).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ha, mul_pow]
    rw [integral_const_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      calc (1 / ((m * m : ℕ) : ℝ)) ^ 2 * ∫ ω, (∑ n ∈ range (m * m), D n ω) ^ 2 ∂μ
          ≤ (1 / ((m * m : ℕ) : ℝ)) ^ 2 * (C * ((m * m : ℕ) : ℝ)) := by
            gcongr
            exact hC _
        _ = C * (1 / (m : ℝ) ^ 2) := by
            push_cast
            field_simp
  have hsum : ∫⁻ ω, ∑' m, ENNReal.ofReal (a m ω ^ 2) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun m => hlin m)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      (summable_one_div_sq.mul_left C)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hsum] with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hre : ∀ m, (ENNReal.ofReal (a m ω ^ 2)).toReal = a m ω ^ 2 := fun m =>
    ENNReal.toReal_ofReal (sq_nonneg _)
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  simp only [Function.comp_def, hre, ENNReal.toReal_zero] at h1
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
  exact squeeze_zero_norm (fun m => (Real.norm_eq_abs _).le) h2

/-- **Strong law for orthogonal square-integrable terms** (`ae_tendsto_zero_avg_of_orthog_L2`):
if square-integrable `D n` are pairwise orthogonal with `∫ D n ^ 2 ≤ C₂`, then
`∫ (∑_{n<N} D n)² ≤ C₂ N` (`integral_sq_sum_le_of_orthog`) and the averages over the first `m²`
terms tend to zero almost surely. -/
theorem ae_tendsto_zero_avg_of_orthog_L2 {D : ℕ → Ω → ℝ} (hD : ∀ n, MemLp (D n) 2 μ)
    {C₂ : ℝ} (hC₂ : ∀ n, ∫ ω, D n ω ^ 2 ∂μ ≤ C₂)
    (horth : ∀ i j, i ≠ j → ∫ ω, D i ω * D j ω ∂μ = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => (1 / ((m * m : ℕ) : ℝ)) * ∑ n ∈ range (m * m), D n ω)
      atTop (𝓝 0) :=
  ae_tendsto_zero_avg_of_integral_sq_le hD (integral_sq_sum_le_of_orthog hD hC₂ horth)

end SecondMoment

/-! ## From the squares to all averages -/

section Sandwich

/-- `a / b * (b / c) = a / c` in `ℝ≥0∞` for `b ≠ 0, ⊤`. -/
theorem ennreal_div_mul_div_cancel {a b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    a / b * (b / c) = a / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc b⁻¹,
    ENNReal.inv_mul_cancel hb0 hbt, one_mul]

/-- For `N ≥ 1` and `m = ⌊√N⌋`, the average over the first `N` nonnegative terms is at most the
average over the first `(m + 1)²` terms times `(1 + 1/m)²`: the sum grows with `N`, `m² ≤ N`,
and `(m + 1)² / m² = (1 + 1/m)²`. -/
theorem avg_le_sq_avg_mul (V : ℕ → ℝ≥0∞) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ range N, V n) / (N : ℝ≥0∞)
      ≤ (∑ n ∈ range ((N.sqrt + 1) * (N.sqrt + 1)), V n)
          / (((N.sqrt + 1) * (N.sqrt + 1) : ℕ) : ℝ≥0∞) * (1 + (N.sqrt : ℝ≥0∞)⁻¹) ^ 2 := by
  set m := N.sqrt with hm_def
  have hm : m ≠ 0 := by
    have := Nat.le_sqrt.2 (show 1 * 1 ≤ N by omega)
    omega
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm
  have hb0 : (((m + 1) * (m + 1) : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)).ne'
  have hratio : (1 + (m : ℝ≥0∞)⁻¹) ^ 2
      = (((m + 1) * (m + 1) : ℕ) : ℝ≥0∞) / ((m * m : ℕ) : ℝ≥0∞) := by
    have h1 : 1 + (m : ℝ≥0∞)⁻¹ = ((m : ℝ≥0∞) + 1) / m := by
      rw [ENNReal.add_div, ENNReal.div_self hm0 (ENNReal.natCast_ne_top m), one_div]
    rw [h1, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
    push_cast
    ring_nf
  rw [hratio, ennreal_div_mul_div_cancel hb0 (ENNReal.natCast_ne_top _)]
  exact ENNReal.div_le_div (sum_le_sum_of_subset (range_subset_range.2 (Nat.lt_succ_sqrt N).le))
    (by exact_mod_cast Nat.sqrt_le N)

/-- `(1 + 1/m)² → 1` in `ℝ≥0∞`. -/
theorem tendsto_one_add_inv_sq : Tendsto (fun m : ℕ => (1 + (m : ℝ≥0∞)⁻¹) ^ 2) atTop (𝓝 1) := by
  have h := ((ENNReal.continuous_pow 2).tendsto _).comp
    ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).add ENNReal.tendsto_inv_nat_nhds_zero)
  simpa only [Function.comp_def, add_zero, one_pow] using h

/-- **From the squares to all averages** (`limsup_avg_le_of_sq_subseq`): for nonnegative terms
`V n`, if the averages over the first `m²` terms have limit superior at most `L`, so do the
averages over the first `N` terms, for all `N`. -/
theorem limsup_avg_le_of_sq_subseq (V : ℕ → ℝ≥0∞) {L : ℝ≥0∞}
    (h : limsup (fun m : ℕ => (∑ n ∈ range (m * m), V n) / ((m * m : ℕ) : ℝ≥0∞)) atTop ≤ L) :
    limsup (fun N : ℕ => (∑ n ∈ range N, V n) / (N : ℝ≥0∞)) atTop ≤ L := by
  set A : ℕ → ℝ≥0∞ := fun m => (∑ n ∈ range (m * m), V n) / ((m * m : ℕ) : ℝ≥0∞)
  have hsq : Tendsto (fun N : ℕ => N.sqrt) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * b, fun N hN => Nat.le_sqrt.2 hN⟩
  have hu : limsup (fun N : ℕ => A (N.sqrt + 1)) atTop ≤ L :=
    le_trans (((tendsto_add_atTop_nat 1).comp hsq).limsup_comp_le_limsup (u := A)) h
  have hv : limsup (fun N : ℕ => (1 + (N.sqrt : ℝ≥0∞)⁻¹) ^ 2) atTop = 1 :=
    (tendsto_one_add_inv_sq.comp hsq).limsup_eq
  calc limsup (fun N : ℕ => (∑ n ∈ range N, V n) / (N : ℝ≥0∞)) atTop
      ≤ limsup ((fun N : ℕ => A (N.sqrt + 1)) * fun N : ℕ => (1 + (N.sqrt : ℝ≥0∞)⁻¹) ^ 2)
          atTop :=
        limsup_le_limsup (eventually_atTop.2 ⟨1, fun N hN => avg_le_sq_avg_mul V hN⟩)
    _ ≤ limsup (fun N : ℕ => A (N.sqrt + 1)) atTop
          * limsup (fun N : ℕ => (1 + (N.sqrt : ℝ≥0∞)⁻¹) ^ 2) atTop :=
        ENNReal.limsup_mul_le' (Or.inr (by rw [hv]; exact ENNReal.one_ne_top))
          (Or.inr (by rw [hv]; exact one_ne_zero))
    _ ≤ L := by rw [hv, mul_one]; exact hu

/-- The limit superior of a sum of two sequences in `ℝ≥0∞` is at most the sum of the limit
superiors. -/
theorem limsup_add_le_nat (u v : ℕ → ℝ≥0∞) :
    limsup (fun N => u N + v N) atTop ≤ limsup u atTop + limsup v atTop := by
  simp only [limsup_eq_iInf_iSup_of_nat]
  rw [ENNReal.iInf_add_iInf fun i j => ⟨max i j, add_le_add
    (biSup_mono fun k hk => le_trans (le_max_left i j) hk)
    (biSup_mono fun k hk => le_trans (le_max_right i j) hk)⟩]
  exact iInf_mono fun n => iSup₂_le fun i hi =>
    add_le_add (le_iSup₂ (f := fun i (_ : i ≥ n) => u i) i hi)
      (le_iSup₂ (f := fun i (_ : i ≥ n) => v i) i hi)

/-- The limit superior of a finite sum of sequences in `ℝ≥0∞` is at most the sum of the limit
superiors. -/
theorem limsup_sum_le_nat {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    limsup (fun N => ∑ i ∈ s, u i N) atTop ≤ ∑ i ∈ s, limsup (u i) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, limsup_const, le_refl]
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (limsup_add_le_nat _ _).trans (add_le_add le_rfl ih)

/-- The limit superior of averages of `ofReal` of nonnegative reals, along the squares, is at
most `ofReal c` when the averages are eventually at most reals `b m → c`. -/
theorem limsup_sq_avg_le_of_tendsto {V : ℕ → ℝ} (hV : ∀ n, 0 ≤ V n) {b : ℕ → ℝ} {c : ℝ}
    (hb : Tendsto b atTop (𝓝 c))
    (hle : ∀ m, 1 ≤ m → (1 / ((m * m : ℕ) : ℝ)) * ∑ n ∈ range (m * m), V n ≤ b m) :
    limsup (fun m : ℕ => (∑ n ∈ range (m * m), ENNReal.ofReal (V n))
      / ((m * m : ℕ) : ℝ≥0∞)) atTop ≤ ENNReal.ofReal c := by
  rw [← ((ENNReal.continuous_ofReal.tendsto c).comp hb).limsup_eq]
  refine limsup_le_limsup (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
  have hpos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hm
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hV n, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hle m hm))
  rw [div_eq_inv_mul, one_div]

end Sandwich

/-! ## Queues with negative drift -/

section Queue

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **A queue driven by independent increments** (`QueueDrift`): `Q` starts at `0`, stays
nonnegative and grows from `n` to `n + 1` at most by `X n`, truncated at `0`; `Q n` is measurable
for the σ-algebra `𝓕 n` of what is known at step `n`, `X n` for `𝓕 (n + 1)`, and `X n` is
independent of `𝓕 n`. -/
structure QueueDrift (μ : Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (Q X : ℕ → Ω → ℝ) : Prop where
  /-- What is known grows with `n`. -/
  mono : Monotone 𝓕
  /-- Every `𝓕 n` is coarser than the σ-algebra of `Ω`. -/
  le : ∀ n, 𝓕 n ≤ mΩ
  /-- `Q n` is known at step `n`. -/
  measurable_Q : ∀ n, Measurable[𝓕 n] (Q n)
  /-- `X n` is known at step `n + 1`. -/
  measurable_X : ∀ n, Measurable[𝓕 (n + 1)] (X n)
  /-- `X n` is independent of what is known at step `n`. -/
  indep : ∀ n, Indep (𝓕 n) (MeasurableSpace.comap (X n) inferInstance) μ
  /-- The queue starts empty. -/
  zero : ∀ ω, Q 0 ω = 0
  /-- The queue is nonnegative. -/
  nonneg : ∀ n ω, 0 ≤ Q n ω
  /-- The queue grows at most by the increment, truncated at `0`. -/
  step : ∀ n ω, Q (n + 1) ω ≤ max 0 (Q n ω + X n ω)

namespace QueueDrift

variable {𝓕 : ℕ → MeasurableSpace Ω} {Q X : ℕ → Ω → ℝ}

/-- A function known at step `n` is independent of `X n`. -/
theorem indepFun (hQ : QueueDrift μ 𝓕 Q X) {n : ℕ} {f : Ω → ℝ} (hf : Measurable[𝓕 n] f) :
    IndepFun f (X n) μ :=
  (IndepFun_iff_Indep f (X n) μ).2 (indep_of_indep_of_le_left (hQ.indep n) hf.comap_le)

/-- `Q k` is known at every step `n ≥ k`. -/
theorem measurable_Q_le (hQ : QueueDrift μ 𝓕 Q X) {k n : ℕ} (hkn : k ≤ n) :
    Measurable[𝓕 n] (Q k) :=
  (hQ.measurable_Q k).mono (hQ.mono hkn) le_rfl

/-- `X k` is known at every step `n > k`. -/
theorem measurable_X_lt (hQ : QueueDrift μ 𝓕 Q X) {k n : ℕ} (hkn : k < n) :
    Measurable[𝓕 n] (X k) :=
  (hQ.measurable_X k).mono (hQ.mono hkn) le_rfl

/-- `Q n` is measurable. -/
theorem measurable_Q' (hQ : QueueDrift μ 𝓕 Q X) (n : ℕ) : Measurable (Q n) :=
  (hQ.measurable_Q n).mono (hQ.le n) le_rfl

/-- `X n` is measurable. -/
theorem measurable_X' (hQ : QueueDrift μ 𝓕 Q X) (n : ℕ) : Measurable (X n) :=
  (hQ.measurable_X n).mono (hQ.le (n + 1)) le_rfl

/-- One step of the queue in exponential form: `exp (c Q (n + 1)) ≤ 1 + exp (c Q n) exp (c X n)`
for `c ≥ 0`. -/
theorem exp_step_le (hQ : QueueDrift μ 𝓕 Q X) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (ω : Ω) :
    Real.exp (c * Q (n + 1) ω) ≤ 1 + Real.exp (c * Q n ω) * Real.exp (c * X n ω) := by
  rw [← Real.exp_add, ← mul_add]
  calc Real.exp (c * Q (n + 1) ω) ≤ Real.exp (c * max 0 (Q n ω + X n ω)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hQ.step n ω) hc)
    _ ≤ 1 + Real.exp (c * (Q n ω + X n ω)) := by
        rcases le_total (Q n ω + X n ω) 0 with h | h
        · rw [max_eq_left h, mul_zero, Real.exp_zero]
          linarith [Real.exp_pos (c * (Q n ω + X n ω))]
        · rw [max_eq_right h]
          linarith [zero_le_one (α := ℝ)]

end QueueDrift

/-- A nonnegative measurable function whose `lintegral` of `ofReal` is at most `ofReal c` is
integrable, with integral at most `c` when `0 ≤ c`. -/
theorem integrable_and_integral_le_of_lintegral {f : Ω → ℝ} (hf : Measurable f)
    (h0 : ∀ ω, 0 ≤ f ω) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal c) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ c := by
  refine ⟨(integrable_toReal_of_lintegral_ne_top
    (ENNReal.measurable_ofReal.comp hf).aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).congr
    (ae_of_all _ fun ω => ENNReal.toReal_ofReal (h0 ω)), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc h

variable [IsProbabilityMeasure μ] {𝓕 : ℕ → MeasurableSpace Ω} {Q X : ℕ → Ω → ℝ}

/-- **Exponential second moment of the queue** (`QueueDrift.lintegral_exp_le`): if
`∫ exp (c X n) ≤ ρ₂ < 1` for every `n`, then `∫ exp (c Q n) ≤ 1 / (1 - ρ₂)` for every `n`, by
induction: `∫ exp (c Q (n + 1)) ≤ 1 + ρ₂ ∫ exp (c Q n)`. -/
theorem QueueDrift.lintegral_exp_le (hQ : QueueDrift μ 𝓕 Q X) {c ρ₂ : ℝ} (hc : 0 ≤ c)
    (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ < 1)
    (hX : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X n ω)) ∂μ ≤ ENNReal.ofReal ρ₂) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * Q n ω)) ∂μ ≤ ENNReal.ofReal (1 / (1 - ρ₂)) := by
  have hpos : 0 < 1 - ρ₂ := by linarith
  induction n with
  | zero =>
    simp only [hQ.zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
      measure_univ, mul_one]
    exact ENNReal.one_le_ofReal.2 (by rw [le_div_iff₀ hpos]; linarith)
  | succ n ih =>
    have hmQ : Measurable fun ω => ENNReal.ofReal (Real.exp (c * Q n ω)) :=
      ENNReal.measurable_ofReal.comp ((hQ.measurable_Q' n).const_mul c).exp
    have hmX : Measurable fun ω => ENNReal.ofReal (Real.exp (c * X n ω)) :=
      ENNReal.measurable_ofReal.comp ((hQ.measurable_X' n).const_mul c).exp
    have hind : IndepFun (fun ω => ENNReal.ofReal (Real.exp (c * Q n ω)))
        (fun ω => ENNReal.ofReal (Real.exp (c * X n ω))) μ :=
      (hQ.indepFun (hQ.measurable_Q n)).comp
        (ENNReal.measurable_ofReal.comp (measurable_id.const_mul c).exp)
        (ENNReal.measurable_ofReal.comp (measurable_id.const_mul c).exp)
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * Q (n + 1) ω)) ∂μ
        ≤ ∫⁻ ω, 1 + ENNReal.ofReal (Real.exp (c * Q n ω))
            * ENNReal.ofReal (Real.exp (c * X n ω)) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hQ.exp_step_le hc n ω)
      _ = 1 + (∫⁻ ω, ENNReal.ofReal (Real.exp (c * Q n ω)) ∂μ)
            * ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X n ω)) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            ← lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hmQ hmX hind]
          rfl
      _ ≤ 1 + ENNReal.ofReal (1 / (1 - ρ₂)) * ENNReal.ofReal ρ₂ := by gcongr; exact hX n
      _ = ENNReal.ofReal (1 / (1 - ρ₂)) := by
          have hne : 1 - ρ₂ ≠ 0 := hpos.ne'
          rw [← ENNReal.ofReal_mul (one_div_pos.2 hpos).le, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg (one_div_pos.2 hpos).le hρ₂0)]
          congr 1
          field_simp
          ring

/-- The pathwise inequality of the queue bound: if `V 0 = 1`, `V ≥ 0` and
`V (n + 1) ≤ 1 + ρ V n + D n`, then `(1 - ρ) ∑_{n<N} V n ≤ N + 1 + ∑_{n<N} D n`. -/
theorem sum_le_of_step {V D : ℕ → ℝ} {ρ : ℝ} (hV0 : V 0 = 1) (hV : ∀ n, 0 ≤ V n)
    (hstep : ∀ n, V (n + 1) ≤ 1 + ρ * V n + D n) (N : ℕ) :
    (1 - ρ) * ∑ n ∈ range N, V n ≤ N + 1 + ∑ n ∈ range N, D n := by
  have key : ∀ N : ℕ, (1 - ρ) * ∑ n ∈ range N, V n + V N ≤ N + 1 + ∑ n ∈ range N, D n := by
    intro N
    induction N with
    | zero => simp only [range_zero, sum_empty, mul_zero, zero_add, hV0, Nat.cast_zero,
        add_zero, le_refl]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      push_cast
      linear_combination ih + hstep N
  linarith only [key N, hV N]

/-- **The martingale differences of the queue bound** (`queueDiff`):
`exp (α Q n) (exp (α X n) - ∫ exp (α X n))`. For a queue with increments independent of the
past (`QueueDrift`) they are square-integrable and pairwise orthogonal. -/
def queueDiff (μ : Measure Ω) (α : ℝ) (Q X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (α * Q n ω) * (Real.exp (α * X n ω) - ∫ x, Real.exp (α * X n x) ∂μ)

/-- `exp (x q) ^ 2 = exp (2 x q)`. -/
theorem exp_mul_sq (x q : ℝ) : Real.exp (x * q) ^ 2 = Real.exp (2 * x * q) := by
  rw [sq, ← Real.exp_add]; ring_nf

/-- **Second moments of the differences** (`QueueDrift.memLp_queueDiff`): if
`∫ exp (α X n) ≤ ρ` and `∫ exp (2 α X n) ≤ ρ₂ < 1`, then `queueDiff μ α Q X n` is
square-integrable with `∫ (queueDiff μ α Q X n)² ≤ ρ₂ / (1 - ρ₂)`: it is `exp (α Q n)` times the
centred `exp (α X n)`, the two are independent, `∫ exp (2 α Q n) ≤ 1 / (1 - ρ₂)`
(`QueueDrift.lintegral_exp_le`) and the variance of `exp (α X n)` is at most `ρ₂`. -/
theorem QueueDrift.memLp_queueDiff (hQ : QueueDrift μ 𝓕 Q X) {α ρ ρ₂ : ℝ} (hα : 0 < α)
    (hρ0 : 0 ≤ ρ) (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ < 1)
    (hX1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X n ω)) ∂μ ≤ ENNReal.ofReal ρ)
    (hX2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * α * X n ω)) ∂μ ≤ ENNReal.ofReal ρ₂)
    (n : ℕ) :
    MemLp (queueDiff μ α Q X n) 2 μ ∧ ∫ ω, queueDiff μ α Q X n ω ^ 2 ∂μ ≤ ρ₂ / (1 - ρ₂) := by
  have hpos : 0 < 1 - ρ₂ := by linarith only [hρ₂]
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ x, Real.exp (α * X n x) ∂μ := ⟨_, rfl⟩
  have hem : Measurable fun ω => Real.exp (α * X n ω) := ((hQ.measurable_X' n).const_mul α).exp
  have he1 := integrable_and_integral_le_of_lintegral hem (fun ω => (Real.exp_pos _).le) hρ0
    (hX1 n)
  have he2 : Integrable (fun ω => Real.exp (α * X n ω) ^ 2) μ
      ∧ ∫ ω, Real.exp (α * X n ω) ^ 2 ∂μ ≤ ρ₂ := by
    simp only [exp_mul_sq]
    exact integrable_and_integral_le_of_lintegral ((hQ.measurable_X' n).const_mul (2 * α)).exp
      (fun ω => (Real.exp_pos _).le) hρ₂0 (hX2 n)
  have hVsq : Integrable (fun ω => Real.exp (α * Q n ω) ^ 2) μ
      ∧ ∫ ω, Real.exp (α * Q n ω) ^ 2 ∂μ ≤ 1 / (1 - ρ₂) := by
    simp only [exp_mul_sq]
    exact integrable_and_integral_le_of_lintegral ((hQ.measurable_Q' n).const_mul (2 * α)).exp
      (fun ω => (Real.exp_pos _).le) (one_div_pos.2 hpos).le
      (hQ.lintegral_exp_le (by positivity) hρ₂0 hρ₂ hX2 n)
  have hcen : MemLp (fun ω => Real.exp (α * X n ω) - c) 2 μ :=
    (memLp_two_iff_integrable_sq (hem.sub_const _).aestronglyMeasurable).2 <|
      ((he2.1.sub (he1.1.const_mul (2 * c))).add (integrable_const (c ^ 2))).congr
        (ae_of_all _ fun ω => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hind : IndepFun (fun ω => Real.exp (α * Q n ω) ^ 2)
      (fun ω => (Real.exp (α * X n ω) - c) ^ 2) μ :=
    (hQ.indepFun (hQ.measurable_Q n)).comp ((measurable_id.const_mul α).exp.pow_const 2)
      (((measurable_id.const_mul α).exp.sub_const c).pow_const 2)
  have hform : ∀ ω, queueDiff μ α Q X n ω ^ 2
      = Real.exp (α * Q n ω) ^ 2 * (Real.exp (α * X n ω) - c) ^ 2 := fun ω => by
    simp only [queueDiff, ← hc, mul_pow]
  have hint : Integrable (fun ω => queueDiff μ α Q X n ω ^ 2) μ :=
    (hind.integrable_mul hVsq.1 hcen.integrable_sq).congr
      (ae_of_all _ fun ω => by simp only [Pi.mul_apply, hform])
  refine ⟨(memLp_two_iff_integrable_sq ((((hQ.measurable_Q' n).const_mul α).exp.mul
    (hem.sub_const _)).aestronglyMeasurable)).2 hint, ?_⟩
  have hvar : ∫ ω, (Real.exp (α * X n ω) - c) ^ 2 ∂μ ≤ ρ₂ := by
    rw [hc, ← variance_eq_integral hem.aemeasurable]
    exact (variance_le_expectation_sq hem.aestronglyMeasurable).trans he2.2
  simp only [hform]
  rw [hind.integral_fun_mul_eq_mul_integral hVsq.1.aestronglyMeasurable
    hcen.integrable_sq.aestronglyMeasurable, div_eq_mul_one_div, mul_comm ρ₂]
  exact mul_le_mul hVsq.2 hvar (integral_nonneg fun ω => sq_nonneg _) (one_div_pos.2 hpos).le

/-- **The differences are orthogonal** (`QueueDrift.integral_queueDiff_mul_eq_zero`): for
`i < j`, `queueDiff μ α Q X i * exp (α Q j)` is known at step `j`, while the centred
`exp (α X j)` is independent of it and has mean zero. -/
theorem QueueDrift.integral_queueDiff_mul_eq_zero (hQ : QueueDrift μ 𝓕 Q X) {α : ℝ}
    (hint : ∀ n, Integrable (fun ω => Real.exp (α * X n ω)) μ) {i j : ℕ} (hij : i < j) :
    ∫ ω, queueDiff μ α Q X i ω * queueDiff μ α Q X j ω ∂μ = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ x, Real.exp (α * X j x) ∂μ := ⟨_, rfl⟩
  have hF : Measurable[𝓕 j] fun ω => queueDiff μ α Q X i ω * Real.exp (α * Q j ω) :=
    ((((hQ.measurable_Q_le hij.le).const_mul α).exp).mul
      ((((hQ.measurable_X_lt hij).const_mul α).exp).sub_const _)).mul
      (((hQ.measurable_Q j).const_mul α).exp)
  have hind : IndepFun (fun ω => queueDiff μ α Q X i ω * Real.exp (α * Q j ω))
      (fun ω => Real.exp (α * X j ω) - c) μ :=
    (hQ.indepFun hF).comp measurable_id ((measurable_id.const_mul α).exp.sub_const c)
  have h0 : ∫ ω, (Real.exp (α * X j ω) - c) ∂μ = 0 := by
    rw [integral_sub (hint j) (integrable_const _), integral_const, probReal_univ, one_smul, hc,
      sub_self]
  calc ∫ ω, queueDiff μ α Q X i ω * queueDiff μ α Q X j ω ∂μ
      = ∫ ω, (queueDiff μ α Q X i ω * Real.exp (α * Q j ω)) * (Real.exp (α * X j ω) - c) ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω => by
          simp only [queueDiff, ← hc]
          ring)
    _ = (∫ ω, queueDiff μ α Q X i ω * Real.exp (α * Q j ω) ∂μ)
          * ∫ ω, (Real.exp (α * X j ω) - c) ∂μ :=
        hind.integral_fun_mul_eq_mul_integral (hF.mono (hQ.le j) le_rfl).aestronglyMeasurable
          ((((hQ.measurable_X' j).const_mul α).exp).sub_const c).aestronglyMeasurable
    _ = 0 := by rw [h0, mul_zero]

/-- **Long-run exponential moment of a queue** (`ae_limsup_avg_exp_queue_le`): for a queue `Q`
with `Q (n + 1) ≤ max 0 (Q n + X n)`, increments `X n` independent of the past
(`QueueDrift`), `∫ exp (α X n) ≤ ρ < 1` and `∫ exp (2 α X n) ≤ ρ₂ < 1`, almost surely
`limsup_N (1 / N) ∑_{n<N} exp (α Q n) ≤ 1 / (1 - ρ)`.

With `V n = exp (α Q n)` and the differences `D n = queueDiff μ α Q X n`, one step gives
`V (n + 1) ≤ 1 + ρ V n + D n`, hence `(1 - ρ) ∑_{n<N} V n ≤ N + 1 + ∑_{n<N} D n`
(`sum_le_of_step`). The `D n` are orthogonal with `∫ D n ^ 2 ≤ ρ₂ / (1 - ρ₂)`
(`QueueDrift.memLp_queueDiff`), so their averages over the first `m²` terms tend to zero
(`ae_tendsto_zero_avg_of_orthog_L2`), and `limsup_avg_le_of_sq_subseq` extends the bound from
the squares to all `N`. -/
theorem ae_limsup_avg_exp_queue_le (hQ : QueueDrift μ 𝓕 Q X) {α ρ ρ₂ : ℝ} (hα : 0 < α)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ < 1)
    (hX1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X n ω)) ∂μ ≤ ENNReal.ofReal ρ)
    (hX2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * α * X n ω)) ∂μ ≤ ENNReal.ofReal ρ₂) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ => (∑ n ∈ range N, ENNReal.ofReal (Real.exp (α * Q n ω)))
      / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (1 / (1 - ρ)) := by
  have he1 := fun n => integrable_and_integral_le_of_lintegral
    ((hQ.measurable_X' n).const_mul α).exp (fun ω => (Real.exp_pos _).le) hρ0 (hX1 n)
  have hD := hQ.memLp_queueDiff hα hρ0 hρ₂0 hρ₂ hX1 hX2
  have horth : ∀ i j, i ≠ j → ∫ ω, queueDiff μ α Q X i ω * queueDiff μ α Q X j ω ∂μ = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hQ.integral_queueDiff_mul_eq_zero (fun n => (he1 n).1) h
    · exact (integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)).trans
        (hQ.integral_queueDiff_mul_eq_zero (fun n => (he1 n).1) h)
  filter_upwards [ae_tendsto_zero_avg_of_orthog_L2 (fun n => (hD n).1) (fun n => (hD n).2)
    horth] with ω hω
  set D := queueDiff μ α Q X with hD_def
  have hstep : ∀ n, Real.exp (α * Q (n + 1) ω) ≤ 1 + ρ * Real.exp (α * Q n ω) + D n ω :=
    fun n => by
      have h2 := mul_le_mul_of_nonneg_right (he1 n).2 (Real.exp_pos (α * Q n ω)).le
      calc Real.exp (α * Q (n + 1) ω)
          ≤ 1 + Real.exp (α * Q n ω) * Real.exp (α * X n ω) := hQ.exp_step_le hα.le n ω
        _ = 1 + (∫ x, Real.exp (α * X n x) ∂μ) * Real.exp (α * Q n ω) + D n ω := by
            simp only [hD_def, queueDiff]
            ring
        _ ≤ 1 + ρ * Real.exp (α * Q n ω) + D n ω := by linarith only [h2]
  have htel : ∀ N : ℕ, (1 - ρ) * ∑ n ∈ range N, Real.exp (α * Q n ω)
      ≤ N + 1 + ∑ n ∈ range N, D n ω :=
    sum_le_of_step (V := fun n => Real.exp (α * Q n ω)) (D := fun n => D n ω)
      (by simp only [hQ.zero, mul_zero, Real.exp_zero]) (fun n => (Real.exp_pos _).le) hstep
  have hinv : Tendsto (fun m : ℕ => 1 / ((m * m : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun m => Nat.le_mul_self m) tendsto_id)
  have hb := (tendsto_const_nhds (x := 1 / (1 - ρ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.add hω))
  simp only [add_zero, mul_one] at hb
  refine limsup_avg_le_of_sq_subseq _ (limsup_sq_avg_le_of_tendsto
    (fun n => (Real.exp_pos _).le) hb fun m hm => ?_)
  have hM : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hm
  have hMne : ((m * m : ℕ) : ℝ) ≠ 0 := hM.ne'
  have hρne : 1 - ρ ≠ 0 := by linarith only [hρ]
  have h1 : ∑ n ∈ range (m * m), Real.exp (α * Q n ω)
      ≤ (((m * m : ℕ) : ℝ) + 1 + ∑ n ∈ range (m * m), D n ω) / (1 - ρ) := by
    rw [le_div_iff₀ (by linarith only [hρ])]
    linarith only [htel (m * m)]
  calc 1 / ((m * m : ℕ) : ℝ) * ∑ n ∈ range (m * m), Real.exp (α * Q n ω)
      ≤ 1 / ((m * m : ℕ) : ℝ)
          * ((((m * m : ℕ) : ℝ) + 1 + ∑ n ∈ range (m * m), D n ω) / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / (1 - ρ) * (1 + (1 / ((m * m : ℕ) : ℝ)
          + 1 / ((m * m : ℕ) : ℝ) * ∑ n ∈ range (m * m), D n ω)) := by
        field_simp
        ring

/-- **Long-run exponential moment of a Lindley queue** (`ae_limsup_avg_exp_queue_le_of_iIndepFun`):
the queue `Q 0 = 0`, `Q (n + 1) = max 0 (Q n + X n)` driven by independent measurable increments
with `∫ exp (α X n) ≤ ρ < 1` and `∫ exp (2 α X n) ≤ ρ₂ < 1` has, almost surely,
`limsup_N (1 / N) ∑_{n<N} exp (α Q n) ≤ 1 / (1 - ρ)`. The past at step `n` is the σ-algebra of
`X 0, …, X (n - 1)`. -/
theorem ae_limsup_avg_exp_queue_le_of_iIndepFun (hXm : ∀ n, Measurable (X n))
    (hXind : iIndepFun X μ) (hQ0 : ∀ ω, Q 0 ω = 0)
    (hQ : ∀ n ω, Q (n + 1) ω = max 0 (Q n ω + X n ω)) {α ρ ρ₂ : ℝ} (hα : 0 < α)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ < 1)
    (hX1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X n ω)) ∂μ ≤ ENNReal.ofReal ρ)
    (hX2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * α * X n ω)) ∂μ ≤ ENNReal.ofReal ρ₂) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ => (∑ n ∈ range N, ENNReal.ofReal (Real.exp (α * Q n ω)))
      / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (1 / (1 - ρ)) := by
  let m : ℕ → MeasurableSpace Ω := fun k => MeasurableSpace.comap (X k) inferInstance
  let 𝓕 : ℕ → MeasurableSpace Ω := fun n => ⨆ k ∈ Set.Iio n, m k
  have hmX : ∀ n, Measurable[𝓕 (n + 1)] (X n) := fun n =>
    Measurable.of_comap_le (le_iSup₂_of_le (f := fun k (_ : k ∈ Set.Iio (n + 1)) => m k) n
      (Set.mem_Iio.2 n.lt_succ_self) le_rfl)
  have hmono : Monotone 𝓕 := fun a b hab =>
    biSup_mono fun k hk => Set.mem_Iio.2 (lt_of_lt_of_le (Set.mem_Iio.1 hk) hab)
  have hmQ : ∀ n, Measurable[𝓕 n] (Q n) := by
    intro n
    induction n with
    | zero =>
      have h0 : Q 0 = fun _ => 0 := funext hQ0
      rw [h0]
      exact measurable_const
    | succ n ih =>
      have h1 : Q (n + 1) = fun ω => max 0 (Q n ω + X n ω) := funext (hQ n)
      rw [h1]
      exact measurable_const.max ((ih.mono (hmono n.le_succ) le_rfl).add (hmX n))
  refine ae_limsup_avg_exp_queue_le ⟨hmono, fun n => iSup₂_le fun k _ => (hXm k).comap_le, hmQ,
    hmX, fun n => ?_, hQ0, fun n ω => ?_, fun n ω => (hQ n ω).le⟩ hα hρ0 hρ hρ₂0 hρ₂ hX1 hX2
  · have h := indep_iSup_of_disjoint (m := m) (S := Set.Iio n) (T := {n})
      (fun k => (hXm k).comap_le)
      ((iIndepFun_iff_iIndep (fun _ => inferInstance) X μ).1 hXind)
      (Set.disjoint_singleton_right.2 (lt_irrefl n))
    rwa [_root_.iSup_singleton] at h
  · cases n with
    | zero => rw [hQ0]
    | succ n => rw [hQ n ω]; exact le_max_left _ _

end Queue

/-! ## Strong law for spaced independence -/

section Spaced

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At most `N / L + 1` of the first `N` naturals have residue `r` modulo `L`. -/
theorem card_filter_mod_le (N L r : ℕ) :
    #{n ∈ range N | n % L = r} ≤ N / L + 1 := by
  calc #{n ∈ range N | n % L = r} ≤ #(range (N / L + 1)) := by
        refine card_le_card_of_injOn (· / L) (fun n hn => ?_) (fun a ha b hb hab => ?_)
        · have hn' := mem_range.1 (mem_filter.1 hn).1
          exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hn'.le))
        · have ha' := (mem_filter.1 ha).2
          have hb' := (mem_filter.1 hb).2
          simp only at hab
          rw [← Nat.div_add_mod a L, ← Nat.div_add_mod b L, hab, ha', hb']
    _ = N / L + 1 := card_range _

/-- **Strong law for spaced independence** (`ae_limsup_avg_le_of_spaced_L2`): for nonnegative
square-integrable `Y n` with `∫ Y n ^ 2 ≤ M₂`, independent whenever `i ≠ j` and `i ≡ j (mod L)`,
and with means `∫ Y n ≤ μr (n % L)`, almost surely the long-run average of `Y` has limit
superior at most `(1 / L) ∑_{r<L} μr r`. The centred terms are orthogonal within residue classes,
so the second moment of their sum is at most `L M₂ N` (`integral_sq_sum_le_of_orthog_mod`). -/
theorem ae_limsup_avg_le_of_spaced_L2 {Y : ℕ → Ω → ℝ} (hY : ∀ n, MemLp (Y n) 2 μ)
    (hY0 : ∀ n ω, 0 ≤ Y n ω) {L : ℕ} (hL : 0 < L)
    (hind : ∀ i j, i ≠ j → i % L = j % L → IndepFun (Y i) (Y j) μ)
    {M₂ : ℝ} (hM₂ : ∀ n, ∫ ω, Y n ω ^ 2 ∂μ ≤ M₂)
    {μr : ℕ → ℝ} (hμ0 : ∀ r, 0 ≤ μr r) (hmean : ∀ n, ∫ ω, Y n ω ∂μ ≤ μr (n % L)) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ => (∑ n ∈ range N, ENNReal.ofReal (Y n ω)) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal ((1 / (L : ℝ)) * ∑ r ∈ range L, μr r) := by
  set D : ℕ → Ω → ℝ := fun n ω => Y n ω - ∫ x, Y n x ∂μ with hD_def
  have hDL2 : ∀ n, MemLp (D n) 2 μ := fun n => (hY n).sub (memLp_const _)
  have hD2 : ∀ n, ∫ ω, D n ω ^ 2 ∂μ ≤ M₂ := fun n => by
    simp only [hD_def]
    rw [← variance_eq_integral (hY n).aemeasurable]
    exact (variance_le_expectation_sq (hY n).aestronglyMeasurable).trans (hM₂ n)
  have hmean0 : ∀ n, ∫ ω, D n ω ∂μ = 0 := fun n => by
    simp only [hD_def]
    rw [integral_sub ((hY n).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have horth : ∀ i j, i ≠ j → i % L = j % L → ∫ ω, D i ω * D j ω ∂μ = 0 := by
    intro i j hij hmod
    have hind' : IndepFun (D i) (D j) μ :=
      (hind i j hij hmod).comp (measurable_id.sub_const _) (measurable_id.sub_const _)
    rw [hind'.integral_fun_mul_eq_mul_integral (hDL2 i).aestronglyMeasurable
      (hDL2 j).aestronglyMeasurable, hmean0 i, zero_mul]
  have hlim := ae_tendsto_zero_avg_of_integral_sq_le hDL2
    (integral_sq_sum_le_of_orthog_mod hDL2 hL hD2 horth)
  set T := ∑ r ∈ range L, μr r with hT
  have hT0 : 0 ≤ T := sum_nonneg fun r _ => hμ0 r
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  -- the means: `∑_{n<M} c n ≤ (M / L + 1) T`
  have hmeans : ∀ M : ℕ, ∑ n ∈ range M, ∫ ω, Y n ω ∂μ ≤ ((M : ℝ) / L + 1) * T := by
    intro M
    have hmaps : ∀ n ∈ range M, n % L ∈ range L := fun n _ => mem_range.2 (Nat.mod_lt n hL)
    calc ∑ n ∈ range M, ∫ ω, Y n ω ∂μ ≤ ∑ n ∈ range M, μr (n % L) :=
          sum_le_sum fun n _ => hmean n
      _ = ∑ r ∈ range L, ∑ n ∈ range M with n % L = r, μr r := by
          rw [← sum_fiberwise_of_maps_to hmaps]
          refine sum_congr rfl fun r _ => sum_congr rfl fun n hn => ?_
          rw [(mem_filter.1 hn).2]
      _ ≤ ∑ r ∈ range L, ((M : ℝ) / L + 1) * μr r := by
          refine sum_le_sum fun r _ => ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hμ0 r)
          calc (#{n ∈ range M | n % L = r} : ℝ) ≤ ((M / L + 1 : ℕ) : ℝ) := by
                exact_mod_cast card_filter_mod_le M L r
            _ ≤ (M : ℝ) / L + 1 := by push_cast; gcongr; exact Nat.cast_div_le
      _ = ((M : ℝ) / L + 1) * T := by rw [← mul_sum]
  filter_upwards [hlim] with ω hω
  have hinv : Tendsto (fun m : ℕ => 1 / ((m * m : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun m => Nat.le_mul_self m) tendsto_id)
  have hb := (hω.add (tendsto_const_nhds (x := 1 / (L : ℝ) * T))).add (hinv.mul_const T)
  simp only [zero_add, zero_mul, add_zero] at hb
  refine limsup_avg_le_of_sq_subseq _ (limsup_sq_avg_le_of_tendsto (fun n => hY0 n ω) hb
    fun m hm => ?_)
  have hM : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hm
  have hMne : ((m * m : ℕ) : ℝ) ≠ 0 := hM.ne'
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  have hsplit : ∑ n ∈ range (m * m), Y n ω
      = ∑ n ∈ range (m * m), D n ω + ∑ n ∈ range (m * m), ∫ x, Y n x ∂μ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => by simp only [hD_def]; ring
  rw [hsplit, mul_add]
  have h2 := mul_le_mul_of_nonneg_left (hmeans (m * m))
    (by positivity : (0 : ℝ) ≤ 1 / ((m * m : ℕ) : ℝ))
  calc 1 / ((m * m : ℕ) : ℝ) * ∑ n ∈ range (m * m), D n ω
        + 1 / ((m * m : ℕ) : ℝ) * ∑ n ∈ range (m * m), ∫ x, Y n x ∂μ
      ≤ 1 / ((m * m : ℕ) : ℝ) * ∑ n ∈ range (m * m), D n ω
        + 1 / ((m * m : ℕ) : ℝ) * ((((m * m : ℕ) : ℝ) / L + 1) * T) := by linarith only [h2]
    _ = 1 / ((m * m : ℕ) : ℝ) * ∑ n ∈ range (m * m), D n ω + 1 / (L : ℝ) * T
          + 1 / ((m * m : ℕ) : ℝ) * T := by
        field_simp
        ring

/-- **Strong law for `L`-dependent terms** (`ae_limsup_avg_le_of_spaced_indep_L2`): for
nonnegative square-integrable `Y n` with `∫ Y n ^ 2 ≤ M₂` and `∫ Y n ≤ μ₁`, where `Y a` and
`Y b` are independent whenever `a + L < b`, almost surely the long-run average of `Y` has limit
superior at most `μ₁`. Terms with equal residues modulo `L + 1` are at distance more than `L`. -/
theorem ae_limsup_avg_le_of_spaced_indep_L2 {Y : ℕ → Ω → ℝ} (hY : ∀ n, MemLp (Y n) 2 μ)
    (hY0 : ∀ n ω, 0 ≤ Y n ω) (L : ℕ) (hind : ∀ a b, a + L < b → IndepFun (Y a) (Y b) μ)
    {M₂ μ₁ : ℝ} (hM₂ : ∀ n, ∫ ω, Y n ω ^ 2 ∂μ ≤ M₂) (hμ₁ : 0 ≤ μ₁)
    (hmean : ∀ n, ∫ ω, Y n ω ∂μ ≤ μ₁) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ => (∑ n ∈ range N, ENNReal.ofReal (Y n ω)) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal μ₁ := by
  have hfar : ∀ i j, i < j → i % (L + 1) = j % (L + 1) → i + L < j := by
    intro i j hij hmod
    have hdvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have h := ae_limsup_avg_le_of_spaced_L2 hY hY0 (by omega : 0 < L + 1) (fun i j hij hmod => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hind i j (hfar i j h hmod)
      · exact (hind j i (hfar j i h hmod.symm)).symm)
    hM₂ (μr := fun _ => μ₁) (fun _ => hμ₁) hmean
  have hval : 1 / ((L + 1 : ℕ) : ℝ) * ∑ _r ∈ range (L + 1), μ₁ = μ₁ := by
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
  simpa only [hval] using h

end Spaced

/-! ## Long-run rates -/

section Rates

open Unisono.Spec.StreamingWorld

variable {H : Type} {R : ℕ}

/-- **Change of index for long-run averages** (`limsup_sum_index_le`): if the costs `Y n` have
long-run average at most `C < ∞`, and `K N → ∞` with `K N ≤ a N + b`, then the sum of the first
`K N` costs per unit of `N` has limit superior at most `a C`. -/
theorem limsup_sum_index_le {Y : ℕ → ℝ≥0∞} {K : ℕ → ℕ} (hKt : Tendsto K atTop atTop)
    {a b : ℝ} (hK : ∀ N, (K N : ℝ) ≤ a * N + b) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hY : limsup (fun N : ℕ => (∑ n ∈ range N, Y n) / (N : ℝ≥0∞)) atTop ≤ C) :
    limsup (fun N : ℕ => (∑ n ∈ range (K N), Y n) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal a * C := by
  have h1 : limsup (fun N : ℕ => (∑ n ∈ range (K N), Y n) / (K N : ℝ≥0∞)) atTop ≤ C :=
    le_trans (hKt.limsup_comp_le_limsup (u := fun M : ℕ => (∑ n ∈ range M, Y n) / (M : ℝ≥0∞)))
      hY
  have hab : Tendsto (fun N : ℕ => ENNReal.ofReal (a + b / N)) atTop (𝓝 (ENNReal.ofReal a)) := by
    have h : Tendsto (fun N : ℕ => a + b / (N : ℝ)) atTop (𝓝 a) := by
      simpa only [add_zero] using tendsto_const_nhds (x := a) |>.add
        ((tendsto_const_nhds (x := b)).div_atTop tendsto_natCast_atTop_atTop)
    exact (ENNReal.continuous_ofReal.tendsto a).comp h
  have h2 : limsup (fun N : ℕ => (K N : ℝ≥0∞) / N) atTop ≤ ENNReal.ofReal a := by
    rw [← hab.limsup_eq]
    refine limsup_le_limsup (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [← ENNReal.ofReal_natCast (K N), ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_div_of_pos hN']
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
    linarith only [hK N]
  calc limsup (fun N : ℕ => (∑ n ∈ range (K N), Y n) / (N : ℝ≥0∞)) atTop
      ≤ limsup ((fun N : ℕ => (∑ n ∈ range (K N), Y n) / (K N : ℝ≥0∞))
          * fun N : ℕ => (K N : ℝ≥0∞) / N) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
        rcases Nat.eq_zero_or_pos (K N) with h0 | hpos
        · simp only [h0, range_zero, sum_empty, ENNReal.zero_div, zero_le]
        · exact (ennreal_div_mul_div_cancel (by exact_mod_cast hpos.ne')
            (ENNReal.natCast_ne_top _)).ge
    _ ≤ limsup (fun N : ℕ => (∑ n ∈ range (K N), Y n) / (K N : ℝ≥0∞)) atTop
          * limsup (fun N : ℕ => (K N : ℝ≥0∞) / N) atTop :=
        ENNReal.limsup_mul_le' (Or.inr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2))
          (Or.inl (ne_top_of_le_ne_top hC h1))
    _ ≤ C * ENNReal.ofReal a := mul_le_mul' h1 h2
    _ = ENNReal.ofReal a * C := mul_comm _ _

/-- **Long-run rate from almost sure average bounds** (`hasHybridRate_of_ae_limsup_le`): if the
accrued process up to second `N` is at most the sum of the first `K N` costs `Y n`, where
`K N → ∞` and `K N ≤ a N + b`, and almost surely the long-run average of the costs is at most
`C < ∞`, then `X` has long-run rate at most `a C`. -/
theorem hasHybridRate_of_ae_limsup_le [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Draw H R}
    {X : Ω → ℕ → ℝ≥0∞} {Y : ℕ → Ω → ℝ≥0∞} (hYm : ∀ n, AEMeasurable (Y n) P)
    {K : ℕ → ℕ} (hKt : Tendsto K atTop atTop) {a b : ℝ} (hK : ∀ N, (K N : ℝ) ≤ a * N + b)
    (hX : ∀ᵐ ω ∂P, ∀ N, X ω N ≤ ∑ n ∈ range (K N), Y n ω) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hY : ∀ᵐ ω ∂P, limsup (fun N : ℕ => (∑ n ∈ range N, Y n ω) / (N : ℝ≥0∞)) atTop ≤ C) :
    HasHybridRate m P D X (ENNReal.ofReal a * C) := by
  refine HasHybridRate.of_discrete ({()} : Finset Unit)
    (fun _ ω N => ∑ n ∈ range (K N), Y n ω)
    (fun _ _ N => aemeasurable_fun_sum _ fun n _ => hYm n) ?_ ?_
  · filter_upwards [hX] with ω hω
    exact ⟨0, ENNReal.zero_ne_top, fun N => by simpa only [sum_singleton, add_zero] using hω N⟩
  · simp only [sum_singleton]
    calc ∫⁻ ω, limsup (fun N : ℕ => (∑ n ∈ range (K N), Y n ω) / (N : ℝ≥0∞)) atTop ∂P
        ≤ ∫⁻ _, ENNReal.ofReal a * C ∂P := lintegral_mono_ae (by
          filter_upwards [hY] with ω hω
          exact limsup_sum_index_le hKt hK hC hω)
      _ = ENNReal.ofReal a * C := by rw [lintegral_const, measure_univ, mul_one]

/-- **Polynomial costs below an exponential** (`quad_le_exp_tail`): for `α > 0`, `a, b ≥ 0` and
`0 ≤ q₀ ≤ q`, with `β = α / 2`,
`a q + b q² ≤ (a / (e β) + 4 b / (e² β²)) exp (-β q₀) exp (α q)`. It uses `x e ≤ exp x` at
`x = β q` and at `x = β q / 2`, and `exp (β q) ≤ exp (-β q₀) exp (α q)` for `q ≥ q₀`. -/
theorem quad_le_exp_tail {α a b q₀ q : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hq₀ : q₀ ≤ q) :
    a * q + b * q ^ 2 ≤ (a / (Real.exp 1 * (α / 2)) + 4 * b / (Real.exp 1 ^ 2 * (α / 2) ^ 2))
      * Real.exp (-(α / 2) * q₀) * Real.exp (α * q) := by
  have hβ : 0 < α / 2 := by positivity
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have key : ∀ x : ℝ, x * Real.exp 1 ≤ Real.exp x := fun x => by
    have h1 := Real.add_one_le_exp (x - 1)
    have h2 : Real.exp x = Real.exp (x - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith only [h1]) he.le
  have hq1 : q ≤ Real.exp (α / 2 * q) / (Real.exp 1 * (α / 2)) := by
    rw [le_div_iff₀ (by positivity)]
    calc q * (Real.exp 1 * (α / 2)) = α / 2 * q * Real.exp 1 := by ring
      _ ≤ Real.exp (α / 2 * q) := key _
  have hq2 : q ^ 2 ≤ 4 * Real.exp (α / 2 * q) / (Real.exp 1 ^ 2 * (α / 2) ^ 2) := by
    have h := key (α / 2 * q / 2)
    have hsq : Real.exp (α / 2 * q / 2) ^ 2 = Real.exp (α / 2 * q) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h0 : 0 ≤ α / 2 * q / 2 * Real.exp 1 := by positivity
    have h3 := pow_le_pow_left₀ h0 h 2
    rw [hsq] at h3
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h3]
  have htail : Real.exp (α / 2 * q) ≤ Real.exp (-(α / 2) * q₀) * Real.exp (α * q) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith only [hβ, hq₀])
  calc a * q + b * q ^ 2
      ≤ a * (Real.exp (α / 2 * q) / (Real.exp 1 * (α / 2)))
        + b * (4 * Real.exp (α / 2 * q) / (Real.exp 1 ^ 2 * (α / 2) ^ 2)) := by gcongr
    _ = (a / (Real.exp 1 * (α / 2)) + 4 * b / (Real.exp 1 ^ 2 * (α / 2) ^ 2))
          * Real.exp (α / 2 * q) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq (by ring)

/-- Almost surely, costs with `ofReal (Y n) ≤ ofReal k * Z n` have long-run average at most
`ofReal k * Cq` when `Z` has long-run average at most `Cq`. -/
theorem ae_limsup_avg_le_of_le_exp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℝ≥0∞} {k : ℝ}
    (hY : ∀ n ω, ENNReal.ofReal (Y n ω) ≤ ENNReal.ofReal k * Z n ω) {Cq : ℝ≥0∞}
    (hZ : ∀ᵐ ω ∂P, limsup (fun N : ℕ => (∑ n ∈ range N, Z n ω) / (N : ℝ≥0∞)) atTop ≤ Cq) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ => (∑ n ∈ range N, ENNReal.ofReal (Y n ω)) / (N : ℝ≥0∞))
      atTop ≤ ENNReal.ofReal k * Cq := by
  filter_upwards [hZ] with ω hω
  calc limsup (fun N : ℕ => (∑ n ∈ range N, ENNReal.ofReal (Y n ω)) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => ENNReal.ofReal k * ((∑ n ∈ range N, Z n ω) / (N : ℝ≥0∞)))
          atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
        rw [← mul_div_assoc, mul_sum]
        exact ENNReal.div_le_div_right (sum_le_sum fun n _ => hY n ω) _
    _ = ENNReal.ofReal k * limsup (fun N : ℕ => (∑ n ∈ range N, Z n ω) / (N : ℝ≥0∞)) atTop :=
        ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal k * Cq := by gcongr

/-- **Rate of tail costs of a queue** (`hasHybridRate_queue_quad_tail`): costs
`0 ≤ Y n ≤ a Q n + b (Q n)²`, charged only when `Q n ≥ q₀`, of a queue whose `exp (α Q n)` has
long-run average at most `Cq` almost surely (as given by `ae_limsup_avg_exp_queue_le`), accrued
over `K N ≤ a₀ N + b₀` terms by second `N`, have long-run rate at most
`a₀ (a / (e β) + 4 b / (e² β²)) exp (-β q₀) Cq` with `β = α / 2`. -/
theorem hasHybridRate_queue_quad_tail [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Draw H R}
    {X : Ω → ℕ → ℝ≥0∞} {Y Q : ℕ → Ω → ℝ} (hYm : ∀ n, AEMeasurable (Y n) P)
    {K : ℕ → ℕ} (hKt : Tendsto K atTop atTop) {a₀ b₀ : ℝ} (hK : ∀ N, (K N : ℝ) ≤ a₀ * N + b₀)
    (hX : ∀ᵐ ω ∂P, ∀ N, X ω N ≤ ∑ n ∈ range (K N), ENNReal.ofReal (Y n ω))
    {α a b q₀ : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hQ0 : ∀ n ω, 0 ≤ Q n ω)
    (hY : ∀ n ω, Y n ω ≤ if q₀ ≤ Q n ω then a * Q n ω + b * Q n ω ^ 2 else 0) {Cq : ℝ}
    (hCq : ∀ᵐ ω ∂P, limsup (fun N : ℕ => (∑ n ∈ range N, ENNReal.ofReal (Real.exp (α * Q n ω)))
      / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal Cq) :
    HasHybridRate m P D X (ENNReal.ofReal a₀ * (ENNReal.ofReal
      ((a / (Real.exp 1 * (α / 2)) + 4 * b / (Real.exp 1 ^ 2 * (α / 2) ^ 2))
        * Real.exp (-(α / 2) * q₀)) * ENNReal.ofReal Cq)) := by
  set k := (a / (Real.exp 1 * (α / 2)) + 4 * b / (Real.exp 1 ^ 2 * (α / 2) ^ 2))
    * Real.exp (-(α / 2) * q₀) with hk_def
  have hk : 0 ≤ k := by rw [hk_def]; positivity
  have hpt : ∀ n ω, ENNReal.ofReal (Y n ω)
      ≤ ENNReal.ofReal k * ENNReal.ofReal (Real.exp (α * Q n ω)) := fun n ω => by
    rw [← ENNReal.ofReal_mul hk]
    refine ENNReal.ofReal_le_ofReal ((hY n ω).trans ?_)
    split_ifs with h
    · exact quad_le_exp_tail hα ha hb (hQ0 n ω) h
    · exact mul_nonneg hk (Real.exp_pos _).le
  exact hasHybridRate_of_ae_limsup_le (fun n => ENNReal.measurable_ofReal.comp_aemeasurable
    (hYm n)) hKt hK hX (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ae_limsup_avg_le_of_le_exp hpt hCq)

/-- **Rate of tail costs of a sum of queues** (`hasHybridRate_sum_queues_quad_tail`): costs
`0 ≤ Y n ≤ a S n + b (S n)²` of the sum `S n = ∑_j Q j n` of `J` nonnegative queues, charged
only when `S n ≥ q₀`, where each `exp (α Q j n)` has long-run average at most `Cq j` almost
surely, accrued over `K N ≤ a₀ N + b₀` terms by second `N`, have long-run rate at most
`a₀ (a J / (e β) + 4 b J² / (e² β²)) exp (-β q₀ / J) ∑_j Cq j` with `β = α / 2`. The queues may
depend on each other: when `S n ≥ q₀`, some queue has `S n ≤ J Q j n`, so the cost is at most
`(a J) Q j n + (b J²) (Q j n)²` with `Q j n ≥ q₀ / J`, and `exp (α Q j n) ≤ ∑_i exp (α Q i n)`. -/
theorem hasHybridRate_sum_queues_quad_tail [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Draw H R}
    {X : Ω → ℕ → ℝ≥0∞} {Y : ℕ → Ω → ℝ} {ι : Type} [Fintype ι] [Nonempty ι]
    {Q : ι → ℕ → Ω → ℝ} (hYm : ∀ n, AEMeasurable (Y n) P)
    {K : ℕ → ℕ} (hKt : Tendsto K atTop atTop) {a₀ b₀ : ℝ} (hK : ∀ N, (K N : ℝ) ≤ a₀ * N + b₀)
    (hX : ∀ᵐ ω ∂P, ∀ N, X ω N ≤ ∑ n ∈ range (K N), ENNReal.ofReal (Y n ω))
    {α a b q₀ : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hQ0 : ∀ j n ω, 0 ≤ Q j n ω)
    (hY : ∀ n ω, Y n ω ≤ if q₀ ≤ ∑ j, Q j n ω
      then a * ∑ j, Q j n ω + b * (∑ j, Q j n ω) ^ 2 else 0) {Cq : ι → ℝ}
    (hCq : ∀ j, ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (∑ n ∈ range N, ENNReal.ofReal (Real.exp (α * Q j n ω))) / (N : ℝ≥0∞)) atTop
        ≤ ENNReal.ofReal (Cq j)) :
    HasHybridRate m P D X (ENNReal.ofReal a₀ * (ENNReal.ofReal
      ((a * Fintype.card ι / (Real.exp 1 * (α / 2))
        + 4 * (b * (Fintype.card ι : ℝ) ^ 2) / (Real.exp 1 ^ 2 * (α / 2) ^ 2))
        * Real.exp (-(α / 2) * (q₀ / Fintype.card ι))) * ∑ j, ENNReal.ofReal (Cq j))) := by
  set J : ℝ := (Fintype.card ι : ℝ) with hJ_def
  have hJ : 0 < J := by rw [hJ_def]; exact_mod_cast Fintype.card_pos
  set k := (a * J / (Real.exp 1 * (α / 2)) + 4 * (b * J ^ 2) / (Real.exp 1 ^ 2 * (α / 2) ^ 2))
    * Real.exp (-(α / 2) * (q₀ / J)) with hk_def
  have hk : 0 ≤ k := by rw [hk_def]; positivity
  have hpt : ∀ n ω, ENNReal.ofReal (Y n ω)
      ≤ ENNReal.ofReal k * ∑ j, ENNReal.ofReal (Real.exp (α * Q j n ω)) := fun n ω => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hk]
    refine ENNReal.ofReal_le_ofReal ((hY n ω).trans ?_)
    have hE : 0 ≤ ∑ i, Real.exp (α * Q i n ω) := sum_nonneg fun i _ => (Real.exp_pos _).le
    split_ifs with h
    · set S := ∑ j, Q j n ω with hS
      have hsumJ : ∑ _i : ι, S / J = S := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← hJ_def]
        field_simp
      obtain ⟨j, -, hj⟩ := exists_le_of_sum_le univ_nonempty (hsumJ.trans_le (le_of_eq hS))
      have hSj : S ≤ J * Q j n ω := by rwa [div_le_iff₀ hJ, mul_comm] at hj
      have hS0 : 0 ≤ S := sum_nonneg fun i _ => hQ0 i n ω
      have hq₀ : q₀ / J ≤ Q j n ω := by
        rw [div_le_iff₀ hJ, mul_comm]
        linarith only [h, hSj]
      calc a * S + b * S ^ 2 ≤ a * J * Q j n ω + b * J ^ 2 * Q j n ω ^ 2 := by
            have h2 : S ^ 2 ≤ (J * Q j n ω) ^ 2 := pow_le_pow_left₀ hS0 hSj 2
            nlinarith only [h2, hSj, ha, hb]
        _ ≤ k * Real.exp (α * Q j n ω) :=
            quad_le_exp_tail hα (mul_nonneg ha hJ.le) (mul_nonneg hb (sq_nonneg J))
              (hQ0 j n ω) hq₀
        _ ≤ k * ∑ i, Real.exp (α * Q i n ω) :=
            mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => Real.exp (α * Q i n ω))
              (fun i _ => (Real.exp_pos _).le) (mem_univ j)) hk
    · exact mul_nonneg hk hE
  have hsum : ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (∑ n ∈ range N, ∑ j, ENNReal.ofReal (Real.exp (α * Q j n ω))) / (N : ℝ≥0∞)) atTop
        ≤ ∑ j, ENNReal.ofReal (Cq j) := by
    filter_upwards [ae_all_iff.2 hCq] with ω hω
    calc limsup (fun N : ℕ =>
          (∑ n ∈ range N, ∑ j, ENNReal.ofReal (Real.exp (α * Q j n ω))) / (N : ℝ≥0∞)) atTop
        = limsup (fun N : ℕ => ∑ j,
            (∑ n ∈ range N, ENNReal.ofReal (Real.exp (α * Q j n ω))) / (N : ℝ≥0∞)) atTop := by
          congr 1
          funext N
          rw [sum_comm, ENNReal.sum_div]
      _ ≤ ∑ j, limsup (fun N : ℕ =>
            (∑ n ∈ range N, ENNReal.ofReal (Real.exp (α * Q j n ω))) / (N : ℝ≥0∞)) atTop :=
          limsup_sum_le_nat univ _
      _ ≤ ∑ j, ENNReal.ofReal (Cq j) := sum_le_sum fun j _ => hω j
  exact hasHybridRate_of_ae_limsup_le (fun n => ENNReal.measurable_ofReal.comp_aemeasurable
    (hYm n)) hKt hK hX (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun j _ => ENNReal.ofReal_ne_top))
    (ae_limsup_avg_le_of_le_exp hpt hsum)

end Rates

end Unisono.Solutions.Adaptive
