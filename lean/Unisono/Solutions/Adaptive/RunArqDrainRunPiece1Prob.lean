/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPiece1Calm

/-!
# Piece-1 Probabilistic Building Blocks

Provides the pure-probability episode engines used by `RunArqDrainRun`:

* **Section 1 — Exponential-Group Merging & `TwoPhaseEpisodes` Padded Sums:**
  - `pauseLaw_padded_dom_sum_le`: merges `K` independent padded compound-Poisson exponential sums
    with `0 < μ₀ ≤ μ i`, `pad i ≤ pad₀` into one `poisErlangTail (∑ c i) μ₀ pad₀ x kmax`.
  - `twoPhasePaddedTail`, `episodeProcess_padded_sum_Ioi_le`: exact `TwoPhaseEpisodes` padded
    increment sum bound preserving both exact rates `e.rate₁` and `e.rate₂`.
  - `actPotTail`, `actPotPlusPaddedTail`, `measure_actPot_add_paddedIncK_gt_le`: exact staircase
    convolution of `actPot X δ p t₀` with independent future `paddedIncK` increments.
* **Section 2 — 1D Episode `realLindley` Tail & `lastZero` Coupled Queue Tail:**
  - `cleanPast`, `card_shifted_spaced_active_of_cleanPast`: exact active-cell counting for
    past-determined clean windows with zero extra lookback padding.
  - `epLindleyTail`, `measure_ep_realLindley_tail_le`: block-grouped finite-horizon `realLindley`
    tail via `realLindley_unroll` + `activeCellDur_sum_le`.
  - `lastZero_dichotomy_with_age`, `lastZeroCoupledTail`, `measure_lastZero_coupled_tail_le`:
    age-aware `lastZero` dichotomy yielding independent bin products
    `twoPhaseLastZeroTail * epLindleyTail` plus pure-delay age bounds.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (sumLaw pauseLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Exponential-Group Merging & `TwoPhaseEpisodes` Padded Sums -/

section ExpGroupMerge

private theorem conv_Ioi_mono_p1 {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ : ∀ x : ℝ, μ₁ (Set.Ioi x) ≤ μ₂ (Set.Ioi x))
    (hν : ∀ x : ℝ, ν₁ (Set.Ioi x) ≤ ν₂ (Set.Ioi x)) (x : ℝ) :
    (μ₁ ∗ ν₁) (Set.Ioi x) ≤ (μ₂ ∗ ν₂) (Set.Ioi x) := by
  have h1 : (μ₁ ∗ ν₁) (Set.Ioi x) ≤ (μ₁ ∗ ν₂) (Set.Ioi x) := by
    rw [conv_Ioi_eq_lintegral, conv_Ioi_eq_lintegral]
    exact lintegral_mono fun a => hν (x - a)
  have h2 : (μ₁ ∗ ν₂) (Set.Ioi x) ≤ (μ₂ ∗ ν₂) (Set.Ioi x) := by
    rw [Measure.conv_comm μ₁ ν₂, Measure.conv_comm μ₂ ν₂, conv_Ioi_eq_lintegral,
      conv_Ioi_eq_lintegral]
    exact lintegral_mono fun a => hμ (x - a)
  exact h1.trans h2

private theorem expMeasure_Ioi_le_of_le {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hle : μ₀ ≤ μ₁) (u : ℝ) :
    expMeasure μ₁ (Set.Ioi u) ≤ expMeasure μ₀ (Set.Ioi u) := by
  have hμ₁ : 0 < μ₁ := lt_of_lt_of_le hμ₀ hle
  have h1 := sumLaw_expMeasure_Ioi_all hμ₁ 1 u
  have h0 := sumLaw_expMeasure_Ioi_all hμ₀ 1 u
  have hs1 : sumLaw (expMeasure μ₁) 1 = expMeasure μ₁ := by
    have := isProbabilityMeasure_expMeasure hμ₁
    simp [sumLaw]
  have hs0 : sumLaw (expMeasure μ₀) 1 = expMeasure μ₀ := by
    have := isProbabilityMeasure_expMeasure hμ₀
    simp [sumLaw]
  rw [hs1] at h1; rw [hs0] at h0; rw [h1, h0]
  apply ENNReal.ofReal_le_ofReal
  unfold erlangTail
  split_ifs with hu
  · exact le_rfl
  · push Not at hu
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact Real.exp_le_exp.2 (by nlinarith)

private theorem sumLaw_expMeasure_Ioi_le_of_le {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hle : μ₀ ≤ μ₁) :
    ∀ n (u : ℝ), sumLaw (expMeasure μ₁) n (Set.Ioi u) ≤ sumLaw (expMeasure μ₀) n (Set.Ioi u)
  | 0, _ => le_rfl
  | n + 1, u => by
    have hμ₁ : 0 < μ₁ := lt_of_lt_of_le hμ₀ hle
    have := isProbabilityMeasure_expMeasure hμ₀
    have := isProbabilityMeasure_expMeasure hμ₁
    have := isProb_sumLaw (F := expMeasure μ₀) n
    have := isProb_sumLaw (F := expMeasure μ₁) n
    exact conv_Ioi_mono_p1 (sumLaw_expMeasure_Ioi_le_of_le hμ₀ hle n)
      (expMeasure_Ioi_le_of_le hμ₀ hle) u

private def padExpM (μ pad : ℝ) : Measure ℝ :=
  expMeasure μ ∗ Measure.dirac pad

private theorem sumLaw_padExpM (μ pad : ℝ) (hμ : 0 < μ) :
    ∀ n : ℕ, sumLaw (padExpM μ pad) n = sumLaw (expMeasure μ) n ∗ Measure.dirac ((n : ℝ) * pad)
  | 0 => by simp [sumLaw]
  | n + 1 => by
    have := isProbabilityMeasure_expMeasure hμ
    have := isProb_sumLaw (F := expMeasure μ) n
    change sumLaw (padExpM μ pad) n ∗ padExpM μ pad
      = (sumLaw (expMeasure μ) n ∗ expMeasure μ) ∗ Measure.dirac (((n + 1 : ℕ) : ℝ) * pad)
    rw [sumLaw_padExpM μ pad hμ n]; unfold padExpM
    have hd : Measure.dirac ((n : ℝ) * pad) ∗ Measure.dirac pad
        = Measure.dirac (((n + 1 : ℕ) : ℝ) * pad) := by
      rw [Measure.dirac_conv_dirac]; congr 1; push_cast; ring
    calc (sumLaw (expMeasure μ) n ∗ Measure.dirac ((n : ℝ) * pad))
            ∗ (expMeasure μ ∗ Measure.dirac pad)
        = sumLaw (expMeasure μ) n
            ∗ (Measure.dirac ((n : ℝ) * pad) ∗ (expMeasure μ ∗ Measure.dirac pad)) :=
          Measure.conv_assoc _ _ _
      _ = sumLaw (expMeasure μ) n
            ∗ ((Measure.dirac ((n : ℝ) * pad) ∗ expMeasure μ) ∗ Measure.dirac pad) := by
          rw [Measure.conv_assoc]
      _ = sumLaw (expMeasure μ) n
            ∗ ((expMeasure μ ∗ Measure.dirac ((n : ℝ) * pad)) ∗ Measure.dirac pad) := by
          rw [Measure.conv_comm (Measure.dirac ((n : ℝ) * pad)) (expMeasure μ)]
      _ = sumLaw (expMeasure μ) n
            ∗ (expMeasure μ ∗ (Measure.dirac ((n : ℝ) * pad) ∗ Measure.dirac pad)) := by
          rw [Measure.conv_assoc]
      _ = (sumLaw (expMeasure μ) n ∗ expMeasure μ) ∗ Measure.dirac (((n + 1 : ℕ) : ℝ) * pad) := by
          rw [hd, ← Measure.conv_assoc]

private theorem conv_dirac_Ioi_p1 (ν : Measure ℝ) [IsProbabilityMeasure ν] (a u : ℝ) :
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

private theorem pauseLaw_padExpM_Ioi_le {c : ℝ≥0} {μ pad x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x)
    (kmax : ℕ) :
    pauseLaw c (padExpM μ pad) (Set.Ioi x)
      ≤ ENNReal.ofReal (poisErlangTail (c : ℝ) μ pad x kmax) := by
  have := isProbabilityMeasure_expMeasure hμ
  have hpe : IsProbabilityMeasure (padExpM μ pad) := by unfold padExpM; infer_instance
  have hp_prob : IsProbabilityMeasure (pauseLaw c (padExpM μ pad)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c (padExpM μ pad)⟩
  unfold poisErlangTail
  rcases le_total 1 ((∑ k ∈ Finset.Ico 1 (kmax + 1),
      (Real.exp (-(c : ℝ)) * (c : ℝ) ^ k / (k.factorial : ℝ))
        * erlangTail k μ (x - (k : ℝ) * pad))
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
  have hterm : ∀ n : ℕ, (poissonMeasure c {n} • sumLaw (padExpM μ pad) n) (Set.Ioi x)
      = ENNReal.ofReal (pw n * erlangTail n μ (x - (n : ℝ) * pad)) := fun n => by
    have := isProb_sumLaw (F := expMeasure μ) n
    rw [smul_apply, smul_eq_mul, poissonMeasure_singleton, sumLaw_padExpM μ pad hμ n,
      conv_dirac_Ioi_p1, sumLaw_expMeasure_Ioi_all hμ n, ← ENNReal.ofReal_mul (hpw_nn n)]
  simp_rw [hterm]
  rw [ennreal_tsum_split (fun n => ENNReal.ofReal (pw n * erlangTail n μ (x - (n : ℝ) * pad)))
    (kmax + 1)]
  have h0 : pw 0 * erlangTail 0 μ (x - (0 : ℕ) * pad) = 0 := by
    rw [Nat.cast_zero, zero_mul, sub_zero, erlangTail_zero_of_nonneg μ hx, mul_zero]
  have hhead : ∑ i ∈ Finset.range (kmax + 1),
        ENNReal.ofReal (pw i * erlangTail i μ (x - (i : ℝ) * pad))
      = ENNReal.ofReal (∑ k ∈ Finset.Ico 1 (kmax + 1),
          pw k * erlangTail k μ (x - (k : ℝ) * pad)) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos kmax), h0, ENNReal.ofReal_zero, zero_add]
    exact (ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (hpw_nn k) (erlangTail_nonneg hμ.le)).symm
  have htail : ∑' i : ℕ,
        ENNReal.ofReal (pw (i + (kmax + 1))
          * erlangTail (i + (kmax + 1)) μ (x - ((i + (kmax + 1) : ℕ) : ℝ) * pad))
      ≤ ENNReal.ofReal (1 - ∑ k ∈ Finset.range (kmax + 1), pw k) := by
    have hle_p : ∀ i : ℕ,
        ENNReal.ofReal (pw (i + (kmax + 1))
          * erlangTail (i + (kmax + 1)) μ (x - ((i + (kmax + 1) : ℕ) : ℝ) * pad))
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

/-- **Exponential-group merging (`pauseLaw_padded_dom_sum_le`):**
if `Y : Fin K → Ω → ℝ` are mutually independent with `Y i ~ pauseLaw (c i) (expMeasure (μ i))`,
`0 < μ₀ ≤ μ i`, and `0 ≤ pad i ≤ pad₀`, then for every `x ≥ 0` and `kmax : ℕ`:
`P {ω | x < ∑ i, if 0 < Y i ω then Y i ω + pad i else 0}`
`≤ ofReal (poisErlangTail (∑ i, c i) μ₀ pad₀ x kmax)`. -/
theorem pauseLaw_padded_dom_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {c : Fin K → ℝ≥0} {μ pad : Fin K → ℝ} {μ₀ pad₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hμ_ge : ∀ i, μ₀ ≤ μ i) (hpad₀ : 0 ≤ pad₀)
    (hpad_le : ∀ i, pad i ≤ pad₀)
    {Y : Fin K → Ω → ℝ} (hYm : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y P)
    (hYlaw : ∀ i, Measure.map (Y i) P = pauseLaw (c i) (expMeasure (μ i)))
    {x : ℝ} (hx : 0 ≤ x) (kmax : ℕ) :
    P {ω | x < ∑ i : Fin K, if 0 < Y i ω then Y i ω + pad i else 0}
      ≤ ENNReal.ofReal (poisErlangTail (∑ i : Fin K, (c i : ℝ)) μ₀ pad₀ x kmax) := by
  have := isProbabilityMeasure_expMeasure hμ₀
  have hpe_prob : IsProbabilityMeasure (padExpM μ₀ pad₀) := by unfold padExpM; infer_instance
  let fpad : Fin K → ℝ → ℝ := fun i y => if 0 < y then y + pad i else 0
  have hfpad_m : ∀ i, Measurable (fpad i) := fun i =>
    Measurable.ite measurableSet_Ioi (measurable_id.add measurable_const) measurable_const
  have h1step_dom : ∀ (i : Fin K) (u : ℝ),
      Measure.map (fpad i) (pauseLaw (c i) (expMeasure (μ i))) (Set.Ioi u)
        ≤ pauseLaw (c i) (padExpM μ₀ pad₀) (Set.Ioi u) := fun i u => by
    have hμi : 0 < μ i := lt_of_lt_of_le hμ₀ (hμ_ge i)
    have := isProbabilityMeasure_expMeasure hμi
    have : IsProbabilityMeasure (pauseLaw (c i) (expMeasure (μ i))) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ (c i) (expMeasure (μ i))⟩
    have : IsProbabilityMeasure (pauseLaw (c i) (padExpM μ₀ pad₀)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ (c i) (padExpM μ₀ pad₀)⟩
    rw [Measure.map_apply (hfpad_m i) measurableSet_Ioi]
    unfold pauseLaw
    rw [Measure.sum_apply _ ((hfpad_m i) measurableSet_Ioi), Measure.sum_apply _ measurableSet_Ioi]
    refine tsum_le_tsum fun n => ?_
    simp only [smul_apply, smul_eq_mul]
    refine mul_le_mul_right ?_ _
    have := isProb_sumLaw (F := expMeasure μ₀) n
    rw [sumLaw_padExpM μ₀ pad₀ hμ₀ n, conv_dirac_Ioi_p1]
    cases n with
    | zero =>
      simp only [sumLaw, Nat.cast_zero, zero_mul, sub_zero,
        Measure.dirac_apply' _ ((hfpad_m i) measurableSet_Ioi),
        Measure.dirac_apply' _ measurableSet_Ioi]
      by_cases hu : u < 0 <;> simp [Set.indicator, fpad, hu]
    | succ m =>
      have := isProb_sumLaw (F := expMeasure (μ i)) (m + 1)
      have hIic0 : sumLaw (expMeasure (μ i)) (m + 1) (Set.Iic 0) = 0 := by
        have h1 : sumLaw (expMeasure (μ i)) (m + 1) (Set.Ioi 0) = 1 := by
          rw [sumLaw_expMeasure_Ioi hμi (m + 1) le_rfl]; simp [erlangTail, Finset.sum_range_succ']
        rw [show Set.Iic (0 : ℝ) = (Set.Ioi 0)ᶜ from by ext z; simp,
          prob_compl_eq_one_sub measurableSet_Ioi, h1, tsub_self]
      have hae : ∀ᵐ y ∂(sumLaw (expMeasure (μ i)) (m + 1)),
          y ∈ fpad i ⁻¹' Set.Ioi u → y ∈ Set.Ioi (u - ((m + 1 : ℕ) : ℝ) * pad₀) := by
        have hpos : ∀ᵐ y ∂(sumLaw (expMeasure (μ i)) (m + 1)), 0 < y := by
          rw [ae_iff]
          have hset : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext y; simp
          rw [hset]; exact hIic0
        refine hpos.mono fun y hy0 hmem => ?_
        have h1 : u < y + pad i := by simpa [fpad, hy0] using hmem
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hpad_mul : pad i ≤ ((m + 1 : ℕ) : ℝ) * pad₀ :=
          (hpad_le i).trans (by nlinarith)
        change u - ((m + 1 : ℕ) : ℝ) * pad₀ < y; linarith
      exact (measure_mono_ae hae).trans
        (sumLaw_expMeasure_Ioi_le_of_le hμ₀ (hμ_ge i) (m + 1) _)
  let Z : Fin K → Ω → ℝ := fun i ω => fpad i (Y i ω)
  have hZm : ∀ i, Measurable (Z i) := fun i => (hfpad_m i).comp (hYm i)
  have hZind : iIndepFun Z P := hYind.comp fpad hfpad_m
  have hZdom : ∀ i u,
      Measure.map (Z i) P (Set.Ioi u) ≤ pauseLaw (c i) (padExpM μ₀ pad₀) (Set.Ioi u) :=
    fun i u => by
      have hmap : Measure.map (Z i) P = Measure.map (fpad i) (Measure.map (Y i) P) :=
        (Measure.map_map (hfpad_m i) (hYm i)).symm
      rw [hmap, hYlaw i]; exact h1step_dom i u
  have hsum_dom : ∀ (s : Finset (Fin K)) (u : ℝ),
      Measure.map (fun ω => ∑ i ∈ s, Z i ω) P (Set.Ioi u)
        ≤ pauseLaw (∑ i ∈ s, c i) (padExpM μ₀ pad₀) (Set.Ioi u) := by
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
      have hZm_s : Measurable (fun ω => ∑ i ∈ s, Z i ω) :=
        Finset.measurable_sum s fun i _ => hZm i
      have hind_as : IndepFun (Z a) (fun ω => ∑ i ∈ s, Z i ω) P := by
        have hdis : Disjoint ({a} : Finset (Fin K)) s := Finset.disjoint_singleton_left.2 ha
        have h1 := hZind.indepFun_finset {a} s hdis hZm
        let φ₁ : (({a} : Finset (Fin K)) → ℝ) → ℝ := fun v => v ⟨a, Finset.mem_singleton_self a⟩
        let φ₂ : (s → ℝ) → ℝ := fun v => ∑ i : s, v i
        have hφ₁ : Measurable φ₁ := measurable_pi_apply _
        have hφ₂ : Measurable φ₂ :=
          Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
        have hcomp := h1.comp hφ₁ hφ₂
        have heq₁ : Z a = φ₁ ∘ fun ω (i : ({a} : Finset (Fin K))) => Z i.1 ω := rfl
        have heq₂ : (fun ω => ∑ i ∈ s, Z i ω) = φ₂ ∘ fun ω (i : s) => Z i.1 ω :=
          funext fun ω => (Finset.sum_attach s (fun i => Z i ω)).symm
        rw [heq₁, heq₂]; exact hcomp
      have hmap_add : Measure.map (fun ω => ∑ i ∈ insert a s, Z i ω) P
          = Measure.map (Z a) P ∗ Measure.map (fun ω => ∑ i ∈ s, Z i ω) P := by
        have heq : (fun ω => ∑ i ∈ insert a s, Z i ω) = Z a + (fun ω => ∑ i ∈ s, Z i ω) :=
          funext fun ω => Finset.sum_insert ha
        rw [heq]; exact hind_as.map_add_eq_map_conv_map (hZm a) hZm_s
      have : IsProbabilityMeasure (Measure.map (Z a) P) :=
        ⟨by rw [Measure.map_apply (hZm a) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (Measure.map (fun ω => ∑ i ∈ s, Z i ω) P) :=
        ⟨by rw [Measure.map_apply hZm_s MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (pauseLaw (c a) (padExpM μ₀ pad₀)) :=
        ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
      have : IsProbabilityMeasure (pauseLaw (∑ i ∈ s, c i) (padExpM μ₀ pad₀)) :=
        ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
      rw [hmap_add, Finset.sum_insert ha, pauseLaw_add_eq_conv]
      exact conv_Ioi_mono_p1 (hZdom a) ih u
  have hpre : P {ω | x < ∑ i : Fin K, Z i ω}
      = Measure.map (fun ω => ∑ i : Fin K, Z i ω) P (Set.Ioi x) :=
    (Measure.map_apply (Finset.measurable_sum _ fun i _ => hZm i) measurableSet_Ioi).symm
  have htot := hsum_dom Finset.univ x
  have hcast : ((∑ i : Fin K, c i : ℝ≥0) : ℝ) = ∑ i : Fin K, (c i : ℝ) := by push_cast; rfl
  refine (hpre ▸ htot).trans ?_
  rw [← hcast]
  exact pauseLaw_padExpM_Ioi_le hμ₀ hx kmax

/-- Exact two-phase padded compound-Poisson staircase tail (`twoPhasePaddedTail`), preserving
both exact exponential rates `e.rate₁` and `e.rate₂`. -/
def twoPhasePaddedTail (e : TwoPhaseEpisodes) (W pad x : ℝ) (N_ab kmax : ℕ) : ℝ :=
  if x < 0 then 1
  else staircaseStep N_ab
    (fun z => poisErlangTail (e.weight * e.rate * W) e.rate₁ pad z kmax)
    (fun z => poisErlangTail ((1 - e.weight) * e.rate * W) e.rate₂ pad z kmax) x

theorem twoPhasePaddedTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {W pad x : ℝ}
    (hW : 0 ≤ W) (N_ab kmax : ℕ) : 0 ≤ twoPhasePaddedTail e W pad x N_ab kmax := by
  unfold twoPhasePaddedTail
  split_ifs with hx
  · exact zero_le_one
  · exact staircaseStep_nonneg (not_lt.1 hx)
      (fun _ _ => poisErlangTail_nonneg
        (mul_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg) hW) hv.rate₁_pos.le kmax)
      (fun _ _ => poisErlangTail_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) hW)
        hv.rate₂_pos.le kmax)

/-- **Exact `TwoPhaseEpisodes` padded-increment sum tail (`episodeProcess_padded_sum_Ioi_le`):**
for any `TwoPhaseEpisodes` `EpisodeProcess`, fixed anchor `t₀`, step `δ > 0`, `M` steps,
padding `pad ≥ 0`, and threshold `x`, bounds
`P {x < ∑ k < M, if 0 < ΔX_k then ΔX_k + pad else 0}` by `twoPhasePaddedTail e (M*δ) pad x`. -/
theorem episodeProcess_padded_sum_Ioi_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P) (t₀ : Time) {δ pad : ℝ}
    (hδ : 0 < δ) (hpad : 0 ≤ pad) (M : ℕ) (x : ℝ) {N_ab : ℕ} (hN : 1 ≤ N_ab) (kmax : ℕ) :
    P {ω | x < ∑ k ∈ Finset.range M,
        if 0 < X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ) then
          (X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ)) + pad
        else 0}
      ≤ ENNReal.ofReal (twoPhasePaddedTail e ((M : ℝ) * δ) pad x N_ab kmax) := by
  unfold twoPhasePaddedTail
  by_cases hx : x < 0
  · rw [ite_eq_left hx, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hx]
  have hx0 : 0 ≤ x := not_lt.1 hx
  have := isProbabilityMeasure_expMeasure hv.rate₁_pos
  have := isProbabilityMeasure_expMeasure hv.rate₂_pos
  set c₁ : ℝ≥0 := Real.toNNReal (e.weight * e.rate * δ)
  set c₂ : ℝ≥0 := Real.toNNReal ((1 - e.weight) * e.rate * δ)
  have hc₁ : (c₁ : ℝ) = e.weight * e.rate * δ :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg) hδ.le)
  have hc₂ : (c₂ : ℝ) = (1 - e.weight) * e.rate * δ :=
    Real.coe_toNNReal _
      (mul_nonneg (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) hδ.le)
  have : IsProbabilityMeasure (pauseLaw c₁ (expMeasure e.rate₁)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
  have : IsProbabilityMeasure (pauseLaw c₂ (expMeasure e.rate₂)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
  let Q₁ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M => pauseLaw c₁ (expMeasure e.rate₁)
  let Q₂ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M => pauseLaw c₂ (expMeasure e.rate₂)
  let Q : Measure ((Fin M → ℝ) × (Fin M → ℝ)) := Q₁.prod Q₂
  have hQ₁_prob : IsProbabilityMeasure Q₁ := inferInstance
  have hQ₂_prob : IsProbabilityMeasure Q₂ := inferInstance
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  -- Joint law of `(ΔX_k)_{k : Fin M}` equals `Q.map (fun (u, v) k => u k + v k)`.
  let inc : Ω → Fin M → ℝ := fun ω k =>
    X ω (t₀ + ((k.1 + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k.1 : ℝ) * δ)
  let ts : Fin (M + 1) → Time := fun i => t₀ + (i.1 : ℝ) * δ
  have hts_mono : Monotone ts := fun i j hij => by
    dsimp only [ts]; nlinarith [show (i.1 : ℝ) ≤ (j.1 : ℝ) by exact_mod_cast hij]
  have hind_inc : iIndepFun (fun k : Fin M => fun ω => inc ω k) P := by
    have h := hX.increments M ts hts_mono
    refine h.congr fun k => ae_of_all _ fun ω => ?_
    simp [inc, ts]
  have hinc_law : ∀ k : Fin M, Measure.map (fun ω => inc ω k) P
      = pauseLaw c₁ (expMeasure e.rate₁) ∗ pauseLaw c₂ (expMeasure e.rate₂) := fun k => by
    have h1 := (hX.law (t₀ + (k.1 : ℝ) * δ) (t₀ + ((k.1 + 1 : ℕ) : ℝ) * δ)
      (by push_cast; linarith)).map_eq
    have hdiff : t₀ + ((k.1 + 1 : ℕ) : ℝ) * δ - (t₀ + (k.1 : ℝ) * δ) = δ := by push_cast; ring
    rw [hdiff] at h1
    change Measure.map (fun ω => X ω (t₀ + ((k.1 + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k.1 : ℝ) * δ)) P
      = _
    rw [h1]
    change pauseLaw _ (ENNReal.ofReal e.weight • expMeasure e.rate₁
      + ENNReal.ofReal (1 - e.weight) • expMeasure e.rate₂) = _
    rw [pauseLaw_twoPhase_eq_conv _ hv.weight_nonneg hv.weight_le_one]
    congr 1 <;> [congr 1; congr 1]
    · ext; simp only [c₁, Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hδ.le),
        Real.coe_toNNReal _ (mul_nonneg hv.weight_nonneg (mul_nonneg hv.rate_nonneg hδ.le)),
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg) hδ.le)]
      ring
    · ext; simp only [c₂, Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hδ.le),
        Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 hv.weight_le_one)
          (mul_nonneg hv.rate_nonneg hδ.le)),
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg)
          hδ.le)]
      ring
  have hinc_aem : ∀ k : Fin M, AEMeasurable (fun ω => inc ω k) P := fun k =>
    (hX.law (t₀ + (k.1 : ℝ) * δ) (t₀ + ((k.1 + 1 : ℕ) : ℝ) * δ)
      (by push_cast; linarith)).aemeasurable
  have hmap_inc : Measure.map inc P = Measure.pi fun _ : Fin M =>
      pauseLaw c₁ (expMeasure e.rate₁) ∗ pauseLaw c₂ (expMeasure e.rate₂) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map hinc_aem).1 hind_inc
    have hfun : (fun ω k => inc ω k) = inc := rfl
    rw [hfun] at h1
    simpa only [hinc_law] using h1
  let addVec : (Fin M → ℝ) × (Fin M → ℝ) → Fin M → ℝ := fun p k => p.1 k + p.2 k
  have hadd_m : Measurable addVec :=
    measurable_pi_iff.2 fun k =>
      ((measurable_pi_apply k).comp measurable_fst).add
        ((measurable_pi_apply k).comp measurable_snd)
  have hmap_Q : Measure.map addVec Q = Measure.map inc P := by
    rw [hmap_inc]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hadd_m (MeasurableSet.univ_pi hs),
      Measure.prod_apply (hadd_m (MeasurableSet.univ_pi hs))]
    have hsec : ∀ u : Fin M → ℝ,
        Q₂ (Prod.mk u ⁻¹' (addVec ⁻¹' Set.univ.pi s))
          = ∏ k : Fin M, pauseLaw c₂ (expMeasure e.rate₂) ((fun y => u k + y) ⁻¹' s k) := by
      intro u
      have heq : Prod.mk u ⁻¹' (addVec ⁻¹' Set.univ.pi s)
          = Set.univ.pi fun k : Fin M => (fun y => u k + y) ⁻¹' s k := by
        ext v; simp [addVec]
      rw [heq, Measure.pi_pi]
    simp_rw [hsec]
    have hker_m : ∀ k : Fin M,
        Measurable (fun x : ℝ => pauseLaw c₂ (expMeasure e.rate₂) ((fun y => x + y) ⁻¹' s k)) :=
      fun k => by
        have h1 : (fun x : ℝ => pauseLaw c₂ (expMeasure e.rate₂) ((fun y => x + y) ⁻¹' s k))
            = fun x => ∫⁻ y, (s k).indicator (1 : ℝ → ℝ≥0∞) (x + y)
                ∂(pauseLaw c₂ (expMeasure e.rate₂)) := by
          funext x
          have hpre : (fun y => (s k).indicator (1 : ℝ → ℝ≥0∞) (x + y))
              = ((fun y => x + y) ⁻¹' s k).indicator 1 := by
            ext y; by_cases h : x + y ∈ s k <;> simp [Set.indicator, h]
          rw [hpre]
          exact (lintegral_indicator_one ((measurable_const.add measurable_id) (hs k))).symm
        rw [h1]
        exact ((measurable_const.indicator (hs k)).comp
          (measurable_fst.add measurable_snd)).lintegral_prod_right'
    have hind_u : iIndepFun (fun k (u : Fin M → ℝ) =>
        pauseLaw c₂ (expMeasure e.rate₂) ((fun y => u k + y) ⁻¹' s k)) Q₁ :=
      (iIndepFun_pi (μ := fun _ : Fin M => pauseLaw c₁ (expMeasure e.rate₁))
        (fun _ => aemeasurable_id)).comp
        (fun k x => pauseLaw c₂ (expMeasure e.rate₂) ((fun y => x + y) ⁻¹' s k)) hker_m
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u
      (fun k => (hker_m k).comp (measurable_pi_apply k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hm_eval : ∫⁻ u, pauseLaw c₂ (expMeasure e.rate₂) ((fun y => u k + y) ⁻¹' s k) ∂Q₁
        = ∫⁻ x, pauseLaw c₂ (expMeasure e.rate₂) ((fun y => x + y) ⁻¹' s k)
            ∂(pauseLaw c₁ (expMeasure e.rate₁)) := by
      have hmp := MeasureTheory.measurePreserving_eval
        (fun _ : Fin M => pauseLaw c₁ (expMeasure e.rate₁)) k
      exact hmp.lintegral_comp (hker_m k)
    rw [hm_eval, Measure.conv, Measure.map_apply measurable_add (hs k),
      Measure.prod_apply (measurable_add (hs k))]
    rfl
  -- Push the padded-sum event to `Q` and use `fpad(u_k + v_k) ≤ fpad(u_k) + fpad(v_k)`.
  let fpad : ℝ → ℝ := fun y => if 0 < y then y + pad else 0
  have hfpad_m : Measurable fpad :=
    Measurable.ite measurableSet_Ioi (measurable_id.add measurable_const) measurable_const
  let S_fun : (Fin M → ℝ) → ℝ := fun v => ∑ k : Fin M, fpad (v k)
  have hS_m : Measurable S_fun :=
    Finset.measurable_sum Finset.univ fun k _ => hfpad_m.comp (measurable_pi_apply k)
  have heq_P : {ω | x < ∑ k ∈ Finset.range M,
        if 0 < X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ) then
          (X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ)) + pad
        else 0}
      = inc ⁻¹' (S_fun ⁻¹' Set.Ioi x) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, S_fun, fpad, inc]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      if 0 < X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ) then
        (X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ)) + pad
      else 0) M]
    rfl
  have hinc_aem_all : AEMeasurable inc P := aemeasurable_pi_iff.2 hinc_aem
  rw [heq_P, ← Measure.map_apply_of_aemeasurable hinc_aem_all (hS_m measurableSet_Ioi), ← hmap_Q,
    Measure.map_apply hadd_m (hS_m measurableSet_Ioi)]
  -- On `Q`-a.e. `(u, v)`, `u k ≥ 0` and `v k ≥ 0`, so `fpad (u k + v k) ≤ fpad (u k) + fpad (v k)`.
  have hnn_exp : ∀ {c : ℝ≥0} {μ : ℝ} (hμ : 0 < μ),
      ∀ᵐ y ∂(pauseLaw c (expMeasure μ)), 0 ≤ y := fun {c μ} hμ => by
    have := isProbabilityMeasure_expMeasure hμ
    have : IsProbabilityMeasure (pauseLaw c (expMeasure μ)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
    have hIio0 : expMeasure μ (Set.Iio 0) = 0 := by
      have h1 : expMeasure μ (Set.Iic 0) = 0 := by
        rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
        change ∫⁻ y in Set.Iic 0, exponentialPDF μ y = 0
        rw [lintegral_exponentialPDF_eq_antiDeriv hμ 0]; simp
      exact measure_mono_null Set.Iio_subset_Iic_self h1
    rw [ae_iff]
    have hsub : {y : ℝ | ¬ (0 ≤ y)} = Set.Iio 0 := by ext y; simp
    rw [hsub]; unfold pauseLaw; rw [Measure.sum_apply _ measurableSet_Iio]
    have h0 : ∀ n : ℕ, (poissonMeasure c {n} • sumLaw (expMeasure μ) n) (Set.Iio 0) = 0 :=
      fun n => by simp only [smul_apply, smul_eq_mul, sumLaw_Iio_zero hIio0 n, mul_zero]
    simp [h0]
  have hae_Q : ∀ᵐ p ∂Q, ∀ k : Fin M, 0 ≤ p.1 k ∧ 0 ≤ p.2 k := by
    have h1 : ∀ k : Fin M, ∀ᵐ p ∂Q, 0 ≤ p.1 k := fun k => by
      have hm1 : Measure.map (fun p : (Fin M → ℝ) × (Fin M → ℝ) => p.1 k) Q
          = pauseLaw c₁ (expMeasure e.rate₁) := by
        have hcomp : (fun p : (Fin M → ℝ) × (Fin M → ℝ) => p.1 k)
            = (fun u : Fin M → ℝ => u k) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map (measurable_pi_apply k) measurable_fst,
          (MeasureTheory.measurePreserving_fst (μ := Q₁) (ν := Q₂)).map_eq,
          (MeasureTheory.measurePreserving_eval _ k).map_eq]
      exact (ae_map_iff ((measurable_pi_apply k).comp measurable_fst).aemeasurable
        measurableSet_Ici).1 (hm1 ▸ hnn_exp hv.rate₁_pos)
    have h2 : ∀ k : Fin M, ∀ᵐ p ∂Q, 0 ≤ p.2 k := fun k => by
      have hm2 : Measure.map (fun p : (Fin M → ℝ) × (Fin M → ℝ) => p.2 k) Q
          = pauseLaw c₂ (expMeasure e.rate₂) := by
        have hcomp : (fun p : (Fin M → ℝ) × (Fin M → ℝ) => p.2 k)
            = (fun v : Fin M → ℝ => v k) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map (measurable_pi_apply k) measurable_snd,
          (MeasureTheory.measurePreserving_snd (μ := Q₁) (ν := Q₂)).map_eq,
          (MeasureTheory.measurePreserving_eval _ k).map_eq]
      exact (ae_map_iff ((measurable_pi_apply k).comp measurable_snd).aemeasurable
        measurableSet_Ici).1 (hm2 ▸ hnn_exp hv.rate₂_pos)
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with p hp1 hp2 k using ⟨hp1 k, hp2 k⟩
  have hcov : addVec ⁻¹' (S_fun ⁻¹' Set.Ioi x)
      ≤ᵐ[Q] {p : (Fin M → ℝ) × (Fin M → ℝ) | x < S_fun p.1 + S_fun p.2} := by
    filter_upwards [hae_Q] with p hp hmem
    change x < ∑ k : Fin M, fpad (p.1 k + p.2 k) at hmem
    have hle : ∑ k : Fin M, fpad (p.1 k + p.2 k) ≤ S_fun p.1 + S_fun p.2 := by
      dsimp only [S_fun]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have ha0 := (hp k).1; have hb0 := (hp k).2
      dsimp only [fpad]; split_ifs <;> linarith
    exact lt_of_lt_of_le hmem hle
  refine (measure_mono_ae hcov).trans ?_
  have hind_fst_snd : IndepFun (Prod.fst : (Fin M → ℝ) × (Fin M → ℝ) → Fin M → ℝ)
      (Prod.snd : (Fin M → ℝ) × (Fin M → ℝ) → Fin M → ℝ) Q := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have h1 : (Prod.fst : (Fin M → ℝ) × (Fin M → ℝ) → Fin M → ℝ) ⁻¹' s
        ∩ (Prod.snd : (Fin M → ℝ) × (Fin M → ℝ) → Fin M → ℝ) ⁻¹' t = s ×ˢ t := by ext p; simp
    have h2 : (Prod.fst : (Fin M → ℝ) × (Fin M → ℝ) → Fin M → ℝ) ⁻¹' s
        = s ×ˢ (Set.univ : Set (Fin M → ℝ)) := by ext p; simp
    have h3 : (Prod.snd : (Fin M → ℝ) × (Fin M → ℝ) → Fin M → ℝ) ⁻¹' t
        = (Set.univ : Set (Fin M → ℝ)) ×ˢ t := by ext p; simp
    rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, one_mul]
  have hind_S : IndepFun (fun p : (Fin M → ℝ) × (Fin M → ℝ) => S_fun p.1)
      (fun p : (Fin M → ℝ) × (Fin M → ℝ) => S_fun p.2) Q :=
    hind_fst_snd.comp hS_m hS_m
  have hS1_le : ∀ z, 0 ≤ z → Q {p | z < S_fun p.1}
      ≤ ENNReal.ofReal (poisErlangTail (e.weight * e.rate * ((M : ℝ) * δ)) e.rate₁ pad z kmax) := by
    intro z hz
    have hpush : Q {p | z < S_fun p.1} = Q₁ {u | z < S_fun u} := by
      change Q (Prod.fst ⁻¹' (S_fun ⁻¹' Set.Ioi z)) = Q₁ (S_fun ⁻¹' Set.Ioi z)
      exact (MeasureTheory.measurePreserving_fst (μ := Q₁) (ν := Q₂)).measure_preimage
        (hS_m measurableSet_Ioi).nullMeasurableSet
    rw [hpush]
    have h1 := pauseLaw_padded_sum_Ioi_le (P := Q₁) (K := M) (c := fun _ => c₁)
      (μ := e.rate₁) (pad := pad) hv.rate₁_pos hpad (Y := fun k (u : Fin M → ℝ) => u k)
      (fun k => measurable_pi_apply k)
      (iIndepFun_pi (μ := fun _ : Fin M => pauseLaw c₁ (expMeasure e.rate₁))
        (fun _ => aemeasurable_id))
      (fun k => (MeasureTheory.measurePreserving_eval _ k).map_eq)
      hz kmax
    have hsum_eq : ∑ _ : Fin M, (c₁ : ℝ) = e.weight * e.rate * ((M : ℝ) * δ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₁]; ring
    simpa only [S_fun, fpad, hsum_eq] using h1
  have hS2_le : ∀ z, 0 ≤ z → Q {p | z < S_fun p.2}
      ≤ ENNReal.ofReal (poisErlangTail ((1 - e.weight) * e.rate * ((M : ℝ) * δ)) e.rate₂ pad z kmax)
      := by
    intro z hz
    have hpush : Q {p | z < S_fun p.2} = Q₂ {v | z < S_fun v} := by
      change Q (Prod.snd ⁻¹' (S_fun ⁻¹' Set.Ioi z)) = Q₂ (S_fun ⁻¹' Set.Ioi z)
      exact (MeasureTheory.measurePreserving_snd (μ := Q₁) (ν := Q₂)).measure_preimage
        (hS_m measurableSet_Ioi).nullMeasurableSet
    rw [hpush]
    have h2 := pauseLaw_padded_sum_Ioi_le (P := Q₂) (K := M) (c := fun _ => c₂)
      (μ := e.rate₂) (pad := pad) hv.rate₂_pos hpad (Y := fun k (v : Fin M → ℝ) => v k)
      (fun k => measurable_pi_apply k)
      (iIndepFun_pi (μ := fun _ : Fin M => pauseLaw c₂ (expMeasure e.rate₂))
        (fun _ => aemeasurable_id))
      (fun k => (MeasureTheory.measurePreserving_eval _ k).map_eq)
      hz kmax
    have hsum_eq : ∑ _ : Fin M, (c₂ : ℝ) = (1 - e.weight) * e.rate * ((M : ℝ) * δ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₂]; ring
    simpa only [S_fun, fpad, hsum_eq] using h2
  have hlast := uniformGridPts_last hN x
  have hstep := measure_add_gt_le_staircase (P := Q) (m := N_ab)
    (U := fun p => S_fun p.1) (V := fun p => S_fun p.2)
    (tU := fun z => poisErlangTail (e.weight * e.rate * ((M : ℝ) * δ)) e.rate₁ pad z kmax)
    (tV := fun z => poisErlangTail ((1 - e.weight) * e.rate * ((M : ℝ) * δ)) e.rate₂ pad z kmax)
    (a := uniformGridPts N_ab x) (uniformGridPts_zero N_ab x) (uniformGridPts_mono hx0)
    (fun _ _ => poisErlangTail_nonneg
      (mul_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg) (by positivity))
      hv.rate₁_pos.le kmax)
    (fun _ _ => poisErlangTail_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) (by positivity))
      hv.rate₂_pos.le kmax)
    hS1_le hS2_le
    (fun k => by
      have hrem : 0 ≤ uniformGridPts N_ab x (Fin.last N_ab) - uniformGridPts N_ab x k.succ :=
        sub_nonneg.2 (uniformGridPts_mono hx0 (Fin.le_last _))
      change Q (((fun p => S_fun p.1) ⁻¹' Set.Ioi _) ∩ ((fun p => S_fun p.2) ⁻¹' Set.Ioi _)) ≤ _
      rw [hind_S.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi]
      exact mul_le_mul' le_rfl (hS2_le _ hrem))
  simpa only [hlast, staircaseStep] using hstep

/-- Tail bound on `actPot X δ p t₀ = backlogM X t₀ + (remAct X δ p t₀) * δ`. -/
def actPotTail (e : TwoPhaseEpisodes) (pδ z : ℝ) : ℝ :=
  if z < pδ then min 1 (e.load + (1 - Real.exp (-e.rate * pδ)))
  else min e.load (e.longer (fun u => Real.exp (-u)) (z - pδ))

theorem actPotTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {pδ z : ℝ} (hpδ : 0 ≤ pδ) :
    0 ≤ actPotTail e pδ z := by
  unfold actPotTail
  split_ifs with hz
  · exact le_min zero_le_one (add_nonneg hv.load_nonneg
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [hv.rate_nonneg]))))
  · exact le_min hv.load_nonneg (hv.longer_nonneg (fun _ _ => le_rfl) (by linarith))

/-- Staircase tail bound on `actPot X δ p t₀ + ∑ k < M, paddedIncK X δ (p + 1) (t₀ + k * δ)`. -/
def actPotPlusPaddedTail (e : TwoPhaseEpisodes) (δ : ℝ) (p M : ℕ) (x : ℝ)
    (N_ab kmax : ℕ) : ℝ :=
  if x < 0 then 1
  else staircaseStep N_ab
    (actPotTail e ((p : ℝ) * δ))
    (fun z => twoPhasePaddedTail e ((M : ℝ) * δ) (((p + 1 : ℕ) : ℝ) * δ) z N_ab kmax) x

theorem actPotPlusPaddedTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {δ : ℝ} (hδ : 0 < δ)
    (p M : ℕ) (x : ℝ) (N_ab kmax : ℕ) :
    0 ≤ actPotPlusPaddedTail e δ p M x N_ab kmax := by
  unfold actPotPlusPaddedTail
  split_ifs with hx
  · exact zero_le_one
  · exact staircaseStep_nonneg (not_lt.1 hx)
      (fun _ _ => actPotTail_nonneg hv (by positivity))
      (fun _ _ => twoPhasePaddedTail_nonneg hv (by positivity) N_ab kmax)

/-- Exact staircase tail bound on `actPot X δ p t₀ + ∑ k < M, paddedIncK X δ (p + 1) (t₀ + k * δ)`
at a fixed anchor `t₀ : Time`. -/
theorem measure_actPot_add_paddedIncK_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P) (t₀ : Time) {δ : ℝ} (hδ : 0 < δ)
    (p M : ℕ) (x : ℝ) {N_ab : ℕ} (hN : 1 ≤ N_ab) (kmax : ℕ) :
    P {ω | x < actPot (X ω) δ p t₀
        + ∑ k ∈ Finset.range M, paddedIncK (X ω) δ (p + 1) (t₀ + (k : ℝ) * δ)}
      ≤ ENNReal.ofReal (actPotPlusPaddedTail e δ p M x N_ab kmax) := by
  unfold actPotPlusPaddedTail
  by_cases hx : x < 0
  · rw [ite_eq_left hx, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hx]
  have hx0 : 0 ≤ x := not_lt.1 hx
  let U : Ω → ℝ := fun ω => actPot (X ω) δ p t₀
  let V : Ω → ℝ := fun ω => ∑ k ∈ Finset.range M, paddedIncK (X ω) δ (p + 1) (t₀ + (k : ℝ) * δ)
  -- `U` and `V` are independent via `indepFun_past_future_increments` at cut `t₀`.
  have hind_UV : IndepFun U V P := by
    let ι₁ := (Fin (p + 1) × {q : ℚ // 0 ≤ q}) ⊕ Fin p
    let a₁ : ι₁ → Time
      | Sum.inl (r, q) => t₀ - (r.1 : ℝ) * δ - (q.1 : ℝ)
      | Sum.inr r => t₀ - (r.1 : ℝ) * δ - δ
    let b₁ : ι₁ → Time
      | Sum.inl (r, _) => t₀ - (r.1 : ℝ) * δ
      | Sum.inr r => t₀ - (r.1 : ℝ) * δ
    have h₁ : ∀ idx : ι₁, a₁ idx ≤ b₁ idx ∧ b₁ idx ≤ t₀ := by
      rintro (⟨r, q⟩ | r)
      · have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
        have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) * δ := by positivity
        exact ⟨by dsimp only [a₁, b₁]; linarith, by dsimp only [b₁]; linarith⟩
      · have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) * δ := by positivity
        exact ⟨by dsimp only [a₁, b₁]; linarith, by dsimp only [b₁]; linarith⟩
    let a₂ : Fin M → Time := fun k => t₀ + (k.1 : ℝ) * δ
    let b₂ : Fin M → Time := fun k => t₀ + (k.1 : ℝ) * δ + δ
    have h₂ : ∀ k : Fin M, t₀ ≤ a₂ k ∧ a₂ k ≤ b₂ k := fun k => by
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) * δ := by positivity
      exact ⟨by dsimp only [a₂]; linarith, by dsimp only [a₂, b₂]; linarith⟩
    have hind := indepFun_past_future_increments hX t₀ a₁ b₁ a₂ b₂ h₁ h₂
    let blOf : (ι₁ → ℝ) → Fin (p + 1) → ℝ := fun f r =>
      ⨆ q : {q : ℚ // 0 ≤ q}, f (Sum.inl (r, q)) - (q.1 : ℝ)
    have hbl_m : ∀ r, Measurable (fun f : ι₁ → ℝ => blOf f r) := fun r =>
      Measurable.iSup fun q => (measurable_pi_apply (Sum.inl (r, q))).sub_const _
    let φ₁ : (ι₁ → ℝ) → ℝ := fun f =>
      blOf f ⟨0, Nat.zero_lt_succ p⟩
        + ((((Finset.range p).filter fun r : ℕ =>
            if hr : r < p then
              0 < blOf f ⟨r, Nat.lt_succ_of_lt hr⟩
                ∨ (0 < r ∧ 0 < f (Sum.inr ⟨r - 1, by omega⟩))
            else False).sup (fun r => p - r) : ℕ) : ℝ) * δ
    have hφ₁_m : Measurable φ₁ := by
      refine (hbl_m ⟨0, Nat.zero_lt_succ p⟩).add ((Measurable.mul_const ?_ δ))
      -- Finite-set `sup` of measurable predicates over `Finset.range p` is measurable.
      have hnat_m : Measurable fun f : ι₁ → ℝ =>
          ((Finset.range p).filter fun r : ℕ =>
            if hr : r < p then
              0 < blOf f ⟨r, Nat.lt_succ_of_lt hr⟩
                ∨ (0 < r ∧ 0 < f (Sum.inr ⟨r - 1, by omega⟩))
            else False).sup (fun r => p - r) := by
        have hstep_m : ∀ s : Finset ℕ, Measurable fun f : ι₁ → ℝ =>
            (s.filter fun r : ℕ =>
              if hr : r < p then
                0 < blOf f ⟨r, Nat.lt_succ_of_lt hr⟩
                  ∨ (0 < r ∧ 0 < f (Sum.inr ⟨r - 1, by omega⟩))
              else False).sup (fun r => p - r) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [measurable_const]
          | @insert r s hr ih =>
            have hpred_m : MeasurableSet {f : ι₁ → ℝ |
                if hrp : r < p then
                  0 < blOf f ⟨r, Nat.lt_succ_of_lt hrp⟩
                    ∨ (0 < r ∧ 0 < f (Sum.inr ⟨r - 1, by omega⟩))
                else False} := by
              by_cases hrp : r < p
              · simp only [hrp, ↓reduceDIte]
                change MeasurableSet ({f : ι₁ → ℝ | 0 < blOf f ⟨r, Nat.lt_succ_of_lt hrp⟩}
                  ∪ {f : ι₁ → ℝ | 0 < r ∧ 0 < f (Sum.inr ⟨r - 1, by omega⟩)})
                refine (measurableSet_lt measurable_const
                  (hbl_m ⟨r, Nat.lt_succ_of_lt hrp⟩)).union ?_
                by_cases hr0 : 0 < r
                · simp only [hr0, true_and]
                  exact measurableSet_lt measurable_const (measurable_pi_apply _)
                · simp [hr0]
              · simp [hrp]
            have heq : (fun f : ι₁ → ℝ =>
                ((insert r s).filter fun r' : ℕ =>
                  if hrp : r' < p then
                    0 < blOf f ⟨r', Nat.lt_succ_of_lt hrp⟩
                      ∨ (0 < r' ∧ 0 < f (Sum.inr ⟨r' - 1, by omega⟩))
                  else False).sup (fun r' => p - r'))
                = fun f => max (if (if hrp : r < p then
                      0 < blOf f ⟨r, Nat.lt_succ_of_lt hrp⟩
                        ∨ (0 < r ∧ 0 < f (Sum.inr ⟨r - 1, by omega⟩))
                    else False) then p - r else 0)
                  ((s.filter fun r' : ℕ =>
                    if hrp : r' < p then
                      0 < blOf f ⟨r', Nat.lt_succ_of_lt hrp⟩
                        ∨ (0 < r' ∧ 0 < f (Sum.inr ⟨r' - 1, by omega⟩))
                    else False).sup (fun r' => p - r')) := by
              funext f
              by_cases h : (if hrp : r < p then
                  0 < blOf f ⟨r, Nat.lt_succ_of_lt hrp⟩
                    ∨ (0 < r ∧ 0 < f (Sum.inr ⟨r - 1, by omega⟩))
                else False)
              · rw [Finset.filter_insert, ite_eq_left h, ite_eq_left h, Finset.sup_insert]
              · rw [Finset.filter_insert, ite_eq_right h, ite_eq_right h,
                  max_eq_right (Nat.zero_le _)]
            rw [heq]
            exact (Measurable.ite hpred_m measurable_const measurable_const).max ih
        exact hstep_m (Finset.range p)
      exact measurable_from_top.comp hnat_m
    let φ₂ : (Fin M → ℝ) → ℝ := fun g =>
      ∑ k : Fin M, if 0 < g k then g k + ((p + 1 : ℕ) : ℝ) * δ else 0
    have hφ₂_m : Measurable φ₂ :=
      Finset.measurable_sum Finset.univ fun k _ =>
        Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply k))
          ((measurable_pi_apply k).add measurable_const) measurable_const
    have hU_eq : U = fun ω => φ₁ (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) := by
      funext ω; unfold U actPot remAct; dsimp only [φ₁, blOf]
      have hbl_eq : ∀ r : Fin (p + 1),
          (⨆ q : {q : ℚ // 0 ≤ q},
            X ω (b₁ (Sum.inl (r, q))) - X ω (a₁ (Sum.inl (r, q))) - (q.1 : ℝ))
          = backlogM (X ω) (t₀ - (r.1 : ℝ) * δ) := fun r =>
        (backlogM_eq_iSup (hX.rightContinuous ω) (t₀ - (r.1 : ℝ) * δ)).symm
      rw [hbl_eq ⟨0, Nat.zero_lt_succ p⟩]; simp only [Nat.cast_zero, zero_mul, sub_zero]
      congr 2; congr 1; congr 1
      ext r; simp only [Finset.mem_filter, Finset.mem_range]
      refine and_congr_right fun hr => ?_
      rw [dite_eq_left hr, hbl_eq ⟨r, Nat.lt_succ_of_lt hr⟩]
      refine or_congr_right (and_congr_right fun hr0 => ?_)
      have h1 : b₁ (Sum.inr ⟨r - 1, by omega⟩) = t₀ - (r : ℝ) * δ + δ := by
        dsimp only [b₁]
        have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
        rw [this]; ring
      have h2 : a₁ (Sum.inr ⟨r - 1, by omega⟩) = t₀ - (r : ℝ) * δ := by
        dsimp only [a₁]
        have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
        rw [this]; ring
      rw [h1, h2]
    have hV_eq : V = fun ω => φ₂ (fun k => X ω (b₂ k) - X ω (a₂ k)) := by
      funext ω; unfold V paddedIncK; dsimp only [φ₂, a₂, b₂]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        if 0 < X ω (t₀ + (k : ℝ) * δ + δ) - X ω (t₀ + (k : ℝ) * δ) then
          X ω (t₀ + (k : ℝ) * δ + δ) - X ω (t₀ + (k : ℝ) * δ) + ((p + 1 : ℕ) : ℝ) * δ
        else 0) M]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hdx : 0 < X ω (t₀ + (k : ℝ) * δ + δ) - X ω (t₀ + (k : ℝ) * δ)
      · rw [ite_eq_left hdx, ite_eq_left hdx]
      · have h0 : X ω (t₀ + (k : ℝ) * δ + δ) - X ω (t₀ + (k : ℝ) * δ) = 0 :=
          le_antisymm (not_lt.1 hdx) (sub_nonneg.2 (hX.monotone ω (by linarith)))
        rw [ite_eq_right hdx, ite_eq_right hdx, h0, zero_add]
    rw [hU_eq, hV_eq]
    exact hind.comp hφ₁_m hφ₂_m
  -- Marginal tail bounds for `U` and `V`.
  have hU_le : ∀ z, 0 ≤ z → P {ω | z < U ω} ≤ ENNReal.ofReal (actPotTail e ((p : ℝ) * δ) z) := by
    intro z hz
    unfold actPotTail
    split_ifs with hlt
    · rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
      refine le_min prob_le_one ?_
      have hcov : {ω | z < U ω}
          ⊆ {ω | 0 < backlogM (X ω) (t₀ - (p : ℝ) * δ)}
            ∪ {ω | 0 < X ω t₀ - X ω (t₀ - (p : ℝ) * δ)} := by
        intro ω hω
        have hpos : 0 < U ω := lt_of_le_of_lt hz hω
        by_contra hnot; simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hnot
        have hbl0 : backlogM (X ω) (t₀ - (p : ℝ) * δ) = 0 :=
          le_antisymm hnot.1 (backlogM_nonneg (hX.rightContinuous ω) _)
        have hinc0 : X ω t₀ = X ω (t₀ - (p : ℝ) * δ) :=
          le_antisymm (by linarith)
            (hX.monotone ω (by linarith [show (0 : ℝ) ≤ (p : ℝ) * δ by positivity]))
        have hX_const : ∀ u, t₀ - (p : ℝ) * δ ≤ u → u ≤ t₀ → X ω u = X ω (t₀ - (p : ℝ) * δ) :=
          fun u hu1 hu2 => le_antisymm ((hX.monotone ω hu2).trans hinc0.le) (hX.monotone ω hu1)
        have hbl_all : ∀ u, t₀ - (p : ℝ) * δ ≤ u → u ≤ t₀ → backlogM (X ω) u = 0 := by
          intro u hu1 hu2
          refine le_antisymm ?_ (backlogM_nonneg (hX.rightContinuous ω) u)
          have h1 := backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω)
            (t₀ - (p : ℝ) * δ) (sub_nonneg.2 hu1)
          have heq : t₀ - (p : ℝ) * δ + (u - (t₀ - (p : ℝ) * δ)) = u := by ring
          rw [heq, hbl0, hX_const u hu1 hu2, sub_self, zero_add] at h1
          have hmax : max (0 : ℝ) (0 - (u - (t₀ - (p : ℝ) * δ))) = 0 :=
            max_eq_left (by linarith)
          linarith
        have hrem0 : remAct (X ω) δ p t₀ = 0 := by
          by_contra hne
          obtain ⟨r, hr, hact⟩ := (remAct_pos_iff (X ω) δ p t₀).1 (Nat.pos_of_ne_zero hne)
          rcases hact with hbr | ⟨hr0, hinc⟩
          · have hle : (r : ℝ) * δ ≤ (p : ℝ) * δ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hδ.le
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) * δ := by positivity
            linarith [hbl_all (t₀ - (r : ℝ) * δ) (by linarith) (by linarith)]
          · have h1 : (r : ℝ) * δ ≤ (p : ℝ) * δ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hδ.le
            have h2 : (1 : ℝ) * δ ≤ (r : ℝ) * δ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hr0) hδ.le
            have he1 := hX_const (t₀ - (r : ℝ) * δ) (by linarith) (by linarith)
            have he2 := hX_const (t₀ - (r : ℝ) * δ + δ) (by linarith) (by linarith)
            linarith
        have hb0 := hbl_all t₀ (by linarith [show (0 : ℝ) ≤ (p : ℝ) * δ by positivity]) le_rfl
        dsimp only [U, actPot] at hpos; rw [hb0, hrem0] at hpos; simp at hpos
      have hinc_p : P {ω | 0 < X ω t₀ - X ω (t₀ - (p : ℝ) * δ)}
          ≤ ENNReal.ofReal (1 - Real.exp (-e.rate * ((p : ℝ) * δ))) := by
        have h1 := measure_increment_pos_le hX (t₀ - (p : ℝ) * δ)
          (show 0 ≤ (p : ℝ) * δ by positivity)
        have heq : t₀ - (p : ℝ) * δ + (p : ℝ) * δ = t₀ := by ring
        rw [heq] at h1
        simpa only [neg_mul] using h1
      have hpδ : (0 : ℝ) ≤ (p : ℝ) * δ := by positivity
      rw [ENNReal.ofReal_add hv.load_nonneg
        (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [hv.rate_nonneg, hpδ])))]
      exact (measure_mono hcov).trans ((measure_union_le _ _).trans
        (add_le_add (hv.measure_pos_le hX _) hinc_p))
    · have hge : (p : ℝ) * δ ≤ z := not_lt.1 hlt
      have hcov : {ω | z < U ω} ⊆ {ω | z - (p : ℝ) * δ < backlogM (X ω) t₀} := fun ω hω => by
        change z < backlogM (X ω) t₀ + (remAct (X ω) δ p t₀ : ℝ) * δ at hω
        have hrm : (remAct (X ω) δ p t₀ : ℝ) * δ ≤ (p : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast remAct_le (X ω) δ p t₀) hδ.le
        change z - (p : ℝ) * δ < backlogM (X ω) t₀; linarith
      rw [ENNReal.ofReal_min]
      refine (measure_mono hcov).trans (le_min ?_ (hv.measure_gt_le (fun _ _ => le_rfl) hX t₀
        (by linarith)))
      exact (measure_mono fun ω hω => lt_of_le_of_lt (sub_nonneg.2 hge) hω).trans
        (hv.measure_pos_le hX t₀)
  have hV_le : ∀ z, 0 ≤ z → P {ω | z < V ω}
      ≤ ENNReal.ofReal (twoPhasePaddedTail e ((M : ℝ) * δ)
          (((p + 1 : ℕ) : ℝ) * δ) z N_ab kmax) := by
    intro z _
    have h1 := episodeProcess_padded_sum_Ioi_le hv hX t₀ hδ
      (pad := ((p + 1 : ℕ) : ℝ) * δ) (by positivity) M z hN kmax
    have heq : {ω | z < V ω} = {ω | z < ∑ k ∈ Finset.range M,
        if 0 < X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ) then
          (X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ))
            + ((p + 1 : ℕ) : ℝ) * δ
        else 0} := by
      ext ω; simp only [Set.mem_ofPred_eq, V, paddedIncK]
      have hsum : ∑ k ∈ Finset.range M,
            (X ω (t₀ + (k : ℝ) * δ + δ) - X ω (t₀ + (k : ℝ) * δ) +
              if 0 < X ω (t₀ + (k : ℝ) * δ + δ) - X ω (t₀ + (k : ℝ) * δ) then
                ((p + 1 : ℕ) : ℝ) * δ
              else 0)
          = ∑ k ∈ Finset.range M,
            if 0 < X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ) then
              (X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ))
                + ((p + 1 : ℕ) : ℝ) * δ
            else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hstep : t₀ + (k : ℝ) * δ + δ = t₀ + ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        rw [hstep]
        by_cases hdx : 0 < X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ)
        · rw [ite_eq_left hdx, ite_eq_left hdx]
        · have h0 : X ω (t₀ + ((k + 1 : ℕ) : ℝ) * δ) - X ω (t₀ + (k : ℝ) * δ) = 0 :=
            le_antisymm (not_lt.1 hdx)
              (sub_nonneg.2 (hX.monotone ω (by push_cast; linarith)))
          rw [ite_eq_right hdx, ite_eq_right hdx, h0, zero_add]
      rw [hsum]
    rw [heq]; exact h1
  have hlast := uniformGridPts_last hN x
  have hstep := measure_add_gt_le_staircase (P := P) (m := N_ab)
    (U := U) (V := V) (tU := actPotTail e ((p : ℝ) * δ))
    (tV := fun z => twoPhasePaddedTail e ((M : ℝ) * δ) (((p + 1 : ℕ) : ℝ) * δ) z N_ab kmax)
    (a := uniformGridPts N_ab x) (uniformGridPts_zero N_ab x) (uniformGridPts_mono hx0)
    (fun _ _ => actPotTail_nonneg hv (by positivity))
    (fun _ _ => twoPhasePaddedTail_nonneg hv (by positivity) N_ab kmax)
    hU_le hV_le
    (fun k => by
      have hrem : 0 ≤ uniformGridPts N_ab x (Fin.last N_ab) - uniformGridPts N_ab x k.succ :=
        sub_nonneg.2 (uniformGridPts_mono hx0 (Fin.le_last _))
      change P ((U ⁻¹' Set.Ioi _) ∩ (V ⁻¹' Set.Ioi _)) ≤ _
      rw [hind_UV.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi]
      exact mul_le_mul' le_rfl (hV_le _ hrem))
  simpa only [hlast, staircaseStep] using hstep

end ExpGroupMerge

/-! ## Section 2 — 1D Episode `realLindley` Tail & `lastZero` Coupled Queue Tail -/

section EpLindleyAndLastZero

/-- Past-determined measurable clean-window predicate for an episode `X` on `[u_lo j, u_hi j]`. -/
def cleanPast {ι : Type*} (X : Time → ℝ) (u_lo u_hi : ι → Time) (j : ι) : Prop :=
  backlogM X (u_lo j) = 0 ∧ X (u_hi j) - X (u_lo j) = 0

theorem cleanPast_imp_backlogM_eq_zero {ι : Type*} {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {u_lo u_hi : ι → Time} {j : ι}
    (hc : cleanPast X u_lo u_hi j) {t : Time} (ht1 : u_lo j ≤ t) (ht2 : t ≤ u_hi j) :
    backlogM X t = 0 := by
  have hXeq : X t = X (u_lo j) :=
    le_antisymm ((hmono ht2).trans (by linarith [hc.2])) (hmono ht1)
  refine le_antisymm ?_ (backlogM_nonneg hright t)
  have h1 := backlogM_add_le hmono hright (u_lo j) (sub_nonneg.2 ht1)
  have heq : u_lo j + (t - u_lo j) = t := by ring
  rw [heq, hc.1, hXeq, sub_self, zero_add] at h1
  have hmax : max (0 : ℝ) (0 - (t - u_lo j)) = 0 := max_eq_left (by linarith)
  linarith

open Classical in
/-- Monotonicity of `realLindley` in `(clean, X)`: making `clean` stronger (fewer clean steps)
and `X` larger only increases `realLindley`. -/
theorem realLindley_mono_clean {A₀ c B : ℝ} (hc0 : 0 ≤ c) (hcB : c ≤ B)
    {clean₁ clean₂ : ℕ → Prop} {X₁ X₂ : ℕ → ℝ} (hX₁ : ∀ n, 0 ≤ X₁ n)
    (hclean : ∀ n, clean₂ n → clean₁ n) (hXle : ∀ n, X₁ n ≤ X₂ n) :
    ∀ n : ℕ, realLindley A₀ c B clean₁ X₁ n ≤ realLindley A₀ c B clean₂ X₂ n
  | 0 => le_rfl
  | k + 1 => by
    have ih := realLindley_mono_clean (A₀ := A₀) hc0 hcB hX₁ hclean hXle k
    have hnn₁ := realLindley_nonneg A₀ c B hcB clean₁ hX₁ k
    have hnn₂ := realLindley_nonneg A₀ c B hcB clean₂ (fun n => (hX₁ n).trans (hXle n)) k
    rw [realLindley, realLindley]
    refine add_le_add ?_ (hXle k)
    by_cases h2 : clean₂ k
    · have h1 := hclean k h2
      simp only [h1, h2, ↓reduceIte, add_zero]
      exact max_le_max_left 0 (sub_le_sub_right ih c)
    · simp only [h2, ↓reduceIte, sub_zero, max_eq_right hnn₂]
      by_cases h1 : clean₁ k
      · simp only [h1, ↓reduceIte, add_zero]
        have hmax : max 0 (realLindley A₀ c B clean₁ X₁ k - c)
            ≤ realLindley A₀ c B clean₁ X₁ k := max_le hnn₁ (by linarith)
        linarith
      · simp only [h1, ↓reduceIte, sub_zero, max_eq_right hnn₁]
        linarith

private theorem exists_actCellPred_of_not_cleanPast {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {a δ : ℝ} (hδ : 0 < δ)
    {u_lo u_hi : Time} (hlo_le : u_lo ≤ u_hi)
    (hbad : 0 < backlogM X u_lo ∨ 0 < X u_hi - X u_lo) :
    ∃ z : ℤ, ⌊(u_lo - a) / δ⌋ ≤ z ∧ z ≤ ⌊(u_hi - a) / δ⌋ ∧ actCellPred X δ (a + (z : ℝ) * δ) := by
  set z_lo : ℤ := ⌊(u_lo - a) / δ⌋
  set z_hi : ℤ := ⌊(u_hi - a) / δ⌋
  have hz_le : z_lo ≤ z_hi := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hlo1 : a + (z_lo : ℝ) * δ ≤ u_lo := by
    have := (le_div_iff₀ hδ).1 (Int.floor_le ((u_lo - a) / δ)); linarith
  have hlo2 : u_lo < a + ((z_lo : ℝ) + 1) * δ := by
    have := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((u_lo - a) / δ)); linarith
  have hhi2 : u_hi < a + ((z_hi : ℝ) + 1) * δ := by
    have := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((u_hi - a) / δ)); linarith
  rcases hbad with hbl | hinc
  · refine ⟨z_lo, le_rfl, hz_le, ?_⟩
    unfold actCellPred
    by_cases hdx : 0 < X (a + (z_lo : ℝ) * δ + δ) - X (a + (z_lo : ℝ) * δ)
    · exact Or.inr hdx
    · left
      have hXeq : X u_lo = X (a + (z_lo : ℝ) * δ) := by
        have h1 : X (a + (z_lo : ℝ) * δ) ≤ X u_lo := hmono hlo1
        have h2 : X u_lo ≤ X (a + (z_lo : ℝ) * δ + δ) := hmono (by linarith)
        linarith
      have hrec := backlogM_add_le hmono hright (a + (z_lo : ℝ) * δ) (sub_nonneg.2 hlo1)
      have heq : a + (z_lo : ℝ) * δ + (u_lo - (a + (z_lo : ℝ) * δ)) = u_lo := by ring
      rw [heq, hXeq, sub_self, zero_add] at hrec
      have hbl_nn := backlogM_nonneg hright (a + (z_lo : ℝ) * δ)
      have hmax : max 0 (backlogM X (a + (z_lo : ℝ) * δ) - (u_lo - (a + (z_lo : ℝ) * δ)))
          ≤ backlogM X (a + (z_lo : ℝ) * δ) := max_le hbl_nn (by linarith)
      linarith
  · set m : ℕ := (z_hi - z_lo + 1).toNat
    have hm_cast : (m : ℝ) = (z_hi : ℝ) - (z_lo : ℝ) + 1 := by
      have h1 : (m : ℤ) = z_hi - z_lo + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    have htel : ∑ r ∈ Finset.range m,
          (X (a + ((z_lo + (r : ℤ) : ℤ) : ℝ) * δ + δ) - X (a + ((z_lo + (r : ℤ) : ℤ) : ℝ) * δ))
        = X (a + ((z_hi : ℝ) + 1) * δ) - X (a + (z_lo : ℝ) * δ) := by
      have harg : ∀ r : ℕ, a + ((z_lo + (r : ℤ) : ℤ) : ℝ) * δ + δ
          = a + ((z_lo + ((r + 1 : ℕ) : ℤ) : ℤ) : ℝ) * δ := fun r => by push_cast; ring
      simp_rw [harg]
      rw [Finset.sum_range_sub (fun r : ℕ => X (a + ((z_lo + (r : ℤ) : ℤ) : ℝ) * δ)) m]
      simp only [Nat.cast_zero, add_zero]
      congr 2; push_cast; rw [hm_cast]; ring
    have htot_pos : 0 < X (a + ((z_hi : ℝ) + 1) * δ) - X (a + (z_lo : ℝ) * δ) := by
      have h1 : X (a + (z_lo : ℝ) * δ) ≤ X u_lo := hmono hlo1
      have h2 : X u_hi ≤ X (a + ((z_hi : ℝ) + 1) * δ) := hmono hhi2.le
      linarith
    have hex_r : ∃ r ∈ Finset.range m,
        0 < X (a + ((z_lo + (r : ℤ) : ℤ) : ℝ) * δ + δ)
            - X (a + ((z_lo + (r : ℤ) : ℤ) : ℝ) * δ) := by
      by_contra hnone; push Not at hnone
      have hle0 := Finset.sum_nonpos fun r hr => hnone r hr
      linarith
    obtain ⟨r, hr, hpos⟩ := hex_r
    have hr_lt := Finset.mem_range.1 hr
    refine ⟨z_lo + (r : ℤ), by omega, by omega, Or.inr hpos⟩

/-- Active-cell counting for `¬ cleanPast X u_lo u_hi` with exact lookback `s_shift + m_step`
(zero extra padding!). -/
theorem card_shifted_spaced_active_of_cleanPast {ι : Type*} {X : Time → ℝ}
    (hmono : Monotone X) (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    {a δ : ℝ} (hδ : 0 < δ) {m_step s_shift N : ℕ} (hm : 1 ≤ m_step) {S : Finset ι}
    {u_lo u_hi : ι → Time}
    (hmem : ∀ i ∈ S, a ≤ u_hi i ∧ u_hi i < a + (N : ℝ) * δ)
    (hwin : ∀ i ∈ S, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ (s_shift : ℝ) * δ)
    (hbad : ∀ i ∈ S, ¬ cleanPast X u_lo u_hi i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m_step : ℝ) * δ ≤ |u_hi i - u_hi j|) :
    (m_step : ℝ) * δ * (S.card : ℝ)
      ≤ ∑ k ∈ Finset.range (N + m_step - 1),
          activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) := by
  classical
  let idx_u : ι → ℕ := fun i => Nat.floor ((u_hi i - a) / δ)
  have hidx_bounds : ∀ i ∈ S,
      idx_u i < N ∧ a + (idx_u i : ℝ) * δ ≤ u_hi i
        ∧ u_hi i < a + ((idx_u i + 1 : ℕ) : ℝ) * δ := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := hmem i hi
    have hnn : 0 ≤ (u_hi i - a) / δ := div_nonneg (sub_nonneg.2 hlo) hδ.le
    have h1 := (le_div_iff₀ hδ).1 (Nat.floor_le hnn)
    have h2 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((u_hi i - a) / δ))
    have hlt_N : idx_u i < N := (Nat.floor_lt hnn).2 ((div_lt_iff₀ hδ).2 (by linarith))
    exact ⟨hlt_N, by linarith, by push_cast; linarith⟩
  let blk : ι → Finset ℕ := fun i => Finset.Ico (idx_u i) (idx_u i + m_step)
  have hdisj : Set.PairwiseDisjoint (S : Set ι) blk := by
    intro i hi j hj hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hk1
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hk2
    obtain ⟨-, hui1, hui2⟩ := hidx_bounds i hi
    obtain ⟨-, huj1, huj2⟩ := hidx_bounds j hj
    have hsp := hsep i hi j hj hne
    have hdiff_lt : |u_hi i - u_hi j| < (m_step : ℝ) * δ := by
      rw [abs_lt]
      have h1 : (idx_u i : ℝ) + 1 ≤ (idx_u j : ℝ) + (m_step : ℝ) := by
        exact_mod_cast (by omega : idx_u i + 1 ≤ idx_u j + m_step)
      have h2 : (idx_u j : ℝ) + 1 ≤ (idx_u i : ℝ) + (m_step : ℝ) := by
        exact_mod_cast (by omega : idx_u j + 1 ≤ idx_u i + m_step)
      push_cast at hui2 huj2
      constructor <;> nlinarith
    linarith
  have hsub : S.biUnion blk ⊆ Finset.range (N + m_step - 1) := by
    intro k hk
    obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.1 hk
    have hlt := (hidx_bounds i hi).1
    have hle := (Finset.mem_Ico.1 hki).2
    exact Finset.mem_range.2 (by omega)
  have hterm : ∀ i ∈ S,
      (m_step : ℝ) * δ
        ≤ ∑ k ∈ blk i, activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) := by
    intro i hi
    obtain ⟨hlo_a, -⟩ := hmem i hi
    obtain ⟨hlo_le, hspan⟩ := hwin i hi
    have hbad_disj : 0 < backlogM X (u_lo i) ∨ 0 < X (u_hi i) - X (u_lo i) := by
      have hb_nn := backlogM_nonneg hright (u_lo i)
      have hd_nn : 0 ≤ X (u_hi i) - X (u_lo i) := sub_nonneg.2 (hmono hlo_le)
      by_contra hnone; push Not at hnone
      exact hbad i hi ⟨le_antisymm hnone.1 hb_nn, le_antisymm hnone.2 hd_nn⟩
    obtain ⟨z, hz_lo, hz_hi, hpred⟩ :=
      exists_actCellPred_of_not_cleanPast hmono hright (a := a) hδ hlo_le hbad_disj
    have hidx_eq : (idx_u i : ℤ) = ⌊(u_hi i - a) / δ⌋ :=
      Int.natCast_floor_eq_floor (div_nonneg (sub_nonneg.2 hlo_a) hδ.le)
    have hgap_z : ⌊(u_hi i - a) / δ⌋ - ⌊(u_lo i - a) / δ⌋ ≤ (s_shift : ℤ) := by
      have h1 : (u_hi i - a) / δ ≤ (u_lo i - a) / δ + (s_shift : ℝ) := by
        rw [div_le_iff₀ hδ]; nlinarith [div_mul_cancel₀ (u_lo i - a) hδ.ne']
      have h2 := Int.floor_mono h1
      rw [show (s_shift : ℝ) = ((s_shift : ℤ) : ℝ) by norm_cast, Int.floor_add_intCast] at h2
      omega
    have hcell : ∀ k ∈ blk i, activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) = δ := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
      unfold activeCellDur
      rw [ite_eq_left]
      refine ⟨((k : ℤ) - z).toNat, ?_, ?_⟩
      · omega
      · have hcast : ((((k : ℤ) - z).toNat : ℕ) : ℝ) = (k : ℝ) - (z : ℝ) := by
          have h1 : (((k : ℤ) - z).toNat : ℤ) = (k : ℤ) - z := Int.toNat_of_nonneg (by omega)
          exact_mod_cast h1
        have harg : a + (k : ℝ) * δ - ((((k : ℤ) - z).toNat : ℕ) : ℝ) * δ
            = a + (z : ℝ) * δ := by rw [hcast]; ring
        rw [harg]; exact hpred
    rw [Finset.sum_congr rfl hcell, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
      nsmul_eq_mul]
  have hact_nn : ∀ k, 0 ≤ activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) := fun k => by
    unfold activeCellDur; split_ifs <;> linarith
  calc (m_step : ℝ) * δ * (S.card : ℝ)
      = ∑ _i ∈ S, (m_step : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ S, ∑ k ∈ blk i, activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) :=
        Finset.sum_le_sum hterm
    _ = ∑ k ∈ S.biUnion blk, activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ k ∈ Finset.range (N + m_step - 1),
          activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hact_nn k

/-- Block-grouped finite-horizon 1D episode `realLindley` tail bound (`epLindleyTail`). -/
def epLindleyTail (e : TwoPhaseEpisodes) (δ stepHi c w A₀ : ℝ)
    (m_step s_shift K : ℕ) {nBlk : ℕ} (blkLo blkHi : Fin nBlk → ℕ)
    (z : ℝ) (N_ab kmax : ℕ) : ℝ :=
  if z < 0 then 1
  else min 1 (
    actPotPlusPaddedTail e δ (s_shift + m_step)
      (Nat.floor (((K - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
      ((m_step : ℝ) * δ / w * (z + (K : ℝ) * c - A₀)) N_ab kmax
    + ∑ b : Fin nBlk,
      actPotPlusPaddedTail e δ (s_shift + m_step)
        (Nat.floor (((blkHi b - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
        ((m_step : ℝ) * δ / w * (z + ((blkLo b - 1 : ℕ) : ℝ) * c)) N_ab kmax)

theorem epLindleyTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {δ : ℝ} (hδ : 0 < δ)
    (stepHi c w A₀ : ℝ) (m_step s_shift K : ℕ) {nBlk : ℕ} (blkLo blkHi : Fin nBlk → ℕ)
    (z : ℝ) (N_ab kmax : ℕ) :
    0 ≤ epLindleyTail e δ stepHi c w A₀ m_step s_shift K blkLo blkHi z N_ab kmax := by
  unfold epLindleyTail
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (add_nonneg (actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _)
      (Finset.sum_nonneg fun _ _ => actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _))

open Classical in
private theorem ep_window_card_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P)
    {u_lo u_hi : ℕ → Time} {stepLo stepHi δ w : ℝ} (hstepLo : 0 < stepLo) (hδ : 0 < δ)
    (hw : 0 < w) {m_step s_shift K R : ℕ} (hm : 1 ≤ m_step) (hmδ : (m_step : ℝ) * δ ≤ stepLo)
    (hR1 : 1 ≤ R) (hRK : R ≤ K)
    (hu_win : ∀ i < K, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ (s_shift : ℝ) * δ)
    (hu_step : ∀ i, i + 1 < K → stepLo ≤ u_hi (i + 1) - u_hi i ∧ u_hi (i + 1) - u_hi i ≤ stepHi)
    (thr : ℝ) {N_ab : ℕ} (hN : 1 ≤ N_ab) (kmax : ℕ) :
    P {ω | thr < w * (((Finset.Ico (K - R) K).filter fun i =>
        ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)}
      ≤ ENNReal.ofReal (actPotPlusPaddedTail e δ (s_shift + m_step)
          (Nat.floor (((R - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
          ((m_step : ℝ) * δ / w * thr) N_ab kmax) := by
  have hu_diff : ∀ i j, i ≤ j → j < K →
      ((j - i : ℕ) : ℝ) * stepLo ≤ u_hi j - u_hi i
        ∧ u_hi j - u_hi i ≤ ((j - i : ℕ) : ℝ) * stepHi := by
    intro i j hij hjK
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; simp
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · simp
      · have him : i ≤ m := by omega
        obtain ⟨h1, h2⟩ := ih him (by omega)
        obtain ⟨hs1, hs2⟩ := hu_step m hjK
        have hsub : ((m + 1 - i : ℕ) : ℝ) = ((m - i : ℕ) : ℝ) + 1 := by
          have : m + 1 - i = (m - i) + 1 := by omega
          rw [this]; push_cast; rfl
        rw [hsub]; constructor <;> nlinarith
  set a : Time := u_hi (K - R)
  set N_cells : ℕ := Nat.floor (((R - 1 : ℕ) : ℝ) * stepHi / δ) + 1
  have hM_eq : N_cells + m_step - 1 = Nat.floor (((R - 1 : ℕ) : ℝ) * stepHi / δ) + m_step := by
    dsimp only [N_cells]; omega
  have hcov : {ω | thr < w * (((Finset.Ico (K - R) K).filter fun i =>
        ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)}
      ⊆ {ω | (m_step : ℝ) * δ / w * thr
          < actPot (X ω) δ (s_shift + m_step) a
            + ∑ k ∈ Finset.range (N_cells + m_step - 1),
                paddedIncK (X ω) δ (s_shift + m_step + 1) (a + (k : ℝ) * δ)} := by
    intro ω hω
    let S := (Finset.Ico (K - R) K).filter fun i => ¬ cleanPast (X ω) u_lo u_hi i
    have hcard := card_shifted_spaced_active_of_cleanPast (hX.monotone ω) (hX.rightContinuous ω)
      hδ hm (a := a) (N := N_cells) (S := S) (u_lo := u_lo) (u_hi := u_hi)
      (fun i hi => by
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
        obtain ⟨hd1, hd2⟩ := hu_diff (K - R) i hi1 hi2
        have hdiff_le : ((i - (K - R) : ℕ) : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : i - (K - R) ≤ R - 1)
        have hlt_N : ((R - 1 : ℕ) : ℝ) * stepHi < (N_cells : ℝ) * δ := by
          have := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (((R - 1 : ℕ) : ℝ) * stepHi / δ))
          dsimp only [N_cells]; push_cast; linarith
        have hnn_lo : 0 ≤ ((i - (K - R) : ℕ) : ℝ) * stepLo := by positivity
        refine ⟨by dsimp only [a]; linarith, ?_⟩
        dsimp only [a]
        rcases eq_or_lt_of_le (show 0 ≤ (R - 1 : ℕ) from Nat.zero_le _) with hR0 | hR_pos
        · have hi_eq : i = K - R := by omega
          subst hi_eq; linarith [show (0 : ℝ) < (N_cells : ℝ) * δ by positivity]
        · have hsh_nn : 0 ≤ stepHi := by
            have := hu_step (K - R) (by omega); linarith
          nlinarith [mul_le_mul_of_nonneg_right hdiff_le hsh_nn])
      (fun i hi => hu_win i (Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1).2)
      (fun i hi => (Finset.mem_filter.1 hi).2)
      (fun i hi j hj hne => by
        have hiK := (Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1).2
        have hjK := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2
        rcases lt_or_gt_of_ne hne with hij | hji
        · have hd := (hu_diff i j hij.le hjK).1
          have h1 : (1 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - i)
          rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]; nlinarith
        · have hd := (hu_diff j i hji.le hiK).1
          have h1 : (1 : ℝ) ≤ ((i - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - j)
          rw [abs_of_nonneg (by nlinarith)]; nlinarith)
    have hsum := activeCellDur_sum_le (hX.monotone ω) (hX.rightContinuous ω) a hδ
      (s_shift + m_step) (N_cells + m_step - 1)
    have hmul_pos : 0 < (m_step : ℝ) * δ / w := by positivity
    have hlt := mul_lt_mul_of_pos_left hω hmul_pos
    have hsimp : (m_step : ℝ) * δ / w * (w * (S.card : ℝ)) = (m_step : ℝ) * δ * (S.card : ℝ) := by
      field_simp [hw.ne']
    rw [hsimp] at hlt
    change (m_step : ℝ) * δ / w * thr < _
    linarith
  refine (measure_mono hcov).trans ?_
  rw [hM_eq]
  exact measure_actPot_add_paddedIncK_gt_le hv hX a hδ (s_shift + m_step) _ _ hN kmax

open Classical in
/-- **Block-grouped 1D episode `realLindley` tail bound (`measure_ep_realLindley_tail_le`):**
bounds `P {ω | z < realLindley A₀ c B (cleanPast (X ω) u_lo u_hi) (if cleanPast then 0 else a) K}`
by `ENNReal.ofReal (epLindleyTail ...)`, covering all `K : ℕ` (including `K = 0`). -/
theorem measure_ep_realLindley_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P)
    {u_lo u_hi : ℕ → Time} {stepLo stepHi δ A₀ c B a_step : ℝ}
    (hstepLo : 0 < stepLo) (hδ : 0 < δ) (hA0 : 0 ≤ A₀) (hc0 : 0 ≤ c) (hcB : c ≤ B)
    (ha0 : 0 ≤ a_step) (hw : 0 < B + a_step)
    {m_step s_shift K : ℕ} (hm : 1 ≤ m_step) (hmδ : (m_step : ℝ) * δ ≤ stepLo)
    (hu_win : ∀ i < K, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ (s_shift : ℝ) * δ)
    (hu_step : ∀ i, i + 1 < K → stepLo ≤ u_hi (i + 1) - u_hi i ∧ u_hi (i + 1) - u_hi i ≤ stepHi)
    {nBlk : ℕ} {blkLo blkHi : Fin nBlk → ℕ}
    (hblk_lo : ∀ b, 1 ≤ blkLo b) (hblk_le : ∀ b, blkLo b ≤ blkHi b)
    (hblk_hi : ∀ b, blkHi b ≤ K)
    (hblk_cov : ∀ m, 1 ≤ m → m ≤ K → ∃ b : Fin nBlk, blkLo b ≤ m ∧ m ≤ blkHi b)
    (z : ℝ) {N_ab : ℕ} (hN : 1 ≤ N_ab) (kmax : ℕ) :
    P {ω | z < realLindley A₀ c B (cleanPast (X ω) u_lo u_hi)
        (fun i => if cleanPast (X ω) u_lo u_hi i then 0 else a_step) K}
      ≤ ENNReal.ofReal (epLindleyTail e δ stepHi c (B + a_step) A₀ m_step s_shift K
          blkLo blkHi z N_ab kmax) := by
  unfold epLindleyTail
  by_cases hz : z < 0
  · rw [ite_eq_left hz, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hz, ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have hz0 : 0 ≤ z := not_lt.1 hz
  set w : ℝ := B + a_step
  let Q : Ω → ℝ := fun ω => realLindley A₀ c B (cleanPast (X ω) u_lo u_hi)
    (fun i => if cleanPast (X ω) u_lo u_hi i then 0 else a_step) K
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · by_cases hzA : z < A₀
    · have hneg : (m_step : ℝ) * δ / w * (z + ((0 : ℕ) : ℝ) * c - A₀) < 0 := by
        have hpos : 0 < (m_step : ℝ) * δ / w := by positivity
        nlinarith
      have h1 : actPotPlusPaddedTail e δ (s_shift + m_step)
          (Nat.floor (((0 - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
          ((m_step : ℝ) * δ / w * (z + ((0 : ℕ) : ℝ) * c - A₀)) N_ab kmax = 1 := by
        unfold actPotPlusPaddedTail; rw [ite_eq_left hneg]
      have hsum_nn : 0 ≤ ∑ b : Fin nBlk, actPotPlusPaddedTail e δ (s_shift + m_step)
          (Nat.floor (((blkHi b - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
          ((m_step : ℝ) * δ / w * (z + ((blkLo b - 1 : ℕ) : ℝ) * c)) N_ab kmax :=
        Finset.sum_nonneg fun _ _ => actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _
      rw [h1]
      exact prob_le_one.trans
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
    · have hemp : {ω | z < Q ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Q,
          realLindley, max_eq_right hA0]; exact not_lt.1 hzA
      rw [hemp, measure_empty]; exact bot_le
  · let E_init : Set Ω := {ω | z + (K : ℝ) * c - A₀
        < w * (((Finset.Ico (K - K) K).filter fun i => ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)}
    let E_blk : Fin nBlk → Set Ω := fun b => {ω | z + ((blkLo b - 1 : ℕ) : ℝ) * c
        < w * (((Finset.Ico (K - blkHi b) K).filter fun i =>
            ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)}
    have hcov : {ω | z < Q ω} ⊆ E_init ∪ ⋃ b : Fin nBlk, E_blk b := by
      intro ω hω
      have hXnn : ∀ n, 0 ≤ if cleanPast (X ω) u_lo u_hi n then 0 else a_step := fun n => by
        split_ifs <;> linarith
      have hstep_eq : ∀ s : Finset ℕ,
          ∑ i ∈ s, ((if cleanPast (X ω) u_lo u_hi i then 0 else B)
            + (if cleanPast (X ω) u_lo u_hi i then 0 else a_step))
          = w * ((s.filter fun i => ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ) := fun s => by
        have hterm : ∀ i, (if cleanPast (X ω) u_lo u_hi i then 0 else B)
            + (if cleanPast (X ω) u_lo u_hi i then 0 else a_step)
            = if ¬ cleanPast (X ω) u_lo u_hi i then w else 0 := fun i => by
          by_cases h : cleanPast (X ω) u_lo u_hi i <;> simp [h, w]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
      rcases realLindley_unroll hA0 hc0 hcB (cleanPast (X ω) u_lo u_hi) hXnn K with
        h0 | hinit | ⟨m, hm1, hmK, hrec⟩
      · exfalso; change z < Q ω at hω; dsimp only [Q] at hω; linarith
      · left
        have hIco : Finset.range K = Finset.Ico (K - K) K := by
          rw [Nat.sub_self, Nat.Ico_zero_eq_range]
        rw [hIco, hstep_eq] at hinit
        change z + (K : ℝ) * c - A₀ < _
        change z < Q ω at hω; dsimp only [Q] at hω; linarith
      · right
        obtain ⟨b, hb1, hb2⟩ := hblk_cov m hm1 hmK
        refine Set.mem_iUnion.2 ⟨b, ?_⟩
        rw [hstep_eq] at hrec
        have hsub_s : (Finset.Ico (K - m) K).filter (fun i => ¬ cleanPast (X ω) u_lo u_hi i)
            ⊆ (Finset.Ico (K - blkHi b) K).filter (fun i => ¬ cleanPast (X ω) u_lo u_hi i) :=
          Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left (by omega))
        have hcard_le : (((Finset.Ico (K - m) K).filter fun i =>
              ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)
            ≤ (((Finset.Ico (K - blkHi b) K).filter fun i =>
              ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ) :=
          by exact_mod_cast Finset.card_le_card hsub_s
        have hLb_le : ((blkLo b - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : blkLo b - 1 ≤ m - 1)
        change z + ((blkLo b - 1 : ℕ) : ℝ) * c < _
        change z < Q ω at hω; dsimp only [Q] at hω; nlinarith
    have hP_init := ep_window_card_tail_le hv hX hstepLo hδ hw hm hmδ hK_pos le_rfl hu_win
      hu_step (z + (K : ℝ) * c - A₀) hN kmax
    have hP_blk : ∀ b : Fin nBlk, P (E_blk b)
        ≤ ENNReal.ofReal (actPotPlusPaddedTail e δ (s_shift + m_step)
            (Nat.floor (((blkHi b - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
            ((m_step : ℝ) * δ / w * (z + ((blkLo b - 1 : ℕ) : ℝ) * c)) N_ab kmax) := fun b =>
      ep_window_card_tail_le hv hX hstepLo hδ hw hm hmδ
        ((hblk_lo b).trans (hblk_le b)) (hblk_hi b) hu_win hu_step
        (z + ((blkLo b - 1 : ℕ) : ℝ) * c) hN kmax
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hP_init ((measure_iUnion_fintype_le P E_blk).trans
      (Finset.sum_le_sum fun b _ => hP_blk b))).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _),
      ← ENNReal.ofReal_add (actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ => actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _)]

/-! ### Section 2B — Age-Aware `lastZero` Dichotomy & Coupled Queue Tail -/

private theorem backlogM_pos_on_Icc_imp_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {u₀ W : Time} (hW : 0 ≤ W) (hall : ∀ r ∈ Set.Icc (u₀ - W) u₀, 0 < backlogM X r) :
    W ≤ backlogM X (u₀ - W) + (X u₀ - X (u₀ - W)) := by
  by_contra hlt; push Not at hlt
  let g : Time → ℝ := fun z => X z - z
  set m_pre := g (u₀ - W) - backlogM X (u₀ - W)
  have hgu0_lt : g u₀ < m_pre := by dsimp only [m_pre, g]; linarith
  set c := (g u₀ + m_pre) / 2
  have hc_gt : g u₀ < c := by dsimp only [c]; linarith
  have hc_lt : c < m_pre := by dsimp only [c]; linarith
  let S : Set Time := {z ∈ Set.Icc (u₀ - W) u₀ | g z ≤ c}
  have hu0S : u₀ ∈ S := ⟨⟨by linarith, le_rfl⟩, hc_gt.le⟩
  have hS_bdd : BddBelow S := ⟨u₀ - W, fun z hz => hz.1.1⟩
  set zc := sInf S
  have hzc_ge : u₀ - W ≤ zc := le_csInf ⟨u₀, hu0S⟩ fun z hz => hz.1.1
  have hzc_le : zc ≤ u₀ := csInf_le hS_bdd hu0S
  have hgzc_le : g zc ≤ c := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hg_rc : ContinuousWithinAt g (Set.Ici zc) zc := (hright zc).sub continuousWithinAt_id
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 hg_rc ε hε
    obtain ⟨z, hzS, hz_lt⟩ := exists_lt_of_csInf_lt ⟨u₀, hu0S⟩ (show zc < zc + δ by linarith)
    have hz_ge : zc ≤ z := csInf_le hS_bdd hzS
    have hdist : dist z zc < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hclose := hδ hz_ge hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.1 hclose).1, hzS.2]
  have hle_u : ∀ u ≤ zc, g zc ≤ g u := fun u hu => by
    by_cases h1 : u ≤ u₀ - W
    · have hbl_le : X (u₀ - W) - X u - (u₀ - W - u) ≤ backlogM X (u₀ - W) := by
        rw [← backlog_eq_backlogM hmono hright]
        exact le_csSup (htame.bddAbove hmono (u₀ - W)) ⟨u, h1, rfl⟩
      have hm_le_gu : m_pre ≤ g u := by dsimp only [m_pre, g]; linarith
      linarith
    · by_cases h2 : u = zc
      · rw [h2]
      · have hu_lt : u < zc := lt_of_le_of_ne hu h2
        have hu_notS : u ∉ S := fun huS => not_le_of_gt hu_lt (csInf_le hS_bdd huS)
        have hgu_gt : c < g u := by
          by_contra hle; push Not at hle
          exact hu_notS ⟨⟨(not_le.1 h1).le, hu.trans hzc_le⟩, hle⟩
        linarith
  have hbl_zc : backlogM X zc ≤ 0 := by
    have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
    rw [backlogM_eq_iSup hright]
    refine ciSup_le fun q => ?_
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
    have h1 := hle_u (zc - (q.1 : ℝ)) (by linarith)
    dsimp only [g] at h1; linarith
  linarith [hall zc ⟨hzc_ge, hzc_le⟩]

private theorem inc_ge_dur_of_no_zero_after_p1 {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {r r_star v : Time} (hrr : r ≤ r_star) (hrv : r_star ≤ v) (hbl_r : backlogM X r = 0)
    (hpos : ∀ w ∈ Set.Ioc r_star v, 0 < backlogM X w) :
    v - r_star ≤ X v - X r := by
  by_contra hlt; push Not at hlt
  let g : Time → ℝ := fun z => X z - z
  set bnd := g r - (r_star - r)
  have hgv_lt : g v < bnd := by dsimp only [bnd, g]; linarith
  set c : ℝ := (g v + bnd) / 2
  have hc_gt : g v < c := by dsimp only [c]; linarith
  have hc_lt : c < bnd := by dsimp only [c]; linarith
  let S : Set Time := {z ∈ Set.Icc r_star v | g z ≤ c}
  have hvS : v ∈ S := ⟨⟨hrv, le_rfl⟩, hc_gt.le⟩
  have hS_bdd : BddBelow S := ⟨r_star, fun z hz => hz.1.1⟩
  set zc := sInf S
  have hzc_ge : r_star ≤ zc := le_csInf ⟨v, hvS⟩ fun z hz => hz.1.1
  have hzc_le : zc ≤ v := csInf_le hS_bdd hvS
  have hgzc_le : g zc ≤ c := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hg_rc : ContinuousWithinAt g (Set.Ici zc) zc := (hright zc).sub continuousWithinAt_id
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 hg_rc ε hε
    obtain ⟨z, hzS, hz_lt⟩ := exists_lt_of_csInf_lt ⟨v, hvS⟩ (show zc < zc + δ by linarith)
    have hz_ge : zc ≤ z := csInf_le hS_bdd hzS
    have hdist : dist z zc < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hclose := hδ hz_ge hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.1 hclose).1, hzS.2]
  have hle_pre : ∀ u ≤ r_star, bnd ≤ g u := fun u hu => by
    by_cases h1 : u ≤ r
    · have hbl0 : X r - X u - (r - u) ≤ 0 := by
        rw [← hbl_r, ← backlog_eq_backlogM hmono hright]
        exact le_csSup (htame.bddAbove hmono r) ⟨u, h1, rfl⟩
      dsimp only [bnd, g]; linarith
    · have hXr : X r ≤ X u := hmono (le_of_not_ge h1)
      dsimp only [bnd, g]; linarith
  have hzc_gt : r_star < zc := lt_of_le_of_ne hzc_ge fun h => by
    have h1 := hle_pre r_star le_rfl; rw [← h] at hgzc_le; linarith
  have hle_u : ∀ u ≤ zc, g zc ≤ g u := fun u hu => by
    by_cases h1 : u ≤ r_star
    · linarith [hle_pre u h1]
    · by_cases h2 : u = zc
      · rw [h2]
      · have hu_lt : u < zc := lt_of_le_of_ne hu h2
        have hu_notS : u ∉ S := fun huS => not_le_of_gt hu_lt (csInf_le hS_bdd huS)
        have hgu_gt : c < g u := by
          by_contra hle; push Not at hle
          exact hu_notS ⟨⟨(not_le.1 h1).le, hu.trans hzc_le⟩, hle⟩
        linarith
  have hbl_zc : backlogM X zc ≤ 0 := by
    have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
    rw [backlogM_eq_iSup hright]
    refine ciSup_le fun q => ?_
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
    have h1 := hle_u (zc - (q.1 : ℝ)) (by linarith)
    dsimp only [g] at h1; linarith
  linarith [hpos zc ⟨hzc_gt, hzc_le⟩]

/-- **Age-aware Last-Zero-Grid dichotomy (`lastZero_dichotomy_with_age`):**
if `e < backlogM X u₀` and `backlogM X` stays strictly positive on `[T_age, u₀]`, then either
the truncation branch holds or some bin `i < M` satisfies `u₀ - s (i + 1) ≤ T_age` alongside
the exact two-increment `lastZero` inequalities. -/
theorem lastZero_dichotomy_with_age {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {u₀ e T_age : Time} (he : 0 ≤ e) (hbl_gt : e < backlogM X u₀)
    (hpos_age : ∀ r ∈ Set.Icc T_age u₀, 0 < backlogM X r)
    {M : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_strict : ∀ i < M, s i < s (i + 1)) :
    s M ≤ backlogM X (u₀ - s M) + (X u₀ - X (u₀ - s M))
      ∨ ∃ i < M, u₀ - s (i + 1) ≤ T_age
          ∧ backlogM X u₀ ≤ X u₀ - X (u₀ - s (i + 1))
          ∧ 0 < X (u₀ - s i) - X (u₀ - s (i + 1))
          ∧ s i + e < X u₀ - X (u₀ - s (i + 1)) := by
  have hbl_pos : 0 < backlogM X u₀ := lt_of_le_of_lt he hbl_gt
  have hs_mono : ∀ i j, i ≤ j → j ≤ M → s i ≤ s j := by
    intro i j hij hjM
    induction hij with
    | refl => exact le_rfl
    | @step k hik ih => exact (ih (Nat.le_of_succ_le hjM)).trans (hs_strict k hjM).le
  have hsM_nn : 0 ≤ s M := hs0 ▸ hs_mono 0 M (Nat.zero_le M) le_rfl
  cases M with
  | zero =>
    left; rw [hs0, sub_zero, sub_self, add_zero]; exact hbl_pos.le
  | succ M' =>
    by_cases hall : ∀ r ∈ Set.Icc (u₀ - s (M' + 1)) u₀, 0 < backlogM X r
    · exact Or.inl (backlogM_pos_on_Icc_imp_le hmono hright htame hsM_nn hall)
    · right
      push Not at hall
      obtain ⟨r₀, hr₀_mem, hr₀_le⟩ := hall
      have hr₀_eq : backlogM X r₀ = 0 := le_antisymm hr₀_le (backlogM_nonneg hright r₀)
      let Z : Set Time := {r ∈ Set.Icc (u₀ - s (M' + 1)) u₀ | backlogM X r = 0}
      have hZ_ne : Z.Nonempty := ⟨r₀, hr₀_mem, hr₀_eq⟩
      have hZ_bdd : BddAbove Z := ⟨u₀, fun r hr => hr.1.2⟩
      set r_star := sSup Z
      have hr_lo : u₀ - s (M' + 1) ≤ r_star := hr₀_mem.1.trans (le_csSup hZ_bdd ⟨hr₀_mem, hr₀_eq⟩)
      have hr_hi : r_star ≤ u₀ := csSup_le hZ_ne fun r hr => hr.1.2
      have hr_le_T : r_star ≤ T_age := csSup_le hZ_ne fun r hr => by
        by_contra hgt; push Not at hgt
        linarith [hpos_age r ⟨hgt.le, hr.1.2⟩, hr.2]
      have hpos_after : ∀ w ∈ Set.Ioc r_star u₀, 0 < backlogM X w := fun w hw => by
        by_contra hle; push Not at hle
        have hw0 : backlogM X w = 0 := le_antisymm hle (backlogM_nonneg hright w)
        linarith [le_csSup hZ_bdd ⟨⟨hr_lo.trans hw.1.le, hw.2⟩, hw0⟩, hw.1]
      have hex_u : ∃ u ≤ u₀, e < X u₀ - X u - (u₀ - u) := by
        have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
        rw [backlogM_eq_iSup hright] at hbl_gt
        obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup hbl_gt
        have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
        exact ⟨u₀ - (q.1 : ℝ), by linarith, by linarith⟩
      obtain ⟨u, hu_le, hu_gt⟩ := hex_u
      by_cases hrZ : r_star ∈ Z
      · have hr_lt_u0 : r_star < u₀ := lt_of_le_of_ne hr_hi fun h => by
          have := hrZ.2; rw [h] at this; linarith
        have hex_bin : ∃ i < M' + 1, s i < u₀ - r_star ∧ u₀ - r_star ≤ s (i + 1) := by
          have hbin : ∀ m, s 0 < u₀ - r_star → u₀ - r_star ≤ s m →
              ∃ i < m, s i < u₀ - r_star ∧ u₀ - r_star ≤ s (i + 1) := by
            intro m; induction m with
            | zero => intro h1 h2; linarith
            | succ k ih =>
              intro h1 h2
              by_cases hk : s k < u₀ - r_star
              · exact ⟨k, Nat.lt_succ_self k, hk, h2⟩
              · obtain ⟨i, hi, hlo, hhi⟩ := ih h1 (not_lt.1 hk)
                exact ⟨i, Nat.lt_succ_of_lt hi, hlo, hhi⟩
          exact hbin (M' + 1) (by rw [hs0]; linarith) (by linarith)
        obtain ⟨i, hiM, hsi_lt, hsi_ge⟩ := hex_bin
        set t_lo := u₀ - s (i + 1); set t_hi := u₀ - s i
        have htlo_le : t_lo ≤ r_star := by dsimp only [t_lo]; linarith
        have hthi_le_u0 : t_hi ≤ u₀ := by
          have := hs0 ▸ hs_mono 0 i (Nat.zero_le i) hiM.le; dsimp only [t_hi]; linarith
        have hinc_thi : t_hi - r_star ≤ X t_hi - X r_star :=
          inc_ge_dur_of_no_zero_after_p1 hmono hright htame le_rfl (by dsimp only [t_hi]; linarith)
            hrZ.2 (fun w hw => hpos_after w ⟨hw.1, hw.2.trans hthi_le_u0⟩)
        have hbl_u0 : backlogM X u₀ ≤ X u₀ - X t_lo := by
          have h1 := backlogM_le_add_inc hmono hright htame hr_hi le_rfl
          rw [hrZ.2, zero_add] at h1; linarith [hmono htlo_le]
        refine ⟨i, hiM, htlo_le.trans hr_le_T, hbl_u0, by linarith [hmono htlo_le], ?_⟩
        by_cases hur : u ≤ r_star
        · have hbl_r : X r_star - X u - (r_star - u) ≤ 0 := by
            rw [← hrZ.2, ← backlog_eq_backlogM hmono hright]
            exact le_csSup (htame.bddAbove hmono r_star) ⟨u, hur, rfl⟩
          linarith [hmono htlo_le]
        · have hinc_u : u - r_star ≤ X u - X r_star :=
            inc_ge_dur_of_no_zero_after_p1 hmono hright htame le_rfl (not_le.1 hur).le hrZ.2
              (fun w hw => hpos_after w ⟨hw.1, hw.2.trans hu_le⟩)
          linarith [hmono htlo_le]
      · have hr_pos : 0 < backlogM X r_star := by
          by_contra hle; push Not at hle
          exact hrZ ⟨⟨hr_lo, hr_hi⟩, le_antisymm hle (backlogM_nonneg hright r_star)⟩
        have hex_bin : ∃ i < M' + 1, s i ≤ u₀ - r_star ∧ u₀ - r_star < s (i + 1) := by
          have hbin : ∀ m, s 0 ≤ u₀ - r_star → u₀ - r_star < s m →
              ∃ i < m, s i ≤ u₀ - r_star ∧ u₀ - r_star < s (i + 1) := by
            intro m; induction m with
            | zero => intro h1 h2; linarith
            | succ k ih =>
              intro h1 h2
              by_cases hk : s k ≤ u₀ - r_star
              · exact ⟨k, Nat.lt_succ_self k, hk, h2⟩
              · obtain ⟨i, hi, hlo, hhi⟩ := ih h1 (not_le.1 hk)
                exact ⟨i, Nat.lt_succ_of_lt hi, hlo, hhi⟩
          exact hbin (M' + 1) (by rw [hs0]; linarith) (by
            have hr0_lt : r₀ < r_star := lt_of_le_of_ne (le_csSup hZ_bdd ⟨hr₀_mem, hr₀_eq⟩)
              fun h => hrZ (h ▸ ⟨hr₀_mem, hr₀_eq⟩)
            linarith [hr₀_mem.1])
        obtain ⟨i, hiM, hsi_le, hsi_gt⟩ := hex_bin
        set t_lo := u₀ - s (i + 1); set t_hi := u₀ - s i
        have htlo_lt : t_lo < r_star := by dsimp only [t_lo]; linarith
        have hr_le_thi : r_star ≤ t_hi := by dsimp only [t_hi]; linarith
        obtain ⟨r₁, hr₁Z, hr₁_gt⟩ := exists_lt_of_lt_csSup hZ_ne htlo_lt
        have hr₁_le : r₁ ≤ r_star := le_csSup hZ_bdd hr₁Z
        have hinc1_pos : 0 < X t_hi - X t_lo := by
          by_contra hle; push Not at hle
          have hXeq : X r_star = X r₁ := le_antisymm
            ((hmono hr_le_thi).trans (by linarith [hmono hr₁_gt.le])) (hmono hr₁_le)
          have hbl_r := backlogM_add_le hmono hright r₁ (sub_nonneg.2 hr₁_le)
          have heq : r₁ + (r_star - r₁) = r_star := by ring
          rw [heq, hr₁Z.2, hXeq, sub_self, zero_add] at hbl_r
          have hmax : max (0 : ℝ) (0 - (r_star - r₁)) = 0 := max_eq_left (by linarith)
          linarith
        have hbl_u0 : backlogM X u₀ ≤ X u₀ - X t_lo := by
          have h1 := backlogM_le_add_inc hmono hright htame (hr₁_le.trans hr_hi) le_rfl
          rw [hr₁Z.2, zero_add] at h1; linarith [hmono hr₁_gt.le]
        refine ⟨i, hiM, htlo_lt.le.trans hr_le_T, hbl_u0, hinc1_pos, ?_⟩
        by_cases hur₁ : u ≤ r₁
        · have hbl_r1 : X r₁ - X u - (r₁ - u) ≤ 0 := by
            rw [← hr₁Z.2, ← backlog_eq_backlogM hmono hright]
            exact le_csSup (htame.bddAbove hmono r₁) ⟨u, hur₁, rfl⟩
          linarith [hmono hr₁_gt.le]
        · by_cases hur : u ≤ r_star
          · have hgt_u : s i + e < X u₀ - X r₁ := by
              have hXr1 : X r₁ ≤ X u := hmono (not_le.1 hur₁).le
              linarith
            linarith [hmono hr₁_gt.le]
          · have hinc_u : u - r_star ≤ X u - X r₁ :=
              inc_ge_dur_of_no_zero_after_p1 hmono hright htame hr₁_le (not_le.1 hur).le hr₁Z.2
                (fun w hw => hpos_after w ⟨hw.1, hw.2.trans hu_le⟩)
            linarith [hmono hr₁_gt.le]

/-- Deterministic-anchor `hpjWindowTail` bound on `backlogM X t₀ + (X (t₀ + W) - X t₀) > y`. -/
theorem measure_backlogM_add_inc_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P) (t₀ : Time)
    {W y : ℝ} (hW : 0 ≤ W) (hy : 0 ≤ y) {m_grid N_ab : ℕ} (hm : 0 < m_grid)
    (hN : 1 ≤ N_ab) (kmax : ℕ) :
    P {ω | y < backlogM (X ω) t₀ + (X ω (t₀ + W) - X ω t₀)}
      ≤ ENNReal.ofReal (hpjWindowTail e m_grid N_ab kmax W y) := by
  have hlast := uniformGridPts_last hm y
  have hinc_le : ∀ z, P {ω | z < X ω (t₀ + W) - X ω t₀}
      ≤ ENNReal.ofReal (twoPhasePoisTail e W z N_ab kmax) := fun z => by
    have hlaw := hX.law t₀ (t₀ + W) (by linarith)
    have hsub_eq : t₀ + W - t₀ = W := by ring
    rw [hsub_eq] at hlaw
    have hpre : P {ω | z < X ω (t₀ + W) - X ω t₀}
        = (P.map (fun ω => X ω (t₀ + W) - X ω t₀)) (Set.Ioi z) :=
      (Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi).symm
    rw [hpre, hlaw.map_eq]
    exact pauseLaw_twoPhase_Ioi_le hv hW z hN kmax
  have hstep := measure_add_gt_le_staircase (P := P) (m := m_grid)
    (U := fun ω => backlogM (X ω) t₀) (V := fun ω => X ω (t₀ + W) - X ω t₀)
    (tU := fun z => min e.load (e.longer (fun u => Real.exp (-u)) z))
    (tV := fun z => twoPhasePoisTail e W z N_ab kmax)
    (a := uniformGridPts m_grid y) (uniformGridPts_zero m_grid y) (uniformGridPts_mono hy)
    (fun _ hz => le_min hv.load_nonneg (hv.longer_nonneg (fun _ _ => le_rfl) hz))
    (fun _ _ => twoPhasePoisTail_nonneg hv N_ab kmax)
    (fun z hz => by
      rw [ENNReal.ofReal_min]
      refine le_min ?_ (hv.measure_gt_le (fun _ _ => le_rfl) hX t₀ hz)
      exact (measure_mono fun ω hω => lt_of_le_of_lt hz hω).trans (hv.measure_pos_le hX t₀))
    (fun z _ => hinc_le z)
    (fun k => by
      have hind_inc := indepFun_backlogM_later_increment hX (t := t₀) (u := t₀) le_rfl hW
      change P (((fun ω => backlogM (X ω) t₀) ⁻¹' Set.Ioi _)
          ∩ ((fun ω => X ω (t₀ + W) - X ω t₀) ⁻¹' Set.Ioi _)) ≤ _
      rw [hind_inc.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi]
      exact mul_le_mul' le_rfl (hinc_le _))
  simpa only [hlast, hpjWindowTail, staircaseStep] using hstep

theorem twoPhaseLastZeroTail_nonneg {lam_f μ_f lam_s μ_s s_lo w_bin u : ℝ}
    (hlf : 0 ≤ lam_f) (hls : 0 ≤ lam_s) (hμs : 0 < μ_s) (hμlt : μ_s < μ_f)
    (hslo : 0 ≤ s_lo) (hw : 0 < w_bin) (Nf Ns : ℕ) :
    0 ≤ twoPhaseLastZeroTail lam_f μ_f lam_s μ_s s_lo w_bin u Nf Ns := by
  unfold twoPhaseLastZeroTail; dsimp only
  have hshi : 0 < s_lo + w_bin := by linarith
  have hMf : 0 ≤ lam_f * (s_lo + w_bin) := mul_nonneg hlf hshi.le
  have hMs : 0 ≤ lam_s * (s_lo + w_bin) := mul_nonneg hls hshi.le
  have hr0 : 0 ≤ s_lo / (s_lo + w_bin) := div_nonneg hslo hshi.le
  have hr1 : s_lo / (s_lo + w_bin) ≤ 1 := (div_le_one hshi).2 (by linarith)
  have htail_nn : ∀ {M : ℝ} (hM : 0 ≤ M) (N : ℕ),
      0 ≤ 1 - ∑ n ∈ Finset.range (N + 1), Real.exp (-M) * M ^ n / (n.factorial : ℝ) := by
    intro M hM N
    have hsum : ∑ n ∈ Finset.range (N + 1), Real.exp (-M) * M ^ n / (n.factorial : ℝ)
        = Real.exp (-M) * ∑ n ∈ Finset.range (N + 1), M ^ n / (n.factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsum]
    have hle := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hM (N + 1))
      (Real.exp_pos (-M)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hle; linarith
  refine le_min zero_le_one (add_nonneg (add_nonneg ?_ (htail_nn hMf Nf)) (htail_nn hMs Ns))
  refine Finset.sum_nonneg fun nf _ => Finset.sum_nonneg fun ns _ => ?_
  have h1mr : 0 ≤ 1 - (s_lo / (s_lo + w_bin)) ^ (nf + ns) :=
    sub_nonneg.2 (pow_le_one₀ hr0 hr1)
  have hm_nn : 0 ≤ min 1 (erlangTail nf μ_f u + (μ_f / (μ_f - μ_s)) ^ nf * erlangTail ns μ_s u) :=
    le_min zero_le_one (add_nonneg (erlangTail_nonneg (hμs.trans hμlt).le)
      (mul_nonneg (pow_nonneg (div_nonneg (hμs.trans hμlt).le (by linarith)) nf)
        (erlangTail_nonneg hμs.le)))
  have hpwf : 0 ≤ Real.exp (-(lam_f * (s_lo + w_bin))) * (lam_f * (s_lo + w_bin)) ^ nf
      / (nf.factorial : ℝ) := by positivity
  have hpws : 0 ≤ Real.exp (-(lam_s * (s_lo + w_bin))) * (lam_s * (s_lo + w_bin)) ^ ns
      / (ns.factorial : ℝ) := by positivity
  positivity

/-- Closed-form coupled `lastZero` + pre-cut `realLindley` + pure-delay age tail bound. -/
def lastZeroCoupledTail (e : TwoPhaseEpisodes) (M : ℕ) (s : ℕ → ℝ) (s_trunc e_thresh : ℝ)
    (δ stepHi c w A₀ : ℝ) (m_step s_shift K : ℕ) (k_cut : Fin M → ℕ) (f_age : Fin M → ℝ)
    (nBlk_i : Fin M → ℕ) (blkLo_i blkHi_i : ∀ i : Fin M, Fin (nBlk_i i) → ℕ)
    (z : ℝ) (m_grid N_ab kmax Nf Ns : ℕ) : ℝ :=
  min 1 (hpjWindowTail e m_grid N_ab kmax (s M) s_trunc
    + ∑ i : Fin M,
        twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
          ((1 - e.weight) * e.rate) e.rate₂ (s i.1) (s (i.1 + 1) - s i.1) (s i.1 + e_thresh) Nf Ns
        * epLindleyTail e δ stepHi c w A₀ m_step s_shift (K - k_cut i)
            (blkLo_i i) (blkHi_i i)
            (z - f_age i - (k_cut i : ℝ) * (w - c)) N_ab kmax)

theorem lastZeroCoupledTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (hμlt : e.rate₂ < e.rate₁)
    {M : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_strict : ∀ i < M, s i < s (i + 1))
    {s_trunc : ℝ} (hstr0 : 0 ≤ s_trunc) (e_thresh : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (stepHi c w A₀ : ℝ) (m_step s_shift K : ℕ) (k_cut : Fin M → ℕ) (f_age : Fin M → ℝ)
    (nBlk_i : Fin M → ℕ) (blkLo_i blkHi_i : ∀ i : Fin M, Fin (nBlk_i i) → ℕ)
    (z : ℝ) (m_grid N_ab kmax Nf Ns : ℕ) :
    0 ≤ lastZeroCoupledTail e M s s_trunc e_thresh δ stepHi c w A₀ m_step s_shift K k_cut f_age
        nBlk_i blkLo_i blkHi_i z m_grid N_ab kmax Nf Ns := by
  have hs_nn : ∀ i ≤ M, 0 ≤ s i := by
    intro i hi
    induction i with
    | zero => rw [hs0]
    | succ k ih => exact (ih (Nat.le_of_succ_le hi)).trans (hs_strict k hi).le
  unfold lastZeroCoupledTail
  refine le_min zero_le_one (add_nonneg (hpjWindowTail_nonneg hv m_grid N_ab kmax (s M) hstr0)
    (Finset.sum_nonneg fun i _ => mul_nonneg ?_
      (epLindleyTail_nonneg hv hδ _ _ _ _ _ _ _ _ _ _ _ _)))
  exact twoPhaseLastZeroTail_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg)
    (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) hv.rate₂_pos hμlt
    (hs_nn i.1 i.2.le) (sub_pos.2 (hs_strict i.1 i.2)) Nf Ns

open Classical in
/-- **Coupled `lastZero` + pre-cut `realLindley` + pure-delay age tail
(`measure_lastZero_coupled_tail_le`):**
splits `{e_thresh < backlogM X u_anchor ∧ z < Q(K) + D_age}` via `lastZero_dichotomy_with_age`
into the truncation tail `hpjWindowTail` plus `M` independent bin products
`twoPhaseLastZeroTail * epLindleyTail` (using `indepFun_past_future_increments` at cut
`u_anchor - s (i + 1)`). -/
theorem measure_lastZero_coupled_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid) (hμlt : e.rate₂ < e.rate₁)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P)
    (hX_tame : ∀ᵐ ω ∂P, GenerativeWorld.Tame (X ω))
    (u_anchor : Time) {e_thresh : ℝ} (he : 0 ≤ e_thresh)
    {M : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_strict : ∀ i < M, s i < s (i + 1))
    {s_trunc : ℝ} (hstr0 : 0 ≤ s_trunc) (hstr_lt : s_trunc < s M)
    {u_lo u_hi : ℕ → Time} {stepLo stepHi δ A₀ c B a_step : ℝ}
    (hstepLo : 0 < stepLo) (hδ : 0 < δ) (hA0 : 0 ≤ A₀) (hc0 : 0 ≤ c) (hcB : c ≤ B)
    (ha0 : 0 ≤ a_step) (hw : 0 < B + a_step)
    {m_step s_shift K : ℕ} (hm : 1 ≤ m_step) (hmδ : (m_step : ℝ) * δ ≤ stepLo)
    (hu_win : ∀ i < K, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ (s_shift : ℝ) * δ)
    (hu_step : ∀ i, i + 1 < K → stepLo ≤ u_hi (i + 1) - u_hi i ∧ u_hi (i + 1) - u_hi i ≤ stepHi)
    {k_cut : Fin M → ℕ} (hcut_le : ∀ i, k_cut i ≤ K)
    (hcut_past : ∀ i : Fin M, ∀ j < K - k_cut i, u_hi j ≤ u_anchor - s (i.1 + 1))
    {D_age : Ω → ℝ} {f_age : Fin M → ℝ}
    (hD_age : ∀ ω, e_thresh < backlogM (X ω) u_anchor →
      ∃ T ≤ u_anchor, (∀ r ∈ Set.Icc T u_anchor, 0 < backlogM (X ω) r)
        ∧ ∀ i : Fin M, u_anchor - s (i.1 + 1) ≤ T → D_age ω ≤ f_age i)
    {nBlk_i : Fin M → ℕ} {blkLo_i blkHi_i : ∀ i : Fin M, Fin (nBlk_i i) → ℕ}
    (hblk_lo : ∀ i b, 1 ≤ blkLo_i i b) (hblk_le : ∀ i b, blkLo_i i b ≤ blkHi_i i b)
    (hblk_hi : ∀ i b, blkHi_i i b ≤ K - k_cut i)
    (hblk_cov : ∀ i m, 1 ≤ m → m ≤ K - k_cut i →
      ∃ b : Fin (nBlk_i i), blkLo_i i b ≤ m ∧ m ≤ blkHi_i i b)
    (z : ℝ) {m_grid N_ab : ℕ} (hm_grid : 0 < m_grid) (hN : 1 ≤ N_ab) (kmax Nf Ns : ℕ) :
    P {ω | e_thresh < backlogM (X ω) u_anchor
        ∧ z < realLindley A₀ c B (cleanPast (X ω) u_lo u_hi)
            (fun j => if cleanPast (X ω) u_lo u_hi j then 0 else a_step) K + D_age ω}
      ≤ ENNReal.ofReal (lastZeroCoupledTail e M s s_trunc e_thresh δ stepHi c (B + a_step) A₀
          m_step s_shift K k_cut f_age nBlk_i blkLo_i blkHi_i z m_grid N_ab kmax Nf Ns) := by
  have hs_nn : ∀ i ≤ M, 0 ≤ s i := by
    intro i hi
    induction i with
    | zero => rw [hs0]
    | succ k ih => exact (ih (Nat.le_of_succ_le hi)).trans (hs_strict k hi).le
  unfold lastZeroCoupledTail
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  let Qof : ℕ → Ω → ℝ := fun n ω =>
    realLindley A₀ c B (cleanPast (X ω) u_lo u_hi)
      (fun j => if cleanPast (X ω) u_lo u_hi j then 0 else a_step) n
  let E_trunc : Set Ω := {ω | s_trunc < backlogM (X ω) (u_anchor - s M)
      + (X ω u_anchor - X ω (u_anchor - s M))}
  let E_bin : Fin M → Set Ω := fun i =>
    {ω | 0 < X ω (u_anchor - s i.1) - X ω (u_anchor - s (i.1 + 1))
      ∧ s i.1 + e_thresh < X ω u_anchor - X ω (u_anchor - s (i.1 + 1))}
  let E_pre : Fin M → Set Ω := fun i =>
    {ω | z - f_age i - (k_cut i : ℝ) * (B + a_step - c) < Qof (K - k_cut i) ω}
  have hcov : {ω | e_thresh < backlogM (X ω) u_anchor ∧ z < Qof K ω + D_age ω}
      ≤ᵐ[P] E_trunc ∪ ⋃ i : Fin M, E_bin i ∩ E_pre i := by
    filter_upwards [hX_tame] with ω htame ⟨hbl, hz_lt⟩
    obtain ⟨T, hT_le, hpos_age, hD_le⟩ := hD_age ω hbl
    rcases lastZero_dichotomy_with_age (hX.monotone ω) (hX.rightContinuous ω) htame he hbl
        hpos_age hs0 hs_strict with htr | ⟨i, hiM, hi_age, -, hinc1, hinc2⟩
    · left; change s_trunc < _; linarith
    · right
      refine Set.mem_iUnion.2 ⟨⟨i, hiM⟩, ⟨hinc1, hinc2⟩, ?_⟩
      have hD_i := hD_le ⟨i, hiM⟩ hi_age
      have hQ_add := realLindley_add_le (A₀ := A₀) (c := c) (B := B) (xMax := a_step) hc0 hcB
        (cleanPast (X ω) u_lo u_hi)
        (X := fun j => if cleanPast (X ω) u_lo u_hi j then 0 else a_step)
        (fun j => by by_cases h : cleanPast (X ω) u_lo u_hi j <;> simp [h, ha0])
        (fun j => by by_cases h : cleanPast (X ω) u_lo u_hi j <;> simp [h, ha0])
        (K - k_cut ⟨i, hiM⟩) (k_cut ⟨i, hiM⟩)
      have hK_eq : K - k_cut ⟨i, hiM⟩ + k_cut ⟨i, hiM⟩ = K := Nat.sub_add_cancel (hcut_le ⟨i, hiM⟩)
      rw [hK_eq] at hQ_add
      change z - f_age ⟨i, hiM⟩ - (k_cut ⟨i, hiM⟩ : ℝ) * (B + a_step - c)
        < Qof (K - k_cut ⟨i, hiM⟩) ω
      dsimp only [Qof] at hz_lt ⊢
      linarith
  have hP_trunc : P E_trunc ≤ ENNReal.ofReal (hpjWindowTail e m_grid N_ab kmax (s M) s_trunc) := by
    have h1 := measure_backlogM_add_inc_gt_le hv hX (u_anchor - s M) (hs_nn M le_rfl) hstr0
      hm_grid hN kmax
    have heq : u_anchor - s M + s M = u_anchor := by ring
    simpa only [E_trunc, heq] using h1
  have hP_bin_inter : ∀ i : Fin M,
      P (E_bin i ∩ E_pre i)
        ≤ ENNReal.ofReal (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
            ((1 - e.weight) * e.rate) e.rate₂ (s i.1) (s (i.1 + 1) - s i.1)
            (s i.1 + e_thresh) Nf Ns
          * epLindleyTail e δ stepHi c (B + a_step) A₀ m_step s_shift (K - k_cut i)
              (blkLo_i i) (blkHi_i i)
              (z - f_age i - (k_cut i : ℝ) * (B + a_step - c)) N_ab kmax) := by
    intro i
    -- Independence of `Qof (K - k_cut i)` and `(Y₁, Y₂)` at cut `t_cut := u_anchor - s (i + 1)`.
    set K_i : ℕ := K - k_cut i
    set t_cut : Time := u_anchor - s (i.1 + 1)
    let ι₁ := (Fin K_i × {q : ℚ // 0 ≤ q}) ⊕ Fin K_i
    let a₁ : ι₁ → Time
      | Sum.inl (j, q) => u_lo j.1 - (q.1 : ℝ)
      | Sum.inr j => u_lo j.1
    let b₁ : ι₁ → Time
      | Sum.inl (j, _) => u_lo j.1
      | Sum.inr j => u_hi j.1
    have h₁ : ∀ idx : ι₁, a₁ idx ≤ b₁ idx ∧ b₁ idx ≤ t_cut := by
      rintro (⟨j, q⟩ | j)
      · have hjK : j.1 < K := lt_of_lt_of_le j.2 (Nat.sub_le K _)
        have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
        exact ⟨by dsimp only [a₁, b₁]; linarith,
          (hu_win j.1 hjK).1.trans (hcut_past i j.1 j.2)⟩
      · have hjK : j.1 < K := lt_of_lt_of_le j.2 (Nat.sub_le K _)
        exact ⟨(hu_win j.1 hjK).1, hcut_past i j.1 j.2⟩
    let a₂ : Fin 2 → Time
      | ⟨0, _⟩ => u_anchor - s (i.1 + 1)
      | ⟨1, _⟩ => u_anchor - s i.1
    let b₂ : Fin 2 → Time
      | ⟨0, _⟩ => u_anchor - s i.1
      | ⟨1, _⟩ => u_anchor
    have h₂ : ∀ idx : Fin 2, t_cut ≤ a₂ idx ∧ a₂ idx ≤ b₂ idx := fun idx => by
      fin_cases idx
      · exact ⟨le_rfl, by dsimp only [a₂, b₂]; linarith [hs_strict i.1 i.2]⟩
      · exact ⟨by dsimp only [t_cut, a₂]; linarith [hs_strict i.1 i.2],
          by dsimp only [a₂, b₂]; linarith [hs_nn i.1 i.2.le]⟩
    have hind := indepFun_past_future_increments hX t_cut a₁ b₁ a₂ b₂ h₁ h₂
    let clOf : (ι₁ → ℝ) → ℕ → Prop := fun g j =>
      if hj : j < K_i then
        (⨆ q : {q : ℚ // 0 ≤ q}, g (Sum.inl (⟨j, hj⟩, q)) - (q.1 : ℝ)) = 0
          ∧ g (Sum.inr ⟨j, hj⟩) = 0
      else True
    have hcl_m : ∀ j < K_i, MeasurableSet {g : ι₁ → ℝ | clOf g j} := fun j hj => by
      have heq : {g : ι₁ → ℝ | clOf g j}
          = {g : ι₁ → ℝ | (⨆ q : {q : ℚ // 0 ≤ q}, g (Sum.inl (⟨j, hj⟩, q)) - (q.1 : ℝ)) = 0}
            ∩ {g : ι₁ → ℝ | g (Sum.inr ⟨j, hj⟩) = 0} := by
        ext g; simp [clOf, hj]
      rw [heq]
      have hm1 : Measurable fun g : ι₁ → ℝ =>
          ⨆ q : {q : ℚ // 0 ≤ q}, g (Sum.inl ((⟨j, hj⟩ : Fin K_i), q)) - (q.1 : ℝ) :=
        Measurable.iSup fun q =>
          (measurable_pi_apply (Sum.inl ((⟨j, hj⟩ : Fin K_i), q) : ι₁)).sub_const _
      exact (measurableSet_eq_fun hm1 measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply (Sum.inr (⟨j, hj⟩ : Fin K_i) : ι₁))
          measurable_const)
    let φ₁ : (ι₁ → ℝ) → ℝ := fun g =>
      realLindley A₀ c B (clOf g) (fun j => if clOf g j then 0 else a_step) K_i
    have hφ₁_m : Measurable φ₁ := by
      have hstep_m : ∀ n ≤ K_i, Measurable fun g : ι₁ → ℝ =>
          realLindley A₀ c B (clOf g) (fun j => if clOf g j then 0 else a_step) n := by
        intro n; induction n with
        | zero => intro _; simp [realLindley, measurable_const]
        | succ k ih =>
          intro hk
          have ihk := ih (Nat.le_of_succ_le hk)
          have hcm := hcl_m k hk
          simp only [realLindley]
          refine ((measurable_const.max (ihk.sub (Measurable.ite hcm measurable_const
            measurable_const))).add (Measurable.ite hcm measurable_const measurable_const)).add
            (Measurable.ite hcm measurable_const measurable_const)
      exact hstep_m K_i le_rfl
    let φ₂ : (Fin 2 → ℝ) → ℝ × ℝ := fun g => (g 0, g 1)
    have hφ₂_m : Measurable φ₂ := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hQ_eq : Qof K_i = fun ω => φ₁ (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) := by
      funext ω
      have heq_n : ∀ n ≤ K_i, Qof n ω
          = realLindley A₀ c B (clOf (fun idx => X ω (b₁ idx) - X ω (a₁ idx)))
              (fun j => if clOf (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) j
                  then 0 else a_step) n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hcl_iff : cleanPast (X ω) u_lo u_hi k
              ↔ clOf (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) k := by
            unfold cleanPast; dsimp only [clOf]; rw [dite_eq_left (Nat.lt_of_succ_le hk)]
            have hbl := backlogM_eq_iSup (hX.rightContinuous ω) (u_lo k)
            rw [hbl]
          have ihk := ih (Nat.le_of_succ_le hk)
          dsimp only [Qof] at ihk ⊢
          rw [realLindley, realLindley, ihk]
          by_cases h : cleanPast (X ω) u_lo u_hi k
          · have h2 : clOf (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) k := hcl_iff.1 h
            simp only [h, h2, ↓reduceIte]
          · have h2 : ¬ clOf (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) k :=
              fun hc => h (hcl_iff.2 hc)
            simp only [h, h2, ↓reduceIte]
      exact heq_n K_i le_rfl
    let Y₁ : Ω → ℝ := fun ω => X ω (u_anchor - s i.1) - X ω (u_anchor - s (i.1 + 1))
    let Y₂ : Ω → ℝ := fun ω => X ω u_anchor - X ω (u_anchor - s i.1)
    have hind_pair : IndepFun (Qof K_i) (fun ω => (Y₁ ω, Y₂ ω)) P := by
      rw [hQ_eq]; exact hind.comp hφ₁_m hφ₂_m
    have hS_bin_m : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ s i.1 + e_thresh < p.1 + p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    have hE_bin_eq : E_bin i = (fun ω => (Y₁ ω, Y₂ ω)) ⁻¹'
        {p : ℝ × ℝ | 0 < p.1 ∧ s i.1 + e_thresh < p.1 + p.2} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_bin, Y₁, Y₂]
      have hadd : X ω (u_anchor - s i.1) - X ω (u_anchor - s (i.1 + 1))
          + (X ω u_anchor - X ω (u_anchor - s i.1))
          = X ω u_anchor - X ω (u_anchor - s (i.1 + 1)) := by ring
      rw [hadd]
    have hE_pre_eq : E_pre i = Qof K_i ⁻¹'
        Set.Ioi (z - f_age i - (k_cut i : ℝ) * (B + a_step - c)) := rfl
    rw [Set.inter_comm, hE_pre_eq, hE_bin_eq,
      hind_pair.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi hS_bin_m,
      ← hE_pre_eq, ← hE_bin_eq, mul_comm]
    -- Bound `P (E_bin i)` via `twoPhase_lastZero_bin_le` and `P (E_pre i)` via `epLindleyTail`.
    have hP_bin : P (E_bin i) ≤ ENNReal.ofReal (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
        ((1 - e.weight) * e.rate) e.rate₂ (s i.1) (s (i.1 + 1) - s i.1)
        (s i.1 + e_thresh) Nf Ns) := by
      have hY1_law := hX.law (u_anchor - s (i.1 + 1)) (u_anchor - s i.1)
        (by linarith [hs_strict i.1 i.2])
      have hY2_law := hX.law (u_anchor - s i.1) u_anchor (by linarith [hs_nn i.1 i.2.le])
      have hd1 : u_anchor - s i.1 - (u_anchor - s (i.1 + 1)) = s (i.1 + 1) - s i.1 := by ring
      have hd2 : u_anchor - (u_anchor - s i.1) = s i.1 := by ring
      rw [hd1] at hY1_law; rw [hd2] at hY2_law
      let ts3 : Fin 3 → Time
        | ⟨0, _⟩ => u_anchor - s (i.1 + 1)
        | ⟨1, _⟩ => u_anchor - s i.1
        | ⟨2, _⟩ => u_anchor
      have hts3_mono : Monotone ts3 := by
        intro x y hxy; fin_cases x <;> fin_cases y <;>
          simp only [ts3] at * <;> try exact le_rfl
        all_goals first
          | exact absurd hxy (by decide)
          | linarith [hs_strict i.1 i.2, hs_nn i.1 i.2.le]
      have hind12 : IndepFun Y₁ Y₂ P := by
        have hi := hX.increments 2 ts3 hts3_mono
        exact hi.indepFun (show (0 : Fin 2) ≠ 1 by decide)
      -- Push `(Y₁, Y₂)` forward to `Q12 := P.map (fun ω => (Y₁ ω, Y₂ ω))`.
      let Q12 := P.map (fun ω => (Y₁ ω, Y₂ ω))
      have hpair_aem : AEMeasurable (fun ω => (Y₁ ω, Y₂ ω)) P :=
        hY1_law.aemeasurable.prodMk hY2_law.aemeasurable
      have _ : IsProbabilityMeasure Q12 :=
        (Measure.isProbabilityMeasure_map_iff hpair_aem).2 inferInstance
      have hmap1 : Measure.map (Prod.fst : ℝ × ℝ → ℝ) Q12
          = pauseLaw (Real.toNNReal (e.rate * (s (i.1 + 1) - s i.1))) e.law := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair_aem]
        exact hY1_law.map_eq
      have hmap2 : Measure.map (Prod.snd : ℝ × ℝ → ℝ) Q12
          = pauseLaw (Real.toNNReal (e.rate * s i.1)) e.law := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair_aem]
        exact hY2_law.map_eq
      have hind_Q12 : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) Q12 := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro A B hA hB
        rw [Measure.map_apply_of_aemeasurable hpair_aem ((hA.preimage measurable_fst).inter
            (hB.preimage measurable_snd)),
          Measure.map_apply_of_aemeasurable hpair_aem (hA.preimage measurable_fst),
          Measure.map_apply_of_aemeasurable hpair_aem (hB.preimage measurable_snd)]
        exact (indepFun_iff_measure_inter_preimage_eq_mul.1 hind12) A B hA hB
      have hpush : P (E_bin i) = Q12 {p : ℝ × ℝ | 0 < p.1 ∧ s i.1 + e_thresh < p.1 + p.2} := by
        rw [hE_bin_eq, ← Measure.map_apply_of_aemeasurable hpair_aem hS_bin_m]
      rw [hpush]
      exact twoPhase_lastZero_bin_le hv hμlt measurable_fst measurable_snd hind_Q12
        (hs_nn i.1 i.2.le) (sub_pos.2 (hs_strict i.1 i.2)) (add_nonneg (hs_nn i.1 i.2.le) he)
        Nf Ns hmap1 hmap2
    have hP_pre := measure_ep_realLindley_tail_le hv hX hstepLo hδ hA0 hc0 hcB ha0 hw hm hmδ
      (fun j hj => hu_win j (lt_of_lt_of_le hj (Nat.sub_le K _)))
      (fun j hj => hu_step j (lt_of_lt_of_le hj (Nat.sub_le K _)))
      (hblk_lo i) (hblk_le i) (hblk_hi i) (hblk_cov i)
      (z - f_age i - (k_cut i : ℝ) * (B + a_step - c)) hN kmax
    have hnn1 := twoPhaseLastZeroTail_nonneg (u := s i.1 + e_thresh)
      (mul_nonneg hv.weight_nonneg hv.rate_nonneg)
      (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) hv.rate₂_pos hμlt
      (hs_nn i.1 i.2.le) (sub_pos.2 (hs_strict i.1 i.2)) Nf Ns
    rw [ENNReal.ofReal_mul hnn1]
    exact mul_le_mul' hP_bin hP_pre
  refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hP_trunc ((measure_iUnion_fintype_le P _).trans
    (Finset.sum_le_sum fun i _ => hP_bin_inter i))).trans ?_
  have hterm_nn : ∀ i : Fin M,
      0 ≤ twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
            ((1 - e.weight) * e.rate) e.rate₂ (s i.1) (s (i.1 + 1) - s i.1)
            (s i.1 + e_thresh) Nf Ns
          * epLindleyTail e δ stepHi c (B + a_step) A₀ m_step s_shift (K - k_cut i)
              (blkLo_i i) (blkHi_i i)
              (z - f_age i - (k_cut i : ℝ) * (B + a_step - c)) N_ab kmax := fun i =>
    mul_nonneg (twoPhaseLastZeroTail_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg)
      (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) hv.rate₂_pos hμlt
      (hs_nn i.1 i.2.le) (sub_pos.2 (hs_strict i.1 i.2)) Nf Ns)
      (epLindleyTail_nonneg hv hδ _ _ _ _ _ _ _ _ _ _ _ _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hterm_nn i),
    ← ENNReal.ofReal_add (hpjWindowTail_nonneg hv m_grid N_ab kmax (s M) hstr0)
      (Finset.sum_nonneg fun i _ => hterm_nn i)]

end EpLindleyAndLastZero

end Unisono.Solutions.Adaptive
