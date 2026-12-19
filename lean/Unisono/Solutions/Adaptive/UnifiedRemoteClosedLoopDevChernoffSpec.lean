/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevChernoffMain

/-!
# Macro-Frozen Pure-Chunk Device-Filter & `slowRing` Bounds
(`UnifiedRemoteClosedLoopDevChernoffSpec`)

Builds the pure-chunk fixed-`ξ_os ≤ z_os` (under generic macro freeze `unifiedFreezeHyper Ph v`)
fast-window and `slowRing` bad-block / exit-block bounds:
1. **Section 1 (`DevChernoffFastWindow`):** generic pure-chunk bad-block & exit-block counting
   engine `chunk_bad_and_exit_lintegral_le`, fast-window `DevWinParams` / `DevWinGood`,
   majority + tail-gap discharge `devWinGood_imp_maj_and_tail`, and fixed-`ξ_os ≤ z_os` bad-block &
   bad-block & exit-block lintegral bounds `unified_devWin_bad_and_exit_at_xiOs_le`.
2. **Section 2 (`DevChernoffSlowRing`):** `slowRing` chunk parameters `DevSlowParams`, freshness +
   strided dirty-anchor good event `DevSlowGood`, deterministic `devSlowRingAt` length/spacing/dirty
   discharge `devSlowGood_imp_sr_props`, and fixed-`ξ_os ≤ z_os` bad-block & exit-block lintegral
   bounds `unified_devSlow_bad_and_exit_at_xiOs_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog handledAt handledAt_mono le_handledAt)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one fifoMax fifoMax_mono le_fifoMax)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Pure-Chunk Bad-Block / Exit Engine & Fast-Window Bounds -/

section DevChernoffFastWindow

private theorem dcs_ofReal_min (a b : ℝ) :
    ENNReal.ofReal (min a b) = min (ENNReal.ofReal a) (ENNReal.ofReal b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal h)]
  · rw [min_eq_right h, min_eq_right (ENNReal.ofReal_le_ofReal h)]

/-- Measurable majorant wrapper (`HasMeasMajorant μ f B`): asserts there exists a measurable
upper bound `F ≥ f` with `∫⁻ F ∂μ ≤ B`. Unlike bare `∫⁻ f ≤ B` (which is NOT sub-additive on
non-measurable functions), `HasMeasMajorant` is closed under arbitrary finite sums, non-negative
scalar multiplication, and pointwise monotonicity with ZERO measurability proofs on `f`. -/
def HasMeasMajorant {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (B : ℝ≥0∞) : Prop :=
  ∃ F : α → ℝ≥0∞, Measurable F ∧ (∀ a, f a ≤ F a) ∧ ∫⁻ a, F a ∂μ ≤ B

theorem HasMeasMajorant.lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {B : ℝ≥0∞} (h : HasMeasMajorant μ f B) :
    ∫⁻ a, f a ∂μ ≤ B := by
  obtain ⟨F, _, hle, hint⟩ := h
  exact (lintegral_mono hle).trans hint

theorem HasMeasMajorant.mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} {B : ℝ≥0∞} (hfg : ∀ a, f a ≤ g a) (h : HasMeasMajorant μ g B) :
    HasMeasMajorant μ f B := by
  obtain ⟨F, hFm, hle, hint⟩ := h
  exact ⟨F, hFm, fun a => (hfg a).trans (hle a), hint⟩

theorem HasMeasMajorant.le_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {B₁ B₂ : ℝ≥0∞} (h : HasMeasMajorant μ f B₁) (hB : B₁ ≤ B₂) :
    HasMeasMajorant μ f B₂ := by
  obtain ⟨F, hFm, hle, hint⟩ := h
  exact ⟨F, hFm, hle, hint.trans hB⟩

theorem HasMeasMajorant.add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} {B₁ B₂ : ℝ≥0∞}
    (hf : HasMeasMajorant μ f B₁) (hg : HasMeasMajorant μ g B₂) :
    HasMeasMajorant μ (fun a => f a + g a) (B₁ + B₂) := by
  obtain ⟨F, hFm, hFle, hFi⟩ := hf
  obtain ⟨G, hGm, hGle, hGi⟩ := hg
  refine ⟨fun a => F a + G a, hFm.add hGm, fun a => add_le_add (hFle a) (hGle a), ?_⟩
  rw [lintegral_add_left hFm]
  exact add_le_add hFi hGi

theorem HasMeasMajorant.const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {B c : ℝ≥0∞} (hc : c ≠ ⊤) (h : HasMeasMajorant μ f B) :
    HasMeasMajorant μ (fun a => c * f a) (c * B) := by
  obtain ⟨F, hFm, hFle, hFi⟩ := h
  refine ⟨fun a => c * F a, measurable_const.mul hFm, fun a => mul_le_mul' le_rfl (hFle a), ?_⟩
  rw [lintegral_const_mul' _ _ hc]
  exact mul_le_mul' le_rfl hFi

theorem HasMeasMajorant.of_meas {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {B : ℝ≥0∞} (hm : Measurable f) (hint : ∫⁻ a, f a ∂μ ≤ B) :
    HasMeasMajorant μ f B :=
  ⟨f, hm, fun _ => le_rfl, hint⟩

theorem HasMeasMajorant.of_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (c : ℝ≥0∞) : HasMeasMajorant μ (fun _ => c) c :=
  ⟨fun _ => c, measurable_const, fun _ => le_rfl, by rw [lintegral_const, measure_univ, mul_one]⟩

theorem HasMeasMajorant.of_set {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {B : ℝ≥0∞} (hS : μ S ≤ B) :
    HasMeasMajorant μ (S.indicator (1 : α → ℝ≥0∞)) B := by
  let U := toMeasurable μ S
  have hUm : MeasurableSet U := measurableSet_toMeasurable μ S
  refine ⟨U.indicator 1, measurable_const.indicator hUm, fun a => ?_, ?_⟩
  · by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (subset_toMeasurable μ S ha)]
    · rw [Set.indicator_of_notMem ha]; exact zero_le
  · rw [lintegral_indicator_one hUm, measure_toMeasurable]; exact hS

open Classical in
/-- **Generic pure-chunk bad-block and exit-block measurable-majorant bound:**
for ANY global predicate `G` with failure probability `≤ p_G`, ANY chunk predicate `C` of chunk
size `L ≥ 1` with warm-up `q₀` chunks and uniform failure probability `≤ p_C ≤ 1`, letting
`Good p b := G p ∧ q₀ ≤ b / L ∧ C p (b / L)` yields `HasMeasMajorant` bounds for BOTH:
- `#{b < N_b | ¬ Good p b} ≤ N_b * (p_G + p_C) + (q₀ + 1) * L`
- `#{b < N_b | 0 < b ∧ ¬ Good p (b - 1) ∧ Good p b} ≤ N_b * (p_C / L) + 2`
with ZERO measurability hypotheses on `G` or `C` (via `toMeasurable`). -/
theorem chunk_bad_and_exit_lintegral_le
    {G : UnifiedSpace H R → Prop} {C : UnifiedSpace H R → ℕ → Prop}
    {L q₀ : ℕ} (hL : 0 < L) {p_G p_C : ℝ} (hpG : 0 ≤ p_G) (hpC : 0 ≤ p_C) (hpC1 : p_C ≤ 1)
    (hG : unifiedMeasure {p : UnifiedSpace H R | ¬ G p} ≤ ENNReal.ofReal p_G)
    (hC : ∀ q, q₀ ≤ q → unifiedMeasure {p : UnifiedSpace H R | ¬ C p q} ≤ ENNReal.ofReal p_C)
    (N_b : ℕ) :
    let Good : UnifiedSpace H R → ℕ → Prop := fun p b => G p ∧ q₀ ≤ b / L ∧ C p (b / L)
    HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_G + p_C) + (((q₀ + 1) * L : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ Good p (b - 1) ∧ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_C / (L : ℝ)) + 2)) := by
  classical
  intro Good
  let N_q : ℕ := N_b / L + 1
  let UG : Set (UnifiedSpace H R) := toMeasurable unifiedMeasure {p | ¬ G p}
  let UC : ℕ → Set (UnifiedSpace H R) := fun q => toMeasurable unifiedMeasure {p | ¬ C p q}
  have hUG_m : MeasurableSet UG := measurableSet_toMeasurable _ _
  have hUC_m : ∀ q, MeasurableSet (UC q) := fun q => measurableSet_toMeasurable _ _
  have hUG_p : unifiedMeasure UG ≤ ENNReal.ofReal p_G := by
    rw [measure_toMeasurable]; exact hG
  have hUC_p : ∀ q, q₀ ≤ q → unifiedMeasure (UC q) ≤ ENNReal.ofReal p_C := fun q hq => by
    rw [measure_toMeasurable]; exact hC q hq
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hdiv_le : ((N_b / L : ℕ) : ℝ) ≤ (N_b : ℝ) / (L : ℝ) :=
    (le_div_iff₀ hLposR).mpr (by exact_mod_cast Nat.div_mul_le_self N_b L)
  have hNq_le : (N_q : ℝ) ≤ (N_b : ℝ) / (L : ℝ) + 1 := by
    dsimp only [N_q]; push_cast; linarith
  have hUC_sum : ∫⁻ p : UnifiedSpace H R,
        (∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator (1 : UnifiedSpace H R → ℝ≥0∞) p) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((N_q : ℝ) * p_C) := by
    have hsum_eq : ∫⁻ p : UnifiedSpace H R,
          (∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator (1 : UnifiedSpace H R → ℝ≥0∞) p)
          ∂unifiedMeasure
        = ∑ q ∈ Finset.Ico q₀ N_q, ∫⁻ p : UnifiedSpace H R,
            (UC q).indicator (1 : UnifiedSpace H R → ℝ≥0∞) p ∂unifiedMeasure :=
      lintegral_finset_sum_tail _ _ _ fun q _ => measurable_const.indicator (hUC_m q)
    rw [hsum_eq]
    calc ∑ q ∈ Finset.Ico q₀ N_q, ∫⁻ p, (UC q).indicator 1 p ∂unifiedMeasure
        = ∑ q ∈ Finset.Ico q₀ N_q, unifiedMeasure (UC q) :=
          Finset.sum_congr rfl fun q _ => lintegral_indicator_one (hUC_m q)
      _ ≤ ∑ _q ∈ Finset.Ico q₀ N_q, ENNReal.ofReal p_C :=
          Finset.sum_le_sum fun q hq => hUC_p q (Finset.mem_Ico.mp hq).1
      _ = ((Finset.Ico q₀ N_q).card : ℝ≥0∞) * ENNReal.ofReal p_C := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N_q : ℝ≥0∞) * ENNReal.ofReal p_C := by
          refine mul_le_mul' ?_ le_rfl
          have hcard : (Finset.Ico q₀ N_q).card ≤ N_q := by rw [Nat.card_Ico]; exact Nat.sub_le _ _
          exact_mod_cast hcard
      _ = ENNReal.ofReal ((N_q : ℝ) * p_C) := by
          rw [← ENNReal.ofReal_natCast N_q, ← ENNReal.ofReal_mul (Nat.cast_nonneg N_q)]
  constructor
  · -- Part 1: Bad blocks
    have hpt : ∀ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞)
        ≤ ENNReal.ofReal (N_b : ℝ) * UG.indicator 1 p
          + ENNReal.ofReal ((q₀ * L : ℕ) : ℝ)
          + ENNReal.ofReal (L : ℝ)
            * ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      intro p
      by_cases hGp : G p
      · let S_bad : Finset ℕ := (Finset.Ico q₀ N_q).filter fun q => ¬ C p q
        have hcov : (Finset.range N_b).filter (fun b => ¬ Good p b)
            ⊆ Finset.range (q₀ * L)
              ∪ S_bad.biUnion fun q => Finset.Ico (q * L) ((q + 1) * L) := by
          intro b hb
          obtain ⟨hb_rg, hng⟩ := Finset.mem_filter.mp hb
          have hb_lt : b < N_b := Finset.mem_range.mp hb_rg
          by_cases hq : b / L < q₀
          · refine Finset.mem_union_left _ (Finset.mem_range.mpr ?_)
            have h1 : b < (b / L + 1) * L := by
              have hdm := Nat.div_add_mod b L; have hml := Nat.mod_lt b hL; nlinarith
            have h2 : (b / L + 1) * L ≤ q₀ * L := Nat.mul_le_mul_right L (by omega)
            omega
          · push Not at hq
            have hnc : ¬ C p (b / L) := fun hc => hng ⟨hGp, hq, hc⟩
            have hq_lt : b / L < N_q := by
              dsimp only [N_q]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hb_lt.le)
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨b / L, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq, hq_lt⟩, hnc⟩,
                Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩)
            · exact Nat.div_mul_le_self b L
            · have hdm := Nat.div_add_mod b L; have hml := Nat.mod_lt b hL
              have hcomm : (b / L + 1) * L = L * (b / L) + L := by ring
              omega
        have hcard : ((Finset.range N_b).filter fun b => ¬ Good p b).card
            ≤ q₀ * L + L * S_bad.card := by
          calc _ ≤ (Finset.range (q₀ * L)
                ∪ S_bad.biUnion fun q => Finset.Ico (q * L) ((q + 1) * L)).card :=
                Finset.card_le_card hcov
            _ ≤ (Finset.range (q₀ * L)).card
                + (S_bad.biUnion fun q => Finset.Ico (q * L) ((q + 1) * L)).card :=
                Finset.card_union_le _ _
            _ ≤ q₀ * L + ∑ q ∈ S_bad, (Finset.Ico (q * L) ((q + 1) * L)).card := by
                rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_biUnion_le _
            _ = q₀ * L + L * S_bad.card := by
                have hsz : ∀ q, (Finset.Ico (q * L) ((q + 1) * L)).card = L := fun q => by
                  rw [Nat.card_Ico]; have : (q + 1) * L = q * L + L := by ring
                  omega
                simp_rw [hsz, Finset.sum_const, smul_eq_mul, mul_comm]
        have hSbad_le : (S_bad.card : ℝ≥0∞)
            ≤ ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator (1 : UnifiedSpace H R → ℝ≥0∞) p := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hc : ¬ C p q
          · rw [ite_eq_left hc, Set.indicator_of_mem (subset_toMeasurable unifiedMeasure _ hc)]
            simp
          · rw [ite_eq_right hc]; simp only [Nat.cast_zero]; exact zero_le
        have hcE : ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞)
            ≤ ENNReal.ofReal ((q₀ * L : ℕ) : ℝ)
              + ENNReal.ofReal (L : ℝ) * (S_bad.card : ℝ≥0∞) := by
          rw [ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          exact_mod_cast hcard
        calc _ ≤ ENNReal.ofReal ((q₀ * L : ℕ) : ℝ)
                + ENNReal.ofReal (L : ℝ) * (S_bad.card : ℝ≥0∞) := hcE
          _ ≤ ENNReal.ofReal ((q₀ * L : ℕ) : ℝ)
                + ENNReal.ofReal (L : ℝ)
                  * ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p :=
              add_le_add le_rfl (mul_le_mul' le_rfl hSbad_le)
          _ ≤ ENNReal.ofReal (N_b : ℝ) * UG.indicator 1 p
                + ENNReal.ofReal ((q₀ * L : ℕ) : ℝ)
                + ENNReal.ofReal (L : ℝ)
                  * ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p := by
              rw [add_assoc]; exact le_add_self
      · have hcard : ((Finset.range N_b).filter fun b => ¬ Good p b).card ≤ N_b :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range N_b)
        have hmem : p ∈ UG := subset_toMeasurable unifiedMeasure _ hGp
        calc ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞)
            ≤ (N_b : ℝ≥0∞) := by exact_mod_cast hcard
          _ = ENNReal.ofReal (N_b : ℝ) * UG.indicator 1 p := by
              rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (N_b : ℝ) * UG.indicator 1 p
              + ENNReal.ofReal ((q₀ * L : ℕ) : ℝ)
              + ENNReal.ofReal (L : ℝ)
                * ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p :=
              le_add_right (le_add_right le_rfl)
    have hm1 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (N_b : ℝ) * UG.indicator 1 p :=
      measurable_const.mul (measurable_const.indicator hUG_m)
    have hm2 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (N_b : ℝ) * UG.indicator 1 p + ENNReal.ofReal ((q₀ * L : ℕ) : ℝ) :=
      hm1.add measurable_const
    have hm3 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (L : ℝ) * ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p :=
      measurable_const.mul (Finset.measurable_sum _ fun q _ => measurable_const.indicator (hUC_m q))
    refine ⟨_, hm2.add hm3, hpt, ?_⟩
    calc ∫⁻ p, (ENNReal.ofReal (N_b : ℝ) * UG.indicator 1 p
            + ENNReal.ofReal ((q₀ * L : ℕ) : ℝ)
            + ENNReal.ofReal (L : ℝ)
              * ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p) ∂unifiedMeasure
        = ENNReal.ofReal (N_b : ℝ) * unifiedMeasure UG
            + ENNReal.ofReal ((q₀ * L : ℕ) : ℝ)
            + ENNReal.ofReal (L : ℝ)
              * ∫⁻ p, ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p ∂unifiedMeasure := by
          rw [lintegral_add_left hm2, lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one hUG_m,
            lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (N_b : ℝ) * ENNReal.ofReal p_G
            + ENNReal.ofReal ((q₀ * L : ℕ) : ℝ)
            + ENNReal.ofReal (L : ℝ) * ENNReal.ofReal ((N_q : ℝ) * p_C) :=
          add_le_add (add_le_add (mul_le_mul' le_rfl hUG_p) le_rfl) (mul_le_mul' le_rfl hUC_sum)
      _ = ENNReal.ofReal ((N_b : ℝ) * p_G + ((q₀ * L : ℕ) : ℝ) + (L : ℝ) * ((N_q : ℝ) * p_C)) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N_b),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg L),
            ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg N_b) hpG) (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (Nat.cast_nonneg N_b) hpG)
              (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg L)
                (mul_nonneg (Nat.cast_nonneg N_q) hpC))]
      _ ≤ ENNReal.ofReal ((N_b : ℝ) * (p_G + p_C) + (((q₀ + 1) * L : ℕ) : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hLn : (L : ℝ) * (N_q : ℝ) ≤ (N_b : ℝ) + (L : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hNq_le hLposR.le
            have heq : (L : ℝ) * ((N_b : ℝ) / (L : ℝ) + 1) = (N_b : ℝ) + (L : ℝ) := by
              field_simp [hLposR.ne']
            linarith
          have h1 : (L : ℝ) * ((N_q : ℝ) * p_C) ≤ ((N_b : ℝ) + (L : ℝ)) * p_C := by
            have : (L : ℝ) * ((N_q : ℝ) * p_C) = ((L : ℝ) * (N_q : ℝ)) * p_C := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right hLn hpC
          have hLp : (L : ℝ) * p_C ≤ (L : ℝ) :=
            (mul_le_mul_of_nonneg_left hpC1 hLposR.le).trans_eq (mul_one _)
          push_cast; linarith
  · -- Part 2: Exits (can only occur at chunk boundaries `b = (q + 1) * L` or `b = q₀ * L`!)
    have hpt : ∀ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ Good p (b - 1) ∧ Good p b).card : ℕ) : ℝ≥0∞)
        ≤ ENNReal.ofReal 1
          + ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      intro p
      let E := (Finset.range N_b).filter fun b => 0 < b ∧ ¬ Good p (b - 1) ∧ Good p b
      let S_bad : Finset ℕ := (Finset.Ico q₀ N_q).filter fun q => ¬ C p q
      -- Map each exit `b ∈ E` to `q₀ * L` or `((b - 1) / L) ∈ S_bad`:
      have hsub : E ⊆ {q₀ * L} ∪ S_bad.image fun q => (q + 1) * L := by
        intro b hb
        obtain ⟨hb_rg, hb_pos, hnb, hgb⟩ := Finset.mem_filter.mp hb
        have hb_lt : b < N_b := Finset.mem_range.mp hb_rg
        obtain ⟨hGp, hq_ge, hCb⟩ := hgb
        -- Since `Good p b` and `¬ Good p (b - 1)` while `G p` holds, `(b - 1) / L ≠ b / L`!
        have hneq_div : (b - 1) / L ≠ b / L := fun heq => by
          have hge' : q₀ ≤ (b - 1) / L := heq ▸ hq_ge
          have hC' : C p ((b - 1) / L) := heq ▸ hCb
          exact hnb ⟨hGp, hge', hC'⟩
        -- And `(b - 1) / L + 1 = b / L` and `b = (b / L) * L`:
        have hstep_div : b = (b / L) * L ∧ (b - 1) / L + 1 = b / L := by
          have hdm := Nat.div_add_mod b L
          have hmod0 : b % L = 0 := by
            by_contra hnz
            have h1 : b - 1 = L * (b / L) + (b % L - 1) := by omega
            have hml := Nat.mod_lt b hL
            have hlt1 : b % L - 1 < L := by omega
            have h2 : (b - 1) / L = b / L := by
              rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hlt1, add_zero]
            exact hneq_div h2
          have hb_eq : b = (b / L) * L := by
            have hcomm : L * (b / L) = (b / L) * L := mul_comm _ _
            omega
          have hpos_q : 0 < b / L := by
            by_contra h0; push Not at h0
            have : b / L = 0 := by omega
            rw [this, zero_mul] at hb_eq; omega
          have hprev : b - 1 = L * (b / L - 1) + (L - 1) := by
            have hq1 : b / L = (b / L - 1) + 1 := by omega
            have hmul : L * (b / L) = L * (b / L - 1) + L := by nth_rw 1 [hq1]; ring
            omega
          have hlt2 : L - 1 < L := by omega
          have hd_prev : (b - 1) / L = b / L - 1 := by
            rw [hprev, Nat.mul_add_div hL, Nat.div_eq_of_lt hlt2, add_zero]
          exact ⟨hb_eq, by omega⟩
        by_cases hprev_q : (b - 1) / L < q₀
        · refine Finset.mem_union_left _ (Finset.mem_singleton.mpr ?_)
          have : b / L = q₀ := by omega
          rw [hstep_div.1, this]
        · push Not at hprev_q
          have hnc_prev : ¬ C p ((b - 1) / L) := fun hc => hnb ⟨hGp, hprev_q, hc⟩
          have hlt_Nq : (b - 1) / L < N_q := by
            dsimp only [N_q]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : b - 1 ≤ N_b))
          refine Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(b - 1) / L, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hprev_q, hlt_Nq⟩, hnc_prev⟩,
              ?_⟩)
          rw [hstep_div.2, ← hstep_div.1]
      have hcard : E.card ≤ 1 + S_bad.card := by
        calc E.card ≤ ({q₀ * L} ∪ S_bad.image fun q => (q + 1) * L).card := Finset.card_le_card hsub
          _ ≤ ({q₀ * L} : Finset ℕ).card + (S_bad.image fun q => (q + 1) * L).card :=
              Finset.card_union_le _ _
          _ ≤ 1 + S_bad.card := by
              rw [Finset.card_singleton]; exact Nat.add_le_add_left Finset.card_image_le 1
      have hSbad_le : (S_bad.card : ℝ≥0∞)
          ≤ ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator (1 : UnifiedSpace H R → ℝ≥0∞) p := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases hc : ¬ C p q
        · rw [ite_eq_left hc, Set.indicator_of_mem (subset_toMeasurable unifiedMeasure _ hc)]; simp
        · rw [ite_eq_right hc]; simp only [Nat.cast_zero]; exact zero_le
      calc (E.card : ℝ≥0∞) ≤ ENNReal.ofReal 1 + (S_bad.card : ℝ≥0∞) := by
            rw [ENNReal.ofReal_one]; exact_mod_cast hcard
        _ ≤ ENNReal.ofReal 1
            + ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p := add_le_add le_rfl hSbad_le
    have hme : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal 1 + ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p := by
      have hsum_m : Measurable fun p : UnifiedSpace H R =>
          ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator (1 : UnifiedSpace H R → ℝ≥0∞) p :=
        Finset.measurable_sum _ fun q _ => measurable_const.indicator (hUC_m q)
      exact measurable_const.add hsum_m
    refine ⟨_, hme, hpt, ?_⟩
    calc ∫⁻ p, (ENNReal.ofReal 1
            + ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p) ∂unifiedMeasure
        = ENNReal.ofReal 1
            + ∫⁻ p, ∑ q ∈ Finset.Ico q₀ N_q, (UC q).indicator 1 p ∂unifiedMeasure := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal ((N_q : ℝ) * p_C) := add_le_add le_rfl hUC_sum
      _ = ENNReal.ofReal (1 + (N_q : ℝ) * p_C) :=
          (ENNReal.ofReal_add zero_le_one (mul_nonneg (Nat.cast_nonneg N_q) hpC)).symm
      _ ≤ ENNReal.ofReal ((N_b : ℝ) * (p_C / (L : ℝ)) + 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (N_q : ℝ) * p_C ≤ ((N_b : ℝ) / (L : ℝ) + 1) * p_C :=
            mul_le_mul_of_nonneg_right hNq_le hpC
          have h2 : ((N_b : ℝ) / (L : ℝ) + 1) * p_C = (N_b : ℝ) * (p_C / (L : ℝ)) + p_C := by ring
          linarith

/-- Symbolic analysis parameters for the pure-chunk fast device window (`DevWinParams`). -/
structure DevWinParams where
  L_blk : ℕ
  s_skip : ℕ
  δ_cb : ℝ
  z_cb : ℝ
  z_r : ℝ
  z_q : ℝ
  z_o : ℝ
  z_p : ℝ
  z_g : ℝ
  t_cb : ℝ
  t_out : ℝ
  θ_cb : ℕ
  θ_out : ℕ
  θ_gp : ℕ
  θ_h : ℕ
  W_bias : ℝ
  K₀ : ℕ
  z_rh : ℝ
  θ_hA : ℕ
  B_0 : ℝ
  B_N : ℝ
  B_0_mk : ℝ
  θ_rest : ℝ

/-- Validity predicate for `DevWinParams` at fixed `ξ_os ≤ z_os`, window `win`, block duration `D`.
-/
structure DevWinValid (ap : DevWinParams) (z_os : ℝ) (win : ℕ) (D : ℝ) : Prop where
  win_pos : 1 ≤ win
  D_pos : 0 < D
  L_blk_pos : 0 < ap.L_blk
  δ_cb_pos : 0 < ap.δ_cb
  t_cb_pos : 0 < ap.t_cb
  t_out_pos : 0 < ap.t_out
  θ_gp_pos : 0 < ap.θ_gp
  W_bias_pos : 0 < ap.W_bias
  z_g_nonneg : 0 ≤ ap.z_g
  htc : ap.t_cb * devCbScaleAt z_os ap.z_cb < D * Real.exp (-maxClockLogRate)
  hmaj : (ap.θ_cb - 1) + (ap.θ_out - 1) + (ap.θ_gp - 1) + (ap.θ_h - 1) + win / 2 < win

/-- Maximum gap between `b` and the newest accepted block `bRef` in `[b + 1 - win, b]`. -/
def devWinTailGap (ap : DevWinParams) : ℕ := (ap.θ_cb - 1) + (ap.θ_h - 1)

/-- Warm-up chunk count so every active block `b` has `2 * win ≤ b + 1` and `s_skip ≤ a`. -/
def devWinWarmChunks (win : ℕ) (ap : DevWinParams) : ℕ :=
  (2 * win + ap.s_skip) / ap.L_blk + 1

open Classical in
/-- Pure-chunk fast-window goodness on chunk `q` (`b ∈ [q * L_blk, (q + 1) * L_blk)`). -/
def DevWinChunkGood (dep : Deployment H R) (x : Option (Fin R))
    (tBase t0 tRegLo tRegHi qPre : UnifiedSpace H R → ℕ → Time)
    (win : ℕ) (z_os : ℝ) (ap : DevWinParams) (p : UnifiedSpace H R) (q : ℕ) : Prop :=
  let a := q * ap.L_blk + 1 - win
  let W_ch := win + ap.L_blk - 1
  let h := PathSample.devHost dep x
  let θ := extractHyper p.1; let ω := extractDyn p.2
  (∀ m ∈ Finset.Icc (PathSample.hostRegime θ h (tRegLo p q))
      (PathSample.hostRegime θ h (tRegHi p q)),
    p.1 (.devRegimeParam x 2 m) ≤ ap.z_r ∧ p.1 (.devRegimeParam x 4 m) ≤ ap.z_o
      ∧ p.1 (.devRegimeParam x 6 m) ≤ ap.z_p)
  ∧ ((Finset.Ico a (a + W_ch)).filter fun j => tBase p j + ap.δ_cb < qPre p j).card < ap.θ_cb
  ∧ ((Finset.Ico a (a + W_ch)).filter fun j =>
      p.2 (.devOutU x j) < devOutProbAtThreshold z_os ap.z_o).card < ap.θ_out
  ∧ ((Finset.Ico a (a + W_ch)).filter fun j =>
      ap.z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
        (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card
      < ap.θ_gp
  ∧ (∀ t ∈ Set.Icc (t0 p a) (t0 p (a + W_ch - 1)),
      ¬ 0 < backlog (PathSample.devBiasEp θ ω dep x) t)
  ∧ ((Finset.Ico a (a + W_ch)).filter fun j =>
      0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb)).card < ap.θ_h

/-- Block-level fast-window goodness: global `devQuantStepG` + warm-up + chunk goodness. -/
def DevWinGood (dep : Deployment H R) (x : Option (Fin R))
    (tBase t0 tRegLo tRegHi qPre : UnifiedSpace H R → ℕ → Time)
    (win : ℕ) (z_os : ℝ) (ap : DevWinParams) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  p.1 (.devQuantStepG x) ≤ ap.z_q ∧ devWinWarmChunks win ap ≤ b / ap.L_blk
    ∧ DevWinChunkGood dep x tBase t0 tRegLo tRegHi qPre win z_os ap p (b / ap.L_blk)

/-- Explicit symbolic per-chunk failure probability for `DevWinChunkGood` at fixed `ξ_os ≤ z_os`. -/
def devWinChunkFailProb (z_os : ℝ) (win : ℕ) (D L_reg L_ch_cb L_ch_bias L_ch_h : ℝ)
    (ap : DevWinParams) : ℝ :=
  let W_ch := win + ap.L_blk - 1
  let D_eff := D * Real.exp (-maxClockLogRate)
  min 1 ((komatsuTail ap.z_r + komatsuTail ap.z_o + komatsuTail ap.z_p)
      * (1 + fpHostSwRateMean * L_reg)
    + komatsuTail ap.z_cb * (1 + fpHostSwRateMean * L_ch_cb)
    + devCbSubWinFailProbAt z_os ap.z_cb D ap.δ_cb ap.s_skip W_ch ap.t_cb (ap.θ_cb : ℝ)
    + Real.exp ((W_ch : ℝ) * Real.log (1 + devOutProbAtThreshold z_os ap.z_o * (Real.exp ap.t_out - 1))
        - ap.t_out * (ap.θ_out : ℝ))
    + (W_ch : ℝ) * (2 * komatsuTail ap.z_g) / (ap.θ_gp : ℝ)
    + (devBiasPosProbAt z_os ap.W_bias + devBiasRateAt z_os * L_ch_bias)
    + hostPausedSlotBound z_os L_ch_h D_eff ap.K₀ ap.z_rh ap.θ_h ap.θ_hA
        ap.B_0 ap.B_N ap.B_0_mk ap.θ_rest)

theorem devWinChunkFailProb_bounds {z_os : ℝ} {win : ℕ} {D L_reg L_ch_cb L_ch_bias L_ch_h : ℝ}
    {ap : DevWinParams} (hv : DevWinValid ap z_os win D)
    (hLr : 0 ≤ L_reg) (hLcb : 0 ≤ L_ch_cb) (hLb : 0 ≤ L_ch_bias) (hLh : 0 ≤ L_ch_h) :
    0 ≤ devWinChunkFailProb z_os win D L_reg L_ch_cb L_ch_bias L_ch_h ap
      ∧ devWinChunkFailProb z_os win D L_reg L_ch_cb L_ch_bias L_ch_h ap ≤ 1 := by
  unfold devWinChunkFailProb
  refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
  have h1 : 0 ≤ (komatsuTail ap.z_r + komatsuTail ap.z_o + komatsuTail ap.z_p)
      * (1 + fpHostSwRateMean * L_reg) :=
    mul_nonneg (add_nonneg (add_nonneg (komatsuTail_nonneg _) (komatsuTail_nonneg _))
      (komatsuTail_nonneg _)) (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLr))
  have h2 : 0 ≤ komatsuTail ap.z_cb * (1 + fpHostSwRateMean * L_ch_cb) :=
    mul_nonneg (komatsuTail_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLcb))
  have h3 : 0 ≤ devCbSubWinFailProbAt z_os ap.z_cb D ap.δ_cb ap.s_skip (win + ap.L_blk - 1)
      ap.t_cb (ap.θ_cb : ℝ) :=
    devCbSubWinFailProbAt_nonneg z_os ap.z_cb hv.D_pos hv.δ_cb_pos ap.s_skip _ ap.t_cb _
  have h5 : 0 ≤ ((win + ap.L_blk - 1 : ℕ) : ℝ) * (2 * komatsuTail ap.z_g) / (ap.θ_gp : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (komatsuTail_nonneg _)))
      (Nat.cast_nonneg _)
  have h6 : 0 ≤ devBiasPosProbAt z_os ap.W_bias + devBiasRateAt z_os * L_ch_bias :=
    add_nonneg (devBiasPosProbAt_pos z_os hv.W_bias_pos).le
      (mul_nonneg (devBiasRateAt_pos z_os).le hLb)
  have h7 : 0 ≤ hostPausedSlotBound z_os L_ch_h (D * Real.exp (-maxClockLogRate))
      ap.K₀ ap.z_rh ap.θ_h ap.θ_hA ap.B_0 ap.B_N ap.B_0_mk ap.θ_rest :=
    hostPausedSlotBound_nonneg z_os hLh (mul_pos hv.D_pos (Real.exp_pos _)) _ _ _ _ _ _ _ _
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3)
    (Real.exp_pos _).le) h5) h6) h7

/-- **Deterministic implication (`devWinGood_imp_maj_and_tail`):**
`DevWinGood` (with `p.1 (.xiHostOs h) ≤ z_os`) discharges BOTH:
1. Majority clean callbacks & reports in `[b + 1 - win, b]` (tolerance `devChernoffErrCore`).
2. Tail freshness: at least one block in `[b + 1 - min win (devWinTailGap ap + 1), b]` has
   `tcb j - tBase p j ≤ ap.δ_cb`. -/
theorem devWinGood_imp_maj_and_tail (dep : Deployment H R) (x : Option (Fin R))
    {tBase t0 tRegLo tRegHi qPre : UnifiedSpace H R → ℕ → Time} {win : ℕ} {D z_os : ℝ}
    {ap : DevWinParams} (hv : DevWinValid ap z_os win D) (p : UnifiedSpace H R) {b : ℕ}
    (hxos : p.1 (.xiHostOs (PathSample.devHost dep x)) ≤ z_os)
    (htBase_le_q : ∀ j, tBase p j ≤ qPre p j)
    (ht0_mono : ∀ {i j : ℕ}, i ≤ j → t0 p i ≤ t0 p j)
    (ht0_reg : ∀ j ∈ Finset.Icc (b + 1 - win) b,
      tRegLo p (b / ap.L_blk) ≤ t0 p j ∧ t0 p j ≤ tRegHi p (b / ap.L_blk))
    (hgood : DevWinGood dep x tBase t0 tRegLo tRegHi qPre win z_os ap p b) :
    let θ := extractHyper p.1; let ω := extractDyn p.2; let h := PathSample.devHost dep x
    let tcb := fun j => handledAt (PathSample.hostPaused θ ω h) (qPre p j)
    2 * win ≤ b + 1
      ∧ (win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
          tcb j - tBase p j ≤ ap.δ_cb
            ∧ |PathSample.devTotalReportErr θ ω dep x j (t0 p j) (qPre p j)|
                ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb).card)
      ∧ (∃ j ∈ Finset.Icc (b + 1 - min win (devWinTailGap ap + 1)) b,
          tcb j - tBase p j ≤ ap.δ_cb) := by
  classical
  intro θ ω h tcb
  obtain ⟨hq_le, hwarm, hreg_ok, hcb_ok, hout_ok, hgp_ok, hbias_ok, hh_ok⟩ := hgood
  set q := b / ap.L_blk
  set a := q * ap.L_blk + 1 - win
  set W_ch := win + ap.L_blk - 1
  have hb_ge_q : q * ap.L_blk ≤ b := Nat.div_mul_le_self b ap.L_blk
  have hb_lt_q : b < (q + 1) * ap.L_blk := by
    have hdm : ap.L_blk * q + b % ap.L_blk = b := Nat.div_add_mod b ap.L_blk
    have hml := Nat.mod_lt b hv.L_blk_pos
    have hcomm : (q + 1) * ap.L_blk = ap.L_blk * q + ap.L_blk := by ring
    omega
  have hqL_ge : 2 * win + ap.s_skip ≤ q * ap.L_blk := by
    have h1 : (2 * win + ap.s_skip) / ap.L_blk + 1 ≤ q := hwarm
    have hdm := Nat.div_add_mod (2 * win + ap.s_skip) ap.L_blk
    have hml := Nat.mod_lt (2 * win + ap.s_skip) hv.L_blk_pos
    have hmul : ((2 * win + ap.s_skip) / ap.L_blk + 1) * ap.L_blk ≤ q * ap.L_blk :=
      Nat.mul_le_mul_right ap.L_blk h1
    have hcomm : ((2 * win + ap.s_skip) / ap.L_blk + 1) * ap.L_blk
        = ap.L_blk * ((2 * win + ap.s_skip) / ap.L_blk) + ap.L_blk := by ring
    omega
  have h2w : 2 * win ≤ b + 1 := by omega
  have hW_sub : Finset.Icc (b + 1 - win) b ⊆ Finset.Ico a (a + W_ch) := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hcomm : (q + 1) * ap.L_blk = q * ap.L_blk + ap.L_blk := by ring
    have hw := hv.win_pos; have hL := hv.L_blk_pos
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hB1 : ((Finset.Icc (b + 1 - win) b).filter fun j => tBase p j + ap.δ_cb < qPre p j).card
      ≤ ap.θ_cb - 1 := by
    have := Finset.card_le_card
      (Finset.filter_subset_filter (fun j => tBase p j + ap.δ_cb < qPre p j) hW_sub)
    omega
  have hB2 : ((Finset.Icc (b + 1 - win) b).filter fun j =>
      p.2 (.devOutU x j) < devOutProbAtThreshold z_os ap.z_o).card ≤ ap.θ_out - 1 := by
    have := Finset.card_le_card
      (Finset.filter_subset_filter (fun j => p.2 (.devOutU x j) < devOutProbAtThreshold z_os ap.z_o) hW_sub)
    omega
  have hB3 : ((Finset.Icc (b + 1 - win) b).filter fun j =>
      ap.z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
        (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card
      ≤ ap.θ_gp - 1 := by
    have := Finset.card_le_card (Finset.filter_subset_filter
      (fun j => ap.z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
        (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|) hW_sub)
    omega
  have hB4 : ((Finset.Icc (b + 1 - win) b).filter fun j =>
      0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb)).card ≤ ap.θ_h - 1 := by
    have h1 := Finset.card_le_card (Finset.filter_subset_filter
      (fun j => 0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb)) hW_sub)
    have h2 : ((Finset.Ico a (a + W_ch)).filter fun j =>
        0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb)).card < ap.θ_h := hh_ok
    omega
  have hclean_del : ∀ j, ¬ (tBase p j + ap.δ_cb < qPre p j) →
      ¬ (0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb)) →
      tcb j - tBase p j ≤ ap.δ_cb
        ∧ backlog (PathSample.hostPaused θ ω h) (qPre p j) ≤ ap.δ_cb := fun j hncb hnh => by
    push Not at hncb hnh
    have hbl0 : backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb) = 0 :=
      le_antisymm hnh (backlog_nonneg _ _)
    have hhan : tcb j ≤ tBase p j + ap.δ_cb := by
      calc tcb j ≤ handledAt (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb) :=
            handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hncb
        _ = tBase p j + ap.δ_cb := by unfold handledAt; rw [hbl0, add_zero]
    have hbl_q : backlog (PathSample.hostPaused θ ω h) (qPre p j) ≤ ap.δ_cb := by
      have : qPre p j + backlog (PathSample.hostPaused θ ω h) (qPre p j) = tcb j := rfl
      linarith [htBase_le_q j]
    exact ⟨by linarith, hbl_q⟩
  refine ⟨h2w, ?_, ?_⟩
  · -- Majority clean blocks in `W := Icc (b + 1 - win) b`
    set W := Finset.Icc (b + 1 - win) b
    let Good := W.filter fun j => tcb j - tBase p j ≤ ap.δ_cb
      ∧ |PathSample.devTotalReportErr θ ω dep x j (t0 p j) (qPre p j)|
          ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
    let B1 := W.filter fun j => tBase p j + ap.δ_cb < qPre p j
    let B2 := W.filter fun j => p.2 (.devOutU x j) < devOutProbAtThreshold z_os ap.z_o
    let B3 := W.filter fun j => ap.z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
      (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|
    let B4 := W.filter fun j => 0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb)
    have hcov : W ⊆ Good ∪ (B1 ∪ (B2 ∪ (B3 ∪ B4))) := fun j hj => by
      by_cases h1 : j ∈ B1
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
      by_cases h2 : j ∈ B2
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h2))
      by_cases h3 : j ∈ B3
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _ h3)))
      by_cases h4 : j ∈ B4
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ h4)))
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, ?_⟩)
      have hncb : ¬ (tBase p j + ap.δ_cb < qPre p j) :=
        fun hc => h1 (Finset.mem_filter.mpr ⟨hj, hc⟩)
      have hnout : ¬ (p.2 (.devOutU x j) < devOutProbAtThreshold z_os ap.z_o) :=
        fun hc => h2 (Finset.mem_filter.mpr ⟨hj, hc⟩)
      have hngp : ¬ (ap.z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
          (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|) :=
        fun hc => h3 (Finset.mem_filter.mpr ⟨hj, hc⟩)
      have hnh : ¬ (0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb)) :=
        fun hc => h4 (Finset.mem_filter.mpr ⟨hj, hc⟩)
      obtain ⟨hdel, hbl_q⟩ := hclean_del j hncb hnh
      have hm_in : PathSample.hostRegime θ h (t0 p j) ∈ Finset.Icc
          (PathSample.hostRegime θ h (tRegLo p q)) (PathSample.hostRegime θ h (tRegHi p q)) := by
        obtain ⟨hlo, hhi⟩ := ht0_reg j hj
        have hmono : ∀ {t₁ t₂ : Time}, t₁ ≤ t₂ →
            PathSample.hostRegime θ h t₁ ≤ PathSample.hostRegime θ h t₂ := fun {t₁ t₂} hle => by
          unfold PathSample.hostRegime regimeIdx
          exact Int.floor_mono (pausedPath_monotone _
            (mul_le_mul_of_nonneg_left hle (PathSample.logNorm_pos _ _ _).le))
        exact Finset.mem_Icc.mpr ⟨hmono hlo, hmono hhi⟩
      obtain ⟨hr_le, ho_le, hp_le⟩ := hreg_ok _ hm_in
      have hj_ico := Finset.mem_Ico.mp (hW_sub hj)
      have hbias_j : ¬ 0 < backlog (PathSample.devBiasEp θ ω dep x) (t0 p j) :=
        hbias_ok (t0 p j) ⟨ht0_mono hj_ico.1, ht0_mono (by omega)⟩
      exact ⟨hdel, devTotalReportErr_abs_le_of_clean dep x p hxos hr_le ho_le hp_le hq_le
        (not_lt.mp hngp) (not_lt.mp hnout) hbl_q hbias_j⟩
    have hW_card : W.card = win := by rw [Nat.card_Icc]; omega
    have hcu := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hc1 := Finset.card_union_le B1 (B2 ∪ (B3 ∪ B4))
    have hc2 := Finset.card_union_le B2 (B3 ∪ B4)
    have hc3 := Finset.card_union_le B3 B4
    have hmaj := hv.hmaj
    have hb1' : B1.card ≤ ap.θ_cb - 1 := hB1
    have hb2' : B2.card ≤ ap.θ_out - 1 := hB2
    have hb3' : B3.card ≤ ap.θ_gp - 1 := hB3
    have hb4' : B4.card ≤ ap.θ_h - 1 := hB4
    have hgood_gt : win / 2 < Good.card := by omega
    exact hgood_gt
  · -- Tail freshness in `T := Icc (b + 1 - min win (devWinTailGap ap + 1)) b`
    set T := Finset.Icc (b + 1 - min win (devWinTailGap ap + 1)) b
    have hT_sub : T ⊆ Finset.Icc (b + 1 - win) b := fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    let TB1 := T.filter fun j => tBase p j + ap.δ_cb < qPre p j
    let TB4 := T.filter fun j => 0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb)
    have hT_card : T.card = devWinTailGap ap + 1 := by
      have hlt : devWinTailGap ap + 1 ≤ win := by
        unfold devWinTailGap; have := hv.hmaj; omega
      rw [Nat.card_Icc, min_eq_right hlt]; omega
    have hbad_lt : (TB1 ∪ TB4).card < T.card := by
      have h1 : TB1.card ≤ ap.θ_cb - 1 :=
        (Finset.card_le_card
          (Finset.filter_subset_filter (fun j => tBase p j + ap.δ_cb < qPre p j) hT_sub)).trans hB1
      have h4 : TB4.card ≤ ap.θ_h - 1 :=
        (Finset.card_le_card (Finset.filter_subset_filter
          (fun j => 0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb))
          hT_sub)).trans hB4
      have hu := Finset.card_union_le TB1 TB4
      unfold devWinTailGap at hT_card; omega
    have hne : (T \ (TB1 ∪ TB4)).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hsub' : T ⊆ TB1 ∪ TB4 := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact absurd (Finset.card_le_card hsub') (not_le.mpr hbad_lt)
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hjT, hjnot⟩ := Finset.mem_sdiff.mp hj
    have hncb : ¬ (tBase p j + ap.δ_cb < qPre p j) := fun hc =>
      hjnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjT, hc⟩))
    have hnh : ¬ (0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb)) := fun hc =>
      hjnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjT, hc⟩))
    exact ⟨j, hjT, (hclean_del j hncb hnh).1⟩

open Classical in
/-- **Fixed-`ξ_os ≤ z_os` fast-window bad-block and exit-block lintegral bounds** under generic
macro freeze `unifiedFreezeHyper Ph v`. -/
theorem unified_devWin_bad_and_exit_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    {tBase t0 tRegLo tRegHi : UnifiedSpace H R → ℕ → Time} {win : ℕ}
    {D L_step L_reg L_ch_cb L_ch_bias L_ch_h : ℝ} {ap : DevWinParams}
    (hv : DevWinValid ap z_os win D)
    (hL_step : 0 ≤ L_step) (hLr : 0 ≤ L_reg) (hLcb : 0 ≤ L_ch_cb) (hLb : 0 ≤ L_ch_bias)
    (hLh : 0 < L_ch_h)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_up : ∀ p k, tBase p (k + 1) - tBase p k ≤ L_step)
    (ht0_m : ∀ b, Measurable fun p => t0 p b)
    (ht0_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t0 p₁ b = t0 p₂ b)
    (ht0_mono : ∀ p {i k : ℕ}, i ≤ k → t0 p i ≤ t0 p k)
    (htRegLo_m : ∀ q, Measurable fun p => tRegLo p q)
    (htRegHi_m : ∀ q, Measurable fun p => tRegHi p q)
    (htRegLo_cd : ∀ q p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tRegLo p₁ q = tRegLo p₂ q)
    (htRegHi_cd : ∀ q p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tRegHi p₁ q = tRegHi p₂ q)
    (htReg_le : ∀ p q, tRegLo p q ≤ tRegHi p q)
    (htReg_span : ∀ p q, tRegHi p q - tRegLo p q ≤ L_reg)
    (hspan_cb : ∀ p q, devWinWarmChunks win ap ≤ q →
      tBase p ((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1)
        - tBase p ((q * ap.L_blk + 1 - win) - ap.s_skip) ≤ L_ch_cb)
    (hspan_bias : ∀ p q, devWinWarmChunks win ap ≤ q →
      t0 p ((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1)
        - t0 p (q * ap.L_blk + 1 - win) ≤ L_ch_bias)
    (hspan_h : ((win + ap.L_blk - 1 - 1 : ℕ) : ℝ) * L_step ≤ L_ch_h)
    (N_b : ℕ) :
    let qPre : UnifiedSpace H R → ℕ → Time := fun p j =>
      StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) j
    let Good := fun p b => DevWinGood dep x tBase t0 tRegLo tRegHi qPre win z_os ap
      (unifiedFreezeHyper Ph v p) b
    let p_ch := devWinChunkFailProb z_os win D L_reg L_ch_cb L_ch_bias L_ch_h ap
    HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (komatsuTail ap.z_q + p_ch)
          + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ Good p (b - 1) ∧ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_ch / (ap.L_blk : ℝ)) + 2)) := by
  classical
  intro qPre Good p_ch
  set h := PathSample.devHost dep x
  set W_ch := win + ap.L_blk - 1
  have hW_pos : 1 ≤ W_ch := by have := hv.win_pos; have := hv.L_blk_pos; omega
  have hpch_bds := devWinChunkFailProb_bounds hv hLr hLcb hLb hLh.le
  let G : UnifiedSpace H R → Prop := fun p =>
    (unifiedFreezeHyper Ph v p).1 (.devQuantStepG x) ≤ ap.z_q
  let C : UnifiedSpace H R → ℕ → Prop := fun p q =>
    DevWinChunkGood dep x tBase t0 tRegLo tRegHi qPre win z_os ap (unifiedFreezeHyper Ph v p) q
  have hGood_eq : Good = fun p b => G p ∧ devWinWarmChunks win ap ≤ b / ap.L_blk
      ∧ C p (b / ap.L_blk) := rfl
  have hres := chunk_bad_and_exit_lintegral_le (G := G) (C := C)
    (L := ap.L_blk) (q₀ := devWinWarmChunks win ap) hv.L_blk_pos (komatsuTail_nonneg ap.z_q)
    hpch_bds.1 hpch_bds.2 ?_ ?_ N_b
  · rw [hGood_eq]; simpa only [p_ch] using hres
  · -- Global `devQuantStepG` failure probability:
    have hset : {p : UnifiedSpace H R | ¬ G p}
        = {p : UnifiedSpace H R | ap.z_q < p.1 (.devQuantStepG x)} := by
      ext p; simp only [G, Set.mem_ofPred_eq, not_le, unifiedFreezeHyper_eq]
      rw [hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])]
    rw [hset]
    exact unified_devQuantStepG_gt_prob_le x ap.z_q
  · -- Per-chunk failure probability `≤ ofReal p_ch`:
    intro q hq
    set a := q * ap.L_blk + 1 - win
    have hqL_ge : 2 * win + ap.s_skip ≤ q * ap.L_blk := by
      have h1 : (2 * win + ap.s_skip) / ap.L_blk + 1 ≤ q := hq
      have hdm := Nat.div_add_mod (2 * win + ap.s_skip) ap.L_blk
      have hml := Nat.mod_lt (2 * win + ap.s_skip) hv.L_blk_pos
      have hmul : ((2 * win + ap.s_skip) / ap.L_blk + 1) * ap.L_blk ≤ q * ap.L_blk :=
        Nat.mul_le_mul_right ap.L_blk h1
      have hcomm : ((2 * win + ap.s_skip) / ap.L_blk + 1) * ap.L_blk
          = ap.L_blk * ((2 * win + ap.s_skip) / ap.L_blk) + ap.L_blk := by ring
      omega
    have hs_le : ap.s_skip ≤ a := by omega
    have htriv : unifiedMeasure {p : UnifiedSpace H R | ¬ C p q} ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
    unfold devWinChunkFailProb
    rw [dcs_ofReal_min, le_min_iff]
    refine ⟨htriv, ?_⟩
    -- Union bound over the 8 sub-events inside `¬ C p q`:
    let E_r := {p : UnifiedSpace H R | ∃ m ∈ Finset.Icc
      (PathSample.hostRegime (extractHyper p.1) h (tRegLo p q))
      (PathSample.hostRegime (extractHyper p.1) h (tRegHi p q)),
      ap.z_r < p.1 (.devRegimeParam x 2 m)}
    let E_o := {p : UnifiedSpace H R | ∃ m ∈ Finset.Icc
      (PathSample.hostRegime (extractHyper p.1) h (tRegLo p q))
      (PathSample.hostRegime (extractHyper p.1) h (tRegHi p q)),
      ap.z_o < p.1 (.devRegimeParam x 4 m)}
    let E_p := {p : UnifiedSpace H R | ∃ m ∈ Finset.Icc
      (PathSample.hostRegime (extractHyper p.1) h (tRegLo p q))
      (PathSample.hostRegime (extractHyper p.1) h (tRegHi p q)),
      ap.z_p < p.1 (.devRegimeParam x 6 m)}
    let E_cb := {p : UnifiedSpace H R | (ap.θ_cb : ℝ) ≤ (((Finset.Ico a (a + W_ch)).filter fun j =>
      tBase p j + ap.δ_cb < StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            dep x b' (tBase p b')) j).card : ℝ)}
    let E_out := {p : UnifiedSpace H R | (ap.θ_out : ℝ) ≤ (((Finset.Ico a (a + W_ch)).filter
      fun j => p.2 (.devOutU x j) < devOutProbAtThreshold z_os ap.z_o).card : ℝ)}
    let E_gp := {p : UnifiedSpace H R | (ap.θ_gp : ℝ) ≤ (((Finset.Ico a (a + W_ch)).filter fun j =>
      ap.z_g < |stationaryPath 1 1 (p.2 (.devReportGP x))
        (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|).card : ℝ)}
    let E_bias := {p : UnifiedSpace H R | t0 p a ≤ t0 p (a + W_ch - 1)
      ∧ t0 p (a + W_ch - 1) - t0 p a ≤ L_ch_bias
      ∧ ∃ t ∈ Set.Icc (t0 p a) (t0 p (a + W_ch - 1)),
          0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) dep x) t}
    let E_h := {p : UnifiedSpace H R | ap.θ_h ≤ ((Finset.Ico a (a + W_ch)).filter fun j =>
      0 < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
        (extractDyn p.2) h) (tBase p j + ap.δ_cb)).card}
    have hcov : {p : UnifiedSpace H R | ¬ C p q}
        ⊆ E_r ∪ (E_o ∪ (E_p ∪ (E_cb ∪ (E_out ∪ (E_gp ∪ (E_bias ∪ E_h)))))) := by
      intro p hnc
      by_contra hnone
      simp only [Set.mem_union, not_or] at hnone
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hnone
      have htB_eq : ∀ j, tBase (unifiedFreezeHyper Ph v p) j = tBase p j := fun j =>
        unifiedFreezeHyper_clockDev_eq hPh v (fun _ _ hH hD => htBase_cd j _ _ hH hD) p
      have ht0_eq : ∀ j, t0 (unifiedFreezeHyper Ph v p) j = t0 p j := fun j =>
        unifiedFreezeHyper_clockDev_eq hPh v (fun _ _ hH hD => ht0_cd j _ _ hH hD) p
      have htRL_eq : tRegLo (unifiedFreezeHyper Ph v p) q = tRegLo p q :=
        unifiedFreezeHyper_clockDev_eq hPh v (fun _ _ hH hD => htRegLo_cd q _ _ hH hD) p
      have htRH_eq : tRegHi (unifiedFreezeHyper Ph v p) q = tRegHi p q :=
        unifiedFreezeHyper_clockDev_eq hPh v (fun _ _ hH hD => htRegHi_cd q _ _ hH hD) p
      have hreg_eq : ∀ t, PathSample.hostRegime (extractHyper (hyperFreeze Ph v p.1)) h t
          = PathSample.hostRegime (extractHyper p.1) h t := fun t =>
        hyperFreeze_hostRegime_eq hPh v p.1 h t
      have hp_not_m : ∀ (idx : Fin 8) (m : ℤ),
          (unifiedFreezeHyper Ph v p).1 (.devRegimeParam x idx m) = p.1 (.devRegimeParam x idx m) :=
        fun idx m => hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
      have hrt_eq : (unifiedFreezeHyper Ph v p).1 (.devReportTimeG x) = p.1 (.devReportTimeG x) :=
        hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
      apply hnc
      dsimp only [C, DevWinChunkGood]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m hm
        have hm' : m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tRegLo p q))
            (PathSample.hostRegime (extractHyper p.1) h (tRegHi p q)) := by
          have hm0 : m ∈ Finset.Icc
              (PathSample.hostRegime (extractHyper (hyperFreeze Ph v p.1)) h
                (tRegLo (unifiedFreezeHyper Ph v p) q))
              (PathSample.hostRegime (extractHyper (hyperFreeze Ph v p.1)) h
                (tRegHi (unifiedFreezeHyper Ph v p) q)) := hm
          rwa [htRL_eq, htRH_eq, hreg_eq, hreg_eq] at hm0
        rw [hp_not_m, hp_not_m, hp_not_m]
        exact ⟨not_lt.mp fun hc => h1 ⟨m, hm', hc⟩, not_lt.mp fun hc => h2 ⟨m, hm', hc⟩,
          not_lt.mp fun hc => h3 ⟨m, hm', hc⟩⟩
      · dsimp only [qPre]; simp_rw [htB_eq, unifiedFreezeHyper_eq]
        by_contra hc; push Not at hc
        exact h4 (show (ap.θ_cb : ℝ) ≤ _ by exact_mod_cast hc)
      · simp_rw [unifiedFreezeHyper_eq]
        by_contra hc; push Not at hc
        exact h5 (show (ap.θ_out : ℝ) ≤ _ by exact_mod_cast hc)
      · simp_rw [ht0_eq, hrt_eq, unifiedFreezeHyper_eq]
        by_contra hc; push Not at hc
        exact h6 (show (ap.θ_gp : ℝ) ≤ _ by exact_mod_cast hc)
      · simp_rw [ht0_eq, unifiedFreezeHyper_eq]
        intro t ht hpos
        exact h7 ⟨ht0_mono p (by omega), hspan_bias p q hq, t, ht, hpos⟩
      · simp_rw [htB_eq, unifiedFreezeHyper_eq]
        exact lt_of_not_ge h8
    have hb_r := unified_devRegimeParam_exists_gt_prob_le dep x 2 hLr (fun p => htReg_le p q)
      (fun p => htReg_span p q) (htRegLo_m q) (htRegHi_m q) (htRegLo_cd q) (z := ap.z_r)
    have hb_o := unified_devRegimeParam_exists_gt_prob_le dep x 4 hLr (fun p => htReg_le p q)
      (fun p => htReg_span p q) (htRegLo_m q) (htRegHi_m q) (htRegLo_cd q) (z := ap.z_o)
    have hb_p := unified_devRegimeParam_exists_gt_prob_le dep x 6 hLr (fun p => htReg_le p q)
      (fun p => htReg_span p q) (htRegLo_m q) (htRegHi_m q) (htRegLo_cd q) (z := ap.z_p)
    have hb_cb := unified_devCb_chernoff_at_xiOs_le hPh v dep x hPh_os hv_os
      hv.D_pos hv.δ_cb_pos hv.t_cb_pos hLcb hv.htc htBase_m htBase_step htBase_cd
      hs_le (by omega : 0 < W_ch) (fun p => hspan_cb p q hq) (θ := (ap.θ_cb : ℝ))
    have hb_out := unified_devOut_set_chernoff_le x W_ch (a + W_ch)
      (S := fun _ : UnifiedSpace H R => Finset.Ico a (a + W_ch))
      (fun _ => by rw [Nat.card_Ico]; omega)
      (fun _ j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (fun _ => MeasurableSet.const _) (fun _ _ _ _ => rfl)
      (devOutProbAt_pos z_os ap.z_o).le hv.t_out_pos (k_out := (ap.θ_out : ℝ))
    have hb_gp := unified_devReportGP_set_card_prob_le x W_ch (a + W_ch)
      (S := fun _ => Finset.Ico a (a + W_ch)) (t0 := t0)
      (fun _ => by rw [Nat.card_Ico]; omega)
      (fun _ j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (fun _ => MeasurableSet.const _) ht0_m (fun _ _ _ _ => rfl)
      (fun p₁ p₂ hH hD => funext fun j => ht0_cd j p₁ p₂ (fun c _ => congrFun hH c)
        (fun d hd => hD d (by rintro rfl; simp [isClockDevDynCoord] at hd)))
      ap.z_g (by exact_mod_cast hv.θ_gp_pos : (0 : ℝ) < (ap.θ_gp : ℝ))
    have hb_bias := unified_devBiasEp_chunk_at_xiOs_le hPh v dep x hPh_os hv_os
      hv.W_bias_pos hLb (ht0_m a) (ht0_m (a + W_ch - 1))
      (fun p₁ p₂ hH hD => ht0_cd a p₁ p₂
        (fun c hc => hH c (by
          cases c <;> simp [isClockDevHyperCoord, isNonDevBiasHyperCoord] at hc ⊢))
        (fun d hd => hD d (by
          cases d <;> simp [isClockDevDynCoord, isNonDevBiasDynCoord] at hd ⊢)))
      (fun p₁ p₂ hH hD => ht0_cd (a + W_ch - 1) p₁ p₂
        (fun c hc => hH c (by
          cases c <;> simp [isClockDevHyperCoord, isNonDevBiasHyperCoord] at hc ⊢))
        (fun d hd => hD d (by
          cases d <;> simp [isClockDevDynCoord, isNonDevBiasDynCoord] at hd ⊢)))
    have hb_h := unified_hostPaused_slot_count_at_xiOs_le hPh v h hPh_os hv_os
      (D_eff := D * Real.exp (-maxClockLogRate)) (δ := ap.δ_cb) (L_step := L_step) (L_ch := L_ch_h)
      (a := a) (mul_pos hv.D_pos (Real.exp_pos _)) hL_step hLh htBase_m
      (fun p i k hik => by linarith [htBase_step p hik]) htBase_up htBase_cd hW_pos hspan_h
      ap.K₀ ap.z_rh ap.θ_h ap.θ_hA ap.B_0 ap.B_N ap.B_0_mk ap.θ_rest
    have hu : unifiedMeasure {p : UnifiedSpace H R | ¬ C p q}
        ≤ unifiedMeasure E_r + (unifiedMeasure E_o + (unifiedMeasure E_p
          + (unifiedMeasure E_cb + (unifiedMeasure E_out
            + (unifiedMeasure E_gp + (unifiedMeasure E_bias + unifiedMeasure E_h)))))) := by
      refine (measure_mono hcov).trans ?_
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      exact measure_union_le _ _
    have hnn_r : 0 ≤ komatsuTail ap.z_r * (1 + fpHostSwRateMean * L_reg) :=
      mul_nonneg (komatsuTail_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLr))
    have hnn_o : 0 ≤ komatsuTail ap.z_o * (1 + fpHostSwRateMean * L_reg) :=
      mul_nonneg (komatsuTail_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLr))
    have hnn_p : 0 ≤ komatsuTail ap.z_p * (1 + fpHostSwRateMean * L_reg) :=
      mul_nonneg (komatsuTail_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLr))
    have hnn_cb : 0 ≤ komatsuTail ap.z_cb * (1 + fpHostSwRateMean * L_ch_cb)
        + devCbSubWinFailProbAt z_os ap.z_cb D ap.δ_cb ap.s_skip W_ch ap.t_cb (ap.θ_cb : ℝ) :=
      add_nonneg (mul_nonneg (komatsuTail_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLcb)))
        (devCbSubWinFailProbAt_nonneg z_os ap.z_cb hv.D_pos hv.δ_cb_pos ap.s_skip W_ch ap.t_cb _)
    have hnn_out : 0 ≤ Real.exp ((W_ch : ℝ) * Real.log
        (1 + devOutProbAtThreshold z_os ap.z_o * (Real.exp ap.t_out - 1)) - ap.t_out * (ap.θ_out : ℝ)) :=
      (Real.exp_pos _).le
    have hnn_gp : 0 ≤ (W_ch : ℝ) * (2 * komatsuTail ap.z_g) / (ap.θ_gp : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (komatsuTail_nonneg _)))
        (Nat.cast_nonneg _)
    have hnn_bias : 0 ≤ devBiasPosProbAt z_os ap.W_bias + devBiasRateAt z_os * L_ch_bias :=
      add_nonneg (devBiasPosProbAt_pos z_os hv.W_bias_pos).le
        (mul_nonneg (devBiasRateAt_pos z_os).le hLb)
    have hnn_h : 0 ≤ hostPausedSlotBound z_os L_ch_h (D * Real.exp (-maxClockLogRate))
        ap.K₀ ap.z_rh ap.θ_h ap.θ_hA ap.B_0 ap.B_N ap.B_0_mk ap.θ_rest :=
      hostPausedSlotBound_nonneg z_os hLh.le (mul_pos hv.D_pos (Real.exp_pos _)) _ _ _ _ _ _ _ _
    refine hu.trans ?_
    refine (add_le_add hb_r (add_le_add hb_o (add_le_add hb_p (add_le_add hb_cb
      (add_le_add hb_out (add_le_add hb_gp (add_le_add hb_bias hb_h))))))).trans ?_
    rw [← ENNReal.ofReal_add hnn_bias hnn_h,
      ← ENNReal.ofReal_add hnn_gp (add_nonneg hnn_bias hnn_h),
      ← ENNReal.ofReal_add hnn_out (add_nonneg hnn_gp (add_nonneg hnn_bias hnn_h)),
      ← ENNReal.ofReal_add hnn_cb (add_nonneg hnn_out (add_nonneg hnn_gp
        (add_nonneg hnn_bias hnn_h))),
      ← ENNReal.ofReal_add hnn_p (add_nonneg hnn_cb (add_nonneg hnn_out
        (add_nonneg hnn_gp (add_nonneg hnn_bias hnn_h)))),
      ← ENNReal.ofReal_add hnn_o (add_nonneg hnn_p (add_nonneg hnn_cb
        (add_nonneg hnn_out (add_nonneg hnn_gp (add_nonneg hnn_bias hnn_h))))),
      ← ENNReal.ofReal_add hnn_r (add_nonneg hnn_o (add_nonneg hnn_p (add_nonneg hnn_cb
        (add_nonneg hnn_out (add_nonneg hnn_gp (add_nonneg hnn_bias hnn_h))))))]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [W_ch]; linarith)

end DevChernoffFastWindow

/-! ## Section 2: Pure-Chunk `slowRing` Freshness & Strided Dirty-Anchor Bounds -/

section DevChernoffSlowRing

/-- Symbolic analysis parameters for the pure-chunk `slowRing` bound (`DevSlowParams`). -/
structure DevSlowParams where
  L_exit : ℕ
  L_slack : ℕ
  s_skip_s : ℕ
  δ_cb_s : ℝ
  P_h : ℝ
  z_cb_f : ℝ
  z_cb_s : ℝ
  z_r_s : ℝ
  z_o_s : ℝ
  z_p_s : ℝ
  z_g_s : ℝ
  t_cb_f : ℝ
  t_cb_s : ℝ
  t_out_s : ℝ
  θ_cb_f : ℕ
  θ_h_f : ℕ
  θ_cb_s : ℕ
  k_out : ℕ
  k_h : ℕ
  k_bias : ℕ
  W_bias_s : ℝ
  K₀_s : ℕ
  z_rh_f : ℝ
  θ_hA_f : ℕ
  B_0_f : ℝ
  B_N_f : ℝ
  B_0_mk_f : ℝ
  θ_rest_f : ℝ
  z_rh_s : ℝ
  B_0_s : ℝ
  B_N_s : ℝ

/-- Validity predicate for `DevSlowParams`. -/
structure DevSlowValid (sp : DevSlowParams) (z_os : ℝ) (slowCap : ℕ+) (stride win : ℕ)
    (D δ_cb : ℝ) : Prop where
  hstr : 1 ≤ stride
  hwin : 1 ≤ win
  hD : 0 < D
  hδ : 0 < δ_cb
  hL_exit : 0 < sp.L_exit
  hδ_s : 0 < sp.δ_cb_s
  hP_h : 0 < sp.P_h
  hP_h_gap : sp.P_h ≤ (stride : ℝ) * (D * Real.exp (-maxClockLogRate))
  ht_cbf : 0 < sp.t_cb_f
  ht_cbs : 0 < sp.t_cb_s
  ht_out : 0 < sp.t_out_s
  hW_bias : 0 < sp.W_bias_s
  hzg : 0 ≤ sp.z_g_s
  hkb : 0 < sp.k_bias
  htc_f : sp.t_cb_f * devCbScaleAt z_os sp.z_cb_f < D * Real.exp (-maxClockLogRate)
  htc_s : sp.t_cb_s * devCbScaleAt z_os sp.z_cb_s < D * Real.exp (-maxClockLogRate)
  hslack : (sp.θ_cb_f - 1) + (sp.θ_h_f - 1) ≤ sp.L_slack
  hsplit_s : sp.B_0_s + sp.B_N_s < (sp.k_h : ℝ) * sp.P_h
  hdirty : 2 * ((sp.θ_cb_s - 1) + (sp.k_out - 1) + (sp.k_bias - 1) + (sp.k_h - 1))
    < (slowCap : ℕ) / 2

/-- Freshness block span `((slowCap + 1) * stride + L_slack)`. -/
def devSlowSpanBlk (slowCap : ℕ+) (stride : ℕ) (sp : DevSlowParams) : ℕ :=
  ((slowCap : ℕ) + 1) * stride + sp.L_slack

/-- Warm-up `slowRing` chunks so active chunks have `2 * win + span_blk + s_skip_s ≤ q * L_exit`.
-/
def devSlowWarmChunks (slowCap : ℕ+) (stride win : ℕ) (sp : DevSlowParams) : ℕ :=
  (2 * win + devSlowSpanBlk slowCap stride sp + sp.s_skip_s) / sp.L_exit + 1

open Classical in
/-- Pure-chunk `slowRing` goodness on chunk `q` (`b ∈ [q * L_exit, (q + 1) * L_exit)`). -/
def DevSlowChunkGood (dep : Deployment H R) (x : Option (Fin R))
    (slowCap : ℕ+) (stride win : ℕ) (tol D : ℝ)
    (tBase t0 tRegLo tRegHi qPre tcb : UnifiedSpace H R → ℕ → Time)
    (z_os δ_cb : ℝ) (sp : DevSlowParams) (p : UnifiedSpace H R) (q : ℕ) : Prop :=
  let b₀ := q * sp.L_exit
  let span_blk := devSlowSpanBlk slowCap stride sp
  let k₀ := b₀ + 1 - span_blk
  let W_s := span_blk + sp.L_exit - 1
  let M := (slowCap : ℕ) + sp.L_exit / stride + 1
  let h := PathSample.devHost dep x
  let θ := extractHyper p.1; let ω := extractDyn p.2
  let tl := devSlowTail stride win tol D (fun j => PathSample.hostReading θ ω h (tcb p j))
    b₀ sp.L_exit k₀ M
  (∀ m ∈ Finset.Icc (PathSample.hostRegime θ h (tRegLo p q))
      (PathSample.hostRegime θ h (tRegHi p q)),
    p.1 (.devRegimeParam x 2 m) ≤ sp.z_r_s ∧ p.1 (.devRegimeParam x 4 m) ≤ sp.z_o_s
      ∧ p.1 (.devRegimeParam x 6 m) ≤ sp.z_p_s)
  ∧ ((Finset.Ico k₀ (k₀ + W_s)).filter fun j => tBase p j + δ_cb < qPre p j).card < sp.θ_cb_f
  ∧ ((Finset.Ico k₀ (k₀ + W_s)).filter fun j =>
      0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + δ_cb)).card < sp.θ_h_f
  ∧ ((Finset.Ico k₀ (k₀ + W_s)).filter fun j => tBase p j + sp.δ_cb_s < qPre p j).card < sp.θ_cb_s
  ∧ (tl.toFinset.filter fun j => p.2 (.devOutU x j) < devOutProbAtThreshold z_os sp.z_o_s).card < sp.k_out
  ∧ (∀ j ∈ tl.toFinset, |stationaryPath 1 1 (p.2 (.devReportGP x))
      (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))| ≤ sp.z_g_s)
  ∧ (Finset.univ.filter fun i : Fin tl.length =>
      0 < backlog (PathSample.devBiasEp θ ω dep x) (t0 p tl[i])).card < sp.k_bias
  ∧ (Finset.univ.filter fun i : Fin tl.length =>
      sp.P_h < backlog (PathSample.hostPaused θ ω h) (tBase p tl[i] + sp.δ_cb_s)).card < sp.k_h

/-- Block-level `slowRing` goodness: warm-up + `DevSlowChunkGood` on `b / sp.L_exit`. -/
def DevSlowGood (dep : Deployment H R) (x : Option (Fin R))
    (slowCap : ℕ+) (stride win : ℕ) (tol D : ℝ)
    (tBase t0 tRegLo tRegHi qPre tcb : UnifiedSpace H R → ℕ → Time)
    (z_os δ_cb : ℝ) (sp : DevSlowParams) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  devSlowWarmChunks slowCap stride win sp ≤ b / sp.L_exit
    ∧ DevSlowChunkGood dep x slowCap stride win tol D tBase t0 tRegLo tRegHi qPre tcb
        z_os δ_cb sp p (b / sp.L_exit)

/-- Explicit symbolic per-chunk failure probability for `DevSlowChunkGood` at fixed `ξ_os ≤ z_os`.
-/
def devSlowChunkFailProb (z_os : ℝ) (slowCap : ℕ+) (stride : ℕ)
    (D δ_cb L_reg_s L_cb_s L_h_f L_bias_s L_h_s : ℝ) (sp : DevSlowParams) : ℝ :=
  let span_blk := devSlowSpanBlk slowCap stride sp
  let W_s := span_blk + sp.L_exit - 1
  let M := (slowCap : ℕ) + sp.L_exit / stride + 1
  let D_eff := D * Real.exp (-maxClockLogRate)
  min 1 ((komatsuTail sp.z_r_s + komatsuTail sp.z_o_s + komatsuTail sp.z_p_s)
      * (1 + fpHostSwRateMean * L_reg_s)
    + (komatsuTail sp.z_cb_f * (1 + fpHostSwRateMean * L_cb_s)
        + devCbSubWinFailProbAt z_os sp.z_cb_f D δ_cb sp.s_skip_s W_s sp.t_cb_f (sp.θ_cb_f : ℝ))
    + hostPausedSlotBound z_os L_h_f D_eff sp.K₀_s sp.z_rh_f sp.θ_h_f sp.θ_hA_f
        sp.B_0_f sp.B_N_f sp.B_0_mk_f sp.θ_rest_f
    + (komatsuTail sp.z_cb_s * (1 + fpHostSwRateMean * L_cb_s)
        + devCbSubWinFailProbAt z_os sp.z_cb_s D sp.δ_cb_s sp.s_skip_s W_s sp.t_cb_s
            (sp.θ_cb_s : ℝ))
    + Real.exp ((M : ℝ) * Real.log (1 + devOutProbAtThreshold z_os sp.z_o_s * (Real.exp sp.t_out_s - 1))
        - sp.t_out_s * (sp.k_out : ℝ))
    + (M : ℝ) * (2 * komatsuTail sp.z_g_s)
    + (devBiasPosProbAt z_os sp.W_bias_s
        + (devBiasRateAt z_os * L_bias_s + devBiasLoadAt z_os * L_bias_s / ((stride : ℝ) * D_eff))
          / (sp.k_bias : ℝ))
    + hostPausedStridedGeBound z_os L_h_s sp.K₀_s sp.z_rh_s sp.B_0_s sp.B_N_s)

theorem devSlowChunkFailProb_bounds {z_os : ℝ} {slowCap : ℕ+} {stride win : ℕ}
    {D δ_cb L_reg_s L_cb_s L_h_f L_bias_s L_h_s : ℝ} {sp : DevSlowParams}
    (hv : DevSlowValid sp z_os slowCap stride win D δ_cb)
    (hLr : 0 ≤ L_reg_s) (hLcb : 0 ≤ L_cb_s) (hLhf : 0 ≤ L_h_f) (hLb : 0 ≤ L_bias_s)
    (hLhs : 0 ≤ L_h_s) :
    0 ≤ devSlowChunkFailProb z_os slowCap stride D δ_cb L_reg_s L_cb_s L_h_f L_bias_s L_h_s sp
      ∧ devSlowChunkFailProb z_os slowCap stride D δ_cb L_reg_s L_cb_s L_h_f L_bias_s L_h_s sp
          ≤ 1 := by
  unfold devSlowChunkFailProb
  refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
  have hDeff : 0 < D * Real.exp (-maxClockLogRate) := mul_pos hv.hD (Real.exp_pos _)
  have h1 : 0 ≤ (komatsuTail sp.z_r_s + komatsuTail sp.z_o_s + komatsuTail sp.z_p_s)
      * (1 + fpHostSwRateMean * L_reg_s) :=
    mul_nonneg (add_nonneg (add_nonneg (komatsuTail_nonneg _) (komatsuTail_nonneg _))
      (komatsuTail_nonneg _)) (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLr))
  have h2 : 0 ≤ komatsuTail sp.z_cb_f * (1 + fpHostSwRateMean * L_cb_s)
      + devCbSubWinFailProbAt z_os sp.z_cb_f D δ_cb sp.s_skip_s
          (devSlowSpanBlk slowCap stride sp + sp.L_exit - 1) sp.t_cb_f (sp.θ_cb_f : ℝ) :=
    add_nonneg (mul_nonneg (komatsuTail_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLcb)))
      (devCbSubWinFailProbAt_nonneg z_os sp.z_cb_f hv.hD hv.hδ _ _ _ _)
  have h3 : 0 ≤ hostPausedSlotBound z_os L_h_f (D * Real.exp (-maxClockLogRate))
      sp.K₀_s sp.z_rh_f sp.θ_h_f sp.θ_hA_f sp.B_0_f sp.B_N_f sp.B_0_mk_f sp.θ_rest_f :=
    hostPausedSlotBound_nonneg z_os hLhf hDeff _ _ _ _ _ _ _ _
  have h4 : 0 ≤ komatsuTail sp.z_cb_s * (1 + fpHostSwRateMean * L_cb_s)
      + devCbSubWinFailProbAt z_os sp.z_cb_s D sp.δ_cb_s sp.s_skip_s
          (devSlowSpanBlk slowCap stride sp + sp.L_exit - 1) sp.t_cb_s (sp.θ_cb_s : ℝ) :=
    add_nonneg (mul_nonneg (komatsuTail_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLcb)))
      (devCbSubWinFailProbAt_nonneg z_os sp.z_cb_s hv.hD hv.hδ_s _ _ _ _)
  have h6 : 0 ≤ (((slowCap : ℕ) + sp.L_exit / stride + 1 : ℕ) : ℝ) * (2 * komatsuTail sp.z_g_s) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (komatsuTail_nonneg _))
  have h7 : 0 ≤ devBiasPosProbAt z_os sp.W_bias_s
      + (devBiasRateAt z_os * L_bias_s
        + devBiasLoadAt z_os * L_bias_s / ((stride : ℝ) * (D * Real.exp (-maxClockLogRate))))
          / (sp.k_bias : ℝ) :=
    add_nonneg (devBiasPosProbAt_pos z_os hv.hW_bias).le (div_nonneg (add_nonneg
      (mul_nonneg (devBiasRateAt_pos z_os).le hLb)
      (div_nonneg (mul_nonneg (devBiasLoadAt_pos z_os).le hLb)
        (mul_nonneg (Nat.cast_nonneg _) hDeff.le))) (Nat.cast_nonneg _))
  have h8 : 0 ≤ hostPausedStridedGeBound z_os L_h_s sp.K₀_s sp.z_rh_s sp.B_0_s sp.B_N_s :=
    hostPausedStridedGeBound_nonneg z_os hLhs _ _ _ _
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2)
    h3) h4) (Real.exp_pos _).le) h6) h7) h8

/-- **Deterministic `slowRing` anchor discharge (`devSlowGood_imp_sr_props`):**
given `DevSlowGood` on block `b` (plus `StaticClockOk`, `p.1 (.xiHostOs h) ≤ z_os`,
`p.1 (.devQuantStepG x) ≤ z_q`, and clean `pauseGateAccepts` + `devSafeReport` hypotheses), proves
`sr := devSlowRingAt ... (b + 1)` has FULL length `slowCap`, consecutive spacing `≥ stride`, and
strictly `< sr.length / 4` anchors with residual error `> ε_slow`. -/
theorem devSlowGood_imp_sr_props (dep : Deployment H R) (x : Option (Fin R))
    (slowCap : ℕ+) {stride win : ℕ} {tol D z_os z_q δ_cb : ℝ} {sp : DevSlowParams}
    (hv : DevSlowValid sp z_os slowCap stride win D δ_cb)
    {tBase t0 tRegLo tRegHi qPre : UnifiedSpace H R → ℕ → Time}
    {safeRep trueRes : UnifiedSpace H R → ℕ → ℝ}
    (p : UnifiedSpace H R) {b : ℕ}
    (hxos : p.1 (.xiHostOs (PathSample.devHost dep x)) ≤ z_os)
    (hq_le : p.1 (.devQuantStepG x) ≤ z_q)
    (htBase_le_q : ∀ j, tBase p j ≤ qPre p j)
    (ht0_reg : ∀ j, (b / sp.L_exit) * sp.L_exit + 1 - devSlowSpanBlk slowCap stride sp ≤ j →
      j < (b / sp.L_exit + 1) * sp.L_exit →
      tRegLo p (b / sp.L_exit) ≤ t0 p j ∧ t0 p j ≤ tRegHi p (b / sp.L_exit))
    (hgate_clean : ∀ j, win ≤ j →
      handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep x)) (qPre p j) - tBase p j ≤ δ_cb →
      pauseGateAccepts win tol D
        (fun i => PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
          (PathSample.devHost dep x) (handledAt (PathSample.hostPaused (extractHyper p.1)
            (extractDyn p.2) (PathSample.devHost dep x)) (qPre p i))) j = true)
    (hsafe_clean : ∀ j,
      handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep x)) (qPre p j) - tBase p j ≤ sp.δ_cb_s + sp.P_h →
      |PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep x j (t0 p j)
          (qPre p j)| ≤ devChernoffErrCore z_os sp.z_r_s z_q sp.z_p_s sp.z_g_s
            (sp.δ_cb_s + sp.P_h) →
      |safeRep p j - (j : ℝ) * D - trueRes p j|
        ≤ devChernoffErrCore z_os sp.z_r_s z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h))
    (hgood : DevSlowGood dep x slowCap stride win tol D tBase t0 tRegLo tRegHi qPre
      (fun q' j => handledAt (PathSample.hostPaused (extractHyper q'.1) (extractDyn q'.2)
        (PathSample.devHost dep x)) (qPre q' j)) z_os δ_cb sp p b) :
    let θ := extractHyper p.1; let ω := extractDyn p.2; let h := PathSample.devHost dep x
    let tcbCh := fun j => PathSample.hostReading θ ω h
      (handledAt (PathSample.hostPaused θ ω h) (qPre p j))
    let sr := devSlowRingAt slowCap stride win tol D tcbCh (safeRep p) (b + 1)
    let ε_slow := devChernoffErrCore z_os sp.z_r_s z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h)
    sr.length = (slowCap : ℕ)
      ∧ (∀ i (hi : i + 1 < sr.length), sr[i].1 + stride ≤ sr[i + 1].1)
      ∧ 2 * (sr.filter fun e => decide (ε_slow < |e.2 - trueRes p e.1|)).length
          < sr.length / 2 := by
  classical
  intro θ ω h tcbCh sr ε_slow
  set q := b / sp.L_exit
  set b₀ := q * sp.L_exit
  set span_blk := devSlowSpanBlk slowCap stride sp
  set k₀ := b₀ + 1 - span_blk
  set W_s := span_blk + sp.L_exit - 1
  set M := (slowCap : ℕ) + sp.L_exit / stride + 1
  set tl := devSlowTail stride win tol D tcbCh b₀ sp.L_exit k₀ M
  obtain ⟨hwarm, hreg_ok, hcb_f, hh_f, hcb_s, hout_s, hgp_s, hbias_s, hh_s⟩ := hgood
  have hb_ge : b₀ ≤ b := Nat.div_mul_le_self b sp.L_exit
  have hb_lt : b < b₀ + sp.L_exit := by
    have hdm : sp.L_exit * q + b % sp.L_exit = b := Nat.div_add_mod b sp.L_exit
    have hml := Nat.mod_lt b hv.hL_exit
    have hcomm : b₀ = sp.L_exit * q := mul_comm _ _
    omega
  have hb0_ge : 2 * win + span_blk + sp.s_skip_s ≤ b₀ := by
    have h1 : (2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1 ≤ q := hwarm
    have hdm := Nat.div_add_mod (2 * win + span_blk + sp.s_skip_s) sp.L_exit
    have hml := Nat.mod_lt (2 * win + span_blk + sp.s_skip_s) hv.hL_exit
    have hmul : ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1) * sp.L_exit ≤ b₀ :=
      Nat.mul_le_mul_right sp.L_exit h1
    have hcomm : ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1) * sp.L_exit
        = sp.L_exit * ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit) + sp.L_exit := by ring
    omega
  -- Step 1: Discharge `devSlowRingAt_full_and_fresh_of_unacc_le` on `[b + 1 - span_blk, b]`:
  have hsub_fresh : Finset.Icc (b + 1 - span_blk) b ⊆ Finset.Ico k₀ (k₀ + W_s) := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hunacc : ((Finset.Icc (b + 1 - span_blk) b).filter fun j =>
      pauseGateAccepts win tol D tcbCh j ≠ true).card ≤ sp.L_slack := by
    let B1 := (Finset.Ico k₀ (k₀ + W_s)).filter fun j => tBase p j + δ_cb < qPre p j
    let B2 := (Finset.Ico k₀ (k₀ + W_s)).filter fun j =>
      0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + δ_cb)
    have hsub : (Finset.Icc (b + 1 - span_blk) b).filter
          (fun j => pauseGateAccepts win tol D tcbCh j ≠ true) ⊆ B1 ∪ B2 := by
      intro j hj
      obtain ⟨hj_icc, hj_unacc⟩ := Finset.mem_filter.mp hj
      have hj_ico := hsub_fresh hj_icc
      by_contra hnot
      have hncb : qPre p j ≤ tBase p j + δ_cb :=
        not_lt.mp fun hc => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj_ico, hc⟩))
      have hnh : backlog (PathSample.hostPaused θ ω h) (tBase p j + δ_cb) ≤ 0 :=
        not_lt.mp fun hc => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj_ico, hc⟩))
      have hbl0 : backlog (PathSample.hostPaused θ ω h) (tBase p j + δ_cb) = 0 :=
        le_antisymm hnh (backlog_nonneg _ _)
      have hdel : handledAt (PathSample.hostPaused θ ω h) (qPre p j) - tBase p j ≤ δ_cb := by
        have h1 : handledAt (PathSample.hostPaused θ ω h) (qPre p j)
            ≤ handledAt (PathSample.hostPaused θ ω h) (tBase p j + δ_cb) :=
          handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hncb
        have h2 : handledAt (PathSample.hostPaused θ ω h) (tBase p j + δ_cb) = tBase p j + δ_cb :=
          by unfold handledAt; rw [hbl0, add_zero]
        linarith
      have hj_win : win ≤ j := by have := (Finset.mem_Icc.mp hj_icc).1; omega
      exact hj_unacc (hgate_clean j hj_win hdel)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
    have hB1 : B1.card < sp.θ_cb_f := hcb_f
    have hB2 : B2.card < sp.θ_h_f := hh_f
    have hsl := hv.hslack
    omega
  have hb_slow : ((slowCap : ℕ) + 1) * stride + sp.L_slack ≤ b + 1 := by
    change span_blk ≤ b + 1; omega
  obtain ⟨hsr_len, hsr_mem, hsr_gap⟩ := devSlowRingAt_full_and_fresh_of_unacc_le slowCap
    hv.hstr hv.hwin tol D tcbCh (safeRep p) (b := b) hb_slow hunacc
  refine ⟨hsr_len, hsr_gap, ?_⟩
  -- Step 2: Every dirty anchor `e ∈ sr` has `e.1 ∈ tl`, and fails one of the 4 bounded bad sets!
  have htl_props := devSlowTail_props slowCap hv.hstr hv.hwin tol D tcbCh (safeRep p)
    (b₀ := b₀) (L_exit := sp.L_exit) (k₀ := k₀)
  let D1 : Finset ℕ := (Finset.Ico k₀ (k₀ + W_s)).filter fun j => tBase p j + sp.δ_cb_s < qPre p j
  let D2 : Finset ℕ := tl.toFinset.filter fun j => p.2 (.devOutU x j) < devOutProbAtThreshold z_os sp.z_o_s
  let D3 : Finset ℕ := (Finset.univ.filter fun i : Fin tl.length =>
    0 < backlog (PathSample.devBiasEp θ ω dep x) (t0 p tl[i])).image fun i => tl[i]
  let D4 : Finset ℕ := (Finset.univ.filter fun i : Fin tl.length =>
    sp.P_h < backlog (PathSample.hostPaused θ ω h) (tBase p tl[i] + sp.δ_cb_s)).image fun i => tl[i]
  have hdirty_sub :
      ((sr.filter fun e => decide (ε_slow < |e.2 - trueRes p e.1|)).map Prod.fst).toFinset
        ⊆ D1 ∪ (D2 ∪ (D3 ∪ D4)) := by
    intro j hj
    rw [List.mem_toFinset, List.mem_map] at hj
    obtain ⟨e, he_f, rfl⟩ := hj
    obtain ⟨he_sr, he_gt⟩ := List.mem_filter.mp he_f
    have he_err_gt : ε_slow < |e.2 - trueRes p e.1| := decide_eq_true_eq.mp he_gt
    obtain ⟨he_lo, he_hi, he_val⟩ := hsr_mem e he_sr
    have he_lo' : b + 1 - span_blk ≤ e.1 := he_lo
    have he_ge_k0 : k₀ ≤ e.1 := by omega
    have he_in_tl : e.1 ∈ tl := htl_props.2.2.2.2 b hb_ge hb_lt e he_sr he_ge_k0
    obtain ⟨i_tl, hi_lt, hi_eq⟩ := List.getElem_of_mem he_in_tl
    let idx : Fin tl.length := ⟨i_tl, hi_lt⟩
    have hidx_eq : tl[idx] = e.1 := hi_eq
    have he_ico : e.1 ∈ Finset.Ico k₀ (k₀ + W_s) := Finset.mem_Ico.mpr ⟨he_ge_k0, by omega⟩
    by_contra hnot
    have hncb : qPre p e.1 ≤ tBase p e.1 + sp.δ_cb_s :=
      not_lt.mp fun hc => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he_ico, hc⟩))
    have hnout : devOutProbAtThreshold z_os sp.z_o_s ≤ p.2 (.devOutU x e.1) :=
      not_lt.mp fun hc => hnot (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he_in_tl, hc⟩)))
    have hnbias : ¬ 0 < backlog (PathSample.devBiasEp θ ω dep x) (t0 p e.1) := fun hc =>
      hnot (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rwa [hidx_eq]⟩, hidx_eq⟩))))
    have hnh : backlog (PathSample.hostPaused θ ω h) (tBase p e.1 + sp.δ_cb_s) ≤ sp.P_h :=
      not_lt.mp fun hc => hnot (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rwa [hidx_eq]⟩, hidx_eq⟩))))
    have hhan : handledAt (PathSample.hostPaused θ ω h) (qPre p e.1)
        ≤ tBase p e.1 + sp.δ_cb_s + sp.P_h := by
      have h1 : handledAt (PathSample.hostPaused θ ω h) (qPre p e.1)
          ≤ handledAt (PathSample.hostPaused θ ω h) (tBase p e.1 + sp.δ_cb_s) :=
        handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hncb
      have h2 : handledAt (PathSample.hostPaused θ ω h) (tBase p e.1 + sp.δ_cb_s)
          = (tBase p e.1 + sp.δ_cb_s)
            + backlog (PathSample.hostPaused θ ω h) (tBase p e.1 + sp.δ_cb_s) := rfl
      linarith
    have hbl_q : backlog (PathSample.hostPaused θ ω h) (qPre p e.1) ≤ sp.δ_cb_s + sp.P_h := by
      have : qPre p e.1 + backlog (PathSample.hostPaused θ ω h) (qPre p e.1)
          = handledAt (PathSample.hostPaused θ ω h) (qPre p e.1) := rfl
      linarith [htBase_le_q e.1]
    have hgp_e := hgp_s e.1 (List.mem_toFinset.mpr he_in_tl)
    have hm_in : PathSample.hostRegime θ h (t0 p e.1) ∈ Finset.Icc
        (PathSample.hostRegime θ h (tRegLo p q)) (PathSample.hostRegime θ h (tRegHi p q)) := by
      have hcomm_e : (q + 1) * sp.L_exit = b₀ + sp.L_exit := by dsimp only [b₀]; ring
      have hrg := ht0_reg e.1 he_ge_k0 (by omega)
      have hmono : ∀ {t₁ t₂ : Time}, t₁ ≤ t₂ →
          PathSample.hostRegime θ h t₁ ≤ PathSample.hostRegime θ h t₂ := fun {t₁ t₂} hle => by
        unfold PathSample.hostRegime regimeIdx
        exact Int.floor_mono (pausedPath_monotone _
          (mul_le_mul_of_nonneg_left hle (PathSample.logNorm_pos _ _ _).le))
      exact Finset.mem_Icc.mpr ⟨hmono hrg.1, hmono hrg.2⟩
    obtain ⟨hr_le, ho_le, hp_le⟩ := hreg_ok _ hm_in
    have hrep_bd := devTotalReportErr_abs_le_of_clean dep x p hxos hr_le ho_le hp_le hq_le
      hgp_e hnout hbl_q hnbias
    have hsafe_bd := hsafe_clean e.1 (by linarith) hrep_bd
    rw [he_val] at he_err_gt
    linarith
  have hsr_nodup : (sr.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hstr1 := hv.hstr
    have hgap' : ∀ k (hk : k + 1 < sr.length), sr[k].1 + stride ≤ sr[k + 1].1 := hsr_gap
    have hlt_imp : ∀ a c : Fin sr.length, a.val < c.val → sr[a.val].1 < sr[c.val].1 := by
      intro a c hac
      have hrec : ∀ d (hd : a.val + d + 1 < sr.length), sr[a.val].1 < sr[a.val + d + 1].1 := by
        intro d
        induction d with
        | zero => intro hd; simp only [add_zero]; have := hgap' a.val hd; omega
        | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have h2 := hgap' (a.val + d + 1) (by omega)
            have hidx : sr[a.val + (d + 1) + 1]'hd = sr[a.val + d + 1 + 1]'(by omega) := by congr 1
            rw [hidx]; omega
      have hd : c.val = a.val + (c.val - a.val - 1) + 1 := by omega
      have h1 := hrec (c.val - a.val - 1) (by omega)
      simpa only [← hd] using h1
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hlt' := hlt_imp ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩ hlt
      simp only [List.getElem_map] at hij
      exact absurd hij (Nat.ne_of_lt hlt')
    · have hgt' := hlt_imp ⟨j.val, by simpa using j.isLt⟩ ⟨i.val, by simpa using i.isLt⟩ hgt
      simp only [List.getElem_map] at hij
      exact absurd hij.symm (Nat.ne_of_lt hgt')
  have hfilt_nd :
      ((sr.filter fun e => decide (ε_slow < |e.2 - trueRes p e.1|)).map Prod.fst).Nodup :=
    hsr_nodup.sublist ((List.filter_sublist).map Prod.fst)
  have hlen_le : (sr.filter fun e => decide (ε_slow < |e.2 - trueRes p e.1|)).length
      ≤ (sp.θ_cb_s - 1) + (sp.k_out - 1) + (sp.k_bias - 1) + (sp.k_h - 1) := by
    have hcard_eq : (sr.filter fun e => decide (ε_slow < |e.2 - trueRes p e.1|)).length
        = ((sr.filter fun e => decide (ε_slow < |e.2 - trueRes p e.1|)).map
            Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hfilt_nd, List.length_map]
    rw [hcard_eq]
    have h1 := (Finset.card_le_card hdirty_sub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le D2 (D3 ∪ D4)
    have h3 := Finset.card_union_le D3 D4
    have hD1 : D1.card < sp.θ_cb_s := hcb_s
    have hD2 : D2.card < sp.k_out := hout_s
    have hD3 : D3.card ≤ sp.k_bias - 1 := by
      have him := Finset.card_image_le (f := fun i : Fin tl.length => tl[i])
        (s := Finset.univ.filter fun i : Fin tl.length =>
          0 < backlog (PathSample.devBiasEp θ ω dep x) (t0 p tl[i]))
      have hlt : (Finset.univ.filter fun i : Fin tl.length =>
          0 < backlog (PathSample.devBiasEp θ ω dep x) (t0 p tl[i])).card < sp.k_bias := hbias_s
      dsimp only [D3]; omega
    have hD4 : D4.card ≤ sp.k_h - 1 := by
      have him := Finset.card_image_le (f := fun i : Fin tl.length => tl[i])
        (s := Finset.univ.filter fun i : Fin tl.length =>
          sp.P_h < backlog (PathSample.hostPaused θ ω h) (tBase p tl[i] + sp.δ_cb_s))
      have hlt : (Finset.univ.filter fun i : Fin tl.length =>
          sp.P_h < backlog (PathSample.hostPaused θ ω h) (tBase p tl[i] + sp.δ_cb_s)).card
            < sp.k_h := hh_s
      dsimp only [D4]; omega
    omega
  rw [hsr_len]; have := hv.hdirty; omega

private theorem dcs_tcbChF_indep_core {H : Type} {R : ℕ}
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (v : (c : {c // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    {tBase : UnifiedSpace H R → ℕ → Time}
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (p₁ p₂ : UnifiedSpace H R)
    (hH : ∀ c, isNonDevBiasHyperCoord x c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, (∀ i m, d ≠ .devBiasCells x i m) → (∀ j, d ≠ .devOutU x j) →
      d ≠ .devReportGP x → p₁.2 d = p₂.2 d) :
    (fun j => PathSample.hostReading (extractHyper (hyperFreeze Ph v p₁.1)) (extractDyn p₁.2)
        (PathSample.devHost dep x)
        (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p₁.1)) (extractDyn p₁.2)
            (PathSample.devHost dep x))
          (StreamingWorld.fifoMax (fun b' => tBase p₁ b'
            + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p₁.1)) (extractDyn p₁.2)
                dep x b' (tBase p₁ b')) j)))
      = (fun j => PathSample.hostReading (extractHyper (hyperFreeze Ph v p₂.1)) (extractDyn p₂.2)
        (PathSample.devHost dep x)
        (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p₂.1)) (extractDyn p₂.2)
            (PathSample.devHost dep x))
          (StreamingWorld.fifoMax (fun b' => tBase p₂ b'
            + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p₂.1)) (extractDyn p₂.2)
                dep x b' (tBase p₂ b')) j))) := by
  set h := PathSample.devHost dep x
  have hH_cd : ∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c := fun c hc =>
    hH c (by cases c <;> simp [isClockDevHyperCoord, isNonDevBiasHyperCoord] at hc ⊢)
  have hD_cd : ∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d := fun d hd =>
    hD d (fun _ _ heq => by subst heq; simp [isClockDevDynCoord] at hd)
      (fun _ heq => by subst heq; simp [isClockDevDynCoord] at hd)
      (fun heq => by subst heq; simp [isClockDevDynCoord] at hd)
  have htB : ∀ b', tBase p₁ b' = tBase p₂ b' := fun b' => htBase_cd b' p₁ p₂ hH_cd hD_cd
  have hhf : ∀ c, isNonDevBiasHyperCoord x c →
      hyperFreeze Ph v p₁.1 c = hyperFreeze Ph v p₂.1 c := fun c hc => by
    by_cases hpc : Ph c
    · rw [hyperFreeze_pos hpc, hyperFreeze_pos hpc]
    · rw [hyperFreeze_neg hpc, hyperFreeze_neg hpc, hH c hc]
  have hread : PathSample.hostReading (extractHyper (hyperFreeze Ph v p₁.1)) (extractDyn p₁.2) h
      = PathSample.hostReading (extractHyper (hyperFreeze Ph v p₂.1)) (extractDyn p₂.2) h := by
    unfold PathSample.hostReading PathSample.hostOffsetScale PathSample.hostLogRateAt
      PathSample.rawHostLogRateAt PathSample.hostSkewScale PathSample.hostWanderAmp
      PathSample.hostWanderTime PathSample.logNorm
      extractHyper extractHyperCoord extractDyn extractDynCoord
    funext t; dsimp only
    have h1 := hhf (.hostOffsetScaleG h) (by simp [isNonDevBiasHyperCoord])
    have h2 := hhf (.hostSkewScaleG h) (by simp [isNonDevBiasHyperCoord])
    have h3 : ∀ k : Fin 2, hyperFreeze Ph v p₁.1 (.hostWanderAmpG h k)
        = hyperFreeze Ph v p₂.1 (.hostWanderAmpG h k) := fun k =>
      hhf _ (by simp [isNonDevBiasHyperCoord])
    have h4 : ∀ k : Fin 2, hyperFreeze Ph v p₁.1 (.hostWanderTimeG h k)
        = hyperFreeze Ph v p₂.1 (.hostWanderTimeG h k) := fun k =>
      hhf _ (by simp [isNonDevBiasHyperCoord])
    have d1 := hD (.hostOffsetG h) (by simp) (by simp) (by simp)
    have d2 := hD (.hostLogRateG h) (by simp) (by simp) (by simp)
    have d3 : ∀ k : Fin 2, p₁.2 (.hostWanderGP h k) = p₂.2 (.hostWanderGP h k) := fun k =>
      hD _ (by simp) (by simp) (by simp)
    simp only [h1, h2, h3, h4, d1, d2, d3]
  have hhp : PathSample.hostPaused (extractHyper (hyperFreeze Ph v p₁.1)) (extractDyn p₁.2) h
      = PathSample.hostPaused (extractHyper (hyperFreeze Ph v p₂.1)) (extractDyn p₂.2) h := by
    unfold PathSample.hostPaused PathSample.hostSwRate PathSample.hostPauseWeight
      PathSample.hostPauseMean₁ PathSample.hostPauseMean₂ PathSample.hostBlockLoad
      PathSample.hostGP PathSample.xiOs PathSample.xiNet PathSample.logNorm
      extractHyper extractHyperCoord extractDyn extractDynCoord
    have h1 := hhf (.swHostCells h) (by simp [isNonDevBiasHyperCoord])
    have h2 := hhf (.swHostRateG h) (by simp [isNonDevBiasHyperCoord])
    have h3 := hhf (.xiHostOs h) (by simp [isNonDevBiasHyperCoord])
    have h4 := hhf .xiGlobalNet (by simp [isNonDevBiasHyperCoord])
    have h5 := hhf (.xiHostNet h) (by simp [isNonDevBiasHyperCoord])
    have h6 : ∀ idx m, hyperFreeze Ph v p₁.1 (.hostRegimeParam h idx m)
        = hyperFreeze Ph v p₂.1 (.hostRegimeParam h idx m) := fun idx m =>
      hhf _ (by simp [isNonDevBiasHyperCoord])
    have h7 : ∀ idx, hyperFreeze Ph v p₁.1 (.hostModGP h idx)
        = hyperFreeze Ph v p₂.1 (.hostModGP h idx) := fun idx =>
      hhf _ (by simp [isNonDevBiasHyperCoord])
    have h8 : ∀ idx, hyperFreeze Ph v p₁.1 (.hostModTimeG h idx)
        = hyperFreeze Ph v p₂.1 (.hostModTimeG h idx) := fun idx =>
      hhf _ (by simp [isNonDevBiasHyperCoord])
    have d1 : ∀ idx m, p₁.2 (.hostPauseCells h idx m) = p₂.2 (.hostPauseCells h idx m) :=
      fun idx m => hD _ (by simp) (by simp) (by simp)
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, d1]
  have hreg : ∀ t, PathSample.hostRegime (extractHyper (hyperFreeze Ph v p₁.1))
        (PathSample.devHost dep x) t
      = PathSample.hostRegime (extractHyper (hyperFreeze Ph v p₂.1))
        (PathSample.devHost dep x) t := fun t => by
    unfold PathSample.hostRegime PathSample.hostSwRate PathSample.logNorm
      extractHyper extractHyperCoord
    have h1 := hhf (.swHostCells (PathSample.devHost dep x)) (by simp [isNonDevBiasHyperCoord])
    have h2 := hhf (.swHostRateG (PathSample.devHost dep x)) (by simp [isNonDevBiasHyperCoord])
    simp only [h1, h2]
  have hcb : ∀ b' t, PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p₁.1))
        (extractDyn p₁.2) dep x b' t
      = PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p₂.1))
        (extractDyn p₂.2) dep x b' t := fun b' t => by
    unfold PathSample.devCbJitter; dsimp only
    have hr := hreg t
    rw [hr]
    unfold PathSample.devGP PathSample.xiOs PathSample.logNorm
      extractHyper extractHyperCoord extractDyn extractDynCoord
    have h3 := hhf (.xiHostOs (PathSample.devHost dep x)) (by simp [isNonDevBiasHyperCoord])
    have h4 : ∀ idx m, hyperFreeze Ph v p₁.1 (.devRegimeParam x idx m)
        = hyperFreeze Ph v p₂.1 (.devRegimeParam x idx m) := fun idx m =>
      hhf _ (by simp [isNonDevBiasHyperCoord])
    have h5 : ∀ idx, hyperFreeze Ph v p₁.1 (.devModGP x idx)
        = hyperFreeze Ph v p₂.1 (.devModGP x idx) := fun idx =>
      hhf _ (by simp [isNonDevBiasHyperCoord])
    have h6 : ∀ idx, hyperFreeze Ph v p₁.1 (.devModTimeG x idx)
        = hyperFreeze Ph v p₂.1 (.devModTimeG x idx) := fun idx =>
      hhf _ (by simp [isNonDevBiasHyperCoord])
    have d1 := hD (.devCbExp x b') (by simp) (by simp) (by simp)
    simp only [h3, h4, h5, h6, d1]
  funext j; rw [hread, hhp]
  congr 1; exact congrArg (handledAt _)
    (congrFun (congrArg StreamingWorld.fifoMax (funext fun b' => by rw [htB b', hcb])) j)

open Classical in
/-- **Fixed-`ξ_os ≤ z_os` `slowRing` bad-block and exit-block lintegral bounds** under generic
macro freeze `unifiedFreezeHyper Ph v`. -/
theorem unified_devSlow_bad_and_exit_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (x : Option (Fin R))
    (hPh_os : Ph (.xiHostOs (PathSample.devHost dep x)))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs (PathSample.devHost dep x), hPh_os⟩ ≤ z_os)
    (slowCap : ℕ+) {stride win : ℕ}
    {tol D δ_cb L_step L_reg_s L_cb_s L_h_f L_bias_s L_h_s : ℝ} {sp : DevSlowParams}
    (hv : DevSlowValid sp z_os slowCap stride win D δ_cb)
    (hL_step : 0 ≤ L_step) (hLr : 0 ≤ L_reg_s) (hLcb : 0 ≤ L_cb_s)
    (hLhf : 0 < L_h_f) (hLb : 0 ≤ L_bias_s) (hLhs : 0 ≤ L_h_s)
    {tBase t0 tRegLo tRegHi : UnifiedSpace H R → ℕ → Time}
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_up : ∀ p k, tBase p (k + 1) - tBase p k ≤ L_step)
    (ht0_m : ∀ b, Measurable fun p => t0 p b)
    (ht0_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t0 p₁ b = t0 p₂ b)
    (ht0_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ t0 p k - t0 p i)
    (htRegLo_m : ∀ q, Measurable fun p => tRegLo p q)
    (htRegHi_m : ∀ q, Measurable fun p => tRegHi p q)
    (htRegLo_cd : ∀ q p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tRegLo p₁ q = tRegLo p₂ q)
    (htRegHi_cd : ∀ q p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tRegHi p₁ q = tRegHi p₂ q)
    (htReg_le : ∀ p q, tRegLo p q ≤ tRegHi p q)
    (htReg_span : ∀ p q, tRegHi p q - tRegLo p q ≤ L_reg_s)
    (hspan_cb : ∀ p q, devSlowWarmChunks slowCap stride win sp ≤ q →
      tBase p (q * sp.L_exit + sp.L_exit - 1)
        - tBase p ((q * sp.L_exit + 1 - devSlowSpanBlk slowCap stride sp) - sp.s_skip_s) ≤ L_cb_s)
    (hspan_hf : (((devSlowSpanBlk slowCap stride sp + sp.L_exit - 1) - 1 : ℕ) : ℝ) * L_step ≤ L_h_f)
    (hspan_bias : ∀ p q, devSlowWarmChunks slowCap stride win sp ≤ q →
      t0 p (q * sp.L_exit + sp.L_exit - 1)
        - t0 p (q * sp.L_exit + 1 - devSlowSpanBlk slowCap stride sp) ≤ L_bias_s)
    (hspan_hs : ∀ p q, devSlowWarmChunks slowCap stride win sp ≤ q →
      tBase p (q * sp.L_exit + sp.L_exit - 1)
        - tBase p (q * sp.L_exit + 1 - devSlowSpanBlk slowCap stride sp) ≤ L_h_s)
    (htcbCh_m : ∀ j, Measurable fun p : UnifiedSpace H R =>
      PathSample.hostReading (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
        (PathSample.devHost dep x)
        (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            (PathSample.devHost dep x))
          (StreamingWorld.fifoMax (fun b' => tBase p b'
            + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                dep x b' (tBase p b')) j)))
    (N_b : ℕ) :
    let h := PathSample.devHost dep x
    let qPre : UnifiedSpace H R → ℕ → Time := fun p j =>
      StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) j
    let tcb : UnifiedSpace H R → ℕ → Time := fun p j =>
      handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (qPre p j)
    let Good := fun p b => DevSlowGood dep x slowCap stride win tol D tBase t0 tRegLo tRegHi
      qPre tcb z_os δ_cb sp (unifiedFreezeHyper Ph v p) b
    let p_s :=
      devSlowChunkFailProb z_os slowCap stride D δ_cb L_reg_s L_cb_s L_h_f L_bias_s L_h_s sp
    HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * p_s
          + (((devSlowWarmChunks slowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ Good p (b - 1) ∧ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_s / (sp.L_exit : ℝ)) + 2)) := by
  classical
  intro h qPre tcb Good p_s
  set span_blk := devSlowSpanBlk slowCap stride sp
  set W_s := span_blk + sp.L_exit - 1
  set M := (slowCap : ℕ) + sp.L_exit / stride + 1
  have hWs_pos : 1 ≤ W_s := by
    have := hv.hstr; have := hv.hL_exit; have := slowCap.pos
    have hmul : 1 ≤ ((slowCap : ℕ) + 1) * stride := Nat.mul_pos (by omega) (by omega)
    dsimp only [W_s, span_blk, devSlowSpanBlk]; omega
  have hps_bds := devSlowChunkFailProb_bounds hv hLr hLcb hLhf.le hLb hLhs
  let C : UnifiedSpace H R → ℕ → Prop := fun p q =>
    DevSlowChunkGood dep x slowCap stride win tol D tBase t0 tRegLo tRegHi qPre tcb
      z_os δ_cb sp (unifiedFreezeHyper Ph v p) q
  have hGood_eq : Good = fun p b => True ∧ devSlowWarmChunks slowCap stride win sp ≤ b / sp.L_exit
      ∧ C p (b / sp.L_exit) := by funext p b; simp [Good, DevSlowGood, C]
  have hres := chunk_bad_and_exit_lintegral_le (G := fun _ => True) (C := C)
    (L := sp.L_exit) (q₀ := devSlowWarmChunks slowCap stride win sp)
    hv.hL_exit le_rfl hps_bds.1 hps_bds.2 (by simp) ?_ N_b
  · rw [hGood_eq]; simpa only [zero_add] using hres
  · intro q hq
    set b₀ := q * sp.L_exit
    set k₀ := b₀ + 1 - span_blk
    have hb0_ge : 2 * win + span_blk + sp.s_skip_s ≤ b₀ := by
      have h1 : (2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1 ≤ q := hq
      have hdm := Nat.div_add_mod (2 * win + span_blk + sp.s_skip_s) sp.L_exit
      have hml := Nat.mod_lt (2 * win + span_blk + sp.s_skip_s) hv.hL_exit
      have hmul : ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1) * sp.L_exit ≤ b₀ :=
        Nat.mul_le_mul_right sp.L_exit h1
      have hcomm : ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1) * sp.L_exit
          = sp.L_exit * ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit) + sp.L_exit := by ring
      omega
    have hs_le : sp.s_skip_s ≤ k₀ := by omega
    have hk0_end : k₀ + W_s - 1 = b₀ + sp.L_exit - 1 := by omega
    have htriv : unifiedMeasure {p : UnifiedSpace H R | ¬ C p q} ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
    unfold devSlowChunkFailProb
    rw [dcs_ofReal_min, le_min_iff]
    refine ⟨htriv, ?_⟩
    -- Define the frozen `tcbCh` and `tl` functions of `p`:
    let tcbChF : UnifiedSpace H R → ℕ → ℝ := fun p j =>
      PathSample.hostReading (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
        (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h)
          (StreamingWorld.fifoMax (fun b' => tBase p b'
            + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                dep x b' (tBase p b')) j))
    let tlF : UnifiedSpace H R → List ℕ := fun p =>
      devSlowTail stride win tol D (tcbChF p) b₀ sp.L_exit k₀ M
    -- Independence of `tcbChF` (and hence `tlF`) from `devOutU`, `devReportGP`, `devBias`:
    have htcbChF_indep_core : ∀ p₁ p₂,
        (∀ c, isNonDevBiasHyperCoord x c → p₁.1 c = p₂.1 c) →
        (∀ d, (∀ i m, d ≠ .devBiasCells x i m) → (∀ j, d ≠ .devOutU x j) → d ≠ .devReportGP x →
          p₁.2 d = p₂.2 d) → tcbChF p₁ = tcbChF p₂ :=
      fun p₁ p₂ hH hD => dcs_tcbChF_indep_core v dep x htBase_cd p₁ p₂ hH hD
    have htcbChF_indep_nonBias : ∀ p₁ p₂,
        (∀ c, isNonDevBiasHyperCoord x c → p₁.1 c = p₂.1 c) →
        (∀ d, isNonDevBiasDynCoord x d → p₁.2 d = p₂.2 d) → tcbChF p₁ = tcbChF p₂ :=
      fun p₁ p₂ hH hD => htcbChF_indep_core p₁ p₂ hH fun d h1 _ _ => hD d (by
        cases d with
        | devBiasCells x' i m =>
          simp only [isNonDevBiasDynCoord, ne_eq]; intro hx; subst hx; exact h1 i m rfl
        | _ => simp [isNonDevBiasDynCoord])
    have htcbChF_indep_out : ∀ p₁ p₂, p₁.1 = p₂.1 →
        (∀ d, (∀ j, d ≠ .devOutU x j) → p₁.2 d = p₂.2 d) → tcbChF p₁ = tcbChF p₂ :=
      fun p₁ p₂ h1 h2 => htcbChF_indep_core p₁ p₂ (fun c _ => congrFun h1 c) (fun d _ hne _ =>
        h2 d hne)
    have htcbChF_indep_gp : ∀ p₁ p₂, p₁.1 = p₂.1 →
        (∀ d, d ≠ .devReportGP x → p₁.2 d = p₂.2 d) → tcbChF p₁ = tcbChF p₂ := fun p₁ p₂ h1 h2 =>
      htcbChF_indep_core p₁ p₂ (fun c _ => congrFun h1 c) (fun d _ _ hne => h2 d hne)
    have htl_props := fun p => devSlowTail_props slowCap hv.hstr hv.hwin tol D (tcbChF p)
      (fun _ => 0) (b₀ := b₀) (L_exit := sp.L_exit) (k₀ := k₀)
    have htl_meas := devSlowTail_measurable (stride := stride) (win := win) (b₀ := b₀)
      (L_exit := sp.L_exit) (k₀ := k₀) (M := M) (tol := tol) (D := D) htcbCh_m ht0_m
    -- Union bound over the 10 sub-events inside `¬ C p q`:
    let E_r := {p : UnifiedSpace H R | ∃ m ∈ Finset.Icc
      (PathSample.hostRegime (extractHyper p.1) h (tRegLo p q))
      (PathSample.hostRegime (extractHyper p.1) h (tRegHi p q)),
      sp.z_r_s < p.1 (.devRegimeParam x 2 m)}
    let E_o := {p : UnifiedSpace H R | ∃ m ∈ Finset.Icc
      (PathSample.hostRegime (extractHyper p.1) h (tRegLo p q))
      (PathSample.hostRegime (extractHyper p.1) h (tRegHi p q)),
      sp.z_o_s < p.1 (.devRegimeParam x 4 m)}
    let E_p := {p : UnifiedSpace H R | ∃ m ∈ Finset.Icc
      (PathSample.hostRegime (extractHyper p.1) h (tRegLo p q))
      (PathSample.hostRegime (extractHyper p.1) h (tRegHi p q)),
      sp.z_p_s < p.1 (.devRegimeParam x 6 m)}
    let E_cbf := {p : UnifiedSpace H R | (sp.θ_cb_f : ℝ) ≤ (((Finset.Ico k₀ (k₀ + W_s)).filter
      fun j => tBase p j + δ_cb < StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            dep x b' (tBase p b')) j).card : ℝ)}
    let E_hf := {p : UnifiedSpace H R | sp.θ_h_f ≤ ((Finset.Ico k₀ (k₀ + W_s)).filter fun j =>
      0 < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
        (extractDyn p.2) h) (tBase p j + δ_cb)).card}
    let E_cbs := {p : UnifiedSpace H R | (sp.θ_cb_s : ℝ) ≤ (((Finset.Ico k₀ (k₀ + W_s)).filter
      fun j => tBase p j + sp.δ_cb_s < StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            dep x b' (tBase p b')) j).card : ℝ)}
    let E_out := {p : UnifiedSpace H R | (sp.k_out : ℝ) ≤ (((tlF p).toFinset.filter fun j =>
      p.2 (.devOutU x j) < devOutProbAtThreshold z_os sp.z_o_s).card : ℝ)}
    let E_gp := {p : UnifiedSpace H R | ∃ j ∈ (tlF p).toFinset, sp.z_g_s
      < |stationaryPath 1 1 (p.2 (.devReportGP x))
          (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|}
    let tsBias : UnifiedSpace H R → List Time := fun p => (tlF p).map (t0 p)
    let E_bias := {p : UnifiedSpace H R |
      t0 p k₀ ≤ t0 p (b₀ + sp.L_exit - 1) ∧ t0 p (b₀ + sp.L_exit - 1) - t0 p k₀ ≤ L_bias_s
      ∧ (∀ i : Fin (tsBias p).length, t0 p k₀ ≤ (tsBias p)[i]
          ∧ (tsBias p)[i] ≤ t0 p (b₀ + sp.L_exit - 1))
      ∧ (∀ (j : ℕ) (hj : j + 1 < (tsBias p).length),
          (stride : ℝ) * (D * Real.exp (-maxClockLogRate)) ≤ (tsBias p)[j + 1] - (tsBias p)[j])
      ∧ (sp.k_bias : ℝ) ≤ ((Finset.univ.filter fun i : Fin (tsBias p).length =>
          0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) dep x) (tsBias p)[i]).card : ℝ)}
    let tsH : UnifiedSpace H R → List Time := fun p => (tlF p).map fun j => tBase p j + sp.δ_cb_s
    let E_hs := {p : UnifiedSpace H R | sp.k_h ≤ (Finset.univ.filter fun i : Fin (tsH p).length =>
      sp.P_h < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
        (extractDyn p.2) h) (tsH p)[i]).card}
    have hcov : {p : UnifiedSpace H R | ¬ C p q}
        ⊆ E_r ∪ (E_o ∪ (E_p ∪ (E_cbf ∪ (E_hf ∪ (E_cbs ∪ (E_out ∪ (E_gp
            ∪ (E_bias ∪ E_hs)))))))) := by
      intro p hnc
      by_contra hnone
      simp only [Set.mem_union, not_or] at hnone
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hnone
      have htB_eq : ∀ j, tBase (unifiedFreezeHyper Ph v p) j = tBase p j := fun j =>
        unifiedFreezeHyper_clockDev_eq hPh v (fun _ _ hH hD => htBase_cd j _ _ hH hD) p
      have ht0_eq : ∀ j, t0 (unifiedFreezeHyper Ph v p) j = t0 p j := fun j =>
        unifiedFreezeHyper_clockDev_eq hPh v (fun _ _ hH hD => ht0_cd j _ _ hH hD) p
      have htRL_eq : tRegLo (unifiedFreezeHyper Ph v p) q = tRegLo p q :=
        unifiedFreezeHyper_clockDev_eq hPh v (fun _ _ hH hD => htRegLo_cd q _ _ hH hD) p
      have htRH_eq : tRegHi (unifiedFreezeHyper Ph v p) q = tRegHi p q :=
        unifiedFreezeHyper_clockDev_eq hPh v (fun _ _ hH hD => htRegHi_cd q _ _ hH hD) p
      have hreg_eq : ∀ t, PathSample.hostRegime (extractHyper (hyperFreeze Ph v p.1)) h t
          = PathSample.hostRegime (extractHyper p.1) h t := fun t =>
        hyperFreeze_hostRegime_eq hPh v p.1 h t
      have hp_not_m : ∀ (idx : Fin 8) (m : ℤ),
          (unifiedFreezeHyper Ph v p).1 (.devRegimeParam x idx m) = p.1 (.devRegimeParam x idx m) :=
        fun idx m => hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
      have hrt_eq : (unifiedFreezeHyper Ph v p).1 (.devReportTimeG x) = p.1 (.devReportTimeG x) :=
        hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
      have htl_eq : devSlowTail stride win tol D (fun j => PathSample.hostReading
            (extractHyper (unifiedFreezeHyper Ph v p).1)
            (extractDyn (unifiedFreezeHyper Ph v p).2) h
            (tcb (unifiedFreezeHyper Ph v p) j)) b₀ sp.L_exit k₀ M = tlF p := by
        dsimp only [tlF, tcbChF, tcb, qPre]; congr 1; funext j; simp_rw [htB_eq]; rfl
      apply hnc
      dsimp only [C, DevSlowChunkGood]
      have hgoal_iff : ∀ (l₁ l₂ : List ℕ), l₁ = l₂ →
          ((l₂.toFinset.filter fun j =>
              (unifiedFreezeHyper Ph v p).2 (.devOutU x j) < devOutProbAtThreshold z_os sp.z_o_s).card
              < sp.k_out
            ∧ (∀ j ∈ l₂.toFinset, |stationaryPath 1 1
                ((unifiedFreezeHyper Ph v p).2 (.devReportGP x))
                (t0 (unifiedFreezeHyper Ph v p) j / PathSample.logNorm (Real.log 2) (3 / 5)
                  ((unifiedFreezeHyper Ph v p).1 (.devReportTimeG x)))| ≤ sp.z_g_s)
            ∧ (Finset.univ.filter fun i : Fin l₂.length =>
                0 < backlog (PathSample.devBiasEp (extractHyper (unifiedFreezeHyper Ph v p).1)
                  (extractDyn (unifiedFreezeHyper Ph v p).2) dep x)
                  (t0 (unifiedFreezeHyper Ph v p) l₂[i])).card < sp.k_bias
            ∧ (Finset.univ.filter fun i : Fin l₂.length =>
                sp.P_h < backlog (PathSample.hostPaused (extractHyper (unifiedFreezeHyper Ph v p).1)
                  (extractDyn (unifiedFreezeHyper Ph v p).2) h)
                  (tBase (unifiedFreezeHyper Ph v p) l₂[i] + sp.δ_cb_s)).card < sp.k_h) →
          ((l₁.toFinset.filter fun j =>
              (unifiedFreezeHyper Ph v p).2 (.devOutU x j) < devOutProbAtThreshold z_os sp.z_o_s).card
              < sp.k_out
            ∧ (∀ j ∈ l₁.toFinset, |stationaryPath 1 1
                ((unifiedFreezeHyper Ph v p).2 (.devReportGP x))
                (t0 (unifiedFreezeHyper Ph v p) j / PathSample.logNorm (Real.log 2) (3 / 5)
                  ((unifiedFreezeHyper Ph v p).1 (.devReportTimeG x)))| ≤ sp.z_g_s)
            ∧ (Finset.univ.filter fun i : Fin l₁.length =>
                0 < backlog (PathSample.devBiasEp (extractHyper (unifiedFreezeHyper Ph v p).1)
                  (extractDyn (unifiedFreezeHyper Ph v p).2) dep x)
                  (t0 (unifiedFreezeHyper Ph v p) l₁[i])).card < sp.k_bias
            ∧ (Finset.univ.filter fun i : Fin l₁.length =>
                sp.P_h < backlog (PathSample.hostPaused (extractHyper (unifiedFreezeHyper Ph v p).1)
                  (extractDyn (unifiedFreezeHyper Ph v p).2) h)
                  (tBase (unifiedFreezeHyper Ph v p) l₁[i] + sp.δ_cb_s)).card < sp.k_h) := by
        intro l₁ l₂ h12; subst h12; exact id
      refine ⟨?_, ?_, ?_, ?_, hgoal_iff _ _ htl_eq ⟨?_, ?_, ?_, ?_⟩⟩
      · intro m hm
        have hm' : m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tRegLo p q))
            (PathSample.hostRegime (extractHyper p.1) h (tRegHi p q)) := by
          have hm0 : m ∈ Finset.Icc
              (PathSample.hostRegime (extractHyper (hyperFreeze Ph v p.1)) h
                (tRegLo (unifiedFreezeHyper Ph v p) q))
              (PathSample.hostRegime (extractHyper (hyperFreeze Ph v p.1)) h
                (tRegHi (unifiedFreezeHyper Ph v p) q)) := hm
          rwa [htRL_eq, htRH_eq, hreg_eq, hreg_eq] at hm0
        rw [hp_not_m, hp_not_m, hp_not_m]
        exact ⟨not_lt.mp fun hc => h1 ⟨m, hm', hc⟩, not_lt.mp fun hc => h2 ⟨m, hm', hc⟩,
          not_lt.mp fun hc => h3 ⟨m, hm', hc⟩⟩
      · dsimp only [qPre]; simp_rw [htB_eq, unifiedFreezeHyper_eq]
        by_contra hc; push Not at hc; exact h4 (show (sp.θ_cb_f : ℝ) ≤ _ by exact_mod_cast hc)
      · simp_rw [htB_eq, unifiedFreezeHyper_eq]; exact lt_of_not_ge h5
      · dsimp only [qPre]; simp_rw [htB_eq, unifiedFreezeHyper_eq]
        by_contra hc; push Not at hc; exact h6 (show (sp.θ_cb_s : ℝ) ≤ _ by exact_mod_cast hc)
      · simp_rw [unifiedFreezeHyper_eq]
        by_contra hc; push Not at hc; exact h7 (show (sp.k_out : ℝ) ≤ _ by exact_mod_cast hc)
      · intro j hj; simp_rw [ht0_eq, hrt_eq, unifiedFreezeHyper_eq]
        exact not_lt.mp fun hc => h8 ⟨j, hj, hc⟩
      · simp_rw [ht0_eq, unifiedFreezeHyper_eq]
        by_contra hc; push Not at hc
        apply h9
        have hlen_m : (tsBias p).length = (tlF p).length := by simp [tsBias]
        have hcard_eq : (Finset.univ.filter fun i : Fin (tsBias p).length =>
              0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) dep x) (tsBias p)[i]).card
            = (Finset.univ.filter fun i : Fin (tlF p).length =>
              0 < backlog (PathSample.devBiasEp (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) dep x) (t0 p (tlF p)[i])).card := by
          refine Finset.card_bij (fun i _ => ⟨i.val, hlen_m ▸ i.isLt⟩)
            (fun i hi => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hbl := (Finset.mem_filter.mp hi).2
              simp only [tsBias, Fin.getElem_fin, List.getElem_map] at hbl ⊢
              exact hbl)
            (fun i₁ _ i₂ _ heq => Fin.ext (Fin.mk.inj heq))
            (fun j hj => ⟨⟨j.val, hlen_m.symm ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by
                have hbl := (Finset.mem_filter.mp hj).2
                simp only [tsBias, Fin.getElem_fin, List.getElem_map] at hbl ⊢
                exact hbl⟩,
              Fin.ext rfl⟩)
        refine ⟨?_, hspan_bias p q hq, ?_, ?_, ?_⟩
        · have hst := ht0_step p (show k₀ ≤ b₀ + sp.L_exit - 1 by omega)
          have hnn : 0 ≤ Real.exp (-maxClockLogRate)
              * ((((b₀ + sp.L_exit - 1 : ℕ) : ℝ) - (k₀ : ℝ)) * D) :=
            mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr
              (by exact_mod_cast (show k₀ ≤ b₀ + sp.L_exit - 1 by omega))) hv.hD.le)
          linarith
        · intro i
          have hbd : k₀ ≤ (tlF p)[i.val]'(hlen_m ▸ i.isLt)
              ∧ (tlF p)[i.val]'(hlen_m ▸ i.isLt) < b₀ + sp.L_exit :=
            (htl_props p).2.2.1 ⟨i.val, hlen_m ▸ i.isLt⟩
          simp only [tsBias, Fin.getElem_fin, List.getElem_map]
          have h1 := ht0_step p hbd.1
          have h2 := ht0_step p (show (tlF p)[i.val]'(hlen_m ▸ i.isLt) ≤ b₀ + sp.L_exit - 1 by
            have := hbd.2; omega)
          have hnn1 : 0 ≤ Real.exp (-maxClockLogRate) * (((((tlF p)[i.val]'(hlen_m ▸ i.isLt) : ℕ) :
              ℝ) - (k₀ : ℝ)) * D) := mul_nonneg (Real.exp_pos _).le (mul_nonneg
            (sub_nonneg.mpr (by exact_mod_cast hbd.1)) hv.hD.le)
          have hnn2 : 0 ≤ Real.exp (-maxClockLogRate) * ((((b₀ + sp.L_exit - 1 : ℕ) : ℝ)
              - (((tlF p)[i.val]'(hlen_m ▸ i.isLt) : ℕ) : ℝ)) * D) :=
            mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr (by
              exact_mod_cast (show (tlF p)[i.val]'(hlen_m ▸ i.isLt) ≤ b₀ + sp.L_exit - 1 by
                have := hbd.2; omega))) hv.hD.le)
          exact ⟨by linarith, by linarith⟩
        · intro j hj
          have hj' : j + 1 < (tlF p).length := hlen_m ▸ hj
          have hgp : (tlF p)[j] + stride ≤ (tlF p)[j + 1] := (htl_props p).2.2.2.1 j hj'
          dsimp only [tsBias]; rw [List.getElem_map, List.getElem_map]
          have hst := ht0_step p (show (tlF p)[j] ≤ (tlF p)[j + 1] by omega)
          have hdiff : (stride : ℝ) ≤ (((tlF p)[j + 1] : ℕ) : ℝ) - (((tlF p)[j] : ℕ) : ℝ) := by
            have hcast : ((tlF p)[j] : ℝ) + (stride : ℝ) ≤ ((tlF p)[j + 1] : ℝ) := by
              exact_mod_cast hgp
            linarith
          have hmul : (stride : ℝ) * (D * Real.exp (-maxClockLogRate))
              ≤ Real.exp (-maxClockLogRate)
                * (((((tlF p)[j + 1] : ℕ) : ℝ) - (((tlF p)[j] : ℕ) : ℝ)) * D) := by
            have : (stride : ℝ) * (D * Real.exp (-maxClockLogRate))
                = Real.exp (-maxClockLogRate) * ((stride : ℝ) * D) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hv.hD.le)
              (Real.exp_pos _).le
          linarith
        · rw [hcard_eq]; exact_mod_cast hc
      · simp_rw [htB_eq, unifiedFreezeHyper_eq]
        by_contra hc; push Not at hc
        apply h10
        have hlen_m : (tsH p).length = (tlF p).length := by simp [tsH]
        have hcard_eq : (Finset.univ.filter fun i : Fin (tsH p).length =>
              sp.P_h < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h) (tsH p)[i]).card
            = (Finset.univ.filter fun i : Fin (tlF p).length =>
              sp.P_h < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h) (tBase p (tlF p)[i] + sp.δ_cb_s)).card := by
          refine Finset.card_bij (fun i _ => ⟨i.val, hlen_m ▸ i.isLt⟩)
            (fun i hi => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hbl := (Finset.mem_filter.mp hi).2
              simp only [tsH, Fin.getElem_fin, List.getElem_map] at hbl ⊢
              exact hbl)
            (fun i₁ _ i₂ _ heq => Fin.ext (Fin.mk.inj heq))
            (fun j hj => ⟨⟨j.val, hlen_m.symm ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by
                have hbl := (Finset.mem_filter.mp hj).2
                simp only [tsH, Fin.getElem_fin, List.getElem_map] at hbl ⊢
                exact hbl⟩,
              Fin.ext rfl⟩)
        dsimp only [E_hs, Set.mem_ofPred_eq]; rw [hcard_eq]; exact hc
    -- Bound all 10 terms:
    have hb_r := unified_devRegimeParam_exists_gt_prob_le dep x 2 hLr (fun p => htReg_le p q)
      (fun p => htReg_span p q) (htRegLo_m q) (htRegHi_m q) (htRegLo_cd q) (z := sp.z_r_s)
    have hb_o := unified_devRegimeParam_exists_gt_prob_le dep x 4 hLr (fun p => htReg_le p q)
      (fun p => htReg_span p q) (htRegLo_m q) (htRegHi_m q) (htRegLo_cd q) (z := sp.z_o_s)
    have hb_p := unified_devRegimeParam_exists_gt_prob_le dep x 6 hLr (fun p => htReg_le p q)
      (fun p => htReg_span p q) (htRegLo_m q) (htRegHi_m q) (htRegLo_cd q) (z := sp.z_p_s)
    have hb_cbf := unified_devCb_chernoff_at_xiOs_le hPh v dep x hPh_os hv_os
      hv.hD hv.hδ hv.ht_cbf hLcb hv.htc_f htBase_m htBase_step htBase_cd
      hs_le (by omega : 0 < W_s) (fun p => by rw [hk0_end]; exact hspan_cb p q hq)
      (θ := (sp.θ_cb_f : ℝ))
    have hb_hf := unified_hostPaused_slot_count_at_xiOs_le hPh v h hPh_os hv_os
      (D_eff := D * Real.exp (-maxClockLogRate)) (δ := δ_cb) (L_step := L_step) (L_ch := L_h_f)
      (a := k₀) (mul_pos hv.hD (Real.exp_pos _)) hL_step hLhf htBase_m
      (fun p i k hik => by linarith [htBase_step p hik]) htBase_up htBase_cd hWs_pos hspan_hf
      sp.K₀_s sp.z_rh_f sp.θ_h_f sp.θ_hA_f sp.B_0_f sp.B_N_f sp.B_0_mk_f sp.θ_rest_f
    have hb_cbs := unified_devCb_chernoff_at_xiOs_le hPh v dep x hPh_os hv_os
      hv.hD hv.hδ_s hv.ht_cbs hLcb hv.htc_s htBase_m htBase_step htBase_cd
      hs_le (by omega : 0 < W_s) (fun p => by rw [hk0_end]; exact hspan_cb p q hq)
      (θ := (sp.θ_cb_s : ℝ))
    have hb_out := unified_devOut_set_chernoff_le x M (b₀ + sp.L_exit)
      (S := fun p => (tlF p).toFinset) (fun p => (htl_props p).1) (fun p => (htl_props p).2.1)
      htl_meas.1 (fun p₁ p₂ h1 h2 => by
        dsimp only [tlF]; rw [htcbChF_indep_out p₁ p₂ h1 h2])
      (devOutProbAt_pos z_os sp.z_o_s).le hv.ht_out (k_out := (sp.k_out : ℝ))
    have hb_gp := unified_devReportGP_set_exists_prob_le x M (b₀ + sp.L_exit)
      (S := fun p => (tlF p).toFinset) (t0 := t0) (fun p => (htl_props p).1)
      (fun p => (htl_props p).2.1) htl_meas.1 ht0_m
      (fun p₁ p₂ h1 h2 => by dsimp only [tlF]; rw [htcbChF_indep_gp p₁ p₂ h1 h2])
      (fun p₁ p₂ hH hD => funext fun j => ht0_cd j p₁ p₂ (fun c _ => congrFun hH c)
        (fun d hd => hD d (by rintro rfl; simp [isClockDevDynCoord] at hd)))
      sp.z_g_s
    have hb_bias := unified_devBiasEp_strided_at_xiOs_le hPh v dep x hPh_os hv_os
      hv.hW_bias hLb
      (mul_pos (Nat.cast_pos (α := ℝ).mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hv.hstr))
        (mul_pos hv.hD (Real.exp_pos (-maxClockLogRate))))
      (by exact_mod_cast hv.hkb : (0 : ℝ) < (sp.k_bias : ℝ))
      (T_lo := fun p => t0 p k₀) (T_hi := fun p => t0 p (b₀ + sp.L_exit - 1)) (ts := tsBias)
      (ht0_m k₀) (ht0_m (b₀ + sp.L_exit - 1)) htl_meas.2.1 htl_meas.2.2
      (fun p₁ p₂ hH hD => ht0_cd k₀ p₁ p₂
        (fun c hc => hH c (by
          cases c <;> simp [isClockDevHyperCoord, isNonDevBiasHyperCoord] at hc ⊢))
        (fun d hd => hD d (by
          cases d <;> simp [isClockDevDynCoord, isNonDevBiasDynCoord] at hd ⊢)))
      (fun p₁ p₂ hH hD => ht0_cd (b₀ + sp.L_exit - 1) p₁ p₂
        (fun c hc => hH c (by
          cases c <;> simp [isClockDevHyperCoord, isNonDevBiasHyperCoord] at hc ⊢))
        (fun d hd => hD d (by
          cases d <;> simp [isClockDevDynCoord, isNonDevBiasDynCoord] at hd ⊢)))
      (fun p₁ p₂ hH hD => by
        dsimp only [tsBias, tlF]
        rw [htcbChF_indep_nonBias p₁ p₂ hH hD]
        congr 1; funext j; exact ht0_cd j p₁ p₂
          (fun c hc => hH c (by
            cases c <;> simp [isClockDevHyperCoord, isNonDevBiasHyperCoord] at hc ⊢))
          (fun d hd => hD d (by
            cases d <;> simp [isClockDevDynCoord, isNonDevBiasDynCoord] at hd ⊢)))
    have hb_hs := unified_hostPaused_strided_ge_at_xiOs_le hPh v h hPh_os hv_os
      (t₀ := fun p => tBase p k₀ + sp.δ_cb_s)
      (t₁ := fun p => tBase p (b₀ + sp.L_exit - 1) + sp.δ_cb_s) (ts := tsH)
      hLhs hv.hP_h
      (fun p => by
        have hst := htBase_step p (show k₀ ≤ b₀ + sp.L_exit - 1 by omega)
        have hnn : 0 ≤ Real.exp (-maxClockLogRate)
            * ((((b₀ + sp.L_exit - 1 : ℕ) : ℝ) - (k₀ : ℝ)) * D) :=
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr
            (by exact_mod_cast (show k₀ ≤ b₀ + sp.L_exit - 1 by omega))) hv.hD.le)
        linarith)
      (fun p => by linarith [hspan_hs p q hq])
      ((htBase_m k₀).add measurable_const)
      (fun p₁ p₂ hH hD => by rw [htBase_cd k₀ p₁ p₂ hH hD])
      (fun p i => by
        have hlen_m : (tsH p).length = (tlF p).length := by simp [tsH]
        have hbd : k₀ ≤ (tlF p)[i.val]'(hlen_m ▸ i.isLt)
            ∧ (tlF p)[i.val]'(hlen_m ▸ i.isLt) < b₀ + sp.L_exit :=
          (htl_props p).2.2.1 ⟨i.val, hlen_m ▸ i.isLt⟩
        simp only [tsH, Fin.getElem_fin, List.getElem_map]
        have h1 := htBase_step p hbd.1
        have h2 := htBase_step p (show (tlF p)[i.val]'(hlen_m ▸ i.isLt) ≤ b₀ + sp.L_exit - 1 by
          have := hbd.2; omega)
        have hnn1 : 0 ≤ Real.exp (-maxClockLogRate) * (((((tlF p)[i.val]'(hlen_m ▸ i.isLt) : ℕ) :
            ℝ) - (k₀ : ℝ)) * D) := mul_nonneg (Real.exp_pos _).le (mul_nonneg
          (sub_nonneg.mpr (by exact_mod_cast hbd.1)) hv.hD.le)
        have hnn2 : 0 ≤ Real.exp (-maxClockLogRate) * ((((b₀ + sp.L_exit - 1 : ℕ) : ℝ)
            - (((tlF p)[i.val]'(hlen_m ▸ i.isLt) : ℕ) : ℝ)) * D) :=
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr (by
            exact_mod_cast (show (tlF p)[i.val]'(hlen_m ▸ i.isLt) ≤ b₀ + sp.L_exit - 1 by
              have := hbd.2; omega))) hv.hD.le)
        exact ⟨by linarith, by linarith⟩)
      (fun p j hj => by
        have hlen_m : (tsH p).length = (tlF p).length := by simp [tsH]
        have hj' : j + 1 < (tlF p).length := hlen_m ▸ hj
        have hgp : (tlF p)[j] + stride ≤ (tlF p)[j + 1] := (htl_props p).2.2.2.1 j hj'
        dsimp only [tsH]; rw [List.getElem_map, List.getElem_map]
        have hst := htBase_step p (show (tlF p)[j] ≤ (tlF p)[j + 1] by omega)
        have hdiff : (stride : ℝ) ≤ (((tlF p)[j + 1] : ℕ) : ℝ) - (((tlF p)[j] : ℕ) : ℝ) := by
          have hcast : ((tlF p)[j] : ℝ) + (stride : ℝ) ≤ ((tlF p)[j + 1] : ℝ) := by
            exact_mod_cast hgp
          linarith
        have hmul : (stride : ℝ) * (D * Real.exp (-maxClockLogRate))
            ≤ Real.exp (-maxClockLogRate)
              * (((((tlF p)[j + 1] : ℕ) : ℝ) - (((tlF p)[j] : ℕ) : ℝ)) * D) := by
          have : (stride : ℝ) * (D * Real.exp (-maxClockLogRate))
              = Real.exp (-maxClockLogRate) * ((stride : ℝ) * D) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hv.hD.le)
            (Real.exp_pos _).le
        linarith [hv.hP_h_gap])
      sp.K₀_s sp.z_rh_s sp.B_0_s sp.B_N_s hv.hsplit_s
    have hu : unifiedMeasure {p : UnifiedSpace H R | ¬ C p q}
        ≤ unifiedMeasure E_r + (unifiedMeasure E_o + (unifiedMeasure E_p
          + (unifiedMeasure E_cbf + (unifiedMeasure E_hf + (unifiedMeasure E_cbs
            + (unifiedMeasure E_out + (unifiedMeasure E_gp
              + (unifiedMeasure E_bias + unifiedMeasure E_hs)))))))) := by
      refine (measure_mono hcov).trans ?_
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      exact measure_union_le _ _
    have hDeff : 0 < D * Real.exp (-maxClockLogRate) := mul_pos hv.hD (Real.exp_pos _)
    have hnn1 : 0 ≤ komatsuTail sp.z_r_s * (1 + fpHostSwRateMean * L_reg_s) :=
      mul_nonneg (komatsuTail_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLr))
    have hnn2 : 0 ≤ komatsuTail sp.z_o_s * (1 + fpHostSwRateMean * L_reg_s) :=
      mul_nonneg (komatsuTail_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLr))
    have hnn3 : 0 ≤ komatsuTail sp.z_p_s * (1 + fpHostSwRateMean * L_reg_s) :=
      mul_nonneg (komatsuTail_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLr))
    have hnn4 : 0 ≤ komatsuTail sp.z_cb_f * (1 + fpHostSwRateMean * L_cb_s)
        + devCbSubWinFailProbAt z_os sp.z_cb_f D δ_cb sp.s_skip_s W_s sp.t_cb_f (sp.θ_cb_f : ℝ) :=
      add_nonneg (mul_nonneg (komatsuTail_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLcb)))
        (devCbSubWinFailProbAt_nonneg z_os sp.z_cb_f hv.hD hv.hδ _ _ _ _)
    have hnn5 : 0 ≤ hostPausedSlotBound z_os L_h_f (D * Real.exp (-maxClockLogRate))
        sp.K₀_s sp.z_rh_f sp.θ_h_f sp.θ_hA_f sp.B_0_f sp.B_N_f sp.B_0_mk_f sp.θ_rest_f :=
      hostPausedSlotBound_nonneg z_os hLhf.le hDeff _ _ _ _ _ _ _ _
    have hnn6 : 0 ≤ komatsuTail sp.z_cb_s * (1 + fpHostSwRateMean * L_cb_s)
        + devCbSubWinFailProbAt z_os sp.z_cb_s D sp.δ_cb_s sp.s_skip_s W_s sp.t_cb_s
            (sp.θ_cb_s : ℝ) :=
      add_nonneg (mul_nonneg (komatsuTail_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hLcb)))
        (devCbSubWinFailProbAt_nonneg z_os sp.z_cb_s hv.hD hv.hδ_s _ _ _ _)
    have hnn7 : 0 ≤ Real.exp ((M : ℝ) * Real.log
        (1 + devOutProbAtThreshold z_os sp.z_o_s * (Real.exp sp.t_out_s - 1))
        - sp.t_out_s * (sp.k_out : ℝ)) := (Real.exp_pos _).le
    have hnn8 : 0 ≤ (M : ℝ) * (2 * komatsuTail sp.z_g_s) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (komatsuTail_nonneg _))
    have hnn9 : 0 ≤ devBiasPosProbAt z_os sp.W_bias_s
        + (devBiasRateAt z_os * L_bias_s
          + devBiasLoadAt z_os * L_bias_s / ((stride : ℝ) * (D * Real.exp (-maxClockLogRate))))
            / (sp.k_bias : ℝ) :=
      add_nonneg (devBiasPosProbAt_pos z_os hv.hW_bias).le (div_nonneg (add_nonneg
        (mul_nonneg (devBiasRateAt_pos z_os).le hLb)
        (div_nonneg (mul_nonneg (devBiasLoadAt_pos z_os).le hLb)
          (mul_nonneg (Nat.cast_nonneg _) hDeff.le))) (Nat.cast_nonneg _))
    have hnn10 : 0 ≤ hostPausedStridedGeBound z_os L_h_s sp.K₀_s sp.z_rh_s sp.B_0_s sp.B_N_s :=
      hostPausedStridedGeBound_nonneg z_os hLhs _ _ _ _
    refine hu.trans ?_
    refine (add_le_add hb_r (add_le_add hb_o (add_le_add hb_p (add_le_add hb_cbf
      (add_le_add hb_hf (add_le_add hb_cbs (add_le_add hb_out
        (add_le_add hb_gp (add_le_add hb_bias hb_hs))))))))).trans ?_
    rw [← ENNReal.ofReal_add hnn9 hnn10,
      ← ENNReal.ofReal_add hnn8 (add_nonneg hnn9 hnn10),
      ← ENNReal.ofReal_add hnn7 (add_nonneg hnn8 (add_nonneg hnn9 hnn10)),
      ← ENNReal.ofReal_add hnn6 (add_nonneg hnn7 (add_nonneg hnn8 (add_nonneg hnn9 hnn10))),
      ← ENNReal.ofReal_add hnn5 (add_nonneg hnn6 (add_nonneg hnn7
        (add_nonneg hnn8 (add_nonneg hnn9 hnn10)))),
      ← ENNReal.ofReal_add hnn4 (add_nonneg hnn5 (add_nonneg hnn6
        (add_nonneg hnn7 (add_nonneg hnn8 (add_nonneg hnn9 hnn10))))),
      ← ENNReal.ofReal_add hnn3 (add_nonneg hnn4 (add_nonneg hnn5 (add_nonneg hnn6
        (add_nonneg hnn7 (add_nonneg hnn8 (add_nonneg hnn9 hnn10)))))),
      ← ENNReal.ofReal_add hnn2 (add_nonneg hnn3 (add_nonneg hnn4 (add_nonneg hnn5
        (add_nonneg hnn6 (add_nonneg hnn7 (add_nonneg hnn8 (add_nonneg hnn9 hnn10))))))),
      ← ENNReal.ofReal_add hnn1 (add_nonneg hnn2 (add_nonneg hnn3 (add_nonneg hnn4
        (add_nonneg hnn5 (add_nonneg hnn6 (add_nonneg hnn7
          (add_nonneg hnn8 (add_nonneg hnn9 hnn10))))))))]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [W_s, M, span_blk]; linarith)

end DevChernoffSlowRing

end Unisono.Solutions.Adaptive.Unified
