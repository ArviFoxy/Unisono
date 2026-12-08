/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceDeviceBounds

/-!
# Regime-Switching-Invariant Tail Bounds on `UnifiedWorld` Slices

Replaces the naive additive `lamSw * W` switching penalty (which forced astronomically small
switch rates in far Gaussian tails) with the exact multiplicative regime-count union bound:
`P(∃ t ∈ [t₀, t₀ + W], a < Z (regime(t))) ≤ (2 + lamSw * W) * P(Z > a)`.

Because `2 + lamSw * W ≈ 2.03` even at the exact median switch rate `lamSw = 1 / 300 s⁻¹` (`0σ`)
over a `10 s` window, every tail bound below yields exponentially small probabilities at **realistic
`O(1σ–2σ)` switch rates**:

1. **Exact Dirac-1 renewal expectation (`Section 1`):**
   - `lintegral_pauseLaw_dirac_one_id`: `∫⁻ x, ENNReal.ofReal x ∂pauseLaw c (dirac 1) = ofReal c`.
   - `lintegral_regimeSpan_card_le`:
     `∫⁻ θ_d, ((Finset.Icc (regimeIdx t₀) (regimeIdx (t₀ + W))).card : ℝ≥0∞)`
     `≤ ENNReal.ofReal (2 + lamSw * W)`.
   - `dynHyperMeasure_exists_regime_param_gt_le`: generic regime-span union bound for any
     regime-indexed i.i.d. `N(0, 1)` coordinate family independent of its switching cells.
2. **Realistic-switch-rate corollaries (`Section 2`):**
   - `condMeasure_targetLatency_interval_gt_sw_le`: `≤ (2 + lamSw * W) * exp (-(z₀ ^ 2 / 2))`.
   - `condMeasure_devCbJitter_set_randTime_gt_sw_le`: callback jitter tail with multiplicative
     `(2 + lamSw * W)` (no additive `lamSw * W`).
   - `condMeasure_devOutlier_ge_randTime_multiband_sw_le`: multi-band binomial Chernoff device
     outlier bound with `(2 + lamSw * W)` multiplying only the Mills-ratio Gaussian tails.
   - `condMeasure_pkt_loss_k_of_n_randRel_sw_le`: `k`-of-`n` random-release packet drop/MAC loss
     bound with multiplicative `(2 + lamSw * W)`.
   - `condMeasure_pktJitter_set_gt_sw_le` and `condMeasure_macRetryDelay_set_gt_sw_le`:
     per-packet jitter and MAC retry delay bounds with multiplicative `(2 + lamSw * W)`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_monotone
  hasLaw_pausedPath_sub measurable_pausedPath lintegral_natCast_poisson)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Dirac-1 renewal mean and regime-span union bound -/

section RegimeSpanUnion

/-- Exact identity `sumLaw (Measure.dirac 1) n = Measure.dirac (n : ℝ)`. -/
private theorem sumLaw_dirac_one_eq (n : ℕ) :
    sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [sumLaw]
  | succ m ih =>
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
    change ((sumLaw (Measure.dirac (1 : ℝ)) m).prod (Measure.dirac (1 : ℝ))).map
      (fun p : ℝ × ℝ => p.1 + p.2) = Measure.dirac ((m + 1 : ℕ) : ℝ)
    rw [ih, Measure.dirac_prod_dirac, Measure.map_dirac' hadd, Nat.cast_succ]

private theorem unitUniform_Iio_le_sw (p : ℝ) : unitUniform (Set.Iio p) ≤ ENNReal.ofReal p := by
  unfold unitUniform
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, inv_one, one_mul]
  have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio p ⊆ Set.Ioo 0 (max 0 p) := fun x ⟨⟨h0, _⟩, hlt⟩ =>
    ⟨h0, lt_of_lt_of_le hlt (le_max_right _ _)⟩
  calc volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio p)
      ≤ volume (Set.Ioo (0 : ℝ) (max 0 p)) := measure_mono hsub
    _ = ENNReal.ofReal (max 0 p - 0) := Real.volume_Ioo
    _ = ENNReal.ofReal p := by
        rw [sub_zero]
        rcases le_total p 0 with hp | hp
        · rw [max_eq_left hp, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hp]
        · rw [max_eq_right hp]

/-- Exact mean of a Poisson(`c`) sum of unit jumps:
`∫⁻ x, ENNReal.ofReal x ∂pauseLaw c (Measure.dirac 1) = ENNReal.ofReal c`. -/
theorem lintegral_pauseLaw_dirac_one_id (c : ℝ≥0) :
    ∫⁻ x : ℝ, ENNReal.ofReal x ∂pauseLaw c (Measure.dirac (1 : ℝ)) = ENNReal.ofReal (c : ℝ) := by
  unfold pauseLaw
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal x ∂(poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n)
        = (n : ℝ≥0∞) * poissonMeasure c {n} := fun n => by
    rw [lintegral_smul_measure, sumLaw_dirac_one_eq n,
      lintegral_dirac' _ ENNReal.measurable_ofReal, smul_eq_mul, ENNReal.ofReal_natCast, mul_comm]
  simp_rw [hterm]
  rw [← lintegral_countable', lintegral_natCast_poisson c]

/-- For any switching-cell coordinate `sw` with law `cellsLaw 1 (dirac 1)` and rate `lamSw ≥ 0`,
the expected number of regimes visited on `[t₀, t₀ + W]` (`W ≥ 0`) is at most `2 + lamSw * W`. -/
theorem lintegral_regimeSpan_card_le {sw : DynHyperSpace H R → Cells}
    (hmp : MeasurePreserving sw dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {lamSw t₀ W : ℝ} (hlam : 0 ≤ lamSw) (hW : 0 ≤ W) :
    ∫⁻ θ_d : DynHyperSpace H R,
        ((Finset.Icc (regimeIdx (pausedPath (sw θ_d)) lamSw t₀)
          (regimeIdx (pausedPath (sw θ_d)) lamSw (t₀ + W))).card : ℝ≥0∞) ∂dynHyperMeasure
      ≤ ENNReal.ofReal (2 + lamSw * W) := by
  have hle : lamSw * t₀ ≤ lamSw * (t₀ + W) := by nlinarith
  have hdir0 : Measure.dirac (1 : ℝ) (Set.Iic (0 : ℝ)) = 0 := by simp
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hdir0 hle
  have hm_sub : Measurable fun c : Cells =>
      pausedPath c (lamSw * (t₀ + W)) - pausedPath c (lamSw * t₀) :=
    (measurable_pausedPath _).sub (measurable_pausedPath _)
  have hcomp_law : Measure.map (fun θ_d =>
        pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
      dynHyperMeasure
      = pauseLaw (Real.toNNReal (1 * (lamSw * (t₀ + W) - lamSw * t₀))) (Measure.dirac 1) := by
    have heq : (fun θ_d =>
          pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
        = (fun c => pausedPath c (lamSw * (t₀ + W)) - pausedPath c (lamSw * t₀)) ∘ sw := rfl
    rw [heq, ← Measure.map_map hm_sub hmp.measurable, hmp.map_eq, hlaw.map_eq]
    simp only [NNReal.coe_one]
  have hpt : ∀ θ_d : DynHyperSpace H R,
      ((Finset.Icc (regimeIdx (pausedPath (sw θ_d)) lamSw t₀)
          (regimeIdx (pausedPath (sw θ_d)) lamSw (t₀ + W))).card : ℝ≥0∞)
        ≤ ENNReal.ofReal 2 + ENNReal.ofReal
            (pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀)) := by
    intro θ_d
    set x := pausedPath (sw θ_d) (lamSw * t₀)
    set y := pausedPath (sw θ_d) (lamSw * (t₀ + W))
    have hxy : x ≤ y := pausedPath_monotone (sw θ_d) hle
    have hfl : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
    rw [Int.card_Icc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr hxy)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [regimeIdx]
    have htoNat : ((⌊y⌋ + 1 - ⌊x⌋).toNat : ℝ) = ((⌊y⌋ + 1 - ⌊x⌋ : ℤ) : ℝ) := by
      have hnn : 0 ≤ ⌊y⌋ + 1 - ⌊x⌋ := by omega
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [htoNat]
    push_cast
    linarith [Int.floor_le y, Int.sub_one_lt_floor x]
  have hm_inc : Measurable fun θ_d : DynHyperSpace H R =>
      pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀) :=
    hm_sub.comp hmp.measurable
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ← lintegral_map ENNReal.measurable_ofReal hm_inc, hcomp_law, lintegral_pauseLaw_dirac_one_id]
  have hdiff : 1 * (lamSw * (t₀ + W) - lamSw * t₀) = lamSw * W := by ring
  rw [hdiff, Real.coe_toNNReal _ (mul_nonneg hlam hW),
    ← ENNReal.ofReal_add (by norm_num) (mul_nonneg hlam hW)]

/-- **Master regime-span Gaussian union bound on `dynHyperMeasure`:**
for any switching-cell coordinate `swCoord` with measurable `swVal : swCoord.1.Val → Cells`
and any regime-indexed family `param : ℤ → DynHyperCoord H R` of `N(0, 1)` coordinates disjoint from
`swCoord`, the probability that `a < pVal m (θ_d (param m))` for SOME regime `m` active during
`[t₀, t₀ + W]` is at most `ENNReal.ofReal (2 + lamSw * W) * gaussianReal 0 1 (Set.Ioi a)`. -/
theorem dynHyperMeasure_exists_regime_param_gt_le
    (swCoord : DynHyperCoord H R) (swVal : swCoord.1.Val → Cells) (hsw_m : Measurable swVal)
    (param : ℤ → DynHyperCoord H R) (pVal : (m : ℤ) → (param m).1.Val → ℝ)
    (hp_m : ∀ m, Measurable (pVal m))
    (hdisj : ∀ m, param m ≠ swCoord)
    (hsw_law : Measure.map swVal (hyperCoordLaw swCoord.1) = cellsLaw 1 (Measure.dirac (1 : ℝ)))
    (hp_law : ∀ m, Measure.map (pVal m) (hyperCoordLaw (param m).1) = gaussianReal 0 1)
    {lamSw W : ℝ} (t₀ : ℝ) (hlam : 0 ≤ lamSw) (hW : 0 ≤ W) (a : ℝ) :
    let sw : DynHyperSpace H R → Cells := fun θ_d => swVal (θ_d swCoord)
    let m₀ : DynHyperSpace H R → ℤ := fun θ_d => regimeIdx (pausedPath (sw θ_d)) lamSw t₀
    let m₁ : DynHyperSpace H R → ℤ := fun θ_d => regimeIdx (pausedPath (sw θ_d)) lamSw (t₀ + W)
    dynHyperMeasure {θ_d : DynHyperSpace H R |
        ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), a < pVal m (θ_d (param m))}
      ≤ ENNReal.ofReal (2 + lamSw * W) * gaussianReal 0 1 (Set.Ioi a) := by
  classical
  intro sw m₀ m₁
  let P : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = param m
  have hsw_notP : ¬ P swCoord := by
    rintro ⟨m, hm⟩; exact hdisj m hm.symm
  let e := splitPiEquiv P (fun c : DynHyperCoord H R => c.1.Val)
  let μ₁ := Measure.infinitePi (fun c : {c : DynHyperCoord H R // P c} => hyperCoordLaw c.1.1)
  let μ₂ := Measure.infinitePi (fun c : {c : DynHyperCoord H R // ¬ P c} => hyperCoordLaw c.1.1)
  have : IsProbabilityMeasure μ₁ := by unfold μ₁; infer_instance
  have : IsProbabilityMeasure μ₂ := by unfold μ₂; infer_instance
  have hmp_e : MeasurePreserving e dynHyperMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P (fun c : DynHyperCoord H R => hyperCoordLaw c.1)
  have hmp_symm : MeasurePreserving e.symm (μ₁.prod μ₂) dynHyperMeasure := hmp_e.symm
  have hmp_sw : MeasurePreserving sw dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
    have h1 := mp_dynHyper_coord (H := H) (R := R) swCoord
    exact ⟨hsw_m.comp h1.measurable, by
      change Measure.map (swVal ∘ fun θ_d : DynHyperSpace H R => θ_d swCoord) dynHyperMeasure = _
      rw [← Measure.map_map hsw_m h1.measurable, h1.map_eq, hsw_law]⟩
  have hmp_p : ∀ m : ℤ, MeasurePreserving
      (fun u : ∀ c : {c : DynHyperCoord H R // P c}, c.1.1.Val =>
        pVal m (u ⟨param m, ⟨m, rfl⟩⟩))
      μ₁ (gaussianReal 0 1) := fun m => by
    have h1 : MeasurePreserving
        (fun u : ∀ c : {c : DynHyperCoord H R // P c}, c.1.1.Val => u ⟨param m, ⟨m, rfl⟩⟩)
        μ₁ (hyperCoordLaw (param m).1) :=
      measurePreserving_eval_infinitePi
        (fun c : {c : DynHyperCoord H R // P c} => hyperCoordLaw c.1.1) ⟨param m, ⟨m, rfl⟩⟩
    exact ⟨(hp_m m).comp h1.measurable, by
      change Measure.map (pVal m ∘ fun u => u ⟨param m, ⟨m, rfl⟩⟩) μ₁ = _
      rw [← Measure.map_map (hp_m m) h1.measurable, h1.map_eq, hp_law m]⟩
  let sw₂ : (∀ c : {c : DynHyperCoord H R // ¬ P c}, c.1.1.Val) → Cells :=
    fun v => swVal (v ⟨swCoord, hsw_notP⟩)
  let m₀₂ := fun v => regimeIdx (pausedPath (sw₂ v)) lamSw t₀
  let m₁₂ := fun v => regimeIdx (pausedPath (sw₂ v)) lamSw (t₀ + W)
  have hsw_symm : ∀ u v, sw (e.symm (u, v)) = sw₂ v := fun u v => by
    dsimp only [sw, sw₂, e, splitPiEquiv]
    congr 1; exact dite_eq_right hsw_notP
  have hp_symm : ∀ m u v, pVal m (e.symm (u, v) (param m))
      = pVal m (u ⟨param m, ⟨m, rfl⟩⟩) := fun m u v => by
    dsimp only [e, splitPiEquiv]
    congr 1; exact dite_eq_left ⟨m, rfl⟩
  let S_orig : Set (DynHyperSpace H R) :=
    {θ_d | ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), a < pVal m (θ_d (param m))}
  let S_prod : Set ((∀ c : {c : DynHyperCoord H R // P c}, c.1.1.Val)
      × (∀ c : {c : DynHyperCoord H R // ¬ P c}, c.1.1.Val)) :=
    {p | ∃ m ∈ Finset.Icc (m₀₂ p.2) (m₁₂ p.2), a < pVal m (p.1 ⟨param m, ⟨m, rfl⟩⟩)}
  have hpre : e.symm ⁻¹' S_orig = S_prod := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_orig, S_prod, m₀, m₁, m₀₂, m₁₂,
      hsw_symm, hp_symm]
  have hsw₂_m : Measurable sw₂ :=
    hsw_m.comp (measurable_pi_apply (⟨swCoord, hsw_notP⟩ : {c : DynHyperCoord H R // ¬ P c}))
  have hm₀₂_m : Measurable m₀₂ :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp hsw₂_m)
  have hm₁₂_m : Measurable m₁₂ :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp hsw₂_m)
  have hS_prod_m : MeasurableSet S_prod := by
    have hu : S_prod = ⋃ m : ℤ,
        ({p | m₀₂ p.2 ≤ m} ∩ {p | m ≤ m₁₂ p.2}
          ∩ {p | a < pVal m (p.1 ⟨param m, ⟨m, rfl⟩⟩)}) := by
      ext ⟨u, v⟩; simp [S_prod, Finset.mem_Icc, and_assoc]
    rw [hu]
    exact MeasurableSet.iUnion fun m =>
      ((measurableSet_le (hm₀₂_m.comp measurable_snd) measurable_const).inter
        (measurableSet_le measurable_const (hm₁₂_m.comp measurable_snd))).inter
        (measurableSet_lt measurable_const ((hmp_p m).measurable.comp measurable_fst))
  have hS_orig_m : MeasurableSet S_orig := by
    have heq : S_orig = e ⁻¹' S_prod := by
      ext θ_d
      have h1 : e.symm (e θ_d) ∈ S_orig ↔ e θ_d ∈ S_prod := by
        simpa [Set.mem_preimage] using congrArg (e θ_d ∈ ·) hpre
      rwa [e.symm_apply_apply] at h1
    rw [heq]
    exact hS_prod_m.preimage hmp_e.measurable
  rw [← hmp_symm.measure_preimage hS_orig_m.nullMeasurableSet, hpre,
    ← setLIntegral_one, ← lintegral_indicator hS_prod_m,
    lintegral_prod_symm _ (measurable_const.indicator hS_prod_m).aemeasurable]
  have hinner : ∀ v, ∫⁻ u, S_prod.indicator (fun _ => (1 : ℝ≥0∞)) (u, v) ∂μ₁
      ≤ ((Finset.Icc (m₀₂ v) (m₁₂ v)).card : ℝ≥0∞) * gaussianReal 0 1 (Set.Ioi a) := fun v => by
    let T : Set (∀ c : {c : DynHyperCoord H R // P c}, c.1.1.Val) :=
      ⋃ m ∈ Finset.Icc (m₀₂ v) (m₁₂ v), {u | a < pVal m (u ⟨param m, ⟨m, rfl⟩⟩)}
    have hTm : MeasurableSet T := Finset.measurableSet_biUnion _ fun m _ =>
      measurableSet_lt measurable_const (hmp_p m).measurable
    have hind : (fun u => S_prod.indicator (fun _ => (1 : ℝ≥0∞)) (u, v))
        = T.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext u
      by_cases h : (u, v) ∈ S_prod
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by simpa [T, S_prod] using h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by simpa [T, S_prod] using h)]
    rw [hind, lintegral_indicator hTm, setLIntegral_one]
    calc μ₁ T ≤ ∑ m ∈ Finset.Icc (m₀₂ v) (m₁₂ v),
            μ₁ {u | a < pVal m (u ⟨param m, ⟨m, rfl⟩⟩)} := measure_biUnion_finset_le _ _
      _ = ∑ _m ∈ Finset.Icc (m₀₂ v) (m₁₂ v), gaussianReal 0 1 (Set.Ioi a) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          exact (hmp_p m).measure_preimage measurableSet_Ioi.nullMeasurableSet
      _ = ((Finset.Icc (m₀₂ v) (m₁₂ v)).card : ℝ≥0∞) * gaussianReal 0 1 (Set.Ioi a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine (lintegral_mono hinner).trans ?_
  have hm_card₂ : Measurable fun v => ((Finset.Icc (m₀₂ v) (m₁₂ v)).card : ℝ≥0∞) := by
    have heq : (fun v => ((Finset.Icc (m₀₂ v) (m₁₂ v)).card : ℝ≥0∞))
        = (fun z : ℤ => ((z.toNat : ℕ) : ℝ≥0∞)) ∘ fun v => m₁₂ v + 1 - m₀₂ v := by
      funext v; simp [Int.card_Icc]
    rw [heq]
    exact measurable_from_top.comp ((hm₁₂_m.add measurable_const).sub hm₀₂_m)
  rw [lintegral_mul_const _ hm_card₂]
  have hcard_eq : ∫⁻ v, ((Finset.Icc (m₀₂ v) (m₁₂ v)).card : ℝ≥0∞) ∂μ₂
      = ∫⁻ θ_d, ((Finset.Icc (m₀ θ_d) (m₁ θ_d)).card : ℝ≥0∞) ∂dynHyperMeasure := by
    have hm_card : Measurable fun θ_d => ((Finset.Icc (m₀ θ_d) (m₁ θ_d)).card : ℝ≥0∞) := by
      have hm₀_m : Measurable m₀ :=
        Int.measurable_floor.comp ((measurable_pausedPath _).comp hmp_sw.measurable)
      have hm₁_m : Measurable m₁ :=
        Int.measurable_floor.comp ((measurable_pausedPath _).comp hmp_sw.measurable)
      have heq : (fun θ_d => ((Finset.Icc (m₀ θ_d) (m₁ θ_d)).card : ℝ≥0∞))
          = (fun z : ℤ => ((z.toNat : ℕ) : ℝ≥0∞)) ∘ fun θ_d => m₁ θ_d + 1 - m₀ θ_d := by
        funext θ_d; simp [Int.card_Icc]
      rw [heq]
      exact measurable_from_top.comp ((hm₁_m.add measurable_const).sub hm₀_m)
    rw [← hmp_symm.lintegral_comp hm_card]
    have hm_comp : Measurable fun a => ((Finset.Icc (m₀ (e.symm a)) (m₁ (e.symm a))).card : ℝ≥0∞) :=
      hm_card.comp hmp_symm.measurable
    change _ = ∫⁻ a, ((Finset.Icc (m₀ (e.symm a)) (m₁ (e.symm a))).card : ℝ≥0∞) ∂(μ₁.prod μ₂)
    rw [lintegral_prod_symm _ hm_comp.aemeasurable]
    have hconst : ∀ v, ∫⁻ u, ((Finset.Icc (m₀ (e.symm (u, v))) (m₁ (e.symm (u, v)))).card : ℝ≥0∞)
        ∂μ₁ = ((Finset.Icc (m₀₂ v) (m₁₂ v)).card : ℝ≥0∞) := fun v => by
      simp_rw [m₀, m₁, hsw_symm]
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [hconst]
  rw [hcard_eq]
  exact mul_le_mul_left (lintegral_regimeSpan_card_le hmp_sw hlam hW) _

end RegimeSpanUnion

/-! ## Section 2: Realistic-switch-rate interval and multi-band tail bounds -/

section RealisticSwitchBounds

/-- **Target-latency interval upper bound at realistic switch rates (`0σ`):**
no additive `lamSw * W` term — only `(2 + staticTargetSwRate θ_s * W) * exp (-(z₀ ^ 2 / 2))`! -/
theorem condMeasure_targetLatency_interval_gt_sw_le (θ_s : StaticHyperSpace H R)
    {t₀ W z₀ L_hi : ℝ} (hW : 0 ≤ W) (hz0 : 0 ≤ z₀)
    (hL : (1 / 20 : ℝ) * Real.exp ((7 / 20 : ℝ) * z₀ + 1 / 2) ≤ L_hi) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          L_hi < PathSample.targetLatencyAt (extractHyper (assembleRaw θ_s q).1) t}
      ≤ ENNReal.ofReal ((2 + staticTargetSwRate θ_s * W) * Real.exp (-(z₀ ^ 2 / 2))) := by
  let lamSw := staticTargetSwRate θ_s
  have hlam : 0 ≤ lamSw := (PathSample.logNorm_pos _ _ _).le
  let swCoord : DynHyperCoord H R := ⟨.swTargetCells, rfl⟩
  let param : ℤ → DynHyperCoord H R := fun m => ⟨.targetRegimeParam 0 m, rfl⟩
  have hspan := dynHyperMeasure_exists_regime_param_gt_le swCoord id measurable_id
    param (fun _ => id) (fun _ => measurable_id)
    (fun m hm => by
      have hval := congrArg Subtype.val hm
      dsimp only [swCoord, param] at hval; cases hval)
    (by simp [swCoord, hyperCoordLaw])
    (fun m => by simp [param, hyperCoordLaw]) t₀ hlam hW z₀
  let B : Set (DynHyperSpace H R) := {θ_d | ∃ m ∈ Finset.Icc
    (regimeIdx (pausedPath (θ_d swCoord)) lamSw t₀)
    (regimeIdx (pausedPath (θ_d swCoord)) lamSw (t₀ + W)), z₀ < θ_d (param m)}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
      ∃ t ∈ Set.Icc t₀ (t₀ + W),
        L_hi < PathSample.targetLatencyAt (extractHyper (assembleRaw θ_s q).1) t}
      ⊆ B ×ˢ Set.univ := by
    intro q ⟨t, ⟨ht0, ht1⟩, hgt⟩
    refine ⟨?_, trivial⟩
    by_contra hnot
    simp only [B, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    set m := PathSample.targetRegime (extractHyper (assembleRaw θ_s q).1) t
    have hm_mem : m ∈ Finset.Icc
        (regimeIdx (pausedPath (q.1 swCoord)) lamSw t₀)
        (regimeIdx (pausedPath (q.1 swCoord)) lamSw (t₀ + W)) := by
      have hmeq : m = regimeIdx (pausedPath (q.1 swCoord)) lamSw t := by
        dsimp only [m]; rw [sliceHyper_eq θ_s q]; rfl
      rw [hmeq, Finset.mem_Icc]
      exact ⟨Int.floor_mono (pausedPath_monotone _ (by nlinarith)),
        Int.floor_mono (pausedPath_monotone _ (by nlinarith))⟩
    have hz_le : q.1 (param m) ≤ z₀ := hnot m hm_mem
    have hlat_le : PathSample.targetLatencyAt (extractHyper (assembleRaw θ_s q).1) t ≤ L_hi := by
      rw [sliceHyper_eq θ_s q]
      unfold PathSample.targetLatencyAt PathSample.logNorm
      dsimp only
      rw [Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
      have hgp : |PathSample.targetGP (sliceHyper θ_s q.1) t| ≤ 1 := by
        unfold PathSample.targetGP
        exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ t
      have hs0 := sigmoid_pos (sliceHyper θ_s q.1 (.targetRegimeParam 1 m))
      have hs1 := sigmoid_lt_one (sliceHyper θ_s q.1 (.targetRegimeParam 1 m))
      have h1 := (abs_le.mp hgp).2
      have hmul : (1 / 2 : ℝ) * sigmoid (sliceHyper θ_s q.1 (.targetRegimeParam 1 m))
          * PathSample.targetGP (sliceHyper θ_s q.1) t ≤ 1 / 2 := by nlinarith
      have harg : (7 / 20 : ℝ) * sliceHyper θ_s q.1 (.targetRegimeParam 0 m)
          + (1 / 2 : ℝ) * sigmoid (sliceHyper θ_s q.1 (.targetRegimeParam 1 m))
            * PathSample.targetGP (sliceHyper θ_s q.1) t
          ≤ (7 / 20 : ℝ) * z₀ + 1 / 2 := by
        have hparam : sliceHyper θ_s q.1 (.targetRegimeParam 0 m) = q.1 (param m) := rfl
        linarith
      have hmeq2 : PathSample.targetRegime (sliceHyper θ_s q.1) t = m := by
        dsimp only [m]; rw [sliceHyper_eq θ_s q]
      rw [hmeq2]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)).trans hL
    linarith
  calc condMeasure _ ≤ condMeasure (B ×ˢ Set.univ) := measure_mono hsub
    _ = dynHyperMeasure B := by
        unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (2 + lamSw * W) * gaussianReal 0 1 (Set.Ioi z₀) := hspan
    _ ≤ ENNReal.ofReal (2 + lamSw * W) * ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) :=
        mul_le_mul_right (by simpa [neg_div] using gaussianReal_Ioi_le_exp hz0) _
    _ = ENNReal.ofReal ((2 + lamSw * W) * Real.exp (-(z₀ ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_mul (by nlinarith)]

/-- **Random-time device callback jitter bound at realistic switch rates (`0σ`):**
no additive `lamSw * W` term — only `(2 + staticHostSwRate θ_s h * W) * exp (-(z₀ ^ 2 / 2))`! -/
theorem condMeasure_devCbJitter_set_randTime_gt_sw_le (dep : Deployment H R) (x : Option (Fin R))
    (θ_s : StaticHyperSpace H R) (t₀ W : Time) (hW : 0 ≤ W) (S : Finset ℕ)
    (tOf : ℕ → DynHyperSpace H R × DynSpace H R → Time)
    (ht : ∀ q, ∀ b ∈ S, t₀ ≤ tOf b q ∧ tOf b q ≤ t₀ + W)
    {xi_hi z₀ a : ℝ} (hxi : staticXiOs θ_s (PathSample.devHost dep x) ≤ xi_hi)
    (hz0 : 0 ≤ z₀) (ha : 0 ≤ a) :
    let h := PathSample.devHost dep x
    let S_hi : ℝ := (3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * xi_hi + (2 / 5 : ℝ) * z₀)
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ b ∈ S, a < PathSample.devCbJitter (extractHyper (assembleRaw θ_s q).1)
          (extractDyn q.2) dep x b (tOf b q)}
      ≤ ENNReal.ofReal ((2 + staticHostSwRate θ_s h * W) * Real.exp (-(z₀ ^ 2 / 2))
          + (S.card : ℝ) * Real.exp (-(a / S_hi))) := by
  intro h S_hi
  let lamSw := staticHostSwRate θ_s h
  have hlam : 0 ≤ lamSw := (PathSample.logNorm_pos _ _ _).le
  have hS_pos : 0 < S_hi := by dsimp only [S_hi]; positivity
  let swCoord : DynHyperCoord H R := ⟨.swHostCells h, rfl⟩
  let param : ℤ → DynHyperCoord H R := fun m => ⟨.devRegimeParam x 0 m, rfl⟩
  have hspan := dynHyperMeasure_exists_regime_param_gt_le swCoord id measurable_id
    param (fun _ => id) (fun _ => measurable_id)
    (fun m hm => by
      have hval := congrArg Subtype.val hm
      dsimp only [swCoord, param] at hval; cases hval)
    (by simp [swCoord, hyperCoordLaw])
    (fun m => by simp [param, hyperCoordLaw]) t₀ hlam hW z₀
  let B_z : Set (DynHyperSpace H R) := {θ_d | ∃ m ∈ Finset.Icc
    (regimeIdx (pausedPath (θ_d swCoord)) lamSw t₀)
    (regimeIdx (pausedPath (θ_d swCoord)) lamSw (t₀ + W)), z₀ < θ_d (param m)}
  let E_cb : ℕ → Set (DynSpace H R) := fun b => {ω | a / S_hi < ω (.devCbExp x b)}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
      ∃ b ∈ S, a < PathSample.devCbJitter (extractHyper (assembleRaw θ_s q).1)
        (extractDyn q.2) dep x b (tOf b q)}
      ⊆ (B_z ×ˢ Set.univ) ∪ (⋃ b ∈ S, Set.univ ×ˢ E_cb b) := by
    intro q ⟨b, hbS, hgt⟩
    by_cases hz : q.1 ∈ B_z
    · exact Or.inl ⟨hz, trivial⟩
    · right
      refine Set.mem_biUnion hbS ⟨trivial, ?_⟩
      simp only [B_z, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hz
      have htb := ht q b hbS
      set m := PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1) h (tOf b q)
      have hm_mem : m ∈ Finset.Icc
          (regimeIdx (pausedPath (q.1 swCoord)) lamSw t₀)
          (regimeIdx (pausedPath (q.1 swCoord)) lamSw (t₀ + W)) := by
        have hmeq : m = regimeIdx (pausedPath (q.1 swCoord)) lamSw (tOf b q) := by
          dsimp only [m]; rw [sliceHyper_eq θ_s q]; rfl
        rw [hmeq, Finset.mem_Icc]
        exact ⟨Int.floor_mono (pausedPath_monotone _ (by nlinarith [htb.1])),
          Int.floor_mono (pausedPath_monotone _ (by nlinarith [htb.2]))⟩
      have hz_le : q.1 (param m) ≤ z₀ := hz m hm_mem
      have hscale_le : PathSample.logNorm (Real.log (1 / 10000)
            + (1 / 2) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h) (2 / 5)
            (extractHyper (assembleRaw θ_s q).1 (.devRegimeParam x 0 m))
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
              (.devRegimeParam x 1 m))
            * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1) x 0 (tOf b q)))
          ≤ S_hi := by
        have h1 : PathSample.logNorm (Real.log (1 / 10000)
              + (1 / 2) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h) (2 / 5)
              (extractHyper (assembleRaw θ_s q).1 (.devRegimeParam x 0 m))
            ≤ (1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi_hi + (2 / 5) * z₀) := by
          unfold PathSample.logNorm
          rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hxi_eq : PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
              = staticXiOs θ_s h := by rw [sliceHyper_eq θ_s q]; rfl
          rw [hxi_eq, sliceHyper_eq θ_s q]
          change (1 / 2 : ℝ) * staticXiOs θ_s h + (2 / 5 : ℝ) * q.1 (param m) ≤ _
          linarith
        have h2 : Real.exp (sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
              (.devRegimeParam x 1 m))
            * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1) x 0 (tOf b q)))
            ≤ 3 := by
          have hprod : sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 1 m))
              * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1) x 0 (tOf b q))
              ≤ 1 := by
            have hsig : sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 1 m)) ≤ 1 := (sigmoid_lt_one _).le
            have hsig0 : 0 ≤ sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 1 m)) := (sigmoid_pos _).le
            have hth : Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
                x 0 (tOf b q)) ≤ 1 :=
              (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
            nlinarith
          exact (Real.exp_le_exp.mpr hprod).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
        calc _ ≤ ((1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi_hi + (2 / 5) * z₀)) * 3 :=
                mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
          _ = S_hi := by dsimp only [S_hi]; ring
      have hcb_le : PathSample.devCbJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
          dep x b (tOf b q) ≤ S_hi * max 0 (q.2 (.devCbExp x b)) := by
        unfold PathSample.devCbJitter
        have hdh : PathSample.devHost dep x = h := rfl
        rw [hdh]
        exact mul_le_mul_of_nonneg_right hscale_le (le_max_left _ _)
      have hmax_gt : a / S_hi < max 0 (q.2 (.devCbExp x b)) := by
        rw [div_lt_iff₀ hS_pos]; linarith
      have hnn_div : 0 ≤ a / S_hi := div_nonneg ha hS_pos.le
      rcases lt_max_iff.mp hmax_gt with h0 | hval
      · linarith
      · exact hval
  have hP_cb : ∀ b ∈ S, condMeasure (Set.univ ×ˢ E_cb b)
      ≤ ENNReal.ofReal (Real.exp (-(a / S_hi))) := fun b _ => by
    unfold condMeasure
    rw [Measure.prod_prod, measure_univ, one_mul]
    have hmp : MeasurePreserving (fun ω : DynSpace H R => ω (.devCbExp x b))
        dynMeasure unitExp := by
      simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.devCbExp x b)
    change dynMeasure ((fun ω : DynSpace H R => ω (.devCbExp x b)) ⁻¹' Set.Ioi (a / S_hi)) ≤ _
    rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    exact (unitExp_Ioi_eq (div_nonneg ha hS_pos.le)).le
  calc condMeasure _
      ≤ condMeasure (B_z ×ˢ Set.univ) + ∑ b ∈ S, condMeasure (Set.univ ×ˢ E_cb b) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ ENNReal.ofReal ((2 + lamSw * W) * Real.exp (-(z₀ ^ 2 / 2)))
        + ∑ _b ∈ S, ENNReal.ofReal (Real.exp (-(a / S_hi))) := by
        refine add_le_add ?_ (Finset.sum_le_sum hP_cb)
        unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
        calc dynHyperMeasure B_z
            ≤ ENNReal.ofReal (2 + lamSw * W) * gaussianReal 0 1 (Set.Ioi z₀) := hspan
          _ ≤ ENNReal.ofReal (2 + lamSw * W) * ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) :=
              mul_le_mul_right (by simpa [neg_div] using gaussianReal_Ioi_le_exp hz0) _
          _ = ENNReal.ofReal ((2 + lamSw * W) * Real.exp (-(z₀ ^ 2 / 2))) := by
              rw [← ENNReal.ofReal_mul (by nlinarith)]
    _ = ENNReal.ofReal ((2 + lamSw * W) * Real.exp (-(z₀ ^ 2 / 2))
          + (S.card : ℝ) * Real.exp (-(a / S_hi))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Multi-band random-time device outlier Chernoff bound at realistic switch rates (`0σ`):**
no additive `lamSw * W` term — the factor `2 + staticHostSwRate θ_s h * W` multiplies ONLY the
Mills-ratio Gaussian tail probabilities! -/
theorem condMeasure_devOutlier_ge_randTime_multiband_sw_le (dep : Deployment H R)
    (x : Option (Fin R)) (θ_s : StaticHyperSpace H R)
    (t₀ W : Time) (hW : 0 ≤ W) (S : Finset ℕ) {N K M : ℕ}
    (hSN : S.card ≤ N) (hK1 : 1 ≤ K) (hKN : K < N)
    (tOf : ℕ → DynHyperSpace H R × DynSpace H R → Time)
    (ht : ∀ q, ∀ b ∈ S, t₀ ≤ tOf b q ∧ tOf b q ≤ t₀ + W)
    (z : Fin (M + 1) → ℝ) (p_hi : Fin (M + 1) → ℝ)
    (hz0_pos : 0 < z 0)
    (hz_mono : ∀ j : Fin M, z j.castSucc ≤ z j.succ)
    (hp_ge : ∀ i : Fin (M + 1),
      (1 / 2 : ℝ) * sigmoid (-9 / 2 + (2 / 5) * θ_s ⟨.xiHostOs (PathSample.devHost dep x), rfl⟩
        + (3 / 10) * z i) ≤ p_hi i)
    (hp_le : ∀ i : Fin (M + 1), p_hi i ≤ (K : ℝ) / (N : ℝ)) :
    let h := PathSample.devHost dep x
    let mult : ℝ := 2 + staticHostSwRate θ_s h * W
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        K ≤ (S.filter fun b => q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b q))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b q)))).card}
      ≤ ENNReal.ofReal (binomChernoffUB N (p_hi 0) K
          + mult * (∑ j : Fin M,
              (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
                * binomChernoffUB N (p_hi j.succ) K)
          + mult * (Real.exp (-(z (Fin.last M) ^ 2 / 2)) / (2 * z (Fin.last M)))) := by
  intro h mult
  let lamSw := staticHostSwRate θ_s h
  have hlam : 0 ≤ lamSw := (PathSample.logNorm_pos _ _ _).le
  have hmult_nn : 0 ≤ mult := by dsimp only [mult]; nlinarith
  have hz_pos : ∀ i : Fin (M + 1), 0 < z i := fun i => by
    rcases i with ⟨i, hi⟩
    induction i with
    | zero => exact hz0_pos
    | succ k ih =>
      have hk : k < M := Nat.lt_of_succ_lt_succ hi
      exact lt_of_lt_of_le (ih (Nat.lt_succ_of_lt hk)) (hz_mono ⟨k, hk⟩)
  have hp_pos : ∀ i : Fin (M + 1), 0 < p_hi i := fun i =>
    lt_of_lt_of_le (mul_pos (by norm_num) (sigmoid_pos _)) (hp_ge i)
  have hp_lt1 : ∀ i : Fin (M + 1), p_hi i ≤ 1 := fun i =>
    (hp_le i).trans (by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact Nat.cast_le.mpr hKN.le)
  let swCoord : DynHyperCoord H R := ⟨.swHostCells h, rfl⟩
  let param : ℤ → DynHyperCoord H R := fun m => ⟨.devRegimeParam x 4 m, rfl⟩
  let E_zgt : ℝ → Set (DynHyperSpace H R) := fun c =>
    {θ_d | ∃ m ∈ Finset.Icc
      (regimeIdx (pausedPath (θ_d swCoord)) lamSw t₀)
      (regimeIdx (pausedPath (θ_d swCoord)) lamSw (t₀ + W)), c < θ_d (param m)}
  let E_bin : ℝ → Set (DynSpace H R) := fun p =>
    {ω | K ≤ (S.filter fun b => ω (.devOutU x b) < p).card}
  let E_band : Fin M → Set (DynHyperSpace H R × DynSpace H R) := fun j =>
    E_zgt (z j.castSucc) ×ˢ E_bin (p_hi j.succ)
  have hcard_le : ∀ (q : DynHyperSpace H R × DynSpace H R) (i : Fin (M + 1)),
      q.1 ∉ E_zgt (z i) →
      (S.filter fun b => q.2 (.devOutU x b) <
        (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
          + (3 / 10) * extractHyper (assembleRaw θ_s q).1
          (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
            h (tOf b q))))
          + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
            x 2 (tOf b q)))).card
      ≤ (S.filter fun b => q.2 (.devOutU x b) < p_hi i).card := fun q i hz_not => by
    simp only [E_zgt, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hz_not
    refine Finset.card_le_card fun b hb => ?_
    rcases Finset.mem_filter.mp hb with ⟨hbS, hlt⟩
    refine Finset.mem_filter.mpr ⟨hbS, lt_of_lt_of_le hlt ?_⟩
    have htb := ht q b hbS
    set m := PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1) h (tOf b q)
    have hm_mem : m ∈ Finset.Icc
        (regimeIdx (pausedPath (q.1 swCoord)) lamSw t₀)
        (regimeIdx (pausedPath (q.1 swCoord)) lamSw (t₀ + W)) := by
      have hmeq : m = regimeIdx (pausedPath (q.1 swCoord)) lamSw (tOf b q) := by
        dsimp only [m]; rw [sliceHyper_eq θ_s q]; rfl
      rw [hmeq, Finset.mem_Icc]
      exact ⟨Int.floor_mono (pausedPath_monotone _ (by nlinarith [htb.1])),
        Int.floor_mono (pausedPath_monotone _ (by nlinarith [htb.2]))⟩
    have hz_le : q.1 (param m) ≤ z i := hz_not m hm_mem
    have harg : -5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
        + (3 / 10 : ℝ) * extractHyper (assembleRaw θ_s q).1 (.devRegimeParam x 4 m)
        + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1) x 2 (tOf b q))
        ≤ -9 / 2 + (2 / 5) * (θ_s ⟨.xiHostOs h, rfl⟩ : ℝ) + (3 / 10) * z i := by
      have hth : Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1) x 2 (tOf b q))
          ≤ 1 := (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
      have hp' : extractHyper (assembleRaw θ_s q).1 (.devRegimeParam x 4 m) = q.1 (param m) := by
        rw [sliceHyper_eq θ_s q]; rfl
      have hxi' : PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
          = (θ_s ⟨.xiHostOs h, rfl⟩ : ℝ) := by
        rw [sliceHyper_eq θ_s q]; rfl
      linarith
    exact (mul_le_mul_of_nonneg_left (sigmoid_strictMono.monotone harg) (by norm_num)).trans
      (hp_ge i)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        K ≤ (S.filter fun b => q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b q))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b q)))).card}
      ⊆ ((Set.univ ×ˢ E_bin (p_hi 0))
          ∪ (⋃ j : Fin M, E_band j))
        ∪ (E_zgt (z (Fin.last M)) ×ˢ Set.univ) := by
    intro q hK
    by_cases hzM : q.1 ∈ E_zgt (z (Fin.last M))
    · exact Or.inr ⟨hzM, Set.mem_univ _⟩
    · left
      by_cases hz0 : q.1 ∉ E_zgt (z 0)
      · exact Or.inl ⟨Set.mem_univ _, hK.trans (hcard_le q 0 hz0)⟩
      · right
        push Not at hz0
        have hex : ∃ j : Fin M, q.1 ∈ E_zgt (z j.castSucc) ∧ q.1 ∉ E_zgt (z j.succ) := by
          let T : Finset (Fin (M + 1)) := Finset.univ.filter fun i => q.1 ∉ E_zgt (z i)
          have hTne : T.Nonempty := ⟨Fin.last M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzM⟩⟩
          let i₀ := T.min' hTne
          have hi₀_mem : i₀ ∈ T := Finset.min'_mem T hTne
          have hi₀_not : q.1 ∉ E_zgt (z i₀) := (Finset.mem_filter.mp hi₀_mem).2
          have hi₀_ne0 : i₀ ≠ 0 := by intro h0; rw [h0] at hi₀_not; exact hi₀_not hz0
          have hi₀_pos : 0 < i₀.val := Nat.pos_of_ne_zero (fun h0 => hi₀_ne0 (Fin.ext h0))
          let j : Fin M := ⟨i₀.val - 1, by omega⟩
          have hj_succ : j.succ = i₀ := Fin.ext (by
            rw [Fin.val_succ]; dsimp only [j]; omega)
          have hj_lt : j.castSucc < i₀ := by show j.val < i₀.val; dsimp only [j]; omega
          have hj_notT : j.castSucc ∉ T := fun hmem =>
            not_le.mpr hj_lt (Finset.min'_le T j.castSucc hmem)
          have hj_gt : q.1 ∈ E_zgt (z j.castSucc) := by
            by_contra hnot
            exact hj_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
          exact ⟨j, hj_gt, by rwa [hj_succ]⟩
        rcases hex with ⟨j, hgt, hle⟩
        exact Set.mem_iUnion.mpr ⟨j, hgt, hK.trans (hcard_le q j.succ hle)⟩
  have hP_zgt : ∀ {c : ℝ}, 0 < c →
      dynHyperMeasure (E_zgt c) ≤ ENNReal.ofReal (mult * (Real.exp (-(c ^ 2 / 2)) / (2 * c))) :=
    fun {c} hc => by
      have h1 := dynHyperMeasure_exists_regime_param_gt_le swCoord id measurable_id
        param (fun _ => id) (fun _ => measurable_id)
        (fun m hm => by
          have hval := congrArg Subtype.val hm
          dsimp only [swCoord, param] at hval; cases hval)
        (by simp [swCoord, hyperCoordLaw])
        (fun m => by simp [param, hyperCoordLaw]) t₀ hlam hW c
      calc dynHyperMeasure (E_zgt c)
          ≤ ENNReal.ofReal mult * gaussianReal 0 1 (Set.Ioi c) := h1
        _ ≤ ENNReal.ofReal mult * ENNReal.ofReal (Real.exp (-(c ^ 2 / 2)) / (2 * c)) :=
            mul_le_mul_right (gaussianReal_Ioi_le_div hc) _
        _ = ENNReal.ofReal (mult * (Real.exp (-(c ^ 2 / 2)) / (2 * c))) := by
            rw [← ENNReal.ofReal_mul hmult_nn]
  have hP_bin : ∀ i : Fin (M + 1),
      dynMeasure (E_bin (p_hi i)) ≤ ENNReal.ofReal (binomChernoffUB N (p_hi i) K) := fun i =>
    dynMeasure_binomial_ge_chernoff_le (c := fun b => .devOutU x b)
      (fun _ _ heq => by cases heq; rfl) (fun _ => id) (fun _ => measurable_id)
      (fun _ => by simp [dynCoordLaw]) S hSN hK1 hKN (hp_pos i)
      ((mul_le_mul_of_nonneg_left (hp_le i) (Nat.cast_nonneg N)).trans
        (by rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr (by omega)).ne']))
  calc condMeasure _
      ≤ condMeasure (Set.univ ×ˢ E_bin (p_hi 0))
          + (∑ j : Fin M, condMeasure (E_band j))
          + condMeasure (E_zgt (z (Fin.last M)) ×ˢ Set.univ) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
        exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ ≤ ENNReal.ofReal (binomChernoffUB N (p_hi 0) K)
          + (∑ j : Fin M,
              ENNReal.ofReal ((mult * (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc)))
                * binomChernoffUB N (p_hi j.succ) K))
          + ENNReal.ofReal (mult
              * (Real.exp (-(z (Fin.last M) ^ 2 / 2)) / (2 * z (Fin.last M)))) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · unfold condMeasure; rw [Measure.prod_prod, measure_univ, one_mul]; exact hP_bin 0
        · refine Finset.sum_le_sum fun j _ => ?_
          dsimp only [E_band]; unfold condMeasure; rw [Measure.prod_prod]
          refine (mul_le_mul' (hP_zgt (hz_pos j.castSucc)) (hP_bin j.succ)).trans_eq ?_
          have hnn : 0 ≤ mult * (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc)) :=
            mul_nonneg hmult_nn (div_nonneg (Real.exp_pos _).le (by linarith [hz_pos j.castSucc]))
          rw [← ENNReal.ofReal_mul hnn]
        · unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
          exact hP_zgt (hz_pos (Fin.last M))
    _ = ENNReal.ofReal (binomChernoffUB N (p_hi 0) K
          + mult * (∑ j : Fin M,
              (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
                * binomChernoffUB N (p_hi j.succ) K)
          + mult * (Real.exp (-(z (Fin.last M) ^ 2 / 2)) / (2 * z (Fin.last M)))) := by
        have hsum_eq : ∑ j : Fin M,
              ENNReal.ofReal ((mult * (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc)))
                * binomChernoffUB N (p_hi j.succ) K)
            = ENNReal.ofReal (mult * ∑ j : Fin M,
                (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
                  * binomChernoffUB N (p_hi j.succ) K) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
            mul_nonneg (mul_nonneg hmult_nn
              (div_nonneg (Real.exp_pos _).le (by linarith [hz_pos j.castSucc])))
              (binomChernoffUB_nonneg (hp_pos _).le (hp_lt1 _))]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_eq]
        have h1 : 0 ≤ binomChernoffUB N (p_hi 0) K :=
          binomChernoffUB_nonneg (hp_pos 0).le (hp_lt1 0)
        have h2 : 0 ≤ mult * ∑ j : Fin M,
            (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
              * binomChernoffUB N (p_hi j.succ) K :=
          mul_nonneg hmult_nn (Finset.sum_nonneg fun j _ =>
            mul_nonneg (div_nonneg (Real.exp_pos _).le (by linarith [hz_pos j.castSucc]))
              (binomChernoffUB_nonneg (hp_pos _).le (hp_lt1 _)))
        have h3 : 0 ≤ mult * (Real.exp (-(z (Fin.last M) ^ 2 / 2)) / (2 * z (Fin.last M))) :=
          mul_nonneg hmult_nn (div_nonneg (Real.exp_pos _).le (by linarith [hz_pos (Fin.last M)]))
        rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]

/-- **Random-release `k`-of-`n` packet drop/MAC loss bound at realistic switch rates (`0σ`):**
no additive `lamSw * W` term — only `(2 + staticLinkSwRate θ_s i j * W)` multiplying the Gaussian
tail terms! -/
theorem condMeasure_pkt_loss_k_of_n_randRel_sw_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R) (t₀ W : Time) (hW : 0 ≤ W) (S : Finset ℕ) (k : ℕ)
    (relOf ctOf : ℕ → DynHyperSpace H R × DynSpace H R → Time)
    {wn_hi z₂₆ z₂₈ : ℝ} (hwn : staticXiPairNet θ_s i j ≤ wn_hi)
    (hz26 : 0 ≤ z₂₆) (hz28 : 0 ≤ z₂₈) :
    let pD : ℝ := Real.exp (-23 / 2 + 3 * wn_hi + (4 / 5 : ℝ) * z₂₆)
    let pM : ℝ := ((3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * wn_hi + (1 / 2 : ℝ) * z₂₈)) ^ 5
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        k ≤ (S.filter fun pkt =>
          relOf pkt q ∈ Set.Icc t₀ (t₀ + W)
          ∧ (q.2 (.pktDropU i j pkt)
              < PathSample.dropProbAt (extractHyper (assembleRaw θ_s q).1) i j (relOf pkt q)
            ∨ q.2 (.pktMacU i j pkt)
              < PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) i j
                  (relOf pkt q) (ctOf pkt q) 0 0 ^ 5)).card}
      ≤ ENNReal.ofReal ((2 + staticLinkSwRate θ_s i j * W)
            * (Real.exp (-(z₂₆ ^ 2 / 2)) + Real.exp (-(z₂₈ ^ 2 / 2)))
          + (S.card.choose k : ℝ) * (pD + pM) ^ k) := by
  classical
  intro pD pM
  let lamSw := staticLinkSwRate θ_s i j
  have hlam : 0 ≤ lamSw := (PathSample.logNorm_pos _ _ _).le
  have hmult_nn : 0 ≤ 2 + lamSw * W := by nlinarith
  let swCoord : DynHyperCoord H R := ⟨.swLinkCells i j, rfl⟩
  let param26 : ℤ → DynHyperCoord H R := fun m => ⟨.linkRegimeParam i j 26 m, rfl⟩
  let param28 : ℤ → DynHyperCoord H R := fun m => ⟨.linkRegimeParam i j 28 m, rfl⟩
  have hspan26 := dynHyperMeasure_exists_regime_param_gt_le swCoord id measurable_id
    param26 (fun _ => id) (fun _ => measurable_id)
    (fun m hm => by
      have hval := congrArg Subtype.val hm
      dsimp only [swCoord, param26] at hval; cases hval)
    (by simp [swCoord, hyperCoordLaw])
    (fun m => by simp [param26, hyperCoordLaw]) t₀ hlam hW z₂₆
  have hspan28 := dynHyperMeasure_exists_regime_param_gt_le swCoord id measurable_id
    param28 (fun _ => id) (fun _ => measurable_id)
    (fun m hm => by
      have hval := congrArg Subtype.val hm
      dsimp only [swCoord, param28] at hval; cases hval)
    (by simp [swCoord, hyperCoordLaw])
    (fun m => by simp [param28, hyperCoordLaw]) t₀ hlam hW z₂₈
  let E_26 : Set (DynHyperSpace H R) := {θ_d | ∃ m ∈ Finset.Icc
    (regimeIdx (pausedPath (θ_d swCoord)) lamSw t₀)
    (regimeIdx (pausedPath (θ_d swCoord)) lamSw (t₀ + W)), z₂₆ < θ_d (param26 m)}
  let E_28 : Set (DynHyperSpace H R) := {θ_d | ∃ m ∈ Finset.Icc
    (regimeIdx (pausedPath (θ_d swCoord)) lamSw t₀)
    (regimeIdx (pausedPath (θ_d swCoord)) lamSw (t₀ + W)), z₂₈ < θ_d (param28 m)}
  let E_bad : ℕ → Set (DynSpace H R) := fun pkt =>
    {ω | ω (.pktDropU i j pkt) < pD} ∪ {ω | ω (.pktMacU i j pkt) < pM}
  let E_sub : Finset ℕ → Set (DynSpace H R) := fun T => ⋂ pkt ∈ T, E_bad pkt
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        k ≤ (S.filter fun pkt =>
          relOf pkt q ∈ Set.Icc t₀ (t₀ + W)
          ∧ (q.2 (.pktDropU i j pkt)
              < PathSample.dropProbAt (extractHyper (assembleRaw θ_s q).1) i j (relOf pkt q)
            ∨ q.2 (.pktMacU i j pkt)
              < PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) i j
                  (relOf pkt q) (ctOf pkt q) 0 0 ^ 5)).card}
      ⊆ (E_26 ×ˢ Set.univ) ∪ (E_28 ×ˢ Set.univ)
          ∪ (⋃ T ∈ S.powersetCard k, Set.univ ×ˢ E_sub T) := by
    intro q hcard
    by_cases h26 : q.1 ∈ E_26
    · exact Or.inl (Or.inl ⟨h26, Set.mem_univ _⟩)
    · by_cases h28 : q.1 ∈ E_28
      · exact Or.inl (Or.inr ⟨h28, Set.mem_univ _⟩)
      · right
        simp only [E_26, E_28, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h26 h28
        rcases Finset.exists_subset_card_eq hcard with ⟨T, hTsub, hTcard⟩
        refine Set.mem_biUnion (Finset.mem_powersetCard.mpr
          ⟨hTsub.trans (Finset.filter_subset _ S), hTcard⟩) ⟨Set.mem_univ _, ?_⟩
        refine Set.mem_iInter₂.mpr fun pkt hpkt => ?_
        rcases Finset.mem_filter.mp (hTsub hpkt) with ⟨_, ⟨ht0, ht1⟩, hloss⟩
        set m := PathSample.linkRegime (extractHyper (assembleRaw θ_s q).1) i j (relOf pkt q)
        have hm_mem : m ∈ Finset.Icc
            (regimeIdx (pausedPath (q.1 swCoord)) lamSw t₀)
            (regimeIdx (pausedPath (q.1 swCoord)) lamSw (t₀ + W)) := by
          have hmeq : m = regimeIdx (pausedPath (q.1 swCoord)) lamSw (relOf pkt q) := by
            dsimp only [m]; rw [sliceHyper_eq θ_s q]; rfl
          rw [hmeq, Finset.mem_Icc]
          exact ⟨Int.floor_mono (pausedPath_monotone _ (by nlinarith)),
            Int.floor_mono (pausedPath_monotone _ (by nlinarith))⟩
        have hz26_le : q.1 (param26 m) ≤ z₂₆ := h26 m hm_mem
        have hz28_le : q.1 (param28 m) ≤ z₂₈ := h28 m hm_mem
        rcases hloss with hdrop | hmac
        · left
          refine lt_of_lt_of_le hdrop ?_
          unfold PathSample.dropProbAt
          dsimp only
          have hsig_le_exp : ∀ y : ℝ, sigmoid y ≤ Real.exp y := fun y => by
            unfold sigmoid
            rw [inv_le_iff_one_le_mul₀ (by positivity), mul_add, mul_one, ← Real.exp_add,
              add_neg_cancel, Real.exp_zero]
            linarith [Real.exp_pos y]
          refine (hsig_le_exp _).trans (Real.exp_le_exp.mpr ?_)
          have hsig0 : 0 ≤ sigmoid ((1 / 2 : ℝ) * extractHyper (assembleRaw θ_s q).1
              (.linkRegimeParam i j 27 m)) := (sigmoid_pos _).le
          have hsig1 : sigmoid ((1 / 2 : ℝ) * extractHyper (assembleRaw θ_s q).1
              (.linkRegimeParam i j 27 m)) ≤ 1 := (sigmoid_lt_one _).le
          have hth : Real.tanh (PathSample.linkGP (extractHyper (assembleRaw θ_s q).1)
              i j 6 (relOf pkt q)) ≤ 1 :=
            (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
          have hwn_eq : PathSample.xiPairNet (extractHyper (assembleRaw θ_s q).1) i j
              = staticXiPairNet θ_s i j := by rw [sliceHyper_eq θ_s q]; rfl
          have hp_eq' : extractHyper (assembleRaw θ_s q).1 (.linkRegimeParam i j 26 m)
              = q.1 (param26 m) := by rw [sliceHyper_eq θ_s q]; rfl
          have hprod : sigmoid ((1 / 2 : ℝ) * extractHyper (assembleRaw θ_s q).1
                (.linkRegimeParam i j 27 m))
              * Real.tanh (PathSample.linkGP (extractHyper (assembleRaw θ_s q).1)
                i j 6 (relOf pkt q)) ≤ 1 := by nlinarith
          change -25 / 2 + 3 * PathSample.xiPairNet (extractHyper (assembleRaw θ_s q).1) i j
              + (4 / 5) * extractHyper (assembleRaw θ_s q).1 (.linkRegimeParam i j 26 m)
              + sigmoid ((1 / 2 : ℝ) * extractHyper (assembleRaw θ_s q).1
                  (.linkRegimeParam i j 27 m))
                * Real.tanh (PathSample.linkGP (extractHyper (assembleRaw θ_s q).1)
                    i j 6 (relOf pkt q)) ≤ _
          linarith
        · right
          refine lt_of_lt_of_le hmac ?_
          have hsig_le_exp : ∀ y : ℝ, sigmoid y ≤ Real.exp y := fun y => by
            unfold sigmoid
            rw [inv_le_iff_one_le_mul₀ (by positivity), mul_add, mul_one, ← Real.exp_add,
              add_neg_cancel, Real.exp_zero]
            linarith [Real.exp_pos y]
          have hbase : PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) i j
              (relOf pkt q) (ctOf pkt q) 0 0
              ≤ (3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * wn_hi + (1 / 2 : ℝ) * z₂₈) := by
            unfold PathSample.macFailProb
            dsimp only
            simp only [lt_self_iff_false, ↓reduceIte, add_zero]
            have hsig : sigmoid (-16 / 5 + 2 * PathSample.xiPairNet
                  (extractHyper (assembleRaw θ_s q).1) i j
                  + (1 / 2) * extractHyper (assembleRaw θ_s q).1 (.linkRegimeParam i j 28 m)
                  + (1 / 2) * Real.tanh (PathSample.linkGP (extractHyper (assembleRaw θ_s q).1)
                      i j 6 (relOf pkt q))
                  + (1 / 3) * Real.tanh (PathSample.chGP
                      (extractHyper (assembleRaw θ_s q).1) (ctOf pkt q)))
                ≤ Real.exp (-71 / 30 + 2 * wn_hi + (1 / 2 : ℝ) * z₂₈) := by
              refine (hsig_le_exp _).trans (Real.exp_le_exp.mpr ?_)
              have hth1 : Real.tanh (PathSample.linkGP (extractHyper (assembleRaw θ_s q).1)
                  i j 6 (relOf pkt q)) ≤ 1 :=
                (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
              have hth2 : Real.tanh (PathSample.chGP
                  (extractHyper (assembleRaw θ_s q).1) (ctOf pkt q)) ≤ 1 :=
                (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
              have hwn_eq : PathSample.xiPairNet (extractHyper (assembleRaw θ_s q).1) i j
                  = staticXiPairNet θ_s i j := by rw [sliceHyper_eq θ_s q]; rfl
              have hp_eq' : extractHyper (assembleRaw θ_s q).1 (.linkRegimeParam i j 28 m)
                  = q.1 (param28 m) := by rw [sliceHyper_eq θ_s q]; rfl
              linarith
            change (3 / 5 : ℝ) * sigmoid (-16 / 5 + 2 * PathSample.xiPairNet
                (extractHyper (assembleRaw θ_s q).1) i j
                + (1 / 2) * extractHyper (assembleRaw θ_s q).1 (.linkRegimeParam i j 28 m)
                + (1 / 2) * Real.tanh (PathSample.linkGP (extractHyper (assembleRaw θ_s q).1)
                    i j 6 (relOf pkt q))
                + (1 / 3) * Real.tanh (PathSample.chGP
                    (extractHyper (assembleRaw θ_s q).1) (ctOf pkt q))) ≤ _
            nlinarith
          have hnn : 0 ≤ PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) i j
              (relOf pkt q) (ctOf pkt q) 0 0 := by
            unfold PathSample.macFailProb; dsimp only
            simp only [lt_self_iff_false, ↓reduceIte, add_zero]
            exact mul_nonneg (by norm_num) (sigmoid_pos _).le
          exact pow_le_pow_left₀ hnn hbase 5
  have hP_sub : ∀ T ∈ S.powersetCard k,
      condMeasure (Set.univ ×ˢ E_sub T) ≤ ENNReal.ofReal ((pD + pM) ^ k) := fun T hT => by
    rcases Finset.mem_powersetCard.mp hT with ⟨_, hTcard⟩
    unfold condMeasure
    rw [Measure.prod_prod, measure_univ, one_mul]
    have hprod : dynMeasure (E_sub T) = ∏ pkt ∈ T, dynMeasure (E_bad pkt) := by
      have hT_ind : ∀ U : Finset ℕ, dynMeasure (⋂ pkt ∈ U, E_bad pkt)
          = ∏ pkt ∈ U, dynMeasure (E_bad pkt) := fun U => by
        induction U using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.set_biInter_insert]
          let P : DynCoord H R → Prop := fun c => c = .pktDropU i j a ∨ c = .pktMacU i j a
          let e := splitPiEquiv P (fun c : DynCoord H R => c.Val)
          let μ₁ := Measure.infinitePi (fun c : {c : DynCoord H R // P c} => dynCoordLaw c.1)
          let μ₂ := Measure.infinitePi (fun c : {c : DynCoord H R // ¬ P c} => dynCoordLaw c.1)
          have : IsProbabilityMeasure μ₁ := by unfold μ₁; infer_instance
          have : IsProbabilityMeasure μ₂ := by unfold μ₂; infer_instance
          have hmp := measurePreserving_splitPiEquiv P (fun c : DynCoord H R => dynCoordLaw c)
          let A₁ : Set (∀ c : {c : DynCoord H R // P c}, c.1.Val) :=
            {u | u ⟨.pktDropU i j a, Or.inl rfl⟩ < pD} ∪ {u | u ⟨.pktMacU i j a, Or.inr rfl⟩ < pM}
          let A₂ : Set (∀ c : {c : DynCoord H R // ¬ P c}, c.1.Val) :=
            ⋂ pkt ∈ s, ({v | v ⟨.pktDropU i j pkt, by
                rintro (h1 | h2)
                · exact ha (by cases h1; exact ‹_›)
                · cases h2⟩ < pD}
              ∪ {v | v ⟨.pktMacU i j pkt, by
                rintro (h1 | h2)
                · cases h1
                · exact ha (by cases h2; exact ‹_›)⟩ < pM})
          have hA₁_m : MeasurableSet A₁ :=
            (measurableSet_lt (measurable_pi_apply _) measurable_const).union
              (measurableSet_lt (measurable_pi_apply _) measurable_const)
          have hA₂_m : MeasurableSet A₂ := by
            dsimp only [A₂]
            exact MeasurableSet.iInter fun pkt => MeasurableSet.iInter fun hpkt =>
              (measurableSet_lt (measurable_pi_apply (⟨.pktDropU i j pkt, by
                  rintro (h1 | h2)
                  · exact ha (by cases h1; exact hpkt)
                  · cases h2⟩ : {c : DynCoord H R // ¬ P c})) measurable_const).union
                (measurableSet_lt (measurable_pi_apply (⟨.pktMacU i j pkt, by
                  rintro (h1 | h2)
                  · cases h1
                  · exact ha (by cases h2; exact hpkt)⟩ : {c : DynCoord H R // ¬ P c}))
                  measurable_const)
          have heq_inter : E_bad a ∩ (⋂ pkt ∈ s, E_bad pkt) = e ⁻¹' (A₁ ×ˢ A₂) := by
            ext ω; simp [A₁, A₂, E_bad, e, splitPiEquiv]; tauto
          have heq_a : E_bad a = e ⁻¹' (A₁ ×ˢ Set.univ) := by
            ext ω; simp [A₁, E_bad, e, splitPiEquiv]
          have heq_s : (⋂ pkt ∈ s, E_bad pkt) = e ⁻¹' (Set.univ ×ˢ A₂) := by
            ext ω; simp [A₂, E_bad, e, splitPiEquiv]
          have ha_eq : dynMeasure (E_bad a) = μ₁ A₁ := by
            rw [heq_a]
            change Measure.infinitePi (fun c : DynCoord H R => dynCoordLaw c)
              (e ⁻¹' (A₁ ×ˢ Set.univ)) = μ₁ A₁
            rw [hmp.measure_preimage (hA₁_m.prod MeasurableSet.univ).nullMeasurableSet,
              Measure.prod_prod, measure_univ, mul_one]
          have hs_eq : dynMeasure (⋂ pkt ∈ s, E_bad pkt) = μ₂ A₂ := by
            rw [heq_s]
            change Measure.infinitePi (fun c : DynCoord H R => dynCoordLaw c)
              (e ⁻¹' (Set.univ ×ˢ A₂)) = μ₂ A₂
            rw [hmp.measure_preimage (MeasurableSet.univ.prod hA₂_m).nullMeasurableSet,
              Measure.prod_prod, measure_univ, one_mul]
          rw [heq_inter]
          change Measure.infinitePi (fun c : DynCoord H R => dynCoordLaw c)
            (e ⁻¹' (A₁ ×ˢ A₂)) = _
          rw [hmp.measure_preimage (hA₁_m.prod hA₂_m).nullMeasurableSet,
            Measure.prod_prod, ← ha_eq, ← hs_eq, ih]
      exact hT_ind T
    rw [hprod]
    have hbad_le : ∀ pkt ∈ T, dynMeasure (E_bad pkt) ≤ ENNReal.ofReal (pD + pM) := fun pkt _ => by
      have hmpD : MeasurePreserving (fun ω : DynSpace H R => ω (.pktDropU i j pkt))
          dynMeasure unitUniform := by
        simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.pktDropU i j pkt)
      have hmpM : MeasurePreserving (fun ω : DynSpace H R => ω (.pktMacU i j pkt))
          dynMeasure unitUniform := by
        simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.pktMacU i j pkt)
      have hD : dynMeasure {ω : DynSpace H R | ω (.pktDropU i j pkt) < pD}
          ≤ ENNReal.ofReal pD := by
        have hpre := hmpD.measure_preimage (s := Set.Iio pD) measurableSet_Iio.nullMeasurableSet
        exact hpre.le.trans (unitUniform_Iio_le_sw pD)
      have hM : dynMeasure {ω : DynSpace H R | ω (.pktMacU i j pkt) < pM}
          ≤ ENNReal.ofReal pM := by
        have hpre := hmpM.measure_preimage (s := Set.Iio pM) measurableSet_Iio.nullMeasurableSet
        exact hpre.le.trans (unitUniform_Iio_le_sw pM)
      have hpD0 : 0 ≤ pD := by dsimp only [pD]; positivity
      have hpM0 : 0 ≤ pM := by dsimp only [pM]; positivity
      calc dynMeasure (E_bad pkt)
          ≤ dynMeasure {ω : DynSpace H R | ω (.pktDropU i j pkt) < pD}
              + dynMeasure {ω : DynSpace H R | ω (.pktMacU i j pkt) < pM} := measure_union_le _ _
        _ ≤ ENNReal.ofReal pD + ENNReal.ofReal pM := add_le_add hD hM
        _ = ENNReal.ofReal (pD + pM) := (ENNReal.ofReal_add hpD0 hpM0).symm
    calc ∏ pkt ∈ T, dynMeasure (E_bad pkt)
        ≤ ∏ _pkt ∈ T, ENNReal.ofReal (pD + pM) := Finset.prod_le_prod hbad_le
      _ = ENNReal.ofReal (pD + pM) ^ k := by rw [Finset.prod_const, hTcard]
      _ = ENNReal.ofReal ((pD + pM) ^ k) := (ENNReal.ofReal_pow (by positivity) k).symm
  calc condMeasure _
      ≤ condMeasure (E_26 ×ˢ Set.univ) + condMeasure (E_28 ×ˢ Set.univ)
          + ∑ T ∈ S.powersetCard k, condMeasure (Set.univ ×ˢ E_sub T) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
        · exact measure_union_le _ _
        · exact measure_biUnion_finset_le _ _
    _ ≤ ENNReal.ofReal ((2 + lamSw * W) * Real.exp (-(z₂₆ ^ 2 / 2)))
          + ENNReal.ofReal ((2 + lamSw * W) * Real.exp (-(z₂₈ ^ 2 / 2)))
          + ∑ _T ∈ S.powersetCard k, ENNReal.ofReal ((pD + pM) ^ k) := by
        refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum hP_sub)
        · unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
          calc dynHyperMeasure E_26
              ≤ ENNReal.ofReal (2 + lamSw * W) * gaussianReal 0 1 (Set.Ioi z₂₆) := hspan26
            _ ≤ ENNReal.ofReal (2 + lamSw * W) * ENNReal.ofReal (Real.exp (-(z₂₆ ^ 2 / 2))) :=
                mul_le_mul_right (by simpa [neg_div] using gaussianReal_Ioi_le_exp hz26) _
            _ = ENNReal.ofReal ((2 + lamSw * W) * Real.exp (-(z₂₆ ^ 2 / 2))) := by
                rw [← ENNReal.ofReal_mul hmult_nn]
        · unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
          calc dynHyperMeasure E_28
              ≤ ENNReal.ofReal (2 + lamSw * W) * gaussianReal 0 1 (Set.Ioi z₂₈) := hspan28
            _ ≤ ENNReal.ofReal (2 + lamSw * W) * ENNReal.ofReal (Real.exp (-(z₂₈ ^ 2 / 2))) :=
                mul_le_mul_right (by simpa [neg_div] using gaussianReal_Ioi_le_exp hz28) _
            _ = ENNReal.ofReal ((2 + lamSw * W) * Real.exp (-(z₂₈ ^ 2 / 2))) := by
                rw [← ENNReal.ofReal_mul hmult_nn]
    _ = ENNReal.ofReal ((2 + lamSw * W)
            * (Real.exp (-(z₂₆ ^ 2 / 2)) + Real.exp (-(z₂₈ ^ 2 / 2)))
          + (S.card.choose k : ℝ) * (pD + pM) ^ k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end RealisticSwitchBounds

end Unisono.Solutions.Adaptive.Unified
