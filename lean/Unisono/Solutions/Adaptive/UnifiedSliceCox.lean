/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceProbs

/-!
# Static-Slice Cox Backlog Tail & Multi-Slot ARQ Escape Bounds on `UnifiedWorld`

Combines the linear-in-load finite-window Cramér–Lundberg tail and the regime-weighted dyadic
Chebyshev past-cutoff from `UnifiedSliceProbs` to prove **zero-past-hypothesis** `condMeasure`
backlog tail and multi-slot ARQ escape bounds for `UnifiedWorld`'s Cox disturbance processes:
1. **Dyadic past-cutoff (`Section 1`):** `regime_len_sum_eq`, `regime_len_nonneg`, and
   `condMeasure_cox_past_sup_pos_le` (`≤ 32 * ρ * M_bar / T₁` with no past-regime bounds).
2. **Single-regime linear-load band (`Section 2`):** `condMeasure_cox_singleRegime_band_le`
   integrating `switchedCoxRaw_window_sup_linearLoad_le` over the independent load Gaussian.
3. **Time-rescaled 4-band backlog & increment tails (`Section 3`):**
   `dynHyperMeasure_coord_at_regime_Ioi_le`, `dynHyperMeasure_coord_at_regime_Iio_neg_le`,
   `condMeasure_cox_backlog_add_inc_gt_4band_le`, and `condMeasure_cox_backlog_gt_4band_le`.
4. **Multi-slot ARQ escape dichotomy & `k`-slot jump bound (`Section 4`):**
   `backlog_all_pos_dichotomy`, `cellsLaw_finset_pos_increments_le`,
   `switchedCoxRaw_singleRegime_k_slots_le`, and `condMeasure_cox_k_slots_jump_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
  hasIndepIncrements_pausedPath Tame backlog isBacklog_backlog valueAfter valueAfter_eq
  measurable_valueAfter)
open Unisono.Spec.StreamingWorld (backlog_nonneg)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Regime active-time partition & universal dyadic past-cutoff -/

section GenericDyadicPastCutoff

/-- Active times of regimes `m ∈ Finset.Icc (regimeIdx s) (regimeIdx t)` partition `[s, t]`. -/
theorem regime_len_sum_eq {sw : Time → ℝ} (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {s t : Time} (hst : s ≤ t) :
    ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      (∫ u in s..t, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) = t - s := by
  let S := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
  have hint : ∀ m ∈ S, IntervalIntegrable
      (fun u => if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) volume s t := fun m _ =>
    intervalIntegrable_regimeRate hswm hlam (phaseRate := fun _ _ => (1 : ℝ)) m
      continuous_const (fun _ => zero_le_one) (M := 1) (fun _ => le_rfl) s t
  rw [← intervalIntegral.integral_finsetSum hint]
  have hpt : ∀ u ∈ Set.uIcc s t,
      (∑ m ∈ S, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) = 1 := fun u hu => by
    rw [Set.uIcc_of_le hst] at hu
    have hmem : regimeIdx sw lamSw u ∈ S :=
      Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
    rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u), ite_eq_left hmem]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Each regime active time `∫_s^t (if regime u = m then 1 else 0) du` is nonneg for `s ≤ t`. -/
theorem regime_len_nonneg {sw : Time → ℝ} {lamSw : ℝ} {s t : Time} (hst : s ≤ t) (m : ℤ) :
    0 ≤ ∫ u in s..t, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0 :=
  intervalIntegral.integral_nonneg hst fun _ _ => by split_ifs <;> norm_num

/-- **Universal dyadic Chebyshev past-cutoff on `condMeasure`:**
if `raw θ_d ω` is a `switchedCoxRaw` with switching coordinate `swCoord`, mean coordinates
`paramM1 m, paramM2 m` disjoint from `swCoord` (each with `lintegral (mean₁ m + mean₂ m) ≤ M_bar`),
load `≤ ρ ≤ 1/4`, and measurable increments, then for EVERY `t : Time` and EVERY `T₁ > 0`:
`condMeasure {q | ∃ s ≤ t - T₁, 0 < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)} ≤ 32 * ρ * M_bar / T₁`.
Zero bounds on past regime parameters are required! -/
theorem condMeasure_cox_past_sup_pos_le
    {sw : DynHyperSpace H R → Time → ℝ}
    (hsw0 : ∀ θ_d, sw θ_d 0 = 0) (hswm : ∀ θ_d, Monotone (sw θ_d))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : DynHyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ : DynHyperSpace H R → ℤ → ℝ}
    {M₁ M₂ : DynHyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ_d m, Continuous (rate₁ θ_d m)) (hcont₂ : ∀ θ_d m, Continuous (rate₂ θ_d m))
    (hnn₁ : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u) (hnn₂ : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u)
    (hbdd₁ : ∀ θ_d m u, rate₁ θ_d m u ≤ M₁ θ_d m) (hbdd₂ : ∀ θ_d m u, rate₂ θ_d m u ≤ M₂ θ_d m)
    (hm₁ : ∀ θ_d m, 0 ≤ mean₁ θ_d m) (hm₂ : ∀ θ_d m, 0 ≤ mean₂ θ_d m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {ρ M_bar : ℝ} (hρ0 : 0 ≤ ρ) (hρ4 : ρ ≤ 1 / 4) (hMbar : 0 ≤ M_bar)
    (hload : ∀ θ_d m u, mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ)
    (P_m : DynHyperCoord H R → Prop) [DecidablePred P_m]
    (hsw_indep : ∀ (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val),
      sw ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hmean_indep : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
      mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
          + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m
          + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hmean_meas : ∀ m : ℤ, Measurable fun θ_d : DynHyperSpace H R =>
      ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m))
    (hmean_int : ∀ m : ℤ,
      ∫⁻ θ_d : DynHyperSpace H R, ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m) ∂dynHyperMeasure
        ≤ ENNReal.ofReal M_bar)
    (hraw_meas : ∀ s t : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) t
        - switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s)
    {t T₁ : ℝ} (hT₁ : 0 < T₁) :
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ s : Time, s ≤ t - T₁ ∧ 0 < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)}
      ≤ ENNReal.ofReal (32 * ρ * M_bar / T₁) := by
  intro raw
  set e := splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)
  set μ₁ : Measure ((c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  set μ₂ : Measure ((c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  have : IsProbabilityMeasure μ₁ := inferInstance
  have : IsProbabilityMeasure μ₂ := inferInstance
  have hmp_e : MeasurePreserving e dynHyperMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P_m (fun c : DynHyperCoord H R => hyperCoordLaw c.1)
  have hraw_mono : ∀ θ_d ω, Monotone (raw θ_d ω) := fun θ_d ω =>
    switchedCoxRaw_monotone (hsw0 θ_d) (hswm θ_d) hlam (hcont₁ θ_d) (hcont₂ θ_d)
      (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d) (hm₁ θ_d) (hm₂ θ_d)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ s : Time, s ≤ t - T₁ ∧ 0 < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)}
      ⊆ ⋃ k : ℕ, {q : DynHyperSpace H R × DynSpace H R |
          ((2 : ℝ) ^ (k + 1) * T₁) / 2
            < raw q.1 q.2 t - raw q.1 q.2 (t - (2 : ℝ) ^ (k + 1) * T₁)} :=
    fun q hq => Set.mem_iUnion.mpr (monotone_past_sup_pos_exists_dyadic (hraw_mono q.1 q.2) hT₁ hq)
  -- Bound each dyadic slice `k` via Fubini + `switchedCoxRaw_sub_chebyshev_le` + `splitPiEquiv`.
  have hk_bound : ∀ k : ℕ,
      condMeasure {q : DynHyperSpace H R × DynSpace H R |
          ((2 : ℝ) ^ (k + 1) * T₁) / 2
            < raw q.1 q.2 t - raw q.1 q.2 (t - (2 : ℝ) ^ (k + 1) * T₁)}
        ≤ ENNReal.ofReal (16 * ρ * M_bar / T₁) * (ENNReal.ofReal (1 / 2)) ^ k := fun k => by
    set L : ℝ := (2 : ℝ) ^ (k + 1) * T₁
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    set s : Time := t - L
    have hst : s < t := by dsimp only [s]; linarith
    have hts_eq : t - s = L := by dsimp only [s]; ring
    set A_k : Set (DynHyperSpace H R × DynSpace H R) := {q | L / 2 < raw q.1 q.2 t - raw q.1 q.2 s}
    have hA_m : MeasurableSet A_k := measurableSet_Ioi.preimage (hraw_meas s t)
    -- Apply `Measure.prod_apply` on `condMeasure = dynHyperMeasure.prod dynMeasure`.
    have hprod_eq : condMeasure A_k
        = ∫⁻ θ_d : DynHyperSpace H R,
            dynMeasure {ω : DynSpace H R | L / 2 < raw θ_d ω t - raw θ_d ω s} ∂dynHyperMeasure := by
      unfold condMeasure
      rw [Measure.prod_apply hA_m]
      rfl
    rw [hprod_eq]
    -- Pointwise bound the inner `dynMeasure` using `switchedCoxRaw_sub_chebyshev_le`.
    set S_of : DynHyperSpace H R → Finset ℤ := fun θ_d =>
      Finset.Icc (regimeIdx (sw θ_d) lamSw s) (regimeIdx (sw θ_d) lamSw t)
    set len_of : DynHyperSpace H R → ℤ → ℝ := fun θ_d m =>
      ∫ u in s..t, if regimeIdx (sw θ_d) lamSw u = m then (1 : ℝ) else 0
    have hpt : ∀ θ_d : DynHyperSpace H R,
        dynMeasure {ω : DynSpace H R | L / 2 < raw θ_d ω t - raw θ_d ω s}
          ≤ ENNReal.ofReal (32 * ρ / L ^ 2)
            * ∑ m ∈ S_of θ_d,
                ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m) * ENNReal.ofReal (len_of θ_d m) := by
      intro θ_d
      have hch := switchedCoxRaw_sub_chebyshev_le (hsw0 θ_d) (hswm θ_d) hlam
        (hcont₁ θ_d) (hcont₂ θ_d) (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d)
        (hm₁ θ_d) (hm₂ θ_d) hind hlaw₁ hlaw₂ hst hρ0 hρ4 (hload θ_d)
      rw [hts_eq] at hch
      refine hch.trans_eq ?_
      have hrew : 32 * ρ * (∑ m ∈ S_of θ_d, (mean₁ θ_d m + mean₂ θ_d m) * len_of θ_d m) / L ^ 2
          = (32 * ρ / L ^ 2) * ∑ m ∈ S_of θ_d, (mean₁ θ_d m + mean₂ θ_d m) * len_of θ_d m := by
        ring
      rw [hrew, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun m _ =>
          mul_nonneg (add_nonneg (hm₁ θ_d m) (hm₂ θ_d m)) (regime_len_nonneg hst.le m)]
      congr 1
      refine Finset.sum_congr rfl fun m _ =>
        ENNReal.ofReal_mul (add_nonneg (hm₁ θ_d m) (hm₂ θ_d m))
    -- Pull `lintegral` back through `splitPiEquiv P_m` to separate `(mean₁ + mean₂)` from `sw`.
    let F : ((c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        × ((c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val) → ℝ≥0∞ := fun uv =>
      let θ_d := e.symm uv
      ∑ m ∈ S_of θ_d, ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m) * ENNReal.ofReal (len_of θ_d m)
    -- Bound using a single-v slice `∫⁻ u, F (u, v) ∂μ₁ ≤ ofReal (M_bar * L)` for EVERY `v`!
    have hmean_u : ∀ (m : ℤ) (v : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
        ∫⁻ u, ENNReal.ofReal (mean₁ (e.symm (u, v)) m + mean₂ (e.symm (u, v)) m) ∂μ₁
          ≤ ENNReal.ofReal M_bar := fun m v => by
      have hm_uv : Measurable fun uv : ((c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
          × ((c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val) =>
          ENNReal.ofReal (mean₁ (e.symm uv) m + mean₂ (e.symm uv) m) :=
        (hmean_meas m).comp e.symm.measurable
      have htot : ∫⁻ uv, ENNReal.ofReal (mean₁ (e.symm uv) m + mean₂ (e.symm uv) m) ∂(μ₁.prod μ₂)
          ≤ ENNReal.ofReal M_bar := by
        rw [← hmp_e.map_eq, lintegral_map hm_uv e.measurable]
        have hcomp : ∀ θ_d, e.symm (e θ_d) = θ_d := fun θ_d => e.symm_apply_apply θ_d
        simpa only [hcomp] using hmean_int m
      have hconst_v : ∀ v', ∫⁻ u, ENNReal.ofReal (mean₁ (e.symm (u, v')) m
            + mean₂ (e.symm (u, v')) m) ∂μ₁
          = ∫⁻ u, ENNReal.ofReal (mean₁ (e.symm (u, v)) m + mean₂ (e.symm (u, v)) m) ∂μ₁ :=
        fun v' => lintegral_congr fun u => congrArg ENNReal.ofReal (hmean_indep m u v' v)
      calc ∫⁻ u, ENNReal.ofReal (mean₁ (e.symm (u, v)) m + mean₂ (e.symm (u, v)) m) ∂μ₁
          = ∫⁻ v', ∫⁻ u, ENNReal.ofReal (mean₁ (e.symm (u, v')) m
              + mean₂ (e.symm (u, v')) m) ∂μ₁ ∂μ₂ := by
            simp_rw [hconst_v]; rw [lintegral_const, measure_univ, mul_one]
        _ = ∫⁻ uv, ENNReal.ofReal (mean₁ (e.symm uv) m + mean₂ (e.symm uv) m) ∂(μ₁.prod μ₂) :=
            (lintegral_prod_symm _ hm_uv.aemeasurable).symm
        _ ≤ ENNReal.ofReal M_bar := htot
    -- Integrate `dynMeasure A_k` via `lintegral_prod_symm` (outer `v`, inner `u`)!
    have hinner_meas : Measurable fun θ_d : DynHyperSpace H R =>
        dynMeasure {ω : DynSpace H R | L / 2 < raw θ_d ω t - raw θ_d ω s} := by
      have hm_ind : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
          A_k.indicator (fun _ => (1 : ℝ≥0∞)) q :=
        (measurable_const (a := (1 : ℝ≥0∞))).indicator hA_m
      have heq : (fun θ_d : DynHyperSpace H R =>
          dynMeasure {ω : DynSpace H R | L / 2 < raw θ_d ω t - raw θ_d ω s})
          = fun θ_d => ∫⁻ ω, A_k.indicator (fun _ => (1 : ℝ≥0∞)) (θ_d, ω) ∂dynMeasure := by
        funext θ_d
        have hsec : MeasurableSet {ω : DynSpace H R | (θ_d, ω) ∈ A_k} :=
          hA_m.preimage (measurable_const.prodMk measurable_id)
        change dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ A_k} = _
        rw [← lintegral_indicator_one hsec]
        refine lintegral_congr fun ω => ?_
        by_cases hω : (θ_d, ω) ∈ A_k <;> simp [Set.indicator, hω]
      rw [heq]
      exact hm_ind.lintegral_prod_right'
    have hpull : ∫⁻ θ_d : DynHyperSpace H R,
          dynMeasure {ω : DynSpace H R | L / 2 < raw θ_d ω t - raw θ_d ω s} ∂dynHyperMeasure
        = ∫⁻ v, (∫⁻ u, dynMeasure {ω : DynSpace H R |
            L / 2 < raw (e.symm (u, v)) ω t - raw (e.symm (u, v)) ω s} ∂μ₁) ∂μ₂ := by
      have hm_comp : Measurable fun uv : ((c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
          × ((c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val) =>
          dynMeasure {ω : DynSpace H R | L / 2 < raw (e.symm uv) ω t - raw (e.symm uv) ω s} :=
        hinner_meas.comp e.symm.measurable
      rw [← lintegral_prod_symm _ hm_comp.aemeasurable, ← hmp_e.map_eq,
        lintegral_map hm_comp e.measurable]
      refine lintegral_congr fun θ_d => ?_
      rw [e.symm_apply_apply]
    rw [hpull]
    have hfiber : ∀ v, ∫⁻ u, dynMeasure {ω : DynSpace H R |
          L / 2 < raw (e.symm (u, v)) ω t - raw (e.symm (u, v)) ω s} ∂μ₁
        ≤ ENNReal.ofReal (32 * ρ / L ^ 2) * ENNReal.ofReal (M_bar * L) := fun v => by
      -- Pick a dummy `u₀` since `sw` depends only on `v`!
      have hu₀ : Nonempty ((c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val) := by
        have hne : Nonempty (DynHyperSpace H R) := by
          have : (dynHyperMeasure (H := H) (R := R)) Set.univ = 1 := measure_univ
          by_contra h
          rw [not_nonempty_iff] at h
          have : (Set.univ : Set (DynHyperSpace H R)) = ∅ := Set.eq_empty_of_isEmpty _
          simp [this] at *
        exact ⟨(e (Classical.arbitrary (DynHyperSpace H R))).1⟩
      obtain ⟨u₀⟩ := hu₀
      set θ₀ := e.symm (u₀, v)
      have hSw_eq : ∀ u, sw (e.symm (u, v)) = sw θ₀ := fun u => hsw_indep u v u₀
      have hS_eq : ∀ u, S_of (e.symm (u, v)) = S_of θ₀ := fun u => by
        dsimp only [S_of]; rw [hSw_eq u]
      have hlen_eq : ∀ u m, len_of (e.symm (u, v)) m = len_of θ₀ m := fun u m => by
        dsimp only [len_of]; rw [hSw_eq u]
      calc ∫⁻ u, dynMeasure {ω : DynSpace H R |
              L / 2 < raw (e.symm (u, v)) ω t - raw (e.symm (u, v)) ω s} ∂μ₁
          ≤ ∫⁻ u, (ENNReal.ofReal (32 * ρ / L ^ 2)
              * ∑ m ∈ S_of θ₀, ENNReal.ofReal (mean₁ (e.symm (u, v)) m + mean₂ (e.symm (u, v)) m)
                  * ENNReal.ofReal (len_of θ₀ m)) ∂μ₁ := by
            refine lintegral_mono fun u => ?_
            have h1 := hpt (e.symm (u, v))
            simpa only [hS_eq u, hlen_eq u] using h1
        _ = ENNReal.ofReal (32 * ρ / L ^ 2)
              * ∑ m ∈ S_of θ₀, (∫⁻ u, ENNReal.ofReal (mean₁ (e.symm (u, v)) m
                  + mean₂ (e.symm (u, v)) m) ∂μ₁) * ENNReal.ofReal (len_of θ₀ m) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            have hm_term : ∀ m ∈ S_of θ₀, Measurable fun u =>
                ENNReal.ofReal (mean₁ (e.symm (u, v)) m + mean₂ (e.symm (u, v)) m)
                  * ENNReal.ofReal (len_of θ₀ m) := fun m _ =>
              ((hmean_meas m).comp (e.symm.measurable.comp
                (measurable_id.prodMk measurable_const))).mul_const _
            rw [lintegral_finsetSum (S_of θ₀) hm_term]
            refine Finset.sum_congr rfl fun m _ => lintegral_mul_const _
              ((hmean_meas m).comp (e.symm.measurable.comp
                (measurable_id.prodMk measurable_const)))
        _ ≤ ENNReal.ofReal (32 * ρ / L ^ 2)
              * ∑ m ∈ S_of θ₀, ENNReal.ofReal M_bar * ENNReal.ofReal (len_of θ₀ m) := by
            gcongr with m _
            exact hmean_u m v
        _ = ENNReal.ofReal (32 * ρ / L ^ 2) * ENNReal.ofReal (M_bar * L) := by
            congr 1
            rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun m _ =>
                regime_len_nonneg hst.le m,
              regime_len_sum_eq (hswm θ₀) hlam hst.le, hts_eq, ENNReal.ofReal_mul hMbar]
    calc ∫⁻ v, (∫⁻ u, dynMeasure {ω : DynSpace H R |
            L / 2 < raw (e.symm (u, v)) ω t - raw (e.symm (u, v)) ω s} ∂μ₁) ∂μ₂
        ≤ ∫⁻ _v, (ENNReal.ofReal (32 * ρ / L ^ 2) * ENNReal.ofReal (M_bar * L)) ∂μ₂ :=
          lintegral_mono hfiber
      _ = ENNReal.ofReal (32 * ρ / L ^ 2) * ENNReal.ofReal (M_bar * L) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal (16 * ρ * M_bar / T₁) * (ENNReal.ofReal (1 / 2)) ^ k := by
          rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [L]
          rw [pow_succ, one_div, inv_pow]
          field_simp [hT₁.ne', (pow_pos (two_pos : (0 : ℝ) < 2) k).ne']
          ring
  -- Sum dyadic terms `∑' k, (1/2)^k = 2`.
  calc condMeasure {q : DynHyperSpace H R × DynSpace H R |
          ∃ s : Time, s ≤ t - T₁ ∧ 0 < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)}
      ≤ condMeasure (⋃ k : ℕ, {q : DynHyperSpace H R × DynSpace H R |
          ((2 : ℝ) ^ (k + 1) * T₁) / 2
            < raw q.1 q.2 t - raw q.1 q.2 (t - (2 : ℝ) ^ (k + 1) * T₁)}) := measure_mono hsub
    _ ≤ ∑' k : ℕ, condMeasure {q : DynHyperSpace H R × DynSpace H R |
          ((2 : ℝ) ^ (k + 1) * T₁) / 2
            < raw q.1 q.2 t - raw q.1 q.2 (t - (2 : ℝ) ^ (k + 1) * T₁)} := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (16 * ρ * M_bar / T₁) * (ENNReal.ofReal (1 / 2)) ^ k :=
        tsum_le_tsum hk_bound
    _ = ENNReal.ofReal (16 * ρ * M_bar / T₁) * ∑' k : ℕ, (ENNReal.ofReal (1 / 2)) ^ k :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (32 * ρ * M_bar / T₁) := by
        have hgeom : (∑' k : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ k) = ENNReal.ofReal 2 := by
          rw [ENNReal.tsum_geometric,
            show (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num,
            ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          norm_num
        rw [hgeom, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end GenericDyadicPastCutoff

/-! ## Section 2: Generic single-regime 4-band linear-load Cox window tail on `condMeasure` -/

section GenericSingleRegimeWindow

/-- Helper: `∫⁻ x, ofReal (c * exp (σ * x)) ∂(gaussianReal 0 1) = ofReal (c * exp (σ² / 2))`. -/
theorem lintegral_const_mul_exp_gaussianReal {c σ : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x : ℝ, ENNReal.ofReal (c * Real.exp (σ * x)) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (c * Real.exp (σ ^ 2 / 2)) := by
  have hint : Integrable (fun x : ℝ => c * Real.exp (σ * x)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal σ).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => mul_nonneg hc (Real.exp_pos _).le),
    integral_const_mul, integral_exp_mul_gaussianReal]

/-- Helper: on an interval `[s, t]` where `regimeIdx sw lamSw` is constant (`= m₀`), the
increment `switchedCoxRaw ... t - switchedCoxRaw ... s` depends only on regime `m₀`. -/
private theorem switchedCoxRaw_sub_single_regime {sw : Time → ℝ} (hsw0 : sw 0 = 0)
    (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    {s t : Time} (hst : s ≤ t) {m₀ : ℤ}
    (hreg_s : regimeIdx sw lamSw s = m₀) (hreg_t : regimeIdx sw lamSw t = m₀) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ t
      - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ s
      = mean₁ m₀ * (path₁ m₀ (regimeCumIntensity sw lamSw rate₁ m₀ t)
          - path₁ m₀ (regimeCumIntensity sw lamSw rate₁ m₀ s))
        + mean₂ m₀ * (path₂ m₀ (regimeCumIntensity sw lamSw rate₂ m₀ t)
          - path₂ m₀ (regimeCumIntensity sw lamSw rate₂ m₀ s)) := by
  let Sbig : Finset ℤ := {m₀} ∪ Finset.Icc (min 0 m₀) (max 0 m₀)
  rw [switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 (S := Sbig)
      (by rw [hreg_t]; exact Finset.subset_union_right),
    switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 (S := Sbig)
      (by rw [hreg_s]; exact Finset.subset_union_right),
    ← Finset.sum_sub_distrib]
  symm
  rw [← Finset.sum_singleton (a := m₀) (f := fun m =>
      mean₁ m * (path₁ m (regimeCumIntensity sw lamSw rate₁ m t)
        - path₁ m (regimeCumIntensity sw lamSw rate₁ m s))
      + mean₂ m * (path₂ m (regimeCumIntensity sw lamSw rate₂ m t)
        - path₂ m (regimeCumIntensity sw lamSw rate₂ m s)))]
  refine (Finset.sum_subset Finset.subset_union_left fun m _ hm0 => ?_).trans
    (Finset.sum_congr rfl fun _ _ => by ring)
  have hne : m ≠ m₀ := by simpa using hm0
  have hzero : ∀ (r : ℤ → Time → ℝ), Continuous (r m) → (∀ u, 0 ≤ r m u) →
      (∃ M, ∀ u, r m u ≤ M) →
      regimeCumIntensity sw lamSw r m t - regimeCumIntensity sw lamSw r m s = 0 := by
    intro r hcr hnn ⟨M, hMb⟩
    rw [regimeCumIntensity_sub hswm hlam m hcr hnn hMb s t,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · exact intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hst] at hu
    have hreg_u : regimeIdx sw lamSw u = m₀ :=
      le_antisymm (hreg_t ▸ regimeIdx_mono hswm hlam hu.2)
        (hreg_s ▸ regimeIdx_mono hswm hlam hu.1)
    rw [hreg_u, ite_eq_right]
    intro heq; exact hne heq.symm
  rw [sub_eq_zero.mp (hzero rate₁ (hcont₁ m) (hnn₁ m) ⟨M₁ m, hbdd₁ m⟩),
    sub_eq_zero.mp (hzero rate₂ (hcont₂ m) (hnn₂ m) ⟨M₂ m, hbdd₂ m⟩)]
  ring

/-- **Single band of the single-regime linear-load Cox window tail on `condMeasure`:**
on a single band `z_lo < max (Z_m1 m₀) (Z_m2 m₀) ≤ z_hi` (or `max ≤ z_hi` when `p_band = 1`)
with `Z_load m₀ ≤ z_ld`, integrates `switchedCoxRaw_window_sup_linearLoad_le` over the
independent load coordinate `Z_load m₀ ~ N(0, 1)` and mean-tail indicator `B`, yielding
`(c_ld * exp (σ_ld² / 2)) * p_band * (75 * exp (-(7 / 8) * a / M_hi))`. -/
theorem condMeasure_cox_singleRegime_band_le
    {sw : DynHyperSpace H R → Time → ℝ}
    (hsw0 : ∀ θ_d, sw θ_d 0 = 0) (hswm : ∀ θ_d, Monotone (sw θ_d))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : DynHyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ : DynHyperSpace H R → ℤ → ℝ}
    {M₁ M₂ : DynHyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ_d m, Continuous (rate₁ θ_d m)) (hcont₂ : ∀ θ_d m, Continuous (rate₂ θ_d m))
    (hnn₁ : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u) (hnn₂ : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u)
    (hbdd₁ : ∀ θ_d m u, rate₁ θ_d m u ≤ M₁ θ_d m) (hbdd₂ : ∀ θ_d m u, rate₂ θ_d m u ≤ M₂ θ_d m)
    (hm₁ : ∀ θ_d m, 0 ≤ mean₁ θ_d m) (hm₂ : ∀ θ_d m, 0 ≤ mean₂ θ_d m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {Z_ld Z_m1 Z_m2 : DynHyperSpace H R → ℤ → ℝ}
    {c_ld σ_ld c_m σ_m : ℝ} (hcld : 0 < c_ld) (hσld : 0 ≤ σ_ld) (hcm : 0 < c_m) (hσm : 0 < σ_m)
    (hload_bound : ∀ θ_d m u,
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u
        ≤ c_ld * Real.exp (σ_ld * Z_ld θ_d m))
    (hmean_bound : ∀ θ_d m,
      mean₁ θ_d m ≤ c_m * Real.exp (σ_m * Z_m1 θ_d m)
        ∧ mean₂ θ_d m ≤ c_m * Real.exp (σ_m * Z_m2 θ_d m))
    (P_ld : DynHyperCoord H R → Prop) [DecidablePred P_ld]
    (hsw_no_ld : ∀ (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
      sw ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hld_only_ld : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val),
      Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hld_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_ld θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    {t T₁ a z_ld z_hi p_band : ℝ} (hT₁ : 0 ≤ T₁)
    (hreg_meas : Measurable fun θ_d : DynHyperSpace H R => regimeIdx (sw θ_d) lamSw t)
    (hraw_meas : ∀ s t : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) t
        - switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s)
    (hρ64 : c_ld * Real.exp (σ_ld * z_ld) ≤ 1 / 64)
    (haM : 8 / 7 * (c_m * Real.exp (σ_m * z_hi)) ≤ a)
    {B_m : DynHyperSpace H R → Prop} (hBm_meas : MeasurableSet {θ_d | B_m θ_d})
    (hBm_no_ld : ∀ (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
      B_m ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        ↔ B_m ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hBm_prob : dynHyperMeasure {θ_d | B_m θ_d} ≤ ENNReal.ofReal p_band)
    (hBm_hi : ∀ θ_d, B_m θ_d →
      let m₀ := regimeIdx (sw θ_d) lamSw t
      Z_m1 θ_d m₀ ≤ z_hi ∧ Z_m2 θ_d m₀ ≤ z_hi)
    (hBm_nosw : ∀ θ_d, B_m θ_d →
      regimeIdx (sw θ_d) lamSw (t - T₁ - c_m * Real.exp (σ_m * z_hi))
        = regimeIdx (sw θ_d) lamSw t) :
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let M_hi : ℝ := c_m * Real.exp (σ_m * z_hi)
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        B_m q.1 ∧ Z_ld q.1 (regimeIdx (sw q.1) lamSw t) ≤ z_ld
          ∧ ∃ s ∈ Set.Icc (t - T₁) t, a < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)}
      ≤ ENNReal.ofReal ((c_ld * Real.exp (σ_ld ^ 2 / 2)) * p_band
          * (75 * Real.exp (-(7 / 8 : ℝ) * a / M_hi))) := by
  intro raw M_hi
  have hM_pos : 0 < M_hi := mul_pos hcm (Real.exp_pos _)
  have hraw_mono : ∀ θ_d ω, Monotone (raw θ_d ω) := fun θ_d ω =>
    switchedCoxRaw_monotone (hsw0 θ_d) (hswm θ_d) hlam (hcont₁ θ_d) (hcont₂ θ_d)
      (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d) (hm₁ θ_d) (hm₂ θ_d)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  -- Step 1: Rational-density representation makes `E_win` exactly measurable (only monotonicity!).
  let Q_pts : Set Time := (Set.Icc (t - T₁) t ∩ Set.range ((↑) : ℚ → ℝ)) ∪ {t - T₁}
  have hQ_count : Q_pts.Countable :=
    ((Set.countable_range ((↑) : ℚ → ℝ)).mono Set.inter_subset_right).union
      (Set.countable_singleton _)
  have hQ_sub_Icc : Q_pts ⊆ Set.Icc (t - T₁) t := by
    intro s hs
    rcases hs with ⟨hs, _⟩ | rfl
    · exact hs
    · exact ⟨le_rfl, by linarith⟩
  let E_win : Set (DynHyperSpace H R × DynSpace H R) :=
    ⋃ s ∈ Q_pts, {q | a < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)}
  have hE_win_meas : MeasurableSet E_win :=
    MeasurableSet.biUnion hQ_count fun s _ =>
      measurableSet_Ioi.preimage ((hraw_meas s t).sub measurable_const)
  have hE_win_eq : ∀ θ_d ω,
      (θ_d, ω) ∈ E_win ↔ ∃ s ∈ Set.Icc (t - T₁) t, a < raw θ_d ω t - raw θ_d ω s - (t - s) := by
    intro θ_d ω
    constructor
    · intro h
      obtain ⟨s, hsQ, hlt⟩ := Set.mem_iUnion₂.mp h
      exact ⟨s, hQ_sub_Icc hsQ, hlt⟩
    · rintro ⟨s, hs, hlt⟩
      rcases hs.1.eq_or_lt with rfl | hgt
      · exact Set.mem_iUnion₂.mpr ⟨t - T₁, Or.inr rfl, hlt⟩
      · set ε : ℝ := (raw θ_d ω t - raw θ_d ω s - (t - s) - a) / 2
        have hε : 0 < ε := by dsimp only [ε]; linarith
        have hlt_s : max (t - T₁) (s - ε) < s := max_lt hgt (by linarith)
        obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt_s
        have hq_Icc : (q : ℝ) ∈ Set.Icc (t - T₁) t :=
          ⟨(le_max_left _ _).trans hq_lo.le, hq_hi.le.trans hs.2⟩
        have hmono := hraw_mono θ_d ω hq_hi.le
        have hsr : s - (q : ℝ) < ε := by
          have : s - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
          linarith
        refine Set.mem_iUnion₂.mpr ⟨(q : ℝ), Or.inl ⟨hq_Icc, q, rfl⟩, ?_⟩
        change a < raw θ_d ω t - raw θ_d ω (q : ℝ) - (t - (q : ℝ))
        dsimp only [ε] at hsr
        linarith
  -- Step 2: Measurability of `G := {θ_d | B_m θ_d ∧ Z_ld θ_d (reg θ_d) ≤ z_ld}`.
  let G : Set (DynHyperSpace H R) :=
    {θ_d | B_m θ_d ∧ Z_ld θ_d (regimeIdx (sw θ_d) lamSw t) ≤ z_ld}
  have hG_meas : MeasurableSet G := by
    have hG_eq : G = ⋃ m : ℤ,
        ({θ_d | B_m θ_d} ∩ {θ_d | regimeIdx (sw θ_d) lamSw t = m} ∩ {θ_d | Z_ld θ_d m ≤ z_ld}) := by
      ext θ_d; simp [G]
    rw [hG_eq]
    exact MeasurableSet.iUnion fun m =>
      (hBm_meas.inter ((measurableSet_singleton m).preimage hreg_meas)).inter
        (measurableSet_Iic.preimage (hld_law m).measurable)
  let A : Set (DynHyperSpace H R × DynSpace H R) := (G ×ˢ Set.univ) ∩ E_win
  have hA_meas : MeasurableSet A := (hG_meas.prod MeasurableSet.univ).inter hE_win_meas
  have hA_eq : {q : DynHyperSpace H R × DynSpace H R |
        B_m q.1 ∧ Z_ld q.1 (regimeIdx (sw q.1) lamSw t) ≤ z_ld
          ∧ ∃ s ∈ Set.Icc (t - T₁) t, a < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)} = A := by
    ext ⟨θ_d, ω⟩
    simp only [A, G, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq,
      hE_win_eq]
    tauto
  rw [hA_eq]
  have hprod_eq : condMeasure A
      = ∫⁻ θ_d : DynHyperSpace H R, dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ A}
          ∂dynHyperMeasure := by
    unfold condMeasure; rw [Measure.prod_apply hA_meas]; rfl
  rw [hprod_eq]
  -- Step 3: Fiberwise single-regime Cramér–Lundberg bound for every `θ_d ∈ G`.
  set C_cl : ℝ := 75 * Real.exp (-(7 / 8 : ℝ) * a / M_hi)
  have hCcl_nn : 0 ≤ C_cl := by dsimp only [C_cl]; positivity
  have hfiber_ω : ∀ θ_d : DynHyperSpace H R,
      dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ A}
        ≤ {θ_d' | B_m θ_d'}.indicator
            (fun θ_d' => ENNReal.ofReal C_cl
              * ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d' (regimeIdx (sw θ_d') lamSw t))))
            θ_d := by
    intro θ_d
    by_cases hG : θ_d ∈ G
    · obtain ⟨hB, hZld⟩ := hG
      rw [Set.indicator_of_mem hB]
      set m₀ : ℤ := regimeIdx (sw θ_d) lamSw t
      set ρ_θ : ℝ := c_ld * Real.exp (σ_ld * Z_ld θ_d m₀)
      have hρ_pos : 0 < ρ_θ := mul_pos hcld (Real.exp_pos _)
      have hρ_le64 : ρ_θ ≤ 1 / 64 := by
        calc ρ_θ = c_ld * Real.exp (σ_ld * Z_ld θ_d m₀) := rfl
          _ ≤ c_ld * Real.exp (σ_ld * z_ld) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hZld hσld)) hcld.le
          _ ≤ 1 / 64 := hρ64
      have hnosw : regimeIdx (sw θ_d) lamSw (t - T₁ - M_hi) = m₀ := hBm_nosw θ_d hB
      -- Freeze the regime coefficients at `m₀` (identical increments on `[t - T₁, t]`).
      let rawC : DynSpace H R → Time → ℝ := fun ω =>
        switchedCoxRaw (sw θ_d) lamSw (fun _ => rate₁ θ_d m₀) (fun _ => rate₂ θ_d m₀)
          (fun _ => mean₁ θ_d m₀) (fun _ => mean₂ θ_d m₀)
          (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
      have hinc_eq : ∀ ω s, s ∈ Set.Icc (t - T₁) t →
          raw θ_d ω t - raw θ_d ω s = rawC ω t - rawC ω s := fun ω s hs => by
        have hs_ge : t - T₁ - M_hi ≤ s := by linarith [hs.1]
        have hreg_s : regimeIdx (sw θ_d) lamSw s = m₀ :=
          le_antisymm (regimeIdx_mono (hswm θ_d) hlam hs.2)
            (hnosw ▸ regimeIdx_mono (hswm θ_d) hlam hs_ge)
        have h1 := switchedCoxRaw_sub_single_regime (hsw0 θ_d) (hswm θ_d) hlam
          (mean₁ := mean₁ θ_d) (mean₂ := mean₂ θ_d)
          (hcont₁ θ_d) (hcont₂ θ_d) (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d)
          (fun m => pausedPath_zero (cell₁ ω m)) (fun m => pausedPath_zero (cell₂ ω m))
          hs.2 hreg_s rfl
        have h2 := switchedCoxRaw_sub_single_regime (hsw0 θ_d) (hswm θ_d) hlam
          (mean₁ := fun _ => mean₁ θ_d m₀) (mean₂ := fun _ => mean₂ θ_d m₀)
          (fun _ => hcont₁ θ_d m₀) (fun _ => hcont₂ θ_d m₀)
          (fun _ => hnn₁ θ_d m₀) (fun _ => hnn₂ θ_d m₀)
          (fun _ => hbdd₁ θ_d m₀) (fun _ => hbdd₂ θ_d m₀)
          (fun m => pausedPath_zero (cell₁ ω m)) (fun m => pausedPath_zero (cell₂ ω m))
          hs.2 hreg_s rfl
        have hI1t : regimeCumIntensity (sw θ_d) lamSw (rate₁ θ_d) m₀ t
            = regimeCumIntensity (sw θ_d) lamSw (fun _ => rate₁ θ_d m₀) m₀ t := rfl
        have hI1s : regimeCumIntensity (sw θ_d) lamSw (rate₁ θ_d) m₀ s
            = regimeCumIntensity (sw θ_d) lamSw (fun _ => rate₁ θ_d m₀) m₀ s := rfl
        have hI2t : regimeCumIntensity (sw θ_d) lamSw (rate₂ θ_d) m₀ t
            = regimeCumIntensity (sw θ_d) lamSw (fun _ => rate₂ θ_d m₀) m₀ t := rfl
        have hI2s : regimeCumIntensity (sw θ_d) lamSw (rate₂ θ_d) m₀ s
            = regimeCumIntensity (sw θ_d) lamSw (fun _ => rate₂ θ_d m₀) m₀ s := rfl
        dsimp only [raw, rawC]
        rw [h1, h2, hI1t, hI1s, hI2t, hI2s]
      have hsub_ω : {ω : DynSpace H R | (θ_d, ω) ∈ A}
          ⊆ {ω : DynSpace H R | ∃ s ∈ Set.Icc (t - T₁) t, a < rawC ω t - rawC ω s - (t - s)} := by
        intro ω hω
        have hw' : (θ_d, ω) ∈ E_win := hω.2
        obtain ⟨s, hs, hlt⟩ := (hE_win_eq θ_d ω).mp hw'
        exact ⟨s, hs, by rwa [← hinc_eq ω s hs]⟩
      have hmean_m0 : mean₁ θ_d m₀ ≤ M_hi ∧ mean₂ θ_d m₀ ≤ M_hi := by
        obtain ⟨h1, h2⟩ := hmean_bound θ_d m₀
        obtain ⟨hz1, hz2⟩ := hBm_hi θ_d hB
        exact ⟨h1.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz1 hσm.le)) hcm.le),
          h2.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz2 hσm.le)) hcm.le)⟩
      have hcl := switchedCoxRaw_window_sup_linearLoad_le (hsw0 θ_d) (hswm θ_d) hlam
        (fun _ => hcont₁ θ_d m₀) (fun _ => hcont₂ θ_d m₀)
        (fun _ => hnn₁ θ_d m₀) (fun _ => hnn₂ θ_d m₀)
        (fun _ => hbdd₁ θ_d m₀) (fun _ => hbdd₂ θ_d m₀)
        (fun _ => hm₁ θ_d m₀) (fun _ => hm₂ θ_d m₀)
        hind hlaw₁ hlaw₂ (t := t) hT₁ hM_pos hρ_pos.le hρ_le64 haM
        (fun _ _ => hmean_m0) (fun _ u => hload_bound θ_d m₀ u)
      refine (measure_mono hsub_ω).trans (hcl.trans_eq ?_)
      rw [← ENNReal.ofReal_mul hCcl_nn]
      congr 1; dsimp only [C_cl, ρ_θ]; ring
    · have hEmpty : {ω : DynSpace H R | (θ_d, ω) ∈ A} = ∅ := by
        ext ω; simp [A, hG]
      rw [hEmpty, measure_empty]
      exact zero_le
  -- Step 4: Integrate the product bound over `dynHyperMeasure` via `splitPiEquiv P_ld`.
  set e := splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)
  set μ₁ : Measure ((c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  set μ₂ : Measure ((c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  have : IsProbabilityMeasure μ₁ := inferInstance
  have : IsProbabilityMeasure μ₂ := inferInstance
  have hmp_e : MeasurePreserving e dynHyperMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P_ld (fun c : DynHyperCoord H R => hyperCoordLaw c.1)
  have hm_Zld_reg : Measurable fun θ_d : DynHyperSpace H R =>
      ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d (regimeIdx (sw θ_d) lamSw t))) := by
    have heq : (fun θ_d : DynHyperSpace H R =>
        ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d (regimeIdx (sw θ_d) lamSw t))))
        = fun θ_d => ⨆ m : ℤ, ({θ_d' | regimeIdx (sw θ_d') lamSw t = m}).indicator
            (fun θ_d' => ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d' m))) θ_d := by
      funext θ_d
      refine le_antisymm ?_ (iSup_le fun m => ?_)
      · refine le_trans ?_ (le_iSup _ (regimeIdx (sw θ_d) lamSw t))
        rw [Set.indicator_of_mem rfl]
      · by_cases hm : regimeIdx (sw θ_d) lamSw t = m
        · subst hm; rw [Set.indicator_of_mem rfl]
        · rw [Set.indicator_of_notMem (by simp [hm])]; exact zero_le
    rw [heq]
    refine Measurable.iSup fun m => Measurable.indicator ?_
      ((measurableSet_singleton m).preimage hreg_meas)
    exact ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (hld_law m).measurable)).const_mul _).ennreal_ofReal
  have hm_rhs : Measurable fun θ_d : DynHyperSpace H R =>
      {θ_d' | B_m θ_d'}.indicator
        (fun θ_d' => ENNReal.ofReal C_cl
          * ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d' (regimeIdx (sw θ_d') lamSw t))))
        θ_d :=
    (hm_Zld_reg.const_mul _).indicator hBm_meas
  have hne : Nonempty ((c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val) := by
    have hne0 : Nonempty (DynHyperSpace H R) := by
      have h1 : (dynHyperMeasure (H := H) (R := R)) Set.univ = 1 := measure_univ
      by_contra h
      rw [not_nonempty_iff] at h
      have : (Set.univ : Set (DynHyperSpace H R)) = ∅ := Set.eq_empty_of_isEmpty _
      simp [this] at h1
    exact ⟨(e (Classical.arbitrary (DynHyperSpace H R))).1⟩
  obtain ⟨u₀⟩ := hne
  have hld_u : ∀ (m : ℤ) (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val),
      ∫⁻ u, ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld (e.symm (u, v)) m)) ∂μ₁
        = ENNReal.ofReal (c_ld * Real.exp (σ_ld ^ 2 / 2)) := fun m v => by
    have hm_m : Measurable fun θ_d : DynHyperSpace H R =>
        ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d m)) :=
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hld_law m).measurable)).const_mul _).ennreal_ofReal
    have hm_uv : Measurable fun uv : ((c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        × ((c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val) =>
        ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld (e.symm uv) m)) :=
      hm_m.comp e.symm.measurable
    have hconst_v : ∀ v',
        ∫⁻ u, ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld (e.symm (u, v')) m)) ∂μ₁
          = ∫⁻ u, ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld (e.symm (u, v)) m)) ∂μ₁ :=
      fun v' => lintegral_congr fun u => by rw [hld_only_ld m u v' v]
    have htot : ∫⁻ uv, ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld (e.symm uv) m)) ∂(μ₁.prod μ₂)
        = ENNReal.ofReal (c_ld * Real.exp (σ_ld ^ 2 / 2)) := by
      rw [← hmp_e.map_eq, lintegral_map hm_uv e.measurable]
      have hcomp : ∀ θ_d, e.symm (e θ_d) = θ_d := fun θ_d => e.symm_apply_apply θ_d
      simp_rw [hcomp]
      have hmap_g : ∫⁻ θ_d, ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d m)) ∂dynHyperMeasure
          = ∫⁻ x : ℝ, ENNReal.ofReal (c_ld * Real.exp (σ_ld * x)) ∂(gaussianReal 0 1) := by
        have hm_g : Measurable fun x : ℝ => ENNReal.ofReal (c_ld * Real.exp (σ_ld * x)) :=
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).const_mul
            _).ennreal_ofReal
        rw [← (hld_law m).map_eq, lintegral_map hm_g (hld_law m).measurable]
      rw [hmap_g, lintegral_const_mul_exp_gaussianReal hcld.le]
    calc ∫⁻ u, ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld (e.symm (u, v)) m)) ∂μ₁
        = ∫⁻ v', ∫⁻ u, ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld (e.symm (u, v')) m))
            ∂μ₁ ∂μ₂ := by
          simp_rw [hconst_v]; rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ uv, ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld (e.symm uv) m)) ∂(μ₁.prod μ₂) :=
          (lintegral_prod_symm _ hm_uv.aemeasurable).symm
      _ = ENNReal.ofReal (c_ld * Real.exp (σ_ld ^ 2 / 2)) := htot
  have hBm_pull : ∫⁻ v, ({θ_d | B_m θ_d}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u₀, v))) ∂μ₂
      = dynHyperMeasure {θ_d | B_m θ_d} := by
    have hm_ind : Measurable fun uv =>
        {θ_d | B_m θ_d}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm uv) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hBm_meas).comp e.symm.measurable
    have hconst_u : ∀ v u,
        {θ_d | B_m θ_d}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v))
          = {θ_d | B_m θ_d}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u₀, v)) := fun v u => by
      by_cases h : B_m (e.symm (u₀, v))
      · rw [Set.indicator_of_mem ((hBm_no_ld u v u₀).mpr h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (fun h' => h ((hBm_no_ld u v u₀).mp h')),
          Set.indicator_of_notMem h]
    calc ∫⁻ v, {θ_d | B_m θ_d}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u₀, v)) ∂μ₂
        = ∫⁻ v, (∫⁻ u, {θ_d | B_m θ_d}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v)) ∂μ₁)
            ∂μ₂ := by
          refine lintegral_congr fun v => ?_
          simp_rw [hconst_u v]; rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ uv, {θ_d | B_m θ_d}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm uv) ∂(μ₁.prod μ₂) :=
          (lintegral_prod_symm _ hm_ind.aemeasurable).symm
      _ = ∫⁻ θ_d, {θ_d' | B_m θ_d'}.indicator (fun _ => (1 : ℝ≥0∞)) θ_d ∂dynHyperMeasure := by
          rw [← hmp_e.map_eq, lintegral_map hm_ind e.measurable]
          refine lintegral_congr fun θ_d => by rw [e.symm_apply_apply]
      _ = dynHyperMeasure {θ_d | B_m θ_d} := lintegral_indicator_one hBm_meas
  have hm_rhs_uv : Measurable fun uv : ((c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
      × ((c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val) =>
      {θ_d' | B_m θ_d'}.indicator
        (fun θ_d' => ENNReal.ofReal C_cl
          * ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d' (regimeIdx (sw θ_d') lamSw t))))
        (e.symm uv) := hm_rhs.comp e.symm.measurable
  calc ∫⁻ θ_d, dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ A} ∂dynHyperMeasure
      ≤ ∫⁻ θ_d, {θ_d' | B_m θ_d'}.indicator
            (fun θ_d' => ENNReal.ofReal C_cl
              * ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d' (regimeIdx (sw θ_d') lamSw t))))
            θ_d ∂dynHyperMeasure := lintegral_mono hfiber_ω
    _ = ∫⁻ uv, {θ_d' | B_m θ_d'}.indicator
            (fun θ_d' => ENNReal.ofReal C_cl
              * ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d' (regimeIdx (sw θ_d') lamSw t))))
            (e.symm uv) ∂(μ₁.prod μ₂) := by
          rw [← hmp_e.map_eq, lintegral_map hm_rhs_uv e.measurable]
          refine lintegral_congr fun θ_d => by rw [e.symm_apply_apply]
    _ = ∫⁻ v, (∫⁻ u, {θ_d' | B_m θ_d'}.indicator
            (fun θ_d' => ENNReal.ofReal C_cl
              * ENNReal.ofReal (c_ld * Real.exp (σ_ld * Z_ld θ_d' (regimeIdx (sw θ_d') lamSw t))))
            (e.symm (u, v)) ∂μ₁) ∂μ₂ :=
          lintegral_prod_symm _ hm_rhs_uv.aemeasurable
    _ = ∫⁻ v, (ENNReal.ofReal C_cl * ENNReal.ofReal (c_ld * Real.exp (σ_ld ^ 2 / 2)))
            * {θ_d | B_m θ_d}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u₀, v)) ∂μ₂ := by
          refine lintegral_congr fun v => ?_
          by_cases hBv : B_m (e.symm (u₀, v))
          · rw [Set.indicator_of_mem hBv, mul_one]
            have heq_u : ∀ u, {θ_d' | B_m θ_d'}.indicator
                (fun θ_d' => ENNReal.ofReal C_cl
                  * ENNReal.ofReal (c_ld * Real.exp
                    (σ_ld * Z_ld θ_d' (regimeIdx (sw θ_d') lamSw t)))) (e.symm (u, v))
                = ENNReal.ofReal C_cl * ENNReal.ofReal (c_ld * Real.exp
                    (σ_ld * Z_ld (e.symm (u, v)) (regimeIdx (sw (e.symm (u₀, v))) lamSw t))) := by
              intro u
              rw [Set.indicator_of_mem ((hBm_no_ld u v u₀).mpr hBv), hsw_no_ld u v u₀]
            simp_rw [heq_u]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hld_u _ v]
          · rw [Set.indicator_of_notMem hBv, mul_zero]
            have hzero_u : ∀ u, {θ_d' | B_m θ_d'}.indicator
                (fun θ_d' => ENNReal.ofReal C_cl
                  * ENNReal.ofReal (c_ld * Real.exp
                    (σ_ld * Z_ld θ_d' (regimeIdx (sw θ_d') lamSw t)))) (e.symm (u, v)) = 0 :=
              fun u => Set.indicator_of_notMem (fun h => hBv ((hBm_no_ld u v u₀).mp h)) _
            simp_rw [hzero_u, lintegral_zero]
    _ = (ENNReal.ofReal C_cl * ENNReal.ofReal (c_ld * Real.exp (σ_ld ^ 2 / 2)))
          * dynHyperMeasure {θ_d | B_m θ_d} := by
          rw [lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), hBm_pull]
    _ ≤ (ENNReal.ofReal C_cl * ENNReal.ofReal (c_ld * Real.exp (σ_ld ^ 2 / 2)))
          * ENNReal.ofReal p_band := mul_le_mul_right hBm_prob _
    _ = ENNReal.ofReal ((c_ld * Real.exp (σ_ld ^ 2 / 2)) * p_band * C_cl) := by
          rw [← ENNReal.ofReal_mul hCcl_nn, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

end GenericSingleRegimeWindow

/-! ## Section 3: Four-band Cox backlog & time-rescaled increment tail bounds -/

section GenericFourBandCox

private theorem dynHyperMeasure_nonempty : Nonempty (DynHyperSpace H R) := by
  have h1 : (dynHyperMeasure (H := H) (R := R)) Set.univ = 1 := measure_univ
  by_contra h
  rw [not_nonempty_iff] at h
  have : (Set.univ : Set (DynHyperSpace H R)) = ∅ := Set.eq_empty_of_isEmpty _
  simp [this] at h1

/-- Gaussian tail at the random active regime index `regimeIdx (sw θ_d) lamSw t`, when the
Gaussian family `Z · m ~ N(0, 1)` depends only on coordinates in `P_Z` and `sw` depends only on
coordinates outside `P_Z`. -/
theorem dynHyperMeasure_coord_at_regime_Ioi_le
    {sw : DynHyperSpace H R → Time → ℝ} {lamSw : ℝ} {t : Time}
    (hreg_meas : Measurable fun θ_d : DynHyperSpace H R => regimeIdx (sw θ_d) lamSw t)
    {Z : DynHyperSpace H R → ℤ → ℝ}
    (P_Z : DynHyperCoord H R → Prop) [DecidablePred P_Z]
    (hsw_no_Z : ∀ (u : (c : {c : DynHyperCoord H R // P_Z c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_Z c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_Z c}) → c.1.1.Val),
      sw ((splitPiEquiv P_Z (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_Z (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hZ_only_Z : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_Z c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_Z c}) → c.1.1.Val),
      Z ((splitPiEquiv P_Z (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z ((splitPiEquiv P_Z (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZ_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    {z : ℝ} (hz : 0 ≤ z) :
    dynHyperMeasure {θ_d : DynHyperSpace H R | z < Z θ_d (regimeIdx (sw θ_d) lamSw t)}
      ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := by
  let S : Set (DynHyperSpace H R) := {θ_d | z < Z θ_d (regimeIdx (sw θ_d) lamSw t)}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋃ m : ℤ,
        ({θ_d | regimeIdx (sw θ_d) lamSw t = m} ∩ {θ_d | z < Z θ_d m}) := by
      ext θ_d; simp [S]
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      ((measurableSet_singleton m).preimage hreg_meas).inter
        (measurableSet_Ioi.preimage (hZ_law m).measurable)
  set e := splitPiEquiv P_Z (fun c : DynHyperCoord H R => c.1.Val)
  set μ₁ : Measure ((c : {c : DynHyperCoord H R // P_Z c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  set μ₂ : Measure ((c : {c : DynHyperCoord H R // ¬ P_Z c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  have : IsProbabilityMeasure μ₁ := inferInstance
  have : IsProbabilityMeasure μ₂ := inferInstance
  have hmp_e : MeasurePreserving e dynHyperMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P_Z (fun c : DynHyperCoord H R => hyperCoordLaw c.1)
  have u₀ : (c : {c : DynHyperCoord H R // P_Z c}) → c.1.1.Val :=
    (e (Classical.choice (dynHyperMeasure_nonempty (H := H) (R := R)))).1
  have hslice : ∀ (m : ℤ) (v : (c : {c : DynHyperCoord H R // ¬ P_Z c}) → c.1.1.Val),
      ∫⁻ u, {θ_d | z < Z θ_d m}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v)) ∂μ₁
        = gaussianReal 0 1 (Set.Ioi z) := fun m v => by
    have hm_set : MeasurableSet {θ_d : DynHyperSpace H R | z < Z θ_d m} :=
      measurableSet_Ioi.preimage (hZ_law m).measurable
    have hm_uv : Measurable fun uv =>
        {θ_d | z < Z θ_d m}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm uv) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hm_set).comp e.symm.measurable
    have hcv : ∀ v',
        ∫⁻ u, {θ_d | z < Z θ_d m}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v')) ∂μ₁
          = ∫⁻ u, {θ_d | z < Z θ_d m}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v)) ∂μ₁ :=
      fun v' => lintegral_congr fun u => by simp only [Set.indicator, Set.mem_ofPred_eq,
        hZ_only_Z m u v' v]
    calc ∫⁻ u, {θ_d | z < Z θ_d m}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v)) ∂μ₁
        = ∫⁻ v', ∫⁻ u, {θ_d | z < Z θ_d m}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v'))
            ∂μ₁ ∂μ₂ := by
          simp_rw [hcv]; rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ uv, {θ_d | z < Z θ_d m}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm uv) ∂(μ₁.prod μ₂) :=
          (lintegral_prod_symm _ hm_uv.aemeasurable).symm
      _ = ∫⁻ θ_d, {θ_d' | z < Z θ_d' m}.indicator (fun _ => (1 : ℝ≥0∞)) θ_d ∂dynHyperMeasure := by
          rw [← hmp_e.map_eq, lintegral_map hm_uv e.measurable]
          exact lintegral_congr fun θ_d => by rw [e.symm_apply_apply]
      _ = dynHyperMeasure {θ_d | z < Z θ_d m} := lintegral_indicator_one hm_set
      _ = gaussianReal 0 1 (Set.Ioi z) := by
          exact (hZ_law m).measure_preimage measurableSet_Ioi.nullMeasurableSet
  have hm_S_uv : Measurable fun uv => S.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm uv) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS_meas).comp e.symm.measurable
  calc dynHyperMeasure S
      = ∫⁻ θ_d, S.indicator (fun _ => (1 : ℝ≥0∞)) θ_d ∂dynHyperMeasure :=
          (lintegral_indicator_one hS_meas).symm
    _ = ∫⁻ uv, S.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm uv) ∂(μ₁.prod μ₂) := by
          rw [← hmp_e.map_eq, lintegral_map hm_S_uv e.measurable]
          exact lintegral_congr fun θ_d => by rw [e.symm_apply_apply]
    _ = ∫⁻ v, (∫⁻ u, S.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v)) ∂μ₁) ∂μ₂ :=
          lintegral_prod_symm _ hm_S_uv.aemeasurable
    _ = ∫⁻ _v, gaussianReal 0 1 (Set.Ioi z) ∂μ₂ := by
          refine lintegral_congr fun v => ?_
          have hrew : ∀ u, S.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v))
              = {θ_d | z < Z θ_d (regimeIdx (sw (e.symm (u₀, v))) lamSw t)}.indicator
                  (fun _ => (1 : ℝ≥0∞)) (e.symm (u, v)) := fun u => by
            simp only [Set.indicator, S, Set.mem_ofPred_eq, hsw_no_Z u v u₀]
          simp_rw [hrew]
          exact hslice _ v
    _ = gaussianReal 0 1 (Set.Ioi z) := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := gaussianReal_Ioi_le_exp hz

/-- Symmetric lower Gaussian tail at the random active regime index. -/
theorem dynHyperMeasure_coord_at_regime_Iio_neg_le
    {sw : DynHyperSpace H R → Time → ℝ} {lamSw : ℝ} {t : Time}
    (hreg_meas : Measurable fun θ_d : DynHyperSpace H R => regimeIdx (sw θ_d) lamSw t)
    {Z : DynHyperSpace H R → ℤ → ℝ}
    (P_Z : DynHyperCoord H R → Prop) [DecidablePred P_Z]
    (hsw_no_Z : ∀ (u : (c : {c : DynHyperCoord H R // P_Z c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_Z c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_Z c}) → c.1.1.Val),
      sw ((splitPiEquiv P_Z (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_Z (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hZ_only_Z : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_Z c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_Z c}) → c.1.1.Val),
      Z ((splitPiEquiv P_Z (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z ((splitPiEquiv P_Z (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZ_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    {z : ℝ} (hz : 0 ≤ z) :
    dynHyperMeasure {θ_d : DynHyperSpace H R | Z θ_d (regimeIdx (sw θ_d) lamSw t) < -z}
      ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := by
  have hneg_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => -Z θ_d m)
        dynHyperMeasure (gaussianReal 0 1) := fun m => by
    refine ⟨(hZ_law m).measurable.neg, ?_⟩
    have hcomp : (fun θ_d : DynHyperSpace H R => -Z θ_d m)
        = (fun x : ℝ => -x) ∘ (fun θ_d => Z θ_d m) := rfl
    rw [hcomp, ← Measure.map_map measurable_neg (hZ_law m).measurable, (hZ_law m).map_eq]
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
  have hset : {θ_d : DynHyperSpace H R | Z θ_d (regimeIdx (sw θ_d) lamSw t) < -z}
      = {θ_d : DynHyperSpace H R | z < -Z θ_d (regimeIdx (sw θ_d) lamSw t)} := by
    ext θ_d; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact dynHyperMeasure_coord_at_regime_Ioi_le hreg_meas P_Z hsw_no_Z
    (fun m u v v' => congrArg Neg.neg (hZ_only_Z m u v v')) hneg_law hz

/-- Time-scaling identity for `switchedCoxRaw`: for `scale > 0`, evaluating `switchedCoxRaw` at
`scale * v` equals a `switchedCoxRaw` with switch rate `scale * lamSw` and rates
`u ↦ scale * rate m (scale * u)`. -/
private theorem switchedCoxRaw_comp_mul_left
    {sw : Time → ℝ} {lamSw : ℝ} {rate₁ rate₂ : ℤ → Time → ℝ}
    {mean₁ mean₂ : ℤ → ℝ} {path₁ path₂ : ℤ → Time → ℝ}
    {scale : ℝ} (hscale : 0 < scale) (v : Time) :
    switchedCoxRaw sw (scale * lamSw)
        (fun m u => scale * rate₁ m (scale * u)) (fun m u => scale * rate₂ m (scale * u))
        mean₁ mean₂ path₁ path₂ v
      = switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ (scale * v) := by
  have hreg : ∀ u : Time, regimeIdx sw (scale * lamSw) u = regimeIdx sw lamSw (scale * u) :=
    fun u => by unfold regimeIdx; congr 1; congr 1; ring
  have hci : ∀ (rate : ℤ → Time → ℝ) (m : ℤ),
      regimeCumIntensity sw (scale * lamSw) (fun m' u => scale * rate m' (scale * u)) m v
        = regimeCumIntensity sw lamSw rate m (scale * v) := fun rate m => by
    unfold regimeCumIntensity
    have hrew : (fun u : Time =>
          if regimeIdx sw (scale * lamSw) u = m then scale * rate m (scale * u) else 0)
        = fun u => scale * (if regimeIdx sw lamSw (scale * u) = m then rate m (scale * u)
            else 0) := by
      funext u; rw [hreg u]; split_ifs <;> ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ => if regimeIdx sw lamSw y = m then rate m y else 0)
      (a := (0 : ℝ)) (b := v) hscale.ne'
    rw [hcomp, mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul]
  unfold switchedCoxRaw
  rw [hreg v]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hci rate₁ m, hci rate₂ m]

/-- **Universal 4-band Cox backlog + increment tail on `condMeasure`:**
for any `scale ≥ 1`, `W ≥ 0`, `t₀ : Time`, `T₁ > 0`, `A > W / scale`, and band cutoffs
`0 ≤ z₁ ≤ z₂ ≤ z₃ ≤ z₄` with `scale * c_ld * exp (σ_ld * z_ld) ≤ 1 / 64` and
`8 / 7 * M₄ ≤ A - W / scale` (where `M_k := c_m * exp (σ_m * z_k)`), bounds
`condMeasure {q | Tame (raw q.1 q.2) ∧ A < backlog (raw q.1 q.2) t₀ + (raw (t₀ + W) - raw t₀)}`
using Section 1's zero-past-hypothesis dyadic cutoff at `t₀` and Section 2's single-regime
linear-load Cramér–Lundberg bound on the time-rescaled process `v ↦ raw (scale * v)`. -/
theorem condMeasure_cox_backlog_add_inc_gt_4band_le
    {swCells : DynHyperSpace H R → Cells}
    (hsw_law : MeasurePreserving swCells dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {sw : DynHyperSpace H R → Time → ℝ}
    (hsw_eq : ∀ θ_d, sw θ_d = pausedPath (swCells θ_d))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : DynHyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ : DynHyperSpace H R → ℤ → ℝ}
    {M₁ M₂ : DynHyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ_d m, Continuous (rate₁ θ_d m)) (hcont₂ : ∀ θ_d m, Continuous (rate₂ θ_d m))
    (hnn₁ : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u) (hnn₂ : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u)
    (hbdd₁ : ∀ θ_d m u, rate₁ θ_d m u ≤ M₁ θ_d m) (hbdd₂ : ∀ θ_d m u, rate₂ θ_d m u ≤ M₂ θ_d m)
    (hm₁ : ∀ θ_d m, 0 ≤ mean₁ θ_d m) (hm₂ : ∀ θ_d m, 0 ≤ mean₂ θ_d m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {ρ_unif M_bar : ℝ} (hρ0 : 0 ≤ ρ_unif) (hρ4 : ρ_unif ≤ 1 / 4) (hMbar : 0 ≤ M_bar)
    (hload_unif : ∀ θ_d m u, mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_unif)
    {Z_ld Z_m1 Z_m2 : DynHyperSpace H R → ℤ → ℝ}
    {c_ld σ_ld c_m σ_m : ℝ} (hcld : 0 < c_ld) (hσld : 0 ≤ σ_ld) (hcm : 0 < c_m) (hσm : 0 < σ_m)
    (hload_bound : ∀ θ_d m u,
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u
        ≤ c_ld * Real.exp (σ_ld * Z_ld θ_d m))
    (hmean_bound : ∀ θ_d m,
      mean₁ θ_d m ≤ c_m * Real.exp (σ_m * Z_m1 θ_d m)
        ∧ mean₂ θ_d m ≤ c_m * Real.exp (σ_m * Z_m2 θ_d m))
    (P_m : DynHyperCoord H R → Prop) [DecidablePred P_m]
    (hsw_no_m : ∀ (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val),
      sw ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hmean_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
      mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
          + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m
          + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZm1_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
      Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZm2_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
      Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hmean_meas : ∀ m : ℤ, Measurable fun θ_d : DynHyperSpace H R =>
      ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m))
    (hmean_int : ∀ m : ℤ,
      ∫⁻ θ_d : DynHyperSpace H R, ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m) ∂dynHyperMeasure
        ≤ ENNReal.ofReal M_bar)
    (hZm1_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_m1 θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    (hZm2_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_m2 θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    (P_ld : DynHyperCoord H R → Prop) [DecidablePred P_ld]
    (hsw_no_ld : ∀ (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
      sw ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hZm1_no_ld : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
      Z_m1 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m1 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)) m)
    (hZm2_no_ld : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
      Z_m2 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m2 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)) m)
    (hld_only_ld : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val),
      Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hld_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_ld θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    (hraw_meas : ∀ s t : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) t
        - switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s)
    {t₀ W T₁ A scale z_ld z₁ z₂ z₃ z₄ : ℝ}
    (hW : 0 ≤ W) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale)
    (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂) (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : (scale * c_ld) * Real.exp (σ_ld * z_ld) ≤ 1 / 64)
    (haM4 : 8 / 7 * (c_m * Real.exp (σ_m * z₄)) ≤ A - W / scale) :
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let M₁_b := c_m * Real.exp (σ_m * z₁)
    let M₂_b := c_m * Real.exp (σ_m * z₂)
    let M₃_b := c_m * Real.exp (σ_m * z₃)
    let M₄_b := c_m * Real.exp (σ_m * z₄)
    let a' := A - W / scale
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2)
          ∧ A < backlog (raw q.1 q.2) t₀ + (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀)}
      ≤ ENNReal.ofReal (
          32 * ρ_unif * M_bar / T₁
          + lamSw * (T₁ + W + scale * M₄_b)
          + Real.exp (-(z_ld ^ 2 / 2))
          + 2 * Real.exp (-(z₄ ^ 2 / 2))
          + (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * 75 * (
              Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
              + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
              + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
              + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b))) := by
  intro raw M₁_b M₂_b M₃_b M₄_b a'
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hsw0 : ∀ θ_d, sw θ_d 0 = 0 := fun θ_d => by rw [hsw_eq]; exact pausedPath_zero _
  have hswm : ∀ θ_d, Monotone (sw θ_d) := fun θ_d => by rw [hsw_eq]; exact pausedPath_monotone _
  have hM1_pos : 0 < M₁_b := mul_pos hcm (Real.exp_pos _)
  have hM2_pos : 0 < M₂_b := mul_pos hcm (Real.exp_pos _)
  have hM3_pos : 0 < M₃_b := mul_pos hcm (Real.exp_pos _)
  have hM4_pos : 0 < M₄_b := mul_pos hcm (Real.exp_pos _)
  have hM12 : M₁_b ≤ M₂_b := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz12 hσm.le)) hcm.le
  have hM23 : M₂_b ≤ M₃_b := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz23 hσm.le)) hcm.le
  have hM34 : M₃_b ≤ M₄_b := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz34 hσm.le)) hcm.le
  have hA_pos : 0 < A := by
    have ha'_pos : 0 < a' := lt_of_lt_of_le (by positivity) haM4
    have : 0 ≤ W / scale := div_nonneg hW hscale_pos.le
    dsimp only [a'] at ha'_pos; linarith
  have hraw_mono : ∀ θ_d ω, Monotone (raw θ_d ω) := fun θ_d ω =>
    switchedCoxRaw_monotone (hsw0 θ_d) (hswm θ_d) hlam (hcont₁ θ_d) (hcont₂ θ_d)
      (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d) (hm₁ θ_d) (hm₂ θ_d)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  -- Scaled process `rawS θ_d ω v = raw θ_d ω (scale * v)`.
  let lamS : ℝ := scale * lamSw
  let r₁S : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u => scale * rate₁ θ_d m (scale * u)
  let r₂S : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u => scale * rate₂ θ_d m (scale * u)
  let rawS : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
    switchedCoxRaw (sw θ_d) lamS (r₁S θ_d) (r₂S θ_d) (mean₁ θ_d) (mean₂ θ_d)
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hrawS_eq : ∀ θ_d ω v, rawS θ_d ω v = raw θ_d ω (scale * v) := fun θ_d ω v =>
    switchedCoxRaw_comp_mul_left hscale_pos v
  set t' : Time := (t₀ + W) / scale
  set T₁' : ℝ := (T₁ + W) / scale
  have hT₁'_nn : 0 ≤ T₁' := div_nonneg (by linarith) hscale_pos.le
  have hreg_eq : ∀ θ_d u, regimeIdx (sw θ_d) lamS u = regimeIdx (sw θ_d) lamSw (scale * u) :=
    fun θ_d u => by unfold regimeIdx; dsimp only [lamS]; congr 1; congr 1; ring
  have hreg_meas_u : ∀ u : Time, Measurable fun θ_d : DynHyperSpace H R =>
      regimeIdx (sw θ_d) lamSw u := fun u => by
    have heq : (fun θ_d : DynHyperSpace H R => regimeIdx (sw θ_d) lamSw u)
        = fun θ_d => ⌊pausedPath (swCells θ_d) (lamSw * u)⌋ := funext fun θ_d => by
      unfold regimeIdx; rw [hsw_eq]
    rw [heq]
    exact Int.measurable_floor.comp ((measurable_pausedPath _).comp hsw_law.measurable)
  have hregS_meas : Measurable fun θ_d : DynHyperSpace H R => regimeIdx (sw θ_d) lamS t' := by
    have heq : (fun θ_d : DynHyperSpace H R => regimeIdx (sw θ_d) lamS t')
        = fun θ_d => regimeIdx (sw θ_d) lamSw (scale * t') := funext fun θ_d => hreg_eq θ_d t'
    rw [heq]; exact hreg_meas_u _
  have hscale_t' : scale * t' = t₀ + W := mul_div_cancel₀ _ hscale_pos.ne'
  have hreg_t'_eq : ∀ θ_d, regimeIdx (sw θ_d) lamS t' = regimeIdx (sw θ_d) lamSw (t₀ + W) :=
    fun θ_d => by rw [hreg_eq, hscale_t']
  -- Define the 7 covering events on `DynHyperSpace H R × DynSpace H R`.
  let E_past : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | ∃ s : Time, s ≤ t₀ - T₁ ∧ 0 < raw q.1 q.2 t₀ - raw q.1 q.2 s - (t₀ - s)}
  let E_sw : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | regimeIdx (sw q.1) lamSw (t₀ - T₁ - scale * M₄_b) ≠ regimeIdx (sw q.1) lamSw (t₀ + W)}
  let E_ld : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | z_ld < Z_ld q.1 (regimeIdx (sw q.1) lamSw (t₀ + W))}
  let E_m4 : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | z₄ < Z_m1 q.1 (regimeIdx (sw q.1) lamSw (t₀ + W))
        ∨ z₄ < Z_m2 q.1 (regimeIdx (sw q.1) lamSw (t₀ + W))}
  let B₁ : DynHyperSpace H R → Prop := fun θ_d =>
    let m₀ := regimeIdx (sw θ_d) lamSw (t₀ + W)
    regimeIdx (sw θ_d) lamSw (t₀ - T₁ - scale * M₄_b) = m₀
      ∧ Z_m1 θ_d m₀ ≤ z₁ ∧ Z_m2 θ_d m₀ ≤ z₁
  let B₂ : DynHyperSpace H R → Prop := fun θ_d =>
    let m₀ := regimeIdx (sw θ_d) lamSw (t₀ + W)
    regimeIdx (sw θ_d) lamSw (t₀ - T₁ - scale * M₄_b) = m₀
      ∧ (z₁ < Z_m1 θ_d m₀ ∨ z₁ < Z_m2 θ_d m₀) ∧ Z_m1 θ_d m₀ ≤ z₂ ∧ Z_m2 θ_d m₀ ≤ z₂
  let B₃ : DynHyperSpace H R → Prop := fun θ_d =>
    let m₀ := regimeIdx (sw θ_d) lamSw (t₀ + W)
    regimeIdx (sw θ_d) lamSw (t₀ - T₁ - scale * M₄_b) = m₀
      ∧ (z₂ < Z_m1 θ_d m₀ ∨ z₂ < Z_m2 θ_d m₀) ∧ Z_m1 θ_d m₀ ≤ z₃ ∧ Z_m2 θ_d m₀ ≤ z₃
  let B₄ : DynHyperSpace H R → Prop := fun θ_d =>
    let m₀ := regimeIdx (sw θ_d) lamSw (t₀ + W)
    regimeIdx (sw θ_d) lamSw (t₀ - T₁ - scale * M₄_b) = m₀
      ∧ (z₃ < Z_m1 θ_d m₀ ∨ z₃ < Z_m2 θ_d m₀) ∧ Z_m1 θ_d m₀ ≤ z₄ ∧ Z_m2 θ_d m₀ ≤ z₄
  let winEv : (DynHyperSpace H R → Prop) → Set (DynHyperSpace H R × DynSpace H R) := fun B =>
    {q | B q.1 ∧ Z_ld q.1 (regimeIdx (sw q.1) lamS t') ≤ z_ld
      ∧ ∃ v ∈ Set.Icc (t' - T₁') t', a' < rawS q.1 q.2 t' - rawS q.1 q.2 v - (t' - v)}
  -- Deterministic covering of the target event by the 8 sets.
  have hcover : {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2)
          ∧ A < backlog (raw q.1 q.2) t₀ + (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀)}
      ⊆ E_past ∪ E_sw ∪ E_ld ∪ E_m4 ∪ winEv B₁ ∪ winEv B₂ ∪ winEv B₃ ∪ winEv B₄ := by
    intro q ⟨htame, hgt⟩
    have hbl_lub := isBacklog_backlog htame (hraw_mono q.1 q.2) t₀
    have hnot_ub : ¬ (A - (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀)
        ∈ upperBounds {x | ∃ s ≤ t₀, x = raw q.1 q.2 t₀ - raw q.1 q.2 s - (t₀ - s)}) := by
      intro hub
      have := hbl_lub.2 hub
      linarith
    simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnot_ub
    obtain ⟨_, ⟨s, hst₀, rfl⟩, hlt_s⟩ := hnot_ub
    by_cases hpast : s ≤ t₀ - T₁ ∧ 0 < raw q.1 q.2 t₀ - raw q.1 q.2 s - (t₀ - s)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨s, hpast⟩))))))
    · have hex_v : ∃ v ∈ Set.Icc (t' - T₁') t',
          a' < rawS q.1 q.2 t' - rawS q.1 q.2 v - (t' - v) := by
        by_cases hs_old : s ≤ t₀ - T₁
        · have hle0 : raw q.1 q.2 t₀ - raw q.1 q.2 s - (t₀ - s) ≤ 0 :=
            not_lt.mp fun hpos => hpast ⟨hs_old, hpos⟩
          refine ⟨t₀ / scale, ⟨?_, ?_⟩, ?_⟩
          · rw [show t' - T₁' = (t₀ - T₁) / scale by dsimp only [t', T₁']; ring]
            exact div_le_div_of_nonneg_right (by linarith) hscale_pos.le
          · exact div_le_div_of_nonneg_right (by linarith) hscale_pos.le
          · rw [hrawS_eq, hrawS_eq, hscale_t', mul_div_cancel₀ _ hscale_pos.ne']
            have hdiff : t' - t₀ / scale = W / scale := by dsimp only [t']; ring
            rw [hdiff]; dsimp only [a']; linarith
        · have hs_ge : t₀ - T₁ ≤ s := le_of_not_ge hs_old
          refine ⟨s / scale, ⟨?_, ?_⟩, ?_⟩
          · rw [show t' - T₁' = (t₀ - T₁) / scale by dsimp only [t', T₁']; ring]
            exact div_le_div_of_nonneg_right hs_ge hscale_pos.le
          · exact div_le_div_of_nonneg_right (by linarith) hscale_pos.le
          · rw [hrawS_eq, hrawS_eq, hscale_t', mul_div_cancel₀ _ hscale_pos.ne']
            have hts : t' - s / scale = (t₀ - s) / scale + W / scale := by
              dsimp only [t']; ring
            have hdiv_le : (t₀ - s) / scale ≤ t₀ - s :=
              div_le_self (sub_nonneg.mpr hst₀) hscale
            rw [hts]; dsimp only [a']; linarith
      set m₀ := regimeIdx (sw q.1) lamSw (t₀ + W)
      by_cases hsw_bad : regimeIdx (sw q.1) lamSw (t₀ - T₁ - scale * M₄_b) ≠ m₀
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hsw_bad))))))
      · push Not at hsw_bad
        by_cases hld_bad : z_ld < Z_ld q.1 m₀
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hld_bad)))))
        · push Not at hld_bad
          have hld_ok : Z_ld q.1 (regimeIdx (sw q.1) lamS t') ≤ z_ld := by
            rw [hreg_t'_eq]; exact hld_bad
          by_cases hm4 : z₄ < Z_m1 q.1 m₀ ∨ z₄ < Z_m2 q.1 m₀
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm4))))
          · push Not at hm4
            by_cases hm3 : z₃ < Z_m1 q.1 m₀ ∨ z₃ < Z_m2 q.1 m₀
            · exact Or.inr ⟨⟨hsw_bad, hm3, hm4.1, hm4.2⟩, hld_ok, hex_v⟩
            · push Not at hm3
              by_cases hm2 : z₂ < Z_m1 q.1 m₀ ∨ z₂ < Z_m2 q.1 m₀
              · exact Or.inl (Or.inr ⟨⟨hsw_bad, hm2, hm3.1, hm3.2⟩, hld_ok, hex_v⟩)
              · push Not at hm2
                by_cases hm1' : z₁ < Z_m1 q.1 m₀ ∨ z₁ < Z_m2 q.1 m₀
                · exact Or.inl (Or.inl (Or.inr ⟨⟨hsw_bad, hm1', hm2.1, hm2.2⟩, hld_ok, hex_v⟩))
                · push Not at hm1'
                  exact Or.inl (Or.inl (Or.inl (Or.inr
                    ⟨⟨hsw_bad, hm1'.1, hm1'.2⟩, hld_ok, hex_v⟩)))
  -- Bound each of the 8 terms cleanly.
  have hP_past : condMeasure E_past ≤ ENNReal.ofReal (32 * ρ_unif * M_bar / T₁) :=
    condMeasure_cox_past_sup_pos_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      hind hlaw₁ hlaw₂ hρ0 hρ4 hMbar hload_unif P_m hsw_no_m hmean_only_m hmean_meas hmean_int
      hraw_meas hT₁
  have hP_sw : condMeasure E_sw ≤ ENNReal.ofReal (lamSw * (T₁ + W + scale * M₄_b)) := by
    have hsub_sw : E_sw ⊆ ({θ_d : DynHyperSpace H R |
          pausedPath (swCells θ_d) (lamSw * (t₀ + W))
            - pausedPath (swCells θ_d) (lamSw * (t₀ - T₁ - scale * M₄_b)) ≠ 0}) ×ˢ Set.univ := by
      intro ⟨θ_d, ω⟩ hne
      refine ⟨?_, Set.mem_univ _⟩
      intro hz
      apply hne
      unfold regimeIdx
      rw [hsw_eq]
      have : pausedPath (swCells θ_d) (lamSw * (t₀ + W))
          = pausedPath (swCells θ_d) (lamSw * (t₀ - T₁ - scale * M₄_b)) := sub_eq_zero.mp hz
      rw [this]
    refine (measure_mono hsub_sw).trans ?_
    unfold condMeasure
    rw [Measure.prod_prod, measure_univ, mul_one]
    have hab : lamSw * (t₀ - T₁ - scale * M₄_b) ≤ lamSw * (t₀ + W) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hlam
    refine (swCells_ne_zero_le hsw_law hab).trans_eq ?_
    congr 1; ring
  have hP_ld : condMeasure E_ld ≤ ENNReal.ofReal (Real.exp (-(z_ld ^ 2 / 2))) := by
    have hprod : E_ld = {θ_d : DynHyperSpace H R |
        z_ld < Z_ld θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))} ×ˢ Set.univ := by
      ext ⟨θ_d, ω⟩; simp [E_ld]
    rw [hprod]; unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact dynHyperMeasure_coord_at_regime_Ioi_le (hreg_meas_u (t₀ + W)) P_ld hsw_no_ld hld_only_ld
      hld_law hzld
  have hP_m_gt : ∀ {z : ℝ}, 0 ≤ z →
      dynHyperMeasure {θ_d : DynHyperSpace H R |
          z < Z_m1 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))
            ∨ z < Z_m2 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))}
        ≤ ENNReal.ofReal (2 * Real.exp (-(z ^ 2 / 2))) := fun {z} hz => by
    have hun : {θ_d : DynHyperSpace H R |
          z < Z_m1 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))
            ∨ z < Z_m2 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))}
        = {θ_d | z < Z_m1 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))}
          ∪ {θ_d | z < Z_m2 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))} := rfl
    rw [hun]
    refine (measure_union_le _ _).trans ?_
    have h1 := dynHyperMeasure_coord_at_regime_Ioi_le (hreg_meas_u (t₀ + W)) P_m hsw_no_m
      hZm1_only_m hZm1_law hz
    have h2 := dynHyperMeasure_coord_at_regime_Ioi_le (hreg_meas_u (t₀ + W)) P_m hsw_no_m
      hZm2_only_m hZm2_law hz
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
  have hP_m4 : condMeasure E_m4 ≤ ENNReal.ofReal (2 * Real.exp (-(z₄ ^ 2 / 2))) := by
    have hprod : E_m4 = {θ_d : DynHyperSpace H R |
        z₄ < Z_m1 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))
          ∨ z₄ < Z_m2 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))} ×ˢ Set.univ := by
      ext ⟨θ_d, ω⟩; simp [E_m4]
    rw [hprod]; unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact hP_m_gt (by linarith)
  -- Helper applying Section 2's `condMeasure_cox_singleRegime_band_le` to any band `B`.
  have hband : ∀ {B : DynHyperSpace H R → Prop} {z_hi p_b : ℝ},
      z_hi ≤ z₄ →
      MeasurableSet {θ_d | B θ_d} →
      (∀ (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
          (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
          (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
        B ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
          ↔ B ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v))) →
      dynHyperMeasure {θ_d | B θ_d} ≤ ENNReal.ofReal p_b →
      (∀ θ_d, B θ_d →
        let m₀ := regimeIdx (sw θ_d) lamSw (t₀ + W)
        regimeIdx (sw θ_d) lamSw (t₀ - T₁ - scale * M₄_b) = m₀
          ∧ Z_m1 θ_d m₀ ≤ z_hi ∧ Z_m2 θ_d m₀ ≤ z_hi) →
      condMeasure (winEv B)
        ≤ ENNReal.ofReal ((scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * p_b
            * (75 * Real.exp (-(7 / 8 : ℝ) * a' / (c_m * Real.exp (σ_m * z_hi))))) := by
    intro B z_hi p_b hzhi4 hBm hB_nold hBprob hBspec
    have hMhi_le : c_m * Real.exp (σ_m * z_hi) ≤ M₄_b :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzhi4 hσm.le))
        hcm.le
    have haMhi : 8 / 7 * (c_m * Real.exp (σ_m * z_hi)) ≤ a' := by linarith
    have hrawS_m : ∀ s t : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        rawS q.1 q.2 t - rawS q.1 q.2 s := fun s t => by
      have heq : (fun q : DynHyperSpace H R × DynSpace H R => rawS q.1 q.2 t - rawS q.1 q.2 s)
          = fun q => raw q.1 q.2 (scale * t) - raw q.1 q.2 (scale * s) :=
        funext fun q => by rw [hrawS_eq, hrawS_eq]
      rw [heq]; exact hraw_meas (scale * s) (scale * t)
    exact condMeasure_cox_singleRegime_band_le hsw0 hswm (mul_nonneg hscale_pos.le hlam)
      (M₁ := fun θ_d m => scale * M₁ θ_d m) (M₂ := fun θ_d m => scale * M₂ θ_d m)
      (fun θ_d m => continuous_const.mul ((hcont₁ θ_d m).comp (continuous_const.mul continuous_id)))
      (fun θ_d m => continuous_const.mul ((hcont₂ θ_d m).comp (continuous_const.mul continuous_id)))
      (fun θ_d m u => mul_nonneg hscale_pos.le (hnn₁ θ_d m _))
      (fun θ_d m u => mul_nonneg hscale_pos.le (hnn₂ θ_d m _))
      (fun θ_d m u => mul_le_mul_of_nonneg_left (hbdd₁ θ_d m _) hscale_pos.le)
      (fun θ_d m u => mul_le_mul_of_nonneg_left (hbdd₂ θ_d m _) hscale_pos.le)
      hm₁ hm₂ hind hlaw₁ hlaw₂ (mul_pos hscale_pos hcld) hσld hcm hσm
      (fun θ_d m u => by
        have h1 := hload_bound θ_d m (scale * u)
        calc mean₁ θ_d m * (scale * rate₁ θ_d m (scale * u))
              + mean₂ θ_d m * (scale * rate₂ θ_d m (scale * u))
            = scale * (mean₁ θ_d m * rate₁ θ_d m (scale * u)
                + mean₂ θ_d m * rate₂ θ_d m (scale * u)) := by ring
          _ ≤ scale * (c_ld * Real.exp (σ_ld * Z_ld θ_d m)) :=
                mul_le_mul_of_nonneg_left h1 hscale_pos.le
          _ = (scale * c_ld) * Real.exp (σ_ld * Z_ld θ_d m) := by ring)
      hmean_bound P_ld hsw_no_ld hld_only_ld hld_law hT₁'_nn hregS_meas hrawS_m hρ64 haMhi
      hBm hB_nold hBprob
      (fun θ_d hB => by
        rw [hreg_t'_eq]
        exact ⟨(hBspec θ_d hB).2.1, (hBspec θ_d hB).2.2⟩)
      (fun θ_d hB => by
        rw [hreg_eq, hreg_t'_eq]
        have hsc : scale * (t' - T₁' - c_m * Real.exp (σ_m * z_hi))
            = t₀ - T₁ - scale * (c_m * Real.exp (σ_m * z_hi)) := by
          dsimp only [t', T₁']; field_simp [hscale_pos.ne']; ring
        rw [hsc]
        have hlo : t₀ - T₁ - scale * M₄_b ≤ t₀ - T₁ - scale * (c_m * Real.exp (σ_m * z_hi)) := by
          nlinarith
        have hhi : t₀ - T₁ - scale * (c_m * Real.exp (σ_m * z_hi)) ≤ t₀ + W := by
          have : 0 ≤ scale * (c_m * Real.exp (σ_m * z_hi)) := by positivity
          linarith
        exact le_antisymm (regimeIdx_mono (hswm θ_d) hlam hhi)
          ((hBspec θ_d hB).1 ▸ regimeIdx_mono (hswm θ_d) hlam hlo))
  -- Measurability & `P_ld`-invariance helper for `B₁, B₂, B₃, B₄`.
  have hnosw_m : MeasurableSet {θ_d : DynHyperSpace H R |
      regimeIdx (sw θ_d) lamSw (t₀ - T₁ - scale * M₄_b) = regimeIdx (sw θ_d) lamSw (t₀ + W)} :=
    measurableSet_eq_fun (hreg_meas_u _) (hreg_meas_u _)
  have hle_m : ∀ z : ℝ, MeasurableSet {θ_d : DynHyperSpace H R |
      Z_m1 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W)) ≤ z
        ∧ Z_m2 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W)) ≤ z} := fun z => by
    have heq : {θ_d : DynHyperSpace H R |
          Z_m1 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W)) ≤ z
            ∧ Z_m2 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W)) ≤ z}
        = ⋃ m : ℤ, ({θ_d | regimeIdx (sw θ_d) lamSw (t₀ + W) = m}
            ∩ {θ_d | Z_m1 θ_d m ≤ z} ∩ {θ_d | Z_m2 θ_d m ≤ z}) := by
      ext θ_d; simp
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      (((measurableSet_singleton m).preimage (hreg_meas_u _)).inter
        (measurableSet_Iic.preimage (hZm1_law m).measurable)).inter
      (measurableSet_Iic.preimage (hZm2_law m).measurable)
  have hgt_m : ∀ z : ℝ, MeasurableSet {θ_d : DynHyperSpace H R |
      z < Z_m1 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))
        ∨ z < Z_m2 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))} := fun z => by
    have heq : {θ_d : DynHyperSpace H R |
          z < Z_m1 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))
            ∨ z < Z_m2 θ_d (regimeIdx (sw θ_d) lamSw (t₀ + W))}
        = ⋃ m : ℤ, ({θ_d | regimeIdx (sw θ_d) lamSw (t₀ + W) = m}
            ∩ ({θ_d | z < Z_m1 θ_d m} ∪ {θ_d | z < Z_m2 θ_d m})) := by
      ext θ_d; simp
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      ((measurableSet_singleton m).preimage (hreg_meas_u _)).inter
        ((measurableSet_Ioi.preimage (hZm1_law m).measurable).union
          (measurableSet_Ioi.preimage (hZm2_law m).measurable))
  have hB1_m : MeasurableSet {θ_d | B₁ θ_d} := hnosw_m.inter (hle_m z₁)
  have hB2_m : MeasurableSet {θ_d | B₂ θ_d} := hnosw_m.inter ((hgt_m z₁).inter (hle_m z₂))
  have hB3_m : MeasurableSet {θ_d | B₃ θ_d} := hnosw_m.inter ((hgt_m z₂).inter (hle_m z₃))
  have hB4_m : MeasurableSet {θ_d | B₄ θ_d} := hnosw_m.inter ((hgt_m z₃).inter (hle_m z₄))
  have hP1 : condMeasure (winEv B₁)
      ≤ ENNReal.ofReal ((scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * 1
          * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₁_b))) :=
    hband (by linarith) hB1_m
      (fun u v u' => by simp only [B₁, hsw_no_ld u v u', hZm1_no_ld _ u v u', hZm2_no_ld _ u v u'])
      (by rw [ENNReal.ofReal_one]; exact prob_le_one) (fun _ h => h)
  have hP2 : condMeasure (winEv B₂)
      ≤ ENNReal.ofReal ((scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * (2 * Real.exp (-(z₁ ^ 2 / 2)))
          * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b))) :=
    hband (by linarith) hB2_m
      (fun u v u' => by simp only [B₂, hsw_no_ld u v u', hZm1_no_ld _ u v u', hZm2_no_ld _ u v u'])
      ((measure_mono (show {θ_d | B₂ θ_d} ⊆ _ from fun _ h => h.2.1)).trans (hP_m_gt hz1))
      (fun _ h => ⟨h.1, h.2.2⟩)
  have hP3 : condMeasure (winEv B₃)
      ≤ ENNReal.ofReal ((scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * (2 * Real.exp (-(z₂ ^ 2 / 2)))
          * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b))) :=
    hband (by linarith) hB3_m
      (fun u v u' => by simp only [B₃, hsw_no_ld u v u', hZm1_no_ld _ u v u', hZm2_no_ld _ u v u'])
      ((measure_mono (show {θ_d | B₃ θ_d} ⊆ _ from fun _ h => h.2.1)).trans
        (hP_m_gt (by linarith)))
      (fun _ h => ⟨h.1, h.2.2⟩)
  have hP4 : condMeasure (winEv B₄)
      ≤ ENNReal.ofReal ((scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * (2 * Real.exp (-(z₃ ^ 2 / 2)))
          * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b))) :=
    hband le_rfl hB4_m
      (fun u v u' => by simp only [B₄, hsw_no_ld u v u', hZm1_no_ld _ u v u', hZm2_no_ld _ u v u'])
      ((measure_mono (show {θ_d | B₄ θ_d} ⊆ _ from fun _ h => h.2.1)).trans
        (hP_m_gt (by linarith)))
      (fun _ h => ⟨h.1, h.2.2⟩)
  -- Sum the 8 bounds.
  have hsum8 : condMeasure (E_past ∪ E_sw ∪ E_ld ∪ E_m4 ∪ winEv B₁ ∪ winEv B₂ ∪ winEv B₃ ∪ winEv B₄)
      ≤ ENNReal.ofReal (32 * ρ_unif * M_bar / T₁)
        + ENNReal.ofReal (lamSw * (T₁ + W + scale * M₄_b))
        + ENNReal.ofReal (Real.exp (-(z_ld ^ 2 / 2)))
        + ENNReal.ofReal (2 * Real.exp (-(z₄ ^ 2 / 2)))
        + ENNReal.ofReal ((scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * 1
            * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)))
        + ENNReal.ofReal ((scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * (2 * Real.exp (-(z₁ ^ 2 / 2)))
            * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)))
        + ENNReal.ofReal ((scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * (2 * Real.exp (-(z₂ ^ 2 / 2)))
            * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)))
        + ENNReal.ofReal ((scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * (2 * Real.exp (-(z₃ ^ 2 / 2)))
            * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b))) := by
    refine (measure_union_le _ _).trans (add_le_add ?_ hP4)
    refine (measure_union_le _ _).trans (add_le_add ?_ hP3)
    refine (measure_union_le _ _).trans (add_le_add ?_ hP2)
    refine (measure_union_le _ _).trans (add_le_add ?_ hP1)
    refine (measure_union_le _ _).trans (add_le_add ?_ hP_m4)
    refine (measure_union_le _ _).trans (add_le_add ?_ hP_ld)
    exact (measure_union_le _ _).trans (add_le_add hP_past hP_sw)
  refine (measure_mono hcover).trans (hsum8.trans ?_)
  have hnn_past : 0 ≤ 32 * ρ_unif * M_bar / T₁ := by positivity
  have hnn_sw : 0 ≤ lamSw * (T₁ + W + scale * M₄_b) := mul_nonneg hlam (by nlinarith)
  have hnn_ld : 0 ≤ Real.exp (-(z_ld ^ 2 / 2)) := (Real.exp_pos _).le
  have hnn_m4 : 0 ≤ 2 * Real.exp (-(z₄ ^ 2 / 2)) := by positivity
  have hnn_b1 : 0 ≤ (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * 1
      * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)) := by positivity
  have hnn_b2 : 0 ≤ (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * (2 * Real.exp (-(z₁ ^ 2 / 2)))
      * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)) := by positivity
  have hnn_b3 : 0 ≤ (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * (2 * Real.exp (-(z₂ ^ 2 / 2)))
      * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)) := by positivity
  have hnn_b4 : 0 ≤ (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * (2 * Real.exp (-(z₃ ^ 2 / 2)))
      * (75 * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b)) := by positivity
  rw [← ENNReal.ofReal_add hnn_past hnn_sw,
    ← ENNReal.ofReal_add (add_nonneg hnn_past hnn_sw) hnn_ld,
    ← ENNReal.ofReal_add (by linarith) hnn_m4,
    ← ENNReal.ofReal_add (by linarith) hnn_b1,
    ← ENNReal.ofReal_add (by linarith) hnn_b2,
    ← ENNReal.ofReal_add (by linarith) hnn_b3,
    ← ENNReal.ofReal_add (by linarith) hnn_b4]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Universal 4-band Cox backlog tail on `condMeasure`** (`W = 0`, `scale = 1` specialization). -/
theorem condMeasure_cox_backlog_gt_4band_le
    {swCells : DynHyperSpace H R → Cells}
    (hsw_law : MeasurePreserving swCells dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {sw : DynHyperSpace H R → Time → ℝ}
    (hsw_eq : ∀ θ_d, sw θ_d = pausedPath (swCells θ_d))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : DynHyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ : DynHyperSpace H R → ℤ → ℝ}
    {M₁ M₂ : DynHyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ_d m, Continuous (rate₁ θ_d m)) (hcont₂ : ∀ θ_d m, Continuous (rate₂ θ_d m))
    (hnn₁ : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u) (hnn₂ : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u)
    (hbdd₁ : ∀ θ_d m u, rate₁ θ_d m u ≤ M₁ θ_d m) (hbdd₂ : ∀ θ_d m u, rate₂ θ_d m u ≤ M₂ θ_d m)
    (hm₁ : ∀ θ_d m, 0 ≤ mean₁ θ_d m) (hm₂ : ∀ θ_d m, 0 ≤ mean₂ θ_d m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {ρ_unif M_bar : ℝ} (hρ0 : 0 ≤ ρ_unif) (hρ4 : ρ_unif ≤ 1 / 4) (hMbar : 0 ≤ M_bar)
    (hload_unif : ∀ θ_d m u, mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_unif)
    {Z_ld Z_m1 Z_m2 : DynHyperSpace H R → ℤ → ℝ}
    {c_ld σ_ld c_m σ_m : ℝ} (hcld : 0 < c_ld) (hσld : 0 ≤ σ_ld) (hcm : 0 < c_m) (hσm : 0 < σ_m)
    (hload_bound : ∀ θ_d m u,
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u
        ≤ c_ld * Real.exp (σ_ld * Z_ld θ_d m))
    (hmean_bound : ∀ θ_d m,
      mean₁ θ_d m ≤ c_m * Real.exp (σ_m * Z_m1 θ_d m)
        ∧ mean₂ θ_d m ≤ c_m * Real.exp (σ_m * Z_m2 θ_d m))
    (P_m : DynHyperCoord H R → Prop) [DecidablePred P_m]
    (hsw_no_m : ∀ (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val),
      sw ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hmean_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
      mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
          + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m
          + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZm1_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
      Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZm2_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
      Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hmean_meas : ∀ m : ℤ, Measurable fun θ_d : DynHyperSpace H R =>
      ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m))
    (hmean_int : ∀ m : ℤ,
      ∫⁻ θ_d : DynHyperSpace H R, ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m) ∂dynHyperMeasure
        ≤ ENNReal.ofReal M_bar)
    (hZm1_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_m1 θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    (hZm2_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_m2 θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    (P_ld : DynHyperCoord H R → Prop) [DecidablePred P_ld]
    (hsw_no_ld : ∀ (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
      sw ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hZm1_no_ld : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
      Z_m1 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m1 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)) m)
    (hZm2_no_ld : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
      Z_m2 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m2 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)) m)
    (hld_only_ld : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val),
      Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hld_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_ld θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    (hraw_meas : ∀ s t : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) t
        - switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s)
    {t T₁ a z_ld z₁ z₂ z₃ z₄ : ℝ} (hT₁ : 0 < T₁)
    (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂) (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : c_ld * Real.exp (σ_ld * z_ld) ≤ 1 / 64)
    (haM4 : 8 / 7 * (c_m * Real.exp (σ_m * z₄)) ≤ a) :
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let M₁_b := c_m * Real.exp (σ_m * z₁)
    let M₂_b := c_m * Real.exp (σ_m * z₂)
    let M₃_b := c_m * Real.exp (σ_m * z₃)
    let M₄_b := c_m * Real.exp (σ_m * z₄)
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2) ∧ a < backlog (raw q.1 q.2) t}
      ≤ ENNReal.ofReal (
          32 * ρ_unif * M_bar / T₁
          + lamSw * (T₁ + M₄_b)
          + Real.exp (-(z_ld ^ 2 / 2))
          + 2 * Real.exp (-(z₄ ^ 2 / 2))
          + (c_ld * Real.exp (σ_ld ^ 2 / 2)) * 75 * (
              Real.exp (-(7 / 8 : ℝ) * a / M₁_b)
              + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a / M₂_b)
              + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a / M₃_b)
              + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a / M₄_b))) := by
  have h := condMeasure_cox_backlog_add_inc_gt_4band_le hsw_law hsw_eq hlam hcont₁ hcont₂ hnn₁ hnn₂
    hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂ hρ0 hρ4 hMbar hload_unif hcld hσld hcm hσm hload_bound
    hmean_bound P_m hsw_no_m hmean_only_m hZm1_only_m hZm2_only_m hmean_meas hmean_int hZm1_law
    hZm2_law P_ld hsw_no_ld hZm1_no_ld hZm2_no_ld hld_only_ld hld_law hraw_meas
    (t₀ := t) (W := 0) (A := a) (scale := 1) le_rfl hT₁ le_rfl hzld hz1 hz12 hz23 hz34
    (by simpa using hρ64) (by simpa using haM4)
  simpa using h

end GenericFourBandCox

/-! ## Section 4: Multi-slot ARQ escape dichotomy & `k`-slot jump probability bound -/

section GenericSlotJumpBound

/-- Shifted telescoping discrete busy-time inequality at arbitrary start time `t₀`. -/
theorem backlog_sum_min_le_at {X : Time → ℝ} (ht : Tame X) (hm : Monotone X) (t₀ : Time)
    {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ∑ j ∈ Finset.range N, min (backlog X (t₀ + (j : ℝ) * h)) h
      ≤ backlog X t₀ + (X (t₀ + (N : ℝ) * h) - X t₀) := by
  have htel : ∑ j ∈ Finset.range N, min (backlog X (t₀ + (j : ℝ) * h)) h
      ≤ backlog X t₀ - backlog X (t₀ + (N : ℝ) * h) + (X (t₀ + (N : ℝ) * h) - X t₀) := by
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep := backlog_min_step_le ht hm
          (a := t₀ + (n : ℝ) * h) (b := t₀ + ((n + 1 : ℕ) : ℝ) * h)
          (by push_cast; nlinarith)
        have hdiff : t₀ + ((n + 1 : ℕ) : ℝ) * h - (t₀ + (n : ℝ) * h) = h := by push_cast; ring
        rw [hdiff] at hstep
        linarith
  linarith [backlog_nonneg X (t₀ + (N : ℝ) * h)]

/-- **Deterministic multi-slot ARQ escape dichotomy:** if a tame monotone workload `X` has strictly
positive backlog at all `N` uniform probe times `t₀ + (j + 1) * h` (`j < N`), then for any
`1 ≤ k ≤ N`, EITHER at least `k` distinct slots `j ∈ S` (`|S| = k`) experience a jump
`X (t₀ + (j + 1) * h) - X (t₀ + j * h) > 0`, OR the total workload
`backlog X t₀ + (X (t₀ + N * h) - X t₀)` is at least `(N - (k - 1)) * h`. -/
theorem backlog_all_pos_dichotomy {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    (t₀ : Time) {h : ℝ} (hh : 0 < h) {N k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ j ∈ Finset.range N, 0 < backlog X (t₀ + ((j + 1 : ℕ) : ℝ) * h)) :
    (∃ S ∈ (Finset.range N).powersetCard k,
      ∀ j ∈ S, 0 < X (t₀ + ((j + 1 : ℕ) : ℝ) * h) - X (t₀ + (j : ℝ) * h))
    ∨ ((N - (k - 1) : ℕ) : ℝ) * h ≤ backlog X t₀ + (X (t₀ + (N : ℝ) * h) - X t₀) := by
  classical
  let J : Finset ℕ := (Finset.range N).filter fun j =>
    0 < X (t₀ + ((j + 1 : ℕ) : ℝ) * h) - X (t₀ + (j : ℝ) * h)
  by_cases hcard : k ≤ J.card
  · left
    obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSJ.trans (Finset.filter_subset _ _), hScard⟩, ?_⟩
    intro j hj
    exact (Finset.mem_filter.mp (hSJ hj)).2
  · right
    have hJle : J.card ≤ k - 1 := by omega
    let G : Finset ℕ := (Finset.range N) \ J
    have hGcard : N - (k - 1) ≤ G.card := by
      have hsub : J ⊆ Finset.range N := Finset.filter_subset _ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range]
      omega
    have hmin_eq : ∀ j ∈ G, min (backlog X (t₀ + (j : ℝ) * h)) h = h := fun j hj => by
      have hjN : j ∈ Finset.range N := (Finset.mem_sdiff.mp hj).1
      have hjNot : j ∉ J := (Finset.mem_sdiff.mp hj).2
      have hle0 : X (t₀ + ((j + 1 : ℕ) : ℝ) * h) - X (t₀ + (j : ℝ) * h) ≤ 0 := by
        by_contra hgt
        push Not at hgt
        exact hjNot (Finset.mem_filter.mpr ⟨hjN, hgt⟩)
      have hstep := backlog_le_max_sub_add ht hm
        (a := t₀ + (j : ℝ) * h) (b := t₀ + ((j + 1 : ℕ) : ℝ) * h) (by push_cast; nlinarith)
      have hdiff : t₀ + ((j + 1 : ℕ) : ℝ) * h - (t₀ + (j : ℝ) * h) = h := by push_cast; ring
      rw [hdiff] at hstep
      have hbl_pos := hpos j hjN
      have hge_h : h ≤ backlog X (t₀ + (j : ℝ) * h) := by
        by_contra hlt
        push Not at hlt
        rw [max_eq_right (by linarith)] at hstep
        linarith
      exact min_eq_right hge_h
    have hsum_ge : ((N - (k - 1) : ℕ) : ℝ) * h
        ≤ ∑ j ∈ Finset.range N, min (backlog X (t₀ + (j : ℝ) * h)) h := by
      calc ((N - (k - 1) : ℕ) : ℝ) * h
          ≤ (G.card : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hGcard) hh.le
        _ = ∑ _j ∈ G, h := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ G, min (backlog X (t₀ + (j : ℝ) * h)) h :=
              Finset.sum_congr rfl fun j hj => (hmin_eq j hj).symm
        _ ≤ ∑ j ∈ Finset.range N, min (backlog X (t₀ + (j : ℝ) * h)) h :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ =>
                le_min (backlog_nonneg X _) hh.le
    exact hsum_ge.trans (backlog_sum_min_le_at ht hm t₀ hh.le N)

/-- Probability that a compound-Poisson `pauseLaw c unitExp` increment is strictly positive is
at most `c`. -/
theorem pauseLaw_unitExp_pos_le (c : ℝ≥0) :
    pauseLaw c unitExp (Set.Ioi (0 : ℝ)) ≤ ENNReal.ofReal (c : ℝ) := by
  have hzero : ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c unitExp {0} := by
    unfold pauseLaw
    rw [Measure.sum_apply _ (measurableSet_singleton 0)]
    refine le_trans ?_ (le_tsum (f := fun n : ℕ =>
      (poissonMeasure c {n} • sumLaw unitExp n) {0}) 0)
    simp [poissonMeasure_singleton, sumLaw, Real.exp_neg]
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_gt (Set.mem_Ioi.mp hx)
  refine (measure_mono hsub).trans ?_
  rw [prob_compl_eq_one_sub (measurableSet_singleton 0)]
  have hexp : 1 - (c : ℝ) ≤ Real.exp (-(c : ℝ)) := by linarith [Real.add_one_le_exp (-(c : ℝ))]
  have h1 : ENNReal.ofReal (1 - (c : ℝ)) ≤ pauseLaw c unitExp {0} :=
    (ENNReal.ofReal_le_ofReal hexp).trans hzero
  refine (tsub_le_tsub_left h1 1).trans ?_
  by_cases hc : (c : ℝ) ≤ 1
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hc
    have h0 : ENNReal.ofReal (1 - (c : ℝ)) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [h0, tsub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc.le

/-- Independent-increment product bound on `cellsLaw 1 unitExp`: for any monotone sequence
`a : Fin (N + 1) → ℝ` and index subset `T : Finset (Fin N)`, the probability that EVERY slot
`j ∈ T` has a strictly positive jump is at most `∏ j ∈ T, (a j.succ - a j.castSucc)`. -/
theorem cellsLaw_finset_pos_increments_le {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : Monotone a)
    (T : Finset (Fin N)) :
    cellsLaw 1 unitExp
        {c : Cells | ∀ j ∈ T, 0 < pausedPath c (a j.succ) - pausedPath c (a j.castSucc)}
      ≤ ENNReal.ofReal (∏ j ∈ T, (a j.succ - a j.castSucc)) := by
  have hind := hasIndepIncrements_pausedPath 1 unitExp unitExp_Iic_zero N a ha
  have hset : {c : Cells | ∀ j ∈ T, 0 < pausedPath c (a j.succ) - pausedPath c (a j.castSucc)}
      = ⋂ j ∈ T, (fun c : Cells => pausedPath c (a j.succ) - pausedPath c (a j.castSucc)) ⁻¹'
          Set.Ioi (0 : ℝ) := by
    ext c; simp
  rw [hset, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind T
    (sets := fun _ => Set.Ioi (0 : ℝ)) (fun _ _ => measurableSet_Ioi)]
  have hterm : ∀ j ∈ T,
      cellsLaw 1 unitExp ((fun c : Cells =>
          pausedPath c (a j.succ) - pausedPath c (a j.castSucc)) ⁻¹' Set.Ioi (0 : ℝ))
        ≤ ENNReal.ofReal (a j.succ - a j.castSucc) := fun j _ => by
    have hle : a j.castSucc ≤ a j.succ := ha (Fin.castSucc_lt_succ).le
    have hlaw := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hle
    have hm : Measurable fun c : Cells => pausedPath c (a j.succ) - pausedPath c (a j.castSucc) :=
      (measurable_pausedPath _).sub (measurable_pausedPath _)
    rw [← Measure.map_apply hm measurableSet_Ioi, hlaw.map_eq]
    refine (pauseLaw_unitExp_pos_le _).trans_eq ?_
    rw [NNReal.coe_one, one_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hle)]
  refine (Finset.prod_le_prod hterm).trans_eq ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => sub_nonneg.mpr (ha (Fin.castSucc_lt_succ).le)]

/-- Fiberwise single-regime `k`-slot jump bound: when `sw` stays in regime `m₀` on
`[t₀, t₀ + N * h]`, `μ_min ≤ mean₁ m₀`, `μ_min ≤ mean₂ m₀`, and load `≤ ρ_θ`, the `dynMeasure`
probability that at least `k` of the `N` slots of width `h` experience a jump is at most
`(N * h * ρ_θ / μ_min) ^ k / k!`. -/
theorem switchedCoxRaw_singleRegime_k_slots_le
    {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {t₀ h ρ_θ μ_min : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ_θ) (hμ : 0 < μ_min)
    {N k : ℕ} {m₀ : ℤ}
    (hreg_lo : regimeIdx sw lamSw t₀ = m₀)
    (hreg_hi : regimeIdx sw lamSw (t₀ + (N : ℝ) * h) = m₀)
    (hm1_ge : μ_min ≤ mean₁ m₀) (hm2_ge : μ_min ≤ mean₂ m₀)
    (hload : ∀ u, mean₁ m₀ * rate₁ m₀ u + mean₂ m₀ * rate₂ m₀ u ≤ ρ_θ) :
    let raw : DynSpace H R → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    dynMeasure {ω : DynSpace H R |
        ∃ S ∈ (Finset.range N).powersetCard k,
          ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)}
      ≤ ENNReal.ofReal (((N : ℝ) * h * ρ_θ / μ_min) ^ k / (k.factorial : ℝ)) := by
  intro raw
  let a₁ : Fin (N + 1) → ℝ := fun j =>
    regimeCumIntensity sw lamSw rate₁ m₀ (t₀ + (j.1 : ℝ) * h)
  let a₂ : Fin (N + 1) → ℝ := fun j =>
    regimeCumIntensity sw lamSw rate₂ m₀ (t₀ + (j.1 : ℝ) * h)
  have ha₁ : Monotone a₁ := fun i j hij =>
    regimeCumIntensity_mono hswm hlam m₀ (hcont₁ m₀) (hnn₁ m₀) (hbdd₁ m₀)
      (by nlinarith [Nat.cast_le (α := ℝ).mpr hij])
  have ha₂ : Monotone a₂ := fun i j hij =>
    regimeCumIntensity_mono hswm hlam m₀ (hcont₂ m₀) (hnn₂ m₀) (hbdd₂ m₀)
      (by nlinarith [Nat.cast_le (α := ℝ).mpr hij])
  have hslot_int : ∀ j : Fin N,
      (a₁ j.succ - a₁ j.castSucc) + (a₂ j.succ - a₂ j.castSucc) ≤ h * ρ_θ / μ_min := fun j => by
    have h1 := regimeCumIntensity_sub hswm hlam m₀ (hcont₁ m₀) (hnn₁ m₀) (hbdd₁ m₀)
      (t₀ + (j.1 : ℝ) * h) (t₀ + ((j.1 + 1 : ℕ) : ℝ) * h)
    have h2 := regimeCumIntensity_sub hswm hlam m₀ (hcont₂ m₀) (hnn₂ m₀) (hbdd₂ m₀)
      (t₀ + (j.1 : ℝ) * h) (t₀ + ((j.1 + 1 : ℕ) : ℝ) * h)
    have hle : t₀ + (j.1 : ℝ) * h ≤ t₀ + ((j.1 + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hi₁ := intervalIntegrable_regimeRate hswm hlam m₀ (hcont₁ m₀) (hnn₁ m₀) (hbdd₁ m₀)
      (t₀ + (j.1 : ℝ) * h) (t₀ + ((j.1 + 1 : ℕ) : ℝ) * h)
    have hi₂ := intervalIntegrable_regimeRate hswm hlam m₀ (hcont₂ m₀) (hnn₂ m₀) (hbdd₂ m₀)
      (t₀ + (j.1 : ℝ) * h) (t₀ + ((j.1 + 1 : ℕ) : ℝ) * h)
    change (a₁ j.succ - a₁ j.castSucc) + (a₂ j.succ - a₂ j.castSucc) ≤ h * ρ_θ / μ_min
    have ha1_eq : a₁ j.succ - a₁ j.castSucc
        = ∫ u in (t₀ + (j.1 : ℝ) * h)..(t₀ + ((j.1 + 1 : ℕ) : ℝ) * h),
            if regimeIdx sw lamSw u = m₀ then rate₁ m₀ u else 0 := by simpa [a₁] using h1
    have ha2_eq : a₂ j.succ - a₂ j.castSucc
        = ∫ u in (t₀ + (j.1 : ℝ) * h)..(t₀ + ((j.1 + 1 : ℕ) : ℝ) * h),
            if regimeIdx sw lamSw u = m₀ then rate₂ m₀ u else 0 := by simpa [a₂] using h2
    rw [ha1_eq, ha2_eq, ← intervalIntegral.integral_add hi₁ hi₂]
    have hpt : ∀ u ∈ Set.Icc (t₀ + (j.1 : ℝ) * h) (t₀ + ((j.1 + 1 : ℕ) : ℝ) * h),
        (if regimeIdx sw lamSw u = m₀ then rate₁ m₀ u else 0)
          + (if regimeIdx sw lamSw u = m₀ then rate₂ m₀ u else 0) ≤ ρ_θ / μ_min := fun u _ => by
      split_ifs
      · rw [le_div_iff₀ hμ]
        have h1' : μ_min * rate₁ m₀ u ≤ mean₁ m₀ * rate₁ m₀ u :=
          mul_le_mul_of_nonneg_right hm1_ge (hnn₁ m₀ u)
        have h2' : μ_min * rate₂ m₀ u ≤ mean₂ m₀ * rate₂ m₀ u :=
          mul_le_mul_of_nonneg_right hm2_ge (hnn₂ m₀ u)
        linarith [hload u]
      · simp only [add_zero]; exact div_nonneg hρ hμ.le
    calc ∫ u in (t₀ + (j.1 : ℝ) * h)..(t₀ + ((j.1 + 1 : ℕ) : ℝ) * h),
            ((if regimeIdx sw lamSw u = m₀ then rate₁ m₀ u else 0)
              + (if regimeIdx sw lamSw u = m₀ then rate₂ m₀ u else 0))
        ≤ ∫ _u in (t₀ + (j.1 : ℝ) * h)..(t₀ + ((j.1 + 1 : ℕ) : ℝ) * h), (ρ_θ / μ_min) :=
          intervalIntegral.integral_mono_on hle (hi₁.add hi₂) intervalIntegrable_const hpt
      _ = h * ρ_θ / μ_min := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast; ring
  have hind_pair : IndepFun (fun ω => cell₁ ω m₀) (fun ω => cell₂ ω m₀)
      (dynMeasure (H := H) (R := R)) := by
    have h01 : ((0 : Fin 2), m₀) ≠ ((1 : Fin 2), m₀) := by simp
    simpa using hind.indepFun h01
  -- Bound each `k`-subset `S ∈ (Finset.range N).powersetCard k`.
  have hS_bound : ∀ S ∈ (Finset.range N).powersetCard k,
      dynMeasure {ω : DynSpace H R |
          ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)}
        ≤ ENNReal.ofReal ((h * ρ_θ / μ_min) ^ k) := fun S hS => by
    obtain ⟨hSN, hScard⟩ := Finset.mem_powersetCard.mp hS
    let T : Finset (Fin N) := Finset.univ.filter fun j => j.1 ∈ S
    have hTcard : T.card = k := by
      have hbij : T.card = S.card := by
        refine Finset.card_bij (fun j _ => j.1) (fun j hj => (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h) (fun n hn => ?_)
        have hnN : n < N := Finset.mem_range.mp (hSN hn)
        exact ⟨⟨n, hnN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
      rw [hbij, hScard]
    have hsub_T : {ω : DynSpace H R |
          ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)}
        ⊆ ⋃ A ∈ T.powerset,
            ({ω | ∀ j ∈ A, 0 < pausedPath (cell₁ ω m₀) (a₁ j.succ)
                - pausedPath (cell₁ ω m₀) (a₁ j.castSucc)}
              ∩ {ω | ∀ j ∈ T \ A, 0 < pausedPath (cell₂ ω m₀) (a₂ j.succ)
                - pausedPath (cell₂ ω m₀) (a₂ j.castSucc)}) := by
      intro ω hω
      classical
      let A : Finset (Fin N) := T.filter fun j =>
        0 < pausedPath (cell₁ ω m₀) (a₁ j.succ) - pausedPath (cell₁ ω m₀) (a₁ j.castSucc)
      refine Set.mem_iUnion₂.mpr ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_⟩
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j hj
        have hjT : j ∈ T := (Finset.mem_sdiff.mp hj).1
        have hjNot : j ∉ A := (Finset.mem_sdiff.mp hj).2
        have h1_le : pausedPath (cell₁ ω m₀) (a₁ j.succ)
            - pausedPath (cell₁ ω m₀) (a₁ j.castSucc) ≤ 0 := by
          by_contra hgt; push Not at hgt
          exact hjNot (Finset.mem_filter.mpr ⟨hjT, hgt⟩)
        have hjS : j.1 ∈ S := (Finset.mem_filter.mp hjT).2
        have hlt := hω j.1 hjS
        have hle1 : t₀ ≤ t₀ + (j.1 : ℝ) * h := by nlinarith
        have hle2 : t₀ + (j.1 : ℝ) * h ≤ t₀ + ((j.1 + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
        have hle3 : t₀ + ((j.1 + 1 : ℕ) : ℝ) * h ≤ t₀ + (N : ℝ) * h := by
          have : (j.1 + 1 : ℕ) ≤ N := j.2
          have : ((j.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr this
          nlinarith
        have hrg1 : regimeIdx sw lamSw (t₀ + (j.1 : ℝ) * h) = m₀ :=
          le_antisymm (hreg_hi ▸ regimeIdx_mono hswm hlam (hle2.trans hle3))
            (hreg_lo ▸ regimeIdx_mono hswm hlam hle1)
        have hrg2 : regimeIdx sw lamSw (t₀ + ((j.1 + 1 : ℕ) : ℝ) * h) = m₀ :=
          le_antisymm (hreg_hi ▸ regimeIdx_mono hswm hlam hle3)
            (hreg_lo ▸ regimeIdx_mono hswm hlam (hle1.trans hle2))
        have hsr := switchedCoxRaw_sub_single_regime hsw0 hswm hlam
          (mean₁ := mean₁) (mean₂ := mean₂)
          hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
          (fun m => pausedPath_zero (cell₁ ω m)) (fun m => pausedPath_zero (cell₂ ω m))
          hle2 hrg1 hrg2
        change 0 < switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
            (t₀ + ((j.1 + 1 : ℕ) : ℝ) * h)
          - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
            (t₀ + (j.1 : ℝ) * h) at hlt
        rw [hsr] at hlt
        have hm1_pos : 0 < mean₁ m₀ := lt_of_lt_of_le hμ hm1_ge
        have hm2_pos : 0 < mean₂ m₀ := lt_of_lt_of_le hμ hm2_ge
        have hmul1 : mean₁ m₀ * (pausedPath (cell₁ ω m₀) (a₁ j.succ)
            - pausedPath (cell₁ ω m₀) (a₁ j.castSucc)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hm1_pos.le h1_le
        have hmul2 : 0 < mean₂ m₀ * (pausedPath (cell₂ ω m₀) (a₂ j.succ)
            - pausedPath (cell₂ ω m₀) (a₂ j.castSucc)) := by
          dsimp only [a₁, a₂, Fin.val_succ, Fin.val_castSucc] at hmul1 ⊢; linarith
        exact pos_of_mul_pos_right hmul2 hm2_pos.le
    refine (measure_mono hsub_T).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hA_le : ∀ A ∈ T.powerset,
        dynMeasure ({ω | ∀ j ∈ A, 0 < pausedPath (cell₁ ω m₀) (a₁ j.succ)
              - pausedPath (cell₁ ω m₀) (a₁ j.castSucc)}
            ∩ {ω | ∀ j ∈ T \ A, 0 < pausedPath (cell₂ ω m₀) (a₂ j.succ)
              - pausedPath (cell₂ ω m₀) (a₂ j.castSucc)})
          ≤ ENNReal.ofReal ((∏ j ∈ A, (a₁ j.succ - a₁ j.castSucc))
              * (∏ j ∈ T \ A, (a₂ j.succ - a₂ j.castSucc))) := fun A _ => by
      let E₁ : Set Cells :=
        {c | ∀ j ∈ A, 0 < pausedPath c (a₁ j.succ) - pausedPath c (a₁ j.castSucc)}
      let E₂ : Set Cells :=
        {c | ∀ j ∈ T \ A, 0 < pausedPath c (a₂ j.succ) - pausedPath c (a₂ j.castSucc)}
      have hE₁ : MeasurableSet E₁ := by
        have : E₁ = ⋂ j ∈ A, (fun c : Cells =>
            pausedPath c (a₁ j.succ) - pausedPath c (a₁ j.castSucc)) ⁻¹' Set.Ioi (0 : ℝ) := by
          ext c; simp [E₁]
        rw [this]
        exact MeasurableSet.biInter A.countable_toSet fun j _ =>
          measurableSet_Ioi.preimage ((measurable_pausedPath _).sub (measurable_pausedPath _))
      have hE₂ : MeasurableSet E₂ := by
        have : E₂ = ⋂ j ∈ T \ A, (fun c : Cells =>
            pausedPath c (a₂ j.succ) - pausedPath c (a₂ j.castSucc)) ⁻¹' Set.Ioi (0 : ℝ) := by
          ext c; simp [E₂]
        rw [this]
        exact MeasurableSet.biInter (T \ A).countable_toSet fun j _ =>
          measurableSet_Ioi.preimage ((measurable_pausedPath _).sub (measurable_pausedPath _))
      change dynMeasure ((fun ω => cell₁ ω m₀) ⁻¹' E₁ ∩ (fun ω => cell₂ ω m₀) ⁻¹' E₂) ≤ _
      rw [indepFun_iff_measure_inter_preimage_eq_mul.mp hind_pair E₁ E₂ hE₁ hE₂,
        ← Measure.map_apply_of_aemeasurable (hlaw₁ m₀).aemeasurable hE₁, (hlaw₁ m₀).map_eq,
        ← Measure.map_apply_of_aemeasurable (hlaw₂ m₀).aemeasurable hE₂, (hlaw₂ m₀).map_eq]
      refine (mul_le_mul' (cellsLaw_finset_pos_increments_le ha₁ A)
        (cellsLaw_finset_pos_increments_le ha₂ (T \ A))).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ =>
        sub_nonneg.mpr (ha₁ (Fin.castSucc_lt_succ).le))]
    refine (Finset.sum_le_sum hA_le).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun A _ => mul_nonneg
      (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (ha₁ (Fin.castSucc_lt_succ).le))
      (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (ha₂ (Fin.castSucc_lt_succ).le))]
    have hpa : ∑ A ∈ T.powerset,
          (∏ j ∈ A, (a₁ j.succ - a₁ j.castSucc)) * (∏ j ∈ T \ A, (a₂ j.succ - a₂ j.castSucc))
        = ∏ j ∈ T, ((a₁ j.succ - a₁ j.castSucc) + (a₂ j.succ - a₂ j.castSucc)) := by
      rw [Finset.prod_add]
    rw [hpa, ENNReal.ofReal_prod_of_nonneg fun j _ => add_nonneg
      (sub_nonneg.mpr (ha₁ (Fin.castSucc_lt_succ).le))
      (sub_nonneg.mpr (ha₂ (Fin.castSucc_lt_succ).le))]
    calc ∏ j ∈ T, ENNReal.ofReal ((a₁ j.succ - a₁ j.castSucc) + (a₂ j.succ - a₂ j.castSucc))
        ≤ ∏ _j ∈ T, ENNReal.ofReal (h * ρ_θ / μ_min) :=
            Finset.prod_le_prod fun j _ => ENNReal.ofReal_le_ofReal (hslot_int j)
      _ = ENNReal.ofReal ((h * ρ_θ / μ_min) ^ k) := by
            rw [Finset.prod_const, hTcard, ENNReal.ofReal_pow (by positivity)]
  have hsub_union : {ω : DynSpace H R |
        ∃ S ∈ (Finset.range N).powersetCard k,
          ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)}
      ⊆ ⋃ S ∈ (Finset.range N).powersetCard k,
          {ω | ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)} := by
    intro ω ⟨S, hS, hω⟩; exact Set.mem_iUnion₂.mpr ⟨S, hS, hω⟩
  refine (measure_mono hsub_union).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hS_bound).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hchoose : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [le_div_iff₀ hfac_pos]
    have hnat : N.choose k * k.factorial ≤ N ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N k
    exact_mod_cast hnat
  calc (N.choose k : ℝ) * (h * ρ_θ / μ_min) ^ k
      ≤ ((N : ℝ) ^ k / (k.factorial : ℝ)) * (h * ρ_θ / μ_min) ^ k :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = ((N : ℝ) * h * ρ_θ / μ_min) ^ k / (k.factorial : ℝ) := by
        rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; ring

/-- **`condMeasure` `k`-slot jump bound:** integrates `switchedCoxRaw_singleRegime_k_slots_le`
over `dynHyperMeasure`, separating out regime switches on `[t₀, t₀ + N * h]`, small-mean tails
`Z_m1 m₀ < -z_m ∨ Z_m2 m₀ < -z_m`, and integrating `(c_ld * exp (σ_ld * Z_ld m₀)) ^ k` against
`Z_ld m₀ ~ N(0, 1)`. -/
theorem condMeasure_cox_k_slots_jump_le
    {swCells : DynHyperSpace H R → Cells}
    (hsw_law : MeasurePreserving swCells dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {sw : DynHyperSpace H R → Time → ℝ}
    (hsw_eq : ∀ θ_d, sw θ_d = pausedPath (swCells θ_d))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : DynHyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : DynHyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ_d m, Continuous (rate₁ θ_d m)) (hcont₂ : ∀ θ_d m, Continuous (rate₂ θ_d m))
    (hnn₁ : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u) (hnn₂ : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u)
    (hbdd₁ : ∀ θ_d m u, rate₁ θ_d m u ≤ M₁ θ_d m) (hbdd₂ : ∀ θ_d m u, rate₂ θ_d m u ≤ M₂ θ_d m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {Z_ld Z_m1 Z_m2 : DynHyperSpace H R → ℤ → ℝ}
    {c_ld σ_ld c_m_lo σ_m : ℝ} (hcld : 0 < c_ld)
    (hcmlo : 0 < c_m_lo) (hσm : 0 ≤ σ_m)
    (hload_bound : ∀ θ_d m u,
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u
        ≤ c_ld * Real.exp (σ_ld * Z_ld θ_d m))
    (hmean_lo : ∀ θ_d m,
      c_m_lo * Real.exp (σ_m * Z_m1 θ_d m) ≤ mean₁ θ_d m
        ∧ c_m_lo * Real.exp (σ_m * Z_m2 θ_d m) ≤ mean₂ θ_d m)
    (P_m : DynHyperCoord H R → Prop) [DecidablePred P_m]
    (hsw_no_m : ∀ (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val),
      sw ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hZm1_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
      Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZm2_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val),
      Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZm1_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_m1 θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    (hZm2_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_m2 θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    (P_ld : DynHyperCoord H R → Prop) [DecidablePred P_ld]
    (hsw_no_ld : ∀ (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val),
      sw ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = sw ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hld_only_ld : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        (v v' : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val),
      Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hld_law : ∀ m : ℤ,
      MeasurePreserving (fun θ_d : DynHyperSpace H R => Z_ld θ_d m)
        dynHyperMeasure (gaussianReal 0 1))
    (hraw_meas : ∀ s t : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) t
        - switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s)
    {t₀ h z_m : ℝ} (hh : 0 ≤ h) (hzm : 0 ≤ z_m) (N k : ℕ) :
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let μ_min : ℝ := c_m_lo * Real.exp (-(σ_m * z_m))
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ S ∈ (Finset.range N).powersetCard k,
          ∀ j ∈ S, 0 < raw q.1 q.2 (t₀ + ((j + 1 : ℕ) : ℝ) * h)
            - raw q.1 q.2 (t₀ + (j : ℝ) * h)}
      ≤ ENNReal.ofReal (
          lamSw * ((N : ℝ) * h)
          + 2 * Real.exp (-(z_m ^ 2 / 2))
          + (((N : ℝ) * h * c_ld / μ_min) ^ k / (k.factorial : ℝ))
              * Real.exp (((k : ℝ) * σ_ld) ^ 2 / 2)) := by
  intro raw μ_min
  have hμ_pos : 0 < μ_min := mul_pos hcmlo (Real.exp_pos _)
  have hsw0 : ∀ θ_d, sw θ_d 0 = 0 := fun θ_d => by rw [hsw_eq]; exact pausedPath_zero _
  have hswm : ∀ θ_d, Monotone (sw θ_d) := fun θ_d => by rw [hsw_eq]; exact pausedPath_monotone _
  have hreg_meas : ∀ u : Time, Measurable fun θ_d : DynHyperSpace H R =>
      regimeIdx (sw θ_d) lamSw u := fun u => by
    have heq : (fun θ_d : DynHyperSpace H R => regimeIdx (sw θ_d) lamSw u)
        = fun θ_d => ⌊pausedPath (swCells θ_d) (lamSw * u)⌋ := funext fun θ_d => by
      unfold regimeIdx; rw [hsw_eq]
    rw [heq]
    exact Int.measurable_floor.comp ((measurable_pausedPath _).comp hsw_law.measurable)
  let E_sw : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | regimeIdx (sw q.1) lamSw t₀ ≠ regimeIdx (sw q.1) lamSw (t₀ + (N : ℝ) * h)}
  let E_mlo : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | Z_m1 q.1 (regimeIdx (sw q.1) lamSw t₀) < -z_m
        ∨ Z_m2 q.1 (regimeIdx (sw q.1) lamSw t₀) < -z_m}
  let G : Set (DynHyperSpace H R) :=
    {θ_d | regimeIdx (sw θ_d) lamSw t₀ = regimeIdx (sw θ_d) lamSw (t₀ + (N : ℝ) * h)
        ∧ -z_m ≤ Z_m1 θ_d (regimeIdx (sw θ_d) lamSw t₀)
        ∧ -z_m ≤ Z_m2 θ_d (regimeIdx (sw θ_d) lamSw t₀)}
  let E_jmp : Set (DynHyperSpace H R × DynSpace H R) :=
    ⋃ S ∈ (Finset.range N).powersetCard k, ⋂ j ∈ S,
      {q | 0 < raw q.1 q.2 (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw q.1 q.2 (t₀ + (j : ℝ) * h)}
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet {θ_d : DynHyperSpace H R |
        regimeIdx (sw θ_d) lamSw t₀ = regimeIdx (sw θ_d) lamSw (t₀ + (N : ℝ) * h)} :=
      measurableSet_eq_fun (hreg_meas t₀) (hreg_meas _)
    have h2 : MeasurableSet {θ_d : DynHyperSpace H R |
        -z_m ≤ Z_m1 θ_d (regimeIdx (sw θ_d) lamSw t₀)
          ∧ -z_m ≤ Z_m2 θ_d (regimeIdx (sw θ_d) lamSw t₀)} := by
      have heq : {θ_d : DynHyperSpace H R |
            -z_m ≤ Z_m1 θ_d (regimeIdx (sw θ_d) lamSw t₀)
              ∧ -z_m ≤ Z_m2 θ_d (regimeIdx (sw θ_d) lamSw t₀)}
          = ⋃ m : ℤ, ({θ_d | regimeIdx (sw θ_d) lamSw t₀ = m}
              ∩ {θ_d | -z_m ≤ Z_m1 θ_d m} ∩ {θ_d | -z_m ≤ Z_m2 θ_d m}) := by ext θ_d; simp
      rw [heq]
      exact MeasurableSet.iUnion fun m =>
        (((measurableSet_singleton m).preimage (hreg_meas t₀)).inter
          (measurableSet_Ici.preimage (hZm1_law m).measurable)).inter
        (measurableSet_Ici.preimage (hZm2_law m).measurable)
    exact h1.inter h2
  have hEjmp_meas : MeasurableSet E_jmp :=
    Finset.measurableSet_biUnion _ fun S _ =>
      Finset.measurableSet_biInter _ fun j _ =>
        measurableSet_Ioi.preimage (hraw_meas _ _)
  let A : Set (DynHyperSpace H R × DynSpace H R) := (G ×ˢ Set.univ) ∩ E_jmp
  have hA_meas : MeasurableSet A := (hG_meas.prod MeasurableSet.univ).inter hEjmp_meas
  have hcover : {q : DynHyperSpace H R × DynSpace H R |
        ∃ S ∈ (Finset.range N).powersetCard k,
          ∀ j ∈ S, 0 < raw q.1 q.2 (t₀ + ((j + 1 : ℕ) : ℝ) * h)
            - raw q.1 q.2 (t₀ + (j : ℝ) * h)}
      ⊆ E_sw ∪ E_mlo ∪ A := by
    intro q hq
    by_cases hsw : regimeIdx (sw q.1) lamSw t₀ ≠ regimeIdx (sw q.1) lamSw (t₀ + (N : ℝ) * h)
    · exact Or.inl (Or.inl hsw)
    · push Not at hsw
      by_cases hmlo : Z_m1 q.1 (regimeIdx (sw q.1) lamSw t₀) < -z_m
          ∨ Z_m2 q.1 (regimeIdx (sw q.1) lamSw t₀) < -z_m
      · exact Or.inl (Or.inr hmlo)
      · push Not at hmlo
        obtain ⟨S, hS, hSpos⟩ := hq
        exact Or.inr ⟨⟨⟨hsw, hmlo.1, hmlo.2⟩, Set.mem_univ _⟩,
          Set.mem_iUnion₂.mpr ⟨S, hS, Set.mem_iInter₂.mpr hSpos⟩⟩
  -- Bound `E_sw`.
  have hP_sw : condMeasure E_sw ≤ ENNReal.ofReal (lamSw * ((N : ℝ) * h)) := by
    have hsub : E_sw ⊆ ({θ_d : DynHyperSpace H R |
          pausedPath (swCells θ_d) (lamSw * (t₀ + (N : ℝ) * h))
            - pausedPath (swCells θ_d) (lamSw * t₀) ≠ 0}) ×ˢ Set.univ := by
      intro ⟨θ_d, ω⟩ hne
      refine ⟨?_, Set.mem_univ _⟩
      intro hz; apply hne
      unfold regimeIdx; rw [hsw_eq, sub_eq_zero.mp hz]
    refine (measure_mono hsub).trans ?_
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    have hab : lamSw * t₀ ≤ lamSw * (t₀ + (N : ℝ) * h) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hlam
    refine (swCells_ne_zero_le hsw_law hab).trans_eq ?_
    congr 1; ring
  -- Bound `E_mlo`.
  have hP_mlo : condMeasure E_mlo ≤ ENNReal.ofReal (2 * Real.exp (-(z_m ^ 2 / 2))) := by
    have hprod : E_mlo = ({θ_d | Z_m1 θ_d (regimeIdx (sw θ_d) lamSw t₀) < -z_m}
        ∪ {θ_d | Z_m2 θ_d (regimeIdx (sw θ_d) lamSw t₀) < -z_m}) ×ˢ Set.univ := by
      ext ⟨θ_d, ω⟩; simp [E_mlo]
    rw [hprod]; unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    refine (measure_union_le _ _).trans ?_
    have h1 := dynHyperMeasure_coord_at_regime_Iio_neg_le (hreg_meas t₀) P_m hsw_no_m
      hZm1_only_m hZm1_law hzm
    have h2 := dynHyperMeasure_coord_at_regime_Iio_neg_le (hreg_meas t₀) P_m hsw_no_m
      hZm2_only_m hZm2_law hzm
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
  -- Bound `A` by Fubini + `switchedCoxRaw_singleRegime_k_slots_le` + `splitPiEquiv P_ld`.
  set C_k : ℝ := ((N : ℝ) * h * c_ld / μ_min) ^ k / (k.factorial : ℝ)
  have hCk_nn : 0 ≤ C_k := by dsimp only [C_k]; positivity
  have hP_A : condMeasure A ≤ ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) ^ 2 / 2)) := by
    have hprod_eq : condMeasure A
        = ∫⁻ θ_d : DynHyperSpace H R, dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ A}
            ∂dynHyperMeasure := by
      unfold condMeasure; rw [Measure.prod_apply hA_meas]; rfl
    rw [hprod_eq]
    have hfiber : ∀ θ_d : DynHyperSpace H R,
        dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ A}
          ≤ ENNReal.ofReal (C_k * Real.exp
              (((k : ℝ) * σ_ld) * Z_ld θ_d (regimeIdx (sw θ_d) lamSw t₀))) := fun θ_d => by
      by_cases hG : θ_d ∈ G
      · obtain ⟨hsw_eq', hz1, hz2⟩ := hG
        set m₀ := regimeIdx (sw θ_d) lamSw t₀
        set ρ_θ := c_ld * Real.exp (σ_ld * Z_ld θ_d m₀)
        have hm1_ge : μ_min ≤ mean₁ θ_d m₀ := by
          refine le_trans ?_ (hmean_lo θ_d m₀).1
          dsimp only [μ_min]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hcmlo.le
        have hm2_ge : μ_min ≤ mean₂ θ_d m₀ := by
          refine le_trans ?_ (hmean_lo θ_d m₀).2
          dsimp only [μ_min]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hcmlo.le
        have hsub_ω : {ω : DynSpace H R | (θ_d, ω) ∈ A}
            ⊆ {ω : DynSpace H R |
                ∃ S ∈ (Finset.range N).powersetCard k,
                  ∀ j ∈ S, 0 < raw θ_d ω (t₀ + ((j + 1 : ℕ) : ℝ) * h)
                    - raw θ_d ω (t₀ + (j : ℝ) * h)} := by
          intro ω hω
          obtain ⟨S, hS, hSpos⟩ := Set.mem_iUnion₂.mp hω.2
          exact ⟨S, hS, Set.mem_iInter₂.mp hSpos⟩
        have hsk := switchedCoxRaw_singleRegime_k_slots_le (hsw0 θ_d) (hswm θ_d) hlam
          (hcont₁ θ_d) (hcont₂ θ_d) (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d)
          hind hlaw₁ hlaw₂ hh (mul_pos hcld (Real.exp_pos _)).le hμ_pos
          (N := N) (k := k) (m₀ := m₀) rfl hsw_eq'.symm hm1_ge hm2_ge (hload_bound θ_d m₀)
        refine (measure_mono hsub_ω).trans (hsk.trans_eq ?_)
        congr 1; dsimp only [C_k, ρ_θ]
        rw [show (N : ℝ) * h * (c_ld * Real.exp (σ_ld * Z_ld θ_d m₀)) / μ_min
          = ((N : ℝ) * h * c_ld / μ_min) * Real.exp (σ_ld * Z_ld θ_d m₀) by ring,
          mul_pow, ← Real.exp_natCast_mul, ← mul_assoc]
        ring
      · have hEmpty : {ω : DynSpace H R | (θ_d, ω) ∈ A} = ∅ := by ext ω; simp [A, hG]
        rw [hEmpty, measure_empty]; exact zero_le
    refine (lintegral_mono hfiber).trans_eq ?_
    set e := splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)
    set μ₁ : Measure ((c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val) :=
      Measure.infinitePi fun c => hyperCoordLaw c.1.1
    set μ₂ : Measure ((c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val) :=
      Measure.infinitePi fun c => hyperCoordLaw c.1.1
    have : IsProbabilityMeasure μ₁ := inferInstance
    have : IsProbabilityMeasure μ₂ := inferInstance
    have hmp_e : MeasurePreserving e dynHyperMeasure (μ₁.prod μ₂) :=
      measurePreserving_splitPiEquiv P_ld (fun c : DynHyperCoord H R => hyperCoordLaw c.1)
    have u₀ : (c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val :=
      (e (Classical.choice (dynHyperMeasure_nonempty (H := H) (R := R)))).1
    have hm_f : Measurable fun θ_d : DynHyperSpace H R =>
        ENNReal.ofReal (C_k * Real.exp
          (((k : ℝ) * σ_ld) * Z_ld θ_d (regimeIdx (sw θ_d) lamSw t₀))) := by
      have heq : (fun θ_d : DynHyperSpace H R =>
            ENNReal.ofReal (C_k * Real.exp
              (((k : ℝ) * σ_ld) * Z_ld θ_d (regimeIdx (sw θ_d) lamSw t₀))))
          = fun θ_d => ⨆ m : ℤ, ({θ_d' | regimeIdx (sw θ_d') lamSw t₀ = m}).indicator
              (fun θ_d' => ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld θ_d' m)))
              θ_d := by
        funext θ_d
        refine le_antisymm ?_ (iSup_le fun m => ?_)
        · refine le_trans ?_ (le_iSup _ (regimeIdx (sw θ_d) lamSw t₀))
          rw [Set.indicator_of_mem rfl]
        · by_cases hm : regimeIdx (sw θ_d) lamSw t₀ = m
          · subst hm; rw [Set.indicator_of_mem rfl]
          · rw [Set.indicator_of_notMem (by simp [hm])]; exact zero_le
      rw [heq]
      refine Measurable.iSup fun m => Measurable.indicator ?_
        ((measurableSet_singleton m).preimage (hreg_meas t₀))
      exact ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hld_law m).measurable)).const_mul _).ennreal_ofReal
    have hm_f_uv : Measurable fun uv : ((c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
        × ((c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val) =>
        ENNReal.ofReal (C_k * Real.exp
          (((k : ℝ) * σ_ld) * Z_ld (e.symm uv) (regimeIdx (sw (e.symm uv)) lamSw t₀))) :=
      hm_f.comp e.symm.measurable
    have hslice : ∀ (m : ℤ) (v : (c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val),
        ∫⁻ u, ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld (e.symm (u, v)) m)) ∂μ₁
          = ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) ^ 2 / 2)) := fun m v => by
      have hm_m : Measurable fun θ_d : DynHyperSpace H R =>
          ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld θ_d m)) :=
        ((Real.continuous_exp.measurable.comp
          (measurable_const.mul (hld_law m).measurable)).const_mul _).ennreal_ofReal
      have hm_uv : Measurable fun uv : ((c : {c : DynHyperCoord H R // P_ld c}) → c.1.1.Val)
          × ((c : {c : DynHyperCoord H R // ¬ P_ld c}) → c.1.1.Val) =>
          ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld (e.symm uv) m)) :=
        hm_m.comp e.symm.measurable
      have hcv : ∀ v',
          ∫⁻ u, ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld (e.symm (u, v')) m)) ∂μ₁
            = ∫⁻ u, ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld (e.symm (u, v)) m))
                ∂μ₁ :=
        fun v' => lintegral_congr fun u => by rw [hld_only_ld m u v' v]
      calc ∫⁻ u, ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld (e.symm (u, v)) m)) ∂μ₁
          = ∫⁻ v', ∫⁻ u, ENNReal.ofReal
              (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld (e.symm (u, v')) m)) ∂μ₁ ∂μ₂ := by
            simp_rw [hcv]; rw [lintegral_const, measure_univ, mul_one]
        _ = ∫⁻ uv, ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld (e.symm uv) m))
              ∂(μ₁.prod μ₂) := (lintegral_prod_symm _ hm_uv.aemeasurable).symm
        _ = ∫⁻ θ_d, ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * Z_ld θ_d m))
              ∂dynHyperMeasure := by
            rw [← hmp_e.map_eq, lintegral_map hm_uv e.measurable]
            exact lintegral_congr fun θ_d => by rw [e.symm_apply_apply]
        _ = ∫⁻ x : ℝ, ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * x))
              ∂(gaussianReal 0 1) := by
            have hm_g : Measurable fun x : ℝ =>
                ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) * x)) :=
              ((Real.continuous_exp.measurable.comp
                (measurable_const.mul measurable_id)).const_mul _).ennreal_ofReal
            rw [← (hld_law m).map_eq, lintegral_map hm_g (hld_law m).measurable]
        _ = ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) ^ 2 / 2)) :=
            lintegral_const_mul_exp_gaussianReal hCk_nn
    calc ∫⁻ θ_d, ENNReal.ofReal (C_k * Real.exp
            (((k : ℝ) * σ_ld) * Z_ld θ_d (regimeIdx (sw θ_d) lamSw t₀))) ∂dynHyperMeasure
        = ∫⁻ uv, ENNReal.ofReal (C_k * Real.exp
            (((k : ℝ) * σ_ld) * Z_ld (e.symm uv) (regimeIdx (sw (e.symm uv)) lamSw t₀)))
            ∂(μ₁.prod μ₂) := by
          rw [← hmp_e.map_eq, lintegral_map hm_f_uv e.measurable]
          exact lintegral_congr fun θ_d => by rw [e.symm_apply_apply]
      _ = ∫⁻ v, (∫⁻ u, ENNReal.ofReal (C_k * Real.exp
            (((k : ℝ) * σ_ld) * Z_ld (e.symm (u, v)) (regimeIdx (sw (e.symm (u, v))) lamSw t₀)))
            ∂μ₁) ∂μ₂ := lintegral_prod_symm _ hm_f_uv.aemeasurable
      _ = ∫⁻ _v, ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) ^ 2 / 2)) ∂μ₂ := by
          refine lintegral_congr fun v => ?_
          have hrew : ∀ u, regimeIdx (sw (e.symm (u, v))) lamSw t₀
              = regimeIdx (sw (e.symm (u₀, v))) lamSw t₀ := fun u => by rw [hsw_no_ld u v u₀]
          simp_rw [hrew]; exact hslice _ v
      _ = ENNReal.ofReal (C_k * Real.exp (((k : ℝ) * σ_ld) ^ 2 / 2)) := by
          rw [lintegral_const, measure_univ, mul_one]
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hP_sw hP_mlo)) hP_A).trans ?_
  have h1 : 0 ≤ lamSw * ((N : ℝ) * h) := by positivity
  have h2 : 0 ≤ 2 * Real.exp (-(z_m ^ 2 / 2)) := by positivity
  have h3 : 0 ≤ C_k * Real.exp (((k : ℝ) * σ_ld) ^ 2 / 2) := by positivity
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]

end GenericSlotJumpBound

end Unisono.Solutions.Adaptive.Unified
