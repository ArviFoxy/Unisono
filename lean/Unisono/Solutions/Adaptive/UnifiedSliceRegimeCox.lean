/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceRegimeSwitch
public import Unisono.Solutions.Adaptive.UnifiedSliceDisturbances

/-!
# Regime-Switching-Invariant Cox Backlog & Multi-Slot ARQ Escape Bounds

Eliminates the single-regime `noSw` additive `lamSw * T₁` penalty from `UnifiedSliceCox` and
`UnifiedSliceDisturbances` by combining:
1. The multiplicative regime-span union bound `dynHyperMeasure_exists_regime_param_gt_le` from
   `UnifiedSliceRegimeSwitch` (`(2 + lamSw * W) * exp (-z^2 / 2)`),
2. The multi-regime Cramér–Lundberg window tail `switchedCoxRaw_window_sup_linearLoad_le` (via
   regime-clipped rates agreeing on `[t - T_w - M, t]`),
3. A 3-window decomposition (`[t - T₀, t]` sharp tail, `[t - T₁, t - T₀]` rescaled drift tail with
   large effective barrier `c / (1 - c) * T₀`, and `(-∞, t - T₁]` dyadic Chebyshev past cutoff), and
4. A multi-regime `k`-slot jump product bound (`switchedCoxRaw_multiRegime_k_slots_le`) that sums
   over per-slot `(phase, regime)` assignments using `Fintype.prod_sum` and `iIndepFun`.

All bounds hold at realistic `O(1σ)` switching rates (`lamSw ~ 1/300 s⁻¹`) with no `-122σ` corners.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
  hasIndepIncrements_pausedPath Tame backlog isBacklog_backlog)
open Unisono.Spec.StreamingWorld (backlog_nonneg)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Lower-tail regime-span union bound & multi-regime window Cramér–Lundberg -/

section MultiRegimeWindow

/-- Lower-tail twin of `dynHyperMeasure_exists_regime_param_gt_le`: probability that any visited
regime in `[t₀, t₀ + W]` has `Z_m < -a` is at most `(2 + lamSw * W) * gaussianReal 0 1 (Ioi a)`. -/
theorem dynHyperMeasure_exists_regime_param_lt_neg_le
    (swCoord : DynHyperCoord H R)
    (swVal : swCoord.1.Val → Cells) (hsw_m : Measurable swVal)
    (param : ℤ → DynHyperCoord H R)
    (pVal : ∀ m : ℤ, (param m).1.Val → ℝ) (hp_m : ∀ m, Measurable (pVal m))
    (hdisj : ∀ m : ℤ, param m ≠ swCoord)
    (hsw_law : (hyperCoordLaw swCoord.1).map swVal = cellsLaw 1 (Measure.dirac (1 : ℝ)))
    (hp_law : ∀ m : ℤ, (hyperCoordLaw (param m).1).map (pVal m) = gaussianReal 0 1)
    (t₀ : Time) {lamSw W : ℝ} (hlam : 0 ≤ lamSw) (hW : 0 ≤ W) (a : ℝ) :
    let sw : DynHyperSpace H R → Cells := fun θ_d => swVal (θ_d swCoord)
    let m₀ : DynHyperSpace H R → ℤ := fun θ_d => regimeIdx (pausedPath (sw θ_d)) lamSw t₀
    let m₁ : DynHyperSpace H R → ℤ := fun θ_d => regimeIdx (pausedPath (sw θ_d)) lamSw (t₀ + W)
    dynHyperMeasure {θ_d : DynHyperSpace H R |
        ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), pVal m (θ_d (param m)) < -a}
      ≤ ENNReal.ofReal (2 + lamSw * W) * gaussianReal 0 1 (Set.Ioi a) := by
  have hp_neg_law : ∀ m : ℤ, (hyperCoordLaw (param m).1).map (fun x => -pVal m x)
      = gaussianReal 0 1 := fun m => by
    rw [show (fun x => -pVal m x) = Neg.neg ∘ pVal m from rfl,
      ← Measure.map_map measurable_neg (hp_m m), hp_law m, gaussianReal_map_neg, neg_zero]
  have h := dynHyperMeasure_exists_regime_param_gt_le swCoord swVal hsw_m
    param (fun m x => -pVal m x) (fun m => (hp_m m).neg) hdisj hsw_law hp_neg_law t₀ hlam hW a
  refine (measure_mono fun θ_d hθ => ?_).trans h
  rcases hθ with ⟨m, hm, hlt⟩
  exact ⟨m, hm, by linarith⟩

/-- Auxiliary equality: clipping `rate₁, rate₂` to regimes `m ∈ Finset.Icc m_lo m_hi` leaves all
increments of `switchedCoxRaw` unchanged on `[a, b]` whenever `regimeIdx a ≥ m_lo` and
`regimeIdx b ≤ m_hi`. -/
private theorem switchedCoxRaw_sub_clip_eq {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    {m_lo m_hi : ℤ} {a b : Time} (hab : a ≤ b)
    (hlo : m_lo ≤ regimeIdx sw lamSw a) (hhi : regimeIdx sw lamSw b ≤ m_hi) :
    let S := Finset.Icc m_lo m_hi
    let rate₁' : ℤ → Time → ℝ := fun m u => if m ∈ S then rate₁ m u else 0
    let rate₂' : ℤ → Time → ℝ := fun m u => if m ∈ S then rate₂ m u else 0
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ b
        - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ a
      = switchedCoxRaw sw lamSw rate₁' rate₂' mean₁ mean₂ path₁ path₂ b
        - switchedCoxRaw sw lamSw rate₁' rate₂' mean₁ mean₂ path₁ path₂ a := by
  intro S rate₁' rate₂'
  have hsub : Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b) ⊆ S :=
    Finset.Icc_subset_Icc hlo hhi
  have hcont₁' : ∀ m, Continuous (rate₁' m) := fun m => by
    by_cases hm : m ∈ S <;> simp [rate₁', hm, hcont₁ m, continuous_const]
  have hcont₂' : ∀ m, Continuous (rate₂' m) := fun m => by
    by_cases hm : m ∈ S <;> simp [rate₂', hm, hcont₂ m, continuous_const]
  have hnn₁' : ∀ m u, 0 ≤ rate₁' m u := fun m u => by
    by_cases hm : m ∈ S <;> simp [rate₁', hm, hnn₁ m u]
  have hnn₂' : ∀ m u, 0 ≤ rate₂' m u := fun m u => by
    by_cases hm : m ∈ S <;> simp [rate₂', hm, hnn₂ m u]
  have hbdd₁' : ∀ m u, rate₁' m u ≤ max 0 (M₁ m) := fun m u => by
    by_cases hm : m ∈ S
    · simp only [rate₁', hm, ↓reduceIte]; exact (hbdd₁ m u).trans (le_max_right _ _)
    · simp only [rate₁', hm, ↓reduceIte]; exact le_max_left _ _
  have hbdd₂' : ∀ m u, rate₂' m u ≤ max 0 (M₂ m) := fun m u => by
    by_cases hm : m ∈ S
    · simp only [rate₂', hm, ↓reduceIte]; exact (hbdd₂ m u).trans (le_max_right _ _)
    · simp only [rate₂', hm, ↓reduceIte]; exact le_max_left _ _
  have hI_eq : ∀ m ∈ S,
      regimeCumIntensity sw lamSw rate₁ m b - regimeCumIntensity sw lamSw rate₁ m a
        = regimeCumIntensity sw lamSw rate₁' m b - regimeCumIntensity sw lamSw rate₁' m a
      ∧ regimeCumIntensity sw lamSw rate₂ m b - regimeCumIntensity sw lamSw rate₂ m a
        = regimeCumIntensity sw lamSw rate₂' m b - regimeCumIntensity sw lamSw rate₂' m a := by
    intro m hm
    constructor
    · rw [regimeCumIntensity_sub hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) a b,
        regimeCumIntensity_sub hswm hlam m (hcont₁' m) (hnn₁' m) (hbdd₁' m) a b]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp [rate₁', hm]
    · rw [regimeCumIntensity_sub hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) a b,
        regimeCumIntensity_sub hswm hlam m (hcont₂' m) (hnn₂' m) (hbdd₂' m) a b]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp [rate₂', hm]
  have hsum_eq : ∀ (r₁ r₂ : ℤ → Time → ℝ) (B₁ B₂ : ℤ → ℝ),
      (∀ m, Continuous (r₁ m)) → (∀ m, Continuous (r₂ m)) →
      (∀ m u, 0 ≤ r₁ m u) → (∀ m u, 0 ≤ r₂ m u) →
      (∀ m u, r₁ m u ≤ B₁ m) → (∀ m u, r₂ m u ≤ B₂ m) →
      switchedCoxRaw sw lamSw r₁ r₂ mean₁ mean₂ path₁ path₂ b
        - switchedCoxRaw sw lamSw r₁ r₂ mean₁ mean₂ path₁ path₂ a
      = ∑ m ∈ S,
          (mean₁ m * (path₁ m (regimeCumIntensity sw lamSw r₁ m b)
              - path₁ m (regimeCumIntensity sw lamSw r₁ m a))
            + mean₂ m * (path₂ m (regimeCumIntensity sw lamSw r₂ m b)
              - path₂ m (regimeCumIntensity sw lamSw r₂ m a))) := by
    intro r₁ r₂ B₁ B₂ hc₁ hc₂ hn₁ hn₂ hb₁ hb₂
    let Ia := Finset.Icc (min 0 (regimeIdx sw lamSw a)) (max 0 (regimeIdx sw lamSw a))
    let Ib := Finset.Icc (min 0 (regimeIdx sw lamSw b)) (max 0 (regimeIdx sw lamSw b))
    let Sbig := S ∪ Ia ∪ Ib
    rw [switchedCoxRaw_eq_sum hsw0 hswm hlam r₁ r₂ mean₁ mean₂ hp₁0 hp₂0
        (S := Sbig) Finset.subset_union_right,
      switchedCoxRaw_eq_sum hsw0 hswm hlam r₁ r₂ mean₁ mean₂ hp₁0 hp₂0
        (S := Sbig) (Finset.subset_union_right.trans Finset.subset_union_left),
      ← Finset.sum_sub_distrib]
    symm
    refine (Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
        fun m _ hmS => ?_).trans (Finset.sum_congr rfl fun _ _ => by ring)
    have hzero : ∀ (r : ℤ → Time → ℝ), Continuous (r m) → (∀ u, 0 ≤ r m u) →
        (∃ B, ∀ u, r m u ≤ B) →
        regimeCumIntensity sw lamSw r m b - regimeCumIntensity sw lamSw r m a = 0 := by
      intro r hcr hnr ⟨B, hBr⟩
      rw [regimeCumIntensity_sub hswm hlam m hcr hnr hBr a b,
        intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
      · exact intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hab] at hu
      rw [ite_eq_right]
      intro heq
      exact hmS (hsub (Finset.mem_Icc.mpr (heq ▸ ⟨regimeIdx_mono hswm hlam hu.1,
        regimeIdx_mono hswm hlam hu.2⟩)))
    rw [sub_eq_zero.mp (hzero r₁ (hc₁ m) (hn₁ m) ⟨B₁ m, hb₁ m⟩),
      sub_eq_zero.mp (hzero r₂ (hc₂ m) (hn₂ m) ⟨B₂ m, hb₂ m⟩)]
    ring
  rw [hsum_eq rate₁ rate₂ M₁ M₂ hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂,
    hsum_eq rate₁' rate₂' (fun m => max 0 (M₁ m)) (fun m => max 0 (M₂ m))
      hcont₁' hcont₂' hnn₁' hnn₂' hbdd₁' hbdd₂']
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : regimeCumIntensity sw lamSw rate₁ m b = regimeCumIntensity sw lamSw rate₁' m b := by
    unfold regimeCumIntensity
    refine intervalIntegral.integral_congr fun u _ => ?_; simp [rate₁', hm]
  have h2 : regimeCumIntensity sw lamSw rate₁ m a = regimeCumIntensity sw lamSw rate₁' m a := by
    unfold regimeCumIntensity
    refine intervalIntegral.integral_congr fun u _ => ?_; simp [rate₁', hm]
  have h3 : regimeCumIntensity sw lamSw rate₂ m b = regimeCumIntensity sw lamSw rate₂' m b := by
    unfold regimeCumIntensity
    refine intervalIntegral.integral_congr fun u _ => ?_; simp [rate₂', hm]
  have h4 : regimeCumIntensity sw lamSw rate₂ m a = regimeCumIntensity sw lamSw rate₂' m a := by
    unfold regimeCumIntensity
    refine intervalIntegral.integral_congr fun u _ => ?_; simp [rate₂', hm]
  rw [h1, h2, h3, h4]

/-- **Multi-regime finite-window Cramér–Lundberg tail on `condMeasure` (ZERO `noSw` penalty!):**
bounds `condMeasure {q | ∃ s ∈ [t - T_w, t], a < raw t - raw s - (t - s)}` across arbitrary
regime switches in `[t - T_w - M, t]` by `(2 + lamSw * (T_w + M)) * (e^{-z_ld²/2} + e^{-z_m1²/2}
+ e^{-z_m2²/2}) + 75 * ρ * exp (-(7/8) * a / M)`. -/
theorem condMeasure_cox_multiRegime_window_le
    (swCoord : DynHyperCoord H R)
    (swVal : swCoord.1.Val → Cells) (hsw_m : Measurable swVal)
    (hsw_law : (hyperCoordLaw swCoord.1).map swVal = cellsLaw 1 (Measure.dirac (1 : ℝ)))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : DynHyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : DynHyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ_d m, Continuous (rate₁ θ_d m)) (hcont₂ : ∀ θ_d m, Continuous (rate₂ θ_d m))
    (hnn₁ : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u) (hnn₂ : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u)
    (hbdd₁ : ∀ θ_d m u, rate₁ θ_d m u ≤ M₁ θ_d m) (hbdd₂ : ∀ θ_d m u, rate₂ θ_d m u ≤ M₂ θ_d m)
    (hm₁ : ∀ θ_d m, 0 ≤ mean₁ θ_d m) (hm₂ : ∀ θ_d m, 0 ≤ mean₂ θ_d m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (pLd pM1 pM2 : ℤ → DynHyperCoord H R)
    (vLd : ∀ m, (pLd m).1.Val → ℝ) (vM1 : ∀ m, (pM1 m).1.Val → ℝ) (vM2 : ∀ m, (pM2 m).1.Val → ℝ)
    (hvLd_m : ∀ m, Measurable (vLd m)) (hvM1_m : ∀ m, Measurable (vM1 m))
    (hvM2_m : ∀ m, Measurable (vM2 m))
    (hdisjLd : ∀ m, pLd m ≠ swCoord) (hdisjM1 : ∀ m, pM1 m ≠ swCoord)
    (hdisjM2 : ∀ m, pM2 m ≠ swCoord)
    (hLd_law : ∀ m, (hyperCoordLaw (pLd m).1).map (vLd m) = gaussianReal 0 1)
    (hM1_law : ∀ m, (hyperCoordLaw (pM1 m).1).map (vM1 m) = gaussianReal 0 1)
    (hM2_law : ∀ m, (hyperCoordLaw (pM2 m).1).map (vM2 m) = gaussianReal 0 1)
    {t T_w M ρ a z_ld z_m1 z_m2 : ℝ}
    (hTw : 0 ≤ T_w) (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρ64 : ρ ≤ 1 / 64)
    (haM : 8 / 7 * M ≤ a) (hzLd : 0 ≤ z_ld) (hzM1 : 0 ≤ z_m1) (hzM2 : 0 ≤ z_m2)
    (hload_of : ∀ θ_d m u, vLd m (θ_d (pLd m)) ≤ z_ld →
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ)
    (hmean1_of : ∀ θ_d m, vM1 m (θ_d (pM1 m)) ≤ z_m1 → mean₁ θ_d m ≤ M)
    (hmean2_of : ∀ θ_d m, vM2 m (θ_d (pM2 m)) ≤ z_m2 → mean₂ θ_d m ≤ M)
    (hraw_meas : ∀ s : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (pausedPath (swVal (q.1 swCoord))) lamSw (rate₁ q.1) (rate₂ q.1)
          (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s) :
    let sw : DynHyperSpace H R → Time → ℝ := fun θ_d => pausedPath (swVal (θ_d swCoord))
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ s ∈ Set.Icc (t - T_w) t, a < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)}
      ≤ ENNReal.ofReal ((2 + lamSw * (T_w + M))
            * (Real.exp (-(z_ld ^ 2 / 2)) + Real.exp (-(z_m1 ^ 2 / 2))
              + Real.exp (-(z_m2 ^ 2 / 2)))
          + 75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := by
  intro sw raw
  have hW_nn : 0 ≤ T_w + M := by linarith
  have hmult_nn : 0 ≤ 2 + lamSw * (T_w + M) := by nlinarith
  let t_lo : Time := t - T_w - M
  have ht_hi_eq : t_lo + (T_w + M) = t := by dsimp only [t_lo]; ring
  let m₀ : DynHyperSpace H R → ℤ := fun θ_d => regimeIdx (sw θ_d) lamSw t_lo
  let m₁ : DynHyperSpace H R → ℤ := fun θ_d => regimeIdx (sw θ_d) lamSw t
  let B_ld : Set (DynHyperSpace H R) :=
    {θ_d | ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), z_ld < vLd m (θ_d (pLd m))}
  let B_m1 : Set (DynHyperSpace H R) :=
    {θ_d | ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), z_m1 < vM1 m (θ_d (pM1 m))}
  let B_m2 : Set (DynHyperSpace H R) :=
    {θ_d | ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), z_m2 < vM2 m (θ_d (pM2 m))}
  have hB_ld : dynHyperMeasure B_ld
      ≤ ENNReal.ofReal ((2 + lamSw * (T_w + M)) * Real.exp (-(z_ld ^ 2 / 2))) := by
    have h := dynHyperMeasure_exists_regime_param_gt_le swCoord swVal hsw_m
      pLd vLd hvLd_m hdisjLd hsw_law hLd_law t_lo hlam hW_nn z_ld
    rw [ht_hi_eq] at h
    calc dynHyperMeasure B_ld
        ≤ ENNReal.ofReal (2 + lamSw * (T_w + M)) * gaussianReal 0 1 (Set.Ioi z_ld) := h
      _ ≤ ENNReal.ofReal (2 + lamSw * (T_w + M)) * ENNReal.ofReal (Real.exp (-(z_ld ^ 2 / 2))) :=
          mul_le_mul_right (by simpa [neg_div] using gaussianReal_Ioi_le_exp hzLd) _
      _ = ENNReal.ofReal ((2 + lamSw * (T_w + M)) * Real.exp (-(z_ld ^ 2 / 2))) :=
          (ENNReal.ofReal_mul hmult_nn).symm
  have hB_m1 : dynHyperMeasure B_m1
      ≤ ENNReal.ofReal ((2 + lamSw * (T_w + M)) * Real.exp (-(z_m1 ^ 2 / 2))) := by
    have h := dynHyperMeasure_exists_regime_param_gt_le swCoord swVal hsw_m
      pM1 vM1 hvM1_m hdisjM1 hsw_law hM1_law t_lo hlam hW_nn z_m1
    rw [ht_hi_eq] at h
    calc dynHyperMeasure B_m1
        ≤ ENNReal.ofReal (2 + lamSw * (T_w + M)) * gaussianReal 0 1 (Set.Ioi z_m1) := h
      _ ≤ ENNReal.ofReal (2 + lamSw * (T_w + M)) * ENNReal.ofReal (Real.exp (-(z_m1 ^ 2 / 2))) :=
          mul_le_mul_right (by simpa [neg_div] using gaussianReal_Ioi_le_exp hzM1) _
      _ = ENNReal.ofReal ((2 + lamSw * (T_w + M)) * Real.exp (-(z_m1 ^ 2 / 2))) :=
          (ENNReal.ofReal_mul hmult_nn).symm
  have hB_m2 : dynHyperMeasure B_m2
      ≤ ENNReal.ofReal ((2 + lamSw * (T_w + M)) * Real.exp (-(z_m2 ^ 2 / 2))) := by
    have h := dynHyperMeasure_exists_regime_param_gt_le swCoord swVal hsw_m
      pM2 vM2 hvM2_m hdisjM2 hsw_law hM2_law t_lo hlam hW_nn z_m2
    rw [ht_hi_eq] at h
    calc dynHyperMeasure B_m2
        ≤ ENNReal.ofReal (2 + lamSw * (T_w + M)) * gaussianReal 0 1 (Set.Ioi z_m2) := h
      _ ≤ ENNReal.ofReal (2 + lamSw * (T_w + M)) * ENNReal.ofReal (Real.exp (-(z_m2 ^ 2 / 2))) :=
          mul_le_mul_right (by simpa [neg_div] using gaussianReal_Ioi_le_exp hzM2) _
      _ = ENNReal.ofReal ((2 + lamSw * (T_w + M)) * Real.exp (-(z_m2 ^ 2 / 2))) :=
          (ENNReal.ofReal_mul hmult_nn).symm
  -- Cover `{∃ s ∈ [t - T_w, t], ...}` by bad hyperparams plus the `N`-step `M`-grid on good `θ_d`.
  let N : ℕ := ⌊T_w / M⌋₊ + 1
  let E_good : Set (DynHyperSpace H R × DynSpace H R) :=
    ((B_ld ∪ B_m1 ∪ B_m2)ᶜ ×ˢ Set.univ)
      ∩ ⋃ k ∈ Finset.range N,
          {q | ((k : ℝ) * M + a) < raw q.1 q.2 t - raw q.1 q.2 (t - ((k : ℝ) + 1) * M)}
  have hraw_mono : ∀ θ_d ω, Monotone (raw θ_d ω) := fun θ_d ω =>
    switchedCoxRaw_monotone (pausedPath_zero _) (pausedPath_monotone _) hlam
      (hcont₁ θ_d) (hcont₂ θ_d) (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d)
      (hm₁ θ_d) (hm₂ θ_d) (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ s ∈ Set.Icc (t - T_w) t, a < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)}
      ⊆ ((B_ld ×ˢ Set.univ) ∪ (B_m1 ×ˢ Set.univ) ∪ (B_m2 ×ˢ Set.univ)) ∪ E_good := by
    intro q ⟨s, hs, hlt⟩
    by_cases hbad : q.1 ∈ B_ld ∪ B_m1 ∪ B_m2
    · left
      rcases hbad with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨h1, trivial⟩)
      · exact Or.inl (Or.inr ⟨h2, trivial⟩)
      · exact Or.inr ⟨h3, trivial⟩
    · right
      refine ⟨⟨hbad, trivial⟩, ?_⟩
      set k : ℕ := ⌊(t - s) / M⌋₊
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hts_le : t - s ≤ T_w := by linarith [hs.1]
      have hk_lt_N : k < N := by
        have h1 : ⌊(t - s) / M⌋₊ ≤ ⌊T_w / M⌋₊ :=
          Nat.floor_mono (div_le_div_of_nonneg_right hts_le hM.le)
        omega
      refine Set.mem_biUnion (Finset.mem_range.mpr hk_lt_N) ?_
      have hk_le : (k : ℝ) * M ≤ t - s :=
        (le_div_iff₀ hM).mp (Nat.floor_le (div_nonneg hts_nn hM.le))
      have hlt_k1 : t - s < ((k : ℝ) + 1) * M := (div_lt_iff₀ hM).mp (Nat.lt_floor_add_one _)
      have hmono := hraw_mono q.1 q.2 (show t - ((k : ℝ) + 1) * M ≤ s by linarith)
      change (k : ℝ) * M + a < raw q.1 q.2 t - raw q.1 q.2 (t - ((k : ℝ) + 1) * M)
      linarith
  -- Measurability of `B_ld, B_m1, B_m2` and `E_good`.
  have hB_meas : ∀ (p : ℤ → DynHyperCoord H R) (v : ∀ m, (p m).1.Val → ℝ)
      (hv : ∀ m, Measurable (v m)) (z : ℝ),
      MeasurableSet {θ_d : DynHyperSpace H R |
        ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), z < v m (θ_d (p m))} := fun p v hv z => by
    have hm₀_m : Measurable m₀ :=
      Int.measurable_floor.comp ((measurable_pausedPath _).comp
        (hsw_m.comp (measurable_pi_apply swCoord)))
    have hm₁_m : Measurable m₁ :=
      Int.measurable_floor.comp ((measurable_pausedPath _).comp
        (hsw_m.comp (measurable_pi_apply swCoord)))
    have heq : {θ_d : DynHyperSpace H R |
          ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), z < v m (θ_d (p m))}
        = ⋃ m : ℤ, ({θ_d | m₀ θ_d ≤ m} ∩ {θ_d | m ≤ m₁ θ_d})
            ∩ {θ_d | z < v m (θ_d (p m))} := by
      ext θ_d; simp [Finset.mem_Icc, and_assoc]
    rw [heq]
    refine MeasurableSet.iUnion fun m =>
      ((measurableSet_le hm₀_m measurable_const).inter
        (measurableSet_le measurable_const hm₁_m)).inter
        (measurableSet_lt measurable_const ((hv m).comp (measurable_pi_apply (p m))))
  have hE_good_m : MeasurableSet E_good := by
    refine (((((hB_meas pLd vLd hvLd_m z_ld).union (hB_meas pM1 vM1 hvM1_m z_m1)).union
        (hB_meas pM2 vM2 hvM2_m z_m2)).compl).prod MeasurableSet.univ).inter ?_
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const ((hraw_meas t).sub (hraw_meas (t - ((k : ℝ) + 1) * M)))
  -- Bound `condMeasure E_good` by Fubini + fiberwise `switchedCoxRaw_window_sup_linearLoad_le`.
  have hE_good_le : condMeasure E_good
      ≤ ENNReal.ofReal (75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := by
    unfold condMeasure
    rw [Measure.prod_apply hE_good_m]
    have hpt : ∀ θ_d : DynHyperSpace H R,
        dynMeasure (Prod.mk θ_d ⁻¹' E_good)
          ≤ ENNReal.ofReal (75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := fun θ_d => by
      by_cases hbad : θ_d ∈ B_ld ∪ B_m1 ∪ B_m2
      · have hempty : Prod.mk θ_d ⁻¹' E_good = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro h; exact h.1.1 hbad
        rw [hempty, measure_empty]; exact zero_le
      · have hnotLd : ∀ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), vLd m (θ_d (pLd m)) ≤ z_ld := by
          intro m hm; by_contra hgt; push Not at hgt
          exact hbad (Or.inl (Or.inl ⟨m, hm, hgt⟩))
        have hnotM1 : ∀ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), vM1 m (θ_d (pM1 m)) ≤ z_m1 := by
          intro m hm; by_contra hgt; push Not at hgt
          exact hbad (Or.inl (Or.inr ⟨m, hm, hgt⟩))
        have hnotM2 : ∀ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), vM2 m (θ_d (pM2 m)) ≤ z_m2 := by
          intro m hm; by_contra hgt; push Not at hgt
          exact hbad (Or.inr ⟨m, hm, hgt⟩)
        let S := Finset.Icc (m₀ θ_d) (m₁ θ_d)
        let rate₁' : ℤ → Time → ℝ := fun m u => if m ∈ S then rate₁ θ_d m u else 0
        let rate₂' : ℤ → Time → ℝ := fun m u => if m ∈ S then rate₂ θ_d m u else 0
        let raw' : DynSpace H R → Time → ℝ := fun ω =>
          switchedCoxRaw (sw θ_d) lamSw rate₁' rate₂' (mean₁ θ_d) (mean₂ θ_d)
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
        have hcont₁' : ∀ m, Continuous (rate₁' m) := fun m => by
          by_cases hm : m ∈ S <;> simp [rate₁', hm, hcont₁ θ_d m, continuous_const]
        have hcont₂' : ∀ m, Continuous (rate₂' m) := fun m => by
          by_cases hm : m ∈ S <;> simp [rate₂', hm, hcont₂ θ_d m, continuous_const]
        have hnn₁' : ∀ m u, 0 ≤ rate₁' m u := fun m u => by
          by_cases hm : m ∈ S <;> simp [rate₁', hm, hnn₁ θ_d m u]
        have hnn₂' : ∀ m u, 0 ≤ rate₂' m u := fun m u => by
          by_cases hm : m ∈ S <;> simp [rate₂', hm, hnn₂ θ_d m u]
        have hbdd₁' : ∀ m u, rate₁' m u ≤ max 0 (M₁ θ_d m) := fun m u => by
          by_cases hm : m ∈ S
          · simp only [rate₁', hm, ↓reduceIte]; exact (hbdd₁ θ_d m u).trans (le_max_right _ _)
          · simp only [rate₁', hm, ↓reduceIte]; exact le_max_left _ _
        have hbdd₂' : ∀ m u, rate₂' m u ≤ max 0 (M₂ θ_d m) := fun m u => by
          by_cases hm : m ∈ S
          · simp only [rate₂', hm, ↓reduceIte]; exact (hbdd₂ θ_d m u).trans (le_max_right _ _)
          · simp only [rate₂', hm, ↓reduceIte]; exact le_max_left _ _
        have hload' : ∀ m u, mean₁ θ_d m * rate₁' m u + mean₂ θ_d m * rate₂' m u ≤ ρ :=
          fun m u => by
          by_cases hm : m ∈ S
          · simp only [rate₁', rate₂', hm, ↓reduceIte]
            exact hload_of θ_d m u (hnotLd m hm)
          · simp only [rate₁', rate₂', hm, ↓reduceIte, mul_zero, add_zero]; exact hρ0
        have hmean' : ∀ m ∈ Finset.Icc (regimeIdx (sw θ_d) lamSw (t - T_w - M))
            (regimeIdx (sw θ_d) lamSw t), mean₁ θ_d m ≤ M ∧ mean₂ θ_d m ≤ M := fun m hm =>
          ⟨hmean1_of θ_d m (hnotM1 m hm), hmean2_of θ_d m (hnotM2 m hm)⟩
        -- Wait: the union over `k < N` has `t - (k+1)*M ≥ t - N*M` which can reach `t - T_w - M`!
        have hsub_fib : Prod.mk θ_d ⁻¹' E_good
            ⊆ ⋃ k ∈ Finset.range N,
                {ω : DynSpace H R |
                  (k : ℝ) * M + a < raw' ω t - raw' ω (t - ((k : ℝ) + 1) * M)} := by
          intro ω hω
          rcases hω.2 with ⟨_, ⟨k, rfl⟩, ⟨_, ⟨hk, rfl⟩, hgt⟩⟩
          refine Set.mem_biUnion hk ?_
          have hk_le_fl : (k : ℝ) ≤ T_w / M := by
            have hk_lt : k < ⌊T_w / M⌋₊ + 1 := Finset.mem_range.mp hk
            have hk_le_nat : k ≤ ⌊T_w / M⌋₊ := Nat.lt_succ_iff.mp hk_lt
            exact (Nat.cast_le.mpr hk_le_nat).trans (Nat.floor_le (div_nonneg hTw hM.le))
          have hge_tlo : t_lo ≤ t - ((k : ℝ) + 1) * M := by
            have hkm : (k : ℝ) * M ≤ T_w := (le_div_iff₀ hM).mp hk_le_fl
            dsimp only [t_lo]; linarith
          have hle_t : t - ((k : ℝ) + 1) * M ≤ t := by nlinarith
          have heq_inc := switchedCoxRaw_sub_clip_eq (sw := sw θ_d) (pausedPath_zero _)
            (pausedPath_monotone _) hlam (mean₁ := mean₁ θ_d) (mean₂ := mean₂ θ_d)
            (hcont₁ θ_d) (hcont₂ θ_d) (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d)
            (path₁ := fun m => pausedPath (cell₁ ω m)) (path₂ := fun m => pausedPath (cell₂ ω m))
            (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
            (m_lo := m₀ θ_d) (m_hi := m₁ θ_d) hle_t
            (regimeIdx_mono (pausedPath_monotone _) hlam hge_tlo) le_rfl
          change (k : ℝ) * M + a < raw' ω t - raw' ω (t - ((k : ℝ) + 1) * M)
          rw [← heq_inc]
          exact hgt
        -- Bound the `k`-grid union directly using `switchedCoxRaw_sub_exp_sub_one_le`.
        have hgrid_le : dynMeasure (⋃ k ∈ Finset.range N,
              {ω : DynSpace H R | (k : ℝ) * M + a < raw' ω t - raw' ω (t - ((k : ℝ) + 1) * M)})
            ≤ ENNReal.ofReal (75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := by
          set α : ℝ := (7 / 8 : ℝ) / M
          have hα_pos : 0 < α := by dsimp only [α]; positivity
          have hαM : α * M = 7 / 8 := by dsimp only [α]; field_simp [hM.ne']
          have hαM_lt : α * M < 1 := by linarith
          set β : ℝ := α * ρ / (1 - α * M)
          have hβ_eq : β = 7 * ρ / M := by
            dsimp only [β]; rw [hαM]; dsimp only [α]; field_simp [hM.ne']; ring
          have hβM : β * M = 7 * ρ := by rw [hβ_eq]; field_simp [hM.ne']
          have hβM_le : β * M ≤ 1 / 8 := by linarith
          have hterm : ∀ k ∈ Finset.range N,
              dynMeasure {ω : DynSpace H R |
                  (k : ℝ) * M + a < raw' ω t - raw' ω (t - ((k : ℝ) + 1) * M)}
                ≤ ENNReal.ofReal (14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
                    * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := fun k hk => by
            set s_k : Time := t - ((k : ℝ) + 1) * M
            have hsk_le : s_k ≤ t := by dsimp only [s_k]; nlinarith
            have hsk_ge : t_lo ≤ s_k := by
              have hk_le_fl : (k : ℝ) ≤ T_w / M :=
                (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
                  (Nat.floor_le (div_nonneg hTw hM.le))
              have hkm : (k : ℝ) * M ≤ T_w := (le_div_iff₀ hM).mp hk_le_fl
              dsimp only [s_k, t_lo]; linarith
            have hdiff_k : t - s_k = ((k : ℝ) + 1) * M := by dsimp only [s_k]; ring
            have hmean_k : ∀ m ∈ Finset.Icc (regimeIdx (sw θ_d) lamSw s_k)
                (regimeIdx (sw θ_d) lamSw t), mean₁ θ_d m ≤ M ∧ mean₂ θ_d m ≤ M := fun m hm =>
              hmean' m (Finset.Icc_subset_Icc
                (regimeIdx_mono (pausedPath_monotone _) hlam hsk_ge) le_rfl hm)
            have hmgf := switchedCoxRaw_sub_exp_sub_one_le (pausedPath_zero _)
              (pausedPath_monotone _) hlam hcont₁' hcont₂' hnn₁' hnn₂' hbdd₁' hbdd₂'
              (hm₁ θ_d) (hm₂ θ_d) hind hlaw₁ hlaw₂ hsk_le hα_pos hαM_lt hmean_k hload'
            set thr : ℝ := α * ((k : ℝ) * M + a)
            have hthr_ge1 : (1 : ℝ) ≤ thr := by
              dsimp only [thr, α]
              have hk0 : 0 ≤ (k : ℝ) * M := by positivity
              have h1 : (7 / 8 : ℝ) / M * a ≥ 1 := by
                rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hM]; linarith
              have h2 : (7 / 8 : ℝ) / M * ((k : ℝ) * M) ≥ 0 := by positivity
              nlinarith
            have he_thr_sub : (1 / 2 : ℝ) * Real.exp thr ≤ Real.exp thr - 1 := by
              have h2 : (2 : ℝ) ≤ Real.exp thr :=
                (by linarith : (2 : ℝ) ≤ thr + 1).trans (Real.add_one_le_exp thr)
              linarith
            have he_thr_pos : 0 < Real.exp thr - 1 := by linarith [Real.exp_pos thr]
            have hmeas_inc : Measurable fun ω : DynSpace H R => raw' ω t - raw' ω s_k := by
              have hfun : (fun ω : DynSpace H R => raw' ω t - raw' ω s_k)
                  = (fun q : DynHyperSpace H R × DynSpace H R =>
                      switchedCoxRaw (pausedPath (swVal (q.1 swCoord))) lamSw (rate₁ q.1)
                        (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
                        (fun m => pausedPath (cell₁ q.2 m))
                        (fun m => pausedPath (cell₂ q.2 m)) t
                      - switchedCoxRaw (pausedPath (swVal (q.1 swCoord))) lamSw (rate₁ q.1)
                        (rate₂ q.1) (mean₁ q.1) (mean₂ q.1)
                        (fun m => pausedPath (cell₁ q.2 m))
                        (fun m => pausedPath (cell₂ q.2 m)) s_k)
                    ∘ fun ω => (θ_d, ω) := funext fun ω =>
                (switchedCoxRaw_sub_clip_eq (pausedPath_zero _) (pausedPath_monotone _) hlam
                  (hcont₁ θ_d) (hcont₂ θ_d) (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d)
                  (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hsk_le
                  (regimeIdx_mono (pausedPath_monotone _) hlam hsk_ge) le_rfl).symm
              rw [hfun]
              exact ((hraw_meas t).sub (hraw_meas s_k)).comp
                ((measurable_const (a := θ_d)).prodMk measurable_id)
            have hmarkov : dynMeasure {ω : DynSpace H R |
                  (k : ℝ) * M + a < raw' ω t - raw' ω s_k}
                ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (α * (raw' ω t - raw' ω s_k)) - 1) ∂dynMeasure)
                  / ENNReal.ofReal (Real.exp thr - 1) := by
              rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr he_thr_pos).ne')
                (Or.inl ENNReal.ofReal_ne_top)]
              calc dynMeasure {ω | (k : ℝ) * M + a < raw' ω t - raw' ω s_k}
                    * ENNReal.ofReal (Real.exp thr - 1)
                  = ∫⁻ _ in {ω | (k : ℝ) * M + a < raw' ω t - raw' ω s_k},
                      ENNReal.ofReal (Real.exp thr - 1) ∂dynMeasure := by
                    rw [setLIntegral_const, mul_comm]
                _ ≤ ∫⁻ ω in {ω | (k : ℝ) * M + a < raw' ω t - raw' ω s_k},
                      ENNReal.ofReal (Real.exp (α * (raw' ω t - raw' ω s_k)) - 1) ∂dynMeasure :=
                    setLIntegral_mono' (measurableSet_lt measurable_const hmeas_inc)
                      fun ω hω => ENNReal.ofReal_le_ofReal (by
                        have hlt : thr < α * (raw' ω t - raw' ω s_k) :=
                          mul_lt_mul_of_pos_left hω hα_pos
                        linarith [Real.exp_lt_exp.mpr hlt])
                _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (raw' ω t - raw' ω s_k)) - 1)
                      ∂dynMeasure := setLIntegral_le_lintegral _ _
            refine hmarkov.trans ?_
            have hnum_le : ENNReal.ofReal (Real.exp ((α * ρ / (1 - α * M)) * (t - s_k)) - 1)
                ≤ ENNReal.ofReal (β * (((k : ℝ) + 1) * M)
                  * Real.exp (β * (((k : ℝ) + 1) * M))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [hdiff_k]
              have hx0 : 0 ≤ β * (((k : ℝ) + 1) * M) := by dsimp only [β]; positivity
              have h1 : 1 - β * (((k : ℝ) + 1) * M)
                  ≤ Real.exp (-(β * (((k : ℝ) + 1) * M))) := by
                linarith [Real.add_one_le_exp (-(β * (((k : ℝ) + 1) * M)))]
              have h2 := mul_le_mul_of_nonneg_right h1
                (Real.exp_pos (β * (((k : ℝ) + 1) * M))).le
              rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2
              dsimp only [β] at h2 ⊢; linarith
            calc (∫⁻ ω, ENNReal.ofReal (Real.exp (α * (raw' ω t - raw' ω s_k)) - 1) ∂dynMeasure)
                    / ENNReal.ofReal (Real.exp thr - 1)
                ≤ ENNReal.ofReal (β * (((k : ℝ) + 1) * M)
                    * Real.exp (β * (((k : ℝ) + 1) * M)))
                    / ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp thr) := by
                  exact ENNReal.div_le_div (hmgf.trans hnum_le)
                    (ENNReal.ofReal_le_ofReal he_thr_sub)
              _ = ENNReal.ofReal (β * (((k : ℝ) + 1) * M) * Real.exp (β * (((k : ℝ) + 1) * M))
                    / ((1 / 2 : ℝ) * Real.exp thr)) := by
                  rw [ENNReal.ofReal_div_of_pos (by positivity)]
              _ ≤ ENNReal.ofReal (14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
                    * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hβkM : β * (((k : ℝ) + 1) * M) = ((k : ℝ) + 1) * (7 * ρ) := by
                    rw [show β * (((k : ℝ) + 1) * M) = ((k : ℝ) + 1) * (β * M) by ring, hβM]
                  have hexp_diff : Real.exp (β * (((k : ℝ) + 1) * M)) / Real.exp thr
                      = Real.exp (β * (((k : ℝ) + 1) * M) - thr) := (Real.exp_sub _ _).symm
                  have hexp_split : β * (((k : ℝ) + 1) * M) - thr
                      ≤ (1 / 8 : ℝ) + (k : ℝ) * (-(3 / 4 : ℝ)) + (-(7 / 8 : ℝ) * a / M) := by
                    rw [hβkM]
                    dsimp only [thr, α]
                    have hmul_k : (7 / 8 : ℝ) / M * ((k : ℝ) * M) = (7 / 8 : ℝ) * (k : ℝ) := by
                      field_simp [hM.ne']
                    have hmul_a : (7 / 8 : ℝ) / M * a = (7 / 8 : ℝ) * a / M := by ring
                    rw [add_mul, one_mul, mul_add, hmul_k, hmul_a]
                    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                    have h7ρ : 7 * ρ ≤ 1 / 8 := by linarith
                    have hkρ : (k : ℝ) * (7 * ρ) ≤ (k : ℝ) * (1 / 8) :=
                      mul_le_mul_of_nonneg_left h7ρ hk_nn
                    have hneg : -(7 / 8 : ℝ) * a / M = -(7 / 8 * a / M) := by ring
                    linarith
                  have he18 : Real.exp (1 / 8 : ℝ) ≤ 4 / 3 := by
                    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
                      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
                    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 8 : ℝ)).le
                    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; linarith
                  have he34 : Real.exp (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
                    have hq := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 3
                    simp [Finset.sum_range_succ, Nat.factorial] at hq
                    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
                  have hexp_bd : Real.exp (β * (((k : ℝ) + 1) * M) - thr)
                      ≤ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ k * Real.exp (-(7 / 8 : ℝ) * a / M) := by
                    calc Real.exp (β * (((k : ℝ) + 1) * M) - thr)
                        ≤ Real.exp ((1 / 8 : ℝ) + (k : ℝ) * (-(3 / 4 : ℝ))
                            + (-(7 / 8 : ℝ) * a / M)) := Real.exp_le_exp.mpr hexp_split
                      _ = Real.exp (1 / 8 : ℝ) * (Real.exp (-(3 / 4 : ℝ))) ^ k
                            * Real.exp (-(7 / 8 : ℝ) * a / M) := by
                          rw [Real.exp_add, Real.exp_add, Real.exp_natCast_mul]
                      _ ≤ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ k * Real.exp (-(7 / 8 : ℝ) * a / M) := by
                          refine mul_le_mul_of_nonneg_right
                            (mul_le_mul he18 (pow_le_pow_left₀ (Real.exp_pos _).le he34 k)
                              (pow_nonneg (Real.exp_pos _).le k) (by norm_num))
                            (Real.exp_pos _).le
                  have hlhs : β * (((k : ℝ) + 1) * M) * Real.exp (β * (((k : ℝ) + 1) * M))
                        / ((1 / 2 : ℝ) * Real.exp thr)
                      = 14 * ρ * ((k : ℝ) + 1)
                        * Real.exp (β * (((k : ℝ) + 1) * M) - thr) := by
                    rw [show β * (((k : ℝ) + 1) * M) * Real.exp (β * (((k : ℝ) + 1) * M))
                          / ((1 / 2 : ℝ) * Real.exp thr)
                        = 2 * (β * (((k : ℝ) + 1) * M))
                          * (Real.exp (β * (((k : ℝ) + 1) * M)) / Real.exp thr) by ring,
                      hexp_diff, hβkM]; ring
                  rw [hlhs]
                  have hnn_c : 0 ≤ 14 * ρ * ((k : ℝ) + 1) := by positivity
                  calc 14 * ρ * ((k : ℝ) + 1) * Real.exp (β * (((k : ℝ) + 1) * M) - thr)
                      ≤ 14 * ρ * ((k : ℝ) + 1)
                          * ((4 / 3 : ℝ) * (1 / 2 : ℝ) ^ k * Real.exp (-(7 / 8 : ℝ) * a / M)) :=
                        mul_le_mul_of_nonneg_left hexp_bd hnn_c
                    _ = 14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
                          * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by ring
          have hsum_le4 : ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k ≤ 4 := by
            have hclosed : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k
                = 4 - (2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n := by
              intro n; induction n with
              | zero => norm_num
              | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; rw [pow_succ]; ring
            rw [hclosed N]
            linarith [show (0 : ℝ) ≤ (2 * (N : ℝ) + 4) * (1 / 2 : ℝ) ^ N by positivity]
          calc dynMeasure (⋃ k ∈ Finset.range N,
                  {ω : DynSpace H R | (k : ℝ) * M + a < raw' ω t - raw' ω (t - ((k : ℝ) + 1) * M)})
              ≤ ∑ k ∈ Finset.range N, dynMeasure {ω : DynSpace H R |
                  (k : ℝ) * M + a < raw' ω t - raw' ω (t - ((k : ℝ) + 1) * M)} :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (14 * ρ * (4 / 3)
                  * Real.exp (-(7 / 8 : ℝ) * a / M) * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) :=
                Finset.sum_le_sum hterm
            _ = ENNReal.ofReal (14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
                  * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
                rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), ← Finset.mul_sum]
            _ ≤ ENNReal.ofReal (75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hc : 0 ≤ 14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M) := by positivity
                calc 14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M)
                      * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k
                    ≤ 14 * ρ * (4 / 3) * Real.exp (-(7 / 8 : ℝ) * a / M) * 4 :=
                      mul_le_mul_of_nonneg_left hsum_le4 hc
                  _ ≤ 75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M) := by
                      have hnn : 0 ≤ ρ * Real.exp (-(7 / 8 : ℝ) * a / M) := by positivity
                      linarith
        exact (measure_mono hsub_fib).trans hgrid_le
    calc ∫⁻ θ_d, dynMeasure (Prod.mk θ_d ⁻¹' E_good) ∂dynHyperMeasure
        ≤ ∫⁻ _θ_d, ENNReal.ofReal (75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) ∂dynHyperMeasure :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := by
          rw [lintegral_const, measure_univ, mul_one]
  -- Combine all four pieces.
  calc condMeasure {q : DynHyperSpace H R × DynSpace H R |
          ∃ s ∈ Set.Icc (t - T_w) t, a < raw q.1 q.2 t - raw q.1 q.2 s - (t - s)}
      ≤ condMeasure (B_ld ×ˢ Set.univ) + condMeasure (B_m1 ×ˢ Set.univ)
          + condMeasure (B_m2 ×ˢ Set.univ) + condMeasure E_good := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal ((2 + lamSw * (T_w + M)) * Real.exp (-(z_ld ^ 2 / 2)))
          + ENNReal.ofReal ((2 + lamSw * (T_w + M)) * Real.exp (-(z_m1 ^ 2 / 2)))
          + ENNReal.ofReal ((2 + lamSw * (T_w + M)) * Real.exp (-(z_m2 ^ 2 / 2)))
          + ENNReal.ofReal (75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := by
        have hP : ∀ B : Set (DynHyperSpace H R),
            condMeasure (B ×ˢ Set.univ) = dynHyperMeasure B := fun B => by
          unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
        rw [hP, hP, hP]
        exact add_le_add (add_le_add (add_le_add hB_ld hB_m1) hB_m2) hE_good_le
    _ = ENNReal.ofReal ((2 + lamSw * (T_w + M))
            * (Real.exp (-(z_ld ^ 2 / 2)) + Real.exp (-(z_m1 ^ 2 / 2))
              + Real.exp (-(z_m2 ^ 2 / 2)))
          + 75 * ρ * Real.exp (-(7 / 8 : ℝ) * a / M)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end MultiRegimeWindow

/-! ## Section 2: 3-window multi-regime backlog & backlog+increment tail (ZERO `noSw`!) -/

section MultiRegimeBacklog

/-- **Multi-regime 3-window backlog + increment tail on `condMeasure` (ZERO `noSw` penalty!):**
splits `a < backlog raw t₀ + (raw (t₀ + W) - raw t₀)` (with rescaling factor `scale ≥ 1`, `W ≥ 0`,
`0 < T₀ ≤ T₁`, intermediate drift fraction `c ∈ (0, 1)`) into:
1. Recent window `s ∈ [t₀ - T₀, t₀]` (via time-rescaled `v ↦ raw (scale * v)` with sharp `ρ₀, M₀`),
2. Intermediate window `s ∈ [t₀ - T₁, t₀ - T₀]` (rescaled `(1 / (1 - c)) * raw` with large drift
   barrier `(c / (1 - c)) * T₀` and relaxed `ρ_mid, M_mid, z_mid`),
3. Far past `s ≤ t₀ - T₁` (zero-hypothesis dyadic Chebyshev `32 * ρ_unif * M_bar / T₁`). -/
theorem condMeasure_cox_multiRegime_backlog_add_inc_gt_le
    (swCoord : DynHyperCoord H R)
    (swVal : swCoord.1.Val → Cells) (hsw_m : Measurable swVal)
    (hsw_law : (hyperCoordLaw swCoord.1).map swVal = cellsLaw 1 (Measure.dirac (1 : ℝ)))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : DynHyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : DynHyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ_d m, Continuous (rate₁ θ_d m)) (hcont₂ : ∀ θ_d m, Continuous (rate₂ θ_d m))
    (hnn₁ : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u) (hnn₂ : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u)
    (hbdd₁ : ∀ θ_d m u, rate₁ θ_d m u ≤ M₁ θ_d m) (hbdd₂ : ∀ θ_d m u, rate₂ θ_d m u ≤ M₂ θ_d m)
    (hm₁ : ∀ θ_d m, 0 ≤ mean₁ θ_d m) (hm₂ : ∀ θ_d m, 0 ≤ mean₂ θ_d m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {ρ_unif M_bar : ℝ} (hρu0 : 0 ≤ ρ_unif) (hρu4 : ρ_unif ≤ 1 / 4) (hMbar : 0 ≤ M_bar)
    (hload_unif : ∀ θ_d m u, mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_unif)
    (P_m : DynHyperCoord H R → Prop) [DecidablePred P_m]
    (hsw_no_m : ∀ (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val),
      pausedPath (swVal ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm
          (u, v) swCoord))
        = pausedPath (swVal ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm
          (u', v) swCoord)))
    (hmean_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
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
    (pLd pM1 pM2 : ℤ → DynHyperCoord H R)
    (vLd : ∀ m, (pLd m).1.Val → ℝ) (vM1 : ∀ m, (pM1 m).1.Val → ℝ) (vM2 : ∀ m, (pM2 m).1.Val → ℝ)
    (hvLd_m : ∀ m, Measurable (vLd m)) (hvM1_m : ∀ m, Measurable (vM1 m))
    (hvM2_m : ∀ m, Measurable (vM2 m))
    (hdisjLd : ∀ m, pLd m ≠ swCoord) (hdisjM1 : ∀ m, pM1 m ≠ swCoord)
    (hdisjM2 : ∀ m, pM2 m ≠ swCoord)
    (hLd_law : ∀ m, (hyperCoordLaw (pLd m).1).map (vLd m) = gaussianReal 0 1)
    (hM1_law : ∀ m, (hyperCoordLaw (pM1 m).1).map (vM1 m) = gaussianReal 0 1)
    (hM2_law : ∀ m, (hyperCoordLaw (pM2 m).1).map (vM2 m) = gaussianReal 0 1)
    {t₀ W scale T₀ T₁ c_dr a : ℝ}
    (hW : 0 ≤ W) (hscale : 1 ≤ scale) (hT₀ : 0 < T₀) (hT₀₁ : T₀ ≤ T₁)
    (hc0 : 0 < c_dr) (hc1 : c_dr < 1)
    {ρ₀ M₀ zLd₀ zM1₀ zM2₀ ρ_mid M_mid zLd_mid zM1_mid zM2_mid : ℝ}
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀64 : scale * ρ₀ ≤ 1 / 64) (hM₀ : 0 < M₀)
    (ha₀ : 8 / 7 * M₀ ≤ a - W / scale) (hzLd₀ : 0 ≤ zLd₀) (hzM1₀ : 0 ≤ zM1₀) (hzM2₀ : 0 ≤ zM2₀)
    (hload₀ : ∀ θ_d m u, vLd m (θ_d (pLd m)) ≤ zLd₀ →
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ₀)
    (hmean1₀ : ∀ θ_d m, vM1 m (θ_d (pM1 m)) ≤ zM1₀ → mean₁ θ_d m ≤ M₀)
    (hmean2₀ : ∀ θ_d m, vM2 m (θ_d (pM2 m)) ≤ zM2₀ → mean₂ θ_d m ≤ M₀)
    (hρm0 : 0 ≤ ρ_mid) (hρm64 : ρ_mid / (1 - c_dr) ≤ 1 / 64) (hMm : 0 < M_mid)
    (ha_mid : 8 / 7 * (M_mid / (1 - c_dr)) ≤ c_dr / (1 - c_dr) * T₀)
    (hzLd_m : 0 ≤ zLd_mid) (hzM1_m : 0 ≤ zM1_mid) (hzM2_m : 0 ≤ zM2_mid)
    (hload_m : ∀ θ_d m u, vLd m (θ_d (pLd m)) ≤ zLd_mid →
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_mid)
    (hmean1_m : ∀ θ_d m, vM1 m (θ_d (pM1 m)) ≤ zM1_mid → mean₁ θ_d m ≤ M_mid)
    (hmean2_m : ∀ θ_d m, vM2 m (θ_d (pM2 m)) ≤ zM2_mid → mean₂ θ_d m ≤ M_mid)
    (hraw_meas : ∀ s : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (pausedPath (swVal (q.1 swCoord))) lamSw (rate₁ q.1) (rate₂ q.1)
          (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s) :
    let sw : DynHyperSpace H R → Time → ℝ := fun θ_d => pausedPath (swVal (θ_d swCoord))
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2) ∧ a < backlog (raw q.1 q.2) t₀ + (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀)}
      ≤ ENNReal.ofReal (
          (2 + lamSw * (T₀ + W + scale * M₀))
            * (Real.exp (-(zLd₀ ^ 2 / 2)) + Real.exp (-(zM1₀ ^ 2 / 2))
              + Real.exp (-(zM2₀ ^ 2 / 2)))
          + 75 * (scale * ρ₀) * Real.exp (-(7 / 8 : ℝ) * (a - W / scale) / M₀)
          + (2 + lamSw * (T₁ + M_mid / (1 - c_dr)))
            * (Real.exp (-(zLd_mid ^ 2 / 2)) + Real.exp (-(zM1_mid ^ 2 / 2))
              + Real.exp (-(zM2_mid ^ 2 / 2)))
          + 75 * (ρ_mid / (1 - c_dr)) * Real.exp (-(7 / 8 : ℝ) * (c_dr * T₀) / M_mid)
          + 32 * ρ_unif * M_bar / T₁) := by
  intro sw raw
  have hscale_pos : 0 < scale := by linarith
  have h1c_pos : 0 < 1 - c_dr := sub_pos.mpr hc1
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le hT₀ hT₀₁
  -- Deterministic 3-way split of `a < backlog t₀ + (raw (t₀ + W) - raw t₀)`.
  -- On `s ∈ [t₀ - T₀, t₀]`, `a < raw (t₀ + W) - raw s - (t₀ - s)` implies
  -- `a - W / scale < raw (t₀ + W) - raw s - (t₀ + W - s) / scale`.
  let E_rec : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | ∃ s ∈ Set.Icc ((t₀ + W) / scale - (T₀ + W) / scale) ((t₀ + W) / scale),
      a - W / scale < raw q.1 q.2 (scale * ((t₀ + W) / scale))
        - raw q.1 q.2 (scale * s) - ((t₀ + W) / scale - s)}
  let E_mid : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | ∃ s ∈ Set.Icc (t₀ - T₁) t₀,
      c_dr / (1 - c_dr) * T₀ < (1 / (1 - c_dr)) * (raw q.1 q.2 t₀ - raw q.1 q.2 s) - (t₀ - s)}
  let E_past : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | ∃ s : Time, s ≤ t₀ - T₁ ∧ 0 < raw q.1 q.2 t₀ - raw q.1 q.2 s - (t₀ - s)}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2) ∧ a < backlog (raw q.1 q.2) t₀ + (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀)}
      ⊆ E_rec ∪ E_mid ∪ E_past := by
    intro q ⟨htame, hgt⟩
    have ha_pos : 0 < a := by
      have h1 : 0 < a - W / scale := by linarith
      have h2 : 0 ≤ W / scale := div_nonneg hW hscale_pos.le
      linarith
    have hraw_mono : Monotone (raw q.1 q.2) :=
      switchedCoxRaw_monotone (pausedPath_zero _) (pausedPath_monotone _) hlam
        (hcont₁ q.1) (hcont₂ q.1) (hnn₁ q.1) (hnn₂ q.1) (hbdd₁ q.1) (hbdd₂ q.1)
        (hm₁ q.1) (hm₂ q.1) (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
    -- Check whether `∃ s ≤ t₀ - T₁` or `∃ s ∈ [t₀ - T₁, t₀ - T₀]` has positive surplus.
    by_cases hpast : q ∈ E_past
    · exact Or.inr hpast
    by_cases hmid_ex :
        ∃ s ∈ Set.Icc (t₀ - T₁) (t₀ - T₀), 0 < raw q.1 q.2 t₀ - raw q.1 q.2 s - (t₀ - s)
    · left; right
      rcases hmid_ex with ⟨s, hs, hspos⟩
      refine ⟨s, ⟨hs.1, by linarith [hs.2]⟩, ?_⟩
      have hts_ge : T₀ ≤ t₀ - s := by linarith [hs.2]
      have hmul : (1 - c_dr) * (t₀ - s) + c_dr * T₀ ≤ t₀ - s := by nlinarith
      have hlt : c_dr * T₀ < (raw q.1 q.2 t₀ - raw q.1 q.2 s) - (1 - c_dr) * (t₀ - s) := by linarith
      have hdiv := div_lt_div_of_pos_right hlt h1c_pos
      have hrhs : ((raw q.1 q.2 t₀ - raw q.1 q.2 s) - (1 - c_dr) * (t₀ - s)) / (1 - c_dr)
          = 1 / (1 - c_dr) * (raw q.1 q.2 t₀ - raw q.1 q.2 s) - (t₀ - s) := by
        field_simp [h1c_pos.ne']
      have hlhs : c_dr * T₀ / (1 - c_dr) = c_dr / (1 - c_dr) * T₀ := by ring
      linarith
    · -- Otherwise, `backlog t₀` is achieved on `[t₀ - T₀, t₀]` (surplus `≤ 0` past `t₀ - T₀`).
      left; left
      simp only [E_past, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hpast
      push Not at hmid_ex
      have hle_zero_past : ∀ s ≤ t₀ - T₀, raw q.1 q.2 t₀ - raw q.1 q.2 s - (t₀ - s) ≤ 0 := by
        intro s hs
        by_cases h1 : s ≤ t₀ - T₁
        · exact hpast s h1
        · exact hmid_ex s ⟨by linarith, hs⟩
      -- By `isBacklog_backlog`, `backlog t₀` is `sSup {raw t₀ - raw s - (t₀ - s) | s ≤ t₀}`.
      have hbl_lt : ∃ s ∈ Set.Icc (t₀ - T₀) t₀,
          a < (raw q.1 q.2 t₀ - raw q.1 q.2 s - (t₀ - s))
            + (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀) := by
        by_contra hall
        push Not at hall
        have hbl_le : backlog (raw q.1 q.2) t₀ ≤ a - (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀) := by
          have hbnd : ∀ s ≤ t₀,
              raw q.1 q.2 t₀ - raw q.1 q.2 s - (t₀ - s)
                ≤ a - (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀) := fun s hs => by
            by_cases hrec : t₀ - T₀ ≤ s
            · linarith [hall s ⟨hrec, hs⟩]
            · have hle0 := hle_zero_past s (by linarith)
              -- If `raw (t₀ + W) - raw t₀ > a`, pick `s = t₀` in `hall`!
              have hinc := hall t₀ ⟨by linarith, le_rfl⟩
              simp only [sub_self, zero_add] at hinc
              linarith
          exact (isBacklog_backlog htame hraw_mono t₀).2 fun _ ⟨s, hs, hEq⟩ => hEq.symm ▸ hbnd s hs
        linarith
      rcases hbl_lt with ⟨s, hs, hlt⟩
      refine ⟨s / scale, ⟨?_, ?_⟩, ?_⟩
      · have h1 : (t₀ + W) / scale - (T₀ + W) / scale = (t₀ - T₀) / scale := by
          rw [← sub_div]; congr 1; ring
        rw [h1]; exact div_le_div_of_nonneg_right hs.1 hscale_pos.le
      · exact div_le_div_of_nonneg_right (by linarith [hs.2]) hscale_pos.le
      · rw [mul_div_cancel₀ _ hscale_pos.ne', mul_div_cancel₀ _ hscale_pos.ne']
        have hts_nn : 0 ≤ t₀ - s := sub_nonneg.mpr hs.2
        have hdiv_le : (t₀ - s) / scale ≤ t₀ - s := div_le_self hts_nn hscale
        have hdiff : (t₀ + W) / scale - s / scale = (t₀ - s) / scale + W / scale := by ring
        rw [hdiff]; linarith
  -- 1. Bound `condMeasure E_rec` via time-rescaled `condMeasure_cox_multiRegime_window_le`.
  have hE_rec : condMeasure E_rec
      ≤ ENNReal.ofReal ((2 + lamSw * (T₀ + W + scale * M₀))
            * (Real.exp (-(zLd₀ ^ 2 / 2)) + Real.exp (-(zM1₀ ^ 2 / 2))
              + Real.exp (-(zM2₀ ^ 2 / 2)))
          + 75 * (scale * ρ₀) * Real.exp (-(7 / 8 : ℝ) * (a - W / scale) / M₀)) := by
    let rate₁_s : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m v => scale * rate₁ θ_d m (scale * v)
    let rate₂_s : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m v => scale * rate₂ θ_d m (scale * v)
    have hcum_s : ∀ (θ_d : DynHyperSpace H R) (r : ℤ → Time → ℝ) (m : ℤ) (v : Time),
        regimeCumIntensity (sw θ_d) (scale * lamSw) (fun m' u => scale * r m' (scale * u)) m v
          = regimeCumIntensity (sw θ_d) lamSw r m (scale * v) := fun θ_d r m v => by
      unfold regimeCumIntensity regimeIdx
      have hsub_int := intervalIntegral.integral_comp_mul_left
        (f := fun u => if ⌊sw θ_d (lamSw * u)⌋ = m then r m u else 0)
        (a := (0 : ℝ)) (b := v) (c := scale)
      simp only [mul_zero, smul_eq_mul] at hsub_int
      have hlhs : (∫ u in (0 : ℝ)..v,
            if ⌊sw θ_d (scale * lamSw * u)⌋ = m then scale * r m (scale * u) else 0)
          = scale * ∫ u in (0 : ℝ)..v,
            if ⌊sw θ_d (lamSw * (scale * u))⌋ = m then r m (scale * u) else 0 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [show scale * lamSw * u = lamSw * (scale * u) by ring]
        split_ifs <;> ring
      rw [hlhs, show scale * (∫ u in (0 : ℝ)..v,
            if ⌊sw θ_d (lamSw * (scale * u))⌋ = m then r m (scale * u) else 0)
          = scale * (scale⁻¹ * ∫ u in (0 : ℝ)..(scale * v),
            if ⌊sw θ_d (lamSw * u)⌋ = m then r m u else 0) by rw [hsub_int hscale_pos.ne'],
        ← mul_assoc, mul_inv_cancel₀ hscale_pos.ne', one_mul]
    have hraw_s : ∀ θ_d ω v,
        switchedCoxRaw (sw θ_d) (scale * lamSw) (rate₁_s θ_d) (rate₂_s θ_d)
            (mean₁ θ_d) (mean₂ θ_d)
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) v
          = raw θ_d ω (scale * v) := fun θ_d ω v => by
      unfold switchedCoxRaw raw
      have hreg : regimeIdx (sw θ_d) (scale * lamSw) v = regimeIdx (sw θ_d) lamSw (scale * v) := by
        unfold regimeIdx; congr 2; ring
      rw [hreg]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hcum_s θ_d (rate₁ θ_d) m v, hcum_s θ_d (rate₂ θ_d) m v]
    have hwin := condMeasure_cox_multiRegime_window_le swCoord swVal hsw_m hsw_law
      (lamSw := scale * lamSw) (mul_nonneg hscale_pos.le hlam)
      (rate₁ := rate₁_s) (rate₂ := rate₂_s) (mean₁ := mean₁) (mean₂ := mean₂)
      (M₁ := fun θ_d m => scale * M₁ θ_d m) (M₂ := fun θ_d m => scale * M₂ θ_d m)
      (fun θ_d m => continuous_const.mul ((hcont₁ θ_d m).comp (continuous_const.mul continuous_id)))
      (fun θ_d m => continuous_const.mul ((hcont₂ θ_d m).comp (continuous_const.mul continuous_id)))
      (fun θ_d m u => mul_nonneg hscale_pos.le (hnn₁ θ_d m _))
      (fun θ_d m u => mul_nonneg hscale_pos.le (hnn₂ θ_d m _))
      (fun θ_d m u => mul_le_mul_of_nonneg_left (hbdd₁ θ_d m _) hscale_pos.le)
      (fun θ_d m u => mul_le_mul_of_nonneg_left (hbdd₂ θ_d m _) hscale_pos.le)
      hm₁ hm₂ hind hlaw₁ hlaw₂ pLd pM1 pM2 vLd vM1 vM2 hvLd_m hvM1_m hvM2_m
      hdisjLd hdisjM1 hdisjM2 hLd_law hM1_law hM2_law
      (t := (t₀ + W) / scale) (T_w := (T₀ + W) / scale) (M := M₀) (ρ := scale * ρ₀)
      (a := a - W / scale) (z_ld := zLd₀) (z_m1 := zM1₀) (z_m2 := zM2₀)
      (div_nonneg (by linarith) hscale_pos.le) hM₀ (mul_nonneg hscale_pos.le hρ₀0) hρ₀64
      ha₀ hzLd₀ hzM1₀ hzM2₀
      (fun θ_d m u hz => by
        dsimp only [rate₁_s, rate₂_s]
        have h := hload₀ θ_d m (scale * u) hz
        nlinarith)
      hmean1₀ hmean2₀
      (fun s => by
        have hfun : (fun q : DynHyperSpace H R × DynSpace H R =>
            switchedCoxRaw (pausedPath (swVal (q.1 swCoord))) (scale * lamSw) (rate₁_s q.1)
              (rate₂_s q.1) (mean₁ q.1) (mean₂ q.1)
              (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s)
            = fun q => raw q.1 q.2 (scale * s) := funext fun q => hraw_s q.1 q.2 s
        rw [hfun]; exact hraw_meas (scale * s))
    refine (measure_mono fun q hq => ?_).trans (hwin.trans_eq ?_)
    · rcases hq with ⟨s, hs, hlt⟩
      refine ⟨s, hs, ?_⟩
      change a - W / scale < switchedCoxRaw (sw q.1) (scale * lamSw) (rate₁_s q.1) (rate₂_s q.1)
          (mean₁ q.1) (mean₂ q.1) (fun m => pausedPath (cell₁ q.2 m))
          (fun m => pausedPath (cell₂ q.2 m)) ((t₀ + W) / scale)
        - switchedCoxRaw (sw q.1) (scale * lamSw) (rate₁_s q.1) (rate₂_s q.1)
          (mean₁ q.1) (mean₂ q.1) (fun m => pausedPath (cell₁ q.2 m))
          (fun m => pausedPath (cell₂ q.2 m)) s
        - ((t₀ + W) / scale - s)
      rw [hraw_s q.1 q.2 ((t₀ + W) / scale), hraw_s q.1 q.2 s]
      exact hlt
    · congr 1
      have h1 : scale * lamSw * ((T₀ + W) / scale + M₀) = lamSw * (T₀ + W + scale * M₀) := by
        field_simp [hscale_pos.ne']
      rw [h1]
  -- 2. Bound `condMeasure E_mid` via `(1 / (1 - c_dr))`-scaled multi-regime window bound.
  have hE_mid : condMeasure E_mid
      ≤ ENNReal.ofReal ((2 + lamSw * (T₁ + M_mid / (1 - c_dr)))
            * (Real.exp (-(zLd_mid ^ 2 / 2)) + Real.exp (-(zM1_mid ^ 2 / 2))
              + Real.exp (-(zM2_mid ^ 2 / 2)))
          + 75 * (ρ_mid / (1 - c_dr)) * Real.exp (-(7 / 8 : ℝ) * (c_dr * T₀) / M_mid)) := by
    let αc : ℝ := 1 / (1 - c_dr)
    have hαc_pos : 0 < αc := div_pos one_pos h1c_pos
    let mean₁_c : DynHyperSpace H R → ℤ → ℝ := fun θ_d m => αc * mean₁ θ_d m
    let mean₂_c : DynHyperSpace H R → ℤ → ℝ := fun θ_d m => αc * mean₂ θ_d m
    have hraw_c : ∀ θ_d ω s,
        switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁_c θ_d) (mean₂_c θ_d)
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) s
          = αc * raw θ_d ω s := fun θ_d ω s => by
      dsimp only [switchedCoxRaw, raw, mean₁_c, mean₂_c]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hwin := condMeasure_cox_multiRegime_window_le swCoord swVal hsw_m hsw_law hlam
      hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (fun θ_d m => mul_nonneg hαc_pos.le (hm₁ θ_d m))
      (fun θ_d m => mul_nonneg hαc_pos.le (hm₂ θ_d m))
      hind hlaw₁ hlaw₂ pLd pM1 pM2 vLd vM1 vM2 hvLd_m hvM1_m hvM2_m
      hdisjLd hdisjM1 hdisjM2 hLd_law hM1_law hM2_law
      (t := t₀) (T_w := T₁) (M := M_mid / (1 - c_dr)) (ρ := ρ_mid / (1 - c_dr))
      (a := c_dr / (1 - c_dr) * T₀) (z_ld := zLd_mid) (z_m1 := zM1_mid) (z_m2 := zM2_mid)
      hT₁_pos.le (div_pos hMm h1c_pos) (div_nonneg hρm0 h1c_pos.le) hρm64
      ha_mid hzLd_m hzM1_m hzM2_m
      (fun θ_d m u hz => by
        dsimp only [mean₁_c, mean₂_c, αc]
        have h := hload_m θ_d m u hz
        have h1 : 1 / (1 - c_dr) * mean₁ θ_d m * rate₁ θ_d m u
              + 1 / (1 - c_dr) * mean₂ θ_d m * rate₂ θ_d m u
            = (mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u) / (1 - c_dr) := by ring
        rw [h1]; exact div_le_div_of_nonneg_right h h1c_pos.le)
      (fun θ_d m hz => by
        dsimp only [mean₁_c, αc]
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hmean1_m θ_d m hz) h1c_pos.le)
      (fun θ_d m hz => by
        dsimp only [mean₂_c, αc]
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hmean2_m θ_d m hz) h1c_pos.le)
      (fun s => by
        have hfun : (fun q : DynHyperSpace H R × DynSpace H R =>
            switchedCoxRaw (pausedPath (swVal (q.1 swCoord))) lamSw (rate₁ q.1) (rate₂ q.1)
              (mean₁_c q.1) (mean₂_c q.1)
              (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s)
            = fun q => αc * raw q.1 q.2 s := funext fun q => hraw_c q.1 q.2 s
        rw [hfun]; exact measurable_const.mul (hraw_meas s))
    refine (measure_mono fun q hq => ?_).trans (hwin.trans_eq ?_)
    · rcases hq with ⟨s, hs, hlt⟩
      refine ⟨s, hs, ?_⟩
      change c_dr / (1 - c_dr) * T₀ < switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1)
          (mean₁_c q.1) (mean₂_c q.1) (fun m => pausedPath (cell₁ q.2 m))
          (fun m => pausedPath (cell₂ q.2 m)) t₀
        - switchedCoxRaw (sw q.1) lamSw (rate₁ q.1) (rate₂ q.1)
          (mean₁_c q.1) (mean₂_c q.1) (fun m => pausedPath (cell₁ q.2 m))
          (fun m => pausedPath (cell₂ q.2 m)) s
        - (t₀ - s)
      rw [hraw_c q.1 q.2 t₀, hraw_c q.1 q.2 s, ← mul_sub]
      exact hlt
    · congr 1
      have harg : -(7 / 8 : ℝ) * (c_dr / (1 - c_dr) * T₀) / (M_mid / (1 - c_dr))
          = -(7 / 8 : ℝ) * (c_dr * T₀) / M_mid := by
        field_simp [h1c_pos.ne', hMm.ne']
      rw [harg]
  -- 3. Bound `condMeasure E_past` via `condMeasure_cox_past_sup_pos_le`.
  have hE_past : condMeasure E_past ≤ ENNReal.ofReal (32 * ρ_unif * M_bar / T₁) :=
    condMeasure_cox_past_sup_pos_le (sw := sw)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _) hlam
      hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂
      hρu0 hρu4 hMbar hload_unif P_m hsw_no_m hmean_only_m hmean_meas hmean_int
      (fun s t => (hraw_meas t).sub (hraw_meas s)) hT₁_pos
  -- Combine all three pieces.
  calc condMeasure _
      ≤ condMeasure E_rec + condMeasure E_mid + condMeasure E_past :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ + ENNReal.ofReal _ :=
        add_le_add (add_le_add hE_rec hE_mid) hE_past
    _ = ENNReal.ofReal _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Specialization `W = 0, scale = 1`: multi-regime backlog tail `backlog raw t₀ > a`
(ZERO `noSw` penalty!). -/
theorem condMeasure_cox_multiRegime_backlog_gt_le
    (swCoord : DynHyperCoord H R)
    (swVal : swCoord.1.Val → Cells) (hsw_m : Measurable swVal)
    (hsw_law : (hyperCoordLaw swCoord.1).map swVal = cellsLaw 1 (Measure.dirac (1 : ℝ)))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : DynHyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : DynHyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ_d m, Continuous (rate₁ θ_d m)) (hcont₂ : ∀ θ_d m, Continuous (rate₂ θ_d m))
    (hnn₁ : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u) (hnn₂ : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u)
    (hbdd₁ : ∀ θ_d m u, rate₁ θ_d m u ≤ M₁ θ_d m) (hbdd₂ : ∀ θ_d m u, rate₂ θ_d m u ≤ M₂ θ_d m)
    (hm₁ : ∀ θ_d m, 0 ≤ mean₁ θ_d m) (hm₂ : ∀ θ_d m, 0 ≤ mean₂ θ_d m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {ρ_unif M_bar : ℝ} (hρu0 : 0 ≤ ρ_unif) (hρu4 : ρ_unif ≤ 1 / 4) (hMbar : 0 ≤ M_bar)
    (hload_unif : ∀ θ_d m u, mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_unif)
    (P_m : DynHyperCoord H R → Prop) [DecidablePred P_m]
    (hsw_no_m : ∀ (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val),
      pausedPath (swVal ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm
          (u, v) swCoord))
        = pausedPath (swVal ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm
          (u', v) swCoord)))
    (hmean_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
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
    (pLd pM1 pM2 : ℤ → DynHyperCoord H R)
    (vLd : ∀ m, (pLd m).1.Val → ℝ) (vM1 : ∀ m, (pM1 m).1.Val → ℝ) (vM2 : ∀ m, (pM2 m).1.Val → ℝ)
    (hvLd_m : ∀ m, Measurable (vLd m)) (hvM1_m : ∀ m, Measurable (vM1 m))
    (hvM2_m : ∀ m, Measurable (vM2 m))
    (hdisjLd : ∀ m, pLd m ≠ swCoord) (hdisjM1 : ∀ m, pM1 m ≠ swCoord)
    (hdisjM2 : ∀ m, pM2 m ≠ swCoord)
    (hLd_law : ∀ m, (hyperCoordLaw (pLd m).1).map (vLd m) = gaussianReal 0 1)
    (hM1_law : ∀ m, (hyperCoordLaw (pM1 m).1).map (vM1 m) = gaussianReal 0 1)
    (hM2_law : ∀ m, (hyperCoordLaw (pM2 m).1).map (vM2 m) = gaussianReal 0 1)
    {t₀ T₀ T₁ c_dr a : ℝ}
    (hT₀ : 0 < T₀) (hT₀₁ : T₀ ≤ T₁) (hc0 : 0 < c_dr) (hc1 : c_dr < 1)
    {ρ₀ M₀ zLd₀ zM1₀ zM2₀ ρ_mid M_mid zLd_mid zM1_mid zM2_mid : ℝ}
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀64 : ρ₀ ≤ 1 / 64) (hM₀ : 0 < M₀)
    (ha₀ : 8 / 7 * M₀ ≤ a) (hzLd₀ : 0 ≤ zLd₀) (hzM1₀ : 0 ≤ zM1₀) (hzM2₀ : 0 ≤ zM2₀)
    (hload₀ : ∀ θ_d m u, vLd m (θ_d (pLd m)) ≤ zLd₀ →
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ₀)
    (hmean1₀ : ∀ θ_d m, vM1 m (θ_d (pM1 m)) ≤ zM1₀ → mean₁ θ_d m ≤ M₀)
    (hmean2₀ : ∀ θ_d m, vM2 m (θ_d (pM2 m)) ≤ zM2₀ → mean₂ θ_d m ≤ M₀)
    (hρm0 : 0 ≤ ρ_mid) (hρm64 : ρ_mid / (1 - c_dr) ≤ 1 / 64) (hMm : 0 < M_mid)
    (ha_mid : 8 / 7 * (M_mid / (1 - c_dr)) ≤ c_dr / (1 - c_dr) * T₀)
    (hzLd_m : 0 ≤ zLd_mid) (hzM1_m : 0 ≤ zM1_mid) (hzM2_m : 0 ≤ zM2_mid)
    (hload_m : ∀ θ_d m u, vLd m (θ_d (pLd m)) ≤ zLd_mid →
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_mid)
    (hmean1_m : ∀ θ_d m, vM1 m (θ_d (pM1 m)) ≤ zM1_mid → mean₁ θ_d m ≤ M_mid)
    (hmean2_m : ∀ θ_d m, vM2 m (θ_d (pM2 m)) ≤ zM2_mid → mean₂ θ_d m ≤ M_mid)
    (hraw_meas : ∀ s : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (pausedPath (swVal (q.1 swCoord))) lamSw (rate₁ q.1) (rate₂ q.1)
          (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s) :
    let sw : DynHyperSpace H R → Time → ℝ := fun θ_d => pausedPath (swVal (θ_d swCoord))
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2) ∧ a < backlog (raw q.1 q.2) t₀}
      ≤ ENNReal.ofReal (
          (2 + lamSw * (T₀ + M₀))
            * (Real.exp (-(zLd₀ ^ 2 / 2)) + Real.exp (-(zM1₀ ^ 2 / 2))
              + Real.exp (-(zM2₀ ^ 2 / 2)))
          + 75 * ρ₀ * Real.exp (-(7 / 8 : ℝ) * a / M₀)
          + (2 + lamSw * (T₁ + M_mid / (1 - c_dr)))
            * (Real.exp (-(zLd_mid ^ 2 / 2)) + Real.exp (-(zM1_mid ^ 2 / 2))
              + Real.exp (-(zM2_mid ^ 2 / 2)))
          + 75 * (ρ_mid / (1 - c_dr)) * Real.exp (-(7 / 8 : ℝ) * (c_dr * T₀) / M_mid)
          + 32 * ρ_unif * M_bar / T₁) := by
  have h := condMeasure_cox_multiRegime_backlog_add_inc_gt_le swCoord swVal hsw_m hsw_law hlam
    hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂
    hρu0 hρu4 hMbar hload_unif P_m hsw_no_m hmean_only_m hmean_meas hmean_int
    pLd pM1 pM2 vLd vM1 vM2 hvLd_m hvM1_m hvM2_m hdisjLd hdisjM1 hdisjM2
    hLd_law hM1_law hM2_law (t₀ := t₀) (W := 0) (scale := 1) le_rfl le_rfl hT₀ hT₀₁ hc0 hc1
    hρ₀0 (by simpa only [one_mul] using hρ₀64) hM₀ (by simpa only [zero_div, sub_zero] using ha₀)
    hzLd₀ hzM1₀ hzM2₀ hload₀ hmean1₀ hmean2₀
    hρm0 hρm64 hMm ha_mid hzLd_m hzM1_m hzM2_m hload_m hmean1_m hmean2_m hraw_meas
  simpa only [add_zero, sub_self, zero_div, sub_zero, one_mul] using h

end MultiRegimeBacklog

/-! ## Section 3: Multi-regime `k`-slot jump bound & ARQ escape (ZERO `noSw`!) -/

section MultiRegimeArqEscape

/-- **Fiberwise multi-regime `k`-slot jump bound:** across ARBITRARY regime switches on
`[t₀, t₀ + N * h]`, if every visited regime `m ∈ Icc m_lo m_hi` has `μ_min ≤ mean₁ m, mean₂ m`
and `mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ_θ`, then the `dynMeasure` probability that at
least `k` of the `N` slots of width `h` experience a jump is at most
`(N * h * ρ_θ / μ_min) ^ k / k!`. -/
theorem switchedCoxRaw_multiRegime_k_slots_le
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
    {N k : ℕ}
    (hm_ge : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw t₀)
        (regimeIdx sw lamSw (t₀ + (N : ℝ) * h)),
      μ_min ≤ mean₁ m ∧ μ_min ≤ mean₂ m)
    (hload : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw t₀)
        (regimeIdx sw lamSw (t₀ + (N : ℝ) * h)), ∀ u,
      mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ_θ) :
    let raw : DynSpace H R → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    dynMeasure {ω : DynSpace H R |
        ∃ S ∈ (Finset.range N).powersetCard k,
          ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)}
      ≤ ENNReal.ofReal (((N : ℝ) * h * ρ_θ / μ_min) ^ k / (k.factorial : ℝ)) := by
  classical
  intro raw
  set I_reg : Finset ℤ := Finset.Icc (regimeIdx sw lamSw t₀)
    (regimeIdx sw lamSw (t₀ + (N : ℝ) * h))
  set P_idx : Finset (Fin 2 × ℤ) := (Finset.univ : Finset (Fin 2)) ×ˢ I_reg
  let aOf : (Fin 2 × ℤ) → Fin (N + 1) → ℝ := fun p j =>
    regimeCumIntensity sw lamSw (if p.1 = 0 then rate₁ else rate₂) p.2 (t₀ + (j.1 : ℝ) * h)
  have ha_mono : ∀ p : Fin 2 × ℤ, Monotone (aOf p) := fun ⟨ph, m⟩ i j hij => by
    fin_cases ph
    · exact regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
        (by nlinarith [Nat.cast_le (α := ℝ).mpr hij])
    · exact regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
        (by nlinarith [Nat.cast_le (α := ℝ).mpr hij])
  have hΔ_nn : ∀ p (j : Fin N), 0 ≤ aOf p j.succ - aOf p j.castSucc := fun p j =>
    sub_nonneg.mpr (ha_mono p (Fin.castSucc_lt_succ).le)
  -- Per-slot total intensity across all `(ph, m) ∈ P_idx` is `≤ h * ρ_θ / μ_min`.
  have hslot_sum : ∀ j : Fin N,
      ∑ p ∈ P_idx, (aOf p j.succ - aOf p j.castSucc) ≤ h * ρ_θ / μ_min := fun j => by
    let s₀ : Time := t₀ + (j.1 : ℝ) * h
    let s₁ : Time := t₀ + ((j.1 + 1 : ℕ) : ℝ) * h
    have hs_le : s₀ ≤ s₁ := by dsimp only [s₀, s₁]; push_cast; nlinarith
    have hsum_eq : ∑ p ∈ P_idx, (aOf p j.succ - aOf p j.castSucc)
        = ∑ m ∈ I_reg,
            ((∫ u in s₀..s₁, if regimeIdx sw lamSw u = m then rate₁ m u else 0)
              + (∫ u in s₀..s₁, if regimeIdx sw lamSw u = m then rate₂ m u else 0)) := by
      dsimp only [P_idx]
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.sum_univ_two]
      dsimp only [aOf]
      simp only [Fin.val_succ, Fin.val_castSucc, ↓reduceIte, Fin.isValue, one_ne_zero]
      rw [regimeCumIntensity_sub hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) s₀ s₁,
        regimeCumIntensity_sub hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) s₀ s₁]
    rw [hsum_eq]
    have hint : ∀ m ∈ I_reg, IntervalIntegrable
        (fun u => (if regimeIdx sw lamSw u = m then rate₁ m u else 0)
          + (if regimeIdx sw lamSw u = m then rate₂ m u else 0)) volume s₀ s₁ := fun m _ =>
      (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) s₀ s₁).add
        (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) s₀ s₁)
    have hmerge : (∑ m ∈ I_reg,
          ((∫ u in s₀..s₁, if regimeIdx sw lamSw u = m then rate₁ m u else 0)
            + (∫ u in s₀..s₁, if regimeIdx sw lamSw u = m then rate₂ m u else 0)))
        = ∫ u in s₀..s₁, ∑ m ∈ I_reg,
            ((if regimeIdx sw lamSw u = m then rate₁ m u else 0)
              + (if regimeIdx sw lamSw u = m then rate₂ m u else 0)) := by
      have h1 : (∑ m ∈ I_reg,
            ((∫ u in s₀..s₁, if regimeIdx sw lamSw u = m then rate₁ m u else 0)
              + (∫ u in s₀..s₁, if regimeIdx sw lamSw u = m then rate₂ m u else 0)))
          = ∑ m ∈ I_reg, ∫ u in s₀..s₁,
              ((if regimeIdx sw lamSw u = m then rate₁ m u else 0)
                + (if regimeIdx sw lamSw u = m then rate₂ m u else 0)) :=
        Finset.sum_congr rfl fun m _ =>
          (intervalIntegral.integral_add
            (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) s₀ s₁)
            (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) s₀ s₁)).symm
      rw [h1, ← intervalIntegral.integral_finsetSum hint]
    rw [hmerge]
    have hpt : ∀ u ∈ Set.Icc s₀ s₁,
        (∑ m ∈ I_reg, ((if regimeIdx sw lamSw u = m then rate₁ m u else 0)
            + (if regimeIdx sw lamSw u = m then rate₂ m u else 0)))
          ≤ ρ_θ / μ_min := fun u hu => by
      have hm_u : regimeIdx sw lamSw u ∈ I_reg := by
        refine Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam ?_, regimeIdx_mono hswm hlam ?_⟩
        · have : t₀ ≤ s₀ := by dsimp only [s₀]; nlinarith [Nat.cast_nonneg (α := ℝ) j.1]
          linarith [hu.1]
        · have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.2
          have : s₁ ≤ t₀ + (N : ℝ) * h := by dsimp only [s₁]; nlinarith
          linarith [hu.2]
      have hsum_single : (∑ m ∈ I_reg, ((if regimeIdx sw lamSw u = m then rate₁ m u else 0)
            + (if regimeIdx sw lamSw u = m then rate₂ m u else 0)))
          = rate₁ (regimeIdx sw lamSw u) u + rate₂ (regimeIdx sw lamSw u) u := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq I_reg (regimeIdx sw lamSw u),
          Finset.sum_ite_eq I_reg (regimeIdx sw lamSw u), ite_eq_left hm_u, ite_eq_left hm_u]
      rw [hsum_single, le_div_iff₀ hμ]
      have hmg := hm_ge _ hm_u
      have hld := hload _ hm_u u
      have h1 := mul_le_mul_of_nonneg_right hmg.1 (hnn₁ (regimeIdx sw lamSw u) u)
      have h2 := mul_le_mul_of_nonneg_right hmg.2 (hnn₂ (regimeIdx sw lamSw u) u)
      linarith
    have hint_sum : IntervalIntegrable (fun u => ∑ m ∈ I_reg,
        ((if regimeIdx sw lamSw u = m then rate₁ m u else 0)
          + (if regimeIdx sw lamSw u = m then rate₂ m u else 0))) volume s₀ s₁ := by
      have hfun : (fun u => ∑ m ∈ I_reg,
            ((if regimeIdx sw lamSw u = m then rate₁ m u else 0)
              + (if regimeIdx sw lamSw u = m then rate₂ m u else 0)))
          = ∑ m ∈ I_reg, fun u => (if regimeIdx sw lamSw u = m then rate₁ m u else 0)
              + (if regimeIdx sw lamSw u = m then rate₂ m u else 0) := by
        funext u; simp [Finset.sum_apply]
      rw [hfun]; exact IntervalIntegrable.sum I_reg hint
    calc ∫ u in s₀..s₁, ∑ m ∈ I_reg,
            ((if regimeIdx sw lamSw u = m then rate₁ m u else 0)
              + (if regimeIdx sw lamSw u = m then rate₂ m u else 0))
        ≤ ∫ _u in s₀..s₁, (ρ_θ / μ_min) :=
          intervalIntegral.integral_mono_on hs_le hint_sum intervalIntegrable_const hpt
      _ = h * ρ_θ / μ_min := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          dsimp only [s₀, s₁]; push_cast; ring
  -- Bound each fixed `k`-subset `S ∈ (Finset.range N).powersetCard k`.
  have hS_bound : ∀ S ∈ (Finset.range N).powersetCard k,
      dynMeasure {ω : DynSpace H R |
          ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)}
        ≤ ENNReal.ofReal ((h * ρ_θ / μ_min) ^ k) := fun S hS => by
    rcases Finset.mem_powersetCard.mp hS with ⟨hS_sub, hS_card⟩
    -- Lift `S ⊆ range N` to `S' : Finset (Fin N)` of card `k`.
    let S' : Finset (Fin N) := Finset.univ.filter fun j => j.1 ∈ S
    have hS'_card : S'.card = k := by
      rw [← hS_card]
      refine Finset.card_bij (fun j _ => j.1) (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun a _ b _ hab => Fin.ext hab) fun n hn =>
        ⟨⟨n, Finset.mem_range.mp (hS_sub hn)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
    -- Cover by all assignments `f : S' → P_idx`.
    let cellOf : (Fin 2 × ℤ) → DynSpace H R → Cells := fun p ω =>
      if p.1 = 0 then cell₁ ω p.2 else cell₂ ω p.2
    let E_assign : (S' → {p : Fin 2 × ℤ // p ∈ P_idx}) → Set (DynSpace H R) := fun f =>
      ⋂ p ∈ P_idx, {ω | ∀ j : S', (f j).1 = p →
        0 < pausedPath (cellOf p ω) (aOf p j.1.succ) - pausedPath (cellOf p ω) (aOf p j.1.castSucc)}
    have hcov : {ω : DynSpace H R |
          ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)}
        ⊆ ⋃ f : S' → {p : Fin 2 × ℤ // p ∈ P_idx}, E_assign f := by
      intro ω hω
      have hex : ∀ j : S', ∃ p : {p : Fin 2 × ℤ // p ∈ P_idx},
          0 < pausedPath (cellOf p.1 ω) (aOf p.1 j.1.succ)
            - pausedPath (cellOf p.1 ω) (aOf p.1 j.1.castSucc) := fun j => by
        have hjS : j.1.1 ∈ S := (Finset.mem_filter.mp j.2).2
        have hpos := hω j.1.1 hjS
        let s₀ : Time := t₀ + (j.1.1 : ℝ) * h
        let s₁ : Time := t₀ + ((j.1.1 + 1 : ℕ) : ℝ) * h
        have hs_le : s₀ ≤ s₁ := by dsimp only [s₀, s₁]; push_cast; nlinarith
        have hsub_reg : Finset.Icc (regimeIdx sw lamSw s₀) (regimeIdx sw lamSw s₁) ⊆ I_reg := by
          refine Finset.Icc_subset_Icc (regimeIdx_mono hswm hlam ?_) (regimeIdx_mono hswm hlam ?_)
          · dsimp only [s₀]; nlinarith [Nat.cast_nonneg (α := ℝ) j.1.1]
          · have hj1 : ((j.1.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.1.2
            dsimp only [s₁]; nlinarith
        have hdiff_eq : raw ω s₁ - raw ω s₀
            = ∑ m ∈ I_reg,
                (mean₁ m * (pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s₁)
                    - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s₀))
                  + mean₂ m * (pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s₁)
                    - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s₀))) := by
          let Ia := Finset.Icc (min 0 (regimeIdx sw lamSw s₀)) (max 0 (regimeIdx sw lamSw s₀))
          let Ib := Finset.Icc (min 0 (regimeIdx sw lamSw s₁)) (max 0 (regimeIdx sw lamSw s₁))
          let Sbig := I_reg ∪ Ia ∪ Ib
          unfold raw
          rw [switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂
              (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
              (S := Sbig) Finset.subset_union_right,
            switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂
              (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
              (S := Sbig) (Finset.subset_union_right.trans Finset.subset_union_left),
            ← Finset.sum_sub_distrib]
          symm
          refine (Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
              fun m _ hmS => ?_).trans (Finset.sum_congr rfl fun _ _ => by ring)
          have hzero : ∀ (r : ℤ → Time → ℝ), Continuous (r m) → (∀ u, 0 ≤ r m u) →
              (∃ B, ∀ u, r m u ≤ B) →
              regimeCumIntensity sw lamSw r m s₁ - regimeCumIntensity sw lamSw r m s₀ = 0 := by
            intro r hcr hnr ⟨B, hBr⟩
            rw [regimeCumIntensity_sub hswm hlam m hcr hnr hBr s₀ s₁,
              intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
            · exact intervalIntegral.integral_zero
            rw [Set.uIcc_of_le hs_le] at hu
            rw [ite_eq_right]
            intro heq
            exact hmS (hsub_reg (Finset.mem_Icc.mpr (heq ▸ ⟨regimeIdx_mono hswm hlam hu.1,
              regimeIdx_mono hswm hlam hu.2⟩)))
          rw [sub_eq_zero.mp (hzero rate₁ (hcont₁ m) (hnn₁ m) ⟨M₁ m, hbdd₁ m⟩),
            sub_eq_zero.mp (hzero rate₂ (hcont₂ m) (hnn₂ m) ⟨M₂ m, hbdd₂ m⟩)]
          ring
        rw [hdiff_eq] at hpos
        have hex_m : ∃ m ∈ I_reg,
            0 < mean₁ m * (pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s₁)
                  - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s₀))
              + mean₂ m * (pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s₁)
                  - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s₀)) := by
          by_contra hall
          push Not at hall
          have hle0 := Finset.sum_nonpos hall
          linarith
        obtain ⟨m, hmI, hterm_pos⟩ := hex_m
        by_cases h1 : 0 < pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s₁)
            - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s₀)
        · exact ⟨⟨(0, m), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmI⟩⟩, by
            simpa only [cellOf, aOf, Fin.val_succ, Fin.val_castSucc, ↓reduceIte] using h1⟩
        · push Not at h1
          have h1_eq0 : pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s₁)
              - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s₀) = 0 :=
            le_antisymm h1 (sub_nonneg.mpr (pausedPath_monotone _
              (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hs_le)))
          rw [h1_eq0, mul_zero, zero_add] at hterm_pos
          have hm2_pos : 0 < mean₂ m := lt_of_lt_of_le hμ (hm_ge m hmI).2
          have h2 : 0 < pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s₁)
              - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s₀) :=
            pos_of_mul_pos_right hterm_pos hm2_pos.le
          exact ⟨⟨(1, m), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmI⟩⟩, by
            simpa only [cellOf, aOf, Fin.val_succ, Fin.val_castSucc, Fin.isValue,
              one_ne_zero, ↓reduceIte] using h2⟩
      choose f hf using hex
      refine Set.mem_iUnion.mpr ⟨f, Set.mem_iInter₂.mpr fun p _ j hfj => ?_⟩
      simpa only [← hfj] using hf j
    -- Bound each assignment `f` by independence across `p ∈ P_idx` and `cellsLaw` jump bounds.
    have hf_le : ∀ f : S' → {p : Fin 2 × ℤ // p ∈ P_idx},
        dynMeasure (E_assign f)
          ≤ ENNReal.ofReal (∏ j : S', (aOf (f j).1 j.1.succ - aOf (f j).1 j.1.castSucc)) :=
      fun f => by
      let TOf : (Fin 2 × ℤ) → Finset (Fin N) := fun p =>
        Finset.univ.filter fun j => ∃ hj : j ∈ S', (f ⟨j, hj⟩).1 = p
      let setOf : (Fin 2 × ℤ) → Set Cells := fun p =>
        {c : Cells | ∀ j ∈ TOf p, 0 < pausedPath c (aOf p j.succ) - pausedPath c (aOf p j.castSucc)}
      have hset_m : ∀ p, MeasurableSet (setOf p) := fun p => by
        have heq : setOf p = ⋂ j ∈ TOf p,
            {c : Cells | 0 < pausedPath c (aOf p j.succ) - pausedPath c (aOf p j.castSucc)} := by
          ext c; simp [setOf]
        rw [heq]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt measurable_const
            ((measurable_pausedPath _).sub (measurable_pausedPath _))
      have heq_E : E_assign f = ⋂ p ∈ P_idx, (cellOf p) ⁻¹' (setOf p) := by
        ext ω
        simp only [E_assign, Set.mem_iInter, Set.mem_preimage, setOf, Set.mem_ofPred_eq, TOf,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h p hp j ⟨hj, hfj⟩; exact h p hp ⟨j, hj⟩ hfj
        · intro h p hp j hfj; exact h p hp j.1 ⟨j.2, hfj⟩
      rw [heq_E, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind P_idx (fun p _ => hset_m p)]
      have hterm_p : ∀ p ∈ P_idx,
          dynMeasure ((cellOf p) ⁻¹' (setOf p))
            ≤ ENNReal.ofReal (∏ j ∈ TOf p, (aOf p j.succ - aOf p j.castSucc)) := fun p _ => by
        have hlaw_p : HasLaw (cellOf p) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)) := by
          rcases p with ⟨ph, m⟩; fin_cases ph
          · exact hlaw₁ m
          · exact hlaw₂ m
        rw [← Measure.map_apply_of_aemeasurable hlaw_p.aemeasurable (hset_m p), hlaw_p.map_eq]
        exact cellsLaw_finset_pos_increments_le (ha_mono p) (TOf p)
      refine (Finset.prod_le_prod hterm_p).trans_eq ?_
      rw [← ENNReal.ofReal_prod_of_nonneg fun p _ =>
          Finset.prod_nonneg fun j _ => hΔ_nn p j]
      congr 1
      -- Fiberwise product equals product over `j : S'`.
      have hfib : (∏ p ∈ P_idx, ∏ j ∈ TOf p, (aOf p j.succ - aOf p j.castSucc))
          = ∏ p ∈ P_idx, ∏ j ∈ Finset.univ.filter (fun j : S' => (f j).1 = p),
              (aOf (f j).1 j.1.succ - aOf (f j).1 j.1.castSucc) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2.1⟩)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j hj => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2,
            (Finset.mem_filter.mp hj).2⟩, Subtype.ext rfl⟩)
          fun j hj => by
            have hfj := (Finset.mem_filter.mp hj).2.2
            dsimp only; rw [hfj]
      rw [hfib, ← Finset.prod_fiberwise_of_maps_to (fun j _ => (f j).2)]
    -- Sum over all `f : S' → {p // p ∈ P_idx}` via `Fintype.prod_sum`!
    calc dynMeasure {ω : DynSpace H R |
            ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)}
        ≤ ∑ f : S' → {p : Fin 2 × ℤ // p ∈ P_idx}, dynMeasure (E_assign f) :=
          (measure_mono hcov).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ f : S' → {p : Fin 2 × ℤ // p ∈ P_idx},
            ENNReal.ofReal (∏ j : S', (aOf (f j).1 j.1.succ - aOf (f j).1 j.1.castSucc)) :=
          Finset.sum_le_sum fun f _ => hf_le f
      _ = ENNReal.ofReal (∑ f : S' → {p : Fin 2 × ℤ // p ∈ P_idx},
            ∏ j : S', (aOf (f j).1 j.1.succ - aOf (f j).1 j.1.castSucc)) :=
          (ENNReal.ofReal_sum_of_nonneg fun f _ =>
            Finset.prod_nonneg fun j _ => hΔ_nn (f j).1 j.1).symm
      _ = ENNReal.ofReal (∏ j : S', ∑ p : {p : Fin 2 × ℤ // p ∈ P_idx},
            (aOf p.1 j.1.succ - aOf p.1 j.1.castSucc)) := by
          congr 1; exact (Fintype.prod_sum (fun (j : S') (p : {p : Fin 2 × ℤ // p ∈ P_idx}) =>
            aOf p.1 j.1.succ - aOf p.1 j.1.castSucc)).symm
      _ ≤ ENNReal.ofReal ((h * ρ_θ / μ_min) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ∏ j : S', ∑ p : {p : Fin 2 × ℤ // p ∈ P_idx},
                  (aOf p.1 j.1.succ - aOf p.1 j.1.castSucc)
              = ∏ j : S', ∑ p ∈ P_idx, (aOf p j.1.succ - aOf p j.1.castSucc) :=
                Finset.prod_congr rfl fun j _ =>
                  Finset.sum_coe_sort P_idx (fun p => aOf p j.1.succ - aOf p j.1.castSucc)
            _ ≤ ∏ _j : S', (h * ρ_θ / μ_min) :=
                Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun p _ => hΔ_nn p j.1)
                  (fun j _ => hslot_sum j.1)
            _ = (h * ρ_θ / μ_min) ^ k := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS'_card]
  -- Sum over all `S ∈ (Finset.range N).powersetCard k` and use `N.choose k ≤ N^k / k!`.
  have hcov_S : {ω : DynSpace H R |
        ∃ S ∈ (Finset.range N).powersetCard k,
          ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)}
      = ⋃ S ∈ (Finset.range N).powersetCard k,
          {ω | ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)} := by
    ext ω; simp
  rw [hcov_S]
  calc dynMeasure _
      ≤ ∑ S ∈ (Finset.range N).powersetCard k, dynMeasure {ω |
          ∀ j ∈ S, 0 < raw ω (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw ω (t₀ + (j : ℝ) * h)} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ (Finset.range N).powersetCard k, ENNReal.ofReal ((h * ρ_θ / μ_min) ^ k) :=
        Finset.sum_le_sum hS_bound
    _ = ENNReal.ofReal ((N.choose k : ℝ) * (h * ρ_θ / μ_min) ^ k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (((N : ℝ) * h * ρ_θ / μ_min) ^ k / (k.factorial : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hch : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
          have h1 : N.choose k * k.factorial = N.descFactorial k := by
            rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
          have h2 : N.descFactorial k ≤ N ^ k := Nat.descFactorial_le_pow N k
          exact_mod_cast h1.symm ▸ h2
        have hpow_nn : 0 ≤ (h * ρ_θ / μ_min) ^ k := by positivity
        calc (N.choose k : ℝ) * (h * ρ_θ / μ_min) ^ k
            ≤ ((N : ℝ) ^ k / (k.factorial : ℝ)) * (h * ρ_θ / μ_min) ^ k :=
              mul_le_mul_of_nonneg_right hch hpow_nn
          _ = ((N : ℝ) * h * ρ_θ / μ_min) ^ k / (k.factorial : ℝ) := by
              rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; ring

/-- **Multi-regime `k`-slot jump bound on `condMeasure` (ZERO `noSw` penalty!):**
integrates `switchedCoxRaw_multiRegime_k_slots_le` over `dynHyperMeasure` using the multiplicative
regime-span union bound `(2 + lamSw * (N * h)) * (e^{-z_ld²/2} + e^{-z_m1²/2} + e^{-z_m2²/2})`. -/
theorem condMeasure_cox_multiRegime_k_slots_jump_le
    (swCoord : DynHyperCoord H R)
    (swVal : swCoord.1.Val → Cells) (hsw_m : Measurable swVal)
    (hsw_law : (hyperCoordLaw swCoord.1).map swVal = cellsLaw 1 (Measure.dirac (1 : ℝ)))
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
    (pLd pM1 pM2 : ℤ → DynHyperCoord H R)
    (vLd : ∀ m, (pLd m).1.Val → ℝ) (vM1 : ∀ m, (pM1 m).1.Val → ℝ) (vM2 : ∀ m, (pM2 m).1.Val → ℝ)
    (hvLd_m : ∀ m, Measurable (vLd m)) (hvM1_m : ∀ m, Measurable (vM1 m))
    (hvM2_m : ∀ m, Measurable (vM2 m))
    (hdisjLd : ∀ m, pLd m ≠ swCoord) (hdisjM1 : ∀ m, pM1 m ≠ swCoord)
    (hdisjM2 : ∀ m, pM2 m ≠ swCoord)
    (hLd_law : ∀ m, (hyperCoordLaw (pLd m).1).map (vLd m) = gaussianReal 0 1)
    (hM1_law : ∀ m, (hyperCoordLaw (pM1 m).1).map (vM1 m) = gaussianReal 0 1)
    (hM2_law : ∀ m, (hyperCoordLaw (pM2 m).1).map (vM2 m) = gaussianReal 0 1)
    {t₀ h ρ_hi μ_min z_ld z_m1 z_m2 : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ_hi) (hμ : 0 < μ_min)
    (hzLd : 0 ≤ z_ld) (hzM1 : 0 ≤ z_m1) (hzM2 : 0 ≤ z_m2) {N k : ℕ}
    (hload_of : ∀ θ_d m u, vLd m (θ_d (pLd m)) ≤ z_ld →
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_hi)
    (hmean1_of : ∀ θ_d m, -z_m1 ≤ vM1 m (θ_d (pM1 m)) → μ_min ≤ mean₁ θ_d m)
    (hmean2_of : ∀ θ_d m, -z_m2 ≤ vM2 m (θ_d (pM2 m)) → μ_min ≤ mean₂ θ_d m)
    (hraw_meas : ∀ s : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (pausedPath (swVal (q.1 swCoord))) lamSw (rate₁ q.1) (rate₂ q.1)
          (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s) :
    let sw : DynHyperSpace H R → Time → ℝ := fun θ_d => pausedPath (swVal (θ_d swCoord))
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ S ∈ (Finset.range N).powersetCard k,
          ∀ j ∈ S, 0 < raw q.1 q.2 (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw q.1 q.2 (t₀ + (j : ℝ) * h)}
      ≤ ENNReal.ofReal ((2 + lamSw * ((N : ℝ) * h))
            * (Real.exp (-(z_ld ^ 2 / 2)) + Real.exp (-(z_m1 ^ 2 / 2))
              + Real.exp (-(z_m2 ^ 2 / 2)))
          + ((N : ℝ) * h * ρ_hi / μ_min) ^ k / (k.factorial : ℝ)) := by
  intro sw raw
  have hW_nn : 0 ≤ (N : ℝ) * h := by positivity
  have hmult_nn : 0 ≤ 2 + lamSw * ((N : ℝ) * h) := by nlinarith
  let m₀ : DynHyperSpace H R → ℤ := fun θ_d => regimeIdx (sw θ_d) lamSw t₀
  let m₁ : DynHyperSpace H R → ℤ := fun θ_d => regimeIdx (sw θ_d) lamSw (t₀ + (N : ℝ) * h)
  let B_ld : Set (DynHyperSpace H R) :=
    {θ_d | ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), z_ld < vLd m (θ_d (pLd m))}
  let B_m1 : Set (DynHyperSpace H R) :=
    {θ_d | ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), vM1 m (θ_d (pM1 m)) < -z_m1}
  let B_m2 : Set (DynHyperSpace H R) :=
    {θ_d | ∃ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), vM2 m (θ_d (pM2 m)) < -z_m2}
  have hB_ld : dynHyperMeasure B_ld
      ≤ ENNReal.ofReal ((2 + lamSw * ((N : ℝ) * h)) * Real.exp (-(z_ld ^ 2 / 2))) := by
    have h := dynHyperMeasure_exists_regime_param_gt_le swCoord swVal hsw_m
      pLd vLd hvLd_m hdisjLd hsw_law hLd_law t₀ hlam hW_nn z_ld
    have hg : gaussianReal 0 1 (Set.Ioi z_ld) ≤ ENNReal.ofReal (Real.exp (-(z_ld ^ 2 / 2))) := by
      simpa only [neg_div] using gaussianReal_Ioi_le_exp hzLd
    rw [ENNReal.ofReal_mul hmult_nn]
    exact h.trans (mul_le_mul_right hg _)
  have hB_m1 : dynHyperMeasure B_m1
      ≤ ENNReal.ofReal ((2 + lamSw * ((N : ℝ) * h)) * Real.exp (-(z_m1 ^ 2 / 2))) := by
    have h := dynHyperMeasure_exists_regime_param_lt_neg_le swCoord swVal hsw_m
      pM1 vM1 hvM1_m hdisjM1 hsw_law hM1_law t₀ hlam hW_nn z_m1
    have hg : gaussianReal 0 1 (Set.Ioi z_m1) ≤ ENNReal.ofReal (Real.exp (-(z_m1 ^ 2 / 2))) := by
      simpa only [neg_div] using gaussianReal_Ioi_le_exp hzM1
    rw [ENNReal.ofReal_mul hmult_nn]
    exact h.trans (mul_le_mul_right hg _)
  have hB_m2 : dynHyperMeasure B_m2
      ≤ ENNReal.ofReal ((2 + lamSw * ((N : ℝ) * h)) * Real.exp (-(z_m2 ^ 2 / 2))) := by
    have h := dynHyperMeasure_exists_regime_param_lt_neg_le swCoord swVal hsw_m
      pM2 vM2 hvM2_m hdisjM2 hsw_law hM2_law t₀ hlam hW_nn z_m2
    have hg : gaussianReal 0 1 (Set.Ioi z_m2) ≤ ENNReal.ofReal (Real.exp (-(z_m2 ^ 2 / 2))) := by
      simpa only [neg_div] using gaussianReal_Ioi_le_exp hzM2
    rw [ENNReal.ofReal_mul hmult_nn]
    exact h.trans (mul_le_mul_right hg _)
  let E_jump : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | ∃ S ∈ (Finset.range N).powersetCard k,
      ∀ j ∈ S, 0 < raw q.1 q.2 (t₀ + ((j + 1 : ℕ) : ℝ) * h) - raw q.1 q.2 (t₀ + (j : ℝ) * h)}
  let E_good : Set (DynHyperSpace H R × DynSpace H R) :=
    ((B_ld ∪ B_m1 ∪ B_m2)ᶜ ×ˢ Set.univ) ∩ E_jump
  have hsub : E_jump ⊆ ((B_ld ×ˢ Set.univ) ∪ (B_m1 ×ˢ Set.univ) ∪ (B_m2 ×ˢ Set.univ)) ∪ E_good := by
    intro q hq
    by_cases hbad : q.1 ∈ B_ld ∪ B_m1 ∪ B_m2
    · left
      rcases hbad with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨h1, trivial⟩)
      · exact Or.inl (Or.inr ⟨h2, trivial⟩)
      · exact Or.inr ⟨h3, trivial⟩
    · exact Or.inr ⟨⟨hbad, trivial⟩, hq⟩
  have hm₀_m : Measurable m₀ :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (hsw_m.comp (measurable_pi_apply swCoord)))
  have hm₁_m : Measurable m₁ :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (hsw_m.comp (measurable_pi_apply swCoord)))
  have hB_ld_m : MeasurableSet B_ld := by
    have heq : B_ld = ⋃ m : ℤ, ({θ_d | m₀ θ_d ≤ m} ∩ {θ_d | m ≤ m₁ θ_d})
        ∩ {θ_d | z_ld < vLd m (θ_d (pLd m))} := by ext θ_d; simp [B_ld, Finset.mem_Icc, and_assoc]
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      ((measurableSet_le hm₀_m measurable_const).inter
        (measurableSet_le measurable_const hm₁_m)).inter
        (measurableSet_lt measurable_const ((hvLd_m m).comp (measurable_pi_apply (pLd m))))
  have hB_m1_m : MeasurableSet B_m1 := by
    have heq : B_m1 = ⋃ m : ℤ, ({θ_d | m₀ θ_d ≤ m} ∩ {θ_d | m ≤ m₁ θ_d})
        ∩ {θ_d | vM1 m (θ_d (pM1 m)) < -z_m1} := by ext θ_d; simp [B_m1, Finset.mem_Icc, and_assoc]
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      ((measurableSet_le hm₀_m measurable_const).inter
        (measurableSet_le measurable_const hm₁_m)).inter
        (measurableSet_lt ((hvM1_m m).comp (measurable_pi_apply (pM1 m))) measurable_const)
  have hB_m2_m : MeasurableSet B_m2 := by
    have heq : B_m2 = ⋃ m : ℤ, ({θ_d | m₀ θ_d ≤ m} ∩ {θ_d | m ≤ m₁ θ_d})
        ∩ {θ_d | vM2 m (θ_d (pM2 m)) < -z_m2} := by ext θ_d; simp [B_m2, Finset.mem_Icc, and_assoc]
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      ((measurableSet_le hm₀_m measurable_const).inter
        (measurableSet_le measurable_const hm₁_m)).inter
        (measurableSet_lt ((hvM2_m m).comp (measurable_pi_apply (pM2 m))) measurable_const)
  have hE_jump_m : MeasurableSet E_jump := by
    have heq : E_jump = ⋃ S ∈ (Finset.range N).powersetCard k,
        ⋂ j ∈ S, {q | 0 < raw q.1 q.2 (t₀ + ((j + 1 : ℕ) : ℝ) * h)
          - raw q.1 q.2 (t₀ + (j : ℝ) * h)} := by ext q; simp [E_jump]
    rw [heq]
    exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const ((hraw_meas _).sub (hraw_meas _))
  have hE_good_m : MeasurableSet E_good :=
    ((((hB_ld_m.union hB_m1_m).union hB_m2_m).compl).prod MeasurableSet.univ).inter hE_jump_m
  have hE_good_le : condMeasure E_good
      ≤ ENNReal.ofReal (((N : ℝ) * h * ρ_hi / μ_min) ^ k / (k.factorial : ℝ)) := by
    unfold condMeasure
    rw [Measure.prod_apply hE_good_m]
    have hpt : ∀ θ_d : DynHyperSpace H R,
        dynMeasure (Prod.mk θ_d ⁻¹' E_good)
          ≤ ENNReal.ofReal (((N : ℝ) * h * ρ_hi / μ_min) ^ k / (k.factorial : ℝ)) := fun θ_d => by
      by_cases hbad : θ_d ∈ B_ld ∪ B_m1 ∪ B_m2
      · have hempty : Prod.mk θ_d ⁻¹' E_good = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro h; exact h.1.1 hbad
        rw [hempty, measure_empty]; exact zero_le
      · have hnotLd : ∀ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), vLd m (θ_d (pLd m)) ≤ z_ld := by
          intro m hm; by_contra hgt; push Not at hgt; exact hbad (Or.inl (Or.inl ⟨m, hm, hgt⟩))
        have hnotM1 : ∀ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), -z_m1 ≤ vM1 m (θ_d (pM1 m)) := by
          intro m hm; by_contra hlt; push Not at hlt; exact hbad (Or.inl (Or.inr ⟨m, hm, hlt⟩))
        have hnotM2 : ∀ m ∈ Finset.Icc (m₀ θ_d) (m₁ θ_d), -z_m2 ≤ vM2 m (θ_d (pM2 m)) := by
          intro m hm; by_contra hlt; push Not at hlt; exact hbad (Or.inr ⟨m, hm, hlt⟩)
        have hsub_fib : Prod.mk θ_d ⁻¹' E_good
            ⊆ {ω : DynSpace H R | ∃ S ∈ (Finset.range N).powersetCard k,
                ∀ j ∈ S, 0 < raw θ_d ω (t₀ + ((j + 1 : ℕ) : ℝ) * h)
                  - raw θ_d ω (t₀ + (j : ℝ) * h)} := fun _ hω => hω.2
        refine (measure_mono hsub_fib).trans ?_
        exact switchedCoxRaw_multiRegime_k_slots_le (pausedPath_zero _) (pausedPath_monotone _) hlam
          (hcont₁ θ_d) (hcont₂ θ_d) (hnn₁ θ_d) (hnn₂ θ_d) (hbdd₁ θ_d) (hbdd₂ θ_d)
          hind hlaw₁ hlaw₂ hh hρ hμ
          (fun m hm => ⟨hmean1_of θ_d m (hnotM1 m hm), hmean2_of θ_d m (hnotM2 m hm)⟩)
          (fun m hm u => hload_of θ_d m u (hnotLd m hm))
    calc ∫⁻ θ_d, dynMeasure (Prod.mk θ_d ⁻¹' E_good) ∂dynHyperMeasure
        ≤ ∫⁻ _θ_d, ENNReal.ofReal (((N : ℝ) * h * ρ_hi / μ_min) ^ k / (k.factorial : ℝ))
            ∂dynHyperMeasure := lintegral_mono hpt
      _ = ENNReal.ofReal (((N : ℝ) * h * ρ_hi / μ_min) ^ k / (k.factorial : ℝ)) := by
          rw [lintegral_const, measure_univ, mul_one]
  calc condMeasure E_jump
      ≤ condMeasure (B_ld ×ˢ Set.univ) + condMeasure (B_m1 ×ˢ Set.univ)
          + condMeasure (B_m2 ×ˢ Set.univ) + condMeasure E_good := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal ((2 + lamSw * ((N : ℝ) * h)) * Real.exp (-(z_ld ^ 2 / 2)))
          + ENNReal.ofReal ((2 + lamSw * ((N : ℝ) * h)) * Real.exp (-(z_m1 ^ 2 / 2)))
          + ENNReal.ofReal ((2 + lamSw * ((N : ℝ) * h)) * Real.exp (-(z_m2 ^ 2 / 2)))
          + ENNReal.ofReal (((N : ℝ) * h * ρ_hi / μ_min) ^ k / (k.factorial : ℝ)) := by
        have hP : ∀ B : Set (DynHyperSpace H R),
            condMeasure (B ×ˢ Set.univ) = dynHyperMeasure B := fun B => by
          unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
        rw [hP, hP, hP]
        exact add_le_add (add_le_add (add_le_add hB_ld hB_m1) hB_m2) hE_good_le
    _ = ENNReal.ofReal ((2 + lamSw * ((N : ℝ) * h))
            * (Real.exp (-(z_ld ^ 2 / 2)) + Real.exp (-(z_m1 ^ 2 / 2))
              + Real.exp (-(z_m2 ^ 2 / 2)))
          + ((N : ℝ) * h * ρ_hi / μ_min) ^ k / (k.factorial : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Multi-regime ARQ escape bound on `condMeasure` (ZERO `noSw` penalty!):**
combines `backlog_all_pos_dichotomy`, `condMeasure_cox_multiRegime_k_slots_jump_le`, and
`condMeasure_cox_multiRegime_backlog_add_inc_gt_le` to bound the probability that `backlog raw`
stays strictly positive at all `N` uniform probe times `t₀ + (j + 1) * h` (`j < N`) across
arbitrary regime switches. -/
theorem condMeasure_cox_multiRegime_all_pos_le
    (swCoord : DynHyperCoord H R)
    (swVal : swCoord.1.Val → Cells) (hsw_m : Measurable swVal)
    (hsw_law : (hyperCoordLaw swCoord.1).map swVal = cellsLaw 1 (Measure.dirac (1 : ℝ)))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : DynHyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : DynHyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ_d m, Continuous (rate₁ θ_d m)) (hcont₂ : ∀ θ_d m, Continuous (rate₂ θ_d m))
    (hnn₁ : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u) (hnn₂ : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u)
    (hbdd₁ : ∀ θ_d m u, rate₁ θ_d m u ≤ M₁ θ_d m) (hbdd₂ : ∀ θ_d m u, rate₂ θ_d m u ≤ M₂ θ_d m)
    (hm₁ : ∀ θ_d m, 0 ≤ mean₁ θ_d m) (hm₂ : ∀ θ_d m, 0 ≤ mean₂ θ_d m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {ρ_unif M_bar : ℝ} (hρu0 : 0 ≤ ρ_unif) (hρu4 : ρ_unif ≤ 1 / 4) (hMbar : 0 ≤ M_bar)
    (hload_unif : ∀ θ_d m u, mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_unif)
    (P_m : DynHyperCoord H R → Prop) [DecidablePred P_m]
    (hsw_no_m : ∀ (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
        (v : (c : {c : DynHyperCoord H R // ¬ P_m c}) → c.1.1.Val)
        (u' : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val),
      pausedPath (swVal ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm
          (u, v) swCoord))
        = pausedPath (swVal ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm
          (u', v) swCoord)))
    (hmean_only_m : ∀ (m : ℤ) (u : (c : {c : DynHyperCoord H R // P_m c}) → c.1.1.Val)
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
    (pLd pM1 pM2 : ℤ → DynHyperCoord H R)
    (vLd : ∀ m, (pLd m).1.Val → ℝ) (vM1 : ∀ m, (pM1 m).1.Val → ℝ) (vM2 : ∀ m, (pM2 m).1.Val → ℝ)
    (hvLd_m : ∀ m, Measurable (vLd m)) (hvM1_m : ∀ m, Measurable (vM1 m))
    (hvM2_m : ∀ m, Measurable (vM2 m))
    (hdisjLd : ∀ m, pLd m ≠ swCoord) (hdisjM1 : ∀ m, pM1 m ≠ swCoord)
    (hdisjM2 : ∀ m, pM2 m ≠ swCoord)
    (hLd_law : ∀ m, (hyperCoordLaw (pLd m).1).map (vLd m) = gaussianReal 0 1)
    (hM1_law : ∀ m, (hyperCoordLaw (pM1 m).1).map (vM1 m) = gaussianReal 0 1)
    (hM2_law : ∀ m, (hyperCoordLaw (pM2 m).1).map (vM2 m) = gaussianReal 0 1)
    {t₀ h scale T₀ T₁ c_dr : ℝ} (hh : 0 < h) (hscale : 1 ≤ scale)
    (hT₀ : 0 < T₀) (hT₀₁ : T₀ ≤ T₁) (hc0 : 0 < c_dr) (hc1 : c_dr < 1)
    {N k : ℕ} (hk : 1 ≤ k)
    {ρ_j μ_min zLd_j zM1_j zM2_j : ℝ} (hρj : 0 ≤ ρ_j) (hμ : 0 < μ_min)
    (hzLd_j : 0 ≤ zLd_j) (hzM1_j : 0 ≤ zM1_j) (hzM2_j : 0 ≤ zM2_j)
    (hload_j : ∀ θ_d m u, vLd m (θ_d (pLd m)) ≤ zLd_j →
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_j)
    (hmean1_j : ∀ θ_d m, -zM1_j ≤ vM1 m (θ_d (pM1 m)) → μ_min ≤ mean₁ θ_d m)
    (hmean2_j : ∀ θ_d m, -zM2_j ≤ vM2 m (θ_d (pM2 m)) → μ_min ≤ mean₂ θ_d m)
    {a_cut ρ₀ M₀ zLd₀ zM1₀ zM2₀ ρ_mid M_mid zLd_mid zM1_mid zM2_mid : ℝ}
    (ha_lt : a_cut < ((N - (k - 1) : ℕ) : ℝ) * h)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀64 : scale * ρ₀ ≤ 1 / 64) (hM₀ : 0 < M₀)
    (ha₀ : 8 / 7 * M₀ ≤ a_cut - ((N : ℝ) * h) / scale)
    (hzLd₀ : 0 ≤ zLd₀) (hzM1₀ : 0 ≤ zM1₀) (hzM2₀ : 0 ≤ zM2₀)
    (hload₀ : ∀ θ_d m u, vLd m (θ_d (pLd m)) ≤ zLd₀ →
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ₀)
    (hmean1₀ : ∀ θ_d m, vM1 m (θ_d (pM1 m)) ≤ zM1₀ → mean₁ θ_d m ≤ M₀)
    (hmean2₀ : ∀ θ_d m, vM2 m (θ_d (pM2 m)) ≤ zM2₀ → mean₂ θ_d m ≤ M₀)
    (hρm0 : 0 ≤ ρ_mid) (hρm64 : ρ_mid / (1 - c_dr) ≤ 1 / 64) (hMm : 0 < M_mid)
    (ha_mid : 8 / 7 * (M_mid / (1 - c_dr)) ≤ c_dr / (1 - c_dr) * T₀)
    (hzLd_m : 0 ≤ zLd_mid) (hzM1_m : 0 ≤ zM1_mid) (hzM2_m : 0 ≤ zM2_mid)
    (hload_m : ∀ θ_d m u, vLd m (θ_d (pLd m)) ≤ zLd_mid →
      mean₁ θ_d m * rate₁ θ_d m u + mean₂ θ_d m * rate₂ θ_d m u ≤ ρ_mid)
    (hmean1_m : ∀ θ_d m, vM1 m (θ_d (pM1 m)) ≤ zM1_mid → mean₁ θ_d m ≤ M_mid)
    (hmean2_m : ∀ θ_d m, vM2 m (θ_d (pM2 m)) ≤ zM2_mid → mean₂ θ_d m ≤ M_mid)
    (hraw_meas : ∀ s : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      switchedCoxRaw (pausedPath (swVal (q.1 swCoord))) lamSw (rate₁ q.1) (rate₂ q.1)
          (mean₁ q.1) (mean₂ q.1)
          (fun m => pausedPath (cell₁ q.2 m)) (fun m => pausedPath (cell₂ q.2 m)) s) :
    let sw : DynHyperSpace H R → Time → ℝ := fun θ_d => pausedPath (swVal (θ_d swCoord))
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let W : ℝ := (N : ℝ) * h
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2) ∧ ∀ j ∈ Finset.range N,
          0 < backlog (raw q.1 q.2) (t₀ + ((j + 1 : ℕ) : ℝ) * h)}
      ≤ ENNReal.ofReal (
          (2 + lamSw * W)
            * (Real.exp (-(zLd_j ^ 2 / 2)) + Real.exp (-(zM1_j ^ 2 / 2))
              + Real.exp (-(zM2_j ^ 2 / 2)))
          + (W * ρ_j / μ_min) ^ k / (k.factorial : ℝ)
          + (2 + lamSw * (T₀ + W + scale * M₀))
            * (Real.exp (-(zLd₀ ^ 2 / 2)) + Real.exp (-(zM1₀ ^ 2 / 2))
              + Real.exp (-(zM2₀ ^ 2 / 2)))
          + 75 * (scale * ρ₀) * Real.exp (-(7 / 8 : ℝ) * (a_cut - W / scale) / M₀)
          + (2 + lamSw * (T₁ + M_mid / (1 - c_dr)))
            * (Real.exp (-(zLd_mid ^ 2 / 2)) + Real.exp (-(zM1_mid ^ 2 / 2))
              + Real.exp (-(zM2_mid ^ 2 / 2)))
          + 75 * (ρ_mid / (1 - c_dr)) * Real.exp (-(7 / 8 : ℝ) * (c_dr * T₀) / M_mid)
          + 32 * ρ_unif * M_bar / T₁) := by
  intro sw raw W
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2) ∧ ∀ j ∈ Finset.range N,
          0 < backlog (raw q.1 q.2) (t₀ + ((j + 1 : ℕ) : ℝ) * h)}
      ⊆ {q | ∃ S ∈ (Finset.range N).powersetCard k,
            ∀ j ∈ S, 0 < raw q.1 q.2 (t₀ + ((j + 1 : ℕ) : ℝ) * h)
              - raw q.1 q.2 (t₀ + (j : ℝ) * h)}
        ∪ {q | Tame (raw q.1 q.2)
            ∧ a_cut < backlog (raw q.1 q.2) t₀ + (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀)} := by
    intro q ⟨htame, hall⟩
    have hraw_mono : Monotone (raw q.1 q.2) :=
      switchedCoxRaw_monotone (pausedPath_zero _) (pausedPath_monotone _) hlam
        (hcont₁ q.1) (hcont₂ q.1) (hnn₁ q.1) (hnn₂ q.1) (hbdd₁ q.1) (hbdd₂ q.1)
        (hm₁ q.1) (hm₂ q.1) (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
    rcases backlog_all_pos_dichotomy htame hraw_mono t₀ hh hk hall with hj | hbl
    · exact Or.inl hj
    · exact Or.inr ⟨htame, lt_of_lt_of_le ha_lt hbl⟩
  have h1 := condMeasure_cox_multiRegime_k_slots_jump_le swCoord swVal hsw_m hsw_law hlam
    hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hind hlaw₁ hlaw₂ pLd pM1 pM2 vLd vM1 vM2
    hvLd_m hvM1_m hvM2_m hdisjLd hdisjM1 hdisjM2 hLd_law hM1_law hM2_law
    (t₀ := t₀) hh.le hρj hμ hzLd_j hzM1_j hzM2_j (N := N) (k := k)
    hload_j hmean1_j hmean2_j hraw_meas
  have h2 := condMeasure_cox_multiRegime_backlog_add_inc_gt_le swCoord swVal hsw_m hsw_law hlam
    hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂
    hρu0 hρu4 hMbar hload_unif P_m hsw_no_m hmean_only_m hmean_meas hmean_int
    pLd pM1 pM2 vLd vM1 vM2 hvLd_m hvM1_m hvM2_m hdisjLd hdisjM1 hdisjM2
    hLd_law hM1_law hM2_law (t₀ := t₀) hW_nn hscale hT₀ hT₀₁ hc0 hc1
    hρ₀0 hρ₀64 hM₀ ha₀ hzLd₀ hzM1₀ hzM2₀ hload₀ hmean1₀ hmean2₀
    hρm0 hρm64 hMm ha_mid hzLd_m hzM1_m hzM2_m hload_m hmean1_m hmean2_m hraw_meas
  calc condMeasure _
      ≤ condMeasure _ + condMeasure _ := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ := add_le_add h1 h2
    _ = ENNReal.ofReal _ := by
        have h1c : 0 < 1 - c_dr := sub_pos.mpr hc1
        have hscale0 : 0 < scale := by linarith
        have hT₁ : 0 < T₁ := lt_of_lt_of_le hT₀ hT₀₁
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [W]; ring

end MultiRegimeArqEscape

end Unisono.Solutions.Adaptive.Unified
