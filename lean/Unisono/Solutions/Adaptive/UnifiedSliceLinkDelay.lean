/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceAggregates

/-!
# Uniform Interval-Sup Link/Host Delay and Random-Release Packet-Loss Bounds on `UnifiedWorld`

Completes the static-slice probability engine on `condMeasure` for any static hyperparameter
point `θ_s`:

1. **Uniform interval-sup redraw-jitter & dynamic baseline bounds (`Section 1`):**
   - `condMeasure_txJitter_interval_gt_le`, `condMeasure_rxJitter_interval_gt_le`,
     `condMeasure_ownJitter_interval_gt_le` (uniform over all `t ∈ [t₀, t₀ + W]`).
   - `condMeasure_dynBaseDelay_interval_gt_le` (uniform over all `rel ∈ [t₀, t₀ + W]` and all `ct`).
2. **Uniform random-release per-packet jitter, MAC retry, and `k`-of-`n` loss (`Section 2`):**
   - `condMeasure_pktJitter_set_gt_le` (uniform over `pkt ∈ S` and `rel ∈ [t₀, t₀ + W]`).
   - `condMeasure_macRetryDelay_set_gt_le` (uniform over `pkt ∈ S`, `rel ∈ [t₀, t₀ + W]`, all `ct`).
   - `condMeasure_pkt_loss_k_of_n_randRel_le` (`k`-of-`n` independent drop + MAC exhaustion bound
     for arbitrary **random** FIFO release times `relOf pkt q ∈ [t₀, t₀ + W]`).
3. **Deterministic master link-delivery and loss bridge (`Section 3`):**
   - `observed_sub_le_of_good` and `lost_iff_of_no_storms`: combines all host, link, and channel
     events into a sharp end-to-end bound on `observed θ ω dep i j s pkt - s` and exact
     storm-free `lost` characterization.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_monotone
  pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub backlog)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Uniform interval-sup redraw-jitter and dynamic baseline bounds -/

section IntervalJitterBounds

private theorem splitDynHyper_not_ld {P : DynHyperCoord H R → Prop} [DecidablePred P]
    {c : DynHyperCoord H R} (hc : ¬ P c)
    (u u' : (x : {x : DynHyperCoord H R // P x}) → x.1.1.Val)
    (v : (x : {x : DynHyperCoord H R // ¬ P x}) → x.1.1.Val) :
    (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v) c
      = (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u', v) c := by
  have h1 : (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  have h2 : (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u', v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  exact h1.trans h2.symm

private theorem splitDynHyper_yes_ld {P : DynHyperCoord H R → Prop} [DecidablePred P]
    {c : DynHyperCoord H R} (hc : P c)
    (u : (x : {x : DynHyperCoord H R // P x}) → x.1.1.Val)
    (v v' : (x : {x : DynHyperCoord H R // ¬ P x}) → x.1.1.Val) :
    (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v) c
      = (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v') c := by
  have h1 : (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v) c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  have h2 : (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v') c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  exact h1.trans h2.symm

private theorem switch_pos_on_Icc_ld {sw : DynHyperSpace H R → Cells}
    (hmp : MeasurePreserving sw dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {lamSw t₀ W : ℝ} (hlam : 0 ≤ lamSw) (hW : 0 ≤ W) :
    dynHyperMeasure {θ_d : DynHyperSpace H R |
        0 < pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀)}
      ≤ ENNReal.ofReal (lamSw * W) := by
  have hle : lamSw * t₀ ≤ lamSw * (t₀ + W) := by nlinarith
  have hdir0 : Measure.dirac (1 : ℝ) (Set.Iic (0 : ℝ)) = 0 := by simp
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hdir0 hle
  have hm_sub : Measurable fun c : Cells =>
      pausedPath c (lamSw * (t₀ + W)) - pausedPath c (lamSw * t₀) :=
    (measurable_pausedPath _).sub (measurable_pausedPath _)
  have hm_tot : Measurable fun θ_d : DynHyperSpace H R =>
      pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀) :=
    hm_sub.comp hmp.measurable
  have hmap : Measure.map (fun θ_d : DynHyperSpace H R =>
        pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
        dynHyperMeasure
      = pauseLaw (Real.toNNReal (1 * (lamSw * (t₀ + W) - lamSw * t₀)))
          (Measure.dirac (1 : ℝ)) := by
    have hcomp : (fun θ_d : DynHyperSpace H R =>
          pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
        = (fun c : Cells => pausedPath c (lamSw * (t₀ + W)) - pausedPath c (lamSw * t₀)) ∘ sw :=
      rfl
    rw [hcomp, ← Measure.map_map hm_sub hmp.measurable, hmp.map_eq]
    exact hlaw.map_eq
  change dynHyperMeasure ((fun θ_d : DynHyperSpace H R =>
    pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀)) ⁻¹' Set.Ioi 0) ≤ _
  rw [← Measure.map_apply hm_tot measurableSet_Ioi, hmap]
  have hsub_ne : Set.Ioi (0 : ℝ) ⊆ {x : ℝ | x ≠ 0} := fun x hx => ne_of_gt (Set.mem_Ioi.mp hx)
  refine (measure_mono hsub_ne).trans ((pauseLaw_dirac_one_ne_zero_le _).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have heq : (1 : ℝ) * (lamSw * (t₀ + W) - lamSw * t₀) = lamSw * W := by ring
  rw [Real.coe_toNNReal _ (by rw [heq]; exact mul_nonneg hlam hW), heq]

/-- On a switch-free interval `[t₀, t₀ + W]`, `cumIntensity` has increment `W * rate m₀`. -/
private theorem cumIntensity_sub_of_no_switch {sw : Time → ℝ} (hm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) (rate : ℤ → ℝ) {t₀ W : Time} (hW : 0 ≤ W)
    (hsw_eq : sw (lamSw * (t₀ + W)) = sw (lamSw * t₀)) :
    cumIntensity sw lamSw rate (t₀ + W) - cumIntensity sw lamSw rate t₀
      = W * rate (regimeIdx sw lamSw t₀) := by
  rw [cumIntensity_sub hm hlam rate t₀ (t₀ + W)]
  have hcongr : Set.EqOn (fun u => rate (regimeIdx sw lamSw u))
      (fun _ => rate (regimeIdx sw lamSw t₀)) (Set.uIcc t₀ (t₀ + W)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hlo := hm (mul_le_mul_of_nonneg_left hu.1 hlam)
    have hhi := hm (mul_le_mul_of_nonneg_left hu.2 hlam)
    have hval : sw (lamSw * u) = sw (lamSw * t₀) := by linarith
    show rate ⌊sw (lamSw * u)⌋ = rate ⌊sw (lamSw * t₀)⌋
    rw [hval]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Generic uniform interval-sup tail for a regime-switched `cumIntensity`-redrawn jitter process
`scale(m) * exp(vol(m) * tanh(gp(t))) * max 0 (ω (cExp ⌊pausedPath(ω cCnt) (clk t)⌋))`
over `t ∈ [t₀, t₀ + W]`. -/
private theorem condMeasure_cumIntensity_jitter_interval_gt_le
    {cSw : DynHyperCoord H R} (valSw : cSw.1.Val → Cells) (hSw_m : Measurable valSw)
    (hSw_law : Measure.map valSw (hyperCoordLaw cSw.1) = cellsLaw 1 (Measure.dirac (1 : ℝ)))
    {lamSw : ℝ} (hlam : 0 < lamSw)
    {cRate cScale : ℤ → DynHyperCoord H R}
    (valRate : ∀ m, (cRate m).1.Val → ℝ) (hRate_m0 : ∀ m, Measurable (valRate m))
    (valScale : ∀ m, (cScale m).1.Val → ℝ) (hScale_m0 : ∀ m, Measurable (valScale m))
    (hRate_law : ∀ m, Measure.map (valRate m) (hyperCoordLaw (cRate m).1) = gaussianReal 0 1)
    (hScale_law : ∀ m, Measure.map (valScale m) (hyperCoordLaw (cScale m).1) = gaussianReal 0 1)
    (hSw_ne_Rate : ∀ m, cSw ≠ cRate m) (hSw_ne_Scale : ∀ m, cSw ≠ cScale m)
    (rateOf : ℝ → ℝ) (hRate_m : Measurable rateOf) (hRate_nn : ∀ z, 0 ≤ rateOf z)
    {r_hi z_r : ℝ} (hzr : 0 ≤ z_r) (hRate_le : ∀ z ≤ z_r, rateOf z ≤ r_hi)
    (cCnt : DynCoord H R) (valCnt : cCnt.Val → Cells) (hCnt_m : Measurable valCnt)
    (hCnt_law : Measure.map valCnt (dynCoordLaw cCnt) = cellsLaw 1 (Measure.dirac (1 : ℝ)))
    (cExp : ℤ → DynCoord H R) (valExp : ∀ k, (cExp k).Val → ℝ)
    (hExp_m : ∀ k, Measurable (valExp k))
    (hExp_law : ∀ k, Measure.map (valExp k) (dynCoordLaw (cExp k)) = unitExp)
    (hdisj : ∀ k, cCnt ≠ cExp k)
    (jitter : DynHyperSpace H R → DynSpace H R → Time → ℝ)
    {t₀ W z_s u C : ℝ} (hW : 0 ≤ W) (hzs : 0 ≤ z_s) (hu : 0 ≤ u) (hr_hi : 0 ≤ r_hi) (M : ℕ)
    (hbound : ∀ (θ_d : DynHyperSpace H R) (ω : DynSpace H R) (t : Time),
      t ∈ Set.Icc t₀ (t₀ + W) →
      let m := regimeIdx (pausedPath (valSw (θ_d cSw))) lamSw t₀
      let clk := fun s => cumIntensity (pausedPath (valSw (θ_d cSw))) lamSw
        (fun n => rateOf (valRate n (θ_d (cRate n)))) s
      regimeIdx (pausedPath (valSw (θ_d cSw))) lamSw t = m →
      valScale m (θ_d (cScale m)) ≤ z_s →
      valExp ⌊pausedPath (valCnt (ω cCnt)) (clk t)⌋
        (ω (cExp ⌊pausedPath (valCnt (ω cCnt)) (clk t)⌋)) ≤ u →
      jitter θ_d ω t ≤ C) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W), C < jitter q.1 q.2 t}
      ≤ ENNReal.ofReal (2 * lamSw * W + Real.exp (-(z_r ^ 2 / 2)) + Real.exp (-(z_s ^ 2 / 2))
          + Real.exp (-(M : ℝ) + (W * r_hi) * (Real.exp 1 - 1))
          + ((M + 1 : ℕ) : ℝ) * Real.exp (-u)) := by
  let swOf : DynHyperSpace H R → Cells := fun θ_d => valSw (θ_d cSw)
  have hSw_mp : MeasurePreserving swOf dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
    have hmp := mp_dynHyper_coord (H := H) (R := R) cSw
    refine ⟨hSw_m.comp hmp.measurable, ?_⟩
    have hcomp : swOf = valSw ∘ (fun θ_d : DynHyperSpace H R => θ_d cSw) := rfl
    rw [hcomp, ← Measure.map_map hSw_m hmp.measurable, hmp.map_eq, hSw_law]
  have hRate_mp : ∀ m, MeasurePreserving (fun θ_d : DynHyperSpace H R =>
        valRate m (θ_d (cRate m))) dynHyperMeasure (gaussianReal 0 1) := fun m => by
    have hmp := mp_dynHyper_coord (H := H) (R := R) (cRate m)
    refine ⟨(hRate_m0 m).comp hmp.measurable, ?_⟩
    have hcomp : (fun θ_d : DynHyperSpace H R => valRate m (θ_d (cRate m)))
        = valRate m ∘ (fun θ_d => θ_d (cRate m)) := rfl
    rw [hcomp, ← Measure.map_map (hRate_m0 m) hmp.measurable, hmp.map_eq, hRate_law m]
  have hScale_mp : ∀ m, MeasurePreserving (fun θ_d : DynHyperSpace H R =>
        valScale m (θ_d (cScale m))) dynHyperMeasure (gaussianReal 0 1) := fun m => by
    have hmp := mp_dynHyper_coord (H := H) (R := R) (cScale m)
    refine ⟨(hScale_m0 m).comp hmp.measurable, ?_⟩
    have hcomp : (fun θ_d : DynHyperSpace H R => valScale m (θ_d (cScale m)))
        = valScale m ∘ (fun θ_d => θ_d (cScale m)) := rfl
    rw [hcomp, ← Measure.map_map (hScale_m0 m) hmp.measurable, hmp.map_eq, hScale_law m]
  let mOf : DynHyperSpace H R → ℤ := fun θ_d => regimeIdx (pausedPath (swOf θ_d)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp hSw_mp.measurable)
  let clk : DynHyperSpace H R → Time → Time := fun θ_d s =>
    cumIntensity (pausedPath (swOf θ_d)) lamSw
      (fun n => rateOf (valRate n (θ_d (cRate n)))) s
  have hclk_mono : ∀ θ_d, Monotone (clk θ_d) := fun θ_d =>
    cumIntensity_mono (pausedPath_monotone _) hlam.le (fun n => hRate_nn _)
  have hclk_m : ∀ s, Measurable fun θ_d => clk θ_d s := fun s =>
    measurable_cumIntensity_all (fun t => (measurable_pausedPath t).comp hSw_mp.measurable)
      (fun _ t => pausedPath_rightContinuous _ t) measurable_const
      (fun n => hRate_m.comp (hRate_mp n).measurable) s
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (swOf θ_d) (lamSw * (t₀ + W)) - pausedPath (swOf θ_d) (lamSw * t₀)}
  let E_s : Set (DynHyperSpace H R) :=
    {θ_d | z_s < valScale (mOf θ_d) (θ_d (cScale (mOf θ_d)))}
  let E_exp : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | ∃ t ∈ Set.Icc t₀ (t₀ + W),
      u < valExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)⌋
            (q.2 (cExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)⌋))}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W), C < jitter q.1 q.2 t}
      ⊆ (E_sw ×ˢ Set.univ) ∪ ((E_s ×ˢ Set.univ) ∪ E_exp) := by
    intro q ⟨t, ht, hgt⟩
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl ⟨hsw, Set.mem_univ _⟩
    · right
      by_cases hs : q.1 ∈ E_s
      · exact Or.inl ⟨hs, Set.mem_univ _⟩
      · right
        by_contra hexp
        have hsw_eq : pausedPath (swOf q.1) (lamSw * (t₀ + W))
            = pausedPath (swOf q.1) (lamSw * t₀) := by
          have hle := pausedPath_monotone (swOf q.1)
            (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
          simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw; linarith
        have hreg : regimeIdx (pausedPath (swOf q.1)) lamSw t = mOf q.1 := by
          have hlo := pausedPath_monotone (swOf q.1) (mul_le_mul_of_nonneg_left ht.1 hlam.le)
          have hhi := pausedPath_monotone (swOf q.1) (mul_le_mul_of_nonneg_left ht.2 hlam.le)
          change ⌊pausedPath (swOf q.1) (lamSw * t)⌋ = ⌊pausedPath (swOf q.1) (lamSw * t₀)⌋
          rw [show pausedPath (swOf q.1) (lamSw * t) = pausedPath (swOf q.1) (lamSw * t₀) by
            linarith]
        have hzs' : valScale (mOf q.1) (q.1 (cScale (mOf q.1))) ≤ z_s := by
          simp only [E_s, Set.mem_ofPred_eq, not_lt] at hs; exact hs
        have hu' : valExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)⌋
            (q.2 (cExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)⌋)) ≤ u := by
          by_contra hlt; push Not at hlt; exact hexp ⟨t, ht, hlt⟩
        linarith [hbound q.1 q.2 t ht hreg hzs' hu']
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl (measure_union_le _ _)).trans ?_
  have hP_sw : condMeasure (E_sw ×ˢ Set.univ) ≤ ENNReal.ofReal (lamSw * W) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact switch_pos_on_Icc_ld hSw_mp hlam.le hW
  let P_s : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = cScale m
  classical
  have hP_s : condMeasure (E_s ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-(z_s ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P_s
      (fun u1 v u2 => congrArg (fun x => pausedPath (valSw x))
        (splitDynHyper_not_ld (fun ⟨m, hm⟩ => hSw_ne_Scale m hm) u1 u2 v))
      (fun m u1 v1 v2 => congrArg (valScale m)
        (splitDynHyper_yes_ld (P := P_s) ⟨m, rfl⟩ u1 v1 v2))
      hScale_mp hzs
  have hP_exp := condMeasure_randomIdx_interval_unitExp_gt_le hclk_mono hclk_m
    cCnt valCnt hCnt_m hCnt_law cExp valExp hExp_m hExp_law hdisj
    (t₀ := t₀) (W := W) (C_hi := W * r_hi) (u := u) hW (mul_nonneg hW hr_hi) hu M
  let E_r : Set (DynHyperSpace H R) :=
    {θ_d | z_r < valRate (mOf θ_d) (θ_d (cRate (mOf θ_d)))}
  have hclk_sub : {θ_d : DynHyperSpace H R | W * r_hi < clk θ_d (t₀ + W) - clk θ_d t₀}
      ⊆ E_sw ∪ E_r := by
    intro θ_d hgt
    by_cases hsw : θ_d ∈ E_sw
    · exact Or.inl hsw
    · right
      by_contra hr
      simp only [E_r, Set.mem_ofPred_eq, not_lt] at hr
      have hsw_eq : pausedPath (swOf θ_d) (lamSw * (t₀ + W))
          = pausedPath (swOf θ_d) (lamSw * t₀) := by
        have hle := pausedPath_monotone (swOf θ_d)
          (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
        simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw; linarith
      have hinc := cumIntensity_sub_of_no_switch (pausedPath_monotone (swOf θ_d)) hlam.le
        (fun n => rateOf (valRate n (θ_d (cRate n)))) hW hsw_eq
      have hle : W * rateOf (valRate (mOf θ_d) (θ_d (cRate (mOf θ_d)))) ≤ W * r_hi :=
        mul_le_mul_of_nonneg_left (hRate_le _ hr) hW
      change W * r_hi < cumIntensity _ _ _ (t₀ + W) - cumIntensity _ _ _ t₀ at hgt
      linarith
  let P_r : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = cRate m
  have hP_r : dynHyperMeasure E_r ≤ ENNReal.ofReal (Real.exp (-(z_r ^ 2 / 2))) :=
    dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P_r
      (fun u1 v u2 => congrArg (fun x => pausedPath (valSw x))
        (splitDynHyper_not_ld (fun ⟨m, hm⟩ => hSw_ne_Rate m hm) u1 u2 v))
      (fun m u1 v1 v2 => congrArg (valRate m)
        (splitDynHyper_yes_ld (P := P_r) ⟨m, rfl⟩ u1 v1 v2))
      hRate_mp hzr
  have hP_clk : dynHyperMeasure {θ_d : DynHyperSpace H R |
        W * r_hi < clk θ_d (t₀ + W) - clk θ_d t₀}
      ≤ ENNReal.ofReal (lamSw * W) + ENNReal.ofReal (Real.exp (-(z_r ^ 2 / 2))) :=
    (measure_mono hclk_sub).trans ((measure_union_le _ _).trans
      (add_le_add (switch_pos_on_Icc_ld hSw_mp hlam.le hW) hP_r))
  have htot := add_le_add hP_sw (add_le_add hP_s (hP_exp.trans (add_le_add hP_clk le_rfl)))
  refine htot.trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hlam.le hW) (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hlam.le hW) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- **Uniform interval-sup `txJitter` bound over `[t₀, t₀ + W]`:**
if `(8 / 100000) * exp ((8 / 5) * xi_hi + (7 / 20) * z_s + 1) * u ≤ C`, then
`P(∃ t ∈ [t₀, t₀ + W], C < txJitter θ ω h t)` is bounded by switching, Gaussian, Poisson, and
exponential tails. -/
theorem condMeasure_txJitter_interval_gt_le (h : H) (θ_s : StaticHyperSpace H R)
    {xi_hi t₀ W z_r z_s u C : ℝ} {M : ℕ}
    (hxi : staticXiNet θ_s h ≤ xi_hi) (hW : 0 ≤ W) (hzr : 0 ≤ z_r) (hzs : 0 ≤ z_s) (hu : 0 ≤ u)
    (hC : (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * xi_hi + (7 / 20 : ℝ) * z_s + 1) * u ≤ C) :
    let r_hi : ℝ := 10 * Real.exp ((1 / 2 : ℝ) * xi_hi + (2 / 5 : ℝ) * z_r)
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          C < PathSample.txJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h t}
      ≤ ENNReal.ofReal (2 * staticHostSwRate θ_s h * W
          + Real.exp (-(z_r ^ 2 / 2)) + Real.exp (-(z_s ^ 2 / 2))
          + Real.exp (-(M : ℝ) + (W * r_hi) * (Real.exp 1 - 1))
          + ((M + 1 : ℕ) : ℝ) * Real.exp (-u)) := by
  intro r_hi
  have hmain := condMeasure_cumIntensity_jitter_interval_gt_le
    (cSw := ⟨.swHostCells h, rfl⟩) (valSw := id) measurable_id (by simp [hyperCoordLaw])
    (lamSw := staticHostSwRate θ_s h) (PathSample.logNorm_pos _ _ _)
    (cRate := fun m => ⟨.hostRegimeParam h 10 m, rfl⟩)
    (cScale := fun m => ⟨.hostRegimeParam h 11 m, rfl⟩)
    (valRate := fun _ => id) (fun _ => measurable_id)
    (valScale := fun _ => id) (fun _ => measurable_id)
    (fun _ => by simp [hyperCoordLaw]) (fun _ => by simp [hyperCoordLaw])
    (fun _ h' => absurd (congrArg Subtype.val h') (by simp))
    (fun _ h' => absurd (congrArg Subtype.val h') (by simp))
    (rateOf := fun z => PathSample.logNorm (Real.log 10 + (1 / 2) * staticXiNet θ_s h) (2 / 5) z)
    (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul measurable_id)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (r_hi := r_hi) (z_r := z_r) hzr
    (fun z hz => by
      unfold PathSample.logNorm
      dsimp only [r_hi]
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      linarith)
    (cCnt := .txJitCount h) (valCnt := id) measurable_id (by simp [dynCoordLaw])
    (cExp := fun k => .txJitExp h k) (valExp := fun _ => id) (fun _ => measurable_id)
    (fun _ => by simp [dynCoordLaw]) (fun _ h' => by cases h')
    (jitter := fun θ_d ω t => PathSample.txJitter (sliceHyper θ_s θ_d) (extractDyn ω) h t)
    (t₀ := t₀) (W := W) (z_s := z_s) (u := u) (C := C) hW hzs hu
    (by dsimp only [r_hi]; positivity) M
    (fun θ_d ω t _ hreg hzs' hu' => by
      unfold PathSample.txJitter
      have hreg' : PathSample.hostRegime (sliceHyper θ_s θ_d) h t
          = regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t₀ := hreg
      rw [hreg']
      have hsc : PathSample.logNorm (Real.log (8 / 100000) + (8 / 5) * PathSample.xiNet
            (sliceHyper θ_s θ_d) h) (7 / 20)
            (sliceHyper θ_s θ_d (.hostRegimeParam h 11
              (regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t₀)))
          ≤ (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * xi_hi + (7 / 20 : ℝ) * z_s) := by
        unfold PathSample.logNorm
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hxi' : PathSample.xiNet (sliceHyper θ_s θ_d) h ≤ xi_hi := hxi
        have hzs'' : sliceHyper θ_s θ_d (.hostRegimeParam h 11
          (regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t₀)) ≤ z_s :=
          hzs'
        linarith
      have hvol : Real.exp (sigmoid (-1 / 2 + (1 / 2) * sliceHyper θ_s θ_d (.hostRegimeParam h 12
            (regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t₀)))
            * Real.tanh (PathSample.hostGP (sliceHyper θ_s θ_d) h 2 t))
          ≤ Real.exp 1 := Real.exp_le_exp.mpr (sigmoid_mul_tanh_le_one _ _)
      have hlvl : max 0 (extractDyn ω (.txJitExp h
            ⌊extractDyn ω (.txJitCount h) (cumIntensity (sliceHyper θ_s θ_d (.swHostCells h))
              (PathSample.hostSwRate (sliceHyper θ_s θ_d) h)
              (PathSample.txJitRate (sliceHyper θ_s θ_d) h) t)⌋)) ≤ u :=
        max_le hu hu'
      calc _ ≤ ((8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * xi_hi + (7 / 20 : ℝ) * z_s))
            * Real.exp 1 * u :=
            mul_le_mul (mul_le_mul hsc hvol (Real.exp_pos _).le (by positivity))
              hlvl (le_max_left _ _) (by positivity)
        _ = (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * xi_hi + (7 / 20 : ℝ) * z_s + 1) * u := by
            rw [mul_assoc (8 / 100000 : ℝ), ← Real.exp_add]
        _ ≤ C := hC)
  refine (measure_mono ?_).trans hmain
  intro q ⟨t, ht, hgt⟩
  rw [sliceHyper_eq θ_s q] at hgt
  exact ⟨t, ht, hgt⟩

/-- **Uniform interval-sup `rxJitter` bound over `[t₀, t₀ + W]`:**
if `(8 / 100000) * exp ((8 / 5) * xi_hi + (7 / 20) * z_s + 1) * u ≤ C`, then
`P(∃ t ∈ [t₀, t₀ + W], C < rxJitter θ ω h t)` is bounded by switching, Gaussian, Poisson, and
exponential tails. -/
theorem condMeasure_rxJitter_interval_gt_le (h : H) (θ_s : StaticHyperSpace H R)
    {xi_hi t₀ W z_r z_s u C : ℝ} {M : ℕ}
    (hxi : staticXiNet θ_s h ≤ xi_hi) (hW : 0 ≤ W) (hzr : 0 ≤ z_r) (hzs : 0 ≤ z_s) (hu : 0 ≤ u)
    (hC : (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * xi_hi + (7 / 20 : ℝ) * z_s + 1) * u ≤ C) :
    let r_hi : ℝ := 10 * Real.exp ((1 / 2 : ℝ) * xi_hi + (2 / 5 : ℝ) * z_r)
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          C < PathSample.rxJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h t}
      ≤ ENNReal.ofReal (2 * staticHostSwRate θ_s h * W
          + Real.exp (-(z_r ^ 2 / 2)) + Real.exp (-(z_s ^ 2 / 2))
          + Real.exp (-(M : ℝ) + (W * r_hi) * (Real.exp 1 - 1))
          + ((M + 1 : ℕ) : ℝ) * Real.exp (-u)) := by
  intro r_hi
  have hmain := condMeasure_cumIntensity_jitter_interval_gt_le
    (cSw := ⟨.swHostCells h, rfl⟩) (valSw := id) measurable_id (by simp [hyperCoordLaw])
    (lamSw := staticHostSwRate θ_s h) (PathSample.logNorm_pos _ _ _)
    (cRate := fun m => ⟨.hostRegimeParam h 13 m, rfl⟩)
    (cScale := fun m => ⟨.hostRegimeParam h 14 m, rfl⟩)
    (valRate := fun _ => id) (fun _ => measurable_id)
    (valScale := fun _ => id) (fun _ => measurable_id)
    (fun _ => by simp [hyperCoordLaw]) (fun _ => by simp [hyperCoordLaw])
    (fun _ h' => absurd (congrArg Subtype.val h') (by simp))
    (fun _ h' => absurd (congrArg Subtype.val h') (by simp))
    (rateOf := fun z => PathSample.logNorm (Real.log 10 + (1 / 2) * staticXiNet θ_s h) (2 / 5) z)
    (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul measurable_id)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (r_hi := r_hi) (z_r := z_r) hzr
    (fun z hz => by
      unfold PathSample.logNorm
      dsimp only [r_hi]
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      linarith)
    (cCnt := .rxJitCount h) (valCnt := id) measurable_id (by simp [dynCoordLaw])
    (cExp := fun k => .rxJitExp h k) (valExp := fun _ => id) (fun _ => measurable_id)
    (fun _ => by simp [dynCoordLaw]) (fun _ h' => by cases h')
    (jitter := fun θ_d ω t => PathSample.rxJitter (sliceHyper θ_s θ_d) (extractDyn ω) h t)
    (t₀ := t₀) (W := W) (z_s := z_s) (u := u) (C := C) hW hzs hu
    (by dsimp only [r_hi]; positivity) M
    (fun θ_d ω t _ hreg hzs' hu' => by
      unfold PathSample.rxJitter
      have hreg' : PathSample.hostRegime (sliceHyper θ_s θ_d) h t
          = regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t₀ := hreg
      rw [hreg']
      have hsc : PathSample.logNorm (Real.log (8 / 100000) + (8 / 5) * PathSample.xiNet
            (sliceHyper θ_s θ_d) h) (7 / 20)
            (sliceHyper θ_s θ_d (.hostRegimeParam h 14
              (regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t₀)))
          ≤ (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * xi_hi + (7 / 20 : ℝ) * z_s) := by
        unfold PathSample.logNorm
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hxi' : PathSample.xiNet (sliceHyper θ_s θ_d) h ≤ xi_hi := hxi
        have hzs'' : sliceHyper θ_s θ_d (.hostRegimeParam h 14
          (regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t₀)) ≤ z_s :=
          hzs'
        linarith
      have hvol : Real.exp (sigmoid (-1 / 2 + (1 / 2) * sliceHyper θ_s θ_d (.hostRegimeParam h 15
            (regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t₀)))
            * Real.tanh (PathSample.hostGP (sliceHyper θ_s θ_d) h 3 t))
          ≤ Real.exp 1 := Real.exp_le_exp.mpr (sigmoid_mul_tanh_le_one _ _)
      have hlvl : max 0 (extractDyn ω (.rxJitExp h
            ⌊extractDyn ω (.rxJitCount h) (cumIntensity (sliceHyper θ_s θ_d (.swHostCells h))
              (PathSample.hostSwRate (sliceHyper θ_s θ_d) h)
              (PathSample.rxJitRate (sliceHyper θ_s θ_d) h) t)⌋)) ≤ u :=
        max_le hu hu'
      calc _ ≤ ((8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * xi_hi + (7 / 20 : ℝ) * z_s))
            * Real.exp 1 * u :=
            mul_le_mul (mul_le_mul hsc hvol (Real.exp_pos _).le (by positivity))
              hlvl (le_max_left _ _) (by positivity)
        _ = (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * xi_hi + (7 / 20 : ℝ) * z_s + 1) * u := by
            rw [mul_assoc (8 / 100000 : ℝ), ← Real.exp_add]
        _ ≤ C := hC)
  refine (measure_mono ?_).trans hmain
  intro q ⟨t, ht, hgt⟩
  rw [sliceHyper_eq θ_s q] at hgt
  exact ⟨t, ht, hgt⟩

/-- **Uniform interval-sup `ownJitter` bound over `[t₀, t₀ + W]`:**
if `(1 / 10000) * exp ((8 / 5) * wn_hi + (7 / 20) * z_s + 1) * u ≤ C`, then
`P(∃ t ∈ [t₀, t₀ + W], C < ownJitter θ ω i j t)` is bounded by switching, Gaussian, Poisson, and
exponential tails. -/
theorem condMeasure_ownJitter_interval_gt_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R)
    {wn_hi t₀ W z_r z_s u C : ℝ} {M : ℕ}
    (hwn : staticXiPairNet θ_s i j ≤ wn_hi) (hW : 0 ≤ W) (hzr : 0 ≤ z_r) (hzs : 0 ≤ z_s)
    (hu : 0 ≤ u)
    (hC : (1 / 10000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z_s + 1) * u ≤ C) :
    let r_hi : ℝ := 15 * Real.exp ((1 / 2 : ℝ) * wn_hi + (2 / 5 : ℝ) * z_r)
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          C < PathSample.ownJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j t}
      ≤ ENNReal.ofReal (2 * staticLinkSwRate θ_s i j * W
          + Real.exp (-(z_r ^ 2 / 2)) + Real.exp (-(z_s ^ 2 / 2))
          + Real.exp (-(M : ℝ) + (W * r_hi) * (Real.exp 1 - 1))
          + ((M + 1 : ℕ) : ℝ) * Real.exp (-u)) := by
  intro r_hi
  have hmain := condMeasure_cumIntensity_jitter_interval_gt_le
    (cSw := ⟨.swLinkCells i j, rfl⟩) (valSw := id) measurable_id (by simp [hyperCoordLaw])
    (lamSw := staticLinkSwRate θ_s i j) (PathSample.logNorm_pos _ _ _)
    (cRate := fun m => ⟨.linkRegimeParam i j 19 m, rfl⟩)
    (cScale := fun m => ⟨.linkRegimeParam i j 20 m, rfl⟩)
    (valRate := fun _ => id) (fun _ => measurable_id)
    (valScale := fun _ => id) (fun _ => measurable_id)
    (fun _ => by simp [hyperCoordLaw]) (fun _ => by simp [hyperCoordLaw])
    (fun _ h' => absurd (congrArg Subtype.val h') (by simp))
    (fun _ h' => absurd (congrArg Subtype.val h') (by simp))
    (rateOf := fun z =>
      PathSample.logNorm (Real.log 15 + (1 / 2) * staticXiPairNet θ_s i j) (2 / 5) z)
    (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul measurable_id)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (r_hi := r_hi) (z_r := z_r) hzr
    (fun z hz => by
      unfold PathSample.logNorm
      dsimp only [r_hi]
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      linarith)
    (cCnt := .ownJitCount i j) (valCnt := id) measurable_id (by simp [dynCoordLaw])
    (cExp := fun k => .ownJitExp i j k) (valExp := fun _ => id) (fun _ => measurable_id)
    (fun _ => by simp [dynCoordLaw]) (fun _ h' => by cases h')
    (jitter := fun θ_d ω t => PathSample.ownJitter (sliceHyper θ_s θ_d) (extractDyn ω) i j t)
    (t₀ := t₀) (W := W) (z_s := z_s) (u := u) (C := C) hW hzs hu
    (by dsimp only [r_hi]; positivity) M
    (fun θ_d ω t _ hreg hzs' hu' => by
      unfold PathSample.ownJitter
      have hreg' : PathSample.linkRegime (sliceHyper θ_s θ_d) i j t
          = regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩))
              (staticLinkSwRate θ_s i j) t₀ := hreg
      rw [hreg']
      have hsc : PathSample.logNorm (Real.log (1 / 10000) + (8 / 5) * PathSample.xiPairNet
            (sliceHyper θ_s θ_d) i j) (7 / 20)
            (sliceHyper θ_s θ_d (.linkRegimeParam i j 20
              (regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩))
                (staticLinkSwRate θ_s i j) t₀)))
          ≤ (1 / 10000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z_s) := by
        unfold PathSample.logNorm
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hwn' : PathSample.xiPairNet (sliceHyper θ_s θ_d) i j ≤ wn_hi := hwn
        have hzs'' : sliceHyper θ_s θ_d (.linkRegimeParam i j 20
          (regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩))
            (staticLinkSwRate θ_s i j) t₀)) ≤ z_s := hzs'
        linarith
      have hvol : Real.exp (sigmoid (-1 / 2 + (1 / 2) * sliceHyper θ_s θ_d (.linkRegimeParam i j 21
            (regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩))
              (staticLinkSwRate θ_s i j) t₀)))
            * Real.tanh (PathSample.linkGP (sliceHyper θ_s θ_d) i j 4 t))
          ≤ Real.exp 1 := Real.exp_le_exp.mpr (sigmoid_mul_tanh_le_one _ _)
      have hlvl : max 0 (extractDyn ω (.ownJitExp i j
            ⌊extractDyn ω (.ownJitCount i j) (cumIntensity (sliceHyper θ_s θ_d (.swLinkCells i j))
              (PathSample.linkSwRate (sliceHyper θ_s θ_d) i j)
              (PathSample.ownJitRate (sliceHyper θ_s θ_d) i j) t)⌋)) ≤ u :=
        max_le hu hu'
      calc _ ≤ ((1 / 10000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z_s))
            * Real.exp 1 * u :=
            mul_le_mul (mul_le_mul hsc hvol (Real.exp_pos _).le (by positivity))
              hlvl (le_max_left _ _) (by positivity)
        _ = (1 / 10000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z_s + 1) * u := by
            rw [mul_assoc (1 / 10000 : ℝ), ← Real.exp_add]
        _ ≤ C := hC)
  refine (measure_mono ?_).trans hmain
  intro q ⟨t, ht, hgt⟩
  rw [sliceHyper_eq θ_s q] at hgt
  exact ⟨t, ht, hgt⟩

/-- **Uniform interval-sup `dynBaseDelay` bound over all `rel ∈ [t₀, t₀ + W]` and all `ct : Time`:**
combines pair-shared RTT wander, directional asymmetry wander, and inhomogeneous-Poisson route/MCS
shifts via `condMeasure_randomIdx_interval_unitExp_gt_le`. -/
theorem condMeasure_dynBaseDelay_interval_gt_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R)
    {wn_hi xp_hi t₀ W z₁₅ z₁₆ z₁₇ z₁₈ u C : ℝ} {M : ℕ}
    (hwn : staticXiPairNet θ_s i j ≤ wn_hi) (hxp : staticXiPair θ_s i j ≤ xp_hi)
    (hW : 0 ≤ W) (hz15 : 0 ≤ z₁₅) (hz16 : 0 ≤ z₁₆) (hz17 : 0 ≤ z₁₇) (hz18 : 0 ≤ z₁₈)
    (hu : 0 ≤ u)
    (hC : (4 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₁₅)
          + (2 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * (wn_hi + (3 / 10 : ℝ) * xp_hi)
              + (7 / 20 : ℝ) * z₁₆)
          + (4 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₁₈) * u ≤ C) :
    let r_hi : ℝ := (1 / 120 : ℝ) * Real.exp ((4 / 5 : ℝ) * z₁₇)
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ rel ∈ Set.Icc t₀ (t₀ + W), ∃ ct : Time,
          C < PathSample.dynBaseDelay (extractHyper (assembleRaw θ_s q).1)
            (extractDyn q.2) i j rel ct}
      ≤ ENNReal.ofReal (2 * staticLinkSwRate θ_s i j * W
          + Real.exp (-(z₁₅ ^ 2 / 2)) + Real.exp (-(z₁₆ ^ 2 / 2))
          + Real.exp (-(z₁₇ ^ 2 / 2)) + Real.exp (-(z₁₈ ^ 2 / 2))
          + Real.exp (-(M : ℝ) + (W * r_hi) * (Real.exp 1 - 1))
          + ((M + 1 : ℕ) : ℝ) * Real.exp (-u)) := by
  intro r_hi
  let lamSw := staticLinkSwRate θ_s i j
  have hlam : 0 < lamSw := PathSample.logNorm_pos _ _ _
  have hSw_mp : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swLinkCells i j, rfl⟩)
      dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
    simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swLinkCells i j, rfl⟩
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp hSw_mp.measurable)
  let clk : DynHyperSpace H R → Time → Time := fun θ_d s =>
    cumIntensity (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) lamSw
      (fun n => PathSample.logNorm (Real.log (1 / 120)) (4 / 5)
        (θ_d ⟨.linkRegimeParam i j 17 n, rfl⟩)) s
  have hclk_mono : ∀ θ_d, Monotone (clk θ_d) := fun θ_d =>
    cumIntensity_mono (pausedPath_monotone _) hlam.le (fun _ => (PathSample.logNorm_pos _ _ _).le)
  have hclk_m : ∀ s, Measurable fun θ_d => clk θ_d s := fun s =>
    measurable_cumIntensity_all (fun t => (measurable_pausedPath t).comp hSw_mp.measurable)
      (fun _ t => pausedPath_rightContinuous _ t) measurable_const
      (fun n => Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 17 n, rfl⟩).measurable))) s
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)}
  let E15 : Set (DynHyperSpace H R) := {θ_d | z₁₅ < θ_d ⟨.linkRegimeParam i j 15 (mOf θ_d), rfl⟩}
  let E16 : Set (DynHyperSpace H R) := {θ_d | z₁₆ < θ_d ⟨.linkRegimeParam i j 16 (mOf θ_d), rfl⟩}
  let E17 : Set (DynHyperSpace H R) := {θ_d | z₁₇ < θ_d ⟨.linkRegimeParam i j 17 (mOf θ_d), rfl⟩}
  let E18 : Set (DynHyperSpace H R) := {θ_d | z₁₈ < θ_d ⟨.linkRegimeParam i j 18 (mOf θ_d), rfl⟩}
  let E_exp : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | ∃ rel ∈ Set.Icc t₀ (t₀ + W),
      u < q.2 (.routeJumpExp i j ⌊pausedPath (q.2 (.routeJumpCount i j)) (clk q.1 rel)⌋)}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ rel ∈ Set.Icc t₀ (t₀ + W), ∃ ct : Time,
          C < PathSample.dynBaseDelay (extractHyper (assembleRaw θ_s q).1)
            (extractDyn q.2) i j rel ct}
      ⊆ (E_sw ×ˢ Set.univ) ∪ ((E15 ×ˢ Set.univ) ∪ ((E16 ×ˢ Set.univ)
          ∪ ((E18 ×ˢ Set.univ) ∪ E_exp))) := by
    intro q ⟨rel, hrel, ct, hgt⟩
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl ⟨hsw, Set.mem_univ _⟩
    · right
      by_cases h15 : q.1 ∈ E15
      · exact Or.inl ⟨h15, Set.mem_univ _⟩
      · right
        by_cases h16 : q.1 ∈ E16
        · exact Or.inl ⟨h16, Set.mem_univ _⟩
        · right
          by_cases h18 : q.1 ∈ E18
          · exact Or.inl ⟨h18, Set.mem_univ _⟩
          · right
            by_contra hexp
            have hsw_eq : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
                = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) := by
              have hle := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
                (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
              simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw; linarith
            have hreg : PathSample.linkRegime (sliceHyper θ_s q.1) i j rel = mOf q.1 := by
              have hlo := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
                (mul_le_mul_of_nonneg_left hrel.1 hlam.le)
              have hhi := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
                (mul_le_mul_of_nonneg_left hrel.2 hlam.le)
              change ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * rel)⌋
                = ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)⌋
              rw [show pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * rel)
                  = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) by linarith]
            simp only [E15, E16, E18, Set.mem_ofPred_eq, not_lt] at h15 h16 h18
            have hu' : q.2 (.routeJumpExp i j
                ⌊pausedPath (q.2 (.routeJumpCount i j)) (clk q.1 rel)⌋) ≤ u := by
              by_contra hlt; push Not at hlt; exact hexp ⟨rel, hrel, hlt⟩
            rw [sliceHyper_eq θ_s q] at hgt
            have hd_le : PathSample.dynBaseDelay (sliceHyper θ_s q.1) (extractDyn q.2) i j rel ct
                ≤ C := by
              unfold PathSample.dynBaseDelay
              rw [hreg]
              have hpa : PathSample.logNorm (Real.log (4 / 100000)
                    + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
                    (sliceHyper θ_s q.1 (.linkRegimeParam i j 15 (mOf q.1)))
                  ≤ (4 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₁₅) := by
                unfold PathSample.logNorm
                rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc,
                  ← Real.exp_add]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                have hwn' : PathSample.xiPairNet (sliceHyper θ_s q.1) i j ≤ wn_hi := hwn
                have hz' : sliceHyper θ_s q.1 (.linkRegimeParam i j 15 (mOf q.1)) ≤ z₁₅ := h15
                linarith
              have hda : PathSample.logNorm (Real.log (2 / 100000)
                    + (8 / 5) * (PathSample.xiPairNet (sliceHyper θ_s q.1) i j
                      + (3 / 10) * PathSample.xiPair (sliceHyper θ_s q.1) i j)) (7 / 20)
                    (sliceHyper θ_s q.1 (.linkRegimeParam i j 16 (mOf q.1)))
                  ≤ (2 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * (wn_hi + (3 / 10 : ℝ) * xp_hi)
                      + (7 / 20 : ℝ) * z₁₆) := by
                unfold PathSample.logNorm
                rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc,
                  ← Real.exp_add]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                have hwn' : PathSample.xiPairNet (sliceHyper θ_s q.1) i j ≤ wn_hi := hwn
                have hxp' : PathSample.xiPair (sliceHyper θ_s q.1) i j ≤ xp_hi := hxp
                have hz' : sliceHyper θ_s q.1 (.linkRegimeParam i j 16 (mOf q.1)) ≤ z₁₆ := h16
                linarith
              have hjs : PathSample.logNorm (Real.log (4 / 100000)
                    + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
                    (sliceHyper θ_s q.1 (.linkRegimeParam i j 18 (mOf q.1)))
                  ≤ (4 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₁₈) := by
                unfold PathSample.logNorm
                rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc,
                  ← Real.exp_add]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                have hwn' : PathSample.xiPairNet (sliceHyper θ_s q.1) i j ≤ wn_hi := hwn
                have hz' : sliceHyper θ_s q.1 (.linkRegimeParam i j 18 (mOf q.1)) ≤ z₁₈ := h18
                linarith
              have hum1 : unitMod (PathSample.pairGP (sliceHyper θ_s q.1) i j ct) ≤ 1 :=
                (unitMod_lt_one _).le
              have hum2 : unitMod (PathSample.linkGP (sliceHyper θ_s q.1) i j 3 rel) ≤ 1 :=
                (unitMod_lt_one _).le
              have ht1 := mul_le_mul hpa hum1 (unitMod_pos _).le (by positivity)
              have ht2 := mul_le_mul hda hum2 (unitMod_pos _).le (by positivity)
              have ht3 := mul_le_mul hjs (max_le hu hu') (le_max_left _ _) (by positivity)
              exact (add_le_add (add_le_add ht1 ht2) ht3).trans (by linarith)
            linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))))).trans ?_
  have hP_sw : condMeasure (E_sw ×ˢ Set.univ) ≤ ENNReal.ofReal (lamSw * W) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact switch_pos_on_Icc_ld hSw_mp hlam.le hW
  have hP_param : ∀ (k : Fin 30) (z : ℝ), 0 ≤ z →
      dynHyperMeasure {θ_d : DynHyperSpace H R |
          z < θ_d ⟨.linkRegimeParam i j k (mOf θ_d), rfl⟩}
        ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := fun k z hz => by
    let Pk : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j k m, rfl⟩
    classical
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf Pk
      (fun u1 v u2 => congrArg pausedPath (splitDynHyper_not_ld (fun ⟨_, hm⟩ =>
        absurd (congrArg Subtype.val hm) (by simp)) u1 u2 v))
      (fun m u1 v1 v2 => splitDynHyper_yes_ld (P := Pk) ⟨m, rfl⟩ u1 v1 v2)
      (fun m => by
        simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j k m, rfl⟩) hz
  have hP15 : condMeasure (E15 ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-(z₁₅ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]; exact hP_param 15 z₁₅ hz15
  have hP16 : condMeasure (E16 ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-(z₁₆ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]; exact hP_param 16 z₁₆ hz16
  have hP18 : condMeasure (E18 ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-(z₁₈ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]; exact hP_param 18 z₁₈ hz18
  have hP_exp := condMeasure_randomIdx_interval_unitExp_gt_le hclk_mono hclk_m
    (.routeJumpCount i j) id measurable_id (by simp [dynCoordLaw])
    (fun k => .routeJumpExp i j k) (fun _ => id) (fun _ => measurable_id)
    (fun _ => by simp [dynCoordLaw]) (fun _ h' => by cases h')
    (t₀ := t₀) (W := W) (C_hi := W * r_hi) (u := u) hW (by dsimp only [r_hi]; positivity) hu M
  have hclk_sub : {θ_d : DynHyperSpace H R | W * r_hi < clk θ_d (t₀ + W) - clk θ_d t₀}
      ⊆ E_sw ∪ E17 := by
    intro θ_d hgt
    by_cases hsw : θ_d ∈ E_sw
    · exact Or.inl hsw
    · right
      by_contra h17; simp only [E17, Set.mem_ofPred_eq, not_lt] at h17
      have hsw_eq : pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
          = pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) := by
        have hle := pausedPath_monotone (θ_d ⟨.swLinkCells i j, rfl⟩)
          (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
        simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw; linarith
      have hinc := cumIntensity_sub_of_no_switch (pausedPath_monotone _) hlam.le
        (fun n => PathSample.logNorm (Real.log (1 / 120)) (4 / 5)
          (θ_d ⟨.linkRegimeParam i j 17 n, rfl⟩)) hW hsw_eq
      have hr_le : PathSample.logNorm (Real.log (1 / 120)) (4 / 5)
            (θ_d ⟨.linkRegimeParam i j 17 (mOf θ_d), rfl⟩) ≤ r_hi := by
        unfold PathSample.logNorm; dsimp only [r_hi]
        rw [Real.exp_add, Real.exp_log (by norm_num)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hr_le hW
      change W * r_hi < cumIntensity _ _ _ (t₀ + W) - cumIntensity _ _ _ t₀ at hgt
      linarith
  have hP_clk : dynHyperMeasure {θ_d : DynHyperSpace H R |
        W * r_hi < clk θ_d (t₀ + W) - clk θ_d t₀}
      ≤ ENNReal.ofReal (lamSw * W) + ENNReal.ofReal (Real.exp (-(z₁₇ ^ 2 / 2))) :=
    (measure_mono hclk_sub).trans ((measure_union_le _ _).trans
      (add_le_add (switch_pos_on_Icc_ld hSw_mp hlam.le hW) (hP_param 17 z₁₇ hz17)))
  have htot := add_le_add hP_sw (add_le_add hP15 (add_le_add hP16 (add_le_add hP18
    (hP_exp.trans (add_le_add hP_clk le_rfl)))))
  refine htot.trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hlam.le hW) (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hlam.le hW) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

end IntervalJitterBounds

/-! ## Section 2: Uniform random-release packet jitter, MAC retry, and `k`-of-`n` loss bounds -/

section PacketJitterAndLossIntervalBounds

/-- **Uniform random-release `pktJitter` bound over `pkt ∈ S` and all `rel ∈ [t₀, t₀ + W]`:**
if `(8 / 100000) * exp ((8 / 5) * wn_hi + (7 / 20) * z₂₂ + 1) * u ≤ C`, then
`P(∃ pkt ∈ S, ∃ rel ∈ [t₀, t₀ + W], C < pktJitter θ ω i j rel pkt)`
`≤ staticLinkSwRate θ_s i j * W + exp(-(z₂₂²/2)) + S.card * exp(-u)`. -/
theorem condMeasure_pktJitter_set_gt_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R) (S : Finset ℕ)
    {wn_hi t₀ W z₂₂ u C : ℝ}
    (hwn : staticXiPairNet θ_s i j ≤ wn_hi) (hW : 0 ≤ W) (hz22 : 0 ≤ z₂₂) (hu : 0 ≤ u)
    (hC : (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₂₂ + 1) * u ≤ C) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ pkt ∈ S, ∃ rel ∈ Set.Icc t₀ (t₀ + W),
          C < PathSample.pktJitter (extractHyper (assembleRaw θ_s q).1)
            (extractDyn q.2) i j rel pkt}
      ≤ ENNReal.ofReal (staticLinkSwRate θ_s i j * W
          + Real.exp (-(z₂₂ ^ 2 / 2)) + (S.card : ℝ) * Real.exp (-u)) := by
  let lamSw := staticLinkSwRate θ_s i j
  have hlam : 0 < lamSw := PathSample.logNorm_pos _ _ _
  have hSw_mp : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swLinkCells i j, rfl⟩)
      dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
    simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swLinkCells i j, rfl⟩
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp hSw_mp.measurable)
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)}
  let E22 : Set (DynHyperSpace H R) := {θ_d | z₂₂ < θ_d ⟨.linkRegimeParam i j 22 (mOf θ_d), rfl⟩}
  let E_pkt : ℕ → Set (DynSpace H R) := fun pkt => {ω | u < ω (.pktJitExp i j pkt)}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ pkt ∈ S, ∃ rel ∈ Set.Icc t₀ (t₀ + W),
          C < PathSample.pktJitter (extractHyper (assembleRaw θ_s q).1)
            (extractDyn q.2) i j rel pkt}
      ⊆ (E_sw ×ˢ Set.univ) ∪ ((E22 ×ˢ Set.univ)
          ∪ ⋃ pkt ∈ S, (Set.univ ×ˢ E_pkt pkt)) := by
    intro q ⟨pkt, hpkt, rel, hrel, hgt⟩
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl ⟨hsw, Set.mem_univ _⟩
    · right
      by_cases h22 : q.1 ∈ E22
      · exact Or.inl ⟨h22, Set.mem_univ _⟩
      · right
        refine Set.mem_biUnion hpkt ⟨Set.mem_univ _, ?_⟩
        by_contra hu'
        simp only [E_pkt, Set.mem_ofPred_eq, not_lt] at hu'
        simp only [E22, Set.mem_ofPred_eq, not_lt] at h22
        have hsw_eq : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
            = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) := by
          have hle := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
            (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
          simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw; linarith
        have hreg : PathSample.linkRegime (sliceHyper θ_s q.1) i j rel = mOf q.1 := by
          have hlo := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
            (mul_le_mul_of_nonneg_left hrel.1 hlam.le)
          have hhi := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
            (mul_le_mul_of_nonneg_left hrel.2 hlam.le)
          change ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * rel)⌋
            = ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)⌋
          rw [show pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * rel)
              = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) by linarith]
        rw [sliceHyper_eq θ_s q] at hgt
        have hpj : PathSample.pktJitter (sliceHyper θ_s q.1) (extractDyn q.2) i j rel pkt ≤ C := by
          unfold PathSample.pktJitter; rw [hreg]
          have hsc : PathSample.logNorm (Real.log (8 / 100000)
                + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
                (sliceHyper θ_s q.1 (.linkRegimeParam i j 22 (mOf q.1)))
              ≤ (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₂₂) := by
            unfold PathSample.logNorm
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hwn' : PathSample.xiPairNet (sliceHyper θ_s q.1) i j ≤ wn_hi := hwn
            have hz' : sliceHyper θ_s q.1 (.linkRegimeParam i j 22 (mOf q.1)) ≤ z₂₂ := h22
            linarith
          have hvol : Real.exp (sigmoid (-1 / 2 + (1 / 2) * sliceHyper θ_s q.1
                (.linkRegimeParam i j 23 (mOf q.1)))
                * Real.tanh (PathSample.linkGP (sliceHyper θ_s q.1) i j 5 rel))
              ≤ Real.exp 1 := Real.exp_le_exp.mpr (sigmoid_mul_tanh_le_one _ _)
          calc _ ≤ ((8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₂₂))
                * Real.exp 1 * u :=
                mul_le_mul (mul_le_mul hsc hvol (Real.exp_pos _).le (by positivity))
                  (max_le hu hu') (le_max_left _ _) (by positivity)
            _ = (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₂₂ + 1) * u :=
                by rw [mul_assoc (8 / 100000 : ℝ), ← Real.exp_add]
            _ ≤ C := hC
        linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_biUnion_finset_le _ _)))).trans ?_
  have hP_sw : condMeasure (E_sw ×ˢ Set.univ) ≤ ENNReal.ofReal (lamSw * W) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact switch_pos_on_Icc_ld hSw_mp hlam.le hW
  let P22 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j 22 m, rfl⟩
  classical
  have hP22 : condMeasure (E22 ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-(z₂₂ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P22
      (fun u1 v u2 => congrArg pausedPath (splitDynHyper_not_ld (fun ⟨_, hm⟩ =>
        absurd (congrArg Subtype.val hm) (by simp)) u1 u2 v))
      (fun m u1 v1 v2 => splitDynHyper_yes_ld (P := P22) ⟨m, rfl⟩ u1 v1 v2)
      (fun m => by
        simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 22 m, rfl⟩) hz22
  have hP_pkt : ∀ pkt ∈ S,
      condMeasure (Set.univ ×ˢ E_pkt pkt) ≤ ENNReal.ofReal (Real.exp (-u)) := fun pkt _ => by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, one_mul]
    have hmp := mp_dyn_coord (H := H) (R := R) (.pktJitExp i j pkt)
    change dynMeasure ((fun ω : DynSpace H R => ω (.pktJitExp i j pkt)) ⁻¹' Set.Ioi u) ≤ _
    rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    simpa [dynCoordLaw] using (unitExp_Ioi_eq hu).le
  have hsum : ∑ pkt ∈ S, condMeasure (Set.univ ×ˢ E_pkt pkt)
      ≤ ENNReal.ofReal ((S.card : ℝ) * Real.exp (-u)) := by
    calc ∑ pkt ∈ S, condMeasure (Set.univ ×ˢ E_pkt pkt)
        ≤ ∑ _pkt ∈ S, ENNReal.ofReal (Real.exp (-u)) := Finset.sum_le_sum hP_pkt
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-u)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S.card : ℝ) * Real.exp (-u)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (add_le_add hP_sw (add_le_add hP22 hsum)).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hlam.le hW) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- **Uniform random-release `macRetryDelay` bound over `pkt ∈ S`, all `rel ∈ [t₀, t₀ + W]`,
and all `ct, sb, chb : Time`:**
uses deterministic `macRetryBackoff ≤ 8`: if
`(1 / 250) * exp ((11 / 10) * wn_hi + (7 / 20) * z₂₉) * u ≤ C`, then
`P(∃ pkt ∈ S, ∃ rel ∈ [t₀, t₀ + W], ∃ ct sb chb, C < macRetryDelay θ ω i j rel ct sb chb pkt)`
`≤ staticLinkSwRate θ_s i j * W + exp(-(z₂₉²/2)) + S.card * exp(-u)`. -/
theorem condMeasure_macRetryDelay_set_gt_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R) (S : Finset ℕ)
    {wn_hi t₀ W z₂₉ u C : ℝ}
    (hwn : staticXiPairNet θ_s i j ≤ wn_hi) (hW : 0 ≤ W) (hz29 : 0 ≤ z₂₉) (hu : 0 ≤ u)
    (hC : (1 / 250 : ℝ) * Real.exp ((11 / 10 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₂₉) * u ≤ C) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ pkt ∈ S, ∃ rel ∈ Set.Icc t₀ (t₀ + W), ∃ ct sb chb : Time,
          C < PathSample.macRetryDelay (extractHyper (assembleRaw θ_s q).1)
            (extractDyn q.2) i j rel ct sb chb pkt}
      ≤ ENNReal.ofReal (staticLinkSwRate θ_s i j * W
          + Real.exp (-(z₂₉ ^ 2 / 2)) + (S.card : ℝ) * Real.exp (-u)) := by
  let lamSw := staticLinkSwRate θ_s i j
  have hlam : 0 < lamSw := PathSample.logNorm_pos _ _ _
  have hSw_mp : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swLinkCells i j, rfl⟩)
      dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
    simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swLinkCells i j, rfl⟩
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp hSw_mp.measurable)
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)}
  let E29 : Set (DynHyperSpace H R) := {θ_d | z₂₉ < θ_d ⟨.linkRegimeParam i j 29 (mOf θ_d), rfl⟩}
  let E_pkt : ℕ → Set (DynSpace H R) := fun pkt => {ω | u < ω (.pktMacExp i j pkt)}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ pkt ∈ S, ∃ rel ∈ Set.Icc t₀ (t₀ + W), ∃ ct sb chb : Time,
          C < PathSample.macRetryDelay (extractHyper (assembleRaw θ_s q).1)
            (extractDyn q.2) i j rel ct sb chb pkt}
      ⊆ (E_sw ×ˢ Set.univ) ∪ ((E29 ×ˢ Set.univ)
          ∪ ⋃ pkt ∈ S, (Set.univ ×ˢ E_pkt pkt)) := by
    intro q ⟨pkt, hpkt, rel, hrel, ct, sb, chb, hgt⟩
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl ⟨hsw, Set.mem_univ _⟩
    · right
      by_cases h29 : q.1 ∈ E29
      · exact Or.inl ⟨h29, Set.mem_univ _⟩
      · right
        refine Set.mem_biUnion hpkt ⟨Set.mem_univ _, ?_⟩
        by_contra hu'
        simp only [E_pkt, Set.mem_ofPred_eq, not_lt] at hu'
        simp only [E29, Set.mem_ofPred_eq, not_lt] at h29
        have hsw_eq : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
            = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) := by
          have hle := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
            (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
          simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw; linarith
        have hreg : PathSample.linkRegime (sliceHyper θ_s q.1) i j rel = mOf q.1 := by
          have hlo := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
            (mul_le_mul_of_nonneg_left hrel.1 hlam.le)
          have hhi := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
            (mul_le_mul_of_nonneg_left hrel.2 hlam.le)
          change ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * rel)⌋
            = ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)⌋
          rw [show pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * rel)
              = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) by linarith]
        rw [sliceHyper_eq θ_s q] at hgt
        have hmd : PathSample.macRetryDelay (sliceHyper θ_s q.1) (extractDyn q.2)
            i j rel ct sb chb pkt ≤ C := by
          unfold PathSample.macRetryDelay PathSample.macRetrySlot
          rw [hreg]
          have hbo : macRetryBackoff
              (PathSample.macFailProb (sliceHyper θ_s q.1) i j rel ct sb chb)
              (extractDyn q.2 (.pktMacU i j pkt)) ≤ 8 := macRetryBackoff_le _ _
          have hsl : PathSample.logNorm (Real.log (5 / 10000)
                + (11 / 10) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
                (sliceHyper θ_s q.1 (.linkRegimeParam i j 29 (mOf q.1)))
              ≤ (5 / 10000 : ℝ) * Real.exp ((11 / 10 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₂₉) := by
            unfold PathSample.logNorm
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hwn' : PathSample.xiPairNet (sliceHyper θ_s q.1) i j ≤ wn_hi := hwn
            have hz' : sliceHyper θ_s q.1 (.linkRegimeParam i j 29 (mOf q.1)) ≤ z₂₉ := h29
            linarith
          have hprod : macRetryBackoff
                (PathSample.macFailProb (sliceHyper θ_s q.1) i j rel ct sb chb)
                (extractDyn q.2 (.pktMacU i j pkt))
              * PathSample.logNorm (Real.log (5 / 10000)
                  + (11 / 10) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
                  (sliceHyper θ_s q.1 (.linkRegimeParam i j 29 (mOf q.1)))
              ≤ (1 / 250 : ℝ) * Real.exp ((11 / 10 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₂₉) := by
            calc _ ≤ 8 * ((5 / 10000 : ℝ)
                    * Real.exp ((11 / 10 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₂₉)) :=
                  mul_le_mul hbo hsl (PathSample.logNorm_pos _ _ _).le (by norm_num)
              _ = (1 / 250 : ℝ) * Real.exp ((11 / 10 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₂₉) := by
                  ring
          exact (mul_le_mul hprod (max_le hu hu') (le_max_left _ _) (by positivity)).trans hC
        linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_biUnion_finset_le _ _)))).trans ?_
  have hP_sw : condMeasure (E_sw ×ˢ Set.univ) ≤ ENNReal.ofReal (lamSw * W) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact switch_pos_on_Icc_ld hSw_mp hlam.le hW
  let P29 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j 29 m, rfl⟩
  classical
  have hP29 : condMeasure (E29 ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-(z₂₉ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P29
      (fun u1 v u2 => congrArg pausedPath (splitDynHyper_not_ld (fun ⟨_, hm⟩ =>
        absurd (congrArg Subtype.val hm) (by simp)) u1 u2 v))
      (fun m u1 v1 v2 => splitDynHyper_yes_ld (P := P29) ⟨m, rfl⟩ u1 v1 v2)
      (fun m => by
        simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 29 m, rfl⟩) hz29
  have hP_pkt : ∀ pkt ∈ S,
      condMeasure (Set.univ ×ˢ E_pkt pkt) ≤ ENNReal.ofReal (Real.exp (-u)) := fun pkt _ => by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, one_mul]
    have hmp := mp_dyn_coord (H := H) (R := R) (.pktMacExp i j pkt)
    change dynMeasure ((fun ω : DynSpace H R => ω (.pktMacExp i j pkt)) ⁻¹' Set.Ioi u) ≤ _
    rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    simpa [dynCoordLaw] using (unitExp_Ioi_eq hu).le
  have hsum : ∑ pkt ∈ S, condMeasure (Set.univ ×ˢ E_pkt pkt)
      ≤ ENNReal.ofReal ((S.card : ℝ) * Real.exp (-u)) := by
    calc ∑ pkt ∈ S, condMeasure (Set.univ ×ˢ E_pkt pkt)
        ≤ ∑ _pkt ∈ S, ENNReal.ofReal (Real.exp (-u)) := Finset.sum_le_sum hP_pkt
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-u)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S.card : ℝ) * Real.exp (-u)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (add_le_add hP_sw (add_le_add hP29 hsum)).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hlam.le hW) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

private theorem unitUniform_Iio_le_ld {p : ℝ} (_hp : 0 ≤ p) :
    unitUniform (Set.Iio p) ≤ ENNReal.ofReal p := by
  unfold unitUniform
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo]
  have hvol_ioo : volume (Set.Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
  rw [hvol_ioo, inv_one, one_mul]
  have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio p ⊆ Set.Ioo (0 : ℝ) p := fun x hx => ⟨hx.1.1, hx.2⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Ioo, sub_zero]

/-- **Random-release multi-packet `k`-of-`n` independent drop + MAC exhaustion bound:**
works for ANY **random** FIFO release times `relOf pkt q` (e.g. `released θ ω i j (s pkt)`)
and channel times `ctOf pkt q`:
`P(k ≤ #{pkt ∈ S : relOf pkt q ∈ [t₀, t₀ + W] ∧ (drop ∨ macExhaust)})`
`≤ lamSw * W + exp(-(z₂₆²/2)) + exp(-(z₂₈²/2)) + choose(S.card, k) * (p_drop + p_mac^5)^k`. -/
theorem condMeasure_pkt_loss_k_of_n_randRel_le [DecidableEq H] (i j : H)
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
      ≤ ENNReal.ofReal (staticLinkSwRate θ_s i j * W
          + Real.exp (-(z₂₆ ^ 2 / 2)) + Real.exp (-(z₂₈ ^ 2 / 2))
          + (S.card.choose k : ℝ) * (pD + pM) ^ k) := by
  intro pD pM
  let lamSw := staticLinkSwRate θ_s i j
  have hlam : 0 < lamSw := PathSample.logNorm_pos _ _ _
  have hpD0 : 0 ≤ pD := (Real.exp_pos _).le
  have hpM0 : 0 ≤ pM := by dsimp only [pM]; positivity
  have hSw_mp : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swLinkCells i j, rfl⟩)
      dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
    simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swLinkCells i j, rfl⟩
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp hSw_mp.measurable)
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)}
  let E26 : Set (DynHyperSpace H R) := {θ_d | z₂₆ < θ_d ⟨.linkRegimeParam i j 26 (mOf θ_d), rfl⟩}
  let E28 : Set (DynHyperSpace H R) := {θ_d | z₂₈ < θ_d ⟨.linkRegimeParam i j 28 (mOf θ_d), rfl⟩}
  let E_T : Finset ℕ → Set (DynSpace H R) := fun T =>
    ⋂ pkt ∈ T, ({ω : DynSpace H R | ω (.pktDropU i j pkt) < pD}
      ∪ {ω : DynSpace H R | ω (.pktMacU i j pkt) < pM})
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        k ≤ (S.filter fun pkt =>
          relOf pkt q ∈ Set.Icc t₀ (t₀ + W)
          ∧ (q.2 (.pktDropU i j pkt)
              < PathSample.dropProbAt (extractHyper (assembleRaw θ_s q).1) i j (relOf pkt q)
            ∨ q.2 (.pktMacU i j pkt)
              < PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) i j
                  (relOf pkt q) (ctOf pkt q) 0 0 ^ 5)).card}
      ⊆ (E_sw ×ˢ Set.univ) ∪ ((E26 ×ˢ Set.univ) ∪ ((E28 ×ˢ Set.univ)
          ∪ ⋃ T ∈ S.powersetCard k, (Set.univ ×ˢ E_T T))) := by
    intro q hK
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl ⟨hsw, Set.mem_univ _⟩
    · right
      by_cases h26 : q.1 ∈ E26
      · exact Or.inl ⟨h26, Set.mem_univ _⟩
      · right
        by_cases h28 : q.1 ∈ E28
        · exact Or.inl ⟨h28, Set.mem_univ _⟩
        · right
          simp only [E26, E28, Set.mem_ofPred_eq, not_lt] at h26 h28
          have hsw_eq : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
              = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) := by
            have hle := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
              (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
            simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw; linarith
          obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hK
          refine Set.mem_biUnion (Finset.mem_powersetCard.mpr
            ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩) ⟨Set.mem_univ _, ?_⟩
          refine Set.mem_iInter₂.mpr fun pkt hpkt => ?_
          have hmem := (Finset.mem_filter.mp (hTsub hpkt)).2
          rcases hmem with ⟨hrel, hloss⟩
          have hreg : PathSample.linkRegime (sliceHyper θ_s q.1) i j (relOf pkt q) = mOf q.1 := by
            have hlo := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
              (mul_le_mul_of_nonneg_left hrel.1 hlam.le)
            have hhi := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
              (mul_le_mul_of_nonneg_left hrel.2 hlam.le)
            change ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * relOf pkt q)⌋
              = ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)⌋
            rw [show pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * relOf pkt q)
                = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) by linarith]
          rw [sliceHyper_eq θ_s q] at hloss
          rcases hloss with hdrop | hmac
          · left
            refine lt_of_lt_of_le hdrop ?_
            unfold PathSample.dropProbAt; rw [hreg]
            refine (sigmoid_le_exp _).trans (Real.exp_le_exp.mpr ?_)
            have hst := sigmoid_mul_tanh_le_one
              ((1 / 2) * sliceHyper θ_s q.1 (.linkRegimeParam i j 27 (mOf q.1)))
              (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 (relOf pkt q))
            have hwn' : PathSample.xiPairNet (sliceHyper θ_s q.1) i j ≤ wn_hi := hwn
            have hz' : sliceHyper θ_s q.1 (.linkRegimeParam i j 26 (mOf q.1)) ≤ z₂₆ := h26
            linarith
          · right
            refine lt_of_lt_of_le hmac ?_
            refine pow_le_pow_left₀ (by
              unfold PathSample.macFailProb
              exact mul_nonneg (by norm_num) (sigmoid_pos _).le) ?_ 5
            unfold PathSample.macFailProb; rw [hreg]
            simp only [lt_self_iff_false, ↓reduceIte, add_zero]
            refine mul_le_mul_of_nonneg_left ((sigmoid_le_exp _).trans
              (Real.exp_le_exp.mpr ?_)) (by norm_num)
            have ht1 := (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one
              (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 (relOf pkt q))).le
            have ht2 := (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one
              (PathSample.chGP (sliceHyper θ_s q.1) (ctOf pkt q))).le
            have hwn' : PathSample.xiPairNet (sliceHyper θ_s q.1) i j ≤ wn_hi := hwn
            have hz' : sliceHyper θ_s q.1 (.linkRegimeParam i j 28 (mOf q.1)) ≤ z₂₈ := h28
            linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))))).trans ?_
  have hP_sw : condMeasure (E_sw ×ˢ Set.univ) ≤ ENNReal.ofReal (lamSw * W) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact switch_pos_on_Icc_ld hSw_mp hlam.le hW
  let P26 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j 26 m, rfl⟩
  let P28 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j 28 m, rfl⟩
  classical
  have hP26 : condMeasure (E26 ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-(z₂₆ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P26
      (fun u1 v u2 => congrArg pausedPath (splitDynHyper_not_ld (fun ⟨_, hm⟩ =>
        absurd (congrArg Subtype.val hm) (by simp)) u1 u2 v))
      (fun m u1 v1 v2 => splitDynHyper_yes_ld (P := P26) ⟨m, rfl⟩ u1 v1 v2)
      (fun m => by
        simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 26 m, rfl⟩) hz26
  have hP28 : condMeasure (E28 ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-(z₂₈ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P28
      (fun u1 v u2 => congrArg pausedPath (splitDynHyper_not_ld (fun ⟨_, hm⟩ =>
        absurd (congrArg Subtype.val hm) (by simp)) u1 u2 v))
      (fun m u1 v1 v2 => splitDynHyper_yes_ld (P := P28) ⟨m, rfl⟩ u1 v1 v2)
      (fun m => by
        simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 28 m, rfl⟩) hz28
  -- Bound each `T ∈ S.powersetCard k` by expanding into `2^k` disjoint coordinate intersections.
  have hP_T : ∀ T ∈ S.powersetCard k,
      condMeasure (Set.univ ×ˢ E_T T) ≤ ENNReal.ofReal ((pD + pM) ^ k) := fun T hT => by
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, one_mul]
    have hcov : E_T T ⊆ ⋃ U ∈ T.powerset,
        ((⋂ pkt ∈ U, {ω : DynSpace H R | ω (.pktDropU i j pkt) < pD})
          ∩ (⋂ pkt ∈ T \ U, {ω : DynSpace H R | ω (.pktMacU i j pkt) < pM})) := by
      intro ω hω
      let U : Finset ℕ := T.filter fun pkt : ℕ => (ω (.pktDropU i j pkt) : ℝ) < pD
      have hUmem : U ∈ T.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ T)
      refine Set.mem_biUnion hUmem ⟨?_, ?_⟩
      · exact Set.mem_iInter₂.mpr fun pkt hpkt => (Finset.mem_filter.mp hpkt).2
      · refine Set.mem_iInter₂.mpr fun pkt hpkt => ?_
        rcases Finset.mem_sdiff.mp hpkt with ⟨hT', hnotU⟩
        have hnotD : ¬ ω (.pktDropU i j pkt) < pD := fun hd =>
          hnotU (Finset.mem_filter.mpr ⟨hT', hd⟩)
        exact (Set.mem_iInter₂.mp hω pkt hT').resolve_left hnotD
    have hU_le : ∀ U ∈ T.powerset,
        dynMeasure ((⋂ pkt ∈ U, {ω : DynSpace H R | ω (.pktDropU i j pkt) < pD})
            ∩ (⋂ pkt ∈ T \ U, {ω : DynSpace H R | ω (.pktMacU i j pkt) < pM}))
          ≤ ENNReal.ofReal (pD ^ U.card * pM ^ (T \ U).card) := fun U hU => by
      have hUsub : U ⊆ T := Finset.mem_powerset.mp hU
      let s : Finset (DynCoord H R) := U.image (DynCoord.pktDropU (R := R) i j)
        ∪ (T \ U).image (DynCoord.pktMacU (R := R) i j)
      let Bset : (c : DynCoord H R) → Set c.Val := fun c =>
        match c with
        | .pktDropU _ _ _ => Set.Iio pD
        | .pktMacU _ _ _ => Set.Iio pM
        | _ => Set.univ
      have hBmeas : ∀ c : DynCoord H R, MeasurableSet (Bset c) := fun c => by
        cases c <;> simp [Bset, measurableSet_Iio]
      have hsub_cyl : (⋂ pkt ∈ U, {ω : DynSpace H R | ω (.pktDropU i j pkt) < pD})
            ∩ (⋂ pkt ∈ T \ U, {ω : DynSpace H R | ω (.pktMacU i j pkt) < pM})
          ⊆ ⋂ c ∈ s, (fun ω : DynSpace H R => ω c) ⁻¹' Bset c := by
        intro ω ⟨hD, hM⟩
        refine Set.mem_iInter₂.mpr fun c hc => ?_
        rcases Finset.mem_union.mp hc with hcD | hcM
        · rcases Finset.mem_image.mp hcD with ⟨pkt, hpkt, rfl⟩
          exact Set.mem_iInter₂.mp hD pkt hpkt
        · rcases Finset.mem_image.mp hcM with ⟨pkt, hpkt, rfl⟩
          exact Set.mem_iInter₂.mp hM pkt hpkt
      have hind : iIndepFun (fun c (ω : DynSpace H R) => ω c) dynMeasure :=
        iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R)) (fun _ => measurable_id)
      have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind)
        s (sets := fun c => Bset c) (fun c _ => hBmeas c)
      refine (measure_mono hsub_cyl).trans ?_
      rw [hprod]
      have hdisj_img : Disjoint (U.image (DynCoord.pktDropU (R := R) i j))
          ((T \ U).image (DynCoord.pktMacU (R := R) i j)) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rcases Finset.mem_image.mp hc1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hc2 with ⟨_, _, h⟩
        cases h
      rw [Finset.prod_union hdisj_img,
        Finset.prod_image (fun a _ b _ h => by cases h; rfl),
        Finset.prod_image (fun a _ b _ h => by cases h; rfl)]
      have h1 : ∏ pkt ∈ U,
            dynMeasure ((fun ω : DynSpace H R => ω (.pktDropU i j pkt)) ⁻¹' Set.Iio pD)
          ≤ ENNReal.ofReal pD ^ U.card := by
        calc ∏ pkt ∈ U,
              dynMeasure ((fun ω : DynSpace H R => ω (.pktDropU i j pkt)) ⁻¹' Set.Iio pD)
            ≤ ∏ _pkt ∈ U, ENNReal.ofReal pD := Finset.prod_le_prod fun pkt _ => by
              have hmp := mp_dyn_coord (H := H) (R := R) (.pktDropU i j pkt)
              rw [hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
              simpa [dynCoordLaw] using unitUniform_Iio_le_ld hpD0
          _ = ENNReal.ofReal pD ^ U.card := by rw [Finset.prod_const]
      have h2 : ∏ pkt ∈ T \ U,
            dynMeasure ((fun ω : DynSpace H R => ω (.pktMacU i j pkt)) ⁻¹' Set.Iio pM)
          ≤ ENNReal.ofReal pM ^ (T \ U).card := by
        calc ∏ pkt ∈ T \ U,
              dynMeasure ((fun ω : DynSpace H R => ω (.pktMacU i j pkt)) ⁻¹' Set.Iio pM)
            ≤ ∏ _pkt ∈ T \ U, ENNReal.ofReal pM := Finset.prod_le_prod fun pkt _ => by
              have hmp := mp_dyn_coord (H := H) (R := R) (.pktMacU i j pkt)
              rw [hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
              simpa [dynCoordLaw] using unitUniform_Iio_le_ld hpM0
          _ = ENNReal.ofReal pM ^ (T \ U).card := by rw [Finset.prod_const]
      refine (mul_le_mul' h1 h2).trans ?_
      rw [← ENNReal.ofReal_pow hpD0, ← ENNReal.ofReal_pow hpM0,
        ← ENNReal.ofReal_mul (pow_nonneg hpD0 _)]
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum hU_le).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ =>
      mul_nonneg (pow_nonneg hpD0 _) (pow_nonneg hpM0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbin : ∑ U ∈ T.powerset, pD ^ U.card * pM ^ (T \ U).card = (pD + pM) ^ T.card := by
      have h1 : (pD + pM) ^ T.card = ∏ _x ∈ T, (pD + pM) := by rw [Finset.prod_const]
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.prod_const, Finset.prod_const]
    rw [hbin, hTcard]
  have hsum_T : ∑ T ∈ S.powersetCard k, condMeasure (Set.univ ×ˢ E_T T)
      ≤ ENNReal.ofReal ((S.card.choose k : ℝ) * (pD + pM) ^ k) := by
    calc ∑ T ∈ S.powersetCard k, condMeasure (Set.univ ×ˢ E_T T)
        ≤ ∑ _T ∈ S.powersetCard k, ENNReal.ofReal ((pD + pM) ^ k) := Finset.sum_le_sum hP_T
      _ = ((S.powersetCard k).card : ℝ≥0∞) * ENNReal.ofReal ((pD + pM) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S.card.choose k : ℝ) * (pD + pM) ^ k) := by
          rw [Finset.card_powersetCard, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (add_le_add hP_sw (add_le_add hP26 (add_le_add hP28 hsum_T))).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hlam.le hW) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

end PacketJitterAndLossIntervalBounds

/-! ## Section 3: Deterministic master link-delivery and loss bridge -/

section MasterLinkDelayBridge

/-- **Deterministic master link-delivery bound:**
on any outcome where `hostPaused i`, `mediumStorm i`, `channelStorm`, and `hostPaused j` vanish
over the relevant sub-intervals, `linkPaused i j ≤ B_L`, and the jitter/baseline components satisfy
their upper bounds, every packet sent at `s ∈ [t₀, t₀ + W]` is observed within
`B_L + (1/2) * hostNicScale i + (1/2) * hostNicScale j + baseRtt i j + J_tx + J_rx + J_own`
`+ D_dyn + J_pkt + D_mac` of `s`. -/
theorem observed_sub_le_of_good [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) (s : Time) (pkt : ℕ)
    {B_L B_hol B_bc J_tx J_rx J_own D_dyn J_pkt D_mac : ℝ}
    (h_hp_i : backlog (PathSample.hostPaused θ ω i) s = 0)
    (h_sb : backlog (PathSample.mediumStorm θ ω i) s = 0)
    (h_ch : backlog (PathSample.channelStorm θ ω)
      (s + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender) = 0)
    (h_lp : backlog (PathSample.linkPaused θ ω i j) s ≤ B_L)
    (h_hol : backlog (PathSample.macHolPaused θ ω i j)
      (s + backlog (PathSample.linkPaused θ ω i j) s) ≤ B_hol)
    (h_bc : PathSample.beaconWait θ ω i j
      ((s + backlog (PathSample.linkPaused θ ω i j) s)
        + backlog (PathSample.macHolPaused θ ω i j)
            (s + backlog (PathSample.linkPaused θ ω i j) s)) ≤ B_bc)
    (h_tx : PathSample.txJitter θ ω i s ≤ J_tx)
    (h_own : PathSample.ownJitter θ ω i j (s + backlog (PathSample.linkPaused θ ω i j) s) ≤ J_own)
    (h_dyn : PathSample.dynBaseDelay θ ω i j
      (s + backlog (PathSample.linkPaused θ ω i j) s)
      (s + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender) ≤ D_dyn)
    (h_pkt : PathSample.pktJitter θ ω i j
      (s + backlog (PathSample.linkPaused θ ω i j) s) pkt ≤ J_pkt)
    (h_mac : PathSample.macRetryDelay θ ω i j
      (s + backlog (PathSample.linkPaused θ ω i j) s)
      (s + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender)
      0 0 pkt ≤ D_mac)
    (h_rx : PathSample.rxJitter θ ω j (PathSample.arrivesAtRx θ ω dep i j s pkt) ≤ J_rx)
    (h_hp_j : backlog (PathSample.hostPaused θ ω j)
      (PathSample.reaches θ ω dep i j s pkt) = 0) :
    PathSample.observed θ ω dep i j s pkt - s
      ≤ B_L + B_hol + B_bc + (1 / 2 : ℝ) * PathSample.hostNicScale θ i
        + (1 / 2 : ℝ) * PathSample.hostNicScale θ j
        + PathSample.baseRtt θ i j + J_tx + J_rx + J_own + D_dyn + J_pkt + D_mac := by
  have hlv : PathSample.leaves θ ω i s = s := by
    unfold PathSample.leaves; rw [h_hp_i, add_zero]
  have hrel : PathSample.released θ ω i j s = s + backlog (PathSample.linkPaused θ ω i j) s := by
    unfold PathSample.released; rw [hlv]
  have hct : PathSample.channelTime θ ω dep i s
      = s + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender := by
    unfold PathSample.channelTime; rw [hlv]
  have harr : PathSample.arrivesAtRx θ ω dep i j s pkt - s
      ≤ B_L + B_hol + B_bc + (1 / 2 : ℝ) * PathSample.hostNicScale θ i + PathSample.baseRtt θ i j
        + J_tx + J_own + D_dyn + J_pkt + D_mac := by
    unfold PathSample.arrivesAtRx
    dsimp only
    rw [hlv, hrel, hct, h_sb, h_ch]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero, mul_zero, one_mul]
    have htxb := txNicBase_le θ ω i
    have hbr := baseSplit_mul_baseRtt_le θ ω i j
    linarith
  have hobs : PathSample.observed θ ω dep i j s pkt
      = PathSample.arrivesAtRx θ ω dep i j s pkt
        + PathSample.rxNicBase θ ω j
        + PathSample.rxJitter θ ω j (PathSample.arrivesAtRx θ ω dep i j s pkt) := by
    unfold PathSample.observed
    rw [h_hp_j, add_zero]; rfl
  have hrxb := rxNicBase_le θ ω j
  linarith

/-- **Exact storm-free `lost` characterization:**
when `hostPaused i`, `mediumStorm i`, and `channelStorm` vanish at send/channel time, the
storm-loss disjunct vanishes and `lost` reduces strictly to `outage ∨ pktMacU < macFailProb^5 ∨
pktDropU < dropProbAt` evaluated at `rel = s + backlog (linkPaused) s`. -/
theorem lost_iff_of_no_storms [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) (s : Time) (pkt : ℕ)
    (h_hp_i : backlog (PathSample.hostPaused θ ω i) s = 0)
    (h_sb : backlog (PathSample.mediumStorm θ ω i) s = 0)
    (h_ch : backlog (PathSample.channelStorm θ ω)
      (s + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender) = 0) :
    PathSample.lost θ ω dep i j s pkt ↔
      0 < backlog (PathSample.outage θ ω i j) (s + backlog (PathSample.linkPaused θ ω i j) s)
        ∨ ω (.pktMacU i j pkt) < PathSample.macFailProb θ i j
            (s + backlog (PathSample.linkPaused θ ω i j) s)
            (s + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender)
            0 0 ^ 5
        ∨ ω (.pktDropU i j pkt) < PathSample.dropProbAt θ i j
            (s + backlog (PathSample.linkPaused θ ω i j) s) := by
  unfold PathSample.lost PathSample.released PathSample.channelTime PathSample.leaves
  dsimp only
  rw [h_hp_i, add_zero, h_sb, h_ch]
  simp only [lt_self_iff_false, or_self, false_and, or_false]

end MasterLinkDelayBridge

end Unisono.Solutions.Adaptive.Unified
