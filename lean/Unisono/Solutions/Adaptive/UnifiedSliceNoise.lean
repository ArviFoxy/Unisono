/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceDisturbances

/-!
# Static-Slice Device & Network Non-Cox Disturbance Tail Bounds on `UnifiedWorld`

Complements `UnifiedSliceDisturbances` (which handles all Cox workload processes) with concrete
`condMeasure` bounds on `UnifiedWorld`'s device and per-packet network disturbances for any
static hyperparameter point `θ_s`:

1. **Generic conditional integration & random-index helpers (`Section 1`):**
   - `sliceHyper`, `staticXiPair`, `mp_dyn_coord`, `unitExp_Ioi_eq`,
     `dynHyperMeasure_lintegral_at_regime_le`, `dynMeasure_set_at_idx_le`,
     `measurable_cumIntensity_all`, and `dynMeasure_binomial_ge_le`.
2. **Device timestamp, outlier, and callback jitter bounds (`Section 2`):**
   - `median_sq_le_of_nonoutlier_sq`: deterministic median-of-`2m+1` quadratic bound.
   - `condMeasure_devGpErr_sq_lintegral_le`: exact second-moment bound `≤ 6 / 10 ^ 8`.
   - `devQuantErr_abs_le`: deterministic quantization error bound `≤ qStep / 2`.
   - `condMeasure_devOutlier_ge_55_le`: 3-band Chernoff bound `≤ lamSw * W + 1 / 10 ^ 9`.
   - `condMeasure_devCbJitter_gt_le`: callback jitter tail bound.
3. **Per-packet drop, MAC retry/exhaustion, and exponential jitter bounds (`Section 3`):**
   - `condMeasure_pktDrop_le`, `condMeasure_pktMac_fail_le`, `condMeasure_pkt_loss_k_of_n_le`.
   - `condMeasure_pktJitter_gt_le`, `condMeasure_macRetryDelay_gt_le`,
     `condMeasure_txJitter_gt_le`, `condMeasure_rxJitter_gt_le`,
     `condMeasure_ownJitter_gt_le`, and `condMeasure_dynBaseDelay_gt_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (pairOf Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
  Tame backlog)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Generic conditional integration, random-index, and independence helpers -/

section GenericNoiseHelpers

/-- Combined `HyperPaths H R` assembled from static slice `θ_s` and dynamic `θ_d`. -/
def sliceHyper (θ_s : StaticHyperSpace H R) (θ_d : DynHyperSpace H R) : HyperPaths H R :=
  assembleHyper (extractStaticHyper θ_s) (extractDynHyper θ_d)

theorem sliceHyper_eq (θ_s : StaticHyperSpace H R) (q : DynHyperSpace H R × DynSpace H R) :
    extractHyper (assembleRaw θ_s q).1 = sliceHyper θ_s q.1 :=
  congrArg Prod.fst (extractPaths_assembleRaw θ_s q)

/-- Static pairwise routing impairment `xiPair` extracted from `θ_s`. -/
def staticXiPair [DecidableEq H] (θ_s : StaticHyperSpace H R) (i j : H) : ℝ :=
  if h : i = j then 0 else θ_s ⟨.xiPairRoute (pairOf i j h), rfl⟩

/-- Coordinate projection on `DynSpace H R` preserves `dynMeasure`. -/
theorem mp_dyn_coord (c : DynCoord H R) :
    MeasurePreserving (fun ω : DynSpace H R => ω c) dynMeasure (dynCoordLaw c) :=
  measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) c

/-- Exact `unitExp` upper tail `unitExp (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a))` for `0 ≤ a`.
-/
theorem unitExp_Ioi_eq {a : ℝ} (ha : 0 ≤ a) :
    unitExp (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic]
  have hIic : unitExp (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
    unfold unitExp expMeasure gammaMeasure
    rw [withDensity_apply _ measurableSet_Iic]
    have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one a
    simp only [ha, ↓reduceIte, one_mul] at h
    exact h
  rw [hIic, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  congr 1; ring

private theorem unitExp_Iic_zero : unitExp (Set.Iic (0 : ℝ)) = 0 := by
  have h1 : unitExp (Set.Ioi (0 : ℝ)) = 1 := by
    rw [unitExp_Ioi_eq le_rfl, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  have hcompl : Set.Iic (0 : ℝ) = (Set.Ioi (0 : ℝ))ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Ioi, h1, tsub_self]

private theorem unitUniform_Iio_le (p : ℝ) : unitUniform (Set.Iio p) ≤ ENNReal.ofReal p := by
  unfold unitUniform
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    inv_one, one_mul]
  have hle : volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio p) ≤ volume (Set.Ioo (0 : ℝ) p) :=
    measure_mono fun x hx => ⟨hx.1.1, hx.2⟩
  exact hle.trans (by rw [Real.volume_Ioo, sub_zero])

private theorem exp_log_mul_eq {c b : ℝ} (hc : 0 < c) :
    c * Real.exp b = Real.exp (Real.log c + b) := by
  rw [Real.exp_add, Real.exp_log hc]

private theorem max_gt_of_scale_lt {a S E : ℝ} (ha : 0 ≤ a) (hS : 0 < S)
    (h : a < S * max 0 E) : a / S < E := by
  have hmax : a / S < max 0 E := by
    rw [div_lt_iff₀ hS, mul_comm]; exact h
  have hnn : 0 ≤ a / S := div_nonneg ha hS.le
  rcases le_total 0 E with hge | hle
  · rwa [max_eq_right hge] at hmax
  · rw [max_eq_left hle] at hmax; linarith

private theorem nonempty_dynHyperSpace : Nonempty (DynHyperSpace H R) := by
  have h1 : (dynHyperMeasure (H := H) (R := R)) Set.univ = 1 := measure_univ
  by_contra h'; rw [not_nonempty_iff] at h'
  have : (Set.univ : Set (DynHyperSpace H R)) = ∅ := Set.eq_empty_of_isEmpty _
  simp [this] at h1

private theorem nonempty_dynSpace : Nonempty (DynSpace H R) := by
  have h1 : (dynMeasure (H := H) (R := R)) Set.univ = 1 := measure_univ
  by_contra h'; rw [not_nonempty_iff] at h'
  have : (Set.univ : Set (DynSpace H R)) = ∅ := Set.eq_empty_of_isEmpty _
  simp [this] at h1

private theorem splitDynHyper_not {P : DynHyperCoord H R → Prop} [DecidablePred P]
    {c : DynHyperCoord H R} (hc : ¬ P c)
    (u u' : (d : {d : DynHyperCoord H R // P d}) → d.1.1.Val)
    (v : (d : {d : DynHyperCoord H R // ¬ P d}) → d.1.1.Val) :
    (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v) c
      = (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u', v) c := by
  have h1 : (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  have h2 : (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u', v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  exact h1.trans h2.symm

private theorem splitDynHyper_yes {P : DynHyperCoord H R → Prop} [DecidablePred P]
    {c : DynHyperCoord H R} (hc : P c)
    (u : (d : {d : DynHyperCoord H R // P d}) → d.1.1.Val)
    (v v' : (d : {d : DynHyperCoord H R // ¬ P d}) → d.1.1.Val) :
    (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v) c
      = (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v') c := by
  have h1 : (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v) c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  have h2 : (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v') c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  exact h1.trans h2.symm

private theorem splitDyn_not {P : DynCoord H R → Prop} [DecidablePred P]
    {c : DynCoord H R} (hc : ¬ P c)
    (u u' : (d : {d : DynCoord H R // P d}) → d.1.Val)
    (v : (d : {d : DynCoord H R // ¬ P d}) → d.1.Val) :
    (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u, v) c
      = (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u', v) c := by
  have h1 : (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u, v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  have h2 : (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u', v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  exact h1.trans h2.symm

private theorem splitDyn_yes {P : DynCoord H R → Prop} [DecidablePred P]
    {c : DynCoord H R} (hc : P c)
    (u : (d : {d : DynCoord H R // P d}) → d.1.Val)
    (v v' : (d : {d : DynCoord H R // ¬ P d}) → d.1.Val) :
    (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u, v) c
      = (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u, v') c := by
  have h1 : (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u, v) c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  have h2 : (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u, v') c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  exact h1.trans h2.symm

private theorem pauseLaw_dirac1_pos_le (c : ℝ≥0) :
    pauseLaw c (Measure.dirac (1 : ℝ)) (Set.Ioi (0 : ℝ)) ≤ ENNReal.ofReal (c : ℝ) := by
  have hzero : ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c (Measure.dirac (1 : ℝ)) {0} := by
    unfold pauseLaw
    rw [Measure.sum_apply _ (measurableSet_singleton 0)]
    refine le_trans ?_ (le_tsum (f := fun n : ℕ =>
      (poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0}) 0)
    simp [poissonMeasure_singleton, sumLaw, Real.exp_neg]
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_gt (Set.mem_Ioi.mp hx)
  refine (measure_mono hsub).trans ?_
  rw [prob_compl_eq_one_sub (measurableSet_singleton 0)]
  refine (tsub_le_tsub_left hzero 1).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(c : ℝ))])

/-- Probability that a unit-rate Poisson switching coordinate jumps on
`(lamSw * t₀, lamSw * (t₀ + W)]` is at most `lamSw * W`. -/
private theorem dynHyperMeasure_switch_pos_le {sw : DynHyperSpace H R → Cells}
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
      = pauseLaw (Real.toNNReal (1 * (lamSw * (t₀ + W) - lamSw * t₀))) (Measure.dirac (1 : ℝ)) := by
    have hcomp : (fun θ_d : DynHyperSpace H R =>
          pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
        = (fun c : Cells => pausedPath c (lamSw * (t₀ + W)) - pausedPath c (lamSw * t₀)) ∘ sw :=
      rfl
    rw [hcomp, ← Measure.map_map hm_sub hmp.measurable, hmp.map_eq]
    exact hlaw.map_eq
  change dynHyperMeasure ((fun θ_d : DynHyperSpace H R =>
    pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀)) ⁻¹' Set.Ioi 0) ≤ _
  rw [← Measure.map_apply hm_tot measurableSet_Ioi, hmap]
  refine (pauseLaw_dirac1_pos_le _).trans (ENNReal.ofReal_le_ofReal ?_)
  have heq : (1 : ℝ) * (lamSw * (t₀ + W) - lamSw * t₀) = lamSw * W := by ring
  rw [Real.coe_toNNReal _ (by rw [heq]; exact mul_nonneg hlam hW), heq]

/-- **Generic regime-indexed lintegral bound on `dynHyperMeasure`:**
if `mOf : DynHyperSpace H R → ℤ` is independent of coordinate subset `P` while each `f m`
depends only on `P`, and `∫⁻ θ_d, f m θ_d ∂dynHyperMeasure ≤ B` for every `m : ℤ`, then
`∫⁻ θ_d, f (mOf θ_d) θ_d ∂dynHyperMeasure ≤ B`. -/
theorem dynHyperMeasure_lintegral_at_regime_le
    {mOf : DynHyperSpace H R → ℤ} (hm : Measurable mOf)
    (P : DynHyperCoord H R → Prop) [DecidablePred P]
    {f : ℤ → DynHyperSpace H R → ℝ≥0∞} (hf_meas : ∀ m, Measurable (f m))
    (hm_indep : ∀ u v u',
      mOf ((splitPiEquiv P (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = mOf ((splitPiEquiv P (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hf_indep : ∀ m u v v',
      f m ((splitPiEquiv P (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = f m ((splitPiEquiv P (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')))
    {B : ℝ≥0∞} (hbound : ∀ m, ∫⁻ θ_d, f m θ_d ∂dynHyperMeasure ≤ B) :
    ∫⁻ θ_d, f (mOf θ_d) θ_d ∂dynHyperMeasure ≤ B := by
  set e := splitPiEquiv P (fun c : DynHyperCoord H R => c.1.Val)
  set μ₁ : Measure ((c : {c : DynHyperCoord H R // P c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  set μ₂ : Measure ((c : {c : DynHyperCoord H R // ¬ P c}) → c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  have : IsProbabilityMeasure μ₁ := inferInstance
  have : IsProbabilityMeasure μ₂ := inferInstance
  have hmp : MeasurePreserving e dynHyperMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P (fun c : DynHyperCoord H R => hyperCoordLaw c.1)
  have u₀ : (c : {c : DynHyperCoord H R // P c}) → c.1.1.Val :=
    (e (Classical.choice nonempty_dynHyperSpace)).1
  have hm_diag : Measurable fun θ_d : DynHyperSpace H R => f (mOf θ_d) θ_d := by
    have heq : (fun θ_d : DynHyperSpace H R => f (mOf θ_d) θ_d)
        = fun θ_d => ⨆ m : ℤ, ({θ_d' | mOf θ_d' = m}).indicator (f m) θ_d := by
      funext θ_d
      refine le_antisymm ?_ (iSup_le fun m => ?_)
      · refine le_trans ?_ (le_iSup _ (mOf θ_d)); rw [Set.indicator_of_mem rfl]
      · by_cases h : mOf θ_d = m
        · subst h; rw [Set.indicator_of_mem rfl]
        · rw [Set.indicator_of_notMem (by simp [h])]; exact zero_le
    rw [heq]
    exact Measurable.iSup fun m =>
      (hf_meas m).indicator ((measurableSet_singleton m).preimage hm)
  have hm_uv : Measurable fun uv => f (mOf (e.symm uv)) (e.symm uv) :=
    hm_diag.comp e.symm.measurable
  have hslice : ∀ (m : ℤ) (v : (c : {c : DynHyperCoord H R // ¬ P c}) → c.1.1.Val),
      ∫⁻ u, f m (e.symm (u, v)) ∂μ₁ ≤ B := fun m v => by
    have hm_m : Measurable fun uv => f m (e.symm uv) := (hf_meas m).comp e.symm.measurable
    have hcv : ∀ v', ∫⁻ u, f m (e.symm (u, v')) ∂μ₁ = ∫⁻ u, f m (e.symm (u, v)) ∂μ₁ :=
      fun v' => lintegral_congr fun u => hf_indep m u v' v
    calc ∫⁻ u, f m (e.symm (u, v)) ∂μ₁
        = ∫⁻ v', ∫⁻ u, f m (e.symm (u, v')) ∂μ₁ ∂μ₂ := by
          simp_rw [hcv]; rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ uv, f m (e.symm uv) ∂(μ₁.prod μ₂) := (lintegral_prod_symm _ hm_m.aemeasurable).symm
      _ = ∫⁻ θ_d, f m θ_d ∂dynHyperMeasure := by
          rw [← hmp.map_eq, lintegral_map hm_m e.measurable]
          exact lintegral_congr fun θ_d => by rw [e.symm_apply_apply]
      _ ≤ B := hbound m
  calc ∫⁻ θ_d, f (mOf θ_d) θ_d ∂dynHyperMeasure
      = ∫⁻ uv, f (mOf (e.symm uv)) (e.symm uv) ∂(μ₁.prod μ₂) := by
        rw [← hmp.map_eq, lintegral_map hm_uv e.measurable]
        exact lintegral_congr fun θ_d => by rw [e.symm_apply_apply]
    _ = ∫⁻ v, (∫⁻ u, f (mOf (e.symm (u, v))) (e.symm (u, v)) ∂μ₁) ∂μ₂ :=
        lintegral_prod_symm _ hm_uv.aemeasurable
    _ ≤ ∫⁻ _v, B ∂μ₂ := lintegral_mono fun v => by
        have hrew : ∀ u, f (mOf (e.symm (u, v))) (e.symm (u, v))
            = f (mOf (e.symm (u₀, v))) (e.symm (u, v)) :=
          fun u => by rw [hm_indep u v u₀]
        rw [lintegral_congr hrew]; exact hslice _ v
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

/-- **Generic random-index event bound on `dynMeasure`:**
if `idxOf : DynSpace H R → ℤ` is independent of coordinate subset `P` while each `A k` depends
only on `P`, and `dynMeasure (A k) ≤ B` for every `k : ℤ`, then
`dynMeasure {ω | ω ∈ A (idxOf ω)} ≤ B`. -/
theorem dynMeasure_set_at_idx_le
    {idxOf : DynSpace H R → ℤ} (hidx : Measurable idxOf)
    (P : DynCoord H R → Prop) [DecidablePred P]
    {A : ℤ → Set (DynSpace H R)} (hA_meas : ∀ k, MeasurableSet (A k))
    (hidx_indep : ∀ u v u',
      idxOf ((splitPiEquiv P (fun c : DynCoord H R => c.Val)).symm (u, v))
        = idxOf ((splitPiEquiv P (fun c : DynCoord H R => c.Val)).symm (u', v)))
    (hA_indep : ∀ k u v v',
      ((splitPiEquiv P (fun c : DynCoord H R => c.Val)).symm (u, v) ∈ A k)
        ↔ ((splitPiEquiv P (fun c : DynCoord H R => c.Val)).symm (u, v') ∈ A k))
    {B : ℝ≥0∞} (hbound : ∀ k, dynMeasure (A k) ≤ B) :
    dynMeasure {ω : DynSpace H R | ω ∈ A (idxOf ω)} ≤ B := by
  set e := splitPiEquiv P (fun c : DynCoord H R => c.Val)
  set μ₁ : Measure ((c : {c : DynCoord H R // P c}) → c.1.Val) :=
    Measure.infinitePi fun c => dynCoordLaw c.1
  set μ₂ : Measure ((c : {c : DynCoord H R // ¬ P c}) → c.1.Val) :=
    Measure.infinitePi fun c => dynCoordLaw c.1
  have : IsProbabilityMeasure μ₁ := inferInstance
  have : IsProbabilityMeasure μ₂ := inferInstance
  have hmp : MeasurePreserving e dynMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P (fun c : DynCoord H R => dynCoordLaw c)
  have u₀ : (c : {c : DynCoord H R // P c}) → c.1.Val :=
    (e (Classical.choice nonempty_dynSpace)).1
  have hS_meas : MeasurableSet {ω : DynSpace H R | ω ∈ A (idxOf ω)} := by
    have heq : {ω : DynSpace H R | ω ∈ A (idxOf ω)}
        = ⋃ k : ℤ, ({ω | idxOf ω = k} ∩ A k) := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      ((measurableSet_singleton k).preimage hidx).inter (hA_meas k)
  have hslice : ∀ (k : ℤ) (v : (c : {c : DynCoord H R // ¬ P c}) → c.1.Val),
      μ₁ {u | e.symm (u, v) ∈ A k} ≤ B := fun k v => by
    have hAm : MeasurableSet (e.symm ⁻¹' A k) := (hA_meas k).preimage e.symm.measurable
    have hcv : ∀ v', μ₁ {u | e.symm (u, v') ∈ A k} = μ₁ {u | e.symm (u, v) ∈ A k} :=
      fun v' => by congr 1; ext u; exact hA_indep k u v' v
    calc μ₁ {u | e.symm (u, v) ∈ A k}
        = ∫⁻ v', μ₁ {u | e.symm (u, v') ∈ A k} ∂μ₂ := by
          simp_rw [hcv]; rw [lintegral_const, measure_univ, mul_one]
      _ = (μ₁.prod μ₂) (e.symm ⁻¹' A k) := (Measure.prod_apply_symm hAm).symm
      _ = dynMeasure (A k) := by
          rw [← hmp.map_eq, Measure.map_apply e.measurable hAm]
          congr 1; ext ω; simp
      _ ≤ B := hbound k
  have hSm_uv : MeasurableSet (e.symm ⁻¹' {ω : DynSpace H R | ω ∈ A (idxOf ω)}) :=
    hS_meas.preimage e.symm.measurable
  calc dynMeasure {ω : DynSpace H R | ω ∈ A (idxOf ω)}
      = (μ₁.prod μ₂) (e.symm ⁻¹' {ω : DynSpace H R | ω ∈ A (idxOf ω)}) := by
        rw [← hmp.map_eq, Measure.map_apply e.measurable hSm_uv]
        congr 1; ext ω; simp
    _ = ∫⁻ v, μ₁ {u | e.symm (u, v) ∈ A (idxOf (e.symm (u, v)))} ∂μ₂ :=
        Measure.prod_apply_symm hSm_uv
    _ ≤ ∫⁻ _v, B ∂μ₂ := lintegral_mono fun v => by
        have hset : {u | e.symm (u, v) ∈ A (idxOf (e.symm (u, v)))}
            = {u | e.symm (u, v) ∈ A (idxOf (e.symm (u₀, v)))} := by
          ext u; simp only [Set.mem_ofPred_eq]; rw [hidx_indep u v u₀]
        rw [hset]; exact hslice _ v
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

/-- Joint measurability of `cumIntensity (sw θ) (lamSw θ) (rate θ) t` in `θ`. -/
theorem measurable_cumIntensity_all {Θ : Type*} [MeasurableSpace Θ]
    {sw : Θ → Time → ℝ} {lamSw : Θ → ℝ} {rate : Θ → ℤ → ℝ}
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hlam_m : Measurable lamSw)
    (hrate_m : ∀ m, Measurable fun θ => rate θ m)
    (t : Time) :
    Measurable fun θ : Θ => cumIntensity (sw θ) (lamSw θ) (rate θ) t := by
  have hreg := measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m
  have hint_m : Measurable fun p : Θ × Time => rate p.1 (regimeIdx (sw p.1) (lamSw p.1) p.2) := by
    have heq : (fun p : Θ × Time => rate p.1 (regimeIdx (sw p.1) (lamSw p.1) p.2))
        = fun p => ∑' m : ℤ, if m = regimeIdx (sw p.1) (lamSw p.1) p.2 then rate p.1 m else 0 := by
      funext p; rw [tsum_ite_eq]
    rw [heq]
    refine Measurable.tsum fun m =>
      ((hrate_m m).comp measurable_fst).ite
        (measurableSet_eq_fun measurable_const hreg) measurable_const
  rcases le_total (0 : ℝ) t with ht | ht
  · have heq : (fun θ : Θ => cumIntensity (sw θ) (lamSw θ) (rate θ) t)
        = fun θ => ∫ u, rate θ (regimeIdx (sw θ) (lamSw θ) u)
            ∂(volume.restrict (Set.Ioc 0 t)) := by
      funext θ; unfold cumIntensity; rw [intervalIntegral.integral_of_le ht]
    rw [heq]
    exact hint_m.stronglyMeasurable.integral_prod_right'.measurable
  · have heq : (fun θ : Θ => cumIntensity (sw θ) (lamSw θ) (rate θ) t)
        = fun θ => -∫ u, rate θ (regimeIdx (sw θ) (lamSw θ) u)
            ∂(volume.restrict (Set.Ioc t 0)) := by
      funext θ; unfold cumIntensity; rw [intervalIntegral.integral_of_ge ht]
    rw [heq]
    exact hint_m.stronglyMeasurable.integral_prod_right'.measurable.neg

private theorem lintegral_finset_sum_meas {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} (S : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ S, Measurable (f i)) :
    ∫⁻ ω, (∑ i ∈ S, f i ω) ∂μ = ∑ i ∈ S, ∫⁻ ω, f i ω ∂μ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Exponential-moment Chernoff bound at `t = 1` for independent `unitUniform` coordinates
on `dynMeasure`:** for any injective family `c : ι → DynCoord H R` with `val b : (c b).Val → ℝ`
pushing `dynCoordLaw (c b)` to `unitUniform`, and any `0 ≤ p`,
`P(K ≤ #{b ∈ S | val b (ω (c b)) < p}) ≤ exp(-K) * (1 + p * (exp 1 - 1))^S.card`. -/
theorem dynMeasure_binomial_ge_le {ι : Type*} [DecidableEq ι]
    (c : ι → DynCoord H R) (hc_inj : Function.Injective c)
    (val : (b : ι) → (c b).Val → ℝ) (hval_m : ∀ b, Measurable (val b))
    (hval_law : ∀ b, Measure.map (val b) (dynCoordLaw (c b)) = unitUniform)
    (S : Finset ι) {p : ℝ} (hp : 0 ≤ p) (K : ℕ) :
    dynMeasure {ω : DynSpace H R | K ≤ (S.filter fun b => val b (ω (c b)) < p).card}
      ≤ ENNReal.ofReal (Real.exp (-(K : ℝ)) * (1 + p * (Real.exp 1 - 1)) ^ S.card) := by
  let A : ι → Set (DynSpace H R) := fun b => {ω | val b (ω (c b)) < p}
  have hAm : ∀ b, MeasurableSet (A b) := fun b =>
    measurableSet_lt ((hval_m b).comp (mp_dyn_coord (c b)).measurable) measurable_const
  let e1 : ℝ≥0∞ := ENNReal.ofReal (Real.exp 1 - 1)
  have he1_nn : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  let X : ι → DynSpace H R → ℝ≥0∞ := fun b ω =>
    1 + (A b).indicator (fun _ => e1) ω
  have hXm : ∀ b, Measurable (X b) := fun b =>
    (measurable_const.indicator (hAm b)).const_add 1
  have hind : iIndepFun (fun b (ω : DynSpace H R) => val b (ω (c b)))
      (dynMeasure (H := H) (R := R)) := by
    have hi0 : iIndepFun (fun i (ω : DynSpace H R) => ω i) dynMeasure :=
      iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R)) (fun _ => measurable_id)
    exact (hi0.precomp hc_inj).comp val hval_m
  have hmeasA : ∀ b, dynMeasure (A b) ≤ ENNReal.ofReal p := fun b => by
    have hmp := mp_dyn_coord (H := H) (R := R) (c b)
    have hmp' : MeasurePreserving (fun ω : DynSpace H R => val b (ω (c b)))
        dynMeasure unitUniform := by
      refine ⟨(hval_m b).comp hmp.measurable, ?_⟩
      have hcomp : (fun ω : DynSpace H R => val b (ω (c b)))
          = val b ∘ (fun ω : DynSpace H R => ω (c b)) := rfl
      rw [hcomp, ← Measure.map_map (hval_m b) hmp.measurable, hmp.map_eq, hval_law b]
    change dynMeasure ((fun ω : DynSpace H R => val b (ω (c b))) ⁻¹' Set.Iio p) ≤ _
    rw [hmp'.measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact unitUniform_Iio_le p
  have hprod_le : ∫⁻ ω, (∏ b ∈ S, X b ω) ∂dynMeasure
      ≤ ENNReal.ofReal ((1 + p * (Real.exp 1 - 1)) ^ S.card) := by
    have hexpand : ∀ ω : DynSpace H R,
        ∏ b ∈ S, X b ω
          = ∑ T ∈ S.powerset, (⋂ b ∈ T, A b).indicator (fun _ => e1 ^ T.card) ω := fun ω => by
      have h1 : ∏ b ∈ S, X b ω
          = ∑ T ∈ S.powerset, ∏ b ∈ T, (A b).indicator (fun _ => e1) ω := by
        have hcomm : ∏ b ∈ S, X b ω
            = ∏ b ∈ S, ((A b).indicator (fun _ => e1) ω + 1) :=
          Finset.prod_congr rfl fun b _ => add_comm _ _
        rw [hcomm, Finset.prod_add (fun b => (A b).indicator (fun _ => e1) ω)
          (fun _ : ι => (1 : ℝ≥0∞)) S]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_const_one, mul_one]
      rw [h1]; refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hmem : ω ∈ ⋂ b ∈ T, A b
      · rw [Set.indicator_of_mem hmem]
        calc ∏ b ∈ T, (A b).indicator (fun _ => e1) ω
            = ∏ _b ∈ T, e1 := Finset.prod_congr rfl fun b hb =>
                Set.indicator_of_mem (Set.mem_iInter₂.mp hmem b hb) _
          _ = e1 ^ T.card := Finset.prod_const _
      · rw [Set.indicator_of_notMem hmem]
        simp only [Set.mem_iInter, not_forall] at hmem
        rcases hmem with ⟨b, hb, hnb⟩
        exact Finset.prod_eq_zero hb (Set.indicator_of_notMem hnb _)
    simp_rw [hexpand]
    rw [lintegral_finset_sum_meas _ fun T _ =>
      measurable_const.indicator (Finset.measurableSet_biInter T fun b _ => hAm b)]
    have hterm : ∀ T ∈ S.powerset,
        ∫⁻ ω, (⋂ b ∈ T, A b).indicator (fun _ => e1 ^ T.card) ω ∂dynMeasure
          ≤ (ENNReal.ofReal p * e1) ^ T.card := fun T _ => by
      have hmT := Finset.measurableSet_biInter T fun b _ => hAm b
      rw [lintegral_indicator hmT, setLIntegral_const]
      have hinter : dynMeasure (⋂ b ∈ T, A b) = ∏ b ∈ T, dynMeasure (A b) :=
        iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind T
          (sets := fun _ => Set.Iio p) (fun _ _ => measurableSet_Iio)
      rw [hinter]
      calc e1 ^ T.card * ∏ b ∈ T, dynMeasure (A b)
          ≤ e1 ^ T.card * ∏ _b ∈ T, ENNReal.ofReal p :=
            mul_le_mul_right (Finset.prod_le_prod fun b _ => hmeasA b) _
        _ = e1 ^ T.card * ENNReal.ofReal p ^ T.card := by rw [Finset.prod_const]
        _ = (ENNReal.ofReal p * e1) ^ T.card := by rw [mul_pow, mul_comm]
    refine (Finset.sum_le_sum hterm).trans ?_
    have hfold : ∑ T ∈ S.powerset, (ENNReal.ofReal p * e1) ^ T.card
        = (1 + ENNReal.ofReal p * e1) ^ S.card := by
      have h := Finset.prod_add (fun _ : ι => ENNReal.ofReal p * e1)
        (fun _ : ι => (1 : ℝ≥0∞)) S
      rw [Finset.prod_const, add_comm] at h
      rw [h]; refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hfold]
    dsimp only [e1]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hp,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hp he1_nn),
      ← ENNReal.ofReal_pow (by nlinarith)]
  have hge_sub : {ω : DynSpace H R | K ≤ (S.filter fun b => val b (ω (c b)) < p).card}
      ⊆ {ω : DynSpace H R | ENNReal.ofReal (Real.exp (K : ℝ)) ≤ ∏ b ∈ S, X b ω} := by
    intro ω hK
    have hX_val : ∀ b, X b ω = if val b (ω (c b)) < p then ENNReal.ofReal (Real.exp 1) else 1 :=
      fun b => by
        dsimp only [X, e1]
        by_cases h : val b (ω (c b)) < p
        · rw [Set.indicator_of_mem (show ω ∈ A b from h)]
          simp only [h, ↓reduceIte]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one he1_nn]
          congr 1; ring
        · rw [Set.indicator_of_notMem (show ω ∉ A b from h)]
          simp only [h, ↓reduceIte, add_zero]
    have hprod_val : ∏ b ∈ S, X b ω
        = ENNReal.ofReal (Real.exp ((S.filter fun b => val b (ω (c b)) < p).card : ℝ)) := by
      have hsplit : ∏ b ∈ S, X b ω
          = (∏ b ∈ S.filter (fun b => val b (ω (c b)) < p), ENNReal.ofReal (Real.exp 1))
            * ∏ b ∈ S.filter (fun b => ¬ (val b (ω (c b)) < p)), (1 : ℝ≥0∞) := by
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun b => val b (ω (c b)) < p)]
        congr 1
        · exact Finset.prod_congr rfl fun b hb => by
            rw [hX_val b]; simp only [(Finset.mem_filter.mp hb).2, ↓reduceIte]
        · exact Finset.prod_congr rfl fun b hb => by
            rw [hX_val b]; simp only [(Finset.mem_filter.mp hb).2, ↓reduceIte]
      rw [hsplit, Finset.prod_const_one, mul_one, Finset.prod_const,
        ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_one]
    rw [Set.mem_ofPred_eq, hprod_val]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (Nat.cast_le.mpr hK))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := dynMeasure)
    (Finset.aemeasurable_prod S fun b _ => (hXm b).aemeasurable)
    (ENNReal.ofReal (Real.exp (K : ℝ)))
  simp_rw [Finset.prod_apply] at hmarkov
  have hmul : ENNReal.ofReal (Real.exp (K : ℝ))
        * dynMeasure {ω : DynSpace H R | K ≤ (S.filter fun b => val b (ω (c b)) < p).card}
      ≤ ENNReal.ofReal ((1 + p * (Real.exp 1 - 1)) ^ S.card) :=
    (mul_le_mul_right (measure_mono hge_sub) _).trans (hmarkov.trans hprod_le)
  calc dynMeasure {ω : DynSpace H R | K ≤ (S.filter fun b => val b (ω (c b)) < p).card}
      = ENNReal.ofReal (Real.exp (-(K : ℝ)))
          * (ENNReal.ofReal (Real.exp (K : ℝ))
            * dynMeasure {ω : DynSpace H R |
                K ≤ (S.filter fun b => val b (ω (c b)) < p).card}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(K : ℝ)))
          * ENNReal.ofReal ((1 + p * (Real.exp 1 - 1)) ^ S.card) :=
        mul_le_mul_right hmul _
    _ = ENNReal.ofReal (Real.exp (-(K : ℝ)) * (1 + p * (Real.exp 1 - 1)) ^ S.card) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]

end GenericNoiseHelpers

/-! ## Section 2: Device timestamp median-L2, outlier count, and callback jitter bounds -/

section DeviceNoiseBounds

/-- **Deterministic median-of-`2m+1` quadratic bound with up to `K` outliers:**
if `M` has at least `m + 1` elements of `S` with `f b ≤ M` and at least `m + 1` with `M ≤ f b`,
and at most `K` elements of `S` fail `f b = g b`, then
`((m + 1 - K : ℕ) : ℝ) * M ^ 2 ≤ ∑ b ∈ S, g b ^ 2`. -/
theorem median_sq_le_of_nonoutlier_sq {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f g : ι → ℝ) (M : ℝ) (m K : ℕ)
    (hle : m + 1 ≤ (S.filter fun b => f b ≤ M).card)
    (hge : m + 1 ≤ (S.filter fun b => M ≤ f b).card)
    (hout : (S.filter fun b => f b ≠ g b).card ≤ K) :
    ((m + 1 - K : ℕ) : ℝ) * M ^ 2 ≤ ∑ b ∈ S, g b ^ 2 := by
  classical
  let O : Finset ι := S.filter fun b => f b ≠ g b
  have hO_card : O.card ≤ K := hout
  by_cases hM : 0 ≤ M
  · let T : Finset ι := S.filter fun b => M ≤ f b
    let A : Finset ι := T \ O
    have hA_sub : A ⊆ S := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hA_card : m + 1 - K ≤ A.card := by
      have hsd : A.card = T.card - (O ∩ T).card := Finset.card_sdiff
      have hle' : (O ∩ T).card ≤ O.card := Finset.card_le_card Finset.inter_subset_left
      have hT_ge : m + 1 ≤ T.card := hge
      omega
    have hpt : ∀ b ∈ A, M ^ 2 ≤ g b ^ 2 := fun b hb => by
      have hb1 : b ∈ T := (Finset.mem_sdiff.mp hb).1
      have hbNot : b ∉ O := (Finset.mem_sdiff.mp hb).2
      have hbS : b ∈ S := (Finset.mem_filter.mp hb1).1
      have hMf : M ≤ f b := (Finset.mem_filter.mp hb1).2
      have hfg : f b = g b := by
        by_contra hne
        exact hbNot (Finset.mem_filter.mpr ⟨hbS, hne⟩)
      rw [← hfg]; nlinarith
    calc ((m + 1 - K : ℕ) : ℝ) * M ^ 2
        ≤ (A.card : ℝ) * M ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA_card) (sq_nonneg _)
      _ = ∑ _b ∈ A, M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ A, g b ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ b ∈ S, g b ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => sq_nonneg _
  · push Not at hM
    let T : Finset ι := S.filter fun b => f b ≤ M
    let A : Finset ι := T \ O
    have hA_sub : A ⊆ S := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hA_card : m + 1 - K ≤ A.card := by
      have hsd : A.card = T.card - (O ∩ T).card := Finset.card_sdiff
      have hle' : (O ∩ T).card ≤ O.card := Finset.card_le_card Finset.inter_subset_left
      have hT_ge : m + 1 ≤ T.card := hle
      omega
    have hpt : ∀ b ∈ A, M ^ 2 ≤ g b ^ 2 := fun b hb => by
      have hb1 : b ∈ T := (Finset.mem_sdiff.mp hb).1
      have hbNot : b ∉ O := (Finset.mem_sdiff.mp hb).2
      have hbS : b ∈ S := (Finset.mem_filter.mp hb1).1
      have hfM : f b ≤ M := (Finset.mem_filter.mp hb1).2
      have hfg : f b = g b := by
        by_contra hne
        exact hbNot (Finset.mem_filter.mpr ⟨hbS, hne⟩)
      rw [← hfg]; nlinarith
    calc ((m + 1 - K : ℕ) : ℝ) * M ^ 2
        ≤ (A.card : ℝ) * M ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA_card) (sq_nonneg _)
      _ = ∑ _b ∈ A, M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ A, g b ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ b ∈ S, g b ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => sq_nonneg _

/-- Exact second moment of the unit stationary Gaussian path `stationaryPath 1 1 · u` under
`stationaryLaw 1 1` is `1`. -/
theorem lintegral_sq_stationaryPath_one (u : Time) :
    ∫⁻ y : ℝ≥0 → ℝ, ENNReal.ofReal (stationaryPath 1 1 y u ^ 2) ∂(stationaryLaw 1 1) = 1 := by
  have hG := (isGaussianProcess_stationaryPath 1 zero_lt_one).hasGaussianLaw_eval u
  have hL2 : MemLp (fun y => stationaryPath 1 1 y u) 2 (stationaryLaw 1 1) := hG.memLp_two
  have hsq : Integrable (fun y => stationaryPath 1 1 y u ^ 2) (stationaryLaw 1 1) :=
    hL2.integrable_sq
  have hvar : ∫ y, stationaryPath 1 1 y u ^ 2 ∂(stationaryLaw 1 1) = 1 := by
    have h1 := variance_of_integral_eq_zero hL2.aemeasurable
      (integral_stationaryPath 1 zero_lt_one u)
    have h2 := covariance_stationaryPath 1 zero_lt_one u u
    rw [covariance_self hL2.aemeasurable] at h2
    rw [← h1, h2]; simp
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _),
    hvar, ENNReal.ofReal_one]

private theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  rw [← one_div, le_div_iff₀ hpos]
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos x]

private theorem lintegral_exp_two_repVol_le :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * z)))
        ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal (83 / 20) := by
  let f1 : ℝ → ℝ≥0∞ := (Set.Iic (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (25 / 10))
  let f2 : ℝ → ℝ≥0∞ := (Set.Ioc (0 : ℝ) 2).indicator (fun _ => ENNReal.ofReal (37 / 10))
  let f3 : ℝ → ℝ≥0∞ := (Set.Ioi (2 : ℝ)).indicator (fun _ => ENNReal.ofReal (74 / 10))
  have hpt : ∀ z : ℝ,
      ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * z)))
        ≤ (f1 z + f2 z) + f3 z := fun z => by
    have he1_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    by_cases h0 : z ≤ 0
    · dsimp only [f1, f2, f3]
      rw [Set.indicator_of_mem h0, Set.indicator_of_notMem (by simp [h0]),
        Set.indicator_of_notMem (by simp [show ¬ (2 < z) by linarith]), add_zero, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsig : sigmoid (-1 / 2 + (1 / 2) * z) ≤ 2 / 5 := by
        have h1 : sigmoid (-1 / 2 + (1 / 2) * z) ≤ sigmoid (-1 / 2) := by
          unfold sigmoid
          refine inv_anti₀ (by positivity)
            (add_le_add_right (Real.exp_le_exp.mpr (by linarith)) 1)
        refine h1.trans ?_
        unfold sigmoid
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have heh : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        have hneg : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
        rw [hneg]; linarith
      have hexp45 : Real.exp (4 / 5 : ℝ) ≤ 25 / 10 := by
        have h15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
          have := exp_le_inv_one_sub (x := (1 / 5 : ℝ)) (by norm_num)
          norm_num at this; exact this
        have hpow : Real.exp (4 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 4 := by
          rw [← Real.exp_natCast_mul]; congr 1; norm_num
        rw [hpow]
        calc Real.exp (1 / 5 : ℝ) ^ 4 ≤ (5 / 4 : ℝ) ^ 4 :=
              pow_le_pow_left₀ (Real.exp_pos _).le h15 4
          _ ≤ 25 / 10 := by norm_num
      exact (Real.exp_le_exp.mpr (by linarith)).trans hexp45
    · push Not at h0
      by_cases h2 : z ≤ 2
      · dsimp only [f1, f2, f3]
        rw [Set.indicator_of_notMem (by simp [show ¬ (z ≤ 0) by linarith]),
          Set.indicator_of_mem (show z ∈ Set.Ioc (0 : ℝ) 2 from ⟨h0, h2⟩),
          Set.indicator_of_notMem (by simp [show ¬ (2 < z) by linarith]), zero_add, add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsig : sigmoid (-1 / 2 + (1 / 2) * z) ≤ 16 / 25 := by
          have h1 : sigmoid (-1 / 2 + (1 / 2) * z) ≤ sigmoid (1 / 2) := by
            unfold sigmoid
            refine inv_anti₀ (by positivity)
              (add_le_add_right (Real.exp_le_exp.mpr (by linarith)) 1)
          refine h1.trans ?_
          unfold sigmoid
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          have heh : (9 / 16 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            have h12 : Real.exp (1 / 2 : ℝ) ≤ 16 / 9 := by
              have h14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
                have := exp_le_inv_one_sub (x := (1 / 4 : ℝ)) (by norm_num)
                norm_num at this; exact this
              have hsq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2 := by
                rw [← Real.exp_natCast_mul]; congr 1; norm_num
              rw [hsq]
              calc Real.exp (1 / 4 : ℝ) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (Real.exp_pos _).le h14 2
                _ = 16 / 9 := by norm_num
            rw [Real.exp_neg]
            have := inv_anti₀ (Real.exp_pos (1 / 2 : ℝ)) h12
            norm_num at this; exact this
          linarith
        have hexp32 : Real.exp (32 / 25 : ℝ) ≤ 37 / 10 := by
          have h750 : Real.exp (7 / 50 : ℝ) ≤ 50 / 43 := by
            have := exp_le_inv_one_sub (x := (7 / 50 : ℝ)) (by norm_num)
            norm_num at this; exact this
          have h725 : Real.exp (7 / 25 : ℝ) ≤ (50 / 43 : ℝ) ^ 2 := by
            rw [show (7 / 25 : ℝ) = (2 : ℕ) * (7 / 50 : ℝ) by norm_num, Real.exp_natCast_mul]
            exact pow_le_pow_left₀ (Real.exp_pos _).le h750 2
          rw [show (32 / 25 : ℝ) = 1 + 7 / 25 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (7 / 25 : ℝ)]
        exact (Real.exp_le_exp.mpr (by linarith)).trans hexp32
      · push Not at h2
        dsimp only [f1, f2, f3]
        rw [Set.indicator_of_notMem (by simp [show ¬ (z ≤ 0) by linarith]),
          Set.indicator_of_notMem (by simp [show ¬ (z ≤ 2) by linarith]),
          Set.indicator_of_mem h2, zero_add, zero_add]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlt : 2 * sigmoid (-1 / 2 + (1 / 2) * z) ≤ 2 := by
          linarith [sigmoid_lt_one (-1 / 2 + (1 / 2) * z)]
        have hexp2 : Real.exp 2 ≤ 74 / 10 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos (1 : ℝ)]
        exact (Real.exp_le_exp.mpr hlt).trans hexp2
  have hsym : gaussianReal 0 1 (Set.Iic (0 : ℝ)) = 1 / 2 := by
    have hmap : Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by ext x; simp
    have heq : gaussianReal 0 1 (Set.Ici (0 : ℝ)) = gaussianReal 0 1 (Set.Iic (0 : ℝ)) := by
      rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ici, hmap]
    have hsing : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton 0)]
      simp
    have hun : (Set.Iic (0 : ℝ)) ∪ (Set.Ici (0 : ℝ)) = Set.univ := by ext x; simp
    have hinter : (Set.Iic (0 : ℝ)) ∩ (Set.Ici (0 : ℝ)) = {0} := by
      ext x; simp [le_antisymm_iff]
    have hadd := measure_union_add_inter (μ := gaussianReal 0 1) (Set.Iic (0 : ℝ))
      (t := Set.Ici (0 : ℝ)) measurableSet_Ici
    rw [hun, hinter, measure_univ, hsing, add_zero, heq] at hadd
    have h2 : (2 : ℝ≥0∞) * gaussianReal 0 1 (Set.Iic (0 : ℝ)) = 1 := by
      rw [two_mul]; exact hadd.symm
    have hne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hnet : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [← ENNReal.mul_left_inj hne0 hnet, mul_comm _ (2 : ℝ≥0∞), h2,
      ENNReal.div_mul_cancel hne0 hnet]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hIoc_le : gaussianReal 0 1 (Set.Ioc (0 : ℝ) 2) ≤ 1 / 2 := by
    have hsub : Set.Ioc (0 : ℝ) 2 ⊆ (Set.Iic (0 : ℝ))ᶜ := fun x hx => not_le.mpr hx.1
    refine (measure_mono hsub).trans ?_
    rw [prob_compl_eq_one_sub measurableSet_Iic, hsym, hhalf, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hIoi_le : gaussianReal 0 1 (Set.Ioi (2 : ℝ)) ≤ ENNReal.ofReal (14 / 100) := by
    refine (gaussianReal_Ioi_le_exp (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    have he1_gt : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [show -((2 : ℝ) ^ 2 / 2) = -(2 : ℝ) by norm_num, Real.exp_neg,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [inv_le_comm₀ (mul_pos (Real.exp_pos 1) (Real.exp_pos 1)) (by norm_num)]
    nlinarith
  have hm1 : Measurable f1 := measurable_const.indicator measurableSet_Iic
  have hm2 : Measurable f2 := measurable_const.indicator measurableSet_Ioc
  have hm12 : Measurable fun z : ℝ => f1 z + f2 z := hm1.add hm2
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hm12 f3, lintegral_add_left hm1 f2]
  dsimp only [f1, f2, f3]
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_const,
    lintegral_indicator measurableSet_Ioc, setLIntegral_const,
    lintegral_indicator measurableSet_Ioi, setLIntegral_const, hsym]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_right hIoc_le _))
    (mul_le_mul_right hIoi_le _)).trans ?_
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Unconditional second-moment bound on `gpErr` under `condMeasure`:**
for any static hyperparameter `θ_s`, device `x`, and true time `t`,
`E[gpErr² | θ_s] ≤ 6 / 10 ^ 8` (valid for ALL `devReportTimeG`, zero decorrelation needed). -/
theorem condMeasure_devGpErr_sq_lintegral_le (dep : Deployment H R) (x : Option (Fin R))
    (θ_s : StaticHyperSpace H R) (t : Time) :
    let h := PathSample.devHost dep x
    let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (θ_s ⟨.devReportTimeG x, rfl⟩)
    ∫⁻ q : DynHyperSpace H R × DynSpace H R,
        ENNReal.ofReal ((
          PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
              (q.1 ⟨.devRegimeParam x 2 (regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩))
                (staticHostSwRate θ_s h) t), rfl⟩)
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3
              (regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩))
                (staticHostSwRate θ_s h) t), rfl⟩)
              * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 t))
          * stationaryPath 1 1 (q.2 (.devReportGP x)) (t / repTime)) ^ 2) ∂condMeasure
      ≤ ENNReal.ofReal (6 / 10 ^ 8) := by
  intro h repTime
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
  let g2 : ℤ → DynHyperSpace H R → ℝ≥0∞ := fun m θ_d =>
    ENNReal.ofReal ((1 / 10 ^ 8 : ℝ)
      * Real.exp ((4 / 5 : ℝ) * θ_d ⟨.devRegimeParam x 2 m, rfl⟩))
  let g3 : ℤ → DynHyperSpace H R → ℝ≥0∞ := fun m θ_d =>
    ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2)
      * θ_d ⟨.devRegimeParam x 3 m, rfl⟩)))
  have hpt : ∀ q : DynHyperSpace H R × DynSpace H R,
      ENNReal.ofReal ((
          PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
              (q.1 ⟨.devRegimeParam x 2 (mOf q.1), rfl⟩)
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3 (mOf q.1), rfl⟩)
              * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 t))
          * stationaryPath 1 1 (q.2 (.devReportGP x)) (t / repTime)) ^ 2)
        ≤ (g2 (mOf q.1) q.1 * g3 (mOf q.1) q.1)
          * ENNReal.ofReal (stationaryPath 1 1 (q.2 (.devReportGP x)) (t / repTime) ^ 2) := by
    intro q
    dsimp only [g2, g3]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hln : (PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
          (q.1 ⟨.devRegimeParam x 2 (mOf q.1), rfl⟩)) ^ 2
        = (1 / 10 ^ 8 : ℝ)
          * Real.exp ((4 / 5 : ℝ) * q.1 ⟨.devRegimeParam x 2 (mOf q.1), rfl⟩) := by
      unfold PathSample.logNorm
      rw [Real.exp_add, Real.exp_log (by norm_num), mul_pow, ← Real.exp_natCast_mul]
      congr 1; · norm_num
      · congr 1; push_cast; ring
    rw [hln]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have ht1 : Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 t) ≤ 1 :=
      (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
    have hs0 : 0 ≤ sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3 (mOf q.1), rfl⟩) :=
      (sigmoid_pos _).le
    push_cast; nlinarith
  have hm_g2 : ∀ m, Measurable (g2 m) := fun m =>
    ((Real.continuous_exp.measurable.comp (measurable_const.mul
      (mp_dynHyper_coord ⟨.devRegimeParam x 2 m, rfl⟩).measurable)).const_mul _).ennreal_ofReal
  have hm_g3 : ∀ m, Measurable (g3 m) := fun m =>
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.devRegimeParam x 3 m, rfl⟩).measurable))))).ennreal_ofReal
  have hm_A : Measurable fun θ_d : DynHyperSpace H R => g2 (mOf θ_d) θ_d * g3 (mOf θ_d) θ_d := by
    have heq : (fun θ_d : DynHyperSpace H R => g2 (mOf θ_d) θ_d * g3 (mOf θ_d) θ_d)
        = fun θ_d => ⨆ m : ℤ, ({θ_d' | mOf θ_d' = m}).indicator
            (fun θ_d' => g2 m θ_d' * g3 m θ_d') θ_d := by
      funext θ_d
      refine le_antisymm ?_ (iSup_le fun m => ?_)
      · refine le_trans ?_ (le_iSup _ (mOf θ_d)); rw [Set.indicator_of_mem rfl]
      · by_cases hm : mOf θ_d = m
        · subst hm; rw [Set.indicator_of_mem rfl]
        · rw [Set.indicator_of_notMem (by simp [hm])]; exact zero_le
    rw [heq]
    exact Measurable.iSup fun m =>
      ((hm_g2 m).mul (hm_g3 m)).indicator ((measurableSet_singleton m).preimage hm_mOf)
  have hm_gp : Measurable fun ω : DynSpace H R =>
      ENNReal.ofReal (stationaryPath 1 1 (ω (.devReportGP x)) (t / repTime) ^ 2) :=
    (((measurable_stationaryPath_apply 1 1 (t / repTime)).comp
      (mp_dyn_coord (.devReportGP x)).measurable).pow_const 2).ennreal_ofReal
  have hgp_int : ∫⁻ ω : DynSpace H R,
      ENNReal.ofReal (stationaryPath 1 1 (ω (.devReportGP x)) (t / repTime) ^ 2) ∂dynMeasure
      = 1 := by
    have hmp := mp_dyn_coord (H := H) (R := R) (.devReportGP x)
    have hm_y : Measurable fun y : ℝ≥0 → ℝ =>
        ENNReal.ofReal (stationaryPath 1 1 y (t / repTime) ^ 2) :=
      ((measurable_stationaryPath_apply 1 1 (t / repTime)).pow_const 2).ennreal_ofReal
    have hmap : ∫⁻ ω : DynSpace H R,
          ENNReal.ofReal (stationaryPath 1 1 (ω (.devReportGP x)) (t / repTime) ^ 2) ∂dynMeasure
        = ∫⁻ y : ℝ≥0 → ℝ, ENNReal.ofReal (stationaryPath 1 1 y (t / repTime) ^ 2)
            ∂(stationaryLaw 1 1) := by
      have h1 := lintegral_map (μ := dynMeasure) hm_y hmp.measurable
      rw [hmp.map_eq] at h1
      exact h1.symm
    rw [hmap, lintegral_sq_stationaryPath_one]
  refine (lintegral_mono hpt).trans ?_
  have hprod : ∫⁻ q : DynHyperSpace H R × DynSpace H R,
        (g2 (mOf q.1) q.1 * g3 (mOf q.1) q.1)
          * ENNReal.ofReal (stationaryPath 1 1 (q.2 (.devReportGP x)) (t / repTime) ^ 2)
          ∂condMeasure
      = ∫⁻ θ_d, g2 (mOf θ_d) θ_d * g3 (mOf θ_d) θ_d ∂dynHyperMeasure := by
    unfold condMeasure
    have hm_prod : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        (g2 (mOf q.1) q.1 * g3 (mOf q.1) q.1)
          * ENNReal.ofReal (stationaryPath 1 1 (q.2 (.devReportGP x)) (t / repTime) ^ 2) :=
      (hm_A.comp measurable_fst).mul (hm_gp.comp measurable_snd)
    rw [lintegral_prod _ hm_prod.aemeasurable]
    simp_rw [lintegral_const_mul _ hm_gp, hgp_int, mul_one]
  rw [hprod]
  let P23 : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.devRegimeParam x 2 m, rfl⟩ ∨ c = ⟨.devRegimeParam x 3 m, rfl⟩
  classical
  refine dynHyperMeasure_lintegral_at_regime_le hm_mOf P23
    (f := fun m θ_d => g2 m θ_d * g3 m θ_d) (fun m => (hm_g2 m).mul (hm_g3 m))
    (fun u v u' => by
      have hnot : ¬ P23 ⟨.swHostCells h, rfl⟩ := fun ⟨_, h'⟩ => by
        rcases h' with h' | h' <;> exact absurd (congrArg Subtype.val h') (by simp)
      dsimp only [mOf]; rw [splitDynHyper_not hnot u u' v])
    (fun m u v v' => by
      have hy2 : P23 ⟨.devRegimeParam x 2 m, rfl⟩ := ⟨m, Or.inl rfl⟩
      have hy3 : P23 ⟨.devRegimeParam x 3 m, rfl⟩ := ⟨m, Or.inr rfl⟩
      dsimp only [g2, g3]
      have h2 := splitDynHyper_yes hy2 u v v'
      have h3 := splitDynHyper_yes hy3 u v v'
      rw [h2, h3])
    (fun m => ?_)
  have hne23 : (⟨.devRegimeParam x 2 m, rfl⟩ : DynHyperCoord H R)
      ≠ ⟨.devRegimeParam x 3 m, rfl⟩ := fun h' => by
    have := congrArg Subtype.val h'; simp [HyperCoord.devRegimeParam.injEq] at this
  have hind : IndepFun (g2 m) (g3 m) (dynHyperMeasure (H := H) (R := R)) := by
    have hi0 : iIndepFun (fun c (θ_d : DynHyperSpace H R) => θ_d c) dynHyperMeasure :=
      iIndepFun_infinitePi (P := fun c : DynHyperCoord H R => hyperCoordLaw c.1)
        (fun _ => measurable_id)
    have hpair := hi0.indepFun hne23
    have hm2 : Measurable fun z : ℝ =>
        ENNReal.ofReal ((1 / 10 ^ 8 : ℝ) * Real.exp ((4 / 5 : ℝ) * z)) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).const_mul
        _).ennreal_ofReal
    have hm3 : Measurable fun z : ℝ =>
        ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * z))) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_sigmoid.comp
        (measurable_const.add (measurable_const.mul measurable_id))))).ennreal_ofReal
    exact hpair.comp hm2 hm3
  change ∫⁻ θ_d, (g2 m * g3 m) θ_d ∂dynHyperMeasure ≤ _
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hm_g2 m) (hm_g3 m) hind]
  have hI2 : ∫⁻ θ_d, g2 m θ_d ∂dynHyperMeasure
      = ENNReal.ofReal ((1 / 10 ^ 8 : ℝ) * Real.exp (8 / 25 : ℝ)) := by
    have hmpz := mp_dynHyper_coord (H := H) (R := R) ⟨.devRegimeParam x 2 m, rfl⟩
    have hm2 : Measurable fun z : ℝ =>
        ENNReal.ofReal ((1 / 10 ^ 8 : ℝ) * Real.exp ((4 / 5 : ℝ) * z)) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).const_mul
        _).ennreal_ofReal
    have hmap := lintegral_map (μ := dynHyperMeasure) hm2 hmpz.measurable
    have hlaw : Measure.map (fun θ_d : DynHyperSpace H R => θ_d ⟨.devRegimeParam x 2 m, rfl⟩)
        dynHyperMeasure = gaussianReal 0 1 := by simpa [hyperCoordLaw] using hmpz.map_eq
    rw [hlaw] at hmap
    change ∫⁻ θ_d, (fun z : ℝ => ENNReal.ofReal ((1 / 10 ^ 8 : ℝ) * Real.exp ((4 / 5 : ℝ) * z)))
        (θ_d ⟨.devRegimeParam x 2 m, rfl⟩) ∂dynHyperMeasure = _
    rw [← hmap]
    have hint : Integrable (fun z : ℝ => (1 / 10 ^ 8 : ℝ) * Real.exp ((4 / 5 : ℝ) * z))
        (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal _).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity),
      integral_const_mul, integral_exp_mul_gaussianReal]
    congr 2; norm_num
  have hI3 : ∫⁻ θ_d, g3 m θ_d ∂dynHyperMeasure ≤ ENNReal.ofReal (83 / 20) := by
    have hmpz := mp_dynHyper_coord (H := H) (R := R) ⟨.devRegimeParam x 3 m, rfl⟩
    have hm3 : Measurable fun z : ℝ =>
        ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * z))) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_sigmoid.comp
        (measurable_const.add (measurable_const.mul measurable_id))))).ennreal_ofReal
    have hmap := lintegral_map (μ := dynHyperMeasure) hm3 hmpz.measurable
    have hlaw : Measure.map (fun θ_d : DynHyperSpace H R => θ_d ⟨.devRegimeParam x 3 m, rfl⟩)
        dynHyperMeasure = gaussianReal 0 1 := by simpa [hyperCoordLaw] using hmpz.map_eq
    rw [hlaw] at hmap
    change ∫⁻ θ_d, (fun z : ℝ => ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * z))))
        (θ_d ⟨.devRegimeParam x 3 m, rfl⟩) ∂dynHyperMeasure ≤ _
    rw [← hmap]
    exact lintegral_exp_two_repVol_le
  rw [hI2]
  refine (mul_le_mul_right hI3 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp825 : Real.exp (8 / 25 : ℝ) ≤ 142 / 100 := by
    have h425 : Real.exp (4 / 25 : ℝ) ≤ 25 / 21 := by
      have := exp_le_inv_one_sub (x := (4 / 25 : ℝ)) (by norm_num)
      norm_num at this; exact this
    have hsq : Real.exp (8 / 25 : ℝ) = Real.exp (4 / 25 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    rw [hsq]
    calc Real.exp (4 / 25 : ℝ) ^ 2 ≤ (25 / 21 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le h425 2
      _ ≤ 142 / 100 := by norm_num
  nlinarith

/-- Deterministic quantization error bound on `devTotalReportErr`. -/
theorem devQuantErr_abs_le (x : Option (Fin R)) (t : Time) (θ_s : StaticHyperSpace H R)
    (ω : DynSpace H R) :
    let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ_s ⟨.devQuantStepG x, rfl⟩)
    |qStep * (Int.fract (t / qStep + ω (.devQuantU x 0)) - 1 / 2)| ≤ qStep / 2 := by
  intro qStep
  have hqs : 0 ≤ qStep := (PathSample.logNorm_pos _ _ _).le
  have h0 : (0 : ℝ) ≤ Int.fract (t / qStep + ω (.devQuantU x 0)) := Int.fract_nonneg _
  have h1 : Int.fract (t / qStep + ω (.devQuantU x 0)) < 1 := Int.fract_lt_one _
  have habs : |Int.fract (t / qStep + ω (.devQuantU x 0)) - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg hqs]
  calc qStep * |Int.fract (t / qStep + ω (.devQuantU x 0)) - 1 / 2|
      ≤ qStep * (1 / 2) := mul_le_mul_of_nonneg_left habs hqs
    _ = qStep / 2 := by ring

private theorem exp_neg_nat_le {n : ℕ} :
    Real.exp (-(n : ℝ)) ≤ (100 / 271 : ℝ) ^ n := by
  have he1 : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hinv : Real.exp (-1 : ℝ) ≤ 100 / 271 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hpow : Real.exp (-(n : ℝ)) = Real.exp (-1 : ℝ) ^ n := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [hpow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hinv n

/-- **3-band Chernoff outlier-count bound on `condMeasure`:**
for any `S : Finset ℕ` with `S.card ≤ 131` and block times `tOf b ∈ [t₀, t₀ + W]`,
`P(≥ 55 outliers in S | θ_s) ≤ staticHostSwRate θ_s h * W + 1 / 10 ^ 9`. -/
theorem condMeasure_devOutlier_ge_55_le (dep : Deployment H R) (x : Option (Fin R))
    (θ_s : StaticHyperSpace H R)
    (hxi : (θ_s ⟨.xiHostOs (PathSample.devHost dep x), rfl⟩ : ℝ) ≤ 5 / 2)
    (t₀ W : Time) (hW : 0 ≤ W)
    (S : Finset ℕ) (hS : S.card ≤ 131) (tOf : ℕ → Time)
    (ht : ∀ b ∈ S, t₀ ≤ tOf b ∧ tOf b ≤ t₀ + W) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        55 ≤ (S.filter fun b => q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1)
              (PathSample.devHost dep x)
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              (PathSample.devHost dep x) (tOf b))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b)))).card}
      ≤ ENNReal.ofReal (staticHostSwRate θ_s (PathSample.devHost dep x) * W + 1 / 10 ^ 9) := by
  let h := PathSample.devHost dep x
  let lamSw := staticHostSwRate θ_s h
  have hlam_pos : 0 < lamSw := PathSample.logNorm_pos _ _ _
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swHostCells h, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swHostCells h, rfl⟩) (lamSw * t₀)}
  let E_1 : Set (DynHyperSpace H R × DynSpace H R) :=
    Set.univ ×ˢ {ω : DynSpace H R | 55 ≤ (S.filter fun b => ω (.devOutU x b) < (3 / 20 : ℝ)).card}
  let E_2 : Set (DynHyperSpace H R × DynSpace H R) :=
    {θ_d : DynHyperSpace H R | (26 / 5 : ℝ) < θ_d ⟨.devRegimeParam x 4 (mOf θ_d), rfl⟩}
      ×ˢ {ω : DynSpace H R | 55 ≤ (S.filter fun b => ω (.devOutU x b) < (1 / 4 : ℝ)).card}
  let E_3 : Set (DynHyperSpace H R) :=
    {θ_d : DynHyperSpace H R | (7 : ℝ) < θ_d ⟨.devRegimeParam x 4 (mOf θ_d), rfl⟩}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        55 ≤ (S.filter fun b => q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b)))).card}
      ⊆ (E_sw ×ˢ Set.univ) ∪ (E_1 ∪ (E_2 ∪ (E_3 ×ˢ Set.univ))) := by
    intro q hcard
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl ⟨hsw, Set.mem_univ _⟩
    · right
      have hsw_eq : pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * (t₀ + W))
          = pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * t₀) := by
        have hle := pausedPath_monotone (q.1 ⟨.swHostCells h, rfl⟩)
          (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
        simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw
        linarith
      have hreg_eq : ∀ b ∈ S,
          PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1) h (tOf b) = mOf q.1 := by
        intro b hb
        rw [sliceHyper_eq θ_s q]
        have hlo := pausedPath_monotone (q.1 ⟨.swHostCells h, rfl⟩)
          (mul_le_mul_of_nonneg_left (ht b hb).1 hlam_pos.le)
        have hhi := pausedPath_monotone (q.1 ⟨.swHostCells h, rfl⟩)
          (mul_le_mul_of_nonneg_left (ht b hb).2 hlam_pos.le)
        change ⌊pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * tOf b)⌋
          = ⌊pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * t₀)⌋
        rw [show pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * tOf b)
            = pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * t₀) by linarith]
      let z4 : ℝ := q.1 ⟨.devRegimeParam x 4 (mOf q.1), rfl⟩
      have hout_le : ∀ b ∈ S,
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b)))
            ≤ (1 / 2) * sigmoid (-7 / 2 + (1 / 2) * max 0 z4) := fun b hb => by
        rw [hreg_eq b hb, sliceHyper_eq θ_s q]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        unfold sigmoid
        refine inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr ?_) 1)
        have ht1 : Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 2 (tOf b)) ≤ 1 :=
          (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
        have hxi_q : PathSample.xiOs (sliceHyper θ_s q.1) h ≤ 5 / 2 := hxi
        have hz4_le : (3 / 10 : ℝ) * z4 ≤ (1 / 2 : ℝ) * max 0 z4 := by
          rcases le_or_gt 0 z4 with h0 | h0
          · rw [max_eq_right h0]; linarith
          · rw [max_eq_left h0.le]; linarith
        change -(-7 / 2 + (1 / 2) * max 0 z4)
          ≤ -(-5 + (2 / 5) * PathSample.xiOs (sliceHyper θ_s q.1) h + (3 / 10) * z4
            + (1 / 2) * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 2 (tOf b)))
        linarith
      by_cases hz1 : z4 ≤ 26 / 5
      · left; refine ⟨Set.mem_univ _, ?_⟩
        have hmz1 : max 0 z4 ≤ 26 / 5 := max_le (by norm_num) hz1
        have hp1 : (1 / 2 : ℝ) * sigmoid (-7 / 2 + (1 / 2) * max 0 z4) ≤ 3 / 20 := by
          have h1 : sigmoid (-7 / 2 + (1 / 2) * max 0 z4) ≤ sigmoid (-9 / 10) := by
            unfold sigmoid
            refine inv_anti₀ (by positivity)
              (add_le_add_right (Real.exp_le_exp.mpr (by linarith)) 1)
          have h2 : sigmoid (-9 / 10) ≤ 3 / 10 := by
            unfold sigmoid
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            have he9 : (7 / 3 : ℝ) ≤ Real.exp (9 / 10 : ℝ) := by
              have he1 : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have hem : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10 : ℝ) := by
                linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
              rw [show (9 / 10 : ℝ) = 1 + (-1 / 10) by norm_num, Real.exp_add]
              nlinarith [Real.exp_pos (-1 / 10 : ℝ)]
            rw [show -(-9 / 10 : ℝ) = 9 / 10 by norm_num]; linarith
          linarith
        refine le_trans hcard (Finset.card_le_card fun b hb => ?_)
        rcases Finset.mem_filter.mp hb with ⟨hbS, hlt⟩
        exact Finset.mem_filter.mpr ⟨hbS, lt_of_lt_of_le hlt ((hout_le b hbS).trans hp1)⟩
      · push Not at hz1
        by_cases hz2 : z4 ≤ 7
        · right; left; refine ⟨hz1, ?_⟩
          have hmz2 : max 0 z4 ≤ 7 := max_le (by norm_num) hz2
          have hp2 : (1 / 2 : ℝ) * sigmoid (-7 / 2 + (1 / 2) * max 0 z4) ≤ 1 / 4 := by
            have h1 : sigmoid (-7 / 2 + (1 / 2) * max 0 z4) ≤ sigmoid 0 := by
              unfold sigmoid
              refine inv_anti₀ (by positivity)
                (add_le_add_right (Real.exp_le_exp.mpr (by linarith)) 1)
            have h2 : sigmoid 0 = 1 / 2 := by unfold sigmoid; norm_num
            linarith
          refine le_trans hcard (Finset.card_le_card fun b hb => ?_)
          rcases Finset.mem_filter.mp hb with ⟨hbS, hlt⟩
          exact Finset.mem_filter.mpr ⟨hbS, lt_of_lt_of_le hlt ((hout_le b hbS).trans hp2)⟩
        · push Not at hz2
          exact Or.inr (Or.inr ⟨hz2, Set.mem_univ _⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))).trans ?_
  have hP_sw : condMeasure (E_sw ×ˢ Set.univ) ≤ ENNReal.ofReal (lamSw * W) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    have hmp_sw : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swHostCells h, rfl⟩)
        dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
      simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swHostCells h, rfl⟩
    exact dynHyperMeasure_switch_pos_le hmp_sw hlam_pos.le hW
  have hbinom : ∀ {p : ℝ}, 0 ≤ p →
      dynMeasure {ω : DynSpace H R | 55 ≤ (S.filter fun b => ω (.devOutU x b) < p).card}
        ≤ ENNReal.ofReal ((100 / 271 : ℝ) ^ 55 * (1 + p * (172 / 100 : ℝ)) ^ 131) := by
    intro p hp
    have h := dynMeasure_binomial_ge_le (H := H) (R := R) (fun b => .devOutU x b)
      (fun a b hab => by cases hab; rfl) (fun _ => id) (fun _ => measurable_id)
      (fun b => by simp [dynCoordLaw]) S hp 55
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have he1_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp (-(55 : ℕ) : ℝ) ≤ (100 / 271 : ℝ) ^ 55 := exp_neg_nat_le
    have hnn1 : 0 ≤ 1 + p * (Real.exp 1 - 1) := by nlinarith [Real.one_le_exp zero_le_one]
    have h2 : (1 + p * (Real.exp 1 - 1)) ^ S.card ≤ (1 + p * (172 / 100 : ℝ)) ^ 131 := by
      have hbase : 1 + p * (Real.exp 1 - 1) ≤ 1 + p * (172 / 100 : ℝ) := by nlinarith
      have hge1 : 1 ≤ 1 + p * (172 / 100 : ℝ) := by nlinarith
      calc (1 + p * (Real.exp 1 - 1)) ^ S.card
          ≤ (1 + p * (172 / 100 : ℝ)) ^ S.card := pow_le_pow_left₀ hnn1 hbase S.card
        _ ≤ (1 + p * (172 / 100 : ℝ)) ^ 131 := pow_le_pow_right₀ hge1 hS
    exact mul_le_mul h1 h2 (pow_nonneg hnn1 _) (by positivity)
  let P4 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.devRegimeParam x 4 m, rfl⟩
  classical
  have hz4_tail : ∀ {z : ℝ}, 0 ≤ z →
      dynHyperMeasure {θ_d : DynHyperSpace H R |
          z < θ_d ⟨.devRegimeParam x 4 (mOf θ_d), rfl⟩}
        ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := fun {z} hz =>
    dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P4
      (fun u v u' => congrArg pausedPath (by
        have hnot : ¬ P4 ⟨.swHostCells h, rfl⟩ := fun ⟨_, h'⟩ =>
          absurd (congrArg Subtype.val h') (by simp)
        exact splitDynHyper_not hnot u u' v))
      (fun m u v v' => splitDynHyper_yes ⟨m, rfl⟩ u v v')
      (fun m => mp_dynHyper_coord ⟨.devRegimeParam x 4 m, rfl⟩) hz
  have hP1 : condMeasure E_1
      ≤ ENNReal.ofReal ((100 / 271 : ℝ) ^ 55 * (1 + (3 / 20 : ℝ) * (172 / 100 : ℝ)) ^ 131) := by
    unfold condMeasure E_1; rw [Measure.prod_prod, measure_univ, one_mul]
    exact hbinom (by norm_num)
  have hP2 : condMeasure E_2
      ≤ ENNReal.ofReal ((100 / 271 : ℝ) ^ 13
          * ((100 / 271 : ℝ) ^ 55 * (1 + (1 / 4 : ℝ) * (172 / 100 : ℝ)) ^ 131)) := by
    unfold condMeasure E_2; rw [Measure.prod_prod]
    have hA : dynHyperMeasure {θ_d : DynHyperSpace H R |
          (26 / 5 : ℝ) < θ_d ⟨.devRegimeParam x 4 (mOf θ_d), rfl⟩}
        ≤ ENNReal.ofReal ((100 / 271 : ℝ) ^ 13) := by
      refine (hz4_tail (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact (Real.exp_le_exp.mpr (by norm_num : -((26 / 5 : ℝ) ^ 2 / 2) ≤ -(13 : ℕ))).trans
        exp_neg_nat_le
    refine (mul_le_mul hA (hbinom (by norm_num)) zero_le zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hP3 : condMeasure (E_3 ×ˢ Set.univ) ≤ ENNReal.ofReal ((100 / 271 : ℝ) ^ 24) := by
    unfold condMeasure E_3; rw [Measure.prod_prod, measure_univ, mul_one]
    refine (hz4_tail (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (Real.exp_le_exp.mpr (by norm_num : -((7 : ℝ) ^ 2 / 2) ≤ -(24 : ℕ))).trans
      exp_neg_nat_le
  refine (add_le_add hP_sw (add_le_add hP1 (add_le_add hP2 hP3))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hlam_pos.le hW) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnum : (100 / 271 : ℝ) ^ 55 * (1 + (3 / 20 : ℝ) * (172 / 100 : ℝ)) ^ 131
      + ((100 / 271 : ℝ) ^ 13
          * ((100 / 271 : ℝ) ^ 55 * (1 + (1 / 4 : ℝ) * (172 / 100 : ℝ)) ^ 131)
        + (100 / 271 : ℝ) ^ 24)
      ≤ 1 / 10 ^ 9 := by norm_num
  linarith

/-- **Callback jitter tail under `condMeasure`:**
on any static point `θ_s` with `staticXiOs θ_s (devHost dep x) ≤ xi_hi`, for any `z₀ ≥ 0`, `a ≥ 0`:
`P(a < devCbJitter ...) ≤ exp(-(z₀² / 2)) + exp(-(a / ((3 / 10000) * exp(xi_hi/2 + 2*z₀/5))))`. -/
theorem condMeasure_devCbJitter_gt_le (dep : Deployment H R) (x : Option (Fin R))
    (θ_s : StaticHyperSpace H R) (b : ℕ) (t : Time)
    {xi_hi z₀ a : ℝ} (hxi : staticXiOs θ_s (PathSample.devHost dep x) ≤ xi_hi)
    (hz0 : 0 ≤ z₀) (ha : 0 ≤ a) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.devCbJitter (extractHyper (assembleRaw θ_s q).1)
              (extractDyn q.2) dep x b t}
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))
          + Real.exp (-(a / ((3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * xi_hi
              + (2 / 5 : ℝ) * z₀))))) := by
  let h := PathSample.devHost dep x
  let S_hi : ℝ := (3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * xi_hi + (2 / 5 : ℝ) * z₀)
  have hS_pos : 0 < S_hi := by dsimp only [S_hi]; positivity
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.devCbJitter (extractHyper (assembleRaw θ_s q).1)
              (extractDyn q.2) dep x b t}
      ⊆ ({θ_d : DynHyperSpace H R | z₀ < θ_d ⟨.devRegimeParam x 0 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
        ∪ (Set.univ ×ˢ {ω : DynSpace H R | a / S_hi < ω (.devCbExp x b)}) := by
    intro q hgt
    by_cases hz : z₀ < q.1 ⟨.devRegimeParam x 0 (mOf q.1), rfl⟩
    · exact Or.inl ⟨hz, Set.mem_univ _⟩
    · push Not at hz
      right; refine ⟨Set.mem_univ _, ?_⟩
      refine max_gt_of_scale_lt ha hS_pos (lt_of_lt_of_le hgt ?_)
      rw [sliceHyper_eq θ_s q]; unfold PathSample.devCbJitter
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hvol : Real.exp (sigmoid (-1 / 2 + (1 / 2) * sliceHyper θ_s q.1
            (.devRegimeParam x 1 (PathSample.hostRegime (sliceHyper θ_s q.1) h t)))
          * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 0 t)) ≤ 3 :=
        (Real.exp_le_exp.mpr (sigmoid_mul_tanh_le_one _ _)).trans
          (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      have hsc : PathSample.logNorm (Real.log (1 / 10000)
            + (1 / 2) * PathSample.xiOs (sliceHyper θ_s q.1) h) (2 / 5)
            (sliceHyper θ_s q.1 (.devRegimeParam x 0
              (PathSample.hostRegime (sliceHyper θ_s q.1) h t)))
          ≤ (1 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * xi_hi + (2 / 5 : ℝ) * z₀) := by
        unfold PathSample.logNorm
        rw [exp_log_mul_eq (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        change Real.log (1 / 10000) + (1 / 2) * staticXiOs θ_s h
          + (2 / 5) * q.1 ⟨.devRegimeParam x 0 (mOf q.1), rfl⟩ ≤ _
        linarith
      calc _ ≤ ((1 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * xi_hi + (2 / 5 : ℝ) * z₀)) * 3 :=
            mul_le_mul hsc hvol (Real.exp_pos _).le (by positivity)
        _ = S_hi := by dsimp only [S_hi]; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  unfold condMeasure
  rw [Measure.prod_prod, measure_univ, mul_one, Measure.prod_prod, measure_univ, one_mul]
  let P0 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.devRegimeParam x 0 m, rfl⟩
  classical
  have hP1 : dynHyperMeasure {θ_d : DynHyperSpace H R |
        z₀ < θ_d ⟨.devRegimeParam x 0 (mOf θ_d), rfl⟩}
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) :=
    dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P0
      (fun u v u' => congrArg pausedPath (by
        have hnot : ¬ P0 ⟨.swHostCells h, rfl⟩ := fun ⟨_, h'⟩ =>
          absurd (congrArg Subtype.val h') (by simp)
        exact splitDynHyper_not hnot u u' v))
      (fun m u v v' => splitDynHyper_yes ⟨m, rfl⟩ u v v')
      (fun m => mp_dynHyper_coord ⟨.devRegimeParam x 0 m, rfl⟩) hz0
  have hP2 : dynMeasure {ω : DynSpace H R | a / S_hi < ω (.devCbExp x b)}
      ≤ ENNReal.ofReal (Real.exp (-(a / S_hi))) := by
    have hmp := mp_dyn_coord (H := H) (R := R) (.devCbExp x b)
    change dynMeasure ((fun ω : DynSpace H R => ω (.devCbExp x b)) ⁻¹' Set.Ioi (a / S_hi)) ≤ _
    rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    exact (unitExp_Ioi_eq (div_nonneg ha hS_pos.le)).le
  refine (add_le_add hP1 hP2).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

end DeviceNoiseBounds

/-! ## Section 3: Per-packet drop, MAC retry/exhaustion, and exponential jitter bounds -/

section NetworkNoiseBounds

/-- Helper: Gaussian log-normal moment at a switched link regime coordinate. -/
private theorem dynHyperMeasure_link_exp_at_regime_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R) (t : Time) (idx : Fin 30) {c0 α : ℝ} (hc0 : 0 ≤ c0) :
    let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
      regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (staticLinkSwRate θ_s i j) t
    ∫⁻ θ_d : DynHyperSpace H R,
        ENNReal.ofReal (c0 * Real.exp (α * θ_d ⟨.linkRegimeParam i j idx (mOf θ_d), rfl⟩))
        ∂dynHyperMeasure
      ≤ ENNReal.ofReal (c0 * Real.exp (α ^ 2 / 2)) := by
  intro mOf
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
  let P : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j idx m, rfl⟩
  classical
  refine dynHyperMeasure_lintegral_at_regime_le hm_mOf P
    (f := fun m θ_d => ENNReal.ofReal (c0 * Real.exp (α * θ_d ⟨.linkRegimeParam i j idx m, rfl⟩)))
    (fun m => ((Real.continuous_exp.measurable.comp (measurable_const.mul
      (mp_dynHyper_coord ⟨.linkRegimeParam i j idx m, rfl⟩).measurable)).const_mul
      _).ennreal_ofReal)
    (fun u v u' => by
      have hnot : ¬ P ⟨.swLinkCells i j, rfl⟩ := fun ⟨_, h'⟩ =>
        absurd (congrArg Subtype.val h') (by simp)
      dsimp only [mOf]; rw [splitDynHyper_not hnot u u' v])
    (fun m u v v' => by rw [splitDynHyper_yes ⟨m, rfl⟩ u v v'])
    (fun m => ?_)
  have hmpz := mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j idx m, rfl⟩
  have hmg : Measurable fun z : ℝ => ENNReal.ofReal (c0 * Real.exp (α * z)) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).const_mul
      _).ennreal_ofReal
  have hmap := lintegral_map (μ := dynHyperMeasure) hmg hmpz.measurable
  have hlaw : Measure.map (fun θ_d : DynHyperSpace H R => θ_d ⟨.linkRegimeParam i j idx m, rfl⟩)
      dynHyperMeasure = gaussianReal 0 1 := by simpa [hyperCoordLaw] using hmpz.map_eq
  rw [hlaw] at hmap
  change ∫⁻ θ_d, (fun z : ℝ => ENNReal.ofReal (c0 * Real.exp (α * z)))
      (θ_d ⟨.linkRegimeParam i j idx m, rfl⟩) ∂dynHyperMeasure ≤ _
  rw [← hmap]
  have hint : Integrable (fun z : ℝ => c0 * Real.exp (α * z)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal _).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => mul_nonneg hc0 (Real.exp_pos _).le),
    integral_const_mul, integral_exp_mul_gaussianReal]

/-- **Per-packet independent drop probability bound under `condMeasure`:**
for any static `θ_s` with `staticXiPairNet θ_s i j ≤ wn_hi`, packet index `pkt`, and time `t`:
`P(ω (.pktDropU i j pkt) < dropProbAt θ i j t) ≤ exp (-23 / 2 + 3 * wn_hi + 8 / 25)`. -/
theorem condMeasure_pktDrop_le [DecidableEq H] (i j : H) (θ_s : StaticHyperSpace H R)
    (t : Time) (pkt : ℕ) {wn_hi : ℝ} (hwn : staticXiPairNet θ_s i j ≤ wn_hi) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        q.2 (.pktDropU i j pkt)
          < PathSample.dropProbAt (extractHyper (assembleRaw θ_s q).1) i j t}
      ≤ ENNReal.ofReal (Real.exp (-23 / 2 + 3 * wn_hi + 8 / 25)) := by
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (staticLinkSwRate θ_s i j) t
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
  let c0 : ℝ := Real.exp (-23 / 2 + 3 * wn_hi)
  have hc0 : 0 < c0 := Real.exp_pos _
  let B : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | q.2 (.pktDropU i j pkt)
      < c0 * Real.exp ((4 / 5 : ℝ) * q.1 ⟨.linkRegimeParam i j 26 (mOf q.1), rfl⟩)}
  have hB_meas : MeasurableSet B := by
    have heq : B = ⋃ m : ℤ, ({q : DynHyperSpace H R × DynSpace H R | mOf q.1 = m}
        ∩ {q | q.2 (.pktDropU i j pkt)
          < c0 * Real.exp ((4 / 5 : ℝ) * q.1 ⟨.linkRegimeParam i j 26 m, rfl⟩)}) := by
      ext q; simp [B]
    rw [heq]
    refine MeasurableSet.iUnion fun m =>
      ((measurableSet_singleton m).preimage (hm_mOf.comp measurable_fst)).inter ?_
    exact measurableSet_lt ((mp_dyn_coord (.pktDropU i j pkt)).measurable.comp measurable_snd)
      ((Real.continuous_exp.measurable.comp (measurable_const.mul
        ((mp_dynHyper_coord ⟨.linkRegimeParam i j 26 m, rfl⟩).measurable.comp
          measurable_fst))).const_mul c0)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        q.2 (.pktDropU i j pkt)
          < PathSample.dropProbAt (extractHyper (assembleRaw θ_s q).1) i j t} ⊆ B := by
    intro q hlt
    show q.2 (.pktDropU i j pkt)
      < c0 * Real.exp ((4 / 5 : ℝ) * q.1 ⟨.linkRegimeParam i j 26 (mOf q.1), rfl⟩)
    rw [Set.mem_ofPred_eq, sliceHyper_eq θ_s q] at hlt
    refine lt_of_lt_of_le hlt ?_
    unfold PathSample.dropProbAt
    refine (sigmoid_le_exp _).trans ?_
    dsimp only [c0]; rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hst := sigmoid_mul_tanh_le_one
      ((1 / 2) * sliceHyper θ_s q.1 (.linkRegimeParam i j 27
        (PathSample.linkRegime (sliceHyper θ_s q.1) i j t)))
      (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 t)
    change -25 / 2 + 3 * staticXiPairNet θ_s i j
      + (4 / 5) * q.1 ⟨.linkRegimeParam i j 26 (mOf q.1), rfl⟩
      + sigmoid ((1 / 2) * sliceHyper θ_s q.1 (.linkRegimeParam i j 27
          (PathSample.linkRegime (sliceHyper θ_s q.1) i j t)))
        * Real.tanh (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 t) ≤ _
    linarith
  refine (measure_mono hsub).trans ?_
  have hprod : condMeasure B
      = ∫⁻ θ_d : DynHyperSpace H R, dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ B}
          ∂dynHyperMeasure := by
    unfold condMeasure; rw [Measure.prod_apply hB_meas]; rfl
  rw [hprod]
  have hfiber : ∀ θ_d : DynHyperSpace H R,
      dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ B}
        ≤ ENNReal.ofReal (c0 * Real.exp ((4 / 5 : ℝ)
            * θ_d ⟨.linkRegimeParam i j 26 (mOf θ_d), rfl⟩)) := fun θ_d => by
    have hmp := mp_dyn_coord (H := H) (R := R) (.pktDropU i j pkt)
    set p : ℝ := c0 * Real.exp ((4 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 26 (mOf θ_d), rfl⟩)
    change dynMeasure ((fun ω : DynSpace H R => ω (.pktDropU i j pkt)) ⁻¹' Set.Iio p) ≤ _
    rw [hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact unitUniform_Iio_le p
  refine (lintegral_mono hfiber).trans ?_
  refine (dynHyperMeasure_link_exp_at_regime_le i j θ_s t 26 hc0.le).trans ?_
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  dsimp only [c0]; rw [← Real.exp_add]; congr 1; ring

/-- **Per-packet MAC retry exhaustion bound under `condMeasure` (when `sb ≤ 0 ∧ chb ≤ 0`):**
for any static `θ_s` with `staticXiPairNet θ_s i j ≤ wn_hi`, packet index `pkt`, and `rel, ct`:
`P(ω (.pktMacU i j pkt) < macFailProb ... ^ 5) ≤ (3 / 5) ^ 5 * exp (-71 / 6 + 10 * wn_hi + 25 / 8)`.
-/
theorem condMeasure_pktMac_fail_le [DecidableEq H] (i j : H) (θ_s : StaticHyperSpace H R)
    (rel ct : Time) (pkt : ℕ) {wn_hi : ℝ} (hwn : staticXiPairNet θ_s i j ≤ wn_hi) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        q.2 (.pktMacU i j pkt)
          < PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) i j rel ct 0 0 ^ 5}
      ≤ ENNReal.ofReal ((3 / 5 : ℝ) ^ 5 * Real.exp (-71 / 6 + 10 * wn_hi + 25 / 8)) := by
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (staticLinkSwRate θ_s i j) rel
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
  let c0 : ℝ := (3 / 5 : ℝ) ^ 5 * Real.exp (-71 / 6 + 10 * wn_hi)
  have hc0 : 0 < c0 := by dsimp only [c0]; positivity
  let B : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | q.2 (.pktMacU i j pkt)
      < c0 * Real.exp ((5 / 2 : ℝ) * q.1 ⟨.linkRegimeParam i j 28 (mOf q.1), rfl⟩)}
  have hB_meas : MeasurableSet B := by
    have heq : B = ⋃ m : ℤ, ({q : DynHyperSpace H R × DynSpace H R | mOf q.1 = m}
        ∩ {q | q.2 (.pktMacU i j pkt)
          < c0 * Real.exp ((5 / 2 : ℝ) * q.1 ⟨.linkRegimeParam i j 28 m, rfl⟩)}) := by
      ext q; simp [B]
    rw [heq]
    refine MeasurableSet.iUnion fun m =>
      ((measurableSet_singleton m).preimage (hm_mOf.comp measurable_fst)).inter ?_
    exact measurableSet_lt ((mp_dyn_coord (.pktMacU i j pkt)).measurable.comp measurable_snd)
      ((Real.continuous_exp.measurable.comp (measurable_const.mul
        ((mp_dynHyper_coord ⟨.linkRegimeParam i j 28 m, rfl⟩).measurable.comp
          measurable_fst))).const_mul c0)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        q.2 (.pktMacU i j pkt)
          < PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) i j rel ct 0 0 ^ 5}
      ⊆ B := by
    intro q hlt
    show q.2 (.pktMacU i j pkt)
      < c0 * Real.exp ((5 / 2 : ℝ) * q.1 ⟨.linkRegimeParam i j 28 (mOf q.1), rfl⟩)
    rw [Set.mem_ofPred_eq, sliceHyper_eq θ_s q] at hlt
    refine lt_of_lt_of_le hlt ?_
    have hmf : PathSample.macFailProb (sliceHyper θ_s q.1) i j rel ct 0 0
        ≤ (3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * wn_hi
            + (1 / 2 : ℝ) * q.1 ⟨.linkRegimeParam i j 28 (mOf q.1), rfl⟩) := by
      unfold PathSample.macFailProb
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      refine mul_le_mul_of_nonneg_left ((sigmoid_le_exp _).trans (Real.exp_le_exp.mpr ?_))
        (by norm_num)
      have ht1 : Real.tanh (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 rel) ≤ 1 :=
        (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
      have ht2 : Real.tanh (PathSample.chGP (sliceHyper θ_s q.1) ct) ≤ 1 :=
        (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
      change (-16 / 5 + 2 * staticXiPairNet θ_s i j
          + (1 / 2) * q.1 ⟨.linkRegimeParam i j 28 (mOf q.1), rfl⟩)
        + (1 / 2) * Real.tanh (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 rel)
        + (1 / 3) * Real.tanh (PathSample.chGP (sliceHyper θ_s q.1) ct) ≤ _
      linarith
    have hmf_nn : 0 ≤ PathSample.macFailProb (sliceHyper θ_s q.1) i j rel ct 0 0 :=
      mul_nonneg (by norm_num) (sigmoid_pos _).le
    calc PathSample.macFailProb (sliceHyper θ_s q.1) i j rel ct 0 0 ^ 5
        ≤ ((3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * wn_hi
            + (1 / 2 : ℝ) * q.1 ⟨.linkRegimeParam i j 28 (mOf q.1), rfl⟩)) ^ 5 :=
          pow_le_pow_left₀ hmf_nn hmf 5
      _ = c0 * Real.exp ((5 / 2 : ℝ) * q.1 ⟨.linkRegimeParam i j 28 (mOf q.1), rfl⟩) := by
          dsimp only [c0]; rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
          congr 2; push_cast; ring
  refine (measure_mono hsub).trans ?_
  have hprod : condMeasure B
      = ∫⁻ θ_d : DynHyperSpace H R, dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ B}
          ∂dynHyperMeasure := by
    unfold condMeasure; rw [Measure.prod_apply hB_meas]; rfl
  rw [hprod]
  have hfiber : ∀ θ_d : DynHyperSpace H R,
      dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ B}
        ≤ ENNReal.ofReal (c0 * Real.exp ((5 / 2 : ℝ)
            * θ_d ⟨.linkRegimeParam i j 28 (mOf θ_d), rfl⟩)) := fun θ_d => by
    have hmp := mp_dyn_coord (H := H) (R := R) (.pktMacU i j pkt)
    set p : ℝ := c0 * Real.exp ((5 / 2 : ℝ) * θ_d ⟨.linkRegimeParam i j 28 (mOf θ_d), rfl⟩)
    change dynMeasure ((fun ω : DynSpace H R => ω (.pktMacU i j pkt)) ⁻¹' Set.Iio p) ≤ _
    rw [hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact unitUniform_Iio_le p
  refine (lintegral_mono hfiber).trans ?_
  refine (dynHyperMeasure_link_exp_at_regime_le i j θ_s rel 28 hc0.le).trans ?_
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  dsimp only [c0]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Helper: independent `k`-of-`n` union of drop + MAC-exhaustion events on `dynMeasure`
(uses direct `iIndepFun_infinitePi` over disjoint coordinates, zero `pi_group` needed). -/
private theorem dynMeasure_pkt_loss_k_of_n_fiber [DecidableEq H] (i j : H)
    (S : Finset ℕ) (k : ℕ) {pD pM : ℝ} (hpD : 0 ≤ pD) (hpM : 0 ≤ pM) :
    dynMeasure {ω : DynSpace H R |
        k ≤ (S.filter fun pkt => ω (.pktDropU i j pkt) < pD ∨ ω (.pktMacU i j pkt) < pM).card}
      ≤ (S.card.choose k : ℝ≥0∞) * ENNReal.ofReal (pD + pM) ^ k := by
  classical
  let D : ℕ → Set (DynSpace H R) := fun pkt => {ω | ω (.pktDropU i j pkt) < pD}
  let M : ℕ → Set (DynSpace H R) := fun pkt => {ω | ω (.pktMacU i j pkt) < pM}
  have hsub : {ω : DynSpace H R |
        k ≤ (S.filter fun pkt => ω (.pktDropU i j pkt) < pD ∨ ω (.pktMacU i j pkt) < pM).card}
      ⊆ ⋃ T ∈ S.powersetCard k, ⋃ U ∈ T.powerset,
          (⋂ pkt ∈ U, D pkt) ∩ (⋂ pkt ∈ T \ U, M pkt) := by
    intro ω hK
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hK
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr
      ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩) ?_
    let U : Finset ℕ := T.filter fun pkt => ω (.pktDropU i j pkt) < pD
    refine Set.mem_biUnion (Finset.mem_powerset.mpr
      (Finset.filter_subset (fun pkt => ω (.pktDropU i j pkt) < pD) T)) ⟨?_, ?_⟩
    · exact Set.mem_iInter₂.mpr fun pkt hpkt => (Finset.mem_filter.mp hpkt).2
    · refine Set.mem_iInter₂.mpr fun pkt hpkt => ?_
      have hpT : pkt ∈ T := (Finset.mem_sdiff.mp hpkt).1
      have hpNot : pkt ∉ U := (Finset.mem_sdiff.mp hpkt).2
      rcases (Finset.mem_filter.mp (hTsub hpT)).2 with hD | hM
      · exact absurd (Finset.mem_filter.mpr ⟨hpT, hD⟩) hpNot
      · exact hM
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hi0 : iIndepFun (fun c (ω : DynSpace H R) => ω c) dynMeasure :=
    iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R)) (fun _ => measurable_id)
  have hT_le : ∀ T ∈ S.powersetCard k,
      dynMeasure (⋃ U ∈ T.powerset, (⋂ pkt ∈ U, D pkt) ∩ (⋂ pkt ∈ T \ U, M pkt))
        ≤ ENNReal.ofReal (pD + pM) ^ k := fun T hT => by
    rcases Finset.mem_powersetCard.mp hT with ⟨_, hTcard⟩
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hU_le : ∀ U ∈ T.powerset,
        dynMeasure ((⋂ pkt ∈ U, D pkt) ∩ (⋂ pkt ∈ T \ U, M pkt))
          ≤ ENNReal.ofReal pD ^ U.card * ENNReal.ofReal pM ^ (T \ U).card := fun U _ => by
      let idx : Finset (DynCoord H R) :=
        U.image (DynCoord.pktDropU (R := R) i j) ∪ (T \ U).image (DynCoord.pktMacU (R := R) i j)
      let sets : (c : DynCoord H R) → Set c.Val := fun c =>
        match c with
        | .pktDropU _ _ _ => Set.Iio pD
        | .pktMacU _ _ _ => Set.Iio pM
        | _ => Set.univ
      have hsets_m : ∀ c ∈ idx, MeasurableSet (sets c) := fun c hc => by
        rcases Finset.mem_union.mp hc with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨pkt, _, rfl⟩; exact measurableSet_Iio
        · rcases Finset.mem_image.mp h2 with ⟨pkt, _, rfl⟩; exact measurableSet_Iio
      have heq_set : (⋂ pkt ∈ U, D pkt) ∩ (⋂ pkt ∈ T \ U, M pkt)
          = ⋂ c ∈ idx, (fun ω : DynSpace H R => ω c) ⁻¹' sets c := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, idx, Finset.mem_union,
          Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩ c (⟨pkt, hp, rfl⟩ | ⟨pkt, hp, rfl⟩)
          · exact h1 pkt hp
          · exact h2 pkt hp
        · intro hall
          exact ⟨fun pkt hp => hall _ (Or.inl ⟨pkt, hp, rfl⟩),
            fun pkt hp => hall _ (Or.inr ⟨pkt, hp, rfl⟩)⟩
      rw [heq_set, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi0 idx hsets_m]
      dsimp only [idx]
      have hdisj : Disjoint (U.image (DynCoord.pktDropU (R := R) i j))
          ((T \ U).image (DynCoord.pktMacU (R := R) i j)) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rcases Finset.mem_image.mp hc1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hc2 with ⟨_, _, h'⟩
        cases h'
      rw [Finset.prod_union hdisj,
        Finset.prod_image (fun a _ b _ hab => by cases hab; rfl),
        Finset.prod_image (fun a _ b _ hab => by cases hab; rfl)]
      have h1 : ∏ pkt ∈ U,
            dynMeasure ((fun ω : DynSpace H R => ω (.pktDropU i j pkt)) ⁻¹' Set.Iio pD)
          ≤ ENNReal.ofReal pD ^ U.card := by
        calc ∏ pkt ∈ U,
              dynMeasure ((fun ω : DynSpace H R => ω (.pktDropU i j pkt)) ⁻¹' Set.Iio pD)
            ≤ ∏ _pkt ∈ U, ENNReal.ofReal pD := Finset.prod_le_prod fun pkt _ => by
              rw [(mp_dyn_coord (.pktDropU i j pkt)).measure_preimage
                measurableSet_Iio.nullMeasurableSet]
              exact unitUniform_Iio_le pD
          _ = ENNReal.ofReal pD ^ U.card := Finset.prod_const _
      have h2 : ∏ pkt ∈ T \ U,
            dynMeasure ((fun ω : DynSpace H R => ω (.pktMacU i j pkt)) ⁻¹' Set.Iio pM)
          ≤ ENNReal.ofReal pM ^ (T \ U).card := by
        calc ∏ pkt ∈ T \ U,
              dynMeasure ((fun ω : DynSpace H R => ω (.pktMacU i j pkt)) ⁻¹' Set.Iio pM)
            ≤ ∏ _pkt ∈ T \ U, ENNReal.ofReal pM := Finset.prod_le_prod fun pkt _ => by
              rw [(mp_dyn_coord (.pktMacU i j pkt)).measure_preimage
                measurableSet_Iio.nullMeasurableSet]
              exact unitUniform_Iio_le pM
          _ = ENNReal.ofReal pM ^ (T \ U).card := Finset.prod_const _
      exact mul_le_mul h1 h2 zero_le zero_le
    refine (Finset.sum_le_sum hU_le).trans ?_
    have hfold : ∑ U ∈ T.powerset, ENNReal.ofReal pD ^ U.card * ENNReal.ofReal pM ^ (T \ U).card
        = (ENNReal.ofReal pD + ENNReal.ofReal pM) ^ T.card := by
      have h := Finset.prod_add (fun _ : ℕ => ENNReal.ofReal pD)
        (fun _ => ENNReal.ofReal pM) T
      rw [Finset.prod_const] at h
      rw [h]; refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.prod_const, Finset.prod_const]
    rw [hfold, hTcard, ← ENNReal.ofReal_add hpD hpM]
  calc ∑ T ∈ S.powersetCard k,
        dynMeasure (⋃ U ∈ T.powerset, (⋂ pkt ∈ U, D pkt) ∩ (⋂ pkt ∈ T \ U, M pkt))
      ≤ ∑ _T ∈ S.powersetCard k, ENNReal.ofReal (pD + pM) ^ k := Finset.sum_le_sum hT_le
    _ = ((S.powersetCard k).card : ℝ≥0∞) * ENNReal.ofReal (pD + pM) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (S.card.choose k : ℝ≥0∞) * ENNReal.ofReal (pD + pM) ^ k := by
        rw [Finset.card_powersetCard]

/-- **Multi-packet `k`-of-`n` independent drop + MAC-exhaustion bound under `condMeasure`
(covers `(6, 4)` MDS-FEC failure at `k = 3, S.card = 6` when `sb ≤ 0 ∧ chb ≤ 0`):**
for any finite set `S` of distinct packet indices with release times `relOf pkt ∈ [t₀, t₀ + W]`:
`P(≥ k packets lost in S | θ_s) ≤ lamSw * W + choose(S.card, k) * 2^k * (drop_k + mac_k)`. -/
theorem condMeasure_pkt_loss_k_of_n_le [DecidableEq H] (i j : H) (θ_s : StaticHyperSpace H R)
    (t₀ W : Time) (hW : 0 ≤ W) (S : Finset ℕ) (k : ℕ)
    (relOf ctOf : ℕ → Time) (ht : ∀ pkt ∈ S, t₀ ≤ relOf pkt ∧ relOf pkt ≤ t₀ + W)
    {wn_hi : ℝ} (hwn : staticXiPairNet θ_s i j ≤ wn_hi) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        k ≤ (S.filter fun pkt =>
          q.2 (.pktDropU i j pkt)
            < PathSample.dropProbAt (extractHyper (assembleRaw θ_s q).1) i j (relOf pkt)
          ∨ q.2 (.pktMacU i j pkt)
            < PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) i j
                (relOf pkt) (ctOf pkt) 0 0 ^ 5).card}
      ≤ ENNReal.ofReal (staticLinkSwRate θ_s i j * W
          + (S.card.choose k : ℝ) * (2 : ℝ) ^ k
            * (Real.exp ((k : ℝ) * (-23 / 2 + 3 * wn_hi) + 8 * (k : ℝ) ^ 2 / 25)
              + (3 / 5 : ℝ) ^ (5 * k)
                * Real.exp ((k : ℝ) * (-71 / 6 + 10 * wn_hi) + 25 * (k : ℝ) ^ 2 / 8))) := by
  let lamSw := staticLinkSwRate θ_s i j
  have hlam_pos : 0 < lamSw := PathSample.logNorm_pos _ _ _
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
  let cd : ℝ := Real.exp (-23 / 2 + 3 * wn_hi)
  let cm : ℝ := (3 / 5 : ℝ) ^ 5 * Real.exp (-71 / 6 + 10 * wn_hi)
  have hcd : 0 < cd := Real.exp_pos _
  have hcm : 0 < cm := by dsimp only [cm]; positivity
  let pD : DynHyperSpace H R → ℝ := fun θ_d =>
    cd * Real.exp ((4 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 26 (mOf θ_d), rfl⟩)
  let pM : DynHyperSpace H R → ℝ := fun θ_d =>
    cm * Real.exp ((5 / 2 : ℝ) * θ_d ⟨.linkRegimeParam i j 28 (mOf θ_d), rfl⟩)
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)}
  let B : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | k ≤ (S.filter fun pkt =>
      q.2 (.pktDropU i j pkt) < pD q.1 ∨ q.2 (.pktMacU i j pkt) < pM q.1).card}
  have hB_meas : MeasurableSet B := by
    have heq : B = ⋃ m : ℤ, ({q : DynHyperSpace H R × DynSpace H R | mOf q.1 = m}
        ∩ ⋃ T ∈ S.powersetCard k, ⋂ pkt ∈ T,
            ({q | q.2 (.pktDropU i j pkt)
                < cd * Real.exp ((4 / 5 : ℝ) * q.1 ⟨.linkRegimeParam i j 26 m, rfl⟩)}
              ∪ {q | q.2 (.pktMacU i j pkt)
                < cm * Real.exp ((5 / 2 : ℝ) * q.1 ⟨.linkRegimeParam i j 28 m, rfl⟩)})) := by
      ext q; simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union,
        Set.mem_iInter]
      constructor
      · intro hK
        refine ⟨mOf q.1, rfl, ?_⟩
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hK
        refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩,
          fun pkt hpkt => (Finset.mem_filter.mp (hTsub hpkt)).2⟩
      · rintro ⟨m, hm, T, hT, hall⟩
        rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        rw [← hTcard]
        refine Finset.card_le_card fun pkt hpkt => Finset.mem_filter.mpr ⟨hTsub hpkt, ?_⟩
        have h := hall pkt hpkt
        dsimp only [pD, pM]; rw [hm]; exact h
    rw [heq]
    refine MeasurableSet.iUnion fun m =>
      ((measurableSet_singleton m).preimage (hm_mOf.comp measurable_fst)).inter ?_
    refine Finset.measurableSet_biUnion _ fun T _ => Finset.measurableSet_biInter _ fun pkt _ => ?_
    refine MeasurableSet.union ?_ ?_
    · exact measurableSet_lt ((mp_dyn_coord (.pktDropU i j pkt)).measurable.comp measurable_snd)
        ((Real.continuous_exp.measurable.comp (measurable_const.mul
          ((mp_dynHyper_coord ⟨.linkRegimeParam i j 26 m, rfl⟩).measurable.comp
            measurable_fst))).const_mul cd)
    · exact measurableSet_lt ((mp_dyn_coord (.pktMacU i j pkt)).measurable.comp measurable_snd)
        ((Real.continuous_exp.measurable.comp (measurable_const.mul
          ((mp_dynHyper_coord ⟨.linkRegimeParam i j 28 m, rfl⟩).measurable.comp
            measurable_fst))).const_mul cm)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        k ≤ (S.filter fun pkt =>
          q.2 (.pktDropU i j pkt)
            < PathSample.dropProbAt (extractHyper (assembleRaw θ_s q).1) i j (relOf pkt)
          ∨ q.2 (.pktMacU i j pkt)
            < PathSample.macFailProb (extractHyper (assembleRaw θ_s q).1) i j
                (relOf pkt) (ctOf pkt) 0 0 ^ 5).card}
      ⊆ (E_sw ×ˢ Set.univ) ∪ B := by
    intro q hK
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl ⟨hsw, Set.mem_univ _⟩
    · right
      have hsw_eq : pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * (t₀ + W))
          = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) := by
        have hle := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
          (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
        simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw
        linarith
      have hreg_eq : ∀ pkt ∈ S,
          PathSample.linkRegime (sliceHyper θ_s q.1) i j (relOf pkt) = mOf q.1 := fun pkt hpkt => by
        have hlo := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
          (mul_le_mul_of_nonneg_left (ht pkt hpkt).1 hlam_pos.le)
        have hhi := pausedPath_monotone (q.1 ⟨.swLinkCells i j, rfl⟩)
          (mul_le_mul_of_nonneg_left (ht pkt hpkt).2 hlam_pos.le)
        change ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * relOf pkt)⌋
          = ⌊pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀)⌋
        rw [show pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * relOf pkt)
            = pausedPath (q.1 ⟨.swLinkCells i j, rfl⟩) (lamSw * t₀) by linarith]
      refine le_trans hK (Finset.card_le_card fun pkt hpkt => ?_)
      rcases Finset.mem_filter.mp hpkt with ⟨hpS, hlor⟩
      refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
      rw [sliceHyper_eq θ_s q] at hlor
      rcases hlor with hd | hm
      · left
        refine lt_of_lt_of_le hd ?_
        unfold PathSample.dropProbAt
        refine (sigmoid_le_exp _).trans ?_
        dsimp only [pD, cd]; rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hst := sigmoid_mul_tanh_le_one
          ((1 / 2) * sliceHyper θ_s q.1 (.linkRegimeParam i j 27 (mOf q.1)))
          (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 (relOf pkt))
        rw [hreg_eq pkt hpS]
        change -25 / 2 + 3 * staticXiPairNet θ_s i j
          + (4 / 5) * q.1 ⟨.linkRegimeParam i j 26 (mOf q.1), rfl⟩
          + sigmoid ((1 / 2) * sliceHyper θ_s q.1 (.linkRegimeParam i j 27 (mOf q.1)))
            * Real.tanh (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 (relOf pkt)) ≤ _
        linarith
      · right
        refine lt_of_lt_of_le hm ?_
        have hmf : PathSample.macFailProb (sliceHyper θ_s q.1) i j (relOf pkt) (ctOf pkt) 0 0
            ≤ (3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * wn_hi
                + (1 / 2 : ℝ) * q.1 ⟨.linkRegimeParam i j 28 (mOf q.1), rfl⟩) := by
          unfold PathSample.macFailProb
          simp only [lt_self_iff_false, ↓reduceIte, add_zero]
          refine mul_le_mul_of_nonneg_left ((sigmoid_le_exp _).trans (Real.exp_le_exp.mpr ?_))
            (by norm_num)
          have ht1 : Real.tanh (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 (relOf pkt)) ≤ 1 :=
            (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
          have ht2 : Real.tanh (PathSample.chGP (sliceHyper θ_s q.1) (ctOf pkt)) ≤ 1 :=
            (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
          rw [hreg_eq pkt hpS]
          change (-16 / 5 + 2 * staticXiPairNet θ_s i j
              + (1 / 2) * q.1 ⟨.linkRegimeParam i j 28 (mOf q.1), rfl⟩)
            + (1 / 2) * Real.tanh (PathSample.linkGP (sliceHyper θ_s q.1) i j 6 (relOf pkt))
            + (1 / 3) * Real.tanh (PathSample.chGP (sliceHyper θ_s q.1) (ctOf pkt)) ≤ _
          linarith
        have hmf_nn : 0 ≤ PathSample.macFailProb (sliceHyper θ_s q.1) i j
            (relOf pkt) (ctOf pkt) 0 0 := mul_nonneg (by norm_num) (sigmoid_pos _).le
        calc PathSample.macFailProb (sliceHyper θ_s q.1) i j (relOf pkt) (ctOf pkt) 0 0 ^ 5
            ≤ ((3 / 5 : ℝ) * Real.exp (-71 / 30 + 2 * wn_hi
                + (1 / 2 : ℝ) * q.1 ⟨.linkRegimeParam i j 28 (mOf q.1), rfl⟩)) ^ 5 :=
              pow_le_pow_left₀ hmf_nn hmf 5
          _ = pM q.1 := by
              dsimp only [pM, cm]; rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
              congr 2; push_cast; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hP_sw : condMeasure (E_sw ×ˢ Set.univ) ≤ ENNReal.ofReal (lamSw * W) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    have hmp_sw : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swLinkCells i j, rfl⟩)
        dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
      simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swLinkCells i j, rfl⟩
    exact dynHyperMeasure_switch_pos_le hmp_sw hlam_pos.le hW
  have hP_B : condMeasure B
      ≤ ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k
          * (Real.exp ((k : ℝ) * (-23 / 2 + 3 * wn_hi) + 8 * (k : ℝ) ^ 2 / 25)
            + (3 / 5 : ℝ) ^ (5 * k)
              * Real.exp ((k : ℝ) * (-71 / 6 + 10 * wn_hi) + 25 * (k : ℝ) ^ 2 / 8))) := by
    have hprod : condMeasure B
        = ∫⁻ θ_d : DynHyperSpace H R, dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ B}
            ∂dynHyperMeasure := by
      unfold condMeasure; rw [Measure.prod_apply hB_meas]; rfl
    rw [hprod]
    have hfiber : ∀ θ_d : DynHyperSpace H R,
        dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ B}
          ≤ ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k * pD θ_d ^ k)
            + ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k * pM θ_d ^ k) := fun θ_d => by
      have hD0 : 0 ≤ pD θ_d := by dsimp only [pD]; positivity
      have hM0 : 0 ≤ pM θ_d := by dsimp only [pM]; positivity
      have hkn : dynMeasure {ω : DynSpace H R | (θ_d, ω) ∈ B}
          ≤ (S.card.choose k : ℝ≥0∞) * ENNReal.ofReal (pD θ_d + pM θ_d) ^ k :=
        dynMeasure_pkt_loss_k_of_n_fiber i j S k hD0 hM0
      refine hkn.trans ?_
      have hpow_le : (pD θ_d + pM θ_d) ^ k
          ≤ (2 : ℝ) ^ k * pD θ_d ^ k + (2 : ℝ) ^ k * pM θ_d ^ k := by
        rcases le_total (pD θ_d) (pM θ_d) with hle | hle
        · have h1 : (pD θ_d + pM θ_d) ^ k ≤ (2 * pM θ_d) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith) k
          rw [mul_pow] at h1
          linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) (pow_nonneg hD0 k)]
        · have h1 : (pD θ_d + pM θ_d) ^ k ≤ (2 * pD θ_d) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith) k
          rw [mul_pow] at h1
          linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) (pow_nonneg hM0 k)]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (add_nonneg hD0 hM0),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [Nat.cast_nonneg (α := ℝ) (S.card.choose k)]
    refine (lintegral_mono hfiber).trans ?_
    have hm_D : Measurable fun θ_d : DynHyperSpace H R =>
        ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k * pD θ_d ^ k) := by
      have heq : (fun θ_d : DynHyperSpace H R =>
            ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k * pD θ_d ^ k))
          = fun θ_d => ⨆ m : ℤ, ({θ_d' | mOf θ_d' = m}).indicator
              (fun θ_d' => ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k
                * (cd * Real.exp ((4 / 5 : ℝ) * θ_d' ⟨.linkRegimeParam i j 26 m, rfl⟩)) ^ k))
              θ_d := by
        funext θ_d; refine le_antisymm ?_ (iSup_le fun m => ?_)
        · refine le_trans ?_ (le_iSup _ (mOf θ_d)); rw [Set.indicator_of_mem rfl]
        · by_cases hm : mOf θ_d = m
          · subst hm; rw [Set.indicator_of_mem rfl]
          · rw [Set.indicator_of_notMem (by simp [hm])]; exact zero_le
      rw [heq]
      exact Measurable.iSup fun m =>
        ((((Real.continuous_exp.measurable.comp (measurable_const.mul
          (mp_dynHyper_coord ⟨.linkRegimeParam i j 26 m, rfl⟩).measurable)).const_mul _).pow_const
            k).const_mul _).ennreal_ofReal.indicator ((measurableSet_singleton m).preimage hm_mOf)
    rw [lintegral_add_left hm_D]
    have hI_D : ∫⁻ θ_d, ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k * pD θ_d ^ k)
          ∂dynHyperMeasure
        ≤ ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k
            * Real.exp ((k : ℝ) * (-23 / 2 + 3 * wn_hi) + 8 * (k : ℝ) ^ 2 / 25)) := by
      have hrew : ∀ θ_d, (S.card.choose k : ℝ) * (2 : ℝ) ^ k * pD θ_d ^ k
          = ((S.card.choose k : ℝ) * (2 : ℝ) ^ k * cd ^ k)
            * Real.exp (((4 / 5 : ℝ) * (k : ℝ))
              * θ_d ⟨.linkRegimeParam i j 26 (mOf θ_d), rfl⟩) := fun θ_d => by
        dsimp only [pD]; rw [mul_pow, ← mul_assoc]; congr 1
        rw [← Real.exp_natCast_mul]; congr 1; ring
      simp_rw [hrew]
      refine (dynHyperMeasure_link_exp_at_regime_le i j θ_s t₀ 26 (by positivity)).trans ?_
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      dsimp only [cd]; rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hI_M : ∫⁻ θ_d, ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k * pM θ_d ^ k)
          ∂dynHyperMeasure
        ≤ ENNReal.ofReal ((S.card.choose k : ℝ) * (2 : ℝ) ^ k * (3 / 5 : ℝ) ^ (5 * k)
            * Real.exp ((k : ℝ) * (-71 / 6 + 10 * wn_hi) + 25 * (k : ℝ) ^ 2 / 8)) := by
      have hrew : ∀ θ_d, (S.card.choose k : ℝ) * (2 : ℝ) ^ k * pM θ_d ^ k
          = ((S.card.choose k : ℝ) * (2 : ℝ) ^ k * cm ^ k)
            * Real.exp (((5 / 2 : ℝ) * (k : ℝ))
              * θ_d ⟨.linkRegimeParam i j 28 (mOf θ_d), rfl⟩) := fun θ_d => by
        dsimp only [pM]; rw [mul_pow, ← mul_assoc]; congr 1
        rw [← Real.exp_natCast_mul]; congr 1; ring
      simp_rw [hrew]
      refine (dynHyperMeasure_link_exp_at_regime_le i j θ_s t₀ 28 (by positivity)).trans ?_
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      dsimp only [cm]
      rw [mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
      calc (S.card.choose k : ℝ) * (2 : ℝ) ^ k
            * ((3 / 5 : ℝ) ^ (5 * k) * Real.exp ((k : ℝ) * (-71 / 6 + 10 * wn_hi)))
            * Real.exp (((5 / 2 : ℝ) * (k : ℝ)) ^ 2 / 2)
          = (S.card.choose k : ℝ) * (2 : ℝ) ^ k * (3 / 5 : ℝ) ^ (5 * k)
            * (Real.exp ((k : ℝ) * (-71 / 6 + 10 * wn_hi))
              * Real.exp (((5 / 2 : ℝ) * (k : ℝ)) ^ 2 / 2)) := by ring
        _ = (S.card.choose k : ℝ) * (2 : ℝ) ^ k * (3 / 5 : ℝ) ^ (5 * k)
            * Real.exp ((k : ℝ) * (-71 / 6 + 10 * wn_hi) + 25 * (k : ℝ) ^ 2 / 8) := by
            rw [← Real.exp_add]; congr 2; ring
    refine (add_le_add hI_D hI_M).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring
  refine (add_le_add hP_sw hP_B).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hlam_pos.le hW) (by positivity)]

/-- **Per-packet jitter tail under `condMeasure`:**
for any static `θ_s` with `staticXiPairNet θ_s i j ≤ wn_hi`, `z₀ ≥ 0`, `a ≥ 0`:
`P(a < pktJitter ...) ≤ exp(-(z₀² / 2)) + exp(-(a / ((24/100000) * exp((8/5)*wn_hi + (7/20)*z₀))))`.
-/
theorem condMeasure_pktJitter_gt_le [DecidableEq H] (i j : H) (θ_s : StaticHyperSpace H R)
    (t : Time) (pkt : ℕ) {wn_hi z₀ a : ℝ} (hwn : staticXiPairNet θ_s i j ≤ wn_hi)
    (hz0 : 0 ≤ z₀) (ha : 0 ≤ a) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.pktJitter (extractHyper (assembleRaw θ_s q).1)
              (extractDyn q.2) i j t pkt}
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))
          + Real.exp (-(a / ((24 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi
              + (7 / 20 : ℝ) * z₀))))) := by
  let S_hi : ℝ := (24 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)
  have hS_pos : 0 < S_hi := by dsimp only [S_hi]; positivity
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (staticLinkSwRate θ_s i j) t
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.pktJitter (extractHyper (assembleRaw θ_s q).1)
              (extractDyn q.2) i j t pkt}
      ⊆ ({θ_d : DynHyperSpace H R | z₀ < θ_d ⟨.linkRegimeParam i j 22 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
        ∪ (Set.univ ×ˢ {ω : DynSpace H R | a / S_hi < ω (.pktJitExp i j pkt)}) := by
    intro q hgt
    by_cases hz : z₀ < q.1 ⟨.linkRegimeParam i j 22 (mOf q.1), rfl⟩
    · exact Or.inl ⟨hz, Set.mem_univ _⟩
    · push Not at hz
      right; refine ⟨Set.mem_univ _, ?_⟩
      refine max_gt_of_scale_lt ha hS_pos (lt_of_lt_of_le hgt ?_)
      rw [sliceHyper_eq θ_s q]; unfold PathSample.pktJitter
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hvol : Real.exp (sigmoid (-1 / 2 + (1 / 2) * sliceHyper θ_s q.1
            (.linkRegimeParam i j 23 (PathSample.linkRegime (sliceHyper θ_s q.1) i j t)))
          * Real.tanh (PathSample.linkGP (sliceHyper θ_s q.1) i j 5 t)) ≤ 3 :=
        (Real.exp_le_exp.mpr (sigmoid_mul_tanh_le_one _ _)).trans
          (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      have hsc : PathSample.logNorm (Real.log (8 / 100000)
            + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
            (sliceHyper θ_s q.1 (.linkRegimeParam i j 22
              (PathSample.linkRegime (sliceHyper θ_s q.1) i j t)))
          ≤ (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀) := by
        unfold PathSample.logNorm
        rw [exp_log_mul_eq (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        change Real.log (8 / 100000) + (8 / 5) * staticXiPairNet θ_s i j
          + (7 / 20) * q.1 ⟨.linkRegimeParam i j 22 (mOf q.1), rfl⟩ ≤ _
        linarith
      calc _ ≤ ((8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)) * 3 :=
            mul_le_mul hsc hvol (Real.exp_pos _).le (by positivity)
        _ = S_hi := by dsimp only [S_hi]; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  unfold condMeasure
  rw [Measure.prod_prod, measure_univ, mul_one, Measure.prod_prod, measure_univ, one_mul]
  let P22 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j 22 m, rfl⟩
  classical
  have hP1 : dynHyperMeasure {θ_d : DynHyperSpace H R |
        z₀ < θ_d ⟨.linkRegimeParam i j 22 (mOf θ_d), rfl⟩}
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) :=
    dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P22
      (fun u v u' => congrArg pausedPath (by
        have hnot : ¬ P22 ⟨.swLinkCells i j, rfl⟩ := fun ⟨_, h'⟩ =>
          absurd (congrArg Subtype.val h') (by simp)
        exact splitDynHyper_not hnot u u' v))
      (fun m u v v' => splitDynHyper_yes ⟨m, rfl⟩ u v v')
      (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j 22 m, rfl⟩) hz0
  have hP2 : dynMeasure {ω : DynSpace H R | a / S_hi < ω (.pktJitExp i j pkt)}
      ≤ ENNReal.ofReal (Real.exp (-(a / S_hi))) := by
    have hmp := mp_dyn_coord (H := H) (R := R) (.pktJitExp i j pkt)
    change dynMeasure ((fun ω : DynSpace H R => ω (.pktJitExp i j pkt)) ⁻¹' Set.Ioi (a / S_hi)) ≤ _
    rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    exact (unitExp_Ioi_eq (div_nonneg ha hS_pos.le)).le
  refine (add_le_add hP1 hP2).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

/-- **Per-packet MAC retry delay tail under `condMeasure`:**
for any static `θ_s` with `staticXiPairNet θ_s i j ≤ wn_hi`, `z₀ ≥ 0`, `a ≥ 0`:
`P(a < macRetryDelay ...) ≤ exp(-(z₀²/2)) + exp(-(a / ((4/1000) * exp((11/10)*wn_hi + 7*z₀/20))))`.
-/
theorem condMeasure_macRetryDelay_gt_le [DecidableEq H] (i j : H) (θ_s : StaticHyperSpace H R)
    (rel ct sb chb : Time) (pkt : ℕ) {wn_hi z₀ a : ℝ} (hwn : staticXiPairNet θ_s i j ≤ wn_hi)
    (hz0 : 0 ≤ z₀) (ha : 0 ≤ a) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.macRetryDelay (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
              i j rel ct sb chb pkt}
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))
          + Real.exp (-(a / ((4 / 1000 : ℝ) * Real.exp ((11 / 10 : ℝ) * wn_hi
              + (7 / 20 : ℝ) * z₀))))) := by
  let S_hi : ℝ := (4 / 1000 : ℝ) * Real.exp ((11 / 10 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)
  have hS_pos : 0 < S_hi := by dsimp only [S_hi]; positivity
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (staticLinkSwRate θ_s i j) rel
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.macRetryDelay (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
              i j rel ct sb chb pkt}
      ⊆ ({θ_d : DynHyperSpace H R | z₀ < θ_d ⟨.linkRegimeParam i j 29 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
        ∪ (Set.univ ×ˢ {ω : DynSpace H R | a / S_hi < ω (.pktMacExp i j pkt)}) := by
    intro q hgt
    by_cases hz : z₀ < q.1 ⟨.linkRegimeParam i j 29 (mOf q.1), rfl⟩
    · exact Or.inl ⟨hz, Set.mem_univ _⟩
    · push Not at hz
      right; refine ⟨Set.mem_univ _, ?_⟩
      refine max_gt_of_scale_lt ha hS_pos (lt_of_lt_of_le hgt ?_)
      rw [sliceHyper_eq θ_s q]; unfold PathSample.macRetryDelay
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hbo : macRetryBackoff
            (PathSample.macFailProb (sliceHyper θ_s q.1) i j rel ct sb chb)
            (q.2 (.pktMacU i j pkt)) ≤ 8 :=
        macRetryBackoff_le _ _
      have hsl : PathSample.macRetrySlot (sliceHyper θ_s q.1) i j rel
          ≤ (5 / 10000 : ℝ) * Real.exp ((11 / 10 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀) := by
        unfold PathSample.macRetrySlot PathSample.logNorm
        rw [exp_log_mul_eq (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        change Real.log (5 / 10000) + (11 / 10) * staticXiPairNet θ_s i j
          + (7 / 20) * q.1 ⟨.linkRegimeParam i j 29 (mOf q.1), rfl⟩ ≤ _
        linarith
      calc _ ≤ 8 * ((5 / 10000 : ℝ) * Real.exp ((11 / 10 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)) :=
            mul_le_mul hbo hsl (PathSample.logNorm_pos _ _ _).le (by norm_num)
        _ = S_hi := by dsimp only [S_hi]; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  unfold condMeasure
  rw [Measure.prod_prod, measure_univ, mul_one, Measure.prod_prod, measure_univ, one_mul]
  let P29 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j 29 m, rfl⟩
  classical
  have hP1 : dynHyperMeasure {θ_d : DynHyperSpace H R |
        z₀ < θ_d ⟨.linkRegimeParam i j 29 (mOf θ_d), rfl⟩}
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) :=
    dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P29
      (fun u v u' => congrArg pausedPath (by
        have hnot : ¬ P29 ⟨.swLinkCells i j, rfl⟩ := fun ⟨_, h'⟩ =>
          absurd (congrArg Subtype.val h') (by simp)
        exact splitDynHyper_not hnot u u' v))
      (fun m u v v' => splitDynHyper_yes ⟨m, rfl⟩ u v v')
      (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j 29 m, rfl⟩) hz0
  have hP2 : dynMeasure {ω : DynSpace H R | a / S_hi < ω (.pktMacExp i j pkt)}
      ≤ ENNReal.ofReal (Real.exp (-(a / S_hi))) := by
    have hmp := mp_dyn_coord (H := H) (R := R) (.pktMacExp i j pkt)
    change dynMeasure ((fun ω : DynSpace H R => ω (.pktMacExp i j pkt)) ⁻¹' Set.Ioi (a / S_hi)) ≤ _
    rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    exact (unitExp_Ioi_eq (div_nonneg ha hS_pos.le)).le
  refine (add_le_add hP1 hP2).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

/-- Generic `condMeasure` tail for a `unitExp` coordinate indexed by
`⌊pausedPath (valCnt (ω cCnt)) (clk θ_d)⌋`. -/
private theorem condMeasure_randomIdx_unitExp_gt_le
    {clk : DynHyperSpace H R → Time} (hclk : Measurable clk)
    (cCnt : DynCoord H R) (valCnt : cCnt.Val → Cells) (hCnt_m : Measurable valCnt)
    (cExp : ℤ → DynCoord H R) (valExp : ∀ k, (cExp k).Val → ℝ)
    (hExp_m : ∀ k, Measurable (valExp k))
    (hExp_law : ∀ k, Measure.map (valExp k) (dynCoordLaw (cExp k)) = unitExp)
    (hdisj : ∀ k, cCnt ≠ cExp k)
    {u : ℝ} (hu : 0 ≤ u) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        u < valExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1)⌋
              (q.2 (cExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1)⌋))}
      ≤ ENNReal.ofReal (Real.exp (-u)) := by
  have hm_cnt : Measurable fun ω : DynSpace H R => valCnt (ω cCnt) :=
    hCnt_m.comp (mp_dyn_coord cCnt).measurable
  have hm_idx : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1)⌋ :=
    Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      ((hm_cnt.comp measurable_snd).prodMk (hclk.comp measurable_fst)))
  let E : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | u < valExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1)⌋
              (q.2 (cExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1)⌋))}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ k : ℤ,
        ({q : DynHyperSpace H R × DynSpace H R |
            ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1)⌋ = k}
          ∩ {q | u < valExp k (q.2 (cExp k))}) := by ext q; simp [E]
    rw [heq]
    refine MeasurableSet.iUnion fun k =>
      ((measurableSet_singleton k).preimage hm_idx).inter ?_
    exact measurableSet_lt measurable_const
      (((hExp_m k).comp (mp_dyn_coord (cExp k)).measurable).comp measurable_snd)
  unfold condMeasure
  rw [Measure.prod_apply hE_meas]
  have hfiber : ∀ θ_d : DynHyperSpace H R,
      dynMeasure (Prod.mk θ_d ⁻¹' E) ≤ ENNReal.ofReal (Real.exp (-u)) := fun θ_d => by
    let P : DynCoord H R → Prop := fun c => ∃ k : ℤ, c = cExp k
    classical
    let idxOf : DynSpace H R → ℤ := fun ω => ⌊pausedPath (valCnt (ω cCnt)) (clk θ_d)⌋
    have hidx_m : Measurable idxOf :=
      Int.measurable_floor.comp ((measurable_pausedPath (clk θ_d)).comp hm_cnt)
    let A : ℤ → Set (DynSpace H R) := fun k => {ω | u < valExp k (ω (cExp k))}
    have hAm : ∀ k, MeasurableSet (A k) := fun k =>
      measurableSet_lt measurable_const ((hExp_m k).comp (mp_dyn_coord (cExp k)).measurable)
    refine dynMeasure_set_at_idx_le hidx_m P hAm
      (fun u1 v u2 => by
        have hnot : ¬ P cCnt := fun ⟨k, hk⟩ => hdisj k hk
        dsimp only [idxOf]; rw [splitDyn_not hnot u1 u2 v])
      (fun k u1 v1 v2 => by
        have hy : P (cExp k) := ⟨k, rfl⟩
        simp only [A, Set.mem_ofPred_eq, splitDyn_yes hy u1 v1 v2])
      (fun k => ?_)
    have hmp := mp_dyn_coord (H := H) (R := R) (cExp k)
    have hmp' : MeasurePreserving (fun ω : DynSpace H R => valExp k (ω (cExp k)))
        dynMeasure unitExp := by
      refine ⟨(hExp_m k).comp hmp.measurable, ?_⟩
      have hcomp : (fun ω : DynSpace H R => valExp k (ω (cExp k)))
          = valExp k ∘ (fun ω : DynSpace H R => ω (cExp k)) := rfl
      rw [hcomp, ← Measure.map_map (hExp_m k) hmp.measurable, hmp.map_eq, hExp_law k]
    change dynMeasure ((fun ω : DynSpace H R => valExp k (ω (cExp k))) ⁻¹' Set.Ioi u) ≤ _
    rw [hmp'.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    exact (unitExp_Ioi_eq hu).le
  calc ∫⁻ θ_d, dynMeasure (Prod.mk θ_d ⁻¹' E) ∂dynHyperMeasure
      ≤ ∫⁻ _θ_d, ENNReal.ofReal (Real.exp (-u)) ∂dynHyperMeasure := lintegral_mono hfiber
    _ = ENNReal.ofReal (Real.exp (-u)) := by rw [lintegral_const, measure_univ, mul_one]

/-- **Shared outgoing TX jitter tail under `condMeasure`:**
for any static `θ_s` with `staticXiNet θ_s h ≤ wn_hi`, `z₀ ≥ 0`, `a ≥ 0`:
`P(a < txJitter ...) ≤ exp(-(z₀² / 2)) + exp(-(a / ((24/100000) * exp((8/5)*wn_hi + (7/20)*z₀))))`.
-/
theorem condMeasure_txJitter_gt_le (h : H) (θ_s : StaticHyperSpace H R) (t : Time)
    {wn_hi z₀ a : ℝ} (hwn : staticXiNet θ_s h ≤ wn_hi) (hz0 : 0 ≤ z₀) (ha : 0 ≤ a) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.txJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h t}
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))
          + Real.exp (-(a / ((24 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi
              + (7 / 20 : ℝ) * z₀))))) := by
  let S_hi : ℝ := (24 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)
  have hS_pos : 0 < S_hi := by dsimp only [S_hi]; positivity
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
  let clk : DynHyperSpace H R → Time := fun θ_d =>
    cumIntensity (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h)
      (PathSample.txJitRate (sliceHyper θ_s θ_d) h) t
  have hclk : Measurable clk :=
    measurable_cumIntensity_all
      (fun u => (measurable_pausedPath u).comp (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
      (fun θ_d u => pausedPath_rightContinuous _ u) measurable_const
      (fun m => by
        change Measurable fun θ_d : DynHyperSpace H R =>
          Real.exp ((Real.log 10 + (1 / 2) * staticXiNet θ_s h)
            + (2 / 5) * θ_d ⟨.hostRegimeParam h 10 m, rfl⟩)
        exact Real.continuous_exp.measurable.comp (measurable_const.add
          (measurable_const.mul (mp_dynHyper_coord ⟨.hostRegimeParam h 10 m, rfl⟩).measurable))) t
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.txJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h t}
      ⊆ ({θ_d : DynHyperSpace H R | z₀ < θ_d ⟨.hostRegimeParam h 11 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
        ∪ {q : DynHyperSpace H R × DynSpace H R |
            a / S_hi < q.2 (.txJitExp h ⌊pausedPath (q.2 (.txJitCount h)) (clk q.1)⌋)} := by
    intro q hgt
    by_cases hz : z₀ < q.1 ⟨.hostRegimeParam h 11 (mOf q.1), rfl⟩
    · exact Or.inl ⟨hz, Set.mem_univ _⟩
    · push Not at hz; right
      refine max_gt_of_scale_lt ha hS_pos (lt_of_lt_of_le hgt ?_)
      rw [sliceHyper_eq θ_s q]; unfold PathSample.txJitter
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hvol : Real.exp (sigmoid (-1 / 2 + (1 / 2) * sliceHyper θ_s q.1
            (.hostRegimeParam h 12 (PathSample.hostRegime (sliceHyper θ_s q.1) h t)))
          * Real.tanh (PathSample.hostGP (sliceHyper θ_s q.1) h 2 t)) ≤ 3 :=
        (Real.exp_le_exp.mpr (sigmoid_mul_tanh_le_one _ _)).trans
          (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      have hsc : PathSample.logNorm (Real.log (8 / 100000)
            + (8 / 5) * PathSample.xiNet (sliceHyper θ_s q.1) h) (7 / 20)
            (sliceHyper θ_s q.1 (.hostRegimeParam h 11
              (PathSample.hostRegime (sliceHyper θ_s q.1) h t)))
          ≤ (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀) := by
        unfold PathSample.logNorm; rw [exp_log_mul_eq (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        change Real.log (8 / 100000) + (8 / 5) * staticXiNet θ_s h
          + (7 / 20) * q.1 ⟨.hostRegimeParam h 11 (mOf q.1), rfl⟩ ≤ _
        linarith
      calc _ ≤ ((8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)) * 3 :=
            mul_le_mul hsc hvol (Real.exp_pos _).le (by positivity)
        _ = S_hi := by dsimp only [S_hi]; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  let P11 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.hostRegimeParam h 11 m, rfl⟩
  classical
  have hP1 : condMeasure ({θ_d : DynHyperSpace H R |
        z₀ < θ_d ⟨.hostRegimeParam h 11 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P11
      (fun u v u' => congrArg pausedPath (by
        have hnot : ¬ P11 ⟨.swHostCells h, rfl⟩ := fun ⟨_, h'⟩ =>
          absurd (congrArg Subtype.val h') (by simp)
        exact splitDynHyper_not hnot u u' v))
      (fun m u v v' => splitDynHyper_yes ⟨m, rfl⟩ u v v')
      (fun m => mp_dynHyper_coord ⟨.hostRegimeParam h 11 m, rfl⟩) hz0
  have hP2 : condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a / S_hi < q.2 (.txJitExp h ⌊pausedPath (q.2 (.txJitCount h)) (clk q.1)⌋)}
      ≤ ENNReal.ofReal (Real.exp (-(a / S_hi))) :=
    condMeasure_randomIdx_unitExp_gt_le hclk (.txJitCount h) id measurable_id
      (fun k => .txJitExp h k) (fun _ => id) (fun _ => measurable_id)
      (fun _ => by simp [dynCoordLaw]) (fun _ h' => by cases h') (div_nonneg ha hS_pos.le)
  refine (add_le_add hP1 hP2).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

/-- **Shared incoming RX jitter tail under `condMeasure`:**
for any static `θ_s` with `staticXiNet θ_s h ≤ wn_hi`, `z₀ ≥ 0`, `a ≥ 0`:
`P(a < rxJitter ...) ≤ exp(-(z₀² / 2)) + exp(-(a / ((24/100000) * exp((8/5)*wn_hi + (7/20)*z₀))))`.
-/
theorem condMeasure_rxJitter_gt_le (h : H) (θ_s : StaticHyperSpace H R) (t : Time)
    {wn_hi z₀ a : ℝ} (hwn : staticXiNet θ_s h ≤ wn_hi) (hz0 : 0 ≤ z₀) (ha : 0 ≤ a) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.rxJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h t}
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))
          + Real.exp (-(a / ((24 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi
              + (7 / 20 : ℝ) * z₀))))) := by
  let S_hi : ℝ := (24 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)
  have hS_pos : 0 < S_hi := by dsimp only [S_hi]; positivity
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) t
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
  let clk : DynHyperSpace H R → Time := fun θ_d =>
    cumIntensity (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h)
      (PathSample.rxJitRate (sliceHyper θ_s θ_d) h) t
  have hclk : Measurable clk :=
    measurable_cumIntensity_all
      (fun u => (measurable_pausedPath u).comp (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
      (fun θ_d u => pausedPath_rightContinuous _ u) measurable_const
      (fun m => by
        change Measurable fun θ_d : DynHyperSpace H R =>
          Real.exp ((Real.log 10 + (1 / 2) * staticXiNet θ_s h)
            + (2 / 5) * θ_d ⟨.hostRegimeParam h 13 m, rfl⟩)
        exact Real.continuous_exp.measurable.comp (measurable_const.add
          (measurable_const.mul (mp_dynHyper_coord ⟨.hostRegimeParam h 13 m, rfl⟩).measurable))) t
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.rxJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h t}
      ⊆ ({θ_d : DynHyperSpace H R | z₀ < θ_d ⟨.hostRegimeParam h 14 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
        ∪ {q : DynHyperSpace H R × DynSpace H R |
            a / S_hi < q.2 (.rxJitExp h ⌊pausedPath (q.2 (.rxJitCount h)) (clk q.1)⌋)} := by
    intro q hgt
    by_cases hz : z₀ < q.1 ⟨.hostRegimeParam h 14 (mOf q.1), rfl⟩
    · exact Or.inl ⟨hz, Set.mem_univ _⟩
    · push Not at hz; right
      refine max_gt_of_scale_lt ha hS_pos (lt_of_lt_of_le hgt ?_)
      rw [sliceHyper_eq θ_s q]; unfold PathSample.rxJitter
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hvol : Real.exp (sigmoid (-1 / 2 + (1 / 2) * sliceHyper θ_s q.1
            (.hostRegimeParam h 15 (PathSample.hostRegime (sliceHyper θ_s q.1) h t)))
          * Real.tanh (PathSample.hostGP (sliceHyper θ_s q.1) h 3 t)) ≤ 3 :=
        (Real.exp_le_exp.mpr (sigmoid_mul_tanh_le_one _ _)).trans
          (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      have hsc : PathSample.logNorm (Real.log (8 / 100000)
            + (8 / 5) * PathSample.xiNet (sliceHyper θ_s q.1) h) (7 / 20)
            (sliceHyper θ_s q.1 (.hostRegimeParam h 14
              (PathSample.hostRegime (sliceHyper θ_s q.1) h t)))
          ≤ (8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀) := by
        unfold PathSample.logNorm; rw [exp_log_mul_eq (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        change Real.log (8 / 100000) + (8 / 5) * staticXiNet θ_s h
          + (7 / 20) * q.1 ⟨.hostRegimeParam h 14 (mOf q.1), rfl⟩ ≤ _
        linarith
      calc _ ≤ ((8 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)) * 3 :=
            mul_le_mul hsc hvol (Real.exp_pos _).le (by positivity)
        _ = S_hi := by dsimp only [S_hi]; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  let P14 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.hostRegimeParam h 14 m, rfl⟩
  classical
  have hP1 : condMeasure ({θ_d : DynHyperSpace H R |
        z₀ < θ_d ⟨.hostRegimeParam h 14 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P14
      (fun u v u' => congrArg pausedPath (by
        have hnot : ¬ P14 ⟨.swHostCells h, rfl⟩ := fun ⟨_, h'⟩ =>
          absurd (congrArg Subtype.val h') (by simp)
        exact splitDynHyper_not hnot u u' v))
      (fun m u v v' => splitDynHyper_yes ⟨m, rfl⟩ u v v')
      (fun m => mp_dynHyper_coord ⟨.hostRegimeParam h 14 m, rfl⟩) hz0
  have hP2 : condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a / S_hi < q.2 (.rxJitExp h ⌊pausedPath (q.2 (.rxJitCount h)) (clk q.1)⌋)}
      ≤ ENNReal.ofReal (Real.exp (-(a / S_hi))) :=
    condMeasure_randomIdx_unitExp_gt_le hclk (.rxJitCount h) id measurable_id
      (fun k => .rxJitExp h k) (fun _ => id) (fun _ => measurable_id)
      (fun _ => by simp [dynCoordLaw]) (fun _ h' => by cases h') (div_nonneg ha hS_pos.le)
  refine (add_le_add hP1 hP2).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

/-- **Own-link redrawn jitter tail under `condMeasure`:**
for any static `θ_s` with `staticXiPairNet θ_s i j ≤ wn_hi`, `z₀ ≥ 0`, `a ≥ 0`:
`P(a < ownJitter ...) ≤ exp(-(z₀² / 2)) + exp(-(a / ((3 / 10000) * exp((8/5)*wn_hi + (7/20)*z₀))))`.
-/
theorem condMeasure_ownJitter_gt_le [DecidableEq H] (i j : H) (θ_s : StaticHyperSpace H R)
    (t : Time) {wn_hi z₀ a : ℝ} (hwn : staticXiPairNet θ_s i j ≤ wn_hi)
    (hz0 : 0 ≤ z₀) (ha : 0 ≤ a) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.ownJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j t}
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))
          + Real.exp (-(a / ((3 / 10000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi
              + (7 / 20 : ℝ) * z₀))))) := by
  let S_hi : ℝ := (3 / 10000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)
  have hS_pos : 0 < S_hi := by dsimp only [S_hi]; positivity
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (staticLinkSwRate θ_s i j) t
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
  let clk : DynHyperSpace H R → Time := fun θ_d =>
    cumIntensity (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (staticLinkSwRate θ_s i j)
      (PathSample.ownJitRate (sliceHyper θ_s θ_d) i j) t
  have hclk : Measurable clk :=
    measurable_cumIntensity_all
      (fun u => (measurable_pausedPath u).comp
        (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
      (fun θ_d u => pausedPath_rightContinuous _ u) measurable_const
      (fun m => by
        change Measurable fun θ_d : DynHyperSpace H R =>
          Real.exp ((Real.log 15 + (1 / 2) * staticXiPairNet θ_s i j)
            + (2 / 5) * θ_d ⟨.linkRegimeParam i j 19 m, rfl⟩)
        exact Real.continuous_exp.measurable.comp (measurable_const.add
          (measurable_const.mul
            (mp_dynHyper_coord ⟨.linkRegimeParam i j 19 m, rfl⟩).measurable))) t
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.ownJitter (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j t}
      ⊆ ({θ_d : DynHyperSpace H R | z₀ < θ_d ⟨.linkRegimeParam i j 20 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
        ∪ {q : DynHyperSpace H R × DynSpace H R |
            a / S_hi < q.2 (.ownJitExp i j ⌊pausedPath (q.2 (.ownJitCount i j)) (clk q.1)⌋)} := by
    intro q hgt
    by_cases hz : z₀ < q.1 ⟨.linkRegimeParam i j 20 (mOf q.1), rfl⟩
    · exact Or.inl ⟨hz, Set.mem_univ _⟩
    · push Not at hz; right
      refine max_gt_of_scale_lt ha hS_pos (lt_of_lt_of_le hgt ?_)
      rw [sliceHyper_eq θ_s q]; unfold PathSample.ownJitter
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hvol : Real.exp (sigmoid (-1 / 2 + (1 / 2) * sliceHyper θ_s q.1
            (.linkRegimeParam i j 21 (PathSample.linkRegime (sliceHyper θ_s q.1) i j t)))
          * Real.tanh (PathSample.linkGP (sliceHyper θ_s q.1) i j 4 t)) ≤ 3 :=
        (Real.exp_le_exp.mpr (sigmoid_mul_tanh_le_one _ _)).trans
          (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      have hsc : PathSample.logNorm (Real.log (1 / 10000)
            + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
            (sliceHyper θ_s q.1 (.linkRegimeParam i j 20
              (PathSample.linkRegime (sliceHyper θ_s q.1) i j t)))
          ≤ (1 / 10000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀) := by
        unfold PathSample.logNorm; rw [exp_log_mul_eq (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        change Real.log (1 / 10000) + (8 / 5) * staticXiPairNet θ_s i j
          + (7 / 20) * q.1 ⟨.linkRegimeParam i j 20 (mOf q.1), rfl⟩ ≤ _
        linarith
      calc _ ≤ ((1 / 10000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)) * 3 :=
            mul_le_mul hsc hvol (Real.exp_pos _).le (by positivity)
        _ = S_hi := by dsimp only [S_hi]; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  let P20 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j 20 m, rfl⟩
  classical
  have hP1 : condMeasure ({θ_d : DynHyperSpace H R |
        z₀ < θ_d ⟨.linkRegimeParam i j 20 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
      ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P20
      (fun u v u' => congrArg pausedPath (by
        have hnot : ¬ P20 ⟨.swLinkCells i j, rfl⟩ := fun ⟨_, h'⟩ =>
          absurd (congrArg Subtype.val h') (by simp)
        exact splitDynHyper_not hnot u u' v))
      (fun m u v v' => splitDynHyper_yes ⟨m, rfl⟩ u v v')
      (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j 20 m, rfl⟩) hz0
  have hP2 : condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a / S_hi < q.2 (.ownJitExp i j ⌊pausedPath (q.2 (.ownJitCount i j)) (clk q.1)⌋)}
      ≤ ENNReal.ofReal (Real.exp (-(a / S_hi))) :=
    condMeasure_randomIdx_unitExp_gt_le hclk (.ownJitCount i j) id measurable_id
      (fun k => .ownJitExp i j k) (fun _ => id) (fun _ => measurable_id)
      (fun _ => by simp [dynCoordLaw]) (fun _ h' => by cases h') (div_nonneg ha hS_pos.le)
  refine (add_le_add hP1 hP2).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

/-- **Dynamic base-delay tail under `condMeasure`:**
for any static `θ_s` with `staticXiPairNet θ_s i j ≤ wn_hi`, `staticXiPair θ_s i j ≤ xp_hi`,
`z₀ ≥ 0`, and `a ≥ B_hi` where `B_hi` bounds the smooth `pairAmp + dirAmp` excursion:
`P(a < dynBaseDelay ...) ≤ 3 * exp(-(z₀² / 2)) + exp(-((a - B_hi) / J_hi))`. -/
theorem condMeasure_dynBaseDelay_gt_le [DecidableEq H] (i j : H) (θ_s : StaticHyperSpace H R)
    (rel ct : Time) {wn_hi xp_hi z₀ a : ℝ}
    (hwn : staticXiPairNet θ_s i j ≤ wn_hi) (hxp : staticXiPair θ_s i j ≤ xp_hi)
    (hz0 : 0 ≤ z₀)
    (ha : (4 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)
        + (2 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * (wn_hi + (3 / 10 : ℝ) * xp_hi)
            + (7 / 20 : ℝ) * z₀) ≤ a) :
    let J_hi : ℝ := (4 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * wn_hi + (7 / 20 : ℝ) * z₀)
    let B_hi : ℝ := J_hi
      + (2 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * (wn_hi + (3 / 10 : ℝ) * xp_hi)
          + (7 / 20 : ℝ) * z₀)
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.dynBaseDelay (extractHyper (assembleRaw θ_s q).1)
              (extractDyn q.2) i j rel ct}
      ≤ ENNReal.ofReal (3 * Real.exp (-(z₀ ^ 2 / 2)) + Real.exp (-((a - B_hi) / J_hi))) := by
  intro J_hi B_hi
  have hJ_pos : 0 < J_hi := by dsimp only [J_hi]; positivity
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (staticLinkSwRate θ_s i j) rel
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
  let clk : DynHyperSpace H R → Time := fun θ_d =>
    cumIntensity (pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (staticLinkSwRate θ_s i j)
      (PathSample.routeJumpRate (sliceHyper θ_s θ_d) i j) rel
  have hclk : Measurable clk :=
    measurable_cumIntensity_all
      (fun u => (measurable_pausedPath u).comp
        (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩).measurable)
      (fun θ_d u => pausedPath_rightContinuous _ u) measurable_const
      (fun m => by
        change Measurable fun θ_d : DynHyperSpace H R =>
          Real.exp (Real.log (1 / 120) + (4 / 5) * θ_d ⟨.linkRegimeParam i j 17 m, rfl⟩)
        exact Real.continuous_exp.measurable.comp (measurable_const.add
          (measurable_const.mul
            (mp_dynHyper_coord ⟨.linkRegimeParam i j 17 m, rfl⟩).measurable))) rel
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        a < PathSample.dynBaseDelay (extractHyper (assembleRaw θ_s q).1)
              (extractDyn q.2) i j rel ct}
      ⊆ ({θ_d : DynHyperSpace H R | z₀ < θ_d ⟨.linkRegimeParam i j 15 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
        ∪ (({θ_d : DynHyperSpace H R |
              z₀ < θ_d ⟨.linkRegimeParam i j 16 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
          ∪ (({θ_d : DynHyperSpace H R |
                z₀ < θ_d ⟨.linkRegimeParam i j 18 (mOf θ_d), rfl⟩} ×ˢ Set.univ)
            ∪ {q : DynHyperSpace H R × DynSpace H R |
                (a - B_hi) / J_hi
                  < q.2 (.routeJumpExp i j
                      ⌊pausedPath (q.2 (.routeJumpCount i j)) (clk q.1)⌋)})) := by
    intro q hgt
    by_cases hz15 : z₀ < q.1 ⟨.linkRegimeParam i j 15 (mOf q.1), rfl⟩
    · exact Or.inl ⟨hz15, Set.mem_univ _⟩
    · push Not at hz15; right
      by_cases hz16 : z₀ < q.1 ⟨.linkRegimeParam i j 16 (mOf q.1), rfl⟩
      · exact Or.inl ⟨hz16, Set.mem_univ _⟩
      · push Not at hz16; right
        by_cases hz18 : z₀ < q.1 ⟨.linkRegimeParam i j 18 (mOf q.1), rfl⟩
        · exact Or.inl ⟨hz18, Set.mem_univ _⟩
        · push Not at hz18; right
          have hd_le : PathSample.dynBaseDelay (extractHyper (assembleRaw θ_s q).1)
                (extractDyn q.2) i j rel ct
              ≤ B_hi + J_hi * max 0 (q.2 (.routeJumpExp i j
                  ⌊pausedPath (q.2 (.routeJumpCount i j)) (clk q.1)⌋)) := by
            rw [sliceHyper_eq θ_s q]; unfold PathSample.dynBaseDelay
            have h15 : PathSample.logNorm (Real.log (4 / 100000)
                  + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
                  (sliceHyper θ_s q.1 (.linkRegimeParam i j 15
                    (PathSample.linkRegime (sliceHyper θ_s q.1) i j rel))) ≤ J_hi := by
              unfold PathSample.logNorm; dsimp only [J_hi]
              rw [exp_log_mul_eq (by norm_num)]
              refine Real.exp_le_exp.mpr ?_
              change Real.log (4 / 100000) + (8 / 5) * staticXiPairNet θ_s i j
                + (7 / 20) * q.1 ⟨.linkRegimeParam i j 15 (mOf q.1), rfl⟩ ≤ _
              linarith
            have h16 : PathSample.logNorm (Real.log (2 / 100000)
                  + (8 / 5) * (PathSample.xiPairNet (sliceHyper θ_s q.1) i j
                    + (3 / 10) * PathSample.xiPair (sliceHyper θ_s q.1) i j)) (7 / 20)
                  (sliceHyper θ_s q.1 (.linkRegimeParam i j 16
                    (PathSample.linkRegime (sliceHyper θ_s q.1) i j rel)))
                ≤ (2 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * (wn_hi + (3 / 10 : ℝ) * xp_hi)
                    + (7 / 20 : ℝ) * z₀) := by
              unfold PathSample.logNorm
              rw [exp_log_mul_eq (by norm_num)]
              refine Real.exp_le_exp.mpr ?_
              have hxp_eq : PathSample.xiPair (sliceHyper θ_s q.1) i j = staticXiPair θ_s i j := by
                unfold PathSample.xiPair staticXiPair; split_ifs <;> rfl
              rw [hxp_eq]
              change Real.log (2 / 100000) + (8 / 5) * (staticXiPairNet θ_s i j
                + (3 / 10) * staticXiPair θ_s i j)
                + (7 / 20) * q.1 ⟨.linkRegimeParam i j 16 (mOf q.1), rfl⟩ ≤ _
              linarith
            have h18 : PathSample.logNorm (Real.log (4 / 100000)
                  + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
                  (sliceHyper θ_s q.1 (.linkRegimeParam i j 18
                    (PathSample.linkRegime (sliceHyper θ_s q.1) i j rel))) ≤ J_hi := by
              unfold PathSample.logNorm; dsimp only [J_hi]
              rw [exp_log_mul_eq (by norm_num)]
              refine Real.exp_le_exp.mpr ?_
              change Real.log (4 / 100000) + (8 / 5) * staticXiPairNet θ_s i j
                + (7 / 20) * q.1 ⟨.linkRegimeParam i j 18 (mOf q.1), rfl⟩ ≤ _
              linarith
            have hu1 := (unitMod_lt_one (PathSample.pairGP (sliceHyper θ_s q.1) i j ct)).le
            have hu2 := (unitMod_lt_one (PathSample.linkGP (sliceHyper θ_s q.1) i j 3 rel)).le
            have hnn15 := (PathSample.logNorm_pos (Real.log (4 / 100000)
              + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
              (sliceHyper θ_s q.1 (.linkRegimeParam i j 15
                (PathSample.linkRegime (sliceHyper θ_s q.1) i j rel)))).le
            have hnn16 := (PathSample.logNorm_pos (Real.log (2 / 100000)
              + (8 / 5) * (PathSample.xiPairNet (sliceHyper θ_s q.1) i j
                + (3 / 10) * PathSample.xiPair (sliceHyper θ_s q.1) i j)) (7 / 20)
              (sliceHyper θ_s q.1 (.linkRegimeParam i j 16
                (PathSample.linkRegime (sliceHyper θ_s q.1) i j rel)))).le
            have hterm1 : PathSample.logNorm (Real.log (4 / 100000)
                  + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
                  (sliceHyper θ_s q.1 (.linkRegimeParam i j 15
                    (PathSample.linkRegime (sliceHyper θ_s q.1) i j rel)))
                * unitMod (PathSample.pairGP (sliceHyper θ_s q.1) i j ct) ≤ J_hi := by nlinarith
            have hterm2 : PathSample.logNorm (Real.log (2 / 100000)
                  + (8 / 5) * (PathSample.xiPairNet (sliceHyper θ_s q.1) i j
                    + (3 / 10) * PathSample.xiPair (sliceHyper θ_s q.1) i j)) (7 / 20)
                  (sliceHyper θ_s q.1 (.linkRegimeParam i j 16
                    (PathSample.linkRegime (sliceHyper θ_s q.1) i j rel)))
                * unitMod (PathSample.linkGP (sliceHyper θ_s q.1) i j 3 rel)
                ≤ (2 / 100000 : ℝ) * Real.exp ((8 / 5 : ℝ) * (wn_hi + (3 / 10 : ℝ) * xp_hi)
                    + (7 / 20 : ℝ) * z₀) := by nlinarith
            have hterm3 : PathSample.logNorm (Real.log (4 / 100000)
                  + (8 / 5) * PathSample.xiPairNet (sliceHyper θ_s q.1) i j) (7 / 20)
                  (sliceHyper θ_s q.1 (.linkRegimeParam i j 18
                    (PathSample.linkRegime (sliceHyper θ_s q.1) i j rel)))
                * max 0 (extractDyn q.2 (.routeJumpExp i j
                    ⌊extractDyn q.2 (.routeJumpCount i j)
                      (cumIntensity (sliceHyper θ_s q.1 (.swLinkCells i j))
                        (PathSample.linkSwRate (sliceHyper θ_s q.1) i j)
                        (PathSample.routeJumpRate (sliceHyper θ_s q.1) i j) rel)⌋))
                ≤ J_hi * max 0 (q.2 (.routeJumpExp i j
                    ⌊pausedPath (q.2 (.routeJumpCount i j)) (clk q.1)⌋)) :=
              mul_le_mul_of_nonneg_right h18 (le_max_left _ _)
            dsimp only [B_hi]; linarith
          have hgt' : a < PathSample.dynBaseDelay (extractHyper (assembleRaw θ_s q).1)
              (extractDyn q.2) i j rel ct := hgt
          exact max_gt_of_scale_lt (sub_nonneg.mpr ha) hJ_pos (by linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))).trans ?_
  have hPz : ∀ idx : Fin 30,
      condMeasure ({θ_d : DynHyperSpace H R |
          z₀ < θ_d ⟨.linkRegimeParam i j idx (mOf θ_d), rfl⟩} ×ˢ Set.univ)
        ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) := fun idx => by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    let P : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j idx m, rfl⟩
    classical
    exact dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P
      (fun u v u' => congrArg pausedPath (by
        have hnot : ¬ P ⟨.swLinkCells i j, rfl⟩ := fun ⟨_, h'⟩ =>
          absurd (congrArg Subtype.val h') (by simp)
        exact splitDynHyper_not hnot u u' v))
      (fun m u v v' => splitDynHyper_yes ⟨m, rfl⟩ u v v')
      (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j idx m, rfl⟩) hz0
  have hPjmp : condMeasure {q : DynHyperSpace H R × DynSpace H R |
        (a - B_hi) / J_hi
          < q.2 (.routeJumpExp i j ⌊pausedPath (q.2 (.routeJumpCount i j)) (clk q.1)⌋)}
      ≤ ENNReal.ofReal (Real.exp (-((a - B_hi) / J_hi))) :=
    condMeasure_randomIdx_unitExp_gt_le hclk (.routeJumpCount i j) id measurable_id
      (fun k => .routeJumpExp i j k) (fun _ => id) (fun _ => measurable_id)
      (fun _ => by simp [dynCoordLaw]) (fun _ h' => by cases h')
      (div_nonneg (sub_nonneg.mpr ha) hJ_pos.le)
  refine (add_le_add (hPz 15) (add_le_add (hPz 16) (add_le_add (hPz 18) hPjmp))).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring

end NetworkNoiseBounds

end Unisono.Solutions.Adaptive.Unified
