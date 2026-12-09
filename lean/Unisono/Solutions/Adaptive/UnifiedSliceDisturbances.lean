/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceCox

/-!
# Concrete Static-Slice Disturbance Tail Bounds on `UnifiedWorld`

Instantiates the generic Cox backlog, time-rescaled 4-band Cramér–Lundberg, and multi-slot ARQ
escape theorems from `UnifiedSliceCox` on `UnifiedWorld`'s concrete stochastic disturbance
processes under `condMeasure` for any static hyperparameter point `θ_s`:

1. **Two-phase Cox bridge (`Section 1`):**
   - `measurable_regimeCumIntensity_all` and `measurable_switchedCoxRaw_all` (all `t : Time`).
   - Elementary load bounds `softmaxLoad_le_exp`, `sigmoid_le_exp`, `sigmoid_mul_tanh_le_one`,
     `twoPhase_load_identity`, and Gaussian MGF sum helper `lintegral_logNorm_add_le`.
   - `condMeasure_twoPhase_backlog_gt_le` and `condMeasure_twoPhase_all_pos_le` (universal
     two-phase hyper-exponential Cox wrappers combining the ARQ escape dichotomy with the
     `k`-slot jump bound and time-rescaled 4-band Cramér–Lundberg bound).
2. **Concrete `UnifiedWorld` Cox tails (`Section 2`):**
   - `condMeasure_outage_all_pos_le` (`PathSample.outage` multi-slot ARQ escape bound).
   - `condMeasure_linkPaused_backlog_gt_le` (`PathSample.linkPaused` 4-band backlog tail).
   - `condMeasure_hostPaused_pos_le` (`PathSample.hostPaused` positivity bound).
   - `condMeasure_mediumStorm_pos_le` (`PathSample.mediumStorm` positivity bound).
   - `condMeasure_channelStorm_pos_le` (`PathSample.channelStorm` positivity bound).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
  hasIndepIncrements_pausedPath Tame backlog isBacklog_backlog)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Two-phase Cox measurability, algebraic helpers, and universal wrappers -/

section TwoPhaseCoxHelpers

/-- Static host wireless exposure `xiNet` extracted from `θ_s`. -/
def staticXiNet (θ_s : StaticHyperSpace H R) (h : H) : ℝ :=
  (4 / 5 : ℝ) * θ_s ⟨.xiGlobalNet, rfl⟩ + (3 / 5 : ℝ) * θ_s ⟨.xiHostNet h, rfl⟩

/-- Static host OS impairment `xiOs` extracted from `θ_s`. -/
def staticXiOs (θ_s : StaticHyperSpace H R) (h : H) : ℝ :=
  θ_s ⟨.xiHostOs h, rfl⟩

/-- Static shared RF channel impairment `xiCh` extracted from `θ_s`. -/
def staticXiCh (θ_s : StaticHyperSpace H R) : ℝ :=
  θ_s ⟨.xiChannel, rfl⟩

/-- Static host switching rate `hostSwRate` extracted from `θ_s`. -/
def staticHostSwRate (θ_s : StaticHyperSpace H R) (h : H) : ℝ :=
  PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swHostRateG h, rfl⟩)

/-- Static shared-channel switching rate `chSwRate` extracted from `θ_s`. -/
def staticChSwRate (θ_s : StaticHyperSpace H R) : ℝ :=
  PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swChannelRateG, rfl⟩)

theorem softmaxLoad_le_exp (a : Fin 2 → ℝ) (k : Fin 2) :
    softmaxLoad a k ≤ Real.exp (a k) := by
  unfold softmaxLoad
  have hden : (1 : ℝ) ≤ 1 + ∑ l : Fin 2, Real.exp (a l) := by
    have hnn : 0 ≤ ∑ l : Fin 2, Real.exp (a l) :=
      Finset.sum_nonneg fun l _ => (Real.exp_pos (a l)).le
    linarith
  exact div_le_self (Real.exp_pos _).le hden

theorem softmaxLoad_pos (a : Fin 2 → ℝ) (k : Fin 2) : 0 < softmaxLoad a k := by
  unfold softmaxLoad
  have hnn : 0 ≤ ∑ l : Fin 2, Real.exp (a l) :=
    Finset.sum_nonneg fun l _ => (Real.exp_pos (a l)).le
  exact div_pos (Real.exp_pos _) (by linarith)

theorem softmaxLoad_le_one (a : Fin 2 → ℝ) (k : Fin 2) : softmaxLoad a k ≤ 1 := by
  unfold softmaxLoad
  have hle : Real.exp (a k) ≤ ∑ l : Fin 2, Real.exp (a l) :=
    Finset.single_le_sum (fun l _ => (Real.exp_pos (a l)).le) (Finset.mem_univ k)
  have hpos : (0 : ℝ) < 1 + ∑ l : Fin 2, Real.exp (a l) := by
    have hnn : 0 ≤ ∑ l : Fin 2, Real.exp (a l) :=
      Finset.sum_nonneg fun l _ => (Real.exp_pos (a l)).le
    linarith
  exact (div_le_one hpos).mpr (by linarith)

theorem continuous_softmaxLoad_fin2 {a : Time → Fin 2 → ℝ}
    (ha : ∀ l : Fin 2, Continuous fun u : Time => a u l) (k : Fin 2) :
    Continuous fun u : Time => softmaxLoad (a u) k := by
  unfold softmaxLoad
  simp_rw [Fin.sum_univ_two]
  have hden : ∀ u : Time, (0 : ℝ) < 1 + (Real.exp (a u 0) + Real.exp (a u 1)) := fun u => by
    have h0 := Real.exp_pos (a u 0)
    have h1 := Real.exp_pos (a u 1)
    linarith
  exact (Real.continuous_exp.comp (ha k)).div
    (continuous_const.add ((Real.continuous_exp.comp (ha 0)).add
      (Real.continuous_exp.comp (ha 1))))
    (fun u => (hden u).ne')

theorem sigmoid_le_exp (x : ℝ) : sigmoid x ≤ Real.exp x := by
  unfold sigmoid
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have h1 : 0 < 1 + Real.exp (-x) := by positivity
  rw [inv_le_iff_one_le_mul₀ h1]
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

theorem sigmoid_mul_tanh_le_one (x y : ℝ) : sigmoid x * Real.tanh y ≤ 1 := by
  have hs0 : 0 ≤ sigmoid x := (sigmoid_pos x).le
  have hs1 : sigmoid x ≤ 1 := (sigmoid_lt_one x).le
  have ht : Real.tanh y ≤ 1 := by
    have habs : |Real.tanh y| ≤ 1 := (StreamingWorld.abs_tanh_lt_one y).le
    exact (le_abs_self _).trans habs
  calc sigmoid x * Real.tanh y ≤ sigmoid x * 1 := mul_le_mul_of_nonneg_left ht hs0
    _ = sigmoid x := mul_one _
    _ ≤ 1 := hs1

theorem twoPhase_load_identity {w m₁ m₂ load : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hm1 : 0 < m₁) (hm2 : 0 < m₂) :
    let μ := w * m₁ + (1 - w) * m₂
    m₁ * (w * load / μ) + m₂ * ((1 - w) * load / μ) = load := by
  intro μ
  have hμ : 0 < μ := add_pos (mul_pos hw0 hm1) (mul_pos (sub_pos.mpr hw1) hm2)
  field_simp [hμ.ne']
  dsimp only [μ]; ring

/-- Joint measurability of `regimeCumIntensity` at ANY `t : Time` (both `t ≥ 0` and `t ≤ 0`). -/
theorem measurable_regimeCumIntensity_all {Θ : Type*} [MeasurableSpace Θ]
    {sw : Θ → Time → ℝ} {lamSw : Θ → ℝ} {rate : Θ → ℤ → Time → ℝ}
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hlam_m : Measurable lamSw)
    (hrate_m : ∀ m, Measurable fun p : Θ × Time => rate p.1 m p.2)
    (m : ℤ) (t : Time) :
    Measurable fun θ : Θ => regimeCumIntensity (sw θ) (lamSw θ) (rate θ) m t := by
  have hreg := measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m
  have hms : MeasurableSet {p : Θ × Time | regimeIdx (sw p.1) (lamSw p.1) p.2 = m} :=
    (measurableSet_singleton m).preimage hreg
  have hint_m : Measurable fun p : Θ × Time =>
      if regimeIdx (sw p.1) (lamSw p.1) p.2 = m then rate p.1 m p.2 else 0 :=
    (hrate_m m).ite hms measurable_const
  rcases le_total (0 : ℝ) t with ht | ht
  · have heq : (fun θ : Θ => regimeCumIntensity (sw θ) (lamSw θ) (rate θ) m t)
        = fun θ => ∫ u, (if regimeIdx (sw θ) (lamSw θ) u = m then rate θ m u else 0)
            ∂(volume.restrict (Set.Ioc 0 t)) := by
      funext θ; unfold regimeCumIntensity; rw [intervalIntegral.integral_of_le ht]
    rw [heq]
    exact (hint_m.stronglyMeasurable.integral_prod_right').measurable
  · have heq : (fun θ : Θ => regimeCumIntensity (sw θ) (lamSw θ) (rate θ) m t)
        = fun θ => -(∫ u, (if regimeIdx (sw θ) (lamSw θ) u = m then rate θ m u else 0)
            ∂(volume.restrict (Set.Ioc t 0))) := by
      funext θ; unfold regimeCumIntensity
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
    rw [heq]
    exact (hint_m.stronglyMeasurable.integral_prod_right').measurable.neg

/-- Joint measurability of `switchedCoxRaw` at ANY `t : Time`. -/
theorem measurable_switchedCoxRaw_all {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {sw : Θ → Time → ℝ} {lamSw : Θ → ℝ} {rate₁ rate₂ : Θ → ℤ → Time → ℝ}
    {mean₁ mean₂ : Θ → ℤ → ℝ} {cell₁ cell₂ : Ω → ℤ → Cells}
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hlam_m : Measurable lamSw)
    (hrate₁_m : ∀ m, Measurable fun p : Θ × Time => rate₁ p.1 m p.2)
    (hrate₂_m : ∀ m, Measurable fun p : Θ × Time => rate₂ p.1 m p.2)
    (hmean₁_m : ∀ m, Measurable fun θ => mean₁ θ m)
    (hmean₂_m : ∀ m, Measurable fun θ => mean₂ θ m)
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (t : Time) :
    Measurable fun p : Θ × Ω =>
      switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)) t := by
  have hreg_t : Measurable fun p : Θ × Ω => regimeIdx (sw p.1) (lamSw p.1) t :=
    (measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m).comp
      (measurable_fst.prodMk measurable_const)
  have hterm : ∀ m : ℤ, Measurable fun p : Θ × Ω =>
      mean₁ p.1 m * pausedPath (cell₁ p.2 m)
          (regimeCumIntensity (sw p.1) (lamSw p.1) (rate₁ p.1) m t)
        + mean₂ p.1 m * pausedPath (cell₂ p.2 m)
          (regimeCumIntensity (sw p.1) (lamSw p.1) (rate₂ p.1) m t) := fun m => by
    have hI₁ := measurable_regimeCumIntensity_all hsw_m hsw_rc hlam_m hrate₁_m m t
    have hI₂ := measurable_regimeCumIntensity_all hsw_m hsw_rc hlam_m hrate₂_m m t
    have hp₁ := measurable_pausedPath_uncurry.comp
      (((hcell₁_m m).comp measurable_snd).prodMk (hI₁.comp measurable_fst))
    have hp₂ := measurable_pausedPath_uncurry.comp
      (((hcell₂_m m).comp measurable_snd).prodMk (hI₂.comp measurable_fst))
    exact (((hmean₁_m m).comp measurable_fst).mul hp₁).add
      (((hmean₂_m m).comp measurable_fst).mul hp₂)
  let F : ℤ × (Θ × Ω) → ℝ := fun q =>
    ∑ m ∈ Finset.Icc (min 0 q.1) (max 0 q.1),
      (mean₁ q.2.1 m * pausedPath (cell₁ q.2.2 m)
          (regimeCumIntensity (sw q.2.1) (lamSw q.2.1) (rate₁ q.2.1) m t)
        + mean₂ q.2.1 m * pausedPath (cell₂ q.2.2 m)
          (regimeCumIntensity (sw q.2.1) (lamSw q.2.1) (rate₂ q.2.1) m t))
  have hF : Measurable F :=
    measurable_from_prod_countable_right fun k =>
      Finset.measurable_sum (Finset.Icc (min 0 k) (max 0 k)) fun m _ => hterm m
  have hcomp : (fun p : Θ × Ω =>
        switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
          (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)) t)
      = F ∘ fun p : Θ × Ω => (regimeIdx (sw p.1) (lamSw p.1) t, p) := rfl
  rw [hcomp]
  exact hF.comp (hreg_t.prodMk measurable_id)

/-- Helper: `∫⁻ θ_d, ofReal (c₁ * exp (σ * Z₁) + c₂ * exp (σ * Z₂))` Gaussian MGF sum bound. -/
theorem lintegral_logNorm_add_le {Z₁ Z₂ : DynHyperSpace H R → ℝ}
    (hZ₁ : MeasurePreserving Z₁ dynHyperMeasure (gaussianReal 0 1))
    (hZ₂ : MeasurePreserving Z₂ dynHyperMeasure (gaussianReal 0 1))
    {c₁ c₂ σ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∫⁻ θ_d : DynHyperSpace H R,
        ENNReal.ofReal (c₁ * Real.exp (σ * Z₁ θ_d) + c₂ * Real.exp (σ * Z₂ θ_d))
          ∂dynHyperMeasure
      ≤ ENNReal.ofReal ((c₁ + c₂) * Real.exp (σ ^ 2 / 2)) := by
  have heval : ∀ {Z : DynHyperSpace H R → ℝ}
      (hZ : MeasurePreserving Z dynHyperMeasure (gaussianReal 0 1)) {c : ℝ} (hc : 0 ≤ c),
      ∫⁻ θ_d : DynHyperSpace H R, ENNReal.ofReal (c * Real.exp (σ * Z θ_d)) ∂dynHyperMeasure
        = ENNReal.ofReal (c * Real.exp (σ ^ 2 / 2)) := fun {Z} hZ {c} hc => by
    have hm_g : Measurable fun x : ℝ => ENNReal.ofReal (c * Real.exp (σ * x)) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).const_mul
        _).ennreal_ofReal
    have hmap : ∫⁻ θ_d : DynHyperSpace H R, ENNReal.ofReal (c * Real.exp (σ * Z θ_d))
          ∂dynHyperMeasure
        = ∫⁻ x : ℝ, ENNReal.ofReal (c * Real.exp (σ * x)) ∂(gaussianReal 0 1) := by
      rw [← hZ.map_eq, lintegral_map hm_g hZ.measurable]
    rw [hmap]
    have hint : Integrable (fun x : ℝ => c * Real.exp (σ * x)) (gaussianReal 0 1) :=
      (integrable_exp_mul_gaussianReal _).const_mul c
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => mul_nonneg hc (Real.exp_pos _).le),
      integral_const_mul, integral_exp_mul_gaussianReal]
  have hm₁ : Measurable fun θ_d : DynHyperSpace H R =>
      ENNReal.ofReal (c₁ * Real.exp (σ * Z₁ θ_d)) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hZ₁.measurable)).const_mul
      _).ennreal_ofReal
  have hpt : ∀ θ_d : DynHyperSpace H R,
      ENNReal.ofReal (c₁ * Real.exp (σ * Z₁ θ_d) + c₂ * Real.exp (σ * Z₂ θ_d))
        = ENNReal.ofReal (c₁ * Real.exp (σ * Z₁ θ_d))
          + ENNReal.ofReal (c₂ * Real.exp (σ * Z₂ θ_d)) := fun _ =>
    ENNReal.ofReal_add (mul_nonneg hc₁ (Real.exp_pos _).le) (mul_nonneg hc₂ (Real.exp_pos _).le)
  simp_rw [hpt]
  rw [lintegral_add_left hm₁, heval hZ₁ hc₁, heval hZ₂ hc₂,
    ← ENNReal.ofReal_add (mul_nonneg hc₁ (Real.exp_pos _).le) (mul_nonneg hc₂ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem mp_dynHyper_coord (c : DynHyperCoord H R) :
    MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d c)
      dynHyperMeasure (hyperCoordLaw c.1) :=
  measurePreserving_eval_infinitePi (fun c' : DynHyperCoord H R => hyperCoordLaw c'.1) c

theorem hasLaw_dynCoord_eval (c : DynCoord H R) :
    HasLaw (fun ω : DynSpace H R => ω c) (dynCoordLaw c) (dynMeasure (H := H) (R := R)) := by
  have hmp := measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) c
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

theorem iIndepFun_dynCells_pair_slice {idx : Fin 2 → ℤ → DynCoord H R}
    (hval : ∀ ph m, (idx ph m).Val = Cells)
    (hinj : Function.Injective fun k : Fin 2 × ℤ => idx k.1 k.2)
    (cell₁ cell₂ : DynSpace H R → ℤ → Cells)
    (heq₁ : ∀ ω m, cell₁ ω m = cast (hval 0 m) (ω (idx 0 m)))
    (heq₂ : ∀ ω m, cell₂ ω m = cast (hval 1 m) (ω (idx 1 m)))
    (hcast_m : ∀ ph m, Measurable (fun x : (idx ph m).Val => cast (hval ph m) x)) :
    iIndepFun (fun (k : Fin 2 × ℤ) ω => if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
      (dynMeasure (H := H) (R := R)) := by
  have hpi : iIndepFun (fun (c : DynCoord H R) (ω : DynSpace H R) => ω c) dynMeasure :=
    iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R))
      (X := fun _ x => x) (fun _ => measurable_id)
  have hcomp := (hpi.precomp hinj).comp
    (fun k : Fin 2 × ℤ => fun x : (idx k.1 k.2).Val => cast (hval k.1 k.2) x)
    (fun k => hcast_m k.1 k.2)
  have hfun : (fun k : Fin 2 × ℤ => (fun x : (idx k.1 k.2).Val => cast (hval k.1 k.2) x)
        ∘ fun ω : DynSpace H R => ω (idx k.1 k.2))
      = fun k ω => if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2 := by
    funext ⟨ph, m⟩ ω
    fin_cases ph
    · exact (heq₁ ω m).symm
    · exact (heq₂ ω m).symm
  rwa [hfun] at hcomp

/-- **Universal two-phase Cox 4-band backlog tail (`a < backlog`) on `condMeasure`.** -/
theorem condMeasure_twoPhase_backlog_gt_le
    {swCells : DynHyperSpace H R → Cells}
    (hsw_law : MeasurePreserving swCells dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {sw : DynHyperSpace H R → Time → ℝ}
    (hsw_eq : ∀ θ_d, sw θ_d = pausedPath (swCells θ_d))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {load : DynHyperSpace H R → ℤ → Time → ℝ}
    {w mean₁ mean₂ : DynHyperSpace H R → ℤ → ℝ}
    (hload_cont : ∀ θ_d m, Continuous (load θ_d m))
    (hload_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => load p.1 m p.2)
    (hw_m : ∀ m, Measurable fun θ_d => w θ_d m)
    (hm1_m : ∀ m, Measurable fun θ_d => mean₁ θ_d m)
    (hm2_m : ∀ m, Measurable fun θ_d => mean₂ θ_d m)
    (hw0 : ∀ θ_d m, 0 < w θ_d m) (hw1 : ∀ θ_d m, w θ_d m < 1)
    (hm1_pos : ∀ θ_d m, 0 < mean₁ θ_d m) (hm2_pos : ∀ θ_d m, 0 < mean₂ θ_d m)
    {ρ_unif M_bar : ℝ} (hρ0 : 0 ≤ ρ_unif) (hρ4 : ρ_unif ≤ 1 / 4) (hMbar : 0 ≤ M_bar)
    (hload_nn : ∀ θ_d m u, 0 ≤ load θ_d m u)
    (hload_unif : ∀ θ_d m u, load θ_d m u ≤ ρ_unif)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {Z_ld Z_m1 Z_m2 : DynHyperSpace H R → ℤ → ℝ}
    {c_ld σ_ld c_m σ_m : ℝ} (hcld : 0 < c_ld) (hσld : 0 ≤ σ_ld) (hcm : 0 < c_m) (hσm : 0 < σ_m)
    (hload_bound : ∀ θ_d m u, load θ_d m u ≤ c_ld * Real.exp (σ_ld * Z_ld θ_d m))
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
    {t T₁ a z_ld z₁ z₂ z₃ z₄ : ℝ} (hT₁ : 0 < T₁)
    (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂) (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : c_ld * Real.exp (σ_ld * z_ld) ≤ 1 / 64)
    (haM4 : 8 / 7 * (c_m * Real.exp (σ_m * z₄)) ≤ a) :
    let rate₁ : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
      w θ_d m * load θ_d m u / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m)
    let rate₂ : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
      (1 - w θ_d m) * load θ_d m u / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m)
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
  intro rate₁ rate₂ raw M₁_b M₂_b M₃_b M₄_b
  have hμ_pos : ∀ θ_d m, 0 < w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m := fun θ_d m =>
    add_pos (mul_pos (hw0 θ_d m) (hm1_pos θ_d m))
      (mul_pos (sub_pos.mpr (hw1 θ_d m)) (hm2_pos θ_d m))
  have hsw_m : ∀ u, Measurable fun θ_d : DynHyperSpace H R => sw θ_d u := fun u => by
    simp_rw [hsw_eq]; exact (measurable_pausedPath u).comp hsw_law.measurable
  have hsw_rc : ∀ θ_d u, ContinuousWithinAt (sw θ_d) (Set.Ici u) u := fun θ_d u => by
    rw [hsw_eq]; exact pausedPath_rightContinuous _ u
  have hr1_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => rate₁ p.1 m p.2 := fun m => by
    dsimp only [rate₁]
    exact (((hw_m m).comp measurable_fst).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm2_m m).comp measurable_fst)))
  have hr2_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => rate₂ p.1 m p.2 := fun m => by
    dsimp only [rate₂]
    exact ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm2_m m).comp measurable_fst)))
  have hraw_m : ∀ u : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R => raw q.1 q.2 u :=
    fun u => measurable_switchedCoxRaw_all hsw_m hsw_rc measurable_const hr1_m hr2_m hm1_m hm2_m
      hcell₁_m hcell₂_m u
  exact condMeasure_cox_backlog_gt_4band_le hsw_law hsw_eq hlam
    (M₁ := fun θ_d m => w θ_d m * ρ_unif / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m))
    (M₂ := fun θ_d m =>
      (1 - w θ_d m) * ρ_unif / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m))
    (fun θ_d m => ((hload_cont θ_d m).const_mul _).div_const _)
    (fun θ_d m => ((hload_cont θ_d m).const_mul _).div_const _)
    (fun θ_d m u => div_nonneg (mul_nonneg (hw0 θ_d m).le (hload_nn θ_d m u)) (hμ_pos θ_d m).le)
    (fun θ_d m u => div_nonneg
      (mul_nonneg (sub_nonneg.mpr (hw1 θ_d m).le) (hload_nn θ_d m u)) (hμ_pos θ_d m).le)
    (fun θ_d m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_unif θ_d m u) (hw0 θ_d m).le) (hμ_pos θ_d m).le)
    (fun θ_d m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_unif θ_d m u) (sub_nonneg.mpr (hw1 θ_d m).le))
      (hμ_pos θ_d m).le)
    (fun θ_d m => (hm1_pos θ_d m).le) (fun θ_d m => (hm2_pos θ_d m).le)
    hind hlaw₁ hlaw₂ hρ0 hρ4 hMbar
    (fun θ_d m u => by
      rw [twoPhase_load_identity (hw0 θ_d m) (hw1 θ_d m) (hm1_pos θ_d m) (hm2_pos θ_d m)]
      exact hload_unif θ_d m u)
    hcld hσld hcm hσm
    (fun θ_d m u => by
      rw [twoPhase_load_identity (hw0 θ_d m) (hw1 θ_d m) (hm1_pos θ_d m) (hm2_pos θ_d m)]
      exact hload_bound θ_d m u)
    hmean_bound P_m hsw_no_m hmean_only_m hZm1_only_m hZm2_only_m
    (fun m => ((hm1_m m).add (hm2_m m)).ennreal_ofReal) hmean_int hZm1_law hZm2_law
    P_ld hsw_no_ld hZm1_no_ld hZm2_no_ld hld_only_ld hld_law
    (fun s u => (hraw_m u).sub (hraw_m s)) hT₁ hzld hz1 hz12 hz23 hz34 hρ64 haM4

/-- **Universal two-phase Cox multi-slot all-positive bound on `condMeasure`:**
combines `backlog_all_pos_dichotomy`, `condMeasure_cox_k_slots_jump_le`, and
`condMeasure_cox_backlog_add_inc_gt_4band_le` for ANY `N, k` (`1 ≤ k`), slot width `h > 0`,
and `A < (N - (k - 1)) * h`. At `N = 1, k = 1` this bounds `P(0 < backlog raw t)`; at
`N = 168, h = 0.05, k = 7, scale = 16` this bounds ARQ outage escape probability! -/
theorem condMeasure_twoPhase_all_pos_le
    {swCells : DynHyperSpace H R → Cells}
    (hsw_law : MeasurePreserving swCells dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {sw : DynHyperSpace H R → Time → ℝ}
    (hsw_eq : ∀ θ_d, sw θ_d = pausedPath (swCells θ_d))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {load : DynHyperSpace H R → ℤ → Time → ℝ}
    {w mean₁ mean₂ : DynHyperSpace H R → ℤ → ℝ}
    (hload_cont : ∀ θ_d m, Continuous (load θ_d m))
    (hload_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => load p.1 m p.2)
    (hw_m : ∀ m, Measurable fun θ_d => w θ_d m)
    (hm1_m : ∀ m, Measurable fun θ_d => mean₁ θ_d m)
    (hm2_m : ∀ m, Measurable fun θ_d => mean₂ θ_d m)
    (hw0 : ∀ θ_d m, 0 < w θ_d m) (hw1 : ∀ θ_d m, w θ_d m < 1)
    (hm1_pos : ∀ θ_d m, 0 < mean₁ θ_d m) (hm2_pos : ∀ θ_d m, 0 < mean₂ θ_d m)
    {ρ_unif M_bar : ℝ} (hρ0 : 0 ≤ ρ_unif) (hρ4 : ρ_unif ≤ 1 / 4) (hMbar : 0 ≤ M_bar)
    (hload_nn : ∀ θ_d m u, 0 ≤ load θ_d m u)
    (hload_unif : ∀ θ_d m u, load θ_d m u ≤ ρ_unif)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) (dynMeasure (H := H) (R := R)))
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) (dynMeasure (H := H) (R := R)))
    {Z_ld Z_m1 Z_m2 : DynHyperSpace H R → ℤ → ℝ}
    {c_ld σ_ld c_m_lo c_m σ_m : ℝ} (hcld : 0 < c_ld) (hσld : 0 ≤ σ_ld)
    (hcmlo : 0 < c_m_lo) (hcm : 0 < c_m) (hσm : 0 < σ_m)
    (hload_bound : ∀ θ_d m u, load θ_d m u ≤ c_ld * Real.exp (σ_ld * Z_ld θ_d m))
    (hmean_lo : ∀ θ_d m,
      c_m_lo * Real.exp (σ_m * Z_m1 θ_d m) ≤ mean₁ θ_d m
        ∧ c_m_lo * Real.exp (σ_m * Z_m2 θ_d m) ≤ mean₂ θ_d m)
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
    {t₀ h T₁ A scale z_m z_ld z₁ z₂ z₃ z₄ : ℝ} {N k : ℕ}
    (hh : 0 < h) (hk : 1 ≤ k) (hA_lt : A < ((N - (k - 1) : ℕ) : ℝ) * h)
    (hT₁ : 0 < T₁) (hscale : 1 ≤ scale)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : (scale * c_ld) * Real.exp (σ_ld * z_ld) ≤ 1 / 64)
    (haM4 : 8 / 7 * (c_m * Real.exp (σ_m * z₄)) ≤ A - ((N : ℝ) * h) / scale) :
    let rate₁ : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
      w θ_d m * load θ_d m u / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m)
    let rate₂ : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
      (1 - w θ_d m) * load θ_d m u / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m)
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (sw θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d) (mean₁ θ_d) (mean₂ θ_d)
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let W := (N : ℝ) * h
    let μ_min := c_m_lo * Real.exp (-(σ_m * z_m))
    let M₁_b := c_m * Real.exp (σ_m * z₁)
    let M₂_b := c_m * Real.exp (σ_m * z₂)
    let M₃_b := c_m * Real.exp (σ_m * z₃)
    let M₄_b := c_m * Real.exp (σ_m * z₄)
    let a' := A - W / scale
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2)
          ∧ ∀ j ∈ Finset.range N, 0 < backlog (raw q.1 q.2) (t₀ + ((j + 1 : ℕ) : ℝ) * h)}
      ≤ ENNReal.ofReal (
          (lamSw * W + 2 * Real.exp (-(z_m ^ 2 / 2))
            + ((W * c_ld / μ_min) ^ k / (k.factorial : ℝ))
                * Real.exp (((k : ℝ) * σ_ld) ^ 2 / 2))
          + (32 * ρ_unif * M_bar / T₁
            + lamSw * (T₁ + W + scale * M₄_b)
            + Real.exp (-(z_ld ^ 2 / 2))
            + 2 * Real.exp (-(z₄ ^ 2 / 2))
            + (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * 75 * (
                Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
                + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
                + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
                + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b)))) := by
  intro rate₁ rate₂ raw W μ_min M₁_b M₂_b M₃_b M₄_b a'
  have hμ_pos : ∀ θ_d m, 0 < w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m := fun θ_d m =>
    add_pos (mul_pos (hw0 θ_d m) (hm1_pos θ_d m))
      (mul_pos (sub_pos.mpr (hw1 θ_d m)) (hm2_pos θ_d m))
  have hsw0 : ∀ θ_d, sw θ_d 0 = 0 := fun θ_d => by rw [hsw_eq]; exact pausedPath_zero _
  have hswm : ∀ θ_d, Monotone (sw θ_d) := fun θ_d => by rw [hsw_eq]; exact pausedPath_monotone _
  have hsw_m : ∀ u, Measurable fun θ_d : DynHyperSpace H R => sw θ_d u := fun u => by
    simp_rw [hsw_eq]; exact (measurable_pausedPath u).comp hsw_law.measurable
  have hsw_rc : ∀ θ_d u, ContinuousWithinAt (sw θ_d) (Set.Ici u) u := fun θ_d u => by
    rw [hsw_eq]; exact pausedPath_rightContinuous _ u
  have hr1_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => rate₁ p.1 m p.2 := fun m => by
    dsimp only [rate₁]
    exact (((hw_m m).comp measurable_fst).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm2_m m).comp measurable_fst)))
  have hr2_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => rate₂ p.1 m p.2 := fun m => by
    dsimp only [rate₂]
    exact ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm2_m m).comp measurable_fst)))
  have hraw_m : ∀ u : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R => raw q.1 q.2 u :=
    fun u => measurable_switchedCoxRaw_all hsw_m hsw_rc measurable_const hr1_m hr2_m hm1_m hm2_m
      hcell₁_m hcell₂_m u
  have hc1 : ∀ θ_d m, Continuous (rate₁ θ_d m) := fun θ_d m =>
    ((hload_cont θ_d m).const_mul _).div_const _
  have hc2 : ∀ θ_d m, Continuous (rate₂ θ_d m) := fun θ_d m =>
    ((hload_cont θ_d m).const_mul _).div_const _
  have hnn1 : ∀ θ_d m u, 0 ≤ rate₁ θ_d m u := fun θ_d m u =>
    div_nonneg (mul_nonneg (hw0 θ_d m).le (hload_nn θ_d m u)) (hμ_pos θ_d m).le
  have hnn2 : ∀ θ_d m u, 0 ≤ rate₂ θ_d m u := fun θ_d m u =>
    div_nonneg (mul_nonneg (sub_nonneg.mpr (hw1 θ_d m).le) (hload_nn θ_d m u)) (hμ_pos θ_d m).le
  have hbdd1 : ∀ θ_d m u, rate₁ θ_d m u ≤ w θ_d m * ρ_unif
      / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m) := fun θ_d m u =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hload_unif θ_d m u) (hw0 θ_d m).le)
      (hμ_pos θ_d m).le
  have hbdd2 : ∀ θ_d m u, rate₂ θ_d m u ≤ (1 - w θ_d m) * ρ_unif
      / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m) := fun θ_d m u =>
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_unif θ_d m u) (sub_nonneg.mpr (hw1 θ_d m).le))
      (hμ_pos θ_d m).le
  have hraw_mono : ∀ θ_d ω, Monotone (raw θ_d ω) := fun θ_d ω =>
    switchedCoxRaw_monotone (hsw0 θ_d) (hswm θ_d) hlam (hc1 θ_d) (hc2 θ_d) (hnn1 θ_d) (hnn2 θ_d)
      (hbdd1 θ_d) (hbdd2 θ_d) (fun m => (hm1_pos θ_d m).le) (fun m => (hm2_pos θ_d m).le)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2)
          ∧ ∀ j ∈ Finset.range N, 0 < backlog (raw q.1 q.2) (t₀ + ((j + 1 : ℕ) : ℝ) * h)}
      ⊆ {q | ∃ S ∈ (Finset.range N).powersetCard k,
            ∀ j ∈ S, 0 < raw q.1 q.2 (t₀ + ((j + 1 : ℕ) : ℝ) * h)
              - raw q.1 q.2 (t₀ + (j : ℝ) * h)}
        ∪ {q | Tame (raw q.1 q.2)
            ∧ A < backlog (raw q.1 q.2) t₀ + (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀)} := by
    intro q ⟨htame, hall⟩
    rcases backlog_all_pos_dichotomy htame (hraw_mono q.1 q.2) t₀ hh hk hall with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨htame, lt_of_lt_of_le hA_lt h2⟩
  have hJ := condMeasure_cox_k_slots_jump_le hsw_law hsw_eq hlam hc1 hc2 hnn1 hnn2 hbdd1 hbdd2
    hind hlaw₁ hlaw₂ hcld hcmlo hσm.le
    (fun θ_d m u => by
      rw [twoPhase_load_identity (hw0 θ_d m) (hw1 θ_d m) (hm1_pos θ_d m) (hm2_pos θ_d m)]
      exact hload_bound θ_d m u)
    hmean_lo P_m hsw_no_m hZm1_only_m hZm2_only_m hZm1_law hZm2_law
    P_ld hsw_no_ld hld_only_ld hld_law (fun s u => (hraw_m u).sub (hraw_m s))
    (t₀ := t₀) hh.le hzm N k
  have hCL := condMeasure_cox_backlog_add_inc_gt_4band_le hsw_law hsw_eq hlam hc1 hc2 hnn1 hnn2
    hbdd1 hbdd2 (fun θ_d m => (hm1_pos θ_d m).le) (fun θ_d m => (hm2_pos θ_d m).le)
    hind hlaw₁ hlaw₂ hρ0 hρ4 hMbar
    (fun θ_d m u => by
      rw [twoPhase_load_identity (hw0 θ_d m) (hw1 θ_d m) (hm1_pos θ_d m) (hm2_pos θ_d m)]
      exact hload_unif θ_d m u)
    hcld hσld hcm hσm
    (fun θ_d m u => by
      rw [twoPhase_load_identity (hw0 θ_d m) (hw1 θ_d m) (hm1_pos θ_d m) (hm2_pos θ_d m)]
      exact hload_bound θ_d m u)
    hmean_bound P_m hsw_no_m hmean_only_m hZm1_only_m hZm2_only_m
    (fun m => ((hm1_m m).add (hm2_m m)).ennreal_ofReal) hmean_int hZm1_law hZm2_law
    P_ld hsw_no_ld hZm1_no_ld hZm2_no_ld hld_only_ld hld_law
    (fun s u => (hraw_m u).sub (hraw_m s))
    (t₀ := t₀) (W := W) (T₁ := T₁) (A := A) (scale := scale)
    (by dsimp only [W]; positivity) hT₁ hscale hzld hz1 hz12 hz23 hz34 hρ64 haM4
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hJ hCL).trans ?_
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hM4_pos : 0 < M₄_b := mul_pos hcm (Real.exp_pos _)
  have hμmin_pos : 0 < μ_min := mul_pos hcmlo (Real.exp_pos _)
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by
    have h1 : 0 ≤ 32 * ρ_unif * M_bar / T₁ := by positivity
    have h2 : 0 ≤ lamSw * (T₁ + W + scale * M₄_b) := mul_nonneg hlam (by nlinarith)
    have h3 : 0 ≤ Real.exp (-(z_ld ^ 2 / 2)) := (Real.exp_pos _).le
    have h4 : 0 ≤ 2 * Real.exp (-(z₄ ^ 2 / 2)) := by positivity
    have h5 : 0 ≤ (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * 75 * (
        Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
        + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
        + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
        + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b)) := by positivity
    linarith)]

end TwoPhaseCoxHelpers

/-! ## Section 2: Concrete `UnifiedWorld` Cox disturbance tail bounds -/

section ConcreteUnifiedCoxTails

private theorem splitPiEquiv_symm_not {P : DynHyperCoord H R → Prop} [DecidablePred P]
    (c : DynHyperCoord H R) (hc : ¬ P c)
    (u u' : (x : {x : DynHyperCoord H R // P x}) → x.1.1.Val)
    (v : (x : {x : DynHyperCoord H R // ¬ P x}) → x.1.1.Val) :
    (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v) c
      = (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u', v) c := by
  have h1 : (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  have h2 : (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u', v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  exact h1.trans h2.symm

private theorem splitPiEquiv_symm_yes {P : DynHyperCoord H R → Prop} [DecidablePred P]
    (c : DynHyperCoord H R) (hc : P c)
    (u : (x : {x : DynHyperCoord H R // P x}) → x.1.1.Val)
    (v v' : (x : {x : DynHyperCoord H R // ¬ P x}) → x.1.1.Val) :
    (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v) c
      = (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v') c := by
  have h1 : (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v) c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  have h2 : (splitPiEquiv P (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v') c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  exact h1.trans h2.symm

private def hyperOf (θ_s : StaticHyperSpace H R) (θ_d : DynHyperSpace H R) : HyperPaths H R :=
  assembleHyper (extractStaticHyper θ_s) (extractDynHyper θ_d)

private theorem hyperOf_eq (θ_s : StaticHyperSpace H R) (q : DynHyperSpace H R × DynSpace H R) :
    extractHyper (assembleRaw θ_s q).1 = hyperOf θ_s q.1 :=
  congrArg Prod.fst (extractPaths_assembleRaw θ_s q)

private theorem measurable_linkBlockLoad_dyn [DecidableEq H] (θ_s : StaticHyperSpace H R)
    (i j : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : DynHyperSpace H R × Time =>
      PathSample.linkBlockLoad (hyperOf θ_s p.1) i j m p.2 k := by
  have hgp : ∀ idx : Fin 7, Measurable fun p : DynHyperSpace H R × Time =>
      PathSample.linkGP (hyperOf θ_s p.1) i j idx p.2 := fun idx => by
    let τ : ℝ := PathSample.logNorm (Real.log 120) (3 / 5) (θ_s ⟨.linkModTimeG i j idx, rfl⟩)
    have heq : (fun p : DynHyperSpace H R × Time =>
          PathSample.linkGP (hyperOf θ_s p.1) i j idx p.2)
        = fun p => stationaryPath 1 1 (p.1 ⟨.linkModGP i j idx, rfl⟩) (p.2 / τ) :=
      funext fun _ => rfl
    rw [heq]
    have hfst : Measurable fun p : DynHyperSpace H R × Time => p.1 ⟨.linkModGP i j idx, rfl⟩ :=
      (measurable_pi_apply (⟨HyperCoord.linkModGP i j idx, rfl⟩ : DynHyperCoord H R)).comp
        measurable_fst
    exact (measurable_stationaryPath_uncurry 1 1).comp
      (hfst.prodMk (measurable_snd.div_const τ))
  have harg : ∀ l : Fin 2, Measurable fun p : DynHyperSpace H R × Time =>
      if l = 0 then
        (-6 + (7 / 5) * staticXiPairNet θ_s i j
            + (2 / 5) * p.1 ⟨.linkRegimeParam i j 0 m, rfl⟩)
          + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 1 m, rfl⟩)
            * Real.tanh (PathSample.linkGP (hyperOf θ_s p.1) i j 0 p.2)
      else
        (-7 + 2 * staticXiPairNet θ_s i j
            + (2 / 5) * p.1 ⟨.linkRegimeParam i j 2 m, rfl⟩)
          + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 3 m, rfl⟩)
            * Real.tanh (PathSample.linkGP (hyperOf θ_s p.1) i j 1 p.2) := by
    intro l
    by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte]
    · exact (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 0 m, rfl⟩ : DynHyperCoord H R)).comp
          measurable_fst))).add
        ((measurable_sigmoid.comp (measurable_const.mul
          ((measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 1 m, rfl⟩ :
            DynHyperCoord H R)).comp measurable_fst))).mul
          (StreamingWorld.continuous_tanh.measurable.comp (hgp 0)))
    · exact (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 2 m, rfl⟩ : DynHyperCoord H R)).comp
          measurable_fst))).add
        ((measurable_sigmoid.comp (measurable_const.mul
          ((measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 3 m, rfl⟩ :
            DynHyperCoord H R)).comp measurable_fst))).mul
          (StreamingWorld.continuous_tanh.measurable.comp (hgp 1)))
  have hrew : (fun p : DynHyperSpace H R × Time =>
        PathSample.linkBlockLoad (hyperOf θ_s p.1) i j m p.2 k)
      = fun p => (1 / 4 : ℝ) * softmaxLoad (fun l =>
          if l = 0 then
            (-6 + (7 / 5) * staticXiPairNet θ_s i j
                + (2 / 5) * p.1 ⟨.linkRegimeParam i j 0 m, rfl⟩)
              + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 1 m, rfl⟩)
                * Real.tanh (PathSample.linkGP (hyperOf θ_s p.1) i j 0 p.2)
          else
            (-7 + 2 * staticXiPairNet θ_s i j
                + (2 / 5) * p.1 ⟨.linkRegimeParam i j 2 m, rfl⟩)
              + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 3 m, rfl⟩)
                * Real.tanh (PathSample.linkGP (hyperOf θ_s p.1) i j 1 p.2)) k :=
    funext fun _ => rfl
  rw [hrew]
  unfold softmaxLoad
  exact measurable_const.mul ((Real.continuous_exp.measurable.comp (harg k)).div
    (measurable_const.add (Finset.measurable_sum Finset.univ fun l _ =>
      Real.continuous_exp.measurable.comp (harg l))))

private theorem continuous_linkBlockLoad_dyn [DecidableEq H] (θ_s : StaticHyperSpace H R)
    (θ_d : DynHyperSpace H R) (i j : H) (m : ℤ) (k : Fin 2) :
    Continuous fun u : Time => PathSample.linkBlockLoad (hyperOf θ_s θ_d) i j m u k := by
  have hgp : ∀ idx : Fin 7, Continuous fun u : Time =>
      PathSample.linkGP (hyperOf θ_s θ_d) i j idx u := fun idx =>
    (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
  unfold PathSample.linkBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => ?_) k)
  by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte]
  · exact continuous_const.add (continuous_const.mul
      (StreamingWorld.continuous_tanh.comp (hgp 0)))
  · exact continuous_const.add (continuous_const.mul
      (StreamingWorld.continuous_tanh.comp (hgp 1)))

/-- Closed-form ARQ outage-escape probability upper bound on `condMeasure` for `N` probes spaced
by `h` starting at `t₀` on a static slice with `staticXiPairNet θ_s i j ∈ [wn_lo, wn_hi]` and
`staticLinkSwRate θ_s i j ≤ lam_hi`. -/
def outageAllPosUB (wn_lo wn_hi lam_hi T₁ A scale h : ℝ) (N k : ℕ)
    (z_m z_ld z₁ z₂ z₃ z₄ : ℝ) : ℝ :=
  let c_ld := (1 / 4 : ℝ) * Real.exp (-6 + 2 * wn_hi)
  let c_m_lo := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_lo)
  let c_m := (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
  let M_bar := (1 / 4 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 25)
  let W := (N : ℝ) * h
  let μ_min := c_m_lo * Real.exp (-((2 / 5 : ℝ) * z_m))
  let M₁_b := c_m * Real.exp ((2 / 5 : ℝ) * z₁)
  let M₂_b := c_m * Real.exp ((2 / 5 : ℝ) * z₂)
  let M₃_b := c_m * Real.exp ((2 / 5 : ℝ) * z₃)
  let M₄_b := c_m * Real.exp ((2 / 5 : ℝ) * z₄)
  let a' := A - W / scale
  (lam_hi * W + 2 * Real.exp (-(z_m ^ 2 / 2))
    + ((W * c_ld / μ_min) ^ k / (k.factorial : ℝ)) * Real.exp (((k : ℝ) * (2 / 5 : ℝ)) ^ 2 / 2))
  + (32 * (1 / 4 : ℝ) * M_bar / T₁
    + lam_hi * (T₁ + W + scale * M₄_b)
    + Real.exp (-(z_ld ^ 2 / 2))
    + 2 * Real.exp (-(z₄ ^ 2 / 2))
    + (scale * c_ld * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) * 75 * (
        Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
        + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
        + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
        + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b)))

/-- **Concrete ARQ multi-slot outage escape bound on `UnifiedWorld`:**
for any static hyperparameter `θ_s` with `staticXiPairNet θ_s i j ∈ [wn_lo, wn_hi]`,
`staticLinkSwRate θ_s i j ≤ lam_hi`, and a.s. tame `outageRaw`, the `condMeasure` probability
that `backlog (outageRaw ...) (t₀ + (j + 1) * h) > 0` for ALL `j < N` is at most
`ENNReal.ofReal (outageAllPosUB wn_lo wn_hi lam_hi T₁ A scale h N k z_m z_ld z₁ z₂ z₃ z₄)`. -/
theorem condMeasure_outage_all_pos_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R)
    {wn_lo wn_hi lam_hi T₁ A scale h z_m z_ld z₁ z₂ z₃ z₄ : ℝ} {t₀ : Time} {N k : ℕ}
    (hwn_lo : wn_lo ≤ staticXiPairNet θ_s i j) (hwn_hi : staticXiPairNet θ_s i j ≤ wn_hi)
    (hlam_hi : staticLinkSwRate θ_s i j ≤ lam_hi)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (outageRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j))
    (hh : 0 < h) (hk : 1 ≤ k) (hA_lt : A < ((N - (k - 1) : ℕ) : ℝ) * h)
    (hT₁ : 0 < T₁) (hscale : 1 ≤ scale)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : (scale * ((1 / 4 : ℝ) * Real.exp (-6 + 2 * wn_hi))) * Real.exp ((2 / 5 : ℝ) * z_ld)
      ≤ 1 / 64)
    (haM4 : 8 / 7 * (((11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ A - ((N : ℝ) * h) / scale) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∀ idx ∈ Finset.range N,
          0 < backlog (outageRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
                (t₀ + ((idx + 1 : ℕ) : ℝ) * h)}
      ≤ ENNReal.ofReal (outageAllPosUB wn_lo wn_hi lam_hi T₁ A scale h N k
          z_m z_ld z₁ z₂ z₃ z₄) := by
  let θ_of : DynHyperSpace H R → HyperPaths H R := hyperOf θ_s
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.linkRegimeParam i j 7 m, rfl⟩ ∨ c = ⟨.linkRegimeParam i j 8 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.linkRegimeParam i j 2 m, rfl⟩
  classical
  have hsw_not_Pm : ¬ P_m ⟨.swLinkCells i j, rfl⟩ := by
    rintro ⟨m, h1 | h2⟩
    · exact absurd (congrArg Subtype.val h1) (by simp)
    · exact absurd (congrArg Subtype.val h2) (by simp)
  have hsw_not_Pld : ¬ P_ld ⟨.swLinkCells i j, rfl⟩ := by
    rintro ⟨m, h1⟩; exact absurd (congrArg Subtype.val h1) (by simp)
  have hz7_Pm : ∀ m : ℤ, P_m ⟨.linkRegimeParam i j 7 m, rfl⟩ := fun m => ⟨m, Or.inl rfl⟩
  have hz8_Pm : ∀ m : ℤ, P_m ⟨.linkRegimeParam i j 8 m, rfl⟩ := fun m => ⟨m, Or.inr rfl⟩
  have hz7_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.linkRegimeParam i j 7 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.linkRegimeParam.injEq] at this
  have hz8_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.linkRegimeParam i j 8 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.linkRegimeParam.injEq] at this
  have hz2_Pld : ∀ m : ℤ, P_ld ⟨.linkRegimeParam i j 2 m, rfl⟩ := fun m => ⟨m, rfl⟩
  have hind_out : iIndepFun (fun (k : Fin 2 × ℤ) (ω : DynSpace H R) =>
      if k.1 = 0 then ω (.outageCells i j 0 k.2) else ω (.outageCells i j 1 k.2))
      (dynMeasure (H := H) (R := R)) :=
    iIndepFun_dynCells_pair_slice (idx := fun ph m => .outageCells i j ph m)
      (fun _ _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
  have hlam_nn : 0 ≤ staticLinkSwRate θ_s i j := (PathSample.logNorm_pos _ _ _).le
  set c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-6 + 2 * wn_hi)
  set c_m_lo : ℝ := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_lo)
  set c_m : ℝ := (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
  set M_bar : ℝ := (1 / 4 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 25)
  have hmain := condMeasure_twoPhase_all_pos_le (H := H) (R := R)
    (swCells := fun θ_d => θ_d ⟨.swLinkCells i j, rfl⟩)
    (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩)
    (sw := fun θ_d => pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (fun _ => rfl)
    hlam_nn
    (load := fun θ_d m u => PathSample.linkBlockLoad (θ_of θ_d) i j m u 1)
    (w := fun θ_d m => PathSample.outageWeight (θ_of θ_d) i j m)
    (mean₁ := fun θ_d m => PathSample.outageMean₁ (θ_of θ_d) i j m)
    (mean₂ := fun θ_d m => PathSample.outageMean₂ (θ_of θ_d) i j m)
    (fun θ_d m => continuous_linkBlockLoad_dyn θ_s θ_d i j m 1)
    (fun m => measurable_linkBlockLoad_dyn θ_s i j m 1)
    (fun m => measurable_sigmoid.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        3 / 2 - (1 / 3) * staticXiPairNet θ_s i j
          + (1 / 2) * θ_d ⟨.linkRegimeParam i j 9 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 9 m, rfl⟩ : DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (30 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 7 m, rfl⟩ : DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (220 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 8 m, rfl⟩ : DynHyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (ρ_unif := 1 / 4) (M_bar := M_bar) (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      exact mul_nonneg (by norm_num) (softmaxLoad_pos _ 1).le)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      have h1 := softmaxLoad_le_one (a := fun l : Fin 2 =>
        if l = 0 then
          (-6 + (7 / 5) * PathSample.xiPairNet (θ_of θ_d) i j
              + (2 / 5) * θ_of θ_d (.linkRegimeParam i j 0 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP (θ_of θ_d) i j 0 u)
        else
          (-7 + 2 * PathSample.xiPairNet (θ_of θ_d) i j
              + (2 / 5) * θ_of θ_d (.linkRegimeParam i j 2 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP (θ_of θ_d) i j 1 u)) 1
      linarith)
    (cell₁ := fun ω m => ω (.outageCells i j 0 m))
    (cell₂ := fun ω m => ω (.outageCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 0 m))
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 1 m))
    hind_out
    (fun m => hasLaw_dynCoord_eval (.outageCells i j 0 m))
    (fun m => hasLaw_dynCoord_eval (.outageCells i j 1 m))
    (Z_ld := fun θ_d m => θ_d ⟨.linkRegimeParam i j 2 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩)
    (c_ld := c_ld) (σ_ld := 2 / 5) (c_m_lo := c_m_lo) (c_m := c_m) (σ_m := 2 / 5)
    (by dsimp only [c_ld]; positivity) (by norm_num)
    (by dsimp only [c_m_lo]; positivity) (by dsimp only [c_m]; positivity) (by norm_num)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) (by norm_num)).trans ?_
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      dsimp only [c_ld]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 3 m)) (PathSample.linkGP (θ_of θ_d) i j 1 u)
      have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
      have hz2 : θ_of θ_d (.linkRegimeParam i j 2 m) = θ_d ⟨.linkRegimeParam i j 2 m, rfl⟩ := rfl
      rw [hz2]; linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.outageMean₁ PathSample.logNorm
        dsimp only [c_m_lo]
        rw [show (3 / 100 : ℝ) = Real.exp (Real.log (30 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hwn : wn_lo ≤ PathSample.xiPairNet (θ_of θ_d) i j := hwn_lo
        have hz7 : θ_of θ_d (.linkRegimeParam i j 7 m) = θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩ := rfl
        rw [hz7]; linarith
      · unfold PathSample.outageMean₂ PathSample.logNorm
        dsimp only [c_m_lo]
        rw [show (3 / 100 : ℝ) = Real.exp (Real.log (30 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (30 / 1000 : ℝ) ≤ Real.log (220 / 1000) :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hwn : wn_lo ≤ PathSample.xiPairNet (θ_of θ_d) i j := hwn_lo
        have hz8 : θ_of θ_d (.linkRegimeParam i j 8 m) = θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩ := rfl
        rw [hz8]; linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.outageMean₁ PathSample.logNorm
        dsimp only [c_m]
        rw [show (11 / 50 : ℝ) = Real.exp (Real.log (220 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (30 / 1000 : ℝ) ≤ Real.log (220 / 1000) :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
        have hz7 : θ_of θ_d (.linkRegimeParam i j 7 m) = θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩ := rfl
        rw [hz7]; linarith
      · unfold PathSample.outageMean₂ PathSample.logNorm
        dsimp only [c_m]
        rw [show (11 / 50 : ℝ) = Real.exp (Real.log (220 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
        have hz8 : θ_of θ_d (.linkRegimeParam i j 8 m) = θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩ := rfl
        rw [hz8]; linarith)
    P_m
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swLinkCells i j, rfl⟩ hsw_not_Pm u u' v))
    (fun m u v v' => by
      have h7 := splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 7 m, rfl⟩ (hz7_Pm m) u v v'
      have h8 := splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 8 m, rfl⟩ (hz8_Pm m) u v v'
      unfold PathSample.outageMean₁ PathSample.outageMean₂ PathSample.logNorm
      change Real.exp (Real.log (30 / 1000) + 2 / 5 * staticXiPairNet θ_s i j
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.linkRegimeParam i j 7 m, rfl⟩)
        + Real.exp (Real.log (220 / 1000) + 2 / 5 * staticXiPairNet θ_s i j
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.linkRegimeParam i j 8 m, rfl⟩) = _
      rw [h7, h8]; rfl)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 7 m, rfl⟩ (hz7_Pm m) u v v')
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 8 m, rfl⟩ (hz8_Pm m) u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (PathSample.outageMean₁ (θ_of θ_d) i j m
              + PathSample.outageMean₂ (θ_of θ_d) i j m)
            ≤ ENNReal.ofReal (
                ((30 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩)
                + ((220 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩)) := fun θ_d => by
        refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
        · unfold PathSample.outageMean₁ PathSample.logNorm
          rw [show ((30 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
                * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩)
              = Real.exp (Real.log (30 / 1000) + (2 / 5 : ℝ) * wn_hi
                  + (2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩) from by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
          have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
          have hz7 : θ_of θ_d (.linkRegimeParam i j 7 m)
              = θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩ := rfl
          rw [hz7]; exact Real.exp_le_exp.mpr (by linarith)
        · unfold PathSample.outageMean₂ PathSample.logNorm
          rw [show ((220 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
                * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩)
              = Real.exp (Real.log (220 / 1000) + (2 / 5 : ℝ) * wn_hi
                  + (2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩) from by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
          have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
          have hz8 : θ_of θ_d (.linkRegimeParam i j 8 m)
              = θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩ := rfl
          rw [hz8]; exact Real.exp_le_exp.mpr (by linarith)
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 7 m, rfl⟩)
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 8 m, rfl⟩)
        (by positivity) (by positivity)).trans_eq ?_
      congr 1; dsimp only [M_bar]
      rw [show ((2 / 5 : ℝ) ^ 2 / 2) = (2 / 25 : ℝ) by norm_num, Real.exp_add]; ring)
    (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j 7 m, rfl⟩)
    (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j 8 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swLinkCells i j, rfl⟩ hsw_not_Pld u u' v))
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.linkRegimeParam i j 7 m, rfl⟩ (hz7_not_Pld m) u u' v)
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.linkRegimeParam i j 8 m, rfl⟩ (hz8_not_Pld m) u u' v)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 2 m, rfl⟩ (hz2_Pld m) u v v')
    (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j 2 m, rfl⟩)
    (t₀ := t₀) hh hk hA_lt hT₁ hscale hzm hzld hz1 hz12 hz23 hz34 hρ64 haM4
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        ∀ idx ∈ Finset.range N,
          0 < backlog (outageRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
                (t₀ + ((idx + 1 : ℕ) : ℝ) * h)} : Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      {q : DynHyperSpace H R × DynSpace H R |
        Tame (outageRaw (θ_of q.1) (extractDyn q.2) i j)
          ∧ ∀ idx ∈ Finset.range N,
              0 < backlog (outageRaw (θ_of q.1) (extractDyn q.2) i j)
                    (t₀ + ((idx + 1 : ℕ) : ℝ) * h)} := by
    filter_upwards [htame] with q hq hall
    rw [hyperOf_eq θ_s q] at hq hall
    exact ⟨hq, hall⟩
  refine (measure_mono_ae hae).trans (hmain.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  unfold outageAllPosUB
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hM4_pos : 0 < c_m * Real.exp ((2 / 5 : ℝ) * z₄) := mul_pos (by dsimp only [c_m]; positivity)
    (Real.exp_pos _)
  have hW_nn : 0 ≤ (N : ℝ) * h := by positivity
  have h1 : staticLinkSwRate θ_s i j * ((N : ℝ) * h) ≤ lam_hi * ((N : ℝ) * h) :=
    mul_le_mul_of_nonneg_right hlam_hi hW_nn
  have h2 : staticLinkSwRate θ_s i j
        * (T₁ + (N : ℝ) * h + scale * (c_m * Real.exp ((2 / 5 : ℝ) * z₄)))
      ≤ lam_hi * (T₁ + (N : ℝ) * h + scale * (c_m * Real.exp ((2 / 5 : ℝ) * z₄))) :=
    mul_le_mul_of_nonneg_right hlam_hi (by nlinarith)
  dsimp only [c_ld, c_m_lo, c_m, M_bar] at h2 ⊢
  linarith

/-- Closed-form 4-band FIFO link-pause backlog tail upper bound on `condMeasure`. -/
def linkPausedGtUB (wn_hi lam_hi T₁ a z_ld z₁ z₂ z₃ z₄ : ℝ) : ℝ :=
  let c_ld := (1 / 4 : ℝ) * Real.exp (-5 + (7 / 5 : ℝ) * wn_hi)
  let c_m := (1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
  let M_bar := (3 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 25)
  let M₁_b := c_m * Real.exp ((2 / 5 : ℝ) * z₁)
  let M₂_b := c_m * Real.exp ((2 / 5 : ℝ) * z₂)
  let M₃_b := c_m * Real.exp ((2 / 5 : ℝ) * z₃)
  let M₄_b := c_m * Real.exp ((2 / 5 : ℝ) * z₄)
  32 * (1 / 4 : ℝ) * M_bar / T₁
    + lam_hi * (T₁ + M₄_b)
    + Real.exp (-(z_ld ^ 2 / 2))
    + 2 * Real.exp (-(z₄ ^ 2 / 2))
    + (c_ld * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) * 75 * (
        Real.exp (-(7 / 8 : ℝ) * a / M₁_b)
        + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a / M₂_b)
        + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a / M₃_b)
        + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a / M₄_b))

/-- **Concrete FIFO link-pause backlog tail on `UnifiedWorld`.** -/
theorem condMeasure_linkPaused_backlog_gt_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R)
    {wn_hi lam_hi T₁ a z_ld z₁ z₂ z₃ z₄ : ℝ} {t : Time}
    (hwn_hi : staticXiPairNet θ_s i j ≤ wn_hi)
    (hlam_hi : staticLinkSwRate θ_s i j ≤ lam_hi)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j))
    (hT₁ : 0 < T₁) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : ((1 / 4 : ℝ) * Real.exp (-5 + (7 / 5 : ℝ) * wn_hi)) * Real.exp ((2 / 5 : ℝ) * z_ld)
      ≤ 1 / 64)
    (haM4 : 8 / 7 * (((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ a) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        a < backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j) t}
      ≤ ENNReal.ofReal (linkPausedGtUB wn_hi lam_hi T₁ a z_ld z₁ z₂ z₃ z₄) := by
  let θ_of : DynHyperSpace H R → HyperPaths H R := hyperOf θ_s
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.linkRegimeParam i j 4 m, rfl⟩ ∨ c = ⟨.linkRegimeParam i j 5 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.linkRegimeParam i j 0 m, rfl⟩
  classical
  have hsw_not_Pm : ¬ P_m ⟨.swLinkCells i j, rfl⟩ := by
    rintro ⟨m, h1 | h2⟩
    · exact absurd (congrArg Subtype.val h1) (by simp)
    · exact absurd (congrArg Subtype.val h2) (by simp)
  have hsw_not_Pld : ¬ P_ld ⟨.swLinkCells i j, rfl⟩ := by
    rintro ⟨m, h1⟩; exact absurd (congrArg Subtype.val h1) (by simp)
  have hz4_Pm : ∀ m : ℤ, P_m ⟨.linkRegimeParam i j 4 m, rfl⟩ := fun m => ⟨m, Or.inl rfl⟩
  have hz5_Pm : ∀ m : ℤ, P_m ⟨.linkRegimeParam i j 5 m, rfl⟩ := fun m => ⟨m, Or.inr rfl⟩
  have hz4_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.linkRegimeParam i j 4 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.linkRegimeParam.injEq] at this
  have hz5_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.linkRegimeParam i j 5 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.linkRegimeParam.injEq] at this
  have hz0_Pld : ∀ m : ℤ, P_ld ⟨.linkRegimeParam i j 0 m, rfl⟩ := fun m => ⟨m, rfl⟩
  have hind_lp : iIndepFun (fun (k : Fin 2 × ℤ) (ω : DynSpace H R) =>
      if k.1 = 0 then ω (.linkPauseCells i j 0 k.2) else ω (.linkPauseCells i j 1 k.2))
      (dynMeasure (H := H) (R := R)) :=
    iIndepFun_dynCells_pair_slice (idx := fun ph m => .linkPauseCells i j ph m)
      (fun _ _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
  have hlam_nn : 0 ≤ staticLinkSwRate θ_s i j := (PathSample.logNorm_pos _ _ _).le
  set c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-5 + (7 / 5 : ℝ) * wn_hi)
  set c_m : ℝ := (1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
  set M_bar : ℝ := (3 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 25)
  have hmain := condMeasure_twoPhase_backlog_gt_le (H := H) (R := R)
    (swCells := fun θ_d => θ_d ⟨.swLinkCells i j, rfl⟩)
    (mp_dynHyper_coord ⟨.swLinkCells i j, rfl⟩)
    (sw := fun θ_d => pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (fun _ => rfl) hlam_nn
    (load := fun θ_d m u => PathSample.linkBlockLoad (θ_of θ_d) i j m u 0)
    (w := fun θ_d m => PathSample.linkPauseWeight (θ_of θ_d) i j m)
    (mean₁ := fun θ_d m => PathSample.linkPauseMean₁ (θ_of θ_d) i j m)
    (mean₂ := fun θ_d m => PathSample.linkPauseMean₂ (θ_of θ_d) i j m)
    (fun θ_d m => continuous_linkBlockLoad_dyn θ_s θ_d i j m 0)
    (fun m => measurable_linkBlockLoad_dyn θ_s i j m 0)
    (fun m => measurable_sigmoid.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        3 / 2 + (1 / 2) * θ_d ⟨.linkRegimeParam i j 6 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 6 m, rfl⟩ : DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (10 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 4 m, rfl⟩ : DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (50 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.linkRegimeParam i j 5 m, rfl⟩ : DynHyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (ρ_unif := 1 / 4) (M_bar := M_bar) (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      exact mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      have h1 := softmaxLoad_le_one (a := fun l : Fin 2 =>
        if l = 0 then
          (-6 + (7 / 5) * PathSample.xiPairNet (θ_of θ_d) i j
              + (2 / 5) * θ_of θ_d (.linkRegimeParam i j 0 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP (θ_of θ_d) i j 0 u)
        else
          (-7 + 2 * PathSample.xiPairNet (θ_of θ_d) i j
              + (2 / 5) * θ_of θ_d (.linkRegimeParam i j 2 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP (θ_of θ_d) i j 1 u)) 0
      linarith)
    (cell₁ := fun ω m => ω (.linkPauseCells i j 0 m))
    (cell₂ := fun ω m => ω (.linkPauseCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 0 m))
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 1 m))
    hind_lp
    (fun m => hasLaw_dynCoord_eval (.linkPauseCells i j 0 m))
    (fun m => hasLaw_dynCoord_eval (.linkPauseCells i j 1 m))
    (Z_ld := fun θ_d m => θ_d ⟨.linkRegimeParam i j 0 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩)
    (c_ld := c_ld) (σ_ld := 2 / 5) (c_m := c_m) (σ_m := 2 / 5)
    (by dsimp only [c_ld]; positivity) (by norm_num) (by dsimp only [c_m]; positivity) (by norm_num)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) (by norm_num)).trans ?_
      simp only [↓reduceIte]
      dsimp only [c_ld]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 1 m)) (PathSample.linkGP (θ_of θ_d) i j 0 u)
      have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
      have hz0 : θ_of θ_d (.linkRegimeParam i j 0 m) = θ_d ⟨.linkRegimeParam i j 0 m, rfl⟩ := rfl
      rw [hz0]; linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.linkPauseMean₁ PathSample.logNorm
        dsimp only [c_m]
        rw [show (1 / 20 : ℝ) = Real.exp (Real.log (50 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (10 / 1000 : ℝ) ≤ Real.log (50 / 1000) :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
        have hz4 : θ_of θ_d (.linkRegimeParam i j 4 m) = θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩ := rfl
        rw [hz4]; linarith
      · unfold PathSample.linkPauseMean₂ PathSample.logNorm
        dsimp only [c_m]
        rw [show (1 / 20 : ℝ) = Real.exp (Real.log (50 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
        have hz5 : θ_of θ_d (.linkRegimeParam i j 5 m) = θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩ := rfl
        rw [hz5]; linarith)
    P_m
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swLinkCells i j, rfl⟩ hsw_not_Pm u u' v))
    (fun m u v v' => by
      have h4 := splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 4 m, rfl⟩ (hz4_Pm m) u v v'
      have h5 := splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 5 m, rfl⟩ (hz5_Pm m) u v v'
      unfold PathSample.linkPauseMean₁ PathSample.linkPauseMean₂ PathSample.logNorm
      change Real.exp (Real.log (10 / 1000) + 2 / 5 * staticXiPairNet θ_s i j
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.linkRegimeParam i j 4 m, rfl⟩)
        + Real.exp (Real.log (50 / 1000) + 2 / 5 * staticXiPairNet θ_s i j
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.linkRegimeParam i j 5 m, rfl⟩) = _
      rw [h4, h5]; rfl)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 4 m, rfl⟩ (hz4_Pm m) u v v')
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 5 m, rfl⟩ (hz5_Pm m) u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (PathSample.linkPauseMean₁ (θ_of θ_d) i j m
              + PathSample.linkPauseMean₂ (θ_of θ_d) i j m)
            ≤ ENNReal.ofReal (
                ((10 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩)
                + ((50 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩)) := fun θ_d => by
        refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
        · unfold PathSample.linkPauseMean₁ PathSample.logNorm
          rw [show ((10 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
                * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩)
              = Real.exp (Real.log (10 / 1000) + (2 / 5 : ℝ) * wn_hi
                  + (2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩) from by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
          have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
          have hz4 : θ_of θ_d (.linkRegimeParam i j 4 m)
              = θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩ := rfl
          rw [hz4]; exact Real.exp_le_exp.mpr (by linarith)
        · unfold PathSample.linkPauseMean₂ PathSample.logNorm
          rw [show ((50 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
                * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩)
              = Real.exp (Real.log (50 / 1000) + (2 / 5 : ℝ) * wn_hi
                  + (2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩) from by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
          have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
          have hz5 : θ_of θ_d (.linkRegimeParam i j 5 m)
              = θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩ := rfl
          rw [hz5]; exact Real.exp_le_exp.mpr (by linarith)
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 4 m, rfl⟩)
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 5 m, rfl⟩)
        (by positivity) (by positivity)).trans_eq ?_
      congr 1; dsimp only [M_bar]
      rw [show ((2 / 5 : ℝ) ^ 2 / 2) = (2 / 25 : ℝ) by norm_num, Real.exp_add]; ring)
    (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j 4 m, rfl⟩)
    (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j 5 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swLinkCells i j, rfl⟩ hsw_not_Pld u u' v))
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.linkRegimeParam i j 4 m, rfl⟩ (hz4_not_Pld m) u u' v)
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.linkRegimeParam i j 5 m, rfl⟩ (hz5_not_Pld m) u u' v)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.linkRegimeParam i j 0 m, rfl⟩ (hz0_Pld m) u v v')
    (fun m => mp_dynHyper_coord ⟨.linkRegimeParam i j 0 m, rfl⟩)
    (t := t) hT₁ hzld hz1 hz12 hz23 hz34 hρ64 haM4
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        a < backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j) t} :
        Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      {q : DynHyperSpace H R × DynSpace H R |
        Tame (linkPausedRaw (θ_of q.1) (extractDyn q.2) i j)
          ∧ a < backlog (linkPausedRaw (θ_of q.1) (extractDyn q.2) i j) t} := by
    filter_upwards [htame] with q hq hgt
    rw [hyperOf_eq θ_s q] at hq hgt
    exact ⟨hq, hgt⟩
  refine (measure_mono_ae hae).trans (hmain.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  unfold linkPausedGtUB
  have hM4_pos : 0 < c_m * Real.exp ((2 / 5 : ℝ) * z₄) := mul_pos (by dsimp only [c_m]; positivity)
    (Real.exp_pos _)
  have h1 : staticLinkSwRate θ_s i j * (T₁ + c_m * Real.exp ((2 / 5 : ℝ) * z₄))
      ≤ lam_hi * (T₁ + c_m * Real.exp ((2 / 5 : ℝ) * z₄)) :=
    mul_le_mul_of_nonneg_right hlam_hi (by linarith)
  dsimp only [c_ld, c_m, M_bar] at h1 ⊢
  linarith

private theorem measurable_hostBlockLoad_dyn (θ_s : StaticHyperSpace H R)
    (h : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : DynHyperSpace H R × Time =>
      PathSample.hostBlockLoad (hyperOf θ_s p.1) h m p.2 k := by
  have hgp : ∀ idx : Fin 4, Measurable fun p : DynHyperSpace H R × Time =>
      PathSample.hostGP (hyperOf θ_s p.1) h idx p.2 := fun idx => by
    let τ : ℝ := PathSample.logNorm (Real.log 120) (3 / 5) (θ_s ⟨.hostModTimeG h idx, rfl⟩)
    have heq : (fun p : DynHyperSpace H R × Time =>
          PathSample.hostGP (hyperOf θ_s p.1) h idx p.2)
        = fun p => stationaryPath 1 1 (p.1 ⟨.hostModGP h idx, rfl⟩) (p.2 / τ) :=
      funext fun _ => rfl
    rw [heq]
    have hfst : Measurable fun p : DynHyperSpace H R × Time => p.1 ⟨.hostModGP h idx, rfl⟩ :=
      (measurable_pi_apply (⟨HyperCoord.hostModGP h idx, rfl⟩ : DynHyperCoord H R)).comp
        measurable_fst
    exact (measurable_stationaryPath_uncurry 1 1).comp (hfst.prodMk (measurable_snd.div_const τ))
  have harg : ∀ l : Fin 2, Measurable fun p : DynHyperSpace H R × Time =>
      if l = 0 then
        (-7 + (3 / 2) * staticXiOs θ_s h + (2 / 5) * p.1 ⟨.hostRegimeParam h 0 m, rfl⟩)
          + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 1 m, rfl⟩)
            * Real.tanh (PathSample.hostGP (hyperOf θ_s p.1) h 0 p.2)
      else
        (-65 / 10 + 2 * staticXiNet θ_s h + (2 / 5) * p.1 ⟨.hostRegimeParam h 2 m, rfl⟩)
          + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 3 m, rfl⟩)
            * Real.tanh (PathSample.hostGP (hyperOf θ_s p.1) h 1 p.2) := by
    intro l
    by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte]
    · exact (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (⟨HyperCoord.hostRegimeParam h 0 m, rfl⟩ : DynHyperCoord H R)).comp
          measurable_fst))).add
        ((measurable_sigmoid.comp (measurable_const.mul
          ((measurable_pi_apply (⟨HyperCoord.hostRegimeParam h 1 m, rfl⟩ :
            DynHyperCoord H R)).comp measurable_fst))).mul
          (StreamingWorld.continuous_tanh.measurable.comp (hgp 0)))
    · exact (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (⟨HyperCoord.hostRegimeParam h 2 m, rfl⟩ : DynHyperCoord H R)).comp
          measurable_fst))).add
        ((measurable_sigmoid.comp (measurable_const.mul
          ((measurable_pi_apply (⟨HyperCoord.hostRegimeParam h 3 m, rfl⟩ :
            DynHyperCoord H R)).comp measurable_fst))).mul
          (StreamingWorld.continuous_tanh.measurable.comp (hgp 1)))
  have hrew : (fun p : DynHyperSpace H R × Time =>
        PathSample.hostBlockLoad (hyperOf θ_s p.1) h m p.2 k)
      = fun p => (1 / 4 : ℝ) * softmaxLoad (fun l =>
          if l = 0 then
            (-7 + (3 / 2) * staticXiOs θ_s h + (2 / 5) * p.1 ⟨.hostRegimeParam h 0 m, rfl⟩)
              + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 1 m, rfl⟩)
                * Real.tanh (PathSample.hostGP (hyperOf θ_s p.1) h 0 p.2)
          else
            (-65 / 10 + 2 * staticXiNet θ_s h + (2 / 5) * p.1 ⟨.hostRegimeParam h 2 m, rfl⟩)
              + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 3 m, rfl⟩)
                * Real.tanh (PathSample.hostGP (hyperOf θ_s p.1) h 1 p.2)) k :=
    funext fun _ => rfl
  rw [hrew]
  unfold softmaxLoad
  exact measurable_const.mul ((Real.continuous_exp.measurable.comp (harg k)).div
    (measurable_const.add (Finset.measurable_sum Finset.univ fun l _ =>
      Real.continuous_exp.measurable.comp (harg l))))

private theorem continuous_hostBlockLoad_dyn (θ_s : StaticHyperSpace H R)
    (θ_d : DynHyperSpace H R) (h : H) (m : ℤ) (k : Fin 2) :
    Continuous fun u : Time => PathSample.hostBlockLoad (hyperOf θ_s θ_d) h m u k := by
  have hgp : ∀ idx : Fin 4, Continuous fun u : Time =>
      PathSample.hostGP (hyperOf θ_s θ_d) h idx u := fun idx =>
    (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
  unfold PathSample.hostBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => ?_) k)
  by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte]
  · exact continuous_const.add (continuous_const.mul
      (StreamingWorld.continuous_tanh.comp (hgp 0)))
  · exact continuous_const.add (continuous_const.mul
      (StreamingWorld.continuous_tanh.comp (hgp 1)))

/-- Closed-form upper bound on `condMeasure {q | 0 < backlog (hostPausedRaw ...) t}` via
the `N = 1, k = 1` specialization of `condMeasure_twoPhase_all_pos_le`. -/
def hostPausedPosUB (xi_lo xi_hi lam_hi T₁ A scale h z_m z_ld z₁ z₂ z₃ z₄ : ℝ) : ℝ :=
  let c_ld := (1 / 4 : ℝ) * Real.exp (-6 + (3 / 2 : ℝ) * xi_hi)
  let c_m_lo := (1 / 500 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_lo)
  let c_m := (3 / 250 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi)
  let M_bar := (7 / 500 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi + 2 / 25)
  let μ_min := c_m_lo * Real.exp (-((2 / 5 : ℝ) * z_m))
  let M₁_b := c_m * Real.exp ((2 / 5 : ℝ) * z₁)
  let M₂_b := c_m * Real.exp ((2 / 5 : ℝ) * z₂)
  let M₃_b := c_m * Real.exp ((2 / 5 : ℝ) * z₃)
  let M₄_b := c_m * Real.exp ((2 / 5 : ℝ) * z₄)
  let a' := A - h / scale
  (lam_hi * h + 2 * Real.exp (-(z_m ^ 2 / 2))
    + (h * c_ld / μ_min) * Real.exp ((2 / 5 : ℝ) ^ 2 / 2))
  + (32 * (1 / 4 : ℝ) * M_bar / T₁
    + lam_hi * (T₁ + h + scale * M₄_b)
    + Real.exp (-(z_ld ^ 2 / 2))
    + 2 * Real.exp (-(z₄ ^ 2 / 2))
    + (scale * c_ld * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) * 75 * (
        Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
        + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
        + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
        + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b)))

/-- **Concrete host OS pause positivity bound (`0 < backlog (hostPausedRaw ...) t`).** -/
theorem condMeasure_hostPaused_pos_le (h_host : H) (θ_s : StaticHyperSpace H R)
    {xi_lo xi_hi lam_hi T₁ A scale h z_m z_ld z₁ z₂ z₃ z₄ : ℝ} {t : Time}
    (hxi_lo : xi_lo ≤ staticXiOs θ_s h_host) (hxi_hi : staticXiOs θ_s h_host ≤ xi_hi)
    (hlam_hi : staticHostSwRate θ_s h_host ≤ lam_hi)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host))
    (hh : 0 < h) (hA_lt : A < h) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : (scale * ((1 / 4 : ℝ) * Real.exp (-6 + (3 / 2 : ℝ) * xi_hi)))
      * Real.exp ((2 / 5 : ℝ) * z_ld) ≤ 1 / 64)
    (haM4 : 8 / 7 * (((3 / 250 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ A - h / scale) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        0 < backlog (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host) t}
      ≤ ENNReal.ofReal (hostPausedPosUB xi_lo xi_hi lam_hi T₁ A scale h
          z_m z_ld z₁ z₂ z₃ z₄) := by
  let θ_of : DynHyperSpace H R → HyperPaths H R := hyperOf θ_s
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.hostRegimeParam h_host 4 m, rfl⟩ ∨ c = ⟨.hostRegimeParam h_host 5 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.hostRegimeParam h_host 0 m, rfl⟩
  classical
  have hsw_not_Pm : ¬ P_m ⟨.swHostCells h_host, rfl⟩ := by
    rintro ⟨m, h1 | h2⟩
    · exact absurd (congrArg Subtype.val h1) (by simp)
    · exact absurd (congrArg Subtype.val h2) (by simp)
  have hsw_not_Pld : ¬ P_ld ⟨.swHostCells h_host, rfl⟩ := by
    rintro ⟨m, h1⟩; exact absurd (congrArg Subtype.val h1) (by simp)
  have hz4_Pm : ∀ m : ℤ, P_m ⟨.hostRegimeParam h_host 4 m, rfl⟩ := fun m => ⟨m, Or.inl rfl⟩
  have hz5_Pm : ∀ m : ℤ, P_m ⟨.hostRegimeParam h_host 5 m, rfl⟩ := fun m => ⟨m, Or.inr rfl⟩
  have hz4_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.hostRegimeParam h_host 4 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.hostRegimeParam.injEq] at this
  have hz5_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.hostRegimeParam h_host 5 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.hostRegimeParam.injEq] at this
  have hz0_Pld : ∀ m : ℤ, P_ld ⟨.hostRegimeParam h_host 0 m, rfl⟩ := fun m => ⟨m, rfl⟩
  have hind_hp : iIndepFun (fun (k : Fin 2 × ℤ) (ω : DynSpace H R) =>
      if k.1 = 0 then ω (.hostPauseCells h_host 0 k.2) else ω (.hostPauseCells h_host 1 k.2))
      (dynMeasure (H := H) (R := R)) :=
    iIndepFun_dynCells_pair_slice (idx := fun ph m => .hostPauseCells h_host ph m)
      (fun _ _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
  have hlam_nn : 0 ≤ staticHostSwRate θ_s h_host := (PathSample.logNorm_pos _ _ _).le
  set c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-6 + (3 / 2 : ℝ) * xi_hi)
  set c_m_lo : ℝ := (1 / 500 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_lo)
  set c_m : ℝ := (3 / 250 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi)
  set M_bar : ℝ := (7 / 500 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi + 2 / 25)
  have hmain := condMeasure_twoPhase_all_pos_le (H := H) (R := R)
    (swCells := fun θ_d => θ_d ⟨.swHostCells h_host, rfl⟩)
    (mp_dynHyper_coord ⟨.swHostCells h_host, rfl⟩)
    (sw := fun θ_d => pausedPath (θ_d ⟨.swHostCells h_host, rfl⟩)) (fun _ => rfl) hlam_nn
    (load := fun θ_d m u => PathSample.hostBlockLoad (θ_of θ_d) h_host m u 0)
    (w := fun θ_d m => PathSample.hostPauseWeight (θ_of θ_d) h_host m)
    (mean₁ := fun θ_d m => PathSample.hostPauseMean₁ (θ_of θ_d) h_host m)
    (mean₂ := fun θ_d m => PathSample.hostPauseMean₂ (θ_of θ_d) h_host m)
    (fun θ_d m => continuous_hostBlockLoad_dyn θ_s θ_d h_host m 0)
    (fun m => measurable_hostBlockLoad_dyn θ_s h_host m 0)
    (fun m => measurable_sigmoid.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        3 / 2 + (1 / 2) * θ_d ⟨.hostRegimeParam h_host 6 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.hostRegimeParam h_host 6 m, rfl⟩ :
          DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (2 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.hostRegimeParam h_host 4 m, rfl⟩ :
          DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (12 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.hostRegimeParam h_host 5 m, rfl⟩ :
          DynHyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (ρ_unif := 1 / 4) (M_bar := M_bar) (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      exact mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      have h1 := softmaxLoad_le_one (a := fun l : Fin 2 =>
        if l = 0 then
          (-7 + (3 / 2) * PathSample.xiOs (θ_of θ_d) h_host
              + (2 / 5) * θ_of θ_d (.hostRegimeParam h_host 0 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 1 m))
              * Real.tanh (PathSample.hostGP (θ_of θ_d) h_host 0 u)
        else
          (-65 / 10 + 2 * PathSample.xiNet (θ_of θ_d) h_host
              + (2 / 5) * θ_of θ_d (.hostRegimeParam h_host 2 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 3 m))
              * Real.tanh (PathSample.hostGP (θ_of θ_d) h_host 1 u)) 0
      linarith)
    (cell₁ := fun ω m => ω (.hostPauseCells h_host 0 m))
    (cell₂ := fun ω m => ω (.hostPauseCells h_host 1 m))
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h_host 0 m))
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h_host 1 m))
    hind_hp
    (fun m => hasLaw_dynCoord_eval (.hostPauseCells h_host 0 m))
    (fun m => hasLaw_dynCoord_eval (.hostPauseCells h_host 1 m))
    (Z_ld := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 0 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩)
    (c_ld := c_ld) (σ_ld := 2 / 5) (c_m_lo := c_m_lo) (c_m := c_m) (σ_m := 2 / 5)
    (by dsimp only [c_ld]; positivity) (by norm_num)
    (by dsimp only [c_m_lo]; positivity) (by dsimp only [c_m]; positivity) (by norm_num)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) (by norm_num)).trans ?_
      simp only [↓reduceIte]
      dsimp only [c_ld]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 1 m))
        (PathSample.hostGP (θ_of θ_d) h_host 0 u)
      have hxi : PathSample.xiOs (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
      have hz0 : θ_of θ_d (.hostRegimeParam h_host 0 m)
          = θ_d ⟨.hostRegimeParam h_host 0 m, rfl⟩ := rfl
      rw [hz0]; linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.hostPauseMean₁ PathSample.logNorm
        dsimp only [c_m_lo]
        rw [show (1 / 500 : ℝ) = Real.exp (Real.log (2 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hxi : xi_lo ≤ PathSample.xiOs (θ_of θ_d) h_host := hxi_lo
        have hz4 : θ_of θ_d (.hostRegimeParam h_host 4 m)
            = θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩ := rfl
        rw [hz4]; exact Real.exp_le_exp.mpr (by linarith)
      · unfold PathSample.hostPauseMean₂ PathSample.logNorm
        dsimp only [c_m_lo]
        rw [show (1 / 500 : ℝ) = Real.exp (Real.log (2 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hlog : Real.log (2 / 1000 : ℝ) ≤ Real.log (12 / 1000) :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hxi : xi_lo ≤ PathSample.xiOs (θ_of θ_d) h_host := hxi_lo
        have hz5 : θ_of θ_d (.hostRegimeParam h_host 5 m)
            = θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩ := rfl
        rw [hz5]; exact Real.exp_le_exp.mpr (by linarith))
    (fun θ_d m => by
      constructor
      · unfold PathSample.hostPauseMean₁ PathSample.logNorm
        dsimp only [c_m]
        rw [show (3 / 250 : ℝ) = Real.exp (Real.log (12 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hlog : Real.log (2 / 1000 : ℝ) ≤ Real.log (12 / 1000) :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hxi : PathSample.xiOs (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
        have hz4 : θ_of θ_d (.hostRegimeParam h_host 4 m)
            = θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩ := rfl
        rw [hz4]; exact Real.exp_le_exp.mpr (by linarith)
      · unfold PathSample.hostPauseMean₂ PathSample.logNorm
        dsimp only [c_m]
        rw [show (3 / 250 : ℝ) = Real.exp (Real.log (12 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hxi : PathSample.xiOs (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
        have hz5 : θ_of θ_d (.hostRegimeParam h_host 5 m)
            = θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩ := rfl
        rw [hz5]; exact Real.exp_le_exp.mpr (by linarith))
    P_m
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swHostCells h_host, rfl⟩ hsw_not_Pm u u' v))
    (fun m u v v' => by
      have h4 := splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 4 m, rfl⟩ (hz4_Pm m) u v v'
      have h5 := splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 5 m, rfl⟩ (hz5_Pm m) u v v'
      unfold PathSample.hostPauseMean₁ PathSample.hostPauseMean₂ PathSample.logNorm
      change Real.exp (Real.log (2 / 1000) + 3 / 5 * staticXiOs θ_s h_host
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.hostRegimeParam h_host 4 m, rfl⟩)
        + Real.exp (Real.log (12 / 1000) + 3 / 5 * staticXiOs θ_s h_host
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.hostRegimeParam h_host 5 m, rfl⟩) = _
      rw [h4, h5]; rfl)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 4 m, rfl⟩ (hz4_Pm m) u v v')
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 5 m, rfl⟩ (hz5_Pm m) u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (PathSample.hostPauseMean₁ (θ_of θ_d) h_host m
              + PathSample.hostPauseMean₂ (θ_of θ_d) h_host m)
            ≤ ENNReal.ofReal (
                ((2 / 1000 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩)
                + ((12 / 1000 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩)) :=
        fun θ_d => by
          refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
          · unfold PathSample.hostPauseMean₁ PathSample.logNorm
            rw [show ((2 / 1000 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩)
                = Real.exp (Real.log (2 / 1000) + (3 / 5 : ℝ) * xi_hi
                    + (2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩) from by
              rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
            have hxi : PathSample.xiOs (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
            have hz4 : θ_of θ_d (.hostRegimeParam h_host 4 m)
                = θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩ := rfl
            rw [hz4]; exact Real.exp_le_exp.mpr (by linarith)
          · unfold PathSample.hostPauseMean₂ PathSample.logNorm
            rw [show ((12 / 1000 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩)
                = Real.exp (Real.log (12 / 1000) + (3 / 5 : ℝ) * xi_hi
                    + (2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩) from by
              rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
            have hxi : PathSample.xiOs (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
            have hz5 : θ_of θ_d (.hostRegimeParam h_host 5 m)
                = θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩ := rfl
            rw [hz5]; exact Real.exp_le_exp.mpr (by linarith)
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (mp_dynHyper_coord ⟨.hostRegimeParam h_host 4 m, rfl⟩)
        (mp_dynHyper_coord ⟨.hostRegimeParam h_host 5 m, rfl⟩)
        (by positivity) (by positivity)).trans_eq ?_
      congr 1; dsimp only [M_bar]
      rw [show ((2 / 5 : ℝ) ^ 2 / 2) = (2 / 25 : ℝ) by norm_num, Real.exp_add]; ring)
    (fun m => mp_dynHyper_coord ⟨.hostRegimeParam h_host 4 m, rfl⟩)
    (fun m => mp_dynHyper_coord ⟨.hostRegimeParam h_host 5 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swHostCells h_host, rfl⟩ hsw_not_Pld u u' v))
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.hostRegimeParam h_host 4 m, rfl⟩ (hz4_not_Pld m) u u' v)
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.hostRegimeParam h_host 5 m, rfl⟩ (hz5_not_Pld m) u u' v)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 0 m, rfl⟩ (hz0_Pld m) u v v')
    (fun m => mp_dynHyper_coord ⟨.hostRegimeParam h_host 0 m, rfl⟩)
    (t₀ := t - h) (N := 1) (k := 1) hh le_rfl (by simpa using hA_lt) hT₁ hscale
    hzm hzld hz1 hz12 hz23 hz34 hρ64 (by simpa using haM4)
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        0 < backlog (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host)
              t} : Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      {q : DynHyperSpace H R × DynSpace H R |
        Tame (hostPausedRaw (θ_of q.1) (extractDyn q.2) h_host)
          ∧ ∀ idx ∈ Finset.range 1,
              0 < backlog (hostPausedRaw (θ_of q.1) (extractDyn q.2) h_host)
                    (t - h + ((idx + 1 : ℕ) : ℝ) * h)} := by
    filter_upwards [htame] with q hq hpos
    rw [hyperOf_eq θ_s q] at hq hpos
    refine ⟨hq, fun idx hidx => ?_⟩
    have h0 : idx = 0 := by simpa using hidx
    subst h0; simpa using hpos
  refine (measure_mono_ae hae).trans (hmain.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  unfold hostPausedPosUB
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hM4_pos : 0 < c_m * Real.exp ((2 / 5 : ℝ) * z₄) := mul_pos (by dsimp only [c_m]; positivity)
    (Real.exp_pos _)
  have h1 : staticHostSwRate θ_s h_host * h ≤ lam_hi * h :=
    mul_le_mul_of_nonneg_right hlam_hi hh.le
  have h2 : staticHostSwRate θ_s h_host * (T₁ + h + scale * (c_m * Real.exp ((2 / 5 : ℝ) * z₄)))
      ≤ lam_hi * (T₁ + h + scale * (c_m * Real.exp ((2 / 5 : ℝ) * z₄))) :=
    mul_le_mul_of_nonneg_right hlam_hi (by nlinarith)
  simp only [Nat.cast_one, one_mul, pow_one, Nat.factorial_one, div_one]
  dsimp only [c_ld, c_m_lo, c_m, M_bar] at h2 ⊢
  linarith

/-- Closed-form upper bound on `condMeasure {q | 0 < backlog (mediumStormRaw ...) t}`. -/
def mediumStormPosUB (xi_lo xi_hi lam_hi T₁ A scale h z_m z_ld z₁ z₂ z₃ z₄ : ℝ) : ℝ :=
  let c_ld := (1 / 4 : ℝ) * Real.exp (-11 / 2 + 2 * xi_hi)
  let c_m_lo := (1 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_lo)
  let c_m := (9 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi)
  let M_bar := (1 / 5 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi + 2 / 25)
  let μ_min := c_m_lo * Real.exp (-((2 / 5 : ℝ) * z_m))
  let M₁_b := c_m * Real.exp ((2 / 5 : ℝ) * z₁)
  let M₂_b := c_m * Real.exp ((2 / 5 : ℝ) * z₂)
  let M₃_b := c_m * Real.exp ((2 / 5 : ℝ) * z₃)
  let M₄_b := c_m * Real.exp ((2 / 5 : ℝ) * z₄)
  let a' := A - h / scale
  (lam_hi * h + 2 * Real.exp (-(z_m ^ 2 / 2))
    + (h * c_ld / μ_min) * Real.exp ((2 / 5 : ℝ) ^ 2 / 2))
  + (32 * (1 / 4 : ℝ) * M_bar / T₁
    + lam_hi * (T₁ + h + scale * M₄_b)
    + Real.exp (-(z_ld ^ 2 / 2))
    + 2 * Real.exp (-(z₄ ^ 2 / 2))
    + (scale * c_ld * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) * 75 * (
        Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
        + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
        + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
        + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b)))

/-- **Concrete host medium-storm positivity bound (`0 < backlog (mediumStormRaw ...) t`).** -/
theorem condMeasure_mediumStorm_pos_le (h_host : H) (θ_s : StaticHyperSpace H R)
    {xi_lo xi_hi lam_hi T₁ A scale h z_m z_ld z₁ z₂ z₃ z₄ : ℝ} {t : Time}
    (hxi_lo : xi_lo ≤ staticXiNet θ_s h_host) (hxi_hi : staticXiNet θ_s h_host ≤ xi_hi)
    (hlam_hi : staticHostSwRate θ_s h_host ≤ lam_hi)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (mediumStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host))
    (hh : 0 < h) (hA_lt : A < h) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : (scale * ((1 / 4 : ℝ) * Real.exp (-11 / 2 + 2 * xi_hi)))
      * Real.exp ((2 / 5 : ℝ) * z_ld) ≤ 1 / 64)
    (haM4 : 8 / 7 * (((9 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ A - h / scale) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        0 < backlog (mediumStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host) t}
      ≤ ENNReal.ofReal (mediumStormPosUB xi_lo xi_hi lam_hi T₁ A scale h
          z_m z_ld z₁ z₂ z₃ z₄) := by
  let θ_of : DynHyperSpace H R → HyperPaths H R := hyperOf θ_s
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.hostRegimeParam h_host 7 m, rfl⟩ ∨ c = ⟨.hostRegimeParam h_host 8 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.hostRegimeParam h_host 2 m, rfl⟩
  classical
  have hsw_not_Pm : ¬ P_m ⟨.swHostCells h_host, rfl⟩ := by
    rintro ⟨m, h1 | h2⟩
    · exact absurd (congrArg Subtype.val h1) (by simp)
    · exact absurd (congrArg Subtype.val h2) (by simp)
  have hsw_not_Pld : ¬ P_ld ⟨.swHostCells h_host, rfl⟩ := by
    rintro ⟨m, h1⟩; exact absurd (congrArg Subtype.val h1) (by simp)
  have hz7_Pm : ∀ m : ℤ, P_m ⟨.hostRegimeParam h_host 7 m, rfl⟩ := fun m => ⟨m, Or.inl rfl⟩
  have hz8_Pm : ∀ m : ℤ, P_m ⟨.hostRegimeParam h_host 8 m, rfl⟩ := fun m => ⟨m, Or.inr rfl⟩
  have hz7_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.hostRegimeParam h_host 7 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.hostRegimeParam.injEq] at this
  have hz8_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.hostRegimeParam h_host 8 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.hostRegimeParam.injEq] at this
  have hz2_Pld : ∀ m : ℤ, P_ld ⟨.hostRegimeParam h_host 2 m, rfl⟩ := fun m => ⟨m, rfl⟩
  have hind_ms : iIndepFun (fun (k : Fin 2 × ℤ) (ω : DynSpace H R) =>
      if k.1 = 0 then ω (.hostStormCells h_host 0 k.2) else ω (.hostStormCells h_host 1 k.2))
      (dynMeasure (H := H) (R := R)) :=
    iIndepFun_dynCells_pair_slice (idx := fun ph m => .hostStormCells h_host ph m)
      (fun _ _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
  have hlam_nn : 0 ≤ staticHostSwRate θ_s h_host := (PathSample.logNorm_pos _ _ _).le
  set c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-11 / 2 + 2 * xi_hi)
  set c_m_lo : ℝ := (1 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_lo)
  set c_m : ℝ := (9 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi)
  set M_bar : ℝ := (1 / 5 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi + 2 / 25)
  have hmain := condMeasure_twoPhase_all_pos_le (H := H) (R := R)
    (swCells := fun θ_d => θ_d ⟨.swHostCells h_host, rfl⟩)
    (mp_dynHyper_coord ⟨.swHostCells h_host, rfl⟩)
    (sw := fun θ_d => pausedPath (θ_d ⟨.swHostCells h_host, rfl⟩)) (fun _ => rfl) hlam_nn
    (load := fun θ_d m u => PathSample.hostBlockLoad (θ_of θ_d) h_host m u 1)
    (w := fun θ_d m => PathSample.hostStormWeight (θ_of θ_d) h_host m)
    (mean₁ := fun θ_d m => PathSample.hostStormMean₁ (θ_of θ_d) h_host m)
    (mean₂ := fun θ_d m => PathSample.hostStormMean₂ (θ_of θ_d) h_host m)
    (fun θ_d m => continuous_hostBlockLoad_dyn θ_s θ_d h_host m 1)
    (fun m => measurable_hostBlockLoad_dyn θ_s h_host m 1)
    (fun m => measurable_sigmoid.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        3 / 2 - (1 / 3) * staticXiNet θ_s h_host
          + (1 / 2) * θ_d ⟨.hostRegimeParam h_host 9 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.hostRegimeParam h_host 9 m, rfl⟩ :
          DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (20 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.hostRegimeParam h_host 7 m, rfl⟩ :
          DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (180 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.hostRegimeParam h_host 8 m, rfl⟩ :
          DynHyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (ρ_unif := 1 / 4) (M_bar := M_bar) (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      exact mul_nonneg (by norm_num) (softmaxLoad_pos _ 1).le)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      have h1 := softmaxLoad_le_one (a := fun l : Fin 2 =>
        if l = 0 then
          (-7 + (3 / 2) * PathSample.xiOs (θ_of θ_d) h_host
              + (2 / 5) * θ_of θ_d (.hostRegimeParam h_host 0 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 1 m))
              * Real.tanh (PathSample.hostGP (θ_of θ_d) h_host 0 u)
        else
          (-65 / 10 + 2 * PathSample.xiNet (θ_of θ_d) h_host
              + (2 / 5) * θ_of θ_d (.hostRegimeParam h_host 2 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 3 m))
              * Real.tanh (PathSample.hostGP (θ_of θ_d) h_host 1 u)) 1
      linarith)
    (cell₁ := fun ω m => ω (.hostStormCells h_host 0 m))
    (cell₂ := fun ω m => ω (.hostStormCells h_host 1 m))
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h_host 0 m))
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h_host 1 m))
    hind_ms
    (fun m => hasLaw_dynCoord_eval (.hostStormCells h_host 0 m))
    (fun m => hasLaw_dynCoord_eval (.hostStormCells h_host 1 m))
    (Z_ld := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 2 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩)
    (c_ld := c_ld) (σ_ld := 2 / 5) (c_m_lo := c_m_lo) (c_m := c_m) (σ_m := 2 / 5)
    (by dsimp only [c_ld]; positivity) (by norm_num)
    (by dsimp only [c_m_lo]; positivity) (by dsimp only [c_m]; positivity) (by norm_num)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) (by norm_num)).trans ?_
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      dsimp only [c_ld]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 3 m))
        (PathSample.hostGP (θ_of θ_d) h_host 1 u)
      have hxi : PathSample.xiNet (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
      have hz2 : θ_of θ_d (.hostRegimeParam h_host 2 m)
          = θ_d ⟨.hostRegimeParam h_host 2 m, rfl⟩ := rfl
      rw [hz2]; linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.hostStormMean₁ PathSample.logNorm
        dsimp only [c_m_lo]
        rw [show (1 / 50 : ℝ) = Real.exp (Real.log (20 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hxi : xi_lo ≤ PathSample.xiNet (θ_of θ_d) h_host := hxi_lo
        have hz7 : θ_of θ_d (.hostRegimeParam h_host 7 m)
            = θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩ := rfl
        rw [hz7]; exact Real.exp_le_exp.mpr (by linarith)
      · unfold PathSample.hostStormMean₂ PathSample.logNorm
        dsimp only [c_m_lo]
        rw [show (1 / 50 : ℝ) = Real.exp (Real.log (20 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hlog : Real.log (20 / 1000 : ℝ) ≤ Real.log (180 / 1000) :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hxi : xi_lo ≤ PathSample.xiNet (θ_of θ_d) h_host := hxi_lo
        have hz8 : θ_of θ_d (.hostRegimeParam h_host 8 m)
            = θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩ := rfl
        rw [hz8]; exact Real.exp_le_exp.mpr (by linarith))
    (fun θ_d m => by
      constructor
      · unfold PathSample.hostStormMean₁ PathSample.logNorm
        dsimp only [c_m]
        rw [show (9 / 50 : ℝ) = Real.exp (Real.log (180 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hlog : Real.log (20 / 1000 : ℝ) ≤ Real.log (180 / 1000) :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hxi : PathSample.xiNet (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
        have hz7 : θ_of θ_d (.hostRegimeParam h_host 7 m)
            = θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩ := rfl
        rw [hz7]; exact Real.exp_le_exp.mpr (by linarith)
      · unfold PathSample.hostStormMean₂ PathSample.logNorm
        dsimp only [c_m]
        rw [show (9 / 50 : ℝ) = Real.exp (Real.log (180 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hxi : PathSample.xiNet (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
        have hz8 : θ_of θ_d (.hostRegimeParam h_host 8 m)
            = θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩ := rfl
        rw [hz8]; exact Real.exp_le_exp.mpr (by linarith))
    P_m
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swHostCells h_host, rfl⟩ hsw_not_Pm u u' v))
    (fun m u v v' => by
      have h7 := splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 7 m, rfl⟩ (hz7_Pm m) u v v'
      have h8 := splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 8 m, rfl⟩ (hz8_Pm m) u v v'
      unfold PathSample.hostStormMean₁ PathSample.hostStormMean₂ PathSample.logNorm
      change Real.exp (Real.log (20 / 1000) + 2 / 5 * staticXiNet θ_s h_host
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.hostRegimeParam h_host 7 m, rfl⟩)
        + Real.exp (Real.log (180 / 1000) + 2 / 5 * staticXiNet θ_s h_host
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.hostRegimeParam h_host 8 m, rfl⟩) = _
      rw [h7, h8]; rfl)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 7 m, rfl⟩ (hz7_Pm m) u v v')
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 8 m, rfl⟩ (hz8_Pm m) u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (PathSample.hostStormMean₁ (θ_of θ_d) h_host m
              + PathSample.hostStormMean₂ (θ_of θ_d) h_host m)
            ≤ ENNReal.ofReal (
                ((20 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩)
                + ((180 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩)) :=
        fun θ_d => by
          refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
          · unfold PathSample.hostStormMean₁ PathSample.logNorm
            rw [show ((20 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩)
                = Real.exp (Real.log (20 / 1000) + (2 / 5 : ℝ) * xi_hi
                    + (2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩) from by
              rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
            have hxi : PathSample.xiNet (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
            have hz7 : θ_of θ_d (.hostRegimeParam h_host 7 m)
                = θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩ := rfl
            rw [hz7]; exact Real.exp_le_exp.mpr (by linarith)
          · unfold PathSample.hostStormMean₂ PathSample.logNorm
            rw [show ((180 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩)
                = Real.exp (Real.log (180 / 1000) + (2 / 5 : ℝ) * xi_hi
                    + (2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩) from by
              rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
            have hxi : PathSample.xiNet (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
            have hz8 : θ_of θ_d (.hostRegimeParam h_host 8 m)
                = θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩ := rfl
            rw [hz8]; exact Real.exp_le_exp.mpr (by linarith)
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (mp_dynHyper_coord ⟨.hostRegimeParam h_host 7 m, rfl⟩)
        (mp_dynHyper_coord ⟨.hostRegimeParam h_host 8 m, rfl⟩)
        (by positivity) (by positivity)).trans_eq ?_
      congr 1; dsimp only [M_bar]
      rw [show ((2 / 5 : ℝ) ^ 2 / 2) = (2 / 25 : ℝ) by norm_num, Real.exp_add]; ring)
    (fun m => mp_dynHyper_coord ⟨.hostRegimeParam h_host 7 m, rfl⟩)
    (fun m => mp_dynHyper_coord ⟨.hostRegimeParam h_host 8 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swHostCells h_host, rfl⟩ hsw_not_Pld u u' v))
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.hostRegimeParam h_host 7 m, rfl⟩ (hz7_not_Pld m) u u' v)
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.hostRegimeParam h_host 8 m, rfl⟩ (hz8_not_Pld m) u u' v)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.hostRegimeParam h_host 2 m, rfl⟩ (hz2_Pld m) u v v')
    (fun m => mp_dynHyper_coord ⟨.hostRegimeParam h_host 2 m, rfl⟩)
    (t₀ := t - h) (N := 1) (k := 1) hh le_rfl (by simpa using hA_lt) hT₁ hscale
    hzm hzld hz1 hz12 hz23 hz34 hρ64 (by simpa using haM4)
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        0 < backlog (mediumStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host)
              t} : Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      {q : DynHyperSpace H R × DynSpace H R |
        Tame (mediumStormRaw (θ_of q.1) (extractDyn q.2) h_host)
          ∧ ∀ idx ∈ Finset.range 1,
              0 < backlog (mediumStormRaw (θ_of q.1) (extractDyn q.2) h_host)
                    (t - h + ((idx + 1 : ℕ) : ℝ) * h)} := by
    filter_upwards [htame] with q hq hpos
    rw [hyperOf_eq θ_s q] at hq hpos
    refine ⟨hq, fun idx hidx => ?_⟩
    have h0 : idx = 0 := by simpa using hidx
    subst h0; simpa using hpos
  refine (measure_mono_ae hae).trans (hmain.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  unfold mediumStormPosUB
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hM4_pos : 0 < c_m * Real.exp ((2 / 5 : ℝ) * z₄) := mul_pos (by dsimp only [c_m]; positivity)
    (Real.exp_pos _)
  have h1 : staticHostSwRate θ_s h_host * h ≤ lam_hi * h :=
    mul_le_mul_of_nonneg_right hlam_hi hh.le
  have h2 : staticHostSwRate θ_s h_host * (T₁ + h + scale * (c_m * Real.exp ((2 / 5 : ℝ) * z₄)))
      ≤ lam_hi * (T₁ + h + scale * (c_m * Real.exp ((2 / 5 : ℝ) * z₄))) :=
    mul_le_mul_of_nonneg_right hlam_hi (by nlinarith)
  simp only [Nat.cast_one, one_mul, pow_one, Nat.factorial_one, div_one]
  dsimp only [c_ld, c_m_lo, c_m, M_bar] at h2 ⊢
  linarith

/-- Closed-form upper bound on `condMeasure {q | 0 < backlog (channelStormRaw ...) t}`. -/
def channelStormPosUB (xi_lo xi_hi lam_hi T₁ A scale h z_m z_ld z₁ z₂ z₃ z₄ : ℝ) : ℝ :=
  let c_ld := (1 / 4 : ℝ) * Real.exp (-5 + (9 / 5 : ℝ) * xi_hi)
  let c_m_lo := (9 / 200 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_lo)
  let c_m := (7 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi)
  let M_bar := (79 / 200 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi + 2 / 25)
  let μ_min := c_m_lo * Real.exp (-((2 / 5 : ℝ) * z_m))
  let M₁_b := c_m * Real.exp ((2 / 5 : ℝ) * z₁)
  let M₂_b := c_m * Real.exp ((2 / 5 : ℝ) * z₂)
  let M₃_b := c_m * Real.exp ((2 / 5 : ℝ) * z₃)
  let M₄_b := c_m * Real.exp ((2 / 5 : ℝ) * z₄)
  let a' := A - h / scale
  (lam_hi * h + 2 * Real.exp (-(z_m ^ 2 / 2))
    + (h * c_ld / μ_min) * Real.exp ((2 / 5 : ℝ) ^ 2 / 2))
  + (32 * (1 / 4 : ℝ) * M_bar / T₁
    + lam_hi * (T₁ + h + scale * M₄_b)
    + Real.exp (-(z_ld ^ 2 / 2))
    + 2 * Real.exp (-(z₄ ^ 2 / 2))
    + (scale * c_ld * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) * 75 * (
        Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
        + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
        + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
        + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b)))

/-- **Concrete shared-RF-channel storm positivity bound (`0 < backlog channelStormRaw t`).** -/
theorem condMeasure_channelStorm_pos_le (θ_s : StaticHyperSpace H R)
    {xi_lo xi_hi lam_hi T₁ A scale h z_m z_ld z₁ z₂ z₃ z₄ : ℝ} {t : Time}
    (hxi_lo : xi_lo ≤ staticXiCh θ_s) (hxi_hi : staticXiCh θ_s ≤ xi_hi)
    (hlam_hi : staticChSwRate θ_s ≤ lam_hi)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (channelStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)))
    (hh : 0 < h) (hA_lt : A < h) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : (scale * ((1 / 4 : ℝ) * Real.exp (-5 + (9 / 5 : ℝ) * xi_hi)))
      * Real.exp ((2 / 5 : ℝ) * z_ld) ≤ 1 / 64)
    (haM4 : 8 / 7 * (((7 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ A - h / scale) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        0 < backlog (channelStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)) t}
      ≤ ENNReal.ofReal (channelStormPosUB xi_lo xi_hi lam_hi T₁ A scale h
          z_m z_ld z₁ z₂ z₃ z₄) := by
  let θ_of : DynHyperSpace H R → HyperPaths H R := hyperOf θ_s
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.chRegimeParam 2 m, rfl⟩ ∨ c = ⟨.chRegimeParam 3 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.chRegimeParam 0 m, rfl⟩
  classical
  have hsw_not_Pm : ¬ P_m ⟨.swChannelCells, rfl⟩ := by
    rintro ⟨m, h1 | h2⟩
    · exact absurd (congrArg Subtype.val h1) (by simp)
    · exact absurd (congrArg Subtype.val h2) (by simp)
  have hsw_not_Pld : ¬ P_ld ⟨.swChannelCells, rfl⟩ := by
    rintro ⟨m, h1⟩; exact absurd (congrArg Subtype.val h1) (by simp)
  have hz2_Pm : ∀ m : ℤ, P_m ⟨.chRegimeParam 2 m, rfl⟩ := fun m => ⟨m, Or.inl rfl⟩
  have hz3_Pm : ∀ m : ℤ, P_m ⟨.chRegimeParam 3 m, rfl⟩ := fun m => ⟨m, Or.inr rfl⟩
  have hz2_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.chRegimeParam 2 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.chRegimeParam.injEq] at this
  have hz3_not_Pld : ∀ m : ℤ, ¬ P_ld ⟨.chRegimeParam 3 m, rfl⟩ := fun m ⟨m', h'⟩ => by
    have := congrArg Subtype.val h'; simp [HyperCoord.chRegimeParam.injEq] at this
  have hz0_Pld : ∀ m : ℤ, P_ld ⟨.chRegimeParam 0 m, rfl⟩ := fun m => ⟨m, rfl⟩
  have hind_ch : iIndepFun (fun (k : Fin 2 × ℤ) (ω : DynSpace H R) =>
      if k.1 = 0 then ω (.chStormCells 0 k.2) else ω (.chStormCells 1 k.2))
      (dynMeasure (H := H) (R := R)) :=
    iIndepFun_dynCells_pair_slice (idx := fun ph m => .chStormCells ph m)
      (fun _ _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
  have hlam_nn : 0 ≤ staticChSwRate θ_s := (PathSample.logNorm_pos _ _ _).le
  set c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-5 + (9 / 5 : ℝ) * xi_hi)
  set c_m_lo : ℝ := (9 / 200 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_lo)
  set c_m : ℝ := (7 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi)
  set M_bar : ℝ := (79 / 200 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi + 2 / 25)
  let chLoad : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
    (1 / 4 : ℝ) * sigmoid ((-6 + (9 / 5) * PathSample.xiCh (θ_of θ_d)
        + (2 / 5) * θ_of θ_d (.chRegimeParam 0 m))
      + sigmoid ((1 / 2) * θ_of θ_d (.chRegimeParam 1 m))
        * Real.tanh (PathSample.chGP (θ_of θ_d) u))
  let chD₁ : DynHyperSpace H R → ℤ → ℝ := fun θ_d m =>
    PathSample.logNorm (Real.log (45 / 1000) + (2 / 5) * PathSample.xiCh (θ_of θ_d)) (2 / 5)
      (θ_of θ_d (.chRegimeParam 2 m))
  let chD₂ : DynHyperSpace H R → ℤ → ℝ := fun θ_d m =>
    PathSample.logNorm (Real.log (350 / 1000) + (2 / 5) * PathSample.xiCh (θ_of θ_d)) (2 / 5)
      (θ_of θ_d (.chRegimeParam 3 m))
  let chW : DynHyperSpace H R → ℤ → ℝ := fun θ_d m =>
    sigmoid (3 / 2 - (1 / 3) * PathSample.xiCh (θ_of θ_d)
      + (1 / 2) * θ_of θ_d (.chRegimeParam 4 m))
  have hmain := condMeasure_twoPhase_all_pos_le (H := H) (R := R)
    (swCells := fun θ_d => θ_d ⟨.swChannelCells, rfl⟩)
    (mp_dynHyper_coord ⟨.swChannelCells, rfl⟩)
    (sw := fun θ_d => pausedPath (θ_d ⟨.swChannelCells, rfl⟩)) (fun _ => rfl) hlam_nn
    (load := chLoad) (w := chW) (mean₁ := chD₁) (mean₂ := chD₂)
    (fun θ_d m => by
      dsimp only [chLoad]
      have hgp : Continuous fun u : Time => PathSample.chGP (θ_of θ_d) u :=
        (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
      have hsig : Continuous sigmoid := by
        unfold sigmoid
        exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
          fun x => (add_pos zero_lt_one (Real.exp_pos (-x))).ne'
      exact continuous_const.mul (hsig.comp (continuous_const.add
        (continuous_const.mul (StreamingWorld.continuous_tanh.comp hgp)))))
    (fun m => by
      dsimp only [chLoad]
      let τ : ℝ := PathSample.logNorm (Real.log 120) (3 / 5) (θ_s ⟨.chModTimeG, rfl⟩)
      have hgp : Measurable fun p : DynHyperSpace H R × Time => PathSample.chGP (θ_of p.1) p.2 := by
        have heq : (fun p : DynHyperSpace H R × Time => PathSample.chGP (θ_of p.1) p.2)
            = fun p => stationaryPath 1 1 (p.1 ⟨.chModGP, rfl⟩) (p.2 / τ) := funext fun _ => rfl
        rw [heq]
        have hfst : Measurable fun p : DynHyperSpace H R × Time => p.1 ⟨.chModGP, rfl⟩ :=
          (measurable_pi_apply (⟨HyperCoord.chModGP, rfl⟩ : DynHyperCoord H R)).comp
            measurable_fst
        exact (measurable_stationaryPath_uncurry 1 1).comp (hfst.prodMk (measurable_snd.div_const τ))
      have harg : Measurable fun p : DynHyperSpace H R × Time =>
          (-6 + (9 / 5) * staticXiCh θ_s + (2 / 5) * p.1 ⟨.chRegimeParam 0 m, rfl⟩)
            + sigmoid ((1 / 2) * p.1 ⟨.chRegimeParam 1 m, rfl⟩)
              * Real.tanh (PathSample.chGP (θ_of p.1) p.2) :=
        (measurable_const.add (measurable_const.mul
          ((measurable_pi_apply (⟨HyperCoord.chRegimeParam 0 m, rfl⟩ : DynHyperCoord H R)).comp
            measurable_fst))).add
          ((measurable_sigmoid.comp (measurable_const.mul
            ((measurable_pi_apply (⟨HyperCoord.chRegimeParam 1 m, rfl⟩ : DynHyperCoord H R)).comp
              measurable_fst))).mul (StreamingWorld.continuous_tanh.measurable.comp hgp))
      exact measurable_const.mul (measurable_sigmoid.comp harg))
    (fun m => measurable_sigmoid.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        3 / 2 - (1 / 3) * staticXiCh θ_s + (1 / 2) * θ_d ⟨.chRegimeParam 4 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.chRegimeParam 4 m, rfl⟩ : DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (45 / 1000) + (2 / 5) * staticXiCh θ_s + (2 / 5) * θ_d ⟨.chRegimeParam 2 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.chRegimeParam 2 m, rfl⟩ : DynHyperCoord H R)))))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (350 / 1000) + (2 / 5) * staticXiCh θ_s + (2 / 5) * θ_d ⟨.chRegimeParam 3 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (measurable_pi_apply (⟨HyperCoord.chRegimeParam 3 m, rfl⟩ : DynHyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (ρ_unif := 1 / 4) (M_bar := M_bar) (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun _ _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
    (fun θ_d m u => by
      dsimp only [chLoad]
      have h1 := sigmoid_lt_one
        ((-6 + (9 / 5) * PathSample.xiCh (θ_of θ_d) + (2 / 5) * θ_of θ_d (.chRegimeParam 0 m))
          + sigmoid ((1 / 2) * θ_of θ_d (.chRegimeParam 1 m))
            * Real.tanh (PathSample.chGP (θ_of θ_d) u))
      linarith)
    (cell₁ := fun ω m => ω (.chStormCells 0 m))
    (cell₂ := fun ω m => ω (.chStormCells 1 m))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 0 m))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 1 m))
    hind_ch
    (fun m => hasLaw_dynCoord_eval (.chStormCells 0 m))
    (fun m => hasLaw_dynCoord_eval (.chStormCells 1 m))
    (Z_ld := fun θ_d m => θ_d ⟨.chRegimeParam 0 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.chRegimeParam 2 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.chRegimeParam 3 m, rfl⟩)
    (c_ld := c_ld) (σ_ld := 2 / 5) (c_m_lo := c_m_lo) (c_m := c_m) (σ_m := 2 / 5)
    (by dsimp only [c_ld]; positivity) (by norm_num)
    (by dsimp only [c_m_lo]; positivity) (by dsimp only [c_m]; positivity) (by norm_num)
    (fun θ_d m u => by
      dsimp only [chLoad, c_ld]
      refine (mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by norm_num)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_of θ_d (.chRegimeParam 1 m)) (PathSample.chGP (θ_of θ_d) u)
      have hxi : PathSample.xiCh (θ_of θ_d) ≤ xi_hi := hxi_hi
      have hz0 : θ_of θ_d (.chRegimeParam 0 m) = θ_d ⟨.chRegimeParam 0 m, rfl⟩ := rfl
      rw [hz0]; linarith)
    (fun θ_d m => by
      constructor
      · dsimp only [chD₁, c_m_lo]; unfold PathSample.logNorm
        rw [show (9 / 200 : ℝ) = Real.exp (Real.log (45 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hxi : xi_lo ≤ PathSample.xiCh (θ_of θ_d) := hxi_lo
        have hz2 : θ_of θ_d (.chRegimeParam 2 m) = θ_d ⟨.chRegimeParam 2 m, rfl⟩ := rfl
        rw [hz2]; exact Real.exp_le_exp.mpr (by linarith)
      · dsimp only [chD₂, c_m_lo]; unfold PathSample.logNorm
        rw [show (9 / 200 : ℝ) = Real.exp (Real.log (45 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hlog : Real.log (45 / 1000 : ℝ) ≤ Real.log (350 / 1000) :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hxi : xi_lo ≤ PathSample.xiCh (θ_of θ_d) := hxi_lo
        have hz3 : θ_of θ_d (.chRegimeParam 3 m) = θ_d ⟨.chRegimeParam 3 m, rfl⟩ := rfl
        rw [hz3]; exact Real.exp_le_exp.mpr (by linarith))
    (fun θ_d m => by
      constructor
      · dsimp only [chD₁, c_m]; unfold PathSample.logNorm
        rw [show (7 / 20 : ℝ) = Real.exp (Real.log (350 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hlog : Real.log (45 / 1000 : ℝ) ≤ Real.log (350 / 1000) :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hxi : PathSample.xiCh (θ_of θ_d) ≤ xi_hi := hxi_hi
        have hz2 : θ_of θ_d (.chRegimeParam 2 m) = θ_d ⟨.chRegimeParam 2 m, rfl⟩ := rfl
        rw [hz2]; exact Real.exp_le_exp.mpr (by linarith)
      · dsimp only [chD₂, c_m]; unfold PathSample.logNorm
        rw [show (7 / 20 : ℝ) = Real.exp (Real.log (350 / 1000)) from by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
        have hxi : PathSample.xiCh (θ_of θ_d) ≤ xi_hi := hxi_hi
        have hz3 : θ_of θ_d (.chRegimeParam 3 m) = θ_d ⟨.chRegimeParam 3 m, rfl⟩ := rfl
        rw [hz3]; exact Real.exp_le_exp.mpr (by linarith))
    P_m
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swChannelCells, rfl⟩ hsw_not_Pm u u' v))
    (fun m u v v' => by
      have h2 := splitPiEquiv_symm_yes ⟨.chRegimeParam 2 m, rfl⟩ (hz2_Pm m) u v v'
      have h3 := splitPiEquiv_symm_yes ⟨.chRegimeParam 3 m, rfl⟩ (hz3_Pm m) u v v'
      dsimp only [chD₁, chD₂]; unfold PathSample.logNorm
      change Real.exp (Real.log (45 / 1000) + 2 / 5 * staticXiCh θ_s
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.chRegimeParam 2 m, rfl⟩)
        + Real.exp (Real.log (350 / 1000) + 2 / 5 * staticXiCh θ_s
          + 2 / 5 * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.chRegimeParam 3 m, rfl⟩) = _
      rw [h2, h3]; rfl)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.chRegimeParam 2 m, rfl⟩ (hz2_Pm m) u v v')
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.chRegimeParam 3 m, rfl⟩ (hz3_Pm m) u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (chD₁ θ_d m + chD₂ θ_d m)
            ≤ ENNReal.ofReal (
                ((45 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.chRegimeParam 2 m, rfl⟩)
                + ((350 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
                  * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.chRegimeParam 3 m, rfl⟩)) := fun θ_d => by
        refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
        · dsimp only [chD₁]; unfold PathSample.logNorm
          rw [show ((45 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
                * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.chRegimeParam 2 m, rfl⟩)
              = Real.exp (Real.log (45 / 1000) + (2 / 5 : ℝ) * xi_hi
                  + (2 / 5 : ℝ) * θ_d ⟨.chRegimeParam 2 m, rfl⟩) from by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
          have hxi : PathSample.xiCh (θ_of θ_d) ≤ xi_hi := hxi_hi
          have hz2 : θ_of θ_d (.chRegimeParam 2 m) = θ_d ⟨.chRegimeParam 2 m, rfl⟩ := rfl
          rw [hz2]; exact Real.exp_le_exp.mpr (by linarith)
        · dsimp only [chD₂]; unfold PathSample.logNorm
          rw [show ((350 / 1000 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
                * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.chRegimeParam 3 m, rfl⟩)
              = Real.exp (Real.log (350 / 1000) + (2 / 5 : ℝ) * xi_hi
                  + (2 / 5 : ℝ) * θ_d ⟨.chRegimeParam 3 m, rfl⟩) from by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]]
          have hxi : PathSample.xiCh (θ_of θ_d) ≤ xi_hi := hxi_hi
          have hz3 : θ_of θ_d (.chRegimeParam 3 m) = θ_d ⟨.chRegimeParam 3 m, rfl⟩ := rfl
          rw [hz3]; exact Real.exp_le_exp.mpr (by linarith)
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (mp_dynHyper_coord ⟨.chRegimeParam 2 m, rfl⟩)
        (mp_dynHyper_coord ⟨.chRegimeParam 3 m, rfl⟩)
        (by positivity) (by positivity)).trans_eq ?_
      congr 1; dsimp only [M_bar]
      rw [show ((2 / 5 : ℝ) ^ 2 / 2) = (2 / 25 : ℝ) by norm_num, Real.exp_add]; ring)
    (fun m => mp_dynHyper_coord ⟨.chRegimeParam 2 m, rfl⟩)
    (fun m => mp_dynHyper_coord ⟨.chRegimeParam 3 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath
      (splitPiEquiv_symm_not ⟨.swChannelCells, rfl⟩ hsw_not_Pld u u' v))
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.chRegimeParam 2 m, rfl⟩ (hz2_not_Pld m) u u' v)
    (fun m u v u' =>
      splitPiEquiv_symm_not ⟨.chRegimeParam 3 m, rfl⟩ (hz3_not_Pld m) u u' v)
    (fun m u v v' => splitPiEquiv_symm_yes ⟨.chRegimeParam 0 m, rfl⟩ (hz0_Pld m) u v v')
    (fun m => mp_dynHyper_coord ⟨.chRegimeParam 0 m, rfl⟩)
    (t₀ := t - h) (N := 1) (k := 1) hh le_rfl (by simpa using hA_lt) hT₁ hscale
    hzm hzld hz1 hz12 hz23 hz34 hρ64 (by simpa using haM4)
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        0 < backlog (channelStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)) t} :
        Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      {q : DynHyperSpace H R × DynSpace H R |
        Tame (channelStormRaw (θ_of q.1) (extractDyn q.2))
          ∧ ∀ idx ∈ Finset.range 1,
              0 < backlog (channelStormRaw (θ_of q.1) (extractDyn q.2))
                    (t - h + ((idx + 1 : ℕ) : ℝ) * h)} := by
    filter_upwards [htame] with q hq hpos
    rw [hyperOf_eq θ_s q] at hq hpos
    refine ⟨hq, fun idx hidx => ?_⟩
    have h0 : idx = 0 := by simpa using hidx
    subst h0; simpa using hpos
  refine (measure_mono_ae hae).trans (hmain.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  unfold channelStormPosUB
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hM4_pos : 0 < c_m * Real.exp ((2 / 5 : ℝ) * z₄) := mul_pos (by dsimp only [c_m]; positivity)
    (Real.exp_pos _)
  have h1 : staticChSwRate θ_s * h ≤ lam_hi * h := mul_le_mul_of_nonneg_right hlam_hi hh.le
  have h2 : staticChSwRate θ_s * (T₁ + h + scale * (c_m * Real.exp ((2 / 5 : ℝ) * z₄)))
      ≤ lam_hi * (T₁ + h + scale * (c_m * Real.exp ((2 / 5 : ℝ) * z₄))) :=
    mul_le_mul_of_nonneg_right hlam_hi (by nlinarith)
  simp only [Nat.cast_one, one_mul, pow_one, Nat.factorial_one, div_one]
  dsimp only [c_ld, c_m_lo, c_m, M_bar] at h2 ⊢
  linarith

end ConcreteUnifiedCoxTails

end Unisono.Solutions.Adaptive.Unified
