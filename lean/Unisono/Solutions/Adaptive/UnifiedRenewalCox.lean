/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedFullPriorCoxTail
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel
public import Unisono.Solutions.Adaptive.RunArqDrainRunCore

/-!
# Tight Renewal-Reward Cramér–Lundberg Cox Bounds & Prior Integration (`UnifiedRenewalCox`)

Directly eliminates the macro-cell saturation (`m_all = 0.46`) of the legacy proof stack by
proving the Pollaczek–Khinchine `mh2Tail` renewal-reward backlog bound (with leading load factor
`ρ` and zero `ρ ≤ 1/64` or `h ≥ (8/7) M` cutoff), the `mh2CrossingRate` upward-crossing rate
bound, and closed-form Gaussian/Log-Normal integration for regime-switched 2-phase
hyperexponential Cox processes (`switchedCox`) on `UnifiedWorld`:

1. **Section 1 (`TwoPhaseEpisodeSuperposition`):** scales `unitExp` to `expMeasure (1 / m)`,
   constructs the exact homogeneous 2-phase `EpisodeProcess` from two independent `cellsLaw 1
   unitExp` processes via `pauseLaw_twoPhase_eq_conv`, and proves the clean rational-tilt validity
   bound `twoPhase_longer_le_mh2Tail`:
   `e.longer (fun x => exp (-x)) h ≤ (c / (c - 1)) * ρ * exp (-(1 - c * ρ) * h / max m₁ m₂)`
   for every `c > 1` with `c * ρ < 1` and every `h ≥ 0`.
2. **Section 2 (`SingleRegimeDomination`):** pathwise domination of any single-regime
   `switchedCoxRaw` window `[t₀, t₁]` by a shifted homogeneous 2-phase `EpisodeProcess`, yielding
   the sharp Pollaczek–Khinchine tail `switchedCoxRaw_singleRegime_windowBacklog_gt_le` and the
   upward-crossing rate bound `episodeProcess_upcrossing_le`.
3. **Section 3 (`FullSwitchedRenewal`):** lifts single-regime domination across arbitrary regime
   switches via the exact Lindley window dichotomy `backlog_gt_imp_window_or_inc_or_past`,
   combining `switchedCoxRaw_singleRegime_windowBacklog_gt_le`, `switchedCoxRaw_sub_chernoff_le`,
   and `switchedCox_backlog_gt_hybrid_le` with zero saturation for all `h ≥ 0` and all `ρ < 1/2`.
4. **Section 4 (`GaussianIntegration`):** closed-form Gaussian/Log-Normal expectation bounds
   (`lintegral_min_one_mul_exp_gaussianReal_le`) avoiding 3D Abel tables.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog hasLaw_pausedPath_sub hasIndepIncrements_pausedPath charFun_pauseLaw
  pauseLaw_univ)
open Unisono.Spec.StreamingWorld (backlog_nonneg)
open Unisono.Solutions.Optimal.V2
  (EpisodeProcess TwoPhaseEpisodes SubExpLaw backlogM backlogM_eq backlogM_add_le backlogM_nonneg
   ae_tame_of_subExp expMeasure_Ioi expMeasure_subExp indepFun_backlogM_increment
   measure_backlogM_gt_le_of_subExp pauseLaw_lintegral_exp_le)
open Unisono.Solutions.Adaptive.Unified
  (windowBacklog windowBacklog_nonneg backlog_le_of_increment_le_at
   switchedCox_backlog_gt_hybrid_le switchedCoxRaw_sub_eq_sum_tail
   switchedCoxRaw_sub_chernoff_le sum_mean_mul_regimeCumIntensity_le_Icc)
open Unisono.Solutions.Adaptive (pauseLaw_twoPhase_eq_conv)

/-! ## Section 1: Scaling `unitExp` & Two-Phase `EpisodeProcess` Superposition -/

section TwoPhaseEpisodeSuperposition

/-- Scaling `unitExp = expMeasure 1` by `m > 0` yields `expMeasure (1 / m)`. -/
theorem map_mul_unitExp_eq_expMeasure {m : ℝ} (hm : 0 < m) :
    unitExp.map (fun x : ℝ => m * x) = expMeasure (1 / m) := by
  have hm_meas : Measurable (fun x : ℝ => m * x) := measurable_const.mul measurable_id
  have h1pos : (0 : ℝ) < 1 / m := one_div_pos.mpr hm
  have : IsProbabilityMeasure (unitExp.map (fun x : ℝ => m * x)) :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (expMeasure (1 / m)) := isProbabilityMeasure_expMeasure h1pos
  refine Measure.ext_of_Iic _ _ fun x => ?_
  have hIic : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Iic x) = 1 - μ (Set.Ioi x) := by
    intro μ _
    rw [show Set.Iic x = (Set.Ioi x)ᶜ from Set.compl_Ioi.symm,
      prob_compl_eq_one_sub measurableSet_Ioi]
  rw [hIic, hIic, Measure.map_apply hm_meas measurableSet_Ioi]
  congr 1
  have hpre : (fun y : ℝ => m * y) ⁻¹' Set.Ioi x = Set.Ioi (x / m) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ioi]; exact (div_lt_iff₀' hm).symm
  rw [hpre]
  by_cases hx : 0 ≤ x
  · have hxm : 0 ≤ x / m := div_nonneg hx hm.le
    rw [expMeasure_Ioi zero_lt_one hxm, expMeasure_Ioi h1pos hx]
    congr 2; ring
  · have hxn : x < 0 := not_le.mp hx
    have hxm : x / m < 0 := div_neg_of_neg_of_pos hxn hm
    have hsub1 : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (x / m) := fun y hy => hxm.trans hy
    have hsub2 : Set.Ioi (0 : ℝ) ⊆ Set.Ioi x := fun y hy => hxn.trans hy
    have hu1 : unitExp (Set.Ioi (0 : ℝ)) = 1 := by
      rw [expMeasure_Ioi zero_lt_one le_rfl]; simp
    have hu2 : expMeasure (1 / m) (Set.Ioi (0 : ℝ)) = 1 := by
      rw [expMeasure_Ioi h1pos le_rfl]; simp
    have hle1 : unitExp (Set.Ioi (x / m)) = 1 :=
      le_antisymm prob_le_one (hu1 ▸ measure_mono hsub1)
    have hle2 : expMeasure (1 / m) (Set.Ioi x) = 1 :=
      le_antisymm prob_le_one (hu2 ▸ measure_mono hsub2)
    rw [hle1, hle2]

/-- Scaling any compound-Poisson law `pauseLaw c F` by `m : ℝ` scales the jump law `F`. -/
theorem map_mul_pauseLaw (c : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F] (m : ℝ) :
    (pauseLaw c F).map (fun x : ℝ => m * x) = pauseLaw c (F.map (fun x : ℝ => m * x)) := by
  have hm_meas : Measurable (fun x : ℝ => m * x) := measurable_const.mul measurable_id
  have : IsProbabilityMeasure (F.map (fun x : ℝ => m * x)) :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (pauseLaw c F) := ⟨pauseLaw_univ c F⟩
  have : IsProbabilityMeasure ((pauseLaw c F).map (fun x : ℝ => m * x)) :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (pauseLaw c (F.map (fun x : ℝ => m * x))) :=
    ⟨pauseLaw_univ c _⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hcf_map : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      charFun (μ.map (fun x : ℝ => m * x)) t = charFun μ (m * t) := fun μ _ => by
    rw [charFun_apply_real, charFun_apply_real,
      integral_map hm_meas.aemeasurable (by fun_prop : Continuous fun x : ℝ =>
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
    congr 1; funext x; congr 1; push_cast; ring
  rw [hcf_map (pauseLaw c F), charFun_pauseLaw, charFun_pauseLaw, hcf_map F]

/-- Two mutually independent sequences of mutually independent real random variables have mutually
independent pointwise sums. -/
private theorem iIndepFun_add_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hXm : ∀ j, AEMeasurable (X j) P) (hYm : ∀ j, AEMeasurable (Y j) P)
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω j => X j ω) (fun ω j => Y j ω) P) :
    iIndepFun (fun j ω => X j ω + Y j ω) P := by
  -- First establish joint `iIndepFun` over `Σ _ : Fin n, Fin 2`
  let Z : (Σ _ : Fin n, Fin 2) → Ω → ℝ := fun p ω => if p.2 = 0 then X p.1 ω else Y p.1 ω
  have hZm : ∀ p, AEMeasurable (Z p) P := fun ⟨j, b⟩ => by
    fin_cases b; exacts [hXm j, hYm j]
  have hZ : iIndepFun Z P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let S₀ : Finset (Fin n) := (S.filter fun p => p.2 = 0).image Sigma.fst
    let S₁ : Finset (Fin n) := (S.filter fun p => p.2 = 1).image Sigma.fst
    have hmem₀ : ∀ {j}, j ∈ S₀ → (⟨j, (0 : Fin 2)⟩ : Σ _ : Fin n, Fin 2) ∈ S := fun {j} hj => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      have hp2 : p.2 = 0 := (Finset.mem_filter.mp hp).2
      rw [show (⟨p.1, (0 : Fin 2)⟩ : Σ _ : Fin n, Fin 2) = p from
        Sigma.ext rfl (heq_of_eq hp2.symm)]
      exact (Finset.mem_filter.mp hp).1
    have hmem₁ : ∀ {j}, j ∈ S₁ → (⟨j, (1 : Fin 2)⟩ : Σ _ : Fin n, Fin 2) ∈ S := fun {j} hj => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      have hp2 : p.2 = 1 := (Finset.mem_filter.mp hp).2
      rw [show (⟨p.1, (1 : Fin 2)⟩ : Σ _ : Fin n, Fin 2) = p from
        Sigma.ext rfl (heq_of_eq hp2.symm)]
      exact (Finset.mem_filter.mp hp).1
    let A₀ : Set (Fin n → ℝ) := ⋂ j ∈ S₀, Function.eval j ⁻¹' sets ⟨j, 0⟩
    let A₁ : Set (Fin n → ℝ) := ⋂ j ∈ S₁, Function.eval j ⁻¹' sets ⟨j, 1⟩
    have hA₀ : MeasurableSet A₀ :=
      MeasurableSet.biInter S₀.countable_toSet fun j hj =>
        (measurable_pi_apply j) (hsets ⟨j, 0⟩ (hmem₀ hj))
    have hA₁ : MeasurableSet A₁ :=
      MeasurableSet.biInter S₁.countable_toSet fun j hj =>
        (measurable_pi_apply j) (hsets ⟨j, 1⟩ (hmem₁ hj))
    have hsplit : (⋂ p ∈ S, Z p ⁻¹' sets p)
        = (fun ω j => X j ω) ⁻¹' A₀ ∩ (fun ω j => Y j ω) ⁻¹' A₁ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, A₀, A₁, Function.eval]
      constructor
      · intro h
        exact ⟨fun j hj => by simpa [Z] using h ⟨j, 0⟩ (hmem₀ hj),
          fun j hj => by simpa [Z] using h ⟨j, 1⟩ (hmem₁ hj)⟩
      · rintro ⟨h0, h1⟩ ⟨j, b⟩ hp
        fin_cases b
        · have hj : j ∈ S₀ := Finset.mem_image.mpr
            ⟨⟨j, 0⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
          simpa [Z] using h0 j hj
        · have hj : j ∈ S₁ := Finset.mem_image.mpr
            ⟨⟨j, 1⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
          simpa [Z] using h1 j hj
    rw [hsplit, hXY.measure_inter_preimage_eq_mul A₀ A₁ hA₀ hA₁]
    have hp₀ : P ((fun ω j => X j ω) ⁻¹' A₀) = ∏ j ∈ S₀, P (X j ⁻¹' sets ⟨j, 0⟩) := by
      have heq : (fun ω j => X j ω) ⁻¹' A₀ = ⋂ j ∈ S₀, X j ⁻¹' sets ⟨j, 0⟩ := by ext ω; simp [A₀]
      rw [heq]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX) S₀ fun j hj =>
        hsets ⟨j, 0⟩ (hmem₀ hj)
    have hp₁ : P ((fun ω j => Y j ω) ⁻¹' A₁) = ∏ j ∈ S₁, P (Y j ⁻¹' sets ⟨j, 1⟩) := by
      have heq : (fun ω j => Y j ω) ⁻¹' A₁ = ⋂ j ∈ S₁, Y j ⁻¹' sets ⟨j, 1⟩ := by ext ω; simp [A₁]
      rw [heq]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY) S₁ fun j hj =>
        hsets ⟨j, 1⟩ (hmem₁ hj)
    rw [hp₀, hp₁]
    have hdisj : Disjoint (S.filter fun p => p.2 = 0) (S.filter fun p => p.2 = 1) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1
    have hunion : S = (S.filter fun p => p.2 = 0) ∪ (S.filter fun p => p.2 = 1) := by
      ext ⟨j, b⟩; fin_cases b <;> simp
    conv_rhs => rw [hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_nbij (fun j => (⟨j, (0 : Fin 2)⟩ : Σ _ : Fin n, Fin 2))
        (fun j hj => Finset.mem_filter.mpr ⟨hmem₀ hj, rfl⟩)
        (fun _ _ _ _ heq => congrArg Sigma.fst heq)
        (fun p hp => ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
          Sigma.ext rfl (heq_of_eq (Finset.mem_filter.mp hp).2.symm)⟩)
        (fun j _ => by simp [Z])
    · refine Finset.prod_nbij (fun j => (⟨j, (1 : Fin 2)⟩ : Σ _ : Fin n, Fin 2))
        (fun j hj => Finset.mem_filter.mpr ⟨hmem₁ hj, rfl⟩)
        (fun _ _ _ _ heq => congrArg Sigma.fst heq)
        (fun p hp => ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
          Sigma.ext rfl (heq_of_eq (Finset.mem_filter.mp hp).2.symm)⟩)
        (fun j _ => by simp [Z])
  -- Group each pair `{⟨j, 0⟩, ⟨j, 1⟩}` via `Measure.infinitePi_map_piCurry`
  have hpair_ind : iIndepFun (fun (j : Fin n) ω (b : Fin 2) => Z ⟨j, b⟩ ω) P := by
    have hm_pair : ∀ j, AEMeasurable (fun ω (b : Fin 2) => Z ⟨j, b⟩ ω) P := fun j =>
      aemeasurable_pi_iff.mpr fun b => hZm ⟨j, b⟩
    have hZ_aem : AEMeasurable (fun ω (p : Σ _ : Fin n, Fin 2) => Z p ω) P :=
      aemeasurable_pi_iff.mpr hZm
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hm_pair]
    have hlaw := (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hZm).mp hZ
    have hinner : ∀ j : Fin n, P.map (fun ω (b : Fin 2) => Z ⟨j, b⟩ ω)
        = Measure.infinitePi fun b : Fin 2 => P.map (Z ⟨j, b⟩) := fun j =>
      (iIndepFun_iff_map_fun_eq_infinitePi_map₀' (fun b => hZm ⟨j, b⟩)).mp
        (hZ.precomp (g := fun b : Fin 2 => (⟨j, b⟩ : Σ _ : Fin n, Fin 2))
          fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    have hcurry : (fun ω (j : Fin n) (b : Fin 2) => Z ⟨j, b⟩ ω)
        = (MeasurableEquiv.piCurry (fun _ _ => ℝ))
            ∘ (fun ω (p : Σ _ : Fin n, Fin 2) => Z p ω) := rfl
    rw [hcurry, ← AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.piCurry (fun _ _ => ℝ)).measurable.aemeasurable hZ_aem, hlaw,
      Measure.infinitePi_map_piCurry (X := fun _ _ => ℝ) (fun j b => P.map (Z ⟨j, b⟩))]
    simp only [hinner]
  have hcomp := hpair_ind.comp (fun _ (v : Fin 2 → ℝ) => v 0 + v 1)
    (fun _ => (measurable_pi_apply 0).add (measurable_pi_apply 1))
  refine hcomp.congr fun j => ae_of_all _ fun ω => ?_
  simp [Z]

/-- Sum of two independent shifted & scaled `pausedPath` processes is an exact homogeneous
two-phase `EpisodeProcess` with `TwoPhaseEpisodes` parameters `(r₁ + r₂, r₁/(r₁+r₂), 1/m₁, 1/m₂)`.
-/
theorem episodeProcess_twoPhase_of_cells {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {c₁ c₂ : Ω → Cells}
    (hind : IndepFun c₁ c₂ μΩ)
    (hlaw₁ : HasLaw c₁ (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : HasLaw c₂ (cellsLaw 1 unitExp) μΩ)
    {m₁ m₂ r₁ r₂ a₁ a₂ t₁ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr_pos : 0 < r₁ + r₂) (tilt span : ℝ) :
    let e : TwoPhaseEpisodes :=
      { rate := r₁ + r₂
        weight := r₁ / (r₁ + r₂)
        rate₁ := 1 / m₁
        rate₂ := 1 / m₂
        tilt := tilt
        span := span }
    let Y : Ω → Time → ℝ := fun ω t =>
      m₁ * (pausedPath (c₁ ω) (a₁ + r₁ * (t - t₁)) - pausedPath (c₁ ω) (a₁ - r₁ * t₁))
      + m₂ * (pausedPath (c₂ ω) (a₂ + r₂ * (t - t₁)) - pausedPath (c₂ ω) (a₂ - r₂ * t₁))
    EpisodeProcess e.rate e.law Y μΩ := by
  intro e Y
  have : IsProbabilityMeasure (expMeasure (1 / m₁)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hm₁)
  have : IsProbabilityMeasure (expMeasure (1 / m₂)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hm₂)
  have hw0 : 0 ≤ e.weight := div_nonneg hr₁ hr_pos.le
  have hw1 : e.weight ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  have h1w : 1 - e.weight = r₂ / (r₁ + r₂) := by
    dsimp only [e]; field_simp [hr_pos.ne']; ring
  refine
    { prob := inferInstance
      rate_nonneg := hr_pos.le
      zero := fun ω => by dsimp only [Y]; simp [sub_eq_add_neg]
      monotone := fun ω s t hst => by
        dsimp only [Y]
        refine add_le_add
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (pausedPath_monotone (c₁ ω) ?_) _) hm₁.le)
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (pausedPath_monotone (c₂ ω) ?_) _) hm₂.le)
        · nlinarith
        · nlinarith
      rightContinuous := fun ω t => by
        dsimp only [Y]
        have hrc : ∀ (c : Cells) (a r : ℝ), 0 ≤ r →
            ContinuousWithinAt (fun s => pausedPath c (a + r * (s - t₁))) (Set.Ici t) t := by
          intro c a r hr
          have hmaps : Set.MapsTo (fun s => a + r * (s - t₁)) (Set.Ici t)
              (Set.Ici (a + r * (t - t₁))) := fun s hs => by
            simp only [Set.mem_Ici] at hs ⊢; nlinarith
          have hcont : ContinuousWithinAt (fun s => a + r * (s - t₁)) (Set.Ici t) t :=
            (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
              |>.continuousWithinAt
          exact (pausedPath_rightContinuous c _).comp hcont hmaps
        exact ((hrc (c₁ ω) a₁ r₁ hr₁).sub continuousWithinAt_const |>.const_mul m₁).add
          ((hrc (c₂ ω) a₂ r₂ hr₂).sub continuousWithinAt_const |>.const_mul m₂)
      increments := ?_
      law := ?_ }
  · intro n τ hτ
    let f₁ : Fin n → Cells → ℝ := fun j c =>
      m₁ * (pausedPath c (a₁ + r₁ * (τ j.succ - t₁))
        - pausedPath c (a₁ + r₁ * (τ j.castSucc - t₁)))
    let f₂ : Fin n → Cells → ℝ := fun j c =>
      m₂ * (pausedPath c (a₂ + r₂ * (τ j.succ - t₁))
        - pausedPath c (a₂ + r₂ * (τ j.castSucc - t₁)))
    have hf₁_m : ∀ j, Measurable (f₁ j) := fun j =>
      measurable_const.mul ((measurable_pausedPath _).sub (measurable_pausedPath _))
    have hf₂_m : ∀ j, Measurable (f₂ j) := fun j =>
      measurable_const.mul ((measurable_pausedPath _).sub (measurable_pausedPath _))
    have hτ₁ : Monotone (fun i => a₁ + r₁ * (τ i - t₁)) := fun i j hij => by
      have := hτ hij; nlinarith
    have hτ₂ : Monotone (fun i => a₂ + r₂ * (τ i - t₁)) := fun i j hij => by
      have := hτ hij; nlinarith
    have hpull : ∀ (c : Ω → Cells) (hl : HasLaw c (cellsLaw 1 unitExp) μΩ)
        (g : Fin n → Cells → ℝ) (hgm : ∀ j, Measurable (g j))
        (hgi : iIndepFun g (cellsLaw 1 unitExp)),
        iIndepFun (fun j ω => g j (c ω)) μΩ := fun c hl g hgm hgi => by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hgi ⊢
      intro U sets hsets
      have hpre : (⋂ i ∈ U, (fun ω => g i (c ω)) ⁻¹' sets i)
          = c ⁻¹' (⋂ i ∈ U, g i ⁻¹' sets i) := by ext ω; simp
      have hUm : MeasurableSet (⋂ i ∈ U, g i ⁻¹' sets i) :=
        MeasurableSet.biInter U.countable_toSet fun i hi => hgm i (hsets i hi)
      rw [hpre, ← Measure.map_apply_of_aemeasurable hl.aemeasurable hUm, hl.map_eq,
        hgi U fun i hi => hsets i hi]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable (hgm i (hsets i hi))]
      rfl
    have hi₁ : iIndepFun (fun j ω => f₁ j (c₁ ω)) μΩ :=
      hpull c₁ hlaw₁ f₁ hf₁_m
        (((hasIndepIncrements_pausedPath 1 unitExp unitExp_Iic_zero) n _ hτ₁).comp
          (fun _ x => m₁ * x) (fun _ => measurable_const.mul measurable_id))
    have hi₂ : iIndepFun (fun j ω => f₂ j (c₂ ω)) μΩ :=
      hpull c₂ hlaw₂ f₂ hf₂_m
        (((hasIndepIncrements_pausedPath 1 unitExp unitExp_Iic_zero) n _ hτ₂).comp
          (fun _ x => m₂ * x) (fun _ => measurable_const.mul measurable_id))
    have hpair : IndepFun (fun ω j => f₁ j (c₁ ω)) (fun ω j => f₂ j (c₂ ω)) μΩ :=
      hind.comp (measurable_pi_iff.mpr hf₁_m) (measurable_pi_iff.mpr hf₂_m)
    have hsum_eq : (fun j ω => Y ω (τ j.succ) - Y ω (τ j.castSucc))
        = fun j ω => f₁ j (c₁ ω) + f₂ j (c₂ ω) := by
      funext j ω; dsimp only [Y, f₁, f₂]; ring
    rw [hsum_eq]
    exact iIndepFun_add_of_indep
      (fun j => (hf₁_m j).comp_aemeasurable hlaw₁.aemeasurable)
      (fun j => (hf₂_m j).comp_aemeasurable hlaw₂.aemeasurable)
      hi₁ hi₂ hpair
  · intro s t hst
    have h1 : HasLaw (fun ω => m₁ * (pausedPath (c₁ ω) (a₁ + r₁ * (t - t₁))
        - pausedPath (c₁ ω) (a₁ + r₁ * (s - t₁))))
        (pauseLaw (Real.toNNReal (r₁ * (t - s))) (expMeasure (1 / m₁))) μΩ := by
      have hsub : a₁ + r₁ * (s - t₁) ≤ a₁ + r₁ * (t - t₁) := by nlinarith
      have hl := (hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hsub).comp hlaw₁
      rw [NNReal.coe_one, one_mul,
        show a₁ + r₁ * (t - t₁) - (a₁ + r₁ * (s - t₁)) = r₁ * (t - s) by ring] at hl
      have hm1 : Measurable (fun x : ℝ => m₁ * x) := measurable_const.mul measurable_id
      refine ⟨hm1.comp_aemeasurable hl.aemeasurable, ?_⟩
      change μΩ.map ((fun x : ℝ => m₁ * x)
        ∘ ((fun c => pausedPath c (a₁ + r₁ * (t - t₁)) - pausedPath c (a₁ + r₁ * (s - t₁)))
          ∘ c₁)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm1.aemeasurable hl.aemeasurable,
        hl.map_eq, map_mul_pauseLaw, map_mul_unitExp_eq_expMeasure hm₁]
    have h2 : HasLaw (fun ω => m₂ * (pausedPath (c₂ ω) (a₂ + r₂ * (t - t₁))
        - pausedPath (c₂ ω) (a₂ + r₂ * (s - t₁))))
        (pauseLaw (Real.toNNReal (r₂ * (t - s))) (expMeasure (1 / m₂))) μΩ := by
      have hsub : a₂ + r₂ * (s - t₁) ≤ a₂ + r₂ * (t - t₁) := by nlinarith
      have hl := (hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hsub).comp hlaw₂
      rw [NNReal.coe_one, one_mul,
        show a₂ + r₂ * (t - t₁) - (a₂ + r₂ * (s - t₁)) = r₂ * (t - s) by ring] at hl
      have hm2 : Measurable (fun x : ℝ => m₂ * x) := measurable_const.mul measurable_id
      refine ⟨hm2.comp_aemeasurable hl.aemeasurable, ?_⟩
      change μΩ.map ((fun x : ℝ => m₂ * x)
        ∘ ((fun c => pausedPath c (a₂ + r₂ * (t - t₁)) - pausedPath c (a₂ + r₂ * (s - t₁)))
          ∘ c₂)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm2.aemeasurable hl.aemeasurable,
        hl.map_eq, map_mul_pauseLaw, map_mul_unitExp_eq_expMeasure hm₂]
    have hind_st : IndepFun
        (fun ω => m₁ * (pausedPath (c₁ ω) (a₁ + r₁ * (t - t₁))
          - pausedPath (c₁ ω) (a₁ + r₁ * (s - t₁))))
        (fun ω => m₂ * (pausedPath (c₂ ω) (a₂ + r₂ * (t - t₁))
          - pausedPath (c₂ ω) (a₂ + r₂ * (s - t₁)))) μΩ :=
      hind.comp
        (measurable_const.mul ((measurable_pausedPath _).sub (measurable_pausedPath _)))
        (measurable_const.mul ((measurable_pausedPath _).sub (measurable_pausedPath _)))
    have hadd : HasLaw (fun ω =>
          m₁ * (pausedPath (c₁ ω) (a₁ + r₁ * (t - t₁))
            - pausedPath (c₁ ω) (a₁ + r₁ * (s - t₁)))
          + m₂ * (pausedPath (c₂ ω) (a₂ + r₂ * (t - t₁))
            - pausedPath (c₂ ω) (a₂ + r₂ * (s - t₁))))
        (pauseLaw (Real.toNNReal (r₁ * (t - s))) (expMeasure (1 / m₁))
          ∗ pauseLaw (Real.toNNReal (r₂ * (t - s))) (expMeasure (1 / m₂))) μΩ := by
      refine ⟨h1.aemeasurable.add h2.aemeasurable, ?_⟩
      change μΩ.map ((fun p : ℝ × ℝ => p.1 + p.2) ∘ fun ω => (_, _)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
        (h1.aemeasurable.prodMk h2.aemeasurable),
        hind_st.map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable,
        h1.map_eq, h2.map_eq]
      rfl
    have hrew : (fun ω => Y ω t - Y ω s)
        = fun ω =>
          m₁ * (pausedPath (c₁ ω) (a₁ + r₁ * (t - t₁))
            - pausedPath (c₁ ω) (a₁ + r₁ * (s - t₁)))
          + m₂ * (pausedPath (c₂ ω) (a₂ + r₂ * (t - t₁))
            - pausedPath (c₂ ω) (a₂ + r₂ * (s - t₁))) := by
      funext ω; dsimp only [Y]; ring
    rw [hrew]
    refine ⟨hadd.aemeasurable, hadd.map_eq.trans ?_⟩
    have hconv := pauseLaw_twoPhase_eq_conv (Real.toNNReal (e.rate * (t - s))) hw0 hw1
      (expMeasure (1 / m₁)) (expMeasure (1 / m₂))
    have hc1 : e.weight * (Real.toNNReal (e.rate * (t - s)) : ℝ) = r₁ * (t - s) := by
      rw [Real.coe_toNNReal _ (mul_nonneg hr_pos.le (sub_nonneg.mpr hst))]
      dsimp only [e]; field_simp [hr_pos.ne']
    have hc2 : (1 - e.weight) * (Real.toNNReal (e.rate * (t - s)) : ℝ) = r₂ * (t - s) := by
      rw [Real.coe_toNNReal _ (mul_nonneg hr_pos.le (sub_nonneg.mpr hst)), h1w]
      field_simp [hr_pos.ne']
    rw [hc1, hc2] at hconv
    exact hconv.symm

/-- **Rational-tilt Cramér–Lundberg validity & clean Pollaczek–Khinchine bound for any 2-phase
hyperexponential queue:** for ANY `m₁, m₂ > 0`, `r₁, r₂ ≥ 0`, `r₁ + r₂ > 0`, `ρ = m₁*r₁ + m₂*r₂`,
and ANY safety multiplier `cTilt > 1` with `cTilt * ρ < 1` (e.g., `cTilt = 2` for all `ρ < 1/2`,
`cTilt = 3/2` for all `ρ < 2/3`), the tilted `TwoPhaseEpisodes` is `Valid` AND satisfies
`e.longer (fun x => exp (-x)) h ≤ (cTilt / (cTilt - 1)) * ρ * exp (-(1 - cTilt * ρ) * h / max)`
for EVERY `h ≥ 0`! -/
theorem twoPhase_valid_and_longer_le {m₁ m₂ r₁ r₂ cTilt : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr_pos : 0 < r₁ + r₂)
    (hc : 1 < cTilt) (hstab : cTilt * (m₁ * r₁ + m₂ * r₂) < 1) :
    let ρ := m₁ * r₁ + m₂ * r₂
    let mMax := max m₁ m₂
    let e : TwoPhaseEpisodes :=
      { rate := r₁ + r₂
        weight := r₁ / (r₁ + r₂)
        rate₁ := 1 / m₁
        rate₂ := 1 / m₂
        tilt := (1 - cTilt * ρ) / mMax
        span := 0 }
    e.Valid ∧ ∀ h, 0 ≤ h →
      e.longer (fun x => Real.exp (-x)) h
        ≤ (cTilt / (cTilt - 1)) * ρ * Real.exp (-(1 - cTilt * ρ) * h / mMax) := by
  intro ρ mMax e
  have hmMax_pos : 0 < mMax := lt_max_of_lt_left hm₁
  have hρ_pos : 0 < ρ := by
    rcases lt_or_eq_of_le hr₁ with h1 | rfl
    · have : 0 < m₁ * r₁ := mul_pos hm₁ h1
      have : 0 ≤ m₂ * r₂ := mul_nonneg hm₂.le hr₂
      dsimp only [ρ]; linarith
    · have h2 : 0 < r₂ := by linarith
      dsimp only [ρ]; rw [mul_zero, zero_add]; exact mul_pos hm₂ h2
  have hw0 : 0 ≤ e.weight := div_nonneg hr₁ hr_pos.le
  have hw1 : e.weight ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  have h1w : 1 - e.weight = r₂ / (r₁ + r₂) := by
    dsimp only [e]; field_simp [hr_pos.ne']; ring
  have htilt_pos : 0 < e.tilt := div_pos (by linarith) hmMax_pos
  have htilt_mMax : e.tilt * mMax = 1 - cTilt * ρ := div_mul_cancel₀ _ hmMax_pos.ne'
  have htilt_lt₁ : e.tilt < e.rate₁ := by
    dsimp only [e]; rw [lt_div_iff₀ hm₁]
    have hle : (1 - cTilt * ρ) / mMax * m₁ ≤ (1 - cTilt * ρ) / mMax * mMax :=
      mul_le_mul_of_nonneg_left (le_max_left m₁ m₂) htilt_pos.le
    rw [div_mul_cancel₀ _ hmMax_pos.ne'] at hle
    nlinarith
  have htilt_lt₂ : e.tilt < e.rate₂ := by
    dsimp only [e]; rw [lt_div_iff₀ hm₂]
    have hle : (1 - cTilt * ρ) / mMax * m₂ ≤ (1 - cTilt * ρ) / mMax * mMax :=
      mul_le_mul_of_nonneg_left (le_max_right m₁ m₂) htilt_pos.le
    rw [div_mul_cancel₀ _ hmMax_pos.ne'] at hle
    nlinarith
  have hmean_eq : e.mean = ρ / (r₁ + r₂) := by
    dsimp only [TwoPhaseEpisodes.mean, e]
    rw [h1w]; field_simp [hr_pos.ne', hm₁.ne', hm₂.ne']; ring
  have hload_eq : e.load = ρ := by
    dsimp only [TwoPhaseEpisodes.load]; rw [hmean_eq]; dsimp only [e]
    exact mul_div_cancel₀ ρ hr_pos.ne'
  have hmgf_sub : e.mgf - 1 ≤ e.tilt * e.mean / (cTilt * ρ) := by
    have hd₁ : cTilt * ρ ≤ 1 - e.tilt * m₁ := by
      have : e.tilt * m₁ ≤ e.tilt * mMax := mul_le_mul_of_nonneg_left (le_max_left _ _) htilt_pos.le
      linarith [htilt_mMax]
    have hd₂ : cTilt * ρ ≤ 1 - e.tilt * m₂ := by
      have : e.tilt * m₂ ≤ e.tilt * mMax :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) htilt_pos.le
      linarith [htilt_mMax]
    have hcρ_pos : 0 < cTilt * ρ := mul_pos (by linarith) hρ_pos
    have h1_pos : 0 < 1 - e.tilt * m₁ := lt_of_lt_of_le hcρ_pos hd₁
    have h2_pos : 0 < 1 - e.tilt * m₂ := lt_of_lt_of_le hcρ_pos hd₂
    have ht1 : e.rate₁ / (e.rate₁ - e.tilt) - 1 = e.tilt * m₁ / (1 - e.tilt * m₁) := by
      have heq1 : e.rate₁ = 1 / m₁ := rfl
      have hsub1 : 1 / m₁ - e.tilt = (1 - e.tilt * m₁) / m₁ := by field_simp [hm₁.ne']
      have h1m : 1 - m₁ * e.tilt ≠ 0 := by linarith
      rw [heq1, hsub1]; field_simp [hm₁.ne', h1_pos.ne', h1m]; ring
    have ht2 : e.rate₂ / (e.rate₂ - e.tilt) - 1 = e.tilt * m₂ / (1 - e.tilt * m₂) := by
      have heq2 : e.rate₂ = 1 / m₂ := rfl
      have hsub2 : 1 / m₂ - e.tilt = (1 - e.tilt * m₂) / m₂ := by field_simp [hm₂.ne']
      have h2m : 1 - m₂ * e.tilt ≠ 0 := by linarith
      rw [heq2, hsub2]; field_simp [hm₂.ne', h2_pos.ne', h2m]; ring
    have hsplit : e.mgf - 1 = e.weight * (e.rate₁ / (e.rate₁ - e.tilt) - 1)
        + (1 - e.weight) * (e.rate₂ / (e.rate₂ - e.tilt) - 1) := by
      dsimp only [TwoPhaseEpisodes.mgf]; ring
    rw [hsplit, ht1, ht2]
    have hle1 : e.tilt * m₁ / (1 - e.tilt * m₁) ≤ e.tilt * m₁ / (cTilt * ρ) :=
      div_le_div_of_nonneg_left (mul_nonneg htilt_pos.le hm₁.le) hcρ_pos hd₁
    have hle2 : e.tilt * m₂ / (1 - e.tilt * m₂) ≤ e.tilt * m₂ / (cTilt * ρ) :=
      div_le_div_of_nonneg_left (mul_nonneg htilt_pos.le hm₂.le) hcρ_pos hd₂
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hle1 hw0)
      (mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr hw1))
    refine hsum.trans_eq ?_
    dsimp only [TwoPhaseEpisodes.mean, e]
    field_simp [hm₁.ne', hm₂.ne', hcρ_pos.ne']
  have hratio_le : e.ratio ≤ 1 / cTilt := by
    dsimp only [TwoPhaseEpisodes.ratio]
    rw [div_le_iff₀ htilt_pos]
    have h1 := mul_le_mul_of_nonneg_left hmgf_sub hr_pos.le
    refine h1.trans_eq ?_
    have hcρ_pos : 0 < cTilt * ρ := mul_pos (by linarith) hρ_pos
    have : e.rate * e.mean = ρ := hload_eq
    field_simp [hcρ_pos.ne', (show (0 : ℝ) < cTilt by linarith).ne']
    nlinarith [this]
  have hstable : e.rate * (e.mgf - 1) < e.tilt := by
    have hlt : e.ratio < 1 := lt_of_le_of_lt hratio_le ((div_lt_one (by linarith)).mpr hc)
    exact (div_lt_one htilt_pos).mp hlt
  have hvalid : e.Valid :=
    { rate_nonneg := hr_pos.le
      weight_nonneg := hw0
      weight_le_one := hw1
      tilt_pos := htilt_pos
      tilt_lt₁ := htilt_lt₁
      tilt_lt₂ := htilt_lt₂
      stable := hstable
      span_nonneg := le_rfl }
  refine ⟨hvalid, fun h hh => ?_⟩
  dsimp only [TwoPhaseEpisodes.longer]
  have hexp1 : Real.exp (-(e.rate₁ * h)) ≤ Real.exp (-(e.tilt * h)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right htilt_lt₁.le hh))
  have hexp2 : Real.exp (-(e.rate₂ * h)) ≤ Real.exp (-(e.tilt * h)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right htilt_lt₂.le hh))
  have hterm1 : e.rate * (e.weight / e.rate₁ * Real.exp (-(e.rate₁ * h))
      + (1 - e.weight) / e.rate₂ * Real.exp (-(e.rate₂ * h)))
      ≤ ρ * Real.exp (-(e.tilt * h)) := by
    have h1 := add_le_add
      (mul_le_mul_of_nonneg_left hexp1 (div_nonneg hw0 hvalid.rate₁_pos.le))
      (mul_le_mul_of_nonneg_left hexp2 (div_nonneg (sub_nonneg.mpr hw1) hvalid.rate₂_pos.le))
    have h2 := mul_le_mul_of_nonneg_left h1 hr_pos.le
    refine h2.trans_eq ?_
    have : e.rate * (e.weight / e.rate₁ + (1 - e.weight) / e.rate₂) = ρ := hload_eq
    rw [← add_mul, ← mul_assoc, this]
  have hrat_fac : e.ratio / (1 - e.ratio) ≤ 1 / (cTilt - 1) := by
    have h1r : 0 < 1 - e.ratio := sub_pos.mpr hvalid.ratio_lt_one
    have hc1 : 0 < cTilt - 1 := sub_pos.mpr hc
    rw [div_le_div_iff₀ h1r hc1]
    have hrc : e.ratio * cTilt ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hratio_le (show (0 : ℝ) ≤ cTilt by linarith)
      rwa [one_div_mul_cancel (show cTilt ≠ 0 by linarith)] at this
    linarith
  have hterm2 : e.load / (1 - e.ratio) * e.ratio * Real.exp (-(e.tilt * h))
      ≤ (1 / (cTilt - 1)) * ρ * Real.exp (-(e.tilt * h)) := by
    rw [hload_eq]
    have hrew : ρ / (1 - e.ratio) * e.ratio = (e.ratio / (1 - e.ratio)) * ρ := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat_fac hρ_pos.le)
      (Real.exp_pos _).le
  have hsum := add_le_add hterm1 hterm2
  refine hsum.trans_eq ?_
  have hc1 : (cTilt - 1 : ℝ) ≠ 0 := (sub_pos.mpr hc).ne'
  have hexp_eq : -(e.tilt * h) = -(1 - cTilt * ρ) * h / mMax := by
    dsimp only [e]; ring
  rw [hexp_eq]
  field_simp [hc1]
  ring

end TwoPhaseEpisodeSuperposition

/-! ## Section 2: Pathwise Single-Regime Domination & Upward Crossing Rate -/

section SingleRegimeDomination

/-- Pathwise finite-window domination: if `Y` is tame & monotone and dominates increments of `X`
ending at `t` over `[t - W, t]`, then `windowBacklog X W t ≤ backlog Y t`. -/
theorem windowBacklog_le_backlog_of_increment_le {X Y : Time → ℝ}
    (hYt : Tame Y) (hYm : Monotone Y) {W t : Time} (hW : 0 ≤ W)
    (hle : ∀ s, t - W ≤ s → s ≤ t → X t - X s ≤ Y t - Y s) :
    windowBacklog X W t ≤ backlog Y t :=
  csSup_le ⟨0, t, by linarith, le_rfl, by simp⟩ fun _ ⟨s, hlo, hhi, hx⟩ => by
    rw [hx]
    exact (sub_le_sub_right (hle s hlo hhi) (t - s)).trans
      (le_csSup (hYt.bddAbove hYm t) ⟨s, hhi, rfl⟩)

/-- **Pollaczek–Khinchine single-regime renewal tail for `switchedCoxRaw`
(`switchedCoxRaw_singleRegime_windowBacklog_gt_le`):**
for ANY fixed switching path `sw` and single-regime window `[t₀, t₁]`
(`regimeIdx sw lamSw t₀ = regimeIdx sw lamSw t₁ = m₀`) with `rate₁ m₀ u ≤ r₁_cap`,
`rate₂ m₀ u ≤ r₂_cap`, `0 < mean₁ m₀, mean₂ m₀`, `ρ = mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap`,
`1 < cTilt`, `cTilt * ρ < 1`, and EVERY `h ≥ 0` (ZERO `h ≥ (8/7) M` or `ρ ≤ 1/64` cutoff!):
`μΩ {ω | h < windowBacklog (raw ω) (t₁ - t₀) t₁}` is bounded by
`ofReal ((cTilt / (cTilt - 1)) * ρ * exp (-(1 - cTilt * ρ) * h / max m₁ m₂))`. -/
theorem switchedCoxRaw_singleRegime_windowBacklog_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μΩ : Measure Ω} [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0)
    (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {t₀ t₁ r₁_cap r₂_cap cTilt h : ℝ} (h01 : t₀ ≤ t₁) (hr₁ : 0 ≤ r₁_cap) (hr₂ : 0 ≤ r₂_cap)
    (hreg : regimeIdx sw lamSw t₀ = regimeIdx sw lamSw t₁)
    (hm₁_pos : 0 < mean₁ (regimeIdx sw lamSw t₀))
    (hm₂_pos : 0 < mean₂ (regimeIdx sw lamSw t₀))
    (hrate₁ : ∀ u ∈ Set.Icc t₀ t₁, rate₁ (regimeIdx sw lamSw t₀) u ≤ r₁_cap)
    (hrate₂ : ∀ u ∈ Set.Icc t₀ t₁, rate₂ (regimeIdx sw lamSw t₀) u ≤ r₂_cap)
    (hc : 1 < cTilt)
    (hstab : cTilt * (mean₁ (regimeIdx sw lamSw t₀) * r₁_cap
      + mean₂ (regimeIdx sw lamSw t₀) * r₂_cap) < 1)
    (hh : 0 ≤ h) :
    let m₀ := regimeIdx sw lamSw t₀
    let ρ := mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap
    let mMax := max (mean₁ m₀) (mean₂ m₀)
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | h < windowBacklog (raw ω) (t₁ - t₀) t₁}
      ≤ ENNReal.ofReal ((cTilt / (cTilt - 1)) * ρ
          * Real.exp (-(1 - cTilt * ρ) * h / mMax)) := by
  intro m₀ ρ mMax raw
  have hI_le : ∀ {s : Time}, t₀ ≤ s → s ≤ t₁ →
      regimeCumIntensity sw lamSw rate₁ m₀ t₁ - regimeCumIntensity sw lamSw rate₁ m₀ s
        ≤ r₁_cap * (t₁ - s)
      ∧ regimeCumIntensity sw lamSw rate₂ m₀ t₁ - regimeCumIntensity sw lamSw rate₂ m₀ s
        ≤ r₂_cap * (t₁ - s) := fun {s} hs0 hs1 => by
    constructor
    · rw [regimeCumIntensity_sub hswm hlam m₀ (hcont₁ m₀) (hnn₁ m₀) (hbdd₁ m₀) s t₁]
      have hint_le : ∫ u in s..t₁,
            (if regimeIdx sw lamSw u = m₀ then rate₁ m₀ u else 0)
          ≤ ∫ _ in s..t₁, r₁_cap := by
        refine intervalIntegral.integral_mono_on hs1
          (intervalIntegrable_regimeRate hswm hlam m₀ (hcont₁ m₀) (hnn₁ m₀) (hbdd₁ m₀) s t₁)
          intervalIntegrable_const fun u hu => ?_
        split_ifs
        · exact hrate₁ u ⟨hs0.trans hu.1, hu.2⟩
        · exact hr₁
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hint_le
    · rw [regimeCumIntensity_sub hswm hlam m₀ (hcont₂ m₀) (hnn₂ m₀) (hbdd₂ m₀) s t₁]
      have hint_le : ∫ u in s..t₁,
            (if regimeIdx sw lamSw u = m₀ then rate₂ m₀ u else 0)
          ≤ ∫ _ in s..t₁, r₂_cap := by
        refine intervalIntegral.integral_mono_on hs1
          (intervalIntegrable_regimeRate hswm hlam m₀ (hcont₂ m₀) (hnn₂ m₀) (hbdd₂ m₀) s t₁)
          intervalIntegrable_const fun u hu => ?_
        split_ifs
        · exact hrate₂ u ⟨hs0.trans hu.1, hu.2⟩
        · exact hr₂
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hint_le
  have hsub_single : ∀ ω s, t₀ ≤ s → s ≤ t₁ →
      raw ω t₁ - raw ω s
        = mean₁ m₀ * (pausedPath (cell₁ ω m₀) (regimeCumIntensity sw lamSw rate₁ m₀ t₁)
            - pausedPath (cell₁ ω m₀) (regimeCumIntensity sw lamSw rate₁ m₀ s))
          + mean₂ m₀ * (pausedPath (cell₂ ω m₀) (regimeCumIntensity sw lamSw rate₂ m₀ t₁)
            - pausedPath (cell₂ ω m₀) (regimeCumIntensity sw lamSw rate₂ m₀ s)) := by
    intro ω s hs0 hs1
    have hreg_s : regimeIdx sw lamSw s = m₀ := by
      have hle : regimeIdx sw lamSw s ≤ m₀ := by
        have h1 := regimeIdx_mono hswm hlam hs1
        dsimp only [m₀]; linarith [hreg, h1]
      exact le_antisymm hle (regimeIdx_mono hswm hlam hs0)
    have hIcc : Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t₁) = {m₀} := by
      rw [hreg_s, ← hreg, Finset.Icc_self]
    have hsum := switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (mean₁ := mean₁) (mean₂ := mean₂)
      (fun m => pausedPath_zero (cell₁ ω m)) (fun m => pausedPath_zero (cell₂ ω m)) hs1
      (S := {m₀}) (by rw [hIcc])
    simpa [raw] using hsum
  rcases eq_or_lt_of_le (add_nonneg hr₁ hr₂) with hr0 | hr_pos
  · -- Degenerate zero-rate case: `raw ω t₁ - raw ω s = 0` on `[t₀, t₁]`, so `windowBacklog = 0`
    have hr10 : r₁_cap = 0 := by linarith
    have hr20 : r₂_cap = 0 := by linarith
    have hemp : {ω | h < windowBacklog (raw ω) (t₁ - t₀) t₁} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hwb0 : windowBacklog (raw ω) (t₁ - t₀) t₁ ≤ 0 := by
        unfold windowBacklog
        refine csSup_le ⟨0, t₁, by linarith, le_rfl, by simp⟩ fun _ ⟨s, hlo, hhi, hx⟩ => ?_
        have hs0 : t₀ ≤ s := by linarith
        have ⟨h1, h2⟩ := hI_le hs0 hhi
        rw [hr10, zero_mul] at h1; rw [hr20, zero_mul] at h2
        have hm1 := regimeCumIntensity_mono hswm hlam m₀ (hcont₁ m₀) (hnn₁ m₀) (hbdd₁ m₀) hhi
        have hm2 := regimeCumIntensity_mono hswm hlam m₀ (hcont₂ m₀) (hnn₂ m₀) (hbdd₂ m₀) hhi
        have he1 : regimeCumIntensity sw lamSw rate₁ m₀ t₁
            = regimeCumIntensity sw lamSw rate₁ m₀ s := by linarith
        have he2 : regimeCumIntensity sw lamSw rate₂ m₀ t₁
            = regimeCumIntensity sw lamSw rate₂ m₀ s := by linarith
        rw [hx, hsub_single ω s hs0 hhi, he1, he2]; linarith
      exact hwb0.trans hh
    rw [hemp, measure_empty]; exact bot_le
  · -- Non-degenerate case: dominate pathwise by the homogeneous 2-phase `EpisodeProcess` `Y`
    set a₁ : ℝ := regimeCumIntensity sw lamSw rate₁ m₀ t₁
    set a₂ : ℝ := regimeCumIntensity sw lamSw rate₂ m₀ t₁
    let e : TwoPhaseEpisodes :=
      { rate := r₁_cap + r₂_cap
        weight := r₁_cap / (r₁_cap + r₂_cap)
        rate₁ := 1 / mean₁ m₀
        rate₂ := 1 / mean₂ m₀
        tilt := (1 - cTilt * ρ) / mMax
        span := 0 }
    let Y : Ω → Time → ℝ := fun ω t =>
      mean₁ m₀ * (pausedPath (cell₁ ω m₀) (a₁ + r₁_cap * (t - t₁))
          - pausedPath (cell₁ ω m₀) (a₁ - r₁_cap * t₁))
      + mean₂ m₀ * (pausedPath (cell₂ ω m₀) (a₂ + r₂_cap * (t - t₁))
          - pausedPath (cell₂ ω m₀) (a₂ - r₂_cap * t₁))
    have hind12 : IndepFun (fun ω => cell₁ ω m₀) (fun ω => cell₂ ω m₀) μΩ := by
      have hne : ((0 : Fin 2), m₀) ≠ ((1 : Fin 2), m₀) := fun heq => by cases heq
      simpa using hind.indepFun hne
    have hY_ep : EpisodeProcess e.rate e.law Y μΩ :=
      episodeProcess_twoPhase_of_cells hind12 (hlaw₁ m₀) (hlaw₂ m₀) hm₁_pos hm₂_pos hr₁ hr₂ hr_pos
        ((1 - cTilt * ρ) / mMax) 0
    obtain ⟨hvalid, hlonger⟩ := twoPhase_valid_and_longer_le hm₁_pos hm₂_pos hr₁ hr₂ hr_pos hc hstab
    have hdom : ∀ ω s, t₁ - (t₁ - t₀) ≤ s → s ≤ t₁ → raw ω t₁ - raw ω s ≤ Y ω t₁ - Y ω s := by
      intro ω s hlo hhi
      have hs0 : t₀ ≤ s := by linarith
      obtain ⟨h1, h2⟩ := hI_le hs0 hhi
      rw [hsub_single ω s hs0 hhi]
      have hYsub : Y ω t₁ - Y ω s
          = mean₁ m₀ * (pausedPath (cell₁ ω m₀) a₁
              - pausedPath (cell₁ ω m₀) (a₁ + r₁_cap * (s - t₁)))
            + mean₂ m₀ * (pausedPath (cell₂ ω m₀) a₂
              - pausedPath (cell₂ ω m₀) (a₂ + r₂_cap * (s - t₁))) := by
        dsimp only [Y]; simp only [sub_self, mul_zero, add_zero]; ring
      rw [hYsub]
      refine add_le_add
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (pausedPath_monotone _ (by linarith)) _)
          hm₁_pos.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (pausedPath_monotone _ (by linarith)) _)
          hm₂_pos.le)
    have hae_tame : ∀ᵐ ω ∂μΩ, Tame (Y ω) :=
      ae_tame_of_subExp hY_ep hvalid.subExp hvalid.stable
    have hle_ae : ∀ᵐ ω ∂μΩ, windowBacklog (raw ω) (t₁ - t₀) t₁ ≤ backlogM (Y ω) t₁ := by
      filter_upwards [hae_tame] with ω hYt
      have h1 := windowBacklog_le_backlog_of_increment_le hYt (hY_ep.monotone ω)
        (sub_nonneg.mpr h01) (hdom ω)
      have h2 := backlogM_eq (hY_ep.monotone ω) (hY_ep.rightContinuous ω)
        (isBacklog_backlog hYt (hY_ep.monotone ω) t₁)
      linarith
    have hmeas : μΩ {ω | h < windowBacklog (raw ω) (t₁ - t₀) t₁}
        ≤ μΩ {ω | h < backlogM (Y ω) t₁} :=
      measure_mono_ae (hle_ae.mono fun ω hω hlt => lt_of_lt_of_le hlt hω)
    exact (hmeas.trans (hvalid.measure_gt_le (fun _ _ => le_rfl) hY_ep t₁ hh)).trans
      (ENNReal.ofReal_le_ofReal (hlonger h hh))

/-- Lower bound `pauseLaw c F {0} ≥ exp (-c)` for any probability measure `F`. -/
private theorem pauseLaw_singleton_zero_ge (c : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F] :
    ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c F {0} := by
  unfold pauseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  refine le_trans ?_ (CompleteLattice.summable.le_tsum (0 : ℕ) (fun _ _ => zero_le))
  simp [sumLaw, poissonMeasure_singleton]

/-- **Upward-crossing probability bound for any Cramér-stable `EpisodeProcess`
(`episodeProcess_upcrossing_le`):**
over a step of duration `Δ ≥ 0`, the probability that `backlogM` crosses upward from `≤ h` at `t`
to `> h` at `t + Δ` is at most
`rate * Δ * M * exp (rate * Δ * (M - 1)) * exp (-θ * h)` (dividing by `Δ` gives an explicit
discontinuity/crossing rate matching `UnifiedBoundKernel.mh2CrossingRate`!). -/
theorem episodeProcess_upcrossing_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate θ M : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω → Time → ℝ}
    (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) ≤ θ)
    (t : Time) {Δ h : ℝ} (hΔ : 0 ≤ Δ) (hh : 0 ≤ h) :
    P {ω | backlogM (X ω) t ≤ h ∧ h < backlogM (X ω) (t + Δ)}
      ≤ ENNReal.ofReal (rate * Δ * M * Real.exp (rate * Δ * (M - 1)) * Real.exp (-θ * h)) := by
  have : IsProbabilityMeasure P := hX.prob
  let V : Ω → ℝ := fun ω => backlogM (X ω) t
  let U : Ω → ℝ := fun ω => X ω (t + Δ) - X ω t
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω => sub_nonneg.mpr (hX.monotone ω (by linarith))
  have hsub : {ω | backlogM (X ω) t ≤ h ∧ h < backlogM (X ω) (t + Δ)}
      ⊆ {ω | 0 < U ω ∧ h < V ω + U ω} := fun ω ⟨hle, hgt⟩ => by
    have hstep := backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω) t hΔ
    have hmax_le : max 0 (V ω - Δ) ≤ max 0 h :=
      max_le (le_max_left _ _) ((sub_le_self _ hΔ).trans (hle.trans (le_max_right _ _)))
    have hmax_h : max 0 h = h := max_eq_right hh
    constructor
    · by_contra h0
      have hU0 : U ω = 0 := le_antisymm (not_lt.mp h0) (hU_nn ω)
      dsimp only [U] at hU0
      linarith [hstep, hmax_le, hmax_h]
    · have hmax_v : max 0 (V ω - Δ) ≤ V ω := by
        have hV0 : 0 ≤ V ω := backlogM_nonneg (hX.rightContinuous ω) t
        exact max_le hV0 (sub_le_self _ hΔ)
      linarith [hstep, hmax_v]
  have hV_aem : AEMeasurable V P := hX.aemeasurable_backlogM t
  have hU_law := hX.law t (t + Δ) (by linarith)
  have hU_aem : AEMeasurable U P := hU_law.aemeasurable
  have hind : IndepFun V U P := indepFun_backlogM_increment hX t hΔ
  let S : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ h < p.1 + p.2}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV_aem).mpr inferInstance
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_aem).mpr inferInstance
  have hslice : ∀ u : ℝ,
      (P.map V) ((fun v => (v, u)) ⁻¹' S)
        ≤ Set.indicator (Set.Ioi (0 : ℝ))
            (fun u => ENNReal.ofReal (Real.exp (-θ * h))
              * ENNReal.ofReal (Real.exp (θ * u))) u := by
    intro u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu]
      have hpre : (fun v => (v, u)) ⁻¹' S = Set.Ioi (h - u) := by
        ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, S, hu, true_and]
        exact ⟨fun h1 => by linarith, fun h1 => by linarith⟩
      rw [hpre, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -θ * h + θ * u = -θ * (h - u) by ring]
      by_cases hhu : 0 ≤ h - u
      · rw [Measure.map_apply_of_aemeasurable hV_aem measurableSet_Ioi]
        exact measure_backlogM_gt_le_of_subExp hX hμ hstab t hhu
      · exact ((measure_mono (Set.subset_univ _)).trans_eq
            (by rw [measure_univ, ← ENNReal.ofReal_one])).trans
          (ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith [hμ.θ_pos, lt_of_not_ge hhu])))
    · rw [Set.indicator_of_notMem hu]
      have hemp : (fun v => (v, u)) ⁻¹' S = ∅ := by
        ext v; simp [S, hu]
      rw [hemp, measure_empty]
  have hU_map : P.map U = pauseLaw (Real.toNNReal (rate * Δ)) μ := by
    rw [hU_law.map_eq, add_sub_cancel_left]
  have hU_int : ∫⁻ u, Set.indicator (Set.Ioi (0 : ℝ))
        (fun u => ENNReal.ofReal (Real.exp (θ * u))) u ∂(P.map U)
      ≤ ENNReal.ofReal (rate * Δ * M * Real.exp (rate * Δ * (M - 1))) := by
    rw [hU_map]
    set c : ℝ≥0 := Real.toNNReal (rate * Δ)
    have hc_coe : (c : ℝ) = rate * Δ := Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hΔ)
    have hmgf := pauseLaw_lintegral_exp_le c hμ
    have hsplit : ∫⁻ u, Set.indicator (Set.Ioi (0 : ℝ))
          (fun u => ENNReal.ofReal (Real.exp (θ * u))) u ∂(pauseLaw c μ)
        + pauseLaw c μ {0}
        ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (θ * u)) ∂(pauseLaw c μ) := by
      have hdisj : Disjoint (Set.Ioi (0 : ℝ)) {0} :=
        Set.disjoint_singleton_right.mpr (by simp)
      have hpt : ∀ u : ℝ, Set.indicator (Set.Ioi (0 : ℝ))
            (fun u => ENNReal.ofReal (Real.exp (θ * u))) u
          + Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ≥0∞)) u
          ≤ ENNReal.ofReal (Real.exp (θ * u)) := fun u => by
        by_cases hu : 0 < u
        · have hne : u ∉ ({0} : Set ℝ) := by simp [hu.ne']
          rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu),
            Set.indicator_of_notMem hne, add_zero]
        · by_cases h0 : u = 0
          · subst h0; simp
          · have hne : u ∉ ({0} : Set ℝ) := by simp [h0]
            rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu),
              Set.indicator_of_notMem hne, add_zero]
            exact zero_le
      have h1 := lintegral_mono (μ := pauseLaw c μ) hpt
      rw [lintegral_add_left
        ((by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (θ * u))).indicator
          measurableSet_Ioi),
        lintegral_indicator (measurableSet_singleton 0), setLIntegral_const, one_mul] at h1
      exact h1
    have h0_ge := pauseLaw_singleton_zero_ge c μ
    have hle_diff : ∫⁻ u, Set.indicator (Set.Ioi (0 : ℝ))
          (fun u => ENNReal.ofReal (Real.exp (θ * u))) u ∂(pauseLaw c μ)
        + ENNReal.ofReal (Real.exp (-(c : ℝ)))
        ≤ ENNReal.ofReal (Real.exp ((c : ℝ) * (M - 1))) :=
      (add_le_add le_rfl h0_ge).trans (hsplit.trans hmgf)
    have hsub_le : ∫⁻ u, Set.indicator (Set.Ioi (0 : ℝ))
          (fun u => ENNReal.ofReal (Real.exp (θ * u))) u ∂(pauseLaw c μ)
        ≤ ENNReal.ofReal (Real.exp ((c : ℝ) * (M - 1)) - Real.exp (-(c : ℝ))) := by
      rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hle_diff
    refine hsub_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hc_coe]
    have h1 : 1 - Real.exp (-(rate * Δ * M)) ≤ rate * Δ * M := by
      linarith [Real.add_one_le_exp (-(rate * Δ * M))]
    have h2 : Real.exp (rate * Δ * (M - 1)) - Real.exp (-(rate * Δ))
        = Real.exp (rate * Δ * (M - 1)) * (1 - Real.exp (-(rate * Δ * M))) := by
      symm; rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [h2]
    nlinarith [Real.exp_pos (rate * Δ * (M - 1))]
  refine (measure_mono hsub).trans ?_
  change P ((fun ω => (V ω, U ω)) ⁻¹' S) ≤ _
  rw [← Measure.map_apply_of_aemeasurable (hV_aem.prodMk hU_aem) hS_m,
    hind.map_prod_eq_prod_map_map hV_aem hU_aem, Measure.prod_apply_symm hS_m]
  have h1 := lintegral_mono (μ := P.map U) hslice
  have h2 : (∫⁻ u, Set.indicator (Set.Ioi (0 : ℝ))
        (fun u => ENNReal.ofReal (Real.exp (-θ * h)) * ENNReal.ofReal (Real.exp (θ * u))) u
        ∂(P.map U))
      = ENNReal.ofReal (Real.exp (-θ * h))
        * ∫⁻ u, Set.indicator (Set.Ioi (0 : ℝ))
            (fun u => ENNReal.ofReal (Real.exp (θ * u))) u ∂(P.map U) := by
    rw [← lintegral_const_mul _ ((by fun_prop : Measurable fun u : ℝ =>
      ENNReal.ofReal (Real.exp (θ * u))).indicator measurableSet_Ioi)]
    congr 1; funext u; by_cases hu : 0 < u <;> simp [hu]
  rw [h2] at h1
  refine h1.trans ((mul_le_mul' le_rfl hU_int).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

end SingleRegimeDomination

/-! ## Section 3: Full Regime-Switched Renewal Backlog Dichotomy -/

section FullSwitchedRenewal

/-- **Exact 3-way Lindley window dichotomy (`backlog_gt_imp_window_or_inc_or_past`):**
for any monotone tame path `X`, any threshold `h ≥ 0`, and any lookback `W > 0`,
`h < backlog X t` implies at least one of:
1. `h < windowBacklog X W t` (current window `[t - W, t]`),
2. `W / 2 + h < X t - X (t - W)` (excessive work in `[t - W, t]`), or
3. `W / 2 < backlog X (t - W)` (large carryover from before `t - W`). -/
theorem backlog_gt_imp_window_or_inc_or_past {X : Time → ℝ} (hXt : Tame X) (hXm : Monotone X)
    {t W h : Time} (hlt : h < backlog X t) :
    h < windowBacklog X W t ∨ W / 2 + h < X t - X (t - W) ∨ W / 2 < backlog X (t - W) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hw, hinc, hpast⟩
  have hle : backlog X t ≤ h := by
    refine (isBacklog_backlog hXt hXm t).2 ?_
    rintro _ ⟨s, hst, rfl⟩
    rcases le_total (t - W) s with hge | hlt_s
    · have hmem : X t - X s - (t - s) ∈
          {x : ℝ | ∃ s', t - W ≤ s' ∧ s' ≤ t ∧ x = X t - X s' - (t - s')} :=
        ⟨s, hge, hst, rfl⟩
      have hbdd : BddAbove {x : ℝ | ∃ s', t - W ≤ s' ∧ s' ≤ t ∧ x = X t - X s' - (t - s')} :=
        ⟨X t - X (t - W), fun _ ⟨_, hlo, _, hx⟩ => by rw [hx]; linarith [hXm hlo]⟩
      exact (le_csSup hbdd hmem).trans hw
    · have hpast_s : X (t - W) - X s - ((t - W) - s) ≤ backlog X (t - W) :=
        (isBacklog_backlog hXt hXm (t - W)).1 ⟨s, hlt_s, rfl⟩
      linarith
  linarith

/-- **Full regime-switched renewal-reward Cox backlog tail (`switchedCox_backlog_gt_renewal_le`):**
combines `switchedCoxRaw_singleRegime_windowBacklog_gt_le` (Pollaczek–Khinchine with leading `ρ`),
`switchedCoxRaw_sub_chernoff_le` (work increment Chernoff on `[t - W, t]`), and
`switchedCox_backlog_gt_hybrid_le` (carryover from `t - W`) on ANY single-regime lookback window
`[t - W, t]` with `regimeIdx sw lamSw (t - W) = regimeIdx sw lamSw t`. -/
theorem switchedCox_backlog_gt_renewal_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {t W r₁_cap r₂_cap cTilt h : ℝ} (hW : 0 < W) (hr₁ : 0 ≤ r₁_cap) (hr₂ : 0 ≤ r₂_cap)
    (hreg : regimeIdx sw lamSw (t - W) = regimeIdx sw lamSw t)
    (hm₁_pos : 0 < mean₁ (regimeIdx sw lamSw (t - W)))
    (hm₂_pos : 0 < mean₂ (regimeIdx sw lamSw (t - W)))
    (hrate₁ : ∀ u ∈ Set.Icc (t - W) t, rate₁ (regimeIdx sw lamSw (t - W)) u ≤ r₁_cap)
    (hrate₂ : ∀ u ∈ Set.Icc (t - W) t, rate₂ (regimeIdx sw lamSw (t - W)) u ≤ r₂_cap)
    (hc : 1 < cTilt)
    (hstab : cTilt * (mean₁ (regimeIdx sw lamSw (t - W)) * r₁_cap
      + mean₂ (regimeIdx sw lamSw (t - W)) * r₂_cap) < 1)
    (hρ_half : mean₁ (regimeIdx sw lamSw (t - W)) * r₁_cap
      + mean₂ (regimeIdx sw lamSw (t - W)) * r₂_cap < 1 / 2)
    (hh : 0 ≤ h) :
    let m₀ := regimeIdx sw lamSw (t - W)
    let ρ := mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap
    let mMax := max (mean₁ m₀) (mean₂ m₀)
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | h < backlog (X ω) t}
      ≤ ENNReal.ofReal ((cTilt / (cTilt - 1)) * ρ * Real.exp (-(1 - cTilt * ρ) * h / mMax))
        + ENNReal.ofReal (Real.exp (-((W / 2 + h) / mMax)
            * (1 - Real.sqrt (ρ * W / (W / 2 + h))) ^ 2))
        + μΩ {ω | W / 2 < backlog (X ω) (t - W)} := by
  intro m₀ ρ mMax X
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_le : ∀ ω a b, a ≤ b → X ω b - X ω a ≤ raw ω b - raw ω a := fun ω a b hab => by
    by_cases ht : Tame (raw ω)
    · rw [show X ω = raw ω from switchedCox_eq_raw ht (hraw_mono ω)]
    · have h0 : X ω = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono ω hab)
  have hsub : {ω | h < backlog (X ω) t}
      ⊆ {ω | h < windowBacklog (raw ω) (t - (t - W)) t}
        ∪ {ω | W / 2 + h < raw ω t - raw ω (t - W)}
        ∪ {ω | W / 2 < backlog (X ω) (t - W)} := fun ω hlt => by
    have hXt : Tame (X ω) := switchedCox_tame ..
    have hXm : Monotone (X ω) := switchedCox_monotone ..
    rcases backlog_gt_imp_window_or_inc_or_past hXt hXm hlt with h1 | h2 | h3
    · refine Or.inl (Or.inl ?_)
      have hwb : windowBacklog (X ω) W t ≤ windowBacklog (raw ω) (t - (t - W)) t := by
        rw [sub_sub_cancel]
        refine csSup_le ⟨0, t, by linarith, le_rfl, by simp⟩ fun _ ⟨s, hlo, hhi, hx⟩ => ?_
        rw [hx]
        have hbdd : BddAbove
            {x : ℝ | ∃ s', t - W ≤ s' ∧ s' ≤ t ∧ x = raw ω t - raw ω s' - (t - s')} :=
          ⟨raw ω t - raw ω (t - W), fun _ ⟨_, hlo', _, hx'⟩ => by
            rw [hx']; linarith [hraw_mono ω hlo']⟩
        exact (sub_le_sub_right (hX_le ω s t hhi) (t - s)).trans
          (le_csSup hbdd ⟨s, hlo, hhi, rfl⟩)
      exact lt_of_lt_of_le h1 hwb
    · exact Or.inl (Or.inr (lt_of_lt_of_le h2 (hX_le ω (t - W) t (by linarith))))
    · exact Or.inr h3
  have h1 := switchedCoxRaw_singleRegime_windowBacklog_gt_le hsw0 hswm hlam hcont₁ hcont₂
    hnn₁ hnn₂ hbdd₁ hbdd₂ hind hlaw₁ hlaw₂ (show t - W ≤ t by linarith) hr₁ hr₂ hreg
    hm₁_pos hm₂_pos hrate₁ hrate₂ hc hstab hh
  have h2 : μΩ {ω | W / 2 + h < raw ω t - raw ω (t - W)}
      ≤ ENNReal.ofReal (Real.exp (-((W / 2 + h) / mMax)
          * (1 - Real.sqrt (ρ * W / (W / 2 + h))) ^ 2)) := by
    have hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t - W)) (regimeIdx sw lamSw t),
        mean₁ m ≤ mMax ∧ mean₂ m ≤ mMax := fun m hm => by
      rw [← hreg, Finset.Icc_self, Finset.mem_singleton] at hm
      subst hm; exact ⟨le_max_left _ _, le_max_right _ _⟩
    have hload_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t - W)) (regimeIdx sw lamSw t),
        ∀ u ∈ Set.Icc (t - W) t, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ := by
      intro m hm u hu
      rw [← hreg, Finset.Icc_self, Finset.mem_singleton] at hm
      subst hm
      exact add_le_add (mul_le_mul_of_nonneg_left (hrate₁ u hu) hm₁_pos.le)
        (mul_le_mul_of_nonneg_left (hrate₂ u hu) hm₂_pos.le)
    have hρ_nn : 0 ≤ ρ := add_nonneg (mul_nonneg hm₁_pos.le hr₁) (mul_nonneg hm₂_pos.le hr₂)
    have hgap : ρ * (t - (t - W)) < W / 2 + h := by
      rw [sub_sub_cancel]; nlinarith
    have hch := switchedCoxRaw_sub_chernoff_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hm₁ hm₂ hind hlaw₁ hlaw₂ (show t - W ≤ t by linarith)
      (lt_max_of_lt_left hm₁_pos) hρ_nn (show 0 < W / 2 + h by linarith) hgap hmean_le hload_le
    simpa [sub_sub_cancel] using hch
  exact ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))).trans
    (add_le_add (add_le_add h1 h2) le_rfl)

end FullSwitchedRenewal

/-! ## Section 4: Closed-Form Gaussian & Log-Normal Prior Integration -/

section GaussianIntegration

/-- Closed-form Gaussian MGF bound for capped log-normal probabilities:
`∫⁻ x, min 1 (ofReal (c * exp (σ * x))) ∂(gaussianReal 0 1) ≤ min 1 (ofReal (c * exp (σ² / 2)))`.
-/
theorem lintegral_min_one_mul_exp_gaussianReal_le {c σ : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x : ℝ, min (1 : ℝ≥0∞) (ENNReal.ofReal (c * Real.exp (σ * x))) ∂(gaussianReal 0 1)
      ≤ min (1 : ℝ≥0∞) (ENNReal.ofReal (c * Real.exp (σ ^ 2 / 2))) := by
  refine le_min ?_ ?_
  · exact (lintegral_mono fun _ => min_le_left _ _).trans_eq
      (by rw [lintegral_const, one_mul, measure_univ])
  · refine (lintegral_mono fun _ => min_le_right _ _).trans_eq ?_
    have hint : Integrable (fun x : ℝ => c * Real.exp (σ * x)) (gaussianReal 0 1) :=
      (integrable_exp_mul_gaussianReal σ).const_mul c
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => mul_nonneg hc (Real.exp_pos _).le),
      integral_const_mul, integral_exp_mul_gaussianReal]

/-- Exact Gaussian MGF expectation of a squared log-normal random variable:
`∫⁻ x, ofReal ((c * exp (σ * x)) ^ 2) ∂(gaussianReal 0 1) = ofReal (c ^ 2 * exp (2 * σ ^ 2))`. -/
theorem lintegral_sq_mul_exp_gaussianReal {c σ : ℝ} :
    ∫⁻ x : ℝ, ENNReal.ofReal ((c * Real.exp (σ * x)) ^ 2) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (c ^ 2 * Real.exp (2 * σ ^ 2)) := by
  have hrew : (fun x : ℝ => ENNReal.ofReal ((c * Real.exp (σ * x)) ^ 2))
      = fun x : ℝ => ENNReal.ofReal (c ^ 2 * Real.exp ((2 * σ) * x)) := funext fun x => by
    congr 1; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  rw [hrew]
  have hint : Integrable (fun x : ℝ => c ^ 2 * Real.exp ((2 * σ) * x)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal (2 * σ)).const_mul (c ^ 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg c) (Real.exp_pos _).le),
    integral_const_mul, integral_exp_mul_gaussianReal]
  rw [show (2 * σ) ^ 2 / 2 = 2 * σ ^ 2 by ring]

end GaussianIntegration

end Unisono.Solutions.Tight
