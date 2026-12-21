-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightDevSharp

/-!
# Timestamp error from OS pauses and persistent device bias

The OS score is shared by pause load, pause durations and the device response.
Integrate their product before averaging over switches. Only the independent
device marks factor out. The continuous modulation is averaged for new work,
while the backlog tail uses a uniform peak.
-/

@[expose] public noncomputable section
set_option linter.concreteInstances false

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming
open Unisono.Spec.Processes
open Unisono.Solutions.Adaptive.Unified

variable {H : Type} {R : ℕ}

private theorem lintegral_mul_of_indepFun_sh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hind : IndepFun f g μ) :
    ∫⁻ ω, f ω * g ω ∂μ = (∫⁻ ω, f ω ∂μ) * (∫⁻ ω, g ω ∂μ) := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hf hg).mp hind
  have h1 := lintegral_map' (μ := μ) (measurable_fst.mul measurable_snd).aemeasurable (hf.prodMk hg)
  rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
  dsimp only [Pi.mul_apply] at h1
  rw [← h1]
  have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(μ.map g)
      = x * ∫⁻ y : ℝ≥0∞, y ∂(μ.map g) := fun x => lintegral_const_mul x measurable_id
  simp_rw [hpull]
  rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
    lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hf,
    lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hg]

private theorem hyper_exp2_lintegral {c1 c2 : HyperCoord H R}
    (ev1 : c1.Val → ℝ) (ev2 : c2.Val → ℝ)
    (hm1 : Measurable ev1) (hm2 : Measurable ev2)
    (hl1 : HasLaw (fun θ : HyperSpace H R => ev1 (θ c1)) (gaussianReal 0 1) hyperMeasure)
    (hl2 : HasLaw (fun θ : HyperSpace H R => ev2 (θ c2)) (gaussianReal 0 1) hyperMeasure)
    (hne : c1 ≠ c2) {k0 a0 a1 a2 : ℝ} (hk0 : 0 ≤ k0) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (k0 * Real.exp (a0 + a1 * ev1 (θ c1) + a2 * ev2 (θ c2)))
        ∂hyperMeasure
      = ENNReal.ofReal (k0 * Real.exp (a0 + a1 ^ 2 / 2 + a2 ^ 2 / 2)) := by
  have h1m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm1.comp (measurable_pi_apply c1))))
  have h2m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm2.comp (measurable_pi_apply c2))))
  have hind : IndepFun (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))))
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2)))) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {c1}) (T := {c2}) (Set.disjoint_singleton.mpr hne)
      (f' := fun u => ENNReal.ofReal (Real.exp (a1 * ev1 (u ⟨c1, rfl⟩))))
      (g' := fun v => ENNReal.ofReal (Real.exp (a2 * ev2 (v ⟨c2, rfl⟩))))
      (fun _ => rfl) (fun _ => rfl)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm1.comp (measurable_pi_apply _)))))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm2.comp (measurable_pi_apply _)))))
  have hpt : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (k0 * Real.exp (a0 + a1 * ev1 (θ c1) + a2 * ev2 (θ c2)))
        = ENNReal.ofReal (k0 * Real.exp a0)
          * (ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1)))
            * ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2)))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg hk0 (Real.exp_pos _).le),
      mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 3; ring
  simp_rw [hpt]
  rw [lintegral_const_mul' (ENNReal.ofReal (k0 * Real.exp a0)) _ ENNReal.ofReal_ne_top,
    lintegral_mul_of_indepFun_sh h1m.aemeasurable h2m.aemeasurable hind,
    lintegral_exp_of_hasLaw_gaussian hl1 a1, lintegral_exp_of_hasLaw_gaussian hl2 a2,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg hk0 (Real.exp_pos _).le)]
  congr 1; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

private theorem hyper_exp3_lintegral {c1 c2 c3 : HyperCoord H R}
    (ev1 : c1.Val → ℝ) (ev2 : c2.Val → ℝ) (ev3 : c3.Val → ℝ)
    (hm1 : Measurable ev1) (hm2 : Measurable ev2) (hm3 : Measurable ev3)
    (hl1 : HasLaw (fun θ : HyperSpace H R => ev1 (θ c1)) (gaussianReal 0 1) hyperMeasure)
    (hl2 : HasLaw (fun θ : HyperSpace H R => ev2 (θ c2)) (gaussianReal 0 1) hyperMeasure)
    (hl3 : HasLaw (fun θ : HyperSpace H R => ev3 (θ c3)) (gaussianReal 0 1) hyperMeasure)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) {k0 a0 a1 a2 a3 : ℝ} (hk0 : 0 ≤ k0) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (k0 * Real.exp (a0 + a1 * ev1 (θ c1) + a2 * ev2 (θ c2) + a3 * ev3 (θ c3)))
        ∂hyperMeasure
      = ENNReal.ofReal (k0 * Real.exp (a0 + a1 ^ 2 / 2 + a2 ^ 2 / 2 + a3 ^ 2 / 2)) := by
  have h1m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm1.comp (measurable_pi_apply c1))))
  have h2m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm2.comp (measurable_pi_apply c2))))
  have h3m : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a3 * ev3 (θ c3))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hm3.comp (measurable_pi_apply c3))))
  have hind1 : IndepFun (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))))
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2)))) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {c1}) (T := {c2}) (Set.disjoint_singleton.mpr h12)
      (f' := fun u => ENNReal.ofReal (Real.exp (a1 * ev1 (u ⟨c1, rfl⟩))))
      (g' := fun v => ENNReal.ofReal (Real.exp (a2 * ev2 (v ⟨c2, rfl⟩))))
      (fun _ => rfl) (fun _ => rfl)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm1.comp (measurable_pi_apply _)))))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm2.comp (measurable_pi_apply _)))))
  have hind2 : IndepFun (fun θ : HyperSpace H R =>
        ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))) * ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))))
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (a3 * ev3 (θ c3)))) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {c1, c2}) (T := {c3})
      (by rw [Set.disjoint_singleton_right]; simp [h13.symm, h23.symm])
      (f' := fun u => ENNReal.ofReal (Real.exp (a1 * ev1 (u ⟨c1, Or.inl rfl⟩)))
        * ENNReal.ofReal (Real.exp (a2 * ev2 (u ⟨c2, Or.inr rfl⟩))))
      (g' := fun v => ENNReal.ofReal (Real.exp (a3 * ev3 (v ⟨c3, rfl⟩))))
      (fun _ => rfl) (fun _ => rfl)
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (hm1.comp
            (measurable_pi_apply (⟨c1, Or.inl rfl⟩ : {c // c ∈ ({c1, c2} : Set (HyperCoord H R))})))))).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (hm2.comp
            (measurable_pi_apply (⟨c2, Or.inr rfl⟩ : {c // c ∈ ({c1, c2} : Set (HyperCoord H R))})))))))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hm3.comp
          (measurable_pi_apply (⟨c3, rfl⟩ : {c // c ∈ ({c3} : Set (HyperCoord H R))}))))))
  have hpt : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (k0 * Real.exp (a0 + a1 * ev1 (θ c1) + a2 * ev2 (θ c2) + a3 * ev3 (θ c3)))
        = ENNReal.ofReal (k0 * Real.exp a0)
          * ((ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1)))
              * ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))))
            * ENNReal.ofReal (Real.exp (a3 * ev3 (θ c3)))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hk0 (Real.exp_pos _).le),
      mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 3; ring
  simp_rw [hpt]
  have h12m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (a1 * ev1 (θ c1))) * ENNReal.ofReal (Real.exp (a2 * ev2 (θ c2))) :=
    h1m.mul h2m
  rw [lintegral_const_mul' (ENNReal.ofReal (k0 * Real.exp a0)) _ ENNReal.ofReal_ne_top,
    lintegral_mul_of_indepFun_sh h12m.aemeasurable h3m.aemeasurable hind2,
    lintegral_mul_of_indepFun_sh h1m.aemeasurable h2m.aemeasurable hind1,
    lintegral_exp_of_hasLaw_gaussian hl1 a1, lintegral_exp_of_hasLaw_gaussian hl2 a2,
    lintegral_exp_of_hasLaw_gaussian hl3 a3,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg hk0 (Real.exp_pos _).le)]
  congr 1; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

private theorem hostPauseDenom_pos_sh [WorldPrior ℝ] (θ : HyperSpace H R) (h : H) (m : ℤ) :
    0 < PathSample.hostPauseWeight (extractHyper θ) h m * PathSample.hostPauseMean₁ (extractHyper θ) h m
      + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * PathSample.hostPauseMean₂ (extractHyper θ) h m := by
  have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
  have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
  have hm1 : 0 < PathSample.hostPauseMean₁ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
  have hm2 : 0 < PathSample.hostPauseMean₂ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
  nlinarith

set_option linter.concreteInstances false in
private theorem devBiasEp_eq_switchedCox_sh [WorldPrior ℝ] (dep : Deployment H R) (x : Option (Fin R))
    (p : UnifiedSpace H R) :
    PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
      = switchedCox (pausedPath (p.1 (.swHostCells (PathSample.devHost dep x))))
          (PathSample.hostSwRate (extractHyper p.1) (PathSample.devHost dep x))
          (fun m _ => PathSample.devBiasLoad (extractHyper p.1) dep x m
            / (2 * PathSample.devBiasMean (extractHyper p.1) x m))
          (fun m _ => PathSample.devBiasLoad (extractHyper p.1) dep x m
            / (2 * PathSample.devBiasMean (extractHyper p.1) x m))
          (PathSample.devBiasMean (extractHyper p.1) x)
          (PathSample.devBiasMean (extractHyper p.1) x)
          (fun m => pausedPath (p.2 (.devBiasCells x 0 m)))
          (fun m => pausedPath (p.2 (.devBiasCells x 1 m))) := by
  unfold PathSample.devBiasEp
  have hsw : (extractHyper p.1) (.swHostCells (PathSample.devHost dep x))
      = pausedPath (p.1 (.swHostCells (PathSample.devHost dep x))) := rfl
  have hc0 : (fun m => (extractDyn p.2) (.devBiasCells x 0 m))
      = fun m => pausedPath (p.2 (.devBiasCells x 0 m)) := rfl
  have hc1 : (fun m => (extractDyn p.2) (.devBiasCells x 1 m))
      = fun m => pausedPath (p.2 (.devBiasCells x 1 m)) := rfl
  dsimp only; rw [hsw, hc0, hc1]

private theorem hostPaused_eq_switchedCox_sh [WorldPrior ℝ] (h : H) (p : UnifiedSpace H R) :
    PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
      = switchedCox (pausedPath (p.1 (.swHostCells h)))
          (PathSample.hostSwRate (extractHyper p.1) h)
          (fun m t =>
            let w := PathSample.hostPauseWeight (extractHyper p.1) h m
            w * PathSample.hostBlockLoad (extractHyper p.1) h m t 0
              / (w * PathSample.hostPauseMean₁ (extractHyper p.1) h m
                + (1 - w) * PathSample.hostPauseMean₂ (extractHyper p.1) h m))
          (fun m t =>
            let w := PathSample.hostPauseWeight (extractHyper p.1) h m
            (1 - w) * PathSample.hostBlockLoad (extractHyper p.1) h m t 0
              / (w * PathSample.hostPauseMean₁ (extractHyper p.1) h m
                + (1 - w) * PathSample.hostPauseMean₂ (extractHyper p.1) h m))
          (PathSample.hostPauseMean₁ (extractHyper p.1) h)
          (PathSample.hostPauseMean₂ (extractHyper p.1) h)
          (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) := by
  unfold PathSample.hostPaused
  have hsw : (extractHyper p.1) (.swHostCells h) = pausedPath (p.1 (.swHostCells h)) := rfl
  have hc0 : (fun m => (extractDyn p.2) (.hostPauseCells h 0 m))
      = fun m => pausedPath (p.2 (.hostPauseCells h 0 m)) := rfl
  have hc1 : (fun m => (extractDyn p.2) (.hostPauseCells h 1 m))
      = fun m => pausedPath (p.2 (.hostPauseCells h 1 m)) := rfl
  dsimp only; rw [hsw, hc0, hc1]

private theorem hostPaused_monotone_sh [WorldPrior ℝ] (h : H) (p : UnifiedSpace H R) :
    Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) := by
  rw [hostPaused_eq_switchedCox_sh h p]
  exact switchedCox_monotone _ _ _ _ _ _ _ _

private theorem tendsto_dyadic_ceil_right (t : ℝ) :
    Tendsto (fun n : ℕ => ((Int.ceil (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n))
      atTop (𝓝[Set.Ici t] t) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have hhi_t : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
      have h1 : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ) ^ n) atTop (𝓝 (t + 0)) :=
        tendsto_const_nhds.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      rwa [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_t
      (fun n => by rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]; exact Int.le_ceil _)
      (fun n => by
        have h1 : (Int.ceil (t * (2 : ℝ) ^ n) : ℝ) ≤ t * (2 : ℝ) ^ n + 1 :=
          (Int.ceil_lt_add_one _).le
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        calc (Int.ceil (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
            ≤ (t * (2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right h1 hpos.le
          _ = t + (1 / 2 : ℝ) ^ n := by rw [one_div_pow]; field_simp [hpos.ne'])
  · change t ≤ (Int.ceil (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]; exact Int.le_ceil _

private theorem measurable_of_rightContinuous_at
    {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ → ℝ)
    (hf_m : ∀ t : ℝ, Measurable fun ω => f ω t)
    (hf_rc : ∀ ω t, ContinuousWithinAt (f ω) (Set.Ici t) t)
    {τ : Ω → ℝ} (hτ : Measurable τ) :
    Measurable fun ω => f ω (τ ω) := by
  let approx : ℕ → Ω → ℝ := fun n ω => f ω ((Int.ceil (τ ω * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)
  have hm_app : ∀ n, Measurable (approx n) := fun n => by
    have hidx : Measurable fun ω => Int.ceil (τ ω * (2 : ℝ) ^ n) :=
      Int.measurable_ceil.comp (hτ.mul_const _)
    have hcur : Measurable fun q : ℤ × Ω => f q.2 ((q.1 : ℝ) / (2 : ℝ) ^ n) :=
      measurable_from_prod_countable_right fun k : ℤ => hf_m ((k : ℝ) / (2 : ℝ) ^ n)
    exact hcur.comp (hidx.prodMk measurable_id)
  refine measurable_of_tendsto_metrizable hm_app (tendsto_pi_nhds.mpr fun ω => ?_)
  exact (hf_rc ω (τ ω)).tendsto.comp (tendsto_dyadic_ceil_right (τ ω))

private theorem measurable_regime_apply {Ω : Type*} [MeasurableSpace Ω] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : ℤ → α → β) (hf : ∀ m, Measurable (f m))
    {M : Ω → ℤ} {g : Ω → α} (hM : Measurable M) (hg : Measurable g) :
    Measurable fun ω => f (M ω) (g ω) :=
  (measurable_from_prod_countable_right (f := fun q : ℤ × α => f q.1 q.2) hf).comp (hM.prodMk hg)

/-! ## Section 1: Sharpened Window `pBias * backlog (hostPaused)` `L²` Bound -/

section HostPausePaths
set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [TimingSupport pop]

theorem measurable_hostPaused_at (h : H) {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ p) := by
  have hpath := Unisono.Solutions.Adaptive.Unified.measurable_hostPaused (R := R) h
  exact measurable_of_rightContinuous_at _ (fun t => (measurable_pi_apply t).comp hpath.1)
    hpath.2 hτ_m

theorem measurable_backlog_hostPaused (h : H) {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ) :
    Measurable fun p : UnifiedSpace H R =>
      backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (τ p) :=
  Unisono.Solutions.Adaptive.Unified.measurable_backlog_hostPaused h measurable_id hτ_m

end HostPausePaths

section SharpPBiasBacklogWindowL2

open Unisono.Solutions.Adaptive.UnifiedBoundKernel (backlogFactor pauseMoments pauseWindow)
open Unisono.Solutions.Adaptive.Unified.QueueModulation (Reads Driver)
variable [law : WorldPrior ℝ] [support : TimingSupport law]

private theorem hostCap_mem : 0 < law.hostLoadCap ∧ law.hostLoadCap < 1 :=
  support.fractions _ (by simp [WorldPrior.fractions])

private theorem hostFactor_pos : 0 < backlogFactor law.hostLoadCap :=
  backlogFactor_pos hostCap_mem

/-- Independent mark of the squared response to an OS pause. -/
def fpPBiasTanhSq : ℝ :=
  fpTanhSqBound * law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.logSd) ^ 2 / 2)

/-- Peak weighted load. Both load and response read the same host score. -/
def fpPBiasHostLoad : ℝ :=
  law.hostLoadCap * Real.exp (law.osLoad.intercept + 1
    + (2 * law.pauseBias.slope + law.osLoad.slope) ^ 2 / 2 + law.osLoad.sd ^ 2 / 2)

/-- Weighted load averaged over the modulation mark and stationary driver. -/
def fpPBiasHostLoadInc : ℝ :=
  QueueModulation.ratio * fpPBiasHostLoad

/-- The old-work tail also involves the duration loading on the same host. -/
def fpPBiasHostCvar : ℝ :=
  law.hostLoadCap * (law.osPause.first + law.osPause.second) *
    Real.exp (law.osLoad.intercept + 1
      + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) ^ 2 / 2
      + law.osLoad.sd ^ 2 / 2 + law.osPause.logSd ^ 2 / 2)

/-- Squared envelope with separate windows for regime selection and new work. -/
def fpPBiasBacklogSq (B W_reg W_inc : ℝ) : ℝ :=
  fpPBiasTanhSq * (1 + fpHostSwRateMean * W_reg)
    * (B ^ 2 * fpPBiasHostLoad + 2 * B * (backlogFactor law.hostLoadCap * fpPBiasHostCvar)
      + 2 * B * W_inc * fpPBiasHostLoadInc)

omit support in
theorem pauseMoments_real : (pauseMoments : ℝ × ℝ × ℝ × ℝ) =
    (fpPBiasTanhSq, fpPBiasHostLoad, fpPBiasHostLoadInc, fpPBiasHostCvar) := by
  have two : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  unfold pauseMoments fpPBiasHostLoadInc fpPBiasTanhSq fpPBiasHostLoad fpPBiasHostCvar
  simp only [two, pauseSignSq_real, QueueModulation.ratioAt_real, sq]
  rfl

omit support in
theorem pauseWindow_real (B Wr Wi : ℝ) :
    pauseWindow (B, Wr, Wi) = fpPBiasBacklogSq B Wr Wi := by
  have two : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  unfold pauseWindow fpPBiasBacklogSq
  simp only [two, pauseMoments_real, regimeCountMoments_real, sq]
  rfl

private theorem pause_nonneg :
    0 ≤ fpPBiasHostLoad ∧ 0 ≤ fpPBiasHostLoadInc ∧ 0 ≤ fpPBiasHostCvar := by
  have hc := hostCap_mem.1
  have hd₁ : 0 < law.osPause.first := support.positive _ (by simp [WorldPrior.positiveInputs])
  have hd₂ : 0 < law.osPause.second := support.positive _ (by simp [WorldPrior.positiveInputs])
  have hr := QueueModulation.ratio_mem.1
  unfold fpPBiasHostLoadInc fpPBiasHostCvar fpPBiasHostLoad
  exact ⟨by positivity, by positivity, by positivity⟩

theorem fpPBiasBacklogSq_nonneg {B W_reg W_inc : ℝ} (hB : 0 ≤ B) (hWr : 0 ≤ W_reg) (hWi : 0 ≤ W_inc) :
    0 ≤ fpPBiasBacklogSq B W_reg W_inc := by
  unfold fpPBiasBacklogSq fpPBiasTanhSq
  have hfac := hostFactor_pos
  have h1 := fpTanhSqBound_pos.le
  have h2 := fpHostSwRateMean_nonneg
  obtain ⟨hp, hi, hv⟩ := pause_nonneg
  positivity

/-- Window-uniform squared envelope for `(pBias(m) * backlog (hostPaused h) q)^2` over
`q ∈ [τ_lo p, τ_hi p]` (with `backlog ≤ B`) and `m ∈ [mLo, mHi]`. -/
def devPBiasBlWinSq (dep : Deployment H R) (x : Option (Fin R)) (B : ℝ)
    (τ_lo τ_hi_reg τ_hi : UnifiedSpace H R → Time) (p : UnifiedSpace H R) : ℝ :=
  let h := PathSample.devHost dep x
  let mLo := PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi := PathSample.hostRegime (extractHyper p.1) h (τ_hi_reg p)
  let X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))
    * (∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
        Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo + (k : ℤ))))
          * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo + (k : ℤ)))) ^ 2)
    * (min B (backlog X (τ_lo p)) ^ 2 + 2 * B * (X (τ_hi p) - X (τ_lo p)))

omit support in
theorem devPBiasBlWinSq_nonneg (dep : Deployment H R) (x : Option (Fin R)) {B : ℝ} (hB : 0 ≤ B)
    {τ_lo τ_hi_reg τ_hi : UnifiedSpace H R → Time} (hle : ∀ p, τ_lo p ≤ τ_hi p) (p : UnifiedSpace H R) :
    0 ≤ devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi p := by
  unfold devPBiasBlWinSq
  have hmono : Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x)) :=
    switchedCox_monotone _ _ _ _ _ _ _ _
  have hinc : 0 ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x) (τ_hi p)
      - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x) (τ_lo p) :=
    sub_nonneg.mpr (hmono (hle p))
  have hsum : 0 ≤ ∑ k ∈ Finset.range ((PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ_hi_reg p)
      - PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ_lo p)).toNat + 1),
      Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale
        (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ_lo p) + (k : ℤ))))
        * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign
        (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ_lo p) + (k : ℤ)))) ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have h2 : 0 ≤ min B (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep x)) (τ_lo p)) ^ 2 + 2 * B *
      (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x) (τ_hi p)
        - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x) (τ_lo p)) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hB) hinc)
  exact mul_nonneg (mul_nonneg (by positivity) hsum) h2

/-- Deterministic pointwise domination of `|pBias(m) * backlog (hostPaused h) q|` by
`Real.sqrt (devPBiasBlWinSq ...)`. -/
theorem abs_devPBias_mul_backlog_le_sqrt (dep : Deployment H R) (x : Option (Fin R)) {B : ℝ}
    (hB : 0 ≤ B) {τ_lo τ_hi_reg τ_hi : UnifiedSpace H R → Time} (p : UnifiedSpace H R)
    {t_r q : Time} (ht1 : τ_lo p ≤ t_r) (ht2 : t_r ≤ τ_hi_reg p)
    (hq1 : τ_lo p ≤ q) (hq2 : q ≤ τ_hi p)
    (hbl_le : backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep x)) q ≤ B) :
    let h := PathSample.devHost dep x
    let m := PathSample.hostRegime (extractHyper p.1) h t_r
    |PathSample.logNorm (Real.log law.pauseBias.median + law.pauseBias.slope * PathSample.xiOs (extractHyper p.1) h)
          law.pauseBias.logSd ((extractHyper p.1) (.devRegimeParam x DeviceDraw.pauseBiasScale m))
        * Real.tanh ((extractHyper p.1) (.devRegimeParam x DeviceDraw.pauseBiasSign m))
        * backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) q|
      ≤ Real.sqrt (devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi p) := by
  intro h m
  have hp : 0 < law.pauseBias.median := support.positive _ (by simp [WorldPrior.positiveInputs])
  rw [← Real.sqrt_sq (abs_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_abs]
  set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  set mLo := PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  set mHi := PathSample.hostRegime (extractHyper p.1) h (τ_hi_reg p)
  have hmLo : mLo ≤ m := by
    unfold mLo m PathSample.hostRegime regimeIdx
    exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left ht1 (PathSample.logNorm_pos _ _ _).le))
  have hmHi : m ≤ mHi := by
    unfold m mHi PathSample.hostRegime regimeIdx
    exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left ht2 (PathSample.logNorm_pos _ _ _).le))
  have hX_tame : Tame X := switchedCox_tame _ _ _ _ _ _ _ _
  have hX_mono : Monotone X := switchedCox_monotone _ _ _ _ _ _ _ _
  have hbl_step : backlog X q ≤ backlog X (τ_lo p) + (X (τ_hi p) - X (τ_lo p)) := by
    have h1 := backlog_step_le hX_tame hX_mono hq1
    have h2 : max 0 (backlog X (τ_lo p) - (q - τ_lo p)) ≤ backlog X (τ_lo p) :=
      max_le (backlog_nonneg _ _) (by linarith)
    have h3 : X q ≤ X (τ_hi p) := hX_mono hq2
    linarith
  have hbl_sq : backlog X q ^ 2
      ≤ min B (backlog X (τ_lo p)) ^ 2 + 2 * B * (X (τ_hi p) - X (τ_lo p)) := by
    have hbl_nn : 0 ≤ backlog X q := backlog_nonneg _ _
    have hbl_eq : backlog X q = min B (backlog X q) := (min_eq_right hbl_le).symm
    have hle1 : min B (backlog X q) ≤ min B (backlog X (τ_lo p)) + (X (τ_hi p) - X (τ_lo p)) := by
      have hinc_nn : 0 ≤ X (τ_hi p) - X (τ_lo p) := sub_nonneg.mpr (hX_mono (hq1.trans hq2))
      rcases le_total B (backlog X (τ_lo p)) with hBm | hBm
      · rw [min_eq_left hBm]; linarith [min_le_left B (backlog X q)]
      · rw [min_eq_right hBm]; exact (min_le_right B (backlog X q)).trans hbl_step
    have hsum2 : min B (backlog X q) + min B (backlog X (τ_lo p)) ≤ 2 * B := by
      linarith [min_le_left B (backlog X q), min_le_left B (backlog X (τ_lo p))]
    have hdiff_le : min B (backlog X q) - min B (backlog X (τ_lo p)) ≤ X (τ_hi p) - X (τ_lo p) := by
      linarith
    have hnn_sum : 0 ≤ min B (backlog X q) + min B (backlog X (τ_lo p)) :=
      add_nonneg (le_min hB hbl_nn) (le_min hB (backlog_nonneg _ _))
    have hprod : (min B (backlog X q) - min B (backlog X (τ_lo p)))
          * (min B (backlog X q) + min B (backlog X (τ_lo p)))
        ≤ (X (τ_hi p) - X (τ_lo p)) * (2 * B) := by
      rcases le_total (min B (backlog X (τ_lo p))) (min B (backlog X q)) with hd | hd
      · exact mul_le_mul hdiff_le hsum2 hnn_sum (sub_nonneg.mpr (hX_mono (hq1.trans hq2)))
      · have hneg : (min B (backlog X q) - min B (backlog X (τ_lo p)))
            * (min B (backlog X q) + min B (backlog X (τ_lo p))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) hnn_sum
        exact hneg.trans (mul_nonneg (sub_nonneg.mpr (hX_mono (hq1.trans hq2))) (by linarith))
    rw [hbl_eq]; nlinarith
  have hp_sq : (PathSample.logNorm (Real.log law.pauseBias.median + law.pauseBias.slope * PathSample.xiOs (extractHyper p.1) h)
        law.pauseBias.logSd ((extractHyper p.1) (.devRegimeParam x DeviceDraw.pauseBiasScale m))
      * Real.tanh ((extractHyper p.1) (.devRegimeParam x DeviceDraw.pauseBiasSign m))) ^ 2
      ≤ law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))
        * ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
            Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo + (k : ℤ))))
              * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo + (k : ℤ)))) ^ 2 := by
    rw [mul_pow]; unfold PathSample.logNorm
    change (Real.exp (Real.log law.pauseBias.median + law.pauseBias.slope * p.1 (.xiHostOs h)
        + law.pauseBias.logSd * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale m))) ^ 2
      * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign m)) ^ 2 ≤ _
    have hsq_eq : (Real.exp (Real.log law.pauseBias.median + law.pauseBias.slope * p.1 (.xiHostOs h)
            + law.pauseBias.logSd * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale m))) ^ 2
          * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign m)) ^ 2
        = law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))
          * (Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale m))
            * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign m)) ^ 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hp, mul_pow, mul_pow,
        ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      push_cast
      simp only [mul_assoc]
    rw [hsq_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hk_mem : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by
      rw [Finset.mem_range]; omega
    have hm_eq : m = mLo + ((m - mLo).toNat : ℤ) := by omega
    rw [hm_eq]
    exact Finset.single_le_sum
      (f := fun k : ℕ => Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo + (k : ℤ))))
        * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo + (k : ℤ)))) ^ 2)
      (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hk_mem
  rw [mul_pow]
  exact mul_le_mul hp_sq hbl_sq (sq_nonneg _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))

omit law support in
private theorem hostPaused_cells_indep_sh (h : H)
    [DecidablePred (isHostPauseDynCoord (R := R) h)]
    (v_d : (c : {c : DynCoord H R // ¬ isHostPauseDynCoord (R := R) h c}) → c.1.Val) :
    let Pd := isHostPauseDynCoord (R := R) h
    let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
    let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
    iIndepFun (fun (k : Fin 2 × ℤ) u_d =>
      if k.1 = 0 then ed.symm (u_d, v_d) (.hostPauseCells h 0 k.2)
      else ed.symm (u_d, v_d) (.hostPauseCells h 1 k.2)) μ_d := by
  let Pd := isHostPauseDynCoord (R := R) h
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
  have hcoord_Pd : ∀ (ph : Fin 2) (m : ℤ) u,
      ed.symm (u, v_d) (.hostPauseCells h ph m) = u ⟨.hostPauseCells h ph m, rfl⟩ := fun ph m u =>
    dite_eq_left (show Pd (.hostPauseCells h ph m) from rfl)
  have hind_pi : iIndepFun (fun (c : {c : DynCoord H R // Pd c})
      (u_d : (k : {c : DynCoord H R // Pd c}) → k.1.Val) => u_d c) μ_d :=
    iIndepFun_infinitePi (P := fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1)
      (X := fun _ x => x) (fun _ => measurable_id)
  let g : Fin 2 × ℤ → {c : DynCoord H R // Pd c} := fun k => ⟨.hostPauseCells h k.1 k.2, rfl⟩
  have hg_inj : Function.Injective g := fun ⟨p1, m1⟩ ⟨p2, m2⟩ heq => by
    have := congrArg Subtype.val heq
    simp only [g, DynCoord.hostPauseCells.injEq] at this
    exact Prod.ext this.2.1 this.2.2
  have heq : (fun (k : Fin 2 × ℤ) (u_d : (c : {c : DynCoord H R // Pd c}) → c.1.Val) =>
        if k.1 = 0 then ed.symm (u_d, v_d) (.hostPauseCells h 0 k.2)
        else ed.symm (u_d, v_d) (.hostPauseCells h 1 k.2)) = fun k u_d => u_d (g k) := by
    funext ⟨ph, m⟩ u_d; fin_cases ph
    · change (if (0 : Fin 2) = 0 then _ else _) = _; rw [ite_eq_left rfl, hcoord_Pd]; rfl
    · change (if (1 : Fin 2) = 0 then _ else _) = _
      rw [ite_eq_right (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)), hcoord_Pd]; rfl
  change iIndepFun (fun (k : Fin 2 × ℤ) u_d => _) μ_d; rw [heq]; exact hind_pi.precomp hg_inj

omit law support in
private theorem hostPaused_cells_law_sh (h : H) (ph : Fin 2) (m : ℤ)
    [DecidablePred (isHostPauseDynCoord (R := R) h)]
    (v_d : (c : {c : DynCoord H R // ¬ isHostPauseDynCoord (R := R) h c}) → c.1.Val) :
    let Pd := isHostPauseDynCoord (R := R) h
    let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
    let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
    HasLaw (fun u_d => ed.symm (u_d, v_d) (.hostPauseCells h ph m)) (cellsLaw 1 unitExp) μ_d := by
  let Pd := isHostPauseDynCoord (R := R) h
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  let c₀ : {c : DynCoord H R // Pd c} := ⟨.hostPauseCells h ph m, rfl⟩
  have heq : (fun u_d => ed.symm (u_d, v_d) (.hostPauseCells h ph m)) = fun u_d => u_d c₀ :=
    funext fun u_d => dite_eq_left (show Pd (.hostPauseCells h ph m) from rfl)
  change HasLaw _ (cellsLaw 1 unitExp) _; rw [heq]
  exact ⟨(measurable_pi_apply c₀).aemeasurable, Measure.infinitePi_map_eval _ c₀⟩

private def pausePeak (h : H) (m : ℤ) (θ : HyperSpace H R) : ℝ :=
  law.hostLoadCap * Real.exp (law.osLoad.intercept + 1
    + (2 * law.pauseBias.slope + law.osLoad.slope) * θ (.xiHostOs h)
    + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m))

private def pauseNow (h : H) (m : ℤ) (θ : HyperSpace H R) (u : Time) : ℝ :=
  QueueModulation.factor (θ (.hostRegimeParam h HostDraw.pauseModulation m))
    (PathSample.hostGP (extractHyper θ) h HostGP.pause u) * pausePeak h m θ

private theorem pauseNow_le (h : H) (m : ℤ) (θ : HyperSpace H R) (u : Time) :
    Real.exp (2 * law.pauseBias.slope * θ (.xiHostOs h)) *
      PathSample.hostBlockLoad (extractHyper θ) h m u 0 ≤ pauseNow h m θ u := by
  have hh : PathSample.hostBlockLoad (extractHyper θ) h m u 0 ≤ law.hostLoadCap *
      Real.exp (law.osLoad.intercept + law.osLoad.slope * θ (.xiHostOs h)
        + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m)
        + sigmoid (law.loadModulationWidth * θ (.hostRegimeParam h HostDraw.pauseModulation m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h HostGP.pause u)) := by
    unfold PathSample.hostBlockLoad
    apply mul_le_mul_of_nonneg_left _ hostCap_mem.1.le
    exact softmaxLoad_le_exp _ 0
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq ?_
  unfold pauseNow pausePeak QueueModulation.factor QueueModulation.factorAt
  rw [mul_left_comm, ← Real.exp_add, mul_left_comm (Real.exp _) law.hostLoadCap, ← Real.exp_add]
  congr 2
  ring

private theorem pauseNow_le_peak (h : H) (m : ℤ) (θ : HyperSpace H R) (u : Time) :
    pauseNow h m θ u ≤ pausePeak h m θ := by
  apply mul_le_of_le_one_left (mul_nonneg hostCap_mem.1.le (Real.exp_pos _).le)
  exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr (sigmoid_mul_tanh_le_one _ _))

private theorem pausePeak_int (h : H) (m : ℤ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (pausePeak h m θ) ∂hyperMeasure ≤
      ENNReal.ofReal fpPBiasHostLoad :=
  le_of_eq (hyper_exp2_lintegral (c1 := .xiHostOs h) (c2 := .hostRegimeParam h HostDraw.pauseLoad m)
    (fun y => y) (fun y => y) measurable_id measurable_id
    (hasLaw_hyperCoord_fp (.xiHostOs h)) (hasLaw_hyperCoord_fp (.hostRegimeParam h HostDraw.pauseLoad m))
    (by simp) hostCap_mem.1.le)

private theorem pauseNow_envelope (h : H) (m : ℤ) :
    QueueModulation.Envelope (∅ : Set (HyperCoord H R)) (pauseNow h m) fpPBiasHostLoadInc := by
  let S : Set (HyperCoord H R) := {.xiHostOs h} ∪ {.hostRegimeParam h HostDraw.pauseLoad m}
  have hp : Reads S (pausePeak h m) :=
    ((Reads.coord (.xiHostOs h)).pair (Reads.coord (.hostRegimeParam h HostDraw.pauseLoad m))).comp
      (v := fun p : ℝ × ℝ => law.hostLoadCap * Real.exp (law.osLoad.intercept + 1
        + (2 * law.pauseBias.slope + law.osLoad.slope) * p.1 + law.osLoad.sd * p.2)) (by fun_prop)
  have hg : Driver ({.hostModGP h HostGP.pause} ∪ {.hostModTimeG h HostGP.pause})
      (fun θ : HyperSpace H R => PathSample.hostGP (extractHyper θ) h HostGP.pause) :=
    QueueModulation.driver law.hostModulationTime (Reads.coord (.hostModGP h HostGP.pause))
      (Reads.coord (.hostModTimeG h HostGP.pause)) (by simp) (hasLaw_hyperCoord_fp _)
  exact QueueModulation.modulated (Reads.coord (.hostRegimeParam h HostDraw.pauseModulation m))
    (hasLaw_hyperCoord_fp _) hg hp (by simp)
    (by simp [S, HostDraw.pauseModulation, HostDraw.pauseLoad]) (by simp) (pausePeak_int h m)

private theorem pbias_termA_le (h : H) {B : ℝ} (hB : 0 ≤ B)
    {τ_lo : UnifiedSpace H R → Time} (hlo_m : Measurable τ_lo)
    {W_out : UnifiedSpace H R → ℝ≥0∞} (hWo_m : Measurable W_out)
    [DecidablePred (isHostPauseHyperCoord (R := R) h)]
    [DecidablePred (isHostPauseDynCoord (R := R) h)]
    (hWo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = W_out ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hlo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d))) :
    ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (min B (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (τ_lo p)) ^ 2)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (B ^ 2 * fpPBiasHostLoad + 2 * B * (backlogFactor WorldPrior.hostLoadCap * fpPBiasHostCvar))
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
  let Ph := isHostPauseHyperCoord (R := R) h
  let Pd := isHostPauseDynCoord (R := R) h
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  have hbl_m : Measurable fun p => backlog (X p) (τ_lo p) := measurable_backlog_hostPaused h hlo_m
  have hxi_m : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
  have hcoord_Ph : ∀ {c : HyperCoord H R} (hc : Ph c) u v₁ v₂, eh.symm (u, v₁) c = eh.symm (u, v₂) c :=
    fun {c} hc u v₁ v₂ => by
      have h1 : eh.symm (u, v₁) c = u ⟨c, hc⟩ := dite_eq_left hc
      have h2 : eh.symm (u, v₂) c = u ⟨c, hc⟩ := dite_eq_left hc
      exact h1.trans h2.symm
  have hcoord_nPh : ∀ {c : HyperCoord H R} (hc : ¬ Ph c) u₁ u₂ v, eh.symm (u₁, v) c = eh.symm (u₂, v) c :=
    fun {c} hc u₁ u₂ v => by
      have h1 : eh.symm (u₁, v) c = v ⟨c, hc⟩ := dite_eq_right hc
      have h2 : eh.symm (u₂, v) c = v ⟨c, hc⟩ := dite_eq_right hc
      exact h1.trans h2.symm
  let sw : HyperSpace H R → Time → ℝ := fun θ => pausedPath (θ (.swHostCells h))
  let lamSw : HyperSpace H R → ℝ := fun θ => PathSample.hostSwRate (extractHyper θ) h
  let mean₁ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₁ (extractHyper θ) h m
  let mean₂ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₂ (extractHyper θ) h m
  let rate₁ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    w * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let rate₂ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    (1 - w) * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let W_in : HyperSpace H R → ℝ := fun θ => Real.exp ((2 * law.pauseBias.slope) * θ (.xiHostOs h))
  have hcont_bl : ∀ (θ : HyperSpace H R) (m : ℤ),
      Continuous (fun t => PathSample.hostBlockLoad (extractHyper θ) h m t 0) :=
    fun θ m => UnifiedWorld.continuous_hostBlockLoad h θ m 0
  have hden_pos : ∀ (θ : HyperSpace H R) (m : ℤ), 0 < PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
      + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m :=
    fun θ m => hostPauseDenom_pos_sh θ h m
  have hload_id : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u
      = PathSample.hostBlockLoad (extractHyper θ) h m u 0 := fun θ m u =>
    twoPhase_load_identity (sigmoid_pos _) (sigmoid_lt_one _)
      (PathSample.logNorm_pos _ _ _) (PathSample.logNorm_pos _ _ _)
  have hvar_id : ∀ θ m u, 2 * (mean₁ θ m ^ 2 * rate₁ θ m u + mean₂ θ m ^ 2 * rate₂ θ m u)
      ≤ 2 * PathSample.hostBlockLoad (extractHyper θ) h m u 0 * (mean₁ θ m + mean₂ θ m) := fun θ m u => by
    dsimp only [rate₁, rate₂]
    have hdp := hden_pos θ m
    have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
    have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
    have hm1 : 0 < mean₁ θ m := PathSample.logNorm_pos _ _ _
    have hm2 : 0 < mean₂ θ m := PathSample.logNorm_pos _ _ _
    have hld : 0 ≤ PathSample.hostBlockLoad (extractHyper θ) h m u 0 :=
      (hostBlockLoad_mem (extractHyper θ) h m u 0).1.le
    rw [show 2 * (mean₁ θ m ^ 2 * (PathSample.hostPauseWeight (extractHyper θ) h m
          * PathSample.hostBlockLoad (extractHyper θ) h m u 0
          / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
            + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
        + mean₂ θ m ^ 2 * ((1 - PathSample.hostPauseWeight (extractHyper θ) h m)
          * PathSample.hostBlockLoad (extractHyper θ) h m u 0
          / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
            + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m)))
        = (2 * PathSample.hostBlockLoad (extractHyper θ) h m u 0
          * (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m ^ 2
            + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m ^ 2))
          / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
            + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m) by ring]
    rw [div_le_iff₀ hdp]
    have hinner : PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m ^ 2
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m ^ 2
      ≤ (mean₁ θ m + mean₂ θ m) * (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m) := by nlinarith
    nlinarith
  have hc := hostCap_mem.1
  have hd₁ : 0 < law.osPause.first := support.positive _ (by simp [WorldPrior.positiveInputs])
  have hd₂ : 0 < law.osPause.second := support.positive _ (by simp [WorldPrior.positiveInputs])
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m => pausePeak h m θ
  let V_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    2 * (law.hostLoadCap * law.osPause.first * Real.exp (law.osLoad.intercept + 1 + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) * θ (.xiHostOs h)
      + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m) + law.osPause.logSd * θ (.hostRegimeParam h HostDraw.pauseFirst m))
    + law.hostLoadCap * law.osPause.second * Real.exp (law.osLoad.intercept + 1 + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) * θ (.xiHostOs h)
      + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m) + law.osPause.logSd * θ (.hostRegimeParam h HostDraw.pauseSecond m)))
  have hL_le : ∀ θ m u, W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) ≤ L_cap θ m := by
    intro θ m u; rw [hload_id]
    exact (pauseNow_le h m θ u).trans (pauseNow_le_peak h m θ u)
  have hV_le : ∀ θ m u, W_in θ * (2 * (mean₁ θ m ^ 2 * rate₁ θ m u + mean₂ θ m ^ 2 * rate₂ θ m u))
      ≤ V_cap θ m := by
    intro θ m u
    have hv1 := mul_le_mul_of_nonneg_left (hvar_id θ m u) (Real.exp_pos ((2 * law.pauseBias.slope) * θ (.xiHostOs h))).le
    have hbl_le : W_in θ * PathSample.hostBlockLoad (extractHyper θ) h m u 0 ≤ L_cap θ m := by
      rw [← hload_id]; exact hL_le θ m u
    have hm1_e : L_cap θ m * mean₁ θ m
        = law.hostLoadCap * law.osPause.first * Real.exp (law.osLoad.intercept + 1 + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) * θ (.xiHostOs h)
          + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m) + law.osPause.logSd * θ (.hostRegimeParam h HostDraw.pauseFirst m)) := by
      dsimp only [L_cap, pausePeak, mean₁, PathSample.hostPauseMean₁,
        PathSample.logNorm, PathSample.xiOs, extractHyper, extractHyperCoord, id]
      simp only [add_mul, Real.exp_add, Real.exp_log hd₁]
      ring
    have hm2_e : L_cap θ m * mean₂ θ m
        = law.hostLoadCap * law.osPause.second * Real.exp (law.osLoad.intercept + 1 + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) * θ (.xiHostOs h)
          + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m) + law.osPause.logSd * θ (.hostRegimeParam h HostDraw.pauseSecond m)) := by
      dsimp only [L_cap, pausePeak, mean₂, PathSample.hostPauseMean₂,
        PathSample.logNorm, PathSample.xiOs, extractHyper, extractHyperCoord, id]
      simp only [add_mul, Real.exp_add, Real.exp_log hd₂]
      ring
    have hpos_m : 0 ≤ mean₁ θ m + mean₂ θ m :=
      add_nonneg (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _).le
    dsimp only [V_cap]
    calc W_in θ * (2 * (mean₁ θ m ^ 2 * rate₁ θ m u + mean₂ θ m ^ 2 * rate₂ θ m u))
        ≤ W_in θ * (2 * PathSample.hostBlockLoad (extractHyper θ) h m u 0 * (mean₁ θ m + mean₂ θ m)) := hv1
      _ = 2 * ((W_in θ * PathSample.hostBlockLoad (extractHyper θ) h m u 0) * (mean₁ θ m + mean₂ θ m)) := by ring
      _ ≤ 2 * (L_cap θ m * (mean₁ θ m + mean₂ θ m)) := by gcongr
      _ = 2 * (L_cap θ m * mean₁ θ m + L_cap θ m * mean₂ θ m) := by ring
      _ = _ := by rw [hm1_e, hm2_e]
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal fpPBiasHostLoad :=
    fun m => pausePeak_int h m
  have hV_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpPBiasHostCvar) := fun m => by
    have h3e : ∀ (idx : HostDraw) (c₀ : ℝ), idx ≠ HostDraw.pauseLoad → 0 ≤ c₀ →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (c₀ * Real.exp (law.osLoad.intercept + 1 + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) * θ (.xiHostOs h)
          + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m) + law.osPause.logSd * θ (.hostRegimeParam h idx m)))
          ∂hyperMeasure
        = ENNReal.ofReal (c₀ * Real.exp (law.osLoad.intercept + 1 + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) ^ 2 / 2
          + law.osLoad.sd ^ 2 / 2 + law.osPause.logSd ^ 2 / 2)) := fun idx c₀ hne hc₀ =>
      hyper_exp3_lintegral (c1 := .xiHostOs h) (c2 := .hostRegimeParam h HostDraw.pauseLoad m)
        (c3 := .hostRegimeParam h idx m) (fun y => y) (fun y => y) (fun y => y) measurable_id measurable_id measurable_id
        (hasLaw_hyperCoord_fp (.xiHostOs h)) (hasLaw_hyperCoord_fp (.hostRegimeParam h HostDraw.pauseLoad m))
        (hasLaw_hyperCoord_fp (.hostRegimeParam h idx m))
        (by simp) (by simp) (by simp [hne.symm]) hc₀
    have hrew : ∀ θ, ENNReal.ofReal (V_cap θ m)
        = ENNReal.ofReal (2 * (law.hostLoadCap * law.osPause.first) * Real.exp (law.osLoad.intercept + 1 + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) * θ (.xiHostOs h)
            + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m) + law.osPause.logSd * θ (.hostRegimeParam h HostDraw.pauseFirst m)))
          + ENNReal.ofReal (2 * (law.hostLoadCap * law.osPause.second) * Real.exp (law.osLoad.intercept + 1 + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) * θ (.xiHostOs h)
            + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m) + law.osPause.logSd * θ (.hostRegimeParam h HostDraw.pauseSecond m))) := fun θ => by
      dsimp only [V_cap]; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    simp_rw [hrew]
    have hm4 : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (2 * (law.hostLoadCap * law.osPause.first) * Real.exp (law.osLoad.intercept + 1 + (2 * law.pauseBias.slope + law.osLoad.slope + law.osPause.slope) * θ (.xiHostOs h)
          + law.osLoad.sd * θ (.hostRegimeParam h HostDraw.pauseLoad m) + law.osPause.logSd * θ (.hostRegimeParam h HostDraw.pauseFirst m))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h HostDraw.pauseLoad m : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h HostDraw.pauseFirst m : HyperCoord H R))))))
    rw [lintegral_add_left hm4, h3e HostDraw.pauseFirst _ (by decide) (by positivity),
      h3e HostDraw.pauseSecond _ (by decide) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    unfold fpPBiasHostCvar; ring
  refine lintegral_min_sq_of_tail_le
    (hWp_m := hWo_m.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul hxi_m))))
    (hZ_m := hbl_m) (hZ_nn := fun p => backlog_nonneg _ _) hB
    (by unfold fpPBiasHostLoad; positivity)
    (mul_nonneg hostFactor_pos.le (by unfold fpPBiasHostCvar; positivity))
    fun t ht _ => ?_
  have hraw := switchedCox_unified_weighted_backlog_gt_le Ph Pd
    (sw := sw) (lamSw := lamSw) (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun u₁ u₂ v => by dsimp only [sw]; rw [hcoord_nPh (by simp [Ph, isHostPauseHyperCoord]) u₁ u₂ v])
    (fun u₁ u₂ v => by
      dsimp only [lamSw]; unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hcoord_nPh (by simp [Ph, isHostPauseHyperCoord]) u₁ u₂ v])
    (rate₁ := rate₁) (rate₂ := rate₂) (mean₁ := mean₁) (mean₂ := mean₂)
    (M₁ := fun θ m => PathSample.hostPauseWeight (extractHyper θ) h m * law.hostLoadCap
      / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
    (M₂ := fun θ m => (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * law.hostLoadCap
      / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
    (fun θ m => (continuous_const.mul (hcont_bl θ m)).div_const _)
    (fun θ m => (continuous_const.mul (hcont_bl θ m)).div_const _)
    (fun θ m u => div_nonneg (mul_nonneg (sigmoid_pos _).le ((hostBlockLoad_mem (extractHyper θ) h m u 0).1.le))
      (hden_pos θ m).le)
    (fun θ m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (sigmoid_lt_one _).le)
      ((hostBlockLoad_mem (extractHyper θ) h m u 0).1.le)) (hden_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hostBlockLoad_mem (extractHyper θ) h m u 0).2.le (sigmoid_pos _).le) (hden_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hostBlockLoad_mem (extractHyper θ) h m u 0).2.le (sub_nonneg.mpr (sigmoid_lt_one _).le))
      (hden_pos θ m).le)
    (fun θ m => (PathSample.logNorm_pos _ _ _).le) (fun θ m => (PathSample.logNorm_pos _ _ _).le)
    hostCap_mem (fun θ m u => by rw [hload_id]; exact (hostBlockLoad_mem (extractHyper θ) h m u 0).2.le)
    (cell₁ := fun ω m => ω (.hostPauseCells h 0 m)) (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
    (hostPaused_cells_indep_sh h)
    (fun v_d m => hostPaused_cells_law_sh h 0 m v_d)
    (fun v_d m => hostPaused_cells_law_sh h 1 m v_d)
    hWo_m hWo_ind (fun _ => (Real.exp_pos _).le)
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))))
    (L_cap := L_cap) (V_cap := V_cap) (E_load := fpPBiasHostLoad) (C_var := fpPBiasHostCvar)
    (fun _ _ => by dsimp only [L_cap, pausePeak]; positivity) (fun _ _ => by dsimp only [V_cap]; positivity)
    (by unfold fpPBiasHostLoad; positivity) (by unfold fpPBiasHostCvar; positivity)
    hL_le hV_le
    (fun m u v₁ v₂ => by
      dsimp only [L_cap, pausePeak]
      rw [hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h HostDraw.pauseLoad m) from ⟨rfl, by decide⟩) u v₁ v₂])
    (fun m u v₁ v₂ => by
      dsimp only [V_cap]
      rw [hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h HostDraw.pauseLoad m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h HostDraw.pauseFirst m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h HostDraw.pauseSecond m) from ⟨rfl, by decide⟩) u v₁ v₂])
    (fun m => measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h HostDraw.pauseLoad m : HyperCoord H R))))))
    (fun m => measurable_const.mul
      ((measurable_const.mul (Real.measurable_exp.comp
        (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h HostDraw.pauseLoad m : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h HostDraw.pauseFirst m : HyperCoord H R)))))).add
       (measurable_const.mul (Real.measurable_exp.comp
        (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h HostDraw.pauseLoad m : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h HostDraw.pauseSecond m : HyperCoord H R))))))))
    hL_int hV_int hlo_ind ht (by
      have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
          (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
        fun p => (hostPaused_eq_switchedCox_sh h p).symm
      simp_rw [hX_sc]; exact measurableSet_lt measurable_const hbl_m)
  have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
      (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
      (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
    fun p => (hostPaused_eq_switchedCox_sh h p).symm
  simp_rw [hX_sc] at hraw; exact hraw

private theorem pbias_termB_le (h : H) {B W_inc : ℝ} (hB : 0 ≤ B)
    {τ_lo τ_hi : UnifiedSpace H R → Time} (hlo_m : Measurable τ_lo) (hhi_m : Measurable τ_hi)
    (hle2 : ∀ p, τ_lo p ≤ τ_hi p) (hwid_i : ∀ p, τ_hi p - τ_lo p ≤ W_inc)
    {W_out : UnifiedSpace H R → ℝ≥0∞} (hWo_m : Measurable W_out)
    [DecidablePred (isHostPauseHyperCoord (R := R) h)]
    [DecidablePred (isHostPauseDynCoord (R := R) h)]
    (hWo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = W_out ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hlo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hhi_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_hi ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) h)
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d))) :
    ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (2 * B * (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ_hi p)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (τ_lo p)))
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (2 * B * W_inc * fpPBiasHostLoadInc)
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
  let Ph := isHostPauseHyperCoord (R := R) h
  let Pd := isHostPauseDynCoord (R := R) h
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  have hX_lo_m : Measurable fun p => X p (τ_lo p) := measurable_hostPaused_at h hlo_m
  have hX_hi_m : Measurable fun p => X p (τ_hi p) := measurable_hostPaused_at h hhi_m
  have hcoord_Ph : ∀ {c : HyperCoord H R} (hc : Ph c) u v₁ v₂, eh.symm (u, v₁) c = eh.symm (u, v₂) c :=
    fun {c} hc u v₁ v₂ => by
      have h1 : eh.symm (u, v₁) c = u ⟨c, hc⟩ := dite_eq_left hc
      have h2 : eh.symm (u, v₂) c = u ⟨c, hc⟩ := dite_eq_left hc
      exact h1.trans h2.symm
  have hcoord_nPh : ∀ {c : HyperCoord H R} (hc : ¬ Ph c) u₁ u₂ v, eh.symm (u₁, v) c = eh.symm (u₂, v) c :=
    fun {c} hc u₁ u₂ v => by
      have h1 : eh.symm (u₁, v) c = v ⟨c, hc⟩ := dite_eq_right hc
      have h2 : eh.symm (u₂, v) c = v ⟨c, hc⟩ := dite_eq_right hc
      exact h1.trans h2.symm
  let sw : HyperSpace H R → Time → ℝ := fun θ => pausedPath (θ (.swHostCells h))
  let lamSw : HyperSpace H R → ℝ := fun θ => PathSample.hostSwRate (extractHyper θ) h
  let mean₁ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₁ (extractHyper θ) h m
  let mean₂ : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.hostPauseMean₂ (extractHyper θ) h m
  let rate₁ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    w * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let rate₂ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    (1 - w) * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / (w * mean₁ θ m + (1 - w) * mean₂ θ m)
  let W_in : HyperSpace H R → ℝ := fun θ => Real.exp ((2 * law.pauseBias.slope) * θ (.xiHostOs h))
  have hcont_bl : ∀ (θ : HyperSpace H R) (m : ℤ),
      Continuous (fun t => PathSample.hostBlockLoad (extractHyper θ) h m t 0) :=
    fun θ m => UnifiedWorld.continuous_hostBlockLoad h θ m 0
  have hden_pos : ∀ (θ : HyperSpace H R) (m : ℤ), 0 < PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
      + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m :=
    fun θ m => hostPauseDenom_pos_sh θ h m
  have hload_id : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u
      = PathSample.hostBlockLoad (extractHyper θ) h m u 0 := fun θ m u =>
    twoPhase_load_identity (sigmoid_pos _) (sigmoid_lt_one _)
      (PathSample.logNorm_pos _ _ _) (PathSample.logNorm_pos _ _ _)
  let L_u : HyperSpace H R → ℤ → Time → ℝ := fun θ m u => pauseNow h m θ u
  have hLu_le : ∀ θ m u, W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) ≤ L_u θ m u := by
    intro θ m u
    rw [hload_id]
    exact pauseNow_le h m θ u
  have hLu_m : ∀ m, Measurable fun q : HyperSpace H R × Time => L_u q.1 m q.2 :=
    fun m => (pauseNow_envelope h m).joint
  have hLu_int : ∀ m u, ∫⁻ θ, ENNReal.ofReal (L_u θ m u) ∂hyperMeasure
      ≤ ENNReal.ofReal fpPBiasHostLoadInc := fun m => (pauseNow_envelope h m).mean
  have hinc_raw := switchedCox_unified_weighted_inc_le Ph Pd
    (sw := sw) (lamSw := lamSw) (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun u₁ u₂ v => by dsimp only [sw]; rw [hcoord_nPh (by simp [Ph, isHostPauseHyperCoord]) u₁ u₂ v])
    (fun u₁ u₂ v => by
      dsimp only [lamSw]; unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hcoord_nPh (by simp [Ph, isHostPauseHyperCoord]) u₁ u₂ v])
    (rate₁ := rate₁) (rate₂ := rate₂) (mean₁ := mean₁) (mean₂ := mean₂)
    (M₁ := fun θ m => PathSample.hostPauseWeight (extractHyper θ) h m * law.hostLoadCap
      / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
    (M₂ := fun θ m => (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * law.hostLoadCap
      / (PathSample.hostPauseWeight (extractHyper θ) h m * mean₁ θ m
        + (1 - PathSample.hostPauseWeight (extractHyper θ) h m) * mean₂ θ m))
    (fun θ m => (continuous_const.mul (hcont_bl θ m)).div_const _)
    (fun θ m => (continuous_const.mul (hcont_bl θ m)).div_const _)
    (fun θ m u => div_nonneg (mul_nonneg (sigmoid_pos _).le ((hostBlockLoad_mem (extractHyper θ) h m u 0).1.le))
      (hden_pos θ m).le)
    (fun θ m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (sigmoid_lt_one _).le)
      ((hostBlockLoad_mem (extractHyper θ) h m u 0).1.le)) (hden_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hostBlockLoad_mem (extractHyper θ) h m u 0).2.le (sigmoid_pos _).le) (hden_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hostBlockLoad_mem (extractHyper θ) h m u 0).2.le (sub_nonneg.mpr (sigmoid_lt_one _).le))
      (hden_pos θ m).le)
    (fun θ m => (PathSample.logNorm_pos _ _ _).le) (fun θ m => (PathSample.logNorm_pos _ _ _).le)
    (cell₁ := fun ω m => ω (.hostPauseCells h 0 m)) (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
    (fun v_d m => hostPaused_cells_law_sh h 0 m v_d)
    (fun v_d m => hostPaused_cells_law_sh h 1 m v_d)
    hWo_m hWo_ind (fun _ => (Real.exp_pos _).le)
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))))
    (L_u := L_u) (E_load := fpPBiasHostLoadInc) (W := W_inc)
    pause_nonneg.2.1
    hLu_le
    (fun m u_t u v₁ v₂ => by
      dsimp only [L_u, pauseNow, pausePeak]; unfold PathSample.hostGP PathSample.logNorm extractHyper extractHyperCoord; dsimp only
      rw [hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h HostDraw.pauseLoad m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostRegimeParam h HostDraw.pauseModulation m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostModGP h HostGP.pause) from ⟨rfl, rfl⟩) u v₁ v₂,
        hcoord_Ph (show Ph (.hostModTimeG h HostGP.pause) from ⟨rfl, rfl⟩) u v₁ v₂])
    hLu_m hLu_int hle2 hwid_i hlo_ind hhi_ind
    (by have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
          (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
          fun p => (hostPaused_eq_switchedCox_sh h p).symm
        simp_rw [hX_sc]; exact hX_lo_m)
    (by have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
          (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
          fun p => (hostPaused_eq_switchedCox_sh h p).symm
        simp_rw [hX_sc]; exact hX_hi_m)
  have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1)
      (mean₁ p.1) (mean₂ p.1) (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
      (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = X p :=
    fun p => (hostPaused_eq_switchedCox_sh h p).symm
  simp_rw [hX_sc] at hinc_raw
  have hpull2B : ∀ p, W_out p * ENNReal.ofReal (W_in p.1) * ENNReal.ofReal (2 * B * (X p (τ_hi p) - X p (τ_lo p)))
      = ENNReal.ofReal (2 * B)
        * (W_out p * ENNReal.ofReal (W_in p.1 * (X p (τ_hi p) - X p (τ_lo p)))) := fun p => by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * B),
      ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
  change ∫⁻ p : UnifiedSpace H R, W_out p * ENNReal.ofReal (W_in p.1)
      * ENNReal.ofReal (2 * B * (X p (τ_hi p) - X p (τ_lo p))) ∂unifiedMeasure ≤ _
  simp_rw [hpull2B]
  rw [lintegral_const_mul' (ENNReal.ofReal (2 * B)) _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left hinc_raw zero_le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * B)]
  congr 2; ring

omit support in
private theorem pbias_step1_le (dep : Deployment H R) (x : Option (Fin R))
    {τ_lo τ_hi_reg : UnifiedSpace H R → Time}
    (hlo_m : Measurable τ_lo) (hhr_m : Measurable τ_hi_reg)
    {blFac : UnifiedSpace H R → ℝ}
    (hblFac_nn : ∀ p, 0 ≤ blFac p) (hblFac_m : Measurable blFac)
    (hlo_noScale : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasScale m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noScale : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasScale m, θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hbl_noScale : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasScale m, θ₁ c = θ₂ c) →
      blFac (θ₁, ω) = blFac (θ₂, ω))
    (hlo_noSign : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasSign m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noSign : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasSign m, θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hbl_noSign : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasSign m, θ₁ c = θ₂ c) →
      blFac (θ₁, ω) = blFac (θ₂, ω)) :
    let h := PathSample.devHost dep x
    let mLo : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
    let mHi : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_hi_reg p)
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))
          * (∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
              Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo p + (k : ℤ))))
                * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo p + (k : ℤ)))) ^ 2) * blFac p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal fpPBiasTanhSq
        * ∫⁻ p : UnifiedSpace H R,
            (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
              * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)))
              * ENNReal.ofReal (blFac p) ∂unifiedMeasure := by
  intro h mLo mHi
  have hmLo_m : Measurable mLo := fp_measurable_hostRegime h hlo_m
  have hmHi_m : Measurable mHi := fp_measurable_hostRegime h hhr_m
  have htsum_eq : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))
          * (∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
              Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo p + (k : ℤ))))
                * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo p + (k : ℤ)))) ^ 2) * blFac p)
        = ∑' k : ℕ,
            ((if k < (mHi p - mLo p).toNat + 1 then
                ENNReal.ofReal (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)) * blFac p)
              else 0)
              * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo p + (k : ℤ))))))
            * ENNReal.ofReal (Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo p + (k : ℤ)))) ^ 2) := fun p => by
    have hreord : law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))
          * (∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
              Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo p + (k : ℤ))))
                * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo p + (k : ℤ)))) ^ 2) * blFac p
        = (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)) * blFac p)
          * ∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
              Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo p + (k : ℤ))))
                * Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo p + (k : ℤ)))) ^ 2 := by ring
    rw [hreord, ENNReal.ofReal_mul (mul_nonneg (by positivity) (hblFac_nn p)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      Finset.mul_sum, tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left (Finset.mem_range.mp hk), ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
    · intro k hk
      rw [ite_eq_right (by simpa [Finset.mem_range] using hk), zero_mul, zero_mul]
  have hxi_m : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
  have hcnt_m : Measurable fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi_m.sub hmLo_m)).add measurable_const
  have hW_m : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      if k < (mHi p - mLo p).toNat + 1 then
        ENNReal.ofReal (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)) * blFac p)
      else 0 := fun k =>
    Measurable.ite (measurableSet_lt measurable_const hcnt_m)
      (ENNReal.measurable_ofReal.comp
        (((Real.measurable_exp.comp (measurable_const.mul hxi_m)).const_mul _).mul hblFac_m))
      measurable_const
  have hScale_m : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo p + (k : ℤ))))) := fun k => by
    let f : ℤ → HyperSpace H R → ℝ≥0∞ := fun m θ =>
      ENNReal.ofReal (Real.exp ((2 * law.pauseBias.logSd) * θ (.devRegimeParam x DeviceDraw.pauseBiasScale m)))
    exact @measurable_regime_apply (UnifiedSpace H R) _ (HyperSpace H R) ℝ≥0∞ _ _ f
      (fun m => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_pi_apply (HyperCoord.devRegimeParam x DeviceDraw.pauseBiasScale m : HyperCoord H R)))))
      (fun p => mLo p + (k : ℤ)) Prod.fst (hmLo_m.add measurable_const) measurable_fst
  have htanh_m : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hSign_m : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo p + (k : ℤ)))) ^ 2) := fun k => by
    let f : ℤ → HyperSpace H R → ℝ≥0∞ := fun m θ =>
      ENNReal.ofReal (Real.tanh (θ (.devRegimeParam x DeviceDraw.pauseBiasSign m)) ^ 2)
    exact @measurable_regime_apply (UnifiedSpace H R) _ (HyperSpace H R) ℝ≥0∞ _ _ f
      (fun m => ENNReal.measurable_ofReal.comp ((htanh_m.comp
        (measurable_pi_apply (HyperCoord.devRegimeParam x DeviceDraw.pauseBiasSign m : HyperCoord H R))).pow_const 2))
      (fun p => mLo p + (k : ℤ)) Prod.fst (hmLo_m.add measurable_const) measurable_fst
  simp_rw [htsum_eq]
  have hm_k : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ((if k < (mHi p - mLo p).toNat + 1 then
          ENNReal.ofReal (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)) * blFac p)
        else 0)
        * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo p + (k : ℤ))))))
      * ENNReal.ofReal (Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo p + (k : ℤ)))) ^ 2) := fun k =>
    ((hW_m k).mul (hScale_m k)).mul (hSign_m k)
  rw [lintegral_tsum fun k => (hm_k k).aemeasurable]
  have hper_k : ∀ k : ℕ,
      ∫⁻ p : UnifiedSpace H R,
          ((if k < (mHi p - mLo p).toNat + 1 then
              ENNReal.ofReal (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)) * blFac p)
            else 0)
            * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo p + (k : ℤ))))))
          * ENNReal.ofReal (Real.tanh (p.1 (.devRegimeParam x DeviceDraw.pauseBiasSign (mLo p + (k : ℤ)))) ^ 2) ∂unifiedMeasure
        ≤ ENNReal.ofReal (fpTanhSqBound * Real.exp ((2 * law.pauseBias.logSd) ^ 2 / 2))
          * ∫⁻ p : UnifiedSpace H R,
              (if k < (mHi p - mLo p).toNat + 1 then
                ENNReal.ofReal (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)) * blFac p)
              else 0) ∂unifiedMeasure := fun k => by
    have h7 := lintegral_unified_regime_apply_le (c := fun m => .devRegimeParam x DeviceDraw.pauseBiasSign m)
      (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (W := fun p : UnifiedSpace H R => (if k < (mHi p - mLo p).toNat + 1 then
          ENNReal.ofReal (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)) * blFac p)
        else 0) * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.logSd) * p.1 (.devRegimeParam x DeviceDraw.pauseBiasScale (mLo p + (k : ℤ))))))
      (M := fun p : UnifiedSpace H R => mLo p + (k : ℤ))
      ((hW_m k).mul (hScale_m k)) (hmLo_m.add measurable_const)
      (fun m θ₁ θ₂ ω hne' => by
        have hlo := hlo_noSign m θ₁ θ₂ ω hne'
        have hhr := hhr_noSign m θ₁ θ₂ ω hne'
        have hbl := hbl_noSign m θ₁ θ₂ ω hne'
        have hm1 : mLo (θ₁, ω) = mLo (θ₂, ω) := by
          unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hlo]
        have hm2 : mHi (θ₁, ω) = mHi (θ₂, ω) := by
          unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hhr]
        exact Prod.ext (by
          dsimp only
          rw [hm1, hm2, hbl, hne' (.xiHostOs h) (by simp), hne' (.devRegimeParam x DeviceDraw.pauseBiasScale _) (by simp [DeviceDraw.pauseBiasScale, DeviceDraw.pauseBiasSign])])
          (by dsimp only; rw [hm1]))
      (f := fun z => ENNReal.ofReal (Real.tanh z ^ 2))
      (ENNReal.measurable_ofReal.comp (htanh_m.pow_const 2)) lintegral_tanh_sq_gaussian_le
    have h6 := lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x DeviceDraw.pauseBiasScale m)
      (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (M := fun p : UnifiedSpace H R => mLo p + (k : ℤ))
      (hW_m k) (hmLo_m.add measurable_const)
      (fun m θ₁ θ₂ ω hne' => by
        have hlo := hlo_noScale m θ₁ θ₂ ω hne'
        have hhr := hhr_noScale m θ₁ θ₂ ω hne'
        have hbl := hbl_noScale m θ₁ θ₂ ω hne'
        have hm1 : mLo (θ₁, ω) = mLo (θ₂, ω) := by
          unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hlo]
        have hm2 : mHi (θ₁, ω) = mHi (θ₂, ω) := by
          unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hhr]
        exact Prod.ext (by dsimp only; rw [hm1, hm2, hbl, hne' (.xiHostOs h) (by simp)])
          (by dsimp only; rw [hm1])) (2 * law.pauseBias.logSd)
    refine h7.trans (le_of_eq ?_)
    rw [h6,
      ← mul_assoc, mul_right_comm, ← ENNReal.ofReal_mul fpTanhSqBound_pos.le]
  refine (tsum_le_tsum hper_k).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun k => (hW_m k).aemeasurable]
  have hsum_nat : ∀ p : UnifiedSpace H R,
      (∑' k : ℕ, if k < (mHi p - mLo p).toNat + 1 then
          ENNReal.ofReal (law.pauseBias.median ^ 2 * Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)) * blFac p)
        else 0)
      = ENNReal.ofReal (law.pauseBias.median ^ 2)
        * ((((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
          * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (blFac p)) := fun p => by
    rw [tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1))
      (fun k hk => ite_eq_right (by simpa [Finset.mem_range] using hk))]
    rw [Finset.sum_congr rfl (fun k hk => ite_eq_left (Finset.mem_range.mp hk)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  simp_rw [hsum_nat]
  rw [lintegral_const_mul' (ENNReal.ofReal (law.pauseBias.median ^ 2)) _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul (by have := fpTanhSqBound_pos; positivity)]
  refine le_of_eq (congrArg (· * _) (congrArg ENNReal.ofReal ?_))
  unfold fpPBiasTanhSq; ring

/-- Joint second moment over a bounded random window. The endpoints must
ignore host pauses, the host switch cells and the two pause response marks. -/
theorem unified_devPBiasBlWinSq_le (dep : Deployment H R) (x : Option (Fin R))
    {B W_reg W_inc : ℝ} (hB : 0 ≤ B) (hWr : 0 ≤ W_reg) (hWi : 0 ≤ W_inc)
    {τ_lo τ_hi_reg τ_hi : UnifiedSpace H R → Time}
    (hlo_m : Measurable τ_lo) (hhr_m : Measurable τ_hi_reg) (hhi_m : Measurable τ_hi)
    (hle1 : ∀ p, τ_lo p ≤ τ_hi_reg p) (hle2 : ∀ p, τ_lo p ≤ τ_hi p)
    (hwid_r : ∀ p, τ_hi_reg p - τ_lo p ≤ W_reg) (hwid_i : ∀ p, τ_hi p - τ_lo p ≤ W_inc)
    [DecidablePred (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))]
    [DecidablePred (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))]
    (hlo_noSw : ∀ θ₁ θ₂ ω, (∀ c ≠ .swHostCells (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noSw : ∀ θ₁ θ₂ ω, (∀ c ≠ .swHostCells (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hlo_noScale : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasScale m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noScale : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasScale m, θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hhi_noScale : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasScale m, θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noSign : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasSign m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhr_noSign : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasSign m, θ₁ c = θ₂ c) →
      τ_hi_reg (θ₁, ω) = τ_hi_reg (θ₂, ω))
    (hhi_noSign : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x DeviceDraw.pauseBiasSign m, θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_lo ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hhr_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi_reg ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_hi_reg ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hhi_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_hi ((splitPiEquiv (isHostPauseHyperCoord (R := R) (PathSample.devHost dep x))
            (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
          (splitPiEquiv (isHostPauseDynCoord (R := R) (PathSample.devHost dep x))
            (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d))) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpPBiasBacklogSq B W_reg W_inc) := by
  let h := PathSample.devHost dep x
  let Ph := isHostPauseHyperCoord (R := R) h
  let Pd := isHostPauseDynCoord (R := R) h
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  let mLo : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_hi_reg p)
  have hmLo_m : Measurable mLo := fp_measurable_hostRegime h hlo_m
  have hmHi_m : Measurable mHi := fp_measurable_hostRegime h hhr_m
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
  have hX_lo_m : Measurable fun p => X p (τ_lo p) := measurable_hostPaused_at h hlo_m
  have hX_hi_m : Measurable fun p => X p (τ_hi p) := measurable_hostPaused_at h hhi_m
  have hbl_m : Measurable fun p => backlog (X p) (τ_lo p) := measurable_backlog_hostPaused h hlo_m
  have hxi_m : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
  have hcnt_m : Measurable fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi_m.sub hmLo_m)).add measurable_const
  let blFac : UnifiedSpace H R → ℝ := fun p =>
    min B (backlog (X p) (τ_lo p)) ^ 2 + 2 * B * (X p (τ_hi p) - X p (τ_lo p))
  have hblFac_nn : ∀ p, 0 ≤ blFac p := fun p =>
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hB)
      (sub_nonneg.mpr (hostPaused_monotone_sh h p (hle2 p))))
  have hblFac_m : Measurable blFac :=
    ((measurable_const.min hbl_m).pow_const 2).add (measurable_const.mul (hX_hi_m.sub hX_lo_m))
  have hhp_noDev : ∀ (j : DeviceDraw) (m : ℤ) θ₁ θ₂ ω,
      (∀ c ≠ .devRegimeParam x j m, θ₁ c = θ₂ c) → X (θ₁, ω) = X (θ₂, ω) := fun j m θ₁ θ₂ ω hne' =>
    hostPaused_eq_of_hyper_eq (h := h) (ω := ω)
      (hne' (.swHostCells h) (by simp)) (hne' (.swHostRateG h) (by simp))
      (hne' (.xiHostOs h) (by simp)) (hne' (.xiHostNet h) (by simp))
      (hne' .xiGlobalNet (by simp))
      (hne' (.hostModGP h HostGP.pause) (by simp)) (hne' (.hostModTimeG h HostGP.pause) (by simp))
      (hne' (.hostModGP h 1) (by simp)) (hne' (.hostModTimeG h 1) (by simp))
      (fun idx k => hne' (.hostRegimeParam h idx k) (by simp))
  have hstep1 : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (devPBiasBlWinSq dep x B τ_lo τ_hi_reg τ_hi p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal fpPBiasTanhSq
        * ∫⁻ p : UnifiedSpace H R,
            (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
              * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)))
              * ENNReal.ofReal (blFac p) ∂unifiedMeasure :=
    pbias_step1_le dep x hlo_m hhr_m hblFac_nn hblFac_m hlo_noScale hhr_noScale
      (fun m θ₁ θ₂ ω hne' => by
        change min B (backlog (X (θ₁, ω)) (τ_lo (θ₁, ω))) ^ 2
            + 2 * B * (X (θ₁, ω) (τ_hi (θ₁, ω)) - X (θ₁, ω) (τ_lo (θ₁, ω)))
          = min B (backlog (X (θ₂, ω)) (τ_lo (θ₂, ω))) ^ 2
            + 2 * B * (X (θ₂, ω) (τ_hi (θ₂, ω)) - X (θ₂, ω) (τ_lo (θ₂, ω)))
        rw [hhp_noDev DeviceDraw.pauseBiasScale m θ₁ θ₂ ω hne', hlo_noScale m θ₁ θ₂ ω hne', hhi_noScale m θ₁ θ₂ ω hne'])
      hlo_noSign hhr_noSign
      (fun m θ₁ θ₂ ω hne' => by
        change min B (backlog (X (θ₁, ω)) (τ_lo (θ₁, ω))) ^ 2
            + 2 * B * (X (θ₁, ω) (τ_hi (θ₁, ω)) - X (θ₁, ω) (τ_lo (θ₁, ω)))
          = min B (backlog (X (θ₂, ω)) (τ_lo (θ₂, ω))) ^ 2
            + 2 * B * (X (θ₂, ω) (τ_hi (θ₂, ω)) - X (θ₂, ω) (τ_lo (θ₂, ω)))
        rw [hhp_noDev DeviceDraw.pauseBiasSign m θ₁ θ₂ ω hne', hlo_noSign m θ₁ θ₂ ω hne', hhi_noSign m θ₁ θ₂ ω hne'])
  let W_out : UnifiedSpace H R → ℝ≥0∞ := fun p => (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
  have hWo_m : Measurable W_out := (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp hcnt_m
  have hWo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = W_out (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d => by
    have hsw : eh.symm (u_h₁, v_h) (.swHostCells h) = eh.symm (u_h₂, v_h) (.swHostCells h) := by
      have hnp : ¬ Ph (.swHostCells h) := by simp [Ph, isHostPauseHyperCoord]
      change dite (Ph (.swHostCells h)) _ _ = dite (Ph (.swHostCells h)) _ _
      rw [dite_eq_right hnp, dite_eq_right hnp]
    have hsr : eh.symm (u_h₁, v_h) (.swHostRateG h) = eh.symm (u_h₂, v_h) (.swHostRateG h) := by
      have hnp : ¬ Ph (.swHostRateG h) := by simp [Ph, isHostPauseHyperCoord]
      change dite (Ph (.swHostRateG h)) _ _ = dite (Ph (.swHostRateG h)) _ _
      rw [dite_eq_right hnp, dite_eq_right hnp]
    have hlo_e : τ_lo (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_lo (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := hlo_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d
    have hhr_e : τ_hi_reg (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_hi_reg (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := hhr_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d
    have hm1 : mLo (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = mLo (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := by
      unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hsw, hsr, hlo_e]
    have hm2 : mHi (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = mHi (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := by
      unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hsw, hsr, hhr_e]
    dsimp only [W_out]; rw [hm1, hm2]
  have hWo_int : ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 + fpHostSwRateMean * W_reg) := by
    have hrew : ∀ p, W_out p = ENNReal.ofReal 1 + ENNReal.ofReal ((mHi p - mLo p : ℤ) : ℝ) := fun p => by
      have hle_m : mLo p ≤ mHi p := by
        unfold mLo mHi PathSample.hostRegime regimeIdx
        exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left (hle1 p)
          (PathSample.logNorm_pos _ _ _).le))
      dsimp only [W_out]
      rw [Nat.cast_add, Nat.cast_one, add_comm, ENNReal.ofReal_one, ← ENNReal.ofReal_natCast]
      congr 2; exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hle_m))
    simp_rw [hrew]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hreg_bd := unified_hostRegime_sub_lintegral_le h hlo_m hhr_m hle1 hwid_r hlo_noSw hhr_noSw
    refine (add_le_add le_rfl hreg_bd).trans_eq ?_
    rw [← ENNReal.ofReal_add zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hWr)]
  have hTermA : ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (min B (backlog (X p) (τ_lo p)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (B ^ 2 * fpPBiasHostLoad + 2 * B * (backlogFactor WorldPrior.hostLoadCap * fpPBiasHostCvar))
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure :=
    pbias_termA_le h hB hlo_m hWo_m hWo_ind hlo_ind
  have hTermB : ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (2 * B * (X p (τ_hi p) - X p (τ_lo p))) ∂unifiedMeasure
      ≤ ENNReal.ofReal (2 * B * W_inc * fpPBiasHostLoadInc)
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure :=
    pbias_termB_le h hB hlo_m hhi_m hle2 hwid_i hWo_m hWo_ind hlo_ind hhi_ind
  have hsplit_bl : ∀ p, W_out p * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))) * ENNReal.ofReal (blFac p)
      = W_out p * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))) * ENNReal.ofReal (min B (backlog (X p) (τ_lo p)) ^ 2)
        + W_out p * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))) * ENNReal.ofReal (2 * B * (X p (τ_hi p) - X p (τ_lo p))) := fun p => by
    dsimp only [blFac]
    rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hB)
      (sub_nonneg.mpr (hostPaused_monotone_sh h p (hle2 p)))), mul_add]
  refine hstep1.trans ?_
  change ENNReal.ofReal fpPBiasTanhSq
      * ∫⁻ p, W_out p * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h))) * ENNReal.ofReal (blFac p) ∂unifiedMeasure ≤ _
  simp_rw [hsplit_bl]
  have hm_tA : Measurable fun p : UnifiedSpace H R =>
      W_out p * ENNReal.ofReal (Real.exp ((2 * law.pauseBias.slope) * p.1 (.xiHostOs h)))
        * ENNReal.ofReal (min B (backlog (X p) (τ_lo p)) ^ 2) :=
    (hWo_m.mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul hxi_m)))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_const.min hbl_m).pow_const 2))
  rw [lintegral_add_left hm_tA]
  have hfac := hostFactor_pos
  obtain ⟨hp, hi, hv⟩ := pause_nonneg
  have hsum_ab := add_le_add hTermA hTermB
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
    (by positivity)] at hsum_ab
  refine (mul_le_mul_of_nonneg_left (hsum_ab.trans (mul_le_mul_of_nonneg_left hWo_int zero_le)) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by unfold fpPBiasTanhSq; have := fpTanhSqBound_pos; positivity)]
  congr 1; unfold fpPBiasBacklogSq; ring

end SharpPBiasBacklogWindowL2

/-! ## Section 2: Sharpened Window `devBiasStep` `L²` Bound (`W_0`-Lookback) -/

section SharpDevBiasStepWindowL2

set_option linter.concreteInstances false
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (backlogFactor biasWindow)
open Unisono.Solutions.Adaptive.Unified (biasLoad_reads biasMean_reads biasLoad_le biasRate_le
  biasLoadDuration_le fpDevBias_pos biasMoments_real biasLoadDuration)
variable [pop : WorldPrior ℝ]

/-- Work times mean duration, before any observation of the device. -/
def fpDevBiasCvarSharp : ℝ := biasLoadDuration

theorem fpDevBiasCvarSharp_pos [TimingSupport pop] : 0 < fpDevBiasCvarSharp :=
  fpDevBias_pos.2.2.1

/-- The lookback balances old work against new starts. The weighted
activity contribution cannot exceed the total window weight. -/
def fpDevBiasWinProb (W : ℝ) : ℝ :=
  min 1 (fpDevBiasLoad + 2 * Real.sqrt (backlogFactor pop.biasCap * fpDevBiasCvarSharp * fpDevBiasRate)
    + fpDevBiasRate * W)

theorem fpDevBiasWinProb_nonneg [TimingSupport pop] {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ fpDevBiasWinProb W :=
  le_min zero_le_one (add_nonneg (add_nonneg fpDevBiasLoad_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) (mul_nonneg fpDevBiasRate_nonneg hW))

theorem biasWindow_real (W : ℝ) : biasWindow W =
    (fpDevBiasWinProb W, fpDevBiasAmpSq * fpDevBiasWinProb W * (1 + fpHostSwRateMean * W)) := by
  have two : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  unfold biasWindow
  rw [biasMoments_real]
  dsimp only
  rw [two, regimeCountMoments_real]
  rfl

/-- Hyperparameter coordinates belonging to the `devBiasEp` Cox process (excluding amplitude
`devBiasParam x BiasDraw.magnitude _` and host regime switching `.swHostCells`/`.swHostRateG`). -/
def isDevBiasHyperCoord (h : H) (x : Option (Fin R)) : HyperCoord H R → Prop
  | .xiHostOs h' => h' = h
  | .devBiasParam x' k _ => x' = x ∧ (k = BiasDraw.load ∨ k = BiasDraw.duration)
  | _ => False

/-- Dynamic coordinates belonging to the `devBiasEp` Cox process. -/
def isDevBiasDynCoord (x : Option (Fin R)) : DynCoord H R → Prop
  | .devBiasCells x' _ _ => x' = x
  | _ => False

/-- Window-uniform squared envelope for `devBiasStep dep x t ^ 2` over `t ∈ [τ_lo p, τ_hi p]`. -/
def devBiasStepWinSq (dep : Deployment H R) (x : Option (Fin R))
    (τ_lo τ_hi : UnifiedSpace H R → Time) (p : UnifiedSpace H R) : ℝ :=
  let h := PathSample.devHost dep x
  let mLo := PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi := PathSample.hostRegime (extractHyper p.1) h (τ_hi p)
  let X := PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
  if 0 < backlog X (τ_lo p) ∨ X (τ_lo p) < X (τ_hi p) then
    pop.biasSize.median ^ 2 * ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
      Real.exp (2 * pop.biasSize.logSd * p.1 (.devBiasParam x BiasDraw.magnitude (mLo + (k : ℤ))))
  else 0

theorem devBiasStepWinSq_nonneg (dep : Deployment H R) (x : Option (Fin R))
    (τ_lo τ_hi : UnifiedSpace H R → Time) (p : UnifiedSpace H R) :
    0 ≤ devBiasStepWinSq dep x τ_lo τ_hi p := by
  unfold devBiasStepWinSq; dsimp only
  split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact le_rfl

/-- Deterministic pointwise domination of `|devBiasStep dep x t|` by
`Real.sqrt (devBiasStepWinSq dep x τ_lo τ_hi p)` for every `t ∈ [τ_lo p, τ_hi p]`. -/
theorem abs_devBiasStep_le_sqrt_winSq [hs : TimingSupport pop] (dep : Deployment H R) (x : Option (Fin R))
    {τ_lo τ_hi : UnifiedSpace H R → Time} (p : UnifiedSpace H R)
    {t : Time} (ht1 : τ_lo p ≤ t) (ht2 : t ≤ τ_hi p) :
    |PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep x t|
      ≤ Real.sqrt (devBiasStepWinSq dep x τ_lo τ_hi p) := by
  unfold PathSample.devBiasStep
  set h := PathSample.devHost dep x
  set X := PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
  set m := PathSample.hostRegime (extractHyper p.1) h t
  set mLo := PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  set mHi := PathSample.hostRegime (extractHyper p.1) h (τ_hi p)
  by_cases hpos : 0 < backlog X t
  · rw [ite_eq_left hpos]
    have hact : 0 < backlog X (τ_lo p) ∨ X (τ_lo p) < X (τ_hi p) := by
      by_contra hno
      push Not at hno
      have hXt : Tame X := switchedCox_tame _ _ _ _ _ _ _ _
      have hXm : Monotone X := switchedCox_monotone _ _ _ _ _ _ _ _
      have hbl := backlog_step_le hXt hXm ht1
      have hle_max : max 0 (backlog X (τ_lo p) - (t - τ_lo p)) ≤ 0 := max_le le_rfl (by linarith)
      have hX_le : X t ≤ X (τ_hi p) := hXm ht2
      linarith
    have hmLo : mLo ≤ m := by
      unfold mLo m PathSample.hostRegime regimeIdx
      exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left ht1
        (PathSample.logNorm_pos _ _ _).le))
    have hmHi : m ≤ mHi := by
      unfold m mHi PathSample.hostRegime regimeIdx
      exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left ht2
        (PathSample.logNorm_pos _ _ _).le))
    rw [← Real.sqrt_sq (abs_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]
    unfold devBiasStepWinSq
    dsimp only
    rw [ite_eq_left hact]
    have hsgn : (if 0 ≤ (extractHyper p.1) (.devBiasParam x BiasDraw.sign m) then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    have hamp : (PathSample.logNorm (Real.log pop.biasSize.median) pop.biasSize.logSd
          ((extractHyper p.1) (.devBiasParam x BiasDraw.magnitude m))) ^ 2
        = pop.biasSize.median ^ 2 * Real.exp (2 * pop.biasSize.logSd * p.1 (.devBiasParam x BiasDraw.magnitude m)) :=
      biasAmp_sq _
    rw [mul_pow, hsgn, one_mul, hamp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmem : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by
      rw [Finset.mem_range]; omega
    have hle := Finset.single_le_sum (f := fun k : ℕ =>
      Real.exp (2 * pop.biasSize.logSd * p.1 (.devBiasParam x BiasDraw.magnitude (mLo + (k : ℤ)))))
      (fun _ _ => (Real.exp_pos _).le) hmem
    have hidx : mLo + ((m - mLo).toNat : ℤ) = m := by omega
    rwa [hidx] at hle
  · rw [ite_eq_right hpos, abs_zero]
    exact Real.sqrt_nonneg _

/-- Measurability of `devBiasEp dep x (τ p)` at a random measurable time `τ`. -/
theorem measurable_devBiasEp_random [TimingSupport pop] (dep : Deployment H R) (x : Option (Fin R))
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x (τ p) := by
  exact @measurable_of_rightContinuous_at (UnifiedSpace H R) _
    (fun p => PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x)
    (measurable_devBiasEp_at dep x) (Unisono.Solutions.Adaptive.Unified.measurable_devBiasEp dep x).2 τ hτ_m

/-- Squared persistent-bias envelope over a random window. The endpoints
must be independent of the episode marks and of the host switching coordinates. -/
theorem unified_devBiasStepWinSq_le [hs : TimingSupport pop] [DecidableEq H] (dep : Deployment H R) (x : Option (Fin R))
    {τ_lo τ_hi : UnifiedSpace H R → Time}
    (hlo_m : Measurable τ_lo) (hhi_m : Measurable τ_hi)
    {W : ℝ} (hW : 0 ≤ W) (hle : ∀ p, τ_lo p ≤ τ_hi p) (hwid : ∀ p, τ_hi p - τ_lo p ≤ W)
    (hlo_noSw : ∀ θ₁ θ₂ ω, (∀ c, c ≠ .swHostCells (PathSample.devHost dep x) →
        c ≠ .swHostRateG (PathSample.devHost dep x) → θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noSw : ∀ θ₁ θ₂ ω, (∀ c, c ≠ .swHostCells (PathSample.devHost dep x) →
        c ≠ .swHostRateG (PathSample.devHost dep x) → θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devBiasParam x BiasDraw.magnitude m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devBiasParam x BiasDraw.magnitude m, θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noBH : ∀ θ₁ θ₂ ω, (∀ c, ¬ isDevBiasHyperCoord (PathSample.devHost dep x) x c → θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noBH : ∀ θ₁ θ₂ ω, (∀ c, ¬ isDevBiasHyperCoord (PathSample.devHost dep x) x c → θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noBD : ∀ θ ω₁ ω₂, (∀ d, ¬ isDevBiasDynCoord x d → ω₁ d = ω₂ d) →
      τ_lo (θ, ω₁) = τ_lo (θ, ω₂))
    (hhi_noBD : ∀ θ ω₁ ω₂, (∀ d, ¬ isDevBiasDynCoord x d → ω₁ d = ω₂ d) →
      τ_hi (θ, ω₁) = τ_hi (θ, ω₂)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (devBiasStepWinSq dep x τ_lo τ_hi p) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasAmpSq * fpDevBiasWinProb W * (1 + fpHostSwRateMean * W)) := by
  have hcap := hs.fractions pop.biasCap (by simp [WorldPrior.fractions])
  have hfactor := backlogFactor_pos hcap
  set h := PathSample.devHost dep x
  let mLo : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
  let mHi : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ_hi p)
  let X : UnifiedSpace H R → Time → ℝ := fun p => PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
  have hmLo_m : Measurable mLo := fp_measurable_hostRegime h hlo_m
  have hmHi_m : Measurable mHi := fp_measurable_hostRegime h hhi_m
  have hbl_lo_m : Measurable fun p => backlog (X p) (τ_lo p) := measurable_backlog_devBiasEp dep x hlo_m
  have hX_lo_m : Measurable fun p => X p (τ_lo p) := measurable_devBiasEp_random dep x hlo_m
  have hX_hi_m : Measurable fun p => X p (τ_hi p) := measurable_devBiasEp_random dep x hhi_m
  let Ev : Set (UnifiedSpace H R) := {p | 0 < backlog (X p) (τ_lo p) ∨ X p (τ_lo p) < X p (τ_hi p)}
  have hEv_m : MeasurableSet Ev := by
    change MeasurableSet ({p | 0 < backlog (X p) (τ_lo p)} ∪ {p | X p (τ_lo p) < X p (τ_hi p)})
    exact (measurableSet_lt measurable_const hbl_lo_m).union (measurableSet_lt hX_lo_m hX_hi_m)
  let W_out : UnifiedSpace H R → ℝ≥0∞ := fun p => (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
  have hcnt_m : Measurable fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi_m.sub hmLo_m)).add measurable_const
  have hWo_m : Measurable W_out :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp hcnt_m
  have hWo_int : ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 + fpHostSwRateMean * W) := by
    have hnat : ∀ p, W_out p = ENNReal.ofReal ((mHi p - mLo p).toNat + 1 : ℝ) := fun p => by
      dsimp only [W_out]
      rw [Nat.cast_add, Nat.cast_one, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    simp_rw [hnat]
    have hpt : ∀ p, ENNReal.ofReal ((mHi p - mLo p).toNat + 1 : ℝ)
        = ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal ((mHi p - mLo p : ℤ) : ℝ) := fun p => by
      have hmle : mLo p ≤ mHi p := by
        unfold mLo mHi PathSample.hostRegime regimeIdx
        exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left (hle p)
          (PathSample.logNorm_pos _ _ _).le))
      have hcast : ((mHi p - mLo p).toNat : ℝ) = ((mHi p - mLo p : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hmle)
      rw [hcast, add_comm, ENNReal.ofReal_add zero_le_one (by exact_mod_cast sub_nonneg.mpr hmle)]
    simp_rw [hpt]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hW)]
    exact add_le_add le_rfl (unified_hostRegime_sub_lintegral_le h hlo_m hhi_m hle hwid
      (fun θ₁ θ₂ ω hc => hlo_noSw θ₁ θ₂ ω fun c h1 _ => hc c h1)
      (fun θ₁ θ₂ ω hc => hhi_noSw θ₁ θ₂ ω fun c h1 _ => hc c h1))
  -- Step 1: integrate out amplitude `devBiasParam x BiasDraw.magnitude _` via `lintegral_unified_regimeExp_eq`
  have hstep1 : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (devBiasStepWinSq dep x τ_lo τ_hi p) ∂unifiedMeasure
      = ENNReal.ofReal fpDevBiasAmpSq
        * ∫⁻ p : UnifiedSpace H R, W_out p * Ev.indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure := by
    have htsum : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal (devBiasStepWinSq dep x τ_lo τ_hi p)
          = ∑' k : ℕ,
              (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal (pop.biasSize.median ^ 2) else 0)
                * ENNReal.ofReal (Real.exp (2 * pop.biasSize.logSd * p.1 (.devBiasParam x BiasDraw.magnitude (mLo p + (k : ℤ))))) := fun p => by
      unfold devBiasStepWinSq
      dsimp only
      by_cases hp : 0 < backlog (X p) (τ_lo p) ∨ X p (τ_lo p) < X p (τ_hi p)
      · have hpEv : p ∈ Ev := hp
        rw [ite_eq_left hp, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, Finset.mul_sum]
        rw [tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1)) fun k hk => by
          rw [Finset.mem_range] at hk
          rw [ite_eq_right (fun h' => hk h'.2), zero_mul]]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ite_eq_left ⟨hpEv, hk⟩]
      · have hpEv : p ∉ Ev := hp
        rw [ite_eq_right hp, ENNReal.ofReal_zero]
        symm; refine tsum_eq_zero_iff.mpr fun k => by
          rw [ite_eq_right (fun h' => hpEv h'.1), zero_mul]
    simp_rw [htsum]
    have hms_k : ∀ k : ℕ, MeasurableSet {p : UnifiedSpace H R | p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1} :=
      fun k => hEv_m.inter (measurableSet_lt measurable_const hcnt_m)
    have hm_t : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
        (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal (pop.biasSize.median ^ 2) else 0)
          * ENNReal.ofReal (Real.exp (2 * pop.biasSize.logSd * p.1 (.devBiasParam x BiasDraw.magnitude (mLo p + (k : ℤ))))) := fun k => by
      have hm_g2 : Measurable fun p : UnifiedSpace H R => p.1 (.devBiasParam x BiasDraw.magnitude (mLo p + (k : ℤ))) := by
        have hcur : Measurable fun q : ℤ × HyperSpace H R => q.2 (.devBiasParam x BiasDraw.magnitude q.1) :=
          measurable_from_prod_countable_right fun m =>
            measurable_pi_apply (HyperCoord.devBiasParam x BiasDraw.magnitude m : HyperCoord H R)
        exact hcur.comp ((hmLo_m.add measurable_const).prodMk measurable_fst)
      exact (Measurable.ite (hms_k k) measurable_const measurable_const).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hm_g2)))
    rw [lintegral_tsum fun k => (hm_t k).aemeasurable]
    have hper : ∀ k : ℕ,
        ∫⁻ p : UnifiedSpace H R,
            (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal (pop.biasSize.median ^ 2) else 0)
              * ENNReal.ofReal (Real.exp (2 * pop.biasSize.logSd * p.1 (.devBiasParam x BiasDraw.magnitude (mLo p + (k : ℤ))))) ∂unifiedMeasure
          = ENNReal.ofReal fpDevBiasAmpSq
            * ∫⁻ p : UnifiedSpace H R,
                (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then (1 : ℝ≥0∞) else 0) ∂unifiedMeasure := fun k => by
      rw [lintegral_unified_regimeExp_eq (c := fun m => .devBiasParam x BiasDraw.magnitude m)
        (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
        (A := fun p => if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal (pop.biasSize.median ^ 2) else 0)
        (M := fun p => mLo p + (k : ℤ))
        (Measurable.ite (hms_k k) measurable_const measurable_const)
        (hmLo_m.add measurable_const)
        (fun m θ₁ θ₂ ω hne => by
          have hlo_e := hlo_noG2 m θ₁ θ₂ ω hne
          have hhi_e := hhi_noG2 m θ₁ θ₂ ω hne
          have hmLo_e : mLo (θ₁, ω) = mLo (θ₂, ω) := by
            unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
            dsimp only; rw [hne (.swHostCells h) (by simp), hne (.swHostRateG h) (by simp), hlo_e]
          have hmHi_e : mHi (θ₁, ω) = mHi (θ₂, ω) := by
            unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
            dsimp only; rw [hne (.swHostCells h) (by simp), hne (.swHostRateG h) (by simp), hhi_e]
          have hX_e : X (θ₁, ω) = X (θ₂, ω) :=
            devBiasEp_eq_of_hyper_eq dep x (ω := ω)
              (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))
              (fun _ => hne _ (by simp [BiasDraw.load, BiasDraw.magnitude]))
              (fun _ => hne _ (by simp [BiasDraw.duration, BiasDraw.magnitude]))
          have hEv_e : ((θ₁, ω) ∈ Ev) ↔ ((θ₂, ω) ∈ Ev) := by
            dsimp only [Ev, Set.mem_ofPred_eq]; rw [hX_e, hlo_e, hhi_e]
          refine Prod.ext ?_ (by rw [hmLo_e])
          by_cases hc : (θ₁, ω) ∈ Ev ∧ k < (mHi (θ₁, ω) - mLo (θ₁, ω)).toNat + 1
          · rw [ite_eq_left hc, ite_eq_left ⟨hEv_e.mp hc.1, by rw [← hmHi_e, ← hmLo_e]; exact hc.2⟩]
          · rw [ite_eq_right hc, ite_eq_right (fun hc' => hc ⟨hEv_e.mpr hc'.1, by rw [hmHi_e, hmLo_e]; exact hc'.2⟩)])
        (2 * pop.biasSize.logSd)]
      have hpull : ∀ p, (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then ENNReal.ofReal (pop.biasSize.median ^ 2) else 0)
          = ENNReal.ofReal (pop.biasSize.median ^ 2)
            * (if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then (1 : ℝ≥0∞) else 0) := fun p => by
        split_ifs <;> simp
      simp_rw [hpull]
      rw [lintegral_const_mul _ (Measurable.ite (hms_k k) measurable_const measurable_const),
        mul_comm _ (ENNReal.ofReal (Real.exp ((2 * pop.biasSize.logSd) ^ 2 / 2))), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 2
      unfold fpDevBiasAmpSq Unisono.Solutions.Adaptive.Unified.biasAmplitudeSq
      rw [show (2 * pop.biasSize.logSd)^2 / 2 = 2 * pop.biasSize.logSd^2 by ring, mul_comm]
    simp_rw [hper]
    rw [ENNReal.tsum_mul_left,
      ← lintegral_tsum fun k => (Measurable.ite (hms_k k) measurable_const measurable_const).aemeasurable]
    congr 1; refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ Ev
    · rw [Set.indicator_of_mem hp, mul_one]
      rw [tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1)) fun k hk => by
        rw [Finset.mem_range] at hk; exact ite_eq_right fun h' => hk h'.2]
      have hsum1 : (∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
          if p ∈ Ev ∧ k < (mHi p - mLo p).toNat + 1 then (1 : ℝ≥0∞) else 0)
          = ∑ _k ∈ Finset.range ((mHi p - mLo p).toNat + 1), (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun k hk => ite_eq_left ⟨hp, Finset.mem_range.mp hk⟩
      rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem hp, mul_zero]
      exact tsum_eq_zero_iff.mpr fun k => ite_eq_right fun h' => hp h'.1
  -- Step 2: `W_0`-lookback split
  set W_0 : ℝ := Real.sqrt (backlogFactor pop.biasCap * fpDevBiasCvarSharp / fpDevBiasRate)
  have hW0_pos : 0 < W_0 := by
    dsimp only [W_0]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos hfactor fpDevBiasCvarSharp_pos)
      (fpDevBias_pos.2.1))
  let τ_s : UnifiedSpace H R → Time := fun p => τ_lo p - W_0
  have hs_m : Measurable τ_s := hlo_m.sub measurable_const
  have hbl_s_m : Measurable fun p => backlog (X p) (τ_s p) := measurable_backlog_devBiasEp dep x hs_m
  have hX_s_m : Measurable fun p => X p (τ_s p) := measurable_devBiasEp_random dep x hs_m
  let EvA : Set (UnifiedSpace H R) := {p | W_0 < backlog (X p) (τ_s p)}
  let EvB : Set (UnifiedSpace H R) := {p | X p (τ_s p) < X p (τ_hi p)}
  have hEvA_m : MeasurableSet EvA := measurableSet_lt measurable_const hbl_s_m
  have hEvB_m : MeasurableSet EvB := measurableSet_lt hX_s_m hX_hi_m
  have hEv_sub : ∀ p, Ev.indicator (fun _ => (1 : ℝ≥0∞)) p
      ≤ EvA.indicator (fun _ => (1 : ℝ≥0∞)) p + EvB.indicator (fun _ => (1 : ℝ≥0∞)) p := fun p => by
    by_cases hp : p ∈ Ev
    · rw [Set.indicator_of_mem hp]
      have hor : p ∈ EvA ∨ p ∈ EvB := by
        by_contra hno; push Not at hno
        have hA : backlog (X p) (τ_s p) ≤ W_0 := not_lt.mp hno.1
        have hB : X p (τ_hi p) ≤ X p (τ_s p) := not_lt.mp hno.2
        have hXt : Tame (X p) := switchedCox_tame _ _ _ _ _ _ _ _
        have hXm : Monotone (X p) := switchedCox_monotone _ _ _ _ _ _ _ _
        have hs_lo : τ_s p ≤ τ_lo p := by dsimp only [τ_s]; linarith
        have hbl := backlog_step_le hXt hXm hs_lo
        have hX_lo : X p (τ_lo p) ≤ X p (τ_hi p) := hXm (hle p)
        have hX_s : X p (τ_s p) ≤ X p (τ_lo p) := hXm hs_lo
        have hmax0 : max 0 (backlog (X p) (τ_s p) - (τ_lo p - τ_s p)) ≤ 0 :=
          max_le le_rfl (by dsimp only [τ_s]; linarith)
        dsimp only [Ev, Set.mem_ofPred_eq] at hp
        rcases hp with h1 | h2 <;> linarith
      rcases hor with hA | hB
      · rw [Set.indicator_of_mem hA]; exact le_self_add
      · rw [Set.indicator_of_mem hB]; exact le_add_self
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  -- Step 3: apply `switchedCox_unified_weighted_backlog_gt_le` and `switchedCox_unified_weighted_jump_le`
  let Ph : HyperCoord H R → Prop := isDevBiasHyperCoord h x
  let Pd : DynCoord H R → Prop := isDevBiasDynCoord x
  classical
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  have hcoord_Ph : ∀ {c : HyperCoord H R} (_hc : Ph c) (u : (i : {i // Ph i}) → i.1.Val)
      (v₁ v₂ : (i : {i // ¬ Ph i}) → i.1.Val), eh.symm (u, v₁) c = eh.symm (u, v₂) c := by
    intro c hc u v₁ v₂; unfold eh splitPiEquiv
    simp [MeasurableEquiv.coe_mk, dite_eq_left hc]
  have hcoord_nPh : ∀ {c : HyperCoord H R} (_hc : ¬ Ph c) (u₁ u₂ : (i : {i // Ph i}) → i.1.Val)
      (v : (i : {i // ¬ Ph i}) → i.1.Val), eh.symm (u₁, v) c = eh.symm (u₂, v) c := by
    intro c hc u₁ u₂ v; unfold eh splitPiEquiv
    simp [MeasurableEquiv.coe_mk, dite_eq_right hc]
  have hcoord_nPd : ∀ {d : DynCoord H R} (_hd : ¬ Pd d) (u₁ u₂ : (i : {i // Pd i}) → i.1.Val)
      (v : (i : {i // ¬ Pd i}) → i.1.Val), ed.symm (u₁, v) d = ed.symm (u₂, v) d := by
    intro d hd u₁ u₂ v; unfold ed splitPiEquiv
    simp [MeasurableEquiv.coe_mk, dite_eq_right hd]
  have hlo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_lo (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d =>
    (hlo_noBH _ _ _ fun c hc => hcoord_nPh hc u_h₁ u_h₂ v_h).trans
      (hlo_noBD _ _ _ fun d hd => hcoord_nPd hd u_d₁ u_d₂ v_d)
  have hhi_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_hi (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d =>
    (hhi_noBH _ _ _ fun c hc => hcoord_nPh hc u_h₁ u_h₂ v_h).trans
      (hhi_noBD _ _ _ fun d hd => hcoord_nPd hd u_d₁ u_d₂ v_d)
  have hs_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_s (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = τ_s (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d => by
    dsimp only [τ_s]; rw [hlo_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d]
  have hWo_ind : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out (eh.symm (u_h₁, v_h), ed.symm (u_d₁, v_d))
        = W_out (eh.symm (u_h₂, v_h), ed.symm (u_d₂, v_d)) := fun u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d => by
    dsimp only [W_out, mHi, mLo]
    unfold PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
    rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u_h₁ u_h₂ v_h,
      hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u_h₁ u_h₂ v_h,
      hlo_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d, hhi_ind u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d]
  let sw : HyperSpace H R → Time → ℝ := fun θ => pausedPath (θ (.swHostCells h))
  let lamSw : HyperSpace H R → ℝ := fun θ => PathSample.hostSwRate (extractHyper θ) h
  let mean : HyperSpace H R → ℤ → ℝ := fun θ m => PathSample.devBiasMean (extractHyper θ) x m
  let rate : HyperSpace H R → ℤ → Time → ℝ := fun θ m _ =>
    PathSample.devBiasLoad (extractHyper θ) dep x m / (2 * mean θ m)
  have hcoord_Pd : ∀ (ph : Fin 2) (m : ℤ) u_d v_d,
      ed.symm (u_d, v_d) (.devBiasCells x ph m) = u_d ⟨.devBiasCells x ph m, rfl⟩ := by
    intro ph m u_d v_d; unfold ed splitPiEquiv
    simp [MeasurableEquiv.coe_mk, dite_eq_left (show Pd (.devBiasCells x ph m) from rfl)]
  have hcell_ind : ∀ v_d,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
      iIndepFun (fun (k : Fin 2 × ℤ) u_d =>
        if k.1 = 0 then ed.symm (u_d, v_d) (.devBiasCells x 0 k.2)
        else ed.symm (u_d, v_d) (.devBiasCells x 1 k.2)) μ_d := fun v_d => by
    let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
    have hind_pi : iIndepFun (fun (c : {c : DynCoord H R // Pd c})
        (u_d : (i : {i : DynCoord H R // Pd i}) → i.1.Val) => u_d c) μ_d :=
      iIndepFun_infinitePi fun c => measurable_id
    let g : Fin 2 × ℤ → {c : DynCoord H R // Pd c} := fun k => ⟨.devBiasCells x k.1 k.2, rfl⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨p1, m1⟩ ⟨p2, m2⟩ hEq
      have hval := congrArg Subtype.val hEq
      injection hval with _ hp hm; exact Prod.ext hp hm
    have heq : (fun (k : Fin 2 × ℤ) u_d =>
          if k.1 = 0 then ed.symm (u_d, v_d) (.devBiasCells x 0 k.2)
          else ed.symm (u_d, v_d) (.devBiasCells x 1 k.2)) = fun k u_d => u_d (g k) := by
      funext ⟨ph, m⟩ u_d; fin_cases ph
      · change (if (0 : Fin 2) = 0 then _ else _) = _; rw [ite_eq_left rfl, hcoord_Pd]; rfl
      · change (if (1 : Fin 2) = 0 then _ else _) = _
        rw [ite_eq_right (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)), hcoord_Pd]; rfl
    change iIndepFun (fun (k : Fin 2 × ℤ) u_d => _) μ_d; rw [heq]; exact hind_pi.precomp hg_inj
  have hcell_law : ∀ (idx : Fin 2) v_d m,
      HasLaw (fun u_d => (ed.symm (u_d, v_d)) (.devBiasCells x idx m))
        (cellsLaw 1 unitExp) (Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1) :=
    fun idx v_d m => by
      let c₀ : {c : DynCoord H R // Pd c} := ⟨.devBiasCells x idx m, rfl⟩
      have heq : (fun u_d => ed.symm (u_d, v_d) (.devBiasCells x idx m)) = fun u_d => u_d c₀ :=
        funext fun u_d => hcoord_Pd idx m u_d v_d
      change HasLaw _ (cellsLaw 1 unitExp) _; rw [heq]
      exact ⟨(measurable_pi_apply c₀).aemeasurable, Measure.infinitePi_map_eval _ c₀⟩
  let load := fun θ : HyperSpace H R => PathSample.devBiasLoad (extractHyper θ) dep x
  have hloadOnly : ∀ m u v₁ v₂, load (eh.symm (u, v₁)) m = load (eh.symm (u, v₂)) m := by
    intro m u v₁ v₂
    apply (biasLoad_reads dep x m).agree
    rintro c (rfl | hc)
    · exact hcoord_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂
    · obtain rfl := Set.mem_singleton_iff.mp hc
      exact hcoord_Ph (show Ph (.devBiasParam x BiasDraw.load m) from ⟨rfl, Or.inl rfl⟩) u v₁ v₂
  have hmeanOnly : ∀ m u v₁ v₂, mean (eh.symm (u, v₁)) m = mean (eh.symm (u, v₂)) m := by
    intro m u v₁ v₂
    apply (biasMean_reads x m).agree
    intro c hc
    obtain rfl := Set.mem_singleton_iff.mp hc
    exact hcoord_Ph (show Ph (.devBiasParam x BiasDraw.duration m) from ⟨rfl, Or.inr rfl⟩) u v₁ v₂
  have hloadNN : ∀ θ m, 0 ≤ load θ m :=
    fun _ _ => mul_nonneg hcap.1.le (sigmoid_pos _).le
  -- Term A: `W_0 < backlog (X p) (τ_s p)`
  have hTermA : ∫⁻ p : UnifiedSpace H R, W_out p * EvA.indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasLoad + backlogFactor pop.biasCap * fpDevBiasCvarSharp / W_0)
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
    let V_cap : HyperSpace H R → ℤ → ℝ := fun θ m => 2 * (load θ m * mean θ m)
    have hL_le : ∀ θ m u, (1 : ℝ) * (mean θ m * rate θ m u + mean θ m * rate θ m u) ≤ load θ m := by
      intro θ m u
      have hm_pos : 0 < mean θ m := PathSample.logNorm_pos _ _ _
      apply le_of_eq
      dsimp only [rate, load]
      field_simp
      ring
    have hV_le : ∀ θ m u, (1 : ℝ) * (2 * (mean θ m ^ 2 * rate θ m u + mean θ m ^ 2 * rate θ m u))
        ≤ V_cap θ m := by
      intro θ m u
      have hm_pos : 0 < mean θ m := PathSample.logNorm_pos _ _ _
      apply le_of_eq
      dsimp only [rate, V_cap, load]
      field_simp
      ring
    have hV_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure
        ≤ ENNReal.ofReal (2 * fpDevBiasCvarSharp) := fun m => by
      dsimp only [V_cap]
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left (biasLoadDuration_le dep x m) zero_le
    have hraw := switchedCox_unified_weighted_backlog_gt_le Ph Pd
      (sw := sw) (lamSw := lamSw) (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun u₁ u₂ v => by dsimp only [sw]; rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u₁ u₂ v])
      (fun u₁ u₂ v => by
        dsimp only [lamSw]; unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
        rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u₁ u₂ v])
      (rate₁ := rate) (rate₂ := rate) (mean₁ := mean) (mean₂ := mean)
      (M₁ := fun θ m => rate θ m 0) (M₂ := fun θ m => rate θ m 0)
      (fun _ _ => continuous_const) (fun _ _ => continuous_const)
      (fun θ m _ => div_nonneg (mul_nonneg hcap.1.le (sigmoid_pos _).le)
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
      (fun θ m _ => div_nonneg (mul_nonneg hcap.1.le (sigmoid_pos _).le)
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ _ => (PathSample.logNorm_pos _ _ _).le) (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
      hcap (fun θ m u => by
        have h := hL_le θ m u
        rw [one_mul] at h
        exact h.trans (mul_le_of_le_one_right hcap.1.le (sigmoid_lt_one _).le))
      (cell₁ := fun ω m => ω (.devBiasCells x 0 m)) (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
      hcell_ind (hcell_law 0) (hcell_law 1) hWo_m hWo_ind (fun _ => zero_le_one) measurable_const
      (L_cap := load) (V_cap := V_cap) (E_load := fpDevBiasLoad) (C_var := fpDevBiasCvarSharp)
      hloadNN (fun θ m => mul_nonneg (by norm_num) (mul_nonneg (hloadNN θ m) (PathSample.logNorm_pos _ _ _).le))
      fpDevBiasLoad_nonneg fpDevBiasCvarSharp_pos.le hL_le hV_le hloadOnly
      (fun m u v₁ v₂ => by dsimp only [V_cap]; rw [hloadOnly m u v₁ v₂, hmeanOnly m u v₁ v₂])
      (fun m => (biasLoad_reads dep x m).meas)
      (fun m => measurable_const.mul ((biasLoad_reads dep x m).meas.mul (biasMean_reads x m).meas))
      (biasLoad_le dep x) hV_int hs_ind hW0_pos hEvA_m
    have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate p.1) (rate p.1)
        (mean p.1) (mean p.1) (fun m => pausedPath (p.2 (.devBiasCells x 0 m)))
        (fun m => pausedPath (p.2 (.devBiasCells x 1 m))) = X p :=
      fun p => (devBiasEp_eq_switchedCox_sh dep x p).symm
    simp_rw [hX_sc] at hraw
    simpa only [ENNReal.ofReal_one, mul_one] using hraw
  -- Term B: `X p (τ_s p) < X p (τ_hi p)` on `[τ_s p, τ_hi p]` of width `≤ W + W_0`
  have hTermB : ∫⁻ p : UnifiedSpace H R, W_out p * EvB.indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasRate * (W + W_0))
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
    let R_u : HyperSpace H R → ℤ → Time → ℝ := fun θ m _ => load θ m * (mean θ m)⁻¹
    have hR_le : ∀ θ m u, (1 : ℝ) * (rate θ m u + rate θ m u) ≤ R_u θ m u := by
      intro θ m u
      have hm_pos : 0 < mean θ m := PathSample.logNorm_pos _ _ _
      apply le_of_eq
      dsimp only [rate, load, R_u]
      field_simp
      ring
    have hraw := switchedCox_unified_weighted_jump_le Ph Pd
      (sw := sw) (lamSw := lamSw) (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun u₁ u₂ v => by dsimp only [sw]; rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u₁ u₂ v])
      (fun u₁ u₂ v => by
        dsimp only [lamSw]; unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
        rw [hcoord_nPh (by simp [Ph, isDevBiasHyperCoord]) u₁ u₂ v])
      (rate₁ := rate) (rate₂ := rate) (mean₁ := mean) (mean₂ := mean)
      (M₁ := fun θ m => rate θ m 0) (M₂ := fun θ m => rate θ m 0)
      (fun _ _ => continuous_const) (fun _ _ => continuous_const)
      (fun θ m _ => div_nonneg (mul_nonneg hcap.1.le (sigmoid_pos _).le)
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
      (fun θ m _ => div_nonneg (mul_nonneg hcap.1.le (sigmoid_pos _).le)
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le))
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ _ => (PathSample.logNorm_pos _ _ _).le) (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
      (cell₁ := fun ω m => ω (.devBiasCells x 0 m)) (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
      (hcell_law 0) (hcell_law 1) hWo_m hWo_ind (fun _ => zero_le_one) measurable_const
      (R_u := R_u) (E_rate := fpDevBiasRate) (W := W + W_0)
      fpDevBiasRate_nonneg hR_le
      (fun m _ u v₁ v₂ => by dsimp only [R_u]; rw [hloadOnly m u v₁ v₂, hmeanOnly m u v₁ v₂])
      (fun m => ((biasLoad_reads dep x m).meas.mul (biasMean_reads x m).meas.inv).comp measurable_fst)
      (fun m _ => biasRate_le dep x m)
      (fun p => by dsimp only [τ_s]; linarith [hle p])
      (fun p => by dsimp only [τ_s]; linarith [hwid p])
      hs_ind hhi_ind hX_s_m hX_hi_m
    have hX_sc : ∀ p : UnifiedSpace H R, switchedCox (sw p.1) (lamSw p.1) (rate p.1) (rate p.1)
        (mean p.1) (mean p.1) (fun m => pausedPath (p.2 (.devBiasCells x 0 m)))
        (fun m => pausedPath (p.2 (.devBiasCells x 1 m))) = X p :=
      fun p => (devBiasEp_eq_switchedCox_sh dep x p).symm
    simp_rw [hX_sc] at hraw
    simpa only [ENNReal.ofReal_one, mul_one] using hraw
  -- Combine Step 1 + Term A + Term B
  rw [hstep1]
  have hsum : ∫⁻ p : UnifiedSpace H R, W_out p * Ev.indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasWinProb W) * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
    unfold fpDevBiasWinProb
    rw [ENNReal.ofReal_min, min_mul]
    refine le_min ?_ ?_
    · rw [ENNReal.ofReal_one, one_mul]
      refine lintegral_mono fun p => ?_
      by_cases he : p ∈ Ev
      · rw [Set.indicator_of_mem he, mul_one]
      · rw [Set.indicator_of_notMem he, mul_zero]
        exact zero_le
    have hpt_le : ∀ p, W_out p * Ev.indicator (fun _ => (1 : ℝ≥0∞)) p
        ≤ W_out p * EvA.indicator (fun _ => (1 : ℝ≥0∞)) p
          + W_out p * EvB.indicator (fun _ => (1 : ℝ≥0∞)) p := fun p => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hEv_sub p) zero_le
    refine (lintegral_mono hpt_le).trans ?_
    have hma : Measurable fun p : UnifiedSpace H R => W_out p * EvA.indicator (fun _ => (1 : ℝ≥0∞)) p :=
      hWo_m.mul (measurable_const.indicator hEvA_m)
    rw [lintegral_add_left hma]
    refine (add_le_add hTermA hTermB).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by have := fpDevBiasLoad_nonneg; have := fpDevBiasCvarSharp_pos; positivity)
      (mul_nonneg fpDevBiasRate_nonneg (by linarith))]
    congr 2
    have hrate_pos : 0 < fpDevBiasRate := fpDevBias_pos.2.1
    have ha_pos : 0 < backlogFactor pop.biasCap * fpDevBiasCvarSharp := mul_pos hfactor fpDevBiasCvarSharp_pos
    have hid : backlogFactor pop.biasCap * fpDevBiasCvarSharp / W_0 + fpDevBiasRate * W_0
        = 2 * Real.sqrt (backlogFactor pop.biasCap * fpDevBiasCvarSharp * fpDevBiasRate) := by
      set a := backlogFactor pop.biasCap * fpDevBiasCvarSharp
      set b := fpDevBiasRate
      have hW0_eq : W_0 = Real.sqrt a / Real.sqrt b := Real.sqrt_div ha_pos.le b
      rw [hW0_eq, Real.sqrt_mul ha_pos.le]
      have hs1 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hs2 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hrate_pos
      have hsq1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
      have hsq2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hrate_pos.le
      field_simp [hs1.ne', hs2.ne']
      rw [hsq1, hsq2]; ring
    linarith
  refine (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hWo_int zero_le)) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (fpDevBiasWinProb_nonneg hW),
    ← ENNReal.ofReal_mul (fpDevBiasAmpSq_pos.le)]
  congr 1; ring

/-- Fixed-time case evaluated by the native population report. The device can
be the capture device or any speaker, and the interval may start before zero. -/
theorem biasWindow_fixed [TimingSupport pop] [DecidableEq H] (dep : Deployment H R)
    (x : Option (Fin R)) (t W : Time) (hW : 0 ≤ W) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
      (devBiasStepWinSq dep x (fun _ => t) (fun _ => t + W) p) ∂unifiedMeasure
        ≤ ENNReal.ofReal (biasWindow W).2 := by
  rw [biasWindow_real]
  exact unified_devBiasStepWinSq_le dep x measurable_const measurable_const hW
    (fun _ => le_add_of_nonneg_right hW) (fun _ => by simp)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

end SharpDevBiasStepWindowL2

end Unisono.Solutions.Tight
