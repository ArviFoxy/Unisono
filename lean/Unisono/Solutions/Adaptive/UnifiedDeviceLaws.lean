-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedFullPriorDelays
public import Unisono.Solutions.Adaptive.UnifiedMeasurable
public import Mathlib.Analysis.Real.Pi.Bounds
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

section GaussianAndExpTails

/-- Linear combination law for independent centered Gaussians with arbitrary variances `v₁, v₂`. -/
theorem fp_hasLaw_gaussian_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {v₁ v₂ : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v₁) P) (hY : HasLaw Y (gaussianReal 0 v₂) P)
    (hind : IndepFun X Y P) (a b : ℝ) :
    HasLaw (fun ω => a * X ω + b * Y ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * v₁
        + NNReal.mk (b ^ 2) (sq_nonneg b) * v₂)) P := by
  have ha : HasLaw (fun ω => a * X ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * v₁)) P := by
    refine ⟨hX.aemeasurable.const_mul a, ?_⟩
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v₁) a
    rw [mul_zero] at h1
    have hc : (fun ω => a * X ω) = (fun x => a * x) ∘ X := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a).aemeasurable
      hX.aemeasurable, hX.map_eq, h1]
  have hb : HasLaw (fun ω => b * Y ω)
      (gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b) * v₂)) P := by
    refine ⟨hY.aemeasurable.const_mul b, ?_⟩
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v₂) b
    rw [mul_zero] at h1
    have hc : (fun ω => b * Y ω) = (fun x => b * x) ∘ Y := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul b).aemeasurable
      hY.aemeasurable, hY.map_eq, h1]
  have hind' : IndepFun (fun ω => a * X ω) (fun ω => b * Y ω) P :=
    hind.comp (measurable_const_mul a) (measurable_const_mul b)
  refine ⟨ha.aemeasurable.add hb.aemeasurable, ?_⟩
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable).mp hind'
  rw [ha.map_eq, hb.map_eq] at hprod
  have hsum : (fun ω => a * X ω + b * Y ω)
      = (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun ω => (a * X ω, b * Y ω)) := rfl
  rw [hsum, ← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
    (ha.aemeasurable.prodMk hb.aemeasurable), hprod]
  have hconv := gaussianReal_conv_gaussianReal (m₁ := (0 : ℝ)) (m₂ := 0)
    (v₁ := NNReal.mk (a ^ 2) (sq_nonneg a) * v₁) (v₂ := NNReal.mk (b ^ 2) (sq_nonneg b) * v₂)
  rw [add_zero] at hconv; exact hconv

/-- `xiNet h` is standard Gaussian `N(0, 1)` under `hyperMeasure`. -/
theorem fp_hasLaw_xiNet (h : H) :
    HasLaw (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h)
      (gaussianReal 0 1) hyperMeasure := by
  have hind : IndepFun (fun θ : HyperSpace H R => θ .xiGlobalNet)
      (fun θ : HyperSpace H R => θ (.xiHostNet h)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet}) (T := {.xiHostNet h}) (by simp)
      (f' := fun u => u ⟨.xiGlobalNet, rfl⟩) (g' := fun v => v ⟨.xiHostNet h, rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
  have hl := fp_hasLaw_gaussian_linear (hasLaw_hyperCoord_fp .xiGlobalNet)
    (hasLaw_hyperCoord_fp (.xiHostNet h)) hind (4 / 5) (3 / 5)
  have hv : NNReal.mk ((4 / 5 : ℝ) ^ 2) (sq_nonneg _) * 1
      + NNReal.mk ((3 / 5 : ℝ) ^ 2) (sq_nonneg _) * 1 = 1 := by
    apply NNReal.eq; change (4 / 5 : ℝ) ^ 2 * 1 + (3 / 5 : ℝ) ^ 2 * 1 = 1; norm_num
  rw [hv] at hl; exact hl

section TargetLaw

set_option linter.concreteInstances false
variable [population : WorldPrior ℝ]

/-- The active target coordinate is still standard Gaussian at a measurable
time that ignores every individual target value. The switch index may depend
on the switch process and on this time. -/
theorem fp_activeTarget_hasLaw {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .targetRegimeParam m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω)) :
    HasLaw (fun p : UnifiedSpace H R =>
      p.1 (.targetRegimeParam (PathSample.targetRegime (extractHyper p.1) (τ p))))
      (gaussianReal 0 1) unifiedMeasure := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.targetRegime (extractHyper p.1) (τ p)
  have hM_m : Measurable M := fp_measurable_targetRegime hτ_m
  let Z (m : ℤ) (p : UnifiedSpace H R) := p.1 (.targetRegimeParam m)
  have hm (m : ℤ) : Measurable (Z m) :=
    (measurable_pi_apply (HyperCoord.targetRegimeParam m : HyperCoord H R)).comp measurable_fst
  have hF : Measurable (fun q : ℤ × UnifiedSpace H R => Z q.1 q.2) :=
    measurable_from_prod_countable_right hm
  have hz : Measurable (fun p => Z (M p) p) := hF.comp (hM_m.prodMk measurable_id)
  refine ⟨hz.aemeasurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hz hA]
  have heq : (fun p => Z (M p) p) ⁻¹' A = ⋃ m : ℤ, M ⁻¹' {m} ∩ Z m ⁻¹' A := by
    ext p
    simp
  have hterm (m : ℤ) : unifiedMeasure (M ⁻¹' {m} ∩ Z m ⁻¹' A) =
      unifiedMeasure (M ⁻¹' {m}) * gaussianReal 0 1 A := by
    have hind : IndepFun M (fun p : UnifiedSpace H R => p.1 (.targetRegimeParam m))
        unifiedMeasure :=
      indepFun_unified_hyperCoord (.targetRegimeParam m) ⟨0⟩ hM_m fun θ₁ θ₂ ω hne' => by
        unfold M PathSample.targetRegime PathSample.targetSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' .swTargetCells (by simp), hne' .swTargetRateG (by simp), hτ_noG m θ₁ θ₂ ω hne']
    have hlaw : HasLaw (Z m) (gaussianReal 0 1) unifiedMeasure :=
      hasLaw_unified_hyperCoord (.targetRegimeParam m)
    rw [hind.measure_inter_preimage_eq_mul {m} A (measurableSet_singleton m) hA,
      ← Measure.map_apply (hm m) hA, hlaw.map_eq]
  have hdisj : Pairwise fun m₁ m₂ : ℤ => Disjoint (M ⁻¹' {m₁}) (M ⁻¹' {m₂}) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2)
  have hsum_one : ∑' m : ℤ, unifiedMeasure (M ⁻¹' {m}) = 1 := by
    rw [← measure_iUnion hdisj fun m => hM_m (measurableSet_singleton m)]
    have huniv : ⋃ m : ℤ, M ⁻¹' {m} = Set.univ := by ext p; simp
    rw [huniv, measure_univ]
  have hd : Pairwise fun i j : ℤ => Disjoint (M ⁻¹' {i} ∩ Z i ⁻¹' A) (M ⁻¹' {j} ∩ Z j ⁻¹' A) :=
    fun i j hne => (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [heq, measure_iUnion hd fun m => (hM_m (measurableSet_singleton m)).inter (hm m hA)]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, hsum_one, one_mul]

/-- A clock may depend on the switching process. It must ignore the
target marks themselves, so the active mark retains its Gaussian law. -/
theorem targetMoment_at {τ : UnifiedSpace H R → Time} (hτ : Measurable τ)
    (hmark : ∀ m θ₁ θ₂ ω, (∀ c ≠ .targetRegimeParam m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω)) (n : ℕ) :
    (∫⁻ p, ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) (τ p) ^ n)
      ∂unifiedMeasure) =
    ENNReal.ofReal (Real.exp ((n : ℝ) * Real.log population.target.median + (n * population.target.logSd) ^ 2 / 2)) := by
  let f := fun z : ℝ => ENNReal.ofReal (Real.exp (Real.log population.target.median + population.target.logSd * z) ^ n)
  have hf : Measurable f := by unfold f; fun_prop
  exact ((fp_activeTarget_hasLaw hτ hmark).lintegral_comp hf.aemeasurable).trans
    (logNorm_lintegral_pow_eq _ _ _)

end TargetLaw

end GaussianAndExpTails

section CoordSplitAndHostPaused

/-- Hyperparameter coordinates used exclusively by clocks and device oscillators. -/
def isClockDevHyperCoord : HyperCoord H R → Prop
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devHostCouplingG _ | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _ => True
  | _ => False

/-- Dynamic coordinates used exclusively by clocks and device oscillators/startup staggers. -/
def isClockDevDynCoord : DynCoord H R → Prop
  | .devStartG _ | .hostOffsetG _ | .hostLogRateG _ | .hostWanderGP _ _
  | .devLogRateG _ | .devWanderGP _ _ => True
  | _ => False

section ClockLaw
set_option linter.concreteInstances false
variable [population : WorldPrior ℝ]

theorem devTimeOf_clockDev_only (dep : Deployment H R) (x : Option (Fin R))
    {p₁ p₂ : UnifiedSpace H R} {t₀₁ t₀₂ a : Time}
    (hH : ∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) (ht₀ : t₀₁ = t₀₂) :
    PathSample.devTimeOf (extractHyper p₁.1) (extractDyn p₁.2) dep x t₀₁ a
      = PathSample.devTimeOf (extractHyper p₂.1) (extractDyn p₂.2) dep x t₀₂ a := by
  subst ht₀
  have hlr : PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep x
      = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep x := by
    funext t
    unfold PathSample.devLogRateAt PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
      PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.hostWanderTime
      PathSample.devSkewScale PathSample.devWanderAmp PathSample.devWanderTime
      extractHyper extractHyperCoord extractDyn extractDynCoord
    dsimp only
    rw [hH (.devHostCouplingG x) trivial, hH (.hostSkewScaleG _) trivial,
      hD (.hostLogRateG _) trivial, hH (.devSkewScaleG x) trivial, hD (.devLogRateG x) trivial]
    congr 1; congr 1
    · congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hH (.hostWanderAmpG _ k) trivial, hH (.hostWanderTimeG _ k) trivial,
        hD (.hostWanderGP _ k) trivial]
    · congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hH (.devWanderAmpG x k) trivial, hH (.devWanderTimeG x k) trivial,
        hD (.devWanderGP x k) trivial]
  unfold PathSample.devTimeOf; rw [hlr]

theorem captureAt_clockDev_only (dep : Deployment H R) (n : ℕ) {p₁ p₂ : UnifiedSpace H R}
    (hH : ∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) :
    PathSample.captureAt (extractHyper p₁.1) (extractDyn p₁.2) dep n
      = PathSample.captureAt (extractHyper p₂.1) (extractDyn p₂.2) dep n :=
  devTimeOf_clockDev_only dep none hH hD rfl

end ClockLaw

private theorem dp_measurable_hyperRegimeEval {Z : ℤ → HyperSpace H R → ℝ}
    (hZ : ∀ m, Measurable (Z m)) {M : UnifiedSpace H R → ℤ} (hM : Measurable M) :
    Measurable fun p : UnifiedSpace H R => Z (M p) p.1 := by
  have heq : (fun p : UnifiedSpace H R => Z (M p) p.1)
      = (fun q : ℤ × HyperSpace H R => Z q.1 q.2) ∘ fun p => (M p, p.1) := rfl
  rw [heq]
  exact (measurable_from_prod_countable_right hZ).comp (hM.prodMk measurable_fst)

/-- Exact full-prior 4th-moment cap for `devCbJitter` (`≈ 3.482e-12 s⁴`). -/
def fpDevCbJitterPow4Mean : ℝ :=
  24 * (1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 8 * (1 / 2 : ℝ) ^ 2 + 8 * (2 / 5 : ℝ) ^ 2)

theorem fpDevCbJitterPow4Mean_nonneg : 0 ≤ fpDevCbJitterPow4Mean := by
  unfold fpDevCbJitterPow4Mean; positivity

/-- **Full-prior 4th-moment bound for `devCbJitter`** at any measurable random time `τ`
independent of `devRegimeParam x 0 _` and `devCbExp x b`. -/
theorem unified_devCbJitter_pow4_lintegral_le (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noExp : ∀ θ ω₁ ω₂, (∀ d ≠ .devCbExp x b, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := by
  let h := PathSample.devHost dep x
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let A : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000) * Real.exp (1 + (1 / 2) * p.1 (.xiHostOs h)
      + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
  have hA_nn : ∀ p, 0 ≤ A p := fun p => by dsimp only [A]; positivity
  have hpt : ∀ p, PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4
      ≤ A p ^ 4 * (max 0 (p.2 (.devCbExp x b))) ^ 4 := fun p => by
    have h1 : PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p)
        ≤ A p * max 0 (p.2 (.devCbExp x b)) := by
      unfold PathSample.devCbJitter PathSample.logNorm PathSample.xiOs A M h
      have hst := sigmoid_mul_tanh_le_one
        (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1
          (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))
        (PathSample.devGP (extractHyper p.1) x 0 (τ p))
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      change Real.exp (Real.log (1 / 10000) + (1 / 2) * p.1 (.xiHostOs (PathSample.devHost dep x))
          + (2 / 5) * p.1 (.devRegimeParam x 0
              (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1
            (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))
          * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 (τ p))) ≤ _
      rw [← Real.exp_add, show (1 / 10000 : ℝ) * Real.exp (1
            + (1 / 2) * p.1 (.xiHostOs (PathSample.devHost dep x))
            + (2 / 5) * p.1 (.devRegimeParam x 0
              (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))
          = Real.exp (Real.log (1 / 10000) + (1
            + (1 / 2) * p.1 (.xiHostOs (PathSample.devHost dep x))
            + (2 / 5) * p.1 (.devRegimeParam x 0
              (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))) by
        rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (PathSample.devCbJitter_nonneg ..) h1 4
  have hA4_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p ^ 4) := by
    have hos : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    have hg := dp_measurable_hyperRegimeEval (Z := fun m θ => θ (.devRegimeParam x 0 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)) hM_m
    exact ENNReal.measurable_ofReal.comp
      ((((((hos.const_mul (1 / 2 : ℝ)).const_add (1 : ℝ)).add
        (hg.const_mul (2 / 5 : ℝ))).exp).const_mul (1 / 10000 : ℝ)).pow_const 4)
  have hE4_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4) :=
    (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4)).comp
      ((measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd)
  have hindE : IndepFun (fun p => ENNReal.ofReal (A p ^ 4))
      (fun p : UnifiedSpace H R => ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4))
      unifiedMeasure :=
    (indepFun_unified_dynCoord (.devCbExp x b) ⟨0⟩ hA4_m fun θ ω₁ ω₂ hne' => by
      dsimp only [A, M]; rw [hτ_noExp θ ω₁ ω₂ hne']).comp
      measurable_id (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4))
  calc ∫⁻ p, ENNReal.ofReal
          (PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4)
          ∂unifiedMeasure
      ≤ ∫⁻ p, ENNReal.ofReal (A p ^ 4) * ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4)
          ∂unifiedMeasure := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg (hA_nn p) 4)]
        exact ENNReal.ofReal_le_ofReal (hpt p)
    _ = (∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂unifiedMeasure) * ENNReal.ofReal 24 := by
        rw [lintegral_mul_of_indepFun hA4_m hE4_m hindE]
        have hlaw := hasLaw_unified_dynCoord (H := H) (R := R) (.devCbExp x b)
        have hmD : Measurable fun p : UnifiedSpace H R => p.2 (.devCbExp x b) :=
          (measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd
        rw [← lintegral_map
          (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4)) hmD, hlaw.map_eq]
        change (∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂unifiedMeasure)
          * (∫⁻ z : ℝ, ENNReal.ofReal ((max 0 z) ^ 4) ∂unitExp) = _
        rw [unitExp_lintegral_pow 4]; norm_num [Nat.factorial]
    _ = ((∫⁻ p, ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * p.1 (.xiHostOs h)))
            ∂unifiedMeasure) * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) ^ 2 / 2)))
          * ENNReal.ofReal 24 := by
        congr 1
        have hsep : ∀ p, ENNReal.ofReal (A p ^ 4)
            = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * p.1 (.xiHostOs h)))
              * ENNReal.ofReal (Real.exp ((8 / 5) * p.1 (.devRegimeParam x 0 (M p)))) := fun p => by
          dsimp only [A]
          rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← Real.exp_natCast_mul, mul_assoc,
            ← Real.exp_add]
          congr 2; congr 1; push_cast; ring
        simp_rw [hsep]
        exact lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 0 m)
          (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
          (by have : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
                (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
              fun_prop) hM_m
          (fun m θ₁ θ₂ ω hne' => Prod.ext
            (by dsimp only; rw [hne' (.xiHostOs h) (by simp)])
            (by
              dsimp only [M]; unfold PathSample.hostRegime PathSample.hostSwRate extractHyper
                extractHyperCoord
              dsimp only
              rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp),
                hτ_noG m θ₁ θ₂ ω hne'])) (8 / 5)
    _ = ENNReal.ofReal fpDevCbJitterPow4Mean := by
        rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
          ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * θ (.xiHostOs h)))) (by fun_prop)]
        have h0 : ∀ θ : HyperSpace H R,
            ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * θ (.xiHostOs h)))
            = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp 4)
              * ENNReal.ofReal (Real.exp (2 * θ (.xiHostOs h))) := fun θ => by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        simp_rw [h0]
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) 2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc (1 / 10000 : ℝ) ^ 4 * Real.exp 4
              * Real.exp (2 ^ 2 / 2) * Real.exp ((8 / 5) ^ 2 / 2) * 24
            = 24 * (1 / 10000 : ℝ) ^ 4
              * (Real.exp 4 * Real.exp (2 ^ 2 / 2) * Real.exp ((8 / 5) ^ 2 / 2)) := by ring
          _ = 24 * (1 / 10000 : ℝ) ^ 4
              * Real.exp (4 + 2 ^ 2 / 2 + (8 / 5) ^ 2 / 2) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ = fpDevCbJitterPow4Mean := by
              unfold fpDevCbJitterPow4Mean; congr 2; ring

/-! ## Capture overflow under the full prior

Bound the expected number of unkept capture blocks by accounting for
callback jitter, work already queued at startup, and later host pauses. -/

open Unisono.Spec.Streaming (backlog_nonneg)

/-- For any monotone function `X : ℝ → ℝ` with `IsBacklog X s (backlog X s)` and
`IsBacklog X t (backlog X t)` (`s ≤ t`), `backlog X t ≤ backlog X s + (X t - X s)`. -/
theorem backlog_le_add_inc {X : ℝ → ℝ} (hmono : Monotone X) {s t : ℝ} (hst : s ≤ t)
    (hs : IsBacklog X s (backlog X s)) (ht : IsBacklog X t (backlog X t)) :
    backlog X t ≤ backlog X s + (X t - X s) := by
  have hs_nn : 0 ≤ backlog X s := by
    have h0 : X s - X s - (s - s) ∈ {x | ∃ u ≤ s, x = X s - X u - (s - u)} := ⟨s, le_rfl, rfl⟩
    have := hs.1 h0; linarith
  refine ht.2 ?_
  rintro x ⟨u, hut, rfl⟩
  by_cases hus : u ≤ s
  · have hu_le : X s - X u - (s - u) ≤ backlog X s := hs.1 ⟨u, hus, rfl⟩
    linarith
  · push Not at hus
    have hXu : X s ≤ X u := hmono hus.le
    linarith

/-- Whenever `s ≤ t` and `t - s ≤ backlog X s`, the backlog drains by at least `t - s`:
`backlog X t ≤ backlog X s + (X t - X s) - (t - s)`. -/
theorem backlog_le_drain_of_le_backlog {X : ℝ → ℝ} (hmono : Monotone X) {s t : ℝ} (_hst : s ≤ t)
    (hdrain : t - s ≤ backlog X s)
    (hs : IsBacklog X s (backlog X s)) (ht : IsBacklog X t (backlog X t)) :
    backlog X t ≤ backlog X s + (X t - X s) - (t - s) := by
  refine ht.2 ?_
  rintro x ⟨u, hut, rfl⟩
  by_cases hus : u ≤ s
  · have hu_le : X s - X u - (s - u) ≤ backlog X s := hs.1 ⟨u, hus, rfl⟩
    linarith
  · push Not at hus
    have hXu : X s ≤ X u := hmono hus.le
    linarith

/-- **Pathwise disjoint busy-interval sum theorem (`pathwise_disjoint_busy_sum_le`):**
if `a k ≤ b k ≤ a (k + 1)` lie in `[t0, U]` and each interval satisfies
`b k - a k ≤ backlog X (a k)`, then `∑ k < K, (b k - a k) ≤ backlog X t0 + (X U - X t0)`. -/
theorem pathwise_disjoint_busy_sum_le {X : ℝ → ℝ} (hmono : Monotone X)
    (hbl : ∀ t, IsBacklog X t (backlog X t)) {t0 U : ℝ} (ht0U : t0 ≤ U)
    {K : ℕ} {a b : ℕ → ℝ}
    (hab : ∀ k < K, a k ≤ b k)
    (hlo : ∀ k < K, t0 ≤ a k)
    (hhi : ∀ k < K, b k ≤ U)
    (hsep : ∀ k, k + 1 < K → b k ≤ a (k + 1))
    (hbusy : ∀ k < K, b k - a k ≤ backlog X (a k)) :
    (∑ k ∈ Finset.range K, (b k - a k)) ≤ backlog X t0 + (X U - X t0) := by
  have hbl_nn : ∀ t, 0 ≤ backlog X t := fun t => by
    have h0 := (hbl t).1 ⟨t, le_rfl, rfl⟩; linarith
  cases K with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      linarith [hbl_nn t0, hmono ht0U]
  | succ m =>
      have haux : ∀ n (hn : n ≤ m),
          (∑ k ∈ Finset.range (n + 1), (b k - a k)) + backlog X (b n)
            ≤ backlog X t0 + (X (b n) - X t0) := by
        intro n hn; induction n with
        | zero =>
            simp only [zero_add, Finset.range_one, Finset.sum_singleton]
            have h1 := backlog_le_add_inc hmono (hlo 0 (by omega)) (hbl t0) (hbl (a 0))
            have h2 := backlog_le_drain_of_le_backlog hmono (hab 0 (by omega)) (hbusy 0 (by omega))
              (hbl (a 0)) (hbl (b 0))
            linarith
        | succ d ihd =>
            rw [Finset.sum_range_succ]
            have hih := ihd (by omega)
            have hgap := backlog_le_add_inc hmono (hsep d (by omega)) (hbl (b d)) (hbl (a (d + 1)))
            have hdr := backlog_le_drain_of_le_backlog hmono (hab (d + 1) (by omega))
              (hbusy (d + 1) (by omega)) (hbl (a (d + 1))) (hbl (b (d + 1)))
            linarith
      have hm := haux m le_rfl
      have hX_le : X (b m) ≤ X U := hmono (hhi m (by omega))
      linarith [hbl_nn (b m)]

/-- The earlier constant-amplitude estimate follows by dropping the factor. -/
theorem unified_hostPaused_inc_and_jump_le (h : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h t
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpHostPausedLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h t}
      ≤ ENNReal.ofReal (fpHostPausedRate * (t - s))) := by
  have hq := unified_hostPaused_inc_and_jump_le_modulated (R := R) h hst
  exact ⟨hq.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpHostPausedLoad_nonneg QueueModulation.ratio_mem.2.le) (sub_nonneg.mpr hst))),
    hq.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpHostPausedRate_nonneg QueueModulation.ratio_mem.2.le) (sub_nonneg.mpr hst)))⟩

/-- Product-of-products commutation equivalence `(α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ)`. -/
def prodProdProdCommEquiv {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    ((α × β) × (γ × δ)) ≃ᵐ ((α × γ) × (β × δ)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private theorem measurePreserving_prodProdProdCommEquiv {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ)
    [IsProbabilityMeasure μα] [IsProbabilityMeasure μβ]
    [IsProbabilityMeasure μγ] [IsProbabilityMeasure μδ] :
    MeasurePreserving (prodProdProdCommEquiv (α := α) (β := β) (γ := γ) (δ := δ))
      ((μα.prod μβ).prod (μγ.prod μδ)) ((μα.prod μγ).prod (μβ.prod μδ)) := by
  refine ⟨prodProdProdCommEquiv.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun S₁ S₂ hS₁ hS₂ => ?_
  rw [Measure.map_apply prodProdProdCommEquiv.measurable (hS₁.prod hS₂)]
  have h1 : ((μα.prod μβ).prod (μγ.prod μδ))
        (prodProdProdCommEquiv ⁻¹' (S₁ ×ˢ S₂))
      = ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d,
          (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, c), (b, d))
          ∂μδ ∂μγ ∂μβ ∂μα := by
    have hm : Measurable fun p : (α × β) × (γ × δ) =>
        (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) (prodProdProdCommEquiv p) :=
      (measurable_const.indicator (hS₁.prod hS₂)).comp prodProdProdCommEquiv.measurable
    rw [← setLIntegral_one, ← lintegral_indicator (prodProdProdCommEquiv.measurable (hS₁.prod hS₂))]
    have hind : ∀ p : (α × β) × (γ × δ),
        (prodProdProdCommEquiv ⁻¹' (S₁ ×ˢ S₂)).indicator (fun _ => (1 : ℝ≥0∞)) p
          = (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) (prodProdProdCommEquiv p) := fun p => by
      by_cases hp : prodProdProdCommEquiv p ∈ S₁ ×ˢ S₂ <;> simp [hp]
    simp_rw [hind]
    rw [lintegral_prod _ hm.aemeasurable]
    refine (lintegral_prod _ (Measurable.lintegral_prod_right' hm).aemeasurable).trans ?_
    refine lintegral_congr fun a => lintegral_congr fun b => ?_
    exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h2 : (μα.prod μγ) S₁ * (μβ.prod μδ) S₂
      = ∫⁻ a, ∫⁻ c, ∫⁻ b, ∫⁻ d,
          (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, c), (b, d))
          ∂μδ ∂μβ ∂μγ ∂μα := by
    have hm : Measurable fun q : (α × γ) × (β × δ) =>
        (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) q :=
      measurable_const.indicator (hS₁.prod hS₂)
    rw [← Measure.prod_prod, ← setLIntegral_one, ← lintegral_indicator (hS₁.prod hS₂)]
    rw [lintegral_prod _ hm.aemeasurable]
    refine (lintegral_prod _ (Measurable.lintegral_prod_right' hm).aemeasurable).trans ?_
    refine lintegral_congr fun a => lintegral_congr fun c => ?_
    exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [h1, h2]
  refine lintegral_congr fun a => ?_
  have hinner_m : Measurable fun q : γ × β =>
      ∫⁻ d, (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, q.1), (q.2, d)) ∂μδ := by
    have hm0 : Measurable fun x : (γ × β) × δ =>
        (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, x.1.1), (x.1.2, x.2)) :=
      (measurable_const.indicator (hS₁.prod hS₂)).comp
        ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact Measurable.lintegral_prod_right' hm0
  exact (lintegral_lintegral_swap (f := fun c b =>
    ∫⁻ d, (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, c), (b, d)) ∂μδ)
    hinner_m.aemeasurable).symm

/-- Coordinate-split equivalence of `UnifiedSpace H R` into `(Ph, Pd)`-coordinates and their
complement, measure-preserving for `unifiedMeasure`. -/
def unifiedSplitEquiv (Ph : HyperCoord H R → Prop) (Pd : DynCoord H R → Prop)
    [DecidablePred Ph] [DecidablePred Pd] :
    UnifiedSpace H R ≃ᵐ
      (((c : {c // Ph c}) → c.1.Val) × ((d : {d // Pd d}) → d.1.Val)) ×
      (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) :=
  ((splitPiEquiv Ph HyperCoord.Val).prodCongr (splitPiEquiv Pd DynCoord.Val)).trans
    prodProdProdCommEquiv

theorem measurePreserving_unifiedSplitEquiv (Ph : HyperCoord H R → Prop) (Pd : DynCoord H R → Prop)
    [DecidablePred Ph] [DecidablePred Pd] :
    MeasurePreserving (unifiedSplitEquiv Ph Pd) unifiedMeasure
      (((Measure.infinitePi (fun c : {c // Ph c} => hyperCoordLaw c.1)).prod
          (Measure.infinitePi (fun d : {d // Pd d} => dynCoordLaw d.1))).prod
       ((Measure.infinitePi (fun c : {c // ¬ Ph c} => hyperCoordLaw c.1)).prod
          (Measure.infinitePi (fun d : {d // ¬ Pd d} => dynCoordLaw d.1)))) := by
  have h1 := measurePreserving_splitPiEquiv Ph (hyperCoordLaw (H := H) (R := R))
  have h2 := measurePreserving_splitPiEquiv Pd (dynCoordLaw (H := H) (R := R))
  exact (measurePreserving_prodProdProdCommEquiv _ _ _ _).comp (h1.prod h2)

/-- **Measurability-free coordinate-split freezing (`lintegral_unified_split_frozen_le`):**
if `τ` depends ONLY on `(Ph, Pd)`-coordinates and `F` depends ONLY on complement coordinates,
and `∀ a, ∫⁻ p, F p a ∂unifiedMeasure ≤ C`, then `∫⁻ p, F p (τ p) ∂unifiedMeasure ≤ C`! -/
theorem lintegral_unified_split_frozen_le {α : Type*}
    (Ph : HyperCoord H R → Prop) (Pd : DynCoord H R → Prop)
    [DecidablePred Ph] [DecidablePred Pd]
    {τ : UnifiedSpace H R → α} {F : UnifiedSpace H R → α → ℝ≥0∞} {C : ℝ≥0∞}
    (hτ_only : ∀ p₁ p₂, (∀ c, Ph c → p₁.1 c = p₂.1 c) → (∀ d, Pd d → p₁.2 d = p₂.2 d) →
      τ p₁ = τ p₂)
    (hF_comp : ∀ p₁ p₂ a, (∀ c, ¬ Ph c → p₁.1 c = p₂.1 c) → (∀ d, ¬ Pd d → p₁.2 d = p₂.2 d) →
      F p₁ a = F p₂ a)
    (hbd : ∀ a, ∫⁻ p : UnifiedSpace H R, F p a ∂unifiedMeasure ≤ C) :
    ∫⁻ p : UnifiedSpace H R, F p (τ p) ∂unifiedMeasure ≤ C := by
  let e := unifiedSplitEquiv Ph Pd
  let μU := (Measure.infinitePi (fun c : {c // Ph c} => hyperCoordLaw c.1)).prod
    (Measure.infinitePi (fun d : {d // Pd d} => dynCoordLaw d.1))
  let μV := (Measure.infinitePi (fun c : {c // ¬ Ph c} => hyperCoordLaw c.1)).prod
    (Measure.infinitePi (fun d : {d // ¬ Pd d} => dynCoordLaw d.1))
  have hmp : MeasurePreserving e unifiedMeasure (μU.prod μV) :=
    measurePreserving_unifiedSplitEquiv Ph Pd
  have hmp_symm : MeasurePreserving e.symm (μU.prod μV) unifiedMeasure :=
    hmp.symm e
  have : IsProbabilityMeasure μU := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure μV := Measure.prod.instIsProbabilityMeasure _ _
  rw [← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [lintegral_eq_nnreal]
  refine iSup₂_le fun g hg => ?_
  have hg_le : ∀ u v, (g (u, v) : ℝ≥0∞) ≤ F (e.symm (u, v)) (τ (e.symm (u, v))) := fun u v =>
    hg (u, v)
  have hmeas_g : Measurable fun q => (g q : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp g.measurable
  have hg_int : (g.map ENNReal.ofNNReal).lintegral (μU.prod μV)
      = ∫⁻ q, (g q : ℝ≥0∞) ∂(μU.prod μV) := (SimpleFunc.lintegral_eq_lintegral _ _).symm
  rw [hg_int, lintegral_prod _ hmeas_g.aemeasurable]
  have hinner : ∀ u, ∫⁻ v, (g (u, v) : ℝ≥0∞) ∂μV ≤ C := fun u => by
    have hne_v : Nonempty (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) := by
      by_contra hempty
      have : IsEmpty (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) :=
        not_nonempty_iff.mp hempty
      have h0 : μV Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
      exact one_ne_zero (measure_univ (μ := μV) ▸ h0)
    obtain ⟨v₀⟩ := hne_v
    set a := τ (e.symm (u, v₀))
    have hτ_eq : ∀ v, τ (e.symm (u, v)) = a := fun v =>
      hτ_only _ _
        (fun c hc => by
          change (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v.1) c
            = (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v₀.1) c
          simp [splitPiEquiv, hc])
        (fun d hd => by
          change (splitPiEquiv Pd DynCoord.Val).symm (u.2, v.2) d
            = (splitPiEquiv Pd DynCoord.Val).symm (u.2, v₀.2) d
          simp [splitPiEquiv, hd])
    have hF_indep : ∀ u' v, F (e.symm (u, v)) a = F (e.symm (u', v)) a := fun u' v =>
      hF_comp _ _ a
        (fun c hc => by
          change (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v.1) c
            = (splitPiEquiv Ph HyperCoord.Val).symm (u'.1, v.1) c
          simp [splitPiEquiv, hc])
        (fun d hd => by
          change (splitPiEquiv Pd DynCoord.Val).symm (u.2, v.2) d
            = (splitPiEquiv Pd DynCoord.Val).symm (u'.2, v.2) d
          simp [splitPiEquiv, hd])
    have hg_le_a : ∀ u' v, (g (u, v) : ℝ≥0∞) ≤ F (e.symm (u', v)) a := fun u' v => by
      rw [← hF_indep u' v, ← hτ_eq v]; exact hg_le u v
    calc ∫⁻ v, (g (u, v) : ℝ≥0∞) ∂μV
        = ∫⁻ _u', (∫⁻ v, (g (u, v) : ℝ≥0∞) ∂μV) ∂μU := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ q : _ × _, (g (u, q.2) : ℝ≥0∞) ∂(μU.prod μV) :=
          (lintegral_prod (fun q : _ × _ => (g (u, q.2) : ℝ≥0∞))
            (hmeas_g.comp (measurable_const.prodMk measurable_snd)).aemeasurable).symm
      _ ≤ ∫⁻ q, F (e.symm q) a ∂(μU.prod μV) := lintegral_mono fun q => hg_le_a q.1 q.2
      _ = ∫⁻ p, F p a ∂unifiedMeasure :=
          hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding (fun p => F p a)
      _ ≤ C := hbd a
  calc ∫⁻ u, ∫⁻ v, (g (u, v) : ℝ≥0∞) ∂μV ∂μU
      ≤ ∫⁻ _u, C ∂μU := lintegral_mono hinner
    _ = C := by rw [lintegral_const, measure_univ, mul_one]

/-- **Countable-index coordinate-split probability bound (`measure_unified_split_countable_le`):**
if `m : UnifiedSpace H R → ℤ` is measurable and depends ONLY on `(Ph, Pd)`-coordinates, and for
every `k : ℤ`, `Q k` depends ONLY on complement coordinates with `unifiedMeasure (Q k) ≤ C`, then
`unifiedMeasure {p | p ∈ Q (m p)} ≤ C` (ZERO measurability assumption on `Q k`!). -/
theorem measure_unified_split_countable_le
    (Ph : HyperCoord H R → Prop) (Pd : DynCoord H R → Prop)
    [DecidablePred Ph] [DecidablePred Pd]
    {m : UnifiedSpace H R → ℤ} {Q : ℤ → Set (UnifiedSpace H R)} {C : ℝ≥0∞}
    (hm_meas : Measurable m)
    (hm_only : ∀ p₁ p₂, (∀ c, Ph c → p₁.1 c = p₂.1 c) → (∀ d, Pd d → p₁.2 d = p₂.2 d) →
      m p₁ = m p₂)
    (hQ_comp : ∀ k p₁ p₂, (∀ c, ¬ Ph c → p₁.1 c = p₂.1 c) → (∀ d, ¬ Pd d → p₁.2 d = p₂.2 d) →
      (p₁ ∈ Q k ↔ p₂ ∈ Q k))
    (hbd : ∀ k, unifiedMeasure (Q k) ≤ C) :
    unifiedMeasure {p : UnifiedSpace H R | p ∈ Q (m p)} ≤ C := by
  let e := unifiedSplitEquiv Ph Pd
  let μU := (Measure.infinitePi (fun c : {c // Ph c} => hyperCoordLaw c.1)).prod
    (Measure.infinitePi (fun d : {d // Pd d} => dynCoordLaw d.1))
  let μV := (Measure.infinitePi (fun c : {c // ¬ Ph c} => hyperCoordLaw c.1)).prod
    (Measure.infinitePi (fun d : {d // ¬ Pd d} => dynCoordLaw d.1))
  have hmp : MeasurePreserving e unifiedMeasure (μU.prod μV) :=
    measurePreserving_unifiedSplitEquiv Ph Pd
  have : IsProbabilityMeasure μU := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure μV := Measure.prod.instIsProbabilityMeasure _ _
  have hne_u : Nonempty (((c : {c // Ph c}) → c.1.Val) × ((d : {d // Pd d}) → d.1.Val)) := by
    by_contra hempty
    have : IsEmpty (((c : {c // Ph c}) → c.1.Val) × ((d : {d // Pd d}) → d.1.Val)) :=
      not_nonempty_iff.mp hempty
    have h0 : μU Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    exact one_ne_zero (measure_univ (μ := μU) ▸ h0)
  have hne_v : Nonempty (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) := by
    by_contra hempty
    have : IsEmpty (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) :=
      not_nonempty_iff.mp hempty
    have h0 : μV Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    exact one_ne_zero (measure_univ (μ := μV) ▸ h0)
  obtain ⟨u₀⟩ := hne_u; obtain ⟨v₀⟩ := hne_v
  let mU : _ → ℤ := fun u => m (e.symm (u, v₀))
  let QV : ℤ → Set _ := fun k => {v | e.symm (u₀, v) ∈ Q k}
  have hmU_eq : ∀ u v, m (e.symm (u, v)) = mU u := fun u v =>
    hm_only _ _
      (fun c hc => by
        change (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v.1) c
          = (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v₀.1) c
        simp [splitPiEquiv, hc])
      (fun d hd => by
        change (splitPiEquiv Pd DynCoord.Val).symm (u.2, v.2) d
          = (splitPiEquiv Pd DynCoord.Val).symm (u.2, v₀.2) d
        simp [splitPiEquiv, hd])
  have hQV_eq : ∀ k u v, e.symm (u, v) ∈ Q k ↔ v ∈ QV k := fun k u v =>
    hQ_comp k _ _
      (fun c hc => by
        change (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v.1) c
          = (splitPiEquiv Ph HyperCoord.Val).symm (u₀.1, v.1) c
        simp [splitPiEquiv, hc])
      (fun d hd => by
        change (splitPiEquiv Pd DynCoord.Val).symm (u.2, v.2) d
          = (splitPiEquiv Pd DynCoord.Val).symm (u₀.2, v.2) d
        simp [splitPiEquiv, hd])
  have hcov : {p : UnifiedSpace H R | p ∈ Q (m p)}
      ⊆ ⋃ k : ℤ, e ⁻¹' ((mU ⁻¹' {k}) ×ˢ QV k) := by
    intro p hp
    rw [Set.mem_iUnion]; refine ⟨m p, ?_⟩
    have hpe : e.symm (e p) = p := e.symm_apply_apply p
    refine ⟨?_, ?_⟩
    · show mU (e p).1 = m p; rw [← hmU_eq (e p).1 (e p).2, Prod.mk.eta, hpe]
    · exact (hQV_eq (m p) (e p).1 (e p).2).mp (by rwa [Prod.mk.eta, hpe])
  have hQk_eq : ∀ k, unifiedMeasure (Q k) = μV (QV k) := fun k => by
    have hpre : Q k = e ⁻¹' (Set.univ ×ˢ QV k) := by
      ext p; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
      have hpe : e.symm (e p) = p := e.symm_apply_apply p
      have hiff := hQV_eq k (e p).1 (e p).2
      rw [Prod.mk.eta, hpe] at hiff; exact hiff
    rw [hpre, hmp.measure_preimage_emb e.measurableEmbedding, Measure.prod_prod, measure_univ,
      one_mul]
  have hmU_m : Measurable mU :=
    hm_meas.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hsum_one : ∑' k : ℤ, μU (mU ⁻¹' {k}) = 1 := by
    have hdisj : Pairwise fun k₁ k₂ : ℤ => Disjoint (mU ⁻¹' {k₁}) (mU ⁻¹' {k₂}) :=
      fun k₁ k₂ hne => Set.disjoint_left.mpr fun u (h1 : mU u = k₁) (h2 : mU u = k₂) =>
        hne (h1.symm.trans h2)
    rw [← measure_iUnion hdisj fun k => hmU_m (measurableSet_singleton k)]
    have huniv : ⋃ k : ℤ, mU ⁻¹' {k} = Set.univ := by ext u; simp
    rw [huniv, measure_univ]
  calc unifiedMeasure {p | p ∈ Q (m p)}
      ≤ ∑' k : ℤ, unifiedMeasure (e ⁻¹' ((mU ⁻¹' {k}) ×ˢ QV k)) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ = ∑' k : ℤ, μU (mU ⁻¹' {k}) * μV (QV k) := by
        refine tsum_congr fun k => ?_
        rw [hmp.measure_preimage_emb e.measurableEmbedding, Measure.prod_prod]
    _ ≤ ∑' k : ℤ, μU (mU ⁻¹' {k}) * C :=
        tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (hQk_eq k ▸ hbd k) zero_le
    _ = C := by rw [ENNReal.tsum_mul_right, hsum_one, one_mul]

theorem hostPaused_clockDev_comp (h : H) {p₁ p₂ : UnifiedSpace H R}
    (hH : ∀ c, ¬ isClockDevHyperCoord c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, ¬ isClockDevDynCoord d → p₁.2 d = p₂.2 d) :
    PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) h
      = PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) h := by
  have hsw : (extractHyper p₁.1) (.swHostCells h) = (extractHyper p₂.1) (.swHostCells h) := by
    simp [extractHyper, extractHyperCoord, hH (.swHostCells h) (by simp [isClockDevHyperCoord])]
  have hlam : PathSample.hostSwRate (extractHyper p₁.1) h
      = PathSample.hostSwRate (extractHyper p₂.1) h := by
    simp [PathSample.hostSwRate, extractHyper, extractHyperCoord,
      hH (.swHostRateG h) (by simp [isClockDevHyperCoord])]
  have hxiOs : PathSample.xiOs (extractHyper p₁.1) h = PathSample.xiOs (extractHyper p₂.1) h := by
    simp [PathSample.xiOs, extractHyper, extractHyperCoord,
      hH (.xiHostOs h) (by simp [isClockDevHyperCoord])]
  have hxiNet : PathSample.xiNet (extractHyper p₁.1) h
      = PathSample.xiNet (extractHyper p₂.1) h := by
    simp [PathSample.xiNet, extractHyper, extractHyperCoord,
      hH .xiGlobalNet (by simp [isClockDevHyperCoord]),
      hH (.xiHostNet h) (by simp [isClockDevHyperCoord])]
  have hgp : ∀ idx, PathSample.hostGP (extractHyper p₁.1) h idx
      = PathSample.hostGP (extractHyper p₂.1) h idx := fun idx => by
    funext t; unfold PathSample.hostGP extractHyper extractHyperCoord; dsimp only
    rw [hH (.hostModGP h idx) (by simp [isClockDevHyperCoord]),
      hH (.hostModTimeG h idx) (by simp [isClockDevHyperCoord])]
  have hbl : PathSample.hostBlockLoad (extractHyper p₁.1) h
      = PathSample.hostBlockLoad (extractHyper p₂.1) h := by
    funext m t k; unfold PathSample.hostBlockLoad
    rw [hxiOs, hxiNet, hgp 0, hgp 1]
    simp only [extractHyper, extractHyperCoord, id_eq,
      hH (.hostRegimeParam h 0 m) (by simp [isClockDevHyperCoord]),
      hH (.hostRegimeParam h 1 m) (by simp [isClockDevHyperCoord]),
      hH (.hostRegimeParam h 2 m) (by simp [isClockDevHyperCoord]),
      hH (.hostRegimeParam h 3 m) (by simp [isClockDevHyperCoord])]
  have hreg : ∀ idx m, (extractHyper p₁.1) (.hostRegimeParam h idx m)
      = (extractHyper p₂.1) (.hostRegimeParam h idx m) := fun idx m =>
    hH (.hostRegimeParam h idx m) (by simp [isClockDevHyperCoord])
  have hcell : ∀ ph m, (extractDyn p₁.2) (.hostPauseCells h ph m)
      = (extractDyn p₂.2) (.hostPauseCells h ph m) := fun ph m => by
    simp [extractDyn, extractDynCoord, hD (.hostPauseCells h ph m) (by simp [isClockDevDynCoord])]
  unfold PathSample.hostPaused PathSample.hostPauseWeight PathSample.hostPauseMean₁
    PathSample.hostPauseMean₂
  rw [hsw, hlam, hbl, hxiOs]; simp_rw [hreg, hcell]

private theorem hostPaused_mono (p : UnifiedSpace H R) (h : H) :
    Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) :=
  switchedCox_monotone _ _ _ _ _ _ _ _

private theorem hostPaused_tame (p : UnifiedSpace H R) (h : H) :
    Processes.Tame (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) :=
  switchedCox_tame _ _ _ _ _ _ _ _

/-- **Random-time `hostPaused` increment & jump bounds** for ANY clock/device random times
`t₀ ≤ t₁` with `t₁ - t₀ ≤ L` (`L ≥ 0`). -/
theorem unified_hostPaused_clockDev_inc_and_jump_le (h : H)
    {t₀ t₁ : UnifiedSpace H R → Time} {L : ℝ} (hL : 0 ≤ L)
    (_ht_le : ∀ p, t₀ p ≤ t₁ p) (ht_span : ∀ p, t₁ p - t₀ p ≤ L)
    (ht₀_m : Measurable t₀)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpHostPausedLoad * L))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)}
      ≤ ENNReal.ofReal (fpHostPausedRate * L)) := by
  classical
  constructor
  · have hmono : ∀ p, PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)
        - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)
        ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p + L)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p) := fun p => by
      have h1 : PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)
          ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p + L) :=
        hostPaused_mono p h (by linarith [ht_span p])
      linarith
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hmono p)).trans ?_
    exact lintegral_unified_split_frozen_le isClockDevHyperCoord isClockDevDynCoord
      (τ := t₀)
      (F := fun p s => ENNReal.ofReal
        (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (s + L)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s))
      ht₀_cd
      (fun p₁ p₂ s hH hD => by rw [hostPaused_clockDev_comp h hH hD])
      (fun s => by
        have hb := (unified_hostPaused_inc_and_jump_le (R := R) h (by linarith : s ≤ s + L)).1
        rw [add_sub_cancel_left] at hb; exact hb)
  · have heps : ∀ ε : ℝ, 0 < ε →
        unifiedMeasure {p : UnifiedSpace H R |
          PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)
            < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)}
          ≤ ENNReal.ofReal (fpHostPausedRate * (L + ε)) := fun ε hε => by
      let m : UnifiedSpace H R → ℤ := fun p => Int.floor (t₀ p / ε)
      let Q : ℤ → Set (UnifiedSpace H R) := fun k =>
        {p | PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h ((k : ℝ) * ε)
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (((k : ℝ) + 1) * ε + L)}
      have hsub : {p : UnifiedSpace H R |
            PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)
              < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)}
          ⊆ {p | p ∈ Q (m p)} := by
        intro p hlt
        show PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h ((m p : ℝ) * ε)
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (((m p : ℝ) + 1) * ε + L)
        have hfl1 : (m p : ℝ) * ε ≤ t₀ p := (le_div_iff₀ hε).mp (Int.floor_le (t₀ p / ε))
        have hfl2 : t₀ p < ((m p : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)
        have h1 : PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h ((m p : ℝ) * ε)
            ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p) :=
          hostPaused_mono p h hfl1
        have h2 : PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)
            ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (((m p : ℝ) + 1) * ε + L)
            := hostPaused_mono p h (by linarith [ht_span p])
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
      refine (measure_mono hsub).trans ?_
      exact measure_unified_split_countable_le isClockDevHyperCoord isClockDevDynCoord
        (Int.measurable_floor.comp (ht₀_m.div_const ε))
        (fun p₁ p₂ hH hD => by dsimp only [m]; rw [ht₀_cd p₁ p₂ hH hD])
        (fun k p₁ p₂ hH hD => by
          change (PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) h ((k : ℝ) * ε)
            < PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) h
                (((k : ℝ) + 1) * ε + L))
            ↔ (PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) h ((k : ℝ) * ε)
            < PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) h
                (((k : ℝ) + 1) * ε + L))
          rw [hostPaused_clockDev_comp h hH hD])
        (fun k => by
          have hle : (k : ℝ) * ε ≤ ((k : ℝ) + 1) * ε + L := by linarith
          have hb := (unified_hostPaused_inc_and_jump_le (R := R) h hle).2
          have hdiff : ((k : ℝ) + 1) * ε + L - (k : ℝ) * ε = L + ε := by ring
          rw [hdiff] at hb; exact hb)
    have hnn : 0 ≤ fpHostPausedRate * L := mul_nonneg fpHostPausedRate_nonneg hL
    by_cases hr0 : fpHostPausedRate = 0
    · have h0 := heps 1 zero_lt_one; rw [hr0, zero_mul] at h0 ⊢; exact h0
    · have hrpos : 0 < fpHostPausedRate := lt_of_le_of_ne fpHostPausedRate_nonneg (Ne.symm hr0)
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      have hδr : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      have h1 := heps ((δ : ℝ) / fpHostPausedRate) (div_pos hδr hrpos)
      refine h1.trans ?_
      have hmul : fpHostPausedRate * (L + (δ : ℝ) / fpHostPausedRate)
          = fpHostPausedRate * L + (δ : ℝ) := by field_simp [hrpos.ne']
      rw [hmul, ENNReal.ofReal_add hnn hδr.le, ENNReal.ofReal_coe_nnreal]

/-- Markov 4th-moment tail for `devCbJitter` at any independent random time `τ`. -/
private theorem unified_devCbJitter_pow4_prob_le (dep : Deployment H R) (x : Option (Fin R))
    (b : ℕ) {τ : UnifiedSpace H R → Time} {thr : ℝ} (hthr : 0 < thr)
    (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noExp : ∀ θ ω₁ ω₂, (∀ d ≠ .devCbExp x b, ω₁ d = ω₂ d) →
      τ (θ, ω₁) = τ (θ, ω₂)) :
    unifiedMeasure {p : UnifiedSpace H R |
        thr ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4}
      ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / thr) := by
  let h := PathSample.devHost dep x
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let A : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000 : ℝ) * Real.exp (1 + (1 / 2) * p.1 (.xiHostOs h)
      + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
  have hA_nn : ∀ p, 0 ≤ A p := fun p => by dsimp only [A]; positivity
  let U : UnifiedSpace H R → ℝ := fun p => A p ^ 4 * (max 0 (p.2 (.devCbExp x b))) ^ 4
  have hpt : ∀ p, PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4
      ≤ U p := fun p => by
    have h1 : PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p)
        ≤ A p * max 0 (p.2 (.devCbExp x b)) := by
      have hst := sigmoid_mul_tanh_le_one
        (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1 (M p)))
        (PathSample.devGP (extractHyper p.1) x 0 (τ p))
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      change Real.exp (Real.log (1 / 10000) + (1 / 2) * p.1 (.xiHostOs h)
          + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1 (M p)))
          * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 (τ p))) ≤ _
      dsimp only [A]
      rw [← Real.exp_add, show (1 / 10000 : ℝ) * Real.exp (1
            + (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
          = Real.exp (Real.log (1 / 10000) + (1
            + (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))) by
        rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp only [U]; rw [← mul_pow]
    exact pow_le_pow_left₀ (PathSample.devCbJitter_nonneg ..) h1 4
  have hA4_m : Measurable fun p : UnifiedSpace H R => A p ^ 4 := by
    have hos : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    have hg := dp_measurable_hyperRegimeEval (Z := fun m θ => θ (.devRegimeParam x 0 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)) hM_m
    exact (((((hos.const_mul (1 / 2 : ℝ)).const_add (1 : ℝ)).add
      (hg.const_mul (2 / 5 : ℝ))).exp).const_mul (1 / 10000 : ℝ)).pow_const 4
  have hE4_m : Measurable fun p : UnifiedSpace H R => (max 0 (p.2 (.devCbExp x b))) ^ 4 :=
    (by fun_prop : Measurable fun z : ℝ => (max 0 z) ^ 4).comp
      ((measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd)
  have hUm : Measurable U := hA4_m.mul hE4_m
  have hSm : MeasurableSet {p : UnifiedSpace H R | thr ≤ U p} :=
    measurableSet_le measurable_const hUm
  have hsub : {p : UnifiedSpace H R |
        thr ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4}
      ⊆ {p : UnifiedSpace H R | thr ≤ U p} := fun p hp => hp.trans (hpt p)
  have hU_int : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (U p) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := by
    have hindE : IndepFun (fun p => ENNReal.ofReal (A p ^ 4))
        (fun p : UnifiedSpace H R => ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4))
        unifiedMeasure :=
      (indepFun_unified_dynCoord (.devCbExp x b) ⟨0⟩ hA4_m.ennreal_ofReal fun θ ω₁ ω₂ hne' => by
        dsimp only [A, M]; rw [hτ_noExp θ ω₁ ω₂ hne']).comp
        measurable_id (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4))
    calc ∫⁻ p, ENNReal.ofReal (U p) ∂unifiedMeasure
        = ∫⁻ p, ENNReal.ofReal (A p ^ 4) * ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4)
            ∂unifiedMeasure := by
          refine lintegral_congr fun p => ENNReal.ofReal_mul (pow_nonneg (hA_nn p) 4)
      _ = (∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂unifiedMeasure) * ENNReal.ofReal 24 := by
          rw [lintegral_mul_of_indepFun hA4_m.ennreal_ofReal hE4_m.ennreal_ofReal hindE]
          congr 1
          have hlaw := hasLaw_unified_dynCoord (H := H) (R := R) (.devCbExp x b)
          have hmap : ∫⁻ p : UnifiedSpace H R,
                ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4) ∂unifiedMeasure
              = ∫⁻ z : ℝ, ENNReal.ofReal ((max 0 z) ^ 4) ∂unitExp := by
            rw [← lintegral_map
              (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4))
              ((measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd),
              hlaw.map_eq]; rfl
          rw [hmap, unitExp_lintegral_pow 4]; norm_num
      _ = (∫⁻ p, ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * p.1 (.xiHostOs h)))
            ∂unifiedMeasure) * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) ^ 2 / 2))
            * ENNReal.ofReal 24 := by
          congr 1
          have hsep : ∀ p : UnifiedSpace H R, ENNReal.ofReal (A p ^ 4)
              = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * p.1 (.xiHostOs h)))
                * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * p.1 (.devRegimeParam x 0 (M p)))) := by
            intro p; dsimp only [A]
            rw [mul_pow, ← Real.exp_natCast_mul, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
              ← Real.exp_add]
            congr 2; congr 1; push_cast; ring
          simp_rw [hsep]
          exact lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 0 m)
            (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
            (by have : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
                  (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
                fun_prop) hM_m
            (fun m θ₁ θ₂ ω hne' => Prod.ext
              (by dsimp only; rw [hne' (.xiHostOs h) (by simp)])
              (by
                dsimp only [M]; unfold PathSample.hostRegime PathSample.hostSwRate extractHyper
                  extractHyperCoord
                dsimp only
                rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp),
                  hτ_noG m θ₁ θ₂ ω hne'])) (8 / 5)
      _ ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := by
          rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
            ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * θ (.xiHostOs h))))
            (by fun_prop)]
          have h0 : ∀ θ : HyperSpace H R,
              ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * θ (.xiHostOs h)))
              = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp 4)
                * ENNReal.ofReal (Real.exp (2 * θ (.xiHostOs h))) := fun θ => by
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
          simp_rw [h0]
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) 2,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine le_of_eq (congrArg ENNReal.ofReal ?_)
          calc (1 / 10000 : ℝ) ^ 4 * Real.exp 4
                * Real.exp (2 ^ 2 / 2) * Real.exp ((8 / 5) ^ 2 / 2) * 24
              = 24 * (1 / 10000 : ℝ) ^ 4
                * (Real.exp 4 * Real.exp (2 ^ 2 / 2) * Real.exp ((8 / 5) ^ 2 / 2)) := by ring
            _ = 24 * (1 / 10000 : ℝ) ^ 4
                * Real.exp (4 + 2 ^ 2 / 2 + (8 / 5) ^ 2 / 2) := by
                rw [← Real.exp_add, ← Real.exp_add]
            _ = fpDevCbJitterPow4Mean := by
                unfold fpDevCbJitterPow4Mean; congr 2; ring
  have hmk : ENNReal.ofReal thr * unifiedMeasure {p : UnifiedSpace H R | thr ≤ U p}
      ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := by
    calc ENNReal.ofReal thr * unifiedMeasure {p | thr ≤ U p}
        = ∫⁻ _p in {p | thr ≤ U p}, ENNReal.ofReal thr ∂unifiedMeasure := by rw [setLIntegral_const]
      _ ≤ ∫⁻ p in {p | thr ≤ U p}, ENNReal.ofReal (U p) ∂unifiedMeasure :=
          setLIntegral_mono' hSm fun p hp => ENNReal.ofReal_le_ofReal hp
      _ ≤ ∫⁻ p, ENNReal.ofReal (U p) ∂unifiedMeasure :=
          (lintegral_mono_set (Set.subset_univ _)).trans_eq (setLIntegral_univ _)
      _ ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := hU_int
  have hne0 : ENNReal.ofReal thr ≠ 0 := (ENNReal.ofReal_pos.mpr hthr).ne'
  calc unifiedMeasure {p | thr ≤ _}
      ≤ unifiedMeasure {p | thr ≤ U p} := measure_mono hsub
    _ ≤ ENNReal.ofReal fpDevCbJitterPow4Mean / ENNReal.ofReal thr :=
        (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by rwa [mul_comm])
    _ = ENNReal.ofReal (fpDevCbJitterPow4Mean / thr) := (ENNReal.ofReal_div_of_pos hthr).symm

/-- Elementary telescoping bound `∑_{d = 1}^{n} 1 / (δ + d * s)^4 ≤ 1 / (3 * s * δ^3)`. -/
private theorem sum_inv_pow4_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (n : ℕ) :
    ∑ d ∈ Finset.range n, (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4) ≤ 1 / (3 * s * δ ^ 3) := by
  have hstep : ∀ d : ℕ, 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4
      ≤ (1 / (3 * s)) * (1 / (δ + (d : ℝ) * s) ^ 3 - 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 3) := by
    intro d
    set a := δ + (d : ℝ) * s
    have ha : 0 < a := by dsimp only [a]; positivity
    have has : δ + ((d + 1 : ℕ) : ℝ) * s = a + s := by dsimp only [a]; push_cast; ring
    rw [has]
    have hpos1 : 0 < (a + s) ^ 4 := by positivity
    have hpos2 : 0 < a ^ 3 := by positivity
    have hpos3 : 0 < 3 * s := by positivity
    rw [div_sub_div _ _ hpos2.ne' (by positivity), one_mul, mul_one,
      div_mul_div_comm, one_mul, div_le_div_iff₀ hpos1 (by positivity)]
    have hL : 1 * (3 * s * (a ^ 3 * (a + s) ^ 3)) = (a + s) ^ 3 * (3 * s * a ^ 3) := by ring
    have hR : ((a + s) ^ 3 - a ^ 3) * (a + s) ^ 4
        = (a + s) ^ 3 * (3 * s * a ^ 3 + 6 * a ^ 2 * s ^ 2 + 4 * a * s ^ 3 + s ^ 4) := by ring
    rw [hL, hR]
    have hge : 3 * s * a ^ 3 ≤ 3 * s * a ^ 3 + 6 * a ^ 2 * s ^ 2 + 4 * a * s ^ 3 + s ^ 4 := by
      have : 0 ≤ 6 * a ^ 2 * s ^ 2 + 4 * a * s ^ 3 + s ^ 4 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left hge (by positivity)
  calc ∑ d ∈ Finset.range n, (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)
      ≤ ∑ d ∈ Finset.range n,
          ((1 / (3 * s)) * (1 / (δ + (d : ℝ) * s) ^ 3
            - 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 3)) :=
        Finset.sum_le_sum fun d _ => hstep d
    _ = (1 / (3 * s)) * ∑ d ∈ Finset.range n,
          (1 / (δ + (d : ℝ) * s) ^ 3 - 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 3) := by
        rw [← Finset.mul_sum]
    _ = (1 / (3 * s)) * (1 / δ ^ 3 - 1 / (δ + (n : ℝ) * s) ^ 3) := by
        congr 1
        have htel := Finset.sum_range_sub' (fun d : ℕ => 1 / (δ + (d : ℝ) * s) ^ 3) n
        simpa using htel
    _ ≤ (1 / (3 * s)) * (1 / δ ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ 1 / (δ + (n : ℝ) * s) ^ 3 := by positivity
        linarith
    _ = 1 / (3 * s * δ ^ 3) := by ring

/-- **Telescoping FIFO spill-in probability bound (`unified_fifoMax_spill_prob_le`).** -/
theorem unified_fifoMax_spill_prob_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase : UnifiedSpace H R → ℕ → Time} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b)
    (htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b)
    (b₀ : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ b' < b₀, tBase p b₀ + δ
          < tBase p b' + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
              dep x b' (tBase p b')}
      ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3))
      := by
  set s := D * Real.exp (-maxClockLogRate)
  have hs : 0 < s := mul_pos hD (Real.exp_pos _)
  have hcov : {p : UnifiedSpace H R | ∃ b' < b₀, tBase p b₀ + δ
        < tBase p b' + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
            dep x b' (tBase p b')}
      ⊆ ⋃ d ∈ Finset.range b₀, {p : UnifiedSpace H R |
          (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4
            ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
                dep x (b₀ - 1 - d) (tBase p (b₀ - 1 - d)) ^ 4} := by
    intro p ⟨b', hb', hgt⟩
    rw [Set.mem_iUnion₂]; refine ⟨b₀ - 1 - b', Finset.mem_range.mpr (by omega), ?_⟩
    have hbe : b₀ - 1 - (b₀ - 1 - b') = b' := by omega
    rw [hbe]
    have hst := htBase_step p (le_of_lt hb')
    have hdiff : ((b₀ : ℝ) - (b' : ℝ)) = ((b₀ - 1 - b' + 1 : ℕ) : ℝ) := by
      have : b' + (b₀ - 1 - b' + 1) = b₀ := by omega
      have hr : (b' : ℝ) + ((b₀ - 1 - b' + 1 : ℕ) : ℝ) = (b₀ : ℝ) := by exact_mod_cast this
      linarith
    have hge : δ + ((b₀ - 1 - b' + 1 : ℕ) : ℝ) * s
        ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b') := by
      rw [hdiff] at hst; dsimp only [s]; nlinarith
    exact pow_le_pow_left₀ (by positivity) hge 4
  have hterm : ∀ d ∈ Finset.range b₀,
      unifiedMeasure {p : UnifiedSpace H R | (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4
          ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
              dep x (b₀ - 1 - d) (tBase p (b₀ - 1 - d)) ^ 4}
        ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean * (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)) := by
    intro d _
    have hthr : 0 < (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4 := by positivity
    rw [mul_one_div]
    exact unified_devCbJitter_pow4_prob_le dep x (b₀ - 1 - d) hthr
      (htBase_m (b₀ - 1 - d)) (htBase_noG (b₀ - 1 - d)) (htBase_noExp (b₀ - 1 - d) (b₀ - 1 - d))
  have h4nn := fpDevCbJitterPow4Mean_nonneg
  calc unifiedMeasure _
      ≤ ∑ d ∈ Finset.range b₀, unifiedMeasure {p | (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4 ≤ _} :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ d ∈ Finset.range b₀,
          ENNReal.ofReal (fpDevCbJitterPow4Mean * (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (fpDevCbJitterPow4Mean
          * ∑ d ∈ Finset.range b₀, (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => mul_nonneg h4nn (by positivity)),
          ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / (3 * s * δ ^ 3)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc fpDevCbJitterPow4Mean * ∑ d ∈ Finset.range b₀, _
            ≤ fpDevCbJitterPow4Mean * (1 / (3 * s * δ ^ 3)) :=
              mul_le_mul_of_nonneg_left (sum_inv_pow4_le hδ hs b₀) h4nn
          _ = fpDevCbJitterPow4Mean / (3 * s * δ ^ 3) := by ring

/-- Single-block FIFO pre-pause tail (`prePause b > tBase b + δ`): `d = 0` + spill-in `b' < b`. -/
theorem unified_fifoMax_gt_prob_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase : UnifiedSpace H R → ℕ → Time} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b)
    (htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b)
    (b : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R |
        tBase p b + δ < Streaming.fifoMax (fun b' => tBase p b'
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) b}
      ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / δ ^ 4
          + fpDevCbJitterPow4Mean / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3)) := by
  have hcov : {p : UnifiedSpace H R |
        tBase p b + δ < Streaming.fifoMax (fun b' => tBase p b'
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) b}
      ⊆ {p | δ ^ 4 ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b
              (tBase p b) ^ 4}
        ∪ {p | ∃ b' < b, tBase p b + δ < tBase p b'
            + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
                dep x b' (tBase p b')} := by
    intro p hgt
    have hex : ∃ b' ≤ b, tBase p b + δ < tBase p b'
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b') := by
      by_contra hall; push Not at hall
      have hle : Streaming.fifoMax (fun b' => tBase p b'
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) b
          ≤ tBase p b + δ :=
        Finset.sup'_le _ _ fun b' hb' => hall b' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'))
      exact not_lt_of_ge hle hgt
    obtain ⟨b', hb', hgt'⟩ := hex
    rcases lt_or_eq_of_le hb' with hlt | rfl
    · exact Or.inr ⟨b', hlt, hgt'⟩
    · left; exact pow_le_pow_left₀ hδ.le (by linarith) 4
  have h0 : unifiedMeasure {p : UnifiedSpace H R |
        δ ^ 4 ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b
            (tBase p b) ^ 4}
      ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / δ ^ 4) :=
    unified_devCbJitter_pow4_prob_le dep x b (by positivity) (htBase_m b) (htBase_noG b)
      (htBase_noExp b b)
  have hsp := unified_fifoMax_spill_prob_le dep x hD hδ htBase_m htBase_step htBase_noG
    htBase_noExp b
  have h4nn := fpDevCbJitterPow4Mean_nonneg
  calc unifiedMeasure _
      ≤ unifiedMeasure _ + unifiedMeasure _ := (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / δ ^ 4)
        + ENNReal.ofReal (fpDevCbJitterPow4Mean / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3))
        := add_le_add h0 hsp
    _ = ENNReal.ofReal _ :=
        (ENNReal.ofReal_add (div_nonneg h4nn (by positivity))
          (div_nonneg h4nn (by positivity))).symm

private theorem backlog_nonneg_of_isBacklog {X : Time → ℝ} {t : Time}
    (hbl : IsBacklog X t (backlog X t)) : 0 ≤ backlog X t := by
  have h := hbl.1 ⟨t, le_rfl, rfl⟩; linarith

/-- Triangle bound for `backlog` under monotone `X`. -/
theorem backlog_add_le {X : Time → ℝ} (hXmono : Monotone X)
    (hbl : ∀ t, IsBacklog X t (backlog X t)) {t δ : ℝ} (hδ : 0 ≤ δ) :
    backlog X (t + δ) ≤ backlog X t + (X (t + δ) - X t) := by
  refine (hbl (t + δ)).2 ?_
  rintro y ⟨u, hu, rfl⟩
  by_cases hut : u ≤ t
  · have h1 : X t - X u - (t - u) ≤ backlog X t := (hbl t).1 ⟨u, hut, rfl⟩
    linarith
  · have hgt : t < u := lt_of_not_ge hut
    have hXu : X t ≤ X u := hXmono hgt.le
    have hbl0 : 0 ≤ backlog X t := backlog_nonneg_of_isBacklog (hbl t)
    linarith

/-- Deterministic upper bound `backlog (hostPaused h) t₀ ≤ handledAt (hostPaused h) pre₀ - t₀`
whenever `t₀ ≤ pre₀`. -/
theorem backlog_hostPaused_tBase0_le (h : H) (p : UnifiedSpace H R) {t₀ pre₀ : Time}
    (hle : t₀ ≤ pre₀) :
    backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) t₀
      ≤ handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) pre₀ - t₀ := by
  have hm := handledAt_mono (hostPaused_tame p h) (hostPaused_mono p h) hle
  unfold handledAt at hm ⊢; linarith

/-- **Universal pathwise `hostPaused` busy-block global sum (`hostPaused_busy_blocks_card_le`).** -/
theorem hostPaused_busy_blocks_card_le {X : Time → ℝ} (hXmono : Monotone X)
    (hbl : ∀ t, IsBacklog X t (backlog X t))
    {tBase : ℕ → Time} {D P_tol δ : ℝ} (hD : 0 < D) (hP : 0 < P_tol) (hδ : 0 ≤ δ)
    (htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i)
    (K : ℕ) :
    let s := min P_tol (D * Real.exp (-maxClockLogRate))
    (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase j + δ)).card : ℝ) * s
      ≤ backlog X (tBase 0) + (X (tBase K + δ + s) - X (tBase 0)) := by
  intro s
  have hs_pos : 0 < s := lt_min hP (mul_pos hD (Real.exp_pos _))
  set S := (Finset.range K).filter fun j => P_tol ≤ backlog X (tBase j + δ)
  let emb := S.orderEmbOfFin rfl
  let a : ℕ → Time := fun k => if hk : k < S.card then tBase (emb ⟨k, hk⟩ : ℕ) + δ else 0
  let c : ℕ → Time := fun k => a k + s
  have ha_mem : ∀ k (hk : k < S.card), (emb ⟨k, hk⟩ : ℕ) ∈ S := fun k hk =>
    Finset.orderEmbOfFin_mem S rfl ⟨k, hk⟩
  have hT : tBase 0 + δ ≤ tBase K + δ + s := by
    have h1 := htBase_step (Nat.zero_le K)
    rw [Nat.cast_zero, sub_zero] at h1
    have h2 : 0 ≤ Real.exp (-maxClockLogRate) * ((K : ℝ) * D) := by positivity
    linarith
  have hsum := pathwise_disjoint_busy_sum_le hXmono hbl hT (K := S.card) (a := a) (b := c)
    (fun k _ => by dsimp only [c]; linarith)
    (fun k hk => by
      dsimp only [a]; rw [dite_eq_left hk]
      have h1 := htBase_step (Nat.zero_le (emb ⟨k, hk⟩ : ℕ))
      rw [Nat.cast_zero, sub_zero] at h1
      have h2 : 0 ≤ Real.exp (-maxClockLogRate) * (((emb ⟨k, hk⟩ : ℕ) : ℝ) * D) := by positivity
      linarith)
    (fun k hk => by
      dsimp only [c, a]; rw [dite_eq_left hk]
      have hlt : (emb ⟨k, hk⟩ : ℕ) < K := Finset.mem_range.mp (Finset.mem_filter.mp (ha_mem k hk)).1
      have h1 := htBase_step (le_of_lt hlt)
      have h2 : 0 ≤ Real.exp (-maxClockLogRate) * (((K : ℝ) - ((emb ⟨k, hk⟩ : ℕ) : ℝ)) * D) := by
        have : ((emb ⟨k, hk⟩ : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlt.le
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) hD.le)
      linarith)
    (fun k hk1 => by
      have hk : k < S.card := by omega
      dsimp only [c, a]; rw [dite_eq_left hk, dite_eq_left hk1]
      have hlt : (emb ⟨k, hk⟩ : ℕ) < (emb ⟨k + 1, hk1⟩ : ℕ) := emb.strictMono (by simp)
      have h1 := htBase_step hlt.le
      have hge1 : (1 : ℝ) ≤ ((emb ⟨k + 1, hk1⟩ : ℕ) : ℝ) - ((emb ⟨k, hk⟩ : ℕ) : ℝ) := by
        have : (emb ⟨k, hk⟩ : ℕ) + 1 ≤ (emb ⟨k + 1, hk1⟩ : ℕ) := hlt
        have hr : ((emb ⟨k, hk⟩ : ℕ) : ℝ) + 1 ≤ ((emb ⟨k + 1, hk1⟩ : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      have h2 : s ≤ D * Real.exp (-maxClockLogRate) := min_le_right _ _
      nlinarith [Real.exp_pos (-maxClockLogRate)])
    (fun k hk => by
      dsimp only [c, a]; rw [dite_eq_left hk, add_sub_cancel_left]
      exact (min_le_left _ _).trans (Finset.mem_filter.mp (ha_mem k hk)).2)
  have hsum_eq : ∑ k ∈ Finset.range S.card, (c k - a k) = (S.card : ℝ) * s := by
    simp only [c, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_eq] at hsum
  linarith [backlog_add_le hXmono hbl (t := tBase 0) hδ]

/-- Helper: expectation of `#{j < K | P_tol ≤ backlog (hostPaused h) (tBase j + δ)}` using ANY
measurable upper bound `f₀` on `backlog (hostPaused h) (tBase 0)` (such as `handed 0 - tBase 0`
or `asked r 0 - tBase 0`). -/
theorem unified_hostPaused_busy_blocks_lintegral_le (h : H)
    {tBase : UnifiedSpace H R → ℕ → Time} {f₀ : UnifiedSpace H R → ℝ}
    {D P_tol δ : ℝ} (hD : 0 < D) (hP : 0 < P_tol) (hδ : 0 ≤ δ)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hf₀_m : Measurable f₀)
    (hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
      (tBase p 0) ≤ f₀ p)
    (K : ℕ) :
    let s := min P_tol (D * Real.exp (-maxClockLogRate))
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range K).filter fun j =>
            P_tol ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
              (tBase p j + δ)).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) ∂unifiedMeasure)
        + ENNReal.ofReal (fpHostPausedLoad * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ + s)
            / s) := by
  intro s
  have hs : 0 < s := lt_min hP (mul_pos hD (Real.exp_pos _))
  have hpt : ∀ p : UnifiedSpace H R,
      ((((Finset.range K).filter fun j =>
          P_tol ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
            (tBase p j + δ)).card : ℕ) : ℝ≥0∞)
      ≤ ENNReal.ofReal (min (K : ℝ) (f₀ p / s))
        + ENNReal.ofReal ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
              (tBase p K + δ + s)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s) := by
    intro p
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
    have hcard_leK : (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase p j + δ)).card : ℝ)
        ≤ (K : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hbb := hostPaused_busy_blocks_card_le (X := X) (hostPaused_mono p h)
      (fun t => isBacklog_backlog (hostPaused_tame p h) (hostPaused_mono p h) t)
      hD hP hδ (fun hik => (htBase_step p hik).1) K
    have hle_div : (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase p j + δ)).card : ℝ)
        ≤ f₀ p / s + (X (tBase p K + δ + s) - X (tBase p 0)) / s := by
      have h1 : backlog X (tBase p 0) / s ≤ f₀ p / s := div_le_div_of_nonneg_right (hf₀_ge p) hs.le
      have h2 : (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase p j + δ)).card : ℝ)
          ≤ backlog X (tBase p 0) / s + (X (tBase p K + δ + s) - X (tBase p 0)) / s := by
        rw [← add_div, le_div_iff₀ hs]; exact hbb
      linarith
    have hinc_nn : 0 ≤ (X (tBase p K + δ + s) - X (tBase p 0)) / s := by
      refine div_nonneg (sub_nonneg.mpr (hostPaused_mono p h ?_)) hs.le
      have h0 := (htBase_step p (Nat.zero_le K)).1
      rw [Nat.cast_zero, sub_zero] at h0
      have : 0 ≤ Real.exp (-maxClockLogRate) * ((K : ℝ) * D) := by positivity
      linarith
    have hbl_nn : 0 ≤ min (K : ℝ) (f₀ p / s) :=
      le_min (Nat.cast_nonneg K) (div_nonneg ((backlog_nonneg_of_isBacklog
        (isBacklog_backlog (hostPaused_tame p h) (hostPaused_mono p h) _)).trans (hf₀_ge p))
        hs.le)
    have hcomb : (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase p j + δ)).card : ℝ)
        ≤ min (K : ℝ) (f₀ p / s) + (X (tBase p K + δ + s) - X (tBase p 0)) / s := by
      rcases le_total (K : ℝ) (f₀ p / s) with hle | hle
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hle]; exact hle_div
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add hbl_nn hinc_nn]
    exact ENNReal.ofReal_le_ofReal hcomb
  have hinc := (unified_hostPaused_clockDev_inc_and_jump_le h
    (t₀ := fun p => tBase p 0) (t₁ := fun p => tBase p K + δ + s)
    (L := Real.exp maxClockLogRate * ((K : ℝ) * D) + δ + s) (by positivity)
    (fun p => by
      have h0 := (htBase_step p (Nat.zero_le K)).1
      rw [Nat.cast_zero, sub_zero] at h0
      have : 0 ≤ Real.exp (-maxClockLogRate) * ((K : ℝ) * D) := by positivity
      linarith)
    (fun p => by
      have h0 := (htBase_step p (Nat.zero_le K)).2
      simp only [Nat.cast_zero, sub_zero] at h0; linarith)
    (htBase_m 0) (htBase_cd 0)).1
  have hdiv_int : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p K + δ + s)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpHostPausedLoad * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ + s)
          / s) := by
    have hrew : ∀ p : UnifiedSpace H R, ENNReal.ofReal
          ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p K + δ + s)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s)
        = ENNReal.ofReal s⁻¹ * ENNReal.ofReal
            (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p K + δ + s)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) :=
      fun p => by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal s⁻¹ * _
        ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (fpHostPausedLoad
            * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ + s)) :=
          mul_le_mul_of_nonneg_left hinc zero_le
      _ = ENNReal.ofReal _ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), inv_mul_eq_div]
  have hmf : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min (hf₀_m.div_const s))
  calc ∫⁻ p, _ ∂unifiedMeasure
      ≤ ∫⁻ p, (ENNReal.ofReal (min (K : ℝ) (f₀ p / s))
          + ENNReal.ofReal ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
                (tBase p K + δ + s)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s))
          ∂unifiedMeasure := lintegral_mono hpt
    _ = (∫⁻ p, ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) ∂unifiedMeasure)
        + ∫⁻ p, ENNReal.ofReal ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
                (tBase p K + δ + s)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s)
            ∂unifiedMeasure := lintegral_add_left hmf _
    _ ≤ _ := add_le_add le_rfl hdiv_int

/-- **Exact full-prior capture-overflow (`kept = false`) block-count bound
(`unified_source_unkept_count_lintegral_le`).** -/
theorem unified_source_unkept_count_lintegral_le [DecidableEq H] (dep : Deployment H R) (N_b : ℕ) :
    let B_c := dep.devBlockSize none
    let D_c := (B_c : ℝ) / dep.rate
    let L_buf := Real.exp (-maxClockLogRate)
      * (((dep.captureBuffer - 1 : ℕ) : ℝ) * D_c + 1 / dep.rate)
    let P_buf := min (D_c * Real.exp maxClockLogRate) (L_buf / 2)
    let δ_buf := L_buf - P_buf
    let s_buf := min P_buf (D_c * Real.exp (-maxClockLogRate))
    let f₀ : UnifiedSpace H R → ℝ := fun p =>
      (unifiedWorld dep p).source.handed 0
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B_c - 1)
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b => (unifiedWorld dep p).source.kept b = false).card : ℕ)
          : ℝ≥0∞) ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_buf)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * (fpDevCbJitterPow4Mean / δ_buf ^ 4
            + fpDevCbJitterPow4Mean / (3 * (D_c * Real.exp (-maxClockLogRate)) * δ_buf ^ 3))
          + fpHostPausedLoad * (Real.exp maxClockLogRate * ((N_b : ℝ) * D_c) + δ_buf + s_buf)
            / s_buf) := by
  intro B_c D_c L_buf P_buf δ_buf s_buf f₀
  have hBc : 0 < B_c := dep.devBlockSize_pos none
  have hDc : 0 < D_c := div_pos (Nat.cast_pos.mpr hBc) dep.rate_pos
  have hLbuf : 0 < L_buf :=
    mul_pos (Real.exp_pos _)
      (by have : 0 < 1 / dep.rate := div_pos one_pos dep.rate_pos; positivity)
  have hPbuf : 0 < P_buf := lt_min (mul_pos hDc (Real.exp_pos _)) (half_pos hLbuf)
  have hδbuf : 0 < δ_buf := by
    have : P_buf ≤ L_buf / 2 := min_le_right _ _
    dsimp only [δ_buf]; linarith
  have hsbuf : 0 < s_buf := lt_min hPbuf (mul_pos hDc (Real.exp_pos _))
  set tBase : UnifiedSpace H R → ℕ → Time :=
    fun p b => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b + 1) * B_c - 1)
  have htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D_c) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D_c) := by
    intro p i k hik
    have hle_n : (i + 1) * B_c - 1 ≤ (k + 1) * B_c - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right B_c (Nat.add_le_add_right hik 1)) 1
    have hle : (((i + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate
        ≤ (((k + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle_n) dep.rate_pos.le
    have h1i : 1 ≤ (i + 1) * B_c := Nat.mul_pos (Nat.succ_pos i) hBc
    have h1k : 1 ≤ (k + 1) * B_c := Nat.mul_pos (Nat.succ_pos k) hBc
    have hdiff : (((k + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate
        - (((i + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate = ((k : ℝ) - (i : ℝ)) * D_c := by
      rw [Nat.cast_sub h1k, Nat.cast_sub h1i]; dsimp only [D_c]; push_cast; ring
    have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep none 0 hle
    rwa [hdiff] at hsb
  let Cb : ℕ → Set (UnifiedSpace H R) := fun b =>
    {q : UnifiedSpace H R | tBase q b + δ_buf < PathSample.capturePrePause
      (extractHyper q.1) (extractDyn q.2) dep b}
  let Cbm : ℕ → Set (UnifiedSpace H R) := fun b => toMeasurable unifiedMeasure (Cb b)
  have hpt : ∀ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter fun b => (unifiedWorld dep p).source.kept b = false).card : ℕ)
        : ℝ≥0∞)
      ≤ (∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p)
        + ((((Finset.range N_b).filter fun b =>
            P_buf ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
              (tBase p b + δ_buf)).card : ℕ) : ℝ≥0∞) := by
    intro p
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender
    set S_cb := (Finset.range N_b).filter fun b => p ∈ Cb b
    set S_hp := (Finset.range N_b).filter fun b => P_buf ≤ backlog X (tBase p b + δ_buf)
    have hsub : ((Finset.range N_b).filter fun b => (unifiedWorld dep p).source.kept b = false)
        ⊆ S_cb ∪ S_hp := by
      intro b hb
      obtain ⟨hbr, hkf⟩ := Finset.mem_filter.mp hb
      have hge : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
            ((b + dep.captureBuffer) * B_c)
          ≤ handledAt X (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b) := by
        have hnk : ¬ (handledAt X (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2)
            dep b) < PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              ((b + dep.captureBuffer) * B_c)) := by
          change decide _ = false at hkf
          rw [decide_eq_false_iff_not] at hkf; exact hkf
        exact not_lt.mp hnk
      rw [Finset.mem_union]
      by_cases hcb : p ∈ Cb b
      · exact Or.inl (Finset.mem_filter.mpr ⟨hbr, hcb⟩)
      · right; refine Finset.mem_filter.mpr ⟨hbr, ?_⟩
        have hcb_le : PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b
            ≤ tBase p b + δ_buf := not_lt.mp hcb
        have h1 : handledAt X (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b)
            ≤ tBase p b + δ_buf + backlog X (tBase p b + δ_buf) :=
          handledAt_mono (hostPaused_tame p dep.sender) (hostPaused_mono p dep.sender) hcb_le
        have hcb_pos : 1 ≤ dep.captureBuffer := dep.captureBuffer_pos
        have hle_n : (b + 1) * B_c - 1 ≤ (b + dep.captureBuffer) * B_c := by
          have h1b : (b + 1) * B_c ≤ (b + dep.captureBuffer) * B_c :=
            Nat.mul_le_mul_right B_c (by omega)
          omega
        have hle_r : (((b + 1) * B_c - 1 : ℕ) : ℝ) ≤ (((b + dep.captureBuffer) * B_c : ℕ) : ℝ) := by
          exact_mod_cast hle_n
        have hsb := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2)
          (extractRegular p.1 p.2) dep none 0
          (div_le_div_of_nonneg_right hle_r dep.rate_pos.le)).1
        have h1b : 1 ≤ (b + 1) * B_c := Nat.mul_pos (Nat.succ_pos b) hBc
        have hdiff : (((b + dep.captureBuffer) * B_c : ℕ) : ℝ) / dep.rate
            - (((b + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate
            = ((dep.captureBuffer - 1 : ℕ) : ℝ) * D_c + 1 / dep.rate := by
          rw [Nat.cast_sub h1b, Nat.cast_sub hcb_pos]; dsimp only [D_c]; push_cast; ring
        rw [hdiff] at hsb
        have hcap_le : tBase p b + L_buf
            ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((b + dep.captureBuffer) * B_c) := by
          dsimp only [tBase, L_buf, B_c] at hsb ⊢; unfold PathSample.captureAt; linarith
        dsimp only [δ_buf] at h1; linarith
    have hcard : ((Finset.range N_b).filter fun b =>
          (unifiedWorld dep p).source.kept b = false).card
        ≤ S_cb.card + S_hp.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcb_le : (S_cb.card : ℝ≥0∞) ≤ ∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p := by
      dsimp only [S_cb]; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hcond : p ∈ Cb b
      · rw [ite_eq_left hcond,
          Set.indicator_of_mem (subset_toMeasurable unifiedMeasure (Cb b) hcond)]
        simp
      · rw [ite_eq_right hcond]; simp
    calc (((Finset.range N_b).filter _).card : ℝ≥0∞)
        ≤ ((S_cb.card + S_hp.card : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard
      _ = (S_cb.card : ℝ≥0∞) + (S_hp.card : ℝ≥0∞) := by push_cast; rfl
      _ ≤ _ := add_le_add hcb_le le_rfl
  have hcb_sum : ∫⁻ p : UnifiedSpace H R, (∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((N_b : ℝ) * (fpDevCbJitterPow4Mean / δ_buf ^ 4
          + fpDevCbJitterPow4Mean / (3 * (D_c * Real.exp (-maxClockLogRate)) * δ_buf ^ 3))) := by
    rw [lintegral_finsetSum (Finset.range N_b) (f := fun b => Set.indicator (Cbm b) 1) fun b _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (Cb b))]
    calc ∑ b ∈ Finset.range N_b, ∫⁻ p, Set.indicator (Cbm b) 1 p ∂unifiedMeasure
        = ∑ b ∈ Finset.range N_b, unifiedMeasure (Cb b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [lintegral_indicator_one (measurableSet_toMeasurable unifiedMeasure (Cb b)),
            measure_toMeasurable]
      _ ≤ ∑ b ∈ Finset.range N_b, ENNReal.ofReal (fpDevCbJitterPow4Mean / δ_buf ^ 4
            + fpDevCbJitterPow4Mean / (3 * (D_c * Real.exp (-maxClockLogRate)) * δ_buf ^ 3)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact unified_fifoMax_gt_prob_le dep none hDc hδbuf
            (fun b' => measurable_captureAt dep ((b' + 1) * B_c - 1))
            (fun p {_ _} hik => (htBase_step p hik).1)
            (fun b' m θ₁ θ₂ ω hne' => captureAt_clockDev_only dep ((b' + 1) * B_c - 1)
              (fun c hc => hne' c (by cases c <;> simp [isClockDevHyperCoord] at hc ⊢))
              (fun _ _ => rfl))
            (fun b' b'' θ ω₁ ω₂ hne' => captureAt_clockDev_only dep ((b' + 1) * B_c - 1)
              (fun _ _ => rfl)
              (fun d hd => hne' d (by cases d <;> simp [isClockDevDynCoord] at hd ⊢))) b
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N_b)]
  have hf₀_m : Measurable f₀ :=
    ((unifiedWorld_measurableWorld dep).handed 0).sub (measurable_captureAt dep (B_c - 1))
  have hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
      (tBase p 0) ≤ f₀ p := fun p => by
    have h0 : tBase p 0
        = PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B_c - 1) := by
      simp [tBase]
    rw [h0]
    exact backlog_hostPaused_tBase0_le dep.sender p (by
      change PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B_c - 1)
        ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((0 + 1) * B_c - 1)
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none 0
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((0 + 1) * B_c - 1))
      simp only [zero_add, one_mul]
      exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..))
  have hhp := unified_hostPaused_busy_blocks_lintegral_le dep.sender hDc hPbuf hδbuf.le
    (fun b => measurable_captureAt dep ((b + 1) * B_c - 1))
    (fun b _ _ hH hD => captureAt_clockDev_only dep ((b + 1) * B_c - 1) hH hD)
    htBase_step hf₀_m hf₀_ge N_b
  have hm_cb : Measurable fun p : UnifiedSpace H R =>
      ∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    Finset.measurable_sum _ fun b _ =>
      measurable_const.indicator (measurableSet_toMeasurable unifiedMeasure (Cb b))
  calc ∫⁻ p, _ ∂unifiedMeasure
      ≤ ∫⁻ p, ((∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p)
          + ((((Finset.range N_b).filter _).card : ℕ) : ℝ≥0∞)) ∂unifiedMeasure :=
        lintegral_mono hpt
    _ = (∫⁻ p, (∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p) ∂unifiedMeasure)
        + ∫⁻ p, ((((Finset.range N_b).filter _).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure :=
        lintegral_add_left hm_cb _
    _ ≤ ENNReal.ofReal ((N_b : ℝ) * (fpDevCbJitterPow4Mean / δ_buf ^ 4
          + fpDevCbJitterPow4Mean / (3 * (D_c * Real.exp (-maxClockLogRate)) * δ_buf ^ 3)))
        + ((∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_buf)) ∂unifiedMeasure)
          + ENNReal.ofReal (fpHostPausedLoad
              * (Real.exp maxClockLogRate * ((N_b : ℝ) * D_c) + δ_buf + s_buf) / s_buf)) :=
        add_le_add hcb_sum hhp
    _ = _ := by
        have h1 := fpDevCbJitterPow4Mean_nonneg; have h2 := fpHostPausedLoad_nonneg
        rw [add_left_comm, ← ENNReal.ofReal_add (by positivity) (by positivity)]

end CoordSplitAndHostPaused

section RegimeSwitchCounts

private theorem sumLaw_dirac_one (n : ℕ) :
    sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
      show sumLaw (Measure.dirac (1 : ℝ)) n ∗ Measure.dirac (1 : ℝ) = _
      rw [ih, Measure.dirac_conv_dirac]; push_cast; rfl

/-- `pauseLaw c (Measure.dirac 1)` is a.e. supported on `ℕ` and has exact expectation `c`. -/
theorem pauseLaw_dirac_one_ae_nat (c : ℝ≥0) :
    ∀ᵐ x ∂pauseLaw c (Measure.dirac (1 : ℝ)), ∃ n : ℕ, x = (n : ℝ) := by
  unfold pauseLaw
  have hmeas : MeasurableSet {x : ℝ | ¬ ∃ n : ℕ, x = (n : ℝ)} := by
    have heq : {x : ℝ | ∃ n : ℕ, x = (n : ℝ)} = ⋃ n : ℕ, {(n : ℝ)} := by ext x; simp [eq_comm]
    have h1 : MeasurableSet {x : ℝ | ∃ n : ℕ, x = (n : ℝ)} := by
      rw [heq]; exact MeasurableSet.iUnion fun n => measurableSet_singleton (n : ℝ)
    exact h1.compl
  rw [ae_iff, Measure.sum_apply _ hmeas]
  refine tsum_eq_zero_iff.mpr fun n => ?_
  rw [smul_apply, smul_eq_mul, sumLaw_dirac_one n, Measure.dirac_apply' _ hmeas]
  have hnot : (n : ℝ) ∉ {x : ℝ | ¬ ∃ m : ℕ, x = (m : ℝ)} := fun h => h ⟨n, rfl⟩
  rw [Set.indicator_of_notMem hnot, mul_zero]

theorem pauseLaw_dirac_one_lintegral_id (c : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal x ∂pauseLaw c (Measure.dirac (1 : ℝ)) = ENNReal.ofReal (c : ℝ) := by
  unfold pauseLaw
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal x
        ∂(poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n)
      = (n : ℝ≥0∞) * poissonMeasure c {n} := fun n => by
    rw [lintegral_smul_measure, sumLaw_dirac_one n, lintegral_dirac' _ ENNReal.measurable_ofReal,
      smul_eq_mul, ENNReal.ofReal_natCast, mul_comm]
  simp_rw [hterm]
  rw [← lintegral_countable', lintegral_natCast_poisson c]

/-- Exact expected integer regime-index increment under `cellsLaw 1 (Measure.dirac 1)`. -/
theorem cellsLaw_dirac_one_regimeIdx_sub_lintegral {lam s t : ℝ} (hlam : 0 ≤ lam) (hst : s ≤ t) :
    ∫⁻ c : Cells, (((regimeIdx (pausedPath c) lam t - regimeIdx (pausedPath c) lam s).toNat : ℕ)
        : ℝ≥0∞) ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      = ENNReal.ofReal (lam * (t - s)) := by
  have hle : lam * s ≤ lam * t := mul_le_mul_of_nonneg_left hst hlam
  have hdir0 : Measure.dirac (1 : ℝ) (Set.Iic (0 : ℝ)) = 0 := by simp
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hdir0 hle
  have hm_sub : Measurable fun c : Cells => pausedPath c (lam * t) - pausedPath c (lam * s) :=
    (measurable_pausedPath _).sub (measurable_pausedPath _)
  have hae_nat : ∀ᵐ c ∂cellsLaw 1 (Measure.dirac (1 : ℝ)),
      ∃ n : ℕ, pausedPath c (lam * t) - pausedPath c (lam * s) = (n : ℝ) := by
    have h := pauseLaw_dirac_one_ae_nat (Real.toNNReal (((1 : ℝ≥0) : ℝ) * (lam * t - lam * s)))
    rw [← hlaw.map_eq] at h
    exact ae_of_ae_map hm_sub.aemeasurable h
  have hcongr : (fun c : Cells =>
        (((regimeIdx (pausedPath c) lam t - regimeIdx (pausedPath c) lam s).toNat : ℕ) : ℝ≥0∞))
      =ᵐ[cellsLaw 1 (Measure.dirac (1 : ℝ))]
      fun c => ENNReal.ofReal (pausedPath c (lam * t) - pausedPath c (lam * s)) := by
    filter_upwards [hae_nat] with c ⟨n, hn⟩
    have heq : pausedPath c (lam * t) = pausedPath c (lam * s) + (n : ℤ) := by
      push_cast; linarith
    unfold regimeIdx
    rw [hn, ENNReal.ofReal_natCast, heq, Int.floor_add_intCast, add_sub_cancel_left,
      Int.toNat_natCast]
  rw [lintegral_congr_ae hcongr, ← lintegral_map ENNReal.measurable_ofReal hm_sub, hlaw.map_eq,
    pauseLaw_dirac_one_lintegral_id]
  simp only [NNReal.coe_one, one_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hle)]
  congr 1; ring

set_option linter.concreteInstances false in
/-- Expected number of switches in a fixed interval, integrated over
the Poisson process and its random rate. -/
theorem unified_targetSw_count_lintegral_le [population : WorldPrior ℝ] {s t : Time} (hst : s ≤ t) :
    ∫⁻ p : UnifiedSpace H R,
        (((PathSample.targetRegime (extractHyper p.1) t
          - PathSample.targetRegime (extractHyper p.1) s).toNat : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      = ENNReal.ofReal (fpTargetSwRateMean * (t - s)) := by
  have hm_f : Measurable fun θ : HyperSpace H R =>
      (((PathSample.targetRegime (extractHyper θ) t
        - PathSample.targetRegime (extractHyper θ) s).toNat : ℕ) : ℝ≥0∞) := by
    have htr : ∀ u, Measurable fun θ : HyperSpace H R => PathSample.targetRegime (extractHyper θ) u
        := fun u => by
      unfold PathSample.targetRegime regimeIdx PathSample.targetSwRate PathSample.logNorm
        extractHyper extractHyperCoord
      dsimp only
      have hc : Measurable fun θ : HyperSpace H R => (θ .swTargetCells : Cells) :=
        measurable_pi_apply (HyperCoord.swTargetCells : HyperCoord H R)
      have hr : Measurable fun θ : HyperSpace H R => (θ .swTargetRateG : ℝ) :=
        measurable_pi_apply (HyperCoord.swTargetRateG : HyperCoord H R)
      exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (hc.prodMk ((Real.continuous_exp.measurable.comp
          (measurable_const.add (measurable_const.mul hr))).mul_const u)))
    exact (measurable_from_top (f := fun z : ℤ => (z.toNat : ℝ≥0∞))).comp ((htr t).sub (htr s))
  rw [lintegral_unified_fst hm_f]
  have hind : IndepFun (fun θ : HyperSpace H R => PathSample.targetSwRate (extractHyper θ))
      (fun θ : HyperSpace H R => θ .swTargetCells) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.swTargetRateG}) (T := {.swTargetCells}) (by simp)
      (f' := fun u => PathSample.logNorm (Real.log population.targetSwitchRate.median)
        population.targetSwitchRate.logSd (u ⟨.swTargetRateG, rfl⟩))
      (g' := fun v => v ⟨.swTargetCells, rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (by unfold PathSample.logNorm; fun_prop) (measurable_pi_apply _)
  have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.targetSwRate (extractHyper θ) := by
    unfold PathSample.targetSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    fun_prop
  have hsw_m : Measurable fun θ : HyperSpace H R => θ .swTargetCells := measurable_pi_apply _
  have hprod :=
    (indepFun_iff_map_prod_eq_prod_map_map hlam_m.aemeasurable hsw_m.aemeasurable).mp hind
  have hlaw_sw : Measure.map (fun θ : HyperSpace H R => θ .swTargetCells) hyperMeasure
      = cellsLaw 1 (Measure.dirac (1 : ℝ)) := (hasLaw_hyperCoord_fp .swTargetCells).map_eq
  let g : ℝ × Cells → ℝ≥0∞ := fun q =>
    (((regimeIdx (pausedPath q.2) q.1 t - regimeIdx (pausedPath q.2) q.1 s).toNat : ℕ) : ℝ≥0∞)
  have hg_m : Measurable g := by
    have hr : ∀ u, Measurable fun q : ℝ × Cells => regimeIdx (pausedPath q.2) q.1 u := fun u => by
      unfold regimeIdx
      exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (measurable_snd.prodMk (measurable_fst.mul_const u)))
    exact (measurable_from_top (f := fun z : ℤ => (z.toNat : ℝ≥0∞))).comp ((hr t).sub (hr s))
  change ∫⁻ θ : HyperSpace H R, g (PathSample.targetSwRate (extractHyper θ), θ .swTargetCells)
      ∂hyperMeasure = _
  rw [← lintegral_map hg_m (hlam_m.prodMk hsw_m), hprod, hlaw_sw,
    lintegral_prod g hg_m.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' hg_m) hlam_m]
  have hinner : ∀ θ : HyperSpace H R,
      ∫⁻ c : Cells, g (PathSample.targetSwRate (extractHyper θ), c)
          ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      = ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ))
        * ENNReal.ofReal (t - s) := fun θ => by
    dsimp only [g]
    have hpos : 0 ≤ PathSample.targetSwRate (extractHyper θ) := PathSample.logNorm_pos _ _ _ |>.le
    rw [cellsLaw_dirac_one_regimeIdx_sub_lintegral hpos hst, ENNReal.ofReal_mul hpos]
  simp_rw [hinner]
  rw [lintegral_mul_const _ hlam_m.ennreal_ofReal,
    unified_targetSwRate_lintegral_eq,
    ← ENNReal.ofReal_mul (by unfold fpTargetSwRateMean; positivity)]

end RegimeSwitchCounts

end Unisono.Solutions.Adaptive.Unified
