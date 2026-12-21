-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedIntensity
public import Unisono.Solutions.Adaptive.UnifiedRegimeIntegrals
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes (Cells cellsLaw pauseLaw pausedPath pausedPath_zero pausedPath_monotone measurable_pausedPath hasLaw_pausedPath_sub Tame backlog isBacklog_backlog)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

section ElementaryAndMGF

/-- Standard `hyperCoord` law. -/
theorem hasLaw_hyperCoord_fp (c : HyperCoord H R) :
    HasLaw (fun θ : HyperSpace H R => θ c) (hyperCoordLaw c) hyperMeasure :=
  ⟨(measurable_pi_apply c).aemeasurable, Measure.infinitePi_map_eval hyperCoordLaw c⟩

/-- Standard `dynCoord` law. -/
theorem hasLaw_dynCoord_fp (c : DynCoord H R) :
    HasLaw (fun ω : DynSpace H R => ω c) (dynCoordLaw c) dynMeasure :=
  ⟨(measurable_pi_apply c).aemeasurable, Measure.infinitePi_map_eval dynCoordLaw c⟩

/-- Independence of all `HyperCoord` coordinates under `hyperMeasure`. -/
theorem iIndepFun_hyperCoords_fp :
    iIndepFun (fun (c : HyperCoord H R) (θ : HyperSpace H R) => θ c) hyperMeasure :=
  iIndepFun_infinitePi (P := hyperCoordLaw (H := H) (R := R))
    (X := fun _ x => x) (fun _ => measurable_id)

/-- Independence of all `DynCoord` coordinates under `dynMeasure`. -/
theorem iIndepFun_dynCoords_fp :
    iIndepFun (fun (c : DynCoord H R) (ω : DynSpace H R) => ω c) dynMeasure :=
  iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R))
    (X := fun _ x => x) (fun _ => measurable_id)

/-- `IndepFun` between two measurable maps on `HyperSpace H R` factoring through disjoint sets of
coordinates. -/
theorem indepFun_hyper_of_disjoint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S T : Set (HyperCoord H R)} (hdisj : Disjoint S T)
    {f : HyperSpace H R → α} {g : HyperSpace H R → β}
    {f' : ((c : S) → c.1.Val) → α} {g' : ((c : T) → c.1.Val) → β}
    (hf_eq : ∀ θ, f θ = f' fun c => θ c.1) (hg_eq : ∀ θ, g θ = g' fun c => θ c.1)
    (hf' : Measurable f') (hg' : Measurable g') :
    IndepFun f g (hyperMeasure (H := H) (R := R)) := by
  have hind := (iIndepFun_hyperCoords_fp (H := H) (R := R)).indepFun_set S T hdisj
    (fun c => measurable_pi_apply c)
  have hcomp := hind.comp hf' hg'
  have hfe : f' ∘ (fun θ (c : S) => θ c.1) = f := funext fun θ => (hf_eq θ).symm
  have hge : g' ∘ (fun θ (c : T) => θ c.1) = g := funext fun θ => (hg_eq θ).symm
  rwa [hfe, hge] at hcomp

/-- Product of `lintegral`s for two independent measurable `ℝ≥0∞`-valued random variables. -/
theorem lintegral_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g P) :
    ∫⁻ ω, f ω * g ω ∂P = (∫⁻ ω, f ω ∂P) * (∫⁻ ω, g ω ∂P) := by
  have hmap : P.map (fun ω => (f ω, g ω)) = (P.map f).prod (P.map g) :=
    hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have h1 : ∫⁻ ω, f ω * g ω ∂P = ∫⁻ q : ℝ≥0∞ × ℝ≥0∞, q.1 * q.2 ∂(P.map (fun ω => (f ω, g ω))) :=
    (lintegral_map (measurable_fst.mul measurable_snd) (hf.prodMk hg)).symm
  rw [h1, hmap, lintegral_prod (fun q : ℝ≥0∞ × ℝ≥0∞ => q.1 * q.2)
    (measurable_fst.mul measurable_snd).aemeasurable]
  dsimp only
  simp_rw [show ∀ x : ℝ≥0∞, ∫⁻ y, x * y ∂(P.map g) = x * ∫⁻ y, y ∂(P.map g) from
    fun x => lintegral_const_mul x measurable_id]
  rw [lintegral_mul_const (∫⁻ y, y ∂Measure.map g P) (f := fun x : ℝ≥0∞ => x) measurable_id,
    lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hf,
    lintegral_map (f := fun y : ℝ≥0∞ => y) measurable_id hg]

/-- Exact Gaussian MGF for any `N(0, 1)` random variable `Z : Ω → ℝ`. -/
theorem lintegral_exp_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (a : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Z ω)) ∂P = ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a * x))) := by fun_prop
  rw [← lintegral_map' hm.aemeasurable hZ.aemeasurable, hZ.map_eq]
  simpa using lintegral_const_mul_exp_gaussianReal (c := 1) (σ := a) zero_le_one

theorem sq_add_le_weighted_two {x y w : ℝ} (hw : 0 < w) :
    (x + y) ^ 2 ≤ (1 + w) * x ^ 2 + (1 + 1 / w) * y ^ 2 := by
  have h1 : 0 ≤ (Real.sqrt w * x - y / Real.sqrt w) ^ 2 := sq_nonneg _
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have h2 : (Real.sqrt w * x - y / Real.sqrt w) ^ 2
      = w * x ^ 2 - 2 * x * y + (1 / w) * y ^ 2 := by
    have hmul : Real.sqrt w * x * (y / Real.sqrt w) = x * y := by
      field_simp [hsw.ne']
    have hdiv : (y / Real.sqrt w) ^ 2 = (1 / w) * y ^ 2 := by
      rw [div_pow, hsq]; ring
    calc (Real.sqrt w * x - y / Real.sqrt w) ^ 2
        = (Real.sqrt w) ^ 2 * x ^ 2 - 2 * (Real.sqrt w * x * (y / Real.sqrt w))
            + (y / Real.sqrt w) ^ 2 := by ring
      _ = w * x ^ 2 - 2 * (x * y) + (1 / w) * y ^ 2 := by rw [hsq, hmul, hdiv]
      _ = w * x ^ 2 - 2 * x * y + (1 / w) * y ^ 2 := by ring
  linarith

theorem ofReal_le_of_forall_pos {X : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → X ≤ ENNReal.ofReal (C + ε)) : X ≤ ENNReal.ofReal C := by
  by_contra hlt
  push Not at hlt
  cases X with
  | top =>
      have h1 := h 1 zero_lt_one
      exact (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top).ne rfl
  | coe r =>
      have hC_lt : C < (r : ℝ) := by
        by_contra hle; push Not at hle
        exact hlt.not_ge (ENNReal.ofReal_coe_nnreal.symm ▸ ENNReal.ofReal_le_ofReal hle)
      set ε : ℝ := ((r : ℝ) - C) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hbd := h ε hε
      have hle' : (r : ℝ) ≤ C + ε := by
        rw [← ENNReal.ofReal_coe_nnreal] at hbd
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hbd
      dsimp only [ε] at hle'; linarith

/-- **Parameter-free Minkowski `L²` inequality on `ENNReal` `lintegral`:**
if `∫⁻ ofReal (f^2) ≤ ofReal A` and `∫⁻ ofReal (g^2) ≤ ofReal B` (`A, B ≥ 0`), then
`∫⁻ ofReal ((f + g)^2) ≤ ofReal ((√A + √B)^2)`. -/
theorem lintegral_sq_add_le_sqrt_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_m : Measurable f) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂μ ≤ ENNReal.ofReal A)
    (hg : ∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ 2) ∂μ
      ≤ ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2) := by
  have hweight : ∀ w : ℝ, 0 < w →
      ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ 2) ∂μ
        ≤ ENNReal.ofReal ((1 + w) * A + (1 + 1 / w) * B) := fun w hw => by
    have hpt : ∀ ω, ENNReal.ofReal ((f ω + g ω) ^ 2)
        ≤ ENNReal.ofReal (1 + w) * ENNReal.ofReal ((f ω) ^ 2)
          + ENNReal.ofReal (1 + 1 / w) * ENNReal.ofReal ((g ω) ^ 2) := fun ω => by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (sq_add_le_weighted_two hw)
    have hmf2 : Measurable fun ω => ENNReal.ofReal (1 + w) * ENNReal.ofReal ((f ω) ^ 2) :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp (hf_m.pow_const 2))
    calc ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ 2) ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal (1 + w) * ENNReal.ofReal ((f ω) ^ 2)
            + ENNReal.ofReal (1 + 1 / w) * ENNReal.ofReal ((g ω) ^ 2)) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (1 + w) * (∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂μ)
            + ENNReal.ofReal (1 + 1 / w) * (∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2) ∂μ) := by
            rw [lintegral_add_left hmf2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (1 + w) * ENNReal.ofReal A
            + ENNReal.ofReal (1 + 1 / w) * ENNReal.ofReal B :=
            add_le_add (mul_le_mul_of_nonneg_left hf zero_le) (mul_le_mul_of_nonneg_left hg zero_le)
      _ = ENNReal.ofReal ((1 + w) * A + (1 + 1 / w) * B) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
  by_cases hA0 : A = 0
  · subst hA0; simp only [Real.sqrt_zero, zero_add, Real.sq_sqrt hB]
    refine ofReal_le_of_forall_pos hB fun ε hε => ?_
    by_cases hB0 : B = 0
    · subst hB0
      have h1 := hweight 1 zero_lt_one
      simpa using h1.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hw : 0 < B / ε := div_pos hB_pos hε
      refine (hweight (B / ε) hw).trans (ENNReal.ofReal_le_ofReal ?_)
      have heq : (1 + B / ε) * 0 + (1 + 1 / (B / ε)) * B = B + ε := by
        field_simp [hB_pos.ne', hε.ne']; ring
      linarith
  · by_cases hB0 : B = 0
    · subst hB0; simp only [Real.sqrt_zero, add_zero, Real.sq_sqrt hA]
      have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      refine ofReal_le_of_forall_pos hA fun ε hε => ?_
      have hw : 0 < ε / A := div_pos hε hA_pos
      refine (hweight (ε / A) hw).trans (ENNReal.ofReal_le_ofReal ?_)
      have heq : (1 + ε / A) * A + (1 + 1 / (ε / A)) * 0 = A + ε := by
        field_simp [hA_pos.ne']; ring
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      set w : ℝ := Real.sqrt B / Real.sqrt A
      have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
      have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
      have hw : 0 < w := div_pos hsqB hsqA
      refine (hweight w hw).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : w * A = Real.sqrt A * Real.sqrt B := by
        dsimp only [w]
        calc (Real.sqrt B / Real.sqrt A) * A
            = (Real.sqrt B / Real.sqrt A) * (Real.sqrt A * Real.sqrt A) := by
                rw [Real.mul_self_sqrt hA]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqA.ne']
      have h2 : (1 / w) * B = Real.sqrt A * Real.sqrt B := by
        dsimp only [w]
        calc (1 / (Real.sqrt B / Real.sqrt A)) * B
            = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B * Real.sqrt B) := by
                rw [one_div_div, Real.mul_self_sqrt hB]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqB.ne']
      have h3 : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
        calc (Real.sqrt A + Real.sqrt B) ^ 2
            = Real.sqrt A ^ 2 + 2 * (Real.sqrt A * Real.sqrt B) + Real.sqrt B ^ 2 := by ring
          _ = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
      linarith

section PopulationScores

set_option linter.concreteInstances false
variable [p : WorldPrior ℝ]

/-- The public loadings need not yield unit variance. -/
def scoreVariance : ℝ := p.sharedNetwork ^ 2 + p.privateNetwork ^ 2

theorem lintegral_exp_network (h : H) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) h))
        ∂hyperMeasure
      = ENNReal.ofReal (Real.exp (a ^ 2 * scoreVariance / 2)) := by
  have hrew : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) h))
        = ENNReal.ofReal (Real.exp ((p.sharedNetwork * a) * θ .xiGlobalNet))
          * ENNReal.ofReal (Real.exp ((p.privateNetwork * a) * θ (.xiHostNet h))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; unfold PathSample.xiNet extractHyper extractHyperCoord; simp only [id_eq]; ring
  simp_rw [hrew]
  have hind : IndepFun
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((p.sharedNetwork * a) * θ .xiGlobalNet)))
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((p.privateNetwork * a) * θ (.xiHostNet h))))
      hyperMeasure :=
    indepFun_hyper_of_disjoint
      (S := {.xiGlobalNet}) (T := {.xiHostNet h})
      (by simp)
      (f' := fun u => ENNReal.ofReal (Real.exp ((p.sharedNetwork * a) * u ⟨.xiGlobalNet, rfl⟩)))
      (g' := fun v => ENNReal.ofReal (Real.exp ((p.privateNetwork * a) * v ⟨.xiHostNet h, rfl⟩)))
      (fun _ => rfl) (fun _ => rfl)
      (by fun_prop) (by fun_prop)
  rw [lintegral_mul_of_indepFun (by fun_prop) (by fun_prop) hind,
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp .xiGlobalNet) (p.sharedNetwork * a),
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostNet h)) (p.privateNetwork * a),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  unfold scoreVariance
  congr 2; ring

/-- For either sign of the slope, the selected endpoint contributes
one of two nonnegative exponentials. No independence of endpoints is needed. -/
theorem lintegral_exp_network_max_le (i j : H) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j))
        ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * Real.exp (a ^ 2 * scoreVariance / 2)) := by
  have hpt : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j))
        ≤ ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i))
          + ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) j)) := fun θ => by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.xiPairNet
    rcases le_total (PathSample.xiNet (extractHyper θ) i)
      (PathSample.xiNet (extractHyper θ) j) with hle | hle
    · rw [max_eq_right hle]; linarith [Real.exp_pos (a * PathSample.xiNet (extractHyper θ) i)]
    · rw [max_eq_left hle]; linarith [Real.exp_pos (a * PathSample.xiNet (extractHyper θ) j)]
  calc _ ≤ ∫⁻ θ, (ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i))
              + ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) j)))
            ∂hyperMeasure := lintegral_mono hpt
    _ = (∫⁻ θ, ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i)) ∂hyperMeasure)
          + (∫⁻ θ, ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) j))
              ∂hyperMeasure) := by
        refine lintegral_add_left ?_ _
        unfold PathSample.xiNet extractHyper extractHyperCoord; dsimp only; fun_prop
    _ = ENNReal.ofReal (Real.exp (a ^ 2 * scoreVariance / 2)) + ENNReal.ofReal (Real.exp (a ^ 2 * scoreVariance / 2)) := by
        rw [lintegral_exp_network, lintegral_exp_network]
    _ = ENNReal.ofReal (2 * Real.exp (a ^ 2 * scoreVariance / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

end PopulationScores

private theorem scoreVariance_one : scoreVariance = 1 := by
  unfold scoreVariance
  prior_values
  norm_num

/-- Unit variance at the historical input, for the earlier delay estimates. -/
theorem lintegral_exp_xiNet (h : H) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) h))
        ∂hyperMeasure
      = ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  rw [lintegral_exp_network, scoreVariance_one, mul_one]

/-- Upper bound `2 * exp (a ^ 2 / 2)` on `E[exp (a * xiPairNet i j)]` for ALL `a : ℝ`. -/
theorem lintegral_exp_xiPairNet_le (i j : H) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j))
        ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * Real.exp (a ^ 2 / 2)) := by
  simpa only [scoreVariance_one, mul_one] using
    lintegral_exp_network_max_le (R := R) i j a

/-- **Master regime-coordinate integration lemma (`lintegral_regimeCoord`):**
on any probability space `(Ω, P)`, if `A : Ω → ℝ≥0∞` and `M : Ω → ℤ` are measurable and for
every `m : ℤ`, `Z m : Ω → ℝ` is measurable with law `μZ` and independent of `(A, M)`, then
`∫⁻ ω, A ω * F (Z (M ω) ω) ∂P = (∫⁻ ω, A ω ∂P) * (∫⁻ z, F z ∂μZ)`. -/
theorem lintegral_regimeCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μZ : Measure ℝ}
    {A : Ω → ℝ≥0∞} {M : Ω → ℤ} {Z : ℤ → Ω → ℝ}
    (hA : Measurable A) (hM : Measurable M)
    (hZ_m : ∀ m : ℤ, Measurable (Z m))
    (hZ_law : ∀ m : ℤ, HasLaw (Z m) μZ P)
    (hZ_ind : ∀ m : ℤ, IndepFun (fun ω => (A ω, M ω)) (Z m) P)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, A ω * F (Z (M ω) ω) ∂P = (∫⁻ ω, A ω ∂P) * (∫⁻ z : ℝ, F z ∂μZ) := by
  have hpart : ∀ ω, A ω * F (Z (M ω) ω)
      = ∑' m : ℤ, (if M ω = m then A ω else 0) * F (Z m ω) := fun ω => by
    rw [tsum_eq_single (M ω)]
    · simp
    · intro m hm; simp [Ne.symm hm]
  have hmeq : ∀ m : ℤ, MeasurableSet {ω | M ω = m} := fun m => hM (measurableSet_singleton m)
  have hterm_m : ∀ m : ℤ, Measurable fun ω => (if M ω = m then A ω else 0) * F (Z m ω) := fun m =>
    (Measurable.ite (hmeq m) hA measurable_const).mul (hF.comp (hZ_m m))
  have hterm_eq : ∀ m : ℤ,
      ∫⁻ ω, (if M ω = m then A ω else 0) * F (Z m ω) ∂P
        = (∫⁻ ω, (if M ω = m then A ω else 0) ∂P) * (∫⁻ z : ℝ, F z ∂μZ) := fun m => by
    have h1_m : Measurable fun q : ℝ≥0∞ × ℤ => if q.2 = m then q.1 else 0 :=
      Measurable.ite (measurable_snd (measurableSet_singleton m)) measurable_fst measurable_const
    have hind_m : IndepFun (fun ω => if M ω = m then A ω else 0) (fun ω => F (Z m ω)) P :=
      (hZ_ind m).comp h1_m hF
    rw [lintegral_mul_of_indepFun (f := fun ω => if M ω = m then A ω else 0)
      (g := fun ω => F (Z m ω)) (Measurable.ite (hmeq m) hA measurable_const)
      (hF.comp (hZ_m m)) hind_m]
    congr 1
    rw [← lintegral_map hF (hZ_m m), (hZ_law m).map_eq]
  simp_rw [hpart]
  rw [lintegral_tsum (fun m => (hterm_m m).aemeasurable)]
  simp_rw [hterm_eq, ENNReal.tsum_mul_right]
  congr 1
  rw [← lintegral_tsum (fun m => (Measurable.ite (hmeq m) hA measurable_const).aemeasurable)]
  refine lintegral_congr fun ω => ?_
  rw [tsum_eq_single (M ω)]
  · simp
  · intro m hm; simp [Ne.symm hm]

end ElementaryAndMGF

section GenericSwitchedCoxFullPrior

private theorem switchedCoxRaw_sub_eq_sum_fp {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    {s t : Time} (hst : s ≤ t) {S : Finset ℤ}
    (hS : Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t) ⊆ S) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ t
      - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ s
      = ∑ m ∈ S,
          (mean₁ m * (path₁ m (regimeCumIntensity sw lamSw rate₁ m t)
              - path₁ m (regimeCumIntensity sw lamSw rate₁ m s))
            + mean₂ m * (path₂ m (regimeCumIntensity sw lamSw rate₂ m t)
              - path₂ m (regimeCumIntensity sw lamSw rate₂ m s))) := by
  let Is := Finset.Icc (min 0 (regimeIdx sw lamSw s)) (max 0 (regimeIdx sw lamSw s))
  let It := Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t))
  let Sbig := S ∪ Is ∪ It
  rw [switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Sbig) Finset.subset_union_right,
    switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Sbig) (Finset.subset_union_right.trans Finset.subset_union_left),
    ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      fun m _ hmS => ?_).trans (Finset.sum_congr rfl fun _ _ => by ring)
  have hzero : ∀ (r : ℤ → Time → ℝ), Continuous (r m) → (∀ u, 0 ≤ r m u) →
      (∃ M, ∀ u, r m u ≤ M) →
      regimeCumIntensity sw lamSw r m t - regimeCumIntensity sw lamSw r m s = 0 := by
    intro r hcr hnn ⟨M, hMb⟩
    rw [regimeCumIntensity_sub hswm hlam m hcr hnn hMb s t,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · exact intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hst] at hu
    rw [ite_eq_right]
    intro heq
    exact hmS (hS (Finset.mem_Icc.mpr (heq ▸ ⟨regimeIdx_mono hswm hlam hu.1,
      regimeIdx_mono hswm hlam hu.2⟩)))
  rw [sub_eq_zero.mp (hzero rate₁ (hcont₁ m) (hnn₁ m) ⟨M₁ m, hbdd₁ m⟩),
    sub_eq_zero.mp (hzero rate₂ (hcont₂ m) (hnn₂ m) ⟨M₂ m, hbdd₂ m⟩)]
  ring

/-- The length ratio for successive intervals is one plus this slack.
With load cap ρ, the mean work over the longer interval is at most
(1 - slack) times the shorter length. -/
def shellSlack (ρ : ℝ) : ℝ := (1 - ρ) / (1 + ρ)

theorem shellSlack_pos {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : 0 < shellSlack ρ :=
  div_pos (sub_pos.mpr hρ.2) (add_pos zero_lt_one hρ.1)

private theorem shell_mean {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    ρ * (1 + shellSlack ρ) = 1 - shellSlack ρ := by
  unfold shellSlack
  field_simp [(add_pos zero_lt_one hρ.1).ne']
  ring

/-- Bound the probability of backlog above x by recent work and a sum of
variance terms over geometric intervals. The ratio depends on spare capacity.
The estimate uses the full past and permits regime switches within intervals. -/
theorem switchedCox_backlog_gt_geometric_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ)
    {t x : ℝ} (hx : 0 < x) :
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let Iload : ℝ → ℝ → ℝ := fun a b =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m b - regimeCumIntensity sw lamSw rate₁ m a)
         + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m b
              - regimeCumIntensity sw lamSw rate₂ m a))
    let Ivar : ℝ → ℝ → ℝ := fun a b =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (2 * mean₁ m ^ 2 * (regimeCumIntensity sw lamSw rate₁ m b
            - regimeCumIntensity sw lamSw rate₁ m a)
         + 2 * mean₂ m ^ 2 * (regimeCumIntensity sw lamSw rate₂ m b
            - regimeCumIntensity sw lamSw rate₂ m a))
    let d := shellSlack ρ
    let r := 1 + d
    μΩ {ω | x < backlog (X ω) t}
      ≤ ENNReal.ofReal (Iload (t - x) t / x)
        + ∑' k : ℕ, ENNReal.ofReal (Ivar (t - r ^ (k + 1) * x) t
            / ((d * r^k + 1) * x) ^ 2) := by
  intro X Iload Ivar d r
  have hd : 0 < d := shellSlack_pos hρ
  have hr : 0 < r := add_pos zero_lt_one hd
  have hr1 : 1 < r := lt_add_of_pos_right _ hd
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
  -- Decompose `{x < backlog X t}` into `[t - x, t]` and geometric intervals of lengths indexed by r^k
  have hcov : {ω | x < backlog (X ω) t}
      ⊆ {ω | x < raw ω t - raw ω (t - x)}
        ∪ ⋃ k : ℕ, {ω | (r^k + 1) * x < raw ω t - raw ω (t - r ^ (k + 1) * x)} := by
    intro ω hgt
    have hX_tame : Tame (X ω) := switchedCox_tame ..
    have hX_mono : Monotone (X ω) := switchedCox_monotone ..
    have hbl := isBacklog_backlog hX_tame hX_mono t
    have hgt' : x < backlog (X ω) t := hgt
    have hex : ∃ s ≤ t, x < X ω t - X ω s - (t - s) := by
      by_contra hall; push Not at hall
      have hle : backlog (X ω) t ≤ x := hbl.2 fun y hy => by
        rcases hy with ⟨s, hst, rfl⟩; exact hall s hst
      linarith
    obtain ⟨s, hst, hsgt⟩ := hex
    by_cases hrec : t - x ≤ s
    · left
      show x < raw ω t - raw ω (t - x)
      have h1 : X ω t - X ω s ≤ raw ω t - raw ω s := hX_le ω s t hst
      have h2 : raw ω (t - x) ≤ raw ω s := hraw_mono ω hrec
      linarith
    · right
      have hdx : x < t - s := by linarith
      obtain ⟨k, hlow, hhigh⟩ := exists_nat_pow_near ((one_le_div hx).mpr hdx.le) hr1
      have hklo := (le_div_iff₀ hx).mp hlow
      have hkhi := (div_lt_iff₀ hx).mp hhigh
      rw [Set.mem_iUnion]; refine ⟨k, ?_⟩
      show (r^k + 1) * x < raw ω t - raw ω (t - r ^ (k + 1) * x)
      have h1 : t - r ^ (k + 1) * x ≤ s := by linarith
      have h2 : raw ω (t - r ^ (k + 1) * x) ≤ raw ω s := hraw_mono ω h1
      have h3 : X ω t - X ω s ≤ raw ω t - raw ω s := hX_le ω s t hst
      linarith
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hcell_mom : ∀ (cell : Ω → Cells) (hl : HasLaw cell (cellsLaw 1 unitExp) μΩ)
      {a b μ : ℝ}, a ≤ b →
      MemLp (fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a)) 2 μΩ
        ∧ (∫ ω, μ * (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = μ * (b - a))
        ∧ Var[fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a); μΩ]
            = 2 * μ ^ 2 * (b - a) := fun cell hl a b μ hab => by
    have hlaw_sub : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
        (pauseLaw (Real.toNNReal (b - a)) unitExp) μΩ := by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
      rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
    have hmem0 : MemLp (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a) 2 μΩ := by
      have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (b - a))
      rw [← hlaw_sub.map_eq] at h
      exact (memLp_map_measure_iff h.aestronglyMeasurable hlaw_sub.aemeasurable).mp h
    have hint0 : ∫ ω, (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = b - a := by
      have h := hlaw_sub.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      dsimp only [Function.comp_apply] at h
      rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    have hvar0 : Var[fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a; μΩ]
        = 2 * (b - a) := by
      rw [← variance_id_map hlaw_sub.aemeasurable, hlaw_sub.map_eq]
      show Var[fun x : ℝ => x; pauseLaw (Real.toNNReal (b - a)) unitExp] = 2 * (b - a)
      rw [variance_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    refine ⟨hmem0.const_mul μ, ?_, ?_⟩
    · show ∫ ω, μ * (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = μ * (b - a)
      rw [integral_const_mul, hint0]
    · show Var[fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a); μΩ] = _
      rw [variance_const_mul, hvar0]; ring
  -- Helper: exact mean and variance of `raw ω t - raw ω s` for any `s ≤ t`
  have hraw_stats : ∀ {s : Time}, s ≤ t →
      MemLp (fun ω => raw ω t - raw ω s) 2 μΩ
        ∧ (∫ ω, (raw ω t - raw ω s) ∂μΩ = Iload s t)
        ∧ Var[fun ω => raw ω t - raw ω s; μΩ] = Ivar s t := fun {s} hst => by
    let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
    let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
    let g : (k : Fin 2 × ℤ) → Cells → ℝ := fun k c =>
      if k.1 = 0 then mean₁ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 t)
        - pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 s))
      else mean₂ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 t)
        - pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 s))
    let Z : Fin 2 × ℤ → Ω → ℝ := fun k ω => g k (if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
    have hZ_ind : iIndepFun Z μΩ := hind.comp g fun ⟨ph, _⟩ => by
      fin_cases ph <;>
        exact measurable_const.mul ((measurable_pausedPath _).sub (measurable_pausedPath _))
    have hZ_mom : ∀ k : Fin 2 × ℤ, MemLp (Z k) 2 μΩ
        ∧ (∫ ω, Z k ω ∂μΩ = if k.1 = 0
            then mean₁ k.2 * (regimeCumIntensity sw lamSw rate₁ k.2 t
              - regimeCumIntensity sw lamSw rate₁ k.2 s)
            else mean₂ k.2 * (regimeCumIntensity sw lamSw rate₂ k.2 t
              - regimeCumIntensity sw lamSw rate₂ k.2 s))
        ∧ Var[Z k; μΩ] = if k.1 = 0
            then 2 * mean₁ k.2 ^ 2 * (regimeCumIntensity sw lamSw rate₁ k.2 t
              - regimeCumIntensity sw lamSw rate₁ k.2 s)
            else 2 * mean₂ k.2 ^ 2 * (regimeCumIntensity sw lamSw rate₂ k.2 t
              - regimeCumIntensity sw lamSw rate₂ k.2 s) := fun ⟨ph, m⟩ => by
      fin_cases ph
      · simpa [Z, g] using hcell_mom (fun ω => cell₁ ω m) (hlaw₁ m)
          (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst) (μ := mean₁ m)
      · simpa [Z, g] using hcell_mom (fun ω => cell₂ ω m) (hlaw₂ m)
          (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst) (μ := mean₂ m)
    have hraw_eq : (fun ω => raw ω t - raw ω s) = ∑ k ∈ K, Z k := by
      funext ω; rw [Finset.sum_apply]
      dsimp only [raw]
      rw [switchedCoxRaw_sub_eq_sum_fp hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl,
        Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by simp only [Z, g, ↓reduceIte, h10]
    rw [hraw_eq]
    refine ⟨memLp_finsetSum' K fun k _ => (hZ_mom k).1, ?_, ?_⟩
    · rw [show ∫ ω, (∑ k ∈ K, Z k) ω ∂μΩ = ∫ ω, ∑ k ∈ K, Z k ω ∂μΩ from by
        congr 1; funext ω; exact Finset.sum_apply ω K Z]
      rw [integral_finsetSum K fun k _ => ((hZ_mom k).1).integrable one_le_two,
        Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 := (hZ_mom (0, m)).2.1; have h1' := (hZ_mom (1, m)).2.1
      simp only [↓reduceIte, h10] at h0 h1'; rw [h0, h1']
    · rw [IndepFun.variance_sum (s := K) (fun k _ => (hZ_mom k).1)
        (fun a _ b _ hne => hZ_ind.indepFun hne), Finset.sum_product, Fin.sum_univ_two,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 := (hZ_mom (0, m)).2.2; have h1' := (hZ_mom (1, m)).2.2
      simp only [↓reduceIte, h10] at h0 h1'; rw [h0, h1']
  -- Recent window Markov bound
  have hrec_bd : μΩ {ω | x < raw ω t - raw ω (t - x)} ≤ ENNReal.ofReal (Iload (t - x) t / x) := by
    have hst := hraw_stats (s := t - x) (by linarith)
    have hint : Integrable (fun ω => raw ω t - raw ω (t - x)) μΩ := hst.1.integrable one_le_two
    have hnn : ∀ ω, 0 ≤ raw ω t - raw ω (t - x) := fun ω =>
      sub_nonneg.mpr (hraw_mono ω (by linarith))
    have hmk := mul_meas_ge_le_lintegral₀
      (ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable) (ENNReal.ofReal x)
    have hsub : {ω | x < raw ω t - raw ω (t - x)}
        ⊆ {ω | ENNReal.ofReal x ≤ ENNReal.ofReal (raw ω t - raw ω (t - x))} := fun ω h =>
      ENNReal.ofReal_le_ofReal (le_of_lt h)
    have hmul : ENNReal.ofReal x * μΩ {ω | x < raw ω t - raw ω (t - x)}
        ≤ ENNReal.ofReal (Iload (t - x) t) := by
      calc _ ≤ ENNReal.ofReal x *
                μΩ {ω | ENNReal.ofReal x ≤ ENNReal.ofReal (raw ω t - raw ω (t - x))} := by
              gcongr
        _ ≤ ∫⁻ ω, ENNReal.ofReal (raw ω t - raw ω (t - x)) ∂μΩ := hmk
        _ = ENNReal.ofReal (∫ ω, (raw ω t - raw ω (t - x)) ∂μΩ) :=
            (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)).symm
        _ = ENNReal.ofReal (Iload (t - x) t) := by rw [hst.2.1]
    have hx_ne0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.mpr hx).ne'
    rw [ENNReal.ofReal_div_of_pos hx, ENNReal.le_div_iff_mul_le (Or.inl hx_ne0)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmul
  -- Dyadic shell Chebyshev bound for each `k : ℕ`
  have hshell_bd : ∀ k : ℕ,
      μΩ {ω | (r^k + 1) * x < raw ω t - raw ω (t - r ^ (k + 1) * x)}
        ≤ ENNReal.ofReal (Ivar (t - r ^ (k + 1) * x) t
            / ((d * r^k + 1) * x) ^ 2) := fun k => by
    set s := t - r ^ (k + 1) * x
    have hst_le : s ≤ t := by
      have : (0 : ℝ) < r ^ (k + 1) * x := by positivity
      linarith
    have hst := hraw_stats hst_le
    have hmean_le : Iload s t ≤ ρ * (t - s) := by
      set S := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
      have hterm : ∀ m ∈ S,
          mean₁ m * (regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s)
          + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m t
              - regimeCumIntensity sw lamSw rate₂ m s)
          = ∫ u in s..t, if regimeIdx sw lamSw u = m
              then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0 := fun m _ => by
        have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
          s t).const_mul (mean₁ m)
        have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
          s t).const_mul (mean₂ m)
        rw [regimeCumIntensity_sub hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) s t,
          regimeCumIntensity_sub hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) s t,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hi1 hi2]
        exact intervalIntegral.integral_congr fun u _ => by split_ifs <;> ring
      have hint_m : ∀ m ∈ S, IntervalIntegrable
          (fun u => if regimeIdx sw lamSw u = m
            then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume s t := fun m _ =>
        (((intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
          s t).const_mul (mean₁ m)).add
         ((intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
          s t).const_mul (mean₂ m))).congr fun _ _ => by split_ifs <;> ring
      change ∑ m ∈ S, _ ≤ _
      rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_m]
      have hsum_int : IntervalIntegrable (fun u => ∑ m ∈ S, if regimeIdx sw lamSw u = m
          then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume s t := by
        convert IntervalIntegrable.sum S hint_m using 1; funext u; rw [Finset.sum_apply]
      refine (intervalIntegral.integral_mono_on hst_le hsum_int intervalIntegrable_const
        fun u hu => ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
      have hmem : regimeIdx sw lamSw u ∈ S :=
        Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
      rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u), ite_eq_left hmem]
      exact hload _ u
    have hmean_bd : ∫ ω, (raw ω t - raw ω s) ∂μΩ ≤ ((1 - d) * r^k) * x := by
      rw [hst.2.1]; refine hmean_le.trans_eq ?_
      have hρr : ρ * r = 1 - d := shell_mean hρ
      dsimp only [s]
      rw [pow_succ, ← hρr]
      ring
    have hdev_pos : 0 < (d * r^k + 1) * x := by positivity
    have hsub : {ω | (r^k + 1) * x < raw ω t - raw ω s}
        ⊆ {ω | (d * r^k + 1) * x
            ≤ |(raw ω t - raw ω s) - ∫ ω', (raw ω' t - raw ω' s) ∂μΩ|} := fun ω hω => by
      have hlt : (r^k + 1) * x < raw ω t - raw ω s := hω
      have h1 : (d * r^k + 1) * x
          ≤ (raw ω t - raw ω s) - ∫ ω', (raw ω' t - raw ω' s) ∂μΩ := by linarith
      exact h1.trans (le_abs_self _)
    have hcheb := meas_ge_le_variance_div_sq hst.1 hdev_pos
    rw [hst.2.2] at hcheb
    exact (measure_mono hsub).trans hcheb
  calc μΩ {ω | x < backlog (X ω) t}
      ≤ μΩ {ω | x < raw ω t - raw ω (t - x)}
        + μΩ (⋃ k : ℕ, {ω | (r^k + 1) * x < raw ω t - raw ω (t - r ^ (k + 1) * x)}) :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Iload (t - x) t / x)
        + ∑' k : ℕ, μΩ {ω | (r^k + 1) * x < raw ω t - raw ω (t - r ^ (k + 1) * x)} :=
        add_le_add hrec_bd (measure_iUnion_le _)
    _ ≤ ENNReal.ofReal (Iload (t - x) t / x)
        + ∑' k : ℕ, ENNReal.ofReal (Ivar (t - r ^ (k + 1) * x) t
            / ((d * r^k + 1) * x) ^ 2) :=
        add_le_add le_rfl (tsum_le_tsum hshell_bd)

end GenericSwitchedCoxFullPrior

section FullPriorCoxAndLoss

/-- Convex-combination reciprocal bound `(w * m₁ + (1 - w) * m₂)⁻¹ ≤ m₁⁻¹ + m₂⁻¹` for
`w ∈ (0, 1)` and `m₁, m₂ > 0`. -/
theorem inv_convex_comb_le {w m₁ m₂ : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (w * m₁ + (1 - w) * m₂)⁻¹ ≤ m₁⁻¹ + m₂⁻¹ := by
  have hden : 0 < w * m₁ + (1 - w) * m₂ := by nlinarith
  rw [inv_le_iff_one_le_mul₀' hden]
  have hmul : (w * m₁ + (1 - w) * m₂) * (m₁⁻¹ + m₂⁻¹)
      = w + (1 - w) + w * (m₁ / m₂) + (1 - w) * (m₂ / m₁) := by
    field_simp [hm₁.ne', hm₂.ne']; ring
  rw [hmul]
  have h1 : 0 ≤ w * (m₁ / m₂) := by positivity
  have h2 : 0 ≤ (1 - w) * (m₂ / m₁) := by nlinarith [div_pos hm₂ hm₁]
  linarith

/-- At each time there is exactly one active pair of rates. Keep its
time dependence until after integration over the physical population. -/
private theorem integrated_rates_le {sw : Time → ℝ} {switchRate : ℝ}
    (hm : Monotone sw) (hl : 0 ≤ switchRate) {r₁ r₂ : ℤ → Time → ℝ}
    {M₁ M₂ a b : ℤ → ℝ} {C : ℤ → Time → ℝ}
    (hc₁ : ∀ m, Continuous (r₁ m)) (hc₂ : ∀ m, Continuous (r₂ m))
    (hn₁ : ∀ m u, 0 ≤ r₁ m u) (hn₂ : ∀ m u, 0 ≤ r₂ m u)
    (hb₁ : ∀ m u, r₁ m u ≤ M₁ m) (hb₂ : ∀ m u, r₂ m u ≤ M₂ m)
    (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m)
    (hC : ∀ m u, a m * r₁ m u + b m * r₂ m u ≤ C m u) {s t : Time} (hst : s ≤ t) :
    ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx sw switchRate s) (regimeIdx sw switchRate t),
      (a m * (regimeCumIntensity sw switchRate r₁ m t - regimeCumIntensity sw switchRate r₁ m s) +
       b m * (regimeCumIntensity sw switchRate r₂ m t - regimeCumIntensity sw switchRate r₂ m s))) ≤
      ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (C (regimeIdx sw switchRate u) u) := by
  let I := Finset.Icc (regimeIdx sw switchRate s) (regimeIdx sw switchRate t)
  let F (m : ℤ) (u : Time) :=
    a m * (if regimeIdx sw switchRate u = m then r₁ m u else 0) +
    b m * (if regimeIdx sw switchRate u = m then r₂ m u else 0)
  have h₁ (m) := (intervalIntegrable_regimeRate hm hl m (hc₁ m) (hn₁ m) (hb₁ m) s t).const_mul (a m)
  have h₂ (m) := (intervalIntegrable_regimeRate hm hl m (hc₂ m) (hn₂ m) (hb₂ m) s t).const_mul (b m)
  have hi (m) (_ : m ∈ I) : IntervalIntegrable (F m) volume s t := (h₁ m).add (h₂ m)
  have he (m) : a m * (regimeCumIntensity sw switchRate r₁ m t - regimeCumIntensity sw switchRate r₁ m s) +
      b m * (regimeCumIntensity sw switchRate r₂ m t - regimeCumIntensity sw switchRate r₂ m s) =
      ∫ u in s..t, F m u := by
    rw [regimeCumIntensity_sub hm hl m (hc₁ m) (hn₁ m) (hb₁ m),
      regimeCumIntensity_sub hm hl m (hc₂ m) (hn₂ m) (hb₂ m),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h₁ m) (h₂ m)]
  simp_rw [he]
  have hn (u : Time) : 0 ≤ ∑ m ∈ I, F m u := by
    refine Finset.sum_nonneg fun m _ => ?_
    unfold F
    split_ifs
    · exact add_nonneg (mul_nonneg (ha m) (hn₁ m u)) (mul_nonneg (hb m) (hn₂ m u))
    · simp
  rw [← intervalIntegral.integral_finsetSum hi, intervalIntegral.integral_of_le hst,
    ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum I fun m h => (hi m h).1)
      (Eventually.of_forall hn)]
  refine setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal ?_
  have mem : regimeIdx sw switchRate u ∈ I :=
    Finset.mem_Icc.mpr ⟨regimeIdx_mono hm hl hu.1.le, regimeIdx_mono hm hl hu.2⟩
  rw [Finset.sum_eq_single_of_mem _ mem]
  · simpa only [F, ↓reduceIte] using hC (regimeIdx sw switchRate u) u
  · intro m _ hne
    simp [F, Ne.symm hne]

/-- The switch process chooses an index. Only independence from the
selector is needed, even if the caps at different indices are correlated. -/
private theorem selected_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℤ} (hm : Measurable M)
    {F : ℤ → Ω → ℝ≥0∞} (hf : ∀ m, Measurable (F m))
    (hind : ∀ m, IndepFun (F m) M P) {c : ℝ≥0∞}
    (hc : ∀ m, ∫⁻ θ, F m θ ∂P ≤ c) :
    ∫⁻ θ, F (M θ) θ ∂P ≤ c := by
  let w (m : ℤ) (θ : Ω) : ℝ≥0∞ := if M θ = m then 1 else 0
  have hw (m) : Measurable (w m) :=
    Measurable.ite (hm (measurableSet_singleton m)) measurable_const measurable_const
  have hsum (g : ℤ → ℝ≥0∞) (θ : Ω) : ∑' m, g m * w m θ = g (M θ) := by
    rw [tsum_eq_single (M θ)]
    · simp [w]
    · intro m hne
      simp [w, Ne.symm hne]
  have he (θ : Ω) : F (M θ) θ = ∑' m, F m θ * w m θ := (hsum (fun m => F m θ) θ).symm
  have h1 (θ : Ω) : ∑' m, w m θ = 1 := by simpa using hsum (fun _ => 1) θ
  simp_rw [he]
  rw [lintegral_tsum (f := fun m θ => F m θ * w m θ) (fun m => ((hf m).mul (hw m)).aemeasurable)]
  calc
    _ ≤ ∑' m, c * ∫⁻ θ, w m θ ∂P := by
      refine tsum_le_tsum fun m => ?_
      have hi : IndepFun (F m) (w m) P :=
        (hind m).comp measurable_id (φ := id) (ψ := fun k => if k = m then 1 else 0)
          (measurable_of_countable _)
      rw [lintegral_mul_of_indepFun (hf m) (hw m) hi]
      exact mul_le_mul_left (hc m) _
    _ = c := by
      rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun m => (hw m).aemeasurable]
      simp_rw [h1]
      simp

private theorem active_cap_le
    {Ssw : Set (HyperCoord H R)}
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    {sw' : ((k : Ssw) → k.1.Val) → Time → ℝ} {lamSw' : ((k : Ssw) → k.1.Val) → ℝ}
    (hsw_eq : ∀ θ, sw θ = sw' fun k => θ k.1)
    (hlam_eq : ∀ θ, lamSw θ = lamSw' fun k => θ k.1)
    (hsw_m : ∀ u, Measurable fun v => sw' v u)
    (hsw_rc : ∀ v u, ContinuousWithinAt (sw' v) (Set.Ici u) u)
    (hlam_m : Measurable lamSw')
    {C : HyperSpace H R → ℤ → Time → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hC_m : ∀ m, Measurable fun p : HyperSpace H R × Time => C p.1 m p.2)
    (hC_ind : ∀ m u, IndepFun (fun θ => ENNReal.ofReal (C θ m u))
        (fun θ (k : Ssw) => θ k.1) hyperMeasure)
    (hC_int : ∀ m u, ∫⁻ θ, ENNReal.ofReal (C θ m u) ∂hyperMeasure ≤ ENNReal.ofReal b)
    {s t : Time} :
    ∫⁻ θ, ∫⁻ u in Set.Ioc s t,
        ENNReal.ofReal (C θ (regimeIdx (sw θ) (lamSw θ) u) u) ∂volume ∂hyperMeasure
      ≤ ENNReal.ofReal (b * (t - s)) := by
  let M (v : (k : Ssw) → k.1.Val) (u : Time) := regimeIdx (sw' v) (lamSw' v) u
  let V (θ : HyperSpace H R) (k : Ssw) := θ k.1
  have hV : Measurable V := measurable_pi_iff.mpr fun k => measurable_pi_apply k.1
  have hM : Measurable (Function.uncurry M) := measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m
  have he (θ) (u) : regimeIdx (sw θ) (lamSw θ) u = M (V θ) u := by rw [hsw_eq, hlam_eq]
  have hm : Measurable fun p : HyperSpace H R × Time => ENNReal.ofReal (C p.1 (M (V p.1) p.2) p.2) :=
    ((measurable_from_prod_countable_right
        (f := fun q : ℤ × (HyperSpace H R × Time) => C q.2.1 q.1 q.2.2) hC_m).comp
      ((hM.comp ((hV.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_id)).ennreal_ofReal
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Set.Ioc s t, ENNReal.ofReal b := by
      refine lintegral_mono fun u => ?_
      have hu : Measurable fun v => M v u := hM.comp (measurable_id.prodMk measurable_const)
      exact selected_bound (hu.comp hV)
        (F := fun m θ => ENNReal.ofReal (C θ m u))
        (fun m => ((hC_m m).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal)
        (fun m => (hC_ind m u).comp measurable_id hu) (fun m => hC_int m u)
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul hb]

/-- Integrate both rates over the actual active intervals. The cap at
each deterministic time may fluctuate with the same path throughout.
Only the switch coordinates must be independent of each regime's cap. -/
theorem switchedCox_unified_inc_and_jump_le
    {Ssw : Set (HyperCoord H R)}
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    {sw' : ((k : Ssw) → k.1.Val) → Time → ℝ} {lamSw' : ((k : Ssw) → k.1.Val) → ℝ}
    (hsw_eq : ∀ θ, sw θ = sw' fun k => θ k.1)
    (hlam_eq : ∀ θ, lamSw θ = lamSw' fun k => θ k.1)
    (hsw_0 : ∀ θ, sw θ 0 = 0)
    (hsw_m : ∀ u, Measurable fun v => sw' v u)
    (hsw_rc : ∀ v u, ContinuousWithinAt (sw' v) (Set.Ici u) u)
    (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_m : Measurable lamSw') (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    {rate₁ rate₂ : HyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : HyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ m, Continuous (rate₁ θ m)) (hcont₂ : ∀ θ m, Continuous (rate₂ θ m))
    (hnn₁ : ∀ θ m u, 0 ≤ rate₁ θ m u) (hnn₂ : ∀ θ m u, 0 ≤ rate₂ θ m u)
    (hbdd₁ : ∀ θ m u, rate₁ θ m u ≤ M₁ θ m) (hbdd₂ : ∀ θ m u, rate₂ θ m u ≤ M₂ θ m)
    (hm₁ : ∀ θ m, 0 ≤ mean₁ θ m) (hm₂ : ∀ θ m, 0 ≤ mean₂ θ m)
    (hrate₁_m : ∀ m, Measurable fun p : HyperSpace H R × Time => rate₁ p.1 m p.2)
    (hrate₂_m : ∀ m, Measurable fun p : HyperSpace H R × Time => rate₂ p.1 m p.2)
    (hmean₁_m : ∀ m, Measurable fun θ => mean₁ θ m)
    (hmean₂_m : ∀ m, Measurable fun θ => mean₂ θ m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) dynMeasure)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) dynMeasure)
    {L_cap R_cap : HyperSpace H R → ℤ → Time → ℝ} {E_load E_rate : ℝ}
    (hEl : 0 ≤ E_load) (hEr : 0 ≤ E_rate)
    (hL_le : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u ≤ L_cap θ m u)
    (hR_le : ∀ θ m u, rate₁ θ m u + rate₂ θ m u ≤ R_cap θ m u)
    (hL_m : ∀ m, Measurable fun p : HyperSpace H R × Time => L_cap p.1 m p.2) (hR_m : ∀ m, Measurable fun p : HyperSpace H R × Time => R_cap p.1 m p.2)
    (hL_ind : ∀ m u, IndepFun (fun θ => ENNReal.ofReal (L_cap θ m u))
        (fun θ (k : Ssw) => θ k.1) hyperMeasure)
    (hR_ind : ∀ m u, IndepFun (fun θ => ENNReal.ofReal (R_cap θ m u))
        (fun θ (k : Ssw) => θ k.1) hyperMeasure)
    (hL_int : ∀ m u, ∫⁻ θ, ENNReal.ofReal (L_cap θ m u) ∂hyperMeasure ≤ ENNReal.ofReal E_load)
    (hR_int : ∀ m u, ∫⁻ θ, ENNReal.ofReal (R_cap θ m u) ∂hyperMeasure ≤ ENNReal.ofReal E_rate)
    {s t : Time} (hst : s ≤ t) :
    let X : UnifiedSpace H R → Time → ℝ := fun p =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (X p t - X p s) ∂unifiedMeasure
        ≤ ENNReal.ofReal (E_load * (t - s)))
      ∧ (unifiedMeasure {p : UnifiedSpace H R | X p s < X p t}
          ≤ ENNReal.ofReal (E_rate * (t - s))) := by
  intro X
  let raw : UnifiedSpace H R → Time → ℝ := fun p =>
    switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
      (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
  have hsw_m' : ∀ u, Measurable fun θ : HyperSpace H R => sw θ u := fun u => by
    have heq : (fun θ : HyperSpace H R => sw θ u)
        = (fun v => sw' v u) ∘ fun θ (k : Ssw) => θ k.1 := funext fun θ => by rw [hsw_eq θ]; rfl
    rw [heq]; exact (hsw_m u).comp (measurable_pi_iff.mpr fun k => measurable_pi_apply k.1)
  have hsw_rc' : ∀ θ u, ContinuousWithinAt (sw θ) (Set.Ici u) u := fun θ u => by
    rw [hsw_eq θ]; exact hsw_rc _ u
  have hlam_m' : Measurable lamSw := by
    have heq : lamSw = lamSw' ∘ fun θ (k : Ssw) => θ k.1 := funext hlam_eq
    rw [heq]; exact hlam_m.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply k.1)
  have hraw_t : Measurable fun p : UnifiedSpace H R => raw p t :=
    measurable_switchedCoxRaw_all hsw_m' hsw_rc' hlam_m' hrate₁_m hrate₂_m hmean₁_m hmean₂_m
      hcell₁_m hcell₂_m t
  have hraw_s : Measurable fun p : UnifiedSpace H R => raw p s :=
    measurable_switchedCoxRaw_all hsw_m' hsw_rc' hlam_m' hrate₁_m hrate₂_m hmean₁_m hmean₂_m
      hcell₁_m hcell₂_m s
  have hraw_mono : ∀ p, Monotone (raw p) := fun p =>
    switchedCoxRaw_monotone (hsw_0 p.1) (hsw_mono p.1) (hlam_nn p.1) (hcont₁ p.1) (hcont₂ p.1)
      (hnn₁ p.1) (hnn₂ p.1) (hbdd₁ p.1) (hbdd₂ p.1) (hm₁ p.1) (hm₂ p.1)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  constructor
  · -- Part 1: expected increment
    have hX_le : ∀ p : UnifiedSpace H R, X p t - X p s ≤ raw p t - raw p s := fun p => by
      by_cases ht : Tame (raw p)
      · rw [show X p = raw p from switchedCox_eq_raw ht (hraw_mono p)]
      · have h0 : X p = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
        rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono p hst)
    calc ∫⁻ p, ENNReal.ofReal (X p t - X p s) ∂unifiedMeasure
        ≤ ∫⁻ p, ENNReal.ofReal (raw p t - raw p s) ∂unifiedMeasure :=
          lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hX_le p)
      _ = ∫⁻ θ, ∫⁻ ω, ENNReal.ofReal (raw (θ, ω) t - raw (θ, ω) s) ∂dynMeasure ∂hyperMeasure :=
          lintegral_prod _ (ENNReal.measurable_ofReal.comp (hraw_t.sub hraw_s)).aemeasurable
      _ ≤ ∫⁻ θ, ∫⁻ u in Set.Ioc s t,
          ENNReal.ofReal (L_cap θ (regimeIdx (sw θ) (lamSw θ) u) u) ∂volume ∂hyperMeasure := by
          refine lintegral_mono fun θ => ?_
          have hraw_eq : ∀ ω, raw (θ, ω) t - raw (θ, ω) s
              = ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s) (regimeIdx (sw θ) (lamSw θ) t),
                  (mean₁ θ m * (pausedPath (cell₁ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                    - pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s))
                  + mean₂ θ m * (pausedPath (cell₂ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                    - pausedPath (cell₂ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))) :=
            fun ω => switchedCoxRaw_sub_eq_sum_fp (hsw_0 θ) (hsw_mono θ) (hlam_nn θ)
              (hcont₁ θ) (hcont₂ θ) (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ)
              (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl
          have hcell_int : ∀ (cell : DynSpace H R → Cells)
              (hl : HasLaw cell (cellsLaw 1 unitExp) dynMeasure) {a b μ : ℝ}, a ≤ b → 0 ≤ μ →
              ∫⁻ ω, ENNReal.ofReal (μ * (pausedPath (cell ω) b - pausedPath (cell ω) a))
                ∂dynMeasure = ENNReal.ofReal (μ * (b - a)) := fun cell hl a b μ hab hμ => by
            have hlaw_sub : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
                (pauseLaw (Real.toNNReal (b - a)) unitExp) dynMeasure := by
              have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
              rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
            have hmem0 : MemLp (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a) 2
                dynMeasure := by
              have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (b - a))
              rw [← hlaw_sub.map_eq] at h
              exact (memLp_map_measure_iff h.aestronglyMeasurable hlaw_sub.aemeasurable).mp h
            have hint0 : ∫ ω, (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂dynMeasure
                = b - a := by
              have h := hlaw_sub.integral_comp (f := fun x : ℝ => x)
                measurable_id.aestronglyMeasurable
              dsimp only [Function.comp_apply] at h
              rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
            rw [← ofReal_integral_eq_lintegral_ofReal ((hmem0.integrable one_le_two).const_mul μ)
              (Eventually.of_forall fun ω =>
                mul_nonneg hμ (sub_nonneg.mpr (pausedPath_monotone _ hab))),
              integral_const_mul, hint0]
          have hI1_nn : ∀ m, regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s
              ≤ regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t := fun m =>
            regimeCumIntensity_mono (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) hst
          have hI2_nn : ∀ m, regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s
              ≤ regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t := fun m =>
            regimeCumIntensity_mono (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) hst
          have hsum_eq : ∫⁻ ω, ENNReal.ofReal (raw (θ, ω) t - raw (θ, ω) s) ∂dynMeasure
              = ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                  (regimeIdx (sw θ) (lamSw θ) t),
                  (mean₁ θ m * (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t
                      - regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)
                    + mean₂ θ m * (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t
                      - regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))) := by
            have hof : ∀ ω, ENNReal.ofReal (raw (θ, ω) t - raw (θ, ω) s)
                = ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s) (regimeIdx (sw θ) (lamSw θ) t),
                    (ENNReal.ofReal (mean₁ θ m * (pausedPath (cell₁ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                      - pausedPath (cell₁ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)))
                    + ENNReal.ofReal (mean₂ θ m * (pausedPath (cell₂ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                      - pausedPath (cell₂ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)))) := fun ω => by
              rw [hraw_eq ω, ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
                (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI1_nn m))))
                (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI2_nn m))))]
              exact Finset.sum_congr rfl fun m _ => ENNReal.ofReal_add
                (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI1_nn m))))
                (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI2_nn m))))
            simp_rw [hof]
            have ha1 : ∀ m, AEMeasurable (fun ω => ENNReal.ofReal (mean₁ θ m *
                (pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                  - pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s))))
                dynMeasure := fun m =>
              (ENNReal.measurable_ofReal.comp (measurable_const.mul
                ((measurable_pausedPath _).sub (measurable_pausedPath _)))
                ).comp_aemeasurable (hlaw₁ m).aemeasurable
            have ha2 : ∀ m, AEMeasurable (fun ω => ENNReal.ofReal (mean₂ θ m *
                (pausedPath (cell₂ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                  - pausedPath (cell₂ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))))
                dynMeasure := fun m =>
              (ENNReal.measurable_ofReal.comp (measurable_const.mul
                ((measurable_pausedPath _).sub (measurable_pausedPath _)))
                ).comp_aemeasurable (hlaw₂ m).aemeasurable
            rw [lintegral_finsetSum' _ (f := fun m ω =>
              ENNReal.ofReal (mean₁ θ m * (pausedPath (cell₁ ω m)
                  (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                - pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)))
              + ENNReal.ofReal (mean₂ θ m * (pausedPath (cell₂ ω m)
                  (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                - pausedPath (cell₂ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))))
              fun m _ => (ha1 m).add (ha2 m),
              ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
                (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (hI1_nn m)))
                (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (hI2_nn m)))]
            refine Finset.sum_congr rfl fun m _ => by
              rw [lintegral_add_left' (ha1 m), hcell_int _ (hlaw₁ m) (hI1_nn m) (hm₁ θ m),
                hcell_int _ (hlaw₂ m) (hI2_nn m) (hm₂ θ m),
                ENNReal.ofReal_add (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (hI1_nn m)))
                  (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (hI2_nn m)))]
          rw [hsum_eq]
          exact integrated_rates_le (hsw_mono θ) (hlam_nn θ) (hcont₁ θ) (hcont₂ θ)
            (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ) (hm₁ θ) (hm₂ θ) (hL_le θ) hst
      _ ≤ ENNReal.ofReal (E_load * (t - s)) :=
          active_cap_le hsw_eq hlam_eq hsw_m hsw_rc hlam_m
            hEl hL_m hL_ind hL_int
  · -- Part 2: jump probability
    have hsub : {p : UnifiedSpace H R | X p s < X p t}
        ⊆ {p : UnifiedSpace H R | raw p s < raw p t} := fun p hlt => by
      by_cases ht : Tame (raw p)
      · have h0 : X p = raw p := switchedCox_eq_raw ht (hraw_mono p)
        change X p s < X p t at hlt; rw [h0] at hlt; exact hlt
      · have h0 : X p = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
        change X p s < X p t at hlt; rw [h0] at hlt; exact absurd hlt (lt_irrefl _)
    have hmeas_raw : MeasurableSet {p : UnifiedSpace H R | raw p s < raw p t} :=
      measurableSet_lt hraw_s hraw_t
    calc unifiedMeasure {p : UnifiedSpace H R | X p s < X p t}
        ≤ unifiedMeasure {p : UnifiedSpace H R | raw p s < raw p t} := measure_mono hsub
      _ = ∫⁻ θ, dynMeasure {ω | raw (θ, ω) s < raw (θ, ω) t} ∂hyperMeasure := by
          unfold unifiedMeasure; rw [Measure.prod_apply hmeas_raw]; rfl
      _ ≤ ∫⁻ θ, ∫⁻ u in Set.Ioc s t,
          ENNReal.ofReal (R_cap θ (regimeIdx (sw θ) (lamSw θ) u) u) ∂volume ∂hyperMeasure := by
          refine lintegral_mono fun θ => ?_
          have hsub_ω : {ω | raw (θ, ω) s < raw (θ, ω) t}
              ⊆ ⋃ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s) (regimeIdx (sw θ) (lamSw θ) t),
                  ({ω | 0 < pausedPath (cell₁ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                    - pausedPath (cell₁ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)}
                   ∪ {ω | 0 < pausedPath (cell₂ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                    - pausedPath (cell₂ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)}) := by
            intro ω hlt
            have hpos : 0 < raw (θ, ω) t - raw (θ, ω) s := sub_pos.mpr hlt
            have hraw_eq := switchedCoxRaw_sub_eq_sum_fp (hsw_0 θ) (hsw_mono θ) (hlam_nn θ)
              (hcont₁ θ) (hcont₂ θ) (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ)
              (mean₁ := mean₁ θ) (mean₂ := mean₂ θ)
              (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl
              (path₁ := fun m => pausedPath (cell₁ ω m))
              (path₂ := fun m => pausedPath (cell₂ ω m))
            change raw (θ, ω) t - raw (θ, ω) s = _ at hraw_eq
            rw [hraw_eq] at hpos
            by_contra hno
            simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or,
              not_lt] at hno
            have hsum0 : ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                (regimeIdx (sw θ) (lamSw θ) t),
                (mean₁ θ m * (pausedPath (cell₁ ω m)
                    (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                  - pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s))
                + mean₂ θ m * (pausedPath (cell₂ ω m)
                    (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                  - pausedPath (cell₂ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)))
                ≤ 0 :=
              Finset.sum_nonpos fun m hm => add_nonpos
                (mul_nonpos_of_nonneg_of_nonpos (hm₁ θ m) (hno m hm).1)
                (mul_nonpos_of_nonneg_of_nonpos (hm₂ θ m) (hno m hm).2)
            linarith
          have hcell_pos : ∀ (cell : DynSpace H R → Cells)
              (hl : HasLaw cell (cellsLaw 1 unitExp) dynMeasure) {a b : ℝ}, a ≤ b →
              dynMeasure {ω | 0 < pausedPath (cell ω) b - pausedPath (cell ω) a}
                ≤ ENNReal.ofReal (b - a) := fun cell hl a b hab => by
            have hlaw_sub : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
                (pauseLaw (Real.toNNReal (b - a)) unitExp) dynMeasure := by
              have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
              rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
            have hmap : dynMeasure {ω | 0 < pausedPath (cell ω) b - pausedPath (cell ω) a}
                = (pauseLaw (Real.toNNReal (b - a)) unitExp) (Set.Ioi 0) := by
              change dynMeasure ((fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
                ⁻¹' Set.Ioi 0) = _
              rw [← hlaw_sub.map_eq,
                Measure.map_apply_of_aemeasurable hlaw_sub.aemeasurable measurableSet_Ioi]
            rw [hmap]
            simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hab)] using
              pauseLaw_unitExp_pos_le (Real.toNNReal (b - a))
          have hI1_nn : ∀ m, regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s
              ≤ regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t := fun m =>
            regimeCumIntensity_mono (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) hst
          have hI2_nn : ∀ m, regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s
              ≤ regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t := fun m =>
            regimeCumIntensity_mono (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) hst
          have hstep1 : dynMeasure {ω | raw (θ, ω) s < raw (θ, ω) t}
              ≤ ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                  (regimeIdx (sw θ) (lamSw θ) t),
                  ((regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t
                      - regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)
                    + (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t
                      - regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))) := by
            calc _ ≤ ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                        (regimeIdx (sw θ) (lamSw θ) t),
                      (dynMeasure {ω | 0 < pausedPath (cell₁ ω m)
                          (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                        - pausedPath (cell₁ ω m)
                          (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)}
                       + dynMeasure {ω | 0 < pausedPath (cell₂ ω m)
                          (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                        - pausedPath (cell₂ ω m)
                          (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)}) :=
                  (measure_mono hsub_ω).trans ((measure_biUnion_finset_le _ _).trans
                    (Finset.sum_le_sum fun m _ => measure_union_le _ _))
              _ ≤ ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                        (regimeIdx (sw θ) (lamSw θ) t),
                      (ENNReal.ofReal (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t
                          - regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)
                       + ENNReal.ofReal (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t
                          - regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)) :=
                  Finset.sum_le_sum fun m _ =>
                    add_le_add (hcell_pos _ (hlaw₁ m) (hI1_nn m))
                      (hcell_pos _ (hlaw₂ m) (hI2_nn m))
              _ = _ := by
                  rw [ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
                    (sub_nonneg.mpr (hI1_nn m)) (sub_nonneg.mpr (hI2_nn m))]
                  exact Finset.sum_congr rfl fun m _ =>
                    (ENNReal.ofReal_add (sub_nonneg.mpr (hI1_nn m))
                      (sub_nonneg.mpr (hI2_nn m))).symm
          refine hstep1.trans ?_
          simpa only [one_mul] using integrated_rates_le (hsw_mono θ) (hlam_nn θ)
            (hcont₁ θ) (hcont₂ θ) (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ)
            (a := fun _ => 1) (b := fun _ => 1) (C := R_cap θ) (fun _ => zero_le_one)
            (fun _ => zero_le_one) (by simpa only [one_mul] using hR_le θ) hst
      _ ≤ ENNReal.ofReal (E_rate * (t - s)) :=
          active_cap_le hsw_eq hlam_eq hsw_m hsw_rc hlam_m
            hEr hR_m hR_ind hR_int

/-- Telescoping majorant for the variance terms. For r = 1 + d the
successive denominators differ by d² r^k, and the ratio is at most r. -/
theorem tsum_geometric_chebyshev_le {d : ℝ} (hd : 0 < d) :
    let r := 1 + d
    ∑' k : ℕ, ENNReal.ofReal (r ^ (k + 1) / (d * r^k + 1)^2)
      ≤ ENNReal.ofReal (r / d^2) := by
  intro r
  have hr : 0 < r := add_pos zero_lt_one hd
  let F := fun k : ℕ => r^2 / (d^2 * (d * r^k + 1))
  have step (k : ℕ) : r ^ (k + 1) / (d * r^k + 1)^2 ≤ F k - F (k + 1) := by
    have ha : 0 < d * r^k + 1 := by positivity
    have hb : 0 < d * r^(k+1) + 1 := by positivity
    have hratio : d * r^(k+1) + 1 ≤ r * (d * r^k + 1) := by
      rw [pow_succ]
      unfold r
      linarith
    calc
      _ = r^2 * r^k / ((d * r^k + 1) * (r * (d * r^k + 1))) := by
        rw [pow_succ]
        field_simp
      _ ≤ r^2 * r^k / ((d * r^k + 1) * (d * r^(k+1) + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hratio ha.le)
      _ = F k - F (k + 1) := by
        unfold F
        field_simp
        rw [pow_succ]
        unfold r
        ring
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun k _ => step k).trans ?_)
  rw [Finset.sum_range_sub']
  have hn : 0 ≤ F n := by unfold F; positivity
  refine (sub_le_self _ hn).trans_eq ?_
  unfold F
  rw [pow_zero, mul_one, add_comm d]
  change r ^ 2 / (d^2 * r) = _
  field_simp

end FullPriorCoxAndLoss

end Unisono.Solutions.Adaptive.Unified
