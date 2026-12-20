/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldLaws
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes
  (Cells cellsLaw pausedPath pausedPath_zero measurable_pausedPath hasIndepIncrements_pausedPath)

variable {H : Type} {R : ℕ}

section SharedHelpers

private theorem iIndepFun_blocks_local {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Countable ι] {κ : ι → Type*} [∀ i, Countable (κ i)]
    {β : Type*} [MeasurableSpace β] {X : (i : ι) → κ i → Ω → β}
    (hX : ∀ i j, AEMeasurable (X i j) P)
    (h : iIndepFun (fun p : (Σ i, κ i) => X p.1 p.2) P) :
    iIndepFun (fun i ω (j : κ i) => X i j ω) P := by
  have hblock : ∀ i, AEMeasurable (fun ω (j : κ i) => X i j ω) P := fun i =>
    aemeasurable_pi_iff.mpr fun j => hX i j
  have hpairs : AEMeasurable (fun ω (p : Σ i, κ i) => X p.1 p.2 ω) P :=
    aemeasurable_pi_iff.mpr fun p => hX p.1 p.2
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hblock]
  have hlaw := (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
    (fun p : (Σ i, κ i) => hX p.1 p.2)).mp h
  have hcurry : (fun ω (i : ι) (j : κ i) => X i j ω)
      = (MeasurableEquiv.piCurry (fun _ _ => β)) ∘ (fun ω (p : Σ i, κ i) => X p.1 p.2 ω) := rfl
  have hin : ∀ i, P.map (fun ω (j : κ i) => X i j ω)
      = Measure.infinitePi fun j => P.map (X i j) := fun i =>
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀' (hX i)).mp
      (h.precomp (g := fun j : κ i => (⟨i, j⟩ : Σ i, κ i)) sigma_mk_injective)
  rw [hcurry, ← AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.piCurry (fun _ _ => β)).measurable.aemeasurable hpairs, hlaw,
    Measure.infinitePi_map_piCurry (X := fun _ _ => β) (fun i j => P.map (X i j))]
  simp only [hin]

private theorem iIndepFun_matrix_cols {Ω ι κ β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Countable κ] [DecidableEq ι]
    [DecidableEq κ] {Y : ι → κ → Ω → β} (hYm : ∀ j k, AEMeasurable (Y j k) P)
    (hrow : ∀ j, iIndepFun (Y j) P) (hrows : iIndepFun (fun (j : ι) ω k => Y j k ω) P) :
    iIndepFun (fun (k : κ) ω (j : ι) => Y j k ω) P := by
  have h2d : iIndepFun (fun p : (Σ _ : κ, ι) => Y p.2 p.1) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let Sj : ι → Finset κ := fun j => (S.filter fun p => p.2 = j).image Sigma.fst
    let Ej : ι → Set (κ → β) := fun j => ⋂ k ∈ Sj j, (Function.eval k) ⁻¹' sets ⟨k, j⟩
    have hmem : ∀ {j : ι} {k : κ}, k ∈ Sj j → (⟨k, j⟩ : Σ _ : κ, ι) ∈ S := fun {j} _ hk => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have hp2 := (Finset.mem_filter.mp hp).2
      rw [show (⟨p.1, j⟩ : Σ _ : κ, ι) = p from Sigma.ext rfl (heq_of_eq hp2.symm)]
      exact (Finset.mem_filter.mp hp).1
    have hEj_m : ∀ j : ι, MeasurableSet (Ej j) := fun j =>
      MeasurableSet.biInter (Sj j).countable_toSet fun k hk =>
        (measurable_pi_apply k) (hsets ⟨k, j⟩ (hmem hk))
    have hEq : (⋂ p ∈ S, Y p.2 p.1 ⁻¹' sets p)
        = ⋂ j ∈ (Finset.univ : Finset ι), (fun ω k => Y j k ω) ⁻¹' Ej j := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Ej, Function.eval, Finset.mem_univ,
        forall_true_left]
      exact ⟨fun h j k hk => h ⟨k, j⟩ (hmem hk),
        fun h p hp => h p.2 p.1 (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)⟩
    rw [hEq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hrows) Finset.univ fun j _ => hEj_m j]
    have hrow_eq : ∀ j : ι,
        P ((fun ω k => Y j k ω) ⁻¹' Ej j) = ∏ k ∈ Sj j, P (Y j k ⁻¹' sets ⟨k, j⟩) := fun j => by
      have hpre : (fun ω k => Y j k ω) ⁻¹' Ej j = ⋂ k ∈ Sj j, Y j k ⁻¹' sets ⟨k, j⟩ := by
        ext ω; simp [Ej]
      rw [hpre]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hrow j)) (Sj j) fun k hk =>
        hsets ⟨k, j⟩ (hmem hk)
    simp_rw [hrow_eq]
    rw [(Finset.prod_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset ι))
      (g := Sigma.snd) (fun _ _ => Finset.mem_univ _)
      (fun p => P (Y p.2 p.1 ⁻¹' sets p))).symm]
    refine Finset.prod_congr rfl fun j _ =>
      Finset.prod_nbij (fun k => (⟨k, j⟩ : Σ _ : κ, ι))
        (fun k hk => Finset.mem_filter.mpr ⟨hmem hk, rfl⟩)
        (fun _ _ _ _ hab => congrArg Sigma.fst hab)
        (fun p hp => ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
          Sigma.ext rfl (heq_of_eq (Finset.mem_filter.mp hp).2.symm)⟩)
        (fun _ _ => rfl)
  exact iIndepFun_blocks_local (X := fun (k : κ) (j : ι) => Y j k) (fun k j => hYm j k) h2d

end SharedHelpers

section CoxBacklogBounds

theorem hostBlockLoad_lt_quarter (θ : HyperPaths H R) (h : H) (m : ℤ) (t : Time) (k : Fin 2) :
    PathSample.hostBlockLoad θ h m t k < 1 / 4 := by
  unfold PathSample.hostBlockLoad
  exact (mul_lt_mul_of_pos_left (softmaxLoad_lt_one _ k) (by norm_num)).trans_eq (mul_one _)

theorem linkBlockLoad_lt_quarter (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) (k : Fin 2) :
    PathSample.linkBlockLoad θ i j m t k < 1 / 4 := by
  unfold PathSample.linkBlockLoad
  exact (mul_lt_mul_of_pos_left (softmaxLoad_lt_one _ k) (by norm_num)).trans_eq (mul_one _)

/-- Finite-window Lindley backlog over `[t - W, t]`. -/
def windowBacklog (X : Time → ℝ) (W t : Time) : ℝ :=
  sSup {x : ℝ | ∃ s, t - W ≤ s ∧ s ≤ t ∧ x = X t - X s - (t - s)}

private theorem switchedCoxRaw_sub_eq_sum {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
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

/-- Independent increments of `switchedCoxRaw` under any probability measure `μΩ` where the
per-regime `(cell₁, cell₂)` coordinates are independent `cellsLaw 1 unitExp` processes. -/
theorem switchedCoxRaw_hasIndepIncrements {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ) :
    HasIndepIncrements (fun t ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) t) μΩ := by
  intro n t ht
  let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw (t 0)) (regimeIdx sw lamSw (t (Fin.last n)))
  let K := Fin 2 × {m : ℤ // m ∈ S}
  let I : Fin 2 → ℤ → Time → ℝ := fun ph m u =>
    if ph = 0 then regimeCumIntensity sw lamSw rate₁ m u
    else regimeCumIntensity sw lamSw rate₂ m u
  let Δ : K → Fin n → Ω → ℝ := fun k i ω =>
    if k.1 = 0 then
      mean₁ k.2.1 * (pausedPath (cell₁ ω k.2.1) (I 0 k.2.1 (t i.succ))
        - pausedPath (cell₁ ω k.2.1) (I 0 k.2.1 (t i.castSucc)))
    else
      mean₂ k.2.1 * (pausedPath (cell₂ ω k.2.1) (I 1 k.2.1 (t i.succ))
        - pausedPath (cell₂ ω k.2.1) (I 1 k.2.1 (t i.castSucc)))
  have hI_mono : ∀ ph m, Monotone (fun r : Fin (n + 1) => I ph m (t r)) := fun ph m => by
    fin_cases ph
    · exact (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)).comp ht
    · exact (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)).comp ht
  have hΔ_aem : ∀ (k : K) (i : Fin n), AEMeasurable (Δ k i) μΩ := fun ⟨ph, m⟩ i => by
    fin_cases ph
    · exact (measurable_const.mul ((measurable_pausedPath _).sub
        (measurable_pausedPath _))).comp_aemeasurable (hlaw₁ m.1).aemeasurable
    · exact (measurable_const.mul ((measurable_pausedPath _).sub
        (measurable_pausedPath _))).comp_aemeasurable (hlaw₂ m.1).aemeasurable
  have hrow : ∀ k : K, iIndepFun (Δ k) μΩ := fun ⟨ph, m⟩ => by
    have hp := hasIndepIncrements_pausedPath 1 unitExp unitExp_Iic_zero n
      (fun r => I ph m.1 (t r)) (hI_mono ph m.1)
    have hlaw_k : HasLaw (fun ω => if ph = 0 then cell₁ ω m.1 else cell₂ ω m.1)
        (cellsLaw 1 unitExp) μΩ := by
      fin_cases ph; exacts [hlaw₁ m.1, hlaw₂ m.1]
    have hind_c : iIndepFun (fun (i : Fin n) ω =>
        pausedPath (if ph = 0 then cell₁ ω m.1 else cell₂ ω m.1) (I ph m.1 (t i.succ))
        - pausedPath (if ph = 0 then cell₁ ω m.1 else cell₂ ω m.1)
            (I ph m.1 (t i.castSucc))) μΩ := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hp ⊢
      intro U sets hsets
      have hm_set : ∀ i ∈ U, MeasurableSet ((fun c : Cells =>
          pausedPath c (I ph m.1 (t i.succ))
            - pausedPath c (I ph m.1 (t i.castSucc))) ⁻¹' sets i) :=
        fun i hi => ((measurable_pausedPath _).sub (measurable_pausedPath _)) (hsets i hi)
      have hpre : (⋂ i ∈ U, (fun ω =>
            pausedPath (if ph = 0 then cell₁ ω m.1 else cell₂ ω m.1) (I ph m.1 (t i.succ))
              - pausedPath (if ph = 0 then cell₁ ω m.1 else cell₂ ω m.1)
                  (I ph m.1 (t i.castSucc))) ⁻¹' sets i)
          = (fun ω => if ph = 0 then cell₁ ω m.1 else cell₂ ω m.1) ⁻¹'
              (⋂ i ∈ U, (fun c : Cells => pausedPath c (I ph m.1 (t i.succ))
                - pausedPath c (I ph m.1 (t i.castSucc))) ⁻¹' sets i) := by
        ext ω; simp
      have hU_m : MeasurableSet (⋂ i ∈ U, (fun c : Cells => pausedPath c (I ph m.1 (t i.succ))
          - pausedPath c (I ph m.1 (t i.castSucc))) ⁻¹' sets i) :=
        Finset.measurableSet_biInter U hm_set
      rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw_k.aemeasurable hU_m,
        hlaw_k.map_eq, hp U hsets]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← hlaw_k.map_eq, Measure.map_apply_of_aemeasurable hlaw_k.aemeasurable (hm_set i hi)]
      rfl
    refine (hind_c.comp (fun _ x => (if ph = 0 then mean₁ m.1 else mean₂ m.1) * x)
      (fun _ => measurable_const.mul measurable_id)).congr fun i => Eventually.of_forall fun ω => ?_
    fin_cases ph <;> rfl
  have hrows : iIndepFun (fun (k : K) ω i => Δ k i ω) μΩ := by
    have hinj : Function.Injective (fun k : K => (k.1, k.2.1)) :=
      fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h => by cases h; rfl
    let g : (k : K) → Cells → (Fin n → ℝ) := fun k c i =>
      (if k.1 = 0 then mean₁ k.2.1 else mean₂ k.2.1)
        * (pausedPath c (I k.1 k.2.1 (t i.succ)) - pausedPath c (I k.1 k.2.1 (t i.castSucc)))
    have hg : ∀ k : K, Measurable (g k) := fun k => measurable_pi_iff.mpr fun i =>
      measurable_const.mul ((measurable_pausedPath _).sub (measurable_pausedPath _))
    refine ((hind.precomp hinj).comp g hg).congr fun ⟨ph, m⟩ => Eventually.of_forall fun ω => ?_
    funext i; fin_cases ph <;> rfl
  have hsum := (iIndepFun_matrix_cols hΔ_aem hrow hrows).comp
    (fun (_ : Fin n) (v : K → ℝ) => ∑ k : K, v k)
    (fun _ => Finset.measurable_sum Finset.univ fun k _ => measurable_pi_apply k)
  refine hsum.congr fun i => Eventually.of_forall fun ω => ?_
  dsimp only [Function.comp_apply]
  have hsub_S : Finset.Icc (regimeIdx sw lamSw (t i.castSucc))
      (regimeIdx sw lamSw (t i.succ)) ⊆ S := fun m hm =>
    Finset.mem_Icc.mpr
      ⟨(regimeIdx_mono hswm hlam (ht (Fin.zero_le _))).trans (Finset.mem_Icc.mp hm).1,
       (Finset.mem_Icc.mp hm).2.trans (regimeIdx_mono hswm hlam (ht (Fin.le_last _)))⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [switchedCoxRaw_sub_eq_sum hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) (ht (Fin.castSucc_le_succ i)) hsub_S,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  dsimp only [Δ, I]
  simp only [↓reduceIte, h10]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_coe_sort S fun m =>
    mean₁ m * (pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m (t i.succ))
        - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m (t i.castSucc)))
      + mean₂ m * (pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m (t i.succ))
        - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m (t i.castSucc)))

end CoxBacklogBounds

section PacketLossAndDelayBounds

/-- Positive deterministic-given-`θ` exponential scale of `PathSample.pktJitter`. -/
def pktJitterScale (θ : HyperPaths H R) (i j : H) (t : Time) : ℝ :=
  let m := PathSample.linkRegime θ i j t
  let scale := PathSample.logNorm (Real.log (8 / 100000) + (8 / 5) * PathSample.xiPairNet θ i j)
    (7 / 20) (θ (.linkRegimeParam i j 22 m))
  let vol := sigmoid (-1 / 2 + (1 / 2) * θ (.linkRegimeParam i j 23 m))
  scale * Real.exp (vol * Real.tanh (PathSample.linkGP θ i j 5 t))

theorem pktJitterScale_pos (θ : HyperPaths H R) (i j : H) (t : Time) :
    0 < pktJitterScale θ i j t :=
  mul_pos (PathSample.logNorm_pos _ _ _) (Real.exp_pos _)

end PacketLossAndDelayBounds

end Unisono.Solutions.Adaptive.Unified
